//! Zero-drift symbolic compiler from `CoreChipAir` v2's generic polynomial evaluators
//! ([`crate::gadgets::eval_core_air_constraints_gen`] & [`crate::gadgets::eval_core_logup_leaves_folded_gen`])
//! directly into compact, CSE-deduplicated, slot-recycled `MicroVM` bytecode!
//!
//! Because both native Rust verification (`T = Ext5`) and `Hop 4`'s in-circuit `PROG_VERIFY_WHIR`
//! (`T = VmSym`) execute the **exact same generic Rust code**, there is zero possibility of
//! constraint or LogUp-leaf drift between `Hop 3` and `Hop 4`.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub};

use p3_field::{PrimeCharacteristicRing, PrimeField64};

use crate::field_ext5::Val;
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, CoreExpr, eval_core_air_constraints_gen,
    eval_core_logup_leaves_folded_gen,
};
use crate::micro_vm::ProgramBuilder;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
enum VmNode {
    Input(usize),
    Const(u64),
    Add(u32, u32),
    Sub(u32, u32),
    Mul(u32, u32),
    MulConst(u32, u64),
}

#[derive(Default)]
struct VmArena {
    nodes: Vec<VmNode>,
    dedup: HashMap<VmNode, u32>,
}

impl VmArena {
    fn intern(&mut self, node: VmNode) -> u32 {
        if let Some(&id) = self.dedup.get(&node) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        self.dedup.insert(node, id);
        id
    }

    #[inline]
    fn c_u64(&mut self, v: u64) -> u32 {
        let canon = Val::from_u64(v).as_canonical_u64();
        self.intern(VmNode::Const(canon))
    }

    fn add(&mut self, a: u32, b: u32) -> u32 {
        match (self.nodes[a as usize], self.nodes[b as usize]) {
            (VmNode::Const(0), _) => b,
            (_, VmNode::Const(0)) => a,
            (VmNode::Const(x), VmNode::Const(y)) => {
                let s = (Val::from_u64(x) + Val::from_u64(y)).as_canonical_u64();
                self.intern(VmNode::Const(s))
            }
            _ => {
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                self.intern(VmNode::Add(lo, hi))
            }
        }
    }

    fn sub(&mut self, a: u32, b: u32) -> u32 {
        if a == b {
            return self.c_u64(0);
        }
        match (self.nodes[a as usize], self.nodes[b as usize]) {
            (_, VmNode::Const(0)) => a,
            (VmNode::Const(0), _) => self.neg(b),
            (VmNode::Const(x), VmNode::Const(y)) => {
                let d = (Val::from_u64(x) - Val::from_u64(y)).as_canonical_u64();
                self.intern(VmNode::Const(d))
            }
            _ => self.intern(VmNode::Sub(a, b)),
        }
    }

    fn neg(&mut self, a: u32) -> u32 {
        let neg1 = (-Val::ONE).as_canonical_u64();
        match self.nodes[a as usize] {
            VmNode::Const(x) => {
                let n = (-Val::from_u64(x)).as_canonical_u64();
                self.intern(VmNode::Const(n))
            }
            VmNode::MulConst(x, c) => {
                let nc = (-Val::from_u64(c)).as_canonical_u64();
                self.mul_const(x, nc)
            }
            _ => self.intern(VmNode::MulConst(a, neg1)),
        }
    }

    fn mul_const(&mut self, x: u32, c: u64) -> u32 {
        let canon = Val::from_u64(c).as_canonical_u64();
        if canon == 0 {
            return self.c_u64(0);
        }
        if canon == 1 {
            return x;
        }
        match self.nodes[x as usize] {
            VmNode::Const(y) => {
                let p = (Val::from_u64(y) * Val::from_u64(canon)).as_canonical_u64();
                self.intern(VmNode::Const(p))
            }
            VmNode::MulConst(inner, c0) => {
                let p = (Val::from_u64(c0) * Val::from_u64(canon)).as_canonical_u64();
                self.mul_const(inner, p)
            }
            _ => self.intern(VmNode::MulConst(x, canon)),
        }
    }

    fn mul(&mut self, a: u32, b: u32) -> u32 {
        match (self.nodes[a as usize], self.nodes[b as usize]) {
            (VmNode::Const(0), _) | (_, VmNode::Const(0)) => self.c_u64(0),
            (VmNode::Const(1), _) => b,
            (_, VmNode::Const(1)) => a,
            (VmNode::Const(x), VmNode::Const(y)) => {
                let p = (Val::from_u64(x) * Val::from_u64(y)).as_canonical_u64();
                self.intern(VmNode::Const(p))
            }
            (VmNode::Const(c), _) => self.mul_const(b, c),
            (_, VmNode::Const(c)) => self.mul_const(a, c),
            _ => {
                let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                self.intern(VmNode::Mul(lo, hi))
            }
        }
    }
}

thread_local! {
    static VM_ARENA: RefCell<VmArena> = RefCell::new(VmArena::default());
}

/// Symbolic `Ext5` expression handle backed by `VM_ARENA`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct VmSym(u32);

impl CoreExpr for VmSym {
    #[inline]
    fn c_zero() -> Self {
        VM_ARENA.with(|a| Self(a.borrow_mut().c_u64(0)))
    }
    #[inline]
    fn c_one() -> Self {
        VM_ARENA.with(|a| Self(a.borrow_mut().c_u64(1)))
    }
    #[inline]
    fn c_u64(v: u64) -> Self {
        VM_ARENA.with(|a| Self(a.borrow_mut().c_u64(v)))
    }
    #[inline]
    fn c_may_be_nonzero(self) -> bool {
        true
    }
}

impl Add for VmSym {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        VM_ARENA.with(|a| Self(a.borrow_mut().add(self.0, rhs.0)))
    }
}

impl Sub for VmSym {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        VM_ARENA.with(|a| Self(a.borrow_mut().sub(self.0, rhs.0)))
    }
}

impl Mul for VmSym {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        VM_ARENA.with(|a| Self(a.borrow_mut().mul(self.0, rhs.0)))
    }
}

impl Neg for VmSym {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        VM_ARENA.with(|a| Self(a.borrow_mut().neg(self.0)))
    }
}

impl AddAssign for VmSym {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl MulAssign for VmSym {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

/// Fixed RAM layout offsets relative to `eval_base` for evaluating `CoreChipAir` v2 at `m_hi`.
#[derive(Copy, Clone, Debug)]
pub struct CoreAirEvalLayout {
    pub eval_base: u64,
    pub m_hi: usize,
    pub off_w_cur: u64,   // 80 cells: bank * 20 + col
    pub off_w_shift: u64, // 40 cells (`AIR_SHIFT_EVALS`)
    pub off_z_hi: u64,    // m_hi cells
    pub off_r_slot: u64,  // 4 cells
    pub off_zeta: u64,    // 1 cell
    pub off_alpha_lu: u64,
    pub off_beta_bus: u64,
    pub off_out_air: u64,
    pub off_out_lu_n: u64,
    pub off_out_lu_d: u64,
    pub off_temps: u64,
}

impl CoreAirEvalLayout {
    pub fn new(eval_base: u64, m_hi: usize) -> Self {
        let off_w_cur = 0;
        let off_w_shift = (AIR_BANKS * AIR_NUM_COLS) as u64;
        let off_z_hi = off_w_shift + AIR_SHIFT_EVALS as u64;
        let off_r_slot = off_z_hi + m_hi as u64;
        let off_zeta = off_r_slot + 4;
        let off_alpha_lu = off_zeta + 1;
        let off_beta_bus = off_alpha_lu + 1;
        let off_out_air = off_beta_bus + 1;
        let off_out_lu_n = off_out_air + 1;
        let off_out_lu_d = off_out_lu_n + 1;
        let off_temps = off_out_lu_d + 1;
        Self {
            eval_base,
            m_hi,
            off_w_cur,
            off_w_shift,
            off_z_hi,
            off_r_slot,
            off_zeta,
            off_alpha_lu,
            off_beta_bus,
            off_out_air,
            off_out_lu_n,
            off_out_lu_d,
            off_temps,
        }
    }
}

/// Emits straight-line `MicroVM` instructions computing `eval_core_air_constraints` and
/// `eval_core_logup_leaves_folded` for `layout.m_hi`, reading inputs from `layout.eval_base + ...`
/// and writing outputs to `off_out_air`, `off_out_lu_n`, `off_out_lu_d`.
///
/// Returns the total number of RAM cells used from `eval_base` (`off_temps + peak_temp_slots`).
pub fn emit_core_air_and_logup_eval(pb: &mut ProgramBuilder, layout: &CoreAirEvalLayout) -> u64 {
    // 1. Symbolically record the exact `CoreChipAir` v2 polynomial DAG.
    let (nodes, out_air, out_lu_n, out_lu_d) = VM_ARENA.with(|cell| {
        let mut a = cell.borrow_mut();
        a.nodes.clear();
        a.dedup.clear();

        let mut next_in = |idx: u64| -> VmSym { VmSym(a.intern(VmNode::Input(idx as usize))) };
        let w_cur: [[VmSym; AIR_NUM_COLS]; AIR_BANKS] = core::array::from_fn(|b| {
            core::array::from_fn(|c| next_in(layout.off_w_cur + (b * AIR_NUM_COLS + c) as u64))
        });
        let w_shift: [VmSym; AIR_SHIFT_EVALS] =
            core::array::from_fn(|k| next_in(layout.off_w_shift + k as u64));
        let z_hi: Vec<VmSym> = (0..layout.m_hi)
            .map(|i| next_in(layout.off_z_hi + i as u64))
            .collect();
        let r_slot: [VmSym; 4] = core::array::from_fn(|i| next_in(layout.off_r_slot + i as u64));
        let zeta = next_in(layout.off_zeta);
        let alpha_lu = next_in(layout.off_alpha_lu);
        let beta_bus = next_in(layout.off_beta_bus);
        drop(a);

        let air = eval_core_air_constraints_gen(&z_hi, &w_cur, &w_shift, zeta);
        let (lu_n, lu_d) =
            eval_core_logup_leaves_folded_gen(&z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus);

        let nodes = cell.borrow().nodes.clone();
        (nodes, air.0, lu_n.0, lu_d.0)
    });

    // 2. Topological DFS from `(out_air, out_lu_n, out_lu_d)` to eliminate any dead nodes and
    //    produce a cache-friendly evaluation order that keeps chains adjacent for `E` reuse!
    let n_total = nodes.len();
    let mut visited = vec![false; n_total];
    let mut order: Vec<u32> = Vec::with_capacity(n_total);
    let mut stack: Vec<(u32, bool)> = vec![(out_lu_d, false), (out_lu_n, false), (out_air, false)];
    while let Some((id, expanded)) = stack.pop() {
        if expanded {
            order.push(id);
            continue;
        }
        if visited[id as usize] {
            continue;
        }
        visited[id as usize] = true;
        stack.push((id, true));
        match nodes[id as usize] {
            VmNode::Input(_) | VmNode::Const(_) => {}
            VmNode::MulConst(a, _) => {
                if !visited[a as usize] {
                    stack.push((a, false));
                }
            }
            VmNode::Add(a, b) | VmNode::Sub(a, b) | VmNode::Mul(a, b) => {
                // Push `b` then `a` so `a` is evaluated right before `id` (kept in `E`!) when `b` is cheaper.
                if !visited[a as usize] {
                    stack.push((a, false));
                }
                if !visited[b as usize] {
                    stack.push((b, false));
                }
            }
        }
    }

    // 3. Collect compute ops (`Add`/`Sub`/`Mul`/`MulConst`), constant pool needed in RAM,
    //    and exact `use_count` + `last_use` indices for dead-slot recycling!
    let mut ops: Vec<u32> = Vec::with_capacity(order.len());
    let mut const_vals_needed: BTreeMap<u64, ()> = BTreeMap::new();
    let mut use_count: HashMap<u32, usize> = HashMap::new();
    let mut last_use: HashMap<u32, usize> = HashMap::new();

    for &id in &order {
        match nodes[id as usize] {
            VmNode::Input(_) | VmNode::Const(_) => {}
            VmNode::MulConst(a, _) => {
                let step = ops.len();
                ops.push(id);
                *use_count.entry(a).or_insert(0) += 1;
                last_use.insert(a, step);
                if let VmNode::Const(c) = nodes[a as usize] {
                    const_vals_needed.insert(c, ());
                }
            }
            VmNode::Add(a, b) | VmNode::Sub(a, b) | VmNode::Mul(a, b) => {
                let step = ops.len();
                ops.push(id);
                *use_count.entry(a).or_insert(0) += 1;
                *use_count.entry(b).or_insert(0) += 1;
                last_use.insert(a, step);
                last_use.insert(b, step);
                if let VmNode::Const(c) = nodes[a as usize] {
                    const_vals_needed.insert(c, ());
                }
                if let VmNode::Const(c) = nodes[b as usize] {
                    const_vals_needed.insert(c, ());
                }
            }
        }
    }
    let sentinel_end = ops.len() + 1;
    for &out_id in &[out_air, out_lu_n, out_lu_d] {
        *use_count.entry(out_id).or_insert(0) += 1;
        last_use.insert(out_id, sentinel_end);
        if let VmNode::Const(c) = nodes[out_id as usize] {
            const_vals_needed.insert(c, ());
        }
    }

    // 4. Pin `r1 = layout.eval_base` ONCE and materialize the deduplicated constant pool!
    pb.set_reg(1, layout.eval_base);

    let mut next_slot = layout.off_temps;
    let mut const_slot: HashMap<u64, u64> = HashMap::new();
    for &c in const_vals_needed.keys() {
        let s = next_slot;
        next_slot += 1;
        const_slot.insert(c, s);
        pb.movi(c);
        pb.ext5_from_r0();
        pb.store_mem(s);
    }

    let mut slot_of: HashMap<u32, u64> = HashMap::new();
    for (idx, &nd) in nodes.iter().enumerate() {
        match nd {
            VmNode::Input(in_off) => {
                slot_of.insert(idx as u32, in_off as u64);
            }
            VmNode::Const(c) => {
                if let Some(&s) = const_slot.get(&c) {
                    slot_of.insert(idx as u32, s);
                }
            }
            _ => {}
        }
    }

    let mut free_slots: Vec<u64> = Vec::new();
    let mut in_acc: Option<u32> = None;

    for (step, &id) in ops.iter().enumerate() {
        match nodes[id as usize] {
            VmNode::Add(a, b) => {
                if in_acc == Some(a) {
                    pb.ext5_add_mem(slot_of[&b]);
                } else if in_acc == Some(b) {
                    pb.ext5_add_mem(slot_of[&a]);
                } else {
                    pb.load_mem(slot_of[&a]);
                    pb.ext5_add_mem(slot_of[&b]);
                }
            }
            VmNode::Sub(a, b) => {
                if in_acc == Some(a) {
                    pb.ext5_sub_mem(slot_of[&b]);
                } else {
                    pb.load_mem(slot_of[&a]);
                    pb.ext5_sub_mem(slot_of[&b]);
                }
            }
            VmNode::Mul(a, b) => {
                if in_acc == Some(a) {
                    pb.ext5_mul_mem(slot_of[&b]);
                } else if in_acc == Some(b) {
                    pb.ext5_mul_mem(slot_of[&a]);
                } else {
                    pb.load_mem(slot_of[&a]);
                    pb.ext5_mul_mem(slot_of[&b]);
                }
            }
            VmNode::MulConst(a, c) => {
                if in_acc != Some(a) {
                    pb.load_mem(slot_of[&a]);
                }
                pb.movi(c);
                pb.ext5_mul_r0();
            }
            VmNode::Input(_) | VmNode::Const(_) => unreachable!(),
        }
        in_acc = Some(id);

        // Recycle any temporary operand slots whose last use was THIS step!
        let mut maybe_free = |op_id: u32| {
            if matches!(
                nodes[op_id as usize],
                VmNode::Add(..) | VmNode::Sub(..) | VmNode::Mul(..) | VmNode::MulConst(..)
            ) && last_use.get(&op_id) == Some(&step)
                && let Some(s) = slot_of.remove(&op_id)
            {
                free_slots.push(s);
            }
        };
        match nodes[id as usize] {
            VmNode::MulConst(a, _) => maybe_free(a),
            VmNode::Add(a, b) | VmNode::Sub(a, b) | VmNode::Mul(a, b) => {
                maybe_free(a);
                if b != a {
                    maybe_free(b);
                }
            }
            _ => {}
        }

        // Skip `store_mem` if `id` is ONLY used by the very next op in a position that consumes `E`!
        let can_skip_store = if use_count.get(&id) == Some(&1) && step + 1 < ops.len() {
            let next_id = ops[step + 1];
            match nodes[next_id as usize] {
                VmNode::Add(na, nb) | VmNode::Mul(na, nb) => na == id || nb == id,
                VmNode::Sub(na, nb) => na == id && nb != id,
                VmNode::MulConst(na, _) => na == id,
                _ => false,
            }
        } else {
            false
        };

        if !can_skip_store {
            let s = free_slots.pop().unwrap_or_else(|| {
                let s = next_slot;
                next_slot += 1;
                s
            });
            pb.store_mem(s);
            slot_of.insert(id, s);
        }
    }

    // 5. Write the 3 outputs `(out_air, out_lu_n, out_lu_d)` to their fixed offsets!
    for &(out_id, dst_off) in &[
        (out_air, layout.off_out_air),
        (out_lu_n, layout.off_out_lu_n),
        (out_lu_d, layout.off_out_lu_d),
    ] {
        if in_acc != Some(out_id) {
            pb.load_mem(slot_of[&out_id]);
            in_acc = Some(out_id);
        }
        pb.store_mem(dst_off);
    }

    next_slot
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use p3_field::PrimeCharacteristicRing;

    use super::*;
    use crate::field_ext5::{Ext5, ext5_from_coeffs};
    use crate::gadgets::{eval_core_air_constraints, eval_core_logup_leaves_folded};
    use crate::micro_vm::run_micro_vm;

    fn pseudo_ext5(seed: &mut u64) -> Ext5 {
        let mut next = || {
            *seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            Val::from_u64(*seed % 1_000_000_007 + 1)
        };
        ext5_from_coeffs([next(), next(), next(), next(), next()])
    }

    /// Schwartz-Zippel polynomial identity test: evaluates `CoreChipAir` v2 at a full random
    /// `Ext5` point (ALL selectors simultaneously nonzero!) via `MicroVM` and asserts 100%
    /// bit-identical `(air_res, lu_n, lu_d)` vs native Rust `gadgets.rs`!
    #[test]
    fn vm_core_air_and_logup_matches_native_gadgets_schwartz_zippel() {
        let m_hi = 13usize; // log_n = 15
        let layout = CoreAirEvalLayout::new(64, m_hi);
        let mut pb = ProgramBuilder::new();
        pb.emit_prologue();

        // Read all inputs (`80 + 32 + m_hi + 4 + 3`) from witness Ext5 tape into `eval_base..`:
        let num_in = (layout.off_out_air) as usize;
        pb.set_reg(1, layout.eval_base);
        for off in 0..num_in {
            pb.read_wit_ext5();
            pb.store_mem(off as u64);
        }

        let pc_before = pb.pc();
        let total_cells = emit_core_air_and_logup_eval(&mut pb, &layout);
        let eval_instrs = pb.pc() - pc_before;

        // Read expected `(air_res, lu_n, lu_d)` from witness tape and assert exact equality!
        pb.set_reg(1, layout.eval_base);
        pb.read_wit_ext5();
        pb.ext5_sub_mem(layout.off_out_air);
        pb.emit_assert_ext5_zero("fail");

        pb.set_reg(1, layout.eval_base);
        pb.read_wit_ext5();
        pb.ext5_sub_mem(layout.off_out_lu_n);
        pb.emit_assert_ext5_zero("fail");

        pb.set_reg(1, layout.eval_base);
        pb.read_wit_ext5();
        pb.ext5_sub_mem(layout.off_out_lu_d);
        pb.emit_assert_ext5_zero("fail");

        pb.movi(1);
        pb.halt_accept();
        pb.emit_fail_trap("fail");
        let prog = pb.finish();

        // Generate random full-Ext5 point (every single selector nonzero!).
        let mut seed = 0xDEADBEEF_CAFEBABEu64;
        let w_cur: [[Ext5; AIR_NUM_COLS]; AIR_BANKS] =
            core::array::from_fn(|_| core::array::from_fn(|_| pseudo_ext5(&mut seed)));
        let w_shift: [Ext5; AIR_SHIFT_EVALS] = core::array::from_fn(|_| pseudo_ext5(&mut seed));
        let z_hi: Vec<Ext5> = (0..m_hi).map(|_| pseudo_ext5(&mut seed)).collect();
        let r_slot: [Ext5; 4] = core::array::from_fn(|_| pseudo_ext5(&mut seed));
        let zeta = pseudo_ext5(&mut seed);
        let alpha_lu = pseudo_ext5(&mut seed);
        let beta_bus = pseudo_ext5(&mut seed);

        let exp_air = eval_core_air_constraints(&z_hi, &w_cur, &w_shift, zeta);
        let (exp_lu_n, exp_lu_d) =
            eval_core_logup_leaves_folded(&z_hi, &r_slot, &w_cur, &w_shift, alpha_lu, beta_bus);

        let mut wit_ext5 = Vec::with_capacity(num_in + 3);
        for bank in &w_cur {
            wit_ext5.extend_from_slice(bank);
        }
        wit_ext5.extend_from_slice(&w_shift);
        wit_ext5.extend_from_slice(&z_hi);
        wit_ext5.extend_from_slice(&r_slot);
        wit_ext5.push(zeta);
        wit_ext5.push(alpha_lu);
        wit_ext5.push(beta_bus);
        wit_ext5.push(exp_air);
        wit_ext5.push(exp_lu_n);
        wit_ext5.push(exp_lu_d);

        let mem_size = (layout.eval_base + total_cells + 16) as usize;
        let trace = run_micro_vm(&prog, &BTreeMap::new(), &[], &wit_ext5, mem_size, 50_000)
            .expect("vm_core_air_eval must match native gadgets.rs identically!");
        assert_eq!(trace.wit_ext5s_consumed, wit_ext5.len());
        eprintln!(
            "vm_core_air_eval: m_hi={m_hi}, eval_instrs={eval_instrs}, total_cells={total_cells}, steps={}",
            trace.steps.len()
        );
    }
}
