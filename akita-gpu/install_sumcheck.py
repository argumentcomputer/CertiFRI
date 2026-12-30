"""Install prover-only sum-check hooks on the pinned disposable source."""

from hashlib import sha256
from pathlib import Path

FILES = {
    "mod.rs": "9cf2074fd04b7390ae3a636d33819f1f6c1a051a73a1693d16d4c46925219fe2",
    "digit_range/direct_range_leaf.rs": "6a11d9ff1d8ec5946265732e68fab62e7015ccfc4b54e3ec2ca0420e139f76b0",
    "digit_range/direct_range_leaf/rounds.rs": "03408b5191aedfb70ed0d67d8457a7f989fbd37a5709e60073834e0ee6c0364b",
    "digit_range/direct_range_leaf/state.rs": "63c09c174b1a70d16e5ad505962679fb1ed4a17637f75f0da9943d2769a850ba",
    "relation_range_image/lane_product.rs": "8b24756606877dd69d63bbc52c92ea0e0441f20809df4c3abf021107bb8fc14f",
    "digit_range/session.rs": "7aedeabd188125cf794df1f78d578300c2eb15117afdbce1e14964202f0a5357",
    "relation_range_image/round_flow.rs": "8200c8c537913f19e2ea8c1b5131ef0175aaac27bc698e795a239c77ba3c8983",
}

START = '''        #[cfg(akita_cuda)]
        let gpu = crate::opaque::sumcheck::cuda_sumcheck::Range::<E>::start(
            &digit_witness, num_vars, basis)?;
        #[cfg(akita_cuda)]
        if gpu.as_ref().is_some_and(|g| !g.compare) {
            return Ok(Self {
                gpu, split_eq, range_poly, live_x_cols, col_bits, num_vars, basis,
                range_image: LowBasisRangeImageStorage::Materialized(Vec::new()),
                cached_round_poly: None, rounds_completed: 0,
            });
        }
'''

ROUND = '''        #[cfg(akita_cuda)]
        if let Some(gpu) = self.gpu.as_mut() {
            let message = gpu.round(self.split_eq.remaining_eq_tables());
            if gpu.compare {
                let cpu = self.cached_round_poly.take().unwrap_or_else(
                    || self.compute_current_round_eq_poly_from_state());
                assert_eq!(message, cpu, "CUDA digit range mismatch at round {round}");
            }
            return message;
        }
'''

BIND = '''        #[cfg(akita_cuda)]
        if let Some(gpu) = self.gpu.as_mut() {
            gpu.bind(r, round + 1 == self.num_vars);
            if !gpu.compare {
                self.split_eq.bind(r);
                if self.in_x_phase() {
                    self.live_x_cols = self.live_x_cols.div_ceil(2);
                }
                self.rounds_completed += 1;
                return;
            }
        }
'''

FINAL = '''        #[cfg(akita_cuda)]
        if let Some(gpu) = &self.gpu {
            let result = gpu.final_eval()?;
            if gpu.compare {
                let LowBasisRangeImageStorage::Materialized(cpu) = &self.range_image else {
                    return Err(AkitaError::Internal("unfinished host range shadow".into()));
                };
                assert_eq!(cpu.as_slice(), &[result], "CUDA final range evaluation mismatch");
            }
            return Ok(result);
        }
'''

LANE = '''        #[cfg(akita_cuda)]
        let cuda = crate::opaque::sumcheck::cuda_sumcheck::lane(
            witness, &self.weights, challenge, eq_low, eq_high);
        #[cfg(akita_cuda)]
        if !crate::opaque::sumcheck::cuda_sumcheck::comparing() {
            if let Some(gpu) = cuda {
                let [a,b,c,at_one,quadratic] = gpu.sums;
                if let Some((w,q)) = gpu.folded {
                    *witness = w;
                    self.weights = q;
                }
                return (NormRoundTerms::from_totals([a,b,c],recovery),
                        RoundMessage {at_one, quadratic, cubic: E::zero()});
            }
        }
'''

COMPARE = '''        #[cfg(akita_cuda)]
        if let Some(gpu) = cuda {
            let [a,b,c,t,u] = gpu.sums;
            assert_eq!([norm[0],norm[2],relation.at_one,relation.quadratic],[a,c,t,u],
                       "CUDA fused lane message mismatch");
            if !skip_linear { assert_eq!(norm[1],b); }
            if let Some((w,q)) = gpu.folded {
                assert_eq!(&w,witness);
                assert_eq!(q,self.weights);
            }
        }
'''


def install(root: Path):
    source = root / "crates/akita-cpu-backend/src/opaque/sumcheck"
    data = {}
    for name, digest in FILES.items():
        raw = (source / name).read_bytes()
        if sha256(raw).hexdigest() != digest:
            raise ValueError(f"unexpected sum-check source {name}")
        data[name] = raw.decode()

    def patch(file, old, new):
        if data[file].count(old) != 1:
            raise ValueError(f"cannot find unique anchor {old!r} in {file}")
        data[file] = data[file].replace(old, new)

    def before(file, text, addition):
        patch(file, text, addition + text)

    module, direct, rounds, state, lane, session, flow = FILES
    # Rust's TypeId requires a static field type. These are private,
    # monomorphized prover paths in the disposable benchmark build.
    patch(state, "    ) -> Result<Self, AkitaError> {", "    ) -> Result<Self, AkitaError> where E: 'static {")
    patch(session, "    ) -> Result<Self, AkitaError> {", "    ) -> Result<Self, AkitaError> where E: 'static {")
    for name in (lane, flow):
        data[name] = data[name].replace(" + Fold> ", " + Fold + 'static> ")
    data[module] += "\n#[cfg(akita_cuda)]\nmod cuda_sumcheck;\n"
    before(direct, "    cached_round_poly: Option<OmittedConstantPoly<E>>,",
           "    #[cfg(akita_cuda)]\n    gpu: Option<crate::opaque::sumcheck::cuda_sumcheck::Range<E>>,\n")
    before(state, "        let range_image =\n", START)
    before(state, "            cached_round_poly: None,\n",
           "            #[cfg(akita_cuda)]\n            gpu,\n")
    before(state, "        match &self.range_image {", FINAL)
    before(rounds, "        if let Some(poly) = self.cached_round_poly.take() {", ROUND)
    before(rounds, "        let current_kernel = self.round_kernel(self.rounds_completed);", BIND)
    before(lane, "        let skip_linear = recovery.is_some();", LANE)
    before(lane, "        let norm = NormRoundTerms::from_totals(norm, recovery);", COMPARE)
    for name, text in data.items():
        (source / name).write_text(text)
    (source / "cuda_sumcheck.rs").write_bytes(Path(__file__).with_name("cuda_sumcheck.rs").read_bytes())
