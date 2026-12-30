"""Attach the optional CUDA fold to a disposable Akita 3bb2915 archive."""

from hashlib import sha256
from pathlib import Path


_FILES = {
    "sources/mod.rs": "fe2918aec50082bf36d7b28f8210b293ca1d59b38159b780dce5470bb65737ff",
    "sources/dense/ops.rs": "5affe06aa19ed6aa3162cde7911036f79330d3329189c6673b8d68cf99c6f180",
    "opaque/recursive/witness/opening_and_flat.rs":
        "6011d2615670201ff0e1cd58607d725147c37bb31024110d44de5a753bfd75c4",
    "sources/dense/poly.rs": "ae2c162b94b59b2d0ecffe508803bab0258d74b4e54c64ae4b3457fa79f40870",
}


def _once(src, before, after):
    if src.count(before) != 1:
        raise RuntimeError(f"unexpected fold hook {before!r}")
    return src.replace(before, after)


_DENSE = """        #[cfg(akita_cuda)]
        let cuda_rows = {
            use crate::sources::cuda_fold::{comparing, try_fold, Input};
            if chunk_ranges.len() == 1 && chunk_ranges[0] == (0..challenges.len()) {
                match try_fold::<F, D>(
                    Input::Dense(self),
                    challenges, num_positions_per_block, num_digits, log_basis,
                )? {
                    Some(rows) if !comparing() => return Ok(vec![rows]),
                    other => other,
                }
            } else {
                None
            }
        };
"""

_DENSE_COMPARE = """        #[cfg(akita_cuda)]
        if let Some(gpu) = cuda_rows {
            let mut result = rows.into_iter();
            let cpu = DecomposeFoldWitness::from_centered_rows(
                result.next().ok_or(AkitaError::InvalidProof)?,
            );
            return crate::sources::cuda_fold::checked_fold(gpu, &cpu).map(|z| vec![z]);
        }
"""

_TIGHT = """        #[cfg(akita_cuda)]
        let cuda_rows = {
            use crate::sources::cuda_fold::{comparing, try_fold, Input};
            match try_fold::<F, D>(
                Input::Tight(self.digits, self.live_ring_elems),
                challenges, num_positions_per_block, 1, 0,
            )? {
                Some(rows) if !comparing() => return Ok(rows),
                other => other,
            }
        };
"""

_TIGHT_COMPARE = """        #[cfg(akita_cuda)]
        if let Some(gpu) = cuda_rows {
            let cpu = DecomposeFoldWitness::from_centered_rows(
                chunks.pop().ok_or(AkitaError::InvalidProof)?,
            );
            return crate::sources::cuda_fold::checked_fold(gpu, &cpu);
        }
"""


def install(root: Path):
    src = root / "crates/akita-cpu-backend/src"
    texts = {}
    for name, digest in _FILES.items():
        data = (src / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"fold adapter requires the pinned Akita source at {name}")
        texts[name] = data.decode()
    mod, dense, tight, poly = _FILES
    # Accelerator state belongs to one immutable source. It never participates
    # in equality, serialization, or cloning, just like the host digit cache.
    field = "    digit_cache: OnceLock<DenseDigitCache>,"
    init = "            digit_cache: OnceLock::new(),"
    texts[poly] = _once(texts[poly], field, field + """
    #[cfg(akita_cuda)]
    pub(crate) cuda_digits: crate::sources::cuda_fold::Cache,""")
    if texts[poly].count(init) != 5:
        raise ValueError("unexpected dense source constructors")
    texts[poly] = texts[poly].replace(init, init + """
            #[cfg(akita_cuda)]
            cuda_digits: Default::default(),""")
    texts[mod] += "\n#[cfg(akita_cuda)]\npub(crate) mod cuda_fold;\n"
    for name, anchor, hook in [
        (dense, "        let shape = DigitShape {", _DENSE),
        (dense, "        Ok(rows\n            .into_iter()", _DENSE_COMPARE),
        (tight, "        let mut chunks = element_partitioned_decompose_fold::<_, D>(", _TIGHT),
        (tight, "        Ok(DecomposeFoldWitness::from_centered_rows(", _TIGHT_COMPARE),
    ]:
        texts[name] = _once(texts[name], anchor, hook + anchor)
    rust = Path(__file__).with_name("cuda_fold.rs").read_bytes()
    with (src / "sources/cuda_fold.rs").open("xb") as target:
        target.write(rust)
    for name, text in texts.items():
        (src / name).write_text(text)
