"""Attach the CUDA root commitment to a disposable Akita 3bb2915 archive."""

import hashlib
from pathlib import Path


def install(root: Path):
    root = Path(root)
    directory = root / "crates/akita-cpu-backend/src/opaque"
    owned, commit = directory / "owned.rs", directory / "owned_commit.rs"
    adapter = directory / "cuda_commit.rs"
    hashes = {
        owned: "2a67a81389a2384812985e05e2b7c5b378daaf25c0a6796639c649944f85983d",
        commit: "4656b88b232b5dcb67711ed0d586ad3aca9cb56a7f235baa911f4807e03ee907",
    }
    if (root / ".git").exists() or adapter.exists():
        raise ValueError("use a clean disposable 3bb2915 archive")
    for file, digest in hashes.items():
        if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected upstream source: {file}")
    local = Path(__file__).resolve().parent
    bridge = (local / "cuda_commit.rs").read_bytes()
    driver = (local / "scaled.rs").read_bytes()
    private = owned.read_text()
    marker = "    fn dense_polynomials(&self)"
    if private.count(marker) != 2:
        raise ValueError("unexpected private source interface")
    trait, implementation, tail = private.split(marker)
    private = trait + '''    #[cfg(akita_cuda)]
    fn cuda_single_source(&self) -> Result<&crate::DensePoly<F>, AkitaError>;
''' + marker + implementation + '''    #[cfg(akita_cuda)]
    fn cuda_single_source(&self) -> Result<&crate::DensePoly<F>, AkitaError> {
        let [source] = self.polynomials.as_slice() else {
            return Err(AkitaError::InvalidInput("CUDA needs a single polynomial".into()));
        };
        (source as &dyn std::any::Any).downcast_ref::<crate::DensePoly<F>>()
            .ok_or_else(|| AkitaError::InvalidInput("CUDA needs dense storage".into()))
    }
''' + marker + tail
    route = commit.read_text()
    call = """        let (committed_group, prover_state) =
            executor.execute_full_via_outer_image(self, profile, &sources, Some(accepted))?;"""
    if route.count(call) != 1:
        raise ValueError("unexpected commitment route")
    route = route.replace(call, '''        #[cfg(not(akita_cuda))]
''' + call + '''
        #[cfg(akita_cuda)]
        let (committed_group, prover_state) = {
            let cpu = || executor.execute_full_via_outer_image(self, profile, &sources, Some(accepted));
            if std::env::var_os("AKITA_GPU_COMMIT").is_some_and(|x| x == "0") {
                cpu()?
            } else {
                let values = source.storage.cuda_single_source()?;
                let result = cuda_commit::commit(
                    prepared.expanded.shared_matrix().as_field_slice(), profile, values,
                )?;
                if std::env::var_os("AKITA_GPU_CHECK").is_some_and(|x| x == "1") {
                    let reference = cpu()?;
                    if result.0 != reference.0 || result.1 != reference.1 {
                        return Err(AkitaError::Internal("CUDA commitment or retained state mismatch".into()));
                    }
                    eprintln!("cuda_commit retained_state_matches_cpu=true");
                }
                result
            }
        };''')
    route += '''
#[cfg(akita_cuda)]
#[path = "cuda_commit.rs"]
mod cuda_commit;
'''
    owned.write_text(private)
    commit.write_text(route)
    adapter.write_bytes(bridge)
    (root / "crates/akita-pcs/examples/scaled.rs").write_bytes(driver)
