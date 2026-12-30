"""Add an opt-in benchmark driver and CUDA adapters to a pinned Akita archive.

Use a separate clean archive for each build. This deliberately never edits
an upstream checkout or any verifier or Fiat-Shamir code.
"""

import argparse
from hashlib import sha256
from pathlib import Path
from shutil import copyfile

import install_commit
import install_fold
import install_sumcheck


ARTIFACTS = {
    "fp128_dense": "b365a9e684e5516b3a5d3ced1fc8a80b021402a4ad445d775614e36bf7d2ac80",
    "fp128_dense_recursive": "18289a23459e2c6ebacf5148fbdbf4f1eaf6b066f40132428c8fe2f245249836",
}

# Limit the configuration switch and linker arguments to this backend.
BUILD = '''fn main() {
    println!("cargo:rustc-check-cfg=cfg(akita_cuda)");
    println!("cargo:rerun-if-env-changed=AKITA_CUDA_LIB_DIR");
    if let Some(dir) = std::env::var_os("AKITA_CUDA_LIB_DIR") {
        let dir = std::fs::canonicalize(dir).expect("CUDA library directory");
        let lib = dir.join("libakita_cuda.so");
        assert!(lib.is_file(), "build libakita_cuda.so before selecting CUDA");
        println!("cargo:rerun-if-changed={}", lib.display());
        println!("cargo:rustc-cfg=akita_cuda");
        println!("cargo:rustc-link-search=native={}",dir.display());
        println!("cargo:rustc-link-lib=dylib=akita_cuda");
    }
}
'''


def install(root, cpu_only):
    root = root.resolve()
    backend = root / "crates/akita-cpu-backend"
    driver = root / "crates/akita-pcs/examples/scaled.rs"
    if any((p / ".git").exists() for p in (root, *root.parents)):
        raise ValueError("extract a disposable git archive outside any repository")
    if (backend / "build.rs").exists() or driver.exists():
        raise ValueError("refusing to overwrite an existing build or example")
    for family, expected in ARTIFACTS.items():
        path = root / "artifacts/schedules" / (family + ".aks")
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"schedule digest mismatch: {family}")
    if cpu_only:
        copyfile(Path(__file__).with_name("scaled.rs"), driver)
        return
    install_commit.install(root)
    install_fold.install(root)
    install_sumcheck.install(root)
    (backend / "build.rs").write_text(BUILD)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--cpu-only", action="store_true",
                        help="copy only the driver into the original source")
    args = parser.parse_args()
    install(args.root, args.cpu_only)
