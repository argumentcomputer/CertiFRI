//! Optional CUDA build script for `whir-prover`.
//!
//! Default CPU builds return immediately with zero `nvcc` / CUDA toolkit dependency.
//! With `--features cuda`, compiles `cuda/whir_kernels.cu` into `libwhir_prover_cuda.so`
//! targeting `WHIR_CUDA_ARCHS`, `MULTI_STARK_CUDA_ARCHS`, or auto-detected NVIDIA GPUs
//! (supporting Ampere `sm_80`, Ada `sm_89`, Hopper `sm_90`, and Blackwell `sm_120`).
//!
//! Through `links = "whir_prover_cuda"`, dependents' build scripts receive
//! `DEP_WHIR_PROVER_CUDA_{NVCC,ARCHS,LIB_DIRS,INCLUDE,LIBRARY}`.

use std::env;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::Command;

const CUDA_EXPORTS: &str = r"{
    global: whir_cuda_*;
    local: *;
};";

fn main() {
    for path in ["build.rs", "cuda"] {
        println!("cargo:rerun-if-changed={path}");
    }
    for variable in [
        "NVCC",
        "NVCC_CCBIN",
        "NVCC_PREPEND_FLAGS",
        "NVCC_APPEND_FLAGS",
        "CUDA_HOME",
        "CUDA_PATH",
        "WHIR_CUDA_ARCHS",
        "MULTI_STARK_CUDA_ARCHS",
    ] {
        println!("cargo:rerun-if-env-changed={variable}");
    }
    if env::var_os("CARGO_FEATURE_CUDA").is_none() {
        return;
    }

    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let target_arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    assert!(
        target_os == "linux" && (target_arch == "x86_64" || target_arch == "aarch64"),
        "the whir-prover CUDA backend requires Linux x86_64 or aarch64 (got {target_os}/{target_arch})"
    );

    let manifest_dir = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let include = manifest_dir.join("cuda");
    println!("cargo:include={}", include.display());

    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo did not set OUT_DIR"));
    let library = out.join("libwhir_prover_cuda.so");
    let exports = out.join("exports.map");
    std::fs::write(&exports, CUDA_EXPORTS).expect("write WHIR CUDA export map");

    let nvcc = nvcc_path();
    let architectures = cuda_architectures(&nvcc);

    println!("cargo:nvcc={}", Path::new(&nvcc).display());
    println!("cargo:archs={}", architectures.join(","));
    let lib_dirs = env::join_paths(cuda_library_directories(&nvcc, &target_arch))
        .expect("CUDA library directories contain a path separator");
    println!("cargo:lib_dirs={}", Path::new(&lib_dirs).display());

    let mut cmd = cuda_command(&nvcc, &architectures);
    // Keep C++ runtime and CUDA runtime private inside `libwhir_prover_cuda.so`
    // so downstream binaries (including Lean/FFI executables) never experience
    // symbol interposition or missing `-lcudart`/`-lstdc++` link flags.
    cmd.args([
        "--shared",
        "-Icuda",
        "--compiler-options=-U_GNU_SOURCE,-D_DEFAULT_SOURCE,-D_POSIX_C_SOURCE=200809L",
        "--compiler-options=-static-libstdc++,-static-libgcc",
    ])
    .arg(format!(
        "-Xlinker=-z,defs,-soname,libwhir_prover_cuda.so,--version-script,{}",
        exports.display()
    ))
    .arg("-o")
    .arg(&library)
    .arg("cuda/whir_kernels.cu");
    run(&mut cmd);

    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=dylib=whir_prover_cuda");
    println!("cargo:library={}", library.display());
}

fn cuda_command(nvcc: &OsStr, architectures: &[String]) -> Command {
    let mut command = Command::new(nvcc);
    command.args([
        "--std=c++17",
        "--cudart=static",
        "--default-stream=per-thread",
        "-O3",
        "-lineinfo",
        "--compiler-options=-fPIC",
    ]);
    // Emit native cubins for every selected architecture (`sm_80`, `sm_90`, `sm_120`, ...).
    for architecture in architectures {
        command.arg(format!(
            "-gencode=arch=compute_{architecture},code=sm_{architecture}"
        ));
    }
    command
}

fn run(command: &mut Command) {
    let status = command
        .status()
        .unwrap_or_else(|error| panic!("{command:?}: {error}"));
    assert!(status.success(), "{command:?} failed with {status}");
}

fn nvcc_path() -> OsString {
    env::var_os("NVCC")
        .or_else(|| {
            let root = env::var_os("CUDA_HOME").or_else(|| env::var_os("CUDA_PATH"))?;
            let path = PathBuf::from(root).join("bin/nvcc");
            path.is_file().then(|| path.into_os_string())
        })
        .unwrap_or_else(|| "nvcc".into())
}

fn cuda_library_directories(nvcc: &OsStr, target_arch: &str) -> Vec<PathBuf> {
    let root = env::var_os("CUDA_HOME")
        .or_else(|| env::var_os("CUDA_PATH"))
        .map(PathBuf::from)
        .or_else(|| {
            let nvcc = Path::new(nvcc);
            nvcc.is_absolute()
                .then(|| nvcc.parent()?.parent().map(Path::to_path_buf))
                .flatten()
        })
        .unwrap_or_else(|| PathBuf::from("/usr/local/cuda"));
    let target_triple = if target_arch == "aarch64" {
        "targets/sbsa-linux/lib"
    } else {
        "targets/x86_64-linux/lib"
    };
    vec![root.join("lib64"), root.join(target_triple)]
}

fn cuda_architectures(nvcc: &OsStr) -> Vec<String> {
    let output = command_output(nvcc, &["--list-gpu-code"]).unwrap_or_default();
    let supported_raw = String::from_utf8_lossy(&output);
    let supported: Vec<_> = supported_raw
        .split_whitespace()
        .filter_map(|code| code.strip_prefix("sm_"))
        .map(|code| code.strip_suffix('a').unwrap_or(code))
        .filter(|code| code.chars().all(|c| c.is_ascii_digit()))
        .collect();

    let selected = env::var("WHIR_CUDA_ARCHS")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            env::var("MULTI_STARK_CUDA_ARCHS")
                .ok()
                .filter(|s| !s.trim().is_empty())
        })
        .or_else(detect_nvidia_architectures)
        .expect(
            "no NVIDIA GPU detected; set WHIR_CUDA_ARCHS or MULTI_STARK_CUDA_ARCHS (e.g. 80,90,120)",
        );

    let architectures: Vec<String> = selected
        .split(',')
        .map(str::trim)
        .filter(|arch| !arch.is_empty())
        .map(|arch| {
            arch.strip_prefix("sm_")
                .or_else(|| arch.strip_prefix("compute_"))
                .unwrap_or(arch)
                .to_owned()
        })
        .collect();

    assert!(
        !architectures.is_empty(),
        "WHIR_CUDA_ARCHS / MULTI_STARK_CUDA_ARCHS must not be empty"
    );
    for arch in &architectures {
        assert!(
            (2..=3).contains(&arch.len()) && arch.chars().all(|c| c.is_ascii_digit()),
            "invalid CUDA architecture {arch:?}; expected numeric compute capabilities such as 80,90,120"
        );
        assert!(
            supported.is_empty() || supported.contains(&arch.as_str()),
            "nvcc does not support CUDA architecture sm_{arch}"
        );
    }
    architectures
}

fn command_output(program: impl AsRef<OsStr>, args: &[&str]) -> Option<Vec<u8>> {
    let output = Command::new(program).args(args).output().ok()?;
    output.status.success().then_some(output.stdout)
}

fn detect_nvidia_architectures() -> Option<String> {
    let output = command_output(
        "nvidia-smi",
        &["--query-gpu=compute_cap", "--format=csv,noheader"],
    )?;
    let capabilities = String::from_utf8(output).ok()?;
    let mut architectures: Vec<_> = capabilities
        .lines()
        .map(|line| {
            line.chars()
                .filter(|c| c.is_ascii_digit())
                .collect::<String>()
        })
        .filter(|arch| !arch.is_empty())
        .collect();
    architectures.sort_unstable();
    architectures.dedup();
    (!architectures.is_empty()).then(|| architectures.join(","))
}
