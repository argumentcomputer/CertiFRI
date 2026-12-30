//! Run as an example in a disposable Akita 3bb2915 archive, see README.

#[path = "support/workspace_schedules.rs"]
mod workspace_schedules;

use akita_config::proof_optimized::fp128;
use akita_cpu_backend::{CpuBackend, DensePoly, GroupContext};
use akita_serialization::AkitaSerialize;
use jolt_field::CanonicalEncoding;
use std::{hint::black_box, sync::Arc, time::Instant};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = std::env::args_os().collect::<Vec<_>>();
    assert_eq!(args.len(), 3, "expected corpus and iteration count");
    let data = std::fs::read(&args[1])?;
    let count: usize = args[2].to_str().ok_or("invalid count")?.parse()?;
    assert!((1..=1000).contains(&count));
    assert_eq!(data.len(), 2_058_504);
    assert_eq!(&data[..8], b"AK14GPU1");
    let scheme = workspace_schedules::load_workspace_scheme::<fp128::Dense>(
        akita_params::ChunkedWitnessCfg::default_non_chunked(),
    )?;
    let setup = scheme.setup_prover(14, 1)?;
    let backend = Arc::new(CpuBackend::new(setup.expanded.clone())?);
    let mut timings: [_; 3] = std::array::from_fn(|_| Vec::with_capacity(count));
    for i in 0..3 * (count + 1) {
        let offset = 8 + (65_536 + (i % 3) * 21_040) * 16;
        let values = data[offset..offset + 16_384 * 16]
            .chunks_exact(16)
            .map(|b| fp128::Field::from_u128_reduced(u128::from_le_bytes(b.try_into().unwrap())))
            .collect::<Vec<_>>();
        let polynomial = DensePoly::from_field_evals(14, &values)?;
        let source = backend.import_source(vec![polynomial])?;
        let start = Instant::now();
        let output = black_box(backend.commit(
            scheme.schedules(),
            &source,
            GroupContext::scheduler_without_precommitted_groups(),
        )?);
        let elapsed = start.elapsed();
        let mut bytes = Vec::new();
        for x in output.committed_group.rows().coeffs() {
            x.serialize_uncompressed(&mut bytes)?;
        }
        assert_eq!(
            bytes.as_slice(),
            &data[offset + 21_024 * 16..offset + 21_040 * 16]
        );
        if i >= 3 {
            timings[i % 3].push(elapsed.as_secs_f64() * 1_000.0);
        }
    }
    for (case, times) in timings.iter_mut().enumerate() {
        times.sort_by(f64::total_cmp);
        println!(
            "rust_backend_commit case={case} iterations={count} median_ms={:.6} p95_ms={:.6}",
            times[count / 2],
            times[(95 * count).div_ceil(100) - 1]
        );
    }
    Ok(())
}
