//! Owned, deterministic main-trace sources. A producer allocates device memory
//! only for the workspace it declares to commitment admission.

use std::sync::Arc;

use crate::traits::Field;
use p3_matrix::{Matrix, dense::RowMajorMatrix};

/// A frozen source which reproduces the same canonical cells on every call.
pub trait TraceGenerator<F: Field>: Send + Sync {
    fn height(&self) -> usize;
    fn width(&self) -> usize;
    /// Fill contiguous rows, wrapping at the padded height for lookup halos.
    ///
    /// Must remain functional even when CUDA is enabled: host fallback paths
    /// (e.g., when a single LDE exceeds available VRAM) materialize via this
    /// method.
    fn write_rows(&self, first: usize, output: &mut [F]);

    /// Fill contiguous rows into an uninitialized slice, avoiding a prior
    /// zero-initialization pass over large host buffers. Implementations must
    /// initialize every element of `output` before returning.
    fn write_rows_uninit(&self, first: usize, output: &mut [core::mem::MaybeUninit<F>]) {
        for slot in output.iter_mut() {
            slot.write(F::ZERO);
        }
        // SAFETY: every element in `output` was initialized above, and
        // `MaybeUninit<F>` has the same layout as `F`.
        let init = unsafe {
            core::slice::from_raw_parts_mut(output.as_mut_ptr().cast::<F>(), output.len())
        };
        self.write_rows(first, init);
    }

    /// Fill a device tile synchronously on its owning device and calling stream.
    #[cfg(feature = "cuda")]
    fn write_device_rows(&self, output: crate::cuda::DeviceTraceView<'_>) -> Result<(), String>;

    /// Device scratch one `write_device_rows` call may allocate besides its
    /// output tile. Up to [`crate::cuda::MAX_CONCURRENT_LDES`] calls on
    /// different sources can run at once, and commitment admission reserves
    /// this for each.
    #[cfg(feature = "cuda")]
    fn device_workspace_bytes(&self) -> usize {
        0
    }

    /// Device bytes of the state [`Self::release_device`] frees, such as
    /// uploaded seeds; the next tile allocates it again. Generated sources of
    /// one batch are taken to share this state, so admission reserves the
    /// largest of them once rather than their sum.
    #[cfg(feature = "cuda")]
    fn device_state_bytes(&self) -> usize {
        0
    }

    /// Whether the state [`Self::device_state_bytes`] counts is on the
    /// device now, so that writing a tile allocates none of it.
    #[cfg(feature = "cuda")]
    fn device_state_resident(&self) -> bool {
        true
    }

    /// Free whatever the source keeps on `device_id` to serve tiles faster,
    /// such as seeds left resident between a commitment and the lookup pass
    /// that regenerates rows from them. Tiles must still be served afterwards.
    #[cfg(feature = "cuda")]
    fn release_device(&self, _device_id: i32) {}

    /// Returns an existing shared host matrix backing this generator, allowing
    /// recompute-tier commitments to reuse the `Arc` without allocating a
    /// second host copy.
    fn shared_host_matrix(&self) -> Option<Arc<RowMajorMatrix<F>>> {
        None
    }
}

#[derive(Clone)]
pub enum TraceSource<F: Field> {
    Host(RowMajorMatrix<F>),
    Generated(Arc<dyn TraceGenerator<F>>),
}

impl<F: Field> TraceSource<F> {
    pub fn height(&self) -> usize {
        match self {
            Self::Host(m) => m.height(),
            Self::Generated(g) => g.height(),
        }
    }

    pub fn width(&self) -> usize {
        match self {
            Self::Host(m) => m.width(),
            Self::Generated(g) => g.width(),
        }
    }

    pub fn materialize(self) -> RowMajorMatrix<F> {
        match self {
            Self::Host(m) => m,
            Self::Generated(g) => {
                let len = g
                    .height()
                    .checked_mul(g.width())
                    .expect("trace size overflow");
                let mut values: Vec<F> = Vec::with_capacity(len);
                g.write_rows_uninit(0, &mut values.spare_capacity_mut()[..len]);
                // SAFETY: `write_rows_uninit` initialized every element of `0..len`.
                unsafe {
                    values.set_len(len);
                }
                RowMajorMatrix::new(values, g.width())
            }
        }
    }

    /// Materializes this source into an `Arc<RowMajorMatrix<F>>`, reusing the
    /// generator's shared host matrix without copying when available.
    pub fn materialize_arc(self) -> Arc<RowMajorMatrix<F>> {
        match self {
            Self::Host(m) => Arc::new(m),
            Self::Generated(g) => g
                .shared_host_matrix()
                .unwrap_or_else(|| Arc::new(Self::Generated(g).materialize())),
        }
    }
}

impl<F: Field> From<RowMajorMatrix<F>> for TraceSource<F> {
    fn from(matrix: RowMajorMatrix<F>) -> Self {
        Self::Host(matrix)
    }
}

#[derive(Clone)]
pub struct PreparedWitness<F: Field> {
    pub traces: Vec<TraceSource<F>>,
    pub lookups: Vec<crate::lookup::LookupValues<F>>,
}

impl<F: Field> PreparedWitness<F> {
    /// Builds a lazy prepared witness from stage-1 trace sources without
    /// materializing [`crate::lookup::LookupValues`] upfront.
    ///
    /// Lookup expressions are evaluated on demand in bounded row chunks during
    /// stage-2 trace construction, producing proofs byte-identical to
    /// [`crate::system::SystemWitness::from_stage_1`].
    ///
    /// # Panics
    /// Panics if the number of traces differs from the number of circuits, or
    /// if an active circuit with a preprocessed trace receives a trace of a
    /// different height.
    pub fn from_stage_1_lazy<SC>(
        traces: Vec<TraceSource<F>>,
        system: &crate::system::System<SC>,
    ) -> Self
    where
        SC: crate::config::ProofConfig,
        SC::Pcs: crate::traits::Pcs<F = F>,
    {
        assert_eq!(
            traces.len(),
            system.circuits.len(),
            "expected one trace per circuit"
        );
        let lookups = traces
            .iter()
            .zip(&system.circuits)
            .enumerate()
            .map(|(i, (trace, circuit))| {
                let height = trace.height();
                if circuit.preprocessed_height != 0 && height != 0 {
                    assert_eq!(
                        height, circuit.preprocessed_height,
                        "circuit {i}: main trace height must equal preprocessed trace height"
                    );
                }
                let slot_widths: Vec<usize> = circuit
                    .graph
                    .lookups
                    .iter()
                    .map(|lookup| lookup.args.len())
                    .collect();
                crate::lookup::LookupValues::shape_only(height, &slot_widths)
            })
            .collect();
        Self { traces, lookups }
    }
}

impl<F: Field> From<crate::system::SystemWitness<F>> for PreparedWitness<F> {
    fn from(witness: crate::system::SystemWitness<F>) -> Self {
        Self {
            traces: witness.traces.into_iter().map(TraceSource::Host).collect(),
            lookups: witness.lookups,
        }
    }
}

/// Device bytes regenerating a trace through its generator will allocate now:
/// zero while the 1× device trace is already resident; otherwise the write
/// workspace plus `device_state_bytes` only when that shared state is not
/// currently resident on the device.
#[cfg(any(feature = "cuda", test))]
pub(crate) fn generator_regeneration_bytes(
    has_device_trace: bool,
    device_state_resident: bool,
    device_state_bytes: usize,
    device_workspace_bytes: usize,
) -> usize {
    if has_device_trace {
        return 0;
    }
    let state = if device_state_resident {
        0
    } else {
        device_state_bytes
    };
    state.saturating_add(device_workspace_bytes)
}

/// Whether pass-1 lookup headroom admission may call
/// `release_generator_device`. Preserving resident shared generator caches
/// while `protected_index.is_some()` and either the current job or a later job
/// in the shard still runs the graph lookup path prevents mid-shard PCIe
/// eviction/re-upload thrashing; pass-2 fallback (`protected_index == None`)
/// and all post-lookup phases always allow generator reclamation.
#[cfg(any(feature = "cuda", test))]
pub(crate) fn lookup_pass1_allow_generator_release(
    graph_path: bool,
    protected_index: Option<usize>,
    remaining_graph_jobs: bool,
) -> bool {
    !(protected_index.is_some() && (graph_path || remaining_graph_jobs))
}

#[cfg(test)]
mod tests {
    use super::{generator_regeneration_bytes, lookup_pass1_allow_generator_release};

    #[test]
    fn regeneration_bytes_excludes_already_resident_generator_state() {
        const STATE: usize = 24usize << 30;
        const WORKSPACE: usize = 1usize << 20;

        // 1× device trace resident: zero regeneration bytes regardless of generator state.
        assert_eq!(
            generator_regeneration_bytes(true, true, STATE, WORKSPACE),
            0
        );
        assert_eq!(
            generator_regeneration_bytes(true, false, STATE, WORKSPACE),
            0
        );

        // No 1× device trace, shared generator state resident: never double-count STATE.
        assert_eq!(generator_regeneration_bytes(false, true, STATE, 0), 0);
        assert_eq!(
            generator_regeneration_bytes(false, true, STATE, WORKSPACE),
            WORKSPACE
        );

        // No 1× device trace, generator state released: charge STATE + WORKSPACE.
        assert_eq!(generator_regeneration_bytes(false, false, STATE, 0), STATE);
        assert_eq!(
            generator_regeneration_bytes(false, false, STATE, WORKSPACE),
            STATE + WORKSPACE
        );

        // Saturating arithmetic on extreme sizes.
        assert_eq!(
            generator_regeneration_bytes(false, false, usize::MAX, WORKSPACE),
            usize::MAX
        );
    }

    #[test]
    fn lookup_pass1_preserves_generators_while_graph_jobs_remain() {
        // Pass-1 protected graph job: never release shared generator caches.
        assert!(!lookup_pass1_allow_generator_release(true, Some(0), true));
        assert!(!lookup_pass1_allow_generator_release(true, Some(0), false));

        // Pass-1 protected non-graph job (e.g., 0-lookup circuit) while later graph jobs remain:
        // still preserve shared generator caches.
        assert!(!lookup_pass1_allow_generator_release(false, Some(0), true));

        // Pass-1 protected non-graph job with no remaining graph jobs: safe to release.
        assert!(lookup_pass1_allow_generator_release(false, Some(0), false));

        // Unprotected (pass-2 fallback or post-lookup): always allow release.
        assert!(lookup_pass1_allow_generator_release(true, None, true));
        assert!(lookup_pass1_allow_generator_release(true, None, false));
        assert!(lookup_pass1_allow_generator_release(false, None, true));
        assert!(lookup_pass1_allow_generator_release(false, None, false));
    }
}
