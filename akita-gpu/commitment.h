#ifndef CERTIAKITA_GPU_COMMITMENT_H
#define CERTIAKITA_GPU_COMMITMENT_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Host pointers to canonical, little-endian 16-byte fp128 coefficients.
 * Lengths count coefficients. The rank-one setup uses the first d*cols
 * elements of matrix. Each of batch vectors supplies d*cols/planes
 * coefficients and produces d coefficients, contiguous in batch order.
 * mode 0 = position-major balanced planes; 1 = bit-major negative binary.
 * The caller must provide disjoint, correctly sized buffers. Use output
 * only on success. Errors: 1 invalid shape, 2 invalid coefficient,
 * 3 device/runtime failure. The call synchronizes before returning.
 * For A, pass a non-null retain to take ownership of the digit planes.
 * Release the returned handle once with akita_drop_digits.
 */
int akita_commit_stage(const void *matrix, size_t matrix_len,
                       const void *input, size_t input_len,
                       void *output, size_t output_len,
                       uint32_t d, uint32_t cols, uint32_t rows, uint32_t batch,
                       uint32_t bits, uint32_t planes, uint32_t mode, void **retain);
void akita_drop_digits(void *handle);

#ifdef __cplusplus
}
#endif
#endif
