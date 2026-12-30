CXX ?= g++
NVCC ?= nvcc
ARCH ?= sm_120
PYTHON ?= python3
VECTORS := ../CryptixTest/CertiAkita/vectors/fp128_dense_14
CORPUS := build/fixture.bin
CPU := build/akita_cpu_bench
GPU := build/akita_gpu_bench
LIB := build/libakita_cuda.so
CUDA := $(NVCC) --std=c++17 --expt-relaxed-constexpr -arch=$(ARCH) -lineinfo -O3 -Xcompiler=-Wall,-Wextra $(NVCCFLAGS)
TEST_FLAGS := -std=c++17 -O2 -Wall -Wextra $(CXXFLAGS)

.PHONY: cpu gpu corpus test-cpu scaled test-scaled

cpu: $(CPU)
gpu: $(GPU)
scaled: $(LIB)
corpus: $(CORPUS)

build:
	mkdir -p $@

$(CORPUS): prepare.py $(VECTORS)/payload.bin $(VECTORS)/setup-samples.bin $(VECTORS)/row.bin $(VECTORS)/seed.bin | build
	$(PYTHON) prepare.py $@ --vectors $(VECTORS)

$(CPU): cpu.cpp commit.hpp | build
	$(CXX) -std=c++17 -O3 -march=native -DNDEBUG -fopenmp -Wall -Wextra $(CXXFLAGS) cpu.cpp -o $@

$(GPU): quickstart.cu commit.hpp | build
	$(CUDA) quickstart.cu -o $@

$(LIB): gpu.cu fold.cu sumcheck.cu commit.hpp commitment_digits.cuh commitment.h fold.h fp128.cuh | build
	$(CUDA) -Xcompiler=-fPIC --shared gpu.cu fold.cu sumcheck.cu -o $@

build/commitment_test: commitment_test.cpp $(LIB)
	$(CXX) $(TEST_FLAGS) $< -Lbuild -lakita_cuda -Wl,-rpath,'$$ORIGIN' -o $@

build/fold_test: fold_test.cpp $(LIB)
	$(CXX) $(TEST_FLAGS) $< -Lbuild -lakita_cuda -Wl,-rpath,'$$ORIGIN' -o $@

build/arith_test: commitment_test.cpp commitment.h fold.h commit.hpp commitment_digits.cuh | build
	$(CXX) $(TEST_FLAGS) -DAKITA_HOST_ONLY $< -o $@

test-scaled: build/commitment_test build/fold_test
	build/commitment_test
	build/fold_test
	$(PYTHON) test_sumcheck.py $(LIB)

test-cpu: cpu corpus build/arith_test
	build/arith_test
	$(CPU) $(CORPUS) 3 1
