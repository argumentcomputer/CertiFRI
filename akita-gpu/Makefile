CXX ?= g++
NVCC ?= nvcc
ARCH ?= sm_120
PYTHON ?= python3
VECTORS := ../CryptixTest/CertiAkita/vectors/fp128_dense_14
CORPUS := build/fixture.bin
CPU := build/akita_cpu_bench
GPU := build/akita_gpu_bench

.PHONY: cpu gpu corpus test-cpu

cpu: $(CPU)
gpu: $(GPU)
corpus: $(CORPUS)

build:
	mkdir -p $@

$(CORPUS): prepare.py $(VECTORS)/payload.bin $(VECTORS)/setup-samples.bin $(VECTORS)/row.bin $(VECTORS)/seed.bin | build
	$(PYTHON) prepare.py $@ --vectors $(VECTORS)

$(CPU): cpu.cpp commit.hpp | build
	$(CXX) -std=c++17 -O3 -march=native -DNDEBUG -fopenmp -Wall -Wextra $(CXXFLAGS) cpu.cpp -o $@

$(GPU): gpu.cu commit.hpp | build
	$(NVCC) --std=c++17 --expt-relaxed-constexpr -arch=$(ARCH) -lineinfo -O3 -Xcompiler=-Wall,-Wextra $(NVCCFLAGS) gpu.cu -o $@

test-cpu: cpu corpus
	$(CPU) $(CORPUS) 3 1
