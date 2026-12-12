# e8-voronoi-llm

`E₈` Voronoi lattice quantization paired with Walsh-Hadamard spike flattening for 2-bit weight packing and rate-distortion benchmarking against scalar cubic `ℤ⁸` quantization:

- Exact `E₈` Conway-Sloane nearest-point Voronoi encoder/decoder and `H₈` orthogonal energy preservation.
- Analytical and empirical shaping gain (`G(ℤ⁸) / G(E₈) > 1.1625`, `> 0.65 dB`) plus bit-packed 7B/8B VRAM roofs.

## Verify

```sh
cargo test -p e8-voronoi-llm
```
