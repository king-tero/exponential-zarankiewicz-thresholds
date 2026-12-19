# Prime numbers in proportional intervals

`import Thresholds.PrimeNear` exposes the following theorem.

```lean
theorem Thresholds.prime_near {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p : ℝ) ≤ (1 + ε) * x
```

The result holds for each fixed positive `ε`. It supplies no effective threshold. By the prime number theorem for Chebyshev's theta function, `θ x / x` tends to one and `θ ((1 + ε) * x) / x` tends to `1 + ε`. Eventually theta strictly increases between the two endpoints. Without a new prime the two finite sums would be equal.

## Provenance

The five files in `PNT/` adapt [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0), organized by Alex Kontorovich and Terence Tao. Revision `c39a751132c88b6e8080b74c74023fd95b3d8be0` used Lean and Mathlib 4.34.0. See `LICENSE` for Apache 2.0 and `CITATION.cff` for the original citation. The upstream proof of `WeakPNT` credits Stoll and the EulerProducts project.

| File | Source used |
| --- | --- |
| `Sobolev.lean` | Sobolev spaces, truncation and approximation |
| `Fourier.lean` | Fourier identities through upstream line 68 |
| `SmoothExistence.lean` | Smooth Urysohn function through line 44 |
| `Wiener.lean` | Wiener–Ikehara and the proof of `WeakPNT` through line 2464 |
| `Consequences.lean` | Selected arguments through `chebyshev_asymptotic` at line 185 |

The adaptation omits blueprint commands, unrelated lemmas and the unused alternative decay argument on lines 301–387 of the upstream `Wiener.lean`. It places declarations in `PNT`, scopes auxiliary rules locally, uses direct Mathlib identities for the Fourier character, and handles composition with natural casts, the floor asymptotic and logarithmic growth directly in Mathlib. The build needs no other source repository.

The SHA-256 of the upstream source archive is `4c2c8827fd053ceeeda40bbec6e2a534c654df0e0f1fabfcd8f673ce85078c01`. `UPSTREAM.sha256` records the original files before adaptation. To compare a local source snapshot, set `UPSTREAM` to the path of the unpacked upstream repository, then run the following from this directory.

```bash
hashes="$PWD/UPSTREAM.sha256"
(cd "$UPSTREAM" && sha256sum --check "$hashes")
```
