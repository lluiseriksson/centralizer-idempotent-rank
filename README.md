# Exact Rank of T(X, P, S) and Centralizers of Idempotents C(e) in T(X)

Author: Lluis Eriksson (Eriksson Lab)

Complete unconditional closed-form resolution of all four open problems posed by J. Araujo, W. Bentz, J. D. Mitchell, and C. Schneider in *The rank of the semigroup of transformations stabilising a partition of a finite set*, Math. Proc. Cambridge Philos. Soc. 159 (2015), no. 2, 339 to 353 (arXiv:1404.1598).

## Main Result

For any finite nonempty set X, partition P with distinct block sizes B = {b_1 < ... < b_r} (t blocks of size 1, u blocks of size 2, p distinct sizes >= 3 of multiplicity >= 2, q distinct sizes >= 3 of multiplicity 1), section S of P, K = p + q, and L = |{s in B : s >= 2, s - 1 not in B}|:

- `rank(U) = 1` if `|U| <= 2`, else `max(2, 2p + q + g(u) + g(t))`
- `rank(Sigma : U) = K + L + r - 1`
- `rank(T : Sigma) = r(r - 1)/2 + p + g(u) + g(t)`
- `rank(T(X, P, S)) = rank(C(e)) = rank(U) + rank(Sigma : U) + rank(T : Sigma)`

where `g(0) = g(1) = 0` and `g(a) = 1` for `a >= 2`.

## Verification Layers

1. `paper/main.tex` / `paper/main.pdf`: complete analytical proofs across all finite partitions (including self-contained 2-generation proof for `S_a wr S_m` for all `a, m >= 2`).
2. `scripts/verify_zero_float.py`: AST-pure exact integer/tuple verification (`(0, 0, 0)` float constructs).
3. `scripts/hp_check.py`: 50-digit `mpmath` cross-verification of cardinalities, product-sum identities, and ratios.
4. `tests/test_rank.py`: pytest suite run with `-W error`.
5. `lean/CentralizerRank/Basic.lean`: 59 audited public theorems in pure `Init` Lean 4.36.0 (`-DwarningAsError=true`, axioms within `{propext, Classical.choice, Quot.sound}`, checked by `leanchecker --fresh`).
6. `scripts/check_tex_parity.py`: strict parity checker between `paper/main.tex`, `data/verification_summary.json`, and Lean declarations.

## Reproducing Locally

```bash
sha256sum -c SHA256SUMS
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -W error tests/
python scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh CentralizerRank
```

## License

MIT License (see `LICENSE`).
