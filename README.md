# Jacobi's four-square theorem

The number `r₄(n)` of ways to write a positive integer `n` as a sum of four squares of integers (order and signs count) is `8·σ(n)` if `n` is odd, and `24·∑_{m | n, m odd} m` if `n` is even.

**Source:** Wikipedia, "Jacobi's four-square theorem"; C. G. J. Jacobi, *Fundamenta nova* (1829); Grosswald, *Representations of Integers as Sums of Squares* (1985), Ch. 3.
**Status:** verified, Tier 3.

## What is checked

`Theorems/JacobiFourSquare/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The Hurwitz-quaternion proof (Mathlib has no triple product and no `Γ₀(4)` forms).

1. `Hurwitz.lean`: the number of Hurwitz quaternions of norm `n` is `r₄(n)` for even `n` and `3·r₄(n)` for odd `n`, so it suffices to show `R(n) = 24·(sum of odd divisors)`.
2. `HurwitzRing`/`HurwitzDiv`: the Hurwitz order as a subring of `ℍ[ℚ]`, Euclidean division by rounding, and gcd via a minimal-norm element. An `x` with `p | N(x)`, `p ∤ x` has a norm-`p` left divisor, unique up to the 24 units.
3. `HurwitzHecke`: double counting pairs by their product gives `R(p)R(m) + 24D = 24R(pm) + R(p)D`.
4. `HurwitzModP`/`HurwitzPrime`: reduce mod an odd prime `p` into `ℍ[𝔽_p] ≅ M₂(𝔽_p)`; norm-`p` elements up to units correspond to lines in `𝔽_p²`, so `R(p) = 24(p+1)`.
5. `Proof.lean`: `R(1) = R(2) = 24` by kernel `decide`, then strong induction with the Hecke identity.

Main Mathlib lemmas: `Quaternion.normSq`, `self_mul_star`, `QuaternionAlgebra.Basis.liftHom`, `ZMod.sq_add_sq`, `Matrix.exists_mulVec_eq_zero_iff`, `Projectivization.card'`, `Submodule.eq_of_le_of_finrank_eq`, `Finset.card_eq_sum_card_fiberwise`, `Nat.dvd_prime_pow`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
