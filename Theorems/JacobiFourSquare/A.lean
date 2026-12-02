import Mathlib

/-!
# Jacobi's four-square theorem: statement A (Noether)

Source: Wikipedia, "Jacobi's four-square theorem", section "Theorem" (quoted in
TuriMath/jacobi-four-square-theorem#1). Jacobi 1829/1834; Grosswald (1985), Ch. 3.
-/

namespace TuriMath.JacobiFourSquare.A

/-- `r4 n`: the number of ordered quadruples of integers `(v 0, v 1, v 2, v 3)` with
`v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = n`.

Choices:
* `Fin 4 → ℤ`, not a multiset or `ℕ`-valued tuple: the source says two representations differ
  "if their terms are in different order or if the integer being squared (not just the square)
  is different", so order and signs both count.
* `Nat.card` of the subtype: the set is finite for every `n`; if it were not, `Nat.card` would
  be `0` and the statement below would be false (its right-hand sides are positive), never
  vacuously true. -/
noncomputable def r4 (n : ℕ) : ℕ :=
  Nat.card {v : Fin 4 → ℤ // ∑ i, v i ^ 2 = (n : ℤ)}

/-- **Jacobi's four-square theorem.**

Source → Lean, one line each:
* "a given positive integer n"                    → `∀ n : ℕ, 0 < n → …`
* "the number of ways to represent n as the sum of four squares" (of integers, ordered,
  signs distinct)                                  → `r4 n`
* "eight times the sum of the divisors of n if n is odd"
                                                   → `Odd n → r4 n = 8 * ∑ m ∈ n.divisors, m`
* "24 times the sum of the odd divisors of n if n is even"
                                                   → `Even n → r4 n = 24 * ∑ m ∈ n.divisors with Odd m, m`
* "divisors" = positive divisors                   → `Nat.divisors` (positive divisors of `n ≠ 0`)
* `m ∣ n, m odd`                                   → filter `Odd` on `n.divisors`

`n = 0` is excluded: the source speaks of positive integers. -/
def Statement : Prop :=
  ∀ n : ℕ, 0 < n →
    (Odd n → r4 n = 8 * ∑ m ∈ n.divisors, m) ∧
    (Even n → r4 n = 24 * ∑ m ∈ n.divisors with Odd m, m)

/-! ## Sanity section

The only hypothesis is `0 < n` (the parity conditions select the case). Both cases are inhabited. -/

example : ∃ n : ℕ, 0 < n ∧ Odd n := ⟨1, by norm_num, by decide⟩
example : ∃ n : ℕ, 0 < n ∧ Even n := ⟨2, by norm_num, by decide⟩

/-- The source's three example representations of `1` are solutions and pairwise distinct
(order and sign both matter). -/
example :
    let a : Fin 4 → ℤ := ![1, 0, 0, 0]
    let b : Fin 4 → ℤ := ![0, 1, 0, 0]
    let c : Fin 4 → ℤ := ![-1, 0, 0, 0]
    (∑ i, a i ^ 2 = 1 ∧ ∑ i, b i ^ 2 = 1 ∧ ∑ i, c i ^ 2 = 1) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide

/-- Right-hand sides on small cases: `r4 1 = 8`, `r4 2 = 24`, `r4 4 = 24` (odd divisors of 4: {1}). -/
example : 8 * ∑ m ∈ (1 : ℕ).divisors, m = 8 := by decide
example : 24 * ∑ m ∈ (2 : ℕ).divisors with Odd m, m = 24 := by decide
example : 24 * ∑ m ∈ (4 : ℕ).divisors with Odd m, m = 24 := by decide

end TuriMath.JacobiFourSquare.A
