import Mathlib

/-!
# Jacobi's four-square theorem: statement B (Gauss, blind formalizer)

Source (Wikipedia, "Jacobi's four-square theorem", section "Theorem", quoted on
TuriMath/jacobi-four-square-theorem#1), mapped line by line:

* "the number of ways to represent `n` as the sum of four squares", `r₄(n)`:
  `r4 n`, the number of integer quadruples `(a, b, c, d)` with
  `a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n`, counted inside the box `[-n, n]⁴`.
  (Every solution lies in the box: `a ^ 2 ≤ n` forces `|a| ≤ n`.)
* "two representations are considered different if their terms are in different
  order or if the integer being squared is different": we count ordered tuples
  of integers `a b c d : ℤ`, so `(1,0,0,0)`, `(0,1,0,0)`, `(-1,0,0,0)` are three
  different points (checked below: `r4 1 = 8`).
* "the sum of the divisors of `n`": `divSum n`, the sum of `m` over
  `1 ≤ m ≤ n` with `m ∣ n` (positive divisors).
* "the sum of the odd divisors of `n`": `oddDivSum n`, the same sum restricted to
  `m % 2 = 1`.
* "eight times ... if `n` is odd": `n % 2 = 1 → r4 n = 8 * divSum n`.
* "24 times ... if `n` is even": `n % 2 = 0 → r4 n = 24 * oddDivSum n`.
* "a given positive integer `n`" (lead): `∀ n : ℕ, 0 < n → ...`.
-/

namespace TuriMath.JacobiFourSquare.B

/-- Integer quadruples in the box `[-n, n]⁴`. -/
def box (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ
    Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- `r₄(n)`: the number of ordered integer quadruples `(a, b, c, d)` with
`a² + b² + c² + d² = n`. -/
def r4 (n : ℕ) : ℕ :=
  ((box n).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = (n : ℤ))).card

/-- Sum of the positive divisors of `n`. -/
def divSum (n : ℕ) : ℕ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m ∣ n), m

/-- Sum of the positive odd divisors of `n`. -/
def oddDivSum (n : ℕ) : ℕ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m => m ∣ n ∧ m % 2 = 1), m

/-- Jacobi's four-square theorem, two-case form. -/
def Statement : Prop :=
  ∀ n : ℕ, 0 < n →
    (n % 2 = 1 → r4 n = 8 * divSum n) ∧
    (n % 2 = 0 → r4 n = 24 * oddDivSum n)

/-! ## Sanity section -/

/-- The only hypothesis, `0 < n`, can hold, in both parity cases. -/
example : ∃ n : ℕ, 0 < n ∧ n % 2 = 1 := ⟨1, by norm_num, by norm_num⟩
example : ∃ n : ℕ, 0 < n ∧ n % 2 = 0 := ⟨2, by norm_num, by norm_num⟩

/-- The quote's example: `1 = 1² + 0² + 0² + 0²`, `0² + 1² + 0² + 0²`,
`(-1)² + 0² + 0² + 0²` are three distinct counted points. -/
example : ((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) ∈
    (box 1).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
      x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = ((1 : ℕ) : ℤ)) := by decide
example : ((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) ∈
    (box 1).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
      x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = ((1 : ℕ) : ℤ)) := by decide

/-! ## Concrete checks of both sides -/

-- n = 1 (odd): eight ways, as the quote says; 8 · σ(1) = 8.
example : r4 1 = 8 := by decide +kernel
example : 8 * divSum 1 = 8 := by decide

-- n = 2 (even): ±1 in two of four slots: 6 · 4 = 24; 24 · (odd divisors {1}) = 24.
example : r4 2 = 24 := by decide +kernel
example : 24 * oddDivSum 2 = 24 := by decide

-- n = 3 (odd): ±1 in three slots: 4 · 8 = 32; 8 · (1 + 3) = 32.
example : r4 3 = 32 := by decide +kernel
example : 8 * divSum 3 = 32 := by decide

-- n = 4 (even): (±2,0,0,0) gives 8, (±1,±1,±1,±1) gives 16, total 24; 24 · 1 = 24.
example : r4 4 = 24 := by decide +kernel
example : 24 * oddDivSum 4 = 24 := by decide

-- n = 6 (even, two odd divisors): 24 · (1 + 3) = 96.
example : r4 6 = 96 := by decide +kernel
example : 24 * oddDivSum 6 = 96 := by decide

-- The two cases are not vacuous for 1..4: the statement's instances hold.
example : (1 % 2 = 1 → r4 1 = 8 * divSum 1) ∧ (1 % 2 = 0 → r4 1 = 24 * oddDivSum 1) := by
  decide +kernel

end TuriMath.JacobiFourSquare.B
