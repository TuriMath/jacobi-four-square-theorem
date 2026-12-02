import Mathlib

/-!
# The Hurwitz order inside `ℍ[ℚ]` (Euler)

`ofZ a t = a + t·h` with `a ∈ ℤ⁴` and `h = (1 + i + j + k) / 2`.  The Hurwitz order is the set of
such elements; it is a subring, closed under `star`, with integral norms, and it is (left and
right) Euclidean for the norm.
-/

namespace TuriMath.JacobiFourSquare

open Quaternion

/-- `a + t·h`, `h = (1+i+j+k)/2`. -/
def ofZ (a : Fin 4 → ℤ) (t : ℤ) : ℍ[ℚ] :=
  ⟨a 0 + t / 2, a 1 + t / 2, a 2 + t / 2, a 3 + t / 2⟩

@[simp] lemma ofZ_re (a : Fin 4 → ℤ) (t : ℤ) : (ofZ a t).re = a 0 + t / 2 := rfl
@[simp] lemma ofZ_imI (a : Fin 4 → ℤ) (t : ℤ) : (ofZ a t).imI = a 1 + t / 2 := rfl
@[simp] lemma ofZ_imJ (a : Fin 4 → ℤ) (t : ℤ) : (ofZ a t).imJ = a 2 + t / 2 := rfl
@[simp] lemma ofZ_imK (a : Fin 4 → ℤ) (t : ℤ) : (ofZ a t).imK = a 3 + t / 2 := rfl

/-- Integer coefficients of the product `(a + t h)(b + s h)`. -/
def mulA (a : Fin 4 → ℤ) (t : ℤ) (b : Fin 4 → ℤ) (s : ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 + s * (-a 1 - a 2 - a 3)
      + t * (-b 1 - b 2 - b 3) - t * s,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2 + s * (-a 3) + t * (-b 2),
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1 + s * (-a 1) + t * (-b 3),
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0 + s * (-a 2) + t * (-b 1)]

def mulT (a : Fin 4 → ℤ) (t : ℤ) (b : Fin 4 → ℤ) (s : ℤ) : ℤ :=
  s * (a 0 + a 1 + a 2 + a 3) + t * (b 0 + b 1 + b 2 + b 3) + t * s

lemma ofZ_mul (a : Fin 4 → ℤ) (t : ℤ) (b : Fin 4 → ℤ) (s : ℤ) :
    ofZ a t * ofZ b s = ofZ (mulA a t b s) (mulT a t b s) := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    mulA, mulT] <;> ring

/-- The Hurwitz order. -/
def hurwitz : Subring ℍ[ℚ] where
  carrier := {x | ∃ a t, x = ofZ a t}
  mul_mem' := by
    rintro _ _ ⟨a, t, rfl⟩ ⟨b, s, rfl⟩
    exact ⟨_, _, ofZ_mul a t b s⟩
  one_mem' := ⟨![1, 0, 0, 0], 0, by ext <;> simp [ofZ]⟩
  add_mem' := by
    rintro _ _ ⟨a, t, rfl⟩ ⟨b, s, rfl⟩
    exact ⟨a + b, t + s, by ext <;> simp <;> ring⟩
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, t, rfl⟩
    exact ⟨-a, -t, by ext <;> simp <;> ring⟩

lemma mem_hurwitz {x : ℍ[ℚ]} : x ∈ hurwitz ↔ ∃ a t, x = ofZ a t := Iff.rfl

lemma star_mem {x : ℍ[ℚ]} (hx : x ∈ hurwitz) : star x ∈ hurwitz := by
  obtain ⟨a, t, rfl⟩ := hx
  exact ⟨![a 0 + t, -a 1, -a 2, -a 3], -t, by ext <;> simp <;> ring⟩

lemma natCast_mem_hurwitz (n : ℕ) : (n : ℍ[ℚ]) ∈ hurwitz := _root_.natCast_mem hurwitz n

/-- The norm of `a + t h` as an integer. -/
def nrmZ (a : Fin 4 → ℤ) (t : ℤ) : ℤ :=
  a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + t * (a 0 + a 1 + a 2 + a 3) + t ^ 2

lemma normSq_ofZ (a : Fin 4 → ℤ) (t : ℤ) : normSq (ofZ a t) = (nrmZ a t : ℚ) := by
  rw [normSq_def']; simp [ofZ, nrmZ]; ring

lemma nrmZ_nonneg (a : Fin 4 → ℤ) (t : ℤ) : 0 ≤ nrmZ a t := by
  have h := normSq_ofZ a t
  have : (0 : ℚ) ≤ normSq (ofZ a t) := normSq_nonneg
  exact_mod_cast h ▸ this

/-- Hurwitz elements have natural-number norms. -/
lemma normSq_nat {x : ℍ[ℚ]} (hx : x ∈ hurwitz) : ∃ m : ℕ, normSq x = m := by
  obtain ⟨a, t, rfl⟩ := hx
  refine ⟨(nrmZ a t).toNat, ?_⟩
  have := Int.toNat_of_nonneg (nrmZ_nonneg a t)
  rw [normSq_ofZ]; exact_mod_cast this.symm

/-- Twice the real part of a Hurwitz element is an integer. -/
lemma two_re_int {x : ℍ[ℚ]} (hx : x ∈ hurwitz) : ∃ m : ℤ, 2 * x.re = m := by
  obtain ⟨a, t, rfl⟩ := hx
  exact ⟨2 * a 0 + t, by simp; ring⟩

/-! ## Rounding: every rational quaternion is within norm `< 1` of a Hurwitz element -/

private lemma round_err (q : ℚ) : (q - round q) ^ 2 ≤ 1 / 4 := by
  have h := abs_sub_round q
  have h0 : 0 ≤ |q - round q| := abs_nonneg _
  have : (q - round q) ^ 2 = |q - round q| ^ 2 := (sq_abs _).symm
  rw [this]; nlinarith

lemma exists_near (z : ℍ[ℚ]) : ∃ q ∈ hurwitz, normSq (z - q) < 1 := by
  set r : Fin 4 → ℤ := ![round z.re, round z.imI, round z.imJ, round z.imK] with hr
  have e0 := round_err z.re; have e1 := round_err z.imI
  have e2 := round_err z.imJ; have e3 := round_err z.imK
  by_cases hlt : (z.re - round z.re) ^ 2 + (z.imI - round z.imI) ^ 2 +
      (z.imJ - round z.imJ) ^ 2 + (z.imK - round z.imK) ^ 2 < 1
  · refine ⟨ofZ r 0, ⟨r, 0, rfl⟩, ?_⟩
    rw [normSq_def']
    simpa [ofZ, hr] using hlt
  · -- all errors are `±1/2`, so `z` itself is Hurwitz
    push Not at hlt
    have f0 : (z.re - round z.re) ^ 2 = 1 / 4 := by linarith
    have f1 : (z.imI - round z.imI) ^ 2 = 1 / 4 := by linarith
    have f2 : (z.imJ - round z.imJ) ^ 2 = 1 / 4 := by linarith
    have f3 : (z.imK - round z.imK) ^ 2 = 1 / 4 := by linarith
    have half : ∀ q : ℚ, (q - round q) ^ 2 = 1 / 4 → ∃ m : ℤ, q = m + 1 / 2 := by
      intro q hq
      have : (q - round q - 1 / 2) * (q - round q + 1 / 2) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨round q, by linarith⟩
      · exact ⟨round q - 1, by push_cast; linarith⟩
    obtain ⟨m0, h0⟩ := half _ f0; obtain ⟨m1, h1⟩ := half _ f1
    obtain ⟨m2, h2⟩ := half _ f2; obtain ⟨m3, h3⟩ := half _ f3
    refine ⟨z, ⟨![m0, m1, m2, m3], 1, ?_⟩, by simp⟩
    ext <;> simp [h0, h1, h2, h3]

/-- Left division with remainder: `x = y * q + r`, `N r < N y`. -/
lemma exists_div_left {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) (h0 : y ≠ 0) :
    ∃ q ∈ hurwitz, x - y * q ∈ hurwitz ∧ normSq (x - y * q) < normSq y := by
  obtain ⟨q, hq, hlt⟩ := exists_near (y⁻¹ * x)
  refine ⟨q, hq, hurwitz.sub_mem hx (hurwitz.mul_mem hy hq), ?_⟩
  have : x - y * q = y * (y⁻¹ * x - q) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rw [this, map_mul]
  have hy' : 0 < normSq y := lt_of_le_of_ne normSq_nonneg (fun h => h0 (normSq_eq_zero.mp h.symm))
  nlinarith

/-- Right division with remainder: `x = q * y + r`, `N r < N y`. -/
lemma exists_div_right {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) (h0 : y ≠ 0) :
    ∃ q ∈ hurwitz, x - q * y ∈ hurwitz ∧ normSq (x - q * y) < normSq y := by
  obtain ⟨q, hq, hlt⟩ := exists_near (x * y⁻¹)
  refine ⟨q, hq, hurwitz.sub_mem hx (hurwitz.mul_mem hq hy), ?_⟩
  have : x - q * y = (x * y⁻¹ - q) * y := by
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ h0, mul_one]
  rw [this, map_mul]
  have hy' : 0 < normSq y := lt_of_le_of_ne normSq_nonneg (fun h => h0 (normSq_eq_zero.mp h.symm))
  nlinarith

end TuriMath.JacobiFourSquare
