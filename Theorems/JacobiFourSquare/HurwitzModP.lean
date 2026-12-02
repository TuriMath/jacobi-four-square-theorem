import Theorems.JacobiFourSquare.HurwitzHecke

/-!
# The Hurwitz order modulo an odd prime (Euler)

`Ψ : H → M₂(𝔽_p)`: reduce mod `p` into `ℍ[𝔽_p]`, then split `ℍ[𝔽_p] ≅ M₂(𝔽_p)` using
`a² + b² = -1`.  `Ψ` is multiplicative, surjective, `Ψ x = 0 ↔ p ∣ x`, `det Ψ x = N x`.
-/

namespace TuriMath.JacobiFourSquare

open Quaternion Classical

/-- Doubled coordinate as an integer. -/
def dc (q : ℚ) : ℤ := (2 * q).num

lemma dc_half (a t : ℤ) : dc ((a : ℚ) + (t : ℚ) / 2) = 2 * a + t := by
  have : (2 * ((a : ℚ) + (t : ℚ) / 2)) = ((2 * a + t : ℤ) : ℚ) := by push_cast; ring
  rw [dc, this, Rat.num_intCast]

section
variable (p : ℕ) [hp : Fact p.Prime]

/-- Reduction mod `p` of (Hurwitz) rational quaternions. -/
noncomputable def red (x : ℍ[ℚ]) : ℍ[ZMod p] :=
  ⟨(dc x.re : ZMod p) * 2⁻¹, (dc x.imI : ZMod p) * 2⁻¹, (dc x.imJ : ZMod p) * 2⁻¹,
    (dc x.imK : ZMod p) * 2⁻¹⟩

lemma red_ofZ (a : Fin 4 → ℤ) (t : ℤ) :
    red p (ofZ a t) = ⟨((2 * a 0 + t : ℤ) : ZMod p) * 2⁻¹, ((2 * a 1 + t : ℤ) : ZMod p) * 2⁻¹,
      ((2 * a 2 + t : ℤ) : ZMod p) * 2⁻¹, ((2 * a 3 + t : ℤ) : ZMod p) * 2⁻¹⟩ := by
  simp only [red, ofZ_re, ofZ_imI, ofZ_imJ, ofZ_imK, dc_half]

variable {p}

lemma two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
  exact hp2 this

lemma red_mul (hp2 : p ≠ 2) {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) :
    red p (x * y) = red p x * red p y := by
  have h2 := two_ne_zero' hp2
  obtain ⟨a, t, rfl⟩ := hx
  obtain ⟨b, s, rfl⟩ := hy
  rw [ofZ_mul, red_ofZ, red_ofZ, red_ofZ]
  ext <;> simp [mulA, mulT, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> field_simp <;> ring

lemma red_add {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) :
    red p (x + y) = red p x + red p y := by
  obtain ⟨a, t, rfl⟩ := hx
  obtain ⟨b, s, rfl⟩ := hy
  have : ofZ a t + ofZ b s = ofZ (a + b) (t + s) := by ext <;> simp <;> ring
  rw [this, red_ofZ, red_ofZ, red_ofZ]
  ext <;> simp <;> ring

lemma red_sub {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) :
    red p (x - y) = red p x - red p y := by
  have := red_add (p := p) (hurwitz.sub_mem hx hy) hy
  rw [sub_add_cancel] at this
  rw [this]; abel

lemma red_natCast_self : red p (p : ℍ[ℚ]) = 0 := by
  have : (p : ℍ[ℚ]) = ofZ ![(p : ℤ), 0, 0, 0] 0 := by ext <;> simp
  rw [this, red_ofZ]
  ext <;> simp

lemma red_surj (hp2 : p ≠ 2) (q : ℍ[ZMod p]) : ∃ x ∈ hurwitz, red p x = q := by
  have h2 := two_ne_zero' hp2
  refine ⟨ofZ ![(q.re.val : ℤ), (q.imI.val : ℤ), (q.imJ.val : ℤ), (q.imK.val : ℤ)] 0,
    ⟨_, _, rfl⟩, ?_⟩
  rw [red_ofZ]
  ext <;> simp <;> field_simp

lemma halfQ_mem {v : Fin 4 → ℤ} (hv : ∀ i, v i % 2 = v 0 % 2) : halfQ v ∈ hurwitz := by
  have e : ∀ i, v i = 2 * ((v i - v 0 % 2) / 2) + v 0 % 2 := fun i => by
    have := hv i; omega
  refine ⟨![(v 0 - v 0 % 2) / 2, (v 1 - v 0 % 2) / 2, (v 2 - v 0 % 2) / 2,
    (v 3 - v 0 % 2) / 2], v 0 % 2, ?_⟩
  ext <;> simp [halfQ]
  · conv_lhs => rw [e 0]
    push_cast; ring
  · conv_lhs => rw [e 1]
    push_cast; ring
  · conv_lhs => rw [e 2]
    push_cast; ring
  · conv_lhs => rw [e 3]
    push_cast; ring

lemma ldvd_of_red_eq_zero (hp2 : p ≠ 2) {x : ℍ[ℚ]} (hx : x ∈ hurwitz) (h : red p x = 0) :
    LDvd (p : ℍ[ℚ]) x := by
  have h2 := two_ne_zero' hp2
  obtain ⟨a, t, rfl⟩ := hx
  rw [red_ofZ] at h
  have hc : ∀ i, (p : ℤ) ∣ 2 * a i + t := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 := congrArg (·.re) h; have h1 := congrArg (·.imI) h
    have h2' := congrArg (·.imJ) h; have h3 := congrArg (·.imK) h
    have h0' : ((2 * a 0 + t : ℤ) : ZMod p) = 0 := by simpa [h2] using h0
    have h1' : ((2 * a 1 + t : ℤ) : ZMod p) = 0 := by simpa [h2] using h1
    have h2'' : ((2 * a 2 + t : ℤ) : ZMod p) = 0 := by simpa [h2] using h2'
    have h3' : ((2 * a 3 + t : ℤ) : ZMod p) = 0 := by simpa [h2] using h3
    fin_cases i
    · exact h0'
    · exact h1'
    · exact h2''
    · exact h3'
  choose m hm using hc
  have hodd : Odd (p : ℤ) := by
    rcases hp.out.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · exact_mod_cast h
  have hpar : ∀ i, m i % 2 = m 0 % 2 := by
    intro i
    have : (p : ℤ) * (m i - m 0) = 2 * (a i - a 0) := by rw [mul_sub, ← hm, ← hm]; ring
    have he : Even ((p : ℤ) * (m i - m 0)) := ⟨a i - a 0, by rw [this]; ring⟩
    rcases Int.even_mul.mp he with h' | h'
    · exact absurd h' (Int.not_even_iff_odd.mpr hodd)
    · obtain ⟨r, hr⟩ := h'; omega
  refine ⟨halfQ m, halfQ_mem hpar, ?_⟩
  have hm' : ∀ i, ((2 * a i + t : ℤ) : ℚ) = (p : ℚ) * m i := fun i => by
    rw [hm i]; push_cast; ring
  ext <;> simp [halfQ]
  · have := hm' 0; push_cast at this; linarith
  · have := hm' 1; push_cast at this; linarith
  · have := hm' 2; push_cast at this; linarith
  · have := hm' 3; push_cast at this; linarith

lemma normSq_red {x : ℍ[ℚ]} (hp2 : p ≠ 2) (hx : x ∈ hurwitz) {n : ℕ} (hn : normSq x = n) :
    normSq (red p x) = (n : ZMod p) := by
  have h2 := two_ne_zero' hp2
  obtain ⟨a, t, rfl⟩ := hx
  rw [normSq_ofZ] at hn
  have hn' : nrmZ a t = n := by exact_mod_cast hn
  rw [red_ofZ, normSq_def']
  have : ((n : ℤ) : ZMod p) = (n : ZMod p) := by simp
  rw [← this, ← hn']
  simp [nrmZ]
  field_simp
  ring

end

end TuriMath.JacobiFourSquare
