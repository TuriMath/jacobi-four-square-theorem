import Theorems.JacobiFourSquare.HurwitzModP

/-!
# `R(p) = 24 (p + 1)` for odd primes `p` (Euler)

Norm-`p` Hurwitz elements, up to right units, correspond to lines in `𝔽_p²`
(column space of `Ψ π`, where `Ψ : H → M₂(𝔽_p)` is reduction mod `p`).
-/

namespace TuriMath.JacobiFourSquare

open Quaternion Classical Module Matrix

section
variable {p : ℕ} [hp : Fact p.Prime]

local notation "V" => (Fin 2 → ZMod p)
local notation "M2" => Matrix (Fin 2) (Fin 2) (ZMod p)

/-- Column space. -/
noncomputable def colSp (M : M2) : Submodule (ZMod p) V := LinearMap.range M.mulVecLin

lemma colSp_mul_le (M N : M2) : colSp (M * N) ≤ colSp M := by
  unfold colSp
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

lemma colSp_mul_unit (M N : M2) (hN : IsUnit N.det) : colSp (M * N) = colSp M := by
  refine le_antisymm (colSp_mul_le M N) ?_
  have : M = M * N * N⁻¹ := by rw [mul_assoc, Matrix.mul_nonsing_inv _ hN, mul_one]
  conv_lhs => rw [this]
  exact colSp_mul_le _ _

lemma exists_mul_of_colSp_le {M M' : M2} (h : colSp M' ≤ colSp M) : ∃ B, M' = M * B := by
  have hc : ∀ j, ∃ v : V, M *ᵥ v = M' *ᵥ Pi.single j 1 := fun j =>
    h ⟨Pi.single j 1, rfl⟩
  choose v hv using hc
  refine ⟨Matrix.of fun i j => v j i, ?_⟩
  ext i j
  have := congrFun (hv j) i
  rw [Matrix.mulVec_single_one] at this
  simp only [Matrix.col_apply] at this
  rw [← this]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma finrank_colSp_of_rank_one {M : M2} (h0 : M ≠ 0) (hdet : M.det = 0) :
    finrank (ZMod p) (colSp M) = 1 := by
  have hle : finrank (ZMod p) (colSp M) < 2 := by
    have hne : colSp M ≠ ⊤ := by
      intro htop
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp htop
      have hinj := LinearMap.injective_iff_surjective.mpr hsurj
      exact hv0 (hinj (by simpa using hv))
    have := Submodule.finrank_lt hne
    simpa using this
  have hpos : 0 < finrank (ZMod p) (colSp M) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    apply h0
    ext i j
    have : M *ᵥ Pi.single j 1 ∈ colSp M := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot, Matrix.mulVec_single_one] at this
    exact congrFun this i
  omega

end

/-! ## `Ψ` -/

section
variable {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) (hab : a ^ 2 + b ^ 2 = -1)

noncomputable def Psi (x : ℍ[ℚ]) : Matrix (Fin 2) (Fin 2) (ZMod p) := psi0 a b hab (red p x)

include hp2 in
lemma Psi_mul {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) :
    Psi a b hab (x * y) = Psi a b hab x * Psi a b hab y := by
  simp [Psi, red_mul hp2 hx hy, map_mul]

lemma Psi_sub {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) :
    Psi a b hab (x - y) = Psi a b hab x - Psi a b hab y := by
  simp [Psi, red_sub hx hy, map_sub]

include hp2 in
lemma Psi_surj (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : ∃ x ∈ hurwitz, Psi a b hab x = M := by
  obtain ⟨q, rfl⟩ := (psi0_bijective a b hab hp2).2 M
  obtain ⟨x, hx, rfl⟩ := red_surj hp2 q
  exact ⟨x, hx, rfl⟩

include hp2 in
lemma Psi_eq_zero_iff {x : ℍ[ℚ]} (hx : x ∈ hurwitz) :
    Psi a b hab x = 0 ↔ LDvd (p : ℍ[ℚ]) x := by
  constructor
  · intro h
    apply ldvd_of_red_eq_zero hp2 hx
    exact (psi0_injective a b hab hp2) (by rw [map_zero]; exact h)
  · rintro ⟨z, hz, rfl⟩
    rw [Psi_mul hp2 a b hab (natCast_mem_hurwitz p) hz]
    simp [Psi, red_natCast_self]

include hp2 in
lemma det_Psi {x : ℍ[ℚ]} (hx : x ∈ hurwitz) {n : ℕ} (hn : normSq x = n) :
    (Psi a b hab x).det = n := by
  rw [Psi, det_psi0, normSq_red hp2 hx hn]

/-! ## Counting -/

lemma not_ldvd_of_norm_p {π : ℍ[ℚ]} (hπ : π ∈ FH p) : ¬ LDvd (p : ℍ[ℚ]) π := by
  rw [mem_FH] at hπ
  rintro ⟨z, hz, rfl⟩
  obtain ⟨n, hn⟩ := normSq_nat hz
  have := hπ.2
  rw [map_mul, normSq_natCast, hn] at this
  have h1 : p * (p * n) = p * 1 := by
    have : ((p * (p * n) : ℕ) : ℚ) = ((p * 1 : ℕ) : ℚ) := by push_cast at this ⊢; linarith
    exact_mod_cast this
  have h2 := Nat.eq_of_mul_eq_mul_left hp.out.pos h1
  have : p ∣ 1 := ⟨n, h2.symm⟩
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)

include hp2 in
lemma line_finrank {π : ℍ[ℚ]} (hπ : π ∈ FH p) :
    finrank (ZMod p) (colSp (Psi a b hab π)) = 1 := by
  apply finrank_colSp_of_rank_one
  · intro h
    exact not_ldvd_of_norm_p hπ ((Psi_eq_zero_iff hp2 a b hab (mem_FH.mp hπ).1).mp h)
  · rw [det_Psi hp2 a b hab (mem_FH.mp hπ).1 (mem_FH.mp hπ).2]; simp

include hp2 in
/-- The fibre of the line map through `π0` is `π0 · units`. -/
lemma line_fiber {π0 : ℍ[ℚ]} (hπ0 : π0 ∈ FH p) :
    (FH p).filter (fun π => colSp (Psi a b hab π) = colSp (Psi a b hab π0)) =
      (FH 1).image (π0 * ·) := by
  have hπ0' := mem_FH.mp hπ0
  have hπ00 : π0 ≠ 0 := normSq_ne_zero_of_eq hp.out.pos hπ0'.2
  ext π
  simp only [Finset.mem_filter, Finset.mem_image, mem_FH]
  constructor
  · rintro ⟨⟨hπH, hπn⟩, hl⟩
    obtain ⟨B, hB⟩ := exists_mul_of_colSp_le hl.le
    obtain ⟨y, hy, rfl⟩ := Psi_surj hp2 a b hab B
    have hz : Psi a b hab (π - π0 * y) = 0 := by
      rw [Psi_sub a b hab hπH (hurwitz.mul_mem hπ0'.1 hy), Psi_mul hp2 a b hab hπ0'.1 hy, hB,
        sub_self]
    obtain ⟨z, hzH, hzeq⟩ := (Psi_eq_zero_iff hp2 a b hab
      (hurwitz.sub_mem hπH (hurwitz.mul_mem hπ0'.1 hy))).mp hz
    have hp' : (p : ℍ[ℚ]) = π0 * star π0 := by
      rw [self_mul_star, hπ0'.2, Quaternion.coe_natCast]
    set w := y + star π0 * z with hw
    have hwH : w ∈ hurwitz := hurwitz.add_mem hy (hurwitz.mul_mem (star_mem hπ0'.1) hzH)
    have hπw : π = π0 * w := by
      rw [hw, mul_add, ← mul_assoc, ← hp', ← hzeq]; abel
    have hwn : normSq w = 1 := by
      have := congrArg normSq hπw
      rw [map_mul, hπn, hπ0'.2] at this
      have hp'' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      field_simp at this
      linarith
    exact ⟨w, ⟨hwH, by simpa using hwn⟩, hπw.symm⟩
  · rintro ⟨u, ⟨huH, hun⟩, rfl⟩
    have hun' : normSq u = 1 := by simpa using hun
    refine ⟨⟨hurwitz.mul_mem hπ0'.1 huH, by rw [map_mul, hπ0'.2, hun', mul_one]⟩, ?_⟩
    rw [Psi_mul hp2 a b hab hπ0'.1 huH]
    apply colSp_mul_unit
    rw [det_Psi hp2 a b hab huH (n := 1) (by simpa using hun')]
    simp

include hp2 in
lemma card_line_fiber {π0 : ℍ[ℚ]} (hπ0 : π0 ∈ FH p) :
    ((FH p).filter (fun π => colSp (Psi a b hab π) = colSp (Psi a b hab π0))).card = 24 := by
  rw [line_fiber hp2 a b hab hπ0, Finset.card_image_of_injective _
    (mul_right_injective₀ (normSq_ne_zero_of_eq hp.out.pos (mem_FH.mp hπ0).2)), card_FH,
    hurwitzCount_one]

include hp2 in
/-- Every line is hit. -/
lemma line_surj (v : Fin 2 → ZMod p) (hv : v ≠ 0) :
    ∃ π ∈ FH p, colSp (Psi a b hab π) = Submodule.span (ZMod p) {v} := by
  set A : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of fun i j => if j = 0 then v i else 0
    with hA
  have hcolA : colSp A = Submodule.span (ZMod p) {v} := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨w 0, ?_⟩
      ext i
      simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨Pi.single 0 1, ?_⟩
      ext i
      simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨x, hx, hxA⟩ := Psi_surj hp2 a b hab A
  have hA0 : A ≠ 0 := by
    intro h
    apply hv
    ext i
    have := congrFun (congrFun h i) 0
    simpa [hA] using this
  have hnd : ¬ LDvd (p : ℍ[ℚ]) x := by
    intro h
    exact hA0 (hxA ▸ (Psi_eq_zero_iff hp2 a b hab hx).mpr h)
  obtain ⟨n, hn⟩ := normSq_nat hx
  have hdet : ((n : ℕ) : ZMod p) = 0 := by
    rw [← det_Psi hp2 a b hab hx hn, hxA, Matrix.det_fin_two]
    simp [hA]
  rw [ZMod.natCast_eq_zero_iff] at hdet
  obtain ⟨m, rfl⟩ := hdet
  obtain ⟨π, hπH, hπn, ⟨c, hc, hxc⟩, -⟩ := exists_norm_p_divisor hp.out hx hn hnd
  have hπ : π ∈ FH p := mem_FH.mpr ⟨hπH, hπn⟩
  refine ⟨π, hπ, ?_⟩
  rw [← hcolA]
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [← hxA, hxc, Psi_mul hp2 a b hab hπH hc]
    exact colSp_mul_le _ _
  · rw [hcolA, finrank_span_singleton hv, line_finrank hp2 a b hab hπ]

end

/-- **`R(p) = 24 (p + 1)`** for an odd prime `p`. -/
theorem hurwitzCount_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    hurwitzCount p = 24 * (p + 1) := by
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  let P := Projectivization (ZMod p) (Fin 2 → ZMod p)
  haveI : Fintype P := Fintype.ofFinite P
  let T : Finset (Submodule (ZMod p) (Fin 2 → ZMod p)) :=
    Finset.univ.image fun l : P => l.submodule
  have hT : T.card = p + 1 := by
    rw [Finset.card_image_of_injective _ Projectivization.submodule_injective,
      Finset.card_univ, Fintype.card_eq_nat_card]
    have h := Projectivization.card' (ZMod p) (Fin 2 → ZMod p)
    have h' : p ^ 2 = Nat.card P * (p - 1) + 1 := by simpa [Nat.card_fun, Nat.card_zmod] using h
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hp1' : 0 < p - 1 := by have := hp.two_le; omega
    -- p² = c (p - 1) + 1
    have key : (Nat.card P) * (p - 1) = (p + 1) * (p - 1) := by
      have e : p ^ 2 = (p + 1) * (p - 1) + 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
        simp; ring
      omega
    exact Nat.eq_of_mul_eq_mul_right hp1' key
  rw [← card_FH, Finset.card_eq_sum_card_fiberwise (f := fun π => colSp (Psi a b hab π)) (t := T)]
  · rw [Finset.sum_congr rfl (g := fun _ => 24), Finset.sum_const, hT, smul_eq_mul, mul_comm]
    intro L hL
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hL
    have hv := l.rep_ne_zero
    obtain ⟨π0, hπ0, hl⟩ := line_surj hp2 a b hab l.rep hv
    have : l.submodule = colSp (Psi a b hab π0) := by
      rw [hl, ← Projectivization.submodule_mk _ hv, Projectivization.mk_rep]
    rw [this]
    exact card_line_fiber hp2 a b hab hπ0
  · intro π hπ
    have h1 := line_finrank hp2 a b hab (Finset.mem_coe.mp hπ)
    exact Finset.mem_image.mpr ⟨Projectivization.mk'' _ h1, Finset.mem_univ _,
      Projectivization.submodule_mk'' _ h1⟩

end TuriMath.JacobiFourSquare
