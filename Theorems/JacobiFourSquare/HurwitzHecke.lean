import Theorems.JacobiFourSquare.HurwitzDiv

/-!
# Hecke-type recursion for the Hurwitz count (Euler)

For a prime `p` and any `m`:
`R(p) R(m) + 24 D = 24 R(pm) + R(p) D`, where `R = hurwitzCount` and
`D = R(m / p)` if `p ∣ m`, else `0`.
Double counting the pairs `(π, y)` with `N π = p`, `N y = m`, by their product.
-/

namespace TuriMath.JacobiFourSquare

open Quaternion Set Classical

noncomputable def FH (n : ℕ) : Finset ℍ[ℚ] := (finite_HS n).toFinset

lemma mem_FH {n : ℕ} {x : ℍ[ℚ]} : x ∈ FH n ↔ x ∈ hurwitz ∧ normSq x = n := by
  simp [FH, HS]

lemma card_FH (n : ℕ) : (FH n).card = hurwitzCount n := by
  rw [← ncard_HS, Set.ncard_eq_toFinset_card _ (finite_HS n)]; rfl

lemma normSq_ne_zero_of_eq {x : ℍ[ℚ]} {p : ℕ} (hp : 0 < p) (h : normSq x = p) : x ≠ 0 := by
  rintro rfl; simp at h; exact hp.ne' (by exact_mod_cast h.symm)

/-- Fibre size: how many norm-`p` elements left-divide `x`. -/
lemma fiber_card {p m : ℕ} (hp : p.Prime) {x : ℍ[ℚ]} (hx : x ∈ FH (p * m)) :
    ((FH p).filter fun π => LDvd π x).card =
      if LDvd (p : ℍ[ℚ]) x then hurwitzCount p else 24 := by
  rw [mem_FH] at hx
  split_ifs with hd
  · rw [← card_FH]
    congr 1
    apply Finset.filter_true_of_mem
    intro π hπ
    rw [mem_FH] at hπ
    obtain ⟨z, hz, rfl⟩ := hd
    refine ⟨star π * z, hurwitz.mul_mem (star_mem hπ.1) hz, ?_⟩
    rw [← mul_assoc, self_mul_star, hπ.2, Quaternion.coe_natCast]
  · obtain ⟨π0, hπ0H, hπ0n, hπ0d, huniq⟩ := exists_norm_p_divisor hp hx.1 hx.2 hd
    have hπ00 : π0 ≠ 0 := normSq_ne_zero_of_eq hp.pos hπ0n
    have : (FH p).filter (fun π => LDvd π x) = (FH 1).image (π0 * ·) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_image, mem_FH]
      constructor
      · rintro ⟨⟨hπH, hπn⟩, hπd⟩
        obtain ⟨u, huH, hun, rfl⟩ := huniq π hπH hπn hπd
        exact ⟨u, ⟨huH, by simpa using hun⟩, rfl⟩
      · rintro ⟨u, ⟨huH, hun⟩, rfl⟩
        have hun' : normSq u = 1 := by simpa using hun
        refine ⟨⟨hurwitz.mul_mem hπ0H huH, by rw [map_mul, hπ0n, hun', mul_one]⟩, ?_⟩
        obtain ⟨c, hc, hxc⟩ := hπ0d
        refine ⟨star u * c, hurwitz.mul_mem (star_mem huH) hc, ?_⟩
        rw [hxc, mul_assoc, ← mul_assoc u, mul_star_of_normSq_one hun', one_mul]
    rw [this, Finset.card_image_of_injective _ (mul_right_injective₀ hπ00), card_FH,
      hurwitzCount_one]

/-- Pairs with a given product correspond to the norm-`p` left divisors. -/
lemma pairs_fiber {p m : ℕ} (hp : p.Prime) {x : ℍ[ℚ]} (hx : x ∈ FH (p * m)) :
    ((FH p ×ˢ FH m).filter fun q : ℍ[ℚ] × ℍ[ℚ] => q.1 * q.2 = x).card =
      ((FH p).filter fun π => LDvd π x).card := by
  rw [mem_FH] at hx
  refine Finset.card_nbij' (fun q => q.1) (fun π => (π, π⁻¹ * x)) ?_ ?_ ?_ ?_
  · rintro ⟨π, y⟩ hq
    simp only [Finset.coe_filter, Finset.mem_product, mem_setOf_eq, mem_FH] at hq ⊢
    obtain ⟨⟨hπ, hy⟩, rfl⟩ := hq
    exact ⟨hπ, y, hy.1, rfl⟩
  · intro π hπ
    simp only [Finset.coe_filter, mem_setOf_eq, mem_FH, Finset.mem_product] at hπ ⊢
    obtain ⟨⟨hπH, hπn⟩, c, hc, rfl⟩ := hπ
    have hπ0 : π ≠ 0 := normSq_ne_zero_of_eq hp.pos hπn
    rw [← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
    refine ⟨⟨⟨hπH, hπn⟩, hc, ?_⟩, rfl⟩
    have := hx.2
    rw [map_mul, hπn] at this
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast at this
    exact mul_left_cancel₀ hp' this
  · rintro ⟨π, y⟩ hq
    simp only [Finset.coe_filter, Finset.mem_product, mem_setOf_eq, mem_FH] at hq
    obtain ⟨⟨hπ, hy⟩, rfl⟩ := hq
    have hπ0 : π ≠ 0 := normSq_ne_zero_of_eq hp.pos hπ.2
    simp [← mul_assoc, inv_mul_cancel₀ hπ0]
  · intro π _; rfl

/-- Elements of norm `pm` divisible by `p`. -/
lemma card_divisible {p m : ℕ} (hp : p.Prime) :
    ((FH (p * m)).filter fun x => LDvd (p : ℍ[ℚ]) x).card =
      if p ∣ m then hurwitzCount (m / p) else 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpH : (p : ℍ[ℚ]) ≠ 0 := by
    intro h
    have h2 : ((p : ℚ)) ^ 2 = 0 := by rw [← normSq_natCast, h, map_zero]
    exact hp' (pow_eq_zero_iff two_ne_zero |>.mp h2)
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left _ hp.pos, ← card_FH]
    symm
    refine Finset.card_nbij' (fun y => (p : ℍ[ℚ]) * y) (fun x => (p : ℍ[ℚ])⁻¹ * x) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, mem_setOf_eq, mem_FH, Finset.mem_coe] at hy ⊢
      refine ⟨⟨hurwitz.mul_mem (natCast_mem_hurwitz p) hy.1, ?_⟩, y, hy.1, rfl⟩
      rw [map_mul, normSq_natCast, hy.2]; push_cast; ring
    · intro x hx
      simp only [Finset.coe_filter, mem_setOf_eq, mem_FH, Finset.mem_coe] at hx ⊢
      obtain ⟨⟨hxH, hxn⟩, z, hz, rfl⟩ := hx
      rw [← mul_assoc, inv_mul_cancel₀ hpH, one_mul]
      refine ⟨hz, ?_⟩
      rw [map_mul, normSq_natCast] at hxn
      push_cast at hxn
      have : (p : ℚ) * (p * normSq z) = p * (p * k) := by rw [← hxn]; ring
      exact mul_left_cancel₀ hp' (mul_left_cancel₀ hp' this)
    · intro y _; simp [← mul_assoc, inv_mul_cancel₀ hpH]
    · intro x hx
      simp only [Finset.coe_filter, mem_setOf_eq] at hx
      obtain ⟨-, z, -, rfl⟩ := hx
      simp [← mul_assoc, mul_inv_cancel₀ hpH, inv_mul_cancel₀ hpH]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨z, hz, rfl⟩
    rw [mem_FH] at hx
    obtain ⟨n, hn⟩ := normSq_nat hz
    apply hdvd
    have := hx.2
    rw [map_mul, normSq_natCast, hn] at this
    have h2 : p * (p * n) = p * m := by
      have : ((p * (p * n) : ℕ) : ℚ) = (p * m : ℕ) := by push_cast at this ⊢; linarith
      exact_mod_cast this
    exact ⟨n, (Nat.eq_of_mul_eq_mul_left hp.pos h2).symm⟩

/-- **Hecke recursion.** -/
theorem hecke {p : ℕ} (hp : p.Prime) (m : ℕ) :
    hurwitzCount p * hurwitzCount m + 24 * (if p ∣ m then hurwitzCount (m / p) else 0) =
      24 * hurwitzCount (p * m) + hurwitzCount p * (if p ∣ m then hurwitzCount (m / p) else 0) := by
  rw [← card_divisible hp, ← card_FH p, ← card_FH m, ← card_FH (p * m), ← Finset.card_product]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : ℍ[ℚ] × ℍ[ℚ] => q.1 * q.2)
    (t := FH (p * m)) ?_]
  · rw [Finset.sum_congr rfl (fun x hx => (pairs_fiber hp hx).trans (fiber_card hp hx)),
      Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, card_FH]
    have hsplit := Finset.card_filter_add_card_filter_not (s := FH (p * m))
      (fun x => LDvd (p : ℍ[ℚ]) x)
    rw [card_FH] at hsplit
    rw [← hsplit]
    simp only [card_FH]
    ring
  · rintro ⟨π, y⟩ hq
    simp only [Finset.mem_coe, Finset.mem_product, mem_FH] at hq ⊢
    refine ⟨hurwitz.mul_mem hq.1.1 hq.2.1, ?_⟩
    rw [map_mul, hq.1.2, hq.2.2]; push_cast; ring

end TuriMath.JacobiFourSquare
