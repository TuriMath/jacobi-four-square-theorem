import Theorems.JacobiFourSquare.HurwitzRing
import Theorems.JacobiFourSquare.Hurwitz

/-!
# Divisibility in the Hurwitz order (Euler)

* `HS n`: Hurwitz elements of norm `n`; `(HS n).ncard = hurwitzCount n`.
* gcd: `x H + y H = π H` for some `π` (Euclid).
* For a prime `p` with `p ∣ N x` and `p ∤ x`, `x` has a left divisor of norm `p`, unique up
  to a right unit.
-/

namespace TuriMath.JacobiFourSquare

open Quaternion Set

/-- Hurwitz elements of norm `n`. -/
def HS (n : ℕ) : Set ℍ[ℚ] := {x | x ∈ hurwitz ∧ normSq x = n}

/-- Doubled coordinates to quaternion. -/
def halfQ (v : Fin 4 → ℤ) : ℍ[ℚ] := ⟨v 0 / 2, v 1 / 2, v 2 / 2, v 3 / 2⟩

lemma halfQ_inj : Function.Injective halfQ := by
  intro v w h
  have h0 := congrArg (·.re) h; have h1 := congrArg (·.imI) h
  have h2 := congrArg (·.imJ) h; have h3 := congrArg (·.imK) h
  simp only [halfQ] at h0 h1 h2 h3
  have e0 : v 0 = w 0 := by exact_mod_cast (by linarith : (v 0 : ℚ) = w 0)
  have e1 : v 1 = w 1 := by exact_mod_cast (by linarith : (v 1 : ℚ) = w 1)
  have e2 : v 2 = w 2 := by exact_mod_cast (by linarith : (v 2 : ℚ) = w 2)
  have e3 : v 3 = w 3 := by exact_mod_cast (by linarith : (v 3 : ℚ) = w 3)
  funext i; fin_cases i <;> assumption

lemma HS_eq_image (n : ℕ) : HS n = halfQ '' hurwitzSet n := by
  ext x
  simp only [HS, hurwitzSet, mem_setOf_eq, mem_image]
  constructor
  · rintro ⟨⟨a, t, rfl⟩, hn⟩
    refine ⟨![2 * a 0 + t, 2 * a 1 + t, 2 * a 2 + t, 2 * a 3 + t], ⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp <;> omega
    · rw [normSq_ofZ] at hn
      have : nrmZ a t = n := by exact_mod_cast hn
      simp [Fin.sum_univ_four, nrmZ] at this ⊢
      nlinarith
    · ext <;> simp [halfQ] <;> ring
  · rintro ⟨v, ⟨hp, hs⟩, rfl⟩
    have e : ∀ i, v i = 2 * ((v i - v 0 % 2) / 2) + v 0 % 2 := fun i => by
      have := hp i; omega
    refine ⟨⟨![(v 0 - v 0 % 2) / 2, (v 1 - v 0 % 2) / 2, (v 2 - v 0 % 2) / 2,
      (v 3 - v 0 % 2) / 2], v 0 % 2, ?_⟩, ?_⟩
    · ext <;> simp [halfQ]
      · conv_lhs => rw [e 0]
        push_cast; ring
      · conv_lhs => rw [e 1]
        push_cast; ring
      · conv_lhs => rw [e 2]
        push_cast; ring
      · conv_lhs => rw [e 3]
        push_cast; ring
    · rw [normSq_def']
      simp only [Fin.sum_univ_four] at hs
      have : ((v 0 : ℚ) ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) = 4 * n := by exact_mod_cast hs
      simp [halfQ]
      linarith

lemma ncard_HS (n : ℕ) : (HS n).ncard = hurwitzCount n := by
  rw [HS_eq_image, Set.ncard_image_of_injective _ halfQ_inj]; rfl

lemma finite_HS (n : ℕ) : (HS n).Finite := by
  rw [HS_eq_image]
  exact ((finite_sq (4 * n)).subset fun v (hv : v ∈ hurwitzSet n) => hv.2).image _

/-! ## Units -/

lemma hurwitzSet_one :
    hurwitzSet 1 = ↑((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 2).filter
      fun v => (∀ i, v i % 2 = v 0 % 2) ∧ ∑ i, v i ^ 2 = 4) := by
  ext v
  simp only [hurwitzSet, mem_setOf_eq, Finset.coe_filter, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨fun i => ?_, hp, by simpa using hs⟩
    have := Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
      (Finset.mem_univ i)
    have hs' : ∑ i, v i ^ 2 = 4 := by simpa using hs
    have hb : v i ^ 2 ≤ 4 := hs' ▸ this
    constructor <;> nlinarith
  · rintro ⟨-, hp, hs⟩
    exact ⟨hp, by simpa using hs⟩

lemma hurwitzCount_one : hurwitzCount 1 = 24 := by
  unfold hurwitzCount
  rw [hurwitzSet_one, Set.ncard_coe_finset]
  decide +kernel

/-! ## gcd -/

/-- Left divisibility in the Hurwitz order. -/
def LDvd (π x : ℍ[ℚ]) : Prop := ∃ c ∈ hurwitz, x = π * c

lemma normSq_eq_nat_of_mem {x : ℍ[ℚ]} (hx : x ∈ hurwitz) : normSq x = ((normSq x).num.toNat : ℚ) := by
  obtain ⟨m, hm⟩ := normSq_nat hx
  rw [hm]; simp

/-- `x H + y H = π H`. -/
lemma exists_gcd {x y : ℍ[ℚ]} (hx : x ∈ hurwitz) (hy : y ∈ hurwitz) (hy0 : y ≠ 0) :
    ∃ π ∈ hurwitz, (∃ a ∈ hurwitz, ∃ b ∈ hurwitz, π = x * a + y * b) ∧ LDvd π x ∧ LDvd π y ∧
      π ≠ 0 := by
  classical
  let S : Set ℍ[ℚ] := {s | ∃ a ∈ hurwitz, ∃ b ∈ hurwitz, s = x * a + y * b}
  have hS : ∃ k : ℕ, ∃ s ∈ S, s ≠ 0 ∧ normSq s = k := by
    obtain ⟨m, hm⟩ := normSq_nat hy
    exact ⟨m, y, ⟨0, hurwitz.zero_mem, 1, hurwitz.one_mem, by simp⟩, hy0, hm⟩
  obtain ⟨π, hπS, hπ0, hπk⟩ := Nat.find_spec hS
  obtain ⟨a, ha, b, hb, hπ⟩ := hπS
  have hπH : π ∈ hurwitz := hπ ▸ hurwitz.add_mem (hurwitz.mul_mem hx ha) (hurwitz.mul_mem hy hb)
  -- every element of `S` is a left multiple of `π`
  have key : ∀ s ∈ S, s ∈ hurwitz → LDvd π s := by
    rintro s ⟨a', ha', b', hb', hs⟩ hsH
    obtain ⟨q, hq, hrH, hlt⟩ := exists_div_left hsH hπH hπ0
    by_cases hr : s - π * q = 0
    · exact ⟨q, hq, by rw [sub_eq_zero] at hr; exact hr⟩
    · exfalso
      obtain ⟨m, hm⟩ := normSq_nat hrH
      have hrS : s - π * q ∈ S := ⟨a' - a * q, hurwitz.sub_mem ha' (hurwitz.mul_mem ha hq),
        b' - b * q, hurwitz.sub_mem hb' (hurwitz.mul_mem hb hq), by
          rw [hs, hπ]; noncomm_ring⟩
      have hmk : m < Nat.find hS := by
        have : (m : ℚ) < Nat.find hS := by rw [← hm, ← hπk]; exact hlt
        exact_mod_cast this
      exact Nat.find_min hS hmk ⟨_, hrS, hr, hm⟩
  refine ⟨π, hπH, ⟨a, ha, b, hb, hπ⟩, key x ⟨1, hurwitz.one_mem, 0, hurwitz.zero_mem, by simp⟩ hx,
    key y ⟨0, hurwitz.zero_mem, 1, hurwitz.one_mem, by simp⟩ hy, hπ0⟩

/-! ## Norm-`p` left divisors -/

lemma normSq_one_sub (p : ℕ) (b : ℍ[ℚ]) :
    normSq (1 - (p : ℍ[ℚ]) * b) = 1 - (p : ℚ) * (2 * b.re) + (p : ℚ) ^ 2 * normSq b := by
  rw [normSq_def', normSq_def']
  simp
  ring

lemma mul_star_of_normSq_one {u : ℍ[ℚ]} (h : normSq u = 1) : u * star u = 1 := by
  rw [self_mul_star, h]; rfl

/-- Main divisor lemma. -/
lemma exists_norm_p_divisor {p : ℕ} (hp : p.Prime) {x : ℍ[ℚ]} (hx : x ∈ hurwitz)
    {m : ℕ} (hxm : normSq x = (p * m : ℕ)) (hnd : ¬ LDvd (p : ℍ[ℚ]) x) :
    ∃ π ∈ hurwitz, normSq π = p ∧ LDvd π x ∧
      ∀ π' ∈ hurwitz, normSq π' = p → LDvd π' x → ∃ u ∈ hurwitz, normSq u = 1 ∧ π' = π * u := by
  have hp0 : (p : ℍ[ℚ]) ≠ 0 := fun h => hp.ne_zero (by
    have h2 : ((p : ℚ)) ^ 2 = 0 := by rw [← normSq_natCast, h, map_zero]
    exact_mod_cast (pow_eq_zero_iff two_ne_zero).mp h2)
  obtain ⟨π, hπH, ⟨a, ha, b, hb, hπ⟩, ⟨c, hc, hxc⟩, ⟨d, hd, hpd⟩, hπ0⟩ :=
    exists_gcd hx (natCast_mem_hurwitz p) hp0
  obtain ⟨k, hk⟩ := normSq_nat hπH
  obtain ⟨e, he⟩ := normSq_nat hd
  have hpk : p ^ 2 = k * e := by
    have := congrArg normSq hpd
    rw [map_mul, hk, he, normSq_natCast] at this
    exact_mod_cast (by rw [this] : ((p : ℚ) ^ 2) = k * e)
  have hk_dvd : k ∣ p ^ 2 := ⟨e, hpk⟩
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk_dvd
  interval_cases i
  · -- unit: impossible
    exfalso
    simp at hk
    have h1 : π * star π = 1 := mul_star_of_normSq_one hk
    have hsπ := star_mem hπH
    -- 1 = x (a π̄) + p (b π̄)
    have e1 : x * (a * star π) = 1 - (p : ℍ[ℚ]) * (b * star π) := by
      rw [← h1, hπ]; noncomm_ring
    have hb' := hurwitz.mul_mem hb hsπ
    have ha' := hurwitz.mul_mem ha hsπ
    obtain ⟨r, hr⟩ := two_re_int hb'
    obtain ⟨s, hs⟩ := normSq_nat hb'
    obtain ⟨t, ht⟩ := normSq_nat ha'
    have := congrArg normSq e1
    rw [map_mul, normSq_one_sub, hxm, hr, hs, ht] at this
    have hz : ((p * m * t : ℕ) : ℤ) = 1 - p * r + p ^ 2 * s := by
      have : ((p * m * t : ℕ) : ℚ) = 1 - p * r + p ^ 2 * s := by push_cast at this ⊢; linarith
      exact_mod_cast this
    have : (p : ℤ) ∣ 1 := ⟨m * t + r - p * s, by push_cast at hz; linarith⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    exact hp.one_lt.ne' (by exact_mod_cast this)
  · -- norm p
    refine ⟨π, hπH, by rw [hk]; push_cast; ring, ⟨c, hc, hxc⟩, ?_⟩
    rintro π' hπ'H hπ'n ⟨c', hc', hxc'⟩
    -- π = π' w
    have hpπ' : (p : ℍ[ℚ]) = π' * star π' := by
      rw [self_mul_star, hπ'n, Quaternion.coe_natCast]
    set w := c' * a + star π' * b with hw
    have hwH : w ∈ hurwitz := hurwitz.add_mem (hurwitz.mul_mem hc' ha)
      (hurwitz.mul_mem (star_mem hπ'H) hb)
    have hπw : π = π' * w := by rw [hπ, hxc', hpπ', hw]; noncomm_ring
    have hwn : normSq w = 1 := by
      have := congrArg normSq hπw
      rw [map_mul, hk, hπ'n] at this
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp at this
      field_simp at this
      linarith
    refine ⟨star w, star_mem hwH, by rw [normSq_star, hwn], ?_⟩
    rw [hπw, mul_assoc, mul_star_of_normSq_one hwn, mul_one]
  · -- norm p², then p ∣ x
    exfalso
    apply hnd
    have he1 : normSq d = 1 := by
      have : (e : ℚ) = 1 := by
        have : p ^ 2 * 1 = p ^ 2 * e := by rw [mul_one]; exact hpk
        exact_mod_cast (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this).symm
      rw [he, this]
    have hπp : π = (p : ℍ[ℚ]) * star d := by
      rw [hpd, mul_assoc, mul_star_of_normSq_one he1, mul_one]
    exact ⟨star d * c, hurwitz.mul_mem (star_mem hd) hc, by rw [hxc, hπp, mul_assoc]⟩

end TuriMath.JacobiFourSquare
