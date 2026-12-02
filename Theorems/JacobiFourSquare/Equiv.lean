import Theorems.JacobiFourSquare.A
import Theorems.JacobiFourSquare.B

/-!
# Jacobi's four-square theorem: A ↔ B (Euler)

Matching, not proving: we show the two `r4` agree (bijection `Fin 4 → ℤ` ≃ box quadruples),
the two divisor sums agree with Mathlib's `Nat.divisors` sums, and the parity hypotheses
agree; then each direction transports the other statement.
-/

namespace TuriMath.JacobiFourSquare

private lemma bound {a n : ℤ} (h : a ^ 2 ≤ n) : -n ≤ a ∧ a ≤ n := by
  have h1 := Int.le_self_sq a
  have h2 := Int.le_self_sq (-a)
  rw [neg_sq] at h2
  constructor <;> omega

lemma r4_eq (n : ℕ) : A.r4 n = B.r4 n := by
  unfold A.r4 B.r4
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun v => ⟨(v.1 0, v.1 1, v.1 2, v.1 3), ?_⟩
      invFun := fun x => ⟨![x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2], ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨v, hv⟩ := v
    simp only [Fin.sum_univ_four] at hv
    have h0 : v 0 ^ 2 ≤ n := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h1 : v 1 ^ 2 ≤ n := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 ^ 2 ≤ n := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 0), sq_nonneg (v 3)]
    have h3 : v 3 ^ 2 ≤ n := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0)]
    have := bound h0; have := bound h1; have := bound h2; have := bound h3
    simp only [B.box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hv⟩ <;> omega
  · obtain ⟨x, hx⟩ := x
    simp only [B.box, Finset.mem_filter] at hx
    simp [Fin.sum_univ_four, hx.2]
  · intro v
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  · intro x
    rfl

lemma divSum_eq (n : ℕ) (hn : 0 < n) : B.divSum n = ∑ m ∈ n.divisors, m := by
  unfold B.divSum
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, h⟩; exact ⟨h, hn.ne'⟩
  · rintro ⟨h, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩, h⟩

lemma oddDivSum_eq (n : ℕ) (hn : 0 < n) :
    B.oddDivSum n = ∑ m ∈ n.divisors with Odd m, m := by
  unfold B.oddDivSum
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.odd_iff]
  constructor
  · rintro ⟨⟨_, _⟩, h, ho⟩; exact ⟨⟨h, hn.ne'⟩, ho⟩
  · rintro ⟨⟨h, _⟩, ho⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩, h, ho⟩

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h n hn
    obtain ⟨h1, h2⟩ := h n hn
    refine ⟨fun ho => ?_, fun he => ?_⟩
    · rw [← r4_eq, divSum_eq n hn]; exact h1 (Nat.odd_iff.mpr ho)
    · rw [← r4_eq, oddDivSum_eq n hn]; exact h2 (Nat.even_iff.mpr he)
  · intro h n hn
    obtain ⟨h1, h2⟩ := h n hn
    refine ⟨fun ho => ?_, fun he => ?_⟩
    · rw [r4_eq, ← divSum_eq n hn]; exact h1 (Nat.odd_iff.mp ho)
    · rw [r4_eq, ← oddDivSum_eq n hn]; exact h2 (Nat.even_iff.mp he)

end TuriMath.JacobiFourSquare
