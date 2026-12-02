import Theorems.JacobiFourSquare.A

/-!
# Jacobi four squares: Hurwitz reduction (Euler)

Hurwitz quaternions `(v 0 + v 1 i + v 2 j + v 3 k) / 2` with all `v i` of the same parity
("doubled coordinates"); norm `(∑ v i ^ 2) / 4`.  `hurwitzCount n` counts those of norm `n`.

Main result here: if `hurwitzCount n = 24 * ∑_{odd d ∣ n} d` for all `n > 0`
(the quaternion core, not yet proved), then `A.Statement` holds.
-/

namespace TuriMath.JacobiFourSquare

open Set

/-- Lipschitz solutions: `v ∈ ℤ⁴`, `∑ v i ^ 2 = n`. -/
def lip (n : ℕ) : Set (Fin 4 → ℤ) := {v | ∑ i, v i ^ 2 = (n : ℤ)}

/-- Hurwitz quaternions of norm `n`, in doubled coordinates. -/
def hurwitzSet (n : ℕ) : Set (Fin 4 → ℤ) :=
  {v | (∀ i, v i % 2 = v 0 % 2) ∧ ∑ i, v i ^ 2 = 4 * (n : ℤ)}

noncomputable def hurwitzCount (n : ℕ) : ℕ := (hurwitzSet n).ncard

lemma r4_eq_ncard (n : ℕ) : A.r4 n = (lip n).ncard := by
  unfold A.r4
  exact Nat.card_coe_set_eq (lip n)

private lemma abs_bound {a n : ℤ} (h : a ^ 2 ≤ n) : -n ≤ a ∧ a ≤ n := by
  have h1 := Int.le_self_sq a
  have h2 := Int.le_self_sq (-a)
  rw [neg_sq] at h2
  constructor <;> omega

lemma finite_sq (m : ℤ) : {v : Fin 4 → ℤ | ∑ i, v i ^ 2 = m}.Finite := by
  refine (Set.finite_Icc (fun _ : Fin 4 => -m) (fun _ => m)).subset ?_
  intro v hv
  simp only [Set.mem_setOf_eq, Fin.sum_univ_four] at hv
  have h0 : v 0 ^ 2 ≤ m := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h1 : v 1 ^ 2 ≤ m := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h2 : v 2 ^ 2 ≤ m := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 0), sq_nonneg (v 3)]
  have h3 : v 3 ^ 2 ≤ m := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0)]
  have a0 := abs_bound h0; have a1 := abs_bound h1; have a2 := abs_bound h2; have a3 := abs_bound h3
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> omega

/-- Even Hurwitz elements: doubled Lipschitz elements. -/
def hEven (n : ℕ) : Set (Fin 4 → ℤ) :=
  {v | (∀ i, v i % 2 = 0) ∧ ∑ i, v i ^ 2 = 4 * (n : ℤ)}

/-- Odd (half-integer) Hurwitz elements. -/
def hOdd (n : ℕ) : Set (Fin 4 → ℤ) :=
  {v | (∀ i, v i % 2 = 1) ∧ ∑ i, v i ^ 2 = 4 * (n : ℤ)}

lemma hurwitzSet_eq (n : ℕ) : hurwitzSet n = hEven n ∪ hOdd n := by
  ext v
  simp only [hurwitzSet, hEven, hOdd, mem_union, mem_setOf_eq]
  constructor
  · rintro ⟨h, hs⟩
    rcases Int.emod_two_eq_zero_or_one (v 0) with h0 | h0
    · exact Or.inl ⟨fun i => by rw [h i, h0], hs⟩
    · exact Or.inr ⟨fun i => by rw [h i, h0], hs⟩
  · rintro (⟨h, hs⟩ | ⟨h, hs⟩)
    · exact ⟨fun i => by rw [h i, h 0], hs⟩
    · exact ⟨fun i => by rw [h i, h 0], hs⟩

lemma finite_hEven (n : ℕ) : (hEven n).Finite :=
  (finite_sq (4 * n)).subset fun v hv => hv.2

lemma finite_hOdd (n : ℕ) : (hOdd n).Finite :=
  (finite_sq (4 * n)).subset fun v hv => hv.2

lemma disjoint_hEO (n : ℕ) : Disjoint (hEven n) (hOdd n) := by
  rw [Set.disjoint_left]
  intro v h1 h2
  have := h1.1 0; have := h2.1 0; omega

lemma hurwitzCount_split (n : ℕ) :
    hurwitzCount n = (hEven n).ncard + (hOdd n).ncard := by
  unfold hurwitzCount
  rw [hurwitzSet_eq, Set.ncard_union_eq (disjoint_hEO n) (finite_hEven n) (finite_hOdd n)]

/-- Halving: even Hurwitz elements of norm `n` ↔ Lipschitz elements of norm `n`. -/
lemma ncard_hEven (n : ℕ) : (hEven n).ncard = (lip n).ncard := by
  have : hEven n = (fun (u : Fin 4 → ℤ) (i : Fin 4) => 2 * u i) '' lip n := by
    ext v
    simp only [hEven, lip, mem_setOf_eq, mem_image]
    constructor
    · rintro ⟨h, hs⟩
      refine ⟨fun i => v i / 2, ?_, ?_⟩
      · simp only [Fin.sum_univ_four] at hs ⊢
        have e : ∀ i, v i = 2 * (v i / 2) := fun i => by have := h i; omega
        have sq : ∀ i, v i ^ 2 = 4 * (v i / 2) ^ 2 := fun i => by
          conv_lhs => rw [e i]
          ring
        rw [sq 0, sq 1, sq 2, sq 3] at hs
        omega
      · funext i; have := h i; simp; omega
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun i => by simp, ?_⟩
      simp only [Fin.sum_univ_four] at hu ⊢
      nlinarith
  rw [this]
  refine Set.ncard_image_of_injective _ ?_
  intro a b h
  funext i
  have h' : 2 * a i = 2 * b i := congrFun h i
  omega

/-- Doubled coordinates of `ω u`, `ω = (1+i+j+k)/2`. -/
def f1 (u : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![u 0 - u 1 - u 2 - u 3, u 0 + u 1 - u 2 + u 3, u 0 + u 1 + u 2 - u 3, u 0 - u 1 + u 2 + u 3]

/-- Doubled coordinates of `ω² u`. -/
def f2 (u : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![-u 0 - u 1 - u 2 - u 3, u 0 - u 1 - u 2 + u 3, u 0 + u 1 - u 2 - u 3, u 0 - u 1 + u 2 - u 3]

private lemma sum4 (v : Fin 4 → ℤ) : ∑ i, v i ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 :=
  Fin.sum_univ_four _

lemma f1_inj : Function.Injective f1 := by
  intro a b h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [f1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp <;> omega

lemma f2_inj : Function.Injective f2 := by
  intro a b h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [f2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp <;> omega

lemma f1_sum (u : Fin 4 → ℤ) : ∑ i, f1 u i ^ 2 = 4 * ∑ i, u i ^ 2 := by
  simp only [sum4, f1]; simp; ring

lemma f2_sum (u : Fin 4 → ℤ) : ∑ i, f2 u i ^ 2 = 4 * ∑ i, u i ^ 2 := by
  simp only [sum4, f2]; simp; ring

private lemma sq_mod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [pow_two, Int.mul_emod, h]

lemma sum_odd_of_sq (u : Fin 4 → ℤ) (n : ℕ) (hn : n % 2 = 1) (hu : ∑ i, u i ^ 2 = (n : ℤ)) :
    (u 0 + u 1 + u 2 + u 3) % 2 = 1 := by
  rw [sum4] at hu
  have := sq_mod_two (u 0); have := sq_mod_two (u 1); have := sq_mod_two (u 2)
  have := sq_mod_two (u 3)
  omega

lemma f1_mem (n : ℕ) (hn : n % 2 = 1) (u : Fin 4 → ℤ) (hu : ∑ i, u i ^ 2 = (n : ℤ)) :
    f1 u ∈ hOdd n := by
  have := sum_odd_of_sq u n hn hu
  refine ⟨fun i => ?_, by rw [f1_sum, hu]⟩
  fin_cases i <;> simp [f1] <;> omega

lemma f2_mem (n : ℕ) (hn : n % 2 = 1) (u : Fin 4 → ℤ) (hu : ∑ i, u i ^ 2 = (n : ℤ)) :
    f2 u ∈ hOdd n := by
  have := sum_odd_of_sq u n hn hu
  refine ⟨fun i => ?_, by rw [f2_sum, hu]⟩
  fin_cases i <;> simp [f2] <;> omega

lemma f1_disj (n : ℕ) (hn : n % 2 = 1) : Disjoint (f1 '' lip n) (f2 '' lip n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, h⟩
  have hu' := sum_odd_of_sq u n hn hu
  have hw' := sum_odd_of_sq w n hn hw
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [f1, f2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  omega

lemma hOdd_eq (n : ℕ) (hn : n % 2 = 1) :
    hOdd n = f1 '' lip n ∪ f2 '' lip n := by
  ext v
  simp only [hOdd, lip, mem_union, mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨h, hs⟩
    have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
    by_cases hc : (v 0 + v 1 + v 2 + v 3) % 4 = 0 ∧ (-v 0 + v 1 + v 2 - v 3) % 4 = 0 ∧
        (-v 0 - v 1 + v 2 + v 3) % 4 = 0 ∧ (-v 0 + v 1 - v 2 + v 3) % 4 = 0
    · left
      obtain ⟨c0, c1, c2, c3⟩ := hc
      have key : f1 ![(v 0 + v 1 + v 2 + v 3) / 4, (-v 0 + v 1 + v 2 - v 3) / 4,
          (-v 0 - v 1 + v 2 + v 3) / 4, (-v 0 + v 1 - v 2 + v 3) / 4] = v := by
        funext i; fin_cases i <;> simp [f1] <;> omega
      refine ⟨_, ?_, key⟩
      have := f1_sum ![(v 0 + v 1 + v 2 + v 3) / 4, (-v 0 + v 1 + v 2 - v 3) / 4,
          (-v 0 - v 1 + v 2 + v 3) / 4, (-v 0 + v 1 - v 2 + v 3) / 4]
      rw [key, hs] at this
      omega
    · right
      have c : (-(v 0 - v 1 - v 2 - v 3)) % 4 = 0 ∧ (-(v 0 + v 1 - v 2 + v 3)) % 4 = 0 ∧
          (-(v 0 + v 1 + v 2 - v 3)) % 4 = 0 ∧ (-(v 0 - v 1 + v 2 + v 3)) % 4 = 0 := by omega
      obtain ⟨c0, c1, c2, c3⟩ := c
      have key : f2 ![(-(v 0 - v 1 - v 2 - v 3)) / 4, (-(v 0 + v 1 - v 2 + v 3)) / 4,
          (-(v 0 + v 1 + v 2 - v 3)) / 4, (-(v 0 - v 1 + v 2 + v 3)) / 4] = v := by
        funext i; fin_cases i <;> simp [f2] <;> omega
      refine ⟨_, ?_, key⟩
      have := f2_sum ![(-(v 0 - v 1 - v 2 - v 3)) / 4, (-(v 0 + v 1 - v 2 + v 3)) / 4,
          (-(v 0 + v 1 + v 2 - v 3)) / 4, (-(v 0 - v 1 + v 2 + v 3)) / 4]
      rw [key, hs] at this
      omega
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact f1_mem n hn u hu
    · exact f2_mem n hn u hu

lemma ncard_hOdd (n : ℕ) (hn : n % 2 = 1) : (hOdd n).ncard = 2 * (lip n).ncard := by
  have hf : (lip n).Finite := finite_sq _
  rw [hOdd_eq n hn, Set.ncard_union_eq (f1_disj n hn) (hf.image _) (hf.image _),
    Set.ncard_image_of_injective _ f1_inj, Set.ncard_image_of_injective _ f2_inj]
  ring

lemma hurwitzCount_odd (n : ℕ) (hn : n % 2 = 1) : hurwitzCount n = 3 * A.r4 n := by
  rw [hurwitzCount_split, ncard_hEven, ncard_hOdd n hn, r4_eq_ncard]
  ring

lemma hurwitzCount_even (n : ℕ) (hn : n % 2 = 0) : hurwitzCount n = A.r4 n := by
  rw [hurwitzCount_split, ncard_hEven, r4_eq_ncard]
  have : hOdd n = ∅ := by
    ext v
    simp only [hOdd, mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h, hs⟩
    rw [sum4] at hs
    have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
    -- odd squares are 1 mod 8
    have sq8 : ∀ x : ℤ, x % 2 = 1 → x ^ 2 % 8 = 1 := by
      intro x hx
      have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
    have := sq8 _ e0; have := sq8 _ e1; have := sq8 _ e2; have := sq8 _ e3
    omega
  rw [this]; simp

/-- **Reduction.** The quaternion core gives Jacobi's theorem. -/
theorem statement_of_core
    (core : ∀ n : ℕ, 0 < n → hurwitzCount n = 24 * ∑ m ∈ n.divisors with Odd m, m) :
    A.Statement := by
  intro n hn
  refine ⟨fun ho => ?_, fun he => ?_⟩
  · have h3 := hurwitzCount_odd n (Nat.odd_iff.mp ho)
    have hc := core n hn
    have hall : (∑ m ∈ n.divisors with Odd m, m) = ∑ m ∈ n.divisors, m := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
      intro hm
      exact (Odd.of_dvd_nat ho hm.1)
    omega
  · rw [← hurwitzCount_even n (Nat.even_iff.mp he)]
    exact core n hn

end TuriMath.JacobiFourSquare
