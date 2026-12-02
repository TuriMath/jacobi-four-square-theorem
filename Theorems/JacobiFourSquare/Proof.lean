import Theorems.JacobiFourSquare.HurwitzPrime

/-!
# Jacobi's four-square theorem (Euler)

`R(n) = hurwitzCount n` (Hurwitz quaternions of norm `n`) equals `24 · S(n)`, `S(n)` the sum of
the odd divisors of `n`, by strong induction from
* `R(1) = 24`, `R(2) = 24` (finite checks),
* the Hecke recursion `R(p) R(m) + 24 D = 24 R(pm) + R(p) D`,
* `R(p) = 24 (p + 1)` for odd primes.
Then `statement_of_core` (Hurwitz → Lipschitz) gives `A.Statement`.
-/

namespace TuriMath.JacobiFourSquare

open Classical

/-- Sum of the odd divisors. -/
def S (n : ℕ) : ℕ := ∑ m ∈ n.divisors with Odd m, m

lemma S_one : S 1 = 1 := by decide

lemma S_two_mul (m : ℕ) : S (2 * m) = S m := by
  unfold S
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hne⟩, ho⟩
    refine ⟨⟨?_, by omega⟩, ho⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr ho) hd)
  · rintro ⟨⟨hd, hne⟩, ho⟩
    exact ⟨⟨Dvd.dvd.mul_left hd 2, by omega⟩, ho⟩

/-- Hecke identity for `S` at an odd prime. -/
lemma S_prime_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m : ℕ} (hm : 0 < m) :
    S (p * m) + p * (if p ∣ m then S (m / p) else 0) = (p + 1) * S m := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  set A := m.divisors.filter Odd with hA
  -- odd divisors of `pm` = `A ∪ p · {e ∈ A | p e ∤ m}`
  have hsplit : (p * m).divisors.filter Odd =
      A ∪ (A.filter fun e => ¬ p * e ∣ m).image (p * ·) := by
    ext d
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, hne⟩, ho⟩
      by_cases hdm : d ∣ m
      · exact Or.inl ⟨⟨hdm, hm.ne'⟩, ho⟩
      · right
        have hpd : p ∣ d := by
          by_contra h
          exact hdm ((Nat.Coprime.dvd_of_dvd_mul_left
            ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h))) hd))
        obtain ⟨e, rfl⟩ := hpd
        refine ⟨e, ⟨⟨⟨?_, hm.ne'⟩, ?_⟩, hdm⟩, rfl⟩
        · exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd
        · exact (Nat.odd_mul.mp ho).2
    · rintro (⟨⟨hdm, -⟩, ho⟩ | ⟨e, ⟨⟨⟨hem, -⟩, heo⟩, -⟩, rfl⟩)
      · exact ⟨⟨Dvd.dvd.mul_left hdm p, Nat.mul_ne_zero hp.ne_zero hm.ne'⟩, ho⟩
      · exact ⟨⟨Nat.mul_dvd_mul_left p hem, Nat.mul_ne_zero hp.ne_zero hm.ne'⟩, Nat.odd_mul.mpr ⟨hpo, heo⟩⟩
  have hdisj : Disjoint A ((A.filter fun e => ¬ p * e ∣ m).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd'
    simp only [hA, Finset.mem_filter, Nat.mem_divisors] at hd he
    exact he.2 hd.1.1
  have hS : S (p * m) = S m + p * ∑ e ∈ A.filter (fun e => ¬ p * e ∣ m), e := by
    unfold S
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_left hp.pos h), Finset.mul_sum]
  have hSm : S m = (∑ e ∈ A.filter (fun e => p * e ∣ m), e) +
      ∑ e ∈ A.filter (fun e => ¬ p * e ∣ m), e := by
    unfold S
    rw [Finset.sum_filter_add_sum_filter_not]
  have hD : (∑ e ∈ A.filter (fun e => p * e ∣ m), e) = if p ∣ m then S (m / p) else 0 := by
    split_ifs with hpm
    · obtain ⟨k, rfl⟩ := hpm
      rw [Nat.mul_div_cancel_left _ hp.pos]
      unfold S
      congr 1
      ext e
      simp only [hA, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨-, -⟩, ho⟩, h⟩
        exact ⟨⟨Nat.dvd_of_mul_dvd_mul_left hp.pos h, by rintro rfl; simp at hm⟩, ho⟩
      · rintro ⟨⟨hek, hk⟩, ho⟩
        exact ⟨⟨⟨Dvd.dvd.mul_left hek p, hm.ne'⟩, ho⟩, Nat.mul_dvd_mul_left p hek⟩
    · rw [Finset.sum_eq_zero]
      intro e he
      simp only [Finset.mem_filter] at he
      exact absurd (Dvd.dvd.trans (Dvd.intro e rfl) he.2) hpm
  rw [hS, ← hD]
  nlinarith [hSm]

lemma hurwitzSet_two :
    hurwitzSet 2 = ↑((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 2).filter
      fun v => (∀ i, v i % 2 = v 0 % 2) ∧ ∑ i, v i ^ 2 = 8) := by
  ext v
  simp only [hurwitzSet, Set.mem_setOf_eq, Finset.coe_filter, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hs⟩
    have hs' : ∑ i, v i ^ 2 = 8 := by simpa using hs
    refine ⟨fun i => ?_, hp, hs'⟩
    have := Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
      (Finset.mem_univ i)
    have hb : v i ^ 2 ≤ 8 := hs' ▸ this
    constructor <;> nlinarith
  · rintro ⟨-, hp, hs⟩
    exact ⟨hp, by simpa using hs⟩

lemma hurwitzCount_two : hurwitzCount 2 = 24 := by
  unfold hurwitzCount
  rw [hurwitzSet_two, Set.ncard_coe_finset]
  decide +kernel

lemma hurwitzCount_two_mul (m : ℕ) : hurwitzCount (2 * m) = hurwitzCount m := by
  have h := hecke Nat.prime_two m
  rw [hurwitzCount_two] at h
  omega

/-- The quaternion core: `R(n) = 24 S(n)`. -/
theorem core : ∀ n : ℕ, 0 < n → hurwitzCount n = 24 * S n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this
      rw [hurwitzCount_one, S_one]
    · set p := n.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hnm⟩ : p ∣ n := Nat.minFac_dvd n
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hnm; omega
        · exact h0
      have hmn : m < n := by
        rw [hnm]
        exact lt_mul_left hm hp.one_lt
      by_cases hp2 : p = 2
      · rw [hnm, hp2, hurwitzCount_two_mul, S_two_mul]
        exact ih m hmn hm
      · have hecke' := hecke hp m
        rw [hurwitzCount_prime hp hp2] at hecke'
        have hS := S_prime_mul hp hp2 hm
        have ihm := ih m hmn hm
        rw [hnm]
        split_ifs at hecke' hS with hpm
        · have hmp : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
          have hmpn : m / p < n := lt_of_le_of_lt (Nat.div_le_self _ _) hmn
          have ihmp := ih (m / p) hmpn hmp
          rw [ihm, ihmp] at hecke'
          nlinarith
        · rw [ihm] at hecke'
          nlinarith

/-- **Jacobi's four-square theorem.** -/
theorem main : A.Statement := statement_of_core core

end TuriMath.JacobiFourSquare
