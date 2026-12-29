import Mathlib.Tactic

namespace LeftToSolveLab.OrderProducts

open Finset Subgroup

/-- Work in the cyclic image of the two generators, modulo global signs.
    The roots of x^n = 1 are exactly the powers of the surviving Pell unit. -/
theorem common_power {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    {w δ : G} {a n : ℕ} (hd : orderOf δ = n) (hw : (w^n)^a = 1) :
    w^a ∈ zpowers δ := by
  classical
  subst n
  let R : Finset G := univ.filter fun x => x ^ orderOf δ = 1
  let S : Finset G := (zpowers δ : Set G).toFinset
  have sub : S ⊆ R := by
    intro x hx
    have h : x ∈ zpowers δ := by simpa [S] using hx
    obtain ⟨i,rfl⟩ := h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
  have hcard : S.card = orderOf δ := by
    simp [S,Set.toFinset_card,Fintype.card_zpowers]
  have eq : S = R := eq_of_subset_of_card_le sub (by
    rw [hcard]
    exact IsCyclic.card_pow_eq_one_le (orderOf_pos δ))
  have hit : w^a ∈ R := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← pow_mul,mul_comm,pow_mul,hw]
  rw [← eq] at hit
  simpa [S] using hit

/-- Weights m are logarithms of prime powers. A certificate at a
    multiple a bounds the entire weight whose local orders divide a.
    Fractional covers are allowed, with overlaps counted explicitly. -/
theorem cover {ι : Type*} (I : Finset ι) (A : Finset ℕ) (t : ι → ℕ)
    (m : ι → ℝ) (c B : ℕ → ℝ)
    (hm : ∀ i ∈ I, 0 ≤ m i) (hc : ∀ a ∈ A, 0 ≤ c a)
    (hcov : ∀ i ∈ I, 1 ≤ ∑ a ∈ A, if t i ∣ a then c a else 0)
    (hcost : ∀ a ∈ A, (∑ i ∈ I, if t i ∣ a then m i else 0) ≤ B a) :
    ∑ i ∈ I, m i ≤ ∑ a ∈ A, c a * B a := by
  calc
    _ ≤ ∑ i ∈ I, (∑ a ∈ A, if t i ∣ a then c a else 0) * m i := by
      apply sum_le_sum
      intro i hi
      simpa using mul_le_mul_of_nonneg_right (hcov i hi) (hm i hi)
    _ = ∑ a ∈ A, c a * (∑ i ∈ I, if t i ∣ a then m i else 0) := by
      simp only [sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro i _
      by_cases h : t i ∣ a <;> simp [h]
    _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hcost a ha) (hc a ha)

/-- Two local-order groups, with no size hypothesis on their lcm.
    L denotes log_alpha Q. The estimates u,v are in the same units. -/
theorem two_groups {n L u v a b : ℝ} (hn : 41 ≤ n) (hL : n-2 < L)
    (ha : 10*a ≤ n) (hb : 10*b ≤ n)
    (hu : 9*u^2 ≤ 20*n*a) (hv : 9*v^2 ≤ 20*n*b) :
    u+v < L := by
  have h : 0 ≤ n := by linarith
  have h₂ : 9*(u+v)^2 ≤ 8*n^2 := by
    nlinarith [sq_nonneg (u-v), mul_le_mul_of_nonneg_left ha h, mul_le_mul_of_nonneg_left hb h]
  by_contra! hh
  nlinarith [mul_nonneg (show 0 ≤ u+v-(n-2) by linarith)
    (show 0 ≤ u+v+(n-2) by linarith)]

#print axioms common_power
#print axioms cover
#print axioms two_groups

end LeftToSolveLab.OrderProducts
