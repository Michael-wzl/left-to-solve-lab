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

/-- The local gcd is computed equally well using the cofactor, including
    either sign in the two norm-one group orders. -/
theorem cofactor_gcd (z B ε σ : ℤ) (hs : σ^2 = 1) :
    Nat.gcd (z-σ).natAbs (z*B-ε).natAbs =
    Nat.gcd (z-σ).natAbs (B-ε*σ).natAbs := by
  have iffD (a : ℕ) (x : ℤ) : a ∣ x.natAbs ↔ (a:ℤ) ∣ x :=
    Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    let g := Nat.gcd (z-σ).natAbs (z*B-ε).natAbs
    have h₁ : (g:ℤ) ∣ z-σ := (iffD g _).mp (Nat.gcd_dvd_left _ _)
    have h₂ : (g:ℤ) ∣ z*B-ε := (iffD g _).mp (Nat.gcd_dvd_right _ _)
    apply (iffD g _).mpr
    rw [show B-ε*σ = σ*((z*B-ε)-(z-σ)*B) by linear_combination -B*hs]
    exact dvd_mul_of_dvd_right (dvd_sub h₂ (dvd_mul_of_dvd_left h₁ _)) _
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    let g := Nat.gcd (z-σ).natAbs (B-ε*σ).natAbs
    have h₁ : (g:ℤ) ∣ z-σ := (iffD g _).mp (Nat.gcd_dvd_left _ _)
    have h₂ : (g:ℤ) ∣ B-ε*σ := (iffD g _).mp (Nat.gcd_dvd_right _ _)
    apply (iffD g _).mpr
    rw [show z*B-ε = (z-σ)*B+σ*(B-ε*σ) by linear_combination ε*hs]
    exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)

/-- At a prime divisor use the cyclic local norm-one group, before
    quotienting by signs. Take S = z - (2/z) and R = Q - ε. -/
theorem local_return {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    {w β : G} {S R n : ℕ} (hβ : orderOf β = 2*n)
    (hS : 2*n ∣ S) (hR : 2*n ∣ R) (hs : w^S = 1) (hr : w^R = 1) :
    2*n*(Nat.gcd S R / (2*n)) = Nat.gcd S R ∧
    w^(Nat.gcd S R / (2*n)) ∈ zpowers β := by
  have hd := Nat.mul_div_cancel' (Nat.dvd_gcd hS hR)
  refine ⟨hd, common_power hβ ?_⟩
  rw [← pow_mul, hd]
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr hs) (orderOf_dvd_iff_pow_eq_one.mpr hr))

/-- If a local order t divides e = A*B but misses the part A supported
    on primes up to L, a prime above L divides every local signed return. -/
theorem large_prime {t A B L : ℕ} (hL : 2 ≤ L)
    (hr : ∀ p : ℕ, p.Prime → p ∣ B → L < p)
    (ht : t ∣ A*B) (ha : ¬ t ∣ A) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ p ∣ t ∧ ∀ a : ℕ, t ∣ 2*a → p ∣ a := by
  have hn : Nat.gcd t B ≠ 1 := by
    intro h
    exact ha (Nat.Coprime.dvd_of_dvd_mul_right h ht)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have hpt := hd.trans (Nat.gcd_dvd_left _ _)
  have hpl := hr p hp (hd.trans (Nat.gcd_dvd_right _ _))
  refine ⟨p,hp,hpl,hpt,?_⟩
  intro a h
  exact (hp.dvd_mul.mp (hpt.trans h)).resolve_left
    (fun h2 => (Nat.not_le.mpr (hL.trans_lt hpl)) (Nat.le_of_dvd (by decide) h2))

#print axioms cofactor_gcd
#print axioms local_return
#print axioms large_prime
#print axioms common_power
#print axioms cover
#print axioms two_groups

end LeftToSolveLab.OrderProducts
