import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

/-! The Gaussian reformulation of the additional-solution question.
The link back to cyclotomic arrays uses the written counting theorem. -/
namespace LeftToSolveLab.ExtraNorm

open Zsqrtd

/-- At equal norms, divisibility by z or its conjugate means a standard solution. -/
def HasExtra (z : GaussianInt) : Prop :=
  ∃ w : GaussianInt, w.norm = z.norm ∧ ¬ z ∣ w ∧ ¬ star z ∣ w

private theorem conj_dvd {x y : GaussianInt} (h : x ∣ y) : star x ∣ star y := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨star a, by rw [star_mul, mul_comm]⟩

private theorem norm_dvd {z : GaussianInt} (hc : IsCoprime z (star z))
    {m : ℤ} (h : z ∣ (m : GaussianInt)) : z.norm ∣ m := by
  rw [← intCast_dvd_intCast (d := -1), norm_eq_mul_conj]
  apply hc.mul_dvd h
  simpa only [star_intCast] using conj_dvd h

theorem prime_norm_iff {z : GaussianInt} (hc : IsCoprime z (star z)) :
    Nat.Prime z.norm.natAbs ↔ Prime z := by
  rw [← Int.prime_iff_natAbs_prime]
  constructor
  · intro h
    apply Irreducible.prime
    refine ⟨fun hu => h.not_isUnit ((isUnit_iff_norm_isUnit z).mp hu), ?_⟩
    intro a b he
    have hd := h.irreducible.isUnit_or_isUnit
      (show z.norm = a.norm * b.norm by rw [he, norm_mul])
    exact hd.imp (isUnit_iff_norm_isUnit a).mpr (isUnit_iff_norm_isUnit b).mpr
  · intro hp
    refine ⟨mt GaussianInt.norm_eq_zero.mp hp.ne_zero,
      fun h => hp.not_isUnit ((isUnit_iff_norm_isUnit z).mpr h), ?_⟩
    intro a b h
    have h1 : z ∣ (a : GaussianInt)*b := by
      have h2 := Int.cast_dvd_cast (α := GaussianInt) _ _ h
      rw [norm_eq_mul_conj, Int.cast_mul] at h2
      exact dvd_trans (dvd_mul_right _ _) h2
    exact (hp.dvd_or_dvd h1).imp (norm_dvd hc) (norm_dvd hc)

/-- A mixed product supplies a genuinely different representation exactly
in the composite case, under the indicated primitivity conditions. -/
theorem extra_iff {z : GaussianInt} (hc : IsCoprime z (star z)) (hz : z ≠ 0)
    (hu : ¬ IsUnit z) : HasExtra z ↔ ¬ Nat.Prime z.norm.natAbs := by
  rw [prime_norm_iff hc]
  constructor
  · rintro ⟨w, hw, h1, h2⟩ hp
    have hw' : z ∣ w * star w := by
      rw [← norm_eq_mul_conj, hw, norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases hp.dvd_or_dvd hw' with h | h
    · exact h1 h
    · apply h2
      simpa only [star_star] using conj_dvd h
  · intro hp
    have hirr := mt Irreducible.prime hp
    obtain ⟨a,b,rfl,ha,hb⟩ : ∃ a b, z = a*b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
      simpa [irreducible_iff, hu, not_forall, not_or] using hirr
    obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hz
    refine ⟨a * star b, by simp only [norm_mul,norm_conj], ?_, ?_⟩
    · intro hd
      have db := (mul_dvd_mul_iff_left ha0).mp hd
      apply hb
      apply hc.isUnit_of_dvd' (dvd_mul_left _ _)
      exact dvd_trans db (conj_dvd (dvd_mul_left _ _))
    · intro hd
      have hs : star b ≠ 0 := by simpa using hb0
      rw [star_mul, mul_comm (star b)] at hd
      have da := (mul_dvd_mul_iff_right hs).mp hd
      apply ha
      apply hc.isUnit_of_dvd' (dvd_mul_right _ _)
      apply dvd_trans _ (conj_dvd (dvd_mul_right _ _))
      simpa only [star_star] using conj_dvd da

/-- Explicit Bezout identities at the two neighbours from the negative Pell equation. -/
theorem neighbours (a h : ℤ) (he : a^2-2*h^2 = -1) :
    let l : GaussianInt := ⟨h, a-h⟩
    let u : GaussianInt := ⟨h, a+h⟩
    IsCoprime l (star l) ∧ IsCoprime u (star u) := by
  dsimp only
  constructor
  · refine ⟨⟨h,h⟩,⟨0,-a⟩,?_⟩
    ext <;> simp [re_mul, im_mul] <;> first | ring1 | linear_combination -he
  · refine ⟨⟨2*h+a,0⟩,⟨a+h,-(a+h)⟩,?_⟩
    ext <;> simp [re_mul, im_mul] <;> first | ring1 | linear_combination -he

def base : Zsqrtd 2 := ⟨1,1⟩
def pell (k : ℕ) := (base^k).im
def companion (k : ℕ) := (base^k).re

private theorem size (k : ℕ) : 1 ≤ companion k ∧ (k:ℤ) ≤ pell k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have ka : companion (k+1) = companion k + 2*pell k := by
      unfold companion pell
      rw [pow_succ, re_mul]
      simp [base]
    have kb : pell (k+1) = companion k + pell k := by
      unfold companion pell
      rw [pow_succ, im_mul]
      simp [base]
    omega

private theorem negative_pell {k : ℕ} (hk : Odd k) :
    (companion k)^2 - 2*(pell k)^2 = -1 := by
  have hx : (base^k).norm = -1 := by
    change normMonoidHom (base^k) = -1
    rw [map_pow, show normMonoidHom base = -1 by decide, hk.neg_one_pow]
  rw [norm_def] at hx
  unfold companion pell
  linear_combination hx

def lower (k : ℕ) : GaussianInt := ⟨pell k, companion k - pell k⟩
def upper (k : ℕ) : GaussianInt := ⟨pell k, companion k + pell k⟩

private theorem at_neighbours {k : ℕ} (hk : 1 ≤ k) :
    (lower k).norm = pell (2*k-1) ∧ (upper k).norm = pell (2*k+1) := by
  have hinv : base * (⟨-1,1⟩ : Zsqrtd 2) = 1 := by decide
  have hlo : base^(2*k-1) = (base^k)^2 * (⟨-1,1⟩ : Zsqrtd 2) := by
    rw [← pow_mul, Nat.mul_comm k 2, ← show 2*k-1+1 = 2*k by omega,
        pow_succ base (2*k-1), mul_assoc, hinv, mul_one, Nat.add_sub_cancel]
  have hhi : base^(2*k+1) = (base^k)^2 * base := by
    rw [pow_succ, ← pow_mul, Nat.mul_comm k 2]
  unfold lower upper companion pell
  rw [hlo,hhi]
  constructor <;> simp [norm_def, pow_two, re_mul, im_mul, base] <;> ring

private theorem by_size (z : GaussianInt) (hc : IsCoprime z (star z)) (hr : 2 ≤ z.re) :
    HasExtra z ↔ ¬ Nat.Prime z.norm.natAbs := by
  have hn : 1 < z.norm := by
    rw [norm_def]
    nlinarith [sq_nonneg z.im]
  apply extra_iff hc
  · intro h
    rw [h, norm_zero] at hn
    omega
  · intro h
    have := (norm_eq_one_iff' (d := -1) (by decide) z).mpr h
    omega

/-- This step uses odd k alone, without primality of 2k±1 or any power test. -/
theorem pell_criterion {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) :
    (HasExtra (lower k) ∨ HasExtra (upper k)) ↔
      ¬ (Nat.Prime (pell (2*k-1)).natAbs ∧ Nat.Prime (pell (2*k+1)).natAbs) := by
  obtain ⟨cl,cu⟩ := neighbours _ _ (negative_pell ho)
  obtain ⟨hl,hu⟩ := at_neighbours (k := k) (by omega)
  have hs : 2 ≤ pell k := by have := size k; omega
  rw [by_size (lower k) cl hs, by_size (upper k) cu hs, hl, hu]
  tauto

def Misses (z w : GaussianInt) : Prop := ¬ z ∣ w ∧ ¬ star z ∣ w

def JointExtra (z t : GaussianInt) : Prop :=
  ∃ w : GaussianInt, w.norm = z.norm*t.norm ∧ (Misses z w ∨ Misses t w)

theorem cross_coprime {k : ℕ} (ho : Odd k) :
    IsCoprime (lower k).norm (upper k).norm := by
  let a := companion k
  let h := pell k
  have he : a^2-2*h^2 = -1 := negative_pell ho
  refine ⟨a^2+2*h^2+3*a*h, -a*h, ?_⟩
  change (a^2+2*h^2+3*a*h)*(h*h-(-1)*(a-h)*(a-h))+
    -a*h*(h*h-(-1)*(a+h)*(a+h)) = 1
  linear_combination (a^2-2*h^2-1)*he

private theorem append_other {z t : GaussianInt} (hc : IsCoprime z.norm t.norm)
    (he : HasExtra z) :
    ∃ w : GaussianInt, w.norm = z.norm*t.norm ∧ Misses z w := by
  obtain ⟨x,hx,h1,h2⟩ := he
  have h := hc.map (Int.castRingHom GaussianInt)
  change IsCoprime (z.norm : GaussianInt) (t.norm : GaussianInt) at h
  rw [norm_eq_mul_conj, norm_eq_mul_conj] at h
  have h' := h.of_isCoprime_of_dvd_right (dvd_mul_right t (star t))
  have h₁ := h'.of_isCoprime_of_dvd_left (dvd_mul_right z (star z))
  have h₂ := h'.of_isCoprime_of_dvd_left (dvd_mul_left (star z) z)
  exact ⟨x*t, by rw [norm_mul,hx], fun d => h1 (h₁.dvd_of_dvd_mul_right d),
    fun d => h2 (h₂.dvd_of_dvd_mul_right d)⟩

private theorem cannot_miss {z w : GaussianInt} (hp : Prime z)
    (h : z.norm ∣ w.norm) : ¬Misses z w := by
  have hd := Int.cast_dvd_cast (α := GaussianInt) _ _ h
  rw [norm_eq_mul_conj, norm_eq_mul_conj] at hd
  rintro ⟨h1,h2⟩
  rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) hd) with hh|hh
  · exact h1 hh
  · apply h2
    simpa only [star_star] using conj_dvd hh

/-- A single representation of the product missing both orientations
of either factor is equivalent to a new representation at one neighbour. -/
theorem joint_criterion {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) :
    JointExtra (lower k) (upper k) ↔ HasExtra (lower k) ∨ HasExtra (upper k) := by
  have hc := cross_coprime ho
  constructor
  · rintro ⟨w,hw,hm⟩
    apply (pell_criterion hk ho).mpr
    obtain ⟨hl,hu⟩ := at_neighbours (k := k) (by omega)
    obtain ⟨cl,cu⟩ := neighbours _ _ (negative_pell ho)
    rw [← hl, ← hu, prime_norm_iff (z := lower k) cl, prime_norm_iff (z := upper k) cu]
    rintro ⟨pl,pu⟩
    exact hm.elim (cannot_miss (w := w) pl (by rw [hw]; exact dvd_mul_right _ _))
      (cannot_miss (w := w) pu (by rw [hw]; exact dvd_mul_left _ _))
  · rintro (hl | hu)
    · obtain ⟨w,hw,hm⟩ := append_other hc hl
      exact ⟨w,hw,Or.inl hm⟩
    · obtain ⟨w,hw,hm⟩ := append_other hc.symm hu
      exact ⟨w,hw.trans (mul_comm _ _),Or.inr hm⟩

theorem examples :
    (985:ℤ)^2 + 408^2 = 320^2 + 1017^2 ∧
    (985:ℤ)^2 + 2378^2 = 1703^2 + 1930^2 := by decide +kernel

#print axioms prime_norm_iff
#print axioms extra_iff
#print axioms neighbours
#print axioms pell_criterion
#print axioms joint_criterion
#print axioms examples
end LeftToSolveLab.ExtraNorm
