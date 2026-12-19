import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/- Algebra used in paired-seven.md. The inputs from higher reciprocity and
   the arithmetic of the two indices are proved on paper. -/
namespace LeftToSolveLab.PairedSeven

/-- With H = 2h and B = εe, a discrepancy kills both exponents.
    Neither e nor the character sum C needs to be invertible. -/
theorem discrepancy {K : Type*} [Field K] {a H c C m B : K}
    (h₁ : a*c = H*m) (h₂ : a*C = H*B) (hne : c*B - C*m ≠ 0) :
    a = 0 ∧ H = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show a*(c*B - C*m) = 0 by
      linear_combination B*h₁ - m*h₂)).resolve_right hne
  · apply (mul_eq_zero.mp (show H*(c*B - C*m) = 0 by
      linear_combination C*h₁ - c*h₂)).resolve_right hne

/-- Coordinates of (3 + √2)^a. -/
def coords : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | a+1 => let (x, y) := coords a
           (3*x + 2*y, x + 3*y)

def term (A P : ℤ) (a : ℕ) : ℤ := P*(coords a).1 - A*(coords a).2

theorem recurrence (A P : ℤ) (a : ℕ) :
    term A P (a+2) = 6*term A P (a+1) - 7*term A P a := by
  simp only [term, coords]
  ring

theorem initial (A P : ℤ) : term A P 0 = P ∧ term A P 1 = 3*P-A := by
  simp [term, coords, mul_comm]

/-- Coefficient of √2 after clearing denominators in w^a = δ^g. -/
theorem cross (A P : ℤ) (a : ℕ) :
    ((coords a).2*A - (coords a).1*P) - ((coords a).1*P - (coords a).2*A)
      = -2 * term A P a := by
  unfold term
  ring

theorem pair_exponent {x A η : ℤ} (h : A^2 - 2*x^2 = 1) (hs : η^2 = 1) :
    (A-x-η)*(A+x+η) = x*(x-2*η) := by
  linear_combination h - hs

section Powers
variable {G : Type*} [Monoid G] {w δ x y : G} {n a b e r j u k J : ℕ}

/-- An inverse modulo n suffices for cancelling powers on n-th roots. -/
theorem cancel_power (hx : x^n = 1) (hy : y^n = 1)
    (hu : b*u ≡ 1 [MOD n]) (heq : x^b = y^b) : x = y := by
  have h := congrArg (fun z : G => z^u) heq
  simp only [← pow_mul] at h
  rw [pow_eq_pow_of_modEq hu hx, pow_eq_pow_of_modEq hu hy, pow_one, pow_one] at h
  exact h

/-- Apply on both components with k = e_other / 3 and e*k = E. -/
theorem combine (hd : δ^n = 1) (hj : j*k ≡ J [MOD n])
    (hw : w^e = δ^j) : w^(e*k) = δ^J := by
  rw [pow_mul, hw, ← pow_mul]
  exact pow_eq_pow_of_modEq hj hd

theorem separate (hd : δ^n = 1) (hj : j*k ≡ J [MOD n])
    (hw : w^(e*n) = 1) (hu : k*u ≡ 1 [MOD n])
    (heq : w^(e*k) = δ^J) : w^e = δ^j := by
  apply cancel_power (b := k) (n := n) (u := u)
  · rwa [← pow_mul]
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hd, one_pow]
  · exact hu
  · rw [← pow_mul, ← pow_mul, heq]
    exact (pow_eq_pow_of_modEq hj hd).symm

/-- With n = pq and j = J, this gives an explicit occurrence of δ. -/
theorem reverse_hit (hd : δ^n = 1) (hu : j*u ≡ 1 [MOD n])
    (hw : w^e = δ^j) : w^(e*u) = δ := by
  rw [pow_mul, hw, ← pow_mul, pow_eq_pow_of_modEq hu hd, pow_one]

/-- Recover the exact target from any hit and the half-power check.
    On one side a = n^d, the hit time is a*b and the exponent is a*r.
    The signed local sum supplies hphase even when n divides a. -/
theorem recover (hd : δ^n = 1) (hhit : w^(a*b) = δ)
    (hw : w^(a*r*n) = 1) (hu : b*u ≡ 1 [MOD n])
    (hphase : r ≡ j*b [MOD n]) : w^(a*r) = δ^j := by
  apply cancel_power (b := b) (n := n) (u := u)
  · rwa [← pow_mul]
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hd, one_pow]
  · exact hu
  · rw [← pow_mul, ← pow_mul, show a*r*b = a*b*r by ring, pow_mul, hhit]
    exact pow_eq_pow_of_modEq hphase hd

end Powers

section Intersection
variable {G : Type*} [CommGroup G] {w d : G} {r h c n B t : ℕ}

/-- A relation at a nonzero target removes the corresponding index from
    the order of the adjusted element. B is the index-free part of r*M. -/
theorem unblocked (hw : w^r = d^h) (hp : w^(n^(t+1)*B) = 1)
    (hclass : c*h ≡ r [MOD n^(t+1)]) (hf : ¬ n ∣ h*B) :
    ¬ n ∣ orderOf (w^c / d) := by
  intro hd
  apply hf
  apply dvd_trans hd
  apply orderOf_dvd_of_pow_eq_one
  rw [div_pow, div_eq_one, ← pow_mul, pow_mul d, ← hw, ← pow_mul]
  rw [← Nat.mul_assoc]
  exact pow_eq_pow_of_modEq (hclass.mul_right' B) hp

/-- The opposite inclusion in the intersection formula. All powers of d
    with exponent divisible by gcd(m, orderOf d) lie in the group of w. -/
theorem attainable (hdiv : Nat.gcd (orderOf (w^c / d)) (orderOf d) ∣ h) :
    d^h ∈ Subgroup.zpowers w := by
  let m := orderOf (w^c / d)
  have hm : d^m ∈ Subgroup.zpowers w := by
    have he : (w^c / d)^m = 1 := pow_orderOf_eq_one _
    rw [div_pow, div_eq_one, ← pow_mul] at he
    rw [← he]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers w) _
  have hg : d^(Nat.gcd m (orderOf d)) ∈ Subgroup.zpowers w := by
    rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul,
        zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    exact Subgroup.zpow_mem _ hm _
  obtain ⟨u, hu⟩ := hdiv
  rw [hu, pow_mul]
  exact Subgroup.pow_mem _ hg u

end Intersection

#print axioms discrepancy
#print axioms recurrence
#print axioms initial
#print axioms cross
#print axioms pair_exponent
#print axioms combine
#print axioms separate
#print axioms reverse_hit
#print axioms recover
#print axioms unblocked
#print axioms attainable
end LeftToSolveLab.PairedSeven
