import Mathlib.Tactic

namespace LeftToSolveLab.ReturnDeterminant

open Matrix

/-- Each point satisfies two congruences at its own modulus.
    The common divisor of a row can be taken out of the determinant. -/
theorem row_product {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g u v : ι → R) (p q : ι → ℕ)
    (hu : ∀ i, g i ∣ u i - 1) (hv : ∀ i, g i ∣ v i - 1) :
    (∏ i, g i) ∣ (Matrix.of fun i j => u i ^ p j * v i ^ q j - 1).det := by
  have h : ∀ i j, g i ∣ u i ^ p j * v i ^ q j - 1 := by
    intro i j
    have a := (hu i).trans (sub_one_dvd_pow_sub_one (u i) (p j))
    have b := (hv i).trans (sub_one_dvd_pow_sub_one (v i) (q j))
    rw [show u i ^ p j * v i ^ q j - 1 =
      (u i ^ p j - 1) * v i ^ q j + (v i ^ q j - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left a _) b
  choose f hf using h
  refine ⟨(Matrix.of f).det, ?_⟩
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  exact hf i j

/-- A difference of two omitted weights, allowing a signed second term. -/
theorem omission {w x y x' y' b t t' : ℝ}
    (h' : 0 ≤ x') (hx : x ≤ w)
    (hy : |y| ≤ b) (hy' : |y'| ≤ b)
    (ht : t ≤ x + y) (ht' : x' + y' ≤ t') :
    t - t' ≤ w + 2*b := by
  linarith [(abs_le.mp hy).2, (abs_le.mp hy').1]

/-- If all column weights are evaluated at one reference point, changing
    the omitted column accounts for their entire difference. -/
theorem deleted_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    (∑ p ∈ S.erase i, f p) - (∑ p ∈ S.erase j, f p) = f j - f i := by
  linarith [Finset.add_sum_erase S f hi, Finset.add_sum_erase S f hj]

/-- Difference between two monomial weights away from an exact tie. -/
theorem linear_band {u v u' v' p q b c : ℝ}
    (h : |q*v - p*u - b| ≤ c) (h' : |q*v' - p*u' - b| ≤ c) :
    |q*(v-v') - p*(u-u')| ≤ 2*c := by
  rw [show q*(v-v') - p*(u-u') = (q*v-p*u-b)-(q*v'-p*u'-b) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- A nonzero determinant cannot meet the two log bounds. Here M=N X/H,
    W=d X, and E is the bound for log of the term count. -/
theorem determinant_gap {D M W E : ℝ} (hm : 0 < M) (hw : 128*W ≤ M)
    (he : 4*E ≤ M) (lower : M ≤ D)
    (upper : D ≤ 2*E + 12*W + 8*M/128) : False := by
  linarith

/-- Supporting exponent polygons at two vertices have disjoint interiors. -/
theorem separation {i j a b c d u v x y : ℝ}
    (h₁ : a*u+b*v+d ≤ i*u+j*v+c) (h₂ : i*x+j*y+c ≤ a*x+b*y+d) :
    0 ≤ (i-a)*(u-x) + (j-b)*(v-y) := by
  linarith

/-- An active term at the original point trails by at most twice the
    tolerance at the nearby edge. -/
theorem near_edge {gap slope step D R : ℝ} (h : gap ≤ R)
    (hs : |slope| ≤ D) (ht : D * |step| ≤ R) :
    gap + slope * step ≤ 2*R := by
  have hh := (le_abs_self (slope*step)).trans
    ((abs_mul slope step).le.trans ((mul_le_mul_of_nonneg_right hs (abs_nonneg step)).trans ht))
  linarith

/-- After multiplying the gap by the positive slope denominator q,
    a nonconstant affine gap has slope with absolute value at least 1.
    It cannot remain nonnegative over the indicated distance both ways. -/
theorem constant_on_edge {q gap m L R x : ℝ}
    (hp : 0 < q) (hq : q ≤ L) (hr : 0 ≤ R)
    (hg : gap ≤ 2*R) (ht : 2*L*R < x)
    (h₁ : 0 ≤ q*gap + m*x) (h₂ : 0 ≤ q*gap - m*x)
    (hm : m = 0 ∨ 1 ≤ |m|) : m = 0 := by
  rcases hm with hm|hm
  · exact hm
  have h : q*gap < x := lt_of_le_of_lt
    ((mul_le_mul_of_nonneg_left hg hp.le).trans
    (by nlinarith : q*(2*R) ≤ 2*L*R)) ht
  have hL : 0 < L := hp.trans_le hq
  have hx : 0 < x := (by positivity : 0 ≤ 2*L*R).trans_lt ht
  rcases le_abs.mp hm with hm|hm
  · nlinarith
  · nlinarith

/-- If a term leads at some height it is above each chord through
    two other terms at every height, at that same first coordinate. -/
theorem intervening {i j k a b c t v u R : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hi : i = t*j + (1-t)*k)
    (h₁ : b+j*u ≤ a+i*u) (h₂ : c+k*u ≤ a+i*u)
    (hb : R ≤ b+j*v) (hc : R ≤ c+k*v) : R ≤ a+i*v := by
  have h : t*(b+j*u)+(1-t)*(c+k*u) ≤ t*(a+i*u)+(1-t)*(a+i*u) :=
    add_le_add (mul_le_mul_of_nonneg_left h₁ ht) (mul_le_mul_of_nonneg_left h₂ (by linarith))
  have h' : t*R+(1-t)*R ≤ t*(b+j*v)+(1-t)*(c+k*v) :=
    add_le_add (mul_le_mul_of_nonneg_left hb ht) (mul_le_mul_of_nonneg_left hc (by linarith))
  subst i
  linarith

/-- Arithmetic in the count after partitioning into boxes. -/
theorem box_total (A H : ℕ) :
    (A * H^2) * (A * H^2) * H^2 * (A * H * H^3) = A^3 * H^10 := by
  ring

#print axioms row_product
#print axioms omission
#print axioms deleted_sum
#print axioms linear_band
#print axioms determinant_gap
#print axioms separation
#print axioms near_edge
#print axioms constant_on_edge
#print axioms intervening
#print axioms box_total

end LeftToSolveLab.ReturnDeterminant
