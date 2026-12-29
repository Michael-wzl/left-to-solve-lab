import Mathlib.Tactic

namespace LeftToSolveLab.MissingFactor

theorem missing_three {T M d : ℕ} (hT : 0 < T) (h : T * M = 3 * d) :
    T ∣ d ↔ 3 ∣ M := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, Nat.eq_of_mul_eq_mul_left hT (by rw [h]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide) (by rw [← h]; ring)⟩

/- On the two parts of the modulus, a third of a signed return has
   either a scalar coordinate zero or a quadratic form zero. -/
theorem trace_factors {R : Type*} [CommRing R] (x y : R) :
    2 * (x^2 + 2*y^2) + (x^2 - 2*y^2) = 3*x^2 + 2*y^2 ∧
    2 * (x^2 + 2*y^2) - (x^2 - 2*y^2) = x^2 + 6*y^2 := by
  constructor <;> ring

theorem archimedean_forms {x y H : ℝ}
    (h₁ : (x + y * Real.sqrt 2)^2 ≤ H^2)
    (h₂ : (x - y * Real.sqrt 2)^2 ≤ H^2) :
    x^2 ≤ H^2 ∧ y^2 ≤ H^2 ∧ 3*x^2 + 2*y^2 ≤ 3*H^2 ∧ x^2 + 6*y^2 ≤ 3*H^2 := by
  have h : x^2 + 2*y^2 ≤ H^2 := by
    nlinarith only [h₁, h₂, congrArg (fun t : ℝ => y^2 * t)
      (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]
  constructor
  · nlinarith [sq_nonneg y]
  constructor
  · nlinarith [sq_nonneg x, sq_nonneg y]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/- For t=s/3 put u=t log(7)/2, L=n log(alpha), q=log Q,
   a=log A or log(sqrt(B/3)). The shift d is the absolute log
   displacement of the nearer real embedding at t. -/
theorem three_times {q a u L d c : ℝ} (hl : L < q + c) (hc : 0 ≤ c)
    (h₁ : a ≤ u + d) (h₂ : a ≤ 2*u + |2*d - L|)
    (h₃ : q ≤ 3*u + |3*d - L|) (h₀ : q ≤ 3*u + L/2)
    (hd : d ≤ L/2) : q + 3*a < 12*u + 2*c := by
  rcases le_total (3*d) L with h | h
  · rw [abs_of_nonpos (by linarith : 3*d - L ≤ 0)] at h₃
    linarith only [h₁, h₃, h₀, hl]
  · rw [abs_of_nonpos (by linarith : 2*d - L ≤ 0)] at h₂
    rw [abs_of_nonneg (by linarith : 0 ≤ 3*d - L)] at h₃
    linarith only [h₂, h₃, hl, hc]

theorem exponent_bound {Q R : ℝ} (hq : 0 < Q) (hr : 0 < R) (t : ℕ)
    (h : Real.log Q + 3 * Real.log R <
       12 * (t * Real.log 7 / 2) + 2 * (Real.log 8 / 2)) :
    Q * R^3 < 8 * (7 : ℝ)^(2*(3*t)) := by
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hq.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  linarith

theorem window {q a b u c g : ℝ} (hprod : q = a + b)
    (ha : q + 3*a < 12*u + 2*c) (hb : q + 3*(b-g)/2 < 12*u + 2*c) :
    (5*q - 24*u - 4*c - 3*g)/3 < a ∧ a < (12*u + 2*c - q)/3 := by
  constructor <;> linarith

theorem two_times {q a u L d c : ℝ} (hl : L < q + c) (hd : d ≤ L/2)
    (h₁ : a ≤ u + d) (h₂ : q ≤ 2*u + |2*d - L|) :
    2*a < 4*u + c := by
  rw [abs_of_nonpos (by linarith : 2*d - L ≤ 0)] at h₂
  linarith

/- Determinant identity for composition of positive representations. -/
theorem compose {R : Type*} [CommRing R] (x y u v : R) :
    (x*u - 6*y*v)^2 + 6*(x*v + y*u)^2 = (x^2 + 6*y^2)*(u^2 + 6*v^2) := by
  ring

theorem square_seven (x y : ZMod 7) : 2*x*y = 0 ↔ x = 0 ∨ y = 0 := by
  revert x y
  decide +kernel

theorem slope_seven (x y : ZMod 7) (h : x^2 - y^2 = 1 ∨ x^2 - y^2 = 2) :
    x ≠ 0 ∧ (y = 0 ∨ y = 2*x ∨ y = -2*x) := by
  revert x y
  decide +kernel

#print axioms missing_three
#print axioms trace_factors
#print axioms archimedean_forms
#print axioms three_times
#print axioms exponent_bound
#print axioms window
#print axioms two_times
#print axioms compose
#print axioms square_seven
#print axioms slope_seven

end LeftToSolveLab.MissingFactor
