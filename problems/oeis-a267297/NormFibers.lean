import Mathlib.Tactic

/-! Algebra and explicit autocorrelation certificates for correlation-tests.md.
The global power-symbol and Jacobi sum formulas remain written proofs. -/
namespace LeftToSolveLab.NormFibers

/-- In a two-dimensional space, vectors on distinct lines attain every target. -/
theorem attain {K : Type*} [Field K] {a b c d : K}
    (h : a*d-b*c ≠ 0) (x y : K) :
    ∃ u v : K, u*a+v*c = x ∧ u*b+v*d = y := by
  refine ⟨(d*x-c*y)/(a*d-b*c), (a*y-b*x)/(a*d-b*c), ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

/-- All values with vanishing second component are trivial precisely
when the two coordinates are proportional, provided one second component is nonzero. -/
theorem horizontal {K : Type*} [Field K] (S : Submodule K (K × K))
    {v : K × K} (hv : v ∈ S) (h : v.2 ≠ 0) :
    (∀ w ∈ S, w.2 = 0 → w.1 = 0) ↔
      ∃ b : K, ∀ w ∈ S, w.1 = b*w.2 := by
  constructor
  · intro h0
    refine ⟨v.1/v.2, fun w hw => ?_⟩
    have hz := h0 _ (S.sub_mem (S.smul_mem v.2 hw) (S.smul_mem w.2 hv))
        (by simp [mul_comm])
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hz
    rw [div_mul_eq_mul_div, eq_div_iff h]
    linear_combination hz
  · rintro ⟨b,hb⟩ w hw hzero
    rw [hb w hw, hzero, mul_zero]

/-- The power of n gained in the successive norm congruence. -/
theorem norm_precision (n i j a : ℕ) (h : i ≤ j) :
    n^j ∣ n^i * (n^(j-i) * a) := by
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  exact dvd_mul_right _ _

/-- Cancellation turning the Jacobi derivative into the trace weight.
Here R=n*s=0 in the coefficient ring and E represents epsilon^(j-1). -/
theorem trace_weight {A : Type*} [CommRing A] (n s e E u : A)
    (hn : n*s = 0) (hE : E^2 = 1) :
    (n*(e*E)-E)*(s*(e*E)*u) = -s*e*u := by
  linear_combination e^2*E^2*u*hn - s*e*u*hE

/-- The numerical end of the corrected-ideal density bound, at index 17. -/
theorem density_bound :
    (1-16/6561 : ℚ)^4*(1-1/289)*(1-1/17) > 928/1000 := by
  norm_num

/-- A coefficient formula for cyclic shifts, with indices reduced mod 17. -/
private def corr (a : List (ℤ × ℤ)) (t : ℕ) : ℤ :=
  ((List.range 17).map fun i =>
    let u := a[i]!
    let v := a[(i+t)%17]!
    u.1*v.1 + 2*u.2*v.2).sum

private def verifies (a : List (ℤ × ℤ)) (d : ℤ) : Bool :=
  (a.length == 17) &&
  ((a.map Prod.fst).sum == 1136689) &&
  ((List.range 17).all fun i =>
    let u := a[i]!
    let v := a[(17-i)%17]!
    u.1 == v.1 && u.2 == -v.2 &&
      (corr a i == if i == 0 then (1136689:ℤ)^2 else 0)) &&
  ((2*((List.range 17).map fun (i : ℕ) => (i:ℤ) * (a[i]!).2).sum - d*1136689) % 17 == 0)

private def arr1 : List (ℤ × ℤ) :=
  [(307505,0), (-160172,-126210), (-87484,-129386), (329488,-291304), (120004,-13678), (127056,82240), (-163136,-1904), (136352,-187196), (112484,157210), (112484,-157210), (136352,187196), (-163136,1904), (127056,-82240), (120004,13678), (329488,291304), (-87484,129386), (-160172,126210)]

private def arr2 : List (ℤ × ℤ) :=
  [(-385679,0), (133452,-108662), (-104900,-127944), (29316,54018), (140792,-139136), (114016,337296), (87868,157060), (278752,-111802), (81888,-84418), (81888,84418), (278752,111802), (87868,-157060), (114016,-337296), (140792,139136), (29316,-54018), (-104900,127944), (133452,108662)]

set_option maxRecDepth 4096 in
theorem arrays : verifies arr1 1 = true ∧ verifies arr2 0 = true := by
  decide +kernel

/-- Each coefficient of a product is at most 17*6^2 < 1024. The
base-1024 digits below encode cyclic convolution modulo T^17-1. -/
private def pack (a : List (ℤ × ℤ)) : ℕ :=
  a.foldr (fun t v => ((t.1 - 3*t.2) % 7).toNat + 1024*v) 0

private def reduceDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, v => (v%1024)%7 + 1024 * reduceDigits k (v/1024)

private def mul7 (a b : ℕ) : ℕ :=
  reduceDigits 17 ((a*b) % (1024^17-1))

private def power7 (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, m =>
    let r := power7 a k (m/2)
    let t := mul7 r r
    if m % 2 == 0 then t else mul7 t a

private def expo : ℕ := (7^16-1)/17

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem values_at_seven :
    expo < 2^41 ∧ power7 (pack arr1) 41 expo = 1 ∧
    power7 (pack arr2) 41 expo = 1024 := by
  decide +kernel

#print axioms values_at_seven
#print axioms attain
#print axioms horizontal
#print axioms norm_precision
#print axioms trace_weight
#print axioms density_bound
#print axioms arrays

end LeftToSolveLab.NormFibers
