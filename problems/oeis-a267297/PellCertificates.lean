import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace LeftToSolveLab.A267297

private def unit : Zsqrtd 2 := ⟨1, 1⟩

/-- The coefficient of √2 in (1 + √2)^n, as in the upstream reduction R1. -/
def pell (n : ℕ) : ℕ := ((unit ^ n).im).natAbs

private theorem positive_coordinates (n : ℕ) :
    0 < (unit ^ n).re ∧ 0 ≤ (unit ^ n).im := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, unit, mul_one] at *
    constructor <;> omega

private theorem pell_strictMono : StrictMono pell := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := positive_coordinates n
  have h' := positive_coordinates (n+1)
  unfold pell
  apply Int.ofNat_lt.mp
  rw [Int.natAbs_of_nonneg h.2, Int.natAbs_of_nonneg h'.2, pow_succ]
  simp only [Zsqrtd.im_mul, unit, mul_one] at *
  omega

private theorem im_dvd_power (z : Zsqrtd 2) (k : ℕ) : z.im ∣ (z^k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

theorem pell_prime_index {n : ℕ} (hn : 2 ≤ n) (hp : (pell n).Prime) : n.Prime := by
  by_contra hc
  obtain ⟨d, hd, h₂, hlt⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have hdiv : pell d ∣ pell n := by
    obtain ⟨k, rfl⟩ := hd
    unfold pell
    rw [pow_mul, Int.natAbs_dvd_natAbs]
    exact im_dvd_power _ k
  exact Nat.not_prime_of_dvd_of_lt hdiv
    ((show 2 ≤ pell 2 by decide).trans (pell_strictMono.monotone h₂)) (pell_strictMono hlt) hp

private def index : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * index bs + (if b then 1 else 0)

private def power : List Bool → Zsqrtd 2
  | [] => 1
  | b :: bs =>
    let x := power bs
    if b then x * x * ⟨1, 1⟩ else x * x

private theorem power_eq (bs : List Bool) :
    power bs = (⟨1, 1⟩ : Zsqrtd 2) ^ index bs := by
  induction bs with
  | nil => simp [power, index]
  | cons b bs ih =>
    cases b <;> simp [power, index, ih, two_mul, pow_add]

/-- Prime divisors at the two factor bounds for the odd-index problem R1.H2. -/
theorem pell_cutoff_divisors : 10313 ∣ pell 1289 ∧ 219377 ∣ pell 13711 := by
  have cert (n d : ℕ) (hi : index (Nat.bits n) = n)
      (hd : d ∣ (power (Nat.bits n)).im.natAbs) : d ∣ pell n := by
    rw [power_eq, hi] at hd
    exact hd
  exact ⟨cert 1289 10313 (by decide) (by decide +kernel),
    cert 13711 219377 (by decide) (by decide +kernel)⟩

private theorem factor_certificate (n d : ℕ) (bs : List Bool)
    (hi : index bs = n) (hd : (power bs).im.natAbs % d = 0)
    (hl : 2 ≤ d) (hu : d < (power bs).im.natAbs) : ¬ (pell n).Prime := by
  rw [power_eq, hi] at hd hu
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) hl hu

private def factors : List (ℕ × ℕ) :=
  [(277259, 29389453), (277427, 89331493), (277577, 5209924320637),
   (277603, 16843284421), (277637, 68298701), (277889, 6669337),
   (278147, 2225177), (278209, 1669253), (278489, 335857733),
   (278503, 6036274021), (278561, 102510449), (278611, 114230509),
   (278689, 489935261), (278741, 76831488554477), (278807, 2788069),
   (278879, 4894884209), (278909, 1673453), (279479, 532128017),
   (279707, 73842649)]

private def validFactor (r : ℕ × ℕ) : Bool :=
  let bits := Nat.bits r.1
  let m := (power bits).im.natAbs
  decide (index bits = r.1 ∧ m % r.2 = 0 ∧ 2 ≤ r.2 ∧ r.2 < m)

private theorem factor_table_checked : factors.all validFactor = true := by decide

private theorem composite_on_list {n : ℕ} (hn : n ∈ factors.map Prod.fst) :
    ¬ (pell n).Prime := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  have h := List.all_eq_true.mp factor_table_checked r hr
  simp only [validFactor, decide_eq_true_eq] at h
  exact factor_certificate _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Lower Pell indices that require a separate compositeness test in this interval. -/
def residual : List ℕ := [277097, 277547, 277787, 279119, 279551]

private def smallIndexFactor (p : ℕ) : Bool :=
  (List.range 265).any fun j =>
    let d := 2*j+3
    p % d == 0 || (p+2) % d == 0

private theorem no_small_factor {p : ℕ} (hp : 531 < p) (h₁ : p.Prime) (h₂ : (p+2).Prime) :
    smallIndexFactor p ≠ true := by
  intro h
  obtain ⟨j, hj, hd⟩ := List.any_eq_true.mp h
  have hj' := List.mem_range.mp hj
  simp only [Bool.or_eq_true, beq_iff_eq] at hd
  rcases hd with h | h
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) (by omega) (by omega) h₁
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) (by omega) (by omega) h₂

private def covered (offset : ℕ) : Bool :=
  let p := 277097 + 2 * offset
  decide (smallIndexFactor p = true ∨ p ∈ residual ∨
    p ∈ factors.map Prod.fst ∨ p + 2 ∈ factors.map Prod.fst)

private theorem interval_checked :
    (List.range 44).all (fun b => (List.range 33).all (fun i => covered (33*b+i))) = true := by
  decide +kernel

theorem interval_reduction {k : ℕ} (lo : 138549 ≤ k) (hi : k ≤ 140000)
    (h₁ : (pell (2*k-1)).Prime) (h₂ : (pell (2*k+1)).Prime) :
    2*k-1 ∈ residual := by
  let offset := k-138549
  have hb := List.all_eq_true.mp interval_checked (offset/33) (List.mem_range.mpr (by dsimp [offset]; omega))
  have h := List.all_eq_true.mp hb (offset%33) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [covered, decide_eq_true_eq] at h
  rw [show 277097 + 2*(33*(offset/33)+offset%33) = 2*k-1 by dsimp [offset]; omega,
      show 2*k-1+2 = 2*k+1 by omega] at h
  rcases h with h | h | h | h
  · apply False.elim
    apply no_small_factor (by omega : 531 < 2*k-1) (pell_prime_index (by omega) h₁) _ h
    rw [show 2*k-1+2 = 2*k+1 by omega]
    exact pell_prime_index (by omega) h₂
  · exact h
  · exact (composite_on_list h h₁).elim
  · exact (composite_on_list h h₂).elim

/-- This subinterval needs only the kernel-checked proper divisors above. -/
theorem no_prime_pair_138895_to_139559 {k : ℕ} (lo : 138895 ≤ k) (hi : k ≤ 139559) :
    ¬ ((pell (2*k-1)).Prime ∧ (pell (2*k+1)).Prime) := by
  rintro ⟨h₁, h₂⟩
  have h := interval_reduction (by omega) (by omega) h₁ h₂
  simp [residual] at h
  omega

/-- The triangular sum in the original problem, specialized to one square. -/
def tri (i : ℕ) : ℕ := i * (i + 1) / 2

/-- A triangular square and an ordered pair of positive, nonconsecutive summands. -/
def hasWitness (s : ℕ) : Prop :=
  ∃ t i j : ℕ, tri t = s^2 ∧ 1 ≤ i ∧ i+1 < j ∧ tri i + tri j = s^2

private theorem explicit_witness : hasWitness ((power (Nat.bits 277260)).im.natAbs / 2) := by
  let z := power (Nat.bits 277260)
  let s := z.im.natAbs / 2
  let x := 2*s - 1
  let y := 2*s + 1
  let q := 29389453
  refine ⟨(z.re.natAbs - 1) / 2,
    ((28233828*x - 8160325*y) / q - 1) / 2,
    ((8160325*x + 28233828*y) / q - 1) / 2, ?_⟩
  dsimp only [s, x, y, q, z]
  decide +kernel

private theorem witness_from_power {z : Zsqrtd 2} {n : ℕ} (hz : z = unit ^ n)
    (hw : hasWitness (z.im.natAbs / 2)) : hasWitness (pell n / 2) := by
  unfold pell
  rw [← hz]
  exact hw

theorem square_triangular_witness_138630 : hasWitness (pell (2 * 138630) / 2) :=
  witness_from_power (z := power (Nat.bits 277260)) (n := 2 * 138630)
    ((power_eq _).trans (congrArg (unit ^ ·) (by decide))) explicit_witness

#print axioms interval_reduction
#print axioms no_prime_pair_138895_to_139559
#print axioms square_triangular_witness_138630

end LeftToSolveLab.A267297
