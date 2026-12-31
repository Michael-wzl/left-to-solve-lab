import Mathlib.Tactic

/-! Component lemmas for ray-obstruction.md, binary-obstruction.md and joint-obstruction.md.
No use of number-field reciprocity is formalized in this file. -/
namespace LeftToSolveLab.RayObstruction

theorem rank_exclusion {k n d : ℕ} (hk : k % 6 = 3)
    (hn : n + 1 = 2*k ∨ n = 2*k+1) (hd : 12 ∣ d) :
    ¬d ∣ n-1 ∧ ¬d ∣ n+1 := by
  constructor <;> intro h <;> have := hd.trans h <;> omega

/-- Bezout supplies the same exponent at every factor. -/
theorem extract {A : Type*} [CommGroup A] {x y : A} {m n : ℕ}
    (hx : x^m = 1) (hy : y^n = 1) (a : ℕ) {u v l : ℤ}
    (hb : u*l + v*((m:ℤ)*n) = 1) :
    ∃ t : A, t^l = x*y^a := by
  let b := x*y^a
  have h : b^((m:ℤ)*n) = 1 := by
    rw [← Int.natCast_mul, zpow_natCast]
    dsimp [b]
    rw [mul_pow, pow_mul, hx, one_pow, one_mul, mul_comm m n,
      pow_mul, ← pow_mul y a n, mul_comm a n, pow_mul, hy, one_pow, one_pow]
  refine ⟨b^u, ?_⟩
  calc
    (b^u)^l = b^(u*l) := (zpow_mul _ _ _).symm
    _ = b^(u*l + v*((m:ℤ)*n)) := by
      rw [zpow_add, mul_comm v, zpow_mul b ((m:ℤ)*n), h, one_zpow, mul_one]
    _ = x*y^a := by rw [hb, zpow_one]

/-- The two digits of a(z²-1)/m meet the Lucas threshold exactly
when both a and b = az mod m are above m/2. -/
theorem two_digits {a b z m i j : ℤ} (hm : 0 < m) (hz : 1 < z)
    (ha : 0 < a ∧ a < m) (hb : 0 < b ∧ b < m)
    (ha' : 2*a ≠ m) (hb' : 2*b ≠ m)
    (hi : z*a = m*i + b) (hj : z*b = m*j + a) :
    (z-1 ≤ 2*i ∧ z-1 ≤ 2*j) ↔ (m < 2*a ∧ m < 2*b) := by
  constructor
  · rintro ⟨hi', hj'⟩
    have hl : m < a+b := by
      by_contra! h
      have hs := mul_nonneg hm.le (show 0 ≤ i+j-(z-1) by omega)
      by_cases ht : a+b = m
      · by_cases h' : m < 2*a
        · nlinarith [mul_le_mul_of_nonneg_left hj' hm.le,
            mul_pos (show 0 < z by omega) (show 0 < m-2*b by omega)]
        · nlinarith [mul_le_mul_of_nonneg_left hi' hm.le,
            mul_pos (show 0 < z by omega) (show 0 < m-2*a by omega)]
      nlinarith [mul_pos (show 0 < z-1 by omega) (show 0 < m-(a+b) by omega)]
    constructor
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left hi' hm.le, mul_pos (show 0 < z by omega) (show 0 < m-2*a by omega)]
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left hj' hm.le, mul_pos (show 0 < z by omega) (show 0 < m-2*b by omega)]
  · rintro ⟨h1,h2⟩
    constructor
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left (show 2*i ≤ z-2 by omega) hm.le, mul_pos (show 0 < z by omega) (sub_pos.mpr h1)]
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left (show 2*j ≤ z-2 by omega) hm.le, mul_pos (show 0 < z by omega) (sub_pos.mpr h2)]

/-- A nonzero weight detects an individual character value. -/
theorem detects {K : Type*} [Field K] (s x : K) (hs : s ≠ 0)
    (hz : s*x = 0) : x = 0 := (mul_eq_zero.mp hz).resolve_left hs

theorem calibration {K : Type*} [Field K] {D W s a b : K} (hs : s ≠ 0)
    (hd : D ≠ 0) (hw : (s*b)*D = (s*a)*W) : b = W/D*a := by
  have h : b*D = a*W := mul_left_cancel₀ hs (by simpa [mul_assoc] using hw)
  field_simp
  linear_combination h

theorem norm_seven_bridge (z B C : ℤ) (h : z = B^2 + 2*C^2) :
    z^2 = (B^2-2*C^2)^2 + 2*(2*B*C)^2 := by rw [h]; ring

theorem binary_examples :
    (6625109:ℕ)^2 = 49*945091^2 + 2*250416^2 ∧
    (10181446324101389:ℕ) = 99202067^2 + 49*2635690^2 := by decide


/-- The two residue-line arguments, exhaustively in F_7. -/
theorem lines : ∀ a b : ZMod 7,
    ((a^2 + b^2 = 1) → (a*b = 0 ∨ a^2 = b^2)) ∧
    (((a^2 + 2*b^2)^3 = 1 ∧ a*b ≠ 0) → a^2 - 2*b^2 = 0) := by
  decide

/-- The local sign comparison at a split factor. -/
theorem trace_identity {K : Type*} [Field K] {u t : K} (hu : u ≠ 0) (ht : t ≠ 0)
    (hs : t + t⁻¹ = 10/u) :
    (1+t)^2 / t * u^2 = 2*u*(5+u) := by
  field_simp at hs ⊢
  linear_combination hs

/-- The quartic extension and its conjugate. -/
theorem conjugate_product {K : Type*} [CommRing K] (u r : K)
    (hu : u^2 = -7) (hr : r^2 = -2) :
    (2*u*(5+u)) * (2*(-u)*(5-u)) = (8*r*u)^2 := by
  linear_combination 4 * u^2 * hu - 64 * u^2 * hr

private def residueWeight (p : ℕ) : ℕ :=
  ((List.range (4*p)).map fun a =>
    if a % 2 = 0 ∨ a % p = 0 then 0
    else ((if a % 8 = 1 ∨ a % 8 = 7 then a % p else p - a % p) ^ (p-2)) % p).sum % p

set_option maxRecDepth 4096 in
theorem weights : residueWeight 5 = 2 ∧ residueWeight 11 = 10 ∧
    residueWeight 97 = 71 ∧ residueWeight 107 = 84 := by
  decide +kernel

/-- Once the first coordinate is raised to its last nontrivial level,
the two coordinates have order dividing n. In additive coordinates a
common slope exists exactly when no pair has nonzero determinant. -/
theorem two_witnesses {I K : Type*} [Field K] (X Y : I → K)
    (hx : ∃ i, X i ≠ 0) (hy : ∃ i, Y i ≠ 0) :
    (∃ b : K, b ≠ 0 ∧ ∀ i, X i = b * Y i) ↔
      ¬∃ i j, X i * Y j ≠ X j * Y i := by
  constructor
  · rintro ⟨b, _, h⟩ ⟨i, j, hij⟩
    apply hij
    rw [h i, h j]
    ring
  · intro h
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := hx
    have heq (t : I) : X t * Y i = X i * Y t := by
      by_contra hn
      exact h ⟨t, i, hn⟩
    have hxi : X i ≠ 0 := by
      intro he
      have hh := heq j
      rw [he, zero_mul] at hh
      exact mul_ne_zero hj hi hh
    refine ⟨X i / Y i, div_ne_zero hxi hi, fun t => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    exact heq t

/-- An invertible exponent preserves the cyclic subgroup generated by
an element killed by m. This applies to the Jacobi weight and to the
number of primes above the chosen smaller field. -/
theorem same_powers {G : Type*} [Group G] {x : G} {m a : ℕ}
    (hm : x^m = 1) (ha : Nat.Coprime a m) :
    Subgroup.zpowers (x^a) = Subgroup.zpowers x := by
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
  · refine Subgroup.zpowers_le.mpr ⟨Nat.gcdA a m, ?_⟩
    calc
      (x^a) ^ (Nat.gcdA a m) = x^((a:ℤ) * Nat.gcdA a m) := by
        rw [zpow_mul, zpow_natCast]
      _ = x^((a:ℤ) * Nat.gcdA a m + (m:ℤ) * Nat.gcdB a m) := by
        rw [zpow_add, zpow_mul x (m:ℤ), zpow_natCast, hm, one_zpow, mul_one]
      _ = x := by rw [← Nat.gcd_eq_gcd_ab, ha.gcd_eq_one, Nat.cast_one, zpow_one]

#print axioms two_witnesses
#print axioms same_powers
#print axioms extract
#print axioms two_digits
#print axioms weights
#print axioms lines
#print axioms calibration

end LeftToSolveLab.RayObstruction
