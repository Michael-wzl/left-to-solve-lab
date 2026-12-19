import Mathlib

/- An elementary lower bound on the exponents at which w = (3+s)/(3-s)
   can return to the Pell subgroup. Here s² = 2. -/
namespace LeftToSolveLab.LiftReturns

def coeff : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => ((coeff n).1 + 2*(coeff n).2, (coeff n).1 + (coeff n).2)

abbrev A (n : ℕ) := (coeff n).1
abbrev P (n : ℕ) := (coeff n).2

/-- Coefficients of (3+s)^a (1+u*s)^b for u = ±1. -/
def twist (u : ℤ) (b : ℕ) : ℕ → ℤ × ℤ
  | 0 => (A b, u * P b)
  | a+1 => (3*(twist u b a).1 + 2*(twist u b a).2,
            (twist u b a).1 + 3*(twist u b a).2)

/-- The centered divisibility criterion for return to the Pell subgroup. -/
def Returns (n a : ℕ) : Prop :=
  ∃ (b : ℕ) (u : ℤ), 2*b < n ∧ (u = 1 ∨ u = -1) ∧
    (P n ∣ (twist u b a).1 ∨ P n ∣ (twist u b a).2)

private theorem positive (n : ℕ) : 0 < A n ∧ 0 ≤ P n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < A n + 2*P n ∧ 0 ≤ A n + P n
    omega

private theorem mono : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro n
  change P n < A n + P n
  have := positive n
  omega

private theorem unit_mod_seven (b : ℕ) :
    ¬ (7:ℤ) ∣ A b + 3*P b ∧ ¬ (7:ℤ) ∣ A b - 3*P b := by
  induction b with
  | zero => decide
  | succ b ih =>
    change ¬ (7:ℤ) ∣ A b + 2*P b + 3*(A b + P b) ∧
           ¬ (7:ℤ) ∣ A b + 2*P b - 3*(A b + P b)
    omega

private theorem abs_dvd {x y : ℤ} (h : x ∣ y) : x ∣ |y| := by
  rcases le_total 0 y with hp|hn
  · rwa [abs_of_nonneg hp]
  · rwa [abs_of_nonpos hn, dvd_neg]

private theorem nonzero {u : ℤ} (hu : u = 1 ∨ u = -1) (b a : ℕ) (ha : 0 < a) :
    (twist u b a).1 ≠ 0 ∧ (twist u b a).2 ≠ 0 := by
  have aux (i : ℕ) : ¬ (7:ℤ) ∣ (twist u b i).1 + 3*(twist u b i).2 := by
    induction i with
    | zero =>
      have h := unit_mod_seven b
      change ¬ (7:ℤ) ∣ A b + 3*(u*P b)
      rcases hu with rfl|rfl <;> omega
    | succ i ih => rw [twist]; dsimp only; omega
  cases a with
  | zero => omega
  | succ i =>
    have := aux i
    rw [twist]
    dsimp only
    omega

private theorem size {u : ℤ} (hu : u = 1 ∨ u = -1) (b a : ℕ) :
    |(twist u b a).1| ≤ A (b+2*a) ∧ |(twist u b a).2| ≤ P (b+2*a) := by
  induction a with
  | zero =>
    simp only [twist, Nat.mul_zero, Nat.add_zero, abs_le]
    have := positive b
    rcases hu with rfl|rfl <;> omega
  | succ a ih =>
    rw [show b+2*(a+1) = b+2*a+1+1 by omega]
    let i := b+2*a
    change |3*(twist u b a).1 + 2*(twist u b a).2| ≤
      A i + 2*P i + 2*(A i + P i) ∧
      |(twist u b a).1 + 3*(twist u b a).2| ≤ A i + 2*P i + (A i + P i)
    have := positive i
    simp only [abs_le] at ih ⊢
    dsimp [i] at *
    omega

/-- For odd indices the centered representative has 2*b < n. Primality is unnecessary. -/
theorem long_return {n a : ℕ} (ha : 0 < a) (h : Returns n a) : n < 4*a := by
  obtain ⟨b,u,hb,hu,hd⟩ := h
  by_contra! hsmall
  have h₀ := nonzero hu b a ha
  have h₁ := size hu b a
  have h₂ := mono.monotone (show b+2*a+1 ≤ n by omega)
  change A (b+2*a) + P (b+2*a) ≤ P n at h₂
  have h₃ := positive (b+2*a)
  have h₄ := mono (show 0 < b+2*a by omega)
  have : P 0 = 0 := by decide
  rcases hd with hd|hd
  · have := Int.le_of_dvd (abs_pos.mpr h₀.1) (abs_dvd hd)
    omega
  · have := Int.le_of_dvd (abs_pos.mpr h₀.2) (abs_dvd hd)
    omega

section Modular
variable {R : Type*} [CommRing R]

private theorem expand {s : R} (hs : s^2 = 2) (b : ℕ) :
    (1+s)^b = (A b : R) + (P b : R)*s := by
  induction b with
  | zero => simp [A, P, coeff]
  | succ b ih =>
    rw [pow_succ, ih]
    change _ = ((A b + 2*P b : ℤ) : R) + ((A b + P b : ℤ) : R)*s
    push_cast
    linear_combination (P b : R)*hs

private theorem expand_twist {s : R} (hs : s^2 = 2) {u : ℤ} (hu : u = 1 ∨ u = -1)
    (b a : ℕ) :
    (3+s)^a * (1+(u:R)*s)^b =
      ((twist u b a).1:R) + ((twist u b a).2:R)*s := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul, twist]
    dsimp only
    have he : ((u:R)*s)^2 = 2 := by
      rcases hu with rfl|rfl <;> simp [hs]
    rw [expand he]
    push_cast
    ring
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, twist]
    dsimp only
    push_cast
    linear_combination ((twist u b a).2:R)*hs

variable {q n : ℕ} [CharP R q]

private theorem from_center {s w : R} (hs : s^2 = 2) (h2 : IsUnit (2:R))
    (hP : P n = q) (hw : w*(3-s) = 3+s) {a b : ℕ}
    (hb : 2*b < n) {u : ℤ} (hu : u = 1 ∨ u = -1)
    (he : w^a*(1+(u:R)*s)^b = (1-(u:R)*s)^b ∨
          w^a*(1+(u:R)*s)^b = -((1-(u:R)*s)^b)) : Returns n a := by
  refine ⟨b,u,hb,hu,?_⟩
  have hp := expand_twist hs hu b a
  have hm := expand_twist (show (-s)^2 = 2 by rw [neg_sq,hs]) hu b a
  rw [mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hm
  rw [← hw, mul_pow, mul_comm (w^a), mul_assoc] at hp
  rw [hP, ← CharP.intCast_eq_zero_iff R q, ← CharP.intCast_eq_zero_iff R q]
  rcases he with he|he
  · rw [he] at hp
    have hsu : IsUnit s := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (hs.symm ▸ h2)
    right
    apply hsu.mul_left_injective
    apply h2.mul_right_injective
    linear_combination hm - hp
  · rw [he, mul_neg] at hp
    left
    apply h2.mul_right_injective
    linear_combination -hp - hm

/-- Work in any quadratic algebra of characteristic P n, including the composite case.
    d = (1+s)/(1-s) = -beta. Quotienting by -d identifies exactly the Pell powers. -/
theorem quotient_return {s : R} (hs : s^2 = 2) (h2 : IsUnit (2:R)) (hP : P n = q)
    (ho : Odd n) {w d : Rˣ} (hw : (w:R)*(3-s) = 3+s) (hd : (d:R)*(1-s) = 1+s)
    (a : ℕ) (ha : (QuotientGroup.mk' (Subgroup.zpowers (-d)) w)^a = 1) :
    Returns n a := by
  have hn : 0 < n := ho.pos
  have hd₀ : d^n = 1 := by
    have hunit : IsUnit (1-s) := IsUnit.of_mul_eq_one (-1-s) (by linear_combination hs)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply (hunit.pow n).mul_left_injective
    dsimp only
    rw [← mul_pow, hd, one_mul, expand hs, sub_eq_add_neg, expand (show (-s)^2 = 2 by rw [neg_sq,hs])]
    have hz : (P n:R) = 0 := (CharP.intCast_eq_zero_iff R q _).mpr (hP ▸ dvd_refl _)
    simp [hz]
  have hfin : IsOfFinOrder (-d) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n*2, by omega, ?_⟩
    rw [pow_mul, ho.neg_pow, hd₀, neg_sq, one_pow]
  rw [← map_pow] at ha
  obtain ⟨j,hj⟩ := hfin.mem_powers_iff_mem_zpowers.mpr ((QuotientGroup.eq_one_iff _).mp ha)
  change (-d)^j = w^a at hj
  let i := j % n
  have hi : i < n := Nat.mod_lt j hn
  have hred : d^j = d^i := by
    conv_lhs => rw [← Nat.mod_add_div j n, pow_add, pow_mul, hd₀, one_pow, mul_one]
  have he : (w:R)^a = (d:R)^i ∨ (w:R)^a = -((d:R)^i) := by
    have hcast := congrArg Units.val hj
    simp only [Units.val_pow_eq_pow_val, Units.val_neg] at hcast
    have hred' : (d:R)^j = (d:R)^i := by
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hred
    rcases Nat.even_or_odd j with h|h
    · rw [h.neg_pow, hred'] at hcast
      exact Or.inl hcast.symm
    · rw [h.neg_pow, hred'] at hcast
      exact Or.inr hcast.symm
  by_cases hsmall : 2*i < n
  · apply from_center hs h2 hP hw hsmall (Or.inr rfl)
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,sub_neg_eq_add]
    rcases he with he|he
    · left
      rw [he, ← mul_pow, hd]
    · right
      rw [he,neg_mul, ← mul_pow, hd]
  have hsmall' : 2*(n-i) < n := by obtain ⟨k,hk⟩ := ho; omega
  apply from_center hs h2 hP hw hsmall' (Or.inl rfl)
  simp only [Int.cast_one,one_mul]
  have hh : (d:R)^i*(1+s)^(n-i) = (1-s)^(n-i) := by
    have heq : (d:R)^n = 1 := by simpa using congrArg Units.val hd₀
    rw [← hd, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le, heq, one_mul]
  rcases he with he|he
  · exact Or.inl (by rw [he, hh])
  · exact Or.inr (by rw [he, neg_mul, hh])

end Modular
#print axioms quotient_return

private theorem conic (p : ℕ) (ho : Odd p) :
    P p ^ 2 + P (p+2) ^ 2 - 6 * P p * P (p+2) = -4 := by
  have norm (n : ℕ) : A n ^ 2 - 2 * P n ^ 2 = (-1:ℤ)^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      change (A n + 2*P n)^2 - 2*(A n + P n)^2 = _
      rw [pow_succ]
      linear_combination -ih
  have h := norm p
  rw [ho.neg_one_pow] at h
  have ht : P (p+2) = 2*A p + 3*P p := by
    change A p + 2*P p + (A p + P p) = _
    ring
  rw [ht]
  linear_combination 4*h

/-- The two short exponents can have no common divisor beyond 3. -/
theorem exponent_gcd {p t e f : ℕ} {c : ℤ} (ho : Odd p) (ht : t = p+2)
    (hc : c^2 = 1) (he : P p = c + 2*(p:ℤ)*e) (hf : P t = -c + 2*(t:ℤ)*f) :
    Nat.gcd e f ∣ 3 := by
  have h := conic p ho
  rw [← ht, he, hf] at h
  let d := Nat.gcd e f
  obtain ⟨i,hi⟩ := (Nat.gcd_dvd_left e f : d ∣ e)
  obtain ⟨j,hj⟩ := (Nat.gcd_dvd_right e f : d ∣ f)
  change e = d*i at hi
  change f = d*j at hj
  rw [hi,hj] at h
  push_cast at h
  apply Int.natCast_dvd_natCast.mp
  change (d:ℤ) ∣ (3:ℤ)
  refine ⟨4*c*(t*j-p*i) - d*((p*i:ℤ)^2 + (t*j:ℤ)^2 - 6*p*i*t*j), ?_⟩
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination h - 8*hc

/-- x and y stand for the images of w in the respective quotient groups
    by the Pell subgroups. Only the indicated implication for their powers is used. -/
theorem simultaneous {G H : Type*} [Monoid G] [Monoid H] {x : G} {y : H}
    {p t e f a : ℕ} (hg : Nat.gcd e f ∣ 3)
    (hx : ∀ i : ℕ, x^i = 1 → Returns p i) (hy : ∀ i : ℕ, y^i = 1 → Returns t i)
    (he : x^e = 1) (hf : y^f = 1)
    (ha : 0 < a) (hp : x^a = 1) (ht : y^a = 1) : p*t < 48*a := by
  let r := Nat.gcd e a
  let s := Nat.gcd f a
  have hr : 0 < r := Nat.gcd_pos_of_pos_right e ha
  have hs : 0 < s := Nat.gcd_pos_of_pos_right f ha
  have hu := long_return hr (hx r (pow_gcd_eq_one.mpr ⟨he,hp⟩))
  have hv := long_return hs (hy s (pow_gcd_eq_one.mpr ⟨hf,ht⟩))
  have hd : Nat.gcd r s ∣ 3 :=
    (Nat.dvd_gcd ((Nat.gcd_dvd_left r s).trans (Nat.gcd_dvd_left e a))
      ((Nat.gcd_dvd_right r s).trans (Nat.gcd_dvd_left f a))).trans hg
  have hl : Nat.lcm r s ∣ a := Nat.lcm_dvd (Nat.gcd_dvd_right e a) (Nat.gcd_dvd_right f a)
  calc
    p*t < (4*r)*(4*s) := Nat.mul_lt_mul_of_lt_of_lt hu hv
    _ = 16*(Nat.gcd r s * Nat.lcm r s) := by rw [Nat.gcd_mul_lcm]; ring
    _ ≤ 16*(3*a) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul
      (Nat.le_of_dvd (by decide : 0 < 3) hd) (Nat.le_of_dvd ha hl))
    _ = 48*a := by ring

/-- A mixed exponent cannot return on the first side if the coefficient
    of the other side is positive and small. Swap the sides for the converse. -/
theorem mixed {G : Type*} [Monoid G] {x : G}
    {p e f a b : ℕ} (hg : Nat.gcd e f ∣ 3)
    (hx : ∀ i : ℕ, x^i = 1 → Returns p i)
    (he : x^e = 1) (hb : 0 < b) (hs : 12*b ≤ p) :
    x^(a*e+b*f) ≠ 1 := by
  intro h
  rw [pow_add, Nat.mul_comm a, pow_mul, he, one_pow, one_mul, pow_mul] at h
  have hd : (x^b)^(Nat.gcd e f) = 1 := by
    apply pow_gcd_eq_one.mpr
    exact ⟨by rw [← pow_mul, Nat.mul_comm, pow_mul, he, one_pow], h⟩
  have h3 : x^(b*3) = 1 := by
    rw [pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hd).trans hg)
  have := long_return (by omega : 0 < b*3) (hx _ h3)
  omega

/-- Direct pair obstruction. A positive exponent common to both Pell subgroups
    is long if the two prescribed short powers belong to their respective subgroups.
    No primality assumption on either modulus occurs here. -/
theorem fixed_pair {R S : Type*} [CommRing R] [CommRing S]
    {U V p t e f a : ℕ} [CharP R U] [CharP S V] {c : ℤ}
    (ho : Odd p) (ht : t = p+2) (hc : c^2 = 1)
    (hu : P p = U) (hv : P t = V)
    (he : P p = c + 2*(p:ℤ)*e) (hf : P t = -c + 2*(t:ℤ)*f)
    {s : R} {s' : S} (hs : s^2 = 2) (hs' : s'^2 = 2)
    (h2 : IsUnit (2:R)) (h2' : IsUnit (2:S))
    {w d : Rˣ} {w' d' : Sˣ}
    (hw : (w:R)*(3-s) = 3+s) (hd : (d:R)*(1-s) = 1+s)
    (hw' : (w':S)*(3-s') = 3+s') (hd' : (d':S)*(1-s') = 1+s')
    (hp : w^e ∈ Subgroup.zpowers (-d)) (hq : w'^f ∈ Subgroup.zpowers (-d'))
    (ha : 0 < a) (hu' : w^a ∈ Subgroup.zpowers (-d))
    (hv' : w'^a ∈ Subgroup.zpowers (-d')) : p*t < 48*a := by
  have hot : Odd t := by
    obtain ⟨i,hi⟩ := ho
    exact ⟨i+1,by omega⟩
  refine simultaneous (exponent_gcd ho ht hc he hf)
    (quotient_return hs h2 hu ho hw hd) (quotient_return hs' h2' hv hot hw' hd')
    ?_ ?_ ha ?_ ?_
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hp
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hq
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hu'
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hv'

#print axioms fixed_pair
#print axioms mixed
#print axioms long_return
#print axioms exponent_gcd
#print axioms simultaneous
end LeftToSolveLab.LiftReturns
