/- Appended to the same pinned R1 module as StructuralResults.lean. -/
open OMA.S_oeis_a267297
open OMA.R_oeis_a267297_R1

namespace LeftToSolveLab.A267297

/-- At odd k, a root of T^3+3T-2 modulo the prime 12k-7 certifies a divisor
of the lower Pell number. The ordinary indices need not be prime. -/
theorem lower_pell_factor_of_cubic {k : ℕ} (hk : 1 ≤ k) (ho : Odd k)
    (hq : (12*k-7).Prime) (ht : ∃ t : ZMod (12*k-7), t^3+3*t-2=0) :
    12*k-7 ∣ pellAt (2*k-1) := by
  let q := 12*k-7
  let _ : Fact q.Prime := ⟨hq⟩
  have h5 : q % 8 = 5 := by obtain ⟨m, hm⟩ := ho; dsimp [q]; omega
  obtain ⟨t,ht⟩ := ht
  apply pell_dvd_of_unit_power hq h5 ⟨k-1,by omega⟩
  exact PellMod.cubic_power (q:=q) h5 (by dsimp [q]; omega) ht

private theorem triple_trace {m : ℕ} (hm : Odd m) :
    (2*A m)^3 + 3*(2*A m) = 2*A (3*m) := by
  have hgap := AB_gap m
  rw [hm.neg_one_pow] at hgap
  have hcube : A (3*m) = (A m)^3 + 6*(A m)*(B m)^2 := by
    unfold A B
    rw [Nat.mul_comm 3 m, pow_mul, pow_succ, pow_two]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [hcube]
  linear_combination 6*A m*hgap

private theorem root_of_lower_factor {p q : ℕ} (hp : Odd p) (h3 : p % 3 = 2)
    (hd : q ∣ pellAt p) : ∃ t : ZMod q, t^3+3*t-2=0 := by
  have hb : (B p : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  have hg := AB_gap p
  rw [hp.neg_one_pow] at hg
  have hz := congrArg (fun z : ℤ => (z : ZMod q)) hg
  push_cast at hz
  have ha : (A p : ZMod q)^2 = -1 := by simpa [hb] using hz
  have hfour : (1+PellMod.sqrtTwo q)^(4*p) = 1 := by
    rw [Nat.mul_comm 4 p, pow_mul, pell_mod_coords, hb]
    change (algebraMap (ZMod q) (PellMod.Extension q) (A p : ZMod q))^4 = 1
    rw [← map_pow, show (A p : ZMod q)^4=1 by rw [show 4=2*2 by decide, pow_mul, ha]; norm_num, map_one]
  let m := (4*p+1)/3
  have hm : 3*m=4*p+1 := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨(m-1)/2, by omega⟩
  have hA : (A (3*m) : ZMod q) = 1 := by
    have he : (1+PellMod.sqrtTwo q)^(3*m) = 1+PellMod.sqrtTwo q := by rw [hm,pow_succ,hfour,one_mul]
    rw [pell_mod_coords] at he
    simpa [PellMod.sqrtTwo, QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re he
  have ht := congrArg (fun z : ℤ => (z : ZMod q)) (triple_trace hmOdd)
  push_cast at ht
  rw [hA] at ht
  exact ⟨2*(A m : ZMod q), by linear_combination ht⟩

/-- Every unresolved twin-index candidate has k ≡ 3 (mod 6). On this class
the fixed cubic has a root exactly when this particular q divides the lower Pell term. -/
theorem cubic_root_iff_lower_factor {k : ℕ} (hk : k % 6 = 3) (hq : (12*k-7).Prime) :
    (∃ t : ZMod (12*k-7), t^3+3*t-2=0) ↔ 12*k-7 ∣ pellAt (2*k-1) := by
  constructor
  · exact lower_pell_factor_of_cubic (by omega) ⟨(k-1)/2, by omega⟩ hq
  · exact root_of_lower_factor ⟨k-1,by omega⟩ (by omega)

private theorem pell_large_six (n : ℕ) :
    7 ≤ A (n+6) ∧ 6*((n:ℤ)+6)-1 < B (n+6) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := AB_next (n+6)
    change 7 ≤ A (n+6+1) ∧ 6*((n:ℤ)+1+6)-1 < B (n+6+1)
    omega

theorem lower_pell_composite_of_cubic {k : ℕ} (hk : 7 ≤ k) (ho : Odd k)
    (hq : (12*k-7).Prime) (ht : ∃ t : ZMod (12*k-7), t^3+3*t-2=0) :
    ¬ (pellAt (2*k-1)).Prime := by
  have hd := lower_pell_factor_of_cubic (by omega : 1≤k) ho hq ht
  have hl := (pell_large_six (2*k-1-6)).2
  rw [show 2*k-1-6+6 = 2*k-1 by omega] at hl
  have hb : (pellAt (2*k-1) : ℤ) = B (2*k-1) :=
    Int.natAbs_of_nonneg (AB_pos _).2
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega)

theorem membership_of_cubic_root {k : ℕ} (hk : 7 ≤ k) (ho : Odd k)
    (hq : (12*k-7).Prime) (ht : ∃ t : ZMod (12*k-7), t^3+3*t-2=0) :
    P (squareTriAt k) := by
  apply (classified (by omega : 2 ≤ k)).mpr
  rw [left_pell (by omega), right_pell]
  exact fun pair => lower_pell_composite_of_cubic hk ho hq ht pair.1

/-- An equivalent remaining target with both ordinary prime-index conditions
and the two unbounded Pell divisibility tests enforced. -/
theorem H2_iff_remaining_indices :
    OMA.R_oeis_a267297_R1.H2 ↔
      ∀ k : ℕ, 7 ≤ k → k % 6 = 3 → (2*k-1).Prime → (2*k+1).Prime →
        ¬ (4*k+1).Prime →
        ((12*k-7).Prime → ¬ ∃ t : ZMod (12*k-7), t^3+3*t-2=0) →
        ¬ ((pellAt (2*k-1)).Prime ∧ (pellAt (2*k+1)).Prime) := by
  constructor
  · intro h k hk h6 _ _ _ _
    exact h k hk ⟨(k-1)/2,by omega⟩
  · intro h k hk ho pair
    have h₁ := pell_prime_index (by omega : 2 ≤ 2*k-1) pair.1
    have h₂ := pell_prime_index (by omega : 2 ≤ 2*k+1) pair.2
    have nd₁ : ¬ 3 ∣ 2*k-1 := by intro hd; have := (Nat.dvd_prime h₁).mp hd; omega
    have nd₂ : ¬ 3 ∣ 2*k+1 := by intro hd; have := (Nat.dvd_prime h₂).mp hd; omega
    have h6 : k % 6 = 3 := by obtain ⟨m,hm⟩ := ho; omega
    apply h k hk h6 h₁ h₂ ?_ ?_ pair
    · intro hq
      have hm := membership_of_prime_four_mul_add_one (by omega : 3 ≤ k) ho hq
      have hc := (classified (by omega : 2 ≤ k)).mp hm
      rw [left_pell (by omega), right_pell] at hc
      exact hc pair
    · exact fun hq ht => lower_pell_composite_of_cubic hk ho hq ht pair.1

private theorem coefficient_parity (n : ℕ) :
    A n % 2 = 1 ∧ B n % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := AB_next n
    rw [h.1,h.2]
    push_cast
    omega

/-- The rank of apparition of a prime divisor at an odd prime Pell index is exactly
that index. Its two possible congruences depend on whether 2 splits modulo r. -/
theorem prime_pell_factor_congruences {p r : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : r.Prime) (hd : r ∣ pellAt p) :
    (r % 8 = 1 ∧ p ∣ r-1) ∨ (r % 8 = 5 ∧ p ∣ r+1) := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hdz : (r : ℤ) ∣ B p := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  have hb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdz
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h := (coefficient_parity p).2
    obtain ⟨m,hm⟩ := ho
    omega
  have hro := hr.eq_two_or_odd.resolve_left hr2
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro he
    have h := (ZMod.natCast_eq_zero_iff 2 r).mp he
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := hr.two_le
    omega
  have hg := AB_gap p
  rw [ho.neg_one_pow] at hg
  have hz := congrArg (fun z : ℤ => (z : ZMod r)) hg
  push_cast at hz
  have ha : (A p : ZMod r)^2 = -1 := by simpa [hb] using hz
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one ha
  let u := 1 + PellMod.sqrtTwo r
  let delta := -u^2
  let C := algebraMap (ZMod r) (PellMod.Extension r)
  have hup : u^p = C (A p : ZMod r) := by
    change (1+PellMod.sqrtTwo r)^p = _
    rw [pell_mod_coords, hb]
    rfl
  have hdp : delta^p = 1 := by
    change (-u^2)^p = 1
    rw [ho.neg_pow, ← pow_mul, Nat.mul_comm 2 p, pow_mul, hup, ← map_pow, ha, map_neg, map_one, neg_neg]
  have hne : delta ≠ 1 := by
    intro he
    have he' := congrArg QuadraticAlgebra.im he
    simp [delta,u,PellMod.Extension,PellMod.sqrtTwo,pow_two,QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_one] at he'
    apply h2
    linear_combination -he'
  have hord : orderOf delta = p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hdp)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hodd : Odd r := Nat.odd_iff.mpr hro
  obtain hs | hi : r%8=1 ∨ r%8=5 := by omega
  · left
    refine ⟨hs, ?_⟩
    have hur : u^r = u := by dsimp [u]; rw [add_pow_char, one_pow, PellMod.sqrtTwo_frobenius_split hs]
    have hdr : delta^r = delta := by
      dsimp only [delta]
      rw [hodd.neg_pow, ← pow_mul, Nat.mul_comm 2 r, pow_mul, hur]
    have hunit : IsUnit delta := IsUnit.of_mul_eq_one (delta^(p-1)) (by
      rw [←pow_succ',Nat.sub_add_cancel hp.pos,hdp])
    rw [←hord]
    apply orderOf_dvd_of_pow_eq_one
    apply hunit.mul_left_inj.mp
    rw [←pow_succ,Nat.sub_add_cancel hr.pos,one_mul,hdr]
  · right
    refine ⟨hi, ?_⟩
    have hur : u^r = 1-PellMod.sqrtTwo r := by
      dsimp [u]; rw [add_pow_char,one_pow,PellMod.sqrtTwo_frobenius hi,sub_eq_add_neg]
    rw [←hord]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ]
    dsimp only [delta]
    rw [hodd.neg_pow, ← pow_mul, Nat.mul_comm 2 r, pow_mul, hur]
    dsimp only [u]
    linear_combination (PellMod.sqrtTwo r)^2 * PellMod.sqrtTwo_sq r

private theorem only_small_lower {p r : ℕ} (hp : p % 12 = 5) (hr : r.Prime)
    (h : (r % 8 = 1 ∧ p ∣ r-1) ∨ (r % 8 = 5 ∧ p ∣ r+1)) (lt : r < 8*p+1) :
    r = 6*p-1 := by
  have := hr.two_le
  rcases h with ⟨hm,j,hj⟩ | ⟨hm,j,hj⟩
  all_goals
    have hj8 : j ≤ 8 := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left p (by omega : 9 ≤ j)
      omega
    interval_cases j <;> omega

private theorem only_small_upper {p r : ℕ} (hp : p % 12 = 7) (hr : r.Prime)
    (h : (r % 8 = 1 ∧ p ∣ r-1) ∨ (r % 8 = 5 ∧ p ∣ r+1)) (lt : r < 16*p+1) :
    r = 2*p-1 := by
  have := hr.two_le
  have h3 : ¬ 3 ∣ r := by
    intro he
    have hh := (Nat.dvd_prime hr).mp he
    rcases h with h|h <;> omega
  rcases h with ⟨hm,j,hj⟩ | ⟨hm,j,hj⟩
  all_goals
    have hj16 : j ≤ 16 := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left p (by omega : 17 ≤ j)
      omega
    interval_cases j <;> omega

/-- Among surviving lower ordinary prime indices, this cubic test exhausts all
possible Pell prime divisors strictly below 8p+1. -/
theorem short_lower_factor_iff {k : ℕ} (hk : k%6=3) (hp : (2*k-1).Prime) :
    (∃ r : ℕ, r.Prime ∧ r ∣ pellAt (2*k-1) ∧ r < 8*(2*k-1)+1) ↔
      (12*k-7).Prime ∧ ∃ t : ZMod (12*k-7), t^3+3*t-2=0 := by
  constructor
  · rintro ⟨r,hr,hd,lt⟩
    have h := prime_pell_factor_congruences hp ⟨k-1,by omega⟩ hr hd
    have eq := only_small_lower (by omega : (2*k-1)%12=5) hr h lt
    obtain rfl : r = 12*k-7 := by omega
    exact ⟨hr,(cubic_root_iff_lower_factor hk hr).mpr hd⟩
  · rintro ⟨hr,ht⟩
    exact ⟨12*k-7,hr,(cubic_root_iff_lower_factor hk hr).mp ht,by omega⟩

/-- On the upper side the next possible factor after Robbins' divisor is at
least 16p+1, since the intervening candidates are multiples of 3. -/
theorem short_upper_factor_iff {k : ℕ} (hk : k%6=3) (hp : (2*k+1).Prime) :
    (∃ r : ℕ, r.Prime ∧ r ∣ pellAt (2*k+1) ∧ r < 16*(2*k+1)+1) ↔
      (4*k+1).Prime := by
  constructor
  · rintro ⟨r,hr,hd,lt⟩
    have h := prime_pell_factor_congruences hp ⟨k,rfl⟩ hr hd
    have eq := only_small_upper (by omega : (2*k+1)%12=7) hr h lt
    simpa [show r=4*k+1 by omega] using hr
  · intro hq
    have ho : Odd k := ⟨(k-1)/2, by omega⟩
    exact ⟨4*k+1,hq,robbins_factor ho hq,by omega⟩

/-- A new divisibility certificate beyond k=140000, with both ordinary indices
prime and the Robbins candidate composite. -/
theorem lower_factor_145329 :
    (290657 : ℕ).Prime ∧ (290659 : ℕ).Prime ∧ ¬ (581317 : ℕ).Prime ∧
      1743941 ∣ pellAt 290657 ∧ P (squareTriAt 145329) := by
  have hq : (12*145329-7 : ℕ).Prime := by norm_num
  have hr : ∃ t : ZMod (12*145329-7), t^3+3*t-2=0 := ⟨710159, by decide +kernel⟩
  have ho : Odd 145329 := ⟨72664, rfl⟩
  have hc : ¬ (581317 : ℕ).Prime :=
    Nat.not_prime_of_dvd_of_lt (show 11 ∣ 581317 by decide) (by decide) (by decide)
  exact ⟨by norm_num, by norm_num, hc, lower_pell_factor_of_cubic (k:=145329) (by decide) ho hq hr,
    membership_of_cubic_root (k:=145329) (by decide) ho hq hr⟩

private theorem pellAt_dvd_of_pell_dvd {r n : ℕ} (h : r ∣ pell n) : r ∣ pellAt n := h

/-- At k=645 the lower factor is exactly 8p+1. Both shorter candidates are composite. -/
theorem lower_bound_attained :
    (1289 : ℕ).Prime ∧ (1291 : ℕ).Prime ∧ ¬ (2581 : ℕ).Prime ∧ ¬ (7733 : ℕ).Prime ∧
      (10313 : ℕ).Prime ∧ 10313 ∣ pellAt 1289 := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    pellAt_dvd_of_pell_dvd pell_cutoff_divisors.1⟩

/-- At k=6855 the upper factor is exactly 16s+1. Both shorter candidates are composite. -/
theorem upper_bound_attained :
    (13709 : ℕ).Prime ∧ (13711 : ℕ).Prime ∧ ¬ (27421 : ℕ).Prime ∧ ¬ (82253 : ℕ).Prime ∧
      (219377 : ℕ).Prime ∧ 219377 ∣ pellAt 13711 := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    pellAt_dvd_of_pell_dvd pell_cutoff_divisors.2⟩

#print axioms lower_bound_attained
#print axioms upper_bound_attained
#print axioms lower_factor_145329
#print axioms prime_pell_factor_congruences
#print axioms short_lower_factor_iff
#print axioms short_upper_factor_iff
#print axioms lower_pell_factor_of_cubic
#print axioms cubic_root_iff_lower_factor
#print axioms lower_pell_composite_of_cubic
#print axioms membership_of_cubic_root
#print axioms H2_iff_remaining_indices

end LeftToSolveLab.A267297
