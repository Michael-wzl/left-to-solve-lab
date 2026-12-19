import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/- Restrictions on prime divisors of the two return times.
   All Pell coefficients in this file are computed in the residue field. -/
namespace LeftToSolveLab.RankObstruction

def coeff (q : ℕ) : ℕ → ZMod q × ZMod q
  | 0 => (1, 0)
  | n+1 => ((coeff q n).1 + 2*(coeff q n).2, (coeff q n).1 + (coeff q n).2)

abbrev A (q n : ℕ) := (coeff q n).1
abbrev P (q n : ℕ) := (coeff q n).2

variable {q : ℕ}

private theorem norm (q n : ℕ) : (A q n)^2 - 2*(P q n)^2 = (-1:ZMod q)^n := by
  induction n with
  | zero => simp [A,P,coeff]
  | succ n ih =>
    change (A q n + 2*P q n)^2 - 2*(A q n+P q n)^2 = _
    rw [pow_succ]
    linear_combination -ih

private theorem add (q i j : ℕ) :
    A q (i+j) = A q i * A q j + 2*P q i*P q j ∧
    P q (i+j) = A q i * P q j + P q i * A q j := by
  induction j with
  | zero => simp [A,P,coeff]
  | succ j ih =>
    change A q (i+j)+2*P q (i+j) =
        A q i*(A q j+2*P q j) + 2*P q i*(A q j+P q j) ∧
      A q (i+j)+P q (i+j) =
        A q i*(A q j+P q j) + P q i*(A q j+2*P q j)
    rw [ih.1, ih.2]
    constructor <;> ring

private theorem adjacent {k j : ℕ} (ho : Odd k) (hj : j = k+1 ∨ j+1 = k) (q : ℕ) :
    P q (k+j)-1 = 2*A q k*P q j ∧ P q (k+j)+1 = 2*P q k*A q j := by
  have h : A q k * P q j - P q k * A q j = -1 := by
    rcases hj with hj|hj
    · subst j
      change A q k * (A q k + P q k) - P q k * (A q k + 2*P q k) = -1
      rw [← ho.neg_one_pow (α := ZMod q)]
      linear_combination norm q k
    · have he : Even j := by obtain ⟨a,ha⟩ := ho; exact ⟨a,by omega⟩
      subst k
      have hb := norm q j
      rw [he.neg_one_pow] at hb
      change (A q j + 2*P q j)*P q j - (A q j + P q j)*A q j = -1
      linear_combination -hb
  rw [(add q k j).2]
  constructor
  · linear_combination -h
  · linear_combination h

def IsRank (q d : ℕ) : Prop := ∀ j : ℕ, P q j = 0 ↔ d ∣ j

variable [Fact q.Prime]

private theorem nonvanish {i : ℕ} (h : P q i = 0) : A q i ≠ 0 := by
  intro ha
  have hn := norm q i
  rw [ha,h] at hn
  have hne : (-1:ZMod q)^i ≠ 0 := pow_ne_zero i (neg_ne_zero.mpr one_ne_zero)
  apply hne
  simpa using hn.symm

private theorem shift {d : ℕ} (hd : P q d = 0) (b r : ℕ) :
    P q (r+d*b) = 0 ↔ P q r = 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ d, (add q d _).2,
        hd, zero_mul, add_zero, mul_eq_zero, or_iff_right (nonvanish hd)]
    exact ih

theorem rank_of_first {d : ℕ} (hd : 0 < d) (hz : P q d = 0)
    (he : ∀ j : ℕ, 0 < j → j < d → P q j ≠ 0) : IsRank q d := by
  intro j
  have h := shift hz (j/d) (j%d)
  rw [Nat.mod_add_div] at h
  rw [h, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hv
    by_contra h'
    exact he _ (Nat.pos_of_ne_zero h') (Nat.mod_lt j hd) hv
  · intro hv
    rw [hv]
    rfl

private theorem companion {d j : ℕ} (hr : IsRank q d)
    (ha : A q j = 0) : d ∣ 2*j ∧ ¬ d ∣ j := by
  refine ⟨(hr _).mp ?_, fun h => nonvanish ((hr j).mpr h) ha⟩
  rw [two_mul, (add q j j).2, ha]
  ring

/-- The split side can only put a rank on its own even neighbour, or
    put a rank with exactly one factor 2 on k. -/
theorem split_side {k j d : ℕ} (ho : Odd k) (hj : j = k+1 ∨ j+1 = k)
    (h2 : (2:ZMod q) ≠ 0) (hr : IsRank q d)
    (hp : P q (k+j) = 1) :
    d ∣ j ∨ ∃ m : ℕ, d = 2*m ∧ Odd m ∧ m ∣ k := by
  have h := (adjacent ho hj q).1
  rw [hp,sub_self,eq_comm,mul_assoc,mul_eq_zero,or_iff_right h2,mul_eq_zero] at h
  rcases h with h|h
  · right
    obtain ⟨h₁,h₂⟩ := companion hr h
    have hev : Even d := by
      rcases Nat.even_or_odd d with h|h
      · exact h
      · exact (h₂ ((Nat.coprime_two_right.mpr h).dvd_of_dvd_mul_left h₁)).elim
    obtain ⟨m,hm⟩ := hev
    have he : d = 2*m := by omega
    rw [he] at h₁
    have hm' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h₁
    exact ⟨m,he,ho.of_dvd_nat hm',hm'⟩
  · exact Or.inl ((hr _).mp h)

/-- On the inert side the outer even neighbour is twice an odd integer. -/
theorem inert_side {k j d : ℕ} (ho : Odd k) (hj : j = k+1 ∨ j+1 = k)
    (hj4 : j % 4 = 2) (h2 : (2:ZMod q) ≠ 0) (hr : IsRank q d)
    (hp : P q (k+j) = -1) :
    (d ∣ k ∧ Odd d) ∨ ∃ m : ℕ, d = 4*m ∧ Odd m ∧ m ∣ j := by
  have h := (adjacent ho hj q).2
  rw [hp,neg_add_cancel,eq_comm,mul_assoc,mul_eq_zero,or_iff_right h2,mul_eq_zero] at h
  rcases h with h|h
  · have hd := (hr _).mp h
    exact Or.inl ⟨hd,ho.of_dvd_nat hd⟩
  right
  obtain ⟨h₁,h₂⟩ := companion hr h
  have hev : Even d := by
    rcases Nat.even_or_odd d with h|h
    · exact h
    · exact (h₂ ((Nat.coprime_two_right.mpr h).dvd_of_dvd_mul_left h₁)).elim
  obtain ⟨r,hr'⟩ := hev
  have he : d = 2*r := by omega
  rw [he] at h₁ h₂
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h₁
  have hev' : Even r := by
    rcases Nat.even_or_odd r with h|h
    · exact h
    · exact (h₂ ((Nat.coprime_two_right.mpr h).symm.mul_dvd_of_dvd_of_dvd
        (by exact ⟨j/2,by omega⟩) hd)).elim
  obtain ⟨m,hm⟩ := hev'
  have he' : r = 2*m := by omega
  rw [he'] at hd
  have ht : j = 2*(j/2) := by omega
  have hmd : m ∣ j/2 :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (ht ▸ hd : 2*m ∣ 2*(j/2))
  have hodd : Odd (j/2) := ⟨j/4,by omega⟩
  exact ⟨m,by omega,hodd.of_dvd_nat hmd,dvd_trans (dvd_mul_left m 2) hd⟩

private theorem disjoint {a b m : ℕ} (h : a < b) (h' : b ≤ a+2) (hm : 2 < m)
    (ha : m ∣ a) (hb : m ∣ b) : False := by
  have hd := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub hb ha)
  omega

private theorem separate {a b m : ℕ} (h : a ≠ b) (h' : b ≤ a+2) (h'' : a ≤ b+2)
    (hm : 2 < m) (ha : m ∣ a) (hb : m ∣ b) : False := by
  rcases lt_or_gt_of_ne h with h|h
  · exact disjoint h h' hm ha hb
  · exact disjoint h h'' hm hb ha

/-- A shared odd divisor of *ranks* has to divide k. The primes giving
    these ranks can be distinct and need not divide both periods. -/
theorem forced_center {u v : ℕ} [Fact u.Prime] [Fact v.Prime]
    {k s i d e m : ℕ} (ho : Odd k) (hs : s = k+1 ∨ s+1 = k)
    (hi : i = k+1 ∨ i+1 = k) (hs4 : s % 4 = 0) (hi4 : i % 4 = 2)
    (hu : (2:ZMod u) ≠ 0) (hv : (2:ZMod v) ≠ 0)
    (hd : IsRank u d) (he : IsRank v e)
    (hmd : m ∣ d) (hme : m ∣ e) (hodd : Odd m) (hm : 2 < m)
    (hS : P u (k+s) = 1) (hI : P v (k+i) = -1) :
    m ∣ k ∧ (∃ b, d = 2*b ∧ Odd b) ∧ Odd e := by
  have sd := split_side ho hs hu hd hS
  have ie := inert_side ho hi hi4 hv he hI
  have hco := Nat.coprime_two_right.mpr hodd
  have hco4 : m.Coprime 4 := hco.pow_right 2
  rcases sd with h|⟨b,hb,hob,hbk⟩
  · have hms := hmd.trans h
    rcases ie with ⟨h',_⟩|⟨c,hc,_,hci⟩
    · exact (separate (by omega) (by omega) (by omega) hm hms (hme.trans h')).elim
    · rw [hc] at hme
      have hmi := (hco4.dvd_of_dvd_mul_left hme).trans hci
      exact (separate (by omega) (by omega) (by omega) hm hms hmi).elim
  rw [hb] at hmd
  have hmk := (hco.dvd_of_dvd_mul_left hmd).trans hbk
  rcases ie with ⟨_,he'⟩|⟨c,hc,_,hci⟩
  · exact ⟨hmk,⟨b,hb,hob⟩,he'⟩
  · rw [hc] at hme
    have hmi := (hco4.dvd_of_dvd_mul_left hme).trans hci
    exact (separate (by omega) (by omega) (by omega) hm hmk hmi).elim

/-- A divisor of a return time must also divide the short exponent if the
    corresponding power returns. The element x is taken modulo the Pell subgroup. -/
theorem period_divides {G : Type*} [Monoid G] {x : G} {e n : ℕ} {c : ZMod q}
    (he : P q n = c + 2 * (n:ZMod q) * e)
    (hq : q ∣ orderOf x) (hx : x^e = 1) : P q n = c := by
  have hz := (ZMod.natCast_eq_zero_iff e q).mpr (hq.trans (orderOf_dvd_of_pow_eq_one hx))
  rw [he,hz,mul_zero,add_zero]

#print axioms rank_of_first
#print axioms split_side
#print axioms inert_side
#print axioms forced_center
#print axioms period_divides

/- Short certificates for the ranks in the two worked examples. -/
private theorem rank_check {d : ℕ} (hd : 0 < d) (hz : P q d = 0)
    (hh : ∀ f : ℕ, f.Prime → f ∣ d → P q (d/f) ≠ 0) : IsRank q d := by
  classical
  have ex : ∃ j : ℕ, 0 < j ∧ P q j = 0 := ⟨d,hd,hz⟩
  let r := Nat.find ex
  have hmin : 0 < r ∧ P q r = 0 := Nat.find_spec ex
  have hr : IsRank q r := rank_of_first hmin.1 hmin.2 (by
    intro j hj hj' hv
    exact (Nat.not_le_of_lt hj') (Nat.find_min' ex ⟨hj,hv⟩))
  obtain ⟨a,ha⟩ := (hr d).mp hz
  by_cases he : a = 1
  · rw [he,mul_one] at ha
    rwa [ha]
  obtain ⟨f,hf,hfa⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨b,hb⟩ := hfa
  have hdb : d = f*(r*b) := by rw [ha,hb]; ring
  have hd' : d/f = r*b := by rw [hdb,Nat.mul_div_cancel_left _ hf.pos]
  exact (hh f hf ⟨r*b,hdb⟩ ((hr _).mpr ⟨b,hd'⟩)).elim

private def twice {q : ℕ} (x : ZMod q × ZMod q) :=
  (x.1*x.1 + 2*x.2*x.2, x.1*x.2+x.2*x.1)
private def nextPair {q : ℕ} (x : ZMod q × ZMod q) := (x.1+2*x.2,x.1+x.2)

private def fast (q : ℕ) : ℕ → ℕ → ZMod q × ZMod q
  | 0, _ => (1,0)
  | a+1, n =>
    let x := twice (fast q a (n/2))
    if n%2 = 0 then x else nextPair x

private theorem fast_spec (q n : ℕ) (a : ℕ) (h : n < 2^a) : coeff q n = fast q a n := by
  induction a generalizing n with
  | zero =>
    have h0 : n = 0 := by norm_num at h; omega
    subst n
    rfl
  | succ a ih =>
    rw [pow_succ] at h
    rw [fast, ← ih (n/2) (by omega)]
    have he : coeff q (n/2+n/2) = twice (coeff q (n/2)) :=
      Prod.ext (add q _ _).1 (add q _ _).2
    rw [← he]
    split
    · exact congrArg (coeff q) (by omega)
    · exact congrArg (coeff q) (show n = n/2+n/2+1 by omega)

private theorem rank269 : IsRank 269 15 := by
  let _ : Fact (Nat.Prime 269) := ⟨by norm_num⟩
  apply rank_check (by decide) (by rw [P, fast_spec _ _ 11 (by decide)]; decide)
  intro p hp h
  change p ∣ 3*5 at h
  have e3 : p ∣ 3 → p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  have e5 : p ∣ 5 → p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  simp only [hp.dvd_mul] at h
  rcases h with h|h
  · rw [e3 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e5 h,P,fast_spec _ _ 11 (by decide)]; decide

private theorem rank3299 : IsRank 3299 1100 := by
  let _ : Fact (Nat.Prime 3299) := ⟨by norm_num⟩
  apply rank_check (by decide) (by rw [P, fast_spec _ _ 11 (by decide)]; decide)
  intro p hp h
  change p ∣ 2*(2*(5*(5*11))) at h
  have e2 : p ∣ 2 → p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  have e5 : p ∣ 5 → p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  have e11 : p ∣ 11 → p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  simp only [hp.dvd_mul] at h
  rcases h with h|h|h|h|h
  · rw [e2 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e2 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e5 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e5 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e11 h,P,fast_spec _ _ 11 (by decide)]; decide

private theorem rank19 : IsRank 19 20 := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  apply rank_check (by decide) (by rw [P, fast_spec _ _ 11 (by decide)]; decide)
  intro p hp h
  change p ∣ 2*(2*5) at h
  have e2 : p ∣ 2 → p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  have e5 : p ∣ 5 → p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  simp only [hp.dvd_mul] at h
  rcases h with h|h|h
  · rw [e2 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e2 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e5 h,P,fast_spec _ _ 11 (by decide)]; decide

private theorem rank419 : IsRank 419 140 := by
  let _ : Fact (Nat.Prime 419) := ⟨by norm_num⟩
  apply rank_check (by decide) (by rw [P, fast_spec _ _ 11 (by decide)]; decide)
  intro p hp h
  change p ∣ 2*(2*(5*7)) at h
  have e2 : p ∣ 2 → p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  have e5 : p ∣ 5 → p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  have e7 : p ∣ 7 → p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  simp only [hp.dvd_mul] at h
  rcases h with h|h|h|h
  · rw [e2 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e2 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e5 h,P,fast_spec _ _ 11 (by decide)]; decide
  · rw [e7 h,P,fast_spec _ _ 11 (by decide)]; decide


theorem conflict_269_3299 {k s i : ℕ} (ho : Odd k) (hs : s = k+1 ∨ s+1 = k)
    (hi : i = k+1 ∨ i+1 = k) (hs4 : s % 4 = 0) (hi4 : i % 4 = 2)
    (hS : P 3299 (k+s) = 1) (hI : P 269 (k+i) = -1) : False := by
  let _ : Fact (Nat.Prime 3299) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 269) := ⟨by norm_num⟩
  obtain ⟨_,⟨u,hu,⟨v,hv⟩⟩,_⟩ := forced_center (m:=5) ho hs hi hs4 hi4
    (by decide) (by decide) rank3299 rank269 (by decide) (by decide)
    (by decide) (by decide) hS hI
  omega

theorem conflict_19_419 {k s i : ℕ} (ho : Odd k) (hs : s = k+1 ∨ s+1 = k)
    (hi : i = k+1 ∨ i+1 = k) (hs4 : s % 4 = 0) (hi4 : i % 4 = 2)
    (hS : P 19 (k+s) = 1) (hI : P 419 (k+i) = -1) : False := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 419) := ⟨by norm_num⟩
  obtain ⟨_,_,⟨v,hv⟩⟩ := forced_center (m:=5) ho hs hi hs4 hi4
    (by decide) (by decide) rank19 rank419 (by decide) (by decide)
    (by decide) (by decide) hS hI
  omega

#print axioms conflict_19_419
#print axioms conflict_269_3299

/-- Direct exclusion on the quotient elements. The periods themselves need
    not have a common factor. Only their two indicated prime divisors are used. -/
theorem no_joint_power {G H : Type*} [Monoid G] [Monoid H] {x : G} {y : H}
    {u v : ℕ} [Fact u.Prime] [Fact v.Prime] {k s i d e m a b : ℕ}
    (ho : Odd k) (hs : s = k+1 ∨ s+1 = k)
    (hi : i = k+1 ∨ i+1 = k) (hs4 : s % 4 = 0) (hi4 : i % 4 = 2)
    (hu : (2:ZMod u) ≠ 0) (hv : (2:ZMod v) ≠ 0)
    (hd : IsRank u d) (he : IsRank v e) (hmd : m ∣ d) (hme : m ∣ e)
    (hodd : Odd m) (hm : 2 < m)
    (hbad : ¬ ((∃ j, d = 2*j ∧ Odd j) ∧ Odd e))
    (hS : P u (k+s) = 1 + 2 * ((k+s:ℕ):ZMod u) * a)
    (hI : P v (k+i) = -1 + 2 * ((k+i:ℕ):ZMod v) * b)
    (hx : u ∣ orderOf x) (hy : v ∣ orderOf y) :
    x^a ≠ 1 ∨ y^b ≠ 1 := by
  by_contra! h
  exact hbad (forced_center ho hs hi hs4 hi4 hu hv hd he hmd hme hodd hm
    (period_divides hS hx h.1) (period_divides hI hy h.2)).2

#print axioms no_joint_power

end LeftToSolveLab.RankObstruction
