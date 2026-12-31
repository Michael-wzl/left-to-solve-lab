import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

set_option maxRecDepth 8192

/- Full returns at indices 29 and 31, and local returns and failure of
   both full lifts at indices 184829 and 184831. Numerical certificates
   are reduced by the kernel. -/
namespace LeftToSolveLab.ConcreteReturns

@[ext] structure Point (q : ℕ) where
  x : ZMod q
  y : ZMod q
  deriving DecidableEq

variable {q : ℕ}

instance : One (Point q) := ⟨⟨1, 0⟩⟩
instance : Mul (Point q) := ⟨fun a b =>
  ⟨a.x*b.x + 2*a.y*b.y, a.x*b.y + a.y*b.x⟩⟩

private theorem pmul (a b : Point q) :
    a*b = Point.mk (a.x*b.x+2*a.y*b.y) (a.x*b.y+a.y*b.x) := rfl

instance : Monoid (Point q) where
  one_mul a := by
    change Point.mk (1*a.x + 2*0*a.y) (1*a.y + 0*a.x) = a
    simp
  mul_one a := by
    change Point.mk (a.x*1 + 2*a.y*0) (a.x*0 + a.y*1) = a
    simp
  mul_assoc a b c := by
    ext <;> simp only [pmul] <;> ring

private def fast (x : Point q) : ℕ → ℕ → Point q
  | 0, _ => 1
  | a+1, n =>
    let y := fast x a (n/2)
    if n%2 = 0 then y*y else y*y*x

private theorem fast_spec (x : Point q) (a n : ℕ) (h : n < 2^a) :
    x^n = fast x a n := by
  induction a generalizing n with
  | zero =>
    have h0 : n = 0 := by norm_num at h; omega
    subst n
    rfl
  | succ a ih =>
    rw [pow_succ] at h
    rw [fast, ← ih (n/2) (by omega), ← pow_add]
    split
    · exact congrArg (fun i => x^i) (by omega)
    · rw [← pow_succ]
      exact congrArg (fun i => x^i) (by omega)

def beta (q : ℕ) : Point q := ⟨3,2⟩

abbrev q29 : ℕ := 44560482149
abbrev q31 : ℕ := 259717522849
def w29 : Point q29 := ⟨19097349494, 6365783165⟩
def w31 : Point q31 := ⟨111307509794, 37102503265⟩

/-- Membership in the nonnegative powers. If y^c = 1 for positive c,
    these are all the elements of the cyclic subgroup. -/
def Returns {M : Type*} [Monoid M] (x y : M) (a : ℕ) : Prop :=
  ∃ j : ℕ, x^a = y^j

section
variable {M : Type*} [Monoid M] {x y : M} {c r : ℕ}

theorem multiples {a b : ℕ} (ha : Returns x y a) (hab : a ∣ b) : Returns x y b := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨u,rfl⟩ := hab
  exact ⟨j*u, by rw [pow_mul,hj,pow_mul]⟩

private theorem rem {a b : ℕ} (hc : 0 < c) (hy : y^c = 1)
    (ha : Returns x y a) (hb : Returns x y b) : Returns x y (a%b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := multiples hb (dvd_mul_right b (a/b))
  refine ⟨i+j*(c-1), ?_⟩
  have hu : y^j*y^(j*(c-1)) = 1 := by
    rw [← pow_add, show j+j*(c-1) = c*j by
      rw [mul_comm j (c-1), ← one_add_mul, show 1+(c-1) = c by omega], pow_mul, hy, one_pow]
  calc
    _ = x^(a%b)*(y^j*y^(j*(c-1))) := by rw [hu,mul_one]
    _ = y^(i+j*(c-1)) := by
      rw [← mul_assoc, ← hj, ← pow_add, Nat.mod_add_div, hi, pow_add]

theorem exact_period (hc : 0 < c) (hy : y^c = 1) (hr : 0 < r) (hx : Returns x y r)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ r → ¬ Returns x y (r/p)) :
    ∀ a, Returns x y a ↔ r ∣ a := by
  classical
  have ex : ∃ d : ℕ, 0 < d ∧ Returns x y d := ⟨r,hr,hx⟩
  let d := Nat.find ex
  have hd : 0 < d ∧ Returns x y d := Nat.find_spec ex
  have least : ∀ a, Returns x y a → d ∣ a := by
    intro a ha
    by_contra hn
    have ha' : 0 < a%d :=
      Nat.pos_of_ne_zero (mt (Nat.dvd_iff_mod_eq_zero.mpr) hn)
    exact (Nat.not_le_of_lt (Nat.mod_lt _ hd.1))
      (Nat.find_min' ex ⟨ha', rem hc hy ha hd.2⟩)
  have hdr : r = d := by
    obtain ⟨b,hb⟩ := least r hx
    by_cases hb1 : b = 1
    · rwa [hb1,mul_one] at hb
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd hb1
    obtain ⟨u,hu⟩ := hpb
    have hr' : r = p*(d*u) := by rw [hb,hu]; ring
    have hrp : r/p = d*u := by rw [hr',Nat.mul_div_cancel_left _ hp.pos]
    exact (hmin p hp ⟨d*u,hr'⟩ (multiples hd.2 ⟨u,hrp⟩)).elim
  exact fun a => ⟨by rw [hdr]; exact least a, multiples hx⟩

private theorem cycle (hc : 0 < c) (hy : y^c = 1) (a : ℕ)
    (h : ∀ i : Fin c, x^a ≠ y^(i:ℕ)) : ¬ Returns x y a := by
  rintro ⟨j,hj⟩
  apply h ⟨j%c,Nat.mod_lt _ hc⟩
  change x^a = y^(j%c)
  rw [hj]
  conv => lhs; rw [← Nat.mod_add_div j c, pow_add, pow_mul, hy, one_pow, mul_one]

end

private theorem check {x y : Point q} {c r b : ℕ} (factors : List ℕ)
    (hc : 0 < c) (hc' : c < 2^6) (hr : 0 < r) (hr' : r < 2^30) (hb : b < 2^6)
    (hprod : factors.prod = r) (hp : ∀ p ∈ factors, Nat.Prime p)
    (hy : fast y 6 c = 1) (hx : fast x 30 r = fast y 6 b)
    (tests : ∀ p ∈ factors, ∀ i : Fin c, fast x 30 (r/p) ≠ fast y 6 (i:ℕ)) :
    ∀ a, Returns x y a ↔ r ∣ a := by
  rw [← fast_spec _ _ _ hc'] at hy
  rw [← fast_spec _ _ _ hr', ← fast_spec _ _ _ hb] at hx
  apply exact_period hc hy hr ⟨b,hx⟩
  intro p hpr hpd
  have hmem := (Nat.primeFactorsList_unique hprod hp).mem_iff.mpr
    ((Nat.mem_primeFactorsList hr.ne').mpr ⟨hpr,hpd⟩)
  apply cycle hc hy
  intro i
  rw [fast_spec _ 30 _ (lt_of_le_of_lt (Nat.div_le_self r p) hr'),
      fast_spec _ 6 _ (i.isLt.trans hc')]
  exact tests p hmem i

def pell : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => ((pell n).1 + 2*(pell n).2, (pell n).1 + (pell n).2)

theorem inputs :
    (pell 29).2 = q29 ∧ (pell 31).2 = q31 ∧
    Nat.Coprime 7 q29 ∧ Nat.Coprime 7 q31 ∧
    w29 * ⟨7,0⟩ = ⟨11,6⟩ ∧ w31 * ⟨7,0⟩ = ⟨11,6⟩ := by decide +kernel

theorem period29 : ∀ a, Returns w29 (beta q29) a ↔ 30731367 ∣ a := by
  apply check (c:=58) (b:=24) [3,113,269,337]
  all_goals decide +kernel

theorem period31 : ∀ a, Returns w31 (beta q31) a ↔ 34362384 ∣ a := by
  apply check (c:=62) (b:=0) [2,2,2,2,3,7,31,3299]
  all_goals decide +kernel

theorem pair15 :
    Nat.gcd 30731367 34362384 = 3 ∧ 269 ∣ 30731367 ∧ 3299 ∣ 34362384 ∧
    Returns w29 (beta q29) ((q29+1)/(2*29)) ∧
    ¬ Returns w31 (beta q31) ((q31-1)/(2*31)) := by
  rw [period29, period31]
  decide +kernel

theorem normalized15 :
    Nat.gcd (30731367/3) (34362384/3) = 1 ∧
    269 ∣ 30731367/3 ∧ 3299 ∣ 34362384/3 ∧
    (∀ a, Returns (w29^3) (beta q29) a ↔ 30731367/3 ∣ a) ∧
    (∀ a, Returns (w31^3) (beta q31) a ↔ 34362384/3 ∣ a) := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro a
    rw [show Returns (w29^3) (beta q29) a ↔ Returns w29 (beta q29) (3*a) by
          simp only [Returns,pow_mul], period29]
    exact Nat.mul_dvd_mul_iff_left (a:=3) (b:=30731367/3) (c:=a) (by decide)
  · intro a
    rw [show Returns (w31^3) (beta q31) a ↔ Returns w31 (beta q31) (3*a) by
          simp only [Returns,pow_mul], period31]
    exact Nat.mul_dvd_mul_iff_left (a:=3) (b:=34362384/3) (c:=a) (by decide)

/- Small prime divisors suffice to certify the two local periods at k = 92415.
   Only the fact that they divide P_n is needed here. -/
private theorem local_check {x y : Point q} {c r b : ℕ} (factors : List ℕ)
    (hc : 0 < c) (hc' : c < 2^20) (hr : 0 < r) (hr' : r < 2^20) (hb : b < 2^20)
    (hprod : factors.prod = r) (hp : ∀ p ∈ factors, Nat.Prime p)
    (hy : fast y 20 c = 1) (hx : fast x 20 r = fast y 20 b)
    (tests : ∀ p ∈ factors, fast (fast x 20 (r/p)) 20 c ≠ 1) :
    ∀ a, Returns x y a ↔ r ∣ a := by
  rw [← fast_spec _ _ _ hc'] at hy
  rw [← fast_spec _ _ _ hr', ← fast_spec _ _ _ hb] at hx
  apply exact_period hc hy hr ⟨b,hx⟩
  intro p hpr hpd
  have hmem := (Nat.primeFactorsList_unique hprod hp).mem_iff.mpr
    ((Nat.mem_primeFactorsList hr.ne').mpr ⟨hpr,hpd⟩)
  rintro ⟨i,hi⟩
  apply tests p hmem
  rw [← fast_spec _ _ _ hc', ← fast_spec _ _ _ (lt_of_le_of_lt (Nat.div_le_self r p) hr'),
      hi, ← pow_mul, mul_comm, pow_mul, hy, one_pow]

abbrev zI : ℕ := 154886701
abbrev zS : ℕ := 1987672573
def wI : Point zI := ⟨132760031, 44253344⟩
def wS : Point zS := ⟨567906451, 851859675⟩

theorem local_periods :
    (∀ a, Returns wI (beta zI) a ↔ 419 ∣ a) ∧
    (∀ a, Returns wS (beta zS) a ↔ 5377 ∣ a) ∧
    Nat.Coprime 419 5377 ∧ 19 ∣ 5377 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · apply local_check (c:=2*184829) (b:=367042) [419]
    all_goals decide +kernel
  · apply local_check (c:=2*184831) (b:=68461) [19,283]
    all_goals decide +kernel

private def alpha (q : ℕ) : Point q := ⟨1,1⟩

private theorem pell_pow (q n : ℕ) :
    (alpha q)^n = ⟨((pell n).1:ZMod q), ((pell n).2:ZMod q)⟩ := by
  induction n with
  | zero => simp [pell]; rfl
  | succ n ih =>
    rw [pow_succ, ih, pmul, pell]
    simp [alpha]

private theorem pfast (q n : ℕ) (h : n < 2^20) :
    ((pell n).2 : ZMod q) = (fast (alpha q) 20 n).y := by
  rw [← fast_spec _ _ _ h, pell_pow]

theorem factors : zI ∣ (pell 184829).2 ∧ zS ∣ (pell 184831).2 := by
  constructor
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel

variable {z : ℕ}

private def reduce (h : z ∣ q) : Point q →* Point z where
  toFun a := ⟨ZMod.castHom h (ZMod z) a.x, ZMod.castHom h (ZMod z) a.y⟩
  map_one' := by
    change Point.mk (ZMod.castHom h (ZMod z) 1) (ZMod.castHom h (ZMod z) 0) =
      Point.mk 1 0
    rw [map_one,map_zero]
  map_mul' a b := by rw [pmul,pmul]; simp only [map_add, map_mul, map_ofNat]

def IsInput (x : Point q) : Prop := x * ⟨7,0⟩ = ⟨11,6⟩

private theorem transfer_power {x : Point q} {w : Point z} {a : ℕ}
    (h : z ∣ q) (h7 : Nat.Coprime 7 z) (hx : IsInput x) (hw : IsInput w)
    (j : ℕ) (hj : x^a = (beta q)^j) : w^a = (beta z)^j := by
  have hu : IsUnit (7:ZMod z) := by
    simpa using (ZMod.isUnit_iff_coprime 7 z).mpr h7
  have hz : reduce h x = w := by
    have h1 := congrArg (reduce h) hx
    rw [map_mul] at h1
    have h2 : reduce h x * ⟨7,0⟩ = (⟨11,6⟩ : Point z) := by
      simpa only [reduce, MonoidHom.coe_mk, OneHom.coe_mk, map_ofNat, map_zero] using h1
    have h3 := h2.trans hw.symm
    rw [pmul,pmul] at h3
    ext
    · exact hu.mul_right_cancel (by simpa using congrArg Point.x h3)
    · exact hu.mul_right_cancel (by simpa using congrArg Point.y h3)
  have he := congrArg (reduce h) hj
  have hb : reduce h (beta q) = beta z := by
    simp only [reduce,beta,MonoidHom.coe_mk,OneHom.coe_mk,map_ofNat]
  rwa [map_pow,map_pow,hz,hb] at he

private theorem transfer {x : Point q} {w : Point z} {a : ℕ}
    (h : z ∣ q) (h7 : Nat.Coprime 7 z) (hx : IsInput x) (hw : IsInput w)
    (ha : Returns x (beta q) a) : Returns w (beta z) a := by
  obtain ⟨j,hj⟩ := ha
  exact ⟨j, transfer_power h h7 hx hw j hj⟩

/-- The two local periods actually obstruct both full lifts separately here. -/
theorem failI {x : Point q} {a : ℕ} (hq : q = (pell 184829).2)
    (he : q+1 = 2*184829*a) (hx : IsInput x) : ¬ Returns x (beta q) a := by
  intro ha
  have hd : zI ∣ q := hq.symm ▸ factors.1
  have hr := (local_periods.1 a).mp
    (transfer hd (by decide) hx (by unfold IsInput; decide +kernel : IsInput wI) ha)
  have hv : 419 ∣ q+1 := he.symm ▸ (dvd_mul_of_dvd_right hr (2*184829))
  rw [hq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      pfast _ _ (by decide)] at hv
  exact (by decide +kernel : (fast (alpha 419) 20 184829).y+1 ≠ 0) hv

theorem failS {x : Point q} {a : ℕ} (hq : q = (pell 184831).2)
    (he : q = 1+2*184831*a) (hx : IsInput x) : ¬ Returns x (beta q) a := by
  intro ha
  have hd : zS ∣ q := hq.symm ▸ factors.2
  have hr := (local_periods.2.1 a).mp
    (transfer hd (by decide) hx (by unfold IsInput; decide +kernel : IsInput wS) ha)
  have hv : 19 ∣ a := local_periods.2.2.2.trans hr
  have ha0 := (ZMod.natCast_eq_zero_iff a 19).mpr hv
  have h1 : ((pell 184831).2 : ZMod 19) = 1 := by
    rw [← hq,he,Nat.cast_add,Nat.cast_mul,ha0,mul_zero,Nat.cast_one,add_zero]
  rw [pfast _ _ (by decide)] at h1
  exact (by decide +kernel : (fast (alpha 19) 20 184831).y ≠ 1) h1

theorem both_fail {x : Point q} {y : Point z}
    (hq : q = (pell 184829).2) (hz : z = (pell 184831).2)
    (hx : IsInput x) (hy : IsInput y) :
    ¬ Returns x (beta q) ((q+1)/(2*184829)) ∧
    ¬ Returns y (beta z) ((z-1)/(2*184831)) := by
  have hi : 2*184829 ∣ q+1 := by
    rw [hq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, pfast _ _ (by decide)]
    decide +kernel
  have hs : z % (2*184831) = 1 := by
    rw [hz, ← ZMod.val_natCast, pfast _ _ (by decide)]
    decide +kernel
  have hu := Nat.mod_add_div z (2*184831)
  exact ⟨failI hq (Nat.mul_div_cancel' hi).symm hx, failS hz (by omega) hy⟩

theorem indices_prime : Nat.Prime 184829 ∧ Nat.Prime 184831 := by norm_num

def input (q : ℕ) : Point q :=
  ⟨11*(7:ZMod q)⁻¹, 6*(7:ZMod q)⁻¹⟩

private theorem input_spec (h : Nat.Coprime 7 q) : IsInput (input q) := by
  have hu : IsUnit (7:ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 7 q).mpr h
  rw [IsInput,pmul]
  simp [input,mul_assoc,ZMod.inv_mul_of_unit _ hu]

theorem pair92415 (hq : q = (pell 184829).2) (hz : z = (pell 184831).2) :
    ¬ Returns (input q) (beta q) ((q+1)/(2*184829)) ∧
    ¬ Returns (input z) (beta z) ((z-1)/(2*184831)) := by
  apply both_fail hq hz <;> apply input_spec
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hq, ← ZMod.val_natCast,
        pfast _ _ (by decide)]
    decide +kernel
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hz, ← ZMod.val_natCast,
        pfast _ _ (by decide)]
    decide +kernel

#print axioms pair92415
#print axioms both_fail
#print axioms indices_prime
#print axioms inputs
#print axioms period29
#print axioms period31
#print axioms pair15
#print axioms normalized15
#print axioms local_periods
#print axioms factors
#print axioms failI
#print axioms failS

/- Two other inputs. The first returns at 29 and 31 can be coprime
   or have gcd three even when every power in both chains returns. -/
namespace OtherInputs

def v29 : Point q29 := ⟨20134878053, 25649507627⟩
def v31 : Point q31 := ⟨29612906878, 254420758184⟩
def u29 : Point q29 := ⟨21933517998, 954733980⟩
def u31 : Point q31 := ⟨88503505833, 110501326188⟩

def Ratio (a b : ℕ) (x : Point q) : Prop :=
  Nat.Coprime (a^2-2*b^2) q ∧
    x * ⟨a,-(b : ZMod q)⟩ = ⟨a,b⟩

theorem inputs :
    42255^2 - 2*19297^2 = (1040736607:ℕ) ∧
    440267^2 - 2*16261^2 = (193306191047:ℕ) ∧
    Ratio 42255 19297 v29 ∧ Ratio 42255 19297 v31 ∧
    Ratio 440267 16261 u29 ∧ Ratio 440267 16261 u31 := by
  unfold Ratio
  decide +kernel

theorem exact_v29 : ∀ a, Returns v29 (beta q29) a ↔ 256094725 ∣ a := by
  apply check (c:=58) (b:=19) [5,5,113,269,337]
  all_goals decide +kernel

theorem exact_v31 : ∀ a, Returns v31 (beta q31) a ↔ 21 ∣ a := by
  apply check (c:=62) (b:=48) [3,7]
  all_goals decide +kernel

theorem exact_u29 : ∀ a, Returns u29 (beta q29) a ↔ 153656835 ∣ a := by
  apply check (c:=58) (b:=6) [3,5,113,269,337]
  all_goals decide +kernel

theorem exact_u31 : ∀ a, Returns u31 (beta q31) a ↔ 21 ∣ a := by
  apply check (c:=62) (b:=14) [3,7]
  all_goals decide +kernel

/-- Short lift and membership at every integral exponent of either descent. -/
def AllPowers (x : Point q) (n t : ℕ) : Prop :=
  Returns x (beta q) (t/(2*n)) ∧
    ∀ j a : ℕ, 2^j*a=t ∨ n^j*a=t → Returns x (beta q) a

private theorem chains {x : Point q} {r n t : ℕ}
    (hr : ∀ a, Returns x (beta q) a ↔ r ∣ a) (he : r ∣ t/(2*n))
    (ht : r ∣ t) (h2 : r.Coprime 2) (hn : r.Coprime n) : AllPowers x n t := by
  refine ⟨(hr _).mpr he,?_⟩
  intro j a h
  apply (hr _).mpr
  rcases h with h|h
  · exact (h2.pow_right j).dvd_of_dvd_mul_left (h.symm ▸ ht)
  · exact (hn.pow_right j).dvd_of_dvd_mul_left (h.symm ▸ ht)

theorem both_classes :
    (Nat.gcd 256094725 21 = 1 ∧ AllPowers v29 29 (q29+1) ∧ AllPowers v31 31 (q31-1)) ∧
    (Nat.gcd 153656835 21 = 3 ∧ AllPowers u29 29 (q29+1) ∧ AllPowers u31 31 (q31-1)) := by
  refine ⟨⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩⟩
  · apply chains exact_v29 <;> decide +kernel
  · apply chains exact_v31 <;> decide +kernel
  · apply chains exact_u29 <;> decide +kernel
  · apply chains exact_u31 <;> decide +kernel

#print axioms inputs
#print axioms both_classes

end OtherInputs

/- The proposed short signed period condition from order-seven.md. -/
namespace ShortPeriod

/-- Here y = beta has y^n = -1. The first time x^a belongs to the
    powers of y is either s or n*s, where s measures the first time
    x^(n*a) belongs to the powers of the global sign. -/
theorem period_gap {M : Type*} [Monoid M] {x y : M} {n r s : ℕ}
    (hp : n.Prime) (hs : 0 < s)
    (hr : ∀ a, Returns x y a ↔ r ∣ a)
    (ht : ∀ a, Returns x (y^n) (n*a) ↔ s ∣ a) :
    r = s ∨ r = n*s := by
  have hsr : s ∣ r := by
    obtain ⟨i,hi⟩ := (hr r).mpr dvd_rfl
    apply (ht r).mp
    exact ⟨i, by rw [Nat.mul_comm n r,pow_mul,hi,← pow_mul,Nat.mul_comm i,pow_mul]⟩
  have hns : r ∣ n*s := by
    obtain ⟨i,hi⟩ := (ht s).mpr dvd_rfl
    exact (hr _).mp ⟨n*i,by rw [hi,pow_mul]⟩
  obtain ⟨d,hd⟩ := hsr
  rw [hd,Nat.mul_comm s d] at hns
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_right hs hns) with h|h
  · left; rw [hd,h,mul_one]
  · right; rw [hd,h,Nat.mul_comm]

/-- The exact list of trace comparisons used in pell_lift.c.
    An actual period a gives T_(a+i) = T_i and T_(a-i) = T_i.
    The proof needs only these equalities, so T can also be a
    projection of canonical residues to machine words. -/
theorem trace_separation {U : Type*} (T : ℕ → U) {L a : ℕ}
    (hL : 0 < L) (ha : 0 < a)
    (period : ∀ i, T (a+i) = T i)
    (reflect : ∀ i ≤ a, T (a-i) = T i)
    (initial : ∀ i, 0 < i → i ≤ L → T i ≠ T 0)
    (blocks : ∀ j, 0 < j → j ≤ L → ∀ i ≤ L, T (2*L*j) ≠ T i) :
    2*L*L+L < a := by
  by_contra! hmax
  by_cases h : a ≤ L
  · exact initial a ha h (by simpa using period 0)
  let j := (a + L - 1) / (2*L)
  have pos : 0 < 2*L := by omega
  have hj : 0 < j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have hj' : j ≤ L := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm (L+1),Nat.mul_succ]
    omega
  have hlo : 2*L*j ≤ a+L-1 := Nat.mul_div_le _ _
  have hhi : a+L-1 < 2*L*j+2*L := by
    rw [← Nat.mul_succ, Nat.mul_comm (2*L)]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self j)
  by_cases hleft : 2*L*j ≤ a
  · apply blocks j hj hj' (a-2*L*j) (by omega)
    simpa only [show a-(a-2*L*j) = 2*L*j by omega] using reflect (a-2*L*j) (by omega)
  · apply blocks j hj hj' (2*L*j-a) (by omega)
    simpa only [show a+(2*L*j-a) = 2*L*j by omega] using period (2*L*j-a)

#print axioms period_gap
#print axioms trace_separation

/-- For x = w^n modulo a prime divisor z, the sign at
    m = (z - (2/z))/(2*n) survives taking the gcd with e. -/
theorem gcd_sign {G : Type*} [Group G] {x χ : G} {m e : ℕ}
    (hc : χ^2 = 1) (hm : x^m = χ) (he : x^e = 1) :
    x^(Nat.gcd m e) = χ := by
  have hsq : (x^(Nat.gcd m e))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_gcd_eq_one]
    constructor
    · rw [← pow_mul, Nat.mul_comm, pow_mul, hm, hc]
    · rw [← pow_mul, Nat.mul_comm, pow_mul, he, one_pow]
  obtain ⟨c, h⟩ := Nat.gcd_dvd_left m e
  have eq : (x^(Nat.gcd m e))^c = χ := by rw [← pow_mul, ← h, hm]
  rcases Nat.even_or_odd c with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, ← two_mul, pow_mul, hsq, one_pow] at eq
    rw [← eq]
    exact pow_gcd_eq_one.mpr ⟨hm.trans eq.symm, he⟩
  · rw [hi, pow_succ, pow_mul, hsq, one_pow, one_mul] at eq
    exact eq

#print axioms gcd_sign

def minusOne (q : ℕ) : Point q := ⟨-1, 0⟩

/-- One common sign in the full coefficient ring. -/
def Signed (n a : ℕ) : Prop :=
  let Q := (pell n).2
  (input Q)^(n*a) = 1 ∨ (input Q)^(n*a) = minusOne Q

def Short (n : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ 7^a ≤ 10^6 * (pell n).2 ∧ Signed n a

def Genuine (k : ℕ) : Prop :=
  7 ≤ k ∧ Odd k ∧ (2*k-1).Prime ∧ (2*k+1).Prime

private theorem sign_iff {x y : Point q} {a : ℕ} (h : y^2 = 1) :
    (x^a = 1 ∨ x^a = y) ↔ Returns x y a := by
  constructor
  · rintro (ha|ha)
    · exact ⟨0, by rw [ha, pow_zero]⟩
    · exact ⟨1, by rw [ha, pow_one]⟩
  · rintro ⟨j,hj⟩
    have hu : y^j = y^(j%2) := by
      conv => lhs; rw [← Nat.mod_add_div j 2, pow_add, pow_mul, h, one_pow, mul_one]
    rw [hj,hu]
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h0|h1
    · left; rw [h0,pow_zero]
    · right; rw [h1,pow_one]

private theorem first17 : ∀ a, Returns (input 1136689) (minusOne 1136689) a ↔ 4148 ∣ a := by
  apply check (c:=2) (b:=0) [2,2,17,61]
  all_goals decide +kernel

private theorem first19 : ∀ a, Returns (input 6625109) (minusOne 6625109) a ↔ 89528 ∣ a := by
  apply check (c:=2) (b:=0) [2,2,2,19,19,31]
  all_goals decide +kernel

theorem periods (a : ℕ) :
    (Signed 17 a ↔ 244 ∣ a) ∧ (Signed 19 a ↔ 4712 ∣ a) := by
  constructor
  · unfold Signed
    rw [show (pell 17).2 = 1136689 by decide +kernel]
    dsimp only
    rw [sign_iff (by decide +kernel),first17]
    omega
  · unfold Signed
    rw [show (pell 19).2 = 6625109 by decide +kernel]
    dsimp only
    rw [sign_iff (by decide +kernel),first19]
    omega

theorem cutoffs (a : ℕ) :
    (7^a ≤ 10^6 * (pell 17).2 ↔ a ≤ 14) ∧
    (7^a ≤ 10^6 * (pell 19).2 ↔ a ≤ 15) := by
  have monotone : Monotone (fun b : ℕ => (7:ℕ)^b) :=
    fun _ _ h => Nat.pow_le_pow_right (by decide) h
  constructor
  · constructor
    · intro h
      by_contra! ha
      exact (by decide +kernel : ¬ 7^15 ≤ 10^6 * (pell 17).2)
        ((monotone (show 15 ≤ a by omega)).trans h)
    · intro h
      exact (monotone h).trans (by decide +kernel)
  · constructor
    · intro h
      by_contra! ha
      exact (by decide +kernel : ¬ 7^16 ≤ 10^6 * (pell 19).2)
        ((monotone (show 16 ≤ a by omega)).trans h)
    · intro h
      exact (monotone h).trans (by decide +kernel)

theorem pair9 : Genuine 9 ∧ ¬ Short (2*9-1) ∧ ¬ Short (2*9+1) := by
  refine ⟨⟨by decide,⟨4,rfl⟩,by decide,by decide⟩,?_,?_⟩
  · rintro ⟨a,ha,hsize,hs⟩
    have hle := (cutoffs a).1.mp hsize
    have hd := (periods a).1.mp hs
    omega
  · rintro ⟨a,ha,hsize,hs⟩
    have hle := (cutoffs a).2.mp hsize
    have hd := (periods a).2.mp hs
    omega

theorem counterexample : ¬ ∀ k, Genuine k → Short (2*k-1) ∨ Short (2*k+1) := by
  intro h
  exact (h 9 pair9.1).elim pair9.2.1 pair9.2.2

theorem half_powers :
    ¬ Signed 17 (((pell 17).2-1)/(2*17)) ∧
    ¬ Signed 19 (((pell 19).2+1)/(2*19)) := by
  rw [(periods _).1, (periods _).2]
  decide +kernel

#print axioms periods
#print axioms cutoffs
#print axioms counterexample
#print axioms half_powers

/- A two-factor certificate without a bound on the return time. -/
private theorem power_congruence (n m : ℕ) (hn : 0 < n) {x : Point q} {a j b : ℕ}
    (ha : orderOf ((beta q)^2) = n ∧ x^(2*m) = ((beta q)^2)^b)
    (hit : x^a = (beta q)^j) :
    (b : ZMod n)*a = m*(j : ZMod n) := by
  have hf : IsOfFinOrder ((beta q)^2) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← ha.1,pow_orderOf_eq_one]⟩
  have he : ((beta q)^2)^(b*a) = ((beta q)^2)^(m*j) := by
    rw [pow_mul,← ha.2,← pow_mul, Nat.mul_comm (2*m) a,pow_mul,hit,
        ← pow_mul,← pow_mul,show j*(2*m) = 2*(m*j) by ring]
  have hm := hf.pow_eq_pow_iff_modEq.mp he
  rw [ha.1,← ZMod.natCast_eq_natCast_iff] at hm
  simpa using hm

private theorem minus {m q : ℕ} (ho : Odd m) (hq : q = (pell m).2) :
    (beta q)^m = minusOne q := by
  have hn (k : ℕ) : ((alpha q)^k).x^2 - 2*((alpha q)^k).y^2 = (-1:ZMod q)^k := by
    induction k with
    | zero =>
      rw [pow_zero,pow_zero]
      change (1:ZMod q)^2-2*0^2=1
      ring
    | succ k ih =>
      rw [pow_succ (alpha q) k,pmul,pow_succ (-1:ZMod q) k,← ih]
      simp only [alpha]
      ring
  have hnorm := hn m
  have hy : ((pell m).2:ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [hq])
  rw [pell_pow,hy,ho.neg_one_pow] at hnorm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hnorm
  have hs : beta q = (alpha q)^2 := by
    rw [pow_two,pmul]
    ext <;> simp [alpha,beta] <;> ring
  rw [hs,← pow_mul,Nat.mul_comm,pow_mul,pell_pow,hy,pow_two,pmul]
  simp [minusOne,← pow_two,hnorm]

/-- Exact equality of sets of times on the full Pell modulus. -/
private theorem returns_of_hits {n q : ℕ} (ho : Odd n) (hq : q = (pell n).2)
    (h : ∀ {a j : ℕ}, (input q)^a = (beta q)^j → n ∣ a ∧ n ∣ j) (a : ℕ) :
    Returns (input q) (beta q) a ↔ ∃ b, a = n*b ∧ Signed n b := by
  have hb : (beta q)^n = minusOne q := minus ho hq
  have hs : (minusOne q)^2 = 1 := by
    rw [pow_two,pmul]
    change Point.mk ((-1:ZMod q)*(-1) + 2*0*0) (-1*0+0*(-1)) = Point.mk 1 0
    simp
  have he (b : ℕ) : Signed n b ↔ Returns (input q) (minusOne q) (n*b) := by
    rw [← sign_iff hs,hq]
    rfl
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨⟨b,hb'⟩,⟨l,hl⟩⟩ := h hj
    refine ⟨b,hb',(he b).mpr ⟨l,?_⟩⟩
    rw [← hb',hj,hl,pow_mul,hb]
  · rintro ⟨b,rfl,h⟩
    obtain ⟨l,hl⟩ := (he b).mp h
    exact ⟨n*l, by rw [pow_mul (beta q),hb,hl]⟩

namespace Gap47057

abbrev z₁ : ℕ := 2164621
abbrev z₂ : ℕ := 4423357
def w₁ : Point z₁ := ⟨1855391,618464⟩
def w₂ : Point z₂ := ⟨1895726,631909⟩

private theorem indexPrime : Nat.Prime 47057 := by norm_num
private instance : Fact (Nat.Prime 47057) := ⟨indexPrime⟩

theorem genuine : Genuine 23529 := by
  refine ⟨by decide, ⟨11764, by decide⟩, indexPrime, ?_⟩
  norm_num

theorem divisors : z₁ ∣ (pell 47057).2 ∧ z₂ ∣ (pell 47057).2 := by
  constructor
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel

private theorem data {x : Point q} {b : ℕ} (hb : b < 2^20)
    (h1 : fast ((beta q)^2) 20 47057 = 1)
    (h2 : (beta q)^2 ≠ 1)
    (hx : fast x 20 2162 = fast ((beta q)^2) 20 b) :
    orderOf ((beta q)^2) = 47057 ∧ x^2162 = ((beta q)^2)^b := by
  rw [← fast_spec _ _ _ (by decide)] at h1
  rw [← fast_spec _ _ _ (by decide), ← fast_spec _ _ _ hb] at hx
  exact ⟨orderOf_eq_prime h1 h2,hx⟩

theorem powers :
    (orderOf ((beta z₁)^2) = 47057 ∧ w₁^2162 = ((beta z₁)^2)^20764) ∧
    (orderOf ((beta z₂)^2) = 47057 ∧ w₂^2162 = ((beta z₂)^2)^26373) := by
  constructor <;> apply data <;> decide +kernel

/-- Both sampled half powers pass. -/
theorem local_halves {e : ℕ} (he : (pell 47057).2 = 1+2*47057*e) :
    w₁^(47057*e) = 1 ∧ w₂^(47057*e) = 1 := by
  have h : ((pell 47057).2 : ZMod (2*47057*2162)) = 1 := by
    rw [pfast _ _ (by decide)]
    decide +kernel
  rw [he,Nat.cast_add,Nat.cast_one,add_eq_left] at h
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2*47057)
    ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨u,hu⟩ := hd
  have step {q : ℕ} {y x : Point q} {b : ℕ}
      (ha : orderOf y = 47057 ∧ x^2162 = y^b) : x^(47057*e) = 1 := by
    rw [hu, show 47057*(2162*u) = 2162*(47057*u) by ring, pow_mul, ha.2, ← pow_mul,
        show b*(47057*u) = 47057*(b*u) by ring, pow_mul, ← ha.1, pow_orderOf_eq_one, one_pow]
  exact ⟨step powers.1, step powers.2⟩

theorem both_local : ∃ e : ℕ, (pell 47057).2 = 1+2*47057*e ∧
    w₁^(47057*e) = 1 ∧ w₂^(47057*e) = 1 := by
  have h : ((pell 47057).2 : ZMod (2*47057)) = ((1:ℕ) : ZMod (2*47057)) := by
    rw [pfast _ _ (by decide)]
    decide +kernel
  have he := Nat.mod_add_div (pell 47057).2 (2*47057)
  rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp h, Nat.mod_eq_of_lt (by decide : 1 < 2*47057)] at he
  exact ⟨_,he.symm,local_halves he.symm⟩

/-- Both the time and the Pell exponent are multiples of 47057. -/
theorem common_hit {q a j : ℕ} (hq : q = (pell 47057).2)
    (hit : (input q)^a = (beta q)^j) : 47057 ∣ a ∧ 47057 ∣ j := by
  have h7 : Nat.Coprime 7 q := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hq,← ZMod.val_natCast,pfast _ _ (by decide)]
    decide +kernel
  have h₁ := power_congruence 47057 1081 (by decide) powers.1
    (transfer_power (show z₁ ∣ q by rw [hq]; exact divisors.1) (by decide)
      (input_spec h7) (by unfold IsInput; decide +kernel : IsInput w₁) j hit)
  have h₂ := power_congruence 47057 1081 (by decide) powers.2
    (transfer_power (show z₂ ∣ q by rw [hq]; exact divisors.2) (by decide)
      (input_spec h7) (by unfold IsInput; decide +kernel : IsInput w₂) j hit)
  have hz : (a : ZMod 47057) = 0 := by
    have hh := h₁.trans h₂.symm
    by_contra hn
    exact (by decide +kernel : ((20764 : ℕ) : ZMod 47057) ≠ (26373 : ℕ))
      (mul_right_cancel₀ hn hh)
  rw [hz,mul_zero,eq_comm] at h₁
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hz,
    (ZMod.natCast_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp h₁).resolve_left (by decide +kernel))⟩

#print axioms genuine
#print axioms both_local
#print axioms common_hit

/-- Exact equality of sets of times on the full Pell modulus. -/
theorem every_return {q : ℕ} (hq : q = (pell 47057).2) (a : ℕ) :
    Returns (input q) (beta q) a ↔ ∃ b, a = 47057*b ∧ Signed 47057 b :=
  returns_of_hits (by decide) hq (fun hit => common_hit hq hit) a

#print axioms every_return

end Gap47057

namespace Long986719

abbrev N : ℕ := 986719
abbrev z₁ : ℕ := 1973437
abbrev z₂ : ℕ := 2649105675877
abbrev T : ℕ := 2684762

def w₁ : Point z₁ := ⟨1691519,563840⟩
def w₂ : Point z₂ := ⟨378443667984,1892218339913⟩
def y₂ : Point z₂ := ⟨1679396478930,997471424463⟩

theorem genuine : Genuine 493359 := by
  refine ⟨by decide, ⟨246679, by decide⟩, ?_, ?_⟩ <;> norm_num

theorem divisors : z₁ ∣ (pell N).2 ∧ z₂ ∣ (pell N).2 := by
  constructor <;> rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)] <;> decide +kernel

theorem inputs : IsInput w₁ ∧ IsInput w₂ := by
  unfold IsInput
  decide +kernel

theorem powers : w₁^N = 1 ∧ w₂^N = y₂ := by
  rw [fast_spec w₁ 20 _ (by decide),fast_spec w₂ 20 _ (by decide)]
  decide +kernel

private theorem order_y₂ : ∀ b, Returns y₂ 1 b ↔ T ∣ b := by
  apply check (c:=1) (b:=0) [2,29,41,1129]
  all_goals decide +kernel

theorem exact_second (a : ℕ) : w₂^(N*a) = 1 ↔ T ∣ a := by
  rw [pow_mul,powers.2,← order_y₂]
  constructor
  · exact fun h => ⟨0, h.trans (pow_zero _).symm⟩
  · rintro ⟨j,h⟩
    exact h.trans (one_pow _)

/-- In the product the first factor forces the shared sign to be positive. -/
theorem exact_pair (a : ℕ) :
    ((w₁^(N*a) = 1 ∧ w₂^(N*a) = 1) ∨
     (w₁^(N*a) = minusOne z₁ ∧ w₂^(N*a) = minusOne z₂)) ↔ T ∣ a := by
  rw [pow_mul w₁,powers.1,one_pow,exact_second]
  exact ⟨fun h => (h.resolve_right fun x =>
    (by decide +kernel : (1 : Point z₁) ≠ minusOne z₁) x.1).2,
    fun h => Or.inl ⟨rfl,h⟩⟩

private theorem split_exp {v : ℕ} (h : (v : ZMod (2*N*T)) = ((1:ℕ) : ZMod (2*N*T))) :
    ∃ e : ℕ, v = 1+2*N*e ∧ T ∣ e := by
  have he := Nat.mod_add_div v (2*N*T)
  rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp h, Nat.mod_eq_of_lt (by decide : 1 < 2*N*T),
    mul_assoc (2*N) T] at he
  exact ⟨_, he.symm, dvd_mul_right _ _⟩

theorem local_halves : ∃ e : ℕ, (pell N).2 = 1+2*N*e ∧ T ∣ e ∧
    w₁^(N*e) = 1 ∧ w₂^(N*e) = 1 := by
  have h : ((pell N).2 : ZMod (2*N*T)) = ((1:ℕ) : ZMod (2*N*T)) := by
    rw [pfast _ _ (by decide)]
    decide +kernel
  obtain ⟨e, he, het⟩ := split_exp h
  exact ⟨e,he,het, by rw [pow_mul w₁,powers.1,one_pow], (exact_second e).mpr het⟩

/-- Reduce a signed power to either divisor, keeping the same sign. -/
private theorem project {q z a : ℕ} (hz : z ∣ q) (h7 : Nat.Coprime 7 z)
    {w : Point z} (hw : IsInput w) (hx : IsInput (input q)) :
    reduce hz ((input q)^a) = w^a := by
  have hu : IsUnit (7:ZMod z) := by
    simpa using (ZMod.isUnit_iff_coprime 7 z).mpr h7
  have he := congrArg (reduce hz) hx
  rw [map_mul] at he
  have hh : reduce hz (input q) * ⟨7,0⟩ = (⟨11,6⟩ : Point z) := by
    simpa only [reduce, MonoidHom.coe_mk, OneHom.coe_mk, map_ofNat, map_zero] using he
  have hs := hh.trans hw.symm
  rw [pmul,pmul] at hs
  rw [map_pow]
  congr 1
  ext
  · exact hu.mul_right_cancel (by simpa using congrArg Point.x hs)
  · exact hu.mul_right_cancel (by simpa using congrArg Point.y hs)

private theorem full_aux {q a : ℕ} (hq : q = (pell N).2)
    (ha : (input q)^(N*a) = 1 ∨ (input q)^(N*a) = minusOne q) : T ∣ a := by
  have h7 : Nat.Coprime 7 q := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hq,← ZMod.val_natCast,pfast _ _ (by decide)]
    decide +kernel
  have d₁ : z₁ ∣ q := by rw [hq]; exact divisors.1
  have d₂ : z₂ ∣ q := by rw [hq]; exact divisors.2
  apply (exact_pair a).mp
  rw [← project d₁ (by decide) inputs.1 (input_spec h7),
      ← project d₂ (by decide) inputs.2 (input_spec h7)]
  rcases ha with ha | ha
  · left
    rw [ha,map_one,map_one]
    exact ⟨rfl,rfl⟩
  · right
    rw [ha]
    simp only [reduce,minusOne,MonoidHom.coe_mk,OneHom.coe_mk,map_neg,map_one,map_zero,
      and_self]

theorem full_period_dvd {a : ℕ} (ha : Signed N a) : T ∣ a :=
  full_aux (q := (pell N).2) rfl ha

theorem long {a : ℕ} (ha : 0 < a) (hs : Signed N a) : 2*N < a := by
  exact lt_of_lt_of_le (by decide : 2*N < T) (Nat.le_of_dvd ha (full_period_dvd hs))

private instance : Fact (Nat.Prime N) := ⟨genuine.2.2.2⟩

private theorem power_data {x : Point q} {b : ℕ} (hb : b < 2^22)
    (h1 : fast ((beta q)^2) 22 N = 1)
    (h2 : (beta q)^2 ≠ 1)
    (hx : fast x 22 T = fast ((beta q)^2) 22 b) :
    orderOf ((beta q)^2) = N ∧ x^T = ((beta q)^2)^b := by
  rw [← fast_spec _ _ _ (by decide)] at h1
  rw [← fast_spec _ _ _ (by decide), ← fast_spec _ _ _ hb] at hx
  exact ⟨orderOf_eq_prime h1 h2,hx⟩

theorem incompatible :
    (orderOf ((beta z₁)^2) = N ∧ w₁^T = ((beta z₁)^2)^240993) ∧
    (orderOf ((beta z₂)^2) = N ∧ w₂^T = ((beta z₂)^2)^767893) := by
  constructor <;> apply power_data <;> decide +kernel

theorem common_hit {q a j : ℕ} (hq : q = (pell N).2)
    (hit : (input q)^a = (beta q)^j) : N ∣ a ∧ N ∣ j := by
  have h7 : Nat.Coprime 7 q := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hq,← ZMod.val_natCast,pfast _ _ (by decide)]
    decide +kernel
  have h₁ := power_congruence N 1342381 (by decide) incompatible.1
    (transfer_power (show z₁ ∣ q by rw [hq]; exact divisors.1) (by decide)
      (input_spec h7) inputs.1 j hit)
  have h₂ := power_congruence N 1342381 (by decide) incompatible.2
    (transfer_power (show z₂ ∣ q by rw [hq]; exact divisors.2) (by decide)
      (input_spec h7) inputs.2 j hit)
  have hz : (a : ZMod N) = 0 := by
    have hh := h₁.trans h₂.symm
    by_contra hn
    exact (by decide +kernel : ((240993 : ℕ) : ZMod N) ≠ (767893 : ℕ))
      (mul_right_cancel₀ hn hh)
  rw [hz,mul_zero,eq_comm] at h₁
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hz,
    (ZMod.natCast_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp h₁).resolve_left (by decide +kernel))⟩

/-- The full returns are exactly N times the full signed returns. -/
theorem every_return {q : ℕ} (hq : q = (pell N).2) (a : ℕ) :
    Returns (input q) (beta q) a ↔ ∃ b, a = N*b ∧ Signed N b :=
  returns_of_hits (by decide) hq (fun hit => common_hit hq hit) a

#print axioms incompatible
#print axioms common_hit
#print axioms every_return
#print axioms genuine
#print axioms divisors
#print axioms inputs
#print axioms exact_pair
#print axioms local_halves
#print axioms full_period_dvd
#print axioms long

end Long986719

namespace AllLong75

/-- For every candidate time the scalar difference is a unit on the
    entire modulus. Thus no nontrivial divisor can return at that time. -/
def AllLong (n : ℕ) : Prop :=
  let q := (pell n).2
  ∀ a : ℕ, 0 < a → a ≤ n →
    Nat.Coprime (((input q)^(2*n*a)).x - 1).val q

private def checkAll (u : Point q) : ℕ → Bool
  | 0 => true
  | j+1 => (Nat.gcd ((fast u 8 (j+1)).x - 1).val q == 1) && checkAll u j

private theorem check_spec {u : Point q} {n : ℕ} (hs : n < 256) (h : checkAll u n = true)
    {a : ℕ} (ha : 0 < a) (han : a ≤ n) :
    Nat.Coprime ((u^a).x-1).val q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkAll, Bool.and_eq_true, beq_iff_eq] at h
    by_cases he : a = n+1
    · subst a
      rw [fast_spec u 8 _ hs]
      exact h.1
    · exact ih (by omega) h.2 (by omega)

private theorem checked {n q : ℕ} (he : (pell n).2 = q)
    (hs : n < 256)
    (h : checkAll (fast (input q) 10 (2*n)) n = true) : AllLong n := by
  rw [← fast_spec _ _ _ (by omega)] at h
  dsimp only [AllLong]
  rw [he]
  intro a ha han
  rw [pow_mul]
  exact check_spec hs h ha han

abbrev q149 : ℕ := 381972521736954360807550714635777476454240588766742460749
abbrev q151 : ℕ := 2226299006599368502957517317696274347946491584213957664249

theorem both_long : AllLong 149 ∧ AllLong 151 := by
  constructor
  · exact checked (q:=q149) (by decide +kernel) (by decide) (by decide +kernel)
  · exact checked (q:=q151) (by decide +kernel) (by decide) (by decide +kernel)

theorem genuine : Genuine 75 := by
  exact ⟨by decide, ⟨37,rfl⟩,by decide,by decide⟩

theorem both_fail :
    (input q149)^((q149+1)/2) ≠ 1 ∧ (input q151)^((q151-1)/2) ≠ 1 := by
  rw [fast_spec _ 192 _ (by decide),fast_spec (input q151) 192 _ (by decide)]
  decide +kernel

abbrev z₁ : ℕ := 105097
abbrev z₂ : ℕ := 948281
def w₁ : Point z₁ := ⟨60057,90084⟩
def w₂ : Point z₂ := ⟨270939,406407⟩

private instance : Fact (Nat.Prime 151) := ⟨by decide⟩

private theorem powers {x : Point q} {b : ℕ} (hb : b < 2^17)
    (h1 : fast ((beta q)^2) 17 151 = 1)
    (h2 : (beta q)^2 ≠ 1)
    (hx : fast x 17 109272 = fast ((beta q)^2) 17 b) :
    orderOf ((beta q)^2) = 151 ∧ x^109272 = ((beta q)^2)^b := by
  rw [← fast_spec _ _ _ (by decide)] at h1
  rw [← fast_spec _ _ _ (by decide), ← fast_spec _ _ _ hb] at hx
  exact ⟨orderOf_eq_prime h1 h2,hx⟩

theorem incompatible :
    (orderOf ((beta z₁)^2) = 151 ∧ w₁^109272 = ((beta z₁)^2)^45) ∧
    (orderOf ((beta z₂)^2) = 151 ∧ w₂^109272 = ((beta z₂)^2)^54) := by
  constructor <;> apply powers <;> decide +kernel

theorem common_hit {a j : ℕ} (hit : (input q151)^a = (beta q151)^j) :
    151 ∣ a ∧ 151 ∣ j := by
  have h7 : Nat.Coprime 7 q151 := by decide +kernel
  have h₁ := power_congruence 151 54636 (by decide) incompatible.1
    (transfer_power (by decide +kernel : z₁ ∣ q151) (by decide)
      (input_spec h7) (by unfold IsInput; decide +kernel : IsInput w₁) j hit)
  have h₂ := power_congruence 151 54636 (by decide) incompatible.2
    (transfer_power (by decide +kernel : z₂ ∣ q151) (by decide)
      (input_spec h7) (by unfold IsInput; decide +kernel : IsInput w₂) j hit)
  have hz : (a : ZMod 151) = 0 := by
    have hh := h₁.trans h₂.symm
    by_contra hn
    exact (by decide +kernel : ((45 : ℕ) : ZMod 151) ≠ (54 : ℕ))
      (mul_right_cancel₀ hn hh)
  rw [hz,mul_zero,eq_comm] at h₁
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hz,
    (ZMod.natCast_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp h₁).resolve_left (by decide +kernel))⟩

theorem every_return (a : ℕ) :
    Returns (input q151) (beta q151) a ↔ ∃ b, a = 151*b ∧ Signed 151 b :=
  returns_of_hits (by decide) (by decide +kernel) (fun hit => common_hit hit) a

#print axioms genuine
#print axioms both_long
#print axioms both_fail
#print axioms every_return

end AllLong75

namespace Long231

/-- A local certificate does two jobs. It constrains every signed
    return, and fixes a linear equation on every full hit. -/
private def Test (n R r h : ℕ) : Prop :=
  (∀ a, Signed n a → r ∣ a) ∧
  (∀ {q a j : ℕ}, q = (pell n).2 → (input q)^a = (beta q)^j →
    (h : ZMod n)*a = R*(j : ZMod n))

private theorem test {n R r h z : ℕ} [Fact n.Prime] (w : Point z)
    (hn : 2*n < 2^10) (hR : 2*R < 2^26) (hh : h < 2^10)
    (hd : z ∣ (pell n).2) (h7 : Nat.Coprime 7 z) (hQ : Nat.Coprime 7 (pell n).2)
    (hw : IsInput w)
    (he : ∀ a, Returns (fast w 10 (2*n)) 1 a ↔ r ∣ a)
    (hb : fast ((beta z)^2) 10 n = 1) (hb' : (beta z)^2 ≠ 1)
    (hp : fast w 26 (2*R) = fast ((beta z)^2) 10 h) :
    Test n R r h := by
  rw [← fast_spec _ _ _ hn] at he
  rw [← fast_spec _ _ _ (by omega)] at hb
  rw [← fast_spec _ _ _ hR, ← fast_spec _ _ _ hh] at hp
  constructor
  · intro a ha
    apply (he a).mp
    refine ⟨0, ?_⟩
    rw [pow_zero, ← pow_mul, mul_assoc, Nat.mul_comm 2, pow_mul,
        ← Long986719.project hd h7 hw (input_spec hQ)]
    dsimp only [Signed] at ha
    rcases ha with ha|ha
    · rw [ha, map_one, one_pow]
    · rw [ha, ← map_pow]
      have hm (Q : ℕ) : (minusOne Q)^2 = 1 := by
        rw [pow_two,pmul]
        change Point.mk ((-1:ZMod Q)*(-1)+2*0*0) (-1*0+0*(-1)) = Point.mk 1 0
        simp
      rw [hm, map_one]
  · intro Q a j hq hit
    subst Q
    exact power_congruence n R (Fact.out : n.Prime).pos
      ⟨orderOf_eq_prime hb hb',hp⟩ (transfer_power hd h7 (input_spec hQ) hw j hit)

def LongRatio (n R : ℕ) : Prop :=
  n^2 < R ∧ (∀ a, Signed n a → R ∣ a) ∧
  (∀ {q : ℕ}, q = (pell n).2 → ∀ a,
      Returns (input q) (beta q) a ↔ ∃ b, a = n*b ∧ Signed n b)

private theorem combine {n R r t h k : ℕ} [Fact n.Prime]
    (u : Test n R r h) (v : Test n R t k)
    (ho : Odd n) (hl : n^2 < R) (he : Nat.lcm r t = R)
    (hne : (h : ZMod n) ≠ k) (hn : (R : ZMod n) ≠ 0) : LongRatio n R := by
  refine ⟨hl, fun a ha => he ▸ Nat.lcm_dvd (u.1 a ha) (v.1 a ha), ?_⟩
  intro Q hq a
  apply returns_of_hits ho hq
  intro b j hit
  have h₁ := u.2 hq hit
  have h₂ := v.2 hq hit
  have hz : (b : ZMod n) = 0 := by
    by_contra hw
    exact hne (mul_right_cancel₀ hw (h₁.trans h₂.symm))
  rw [hz,mul_zero,eq_comm] at h₁
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hz,
    (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp h₁).resolve_left hn)⟩

private instance : Fact (Nat.Prime 461) := ⟨by decide⟩
private instance : Fact (Nat.Prime 463) := ⟨by decide⟩

private theorem at14753 : Test 461 23147352 8 418 := by
  apply test (⟨12647,4216⟩ : Point 14753) (by decide) (by decide) (by decide)
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel
  · decide +kernel
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,← ZMod.val_natCast,pfast _ _ (by decide)]
    decide +kernel
  · unfold IsInput
    decide +kernel
  · apply check (c:=1) (b:=0) [2,2,2]
    all_goals decide +kernel
  all_goals decide +kernel

private theorem at2667732317 : Test 461 23147352 2893419 277 := by
  apply test (⟨762209235,1143313851⟩ : Point 2667732317) (by decide) (by decide) (by decide)
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel
  · decide +kernel
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,← ZMod.val_natCast,pfast _ _ (by decide)]
    decide +kernel
  · unfold IsInput
    decide +kernel
  · apply check (c:=1) (b:=0) [3,3,59,5449]
    all_goals decide +kernel
  all_goals decide +kernel

private theorem at85193 : Test 463 368460 92 114 := by
  apply test (⟨12172,60853⟩ : Point 85193) (by decide) (by decide) (by decide)
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel
  · decide +kernel
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,← ZMod.val_natCast,pfast _ _ (by decide)]
    decide +kernel
  · unfold IsInput
    decide +kernel
  · apply check (c:=1) (b:=0) [2,2,23]
    all_goals decide +kernel
  all_goals decide +kernel

private theorem at18543149 : Test 463 368460 4005 298 := by
  apply test (⟨13245108,10596086⟩ : Point 18543149) (by decide) (by decide) (by decide)
  · rw [← ZMod.natCast_eq_zero_iff, pfast _ _ (by decide)]
    decide +kernel
  · decide +kernel
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,← ZMod.val_natCast,pfast _ _ (by decide)]
    decide +kernel
  · unfold IsInput
    decide +kernel
  · apply check (c:=1) (b:=0) [3,3,5,89]
    all_goals decide +kernel
  all_goals decide +kernel

/-- Both periods exceed the square of the index. Both ratios are large. -/
theorem pair : Genuine 231 ∧ LongRatio 461 23147352 ∧ LongRatio 463 368460 := by
  refine ⟨⟨by decide, ⟨115,rfl⟩, by decide, by decide⟩, ?_, ?_⟩
  · apply combine at14753 at2667732317 <;> decide +kernel
  · apply combine at85193 at18543149 <;> decide +kernel

/-- Neither half exponent can give even a signed return. -/
theorem halves :
    (∀ e, (pell 461).2 + 1 = 2*461*e → ¬ Signed 461 e) ∧
    (∀ e, (pell 463).2 = 1 + 2*463*e → ¬ Signed 463 e) := by
  constructor
  · intro e he h
    have hd : 2*461*23147352 ∣ (pell 461).2+1 := by
      rw [he]
      exact Nat.mul_dvd_mul_left _ (pair.2.1.2.1 e h)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
        pfast _ _ (by decide)] at hd
    exact (by decide +kernel : ¬ _) hd
  · intro e he h
    have hd : 2*463*368460 ∣ 2*463*e :=
      Nat.mul_dvd_mul_left _ (pair.2.2.2.1 e h)
    have hc : ((pell 463).2 : ZMod (2*463*368460)) = 1 := by
      rw [he, Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero]
    rw [pfast _ _ (by decide)] at hc
    exact (by decide +kernel : ¬ _) hc

#print axioms halves
#print axioms pair

end Long231

end ShortPeriod

end LeftToSolveLab.ConcreteReturns
