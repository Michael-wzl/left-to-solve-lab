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

private theorem transfer {x : Point q} {w : Point z} {a : ℕ}
    (h : z ∣ q) (h7 : Nat.Coprime 7 z) (hx : IsInput x) (hw : IsInput w)
    (ha : Returns x (beta q) a) : Returns w (beta z) a := by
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
  obtain ⟨j,hj⟩ := ha
  refine ⟨j,?_⟩
  have he := congrArg (reduce h) hj
  have hb : reduce h (beta q) = beta z := by
    simp only [reduce,beta,MonoidHom.coe_mk,OneHom.coe_mk,map_ofNat]
  rwa [map_pow,map_pow,hz,hb] at he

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

end LeftToSolveLab.ConcreteReturns
