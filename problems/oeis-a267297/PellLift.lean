import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/- A norm-one 2n-th root over a prime Pell modulus has a distinguished
   representative on the integer Pell conic. -/
namespace LeftToSolveLab.PellLift

def coeff : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => ((coeff n).1 + 2*(coeff n).2, (coeff n).1 + (coeff n).2)

abbrev A (n : ℕ) := (coeff n).1
abbrev P (n : ℕ) := (coeff n).2

private theorem bounds (n : ℕ) :
    0 < A n ∧ 0 ≤ P n ∧ A n % 2 = 1 ∧ P n % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < A n + 2*P n ∧ 0 ≤ A n + P n ∧ (A n + 2*P n) % 2 = 1 ∧
      (A n + P n) % 2 = ((n+1 : ℕ) : ℤ) % 2
    omega

private theorem gap (n : ℕ) : (A n)^2-2*(P n)^2 = (-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (A n + 2*P n)^2-2*(A n+P n)^2 = _
    rw [pow_succ]
    linear_combination -ih

private theorem monoP : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro n
  change P n < A n + P n
  have := bounds n
  omega

variable {K : Type*} [Field K]

private theorem expansion {s : K} (hs : s^2 = 2) (n : ℕ) :
    (1+s)^n = (A n : K) + (P n : K)*s := by
  induction n with
  | zero => simp [A,P,coeff]
  | succ n ih =>
    rw [pow_succ, ih]
    change _ = ((A n + 2*P n : ℤ) : K) + ((A n + P n : ℤ) : K)*s
    push_cast
    linear_combination (P n : K)*hs

private theorem lift_unique {q : ℕ} [CharP K q] (ho : q % 2 = 1)
    {u v : ℤ} (hu : -(q:ℤ) < u ∧ u < q) (hv : -(q:ℤ) < v ∧ v < q)
    (hp : u % 2 = v % 2) (he : (u : K) = (v : K)) : u = v := by
  obtain ⟨b,hb⟩ := (CharP.intCast_eq_zero_iff K q (u-v)).mp (by rw [Int.cast_sub, he, sub_self])
  have hlo : -2 < b := by
    by_contra! h
    nlinarith
  have hhi : b < 2 := by
    by_contra! h
    nlinarith
  interval_cases b <;> simp at hb <;> omega

private theorem lift_square {q : ℕ} [CharP K q] (ho : q % 2 = 1)
    {u v : ℤ} (hu : -(q:ℤ) < u ∧ u < q) (hv : -(q:ℤ) < v ∧ v < q)
    (hp : u % 2 = v % 2) (he : (u : K)^2 = (v : K)^2) : u^2 = v^2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [lift_unique ho hu hv hp h]
  · rw [← Int.cast_neg] at h
    have := lift_unique ho hu (v := -v) (by omega) (by omega) h
    rw [this, neg_sq]

private theorem shorter {n : ℕ} (hn : n.Prime) (ho : Odd n) {s w : K}
    (hs : s^2 = 2) (h2 : (2:K) ≠ 0) (hu : ((1+s)^2)^n = -1)
    (hw : w^(2*n) = 1) :
    ∃ j : ℕ, 2*j < n ∧ (w^2 = ((1+s)^(2*j))^2 ∨ w^2 = ((1-s)^(2*j))^2) := by
  let d := -((1+s)^2)
  have hd : d^n = 1 := by rw [show d = -((1+s)^2) from rfl, ho.neg_pow, hu, neg_neg]
  have dne : d ≠ 1 := by
    intro he
    dsimp [d] at he
    have : (2:K)*(s+2) = 0 := by linear_combination -he - hs
    have h := (mul_eq_zero.mp this).resolve_left h2
    apply h2
    linear_combination hs - (s-2)*h
  have hprim : IsPrimitiveRoot d n := by
    have hh : orderOf d = n :=
      ((Nat.dvd_prime hn).mp (orderOf_dvd_of_pow_eq_one hd)).resolve_left
        (fun h => dne (orderOf_eq_one_iff.mp h))
    exact hh ▸ IsPrimitiveRoot.orderOf d
  let _ : NeZero n := ⟨hn.ne_zero⟩
  have hprim2 := hprim.pow_of_coprime 2 (Nat.coprime_two_right.mpr ho).symm
  rw [pow_mul] at hw
  obtain ⟨i,hi,h⟩ := hprim2.eq_pow_of_pow_eq_one hw
  have hiw : w^2 = ((1+s)^(2*i))^2 := by
    rw [← h, show d^2 = ((1+s)^2)^2 from neg_sq _, pow_mul (1+s) 2 i,
        ← pow_mul, ← pow_mul ((1+s)^2) i 2, Nat.mul_comm 2 i]
  by_cases ht : 2*i < n
  · exact ⟨i,ht,Or.inl hiw⟩
  refine ⟨n-i,by obtain ⟨m,hm⟩ := ho; omega,Or.inr ?_⟩
  have hv : (1+s)*(1-s) = -1 := by linear_combination -hs
  have ha : ((1+s)^2)^i = -(((1-s)^2)^(n-i)) := by
    calc
      _ = ((1+s)^2)^i * (((1+s)^2)*((1-s)^2))^(n-i) := by
        rw [← mul_pow,hv]; norm_num
      _ = _ := by rw [mul_pow,← mul_assoc,← pow_add, Nat.add_sub_of_le hi.le,hu,neg_one_mul]
  rw [hiw, pow_mul, ha, neg_sq, pow_mul]

/-- q is the Pell number P n. Work in a field of characteristic q with a
    square root s of 2. Any norm-one 2n-th root, represented by an odd X
    in [-q,q) and even Y in (-q,q), satisfies the integer equation exactly. -/
theorem exact_lift {q n : ℕ} [CharP K q] (hq : q.Prime) (hQ : P n = (q:ℤ))
    (hn : n.Prime) (ho : Odd n) {s : K} (hs : s^2 = 2) {X Y : ℤ}
    (hx : -(q:ℤ) ≤ X ∧ X < q) (hy : -(q:ℤ) < Y ∧ Y < q)
    (hxo : X % 2 = 1) (hye : Y % 2 = 0)
    (hnorm : (X:K)^2 - 2*(Y:K)^2 = 1)
    (hroot : ((X:K) + (Y:K)*s)^(2*n) = 1) : X^2-2*Y^2 = 1 := by
  have hb := bounds n
  have hodd : q % 2 = 1 := by obtain ⟨m,hm⟩ := ho; omega
  have h2 : (2:K) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff K q 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hq.two_le
    omega
  have hX : -(q:ℤ) < X ∧ X < q := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,hx.2⟩
    intro he
    have hz : (X:K) = 0 := by
      rw [← he, Int.cast_neg, (CharP.intCast_eq_zero_iff K q _).mpr (dvd_refl _),neg_zero]
    have hsq : ((Y:K)*s)^2 = -1 := by
      rw [hz] at hnorm
      rw [mul_pow,hs]
      linear_combination -hnorm
    rw [hz,zero_add,pow_mul,hsq,ho.neg_one_pow] at hroot
    apply h2
    linear_combination -hroot
  have hu : ((1+s)^2)^n = -1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,expansion hs]
    have h := gap n
    rw [ho.neg_one_pow] at h
    have he := congrArg (fun a : ℤ => (a:K)) h
    have hz : (P n : K) = 0 := (CharP.intCast_eq_zero_iff K q _).mpr (hQ ▸ dvd_refl _)
    push_cast at he
    simpa [hz] using he
  obtain ⟨j,hj,hj'⟩ := shorter hn ho hs h2 hu hroot
  have hg := gap (2*j)
  rw [Even.neg_one_pow (show Even (2*j) from ⟨j,by omega⟩)] at hg
  have hcast := congrArg (fun a : ℤ => (a:K)) hg
  push_cast at hcast
  let w := (X:K) + (Y:K)*s
  have hw : w * ((X:K) - (Y:K)*s) = 1 := by
    dsimp [w]
    linear_combination hnorm - (Y:K)^2*hs
  have hpn : ((A (2*j):K) + (P (2*j):K)*s)*((A (2*j):K) - (P (2*j):K)*s) = 1 := by
    linear_combination hcast - (P (2*j):K)^2*hs
  have hpair : ∃ b : K, w^2 = ((A (2*j):K)+b)^2 ∧
      ((A (2*j):K)+b)*((A (2*j):K)-b) = 1 := by
    rcases hj' with h|h
    · rw [expansion hs] at h
      exact ⟨_,h,hpn⟩
    · rw [sub_eq_add_neg,expansion (show (-s)^2 = 2 by rw [neg_sq,hs])] at h
      refine ⟨(P (2*j):K)*(-s),h,?_⟩
      rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
      exact hpn
  obtain ⟨b,he,hv⟩ := hpair
  have hxx : (X:K)^2 = (A (2*j):K)^2 := by
    have hw0 := left_ne_zero_of_mul_eq_one hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · have ha : (X:K) - (Y:K)*s = (A (2*j):K)-b := by
        apply mul_left_cancel₀ hw0
        rw [hw,h,hv]
      dsimp [w] at h
      have hh : (X:K) = A (2*j) := by apply mul_left_cancel₀ h2; linear_combination h + ha
      rw [hh]
    · have ha : (X:K) - (Y:K)*s = -((A (2*j):K)-b) := by
        apply mul_left_cancel₀ hw0
        rw [hw,h,neg_mul_neg,hv]
      dsimp [w] at h
      have hh : (X:K) = -(A (2*j):K) := by apply mul_left_cancel₀ h2; linear_combination h + ha
      rw [hh,neg_sq]
  have hyy : (Y:K)^2 = (P (2*j):K)^2 := by
    apply mul_left_cancel₀ h2
    linear_combination hxx - hnorm + hcast
  have hsmall := monoP.monotone (show 2*j+1 ≤ n by omega)
  change A (2*j)+P (2*j) ≤ P n at hsmall
  have hbj := bounds (2*j)
  have hjp := monoP hj
  have ha : A (2*j) < (q:ℤ) := by
    by_cases hj0 : j = 0
    · subst j
      have : A (2*0) = 1 := by decide
      have := hq.two_le
      omega
    have hpos := monoP (show 0 < 2*j by omega)
    have : P 0 = 0 := by decide
    omega
  rw [lift_square hodd hX (v:=A (2*j)) (by omega) (by omega) hxx,
      lift_square hodd hy (v:=P (2*j)) (by omega) (by omega) hyy]
  exact hg

section Power

variable {q : ℕ} [Fact q.Prime] [CharP K q] [Algebra (ZMod q) K]

omit [CharP K q] in
private theorem cast_fixed (a : ℤ) : (a:K)^q = a := by
  have h := congrArg (algebraMap (ZMod q) K) (ZMod.pow_card (a:ZMod q))
  simpa only [map_pow,map_intCast] using h

omit [CharP K q] in
private theorem frobenius {s : K} (hs : s^2 = 2) (h8 : q%8=1 ∨ q%8=5) :
    (q%8=1 → s^q = s) ∧ (q%8=5 → s^q = -s) := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have hq := (Fact.out : q.Prime).two_le
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp he)
    omega
  let f := algebraMap (ZMod q) K
  have heq : s^q = f ((2 : ZMod q)^(q/2))*s := by
    conv_lhs => rw [show q = 2*(q/2)+1 by omega, pow_succ, pow_mul, hs]
    rw [map_pow,map_ofNat]
  have hz := (ZMod.euler_criterion q h2).symm.trans
    (ZMod.exists_sq_eq_two_iff (p:=q) (by omega))
  constructor
  · intro h
    rw [heq,hz.mpr (.inl h),map_one,one_mul]
  · intro h
    have hm := (ZMod.pow_div_two_eq_neg_one_or_one q h2).resolve_left
      (fun hpos => by have := hz.mp hpos; omega)
    rw [heq,hm,map_neg,map_one,neg_one_mul]

/-- The two evaluations are the modular power calculation at s and -s.
    In the split case both are needed, since evaluation at s alone forgets
    one coordinate. The input u + v*s may be any norm-one element. -/
theorem lift_of_power {n e : ℕ} (hQ : P n = (q:ℤ)) (hn : n.Prime) (ho : Odd n)
    (he : (q%8=1 ∧ e*(2*n)+1=q) ∨ (q%8=5 ∧ e*(2*n)=q+1))
    {s : K} (hs : s^2 = 2) {u v X Y : ℤ}
    (hin : (u:K)^2 - 2*(v:K)^2 = 1)
    (hx : -(q:ℤ) ≤ X ∧ X < q) (hy : -(q:ℤ) < Y ∧ Y < q)
    (hxo : X % 2 = 1) (hye : Y % 2 = 0)
    (hplus : (X:K) + (Y:K)*s = ((u:K)+(v:K)*s)^e)
    (hminus : (X:K) - (Y:K)*s = ((u:K)-(v:K)*s)^e) :
    X^2 - 2*Y^2 = 1 := by
  have huv : ((u:K)+(v:K)*s)*((u:K)-(v:K)*s) = 1 := by
    linear_combination hin - (v:K)^2*hs
  have hf := frobenius (q:=q) hs (he.imp And.left And.left)
  apply exact_lift (Fact.out : q.Prime) hQ hn ho hs hx hy hxo hye
  · have h : ((X:K)+(Y:K)*s)*((X:K)-(Y:K)*s) = 1 := by
      rw [hplus,hminus,← mul_pow,huv,one_pow]
    linear_combination h + (Y:K)^2*hs
  · rw [hplus, ← pow_mul]
    rcases he with ⟨h1,hm⟩|⟨h5,hm⟩
    · apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one huv)
      rw [← pow_succ,hm,add_pow_char,mul_pow,cast_fixed (q:=q),cast_fixed (q:=q),
          hf.1 h1,one_mul]
    · rw [hm,pow_succ,add_pow_char,mul_pow,cast_fixed (q:=q),cast_fixed (q:=q),
          hf.2 h5,mul_neg,← sub_eq_add_neg,mul_comm,huv]

end Power

#print axioms exact_lift
#print axioms lift_of_power

end LeftToSolveLab.PellLift
