import Mathlib

/-! Frobenius and a cubic criterion for powers of the Pell unit modulo a prime. -/

namespace LeftToSolveLab.A267297.PellMod

abbrev Extension (q : ℕ) := QuadraticAlgebra (ZMod q) 2 0

def sqrtTwo (q : ℕ) : Extension q := ⟨0, 1⟩

theorem sqrtTwo_sq (q : ℕ) : sqrtTwo q ^ 2 = 2 := by
  have h : sqrtTwo q ^ 2 = algebraMap (ZMod q) (Extension q) 2 := by
    ext <;> simp [sqrtTwo, Extension, pow_two, QuadraticAlgebra.algebraMap_eq]
  simpa only [map_ofNat] using h

theorem two_ne_zero {q : ℕ} (hq : q % 8 = 5) : (2 : ZMod q) ≠ 0 := by
  intro hz
  have h := (ZMod.natCast_eq_zero_iff 2 q).mp hz
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  omega

instance {q : ℕ} [Fact q.Prime] : CharP (Extension q) q :=
  charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod q) (a := 2) (b := 0)) q

theorem sqrtTwo_frobenius {q : ℕ} [Fact q.Prime] (h5 : q % 8 = 5) :
    sqrtTwo q ^ q = -sqrtTwo q := by
  have h2 := two_ne_zero h5
  have euler : (2 : ZMod q) ^ (q/2) = -1 := by
    apply (ZMod.pow_div_two_eq_neg_one_or_one q h2).resolve_left
    intro h
    have hs := (ZMod.euler_criterion q h2).mpr h
    have ht := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).mp hs
    omega
  have w2 : sqrtTwo q ^ 2 = algebraMap (ZMod q) (Extension q) 2 := by
    simpa only [map_ofNat] using sqrtTwo_sq q
  apply (congrArg (sqrtTwo q ^ ·) (show q = 2*(q/2)+1 by omega)).trans
  rw [pow_succ, pow_mul, w2, ← map_pow, euler, map_neg, map_one, neg_one_mul]

theorem sqrtTwo_frobenius_split {q : ℕ} [Fact q.Prime] (h1 : q % 8 = 1) :
    sqrtTwo q ^ q = sqrtTwo q := by
  have hq := (Fact.out : q.Prime).two_le
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp he
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have euler := (ZMod.euler_criterion q h2).mp
    ((ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).mpr (Or.inl h1))
  have w2 : sqrtTwo q ^ 2 = algebraMap (ZMod q) (Extension q) 2 := by
    simpa only [map_ofNat] using sqrtTwo_sq q
  apply (congrArg (sqrtTwo q ^ ·) (show q = 2*(q/2)+1 by omega)).trans
  rw [pow_succ, pow_mul, w2, ←map_pow, euler, map_one, one_mul]

/-- A root of T^3+3T-2 supplies a cube root of 1+√2 with norm -1.
The proof clears the scalar denominator T^2+1 before taking powers. -/
theorem cubic_power {p q : ℕ} [Fact q.Prime] (h5 : q % 8 = 5) (hp : 6*p = q+1)
    {t : ZMod q} (ht : t^3+3*t-2 = 0) : (1+sqrtTwo q)^(2*p) = -1 := by
  let C := algebraMap (ZMod q) (Extension q)
  let T := C t
  let D := T^2+1
  let v := 1+sqrtTwo q-T
  let vbar := 1-sqrtTwo q-T
  have hT : T^3+3*T-2 = 0 := by
    simpa only [T, map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] using congrArg C ht
  have hTq : T^q = T := by
    change (C t)^q = C t
    rw [← map_pow, ZMod.pow_card]
  have hD : D = C (t^2+1) := by simp [D, T, C]
  have hDq : D^q = D := by rw [hD, ← map_pow, ZMod.pow_card]
  have hd : t^2+1 ≠ 0 := by
    intro hz
    have he : (2 : ZMod q) * (t-1) = 0 := by linear_combination ht - t*hz
    have h1 : t = 1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (two_ne_zero h5))
    rw [h1] at hz
    exact two_ne_zero h5 (by convert! hz using 1; ring)
  have unitD : IsUnit D := hD ▸ hd.isUnit.map C
  have hf : v^q = vbar := by
    dsimp only [v, vbar]
    rw [sub_pow_char, add_pow_char, one_pow, sqrtTwo_frobenius h5, hTq, sub_eq_add_neg 1]
  have hn : vbar*v = -D^2 := by
    dsimp only [vbar, v, D]
    linear_combination T*hT - sqrtTwo_sq q
  have hsum : v + vbar = T*D := by
    dsimp only [v, vbar, D]
    linear_combination -hT
  have hv2 : v^2 = T*D*v+D^2 := by
    linear_combination v*hsum - hn
  have hv3 : v^3 = D^3*(1+sqrtTwo q) := by
    calc
      v^3 = T*D*v^2+D^2*v := by linear_combination v*hv2
      _ = D^3*(1+sqrtTwo q) := by
        rw [hv2]
        dsimp only [v, D]
        ring
  have hvpow : v^(q+1) = -D^2 := by rw [pow_succ,hf,hn]
  have heq : D^2*(1+sqrtTwo q)^(2*p) = -D^2 := by
    calc
      _ = (D^3*(1+sqrtTwo q))^(2*p) := by
        rw [mul_pow, ← pow_mul, show 3*(2*p) = q+1 by omega, pow_succ D q, hDq, pow_two]
      _ = v^(q+1) := by rw [← hv3, ← pow_mul, show 3*(2*p)=q+1 by omega]
      _ = -D^2 := hvpow
  apply (unitD.pow 2).mul_right_inj.mp
  simpa only [mul_neg_one] using heq

end LeftToSolveLab.A267297.PellMod
