import Mathlib

/-! A normalized Chebyshev polynomial detects powers in both Pell tori. -/
namespace LeftToSolveLab.A267297.PellTrace

open Polynomial.Chebyshev

/-- The normalized Chebyshev polynomial C_m has C_0 = 2, C_1 = X and
C_(m+2) = X C_(m+1) - C_m. -/
def HasRoot (q m : ℕ) : Prop :=
  ∃ t : ZMod q, (C (ZMod q) m).eval t = -6

/-- The sign is determined by whether 2 is a square modulo q. -/
def Shape (q m n : ℕ) : Prop :=
  (q % 8 = 1 ∧ m*n+1 = q) ∨ (q % 8 = 5 ∧ m*n = q+1)

section Field

variable {K : Type*} [Field K]

private theorem eval_trace (y : K) (hy : y ≠ 0) (m : ℕ) :
    (C K m).eval (y+y⁻¹) = y^m + (y^m)⁻¹ := by
  induction m using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp
  | more m ih ih' =>
    rw [Nat.cast_add, Nat.cast_ofNat, C_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      ← Nat.cast_one (R := ℤ), ← Nat.cast_add, ih', ih]
    rw [pow_succ, pow_succ]
    field_simp
    ring

private theorem trace_eq {y d : K} (hy : y ≠ 0) (hd : d ≠ 0)
    (h : y+y⁻¹ = d+d⁻¹) : y = d ∨ y = d⁻¹ := by
  have he : (y-d)*(y-d⁻¹) = 0 := by
    linear_combination y*h - mul_inv_cancel₀ hy + mul_inv_cancel₀ hd
  simpa only [mul_eq_zero, sub_eq_zero] using he

private theorem lift_trace [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (t : K) :
    ∃ y : K, y ≠ 0 ∧ y+y⁻¹ = t := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (show 0 < 2 by decide)
  have h : ((t+u)/2)*((t-u)/2) = 1 := by
    field_simp
    linear_combination -hu
  exact ⟨_, left_ne_zero_of_mul_eq_one h, by rw [inv_eq_of_mul_eq_one_right h]; field_simp; ring⟩

variable {q : ℕ} [Fact q.Prime] [Algebra (ZMod q) K] [CharP K q]

private theorem fixed_iff (x : K) :
    x^q = x ↔ ∃ t : ZMod q, algebraMap (ZMod q) K t = x := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (mem_bot_iff_intCast q K).mp ((Subfield.mem_bot_iff_pow_eq_self K q).mpr h)
    exact ⟨z, by simpa only [map_intCast] using hz⟩
  · rintro ⟨t,rfl⟩
    rw [← map_pow, ZMod.pow_card]

private theorem root_iff_lift [IsAlgClosed K] {d : K} (hd : d ≠ 0)
    (ht : d+d⁻¹ = -6) (h2 : (2 : K) ≠ 0) (m : ℕ) :
    HasRoot q m ↔ ∃ y : K, y ≠ 0 ∧ y^m = d ∧ (y^q = y ∨ y^q = y⁻¹) := by
  let f := algebraMap (ZMod q) K
  have hmap (t : ZMod q) : (C K m).eval (f t) = f ((C (ZMod q) m).eval t) := by
    rw [← Polynomial.eval_map_apply, map_C]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨y, hy, he⟩ := lift_trace h2 (f t)
    have hv : y^m + (y^m)⁻¹ = d+d⁻¹ := by
      rw [← eval_trace y hy, he, hmap, h, ht, map_neg, map_ofNat]
    have hf : y^q = y ∨ y^q = y⁻¹ := by
      apply trace_eq (pow_ne_zero _ hy) hy
      rw [← inv_pow, ← add_pow_char, he, ← map_pow, ZMod.pow_card]
    rcases trace_eq (pow_ne_zero _ hy) hd hv with eq | eq
    · exact ⟨y,hy,eq,hf⟩
    · refine ⟨y⁻¹,inv_ne_zero hy, by rw [inv_pow,eq,inv_inv], ?_⟩
      rw [inv_pow]
      exact hf.imp (congrArg Inv.inv) (congrArg Inv.inv)
  · rintro ⟨y,hy,he,hf⟩
    have hfix : (y+y⁻¹)^q = y+y⁻¹ := by
      rw [add_pow_char, inv_pow]
      rcases hf with hf | hf
      · rw [hf]
      · rw [hf, inv_inv, add_comm]
    obtain ⟨t,ht'⟩ := (fixed_iff (q:=q) _).mp hfix
    refine ⟨t, f.injective ?_⟩
    change f t = _ at ht'
    rw [← hmap, ht', eval_trace y hy, he, ht, map_neg, map_ofNat]

omit [Fact q.Prime] [Algebra (ZMod q) K] [CharP K q] in
private theorem lift_iff_power [IsAlgClosed K] {d : K} (hd : d ≠ 0)
    (hne : d ≠ d⁻¹) {m n : ℕ} (hm : 0 < m)
    (shape : (m*n+1 = q ∧ d^q = d) ∨ (m*n = q+1 ∧ d^q = d⁻¹)) :
    (∃ y : K, y ≠ 0 ∧ y^m = d ∧ (y^q = y ∨ y^q = y⁻¹)) ↔ d^n = 1 := by
  constructor
  · rintro ⟨y,hy,he,hf⟩
    have hp : (y^q)^m = d^q := by rw [← pow_mul, Nat.mul_comm, pow_mul, he]
    rw [← he, ← pow_mul]
    rcases shape with ⟨hq,hdq⟩ | ⟨hq,hdq⟩
    · have h : y^q = y := hf.resolve_right (by
        intro hi
        rw [hi,inv_pow,he,hdq] at hp
        exact hne hp.symm)
      exact mul_right_cancel₀ hy (by rw [← pow_succ, hq, h, one_mul])
    · have h : y^q = y⁻¹ := hf.resolve_left (by
        intro hi
        rw [hi,he,hdq] at hp
        exact hne hp)
      rw [hq,pow_succ,h,inv_mul_cancel₀ hy]
  · intro h
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq d hm
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hy
      exact hd hy.symm
    have he : y^(m*n) = 1 := by rw [pow_mul,hy,h]
    refine ⟨y,hy0,hy,?_⟩
    rcases shape with ⟨hq,_⟩ | ⟨hq,_⟩
    · left
      rw [← hq,pow_succ,he,one_mul]
    · right
      rw [hq,pow_succ] at he
      exact eq_inv_of_mul_eq_one_left he

omit [CharP K q] in
private theorem sqrt_frobenius {w : K} (hw : w^2 = 2) (hq : q % 8 = 1 ∨ q % 8 = 5) :
    (q % 8 = 1 → w^q = w) ∧ (q % 8 = 5 → w^q = -w) := by
  have hq2 := (Fact.out : q.Prime).two_le
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp he)
    omega
  let f := algebraMap (ZMod q) K
  have heq : w^q = f ((2 : ZMod q)^(q/2))*w := by
    conv_lhs => rw [show q = 2*(q/2)+1 by omega, pow_succ, pow_mul, hw]
    rw [map_pow,map_ofNat]
  have hs := (ZMod.euler_criterion q h2).symm.trans
    (ZMod.exists_sq_eq_two_iff (p:=q) (by omega))
  constructor
  · intro h
    rw [heq,hs.mpr (.inl h),map_one,one_mul]
  · intro h
    have he := (ZMod.pow_div_two_eq_neg_one_or_one q h2).resolve_left
      (fun hpos => by have := hs.mp hpos; omega)
    rw [heq, he, map_neg, map_one, neg_one_mul]

/-- If q = mn±1 has the indicated splitting type, the trace equation
C_m(t) = -6 detects equality of the two conjugate n-th powers.
There is no coprimality restriction on m and n. -/
theorem root_iff [IsAlgClosed K] {m n : ℕ} (h : Shape q m n)
    {w : K} (hw : w^2 = 2) :
    HasRoot q m ↔ (1+w)^n = (1-w)^n := by
  have hq2 := (Fact.out : q.Prime).two_le
  have hr : q % 8 = 1 ∨ q % 8 = 5 := h.imp And.left And.left
  have h2 : (2 : K) ≠ 0 := by
    intro he
    have hq : q ∣ 2 := (CharP.cast_eq_zero_iff K q 2).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hq
    omega
  have hw0 : w ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 2 ≠ 0)] at hw; exact h2 hw.symm
  have hm : 0 < m := by
    by_contra! hzero
    have he : m = 0 := by omega
    rcases h with h|h <;> rw [he,zero_mul] at h <;> omega
  let d := -3-2*w
  have hnorm : d*(-3+2*w) = 1 := by dsimp [d]; linear_combination -4*hw
  have hi : d⁻¹ = -3+2*w := inv_eq_of_mul_eq_one_right hnorm
  have hd := left_ne_zero_of_mul_eq_one hnorm
  have ht : d+d⁻¹ = -6 := by rw [hi]; dsimp [d]; ring
  have hne : d ≠ d⁻¹ := by
    rw [hi]
    intro he
    dsimp [d] at he
    apply mul_ne_zero (mul_ne_zero h2 h2) hw0
    linear_combination -he
  have hf := sqrt_frobenius hw hr
  have hp : d^q = -3-2*w^q := by
    have h3 : (-3 : K)^q = -3 := (fixed_iff (q:=q) _).mpr ⟨-3,by rw [map_neg,map_ofNat]⟩
    have h2q : (2 : K)^q = 2 := (fixed_iff (q:=q) _).mpr ⟨2,by rw [map_ofNat]⟩
    dsimp only [d]
    rw [sub_pow_char, h3, mul_pow, h2q]
  have hrs : (m*n+1 = q ∧ d^q = d) ∨ (m*n = q+1 ∧ d^q = d⁻¹) := by
    rcases h with ⟨hs,he⟩ | ⟨hi',he⟩
    · exact .inl ⟨he, by rw [hp,hf.1 hs]⟩
    · exact .inr ⟨he, by rw [hp,hf.2 hi',hi]; ring⟩
  rw [root_iff_lift hd ht h2, lift_iff_power hd hne hm hrs]
  have hsub : 1-w ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hw
    exact one_ne_zero (α:=K) (by linear_combination -hw)
  have hd' : d = (1+w)/(1-w) := by
    apply (eq_div_iff hsub).mpr
    dsimp [d]
    linear_combination 2*hw
  rw [hd', div_pow, div_eq_one_iff_eq (pow_ne_zero _ hsub)]

end Field
end LeftToSolveLab.A267297.PellTrace
