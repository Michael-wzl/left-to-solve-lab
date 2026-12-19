/- Appended after PairResidues.lean. The simultaneous obstruction uses
the two ordinary residue classes in which 31 is a common nonsquare. -/
open OMA.R_oeis_a267297_R1
namespace LeftToSolveLab.A267297

def companion (k : ℕ) : ℕ := (A k).natAbs

private theorem period31 (n : ℕ) : B n % 31 = B (n%30) % 31 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 30
    · rw [Nat.mod_eq_of_lt hn]
    obtain ⟨m,rfl⟩ : ∃ m, n = m+30 := ⟨n-30,by omega⟩
    have he : B (m+30) = A m*B 30 + B m*A 30 := by
      unfold A B
      rw [pow_add,Zsqrtd.im_mul]
    have ha : A 30 = 152139002499 := by decide +kernel
    have hb : B 30 = 107578520350 := by decide +kernel
    have := ih m (by omega)
    rw [he, ha, hb, Nat.add_mod_right]
    omega

private theorem nonsquare31 {n : ℕ} (hn : n%30=11 ∨ n%30=13 ∨ n%30=17 ∨ n%30=19)
    (hp : (pellAt n).Prime) : (31 : ℤ)^(pellAt n / 2) ≡ -1 [ZMOD pellAt n] := by
  have h4 := odd_pell_mod_four (show Odd n from ⟨n/2,by omega⟩)
  have hb : (pellAt n : ℤ) = B n := Int.natAbs_of_nonneg (AB_pos _).2
  have hj : jacobiSym (31 : ℕ) (pellAt n) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 31) h4,
      jacobiSym.mod_left, hb]
    change jacobiSym (B n % 31) 31 = -1
    rw [period31 n]
    rcases hn with h|h|h|h <;> rw [h]
    · rw [show B 11 % 31 = 6 by decide +kernel]; norm_num
    · rw [show B 13 % 31 = 12 by decide +kernel]; norm_num
    · rw [show B 17 % 31 = 12 by decide +kernel]; norm_num
    · rw [show B 19 % 31 = 6 by decide +kernel]; norm_num
  let _ : Fact (pellAt n).Prime := ⟨hp⟩
  have he := legendreSym.eq_pow (pellAt n) (31 : ℕ)
  rw [jacobiSym.legendreSym.to_jacobiSym, hj] at he
  rw [← ZMod.intCast_eq_intCast_iff]
  norm_num at he ⊢
  exact he.symm

-- The two roots of -1, s and w, have product -1 on u and +1 on v.
private theorem impose_signs {u v i j a : ℕ} {s w : ℤ} (hc : u.Coprime v)
    (hu : (u : ℤ) = s-w) (hv : (v : ℤ) = s+w) (hg : s^2-2*w^2=1)
    (hi : u/2=2*a*i) (hj : v/2=2*a*j) (hs : (-1:ℤ)^j = -((-1:ℤ)^i))
    (eu : (31 : ℤ)^(u/2) ≡ -1 [ZMOD u]) (ev : (31 : ℤ)^(v/2) ≡ -1 [ZMOD v]) :
    (31 : ℤ)^(2*a*i*j) ≡ (-1:ℤ)^i*(s*w) [ZMOD u*v] := by
  have hc' : (u : ℤ).natAbs.Coprime (v : ℤ).natAbs := by simpa using hc
  apply (Int.modEq_and_modEq_iff_modEq_mul hc').mp
  constructor
  · rw [← hi, pow_mul]
    apply (eu.pow j).trans
    rw [hs, Int.modEq_iff_dvd, hu]
    refine ⟨(-1:ℤ)^i*(s+2*w),?_⟩
    linear_combination -((-1:ℤ)^i)*hg
  · rw [show 2*a*i*j=v/2*i by rw [hj]; ring, pow_mul]
    apply (ev.pow i).trans
    rw [Int.modEq_iff_dvd, hv]
    refine ⟨(-1:ℤ)^i*(2*w-s),?_⟩
    linear_combination ((-1:ℤ)^i)*hg

/-- A single power of 31 modulo the product must give a specified
nontrivial square root of one. No multiplier bound or search is involved. -/
theorem synchronized_31 {k : ℕ} (hk : k%30=9 ∨ k%30=21)
    (hp : (pellAt (2*k-1)).Prime) (ht : (pellAt (2*k+1)).Prime) :
    let a := companion k
    let h := pellAt k
    let i := (a-h)/2
    let j := (a+h)/2
    let s := (a:ℤ)^2+2*(h:ℤ)^2
    let w := 2*(a:ℤ)*h
    (31 : ℤ)^(2*a*i*j) ≡ (-1:ℤ)^i*(s*w) [ZMOD (pellAt (2*k-1):ℤ)*pellAt (2*k+1)] := by
  have ho : Odd k := ⟨k/2,by omega⟩
  have gap := AB_gap k
  rw [ho.neg_one_pow] at gap
  have hu : (pellAt (2*k-1) : ℤ) = (A k - B k)^2 + (B k)^2 := by
    unfold pellAt
    rw [← left_pell (by omega)]
    exact nn_mk _ _
  have hv : (pellAt (2*k+1) : ℤ) = (A k + B k)^2 + (B k)^2 := by
    unfold pellAt
    rw [← right_pell]
    exact nn_mk _ _
  have hc := @factors_coprime (A k) (B k) (AB_signed k)
  change (nn (leftFactor k)).Coprime (nn (rightFactor k)) at hc
  rw [left_pell (by omega),right_pell] at hc
  have ca : (companion k : ℤ) = A k := Int.natAbs_of_nonneg (AB_pos k).1.le
  have ch : (pellAt k : ℤ) = B k := Int.natAbs_of_nonneg (AB_pos k).2
  have ha := (coefficient_parity k).1
  have hh := odd_pell_mod_four ho
  have hle : B k ≤ A k := by
    have hn := AB_next (k-1)
    rw [show k-1+1=k by omega] at hn
    have := (AB_pos (k-1)).2
    omega
  have hi : 2*((((companion k-pellAt k)/2 : ℕ) : ℤ)) = A k-B k := by omega
  have hj : 2*((((companion k+pellAt k)/2 : ℕ) : ℤ)) = A k+B k := by omega
  apply impose_signs (u:=pellAt (2*k-1)) (v:=pellAt (2*k+1)) hc
  · rw [hu,ca,ch]; ring
  · rw [hv,ca,ch]; ring
  · rw [ca,ch]
    linear_combination (A k^2-2*B k^2-1)*gap
  · have he : (pellAt (2*k-1) : ℤ) = 2*((2*companion k*((companion k-pellAt k)/2) : ℕ) : ℤ)+1 := by
      rw [hu, Nat.cast_mul, Nat.cast_mul, ca, Nat.cast_ofNat]
      linear_combination -gap - 2*A k*hi
    omega
  · have he : (pellAt (2*k+1) : ℤ) = 2*((2*companion k*((companion k+pellAt k)/2) : ℕ) : ℤ)+1 := by
      rw [hv, Nat.cast_mul, Nat.cast_mul, ca, Nat.cast_ofNat]
      linear_combination -gap - 2*A k*hj
    omega
  · have he : (companion k+pellAt k)/2 = (companion k-pellAt k)/2+pellAt k := by omega
    rw [he,pow_add,(show Odd (pellAt k) from ⟨pellAt k/2,by omega⟩).neg_one_pow,mul_neg_one]
  · exact nonsquare31 (by omega) hp
  · exact nonsquare31 (by omega) ht

#print axioms synchronized_31

-- A prime 5 mod 8 has no fourth power equal to -1. This detects failure
-- of the power test at an entire class of possible divisors.
theorem no_negative_fourth {r e : ℕ} (hr : r.Prime) (h5 : r%8=5)
    (he : 4 ∣ e) (b : ℤ) : ¬ b^e ≡ -1 [ZMOD r] := by
  let _ : Fact r.Prime := ⟨hr⟩
  rintro h
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  obtain ⟨d,rfl⟩ := he
  have hx : (b : ZMod r)^d ≠ 0 := by
    intro hz
    rw [Nat.mul_comm, pow_mul, hz, zero_pow (by decide : 4 ≠ 0)] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  have ho : Odd (r/4) := ⟨r/8,by omega⟩
  have hn : (-1 : ZMod r) = 1 := by
    calc
      _ = (-1 : ZMod r)^(r/4) := ho.neg_one_pow.symm
      _ = ((b : ZMod r)^d)^(r-1) := by
        rw [← h, Nat.mul_comm 4 d, pow_mul, ← pow_mul ((b : ZMod r)^d),
          show 4*(r/4)=r-1 by omega]
      _ = 1 := ZMod.pow_card_sub_one_eq_one hx
  have hz : (2 : ZMod r) = 0 := by linear_combination -hn
  have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem lower_31_fails {k r : ℕ} (hk : k%60=9 ∨ k%60=21)
    (hr : r.Prime) (h5 : r%8=5) (hd : r ∣ pellAt (2*k-1)) :
    ¬ (31:ℤ)^(pellAt (2*k-1)/2) ≡ -1 [ZMOD pellAt (2*k-1)] := by
  have hb : (pellAt (2*k-1) : ℤ) = B (2*k-1) := Int.natAbs_of_nonneg (AB_pos _).2
  have h8 (j : ℕ) : B (8*j+1) % 8 = 1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      have he : B (8*j+1+8) = A (8*j+1)*B 8+B (8*j+1)*A 8 := by
        unfold A B
        rw [pow_add,Zsqrtd.im_mul]
      rw [show 8*(j+1)+1=8*j+1+8 by omega, he, show B 8 = 408 by decide,
        show A 8 = 577 by decide]
      omega
  have hm := h8 ((2*k-1)/8)
  rw [show 8*((2*k-1)/8)+1=2*k-1 by omega] at hm
  intro h
  exact no_negative_fourth hr h5 (show 4 ∣ pellAt (2*k-1)/2 by omega) 31
    (h.of_dvd (Int.natCast_dvd_natCast.mpr hd))

#print axioms no_negative_fourth
#print axioms lower_31_fails

end LeftToSolveLab.A267297
