import Mathlib

/- General descent used by the finite checks in twin-signs.md.
   No primality assumption on the Pell number is needed. -/
namespace LeftToSolveLab.LocalSigns

variable {z : ℕ} [Fact z.Prime]

theorem descend_square {x : ZMod z} {e : ℕ} (he : 0 < e)
    (hx : (x ^ e) ^ 2 = 1) : x ^ Nat.gcd (2*e) (z-1) = 1 := by
  have hn : x ≠ 0 := by
    intro hz
    simp [hz, zero_pow he.ne'] at hx
  apply pow_gcd_eq_one.mpr
  exact ⟨by rw [Nat.mul_comm, pow_mul, hx], ZMod.pow_card_sub_one_eq_one hn⟩

theorem descend_negative (hz : 2 < z) {x : ZMod z} {d : ℕ}
    (hd : 0 < d) (hx : x ^ d = -1) :
    x ^ Nat.gcd d (z-1) = -1 ∧ 2 * Nat.gcd d (z-1) ∣ z-1 := by
  have hneq : (-1 : ZMod z) ≠ 1 := by
    intro he
    have htwo : (2 : ZMod z) = 0 := by linear_combination -he
    have hv := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using htwo)
    have := Nat.le_of_dvd (by decide : 0 < 2) hv
    omega
  have hn : x ≠ 0 := by
    intro he
    simp [he, zero_pow hd.ne'] at hx
  have hf := ZMod.pow_card_sub_one_eq_one hn
  have hsq : (x ^ Nat.gcd d (z-1)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_gcd_eq_one]
    constructor
    · rw [← pow_mul, Nat.mul_comm, pow_mul, hx]
      norm_num
    · rw [← pow_mul, Nat.mul_comm, pow_mul, hf, one_pow]
  have hg : x ^ Nat.gcd d (z-1) = -1 := by
    refine (sq_eq_one_iff.mp hsq).resolve_left ?_
    intro hone
    obtain ⟨c,hc⟩ := Nat.gcd_dvd_left d (z-1)
    apply hneq
    calc
      (-1 : ZMod z) = x ^ d := hx.symm
      _ = (x ^ Nat.gcd d (z-1)) ^ c := by rw [← pow_mul, ← hc]
      _ = 1 := by rw [hone, one_pow]
  refine ⟨hg, ?_⟩
  obtain ⟨c,hc⟩ := Nat.gcd_dvd_right d (z-1)
  rcases Nat.even_or_odd c with h|h
  · obtain ⟨j,hj⟩ := h
    exact ⟨j, by calc
      z-1 = Nat.gcd d (z-1) * c := hc
      _ = 2 * Nat.gcd d (z-1) * j := by rw [hj]; ring⟩
  · exfalso
    apply hneq
    calc
      (-1 : ZMod z) = (-1 : ZMod z)^c := h.neg_one_pow.symm
      _ = x ^ (z-1) := by rw [← hg, ← pow_mul, ← hc]
      _ = 1 := hf

omit [Fact z.Prime] in
/-- On the side with odd d, a split divisor z = 2^v*b*n+1
    leaves a common exponent dividing b whenever n does not divide d. -/
theorem split_divisor {d n b v : ℕ} (hn : n.Prime) (hnd : ¬ n ∣ d)
    (hd : Odd d) (he : z - 1 = 2^v * b * n) : Nat.gcd d (z-1) ∣ b := by
  have hgd := Nat.gcd_dvd_left d (z-1)
  have hgz : Nat.gcd d (z-1) ∣ n * (2^v * b) := by
    rw [Nat.mul_comm n, ← he]
    exact Nat.gcd_dvd_right d (z-1)
  have hc : (Nat.gcd d (z-1)).Coprime n :=
    ((hn.coprime_iff_not_dvd).mpr (fun h => hnd (h.trans hgd))).symm
  have ht : (Nat.gcd d (z-1)).Coprime 2 :=
    (Nat.coprime_two_right.mpr hd).of_dvd_left hgd
  exact (ht.pow_right v).dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left hgz)

/-- The two integers whose common prime divisors are enumerated in the side check. -/
theorem side_candidates (hz : 2 < z) {d : ℕ} (hd : 0 < d)
    (h5 : (5 : ZMod z)^d = -1) (h7 : (-7 : ZMod z)^d = -1) :
    let g := Nat.gcd d (z-1)
    2*g ∣ z-1 ∧ (z : ℤ) ∣ (5 : ℤ)^g + 1 ∧ (z : ℤ) ∣ (-7 : ℤ)^g + 1 := by
  obtain ⟨a,b⟩ := descend_negative hz hd h5
  have c := (descend_negative hz hd h7).1
  refine ⟨b, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [a, neg_add_cancel]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [c, neg_add_cancel]

#print axioms descend_square
#print axioms descend_negative
#print axioms split_divisor
#print axioms side_candidates
end LeftToSolveLab.LocalSigns
