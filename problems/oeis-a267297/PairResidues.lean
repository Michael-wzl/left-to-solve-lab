/- Appended after OddPellIndices.lean in the pinned R1 module. -/
open OMA.R_oeis_a267297_R1

namespace LeftToSolveLab.A267297

private theorem odd_pell_mod_four {n : ℕ} (ho : Odd n) : pellAt n % 4 = 1 := by
  obtain ⟨j,rfl⟩ := ho
  have hb : (pellAt (2*j+1) : ℤ) = B (2*j+1) :=
    Int.natAbs_of_nonneg (AB_pos _).2
  suffices aux : ∀ i : ℕ, B (2*i+1) % 4 = 1 by
    have := aux j
    omega
  intro i
  induction i with
  | zero => decide
  | succ i ih =>
    have h := AB_next (2*i+1)
    have h' := AB_next (2*i+1+1)
    have ha := (coefficient_parity (2*i+1)).1
    rw [show 2*(i+1)+1=2*i+1+1+1 by omega]
    omega

-- The opposite Pell number is the square of a/h mod q. Both the
-- numerator and the denominator have Jacobi symbol +1, even before
-- primality is assumed.
private theorem cross_power {q r a h : ℕ} (hp : q.Prime) (hq : q % 4 = 1)
    (ha : Odd a) (hh : h % 4 = 1)
    (hqa : (q : ℤ) ≡ 1 [ZMOD a]) (hqh : (q : ℤ) ≡ -1 [ZMOD h])
    (hc : (h : ℤ)^2*r = (a : ℤ)^2 + q*((r : ℤ)-h^2)) :
    (∃ z : ZMod q, z^4 = r) ∧ (r : ZMod q)^(q/4) = 1 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have ja : jacobiSym a q = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ha hq,
      jacobiSym.mod_left' hqa, jacobiSym.one_left]
  have ho : Odd h := ⟨h/2, by omega⟩
  have jh : jacobiSym h q = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hq,
      jacobiSym.mod_left' hqh, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four hh]
  have euler (b : ℕ) (hj : jacobiSym b q = 1) : (b : ZMod q)^(q/2) = 1 := by
    have he := legendreSym.eq_pow q (b : ℤ)
    rw [jacobiSym.legendreSym.to_jacobiSym, hj, Int.cast_one, Int.cast_natCast] at he
    exact he.symm
  have eh := euler h jh
  have hn : (h : ZMod q) ≠ 0 := by
    intro h0
    have := hp.two_le
    rw [h0, zero_pow (by omega : q/2 ≠ 0)] at eh
    exact zero_ne_one eh
  have hcr : (h : ZMod q)^2*r = (a : ZMod q)^2 := by
    have hz := congrArg (fun z : ℤ => (z : ZMod q)) hc
    push_cast at hz
    simpa using hz
  constructor
  · have sa : IsSquare (a : ZMod q) := by simpa using ZMod.isSquare_of_jacobiSym_eq_one ja
    have sh : IsSquare (h : ZMod q) := by simpa using ZMod.isSquare_of_jacobiSym_eq_one jh
    obtain ⟨x,hx⟩ := sa
    obtain ⟨y,hy⟩ := sh
    refine ⟨x/y, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 4 (show y ≠ 0 from fun hy0 => hn (by simp [hy,hy0])))]
    rw [hx,hy] at hcr
    linear_combination -hcr
  · have he := congrArg (fun z : ZMod q => z^(q/4)) hcr
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2*(q/4)=q/2 by omega,
      eh, euler a ja, one_mul] at he
    exact he

/-- If either neighbour is prime, the other one must be a fourth power
modulo it. The power tests include the nonzero requirement. -/
theorem pell_pair_fourth {k : ℕ} (ho : Odd k) :
    let u := pellAt (2*k-1)
    let v := pellAt (2*k+1)
    (u.Prime → (∃ z : ZMod u, z^4 = v) ∧ (v : ZMod u)^(u/4) = 1) ∧
    (v.Prime → (∃ z : ZMod v, z^4 = u) ∧ (u : ZMod v)^(v/4) = 1) := by
  have hk := ho.pos
  have gap := AB_gap k
  rw [ho.neg_one_pow] at gap
  have hu : (pellAt (2*k-1) : ℤ) = (A k - B k)^2 + (B k)^2 := by
    unfold pellAt
    rw [← left_pell hk]
    exact nn_mk _ _
  have hv : (pellAt (2*k+1) : ℤ) = (A k + B k)^2 + (B k)^2 := by
    unfold pellAt
    rw [← right_pell]
    exact nn_mk _ _
  have ca : ((A k).natAbs : ℤ) = A k := Int.natAbs_of_nonneg (AB_pos k).1.le
  have ch : (pellAt k : ℤ) = B k := Int.natAbs_of_nonneg (AB_pos k).2
  have ha : Odd (A k).natAbs := by
    have := (coefficient_parity k).1
    exact ⟨(A k).natAbs/2, by omega⟩
  have hh := odd_pell_mod_four ho
  have uu := odd_pell_mod_four (show Odd (2*k-1) from ⟨k-1,by omega⟩)
  have vv := odd_pell_mod_four (show Odd (2*k+1) from ⟨k,rfl⟩)
  constructor
  · intro hp
    apply cross_power hp uu ha hh
    · apply Int.modEq_iff_dvd.mpr
      rw [ca,hu]
      exact ⟨2*(B k-A k),by linear_combination gap⟩
    · apply Int.modEq_iff_dvd.mpr
      rw [ch,hu]
      exact ⟨2*(A k-2*B k),by linear_combination -gap⟩
    · rw [ca,ch,hu,hv]
      linear_combination -(A k^2)*gap
  · intro hp
    apply cross_power hp vv ha hh
    · apply Int.modEq_iff_dvd.mpr
      rw [ca,hv]
      exact ⟨-2*(B k+A k),by linear_combination gap⟩
    · apply Int.modEq_iff_dvd.mpr
      rw [ch,hv]
      exact ⟨-2*(A k+2*B k),by linear_combination -gap⟩
    · rw [ca,ch,hu,hv]
      linear_combination -(A k^2)*gap

#print axioms pell_pair_fourth

end LeftToSolveLab.A267297
