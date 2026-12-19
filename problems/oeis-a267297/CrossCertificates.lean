/- Appended to MillionCoverage.lean. Use the opposite Pell number as the
base and only a quarter of the modulus (rounded down) as exponent. -/
namespace LeftToSolveLab.A267297

private def crossFails (k : ℕ) : Bool :=
  let u := (residue 0 (2*k-1).bits).2
  let v := (residue 0 (2*k+1).bits).2
  let h := (3*k).log2 + 1
  decide (u/4 < 2^(2^h : ℕ) ∧ bitPower u v h (u/4) 1 % u ≠ 1 % u)

private theorem crossFails_sound {k : ℕ} (ho : Odd k) (hw : crossFails k = true) :
    ¬ (pellAt (2*k-1)).Prime := by
  simp only [crossFails, decide_eq_true_eq, exactPell] at hw
  intro hp
  apply hw.2
  rw [← ZMod.natCast_eq_natCast_iff', bitPower_spec, Nat.mod_eq_of_lt hw.1,
    Nat.cast_one, one_pow, one_mul]
  exact ((pell_pair_fourth ho).1 hp).2

private def firstFour : List ℕ := [10449,10491,10659,10689]

set_option maxHeartbeats 4000000 in
private theorem first_four_checked : firstFour.all crossFails = true := by
  simp only [firstFour, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem first_four_composite {k : ℕ} (hk : k ∈ [10449,10491,10659,10689]) :
    ¬ (pellAt (2*k-1)).Prime := by
  have h : firstFour.all (fun j => decide (j % 2 = 1)) = true := by decide +kernel
  exact crossFails_sound (Nat.odd_iff.mpr (of_decide_eq_true (List.all_eq_true.mp h k hk)))
    (List.all_eq_true.mp first_four_checked k hk)

-- Keep the historical list immutable. The remaining entries form a suffix.
noncomputable def afterCross : List ℕ := publishedCases.drop 4

theorem after_cross_size : afterCross.length = 1634 ∧ afterCross.Nodup := by
  rw [afterCross, published_cases_exact]
  exact ⟨by rw [List.length_drop, unresolved_size.1],
    List.Nodup.sublist (List.drop_sublist _ _) unresolved_size.2⟩

theorem H2_after_cross {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hu : k ≤ 1000000)
    (hp : (pellAt (2*k-1)).Prime) (hs : (pellAt (2*k+1)).Prime) :
    k ∈ afterCross ∧ 11481 ≤ k := by
  have h := H2_million_reduction hk ho hu hp hs
  have front : unresolved.take 4 = firstFour := by decide +kernel
  rw [← List.take_append_drop 4 unresolved, List.mem_append, front] at h
  have ht := h.resolve_left (fun he => first_four_composite he hp)
  have hb : (unresolved.drop 4).all (fun j => decide (11481 ≤ j)) = true := by decide +kernel
  rw [afterCross, published_cases_exact]
  exact ⟨ht, of_decide_eq_true (List.all_eq_true.mp hb k ht)⟩

theorem H2_through_11480 {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hu : k ≤ 11480) :
    ¬ ((pellAt (2*k-1)).Prime ∧ (pellAt (2*k+1)).Prime) := by
  rintro ⟨hp,hs⟩
  have := (H2_after_cross hk ho (by omega) hp hs).2
  omega

#print axioms first_four_composite
#print axioms after_cross_size
#print axioms H2_after_cross
#print axioms H2_through_11480

end LeftToSolveLab.A267297
