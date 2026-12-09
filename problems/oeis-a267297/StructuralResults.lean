/- Appended to the pinned R1 source to use its private Pell parametrization. -/
open OMA.S_oeis_a267297
open OMA.R_oeis_a267297_R1
namespace LeftToSolveLab.A267297

/-- Square triangular numbers in increasing order, starting at zero. -/
def squareTriAt (k : ℕ) : ℕ := squareTri k

/-- The Pell sequence with initial terms zero and one. -/
def pellAt (n : ℕ) : ℕ := pellNumber n

/-- Barker's recurrence on an arbitrary increasing quadruple detects all three gaps. -/
theorem barker_window_iff {i j k l : ℕ} (hij : i<j) (hjk : j<k) (hkl : k<l) :
    ((squareTriAt l : ℤ) = 35*squareTriAt k - 35*squareTriAt j + squareTriAt i) ↔
      j=i+1 ∧ k=j+1 ∧ l=k+1 := by
  let u : ℕ → ℤ := fun n => squareTriAt n
  have hmono : StrictMono u := by
    intro a b h
    change (squareTri a : ℤ) < (squareTri b : ℤ)
    exact_mod_cast strict_squareTri h
  have hpos (n) : 0 ≤ u n := Int.natCast_nonneg _
  have recur (a) : u (a+3) = 35*u (a+2)-35*u (a+1)+u a := by
    have h := squareTri_recur a
    have h' := squareTri_recur (a+1)
    change (squareTri (a+3):ℤ) = 35*squareTri (a+2)-35*squareTri (a+1)+squareTri a
    linear_combination h' - h
  have grow (n) : 32 * u n < u (n+1) := by
    cases n with
    | zero => decide
    | succ n =>
      have h := squareTri_recur n
      have h' := hmono (Nat.lt_succ_self n)
      change (squareTri n : ℤ) < squareTri (n+1) at h'
      change 32*(squareTri (n+1):ℤ) < squareTri (n+2)
      linarith only [h, h', Int.natCast_nonneg (squareTri (n+1))]
  change (u l = 35*u k - 35*u j + u i) ↔ _
  constructor
  · intro h
    have hl : l = k+1 := by
      by_contra he
      have hd := hmono.monotone (by omega : k+2 ≤ l)
      linarith only [hd, h, grow k, grow (k+1), hmono hij, hpos j, hpos k]
    subst l
    obtain ⟨m,rfl⟩ : ∃ m, k=m+2 := ⟨k-2, by omega⟩
    have hh := recur m
    have hj : j = m+1 := by
      by_contra he
      have he' := hmono.monotone (by omega : j ≤ m)
      linarith only [hh,h,he',grow m,hpos i,hpos m]
    subst j
    have hi : i=m := hmono.injective (by linarith only [h,hh])
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    exact recur i

private theorem pell_not_square {j : ℕ} (ho : Odd j) (h1 : j ≠ 1) (h7 : j ≠ 7) :
    ¬ IsSquare (pellAt j) := by
  intro h
  have hB : (pellAt j : ℤ) = B j := by
    change ((B j).natAbs : ℤ) = B j
    rw [Int.natCast_natAbs, abs_of_nonneg (AB_pos j).2]
  have hP : RefactorableFC.LjunggrenProof.P (j : ℤ) = B j := by
    simp only [RefactorableFC.LjunggrenProof.P, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  have hsq : IsSquare (RefactorableFC.LjunggrenProof.P (j : ℤ)) := by
    obtain ⟨x,hx⟩ := h
    rw [hP, ←hB, hx, Nat.cast_mul]
    exact ⟨(x:ℤ),rfl⟩
  have hj : Odd (j : ℤ) := by exact_mod_cast ho
  rcases RefactorableFC.LjunggrenProof.P_sq hj hsq with h|h|h|h <;> omega

/-- Exact number of admissible unordered triangular decompositions at every index ≥ 2. -/
theorem representation_count {k : ℕ} (hk : 2 ≤ k) :
    2*(Multiplicity.count (squareTriAt k)+2) =
      (pellAt (2*k-1)).divisors.card * (pellAt (2*k+1)).divisors.card := by
  obtain ⟨t, ht⟩ := (squareTri_is_sqTri k).2
  have hlo := strict_squareTri.monotone hk
  change 36 ≤ (root k)^2 at hlo
  have hs : 2 ≤ root k := by by_contra! h; interval_cases h' : root k <;> simp_all
  have hd := Multiplicity.count_divisors hs ht
  have hfac := (factor_data (show 0 < k by omega)).2.2.1
  rw [nn_mul, left_pell (by omega), right_pell] at hfac
  have hc := @factors_coprime (A k) (B k) (AB_signed k)
  change (nn (leftFactor k)).Coprime (nn (rightFactor k)) at hc
  rw [left_pell (by omega),right_pell] at hc
  change 2 * (Multiplicity.count ((root k)^2)+2) = _
  rw [hd, show 4*(root k)^2+1 = pellNumber (2*k-1)*pellNumber (2*k+1) by rw [hfac]; ring]
  exact hc.card_divisors_mul

private theorem small_count {N : ℕ} (hN : N ≤ 1) : Multiplicity.count N = 0 := by
  let _ : IsEmpty {p : Multiplicity.Ascending N // Multiplicity.valid p} := ⟨by
    rintro ⟨⟨⟨⟨i,j⟩,hs⟩,hij⟩,hv⟩
    change T i + T j = N at hs
    change 0 < i ∧ i+1 < j at hv
    have hj := Multiplicity.strict_T.monotone (show 2 ≤ j by omega)
    change 3 ≤ T j at hj
    omega⟩
  exact Nat.card_of_isEmpty

/-- 1225 is the only square triangular number with an odd number of admissible decompositions. -/
theorem odd_decompositions_iff {N : ℕ} (h : sqTri N) :
    Odd (Multiplicity.count N) ↔ N = 1225 := by
  obtain ⟨k,rfl⟩ := to_squareTri h
  have h3 : squareTri 3 = 1225 := by decide
  rw [← h3, strict_squareTri.injective.eq_iff]
  by_cases hs : k ≤ 1
  · have hk := strict_squareTri.monotone hs
    change squareTri k ≤ 1 at hk
    rw [small_count hk]; simp; omega
  have hd := representation_count (by omega : 2 ≤ k)
  change 2 * (Multiplicity.count (squareTri k) + 2) = _ at hd
  by_cases hsmall : k ≤ 4
  · obtain rfl | rfl | rfl : k=2 ∨ k=3 ∨ k=4 := by omega
    · have hv : (pellAt (2*2-1)).divisors.card * (pellAt (2*2+1)).divisors.card = 4 := by decide +kernel
      rw [hv] at hd; rw [Nat.odd_iff]; omega
    · have hv : (pellAt (2*3-1)).divisors.card * (pellAt (2*3+1)).divisors.card = 6 := by decide +kernel
      rw [hv] at hd; rw [Nat.odd_iff]; omega
    · have hv : (pellAt (2*4-1)).divisors.card * (pellAt (2*4+1)).divisors.card = 12 := by decide +kernel
      rw [hv] at hd; rw [Nat.odd_iff]; omega
  have evenτ (j : ℕ) (hj : 7 < j) (ho : Odd j) : Even (pellAt j).divisors.card := by
    have hn : pellAt j ≠ 0 := Int.natAbs_ne_zero.mpr (B_pos (by omega : 0 < j)).ne'
    exact Multiplicity.even_divisors hn (pell_not_square ho (by omega) (by omega))
  obtain ⟨u,hu⟩ := evenτ (2*k-1) (by omega) ⟨k-1,by omega⟩
  obtain ⟨v,hv⟩ := evenτ (2*k+1) (by omega) ⟨k,by omega⟩
  rw [hu,hv] at hd
  have he : Multiplicity.count (squareTri k)+2 = 2*(u*v) := by nlinarith only [hd]
  rw [Nat.odd_iff]; omega

/-- The exceptional odd count is exactly one. -/
theorem count_1225 : Multiplicity.count 1225 = 1 := by
  have h := representation_count (by decide : 2 ≤ 3)
  change 2 * (Multiplicity.count 1225 + 2) = _ at h
  have he : (pellAt (2*3-1)).divisors.card * (pellAt (2*3+1)).divisors.card = 6 := by decide +kernel
  omega

theorem two_decompositions_of_membership {N : ℕ} (h : P N) (hne : N ≠ 1225) :
    2 ≤ Multiplicity.count N := by
  have hp := (Multiplicity.positive_iff h.1).mpr h
  have hodd := (odd_decompositions_iff h.1).not.mpr hne
  rw [Nat.odd_iff] at hodd
  omega

/-- Robbins (2002), Corollary 1, in the Pell parametrization of A267297. -/
theorem robbins_factor {k : ℕ} (hk : Odd k) (hq : (4*k+1).Prime) :
    4*k+1 ∣ pellAt (2*k+1) := by
  let q := 4*k+1
  let p := 2*k+1
  let _ : Fact q.Prime := ⟨hq⟩
  have h5 : q % 8 = 5 := by obtain ⟨m,hm⟩ := hk; dsimp [q]; omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    change ((2:ℕ):ZMod q) ≠ 0
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have euler : (2:ZMod q)^(q/2) = -1 := by
    apply (ZMod.pow_div_two_eq_neg_one_or_one q h2).resolve_left
    intro h
    have hs := (ZMod.euler_criterion q h2).mpr h
    have ht := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).mp hs
    omega
  let K := QuadraticAlgebra (ZMod q) 2 0
  let _ : CharP K q := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod q) (a := 2) (b := 0)) q
  let w : K := ⟨0,1⟩
  have w2 : w^2 = algebraMap (ZMod q) K 2 := by
    ext <;> simp [w,K,pow_two,QuadraticAlgebra.algebraMap_eq]
  have wq : w^q = -w := by
    apply (congrArg (w ^ ·) (show q = 2*(q/2)+1 by omega)).trans
    rw [pow_succ, pow_mul, w2, ←map_pow, euler, map_neg, map_one, neg_one_mul]
  have hF : (1+w)^q = 1-w := by
    rw [add_pow_char, one_pow, wq, sub_eq_add_neg]
  have hn : (1+w)^(p*2) = -1 := by
    rw [show p*2 = q+1 by dsimp [p,q]; omega, pow_succ, hF]
    have hv : w^2 = 2 := by simpa only [map_ofNat] using w2
    linear_combination -hv
  have coords (j : ℕ) : (1+w)^j = (⟨(A j : ZMod q),(B j : ZMod q)⟩ : K) := by
    induction j with
    | zero => ext <;> simp [A,B,K,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    | succ j ih =>
      rw [pow_succ,ih,(AB_next j).1,(AB_next j).2]
      ext <;> simp [K,w,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [pow_mul, coords] at hn
  have hre := congrArg QuadraticAlgebra.re hn
  simp only [K,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.re_neg,QuadraticAlgebra.re_one] at hre
  have hg := AB_gap p
  have hp : Odd p := ⟨k,rfl⟩
  rw [hp.neg_one_pow] at hg
  have hnrm := congrArg (fun z : ℤ => (z : ZMod q)) hg
  push_cast at hnrm
  have hz : (2 : ZMod q) * 2 * ((B p : ZMod q)^2) = 0 := by linear_combination hre - hnrm
  have hb : (B p : ZMod q) = 0 := by
    have hsq := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2 h2)
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hsq
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb))

private theorem pell_large (n : ℕ) : 3 ≤ A (n+4) ∧ 2*((n:ℤ)+4)-1 < B (n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := AB_next (n+4)
    change 3 ≤ A (n+4+1) ∧ 2*((n:ℤ)+1+4)-1 < B (n+4+1)
    omega

/-- Wu's membership assertion at every odd index ≥ 3 for which 4k+1 is prime. -/
theorem membership_of_prime_four_mul_add_one {k : ℕ} (hk : 3 ≤ k) (ho : Odd k)
    (hq : (4*k+1).Prime) : P (squareTriAt k) := by
  apply (classified (by omega : 2 ≤ k)).mpr
  rw [left_pell (by omega),right_pell]
  intro h
  have hd := robbins_factor ho hq
  have hc : (pellAt (2*k+1)).Prime := h.2
  have he := (Nat.dvd_prime hc).mp hd
  have hlarge := (pell_large (2*k+1-4)).2
  rw [show 2*k+1-4+4=2*k+1 by omega] at hlarge
  have hB : (pellAt (2*k+1) : ℤ) = B (2*k+1) := by
    change ((B (2*k+1)).natAbs : ℤ) = B (2*k+1)
    rw [Int.natCast_natAbs,abs_of_nonneg (AB_pos _).2]
  omega

/-- The prime-factor test excludes cases beyond every bound, even with any fixed
odd integer dividing k. Both neighboring indices are then coprime to that integer. -/
theorem unbounded_sieved_membership {D : ℕ} (hD : Odd D) (L : ℕ) :
    ∃ k > L, Odd k ∧ D ∣ k ∧ (4*k+1).Prime ∧ P (squareTriAt k) := by
  have hDpos : 0 < D := by obtain ⟨u,hu⟩ := hD; omega
  have hc : Nat.Coprime (4*D+1) (8*D) := by
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨4*(D:ℤ)+1, -(2*(D:ℤ)+1), ?_⟩
    push_cast
    ring
  obtain ⟨q,hq,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (4*(L+D+3)+1) (by omega : 8*D ≠ 0) hc
  have hr : 4*D+1 ≤ q := by omega
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hr).mp hmod.symm
  let k := D*(2*v+1)
  have he : 4*k+1=q := by dsimp [k]; nlinarith only [Nat.sub_add_cancel hr,hv]
  have hodd : Odd k := hD.mul ⟨v,rfl⟩
  have hq' : (4*k+1).Prime := he ▸ hprime
  exact ⟨k,by omega,hodd,dvd_mul_right _ _,hq',
    membership_of_prime_four_mul_add_one (by omega) hodd hq'⟩

/-- The raw square-triangular index of A267297's (n+1)-st term. -/
noncomputable def selected (n : ℕ) : ℕ := Nat.nth (fun k => P (squareTriAt k)) n

private theorem inf_indices : (Set.ofPred fun k => P (squareTriAt k)).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨k,hk,_,_,_,hm⟩ := unbounded_sieved_membership (D:=1) (by decide) n
  exact ⟨k,hm,hk⟩

private theorem sequence_at_selected (n : ℕ) : a (n+1) = squareTriAt (selected n) := by
  have scope (k) (h : P k) : k ∈ Set.range squareTriAt := by
    obtain ⟨t,ht⟩ := to_squareTri h.1
    exact ⟨t,ht.symm⟩
  have hi : (Set.ofPred P).Infinite := by
    apply (inf_indices.image (f:=squareTriAt) strict_squareTri.injective.injOn).mono
    rintro x ⟨i,hi,rfl⟩
    exact hi
  exact (Nat.nth_comp_of_strictMono (p:=P) (f:=squareTriAt) strict_squareTri scope
    (fun hf => (hi hf).elim)).symm

/-- An exact test for Barker's recurrence at every four-term window of A267297. -/
theorem recurrence_iff_selected_consecutive (n : ℕ) :
    ((a (n+4) : ℤ) = 35*a (n+3)-35*a (n+2)+a (n+1)) ↔
      selected (n+1) = selected n + 1 ∧ selected (n+2) = selected (n+1) + 1 ∧
      selected (n+3) = selected (n+2) + 1 := by
  have h : StrictMono selected := Nat.nth_strictMono inf_indices
  rw [sequence_at_selected (n+3),sequence_at_selected (n+2),
    sequence_at_selected (n+1),sequence_at_selected n]
  exact barker_window_iff (h (Nat.lt_succ_self n)) (h (Nat.lt_succ_self (n+1)))
    (h (Nat.lt_succ_self (n+2)))

/-- An application beyond the December 1 interval where both ordinary indices are prime. -/
theorem membership_140295 :
    Nat.Prime 280589 ∧ Nat.Prime 280591 ∧ 561181 ∣ pellAt 280591 ∧ P (squareTriAt 140295) := by
  have hq : (4*140295+1).Prime := by norm_num
  exact ⟨by norm_num, by norm_num, robbins_factor (k:=140295) (by decide) hq,
    membership_of_prime_four_mul_add_one (by decide) (by decide) hq⟩

private theorem first_indices {k : ℕ} (hk : k ≤ 9) :
    P (squareTriAt k) ↔ 3 ≤ k ∧ k ≠ 6 := by
  by_cases h : k < 7
  · exact classified_small k h
  have hn : 3 ≤ k ∧ k ≠ 6 := by omega
  refine iff_of_true ?_ hn
  obtain rfl | rfl | rfl : k=7 ∨ k=8 ∨ k=9 := by omega
  · exact membership_of_prime_four_mul_add_one (by decide) (by decide) (by decide)
  · apply (classified (by decide : 2 ≤ 8)).mpr
    rw [left_pell (by decide), right_pell]
    rintro ⟨hl,_⟩
    exact Nat.not_prime_of_dvd_of_lt (by decide +kernel : 5 ∣ pellNumber (2*8-1))
      (by decide) (by decide +kernel) hl
  · exact membership_of_prime_four_mul_add_one (by decide) (by decide) (by decide)

private theorem selected_five : selected 5 = 9 := by
  classical
  let g (k : ℕ) := 3 ≤ k ∧ k ≠ 6
  let _ : DecidablePred g := fun k => inferInstanceAs (Decidable (3 ≤ k ∧ k ≠ 6))
  have hc : Nat.count (fun k => P (squareTriAt k)) 9 = Nat.count g 9 := by
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro k hk
    exact first_indices (Nat.le_of_lt (Finset.mem_range.mp hk))
  have hf : Nat.count g 9 = 5 := by decide +kernel
  unfold selected
  rw [← hf,← hc]
  exact Nat.nth_count ((first_indices (k:=9) (by decide)).mpr (by decide))

/-- Barker's recurrence with its original threshold implies the entire official
conjunction, including Wu's four exceptions and Barker's exact numerator. -/
theorem barker_iff_full_statement :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 35*a (n-1)-35*a (n-2)+a (n-3)) ↔
      type_of% @OMA.S_oeis_a267297.main := by
  refine ⟨fun hr => ?_, fun h => h.2.1⟩
  have indices (t : ℕ) : selected (t+5) = t+9 := by
    induction t with
    | zero => exact selected_five
    | succ t ih =>
      have h := hr (t+7) (by omega)
      change (a ((t+3)+4) : ℤ) = 35*a ((t+3)+3)-35*a ((t+3)+2)+a ((t+3)+1) at h
      have hl := ((recurrence_iff_selected_consecutive (t+3)).mp h).2.2
      change selected (t+6) = selected (t+5)+1 at hl
      rw [ih] at hl
      exact hl
  have no_pair (k : ℕ) (hk : 7 ≤ k) :
      ¬ ((pellNumber (2*k-1)).Prime ∧ (pellNumber (2*k+1)).Prime) := by
    have hm : P (squareTriAt k) := by
      by_cases h : k≤9
      · exact (first_indices h).mpr ⟨by omega,by omega⟩
      have he := indices (k-9)
      rw [show k-9+9=k by omega] at he
      rw [← he]
      exact Nat.nth_mem_of_infinite inf_indices _
    have hc := (classified (by omega : 2 ≤ k)).mp hm
    rwa [left_pell (by omega),right_pell] at hc
  exact OMA.R_oeis_a267297_R1.main (fun k hk _ => no_pair k hk) (fun k hk _ => no_pair k hk)

#print axioms membership_140295
#print axioms barker_iff_full_statement
#print axioms count_1225
#print axioms two_decompositions_of_membership
#print axioms barker_window_iff
#print axioms representation_count
#print axioms odd_decompositions_iff
#print axioms recurrence_iff_selected_consecutive
#print axioms unbounded_sieved_membership
#print axioms robbins_factor
#print axioms membership_of_prime_four_mul_add_one

end LeftToSolveLab.A267297
