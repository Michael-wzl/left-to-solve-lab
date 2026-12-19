/- Appended after MultiplierCertificates.lean. The temporary data contains
only index offsets and divisor witnesses, with q = 0 marking a residual. -/
open OMA.S_oeis_a267297
open OMA.R_oeis_a267297_R1
namespace LeftToSolveLab.A267297

private theorem pell_over_wide_bound (i : ℕ) :
    4294967297 ≤ A (i+33) ∧ 4294967296*((i:ℤ)+33)+1 < B (i+33) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := AB_next (i+33)
    change 4294967297 ≤ A (i+33+1) ∧ 4294967296*((i:ℤ)+1+33)+1 < B (i+33+1)
    omega

private theorem composite_of_wide_divisor {n q : ℕ} (hn : 13 ≤ n) (hq : 2 ≤ q)
    (hb : q ≤ 1024*n+1 ∨ (33 ≤ n ∧ q ≤ 4294967296*n+1))
    (hd : q ∣ pellAt n) : ¬ (pellAt n).Prime := by
  rcases hb with h|⟨hg,h⟩
  · exact composite_of_small_divisor hn hq h hd
  have hl := (pell_over_wide_bound (n-33)).2
  rw [show n-33+33=n by omega] at hl
  have he : (pellAt n : ℤ) = B n := Int.natAbs_of_nonneg (AB_pos _).2
  exact Nat.not_prime_of_dvd_of_lt hd hq (by omega)

-- The only integers that need inspection are k = 6*i+3 for 1 ≤ i < 166667.
private def twinsAt (i : ℕ) : Bool := primeCheck (12*i+5) && primeCheck (12*i+7)

private def gapClear (a : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => !twinsAt (a+d) && gapClear a d

private theorem gap_clear_sound {a i d : ℕ} (ha : a ≤ i) (hi : i < a+d)
    (ht : twinsAt i = true) (hg : gapClear a d = true) : False := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [gapClear, Bool.and_eq_true, Bool.not_eq_true'] at hg
    rcases Nat.eq_or_lt_of_le (show i ≤ a+d by omega) with he|hlt
    · rw [he,hg.1] at ht
      contradiction
    exact ih hlt hg.2

private abbrev DivRow := ℕ × ℕ × ℕ

private def rowOK (r : DivRow) : Bool :=
  let (i,n,q) := r
  twinsAt i && decide (q = 0 ∨ ((n = 12*i+5 ∨ n = 12*i+7) ∧ 2 ≤ q ∧
    (q ≤ 1024*n+1 ∨ (33 ≤ n ∧ q ≤ 4294967296*n+1)) ∧
    (residue q n.bits).2 % q = 0))

private def runOK (b a : ℕ) : List DivRow → Bool
  | [] => gapClear a (b-a)
  | r :: rs => decide (a ≤ r.1 ∧ r.1 < b) && gapClear a (r.1-a) &&
    rowOK r && runOK b (r.1+1) rs

private def leave (rs : List DivRow) : List ℕ :=
  (rs.filter fun r => r.2.2 == 0).map fun r => 6*r.1+3

private theorem run_sound {b i : ℕ} (hi : 1 ≤ i) (hib : i < b)
    (ht : twinsAt i = true) (hp : (pellAt (12*i+5)).Prime) (hs : (pellAt (12*i+7)).Prime)
    (rs : List DivRow) {a : ℕ} (ha : a ≤ i) (hv : runOK b a rs = true) :
    6*i+3 ∈ leave rs := by
  induction rs generalizing a with
  | nil => exact (gap_clear_sound ha (by omega : i < a+(b-a)) ht hv).elim
  | cons r rs ih =>
    obtain ⟨j,n,q⟩ := r
    simp only [runOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨haj,hjb⟩,hg⟩,hr⟩,hrest⟩ := hv
    rcases lt_trichotomy i j with hl|he|hl
    · exact (gap_clear_sound ha (by omega : i < a+(j-a)) ht hg).elim
    · subst j
      simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
      rcases hr.2 with hq|⟨hn,hq,hb,hd⟩
      · simp [leave,hq]
      have hc := composite_of_wide_divisor (n:=n) (by omega) hq hb ((residue_iff_dvd n q).mp hd)
      rcases hn with rfl|rfl
      · exact (hc hp).elim
      · exact (hc hs).elim
    · have h := ih (by omega : j+1 ≤ i) hrest
      unfold leave at h ⊢
      obtain ⟨r,hm,hk⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hm).1,
        (List.mem_filter.mp hm).2⟩,hk⟩

private abbrev Batch := ℕ × ℕ × List DivRow
private def checked (w : Batch) : Bool := runOK w.2.1 w.1 w.2.2

private def linked (a : ℕ) : List Batch → Bool
  | [] => decide (166667 ≤ a)
  | w :: ws => decide (w.1 = a) && linked w.2.1 ws

private def remaining (ws : List Batch) : List ℕ := ws.flatMap (fun w => leave w.2.2)

private theorem batches_sound {i : ℕ} (hi : 1 ≤ i) (him : i < 166667)
    (ht : twinsAt i = true) (hp : (pellAt (12*i+5)).Prime) (hs : (pellAt (12*i+7)).Prime)
    (ws : List Batch) {a : ℕ} (ha : a ≤ i) (hc : linked a ws = true)
    (hv : ws.all checked = true) : 6*i+3 ∈ remaining ws := by
  induction ws generalizing a with
  | nil =>
    simp only [linked, decide_eq_true_eq] at hc
    omega
  | cons w ws ih =>
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [remaining,List.flatMap_cons,List.mem_append]
    by_cases h : i < w.2.1
    · exact Or.inl (run_sound hi h ht hp hs w.2.2 (hc.1.symm ▸ ha : w.1 ≤ i) hv.1)
    · exact Or.inr (ih (le_of_not_gt h) hc.2 hv.2)

private theorem failed_pair_in_remaining {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hu : k ≤ 1000000)
    (pair : (pellAt (2*k-1)).Prime ∧ (pellAt (2*k+1)).Prime)
    (ws : List Batch) (hc : linked 1 ws = true) (hv : ws.all checked = true) :
    k ∈ remaining ws := by
  have hp := pell_prime_index (by omega : 2 ≤ 2*k-1) pair.1
  have hs := pell_prime_index (by omega : 2 ≤ 2*k+1) pair.2
  have nd₁ : ¬ 3 ∣ 2*k-1 := by intro hd; have := (Nat.dvd_prime hp).mp hd; omega
  have nd₂ : ¬ 3 ∣ 2*k+1 := by intro hd; have := (Nat.dvd_prime hs).mp hd; omega
  obtain ⟨j,hj⟩ := ho
  let i := k/6
  have he : k = 6*i+3 := by dsimp [i]; omega
  have h1 : 2*k-1 = 12*i+5 := by omega
  have h2 : 2*k+1 = 12*i+7 := by omega
  rw [h1] at hp
  rw [h2] at hs
  rw [h1,h2] at pair
  have ht : twinsAt i = true := by
    simp only [twinsAt, Bool.and_eq_true]
    exact ⟨(primeCheck_iff (by omega)).mpr hp, (primeCheck_iff (by omega)).mpr hs⟩
  rw [he]
  exact batches_sound (by omega : 1 ≤ i) (by omega) ht pair.1 pair.2 ws (by omega) hc hv

-- INSERT COVERAGE BATCHES

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
private theorem all_checked : windows.all checked = true := by
  simp only [windows, List.all_append, series0, series1, series2, series3, List.all_cons,
    List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem all_linked : linked 1 windows = true := by decide +kernel

noncomputable def residualMillion : List ℕ := remaining windows

theorem residual_million_size : residualMillion.length = 1666 ∧ residualMillion.Nodup := by
  constructor
  · decide +kernel
  · have h : rising residualMillion = true := by decide +kernel
    exact (rising_chain _ h).pairwise.nodup

theorem covered_million {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hu : k ≤ 1000000)
    (hn : k ∉ residualMillion) : P (squareTriAt k) := by
  apply (classified (by omega : 2 ≤ k)).mpr
  rw [left_pell (by omega), right_pell]
  exact fun h => hn (failed_pair_in_remaining hk ho hu h windows all_linked all_checked)

theorem gap_358450_363188 {k : ℕ} (lo : 358450 ≤ k) (hi : k ≤ 363188) (ho : Odd k) :
    P (squareTriAt k) := by
  have gap : residualMillion.all (fun j => decide (j < 358450 ∨ 363188 < j)) = true :=
    by decide +kernel
  apply covered_million (by omega) ho (by omega)
  intro hk
  have h := of_decide_eq_true (List.all_eq_true.mp gap k hk)
  omega

#print axioms covered_million
#print axioms residual_million_size
#print axioms gap_358450_363188

-- The height-h binary tree consumes exactly 2^h exponent bits. Unlike a
-- linear recursion on the bits of P_n, the definition has logarithmic depth.
private def bitPower (q base : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, e, t => (t*t*base^(e%2))%q
  | h+1, e, t => bitPower q base h e (bitPower q base h (e / 2^(2^h)) t)

private theorem bitPower_spec (q base h e t : ℕ) :
    ((bitPower q base h e t : ℕ) : ZMod q) =
      (t : ZMod q)^(2^(2^h : ℕ) : ℕ) * (base : ZMod q)^(e % 2^(2^h : ℕ)) := by
  induction h generalizing e t with
  | zero => simp [bitPower, ZMod.natCast_mod, pow_two]
  | succ h ih =>
    rw [bitPower, ih, ih]
    have he : (2 : ℕ)^(2^(h+1) : ℕ) = 2^(2^h : ℕ)*2^(2^h : ℕ) := by
      rw [pow_succ (2:ℕ) h, Nat.mul_two, pow_add]
    rw [he]
    generalize (2:ℕ)^(2^h : ℕ) = b
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mod_mul, pow_add, Nat.mul_comm b (e/b%b)]
    ring

private theorem not_prime_of_bitPower {q h : ℕ} (hb : q < 2^(2^h : ℕ))
    (hw : bitPower q 2 h q 1 % q ≠ 2 % q) : ¬ q.Prime := by
  intro hq
  let _ : Fact q.Prime := ⟨hq⟩
  apply hw
  rw [← ZMod.natCast_eq_natCast_iff', bitPower_spec, Nat.mod_eq_of_lt hb, Nat.cast_one,
    one_pow, one_mul, ZMod.pow_card]

private theorem exactPell (n : ℕ) : (residue 0 n.bits).2 = pellAt n := by
  have h := residue_correct 0 n.bits
  have he : exponent n.bits = n := by rw [exponent, ← Nat.digits_two_eq_bits, Nat.ofDigits_digits]
  rw [he, pell_mod_coords] at h
  have hb : ((residue 0 n.bits).2 : ZMod 0) = (B n : ZMod 0) := congrArg QuadraticAlgebra.im h
  change ((residue 0 n.bits).2 : ℤ) = B n at hb
  change _ = (B n).natAbs
  rw [← hb, Int.natAbs_natCast]

private def fermatCheck (k : ℕ) : Bool :=
  let q := (residue 0 (2*k-1).bits).2
  let h := (3*k).log2 + 1
  decide (q < 2^(2^h : ℕ) ∧ bitPower q 2 h q 1 % q ≠ 2 % q)

private theorem fermatCheck_sound {k : ℕ} (hw : fermatCheck k = true) :
    ¬ (pellAt (2*k-1)).Prime := by
  simp only [fermatCheck, decide_eq_true_eq, exactPell] at hw
  exact not_prime_of_bitPower hw.1 hw.2

private def shortList : List ℕ :=
  [1041,1071,1191,1401,1911,2259,2721,2751,3351,3939,4005,4299,4431,4521,
   4641,5019,5745,5775,5985,6081,6411,6669,7821,8031,8181,8961,9771,9945]

set_option maxHeartbeats 4000000 in
private theorem short_checked : shortList.all fermatCheck = true := by
  simp only [shortList, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem short_cover :
    residualMillion.all (fun j => decide (10000 < j ∨ j ∈ shortList)) = true := by decide +kernel

noncomputable def unresolved : List ℕ := residualMillion.filter (fun j => decide (10000 < j))

theorem unresolved_size : unresolved.length = 1638 ∧ unresolved.Nodup := by
  exact ⟨by decide +kernel,residual_million_size.2.filter _⟩

theorem H2_million_reduction {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hu : k ≤ 1000000)
    (hp : (pellAt (2*k-1)).Prime) (hs : (pellAt (2*k+1)).Prime) : k ∈ unresolved := by
  have hr := failed_pair_in_remaining hk ho hu ⟨hp,hs⟩ windows all_linked all_checked
  have hc := of_decide_eq_true (List.all_eq_true.mp short_cover k hr)
  rcases hc with h|h
  · exact List.mem_filter.mpr ⟨hr,decide_eq_true h⟩
  exact (fermatCheck_sound (List.all_eq_true.mp short_checked k h) hp).elim

-- Check the exact list distributed alongside the proof.
noncomputable def publishedCases : List ℕ :=
  -- INSERT REMAINING INDICES

set_option maxRecDepth 10000 in
theorem published_cases_exact : publishedCases = unresolved := by decide +kernel

private theorem case_bounds {k : ℕ} (hk : k ∈ unresolved) :
    10449 ≤ k ∧ k ≤ 1000000 ∧ k % 6 = 3 := by
  have h : unresolved.all (fun j => decide (10449 ≤ j ∧ j ≤ 1000000 ∧ j % 6 = 3)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k hk)

theorem H2_through_10448 {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hu : k ≤ 10448) :
    ¬ ((pellAt (2*k-1)).Prime ∧ (pellAt (2*k+1)).Prime) := by
  rintro ⟨hp,hs⟩
  have := case_bounds (H2_million_reduction hk ho (by omega) hp hs)
  omega

private theorem no_wide_hit {n : ℕ} (hn : 33 ≤ n) (hp : (pellAt n).Prime) :
    ¬ TraceHit n 4294967296 := by
  rintro ⟨m,q,hm,hq,hs,ht⟩
  have hd := (trace_root_iff_pell_factor hq hs).mp ht
  have hh := Nat.mul_le_mul_right n hm
  have hb : q ≤ 4294967296*n+1 := by rcases hs with h|h <;> omega
  exact composite_of_wide_divisor (by omega) hq.two_le (.inr ⟨hn,hb⟩) hd hp

/-- The exact original H2 separates into the published finite list and
the large twin-index pairs that escape all tests through 2^32. -/
theorem H2_iff_after_million :
    OMA.R_oeis_a267297_R1.H2 ↔
      (∀ k ∈ publishedCases, ¬ ((pellAt (2*k-1)).Prime ∧ (pellAt (2*k+1)).Prime)) ∧
      (∀ k : ℕ, 1000000 < k → k % 6 = 3 → (2*k-1).Prime → (2*k+1).Prime →
        ¬ TraceHit (2*k-1) 4294967296 → ¬ TraceHit (2*k+1) 4294967296 →
        ¬ ((pellAt (2*k-1)).Prime ∧ (pellAt (2*k+1)).Prime)) := by
  rw [published_cases_exact]
  constructor
  · intro h
    constructor
    · intro k hk
      have := case_bounds hk
      exact h k (by omega) ⟨k/2, by omega⟩
    · intro k hk h6 _ _ _ _
      exact h k (by omega) ⟨k/2, by omega⟩
  · rintro ⟨hsmall,hlarge⟩
    apply H2_iff_after_trace_tests.mpr
    intro k hk h6 hp hs _ _ pair
    rcases le_or_gt k 1000000 with h|h
    · exact hsmall k (H2_million_reduction hk ⟨k/2,by omega⟩ h pair.1 pair.2) pair
    exact hlarge k h h6 hp hs (no_wide_hit (by omega) pair.1)
      (no_wide_hit (by omega) pair.2) pair

#print axioms unresolved_size
#print axioms H2_million_reduction
#print axioms published_cases_exact
#print axioms H2_through_10448
#print axioms H2_iff_after_million

end LeftToSolveLab.A267297
