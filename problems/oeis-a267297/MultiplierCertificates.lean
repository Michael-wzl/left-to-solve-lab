/- The replay script supplies blocks of integer triples (k, n, q).
The kernel checks the indices, both previous tests, and divisibility directly. -/
open OMA.S_oeis_a267297
open OMA.R_oeis_a267297_R1

namespace LeftToSolveLab.A267297

private def residue (q : ℕ) : List Bool → ℕ × ℕ
  | [] => (1,0)
  | bit :: bits =>
    let z := residue q bits
    let x := z.1*z.1 + 2*z.2*z.2
    let y := 2*z.1*z.2
    if bit then ((x+2*y)%q, (x+y)%q) else (x%q,y%q)

private def exponent (bits : List Bool) : ℕ :=
  Nat.ofDigits 2 (bits.map fun b => bif b then 1 else 0)

private theorem residue_correct (q : ℕ) (bits : List Bool) :
    (⟨((residue q bits).1 : ZMod q), ((residue q bits).2 : ZMod q)⟩ : PellMod.Extension q) =
      (1 + PellMod.sqrtTwo q) ^ exponent bits := by
  induction bits with
  | nil =>
    ext <;> simp [residue, exponent, PellMod.Extension, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
  | cons bit bits ih =>
    have h : exponent (bit :: bits) = (if bit then 1 else 0) + 2*exponent bits := by
      cases bit <;> simp [exponent, Nat.ofDigits_cons]
    rw [h, pow_add, two_mul, pow_add, ← ih]
    cases bit <;> ext <;>
      simp [residue, PellMod.Extension, PellMod.sqrtTwo, ZMod.natCast_mod,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

private theorem residue_iff_dvd (n q : ℕ) :
    (residue q n.bits).2 % q = 0 ↔ q ∣ pellAt n := by
  have h := residue_correct q n.bits
  have he : exponent n.bits = n := by rw [exponent, ← Nat.digits_two_eq_bits, Nat.ofDigits_digits]
  rw [he, pell_mod_coords] at h
  have hb : ((residue q n.bits).2 : ZMod q) = (B n : ZMod q) := congrArg QuadraticAlgebra.im h
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hb,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast

-- Once t < n ≤ t², a single gcd with t! tests for all small divisors.
private theorem prime_gcd_iff {n t : ℕ} (hl : t < n) (ht : 2 ≤ t)
    (hu : n ≤ t*t) : n.gcd (Nat.factorial t) = 1 ↔ n.Prime := by
  constructor
  · intro hg
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hs hdn
    have hbound : d ≤ t := by nlinarith [Nat.le_sqrt.mp hs]
    have hd1 := Nat.dvd_gcd hdn (Nat.dvd_factorial (by omega) hbound)
    rw [hg, Nat.dvd_one] at hd1
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (not_le.mpr hl))

private def primeCheck (n : ℕ) : Bool :=
  if n ≤ 45 then decide n.Prime
  else if n ≤ 2001 then decide (n.gcd (Nat.factorial 45) = 1)
  else decide (n.gcd (Nat.factorial 2001) = 1)

private theorem primeCheck_iff {n : ℕ} (hu : n ≤ 4000001) :
    primeCheck n = true ↔ n.Prime := by
  unfold primeCheck
  split
  · simp only [decide_eq_true_eq]
  · split <;> rw [decide_eq_true_eq] <;> apply prime_gcd_iff <;> omega

private def validRow (r : ℕ × ℕ × ℕ) : Bool :=
  let (k,n,q) := r
  decide (7 ≤ k ∧ k ≤ 1000000 ∧ k % 6 = 3 ∧ (n = 2*k-1 ∨ n = 2*k+1) ∧
    primeCheck (2*k-1) = true ∧ primeCheck (2*k+1) = true ∧ primeCheck (4*k+1) ≠ true ∧
    (residue (12*k-7) (2*k-1).bits).2 % (12*k-7) ≠ 0 ∧
    2 ≤ q ∧ q ≤ 1024*n+1 ∧ (residue q n.bits).2 % q = 0)

def AdditionalCase (k : ℕ) : Prop :=
  7 ≤ k ∧ k ≤ 1000000 ∧ k % 6 = 3 ∧ (2*k-1).Prime ∧ (2*k+1).Prime ∧ ¬(4*k+1).Prime ∧
    ((12*k-7).Prime → ¬ ∃ t : ZMod (12*k-7), t^3+3*t-2=0) ∧
    (TraceHit (2*k-1) 1024 ∨ TraceHit (2*k+1) 1024) ∧ P (squareTriAt k)

private theorem row_correct {k n q : ℕ} (hr : validRow (k,n,q) = true) :
    AdditionalCase k := by
  simp only [validRow, decide_eq_true_eq] at hr
  obtain ⟨hk,hmax,h6,hn,hpc,hsc,h4,h6p,hq,hsize,hmod⟩ := hr
  have hp := (primeCheck_iff (n:=2*k-1) (by omega)).mp hpc
  have hs := (primeCheck_iff (n:=2*k+1) (by omega)).mp hsc
  have h4c := mt (primeCheck_iff (n:=4*k+1) (by omega)).mpr h4
  have hd := (residue_iff_dvd n q).mp hmod
  have hit : TraceHit n 1024 := by
    have hprime : n.Prime := hn.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hs)
    have ho : Odd n := ⟨(n-1)/2,by omega⟩
    obtain ⟨r,hr,hrq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    exact (trace_hit_iff_small_factor hprime ho _).mpr
      ⟨r,hr,hrq.trans hd,(Nat.le_of_dvd (by omega) hrq).trans hsize⟩
  have pair : TraceHit (2*k-1) 1024 ∨ TraceHit (2*k+1) 1024 := by
    rcases hn with hn|hn
    · left; rwa [← hn]
    · right; rwa [← hn]
  refine ⟨hk,hmax,h6,hp,hs,h4c,?_,pair,membership_of_trace_hit hk pair⟩
  intro hprime ht
  exact h6p ((residue_iff_dvd _ _).mpr ((cubic_root_iff_lower_factor h6 hprime).mp ht))

-- Keep the higher depth local to the large finite certificate.
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- INSERT CERTIFICATE BLOCKS

private theorem blocks_valid : blocks.all (fun b => b.all validRow) = true := by
  -- Release the kernel's reduction cache between blocks.
  simp only [blocks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def rising : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x < y) && rising (y :: xs)

private theorem rising_chain : ∀ l : List ℕ, rising l = true → List.IsChain (· < ·) l
  | [], _ => .nil
  | [_], _ => .singleton _
  | x :: y :: xs, h => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, rising_chain (y :: xs) h.2⟩

/-- There are at least 2354 distinct, previously surviving twin-index pairs
through k = 10^6 for which the multiplier tests certify membership. -/
theorem additional_cases_2354 :
    ∃ ks : List ℕ, ks.length = 2354 ∧ ks.Nodup ∧
      (ks.filter (fun k => k % 30 == 21)).length = 977 ∧
      (ks.filter (fun k => decide (140000 < k))).length = 1888 ∧
      ∀ k ∈ ks, AdditionalCase k := by
  refine ⟨blocks.flatten.map Prod.fst, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · have h : rising (blocks.flatten.map Prod.fst) = true := by decide +kernel
    exact (rising_chain _ h).pairwise.nodup
  · decide +kernel
  · decide +kernel
  · intro k hk
    obtain ⟨⟨k,n,q⟩,hr,rfl⟩ := List.mem_map.mp hk
    obtain ⟨b,hb,hrow⟩ := List.mem_flatten.mp hr
    exact row_correct (List.all_eq_true.mp (List.all_eq_true.mp blocks_valid b hb) _ hrow)

private def familyRow (r : ℕ × ℕ × ℕ) : Bool :=
  decide (r.1 % 30 = 21 ∧ r.2.1 = 2*r.1-1 ∧ r.2.2 = 8*(2*r.1-1)+1)

/-- In this progression the single test with m = 8 on the lower side
certifies at least 127 distinct pairs with both ordinary indices prime. -/
theorem family_cases_127 :
    ∃ ks : List ℕ, ks.length = 127 ∧ ks.Nodup ∧ ∀ k ∈ ks, AdditionalCase k ∧
      k % 30 = 21 ∧ (8*(2*k-1)+1).Prime ∧ 8*(2*k-1)+1 ∣ pellAt (2*k-1) := by
  refine ⟨(blocks.flatten.filter familyRow).map Prod.fst, ?_, ?_, ?_⟩
  · decide +kernel
  · have h : rising ((blocks.flatten.filter familyRow).map Prod.fst) = true := by decide +kernel
    exact (rising_chain _ h).pairwise.nodup
  · intro k hk
    obtain ⟨⟨k,n,q⟩,hr,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hr,hf⟩ := List.mem_filter.mp hr
    simp only [familyRow, decide_eq_true_eq] at hf
    obtain ⟨h30,rfl,rfl⟩ := hf
    obtain ⟨b,hb,hrow⟩ := List.mem_flatten.mp hr
    have hv := List.all_eq_true.mp (List.all_eq_true.mp blocks_valid b hb) _ hrow
    have hc := row_correct hv
    simp only [validRow, decide_eq_true_eq] at hv
    obtain ⟨_,_,_,_,_,_,_,_,h2,_,hmod⟩ := hv
    have hd := (residue_iff_dvd _ _).mp hmod
    refine ⟨hc,h30,?_,hd⟩
    obtain ⟨_,_,h6,hp,_,_,hold,_⟩ := hc
    -- A proper prime divisor of 8p+1 would have triggered the earlier cubic.
    obtain ⟨r,hr,hrq⟩ := Nat.exists_prime_and_dvd (by omega : 8*(2*k-1)+1 ≠ 1)
    rcases (Nat.le_of_dvd (by omega) hrq).eq_or_lt with he|lt
    · rwa [← he]
    obtain ⟨hprime,ht⟩ := (short_lower_factor_iff h6 hp).mp ⟨r,hr,hrq.trans hd,lt⟩
    exact (hold hprime ht).elim

#print axioms additional_cases_2354
#print axioms family_cases_127

end LeftToSolveLab.A267297
