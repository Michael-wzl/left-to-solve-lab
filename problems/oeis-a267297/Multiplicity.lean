import OMAStatements.S_oeis_a267297
import MathlibExt.NumberTheory.JacobiTwoSquareCount

open OMA.S_oeis_a267297

namespace LeftToSolveLab.A267297.Multiplicity

abbrev Ordered (N : ℕ) := {p : ℕ × ℕ // T p.1 + T p.2 = N}
abbrev Ascending (N : ℕ) := {p : Ordered N // p.val.1 < p.val.2}

def valid {N : ℕ} (p : Ascending N) : Prop :=
  0 < p.val.val.1 ∧ p.val.val.1 + 1 < p.val.val.2

/-- Unordered positive, nonconsecutive decompositions with the smaller index first. -/
noncomputable def count (N : ℕ) : ℕ := Nat.card {p : Ascending N // valid p}

theorem twice_T (i : ℕ) : 2 * T i = i * (i + 1) := by
  have h : 2 ∣ i * (i + 1) := by
    rcases Nat.even_or_odd i with he | ho
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by simpa using ho.add_one)) _
  exact Nat.mul_div_cancel' h

private theorem T_succ (i : ℕ) : T (i+1) = T i + i+1 := by
  nlinarith only [twice_T (i+1), twice_T i]

theorem strict_T : StrictMono T := strictMono_nat_of_lt_succ fun i => by rw [T_succ]; omega

private theorem le_T (i : ℕ) : i ≤ T i := by
  induction i with
  | zero => omega
  | succ i ih => rw [T_succ]; omega

instance (N : ℕ) : Finite (Ordered N) := by
  apply Finite.of_injective (fun p : Ordered N =>
    ((⟨p.val.1, by have := le_T p.val.1; have := p.property; omega⟩,
     ⟨p.val.2, by have := le_T p.val.2; have := p.property; omega⟩) : Fin (N+1) × Fin (N+1)))
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg (fun u => u.1.val) h) (congrArg (fun u => u.2.val) h))

private def oddCoord (neg : Bool) (i : ℕ) : ℤ :=
  if neg then -(2 * (i : ℤ) + 1) else 2 * (i : ℤ) + 1

private theorem oddCoord_sq (b : Bool) (i : ℕ) :
    oddCoord b i ^ 2 = 8 * (T i : ℤ) + 1 := by
  have h : 2 * (T i : ℤ) = (i : ℤ) * (i+1) := by exact_mod_cast twice_T i
  cases b <;> simp only [oddCoord, Bool.false_eq_true, if_false, if_true] <;> nlinarith

private theorem oddCoord_decode (x : ℤ) (hx : x % 2 = 1) :
    oddCoord (decide (x<0)) (x.natAbs/2) = x := by
  by_cases h : x < 0
  · simp [oddCoord, h, abs_of_neg h]; omega
  · simp [oddCoord, h, abs_of_nonneg (le_of_not_gt h)]; omega

private theorem oddCoord_parts (b : Bool) (n : ℕ) :
    decide (oddCoord b n < 0) = b ∧ (oddCoord b n).natAbs / 2 = n := by
  cases b <;> simp [oddCoord] <;> omega

private theorem odd_of_norm {x y : ℤ} {N : ℕ}
    (h : x^2 + y^2 = (8 * (N : ℤ) + 2)) : x%2 = 1 ∧ y%2 = 1 := by
  have sq_four (z : ℤ) : z^2 % 4 = if z%2=0 then 0 else 1 := by
    rcases (show z%2=0 ∨ z%2=1 by omega) with hz|hz
    · rw [if_pos hz, show z = 2*(z/2) by omega]
      ring_nf
      omega
    · rw [if_neg (by omega), show z = 2*(z/2)+1 by omega]
      ring_nf
      omega
  have hm := congrArg (· % 4) h
  rw [Int.add_emod (x^2), sq_four, sq_four] at hm
  split_ifs at hm <;> omega

private abbrev Signed (J : ℕ) := {p : ℤ × ℤ // p.1^2+p.2^2 = (J : ℤ)}

private def signedEquiv (N : ℕ) : (Bool × Bool) × Ordered N ≃ Signed (8*N+2) where
  toFun p := ⟨(oddCoord p.1.1 p.2.val.1, oddCoord p.1.2 p.2.val.2), by
    have h : (T p.2.val.1 : ℤ) + T p.2.val.2 = N := by exact_mod_cast p.2.property
    dsimp; rw [oddCoord_sq, oddCoord_sq]; linarith⟩
  invFun p :=
    let x := p.val.1
    let y := p.val.2
    let i := x.natAbs/2
    let j := y.natAbs/2
    let bx := decide (x<0)
    let by' := decide (y<0)
    ((bx, by'), ⟨(i,j), by
      have hn : x^2+y^2=8*(N:ℤ)+2 := by exact_mod_cast p.property
      obtain ⟨hx,hy⟩ := odd_of_norm hn
      have e := oddCoord_sq bx i
      have f := oddCoord_sq by' j
      rw [oddCoord_decode x hx] at e
      rw [oddCoord_decode y hy] at f
      dsimp only
      exact_mod_cast (show (T i : ℤ) + T j = N by linarith)⟩)
  left_inv p := by
    rcases p with ⟨⟨bx,by'⟩,⟨⟨i,j⟩,h⟩⟩
    apply Prod.ext
    · exact Prod.ext (oddCoord_parts bx i).1 (oddCoord_parts by' j).1
    · exact Subtype.ext (Prod.ext (oddCoord_parts bx i).2 (oddCoord_parts by' j).2)
  right_inv p := by
    have h : p.val.1^2 + p.val.2^2 = 8*(N:ℤ)+2 := by exact_mod_cast p.property
    obtain ⟨hx,hy⟩ := odd_of_norm h
    exact Subtype.ext (Prod.ext (oddCoord_decode _ hx) (oddCoord_decode _ hy))

private theorem no_diag {s : ℕ} (hs : 0 < s) (i : ℕ) : T i + T i ≠ s^2 := by
  intro h
  by_cases hi : s ≤ i
  · have hh := Nat.pow_le_pow_left hi 2
    nlinarith only [twice_T i, h, hh, hi, hs]
  · have hh := Nat.pow_le_pow_left (show i+1 ≤ s by omega) 2
    nlinarith only [twice_T i, h, hh]

private def flip {N : ℕ} (p : Ordered N) : Ordered N :=
  ⟨(p.val.2,p.val.1), (Nat.add_comm _ _).trans p.property⟩

private theorem orient_lt {s : ℕ} (hs : 0 < s) (p : Ordered (s^2))
    (h : ¬ p.val.1 < p.val.2) : p.val.2 < p.val.1 := by
  have hn : p.val.1 ≠ p.val.2 := by
    intro he
    exact no_diag hs _ (he ▸ p.property)
  omega

private def orderEquiv {s : ℕ} (hs : 0 < s) : Bool × Ascending (s^2) ≃ Ordered (s^2) where
  toFun p := if p.1 then flip p.2.val else p.2.val
  invFun p := if h : p.val.1 < p.val.2 then (false, ⟨p,h⟩)
    else (true, ⟨flip p, orient_lt hs p h⟩)
  left_inv := by
    rintro ⟨b, ⟨p,h⟩⟩
    cases b <;> simp [flip,h,not_lt_of_gt h]
  right_inv p := by
    by_cases h : p.val.1 < p.val.2 <;> simp [h,flip]

private theorem adjacent_sum (i : ℕ) : T i + T (i+1) = (i+1)^2 := by
  nlinarith only [twice_T i, twice_T (i+1)]

private def zeroPair {s t : ℕ} (hs : 2 ≤ s) (ht : T t = s^2) : Ascending (s^2) :=
  ⟨⟨(0,t), by simpa [T] using ht⟩, by
    change 0 < t
    by_contra! he
    obtain rfl : t = 0 := by omega
    change 0 = s^2 at ht
    nlinarith⟩

private def adjPair {s : ℕ} (hs : 2 ≤ s) : Ascending (s^2) :=
  ⟨⟨(s-1,s), by simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using adjacent_sum (s-1)⟩,
    by change s-1 < s; omega⟩

private noncomputable def excludedEquiv {s t : ℕ} (hs : 2 ≤ s) (ht : T t = s^2) :
    Bool ≃ {p : Ascending (s^2) // ¬ valid p} := by
  let f : Bool → {p : Ascending (s^2) // ¬ valid p}
    | false => ⟨zeroPair hs ht, by simp [valid,zeroPair]⟩
    | true => ⟨adjPair hs, by simp [valid,adjPair]; omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have e := congrArg (fun v : {p : Ascending (s^2) // ¬ valid p} => v.val.val.val.1) h
    cases a <;> cases b <;> simp_all [f,zeroPair,adjPair] <;> omega
  · rintro ⟨⟨⟨⟨i,j⟩,h⟩,hij⟩,hbad⟩
    change T i + T j = s^2 at h
    change i < j at hij
    change ¬ (0 < i ∧ i+1 < j) at hbad
    by_cases hi : i = 0
    · subst i
      have he : j = t := strict_T.injective (by simpa [T] using h.trans ht.symm)
      subst j
      exact ⟨false,rfl⟩
    · have e : j = i+1 := by omega
      subst j
      have eqs : i+1 = s := by nlinarith only [(adjacent_sum i).symm.trans h]
      refine ⟨true, Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))⟩
      · change s-1 = i; omega
      · exact eqs.symm

private theorem ordered_card {s t : ℕ} (hs : 2 ≤ s) (ht : T t = s^2) :
    Nat.card (Ordered (s^2)) = 2 * (count (s^2)+2) := by
  classical
  have a := Nat.card_congr (orderEquiv (by omega : 0 < s))
  have b := Nat.card_congr (Equiv.sumCompl (@valid (s^2)))
  have c := Nat.card_congr (excludedEquiv hs ht)
  rw [Nat.card_prod] at a
  rw [Nat.card_sum] at b
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool] at c
  change Nat.card Bool * Nat.card (Ascending (s^2)) = _ at a
  rw [show Nat.card Bool = 2 by simp] at a
  change count (s^2) + Nat.card {p : Ascending (s^2) // ¬valid p} = _ at b
  rw [← c] at b
  rw [← a, ← b]

private theorem chi_of_dvd {s d : ℕ} (hd : d ∣ 4*s^2+1) : ZMod.χ₄ d = 1 := by
  induction d using Nat.recOnMul with
  | zero => simp at hd
  | one => simp
  | prime p hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.natCast_eq_zero_iff (4*s^2+1) p).2 hd
    push_cast at hz
    have hs' : ((2:ZMod p)*s)^2 = -1 := by linear_combination hz
    have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs'
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by rintro rfl; omega)
    apply ZMod.χ₄_nat_one_mod_four
    omega
  | mul a b ha hb =>
    rw [Nat.cast_mul, map_mul, ha ((dvd_mul_right a b).trans hd),
      hb ((dvd_mul_left b a).trans hd), one_mul]

/-- For every square triangular value with square root at least two. -/
theorem count_divisors {s t : ℕ} (hs : 2 ≤ s) (ht : T t = s^2) :
    2*(count (s^2)+2) = (4*s^2+1).divisors.card := by
  classical
  let M := 4*s^2+1
  let J := 8*s^2+2
  have hχ : SumSquares.divChiSum M = M.divisors.card := by
    unfold SumSquares.divChiSum
    simp only [Finset.sum_congr rfl (fun d (hd : d ∈ M.divisors) =>
      chi_of_dvd (Nat.dvd_of_mem_divisors hd)), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : Nat.Coprime 2 M := Nat.coprime_two_left.mpr ⟨2*s^2,by dsimp [M]; ring⟩
  have h2 : SumSquares.divChiSum 2 = 1 := by
    simpa using SumSquares.divChiSum_prime_pow_two 1
  have hr := SumSquares.representationNumber_two_jacobi_count J (by dsimp [J]; omega)
  change _ = 4*SumSquares.divChiSum J at hr
  have hj : J = 2*M := by dsimp [J,M]; ring
  nth_rw 2 [hj] at hr
  rw [SumSquares.divChiSum_mul_of_coprime hc,
    h2,one_mul,hχ] at hr
  have e := Nat.card_congr (signedEquiv (s^2))
  rw [Nat.card_prod,Nat.card_prod,ordered_card hs ht] at e
  rw [SumSquares.representationNumber_two_eq, ← Nat.card_eq_fintype_card] at hr
  change Nat.card Bool * Nat.card Bool * (2 * (count (s^2)+2)) = Nat.card (Signed J) at e
  rw [show Nat.card Bool = 2 by simp] at e
  change (Nat.card (Signed J) : ℤ) = 4 * (M.divisors.card : ℤ) at hr
  change 2 * (count (s^2)+2) = M.divisors.card
  omega

/-- Divisors of a nonsquare occur in distinct complementary pairs. -/
theorem even_divisors {n : ℕ} (hn : n ≠ 0) (hs : ¬ IsSquare n) : Even n.divisors.card := by
  classical
  by_contra h
  apply hs
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p / 2 * 2 = n.factorization p := by
    have d : n.factorization p + 1 ∣ n.divisors.card := by
      rw [Nat.card_divisors hn]
      exact Finset.dvd_prod_of_mem _ hp
    by_contra h'
    have h2 : 2 ∣ n.factorization p + 1 := by omega
    exact h (even_iff_two_dvd.mpr (h2.trans d))
  refine ⟨∏ p ∈ n.primeFactors, p^(n.factorization p / 2), ?_⟩
  rw [← sq, ← Finset.prod_pow]
  apply (Nat.prod_primeFactors_pow_factorization hn).trans
  exact Finset.prod_congr rfl fun p hp => by rw [←pow_mul,he p hp]

/-- Positive multiplicity agrees with the official membership predicate on square triangular inputs. -/
theorem positive_iff {N : ℕ} (hN : sqTri N) : 0 < count N ↔ P N := by
  constructor
  · intro h
    obtain ⟨⟨⟨⟨⟨⟨i,j⟩,h⟩,_⟩,hv⟩⟩,_⟩ := Nat.card_pos_iff.mp h
    change 0 < i ∧ i+1 < j at hv
    exact ⟨hN,i,j,by omega,by omega,by omega,by omega,h⟩
  · rintro ⟨_,i,j,hi,hj,hij,hji,hs⟩
    have he : i ≠ j := by
      rintro rfl
      obtain ⟨s,h⟩ := hN.1
      rw [←sq] at h
      have ht := strict_T.monotone hi
      change 1 ≤ T i at ht
      have hpos : 0 < s := by
        by_contra! hz
        obtain rfl : s = 0 := by omega
        change N = 0 at h
        omega
      exact no_diag hpos i (hs.trans h)
    apply Nat.card_pos_iff.mpr
    refine ⟨?_,inferInstance⟩
    by_cases h : i < j
    · exact ⟨⟨⟨⟨(i,j),hs⟩,h⟩,hi,by change i+1 < j; omega⟩⟩
    · exact ⟨⟨⟨⟨(j,i),(Nat.add_comm _ _).trans hs⟩,by change j < i; omega⟩,
        hj,by change j+1 < i; omega⟩⟩

end LeftToSolveLab.A267297.Multiplicity
