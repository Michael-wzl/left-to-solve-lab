/- Appended to the pinned R1 reduction after OddPellIndices.lean. -/
open OMA.S_oeis_a267297
open OMA.R_oeis_a267297_R1

namespace LeftToSolveLab.A267297

private theorem pell_eval_sqrt {K : Type*} [Field K] {w : K} (hw : w^2 = 2) (n : ℕ) :
    (1+w)^n = (A n : K) + (B n : K)*w := by
  induction n with
  | zero =>
    rw [show A 0 = 1 by rfl, show B 0 = 0 by rfl]
    simp
  | succ n ih =>
    rw [pow_succ,ih,(AB_next n).1,(AB_next n).2]
    push_cast
    linear_combination (B n : K)*hw

/-- A fixed polynomial for each multiplier m, valid for both signs
and without requiring n to be prime or coprime to m. -/
theorem trace_root_iff_pell_factor {q m n : ℕ} (hq : q.Prime) (hs : PellTrace.Shape q m n) :
    PellTrace.HasRoot q m ↔ q ∣ pellAt n := by
  let _ : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (show 0 < 2 by decide)
  have h2 : (2 : K) ≠ 0 := by
    intro he
    have hd := (CharP.cast_eq_zero_iff K q 2).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hq.two_le
    rcases hs with h|h <;> omega
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hw
    exact h2 hw.symm
  rw [PellTrace.root_iff hs hw, pell_eval_sqrt hw, sub_eq_add_neg,
    pell_eval_sqrt (show (-w)^2 = 2 by rw [neg_sq,hw])]
  have he : (A n : K) + (B n : K)*w = (A n : K) + (B n : K)*(-w) ↔ (B n : K) = 0 := by
    constructor
    · intro hh
      have hz : 2*w*(B n : K) = 0 := by linear_combination hh
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2 hw0)
    · intro hz
      rw [hz,zero_mul,zero_mul]
  rw [he, CharP.intCast_eq_zero_iff K q]
  exact Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast

/-- A hit uses only a prime of the correct shape and a root modulo that prime. -/
def TraceHit (n bound : ℕ) : Prop :=
  ∃ m q : ℕ, m ≤ bound ∧ q.Prime ∧ PellTrace.Shape q m n ∧ PellTrace.HasRoot q m

/-- At an odd prime index n the tests through B find a factor exactly when
there is a prime divisor of P_n at most B*n+1. -/
theorem trace_hit_iff_small_factor {n : ℕ} (hn : n.Prime) (ho : Odd n) (bound : ℕ) :
    TraceHit n bound ↔ ∃ q : ℕ, q.Prime ∧ q ∣ pellAt n ∧ q ≤ bound*n+1 := by
  constructor
  · rintro ⟨m,q,hm,hq,hs,ht⟩
    refine ⟨q,hq,(trace_root_iff_pell_factor hq hs).mp ht,?_⟩
    have := Nat.mul_le_mul_right n hm
    rcases hs with hs|hs <;> omega
  · rintro ⟨q,hq,hd,hb⟩
    have hshape : ∃ m, PellTrace.Shape q m n := by
      rcases prime_pell_factor_congruences hn ho hq hd with ⟨h1,m,hm⟩ | ⟨h5,m,hm⟩
      · have := hq.two_le
        exact ⟨m,.inl ⟨h1,by rw [Nat.mul_comm]; omega⟩⟩
      · exact ⟨m,.inr ⟨h5,by rw [Nat.mul_comm]; omega⟩⟩
    obtain ⟨m,hs⟩ := hshape
    refine ⟨m,q,?_,hq,hs,(trace_root_iff_pell_factor hq hs).mpr hd⟩
    by_contra! hlt
    have hg := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hg
    have := hn.two_le
    obtain ⟨a,ha⟩ := ho
    rcases hs with hs|hs <;> omega

private theorem pell_over_1024 (i : ℕ) :
    1025 ≤ A (i+13) ∧ 1024*((i:ℤ)+13)+1 < B (i+13) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := AB_next (i+13)
    change 1025 ≤ A (i+13+1) ∧ 1024*((i:ℤ)+1+13)+1 < B (i+13+1)
    omega

private theorem composite_of_small_divisor {n q : ℕ} (hn : 13 ≤ n) (hq : 2 ≤ q)
    (hsize : q ≤ 1024*n+1) (hd : q ∣ pellAt n) : ¬ (pellAt n).Prime := by
  have hl := (pell_over_1024 (n-13)).2
  rw [show n-13+13=n by omega] at hl
  have hb : (pellAt n : ℤ) = B n := Int.natAbs_of_nonneg (AB_pos _).2
  exact Nat.not_prime_of_dvd_of_lt hd hq (by omega)

theorem composite_of_trace_hit {n : ℕ} (hn : 13 ≤ n) (hit : TraceHit n 1024) :
    ¬ (pellAt n).Prime := by
  obtain ⟨m,q,hm,hq,hs,ht⟩ := hit
  have hd := (trace_root_iff_pell_factor hq hs).mp ht
  have := Nat.mul_le_mul_right n hm
  apply composite_of_small_divisor hn hq.two_le _ hd
  rcases hs with hs|hs <;> omega

theorem membership_of_trace_hit {k : ℕ} (hk : 7 ≤ k)
    (hit : TraceHit (2*k-1) 1024 ∨ TraceHit (2*k+1) 1024) : P (squareTriAt k) := by
  apply (classified (by omega : 2 ≤ k)).mpr
  rw [left_pell (by omega),right_pell]
  rintro ⟨hl,hr⟩
  rcases hit with hit|hit
  · exact composite_of_trace_hit (by omega) hit hl
  · exact composite_of_trace_hit (by omega) hit hr

/-- An exact reduction of H2 after all tests with m ≤ 1024. -/
theorem H2_iff_after_trace_tests :
    OMA.R_oeis_a267297_R1.H2 ↔
      ∀ k : ℕ, 7 ≤ k → k % 6 = 3 → (2*k-1).Prime → (2*k+1).Prime →
        ¬ TraceHit (2*k-1) 1024 → ¬ TraceHit (2*k+1) 1024 →
        ¬ ((pellAt (2*k-1)).Prime ∧ (pellAt (2*k+1)).Prime) := by
  constructor
  · intro h k hk h6 _ _ _ _
    exact h k hk ⟨(k-1)/2,by omega⟩
  · intro h
    apply H2_iff_remaining_indices.mpr
    intro k hk h6 hp hs _ _ pair
    exact h k hk h6 hp hs (fun hit => composite_of_trace_hit (by omega) hit pair.1)
      (fun hit => composite_of_trace_hit (by omega) hit pair.2) pair

open Polynomial.Chebyshev in
private theorem check_eight {q : ℕ} {x : ZMod q}
    (hx : ((x^2-2)^2-2)^2-2 = -6) : PellTrace.HasRoot q 8 := by
  refine ⟨x, ?_⟩
  change (C (ZMod q) (2*(2*2))).eval x = -6
  simpa only [C_mul,Polynomial.eval_comp,C_two,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat] using hx

open Polynomial.Chebyshev in
private theorem check_eighteen {q : ℕ} {x : ZMod q}
    (hx : ((x^3-3*x)^3-3*(x^3-3*x))^2-2 = -6) : PellTrace.HasRoot q 18 := by
  have h3 : C (ZMod q) 3 = Polynomial.X^3-3*Polynomial.X := by
    rw [show (3:ℤ) = 1+2 by decide, C_add_two,
      show (1:ℤ)+1=2 by decide,C_two,C_one]
    ring
  refine ⟨x, ?_⟩
  change (C (ZMod q) (2*(3*3))).eval x = -6
  simpa only [C_mul,Polynomial.eval_comp,C_two,h3,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_mul] using hx

/-- Both old candidates are multiples of five on this progression. Three
iterations of t ↦ t²-2 suffice to certify the new divisor. -/
theorem family_21_mod_30 {k q : ℕ} (hk : k % 30 = 21)
    (he : q = 8*(2*k-1)+1) (hq : q.Prime) {t : ZMod q}
    (ht : ((t^2-2)^2-2)^2-2 = -6) :
    ¬ (4*k+1).Prime ∧ ¬ (12*k-7).Prime ∧ q ∣ pellAt (2*k-1) ∧ P (squareTriAt k) := by
  have hs : PellTrace.Shape q 8 (2*k-1) := .inl ⟨by omega,he.symm⟩
  have root := check_eight ht
  have hit : TraceHit (2*k-1) 1024 := ⟨8,q,by decide,hq,hs,root⟩
  exact ⟨Nat.not_prime_of_dvd_of_lt (by omega : 5 ∣ 4*k+1) (by decide) (by omega),
    Nat.not_prime_of_dvd_of_lt (by omega : 5 ∣ 12*k-7) (by decide) (by omega),
    (trace_root_iff_pell_factor hq hs).mp root,
    membership_of_trace_hit (by omega) (.inl hit)⟩

theorem family_example_146631 :
    (293261 : ℕ).Prime ∧ (293263 : ℕ).Prime ∧ ¬ (586525 : ℕ).Prime ∧
    ¬ (1759565 : ℕ).Prime ∧ 2346089 ∣ pellAt 293261 ∧ P (squareTriAt 146631) := by
  exact ⟨by norm_num, by norm_num,
    family_21_mod_30 (k:=146631) (q:=2346089) (t:=390068)
      (by decide) (by decide) (by norm_num) (by decide +kernel)⟩

/-- Both previous candidates are composite. The new divisor is 8p+1. -/
theorem split_example_144555 :
    (289109 : ℕ).Prime ∧ (289111 : ℕ).Prime ∧ ¬ (578221 : ℕ).Prime ∧
    ¬ (1734653 : ℕ).Prime ∧ 2312873 ∣ pellAt 289109 ∧ P (squareTriAt 144555) := by
  have hq : (2312873 : ℕ).Prime := by norm_num
  have hs : PellTrace.Shape 2312873 8 289109 := .inl ⟨by decide,by decide⟩
  have ht := check_eight (q:=2312873) (x:=1008607) (by decide +kernel)
  have hit : TraceHit 289109 1024 := ⟨8,2312873,by decide,hq,hs,ht⟩
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    (trace_root_iff_pell_factor hq hs).mp ht,
    membership_of_trace_hit (k:=144555) (by decide) (.inl hit)⟩

/-- The inert prime 18s-1 gives a divisor beyond both earlier bounds. -/
theorem inert_example_142065 :
    (284129 : ℕ).Prime ∧ (284131 : ℕ).Prime ∧ ¬ (568261 : ℕ).Prime ∧
    ¬ (1704773 : ℕ).Prime ∧ 5114357 ∣ pellAt 284131 ∧ P (squareTriAt 142065) := by
  have hq : (5114357 : ℕ).Prime := by norm_num
  have hs : PellTrace.Shape 5114357 18 284131 := .inr ⟨by decide,by decide⟩
  have ht := check_eighteen (q:=5114357) (x:=1819994) (by decide +kernel)
  have hit : TraceHit 284131 1024 := ⟨18,5114357,by decide,hq,hs,ht⟩
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    (trace_root_iff_pell_factor hq hs).mp ht,
    membership_of_trace_hit (k:=142065) (by decide) (.inr hit)⟩

#print axioms family_21_mod_30
#print axioms family_example_146631
#print axioms split_example_144555
#print axioms inert_example_142065
#print axioms trace_root_iff_pell_factor
#print axioms trace_hit_iff_small_factor
#print axioms composite_of_trace_hit
#print axioms membership_of_trace_hit
#print axioms H2_iff_after_trace_tests


/-- Build an odd common multiple of the first M+1 odd numbers. -/
private theorem odd_multiple (M : ℕ) :
    ∃ b : ℕ, Odd b ∧ ∀ i ≤ M, 2*i+1 ∣ b := by
  induction M with
  | zero =>
    refine ⟨1, ⟨0,rfl⟩, ?_⟩
    intro i hi
    rw [show i=0 by omega]
  | succ M ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨b*(2*(M+1)+1),hb.mul ⟨M+1,rfl⟩,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with h'|h'
    · rw [h']
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (h i (by omega)) _

private theorem progression_prime {b : ℕ} (hb : 3 ∣ b) (hbpos : 0 < b)
    (right : Bool) (L : ℕ) :
    ∃ k > L, b ∣ k ∧ Odd (k/b) ∧ b < k ∧ 4*b+1 ∣ 4*k+1 ∧
      (if right then 2*k+1 else 2*k-1).Prime := by
  let a := if right then 2*b+1 else 2*b-1
  let M := 4*b*(4*b+1)
  have hc : Nat.Coprime a M := by
    apply Nat.isCoprime_iff_coprime.mp
    obtain ⟨d,hd⟩ := hb
    cases right
    · refine ⟨-(d:ℤ)*(8*b+6)-1,d,?_⟩
      change _ * ((2*b-1 : ℕ) : ℤ) + _ * ((4*b*(4*b+1) : ℕ) : ℤ) = _
      rw [Nat.cast_sub (by omega : 1 ≤ 2*b)]
      push_cast
      rw [hd]
      push_cast
      ring
    · refine ⟨1+(b:ℤ)*(8*b-2),-(b:ℤ),?_⟩
      change _ * ((2*b+1 : ℕ) : ℤ) + _ * ((4*b*(4*b+1) : ℕ) : ℤ) = _
      push_cast
      ring
  obtain ⟨p,hp,prime,mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2*(L+b)+2) (show M ≠ 0 by dsimp [M]; positivity) hc
  have hle : a ≤ p := by dsimp [a]; split <;> omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hle).mp mod.symm
  let t := 2*(4*b+1)*j+1
  let k := b*t
  have hkp : 2*k = M*j + 2*b := by dsimp [k,t,M]; ring
  have he : (if right then 2*k+1 else 2*k-1) = p := by
    cases right <;> simp [a] at hj hle ⊢ <;> omega
  have ht : Odd t := ⟨(4*b+1)*j,by dsimp [t]; ring⟩
  refine ⟨k,?_,dvd_mul_right b t,?_,?_,?_,he.symm ▸ prime⟩
  · split at he <;> omega
  · rw [show k=b*t by rfl, Nat.mul_div_cancel_left t hbpos]
    exact ht
  · split at he <;> omega
  · exact ⟨8*b*j+1,by dsimp [k,t]; ring⟩

private theorem no_linear_prime {M k m q n : ℕ} (hk : 7 ≤ k) (hko : Odd k)
    (hall : ∀ i ≤ M, 2*i+1 ∣ k) (h4 : ¬(4*k+1).Prime)
    (hn : n = 2*k-1 ∨ n = 2*k+1) (hm : m ≤ M)
    (hs : PellTrace.Shape q m n) : ¬ q.Prime := by
  intro hp
  have hq := hp.two_le
  have ho : Odd n := ⟨(n-1)/2, by omega⟩
  have he : Even m := by
    by_contra hc
    have hodd := (Nat.not_even_iff_odd.mp hc).mul ho
    obtain ⟨v,hv⟩ := hodd
    rcases hs with h|h <;> omega
  obtain ⟨i,hi⟩ := he
  have h3 : 3 ≤ m := by
    by_contra! hc
    obtain ⟨u,hu⟩ := hko
    have ht : m=0 ∨ m=2 := by omega
    have heq : q = 4*k+1 := by
      rcases ht with ht|ht <;> rcases hs with hs|hs <;> rw [ht] at hs <;> omega
    exact h4 (heq ▸ hp)
  have hm1 : m-1 ∣ k := by
    rw [show m-1=2*(i-1)+1 by omega]
    exact hall _ (by omega)
  have hp1 : m+1 ∣ k := by
    rw [show m+1=2*i+1 by omega]
    exact hall _ (by omega)
  have hlow : 3*m ≤ m*n := by
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left m (by omega)
  have hsmall : m+1 < q := by rcases hs with h|h <;> omega
  have div1 := dvd_mul_of_dvd_right hm1 (2*m)
  have div2 := dvd_mul_of_dvd_right hp1 (2*m)
  rcases hn with hn|hn
  · have eq : m*n + m = 2*m*k := by
      rw [← Nat.mul_succ,show n.succ=2*k by omega]
      ring
    rcases hs with h|h
    · apply Nat.not_prime_of_dvd_of_lt _ (by omega : 2 ≤ m-1) (by omega) hp
      rw [show q=2*m*k-(m-1) by omega]
      exact Nat.dvd_sub div1 (dvd_refl _)
    · apply Nat.not_prime_of_dvd_of_lt _ (by omega : 2 ≤ m+1) hsmall hp
      rw [show q=2*m*k-(m+1) by omega]
      exact Nat.dvd_sub div2 (dvd_refl _)
  · have eq : m*n = 2*m*k+m := by rw [hn]; ring
    rcases hs with h|h
    · apply Nat.not_prime_of_dvd_of_lt _ (by omega : 2 ≤ m+1) hsmall hp
      rw [show q=2*m*k+(m+1) by omega]
      exact dvd_add div2 (dvd_refl _)
    · apply Nat.not_prime_of_dvd_of_lt _ (by omega : 2 ≤ m-1) (by omega) hp
      rw [show q=2*m*k+(m-1) by omega]
      exact dvd_add div1 (dvd_refl _)

/-- Given any finite bound M and odd sieve modulus D, there are arbitrarily
large k ≡ 3 (mod 6) with D ∣ k for which even the primality part of every
candidate test fails. Either specified ordinary index can be made prime. -/
theorem unbounded_avoidance {D : ℕ} (hD : Odd D) (M L : ℕ) (right : Bool) :
    ∃ k > L, 7 ≤ k ∧ k % 6 = 3 ∧ D ∣ k ∧
      (if right then 2*k+1 else 2*k-1).Prime ∧
      ∀ n, (n = 2*k-1 ∨ n = 2*k+1) → ∀ m ≤ M, ∀ q, PellTrace.Shape q m n → ¬q.Prime := by
  obtain ⟨u,hu,hm⟩ := odd_multiple M
  let b := 3 * (D*u)
  have hb : Odd b := (show Odd 3 by decide).mul (hD.mul hu)
  have hbpos : 0 < b := by obtain ⟨v,hv⟩ := hb; omega
  have hb3 : 3 ∣ b := dvd_mul_right _ _
  obtain ⟨k,hk,hd,ho,hlt,h4,hp⟩ := progression_prime hb3 hbpos right (L+7)
  have hko : Odd k := by
    have := hb.mul ho
    rwa [Nat.mul_div_cancel' hd] at this
  have hk3 := hb3.trans hd
  have h6 : k % 6 = 3 := by obtain ⟨v,hv⟩ := hko; omega
  have h4' := Nat.not_prime_of_dvd_of_lt h4 (by omega) (by omega)
  have hDk : D ∣ k := (dvd_mul_of_dvd_right (dvd_mul_right D u) 3).trans hd
  have hall : ∀ i ≤ M, 2*i+1 ∣ k :=
    fun i hi => ((hm i hi).trans (dvd_mul_of_dvd_right (dvd_mul_left u D) 3)).trans hd
  refine ⟨k,by omega,by omega,h6,hDk,hp,?_⟩
  intro n hn m hm q hs
  exact no_linear_prime (by omega) hko hall h4' hn hm hs

#print axioms unbounded_avoidance

end LeftToSolveLab.A267297
