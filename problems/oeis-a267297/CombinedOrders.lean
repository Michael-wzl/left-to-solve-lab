import Mathlib.Tactic

namespace LeftToSolveLab.CombinedOrders

/- A sorted list of (prime divisor, local group size), including repetitions.
   The inequalities below use only that the entries differ by one at most. -/
abbrev Factors := List (ℕ × ℕ)
def value (l : Factors) := (l.map Prod.fst).prod
def groups (l : Factors) := (l.map Prod.snd).prod

theorem approximation (l : Factors) {z : ℕ}
    (hl : 2*l.length ≤ z)
    (hall : ∀ x ∈ l, z ≤ x.1 ∧ x.2 ≤ x.1+1 ∧ x.1 ≤ x.2+1) :
    z * groups l ≤ (z+2*l.length)*value l ∧
    z * value l ≤ z * groups l + 2*l.length*value l := by
  induction l with
  | nil => simp [value,groups]
  | cons x l ih =>
    simp only [List.length_cons] at hl
    obtain ⟨ha,hb,hc⟩ := hall x (by simp)
    obtain ⟨h₁,h₂⟩ := ih (by omega) (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    have ht : z + 2*l.length ≤ 2*x.1 := by omega
    rw [show groups (x::l) = x.2 * groups l by simp [groups],
        show value (x::l) = x.1 * value l by simp [value], List.length_cons]
    constructor
    · linarith only [Nat.mul_le_mul_left x.2 h₁,
        Nat.mul_le_mul_right ((z+2*l.length)*value l) hb, Nat.mul_le_mul_right (value l) ht]
    · linarith only [Nat.mul_le_mul_left x.1 h₂, Nat.mul_le_mul_right (z*groups l) hc,
        h₁, Nat.mul_le_mul_right (value l) ht]

private theorem separation {N X Y : ℕ} (hX : N ∣ X) (hY : N ∣ Y) (hne : X ≠ Y) :
    X + N ≤ Y ∨ Y + N ≤ X := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact Or.inl (by have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hY hX); omega)
  · exact Or.inr (by have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hX hY); omega)

/-- A split after a prefix with product p and corresponding group product v.
    R is Q minus the sign, U the group product of the suffix. -/
theorem next_bound {Q R N M p v z U m : ℕ}
    (hq : 2 ≤ Q) (hr : Q ≤ R + 1) (he : R = 2*M*N)
    (hv : 0 < v) (hv' : v ≤ 2*p)
    (hdiv : N ∣ v*U) (hne : R ≠ p*U)
    (h₁ : z*R ≤ z*(p*U)+3*m*Q) (h₂ : z*(p*U) ≤ z*R+3*m*Q) :
    z ≤ 24*m*M*p := by
  have hX : N ∣ v*R := dvd_mul_of_dvd_right (by rw [he]; exact dvd_mul_left _ _) _
  have hY : N ∣ v*(p*U) := by rw [mul_left_comm]; exact dvd_mul_of_dvd_right hdiv _
  have sep := separation hX hY (fun h => hne (Nat.eq_of_mul_eq_mul_left hv h))
  have step : z*N ≤ v*(3*m*Q) := by
    rcases sep with h|h
    · linarith only [Nat.mul_le_mul_left z h, Nat.mul_le_mul_left v h₂]
    · linarith only [Nat.mul_le_mul_left z h, Nat.mul_le_mul_left v h₁]
  have hQ : Q ≤ 4*M*N := by linarith only [he,hr,hq]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Q by omega)
  linarith only [Nat.mul_le_mul_left z hQ, Nat.mul_le_mul_left (4*M) step,
    Nat.mul_le_mul_right (4*M*(3*m*Q)) hv']

private theorem positive_products (l : Factors)
    (h : ∀ x ∈ l, 2 ≤ x.1 ∧ x.1 ≤ x.2+1) :
    0 < value l ∧ 0 < groups l ∧ (value l = 1 → groups l = 1) := by
  induction l with
  | nil => simp [value, groups]
  | cons x l ih =>
    obtain ⟨hx,hy⟩ := h x (by simp)
    obtain ⟨ha,hb,-⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [show groups (x::l) = x.2 * groups l by simp [groups],
        show value (x::l) = x.1 * value l by simp [value]]
    have hx' : 0 < x.2 := by omega
    have hb' : 2 ≤ x.1 * value l := le_trans hx (Nat.le_mul_of_pos_right _ ha)
    exact ⟨by omega, Nat.mul_pos hx' hb, by omega⟩

/-- A bound for an arbitrary number of local orders. N is n times the lcm
    of the local orders of w^n and M is the missing factor of e. -/
theorem aggregate {l : Factors} {Q R N M m : ℕ}
    (hm : l.length = m) (hm2 : 2 ≤ m)
    (hfac : ∀ x ∈ l, 2*m ≤ x.1 ∧ x.2 ≤ x.1+1 ∧ x.1 ≤ x.2+1)
    (hord : l.Pairwise fun x y => x.1 ≤ y.1)
    (hq : 2 ≤ Q) (hqv : Q = value l)
    (hr : Q ≤ R+1) (hr' : R ≤ Q+1) (hc : Nat.Coprime Q R)
    (he : R = 2*M*N) (hdiv : N ∣ groups l) (hne : R ≠ groups l) :
    (24*m*M)*Q ≤ (24*m*M)^(2^m) := by
  let K := 24*m*M
  have aux (s : Factors) (hs : s.Pairwise fun x y => x.1 ≤ y.1)
      (p : Factors) (hp : l = p ++ s) :
      K*Q ≤ (K*value p)^(2^s.length) := by
    induction s generalizing p with
    | nil =>
      have eq : Q = value p := by rw [hqv,hp,List.append_nil]
      simp [eq]
    | cons x s ih =>
      obtain ⟨hsx,hss⟩ := List.pairwise_cons.mp hs
      have lengths : p.length+(x::s).length = m := by rw [← List.length_append, ← hp, hm]
      have px : ∀ y ∈ p, 2*m ≤ y.1 ∧ y.2 ≤ y.1+1 ∧ y.1 ≤ y.2+1 := by
        intro y hy
        apply hfac
        rw [hp]
        exact List.mem_append_left _ hy
      have sx : ∀ y ∈ x::s, 2*m ≤ y.1 ∧ y.2 ≤ y.1+1 ∧ y.1 ≤ y.2+1 := by
        intro y hy
        apply hfac
        rw [hp]
        exact List.mem_append_right _ hy
      have hx := (sx x (by simp)).1
      have zpos : 0 < x.1 := by omega
      have sorted : ∀ y ∈ x::s, x.1 ≤ y.1 := by simpa only [List.forall_mem_cons, le_refl, true_and] using hsx
      have val : Q = value p * value (x::s) := by rw [hqv,hp]; simp [value]
      have grp : groups l = groups p * groups (x::s) := by rw [hp]; simp [groups]
      obtain ⟨-,vp,one⟩ := positive_products p (by
        intro y hy
        exact ⟨le_trans (by omega) (px y hy).1,(px y hy).2.2⟩)
      have vbd : groups p ≤ 2*value p := by
        have h := (approximation p (z:=2*m) (by omega) px).1
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*m by omega)
        linarith only [h,Nat.mul_le_mul_right (value p)
          (show 2*m+2*p.length ≤ 2*(2*m) by omega)]
      have ne : R ≠ value p * groups (x::s) := by
        intro h
        have ha : value p = 1 := Nat.eq_one_of_dvd_coprimes hc
          (by rw [val]; exact dvd_mul_right _ _) (by rw [h]; exact dvd_mul_right _ _)
        exact hne (by rw [h,grp,one ha,ha])
      have zq : x.1 ≤ Q := by
        rw [val]
        have ht := (positive_products (x::s) (by
          intro y hy
          exact ⟨le_trans (by omega) (sx y hy).1,(sx y hy).2.2⟩)).1
        have hv := (positive_products p (by
          intro y hy
          exact ⟨le_trans (by omega) (px y hy).1,(px y hy).2.2⟩)).1
        apply le_trans _ (Nat.le_mul_of_pos_left _ hv)
        rw [show value (x::s) = x.1 * value s by simp [value]] at ht ⊢
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left ht)
      obtain ⟨up,lo⟩ := approximation (x::s) (z:=x.1) (by omega)
        (fun y hy => ⟨sorted y hy,(sx y hy).2⟩)
      have budget : x.1 + 2*(x::s).length*Q ≤ 3*m*Q := by
        linarith only [zq,Nat.mul_le_mul_right Q (show 1+2*(x::s).length ≤ 3*m by omega)]
      have bound : x.1 ≤ K*value p := by
        apply next_bound hq hr he vp vbd (by rw [← grp]; exact hdiv) ne
        · rw [val] at budget ⊢
          linarith only [budget,Nat.mul_le_mul_left x.1 hr',Nat.mul_le_mul_left (value p) lo,
            congrArg (x.1 * ·) val]
        · rw [val] at budget ⊢
          linarith only [budget,Nat.mul_le_mul_left x.1 hr,Nat.mul_le_mul_left (value p) up,
            congrArg (x.1 * ·) val]
      have recstep := ih hss (p++[x]) (by simp [hp])
      have factor : K*value (p++[x]) ≤ (K*value p)^2 := by
        rw [show value (p++[x]) = value p*x.1 by simp [value]]
        linarith only [Nat.mul_le_mul_left (K*value p) bound]
      rw [List.length_cons,pow_succ,mul_comm (2^s.length), pow_mul]
      exact recstep.trans (Nat.pow_le_pow_left factor _)
  simpa [K,value,hm] using aux l hord [] (by simp)

/-- The complementary bound when many factors contribute. Each group
    order is a multiple of 2n. The lcm therefore divides the product
    with any m-1 copies of this common factor removed. -/
theorem many_factors {l : Factors} {Q R N M m n : ℕ}
    (hm : l.length = m) (hm2 : 2 ≤ m)
    (hfac : ∀ x ∈ l, 2*m ≤ x.1 ∧ x.2 ≤ x.1+1 ∧ x.1 ≤ x.2+1)
    (hq : 2 ≤ Q) (hqv : Q = value l)
    (hr : Q ≤ R+1) (he : R = 2*M*N)
    (hdiv : (2*n)^(m-1)*N ∣ groups l) :
    (2*n)^(m-1) ≤ 8*M := by
  have gp := (positive_products l (by
    intro y hy
    exact ⟨le_trans (by omega) (hfac y hy).1,(hfac y hy).2.2⟩)).2.1
  have ub : groups l ≤ 2*Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*m by omega)
    have h := (approximation l (z:=2*m) (by omega) hfac).1
    rw [hm, ← hqv] at h
    linarith only [h]
  have hn : 0 < N := by
    by_contra! he'
    rw [show N = 0 by omega, mul_zero] at he
    omega
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [hq,hr,he,ub,Nat.le_of_dvd gp hdiv]

/-- The smaller ratio supplies (w / δ^b)^T = 1 via the norm-7 return
    identity when n does not divide e. No full half power is needed.
    f may be reduction at any divisor, including a product of primes. -/
theorem projection {G H : Type*} [CommGroup G] [CommGroup H]
    {w δ : G} {n T b a : ℕ} (hn : n.Prime) (ht : 0 < T)
    (hT : orderOf (w^n) = T) (hd : δ^n = 1)
    (hu : (w / δ^b)^T = 1)
    (f : G →* H) (ha : (f w)^(n*a) = 1) :
    (f w)^a = (f δ)^(b*a) := by
  let u := w / δ^b
  have h : u^n = w^n := by
    dsimp [u]
    rw [div_pow, ← pow_mul, mul_comm b n, pow_mul, hd, one_pow, div_one]
  have cop : Nat.Coprime n T := by
    apply hn.coprime_iff_not_dvd.mpr
    rintro ⟨j,hj⟩
    have hit : (w^n)^j = 1 := by rw [← h, ← pow_mul, ← hj]; exact hu
    have hjt := orderOf_dvd_of_pow_eq_one hit
    rw [hT] at hjt
    have hjp : 0 < j := by
      by_contra! hj'
      rw [show j = 0 by omega, mul_zero] at hj
      omega
    have := Nat.le_of_dvd hjp hjt
    have := Nat.mul_le_mul_right j hn.two_le
    omega
  have hn' : (f u ^ a)^n = 1 := by
    rw [← pow_mul, mul_comm a n, pow_mul, ← map_pow, h, map_pow, ← pow_mul, ha]
  have ht' : (f u ^ a)^T = 1 := by
    rw [← pow_mul, mul_comm a T, pow_mul, ← map_pow,
        show u^T = 1 from hu, map_one, one_pow]
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn') (orderOf_dvd_of_pow_eq_one ht')
  rw [cop.gcd_eq_one] at d
  have one := orderOf_dvd_iff_pow_eq_one.mp d
  dsimp [u] at one
  rw [pow_one, map_div, map_pow, div_pow, div_eq_one, ← pow_mul] at one
  exact one

#print axioms approximation
#print axioms next_bound
#print axioms aggregate
#print axioms many_factors
#print axioms projection

end LeftToSolveLab.CombinedOrders
