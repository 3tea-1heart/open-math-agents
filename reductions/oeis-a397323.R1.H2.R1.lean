import OMAReductions.R_oeis_a397323_R1

-- Reduction oeis-a397323.R1.H2.R1 of step oeis-a397323.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a397323_R1_H2_R1

/-!
## The greedy hexagonal spiral

Unconditional. For every d,K > 0, at least K of the first (d*K)^3+1
labels are divisible by d (cubic177). In fact for each d > 0 the first
d^3+1 labels contain c,2c,...,dc for a single squarefree c ≤ d^2 (block177).
This is a set containment assertion, without a prescribed ordering of hits.

The spiral rank increases lexicographically by shell and position on the
shell. Exclude the successor and one outward neighbor. The four remaining
directions group into two adjacent pairs. For each pair of earlier
noncentral cells, one prime suffices to meet both gcd constraints.
This gives a small eligible multiplier. When a new prime is introduced
we use the first-prime block argument of @sunidhiashtekar from the
sibling step H1. The geometry gives a polynomial bound in place of
the earlier factorial bound.

Reduction. At a cell labelled p*q with primes p<q, every earlier
noncentral neighbor shares p, unless some incoming edge has gcd exactly q.
We compare a lower bound for such semiprime labels to a separate upper
bound for cells with a large incoming gcd, pooled over small cofactors.
Both frequency estimates are open. Positions and cell counts use index 0
for the initial 1, corresponding to index 1 in OEIS A397323.
-/
open OMA.S_oeis_a397323 Finset
open scoped Classical

-- Credit: @sunidhiashtekar
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/oeis-a397323.R1.H1.lean#L10-L28 (via LTS Wiki)
theorem first_prime_block {a : ℕ → ℕ} {n q c : ℕ}
    (choice : IsLeast {v | Eligible a n v} (a n)) (hq : q.Prime)
    (entry : a n = q*c) (fresh : ∀ j < n, ¬ q ∣ a j) :
    ∀ t, 0 < t → t < q → ∃ j < n, a j = t*c := by
  intro t ht htq
  obtain ⟨apos, _, neighbors⟩ := choice.1
  have cp : 0 < c := by by_contra! h; simp_all
  by_contra! unused
  apply (Nat.mul_lt_mul_of_pos_right htq cp).not_ge
  rw [← entry]
  apply choice.2
  refine ⟨Nat.mul_pos ht cp,unused,?_⟩
  intro j hjpos hj adj
  have old := neighbors j hjpos hj adj
  rw [entry, (hq.coprime_iff_not_dvd.mpr (fresh j hj)).gcd_mul_left_cancel c] at old
  apply lt_of_lt_of_le old
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht cp))
  exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left _ _))
    (Nat.gcd_dvd_right _ _)

theorem unused177 (a : ℕ → ℕ) (N d K : ℕ) (hd : 0 < d)
    (few : ((Finset.range (N+1)).filter fun i => d ∣ a i).card < K)
    (c : ℕ) (hc : 0 < c) :
    ∃ t : ℕ, 0 < t ∧ t ≤ d*K ∧ ∀ j ≤ N, a j ≠ t*c := by
  let S := (Finset.range (N+1)).filter fun i => d ∣ a i
  by_contra! h
  let f (i : ℕ) := d*(i+1)*c
  have inj : Function.Injective f := by
    intro i j e
    unfold f at e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd (Nat.eq_of_mul_eq_mul_right hc e))
  have sub : ∀ i ∈ Finset.range K, f i ∈ S.image a := by
    intro i hi
    have low : 0 < d*(i+1) := by positivity
    obtain ⟨j,hj,he⟩ := h (d*(i+1)) low (Nat.mul_le_mul_left d (mem_range.mp hi))
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩,he⟩
  have le : K ≤ S.card := by
    rw [← card_range K]
    exact (card_le_card_of_injOn f sub inj.injOn).trans card_image_le
  exact few.not_ge le

theorem small177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (N d K : ℕ) (hd : 0 < d)
    (few : ((Finset.range (N+1)).filter fun i => d ∣ a i).card < K)
    (i : ℕ) (hi : i ≤ N) (q : ℕ) (hq : q.Prime) (dv : q ∣ a i) :
    q ≤ d*K := by
  by_contra! big
  have ex : ∃ z, q ∣ a z := ⟨i,dv⟩
  let n := Nat.find ex
  have ni : n ≤ i := Nat.find_min' ex dv
  have value : q ∣ a n := Nat.find_spec ex
  have np : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,first] at value
    exact hq.not_dvd_one value
  obtain ⟨c,eq⟩ := value
  have cp : 0 < c := by
    have pos := (greedy n np).1.1
    by_contra! z
    rw [eq,show c=0 by omega,mul_zero] at pos
    omega
  obtain ⟨t,tp,tl,miss⟩ := unused177 a N d K hd few c cp
  obtain ⟨j,jl,old⟩ := first_prime_block (greedy n np) hq eq
    (fun j hj => Nat.find_min ex hj) t tp (tl.trans_lt big)
  exact miss j (by omega) old

theorem rank177 : Function.Injective position ∧ Monotone (fun n =>
    max (position n).1.natAbs (max (position n).2.natAbs
      ((position n).1+(position n).2).natAbs)) := by
  let R (p : ℤ × ℤ) := max p.1.natAbs (max p.2.natAbs (p.1+p.2).natAbs)
  let rank (x y : ℤ) : ℤ × ℤ :=
    if 0 < x ∧ -x < y ∧ y < 0 then (x,x+y)
    else if 0 < x ∧ 0 ≤ y then (x+y,x+2*y)
    else if x ≤ 0 ∧ 0 < x+y then (y,2*y-x)
    else if x < 0 ∧ 0 < y then (-x,-4*x-y)
    else if x < 0 then (-(x+y),-4*x-5*y)
    else (-y,x-5*y)
  let r (p : ℤ × ℤ) := (rank p.1 p.2).1
  let off (p : ℤ × ℤ) := (rank p.1 p.2).2
  have rad (p : ℤ × ℤ) : (R p : ℤ) = r p := by
    simp only [r,R,rank]
    split_ifs <;> omega
  have step (n : ℕ) :
      r (position n) < r (position (n+1)) ∨
      r (position n) = r (position (n+1)) ∧ off (position n) < off (position (n+1)) := by
    rw [position]
    obtain ⟨x,y⟩ := position n
    simp only [nextPosition]
    split_ifs <;> simp only [r,off,rank] <;> split_ifs <;> omega
  have grows (i j : ℕ) (lt : i < j) :
      r (position i) < r (position j) ∨
      r (position i) = r (position j) ∧ off (position i) < off (position j) := by
    induction j,lt using Nat.le_induction with
    | base => exact step i
    | succ j _ ih =>
      have := step j
      omega
  constructor
  · intro i j eq
    rcases lt_trichotomy i j with lt | e | gt
    · have h := grows i j lt
      rw [eq] at h
      omega
    · exact e
    · have h := grows j i gt
      rw [eq] at h
      omega
  · intro i j le
    change R (position i) ≤ R (position j)
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    have := grows i j lt
    have ri := rad (position i)
    have rj := rad (position j)
    omega

theorem arcs177 (u : ℤ × ℤ) :
    ∃ P Q R S : ℤ × ℤ, Adjacent P Q ∧ Adjacent R S ∧ ∀ v : ℤ × ℤ,
      Adjacent v u → v ≠ nextPosition u.1 u.2 →
      max v.1.natAbs (max v.2.natAbs (v.1+v.2).natAbs) ≤
        max u.1.natAbs (max u.2.natAbs (u.1+u.2).natAbs) →
      v = P ∨ v = Q ∨ v = R ∨ v = S := by
  obtain ⟨x, y⟩ := u
  -- The six neighbours in cyclic order.
  let E : ℤ × ℤ := (x+1,y)
  let N : ℤ × ℤ := (x,y+1)
  let NW : ℤ × ℤ := (x-1,y+1)
  let W : ℤ × ℤ := (x-1,y)
  let S : ℤ × ℤ := (x,y-1)
  let SE : ℤ × ℤ := (x+1,y-1)
  have edge0 : Adjacent E N := by simp only [Adjacent, E, N]; omega
  have edge1 : Adjacent N NW := by simp only [Adjacent, N, NW]; omega
  have edge2 : Adjacent NW W := by simp only [Adjacent, NW, W]; omega
  have edge3 : Adjacent W S := by simp only [Adjacent, W, S]; omega
  have edge4 : Adjacent S SE := by simp only [Adjacent, S, SE]; omega
  have edge5 : Adjacent SE E := by simp only [Adjacent, SE, E]; omega
  have cases6 (v : ℤ × ℤ) (h : Adjacent v (x,y)) :
      v = E ∨ v = N ∨ v = NW ∨ v = W ∨ v = S ∨ v = SE := by
    obtain ⟨i,j⟩ := v
    simp only [Adjacent, E, N, NW, W, S, SE, Prod.mk.injEq] at h ⊢
    omega
  -- In each sector the direction just before the spiral step
  -- leads strictly outside the current radius.
  by_cases h0 : 0 < x ∧ -x < y ∧ y < 0
  · refine ⟨NW, W, S, SE, edge2, edge4, ?_⟩
    intro v hv ne radius
    have out : v ≠ E := by
      rintro rfl
      dsimp only [E] at radius
      omega
    have succ : v ≠ N := by
      simpa only [nextPosition, if_pos h0, N] using ne
    simpa only [out, succ, false_or, or_false, or_comm, or_left_comm, or_assoc] using cases6 v hv
  by_cases h1 : 0 < x ∧ 0 ≤ y
  · refine ⟨W, S, SE, E, edge3, edge5, ?_⟩
    intro v hv ne radius
    have out : v ≠ N := by
      rintro rfl
      dsimp only [N] at radius
      omega
    have succ : v ≠ NW := by
      simpa only [nextPosition, if_neg h0, if_pos h1, NW] using ne
    simpa only [out, succ, false_or, or_false, or_comm, or_left_comm, or_assoc] using cases6 v hv
  by_cases h2 : x ≤ 0 ∧ 0 < x + y
  · refine ⟨S, SE, E, N, edge4, edge0, ?_⟩
    intro v hv ne radius
    have out : v ≠ NW := by
      rintro rfl
      dsimp only [NW] at radius
      omega
    have succ : v ≠ W := by
      simpa only [nextPosition, if_neg h0, if_neg h1, if_pos h2, W] using ne
    simpa only [out, succ, false_or, or_false, or_comm, or_left_comm, or_assoc] using cases6 v hv
  by_cases h3 : x < 0 ∧ 0 < y
  · refine ⟨SE, E, N, NW, edge5, edge1, ?_⟩
    intro v hv ne radius
    have out : v ≠ W := by
      rintro rfl
      dsimp only [W] at radius
      omega
    have succ : v ≠ S := by
      simpa only [nextPosition, if_neg h0, if_neg h1, if_neg h2, if_pos h3, S] using ne
    simpa only [out, succ, false_or, or_false, or_comm, or_left_comm, or_assoc] using cases6 v hv
  by_cases h4 : x < 0
  · refine ⟨E, N, NW, W, edge0, edge2, ?_⟩
    intro v hv ne radius
    have out : v ≠ S := by
      rintro rfl
      dsimp only [S] at radius
      omega
    have succ : v ≠ SE := by
      simpa only [nextPosition, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, SE] using ne
    simpa only [out, succ, false_or, or_false, or_comm, or_left_comm, or_assoc] using cases6 v hv
  refine ⟨N, NW, W, S, edge1, edge3, ?_⟩
  intro v hv ne radius
  have out : v ≠ SE := by
    rintro rfl
    dsimp only [SE] at radius
    omega
  have succ : v ≠ E := by
    simpa only [nextPosition, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, E] using ne
  simpa only [out, succ, false_or, or_false, or_comm, or_left_comm, or_assoc] using cases6 v hv


theorem pair177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (inj : Function.Injective position) (n d : ℕ) (hd : 0 < d)
    (small : ∀ i < n, ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ d)
    (P Q : ℤ × ℤ) (edge : Adjacent P Q) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ d ∧ (t = 1 ∨ t.Prime) ∧ ∀ i : ℕ, 0 < i → i < n →
      (position i = P ∨ position i = Q) → t ∣ a i ∧ 1 < t := by
  have factor : ∀ i, 0 < i → ∃ p, Nat.Prime p ∧ p ∣ a i := by
    intro i hi
    have e : Eligible a i (a i) := (greedy i hi).1
    have ne := e.2.1 0 hi
    rw [first] at ne
    exact Nat.exists_prime_and_dvd (Ne.symm ne)
  by_cases hp : ∃ i, 0 < i ∧ i < n ∧ position i = P
  · obtain ⟨i, hi, ni, pi⟩ := hp
    by_cases hq : ∃ j, 0 < j ∧ j < n ∧ position j = Q
    · obtain ⟨j, hj, nj, pj⟩ := hq
      have ad : Adjacent (position i) (position j) := by rwa [pi,pj]
      have big : 1 < Nat.gcd (a i) (a j) := by
        rcases lt_trichotomy i j with ij | ij | ij
        · rw [Nat.gcd_comm]
          exact (show Eligible a j (a j) from (greedy j hj).1).2.2 i hi ij ad
        · subst j
          simp [Adjacent] at ad
        · have rev : Adjacent (position j) (position i) := by
            unfold Adjacent at ad ⊢
            dsimp only at ad ⊢
            omega
          exact (show Eligible a i (a i) from (greedy i hi).1).2.2 j hj ij rev
      obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd big.ne'
      have di := pd.trans (Nat.gcd_dvd_left (a i) (a j))
      have dj := pd.trans (Nat.gcd_dvd_right (a i) (a j))
      refine ⟨p,hp.pos,small i ni p hp di,Or.inr hp,?_⟩
      rintro l _ _ (h | h)
      · rw [inj (h.trans pi.symm)]
        exact ⟨di,hp.one_lt⟩
      · rw [inj (h.trans pj.symm)]
        exact ⟨dj,hp.one_lt⟩
    · obtain ⟨p,pr,pd⟩ := factor i hi
      refine ⟨p,pr.pos,small i ni p pr pd,Or.inr pr,?_⟩
      rintro l hl nl (h | h)
      · rw [inj (h.trans pi.symm)]
        exact ⟨pd,pr.one_lt⟩
      exact (hq ⟨l,hl,nl,h⟩).elim
  · by_cases hq : ∃ j, 0 < j ∧ j < n ∧ position j = Q
    · obtain ⟨j, hj, nj, pj⟩ := hq
      obtain ⟨p,pr,pd⟩ := factor j hj
      refine ⟨p,pr.pos,small j nj p pr pd,Or.inr pr,?_⟩
      rintro l hl nl (h | h)
      · exact (hp ⟨l,hl,nl,h⟩).elim
      rw [inj (h.trans pj.symm)]
      exact ⟨pd,pr.one_lt⟩
    · refine ⟨1,le_rfl,hd,Or.inl rfl,?_⟩
      rintro l hl nl (h | h)
      · exact (hp ⟨l,hl,nl,h⟩).elim
      exact (hq ⟨l,hl,nl,h⟩).elim

theorem square177 {a : ℕ → ℕ} {n q c : ℕ}
    (choice : IsLeast {v | Eligible a n v} (a n)) (hq : q.Prime)
    (entry : a n = q*c) (fresh : ∀ j < n, ¬ q ∣ a j) : Squarefree c := by
  have e : Eligible a n (a n) := choice.1
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro p hp ⟨b,hb⟩
  let x := q*(p*b)
  have ex : a n = x*p := by rw [entry,hb]; unfold x; ring
  have bx : 0 < b := by
    by_contra! h
    have := e.1
    rw [entry,hb,show b = 0 by omega] at this
    simp at this
  have px : 0 < x := Nat.mul_pos hq.pos (Nat.mul_pos hp.pos bx)
  have pd : p ∣ x := dvd_mul_of_dvd_right (dvd_mul_right p b) q
  have eligible : Eligible a n x := by
    refine ⟨px,?_,?_⟩
    · intro j hj eq
      apply fresh j hj
      rw [eq]
      exact dvd_mul_right q _
    · intro j jpos jlt adj
      obtain ⟨r, hr, rd⟩ := Nat.exists_prime_and_dvd (e.2.2 j jpos jlt adj).ne'
      have dv := rd.trans (Nat.gcd_dvd_left (a n) (a j))
      rw [ex] at dv
      have rx : r ∣ x := (hr.dvd_mul.mp dv).elim id (fun rp => rp.trans pd)
      have rg := Nat.dvd_gcd rx (rd.trans (Nat.gcd_dvd_right (a n) (a j)))
      exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ px) rg)
  have bound : a n ≤ x := choice.2 eligible
  rw [ex] at bound
  exact (not_lt_of_ge bound) (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt px)

theorem squarePair177 (p q : ℕ) (hp : p = 1 ∨ p.Prime) (hq : q = 1 ∨ q.Prime) :
    ∃ c : ℕ, 0 < c ∧ c ≤ p*q ∧ Squarefree c ∧ p ∣ c ∧ q ∣ c := by
  have base : ∀ t : ℕ, t = 1 ∨ t.Prime → 0 < t ∧ Squarefree t := by
    rintro t (rfl | prime)
    · exact ⟨by decide,squarefree_one⟩
    exact ⟨prime.pos,prime.prime.squarefree⟩
  obtain ⟨pp,ps⟩ := base p hp
  obtain ⟨qp,qs⟩ := base q hq
  by_cases same : p = q
  · subst q
    exact ⟨p,pp,Nat.le_mul_of_pos_right p pp,ps,dvd_refl p,dvd_refl p⟩
  have cop : p.Coprime q := by
    rcases hp with rfl | hp
    · simp
    rcases hq with rfl | hq
    · simp
    exact (Nat.coprime_primes hp hq).mpr same
  exact ⟨p*q,Nat.mul_pos pp qp,le_rfl,(Nat.squarefree_mul cop).mpr ⟨ps,qs⟩,
    dvd_mul_right p q,dvd_mul_left q p⟩

theorem coverStrong177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (n d : ℕ) (hd : 0 < d)
    (small : ∀ i < n, ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ d) :
    ∃ c : ℕ, 0 < c ∧ c ≤ d^2 ∧ Squarefree c ∧ ∀ t : ℕ, 0 < t →
      (∀ j < n, a j ≠ t*c) → Eligible a n (t*c) := by
  obtain ⟨inj,mono⟩ := rank177
  obtain ⟨P,Q,R,S,pq,rs,arc⟩ := arcs177 (position n)
  obtain ⟨p,hp,up,sp,f⟩ := pair177 a first greedy inj n d hd small P Q pq
  obtain ⟨q,hq,uq,sqf,g⟩ := pair177 a first greedy inj n d hd small R S rs
  obtain ⟨c,cp,cu,cs,pc,qc⟩ := squarePair177 p q sp sqf
  refine ⟨c,cp,cu.trans (by rw [sq]; exact Nat.mul_le_mul up uq),cs,?_⟩
  intro t ht new
  refine ⟨Nat.mul_pos ht cp,new,?_⟩
  intro j hj lt adj
  have ne : position j ≠ nextPosition (position n).1 (position n).2 := by
    change position j ≠ position (n+1)
    exact fun e => (show j ≠ n+1 by omega) (inj e)
  have both (r : ℕ) (dvd : r ∣ c) (h : r ∣ a j ∧ 1 < r) :
      1 < Nat.gcd (t*c) (a j) :=
    h.2.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht cp))
      (Nat.dvd_gcd (dvd.trans (dvd_mul_left _ _)) h.1))
  have mem := arc (position j) adj ne (mono lt.le)
  rcases (show (position j = P ∨ position j = Q) ∨ (position j = R ∨ position j = S) by
      tauto) with h|h
  · exact both p pc (f j hj lt h)
  · exact both q qc (g j hj lt h)

theorem cover177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (n d : ℕ) (hd : 0 < d)
    (small : ∀ i < n, ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ d) :
    ∃ c : ℕ, 0 < c ∧ c ≤ d^2 ∧ ∀ t : ℕ, 0 < t →
      (∀ j < n, a j ≠ t*c) → Eligible a n (t*c) := by
  obtain ⟨c,cp,cu,_,valid⟩ := coverStrong177 a first greedy n d hd small
  exact ⟨c,cp,cu,valid⟩

theorem cubic177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (d K : ℕ) (hd : 0 < d) :
    K ≤ ((Finset.range ((d*K)^3+1)).filter fun i => d ∣ a i).card := by
  by_contra! few
  let L := (d*K)^3
  have pos : 0 < d*K := Nat.mul_pos hd (by omega)
  have bound (i : ℕ) (hi : i ≤ L) : a i ∈ Finset.Icc 1 L := by
    rw [mem_Icc]
    by_cases zero : i=0
    · rw [zero,first]
      exact ⟨le_rfl,pow_pos pos _⟩
    have gr := greedy i (by omega)
    obtain ⟨c,cp,cu,elig⟩ := cover177 a first greedy i (d*K) pos
      (fun j hj => small177 a first greedy L d K hd few j (by omega))
    obtain ⟨t,tp,tu,missing⟩ := unused177 a L d K hd few c cp
    refine ⟨gr.1.1,(gr.2 (elig t tp (fun j hj => missing j (by omega)))).trans ?_⟩
    exact (Nat.mul_le_mul tu cu).trans_eq (pow_succ' (d*K) 2).symm
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact ((greedy j (by omega)).1.2.1 i h e).elim
    · exact h
    · exact ((greedy i (by omega)).1.2.1 j h e.symm).elim
  have count := card_le_card_of_injOn (s := Finset.range (L+1))
    (t := Finset.Icc 1 L) a (fun i hi => bound i (Nat.le_of_lt_succ (mem_range.mp hi))) inj.injOn
  simp at count

theorem top177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (n : ℕ) : a n ≤ (n+1)^3 := by
  by_cases zero : n = 0
  · rw [zero,first]
    decide
  have few : ((range (n-1+1)).filter fun i => 1 ∣ a i).card < n+1 := by
    exact (card_filter_le _ _).trans_lt (by rw [card_range];omega)
  have small (i : ℕ) (hi : i < n) (q : ℕ) (hq : q.Prime) (dv : q ∣ a i) : q ≤ n+1 := by
    simpa only [one_mul] using
      small177 a first greedy (n-1) 1 (n+1) (by decide) few i (by omega) q hq dv
  obtain ⟨c,cp,cl,eligible⟩ := cover177 a first greedy n (n+1) (by omega) small
  obtain ⟨t,tp,tl,miss⟩ := unused177 a (n-1) 1 (n+1) (by decide) few c cp
  rw [one_mul] at tl
  have hit := eligible t tp (fun j hj => miss j (by omega))
  exact ((greedy n (by omega)).2 hit).trans
    ((Nat.mul_le_mul tl cl).trans_eq (pow_succ' (n+1) 2).symm)

theorem initial177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p < q) (entry : q ∣ a n) :
    ∃ j < n, p ∣ a j := by
  have ex : ∃ i, q ∣ a i := ⟨n,entry⟩
  let i := Nat.find ex
  have le : i ≤ n := Nat.find_min' ex entry
  have div : q ∣ a i := Nat.find_spec ex
  have pos : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,first] at div
    exact hq.not_dvd_one div
  obtain ⟨c,eq⟩ := div
  obtain ⟨j,hj,old⟩ := first_prime_block (greedy i pos) hq eq
    (fun j jl => Nat.find_min ex jl) p hp.pos pq
  exact ⟨j,hj.trans_le le,by rw [old];exact dvd_mul_right _ _⟩

theorem block177 (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (d : ℕ) (hd : 0 < d) :
    ∃ c : ℕ, 0 < c ∧ c ≤ d^2 ∧ Squarefree c ∧
      ∀ t : ℕ, 0 < t → t ≤ d → ∃ j ≤ d^3, a j = t*c := by
  by_contra! h
  have small : ∀ i ≤ d^3, ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ d := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi q hq dv
      by_contra! big
      have fresh : ∀ j < i, ¬ q ∣ a j :=
        fun j hj v => big.not_ge (ih j hj (by omega) q hq v)
      have ip : 0 < i := by
        by_contra! z
        rw [show i=0 by omega,first] at dv
        exact hq.not_dvd_one dv
      obtain ⟨c,eq⟩ := dv
      have gr := greedy i ip
      have cp : 0 < c := by
        have := gr.1.1
        by_contra! z
        rw [eq,show c=0 by omega,mul_zero] at this
        omega
      obtain ⟨b,bp,bu,_,cover⟩ := coverStrong177 a first greedy i d hd
        (fun j hj => ih j hj (by omega))
      have cu : c ≤ d^2 := by
        apply le_trans _ bu
        apply Nat.le_of_mul_le_mul_left _ hq.pos
        rw [← eq]
        exact gr.2 (cover q hq.pos (fun j hj e => fresh j hj (e ▸ dvd_mul_right q b)))
      have cs := square177 gr hq eq fresh
      obtain ⟨t,tp,tu,out⟩ := h c cp cu cs
      obtain ⟨j,hj,old⟩ := first_prime_block gr hq eq fresh t tp (tu.trans_lt big)
      exact out j (by omega) old
  have bound (i : ℕ) (hi : i ≤ d^3) : a i ∈ Finset.Icc 1 (d^3) := by
    rw [mem_Icc]
    by_cases zero : i=0
    · rw [zero,first]
      exact ⟨le_rfl,pow_pos hd _⟩
    have gr := greedy i (by omega)
    obtain ⟨c,cp,cu,cs,cover⟩ := coverStrong177 a first greedy i d hd
      (fun j hj => small j (by omega))
    obtain ⟨t,tp,tu,out⟩ := h c cp cu cs
    refine ⟨gr.1.1,(gr.2 (cover t tp (fun j hj => out j (by omega)))).trans ?_⟩
    exact (Nat.mul_le_mul tu cu).trans_eq (pow_succ' d 2).symm
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact ((greedy j (by omega)).1.2.1 i h e).elim
    · exact h
    · exact ((greedy i (by omega)).1.2.1 j h e.symm).elim
  have count := card_le_card_of_injOn (s := Finset.range (d^3+1))
    (t := Finset.Icc 1 (d^3)) a (fun i hi => bound i (Nat.le_of_lt_succ (mem_range.mp hi))) inj.injOn
  simp at count

/-- For each prime p, semiprimes p*q are sufficiently frequent among multiples of p
    at arbitrarily large cutoffs. This condition makes no reference to positions. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ N ≥ B,
      ((Finset.range (N+1)).filter (fun i => p ∣ a i)).card^3 ≤
      ((Finset.range (N+1)).filter (fun i =>
        ∃ q : ℕ, q.Prime ∧ p < q ∧ a i = p*q)).card^4

/-- An upper bound for cells receiving a large prime from an earlier neighbor
    as their exact gcd, aggregated over every cofactor from 2 through d. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ d : ℕ, d.Prime → ∃ B : ℕ, ∀ N ≥ B,
      ((Finset.range (N+1)).filter (fun i =>
        ∃ t q : ℕ, 2 ≤ t ∧ t ≤ d ∧ q.Prime ∧ d < q ∧ a i = t*q ∧
          ∃ j : ℕ, 0 < j ∧ j < i ∧ Adjacent (position j) (position i) ∧
            Nat.gcd (a i) (a j) = q)).card^3 ≤
      ((Finset.range (N+1)).filter (fun i => d ∣ a i)).card^2

theorem count177 (K M S T G : ℕ) (large : 8 ≤ K) (mass : K^4 ≤ M)
    (many : M^3 ≤ S^4) (few : T^3 ≤ M^2) (cover : S ≤ T+G) : K^3 ≤ 2*G := by
  have ks : K^3 ≤ S := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      (K^3)^4 = (K^4)^3 := by ring
      _ ≤ M^3 := Nat.pow_le_pow_left mass _
      _ ≤ S^4 := many
  have big : 2^9 ≤ S := (Nat.pow_le_pow_left large 3).trans ks
  have ts : T^9 ≤ S^8 := by
    calc
      T^9 = (T^3)^3 := by ring
      _ ≤ (M^2)^3 := Nat.pow_le_pow_left few _
      _ = (M^3)^2 := by ring
      _ ≤ (S^4)^2 := Nat.pow_le_pow_left many _
      _ = S^8 := by ring
  have half : 2*T ≤ S := by
    apply (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
    rw [mul_pow, pow_succ' S 8]
    exact Nat.mul_le_mul big ts
  omega

theorem cofactor177 (p q z : ℕ) (hp : p.Prime) (hq : q.Prime)
    (share : 1 < Nat.gcd (p*q) z) (bad : ¬ p ∣ z) : Nat.gcd (p*q) z = q := by
  rw [(hp.coprime_iff_not_dvd.mpr bad).gcd_mul_left_cancel q] at share ⊢
  exact ((Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q z)).resolve_left (by omega)

theorem density177 (abundant : H1) (sparse : H2)
    (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (p : ℕ) (hp : p.Prime) (K : ℕ) (large : 8 ≤ K) :
    ∃ N ≥ (p*K^4)^3, K^3 ≤ 2*((Finset.range (N+1)).filter (fun i =>
      ∀ j, 0 < j → j < i → Adjacent (position j) (position i) → p ∣ a j)).card := by
  obtain ⟨B,hB⟩ := sparse a first greedy p hp
  obtain ⟨N,hn,many⟩ := abundant a first greedy p hp (max B ((p*K^4)^3))
  obtain ⟨bn,low⟩ := max_le_iff.mp hn
  refine ⟨N,low,?_⟩
  let R := Finset.range (N+1)
  let M := R.filter fun i => p ∣ a i
  let S := R.filter fun i => ∃ q : ℕ, q.Prime ∧ p < q ∧ a i = p*q
  let T := R.filter fun i =>
    ∃ t q : ℕ, 2 ≤ t ∧ t ≤ p ∧ q.Prime ∧ p < q ∧ a i = t*q ∧
      ∃ j : ℕ, 0 < j ∧ j < i ∧ Adjacent (position j) (position i) ∧ Nat.gcd (a i) (a j) = q
  let G := R.filter fun i =>
    ∀ j, 0 < j → j < i → Adjacent (position j) (position i) → p ∣ a j
  have mass : K^4 ≤ M.card :=
    (cubic177 a first greedy p (K^4) hp.pos).trans
      (card_le_card (filter_subset_filter _ (range_mono (Nat.succ_le_succ low))))
  have sub : S ⊆ T ∪ G := by
    intro i hi
    obtain ⟨ir,q,hq,pq,eq⟩ := mem_filter.mp hi
    apply mem_union.mpr
    by_cases good : ∀ j, 0 < j → j < i → Adjacent (position j) (position i) → p ∣ a j
    · exact Or.inr (mem_filter.mpr ⟨ir,good⟩)
    push Not at good
    obtain ⟨j,jp,ji,adj,bad⟩ := good
    have old := (greedy i (by omega)).1.2.2 j jp ji adj
    rw [eq] at old
    refine Or.inl (mem_filter.mpr ⟨ir,p,q,hp.two_le,le_rfl,hq,pq,eq,j,jp,ji,adj,?_⟩)
    rw [eq]
    exact cofactor177 p q (a j) hp hq old bad
  exact count177 K M.card S.card T.card G.card large mass many (hB N bn)
    ((card_le_card sub).trans (card_union_le _ _))

theorem neighborhoods177 (abundant : H1) (sparse : H2)
    (a : ℕ → ℕ) (first : a 0 = 1)
    (greedy : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (p : ℕ) (hp : p.Prime) (B : ℕ) :
    ∃ n, B < n ∧ ∀ j, 0 < j → j < n →
      Adjacent (position j) (position n) → p ∣ a j := by
  let K := 2*B+8
  obtain ⟨N,_,many⟩ := density177 abundant sparse a first greedy p hp K (by unfold K; omega)
  have kp : K ≤ K^3 := Nat.le_self_pow (by decide) K
  let G := (Finset.range (N+1)).filter (fun i =>
    ∀ j, 0 < j → j < i → Adjacent (position j) (position i) → p ∣ a j)
  have big : (Finset.range (B+1)).card < G.card := by
    rw [card_range]
    change K^3 ≤ 2*G.card at many
    unfold K at *
    omega
  obtain ⟨n,hn,late⟩ := exists_mem_notMem_of_card_lt_card big
  exact ⟨n,by simpa using late,(mem_filter.mp hn).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a397323_R1.H2 := by
  intro ample rare a first greedy p hp _ B
  exact neighborhoods177 ample rare a first greedy p hp B

end OMA.R_oeis_a397323_R1_H2_R1

