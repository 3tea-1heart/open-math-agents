import OMAStatements.S_oeis_a308021

open OMA.S_oeis_a308021 Finset

-- The least possible sum of k distinct positive integers.
private lemma boundSum (s : Finset ℕ) (h : ∀ x ∈ s, 1 ≤ x) :
    s.card*(s.card+1) ≤ 2*∑ x ∈ s, x := by
  induction s using induction_on_max with
  | empty => simp
  | insert m s lt ih =>
    have hm : m ∉ s := fun e => lt_irrefl _ (lt m e)
    have t : insert m s ⊆ Icc 1 m := fun x hx =>
      mem_Icc.mpr ⟨h x hx,by rcases mem_insert.mp hx with rfl|u <;> grind⟩
    have e := card_le_card t
    simp [hm] at e ⊢
    nlinarith [ih fun x hx => h _ (mem_insert_of_mem hx)]

-- With a missing distance h, the first of the two positions v, v+h
-- to be visited must move to a position at most the other one.
private lemma forced (s d : ℕ → ℕ)
    (hs : Set.InjOn s {v | 1 ≤ v}) (hd : Set.InjOn d {v | 1 ≤ v})
    (move : ∀ v, 1 ≤ v → 1 ≤ s v ∧ 1 ≤ d v ∧ (s v+d v = v ∨ s v = v+d v))
    (h : ℕ) (hh : 1 ≤ h) (edge : ∀ v, 1 ≤ v → s v ≤ v+h ∨ s (v+h) ≤ v) : False := by
  let B := h + (Icc 1 h).sup d
  let E := ∑ v ∈ Icc 1 B, v
  let X := 4*E+1
  let U := Icc 1 X
  let large (v : ℕ) := v < s v ∧ B < d v
  let P := U.filter large
  let Q := U.filter fun v => ¬large v
  -- P and P-h are disjoint sets of positive integers.
  have big (v : ℕ) (hv : v ∈ P) : h < v ∧ v+h < s v := by
    obtain ⟨e,a,b⟩ := mem_filter.mp hv
    have p := (mem_Icc.mp e).1
    have := move v p
    have l : h < v := by
      by_contra! g
      have := le_sup (f := d) (mem_Icc.mpr ⟨p,g⟩ : v ∈ Icc 1 h)
      unfold B at b
      omega
    unfold B at b
    omega
  let f (v : ℕ) := v-h
  have inj : Set.InjOn f P := by
    intro x hx y hy e
    have := big x hx
    have := big y hy
    unfold f at e
    omega
  have dis : Disjoint P (P.image f) := by
    rw [disjoint_left]
    intro x hx hfy
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hfy
    have := big y hy
    have := big (f y) hx
    have k := edge (f y) (by unfold f; omega)
    rw [show f y+h=y by unfold f; omega] at k
    unfold f at *
    omega
  have ps : P.card*(P.card+1) ≤ ∑ x ∈ P, x := by
    have lb := boundSum (P ∪ P.image f) (by
      intro x hx
      rcases mem_union.mp hx with u|u
      · exact le_trans hh (big x u).1.le
      obtain ⟨y,hy,rfl⟩ := mem_image.mp u
      have := big y hy
      unfold f
      omega)
    rw [card_union_of_disjoint dis,card_image_of_injOn inj,sum_union dis,sum_image inj] at lb
    have t : ∑ x ∈ P, (f x+1) ≤ ∑ x ∈ P, x :=
      sum_le_sum fun x hx => by have := big x hx; unfold f; omega
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at t
    nlinarith
  -- On Q, add the two distinct-positive-integer bounds. Only the
  -- finitely many distances at most B contribute an error.
  have pos (v : ℕ) (h : v ∈ Q) := (mem_Icc.mp (mem_filter.mp h).1).1
  have lower (g : ℕ → ℕ) (hg : Set.InjOn g {v | 1 ≤ v}) (p : ∀ v ∈ Q,1 ≤ g v) :
      Q.card*(Q.card+1) ≤ 2*∑ v ∈ Q, g v := by
    have q := hg.mono (show (Q:Set ℕ) ⊆ {v | 1 ≤ v} from fun _ h => pos _ h)
    have r := boundSum (Q.image g) (by simpa using p)
    rwa [card_image_of_injOn q,sum_image q] at r
  have l := lower s hs fun v hv => (move v (pos v hv)).1
  have k := lower d hd fun v hv => (move v (pos v hv)).2.1
  have a : ∑ v ∈ Q, (s v+d v) ≤ ∑ v ∈ Q, (v+2*(if d v ≤ B then d v else 0)) := by
    refine sum_le_sum fun v hv => ?_
    have := move v (pos v hv)
    have g := (mem_filter.mp hv).2
    unfold large at g
    split <;> omega
  have b : ∑ v ∈ Q, (if d v ≤ B then d v else 0) ≤ E := by
    rw [← sum_filter]
    trans ∑ x ∈ (Q.filter fun v => d v ≤ B).image d, x
    · rw [sum_image (hd.mono (fun _ h => pos _ (mem_filter.mp h).1))]
    refine sum_le_sum_of_subset ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨(move y (pos y (mem_filter.mp hy).1)).2.1,(mem_filter.mp hy).2⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at a
  have tot : P.card + Q.card = X := by
    rw [card_filter_add_card_filter_not]
    simp [U]
  have eq : 2*((∑ v ∈ P,v)+(∑ v ∈ Q,v)) = X*(X+1) := by
    rw [sum_filter_add_sum_filter_not]
    have tr (k : ℕ) : 2*∑ v ∈ Icc 1 k,v = k*(k+1) := by
      induction k with
      | zero => simp
      | succ n ih => rw [sum_Icc_succ_top (by omega),mul_add,ih]; ring
    exact tr X
  have sq : X^2 ≤ 2*(P.card^2 + Q.card^2) := by
    rw [← tot]
    zify
    nlinarith [sq_nonneg ((P.card:ℤ)-Q.card)]
  have : X = 4*E+1 := rfl
  nlinarith

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308021.main := by
  intro R a W
  have pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ R t := by
    obtain rfl|h := ht.eq_or_lt
    · simp [W.1]
    obtain ⟨t,rfl⟩ : ∃ k,t=k+1 := ⟨t-1,by omega⟩
    exact (W.2 t (by omega)).1.1.1
  have skip (i t : ℕ) (hi : 1 ≤ i) (h : i < t) : R i ≠ R t := by
    obtain ⟨t,rfl⟩ : ∃ k,t=k+1 := ⟨t-1,by omega⟩
    exact (W.2 t (by omega)).1.1.2.1 i hi (by omega)
  have ri : Set.InjOn R {i | 1 ≤ i} := by
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt fun h => skip j i hj h e.symm)
      (le_of_not_gt fun h => skip i j hi h e)
  -- At a sufficiently high record, the difference down to a missed
  -- position n cannot have been used. Its smaller endpoint would be ≤ n.
  have cover (n : ℕ) (hn : 1 ≤ n) : ∃ t, 1 ≤ t ∧ R t = n := by
    have late (m : ℕ) : ∃ T, ∀ i, T < i → m < R i := by
      have fin : Set.Finite {i | 1 ≤ i ∧ R i ≤ m} :=
        Set.Finite.of_finite_image (f := R)
          ((Set.finite_Iic m).subset (by rintro _ ⟨i,h,rfl⟩; exact h.2))
          (ri.mono fun _ h => h.1)
      obtain ⟨T,hT⟩ := fin.bddAbove
      exact ⟨T,fun i h => lt_of_not_ge fun g => h.not_ge (hT ⟨by omega,g⟩)⟩
    obtain ⟨T,hT⟩ := late n
    let B := (Icc 1 T).sup fun i => R i + a (R i)
    have small (i : ℕ) (hi : 1 ≤ i) (u : i ≤ T) : R i + a (R i) ≤ B :=
      le_sup (f := fun j => R j + a (R j)) (mem_Icc.mpr ⟨hi,u⟩)
    have ex : ∃ i,1 ≤ i ∧ n+B < R i := by
      obtain ⟨k,hk⟩ := late (n+B)
      exact ⟨k+1,by omega,hk _ (by omega)⟩
    let t := Nat.find ex
    have st : 1 ≤ t ∧ n+B < R t := Nat.find_spec ex
    have ht : T < t := by
      by_contra! f
      have := small t st.1 f
      omega
    have maxR (i : ℕ) (hi : 1 ≤ i) (h : i ≤ t) : R i ≤ R t := by
      rcases h.eq_or_lt with rfl|g
      · rfl
      exact le_trans (le_of_not_gt fun b => Nat.find_min ex g ⟨hi,b⟩) st.2.le
    by_contra! missed
    suffices R (t+1) ≤ n by have := hT (t+1) (by omega); omega
    refine (W.2 t st.1).1.2 ⟨hn,fun i h _ => missed i h,R t-n,by omega,?_,Or.inl (by omega)⟩
    intro k hk h
    by_cases f : k ≤ T
    · have := small k hk f
      omega
    have := (W.2 k hk).2.2.2
    have := maxR k hk h.le
    have := maxR (k+1) (by omega) h
    have := hT k (by omega)
    have := hT (k+1) (by omega)
    omega
  refine ⟨cover,?_⟩
  choose! τ ht eq using cover
  let s (v : ℕ) := R (τ v+1)
  have inj : Set.InjOn a {v | 1 ≤ v} := by
    intro v hv w hw e
    rw [← eq v hv,← eq w hw] at e ⊢
    rcases lt_trichotomy (τ v) (τ w) with h|h|h
    · exact ((W.2 _ (ht w hw)).2.2.1 _ (ht v hv) h e).elim
    · rw [h]
    · exact ((W.2 _ (ht v hv)).2.2.1 _ (ht w hw) h e.symm).elim
  have move (v : ℕ) (hv : 1 ≤ v) : 1 ≤ s v ∧ 1 ≤ a v ∧ (s v+a v=v ∨ s v=v+a v) := by
    have g := (W.2 _ (ht v hv)).2
    rw [eq v hv] at g
    exact ⟨pos _ (by omega),g.1,g.2.2⟩
  refine ⟨fun v hv => (move v hv).2.1,inj,?_⟩
  intro h hh
  change 1 ≤ h at hh
  by_contra miss
  have next (v w : ℕ) (hv : 1 ≤ v) (hw : 1 ≤ w) (t : τ v < τ w)
      (e : w+h = v ∨ w = v+h) : s v ≤ w := by
    refine (W.2 _ (ht v hv)).1.2 ⟨hw,?_,h,hh,?_,by rw [eq v hv]; exact e⟩
    · intro i hi u
      rw [← eq w hw]
      exact skip i _ hi (by omega)
    exact fun k hk _ f => miss ⟨_,pos k hk,f⟩
  refine forced s a ?_ inj move h hh ?_
  · intro v hv w hw e
    have k : τ v + 1 = τ w + 1 := ri (by show 1 ≤ _; omega) (by show 1 ≤ _; omega) e
    rw [← eq v hv,← eq w hw,Nat.succ.inj k]
  intro v hv
  have u : 1 ≤ v+h := by omega
  rcases lt_trichotomy (τ v) (τ (v+h)) with t|t|t
  · exact Or.inl (next v _ hv u t (Or.inr rfl))
  · have e := eq v hv
    rw [t,eq _ u] at e
    omega
  exact Or.inr (next _ v u hv t (Or.inl rfl))
