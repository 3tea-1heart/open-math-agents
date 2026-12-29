import OMAStatements.S_mo_486380

/-!
Source: https://mathoverflow.net/questions/486380
Credit: @Kay0k1

The stationary sets come from an Ulam matrix. A finite product is distributive because a decreasing
sequence of conditions can be closed off at a point of the smallest stationary set. In the full
product the generic clubs have empty intersection, and an increasing ω-sequence that visits each of
them infinitely often is coded by a new real.
-/

namespace OMA.S_mo_486380

open Cardinal

/-! ### The first uncountable ordinal -/

lemma countable_Iio (a : W1) : (Set.Iio a).Countable :=
  le_aleph0_iff_set_countable.1 <| lt_aleph_one_iff.1 <| by simpa using mk_Iio_lt a (by simp)

lemma cof_ne : Order.cof W1 ≠ ℵ₀ := by
  simpa using aleph0_lt_aleph_one.ne'

lemma bdd {s : Set W1} (hs : s.Countable) : ∃ b, ∀ x ∈ s, x < b :=
  not_isCofinal_iff.1 fun h => by simpa using (Order.cof_le h).trans hs.le_aleph0

lemma exists_min {s : Set W1} (hs : s.Nonempty) : ∃ x, IsLeast s x :=
  ⟨_, wellFounded_lt.min_mem s hs, fun _ h => wellFounded_lt.min_le h⟩

lemma exists_lub {s : Set W1} (hs : s.Countable) : ∃ x, IsLUB s x :=
  let ⟨b, hb⟩ := bdd hs
  exists_min ⟨b, fun x hx => (hb x hx).le⟩

lemma stationary_unb {T : Set W1} (hT : IsStationary T) (a : W1) : ∃ x ∈ T, a < x := by
  obtain ⟨b, hb⟩ := bdd (Set.countable_singleton a)
  obtain ⟨x, hx, h⟩ := hT (t := Set.Ici b)
    ⟨(isUpperSet_Ici b).dirSupClosed, fun x => ⟨_, le_max_left b x, le_max_right b x⟩⟩
  exact ⟨x, hx, (hb a rfl).trans_le h⟩

/-- Ulam: there are infinitely many disjoint stationary sets. -/
lemma ulam : ∃ g : W1 → ℕ, ∀ n, IsStationary {x | g x = n} := by
  choose f hf using fun b : W1 => Set.countable_iff_exists_injOn.1 (countable_Iio b)
  let M : ℕ → W1 → Set W1 := fun n a => {b | a < b ∧ f b a = n}
  have h : ∀ a, ∃ n, IsStationary (M n a) := fun a =>
    (isStationary_iUnion_iff_of_countable cof_ne).1 fun t ht =>
      have := Nonempty.intro a
      let ⟨x, hx, h⟩ := stationary_unb (ht.isStationary cof_ne) a
      ⟨x, Set.mem_iUnion.2 ⟨_, h, rfl⟩, hx⟩
  choose n hn using h
  obtain ⟨m, _⟩ := exists_infinite_fiber' n (by simp)
  let e := Infinite.natEmbedding (n ⁻¹' {m})
  refine ⟨fun b => Classical.epsilon fun i => b ∈ M m (e i), fun i => ?_⟩
  have h : n (e i) = m := (e i).2
  refine (h ▸ hn (e i)).mono fun b hb => ?_
  have h := Classical.epsilon_spec (p := fun i => b ∈ M m (e i)) ⟨i, hb⟩
  exact e.injective (Subtype.ext (hf b h.1 hb.1 (h.2.trans hb.2.symm)))

/-! ### Club shooting -/

section shooting

variable {S : Set W1}

/-- Add a point on top. -/
def ext (c : ClubShooting S) (x : W1) (hx : x ∈ S) : ClubShooting S where
  carrier := insert x c.carrier
  sub := Set.insert_subset hx c.sub
  countable := c.countable.insert x
  closed := dirSupClosed_iff_of_linearOrder.1 <|
    (PartialOrder.dirSupClosed_singleton x).union (dirSupClosed_iff_of_linearOrder.2 c.closed)

lemma ext_le (c : ClubShooting S) (x : W1) (hx : x ∈ S) (h : ∀ y ∈ c.carrier, y < x) :
    ext c x hx ≤ c :=
  ⟨Set.subset_insert _ _, fun _ hz y hy hzy => hz.resolve_left (hzy.trans_lt (h y hy)).ne⟩

end shooting

lemma forces_of {P : Type*} [Preorder P] (τ : RealName P) (q : P) (p : ℕ → P) (hq : ∀ n, q ≤ p n)
    (h : ∀ n, ∃ b, p (n + 1) ∈ τ.A n b) : ∃ r ≤ p 0, ∃ x, ForcesEq τ r x := by
  choose x hx using h
  exact ⟨q, hq 0, x, fun n r hr => ⟨r, le_rfl, τ.lower n _ (hr.trans (hq _)) (hx n)⟩⟩

/-! ### Products over a countable set with a common stationary subset -/

/-- A finite list below a least upper bound lies below one element of the set. -/
lemma below {t : Set W1} {x : W1} (hx : IsLUB t x) (ht : t.Nonempty) (l : List W1) (hl : ∀ y ∈ l, y < x) :
    ∃ z : t, ∀ y ∈ l, y < z.1 :=
  have := ht.to_subtype
  (l.finite_toSet.eventually_all.2 fun y hy =>
    let ⟨w, hw, h⟩ := (lt_isLUB_iff hx).1 (hl y hy)
    Filter.eventually_atTop.2 ⟨(⟨w, hw⟩ : t), fun _ hz => h.trans_le hz⟩).exists

lemma product_no_reals {ι : Type} [Countable ι] (S : ι → Set W1) {T : Set W1} (hT : IsStationary T)
    (hTS : ∀ i, T ⊆ S i) : AddsNoReals (∀ i, ClubShooting (S i)) := by
  intro τ p₀
  -- heights
  choose ht hht using fun p : ∀ i, ClubShooting (S i) =>
    bdd (Set.countable_iUnion fun i => (p i).countable)
  -- one step
  have step : ∀ (n : ℕ) (p : ∀ i, ClubShooting (S i)) (a : W1), ∃ q ≤ p, (∃ b, q ∈ τ.A n b) ∧
      ∀ i, ∃ x ∈ (q i).carrier, a < x := by
    intro n p a
    obtain ⟨x, hx, h⟩ := stationary_unb hT (max a (ht p))
    obtain ⟨hax, hpx⟩ := max_lt_iff.1 h
    obtain ⟨q, hq, hb⟩ := τ.dense n fun i => ext (p i) x (hTS i hx)
    exact ⟨q, fun i => (hq i).trans (ext_le _ _ _ fun y hy =>
      (hht p y (Set.mem_iUnion_of_mem i hy)).trans hpx), hb, fun i => ⟨x, (hq i).1 (.inl rfl), hax⟩⟩
  choose E hE1 hE2 hE3 using step
  let G : List W1 → ∀ i, ClubShooting (S i) := List.rec p₀ fun a l p => E l.length p a
  -- closure points
  let K : Set W1 := {d | ∀ l : List W1, (∀ x ∈ l, x < d) → ht (G l) < d}
  have hK : IsClub K := by
    refine ⟨dirSupClosed_iff_of_linearOrder.2 fun t ht' hne x hx l hl => ?_, fun a => ?_⟩
    · obtain ⟨z, hz⟩ := below hx hne l hl
      exact (ht' z.2 l hz).trans_le (hx.1 z.2)
    · have := fun c : W1 => (countable_Iio c).to_subtype
      choose u hu using fun c : W1 =>
        bdd (Set.countable_range fun l : List (Set.Iio c) => ht (G (l.map Subtype.val)))
      let c : ℕ → W1 := Nat.rec a fun _ => u
      obtain ⟨d, hd⟩ := exists_lub (Set.countable_range c)
      refine ⟨d, fun l hl => ?_, hd.1 ⟨0, rfl⟩⟩
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := below hd ⟨_, 0, rfl⟩ l hl
      lift l to List (Set.Iio (c n)) using hn
      exact (hu _ _ ⟨l, rfl⟩).trans_le (hd.1 ⟨n + 1, rfl⟩)
  obtain ⟨d, hdT, hdK⟩ := hT hK
  -- enumerate the points below d
  obtain ⟨e, he⟩ := (countable_Iio d).exists_eq_range ⟨_, hdK [] (by simp)⟩
  let p : ℕ → ∀ i, ClubShooting (S i) := fun n => G ((List.range n).reverse.map e)
  have hp : ∀ n, p (n + 1) = E n (p n) (e n) := fun n => by simp [p, G, List.range_succ]
  have hanti : Antitone p := antitone_nat_of_succ_le fun n => (hp n).le.trans (hE1 _ _ _)
  have hlt : ∀ n i, ∀ x ∈ (p n i).carrier, x < d := fun n i x hx =>
    (hht _ x (Set.mem_iUnion_of_mem i hx)).trans
      (hdK _ (List.forall_mem_map.2 fun k _ => he.ge ⟨k, rfl⟩))
  have key : ∀ n i m, ∀ x ∈ (p m i).carrier, ∀ y ∈ (p n i).carrier, x ≤ y → x ∈ (p n i).carrier :=
    fun n i m x hx => (hanti (le_max_right m n) i).2 x ((hanti (le_max_left m n) i).1 hx)
  let q : ∀ i, ClubShooting (S i) := fun i =>
    { carrier := insert d (⋃ n, (p n i).carrier)
      sub := Set.insert_subset (hTS i hdT) (Set.iUnion_subset fun n => (p n i).sub)
      countable := (Set.countable_iUnion fun n => (p n i).countable).insert d
      closed := fun t ht' hne x hx => by
        have h : ⋃ n, (p n i).carrier ⊆ Set.Iio d := Set.iUnion_subset fun n => hlt n i
        refine (hx.2 fun y hy => (ht' hy).elim le_of_eq fun h' => (h h').le : x ≤ d).eq_or_lt.imp_right
          fun h1 => ?_
        obtain ⟨n, rfl⟩ := he.le h1
        obtain ⟨z, hz, hxz⟩ := hE3 n (p n) (e n) i
        rw [← hp] at hz
        refine Set.mem_iUnion.2 ⟨_, (p (n + 1) i).closed t (fun y hy => ?_) hne _ hx⟩
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ((ht' hy).resolve_left ((hx.1 hy).trans_lt h1).ne)
        exact key _ i m y hm z hz ((hx.1 hy).trans hxz.le) }
  refine forces_of τ q p (fun n i => ⟨fun x hx => .inr (Set.mem_iUnion_of_mem n hx), fun x hx y hy h => ?_⟩)
    fun n => hp n ▸ hE2 _ _ _
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hx.resolve_left (h.trans_lt (hlt n i y hy)).ne)
  exact key n i m x hm y hy h

/-! ### Countably closed forcings -/

lemma closed_no_reals {P : Type*} [Preorder P] (hP : CountablyClosed P) : AddsNoReals P := by
  intro τ p₀
  choose E hE1 hE2 using τ.dense
  obtain ⟨q, hq⟩ := hP (Nat.rec p₀ E) (antitone_nat_of_succ_le fun n => hE1 _ _)
  exact forces_of τ q _ hq fun n => hE2 _ _

/-! ### The full product -/

section full

variable (S : ℕ → Set W1)

/-- `p` decides the `k`-th point of the generic sequence to be `x`: the sequence starts at the least
ordinal, and the next point is the least point above the last one in the club with the number
`(unpair k).1`. -/
def Dec (p : ∀ i, ClubShooting (S i)) : ℕ → W1 → Prop
  | 0, x => IsLeast Set.univ x
  | k + 1, x => ∃ y, Dec p k y ∧ IsLeast ((p k.unpair.1).carrier ∩ Set.Ioi y) x

variable {S}

lemma Dec.unique {p : ∀ i, ClubShooting (S i)} : ∀ {k : ℕ} {x x' : W1}, Dec S p k x →
    Dec S p k x' → x = x'
  | 0, _, _, h, h' => IsLeast.unique h h'
  | _ + 1, _, _, ⟨_, h1, h2⟩, ⟨_, h3, h4⟩ => by
    obtain rfl := Dec.unique h1 h3
    exact h2.unique h4

lemma Dec.mono {p q : ∀ i, ClubShooting (S i)} (hq : q ≤ p) : ∀ {k : ℕ} {x : W1}, Dec S p k x →
    Dec S q k x
  | 0, _, h => h
  | _ + 1, x, ⟨y, h1, h2, h3⟩ => ⟨y, Dec.mono hq h1, ⟨(hq _).1 h2.1, h2.2⟩, fun z hz =>
      (le_total x z).elim id fun h => h3 ⟨(hq _).2 z hz.1 x h2.1 h, hz.2⟩⟩

lemma above (hS : ∀ i, IsStationary (S i)) (i : ℕ) (c : ClubShooting (S i)) (y : W1) :
    ∃ x ∈ S i, y < x ∧ ∀ z ∈ c.carrier, z < x := by
  obtain ⟨b, hb⟩ := bdd (c.countable.insert y)
  obtain ⟨x, hx, h⟩ := stationary_unb (hS i) b
  exact ⟨x, hx, Set.forall_mem_insert.1 fun z hz => (hb z hz).trans h⟩

/-- A condition that decides the point `k` but not the point `k + 1` has, for all large `x` in the set,
an extension that decides the point `k + 1` to be `x`. -/
lemma Dec.free {p : ∀ i, ClubShooting (S i)} {k : ℕ} {y : W1} (hy : Dec S p k y)
    (hno : ¬ ∃ x, Dec S p (k + 1) x) {x : W1} (hx : x ∈ S k.unpair.1) (hyx : y < x)
    (hx' : ∀ z ∈ (p k.unpair.1).carrier, z < x) : ∃ q ≤ p, Dec S q (k + 1) x := by
  have hq := (update_le_self_iff (x := p)).2 (ext_le _ x hx hx')
  refine ⟨_, hq, y, Dec.mono hq hy, ?_⟩
  rw [Function.update_self]
  refine ⟨⟨.inl rfl, hyx⟩, fun z ⟨hz, hyz⟩ => hz.elim ge_of_eq fun h => absurd ?_ hno⟩
  obtain ⟨m, hm⟩ := exists_min (⟨z, h, hyz⟩ : ((p k.unpair.1).carrier ∩ Set.Ioi y).Nonempty)
  exact ⟨m, y, hy, hm⟩

lemma Dec.dense (hS : ∀ i, IsStationary (S i)) (p : ∀ i, ClubShooting (S i)) :
    ∀ k, ∃ q ≤ p, ∃ x, Dec S q k x
  | 0 => ⟨p, le_rfl, exists_min ((hS 0).nonempty.mono (Set.subset_univ _))⟩
  | k + 1 => by
    obtain ⟨q, hq, y, hy⟩ := Dec.dense hS p k
    by_cases h : ∃ x, Dec S q (k + 1) x
    · exact ⟨q, hq, h⟩
    obtain ⟨x, hx, hyx, hx'⟩ := above hS k.unpair.1 (q k.unpair.1) y
    obtain ⟨r, hr, h⟩ := Dec.free hy h hx hyx hx'
    exact ⟨r, hr.trans hq, x, h⟩

lemma full_adds (hS : ∀ i, IsStationary (S i)) (hempty : ∀ x, ∃ i, x ∉ S i) :
    AddsReal (∀ i, ClubShooting (S i)) := by
  obtain ⟨R⟩ : Nonempty (W1 ↪ (ℕ → Bool)) := (le_def _ _).1 (by simpa using aleph_one_le_continuum)
  let τ : RealName (∀ i, ClubShooting (S i)) :=
    { A := fun n b => {p | ∃ x, Dec S p n.unpair.1 x ∧ R x n.unpair.2 = b}
      lower := fun _ _ _ _ hq ⟨x, h1, h2⟩ => ⟨x, Dec.mono hq h1, h2⟩
      disjoint := fun _ _ ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => by
        rw [Dec.unique h1 h3, h4] at h2
        exact Bool.false_ne_true h2
      dense := fun n p =>
        let ⟨q, hq, x, hx⟩ := Dec.dense hS p n.unpair.1
        ⟨q, hq, _, x, hx, rfl⟩ }
  refine ⟨τ, fun p x hp => ?_⟩
  -- an extension that decides a point is coded by x
  have hcode : ∀ k y, ∀ q ≤ p, Dec S q k y → R y = fun m => x (Nat.pair k m) := fun k y q hq hy => by
    funext m
    obtain ⟨r, hr, z, hz, h⟩ := hp (Nat.pair k m) q hq
    rw [Nat.unpair_pair] at hz h
    exact Dec.unique (Dec.mono hr hy) hz ▸ h
  -- so p decides all points
  have hdec : ∀ k, ∃ y, Dec S p k y := fun k => by
    induction k with
    | zero => exact exists_min ((hS 0).nonempty.mono (Set.subset_univ _))
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      by_contra hno
      obtain ⟨x1, h1, h2, h3⟩ := above hS k.unpair.1 (p k.unpair.1) y
      obtain ⟨x2, h4, h5, -⟩ := above hS k.unpair.1 (p k.unpair.1) x1
      obtain ⟨q1, hq1, hd1⟩ := Dec.free hy hno h1 h2 h3
      obtain ⟨q2, hq2, hd2⟩ := Dec.free hy hno h4 (h2.trans h5) fun z hz => (h3 z hz).trans h5
      exact h5.ne (R.injective ((hcode _ _ q1 hq1 hd1).trans (hcode _ _ q2 hq2 hd2).symm))
  choose a ha using hdec
  have hstep : ∀ k, a (k + 1) ∈ (p k.unpair.1).carrier ∧ a k < a (k + 1) := fun k => by
    obtain ⟨y, h1, h2⟩ := ha (k + 1)
    obtain rfl := Dec.unique h1 (ha k)
    exact h2.1
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun k => (hstep k).2
  obtain ⟨d, hd⟩ := exists_lub (Set.countable_range a)
  obtain ⟨i, hi⟩ := hempty d
  refine hi ((p i).sub ((p i).closed (Set.range fun m => a (Nat.pair i m + 1))
    (Set.range_subset_iff.2 fun m => by
      have h := (hstep (Nat.pair i m)).1
      rwa [Nat.unpair_pair] at h) (Set.range_nonempty _) d
    ⟨Set.forall_mem_range.2 fun m => hd.1 ⟨_, rfl⟩, fun b hb => hd.2 (Set.forall_mem_range.2 fun m => ?_)⟩))
  exact (hmono.monotone ((Nat.right_le_pair i m).trans (Nat.le_succ _))).trans (hb ⟨m, rfl⟩)

end full

end OMA.S_mo_486380

open OMA.S_mo_486380 in
theorem OMA.solution : type_of% @OMA.S_mo_486380.main := by
  refine ⟨?_, fun Q _ hQ => closed_no_reals fun s hs => ?_⟩
  · obtain ⟨g, hg⟩ := ulam
    let S : ℕ → Set W1 := fun n => {x | n ≤ g x}
    have h2 : ∀ n, IsStationary (S n) := fun n => (hg n).mono fun x => ge_of_eq
    exact ⟨S, fun n x => n.le_succ.trans, h2,
      fun n => (hg n).mono fun x hx => ⟨ge_of_eq hx, (Nat.lt_succ_of_le hx.le).not_ge⟩,
      fun n => product_no_reals (fun i : Fin n => S i) (h2 n) fun i x => i.2.le.trans,
      full_adds h2 fun x => ⟨g x + 1, Nat.not_succ_le_self _⟩⟩
  · choose q hq using fun i => hQ i (s · i) fun m n h => hs h i
    exact ⟨q, fun n i => hq i n⟩
