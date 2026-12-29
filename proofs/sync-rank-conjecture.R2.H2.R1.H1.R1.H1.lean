import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H1_R1

-- Step sync-rank-conjecture.R2.H2.R1.H1.R1.H1
-- Credit: @Cube-Oakley

open OMA.S_sync_rank_conjecture OMA.R_sync_rank_conjecture_R2_H2_R1 Finset

/-!
# Merging fibers by sweeping the quotient

Source: https://arxiv.org/pdf/2511.09703#page=3, section 2.1.
The minimum kernel here identifies every mergeable pair. Every word
therefore induces a permutation of its classes. A word collapsing one
class can be reused on all classes, charging for the distance to the
nearest class that still needs to be collapsed.

* For a class of size two, count binary colorings that continue to
  separate the two states in every such class after short words. A
  strict decrease costs at least half of the colorings.
* Otherwise, write n = 3r + e with r the minimum rank and e ≤ 2.
  First shrink triples until the rank is at most 2r. Then shrink pairs.
  The counts exclude sets already compressed by short words and
  subtract the sets still available as starting points.
* For two classes of size four, a failure by one letter would force
  the first six pairs to be two disjoint triangles. The seventh pair
  cannot then exist.
-/

variable {n k : ℕ}

private theorem run_append (δ : Aut n k) (u v : List (Fin k)) (x : Fin n) :
    act δ (u ++ v) x = act δ v (act δ u x) := List.foldl_append

/-- Every word induces a permutation of the classes. Prepending it
cannot increase the number of classes or identify two of them. -/
private theorem same_class (δ : Aut n k) (m : List (Fin k))
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (w : List (Fin k)) (x y : Fin n) :
    act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y := by
  classical
  let g := act δ m
  let f := act δ (w ++ m)
  let I := univ.image g
  let J := univ.image f
  have ref (a b) (h : f a = f b) : g a = g b := fixed a b ⟨w ++ m,h⟩
  have sub : J ⊆ I := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨act δ w b,mem_univ _,(run_append δ w m b).symm⟩
  have pick (z : Fin n) : ∃ a, z ∈ J → f a = z := by
    by_cases h : z ∈ J
    · obtain ⟨a,_,ha⟩ := mem_image.mp h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨x,fun hz => (h hz).elim⟩
  choose s hs using pick
  have at_f (a) : g (s (f a)) = g a :=
    ref _ _ (hs _ (mem_image_of_mem _ (mem_univ _)))
  have surj : I ⊆ J.image (g ∘ s) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨f b,mem_image_of_mem _ (mem_univ _),at_f b⟩
  have inj : Set.InjOn (g ∘ s) (J : Set (Fin n)) :=
    card_image_iff.mp (le_antisymm card_image_le ((card_le_card sub).trans (card_le_card surj)))
  rw [← run_append,← run_append]
  exact ⟨ref x y,fun h => inj (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))
    ((at_f x).trans (h.trans (at_f y).symm))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3363936c5b4334425e7398e2707b856b2cd8e2f5/reductions/sync-rank-conjecture.R2.H2.R1.lean#L306-L333 (via LTS Wiki)
-- Adapted from @remuonageru's lower bound in half_fiber.
/-- A state omitted by a minimum image cannot be alone in its class. -/
private lemma class_lower (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w))
    (z) (hz : z ∈ univ.image (act δ m)) :
    2 ≤ (univ.filter fun p => act δ m p = z).card := by
  obtain ⟨x,hx,ex⟩ := mem_image.mp hz
  obtain ⟨w,_,hw⟩ := miss x
  have onto : (univ.image (act δ w)).image (act δ m) = univ.image (act δ m) := by
    apply eq_of_subset_of_card_le (image_subset_image (subset_univ _))
    rw [image_image,show act δ m ∘ act δ w = act δ (w ++ m) from
      funext fun t => (run_append δ w m t).symm]
    exact hm (w ++ m)
  obtain ⟨p,hp,he⟩ := mem_image.mp (onto.symm ▸ hz :
    z ∈ (univ.image (act δ w)).image (act δ m))
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,ex⟩,p,mem_filter.mpr ⟨mem_univ _,he⟩,
    fun h => hw (h.symm ▸ hp)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3363936c5b4334425e7398e2707b856b2cd8e2f5/reductions/sync-rank-conjecture.R2.H2.R1.lean#L114-L170 (via LTS Wiki)
-- Use the shortest route argument of @remuonageru on classes.
/-- The first and last segments of a shortest route avoid the target
and the starting classes respectively. No class is visited twice. -/
private lemma route (δ : Aut n k) (g : Fin n → Fin n)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (A B : Finset (Fin n)) (ha : ∃ x, g x ∈ A) (hb : ∃ y, g y ∈ B) :
    ∃ (x : Fin n) (w : List (Fin k)), g x ∈ A ∧ g (act δ w x) ∈ B ∧
      w.length ≤ ((univ.image g) \ A).card ∧ w.length ≤ ((univ.image g) \ B).card := by
  classical
  have ex : ∃ t : ℕ, ∃ x, g x ∈ A ∧ ∃ w, (w : List (Fin k)).length = t ∧ g (act δ w x) ∈ B := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    obtain ⟨w,hw⟩ := hc x y
    exact ⟨w.length,x,hx,w,rfl,hw.symm ▸ hy⟩
  obtain ⟨x,hx,w,len,hw⟩ := Nat.find_spec ex
  have best (p) (hp : g p ∈ A) (v) (hv : g (act δ v p) ∈ B) : w.length ≤ v.length :=
    len.le.trans (Nat.find_min' ex ⟨p,hp,v,rfl,hv⟩)
  let z (i : ℕ) := act δ (w.take i) x
  have last (i) : g (act δ (w.drop i) (z i)) ∈ B := by
    unfold z
    rw [← run_append,List.take_append_drop]
    exact hw
  have distinct (i j : ℕ) (lt : i < j) (le : j ≤ w.length) (h : g (z i) = g (z j)) : False := by
    have hit : g (act δ (w.take i ++ w.drop j) x) ∈ B := by
      rw [run_append]
      exact ((stable (w.drop j) _ _).mpr h).symm ▸ last j
    have bd := best x hx _ hit
    rw [List.length_append,List.length_take,List.length_drop] at bd
    omega
  have inject (i j) (hi : i ≤ w.length) (hj : j ≤ w.length)
      (h : g (z i) = g (z j)) : i = j := by
    rcases lt_trichotomy i j with l|e|l
    · exact (distinct i j l hj h).elim
    · exact e
    · exact (distinct j i l hi h.symm).elim
  refine ⟨x,w,hx,hw,?_,?_⟩
  · rw [← card_range w.length]
    refine card_le_card_of_injOn (fun i => g (z (i+1))) ?_ ?_
    · intro i hi
      have lt := mem_range.mp hi
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),fun h => ?_⟩
      have bd := best _ h _ (last (i+1))
      rw [List.length_drop] at bd
      omega
    · intro i hi j hj e
      exact Nat.succ.inj (inject _ _ (mem_range.mp hi) (mem_range.mp hj) e)
  · rw [← card_range w.length]
    refine card_le_card_of_injOn (fun i => g (z i)) ?_ ?_
    · intro i hi
      have lt := mem_range.mp hi
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),fun h => ?_⟩
      have bd := best x hx (w.take i) h
      rw [List.length_take] at bd
      omega
    · intro i hi j hj e
      exact inject _ _ (mem_range.mp hi).le (mem_range.mp hj).le e

/-- Repeatedly move the nearest outstanding class to a class that a
fixed word collapses. With t classes still to visit, the route costs
at most r - t, since all t offer possible starting points. -/
private lemma sweep (δ : Aut n k) (g : Fin n → Fin n)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (a : Fin n) (ha : a ∈ univ.image g)
    (v : List (Fin k)) (reset : ∀ x y, g x = a → g y = a → act δ v x = act δ v y)
    (T : Finset (Fin n)) (sub : T ⊆ univ.image g) :
    ∃ w : List (Fin k), (∀ x y, g x ∈ T → g x = g y → act δ w x = act δ w y) ∧
      2*w.length + T.card * (T.card + 1) ≤ 2*T.card*((univ.image g).card + v.length) := by
  classical
  let I := univ.image g
  obtain ⟨b,_,hb⟩ := mem_image.mp ha
  have pick (t : Fin n) : ∃ x, t ∈ I → g x = t := by
    by_cases h : t ∈ I
    · obtain ⟨x,_,hx⟩ := mem_image.mp h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨b,fun ht => (h ht).elim⟩
  choose s hs using pick
  induction nT : T.card using Nat.strong_induction_on generalizing T with
  | h tsize ih =>
    subst tsize
    by_cases hz : T = ∅
    · subst T
      exact ⟨[],by simp,by simp⟩
    obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr hz
    obtain ⟨x,u,hx,hit,short,_⟩ := route δ g stable hc T {a}
      ⟨s t,(hs t (sub ht)).symm ▸ ht⟩ ⟨b,mem_singleton.mpr hb⟩
    rw [card_sdiff_of_subset sub] at short
    let f := fun i => g (act δ (u ++ v) (s i))
    have inj : Set.InjOn f (↑(T.erase (g x)) : Set (Fin n)) := by
      intro i hi j hj e
      have h := (stable (u ++ v) _ _).mp e
      rwa [hs i (sub (mem_erase.mp hi).2),hs j (sub (mem_erase.mp hj).2)] at h
    let U := (T.erase (g x)).image f
    have dec : U.card + 1 = T.card := by
      unfold U
      rw [card_image_of_injOn inj,card_erase_add_one hx]
    have su : U ⊆ I := image_subset_iff.mpr fun i _ => mem_image_of_mem _ (mem_univ _)
    obtain ⟨w,hw,bound⟩ := ih U.card (by omega) U su rfl
    refine ⟨u ++ v ++ w,?_,?_⟩
    · intro p q hp he
      rw [run_append δ (u ++ v) w p,run_append δ (u ++ v) w q]
      by_cases e : g p = g x
      · rw [run_append,run_append]
        have at_x := mem_singleton.mp hit
        exact congrArg (act δ w) (reset _ _ (((stable u _ _).mpr e).trans at_x)
          (((stable u _ _).mpr (he.symm.trans e)).trans at_x))
      · refine hw _ _ ?_ ((stable (u ++ v) _ _).mpr he)
        exact mem_image.mpr ⟨g p,mem_erase.mpr ⟨e,hp⟩,
          (stable _ _ _).mpr (hs _ (sub hp))⟩
    · have size := card_le_card sub
      rw [List.length_append,List.length_append,← dec]
      have bd : u.length + U.card + 1 ≤ (univ.image g).card := by omega
      nlinarith

private lemma sweep_all (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (a : Fin n) (ha : a ∈ univ.image (act δ m))
    (v : List (Fin k)) (reset : ∀ x y, act δ m x = a → act δ m y = a → act δ v x = act δ v y)
    (budget : rank δ m * (rank δ m + 2*v.length) ≤ 2*(n - rank δ m)^2 + rank δ m) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  classical
  obtain ⟨w,hw,hb⟩ := sweep δ (act δ m) stable hc a ha v reset _ Subset.rfl
  refine ⟨w,le_antisymm ?_ (hm w),?_⟩
  · let J := univ.image (act δ w)
    have pick (t : Fin n) : ∃ x, t ∈ J → act δ w x = t := by
      by_cases h : t ∈ J
      · obtain ⟨x,_,hx⟩ := mem_image.mp h
        exact ⟨x,fun _ => hx⟩
      · exact ⟨a,fun ht => (h ht).elim⟩
    choose s hs using pick
    refine card_le_card_of_injOn (fun t => act δ m (s t))
      (fun _ _ => mem_image_of_mem _ (mem_univ _)) ?_
    intro i hi j hj e
    exact (hs i hi).symm.trans ((hw _ _ (mem_image_of_mem _ (mem_univ _)) e).trans (hs j hj))
  · unfold rank at *
    nlinarith

/-- For a nonempty family of mergeable pairs, consider colorings
keeping the two ends distinct after every word up to a given length.
Each additional letter at least halves the number of colorings. -/
private lemma halve (δ : Aut n k) (m : List (Fin k)) (P : Fin n → Fin n → Prop)
    (ex : ∃ x y, P x y ∧ act δ m x = act δ m y)
    (G : ℕ → Finset (Fin n → Bool))
    (spec : ∀ t c, c ∈ G t ↔ ∀ x y, P x y → ∀ w : List (Fin k), w.length ≤ t →
      c (act δ w x) ≠ c (act δ w y)) (t : ℕ) :
    2 * (G (t+1)).card ≤ (G t).card := by
  classical
  by_cases h : (G (t+1)).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨base,hb⟩ := h
  have sub : G (t+1) ⊆ G t := by
    intro c hc
    exact (spec _ _).mpr fun x y hp w hw =>
      (spec _ _).mp hc x y hp w (by omega)
  have strict : ∃ bad ∈ G t, bad ∉ G (t+1) := by
    by_contra! h
    have inv (w : List (Fin k)) : base ∘ act δ w ∈ G t := by
      induction w with
      | nil => exact sub hb
      | cons a w ih =>
        refine (spec _ _).mpr fun x y hp v hv => ?_
        have sep := (spec _ _).mp (h _ ih) x y hp (v ++ [a]) (by simp; omega)
        rw [run_append δ v [a] x,run_append δ v [a] y] at sep
        exact sep
    obtain ⟨x,y,hp,he⟩ := ex
    exact (spec _ _).mp (inv m) x y hp [] (Nat.zero_le _) (congrArg base he)
  obtain ⟨bad,hbad,out⟩ := strict
  let f := fun (c : Fin n → Bool) i => (c i ^^ base i) ^^ bad i
  have xorRule : ∀ a b c d e f : Bool, a ≠ b → c ≠ d →
      (((a ^^ c) ^^ e) ≠ ((b ^^ d) ^^ f) ↔ e ≠ f) := by decide
  have send : Set.MapsTo f (↑(G (t+1)) : Set (Fin n → Bool)) (↑(G t \ G (t+1))) := by
    intro c hc
    have rule (x y) (hp : P x y) (w : List (Fin k)) (hw : w.length ≤ t+1) :
        f c (act δ w x) ≠ f c (act δ w y) ↔ bad (act δ w x) ≠ bad (act δ w y) :=
      xorRule _ _ _ _ _ _ ((spec _ _).mp hc x y hp w hw) ((spec _ _).mp hb x y hp w hw)
    refine mem_sdiff.mpr ⟨(spec _ _).mpr ?_,fun good => out ((spec _ _).mpr ?_)⟩
    · exact fun x y hp w hw =>
        (rule x y hp w (by omega)).mpr ((spec _ _).mp hbad x y hp w hw)
    · exact fun x y hp w hw => (rule x y hp w hw).mp ((spec _ _).mp good x y hp w hw)
  have inj : Function.Injective f := by
    intro c d eq
    funext i
    exact (show ∀ a b u v : Bool, ((a ^^ u) ^^ v) = ((b ^^ u) ^^ v) → a = b by decide)
      _ _ _ _ (congrFun eq i)
  have le := card_le_card_of_injOn f send inj.injOn
  rw [card_sdiff_of_subset sub] at le
  omega

/-- Each disjoint pair already removes one bit of freedom at time zero. -/
private lemma initial_colors (g : Fin n → Fin n) (A : Finset (Fin n))
    (p q : Fin n → Fin n)
    (pair : ∀ i ∈ A, g (p i) = i ∧ g (q i) = i ∧ p i ≠ q i)
    (G : Finset (Fin n → Bool)) (sep : ∀ c ∈ G, ∀ i ∈ A, c (p i) ≠ c (q i)) :
    G.card ≤ 2^(n - A.card) := by
  classical
  let X := A.image p
  have inj : Set.InjOn p (↑A : Set (Fin n)) := by
    intro i hi j hj e
    exact (pair i hi).1.symm.trans ((congrArg g e).trans (pair j hj).1)
  have size : X.card = A.card := card_image_of_injOn inj
  let Y := univ \ X
  let r := fun (c : Fin n → Bool) => Y.filter (fun x => c x = true)
  have restricts : Set.InjOn r (↑G : Set (Fin n → Bool)) := by
    intro c hc d hd e
    have same (x) (hx : x ∉ X) : c x = d x := by
      have hy : x ∈ Y := mem_sdiff.mpr ⟨mem_univ _,hx⟩
      have iff : x ∈ r c ↔ x ∈ r d := by rw [e]
      simpa [r,hy] using iff
    funext x
    by_cases h : x ∈ X
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have outside : q i ∉ X := by
        intro hq
        obtain ⟨j,hj,he⟩ := mem_image.mp hq
        have ji := (pair j hj).1.symm.trans ((congrArg g he).trans (pair i hi).2.1)
        subst j
        exact (pair i hi).2.2 he
      exact (show ∀ a b x y : Bool, a ≠ x → b ≠ y → x = y → a = b by decide)
        _ _ _ _ (sep c hc i hi) (sep d hd i hi) (same _ outside)
    · exact same x h
  have bound : G.card ≤ Y.powerset.card :=
    card_le_card_of_injOn r (fun _ _ => mem_powerset.mpr (filter_subset _ _)) restricts
  unfold Y at bound
  rwa [card_powerset,card_sdiff_of_subset (subset_univ X),size,card_fin] at bound

/-- A single valid coloring gives one independent flip in each class. -/
private lemma flip_colors (δ : Aut n k) (g : Fin n → Fin n)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (P : Fin n → Fin n → Prop) (within : ∀ x y, P x y → g x = g y)
    (t : ℕ) (G : Finset (Fin n → Bool))
    (spec : ∀ c, c ∈ G ↔ ∀ x y, P x y → ∀ w : List (Fin k), w.length ≤ t →
      c (act δ w x) ≠ c (act δ w y))
    (ex : G.Nonempty) : 2^(univ.image g).card ≤ G.card := by
  classical
  obtain ⟨c,hc⟩ := ex
  let f := fun (S : Finset (Fin n)) (x : Fin n) => c x ^^ decide (g x ∈ S)
  rw [← card_powerset]
  refine card_le_card_of_injOn f ?_ ?_
  · intro S _
    refine (spec _).mpr fun x y hp w hw => ?_
    unfold f
    rw [(stable w x y).mpr (within x y hp)]
    exact (show ∀ a b v : Bool, a ≠ b → (a ^^ v) ≠ (b ^^ v) by decide)
      _ _ _ ((spec _).mp hc x y hp w hw)
  · intro S hS T hT he
    ext i
    by_cases h : i ∈ univ.image g
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      have v : decide (g x ∈ S) = decide (g x ∈ T) :=
        (show ∀ a b v : Bool, (v ^^ a) = (v ^^ b) → a = b by decide)
          _ _ _ (congrFun he x)
      simpa using v
    · exact iff_of_false (fun hs => h (mem_powerset.mp hS hs)) (fun ht => h (mem_powerset.mp hT ht))

/-- Suppose there is a coloring in which any same-colored pair in one
class can be merged in at most h letters. Among a prescribed collection
of disjoint pairs, one per selected class, at least one merges quickly. -/
private lemma fast_pair (δ : Aut n k) (m : List (Fin k))
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (A : Finset (Fin n)) (ne : A.Nonempty) (p q : Fin n → Fin n)
    (pair : ∀ i ∈ A, act δ m (p i) = i ∧ act δ m (q i) = i ∧ p i ≠ q i)
    (h : ℕ) (c : Fin n → Bool)
    (cheap : ∀ x y, act δ m x = act δ m y → c x = c y →
      ∃ v : List (Fin k), v.length ≤ h ∧ act δ v x = act δ v y) :
    ∃ i ∈ A, ∃ w : List (Fin k), act δ w (p i) = act δ w (q i) ∧
      w.length ≤ n - A.card - rank δ m + 1 + h := by
  classical
  let P (x y) := ∃ i ∈ A, x = p i ∧ y = q i
  have within (x y) (e : P x y) : act δ m x = act δ m y := by
    obtain ⟨i,hi,rfl,rfl⟩ := e
    exact (pair i hi).1.trans (pair i hi).2.1.symm
  have ex : ∃ x y, P x y ∧ act δ m x = act δ m y := by
    obtain ⟨i,hi⟩ := ne
    have e : P (p i) (q i) := ⟨i,hi,rfl,rfl⟩
    exact ⟨_,_,e,within _ _ e⟩
  let G (t : ℕ) := univ.filter fun f : Fin n → Bool =>
    ∀ x y, P x y → ∀ w : List (Fin k), w.length ≤ t → f (act δ w x) ≠ f (act δ w y)
  have spec (t f) : f ∈ G t ↔ ∀ x y, P x y → ∀ w : List (Fin k), w.length ≤ t →
      f (act δ w x) ≠ f (act δ w y) := by simp only [G,mem_filter,mem_univ,true_and]
  have upper (t : ℕ) : 2^t * (G t).card ≤ 2^(n - A.card) := by
    induction t with
    | zero =>
      rw [pow_zero,one_mul]
      exact initial_colors (act δ m) A p q pair (G 0) fun f hf i hi =>
        (spec 0 f).mp hf _ _ ⟨i,hi,rfl,rfl⟩ [] le_rfl
    | succ t ih =>
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (halve δ m P ex G spec t)).trans ih
  let t := n - A.card - rank δ m + 1
  by_contra! bad
  have good : c ∈ G t := by
    refine (spec t c).mpr fun x y hp w hw he => ?_
    obtain ⟨v,hv,eq⟩ := cheap _ _ ((stable w x y).mpr (within x y hp)) he
    obtain ⟨i,hi,rfl,rfl⟩ := hp
    have hit : act δ (w ++ v) (p i) = act δ (w ++ v) (q i) := by
      rw [run_append,run_append]
      exact eq
    have fail := bad i hi _ hit
    rw [List.length_append] at fail
    unfold t at hw
    omega
  have bot : 2^(rank δ m) ≤ (G t).card :=
    flip_colors δ _ stable P within t _ (spec t) ⟨c,good⟩
  have high : 2^(n - A.card) < 2^(t + rank δ m) :=
    Nat.pow_lt_pow_right (by decide) (by unfold t; omega)
  rw [pow_add] at high
  exact high.not_ge ((Nat.mul_le_mul_left _ bot).trans (upper t))

/-- If s = n - 2r, at most s classes can contain three or more states.
Route every class to a doubleton in at most s steps. Its two states
give a coloring to which the halving argument applies. -/
private lemma has_doubleton (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (lower : ∀ i ∈ univ.image (act δ m), 2 ≤ (univ.filter fun x => act δ m x = i).card)
    (hr : 2 ≤ rank δ m)
    (double : ∃ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  classical
  let g := act δ m
  let I := univ.image g
  let F (i) := univ.filter fun x => g x = i
  let A := I.filter fun i => (F i).card = 2
  let s := n - 2*rank δ m
  have ne : A.Nonempty := by
    obtain ⟨i,hi,he⟩ := double
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  have size : I.card = rank δ m := rfl
  have count : 3*I.card ≤ n + A.card := by
    have each (i) (hi : i ∈ I) :
        3 ≤ (F i).card + if (F i).card = 2 then 1 else 0 := by
      have h : 2 ≤ (F i).card := lower i hi
      split <;> omega
    have total : ∑ i ∈ I, (F i).card = n :=
      (card_eq_sum_card_image g univ).symm.trans (card_fin n)
    have result := sum_le_sum each
    rw [sum_add_distrib,total,sum_const,Nat.nsmul_eq_mul,sum_boole,mul_comm] at result
    exact result
  have few : (I \ A).card ≤ s := by
    rw [card_sdiff_of_subset (show A ⊆ I from filter_subset _ _)]
    unfold s
    omega
  have le := card_le_card (show A ⊆ I from filter_subset _ _)
  have two (i : Fin n) : ∃ a b, i ∈ A → a ≠ b ∧ F i = {a,b} := by
    by_cases hi : i ∈ A
    · obtain ⟨a,b,hne,h⟩ := card_eq_two.mp (show (F i).card = 2 from (mem_filter.mp hi).2)
      exact ⟨a,b,fun _ => ⟨hne,h⟩⟩
    · exact ⟨i,i,fun h => (hi h).elim⟩
  choose p q pq using two
  have pair (i) (hi : i ∈ A) : g (p i) = i ∧ g (q i) = i ∧ p i ≠ q i := by
    have e := (pq i hi).2
    have left : p i ∈ F i := by rw [e]; simp
    have right : q i ∈ F i := by rw [e]; simp
    exact ⟨(mem_filter.mp left).2,(mem_filter.mp right).2,(pq i hi).1⟩
  have walk (i : Fin n) : ∃ w : List (Fin k), w.length ≤ s ∧
      ∀ x, g x = i → g (act δ w x) ∈ A := by
    by_cases hi : i ∈ I
    · obtain ⟨x,_,hx⟩ := mem_image.mp hi
      obtain ⟨j,hj⟩ := ne
      obtain ⟨y,w,hy,hit,_,short⟩ := route δ g stable hc {i} A
        ⟨x,mem_singleton.mpr hx⟩ ⟨p j,(pair j hj).1.symm ▸ hj⟩
      refine ⟨w,short.trans few,fun z hz => ?_⟩
      have e : g (act δ w z) = g (act δ w y) := (stable w z y).mpr (hz.trans (mem_singleton.mp hy).symm)
      exact e.symm ▸ hit
    · exact ⟨[],Nat.zero_le _,fun x hx => (hi (mem_image.mpr ⟨x,mem_univ _,hx⟩)).elim⟩
  choose v hv hit using walk
  let a (x) := act δ (v (g x)) x
  let c (x) := decide (a x = p (g (a x)))
  have cheap (x y) (e : g x = g y) (h : c x = c y) :
      ∃ w : List (Fin k), w.length ≤ s ∧ act δ w x = act δ w y := by
    refine ⟨v (g x),hv _,?_⟩
    have hvy : a y = act δ (v (g x)) y := by unfold a; rw [e]
    have eq : g (a y) = g (a x) := by rw [hvy]; exact (stable _ _ _).mpr e.symm
    have mem : g (a x) ∈ A := hit (g x) x rfl
    have both := (pq _ mem).2
    have hx : a x ∈ F (g (a x)) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hy : a y ∈ F (g (a x)) := mem_filter.mpr ⟨mem_univ _,eq⟩
    rw [both,mem_insert,mem_singleton] at hx hy
    unfold c at h
    rw [eq] at h
    have iff : a x = p (g (a x)) ↔ a y = p (g (a x)) := by simpa using h
    change a x = _
    rw [← hvy]
    by_cases hp : a x = p (g (a x))
    · exact hp.trans (iff.mp hp).symm
    · exact (hx.resolve_left hp).trans (hy.resolve_left (mt iff.mpr hp)).symm
  obtain ⟨i,hi,w,merge,bound⟩ := fast_pair δ m stable A ne p q pair s c cheap
  refine sweep_all δ m hm stable hc i (mem_filter.mp hi).1 w ?_ ?_
  · intro x y hx hy
    have lx : x ∈ F i := mem_filter.mpr ⟨mem_univ _,hx⟩
    have ly : y ∈ F i := mem_filter.mpr ⟨mem_univ _,hy⟩
    rw [(pq i hi).2,mem_insert,mem_singleton] at lx ly
    rcases lx with rfl|rfl <;> rcases ly with rfl|rfl <;> simp [merge]
  · have cost : w.length ≤ 3*s + 1 := by unfold s at *; omega
    have val : n - rank δ m = rank δ m + s := by unfold s; omega
    rw [val]
    nlinarith [Nat.mul_le_mul_left (rank δ m) cost,
      Nat.mul_le_mul_left (rank δ m) hr, sq_nonneg ((rank δ m : ℤ) - 2*s)]

/-- Deleting one point from each listed t-set leaves at most t-1
points in each class, provided all monochromatic t-sets were listed. -/
private lemma capacity (g : Fin n → Fin n) (X I : Finset (Fin n)) (mapsX : ∀ x ∈ X, g x ∈ I) (t : ℕ) (ht : 1 ≤ t)
    (B : Finset (Finset (Fin n)))
    (cover : ∀ S ⊆ X, S.card = t → (∀ x ∈ S, ∀ y ∈ S, g x = g y) → S ∈ B) :
    X.card ≤ I.card * (t-1) + B.card := by
  classical
  by_cases hx : X.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hx]
  obtain ⟨x,_⟩ := hx
  let pick := fun S : Finset (Fin n) => if h : S.Nonempty then h.choose else x
  let Y := X \ B.image pick
  have bound (i) (_ : i ∈ I) : (Y.filter fun y => g y = i).card ≤ t-1 := by
    by_contra! h
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show t ≤ (Y.filter fun y => g y = i).card by omega)
    have inB : S ∈ B :=
      cover S (fun _ hs => (mem_sdiff.mp (mem_filter.mp (sub hs)).1).1) card
        (fun _ hp _ hq => (mem_filter.mp (sub hp)).2.trans (mem_filter.mp (sub hq)).2.symm)
    have pos : S.Nonempty := card_pos.mp (by omega)
    have mem : pick S ∈ S := by
      unfold pick
      rw [dif_pos pos]
      exact pos.choose_spec
    exact (mem_sdiff.mp (mem_filter.mp (sub mem)).1).2 (mem_image_of_mem pick inB)
  have cnt := sum_le_sum bound
  have maps : Set.MapsTo g (Y : Set (Fin n)) (↑I) :=
    fun _ h => mapsX _ (mem_sdiff.mp h).1
  rw [← card_eq_sum_card_fiberwise maps,sum_const,Nat.nsmul_eq_mul] at cnt
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add cnt card_image_le)

private lemma set_append (δ : Aut n k) (S : Finset (Fin n)) (u v : List (Fin k)) :
    S.image (act δ (u ++ v)) = (S.image (act δ u)).image (act δ v) := by
  rw [image_image,show act δ (u ++ v) = act δ v ∘ act δ u from funext (run_append δ u v)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3363936c5b4334425e7398e2707b856b2cd8e2f5/reductions/sync-rank-conjecture.R2.H2.R1.H1.R1.lean#L188-L298 (via LTS Wiki)
-- Generalize @winsid96's pair count to t-sets in the quotient.
/-- Search for the first collision inside any single-class t-set of X.
The intermediate t-sets before the last l letters are distinct and
cannot lie in X, since we minimized over all possible starting sets. -/
private lemma compress (δ : Aut n k) (m : List (Fin k))
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (t l : ℕ) (ht : 2 ≤ t) (E : Finset (Finset (Fin n)))
    (cover : ∀ S : Finset (Fin n), S.card = t →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t) → S ∈ E)
    (u : List (Fin k)) (large : rank δ m * (t-1) < rank δ u) :
    ∃ v : List (Fin k), rank δ (u ++ v) < rank δ u ∧
      (v.length ≤ l ∨ v.length + rank δ u ≤ l + E.card + 1 + rank δ m * (t-1)) := by
  classical
  let X := univ.image (act δ u)
  let g := act δ m
  let mono := fun S : Finset (Fin n) => ∀ x ∈ S, ∀ y ∈ S, g x = g y
  have witness : ∃ S ⊆ X, S.card = t ∧ mono S := by
    by_contra! h
    have le := capacity g X (univ.image g) (fun _ _ => mem_image_of_mem _ (mem_univ _)) t (by omega) ∅ (fun S hs he a => (h S hs he a).elim)
    rw [card_empty,add_zero] at le
    exact large.not_ge le
  have ex : ∃ d : ℕ, ∃ S ⊆ X, S.card = t ∧ mono S ∧
      ∃ v : List (Fin k), v.length = d ∧ (S.image (act δ v)).card < t := by
    obtain ⟨S,hS,he,one⟩ := witness
    refine ⟨m.length,S,hS,he,one,m,rfl,lt_of_le_of_lt (card_le_one.mpr ?_) ht⟩
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact one p hp q hq
  obtain ⟨S,sub,card,hs,v,hv,drop⟩ := Nat.find_spec ex
  have best (T) (hT : T ⊆ X) (eq : T.card = t) (same : mono T)
      (w) (h : (T.image (act δ w)).card < t) : v.length ≤ w.length :=
    hv.le.trans (Nat.find_min' ex ⟨T,hT,eq,same,w,rfl,h⟩)
  have keep (T) (hT : T ⊆ X) (eq : T.card = t) (same : mono T)
      (w : List (Fin k)) (h : w.length < v.length) : (T.image (act δ w)).card = t :=
    le_antisymm (card_image_le.trans eq.le) (le_of_not_gt fun e => h.not_ge (best T hT eq same w e))
  refine ⟨v,?_,?_⟩
  · unfold rank
    rw [set_append]
    refine lt_of_le_of_ne card_image_le ?_
    intro e
    have inj : Set.InjOn (act δ v) (↑X : Set (Fin n)) := card_image_iff.mp e
    rw [card_image_of_injOn (inj.mono sub),card] at drop
    exact (lt_irrefl t) drop
  by_cases fast : v.length ≤ l
  · exact Or.inl fast
  right
  let B := E.filter (fun T => T ⊆ X)
  have initial : X.card ≤ (univ.image g).card * (t-1) + B.card :=
    capacity g X (univ.image g) (fun _ _ => mem_image_of_mem _ (mem_univ _)) t (by omega) B fun T hT eq same =>
      mem_filter.mpr ⟨cover T eq same (fun w hw => keep T hT eq same w (by omega)),hT⟩
  let Z (i) := S.image (act δ (v.take i))
  have intact (i) (hi : i < v.length) : (Z i).card = t :=
    keep S sub card hs _ (by rw [List.length_take]; omega)
  have sameZ (i) : mono (Z i) := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact (stable _ _ _).mpr (hs p hp q hq)
  have finish (i) : ((Z i).image (act δ (v.drop i))).card < t := by
    unfold Z
    rw [← set_append,List.take_append_drop]
    exact drop
  have strict (i j : ℕ) (h : i < j) (hj : j < v.length) (e : Z i = Z j) : False := by
    have hit : (S.image (act δ (v.take i ++ v.drop j))).card < t := by
      rw [set_append]
      change ((Z i).image (act δ (v.drop j))).card < t
      rw [e]
      exact finish j
    have bd := best S sub card hs _ hit
    rw [List.length_append,List.length_take,List.length_drop] at bd
    omega
  have middle : v.length - l - 1 ≤ (E \ B).card := by
    rw [← card_range (v.length - l - 1)]
    refine card_le_card_of_injOn (fun i => Z (i+1)) ?_ ?_
    · intro i hi
      have bound := mem_range.mp hi
      have short : i+1 < v.length := by omega
      refine mem_sdiff.mpr ⟨cover _ (intact _ short) (sameZ _) ?_,?_⟩
      · intro w hw
        unfold Z
        rw [← set_append]
        exact keep S sub card hs _ (by rw [List.length_append,List.length_take]; omega)
      · intro h
        have bd := best _ (mem_filter.mp h).2 (intact _ short) (sameZ _) _ (finish _)
        rw [List.length_drop] at bd
        omega
    · intro i hi j hj e
      have p := mem_range.mp hi
      have q := mem_range.mp hj
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (strict (i+1) (j+1) (by omega) (by omega) e).elim
      · exact eq
      · exact (strict (j+1) (i+1) (by omega) (by omega) e.symm).elim
  have incl : B ⊆ E := filter_subset _ _
  rw [card_sdiff_of_subset incl] at middle
  have le := card_le_card incl
  change v.length + X.card ≤ l + E.card + 1 + (univ.image g).card * (t-1)
  omega

/-- Pay at most L+1-b for the next drop when b points still have
to be removed. The bound is summed in doubled units. -/
private lemma phase (δ : Aut n k) (m : List (Fin k))
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (t l L : ℕ) (ht : 2 ≤ t) (E : Finset (Finset (Fin n)))
    (cover : ∀ S : Finset (Fin n), S.card = t →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t) → S ∈ E)
    (budget : l + E.card ≤ L)
    (b : ℕ) (fits : b+l ≤ L+1)
    (u : List (Fin k)) (start : rank δ u ≤ rank δ m * (t-1) + b) :
    ∃ w, rank δ w ≤ rank δ m * (t-1) ∧
      2*w.length + b^2 ≤ 2*u.length + b*(2*L+1) := by
  induction b generalizing u with
  | zero => exact ⟨u,by simpa using start,by simp⟩
  | succ b ih =>
    by_cases h : rank δ u ≤ rank δ m * (t-1) + b
    · obtain ⟨w,hw,bd⟩ := ih (by omega) u h
      exact ⟨w,hw,by nlinarith⟩
    obtain ⟨v,hv,cost⟩ := compress δ m stable t l ht E cover u (by omega)
    have price : v.length + b ≤ L := by omega
    obtain ⟨w,hw,bd⟩ := ih (by omega) (u ++ v) (by omega)
    rw [List.length_append] at bd
    exact ⟨w,hw,by nlinarith⟩

/-- First use triples to get down to twice the minimum rank. Then
use pairs to reach the minimum. -/
private lemma two_phases (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (u : List (Fin k)) (b t K p M : ℕ)
    (start : rank δ u ≤ 2*rank δ m + b)
    (fitT : b+t ≤ K+1) (fitP : rank δ m+p ≤ M+1)
    (T P : Finset (Finset (Fin n)))
    (triples : ∀ S : Finset (Fin n), S.card = 3 →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ t → (S.image (act δ w)).card = 3) → S ∈ T)
    (pairs : ∀ S : Finset (Fin n), S.card = 2 →
      (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
      (∀ w : List (Fin k), w.length ≤ p → (S.image (act δ w)).card = 2) → S ∈ P)
    (cardT : t + T.card ≤ K) (cardP : p + P.card ≤ M)
    (bound : 2*u.length + b*(2*K+1) + rank δ m*(2*M+1) ≤
      2*(n-rank δ m)^2 + b^2 + (rank δ m)^2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  obtain ⟨v,hv,cv⟩ := phase δ m stable 3 t K (by decide) T triples cardT b fitT u (by
    simpa [mul_comm] using start)
  obtain ⟨w,hw,cw⟩ := phase δ m stable 2 p M (by decide) P pairs cardP
    (rank δ m) fitP v (by simp at hv ⊢; omega)
  simp at hw
  exact ⟨w,le_antisymm hw (hm w),by omega⟩

/-- A t-subset on which f is injective, when f takes at most t
values, is a transversal. Its intersection with the complement of
one fixed transversal determines it. -/
private lemma transversal_count (C : Finset (Fin n)) (t : ℕ)
    (f : Fin n → Fin n) (size : (C.image f).card ≤ t)
    (T : Finset (Finset (Fin n)))
    (good : ∀ S ∈ T, S ⊆ C ∧ S.card = t ∧ (S.image f).card = t) :
    T.card ≤ 2^(C.card - t) := by
  classical
  by_cases ne : T.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨R,hR⟩ := ne
  have full (S) (hS : S ∈ T) : S.image f = C.image f :=
    eq_of_subset_of_card_le (image_mono f (good S hS).1) (size.trans (good S hS).2.2.ge)
  have inj (S) (hS : S ∈ T) : Set.InjOn f (↑S : Set (Fin n)) :=
    card_image_iff.mp ((good S hS).2.2.trans (good S hS).2.1.symm)
  have mono (S) (hS : S ∈ T) (U) (hU : U ∈ T) (e : S \ R = U \ R) : S ⊆ U := by
    intro x hx
    by_cases hr : x ∈ R
    · have mem : f x ∈ U.image f := by
        rw [full U hU]
        exact mem_image_of_mem _ ((good S hS).1 hx)
      obtain ⟨y,hy,he⟩ := mem_image.mp mem
      by_cases hyr : y ∈ R
      · rwa [← inj R hR hyr hr he]
      · have hyS : y ∈ S := (mem_sdiff.mp (show y ∈ S \ R by rw [e]; exact mem_sdiff.mpr ⟨hy,hyr⟩)).1
        rwa [← inj S hS hyS hx he]
    · exact (mem_sdiff.mp (show x ∈ U \ R by rw [← e]; exact mem_sdiff.mpr ⟨hx,hr⟩)).1
  have bound : T.card ≤ (C \ R).powerset.card := by
    refine card_le_card_of_injOn (fun S => S \ R) ?_ ?_
    · intro S hS
      exact mem_powerset.mpr fun x hx =>
        mem_sdiff.mpr ⟨(good _ hS).1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · intro S hS U hU e
      exact Subset.antisymm (mono S hS U hU e) (mono U hU S hS e.symm)
  rwa [card_powerset,card_sdiff_of_subset (good R hR).1,(good R hR).2.1] at bound

/-- Every excess point beyond the image size forces at least one
distinct pair that can be removed from the count. -/
private lemma cheap_count (C : Finset (Fin n)) (f : Fin n → Fin n)
    (size : (C.image f).card ≤ 3) (P : Finset (Finset (Fin n)))
    (good : ∀ S ∈ P, S ⊆ C ∧ S.card = 2 ∧ (S.image f).card = 2) :
    P.card + C.card ≤ C.card.choose 2 + 3 := by
  classical
  have sub : P ⊆ C.powersetCard 2 := fun S hS =>
    mem_powersetCard.mpr ⟨(good S hS).1,(good S hS).2.1⟩
  have bound : C.card ≤ (C.image f).card * (2-1) + ((C.powersetCard 2) \ P).card := by
    refine capacity f C (C.image f) (fun _ h => mem_image_of_mem _ h) 2 (by decide) _ ?_
    intro S hS card mono
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hS,card⟩,fun h => ?_⟩
    have le : (S.image f).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mono a ha b hb
    rw [(good _ h).2.2] at le
    omega
  have up := card_le_card sub
  rw [card_sdiff_of_subset sub,card_powersetCard] at bound
  rw [card_powersetCard] at up
  omega

/-- Count pairs and triples surviving every word of length at most l
by comparing with just one well-chosen word for each class. -/
private lemma local_counts (δ : Aut n k) (m : List (Fin k))
    (l K M : ℕ) (limit : l = 1 ∨ l = 2)
    (lower : ∀ i ∈ univ.image (act δ m),
      3 ≤ (univ.filter fun x => act δ m x = i).card)
    (upper : ∀ i ∈ univ.image (act δ m),
      (univ.filter fun x => act δ m x = i).card + l ≤ 6)
    (small : ∀ i ∈ univ.image (act δ m), ∃ w : List (Fin k), w.length ≤ l ∧
      ((univ.filter fun x => act δ m x = i).image (act δ w)).card ≤ 3)
    (kcap : (l = 1 → 3*n + 1 ≤ 7*rank δ m + 2*K) ∧
      (l = 2 → n + 2 ≤ 2*rank δ m + K))
    (mcap : (l = 1 → 5*n + 1 ≤ 9*rank δ m + 2*M) ∧
      (l = 2 → 2*n + 2 ≤ 3*rank δ m + M)) :
    ∃ T P : Finset (Finset (Fin n)),
      (∀ S : Finset (Fin n), S.card = 3 →
        (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
        (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = 3) → S ∈ T) ∧
      (∀ S : Finset (Fin n), S.card = 2 →
        (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) →
        (∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = 2) → S ∈ P) ∧
      l + T.card ≤ K ∧ l + P.card ≤ M := by
  classical
  let g := act δ m
  let I := univ.image g
  let F (i) := univ.filter fun x => g x = i
  let R (t : ℕ) (i) := ((F i).powersetCard t).filter fun S =>
    ∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t
  have cover (t) (ht : 0 < t) (S : Finset (Fin n)) (eq : S.card = t)
      (mono : ∀ x ∈ S, ∀ y ∈ S, g x = g y)
      (exp : ∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t) :
      S ∈ I.biUnion (R t) := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact mem_biUnion.mpr ⟨g x,mem_image_of_mem _ (mem_univ _),
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun y hy =>
        mem_filter.mpr ⟨mem_univ _,mono y hy x hx⟩,eq⟩,exp⟩⟩
  have bounds (i) (hi : i ∈ I) :
      (R 3 i).card ≤ 2^((F i).card-3) ∧
      (R 2 i).card + (F i).card ≤ (F i).card.choose 2 + 3 := by
    obtain ⟨w,hw,hle⟩ := small i hi
    have good (t S) (h : S ∈ R t i) :
        S ⊆ F i ∧ S.card = t ∧ (S.image (act δ w)).card = t := by
      obtain ⟨s,p⟩ := mem_filter.mp h
      exact ⟨(mem_powersetCard.mp s).1,(mem_powersetCard.mp s).2,p w hw⟩
    exact ⟨transversal_count _ _ _ hle _ (good 3),cheap_count _ _ hle _ (good 2)⟩
  have total : ∑ i ∈ I, (F i).card = n :=
    (card_eq_sum_card_image g univ).symm.trans (card_fin n)
  have size : I.card = rank δ m := rfl
  have bt : (I.biUnion (R 3)).card ≤ ∑ i ∈ I, (R 3 i).card := card_biUnion_le
  have bp : (I.biUnion (R 2)).card ≤ ∑ i ∈ I, (R 2 i).card := card_biUnion_le
  refine ⟨_,_,cover 3 (by decide),cover 2 (by decide),?_⟩
  rcases limit with h|h
  · have point (i) (hi : i ∈ I) :
        2*(R 3 i).card + 7 ≤ 3*(F i).card ∧ 2*(R 2 i).card + 9 ≤ 5*(F i).card := by
      obtain ⟨a,b⟩ := bounds i hi
      have lo : 3 ≤ (F i).card := lower i hi
      have up : (F i).card + l ≤ 6 := upper i hi
      have cases : (F i).card = 3 ∨ (F i).card = 4 ∨ (F i).card = 5 := by omega
      rcases cases with e|e|e <;> rw [e] at a b ⊢ <;> norm_num [Nat.choose] at a b <;> omega
    have q := sum_le_sum fun i hi => (point i hi).1
    have p := sum_le_sum fun i hi => (point i hi).2
    rw [sum_add_distrib,← mul_sum,← mul_sum,total,sum_const,Nat.nsmul_eq_mul] at q p
    have := kcap.1 h
    have := mcap.1 h
    omega
  · have point (i) (hi : i ∈ I) :
        (R 3 i).card + 2 ≤ (F i).card ∧ (R 2 i).card + 3 ≤ 2*(F i).card := by
      obtain ⟨a,b⟩ := bounds i hi
      have lo : 3 ≤ (F i).card := lower i hi
      have up : (F i).card + l ≤ 6 := upper i hi
      have cases : (F i).card = 3 ∨ (F i).card = 4 := by omega
      rcases cases with e|e <;> rw [e] at a b ⊢ <;> norm_num [Nat.choose] at a b <;> omega
    have q := sum_le_sum fun i hi => (point i hi).1
    have p := sum_le_sum fun i hi => (point i hi).2
    rw [sum_add_distrib,total,sum_const,Nat.nsmul_eq_mul] at q
    rw [sum_add_distrib,← mul_sum,total,sum_const,Nat.nsmul_eq_mul] at p
    have := kcap.2 h
    have := mcap.2 h
    omega

/-- For n = 3r+e with e in {1,2}, a short prefix reaching rank 3r
leaves r triple drops and r pair drops to budget. -/
private lemma profile_bound (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (e l : ℕ) (he : e = 1 ∨ e = 2) (hn : n = 3*rank δ m+e)
    (hl : l = 1 ∨ l = 2 ∧ e = 2)
    (lower : ∀ i ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = i).card)
    (upper : ∀ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card + l ≤ 6)
    (small : ∀ i ∈ univ.image (act δ m), ∃ w : List (Fin k), w.length ≤ l ∧
      ((univ.filter fun x => act δ m x = i).image (act δ w)).card ≤ 3)
    (u : List (Fin k)) (start : rank δ u ≤ 3*rank δ m)
    (cost : u.length + rank δ m*(e+1) ≤ (rank δ m)^2 + e^2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  obtain ⟨T,P,ct,cp,bt,bp⟩ := local_counts δ m l (rank δ m + 2*e) (3*rank δ m + 3*e)
    (by omega) lower upper small (by constructor <;> intro <;> omega)
    (by constructor <;> intro <;> omega)
  refine two_phases δ m hm stable u (rank δ m) l (rank δ m+2*e) l (3*rank δ m+3*e)
    (by omega) (by omega) (by omega) T P ct cp bt bp ?_
  rw [show n-rank δ m = 2*rank δ m+e by omega]
  nlinarith

/-- If more than 3r states remain, some class has four or more
of them and can be shrunk by its chosen word. -/
private lemma start_three (δ : Aut n k) (m : List (Fin k)) (l : ℕ)
    (small : ∀ i ∈ univ.image (act δ m), ∃ w : List (Fin k), w.length ≤ l ∧
      ((univ.filter fun x => act δ m x = i).image (act δ w)).card ≤ 3)
    (lt : rank δ m < n) (hn : n ≤ 3*rank δ m+2) :
    ∃ u : List (Fin k), rank δ u ≤ 3*rank δ m ∧ u.length ≤ l+1 := by
  classical
  obtain ⟨a,ha⟩ := has_drop δ m lt
  by_cases h : rank δ [a] ≤ 3*rank δ m
  · exact ⟨[a],h,by simp⟩
  let g := act δ m
  let X := univ.image (act δ [a])
  have ex : ∃ i ∈ univ.image g, 3 < (X.filter fun x => g x = i).card := by
    by_contra! top
    have maps : Set.MapsTo g (↑X) (↑(univ.image g)) := fun _ _ => mem_image_of_mem _ (mem_univ _)
    apply h
    change X.card ≤ 3 * (univ.image g).card
    rw [card_eq_sum_card_fiberwise maps,mul_comm]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum top
  obtain ⟨i,hi,count⟩ := ex
  obtain ⟨w,hw,good⟩ := small i hi
  refine ⟨[a] ++ w,?_,by rw [List.length_append,List.length_singleton]; omega⟩
  have drop : rank δ ([a] ++ w) < rank δ [a] := by
    unfold rank
    rw [set_append]
    refine lt_of_le_of_ne card_image_le fun h => ?_
    have inj : Set.InjOn (act δ w) (↑X) := card_image_iff.mp h
    have b := (card_le_card (image_mono (act δ w)
      (filter_subset_filter (fun x => g x = i) (subset_univ X)))).trans good
    rw [card_image_of_injOn (inj.mono (filter_subset _ _))] at b
    exact count.not_ge b
  omega

/-- Outside the two classes of size four, there is a triple.
Move every larger class to some triple without visiting any class
twice. -/
private lemma near_triples (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (hr : 2 ≤ rank δ m)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (hn : n < 3*(rank δ m+1))
    (lower : ∀ i ∈ univ.image (act δ m), 3 ≤ (univ.filter fun x => act δ m x = i).card)
    (big : ∃ i, 4 ≤ (univ.filter fun x => act δ m x = i).card)
    (exception : rank δ m = 2 → n = 8 →
      (∀ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 4) →
      ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  classical
  let g := act δ m
  let I := univ.image g
  let F (i) := univ.filter fun x => g x = i
  let A := I.filter fun i => (F i).card ≤ 3
  let l := (I \ A).card
  have size : I.card = rank δ m := rfl
  have formula : l = I.card - A.card := card_sdiff_of_subset (filter_subset _ _)
  have le : A.card ≤ I.card := card_le_card (filter_subset _ _)
  have total : ∑ i ∈ I, (F i).card = n :=
    (card_eq_sum_card_image g univ).symm.trans (card_fin n)
  have base (i) (_ : i ∈ I) : 4 ≤ (F i).card + if (F i).card ≤ 3 then 1 else 0 := by
    have h : 3 ≤ (F i).card := lower i (by assumption)
    split <;> omega
  have all := sum_le_sum base
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,total,sum_boole] at all
  change I.card * 4 ≤ n + A.card at all
  have pos : 1 ≤ l := by
    obtain ⟨i,large⟩ := big
    have bound : 4 ≤ (F i).card := large
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F i).card by omega)
    have hi : i ∈ I := mem_image.mpr ⟨x,mem_univ _,(mem_filter.mp hx).2⟩
    exact card_pos.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun h =>
      (show ¬ (F i).card ≤ 3 by omega) (mem_filter.mp h).2⟩⟩
  have upper (i) (hi : i ∈ I) : (F i).card + l ≤ 6 := by
    let d := fun j => (F j).card + if (F j).card ≤ 3 then 1 else 0
    have rest : (I.card-1)*4 ≤ ∑ j ∈ I.erase i, d j := by
      have b := card_nsmul_le_sum (I.erase i) d 4 (fun j hj => base j (mem_erase.mp hj).2)
      rwa [card_erase_of_mem hi,Nat.nsmul_eq_mul] at b
    have bd := (Nat.add_le_add_right rest (d i)).trans_eq (sum_erase_add I d hi)
    unfold d at bd
    rw [sum_add_distrib,total,sum_boole] at bd
    change (I.card-1)*4 + ((F i).card + if (F i).card ≤ 3 then 1 else 0) ≤ n + A.card at bd
    omega
  by_cases ne : A.Nonempty
  case neg =>
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
    refine exception (by omega) (by omega) ?_
    intro i hi
    have gt : ¬ (F i).card ≤ 3 := fun h => ne ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    have := upper _ hi
    change (F i).card = 4
    omega
  obtain ⟨j,hj⟩ := ne
  obtain ⟨y,_,hy⟩ := mem_image.mp (show j ∈ I from (mem_filter.mp hj).1)
  have small (i) (hi : i ∈ I) : ∃ w : List (Fin k), w.length ≤ l ∧
      ((F i).image (act δ w)).card ≤ 3 := by
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    obtain ⟨z,w,hz,hit,_,short⟩ := route δ g stable hc {i} A
      ⟨x,mem_singleton.mpr hx⟩ ⟨y,hy.symm ▸ hj⟩
    refine ⟨w,short,(card_le_card ?_).trans (show (F (g (act δ w z))).card ≤ 3 from
      (mem_filter.mp hit).2)⟩
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,
      (stable _ _ _).mpr ((mem_filter.mp ha).2.trans (mem_singleton.mp hz).symm)⟩
  have pa := card_pos.mpr (show A.Nonempty from ⟨j,hj⟩)
  by_cases e : n = 3*rank δ m+1
  · obtain ⟨a,ha⟩ := has_drop δ m (by omega)
    refine profile_bound δ m hm stable 1 l (.inl rfl) e (by omega)
      lower upper small [a] (by omega) ?_
    rw [List.length_singleton]
    nlinarith
  · obtain ⟨u,hu,bu⟩ := start_three δ m l small (by omega) (by omega)
    refine profile_bound δ m hm stable 2 l (.inr rfl) (by omega) (by omega)
      lower upper small u hu ?_
    rcases show rank δ m = 2 ∨ 3 ≤ rank δ m by omega with r|r
    · have : l ≤ 1 := by omega
      rw [r]
      omega
    · have : l ≤ 2 := by omega
      nlinarith
namespace LastEight

private def safe (δ : Aut n k) (l : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ w : List (Fin k), w.length ≤ l → Set.InjOn (act δ w) (S : Set (Fin n))

private noncomputable def pool (δ : Aut n k) (A B : Finset (Fin n)) (t l : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact (A.powersetCard t ∪ B.powersetCard t).filter (safe δ l)

private lemma entry {δ : Aut n k} {A B S : Finset (Fin n)} {t l : ℕ} :
    S ∈ pool δ A B t l ↔ (S ⊆ A ∨ S ⊆ B) ∧ S.card = t ∧ safe δ l S := by
  classical
  simp only [pool,mem_filter,mem_union,mem_powersetCard]
  tauto

private lemma safe.mono {δ : Aut n k} {S T : Finset (Fin n)} {l j : ℕ}
    (h : safe δ l S) (le : j ≤ l) (sub : T ⊆ S) : safe δ j T :=
  fun v hv => (h v (hv.trans le)).mono sub

private lemma safe.push {δ : Aut n k} {S : Finset (Fin n)} {l j : ℕ}
    (h : safe δ l S) {w : List (Fin k)} (le : w.length + j ≤ l) :
    safe δ j (S.image (act δ w)) := by
  intro v hv x hx y hy e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have eq : act δ (w ++ v) a = act δ (w ++ v) b := by rw [run_append,run_append]; exact e
  exact congrArg _ (h _ (by rw [List.length_append]; omega) ha hb eq)

private lemma safe.card {δ : Aut n k} {S : Finset (Fin n)} {l : ℕ}
    (h : safe δ l S) (w : List (Fin k)) (hw : w.length ≤ l) :
    (S.image (act δ w)).card = S.card :=
  card_image_of_injOn (h w hw)

private lemma safe_zero (δ : Aut n k) (S : Finset (Fin n)) : safe δ 0 S := by
  intro w hw
  have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  subst w
  exact fun _ _ _ _ eq => eq

private lemma not_safe_iff {δ : Aut n k} {S : Finset (Fin n)} {l : ℕ} :
    ¬ safe δ l S ↔ ∃ w : List (Fin k), w.length ≤ l ∧ (S.image (act δ w)).card < S.card := by
  constructor
  · intro h
    by_contra! hu
    exact h fun w hw => card_image_iff.mp (le_antisymm card_image_le (hu w hw))
  · rintro ⟨w,hw,lt⟩ hs
    exact lt.ne (hs.card w hw)

private lemma safe.extend {δ : Aut n k} {S : Finset (Fin n)} {l : ℕ}
    (h : safe δ 1 S)
    (f : ∀ a : Fin k, safe δ l (S.image (act δ [a]))) : safe δ (l+1) S := by
  intro w hw x hx y hy e
  cases w with
  | nil => exact e
  | cons a w =>
    apply h [a] le_rfl hx hy
    exact f a w (by simp at hw; omega) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) e

private lemma lift_bad {δ : Aut n k} {S T : Finset (Fin n)} {l : ℕ}
    {a : Fin k} (image : T ⊆ S.image (act δ [a])) (h : ¬ safe δ l T) :
    ¬ safe δ (l+1) S :=
  fun hs => h ((hs.push (w := [a]) (by simp; omega)).mono le_rfl image)

private lemma pair_bad {δ : Aut n k} {S : Finset (Fin n)} {l : ℕ}
    (h : ¬ safe δ l S) :
    ∃ P ⊆ S, P.card = 2 ∧ ¬ safe δ l P := by
  obtain ⟨w,hw,drop⟩ := not_safe_iff.mp h
  obtain ⟨x,hx,y,hy,diff,e⟩ := exists_ne_map_eq_of_card_image_lt drop
  exact ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),card_pair diff,
    fun hp => diff (hp w hw (by simp) (by simp) e)⟩

private lemma bad_pair_iff {δ : Aut n k} {x y : Fin n} (ne : x ≠ y) {l : ℕ} :
    ¬ safe δ l {x,y} ↔ ∃ w : List (Fin k), w.length ≤ l ∧ act δ w x = act δ w y := by
  constructor
  · intro h
    obtain ⟨w,hw,drop⟩ := not_safe_iff.mp h
    refine ⟨w,hw,?_⟩
    rw [card_pair ne,image_insert,image_singleton] at drop
    by_contra neq
    rw [card_pair neq] at drop
    omega
  · rintro ⟨w,hw,he⟩ hs
    exact ne (hs w hw (by simp) (by simp) he)

/-- The last possible obstruction, with A oriented so one letter
already acts noninjectively on A. -/
private structure Frame (δ : Aut n k) (m : List (Fin k)) (A B : Finset (Fin n)) : Prop where
  n8 : n = 8
  hm : ∀ w, rank δ m ≤ rank δ w
  r2 : rank δ m = 2
  split : ∀ S : Finset (Fin n),
    (∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y) ↔ S ⊆ A ∨ S ⊆ B
  stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y
  hc : ∀ p q, ∃ w, act δ w p = q
  sizeA : A.card = 4
  sizeB : B.card = 4
  separate : Disjoint A B
  all : A ∪ B = univ
  singular : ∃ a : Fin k, (A.image (act δ [a])).card < A.card
  bad : ∀ w : List (Fin k), rank δ w = 2 → 36 < w.length

variable {δ : Aut n k} {m : List (Fin k)} {A B : Finset (Fin n)}

private lemma Frame.within (d : Frame δ m A B) (S : Finset (Fin n))
    (h : S ⊆ A ∨ S ⊆ B) (w : List (Fin k)) :
    S.image (act δ w) ⊆ A ∨ S.image (act δ w) ⊆ B := by
  refine (d.split _).mp ?_
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact (d.stable _ _ _).mpr ((d.split _).mpr h _ ha _ hb)

private lemma Frame.action (d : Frame δ m A B) (w : List (Fin k)) :
    (A.image (act δ w) ⊆ A ∧ B.image (act δ w) ⊆ B) ∨
    (A.image (act δ w) ⊆ B ∧ B.image (act δ w) ⊆ A) := by
  have diff (C) (h : C ⊆ A ∨ C ⊆ B) (x : A.image (act δ w) ⊆ C)
      (y : B.image (act δ w) ⊆ C) : False := by
    have inf : univ.image (act δ w) ⊆ C := by rw [← d.all,image_union]; exact union_subset x y
    have e : rank δ (w ++ m) ≤ 1 := by
      unfold rank
      rw [set_append]
      refine card_le_one.mpr ?_
      intro p hp q hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
      exact (d.split _).mpr h a (inf ha) b (inf hb)
    have := d.hm (w ++ m)
    rw [d.r2] at this
    omega
  rcases d.within A (.inl Subset.rfl) w with a|a <;>
    rcases d.within B (.inr Subset.rfl) w with b|b
  · exact (diff A (.inl Subset.rfl) a b).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (diff B (.inr Subset.rfl) a b).elim

private lemma Frame.cross (d : Frame δ m A B) (w : List (Fin k)) :
    Disjoint (A.image (act δ w)) (B.image (act δ w)) := by
  rcases d.action w with h|h
  · exact d.separate.mono h.1 h.2
  · exact d.separate.symm.mono h.1 h.2

private lemma Frame.rank_add (d : Frame δ m A B) (w : List (Fin k)) :
    rank δ w = (A.image (act δ w)).card + (B.image (act δ w)).card := by
  unfold rank
  rw [← d.all,image_union,card_union_of_disjoint (d.cross w)]

private lemma Frame.cover (d : Frame δ m A B) (t l) (S : Finset (Fin n)) (hs : S.card = t)
    (h : ∀ x ∈ S, ∀ y ∈ S, act δ m x = act δ m y)
    (keep : ∀ w : List (Fin k), w.length ≤ l → (S.image (act δ w)).card = t) :
    S ∈ pool δ A B t l :=
  entry.mpr ⟨(d.split _).mp h,hs,fun w hw => card_image_iff.mp ((keep w hw).trans hs.symm)⟩

private lemma pool_mono {t l j : ℕ} (le : j ≤ l) :
    pool δ A B t l ⊆ pool δ A B t j := by
  intro S h
  obtain ⟨hS,e,s⟩ := entry.mp h
  exact entry.mpr ⟨hS,e,s.mono le Subset.rfl⟩

/-- A nonempty collection of surviving subsets loses at least one
member per step. Otherwise it would be invariant under every letter. -/
private lemma Frame.shrink (d : Frame δ m A B) (t : ℕ) (ht : 2 ≤ t) (l : ℕ)
    (ne : (pool δ A B t (l+1)).Nonempty) :
    (pool δ A B t (l+1)).card < (pool δ A B t l).card := by
  by_contra! le
  have eq := eq_of_subset_of_card_le (pool_mono (δ := δ) (A := A) (B := B)
    (t := t) (Nat.le_succ l)) le
  obtain ⟨S,hS⟩ := ne
  have inv (w : List (Fin k)) : S.image (act δ w) ∈ pool δ A B t (l+1) := by
    induction w using List.reverseRecOn with
    | nil => exact (show S.image (act δ []) = S from image_id).symm ▸ hS
    | append_singleton w a ih =>
      rw [set_append,eq]
      obtain ⟨h,e,s⟩ := entry.mp ih
      exact entry.mpr ⟨d.within _ h _,(s.card [a] (by simp)).trans e,
        s.push (by simp; omega)⟩
  have tiny : (S.image (act δ m)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (d.split _).mpr (entry.mp hS).1 _ ha _ hb
  rw [(entry.mp (inv m)).2.1] at tiny
  omega

private lemma Frame.later (d : Frame δ m A B) (t : ℕ) (ht : 2 ≤ t)
    (l j cap : ℕ) (bd : (pool δ A B t l).card ≤ cap) :
    (pool δ A B t (l+j)).card ≤ cap-j := by
  induction j with
  | zero => simpa using bd
  | succ j ih =>
    rw [← Nat.add_assoc]
    by_cases ne : (pool δ A B t (l+j+1)).Nonempty
    · have := d.shrink t ht (l+j) ne
      omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

private lemma Frame.swap_letter (d : Frame δ m A B) :
    ∃ b : Fin k, A.image (act δ [b]) ⊆ B ∧ B.image (act δ [b]) ⊆ A := by
  by_contra! h
  have inv (w : List (Fin k)) : A.image (act δ w) ⊆ A := by
    induction w using List.reverseRecOn with
    | nil => exact (show A.image (act δ []) = A from image_id).le
    | append_singleton w b ih =>
      rw [set_append]
      rcases d.action [b] with r|r
      · exact (image_mono _ ih).trans r.1
      · exact (h b r.1 r.2).elim
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [d.sizeA]; decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by rw [d.sizeB]; decide)
  obtain ⟨w,hw⟩ := d.hc x y
  exact disjoint_left.mp d.separate (inv w (mem_image.mpr ⟨x,hx,hw⟩)) hy

private lemma Frame.pair_limit (d : Frame δ m A B) :
    (pool δ A B 2 0).card ≤ 12 := by
  classical
  have h : pool δ A B 2 0 ⊆ A.powersetCard 2 ∪ B.powersetCard 2 := by
    unfold pool
    exact filter_subset _ _
  have b := (card_le_card h).trans (card_union_le _ _)
  rw [card_powersetCard,card_powersetCard,d.sizeA,d.sizeB] at b
  exact b

private lemma Frame.triple_limit (d : Frame δ m A B) :
    (pool δ A B 3 2).card ≤ 4 := by
  classical
  obtain ⟨a,ha⟩ := d.singular
  rw [d.sizeA] at ha
  have three : (A.image (act δ [a])).card ≤ 3 := by omega
  obtain ⟨b,_,hb⟩ := d.swap_letter
  have bound (C : Finset (Fin n)) (e : C.card = 4)
      (w : List (Fin k)) (hw : w.length ≤ 2) (hc : (C.image (act δ w)).card ≤ 3) :
      ((C.powersetCard 3).filter (safe δ 2)).card ≤ 2 := by
    have lim := transversal_count C 3 (act δ w) hc ((C.powersetCard 3).filter (safe δ 2))
      (fun S hs => by
        obtain ⟨p,q⟩ := mem_filter.mp hs
        obtain ⟨s,eq⟩ := mem_powersetCard.mp p
        exact ⟨s,eq,(q.card w hw).trans eq⟩)
    rw [e] at lim
    exact lim
  have aa := bound A d.sizeA [a] (by simp) three
  have bb := bound B d.sizeB ([b] ++ [a]) (by simp) (by
    rw [set_append]
    exact (card_le_card (image_mono _ hb)).trans three)
  unfold pool
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add aa bb)

private lemma Frame.pay (d : Frame δ m A B) (u : List (Fin k)) (b p M : ℕ)
    (start : rank δ u ≤ 4+b) (b2 : b ≤ 2)
    (pairCap : p + (pool δ A B 2 p).card ≤ M) (pFit : 2+p ≤ M+1) :
    72 + b^2 + 4 < 2*u.length + b*13 + 2*(2*M+1) := by
  by_contra! h
  obtain ⟨w,hw,bd⟩ := two_phases δ m d.hm d.stable u b 2 6 p M
    (by rw [d.r2]; omega) (by omega) (by rw [d.r2]; omega) _ _
    (d.cover 3 2) (d.cover 2 p) (by have := d.triple_limit; omega) pairCap
    (by rw [d.r2,d.n8]; norm_num; omega)
  rw [d.r2] at hw
  have := d.bad w hw
  rw [d.r2,d.n8] at bd
  omega

private lemma Frame.six (d : Frame δ m A B) (u : List (Fin k)) (h : rank δ u ≤ 6) :
    3 ≤ u.length := by
  have := d.pay u 2 0 12 h (by decide) (by simpa using d.pair_limit) (by decide)
  omega

private lemma Frame.five (d : Frame δ m A B) (u : List (Fin k)) (h : rank δ u ≤ 5) :
    8 ≤ u.length := by
  have := d.pay u 1 0 12 h (by decide) (by simpa using d.pair_limit) (by decide)
  omega

private lemma Frame.four (d : Frame δ m A B) (u : List (Fin k)) (h : rank δ u ≤ 4) :
    14 ≤ u.length := by
  have := d.pay u 0 0 12 h (by decide) (by simpa using d.pair_limit) (by decide)
  omega

/-- A letter which exchanges the classes must be a bijection on
each. Otherwise its square already gets down to rank six. -/
private lemma Frame.swap (d : Frame δ m A B) (a : Fin k)
    (ha : A.image (act δ [a]) ⊆ B) (hb : B.image (act δ [a]) ⊆ A) :
    A.image (act δ [a]) = B ∧ B.image (act δ [a]) = A := by
  let v := [a] ++ [a]
  have low : 6 < rank δ v := by
    by_contra! h
    have := d.six v h
    simp [v] at this
  unfold v at low
  rw [d.rank_add,set_append,set_append] at low
  have a1 := card_le_card (image_mono (act δ [a]) ha)
  have b1 := card_le_card (image_mono (act δ [a]) hb)
  have a2 : ((A.image (act δ [a])).image (act δ [a])).card ≤ (A.image (act δ [a])).card :=
    card_image_le
  have b2 : ((B.image (act δ [a])).image (act δ [a])).card ≤ (B.image (act δ [a])).card :=
    card_image_le
  have := d.sizeA
  have := d.sizeB
  exact ⟨eq_of_subset_of_card_le ha (by omega),eq_of_subset_of_card_le hb (by omega)⟩

private lemma Frame.singular_form (d : Frame δ m A B) (a : Fin k)
    (h : (A.image (act δ [a])).card < A.card) :
    A.image (act δ [a]) ⊆ A ∧ (A.image (act δ [a])).card = 3 ∧ B.image (act δ [a]) = B := by
  have low : 6 < rank δ [a] := by
    by_contra! e
    have := d.six _ e
    simp at this
  have := d.sizeA
  have := d.sizeB
  rw [d.rank_add] at low
  rcases d.action [a] with r|r
  · have le := card_le_card r.2
    exact ⟨r.1,by omega,eq_of_subset_of_card_le r.2 (by omega)⟩
  · rw [(d.swap a r.1 r.2).1] at h
    omega

private lemma Frame.B_inj (d : Frame δ m A B) (b : Fin k) :
    Set.InjOn (act δ [b]) (B : Set (Fin n)) := by
  obtain ⟨a,ha⟩ := d.singular
  obtain ⟨_,e,eq⟩ := d.singular_form a ha
  refine card_image_iff.mp (le_antisymm card_image_le (le_of_not_gt fun h => ?_))
  rw [d.sizeB] at h
  have bound : rank δ ([a] ++ [b]) ≤ 6 := by
    rw [d.rank_add,set_append,set_append,eq]
    have le := (card_image_le (f := act δ [b]) (s := A.image (act δ [a]))).trans e.le
    omega
  have := d.six _ bound
  simp at this

private lemma Frame.seed (d : Frame δ m A B) (a b : Fin k)
    (h : (A.image (act δ [a])).card < A.card)
    (ha : A.image (act δ [b]) ⊆ B) (hb : B.image (act δ [b]) ⊆ A) :
    let F := A.image (act δ [a])
    let H := (F.image (act δ [b])).image (act δ [a])
    let u := [a] ++ [b] ++ [a]
    univ.image (act δ u) = F ∪ H ∧ F ⊆ A ∧ H ⊆ B ∧ F.card = 3 ∧ H.card = 3 ∧
      safe δ 4 F ∧ safe δ 4 H := by
  intro F H u
  obtain ⟨sub,three,e⟩ := d.singular_form a h
  obtain ⟨_,bb⟩ := d.swap b ha hb
  have hB : H ⊆ B := (image_mono _ ((image_mono _ sub).trans ha)).trans e.le
  have eq : univ.image (act δ u) = F ∪ H := by
    unfold u H F
    rw [← d.all,image_union,set_append,set_append,set_append,set_append,e,bb,union_comm]
  have threeH : H.card = 3 := by
    unfold H
    rw [card_image_of_injOn ((d.B_inj a).mono ((image_mono _ sub).trans ha))]
    have inj : Set.InjOn (act δ [b]) (A : Set (Fin n)) :=
      card_image_iff.mp (by rw [(d.swap b ha hb).1,d.sizeA,d.sizeB])
    rw [card_image_of_injOn (inj.mono sub)]
    exact three
  refine ⟨eq,sub,hB,three,threeH,?_⟩
  have six : rank δ u = 6 := by
    unfold rank
    rw [eq,card_union_of_disjoint (d.separate.mono sub hB),threeH]
    change F.card + 3 = 6
    exact congrArg (· + 3) three
  have allSafe : safe δ 4 (univ.image (act δ u)) := by
    intro v hv
    refine card_image_iff.mp (le_antisymm card_image_le (le_of_not_gt fun hlt => ?_))
    rw [← set_append] at hlt
    change rank δ (u ++ v) < rank δ u at hlt
    have bound := d.five (u ++ v) (by omega)
    have len : u.length = 3 := rfl
    rw [List.length_append] at bound
    omega
  rw [eq] at allSafe
  exact ⟨allSafe.mono le_rfl subset_union_left,allSafe.mono le_rfl subset_union_right⟩

private lemma Frame.six_word (d : Frame δ m A B) :
    ∃ (u : List (Fin k)) (F H : Finset (Fin n)), u.length = 3 ∧
      univ.image (act δ u) = F ∪ H ∧ F ⊆ A ∧ H ⊆ B ∧ F.card = 3 ∧ H.card = 3 := by
  obtain ⟨a,ha⟩ := d.singular
  obtain ⟨b,x,y⟩ := d.swap_letter
  obtain ⟨eq,p,q,r,s,_,_⟩ := d.seed a b ha x y
  exact ⟨_,_,_,rfl,eq,p,q,r,s⟩

/-- In a putative counterexample every pair time must be different.
If two steps were lost at once we could save the missing letter. -/
private lemma Frame.pair_tight (d : Frame δ m A B) (j : ℕ) (hj : j ≤ 10) :
    (pool δ A B 2 j).card = 12-j := by
  obtain ⟨u,F,H,lu,eq,ha,hb,fa,fb⟩ := d.six_word
  have bound := d.later 2 (by decide) 0 j 12 d.pair_limit
  rw [zero_add] at bound
  by_contra! h
  have start : rank δ u ≤ 6 := by
    unfold rank
    rw [eq,card_union_of_disjoint (d.separate.mono ha hb),fa,fb]
  have pay := d.pay u 2 j 11 start (by decide) (by omega) (by omega)
  omega

/-- A shortest drop from two triples leaves a triple in B. It has
to survive all five-letter words, since rank four costs at least 14. -/
private lemma Frame.long_B (d : Frame δ m A B) :
    ∃ H ⊆ B, H.card = 3 ∧ safe δ 5 H := by
  obtain ⟨u,F,H,lu,eq,ha,hb,fa,fb⟩ := d.six_word
  have ru : rank δ u = 6 := by
    unfold rank
    rw [eq,card_union_of_disjoint (d.separate.mono ha hb),fa,fb]
  obtain ⟨v,drop,cost⟩ := compress δ m d.stable 3 2 (by decide) _
    (d.cover 3 2) u (by rw [d.r2,ru]; decide)
  have len : v.length ≤ 5 := by
    have := d.triple_limit
    rw [ru,d.r2] at cost
    omega
  cases v using List.reverseRecOn with
  | nil => simp at drop
  | append_singleton w a =>
    rw [List.length_append,List.length_singleton] at len
    rw [← List.append_assoc,ru] at drop
    have prior : 6 ≤ rank δ (u ++ w) := by
      by_contra! h
      have := d.five (u ++ w) (by omega)
      rw [List.length_append] at this
      omega
    have stay : A.image (act δ [a]) ⊆ A ∧ B.image (act δ [a]) ⊆ B := by
      rcases d.action [a] with h|h
      · exact h
      obtain ⟨ea,eb⟩ := d.swap a h.1 h.2
      have inj : Set.InjOn (act δ [a]) (↑(univ : Finset (Fin n))) := card_image_iff.mp (by
        change rank δ [a] = _
        rw [d.rank_add,ea,eb,d.sizeA,d.sizeB,card_fin,d.n8])
      unfold rank at drop
      rw [set_append,card_image_of_injOn (inj.mono (subset_univ _))] at drop
      exact (drop.not_ge prior).elim
    have allSafe : safe δ 5 (univ.image (act δ ((u ++ w) ++ [a]))) := by
      intro z hz
      refine card_image_iff.mp (le_antisymm card_image_le (le_of_not_gt fun hlt => ?_))
      rw [← set_append] at hlt
      change rank δ (((u ++ w) ++ [a]) ++ z) < rank δ ((u ++ w) ++ [a]) at hlt
      have bound := d.four (((u ++ w) ++ [a]) ++ z) (by omega)
      simp only [List.length_append,List.length_singleton] at bound
      omega
    have full : Set.InjOn (act δ w) (↑(univ.image (act δ u)) : Set (Fin n)) := by
      apply card_image_iff.mp
      rw [← set_append]
      refine le_antisymm ?_ (ru.le.trans prior)
      rw [set_append]
      exact card_image_le
    have finish (T : Finset (Fin n)) (sub : T ⊆ univ.image (act δ u)) (ct : T.card = 3)
        (out : T.image (act δ w) ⊆ B) : ∃ Z ⊆ B, Z.card = 3 ∧ safe δ 5 Z := by
      refine ⟨(T.image (act δ w)).image (act δ [a]), (image_mono _ out).trans stay.2,?_,?_⟩
      · rw [card_image_of_injOn ((d.B_inj a).mono out),card_image_of_injOn (full.mono sub),ct]
      · rw [set_append,set_append] at allSafe
        exact allSafe.mono le_rfl (image_mono _ (image_mono _ sub))
    rcases d.action w with h|h
    · exact finish H (by rw [eq]; exact subset_union_right) fb ((image_mono _ hb).trans h.2)
    · exact finish F (by rw [eq]; exact subset_union_left) fa ((image_mono _ ha).trans h.1)

private noncomputable def early (δ : Aut n k) (A B : Finset (Fin n)) (l : ℕ) :=
  pool δ A B 2 0 \ pool δ A B 2 l

private lemma early_iff {S : Finset (Fin n)} {l : ℕ} :
    S ∈ early δ A B l ↔ (S ⊆ A ∨ S ⊆ B) ∧ S.card = 2 ∧ ¬ safe δ l S := by
  rw [early,mem_sdiff,entry,entry]
  have := safe_zero δ S
  tauto

private lemma early_mono {i j : ℕ} (le : i ≤ j) :
    early δ A B i ⊆ early δ A B j := by
  intro S h
  obtain ⟨b,c,s⟩ := early_iff.mp h
  exact early_iff.mpr ⟨b,c,fun e => s (e.mono le Subset.rfl)⟩

private lemma Frame.early_size (d : Frame δ m A B) (l : ℕ) (hl : l ≤ 10) :
    (early δ A B l).card = l := by
  rw [early,card_sdiff_of_subset (pool_mono (Nat.zero_le l)),
    d.pair_tight l hl,d.pair_tight 0 (by decide)]
  omega

private lemma Frame.only_new (d : Frame δ m A B) {l : ℕ} (hl : l+1 ≤ 10)
    {P Q : Finset (Fin n)} (hp : P ∈ early δ A B (l+1)) (sp : safe δ l P)
    (hq : Q ∈ early δ A B (l+1)) (sq : safe δ l Q) : P = Q := by
  have le : (early δ A B (l+1) \ early δ A B l).card ≤ 1 := by
    rw [card_sdiff_of_subset (early_mono (Nat.le_succ l)),d.early_size _ hl,
      d.early_size l (by omega)]
    omega
  exact card_le_one.mp le P (mem_sdiff.mpr ⟨hp,fun h => (early_iff.mp h).2.2 sp⟩)
    Q (mem_sdiff.mpr ⟨hq,fun h => (early_iff.mp h).2.2 sq⟩)

private lemma apart {X Y S T : Finset (Fin n)}
    (hd : Disjoint X Y) (hs : S ⊆ X) (ht : T ⊆ Y) (p : 0 < S.card) : S ≠ T := by
  obtain ⟨x,hx⟩ := card_pos.mp p
  exact fun e => disjoint_left.mp hd (hs hx) (ht (e ▸ hx))

private lemma Frame.one_triple (d : Frame δ m A B)
    {S T : Finset (Fin n)} (hs : S ∈ pool δ A B 3 5) (ht : T ∈ pool δ A B 3 5) :
    S = T :=
  card_le_one.mp (d.later 3 (by decide) 2 3 4 d.triple_limit) S hs T ht

private lemma Frame.two_triples (d : Frame δ m A B)
    {S T U : Finset (Fin n)} (hs : S ∈ pool δ A B 3 4) (ht : T ∈ pool δ A B 3 4)
    (hu : U ∈ pool δ A B 3 4) (e : S ≠ T) (f : S ≠ U) : T = U := by
  have b := d.later 3 (by decide) 2 2 4 d.triple_limit
  change (pool δ A B 3 4).card ≤ 2 at b
  have c : ((pool δ A B 3 4).erase S).card ≤ 1 := by rw [card_erase_of_mem hs]; omega
  exact card_le_one.mp c T (mem_erase.mpr ⟨e.symm,ht⟩) U (mem_erase.mpr ⟨f.symm,hu⟩)

/-- A triple surviving five letters in B forces the sixth pair
to be in B as well. -/
private lemma Frame.A_five (d : Frame δ m A B) {P : Finset (Fin n)}
    (sub : P ⊆ A) (hp : P ∈ early δ A B 6) : P ∈ early δ A B 5 := by
  obtain ⟨H,hH,count,s⟩ := d.long_B
  have no : ¬ safe δ 6 H := by
    intro safeH
    have hi : H ∈ pool δ A B 3 6 := entry.mpr ⟨.inr hH,count,safeH⟩
    have le := d.later 3 (by decide) 2 4 4 d.triple_limit
    have pos := card_pos.mpr (show (pool δ A B 3 6).Nonempty from ⟨_,hi⟩)
    change (pool δ A B 3 6).card ≤ 0 at le
    omega
  obtain ⟨Q,hq,cq,bad⟩ := pair_bad no
  refine early_iff.mpr ⟨.inl sub,(early_iff.mp hp).2.1,fun ok => ?_⟩
  have eq : Q = P := d.only_new (l := 5) (by decide)
    (early_iff.mpr ⟨.inr (hq.trans hH),cq,bad⟩) (s.mono le_rfl hq) hp ok
  exact apart d.separate.symm (hq.trans hH) sub (by omega) eq

private lemma pull {X U V : Finset (Fin n)} {f : Fin n → Fin n}
    (inj : Set.InjOn f (X : Set (Fin n))) (u : U ⊆ X) (v : V ⊆ X)
    (le : U.image f ⊆ V.image f) : U ⊆ V := by
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_image.mp (le (mem_image_of_mem _ hx))
  rwa [← inj (v hy) (u hx) e]

private lemma pre {X T : Finset (Fin n)} {f : Fin n → Fin n}
    (inj : Set.InjOn f (X : Set (Fin n))) (sub : T ⊆ X.image f) :
    ∃ U ⊆ X, U.image f = T ∧ U.card = T.card := by
  let U := X.filter fun x => f x ∈ T
  have h : U ⊆ X := filter_subset _ _
  have e : U.image f = T := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr fun _ hx => (mem_filter.mp hx).2
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  exact ⟨U,h,e,(card_image_of_injOn (inj.mono h)).symm.trans (congrArg card e)⟩

private lemma Frame.first_pair (d : Frame δ m A B) {K P : Finset (Fin n)}
    (kA : K ⊆ A) (k2 : K.card = 2) (k1 : ¬ safe δ 1 K)
    (pA : P ⊆ A) (p2 : P.card = 2) (p : ¬ safe δ 2 P) : P = K := by
  by_cases spare : safe δ 1 P
  · obtain ⟨b,ha,hb⟩ := d.swap_letter
    obtain ⟨U,hU,eu,cu⟩ := pre (d.B_inj b) (kA.trans (d.swap b ha hb).2.ge)
    have one : safe δ 1 U := by
      intro w hw
      cases w with
      | nil => exact fun _ _ _ _ h => h
      | cons c w =>
        have z : w = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hw; omega)
        subst w
        exact (d.B_inj c).mono hU
    have e : P = U := d.only_new (l := 1) (by decide) (early_iff.mpr ⟨.inl pA,p2,p⟩) spare
      (early_iff.mpr ⟨.inr hU,cu.trans k2,lift_bad eu.ge k1⟩) one
    exact (apart d.separate pA hU (by omega) e).elim
  · exact d.only_new (l := 0) (by decide) (early_iff.mpr ⟨.inl pA,p2,spare⟩) (safe_zero _ _)
      (early_iff.mpr ⟨.inl kA,k2,k1⟩) (safe_zero _ _)

/-- The triple left in A by a singular letter moves to the unique
five-step survivor in B under any class exchange. -/
private lemma Frame.transfer (d : Frame δ m A B) {a b : Fin k}
    (h : (A.image (act δ [a])).card < A.card)
    (ha : A.image (act δ [b]) ⊆ B) (hb : B.image (act δ [b]) ⊆ A) :
    safe δ 5 ((A.image (act δ [a])).image (act δ [b])) := by
  obtain ⟨Z,hZ,cZ,z⟩ := d.long_B
  obtain ⟨_,fA,hB,cF,cH,f,h4⟩ := d.seed a b h ha hb
  obtain ⟨_,_,ba⟩ := d.singular_form a h
  have zA : Z.image (act δ [a]) ⊆ B := (image_mono _ hZ).trans ba.le
  have ze : (Z.image (act δ [a])).card = 3 := (z.card [a] (by simp)).trans cZ
  have eq : ((A.image (act δ [a])).image (act δ [b])).image (act δ [a]) = Z.image (act δ [a]) :=
    d.two_triples (entry.mpr ⟨.inl fA,cF,f⟩) (entry.mpr ⟨.inr hB,cH,h4⟩)
      (entry.mpr ⟨.inr zA,ze,z.push (by simp)⟩)
      (apart d.separate fA hB (by omega)) (apart d.separate fA zA (by omega))
  exact z.mono le_rfl (pull (d.B_inj a) ((image_mono _ fA).trans ha) hZ eq.le)

private lemma Frame.first_triple (d : Frame δ m A B) {a : Fin k}
    (ha : (A.image (act δ [a])).card < A.card) :
    safe δ 4 (A.image (act δ [a])) ∧ ¬ safe δ 5 (A.image (act δ [a])) := by
  obtain ⟨b,x,y⟩ := d.swap_letter
  obtain ⟨_,fA,_,cF,_,f,_⟩ := d.seed a b ha x y
  obtain ⟨Z,hz,cz,s⟩ := d.long_B
  exact ⟨f,fun ok => apart d.separate fA hz (by omega)
    (d.one_triple (entry.mpr ⟨.inl fA,cF,ok⟩) (entry.mpr ⟨.inr hz,cz,s⟩))⟩

/-- The pair first meeting at time five in the singular image
must intersect the pair first meeting at time one. -/
private lemma Frame.overlap (d : Frame δ m A B) {a : Fin k}
    (ha : (A.image (act δ [a])).card < A.card)
    {K P : Finset (Fin n)} (kA : K ⊆ A) (k2 : K.card = 2) (k1 : ¬ safe δ 1 K)
    (pF : P ⊆ A.image (act δ [a])) (p2 : P.card = 2) (p : ¬ safe δ 5 P) :
    ¬ Disjoint P K := by
  intro dis
  obtain ⟨fA,_,_⟩ := d.singular_form a ha
  have pA := pF.trans fA
  have comp : P = A \ K := by
    refine eq_of_subset_of_card_le (fun x hx => mem_sdiff.mpr ⟨pA hx,disjoint_left.mp dis hx⟩) ?_
    rw [card_sdiff_of_subset kA,d.sizeA,k2,p2]
  have s := (d.first_triple ha).1.mono le_rfl pF
  apply p
  refine safe.extend (s.mono (by decide) Subset.rfl) ?_
  intro b
  rcases d.action [b] with h|h
  · by_cases drop : (A.image (act δ [b])).card < A.card
    · exact (d.first_triple drop).1.mono le_rfl (image_mono _ pA)
    have e := eq_of_subset_of_card_le h.1 (le_of_not_gt drop)
    have inj : Set.InjOn (act δ [b]) (A : Set (Fin n)) :=
      card_image_iff.mp (congrArg card e)
    obtain ⟨Q,qA,eq,cq⟩ := pre inj (kA.trans e.ge)
    have qk : Q = K := d.first_pair kA k2 k1 qA (cq.trans k2) (lift_bad eq.ge k1)
    have hold : K.image (act δ [b]) = K := qk ▸ eq
    apply s.mono le_rfl
    refine image_subset_iff.mpr ?_
    intro x hx
    have inA := h.1 (mem_image_of_mem _ (pA hx))
    rw [comp]
    refine mem_sdiff.mpr ⟨inA,fun hk => ?_⟩
    obtain ⟨y,hy,ey⟩ := mem_image.mp (hold.symm ▸ hk : act δ [b] x ∈ K.image (act δ [b]))
    exact disjoint_left.mp dis hx ((inj (kA hy) (pA hx) ey) ▸ hy)
  · exact (d.transfer ha h.1 h.2).mono (by decide) (image_mono _ pF)

/-- Pull back the fifth pair through the singular letter. If it
missed the double preimage, its preimage pair would also survive
four letters, so would be the fifth pair itself. -/
private lemma Frame.triangle_A (d : Frame δ m A B) :
    ∃ R ⊆ A, R.card = 3 ∧ ∀ P ⊆ R, P.card = 2 → P ∈ early δ A B 5 := by
  classical
  obtain ⟨a,ha⟩ := d.singular
  let f := act δ [a]
  let F := A.image f
  obtain ⟨fA,cF,_⟩ := d.singular_form a ha
  obtain ⟨sf,late⟩ := d.first_triple ha
  obtain ⟨x,hx,y,hy,ne,he⟩ := exists_ne_map_eq_of_card_image_lt ha
  let K : Finset (Fin n) := {x,y}
  have kA : K ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  have k2 : K.card = 2 := card_pair ne
  have k1 : ¬ safe δ 1 K := fun ok => ne (ok [a] le_rfl (by simp [K]) (by simp [K]) he)
  obtain ⟨P,pF,p2,p⟩ := pair_bad late
  have touch := d.overlap ha kA k2 k1 pF p2 p
  have rest : A \ K ⊆ F := by
    have miss : ¬ K ⊆ F := fun incl => k1 (sf.mono (by decide) incl)
    obtain ⟨z,hz,out⟩ := not_subset.mp miss
    have one : (A \ F).card ≤ 1 := by
      rw [card_sdiff_of_subset (show F ⊆ A from fA),d.sizeA,show F.card = 3 from cF]
    intro v hv
    obtain ⟨hva,hvk⟩ := mem_sdiff.mp hv
    by_contra hout
    have eq := card_le_one.mp one v (mem_sdiff.mpr ⟨hva,hout⟩) z (mem_sdiff.mpr ⟨kA hz,out⟩)
    exact hvk (eq.symm ▸ hz)
  let R := A.filter fun z => f z ∈ P
  have rA : R ⊆ A := filter_subset _ _
  have er : R.image f = P := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hz => (mem_filter.mp hz).2) ?_
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (pF hz)
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,hz⟩,rfl⟩
  have high : 3 ≤ R.card := by
    by_contra! low
    have ct : (R.image f).card = 2 := er ▸ p2
    have le : (R.image f).card ≤ R.card := card_image_le
    have inj : Set.InjOn f (R : Set (Fin n)) := card_image_iff.mp (by omega)
    have dj : Disjoint R K := by
      apply disjoint_left.mpr
      intro z hz hK
      have hfx : f x ∈ P := by
        have h := (mem_filter.mp hz).2
        rcases mem_insert.mp hK with rfl|e
        · exact h
        · rw [mem_singleton.mp e] at h
          exact (show f x = f y from he).symm ▸ h
      exact ne (inj (mem_filter.mpr ⟨hx,hfx⟩)
        (mem_filter.mpr ⟨hy,(show f x = f y from he) ▸ hfx⟩) he)
    have rF : R ⊆ F := fun z hz => rest (mem_sdiff.mpr ⟨rA hz,disjoint_left.mp dj hz⟩)
    have cheap : R ∈ early δ A B 5 := d.A_five rA
      (early_iff.mpr ⟨.inl rA,by omega,lift_bad er.ge p⟩)
    have ep : R = P := d.only_new (l := 4) (by decide) cheap (sf.mono le_rfl rF)
      (early_iff.mpr ⟨.inl (pF.trans fA),p2,p⟩) (sf.mono le_rfl pF)
    exact touch (ep ▸ dj)
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq high
  refine ⟨T,sub.trans rA,ct,?_⟩
  intro Q hq cq
  have qA := (hq.trans sub).trans rA
  refine d.A_five qA (early_iff.mpr ⟨.inl qA,cq,fun good => ?_⟩)
  have cs := good.card [a] (by simp)
  have inc : Q.image (act δ [a]) ⊆ P := (image_mono _ (hq.trans sub)).trans er.le
  have eq := eq_of_subset_of_card_le inc (by omega)
  exact p (good.push (w := [a]) (j := 5) (by simp) |>.mono le_rfl eq.ge)

/-- The six early pairs consist exactly of two disjoint triangles.
The second triangle is the inverse image of the first under a swap. -/
private lemma Frame.two_triangles (d : Frame δ m A B) :
    ∃ R ⊆ A, ∃ T ⊆ B, R.card = 3 ∧ T.card = 3 ∧
      R.powersetCard 2 ⊆ early δ A B 5 ∧
      early δ A B 6 = R.powersetCard 2 ∪ T.powersetCard 2 := by
  obtain ⟨R,rA,cr,short⟩ := d.triangle_A
  obtain ⟨b,ha,hb⟩ := d.swap_letter
  obtain ⟨T,tB,eq,ct⟩ := pre (d.B_inj b) (rA.trans (d.swap b ha hb).2.ge)
  have right : T.powersetCard 2 ⊆ early δ A B 6 := by
    intro P hP
    obtain ⟨h,c⟩ := mem_powersetCard.mp hP
    have pB := h.trans tB
    have cheap := short (P.image (act δ [b])) ((image_mono _ h).trans eq.le)
      ((card_image_of_injOn ((d.B_inj b).mono pB)).trans c)
    exact early_iff.mpr ⟨.inr pB,c,lift_bad Subset.rfl (early_iff.mp cheap).2.2⟩
  have left : R.powersetCard 2 ⊆ early δ A B 5 :=
    fun P h => short P (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2
  have dis : Disjoint (R.powersetCard 2) (T.powersetCard 2) := by
    apply disjoint_left.mpr
    intro P hp hq
    obtain ⟨p,c⟩ := mem_powersetCard.mp hp
    exact apart d.separate (p.trans rA) ((mem_powersetCard.mp hq).1.trans tB) (by omega) rfl
  refine ⟨R,rA,T,tB,cr,ct.trans cr,left,Eq.symm (eq_of_subset_of_card_le
    (union_subset (left.trans (early_mono (by decide))) right) ?_)⟩
  rw [d.early_size 6 (by decide),card_union_of_disjoint dis,card_powersetCard,card_powersetCard,
    ct,cr]
  decide

/-- In a disjoint union of complete graphs, two edges sharing an
endpoint force the third edge. -/
private lemma close_triangle {R T : Finset (Fin n)} (dis : Disjoint R T)
    {x y z : Fin n} (ne : x ≠ y)
    (p : ({x,z} : Finset (Fin n)) ∈ R.powersetCard 2 ∪ T.powersetCard 2)
    (q : ({y,z} : Finset (Fin n)) ∈ R.powersetCard 2 ∪ T.powersetCard 2) :
    ({x,y} : Finset (Fin n)) ∈ R.powersetCard 2 ∪ T.powersetCard 2 := by
  have edge (a b : Fin n) (V : Finset (Fin n)) (h : ({a,b} : Finset (Fin n)) ∈ V.powersetCard 2) :
      a ∈ V ∧ b ∈ V :=
    ⟨(mem_powersetCard.mp h).1 (by simp),(mem_powersetCard.mp h).1 (by simp)⟩
  rcases mem_union.mp p with l|l <;> rcases mem_union.mp q with r|r
  · exact mem_union_left _ (mem_powersetCard.mpr
      ⟨insert_subset (edge _ _ _ l).1 (singleton_subset_iff.mpr (edge _ _ _ r).1),card_pair ne⟩)
  · exact (disjoint_left.mp dis (edge _ _ _ l).2 (edge _ _ _ r).2).elim
  · exact (disjoint_left.mp dis (edge _ _ _ r).2 (edge _ _ _ l).2).elim
  · exact mem_union_right _ (mem_powersetCard.mpr
      ⟨insert_subset (edge _ _ _ l).1 (singleton_subset_iff.mpr (edge _ _ _ r).1),card_pair ne⟩)

/-- A seventh pair must map to the sixth, in B. A preimage of the
third vertex in B's triangle then gives two edges back in the first
six. Their shared endpoint forces the seventh pair to be early too. -/
private lemma Frame.impossible (d : Frame δ m A B) : False := by
  classical
  obtain ⟨R,rA,T,tB,_,ct,quick,eq⟩ := d.two_triangles
  have growth : ¬ early δ A B 7 ⊆ early δ A B 6 := by
    intro sub
    have le := card_le_card sub
    rw [d.early_size 7 (by decide),d.early_size 6 (by decide)] at le
    omega
  obtain ⟨P,hp,late⟩ := not_subset.mp growth
  obtain ⟨place,cP,bad⟩ := early_iff.mp hp
  have safe6 : safe δ 6 P := by
    by_contra h
    exact late (early_iff.mpr ⟨place,cP,h⟩)
  have step : ∃ a : Fin k, ¬ safe δ 6 (P.image (act δ [a])) := by
    by_contra! h
    exact bad (safe.extend (safe6.mono (by decide) Subset.rfl) h)
  obtain ⟨a,ha⟩ := step
  let f := act δ [a]
  let Q := P.image f
  have cQ : Q.card = 2 := (safe6.card [a] (by simp)).trans cP
  have s5 : safe δ 5 Q := safe6.push (by simp)
  have earlyQ : Q ∈ early δ A B 6 :=
    early_iff.mpr ⟨d.within P place [a],cQ,ha⟩
  have qT : Q ⊆ T := by
    rw [eq] at earlyQ
    rcases mem_union.mp earlyQ with h|h
    · exact ((early_iff.mp (quick h)).2.2 s5).elim
    · exact (mem_powersetCard.mp h).1
  have back : ∃ C : Finset (Fin n), (C = A ∨ C = B) ∧ P ⊆ C ∧ C.image f = B := by
    rcases d.action [a] with h|h
    · rcases place with p|p
      · exact (apart d.separate ((image_mono _ p).trans h.1)
          (qT.trans tB) (show 0 < Q.card by omega) rfl).elim
      · exact ⟨B,.inr rfl,p,eq_of_subset_of_card_le h.2 (card_image_of_injOn (d.B_inj a)).ge⟩
    · rcases place with p|p
      · exact ⟨A,.inl rfl,p,(d.swap a h.1 h.2).1⟩
      · exact (apart d.separate ((image_mono _ p).trans h.2)
          (qT.trans tB) (show 0 < Q.card by omega) rfl).elim
  obtain ⟨C,which,pC,onto⟩ := back
  have extra : ¬ T ⊆ Q := fun h => by have := card_le_card h; omega
  obtain ⟨v,hv,out⟩ := not_subset.mp extra
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (show v ∈ C.image f by rw [onto]; exact tB hv)
  have side (x) (hx : x ∈ P) :
      ({x,z} : Finset (Fin n)) ∈ R.powersetCard 2 ∪ T.powersetCard 2 := by
    have inQ : f x ∈ Q := mem_image_of_mem _ hx
    have ne : f x ≠ f z := fun e => out (e ▸ inQ)
    let L : Finset (Fin n) := {f x,f z}
    have hL : L ∈ T.powersetCard 2 := mem_powersetCard.mpr
      ⟨insert_subset (qT inQ) (singleton_subset_iff.mpr hv),card_pair ne⟩
    have fast : ¬ safe δ 5 L := by
      intro slow
      have mem : L ∈ early δ A B 6 := by rw [eq]; exact mem_union_right _ hL
      have eql := d.only_new (l := 5) (by decide) mem slow earlyQ s5
      exact out (eql ▸ (show f z ∈ L by simp [L]))
    have sub : ({x,z} : Finset (Fin n)) ⊆ C := insert_subset (pC hx) (singleton_subset_iff.mpr hz)
    rw [← eq]
    refine early_iff.mpr ⟨?_,card_pair (fun e => ne (congrArg f e)),lift_bad (a := a) ?_ fast⟩
    · rcases which with rfl|rfl
      · exact .inl sub
      · exact .inr sub
    · rw [image_insert,image_singleton]
  obtain ⟨x,y,ne,ep⟩ := card_eq_two.mp cP
  have px : x ∈ P := by rw [ep]; simp
  have py : y ∈ P := by rw [ep]; simp
  apply late
  rw [eq,ep]
  exact close_triangle (d.separate.mono rA tB) ne (side x px) (side y py)

private lemma eight_states (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (stable : ∀ w x y, act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (r2 : rank δ m = 2) (n8 : n = 8)
    (sizes : ∀ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 4) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  classical
  by_contra! bad
  obtain ⟨a,ha⟩ := has_drop δ m (by omega)
  have drop : (univ.image (act δ [a])).card < (univ : Finset (Fin n)).card := by
    rw [card_fin]
    exact ha
  obtain ⟨x,_,y,_,diff,merge⟩ := exists_ne_map_eq_of_card_image_lt drop
  let g := act δ m
  let I := univ.image g
  have sz : I.card = 2 := r2
  have xi : g x ∈ I := mem_image_of_mem _ (mem_univ _)
  obtain ⟨j,eq⟩ := card_eq_one.mp (show (I.erase (g x)).card = 1 by rw [card_erase_of_mem xi,sz])
  have jj : j ∈ I.erase (g x) := by rw [eq]; simp
  obtain ⟨ne,ji⟩ := mem_erase.mp jj
  let A := univ.filter (fun z => g z = g x)
  let B := univ.filter (fun z => g z = j)
  have place (z) : g z = g x ∨ g z = j := by
    by_cases e : g z = g x
    · exact .inl e
    · have h : g z ∈ I.erase (g x) := mem_erase.mpr ⟨e,mem_image_of_mem _ (mem_univ _)⟩
      rw [eq,mem_singleton] at h
      exact .inr h
  have split (S : Finset (Fin n)) :
      (∀ u ∈ S, ∀ v ∈ S, g u = g v) ↔ S ⊆ A ∨ S ⊆ B := by
    constructor
    · intro h
      rcases S.eq_empty_or_nonempty with e|⟨p,hp⟩
      · exact .inl (e ▸ empty_subset _)
      rcases place p with ep|ep
      · exact .inl fun q hq => mem_filter.mpr ⟨mem_univ _,(h q hq p hp).trans ep⟩
      · exact .inr fun q hq => mem_filter.mpr ⟨mem_univ _,(h q hq p hp).trans ep⟩
    · rintro (h|h) u hu v hv <;>
        exact (mem_filter.mp (h hu)).2.trans (mem_filter.mp (h hv)).2.symm
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    exact fun z hz ht => ne ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hz).2)
  have all : A ∪ B = univ := by
    ext z
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and,iff_true]
    exact place z
  have sing : (A.image (act δ [a])).card < A.card := by
    apply lt_of_le_of_ne card_image_le
    intro e
    have gx : g x = g y := (stable [a] _ _).mp (congrArg g merge)
    exact diff (card_image_iff.mp e (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      (mem_filter.mpr ⟨mem_univ _,gx.symm⟩) merge)
  have no (w : List (Fin k)) (hw : rank δ w = 2) : 36 < w.length := by
    have h := bad w (hw.trans r2.symm)
    rw [r2,n8] at h
    exact h
  exact Frame.impossible (δ := δ) (m := m) (A := A) (B := B)
    ⟨n8,hm,r2,split,stable,hc,sizes _ xi,sizes _ ji,dis,all,⟨a,sing⟩,no⟩

end LastEight

/-- The minimum-rank bound for strongly connected total automata in
the stated range whose mergeable pairs form the kernel of a minimum
word and whose states can each be omitted by some minimum image. -/
lemma stable_kernel_rank_bound (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (hr : 2 ≤ rank δ m)
    (hn : n < 3*(rank δ m+1)) (hc : ∀ p q, ∃ w, act δ w p = q)
    (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w))
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  have full : rank δ [] = n := (congrArg card (show univ.image (act δ []) = univ from image_id)).trans
    (card_fin n)
  by_cases lt : rank δ m < n
  case neg => exact ⟨[],le_antisymm (by omega) (hm []),Nat.zero_le _⟩
  by_cases big : ∃ i, 4 ≤ (univ.filter fun x => act δ m x = i).card
  case neg =>
    -- @winsid96's pair bound handles all fibers of size at most three.
    push Not at big
    exact OMA.R_sync_rank_conjecture_R2_H2_R1_H1_R1.small_fibers δ m hm lt fixed
      (fun i => Nat.le_of_lt_succ (big i))
  have stable := same_class δ m fixed
  have lower := class_lower δ m hm miss
  by_cases dbl : ∃ i ∈ univ.image (act δ m), (univ.filter fun x => act δ m x = i).card = 2
  · exact has_doubleton δ m hm stable hc lower hr dbl
  have triple (i) (hi : i ∈ univ.image (act δ m)) :
      3 ≤ (univ.filter fun x => act δ m x = i).card := by
    have ge := lower i hi
    exact lt_of_le_of_ne ge (fun h => dbl ⟨i,hi,h.symm⟩)
  exact near_triples δ m hm hr stable hc hn triple big (LastEight.eight_states δ m hm stable hc)

theorem OMA.solution : OMA.R_sync_rank_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro n k δ m hm hr _ hn hc _ miss _ _ _ _ _ fixed _
  exact stable_kernel_rank_bound δ m hm hr hn hc miss fixed
