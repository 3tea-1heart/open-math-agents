import OMAReductions.R_wp_frankl_conjecture_R3

-- Reduction wp-frankl-conjecture.R3.H1.R2 of step wp-frankl-conjecture.R3.H1
-- Credit: @MonMothma1ABY

/-!
The tied case of Frankl's conjecture from the reduction by @Amaya12138.
Put s = m+1+t. Each marked point has frequency m+s among 2(m+s)+1
sets. Suppose every point has frequency at most m+s.

Choose d coordinates minimally distinguishing D. On restoring the two
marked points, they distinguish the entire family. For a coordinate
absent somewhere in D, join to a row omitting it to detect differences.
Any coordinate common to D duplicates a marked column by the frequency
bound. Minimality gives a pair of D rows differing only on each retained
coordinate. The maximal avoiding rows are distinct and proper, so d < m.

For a smallest exclusive trace of size a, joining to the other side
has at most m-a outputs and multiplicity at most 2^a. There is also a
subexponential bound. Start with all d coordinates and intersect with
an X row whenever that removes more than l coordinates. At most k steps
suffice if d < (k+1)(l+1). A Y row is recovered from those k unions
and its remaining trace. Each X row misses at most l surviving points.
The frequency bound limits the total size of the remaining Y traces.
Counting the ones of size at most l gives

    s ≤ (l+1) m^(k+l) + md.

One can take k and l both equal to the integer part of the square root
of d. The H1 case already satisfies the linear bound s ≤ 4(m-2).

The incidence bounds rule out d ≤ 4. At d = 5, count pairs inside each
maximal subfamily avoiding a point. When the corresponding coatom is
absent there is one fewer available coordinate. This gives total size
at least (5s+1)/2 in each exclusive family. The remaining contributions
are at least 4m-9 in N and m+9 in D, contradicting the frequency bound.
This proves the tied case through m = 6.

Only the two finite incidence questions below remain. They concern
subsets of Fin d and can be checked by finite search for each fixed m.
H1 has an exclusive pair and H2 requires larger exclusive traces.
-/

namespace OMA.R_wp_frankl_conjecture_R3_H1_R2
open Classical Finset
variable {α : Type}

lemma tr_union (R : Finset α) (A B : Set α) :
    (@Finset.filter α (fun z => z ∈ (A ∪ B)) (fun _ => Classical.propDecidable _) R) = (R.filter fun z => z ∈ A) ∪ (R.filter fun z => z ∈ B) := by
  ext z
  simp only [mem_filter,Set.mem_union,mem_union]
  tauto

lemma read_tr {R : Finset α} {A B : Set α} (h : (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B)) {z : α}
    (hz : z ∈ R) : z ∈ A ↔ z ∈ B := by
  simpa [hz] using (show z ∈ (R.filter fun z => z ∈ A) ↔ z ∈ (R.filter fun z => z ∈ B) by rw [h])

lemma choose_coordinates (D : Finset (Set α)) (x y : α)
    (hd : ∀ U ∈ D, x ∈ U ∧ y ∈ U) :
    ∃ R : Finset α, x ∉ R ∧ y ∉ R ∧ (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B) ∧
      ∀ z ∈ R, ¬ (∀ A ∈ D, ∀ B ∈ D, ((R.erase z).filter fun z => z ∈ A) = ((R.erase z).filter fun z => z ∈ B) → A = B) := by
  have pair (p : Set α × Set α) : ∃ z : α, p.1 ≠ p.2 → ¬ (z ∈ p.1 ↔ z ∈ p.2) := by
    by_cases e : p.1 = p.2
    · exact ⟨x,fun h => (h e).elim⟩
    by_contra! h
    exact e (Set.ext fun z => (h z).2)
  choose f hf using pair
  let S := ((D ×ˢ D).image f).filter (fun z => z ≠ x ∧ z ≠ y)
  have sep : (∀ A ∈ D, ∀ B ∈ D, (S.filter fun z => z ∈ A) = (S.filter fun z => z ∈ B) → A = B) := by
    intro U hu V hv he
    by_contra ne
    have d := hf (U,V) ne
    have hz : f (U,V) ∈ S := by
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(U,V),mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_,?_⟩
      · intro h
        rw [h] at d
        exact d (iff_of_true (hd U hu).1 (hd V hv).1)
      · intro h
        rw [h] at d
        exact d (iff_of_true (hd U hu).2 (hd V hv).2)
    exact d (read_tr he hz)
  let L := S.powerset.filter fun R => (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B)
  obtain ⟨R,hr,least⟩ := exists_min_image L Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),sep⟩⟩
  obtain ⟨hs,hh⟩ := mem_filter.mp hr
  replace hs := mem_powerset.mp hs
  refine ⟨R,fun e => (mem_filter.mp (hs e)).2.1 rfl,fun e => (mem_filter.mp (hs e)).2.2 rfl,hh,?_⟩
  intro z hz e
  have := least (R.erase z) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),e⟩)
  exact (card_erase_lt_of_mem hz).not_ge this

/- A coordinate witnesses necessity at a pair separated by it alone. -/
lemma private_edge {R : Finset α} {D : Finset (Set α)}
    (hc : (∀ A ∈ D, ∀ B ∈ D, A ∪ B ∈ D)) (hsep : (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B)) {z : α} (hz : z ∈ R)
    (he : ¬ (∀ A ∈ D, ∀ B ∈ D, ((R.erase z).filter fun z => z ∈ A) = ((R.erase z).filter fun z => z ∈ B) → A = B)) :
    ∃ W ∈ D, z ∉ W ∧ (∀ U ∈ D, z ∉ U → U ⊆ W) ∧
      ∃ V ∈ D, (R.filter fun z => z ∈ V) = insert z (R.filter fun z => z ∈ W) := by
  have pair : ∃ A ∈ D, ∃ B ∈ D, z ∉ A ∧ z ∈ B ∧ ((R.erase z).filter fun z => z ∈ A) = ((R.erase z).filter fun z => z ∈ B) := by
    by_contra h
    apply he
    intro A ha B hb e
    apply hsep _ ha _ hb
    ext w
    by_cases hw : w = z
    · subst w
      have a : z ∈ A ↔ z ∈ B :=
        ⟨fun u => byContradiction fun v => h ⟨B,hb,A,ha,v,u,e.symm⟩,
         fun v => byContradiction fun u => h ⟨A,ha,B,hb,u,v,e⟩⟩
      simp [a]
    · by_cases hr : w ∈ R
      · simp only [mem_filter,read_tr e (mem_erase.mpr ⟨hw,hr⟩)]
      · simp [hr]
  obtain ⟨A,ha,B,hb,za,zb,e⟩ := pair
  obtain ⟨W,hw,hm⟩ := exists_max_image (D.filter fun U => z ∉ U)
    (fun U => (R.filter fun z => z ∈ U).card) ⟨A,mem_filter.mpr ⟨ha,za⟩⟩
  obtain ⟨wd,zw⟩ := mem_filter.mp hw
  have top (U : Set α) (hu : U ∈ D) (zu : z ∉ U) : U ⊆ W := by
    have hle := hm (W ∪ U) (mem_filter.mpr ⟨hc W wd U hu,fun h => h.elim zw zu⟩)
    have e' : (R.filter fun z => z ∈ W) = (@Finset.filter α (fun z => z ∈ (W ∪ U)) (fun _ => Classical.propDecidable _) R) := eq_of_subset_of_card_le
      (by rw [tr_union]; exact subset_union_left) hle
    have := hsep _ wd _ (hc W wd U hu) e'
    exact (show U ⊆ W ∪ U from Set.subset_union_right).trans this.ge
  refine ⟨W,wd,zw,top,W ∪ B,hc W wd B hb,?_⟩
  rw [tr_union]
  ext w
  simp only [mem_union,mem_insert,mem_filter]
  by_cases h : w = z
  · subst w; simp [hz,zb]
  · have sub (hw : w ∈ R) (hwb : w ∈ B) := top A ha za
      ((read_tr e (mem_erase.mpr ⟨h,hw⟩)).mpr hwb)
    tauto

lemma witnesses {R : Finset α} {D : Finset (Set α)}
    (hc : (∀ A ∈ D, ∀ B ∈ D, A ∪ B ∈ D)) (hs : (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B))
    (hmin : ∀ z ∈ R, ¬ (∀ A ∈ D, ∀ B ∈ D, ((R.erase z).filter fun z => z ∈ A) = ((R.erase z).filter fun z => z ∈ B) → A = B)) :
    ∃ W : α → Set α, (∀ z ∈ R, W z ∈ D ∧ z ∉ W z) ∧
      Set.InjOn W ↑R ∧
      ∀ z ∈ R, ∀ w ∈ R, z ≠ w → z ∈ W w ∨ w ∈ W z := by
  choose! W hw hm ht hv using (fun z hz => private_edge hc hs hz (hmin z hz))
  have hij : Set.InjOn W ↑R := by
    intro z hz w hw' e
    by_contra h
    obtain ⟨V,hV,eqn⟩ := hv z hz
    have wh : w ∉ V := by
      intro hV'
      have hh : w ∈ (R.filter fun z => z ∈ V) := mem_filter.mpr ⟨hw',hV'⟩
      rw [eqn,mem_insert] at hh
      exact hh.elim (fun k => h k.symm) (fun k => hm w hw' (e ▸ (mem_filter.mp k).2))
    have zh : z ∈ (R.filter fun z => z ∈ V) := by rw [eqn]; exact mem_insert_self _ _
    have := ht w hw' V hV wh (mem_filter.mp zh).2
    rw [← e] at this
    exact hm z hz this
  refine ⟨W,fun z hz => ⟨hw z hz,hm z hz⟩,hij,?_⟩
  intro z hz w hw' h
  by_contra! hne
  exact h (hij hz hw' (Set.Subset.antisymm
    (ht w hw' (W z) (hw z hz) hne.2) (ht z hz (W w) (hw w hw') hne.1)))

lemma capacity {R : Finset α} {D : Finset (Set α)}
    {W : α → Set α} (hd : ∀ z ∈ R, W z ∈ D ∧ z ∉ W z) (hi : Set.InjOn W ↑R)
    (S : Finset α) (hs : S ⊆ R) :
    S.card + (D.filter fun A => S ⊆ (R.filter fun z => z ∈ A)).card ≤ D.card := by
  have dis : Disjoint (S.image W) (D.filter fun A => S ⊆ (R.filter fun z => z ∈ A)) := by
    apply disjoint_left.mpr
    intro U hu e
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (hd z (hs hz)).2 (mem_filter.mp ((mem_filter.mp e).2 hz)).2
  have hb : S.image W ∪ (D.filter fun A => S ⊆ (R.filter fun z => z ∈ A)) ⊆ D := by
    apply union_subset _ (filter_subset _ _)
    intro U hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (hd z (hs hz)).1
  have h := card_le_card hb
  rw [card_union_of_disjoint dis,card_image_of_injOn (hi.mono (show (↑S : Set α) ⊆ ↑R from hs))] at h
  exact h

lemma forced {F : Finset (Set α)} {z x : α}
    (h : ∀ A ∈ F, x ∈ A → z ∈ A)
    (hle : (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card) :
    ∀ A ∈ F, z ∈ A ↔ x ∈ A := by
  have e : (F.filter fun A => x ∈ A) = F.filter fun A => z ∈ A := by
    apply eq_of_subset_of_card_le _ hle
    intro A ha
    obtain ⟨af,xa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨af,h A af xa⟩
  intro A ha
  exact ⟨fun hz => (mem_filter.mp (e.symm ▸ (show A ∈ F.filter fun B => z ∈ B from
    mem_filter.mpr ⟨ha,hz⟩) : A ∈ F.filter fun B => x ∈ B)).2, h A ha⟩

lemma separating_trace {F D : Finset (Set α)} {x y : α} {R : Finset α}
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)) (hd : ∀ A, A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hsep : (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B))
    (hx : ∀ z, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card)
    (hy : ∀ z, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => y ∈ A).card) :
    (∀ A ∈ F, ∀ B ∈ F, ((insert x (insert y R)).filter fun z => z ∈ A) = ((insert x (insert y R)).filter fun z => z ∈ B) → A = B) := by
  let T := insert x (insert y R)
  have jt (A W : Set α) (ha : A ∈ F) (hw : W ∈ D) : A ∪ W ∈ D := by
    obtain ⟨fw,xw,yw⟩ := (hd W).mp hw
    exact (hd _).mpr ⟨hc _ ha _ fw,Or.inr xw,Or.inr yw⟩
  intro A ha B hb e
  have ex := read_tr e (show x ∈ T by simp [T])
  have ey := read_tr e (show y ∈ T by simp [T])
  have htr : (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) := by
    ext z
    by_cases hz : z ∈ R
    · simp [read_tr e (show z ∈ T by simp [T,hz])]
    · simp [hz]
  ext z
  by_cases core : ∀ W ∈ D, z ∈ W
  · by_cases hx' : ∀ U ∈ F, x ∈ U → z ∈ U
    · exact (forced hx' (hx z) A ha).trans (ex.trans (forced hx' (hx z) B hb).symm)
    push Not at hx'
    obtain ⟨U,hu,xu,zu⟩ := hx'
    have hy' : ∀ V ∈ F, y ∈ V → z ∈ V := fun V hv yv =>
      Or.resolve_left (core (U ∪ V) ((hd _).mpr
        ⟨hc _ hu _ hv,Or.inl xu,Or.inr yv⟩)) zu
    exact (forced hy' (hy z) A ha).trans (ey.trans (forced hy' (hy z) B hb).symm)
  · push Not at core
    obtain ⟨W,hw,zw⟩ := core
    have e' := hsep _ (jt A W ha hw) _ (jt B W hb hw)
      (by rw [tr_union,tr_union,htr])
    simpa [zw] using Set.ext_iff.mp e' z

lemma four_count {x y : α} {N X Y D F : Finset (Set α)}
    (hn : ∀ A, A ∈ N ↔ A ∈ F ∧ x ∉ A ∧ y ∉ A)
    (hx : ∀ A, A ∈ X ↔ A ∈ F ∧ x ∈ A ∧ y ∉ A)
    (hy : ∀ A, A ∈ Y ↔ A ∈ F ∧ x ∉ A ∧ y ∈ A)
    (hd : ∀ A, A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    F.card = N.card + X.card + Y.card + D.card ∧
    (F.filter fun A => x ∈ A).card = X.card + D.card ∧
    (F.filter fun A => y ∈ A).card = Y.card + D.card := by
  have pair (G H : Finset (Set α)) (z : α) (hm : ∀ A, A ∈ G → z ∉ A)
      (hp : ∀ A, A ∈ H → z ∈ A) : Disjoint G H :=
    disjoint_left.mpr fun {A} a b => hm A a (hp A b)
  have hnx := pair N X x (fun A a => ((hn A).mp a).2.1) (fun A a => ((hx A).mp a).2.1)
  have hyd := pair Y D x (fun A a => ((hy A).mp a).2.1) (fun A a => ((hd A).mp a).2.1)
  have hxd := pair X D y (fun A a => ((hx A).mp a).2.2) (fun A a => ((hd A).mp a).2.2)
  have hnd : Disjoint (N ∪ X) (Y ∪ D) := by
    apply pair _ _ y <;> intro A a <;> simp only [mem_union,hn,hx,hy,hd] at a <;> tauto
  constructor
  · have e : F = (N ∪ X) ∪ (Y ∪ D) := by
      ext A; simp only [mem_union,hn,hx,hy,hd]; tauto
    rw [e,card_union_of_disjoint hnd,card_union_of_disjoint hnx,
      card_union_of_disjoint hyd,add_assoc (N.card+X.card)]
  constructor
  · rw [← card_union_of_disjoint hxd]
    congr 1; ext A; simp only [mem_filter,mem_union,hx,hd]; tauto
  · rw [← card_union_of_disjoint hyd]
    congr 1; ext A; simp only [mem_filter,mem_union,hy,hd]; tauto

lemma no_pair {T : Finset α} {F : Finset (Set α)} (hf : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))
    (hs : (∀ A ∈ F, ∀ B ∈ F, (T.filter fun z => z ∈ A) = (T.filter fun z => z ∈ B) → A = B))
    (hr : ∀ z, 2*(F.filter fun A => z ∈ A).card < F.card) {A : Set α} (ha : A ∈ F)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A) (he : ∀ z ∈ T, z ∈ A → z = u ∨ z = v) :
    False := by
  let N := F.filter fun A => u ∉ A ∧ v ∉ A
  let X := F.filter fun A => u ∈ A ∧ v ∉ A
  let Y := F.filter fun A => u ∉ A ∧ v ∈ A
  let D := F.filter fun A => u ∈ A ∧ v ∈ A
  have cnt := four_count (x:=u) (y:=v) (N:=N) (X:=X) (Y:=Y) (D:=D) (F:=F)
    (fun _ => mem_filter) (fun _ => mem_filter) (fun _ => mem_filter) (fun _ => mem_filter)
  have le : N.card ≤ D.card := by
    apply card_le_card_of_injOn (fun B => A ∪ B)
    · intro B hb
      exact mem_filter.mpr ⟨hf _ ha _ (mem_filter.mp hb).1,Or.inl hu,Or.inl hv⟩
    intro B hb C hc e
    obtain ⟨fb,ub,vb⟩ := mem_filter.mp hb
    obtain ⟨fc,uc,vc⟩ := mem_filter.mp hc
    apply hs _ fb _ fc
    ext z
    by_cases h : z ∈ T
    · by_cases hz : z ∈ A
      · rcases he z h hz with rfl | rfl <;> simp [ub,vb,uc,vc]
      · have hbc : z ∈ B ↔ z ∈ C := by simpa [hz] using Set.ext_iff.mp e z
        simp [hbc]
    · simp [h]
  have := hr u
  have := hr v
  omega

lemma transpose (S : Finset α) (G : Finset (Set α)) :
    (∑ A ∈ G, (S.filter fun z => z ∈ A).card) = ∑ z ∈ S, (G.filter fun A => z ∈ A).card := by
  simp only [card_filter]
  rw [sum_comm]

lemma trace_inj {F G : Finset (Set α)} {x y : α} {R : Finset α}
   
    (hs : (∀ A ∈ F, ∀ B ∈ F, ((insert x (insert y R)).filter fun z => z ∈ A) = ((insert x (insert y R)).filter fun z => z ∈ B) → A = B)) (h : G ⊆ F)
    (ht : ∀ A ∈ G, ∀ B ∈ G, (x ∈ A ↔ x ∈ B) ∧ (y ∈ A ↔ y ∈ B)) :
    Set.InjOn ((fun C : Set α => R.filter fun z => z ∈ C)) ↑G := by
  intro A ha B hb e
  apply hs A (h ha) B (h hb)
  obtain ⟨u,v⟩ := ht A ha B hb
  ext z
  by_cases h1 : z = x
  · subst z; simp [u]
  by_cases h2 : z = y
  · subst z; simp [v]
  dsimp only at e
  simpa [h1,h2] using (show z ∈ (R.filter fun z => z ∈ A) ↔ z ∈ (R.filter fun z => z ∈ B) by rw [e])

lemma min_support {F : Finset (Set α)} {S : Finset α}
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)) (hs : (∀ A ∈ F, ∀ B ∈ F, (S.filter fun z => z ∈ A) = (S.filter fun z => z ∈ B) → A = B))
    (hr : ∀ z, 2*(F.filter fun A => z ∈ A).card < F.card)
    {A : Set α} (ha : A ∈ F) (hn : (S.filter fun z => z ∈ A).Nonempty) :
    3 ≤ (S.filter fun z => z ∈ A).card := by
  by_contra! e
  have h : (S.filter fun z => z ∈ A).card = 1 ∨ (S.filter fun z => z ∈ A).card = 2 := by
    have := card_pos.mpr hn
    omega
  rcases h with h|h
  · obtain ⟨u,hu⟩ := card_eq_one.mp h
    have ua := (mem_filter.mp (show u ∈ (S.filter fun z => z ∈ A) by rw [hu]; simp)).2
    apply no_pair hc hs hr ha ua ua
    intro z hz za
    have h' : z ∈ (S.filter fun z => z ∈ A) := mem_filter.mpr ⟨hz,za⟩
    exact Or.inl (mem_singleton.mp (hu ▸ h'))
  · obtain ⟨u,v,_,hu⟩ := card_eq_two.mp h
    have ua := (mem_filter.mp (show u ∈ (S.filter fun z => z ∈ A) by rw [hu]; simp)).2
    have va := (mem_filter.mp (show v ∈ (S.filter fun z => z ∈ A) by rw [hu]; simp)).2
    apply no_pair hc hs hr ha ua va
    intro z hz za
    have h' : z ∈ (S.filter fun z => z ∈ A) := mem_filter.mpr ⟨hz,za⟩
    simpa [hu] using h'

/- The union preserves the part of a row outside the selected mask. -/
lemma recover (R : Finset α) (Z D : Finset (Set α)) (A : Set α)
    (hm : ∀ B ∈ Z, A ∪ B ∈ D) :
    (Z.image ((fun C : Set α => R.filter fun z => z ∈ C))).card
      ≤ D.card * (Z.image ((fun C : Set α => (R.filter fun z => z ∈ A).filter fun z => z ∈ C))).card := by
  let Q := (R.filter fun z => z ∈ A)
  let K := D ×ˢ Z.image ((fun C : Set α => Q.filter fun z => z ∈ C))
  let f := fun p : Set α × Finset α => ((R.filter fun z => z ∈ p.1) \ Q) ∪ p.2
  have sub : Z.image ((fun C : Set α => R.filter fun z => z ∈ C)) ⊆ K.image f := by
    intro C hc
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨(A ∪ B,(Q.filter fun z => z ∈ B)),mem_product.mpr ⟨hm B hb,
      mem_image.mpr ⟨B,hb,rfl⟩⟩,?_⟩
    ext z
    simp only [f,Q,mem_union,mem_sdiff,mem_filter,Set.mem_union]
    tauto
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_product _ _)))

lemma greedy {X Y D : Finset (Set α)}
    (cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D) (hpos : 1 ≤ D.card)
    (l k : ℕ) (R : Finset α) (hk : R.card < (k+1)*(l+1)) :
    ∃ S ⊆ R, (∀ A ∈ X, S.card ≤ (S.filter fun z => z ∈ A).card + l) ∧
      ∀ Z ⊆ Y, (Z.image ((fun C : Set α => R.filter fun z => z ∈ C))).card ≤ D.card^k * (Z.image ((fun C : Set α => S.filter fun z => z ∈ C))).card := by
  induction k generalizing R with
  | zero =>
    refine ⟨R,Subset.refl _,fun A _ => ?_,fun Z _ => by simp⟩
    rw [zero_add,one_mul] at hk
    omega
  | succ k ih =>
    by_cases h : ∀ A ∈ X, R.card ≤ (R.filter fun z => z ∈ A).card + l
    · refine ⟨R,Subset.refl _,h,fun Z _ => Nat.le_mul_of_pos_left _
        (pow_pos hpos _)⟩
    push Not at h
    obtain ⟨A,ha,hl⟩ := h
    rw [add_mul (k+1) 1,one_mul] at hk
    obtain ⟨S,hs,miss,small⟩ := ih (R.filter fun z => z ∈ A) (by omega)
    refine ⟨S,hs.trans (filter_subset _ _),miss,?_⟩
    intro Z hz
    rw [pow_succ',mul_assoc]
    exact (recover R Z D A (fun B hb => cross A ha B (hz hb))).trans
      (Nat.mul_le_mul_left _ (small Z hz))

lemma sparse (S : Finset α) (l : ℕ) :
    (S.powerset.filter fun A => A.card ≤ l).card ≤ (S.card+1)^l := by
  induction l with
  | zero =>
    have sub : (S.powerset.filter fun A => A.card ≤ 0) ⊆ {∅} := by
      intro A ha
      exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp ha).2))
    simpa using card_le_card sub
  | succ l ih =>
    let L := S.powerset.filter fun A => A.card ≤ l
    let f := fun p : α × Finset α => insert p.1 p.2
    have sub : (S.powerset.filter fun A => A.card ≤ l+1) ⊆ (S ×ˢ L).image f ∪ L := by
      intro A ha
      obtain ⟨hp,hl⟩ := mem_filter.mp ha
      by_cases h : A.card ≤ l
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
      obtain ⟨a,he⟩ := card_pos.mp (show 0 < A.card by omega)
      have h1 : A.erase a ⊆ S := (erase_subset a A).trans (mem_powerset.mp hp)
      have h2 : (A.erase a).card ≤ l := by rw [card_erase_of_mem he]; omega
      exact mem_union_left _ (mem_image.mpr ⟨(a,A.erase a),mem_product.mpr
        ⟨mem_powerset.mp hp he,mem_filter.mpr ⟨mem_powerset.mpr h1,h2⟩⟩,insert_erase he⟩)
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_right card_image_le L.card).trans
    rw [card_product,pow_succ',← Nat.succ_mul]
    exact Nat.mul_le_mul_left _ ih

lemma small_count {S : Finset α} {X Y : Finset (Set α)} {m s l : ℕ}
    (hx : X.card = s) (hy : Y.card = s)
    (hbudget : (∑ A ∈ X, (S.filter fun z => z ∈ A).card) + (∑ A ∈ Y, (S.filter fun z => z ∈ A).card) ≤ S.card*(m+s))
    (covering : ∀ A ∈ X, S.card ≤ (S.filter fun z => z ∈ A).card+l) :
    s ≤ (l+1)*(Y.filter fun B => (S.filter fun z => z ∈ B).card ≤ l).card + m*S.card := by
  have lower : X.card*S.card ≤ (∑ A ∈ X, (S.filter fun z => z ∈ A).card) + X.card*l := by
    have h := sum_le_sum (s:=X) covering
    simpa [sum_add_distrib] using h
  have upper : Y.card*(l+1) ≤ (∑ A ∈ Y, (S.filter fun z => z ∈ A).card) + (l+1)*(Y.filter fun B => (S.filter fun z => z ∈ B).card ≤ l).card := by
    rw [card_filter,Finset.mul_sum,← sum_add_distrib]
    have e : Y.card*(l+1) = ∑ _ ∈ Y, (l+1) := by simp
    rw [e]
    apply sum_le_sum
    intro B _
    split <;> simp
    omega
  rw [hx] at lower
  rw [hy] at upper
  nlinarith only [lower,upper,hbudget]

lemma subexponential {X Y D : Finset (Set α)} {m s : ℕ} {R : Finset α}
    (hx : X.card = s) (hy : Y.card = s) (hd : D.card = m) (hr : R.card < m)
    (cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (inj : Set.InjOn ((fun C : Set α => R.filter fun z => z ∈ C)) ↑Y)
    (budget : ∀ S ⊆ R, (∑ A ∈ X, (S.filter fun z => z ∈ A).card) + (∑ A ∈ Y, (S.filter fun z => z ∈ A).card) ≤ S.card*(m+s))
    (l k : ℕ) (h : R.card < (k+1)*(l+1)) :
    s ≤ (l+1)*m^(k+l) + m*R.card := by
  obtain ⟨S,hs,cov,code⟩ := greedy cross (by omega) l k R h
  let Z := Y.filter fun B => (S.filter fun z => z ∈ B).card ≤ l
  have b : Z ⊆ Y := filter_subset _ _
  have sub : Z.image ((fun C : Set α => S.filter fun z => z ∈ C)) ⊆ (S.powerset.filter fun A => A.card ≤ l) := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),(mem_filter.mp hb).2⟩
  have hs' := card_le_card hs
  have bd : (Z.image ((fun C : Set α => S.filter fun z => z ∈ C))).card ≤ m^l :=
    (card_le_card sub).trans ((sparse S l).trans (Nat.pow_le_pow_left (by omega) _))
  have hcode := code Z b
  rw [card_image_of_injOn (inj.mono (show (↑Z : Set (Set α)) ⊆ ↑Y from b)),hd] at hcode
  rw [pow_add]
  exact (small_count hx hy (budget S hs) cov).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (hcode.trans (Nat.mul_le_mul_left _ bd)))
    (Nat.mul_le_mul_left _ hs'))

lemma one_mask {G D : Finset (Set α)} {R : Finset α} {W : α → Set α}
    (hd : ∀ z ∈ R, W z ∈ D ∧ z ∉ W z) (hi : Set.InjOn W ↑R)
    (inj : Set.InjOn ((fun C : Set α => R.filter fun z => z ∈ C)) ↑G) (A : Set α) (cross : ∀ B ∈ G, A ∪ B ∈ D) :
    G.card ≤ (D.card-(R.filter fun z => z ∈ A).card)*2^(R.filter fun z => z ∈ A).card := by
  let S := (R.filter fun z => z ∈ A)
  let U := D.filter fun C => S ⊆ (R.filter fun z => z ∈ C)
  have h (B : Set α) (hb : B ∈ G) : A ∪ B ∈ U := by
    apply mem_filter.mpr
    rw [tr_union]
    exact ⟨cross B hb,subset_union_left⟩
  have cap := capacity hd hi S (filter_subset _ _)
  have sub : G.image ((fun C : Set α => S.filter fun z => z ∈ C)) ⊆ S.powerset := by
    intro V hv
    obtain ⟨B,_,rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (filter_subset _ _)
  have recov := recover R G U A h
  rw [card_image_of_injOn inj] at recov
  apply recov.trans
  apply Nat.mul_le_mul
  · change U.card ≤ D.card-S.card
    change S.card+U.card ≤ D.card at cap
    omega
  · simpa only [card_powerset] using card_le_card sub

lemma incidence {R : Finset α} {W : α → Set α}
    (pair : ∀ z ∈ R, ∀ w ∈ R, z ≠ w → z ∈ W w ∨ w ∈ W z) :
    R.card*R.card ≤ R.card + 2*∑ z ∈ R, (R.filter fun i => i ∈ W z).card := by
  let f := fun z w : α => if z ∈ W w then (1:ℕ) else 0
  have e (w : α) : ((R.filter fun z => z ∈ (W w))).card = ∑ z ∈ R, f z w := by
    rw [card_filter]
  have h : (∑ z ∈ R, ∑ _ ∈ R, (1:ℕ)) ≤
      ∑ z ∈ R, ∑ w ∈ R, ((if z = w then (1:ℕ) else 0) + f z w + f w z) := by
    apply sum_le_sum; intro z hz
    apply sum_le_sum; intro w hw
    by_cases h : z = w
    · simp [h]; omega
    · rcases pair z hz w hw h with hu | hu <;> simp [f,h,hu]
  have s : (∑ z ∈ R, ∑ w ∈ R, f z w) = ∑ z ∈ R, (R.filter fun i => i ∈ W z).card := by
    rw [sum_comm]
    exact sum_congr rfl (fun z _ => (e z).symm)
  simp only [sum_add_distrib,← e] at h
  rw [s] at h
  simpa [two_mul,add_assoc] using h

lemma staircase {R : Finset α} {D : Finset (Set α)} {W : α → Set α}
    (hd : ∀ z ∈ R, W z ∈ D ∧ z ∉ W z) (hi : Set.InjOn W ↑R)
    (pair : ∀ z ∈ R, ∀ w ∈ R, z ≠ w → z ∈ W w ∨ w ∈ W z)
    {T : Set α} (ht : T ∈ D) (hall : (R.filter fun z => z ∈ T) = R)
    (hne : ∀ U ∈ D, 1 ≤ (R.filter fun z => z ∈ U).card) :
    R.card < D.card ∧ R.card*R.card + 2*D.card ≤ 2*(∑ A ∈ D, (R.filter fun z => z ∈ A).card) + R.card + 2 := by
  let L := R.image W
  have hr : T ∉ L := by
    intro h
    obtain ⟨z,hz,e⟩ := mem_image.mp h
    have := (mem_filter.mp (show z ∈ (R.filter fun z => z ∈ T) by rw [hall]; exact hz)).2
    exact (hd z hz).2 (e.symm ▸ this)
  have u : insert T L ⊆ D := by
    apply insert_subset_iff.mpr
    refine ⟨ht,?_⟩
    intro U hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (hd z hz).1
  have c : (insert T L).card = R.card+1 := by
    rw [card_insert_of_notMem hr]
    exact congrArg Nat.succ (card_image_of_injOn hi)
  have hc := card_le_card u
  rw [c] at hc
  refine ⟨hc,?_⟩
  have m : (∑ A ∈ (D \ insert T L), (R.filter fun z => z ∈ A).card) + (∑ A ∈ (insert T L), (R.filter fun z => z ∈ A).card) =
      (∑ A ∈ D, (R.filter fun z => z ∈ A).card) :=
    sum_sdiff u
  have l : (D \ insert T L).card ≤ (∑ A ∈ (D \ insert T L), (R.filter fun z => z ∈ A).card) := by
    have := sum_le_sum (s:=D \ insert T L) (fun A h => hne A (mem_sdiff.mp h).1)
    simpa using this
  rw [card_sdiff_of_subset u,c] at l
  have g : (∑ A ∈ (insert T L), (R.filter fun z => z ∈ A).card) = R.card + ∑ z ∈ R, (R.filter fun i => i ∈ W z).card := by
    rw [sum_insert hr,hall]
    unfold L
    rw [sum_image hi]
  rw [g] at m
  have h := incidence pair
  omega

lemma top_trace {D : Finset (Set α)} {R : Finset α} (hc : (∀ A ∈ D, ∀ B ∈ D, A ∪ B ∈ D))
    (hn : D.Nonempty) (hmin : ∀ z ∈ R, ¬ (∀ A ∈ D, ∀ B ∈ D, ((R.erase z).filter fun z => z ∈ A) = ((R.erase z).filter fun z => z ∈ B) → A = B))
    (hs : (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B)) : ∃ T ∈ D, (R.filter fun z => z ∈ T) = R := by
  obtain ⟨T,ht,h⟩ := exists_max_image D (fun A => (R.filter fun z => z ∈ A).card) hn
  refine ⟨T,ht,Subset.antisymm (filter_subset _ _) ?_⟩
  intro z hz
  obtain ⟨W,_,_,_,V,hv,e⟩ := private_edge hc hs hz (hmin z hz)
  have q : (R.filter fun z => z ∈ T) ∪ (R.filter fun z => z ∈ V) = (R.filter fun z => z ∈ T) := by
    apply Eq.symm
    apply eq_of_subset_of_card_le subset_union_left
    rw [← tr_union]
    exact h _ (hc T ht V hv)
  exact (union_eq_left.mp q) (show z ∈ (R.filter fun z => z ∈ V) by rw [e]; exact mem_insert_self _ _)

lemma mass (S : Finset α) (G : Finset (Set α)) (l : ℕ)
    (h : ∀ A ∈ G, l ≤ (S.filter fun z => z ∈ A).card) : G.card*l ≤ (∑ A ∈ G, (S.filter fun z => z ∈ A).card) := by
  simpa using (sum_le_sum h : (∑ _ ∈ G, l) ≤ (∑ A ∈ G, (S.filter fun z => z ∈ A).card))

lemma neither_weight {S : Finset α} {N : Finset (Set α)}
    (inj : Set.InjOn ((fun C : Set α => S.filter fun z => z ∈ C)) ↑N)
    (h : ∀ A ∈ N, (S.filter fun z => z ∈ A).Nonempty → 3 ≤ (S.filter fun z => z ∈ A).card) :
    (N.card-1)*3 ≤ (∑ A ∈ N, (S.filter fun z => z ∈ A).card) := by
  let L := N.filter fun A => (S.filter fun z => z ∈ A).Nonempty
  have he : (N \ L).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    have e (C : Set α) (hc : C ∈ N \ L) : (S.filter fun z => z ∈ C) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      exact fun hn => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hn⟩)
    exact inj (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ((e A ha).trans (e B hb).symm)
  have sub : L ⊆ N := filter_subset _ _
  rw [card_sdiff_of_subset sub] at he
  have hl := mass S L 3 (fun A ha => h A (sub ha) (mem_filter.mp ha).2)
  have := (show (∑ A ∈ (N \ L), (S.filter fun z => z ∈ A).card) + (∑ A ∈ L, (S.filter fun z => z ∈ A).card) =
      (∑ A ∈ N, (S.filter fun z => z ∈ A).card) from sum_sdiff sub)
  omega

lemma budget {x y : α} {N X Y D F : Finset (Set α)} {k : ℕ}
    (hn : ∀ A, A ∈ N ↔ A ∈ F ∧ x ∉ A ∧ y ∉ A)
    (hx : ∀ A, A ∈ X ↔ A ∈ F ∧ x ∈ A ∧ y ∉ A)
    (hy : ∀ A, A ∈ Y ↔ A ∈ F ∧ x ∉ A ∧ y ∈ A)
    (hd : ∀ A, A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hr : ∀ z, (F.filter fun A => z ∈ A).card ≤ k) (S : Finset α) :
    (∑ A ∈ N, (S.filter fun z => z ∈ A).card) + (∑ A ∈ X, (S.filter fun z => z ∈ A).card) +
      (∑ A ∈ Y, (S.filter fun z => z ∈ A).card) + (∑ A ∈ D, (S.filter fun z => z ∈ A).card) ≤ S.card*k := by
  rw [transpose,transpose,transpose,transpose,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  have e : S.card*k = ∑ _ ∈ S, k := by simp
  rw [e]
  apply sum_le_sum
  intro z _
  let f := fun G : Finset (Set α) => G.filter fun A => z ∈ A
  have cnt := four_count (x:=x) (y:=y) (N:=f N) (X:=f X) (Y:=f Y) (D:=f D) (F:=f F)
    (by intro A; simp only [f,mem_filter,hn]; tauto)
    (by intro A; simp only [f,mem_filter,hx]; tauto)
    (by intro A; simp only [f,mem_filter,hy]; tauto)
    (by intro A; simp only [f,mem_filter,hd]; tauto)
  exact cnt.1.ge.trans (hr z)

lemma two_outside {x y : α} {F : Finset (Set α)} {R : Finset α}
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))
    (hs : (∀ A ∈ F, ∀ B ∈ F, ((insert x (insert y R)).filter fun z => z ∈ A) = ((insert x (insert y R)).filter fun z => z ∈ B) → A = B))
    (hr : ∀ z, 2*(F.filter fun A => z ∈ A).card < F.card)
    {A : Set α} (ha : A ∈ F)
    (he : (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)) :
    2 ≤ (R.filter fun z => z ∈ A).card := by
  have hn : (((insert x (insert y R)).filter fun z => z ∈ A)).Nonempty := by
    rcases he with h|h
    · exact ⟨x,mem_filter.mpr ⟨by simp,h.1⟩⟩
    · exact ⟨y,mem_filter.mpr ⟨by simp,h.2⟩⟩
  have low := min_support hc hs hr ha hn
  rcases he with h|h
  · simp [filter_insert,h.1,h.2] at low
    have := card_insert_le x (R.filter fun z => z ∈ A)
    omega
  · simp [filter_insert,h.1,h.2] at low
    have := card_insert_le y (R.filter fun z => z ∈ A)
    omega

lemma min_dimension {a d m s : ℕ} (hm : 5 ≤ m) (hs : m < s) (ha : 2 ≤ a)
    (h : 4*s*a + d*d + 8*m ≤ 2*d*(m+s) + d + 2) : 5 ≤ d := by
  by_contra! he
  have h' : 8*s ≤ 4*s*a := by nlinarith
  interval_cases d <;> norm_num at h <;> omega

lemma weight_conditions {N X Y D : Finset (Set α)} {R : Finset α}
    {m s : ℕ} (hm : 5 ≤ m) (hs : m < s)
    (nx : X.card = s) (ny : Y.card = s) (nd : D.card = m)
    (cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (ix : Set.InjOn ((fun C : Set α => R.filter fun z => z ∈ C)) ↑X) (iy : Set.InjOn ((fun C : Set α => R.filter fun z => z ∈ C)) ↑Y)
    (hmin : ∀ A ∈ X ∪ Y, 2 ≤ (R.filter fun z => z ∈ A).card)
    (bn : 3*m ≤ (∑ A ∈ N, (R.filter fun z => z ∈ A).card))
    (bd : R.card < m ∧ R.card*R.card + 2*m ≤ 2*(∑ A ∈ D, (R.filter fun z => z ∈ A).card) + R.card + 2)
    (hb : ∀ S ⊆ R, (∑ A ∈ N, (S.filter fun z => z ∈ A).card) + (∑ A ∈ X, (S.filter fun z => z ∈ A).card) +
      (∑ A ∈ Y, (S.filter fun z => z ∈ A).card) + (∑ A ∈ D, (S.filter fun z => z ∈ A).card) ≤ S.card*(m+s))
    {W : α → Set α} (hw : ∀ z ∈ R, W z ∈ D ∧ z ∉ W z) (hi : Set.InjOn W ↑R) :
    ∃ a : ℕ, (∃ A ∈ X ∪ Y, (R.filter fun z => z ∈ A).card = a) ∧
      (∀ A ∈ X ∪ Y, a ≤ (R.filter fun z => z ∈ A).card) ∧
      (let d := R.card
       5 ≤ d ∧ d < m ∧ 2 ≤ a ∧ a ≤ d ∧
       s ≤ (m-a)*2^a ∧ 4*s*a + d*d + 8*m ≤ 2*d*(m+s) + d + 2 ∧
       ∀ l k : ℕ, d < (k+1)*(l+1) → s ≤ (l+1)*m^(k+l) + m*d) := by
  have hne : (X ∪ Y).Nonempty :=
    (card_pos.mp (show 0 < X.card by omega)).mono subset_union_left
  obtain ⟨A,hA,ha⟩ := exists_min_image (X ∪ Y) (fun B => (R.filter fun z => z ∈ B).card) hne
  let a := (R.filter fun z => z ∈ A).card
  have h2 : 2 ≤ a := hmin A hA
  have low : 4*s*a + R.card*R.card + 8*m ≤ 2*R.card*(m+s) + R.card + 2 := by
    have wx := mass R X a (fun B h => ha B (mem_union_left _ h))
    have wy := mass R Y a (fun B h => ha B (mem_union_right _ h))
    rw [nx] at wx
    rw [ny] at wy
    nlinarith only [wx,wy,bn,bd.2,hb R (Subset.refl _)]
  refine ⟨a,⟨A,hA,rfl⟩,ha,min_dimension hm hs h2 low,bd.1,h2,
    card_le_card (filter_subset _ _),?_,low,?_⟩
  · rcases mem_union.mp hA with h|h
    · have e := one_mask hw hi iy A (cross A h)
      rwa [ny,nd] at e
    · have e := one_mask hw hi ix A (fun B hB => by rw [Set.union_comm]; exact cross B hB A h)
      rwa [nx,nd] at e
  · apply subexponential nx ny nd bd.1 cross iy
    intro S hS
    have := hb S hS
    omega

set_option maxHeartbeats 1600000 in
lemma obstruction {x y : α} {N X Y D F : Finset (Set α)} {m s : ℕ}
    (hn : ∀ A, A ∈ N ↔ A ∈ F ∧ x ∉ A ∧ y ∉ A)
    (hx : ∀ A, A ∈ X ↔ A ∈ F ∧ x ∈ A ∧ y ∉ A)
    (hy : ∀ A, A ∈ Y ↔ A ∈ F ∧ x ∉ A ∧ y ∈ A)
    (hd : ∀ A, A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)) (hm : 5 ≤ m) (hs : m < s)
    (nn : N.card = m+1) (nx : X.card = s) (ny : Y.card = s) (nd : D.card = m)
    (hr : ∀ z, (F.filter fun A => z ∈ A).card ≤ m+s) :
    ∃ R : Finset α, x ∉ R ∧ y ∉ R ∧ (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B) ∧
      (∀ A ∈ F, ∀ B ∈ F, ((insert x (insert y R)).filter fun z => z ∈ A) = ((insert x (insert y R)).filter fun z => z ∈ B) → A = B) ∧
      (∀ z ∈ R, ∃ U ∈ D, ∃ V ∈ D, z ∉ U ∧ (R.filter fun z => z ∈ V) = insert z (R.filter fun z => z ∈ U)) ∧
      (∀ A ∈ N, (R.filter fun z => z ∈ A).Nonempty → 3 ≤ (R.filter fun z => z ∈ A).card) ∧
      (∀ A ∈ D, 1 ≤ (R.filter fun z => z ∈ A).card) ∧
      ∃ a : ℕ, (∃ A ∈ X ∪ Y, (R.filter fun z => z ∈ A).card = a) ∧
        (∀ A ∈ X ∪ Y, a ≤ (R.filter fun z => z ∈ A).card) ∧
        (let d := R.card
         5 ≤ d ∧ d < m ∧ 2 ≤ a ∧ a ≤ d ∧
         s ≤ (m-a)*2^a ∧ 4*s*a + d*d + 8*m ≤ 2*d*(m+s) + d + 2 ∧
         ∀ l k : ℕ, d < (k+1)*(l+1) → s ≤ (l+1)*m^(k+l) + m*d) := by
  have cnt := four_count hn hx hy hd
  have rare (z : α) : 2*(F.filter fun A => z ∈ A).card < F.card := by
    have := hr z; omega
  have dc : (∀ A ∈ D, ∀ B ∈ D, A ∪ B ∈ D) := by
    intro A ha B hb
    obtain ⟨fa,xa,ya⟩ := (hd A).mp ha
    exact (hd _).mpr ⟨hc A fa B ((hd B).mp hb).1,Or.inl xa,Or.inl ya⟩
  obtain ⟨R,xr,yr,sep,hmin⟩ := choose_coordinates D x y (fun U h => ((hd U).mp h).2)
  have sf := separating_trace hc hd sep (fun z => by have := hr z; omega)
    (fun z => by have := hr z; omega)
  have npos (A : Set α) (h : A ∈ N) (ha : (R.filter fun z => z ∈ A).Nonempty) : 3 ≤ (R.filter fun z => z ∈ A).card := by
    obtain ⟨fa,xa,ya⟩ := (hn A).mp h
    have e : ((insert x (insert y R)).filter fun z => z ∈ A) = (R.filter fun z => z ∈ A) := by simp [filter_insert,xa,ya]
    have ht := min_support hc sf rare fa (e.symm ▸ ha)
    rwa [e] at ht
  have dpos (A : Set α) (h : A ∈ D) : 1 ≤ (R.filter fun z => z ∈ A).card := by
    obtain ⟨fa,xa,ya⟩ := (hd A).mp h
    have e : ((insert x (insert y R)).filter fun z => z ∈ A) = insert x (insert y (R.filter fun z => z ∈ A)) := by
      simp [filter_insert,xa,ya]
    have ht := min_support hc sf rare fa ⟨x,mem_filter.mpr ⟨by simp,xa⟩⟩
    rw [e] at ht
    have := card_insert_le x (insert y (R.filter fun z => z ∈ A))
    have := card_insert_le y (R.filter fun z => z ∈ A)
    omega
  refine ⟨R,xr,yr,sep,sf,?_,npos,dpos,?_⟩
  · intro z hz
    obtain ⟨U,hU,zu,_,V,hV,e⟩ := private_edge dc sep hz (hmin z hz)
    exact ⟨U,hU,V,hV,zu,e⟩
  have ix := trace_inj (G:=X) sf (fun A h => ((hx A).mp h).1)
    (fun A ha B hb => by simp only [hx] at ha hb; tauto)
  have iy := trace_inj (G:=Y) sf (fun A h => ((hy A).mp h).1)
    (fun A ha B hb => by simp only [hy] at ha hb; tauto)
  have ino := trace_inj (G:=N) sf (fun A h => ((hn A).mp h).1)
    (fun A ha B hb => by simp only [hn] at ha hb; tauto)
  obtain ⟨W,hw,hi,hp⟩ := witnesses dc sep hmin
  obtain ⟨T,ht,full⟩ := top_trace dc (card_pos.mp (by omega)) hmin sep
  have b := staircase hw hi hp ht full dpos
  rw [nd] at b
  have nlow := neither_weight ino npos
  rw [nn] at nlow
  refine weight_conditions hm hs nx ny nd ?_ ix iy ?_ (by omega) b
    (fun S _ => budget hn hx hy hd hr S) hw hi
  · intro A ha B hb
    obtain ⟨fa,xa,_⟩ := (hx A).mp ha
    obtain ⟨fb,_,yb⟩ := (hy B).mp hb
    exact (hd _).mpr ⟨hc _ fa _ fb,Or.inl xa,Or.inr yb⟩
  · intro A ha
    rcases mem_union.mp ha with h|h
    · exact two_outside hc sf rare ((hx A).mp h).1 (Or.inl ((hx A).mp h).2)
    · exact two_outside hc sf rare ((hy A).mp h).1 (Or.inr ((hy A).mp h).2)

/- Pair shadows and frequency estimates in five coordinates. -/
lemma largest {G : Finset (Finset α)} (uc : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)) (hn : G.Nonempty) :
    ∃ T ∈ G, ∀ A ∈ G, A ⊆ T := by
  obtain ⟨T,ht,h⟩ := G.exists_max_image Finset.card hn
  refine ⟨T,ht,?_⟩
  intro A ha
  exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left (h _ (uc T ht A ha))).symm

lemma layer_le {G : Finset (Finset α)} {T : Finset α}
    (h : ∀ A ∈ G, A ⊆ T) (k : ℕ) : (G.filter fun A => A.card = k).card ≤ T.card.choose k := by
  rw [← card_powersetCard]
  apply card_le_card
  intro A ha
  obtain ⟨ha,hk⟩ := mem_filter.mp ha
  exact mem_powersetCard.mpr ⟨h A ha,hk⟩

lemma omitting {G : Finset (Finset α)} {T : Finset α} (uc : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G))
    (h : ∀ A ∈ G, A ⊆ T) (ht : 2 ≤ T.card) {z : α} (hz : z ∈ T) :
    ((G.filter fun A => A.card = 2).filter fun A => z ∉ A).card ≤
      (T.card-2).choose 2 + (T.card-2)*(if T.erase z ∈ G then 1 else 0) := by
  let H := G.filter fun A => z ∉ A
  have hh : ∀ A ∈ H, A ⊆ T.erase z := by
    intro A ha w hw
    obtain ⟨ha,za⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨fun e => za (e ▸ hw),h A ha hw⟩
  have e : ((G.filter fun A => A.card = 2).filter fun A => z ∉ A) = (H.filter fun A => A.card = 2) := by
    ext; simp only [H,mem_filter]; tauto
  rw [e]
  split
  · have := layer_le hh 2
    rw [card_erase_of_mem hz] at this
    have he : T.card-1 = (T.card-2)+1 := by omega
    rw [he,Nat.choose_succ_succ] at this
    simpa [add_comm] using this
  · next hn =>
    by_cases e : H.Nonempty
    · have uc' : (∀ A ∈ H, ∀ B ∈ H, A ∪ B ∈ H) := by
        intro A ha B hb
        obtain ⟨ha,za⟩ := mem_filter.mp ha
        obtain ⟨hb,zb⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨uc A ha B hb,by simp [za,zb]⟩
      obtain ⟨U,hu,hU⟩ := largest uc' e
      have lt : U.card < (T.erase z).card := by
        by_contra! hle
        exact hn ((eq_of_subset_of_card_le (hh U hu) hle) ▸ (mem_filter.mp hu).1)
      rw [card_erase_of_mem hz] at lt
      simp
      exact (layer_le hU 2).trans (Nat.choose_le_choose _ (by omega))
    · simp [not_nonempty_iff_eq_empty.mp e]

lemma shadow {G : Finset (Finset α)} {T : Finset α} (uc : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G))
    (h : ∀ A ∈ G, A ⊆ T) (ht : 2 ≤ T.card) :
    (G.filter fun A => A.card = 2).card * (T.card-2) ≤
      T.card*(T.card-2).choose 2 + (T.card-2)*((G.filter fun A => A.card = (T.card-1))).card := by
  let L := T.filter fun z => T.erase z ∈ G
  have he : L.card ≤ ((G.filter fun A => A.card = (T.card-1))).card := by
    apply card_le_card_of_injOn T.erase
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h2,card_erase_of_mem h1⟩
    exact (erase_injOn T).mono (show (↑L : Set α) ⊆ ↑T from filter_subset _ _)
  have eq : (G.filter fun A => A.card = 2).card * (T.card-2) =
      ∑ z ∈ T, ((G.filter fun A => A.card = 2).filter fun A => z ∉ A).card := by
    conv_rhs => simp only [card_filter]
    rw [sum_comm]
    have b : (G.filter fun A => A.card = 2).card * (T.card-2) = ∑ _ ∈ (G.filter fun A => A.card = 2), (T.card-2) := by simp
    rw [b]
    apply sum_congr rfl
    intro A ha
    obtain ⟨ga,ka⟩ := mem_filter.mp ha
    rw [← card_filter]
    have : T.filter (fun z => z ∉ A) = T \ A := by ext; simp
    rw [this,card_sdiff_of_subset (h A ga),ka]
  rw [eq]
  apply (sum_le_sum (s:=T) (fun z hz => omitting uc h ht hz)).trans
  rw [sum_add_distrib,← Finset.mul_sum,← card_filter]
  simpa only [sum_const,smul_eq_mul] using Nat.add_le_add_left (Nat.mul_le_mul_left (T.card-2) he)
    (T.card*(T.card-2).choose 2)

lemma top_size {G : Finset (Finset α)} {T : Finset α}
    (h : ∀ A ∈ G, A ⊆ T) (hg : 7 ≤ G.card) (h2 : ∀ A ∈ G, 2 ≤ A.card) : 4 ≤ T.card := by
  by_contra! hlt
  have sub : G ⊆ (G.filter fun A => A.card = 2) ∪ (G.filter fun A => A.card = 3) := by
    intro A ha
    have : A.card = 2 ∨ A.card = 3 := by
      have := h2 A ha
      have := card_le_card (h A ha)
      omega
    simp only [mem_union,mem_filter,ha,true_and]
    exact this
  have e (k : ℕ) : (G.filter fun A => A.card = k).card ≤ Nat.choose 3 k :=
    (layer_le h k).trans (Nat.choose_le_choose _ (by omega))
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (e 2) (e 3)))
  have : Nat.choose 3 2 + Nat.choose 3 3 = 4 := by decide
  omega

lemma top_layer {G : Finset (Finset α)} {T : Finset α} (ht : T ∈ G)
    (h : ∀ A ∈ G, A ⊆ T) : (G.filter fun A => A.card = T.card).card = 1 := by
  apply card_eq_one.mpr
  use T
  ext A
  simp only [mem_filter,mem_singleton]
  exact ⟨fun ⟨ha,e⟩ => eq_of_subset_of_card_le (h A ha) e.ge,
    by rintro rfl; exact ⟨ht,rfl⟩⟩

lemma lower_four {G : Finset (Finset α)} {T : Finset α}
    (uc : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)) (h : ∀ A ∈ G, A ⊆ T) (ht : T ∈ G)
    (h2 : ∀ A ∈ G, 2 ≤ A.card) (e : T.card = 4) :
    5*G.card+1 ≤ 2*(∑ A ∈ G, A.card) := by
  have sh := shadow uc h (by omega)
  have tl := top_layer ht h
  rw [e] at tl sh
  norm_num [Nat.choose] at sh
  have eq : (G.filter fun A => A.card = 2).card + (G.filter fun A => A.card = 3).card + (G.filter fun A => A.card = 4).card = G.card := by
    simp only [card_filter,← sum_add_distrib]
    conv_rhs => rw [show G.card = ∑ _ ∈ G, (1:ℕ) by simp]
    apply sum_congr rfl
    intro A ha
    have lo := h2 A ha
    have hi := card_le_card (h A ha)
    have : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    rcases this with h|h|h <;> simp [h]
  have lo : 3*G.card + (G.filter fun A => A.card = 4).card ≤ (∑ A ∈ G, A.card) + (G.filter fun A => A.card = 2).card := by
    have b : 3*G.card = ∑ _ ∈ G, (3:ℕ) := by simp [mul_comm]
    rw [b,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have := h2 A ha
    split_ifs <;> omega
  omega

lemma exclusive_five {G : Finset (Finset α)} {R : Finset α}
    (hr : R.card = 5) (uc : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)) (bound : ∀ A ∈ G, A ⊆ R) (hg : 7 ≤ G.card)
    (h2 : ∀ A ∈ G, 2 ≤ A.card) : 5*G.card+1 ≤ 2*(∑ A ∈ G, A.card) := by
  obtain ⟨T,ht,h⟩ := largest uc (card_pos.mp (by omega))
  have low := top_size h hg h2
  have high := card_le_card (bound T ht)
  rcases show T.card = 4 ∨ T.card = 5 by omega with e|e
  · exact lower_four uc h ht h2 e
  have sh := shadow uc h (by omega)
  have tl := top_layer ht h
  rw [e] at tl sh
  norm_num [Nat.choose] at sh
  have lo : 3*G.card + (G.filter fun A => A.card = 4).card + 2*(G.filter fun A => A.card = 5).card ≤
      (∑ A ∈ G, A.card) + (G.filter fun A => A.card = 2).card := by
    have b : 3*G.card = ∑ _ ∈ G, (3:ℕ) := by simp [mul_comm]
    rw [b]
    simp only [card_filter,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have := h2 A ha
    split_ifs <;> omega
  omega

lemma neither_five {G : Finset (Finset α)} {R : Finset α}
    (hr : R.card = 5) (uc : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)) (bound : ∀ A ∈ G, A ⊆ R) (hg : G.Nonempty)
    (h3 : ∀ A ∈ G, A.Nonempty → 3 ≤ A.card) :
    4*G.card ≤ (∑ A ∈ G, A.card) + 13 := by
  obtain ⟨T,ht,h⟩ := largest uc hg
  have lo : 4*G.card + (G.filter fun A => A.card = 5).card ≤
      (∑ A ∈ G, A.card) + (G.filter fun A => A.card = 3).card + 4*(G.filter fun A => A.card = 0).card := by
    have b : 4*G.card = ∑ _ ∈ G, (4:ℕ) := by simp [mul_comm]
    rw [b]
    simp only [card_filter,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have he : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases h' : A.Nonempty
      · exact Or.inr (h3 A ha h')
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h'))
    split_ifs <;> omega
  have hz := layer_le h 0
  simp only [Nat.choose_zero_right] at hz
  have hi := card_le_card (bound T ht)
  by_cases e : T.card = 5
  · have tl := top_layer ht h
    have hl := layer_le h 3
    rw [e] at tl hl
    have : Nat.choose 5 3 = 10 := by decide
    omega
  · have hl := (layer_le h 3).trans (Nat.choose_le_choose 3 (show T.card ≤ 4 by omega))
    have : Nat.choose 4 3 = 4 := by decide
    omega

lemma trace_closed {G : Finset (Set α)} (h : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)) (S : Finset α) :
    (∀ A ∈ (G.image ((fun C : Set α => S.filter fun z => z ∈ C))),
      ∀ B ∈ (G.image ((fun C : Set α => S.filter fun z => z ∈ C))),
      A ∪ B ∈ (G.image ((fun C : Set α => S.filter fun z => z ∈ C)))) := by
  intro A ha B hb
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨U ∪ V,h U hu V hv,tr_union S U V⟩

lemma trace_bound (S : Finset α) (G : Finset (Set α)) :
    ∀ A ∈ G.image ((fun C : Set α => S.filter fun z => z ∈ C)), A ⊆ S := by
  intro A ha
  obtain ⟨U,_,rfl⟩ := mem_image.mp ha
  exact filter_subset _ _

lemma five_weight {R : Finset α} {G : Finset (Set α)}
    (hr : R.card = 5) (hg : 7 ≤ G.card) (inj : Set.InjOn ((fun C : Set α => R.filter fun z => z ∈ C)) ↑G)
    (uc : (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)) (h2 : ∀ A ∈ G, 2 ≤ (R.filter fun z => z ∈ A).card) :
    5*G.card+1 ≤ 2*(∑ A ∈ G, (R.filter fun z => z ∈ A).card) := by
  have hcard := card_image_of_injOn inj
  have low := exclusive_five hr (trace_closed uc R) (trace_bound _ _) (hg.trans hcard.ge)
    (fun A ha => by obtain ⟨B,hb,rfl⟩ := mem_image.mp ha; exact h2 B hb)
  rw [hcard,sum_image inj] at low
  exact low

lemma six_coordinates {x y : α} {N X Y D F : Finset (Set α)} {m s : ℕ} {R : Finset α}
    (hn : ∀ A, A ∈ N ↔ A ∈ F ∧ x ∉ A ∧ y ∉ A)
    (hx : ∀ A, A ∈ X ↔ A ∈ F ∧ x ∈ A ∧ y ∉ A)
    (hy : ∀ A, A ∈ Y ↔ A ∈ F ∧ x ∉ A ∧ y ∈ A)
    (hd : ∀ A, A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)) (hs : m < s)
    (nn : N.card = m+1) (nx : X.card = s) (ny : Y.card = s) (nd : D.card = m)
    (hr : ∀ z, (F.filter fun A => z ∈ A).card ≤ m+s)
    (sep : (∀ A ∈ D, ∀ B ∈ D, (R.filter fun z => z ∈ A) = (R.filter fun z => z ∈ B) → A = B))
    (sf : (∀ A ∈ F, ∀ B ∈ F, ((insert x (insert y R)).filter fun z => z ∈ A) = ((insert x (insert y R)).filter fun z => z ∈ B) → A = B))
    (hmin : ∀ z ∈ R, ∃ U ∈ D, ∃ V ∈ D, z ∉ U ∧ (R.filter fun z => z ∈ V) = insert z (R.filter fun z => z ∈ U))
    (npos : ∀ A ∈ N, (R.filter fun z => z ∈ A).Nonempty → 3 ≤ (R.filter fun z => z ∈ A).card)
    (dpos : ∀ A ∈ D, 1 ≤ (R.filter fun z => z ∈ A).card)
    (h2 : ∀ A ∈ X ∪ Y, 2 ≤ (R.filter fun z => z ∈ A).card)
    (hdim : 5 ≤ R.card) (hless : R.card < m) : 6 ≤ R.card := by
  by_contra! hl
  have he : R.card = 5 := by omega
  have ix := trace_inj (G:=X) sf (fun A h => ((hx A).mp h).1)
    (fun A ha B hb => by simp only [hx] at ha hb; tauto)
  have iy := trace_inj (G:=Y) sf (fun A h => ((hy A).mp h).1)
    (fun A ha B hb => by simp only [hy] at ha hb; tauto)
  have ino := trace_inj (G:=N) sf (fun A h => ((hn A).mp h).1)
    (fun A ha B hb => by simp only [hn] at ha hb; tauto)
  have cn : (∀ A ∈ N, ∀ B ∈ N, A ∪ B ∈ N) := by
    intro A ha B hb
    simp only [hn,Set.mem_union] at ha hb ⊢
    exact ⟨hc _ ha.1 _ hb.1,not_or.mpr ⟨ha.2.1,hb.2.1⟩,not_or.mpr ⟨ha.2.2,hb.2.2⟩⟩
  have cx : (∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X) := by
    intro A ha B hb
    simp only [hx,Set.mem_union] at ha hb ⊢
    exact ⟨hc _ ha.1 _ hb.1,Or.inl ha.2.1,not_or.mpr ⟨ha.2.2,hb.2.2⟩⟩
  have cy : (∀ A ∈ Y, ∀ B ∈ Y, A ∪ B ∈ Y) := by
    intro A ha B hb
    simp only [hy,Set.mem_union] at ha hb ⊢
    exact ⟨hc _ ha.1 _ hb.1,not_or.mpr ⟨ha.2.1,hb.2.1⟩,Or.inl ha.2.2⟩
  have dc : (∀ A ∈ D, ∀ B ∈ D, A ∪ B ∈ D) := by
    intro A ha B hb
    simp only [hd,Set.mem_union] at ha hb ⊢
    exact ⟨hc _ ha.1 _ hb.1,Or.inl ha.2.1,Or.inl ha.2.2⟩
  have min' : ∀ z ∈ R, ¬ (∀ A ∈ D, ∀ B ∈ D, ((R.erase z).filter fun z => z ∈ A) = ((R.erase z).filter fun z => z ∈ B) → A = B) := by
    intro z hz hsep
    obtain ⟨U,hu,V,hv,zu,e⟩ := hmin z hz
    have eq := hsep U hu V hv (by
      ext w
      by_cases hw : w = z
      · simp [hw]
      · have h : w ∈ (R.filter fun z => z ∈ V) ↔ w ∈ (R.filter fun z => z ∈ U) := by rw [e,mem_insert,or_iff_right hw]
        simpa [hw] using h.symm)
    have t : z ∈ (R.filter fun z => z ∈ V) := by rw [e]; exact mem_insert_self _ _
    exact zu (eq.symm ▸ (mem_filter.mp t).2)
  obtain ⟨W,hw,hi,hp⟩ := witnesses dc sep min'
  obtain ⟨T,ht,full⟩ := top_trace dc (card_pos.mp (by omega)) min' sep
  have bd := (staircase hw hi hp ht full dpos).2
  have bx := five_weight he (by omega : 7 ≤ X.card) ix cx (fun A h => h2 A (mem_union_left _ h))
  have by' := five_weight he (by omega : 7 ≤ Y.card) iy cy (fun A h => h2 A (mem_union_right _ h))
  have bne : (N.image ((fun C : Set α => R.filter fun z => z ∈ C))).Nonempty := (card_pos.mp (show 0 < N.card by omega)).image _
  have bn := neither_five he (trace_closed cn R) (trace_bound _ _) bne
    (fun A ha => by obtain ⟨B,hb,rfl⟩ := mem_image.mp ha; exact npos _ hb)
  rw [card_image_of_injOn ino,sum_image ino] at bn
  change 4*N.card ≤ (∑ A ∈ N, (R.filter fun z => z ∈ A).card)+13 at bn
  have b := budget hn hx hy hd hr R
  rw [he] at b bd
  omega

/- Relabel the separating coordinates by consecutive finite indices. -/
lemma decode (R : Finset α) (A : Set α) :
    ((univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ A)).image ((fun i : Fin R.card => (R.equivFin.symm i).val)) = (R.filter fun z => z ∈ A) := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(R.equivFin.symm i).property,(mem_filter.mp hi).2⟩
  · intro h
    obtain ⟨hz,ha⟩ := mem_filter.mp h
    let i := R.equivFin ⟨z,hz⟩
    have e : (R.equivFin.symm i).val = z := by simp [i]
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e.symm ▸ ha⟩,e⟩

lemma point_inj (R : Finset α) : Function.Injective ((fun i : Fin R.card => (R.equivFin.symm i).val)) := by
  intro i j h
  exact R.equivFin.symm.injective (Subtype.ext h)

lemma bits_card (R : Finset α) (A : Set α) :
    ((univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ A)).card = (R.filter fun z => z ∈ A).card := by
  rw [← decode,card_image_of_injective _ (point_inj R)]

lemma encode_inj {R : Finset α} {G : Finset (Set α)} (h : Set.InjOn ((fun C : Set α => R.filter fun z => z ∈ C)) ↑G) :
    Set.InjOn ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C)) ↑G := by
  intro A ha B hb e
  apply h ha hb
  dsimp only at e ⊢
  rw [← decode,← decode,e]

lemma rows_frequency {R : Finset α} {G : Finset (Set α)}
    (h : Set.InjOn ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C)) ↑G) (i : Fin R.card) :
    (((G.image ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C)))).filter fun A => i ∈ A).card =
      (G.filter fun A => (R.equivFin.symm i).val ∈ A).card := by
  rw [filter_image,card_image_of_injOn (h.mono (show
    (↑(G.filter fun A => i ∈ (univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ A)) : Set (Set α)) ⊆ ↑G from filter_subset _ _))]
  simp

lemma encode_closure {G H L : Finset (Set α)} (R : Finset α)
    (h : ∀ A ∈ G, ∀ B ∈ H, A ∪ B ∈ L) :
    ∀ A ∈ (G.image ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C))),
      ∀ B ∈ (H.image ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C))),
      A ∪ B ∈ (L.image ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C))) := by
  intro A ha B hb
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨U ∪ V,h U hu V hv,?_⟩
  ext i
  simp

lemma encode_edges {R : Finset α} {D : Finset (Set α)}
    (edge : ∀ z ∈ R, ∃ U ∈ D, ∃ V ∈ D, z ∉ U ∧ (R.filter fun z => z ∈ V) = insert z (R.filter fun z => z ∈ U)) :
    ∀ i : Fin R.card, ∃ A ∈ (D.image ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C))),
      i ∉ A ∧ insert i A ∈ (D.image ((fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C))) := by
  intro i
  obtain ⟨U,hu,V,hv,zu,e⟩ := edge ((R.equivFin.symm i).val) (R.equivFin.symm i).property
  refine ⟨(univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ U),mem_image.mpr ⟨U,hu,rfl⟩,by simp [zu],mem_image.mpr ⟨V,hv,?_⟩⟩
  apply Finset.image_injective (point_inj R)
  rw [image_insert,decode,decode,e]

def H1 : Prop :=
  ∀ (d m s : ℕ) (N X Y D : Finset (Finset (Fin d))),
    6 ≤ d → d < m → m < s →
    s ≤ (m-2)*4 → 8*s + d*d + 8*m ≤ 2*d*(m+s) + d + 2 →
    N.card = m+1 → X.card = s → Y.card = s → D.card = m →
    let joins := fun G H K : Finset (Finset (Fin d)) => ∀ A ∈ G, ∀ B ∈ H, A ∪ B ∈ K
    joins N N N → joins (N ∪ X) X X → joins (N ∪ Y) Y Y →
    joins X Y D → joins (N ∪ X ∪ Y ∪ D) D D →
    (∀ i : Fin d, ∃ A ∈ D, i ∉ A ∧ insert i A ∈ D) →
    (∀ A ∈ N, A.Nonempty → 3 ≤ A.card) → (∀ A ∈ D, 1 ≤ A.card) →
    (∃ P ∈ X ∪ Y, P.card = 2) → (∀ A ∈ X ∪ Y, 2 ≤ A.card) →
    ∃ i : Fin d, m+s < (N.filter fun A => i ∈ A).card + (X.filter fun A => i ∈ A).card +
      (Y.filter fun A => i ∈ A).card + (D.filter fun A => i ∈ A).card

def H2 : Prop :=
  ∀ (d m s a : ℕ) (N X Y D : Finset (Finset (Fin d))),
    6 ≤ d → d < m → m < s → 3 ≤ a → a ≤ d →
    s ≤ (m-a)*2^a → 4*s*a + d*d + 8*m ≤ 2*d*(m+s) + d + 2 →
    (∀ l ∈ range (d+1), ∀ k ∈ range (d+1), d < (k+1)*(l+1) →
      s ≤ (l+1)*m^(k+l) + m*d) →
    N.card = m+1 → X.card = s → Y.card = s → D.card = m →
    let joins := fun G H K : Finset (Finset (Fin d)) => ∀ A ∈ G, ∀ B ∈ H, A ∪ B ∈ K
    joins N N N → joins (N ∪ X) X X → joins (N ∪ Y) Y Y →
    joins X Y D → joins (N ∪ X ∪ Y ∪ D) D D →
    (∀ i : Fin d, ∃ A ∈ D, i ∉ A ∧ insert i A ∈ D) →
    (∀ A ∈ N, A.Nonempty → 3 ≤ A.card) → (∀ A ∈ D, 1 ≤ A.card) →
    (∃ P ∈ X ∪ Y, P.card = a) → (∀ A ∈ X ∪ Y, a ≤ A.card) →
    ∃ i : Fin d, m+s < (N.filter fun A => i ∈ A).card + (X.filter fun A => i ∈ A).card +
      (Y.filter fun A => i ∈ A).card + (D.filter fun A => i ∈ A).card

lemma incidence_alternative (h₁ : H1) (h₂ : H2) (d m s a : ℕ)
    (N X Y D : Finset (Finset (Fin d))) :
    6 ≤ d → d < m → m < s → 2 ≤ a → a ≤ d →
    s ≤ (m-a)*2^a → 4*s*a + d*d + 8*m ≤ 2*d*(m+s) + d + 2 →
    (∀ l ∈ range (d+1), ∀ k ∈ range (d+1), d < (k+1)*(l+1) →
      s ≤ (l+1)*m^(k+l) + m*d) →
    N.card = m+1 → X.card = s → Y.card = s → D.card = m →
    let joins := fun G H K : Finset (Finset (Fin d)) => ∀ A ∈ G, ∀ B ∈ H, A ∪ B ∈ K
    joins N N N → joins (N ∪ X) X X → joins (N ∪ Y) Y Y →
    joins X Y D → joins (N ∪ X ∪ Y ∪ D) D D →
    (∀ i : Fin d, ∃ A ∈ D, i ∉ A ∧ insert i A ∈ D) →
    (∀ A ∈ N, A.Nonempty → 3 ≤ A.card) → (∀ A ∈ D, 1 ≤ A.card) →
    (∃ P ∈ X ∪ Y, P.card = a) → (∀ A ∈ X ∪ Y, a ≤ A.card) →
    ∃ i : Fin d, m+s < (N.filter fun A => i ∈ A).card + (X.filter fun A => i ∈ A).card +
      (Y.filter fun A => i ∈ A).card + (D.filter fun A => i ∈ A).card := by
  intro hd hm hs ha had hc hi hk
  by_cases he : a = 2
  · subst a
    exact h₁ d m s N X Y D hd hm hs hc (by omega)
  · exact h₂ d m s a N X Y D hd hm hs (by omega) had hc hi hk

lemma joins_from_tags {x y : α} {N X Y D F : Finset (Set α)}
    (hn : ∀ A, A ∈ N ↔ A ∈ F ∧ x ∉ A ∧ y ∉ A)
    (hx : ∀ A, A ∈ X ↔ A ∈ F ∧ x ∈ A ∧ y ∉ A)
    (hy : ∀ A, A ∈ Y ↔ A ∈ F ∧ x ∉ A ∧ y ∈ A)
    (hd : ∀ A, A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)) (R : Finset α) :
    let enc := fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C
    let joins := fun G H K : Finset (Finset (Fin R.card)) => ∀ A ∈ G, ∀ B ∈ H, A ∪ B ∈ K
    joins ((N.image enc)) ((N.image enc)) ((N.image enc)) ∧
    joins ((N.image enc) ∪ (X.image enc)) ((X.image enc)) ((X.image enc)) ∧
    joins ((N.image enc) ∪ (Y.image enc)) ((Y.image enc)) ((Y.image enc)) ∧
    joins ((X.image enc)) ((Y.image enc)) ((D.image enc)) ∧
    joins ((N.image enc) ∪ (X.image enc) ∪ (Y.image enc) ∪ (D.image enc)) ((D.image enc)) ((D.image enc)) := by
  intro enc joins
  simp only [← image_union]
  refine ⟨encode_closure R ?_,encode_closure R ?_,encode_closure R ?_,
    encode_closure R ?_,encode_closure R ?_⟩
  · intro A ha B hb
    simp only [hn,Set.mem_union] at ha hb ⊢
    exact ⟨hc _ ha.1 _ hb.1,not_or.mpr ⟨ha.2.1,hb.2.1⟩,not_or.mpr ⟨ha.2.2,hb.2.2⟩⟩
  · intro A ha B hb
    simp only [mem_union,hn,hx,Set.mem_union] at ha hb ⊢
    have fa : A ∈ F := ha.elim And.left And.left
    exact ⟨hc _ fa _ hb.1,Or.inr hb.2.1,not_or.mpr ⟨by tauto,hb.2.2⟩⟩
  · intro A ha B hb
    simp only [mem_union,hn,hy,Set.mem_union] at ha hb ⊢
    have fa : A ∈ F := ha.elim And.left And.left
    exact ⟨hc _ fa _ hb.1,not_or.mpr ⟨by tauto,hb.2.1⟩,Or.inr hb.2.2⟩
  · intro A ha B hb
    simp only [hx,hy,hd,Set.mem_union] at ha hb ⊢
    exact ⟨hc _ ha.1 _ hb.1,Or.inl ha.2.1,Or.inr hb.2.2⟩
  · intro A ha B hb
    simp only [mem_union,hn,hx,hy,hd,Set.mem_union] at ha hb ⊢
    have fa : A ∈ F := by tauto
    exact ⟨hc _ fa _ hb.1,Or.inr hb.2.1,Or.inr hb.2.2⟩

set_option maxHeartbeats 1600000 in
lemma exclude_obstruction (h₁ : H1) (h₂ : H2)
    {x y : α} {N X Y D F : Finset (Set α)} {m s : ℕ}
    (hn : ∀ A, A ∈ N ↔ A ∈ F ∧ x ∉ A ∧ y ∉ A)
    (hx : ∀ A, A ∈ X ↔ A ∈ F ∧ x ∈ A ∧ y ∉ A)
    (hy : ∀ A, A ∈ Y ↔ A ∈ F ∧ x ∉ A ∧ y ∈ A)
    (hd : ∀ A, A ∈ D ↔ A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hc : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)) (hm : 5 ≤ m) (hs : m < s)
    (nn : N.card = m+1) (nx : X.card = s) (ny : Y.card = s) (nd : D.card = m)
    (hr : ∀ z, (F.filter fun A => z ∈ A).card ≤ m+s) : False := by
  obtain ⟨R,_,_,sep,sf,edge,npos,dpos,a,⟨A,ha,ea⟩,minA,dim,dm,
    a2,ad,cap,inc,code⟩ := obstruction hn hx hy hd hc hm hs nn nx ny nd hr
  have d6 := six_coordinates hn hx hy hd hc hs nn nx ny nd hr sep sf edge npos dpos
    (fun B hb => a2.trans (minA B hb)) dim dm
  have ix := encode_inj (trace_inj (G:=X) sf (fun A h => ((hx A).mp h).1)
    (fun A ha B hb => by simp only [hx] at ha hb; tauto))
  have iy := encode_inj (trace_inj (G:=Y) sf (fun A h => ((hy A).mp h).1)
    (fun A ha B hb => by simp only [hy] at ha hb; tauto))
  have ino := encode_inj (trace_inj (G:=N) sf (fun A h => ((hn A).mp h).1)
    (fun A ha B hb => by simp only [hn] at ha hb; tauto))
  have id' := encode_inj (G:=D) (R:=R) (fun _ hu _ hv e => sep _ hu _ hv e)
  obtain ⟨cnn,cxx,cyy,cxy,cdd⟩ := joins_from_tags hn hx hy hd hc R
  let enc := fun C : Set α => univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ C
  have smallN : ∀ C ∈ (N.image enc), C.Nonempty → 3 ≤ C.card := by
    intro C hc ne
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
    rw [bits_card]
    exact npos B hb (card_pos.mp (by rw [← bits_card]; exact card_pos.mpr ne))
  have smallD : ∀ C ∈ (D.image enc), 1 ≤ C.card := by
    intro C hc
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
    rw [bits_card]; exact dpos B hb
  have least : ∃ B ∈ (X.image enc) ∪ (Y.image enc), B.card = a := by
    rw [← image_union]
    exact ⟨(univ.filter fun i : Fin R.card => (R.equivFin.symm i).val ∈ A),mem_image.mpr ⟨A,ha,rfl⟩,(bits_card R A).trans ea⟩
  have lower : ∀ B ∈ (X.image enc) ∪ (Y.image enc), a ≤ B.card := by
    rw [← image_union]
    intro B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    rw [bits_card]; exact minA _ hc
  obtain ⟨i,h⟩ := incidence_alternative h₁ h₂ R.card m s a
    ((N.image enc)) ((X.image enc)) ((Y.image enc)) ((D.image enc)) d6 dm hs a2 ad cap inc
    (fun l _ k _ => code l k)
    ((card_image_of_injOn ino).trans nn) ((card_image_of_injOn ix).trans nx)
    ((card_image_of_injOn iy).trans ny) ((card_image_of_injOn id').trans nd)
    cnn cxx cyy cxy cdd (encode_edges edge) smallN smallD least lower
  rw [rows_frequency ino,rows_frequency ix,rows_frequency iy,rows_frequency id'] at h
  have b := budget hn hx hy hd hr {(R.equivFin.symm i).val}
  simp only [transpose,sum_singleton,card_singleton,one_mul] at b
  exact h.not_ge b

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3.H1 := by
  intro h₁ h₂ α F x y m t hc _ hm N X Y D nn nx ny nd _ _ _ _ _ _ _
  by_contra! h
  have cnt := four_count (x:=x) (y:=y) (N:=N) (X:=X) (Y:=Y) (D:=D) (F:=F)
    (fun _ => mem_filter) (fun _ => mem_filter) (fun _ => mem_filter) (fun _ => mem_filter)
  apply exclude_obstruction h₁ h₂ (x:=x) (y:=y) (N:=N) (X:=X) (Y:=Y) (D:=D)
    (s:=m+1+t) (fun _ => mem_filter) (fun _ => mem_filter)
    (fun _ => mem_filter) (fun _ => mem_filter) hc hm (by omega) nn nx ny nd
  intro z
  by_cases e : z = x
  · subst z; omega
  by_cases f : z = y
  · subst z; omega
  have := h z e f
  omega

end OMA.R_wp_frankl_conjecture_R3_H1_R2
