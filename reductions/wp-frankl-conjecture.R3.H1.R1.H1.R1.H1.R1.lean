import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1_H1_R1

-- Credit: @Amaya12138
/-!
# A pair of minima must join to the top

If every pair joins strictly below the top, each minimum has at least
two distinct intermediate supersets. Thus the intermediate members
separate D, forcing at least five such members and at least nine rows
in D. Below a fixed minimum W, membership in the other two minima
determines the entire profile of D-supersets. There are only four
profiles, so W contains at most ten rows of F. Three intermediate
supersets of W would now require more rows than F has. But with at
most two above each minimum, the three pair joins exhaust the middle
level, contradicting the lower bound of five.

The two residual cases distinguish whether any pair has a proper join.
-/
namespace OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H1_R1
open Classical Finset OMA.R_wp_frankl_conjecture_R3 OMA.R_wp_frankl_conjecture_R3_H1_R1

def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    let up := fun A : Set α => D.filter fun W => A ⊆ W
    (∀ L ∈ X, ∀ M ∈ X, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (up P).card * (up Q).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    E.card = 3 →
    (∀ J ∈ D, (∀ W ∈ E, W ⊆ J) → ∀ R ∈ D, R ⊆ J) →
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    (∀ A ∈ E, ∀ B ∈ E, A ≠ B → ∀ R ∈ D, R ⊆ A ∪ B) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    let up := fun A : Set α => D.filter fun W => A ⊆ W
    (∀ L ∈ X, ∀ M ∈ X, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (up M) ⊆ (up L) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (up P).card * (up Q).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    E.card = 3 →
    (∀ J ∈ D, (∀ W ∈ E, W ⊆ J) → ∀ R ∈ D, R ⊆ J) →
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    (∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B) →
    (∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∃ R ∈ D, ¬ R ⊆ A ∪ B) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1.H1 := by
  intro h₃ h₄ α F x y m t hc xy big
  let N := F.filter fun A => x ∉ A ∧ y ∉ A
  let X := F.filter fun A => x ∈ A ∧ y ∉ A
  let Y := F.filter fun A => x ∉ A ∧ y ∈ A
  let D := F.filter fun A => x ∈ A ∧ y ∈ A
  intro _ _ _ _ cn cx cy cd left right nl count _ sx sy bound chain height branch _ pairs forks ce common obstruction
  change N.card = m + 1 at cn
  change X.card = m + 1 + t at cx
  change Y.card = m + 1 + t at cy
  change D.card = m at cd
  let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
  change E.card = 3 at ce
  by_cases proper : ∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∃ R ∈ D, ¬ R ⊆ A ∪ B
  case neg =>
    apply h₃ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain height pairs forks ce common obstruction
    intro A ea B eb ne R dr
    exact by_contra fun n => proper ⟨A,ea,B,eb,ne,R,dr,n⟩
  by_cases large : ∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B
  · exact h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain height pairs forks ce common obstruction large proper
  by_contra bad
  have rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ 2*m+1+t := by
    intro z zx zy
    have h : ¬ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := fun ge => bad ⟨z,zx,zy,ge⟩
    omega
  have act : ∀ W ∈ D, ∀ A ∈ F, W ∪ A ∈ D := by
    intro W hw A ha
    obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hc W fw A ha,Or.inl xw,Or.inl yw⟩
  obtain ⟨T,ht,top⟩ := top_row D (card_pos.mp (by omega))
    (fun W hw A ha => act W hw A (mem_filter.mp ha).1)
  let hits := fun (S : Finset (Set α)) (K : Set α) => S.filter fun A => A ⊆ K
  have offCore : ∀ A ∈ N, ∀ z ∈ A, ¬ ∀ R ∈ D, z ∈ R := by
    intro A na z za both
    obtain ⟨fa,xa,ya⟩ := mem_filter.mp na
    have dis : Disjoint X Y := disjoint_left.mpr fun _ a b =>
      (mem_filter.mp b).2.1 (mem_filter.mp a).2.1
    have sub : X ∪ Y ⊆ F.filter fun B => z ∈ B := by
      intro B hb
      have freq := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
      have forced : ∀ C ∈ F, x ∈ C → y ∈ C → z ∈ C := by
        intro C fc xc yc
        exact both C (mem_filter.mpr ⟨fc,xc,yc⟩)
      rcases mem_union.mp hb with xb|yb
      · obtain ⟨fb,xB,yB⟩ := mem_filter.mp xb
        refine mem_filter.mpr ⟨fb,?_⟩
        by_contra n
        have le : Y ∪ D ⊆ F.filter fun C => z ∈ C := by
          intro C hC
          rcases mem_union.mp hC with a|a
          · obtain ⟨fc,_,yc⟩ := mem_filter.mp a
            exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inl xB) (Or.inr yc)).resolve_left n⟩
          obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
        have strict : Y ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
          (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
            (fun h => ya (mem_filter.mp h).2.2) (fun h => xa (mem_filter.mp h).2.1)⟩
        have high := card_lt_card strict
        rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
          (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)] at high
        omega
      obtain ⟨fb,xB,yB⟩ := mem_filter.mp yb
      refine mem_filter.mpr ⟨fb,?_⟩
      by_contra n
      have le : X ∪ D ⊆ F.filter fun C => z ∈ C := by
        intro C hC
        rcases mem_union.mp hC with a|a
        · obtain ⟨fc,xc,_⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inr xc) (Or.inl yB)).resolve_left n⟩
        obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
      have strict : X ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
        (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
          (fun h => xa (mem_filter.mp h).2.1) (fun h => xa (mem_filter.mp h).2.1)⟩
      have high := card_lt_card strict
      rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
        (mem_filter.mp a).2.2 (mem_filter.mp b).2.2)] at high
      omega
    have high := card_le_card sub
    rw [card_union_of_disjoint dis] at high
    have := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
    omega
  have split : ∀ S : Finset (Set α), S.card = (S.filter fun A => x ∈ A ∧ y ∈ A).card +
      (S.filter fun A => x ∈ A ∧ y ∉ A).card + ((S.filter fun A => x ∉ A ∧ y ∈ A).card +
      (S.filter fun A => x ∉ A ∧ y ∉ A).card) := by
    intro S
    have h := card_filter_add_card_filter_not (s := S) (fun A => x ∈ A)
    have a := card_filter_add_card_filter_not (s := S.filter fun A => x ∈ A) (fun A => y ∈ A)
    have b := card_filter_add_card_filter_not (s := S.filter fun A => x ∉ A) (fun A => y ∈ A)
    simp only [filter_filter] at a b
    rw [a,b,h]
  have tot : F.card = D.card + X.card + (Y.card + N.card) := split F
  let C := (D \ E).erase T
  have join : ∀ A ∈ E, ∀ B ∈ E, A ∪ B ∈ D := by
    intro A a B b
    exact act A (mem_filter.mp a).1 B (mem_filter.mp (mem_filter.mp b).1).1
  have small : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∪ B ⊂ T := by
    intro A a B b ne
    exact ⟨top _ (join A a B b),fun h => large ⟨A,a,B,b,ne,fun R dr _ r => h (top R dr r)⟩⟩
  have joinC : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∪ B ∈ C := by
    intro A a B b ne
    refine mem_erase.mpr ⟨fun e => (small A a B b ne).2 e.symm.subset,
      mem_sdiff.mpr ⟨join A a B b,?_⟩⟩
    intro e
    have m := (mem_filter.mp e).2
    exact ne ((m A (mem_filter.mp a).1 Set.subset_union_left).trans
      (m B (mem_filter.mp b).1 Set.subset_union_right).symm)
  have co : ∀ K ∈ C, K ∈ D ∧ K ⊂ T := by
    intro K ck
    obtain ⟨nt,h⟩ := mem_erase.mp ck
    have dk := (mem_sdiff.mp h).1
    exact ⟨dk,top K dk,fun tk => nt (Set.Subset.antisymm (top K dk) tk)⟩
  have strict : ∀ W ∈ E, ∀ K ∈ C, W ⊆ K → W ⊂ K := by
    intro W ew K ck wk
    exact ⟨wk,fun kw => (mem_sdiff.mp (mem_erase.mp ck).2).2
      ((Set.Subset.antisymm wk kw) ▸ ew)⟩
  have triple : ∀ W ∈ E, ∀ A ∈ E, ∀ B ∈ E, W ≠ A → W ≠ B → A ≠ B → E = {W,A,B} := by
    intro W ew A a B b wa wb ab
    exact (eq_of_subset_of_card_le
      (insert_subset ew (insert_subset a (singleton_subset_iff.mpr b))) (by simp [ce,wa,wb,ab])).symm
  have distinct : ∀ W ∈ E, ∀ A ∈ E, ∀ B ∈ E, W ≠ A → W ≠ B → A ≠ B → W ∪ A ≠ W ∪ B := by
    intro W ew A a B b wa wb ab e
    apply (small W ew A a wa).2
    refine common _ (join W ew A a) ?_ T ht
    intro L el
    change L ∈ E at el
    rw [triple W ew A a B b wa wb ab,mem_insert,mem_insert,mem_singleton] at el
    rcases el with rfl|rfl|rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
    rw [e]
    exact Set.subset_union_right
  have sep : ∀ R ∈ D, ∀ S ∈ D, (∀ K ∈ C, R ⊆ K → S ⊆ K) → S ⊆ R := by
    intro R dr S ds h
    by_cases rt : R = T
    · rw [rt]; exact top S ds
    by_cases er : R ∈ E
    · obtain ⟨A,a,B,b,ab⟩ := one_lt_card.mp (show 1 < (E.erase R).card by
        rw [card_erase_of_mem er,ce]; decide)
      obtain ⟨ar,ea⟩ := mem_erase.mp a
      obtain ⟨br,eb⟩ := mem_erase.mp b
      by_contra n
      have mid : ∀ K ∈ C, R ⊆ K → R ∪ S = K := by
        intro K ck rk
        have u := Set.union_subset_iff.mpr ⟨rk,h K ck rk⟩
        obtain ⟨dk,kt⟩ := co K ck
        exact Set.Subset.antisymm u (by_contra fun k => height
          ⟨R,dr,_,act R dr S (mem_filter.mp ds).1,K,dk,T,ht,
            ⟨Set.subset_union_left,fun f => n (fun _ i => f (Or.inr i))⟩,⟨u,k⟩,kt⟩)
      exact distinct R er A ea B eb ar.symm br.symm ab
        ((mid _ (joinC R er A ea ar.symm) Set.subset_union_left).symm.trans
          (mid _ (joinC R er B eb br.symm) Set.subset_union_left))
    exact h R (mem_erase.mpr ⟨rt,mem_sdiff.mpr ⟨dr,er⟩⟩) Set.Subset.rfl
  have many : 4 < C.card := by
    by_contra n
    obtain ⟨A,a,B,b,ne,e⟩ := obstruction C (erase_subset _ _) (by omega)
    exact ne (Set.Subset.antisymm (sep B b A a (fun K ck => (e K ck).mpr))
      (sep A a B b (fun K ck => (e K ck).mp)))
  have size : 9 ≤ m := by
    have sub : insert T (C ∪ E) ⊆ D :=
      insert_subset ht (union_subset (fun K ck => (co K ck).1) (filter_subset _ _))
    have dis : Disjoint C E := disjoint_left.mpr fun _ ck => (mem_sdiff.mp (mem_erase.mp ck).2).2
    have nt : T ∉ C ∪ E := by
      intro h
      rcases mem_union.mp h with c|e
      · exact (mem_erase.mp c).1 rfl
      exact nl T ht (fun R dr => ((mem_filter.mp e).2 R dr (top R dr)).symm.subset)
    have h := card_le_card sub
    rw [card_insert_of_notMem nt,card_union_of_disjoint dis] at h
    omega
  have freq : ∀ K ∈ D, ∀ z : α, z ∉ K → (∀ R ∈ D, K ⊂ R → z ∈ R) →
      2*m+2+t ≤ (hits F K).card := by
    intro K dk z zk sep
    have low := rare z (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.1))
      (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.2))
    have out : F.filter (fun A => ¬ A ⊆ K) ⊆ F.filter fun A => z ∈ A := by
      intro A ha
      obtain ⟨fa,ak⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨fa,(sep _ (act K dk A fa)
        ⟨Set.subset_union_left,fun h => ak (fun _ a => h (Or.inr a))⟩).resolve_left zk⟩
    have := card_le_card out
    have all := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ K)
    change (hits F K).card + _ = F.card at all
    omega
  have degree : ∀ W ∈ E, ∀ K ∈ C, W ⊆ K → ∀ L ∈ C, W ⊆ L → K ≠ L →
      ∀ M ∈ C, W ⊆ M → M = K ∨ M = L := by
    intro W ew K ck wk L cl wl kl M cm wm
    by_contra n
    have mk : M ≠ K := fun h => n (Or.inl h)
    have ml : M ≠ L := fun h => n (Or.inr h)
    have dw := (mem_filter.mp ew).1
    let f := fun A : Set α => E.filter fun W => ¬ A ⊆ W
    have reflect : ∀ A ∈ F, A ⊆ W → ∀ B ∈ F, B ⊆ W → f A = f B →
        (D.filter fun R => B ⊆ R) ⊆ (D.filter fun R => A ⊆ R) := by
      intro A fa aj B fb bj e R hr
      obtain ⟨dr,br⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨dr,?_⟩
      obtain ⟨L,dl,lr,ml⟩ := descend D R dr
      have el : L ∈ E := mem_filter.mpr ⟨dl,ml⟩
      by_cases bl : B ⊆ L
      · have al : A ⊆ L := by
          by_contra n
          have h : L ∈ f A := mem_filter.mpr ⟨el,n⟩
          rw [e] at h
          exact (mem_filter.mp h).2 bl
        exact fun _ a => lr (al a)
      by_cases al : A ⊆ L
      · exact fun _ a => lr (al a)
      have lt : L ∪ W ⊂ T := small L el W ew (fun e => bl (fun _ b => e.symm.subset (bj b)))
      have sub := Set.union_subset_iff.mpr (show L ⊆ L ∪ W ∧ B ⊆ L ∪ W from
        ⟨Set.subset_union_left,fun _ b => Or.inr (bj b)⟩)
      have u : L ∪ B = L ∪ W := Set.Subset.antisymm sub (by_contra fun k => height
        ⟨L,dl,_,act L dl B fb,_,join L el W ew,T,ht,⟨Set.subset_union_left,
          fun h => bl (fun _ a => h (Or.inr a))⟩,⟨sub,k⟩,lt⟩)
      have jr : L ∪ W ⊆ R := by rw [← u]; exact Set.union_subset_iff.mpr ⟨lr,br⟩
      exact fun _ a => jr (Or.inr (aj a))
    have cap : (hits F W).card ≤ 10 := by
      let G := (E.erase W).powerset
      have cg : G.card = 4 := by
        unfold G
        rw [card_powerset,card_erase_of_mem ew,ce]
        decide
      have maps : ∀ A : Set α, A ⊆ W → f A ∈ G := by
        intro A aw
        apply mem_powerset.mpr
        intro R hr
        obtain ⟨er,n⟩ := mem_filter.mp hr
        exact mem_erase.mpr ⟨fun e => n (e.symm ▸ aw),er⟩
      have lift : ∀ S : Finset (Set α), S ⊆ F →
          (∀ L ∈ S, ∀ M ∈ S, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
          ((hits S W).image f).card = (hits S W).card := by
        intro S sf r
        apply card_image_iff.mpr
        intro A ha B hb e
        obtain ⟨sa,aw⟩ := mem_filter.mp ha
        obtain ⟨sb,bw⟩ := mem_filter.mp hb
        have aj : A ⊆ W := aw
        have bj : B ⊆ W := bw
        exact Set.Subset.antisymm (r A sa B sb (reflect A (sf sa) aj B (sf sb) bj e))
          (r B sb A sa (reflect B (sf sb) bj A (sf sa) aj e.symm))
      let U := (hits X W).image f
      let Z := (hits Y W).image f
      have cu : U.card = (hits X W).card := lift X (filter_subset _ _) sx
      have cz : Z.card = (hits Y W).card := lift Y (filter_subset _ _) sy
      have sub : U ∪ Z ⊆ G := by
        intro p hp
        rcases mem_union.mp hp with h|h
        · obtain ⟨A,a,rfl⟩ := mem_image.mp h
          exact maps A (mem_filter.mp a).2
        obtain ⟨A,a,rfl⟩ := mem_image.mp h
        exact maps A (mem_filter.mp a).2
      have ov : U ∩ Z ⊆ ({f W} : Finset (Finset (Set α))) := by
        intro p hp
        obtain ⟨u,z⟩ := mem_inter.mp hp
        obtain ⟨A,a,rfl⟩ := mem_image.mp u
        obtain ⟨B,b,e⟩ := mem_image.mp z
        obtain ⟨xa,aw⟩ := mem_filter.mp a
        obtain ⟨yb,bw⟩ := mem_filter.mp b
        obtain ⟨fa,xA,_⟩ := mem_filter.mp xa
        obtain ⟨fb,_,yB⟩ := mem_filter.mp yb
        have d : A ∪ B ∈ D := mem_filter.mpr ⟨hc A fa B fb,Or.inl xA,Or.inr yB⟩
        have join := (mem_filter.mp ew).2 _ d (Set.union_subset_iff.mpr ⟨aw,bw⟩)
        apply mem_singleton.mpr
        ext L
        simp only [f,mem_filter]
        refine ⟨fun h => ⟨h.1,fun wl => h.2 (fun _ a => wl (aw a))⟩,?_⟩
        rintro ⟨el,wl⟩
        refine ⟨el,?_⟩
        intro al
        have bl : B ⊆ L := by
          by_contra n
          have h : L ∈ f B := mem_filter.mpr ⟨el,n⟩
          rw [e] at h
          exact (mem_filter.mp h).2 al
        exact wl (by rw [← join]; exact Set.union_subset_iff.mpr ⟨al,bl⟩)
      have bn : (hits N W).card ≤ 4 := by
        rw [← cg]
        apply card_le_card_of_injOn f
        · exact fun A ha => maps A (mem_filter.mp ha).2
        have le : ∀ A ∈ hits N W, ∀ B ∈ hits N W, f A = f B → A ⊆ B := by
          intro A ha B hb e z za
          obtain ⟨na,aw⟩ := mem_filter.mp ha
          obtain ⟨nb,bw⟩ := mem_filter.mp hb
          by_contra n
          apply offCore A na z za
          intro R dr
          have h := reflect A (mem_filter.mp na).1 aw
            B (mem_filter.mp nb).1 bw e
          have q := h (mem_filter.mpr ⟨act R dr B (mem_filter.mp nb).1,Set.subset_union_right⟩)
          exact ((mem_filter.mp q).2 za).resolve_right n
        exact fun A ha B hb e => Set.Subset.antisymm (le A ha B hb e) (le B hb A ha e.symm)
      have bd : (hits D W).card ≤ 1 := card_le_one.mpr fun A a B b =>
        ((mem_filter.mp ew).2 A (mem_filter.mp a).1 (mem_filter.mp a).2).trans
          ((mem_filter.mp ew).2 B (mem_filter.mp b).1 (mem_filter.mp b).2).symm
      have inside : (hits F W).card = (hits D W).card + (hits X W).card +
          ((hits Y W).card + (hits N W).card) := by
        simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F W)
      have := card_union_add_card_inter U Z
      have := card_le_card sub
      have a := card_le_card ov
      rw [card_singleton] at a
      omega
    have rich : ∀ K ∈ D, W ⊂ K → K ⊂ T → 2*m+2+t ≤ (hits F K).card := by
      intro K h a b
      obtain ⟨z,zt,zk⟩ := Set.not_subset.mp b.2
      exact freq K h z zk (fun R dr kr => (by_contra fun rz =>
        height ⟨W,dw,K,h,R,dr,T,ht,a,kr,top R dr,fun tr => rz (tr zt)⟩))
    have meet : ∀ K ∈ D, W ⊂ K → K ⊂ T → ∀ R ∈ D, W ⊂ R → R ⊂ T → K ≠ R →
        hits F K ∩ hits F R ⊆ hits F W := by
      intro K h a b R d c e ne A ha
      obtain ⟨p,q⟩ := mem_inter.mp ha
      obtain ⟨fa,ak⟩ := mem_filter.mp p
      refine mem_filter.mpr ⟨fa,?_⟩
      by_contra aw
      have wa : W ⊂ W ∪ A := ⟨Set.subset_union_left,fun k => aw (fun _ i => k (Or.inr i))⟩
      have mid : ∀ H ∈ D, W ⊂ H → H ⊂ T → A ⊆ H → W ∪ A = H := by
        intro H dh wh ht' ah
        have sub := Set.union_subset_iff.mpr ⟨wh.1,ah⟩
        exact Set.Subset.antisymm sub (by_contra fun k => height
          ⟨W,dw,_,act W dw A fa,H,dh,T,ht,wa,⟨sub,k⟩,ht'⟩)
      exact ne ((mid K h a b ak).symm.trans (mid R d c e (mem_filter.mp q).2))
    obtain ⟨dk,kt⟩ := co K ck
    obtain ⟨dl,lt⟩ := co L cl
    obtain ⟨dm,mt⟩ := co M cm
    have k := strict W ew K ck wk
    have l := strict W ew L cl wl
    have u := strict W ew M cm wm
    have a := rich K dk k kt
    have b := rich L dl l lt
    have c := rich M dm u mt
    have sub : (hits F K ∪ hits F L) ∩ hits F M ⊆ hits F W := by
      intro A ha
      obtain ⟨x,y⟩ := mem_inter.mp ha
      rcases mem_union.mp x with h|h
      · exact meet K dk k kt M dm u mt mk.symm (mem_inter.mpr ⟨h,y⟩)
      exact meet L dl l lt M dm u mt ml.symm (mem_inter.mpr ⟨h,y⟩)
    have all : hits F K ∪ hits F L ∪ hits F M ⊆ F :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have := card_le_card all
    have := card_le_card sub
    have := card_le_card (meet K dk k kt L dl l lt kl)
    have := card_union_add_card_inter (hits F K) (hits F L)
    have := card_union_add_card_inter (hits F K ∪ hits F L) (hits F M)
    omega
  obtain ⟨A,a,B,b,G,g,ab,ag,bg⟩ := two_lt_card.mp (show 2 < E.card by omega)
  have cover : C ⊆ ({A ∪ B,A ∪ G,B ∪ G} : Finset (Set α)) := by
    intro K ck
    obtain ⟨W,dw,wk,mw⟩ := descend D K (co K ck).1
    have ew : W ∈ E := mem_filter.mpr ⟨dw,mw⟩
    have side : ∀ U ∈ E, ∀ V ∈ E, W ≠ U → W ≠ V → U ≠ V → K = W ∪ U ∨ K = W ∪ V := by
      intro U eu V ev wu wv uv
      exact degree W ew _ (joinC W ew U eu wu) Set.subset_union_left
        _ (joinC W ew V ev wv) Set.subset_union_left (distinct W ew U eu V ev wu wv uv) K ck wk
    have h := ew
    rw [triple A a B b G g ab ag bg,mem_insert,mem_insert,mem_singleton] at h
    simp only [mem_insert,mem_singleton]
    rcases h with rfl|rfl|rfl
    · exact (side B b G g ab ag bg).elim Or.inl (fun e => Or.inr (Or.inl e))
    · have h := side A a G g ab.symm bg ag
      rw [Set.union_comm _ A] at h
      exact h.elim Or.inl (fun e => Or.inr (Or.inr e))
    have h := side A a B b ag.symm bg.symm ab
    rw [Set.union_comm _ A,Set.union_comm _ B] at h
    exact Or.inr h
  have := card_le_card cover
  have := card_insert_le (A ∪ B) ({A ∪ G,B ∪ G} : Finset (Set α))
  have := card_insert_le (A ∪ G) ({B ∪ G} : Finset (Set α))
  have := card_singleton (B ∪ G)
  omega

end OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H1_R1
