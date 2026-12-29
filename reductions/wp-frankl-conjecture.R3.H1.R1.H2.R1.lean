import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1

-- Credit: @Amaya12138
/-!
# Two incomparable extensions on each side of a core pair

Call a pair P,Q in D a core pair when their intersection lies in
every D-row. A key is a row missing a point present in every strict
extension. In a counterexample, every key contains at least 2m+2+t
rows of F, by counting the frequency of that point.

Neither endpoint of a core pair can be a key. Below P, adjoining Q
distinguishes rows within each of N, X and Y. If b counts supersets
of Q and a counts subsets of P in D, this allows at most b rows of N.
X and Y avoid the bottom image, and any shared image is attained by
a D-row below P. Hence P contains at most b + (b-1+a) + a rows of F.
The two intervals in D are disjoint, giving at most 2m-1.

Take a minimal key above P missing some part of Q. It meets Q
outside the core. Avoiding such a point gives another key above P,
incomparable with the first by minimality. Swapping P and Q gives
two more keys. The four form an antichain because the keys on each
side omit part of the opposite endpoint. This works at any height.

The second case has no core pair, so in particular at least three
minimal rows are needed to realize the core.
-/
namespace OMA.R_wp_frankl_conjecture_R3_H1_R1_H2_R1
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
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let key := fun A : Set α => ∃ z : α, z ∉ A ∧ ∀ V ∈ D, A ⊂ V → z ∈ V
    (∃ P ∈ D, ∃ Q ∈ D, ∀ W ∈ D, P ∩ Q ⊆ W) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      (F.filter fun H => H ⊆ P).card < 2*m ∧ ¬ key P ∧ ∃ A ∈ D, ∃ B ∈ D, key A ∧ key B ∧ P ⊂ A ∧ P ⊂ B ∧
        ¬ Q ⊆ A ∧ ¬ Q ⊆ B ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A) →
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
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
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
    (∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) →
    3 ≤ E.card →
    (∀ P ∈ D, ∀ Q ∈ D, ∃ W ∈ E, ¬ P ∩ Q ⊆ W) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3_H1_R1.H2 := by
  intro h₃ h₄ α F x y m t hc xy big
  let N := F.filter fun A => x ∉ A ∧ y ∉ A
  let X := F.filter fun A => x ∈ A ∧ y ∉ A
  let Y := F.filter fun A => x ∉ A ∧ y ∈ A
  let D := F.filter fun A => x ∈ A ∧ y ∈ A
  intro _ _ _ _ cn cx cy cd left right nl count sx sy bound chain branch _ pairs forks width
  change N.card = m + 1 at cn
  change X.card = m + 1 + t at cx
  change Y.card = m + 1 + t at cy
  change D.card = m at cd
  by_cases found : ∃ P ∈ D, ∃ Q ∈ D, ∀ W ∈ D, P ∩ Q ⊆ W
  case neg =>
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    have miss : ∀ P ∈ D, ∀ Q ∈ D, ∃ W ∈ E, ¬ P ∩ Q ⊆ W := by
      intro P p Q q
      by_contra n
      apply found
      refine ⟨P,p,Q,q,?_⟩
      intro R r
      obtain ⟨W,w,wr,mw⟩ := descend D R r
      have h : P ∩ Q ⊆ W := by_contra fun b => n ⟨W,mem_filter.mpr ⟨w,mw⟩,b⟩
      exact h.trans wr
    refine h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy chain branch pairs forks width ?_ miss
    change 3 ≤ E.card
    obtain ⟨P,p,_⟩ := pairs
    have ep : P ∈ E := p
    have dp := (mem_filter.mp ep).1
    obtain ⟨Q,q,n⟩ := miss P dp P dp
    obtain ⟨W,w,b⟩ := miss P dp Q (mem_filter.mp q).1
    have pq : P ≠ Q := fun e => n (fun _ h => e ▸ h.1)
    have pw : P ≠ W := fun e => b (fun _ h => e ▸ h.1)
    have qw : Q ≠ W := fun e => b (fun _ h => e ▸ h.2)
    have a := card_le_card (show ({P,Q,W} : Finset (Set α)) ⊆ E from
      insert_subset ep (insert_subset q (singleton_subset_iff.mpr w)))
    simpa [pq,pw,qw] using a
  by_contra bad
  have rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ 2*m+1+t := by
    intro z zx zy
    have h : ¬ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := fun ge => bad ⟨z,zx,zy,ge⟩
    omega
  have act : ∀ W ∈ D, ∀ A ∈ F, W ∪ A ∈ D := by
    intro W hw A ha
    obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hc W fw A ha,Or.inl xw,Or.inl yw⟩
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
  let key := fun A : Set α => ∃ z : α, z ∉ A ∧ ∀ V ∈ D, A ⊂ V → z ∈ V
  have notKey : ∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) → (hits F P).card < 2*m ∧ ¬ key P := by
    intro P dp Q dq core
    let O := D.filter fun R => Q ⊆ R
    have oq : Q ∈ O := mem_filter.mpr ⟨dq,Set.Subset.rfl⟩
    have dis : Disjoint (hits D P) O := by
      apply disjoint_left.mpr
      intro R r h
      have qp : Q ⊆ P := fun _ i => (mem_filter.mp r).2 ((mem_filter.mp h).2 i)
      exact nl Q dq (fun W w _ i => core W w ⟨qp i,i⟩)
    have size := card_le_card (show hits D P ∪ O ⊆ D from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at size
    have coreInj : ∀ A, (∀ R ∈ D, A ⊆ R) → ∀ S : Finset (Set α),
        (∀ L ∈ S, ∀ M ∈ S, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
        Set.InjOn (fun B => A ∪ B) (↑S : Set (Set α)) := by
      intro A e S r
      have le : ∀ B ∈ S, ∀ G ∈ S, A ∪ B = A ∪ G → B ⊆ G := by
        intro B b G g u
        apply r B b G g
        intro R h
        obtain ⟨dr,gr⟩ := mem_filter.mp h
        have br : A ∪ B ⊆ R := by rw [u]; exact Set.union_subset_iff.mpr ⟨e R dr,gr⟩
        exact mem_filter.mpr ⟨dr,fun _ a => br (Or.inr a)⟩
      exact fun B b G g u => Set.Subset.antisymm (le B b G g u) (le G g B b u.symm)
    let g := fun R : Set α => (P ∪ R,Q ∪ R)
    have le : ∀ H G, g H = g G → ∀ R ∈ D, G ⊆ R → H ⊆ R := by
      intro H G e R dr gr z zh
      have u : P ∪ H = P ∪ G := congrArg Prod.fst e
      have v : Q ∪ H = Q ∪ G := congrArg Prod.snd e
      by_contra n
      have a : z ∈ P ∪ G := u ▸ (show z ∈ P ∪ H from Or.inr zh)
      have b : z ∈ Q ∪ G := v ▸ (show z ∈ Q ∪ H from Or.inr zh)
      have ng : z ∉ G := fun x => n (gr x)
      exact n (core R dr ⟨a.resolve_right ng,b.resolve_right ng⟩)
    have inj : ∀ S : Finset (Set α),
        (∀ H ∈ S, ∀ G ∈ S, (D.filter fun R => G ⊆ R) ⊆ (D.filter fun R => H ⊆ R) → H ⊆ G) →
        (S.image g).card = S.card := by
      intro S ref
      have step : ∀ H ∈ S, ∀ G ∈ S, g H = g G → H ⊆ G := by
        intro H h G j e
        apply ref H h G j
        intro R r
        obtain ⟨d,u⟩ := mem_filter.mp r
        exact mem_filter.mpr ⟨d,le H G e R d u⟩
      exact card_image_iff.mpr fun H h G j e =>
        Set.Subset.antisymm (step H h G j e) (step G j H h e.symm)
    have side : ∀ R, ∀ Z : Finset (Set α × Set α), (P,Q) ∈ Z →
        (∀ H ∈ F, H ⊆ R → g H ∈ Z) →
        (hits F R).card + 1 ≤ (hits N R).card + Z.card + 2*(hits D R).card ∧
        (hits N R).card ≤ Z.card := by
      intro R Z z maps
      have both : (hits X R).image g ∩ (hits Y R).image g ⊆ (hits D R).image g := by
        intro r hr
        obtain ⟨a,b⟩ := mem_inter.mp hr
        obtain ⟨H,h,rfl⟩ := mem_image.mp a
        obtain ⟨G,j,e⟩ := mem_image.mp b
        obtain ⟨xh',hr'⟩ := mem_filter.mp h
        obtain ⟨yj,gr'⟩ := mem_filter.mp j
        obtain ⟨fh,xh,_⟩ := mem_filter.mp xh'
        obtain ⟨fg,_,yg⟩ := mem_filter.mp yj
        have same : ∀ R : Set α, R ∪ G = R ∪ H → R ∪ (H ∪ G) = R ∪ H := by
          intro R a
          rw [← Set.union_assoc,← a,Set.union_assoc,Set.union_self]
        exact mem_image.mpr ⟨H ∪ G,mem_filter.mpr ⟨mem_filter.mpr ⟨hc H fh G fg,Or.inl xh,Or.inr yg⟩,Set.union_subset_iff.mpr ⟨hr',gr'⟩⟩,
          Prod.ext (same P (congrArg Prod.fst e)) (same Q (congrArg Prod.snd e))⟩

      have sub : (hits X R).image g ∪ (hits Y R).image g ⊆ Z.erase (P,Q) := by
        intro u hu
        rw [← image_union] at hu
        obtain ⟨H,h,rfl⟩ := mem_image.mp hu
        have fh : H ∈ hits F R := by
          rcases mem_union.mp h with v|v
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩
        refine mem_erase.mpr ⟨?_,maps H (mem_filter.mp fh).1 (mem_filter.mp fh).2⟩
        intro e
        have p : P ∪ H = P := congrArg Prod.fst e
        have q : Q ∪ H = Q := congrArg Prod.snd e
        have co : ∀ V ∈ D, H ⊆ V := by
          intro V d i hi
          apply core V d
          exact ⟨p ▸ (show i ∈ P ∪ H from Or.inr hi),q ▸ (show i ∈ Q ∪ H from Or.inr hi)⟩
        rcases mem_union.mp h with v|v
        · exact left H (mem_filter.mp v).1 (coreInj H co Y sy)
        apply right H (mem_filter.mp v).1
        intro B b G j u
        change B ∪ H = G ∪ H at u
        rw [Set.union_comm B,Set.union_comm G] at u
        exact coreInj H co X sx b j u
      have nn : (hits N R).card ≤ Z.card := by
        have ni : ((hits N R).image g).card = (hits N R).card := by
          apply inj
          intro H h G j sub i hi
          obtain ⟨nh,_⟩ := mem_filter.mp h
          obtain ⟨ng,_⟩ := mem_filter.mp j
          by_contra ng'
          apply offCore H nh i hi
          intro V d
          have u := sub (mem_filter.mpr ⟨act V d G (mem_filter.mp ng).1,Set.subset_union_right⟩)
          exact ((mem_filter.mp u).2 hi).resolve_right ng'
        rw [← ni]
        apply card_le_card
        intro v hv
        obtain ⟨H,h,rfl⟩ := mem_image.mp hv
        obtain ⟨nh,hr⟩ := mem_filter.mp h
        exact maps H (mem_filter.mp nh).1 hr
      refine ⟨?_,nn⟩
      have := inj (hits X R) (fun H h G j => sx H (mem_filter.mp h).1 G (mem_filter.mp j).1)
      have := inj (hits Y R) (fun H h G j => sy H (mem_filter.mp h).1 G (mem_filter.mp j).1)
      have := card_union_add_card_inter ((hits X R).image g) ((hits Y R).image g)
      have := card_le_card sub
      have := card_erase_add_one z
      have := card_le_card both
      have := card_image_le (f := g) (s := hits D R)
      have inside : (hits F R).card = (hits D R).card + (hits X R).card +
          ((hits Y R).card + (hits N R).card) := by
        simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F R)
      omega
    have a := side P (({P} : Finset (Set α)) ×ˢ O) (mem_product.mpr ⟨mem_singleton_self _,oq⟩)
      (fun H h hp => mem_product.mpr ⟨mem_singleton.mpr (Set.union_eq_self_of_subset_right hp),
        mem_filter.mpr ⟨act Q dq H h,Set.subset_union_left⟩⟩)
    rw [card_product,card_singleton,one_mul] at a
    have cap : (hits F P).card < 2*m := by omega
    refine ⟨cap,?_⟩
    rintro ⟨z,nz,hi⟩
    have rich := freq P dp z nz hi
    omega
  have avoid : ∀ P ∈ D, ∀ z : α, z ∉ P → ∃ A ∈ D, P ⊆ A ∧ key A ∧ z ∉ A := by
    intro P dp z n
    let S := D.filter fun A => P ⊆ A ∧ z ∉ A
    obtain ⟨A,h,maxA⟩ := S.exists_max_image (fun V => (hits D V).card) ⟨P,mem_filter.mpr ⟨dp,Set.Subset.rfl,n⟩⟩
    obtain ⟨da,pa,za⟩ := mem_filter.mp h
    refine ⟨A,da,pa,⟨z,za,?_⟩,za⟩
    intro V dv av
    by_contra zv
    have le := maxA V (mem_filter.mpr ⟨dv,pa.trans av.1,zv⟩)
    apply av.2
    have u : hits D V ⊆ hits D A := by
      rw [eq_of_subset_of_card_le (show hits D A ⊆ hits D V from fun H h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,fun _ i => av.1 ((mem_filter.mp h).2 i)⟩) le]
    exact (mem_filter.mp (u (mem_filter.mpr ⟨dv,Set.Subset.rfl⟩))).2
  apply bad
  apply h₃ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain branch found
  intro P dp Q dq core
  obtain ⟨cap,nk⟩ := notKey P dp Q dq core
  refine ⟨cap,nk,?_⟩
  have qp : ¬ Q ⊆ P := fun h => nl Q dq (fun W w _ i => core W w ⟨h i,i⟩)
  obtain ⟨z,zq,zp⟩ := Set.not_subset.mp qp
  obtain ⟨K,dk,pk,k,zk⟩ := avoid P dp z zp
  let S := D.filter fun A => P ⊆ A ∧ key A ∧ ¬ Q ⊆ A
  obtain ⟨A,a,minA⟩ := S.exists_min_image (fun V => (hits D V).card) ⟨K,mem_filter.mpr ⟨dk,pk,k,fun h => zk (h zq)⟩⟩
  obtain ⟨da,pa,ka,qa⟩ := mem_filter.mp a
  obtain ⟨W,dw,n⟩ : ∃ W ∈ D, ¬ A ∩ Q ⊆ W := by
    by_contra h
    exact (notKey A da Q dq (fun W w => by_contra fun u => h ⟨W,w,u⟩)).2 ka
  obtain ⟨i,⟨ia,iq⟩,iw⟩ := Set.not_subset.mp n
  have ip : i ∉ P := fun h => iw (core W dw ⟨h,iq⟩)
  obtain ⟨B,db,pb,kb,ib⟩ := avoid P dp i ip
  have qb : ¬ Q ⊆ B := fun h => ib (h iq)
  have ab : ¬ A ⊆ B := fun h => ib (h ia)
  exact ⟨A,da,B,db,ka,kb,⟨pa,fun h => ip (h ia)⟩,
    ⟨pb,fun h => nk ((Set.Subset.antisymm h pb) ▸ kb)⟩,qa,qb,ab,
    fun ba => ab (by
      have le := minA B (mem_filter.mpr ⟨db,pb,kb,qb⟩)
      have e := eq_of_subset_of_card_le (show hits D B ⊆ hits D A from fun H h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,fun _ i => ba ((mem_filter.mp h).2 i)⟩) le
      have h : A ∈ hits D B := by rw [e]; exact mem_filter.mpr ⟨da,Set.Subset.rfl⟩
      exact (mem_filter.mp h).2)⟩

end OMA.R_wp_frankl_conjecture_R3_H1_R1_H2_R1
