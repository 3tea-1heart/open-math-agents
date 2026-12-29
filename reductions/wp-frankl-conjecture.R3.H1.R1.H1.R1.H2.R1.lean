import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1_H1_R1

-- Credit: @Amaya12138
/-!
# Four or more minima force a top join or a common proper upper bound

Suppose every pair of minima joins properly, but no proper member
contains all minima. Regard the minima as points and proper pair
joins as lines. Two points determine a unique line by height three.
A row contained in two points must be contained in every point:
any point missing that row would generate the same line with both
points by adjoining the row. Every point missing the row would
then be on that line, as would every point containing it.

Thus a row below a point W is either in the core or has exactly
the same D-supersets as W. This leaves at most five rows below W.
Three lines through W would each contain more than half the family,
with pairwise overlaps confined below W. This is impossible. But
a line with three points forces three lines through any external
point, and if every line has just two points we use four points.
-/
namespace OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H2_R1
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
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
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
    4 ≤ E.card →
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    (∃ J ∈ D, (∀ W ∈ E, W ⊆ J) ∧ ∃ R ∈ D, ¬ R ⊆ J) →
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
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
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
    4 ≤ E.card →
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    (∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1.H2 := by
  intro h₃ h₄ α F x y m t hc xy big
  let N := F.filter fun A => x ∉ A ∧ y ∉ A
  let X := F.filter fun A => x ∈ A ∧ y ∉ A
  let Y := F.filter fun A => x ∉ A ∧ y ∈ A
  let D := F.filter fun A => x ∈ A ∧ y ∈ A
  intro _ _ _ _ cn cx cy cd left right nl count _ sx sy bound chain height branch _ pairs forks width obs
  change N.card = m + 1 at cn
  change X.card = m + 1 + t at cx
  change Y.card = m + 1 + t at cy
  change D.card = m at cd
  let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
  change 4 ≤ E.card at width
  by_cases common : ∃ J ∈ D, (∀ W ∈ E, W ⊆ J) ∧ ∃ R ∈ D, ¬ R ⊆ J
  · exact h₃ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound height branch pairs forks width obs common
  by_cases large : ∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B
  · exact h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound height branch pairs forks width obs large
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
  have join : ∀ A ∈ E, ∀ B ∈ E, A ∪ B ∈ D := by
    intro A a B b
    exact act A (mem_filter.mp a).1 B (mem_filter.mp (mem_filter.mp b).1).1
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
  have proper : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∪ B ⊂ T := by
    intro A a B b ne
    exact ⟨top _ (join A a B b),fun h => large ⟨A,a,B,b,ne,fun R dr _ r => h (top R dr r)⟩⟩
  have ns : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → ¬ A ⊆ B :=
    fun A a B b ne h => ne ((mem_filter.mp b).2 A (mem_filter.mp a).1 h)
  have unique : ∀ A ∈ E, ∀ H ∈ F, ¬ H ⊆ A → ∀ J ∈ D, J ⊂ T → A ⊆ J → H ⊆ J → A ∪ H = J := by
    intro A a H h n J j jt aj hj
    have d := (mem_filter.mp a).1
    have sub := Set.union_subset_iff.mpr ⟨aj,hj⟩
    exact Set.Subset.antisymm sub (by_contra fun k => height
      ⟨A,d,_,act A d H h,J,j,T,ht,⟨Set.subset_union_left,fun u => n (fun _ i => u (Or.inr i))⟩,
       ⟨sub,k⟩,jt⟩)
  have line : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → ∀ J ∈ D, J ⊂ T → A ⊆ J → B ⊆ J → A ∪ B = J :=
    fun A a B b ne => unique A a B (mem_filter.mp (mem_filter.mp b).1).1 (ns B b A a ne.symm)
  have outside : ∀ J ∈ D, J ⊂ T → ∃ V ∈ E, ¬ V ⊆ J := by
    intro J j jt
    by_contra n
    exact common ⟨J,j,fun V v => by_contra fun h => n ⟨V,v,h⟩,T,ht,jt.2⟩
  have core : ∀ H ∈ F, ∀ W ∈ E, ∀ U ∈ E, W ≠ U → H ⊆ W → H ⊆ U → ∀ R ∈ D, H ⊆ R := by
    intro H h W w U u wu hw hu R r
    by_contra n
    obtain ⟨V,dv,vr,mv⟩ := descend D R r
    have v : V ∈ E := mem_filter.mpr ⟨dv,mv⟩
    have through : ∀ B ∈ E, ¬ H ⊆ B → ∀ A ∈ E, H ⊆ A → B ∪ H = B ∪ A := by
      intro B b nb A a ha
      exact unique B b H h nb _ (join B b A a) (proper B b A a (fun e => nb (e.symm ▸ ha)))
        Set.subset_union_left (fun _ i => Or.inr (ha i))
    have onLine : ∀ B ∈ E, ¬ H ⊆ B → B ∪ H = W ∪ U := by
      intro B b nb
      have bw := through B b nb W w hw
      have bu := through B b nb U u hu
      symm
      apply line W w U u wu _ (act B (mem_filter.mp b).1 H h)
      · rw [bw]; exact proper B b W w (fun e => nb (e.symm ▸ hw))
      · rw [bw]; exact Set.subset_union_right
      rw [bu]; exact Set.subset_union_right
    obtain ⟨B,b,out⟩ := outside _ (join W w U u) (proper W w U u wu)
    apply out
    by_cases hb : H ⊆ B
    · have nv : ¬ H ⊆ V := fun q => n (fun _ i => vr (q i))
      rw [← onLine V v nv,through V v nv B b hb]
      exact Set.subset_union_right
    rw [← onLine B b hb]
    exact Set.subset_union_left
  have degree : ∀ W ∈ E, ∀ K ∈ D, W ⊂ K → K ⊂ T → ∀ L ∈ D, W ⊂ L → L ⊂ T →
      ∀ M ∈ D, W ⊂ M → M ⊂ T → K ≠ L → K ≠ M → L ≠ M → False := by
    intro W ew K dk wk kt L dl wl lt M dm wm mt kl km lm
    have dw := (mem_filter.mp ew).1
    have reflect : ∀ H ∈ F, H ⊆ W → ∀ G ∈ F, G ⊆ W → ¬ (∀ R ∈ D, G ⊆ R) →
        (D.filter fun R => G ⊆ R) ⊆ (D.filter fun R => H ⊆ R) := by
      intro H _ hw G g gw nc R r
      obtain ⟨dr,gr⟩ := mem_filter.mp r
      refine mem_filter.mpr ⟨dr,?_⟩
      obtain ⟨V,dv,vr,mv⟩ := descend D R dr
      have v : V ∈ E := mem_filter.mpr ⟨dv,mv⟩
      by_cases e : V = W
      · exact fun _ i => vr (e.symm ▸ hw i)
      have n : ¬ G ⊆ V := fun gv => nc (core G g W ew V v (Ne.symm e) gw gv)
      have eq := unique V v G g n _ (join V v W ew) (proper V v W ew e)
        Set.subset_union_left (fun _ i => Or.inr (gw i))
      have sub : V ∪ W ⊆ R := by rw [← eq]; exact Set.union_subset_iff.mpr ⟨vr,gr⟩
      exact fun _ i => sub (Or.inr (hw i))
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
    have one : ∀ S : Finset (Set α), S ⊆ F →
        (∀ H ∈ S, ∀ G ∈ S, (D.filter fun R => G ⊆ R) ⊆ (D.filter fun R => H ⊆ R) → H ⊆ G) →
        (∀ G ∈ S, ¬ (∀ R ∈ D, G ⊆ R)) → (hits S W).card ≤ 1 := by
      intro S sf ref nc
      have step : ∀ H ∈ hits S W, ∀ G ∈ hits S W, H ⊆ G := by
        intro H h G g
        obtain ⟨sh,hw⟩ := mem_filter.mp h
        obtain ⟨sg,gw⟩ := mem_filter.mp g
        exact ref H sh G sg (reflect H (sf sh) hw G (sf sg) gw (nc G sg))
      exact card_le_one.mpr fun H h G g => Set.Subset.antisymm (step H h G g) (step G g H h)
    have bx := one X (filter_subset _ _) sx (fun H h c => left H h (coreInj H c Y sy))
    have by' := one Y (filter_subset _ _) sy (by
      intro H h c
      apply right H h
      intro B b G j u
      change B ∪ H = G ∪ H at u
      rw [Set.union_comm B,Set.union_comm G] at u
      exact coreInj H c X sx b j u)
    have bn : (hits N W).card ≤ 2 := by
      have le : ∀ H ∈ hits N W, ∀ G ∈ hits N W, G ≠ ∅ → H ⊆ G := by
        intro H h G g ng z zh
        obtain ⟨nh,hw⟩ := mem_filter.mp h
        obtain ⟨ng',gw⟩ := mem_filter.mp g
        have fg := (mem_filter.mp ng').1
        obtain ⟨i,ig⟩ := Set.nonempty_iff_ne_empty.mpr ng
        have sub := reflect H (mem_filter.mp nh).1 hw G fg gw
          (fun c => offCore G ng' i ig (fun R r => c R r ig))
        by_contra n
        apply offCore H nh z zh
        intro R r
        have u := sub (mem_filter.mpr ⟨act R r G fg,Set.subset_union_right⟩)
        exact ((mem_filter.mp u).2 zh).resolve_right n
      have a : ((hits N W).erase ∅).card ≤ 1 := by
        apply card_le_one.mpr
        intro H h G g
        obtain ⟨n,h'⟩ := mem_erase.mp h
        obtain ⟨m,g'⟩ := mem_erase.mp g
        exact Set.Subset.antisymm (le H h' G g' m) (le G g' H h' n)
      by_cases e : ∅ ∈ hits N W
      · have := card_erase_add_one e
        omega
      rw [erase_eq_of_notMem e] at a
      omega
    have bd : (hits D W).card ≤ 1 := card_le_one.mpr fun H h G g =>
      ((mem_filter.mp ew).2 H (mem_filter.mp h).1 (mem_filter.mp h).2).trans
        ((mem_filter.mp ew).2 G (mem_filter.mp g).1 (mem_filter.mp g).2).symm
    have inside : (hits F W).card = (hits D W).card + (hits X W).card +
        ((hits Y W).card + (hits N W).card) := by
      simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F W)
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
    have sub : (hits F K ∪ hits F L) ∩ hits F M ⊆ hits F W := by
      intro H h
      obtain ⟨u,v⟩ := mem_inter.mp h
      rcases mem_union.mp u with p|p
      · exact meet K dk wk kt M dm wm mt km (mem_inter.mpr ⟨p,v⟩)
      exact meet L dl wl lt M dm wm mt lm (mem_inter.mpr ⟨p,v⟩)
    have all : hits F K ∪ hits F L ∪ hits F M ⊆ F :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have := card_le_card all
    have := card_le_card sub
    have := card_le_card (meet K dk wk kt L dl wl lt kl)
    have := rich K dk wk kt
    have := rich L dl wl lt
    have := rich M dm wm mt
    have := card_union_add_card_inter (hits F K) (hits F L)
    have := card_union_add_card_inter (hits F K ∪ hits F L) (hits F M)
    omega
  have three : ∀ W ∈ E, ∀ A ∈ E, ∀ B ∈ E, ∀ G ∈ E, W ≠ A → W ≠ B → W ≠ G →
      W ∪ A ≠ W ∪ B → W ∪ A ≠ W ∪ G → W ∪ B ≠ W ∪ G → False := by
    intro W w A a B b G g wa wb wg
    have step : ∀ V ∈ E, W ≠ V → W ⊂ W ∪ V := fun V v n =>
      ⟨Set.subset_union_left,fun h => ns V v W w n.symm (fun _ i => h (Or.inr i))⟩
    exact degree W w _ (join W w A a) (step A a wa) (proper W w A a wa)
      _ (join W w B b) (step B b wb) (proper W w B b wb)
      _ (join W w G g) (step G g wg) (proper W w G g wg)
  have small : ∀ A ∈ E, ∀ B ∈ E, ∀ G ∈ E, A ≠ B → A ≠ G → B ≠ G → ¬ G ⊆ A ∪ B := by
    intro A a B b G g ab ag bg gj
    obtain ⟨W,w,n⟩ := outside _ (join A a B b) (proper A a B b ab)
    have diff : ∀ H, H ⊆ A ∪ B → W ≠ H := fun H h e => n (e.symm ▸ h)
    have sep : ∀ H ∈ E, ∀ R ∈ E, H ≠ R → H ⊆ A ∪ B → R ⊆ A ∪ B → W ∪ H ≠ W ∪ R := by
      intro H h R r ne hj rj e
      have k := line H h R r ne _ (join W w H h) (proper W w H h (diff H hj))
        Set.subset_union_right (by rw [e]; exact Set.subset_union_right)
      apply n
      have u : W ⊆ H ∪ R := by rw [k]; exact Set.subset_union_left
      exact fun _ i => (u i).elim (fun x => hj x) (fun x => rj x)
    exact three W w A a B b G g (diff A Set.subset_union_left) (diff B Set.subset_union_right)
      (diff G gj) (sep A a B b ab Set.subset_union_left Set.subset_union_right)
      (sep A a G g ag Set.subset_union_left gj) (sep B b G g bg Set.subset_union_right gj)
  obtain ⟨W,w⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨A,a⟩ := card_pos.mp (show 0 < (E.erase W).card by rw [card_erase_of_mem w]; omega)
  obtain ⟨B,b,G,g,bg⟩ := one_lt_card.mp (show 1 < ((E.erase W).erase A).card by
    rw [card_erase_of_mem a,card_erase_of_mem w]; omega)
  obtain ⟨aw,ea⟩ := mem_erase.mp a
  obtain ⟨ba,b'⟩ := mem_erase.mp b
  obtain ⟨bw,eb⟩ := mem_erase.mp b'
  obtain ⟨ga,g'⟩ := mem_erase.mp g
  obtain ⟨gw,eg⟩ := mem_erase.mp g'
  refine three W w A ea B eb G eg aw.symm bw.symm gw.symm ?_ ?_ ?_
  · intro e
    exact small W w A ea B eb aw.symm bw.symm ba.symm (by rw [e]; exact Set.subset_union_right)
  · intro e
    exact small W w A ea G eg aw.symm gw.symm ga.symm (by rw [e]; exact Set.subset_union_right)
  intro e
  exact small W w B eb G eg bw.symm gw.symm bg (by rw [e]; exact Set.subset_union_right)

end OMA.R_wp_frankl_conjecture_R3_H1_R1_H1_R1_H2_R1
