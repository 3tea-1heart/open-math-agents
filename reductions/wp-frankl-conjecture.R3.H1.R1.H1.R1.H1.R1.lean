import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1_H1_R1

-- Credit: @Amaya12138
/-!
# Two proper pair joins at one minimum

Suppose W is a minimum of D and its joins K and L with the other
minima are both proper. In a counterexample, every intermediate
member above W contains at least 2*m+2+t rows of F. Two such
collections intersect only below W. There are at most nine rows
there: one from D, at most four from N and at most four from X and
Y together, by counting their profiles of D-supersets.

The maxima of X and Y both contain every N-row. They cannot both
occur below intermediate members above W, since that would either
put all of N below W or leave too few rows on the other side.
Three intermediate members would thus miss the top and at least
one of these maxima, contradicting inclusion-exclusion. Hence only
K and L intervene.

If every pair join were proper, the three joins would exhaust the
middle level, yet separation requires at least five members there.
The residual cases distinguish all top joins from mixed joins.

In the mixed case with two proper joins, write P and Q for the
other minima. The two intermediates intersect in W, since any
extra point would force too many rows below W. Hence P ∩ Q lies
in every D-row. The map H ↦ (P ∪ H, Q ∪ H) is injective within
each of X, Y and N. Write j and o for the numbers of D-supersets
of P and Q. These upper intervals miss W and meet only at the top,
so j + o ≤ m.

Below K = P ∪ W the first coordinate is either P or K, giving at
most 2*o pairs. X and Y avoid (P,Q), and each shared pair comes
from a D-row below K by taking a union. There are at most three
such D-rows. Thus K contains at most 2*o + 5 rows outside N.
The analogous bound below L is 2*j + 5. Adding the two frequency
bounds and counting at most four N-rows twice gives m + 2*t ≤ 11.
Equality would put every N-row below K or L. The maximum of N
then puts them all on one side, say K. This requires m+1 ≤ 2*o
and leaves at most four N-rows below L, forcing m+t ≤ 6. Since
m ≥ 5 this rules out equality. Hence m + 2*t ≤ 10 and |F| ≤ 43.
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
    (∀ C ⊆ D \ E, C.card ≤ 4 → ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ ∀ K ∈ C, A ⊆ K ↔ B ⊆ K) →
    (∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B) →
    (∀ W ∈ E, (∀ A ∈ E, A ≠ W → ∃ R ∈ D, ¬ R ⊆ A ∪ W) →
      m+2*t ≤ 10 ∧ F.card ≤ 43 ∧ (up W).card = 4) →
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
  have center : ∀ W ∈ E, (∀ A ∈ E, A ≠ W → ∃ R ∈ D, ¬ R ⊆ A ∪ W) →
      ((∃ U ∈ E, ∃ V ∈ E, U ≠ V ∧ ∀ R ∈ D, R ⊆ U ∪ V) → m+2*t ≤ 10 ∧ F.card ≤ 43) ∧ (D.filter fun R => W ⊆ R).card = 4 := by
    intro W ew short
    have dw := (mem_filter.mp ew).1
    have small : ∀ L ∈ E, L ≠ W → L ∪ W ⊂ T := by
      intro L el ne
      obtain ⟨R,dr,n⟩ := short L el ne
      exact ⟨top _ (join L el W ew),fun h => n (fun _ a => h (top R dr a))⟩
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
      have lt : L ∪ W ⊂ T := small L el (fun e => bl (fun _ b => e.symm.subset (bj b)))
      have sub := Set.union_subset_iff.mpr (show L ⊆ L ∪ W ∧ B ⊆ L ∪ W from
        ⟨Set.subset_union_left,fun _ b => Or.inr (bj b)⟩)
      have u : L ∪ B = L ∪ W := Set.Subset.antisymm sub (by_contra fun k => height
        ⟨L,dl,_,act L dl B fb,_,join L el W ew,T,ht,⟨Set.subset_union_left,
          fun h => bl (fun _ a => h (Or.inr a))⟩,⟨sub,k⟩,lt⟩)
      have jr : L ∪ W ⊆ R := by rw [← u]; exact Set.union_subset_iff.mpr ⟨lr,br⟩
      exact fun _ a => jr (Or.inr (aj a))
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
    have cap : (hits F W).card ≤ 9 ∧ (hits N W).card ≤ 4 ∧
        (hits X W).card + (hits Y W).card ≤ 4 := by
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
      have nz : (∅ : Finset (Set α)) ∉ U ∪ Z := by
        have core : ∀ A, f A = ∅ → ∀ R ∈ D, A ⊆ R := by
          intro A e R dr
          obtain ⟨L,dl,lr,ml⟩ := descend D R dr
          have al : A ⊆ L := by
            by_contra n
            have h : L ∈ f A := mem_filter.mpr ⟨mem_filter.mpr ⟨dl,ml⟩,n⟩
            rw [e] at h
            exact notMem_empty _ h
          exact fun _ x => lr (al x)
        intro h
        rcases mem_union.mp h with x|y
        · obtain ⟨A,a,e⟩ := mem_image.mp x
          exact left A (mem_filter.mp a).1 (coreInj A (core A e) Y sy)
        obtain ⟨A,a,e⟩ := mem_image.mp y
        apply right A (mem_filter.mp a).1
        intro B b G g u
        change B ∪ A = G ∪ A at u
        rw [Set.union_comm B,Set.union_comm G] at u
        exact coreInj A (core A e) X sx b g u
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
      have hsub := card_le_card (show U ∪ Z ⊆ G.erase ∅ from fun p hp =>
        mem_erase.mpr ⟨fun e => nz (e ▸ hp),sub hp⟩)
      rw [card_erase_of_mem (show (∅ : Finset (Set α)) ∈ G from mem_powerset.mpr (empty_subset _))] at hsub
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
    let I := C.filter fun K => W ⊆ K
    have mid : ∀ K ∈ I, K ∈ D ∧ W ⊂ K ∧ K ⊂ T := by
      intro K hk
      obtain ⟨ck,wk⟩ := mem_filter.mp hk
      exact ⟨(co K ck).1,strict W ew K ck wk,(co K ck).2⟩
    have high : ∀ K ∈ I, 2*m+2+t ≤ (hits F K).card := by
      intro K hk
      obtain ⟨d,w,k⟩ := mid K hk
      exact rich K d w k
    have overlap : ∀ K ∈ I, ∀ L ∈ I, K ≠ L → hits F K ∩ hits F L ⊆ hits F W := by
      intro K hk L hl
      obtain ⟨d,w,k⟩ := mid K hk
      obtain ⟨a,b,c⟩ := mid L hl
      exact meet K d w k L a b c
    have few : ∀ K ∈ I, (hits D K).card ≤ 3 := by
      intro K hk
      obtain ⟨dk,wk,kt⟩ := mid K hk
      obtain ⟨V,ev,vk⟩ : ∃ V ∈ E, ¬ V ⊆ K := by
        by_contra n
        exact kt.2 (common K dk (fun V v => by_contra fun h => n ⟨V,v,h⟩) T ht)
      have sub : hits D K ⊆ insert K (E.erase V) := by
        intro R h
        obtain ⟨dr,rk⟩ := mem_filter.mp h
        by_cases e : R = K
        · exact mem_insert.mpr (Or.inl e)
        refine mem_insert.mpr (Or.inr (mem_erase.mpr ⟨fun a => vk (a ▸ rk),mem_filter.mpr ⟨dr,?_⟩⟩))
        intro L dl lr
        exact Set.Subset.antisymm lr (by_contra fun rl =>
          height ⟨L,dl,R,dr,K,dk,T,ht,⟨lr,rl⟩,⟨rk,fun kr => e (Set.Subset.antisymm rk kr)⟩,kt⟩)
      have := card_le_card sub
      have a := card_insert_le K (E.erase V)
      rw [card_erase_of_mem ev,ce] at a
      omega
    obtain ⟨A,xa,tx⟩ := top_row X (card_pos.mp (by omega)) (by
      intro L l R r
      obtain ⟨fl,xl,yl⟩ := mem_filter.mp l
      obtain ⟨fr,_,yr⟩ := mem_filter.mp r
      exact mem_filter.mpr ⟨hc L fl R fr,Or.inl xl,fun h => h.elim yl yr⟩)
    obtain ⟨B,yb,ty⟩ := top_row Y (card_pos.mp (by omega)) (by
      intro L l R r
      obtain ⟨fl,xl,yl⟩ := mem_filter.mp l
      obtain ⟨fr,xr,_⟩ := mem_filter.mp r
      exact mem_filter.mpr ⟨hc L fl R fr,fun h => h.elim xl xr,Or.inl yl⟩)
    have na : ∀ R ∈ N, R ⊆ A := by
      intro R nr
      obtain ⟨fa,xA,yA⟩ := mem_filter.mp xa
      obtain ⟨fr,_,yr⟩ := mem_filter.mp nr
      have u : A ∪ R ∈ X := mem_filter.mpr ⟨hc A fa R fr,Or.inl xA,fun h => h.elim yA yr⟩
      exact fun _ a => tx _ u (Or.inr a)
    have nb : ∀ R ∈ N, R ⊆ B := by
      intro R nr
      obtain ⟨fb,xB,yB⟩ := mem_filter.mp yb
      obtain ⟨fr,xr,_⟩ := mem_filter.mp nr
      have u : B ∪ R ∈ Y := mem_filter.mpr ⟨hc B fb R fr,fun h => h.elim xB xr,Or.inl yB⟩
      exact fun _ a => ty _ u (Or.inr a)
    have inside : ∀ L, (hits F L).card = (hits D L).card + (hits X L).card +
        ((hits Y L).card + (hits N L).card) := by
      intro L
      simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F L)
    have reduce : ∀ K ∈ I, ∀ L ∈ I, K ≠ L → ∀ S : Finset (Set α), S ⊆ F →
        (∀ R ∈ S, R ⊆ K) → (hits S L).card ≤ (hits S W).card := by
      intro K k L l ne S sf all
      apply card_le_card
      intro R h
      obtain ⟨sr,rl⟩ := mem_filter.mp h
      have u := overlap K k L l ne (mem_inter.mpr
        ⟨mem_filter.mpr ⟨sf sr,all R sr⟩,mem_filter.mpr ⟨sf sr,rl⟩⟩)
      exact mem_filter.mpr ⟨sr,(mem_filter.mp u).2⟩
    have limit : ∀ K ∈ I, ∀ L ∈ I, K ≠ L →
        ¬ (A ⊆ K ∧ B ⊆ K) := by
      intro K k L l ne
      have := inside L
      have := few L l
      have := high L l
      have ax : A ⊆ K → (hits X L).card ≤ (hits X W).card := fun a =>
        reduce K k L l ne X (filter_subset _ _) (fun R r _ h => a (tx R r h))
      have by' : B ⊆ K → (hits Y L).card ≤ (hits Y W).card := fun b =>
        reduce K k L l ne Y (filter_subset _ _) (fun R r _ h => b (ty R r h))
      have n : A ⊆ K ∨ B ⊆ K → (hits N L).card ≤ (hits N W).card := by
        intro or
        apply reduce K k L l ne N (filter_subset _ _)
        exact fun R r _ h => or.elim (fun a => a (na R r h)) (fun b => b (nb R r h))
      rintro ⟨a,b⟩
      have := n (Or.inl a)
      have := ax a
      have := by' b
      have := inside W
      have ge : 1 ≤ (hits D W).card := card_pos.mpr ⟨W,mem_filter.mpr ⟨dw,Set.Subset.rfl⟩⟩
      have le : 6 ≤ m := by
        have sub : insert T (insert K (insert L E)) ⊆ D :=
          insert_subset ht (insert_subset (mid K k).1 (insert_subset (mid L l).1 (filter_subset _ _)))
        have z := card_le_card sub
        have kn := (mem_sdiff.mp (mem_erase.mp (mem_filter.mp k).1).2).2
        have ln := (mem_sdiff.mp (mem_erase.mp (mem_filter.mp l).1).2).2
        have tn : T ∉ E := fun e => nl T ht (fun R dr => ((mem_filter.mp e).2 R dr (top R dr)).symm.subset)
        have tk := (mem_erase.mp (mem_filter.mp k).1).1.symm
        have tl := (mem_erase.mp (mem_filter.mp l).1).1.symm
        rw [cd] at z
        rw [card_insert_of_notMem (by simp [tk,tl,tn]),card_insert_of_notMem (by simp [ne,kn]),
          card_insert_of_notMem ln,ce] at z
        exact z
      omega
    have joinI : ∀ P ∈ E, P ≠ W → P ∪ W ∈ I := by
      intro P p ne
      have d := join P p W ew
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (small P p ne).2 e.symm.subset,
        mem_sdiff.mpr ⟨d,?_⟩⟩,Set.subset_union_right⟩
      intro e
      have m := (mem_filter.mp e).2
      exact ne ((m P (mem_filter.mp p).1 Set.subset_union_left).trans (m W dw Set.subset_union_right).symm)
    obtain ⟨P,p,Q,q,pq⟩ := one_lt_card.mp (show 1 < (E.erase W).card by rw [card_erase_of_mem ew,ce]; decide)
    obtain ⟨pw,ep⟩ := mem_erase.mp p
    obtain ⟨qw,eq⟩ := mem_erase.mp q
    let K := P ∪ W
    let L := Q ∪ W
    have k : K ∈ I := joinI P ep pw
    have l : L ∈ I := joinI Q eq qw
    have ne : K ≠ L := by
      intro e
      apply (small P ep pw).2
      refine common K (mid K k).1 ?_ T ht
      intro R er
      change R ∈ E at er
      rw [triple W ew P ep Q eq pw.symm qw.symm pq,mem_insert,mem_insert,mem_singleton] at er
      rcases er with rfl|rfl|rfl
      · exact Set.subset_union_right
      · exact Set.subset_union_left
      rw [e]
      exact Set.subset_union_left
    have sum := card_union_add_card_inter (hits F K) (hits F L)
    have a := high K k
    have b := high L l
    have c := card_le_card (overlap K k L l ne)
    have noBoth : ¬ ((∃ R ∈ I, A ⊆ R) ∧ (∃ S ∈ I, B ⊆ S)) := by
      rintro ⟨⟨R,r,ar⟩,⟨S,s,bs⟩⟩
      by_cases e : R = S
      · have z : A ⊆ S ∧ B ⊆ S := ⟨e ▸ ar,bs⟩
        by_cases u : S = K
        · exact (limit K k L l ne) (u ▸ z)
        exact (limit S s K k u) z
      have smallN : N ⊆ hits N W := by
        intro H h
        have fh := (mem_filter.mp h).1
        have o := overlap R r S s e (mem_inter.mpr
          ⟨mem_filter.mpr ⟨fh,fun _ x => ar (na H h x)⟩,
            mem_filter.mpr ⟨fh,fun _ x => bs (nb H h x)⟩⟩)
        exact mem_filter.mpr ⟨h,(mem_filter.mp o).2⟩
      have := card_le_card smallN
      omega
    have only : ∀ M ∈ I, M = K ∨ M = L := by
      intro M hm
      by_contra n
      have mk : M ≠ K := fun h => n (Or.inl h)
      have ml : M ≠ L := fun h => n (Or.inr h)
      have lower : 7 ≤ m := by
        have sub : insert T (insert M (insert K (insert L E))) ⊆ D :=
          insert_subset ht (insert_subset (mid M hm).1 (insert_subset (mid K k).1
            (insert_subset (mid L l).1 (filter_subset _ _))))
        have z := card_le_card sub
        have out : ∀ R ∈ I, R ∉ E := fun _ r => (mem_sdiff.mp (mem_erase.mp (mem_filter.mp r).1).2).2
        have nt : ∀ R ∈ I, T ≠ R := fun _ r => (mem_erase.mp (mem_filter.mp r).1).1.symm
        have tn : T ∉ E := fun e => nl T ht (fun R dr => ((mem_filter.mp e).2 R dr (top R dr)).symm.subset)
        rw [cd,card_insert_of_notMem (by simp [nt M hm,nt K k,nt L l,tn]),
          card_insert_of_notMem (by simp [mk,ml,out M hm]),card_insert_of_notMem (by simp [ne,out K k]),
          card_insert_of_notMem (out L l),ce] at z
        exact z
      have sub : (hits F K ∪ hits F L) ∩ hits F M ⊆ hits F W := by
        intro H h
        obtain ⟨u,v⟩ := mem_inter.mp h
        rcases mem_union.mp u with x|x
        · exact overlap K k M hm mk.symm (mem_inter.mpr ⟨x,v⟩)
        exact overlap L l M hm ml.symm (mem_inter.mpr ⟨x,v⟩)
      let V := hits F K ∪ hits F L ∪ hits F M
      have all : V ⊆ F := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have hit : ∀ R ∈ V, ∃ H ∈ I, R ⊆ H := by
        intro R h
        rcases mem_union.mp h with u|v
        · rcases mem_union.mp u with x|x
          · exact ⟨K,k,(mem_filter.mp x).2⟩
          exact ⟨L,l,(mem_filter.mp x).2⟩
        exact ⟨M,hm,(mem_filter.mp v).2⟩
      have tv : T ∉ V := by
        intro h
        obtain ⟨H,i,th⟩ := hit T h
        exact (mid H i).2.2.2 th
      have less : V ⊂ F.erase T := by
        refine ⟨fun R r => mem_erase.mpr ⟨fun e => tv (e ▸ r),all r⟩,?_⟩
        intro h
        exact noBoth ⟨hit A (h (mem_erase.mpr ⟨fun e => (mem_filter.mp xa).2.2
          (e.symm ▸ (mem_filter.mp ht).2.2),(mem_filter.mp xa).1⟩)),
          hit B (h (mem_erase.mpr ⟨fun e => (mem_filter.mp yb).2.1
          (e.symm ▸ (mem_filter.mp ht).2.1),(mem_filter.mp yb).1⟩))⟩
      have := card_lt_card less
      have := card_erase_add_one (mem_filter.mp ht).1
      have := card_le_card sub
      have := high M hm
      have := card_union_add_card_inter (hits F K ∪ hits F L) (hits F M)
      unfold V at *
      omega
    have eqU : D.filter (fun R => W ⊆ R) = {W,K,L,T} := by
      ext R
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨dr,wr⟩
        by_cases e : R = T
        · exact Or.inr (Or.inr (Or.inr e))
        by_cases er : R ∈ E
        · exact Or.inl ((mem_filter.mp er).2 W dw wr).symm
        exact Or.inr ((only R (mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_sdiff.mpr ⟨dr,er⟩⟩,wr⟩)).imp_right Or.inl)
      rintro (rfl|rfl|rfl|rfl)
      · exact ⟨dw,Set.Subset.rfl⟩
      · exact ⟨(mid K k).1,(mid K k).2.1.1⟩
      · exact ⟨(mid L l).1,(mid L l).2.1.1⟩
      exact ⟨ht,top W dw⟩
    have size : (∃ U ∈ E, ∃ V ∈ E, U ≠ V ∧ ∀ R ∈ D, R ⊆ U ∪ V) →
        m+2*t ≤ 10 ∧ F.card ≤ 43 := by
      intro large
      have dp := (mem_filter.mp ep).1
      have dq := (mem_filter.mp eq).1
      have cover : T ⊆ P ∪ Q := by
        obtain ⟨U,u,V,v,uv,h⟩ := large
        have uw : U ≠ W := fun e => (small V v (fun f => uv (e.trans f.symm))).2
          (by rw [← e,Set.union_comm]; exact h T ht)
        have vw : V ≠ W := fun e => (small U u (fun f => uv (f.trans e.symm))).2
          (by rw [← e]; exact h T ht)
        have two : ∀ R ∈ E, R ≠ W → R ⊆ P ∪ Q := by
          intro R er rw'
          rw [triple W ew P ep Q eq pw.symm qw.symm pq,mem_insert,mem_insert,mem_singleton] at er
          rcases er with rfl|rfl|rfl
          · exact False.elim (rw' rfl)
          · exact Set.subset_union_left
          exact Set.subset_union_right
        exact fun _ i => (h T ht i).elim (fun a => two U u uw a) (fun a => two V v vw a)
      have core : ∀ R ∈ D, P ∩ Q ⊆ R := by
        have sub : P ∩ Q ⊆ W := by
          intro z hz
          by_contra n
          have hi := freq W dw z n (by
            intro R dr wr
            have r : R ∈ D.filter fun H => W ⊆ H := mem_filter.mpr ⟨dr,wr.1⟩
            rw [eqU,mem_insert,mem_insert,mem_insert,mem_singleton] at r
            rcases r with r|r|r|r
            · exact False.elim (wr.2 r.subset)
            · rw [r]; exact Or.inl hz.1
            · rw [r]; exact Or.inl hz.2
            rw [r]; exact top P dp hz.1)
          omega
        intro R dr z hz
        obtain ⟨H,dh,hr,mh⟩ := descend D R dr
        have eh : H ∈ E := mem_filter.mpr ⟨dh,mh⟩
        rw [triple W ew P ep Q eq pw.symm qw.symm pq,mem_insert,mem_insert,mem_singleton] at eh
        apply hr
        rcases eh with r|r|r <;> rw [r]
        · exact sub hz
        · exact hz.1
        exact hz.2
      let J := D.filter fun R => P ⊆ R
      let O := D.filter fun R => Q ⊆ R
      have sumJO : J.card + O.card ≤ m := by
        have sub : J ∪ O ⊆ D.erase W := by
          intro R r
          rcases mem_union.mp r with r|r
          · obtain ⟨d,p⟩ := mem_filter.mp r
            exact mem_erase.mpr ⟨fun e => pw ((mem_filter.mp ew).2 P dp (e ▸ p)),d⟩
          obtain ⟨d,q⟩ := mem_filter.mp r
          exact mem_erase.mpr ⟨fun e => qw ((mem_filter.mp ew).2 Q dq (e ▸ q)),d⟩
        have one : J ∩ O ⊆ {T} := by
          intro R r
          obtain ⟨j,o⟩ := mem_inter.mp r
          exact mem_singleton.mpr (Set.Subset.antisymm (top R (mem_filter.mp j).1)
            (fun _ a => (cover a).elim (fun x => (mem_filter.mp j).2 x) (fun x => (mem_filter.mp o).2 x)))
        have := card_le_card sub
        have := card_erase_add_one dw
        have z := card_le_card one
        rw [card_singleton] at z
        have := card_union_add_card_inter J O
        omega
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
      have side : ∀ R ∈ I, ∀ Z : Finset (Set α × Set α), (P,Q) ∈ Z →
          (∀ H ∈ F, H ⊆ R → g H ∈ Z) →
          2*m+2+t ≤ (hits N R).card + Z.card + 5 ∧ (hits N R).card ≤ Z.card := by
        intro R r Z z maps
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
        have := few R r
        have := inside R
        have := high R r
        omega
      have dich : ∀ V ∈ D, ∀ R ∈ I, V ⊂ R → ∀ H ∈ F, H ⊆ R → V ∪ H ∈ ({V,R} : Finset (Set α)) := by
        intro V v R r vr H h hr
        rw [mem_insert,mem_singleton]
        by_cases e : V ∪ H = V
        · exact Or.inl e
        have sub := Set.union_subset_iff.mpr (show V ⊆ R ∧ H ⊆ R from ⟨vr.1,hr⟩)
        exact Or.inr (Set.Subset.antisymm sub (by_contra fun n => height
          ⟨V,v,_,act V v H h,R,(mid R r).1,T,ht,⟨Set.subset_union_left,
            fun u => e (Set.Subset.antisymm u Set.subset_union_left)⟩,⟨sub,n⟩,(mid R r).2.2⟩))
      have pk := strict P ep K (mem_filter.mp k).1 Set.subset_union_left
      have ql := strict Q eq L (mem_filter.mp l).1 Set.subset_union_left
      have sk := side K k (({P,K} : Finset (Set α)) ×ˢ O)
        (mem_product.mpr ⟨by simp,mem_filter.mpr ⟨dq,Set.Subset.rfl⟩⟩)
        (fun H h hr => mem_product.mpr ⟨dich P dp K k pk H h hr,
          mem_filter.mpr ⟨act Q dq H h,Set.subset_union_left⟩⟩)
      have sl := side L l (J ×ˢ ({Q,L} : Finset (Set α)))
        (mem_product.mpr ⟨mem_filter.mpr ⟨dp,Set.Subset.rfl⟩,by simp⟩)
        (fun H h hr => mem_product.mpr ⟨mem_filter.mpr ⟨act P dp H h,Set.subset_union_left⟩,
          dich Q dq L l ql H h hr⟩)
      have pn : P ≠ K := fun e => pk.2 e.symm.subset
      have qn : Q ≠ L := fun e => ql.2 e.symm.subset
      simp only [card_product,card_insert_of_notMem (show P ∉ ({K} : Finset (Set α)) by simpa using pn),
        card_insert_of_notMem (show Q ∉ ({L} : Finset (Set α)) by simpa using qn),card_singleton] at sk sl
      have commonN : hits N K ∩ hits N L ⊆ hits N W := by
        intro H h
        obtain ⟨u,v⟩ := mem_inter.mp h
        obtain ⟨nh,hk⟩ := mem_filter.mp u
        have fh := (mem_filter.mp nh).1
        have z := overlap K k L l ne (mem_inter.mpr
          ⟨mem_filter.mpr ⟨fh,hk⟩,mem_filter.mpr ⟨fh,(mem_filter.mp v).2⟩⟩)
        exact mem_filter.mpr ⟨nh,(mem_filter.mp z).2⟩
      have un : hits N K ∪ hits N L ⊆ N := union_subset (filter_subset _ _) (filter_subset _ _)
      have := card_union_add_card_inter (hits N K) (hits N L)
      have := card_le_card un
      have := card_le_card commonN
      suffices upper : m+2*t ≤ 10 by exact ⟨upper,by omega⟩
      by_contra n
      have allN : N ⊆ hits N K ∪ hits N L := by
        by_contra no
        have := card_lt_card (show hits N K ∪ hits N L ⊂ N from ⟨un,no⟩)
        omega
      obtain ⟨U,u,tu⟩ := top_row N (card_pos.mp (by omega)) (by
        intro H h G j
        obtain ⟨fh,xh,yh⟩ := mem_filter.mp h
        obtain ⟨fg,xg,yg⟩ := mem_filter.mp j
        exact mem_filter.mpr ⟨hc H fh G fg,fun a => a.elim xh xg,fun a => a.elim yh yg⟩)
      have nk : (hits N K).card ≤ N.card := card_filter_le _ _
      have nl' : (hits N L).card ≤ N.card := card_filter_le _ _
      rcases mem_union.mp (allN u) with h|h
      · have := reduce K k L l ne N (filter_subset _ _)
          (fun H nh _ x => (mem_filter.mp h).2 (tu H nh x))
        omega
      have := reduce L l K k ne.symm N (filter_subset _ _)
        (fun H nh _ x => (mem_filter.mp h).2 (tu H nh x))
      omega
    refine ⟨size,?_⟩
    have wk : W ≠ K := fun e => (mid K k).2.1.2 e.symm.subset
    have wl : W ≠ L := fun e => (mid L l).2.1.2 e.symm.subset
    have wt : W ≠ T := fun e => (mid K k).2.2.2 (e ▸ (mid K k).2.1.1)
    have kt : K ≠ T := fun e => (mid K k).2.2.2 e.symm.subset
    have lt : L ≠ T := fun e => (mid L l).2.2.2 e.symm.subset
    rw [eqU]
    simp [wk,wl,wt,ne,kt,lt]
  by_cases large : ∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∀ R ∈ D, R ⊆ A ∪ B
  · exact bad (h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain height pairs forks ce obstruction large (fun W w h =>
      let r := center W w h
      ⟨(r.1 large).1,(r.1 large).2,r.2⟩) proper)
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
  have all : ∀ W ∈ E, (D.filter fun R => W ⊆ R).card = 4 := by
    intro L el
    refine (center L el ?_).2
    exact fun A a ne => ⟨T,ht,(small A a L el ne).2⟩
  have degree : ∀ W ∈ E, ∀ K ∈ C, W ⊆ K → ∀ L ∈ C, W ⊆ L → K ≠ L →
      ∀ M ∈ C, W ⊆ M → M = K ∨ M = L := by
    intro L el A ca la B cb lb ab M cm lm
    have ne : ∀ R ∈ C, L ⊆ R → L ≠ R := fun R cr lr e => (strict L el R cr lr).2 e.symm.subset
    have at' := (mem_erase.mp ca).1
    have bt := (mem_erase.mp cb).1
    have lt : L ≠ T := fun e => (co A ca).2.2 (e ▸ la)
    have eq : ({L,A,B,T} : Finset (Set α)) = D.filter fun R => L ⊆ R := by
      refine eq_of_subset_of_card_le ?_ ?_
      · exact insert_subset (mem_filter.mpr ⟨(mem_filter.mp el).1,Set.Subset.rfl⟩)
          (insert_subset (mem_filter.mpr ⟨(co A ca).1,la⟩)
          (insert_subset (mem_filter.mpr ⟨(co B cb).1,lb⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht,top L (mem_filter.mp el).1⟩))))
      rw [all L el]
      simp [ne A ca la,ne B cb lb,lt,ab,at',bt]
    have h : M ∈ D.filter fun R => L ⊆ R := mem_filter.mpr ⟨(co M cm).1,lm⟩
    rw [← eq,mem_insert,mem_insert,mem_insert,mem_singleton] at h
    exact ((h.resolve_left (ne M cm lm).symm).imp_right (fun e => e.resolve_right (mem_erase.mp cm).1))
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
