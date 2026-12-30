import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2
import Mathlib

open SimpleGraph
namespace OMA_Helpers
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

def Thin : Prop :=
  ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

def Chain (f : ℕ → α) (n : ℕ) : Prop :=
  (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
  ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j

/-- After starting at x and visiting S, an induced path uses at most t vertices in U. -/
def Bound (x : α) (S U : Finset α) (t : ℕ) : Prop :=
  ∀ (f : ℕ → α) (n : ℕ), 2 ≤ n → Chain G f n → f 0 = x → f 1 ∈ S →
    (∀ i, 2 ≤ i → i < n → f i ∈ U) → n ≤ t + 2

def front (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => f i

lemma prepend {x : α} {f : ℕ → α} {n : ℕ} (h : Chain G f n)
    (ha : G.Adj x (f 0)) (hb : ∀ i, 1 ≤ i → i < n → ¬ G.Adj x (f i) ∧ x ≠ f i) :
    Chain G (front x f) (n+1) := by
  constructor
  · rintro (_|i) hi
    · exact ha
    · exact h.1 i (by omega)
  · rintro (_|i) (_|j) hj hij
    · omega
    · exact hb j (by omega) (by omega)
    · omega
    · exact h.2 i j (by omega) (by omega)

/-- The first two steps together exclude at most one independent neighbor of x.
Each later vertex excludes at most one more. -/
lemma initial {x : α} {S U : Finset α} (h : Thin G)
    (hs : ∀ y ∈ S, G.Adj x y) (hu : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v)
    (I : Finset α) (ha : ∀ a ∈ I, G.Adj x a) (hi : G.IsIndepSet (I : Set α))
    (p : ℕ) (hp : SimpleGraph.path G = p + 3) (hc : p+2 ≤ I.card) :
    Bound G x S U p := by
  classical
  intro f n hn hf h0 h1 hU
  have hn' := le_path_of_fun' G f n hf.1 hf.2
  by_contra he
  let bad := fun i => I.filter (fun a => G.Adj a (f i))
  have small (i : ℕ) (hne : x ≠ f i) : (bad i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha' b hb'
    obtain ⟨aa, ab⟩ := mem_filter.mp ha'
    obtain ⟨ba, bb⟩ := mem_filter.mp hb'
    exact h hne (ha a aa) ab.symm (ha b ba) bb.symm
  let T := I.filter (fun a => a = f 1 ∨ G.Adj a (f 1))
  have st : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro a aa b bb
    obtain ⟨ma, ea⟩ := mem_filter.mp aa
    obtain ⟨mb, eb⟩ := mem_filter.mp bb
    by_contra hab
    rcases ea with ea|ea <;> rcases eb with eb|eb
    · exact hab (ea.trans eb.symm)
    · exact hi ma mb hab (ea.symm ▸ eb.symm)
    · exact hi ma mb hab (eb.symm ▸ ea)
    · exact hab (h (hs _ h1).ne (ha _ ma) ea.symm (ha _ mb) eb.symm)
  let B := (Ico 3 n).biUnion bad
  have sb : B.card ≤ n - 3 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ Ico 3 n, 1 := by
        apply sum_le_sum
        intro i mi
        obtain ⟨il, ir⟩ := mem_Ico.mp mi
        exact small i (hu _ (hU i (by omega) ir)).2
      _ = n - 3 := by simp
  have ns : ¬ I ⊆ T ∪ B := by
    intro sub
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨a, ma, na⟩ := not_subset.mp ns
  have nt : a ≠ f 1 ∧ ¬ G.Adj a (f 1) := by
    simpa [T, ma] using (show a ∉ T from fun m => na (mem_union_left _ m))
  have H : Chain G (front a f) (n+1) := by
    apply prepend G hf (by rw [h0]; exact (ha _ ma).symm)
    intro i il ir
    by_cases e : i = 1
    · subst i
      exact ⟨nt.2, nt.1⟩
    have no := hu _ (hU i (by omega) ir)
    refine ⟨?_, fun eq => no.1 (eq ▸ ha _ ma)⟩
    intro adj
    by_cases e2 : i = 2
    · subst i
      exact nt.1 (h no.2 (ha _ ma) adj.symm (hs _ h1) (hf.1 1 (by omega)).symm)
    exact na (mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_Ico.mpr ⟨by omega, ir⟩, mem_filter.mpr ⟨ma, adj⟩⟩))
  have := le_path_of_fun' G _ _ H.1 H.2
  omega

variable (I : α → Finset α)

def wt (V : Finset α) (v : α) := (I v ∩ V).card

lemma splitWt (U S : Finset α) (v : α) :
    wt I (U ∪ S) v ≤ wt I U v + wt I S v := by
  unfold wt
  rw [inter_union_distrib_left]
  exact card_union_le _ _

def Choices : Prop :=
  (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)

lemma incoming [DecidableRel G.Adj] (h : Thin G) (hi : Choices G I)
    {x : α} {S U : Finset α}
    (hs : ∀ y ∈ S, G.Adj x y) (hu : x ∉ U) :
    (∑ y ∈ S, wt I U y) ≤ U.card := by
  calc
    _ ≤ ∑ y ∈ S, (U.filter (G.Adj y)).card := by
      apply sum_le_sum
      intro y _
      apply card_le_card
      intro v hv
      obtain ⟨m, u⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨u, hi.1 y v m⟩
    _ = ∑ v ∈ U, (S.filter (fun y => G.Adj y v)).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _v ∈ U, 1 := by
      apply sum_le_sum
      intro v mv
      apply card_le_one.mpr
      intro a ma b mb
      obtain ⟨aS,av⟩ := mem_filter.mp ma
      obtain ⟨bS,bv⟩ := mem_filter.mp mb
      exact h (show x ≠ v from fun e => hu (e.symm ▸ mv)) (hs a aS) av.symm (hs b bS) bv.symm
    _ = _ := by simp

lemma localOne (h : Thin G) (hi : Choices G I) {y v : α} (hy : G.Adj y v)
    {T : Finset α} (ht : ∀ a ∈ T, G.Adj v a → a = y ∨ G.Adj y a) : wt I T v ≤ 1 := by
  apply card_le_one.mpr
  intro a ma b mb
  obtain ⟨ai,at'⟩ := mem_inter.mp ma
  obtain ⟨bi,bt⟩ := mem_inter.mp mb
  by_contra ab
  rcases ht a at' (hi.1 v a ai) with rfl|ha <;> rcases ht b bt (hi.1 v b bi) with eb|hb
  · exact ab eb.symm
  · exact hi.2 v ai bi ab hb
  · subst b
    exact hi.2 v ai bi ab ha.symm
  · exact ab (h hy.ne ha (hi.1 v _ ai) hb (hi.1 v _ bi))

/-- The choices from D into its own branch or S cost at most one per vertex.
Those into the rest of U cost at most one per destination. -/
lemma branch [DecidableRel G.Adj] (h : Thin G) (hi : Choices G I)
    {x y : α} {S U D : Finset α} (hs : ∀ a ∈ S, G.Adj x a)
    (hu : x ∉ U) (my : y ∈ S) (hy : y ∉ U)
    (hd : D ⊆ U) (ha : ∀ v ∈ D, G.Adj y v) :
    (∑ v ∈ D, wt I (U ∪ S) v) ≤ U.card := by
  have one (v) (mv : v ∈ D) : wt I (U ∪ S) v ≤ wt I (U \ D) v + 1 := by
    have e : U ∪ S = (U \ D) ∪ (D ∪ S) := by
      rw [← union_assoc, sdiff_union_of_subset hd]
    rw [e]
    refine (splitWt I _ _ _).trans (Nat.add_le_add_left ?_ _)
    apply localOne G I h hi (ha v mv)
    intro a ma av
    rcases mem_union.mp ma with m | m
    · exact Or.inr (ha a m)
    exact Or.inl (h (show x ≠ v from fun e => hu (e.symm ▸ hd mv))
        (hs _ m) av (hs _ my) (ha v mv).symm)
  have inc := incoming G I h hi ha (show y ∉ U \ D from fun m => hy (mem_sdiff.mp m).1)
  have := sum_le_sum one
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at this
  have := card_sdiff_add_card_eq_card hd
  omega

/-- Use the branch bound for small s and disjointness for large s. -/
lemma count {s t u b w q : ℕ} (hs : 0 < s) (hb : b ≤ u) (hq : q ≤ w)
    (hu : q ≤ s*u) (hw : s*w + (t+1)*b ≤ s*(t*u+b)+q) :
    w ≤ (t+1)*u := by
  by_contra! hh
  by_cases e : s ≤ t+1
  · have := Nat.mul_lt_mul_of_pos_left hh hs
    nlinarith [Nat.mul_le_mul_right b e]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show t+2 ≤ s by omega)
    nlinarith [Nat.mul_lt_mul_of_pos_left hh (show 0 < t+1+r by omega),
      Nat.mul_le_mul_left (r+1) hb]

/-- Every component in U touches S. -/
def Reached (S U : Finset α) : Prop :=
  ∀ T : Finset α, T ⊆ U → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) →
    ∃ a ∈ S, ∃ b ∈ T, G.Adj a b

def Whole (U : Finset α) : Prop :=
  ∀ T : Finset α, T ⊆ U → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → U ⊆ T

lemma shorten {x y : α} {S U D : Finset α} {t : ℕ}
    (hu : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v)
    (hs : ∀ a ∈ S, G.Adj x a) (my : y ∈ S)
    (hd : D ⊆ U) (ha : ∀ v ∈ D, G.Adj y v) (hne : D.Nonempty)
    (hb : Bound G x S U t) :
    0 < t ∧ Bound G y D (U \ D) (t-1) := by
  have aux (f : ℕ → α) (n : ℕ) (hn : 2 ≤ n) (hf : Chain G f n)
      (h0 : f 0 = y) (h1 : f 1 ∈ D) (hU : ∀ i, 2 ≤ i → i < n → f i ∈ U \ D) :
      n+1 ≤ t+2 := by
    have allU (i) (il : 1 ≤ i) (ir : i < n) : f i ∈ U := by
      by_cases e : i = 1
      · rw [e]
        exact hd h1
      exact (mem_sdiff.mp (hU i (by omega) ir)).1
    apply hb (front x f) _ (by omega)
    · exact prepend G hf (by rw [h0]; exact hs _ my) (fun i l r => hu _ (allU i l r))
    · rfl
    · change f 0 ∈ S
      rwa [h0]
    · rintro (_|i) l r
      · omega
      exact allU i (by omega) (by omega)
  constructor
  · obtain ⟨v,mv⟩ := hne
    have H : Chain G (front y (fun _ => v)) 2 := by
      constructor
      · intro i h
        obtain rfl : i = 0 := by omega
        exact ha _ mv
      · intros
        omega
    have := aux _ _ le_rfl H rfl mv (by intros; omega)
    omega
  · intro f n hn hf h0 h1 hU
    have := aux f n hn hf h0 h1 hU
    omega

lemma outside (h : Thin G) (hi : Choices G I)
    {x : α} {S U B D : Finset α} (hs : ∀ a ∈ S, G.Adj x a)
    (hu : x ∉ U) (touch : ∀ v ∈ U, ∀ a ∈ S, G.Adj a v → v ∈ B)
    (hd : D ⊆ B) :
    (∑ v ∈ U \ D, wt I S v) + D.card ≤ B.card := by
  have H (v) (mv : v ∈ U \ D) : wt I S v ≤ if v ∈ B \ D then 1 else 0 := by
    obtain ⟨vu,vd⟩ := mem_sdiff.mp mv
    split
    · apply card_le_one.mpr
      intro a ma b mb
      obtain ⟨ai,as'⟩ := mem_inter.mp ma
      obtain ⟨bi,bs⟩ := mem_inter.mp mb
      exact h (show x ≠ v from fun e => hu (e.symm ▸ vu))
        (hs _ as') (hi.1 v a ai) (hs _ bs) (hi.1 v b bi)
    · rename_i hn
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro a ma
      obtain ⟨ai,as'⟩ := mem_inter.mp ma
      exact hn (mem_sdiff.mpr ⟨touch v vu a as' (hi.1 v a ai).symm, vd⟩)
  have hc := sum_le_sum H
  rw [← card_filter] at hc
  have sub : ((U \ D).filter (fun v => v ∈ B \ D)) ⊆ B \ D :=
    fun v hv => (mem_filter.mp hv).2
  have := hc.trans (card_le_card sub)
  have := card_sdiff_add_card_eq_card hd
  omega

/-- Bound the number of chosen neighbors in U ∪ S, summed over U.
For each active y in S we recurse after moving to y and removing D y from U. -/
lemma rooted [DecidableRel G.Adj] (h : Thin G) (hi : Choices G I)
    (x : α) (S U : Finset α) (t : ℕ)
    (hs : ∀ a ∈ S, G.Adj x a) (hu : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v)
    (hr : Reached G S U) (hb : Bound G x S U t) :
    (∑ v ∈ U, wt I (U ∪ S) v) ≤ t * U.card := by
  classical
  induction U using Finset.strongInductionOn generalizing x S t with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ne
    · simp
    by_cases hw : Whole G U
    case neg =>
      unfold Whole at hw
      push Not at hw
      obtain ⟨T,ts,tn,tc,nt⟩ := hw
      have part (V : Finset α) (lt : V ⊂ U)
          (cl : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V) :
          (∑ v ∈ V, wt I (U ∪ S) v) ≤ t * V.card := by
        have reach : Reached G S V := by
          intro A av an ac
          apply hr A (av.trans lt.1) an
          exact fun a ma b mb e => ac a ma b (cl a (av ma) b mb e) e
        have bound : Bound G x S V t := by
          intro f n hn hf h0 h1 hU
          exact hb f n hn hf h0 h1 (fun i l r => lt.1 (hU i l r))
        refine le_trans (sum_le_sum ?_) (ih V lt x S t hs (fun v mv => hu v (lt.1 mv)) reach bound)
        intro v mv
        apply card_le_card
        intro a ma
        obtain ⟨ai,m⟩ := mem_inter.mp ma
        refine mem_inter.mpr ⟨ai, ?_⟩
        exact (mem_union.mp m).elim
          (fun au => mem_union_left _ (cl v mv a au (hi.1 v a ai))) (mem_union_right _)
      have p := part T ⟨ts,nt⟩ tc
      have q := part (U \ T) (by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨v,mv⟩ := tn
        exact fun s => (mem_sdiff.mp (s (ts mv))).2 mv) (by
          intro a ma b mb e
          exact mem_sdiff.mpr ⟨mb, fun bt => (mem_sdiff.mp ma).2
            (tc b bt a (mem_sdiff.mp ma).1 e.symm)⟩)
      rw [← sum_sdiff ts, ← card_sdiff_add_card_eq_card ts, mul_add]
      exact Nat.add_le_add q p
    have xu : x ∉ U := fun m => (hu _ m).2 rfl
    let D (y : α) := U.filter (G.Adj y)
    let A := S.filter (fun y => (D y).Nonempty)
    let B := A.biUnion D
    have sub (y) : D y ⊆ U := filter_subset _ _
    have adj (y) (v) (mv : v ∈ D y) : G.Adj y v := (mem_filter.mp mv).2
    have act (y) (my : y ∈ A) : y ∈ S ∧ (D y).Nonempty := mem_filter.mp my
    have touch (v) (mv : v ∈ U) (y) (my : y ∈ S) (e : G.Adj y v) : v ∈ B := by
      have m : v ∈ D y := mem_filter.mpr ⟨mv,e⟩
      exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨my,v,m⟩,m⟩
    have an : A.Nonempty := by
      obtain ⟨y,my,v,mv,e⟩ := hr U (by exact Subset.rfl) ne (by tauto)
      exact ⟨y,mem_filter.mpr ⟨my,v,mem_filter.mpr ⟨mv,e⟩⟩⟩
    have dis : Set.PairwiseDisjoint (A : Set α) D := by
      intro y my z mz yz
      apply Finset.disjoint_left.mpr
      intro v vy vz
      exact yz (h (hu v (sub y vy)).2 (hs y (act y my).1) (adj y v vy).symm
        (hs z (act z mz).1) (adj z v vz).symm)
    have bu : B ⊆ U := by
      intro v m
      obtain ⟨y,_,mv⟩ := mem_biUnion.mp m
      exact sub y mv
    have step (y) (my : y ∈ A) :
        0 < t ∧ (∑ v ∈ U \ D y, wt I U v) ≤ (t-1)*(U \ D y).card := by
      obtain ⟨ys,dn⟩ := act y my
      have hy (v) (mv : v ∈ U \ D y) : ¬ G.Adj y v ∧ y ≠ v := by
        obtain ⟨vu,vd⟩ := mem_sdiff.mp mv
        exact ⟨fun e => vd (mem_filter.mpr ⟨vu,e⟩), fun e => (hu v vu).1 (e ▸ hs y ys)⟩
      have reach : Reached G (D y) (U \ D y) := by
        intro T ts tn tc
        by_contra ng
        have ut : U ⊆ T := by
          apply hw T (ts.trans sdiff_subset) tn
          intro a ma b mb e
          by_cases bd : b ∈ D y
          · exact (ng ⟨b,bd,a,ma,e.symm⟩).elim
          exact tc a ma b (mem_sdiff.mpr ⟨mb,bd⟩) e
        obtain ⟨v,mv⟩ := dn
        exact (mem_sdiff.mp (ts (ut (sub y mv)))).2 mv
      have lt : U \ D y ⊂ U := by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨v,mv⟩ := dn
        exact fun s => (mem_sdiff.mp (s (sub y mv))).2 mv
      obtain ⟨pos,bd⟩ := shorten G hu hs ys (sub y) (adj y) dn hb
      have H := ih _ lt y (D y) (t-1) (adj y) hy reach bd
      rw [sdiff_union_of_subset (sub y)] at H
      exact ⟨pos,H⟩
    obtain ⟨z,mz⟩ := an
    have pos := (step z mz).1
    let W := wt I (U ∪ S)
    have each (y) (my : y ∈ A) :
        (∑ v ∈ U, W v) + t * (D y).card ≤
        ((t-1)*U.card+B.card) + ∑ v ∈ D y, W v := by
      have out := outside G I h hi hs xu touch
        (show D y ⊆ B from fun v mv => mem_biUnion.mpr ⟨y,my,mv⟩)
      have spl := sum_le_sum (s := U \ D y) (fun v _ => splitWt I U S v)
      rw [sum_add_distrib] at spl
      have sm := (step y my).2
      have eq := sum_sdiff (sub y) (f := W)
      have ce := card_sdiff_add_card_eq_card (sub y)
      have ar : (t-1)*(U \ D y).card + t*(D y).card =
          (t-1)*U.card + (D y).card := by
        rw [← ce, mul_add]
        have := congrArg (fun k => k * (D y).card) (show t-1+1=t by omega)
        simp only [add_mul, one_mul] at this
        omega
      change (∑ v ∈ U \ D y, W v) ≤ _ at spl
      omega
    have all := sum_le_sum each
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← card_biUnion dis,
      sum_add_distrib, sum_const, smul_eq_mul, ← sum_biUnion dis] at all
    have small : (∑ v ∈ B, W v) ≤ A.card * U.card := by
      unfold B
      rw [sum_biUnion dis]
      calc
        _ ≤ ∑ _y ∈ A, U.card := by
          apply sum_le_sum
          intro y my
          have ys := (act y my).1
          exact branch G I h hi hs xu ys (fun m => (hu y m).1 (hs y ys)) (sub y) (adj y)
        _ = _ := by simp
    have big : (∑ v ∈ B, W v) ≤ ∑ v ∈ U, W v :=
      sum_le_sum_of_subset bu
    have te : t-1+1=t := by omega
    have r := count (t := t-1) (card_pos.mpr (show A.Nonempty from ⟨z,mz⟩))
      (card_le_card bu) big small (by rw [te]; exact all)
    rwa [te] at r

lemma total [DecidableRel G.Adj] (h : Thin G) (hi : Choices G I)
    (hc : G.Connected) (x : α) (p : ℕ) (hp : SimpleGraph.path G = p+3)
    (hx : p+2 ≤ (I x).card) (pp : 1 ≤ p) :
    (∑ v, (I v).card) ≤ (p+1) * Fintype.card α := by
  let S := univ.filter (G.Adj x)
  let U := univ.filter (fun v => ¬ G.Adj x v ∧ x ≠ v)
  have sm (v) : v ∈ S ↔ G.Adj x v := by simp [S]
  have um (v) : v ∈ U ↔ ¬ G.Adj x v ∧ x ≠ v := by simp [U]
  have hs : ∀ a ∈ S, G.Adj x a := fun a => (sm a).mp
  have hu : ∀ a ∈ U, ¬ G.Adj x a ∧ x ≠ a := fun a => (um a).mp
  have xu : x ∉ U := fun m => (hu _ m).2 rfl
  have xs : x ∉ S := fun m => G.irrefl (hs _ m)
  have ds : Disjoint U S := Finset.disjoint_left.mpr fun v m n => (hu v m).1 (hs v n)
  have cv : insert x (U ∪ S) = univ := by
    ext v
    simp only [mem_insert, mem_union, um, sm, mem_univ, iff_true]
    by_cases e : x = v
    · exact Or.inl e.symm
    by_cases a : G.Adj x v
    · exact Or.inr (Or.inr a)
    exact Or.inr (Or.inl ⟨a,e⟩)
  have nx : x ∉ U ∪ S := by simp [xu,xs]
  have reach : Reached G S U := by
    intro T ts tn tc
    obtain ⟨v,mv⟩ := tn
    obtain ⟨d,_,ma,mb⟩ := (hc v x).some.exists_boundary_dart (T : Set α) mv
      (show x ∉ T from fun m => xu (ts m))
    have no : d.snd ∉ U := fun m => mb (tc d.fst ma d.snd m d.adj)
    refine ⟨d.snd, ?_, d.fst, ma, d.adj.symm⟩
    apply (sm _).mpr
    by_contra ng
    exact no ((um _).mpr ⟨ng, fun e => (hu _ (ts ma)).1 (e.symm ▸ d.adj.symm)⟩)
  have bd := initial G h hs hu (I x) (hi.1 x) (hi.2 x) p hp hx
  have r := rooted G I h hi x S U p hs hu reach bd
  have eq (v) (mv : v ∈ U) : wt I (U ∪ S) v = (I v).card := by
    apply congrArg Finset.card
    apply inter_eq_left.mpr
    intro a ma
    have m := mem_univ a
    rw [← cv, mem_insert] at m
    exact m.resolve_left (by rintro rfl; exact (hu v mv).1 (hi.1 v _ ma).symm)
  rw [sum_congr rfl eq] at r
  have sy (y) (my : y ∈ S) : (I y).card ≤ wt I U y + 1 := by
    have c : U ∪ insert x S = univ := by rw [union_insert, cv]
    have w := splitWt I U (insert x S) y
    have one : wt I (insert x S) y ≤ 1 := by
      apply localOne G I h hi (hs y my)
      intro a ma _
      exact (mem_insert.mp ma).imp_right (hs a)
    rw [c, show wt I univ y = (I y).card by simp [wt]] at w
    omega
  have sb := sum_le_sum sy
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at sb
  have inc := incoming G I h hi hs xu
  have ix : (I x).card ≤ S.card := card_le_card fun a ma => (sm a).mpr (hi.1 x a ma)
  have card : Fintype.card α = U.card + S.card + 1 := by
    rw [← card_univ, ← cv, card_insert_of_notMem nx, card_union_of_disjoint ds]
  rw [← cv, sum_insert nx, sum_union ds, card]
  have := Nat.mul_le_mul_right S.card pp
  simp only [mul_add, add_mul, one_mul, mul_one]
  omega

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.H1 := by
  intro α _ _ _ G hc h4 hr hp hv he
  classical
  have h : Thin G := by
    intro x y a b xy xa ya xb yb
    by_contra ab
    exact h4 ⟨x,a,y,b,xa.ne,xy,xb.ne,ya.ne.symm,ab,yb.ne,xa,ya.symm,yb,xb.symm⟩
  choose I ha hi heq using
    OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.exists_indepNeighbors G
  obtain ⟨x,hx⟩ := hv
  let p := SimpleGraph.path G - 3
  have pe : SimpleGraph.path G = p + 3 := by omega
  have H := total G I h ⟨ha,hi⟩ hc x p pe (by rw [heq]; omega) (by omega)
  simp only [heq] at H
  have hl : SimpleGraph.l G ≤ ((p+1 : ℕ) : ℝ) := by
    have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
    rw [div_le_iff₀ hn]
    exact_mod_cast H
  rw [hr,pe]
  push_cast at hl ⊢
  linarith
