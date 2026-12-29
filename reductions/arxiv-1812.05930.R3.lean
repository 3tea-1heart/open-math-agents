import OMAStatements.S_arxiv_1812_05930

/-!
# Prices on conflicts of induced matchings

Credit to d5 for the independent high-load reduction and the sparse high-load
case. The local selection argument below allows arbitrary groups of high
vertices and explicitly charges the excess left outside a group.
-/

namespace OMA.R_arxiv_1812_05930_R3
open OMA.S_arxiv_1812_05930 Finset
open scoped Classical

section Selection
variable {E : Type} [DecidableEq E] {A F M : Finset E} {R : E → E → Prop}

theorem extend_one (sym : ∀ a b, R a b → R b a)
    (hm : ∀ a ∈ M, ∀ b ∈ M, R a b → a = b)
    {e} (he : ∀ a ∈ M, ¬ R e a) :
    ∀ a ∈ insert e M, ∀ b ∈ insert e M, R a b → a = b := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
  · rfl
  · exact (he _ hb1 hab).elim
  · exact (he _ ha1 (sym _ _ hab)).elim
  · exact hm _ ha1 _ hb1 hab

theorem choose_local (sym : ∀ a b, R a b → R b a)
    (self : ∀ a ∈ F, R a a) (cost : E → ℝ) :
    ∃ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, R a b → a = b) ∧
      (∀ f ∈ F, ∃ e ∈ M, R f e) ∧
      ∀ e ∈ M, let P := F.filter fun f => ∀ a ∈ M, R f a → a = e
               e ∈ P ∧ (∀ a ∈ P, ∀ b ∈ P, R a b) ∧ ∀ a ∈ P, cost e ≤ cost a := by
  let Q : Finset E → Prop := fun L => ∀ a ∈ L, ∀ b ∈ L, R a b → a = b
  let T := F.powerset.filter Q
  obtain ⟨K,hK,hmax⟩ := exists_max_image T card ⟨∅, by simp [T,Q]⟩
  obtain ⟨M,hM,hmin⟩ := exists_min_image (T.filter (fun L => L.card = K.card))
    (fun L => ∑ a ∈ L, cost a) ⟨K, mem_filter.mpr ⟨hK,rfl⟩⟩
  obtain ⟨hMt,hsize⟩ := mem_filter.mp hM
  obtain ⟨hMs,hm⟩ := mem_filter.mp hMt
  unfold Q at hm
  have sub := mem_powerset.mp hMs
  refine ⟨M,sub,hm,?_,?_⟩
  · intro f hf
    by_contra! h
    have fM : f ∉ M := fun h' => h f h' (self f hf)
    have le := hmax (insert f M)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf sub), extend_one sym hm h⟩)
    rw [card_insert_of_notMem fM,hsize] at le
    omega
  intro e he
  let P := F.filter fun f => ∀ a ∈ M, R f a → a = e
  have aux (a) (ha : a ∈ P) :
      a ∈ F ∧ a ∉ M.erase e ∧ insert a (M.erase e) ∈ T ∧
        (insert a (M.erase e)).card = K.card := by
    obtain ⟨haf,hp⟩ := mem_filter.mp ha
    have no : ∀ b ∈ M.erase e, ¬ R a b := by
      intro b hb h
      exact (mem_erase.mp hb).1 (hp b (mem_erase.mp hb).2 h)
    have ne : a ∉ M.erase e := fun h => no _ h (self a haf)
    refine ⟨haf,ne,mem_filter.mpr ⟨mem_powerset.mpr (insert_subset haf
      ((erase_subset _ _).trans sub)), extend_one sym ?_ no⟩,?_⟩
    · exact fun x hx y hy => hm x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    · rw [card_insert_of_notMem ne, card_erase_add_one he,hsize]
  refine ⟨mem_filter.mpr ⟨sub he,fun b hb h => (hm e he b hb h).symm⟩,?_,?_⟩
  · intro a ha b hb
    by_contra h
    obtain ⟨haf,_,hat,hak⟩ := aux a ha
    obtain ⟨hbf,hp⟩ := mem_filter.mp hb
    have no : ∀ x ∈ insert a (M.erase e), ¬ R b x := by
      intro x hx hbx
      rcases mem_insert.mp hx with rfl | hx
      · exact h (sym _ _ hbx)
      · exact (mem_erase.mp hx).1 (hp x (mem_erase.mp hx).2 hbx)
    have le := hmax (insert b (insert a (M.erase e))) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hbf (mem_powerset.mp (mem_filter.mp hat).1)),
       extend_one sym (mem_filter.mp hat).2 no⟩)
    rw [card_insert_of_notMem (fun hb' => no _ hb' (self _ hbf)),hak] at le
    omega
  · intro a ha
    obtain ⟨_,hne,ht,hk⟩ := aux a ha
    have le := hmin _ (mem_filter.mpr ⟨ht,hk⟩)
    rw [sum_insert hne] at le
    linarith [sum_erase_add M cost he]

theorem count_private (b : E → ℝ) (nb : ∀ f ∈ A, 0 ≤ b f)
    (sub : F ⊆ A) (cov : ∀ f ∈ F, ∃ e ∈ M, R f e) :
    2 * (∑ f ∈ F, b f) + (∑ f ∈ A with f ∉ F ∧ ∃ e ∈ M, R f e, b f) ≤
      ∑ e ∈ M, ((∑ f ∈ A with R f e, b f) +
        ∑ f ∈ F with ∀ a ∈ M, R f a → a = e, b f) := by
  have point (f) (hf : f ∈ A) :
      (if f ∈ F then 2*b f else 0) + (if f ∉ F ∧ ∃ e ∈ M, R f e then b f else 0) ≤
      ∑ e ∈ M, ((if R f e then b f else 0) +
        (if f ∈ F ∧ ∀ a ∈ M, R f a → a = e then b f else 0)) := by
    let g := fun e => (if R f e then b f else 0) +
        (if f ∈ F ∧ ∀ a ∈ M, R f a → a = e then b f else 0)
    have ng (e) (_ : e ∈ M) : 0 ≤ g e := by
      dsimp [g]; split_ifs <;> linarith [nb f hf]
    by_cases ff : f ∈ F
    · obtain ⟨e,he,hr⟩ := cov f ff
      rw [if_pos ff, if_neg (show ¬ (f ∉ F ∧ ∃ e ∈ M, R f e) from fun h => h.1 ff),add_zero]
      by_cases un : ∀ a ∈ M, R f a → a = e
      · apply le_trans _ (single_le_sum ng he)
        simp only [g, if_pos hr, if_pos (And.intro ff un),two_mul]
        all_goals exact le_rfl
      · push Not at un
        obtain ⟨a,ha,ra,ne⟩ := un
        have le := sum_le_sum_of_subset_of_nonneg (f := g)
          (show ({a,e} : Finset E) ⊆ M from insert_subset ha (singleton_subset_iff.mpr he)) (fun x hx _ => ng x hx)
        apply le_trans _ le
        rw [sum_pair ne]
        simp only [g,if_pos ra,if_pos hr]
        split_ifs <;> linarith [nb f hf]
    · rw [if_neg ff, zero_add]
      split
      · next h =>
          obtain ⟨e,he,hr⟩ := h.2
          apply le_trans _ (single_le_sum ng he)
          simp [g,hr,ff]
      · exact sum_nonneg ng
  have filt (p : E → Prop) [DecidablePred p] : (A.filter fun f => f ∈ F ∧ p f) = F.filter p := by
    ext f; simp only [mem_filter]; exact ⟨fun h => h.2,fun h => ⟨sub h.1,h⟩⟩
  have le := sum_le_sum point
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, show A.filter (· ∈ F) = F by
    ext f; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub h),
    ← mul_sum, sum_comm] at le
  refine le.trans (le_of_eq (sum_congr rfl ?_))
  intro e he
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filt (fun f => ∀ a ∈ M, R f a → a = e)]

/-- A price bound on one region at a time pays for the whole deletion. -/
theorem delete_step (sym : ∀ a b, R a b → R b a)
    (self : ∀ a ∈ A, R a a) (x : E → ℝ) (B : ℝ)
    (cert : ∃ F ⊆ A, F.Nonempty ∧ ∃ b : E → ℝ, (∀ f ∈ A, 0 ≤ b f) ∧
      (∑ f ∈ F, x f) ≤ ∑ f ∈ F, b f ∧ (∀ f ∈ A, f ∉ F → 2*x f ≤ b f) ∧
      ∀ P ⊆ F, P.Nonempty → (∀ a ∈ P, ∀ d ∈ P, R a d) →
        (∀ f ∈ F, (∀ e, (∀ a ∈ P, ¬ R a e) → ¬ R f e) → f ∈ P) →
        ∃ e ∈ P, (∑ f ∈ A with R f e, b f) + (∑ f ∈ P, b f) ≤ 2*B) :
    ∃ M ⊆ A, (∀ a ∈ M, ∀ d ∈ M, R a d → a = d) ∧
      ∃ L ⊂ A, (∀ f, f ∈ L ↔ f ∈ A ∧ ∀ e ∈ M, ¬ R f e) ∧
        (∑ f ∈ A, x f) ≤ B*M.card + ∑ f ∈ L, x f := by
  obtain ⟨F,hF,⟨g,hg⟩,b,nb,pay,out,bound⟩ := cert
  let cost (e : E) := ∑ f ∈ A with R f e, b f
  obtain ⟨M,hM,hm,cov,sw⟩ := choose_local sym (fun a ha => self a (hF ha)) cost
  have total := count_private b nb hF cov
  have top : 2 * (∑ f ∈ F, b f) + (∑ f ∈ A with f ∉ F ∧ ∃ e ∈ M, R f e, b f) ≤
      ∑ _e ∈ M, 2*B := by
    refine total.trans (sum_le_sum ?_)
    intro e he
    obtain ⟨ep,cl,cheap⟩ := sw e he
    let P := F.filter fun f => ∀ a ∈ M, R f a → a = e
    have closed : ∀ f ∈ F, (∀ j, (∀ a ∈ P, ¬ R a j) → ¬ R f j) → f ∈ P := by
      intro f hf hit
      refine mem_filter.mpr ⟨hf,?_⟩
      intro j hj hfj
      by_contra ne
      exact hit j (fun a ha haj => ne ((mem_filter.mp ha).2 j hj haj)) hfj
    obtain ⟨a,ha,le⟩ := bound P (filter_subset _ _) ⟨e,ep⟩ cl closed
    exact (add_le_add (cheap a ha) le_rfl).trans le
  rw [sum_const,nsmul_eq_mul] at top
  let D := A.filter fun f => f ∉ F ∧ ∃ e ∈ M, R f e
  have hD : D ⊆ A \ F := by
    intro f hf
    obtain ⟨h,h',_⟩ := mem_filter.mp hf
    exact mem_sdiff.mpr ⟨h,h'⟩
  have le : 2 * (∑ f ∈ D, x f) ≤ ∑ f ∈ D, b f := by
    rw [mul_sum]
    exact sum_le_sum fun f hf => out f (mem_filter.mp hf).1 (mem_filter.mp hf).2.1
  refine ⟨M,hM.trans hF,hm,(A \ F) \ D,⟨(sdiff_subset.trans sdiff_subset),?_⟩,?_,?_⟩
  · exact fun bad => (mem_sdiff.mp (mem_sdiff.mp (bad (hF hg))).1).2 hg
  · intro f
    constructor
    · intro hf
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hf
      obtain ⟨h3,h4⟩ := mem_sdiff.mp h1
      exact ⟨h3, fun e he hr => h2 (mem_filter.mpr ⟨h3,h4,e,he,hr⟩)⟩
    · rintro ⟨hf,no⟩
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hf,?_⟩,?_⟩
      · intro h
        obtain ⟨e,he,hr⟩ := cov f h
        exact no e he hr
      · intro h
        obtain ⟨e,he,hr⟩ := (mem_filter.mp h).2.2
        exact no e he hr
  · change 2 * (∑ f ∈ F, b f) + (∑ f ∈ D, b f) ≤ _ at top
    linarith only [top,pay,le,sum_sdiff (f := x) hF,sum_sdiff (f := x) hD]

end Selection

section Graph
variable {n : ℕ} {G : SimpleGraph (Fin n)}
  {A : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ}

theorem edge_adj {u v : Fin n} : s(u,v) ∈ edges G ↔ G.Adj u v := by
  simp [edges]

theorem adj_from_mem {e} (he : e ∈ edges G) {a} (ha : a ∈ e) :
    ∃ b, e = s(a,b) ∧ G.Adj a b := by
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ha
  exact ⟨b,rfl,edge_adj.mp he⟩

theorem self_hit (e) (he : e ∈ edges G) :
    ∃ u ∈ e, ∃ v ∈ e, G.Adj u v := by
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨u,by simp,v,by simp,edge_adj.mp he⟩

theorem hit_sym (e f : Sym2 (Fin n))
    (h : ∃ u ∈ e, ∃ v ∈ f, G.Adj u v) : ∃ u ∈ f, ∃ v ∈ e, G.Adj u v := by
  obtain ⟨u,hu,v,hv,ha⟩ := h
  exact ⟨v,hv,u,hu,ha.symm⟩

theorem to_matching (sub : A ⊆ edges G)
    (hm : ∀ a ∈ A, ∀ b ∈ A, (∃ u ∈ a, ∃ v ∈ b, G.Adj u v) → a = b) :
    inducedMatching G A := by
  refine ⟨sub,?_⟩
  intro e he
  have meet (f) (hf : f ∈ incidentBlock G e ∩ A) : ∃ u ∈ e, u ∈ f := by
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr
      (mem_filter.mp (mem_inter.mp hf).1).2
    simpa using (show ∃ v, v ∈ e.toFinset ∧ v ∈ f.toFinset from ⟨u,mem_inter.mp hu⟩)
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨u,hu,ua⟩ := meet a ha
  obtain ⟨v,hv,vb⟩ := meet b hb
  have ha' := (mem_inter.mp ha).2
  refine hm a ha' b (mem_inter.mp hb).2 ?_
  obtain ⟨w,rfl,uw⟩ := adj_from_mem he hu
  rcases Sym2.mem_iff.mp hv with h | h
  · subst v
    obtain ⟨d,rfl,ud⟩ := adj_from_mem (sub ha') ua
    exact ⟨d,by simp,u,vb,ud.symm⟩
  · subst v
    exact ⟨u,ua,w,vb,uw⟩

theorem in_star {e f : Sym2 (Fin n)} (hf : f ∈ edges G)
    {a} (ha : a ∈ e) (hb : a ∈ f) : f ∈ incidentBlock G e :=
  mem_filter.mpr ⟨hf,nonempty_iff_ne_empty.mp ⟨a,mem_inter.mpr ⟨by simpa,by simpa⟩⟩⟩

theorem load_le (sub : A ⊆ edges G) (hx : feasible G x) (a : Fin n) :
    (∑ e ∈ A with a ∈ e, x e) ≤ 1 := by
  rcases (A.filter fun e => a ∈ e).eq_empty_or_nonempty with h|⟨f,hf⟩
  · simp [h]
  refine le_trans ?_ (hx.2 f (sub (mem_filter.mp hf).1))
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact in_star (sub (mem_filter.mp he).1) (mem_filter.mp hf).2 (mem_filter.mp he).2
  · exact fun e he _ => hx.1 e (mem_filter.mp he).1

theorem load_pair (sub : A ⊆ edges G) (hx : feasible G x) {a b : Fin n} (hab : G.Adj a b) :
    (∑ e ∈ A with a ∈ e, x e) + (∑ e ∈ A with b ∈ e, x e) ≤ 1 + x s(a,b) := by
  have he := edge_adj.mpr hab
  rw [← sum_union_inter]
  apply add_le_add
  · refine le_trans ?_ (hx.2 _ he)
    apply sum_le_sum_of_subset_of_nonneg
    · intro f hf
      rcases mem_union.mp hf with h|h
      · exact in_star (sub (mem_filter.mp h).1) (a := a) (by simp) (mem_filter.mp h).2
      · exact in_star (sub (mem_filter.mp h).1) (a := b) (by simp) (mem_filter.mp h).2
    · exact fun e h _ => hx.1 e (mem_filter.mp h).1
  · rw [← sum_singleton x s(a,b)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro f hf
      obtain ⟨h1,h2⟩ := mem_inter.mp hf
      obtain ⟨d,rfl⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp h1).2
      have eq := (Sym2.mem_iff.mp (mem_filter.mp h2).2).resolve_left hab.ne.symm
      simp [eq]
    · intro e h _
      rw [mem_singleton.mp h]
      exact hx.1 _ he

theorem load_neighbors [DecidableRel G.Adj] (hx : feasible G x) (a : Fin n) :
    (∑ b ∈ G.neighborFinset a, x s(a,b)) ≤ 1 := by
  let N := G.neighborFinset a
  let f := fun b => s(a,b)
  have inj : Set.InjOn f N := by
    intro b hb c hc he
    rcases Sym2.eq_iff.mp he with h|h
    · exact h.2
    · exact h.2.trans h.1
  change (∑ b ∈ N, x (f b)) ≤ _
  rw [← sum_image inj]
  refine le_trans ?_ (load_le (A := edges G) (Subset.refl _) hx a)
  apply sum_le_sum_of_subset_of_nonneg
  · intro e h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨edge_adj.mpr (G.mem_neighborFinset _ _ |>.mp hb),by simp [f]⟩
  · exact fun e h _ => hx.1 e (mem_filter.mp h).1

/-- Reduce selected star sums to at most a half, paying only their excess. -/
theorem trim_set (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (hx : feasible G x) :
    ∃ y, feasible G y ∧ (∀ e ∈ edges G, y e ≤ x e) ∧
      (∀ u ∈ Q, (∑ e ∈ edges G with u ∈ e, y e) ≤ 1/2) ∧
      (∑ e ∈ edges G, x e) ≤ (∑ e ∈ edges G, y e) +
        ∑ u ∈ Q, max 0 ((∑ e ∈ edges G with u ∈ e, x e) - 1/2) := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨x,hx,fun _ _ => le_rfl,by simp,by simp⟩
  | @insert a Q ha ih =>
    obtain ⟨y,hy,le,cap,cost⟩ := ih
    let T := (edges G).filter fun e => a ∈ e
    let t := ∑ e ∈ T, y e
    rw [sum_insert ha]
    by_cases ht : t ≤ 1/2
    · refine ⟨y,hy,le,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|h
        · exact ht
        · exact cap u h
      · exact cost.trans (add_le_add le_rfl (le_add_of_nonneg_left (le_max_left ..)))
    have pos : 0 < t := by linarith
    let k := (1/2:ℝ) / t
    have kp : 0 ≤ k := by unfold k; positivity
    have kl : k ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
    let z := fun e => if e ∈ T then k*y e else y e
    have zle (e) (he : e ∈ edges G) : z e ≤ y e := by
      dsimp [z]; split
      · exact mul_le_of_le_one_left (hy.1 e he) kl
      · exact le_rfl
    have hcap : (∑ e ∈ T, z e) = 1/2 := by
      calc
        _ = ∑ e ∈ T, k*y e := sum_congr rfl fun e he => if_pos he
        _ = _ := by rw [← mul_sum]; exact div_mul_cancel₀ _ pos.ne'
    refine ⟨z,⟨?_,?_⟩,fun e he => (zle e he).trans (le e he),?_,?_⟩
    · intro e he
      dsimp [z]; split
      · exact mul_nonneg kp (hy.1 e he)
      · exact hy.1 e he
    · intro e he
      exact (sum_le_sum fun f hf => zle f (mem_filter.mp hf).1).trans (hy.2 e he)
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact hcap.le
      · exact (sum_le_sum fun e he => zle e (mem_filter.mp he).1).trans (cap u h)
    · have out : (∑ e ∈ edges G \ T, z e) = ∑ e ∈ edges G \ T, y e :=
        sum_congr rfl fun e he => if_neg (mem_sdiff.mp he).2
      have st : T ⊆ edges G := filter_subset _ _
      have old : (∑ e ∈ T, y e) - 1/2 ≤ max 0 ((∑ e ∈ T, x e) - 1/2) :=
        le_max_of_le_right (sub_le_sub (sum_le_sum fun e he => le e (st he)) le_rfl)
      unfold T at *
      linarith only [out,cost,old,hcap,sum_sdiff (f := y) st,sum_sdiff (f := z) st]

theorem union_charge {α β : Type} [DecidableEq β] (S : Finset α) (T : α → Finset β)
    (g : β → ℝ) (ng : ∀ i, 0 ≤ g i) :
    (∑ j ∈ S.biUnion T, g j) ≤ ∑ i ∈ S, ∑ j ∈ T i, g j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := T i) (s₂ := S.biUnion T) (f := g)
    have non := sum_nonneg (s := T i ∩ S.biUnion T) (fun j _ => ng j)
    linarith

theorem trim_high [DecidableRel G.Adj] (hx : feasible G x) :
    ∃ y, feasible G y ∧
      (∀ a b, G.Adj a b → (∑ e ∈ edges G with a ∈ e, y e) ≤ 1/2 ∨
        (∑ e ∈ edges G with b ∈ e, y e) ≤ 1/2) ∧
      ∃ K, inducedMatching G K ∧
        (∑ e ∈ edges G, x e) ≤ (∑ e ∈ edges G, y e) + 2*K.card := by
  let t (a : Fin n) := ∑ e ∈ edges G with a ∈ e, x e
  let H := fun a => 1/2 < t a
  let F := (edges G).filter fun e => ∀ a ∈ e, H a
  let R := fun e f : Sym2 (Fin n) => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b
  have sub : F ⊆ edges G := filter_subset _ _
  obtain ⟨K,hk,hm,hc,-⟩ := choose_local (R := R) (hit_sym (G:=G))
    (fun a ha => self_hit a (sub ha)) (fun _ => 0)
  let N := fun e : Sym2 (Fin n) => e.toFinset.biUnion (fun a => G.neighborFinset a)
  let g := fun a => max 0 (t a - 1/2)
  have ng (i) : 0 ≤ g i := le_max_left ..
  have single (a : Fin n) (ha : H a) : (∑ i ∈ G.neighborFinset a, g i) ≤ 1 := by
    apply le_trans _ (load_neighbors hx a)
    apply sum_le_sum
    intro i hi
    have adj := (G.mem_neighborFinset _ _).mp hi
    have hp : t a + t i ≤ 1 + x s(a,i) := load_pair (Subset.refl _) hx adj
    refine max_le (hx.1 _ (edge_adj.mpr adj)) ?_
    change 1/2 < t a at ha
    linarith
  have edge (e) (he : e ∈ K) : (∑ i ∈ N e, g i) ≤ 2 := by
    refine (union_charge e.toFinset (fun a => G.neighborFinset a) g ng).trans ?_
    have h := (mem_filter.mp (hk he)).2
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ne := (edge_adj.mp (sub (hk he))).ne
      simp only [Sym2.toFinset_mk_eq, sum_pair ne]
      linarith [single a (h a (by simp)),single b (h b (by simp))]
  obtain ⟨y,hy,le,cap,cost⟩ := trim_set G (K.biUnion N) hx
  refine ⟨y,hy,?_,K,to_matching (hk.trans sub) hm,cost.trans (add_le_add le_rfl ?_)⟩
  · intro a b hab
    by_contra! bad
    have high (u) (hu : 1/2 < ∑ e ∈ edges G with u ∈ e, y e) : H u :=
      lt_of_lt_of_le hu (sum_le_sum fun e he => le e (mem_filter.mp he).1)
    have he : s(a,b) ∈ F := by
      refine mem_filter.mpr ⟨edge_adj.mpr hab,?_⟩
      intro u hu
      rcases Sym2.mem_iff.mp hu with rfl|rfl
      · exact high _ bad.1
      · exact high _ bad.2
    obtain ⟨e,he',u,hu,v,hv,adj⟩ := hc _ he
    have hit : u ∈ K.biUnion N := mem_biUnion.mpr
      ⟨e,he',mem_biUnion.mpr ⟨v,by simpa using hv,(G.mem_neighborFinset _ _).mpr adj.symm⟩⟩
    rcases Sym2.mem_iff.mp hu with rfl|rfl
    · exact bad.1.not_ge (cap _ hit)
    · exact bad.2.not_ge (cap _ hit)
  · refine (union_charge K N g ng).trans ((sum_le_sum edge).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_comm]

variable {S : Finset (Fin n)} {P : Finset (Sym2 (Fin n))}

/-- Among the endpoints opposite S, choose one with the fewest neighbors
in the S-side support. Its own edge sees every opposite endpoint. -/
theorem private_side (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (sub : P ⊆ edges G) (cross : ∀ e ∈ P, ∃ a ∈ e, a ∈ S)
    (full : ∀ a ∈ S, ∀ b ∈ S, ∀ d z, s(a,d) ∈ P → s(b,z) ∈ P → G.Adj a z → s(a,z) ∈ P)
    (ne : P.Nonempty)
    (cl : ∀ e ∈ P, ∀ f ∈ P, ∃ u ∈ e, ∃ v ∈ f, G.Adj u v) :
    ∃ a ∈ S, ∃ y, s(a,y) ∈ P ∧
      ∀ f ∈ P, ∃ z ∈ f, z ∉ S ∧ (G.Adj a z ∨ G.Adj y z) := by
  let W := S.filter fun a => ∃ e ∈ P, a ∈ e
  let T := fun z => W.filter fun a => G.Adj z a
  let Y := univ.filter fun z => ∃ a ∈ S, s(a,z) ∈ P
  have oriented (e) (he : e ∈ P) : ∃ a ∈ S, ∃ z, e = s(a,z) := by
    obtain ⟨a,ha,hs⟩ := cross e he
    exact ⟨a,hs,Sym2.mem_iff_exists.mp ha⟩
  have yn : Y.Nonempty := by
    obtain ⟨e,he⟩ := ne
    obtain ⟨a,ha,y,rfl⟩ := oriented e he
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,a,ha,he⟩⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image Y (fun z => (T z).card) yn
  obtain ⟨a,ha,hp⟩ := (mem_filter.mp hy).2
  refine ⟨a,ha,y,hp,?_⟩
  intro f hf
  obtain ⟨b,hb,z,rfl⟩ := oriented f hf
  have bz := edge_adj.mp (sub hf)
  refine ⟨z,by simp,fun hz => ind b hb z hz bz,?_⟩
  by_contra! no
  have inc : T z ⊆ T y := by
    intro c hc
    obtain ⟨wc,zc⟩ := mem_filter.mp hc
    obtain ⟨sc,e,he,ce⟩ := mem_filter.mp wc
    obtain ⟨d,rfl⟩ := Sym2.mem_iff_exists.mp ce
    by_cases yc : G.Adj y c
    · exact mem_filter.mpr ⟨wc,yc⟩
    -- A private region can be completed on its endpoints. The following
    -- argument uses the cross edge c-z itself when it belongs to P.
    have hcz := full c sc b hb d z he hf zc.symm
    obtain ⟨i,hi,j,hj,hij⟩ := cl _ hp _ hcz
    rcases Sym2.mem_iff.mp hi with rfl|rfl <;> rcases Sym2.mem_iff.mp hj with rfl|rfl
    · exact (ind _ ha _ sc hij).elim
    · exact (no.1 hij).elim
    · exact (yc hij).elim
    · exact (no.2 hij).elim
  have ay := edge_adj.mp (sub hp)
  have mem : a ∈ T y :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨ha,_,hp,by simp⟩,ay.symm⟩
  have lt := card_lt_card (show T z ⊂ T y from
    ⟨inc,fun back => no.1 (mem_filter.mp (back mem)).2.symm⟩)
  exact lt.not_ge (hmin z (mem_filter.mpr ⟨mem_univ _,b,hb,hf⟩))

theorem private_full
    (active : ∀ a d b z, s(a,d) ∈ A → s(b,z) ∈ A → G.Adj a z → s(a,z) ∈ A)
    (pA : P ⊆ A)
    (closed : ∀ f ∈ A.filter (fun e => ∃ a ∈ e, a ∈ S),
      (∀ e : Sym2 (Fin n), (∀ j ∈ P, ¬ ∃ u ∈ j, ∃ v ∈ e, G.Adj u v) →
        ¬ ∃ u ∈ f, ∃ v ∈ e, G.Adj u v) → f ∈ P) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ d z, s(a,d) ∈ P → s(b,z) ∈ P → G.Adj a z → s(a,z) ∈ P := by
  intro a ha b _ d z ad bz az
  refine closed _ (mem_filter.mpr ⟨active a d b z (pA ad) (pA bz) az,a,by simp,ha⟩) ?_
  intro e hn h
  obtain ⟨u,hu,v,hv,uv⟩ := h
  rcases Sym2.mem_iff.mp hu with h|h
  · subst u
    exact hn _ ad ⟨a,by simp,v,hv,uv⟩
  · subst u
    exact hn _ bz ⟨z,by simp,v,hv,uv⟩

/- A hit through S pays once. A hit through its complement pays twice,
including the possible private charge. -/
set_option maxHeartbeats 800000 in
theorem side_charge [DecidableRel G.Adj] (S : Finset (Fin n))
    (pA : P ⊆ A) (pc : ∀ f ∈ P, ∃ u ∈ f, u ∈ S)
    (hn : ∀ e ∈ A, 0 ≤ x e) (a y : Fin n)
    (seen : ∀ f ∈ P, ∃ z ∈ f, z ∉ S ∧ (G.Adj a z ∨ G.Adj y z)) :
    let b := fun f : Sym2 (Fin n) => if ∃ u ∈ f, u ∈ S then x f else 2*x f
    let t := fun v : Fin n => ∑ f ∈ A with v ∈ f, x f
    let q := fun v => if v ∈ S then t v else 2*t v
    (∑ f ∈ A with ∃ u ∈ f, ∃ v ∈ s(a,y), G.Adj u v, b f) + (∑ f ∈ P, b f) ≤
      ∑ v ∈ G.neighborFinset a ∪ G.neighborFinset y, q v := by
  intro b t q
  let U := G.neighborFinset a ∪ G.neighborFinset y
  let g := fun (f : Sym2 (Fin n)) (v : Fin n) =>
    if v ∈ f then (if v ∈ S then x f else 2*x f) else 0
  have column (v) : q v = ∑ f ∈ A, g f v := by
    by_cases h : v ∈ S
    · simp only [q,t,g,h,if_true,sum_filter]
    · simp only [q,t,g,if_neg h,← sum_filter, mul_sum]
  have rows : (∑ v ∈ U, q v) = ∑ f ∈ A, ∑ v ∈ U, g f v := by
    rw [sum_congr rfl (fun v (_ : v ∈ U) => column v), sum_comm]
  have fp : A.filter (· ∈ P) = P := by
    ext f; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => pA h)
  rw [rows, sum_filter, ← fp, sum_filter, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro f hf
  have pos := hn f hf
  have ng (v) (_ : v ∈ U) : 0 ≤ g f v := by
    dsimp [g]; split_ifs <;> linarith only [pos]
  by_cases priv : f ∈ P
  · obtain ⟨z,hz,no,adj⟩ := seen f priv
    have zu : z ∈ U := by simpa [U] using adj
    refine le_trans ?_ (single_le_sum ng zu)
    simp only [g,hz,if_true,if_neg no,b,if_pos (pc f priv),priv]
    split_ifs <;> linarith only [pos]
  · rw [if_neg priv, add_zero]
    split
    · next h =>
        obtain ⟨u,hu,v,hv,adj⟩ := h
        have uu : u ∈ U := by
          rcases Sym2.mem_iff.mp hv with h|h
          · subst v
            exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr adj.symm)
          · subst v
            exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr adj.symm)
        refine le_trans ?_ (single_le_sum ng uu)
        dsimp only [g,b]
        rw [if_pos hu]
        by_cases h : u ∈ S
        · rw [if_pos h,if_pos (show ∃ v ∈ f, v ∈ S from ⟨u,hu,h⟩)]
        · rw [if_neg h]; split <;> linarith only [pos]
    · exact sum_nonneg ng

set_option maxHeartbeats 800000 in
theorem side_step [DecidableRel G.Adj] (sub : A ⊆ edges G)
    (active : ∀ a d b z, s(a,d) ∈ A → s(b,z) ∈ A → G.Adj a z → s(a,z) ∈ A)
    (hn : ∀ e ∈ A, 0 ≤ x e) (B : ℝ)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (ne : ∃ a ∈ S, ∃ y, s(a,y) ∈ A)
    (cheap : ∀ a ∈ S, ∀ y, s(a,y) ∈ A →
      (∑ v ∈ G.neighborFinset a ∪ G.neighborFinset y,
        if v ∈ S then (∑ f ∈ A with v ∈ f, x f) else 2*(∑ f ∈ A with v ∈ f, x f)) ≤ 2*B) :
    let R := fun e f : Sym2 (Fin n) => ∃ u ∈ e, ∃ v ∈ f, G.Adj u v
    ∃ M ⊆ A, (∀ a ∈ M, ∀ d ∈ M, R a d → a = d) ∧
      ∃ L ⊂ A, (∀ f, f ∈ L ↔ f ∈ A ∧ ∀ e ∈ M, ¬ R f e) ∧
        (∑ f ∈ A, x f) ≤ B*M.card + ∑ f ∈ L, x f := by
  intro R
  apply delete_step (R:=R) hit_sym (fun a ha => self_hit a (sub ha))
  let F := A.filter fun e => ∃ a ∈ e, a ∈ S
  let b := fun f : Sym2 (Fin n) => if ∃ u ∈ f, u ∈ S then x f else 2*x f
  have fA : F ⊆ A := filter_subset _ _
  refine ⟨F,fA,?_,b,?_,?_,?_,?_⟩
  · obtain ⟨a,ha,y,hy⟩ := ne
    exact ⟨_,mem_filter.mpr ⟨hy,a,by simp,ha⟩⟩
  · intro f hf
    dsimp [b]; split <;> linarith [hn f hf]
  · exact sum_le_sum fun f hf => le_of_eq (if_pos (mem_filter.mp hf).2).symm
  · intro f hf nf
    exact le_of_eq (if_neg (show ¬ ∃ u ∈ f, u ∈ S from
      fun h => nf (mem_filter.mpr ⟨hf,h⟩))).symm
  · intro P pf pn cl closed
    have pa := pf.trans fA
    have pc : ∀ f ∈ P, ∃ u ∈ f, u ∈ S := fun f hf => (mem_filter.mp (pf hf)).2
    obtain ⟨a,ha,y,hp,seen⟩ := private_side ind (pa.trans sub) pc
      (private_full active pa closed) pn cl
    refine ⟨_,hp,?_⟩
    apply le_trans _ ((side_charge S pa pc hn a y seen).trans (cheap a ha y (pa hp)))
    apply le_of_eq
    refine congrArg₂ (fun x y : ℝ => x + y) (sum_congr ?_ (fun _ _ => rfl)) rfl
    ext f
    simp only [mem_filter]
    rfl

end Graph

/-- Remaining price problem. All loads are measured on A. Every active edge
is expensive to take by itself, and every independent side has at least
one expensive edge even after halving the charges on that side.
The conclusion is a family of inequalities on pairwise conflicting sets.
It does not require a matching or a bound on the matching number. -/
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ), feasible G x →
  ∀ A ⊆ edges G, A.Nonempty →
    (∀ a d b z, s(a,d) ∈ A → s(b,z) ∈ A → G.Adj a z → s(a,z) ∈ A) →
    let t := fun v : Fin n => ∑ f ∈ A with v ∈ f, x f
    let R := fun e f : Sym2 (Fin n) => ∃ u ∈ e, ∃ v ∈ f, G.Adj u v
    let B := (5/8:ℝ)*degreeBound G + C
    (∀ a b, G.Adj a b → t a ≤ 1/2 ∨ t b ≤ 1/2) →
    (∀ e ∈ A, B < ∑ f ∈ A with R f e, x f) →
    (∀ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      (∃ a ∈ S, ∃ y, s(a,y) ∈ A) →
      ∃ a ∈ S, ∃ y, s(a,y) ∈ A ∧
        2*B < ∑ v ∈ G.neighborFinset a ∪ G.neighborFinset y,
          if v ∈ S then t v else 2*t v) →
    ∃ F ⊆ A, F.Nonempty ∧ ∃ b : Sym2 (Fin n) → ℝ, (∀ f ∈ A, 0 ≤ b f) ∧
      (∑ f ∈ F, x f) ≤ ∑ f ∈ F, b f ∧ (∀ f ∈ A, f ∉ F → 2*x f ≤ b f) ∧
      ∀ P ⊆ F, P.Nonempty → (∀ a ∈ P, ∀ d ∈ P, R a d) →
        (∀ f ∈ F, (∀ e, (∀ a ∈ P, ¬ R a e) → ¬ R f e) → f ∈ P) →
        ∃ e ∈ P, (∑ f ∈ A with R f e, b f) + (∑ f ∈ P, b f) ≤ 2*B

/-- Uniform algorithm for the integer comparison. -/
def H2 : Prop :=
  ∃ (C : ℝ) (algorithm : List Bool → List Bool), 0 ≤ C ∧
    Nonempty (Turing.TM2ComputableInPolyTime id id algorithm) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ M, inducedMatching G M ∧
      algorithm (graphBits G) = matchingBits M ∧
      ∀ N, inducedMatching G N →
        (N.card : ℝ) ≤ ((5/8:ℝ)*degreeBound G + C)*M.card

section Recursion
variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Sym2 (Fin n) → ℝ}

theorem ordinary_step {E : Type} [DecidableEq E] {A : Finset E} {R : E → E → Prop}
    (self : ∀ a ∈ A, R a a) (x : E → ℝ) (B : ℝ)
    (g : E) (hg : g ∈ A) (small : (∑ f ∈ A with R f g, x f) ≤ B) :
    ∃ M ⊆ A, (∀ a ∈ M, ∀ d ∈ M, R a d → a = d) ∧
      ∃ L ⊂ A, (∀ f, f ∈ L ↔ f ∈ A ∧ ∀ e ∈ M, ¬ R f e) ∧
        (∑ f ∈ A, x f) ≤ B*M.card + ∑ f ∈ L, x f := by
  refine ⟨{g}, singleton_subset_iff.mpr hg, by simp, A.filter (fun f => ¬ R f g),
    ⟨filter_subset _ _,?_⟩,by simp,?_⟩
  · exact fun h => (mem_filter.mp (h hg)).2 (self _ hg)
  · rw [card_singleton,Nat.cast_one,mul_one]
    exact (sum_filter_add_sum_filter_not A (fun f => R f g) x).symm.le.trans
      (add_le_add small le_rfl)

theorem join_selection {E : Type} [DecidableEq E] {A M L N : Finset E} {R : E → E → Prop}
    (sym : ∀ a b, R a b → R b a) (self : ∀ a ∈ A, R a a)
    (x : E → ℝ) (B : ℝ)
    (ma : M ⊆ A) (hm : ∀ a ∈ M, ∀ b ∈ M, R a b → a = b)
    (rem : ∀ f, f ∈ L ↔ f ∈ A ∧ ∀ e ∈ M, ¬ R f e)
    (cost : (∑ f ∈ A, x f) ≤ B*M.card + ∑ f ∈ L, x f)
    (nl : N ⊆ L) (hn : ∀ a ∈ N, ∀ b ∈ N, R a b → a = b)
    (pay : (∑ f ∈ L, x f) ≤ B*N.card) :
    ∃ K ⊆ A, (∀ a ∈ K, ∀ b ∈ K, R a b → a = b) ∧
      (∑ f ∈ A, x f) ≤ B*K.card := by
  have no (a) (ha : a ∈ N) := ((rem a).mp (nl ha)).2
  have dis : Disjoint M N := disjoint_left.mpr (fun {a} ha hb => no _ hb _ ha (self a (ma ha)))
  refine ⟨M ∪ N, union_subset ma (fun a ha => ((rem a).mp (nl ha)).1),?_,?_⟩
  · intro a ha b hb h
    rcases mem_union.mp ha with am|an <;> rcases mem_union.mp hb with bm|bn
    · exact hm _ am _ bm h
    · exact (no _ bn _ am (sym _ _ h)).elim
    · exact (no _ an _ bm h).elim
    · exact hn _ an _ bn h
  · rw [card_union_of_disjoint dis,Nat.cast_add,mul_add]
    exact cost.trans (add_le_add le_rfl pay)

theorem remain_closed {A L M : Finset (Sym2 (Fin n))}
    (active : ∀ a d b z, s(a,d) ∈ A → s(b,z) ∈ A → G.Adj a z → s(a,z) ∈ A)
    (rem : ∀ f, f ∈ L ↔ f ∈ A ∧ ∀ e ∈ M, ¬ ∃ u ∈ f, ∃ v ∈ e, G.Adj u v) :
    ∀ a d b z, s(a,d) ∈ L → s(b,z) ∈ L → G.Adj a z → s(a,z) ∈ L := by
  intro a d b z ad bz az
  obtain ⟨h1,n1⟩ := (rem _).mp ad
  obtain ⟨h2,n2⟩ := (rem _).mp bz
  refine (rem _).mpr ⟨active _ _ _ _ h1 h2 az,?_⟩
  rintro e he ⟨u,hu,v,hv,uv⟩
  rcases Sym2.mem_iff.mp hu with h|h
  · subst u
    exact n1 e he ⟨_,Sym2.mem_iff.mpr (Or.inl rfl),_,hv,uv⟩
  · subst u
    exact n2 e he ⟨_,Sym2.mem_iff.mpr (Or.inr rfl),_,hv,uv⟩

set_option maxHeartbeats 1200000 in
theorem lp_independent (cert : H1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ),
      feasible G x →
      (∀ a b, G.Adj a b → (∑ e ∈ edges G with a ∈ e, x e) ≤ 1/2 ∨
        (∑ e ∈ edges G with b ∈ e, x e) ≤ 1/2) →
      ∃ M, inducedMatching G M ∧ (∑ e ∈ edges G, x e) ≤
        ((5/8:ℝ)*degreeBound G + C)*M.card := by
  obtain ⟨C,hC,core⟩ := cert
  refine ⟨C,hC,?_⟩
  intro n G x hx hi
  let _ : DecidableRel G.Adj := Classical.decRel _
  let B := (5/8:ℝ)*degreeBound G + C
  let R := fun e f : Sym2 (Fin n) => ∃ u ∈ e, ∃ v ∈ f, G.Adj u v
  have go (A : Finset (Sym2 (Fin n))) (sub : A ⊆ edges G)
      (active : ∀ a d b z, s(a,d) ∈ A → s(b,z) ∈ A → G.Adj a z → s(a,z) ∈ A) :
      ∃ M ⊆ A, (∀ a ∈ M, ∀ b ∈ M, R a b → a = b) ∧
        (∑ e ∈ A, x e) ≤ B*M.card := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with ha|ha
      · subst A; exact ⟨∅,by simp⟩
      have self (e) (he : e ∈ A) : R e e := self_hit _ (sub he)
      have non (e) (he : e ∈ A) := hx.1 e (sub he)
      let t := fun v : Fin n => ∑ f ∈ A with v ∈ f, x f
      have tl (v) : t v ≤ ∑ f ∈ edges G with v ∈ f, x f := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact filter_subset_filter _ sub
        · exact fun f hf _ => hx.1 _ (mem_filter.mp hf).1
      have hi' (a b) (h : G.Adj a b) : t a ≤ 1/2 ∨ t b ≤ 1/2 :=
        (hi _ _ h).imp (fun l => (tl a).trans l) (fun l => (tl b).trans l)
      have step : ∃ M ⊆ A, (∀ a ∈ M, ∀ d ∈ M, R a d → a = d) ∧
          ∃ L ⊂ A, (∀ f, f ∈ L ↔ f ∈ A ∧ ∀ e ∈ M, ¬ R f e) ∧
            (∑ f ∈ A, x f) ≤ B*M.card + ∑ f ∈ L, x f := by
        by_cases cheap : ∃ e ∈ A, (∑ f ∈ A with R f e, x f) ≤ B
        · obtain ⟨e,he,small⟩ := cheap
          apply ordinary_step self x B e he
          refine le_trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) small
          ext f
          simp only [mem_filter]
        push Not at cheap
        by_cases side : ∃ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧
            (∃ a ∈ S, ∃ y, s(a,y) ∈ A) ∧
            ∀ a ∈ S, ∀ y, s(a,y) ∈ A →
              (∑ v ∈ G.neighborFinset a ∪ G.neighborFinset y,
                if v ∈ S then t v else 2*t v) ≤ 2*B
        · obtain ⟨S,ind,ne,small⟩ := side
          exact side_step sub active non B ind ne small
        push Not at side
        apply delete_step (R:=R) hit_sym self x B
        obtain ⟨F,hF,ne,b,nb,pay,out,p⟩ := core n G x hx A sub ha active hi' cheap side
        refine ⟨F,hF,ne,b,nb,pay,out,?_⟩
        intro P pf pn pc closed
        obtain ⟨e,he,le⟩ := p P pf pn pc closed
        refine ⟨e,he,le_trans (add_le_add (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) le_rfl) le⟩
        ext f
        simp only [mem_filter]
        all_goals rfl
      obtain ⟨M,ma,hm,L,ls,rem,cost⟩ := step
      obtain ⟨N,nl,hn,pay⟩ := ih L ls (ls.1.trans sub) (remain_closed active rem)
      exact join_selection hit_sym self x B ma hm rem cost nl hn pay
  obtain ⟨M,sub,hm,le⟩ := go (edges G) (Subset.refl _) (fun _ _ _ _ _ _ h => edge_adj.mpr h)
  exact ⟨M,to_matching sub hm,le⟩

theorem lp_all (cert : H1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ),
      feasible G x → ∃ M, inducedMatching G M ∧
        (∑ e ∈ edges G, x e) ≤ ((5/8:ℝ)*degreeBound G + C)*M.card := by
  obtain ⟨C,hC,good⟩ := lp_independent cert
  refine ⟨C+2,by linarith,?_⟩
  intro n G x hx
  obtain ⟨y,hy,hi,K,hk,cost⟩ := trim_high hx
  obtain ⟨M,hm,pay⟩ := good n G y hy hi
  have pos : 0 ≤ (5/8:ℝ)*degreeBound G + C := by
    have : 0 ≤ C := by linarith
    positivity
  rcases le_total K.card M.card with h|h
  · refine ⟨M,hm,?_⟩
    have le : (K.card : ℝ) ≤ M.card := by exact_mod_cast h
    linarith only [pay,cost,le]
  · refine ⟨K,hk,?_⟩
    have le : (M.card : ℝ) ≤ K.card := by exact_mod_cast h
    linarith only [pay,cost,mul_le_mul_of_nonneg_left le pos]

end Recursion

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1812_05930.main := by
  intro cert algo
  obtain ⟨C,hC,lp⟩ := lp_all cert
  obtain ⟨D,f,_,poly,ans⟩ := algo
  refine ⟨max C D,f,hC.trans (le_max_left _ _),poly,?_⟩
  intro n G
  constructor
  · intro x hx
    obtain ⟨M,hm,le⟩ := lp n G x hx
    exact ⟨M,hm,le.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le_max_left _ _)) (Nat.cast_nonneg _))⟩
  · obtain ⟨M,hm,eq,le⟩ := ans n G
    exact ⟨M,hm,eq,fun N hn => (le N hn).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le_max_right _ _)) (Nat.cast_nonneg _))⟩

end OMA.R_arxiv_1812_05930_R3
