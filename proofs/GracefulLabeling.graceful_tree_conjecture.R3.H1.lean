import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3
import Mathlib

/-
# Rosa (1967): caterpillars are graceful

Credit: @mht77
Source: https://github.com/lefttosolve2/open-math-agents/pull/96106

A caterpillar is stated as a tree in which no vertex has three distinct neighbours that each
have a further neighbour. Call a vertex x good when no two distinct neighbours of x have a
further neighbour, and no neighbour r of x has two distinct neighbours other than x that
have a neighbour other than r. By induction on the number of vertices, a good vertex of a
caterpillar gets label 0 in some graceful labeling: if x has a leaf neighbour v, label the
rest with x at 0 and put v at the top; otherwise x is a leaf at r, r is good once x is
removed, and after putting x at the top the labeling is reflected. An endpoint of a longest path
is good, as a second continuing branch at the preceding vertex would extend the path.
The leaf extension follows `extend_one_vertex` of reduction R1 by @ysanatomic.
-/

open SimpleGraph

namespace OMA.CaterpillarGraceful

def SpiderFree {V : Type} (T : SimpleGraph V) : Prop :=
  ∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
    T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
    a = b ∨ a = c ∨ b = c

def Good {V : Type} (T : SimpleGraph V) (x : V) : Prop :=
  (∀ a b a' b' : V, T.Adj x a → T.Adj x b → T.Adj a a' → T.Adj b b' → a' ≠ x → b' ≠ x →
    a = b) ∧
  (∀ r a b a' b' : V, T.Adj x r → T.Adj r a → T.Adj r b → a ≠ x → b ≠ x →
    T.Adj a a' → T.Adj b b' → a' ≠ r → b' ≠ r → a = b)

lemma spiderFree_induce {V : Type} {T : SimpleGraph V} (h : SpiderFree T) (s : Set V) :
    SpiderFree (T.induce s) := by
  intro v a b c a' b' c' h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases h v a b c a' b' c' h1 h2 h3 h4 h5 h6 (fun e => h7 (Subtype.ext e))
    (fun e => h8 (Subtype.ext e)) (fun e => h9 (Subtype.ext e)) with e | e | e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Or.inl (Subtype.ext e))
  · exact Or.inr (Or.inr (Subtype.ext e))

lemma good_induce {V : Type} {T : SimpleGraph V} {x : V} (h : Good T x) (s : Set V)
    (hx : x ∈ s) : Good (T.induce s) ⟨x, hx⟩ := by
  constructor
  · intro a b a' b' ha hb ha' hb' ha'x hb'x
    exact Subtype.ext (h.1 a b a' b' ha hb ha' hb' (fun e => ha'x (Subtype.ext e))
      (fun e => hb'x (Subtype.ext e)))
  · intro r a b a' b' hr ha hb hax hbx ha' hb' ha'r hb'r
    exact Subtype.ext (h.2 r a b a' b' hr ha hb (fun e => hax (Subtype.ext e))
      (fun e => hbx (Subtype.ext e)) ha' hb' (fun e => ha'r (Subtype.ext e))
      (fun e => hb'r (Subtype.ext e)))

lemma core (n : ℕ) : ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj], T.IsTree → Fintype.card V = n + 1 → SpiderFree T →
    ∀ x, Good T x →
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ n) ∧ f x = 0 ∧
      ∀ d ∈ Finset.Icc 1 n, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d := by
  induction n with
  | zero =>
    intro V _ _ T _ _ hc _ x _
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim .., fun _ => le_rfl, rfl, by simp⟩
  | succ n ih =>
    intro V _ _ T _ hT hc hsf x hx
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    -- The same extension works whether x is the leaf or its neighbour.
    have extend (v r : V) (hr : T.Adj v r) (leaf : ∀ w, T.Adj v w → w = r)
        (good : Good (T.induce {v}ᶜ) ⟨r, hr.ne.symm⟩) :
        ∃ F : V → ℕ, Function.Injective F ∧ (∀ y, F y ≤ n + 1) ∧ F v = n + 1 ∧ F r = 0 ∧
          ∀ d ∈ Finset.Icc 1 (n + 1), ∃ a b, T.Adj a b ∧ Nat.dist (F a) (F b) = d := by
      have hdeg : T.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨r, hr, leaf⟩
      have hS : (T.induce {v}ᶜ).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
      have hsub : Fintype.card ({v}ᶜ : Set V) = n + 1 := by
        rw [Fintype.card_compl_set]
        simp
        omega
      obtain ⟨g, hg, hb, hg0, hd⟩ :=
        ih (T.induce {v}ᶜ) hS hsub (spiderFree_induce hsf _) _ good
      let F (y : V) := if hy : y = v then n + 1 else g ⟨y, hy⟩
      have old (y : V) (hy : y ≠ v) : F y = g ⟨y, hy⟩ := by simp [F, hy]
      have high : F v = n + 1 := by simp [F]
      have low : F r = 0 := (old r hr.ne.symm).trans hg0
      have lt (y : V) (hy : y ≠ v) : F y < n + 1 := by
        rw [old y hy]
        exact Nat.lt_succ_of_le (hb _)
      refine ⟨F, ?_, ?_, high, low, ?_⟩
      · intro a b eq
        by_cases ha : a = v
        · subst a
          by_contra h
          have := lt b (Ne.symm h)
          omega
        by_cases hb' : b = v
        · subst b
          have := lt a ha
          omega
        rw [old a ha, old b hb'] at eq
        exact congrArg Subtype.val (hg eq)
      · intro y
        by_cases h : y = v
        · subst y; exact high.le
        · exact (lt y h).le
      · intro d hm
        obtain ⟨hpos, hmax⟩ := Finset.mem_Icc.mp hm
        by_cases hdn : d ≤ n
        · obtain ⟨a, b, hab, heq⟩ := hd d (Finset.mem_Icc.mpr ⟨hpos, hdn⟩)
          exact ⟨a, b, hab, by rwa [old _ a.2, old _ b.2]⟩
        · refine ⟨v, r, hr, ?_⟩
          rw [high, low, Nat.dist_zero_right]
          omega
    by_cases hleaf : ∃ v, T.Adj x v ∧ ∀ w, T.Adj v w → w = x
    · obtain ⟨v, hxv, hv⟩ := hleaf
      obtain ⟨F, hF, hb, -, h0, hd⟩ := extend v x hxv.symm hv (good_induce hx _ _)
      exact ⟨F, hF, hb, h0, hd⟩
    · push Not at hleaf
      obtain ⟨r, hxr⟩ := hT.connected.preconnected.exists_adj_of_nontrivial x
      have huniq : ∀ b, T.Adj x b → b = r := by
        intro b hxb
        obtain ⟨r', hr', hr'x⟩ := hleaf r hxr
        obtain ⟨b', hb', hb'x⟩ := hleaf b hxb
        exact hx.1 b r b' r' hxb hxr hb' hr' hb'x hr'x
      have hrx : r ≠ x := hxr.ne.symm
      have hgood : Good (T.induce {x}ᶜ) ⟨r, hrx⟩ := by
        constructor
        · intro a b a' b' ha hb ha' hb' ha'r hb'r
          exact Subtype.ext (hx.2 r a b a' b' hxr ha hb a.2 b.2 ha' hb'
            (fun e => ha'r (Subtype.ext e)) (fun e => hb'r (Subtype.ext e)))
        · intro s a b a' b' hs ha hb har hbr ha' hb' ha's hb's
          have hsx : (s : V) ≠ x := s.2
          rcases hsf s r a b x a' b' hs.symm ha hb hxr.symm ha' hb' (Ne.symm hsx)
            (fun e => ha's (Subtype.ext e)) (fun e => hb's (Subtype.ext e)) with e | e | e
          · exact absurd (Subtype.ext e.symm) har
          · exact absurd (Subtype.ext e.symm) hbr
          · exact Subtype.ext e
      obtain ⟨F, hF, hb, high, -, hd⟩ := extend x r hxr huniq hgood
      refine ⟨fun y => n + 1 - F y, ?_, fun _ => Nat.sub_le .., by simp [high], ?_⟩
      · intro a b eq
        apply hF
        have := hb a
        have := hb b
        dsimp at eq
        omega
      · intro d hm
        obtain ⟨a, b, hab, heq⟩ := hd d hm
        refine ⟨a, b, hab, ?_⟩
        have := hb a
        have := hb b
        simp only [Nat.dist] at heq ⊢
        omega

-- At either end of a longest path, all neighbours are the penultimate vertex.
-- If a side branch off that vertex continues, replacing the last edge with its
-- first edge gives another longest path. Its endpoint cannot continue either.
lemma exists_good {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ x, Good T x := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  have last {x y : V} {q : T.Walk u x} (hq : q.IsPath) (hl : p.length ≤ q.length)
      (h : T.Adj x y) : y = q.penultimate := by
    apply hT.isAcyclic.eq_penultimate_of_adj_end hq h
    by_contra hn
    have hm := hmax _ _ _ (hq.concat hn h)
    rw [Walk.length_concat] at hm
    omega
  refine ⟨v, ?_, ?_⟩
  · intro a b _ _ ha hb _ _ _ _
    exact (last hp le_rfl ha).trans (last hp le_rfl hb).symm
  · intro r a b a' b' hr ha hb _ _ ha' hb' hna hnb
    obtain rfl := last hp le_rfl hr
    have prev {x y : V} (h : T.Adj p.penultimate x) (h' : T.Adj x y)
        (hne : y ≠ p.penultimate) : x = p.dropLast.penultimate := by
      apply hT.isAcyclic.eq_penultimate_of_adj_end hp.dropLast h
      by_contra hn
      apply hne
      refine (last (hp.dropLast.concat hn h) ?_ h').trans (Walk.penultimate_concat _ h)
      rw [Walk.length_concat, Walk.length_dropLast]
      omega
    exact (prev ha ha' hna).trans (prev hb hb' hnb).symm

end OMA.CaterpillarGraceful

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3.H1 := by
  intro V _ _ T _ hT hsf m
  obtain ⟨x, hx⟩ := OMA.CaterpillarGraceful.exists_good hT
  have hcard := hT.card_edgeFinset
  obtain ⟨f, hf, hb, -, hd⟩ :=
    OMA.CaterpillarGraceful.core m T hT (by simp only [m]; omega) hsf x hx
  exact ⟨f, hf, hb, hd⟩
