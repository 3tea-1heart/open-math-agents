import OMAStatements.S_arxiv_2303_05723_c2
import Mathlib

/-!
# Class 2 split graphs are the neighborhood-overfull ones

Question: F. Couto, D. A. Ferraz, S. Klein, *New Results on Edge-coloring and Total-coloring of
Split Graphs*, arXiv:2303.05723v2, Conjecture 2.2 with Theorem 2.1; conjecture of C. M. H. de
Figueiredo, J. Meidanis and C. P. de Mello, here for split graphs. This file proves it.
Statement: @JeremyDevs (original), corrected version by the Left to Solve team.

Proof: found and formalized by Claude Opus 5.6 (AI) for @mjkang-estrella.

Earlier work. The case of odd maximum degree is due to B.-L. Chen, H.-L. Fu and M.-T. Ko (JCMCC 17,
1995), the case of a universal vertex to M. Plantholt (J. Graph Theory 5, 1981); both are reproved
here, not cited. The extension step `extend` follows the method of A. Cruse and of Andersen and
Hilton for embedding symmetric latin squares; `compress` is a Kempe exchange at two vertices.

Outline. Let `X` be the clique, `k = |X|`, `Δ = k - 1 + m`. Pendant edges make every `x ∈ X` have a
set `B x` of exactly `m` neighbors outside `X`. Write `h z` for the number of `x ∈ X` not adjacent to
`z`, and `2t = k - (m-1)²`. For even `Δ` the closed neighborhood of `v` is overfull iff
`∑ z ∈ B v, h z < t`.
* `compress`: if the graph with neighborhoods `N(y) ∩ N(y')`, `N(y) ∪ N(y')` is `Δ`-colorable, so is
  the graph with `N(y)`, `N(y')`.
* `extend`: a coloring extends to a clique of `w` new vertices joined to everything, if each color is
  wanted by at most `w` old vertices, and by a number of them congruent to `w` mod 2.
* `base`: all `B x` equal, and `Δ` odd or `t ≤ 0`.
* `saturated`, `key`: `Δ` is even and one more compression would create an overfull neighborhood. Move
  only as many edges as make the sum equal to `t`, color a small core greedily, extend it, and
  move the edges back.
* `main_col`: induction on the sum of the squares of the degrees outside `X`.
-/

open Finset

namespace Splc

def Col {α β : Type} (B : α → Finset β) (Γ : Type) : Prop :=
  ∃ (f : α → α → Γ) (g : α → β → Γ),
    (∀ x x', f x x' = f x' x) ∧
    (∀ x a b, a ≠ x → b ≠ x → f x a = f x b → a = b) ∧
    (∀ x a y, a ≠ x → y ∈ B x → f x a ≠ g x y) ∧
    (∀ x y z, y ∈ B x → z ∈ B x → g x y = g x z → y = z) ∧
    (∀ y a b, y ∈ B a → y ∈ B b → g a y = g b y → a = b)

def shift {α β : Type} [DecidableEq β] (B : α → Finset β) (y y' : β) (x : α) : Finset β :=
  if y ∈ B x ∧ y' ∉ B x then insert y' ((B x).erase y) else B x

inductive Fl {α β Γ : Type} (B : α → Finset β) (g : α → β → Γ) (y y' : β) : α → Prop
  | base (x : α) : y ∈ B x → y' ∉ B x → Fl B g y y' x
  | step (x z : α) : Fl B g y y' x → y ∈ B z → y' ∈ B z → g z y = g x y' → Fl B g y y' z

theorem compress {α β Γ : Type} [DecidableEq β] (B : α → Finset β) (y y' : β) (hy : y ≠ y')
    (h : Col (shift B y y') Γ) : Col B Γ := by
  classical
  obtain ⟨f, g, h1, h2, h3, h4, h5⟩ := h
  have nF : ∀ x, ¬ Fl B g y y' x → shift B y y' x = B x := by
    intro x hx
    unfold shift
    rw [if_neg]
    rintro ⟨a, b⟩
    exact hx (.base x a b)
  have yF : ∀ x, Fl B g y y' x → y ∈ B x := by
    intro x hx
    cases hx <;> assumption
  have y'F : ∀ x, Fl B g y y' x → y' ∈ shift B y y' x := by
    intro x hx
    unfold shift
    split_ifs with hh
    · simp
    · by_contra h
      exact hh ⟨yF x hx, h⟩
  have oth : ∀ x z, z ≠ y → z ≠ y' → (z ∈ shift B y y' x ↔ z ∈ B x) := by
    intro x z a b
    unfold shift
    split_ifs <;> simp [a, b]
  have mF : ∀ x z, Fl B g y y' x → z ∈ B x → Equiv.swap y y' z ∈ shift B y y' x := by
    intro x z hx hz
    by_cases a : z = y
    · subst a; rw [Equiv.swap_apply_left]; exact y'F x hx
    by_cases b : z = y'
    · subst b; rw [Equiv.swap_apply_right]
      unfold shift
      rw [if_neg (by tauto)]; exact yF x hx
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact (oth x z a b).2 hz
  refine ⟨f, fun x z => if Fl B g y y' x then g x (Equiv.swap y y' z) else g x z, h1, h2, ?_, ?_, ?_⟩
  · intro x a z ha hz
    dsimp only
    split_ifs with hx
    · exact h3 x a _ ha (mF x z hx hz)
    · exact h3 x a _ ha (by rw [nF x hx]; exact hz)
  · intro x a b ha hb
    dsimp only
    split_ifs with hx
    · intro e
      exact (Equiv.swap y y').injective (h4 x _ _ (mF x a hx ha) (mF x b hx hb) e)
    · intro e
      exact h4 x a b (by rw [nF x hx]; exact ha) (by rw [nF x hx]; exact hb) e
  · -- mixed case
    have mix : ∀ z a b, Fl B g y y' a → ¬ Fl B g y y' b → z ∈ B a → z ∈ B b →
        g a (Equiv.swap y y' z) = g b z → False := by
      intro z a b ha hb za zb e
      by_cases c : z = y
      · subst c
        rw [Equiv.swap_apply_left] at e
        have : y' ∈ B b := by
          by_contra hh
          exact hb (.base b zb hh)
        exact hb (.step a b ha zb this e.symm)
      by_cases d : z = y'
      · subst d
        rw [Equiv.swap_apply_right] at e
        cases ha with
        | base _ _ h => exact h za
        | step x _ hx h6 h7 h8 =>
          have : x = b := h5 z x b (y'F x hx) (by rw [nF b hb]; exact zb) (h8.symm.trans e)
          exact hb (this ▸ hx)
      rw [Equiv.swap_apply_of_ne_of_ne c d] at e
      have : a = b := h5 z a b ((oth a z c d).2 za) ((oth b z c d).2 zb) e
      exact hb (this ▸ ha)
    intro z a b za zb
    dsimp only
    split_ifs with ha hb hb
    · intro e
      exact h5 _ a b (mF a z ha za) (mF b z hb zb) e
    · intro e; exact (mix z a b ha hb za zb e).elim
    · intro e; exact (mix z b a hb ha zb za e.symm).elim
    · intro e
      exact h5 z a b (by rw [nF a ha]; exact za) (by rw [nF b hb]; exact zb) e

end Splc

namespace Splc

theorem regular_match {L R : Type} [Fintype L] [Fintype R] (M : L → R → ℕ) (w : ℕ) (hw : 0 < w)
    (h1 : ∀ l, ∑ r, M l r = w) (h2 : ∀ r, ∑ l, M l r = w) :
    ∃ s : L → R, Function.Bijective s ∧ ∀ l, 0 < M l (s l) := by
  classical
  have hc : Fintype.card L = Fintype.card R := by
    have : ∑ l, ∑ r, M l r = ∑ r, ∑ l, M l r := Finset.sum_comm
    simp only [h1, h2, Finset.sum_const, smul_eq_mul, Finset.card_univ] at this
    exact Nat.eq_of_mul_eq_mul_right hw this
  let t : L → Finset R := fun l => univ.filter fun r => 0 < M l r
  have := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro S
    have a : S.card * w = ∑ l ∈ S, ∑ r ∈ S.biUnion t, M l r := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← h1 l]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      by_contra hh
      exact hr (Finset.mem_biUnion.2 ⟨l, hl, by simp [t]; omega⟩)
    have b : ∑ l ∈ S, ∑ r ∈ S.biUnion t, M l r ≤ (S.biUnion t).card * w := by
      rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← h2 r]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact Nat.le_of_mul_le_mul_right (a ▸ b) hw)
  obtain ⟨s, hs, hs'⟩ := this
  refine ⟨s, (Fintype.bijective_iff_injective_and_card s).2 ⟨hs, hc⟩, fun l => ?_⟩
  simpa [t] using hs' l

/-- A matching covering the left side and all right vertices of maximum degree. -/
theorem match_max {V Γ : Type} [Fintype V] [Fintype Γ] [DecidableEq Γ] (R : V → Finset Γ) (w : ℕ)
    (hw : 0 < w) (h1 : ∀ v, (R v).card = w) (h2 : ∀ c, (univ.filter fun v => c ∈ R v).card ≤ w) :
    ∃ s : V → Γ, Function.Injective s ∧ (∀ v, s v ∈ R v) ∧
      ∀ c, (univ.filter fun v => c ∈ R v).card = w → ∃ v, s v = c := by
  classical
  let M : V ⊕ Γ → Γ ⊕ V → ℕ := fun l r =>
    match l, r with
    | .inl v, .inl c => if c ∈ R v then 1 else 0
    | .inl _, .inr _ => 0
    | .inr c, .inl d => if c = d then w - (univ.filter fun v => c ∈ R v).card else 0
    | .inr c, .inr v => if c ∈ R v then 1 else 0
  obtain ⟨s, hs, hp⟩ := regular_match M w hw (by
    rintro (v | c)
    · simp [M, h1]
    · have := h2 c
      simp only [M, Fintype.sum_sum_type, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_boole, Nat.cast_id]
      omega) (by
    rintro (c | v)
    · have := h2 c
      simp only [M, Fintype.sum_sum_type, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_boole, Nat.cast_id]
      omega
    · simp [M, h1])
  have hl : ∀ v, ∃ c, s (.inl v) = .inl c ∧ c ∈ R v := by
    intro v
    have := hp (.inl v)
    rcases e : s (.inl v) with c | u
    · refine ⟨c, rfl, ?_⟩
      rw [e] at this
      by_contra hh
      simp [M, hh] at this
    · rw [e] at this
      simp [M] at this
  choose q hq hq' using hl
  refine ⟨q, ?_, hq', ?_⟩
  · intro a b e
    have := hs.1 (show s (.inl a) = s (.inl b) by rw [hq, hq, e])
    simpa using this
  · intro c hc
    obtain ⟨l, hl⟩ := hs.2 (.inl c)
    rcases l with v | d
    · refine ⟨v, ?_⟩
      rw [hq] at hl
      simpa using hl
    · have := hp (.inr d)
      rw [hl] at this
      by_cases e : d = c
      · subst e; simp [M, hc] at this
      · simp [M, e] at this

theorem extend {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] (w : ℕ) :
    ∀ (V : Type) [Fintype V] (R : V → Finset Γ), (∀ v, (R v).card = w) →
    (∀ c, (univ.filter fun v => c ∈ R v).card ≤ w) →
    (∀ c, (univ.filter fun v => c ∈ R v).card % 2 = w % 2) →
    Fintype.card V + w = Fintype.card Γ + 1 →
    ∃ (h : V → Fin w → Γ) (u : Fin w → Fin w → Γ),
      (∀ v i, h v i ∈ R v) ∧ (∀ v, Function.Injective (h v)) ∧
      (∀ i, Function.Injective fun v => h v i) ∧ (∀ i j, u i j = u j i) ∧
      (∀ i j l, j ≠ i → l ≠ i → u i j = u i l → j = l) ∧ (∀ i j v, j ≠ i → u i j ≠ h v i) := by
  classical
  induction w with
  | zero =>
    intro V _ R _ _ _ _
    exact ⟨fun _ i => i.elim0, fun i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ w ih =>
    intro V _ R h1 h2 h3 h4
    obtain ⟨s, s1, s2, s3⟩ := match_max R (w+1) (by omega) h1 h2
    let R' : Option V → Finset Γ := fun o => match o with
      | none => univ \ univ.image s
      | some v => (R v).erase (s v)
    have key : ∀ c, (univ.filter fun o => c ∈ R' o).card =
        (if c ∈ univ.image s then 0 else 1) + (univ.filter fun v => c ∈ R v ∧ c ≠ s v).card := by
      intro c
      rw [Finset.card_filter, Fintype.sum_option, Finset.card_filter]
      congr 1
      · simp only [R', Finset.mem_sdiff, Finset.mem_univ, true_and]
        split_ifs <;> tauto
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp only [R', Finset.mem_erase]
        congr 1
        simp only [eq_iff_iff]; tauto
    have k1 : ∀ v, (univ.filter fun u => s v ∈ R u ∧ s v ≠ s u).card + 1 =
        (univ.filter fun u => s v ∈ R u).card := by
      intro v
      have : (univ.filter fun u => s v ∈ R u ∧ s v ≠ s u) = (univ.filter fun u => s v ∈ R u).erase v := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨a, b⟩; exact ⟨fun e => b (e ▸ rfl), a⟩
        · rintro ⟨a, b⟩; exact ⟨b, fun e => a (s1 e.symm)⟩
      rw [this]
      exact Finset.card_erase_add_one (by simp [s2])
    have k2 : ∀ c, c ∉ univ.image s → (univ.filter fun u => c ∈ R u ∧ c ≠ s u) =
        (univ.filter fun u => c ∈ R u) := by
      intro c hc
      refine Finset.filter_congr fun u _ => ⟨fun h => h.1, fun h => ⟨h, fun e => hc ?_⟩⟩
      simp [e]
    have k3 : ∀ c, (c ∈ univ.image s ∧ (univ.filter fun o => c ∈ R' o).card + 1 = (univ.filter fun u => c ∈ R u).card)
        ∨ (c ∉ univ.image s ∧ (univ.filter fun o => c ∈ R' o).card = (univ.filter fun u => c ∈ R u).card + 1) := by
      intro c
      by_cases hc : c ∈ univ.image s
      · left
        refine ⟨hc, ?_⟩
        rw [key, if_pos hc]
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hc
        rw [zero_add]; exact k1 v
      · right
        refine ⟨hc, ?_⟩
        rw [key, if_neg hc, k2 c hc]; omega
    obtain ⟨h, u, a1, a2, a3, a4, a5, a6⟩ := ih (Option V) R' (by
        rintro (_ | v)
        · have : (univ \ univ.image s).card = w := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ s1,
              Finset.card_univ, Finset.card_univ]
            omega
          exact this
        · have := Finset.card_erase_of_mem (s2 v)
          show ((R v).erase (s v)).card = w
          rw [this, h1]; rfl) (by
        intro c
        rcases k3 c with ⟨_, b⟩ | ⟨a, b⟩
        · have := h2 c; omega
        · have x := h2 c
          have y := h3 c
          have z : (univ.filter fun u => c ∈ R u).card ≠ w+1 := by
            intro e
            obtain ⟨v, hv⟩ := s3 c e
            exact a (by simp [← hv])
          omega) (by
        intro c
        have y := h3 c
        rcases k3 c with ⟨_, b⟩ | ⟨a, b⟩ <;> omega) (by
        rw [Fintype.card_option]; omega)
    have b1 : ∀ v i, h (some v) i ∈ R v ∧ h (some v) i ≠ s v := by
      intro v i
      have := a1 (some v) i
      have := Finset.mem_erase.1 (show h (some v) i ∈ (R v).erase (s v) from this)
      exact ⟨this.2, this.1⟩
    have b2 : ∀ v i, h none i ≠ s v := by
      intro v i e
      have : h none i ∈ univ \ univ.image s := a1 none i
      simp only [Finset.mem_sdiff, Finset.mem_image, not_exists, Finset.mem_univ, true_and] at this
      exact this v e.symm
    refine ⟨fun v => Fin.cons (s v) (h (some v)),
      Fin.cons (Fin.cons (Classical.arbitrary Γ) (h none)) (fun i => Fin.cons (h none i) (u i)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using s2 v
      · simpa using (b1 v i).1
    · intro v i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro e; simp only [Fin.cons_zero, Fin.cons_succ] at e; exact ((b1 v j).2 e.symm).elim
      · intro e; simp only [Fin.cons_zero, Fin.cons_succ] at e; exact ((b1 v i).2 e).elim
      · intro e; simp only [Fin.cons_succ] at e; rw [a2 _ e]
    · intro i a b
      refine Fin.cases ?_ (fun i => ?_) i
      · intro e; simp only [Fin.cons_zero] at e; exact s1 e
      · intro e; simp only [Fin.cons_succ] at e
        exact Option.some_injective _ (a3 i e)
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · simp
      · simp
      · simpa using a4 i j
    · intro i j l
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · intro e; exact (e rfl).elim
      · intro _ e; exact (e rfl).elim
      · intro _ _ e; simp only [Fin.cons_zero, Fin.cons_succ] at e; rw [a2 _ e]
      · intros; rfl
      · intro _ q e; simp only [Fin.cons_zero, Fin.cons_succ] at e
        exact (a6 i l none (fun e => q (by rw [e])) e.symm).elim
      · intro q _ e; simp only [Fin.cons_zero, Fin.cons_succ] at e
        exact (a6 i j none (fun e => q (by rw [e])) e).elim
      · intro p q e; simp only [Fin.cons_succ] at e
        rw [a5 i j l (fun e => p (by rw [e])) (fun e => q (by rw [e])) e]
    · intro i j v
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro e; exact (e rfl).elim
      · intro _ e; simp only [Fin.cons_zero, Fin.cons_succ] at e; exact b2 v j e
      · intro _ e; simp only [Fin.cons_zero, Fin.cons_succ] at e
        have := a3 i e
        simp at this
      · intro p e; simp only [Fin.cons_succ] at e
        exact a6 i j (some v) (fun e => p (by rw [e])) e

end Splc

namespace Splc

theorem spread {Γ : Type} [DecidableEq Γ] (S : Finset Γ) (E : ℕ) : ∀ s, s ≤ S.card * E →
    ∃ e : Γ → ℕ, (∀ c, e c ≤ E) ∧ ∑ c ∈ S, e c = s := by
  induction S using Finset.induction_on with
  | empty => intro s hs; exact ⟨fun _ => 0, by simp, by simp at hs ⊢; omega⟩
  | insert a S ha ih =>
    intro s hs
    rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul] at hs
    obtain ⟨e, h1, h2⟩ := ih (s - min s E) (by omega)
    refine ⟨Function.update e a (min s E), ?_, ?_⟩
    · intro c
      by_cases h : c = a
      · subst h; simp
      · simpa [h] using h1 c
    · rw [Finset.sum_insert ha, Function.update_self]
      rw [Finset.sum_congr rfl (g := e) (fun x hx => by
        exact Function.update_of_ne (fun h => ha (by rw [← h]; exact hx)) _ _), h2]
      omega

theorem allot {Γ : Type} [Fintype Γ] [DecidableEq Γ] (m k : ℕ) (r : Γ → ℕ) (hr : ∀ c, r c ≤ m)
    (hs : ∑ c, r c = m * k) : ∃ R : Fin m → Finset Γ, (∀ y, (R y).card = k) ∧
      ∀ c, (univ.filter fun y => c ∈ R y).card = r c := by
  classical
  have main : ∀ S : Finset Γ, ∃ R : Fin m → Finset Γ,
      (∀ y, R y ⊆ S) ∧
      (∀ y, (R y).card = ((range (∑ c ∈ S, r c)).filter fun n => n % m = y.1).card) ∧
      ∀ c ∈ S, (univ.filter fun y => c ∈ R y).card = r c := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨R, h0, h1, h2⟩ := ih
      set s := ∑ c ∈ S, r c with hs'
      have na : ∀ y, a ∉ R y := fun y h => ha (h0 y h)
      let P : Fin m → Prop := fun y => ∃ j < r a, (s + j) % m = y.1
      refine ⟨fun y => if P y then insert a (R y) else R y, ?_, ?_, ?_⟩
      · intro y
        dsimp only
        split_ifs
        · exact Finset.insert_subset_insert _ (h0 y)
        · exact (h0 y).trans (Finset.subset_insert _ _)
      · intro y
        rw [Finset.sum_insert ha, ← hs', add_comm (r a) s, Finset.range_eq_Ico,
          ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le s) (Nat.le_add_right s (r a)),
          Finset.filter_union, Finset.card_union_of_disjoint
            (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
          ← Finset.range_eq_Ico, ← h1 y]
        have e : ((Finset.Ico s (s + r a)).filter fun n => n % m = y.1).card = if P y then 1 else 0 := by
          split_ifs with hP
          · obtain ⟨j, hj, hj'⟩ := hP
            rw [Finset.card_eq_one]
            refine ⟨s + j, ?_⟩
            ext n
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨p, q⟩, h⟩
              have := hr a
              have h' : n ≡ s + j [MOD m] := h.trans hj'.symm
              rcases Nat.lt_trichotomy n (s+j) with l | l | l
              · have := (Nat.modEq_iff_dvd' l.le).1 h'
                have := Nat.le_of_dvd (by omega) this
                omega
              · exact l
              · have := (Nat.modEq_iff_dvd' l.le).1 h'.symm
                have := Nat.le_of_dvd (by omega) this
                omega
            · rintro rfl; exact ⟨⟨by omega, by omega⟩, hj'⟩
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro n hn h
            rw [Finset.mem_Ico] at hn
            exact hP ⟨n - s, by omega, by rw [← h]; congr 1; omega⟩
        rw [e]
        dsimp only
        split_ifs
        · rw [Finset.card_insert_of_notMem (na y)]
        · rfl
      · intro c hc
        by_cases h : c = a
        · subst h
          have : (univ.filter fun y => c ∈ (if P y then insert c (R y) else R y)) = univ.filter P := by
            refine Finset.filter_congr fun y _ => ?_
            split_ifs with q
            · simp [q]
            · simp [q, na y]
          rw [this]
          rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm
            have := hr c
            simp; omega
          have : univ.filter P = (univ : Finset (Fin (r c))).image
              (fun j => (⟨(s + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
            ext y
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨j, h, h'⟩; exact ⟨⟨j, h⟩, Fin.ext h'⟩
            · rintro ⟨j, h⟩; exact ⟨j.1, j.2, congrArg Fin.val h⟩
          rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
          intro i j h
          have h : (s + i.1) % m = (s + j.1) % m := congrArg Fin.val h
          have h : i.1 ≡ j.1 [MOD m] := Nat.ModEq.add_left_cancel' s h
          have := hr c
          exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega))
        · have hc' : c ∈ S := by simpa [h] using hc
          rw [← h2 c hc']
          congr 1
          refine Finset.filter_congr fun y _ => ?_
          dsimp only
          split_ifs <;> simp [h]
  obtain ⟨R, _, h1, h2⟩ := main univ
  refine ⟨R, fun y => ?_, fun c => h2 c (Finset.mem_univ c)⟩
  rw [h1, hs]
  have hm : 0 < m := by have := y.2; omega
  clear h1 h2 hs
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (m*k)) (Nat.le_add_right _ m),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ← Finset.range_eq_Ico, ih]
    congr 1
    rw [Finset.card_eq_one]
    refine ⟨m*k + y.1, ?_⟩
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le a
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at c
      omega
    · rintro rfl
      have := y.2
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this]⟩

/-- Suitable class sizes. -/
theorem sizes {Γ : Type} [Fintype Γ] [DecidableEq Γ] (m k : ℕ) (hk : 0 < k)
    (hc : Fintype.card Γ + 1 = k + m)
    (h : (k + m) % 2 = 0 ∨ k + 2 * m ≤ m * m + 1) :
    ∃ r : Γ → ℕ, (∀ c, r c ≤ m ∧ r c ≤ k ∧ r c % 2 = k % 2) ∧ ∑ c, r c = m * k := by
  set N := Fintype.card Γ with hN
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : k % 2 = 0 ∨ N = 0 := by omega
    rcases this with h | h
    · exact ⟨fun _ => 0, fun c => ⟨le_rfl, Nat.zero_le _, by simp [h]⟩, by simp⟩
    · have : IsEmpty Γ := Fintype.card_eq_zero_iff.1 h
      exact ⟨fun _ => 0, fun c => isEmptyElim c, by simp⟩
  set p := k % 2 with hp
  have hp2 : p < 2 := Nat.mod_lt _ (by norm_num)
  set E := (min m k - p) / 2 with hE
  have hE1 : p + 2 * E ≤ min m k := by omega
  -- upper estimate
  have up : m * k ≤ N * (p + 2 * E) := by
    by_cases q : p + 2 * E = min m k
    · rw [q]
      rcases le_total m k with l | l
      · rw [min_eq_left l, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      · rw [min_eq_right l]; exact Nat.mul_le_mul_right _ (by omega)
    · have h1 : m < k ∧ p + 2 * E + 1 = m ∧ (k + m) % 2 = 1 := by omega
      obtain ⟨h1, h2, h3⟩ := h1
      have h4 : k + 2 * m ≤ m * m + 1 := by omega
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨p + 2 * E, h2.symm⟩
      have : p + 2 * E = n := by omega
      rw [this]
      have : N = k + n := by omega
      rw [this]
      nlinarith
  have lo : N * p ≤ m * k := by
    have : p = 0 ∨ p = 1 := by omega
    rcases this with q | q <;> rw [q]
    · simp
    · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m-1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k-1, by omega⟩
      have : N = a + b + 1 := by omega
      rw [this]; nlinarith [Nat.zero_le (a*b)]
  have par : (m * k - N * p) % 2 = 0 := by
    have : p = 0 ∨ p = 1 := by omega
    rcases this with q | q <;> rw [q]
    · rw [Nat.mul_zero, Nat.sub_zero, Nat.mul_mod, ← hp, q, Nat.mul_zero, Nat.zero_mod]
    · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m-1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k-1, by omega⟩
      have h1 : N = a + b + 1 := by omega
      have h2 : (a+1)*(b+1) - N*1 = a * b := by
        rw [h1]; ring_nf; omega
      rw [h2, Nat.mul_mod]
      have : b % 2 = 0 := by omega
      simp [this]
  obtain ⟨e, e1, e2⟩ := spread (univ : Finset Γ) E ((m * k - N * p)/2) (by
    rw [Finset.card_univ, ← hN]
    have : N * (p + 2 * E) = N * p + 2 * (N * E) := by ring
    omega)
  refine ⟨fun c => p + 2 * e c, fun c => ?_, ?_⟩
  · have := e1 c
    dsimp only
    omega
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, e2, Finset.sum_const, Finset.card_univ, ← hN,
      smul_eq_mul]
    omega

theorem base {α β Γ : Type} [Fintype α] [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    (B : α → Finset β) (Y : Finset β) (hB : ∀ x, B x = Y) (hk : 0 < Fintype.card α)
    (hc : Fintype.card Γ + 1 = Fintype.card α + Y.card)
    (h : (Fintype.card α + Y.card) % 2 = 0 ∨ Fintype.card α + 2 * Y.card ≤ Y.card * Y.card + 1) :
    Col B Γ := by
  classical
  obtain ⟨r, r1, r2⟩ := sizes Y.card (Fintype.card α) hk hc h
  obtain ⟨R, R1, R2⟩ := allot Y.card (Fintype.card α) r (fun c => (r1 c).1) r2
  obtain ⟨h, u, a1, a2, a3, a4, a5, a6⟩ := extend (Fintype.card α) (Fin Y.card) R R1
    (fun c => by rw [R2]; exact (r1 c).2.1) (fun c => by rw [R2]; exact (r1 c).2.2)
    (by rw [Fintype.card_fin]; omega)
  let e := Fintype.equivFin α
  let i := Y.equivFin
  refine ⟨fun a b => u (e a) (e b), fun a y => if hy : y ∈ Y then h (i ⟨y, hy⟩) (e a) else
    Classical.arbitrary Γ, fun _ _ => a4 _ _, ?_, ?_, ?_, ?_⟩
  · intro x a b ha hb q
    exact e.injective (a5 _ _ _ (fun q => ha (e.injective q)) (fun q => hb (e.injective q)) q)
  · intro x a y ha hy
    rw [hB] at hy
    simp only [hy, dif_pos]
    exact a6 _ _ _ (fun q => ha (e.injective q))
  · intro x y z hy hz
    rw [hB] at hy hz
    simp only [hy, hz, dif_pos]
    intro q
    have := i.injective (a3 _ q)
    exact congrArg Subtype.val this
  · intro y a b hy _
    rw [hB] at hy
    simp only [hy, dif_pos]
    intro q
    exact e.injective (a2 _ q)
end Splc

namespace Splc

/-- Greedy extension of a partial edge coloring. -/
theorem greedy {U Γ : Type} [Fintype U] [DecidableEq U] [Fintype Γ] [DecidableEq Γ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (P : Set (Sym2 U)) (c0 : Sym2 U → Γ)
    (F : Sym2 U → Finset Γ)
    (h0 : ∀ u w w', H.Adj u w → H.Adj u w' → w ≠ w' → s(u,w) ∈ P → s(u,w') ∈ P →
      c0 s(u,w) ≠ c0 s(u,w'))
    (h1 : ∀ u w, H.Adj u w → s(u,w) ∉ P →
      (F s(u,w)).card + H.degree u + H.degree w < Fintype.card Γ + 2) :
    ∃ c : Sym2 U → Γ, (∀ e ∈ P, c e = c0 e) ∧ (∀ u w, H.Adj u w → s(u,w) ∉ P → c s(u,w) ∉ F s(u,w)) ∧
      ∀ u w w', H.Adj u w → H.Adj u w' → w ≠ w' → c s(u,w) ≠ c s(u,w') := by
  classical
  have main : ∀ T : Finset (Sym2 U), (∀ e ∈ T, e ∈ H.edgeSet ∧ e ∉ P) →
      ∃ c : Sym2 U → Γ, (∀ e ∈ P, c e = c0 e) ∧ (∀ e ∈ T, c e ∉ F e) ∧
        ∀ u w w', H.Adj u w → H.Adj u w' → w ≠ w' → (s(u,w) ∈ P ∨ s(u,w) ∈ T) →
          (s(u,w') ∈ P ∨ s(u,w') ∈ T) → c s(u,w) ≠ c s(u,w') := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨c0, fun _ _ => rfl, by simp, ?_⟩
      intro u w w' a b n p q
      exact h0 u w w' a b n (by simpa using p) (by simpa using q)
    | insert e T he ih =>
      intro hT
      obtain ⟨c, c1, c2, c3⟩ := ih (fun e' h => hT e' (Finset.mem_insert_of_mem h))
      obtain ⟨heH, heP⟩ := hT e (Finset.mem_insert_self _ _)
      induction e using Sym2.ind with
      | _ a b =>
      have hab : H.Adj a b := heH
      let I : U → Finset (Sym2 U) := fun u => (H.incidenceFinset u).erase s(a,b)
      have ca : (I a).card + 1 = H.degree a := by
        rw [← H.card_incidenceFinset_eq_degree a]
        exact Finset.card_erase_add_one (by simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff, hab])
      have cb : (I b).card + 1 = H.degree b := by
        rw [← H.card_incidenceFinset_eq_degree b]
        exact Finset.card_erase_add_one (by simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff, hab])
      have hlt : (F s(a,b) ∪ ((I a).image c ∪ (I b).image c)).card < (univ : Finset Γ).card := by
        have x1 := Finset.card_union_le (F s(a,b)) ((I a).image c ∪ (I b).image c)
        have x2 := Finset.card_union_le ((I a).image c) ((I b).image c)
        have x3 := Finset.card_image_le (s := I a) (f := c)
        have x4 := Finset.card_image_le (s := I b) (f := c)
        have x5 := h1 a b hab heP
        rw [Finset.card_univ]
        omega
      obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hd
      obtain ⟨d1, d2, d3⟩ := hd
      have nb : ∀ u w w', H.Adj u w' → s(u,w) = s(a,b) → w ≠ w' → d ≠ c s(u,w') := by
        intro u w w' h e n q
        have ne : s(u,w') ≠ s(a,b) := by
          rw [← e]; intro q; rw [Sym2.congr_right] at q; exact n q.symm
        have hu : u = a ∨ u = b := by
          have : u ∈ s(a,b) := by rw [← e]; exact Sym2.mem_mk_left _ _
          simpa using this
        rcases hu with rfl | rfl
        · exact d2 s(u,w') (by simp [I, ne, SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff, h]) q.symm
        · exact d3 s(u,w') (by simp [I, ne, SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff, h]) q.symm
      refine ⟨Function.update c s(a,b) d, ?_, ?_, ?_⟩
      · intro e he
        rw [Function.update_of_ne (by rintro rfl; exact heP he)]
        exact c1 e he
      · intro e h
        by_cases q : e = s(a,b)
        · subst q; rw [Function.update_self]; exact d1
        · rw [Function.update_of_ne q]
          exact c2 e (by simpa [q] using h)
      · intro u w w' h h' n p p'
        by_cases q : s(u,w) = s(a,b)
        · have q' : s(u,w') ≠ s(a,b) := by
            rw [← q]; intro q; rw [Sym2.congr_right] at q; exact n q.symm
          rw [q, Function.update_self, Function.update_of_ne q']
          exact nb u w w' h' q n
        · by_cases q' : s(u,w') = s(a,b)
          · rw [q', Function.update_self, Function.update_of_ne q]
            exact (nb u w' w h q' n.symm).symm
          · rw [Function.update_of_ne q, Function.update_of_ne q']
            exact c3 u w w' h h' n (by simpa [q] using p) (by simpa [q'] using p')
  obtain ⟨c, c1, c2, c3⟩ := main (H.edgeFinset.filter fun e => e ∉ P) (by
    intro e he; simpa using he)
  refine ⟨c, c1, fun u w h hP => c2 _ (by simp [hP, h]), fun u w w' h h' n => c3 u w w' h h' n ?_ ?_⟩
  · by_cases q : s(u,w) ∈ P
    · exact .inl q
    · right; simp [q, h]
  · by_cases q : s(u,w') ∈ P
    · exact .inl q
    · right; simp [q, h']

/-- The vertices covered by a color class are even in number. -/
theorem cov_even {U Γ : Type} [Fintype U] [DecidableEq U] [DecidableEq Γ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (c : Sym2 U → Γ)
    (h : ∀ u w w', H.Adj u w → H.Adj u w' → w ≠ w' → c s(u,w) ≠ c s(u,w')) (d : Γ) :
    (univ.filter fun u => ∃ w, H.Adj u w ∧ c s(u,w) = d).card % 2 = 0 := by
  classical
  have hp : ∀ u, ∃ w, (∃ w, H.Adj u w ∧ c s(u,w) = d) → H.Adj u w ∧ c s(u,w) = d := by
    intro u
    by_cases q : ∃ w, H.Adj u w ∧ c s(u,w) = d
    · obtain ⟨w, hw⟩ := q; exact ⟨w, fun _ => hw⟩
    · exact ⟨u, fun h => (q h).elim⟩
  choose p hp using hp
  have := Finset.sum_involution (s := univ.filter fun u => ∃ w, H.Adj u w ∧ c s(u,w) = d)
    (f := fun _ => (1 : ZMod 2)) (fun u _ => p u) (by intros; decide)
    (by
      intro u hu _ e
      have := (hp u (by simpa using hu)).1
      rw [e] at this; exact H.loopless.irrefl _ this)
    (by
      intro u hu
      have := hp u (by simpa using hu)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, this.1.symm, by rw [Sym2.eq_swap]; exact this.2⟩)
    (by
      intro u hu
      have a := hp u (by simpa using hu)
      have b := hp (p u) ⟨u, a.1.symm, by rw [Sym2.eq_swap]; exact a.2⟩
      by_contra n
      exact h (p u) _ _ b.1 a.1.symm n (by rw [b.2, Sym2.eq_swap, a.2]))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact Nat.even_iff.1 ((ZMod.natCast_eq_zero_iff_even).1 this)

/-- A bijection carrying a set into a large enough set. -/
theorem equiv_into {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (h : Fintype.card X = Fintype.card Z) (A : Finset X) (G : Finset Z) (hc : A.card ≤ G.card) :
    ∃ e : X ≃ Z, ∀ x ∈ A, e x ∈ G := by
  classical
  obtain ⟨G', h1, h2⟩ := Finset.exists_subset_card_eq hc
  let e0 := Fintype.equivOfCardEq h
  have e1 : {z // z ∈ A.map e0.toEmbedding} ≃ {z // z ∈ G'} :=
    Finset.equivOfCardEq (by rw [Finset.card_map, h2])
  refine ⟨e0.trans e1.extendSubtype, fun x hx => h1 ?_⟩
  exact e1.extendSubtype_mem _ (by simpa using hx)

/-- A partial injection without fixed points. -/
theorem partial_inj {α : Type} [DecidableEq α] (A Q : Finset α) :
    ∃ (D : Finset α) (φ : α → α), D ⊆ A ∧ D.card = min A.card (Q.card - 1) ∧
      (∀ x ∈ D, φ x ∈ Q ∧ φ x ≠ x) ∧ ∀ x ∈ D, ∀ y ∈ D, φ x = φ y → x = y := by
  classical
  obtain ⟨D, h1, h2⟩ := Finset.exists_subset_card_eq (min_le_left A.card (Q.card - 1))
  obtain ⟨f, f1, f2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun x : {x // x ∈ D} => Q.erase x.1)).1 (by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · have a : S.card ≤ D.card := by simpa using Finset.card_le_univ S
        have b := Finset.card_le_card (Finset.subset_biUnion_of_mem (fun x : {x // x ∈ D} => Q.erase x.1) hx)
        have c := Finset.pred_card_le_card_erase (s := Q) (a := x.1)
        omega)
  refine ⟨D, fun x => if h : x ∈ D then f ⟨x, h⟩ else x, h1, h2, ?_, ?_⟩
  · intro x hx
    have := f2 ⟨x, hx⟩
    simp only [hx, dif_pos]
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  · intro x hx y hy
    simp only [hx, hy, dif_pos]
    intro e
    exact congrArg Subtype.val (f1 e)
end Splc

namespace Splc

/-- The core graph: clique on `S` together with its edges to the other side. -/
def core {α β : Type} (S : Finset α) (D : α → Finset β) : SimpleGraph (α ⊕ β) where
  Adj u w := match u, w with
    | .inl a, .inl b => a ≠ b ∧ a ∈ S ∧ b ∈ S
    | .inl a, .inr z => a ∈ S ∧ z ∈ D a
    | .inr z, .inl a => a ∈ S ∧ z ∈ D a
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | z) (b | z') h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by rintro (a | z) h; exacts [h.1 rfl, h]⟩

@[simp] theorem core_ll {α β : Type} (S : Finset α) (D : α → Finset β) (a b : α) :
    (core S D).Adj (.inl a) (.inl b) ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := Iff.rfl
@[simp] theorem core_lr {α β : Type} (S : Finset α) (D : α → Finset β) (a : α) (z : β) :
    (core S D).Adj (.inl a) (.inr z) ↔ a ∈ S ∧ z ∈ D a := Iff.rfl
@[simp] theorem core_rl {α β : Type} (S : Finset α) (D : α → Finset β) (a : α) (z : β) :
    (core S D).Adj (.inr z) (.inl a) ↔ a ∈ S ∧ z ∈ D a := Iff.rfl
@[simp] theorem core_rr {α β : Type} (S : Finset α) (D : α → Finset β) (z z' : β) :
    ¬ (core S D).Adj (.inr z) (.inr z') := fun h => h

section
variable {α β Γ : Type} [Fintype α] [Fintype β] [Fintype Γ] [DecidableEq α] [DecidableEq β] [DecidableEq Γ]

theorem deg_inl (S : Finset α) (D : α → Finset β) [DecidableRel (core S D).Adj] (a : α) (ha : a ∈ S) :
    (core S D).degree (.inl a) + 1 = S.card + (D a).card := by
  classical
  have : (core S D).neighborFinset (.inl a) = (S.erase a).disjSum (D a) := by
    ext (b | z)
    · simp [SimpleGraph.mem_neighborFinset, ha, eq_comm]
    · simp [SimpleGraph.mem_neighborFinset, ha]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, Finset.card_disjSum]
  have := Finset.card_erase_add_one ha
  omega

theorem deg_inr (S : Finset α) (D : α → Finset β) [DecidableRel (core S D).Adj] (z : β) :
    (core S D).degree (.inr z) = (S.filter fun x => z ∈ D x).card := by
  classical
  have : (core S D).neighborFinset (.inr z) = (S.filter fun x => z ∈ D x).disjSum ∅ := by
    ext (b | z)
    · simp [SimpleGraph.mem_neighborFinset]
    · simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, Finset.card_disjSum, Finset.card_empty, add_zero]

/-- Colors: one for each edge outside `Y0`, and `m-1+h z` reserved for each `z ∈ Y0`. -/
theorem colors [Nonempty Γ] (D : α → Finset β) (Y0 : Finset β) (m t : ℕ) (hm : ∀ x, (D x).card = m)
    (hY : Y0.card = m) (hm0 : 0 < m)
    (hs : ∑ z ∈ Y0, (univ.filter fun x => z ∉ D x).card = t)
    (hk : Fintype.card α + 2 * m = 2 * t + m * m + 1) (hΓ : Fintype.card Γ + 1 = Fintype.card α + m) :
    ∃ (τ : α → β → Γ) (own : Γ → Option β),
      (∀ x z, z ∈ D x → z ∉ Y0 → own (τ x z) = none) ∧
      (∀ x z x' z', z ∈ D x → z ∉ Y0 → z' ∈ D x' → z' ∉ Y0 → τ x z = τ x' z' → x = x' ∧ z = z') ∧
      (∀ c, own c = none → ∃ x z, z ∈ D x ∧ z ∉ Y0 ∧ τ x z = c) ∧
      (∀ c z, own c = some z → z ∈ Y0) ∧
      (∀ z ∈ Y0, (univ.filter fun c => own c = some z).card + 1 = m + (univ.filter fun x => z ∉ D x).card) := by
  classical
  let Pe := {p : α × β // p.2 ∈ D p.1 ∧ p.2 ∉ Y0}
  let O := Σ z : {z // z ∈ Y0}, Fin (m - 1 + (univ.filter fun x => z.1 ∉ D x).card)
  have cP : Fintype.card Pe = t := by
    have e1 : Fintype.card Pe = ∑ x, (D x \ Y0).card := by
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext z; simp
    have e2 : ∀ x, (D x \ Y0).card = (Y0 \ D x).card := by
      intro x
      have a := Finset.card_sdiff_add_card_inter (D x) Y0
      have b := Finset.card_sdiff_add_card_inter Y0 (D x)
      rw [Finset.inter_comm] at b
      rw [hm] at a; rw [hY] at b; omega
    rw [e1, ← hs]
    simp only [e2, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext z; simp
  have cO : Fintype.card O = m * (m-1) + t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hY, smul_eq_mul]
    congr 1
    rw [← hs, ← Finset.sum_coe_sort Y0]
  have cc : Fintype.card Γ = Fintype.card (Pe ⊕ O) := by
    rw [Fintype.card_sum, cP, cO]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  let e : Γ ≃ Pe ⊕ O := Fintype.equivOfCardEq cc
  let τ : α → β → Option Γ := fun x z => if h : z ∈ D x ∧ z ∉ Y0 then some (e.symm (.inl ⟨(x,z), h⟩)) else none
  let own : Γ → Option β := fun c => match e c with
    | .inl _ => none
    | .inr o => some o.1.1
  refine ⟨fun x z => (τ x z).getD (Classical.arbitrary Γ), own, ?_, ?_, ?_, ?_, ?_⟩
  · intro x z a b
    simp [τ, own, a, b]
  · intro x z x' z' a b a' b' h
    simp only [τ, a, b, a', b', not_false_eq_true, and_self, dif_pos, Option.getD_some] at h
    exact Prod.mk.inj (congrArg Subtype.val (Sum.inl.inj (e.symm.injective h)))
  · intro c hc
    rcases q : e c with p | o
    · refine ⟨p.1.1, p.1.2, p.2.1, p.2.2, ?_⟩
      simp only [τ, p.2.1, p.2.2, not_false_eq_true, and_self, dif_pos, Option.getD_some]
      rw [Equiv.symm_apply_eq, q]
    · simp [own, q] at hc
  · intro c z hc
    rcases q : e c with p | o
    · simp [own, q] at hc
    · simp only [own, q, Option.some.injEq] at hc
      rw [← hc]; exact o.1.2
  · intro z hz
    have : (univ.filter fun c => own c = some z) =
        (univ : Finset (Fin (m - 1 + (univ.filter fun x => z ∉ D x).card))).image
          (fun i => e.symm (.inr ⟨⟨z, hz⟩, i⟩)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hc
        rcases q : e c with p | o
        · simp [own, q] at hc
        · simp only [own, q, Option.some.injEq] at hc
          obtain ⟨⟨z', hz'⟩, i⟩ := o
          dsimp only at hc
          subst hc
          exact ⟨i, by rw [Equiv.symm_apply_eq, q]⟩
      · rintro ⟨i, rfl⟩
        simp [own]
    rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    · dsimp only; omega
    · intro i j h
      have := Sum.inr.inj (e.symm.injective h)
      exact eq_of_heq (Sigma.mk.inj this).2
end
end Splc

namespace Splc

theorem saturated {α β Γ : Type} [Fintype α] [Fintype β] [Fintype Γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq Γ] [Nonempty Γ]
    (D : α → Finset β) (Y0 : Finset β) (m t : ℕ) (hm : ∀ x, (D x).card = m) (hY : Y0.card = m)
    (hs : ∑ z ∈ Y0, (univ.filter fun x => z ∉ D x).card = t)
    (hk : Fintype.card α + 2 * m = 2 * t + m * m + 1) (hΓ : Fintype.card Γ + 1 = Fintype.card α + m)
    (y y' : β) (hy' : y' ∈ Y0) (hy : y ∉ Y0)
    (E C : Finset α) (φ : α → α) (hE : ∀ x ∈ E, D x ≠ Y0 ∧ y' ∈ D x)
    (hφ : ∀ x ∈ E, y ∈ D (φ x) ∧ φ x ≠ x) (hφ' : ∀ x ∈ E, ∀ z ∈ E, φ x = φ z → x = z)
    (hC : ∀ x ∈ C, x ∉ E ∧ y' ∈ D x)
    (hcount : (∃ x ∈ C, D x = Y0) → (univ.filter fun x => y ∈ D x).card ≤
      E.card + (univ.filter fun x => D x = Y0 ∧ x ∉ C).card) :
    ∃ (f : α → α → Γ) (g : α → β → Γ),
    (∀ x x', f x x' = f x' x) ∧
    (∀ x a b, a ≠ x → b ≠ x → f x a = f x b → a = b) ∧
    (∀ x a y, a ≠ x → y ∈ D x → f x a ≠ g x y) ∧
    (∀ x y z, y ∈ D x → z ∈ D x → g x y = g x z → y = z) ∧
    (∀ y a b, y ∈ D a → y ∈ D b → g a y = g b y → a = b) ∧
    (∀ x ∈ C, ∀ x', y ∈ D x' → g x y' ≠ g x' y) := by
  classical
  have hm0 : 0 < m := hY ▸ Finset.card_pos.2 ⟨y', hy'⟩
  obtain ⟨τ, own, o1, o2, o3, o4, o5⟩ := colors (Γ := Γ) D Y0 m t hm hY hm0 hs hk hΓ
  set S : Finset α := univ.filter fun x => D x ≠ Y0 with hS
  have mS : ∀ x, x ∈ S ↔ D x ≠ Y0 := by intro x; simp [hS]
  let nh : β → ℕ := fun z => (univ.filter fun x => z ∉ D x).card
  have dS : ∀ x z, z ∈ D x → z ∉ Y0 → x ∈ S := by
    intro x z a b; rw [mS]; rintro e; exact b (e ▸ a)
  have miss : ∀ x ∈ S, ∃ z ∈ Y0, z ∉ D x := by
    intro x hx
    by_contra h
    push Not at h
    exact (mS x).1 hx (Finset.eq_of_subset_of_card_le h (by rw [hm, hY])).symm
  have nhS : ∀ z ∈ Y0, (S.filter fun x => z ∈ D x).card + nh z = S.card := by
    intro z hz
    have : (univ.filter fun x => z ∉ D x) = S.filter fun x => z ∉ D x := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨(mS x).2 fun e => h (e ▸ hz), h⟩, fun h => h.2⟩
    show _ + (univ.filter fun x => z ∉ D x).card = _
    rw [this]
    exact Finset.card_filter_add_card_filter_not _
  have cover : ∀ Q ⊆ Y0, ∀ T : Finset α, (∀ x ∈ T, ∃ z ∈ Q, z ∉ D x) → T.card ≤ ∑ z ∈ Q, nh z := by
    intro Q _ T hT
    calc T.card ≤ (Q.biUnion fun z => univ.filter fun x => z ∉ D x).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨z, h1, h2⟩ := hT x hx
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨z, h1, h2⟩
      _ ≤ _ := Finset.card_biUnion_le
  have St : S.card ≤ t := hs ▸ cover Y0 subset_rfl S miss
  -- colors for the edges `x y'`, `x ∈ C ∩ S`
  obtain ⟨ψ, ψ1, ψ2⟩ : ∃ ψ : α → Γ, (∀ x ∈ C ∩ S, ∃ z, z ≠ y' ∧ own (ψ x) = some z) ∧
      ∀ x ∈ C ∩ S, ∀ x' ∈ C ∩ S, ψ x = ψ x' → x = x' := by
    let A : Finset Γ := (Y0.erase y').biUnion fun z => univ.filter fun c => own c = some z
    have hA : (C ∩ S).card ≤ A.card := by
      have h1 := cover (Y0.erase y') (Finset.erase_subset _ _) (C ∩ S) (by
        intro x hx
        rw [Finset.mem_inter] at hx
        obtain ⟨z, h1, h2⟩ := miss x hx.2
        exact ⟨z, Finset.mem_erase.2 ⟨fun e => h2 (e ▸ (hC x hx.1).2), h1⟩, h2⟩)
      refine h1.trans ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_le_sum fun z hz => ?_
        have := o5 z (Finset.mem_of_mem_erase hz)
        show (univ.filter fun x => z ∉ D x).card ≤ _
        omega
      · intro z _ z' _ n
        rw [Function.onFun, Finset.disjoint_left]
        intro c h h'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
        exact n (Option.some.inj (h.symm.trans h'))
    obtain ⟨A', hA1, hA2⟩ := Finset.exists_subset_card_eq hA
    let q := Finset.equivOfCardEq hA2.symm
    refine ⟨fun x => if h : x ∈ C ∩ S then q ⟨x, h⟩ else Classical.arbitrary Γ, ?_, ?_⟩
    · intro x hx
      simp only [hx, dif_pos]
      have := hA1 (q ⟨x, hx⟩).2
      simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at this
      obtain ⟨z, ⟨a, _⟩, b⟩ := this
      exact ⟨z, a, b⟩
    · intro x hx x' hx'
      simp only [hx, hx', dif_pos]
      intro e
      exact congrArg Subtype.val (q.injective (Subtype.ext e))
  let γ : α → β → Γ := fun x z => if z ∉ Y0 then τ x z else if x ∈ E then τ (φ x) y else ψ x
  let P : Set (Sym2 (α ⊕ β)) := {e | ∃ x z, e = s(.inl x, .inr z) ∧ (z ∉ Y0 ∨ (z = y' ∧ (x ∈ E ∨ x ∈ C)))}
  have hP : ∀ x z, s(Sum.inl x, Sum.inr z) ∈ P ↔ (z ∉ Y0 ∨ (z = y' ∧ (x ∈ E ∨ x ∈ C))) := by
    intro x z
    constructor
    · rintro ⟨x', z', e, h⟩
      rw [Sym2.eq_iff] at e
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self, or_false] at e
      rw [e.1, e.2]; exact h
    · intro h; exact ⟨x, z, rfl, h⟩
  have hPl : ∀ a b, s(Sum.inl a, Sum.inl b) ∉ P := by
    rintro a b ⟨x, z, e, _⟩
    rw [Sym2.eq_iff] at e
    simp at e
  let c0 : Sym2 (α ⊕ β) → Γ := Sym2.lift ⟨fun u w => match u, w with
    | .inl x, .inr z => γ x z
    | .inr z, .inl x => γ x z
    | .inl _, .inl _ => Classical.arbitrary Γ
    | .inr _, .inr _ => Classical.arbitrary Γ, by rintro (a | a) (b | b) <;> rfl⟩
  have hc0 : ∀ x z, c0 s(.inl x, .inr z) = γ x z := fun _ _ => rfl
  let F : Sym2 (α ⊕ β) → Finset Γ := Sym2.lift ⟨fun u w => match u, w with
    | .inl x, .inr z => univ.filter fun c => own c = some z
    | .inr z, .inl x => univ.filter fun c => own c = some z
    | .inl _, .inl _ => ∅
    | .inr _, .inr _ => ∅, by rintro (a | a) (b | b) <;> rfl⟩
  have hF : ∀ x z, F s(.inl x, .inr z) = univ.filter fun c => own c = some z := fun _ _ => rfl
  have hF' : ∀ a b, F s(.inl a, .inl b) = ∅ := fun _ _ => rfl
  have Yy : ∀ z, z = y' → ¬ (z ∉ Y0) := fun z h h' => h' (h ▸ hy')
  have gP : ∀ x z, z ∉ Y0 → γ x z = τ x z := fun x z h => if_pos h
  have gE : ∀ x ∈ E, γ x y' = τ (φ x) y := by
    intro x h; simp only [γ, hy', not_true, if_false, h, if_true]
  have gC : ∀ x ∈ C, γ x y' = ψ x := by
    intro x h; simp only [γ, hy', not_true, if_false, (hC x h).1]
  have oE : ∀ x ∈ E, own (τ (φ x) y) = none := fun x h => o1 _ _ (hφ x h).1 hy
  have hineq : 2 * S.card + 2 * m < Fintype.card Γ + 4 := by
    have : 3 * m < m * m + 4 := by
      rcases Nat.lt_or_ge m 3 with h | h
      · interval_cases m <;> omega
      · nlinarith
    omega
  obtain ⟨c, c1, c2, c3⟩ := greedy (core S D) P c0 F (by
    rintro (x | z) (x' | z') (x'' | z'') h h' n p p'
    · exact (hPl _ _ p).elim
    · exact (hPl _ _ p).elim
    · exact (hPl _ _ p').elim
    · rw [hc0, hc0]
      rw [hP] at p p'
      rw [core_lr] at h h'
      have n' : z' ≠ z'' := fun e => n (by rw [e])
      rcases p with p | ⟨rfl, p⟩
      · rcases p' with p' | ⟨rfl, p'⟩
        · rw [gP _ _ p, gP _ _ p']
          exact fun e => n' (o2 _ _ _ _ h.2 p h'.2 p' e).2
        · rw [gP _ _ p]
          rcases p' with q | q
          · rw [gE _ q]
            exact fun e => (hφ x q).2 (o2 _ _ _ _ h.2 p (hφ x q).1 hy e).1.symm
          · rw [gC _ q]
            intro e
            obtain ⟨w, _, hw⟩ := ψ1 x (Finset.mem_inter.2 ⟨q, h.1⟩)
            rw [← e, o1 _ _ h.2 p] at hw; simp at hw
      · rcases p' with p' | ⟨rfl, p'⟩
        · rw [gP _ _ p']
          rcases p with q | q
          · rw [gE _ q]
            exact fun e => (hφ x q).2 (o2 _ _ _ _ (hφ x q).1 hy h'.2 p' e).1
          · rw [gC _ q]
            intro e
            obtain ⟨w, _, hw⟩ := ψ1 x (Finset.mem_inter.2 ⟨q, h.1⟩)
            rw [e, o1 _ _ h'.2 p'] at hw; simp at hw
        · exact (n' rfl).elim
    · rw [Sym2.eq_swap, hP] at p
      rw [Sym2.eq_swap, hP] at p'
      rw [Sym2.eq_swap, hc0, Sym2.eq_swap (a := Sum.inr z), hc0]
      rw [core_rl] at h h'
      have n' : x' ≠ x'' := fun e => n (by rw [e])
      by_cases hz : z ∉ Y0
      · rw [gP _ _ hz, gP _ _ hz]
        exact fun e => n' (o2 _ _ _ _ h.2 hz h'.2 hz e).1
      · obtain ⟨e0, q⟩ := p.resolve_left hz
        obtain ⟨_, q'⟩ := p'.resolve_left hz
        subst e0
        rcases q with q | q <;> rcases q' with q' | q'
        · rw [gE _ q, gE _ q']
          exact fun e => n' (hφ' _ q _ q' (o2 _ _ _ _ (hφ _ q).1 hy (hφ _ q').1 hy e).1)
        · rw [gE _ q, gC _ q']
          intro e
          obtain ⟨w, _, hw⟩ := ψ1 _ (Finset.mem_inter.2 ⟨q', h'.1⟩)
          rw [← e, oE _ q] at hw; simp at hw
        · rw [gC _ q, gE _ q']
          intro e
          obtain ⟨w, _, hw⟩ := ψ1 _ (Finset.mem_inter.2 ⟨q, h.1⟩)
          rw [e, oE _ q'] at hw; simp at hw
        · rw [gC _ q, gC _ q']
          exact fun e => n' (ψ2 _ (Finset.mem_inter.2 ⟨q, h.1⟩) _ (Finset.mem_inter.2 ⟨q', h'.1⟩) e)
    · exact (core_rr S D _ _ h').elim
    · exact (core_rr S D _ _ h).elim
    · exact (core_rr S D _ _ h).elim) (by
    have aux : ∀ x z, (core S D).Adj (.inl x) (.inr z) → s(Sum.inl x, Sum.inr z) ∉ P →
        (F s(.inl x, .inr z)).card + (core S D).degree (.inl x) + (core S D).degree (.inr z) <
          Fintype.card Γ + 2 := by
      intro x z h p
      rw [hP] at p
      rw [core_lr] at h
      have hz : z ∈ Y0 := by by_contra q; exact p (.inl q)
      have a1 := deg_inl S D x h.1
      have a2 := deg_inr S D z
      have a3 := nhS z hz
      have a4 := o5 z hz
      rw [hm] at a1
      rw [hF]
      change _ = m + nh z at a4
      omega
    rintro (x | z) (x' | z') h p
    · rw [core_ll] at h
      have a1 := deg_inl S D x h.2.1
      have a2 := deg_inl S D x' h.2.2
      rw [hm] at a1 a2
      rw [hF', Finset.card_empty]
      omega
    · exact aux _ _ h p
    · rw [Sym2.eq_swap] at p ⊢
      have := aux _ _ h.symm p
      omega
    · exact (core_rr S D _ _ h).elim)
  -- facts on the core coloring
  have G2 : ∀ x z, z ∈ D x → z ∉ Y0 → c s(.inl x, .inr z) = τ x z := by
    intro x z _ b
    rw [c1 _ ((hP x z).2 (.inl b)), hc0, gP _ _ b]
  have GE : ∀ x ∈ E, c s(.inl x, .inr y') = τ (φ x) y := by
    intro x h
    rw [c1 _ ((hP x y').2 (.inr ⟨rfl, .inl h⟩)), hc0, gE _ h]
  have GC : ∀ x ∈ C, c s(.inl x, .inr y') = ψ x := by
    intro x h
    rw [c1 _ ((hP x y').2 (.inr ⟨rfl, .inr h⟩)), hc0, gC _ h]
  have G1 : ∀ x z, x ∈ S → z ∈ D x → z ∈ Y0 → own (c s(.inl x, .inr z)) ≠ some z := by
    intro x z hx hz h0
    by_cases p : s(Sum.inl x, Sum.inr z) ∈ P
    · rw [hP] at p
      obtain ⟨e0, q⟩ := p.resolve_left (fun h => h h0)
      subst e0
      rcases q with q | q
      · rw [GE _ q, oE _ q]; simp
      · rw [GC _ q]
        obtain ⟨w, h1, h2⟩ := ψ1 x (Finset.mem_inter.2 ⟨q, hx⟩)
        rw [h2]; intro e; exact h1 (Option.some.inj e)
    · have := c2 (.inl x) (.inr z) ⟨hx, hz⟩ p
      rw [hF] at this
      simpa using this
  let A : Finset (α ⊕ β) := S.disjSum Y0
  have cA : A.card = S.card + m := by rw [Finset.card_disjSum, hY]
  let R : α ⊕ β → Finset Γ := fun u => univ.filter fun d =>
    (∀ w, (core S D).Adj u w → c s(u,w) ≠ d) ∧ ∀ z, u = .inr z → own d ≠ some z
  have mR : ∀ u d, d ∈ R u ↔ (∀ w, (core S D).Adj u w → c s(u,w) ≠ d) ∧ ∀ z, u = .inr z → own d ≠ some z := by
    intro u d; simp [R]
  set w := Fintype.card α - S.card with hw
  have Sk : S.card ≤ Fintype.card α := Finset.card_le_univ S
  have cused : ∀ u, (((core S D).neighborFinset u).image fun w => c s(u,w)).card = (core S D).degree u := by
    intro u
    rw [Finset.card_image_of_injOn, SimpleGraph.card_neighborFinset_eq_degree]
    intro a ha b hb e
    by_contra n
    exact c3 u a b (by simpa using ha) (by simpa using hb) n e
  have cR : ∀ u ∈ A, (R u).card = w := by
    rintro (x | z) hu
    · have hx : x ∈ S := by simpa [A] using hu
      have : R (.inl x) = univ \ (((core S D).neighborFinset (.inl x)).image fun w => c s(.inl x,w)) := by
        ext d
        rw [mR]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          SimpleGraph.mem_neighborFinset, not_exists, not_and, reduceCtorEq, false_imp_iff,
          implies_true, and_true]
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), cused, Finset.card_univ]
      have a1 := deg_inl S D x hx
      rw [hm] at a1
      omega
    · have hz : z ∈ Y0 := by simpa [A] using hu
      have : R (.inr z) = univ \ ((((core S D).neighborFinset (.inr z)).image fun w => c s(.inr z,w)) ∪
          univ.filter fun d => own d = some z) := by
        ext d
        rw [mR]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_union,
          SimpleGraph.mem_neighborFinset, not_exists, not_and, not_or, Finset.mem_filter,
          Sum.inr.injEq, forall_eq']
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint, cused,
        Finset.card_univ, deg_inr]
      · have a3 := nhS z hz
        have a4 := o5 z hz
        change _ = m + nh z at a4
        omega
      · rw [Finset.disjoint_left]
        intro d hd hd'
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
          Finset.mem_univ, true_and] at hd hd'
        obtain ⟨u, h1, h2⟩ := hd
        rcases u with x | z'
        · rw [core_rl] at h1
          rw [Sym2.eq_swap] at h2
          exact G1 x z h1.1 h1.2 hz (h2 ▸ hd')
        · exact (core_rr S D _ _ h1).elim
  have rc : ∀ d, ∃ q, (A.filter fun u => d ∈ R u).card + 2 * q + 1 = S.card + m := by
    intro d
    let Cov := univ.filter fun u => ∃ w, (core S D).Adj u w ∧ c s(u,w) = d
    have hev : Cov.card % 2 = 0 := cov_even _ c c3 d
    have mC : ∀ u, u ∈ Cov ↔ ∃ w, (core S D).Adj u w ∧ c s(u,w) = d := by intro u; simp [Cov]
    have CS : ∀ x, .inl x ∈ Cov → x ∈ S := by
      intro x h
      obtain ⟨w, h, _⟩ := (mC _).1 h
      rcases w with b | z
      · exact h.2.1
      · exact h.1
    have nR : ∀ u, u ∈ Cov → d ∉ R u := by
      intro u h h'
      obtain ⟨w, h1, h2⟩ := (mC _).1 h
      exact ((mR _ _).1 h').1 w h1 h2
    rcases ho : own d with _ | z0
    · obtain ⟨x0, z0, hz, hz0, hd⟩ := o3 d ho
      have m0 : Sum.inr z0 ∈ Cov := (mC _).2 ⟨.inl x0, ⟨dS _ _ hz hz0, hz⟩, by
        rw [Sym2.eq_swap, G2 _ _ hz hz0, hd]⟩
      have : (A.filter fun u => d ∈ R u) ∪ Cov.erase (.inr z0) = A := by
        ext u
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact h.1
          · rcases u with x | z
            · simpa [A] using CS x h2
            · by_contra q
              have q : z ∉ Y0 := by simpa [A] using q
              obtain ⟨w, h3, h4⟩ := (mC _).1 h2
              rcases w with x | z'
              · rw [core_rl] at h3
                rw [Sym2.eq_swap, G2 _ _ h3.2 q, ← hd] at h4
                exact h1 (by rw [(o2 _ _ _ _ h3.2 q hz hz0 h4).2])
              · exact (core_rr S D _ _ h3).elim
        · intro hu
          by_cases q : u ∈ Cov
          · right
            refine ⟨?_, q⟩
            rintro rfl
            exact hz0 (by simpa [A] using hu)
          · left
            refine ⟨hu, (mR _ _).2 ⟨fun w h1 h2 => q ((mC _).2 ⟨w, h1, h2⟩), fun z _ => by rw [ho]; simp⟩⟩
      have cc := congrArg Finset.card this
      rw [Finset.card_union_of_disjoint, cA] at cc
      · have := Finset.card_erase_add_one m0
        exact ⟨Cov.card / 2 - 1, by omega⟩
      · rw [Finset.disjoint_left]
        intro u h1 h2
        exact nR u (Finset.mem_of_mem_erase h2) (Finset.mem_filter.1 h1).2
    · have hz0 := o4 _ _ ho
      have m0 : Sum.inr z0 ∉ Cov := by
        intro h
        obtain ⟨w, h3, h4⟩ := (mC _).1 h
        rcases w with x | z'
        · rw [core_rl] at h3
          rw [Sym2.eq_swap] at h4
          exact G1 _ _ h3.1 h3.2 hz0 (h4 ▸ ho)
        · exact (core_rr S D _ _ h3).elim
      have : (A.filter fun u => d ∈ R u) ∪ insert (.inr z0) Cov = A := by
        ext u
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h2)
          · exact h.1
          · simpa [A] using hz0
          · rcases u with x | z
            · simpa [A] using CS x h2
            · by_contra q
              have q : z ∉ Y0 := by simpa [A] using q
              obtain ⟨w, h3, h4⟩ := (mC _).1 h2
              rcases w with x | z'
              · rw [core_rl] at h3
                rw [Sym2.eq_swap, G2 _ _ h3.2 q] at h4
                have := o1 _ _ h3.2 q
                rw [h4, ho] at this; simp at this
              · exact (core_rr S D _ _ h3).elim
        · intro hu
          by_cases q : u ∈ Cov
          · exact .inr (.inr q)
          by_cases q' : u = .inr z0
          · exact .inr (.inl q')
          · left
            refine ⟨hu, (mR _ _).2 ⟨fun w h1 h2 => q ((mC _).2 ⟨w, h1, h2⟩), fun z hz => ?_⟩⟩
            rw [ho]; intro e
            exact q' (by rw [hz, Option.some.inj e])
      have cc := congrArg Finset.card this
      rw [Finset.card_union_of_disjoint, cA, Finset.card_insert_of_notMem m0] at cc
      · exact ⟨Cov.card / 2, by omega⟩
      · rw [Finset.disjoint_left]
        intro u h1 h2
        rcases Finset.mem_insert.1 h2 with rfl | h2
        · exact ((mR _ _).1 (Finset.mem_filter.1 h1).2).2 z0 rfl ho
        · exact nR u h2 (Finset.mem_filter.1 h1).2
  have conv : ∀ d, (univ.filter fun v : {u // u ∈ A} => d ∈ R v.1).card = (A.filter fun u => d ∈ R u).card := by
    intro d
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext u
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    tauto
  have mm : m * m % 2 = m % 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.mul_mod, h]
  have m3 : 3 * m ≤ m * m + 2 := by
    rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> omega
    · nlinarith
  obtain ⟨h, u, a1, a2, a3, a4, a5, a6⟩ := extend w {u // u ∈ A} (fun v => R v.1) (fun v => cR _ v.2)
    (fun d => by rw [conv]; obtain ⟨q, hq⟩ := rc d; omega)
    (fun d => by rw [conv]; obtain ⟨q, hq⟩ := rc d; omega)
    (by rw [Fintype.card_coe, cA]; omega)
  have Q : ∀ v i w, (core S D).Adj v.1 w → c s(v.1, w) ≠ h v i := fun v i w hh =>
    ((mR _ _).1 (a1 v i)).1 w hh
  have il : ∀ {x}, x ∈ S → Sum.inl x ∈ A := by intro x hx; simpa [A] using hx
  have ir : ∀ {z}, z ∈ Y0 → Sum.inr z ∈ A := by intro z hz; simpa [A] using hz
  let v' : {u // u ∈ A} := ⟨.inr y', ir hy'⟩
  let K := (univ.filter fun x => y ∈ D x).image fun x => τ x y
  have cW : Fintype.card {x // x ∉ S} = Fintype.card (Fin w) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨e, he⟩ := equiv_into cW (univ.filter fun x : {x // x ∉ S} => x.1 ∈ C)
    (univ.filter fun i => h v' i ∉ K) (by
      rcases (univ.filter fun x : {x // x ∉ S} => x.1 ∈ C).eq_empty_or_nonempty with q | ⟨x, hx⟩
      · rw [q]; simp
      · have hxC : x.1 ∈ C := by simpa using hx
        have hx0 : D x.1 = Y0 := by
          by_contra q; exact x.2 ((mS _).2 q)
        have hcount := hcount ⟨x.1, hxC, hx0⟩
        have b1 : (univ.filter fun i => h v' i ∈ K).card + E.card ≤ K.card := by
          have i1 : (E.image fun x => τ (φ x) y).card = E.card := by
            refine Finset.card_image_of_injOn fun a ha b hb q => ?_
            exact hφ' a ha b hb (o2 _ _ _ _ (hφ _ ha).1 hy (hφ _ hb).1 hy q).1
          have i2 : ((univ.filter fun i => h v' i ∈ K).image (h v')).card =
              (univ.filter fun i => h v' i ∈ K).card := Finset.card_image_of_injective _ (a2 v')
          rw [← i1, ← i2, ← Finset.card_union_of_disjoint]
          · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
            · intro d hd
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
              exact (Finset.mem_filter.1 hi).2
            · intro d hd
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
              exact Finset.mem_image.2 ⟨φ x, by simpa using (hφ x hx).1, rfl⟩
          · rw [Finset.disjoint_left]
            intro d hd hd'
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hd
            obtain ⟨x, hx, q⟩ := Finset.mem_image.1 hd'
            have := Q v' i (.inl x) ⟨(mS x).2 (hE x hx).1, (hE x hx).2⟩
            apply this
            rw [← q, ← GE x hx, Sym2.eq_swap]
        have b2 : K.card ≤ (univ.filter fun x => y ∈ D x).card := Finset.card_image_le
        have b3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin w))) (fun i => h v' i ∈ K)
        rw [Finset.card_univ, Fintype.card_fin] at b3
        have b4 : (univ.filter fun x : {x // x ∉ S} => x.1 ∈ C).card +
            (univ.filter fun x => D x = Y0 ∧ x ∉ C).card = w := by
          rw [← Fintype.card_fin w, ← cW, ← Finset.card_univ,
            ← Finset.card_filter_add_card_filter_not (s := (univ : Finset {x // x ∉ S})) (fun x => x.1 ∈ C)]
          congr 1
          rw [← Finset.card_map (Function.Embedding.subtype _)]
          congr 1
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.subtype_apply, Subtype.exists, exists_and_left, exists_prop,
            exists_eq_right_right, mS, not_not]
          tauto
        omega)
  let f : α → α → Γ := fun a b =>
    if ha : a ∈ S then (if hb : b ∈ S then c s(.inl a, .inl b) else h ⟨.inl a, il ha⟩ (e ⟨b, hb⟩))
    else (if hb : b ∈ S then h ⟨.inl b, il hb⟩ (e ⟨a, ha⟩) else u (e ⟨a, ha⟩) (e ⟨b, hb⟩))
  let g : α → β → Γ := fun x z =>
    if hx : x ∈ S then c s(.inl x, .inr z) else
      if hz : z ∈ Y0 then h ⟨.inr z, ir hz⟩ (e ⟨x, hx⟩) else Classical.arbitrary Γ
  have ei : ∀ {a b} (ha : a ∉ S) (hb : b ∉ S), e ⟨a, ha⟩ = e ⟨b, hb⟩ → a = b := by
    intro a b ha hb q
    exact congrArg Subtype.val (e.injective q)
  have DY : ∀ {x}, x ∉ S → D x = Y0 := by
    intro x hx; by_contra q; exact hx ((mS x).2 q)
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [f, ha, hb, dif_pos, dif_neg, not_false_eq_true]
    · rw [Sym2.eq_swap]
    · exact a4 _ _
  · intro x a b hax hbx
    by_cases hx : x ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp only [f, ha, hb, hx, dif_pos, dif_neg, not_false_eq_true] <;> intro q
    · by_contra n
      exact c3 (.inl x) (.inl a) (.inl b) ⟨hax.symm, hx, ha⟩ ⟨hbx.symm, hx, hb⟩ (by simpa using n) q
    · exact (Q ⟨.inl x, il hx⟩ _ (.inl a) ⟨hax.symm, hx, ha⟩ q).elim
    · exact (Q ⟨.inl x, il hx⟩ _ (.inl b) ⟨hbx.symm, hx, hb⟩ q.symm).elim
    · exact ei ha hb (a2 _ q)
    · have := a3 _ q
      simpa using this
    · exact (a6 _ _ _ (fun q => hbx (ei hb hx q)) q.symm).elim
    · exact (a6 _ _ _ (fun q => hax (ei ha hx q)) q).elim
    · exact ei ha hb (a5 _ _ _ (fun q => hax (ei ha hx q)) (fun q => hbx (ei hb hx q)) q)
  · intro x a z hax hz
    by_cases hx : x ∈ S <;> by_cases ha : a ∈ S <;>
      simp only [f, g, ha, hx, dif_pos, dif_neg, not_false_eq_true]
    · exact c3 (.inl x) (.inl a) (.inr z) ⟨hax.symm, hx, ha⟩ ⟨hx, hz⟩ (by simp)
    · exact fun q => Q ⟨.inl x, il hx⟩ _ (.inr z) ⟨hx, hz⟩ q.symm
    · rw [DY hx] at hz
      simp only [hz, dif_pos]
      intro q
      have := a3 _ q
      simp at this
    · rw [DY hx] at hz
      simp only [hz, dif_pos]
      exact a6 _ _ _ (fun q => hax (ei ha hx q))
  · intro x z z' hz hz' q
    by_cases hx : x ∈ S
    · simp only [g, hx, dif_pos] at q
      by_contra n
      exact c3 (.inl x) (.inr z) (.inr z') ⟨hx, hz⟩ ⟨hx, hz'⟩ (by simpa using n) q
    · rw [DY hx] at hz hz'
      simp only [g, hx, hz, hz', dif_pos, dif_neg, not_false_eq_true] at q
      have := a3 _ q
      simpa using this
  · have mix : ∀ z a b, a ∈ S → b ∉ S → z ∈ D a → z ∈ D b → g a z ≠ g b z := by
      intro z a b ha hb za zb
      rw [DY hb] at zb
      simp only [g, ha, hb, zb, dif_pos, dif_neg, not_false_eq_true]
      rw [Sym2.eq_swap]
      exact Q ⟨.inr z, ir zb⟩ _ (.inl a) ⟨ha, za⟩
    intro z a b za zb q
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [g, ha, hb, dif_pos] at q
      by_contra n
      rw [Sym2.eq_swap, Sym2.eq_swap (a := Sum.inl b)] at q
      exact c3 (.inr z) (.inl a) (.inl b) ⟨ha, za⟩ ⟨hb, zb⟩ (by simpa using n) q
    · exact (mix z a b ha hb za zb q).elim
    · exact (mix z b a hb ha zb za q.symm).elim
    · rw [DY ha] at za
      simp only [g, ha, hb, za, dif_pos, dif_neg, not_false_eq_true] at q
      exact ei ha hb (a2 _ q)
  · intro x hx x' hx'
    have hS' := dS x' y hx' hy
    have r1 : g x' y = τ x' y := by
      simp only [g, hS', dif_pos]; exact G2 _ _ hx' hy
    rw [r1]
    by_cases hxS : x ∈ S
    · simp only [g, hxS, dif_pos]
      rw [GC x hx]
      obtain ⟨w, _, h2⟩ := ψ1 x (Finset.mem_inter.2 ⟨hx, hxS⟩)
      intro q
      rw [q, o1 _ _ hx' hy] at h2; simp at h2
    · simp only [g, hxS, hy', dif_pos, dif_neg, not_false_eq_true]
      have := he ⟨x, hxS⟩ (by simpa using hx)
      have := (Finset.mem_filter.1 this).2
      intro q
      apply this
      exact Finset.mem_image.2 ⟨x', by simpa using hx', q.symm⟩
end Splc

namespace Splc
section
variable {α β Γ : Type} [Fintype α] [Fintype β] [Fintype Γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq Γ] [Nonempty Γ]

/-- Number of non-neighbors. -/
def nn (B : α → Finset β) (z : β) : ℕ := (univ.filter fun x => z ∉ B x).card

omit [Fintype β] in
theorem nn_add (B : α → Finset β) (z : β) : nn B z + (univ.filter fun x => z ∈ B x).card = Fintype.card α := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset α)) (fun x => z ∈ B x)
  rw [Finset.card_univ] at this
  unfold nn; omega

theorem key (B : α → Finset β) (m t : ℕ) (hm : ∀ x, (B x).card = m)
    (hk : Fintype.card α + 2 * m = 2 * t + m * m + 1) (hΓ : Fintype.card Γ + 1 = Fintype.card α + m)
    (v : α) (y y' : β) (hy' : y' ∈ B v) (hy : y ∉ B v)
    (h0 : t ≤ ∑ z ∈ B v, nn B z)
    (h1 : ∑ z ∈ B v, nn B z ≤ t + (univ.filter fun x => y ∈ B x ∧ y' ∉ B x).card)
    (h2 : ∀ x, B x = insert y ((B v).erase y') → t ≤ ∑ z ∈ B x, nn B z) : Col B Γ := by
  classical
  have hne : y ≠ y' := fun e => hy (e ▸ hy')
  obtain ⟨C, hC, hCc⟩ := Finset.exists_subset_card_eq
    (show (∑ z ∈ B v, nn B z) - t ≤ (univ.filter fun x => y ∈ B x ∧ y' ∉ B x).card by omega)
  have mC : ∀ x ∈ C, y ∈ B x ∧ y' ∉ B x := fun x hx => by simpa using hC hx
  let D : α → Finset β := fun x => if x ∈ C then insert y' ((B x).erase y) else B x
  have D1 : ∀ x ∈ C, D x = insert y' ((B x).erase y) := fun x hx => if_pos hx
  have D2 : ∀ x, x ∉ C → D x = B x := fun x hx => if_neg hx
  have hvC : v ∉ C := fun h => (mC v h).2 hy'
  have hDm : ∀ x, (D x).card = m := by
    intro x
    by_cases hx : x ∈ C
    · rw [D1 x hx, Finset.card_insert_of_notMem (fun h => (mC x hx).2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one (mC x hx).1, hm]
    · rw [D2 x hx, hm]
  have oth : ∀ x z, z ≠ y → z ≠ y' → (z ∈ D x ↔ z ∈ B x) := by
    intro x z a b
    by_cases hx : x ∈ C
    · rw [D1 x hx]; simp [a, b]
    · rw [D2 x hx]
  have y'D : ∀ x, y' ∈ D x ↔ y' ∈ B x ∨ x ∈ C := by
    intro x
    by_cases hx : x ∈ C
    · rw [D1 x hx]; simp [hx]
    · rw [D2 x hx]; simp [hx]
  have yD : ∀ x, y ∈ D x ↔ y ∈ B x ∧ x ∉ C := by
    intro x
    by_cases hx : x ∈ C
    · rw [D1 x hx]; simp [hx, hne]
    · rw [D2 x hx]; simp [hx]
  have ny' : nn D y' + C.card = nn B y' := by
    unfold nn
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, y'D, not_or]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact (mC x h).2
      · intro h; by_cases hx : x ∈ C
        · exact .inr hx
        · exact .inl ⟨h, hx⟩
    · rw [Finset.disjoint_left]
      intro x h h'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y'D, not_or] at h
      exact h.2 h'
  have so : ∑ z ∈ (B v).erase y', nn D z = ∑ z ∈ (B v).erase y', nn B z := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have a : z ≠ y' := Finset.ne_of_mem_erase hz
    have b : z ≠ y := fun e => hy (e ▸ Finset.mem_of_mem_erase hz)
    unfold nn
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    rw [oth x z b a]
  have s1 := Finset.sum_erase_add (B v) (nn B) hy'
  have s2 := Finset.sum_erase_add (B v) (nn D) hy'
  have hDs : ∑ z ∈ B v, nn D z = t := by omega
  obtain ⟨E, φ, E1, E2, E3, E4⟩ := partial_inj
    (univ.filter fun x => D x ≠ B v ∧ y' ∈ D x ∧ x ∉ C) (univ.filter fun x => y ∈ D x)
  have mE : ∀ x ∈ E, D x ≠ B v ∧ y' ∈ D x ∧ x ∉ C := fun x hx => by simpa using E1 hx
  obtain ⟨f, g, g1, g2, g3, g4, g5, g6⟩ := saturated (Γ := Γ) D (B v) m t hDm (hm v) hDs hk hΓ y y' hy' hy E C φ
    (fun x hx => ⟨(mE x hx).1, (mE x hx).2.1⟩) (fun x hx => by simpa using E3 x hx) E4
    (fun x hx => ⟨fun h => (mE x h).2.2 hx, (y'D x).2 (.inr hx)⟩) (by
      rintro ⟨x, hx, hxD⟩
      have hBx : B x = insert y ((B v).erase y') := by
        rw [← hxD, D1 x hx, Finset.erase_insert (fun h => (mC x hx).2 (Finset.mem_of_mem_erase h)),
          Finset.insert_erase (mC x hx).1]
      have q := h2 x hBx
      rw [hBx, Finset.sum_insert (fun h => hy (Finset.mem_of_mem_erase h))] at q
      have w0 : 0 < (univ.filter fun x => D x = B v ∧ x ∉ C).card :=
        Finset.card_pos.2 ⟨v, by simp [D2 v hvC, hvC]⟩
      have a1 : (univ.filter fun x => D x ≠ B v ∧ y' ∈ D x ∧ x ∉ C).card +
          (univ.filter fun x => D x = B v ∧ x ∉ C).card = (univ.filter fun x => y' ∈ B x).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, a, b⟩ | ⟨a, b⟩)
            · rwa [D2 x b] at a
            · rw [D2 x b] at a; rw [a]; exact hy'
          · intro h
            have hx : x ∉ C := fun q => (mC x q).2 h
            by_cases q : D x = B v
            · exact .inr ⟨q, hx⟩
            · exact .inl ⟨q, (y'D x).2 (.inl h), hx⟩
        · rw [Finset.disjoint_left]
          intro x h h'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
          exact h.1 h'.1
      have a2 : (univ.filter fun x => y ∈ D x).card + C.card = (univ.filter fun x => y ∈ B x).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, yD]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact (mC x h).1
          · intro h; by_cases hx : x ∈ C
            · exact .inr hx
            · exact .inl ⟨h, hx⟩
        · rw [Finset.disjoint_left]
          intro x h h'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, yD] at h
          exact h.2 h'
      have a3 := nn_add B y
      have a4 := nn_add B y'
      omega)
  refine ⟨f, fun x z => if x ∈ C ∧ z = y then g x y' else g x z, g1, g2, ?_, ?_, ?_⟩
  · intro x a z ha hz
    dsimp only
    split_ifs with h
    · exact g3 x a y' ha ((y'D x).2 (.inr h.1))
    · refine g3 x a z ha ?_
      by_cases hx : x ∈ C
      · have a : z ≠ y := fun e => h ⟨hx, e⟩
        have b : z ≠ y' := fun e => (mC x hx).2 (e ▸ hz)
        exact (oth x z a b).2 hz
      · rw [D2 x hx]; exact hz
  · intro x a b ha hb
    by_cases hx : x ∈ C
    · have mem : ∀ z ∈ B x, z ≠ y → z ∈ D x ∧ z ≠ y' := by
        intro z hz a
        have b : z ≠ y' := fun e => (mC x hx).2 (e ▸ hz)
        exact ⟨(oth x z a b).2 hz, b⟩
      have hy'D := (y'D x).2 (.inr hx)
      by_cases a1 : a = y <;> by_cases b1 : b = y <;> simp only [hx, a1, b1, and_true, and_false, if_true, if_false] <;> intro q
      · first | rfl | trivial | exact a1.trans b1.symm
      · exact ((mem b hb b1).2 (g4 x _ _ hy'D (mem b hb b1).1 q).symm).elim
      · exact ((mem a ha a1).2 (g4 x _ _ (mem a ha a1).1 hy'D q)).elim
      · exact g4 x _ _ (mem a ha a1).1 (mem b hb b1).1 q
    · simp only [hx, false_and, if_false]
      exact g4 x a b (by rw [D2 x hx]; exact ha) (by rw [D2 x hx]; exact hb)
  · intro z a b ha hb
    by_cases hz : z = y
    · subst hz
      by_cases a1 : a ∈ C <;> by_cases b1 : b ∈ C <;> simp only [a1, b1, and_true, if_true, if_false] <;> intro q
      · exact g5 y' a b ((y'D a).2 (.inr a1)) ((y'D b).2 (.inr b1)) q
      · exact (g6 a a1 b ((yD b).2 ⟨hb, b1⟩) q).elim
      · exact (g6 b b1 a ((yD a).2 ⟨ha, a1⟩) q.symm).elim
      · exact g5 z a b ((yD a).2 ⟨ha, a1⟩) ((yD b).2 ⟨hb, b1⟩) q
    · simp only [hz, and_false, if_false]
      have mem : ∀ x, z ∈ B x → z ∈ D x := by
        intro x h
        by_cases b : z = y'
        · rw [b]; exact (y'D x).2 (.inl (b ▸ h))
        · exact (oth x z hz b).2 h
      exact g5 z a b (mem a ha) (mem b hb)

theorem main_col (m : ℕ) (hα : 0 < Fintype.card α) (hΓ : Fintype.card Γ + 1 = Fintype.card α + m) :
    ∀ (n : ℕ) (B : α → Finset β), (∀ x, (B x).card = m) →
    Fintype.card β * (Fintype.card α)^2 < (∑ z, (univ.filter fun x => z ∈ B x).card ^ 2) + n →
    (((Fintype.card α + m) % 2 = 0 ∨ Fintype.card α + 2 * m ≤ m * m + 1) ∨
      ∃ t, Fintype.card α + 2 * m = 2 * t + m * m + 1 ∧ ∀ v, t ≤ ∑ z ∈ B v, nn B z) → Col B Γ := by
  classical
  intro n
  induction n with
  | zero =>
    intro B _ h
    exfalso
    have : ∑ z, (univ.filter fun x => z ∈ B x).card ^ 2 ≤ ∑ _z : β, (Fintype.card α)^2 :=
      Finset.sum_le_sum fun z _ => Nat.pow_le_pow_left (Finset.card_le_univ _) 2
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  | succ n ih =>
    intro B hm hn hcase
    obtain ⟨x0⟩ := Fintype.card_pos_iff.1 hα
    by_cases heq : ∀ x, B x = B x0
    · refine base B (B x0) heq hα (by rw [hm]; exact hΓ) ?_
      rw [hm]
      rcases hcase with h | ⟨t, h, h'⟩
      · exact h
      · right
        have : ∑ z ∈ B x0, nn B z = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          unfold nn
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ hh
          exact hh (by rw [heq]; exact hz)
        have := h' x0
        omega
    push Not at heq
    obtain ⟨x1, hx1⟩ := heq
    obtain ⟨y, hy1, hy0⟩ : ∃ y ∈ B x1, y ∉ B x0 := by
      by_contra h; push Not at h
      exact hx1 (Finset.eq_of_subset_of_card_le h (by rw [hm, hm]))
    obtain ⟨y', hy'0, hy'1⟩ : ∃ y ∈ B x0, y ∉ B x1 := by
      by_contra h; push Not at h
      exact hx1 (Finset.eq_of_subset_of_card_le h (by rw [hm, hm])).symm
    have hne : y ≠ y' := fun e => hy0 (e ▸ hy'0)
    set B' := shift B y y' with hB'
    have S1 : ∀ x, y ∈ B x → y' ∉ B x → B' x = insert y' ((B x).erase y) := fun x a b => if_pos ⟨a, b⟩
    have S2 : ∀ x, ¬ (y ∈ B x ∧ y' ∉ B x) → B' x = B x := fun x a => if_neg a
    have oth : ∀ x z, z ≠ y → z ≠ y' → (z ∈ B' x ↔ z ∈ B x) := by
      intro x z a b
      by_cases h : y ∈ B x ∧ y' ∉ B x
      · rw [S1 x h.1 h.2]; simp [a, b]
      · rw [S2 x h]
    have y'D : ∀ x, y' ∈ B' x ↔ y' ∈ B x ∨ y ∈ B x := by
      intro x
      by_cases h : y ∈ B x ∧ y' ∉ B x
      · rw [S1 x h.1 h.2]; simp [h.1]
      · rw [S2 x h]; tauto
    have yD : ∀ x, y ∈ B' x ↔ y ∈ B x ∧ y' ∈ B x := by
      intro x
      by_cases h : y ∈ B x ∧ y' ∉ B x
      · rw [S1 x h.1 h.2]; simp [hne, h.2]
      · rw [S2 x h]; tauto
    have hm' : ∀ x, (B' x).card = m := by
      intro x
      by_cases h : y ∈ B x ∧ y' ∉ B x
      · rw [S1 x h.1 h.2, Finset.card_insert_of_notMem (fun q => h.2 (Finset.mem_of_mem_erase q)),
          Finset.card_erase_add_one h.1, hm]
      · rw [S2 x h, hm]
    let d : β → ℕ := fun z => (univ.filter fun x => z ∈ B x).card
    let d' : β → ℕ := fun z => (univ.filter fun x => z ∈ B' x).card
    let a1 := (univ.filter fun x => y ∈ B x ∧ y' ∉ B x).card
    let a2 := (univ.filter fun x => y' ∈ B x ∧ y ∉ B x).card
    have a1p : 0 < a1 := Finset.card_pos.2 ⟨x1, by simp [hy1, hy'1]⟩
    have a2p : 0 < a2 := Finset.card_pos.2 ⟨x0, by simp [hy0, hy'0]⟩
    have e1 : d' y' = d y' + a1 := by
      simp only [d, d', a1]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, y'D]; tauto
      · rw [Finset.disjoint_left]; intro x h h'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
        exact h'.2 h
    have e2 : d' y' = d y + a2 := by
      simp only [d, d', a2]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, y'D]; tauto
      · rw [Finset.disjoint_left]; intro x h h'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
        exact h'.2 h
    have e3 : d y = d' y + a1 := by
      simp only [d, d', a1]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, yD]; tauto
      · rw [Finset.disjoint_left]; intro x h h'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, yD] at h h'
        exact h'.2 h.2
    have eo : ∀ z, z ≠ y → z ≠ y' → d' z = d z := by
      intro z a b
      simp only [d, d']
      congr 1
      exact Finset.filter_congr fun x _ => oth x z a b
    have hpot : ∑ z, d z ^ 2 + 1 ≤ ∑ z, d' z ^ 2 := by
      have q1 := Finset.sum_erase_add univ (fun z => d z ^ 2) (Finset.mem_univ y)
      have q2 := Finset.sum_erase_add univ (fun z => d' z ^ 2) (Finset.mem_univ y)
      have hy'e : y' ∈ (univ : Finset β).erase y := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
      have q3 := Finset.sum_erase_add (univ.erase y) (fun z => d z ^ 2) hy'e
      have q4 := Finset.sum_erase_add (univ.erase y) (fun z => d' z ^ 2) hy'e
      have q5 : ∑ z ∈ ((univ : Finset β).erase y).erase y', d' z ^ 2 =
          ∑ z ∈ ((univ : Finset β).erase y).erase y', d z ^ 2 := by
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
        rw [eo z hz.2 hz.1]
      have q6 : d y ^ 2 + d y' ^ 2 + 1 ≤ d' y ^ 2 + d' y' ^ 2 := by
        have r1 : d y' = d' y + a2 := by omega
        have r2 : d' y' = d' y + a1 + a2 := by omega
        rw [r1, r2, e3]
        nlinarith [Nat.mul_pos a1p a2p]
      omega
    have hn' : Fintype.card β * (Fintype.card α)^2 < (∑ z, d' z ^ 2) + n := by
      change _ < (∑ z, d z ^ 2) + (n+1) at hn
      omega
    rcases hcase with hcase | ⟨t, ht, good⟩
    · exact compress B y y' hne (ih B' hm' hn' (.inl hcase))
    by_cases good' : ∀ v, t ≤ ∑ z ∈ B' v, nn B' z
    · exact compress B y y' hne (ih B' hm' hn' (.inr ⟨t, ht, good'⟩))
    -- the compression is overfull at `v`
    push Not at good'
    obtain ⟨v, hv⟩ := good'
    have n1 := nn_add B y
    have n2 := nn_add B y'
    have n3 := nn_add B' y
    have n4 := nn_add B' y'
    change _ + d y = _ at n1
    change _ + d y' = _ at n2
    change _ + d' y = _ at n3
    change _ + d' y' = _ at n4
    have no : ∀ z, z ≠ y → z ≠ y' → nn B' z = nn B z := by
      intro z a b
      have q1 := nn_add B z
      have q2 := nn_add B' z
      change _ + d z = _ at q1
      change _ + d' z = _ at q2
      rw [eo z a b] at q2; omega
    have gv := good v
    by_cases c1 : y ∈ B v <;> by_cases c2 : y' ∈ B v
    · -- both
      exfalso
      rw [S2 v (by tauto)] at hv
      have c2' : y' ∈ (B v).erase y := Finset.mem_erase.2 ⟨hne.symm, c2⟩
      have q1 := Finset.sum_erase_add (B v) (nn B) c1
      have q2 := Finset.sum_erase_add (B v) (nn B') c1
      have q3 := Finset.sum_erase_add _ (nn B) c2'
      have q4 := Finset.sum_erase_add _ (nn B') c2'
      have q5 : ∑ z ∈ ((B v).erase y).erase y', nn B' z = ∑ z ∈ ((B v).erase y).erase y', nn B z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [Finset.mem_erase] at hz
        exact no z hz.2.1 hz.1
      omega
    · -- `y ∈ B v`, `y' ∉ B v`
      have c3 : y' ∉ (B v).erase y := fun q => c2 (Finset.mem_of_mem_erase q)
      rw [S1 v c1 c2, Finset.sum_insert c3] at hv
      have q1 := Finset.sum_erase_add (B v) (nn B) c1
      have q5 : ∑ z ∈ (B v).erase y, nn B' z = ∑ z ∈ (B v).erase y, nn B z := by
        refine Finset.sum_congr rfl fun z hz => no z (Finset.ne_of_mem_erase hz) fun e => c3 (e ▸ hz)
      refine key B m t hm ht hΓ v y' y c1 c2 gv ?_ (fun x _ => good x)
      change _ ≤ t + a2
      omega
    · have c3 : y ∉ (B v).erase y' := fun q => c1 (Finset.mem_of_mem_erase q)
      rw [S2 v (by tauto)] at hv
      have q1 := Finset.sum_erase_add (B v) (nn B) c2
      have q2 := Finset.sum_erase_add (B v) (nn B') c2
      have q5 : ∑ z ∈ (B v).erase y', nn B' z = ∑ z ∈ (B v).erase y', nn B z := by
        refine Finset.sum_congr rfl fun z hz => no z (fun e => c3 (e ▸ hz)) (Finset.ne_of_mem_erase hz)
      refine key B m t hm ht hΓ v y y' c2 c1 gv ?_ (fun x _ => good x)
      change _ ≤ t + a1
      omega
    · exfalso
      rw [S2 v (by tauto)] at hv
      have q5 : ∑ z ∈ B v, nn B' z = ∑ z ∈ B v, nn B z := by
        refine Finset.sum_congr rfl fun z hz => no z (fun e => c1 (e ▸ hz)) (fun e => c2 (e ▸ hz))
      omega
end
end Splc

namespace Splc
open OMA.S_arxiv_2303_05723_c2

theorem overfull_not_one (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : IsNeighborhoodOverfull G) : ¬ IsClassOne G := by
  classical
  rintro ⟨c, hc, hp⟩
  obtain ⟨v, hv, ho⟩ := h
  set Δ := G.maxDegree
  let N : Finset V := insert v (G.neighborFinset v)
  have hN : N.card = Δ + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hv]
  let T : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ x ∈ e, x = v ∨ G.Adj v x
  have hT : Set.ncard {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, x = v ∨ G.Adj v x} = T.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e; simp [T]
  rw [hT] at ho
  have hm : ∀ e ∈ T, c e ∈ range Δ := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have : G.Adj a b := by simpa using (Finset.mem_filter.1 he).1
      exact Finset.mem_range.2 (hc a b this)
  have hcl : ∀ i ∈ range Δ, (T.filter fun e => c e = i).card ≤ (Δ + 1) / 2 := by
    intro i _
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : ((T.filter fun e => c e = i).biUnion fun e => e.toFinset).card =
        ∑ e ∈ T.filter fun e => c e = i, e.toFinset.card := by
      refine Finset.card_biUnion ?_
      intro e he e' he' ne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      rw [Sym2.mem_toFinset] at hx hx'
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hx
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hx'
      have he := Finset.mem_filter.1 he
      have he' := Finset.mem_filter.1 he'
      have p : G.Adj x a := by simpa using (Finset.mem_filter.1 he.1).1
      have q : G.Adj x b := by simpa using (Finset.mem_filter.1 he'.1).1
      exact hp x a b p q (fun e => ne (by rw [e])) (he.2.trans he'.2.symm)
    have h2 : ∑ e ∈ T.filter (fun e => c e = i), e.toFinset.card = (T.filter fun e => c e = i).card * 2 := by
      rw [Finset.sum_const_nat]
      intro e he
      refine Sym2.card_toFinset_of_not_isDiag e ?_
      exact G.not_isDiag_of_mem_edgeSet (by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1)
    rw [← h2, ← h1, ← hN]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.1 hx
    rw [Sym2.mem_toFinset] at hx
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2 x hx
    simpa [N] using this
  have := Finset.card_eq_sum_card_fiberwise hm
  have h3 := Finset.sum_le_sum hcl
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
  omega

theorem not_overfull_one (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hs : IsSplit G) (hno : ¬ IsNeighborhoodOverfull G) : IsClassOne G := by
  classical
  obtain ⟨K, hK, hI⟩ := hs
  set Δ := G.maxDegree with hΔ
  rcases Nat.eq_zero_or_pos Δ with h0 | hpos
  · refine ⟨fun _ => 0, ?_, ?_⟩ <;> intro u v
    · intro h
      have := G.degree_le_maxDegree u
      have := (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
      omega
    · intro w h
      have := G.degree_le_maxDegree u
      have := (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
      omega
  let α := {x // x ∈ K}
  let β := {y // y ∉ K} ⊕ (α × Fin Δ)
  let k := Fintype.card α
  have hkK : (univ.filter fun x => x ∈ K).card = k := (Fintype.card_subtype _).symm
  have hk : 0 < k := by
    have : ∃ u, 0 < G.degree u := by
      by_contra h
      push Not at h
      have := G.maxDegree_le_of_forall_degree_le 0 h
      omega
    obtain ⟨u, hu⟩ := this
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).1 hu
    refine Fintype.card_pos_iff.2 ?_
    by_cases h1 : u ∈ K
    · exact ⟨⟨u, h1⟩⟩
    · by_cases h2 : w ∈ K
      · exact ⟨⟨w, h2⟩⟩
      · exact (hI u h1 w h2 hw).elim
  let s : α → Finset {y // y ∉ K} := fun x => univ.filter fun y => G.Adj x.1 y.1
  have hdeg : ∀ x : α, G.degree x.1 + 1 = k + (s x).card := by
    intro x
    have e : G.neighborFinset x.1 = ((univ.filter fun z => z ∈ K).erase x.1) ∪ (s x).map (Function.Embedding.subtype _) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.subtype_apply, s, Subtype.exists,
        exists_and_left, exists_prop, exists_eq_right_right]
      constructor
      · intro h
        by_cases hz : z ∈ K
        · exact .inl ⟨h.ne', hz⟩
        · exact .inr ⟨h, hz⟩
      · rintro (h | h)
        · exact hK x.2 h.2 h.1.symm
        · exact h.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, e, Finset.card_union_of_disjoint, Finset.card_map]
    · have := Finset.card_erase_add_one (s := univ.filter fun z => z ∈ K) (a := x.1) (by simp [x.2])
      omega
    · rw [Finset.disjoint_left]
      intro z h h'
      obtain ⟨z', _, rfl⟩ := Finset.mem_map.1 h'
      have := Finset.mem_of_mem_erase h
      exact z'.2 (by simpa using this)
  have hdle : ∀ x : α, k + (s x).card ≤ Δ + 1 := fun x => by
    rw [← hdeg]; exact Nat.succ_le_succ (G.degree_le_maxDegree _)
  obtain ⟨x0⟩ := Fintype.card_pos_iff.1 hk
  obtain ⟨m, hm⟩ : ∃ m, Δ + 1 = k + m := ⟨Δ + 1 - k, by have := hdle x0; omega⟩
  let B : α → Finset β := fun x => (s x).disjSum
    ((univ : Finset (Fin Δ)).filter (fun i => i.1 < m - (s x).card) |>.map ⟨fun i => (x, i), fun i j h => by simpa using h⟩)
  have mBl : ∀ (x : α) (y : {y // y ∉ K}), (Sum.inl y : β) ∈ B x ↔ G.Adj x.1 y.1 := fun x y =>
    Finset.inl_mem_disjSum.trans (by simp [s])
  have mBr : ∀ (x a : α) (i : Fin Δ), (Sum.inr (a, i) : β) ∈ B x ↔ a = x ∧ i.1 < m - (s x).card := fun x a i =>
    Finset.inr_mem_disjSum.trans (by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j, h1, h2⟩
        have h2 : (x, j) = (a, i) := h2
        rw [Prod.mk.injEq] at h2
        exact ⟨h2.1.symm, h2.2 ▸ (Finset.mem_filter.1 h1).2⟩
      · rintro ⟨rfl, h⟩
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)
  have hBm : ∀ x, (B x).card = m := by
    intro x
    have := hdle x
    rw [Finset.card_disjSum, Finset.card_map]
    have : ((univ : Finset (Fin Δ)).filter (fun i => i.1 < m - (s x).card)).card = m - (s x).card := by
      rw [Fin.card_filter_val_lt]; omega
    omega
  have : Nonempty (Fin Δ) := ⟨⟨0, hpos⟩⟩
  have mm : m * m % 2 = m % 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.mul_mod, h]
  have hcol : Col B (Fin Δ) := by
    refine main_col (Γ := Fin Δ) m hk (by rw [Fintype.card_fin]; exact hm) _ B hBm
      (Nat.lt_add_left _ (Nat.lt_succ_self _)) ?_
    by_cases c1 : (k + m) % 2 = 0
    · exact .inl (.inl c1)
    by_cases c2 : k + 2 * m ≤ m * m + 1
    · exact .inl (.inr c2)
    right
    refine ⟨(k + 2 * m - (m * m + 1)) / 2, by change k + 2 * m = _; omega, ?_⟩
    intro v
    by_contra hlt
    push Not at hlt
    by_cases hsv : (s v).card = m
    · -- no pendant
      have hBv : B v = (s v).disjSum ∅ := by
        simp [B, hsv]
      have hsum : ∑ z ∈ B v, nn B z = ∑ y ∈ s v, nn B (.inl y) := by
        rw [hBv, Finset.sum_disjSum]; simp
      have hdv : G.degree v.1 = Δ := by have := hdeg v; omega
      apply hno
      refine ⟨v.1, hdv, ?_⟩
      let T1 : Finset (Sym2 V) := (univ.filter fun x => x ∈ K).offDiag.image Sym2.mk.uncurry
      let T2 : Finset (Sym2 V) := ((s v).sigma fun y => univ.filter fun x : α => G.Adj x.1 y.1).image
        fun p => s(p.2.1, p.1.1)
      have t1 : T1.card = k.choose 2 := by
        rw [← hkK]; exact Sym2.card_image_offDiag _
      have t2 : T2.card = ∑ y ∈ s v, (univ.filter fun x : α => G.Adj x.1 y.1).card := by
        rw [Finset.card_image_of_injOn, Finset.card_sigma]
        rintro ⟨y, x⟩ _ ⟨y', x'⟩ _ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have a := Subtype.ext h1
          have b := Subtype.ext h2
          dsimp only at a b
          subst a; subst b; rfl
        · exact (y'.2 (h1 ▸ x.2)).elim
      have t3 : ∀ y : {y // y ∉ K}, nn B (.inl y) + (univ.filter fun x : α => G.Adj x.1 y.1).card = k := by
        intro y
        have := nn_add B (.inl y)
        have e : (univ.filter fun x => (Sum.inl y : β) ∈ B x) = univ.filter fun x : α => G.Adj x.1 y.1 :=
          Finset.filter_congr fun x _ => mBl x y
        rw [e] at this
        exact this
      have t4 : ∑ y ∈ s v, nn B (.inl y) + T2.card = m * k := by
        rw [t2, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun y _ => t3 y), Finset.sum_const, hsv, smul_eq_mul]
      have t5 : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨⟨y, x⟩, _, rfl⟩ := Finset.mem_image.1 h2
        obtain ⟨⟨a, b⟩, h3, h4⟩ := Finset.mem_image.1 h1
        simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h3
        have h4 : s(a, b) = s(x.1, y.1) := h4
        rw [Sym2.eq_iff] at h4
        rcases h4 with ⟨_, h⟩ | ⟨h, _⟩
        · exact y.2 (h ▸ h3.2.1)
        · exact y.2 (h ▸ h3.1)
      have t6 : (T1 ∪ T2).card ≤ Set.ncard {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, x = v.1 ∨ G.Adj v.1 x} := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        have kk : ∀ x ∈ K, x = v.1 ∨ G.Adj v.1 x := by
          intro x hx
          by_cases h : x = v.1
          · exact .inl h
          · exact .inr (hK v.2 hx (Ne.symm h))
        intro e he
        rcases Finset.mem_union.1 (Finset.mem_coe.1 he) with h | h
        · obtain ⟨⟨a, b⟩, h3, rfl⟩ := Finset.mem_image.1 h
          simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h3
          refine ⟨hK h3.1 h3.2.1 h3.2.2, ?_⟩
          intro x hx
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact kk _ h3.1
          · exact kk _ h3.2.1
        · obtain ⟨⟨y, z⟩, h3, rfl⟩ := Finset.mem_image.1 h
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, s] at h3
          refine ⟨h3.2, ?_⟩
          intro x hx
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact kk _ z.2
          · exact .inr h3.1
      rw [Finset.card_union_of_disjoint t5, t1] at t6
      refine lt_of_lt_of_le ?_ t6
      rw [hsum] at hlt
      have t7 : k.choose 2 * 2 + k = k * k := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd]
        obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel]; ring
      obtain ⟨r, hr⟩ : ∃ r, Δ = 2 * r := ⟨Δ / 2, by omega⟩
      have t8 : (Δ + 1) / 2 = r := by omega
      change Δ * ((Δ + 1) / 2) < _
      rw [t8]
      have t9 : 2 * (∑ y ∈ s v, nn B (.inl y)) + (m * m + 1) < k + 2 * m := by omega
      have t10 : (2 * r + 1) * (2 * r + 1) = (k + m) * (k + m) := by rw [← hm, hr]
      rw [hr]
      have t11 : 2 * r + 1 = k + m := by omega
      nlinarith
    · -- a pendant vertex
      have hle := hdle v
      have hp : (Sum.inr (v, ⟨0, hpos⟩) : β) ∈ B v :=
        (mBr _ _ _).2 ⟨rfl, by dsimp only; omega⟩
      have h1 := Finset.single_le_sum (f := nn B) (fun _ _ => Nat.zero_le _) hp
      have h2 := nn_add B (.inr (v, ⟨0, hpos⟩))
      have h3 : (univ.filter fun x => (Sum.inr (v, ⟨0, hpos⟩) : β) ∈ B x).card ≤ 1 := by
        rw [Finset.card_le_one]
        have : ∀ a, (Sum.inr (v, ⟨0, hpos⟩) : β) ∈ B a → a = v := by
          intro a ha
          exact ((mBr _ _ _).1 ha).1.symm
        intro a ha b hb
        rw [this a (Finset.mem_filter.1 ha).2, this b (Finset.mem_filter.1 hb).2]
      change _ = k at h2
      have h4 : 2 * k + (m * m + 1) < k + 2 * m + 2 := by omega
      have h5 : m = 1 ∧ k = 1 := by
        have : m ≤ 2 := by nlinarith
        interval_cases m <;> omega
      omega
  obtain ⟨f, g, g1, g2, g3, g4, g5⟩ := hcol
  have mB : ∀ (x : α) (y : {y // y ∉ K}), G.Adj x.1 y.1 → (Sum.inl y : β) ∈ B x := by
    intro x y h; exact (mBl x y).2 h
  let F : V → V → ℕ := fun u w =>
    if hu : u ∈ K then (if hw : w ∈ K then (f ⟨u, hu⟩ ⟨w, hw⟩).1 else (g ⟨u, hu⟩ (.inl ⟨w, hw⟩)).1)
    else (if hw : w ∈ K then (g ⟨w, hw⟩ (.inl ⟨u, hu⟩)).1 else 0)
  have Fs : ∀ u w, F u w = F w u := by
    intro u w
    by_cases hu : u ∈ K <;> by_cases hw : w ∈ K <;> simp only [F, hu, hw, dif_pos, dif_neg, not_false_eq_true]
    rw [g1]
  refine ⟨Sym2.lift ⟨F, Fs⟩, ?_, ?_⟩
  · intro u w _
    show F u w < Δ
    by_cases hu : u ∈ K <;> by_cases hw : w ∈ K <;> simp only [F, hu, hw, dif_pos, dif_neg, not_false_eq_true]
    · exact Fin.is_lt _
    · exact Fin.is_lt _
    · exact Fin.is_lt _
    · exact hpos
  · intro u v w huv huw n
    show F u v ≠ F u w
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> by_cases hw : w ∈ K <;>
      simp only [F, hu, hv, hw, dif_pos, dif_neg, not_false_eq_true] <;> intro q
    · have := g2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ (fun e => huv.ne (congrArg Subtype.val e).symm)
        (fun e => huw.ne (congrArg Subtype.val e).symm) (Fin.ext q)
      exact n (congrArg Subtype.val this)
    · exact g3 ⟨u, hu⟩ ⟨v, hv⟩ (.inl ⟨w, hw⟩) (fun e => huv.ne (congrArg Subtype.val e).symm)
        (mB _ _ huw) (Fin.ext q)
    · exact g3 ⟨u, hu⟩ ⟨w, hw⟩ (.inl ⟨v, hv⟩) (fun e => huw.ne (congrArg Subtype.val e).symm)
        (mB _ _ huv) (Fin.ext q.symm)
    · have := g4 ⟨u, hu⟩ _ _ (mB ⟨u, hu⟩ ⟨v, hv⟩ huv) (mB ⟨u, hu⟩ ⟨w, hw⟩ huw) (Fin.ext q)
      exact n (congrArg Subtype.val (Sum.inl.inj this))
    · have := g5 _ _ _ (mB ⟨v, hv⟩ ⟨u, hu⟩ huv.symm) (mB ⟨w, hw⟩ ⟨u, hu⟩ huw.symm) (Fin.ext q)
      exact n (congrArg Subtype.val this)
    · exact hI u hu w hw huw
    · exact hI u hu v hv huv
    · exact hI u hu v hv huv
end Splc

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723_c2.main := by
  intro V _ G _ hs
  exact ⟨fun h => by_contra fun hn => h (Splc.not_overfull_one V G hs hn), Splc.overfull_not_one V G⟩
