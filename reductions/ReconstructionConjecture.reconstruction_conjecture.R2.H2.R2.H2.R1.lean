import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2
import Mathlib

-- Credit: @JJYYY-JJY

/-
Degree profiles at an anchor of order n-2.

For a vertex outside {u,v}, write its degree as d+p+q, where d is
the degree inside the anchor, p records adjacency to u and q records
adjacency to v. Uniqueness of the anchor aligns the two deleted cards.
A possible partner then replaces p(x) by p(t x) for an automorphism t
of the anchor, without changing q. The endpoint contributions can
be retained in the sums since t fixes both endpoints.

Summing the mixed second difference of max(z,k+1) recovers the number
of common neighbors at every core degree k. Among all alignments take
one losing the fewest neighbors of u. A loss can only be paired with a
gain at the same degree on the same side of the second attachment set.
Interchangeability of these two vertices would improve the alignment.

The theorems reconstruct_of_slice_swaps and reconstruct_of_profile
are sufficient reconstruction criteria for any order. They cover
homogeneous anchors, including the two-vertex-cover family below.
The residuals involve a single graph and an explicit rearrangement of one attachment
set. The two cases separate changes on one side of the second attachment
set from simultaneous changes on both sides.

The underlying anchor idea is from Farhadian (arXiv:1704.01454).
The extension and alignment tools come from the merged R2 reductions.
-/

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2

namespace AnchorProfiles
variable {V W : Type} [Fintype V] [Fintype W]

/-- A mixed second difference selects the joint contribution of the
two attachments at a prescribed degree. -/
lemma mixed_difference (d k p q : ℤ) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) :
    max (d+p+q) (k+1) + max d (k+1) =
      max (d+p) (k+1) + max (d+q) (k+1) +
      (if d=k ∧ p=1 ∧ q=1 then 1 else 0) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> split <;> omega

lemma weighted_overlap (d : V → ℤ) (P Q : V → Prop) (k : ℤ) :
    let p := fun x => if P x then (1:ℤ) else 0
    let q := fun x => if Q x then (1:ℤ) else 0
    (∑ x, max (d x + p x + q x) (k+1)) + (∑ x, max (d x) (k+1)) =
      (∑ x, max (d x+p x) (k+1)) + (∑ x, max (d x+q x) (k+1)) +
      ((univ.filter (fun x => d x=k ∧ P x ∧ Q x)).card : ℤ) := by
  intro p q
  rw [← sum_boole (R := ℤ),← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hp : p x = 0 ∨ p x = 1 := by unfold p; split <;> simp
  have hq : q x = 0 ∨ q x = 1 := by unfold q; split <;> simp
  simpa [p,q] using mixed_difference (d x) k (p x) (q x) hp hq

/-- If t preserves the core degrees, and one attachment set P
moves by t without changing the full degree histogram, then the
intersection size with Q is unchanged at every core degree. -/
lemma overlap (d : V → ℤ) (P Q : V → Prop) (t : Equiv.Perm V)
    (pres : ∀ x, d (t x) = d x)
    (full : ∀ k : ℤ,
      (∑ x, max (d x + (if P x then 1 else 0) + (if Q x then 1 else 0)) (k+1)) =
      ∑ x, max (d x + (if P (t x) then 1 else 0) + (if Q x then 1 else 0)) (k+1))
    (k : ℤ) :
    (univ.filter (fun x => d x = k ∧ P x ∧ Q x)).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ Q x)).card := by
  have hm : (∑ x, max (d x + (if P (t x) then 1 else 0)) (k+1)) =
      ∑ x, max (d x + (if P x then 1 else 0)) (k+1) := by
    simpa only [pres] using Equiv.sum_comp t
      (fun x => max (d x + (if P x then (1:ℤ) else 0)) (k+1))
  have e := weighted_overlap d P Q k
  have f := weighted_overlap d (fun x => P (t x)) Q k
  dsimp only at e f
  rw [full k] at e
  rw [hm] at f
  omega

/-- The complementary overlap follows by subtracting the joint
overlap from the whole moved fiber. -/
lemma slice_balance (d : V → ℤ) (P Q : V → Prop) (t : Equiv.Perm V)
    (pres : ∀ x, d (t x) = d x)
    (joint : ∀ k : ℤ, (univ.filter (fun x => d x = k ∧ P x ∧ Q x)).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ Q x)).card)
    (k : ℤ) (b : Prop) :
    (univ.filter (fun x => d x = k ∧ P x ∧ (Q x ↔ b))).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ (Q x ↔ b))).card := by
  by_cases hb : b
  · simpa only [hb,iff_true] using joint k
  have all : (univ.filter (fun x => d x = k ∧ P (t x))).card =
      (univ.filter (fun x => d x = k ∧ P x)).card := by
    rw [← Fintype.card_subtype,← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv t fun x => by rw [pres])
  have first := card_filter_add_card_filter_not (s := univ.filter (fun x => d x = k ∧ P x)) Q
  have second := card_filter_add_card_filter_not
    (s := univ.filter (fun x => d x = k ∧ P (t x))) Q
  simp only [filter_filter,and_assoc] at first second
  simp only [hb,iff_false]
  have e := joint k
  omega

/-- Comparing a full degree and a transported degree through a
deleted-vertex card leaves just the possible missing incidence. -/
lemma degree_transport (G : SimpleGraph V) (H : SimpleGraph W) (f : V ≃ W) (u : V)
    (off : ∀ x y, x ≠ u → y ≠ u → (H.Adj (f x) (f y) ↔ G.Adj x y))
    (center : H.degree (f u) = G.degree u) (x : V) :
    (H.degree (f x) : ℤ) + (if G.Adj u x then 1 else 0) =
      (G.degree x : ℤ) + (if H.Adj (f u) (f x) then 1 else 0) := by
  by_cases hx : x = u
  · subst x; simp [center]
  let e : ({u}ᶜ : Set V) ≃ ({f u}ᶜ : Set W) :=
    Equiv.subtypeEquiv f (by intro y; simp)
  let φ : G.induce {u}ᶜ ≃g H.induce {f u}ᶜ :=
    ⟨e,fun {a b} => off a b a.property b.property⟩
  let z : ({u}ᶜ : Set V) := ⟨x,hx⟩
  have hg := induce_degree G u z
  have hh := induce_degree H (f u) (φ z)
  have hφ := iso_degree φ z
  change (G.induce {u}ᶜ).degree z + (if G.Adj x u then 1 else 0) = G.degree x at hg
  change (H.induce {f u}ᶜ).degree (φ z) + (if H.Adj (f x) (f u) then 1 else 0) =
    H.degree (f x) at hh
  have h' : (G.induce {u}ᶜ).degree z + (if H.Adj (f x) (f u) then 1 else 0) =
      H.degree (f x) :=
    (congrArg (· + (if H.Adj (f x) (f u) then 1 else 0)) hφ.symm).trans hh
  rw [G.adj_comm,H.adj_comm]
  split_ifs at hg h' ⊢ <;> omega

/-- Two aligned cards recover the attachment intersections at each
degree of the common core. Since both ends are fixed, the degree
formula may be used on the entire vertex type. -/
lemma aligned_profile (G : SimpleGraph V) (H : SimpleGraph W)
    (σ f g : V ≃ W) (u v : V) (t : Equiv.Perm V)
    (dg : ∀ x, H.degree (σ x) = G.degree x)
    (fu : f u = σ u) (gv : g v = σ v) (tu : t u = u) (tv : t v = v)
    (gt : ∀ x, g (t x) = f x)
    (offu : ∀ x y, x ≠ u → y ≠ u → (H.Adj (f x) (f y) ↔ G.Adj x y))
    (offv : ∀ x y, x ≠ v → y ≠ v → (H.Adj (g x) (g y) ↔ G.Adj x y))
    (ne : u ≠ v) :
    let d := fun x => (G.degree x : ℤ) - (if G.Adj u x then 1 else 0)
      - (if G.Adj v x then 1 else 0)
    (∀ x, d (t x) = d x) ∧
    ∀ k : ℤ, (univ.filter (fun x => d x = k ∧ G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x => d x = k ∧ G.Adj u (t x) ∧ G.Adj v x)).card := by
  intro d
  have gu : g u = f u := by simpa only [tu] using gt u
  have fv : f v = g v := by simpa only [tv] using (gt v).symm
  have at_edge : H.Adj (f u) (f v) ↔ G.Adj u v := by
    have h := degree_transport G H f u offu (by rw [fu,dg]) v
    rw [fv,gv,dg] at h
    rw [fv,gv]
    split_ifs at h <;> first | tauto | omega
  have moved (x : V) : H.Adj (f u) (f x) ↔ G.Adj u (t x) := by
    by_cases hx : x = v
    · subst x;rw [tv];exact at_edge
    rw [← gt x,← gu]
    exact offv u (t x) ne (fun h => hx (t.injective (h.trans tv.symm)))
  have fixed (x : V) : H.Adj (g v) (g (t x)) ↔ G.Adj v x := by
    rw [gt,← fv]
    by_cases hx : x = u
    · subst x;rw [H.adj_comm,G.adj_comm];exact at_edge
    exact offu v x ne.symm hx
  have df (x : V) : (H.degree (f x) : ℤ) =
      d x + (if G.Adj u (t x) then 1 else 0) + (if G.Adj v x then 1 else 0) := by
    have h := degree_transport G H f u offu (by rw [fu,dg]) x
    rw [moved] at h
    unfold d
    omega
  have core (x : V) : d (t x) = d x := by
    have h := degree_transport G H g v offv (by rw [gv,dg]) (t x)
    rw [fixed,gt,df] at h
    unfold d at h ⊢
    omega
  refine ⟨core,overlap d (G.Adj u) (G.Adj v) t core ?_⟩
  intro k
  have orig (x : V) : d x + (if G.Adj u x then 1 else 0) +
      (if G.Adj v x then 1 else 0) = (H.degree (σ x) : ℤ) := by
    rw [dg]
    unfold d
    omega
  simp_rw [orig, ← df]
  exact (Equiv.sum_comp σ (fun w => max (H.degree w : ℤ) (k+1))).trans
    (Equiv.sum_comp f (fun w => max (H.degree w : ℤ) (k+1))).symm

/-- Align the omitted vertices by uniqueness of the anchor. Among all
possible maps of the first card, use one losing the fewest neighbors. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ReconstructionConjecture.reconstruction_conjecture.R2.H2.R2.lean
-- Credit: @kumagi (alignment at the second vertex)
lemma alignment (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (deck : Hypomorphic G H) (u v : V) (ne : u ≠ v)
    (anchor : ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u)) :
    ∃ (f : V ≃ W) (t : Equiv.Perm V),
      t u = u ∧ t v = v ∧
      (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → (G.Adj (t x) (t y) ↔ G.Adj x y)) ∧
      (∀ x y, x ≠ u → y ≠ u → (H.Adj (f x) (f y) ↔ G.Adj x y)) ∧
      (∀ x, H.Adj (f u) (f x) ↔ G.Adj u (t x)) ∧
      (∀ e : Equiv.Perm V, e u = u →
        (∀ x y, x ≠ u → y ≠ u → (G.Adj (e x) (e y) ↔ G.Adj x y)) →
        (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
          (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card) ∧
      let d := fun x => (G.degree x : ℤ) - (if G.Adj u x then 1 else 0)
        - (if G.Adj v x then 1 else 0)
      (∀ x, d (t x) = d x) ∧
      ∀ k : ℤ, (univ.filter (fun x => d x = k ∧ G.Adj u x ∧ G.Adj v x)).card =
        (univ.filter (fun x => d x = k ∧ G.Adj u (t x) ∧ G.Adj v x)).card := by
  obtain ⟨σ,hc⟩ := deck
  obtain ⟨φ⟩ := hc u
  obtain ⟨f₀,fu₀,card₀,_⟩ := extend_card G H σ u φ
  let good (f : V ≃ W) := f u = σ u ∧
    ∀ x y, x ≠ u → y ≠ u → (H.Adj (f x) (f y) ↔ G.Adj x y)
  let cost (f : V ≃ W) := (univ.filter (fun x => G.Adj u x ∧ ¬ H.Adj (f u) (f x))).card
  have init : (univ.filter good).Nonempty := ⟨f₀,mem_filter.mpr ⟨mem_univ _,fu₀,card₀⟩⟩
  obtain ⟨f,hf,best⟩ := exists_min_image _ cost init
  obtain ⟨fu,fcard⟩ := (mem_filter.mp hf).2
  let w := σ.symm (f v)
  have hw : σ w = f v := σ.apply_symm_apply _
  have hwu : w ≠ u := by
    intro he
    rw [he,← fu] at hw
    exact ne (f.injective hw)
  obtain ⟨ψ⟩ := hc w
  obtain ⟨g,gw,gcard,_⟩ := extend_card G H σ w ψ
  let t := f.trans g.symm
  have gt (x : V) : g (t x) = f x := g.apply_symm_apply _
  have tv : t v = w := g.injective ((gt v).trans (gw.trans hw).symm)
  have avoid (x : V) (hx : x ≠ v) : t x ≠ w :=
    fun e => hx (t.injective (e.trans tv.symm))
  have ht : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y) := by
    intro x y hxu hxv hyu hyv
    have hxy := gcard (t x) (t y) (avoid x hxv) (avoid y hyv)
    rw [gt,gt] at hxy
    exact hxy.symm.trans (fcard x y hxu hyu)
  obtain ⟨tu,tv'⟩ := (anchor t ht).resolve_right (fun e => hwu (tv.symm.trans e.2))
  have wv : w = v := tv.symm.trans tv'
  rw [wv] at gw gcard
  have fv : f v = σ v := by rw [← hw,wv]
  have move (x : V) : H.Adj (f u) (f x) ↔ G.Adj u (t x) := by
    by_cases hx : x = v
    · subst x;rw [tv']
      have e := degree_transport G H f u fcard (by rw [fu,deg_hyp hn G H σ hc]) v
      rw [fv,deg_hyp hn G H σ hc] at e
      rw [fv]
      split_ifs at e <;> first | tauto | omega
    · have gu : g u = f u := by simpa only [tu] using gt u
      rw [← gt x,← gu]
      exact gcard u (t x) ne (fun h => hx (t.injective (h.trans tv'.symm)))
  refine ⟨f,t,tu,tv',ht,fcard,move,?_,
    aligned_profile G H σ f g u v t (deg_hyp hn G H σ hc) fu gw tu tv' gt fcard gcard ne⟩
  intro e eu rel
  have g' : good (e.trans f) := by
    refine ⟨by simp [eu,fu],?_⟩
    intro x y hx hy
    have avoid' (z : V) (hz : z ≠ u) : e z ≠ u :=
      fun h => hz (e.injective (h.trans eu.symm))
    exact (fcard _ _ (avoid' x hx) (avoid' y hy)).trans (rel x y hx hy)
  have val := best (e.trans f) (mem_filter.mpr ⟨mem_univ _,g'⟩)
  simp only [cost,Equiv.trans_apply,eu,move] at val
  exact val

/-- A lost attachment is matched by a gained one in the same
core-degree class and on the same side of the other attachment set. -/
lemma partner (d : V → ℤ) (P Q : V → Prop) (t : Equiv.Perm V)
    (pres : ∀ x, d (t x) = d x)
    (joint : ∀ k : ℤ, (univ.filter (fun x => d x = k ∧ P x ∧ Q x)).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ Q x)).card)
    (x : V) (hx : P x) (lx : ¬ P (t x)) :
    ∃ y, ¬ P y ∧ P (t y) ∧ d y = d x ∧ (Q y ↔ Q x) := by
  let A := univ.filter (fun y => d y = d x ∧ P y ∧ (Q y ↔ Q x))
  let B := univ.filter (fun y => d y = d x ∧ P (t y) ∧ (Q y ↔ Q x))
  have ce : A.card = B.card := slice_balance d P Q t pres joint _ _
  have ex : ∃ y ∈ B, y ∉ A := by
    by_contra! sub
    have e := eq_of_subset_of_card_le (show B ⊆ A from sub) ce.le
    have xA : x ∈ A := mem_filter.mpr ⟨mem_univ _,rfl,hx,Iff.rfl⟩
    have xB : x ∈ B := e.symm ▸ xA
    exact lx (mem_filter.mp xB).2.2.1
  obtain ⟨y,yB,yA⟩ := ex
  obtain ⟨dy,ty,qy⟩ := (mem_filter.mp yB).2
  exact ⟨y,fun hy => yA (mem_filter.mpr ⟨mem_univ _,dy,hy,qy⟩),ty,dy,qy⟩

omit [Fintype W] in
lemma lost_neighbor (G : SimpleGraph V) (H : SimpleGraph W)
    (no : ¬ Nonempty (G ≃g H)) (f : V ≃ W) (u : V) (t : Equiv.Perm V)
    (card : ∀ x y, x ≠ u → y ≠ u → (H.Adj (f x) (f y) ↔ G.Adj x y))
    (move : ∀ x, H.Adj (f u) (f x) ↔ G.Adj u (t x)) :
    ∃ x, G.Adj u x ∧ ¬ G.Adj u (t x) := by
  by_contra! keep
  let A := univ.filter (G.Adj u)
  let B := univ.filter (fun z => G.Adj u (t z))
  have equal : A.card = B.card := by
    unfold A B
    rw [← Fintype.card_subtype,← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv t fun _ => Iff.rfl).symm
  have sub : A ⊆ B := fun x hx => mem_filter.mpr ⟨mem_univ _,keep x (mem_filter.mp hx).2⟩
  have eq := eq_of_subset_of_card_le sub equal.ge
  have ok (x : V) : H.Adj (f u) (f x) ↔ G.Adj u x := by
    rw [move]
    have m : x ∈ B ↔ x ∈ A := by rw [eq]
    simpa [A,B] using m
  apply no
  refine ⟨⟨f,?_⟩⟩
  intro x y
  by_cases xu : x = u
  · subst x;exact ok _
  by_cases yu : y = u
  · subst y;exact (H.adj_comm _ _).trans ((ok _).trans (G.adj_comm _ _))
  exact card x y xu yu

lemma swap_decreases (P : V → Prop) (t : Equiv.Perm V) (x y : V)
    (px : P x) (tx : ¬ P (t x)) (py : ¬ P y) (ty : P (t y)) :
    (univ.filter (fun w => P w ∧ ¬ P (t (Equiv.swap x y w)))).card <
      (univ.filter (fun w => P w ∧ ¬ P (t w))).card := by
  apply card_lt_card
  constructor
  · intro w hw
    obtain ⟨p,h⟩ := (mem_filter.mp hw).2
    have nx : w ≠ x := by rintro rfl; exact h (by simpa only [Equiv.swap_apply_left] using ty)
    have ny : w ≠ y := fun e => py (e ▸ p)
    rw [Equiv.swap_apply_of_ne_of_ne nx ny] at h
    exact mem_filter.mpr ⟨mem_univ _,p,h⟩
  · intro sub
    have bad := sub (mem_filter.mpr ⟨mem_univ x,px,tx⟩)
    exact (mem_filter.mp bad).2.2 (by simpa only [Equiv.swap_apply_left] using ty)

/-- A minimum alignment rules out any interchangeable lost/gained
pair. The two vertices have equal core degree and equal adjacency
to the second omitted vertex. -/
lemma obstruction (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (deck : Hypomorphic G H) (u v : V) (ne : u ≠ v)
    (anchor : ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u))
    (no : ¬ Nonempty (G ≃g H)) :
    ∃ (f : V ≃ W) (t : Equiv.Perm V), t u = u ∧ t v = v ∧
      (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) ∧
      (∀ i j, i ≠ u → j ≠ u → (H.Adj (f i) (f j) ↔ G.Adj i j)) ∧
      (∀ x, H.Adj (f u) (f x) ↔ G.Adj u (t x)) ∧
      (∀ e : Equiv.Perm V, e u = u →
        (∀ x y, x ≠ u → y ≠ u → (G.Adj (e x) (e y) ↔ G.Adj x y)) →
        (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
          (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card) ∧
      let d := fun x => (G.degree x : ℤ) - (if G.Adj u x then 1 else 0)
        - (if G.Adj v x then 1 else 0)
      (∀ x, d (t x) = d x) ∧
      (∀ k : ℤ, (univ.filter (fun x => d x = k ∧ G.Adj u x ∧ G.Adj v x)).card =
        (univ.filter (fun x => d x = k ∧ G.Adj u (t x) ∧ G.Adj v x)).card) ∧
      (∃ x, G.Adj u x ∧ ¬ G.Adj u (t x)) ∧
      ∀ x, G.Adj u x → ¬ G.Adj u (t x) →
        ∃ y, ¬ G.Adj u y ∧ G.Adj u (t y) ∧ d y = d x ∧ (G.Adj v y ↔ G.Adj v x) ∧
          ¬ (∀ i j, i ≠ u → j ≠ u →
            (G.Adj (Equiv.swap x y i) (Equiv.swap x y j) ↔ G.Adj i j)) := by
  obtain ⟨f,t,tu,tv,ht,off,move,best,pres,joint⟩ := alignment hn G H deck u v ne anchor
  refine ⟨f,t,tu,tv,ht,off,move,best,pres,joint,lost_neighbor G H no f u t off move,?_⟩
  intro x px lx
  obtain ⟨y,py,ty,de,side⟩ := partner _ (G.Adj u) (G.Adj v) t pres joint x px lx
  have uy : u ≠ y := fun e => ty.ne (tu.symm.trans (congrArg t e))
  refine ⟨y,py,ty,de,side,?_⟩
  intro autom
  have h := best (Equiv.swap x y) (Equiv.swap_apply_of_ne_of_ne px.ne uy) autom
  exact (not_lt_of_ge h) (swap_decreases (G.Adj u) t x y px lx py ty)

/-- Sufficient condition at one anchor. Transpositions are needed only
within a core-degree class and only on the same side of v's shadow.
It suffices, for example, that u has constant adjacency within each
core-degree class on each side of the second attachment set. -/
theorem reconstruct_of_slice_swaps (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (deck : Hypomorphic G H)
    (u v : V) (ne : u ≠ v)
    (anchor : ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u))
    (swap : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      G.Adj u x → ¬ G.Adj u y → (G.Adj v y ↔ G.Adj v x) →
      G.degree x = G.degree y + 1 →
      ∀ i j, i ≠ u → j ≠ u →
        (G.Adj (Equiv.swap x y i) (Equiv.swap x y j) ↔ G.Adj i j)) :
    Nonempty (G ≃g H) := by
  by_contra no
  obtain ⟨_,t,tu,tv,_,_,_,_,_,_,⟨x,px,lx⟩,h⟩ := obstruction hn G H deck u v ne anchor no
  obtain ⟨y,py,ty,de,side,bad⟩ := h x px lx
  have xv : x ≠ v := by
    rintro rfl
    exact lx (tv.symm ▸ px)
  have yu : y ≠ u := fun e => ty.ne (tu.symm.trans (congrArg t e.symm))
  have yv : y ≠ v := by
    rintro rfl
    exact py (tv ▸ ty)
  apply bad
  apply swap x y px.ne.symm xv yu yv px py side
  simp only [if_pos px,if_neg py,side] at de
  omega

/-- Only shadow placements that preserve every degree-indexed overlap
can occur. If each such placement can be corrected by an automorphism
of the first card, one anchor suffices for reconstruction. -/
theorem reconstruct_of_profile (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (deck : Hypomorphic G H)
    (u v : V) (ne : u ≠ v)
    (anchor : ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u))
    (correct : ∀ t : Equiv.Perm V, t u = u → t v = v →
      (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      let d := fun x => (G.degree x : ℤ) - (if G.Adj u x then 1 else 0)
        - (if G.Adj v x then 1 else 0)
      (∀ k : ℤ, (univ.filter (fun x => d x = k ∧ G.Adj u x ∧ G.Adj v x)).card =
        (univ.filter (fun x => d x = k ∧ G.Adj u (t x) ∧ G.Adj v x)).card) →
      ∃ e : Equiv.Perm V, e u = u ∧
        (∀ x y, x ≠ u → y ≠ u → (G.Adj (e x) (e y) ↔ G.Adj x y)) ∧
        ∀ x, G.Adj u x ↔ G.Adj u (t (e x))) :
    Nonempty (G ≃g H) := by
  by_contra no
  obtain ⟨_,t,tu,tv,ht,_,_,best,_,joint,⟨x,px,lx⟩,_⟩ :=
    obstruction hn G H deck u v ne anchor no
  obtain ⟨e,eu,he,fit⟩ := correct t tu tv ht joint
  have h := best e eu he
  have pos : 0 < (univ.filter (fun y => G.Adj u y ∧ ¬ G.Adj u (t y))).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,px,lx⟩⟩
  obtain ⟨z,hz⟩ := card_pos.mp (pos.trans_le h)
  exact (mem_filter.mp hz).2.2 ((fit z).mp (mem_filter.mp hz).2.1)

omit [Fintype V] [Fintype W] in
lemma switch_iso (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (t : Equiv.Perm V)
    (f : V ≃ W)
    (off : ∀ x y, x ≠ u → y ≠ u → (H.Adj (f x) (f y) ↔ G.Adj x y))
    (move : ∀ x, H.Adj (f u) (f x) ↔ G.Adj u (t x)) :
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj u (t y)))
    Nonempty (J ≃g H) := by
  intro J
  have row (x : V) : H.Adj (f u) (f x) ↔ J.Adj u x := by
    by_cases hx : x = u
    · subst x; exact iff_of_false H.irrefl J.irrefl
    · simp [J,fromRel_adj,hx,Ne.symm hx,move]
  refine ⟨⟨f,?_⟩⟩
  intro x y
  by_cases hx : x = u
  · subst x;exact row y
  by_cases hy : y = u
  · subst y;exact (H.adj_comm _ _).trans ((row x).trans (J.adj_comm _ _))
  rw [off x y hx hy]
  simp only [J,fromRel_adj,hx,hy]
  have sy := G.adj_comm x y
  have ne := fun h : G.Adj x y => h.ne
  tauto

omit [Fintype V] [Fintype W] in
lemma transport (G : SimpleGraph V) (H : SimpleGraph W) (J : SimpleGraph V)
    (deck : Hypomorphic G H) (iso : J ≃g H) : Hypomorphic G J := by
  obtain ⟨σ,hσ⟩ := deck
  obtain ⟨τ,hτ⟩ := Hypomorphic.of_iso iso.symm
  refine ⟨σ.trans τ,?_⟩
  intro v
  obtain ⟨f⟩ := hσ v
  obtain ⟨g⟩ := hτ (σ v)
  exact ⟨f.trans g⟩

/-- The same balance pairs each gain with a loss on its own side. -/
lemma reverse_partner (d : V → ℤ) (P Q : V → Prop) (t : Equiv.Perm V)
    (pres : ∀ x, d (t x) = d x)
    (joint : ∀ k : ℤ, (univ.filter (fun x => d x = k ∧ P x ∧ Q x)).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ Q x)).card)
    (x : V) (px : ¬ P x) (tx : P (t x)) :
    ∃ y, P y ∧ ¬ P (t y) ∧ (Q y ↔ Q x) := by
  have rev (y : V) : d (t.symm y) = d y := by
    simpa only [Equiv.apply_symm_apply] using (pres (t.symm y)).symm
  obtain ⟨y,hy,hy',_,side⟩ := partner d (fun z => P (t z)) Q t.symm rev
    (fun k => by simpa only [Equiv.apply_symm_apply] using (joint k).symm)
    x tx (by simpa only [Equiv.apply_symm_apply] using px)
  exact ⟨y,by simpa only [Equiv.apply_symm_apply] using hy',hy,side⟩


/-- A homogeneous anchor (a clique or an independent set) needs no
hypothesis about its automorphism group. -/
theorem reconstruct_of_homogeneous_core (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (deck : Hypomorphic G H)
    (u v : V) (ne : u ≠ v)
    (anchor : ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u))
    (r : Prop)
    (uniform : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → x ≠ y → (G.Adj x y ↔ r)) :
    Nonempty (G ≃g H) := by
  apply reconstruct_of_slice_swaps hn G H deck u v ne anchor
  intro x y xu xv yu yv _ _ q _ i j iu ju
  let e := Equiv.swap x y
  have eu : e u = u := Equiv.swap_apply_of_ne_of_ne xu.symm yu.symm
  have ev : e v = v := Equiv.swap_apply_of_ne_of_ne xv.symm yv.symm
  have fix (a : V) : G.Adj v (e a) ↔ G.Adj v a := by
    by_cases ax : a = x
    · subst a;rw [show e x = y from Equiv.swap_apply_left _ _]; exact q
    by_cases ay : a = y
    · subst a;rw [show e y = x from Equiv.swap_apply_right _ _]; exact q.symm
    rw [show e a = a from Equiv.swap_apply_of_ne_of_ne ax ay]
  change G.Adj (e i) (e j) ↔ G.Adj i j
  by_cases iv : i = v
  · subst i;rw [ev];exact fix _
  by_cases jv : j = v
  · subst j;rw [ev,G.adj_comm,G.adj_comm (u := i)];exact fix _
  by_cases ij : i = j
  · subst i; exact iff_of_false G.irrefl G.irrefl
  have away (a : V) (au : a ≠ u) (av : a ≠ v) : e a ≠ u ∧ e a ≠ v :=
    ⟨fun h => au (e.injective (h.trans eu.symm)),fun h => av (e.injective (h.trans ev.symm))⟩
  exact (uniform _ _ (away i iu iv).1 (away i iu iv).2 (away j ju jv).1
    (away j ju jv).2 (e.injective.ne ij)).trans (uniform i j iu iv ju jv ij).symm

/-- A concrete unbounded family. A two-vertex cover whose vertices have
degree at least three is unique, and its complement is an independent
anchor. No connectedness assumption is required. -/
theorem reconstruct_of_two_vertex_cover (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (deck : Hypomorphic G H)
    (u v : V) (ne : u ≠ v) (du : 3 ≤ G.degree u) (dv : 3 ≤ G.degree v)
    (cover : ∀ x y, G.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v) :
    Nonempty (G ≃g H) := by
  refine reconstruct_of_homogeneous_core hn G H deck u v ne ?_ False ?_
  · intro t ht
    have large (a : V) (da : 3 ≤ G.degree a) : t u = a ∨ t v = a := by
      by_contra! h
      have sub : G.neighborFinset a ⊆ ({t u,t v} : Finset V) := by
        intro b hb
        by_contra nb
        have e := (mem_neighborFinset G _ _).mp hb
        obtain ⟨i,rfl⟩ := t.surjective a
        obtain ⟨j,rfl⟩ := t.surjective b
        simp only [mem_insert,mem_singleton,t.injective.eq_iff] at nb
        have iu : i ≠ u := fun c => h.1 (congrArg t c.symm)
        have iv : i ≠ v := fun c => h.2 (congrArg t c.symm)
        have ju : j ≠ u := fun c => nb (.inl c)
        have jv : j ≠ v := fun c => nb (.inr c)
        exact (cover i j ((ht _ _ iu iv ju jv).mp e)).elim iu
          (fun p => p.elim iv (fun a => a.elim ju jv))
      have bound := (card_le_card sub).trans card_le_two
      rw [card_neighborFinset_eq_degree] at bound
      omega
    rcases large u du with a | a <;> rcases large v dv with b | b <;> grind
  · intro i j iu iv ju jv _
    exact iff_false_intro fun h => (cover i j h).elim iu
      (fun p => p.elim iv (fun a => a.elim ju jv))

end AnchorProfiles

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1

open AnchorProfiles

/-- Every changed vertex is on the same side of the second shadow. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    3 ≤ Fintype.card V → u ≠ v → G.Connected → Gᶜ.Connected →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    (¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u
    let Q := G.Adj v
    let d := fun x => (G.degree x : ℤ) - (if P x then 1 else 0) - (if Q x then 1 else 0)
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ k : ℤ, (univ.filter (fun x => d x = k ∧ P x ∧ Q x)).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ Q x)).card) →
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∀ x, L x → ∃ y, R y ∧ d y = d x ∧ (Q y ↔ Q x) ∧
      ¬ (∀ i j, i ≠ u → j ≠ u → (G.Adj (Equiv.swap x y i) (Equiv.swap x y j) ↔ G.Adj i j))) →
    (∃ x, L x) → (∃ side : Prop, ∀ x, L x ∨ R x → (Q x ↔ side)) →
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    Hypomorphic G J → Nonempty (G ≃g J)

/-- Both sides change. On each side there is at least one loss and
one gain, hence the two placements disagree on at least four vertices. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    3 ≤ Fintype.card V → u ≠ v → G.Connected → Gᶜ.Connected →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    (¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u
    let Q := G.Adj v
    let d := fun x => (G.degree x : ℤ) - (if P x then 1 else 0) - (if Q x then 1 else 0)
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ k : ℤ, (univ.filter (fun x => d x = k ∧ P x ∧ Q x)).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ Q x)).card) →
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∀ x, L x → ∃ y, R y ∧ d y = d x ∧ (Q y ↔ Q x) ∧
      ¬ (∀ i j, i ≠ u → j ≠ u → (G.Adj (Equiv.swap x y i) (Equiv.swap x y j) ↔ G.Adj i j))) →
    (∃ x y z w, L x ∧ R y ∧ Q x ∧ Q y ∧ L z ∧ R w ∧ ¬ Q z ∧ ¬ Q w) →
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    Hypomorphic G J → Nonempty (G ≃g J)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2.H2 := by
  intro h₁ h₂ V W _ _ hn G H _ con ccon deck anchor _ ex _
  obtain ⟨u,v,ne,unique⟩ := ex
  by_contra no
  have varied : ¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j →
      (G.Adj i j ↔ r) := by
    rintro ⟨r,hr⟩
    exact no (reconstruct_of_homogeneous_core hn G H deck u v ne unique r hr)
  obtain ⟨f,t,tu,tv,ht,off,move,best,pres,joint,nonempty,mates⟩ :=
    obstruction hn G H deck u v ne unique no
  let P := G.Adj u
  let Q := G.Adj v
  let d := fun x => (G.degree x : ℤ) - (if P x then 1 else 0) - (if Q x then 1 else 0)
  let L := fun x => P x ∧ ¬ P (t x)
  let R := fun x => ¬ P x ∧ P (t x)
  let J := SimpleGraph.fromRel (fun x y =>
    (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
  obtain ⟨e⟩ := switch_iso G H u t f off move
  have same : Hypomorphic G J := transport G H J deck e
  have pairs (x : V) (hx : L x) :
      ∃ y, R y ∧ d y = d x ∧ (Q y ↔ Q x) ∧
        ¬ (∀ i j, i ≠ u → j ≠ u →
          (G.Adj (Equiv.swap x y i) (Equiv.swap x y j) ↔ G.Adj i j)) := by
    obtain ⟨y,ny,ty,dy,qy,bad⟩ := mates x hx.1 hx.2
    exact ⟨y,⟨ny,ty⟩,dy,qy,bad⟩
  suffices answer : Nonempty (G ≃g J) by
    obtain ⟨g⟩ := answer
    exact no ⟨g.trans e⟩
  by_cases mixed : ∃ x z, L x ∧ Q x ∧ L z ∧ ¬ Q z
  · obtain ⟨x,z,lx,qx,lz,qz⟩ := mixed
    obtain ⟨y,ry,_,qy,_⟩ := pairs x lx
    obtain ⟨w,rw',_,qw,_⟩ := pairs z lz
    exact h₂ G u v t hn ne con ccon unique varied tu tv ht joint best pairs
      ⟨x,y,z,w,lx,ry,qx,qy.mpr qx,lz,rw',qz,mt qw.mp qz⟩ same
  · apply h₁ G u v t hn ne con ccon unique varied tu tv ht joint best pairs nonempty _ same
    obtain ⟨z,lz⟩ := nonempty
    have constant (x : V) (lx : L x) : Q x ↔ Q z := by
      exact ⟨fun h => Classical.byContradiction fun e' => mixed ⟨x,z,lx,h,lz,e'⟩,
        fun h => Classical.byContradiction fun e' => mixed ⟨z,x,lz,h,lx,e'⟩⟩
    refine ⟨Q z, fun x hx => ?_⟩
    rcases hx with h | h
    · exact constant x h
    · obtain ⟨y,py,ly,qy⟩ := reverse_partner d P Q t pres joint x h.1 h.2
      exact qy.symm.trans (constant y ⟨py,ly⟩)

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1
