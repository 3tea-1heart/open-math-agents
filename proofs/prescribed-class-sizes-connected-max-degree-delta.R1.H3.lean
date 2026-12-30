import OMAReductions.R_prescribed_class_sizes_connected_max_degree_delta_R1
-- Credit: @yuka30240
-- Source: Kim and Xiang, arXiv:2612.29071, Question 7.1.
-- The inductive step, with a protected minimum class.
-- The exchange and counting arguments build on the methods of Kim and Xiang
-- and of Peng and Wu, Hexagon 2612.01698v1, especially Sections 9 and 10.
-- The equitable case is supplied as an explicit hypothesis of this step.
-- All helper proofs in this file are independently formalized for this argument.

-- Sizes and colorings with an arbitrary finite type of names. Empty classes are allowed internally.
open Finset SimpleGraph
open OMA.S_prescribed_class_sizes_connected_max_degree_delta
namespace KX
section
variable {V I : Type} [Fintype V] [Fintype I] {D s m : ℕ}

structure Fits (D s : ℕ) (b : I → ℕ) : Prop where
  cap : ∀ i, b i ≤ s+1
  mass : D*s ≤ ∑ i, min (b i) s

lemma splitMass {b : I → ℕ} (cap : ∀ i, b i ≤ s+1) :
    (∑ i, b i) = (∑ i, min (b i) s) + (univ.filter fun i => b i = s+1).card := by
  rw [← Nat.cast_id (univ.filter fun i => b i = s+1).card, ← sum_boole, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := cap i
  split <;> omega

lemma Fits.ofList {b : I → ℕ} (ht : ∑ i, b i = D*s+m)
    (cap : ∀ i, b i ≤ s+1) (hm : (univ.filter fun i => b i = s+1).card ≤ m) :
    Fits D s b := by
  exact ⟨cap, by have := splitMass cap; omega⟩

lemma Fits.many {b : I → ℕ} (hf : Fits D s b) (hs : 0 < s) :
    D ≤ Fintype.card I := by
  have h := calc
    D*s ≤ ∑ i, min (b i) s := hf.mass
    _ ≤ ∑ _ : I, s := sum_le_sum fun _ _ => min_le_right _ _
    _ = Fintype.card I * s := by simp
  exact Nat.le_of_mul_le_mul_right h hs

lemma Fits.exact {b : I → ℕ} (hf : Fits D s b) (hr : Fintype.card I = D) (i : I) :
    s ≤ b i := by
  have h : ∀ j ∈ (univ : Finset I), min (b j) s ≤ s := fun _ _ => min_le_right _ _
  have he := (sum_eq_sum_iff_of_le h).mp (le_antisymm (sum_le_sum h) (by
    simpa [hr] using hf.mass)) i (mem_univ _)
  omega

lemma relabel {b c : I → ℕ} (hb : ∀ i, s ≤ b i ∧ b i ≤ s+1)
    (hc : ∀ i, s ≤ c i ∧ c i ≤ s+1) (ht : ∑ i, b i = ∑ i, c i) :
    ∃ e : Equiv.Perm I, ∀ i, c (e i) = b i := by
  classical
  have top (f : I → ℕ) (h : ∀ i, s ≤ f i ∧ f i ≤ s+1) :
      ∑ i, f i = Fintype.card I*s + Fintype.card {i // f i = s+1} := by
    rw [splitMass (fun i => (h i).2), Fintype.card_subtype]
    simp [min_eq_right (h _).1]
  have he : Fintype.card {i // b i = s+1} = Fintype.card {i // c i = s+1} := by
    rw [top b hb, top c hc] at ht
    exact Nat.add_left_cancel ht
  let a := Fintype.equivOfCardEq he
  let d : {i // ¬ b i = s+1} ≃ {i // ¬ c i = s+1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, he])
  let p := Equiv.sumCompl (fun i => b i = s+1)
  let q := Equiv.sumCompl (fun i => c i = s+1)
  refine ⟨p.symm.trans ((a.sumCongr d).trans q), fun i => ?_⟩
  obtain ⟨x,rfl⟩ := p.surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x with
  | inl x => exact (a x).property.trans x.property.symm
  | inr x =>
    change c (d x).val = b x.val
    have := hb x.val
    have := hc (d x).val
    have := x.property
    have := (d x).property
    omega

def Realizes [DecidableEq I] (G : SimpleGraph V) (b : I → ℕ) : Prop :=
  ∃ c : V → I, (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ i, (univ.filter fun v => c v = i).card = b i

lemma Realizes.toB {r : ℕ} {b : Fin r → ℕ} {G : SimpleGraph V} (h : Realizes G b) :
    ∃ A, IsBColoring G b A := by
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨fun i => univ.filter fun v => c v = i, fun v => ⟨c v, by simp⟩, ?_, ?_, hs⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hv hw =>
      hij (((mem_filter.mp hv).2).symm.trans (mem_filter.mp hw).2)
  · intro i
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv _ e
    exact hc u v e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

lemma colorSum [DecidableEq I] (c : V → I) :
    (∑ i, (univ.filter fun v => c v = i).card) = Fintype.card V := by
  simpa using sum_fiberwise univ c (fun _ => (1 : ℕ))

lemma equitableSizes {f : I → ℕ} (ht : ∑ i, f i = Fintype.card I * s + m)
    (hm : m < Fintype.card I) (he : ∀ i j, (f i : ℤ) - f j ≤ 1) :
    ∀ i, s ≤ f i ∧ f i ≤ s+1 := by
  have hlow (i : I) : s ≤ f i := by
    by_contra! h
    have hb : ∀ j ∈ (univ : Finset I), f j ≤ s := fun j _ => by have := he j i; omega
    have hh := sum_lt_sum hb ⟨i, mem_univ _, h⟩
    simp only [ht, sum_const, card_univ, smul_eq_mul] at hh
    omega
  intro i
  refine ⟨hlow i, ?_⟩
  by_contra! h
  have hh : ∑ _ : I, (s+1) ≤ ∑ j, f j :=
    sum_le_sum fun j _ => by have := he i j; omega
  simp only [ht, sum_const, card_univ, smul_eq_mul, Nat.mul_add, Nat.mul_one] at hh
  omega

lemma byEquity {G : SimpleGraph V} {b : Fin D → ℕ} (hf : Fits D s b)
    (ht : ∑ i, b i = Fintype.card V) (hn : Fintype.card V = D*s+m) (hm : m < D)
    (c : V → Fin D) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (he : ∀ i j, ((univ.filter fun v => c v = i).card : ℤ) -
      (univ.filter fun v => c v = j).card ≤ 1) :
    Realizes G b := by
  let f (i : Fin D) := (univ.filter fun v => c v = i).card
  have hs : ∑ i, f i = Fintype.card V := colorSum c
  have hb (i : Fin D) := And.intro (hf.exact (Fintype.card_fin D) i) (hf.cap i)
  have ha := equitableSizes (f := f) (s := s) (m := m)
    (by rw [hs, Fintype.card_fin, hn]) (by simpa using hm) he
  obtain ⟨e,h⟩ := relabel hb ha (ht.trans hs.symm)
  refine ⟨fun v => e.symm (c v), fun u v a => e.symm.injective.ne (hc u v a), fun i => ?_⟩
  simp only [Equiv.symm_apply_eq]
  exact h i

end

section
variable {V I : Type} [Fintype V]  {D s m : ℕ}
variable [DecidableEq I] {G : SimpleGraph V} {b : I → ℕ}

lemma Realizes.reindex {J : Type} [Fintype J] [DecidableEq J]
    (e : J ≃ I) (h : Realizes G (b ∘ e)) : Realizes G b := by
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨fun v => e (c v), fun u v a => e.injective.ne (hc u v a), ?_⟩
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  simpa using hs i

lemma Realizes.omit (R : I) (hr : b R = 0)
    (h : Realizes G (fun i : {i // i ≠ R} => b i.val)) : Realizes G b := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨fun v => (c v).val, fun u v a eq => hc u v a (Subtype.ext eq), ?_⟩
  intro i
  by_cases hi : i = R
  · subst i
    simp [hr, fun v => (c v).property]
  · simpa [Subtype.ext_iff] using hs ⟨i,hi⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I] {D s m : ℕ}
variable [DecidableEq I] {G : SimpleGraph V} {b : I → ℕ}

lemma splitSlots (b : I → ℕ) (ht : ∑ i, b i = Fintype.card V) :
    ∃ c : V → I, ∀ i, (univ.filter fun v => c v = i).card = b i := by
  classical
  let e : V ≃ Σ i, Fin (b i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]; simpa using ht.symm)
  refine ⟨fun v => (e v).1, fun i => ?_⟩
  have h : (univ.filter fun v => (e v).1 = i) =
      univ.image (fun j : Fin (b i) => e.symm ⟨i,j⟩) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_image, Equiv.symm_apply_eq]
    generalize e v = x
    rcases x with ⟨k,j⟩
    constructor
    · intro hk
      change k = i at hk
      subst k
      exact ⟨j,rfl⟩
    · rintro ⟨_, h⟩
      exact (congrArg Sigma.fst h).symm
  rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hh
  exact Sigma.mk.inj_iff.mp (e.symm.injective hh) |>.2 |> eq_of_heq

lemma singles (ht : ∑ i, b i = Fintype.card V) (hb : ∀ i, b i ≤ 1) : Realizes G b := by
  obtain ⟨c,hc⟩ := splitSlots b ht
  refine ⟨c, fun u v adj eq => adj.ne ?_, hc⟩
  exact card_le_one.mp ((hc (c u)).le.trans (hb _)) u (by simp) v (by simp [eq])

lemma recipient (ht : ∑ i, b i = D*s+m)
    (hm : m < D) (hs : 0 < s) (hr : D < Fintype.card I) (R : I) (hR : 0 < b R) :
    ∃ j, j ≠ R ∧ (b j < s ∨ (b j = s ∧ D*s < ∑ i, min (b i) s)) := by
  have hd : D ≤ (univ.erase R).card := by simp; omega
  by_contra! hn
  have hb : ∀ i ∈ univ.erase R, s ≤ b i :=
    fun i hi => (hn i (mem_erase.mp hi).1).1
  have hmass : D*s < ∑ i, min (b i) s := by
    rw [← add_sum_erase _ _ (mem_univ R)]
    have he : (∑ i ∈ univ.erase R, min (b i) s) = (univ.erase R).card*s := by
      rw [sum_congr (s₁ := univ.erase R) rfl (fun i hi => min_eq_right (hb i hi)), sum_const, smul_eq_mul]
    rw [he]
    have h := Nat.mul_le_mul_right s hd
    omega
  have hb' : ∀ i ∈ univ.erase R, s+1 ≤ b i := by
    intro i hi
    have h := hn i (mem_erase.mp hi).1
    by_contra! hlt
    exact (not_le.mpr hmass) (h.2 (by omega))
  have h := sum_le_sum hb'
  rw [sum_const, smul_eq_mul] at h
  rw [← add_sum_erase _ _ (mem_univ R)] at ht
  have hle := (Nat.mul_le_mul_right (s+1) hd).trans h
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

lemma transfer (hf : Fits D s b) (ht : ∑ i, b i = D*s+m)
    (hm : m < D) (hs : 0 < s) (hr : D < Fintype.card I)
    (R : I) (hR : 0 < b R) (hl : ∀ i, b R ≤ b i) :
    ∃ j : I, ∃ c : I → ℕ, j ≠ R ∧ Fits D s c ∧
      (∑ i, c i) = ∑ i, b i ∧ (∑ i, b i ^ 2) < ∑ i, c i ^ 2 ∧
      c R + 1 = b R ∧ c j = b j + 1 ∧ ∀ i, i ≠ R → i ≠ j → c i = b i := by
  obtain ⟨j,hj,ha⟩ := recipient ht hm hs hr R hR
  let c (i : I) := if i = R then b R - 1 else if i = j then b j + 1 else b i
  have hR' : c R + 1 = b R := by simp [c, Nat.sub_add_cancel hR]
  have hj' : c j = b j + 1 := by simp [c,hj]
  have he (i) (hi : i ≠ R) (hi' : i ≠ j) : c i = b i := by simp [c, hi, hi']
  have splitSum (g : ℕ → ℕ) : ∃ a, (∑ i, g (c i)) = g (c R) + (g (c j) + a) ∧
      (∑ i, g (b i)) = g (b R) + (g (b j) + a) := by
    refine ⟨∑ i ∈ (univ.erase R).erase j, g (b i), ?_, ?_⟩
    · rw [← add_sum_erase _ _ (mem_univ R),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hj,mem_univ j⟩)]
      congr 2
      exact sum_congr rfl fun i hi => congrArg g
        (he i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1)
    · rw [← add_sum_erase _ _ (mem_univ R),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hj,mem_univ j⟩)]
  refine ⟨j,c,hj,⟨?_,?_⟩,?_,?_,hR',hj',he⟩
  · intro i
    have := hf.cap i
    by_cases h : i = R
    · subst i; omega
    by_cases h' : i = j
    · subst i; omega
    rw [he i h h']
    exact this
  · obtain ⟨a,hc,hb⟩ := splitSum (fun n => min n s)
    have := hf.mass
    omega
  · obtain ⟨a,hc,hb⟩ := splitSum (fun n => n)
    omega
  · obtain ⟨a,hc,hb⟩ := splitSum (fun n => n^2)
    rw [hc,hb,hj',← hR']
    have := hl j
    nlinarith

end

end KX


-- Exclude the three component obstructions and prepare the passage to induced subgraphs.
open Finset SimpleGraph
namespace KX
section
variable {V W : Type} {D : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

def NoComp (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g H)

lemma NoComp.noEmbedding [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hc : NoComp G H) (hg : G.maxDegree ≤ D) (hr : ∀ w, H.degree w = D)
    (conn : H.Connected) (f : H ↪g G) : False := by
  classical
  have hnext {u : W} {v : V} (e : G.Adj (f u) v) : ∃ w, f w = v := by
    have hsub : (H.neighborFinset u).image f ⊆ G.neighborFinset (f u) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      exact (G.mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr ((H.mem_neighborFinset _ _).mp hw))
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ f.injective, G.card_neighborFinset_eq_degree,
        H.card_neighborFinset_eq_degree, hr]
      exact (G.degree_le_maxDegree _).trans hg)
    have hv := (G.mem_neighborFinset _ _).mpr e
    rw [← heq] at hv
    obtain ⟨w,_,hw⟩ := mem_image.mp hv
    exact ⟨w,hw⟩
  obtain ⟨u⟩ := conn.nonempty
  let C := G.connectedComponentMk (f u)
  let a : W → C.supp := fun w => ⟨f w, (C.mem_supp_iff _).mpr
    (ConnectedComponent.eq.mpr (Reachable.map f.toHom (conn w u)))⟩
  have surj : Function.Surjective a := by
    rintro ⟨v,hv⟩
    have walk : ∀ {x y : V}, G.Walk x y → (∃ w, f w = x) → ∃ w, f w = y := by
      intro x y p
      induction p with
      | nil => exact id
      | cons e _ ih =>
        rintro ⟨w,rfl⟩
        exact ih (hnext e)
    obtain ⟨w,h⟩ := walk (ConnectedComponent.eq.mp ((C.mem_supp_iff _).mp hv).symm).some ⟨u,rfl⟩
    exact ⟨w,Subtype.ext h⟩
  let e : H ≃g G.induce C.supp := {
    toEquiv := Equiv.ofBijective a ⟨fun _ _ h => f.injective (congrArg Subtype.val h), surj⟩
    map_rel_iff' := f.map_rel_iff }
  exact (hc C).false e.symm

lemma NoComp.induce [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hc : NoComp G H) (hg : G.maxDegree ≤ D) (hr : ∀ w, H.degree w = D)
    (conn : H.Connected) (S : Set V) : NoComp (G.induce S) H := by
  intro C
  constructor
  intro iso
  exact hc.noEmbedding hg hr conn ((Embedding.induce S).comp
    ((Embedding.induce C.supp).comp iso.symm.toEmbedding))

structure Clean [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Prop where
  degree : G.maxDegree ≤ D
  clique : NoComp G (⊤ : SimpleGraph (Fin (D+1)))
  cycle : D = 2 → ∀ k, 3 ≤ k → Odd k → NoComp G (cycleGraph k)

lemma Clean.induce [Fintype V] [DecidableRel G.Adj] (h : Clean G D)
    (S : Set V) [Fintype S] : Clean (G.induce S) D := by
  refine ⟨(Copy.induce G S).maxDegree_mono.trans h.degree, ?_, ?_⟩
  · apply h.clique.induce h.degree _ connected_top S
    intro w
    simp
  · rintro rfl k hk ho
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (h.cycle rfl _ hk ho).induce h.degree (fun _ => cycleGraph_degree_three_le)
      cycleGraph_connected S

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {I V W : Type}  [DecidableEq I] [Fintype V] [Fintype W]
    {b a d : I → ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

lemma Realizes.pull (e : V ≃ W) (hmap : ∀ u v, G.Adj u v → H.Adj (e u) (e v))
    (h : Realizes H b) : Realizes G b := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨fun v => c (e v), fun u v adj => hc _ _ (hmap u v adj), fun i => ?_⟩
  rw [← hs i]
  exact card_bij' (fun v _ => e v) (fun w _ => e.symm w)
    (fun v hv => by simpa using hv) (fun w hw => by simpa using hw)
    (fun v _ => e.symm_apply_apply v) (fun w _ => e.apply_symm_apply w)

lemma Realizes.positive {c : V → I} (hc : ∀ i, (univ.filter fun v => c v = i).card = b i)
    (x : V) : 0 < b (c x) := by
  rw [← hc (c x)]
  exact card_pos.mpr ⟨x, by simp⟩

lemma Realizes.glue (S : Set V) [DecidablePred (· ∈ S)]
    (h₁ : Realizes (G.induce S) a) (h₂ : Realizes (G.induce Sᶜ) d)
    (hadd : ∀ i, a i + d i = b i)
    (hcross : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → ∀ i, 0 < a i → 0 < d i → False) :
    Realizes G b := by
  obtain ⟨c,hc,hs⟩ := h₁
  obtain ⟨e,he,ht⟩ := h₂
  let f (v : V) := if hv : v ∈ S then c ⟨v,hv⟩ else e ⟨v,hv⟩
  have cross (u v : V) (hu : u ∈ S) (hv : v ∉ S) (hadj : G.Adj u v) :
      c ⟨u,hu⟩ ≠ e ⟨v,hv⟩ := by
    intro eq
    exact hcross u hu v hv hadj _ (Realizes.positive hs ⟨u,hu⟩)
      (eq.symm ▸ Realizes.positive ht ⟨v,hv⟩)
  refine ⟨f, ?_, fun i => ?_⟩
  · intro u v hadj
    unfold f
    split <;> split
    · exact hc _ _ hadj
    · exact cross u v ‹_› ‹_› hadj
    · exact (cross v u ‹_› ‹_› hadj.symm).symm
    · exact he _ _ hadj
  · have hh := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ S)
      (fun v => if f v = i then (1 : ℕ) else 0)
    have hleft (x : S) : f x = c x := by simp [f,x.property]
    have hright (x : ↥Sᶜ) : f x = e x := by
      have hv : x.val ∉ S := x.property
      simp [f,hv]
    simp only [hleft, hright, sum_boole, Nat.cast_id] at hh
    exact hh.symm.trans ((congrArg₂ Nat.add (hs i) (ht i)).trans (hadd i))

end

section
variable {I V W : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype W]
    {b a d : I → ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

lemma biColors {D : ℕ} (A : Finset I) (h : ∑ i ∈ A, d i = D) (ht : ∑ i, d i = D + D) :
    Realizes (completeBipartiteGraph (Fin D) (Fin D)) d := by
  let left (i : I) := if i ∈ A then d i else 0
  let right (i : I) := if i ∈ A then 0 else d i
  have h₁ : (∑ i, left i) = D := by
    simpa [left, ← sum_filter] using h
  have hadd (i) : left i + right i = d i := by simp [left,right]; split <;> simp
  have h₂ : (∑ i, right i) = D := by
    apply Nat.add_left_cancel (n := D)
    rw [← h₁, ← sum_add_distrib]
    simp_rw [hadd, h₁, ht]
  obtain ⟨c,hc⟩ := splitSlots (V := Fin D) left (by simpa)
  obtain ⟨e,he⟩ := splitSlots (V := Fin D) right (by simpa)
  have diff (u v : Fin D) : c u ≠ e v := by
    intro eq
    have ha := Realizes.positive hc u
    have hb := Realizes.positive he v
    rw [eq] at ha
    by_cases hx : e v ∈ A
    · simp [right,hx] at hb
    · simp [left,hx] at ha
  refine ⟨Sum.elim c e, ?_, fun i => ?_⟩
  · rintro (u|u) (v|v) hadj
    · simp [completeBipartiteGraph_adj] at hadj
    · exact diff u v
    · exact (diff v u).symm
    · simp [completeBipartiteGraph_adj] at hadj
  · rw [← Nat.cast_id (univ.filter _).card, ← sum_boole, Fintype.sum_sum_type]
    change (∑ v, if c v = i then 1 else 0) + (∑ v, if e v = i then 1 else 0) = d i
    rw [sum_boole (fun v => c v = i), sum_boole (fun v => e v = i), Nat.cast_id, Nat.cast_id, hc, he, hadd]

lemma triple {D : ℕ} (hd : 2 ≤ D) (ho : Odd D) (hi : Fintype.card I = D)
    (x y : I) (hne : y ≠ x) :
    ∃ d : I → ℕ, Realizes (completeBipartiteGraph (Fin D) (Fin D)) d ∧
      (∑ i, d i) = D+D ∧ d x = 3 ∧ d y = 1 ∧ ∀ i, i ≠ x → i ≠ y → d i = 2 := by
  obtain ⟨k,rfl⟩ := ho
  let d (i : I) := if i = x then 3 else if i = y then 1 else 2
  let S := (univ.erase x).erase y
  have hh : S.card = 2*k-1 := by simp [S, hne, hi]
  have hsum (A : Finset I) (ha : A ⊆ S) : ∑ i ∈ A, d i = A.card*2 := by
    have he (i) (hi' : i ∈ A) : d i = 2 := by
      have h := ha hi'
      simp [S] at h
      simp [d, h.1, h.2]
    rw [sum_congr rfl he, sum_const, smul_eq_mul]
  have ht : (∑ i, d i) = (2*k+1)+(2*k+1) := by
    rw [← add_sum_erase _ _ (mem_univ x),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hne,mem_univ y⟩), hsum S (Subset.refl _), hh]
    simp [d,hne]
    omega
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (s := S) (n := k-1) (by omega)
  have hx : x ∉ A := fun h => (mem_erase.mp (mem_erase.mp (ha h)).2).1 rfl
  have hleft : ∑ i ∈ insert x A, d i = 2*k+1 := by
    rw [sum_insert hx, hsum A ha, hc]
    simp [d]
    omega
  exact ⟨d,biColors _ hleft ht,ht,by simp [d],by simp [d,hne],
    fun i h g => by simp [d,h,g]⟩

end

end KX


-- Use the supplied equitable coloring in the tight case. For longer lists we seek a completion from a single vacancy.
open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ}

abbrev NoBi (G : SimpleGraph V) (D : ℕ) :=
  NoComp G (completeBipartiteGraph (Fin D) (Fin D))

def Smaller (D n : ℕ) : Prop :=
  ∀ {W J : Type} [Fintype W] [Fintype J] [DecidableEq J] (H : SimpleGraph W)
    [DecidableRel H.Adj], Fintype.card W < n → Clean H D →
    ∀ {s m : ℕ} {b : J → ℕ}, Fits D s b → (∑ i, b i) = Fintype.card W →
    Fintype.card W = D*s+m → 0 < m → m < D → Realizes H b

lemma removeBi (hd : 2 ≤ D) (hG : Clean G D) (hfit : Fits D s b)
    (ht : ∑ i, b i = Fintype.card V) (hn : Fintype.card V = D*s+m)
    (hm : m < D) (hp : 0 < m) (hr : Fintype.card I = D)
    (ho : Odd D) (C : G.ConnectedComponent)
    (e : G.induce C.supp ≃g completeBipartiteGraph (Fin D) (Fin D))
    (ih : Smaller D (Fintype.card V)) : Realizes G b := by
  classical
  let S := C.supp
  have hsize : Fintype.card S = D + D := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e.toEquiv
  have hc : Fintype.card (↥Sᶜ) + (D+D) = Fintype.card V := by
    rw [← hsize]
    have eq := Fintype.card_congr (Equiv.sumCompl (fun v => v ∈ S))
    rw [Fintype.card_sum, Nat.add_comm] at eq
    exact eq
  have hs : 2 ≤ s := by
    by_contra! h
    have := Nat.mul_le_mul_left D (show s ≤ 1 by omega)
    omega
  have ha : ∃ x, b x = s+1 := by
    by_contra! h
    have hh : ∑ i, b i ≤ ∑ _ : I, s :=
      sum_le_sum fun i _ => by have := hfit.cap i; specialize h i; omega
    simp only [ht, sum_const, card_univ, hr, smul_eq_mul] at hh
    omega
  have hb : ∃ y, b y = s := by
    by_contra! h
    have hh : ∑ _ : I, (s+1) ≤ ∑ i, b i :=
      sum_le_sum fun i _ => by have := hfit.exact hr i; specialize h i; omega
    simp only [ht, sum_const, card_univ, hr, smul_eq_mul, Nat.mul_add, Nat.mul_one] at hh
    omega
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hne : y ≠ x := by intro h; subst y; omega
  obtain ⟨d,hcol,htot,dx,dy,dz⟩ := triple hd ho hr x y hne
  let a (i) := b i - d i
  have hbounds (i) : d i ≤ b i ∧ s-2 ≤ a i ∧ a i ≤ s-2+1 := by
    unfold a
    by_cases h : i = x
    · subst i; omega
    by_cases h' : i = y
    · subst i; omega
    have := hfit.exact hr i
    have := hfit.cap i
    have := dz i h h'
    omega
  have hadd (i) : d i + a i = b i := Nat.add_sub_of_le (hbounds i).1
  have hf : Fits D (s-2) a := by
    refine ⟨fun i => (hbounds i).2.2, ?_⟩
    simp [min_eq_right (hbounds _).2.1,hr]
  have hv : ∑ i, a i = Fintype.card (↥Sᶜ) := by
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => hadd i)
    rw [sum_add_distrib,ht,htot] at hh
    omega
  have hm' : Fintype.card (↥Sᶜ) = D*(s-2)+m := by
    have he : D*(s-2) + (D+D) = D*s := by rw [← Nat.mul_two, ← Nat.mul_add, Nat.sub_add_cancel hs]
    omega
  have hrest := ih (G.induce Sᶜ) (by omega) (hG.induce _) hf hv hm' hp hm
  exact Realizes.glue S (Realizes.pull e.toEquiv (fun _ _ h => e.map_rel_iff.mpr h) hcol)
    hrest hadd (fun _ h _ h' adj => False.elim (h' ((C.mem_supp_congr_adj adj).mp h)))

lemma takeSingle (hd : 2 ≤ D) (hG : Clean G D) (hf : Fits D s b)
    (ht : ∑ i, b i = Fintype.card V) (hn : Fintype.card V = D*s)
    (R : I) (hR : b R = 1) (ih : Smaller D (Fintype.card V)) : Realizes G b := by
  classical
  have hp : 0 < Fintype.card V := by
    rw [← ht]
    exact sum_pos' (fun i _ => Nat.zero_le (b i)) ⟨R,mem_univ _, by omega⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
  let S : Set V := {x}
  let a (i : I) := if i = R then 1 else 0
  let d (i : I) := if i = R then 0 else b i
  have had (i) : a i + d i = b i := by unfold a d; split <;> simp_all only [add_zero,zero_add]
  have hs : 0 < s := Nat.pos_of_mul_pos_left (hn ▸ hp : 0 < D*s)
  have h₁ : (∑ i, a i) = 1 := by simp [a]
  have h₂ : (∑ i, d i) + 1 = Fintype.card V := by
    rw [add_comm,← h₁,← sum_add_distrib]
    simp_rw [had,ht]
  have hcap (i) : d i ≤ s-1+1 := by
    rw [Nat.sub_add_cancel hs]
    have h := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => min_le_left (b j) s)).mp
      (le_antisymm (sum_le_sum fun j _ => min_le_left (b j) s)
        (by rw [ht,hn]; exact hf.mass)) i (mem_univ _)
    simp only [d]
    split <;> omega
  have hn' : ∑ i, d i = D*(s-1)+(D-1) := by
    have he : D*(s-1)+D = D*s := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs]
    omega
  have hf' : Fits D (s-1) d := by
    apply Fits.ofList hn' hcap
    rw [Nat.sub_add_cancel hs]
    let A := univ.filter fun i => d i = s
    have hh : A.card*s ≤ ∑ i, d i := calc
      A.card*s = ∑ _ ∈ A, s := by simp
      _ = ∑ i ∈ A, d i := sum_congr rfl fun _ hi => (mem_filter.mp hi).2.symm
      _ ≤ ∑ i, d i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact Nat.le_sub_one_of_lt (Nat.lt_of_mul_lt_mul_right (by omega : A.card*s < D*s))
  have hS : Fintype.card S = 1 := Fintype.card_unique
  have hc : Fintype.card (↥Sᶜ) + Fintype.card S = Fintype.card V := by
    have eq := Fintype.card_congr (Equiv.sumCompl (fun v => v ∈ S))
    rw [Fintype.card_sum, Nat.add_comm] at eq
    exact eq
  have ht' : ∑ i, d i = Fintype.card (↥Sᶜ) := by omega
  have hrest := ih (G.induce Sᶜ) (by omega) (hG.induce _) hf' ht'
    (ht'.symm.trans hn') (by omega) (by omega)
  apply Realizes.glue S _ hrest had
  · intro _ _ _ _ _ i
    unfold a d
    split <;> omega
  · refine ⟨fun _ => R, ?_, fun i => ?_⟩
    · exact fun u v adj => False.elim (adj.ne (Subsingleton.elim u v))
    · by_cases hi : i = R
      · subst i; simp [a,S]
      · simp [a,hi,Ne.symm hi]

end

end KX

open Finset SimpleGraph
open OMA.S_prescribed_class_sizes_connected_max_degree_delta
namespace KX
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ} {R : I} {T : Finset V}

def Full (G : SimpleGraph V) (b : I → ℕ) (R : I) (T : Finset V) : Prop :=
  ∃ c : V → I, (∀ u v, G.Adj u v → c u ≠ c v) ∧
    (∀ i, (univ.filter fun v => c v = i).card = b i) ∧ (∀ x ∈ T, c x ≠ R)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V}  {D s m : ℕ} {b : I → ℕ} {R : I} {T : Finset V}

lemma Full.toB {r : ℕ} {b : Fin r → ℕ} {R : Fin r} (h : Full G b R T) :
    ∃ A, IsBColoring G b A ∧ Disjoint (A R) T := by
  obtain ⟨c, hc, hs, ht⟩ := h
  refine ⟨fun i => univ.filter fun v => c v = i, ⟨fun v => ⟨c v, by simp⟩, ?_, ?_, hs⟩,
    disjoint_left.mpr fun x hx h' => ht _ h' (mem_filter.mp hx).2⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hv hw =>
      hij (((mem_filter.mp hv).2).symm.trans (mem_filter.mp hw).2)
  · intro i
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv _ e
    exact hc u v e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ} {R : I} {T : Finset V}

structure Near [DecidableEq V] (G : SimpleGraph V) (b : I → ℕ) (R : I) (T : Finset V) where
  hole : V
  c : V → I
  proper : ∀ u v, u ≠ hole → v ≠ hole → G.Adj u v → c u ≠ c v
  sizes : ∀ i, ((univ.filter fun v => c v = i).erase hole).card + (if i = R then 1 else 0) = b i
  safe : ∀ v ∈ T, v ≠ hole → c v ≠ R

structure Request (G : SimpleGraph V) [DecidableRel G.Adj] (D s m : ℕ)
    (b : I → ℕ) (R : I) (T : Finset V) : Prop where
  hd : 2 ≤ D
  clean : Clean G D
  fits : Fits D s b
  total : ∑ i, b i = Fintype.card V
  order : Fintype.card V = D*s+m
  rem : m < D
  many : D < Fintype.card I
  pos : ∀ i, 0 < b i
  least : ∀ i, b R ≤ b i
  bound : T.card ≤ 2*(D-1)
  low : ∀ x ∈ T, G.degree x + 2 ≤ D
  small : T.Nonempty → b R + 2 ≤ s

def Close (D : ℕ) : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s m : ℕ} {b : I → ℕ} {R : I} {T : Finset V},
    Request G D s m b R T → Near G b R T → Full G b R T

end

section
variable {V I : Type} [Fintype V]  [DecidableEq I]
    {G : SimpleGraph V}  {D s m : ℕ} {b : I → ℕ} {R : I} {T : Finset V}

lemma transferred [DecidableEq V] {d : I → ℕ} {j : I}
    (h : Realizes G d) (hj : j ≠ R) (hr : d R + 1 = b R)
    (he : d j = b j + 1) (ho : ∀ i, i ≠ R → i ≠ j → d i = b i) :
    Nonempty (Near G b R ∅) := by
  obtain ⟨c,hc,hs⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ.filter fun v => c v = j).card by rw [hs,he];omega)
  have hx' := (mem_filter.mp hx).2
  refine ⟨x,c,fun u v _ _ => hc u v,fun i => ?_,by simp⟩
  by_cases hi : i = j
  · subst i
    have hh := card_erase_add_one hx
    rw [if_neg hj]
    rw [hs] at hh
    omega
  rw [erase_eq_of_notMem (by simp [hx',Ne.symm hi]), hs]
  split
  · subst i; exact hr
  · exact ho i ‹_› hi

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ} {R : I} {T : Finset V}

lemma forbid [DecidableEq V] (close : Close D) (h : Request G D s m b R T)
    (hr : Realizes G b) : Full G b R T := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨c,hc,hs⟩ := hr
    exact ⟨c,hc,hs,by simp⟩
  | @insert x S hx ih =>
    have sub := subset_insert x S
    obtain ⟨c,hc,hs,ht⟩ := ih { h with
      bound := (card_le_card sub).trans h.bound
      low := fun v hv => h.low v (sub hv)
      small := fun _ => h.small (insert_nonempty _ _) }
    by_cases he : c x = R
    · apply close h
      refine ⟨x,c,fun u v _ _ => hc u v,fun i => ?_,?_⟩
      · by_cases hi : i = R
        · subst i
          rw [if_pos rfl,card_erase_add_one (show x ∈ univ.filter (fun v => c v = R) by simp [he]),hs]
        rw [if_neg hi,erase_eq_of_notMem (by simp [he,Ne.symm hi]),hs,add_zero]
      · intro v hv hvx
        exact ht v ((mem_insert.mp hv).resolve_left hvx)
    · exact ⟨c,hc,hs,fun v hv => (mem_insert.mp hv).elim (fun e => e.symm ▸ he) (ht v)⟩

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ}

def Equity (D : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Clean H D → (Odd D → NoBi H D) →
      ∃ c : W → Fin D, (∀ u v, H.Adj u v → c u ≠ c v) ∧
        ∀ i j, ((univ.filter fun v => c v = i).card : ℤ) -
          (univ.filter fun v => c v = j).card ≤ 1

lemma baseCase (hd : 2 ≤ D) (eq : Equity D) (hG : Clean G D) (hf : Fits D s b)
    (ht : ∑ i, b i = Fintype.card V) (hn : Fintype.card V = D*s+m)
    (hm : m < D) (hs : 0 < s) (hr : Fintype.card I = D)
    (hex : Odd D → m = 0 → NoBi G D) (ih : Smaller D (Fintype.card V)) :
    Realizes G b := by
  classical
  by_cases hbi : Odd D → NoBi G D
  · have : Nonempty V := Fintype.card_pos_iff.mp (by
      rw [hn]; exact Nat.add_pos_left (Nat.mul_pos (by omega) hs) _)
    obtain ⟨c,hc,he⟩ := eq G hG hbi
    let e := (Fintype.equivFinOfCardEq hr).symm
    apply Realizes.reindex e
    apply byEquity _ _ hn hm c hc he
    · refine ⟨fun i => hf.cap _, ?_⟩
      change D*s ≤ ∑ i, min (b (e i)) s
      rw [e.sum_comp (fun j => min (b j) s)]
      exact hf.mass
    · exact (e.sum_comp b).trans ht
  · unfold NoBi NoComp at hbi
    push Not at hbi
    obtain ⟨ho,C,h⟩ := hbi
    have hp : 0 < m := by
      by_contra! hz
      exact (hex ho (by omega) C).false h.some
    exact removeBi hd hG hf ht hn hm hp hr ho C h.some ih

lemma eraseZero {R : I} (hz : b R = 0) (hf : Fits D s b) :
    Fits D s (fun i : {i // i ≠ R} => b i.val) ∧
    (∑ i : {i // i ≠ R}, b i.val) = ∑ i, b i := by
  have he (f : I → ℕ) (h : f R = 0) : (∑ i : {i // i ≠ R}, f i.val) = ∑ i, f i := by
    rw [← sum_subtype (univ.erase R) (fun i => by simp) f, ← add_sum_erase _ _ (mem_univ R), h, zero_add]
  exact ⟨⟨fun i => hf.cap _, (he (fun i => min (b i) s) (by simp [hz])).symm ▸ hf.mass⟩, he b hz⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ}

lemma energyBound (b : I → ℕ) : ∑ i, b i ^ 2 ≤ (∑ i, b i)^2 := by
  calc
    _ ≤ ∑ i, (b i * ∑ j, b j) := sum_le_sum fun i hi => by
      rw [sq]
      exact Nat.mul_le_mul_left _ (single_le_sum (fun j _ => Nat.zero_le (b j)) hi)
    _ = _ := by rw [← sum_mul, sq]

lemma energyStep (b d : I → ℕ) (n : ℕ) (h : ∑ i, d i = ∑ i, b i)
    (ht : ∑ i, b i = n) (he : (∑ i, b i^2) < ∑ i, d i^2) :
    n^2 - (∑ i, d i^2) < n^2 - ∑ i, b i^2 := by
  have hbound := energyBound d
  rw [h,ht] at hbound
  omega

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ}

lemma unrestrict {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D s m : ℕ} {b : I → ℕ}
    (hd : 2 ≤ D) (eq : Equity D) (close : Close D) (hG : Clean G D)
    (hf : Fits D s b) (ht : ∑ i, b i = Fintype.card V) (hn : Fintype.card V = D*s+m)
    (hm : m < D) (pos : m = 0 → ∀ i, 0 < b i)
    (hex : Odd D → Fintype.card I = D → m = 0 → NoBi G D) : Realizes G b := by
  classical
  have ih : Smaller D (Fintype.card V) := by
    intro W J _ _ _ H _ hlt hcl s' m' b' hf' ht' hn' hp' hm'
    exact unrestrict hd eq close hcl hf' ht' hn' hm' (by omega) (by intro _ _; omega)
  by_cases hz : s = 0
  · subst s; exact singles ht hf.cap
  have hs : 0 < s := Nat.pos_of_ne_zero hz
  by_cases hp : ∀ i, 0 < b i
  · by_cases he : Fintype.card I = D
    · exact baseCase hd eq hG hf ht hn hm hs he (fun ho => hex ho he) ih
    have hr := lt_of_le_of_ne (hf.many hs) (Ne.symm he)
    have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨R,_,hmin⟩ := exists_min_image univ b univ_nonempty
    have hl (i) := hmin i (mem_univ _)
    by_cases hsingle : m = 0 ∧ b R = 1
    · exact takeSingle hd hG hf ht (by omega) R hsingle.2 ih
    obtain ⟨j,d,hj,hf',ht',hb,dr,dj,do'⟩ := transfer hf (ht.trans hn) hm hs hr R (hp R) hl
    have pos' (h : m = 0) (i) : 0 < d i := by
      have := hp R
      by_cases hi : i = R
      · subst i; omega
      by_cases hij : i = j
      · subst i; omega
      rw [do' i hi hij]; exact hp i
    have hc := unrestrict hd eq close hG hf' (ht'.trans ht) hn hm pos' hex
    obtain ⟨P⟩ := transferred hc hj dr dj do'
    have req : Request G D s m b R ∅ :=
      ⟨hd,hG,hf,ht,hn,hm,hr,hp,hl,by simp,by simp,by simp⟩
    obtain ⟨c,hc',hc'',_⟩ := close req P
    exact ⟨c,hc',hc''⟩
  push Not at hp
  obtain ⟨R,hR⟩ := hp
  have hm' : 0 < m := by
    by_contra! h
    have := pos (by omega) R
    omega
  obtain ⟨hf',ht'⟩ := eraseZero (by omega : b R = 0) hf
  have hr : Fintype.card {i // i ≠ R} < Fintype.card I := by
    have := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨R⟩)
    rw [Fintype.card_subtype_compl (fun i => i = R),Fintype.card_subtype_eq]
    omega
  exact Realizes.omit R (by omega)
    (unrestrict hd eq close hG hf' (ht'.trans ht) hn hm (by omega) (by intro _ _; omega))

termination_by (Fintype.card V, Fintype.card I, (Fintype.card V)^2 - ∑ i, b i ^ 2)

decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact Prod.Lex.left _ _ (by omega) |
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)) |
    exact Prod.Lex.right _ (Prod.Lex.right _ (energyStep _ _ _ ht' ht hb))

end

end KX


-- Reduction to Close. The final proof at the end of the file will supply the descent argument.
open Finset SimpleGraph
namespace KX
def Good (D : ℕ) : Prop :=
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ D →
    (∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g (⊤ : SimpleGraph (Fin (D+1))))) →
    (D = 2 → ∀ C : G.ConnectedComponent, ∀ k : ℕ, 3 ≤ k → Odd k → IsEmpty (G.induce C.supp ≃g SimpleGraph.cycleGraph k)) →
    ∀ s m r : ℕ, Fintype.card V = D*s+m → m < D →
    (Odd D → r = D → m = 0 → ∀ C : G.ConnectedComponent, IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin D) (Fin D))) →
    ∀ b : Fin r → ℕ, (∀ j, 0 < b j) → ∑ j, b j = Fintype.card V →
    (∀ j, b j ≤ s+1) → (Finset.univ.filter fun j => b j = s+1).card ≤ m →
    ∀ (T : Finset V) (R : Fin r), T.card ≤ 2*(D-1) → (∀ x ∈ T, G.degree x + 2 ≤ D) →
    (T.Nonempty → D < r ∧ b R + 2 ≤ s ∧ ∀ j, b R ≤ b j) →
    ∃ I : Fin r → Finset V, OMA.S_prescribed_class_sizes_connected_max_degree_delta.IsBColoring G b I ∧ Disjoint (I R) T

def Descent : Prop := ∀ D, 2 ≤ D → (∀ q, 2 ≤ q → q < D → Good q) → Equity D → Close D

lemma finish (desc : Descent) : OMA.R_prescribed_class_sizes_connected_max_degree_delta_R1.H3 := by
  classical
  intro D hd ih heq V _ G _ hdeg hcl hcy s m r hn hm hbi b hp ht hcap hcnt T R hb hl hm'
  have hG : Clean G D := ⟨hdeg,hcl,fun e k hk ho C => hcy e C k hk ho⟩
  have eq : Equity D := by
    intro W _ _ H _ hc hn'
    exact heq H hc.degree hc.clique (fun e C k hk ho => hc.cycle e k hk ho C) hn'
  have hf := Fits.ofList (ht.trans hn) hcap hcnt
  have close : Close D := desc D hd ih eq
  have hr := unrestrict hd eq close hG hf ht hn hm (fun _ => hp)
    (fun ho h => hbi ho (by simpa using h))
  rcases T.eq_empty_or_nonempty with h|h
  · subst T
    obtain ⟨A,hA⟩ := hr.toB
    exact ⟨A,hA,by simp⟩
  obtain ⟨hlarge,hsmall,hmin⟩ := hm' h
  have req : Request G D s m b R T :=
    ⟨hd,hG,hf,ht,hn,hm,by simpa using hlarge,hp,hmin,hb,hl,fun _ => hsmall⟩
  exact (forbid close req hr).toB

end KX


-- A box records independent classes, disjoint but possibly leaving vertices uncovered.
open Finset SimpleGraph
namespace KX
section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}

def Allowed (R : I) (T : Finset V) (i : I) (x : V) : Prop :=
  i = R → x ∉ T

def Miss (G : SimpleGraph V) (x : V) (A : Finset V) : Prop :=
  ∀ y ∈ A, ¬ G.Adj x y

structure Box (G : SimpleGraph V) (R : I) (T : Finset V) where
  A : I → Finset V
  uniq : ∀ {i j x}, x ∈ A i → x ∈ A j → i = j
  ind : ∀ {i x y}, x ∈ A i → y ∈ A i → ¬G.Adj x y
  safe : ∀ {i x}, x ∈ A i → Allowed R T i x

end

namespace Box
section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}
variable (P : Box G R T)

def FreeAt (x : V) : Prop := ∀ i, x ∉ P.A i

abbrev Ready (i : I) (x : V) : Prop := Allowed R T i x ∧ Miss G x (P.A i)

def Arc (i j : I) : Prop := ∃ x ∈ P.A i, P.Ready j x

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}
variable (P : Box G R T)
variable [DecidableEq I] [DecidableEq V]

def Short (b : I → ℕ) (i : I) : Prop :=
  ∀ k, (P.A k).card + (if k = i then 1 else 0) = b k

def put (i : I) (x : V) (hx : P.FreeAt x) (hr : P.Ready i x) : Box G R T where
  A k := if k = i then insert x (P.A k) else P.A k
  uniq := by
    intro k l y hk hl
    have aux (a : I) (ha : y ∈ if a = i then insert x (P.A a) else P.A a) :
        (y = x ∧ a = i) ∨ y ∈ P.A a := by
      split at ha
      · exact (mem_insert.mp ha).imp_left (fun h => ⟨h,‹_›⟩)
      · exact .inr ha
    rcases aux k hk with ⟨rfl,h⟩|h
    · rcases aux l hl with ⟨_,e⟩|e
      · exact h.trans e.symm
      · exact (hx l e).elim
    · rcases aux l hl with ⟨rfl,_⟩|e
      · exact (hx k h).elim
      · exact P.uniq h e
  ind := by
    intro k y z hy hz
    split at hy
    · subst k
      rw [if_pos rfl] at hz
      rcases mem_insert.mp hy with rfl|h
      · rcases mem_insert.mp hz with rfl|g
        · exact fun e => e.ne rfl
        · exact hr.2 _ g
      · rcases mem_insert.mp hz with rfl|g
        · exact fun e => hr.2 _ h e.symm
        · exact P.ind h g
    · rw [if_neg ‹_›] at hz
      exact P.ind hy hz
  safe := by
    intro k y h
    split at h
    · subst k
      rcases mem_insert.mp h with rfl|e
      · exact hr.1
      · exact P.safe e
    · exact P.safe h

def drop (x : V) : Box G R T where
  A k := (P.A k).erase x
  uniq h g := P.uniq (mem_erase.mp h).2 (mem_erase.mp g).2
  ind h g := P.ind (mem_erase.mp h).2 (mem_erase.mp g).2
  safe h := P.safe (mem_erase.mp h).2

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}
variable (P : Box G R T)
variable  [DecidableEq V]

lemma free_drop (x : V) : (P.drop x).FreeAt x :=
  fun _ => notMem_erase _ _

lemma drop_of_ne (h : v ∈ P.A i) (hne : j ≠ i) : (P.drop v).A j = P.A j :=
  erase_eq_of_notMem fun hv => hne (P.uniq hv h)

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}
variable (P : Box G R T)
variable [DecidableEq I] [DecidableEq V]

lemma put_of_ne {hx : P.FreeAt v} {hr : P.Ready i v} (hne : j ≠ i) :
    (P.put i v hx hr).A j = P.A j := if_neg hne

lemma put_here {hx : P.FreeAt v} {hr : P.Ready i v} :
    (P.put i v hx hr).A i = insert v (P.A i) := if_pos rfl

lemma short_put {hx : P.FreeAt v} {hr : P.Ready i v} (hs : P.Short b i) :
    ∀ k, ((P.put i v hx hr).A k).card = b k := by
  intro k
  specialize hs k
  by_cases he : k = i
  · subst k
    rw [P.put_here,card_insert_of_notMem (hx _)]
    simpa using hs
  rw [P.put_of_ne he]
  simpa [he] using hs

lemma short_drop (hc : ∀ k, (P.A k).card = b k) (hv : v ∈ P.A i) :
    (P.drop v).Short b i := by
  intro k
  by_cases he : k = i
  · subst k
    rw [if_pos rfl]
    exact (card_erase_add_one hv).trans (hc i)
  rw [P.drop_of_ne hv he,if_neg he,add_zero,hc]

lemma full [Fintype I] [Fintype V] (hc : ∀ k, (P.A k).card = b k)
    (ht : ∑ k, b k = Fintype.card V) : Full G b R T := by
  have he : univ.biUnion P.A = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_biUnion (fun i _ j _ hij => disjoint_left.mpr fun x h g => hij (P.uniq h g)),
        card_univ]
    simp [hc,ht])
  have hex (v : V) : ∃ i, v ∈ P.A i := by
    have hv := mem_univ v
    rw [← he] at hv
    simpa using hv
  choose c h using hex
  refine ⟨c,fun u v adj eq => P.ind (eq ▸ h u : u ∈ P.A (c v)) (h v) adj,fun i => ?_,?_⟩
  · have eq : (univ.filter fun v => c v = i) = P.A i := by
      ext v
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun e => e ▸ h v, fun hv => P.uniq (h v) hv⟩
    rw [eq,hc]
  · exact fun x hx eq => P.safe (h x) eq hx

end

end Box

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}
variable [Fintype V] [DecidableEq V] [DecidableEq I]

def Near.box (N : Near G b R T) : Box G R T where
  A i := (univ.filter fun v => N.c v = i).erase N.hole
  uniq h g := (mem_filter.mp (mem_erase.mp h).2).2.symm.trans
    (mem_filter.mp (mem_erase.mp g).2).2
  ind h g adj := N.proper _ _ (mem_erase.mp h).1 (mem_erase.mp g).1 adj
    ((mem_filter.mp (mem_erase.mp h).2).2.trans (mem_filter.mp (mem_erase.mp g).2).2.symm)
  safe h eq ht := N.safe _ ht (mem_erase.mp h).1 ((mem_filter.mp (mem_erase.mp h).2).2.trans eq)

lemma Near.box_short (N : Near G b R T) : N.box.Short b R := N.sizes

end

namespace Box
section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}
variable  [DecidableEq V] [DecidableEq I]
variable (P : Box G R T)

def move (_i j : I) (x : V) (h : P.Ready j x) : Box G R T :=
  (P.drop x).put j x (P.free_drop x) ⟨h.1,fun y hy => h.2 y (mem_erase.mp hy).2⟩

lemma moved (hv : v ∈ P.A i) (hne : i ≠ j) (hr : P.Ready j v) :
    (P.move i j v hr).A i = (P.A i).erase v ∧
    (P.move i j v hr).A j = insert v (P.A j) ∧
    ∀ k, k ≠ i → k ≠ j → (P.move i j v hr).A k = P.A k := by
  unfold move
  refine ⟨put_of_ne _ hne, ?_,fun k hi hj => ?_⟩
  · rw [put_here, drop_of_ne _ hv hne.symm]
  · rw [put_of_ne _ hj, drop_of_ne _ hv hi]

lemma moved_short (hv : v ∈ P.A i) (hne : i ≠ j) (hr : P.Ready j v)
    (hs : P.Short b j) : (P.move i j v hr).Short b i := by
  obtain ⟨hi,hj,hk⟩ := P.moved hv hne hr
  intro k
  specialize hs k
  by_cases e : k = i
  · subst k
    rw [hi,if_pos rfl,card_erase_add_one hv]
    simpa [hne] using hs
  rw [if_neg e,add_zero]
  by_cases f : k = j
  · subst k
    rw [hj,card_insert_of_notMem (fun h => hne (P.uniq hv h))]
    simpa using hs
  rw [hk k e f]
  simpa [f] using hs

end

end Box

namespace Box
section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j : I} {u v : V}
variable  [DecidableEq V] [DecidableEq I]

lemma move_free (P : Box G R T) (hv : v ∈ P.A i) (hne : i ≠ j) (hr : P.Ready j v)
    (hu : P.FreeAt u) : (P.move i j v hr).FreeAt u := by
  have ne : u ≠ v := by rintro rfl; exact hu i hv
  obtain ⟨hi,hj,hk⟩ := P.moved hv hne hr
  intro k
  by_cases h : k = i
  · subst k; rw [hi]; exact fun hu' => hu _ (mem_erase.mp hu').2
  by_cases g : k = j
  · subst k; rw [hj]; exact fun hu' => hu _ ((mem_insert.mp hu').resolve_left ne)
  rw [hk k h g]
  exact hu k

end

end Box

end KX


-- A route to the short class witnesses a sequence of moves. The decreasing set of names avoids cycles.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j k : I} {u v : V} [DecidableEq I]
  {P Q : Box G R T} {S L : Finset I}

inductive Route (P : Box G R T) : Finset I → I → Prop
  | base {S : Finset I} : R ∈ S → Route P S R
  | step {S : Finset I} {i j : I} : i ∈ S → P.Arc i j → Route P (S.erase i) j → Route P S i

lemma Route.mem (h : P.Route S i) : i ∈ S := by
  cases h with
  | base h => exact h
  | step h _ _ => exact h

lemma Route.mono (h : P.Route S i) (sub : S ⊆ L) : P.Route L i := by
  induction h generalizing L with
  | base h => exact .base (sub h)
  | step h a _ ih => exact .step (sub h) a (ih (erase_subset_erase _ sub))

lemma Route.avoid (h : P.Route S i) (k : I) :
    P.Route (S.erase k) i ∨ P.Route S k := by
  induction h with
  | base h =>
    by_cases he : R = k
    · exact .inr (he ▸ Route.base h)
    exact .inl (.base (mem_erase.mpr ⟨he,h⟩))
  | @step S i j hi a p ih =>
    by_cases he : i = k
    · subst k; exact .inr (.step hi a p)
    rcases ih with h | h
    · exact .inl (.step (mem_erase.mpr ⟨he,hi⟩) a (by rwa [erase_right_comm]))
    exact .inr (h.mono (erase_subset _ _))

lemma Route.prepend (h : P.Route S j) (hi : i ∈ S) (a : P.Arc i j) : P.Route S i :=
  (h.avoid i).elim (fun e => .step hi a e) id

lemma Route.copy (h : P.Route S i) (ha : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → P.Arc k l → Q.Arc k l) :
    Q.Route S i := by
  induction h with
  | base h => exact .base h
  | step hi a p ih =>
    obtain ⟨hne,hj⟩ := mem_erase.mp p.mem
    exact .step hi (ha _ hi _ hj hne.symm a)
      (ih fun k hk l hl => ha _ (mem_erase.mp hk).2 _ (mem_erase.mp hl).2)

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j k : I} {u v : V} [DecidableEq I]
  {P Q : Box G R T} {S L : Finset I}
variable [DecidableEq V]

def Shift (P Q : Box G R T) (b : I → ℕ) (S : Finset I) (i : I) : Prop :=
  Q.Short b i ∧ (∀ v, P.FreeAt v → Q.FreeAt v) ∧
    (∀ j, j ∉ S → Q.A j = P.A j) ∧ Q.A i ⊆ P.A i

lemma Shift.prepend (h : P.Shift Q b (S.erase i) j) (hi : i ∈ S)
    (hj : j ∈ S.erase i) (hv : v ∈ P.A i) (hr : P.Ready j v) :
    ∃ L : Box G R T, P.Shift L b S i ∧ L.A i = (P.A i).erase v := by
  have ne := (mem_erase.mp hj).1.symm
  have eq := h.2.2.1 i (notMem_erase _ _)
  have hv' : v ∈ Q.A i := by rwa [eq]
  have hr' : Q.Ready j v := ⟨hr.1,fun y hy => hr.2 y (h.2.2.2 hy)⟩
  obtain ⟨ha,_,hc⟩ := Q.moved hv' ne hr'
  rw [eq] at ha
  refine ⟨_, ⟨Q.moved_short hv' ne hr' h.1,fun _ hu => Q.move_free hv' ne hr' (h.2.1 _ hu),
    fun k hk => ?_,ha ▸ ?_⟩, ha⟩
  · rw [hc _ (by rintro rfl; contradiction) (by rintro rfl; exact hk (mem_erase.mp hj).2)]
    exact h.2.2.1 _ (fun h' => hk (mem_erase.mp h').2)
  · exact erase_subset _ _

lemma Route.shift (h : P.Route S i) (hs : P.Short b R) : ∃ Q, P.Shift Q b S i := by
  induction h with
  | base h => exact ⟨P,hs,fun _ hv => hv,fun _ _ => rfl,Subset.refl _⟩
  | step hi a p ih =>
    obtain ⟨Q,hQ⟩ := ih
    obtain ⟨v,hv,hr⟩ := a
    obtain ⟨L,hL,_⟩ := hQ.prepend hi p.mem hv hr
    exact ⟨L,hL⟩

end

end Box

end KX


-- Maximize the number of accessible names. The payers are the vertices outside all accessible classes.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j k : I} {u v : V} [DecidableEq I] {P Q : Box G R T}
  {S L : Finset I}

lemma Route.trim (h : P.Route S i) (sub : ∀ j ∈ S, P.Route S j → j ∈ L) :
    P.Route L i := by
  induction h generalizing L with
  | base h => exact .base (sub _ h (.base h))
  | step hi a p ih =>
    apply Route.step (sub _ hi (.step hi a p)) a
    apply ih
    intro k hk r
    exact mem_erase.mpr ⟨(mem_erase.mp hk).1,
      sub _ (mem_erase.mp hk).2 (r.mono (erase_subset _ _))⟩

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j k : I} {u v : V} [DecidableEq I] {P Q : Box G R T}
  {S L : Finset I}
variable [Fintype I]

noncomputable def acc (P : Box G R T) : Finset I := by
  classical
  exact univ.filter (P.Route univ)

lemma mem_acc : i ∈ P.acc ↔ P.Route univ i := by classical simp [acc]

lemma route_acc (h : i ∈ P.acc) : P.Route P.acc i :=
  (mem_acc.mp h).trim fun _ _ hh => mem_acc.mpr hh

lemma root_mem (P : Box G R T) : R ∈ P.acc := mem_acc.mpr (.base (mem_univ _))

def Witness (P : Box G R T) (i : I) (x : V) : Prop :=
  x ∈ P.A i ∧ ∃ j, P.Ready j x ∧ P.Route (P.acc.erase i) j

lemma witness_of_acc (h : i ∈ P.acc) (hi : i ≠ R) : ∃ x, P.Witness i x := by
  cases route_acc h with
  | base _ => contradiction
  | step _ a p =>
    obtain ⟨x,hx,hr⟩ := a
    exact ⟨x,hx,_,hr,p⟩

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j k : I} {u v : V} [DecidableEq I] {P Q : Box G R T}
  {S L : Finset I}
variable [Fintype I]
variable [Fintype V] [DecidableEq V]

noncomputable def pay (P : Box G R T) : Finset V := univ \ P.acc.biUnion P.A

lemma mem_pay : v ∈ P.pay ↔ ∀ i ∈ P.acc, v ∉ P.A i := by simp [pay]

structure Worst (P : Box G R T) (b : I → ℕ) : Prop where
  short : P.Short b R
  total : ∑ k, b k = Fintype.card V
  no : ¬Full G b R T
  max : ∀ Q : Box G R T, Q.Short b R → Q.acc.card ≤ P.acc.card

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j k : I} {u v : V} [DecidableEq I] {P Q : Box G R T}
  {S L : Finset I}
variable [Fintype I]
variable [Fintype V]

lemma worst_exists (h : P.Short b R) (ht : ∑ k, b k = Fintype.card V)
    (hn : ¬Full G b R T) : ∃ Q : Box G R T, Q.Worst b := by
  classical
  have : Finite (Box G R T) := Finite.of_injective Box.A (by
    rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ he; cases he; rfl)
  let := Fintype.ofFinite (Box G R T)
  let W := univ.filter fun Q : Box G R T => Q.Short b R
  have hw : W.Nonempty := ⟨P,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨Q,hq,hmax⟩ := exists_max_image W (fun Q => Q.acc.card) hw
  exact ⟨Q,(mem_filter.mp hq).2,ht,hn,fun B hb => hmax B (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩

lemma Worst.transport (h : P.Worst b) (hQ : Q.Short b R) (hs : P.acc ⊆ Q.acc) :
    Q.Worst b ∧ P.acc = Q.acc := by
  have he := eq_of_subset_of_card_le hs (h.max Q hQ)
  exact ⟨⟨hQ,h.total,h.no,fun L hl => by rw [← he]; exact h.max L hl⟩,he⟩

end

section
variable {V I : Type} {G : SimpleGraph V} {R : I} {T : Finset V}
  {b : I → ℕ} {i j k : I} {u v : V} [DecidableEq I] {P Q : Box G R T}
  {S L : Finset I}
variable [Fintype I]
variable [Fintype V] [DecidableEq V]

lemma Worst.forbid (h : P.Worst b) (hv : P.FreeAt v) (hi : i ∈ P.acc)
    (hr : P.Ready i v) : False := by
  obtain ⟨Q,hQ⟩ := (route_acc hi).shift h.short
  have hf := hQ.2.1 v hv
  have hr' : Q.Ready i v := ⟨hr.1,fun y hy => hr.2 _ (hQ.2.2.2 hy)⟩
  exact h.no ((Q.put i v hf hr').full (Q.short_put hQ.1) h.total)

lemma Worst.contact (h : P.Worst b) (hv : v ∈ P.pay) (hi : i ∈ P.acc)
    (ha : Allowed R T i v) : ∃ x ∈ P.A i, G.Adj v x := by
  by_contra! hn
  have hr : P.Ready i v := ⟨ha,hn⟩
  apply h.forbid _ hi hr
  intro j hj
  have hacc := (mem_acc.mp hi).prepend (mem_univ j) ⟨v,hj,hr⟩
  exact mem_pay.mp hv _ (mem_acc.mpr hacc) hj

lemma Worst.solo (h : P.Worst b) (hv : P.FreeAt v) (ha : Allowed R T i v)
    (hw : P.Witness i u) (hs : ∀ x ∈ P.A i, G.Adj v x → x = u) : False := by
  obtain ⟨hu,j,hr,p⟩ := hw
  obtain ⟨Q,hQ⟩ := p.shift h.short
  have hi : i ∈ P.acc := mem_acc.mpr <|
    (p.mono (subset_univ _)).prepend (mem_univ i) ⟨u,hu,hr⟩
  obtain ⟨L,hL,he⟩ := hQ.prepend hi p.mem hu hr
  have hf := hL.2.1 v hv
  have hr' : L.Ready i v := by
    refine ⟨ha, ?_⟩
    rw [he]
    intro x hx adj
    exact (mem_erase.mp hx).1 (hs x (mem_erase.mp hx).2 adj)
  exact h.no ((L.put i v hf hr').full (L.short_put hL.1) h.total)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u : V} {i j : I} {P Q : Box G R T}

def cnt (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (A : Finset V) : ℕ :=
  (A.filter (G.Adj v)).card

end

section
variable {V I : Type}  [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u : V} {i j : I} {P Q : Box G R T}

lemma cnt_pos {A : Finset V} : 0 < cnt G v A ↔ ∃ x ∈ A, G.Adj v x := by
  simp [cnt,card_pos,Finset.Nonempty]

lemma cnt_one {A : Finset V} (he : cnt G v A = 1) (hu : u ∈ A) (ha : G.Adj v u) :
    ∀ z ∈ A, G.Adj v z → z = u :=
  fun _ hz hz' => card_le_one.mp he.le _ (mem_filter.mpr ⟨hz,hz'⟩) _ (mem_filter.mpr ⟨hu,ha⟩)

end

namespace Box
section
variable {V I : Type}
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u : V} {i j : I} {P Q : Box G R T}

lemma disj (P : Box G R T) (S : Finset I) : (S : Set I).PairwiseDisjoint P.A :=
  fun _ _ _ _ hij => disjoint_left.mpr fun _ h g => hij (P.uniq h g)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u : V} {i j : I} {P Q : Box G R T}

lemma split_degree (P : Box G R T) (v : V) :
    cnt G v P.pay + ∑ i ∈ P.acc, cnt G v (P.A i) = G.degree v := by
  let f (i : I) := (P.A i).filter (G.Adj v)
  let B := P.pay.filter (G.Adj v)
  have hd : (P.acc : Set I).PairwiseDisjoint f :=
    fun _ _ _ _ hij => disjoint_left.mpr fun _ h g =>
      hij (P.uniq (mem_filter.mp h).1 (mem_filter.mp g).1)
  have hh : Disjoint B (P.acc.biUnion f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact mem_pay.mp (mem_filter.mp hx).1 i hi (mem_filter.mp h).1
  have hu : B ∪ P.acc.biUnion f = G.neighborFinset v := by
    ext x
    simp only [B,f,mem_union,mem_filter,mem_biUnion,mem_pay,G.mem_neighborFinset]
    by_cases h : ∃ i ∈ P.acc, x ∈ P.A i
    · obtain ⟨i,hi,hx⟩ := h
      exact ⟨fun h => h.elim And.right (by rintro ⟨_,_,_,h⟩; exact h),
        fun e => .inr ⟨i,hi,hx,e⟩⟩
    push Not at h
    exact ⟨fun h => h.elim And.right (by rintro ⟨_,_,_,h⟩; exact h),fun e => .inl ⟨h,e⟩⟩
  change B.card + ∑ i ∈ P.acc, (f i).card = _
  rw [← card_biUnion hd,← card_union_of_disjoint hh,hu,G.card_neighborFinset_eq_degree]

lemma Worst.bound (w : P.Worst b) (req : Request G D s m b R T) (hv : v ∈ P.pay) :
    cnt G v P.pay + P.acc.card ≤ D ∧
    (v ∈ T → cnt G v P.pay + P.acc.card < D) ∧
    (cnt G v P.pay + P.acc.card = D → ∀ i ∈ P.acc, cnt G v (P.A i) = 1) := by
  have hdeg := P.split_degree v
  have hl := (G.degree_le_maxDegree v).trans req.clean.degree
  by_cases ht : v ∈ T
  · have hd := req.low v ht
    have hb : ∑ _ ∈ P.acc.erase R, 1 ≤ ∑ i ∈ P.acc.erase R, cnt G v (P.A i) :=
      sum_le_sum fun i hi => cnt_pos.mpr (w.contact hv (mem_erase.mp hi).2
        (fun he => ((mem_erase.mp hi).1 he).elim))
    rw [← add_sum_erase _ _ P.root_mem] at hdeg
    simp only [sum_const, smul_eq_mul,mul_one] at hb
    have := card_erase_add_one P.root_mem
    omega
  have he (i) (hi : i ∈ P.acc) : 1 ≤ cnt G v (P.A i) :=
    cnt_pos.mpr (w.contact hv hi (fun _ => ht))
  have hh := sum_le_sum he
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  refine ⟨by omega,fun h => (ht h).elim,fun heq i hi => ?_⟩
  exact ((sum_eq_sum_iff_of_le he).mp (by simp only [sum_const,smul_eq_mul,mul_one]; omega) i hi).symm

end

end Box

namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u : V} {i j : I} {P Q : Box G R T}

lemma Worst.hole (w : P.Worst b) : ∃ v, P.FreeAt v := by
  have hc : (∑ k, (P.A k).card) + 1 = Fintype.card V := by
    have ht := sum_congr (s₁ := univ) rfl fun i _ => w.short i
    rw [sum_add_distrib, w.total] at ht
    simpa using ht
  obtain ⟨v,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion P.A).card < (univ : Finset V).card by
      rw [card_univ,card_biUnion (P.disj _)]; omega)
  exact ⟨v,fun k hk => hv.2 (mem_biUnion.mpr ⟨k,mem_univ _,hk⟩)⟩

lemma free_pay (h : P.FreeAt v) : v ∈ P.pay := mem_pay.mpr fun k _ => h k

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u : V} {i j : I} {P Q : Box G R T}

lemma Worst.acc_le (w : P.Worst b) (req : Request G D s m b R T) :
    P.acc.card ≤ D := by
  obtain ⟨v,hv⟩ := w.hole
  have := (w.bound req (free_pay hv)).1
  omega

lemma Worst.thin (w : P.Worst b) (req : Request G D s m b R T) (he : P.acc.card = D)
    (hv : v ∈ P.pay) : v ∉ T ∧ (∀ i ∈ P.acc, cnt G v (P.A i) = 1) ∧ Miss G v P.pay := by
  obtain ⟨h,h',h''⟩ := w.bound req hv
  refine ⟨fun hT => by have := h' hT; omega,h'' (by omega),?_⟩
  intro x hx adj
  have hh := cnt_pos.mpr (show ∃ y ∈ P.pay, G.Adj v y from ⟨x,hx,adj⟩)
  omega

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u : V} {i j : I} {P Q : Box G R T}

lemma other_pay (hi : i ∉ P.acc) (hv : v ∈ P.A i) : v ∈ P.pay := by
  exact mem_pay.mpr fun j hj h => hi ((P.uniq h hv) ▸ hj)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

structure Swap (P Q : Box G R T) (i : I) (x v : V) : Prop where
  was : x ∈ P.A i
  vacant : P.FreeAt v
  here : Q.A i = insert v ((P.A i).erase x)
  other : ∀ k, k ≠ i → Q.A k = P.A k
  free : Q.FreeAt x

end

section
variable {V I : Type}   [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma swap (hs : P.Short b R) (hx : x ∈ P.A i) (hv : P.FreeAt v)
    (ha : Allowed R T i v) (hm : ∀ y ∈ P.A i, G.Adj v y → y = x) :
    ∃ Q, Q.Short b R ∧ P.Swap Q i x v := by
  have hf : (P.drop x).FreeAt v := fun k h => hv k (mem_erase.mp h).2
  have hr : (P.drop x).Ready i v :=
    ⟨ha,fun y h e => (mem_erase.mp h).1 (hm y (mem_erase.mp h).2 e)⟩
  let Q := (P.drop x).put i v hf hr
  have hh : Q.A i = insert v ((P.A i).erase x) := put_here _
  have ho (k) (hk : k ≠ i) : Q.A k = P.A k :=
    (put_of_ne _ hk).trans (P.drop_of_ne hx hk)
  have he : v ≠ x := by rintro rfl; exact hv _ hx
  refine ⟨Q,fun k => ?_,hx,hv,hh,ho,fun k => ?_⟩
  · by_cases hk : k = i
    · subst k
      rw [hh,card_insert_of_notMem (show v ∉ (P.A i).erase x from hf i),card_erase_add_one hx]
      exact hs i
    rw [ho _ hk]; exact hs k
  · by_cases hk : k = i
    · subst k; simp [hh,he.symm]
    rw [ho _ hk]
    exact fun h => hk (P.uniq h hx)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Worst.expose (w : P.Worst b) (hv : v ∈ P.pay)
    (hi : ∀ y ∈ P.pay, P.FreeAt y → Miss G y P.pay) :
    ∃ Q : Box G R T, Q.Worst b ∧ Q.FreeAt v ∧ Q.acc = P.acc ∧
      (∀ i ∈ P.acc, Q.A i = P.A i) ∧ Q.pay = P.pay := by
  by_cases h : P.FreeAt v
  · exact ⟨P,w,h,rfl,fun _ _ => rfl,rfl⟩
  unfold FreeAt at h
  push Not at h
  obtain ⟨i,hiv⟩ := h
  have hni : i ∉ P.acc := fun h' => mem_pay.mp hv i h' hiv
  obtain ⟨u,hu⟩ := w.hole
  obtain ⟨Q,hQ,sw⟩ := swap w.short hiv hu (fun e => (hni (e.symm ▸ P.root_mem)).elim)
    (fun y hy e => (hi u (free_pay hu) hu y (other_pay hni hy) e).elim)
  have eq (k) (hk : k ∈ P.acc) : Q.A k = P.A k :=
    sw.other k (by rintro rfl; contradiction)
  have sub : P.acc ⊆ Q.acc := by
    intro k hk
    apply mem_acc.mpr
    apply Route.mono _ (subset_univ P.acc)
    apply (route_acc hk).copy
    intro i hi j hj _ arc
    unfold Arc Ready at *
    rw [eq _ hi,eq _ hj]
    exact arc
  obtain ⟨w',e⟩ := w.transport hQ sub
  refine ⟨Q,w',sw.free,e.symm,eq,?_⟩
  ext y
  rw [mem_pay,mem_pay,← e]
  exact forall_congr' fun i => forall_congr' fun h => by rw [eq i h]

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Worst.hard_swap (w : P.Worst b) (hv : P.FreeAt v) (ha : v ∉ T)
    (one : ∀ i ∈ P.acc, cnt G v (P.A i) = 1) (hi : i ∈ P.acc) (hx : x ∈ P.A i)
    (he : G.Adj v x) : ∃ Q : Box G R T, Q.Worst b ∧ P.Swap Q i x v ∧ Q.acc = P.acc := by
  obtain ⟨Q,hQ,sw⟩ := swap w.short hx hv (fun _ => ha) (cnt_one (one i hi) hx he)
  have protect (k) (hk : k ∈ P.acc) (u) (hw : P.Witness k u) : ¬G.Adj v u :=
    fun adj => w.solo hv (fun _ => ha) hw (cnt_one (one k hk) hw.1 adj)
  have sub : P.acc ⊆ Q.acc := by
    intro k hk
    apply mem_acc.mpr
    refine Route.mono (L := univ) ?_ (subset_univ P.acc)
    have hroute := route_acc hk
    clear hk
    generalize hS : P.acc = S at hroute
    have sub : S ⊆ P.acc := hS.symm.subset
    clear hS
    induction hroute with
    | base h => exact .base h
    | @step S k j h a p ih =>
      obtain ⟨u,hu,hr⟩ := a
      have hn := protect k (sub h) u ⟨hu,j,hr,p.mono (erase_subset_erase _ sub)⟩
      refine .step h ⟨u,?_,hr.1,?_⟩ (ih ((erase_subset _ _).trans sub))
      · by_cases e : k = i
        · subst k
          rw [sw.here]
          exact mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,hu⟩)
        rwa [sw.other k e]
      · by_cases e : j = i
        · subst j
          rw [sw.here]
          intro y hy adj
          rcases mem_insert.mp hy with rfl|g
          · exact hn adj.symm
          · exact hr.2 y (mem_erase.mp g).2 adj
        rw [sw.other j e]
        exact hr.2
  obtain ⟨ww,eq⟩ := w.transport hQ sub
  exact ⟨Q,ww,sw,eq.symm⟩

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Swap.remain (h : P.Swap Q i x v) (he : Q.acc = P.acc)
    (hu : u ∈ P.pay) (hne : u ≠ v) : u ∈ Q.pay := by
  apply mem_pay.mpr
  rw [he]
  intro k hk
  have h' := mem_pay.mp hu k hk
  by_cases e : k = i
  · subst k
    rw [h.here]
    simp [h',hne]
  rw [h.other _ e]; exact h'

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Worst.unique_at_zero (w : P.Worst b) (req : Request G D s m b R T)
    (he : P.acc.card = D) (hi : i ∈ P.acc) (hx : x ∈ P.A i)
    (hv : v ∈ P.pay) (hu : u ∈ P.pay) (h₁ : G.Adj v x) (h₂ : G.Adj u x) : v = u := by
  obtain ⟨Q,hQ,hv',ha,hs,hpay⟩ := w.expose hv (fun y hy _ => (w.thin req he hy).2.2)
  have he' : Q.acc.card = D := by rw [ha,he]
  have hi' : i ∈ Q.acc := by rwa [ha]
  have hx' : x ∈ Q.A i := by rwa [hs i hi]
  obtain ⟨ht,hc,_⟩ := hQ.thin req he' (free_pay hv')
  obtain ⟨L,hL,sw,e⟩ := hQ.hard_swap hv' ht hc hi' hx' h₁
  by_contra hn
  have hxu := sw.remain e (hpay.symm ▸ hu) (Ne.symm hn)
  exact (hL.thin req (by rw [e,he']) hxu).2.2 x (free_pay sw.free) h₂

lemma Worst.acc_lt (w : P.Worst b) (req : Request G D s m b R T) :
    P.acc.card < D := by
  refine lt_of_le_of_ne (w.acc_le req) ?_
  intro he
  have hsmall : P.acc.card < (univ : Finset I).card := by rw [card_univ,he]; exact req.many
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hjR : j ≠ R := by rintro rfl; exact hj P.root_mem
  have f (v) (hv : v ∈ P.A j) : ∃ x ∈ P.A R, G.Adj v x :=
    w.contact (other_pay hj hv) P.root_mem (fun _ => (w.thin req he (other_pay hj hv)).1)
  obtain ⟨u,_⟩ := w.hole
  have : Nonempty V := ⟨u⟩
  choose! g hg hg' using f
  have card : (P.A j).card ≤ (P.A R).card :=
    card_le_card_of_injOn g hg (by
      intro v hv u hu eq
      exact w.unique_at_zero req he P.root_mem (hg v hv) (other_pay hj hv)
        (other_pay hj hu) (hg' v hv) (by rw [eq]; exact hg' u hu))
  have h := w.short j
  have h' := w.short R
  simp [hjR] at h h'
  have := req.least j
  omega

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {P : Box G R T}

noncomputable def rest (P : Box G R T) : Finset I := univ \ P.acc

end

section
variable {V I : Type}  [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {P : Box G R T}

lemma mem_rest {i : I} : i ∈ P.rest ↔ i ∉ P.acc := by simp [rest]

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {P : Box G R T}

lemma Worst.total_pay (w : P.Worst b) : P.pay.card = (∑ i ∈ P.rest, b i) + 1 := by
  have he : (∑ i ∈ P.acc, (P.A i).card) + 1 = ∑ i ∈ P.acc, b i := by
    have h := sum_congr (s₁ := P.acc) rfl fun i _ => w.short i
    rw [sum_add_distrib] at h
    simpa [P.root_mem] using h
  have hle := card_le_univ (P.acc.biUnion P.A)
  rw [card_biUnion (P.disj _)] at hle
  have hh : (∑ i ∈ P.rest, b i) + (∑ i ∈ P.acc, b i) = ∑ i, b i :=
    sum_sdiff (subset_univ _)
  unfold pay
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_biUnion (P.disj _)]
  have ht := w.total
  omega

end

section
variable {V I : Type} [Fintype V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {P : Box G R T}

lemma Request.pos_scale (req : Request G D s m b R T) : 0 < s := by
  have he : Fintype.card I ≤ ∑ i, b i := by
    simpa using (sum_le_sum (s := univ) (f := fun _ => (1 : ℕ)) (g := b) (fun i _ => req.pos i))
  have := req.order
  have := req.total
  have := req.many
  have := req.rem
  by_contra! h
  have : s = 0 := by omega
  subst s; simp at *; omega

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {P : Box G R T}

lemma Worst.more (w : P.Worst b) (req : Request G D s m b R T) :
    D - P.acc.card < P.rest.card := by
  unfold rest
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have := w.acc_lt req
  have := req.many
  omega

lemma Worst.truncated (w : P.Worst b) (req : Request G D s m b R T) :
    (D - P.acc.card)*s < ∑ i ∈ P.rest, min (b i) s := by
  by_cases h : b R < s
  · have hlt : ∑ i ∈ P.acc, min (b i) s < ∑ _ ∈ P.acc, s :=
      sum_lt_sum (fun _ _ => min_le_right _ _) ⟨R,P.root_mem,by omega⟩
    rw [sum_const,smul_eq_mul] at hlt
    have hh : (∑ i ∈ P.rest, min (b i) s) + (∑ i ∈ P.acc, min (b i) s) =
        ∑ i, min (b i) s := sum_sdiff (subset_univ _)
    rw [Nat.sub_mul]
    have := req.fits.mass
    have := Nat.mul_le_mul_right s (w.acc_le req)
    omega
  have he (i) : min (b i) s = s := min_eq_right ((not_lt.mp h).trans (req.least i))
  simp only [he,sum_const,smul_eq_mul]
  exact Nat.mul_lt_mul_of_pos_right (w.more req) (Request.pos_scale req)

lemma Worst.surplus (w : P.Worst b) (req : Request G D s m b R T) :
    (D-P.acc.card)*s + (P.rest.filter fun i => b i = s+1).card + 2 ≤ P.pay.card := by
  have he : (∑ i ∈ P.rest, b i) = (∑ i ∈ P.rest, min (b i) s) +
      (P.rest.filter fun i => b i = s+1).card := by
    rw [← Nat.cast_id (P.rest.filter fun i => b i = s+1).card,← sum_boole,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := req.fits.cap i
    split <;> omega
  have := w.truncated req
  rw [w.total_pay,he]
  omega

end

end Box

end KX


-- A saturated obstruction on the payer side is represented by a regular connected set with symmetry and a chromatic obstruction.
open Finset SimpleGraph
namespace KX
section
variable {V : Type} {G : SimpleGraph V} {q : ℕ} {H B K : Finset V} {z v x : V}

def Joined (G : SimpleGraph V) (H : Finset V) : Prop :=
  ∀ (p : V → Prop), (∃ v ∈ H, p v) →
    (∀ v ∈ H, p v → ∀ u ∈ H, G.Adj v u → p u) → ∀ u ∈ H, p u

def Sealed (G : SimpleGraph V) (B H : Finset V) : Prop :=
  ∀ v ∈ H, ∀ u ∈ B, G.Adj v u → u ∈ H

lemma Joined.contain (h : Joined G H) (hs : Sealed G B K)
    (hb : H ⊆ B) (hv : v ∈ H) (hk : v ∈ K) : H ⊆ K :=
  fun u hu => h (· ∈ K) ⟨v,hv,hk⟩ (fun x _ hx y hy => hs x hx y (hb hy)) u hu

end

section
variable {V : Type} {G : SimpleGraph V} {q : ℕ} {H B K : Finset V} {z v x : V}
variable [DecidableEq V] [DecidableRel G.Adj]

structure Rigid (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (H : Finset V) : Prop where
  nonempty : H.Nonempty
  regular : ∀ v ∈ H, cnt G v H = q
  joined : Joined G H
  survive : ∀ v ∈ H, Joined G (H.erase v)
  chrom : ∀ c : V → Fin q, ∃ u ∈ H, ∃ v ∈ H, G.Adj u v ∧ c u = c v
  transitive : ∀ u ∈ H, ∀ v ∈ H, ∃ e : Equiv.Perm V, e u = v ∧
    (∀ x, x ∉ H → e x = x) ∧ (∀ x ∈ H, ∀ y ∈ H, G.Adj (e x) (e y) ↔ G.Adj x y)

end

section
variable {V : Type} {G : SimpleGraph V} {q : ℕ} {H B K : Finset V} {z v x : V}
variable  [DecidableRel G.Adj]

lemma cnt_mono (h : H ⊆ B) : cnt G v H ≤ cnt G v B := card_le_card (filter_subset_filter _ h)

lemma cnt_sat (h : H ⊆ B) (he : cnt G v B ≤ cnt G v H) (hx : x ∈ B)
    (ha : G.Adj v x) : x ∈ H := by
  have eq := eq_of_subset_of_card_le (filter_subset_filter (G.Adj v) h) he
  exact (mem_filter.mp (eq.symm ▸ (mem_filter.mpr ⟨hx,ha⟩ : x ∈ B.filter (G.Adj v)) :
    x ∈ H.filter (G.Adj v))).1

end

section
variable {V : Type} {G : SimpleGraph V} {q : ℕ} {H B K : Finset V} {z v x : V}
variable [DecidableEq V] [DecidableRel G.Adj]

lemma Rigid.sat (h : Rigid G q H) (hb : H ⊆ B) (hm : ∀ v ∈ B, cnt G v B ≤ q) :
    Sealed G B H :=
  fun _ hv _ hx a => cnt_sat hb ((hm _ (hb hv)).trans (h.regular _ hv).ge) hx a

lemma Rigid.unique (h : Rigid G q H) (hk : Rigid G q K)
    (hb : H ⊆ B) (hb' : K ⊆ B) (hm : ∀ v ∈ B, cnt G v B ≤ q)
    (hv : v ∈ H) (hv' : v ∈ K) : H = K :=
  Subset.antisymm (h.joined.contain (hk.sat hb' hm) hb hv hv')
    (hk.joined.contain (h.sat hb hm) hb' hv' hv)

lemma Rigid.twoStep (h : Rigid G q H) (hq : 2 ≤ q) (f : V → V)
    (hs : ∀ v ∈ H, ∀ u ∈ H, G.Adj v u → ∀ x ∈ H, G.Adj v x → f u = f x) :
    ∃ a, ∀ u ∈ H, f u = a := by
  obtain ⟨u,hu⟩ := h.nonempty
  by_cases he : ∀ x ∈ H, ∀ y ∈ H, G.Adj x y → f x = f y
  · exact ⟨f u,h.joined (fun x => f x = f u) ⟨u,hu,rfl⟩
      (fun x hx g y hy adj => (he x hx y hy adj).symm.trans g)⟩
  push Not at he
  obtain ⟨x,hx,y,hy,adj,ne⟩ := he
  let pair (u a b : V) := f u = a ∧ ∀ w ∈ H, G.Adj u w → f w = b
  have hop (a b : V) (v : V) (hv : v ∈ H) (h : pair v a b) (w : V) (hw : w ∈ H)
      (ad : G.Adj v w) : pair w b a :=
    ⟨h.2 w hw ad,fun t ht e => (hs w hw t ht e v hv ad.symm).trans h.1⟩
  have hall := h.joined (fun v => pair v (f x) (f y) ∨ pair v (f y) (f x))
    ⟨x,hx,.inl ⟨rfl,fun t ht e => hs x hx t ht e y hy adj⟩⟩
    (fun v hv h w hw ad => h.elim
      (fun g => .inr (hop _ _ v hv g w hw ad)) (fun g => .inl (hop _ _ v hv g w hw ad)))
  let c (v) : Fin q := if f v = f x then ⟨0,by omega⟩ else ⟨1,by omega⟩
  obtain ⟨v,hv,w,hw,a,e⟩ := h.chrom c
  rcases hall v hv with g|g
  · have hv' := g.1
    have hw' := g.2 w hw a
    simp [c,hv',hw',Ne.symm ne] at e
  · have hv' := g.1
    have hw' := g.2 w hw a
    simp [c,hv',hw',Ne.symm ne] at e

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L B B' X Y H K : Finset V} {z v u x : V}

def Broken (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (B L X : Finset V) : Prop :=
  ∀ y ∈ X, ∀ u ∈ L, ∃ F ⊆ L, u ∈ F ∧ Joined G F ∧
    ∃ w ∈ F, cnt G w (insert y B) < q

lemma Broken.avoid (h : Broken G q B L X) (hk : Rigid G q K) (hx : x ∈ X)
    (hsub : L ⊆ B') (hb : B' ⊆ insert x B) (hK : K ⊆ B')
    (hg : ∀ v ∈ B', cnt G v B' ≤ q) : Disjoint K L := by
  apply Finset.disjoint_left.mpr
  intro u hu hL
  obtain ⟨F,hF,hfu,hj,w,hw,hlt⟩ := h x hx u hL
  have he := hj.contain (hk.sat hK hg) (hF.trans hsub) hfu hu
  exact (not_le.mpr hlt) ((hk.regular _ (he hw)).ge.trans (cnt_mono (hK.trans hb)))

lemma Rigid.damage (h : Rigid G q H) (hb : H ⊆ B) (hm : ∀ v ∈ B, cnt G v B ≤ q)
    (hv : v ∈ H) (hx : ∀ y ∈ X, ∃ w ∈ H, G.Adj v w ∧ ¬ G.Adj w y) :
    Broken G q (B.erase v) (H.erase v) X := by
  intro y hy u hu
  obtain ⟨w,hw,ha,hn⟩ := hx y hy
  refine ⟨_,Subset.refl _,hu,h.survive v hv,w,mem_erase.mpr ⟨ha.ne.symm,hw⟩,?_⟩
  have he : (insert y (B.erase v)).filter (G.Adj w) = (B.filter (G.Adj w)).erase v := by
    rw [filter_insert,if_neg hn,filter_erase]
  unfold cnt
  rw [he]
  have hcard := card_erase_add_one (mem_filter.mpr ⟨hb hv,ha.symm⟩)
  have hi := hm w (hb hw)
  unfold cnt at hi
  omega

lemma Broken.grow (h : Broken G q B L X)
    (g : Broken G q (B.erase v) (H.erase v) X) (hB : B' = insert x (B.erase v))
    (hxy : Y ⊆ X) (hn : ∀ w ∈ L ∪ H.erase v, ¬ G.Adj w x) :
    Broken G q B' (L ∪ H.erase v) Y := by
  intro y hy u hu
  have ht (w) (hw : w ∈ L ∪ H.erase v) :
      cnt G w (insert y B') = cnt G w (insert y (B.erase v)) := by
    unfold cnt
    rw [hB,insert_comm,filter_insert,if_neg (hn w hw)]
  rcases mem_union.mp hu with hu'|hu'
  · obtain ⟨F,hF,hfu,hj,w,hw,hlt⟩ := h y (hxy hy) u hu'
    refine ⟨F,hF.trans subset_union_left,hfu,hj,w,hw,?_⟩
    rw [ht w (mem_union_left _ (hF hw))]
    exact lt_of_le_of_lt (cnt_mono (insert_subset_insert y (erase_subset _ _))) hlt
  · obtain ⟨F,hF,hfu,hj,w,hw,hlt⟩ := g y (hxy hy) u hu'
    refine ⟨F,hF.trans subset_union_right,hfu,hj,w,hw,?_⟩
    rw [ht w (mem_union_right _ (hF hw))]
    exact hlt

structure Process (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (S : Finset V → Finset V → Prop) : Prop where
  separate : ∀ {B X}, S B X → Disjoint B X
  independent : ∀ {B X}, S B X → ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y
  bound : ∀ {B X}, S B X → ∀ v ∈ B, cnt G v B ≤ q
  contact : ∀ {B X H}, S B X → Rigid G q H → H ⊆ B → ∀ v ∈ H, cnt G v X = 1
  advance : ∀ {B X H v x}, S B X → Rigid G q H → H ⊆ B → v ∈ H → x ∈ X →
    G.Adj v x → S (insert x (B.erase v)) (insert v (X.erase x)) ∧
      ∃ K, Rigid G q K ∧ K ⊆ insert x (B.erase v) ∧ x ∈ K

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L B B' X Y H K : Finset V} {z v u x : V}
variable {S : Finset V → Finset V → Prop} {X₀ : Finset V}

lemma Process.block (p : Process G q S) (hq : 0 < q)
    (h0 : ∀ x ∈ X₀, ∀ y ∈ X₀, ¬G.Adj x y)
    (n : ℕ) : ∀ B X L H v, (X ∩ X₀).card = n → S B X →
      L ⊆ B → Broken G q B L (X ∩ X₀) →
      (∀ u ∈ X, u ∉ X₀ → ∀ w ∈ B, G.Adj u w → w ∈ L ∨ w ∈ X₀) →
      Rigid G q H → H ⊆ B → Disjoint H L → v ∈ H → v ∉ X₀ →
      (∀ y ∈ X ∩ X₀, ∃ w ∈ H, G.Adj v w ∧ ¬G.Adj w y) → False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B X L H v he s hL broken prev hH hb dis hv hv0 bad
    obtain ⟨x,hx,adj⟩ := cnt_pos.mp (by rw [p.contact s hH hb v hv]; decide : 0 < cnt G v X)
    have hx0 : x ∈ X₀ := by
      by_contra hn
      exact Finset.disjoint_left.mp dis hv ((prev x hx hn v (hb hv) adj.symm).resolve_right hv0)
    let C := insert x (B.erase v)
    let Y := insert v (X.erase x)
    obtain ⟨s',K,hK,hc,hkx⟩ := p.advance s hH hb hv hx adj
    have hm := p.bound s'
    have hx' : x ∈ X ∩ X₀ := mem_inter.mpr ⟨hx,hx0⟩
    have hLC : L ⊆ C := fun w hw => mem_insert_of_mem (mem_erase.mpr
      ⟨by rintro rfl;exact Finset.disjoint_left.mp dis hv hw,hL hw⟩)
    have hHC : H.erase v ⊆ C :=
      (erase_subset_erase v hb).trans (subset_insert _ _)
    have hl := broken.avoid hx' (hk := hK) hLC (insert_subset_insert _ (erase_subset _ _)) hc hm
    have damaged := hH.damage hb (p.bound s) hv bad
    have hh := damaged.avoid (hk := hK) hx' hHC (Subset.refl C) hc hm
    have hdis : Disjoint K (L ∪ H.erase v) := Finset.disjoint_union_right.mpr ⟨hl,hh⟩
    have hn (w) (hw : w ∈ L ∪ H.erase v) : ¬ G.Adj w x :=
      fun e => Finset.disjoint_left.mp hdis
        (hK.sat hc hm x hkx w ((union_subset hLC hHC) hw) e.symm) hw
    have heq : Y ∩ X₀ = (X ∩ X₀).erase x := by
      ext y
      simp only [Y,mem_inter,mem_insert,mem_erase]
      constructor
      · rintro ⟨rfl|h,hy⟩
        · contradiction
        exact ⟨h.1,h.2,hy⟩
      · rintro ⟨hy,hg,ht⟩
        exact ⟨.inr ⟨hy,hg⟩,ht⟩
    have hlt : (Y ∩ X₀).card < n := by rw [heq,← he]; exact card_erase_lt_of_mem hx'
    obtain ⟨w,hw,hwx⟩ := cnt_pos.mp (by rw [hK.regular x hkx]; exact hq : 0 < cnt G x K)
    have hw0 : w ∉ X₀ := fun h => h0 x hx0 w h hwx
    refine ih _ hlt C Y (L ∪ H.erase v) K w rfl s' (union_subset hLC hHC)
      (broken.grow damaged rfl (by rw [heq]; exact erase_subset _ _) hn) ?_
      hK hc hdis hw hw0 (fun y hy => ⟨x,hkx,hwx.symm,h0 x hx0 y (mem_inter.mp hy).2⟩)
    intro u hu hu0 z hz a
    rcases mem_insert.mp hz with rfl|hz'
    · exact .inr hx0
    rcases mem_insert.mp hu with rfl|hu'
    · exact .inl (mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp hz').1,
        hH.sat hb (p.bound s) _ hv z (mem_erase.mp hz').2 a⟩))
    exact (prev u (mem_erase.mp hu').2 hu0 z (mem_erase.mp hz').2 a).imp_left (mem_union_left _)

lemma Process.common (p : Process G q S) (hq : 2 ≤ q) (s : S B X)
    (h : Rigid G q H) (hb : H ⊆ B) : ∃ x ∈ X, ∀ v ∈ H, G.Adj v x := by
  classical
  obtain ⟨r,hr⟩ := h.nonempty
  have : Nonempty V := ⟨r⟩
  have each (v) (hv : v ∈ H) : ∃ x ∈ X, G.Adj v x :=
    cnt_pos.mp (by rw [p.contact s h hb v hv]; decide)
  choose! f hf ha using each
  have every (v) (hv : v ∈ H) : ∃ y ∈ X, ∀ w ∈ H, G.Adj v w → G.Adj w y := by
    by_contra! hh
    exact p.block (by omega) (p.independent s) _ B X ∅ H v rfl s (empty_subset _)
      (by simp [Broken]) (fun u hu hu' => (hu' hu).elim) h hb (disjoint_empty_right _)
      hv (Finset.disjoint_left.mp (p.separate s) (hb hv))
      (fun y hy => hh y (mem_inter.mp hy).1)
  have same (v) (hv : v ∈ H) (u) (hu : u ∈ H) (a : G.Adj v u)
      (w) (hw : w ∈ H) (e : G.Adj v w) : f u = f w := by
    obtain ⟨y,hy,he⟩ := every v hv
    have h₁ := cnt_one (p.contact s h hb u hu) hy (he u hu a) _ (hf u hu) (ha u hu)
    have h₂ := cnt_one (p.contact s h hb w hw) hy (he w hw e) _ (hf w hw) (ha w hw)
    exact h₁.trans h₂.symm
  obtain ⟨y,hy⟩ := h.twoStep hq f same
  exact ⟨y,hy r hr ▸ hf r hr,fun v hv => hy v hv ▸ ha v hv⟩

lemma Process.size (p : Process G q S) (hq : 2 ≤ q) (s : S B X)
    (h : Rigid G q H) (hb : H ⊆ B) : H.card = q+1 := by
  obtain ⟨v,hv⟩ := h.nonempty
  obtain ⟨x,hx,ha⟩ := p.common hq s h hb
  have s' := (p.advance s h hb hv hx (ha v hv)).1
  have hl : cnt G v H ≤ (H.erase v).card := by
    apply card_le_card
    intro u hu
    exact mem_erase.mpr ⟨(mem_filter.mp hu).2.ne.symm,(mem_filter.mp hu).1⟩
  have hu : (H.erase v).card ≤ cnt G x (insert x (B.erase v)) := by
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_insert_of_mem (erase_subset_erase v hb hu),
      (ha u (mem_erase.mp hu).2).symm⟩
  have he := p.bound s' x (mem_insert_self _ _)
  have := h.regular v hv
  have := card_erase_add_one hv
  omega

lemma Rigid.clique (h : Rigid G q H) (hs : H.card = q+1) {u v} (hu : u ∈ H)
    (hv : v ∈ H) (hne : u ≠ v) : G.Adj u v := by
  have hh : H.filter (G.Adj u) = H.erase u := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm,(mem_filter.mp hx).1⟩
    · change (H.erase u).card ≤ cnt G u H
      rw [h.regular u hu]
      have := card_erase_add_one hu
      omega
  exact (mem_filter.mp (hh.symm ▸ mem_erase.mpr ⟨hne.symm,hv⟩ : v ∈ H.filter (G.Adj u))).2

end

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H : Finset V}

structure Same (P Q : Box G R T) (b : I → ℕ) : Prop where
  worst : Q.Worst b
  acc : Q.acc = P.acc
  classes : ∀ i ∈ P.acc, Q.A i = P.A i
  pay : Q.pay = P.pay

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H : Finset V}

lemma Worst.same (w : P.Worst b) (hs : Q.Short b R)
    (eq : ∀ k ∈ P.acc, Q.A k = P.A k) : P.Same Q b := by
  have sub : P.acc ⊆ Q.acc := by
    intro k hk
    apply mem_acc.mpr
    apply Route.mono _ (subset_univ P.acc)
    apply (route_acc hk).copy
    intro i hi j hj _ arc
    unfold Arc Ready
    rw [eq _ hi,eq _ hj]
    exact arc
  obtain ⟨w',e⟩ := w.transport hs sub
  refine ⟨w',e.symm,eq,?_⟩
  ext y
  rw [mem_pay,mem_pay,← e]
  exact forall_congr' fun i => forall_congr' fun h => by rw [eq i h]

lemma Same.trans {L : Box G R T} (h : P.Same Q b) (g : Q.Same L b) : P.Same L b :=
  ⟨g.worst,g.acc.trans h.acc,fun k hk => (g.classes k (h.acc.symm ▸ hk)).trans (h.classes k hk),
    g.pay.trans h.pay⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H : Finset V}

lemma Worst.rotate (w : P.Worst b) (h : Rigid G q H) (hb : H ⊆ P.pay)
    (hm : ∀ v ∈ P.pay, cnt G v P.pay ≤ q) (hu : u ∈ H) (hf : P.FreeAt u)
    (hv : v ∈ H) : ∃ Q : Box G R T, P.Same Q b ∧ Q.FreeAt v := by
  obtain ⟨e,he,fix,adj⟩ := h.transitive u hu v hv
  have stay (x) (hx : x ∈ H) : e x ∈ H := by
    by_contra hn
    exact hn ((e.injective (fix _ hn)).symm ▸ hx)
  have unchanged (i) (hi : i ∈ P.acc) (x) (hx : x ∈ P.A i) : e x = x :=
    fix x (fun h => mem_pay.mp (hb h) i hi hx)
  have proper (i) (x y) (hx : x ∈ P.A i) (hy : y ∈ P.A i) (a : G.Adj (e x) (e y)) : False := by
    by_cases hi : i ∈ P.acc
    · rw [unchanged i hi x hx,unchanged i hi y hy] at a
      exact P.ind hx hy a
    by_cases px : x ∈ H <;> by_cases py : y ∈ H
    · exact P.ind hx hy ((adj x px y py).mp a)
    · rw [fix _ py] at a
      exact py (h.sat hb hm _ (stay _ px) _ (other_pay hi hy) a)
    · rw [fix _ px] at a
      exact px (h.sat hb hm _ (stay _ py) _ (other_pay hi hx) a.symm)
    · rw [fix _ px,fix _ py] at a
      exact P.ind hx hy a
  let Q : Box G R T := {
    A := fun i => (P.A i).image e
    uniq := by
      intro i j x hx hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact P.uniq ha (by obtain ⟨b,hb,heq⟩ := mem_image.mp hy; exact e.injective heq ▸ hb)
    ind := by
      intro i x y hx hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact proper i a b ha hb
    safe := by
      intro i x hx eq
      subst i
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      rw [unchanged R P.root_mem _ ha]
      exact P.safe ha rfl }
  refine ⟨Q,w.same ?_ ?_,fun i hx => ?_⟩
  · intro i
    unfold Q
    simp only [card_image_of_injective _ e.injective]
    exact w.short i
  · intro i hi
    exact image_congr (unchanged i hi) |>.trans image_id
  · obtain ⟨a,ha,hav⟩ := mem_image.mp hx
    exact hf i (e.injective (hav.trans he.symm) ▸ ha)

lemma Worst.hard_expose (w : P.Worst b) (hq : 0 < q) (h : Rigid G q H) (hb : H ⊆ P.pay)
    (hm : ∀ v ∈ P.pay, cnt G v P.pay ≤ q) (hv : v ∈ H) :
    ∃ Q : Box G R T, P.Same Q b ∧ Q.FreeAt v := by
  classical
  obtain ⟨u,hu⟩ := w.hole
  by_cases he : ∃ x ∈ H, P.FreeAt x
  · obtain ⟨x,hx,hf⟩ := he
    exact w.rotate h hb hm hx hf hv
  push Not at he
  have used (x) (hx : x ∈ H) : ∃ i, x ∈ P.A i := by
    by_contra! hn
    exact he x hx hn
  have ha : ∃ x ∈ H, ∃ i, x ∈ P.A i ∧ Miss G u (P.A i) := by
    by_contra! hn
    let A := P.pay.filter (G.Adj u)
    have hle : Fintype.card A ≤ Fintype.card (Fin q) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact hm u (free_pay hu)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    have block (x) (hx : x ∈ H) : ∃ y : A, ∃ i, x ∈ P.A i ∧ y.val ∈ P.A i := by
      obtain ⟨i,hi⟩ := used x hx
      have hh := hn x hx i hi
      unfold Miss at hh
      push Not at hh
      obtain ⟨y,hy,hadj⟩ := hh
      have hg : i ∉ P.acc := fun h' => mem_pay.mp (hb hx) i h' hi
      exact ⟨⟨y,mem_filter.mpr ⟨other_pay hg hy,hadj⟩⟩,i,hi,hy⟩
    choose y hy using block
    let c (x : V) := if hx : x ∈ H then e (y x hx) else (⟨0,hq⟩ : Fin q)
    obtain ⟨a,ha,b,hb,adj,eq⟩ := h.chrom c
    simp only [c,dif_pos ha,dif_pos hb] at eq
    obtain ⟨i,hi,h₁⟩ := hy a ha
    obtain ⟨j,hj,h₂⟩ := hy b hb
    rw [e.injective eq] at h₁
    exact P.ind (P.uniq h₁ h₂ ▸ hi : a ∈ P.A j) hj adj
  obtain ⟨x,hx,i,hi,hmiss⟩ := ha
  have hg : i ∉ P.acc := fun h' => mem_pay.mp (hb hx) i h' hi
  obtain ⟨Q,hs,sw⟩ := swap w.short hi hu
    (fun eq => (hg (eq.symm ▸ P.root_mem)).elim) (fun y hy a => (hmiss y hy a).elim)
  have same := w.same hs (fun k hk => sw.other _ (by rintro rfl; contradiction))
  obtain ⟨L,hs',hL⟩ := same.worst.rotate h (by rw [same.pay]; exact hb)
    (by rw [same.pay]; exact hm) hx sw.free hv
  exact ⟨L,same.trans hs',hL⟩

end

end Box

end KX


-- Minimize the number of rigid obstructions subject to maximum access.
open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B C : Finset V}

noncomputable def blocks (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : Finset V) :
    Finset (Finset V) := by
  classical
  exact B.powerset.filter (Rigid G q)

end

section
variable {V I : Type}  [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B C : Finset V}

lemma mem_blocks : H ∈ blocks G q B ↔ H ⊆ B ∧ Rigid G q H := by
  classical simp [blocks]

lemma forced (h : Rigid G q H) (hb : H ⊆ B) (hv : v ∈ H)
    (hx : x ∉ B) (hc : C = insert x (B.erase v)) (hm : ∀ w ∈ C, cnt G w C ≤ q)
    (hl : (blocks G q B).card ≤ (blocks G q C).card) :
    (blocks G q C).card = (blocks G q B).card ∧ ∃ K ∈ blocks G q C, x ∈ K := by
  classical
  have hH := mem_blocks.mpr ⟨hb,h⟩
  have hne : x ≠ v := by rintro rfl; exact hx (hb hv)
  have sub (K) (hk : K ∈ blocks G q C) (hn : x ∉ K) : K ∈ (blocks G q B).erase H := by
    obtain ⟨hs,hr⟩ := mem_blocks.mp hk
    rw [hc] at hs
    have ht : K ⊆ B.erase v := by
      intro u hu
      rcases mem_insert.mp (hs hu) with rfl|hh
      · contradiction
      exact hh
    exact mem_erase.mpr ⟨by rintro rfl; exact notMem_erase _ _ (ht hv),
      mem_blocks.mpr ⟨ht.trans (erase_subset _ _),hr⟩⟩
  have hlt := card_erase_lt_of_mem hH
  obtain ⟨K,hk,hxk⟩ := exists_mem_notMem_of_card_lt_card (hlt.trans_le hl)
  have hx' : x ∈ K := by by_contra hn; exact hxk (sub _ hk hn)
  refine ⟨le_antisymm ?_ hl,K,hk,hx'⟩
  have hs : blocks G q C ⊆ insert K ((blocks G q B).erase H) := by
    intro A ha
    by_cases hh : x ∈ A
    · obtain ⟨ha',ra⟩ := mem_blocks.mp ha
      obtain ⟨hk',rk⟩ := mem_blocks.mp hk
      exact mem_insert.mpr (.inl (ra.unique rk ha' hk' hm hh hx'))
    exact mem_insert_of_mem (sub A ha hh)
  have hh := card_le_card hs
  rw [card_insert_of_notMem hxk,card_erase_add_one hH] at hh
  exact hh

end

namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B C : Finset V}

structure Best (P : Box G R T) (b : I → ℕ) (q : ℕ) : Prop extends P.Worst b where
  min : ∀ Q : Box G R T, Q.Worst b → (blocks G q P.pay).card ≤ (blocks G q Q.pay).card

lemma Worst.best (w : P.Worst b) (q : ℕ) : ∃ Q : Box G R T, Q.Best b q ∧ Q.acc.card = P.acc.card := by
  classical
  have : Finite (Box G R T) := Finite.of_injective Box.A (by
    rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ he; cases he; rfl)
  let _ := Fintype.ofFinite (Box G R T)
  let W := univ.filter fun Q : Box G R T => Q.Worst b
  have hw : W.Nonempty := ⟨P,mem_filter.mpr ⟨mem_univ _,w⟩⟩
  obtain ⟨Q,hq,hmin⟩ := exists_min_image W (fun Q => (blocks G q Q.pay).card) hw
  have h := (mem_filter.mp hq).2
  exact ⟨Q,⟨h,fun A ha => hmin A (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩,
    le_antisymm (w.max Q h.short) (h.max P w.short)⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B C : Finset V}

lemma Swap.pay_eq (sw : P.Swap Q i x v) (hi : i ∈ P.acc) (he : Q.acc = P.acc) :
    Q.pay = insert x (P.pay.erase v) := by
  ext y
  by_cases hy : y = x
  · subst y
    exact iff_of_true (free_pay sw.free) (mem_insert_self _ _)
  rw [mem_insert,or_iff_right hy,mem_erase]
  constructor
  · intro h
    have hi' := mem_pay.mp h i (he.symm ▸ hi)
    rw [sw.here] at hi'
    refine ⟨fun eq => hi' (mem_insert.mpr (.inl eq)),mem_pay.mpr fun j hj hg => ?_⟩
    by_cases hh : j = i
    · subst j; exact hi' (mem_insert_of_mem (mem_erase.mpr ⟨hy,hg⟩))
    exact mem_pay.mp h j (he.symm ▸ hj) (by rwa [sw.other j hh])
  · exact fun h => sw.remain he h.2 h.1

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B C : Finset V}

lemma Worst.deg (w : P.Worst b) (req : Request G D s m b R T) (eq : q + P.acc.card = D) :
    ∀ v ∈ P.pay, cnt G v P.pay ≤ q := by
  intro x hx
  have := (w.bound req hx).1
  omega

lemma Worst.rigid (w : P.Worst b) (req : Request G D s m b R T)
    (eq : q + P.acc.card = D) (h : Rigid G q H) (hb : H ⊆ P.pay) (hv : v ∈ H) :
    v ∉ T ∧ ∀ i ∈ P.acc, cnt G v (P.A i) = 1 := by
  have hh := (h.regular _ hv).ge.trans (cnt_mono hb)
  obtain ⟨_,ht,he⟩ := w.bound req (hb hv)
  exact ⟨fun hin => by have := ht hin; omega,he (by omega)⟩

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B X : Finset V}

lemma Best.advance (w : P.Best b q) (req : Request G D s m b R T)
    (eq : q + P.acc.card = D) (h : Rigid G q H) (hb : H ⊆ P.pay) (hv : v ∈ H)
    (hi : i ∈ P.acc) (hx : x ∈ P.A i) (ha : G.Adj v x) :
    ∃ Q : Box G R T, Q.Best b q ∧ Q.acc = P.acc ∧ Q.pay = insert x (P.pay.erase v) ∧
      Q.A i = insert v ((P.A i).erase x) ∧ (∀ j ∈ P.acc, j ≠ i → Q.A j = P.A j) ∧
      ∃ K, Rigid G q K ∧ K ⊆ Q.pay ∧ x ∈ K := by
  have hq : 0 < q := by have := w.toWorst.acc_lt req; omega
  obtain ⟨E,hs,hf⟩ := w.toWorst.hard_expose hq h hb (w.toWorst.deg req eq) hv
  have hE := hs.worst
  have he : q + E.acc.card = D := by rw [hs.acc,eq]
  obtain ⟨ht,hone⟩ := hE.rigid req he h (by rw [hs.pay]; exact hb) hv
  have hi' : i ∈ E.acc := hs.acc.symm ▸ hi
  obtain ⟨Q,hQ,sw,e⟩ := hE.hard_swap hf ht hone hi' (by rwa [hs.classes i hi]) ha
  have heq := e.trans hs.acc
  have hp := sw.pay_eq hi' e
  rw [hs.pay] at hp
  obtain ⟨hcard,K,hK,hxK⟩ := forced h hb hv (fun hg => mem_pay.mp hg i hi hx)
    hp (hQ.deg req (by rw [heq,eq])) (w.min Q hQ)
  refine ⟨Q,⟨hQ,fun L hl => hcard.le.trans (w.min L hl)⟩,heq,hp,?_,
    fun j hj hn => (sw.other j hn).trans (hs.classes j hj),K,
    (mem_blocks.mp hK).2,(mem_blocks.mp hK).1,hxK⟩
  rw [sw.here,hs.classes i hi]

def stage (G : SimpleGraph V) [DecidableRel G.Adj] (D q : ℕ) (b : I → ℕ)
    (R : I) (T : Finset V) (i : I) (B X : Finset V) : Prop :=
  ∃ P : Box G R T, P.Best b q ∧ q + P.acc.card = D ∧ i ∈ P.acc ∧ B = P.pay ∧ X = P.A i

lemma process (req : Request G D s m b R T) (i : I) (q : ℕ) :
    Process G q (stage G D q b R T i) := by
  constructor
  · rintro _ _ ⟨P,w,eq,hi,rfl,rfl⟩
    exact Finset.disjoint_left.mpr fun _ h => mem_pay.mp h i hi
  · rintro _ _ ⟨P,w,eq,hi,rfl,rfl⟩ _ hx _ hy
    exact P.ind hx hy
  · rintro _ _ ⟨P,w,eq,hi,rfl,rfl⟩
    exact w.toWorst.deg req eq
  · rintro _ _ H ⟨P,w,eq,hi,rfl,rfl⟩ h hb v hv
    exact (w.toWorst.rigid req eq h hb hv).2 i hi
  · rintro _ _ H v x ⟨P,w,eq,hi,rfl,rfl⟩ h hb hv hx ha
    obtain ⟨Q,hQ,he,hp,hx',_,hK⟩ := w.advance req eq h hb hv hi hx ha
    exact ⟨⟨Q,hQ,by rw [he,eq],he.symm ▸ hi,hp.symm,hx'.symm⟩,by rwa [hp] at hK⟩

lemma Best.common (w : P.Best b q) (req : Request G D s m b R T)
    (eq : q + P.acc.card = D) (hq : 2 ≤ q) (h : Rigid G q H) (hb : H ⊆ P.pay)
    (hi : i ∈ P.acc) : ∃ x ∈ P.A i, ∀ v ∈ H, G.Adj v x :=
  (process req i q).common hq ⟨P,w,eq,hi,rfl,rfl⟩ h hb

lemma Best.disjoint_contacts (w : P.Best b q) (req : Request G D s m b R T)
    (eq : q + P.acc.card = D) (hq : 2 ≤ q) (h : Rigid G q H) (hb : H ⊆ P.pay)
    (hi : i ∈ P.acc) (hj : j ∈ P.acc) (hne : j ≠ i)
    {y : V} (hx : x ∈ P.A i) (hy : y ∈ P.A j)
    (hx' : ∀ v ∈ H, G.Adj v x) (hy' : ∀ v ∈ H, G.Adj v y) : G.Adj x y := by
  obtain ⟨v,hv⟩ := h.nonempty
  obtain ⟨u,hu,hadj⟩ := cnt_pos.mp (by rw [h.regular v hv];omega : 0 < cnt G v H)
  obtain ⟨Q,w',e,hp,_,ho,K,hK,hc,hxK⟩ := w.advance req eq h hb hv hi hx (hx' v hv)
  have e' : q + Q.acc.card = D := by rw [e,eq]
  have hu' : u ∈ Q.pay := by
    rw [hp]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm,hb hu⟩)
  have huK := hK.sat hc (w'.toWorst.deg req e') _ hxK _ hu' (hx' u hu).symm
  have hj' : j ∈ Q.acc := e.symm ▸ hj
  obtain ⟨z,hz,hz'⟩ := w'.common req e' hq hK hc hj'
  have one := (w'.toWorst.rigid req e' hK hc huK).2 j hj'
  have hzY := cnt_one one (by rwa [ho j hj hne] : y ∈ Q.A j) (hy' u hu) _ hz (hz' u huK)
  exact hzY ▸ hz' x hxK

end

end Box

section
variable {V I : Type} [Fintype V] [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B X : Finset V}

lemma Clean.noLargeClique (h : Clean G D) (hcard : H.card = D+1)
    (hcl : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y) : False := by
  let e : Fin (D+1) ≃ H := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  refine h.clique.noEmbedding h.degree (by simp) connected_top
    { toFun := fun i => (e i).val
      inj' := fun _ _ he => e.injective (Subtype.ext he)
      map_rel_iff' := ?_ }
  intro i j
  change G.Adj (e i).val (e j).val ↔ i ≠ j
  exact ⟨fun a he => a.ne (by rw [he]),fun ne => hcl _ (e i).property _ (e j).property
    (fun he => ne (e.injective (Subtype.ext he)))⟩

end

namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B X : Finset V}

lemma Best.clean (w : P.Best b q) (req : Request G D s m b R T)
    (eq : q + P.acc.card = D) (hq : 2 ≤ q) (h : Rigid G q H) (hb : H ⊆ P.pay) :
    False := by
  classical
  obtain ⟨v,hv⟩ := h.nonempty
  have : Nonempty V := ⟨v⟩
  have hsize := (process req R q).size hq ⟨P,w,eq,P.root_mem,rfl,rfl⟩ h hb
  choose! f hf adj using fun i hi => w.common req eq hq h hb (i := i) hi
  let A := P.acc.image f
  have hcard : A.card = P.acc.card :=
    card_image_of_injOn fun i hi j hj he => P.uniq (he ▸ hf i hi : f j ∈ P.A i) (hf j hj)
  have hd : Disjoint H A := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_pay.mp (hb hx) i hi (hf i hi)
  have cross (x) (hx : x ∈ H) (y) (hy : y ∈ A) : G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact adj i hi x hx
  apply req.clean.noLargeClique (H := H ∪ A)
  · rw [card_union_of_disjoint hd,hcard,hsize]
    omega
  intro x hx y hy hn
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact h.clique hsize hx hy hn
  · exact cross x hx y hy
  · exact (cross y hy x hx).symm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact w.disjoint_contacts req eq hq h hb hi hj (by rintro rfl; contradiction)
    (hf i hi) (hf j hj) (adj i hi) (adj j hj)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {V W : Type} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}

lemma Joined.image {S : Finset W} (h : Joined H S) (f : W → V)
    (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) : Joined G (S.image f) := by
  intro p h0 hs u hu
  obtain ⟨v,hv,hv'⟩ := h0
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  exact h (fun i => p (f i)) ⟨x,hx,hv'⟩
    (fun i hi hp j hj ha => hs _ (mem_image_of_mem _ hi) hp _ (mem_image_of_mem _ hj) (hf i j ha))
    y hy

end

section
variable {V W : Type} [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}

lemma Joined.all (h : H.Preconnected) : Joined H univ := by
  intro p h0 hs u _
  obtain ⟨v,_,hv⟩ := h0
  have aux : ∀ {x y : W}, H.Walk x y → p x → p y := by
    intro x y w
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun hx => ih (hs _ (mem_univ _) hx _ (mem_univ _) e)
  exact aux (h v u).some hv

end

section
variable {V W : Type} [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}

lemma rigid_image [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : H ↪g G) (reg : ∀ w, H.degree w = q) (conn : H.Preconnected)
    (del : ∀ x, Joined H (univ.erase x))
    (no : ∀ c : W → Fin q, ∃ x y, H.Adj x y ∧ c x = c y)
    (rot : ∀ x y : W, ∃ e : Equiv.Perm W, e x = y ∧ ∀ a b, H.Adj (e a) (e b) ↔ H.Adj a b) :
    Rigid G q (univ.image f) := by
  have map' : ∀ x y, H.Adj x y → G.Adj (f x) (f y) := fun _ _ => f.map_rel_iff.mpr
  refine ⟨univ_nonempty.image _,?_,(Joined.all conn).image _ map',?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    have he : (univ.image f).filter (G.Adj (f x)) = (H.neighborFinset x).image f := by
      ext u
      constructor
      · intro h
        obtain ⟨hy,ha⟩ := mem_filter.mp h
        obtain ⟨y,_,rfl⟩ := mem_image.mp hy
        exact mem_image_of_mem _ ((H.mem_neighborFinset x y).mpr (f.map_rel_iff.mp ha))
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),map' x y ((H.mem_neighborFinset _ _).mp hy)⟩
    unfold cnt
    rw [he,card_image_of_injective _ f.injective,card_neighborFinset_eq_degree,reg]
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    rw [← image_erase f.injective univ x]
    exact (del x).image _ map'
  · intro c
    obtain ⟨x,y,h,e⟩ := no (c ∘ f)
    exact ⟨f x,mem_image_of_mem _ (mem_univ _),f y,mem_image_of_mem _ (mem_univ _),map' x y h,e⟩
  · intro u hu v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    obtain ⟨e,he,ha⟩ := rot x y
    let ι : W ↪ V := ⟨f,f.injective⟩
    have hh (a) : e.viaEmbedding ι (f a) = f (e a) := e.viaEmbedding_apply ι a
    refine ⟨e.viaEmbedding ι,by rw [hh,he],?_,?_⟩
    · intro z hz
      apply e.viaEmbedding_apply_of_notMem
      rintro ⟨a,rfl⟩
      exact hz (mem_image_of_mem _ (mem_univ a))
    · intro a ha' b hb'
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha'
      obtain ⟨b,_,rfl⟩ := mem_image.mp hb'
      rw [hh,hh,f.map_rel_iff,f.map_rel_iff,ha]

lemma top_image [DecidableRel G.Adj] (f : (⊤ : SimpleGraph (Fin (q+1))) ↪g G) :
    Rigid G q (univ.image f) := by
  apply rigid_image f (by simp) connected_top.preconnected
  · intro x p h hs y hy
    obtain ⟨a,ha,hp⟩ := h
    by_cases e : a = y
    · exact e ▸ hp
    exact hs a ha hp y hy e
  · intro c
    by_contra! hn
    have inj : Function.Injective c := fun a b e =>
      by_contra fun h => hn a b h e
    have := Fintype.card_le_of_injective c inj
    simp at this
  · intro x y
    exact ⟨Equiv.swap x y,by simp, fun a b => by simp⟩

lemma cycle_image [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n) (ho : Odd n)
    (f : cycleGraph n ↪g G) : Rigid G 2 (univ.image f) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let rot (x : Fin (k+3)) := Equiv.addRight x
  have map' (x a b : Fin (k+3)) :
      (cycleGraph _).Adj (rot x a) (rot x b) ↔ (cycleGraph _).Adj a b := by
    simp [rot,cycleGraph_adj,add_sub_add_right_eq_sub]
  apply rigid_image f (fun _ => cycleGraph_degree_three_le) cycleGraph_preconnected
  · intro x
    let g (i : Fin (k+2)) := rot x i.succ
    have hg : univ.image g = univ.erase x := by
      ext y
      simp only [mem_image,mem_erase,mem_univ,true_and,and_true]
      constructor
      · rintro ⟨i,rfl⟩
        simp [g,rot]
      · intro he
        obtain ⟨i,hi⟩ := Fin.eq_succ_of_ne_zero (sub_ne_zero.mpr he)
        exact ⟨i,by change i.succ + x = y; rw [← hi, sub_add_cancel]⟩
    rw [← hg]
    apply (Joined.all (pathGraph_preconnected (k+2))).image g
    intro i j a
    apply (map' _ _ _).mpr
    apply pathGraph_le_cycleGraph
    simpa [pathGraph_adj] using a
  · intro c
    by_contra! hn'
    have hcol : (cycleGraph (k+3)).Colorable 2 := ⟨Coloring.mk c (fun {i j} e => hn' i j e)⟩
    have hh := hcol.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd _ (by omega) ho] at hh
    norm_num at hh
  · intro x y
    exact ⟨rot (y-x), by change x+(y-x)=y; abel,map' _⟩

end

section
variable {V W : Type}  [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}
variable  [DecidableRel G.Adj]

lemma degree_in (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (v : (B : Set V)) :
    (G.induce (B : Set V)).degree v = cnt G v.val B := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun u _ => u.val) ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨u.property,((G.induce (B : Set V)).mem_neighborFinset v u).mp hu⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro u hu
    exact ⟨⟨u,(mem_filter.mp hu).1⟩,((G.induce (B : Set V)).mem_neighborFinset v _).mpr (mem_filter.mp hu).2,rfl⟩

end

section
variable {V W : Type} [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}
variable  [DecidableRel G.Adj]

lemma clean_induced {B : Finset V} (hd : ∀ x ∈ B, cnt G x B ≤ q)
    (h : ∀ H ⊆ B, Rigid G q H → False) : Clean (G.induce (B : Set V)) q := by
  refine ⟨maxDegree_le_of_forall_degree_le _ _ ?_,?_,?_⟩
  · intro v; rw [degree_in]; exact hd v.val v.property
  · intro C
    constructor
    intro e
    let f := (Embedding.induce (G := G) (B : Set V)).comp
      ((Embedding.induce C.supp).comp e.symm.toEmbedding)
    apply h _ _ (top_image f)
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact (e.symm u).val.property
  · rintro rfl n hn ho C
    constructor
    intro e
    let f := (Embedding.induce (G := G) (B : Set V)).comp
      ((Embedding.induce C.supp).comp e.symm.toEmbedding)
    apply h _ _ (cycle_image hn ho f)
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact (e.symm u).val.property

end

namespace Box
section
variable {V W : Type} [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}
variable [Fintype V] [DecidableRel G.Adj]
variable {I : Type} [Fintype I] [DecidableEq I] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {P : Box G R T}

lemma Best.induce (w : P.Best b q) (req : Request G D s m b R T)
    (eq : q + P.acc.card = D) (hq : 2 ≤ q) : Clean (G.induce (P.pay : Set V)) q :=
  clean_induced (w.toWorst.deg req eq) (fun _ hb h => w.clean req eq hq h hb)

end

end Box

end KX


-- The one-color payer case. Use the symmetry of the obstruction and the structure of the boundary.
open Finset SimpleGraph
namespace KX
section
variable {V : Type}   {G : SimpleGraph V}
    {X B C U S : Finset V} {u v x y : V}

lemma cluster (G : SimpleGraph V) (hv : v ∈ U) :
    ∃ C ⊆ U, v ∈ C ∧ Joined G C ∧ Sealed G U C := by
  classical
  let Reach (x : V) := ∀ p : V → Prop, p v →
    (∀ a ∈ U, p a → ∀ b ∈ U, G.Adj a b → p b) → p x
  let C := U.filter Reach
  have hs : Sealed G U C := fun a ha b hb adj => mem_filter.mpr ⟨hb,
    fun p h t => t a (mem_filter.mp ha).1 ((mem_filter.mp ha).2 p h t) b hb adj⟩
  have hv' : v ∈ C := mem_filter.mpr ⟨hv,fun _ h _ => h⟩
  have propagate (p : V → Prop) (h : p v) (hp : ∀ a ∈ C, p a → ∀ b ∈ C, G.Adj a b → p b)
      (x) (hx : x ∈ C) : p x := by
    refine ((mem_filter.mp hx).2 (fun z => z ∈ C ∧ p z) ⟨hv',h⟩ ?_).2
    exact fun a _ ha b hb adj => ⟨hs _ ha.1 _ hb adj,hp _ ha.1 ha.2 _ (hs _ ha.1 _ hb adj) adj⟩
  refine ⟨C,filter_subset _ _,hv',?_,hs⟩
  intro p h hp
  obtain ⟨x,hx,he⟩ := h
  by_cases a : p v
  · exact propagate p a hp
  exact (propagate (fun z => ¬p z) a
    (fun u hu h v hv e hv' => h (hp v hv hv' u hu e.symm)) x hx he).elim

end

section
variable {V : Type}  [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S : Finset V} {u v x y : V}

lemma rigid_pair (h : G.Adj u v) : Rigid G 1 {u,v} := by
  have ne := h.ne
  have adj : G.Adj v u := h.symm
  have join (A : Finset V) (ha : A ⊆ ({u,v} : Finset V)) : Joined G A := by
    intro p h0 hs x hx
    obtain ⟨y,hy,hp⟩ := h0
    by_cases e : y = x
    · exact e ▸ hp
    apply hs y hy hp x hx
    have h₁ := ha hx
    have h₂ := ha hy
    simp at h₁ h₂
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> first | contradiction | assumption
  refine ⟨by simp,?_,join _ (Subset.refl _),fun _ _ => join _ (erase_subset _ _),?_,?_⟩
  · intro z hz
    simp at hz
    rcases hz with rfl|rfl <;> simp [cnt,filter_insert,filter_singleton,h,adj]
  · intro c
    exact ⟨u,by simp,v,by simp,h,Subsingleton.elim _ _⟩
  · intro a ha b hb
    refine ⟨Equiv.swap a b,by simp,fun z hz => Equiv.swap_apply_of_ne_of_ne
      (fun e => hz (e.symm ▸ ha)) (fun e => hz (e.symm ▸ hb)),?_⟩
    intro i hi j hj
    simp at ha hb hi hj
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [h,adj]

lemma rigid_pair_neighbor (h : Rigid G 1 C) (hx : x ∈ C) :
    ∃ y ∈ C, G.Adj x y := cnt_pos.mp (by rw [h.regular x hx];decide)

end

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S : Finset V} {u v x y : V}

structure Region (G : SimpleGraph V) (U C : Finset V) : Prop where
  sub : C ⊆ U
  join : Joined G C
  closed : Sealed G U C

def Bond (G : SimpleGraph V) (A : Finset V) (u v : V) : Prop :=
  u ∈ A ∧ v ∈ A ∧ G.Adj u v

end

section
variable {V : Type}   {G : SimpleGraph V}
    {X B C U S : Finset V} {u v x y : V}

lemma Bond.symm (h : Bond G B u v) : Bond G B v u := ⟨h.2.1,h.1,h.2.2.symm⟩

end

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S : Finset V} {u v x y : V}

structure Wheel (G : SimpleGraph V) [DecidableRel G.Adj] (C U : Finset V)
    (F : Finset V → Finset V → Prop) : Prop where
  reg : Region G U C
  part : ∀ {B X}, F B X → B ∪ X = U
  sep : ∀ {B X}, F B X → Disjoint B X
  bound : ∀ {B X}, F B X → ∀ u ∈ B, cnt G u B ≤ 1
  contact : ∀ {B X u v}, F B X → Bond G B u v → cnt G u X = 1
  shift : ∀ {B X u v x}, F B X → Bond G B u v → u ∈ C → x ∈ X → G.Adj u x →
    F (insert x (B.erase u)) (insert u (X.erase x)) ∧ ∃ y, Bond G (insert x (B.erase u)) x y

end

namespace Wheel
section
variable {V : Type}  [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S : Finset V} {u v x y : V}
variable {F : Finset V → Finset V → Prop}

lemma mate (w : Wheel G C U F) (h : F B X) (e : Bond G B u v)
    (hx : x ∈ B) (a : G.Adj u x) : x = v :=
  card_le_one.mp (w.bound h u e.1) _ (mem_filter.mpr ⟨hx,a⟩) _ (mem_filter.mpr ⟨e.2.1,e.2.2⟩)

lemma side (w : Wheel G C U F) (h : F B X) (e : Bond G B u v)
    (hx : x ∈ U) (a : G.Adj u x) (hn : x ≠ v) : x ∈ X := by
  rw [← w.part h] at hx
  exact (mem_union.mp hx).resolve_left fun hg => hn (w.mate h e hg a)

lemma inside (w : Wheel G C U F) (h : F B X) (e : Bond G B u v)
    (hu : u ∈ C) : v ∈ C :=
  w.reg.closed u hu v (by rw [← w.part h]; exact mem_union_left _ e.2.1) e.2.2

lemma spread (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)
    (A : Finset V) (hs : A ⊆ B) (hn : u ∉ A)
    (hm : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y) :
    ∀ a ∈ C, a ∉ A ∧ ∃ B' X', F B' X' ∧ A ⊆ B' ∧ ∃ b, Bond G B' a b := by
  apply w.reg.join
  · exact ⟨u,hu,hn,B,X,h,hs,v,e⟩
  intro a ha h' x hx adj
  obtain ⟨hna,B',X',hF,sub,b,ab⟩ := h'
  by_cases he : x = b
  · subst x
    refine ⟨?_,B',X',hF,sub,a,ab.symm⟩
    intro hb
    obtain ⟨y,hy,hy'⟩ := hm b hb
    exact hna ((w.mate hF ab.symm (sub hy) hy') ▸ hy)
  have hx' := w.side hF ab (w.reg.sub hx) adj he
  obtain ⟨hg,hy⟩ := w.shift hF ab ha hx' adj
  exact ⟨fun h => Finset.disjoint_left.mp (w.sep hF) (sub h) hx',_,_,hg,
    fun y hy => mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,sub hy⟩),hy⟩

lemma cover (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)
    (x) (hx : x ∈ C) : ∃ B' X' y, F B' X' ∧ Bond G B' x y := by
  obtain ⟨_,B',X',hF,_,y,hy⟩ := w.spread h e hu ∅ (empty_subset _) (by simp) (by simp) x hx
  exact ⟨B',X',y,hF,hy⟩

lemma only (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)
    (a : Bond G B x y) (hx : x ∈ C) : u = x ∨ u = y := by
  by_contra! hn
  have hs : ({x,y} : Finset V) ⊆ B := insert_subset a.1 (singleton_subset_iff.mpr a.2.1)
  have hm : ∀ z ∈ ({x,y} : Finset V), ∃ t ∈ ({x,y} : Finset V), G.Adj z t := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact ⟨y,by simp,a.2.2⟩
    · exact ⟨x,by simp,a.2.2.symm⟩
  exact (w.spread h e hu _ hs (by simp [hn.1,hn.2]) hm x hx).1 (by simp)

lemma two (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)
    (x) (hx : x ∈ C) : cnt G x U = 2 := by
  obtain ⟨B',X',y,hF,hy⟩ := w.cover h e hu x hx
  have hh : cnt G x B' = 1 := le_antisymm (w.bound hF x hy.1) (cnt_pos.mpr ⟨y,hy.2⟩)
  have hg := w.contact hF hy
  rw [← w.part hF]
  unfold cnt at *
  rw [filter_union,card_union_of_disjoint (Finset.disjoint_left.mpr fun x ha hb =>
    Finset.disjoint_left.mp (w.sep hF) (mem_filter.mp ha).1 (mem_filter.mp hb).1),hh,hg]

end

end Wheel

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type}  {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S A : Finset V} {u v x y : V} {F : Finset V → Finset V → Prop}

lemma cnt_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, cnt G x B = ∑ y ∈ B, cnt G y A := by
  have he (v : V) (S : Finset V) : cnt G v S = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
    simp [cnt]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm (u := x) (v := y)]

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S A : Finset V} {u v x y : V} {F : Finset V → Finset V → Prop}

lemma cnt_plus (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (h : Disjoint A B) :
    cnt G x (A ∪ B) = cnt G x A + cnt G x B := by
  unfold cnt
  rw [filter_union,card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b =>
    Finset.disjoint_left.mp h (mem_filter.mp a).1 (mem_filter.mp b).1)]

lemma cnt_even (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Even (∑ x ∈ A, cnt G x A) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x B h ih =>
    have he : insert x B = {x} ∪ B := by simp
    rw [he, sum_union (by simp [h])]
    simp_rw [cnt_plus G _ (show Disjoint ({x} : Finset V) B by simp [h])]
    rw [sum_add_distrib,sum_add_distrib,cnt_symm G B {x}]
    simp only [sum_singleton]
    have hg : cnt G x {x} = 0 := by simp [cnt]
    rw [hg, zero_add,← add_assoc]
    rw [← two_mul]; exact (even_two_mul _).add ih

lemma balanced (G : SimpleGraph V) [DecidableRel G.Adj] (hd : Disjoint A B)
    (hc : ∀ x ∈ A ∪ B, cnt G x (A ∪ B) = 2)
    (hi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    A.card * 2 = (∑ x ∈ A, cnt G x A) + B.card * 2 := by
  have hb (x) (hx : x ∈ B) : cnt G x A = 2 := by
    have hh := hc x (mem_union_right _ hx)
    have hz : cnt G x B = 0 := Nat.eq_zero_of_not_pos fun h => by
      obtain ⟨y,hy,e⟩ := cnt_pos.mp h
      exact hi x hx y hy e
    rwa [cnt_plus _ _ hd,hz,add_zero] at hh
  have ha (x) (hx : x ∈ A) : cnt G x A + cnt G x B = 2 := by
    rw [← cnt_plus _ _ hd]
    exact hc x (mem_union_left _ hx)
  have he := sum_congr rfl ha
  rw [sum_add_distrib,cnt_symm G A B,sum_congr rfl hb,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at he
  exact he.symm

end

section
variable {V : Type}  {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S A : Finset V} {u v x y : V} {F : Finset V → Finset V → Prop}

lemma Region.cnt (h : Region G U C) (hx : x ∈ C) : cnt G x C = cnt G x U := by
  unfold KX.cnt
  refine congrArg Finset.card (Subset.antisymm (filter_subset_filter _ h.sub) ?_)
  intro y hy
  exact mem_filter.mpr ⟨h.closed x hx _ (mem_filter.mp hy).1 (mem_filter.mp hy).2,(mem_filter.mp hy).2⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S A : Finset V} {u v x y : V} {F : Finset V → Finset V → Prop}

lemma Wheel.size (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)
    (hi : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) : (B ∩ C).card = (X ∩ C).card + 1 ∧ Odd C.card := by
  have hv := w.inside h e hu
  have he : B ∩ C ∪ X ∩ C = C := by rw [← union_inter_distrib_right,w.part h,inter_eq_right.mpr w.reg.sub]
  have hd : Disjoint (B ∩ C) (X ∩ C) := (w.sep h).mono inter_subset_left inter_subset_left
  have hh := balanced G hd (by
    rw [he];intro x hx; rw [w.reg.cnt hx];exact w.two h e hu x hx)
    (fun x hx y hy => hi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
  have degree (a) (ha : a ∈ B ∩ C) : cnt G a (B ∩ C) =
      (if a = u then 1 else 0) + (if a = v then 1 else 0) := by
    have le := (cnt_mono (G := G) (v := a) (show B ∩ C ⊆ B from inter_subset_left)).trans (w.bound h a (mem_inter.mp ha).1)
    by_cases hau : a = u
    · subst a
      have ht : 0 < cnt G u (B ∩ C) := cnt_pos.mpr ⟨v,mem_inter.mpr ⟨e.2.1,hv⟩,e.2.2⟩
      simp [e.2.2.ne];omega
    by_cases hav : a = v
    · subst a
      have ht : 0 < cnt G v (B ∩ C) := cnt_pos.mpr ⟨u,mem_inter.mpr ⟨e.1,hu⟩,e.2.2.symm⟩
      simp [hau];omega
    simp only [if_neg hau,if_neg hav,zero_add]
    apply Nat.eq_zero_of_not_pos
    intro he'
    obtain ⟨b,hb,ab⟩ := cnt_pos.mp he'
    have bond : Bond G B a b := ⟨(mem_inter.mp ha).1,(mem_inter.mp hb).1,ab⟩
    exact (w.only h bond (mem_inter.mp ha).2 e hu).elim hau hav
  rw [sum_congr rfl degree,sum_add_distrib] at hh
  simp [e.1,e.2.1,hu,hv] at hh
  have hc := card_union_of_disjoint hd
  rw [he] at hc
  exact ⟨by omega, (X ∩ C).card,by omega⟩

lemma odd_no_two (h : Odd C.card) (hc : ∀ x ∈ C, cnt G x C = 2) (p : V → Prop)
    (hp : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (p x ↔ ¬p y)) : False := by
  classical
  let A := C.filter p
  let B := C.filter fun x => ¬p x
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hu : A ∪ B = C := filter_union_filter_not_eq _ _
  have hi (x) (hx : x ∈ B) (y) (hy : y ∈ B) (a : G.Adj x y) : False :=
    (mem_filter.mp hx).2 ((hp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 a).mpr
      (mem_filter.mp hy).2)
  have he := balanced G hd (by rwa [hu]) hi
  have hz (x) (hx : x ∈ A) : cnt G x A = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h'
    obtain ⟨y,hy,adj⟩ := cnt_pos.mp h'
    exact (hp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 adj).mp
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [sum_eq_zero hz] at he
  have hcard := card_union_of_disjoint hd
  rw [hu] at hcard
  obtain ⟨_,h⟩ := h
  omega

def Active (G : SimpleGraph V) (F : Finset V → Finset V → Prop) : SimpleGraph V where
  Adj x y := ∃ B X, F B X ∧ Bond G B x y
  symm := by constructor; rintro _ _ ⟨B,X,h,e⟩; exact ⟨B,X,h,e.symm⟩
  loopless := by constructor; rintro _ ⟨_,_,_,e⟩; exact e.2.2.ne rfl

lemma Wheel.all_edges (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)
    (hi : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) :
    ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → (Active G F).Adj a b := by
  classical
  let K := Active G F
  let Good (a) := ∀ b ∈ C, G.Adj a b → K.Adj a b
  have next (a b c) (hab : K.Adj a b) (ha : a ∈ C) (hc : c ∈ C) (hac : G.Adj a c)
      (hne : c ≠ b) : ∃ d, d ≠ a ∧ K.Adj c d := by
    obtain ⟨B',X',hf,eb⟩ := hab
    have hx := w.side hf eb (w.reg.sub hc) hac hne
    obtain ⟨hf',d,ed⟩ := w.shift hf eb ha hx hac
    exact ⟨d,fun he => Finset.disjoint_left.mp (w.sep hf') ed.2.1
      (mem_insert.mpr (.inl he)),_,_,hf',ed⟩
  have full (a b d) (ha : a ∈ C) (h₁ : K.Adj a b) (h₂ : K.Adj a d) (hne : d ≠ b) : Good a := by
    have hs (x) (hx : K.Adj a x) : x ∈ C.filter (G.Adj a) := by
      obtain ⟨_,_,hf,hb⟩ := hx
      exact mem_filter.mpr ⟨w.inside hf hb ha,hb.2.2⟩
    have hsub : ({b,d} : Finset V) ⊆ C.filter (G.Adj a) :=
      insert_subset (hs b h₁) (singleton_subset_iff.mpr (hs d h₂))
    have eq := eq_of_subset_of_card_le hsub (by
      change cnt G a C ≤ _
      rw [w.reg.cnt ha,w.two h e hu a ha]
      simp [hne.symm])
    intro y hy adj
    have hy' := mem_filter.mpr ⟨hy,adj⟩
    rw [← eq] at hy'
    simp at hy'
    rcases hy' with rfl|rfl <;> assumption
  have existsGood : ∃ a ∈ C, Good a := by
    by_contra! hn
    have hone (a) (ha : a ∈ C) : cnt K a C = 1 := by
      obtain ⟨B',X',b,hf,eb⟩ := w.cover h e hu a ha
      have hab : K.Adj a b := ⟨_,_,hf,eb⟩
      refine le_antisymm (card_le_one.mpr ?_) (cnt_pos.mpr ⟨b,w.inside hf eb ha,hab⟩)
      intro x hx y hy
      exact by_contra fun ne => hn a ha (full a y x ha (mem_filter.mp hy).2 (mem_filter.mp hx).2 ne)
    have hh := cnt_even K C
    rw [sum_congr rfl hone] at hh
    simp at hh
    obtain ⟨t,ht⟩ := (w.size h e hu hi).2
    obtain ⟨s,hs⟩ := hh
    omega
  apply w.reg.join Good existsGood
  intro a ha ga b hb adj
  have hab := ga b hb adj
  have hdiff : ∃ t ∈ C, G.Adj a t ∧ t ≠ b := by
    by_contra! hn
    have hh : C.filter (G.Adj a) ⊆ {b} := fun y hy => mem_singleton.mpr
      (hn y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    have hle : cnt G a C ≤ 1 := by simpa [cnt] using card_le_card hh
    rw [w.reg.cnt ha,w.two h e hu a ha] at hle
    omega
  obtain ⟨t,ht,hadj,hn⟩ := hdiff
  obtain ⟨d,hd,hk⟩ := next a t b (ga _ ht hadj) ha hb adj hn.symm
  exact full b a d hb hab.symm hk hd

end

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m q : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}
    {H B X C : Finset V}

def Fixed (P : Box G R T) (b : I → ℕ) (i : I) (C B X : Finset V) : Prop :=
  ∃ Q : Box G R T, Q.Best b 1 ∧ Q.acc = P.acc ∧
    (∀ j ∈ P.acc, j ≠ i → Q.A j = P.A j) ∧
    B = Q.pay ∧ X = Q.A i ∧ B ∪ X = P.pay ∪ P.A i ∧ B \ C = P.pay \ C

lemma Best.fixed (w : P.Best b 1) (C : Finset V) (i : I) :
    P.Fixed b i C P.pay (P.A i) := ⟨P,w,rfl,fun _ _ _ => rfl,rfl,rfl,rfl,rfl⟩

lemma Fixed.sep (h : P.Fixed b i C B X) (hi : i ∈ P.acc) : Disjoint B X := by
  obtain ⟨Q,_,e,_,rfl,rfl,_⟩ := h
  exact Finset.disjoint_left.mpr fun _ h => mem_pay.mp h _ (e.symm ▸ hi)

lemma Best.wheel (_w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hi : i ∈ P.acc) (r : Region G (P.pay ∪ P.A i) C) :
    Wheel G C (P.pay ∪ P.A i) (P.Fixed b i C) := by
  refine ⟨r,?_,fun h => h.sep hi,?_,?_,?_⟩
  · rintro _ _ ⟨_,_,_,_,_,_,a,_⟩; exact a
  · rintro _ _ ⟨Q,h,e,_,rfl,_,_⟩
    exact h.toWorst.deg req (by rw [e,eq])
  · rintro _ _ u v ⟨Q,h,e,_,rfl,rfl,_⟩ a
    exact (h.toWorst.rigid req (by rw [e,eq]) (rigid_pair a.2.2)
      (insert_subset a.1 (singleton_subset_iff.mpr a.2.1)) (mem_insert_self _ _)).2 i (e.symm ▸ hi)
  · rintro _ _ u v x ⟨Q,h,e,hold,rfl,rfl,union,other⟩ a hu hx hadj
    obtain ⟨L,hL,e',hp,hh,ho,K,hK,sub,hxK⟩ := h.advance req (by rw [e,eq])
      (rigid_pair a.2.2) (insert_subset a.1 (singleton_subset_iff.mpr a.2.1))
      (mem_insert_self _ _) (e.symm ▸ hi) hx hadj
    obtain ⟨y,hy,ha⟩ := rigid_pair_neighbor hK hxK
    refine ⟨⟨L,hL,e'.trans e,fun j hj hn => (ho j (e.symm ▸ hj) hn).trans (hold j hj hn),
      hp.symm,hh.symm,?_,?_⟩,y,mem_insert_self _ _,by rw [← hp];exact sub hy,ha⟩
    · rw [← union]
      ext z
      by_cases hz : z = u
      · subst z; simp [a.1]
      by_cases he : z = x
      · subst z; simp [hx]
      simp [hz,he]
    · have hxc := r.closed _ hu x (by rw [← union];exact mem_union_right _ hx) hadj
      rw [← other]
      ext z
      by_cases hz : z = u
      · subst z; simp [hu]
      by_cases he : z = x
      · subst z; simp [hxc]
      simp [hz,he]

lemma Best.ring (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hi : i ∈ P.acc) (e : Bond G P.pay u v)
    (hu : u ∈ C) (r : Region G (P.pay ∪ P.A i) C) :
    Odd C.card ∧ (∀ x ∈ C, cnt G x C = 2) ∧
    (∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (Active G (P.Fixed b i C)).Adj x y) := by
  have hc := w.wheel req eq hi r
  have h := w.fixed C i
  have ind : ∀ x ∈ P.A i, ∀ y ∈ P.A i, ¬G.Adj x y := fun _ hx _ hy => P.ind hx hy
  exact ⟨(hc.size h e hu ind).2,fun x hx => (r.cnt hx).trans (hc.two h e hu x hx),
    hc.all_edges h e hu ind⟩

lemma Best.second (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hi : i ∈ P.acc) (hj : j ∈ P.acc) (hn : j ≠ i)
    (e : Bond G P.pay u v) (hu : u ∈ C) (r : Region G (P.pay ∪ P.A i) C)
    (x) (hx : x ∈ C) : cnt G x (P.A j) = 1 := by
  obtain ⟨B,X,y,⟨Q,h,e',hold,rfl,rfl,_⟩,ed⟩ := (w.wheel req eq hi r).cover (w.fixed C i) e hu x hx
  rw [← hold j hj hn]
  exact (h.toWorst.rigid req (by rw [e',eq]) (rigid_pair ed.2.2)
    (insert_subset ed.1 (singleton_subset_iff.mpr ed.2.1)) (mem_insert_self _ _)).2 j (e'.symm ▸ hj)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S A : Finset V} {u v x y z : V} {f : V → V}

lemma boundary (hf : f u ∈ S)
    (h : ∀ t ∈ S, cnt G t S + ((if f u = t then 1 else 0) + (if f v = t then 1 else 0)) = 2) :
    f v ∈ S := by
  by_contra hn
  have he := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at he
  have hh := cnt_even G S
  simp [hf,hn] at he
  obtain ⟨k,hk⟩ := hh
  omega

lemma odd_constant (odd : Odd C.card) (hd : ∀ x ∈ C, cnt G x C = 2)
    (hconn : Joined G C) (hu : u ∈ C) (hf : f u ∈ S)
    (h : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → f x ∈ S →
      ∀ t ∈ S, cnt G t S + ((if f x = t then 1 else 0) + (if f y = t then 1 else 0)) = 2) :
    ∀ x ∈ C, f x = f u := by
  have all := hconn (fun v => f v ∈ S) ⟨u,hu,hf⟩
    (fun x hx hfx y hy a => boundary hfx (h x hx y hy a hfx))
  have val (x) (hx : x ∈ C) (y) (hy : y ∈ C) (a : G.Adj x y) :=
    h x hx y hy a (all x hx) _ hf
  obtain ⟨v,hv,a⟩ := cnt_pos.mp (by rw [hd u hu];decide : 0 < cnt G u C)
  have hh := val u hu v hv a
  rw [if_pos rfl] at hh
  by_cases e : cnt G (f u) S = 1
  · apply False.elim
    apply odd_no_two odd hd (fun x => f x = f u)
    intro x hx y hy ha
    have h' := val x hx y hy ha
    split at h' <;> split at h' <;> first | omega | tauto
  intro x hx
  obtain ⟨y,hy,hy'⟩ := cnt_pos.mp (by rw [hd x hx];decide : 0 < cnt G x C)
  have hh' := val x hx y hy hy'
  split at hh <;> split at hh' <;> split at hh' <;> first | assumption | omega

lemma cnt_insert (x y : V) (h : y ∉ S) :
    cnt G x (insert y S) = cnt G x S + (if G.Adj x y then 1 else 0) := by
  unfold cnt
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun hy => h (mem_filter.mp hy).1)]
  · simp

lemma boundary_local (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S)
    (hc : ∀ t ∈ S, cnt G t (insert x (insert y S)) = 2)
    (hx' : ∀ t ∈ S, G.Adj t x ↔ f x = t) (hy' : ∀ t ∈ S, G.Adj t y ↔ f y = t) :
    ∀ t ∈ S, cnt G t S + ((if f x = t then 1 else 0) + (if f y = t then 1 else 0)) = 2 := by
  intro t ht
  have h := hc t ht
  rw [cnt_insert t x (by simp [hx,hxy]),cnt_insert t y hy] at h
  simp only [hx' t ht,hy' t ht] at h
  omega

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S A : Finset V} {u v x y z : V} {f : V → V}
variable {F : Finset V → Finset V → Prop} {L : Finset V}

lemma Wheel.external (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)

    (h₂ : ∀ z ∈ L, cnt G z (B ∪ A) = 2)
    (h₁ : ∀ z ∈ C, cnt G z A = 1) (hd : Disjoint B A) (hz : z ∈ L)
    (hb : z ∈ B) (hc : z ∈ C) : z = u ∨ z = v := by
  have hh := h₂ _ hz
  rw [cnt_plus G z hd,h₁ _ hc] at hh
  obtain ⟨y,hy,ha⟩ := cnt_pos.mp (by omega : 0 < cnt G z B)
  exact (w.only h ⟨hb,hy,ha⟩ hc e hu)

lemma Wheel.local_degree {F' : Finset V → Finset V → Prop}
    (w : Wheel G C U F) (h : F B X) (e : Bond G B u v) (hu : u ∈ C)
    (w' : Wheel G L (B ∪ A) F') (h' : F' B A) (hu' : u ∈ L)
    (h₁ : ∀ z ∈ C, cnt G z A = 1) (hd : Disjoint C A)
    (r : Region G ((B \ C) ∪ A) S) (hs : ∃ z ∈ S, G.Adj u z) :
    ∀ t ∈ S, cnt G t (insert u (insert v S)) = 2 := by
  have hsub : (B \ C) ∪ A ⊆ B ∪ A := union_subset_union sdiff_subset (Subset.refl _)
  obtain ⟨z,hz,ha⟩ := hs
  have hL : S ⊆ L := r.join.contain w'.reg.closed (r.sub.trans hsub) hz
    (w'.reg.closed _ hu' z (hsub (r.sub hz)) ha)
  intro t ht
  have ht' := hL ht
  have h₂ := w'.two h' e hu'
  have he : (insert u (insert v S)).filter (G.Adj t) = (B ∪ A).filter (G.Adj t) := by
    ext x
    constructor
    · intro hh
      refine mem_filter.mpr ⟨?_,(mem_filter.mp hh).2⟩
      have hx := (mem_filter.mp hh).1
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hg
      · exact mem_union_left _ e.1
      · exact mem_union_left _ e.2.1
      exact hsub (r.sub hg)
    · intro hh
      obtain ⟨hx,hadj⟩ := mem_filter.mp hh
      refine mem_filter.mpr ⟨?_,hadj⟩
      simp only [mem_insert]
      by_cases hx' : x ∈ C
      · have hb := (mem_union.mp hx).resolve_right (Finset.disjoint_left.mp hd hx')
        have hl := w'.reg.closed t ht' x hx hadj
        have he := w.external h e hu h₂ h₁ (w'.sep h') hl hb hx'
        exact he.imp_right Or.inl
      exact .inr (.inr (r.closed _ ht _ ((mem_union.mp hx).elim
        (fun h => mem_union_left _ (mem_sdiff.mpr ⟨h,hx'⟩)) (mem_union_right _)) hadj))
  exact (congrArg Finset.card he).trans (h₂ t ht')

end

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x y : V} {i j : I} {P : Box G R T}
    {C S : Finset V}

lemma Best.pairCommon (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hi : i ∈ P.acc) (hj : j ∈ P.acc) (hn : j ≠ i)
    (e : Bond G P.pay u v) :
    ∃ z ∈ P.A j, G.Adj u z ∧ G.Adj v z := by
  classical
  obtain ⟨C,sub,hu,join,closed⟩ := cluster G (mem_union_left (P.A i) e.1)
  have r : Region G (P.pay ∪ P.A i) C := ⟨sub,join,closed⟩
  have wc := w.wheel req eq hi r
  have hv := wc.inside (w.fixed _ _) e hu
  obtain ⟨odd,deg,active⟩ := w.ring req eq hi e hu r
  have one := w.second req eq hi hj hn e hu r
  have : Nonempty V := ⟨u⟩
  have each (x) (hx : x ∈ C) : ∃ y ∈ P.A j, G.Adj x y :=
    cnt_pos.mp (by rw [one x hx];decide)
  choose! f hf ha using each
  have hd : Disjoint C (P.A j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hg
    exact (mem_union.mp (sub hx)).elim (fun h => mem_pay.mp h j hj hg)
      (fun h => hn (P.uniq hg h))
  obtain ⟨S,ss,hfu,sj,sc⟩ := cluster G (mem_union_right (P.pay \ C) (hf u hu))
  have hs : Region G ((P.pay \ C) ∪ P.A j) S := ⟨ss,sj,sc⟩
  have dis (x) (hx : x ∈ C) : x ∉ S := fun h =>
    (mem_union.mp (ss h)).elim (fun g => (mem_sdiff.mp g).2 hx) (Finset.disjoint_left.mp hd hx)
  have rel (x) (hx : x ∈ C) (t) (ht : t ∈ S) : G.Adj t x ↔ f x = t := by
    refine ⟨fun h => ?_,fun h => h ▸ (ha x hx).symm⟩
    rcases mem_union.mp (ss ht) with g|g
    · exact ((mem_sdiff.mp g).2 (closed _ hx t (mem_union_left _ (mem_sdiff.mp g).1) h.symm)).elim
    exact cnt_one (one x hx) g h.symm _ (hf x hx) (ha x hx)
  have same : ∀ x ∈ C, f x = f u := by
    apply odd_constant odd deg join hu hfu
    intro x hx y hy hxy hfx
    refine boundary_local hxy.ne (dis x hx) (dis y hy) ?_ (rel _ hx) (rel _ hy)
    obtain ⟨B,X,hF,a⟩ := active x hx y hy hxy
    obtain ⟨Q,hQ,eq',hold,rfl,rfl,hpart,hrest⟩ := hF
    obtain ⟨L,ls,hl,lj,lc⟩ := cluster G (mem_union_left (Q.A j) a.1)
    have hY := hQ.wheel req (by rw [eq',eq]) (eq'.symm ▸ hj)
      (show Region G (Q.pay ∪ Q.A j) L from ⟨ls,lj,lc⟩)
    have eQ := hold j hj hn
    have hg : P.Fixed b i C Q.pay (Q.A i) := ⟨Q,hQ,eq',hold,rfl,rfl,hpart,hrest⟩
    exact wc.local_degree hg a hx hY (hQ.fixed _ _) hl (by rw [eQ];exact one)
      (by rw [eQ];exact hd) (by rw [eQ,hrest];exact hs) ⟨f x,hfx,ha x hx⟩
  exact ⟨f u,hf u hu,ha u hu,same v hv ▸ ha v hv⟩

lemma Best.edge_three (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (base : Equity D) (e : Bond G P.pay u v) :
    3 ≤ D := by
  have hd := req.hd
  by_contra! h
  have : D = 2 := by omega
  cases this
  have : Nonempty V := ⟨u⟩
  obtain ⟨c,hc,_⟩ := base G req.clean (by intro ho; obtain ⟨k,hk⟩ := ho; omega)
  obtain ⟨C,hs,hu,hj,hr⟩ := cluster G (mem_union_left (P.A R) e.1)
  obtain ⟨hodd,deg,_⟩ := w.ring req eq P.root_mem e hu ⟨hs,hj,hr⟩
  apply odd_no_two hodd deg (fun z => c z = 0)
  intro x _ y _ adj
  have hn := hc x y adj
  revert hn
  generalize c x = i
  generalize c y = j
  fin_cases i <;> fin_cases j <;> decide

lemma Best.contacts (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (base : Equity D) (e : Bond G P.pay u v)
    (j) (hj : j ∈ P.acc) : ∃ x ∈ P.A j, G.Adj u x ∧ G.Adj v x := by
  have hd := w.edge_three req eq base e
  have h := card_erase_add_one hj
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (P.acc.erase j).card)
  exact w.pairCommon req eq (mem_erase.mp hi).2 hj (mem_erase.mp hi).1.symm e

lemma Best.edges_adj (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (base : Equity D) (e : Bond G P.pay u v)
    (hi : i ∈ P.acc) (hj : j ∈ P.acc) (hn : j ≠ i)
    {x y : V} (hx : x ∈ P.A i) (hy : y ∈ P.A j)
    (h₁ : G.Adj u x) (h₂ : G.Adj v x) (h₃ : G.Adj v y) : G.Adj x y := by
  obtain ⟨Q,hQ,he,hp,_,ho,_⟩ := w.advance req eq (rigid_pair e.2.2)
    (insert_subset e.1 (singleton_subset_iff.mpr e.2.1)) (mem_insert_self _ _) hi hx h₁
  have a : Bond G Q.pay v x := by
    rw [hp]
    exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨e.2.2.ne.symm,e.2.1⟩),mem_insert_self _ _,h₂⟩
  have eq' : 1 + Q.acc.card = D := by rw [he,eq]
  have hj' := show j ∈ Q.acc by rwa [he]
  obtain ⟨z,hz,hvz,hxz⟩ := hQ.contacts req eq' base a j hj'
  have one := (hQ.toWorst.rigid req eq' (rigid_pair h₂)
    (insert_subset a.1 (singleton_subset_iff.mpr a.2.1)) (mem_insert_self _ _)).2 j hj'
  exact cnt_one one (by rwa [ho j hj hn] : y ∈ Q.A j) h₃ _ hz hvz ▸ hxz

lemma Best.independent (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (base : Equity D) : ∀ u ∈ P.pay, Miss G u P.pay := by
  classical
  intro u hu v hv ha
  have a : Bond G P.pay u v := ⟨hu,hv,ha⟩
  have : Nonempty V := ⟨u⟩
  choose! f hf adj using w.contacts req eq base a
  let A := P.acc.image f
  have hcard : A.card = P.acc.card :=
    card_image_of_injOn fun i hi j hj he => P.uniq (he ▸ hf i hi : f j ∈ P.A i) (hf j hj)
  have hd : Disjoint P.pay A := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_pay.mp hx i hi (hf i hi)
  have cross (x) (hx : x ∈ ({u,v} : Finset V)) (y) (hy : y ∈ A) : G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (adj i hi).1
    · exact (adj i hi).2
  apply req.clean.noLargeClique (H := {u,v} ∪ A)
  · rw [card_union_of_disjoint (hd.mono_left (insert_subset hu (singleton_subset_iff.mpr hv))),
       hcard,card_pair ha.ne]
    omega
  intro x hx y hy hn
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact (rigid_pair ha).clique (card_pair ha.ne) hx hy hn
  · exact cross x hx y hy
  · exact (cross y hy x hx).symm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact w.edges_adj req eq base a hi hj (by rintro rfl; contradiction)
    (hf i hi) (hf j hj) (adj i hi).1 (adj i hi).2 (adj j hj).2

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {A S B : Finset V} {p u : ℕ}

lemma pick_one (hp : 0 < p) (hu : 0 < u) :
    p * (p-1).choose (u-1) = p.choose u * u := by
  simpa [Nat.sub_add_cancel hp, Nat.sub_add_cancel hu] using Nat.add_one_mul_choose_eq (p-1) (u-1)

lemma one_or_two (hp : 2 ≤ p) (hu : 0 < u) (ha : A.card = p) (hs : S ⊆ A) (h : S.card ≤ 2) :
    p * (p-1) * ((A.powersetCard u).filter (S ⊆ ·)).card +
      (if S.card = 2 then u * (p-u) * p.choose u else 0) ≥ u * (p-1) * p.choose u ∨ p < u := by
  by_cases hh : p < u
  · exact .inr hh
  left
  have hx := pick_one (by omega : 0 < p) hu
  have h' : p-1 = u-1 + (p-u) := by omega
  interval_cases he : S.card
  · rw [card_filter_powersetCard_subset _ _ _ hs (by omega),ha]
    simp only [he, Nat.sub_zero, show ¬(0:ℕ) = 2 by decide,if_false,add_zero]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [card_filter_powersetCard_subset _ _ _ hs (by omega),ha]
    simp only [he, show ¬(1:ℕ) = 2 by decide,if_false,add_zero]
    rw [mul_right_comm p, hx]
    exact le_of_eq (by ring)
  · rw [if_pos rfl]
    by_cases hu' : u = 1
    · subst u; simp
    rw [card_filter_powersetCard_subset _ _ _ hs (by omega),ha,he]
    have hh' := pick_one (by omega : 0 < p-1) (by omega : 0 < u-1)
    rw [Nat.sub_sub,Nat.sub_sub] at hh'
    rw [mul_assoc p,hh']
    have e : p * ((p-1).choose (u-1)*(u-1)) = u * (u-1) * p.choose u := by
      rw [← mul_assoc,hx];ring
    rw [e]
    exact le_of_eq (by rw [h'];ring)

lemma average_incidence (A B : Finset V) (f : V → Finset V)
    (hs : ∀ x ∈ B, f x ⊆ A) (h : ∀ x ∈ B, (f x).card ≤ 2)
    (hu : 0 < u) (hl : u < A.card) :
    ∃ S ⊆ A, S.card = u ∧
      u * (A.card-1) * B.card ≤
      A.card * (A.card-1) * (B.filter fun v => f v ⊆ S).card +
      u * (A.card-u) * (B.filter fun v => (f v).card = 2).card := by
  let P := A.powersetCard u
  let Z := B.filter fun v => (f v).card = 2
  have eq : P.card = A.card.choose u := card_powersetCard _ _
  have hpos : 0 < P.card := card_pos.mpr (powersetCard_nonempty.mpr hl.le)
  have he (v) (hv : v ∈ B) := (one_or_two (by omega : 2 ≤ A.card) hu rfl (hs v hv) (h v hv)).resolve_right (by omega)
  have hh := sum_le_sum he
  have hsum : (∑ v ∈ B, (P.filter (f v ⊆ ·)).card) =
      ∑ S ∈ P, (B.filter fun v => f v ⊆ S).card := by
    have eqn {W : Type} (s : Finset W) (p : W → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp
    simp_rw [eqn]
    rw [sum_comm]
  rw [sum_const,sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul] at hh
  obtain ⟨S,hS,hmax⟩ := exists_max_image P (fun S => (B.filter fun v => f v ⊆ S).card) (card_pos.mp hpos)
  refine ⟨S,(mem_powersetCard.mp hS).1,(mem_powersetCard.mp hS).2,?_⟩
  have hb := sum_le_sum hmax
  rw [sum_const,smul_eq_mul] at hb
  change (∑ S ∈ P, (B.filter fun v => f v ⊆ S).card) ≤ _ at hb
  change B.card * (u * (A.card-1) * A.card.choose u) ≤
    A.card*(A.card-1)*(∑ v ∈ B, (P.filter (f v ⊆ ·)).card) +
      Z.card*(u*(A.card-u)*A.card.choose u) at hh
  rw [hsum,← eq] at hh
  apply Nat.le_of_mul_le_mul_left _ hpos
  exact (show _ = B.card * (u * (A.card-1) * P.card) by ring).le.trans
    (hh.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _).trans (by unfold Z;exact le_of_eq (by ring))))

lemma low_choice {n z k h : ℕ} (he : p = u+h) (hu : 0 < u) (hh : 0 < h)
    (hn : p ≤ n) (hz : z ≤ n)
    (avg : u*(p-1)*n ≤ p*(p-1)*k + u*(p-u)*z) : u ≤ k + h := by
  have h₁ : u*(u-1)*n ≤ p*(p-1)*k := by
    have h₂ : (u-1)+(p-u) = p-1 := by omega
    apply Nat.le_of_add_le_add_right (b := u*(p-u)*n)
    calc
      _ = u*((u-1)+(p-u))*n := by ring
      _ = u*(p-1)*n := by rw [h₂]
      _ ≤ _ := avg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _)
  have h₂ : u*(u-1) ≤ (p-1)*k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
    nlinarith [Nat.mul_le_mul_left (u*(u-1)) hn]
  have h₃ : p-1 = (u-1)+h := by omega
  have h₄ : u = (u-1)+1 := by omega
  rw [h₃] at h₂
  by_contra! hlt
  nlinarith [Nat.mul_le_mul_left ((u-1)+h) hlt, Nat.mul_le_mul_left h hh]

lemma high_choice {n z k h : ℕ} (he : p = u+h) (hu : 0 < u) (hh : 0 < h) (hle : h ≤ u)
    (hn : u+p+2 ≤ n) (hz : z ≤ p)
    (avg : u*(p-1)*n ≤ p*(p-1)*k + u*(p-u)*z) : u+1 ≤ k := by
  by_contra! hk
  have h₁ : (p-1)*n ≤ p*(p-1)+h*p := by
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [show p-u = h by omega] at avg
    nlinarith [Nat.mul_le_mul_left (p*(p-1)) (show k ≤ u by omega),
      Nat.mul_le_mul_left (u*h) hz]
  have h₂ : p = p-1+1 := by omega
  nlinarith [Nat.mul_le_mul_left (p-1) hn,Nat.mul_le_mul_left (p-1) hle,
    congrArg (fun y => h*y) h₂]

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V I : Type} {G : SimpleGraph V} {b : I → ℕ} {A B C : Finset V}
    {S L : Finset I} {i j : I} {u v : V}

def Ind (G : SimpleGraph V) (A : Finset V) : Prop := ∀ u ∈ A, Miss G u A

lemma Ind.mono (h : Ind G A) (hs : B ⊆ A) : Ind G B :=
  fun _ hu _ hv => h _ (hs hu) _ (hs hv)

end

section
variable {V I : Type} {G : SimpleGraph V} {b : I → ℕ} {A B C : Finset V}
    {S L : Finset I} {i j : I} {u v : V}
variable [DecidableEq V]

lemma Ind.join (h : Ind G A) (g : Ind G B) (hc : ∀ v ∈ B, Miss G v A) :
    Ind G (A ∪ B) := by
  intro x hx y hy adj
  rcases mem_union.mp hx with ha|hb <;> rcases mem_union.mp hy with he|hf
  · exact h x ha y he adj
  · exact hc y hf x ha adj.symm
  · exact hc x hb y he adj
  · exact g x hb y hf adj

end

section
variable {V I : Type} {G : SimpleGraph V} {b : I → ℕ} {A B C : Finset V}
    {S L : Finset I} {i j : I} {u v : V}
variable [DecidableEq V] [DecidableEq I]

def Patch (G : SimpleGraph V) (b : I → ℕ) (S : Finset I) (A : Finset V) : Prop :=
  ∃ J : I → Finset V, (∀ i ∈ S, J i ⊆ A ∧ Ind G (J i) ∧ (J i).card = b i) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (J i) (J j)

end

namespace Patch
section
variable {V I : Type} {G : SimpleGraph V} {b : I → ℕ} {A B C : Finset V}
    {S L : Finset I} {i j : I} {u v : V}

lemma mono (h : Patch G b S A) (hs : A ⊆ B) : Patch G b S B := by
  obtain ⟨J,hJ,d⟩ := h
  exact ⟨J,fun i hi => ⟨(hJ i hi).1.trans hs,(hJ i hi).2⟩,d⟩

lemma single (h : Ind G A) (hc : A.card = b i) : Patch G b {i} A := by
  refine ⟨fun _ => A,fun j hj => ?_,?_⟩
  · rw [mem_singleton.mp hj]
    exact ⟨Subset.refl _,h,hc⟩
  · intro x hx y hy hn
    exact (hn ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

end

section
variable {V I : Type} {G : SimpleGraph V} {b : I → ℕ} {A B C : Finset V}
    {S L : Finset I} {i j : I} {u v : V}
variable [DecidableEq V] [DecidableEq I]

lemma join (h : Patch G b S A) (g : Patch G b L B) (hd : Disjoint A B) :
    Patch G b (S ∪ L) (A ∪ B) := by
  obtain ⟨J,hj,dj⟩ := h
  obtain ⟨K,hk,dk⟩ := g
  let M (i) := if i ∈ S then J i else K i
  refine ⟨M,?_,?_⟩
  · intro i hi
    by_cases he : i ∈ S
    · simp only [M,if_pos he]
      exact ⟨(hj i he).1.trans subset_union_left,(hj i he).2⟩
    have hf := (mem_union.mp hi).resolve_left he
    simp only [M,if_neg he]
    exact ⟨(hk i hf).1.trans subset_union_right,(hk i hf).2⟩
  · intro i hi j hj' hn
    unfold M
    split <;> split
    · exact dj _ ‹_› _ ‹_› hn
    · exact hd.mono (hj i ‹_›).1 (hk j ((mem_union.mp hj').resolve_left ‹_›)).1
    · exact hd.symm.mono (hk i ((mem_union.mp hi).resolve_left ‹_›)).1 (hj j ‹_›).1
    · exact dk _ ((mem_union.mp hi).resolve_left ‹_›) _ ((mem_union.mp hj').resolve_left ‹_›) hn

lemma slots (h : Ind G A) (ht : ∑ i ∈ S, b i = A.card) : Patch G b S A := by
  classical
  obtain ⟨c,hc⟩ := splitSlots (V := A) (fun i : S => b i.val)
    (by rw [← sum_subtype S (fun x => Iff.rfl) b,Fintype.card_coe,ht])
  let J (i : I) := (univ.filter fun v : A => (c v).val = i).image Subtype.val
  have hs (i) : J i ⊆ A := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact v.property
  refine ⟨J,fun i hi => ⟨hs i,h.mono (hs i),?_⟩,?_⟩
  · unfold J
    rw [card_image_of_injective _ Subtype.val_injective]
    simpa [Subtype.ext_iff] using hc ⟨i,hi⟩
  · intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hy
    have h' : v = u := Subtype.ext he
    subst v
    exact hn ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)

end

end Patch

namespace Patch
section
variable {V I : Type} {G : SimpleGraph V} {b : I → ℕ} {A B C : Finset V}
    {S L : Finset I} {i j : I} {u v : V}
variable [DecidableEq V] [DecidableEq I]

lemma two (ha : Ind G A) (hb : Ind G B) (hd : Disjoint A B)
    (ht : ∑ i ∈ L, b i = A.card+B.card) (hs : S ⊆ L) (hu : ∑ i ∈ S, b i = A.card) :
    Patch G b L (A ∪ B) := by
  have hh : ∑ i ∈ L \ S, b i = B.card := by
    have := sum_sdiff (f := b) hs
    omega
  have h := (slots ha hu).join (slots hb hh) hd
  rwa [union_sdiff_of_subset hs] at h

lemma mixed (ha : Ind G A) (hb : Ind G B) (hd : Disjoint A B)
    (ht : ∑ i ∈ L, b i = A.card+B.card) (hs : S ⊆ L) (hj : j ∈ L \ S)
    {W P : Finset V} (hw : W ⊆ A) (hp : P ⊆ B) (hu : ∑ i ∈ S, b i = W.card)
    (hc : ∀ v ∈ P, Miss G v (A \ W)) (hm : (A.card-W.card)+P.card = b j) :
    Patch G b L (A ∪ B) := by
  have ht' : ∑ i ∈ L.erase j, b i = W.card + (B \ P).card := by
    have := add_sum_erase L b (mem_sdiff.mp hj).1
    have := card_le_card hw
    rw [card_sdiff_of_subset hp]
    have := card_le_card hp
    omega
  have hS : S ⊆ L.erase j := fun i hi => mem_erase.mpr
    ⟨by rintro rfl; exact (mem_sdiff.mp hj).2 hi,hs hi⟩
  have hleft := two (ha.mono hw) (hb.mono sdiff_subset)
    (hd.mono hw sdiff_subset) ht' hS hu
  have hh := (ha.mono (show A \ W ⊆ A from sdiff_subset)).join (hb.mono hp) hc
  have right := single hh (show ((A \ W) ∪ P).card = b j by
    rw [card_union_of_disjoint (hd.mono sdiff_subset hp),card_sdiff_of_subset hw,hm])
  have hx : Disjoint (W ∪ (B \ P)) ((A \ W) ∪ P) := by
    apply Finset.disjoint_left.mpr
    intro x he hg
    rcases mem_union.mp he with h|h <;> rcases mem_union.mp hg with g|g
    · exact (mem_sdiff.mp g).2 h
    · exact Finset.disjoint_left.mp hd (hw h) (hp g)
    · exact Finset.disjoint_left.mp hd (mem_sdiff.mp g).1 (mem_sdiff.mp h).1
    · exact (mem_sdiff.mp h).2 g
  have hg := hleft.join right hx
  rw [union_comm (L.erase j),singleton_union,insert_erase (mem_sdiff.mp hj).1] at hg
  exact hg.mono (union_subset (union_subset_union hw sdiff_subset) (union_subset_union sdiff_subset hp))

lemma chooseMixed [DecidableRel G.Adj] (ha : Ind G A) (hb : Ind G B) (hd : Disjoint A B)
    (ht : ∑ i ∈ L, b i = A.card+B.card) (hs : S ⊆ L) (hj : j ∈ L \ S)
    {u : ℕ} (hu : ∑ i ∈ S, b i = u) (hu' : 0 < u) (hl : u < A.card)
    (hm : A.card-u < b j)
    (hn : A.card ≤ B.card) (hc : ∀ v ∈ B, cnt G v A ≤ 2)
    (alt : b j ≤ u ∨ (b j = A.card+1 ∧ A.card-u ≤ u ∧ u+A.card+2 ≤ B.card ∧
      (B.filter fun v => cnt G v A = 2).card ≤ A.card)) :
    Patch G b L (A ∪ B) := by
  let f (v) := A.filter (G.Adj v)
  obtain ⟨W,hw,he,avg⟩ := average_incidence A B f (fun _ _ => filter_subset _ _) hc hu' hl
  have hh : A.card = u+(A.card-u) := by omega
  have hpos : 0 < A.card-u := by omega
  have hle : b j - (A.card-u) ≤ (B.filter fun v => f v ⊆ W).card := by
    rcases alt with h|⟨h,h₁,h₂,h₃⟩
    · have := low_choice hh hu' hpos hn (card_filter_le _ _) avg
      omega
    · have := high_choice hh hu' hpos h₁ h₂ h₃ avg
      omega
  obtain ⟨P,hp,hP⟩ := exists_subset_card_eq hle
  refine mixed ha hb hd ht hs hj hw (hp.trans (filter_subset _ _)) (hu.trans he.symm) ?_ (by omega)
  exact fun v hv x hx a => (mem_sdiff.mp hx).2
    ((mem_filter.mp (hp hv)).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a⟩))

end

end Patch

end KX

open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : I → ℕ}
    {A B : Finset V} {L : Finset I} {i : I} {s r : ℕ}

lemma maxSubset (b : I → ℕ) (L : Finset I) (p : ℕ) :
    ∃ S ⊆ L, (∑ i ∈ S, b i) ≤ p ∧
      ∀ U ⊆ L, (∑ i ∈ U, b i) ≤ p → ∑ i ∈ U, b i ≤ ∑ i ∈ S, b i := by
  let W := L.powerset.filter fun U => ∑ i ∈ U, b i ≤ p
  obtain ⟨S,hs,h⟩ := exists_max_image W (fun U => ∑ i ∈ U, b i) (show W.Nonempty from
    ⟨∅,by simp [W]⟩)
  exact ⟨S,mem_powerset.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2,
    fun U sub ht => h U (mem_filter.mpr ⟨mem_powerset.mpr sub,ht⟩)⟩

end

section
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : I → ℕ}
    {A B : Finset V} {L : Finset I} {i : I} {s r : ℕ}

lemma Patch.one (ha : Ind G A) (hb : Ind G B) (hd : Disjoint A B)
    (hi : i ∉ L) (hs : A.card ≤ s) (hn : s+2 ≤ B.card) (hn' : B.card ≤ 2*A.card+1)
    (ht : (∑ j ∈ L, b j) + 1 = B.card) (he : b i = A.card+1)
    (hl : 1 < L.card) (hpos : 0 < r) (hmin : ∀ j ∈ L, r ≤ b j)
    (hmass : 2*s ≤ r + ∑ j ∈ L, min (b j) s)
    (hc : ∀ v ∈ B, cnt G v A ≤ 2)
    (alt : 2*B.card ≤ 3*(A.card+1) ∨ (B.filter fun v => cnt G v A = 2).card ≤ A.card) :
    Patch G b (insert i L) (A ∪ B) := by
  classical
  obtain ⟨S,sub,hu,hmax⟩ := maxSubset b L A.card
  let u := ∑ j ∈ S, b j
  have ht' : ∑ j ∈ insert i L, b j = A.card+B.card := by rw [sum_insert hi,he]; omega
  have sub' := sub.trans (subset_insert i L)
  by_cases hh : u = A.card
  · exact Patch.two ha hb hd ht' sub' hh
  have huv : 0 < u ∧ r ≤ u := by
    have hex : ∃ j ∈ L, b j ≤ A.card := by
      by_contra! hn
      have ht'' : (∑ _ ∈ L, (A.card+1)) ≤ ∑ j ∈ L, b j := sum_le_sum hn
      rw [sum_const, smul_eq_mul] at ht''
      have := Nat.mul_le_mul_right (A.card+1) (show 2 ≤ L.card by omega)
      omega
    obtain ⟨j,hj,hb⟩ := hex
    have hh := hmax {j} (singleton_subset_iff.mpr hj) (by simpa using hb)
    rw [sum_singleton] at hh
    exact ⟨lt_of_lt_of_le hpos ((hmin j hj).trans hh),(hmin j hj).trans hh⟩
  have hlt : u < A.card := lt_of_le_of_ne hu hh
  by_cases small : ∃ j ∈ L \ S, b j ≤ A.card
  · obtain ⟨j,hj,hsize⟩ := small
    obtain ⟨hL,hS⟩ := mem_sdiff.mp hj
    have huj := hmax {j} (singleton_subset_iff.mpr hL) (by simpa using hsize)
    rw [sum_singleton] at huj
    have hj' : A.card-u < b j := by
      by_contra! h
      have hb := hmax (insert j S) (insert_subset hL sub) (by
        rw [sum_insert hS];change b j + u ≤ A.card; omega)
      rw [sum_insert hS] at hb
      have := hmin j hL
      omega
    exact Patch.chooseMixed ha hb hd ht' sub' (mem_sdiff.mpr ⟨mem_insert_of_mem hL,hS⟩)
      rfl huv.1 hlt hj' (by omega) hc (.inl huj)
  push Not at small
  have total := sum_sdiff (f := b) sub
  have hbnd : (L \ S).card * (A.card+1) ≤ ∑ j ∈ L \ S, b j := by
    simpa using (sum_le_sum (s := L \ S) (f := fun _ => A.card+1) (g := b) small)
  have hcnt : (L \ S).card = 1 := by
    by_cases hz : (L \ S).card = 0
    · rw [card_eq_zero.mp hz,sum_empty] at total
      omega
    by_contra! h'
    have := Nat.mul_le_mul_right (A.card+1) (show 2 ≤ (L \ S).card by omega)
    omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hcnt
  have hlarge := small j (by rw [hj];simp)
  rw [hj,sum_singleton] at total
  have hbound : s ≤ 2*u := by
    have hTr := sum_sdiff (f := fun k => min (b k) s) sub
    rw [hj,sum_singleton] at hTr
    have l : ∑ k ∈ S, min (b k) s ≤ u := sum_le_sum fun _ _ => min_le_left _ _
    omega
  have hhigh : u+A.card+2 ≤ B.card := by unfold u;omega
  have hdbl := alt.resolve_left (by omega)
  exact Patch.chooseMixed ha hb hd ht' sub'
    (mem_sdiff.mpr ⟨mem_insert_self _ _,fun h => hi (sub h)⟩) rfl huv.1 hlt
    (by omega) (by omega) hc (.inr ⟨he,by omega,hhigh,hdbl⟩)

end

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {R : I} {T : Finset V} {i j k : I} {P Q : Box G R T}
    {S : Finset I}

def Via (P : Box G R T) (i j : I) : Prop := i ∈ P.acc ∧ ¬ P.Route (P.acc.erase j) i

lemma via_self (hi : i ∈ P.acc) : P.Via i i := ⟨hi,fun h => notMem_erase _ _ h.mem⟩

lemma Via.route (h : P.Via i j) (p : P.Route S i) (hs : S ⊆ P.acc) : P.Route S j :=
  (p.avoid j).resolve_left fun hh => h.2 (hh.mono (erase_subset_erase _ hs))

lemma Via.mem (h : P.Via i j) : j ∈ P.acc := (h.route (route_acc h.1) (Subset.refl _)).mem

lemma Via.trans (h : P.Via i j) (g : P.Via j k) : P.Via i k :=
  ⟨h.1,fun p => g.2 (h.route p (erase_subset _ _))⟩

lemma Via.rev (h : P.Via i j) (hne : i ≠ j) : P.Route (P.acc.erase i) j := by
  cases route_acc h.1 with
  | base hr => exact (h.2 (.base (mem_erase.mpr ⟨hne,hr⟩))).elim
  | @step _ _ k hi arc tail =>
    rcases tail.avoid j with left|right
    · apply False.elim
      apply h.2
      refine .step (mem_erase.mpr ⟨hne,hi⟩) arc ?_
      rwa [erase_right_comm]
    exact right

lemma Via.antisymm (h : P.Via i j) (g : P.Via j i) : i = j :=
  by_contra fun hn => g.2 (h.rev hn)

def Terminal (P : Box G R T) (i : I) : Prop :=
  i ∈ P.acc ∧ ∀ j ∈ P.acc, j ≠ i → P.Route (P.acc.erase i) j

lemma Terminal.unique (h : P.Terminal i) (v : P.Via j i) : j = i :=
  by_contra fun hn => v.2 (h.2 j v.1 hn)

noncomputable def children (P : Box G R T) (i : I) : Finset I := by
  classical exact P.acc.filter fun j => P.Via j i

lemma mem_children : j ∈ P.children i ↔ P.Via j i := by
  classical
  unfold children
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

lemma Via.less (h : P.Via i j) (hne : i ≠ j) :
    (P.children i).card < (P.children j).card := by
  apply card_lt_card
  constructor
  · exact fun _ hk => mem_children.mpr ((mem_children.mp hk).trans h)
  · exact fun hsub => hne (h.antisymm (mem_children.mp (hsub (mem_children.mpr (via_self h.mem)))))

lemma terminal_above (hi : i ∈ P.acc) : ∃ j, P.Terminal j ∧ P.Via j i := by
  have hne : (P.children i).Nonempty := ⟨i,mem_children.mpr (via_self hi)⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image _ (fun j => (P.children j).card) hne
  have h := mem_children.mp hj
  refine ⟨j,⟨h.1,?_⟩,h⟩
  intro k hk hn
  by_contra h'
  have g : P.Via k j := ⟨hk,h'⟩
  exact (g.less hn).not_ge (hmin _ (mem_children.mpr (g.trans h)))

lemma via_root (hi : i ∈ P.acc) : P.Via i R := by
  refine ⟨hi,fun p => ?_⟩
  suffices hh : ∀ {S : Finset I} {i : I}, P.Route S i → R ∈ S by exact notMem_erase _ _ (hh p)
  intro S i r
  induction r with
  | base h => exact h
  | step _ _ _ ih => exact (mem_erase.mp ih).2

lemma Terminal.not_root (h : P.Terminal i) (ha : 2 ≤ P.acc.card) : i ≠ R := by
  intro e
  subst i
  have hs : P.acc ⊆ {R} := by
    intro j hj
    exact mem_singleton.mpr (h.unique (via_root hj))
  have := card_le_card hs
  simp at this
  omega

lemma Terminal.exit_unique (h : P.Terminal i) (only : ∀ j, P.Terminal j → j = i)
    (hj : j ∈ P.acc) (hk : k ∈ P.acc) (hj' : j ≠ i) (hk' : k ≠ i)
    (aj : P.Arc i j) (ak : P.Arc i k) : j = k := by
  by_contra hn
  have hi (l) (hl : l ∈ P.acc) : P.Via i l := by
    obtain ⟨t,ht,hv⟩ := terminal_above hl
    rwa [← only t ht]
  have aux (a b) (ha : a ∈ P.acc) (hb : b ≠ i) (arc : P.Arc i a)
      (g : P.Via i b) : P.Via a b := by
    refine ⟨ha,fun e => ?_⟩
    exact g.2 (e.prepend (mem_erase.mpr ⟨hb.symm,h.1⟩) arc)
  exact hn ((aux j k hj hk' aj (hi k hk)).antisymm
    (aux k j hk hj' ak (hi j hj)))

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type}    [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Route.same {S : Finset I} (p : P.Route S i) (eq : ∀ j ∈ S, Q.A j = P.A j) :
    Q.Route S i := by
  apply p.copy
  intro k hk l hl _ a
  unfold Arc Ready at *
  rwa [eq _ hk,eq _ hl]

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Worst.exchange_leaf (w : P.Worst b) (t : P.Terminal i) (hn : i ≠ R)
    (hv : v ∈ P.pay) (hx : x ∈ P.A i) (exp : ∀ y ∈ P.pay, P.FreeAt y → Miss G y P.pay)
    (solo : ∀ y ∈ P.A i, G.Adj v y → y = x) :
    ¬P.Witness i x ∧ ∀ u ∈ P.pay, u ≠ v →
      (∀ y ∈ P.A i, G.Adj u y → y = x) → G.Adj u v := by
  obtain ⟨E,hE,hf,ha,eq,hp⟩ := w.expose hv exp
  have hi := eq _ t.1
  have he (k) (hk : k ∈ P.acc.erase i) := eq k (mem_erase.mp hk).2
  have na : Allowed R T i v := fun e => (hn e).elim
  have ns : ¬P.Witness i x := by
    rintro ⟨h,j,r,p⟩
    apply hE.solo hf na (u := x)
    · refine ⟨hi.symm ▸ h,j,?_,?_⟩
      · unfold Ready
        rw [he j p.mem]
        exact r
      rw [ha]
      exact p.same he
    rwa [hi]
  refine ⟨ns,?_⟩
  obtain ⟨L,hL,sw⟩ := swap hE.short (hi.symm ▸ hx : x ∈ E.A i) hf na (by rwa [hi])
  have ls (k) (hk : k ∈ P.acc.erase i) : L.A k = P.A k :=
    (sw.other k (mem_erase.mp hk).1).trans (he k hk)
  have sub : E.acc ⊆ L.acc := by
    rw [ha]
    intro k hk
    apply mem_acc.mpr
    by_cases e : k = i
    · subst k
      obtain ⟨y,hy⟩ := witness_of_acc t.1 hn
      have ne : y ≠ x := by rintro rfl; contradiction
      obtain ⟨hy,j,r,p⟩ := hy
      refine ((p.same ls).mono (subset_univ _)).prepend (mem_univ i) ⟨y,?_,?_⟩
      · rw [sw.here,hi]; exact mem_insert_of_mem (mem_erase.mpr ⟨ne,hy⟩)
      unfold Ready
      rw [ls _ p.mem]
      exact r
    exact ((t.2 k hk e).same ls).mono (subset_univ _)
  obtain ⟨wl,e⟩ := hE.transport hL sub
  intro u hu hne hs
  have hu' := sw.remain e.symm (hp.symm ▸ hu) hne
  obtain ⟨y,hy,adj⟩ := wl.contact hu' (sub (ha.symm ▸ t.1)) (fun e => (hn e).elim)
  rw [sw.here,hi] at hy
  rcases mem_insert.mp hy with rfl | hy
  · exact adj
  exact ((mem_erase.mp hy).1 (hs _ (mem_erase.mp hy).2 adj)).elim

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

open scoped Classical in
lemma Worst.singles (w : P.Worst b) (t : P.Terminal i) (hn : i ≠ R) (hB : Ind G P.pay) :
    (P.pay.filter fun v => cnt G v (P.A i) = 1).card ≤
      ((P.A i).filter fun x => ¬P.Witness i x).card := by
  classical
  let S := P.pay.filter fun v => cnt G v (P.A i) = 1
  have hh (v) (hv : v ∈ S) := w.contact (mem_filter.mp hv).1 t.1 (fun e => (hn e).elim)
  obtain ⟨y,_⟩ := w.hole
  have : Nonempty V := ⟨y⟩
  choose! f hf he using hh
  have hs (v) (hv : v ∈ S) := cnt_one (mem_filter.mp hv).2 (hf v hv) (he v hv)
  have h (v) (hv : v ∈ S) := w.exchange_leaf t hn (mem_filter.mp hv).1 (hf v hv)
    (fun z hz _ => hB z hz) (hs v hv)
  apply card_le_card_of_injOn f
  · exact fun v hv => mem_filter.mpr ⟨hf v hv,(h v hv).1⟩
  intro v hv u hu e
  by_contra hn'
  exact hB v (mem_filter.mp hv).1 u (mem_filter.mp hu).1
    ((h u hu).2 v (mem_filter.mp hv).1 hn' (by rw [← e]; exact hs v hv))

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma budget (P : Box G R T) (req : Request G D s m b R T) (x : V) (S : Finset I)
    (lo : ∀ i ∈ P.acc, i ∉ S → Allowed R T i x → 0 < cnt G x (P.A i)) :
    cnt G x P.pay + P.acc.card + (∑ i ∈ S ∩ P.acc, cnt G x (P.A i)) ≤ D + S.card := by
  let A := P.acc \ S
  have hb : A.card ≤ (∑ i ∈ A, cnt G x (P.A i)) + (if x ∈ T then 1 else 0) := by
    by_cases ht : x ∈ T
    · have hh : ∑ _ ∈ A.erase R, 1 ≤ ∑ i ∈ A.erase R, cnt G x (P.A i) :=
        sum_le_sum fun i hi => lo i (mem_sdiff.mp (mem_erase.mp hi).2).1
          (mem_sdiff.mp (mem_erase.mp hi).2).2 (fun e => ((mem_erase.mp hi).1 e).elim)
      have hs := sum_le_sum_of_subset (f := fun i => cnt G x (P.A i)) (erase_subset R A)
      simp only [sum_const,smul_eq_mul,mul_one] at hh
      rw [if_pos ht]
      by_cases h : R ∈ A
      · have := card_erase_add_one h; omega
      rw [erase_eq_of_notMem h] at hh; omega
    have hh : ∑ _ ∈ A, 1 ≤ ∑ i ∈ A, cnt G x (P.A i) :=
      sum_le_sum fun i hi => lo i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 (fun _ => ht)
    simpa [ht] using hh
  have hd : G.degree x + (if x ∈ T then 1 else 0) ≤ D := by
    split
    · next ht => have := req.low x ht; omega
    simpa using (G.degree_le_maxDegree x).trans req.clean.degree
  have hdeg := P.split_degree x
  have sub : S ∩ P.acc ⊆ P.acc := inter_subset_right
  have hsum := sum_sdiff (f := fun i => cnt G x (P.A i)) sub
  have he := card_sdiff_add_card_eq_card sub
  have ha : P.acc \ (S ∩ P.acc) = A := by ext; simp [A]
  rw [ha] at hsum he
  have := card_le_card (show S ∩ P.acc ⊆ S from inter_subset_left)
  omega

lemma Worst.pair_bound (w : P.Worst b) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hv : v ∈ P.pay) (hi : i ∈ P.acc) (hj : j ∈ P.acc)
    (hn : i ≠ j) : cnt G v (P.A i) + cnt G v (P.A j) ≤ 3 := by
  have h := P.budget req v {i,j} (fun k hk _ ha => cnt_pos.mpr (w.contact hv hk ha))
  have hs : ({i,j} : Finset I) ⊆ P.acc := insert_subset hi (singleton_subset_iff.mpr hj)
  rw [inter_eq_left.mpr hs,sum_pair hn,card_pair hn] at h
  omega

lemma Worst.single_bound (w : P.Worst b) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hv : v ∈ P.pay) (hi : i ∈ P.acc) :
    cnt G v (P.A i) ≤ 2 := by
  have h := P.budget req v {i} (fun k hk _ ha => cnt_pos.mpr (w.contact hv hk ha))
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr hi),sum_singleton,card_singleton] at h
  omega

lemma Terminal.cost (t : P.Terminal i) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hx : x ∈ P.A i) (hn : ¬P.Witness i x) :
    cnt G x P.pay ≤ 2 := by
  have h := P.budget req x {i} (by
    intro j hj hne ha
    by_contra h
    rw [cnt_pos] at h
    push Not at h
    exact hn ⟨hx,j,⟨ha,h⟩,t.2 j hj (by simpa using hne)⟩)
  rw [card_singleton] at h
  omega

lemma Terminal.only_cost (t : P.Terminal i) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (hx : x ∈ P.A i) (only : ∀ j, P.Terminal j → j = i) :
    cnt G x P.pay ≤ 3 := by
  by_cases hw : P.Witness i x
  · obtain ⟨_,j,r,p⟩ := hw
    obtain ⟨hn,hj⟩ := mem_erase.mp p.mem
    have h := P.budget req x {i,j} (by
      intro k hk hne ha
      simp only [mem_insert,mem_singleton,not_or] at hne
      by_contra h
      rw [cnt_pos] at h
      push Not at h
      exact hne.2 (t.exit_unique only hk hj hne.1 hn ⟨x,hx,ha,h⟩ ⟨x,hx,r⟩))
    rw [card_pair hn.symm] at h
    omega
  exact (t.cost req eq hx hw).trans (by decide)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Worst.singles_lt (w : P.Worst b) (t : P.Terminal i) (hn : i ≠ R) (hB : Ind G P.pay) :
    (P.pay.filter fun v => cnt G v (P.A i) = 1).card < b i := by
  classical
  apply lt_of_le_of_lt (w.singles t hn hB)
  have hc := w.short i
  simp [hn] at hc
  rw [← hc]
  obtain ⟨x,hx⟩ := witness_of_acc t.1 hn
  exact card_lt_card ⟨filter_subset _ _,fun h => (mem_filter.mp (h hx.1)).2 hx⟩

lemma Worst.only_count (w : P.Worst b) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (t : P.Terminal i) (hn : i ≠ R) (hB : Ind G P.pay)
    (only : ∀ j, P.Terminal j → j = i) : 2*P.pay.card ≤ 3*b i := by
  classical
  have hl : ∑ _ ∈ P.pay, 2 ≤ (∑ v ∈ P.pay, cnt G v (P.A i)) +
      (P.pay.filter fun v => cnt G v (P.A i) = 1).card := by
    rw [← Nat.cast_id (P.pay.filter fun v => cnt G v (P.A i) = 1).card,← sum_boole,
      ← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    have := cnt_pos.mpr (w.contact hv t.1 (fun e => (hn e).elim))
    split <;> omega
  have hu : (∑ x ∈ P.A i, cnt G x P.pay) +
      ((P.A i).filter fun x => ¬P.Witness i x).card ≤ ∑ _ ∈ P.A i, 3 := by
    rw [← Nat.cast_id ((P.A i).filter fun x => ¬P.Witness i x).card,← sum_boole,
      ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    split
    · next h => have := t.cost req eq hx h; omega
    exact (Nat.add_zero _).le.trans (t.only_cost req eq hx only)
  have hc := w.short i
  simp [hn] at hc
  rw [sum_const,smul_eq_mul,mul_comm,cnt_symm] at hl
  rw [sum_const,smul_eq_mul,mul_comm _ 3,hc] at hu
  have := w.singles t hn hB
  omega

lemma Worst.tall (w : P.Worst b) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (ha : 2 ≤ P.acc.card) (hB : Ind G P.pay) :
    ∃ i ∈ P.acc, i ≠ R ∧ P.pay.card < 2*b i ∧
      (2*P.pay.card ≤ 3*b i ∨ (P.pay.filter fun v => cnt G v (P.A i) = 2).card < b i) := by
  classical
  obtain ⟨k,hk,_⟩ := terminal_above P.root_mem
  let L := P.acc.filter P.Terminal
  obtain ⟨i,hi,hm⟩ := exists_max_image L b ⟨k,mem_filter.mpr ⟨hk.1,hk⟩⟩
  have t := (mem_filter.mp hi).2
  have hn := t.not_root ha
  refine ⟨i,t.1,hn,?_⟩
  by_cases only : ∀ j, P.Terminal j → j = i
  · have h := w.only_count req eq t hn hB only
    have := req.pos i
    exact ⟨by omega,.inl h⟩
  push Not at only
  obtain ⟨j,tj,hne⟩ := only
  have hc : (P.pay.filter fun v => cnt G v (P.A i) = 2).card < b i := by
    apply lt_of_lt_of_le _ (hm j (mem_filter.mpr ⟨tj.1,tj⟩))
    apply lt_of_le_of_lt _ (w.singles_lt tj (tj.not_root ha) hB)
    apply card_le_card
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have := cnt_pos.mpr (w.contact hv tj.1 (fun e => (tj.not_root ha e).elim))
    have := w.pair_bound req eq hv t.1 tj.1 hne.symm
    exact mem_filter.mpr ⟨hv,by omega⟩
  have hs := w.singles_lt t hn hB
  have hl : P.pay ⊆ (P.pay.filter fun v => cnt G v (P.A i) = 1) ∪
      (P.pay.filter fun v => cnt G v (P.A i) = 2) := by
    intro v hv
    have := w.single_bound req eq hv t.1
    have := cnt_pos.mpr (w.contact hv t.1 (fun e => (hn e).elim))
    simp only [mem_union,mem_filter,hv,true_and]
    omega
  have := (card_le_card hl).trans (card_union_le _ _)
  exact ⟨by omega,.inr hc⟩

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma assemble {S : Finset I} {A : Finset V} (hp : Patch G b S A) (J : I → Finset V)
    (hk : ∀ k ∉ S, (J k).card = b k ∧ Ind G (J k) ∧ Disjoint (J k) A)
    (hd : ∀ k ∉ S, ∀ l ∉ S, k ≠ l → Disjoint (J k) (J l))
    (hr : R ∉ S) (hT : Disjoint (J R) T) (ht : ∑ k, b k = Fintype.card V) :
    Full G b R T := by
  obtain ⟨K,hK,d⟩ := hp
  let L (k) := if k ∈ S then K k else J k
  have dis (k l) (hn : k ≠ l) : Disjoint (L k) (L l) := by
    unfold L
    split <;> split
    · exact d _ ‹_› _ ‹_› hn
    · exact (hk l ‹_›).2.2.symm.mono_left (hK k ‹_›).1
    · exact (hk k ‹_›).2.2.mono_right (hK l ‹_›).1
    · exact hd _ ‹_› _ ‹_› hn
  have hl (k) : (L k).card = b k ∧ Ind G (L k) := by
    unfold L
    split
    · exact ⟨(hK k ‹_›).2.2,(hK k ‹_›).2.1⟩
    exact ⟨(hk k ‹_›).1,(hk k ‹_›).2.1⟩
  have safe (k) (x) (hx : x ∈ L k) : Allowed R T k x := by
    rintro rfl
    simp only [L,if_neg hr] at hx
    exact disjoint_left.mp hT hx
  let M : Box G R T := ⟨L,fun {k l _} h g => by_contra fun ne =>
    disjoint_left.mp (dis k l ne) h g,fun {k _ _} h g => (hl k).2 _ h _ g,
    fun h => safe _ _ h⟩
  exact M.full (fun k => (hl k).1) ht

lemma Shift.clear (h : P.Shift Q b P.acc i) (hj : j ∈ P.acc) :
    Disjoint (Q.A j) P.pay := by
  apply Finset.disjoint_left.mpr
  intro v hv hp
  by_cases hf : P.FreeAt v
  · exact h.2.1 v hf j hv
  unfold FreeAt at hf
  push Not at hf
  obtain ⟨k,hk⟩ := hf
  have hn : k ∉ P.acc := fun he => mem_pay.mp hp k he hk
  have he := Q.uniq hv (show v ∈ Q.A k by rwa [h.2.2.1 k hn])
  exact hn (he ▸ hj)

lemma Worst.splice (w : P.Worst b) (h : P.Shift Q b P.acc i) (hn : i ≠ R)
    (hp : Patch G b (insert i P.rest) (Q.A i ∪ P.pay)) : False := by
  apply w.no
  have ne (k) (hk : k ∉ insert i P.rest) : k ≠ i ∧ k ∈ P.acc := by
    simpa [mem_rest] using hk
  apply assemble hp Q.A _ _ (by simp [hn.symm,mem_rest,P.root_mem])
    (disjoint_left.mpr fun _ hx => Q.safe hx rfl) w.total
  · intro k hk
    obtain ⟨hnk,ha⟩ := ne k hk
    refine ⟨by simpa [hnk] using h.1 k,fun _ hx _ hy => Q.ind hx hy,?_⟩
    apply disjoint_union_right.mpr
    exact ⟨disjoint_left.mpr fun _ hx hy => hnk (Q.uniq hx hy),h.clear ha⟩
  · intro k _ l _ hne
    exact disjoint_left.mpr fun _ hx hy => hne (Q.uniq hx hy)

end

section
variable {V I : Type} [Fintype V] [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma two_mass (P : Box G R T) (req : Request G D s m b R T) (eq : 1 + P.acc.card = D) :
    2*s ≤ b R + ∑ j ∈ P.rest, min (b j) s := by
  have h : ∑ i ∈ P.acc.erase R, min (b i) s ≤ ∑ _ ∈ P.acc.erase R, s :=
    sum_le_sum fun _ _ => min_le_right _ _
  rw [sum_const,smul_eq_mul] at h
  have hh : (∑ i ∈ P.rest, min (b i) s) + (∑ i ∈ P.acc, min (b i) s) =
      ∑ i, min (b i) s := sum_sdiff (subset_univ _)
  rw [← add_sum_erase _ _ P.root_mem] at hh
  have he : D = (P.acc.erase R).card + 2 := by have := card_erase_add_one P.root_mem; omega
  have hm := req.fits.mass
  rw [he,add_mul] at hm
  omega

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Worst.one_large (w : P.Worst b) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (ha : 2 ≤ P.acc.card) (hB : Ind G P.pay) : False := by
  obtain ⟨i,hi,hn,hcap,alt⟩ := w.tall req eq ha hB
  obtain ⟨Q,h⟩ := (route_acc hi).shift w.short
  have hc : (Q.A i).card + 1 = b i := by simpa using h.1 i
  have he : D-P.acc.card = 1 := by omega
  have hm := w.more req
  have hs := w.surplus req
  rw [he,one_mul] at hs
  apply w.splice h hn
  refine Patch.one (fun _ hx _ hy => Q.ind hx hy) hB (h.clear hi) (by simp [mem_rest,hi])
    (s := s) (by have := req.fits.cap i; omega) (by omega) (by omega) w.total_pay.symm hc.symm
    (by omega) (req.pos R) (fun j _ => req.least j) (P.two_mass req eq)
    (fun v hv => (cnt_mono h.2.2.2).trans (w.single_bound req eq hv hi)) ?_
  rcases alt with hu|hu
  · exact .inl (by omega)
  right
  refine le_trans (card_le_card ?_) (show (P.pay.filter fun v => cnt G v (P.A i) = 2).card ≤
    (Q.A i).card by omega)
  intro v hv
  obtain ⟨hv,heq⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,le_antisymm (w.single_bound req eq hv hi) (heq ▸ cnt_mono h.2.2.2)⟩

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B C U S A : Finset V} {u v x y z : V} {k : ℕ}

lemma Joined.edges (h : Joined G C) (hv : v ∈ C) :
    2*C.card ≤ 2 + ∑ x ∈ C, cnt G x C := by
  let L := C.powerset.filter fun S => v ∈ S ∧ 2*S.card ≤ 2 + ∑ x ∈ S, cnt G x S
  have hl : L.Nonempty := ⟨{v},by simp [L,hv]⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image L card hl
  obtain ⟨sub,hv',he⟩ := mem_filter.mp hs
  have hs' := mem_powerset.mp sub
  have ha : C ⊆ S := by
    apply h (· ∈ S) ⟨v,hv,hv'⟩
    intro x _ hx y hy e
    by_contra hn
    have h' : insert y S ∈ L := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hs'),mem_insert_of_mem hv',?_⟩
      rw [card_insert_of_notMem hn,show insert y S = {y} ∪ S by simp,
        sum_union (by simp [hn])]
      simp_rw [cnt_plus G _ (show Disjoint ({y} : Finset V) S by simp [hn])]
      rw [sum_add_distrib,sum_add_distrib,cnt_symm G S {y}]
      simp only [sum_singleton]
      have hp : 0 < cnt G y S := cnt_pos.mpr ⟨x,hx,e.symm⟩
      omega
    have := hm _ h'
    rw [card_insert_of_notMem hn] at this
    omega
  rwa [Subset.antisymm ha hs']

lemma Joined.shore (h : Joined G (A ∪ B)) (ne : (A ∪ B).Nonempty)
    (ha : Ind G A) (hb : Ind G B) (hd : Disjoint A B)
    (deg : ∀ v ∈ B, cnt G v A ≤ 2) : A.card ≤ B.card + 1 := by
  obtain ⟨v,hv⟩ := ne
  have he := h.edges hv
  have zero (S : Finset V) (hi : Ind G S) : ∑ v ∈ S, cnt G v S = 0 := by
    apply sum_eq_zero
    intro v hv
    by_contra! hn
    obtain ⟨u,hu,a⟩ := cnt_pos.mp (Nat.pos_of_ne_zero hn)
    exact hi _ hv _ hu a
  rw [card_union_of_disjoint hd,sum_union hd] at he
  simp_rw [cnt_plus G _ hd] at he
  rw [sum_add_distrib,sum_add_distrib,zero _ ha,zero _ hb,cnt_symm G A B] at he
  have hh : ∑ v ∈ B, cnt G v A ≤ ∑ _ ∈ B, 2 := sum_le_sum deg
  rw [sum_const,smul_eq_mul] at hh
  omega

lemma portion (ha : Ind G A) (hb : Ind G B) (hd : Disjoint A B)
    (deg : ∀ v ∈ B, cnt G v A ≤ 2) (hk : B.card + k ≤ A.card) :
    ∃ S, Sealed G (A ∪ B) S ∧ (A ∩ S).card = (B ∩ S).card + k := by
  classical
  let U := A ∪ B
  let L := U.powerset.filter fun S => Sealed G U S ∧ (A ∩ S).card ≤ (B ∩ S).card + k
  have hl : L.Nonempty := ⟨∅,mem_filter.mpr ⟨by simp,by simp [Sealed],by simp⟩⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image L card hl
  obtain ⟨sub,hc,he⟩ := mem_filter.mp hs
  refine ⟨S,hc,le_antisymm he ?_⟩
  by_contra! hn
  have hs' := mem_powerset.mp sub
  have hu : ¬ U ⊆ S := by
    intro hy
    rw [inter_eq_left.mpr (subset_union_left.trans hy),
      inter_eq_left.mpr (subset_union_right.trans hy)] at hn
    omega
  obtain ⟨v,hv,hnv⟩ := not_subset.mp hu
  obtain ⟨C,hC,hv',h,hsC⟩ := cluster G (mem_sdiff.mpr ⟨hv,hnv⟩)
  have hu' : C ⊆ A ∪ B := hC.trans sdiff_subset
  have hdis : Disjoint S C := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hC hy)).2 hx
  have hsplit : C = (A ∩ C) ∪ (B ∩ C) := by rw [← union_inter_distrib_right,inter_eq_right.mpr hu']
  have hcount : (A ∩ C).card ≤ (B ∩ C).card+1 := by
    have hj := h
    rw [hsplit] at hj
    exact hj.shore (by rw [← hsplit]; exact ⟨v,hv'⟩) (ha.mono inter_subset_left)
      (hb.mono inter_subset_left) (hd.mono inter_subset_left inter_subset_left)
      (fun x hx => (cnt_mono inter_subset_left).trans (deg x (mem_inter.mp hx).1))
  have hnew : S ∪ C ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hs' hu'),?_,?_⟩
    · intro x hx y hy adj
      rcases mem_union.mp hx with hx|hx
      · exact mem_union_left _ (hc x hx y hy adj)
      by_cases e : y ∈ S
      · exact mem_union_left _ e
      exact mem_union_right _ (hsC x hx y (mem_sdiff.mpr ⟨hy,e⟩) adj)
    rw [inter_union_distrib_left,inter_union_distrib_left,
      card_union_of_disjoint (hdis.mono inter_subset_right inter_subset_right),
      card_union_of_disjoint (hdis.mono inter_subset_right inter_subset_right)]
    omega
  exact (card_lt_card (show S ⊂ S ∪ C from
    ⟨subset_union_left,fun hs => hnv (hs (mem_union_right _ hv'))⟩)).not_ge (hm _ hnew)

lemma rotate (ha : Ind G A) (hb : Ind G B) (hd : Disjoint A B)
    (deg : ∀ v ∈ B, cnt G v A ≤ 2) (hk : B.card + k ≤ A.card) :
    ∃ X Y, Ind G X ∧ Ind G Y ∧ Disjoint X Y ∧ X ∪ Y = A ∪ B ∧
      X.card + k = A.card ∧ Y.card = B.card + k := by
  obtain ⟨S,hs,h⟩ := portion ha hb hd deg hk
  have aux (L M : Finset V) (hl : Ind G L) (hm : Ind G M) (hu : L ∪ M = A ∪ B) :
      Ind G ((L \ S) ∪ (M ∩ S)) ∧ ((L \ S) ∪ (M ∩ S)).card + (L ∩ S).card =
        L.card + (M ∩ S).card := by
    constructor
    · apply (hl.mono sdiff_subset).join (hm.mono inter_subset_left)
      intro v hv x hx e
      exact (mem_sdiff.mp hx).2 (hs v (mem_inter.mp hv).2 x
        (hu ▸ mem_union_left M (mem_sdiff.mp hx).1) e)
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)]
    have := card_sdiff_add_card_inter L S
    omega
  obtain ⟨hi,he⟩ := aux A B ha hb rfl
  obtain ⟨hj,hf⟩ := aux B A hb ha (union_comm _ _)
  refine ⟨_,_,hi,hj,?_,?_,by omega,by omega⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    have : x ∈ A → x ∉ B := fun h => Finset.disjoint_left.mp hd h
    simp only [mem_union,mem_sdiff,mem_inter] at hx hy
    tauto
  ext x
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

end

end KX


-- Assemble the contradiction for one payer color, including the exceptional bipartite case.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T}

lemma Worst.one_small (w : P.Worst b) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (ha : P.acc.card < 2) (hB : Ind G P.pay) : False := by
  have hD := req.hd
  have hd : D = 2 := by omega
  have hs := w.surplus req
  rw [show D - P.acc.card = 1 by omega,one_mul] at hs
  have hR : (P.A R).card + 1 = b R := by simpa using w.short R
  have ht := card_sdiff_add_card_inter P.pay T
  have hnum : (P.A R).card + 1 ≤ (P.pay \ T).card := by
    rcases T.eq_empty_or_nonempty with h|h
    · have := req.fits.cap R
      subst T; rw [sdiff_empty]
      omega
    have := (card_le_card (show P.pay ∩ T ⊆ T from inter_subset_right)).trans req.bound
    have := req.small h
    omega
  have deg (v) (_ : v ∈ P.A R) : cnt G v (P.pay \ T) ≤ 2 := by
    have := cnt_mono (v := v) (G := G) (show P.pay \ T ⊆ P.pay from sdiff_subset)
    have := P.split_degree v
    have := (G.degree_le_maxDegree v).trans req.clean.degree
    omega
  have dis : Disjoint (P.pay \ T) (P.A R) :=
    disjoint_left.mpr fun _ h => mem_pay.mp (mem_sdiff.mp h).1 R P.root_mem
  obtain ⟨X,Y,hX,hY,hxy,hu,hx,hy⟩ := KX.rotate (hB.mono sdiff_subset)
    (fun _ hx _ hy => P.ind hx hy) dis deg hnum
  have no (v) (hv : v ∈ X ∪ Y) : v ∉ T := by
    rw [hu] at hv
    rcases mem_union.mp hv with h|h
    · exact (mem_sdiff.mp h).2
    exact P.safe h rfl
  have disX : Disjoint X (P.pay ∩ T) :=
    disjoint_left.mpr fun v hv h => no v (mem_union_left _ hv) (mem_inter.mp h).2
  have hi : Ind G (X ∪ (P.pay ∩ T)) := by
    apply hX.join (hB.mono inter_subset_left)
    intro y h x _ a
    have := req.low y (mem_inter.mp h).2
    have := P.split_degree y
    have hh : 0 < G.degree y := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨x,(G.mem_neighborFinset _ _).mpr a⟩
    omega
  have total := w.total_pay
  have hp : Patch G b P.rest (X ∪ (P.pay ∩ T)) :=
    Patch.slots hi (by rw [card_union_of_disjoint disX]; omega)
  have only (k) (hk : k ∉ P.rest) : k = R := by
    have : k ∈ P.acc := by simpa [mem_rest] using hk
    exact card_le_one.mp (by omega : P.acc.card ≤ 1) _ this _ P.root_mem
  apply w.no
  apply assemble hp (fun _ => Y) _ _ (by simp [mem_rest,P.root_mem])
    (disjoint_left.mpr fun x h => no x (mem_union_right _ h)) w.total
  · intro k hk
    rw [only k hk]
    exact ⟨by omega,hY,disjoint_union_right.mpr ⟨hxy.symm,disjoint_left.mpr fun x h g =>
      no x (mem_union_right _ h) (mem_inter.mp g).2⟩⟩
  · exact fun k hk l hl ne => (ne ((only k hk).trans (only l hl).symm)).elim

lemma Best.not_one (w : P.Best b 1) (req : Request G D s m b R T)
    (eq : 1 + P.acc.card = D) (base : Equity D) : False := by
  have h := w.independent req eq base
  rcases lt_or_ge P.acc.card 2 with ha|ha
  · exact w.toWorst.one_small req eq ha h
  exact w.toWorst.one_large req eq ha h

end

end Box

end KX


-- At least two payer colors. Prepare the smaller-degree hypothesis for residual lists and auxiliary colorings.
open Finset SimpleGraph
open OMA.S_prescribed_class_sizes_connected_max_degree_delta
namespace KX
section
variable {V I : Type} [Fintype V]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {q s m : ℕ}

lemma ofB {r : ℕ} {b : Fin r → ℕ} {A : Fin r → Finset V} {R : Fin r}
    (hc : IsBColoring G b A) (ht : Disjoint (A R) T) : Full G b R T := by
  choose c h using hc.1
  have he (i) (x) : c x = i ↔ x ∈ A i := by
    refine ⟨fun e => e ▸ h x,fun hx => ?_⟩
    exact by_contra fun hn => Finset.disjoint_left.mp (hc.2.1 _ _ hn) (h x) hx
  refine ⟨c,fun u v a e => ?_,fun i => ?_,fun x hx e =>
    Finset.disjoint_left.mp ht ((he R x).mp e) hx⟩
  · have hh := hc.2.2.1 (c v)
    rw [isIndepSet_iff] at hh
    exact hh ((he _ _).mp e) (h v) a.ne a
  rw [show (univ.filter fun v => c v = i) = A i by ext; simp [he]]
  exact hc.2.2.2 i

end

section
variable {V I : Type} [Fintype V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m : ℕ}

lemma Fits.raise (hf : Fits q s b) (ht : ∑ i, b i = q*m + (∑ i, b i)%q)
    (hq : 0 < q) : Fits q m b := by
  have hs : s ≤ m := by
    have h := hf.mass.trans (sum_le_sum (s := univ) (fun i _ => min_le_left (b i) s))
    have := Nat.mod_lt (∑ i, b i) hq
    by_contra! hn
    have := Nat.mul_le_mul_left q hn
    rw [Nat.mul_succ] at this
    omega
  rcases hs.eq_or_lt with h|h
  · rwa [← h]
  have cap (i) : b i ≤ m := le_trans (hf.cap i) h
  refine ⟨fun i => (cap i).trans (Nat.le_succ _),?_⟩
  simp_rw [fun i => min_eq_left (cap i)]
  omega

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m : ℕ}

lemma Good.full (ih : Good q) (hq : 2 ≤ q) (g : Clean G q) (hf : Fits q s b)
    (ht : ∑ i, b i = Fintype.card V) (hp : ∀ i, 0 < b i)
    (he : Fintype.card I = q → Fintype.card V % q ≠ 0)
    (hT : T.card ≤ 2*(q-1)) (hd : ∀ v ∈ T, G.degree v + 2 ≤ q)
    (hr : T.Nonempty → q < Fintype.card I ∧ b R + 2 ≤ s ∧ ∀ i, b R ≤ b i) :
    Full G b R T := by
  let e := (Fintype.equivFin I).symm
  let n := Fintype.card V
  have hpos : 0 < q := by omega
  have hn := (Nat.div_add_mod n q).symm
  have hs : s ≤ n/q := (Nat.le_div_iff_mul_le hpos).mpr (by
    rw [mul_comm]
    exact hf.mass.trans ((sum_le_sum (fun i _ => min_le_left (b i) s)).trans ht.le))
  have hf' : Fits q (n/q) (b ∘ e) := by
    have a : Fits q s (b ∘ e) :=
      ⟨fun i => hf.cap _,by have := hf.mass; rw [← e.sum_comp (fun i => min (b i) s)] at this; exact this⟩
    exact a.raise (by rw [show (∑ i, (b ∘ e) i) = n from (e.sum_comp b).trans ht]; exact hn) hpos
  have hc := splitMass hf'.cap
  have ht' : (∑ i, (b ∘ e) i) = n := (e.sum_comp b).trans ht
  have hcnt : (univ.filter fun i => (b ∘ e) i = n/q + 1).card ≤ n%q := by
    have := hf'.mass
    omega
  obtain ⟨A,hA,d⟩ := ih G g.degree g.clique (fun e C k hk ho => g.cycle e k hk ho C)
    _ _ _ hn (Nat.mod_lt n hpos) (fun _ eq h => (he eq h).elim)
    (b ∘ e) (fun i => hp _) ht' hf'.cap hcnt T (e.symm R) hT hd
    (fun h => by simpa [Function.comp_def] using
      (show q < Fintype.card I ∧ b R + 2 ≤ n/q ∧ ∀ i, b R ≤ b (e i) from
        ⟨(hr h).1,(hr h).2.1.trans hs,fun i => (hr h).2.2 _⟩))
  obtain ⟨c,hc,hs,ht⟩ := ofB hA d
  refine ⟨fun x => e (c x),fun x y a => e.injective.ne (hc x y a),?_,?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    simpa using hs i
  exact fun x hx h => ht x hx (e.eq_symm_apply.mpr h)

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [DecidableEq I] {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}

structure Paint (G : SimpleGraph V) (U : Finset V) (L : Finset I) (b : I → ℕ)
    (c : V → I) : Prop where
  mem : ∀ x ∈ U, c x ∈ L
  edge : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x ≠ c y
  size : ∀ i ∈ L, (U.filter fun x => c x = i).card = b i

end

section
variable {V I : Type}  {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}

structure Admits (q s : ℕ) (L : Finset I) (b : I → ℕ) : Prop where
  cap : ∀ i ∈ L, b i ≤ s+1
  mass : q*s ≤ ∑ i ∈ L, min (b i) s

lemma Admits.toFits (h : Admits q s L b) : Fits q s (fun i : L => b i.val) := by
  refine ⟨fun i => h.cap _ i.property,?_⟩
  simpa only [sum_subtype L (fun _ => Iff.rfl) (fun i => min (b i) s)] using h.mass

end

section
variable {V I : Type} [DecidableEq I] {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}

lemma Paint.patch (h : Paint G U L b c) : Patch G b L U := by
  refine ⟨fun i => U.filter fun x => c x = i,fun i hi => ⟨filter_subset _ _,?_,h.size i hi⟩,?_⟩
  · intro x hx y hy a
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    exact h.edge _ hx _ hy a (he.trans hf.symm)
  · intro i _ j _ hn
    exact disjoint_left.mpr fun _ hx hy => hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

lemma Paint.include (h : Paint G U S b c) (hs : S ⊆ L) (hz : ∀ i ∈ L, i ∉ S → b i = 0) :
    Paint G U L b c := by
  refine ⟨fun x hx => hs (h.mem x hx),h.edge,fun i hi => ?_⟩
  by_cases he : i ∈ S
  · exact h.size i he
  rw [hz _ hi he,card_eq_zero,filter_eq_empty_iff]
  exact fun x hx e => he (e ▸ h.mem _ hx)

end

section
variable {V I : Type} [DecidableEq I] {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}
variable [DecidableEq V]

lemma paint_subtype (r : I) (g : ↥U → ↥L)
    (hedge : ∀ x y, (G.induce (U : Set V)).Adj x y → g x ≠ g y)
    (hsize : ∀ i, (univ.filter fun v => g v = i).card = b i.val) :
    ∃ c, Paint G U L b c ∧ ∀ v ∈ U, ∀ hv : v ∈ U, c v = (g ⟨v,hv⟩).val := by
  let f (v : V) := if hv : v ∈ U then (g ⟨v,hv⟩).val else r
  have e (v) (hv : v ∈ U) : f v = (g ⟨v,hv⟩).val := dif_pos hv
  refine ⟨f,⟨?_,?_,?_⟩,fun v _ hv => e v hv⟩
  · intro x hx
    rw [e x hx]
    exact (g _).property
  · intro x hx y hy a h
    rw [e x hx,e y hy] at h
    exact hedge ⟨x,hx⟩ ⟨y,hy⟩ a (Subtype.ext h)
  · intro i hi
    rw [← hsize ⟨i,hi⟩]
    symm
    refine card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      exact mem_filter.mpr ⟨v.property,(e _ v.property).trans
        (congrArg Subtype.val (mem_filter.mp hv).2)⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext ((e x hx).symm.trans he)⟩,rfl⟩

end

section
variable {V I : Type} [DecidableEq I] {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}
variable [DecidableEq V] [DecidableRel G.Adj]

lemma Good.paint [Fintype V] (ih : Good q) (hq : 2 ≤ q)
    (hg : Clean (G.induce (U : Set V)) q) (hf : Admits q s L b)
    (ht : ∑ i ∈ L, b i = U.card) (hp : ∀ i ∈ L, 0 < b i)
    (he : L.card = q → U.card % q ≠ 0) (hr : R ∈ L)
    (hT : T.card ≤ 2*(q-1)) (hd : ∀ v ∈ T, cnt G v U + 2 ≤ q)
    (hmin : T.Nonempty → q < L.card ∧ b R + 2 ≤ s ∧ ∀ i ∈ L, b R ≤ b i) :
    ∃ c, Paint G U L b c ∧ ∀ x ∈ U, x ∈ T → c x ≠ R := by
  classical
  let T' := univ.filter fun v : (U : Set V) => v.val ∈ T
  have ht' : ∑ i : L, b i.val = Fintype.card ↥U := by
    rw [← sum_subtype L (fun _ => Iff.rfl) b,Fintype.card_coe,ht]
  have hT' : T'.card ≤ T.card := card_le_card_of_injOn Subtype.val
    (fun _ hv => (mem_filter.mp hv).2) (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨f,hf',hs,hb⟩ := ih.full (R := (⟨R,hr⟩ : L)) hq hg hf.toFits ht'
    (fun i => hp _ i.property) (by simpa using he)
    (hT'.trans hT) (fun v hv => by rw [degree_in G U v]; exact hd _ (mem_filter.mp hv).2)
    (by
      rintro ⟨v,hv⟩
      obtain ⟨h,h',h''⟩ := hmin ⟨_,(mem_filter.mp hv).2⟩
      exact ⟨by simpa using h,h',fun i => h'' _ i.property⟩)
  obtain ⟨c,hc,e⟩ := paint_subtype R f hf' hs
  refine ⟨c,hc,fun x hx htx he => ?_⟩
  exact hb ⟨x,hx⟩ (mem_filter.mpr ⟨mem_univ _,htx⟩) (Subtype.ext ((e _ hx hx).symm.trans he))

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [DecidableEq I] {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}

def Usable (q s : ℕ) (L : Finset I) (b : I → ℕ) : Prop :=
  Admits q s L b ∧
    ((L.filter fun i => 0 < b i).card = q → (∑ i ∈ L, b i) % q = 0 → (∑ i ∈ L, b i) ≤ q)

end

section
variable {V I : Type}  {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}

lemma Admits.usable (h : Admits q s L b) (hp : ∀ i ∈ L, 0 < b i) (hm : q < L.card) :
    Usable q s L b := by
  refine ⟨h,fun e => ?_⟩
  rw [filter_true_of_mem hp] at e
  omega

end

section
variable {V I : Type} [DecidableEq I] {G : SimpleGraph V} {R : I} {T U A : Finset V}
    {L S : Finset I} {b : I → ℕ} {q s : ℕ} {c d : V → I}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma Good.openPaint [Nonempty I] (ih : Good q) (hq : 2 ≤ q)
    (hg : Clean (G.induce (U : Set V)) q) (hf : Usable q s L b)
    (ht : ∑ i ∈ L, b i = U.card) : ∃ c, Paint G U L b c := by
  classical
  let S := L.filter fun i => 0 < b i
  have hs : S ⊆ L := filter_subset _ _
  have hp (i) (hi : i ∈ S) : 0 < b i := (mem_filter.mp hi).2
  have hz (i) (_ : i ∈ L) (hi : i ∉ S) : b i = 0 := by
    by_contra! hn
    exact hi (mem_filter.mpr ⟨‹i ∈ L›,Nat.pos_of_ne_zero hn⟩)
  have ht' : ∑ i ∈ S, b i = U.card := (sum_subset hs hz).trans ht
  have hf' : Admits q s S b := by
    refine ⟨fun i hi => hf.1.cap _ (hs hi),?_⟩
    rw [sum_subset hs (fun i hi hn => by simp [hz i hi hn])]
    exact hf.1.mass
  suffices ∃ c, Paint G U S b c by
    obtain ⟨c,h⟩ := this
    exact ⟨c,h.include hs hz⟩
  by_cases small : U.card ≤ q
  · have hcap (i) (hi : i ∈ S) : b i ≤ 1 := by
      have hm := hf'.mass.trans (sum_le_sum fun j _ => min_le_left (b j) s)
      have hle : s ≤ 1 := by
        by_contra! hn
        have h := Nat.mul_le_mul_left q hn
        rw [Nat.mul_succ,mul_one] at h
        omega
      rcases hle.eq_or_lt with he|he
      · subst s
        have heq : (∑ j ∈ S, min (b j) 1) = ∑ j ∈ S, b j := by
          have := hf'.mass; rw [mul_one] at this
          exact le_antisymm (sum_le_sum fun j _ => min_le_left _ _) (by omega)
        have h := (sum_eq_sum_iff_of_le (s := S) (fun j _ => min_le_left (b j) 1)).mp heq i hi
        omega
      have := hf'.cap i hi; omega
    obtain ⟨f,he,hc⟩ := singles (G := G.induce (U : Set V)) (b := fun i : S => b i.val)
      (by rw [← sum_subtype S (fun _ => Iff.rfl) b,ht']; simp) (fun i => hcap _ i.property)
    obtain ⟨c,h,_⟩ := paint_subtype (Classical.arbitrary I) f he hc
    exact ⟨c,h⟩
  have hne : S.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at ht'
    omega
  obtain ⟨r,hr⟩ := hne
  have hex (e : S.card = q) (h : U.card % q = 0) : False := by
    have := hf.2 e (ht.symm ▸ h)
    omega
  obtain ⟨c,h,_⟩ := ih.paint hq hg hf' ht' hp hex hr (T := ∅)
    (by simp) (by simp) (by simp)
  exact ⟨c,h⟩

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}

def pad (G : SimpleGraph V) := G ⊕g (⊥ : SimpleGraph Unit)

lemma pad_left {v w : V ⊕ Unit} (a : (pad G).Adj v w) : ∃ x, v = Sum.inl x := by
  cases v with
  | inl x => exact ⟨x,rfl⟩
  | inr x => cases w <;> contradiction

end

section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}
variable [Fintype V] [DecidableRel G.Adj] [DecidableRel (pad G).Adj]

lemma pad_degree : (pad G).maxDegree ≤ G.maxDegree := by
  classical
  apply maxDegree_le_of_forall_degree_le
  intro v
  rw [← card_neighborFinset_eq_degree]
  cases v with
  | inl x =>
    apply le_trans _ (G.degree_le_maxDegree x)
    rw [← card_neighborFinset_eq_degree,← card_image_of_injective (G.neighborFinset x) (Sum.inl_injective (β := Unit))]
    apply card_le_card
    intro y hy
    have e : (pad G).Adj (.inl x) y := ((pad G).mem_neighborFinset (.inl x) y).mp hy
    obtain ⟨u,rfl⟩ := pad_left e.symm
    exact mem_image.mpr ⟨u,(G.mem_neighborFinset x u).mpr e,rfl⟩
  | inr x =>
    have h : (pad G).neighborFinset (.inr x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨_,h⟩ := pad_left (((pad G).mem_neighborFinset (.inr x) u).mp hu)
      contradiction
    rw [h,card_empty]; exact Nat.zero_le _

end

section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}
variable [Fintype V] [DecidableRel G.Adj]

lemma NoComp.pad [Fintype W] [DecidableRel H.Adj] (hc : NoComp G H)
    (hd : G.maxDegree ≤ q) (hq : 0 < q) (hreg : ∀ v, H.degree v = q)
    (conn : H.Connected) : NoComp (KX.pad G) H := by
  intro C
  constructor
  intro e
  let f := (Embedding.induce C.supp).comp e.symm.toEmbedding
  have hh (u : W) : ∃ v, f u = Sum.inl v := by
    have hp : 0 < (H.neighborFinset u).card := by rw [card_neighborFinset_eq_degree,hreg]; exact hq
    obtain ⟨w,hw⟩ := card_pos.mp hp
    exact pad_left (f.map_rel_iff.mpr ((H.mem_neighborFinset _ _).mp hw))
  choose g hg using hh
  have hinj : Function.Injective g := fun x y h => f.injective (by rw [hg,hg,h])
  apply hc.noEmbedding hd hreg conn
  exact ⟨⟨g,hinj⟩,fun {x y} => by
    change G.Adj (g x) (g y) ↔ H.Adj x y
    have a : (KX.pad G).Adj (f x) (f y) ↔ H.Adj x y := f.map_rel_iff
    rw [hg,hg] at a
    exact a⟩

end

section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {q : ℕ}
variable [Fintype V] [DecidableRel G.Adj] [DecidableRel (pad G).Adj]

lemma Clean.pad (h : Clean G q) (hq : 2 ≤ q) : Clean (KX.pad G) q := by
  refine ⟨pad_degree.trans h.degree, h.clique.pad h.degree (by omega) (by simp) connected_top,?_⟩
  rintro rfl k hk ho
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (h.cycle rfl _ hk ho).pad h.degree (by decide)
    (fun _ => cycleGraph_degree_three_le) cycleGraph_connected

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

lemma Good.aux_div (ih : Good q) (hq : 2 ≤ q) (hg : Clean G q)
    (hn : q ≤ Fintype.card V) (he : Fintype.card V % q ≠ 0) :
    ∃ c : V → Fin q, ∀ x y, G.Adj x y → c x ≠ c y := by
  let n := Fintype.card V
  let s := n/q
  have hp : 0 < q := by omega
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hn)
  obtain ⟨L,_,hl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin q))) (n := n%q)
    (by simpa using (Nat.mod_lt n hp).le)
  let b (i : Fin q) := s + if i ∈ L then 1 else 0
  have ht : ∑ i, b i = Fintype.card V := by
    unfold b
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    have ee : (∑ i : Fin q, if i ∈ L then 1 else 0) = L.card := by simp
    rw [ee,hl]
    exact Nat.div_add_mod n q
  have hf : Fits q s b := by
    refine ⟨fun i => by unfold b; split <;> omega,?_⟩
    have h (i) : min (b i) s = s := min_eq_right (Nat.le_add_right _ _)
    simp [h,smul_eq_mul]
  obtain ⟨c,hc,_⟩ := ih.full hq hg hf ht (fun i => hs.trans (Nat.le_add_right _ _))
    (fun _ => he) (T := ∅) (R := ⟨0,hp⟩) (by simp) (by simp) (by simp)
  exact ⟨c,hc⟩

lemma Good.aux (ih : Good q) (hq : 2 ≤ q) (hg : Clean G q) (hn : q ≤ Fintype.card V) :
    ∃ c : V → Fin q, ∀ x y, G.Adj x y → c x ≠ c y := by
  classical
  by_cases he : Fintype.card V % q = 0
  · have he' : Fintype.card (V ⊕ Unit) % q ≠ 0 := by
      rw [Fintype.card_sum,Fintype.card_unit,Nat.add_mod,he,zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < q),Nat.mod_eq_of_lt (by omega : 1 < q)]
      decide
    obtain ⟨c,hc⟩ := ih.aux_div hq (hg.pad hq)
      (by rw [Fintype.card_sum]; omega) he'
    exact ⟨fun v => c (.inl v),fun x y a => hc _ _ a⟩
  exact ih.aux_div hq hg hn he

def Proper (G : SimpleGraph V) (q : ℕ) (U : Finset V) (c : V → Fin q) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → c u ≠ c v

end

section
variable {V : Type}  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

lemma Good.local_aux [DecidableEq V] (ih : Good q) (hq : 2 ≤ q) {U : Finset V}
    (hg : Clean (G.induce (U : Set V)) q) (hn : q ≤ U.card) :
    ∃ c, Proper G q U c := by
  obtain ⟨f,hf⟩ := ih.aux hq hg (by simpa using hn)
  refine ⟨fun v => if hv : v ∈ U then f ⟨v,hv⟩ else ⟨0,by omega⟩,?_⟩
  intro u hu v hv a
  simp only [dif_pos hu,dif_pos hv]
  exact hf ⟨u,hu⟩ ⟨v,hv⟩ a

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {I : Type} [DecidableEq I] {q s t m : ℕ} {b : I → ℕ} {L S : Finset I}

def cut (b : I → ℕ) (S : Finset I) (i : I) : ℕ := b i - if i ∈ S then 1 else 0

def TopSet (b : I → ℕ) (L S : Finset I) (q : ℕ) : Prop :=
  S ⊆ L ∧ S.card = q ∧ (∀ i ∈ S, 0 < b i) ∧ ∀ i ∈ S, ∀ j ∈ L, j ∉ S → b j ≤ b i

lemma top_exists (h : q ≤ (L.filter fun i => 0 < b i).card) : ∃ S, TopSet b L S q := by
  let P := L.filter fun i => 0 < b i
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq h
  obtain ⟨S,hs,hm⟩ := exists_max_image (P.powersetCard q) (fun X => ∑ i ∈ X, b i)
    ⟨A,mem_powersetCard.mpr ⟨ha,hc⟩⟩
  obtain ⟨sub,he⟩ := mem_powersetCard.mp hs
  refine ⟨S,sub.trans (filter_subset _ _),he,fun i hi => (mem_filter.mp (sub hi)).2,?_⟩
  intro i hi j hj hn
  by_contra! hlt
  have hne : j ∉ S.erase i := fun h => hn (mem_erase.mp h).2
  have hnew : insert j (S.erase i) ∈ P.powersetCard q := by
    refine mem_powersetCard.mpr ⟨insert_subset (mem_filter.mpr ⟨hj,by omega⟩)
      ((erase_subset _ _).trans sub),?_⟩
    rw [card_insert_of_notMem hne,card_erase_add_one hi,he]
  have := hm _ hnew
  rw [sum_insert hne,← add_sum_erase S b hi] at this
  omega

lemma sum_cut (h : S ⊆ L) (hp : ∀ i ∈ S, 0 < b i) :
    (∑ i ∈ L, cut b S i) + S.card = ∑ i ∈ L, b i := by
  have hh : (∑ i ∈ L, if i ∈ S then 1 else 0) = S.card := by
    rw [sum_boole,show L.filter (· ∈ S) = S from by ext i; simp only [mem_filter]; exact ⟨And.right,fun g => ⟨h g,g⟩⟩]
    simp
  rw [← hh,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold cut
  split
  · next hi => have := hp i hi; omega
  simp

end

section
variable {I : Type}  {q s t m : ℕ} {b : I → ℕ} {L S : Finset I}

lemma Admits.normalize (hf : Admits q s L b)
    (ht : ∑ i ∈ L, b i = q*t+m) (hm : m < q) : Admits q t L b := by
  have hs : s ≤ t := by
    have h := hf.mass.trans (sum_le_sum (fun i _ => min_le_left (b i) s))
    by_contra! hn
    have := Nat.mul_le_mul_left q hn
    rw [Nat.mul_succ] at this
    omega
  rcases hs.eq_or_lt with h|h
  · rwa [← h]
  have cap (i) (hi : i ∈ L) : b i ≤ t := le_trans (hf.cap i hi) h
  refine ⟨fun i hi => (cap i hi).trans (Nat.le_succ _),?_⟩
  rw [sum_congr rfl (fun i hi => min_eq_left (cap i hi))]
  rw [ht]; omega

end

section
variable {I : Type} [DecidableEq I] {q s t m : ℕ} {b : I → ℕ} {L S : Finset I}

lemma Admits.reduced (hf : Admits q (t+1) L b) (hs : TopSet b L S q)
    (ht : ∑ i ∈ L, b i = q*(t+1)+m) (hm : m < q) : Admits q t L (cut b S) := by
  obtain ⟨sub,hc,hp,top⟩ := hs
  constructor
  · intro j hj
    unfold cut
    split
    · have := hf.cap j hj; omega
    next hn =>
      by_contra! h
      have hh : ∑ _ ∈ S, (t+2) ≤ ∑ i ∈ S, b i := by
        apply sum_le_sum
        intro i hi
        have := top i hi j hj hn
        omega
      have := hh.trans (sum_le_sum_of_subset sub)
      rw [sum_const,smul_eq_mul,hc,show t+2 = (t+1)+1 by rfl,Nat.mul_succ] at this
      omega
  by_cases all : ∀ i ∈ S, t+1 ≤ b i
  · have hh : ∑ _ ∈ S, t ≤ ∑ i ∈ S, min (cut b S i) t := by
      apply sum_le_sum
      intro i hi
      have := all i hi
      simp [cut,hi]; omega
    rw [sum_const,smul_eq_mul,hc] at hh
    exact hh.trans (sum_le_sum_of_subset sub)
  push Not at all
  obtain ⟨k,hk,hlt⟩ := all
  have e : (∑ i ∈ L, min (cut b S i) t) + S.card = ∑ i ∈ L, min (b i) (t+1) := by
    have h (i) (hi : i ∈ L) : min (cut b S i) t = cut (fun j => min (b j) (t+1)) S i := by
      unfold cut
      dsimp only
      split
      · omega
      next hn => have := top k hk i hi hn; omega
    rw [sum_congr rfl h]
    exact sum_cut sub (fun i hi => lt_min (hp i hi) (by omega))
  have := hf.mass
  rw [Nat.mul_succ] at this
  omega

end

section
variable {I : Type}  {q s t m : ℕ} {b : I → ℕ} {L S : Finset I}

lemma Admits.support (h : Admits q t L b) : q*t ≤
    ∑ i ∈ L.filter (fun j => 0 < b j), min (b i) t := by
  rw [sum_subset (filter_subset _ _) (by
    intro i hi hn
    simp only [mem_filter,hi,true_and] at hn
    omega)]
  exact h.mass

lemma Admits.support_card (h : Admits q t L b) (ht : 0 < t) :
    q ≤ (L.filter fun i => 0 < b i).card := by
  have hh := h.support.trans (sum_le_sum fun i _ => min_le_right (b i) t)
  rw [sum_const,smul_eq_mul] at hh
  exact le_of_mul_le_mul_right hh ht

lemma Admits.saturated (h : Admits q t L b) (he : (L.filter fun i => 0 < b i).card = q)
    (j) (hj : j ∈ L) (hp : 0 < b j) : t ≤ b j := by
  by_contra! hn
  have hh : ∑ i ∈ L.filter (fun i => 0 < b i), min (b i) t <
      ∑ _ ∈ L.filter (fun i => 0 < b i), t :=
    sum_lt_sum (fun _ _ => min_le_right _ _) ⟨j,mem_filter.mpr ⟨hj,hp⟩,by omega⟩
  rw [sum_const,smul_eq_mul,he] at hh
  exact hh.not_ge h.support

end

section
variable {I : Type} [DecidableEq I] {q s t m : ℕ} {b : I → ℕ} {L S : Finset I}

lemma Usable.reduce (hf : Usable q s L b) (hq : 0 < q) (hn : q ≤ ∑ i ∈ L, b i) :
    ∃ S t, TopSet b L S q ∧ Usable q t L (cut b S) := by
  let n := ∑ i ∈ L, b i
  let m := n%q
  have hm : m < q := Nat.mod_lt n hq
  have h : 1 ≤ n/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hn)
  obtain ⟨t,he⟩ := Nat.exists_eq_succ_of_ne_zero (show n/q ≠ 0 by omega)
  have ht : ∑ i ∈ L, b i = q*(t+1)+m := by rw [← Nat.succ_eq_add_one,← he]; exact (Nat.div_add_mod n q).symm
  have a := hf.1.normalize ht hm
  obtain ⟨S,hs⟩ := top_exists (a.support_card (by omega))
  have g := a.reduced hs ht hm
  refine ⟨S,t,hs,g,?_⟩
  intro hc hd
  obtain ⟨sub,heq,hp,top⟩ := hs
  have hsum := sum_cut sub hp
  rw [heq] at hsum
  have hmod : (∑ i ∈ L, b i) % q = 0 := by
    rw [← hsum,Nat.add_mod,hd,Nat.mod_self,zero_add,Nat.zero_mod]
  have em : m = 0 := hmod
  rw [Nat.mul_succ] at ht
  by_contra! hlt
  have ht' : 1 < t := by
    by_contra! hn
    have := Nat.mul_le_mul_left q hn
    rw [mul_one] at this
    omega
  have hmore : q < (L.filter fun i => 0 < b i).card :=
    lt_of_le_of_ne (a.support_card (by omega)) fun e => by
      have := hf.2 e.symm hmod
      omega
  obtain ⟨j,hj,hout⟩ := exists_mem_notMem_of_card_lt_card (heq.trans_lt hmore)
  obtain ⟨hj,hpj⟩ := mem_filter.mp hj
  have hj' : cut b S j = b j := by simp [cut,hout]
  have hmin := g.saturated hc j hj (by omega)
  have hsub : L.filter (fun i => 0 < b i) ⊆ L.filter (fun i => 0 < cut b S i) := by
    intro i hi
    obtain ⟨hi,hpi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    unfold cut
    split
    · next hin => have := top i hin j hj hout; omega
    omega
  exact hmore.not_ge ((card_le_card hsub).trans hc.le)

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V I : Type}    [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T U : Finset V} {L : Finset I}
    {b d : I → ℕ} {q D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T} {c : V → I}

lemma Paint.rebox (hc : Paint G U L d c) (hP : P.Short b R)
    (hd : ∀ k ∈ L, d k + (if k = R then 1 else 0) = b k)
    (ht : ∀ x ∈ U, Allowed R T (c x) x) (ho : ∀ k ∉ L, Disjoint (P.A k) U) :
    ∃ Q : Box G R T, Q.Short b R ∧ (∀ k ∉ L, Q.A k = P.A k) ∧
      (∀ k ∈ L, ∀ x, x ∈ Q.A k ↔ x ∈ U ∧ c x = k) := by
  let A (k) := if k ∈ L then U.filter fun x => c x = k else P.A k
  have hl (k) (hk : k ∈ L) (x) : x ∈ A k ↔ x ∈ U ∧ c x = k := by simp [A,hk]
  have hn (k) (hk : k ∉ L) : A k = P.A k := if_neg hk
  have uniq {k l x} (hx : x ∈ A k) (hy : x ∈ A l) : k = l := by
    by_cases hk : k ∈ L <;> by_cases hj : l ∈ L
    · exact ((hl _ hk _).mp hx).2.symm.trans ((hl _ hj _).mp hy).2
    · rw [hn _ hj] at hy
      exact (Finset.disjoint_left.mp (ho _ hj) hy ((hl _ hk _).mp hx).1).elim
    · rw [hn _ hk] at hx
      exact (Finset.disjoint_left.mp (ho _ hk) hx ((hl _ hj _).mp hy).1).elim
    rw [hn _ hk] at hx
    rw [hn _ hj] at hy
    exact P.uniq hx hy
  have ind {k x y} (hx : x ∈ A k) (hy : y ∈ A k) : ¬G.Adj x y := by
    by_cases hk : k ∈ L
    · obtain ⟨hx,e⟩ := (hl _ hk _).mp hx
      obtain ⟨hy,f⟩ := (hl _ hk _).mp hy
      exact fun a => hc.edge _ hx _ hy a (e.trans f.symm)
    rw [hn _ hk] at hx hy
    exact P.ind hx hy
  have safe {k x} (hx : x ∈ A k) : Allowed R T k x := by
    by_cases hk : k ∈ L
    · obtain ⟨hu,rfl⟩ := (hl _ hk _).mp hx
      exact ht x hu
    rw [hn _ hk] at hx
    exact P.safe hx
  refine ⟨⟨A,uniq,ind,safe⟩,fun k => ?_,hn,hl⟩
  change (A k).card + _ = _
  by_cases hk : k ∈ L
  · rw [show A k = _ from if_pos hk,hc.size k hk]
    exact hd k hk
  rw [hn _ hk]
  exact hP k

end

namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T U : Finset V} {L : Finset I}
    {b d : I → ℕ} {q D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T} {c : V → I}

lemma Worst.refill (w : P.Worst b) (hv : v ∈ P.pay) (hc : Paint G (P.pay.erase v) P.rest b c) :
    ∃ Q : Box G R T, Q.Worst b ∧ Q.FreeAt v ∧ Q.acc = P.acc ∧
      (∀ i ∈ P.acc, Q.A i = P.A i) ∧ Q.pay = P.pay := by
  have hn (i) (hi : i ∈ P.rest) : i ≠ R := by
    rintro rfl; exact mem_rest.mp hi P.root_mem
  obtain ⟨Q,hQ,ho,hl⟩ := hc.rebox w.short (fun k hk => by simp [hn k hk])
    (fun x hx e => (hn _ (hc.mem x hx) e).elim) (by
      intro k hk
      have h : k ∈ P.acc := by simpa [mem_rest] using hk
      exact disjoint_left.mpr fun _ hv hg => mem_pay.mp (mem_erase.mp hg).2 _ h hv)
  have eq (k) (hk : k ∈ P.acc) := ho k (by simp [mem_rest,hk])
  have sub : P.acc ⊆ Q.acc := fun k hk =>
    mem_acc.mpr (((route_acc hk).same eq).mono (subset_univ _))
  obtain ⟨w',e⟩ := w.transport hQ sub
  refine ⟨Q,w',?_,e.symm,eq,?_⟩
  · intro k h
    by_cases hk : k ∈ P.acc
    · rw [eq _ hk] at h
      exact mem_pay.mp hv _ hk h
    exact notMem_erase _ _ ((hl k (mem_rest.mpr hk) _).mp h).1
  ext x
  rw [mem_pay,mem_pay,← e]
  exact forall_congr' fun i => forall_congr' fun h => by rw [eq i h]

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T U : Finset V} {L : Finset I}
    {b d : I → ℕ} {q D s m : ℕ} {v u x : V} {i j : I} {P Q : Box G R T} {c : V → I}

lemma Worst.usable (w : P.Worst b) (req : Request G D s m b R T)
    (eq : q + P.acc.card = D) : Usable q s P.rest b := by
  have h : D-P.acc.card = q := by omega
  have hh := w.more req
  have hm := w.truncated req
  rw [h] at hh hm
  exact Admits.usable ⟨fun i _ => req.fits.cap i,hm.le⟩ (fun i _ => req.pos i) hh

lemma Worst.aux (w : P.Worst b) (req : Request G D s m b R T) (eq : q + P.acc.card = D)
    (hq : 2 ≤ q) (ih : Good q) (clean : Clean (G.induce (P.pay : Set V)) q) :
    ∃ c, Proper G q P.pay c := by
  apply ih.local_aux hq clean
  have hs := Request.pos_scale req
  have := w.surplus req
  rw [show D-P.acc.card = q by omega] at this
  have := Nat.mul_le_mul_left q (show 1 ≤ s from hs)
  rw [mul_one] at this
  omega

lemma Worst.release (w : P.Worst b) (req : Request G D s m b R T) (eq : q + P.acc.card = D)
    (hq : 2 ≤ q) (ih : Good q) (clean : Clean (G.induce (P.pay : Set V)) q) (hv : v ∈ P.pay) :
    ∃ Q : Box G R T, Q.Worst b ∧ Q.FreeAt v ∧ Q.acc = P.acc ∧
      (∀ i ∈ P.acc, Q.A i = P.A i) ∧ Q.pay = P.pay := by
  have : Nonempty I := ⟨R⟩
  obtain ⟨f,hf⟩ := w.aux req eq hq ih clean
  have hg : Clean (G.induce (↑(P.pay.erase v) : Set V)) q := by
    apply clean_induced
    · exact fun y hy => (cnt_mono (erase_subset _ _)).trans (w.deg req eq _ (mem_erase.mp hy).2)
    intro H sub r
    obtain ⟨x,hx,y,hy,adj,e⟩ := r.chrom f
    exact hf _ (mem_erase.mp (sub hx)).2 _ (mem_erase.mp (sub hy)).2 adj e
  obtain ⟨c,hc⟩ := ih.openPaint hq hg (w.usable req eq)
    (by have := card_erase_add_one hv; have := w.total_pay; omega)
  exact w.refill hv hc

end

end Box

end KX

open Finset SimpleGraph
namespace KX
-- The only small lists are the vertices adjacent to the optional marked payer.
section
variable {V I : Type} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {L M : Finset I} {H U A : Finset V} {b : I → ℕ} {c f : V → I}

lemma port_hall [Nonempty I] (p : V → I → Prop)
    (eq : H.card = M.card) (small : A.card + 2 ≤ H.card)
    (all : ∀ i ∈ M, ∃ x ∈ H, p x i)
    (few : ∀ x ∈ H, ∃ D : Finset I, D.card ≤ 1 + (if x ∈ A then 1 else 0) ∧
      ∀ i ∈ M, i ∉ D → p x i) :
    ∃ f : V → I, Set.InjOn f H ∧ H.image f = M ∧ ∀ x ∈ H, p x (f x) := by
  classical
  let l (x : H) := M.filter (p x)
  have cond (S : Finset ↥H) : S.card ≤ (S.biUnion l).card := by
    by_cases he : S = univ
    · subst S
      rw [card_univ,Fintype.card_coe,eq]
      apply card_le_card
      intro i hi
      obtain ⟨x,hx,h⟩ := all i hi
      exact mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,mem_filter.mpr ⟨hi,h⟩⟩
    have hlt := card_lt_card (ssubset_univ_iff.mpr he)
    rw [card_univ,Fintype.card_coe] at hlt
    have go (x : H) (hx : x ∈ S) :
        H.card ≤ (S.biUnion l).card + (1 + if x.val ∈ A then 1 else 0) := by
      obtain ⟨D,hd,hy⟩ := few _ x.property
      have hs : M ⊆ S.biUnion l ∪ D := by
        intro i hi
        by_cases h : i ∈ D
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hi,hy i hi h⟩⟩)
      rw [eq]
      exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
    by_cases hsub : S.image Subtype.val ⊆ A
    · have h := card_le_card hsub
      rw [card_image_of_injective _ Subtype.val_injective] at h
      rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
      · simp [h]
      have := go x hx
      split at this <;> omega
    obtain ⟨x,hx,hn⟩ := not_subset.mp hsub
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := go y hy
    rw [if_neg hn] at this
    omega
  obtain ⟨g,hg,h⟩ := (all_card_le_biUnion_card_iff_exists_injective l).mp cond
  let f (x) := if hx : x ∈ H then g ⟨x,hx⟩ else Classical.arbitrary I
  have hf (x) (hx : x ∈ H) : f x ∈ M ∧ p x (f x) := by
    simp only [f,dif_pos hx]
    exact mem_filter.mp (h ⟨x,hx⟩)
  have inj : Set.InjOn f H := by
    intro x hx y hy e
    simp only [mem_coe] at hx hy
    simp only [f,dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (hg e)
  refine ⟨f,inj,eq_of_subset_of_card_le ?_ ?_,fun x hx => (hf x hx).2⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (hf x hx).1
  rw [card_image_of_injOn inj,eq]

lemma Paint.lift (hc : Paint G U L (cut b M) c) (h : Disjoint H U)
    (sub : M ⊆ L) (hp : ∀ i ∈ M, 0 < b i)
    (inj : Set.InjOn f H) (eq : H.image f = M)
    (edge : ∀ x ∈ H, ∀ y ∈ U, G.Adj x y → f x ≠ c y) :
    ∃ d : V → I, Paint G (H ∪ U) L b d ∧ (∀ x ∈ H, d x = f x) ∧ ∀ y ∈ U, d y = c y := by
  let d (x) := if x ∈ H then f x else c x
  have dh (x) (hx : x ∈ H) : d x = f x := if_pos hx
  have du (x) (hx : x ∈ U) : d x = c x := if_neg (Finset.disjoint_left.mp h.symm hx)
  refine ⟨d,⟨?_,?_,?_⟩,dh,du⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [dh _ hx]
      exact sub (eq ▸ mem_image_of_mem f hx)
    rw [du _ hx]
    exact hc.mem _ hx
  · intro x hx y hy a
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rw [dh _ hx,dh _ hy]
      exact fun e => a.ne (inj hx hy e)
    · rw [dh _ hx,du _ hy]; exact edge x hx y hy a
    · rw [du _ hx,dh _ hy]; exact (edge y hy x hx a.symm).symm
    rw [du _ hx,du _ hy]; exact hc.edge x hx y hy a
  intro i hi
  have hh : (H.filter fun x => d x = i).card = if i ∈ M then 1 else 0 := by
    split
    · next hm =>
      rw [← eq] at hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      apply card_eq_one.mpr
      refine ⟨x,?_⟩
      ext y
      rw [mem_singleton,mem_filter]
      exact ⟨fun h => inj h.1 hx ((dh _ h.1).symm.trans h.2),by rintro rfl; exact ⟨hx,dh _ hx⟩⟩
    next hn =>
      rw [card_eq_zero,filter_eq_empty_iff]
      intro x hx e
      rw [dh _ hx] at e
      exact hn (eq ▸ mem_image.mpr ⟨x,hx,e⟩)
  have hu : U.filter (fun x => d x = i) = U.filter (fun x => c x = i) :=
    filter_congr fun x hx => by rw [du x hx]
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),hh,hu,hc.size i hi]
  unfold cut
  split
  · next h => have := hp _ h; omega
  omega

end

end KX


-- Tools for deleting a center together with a clique of payers and joining selected external neighbors.
open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [DecidableEq V] [DecidableEq I] {G H : SimpleGraph V}
    [DecidableRel G.Adj] {K R U E : Finset V} {L M : Finset I} {b : I → ℕ}
    {c : V → I} {i : I}

structure Ports (G H : SimpleGraph V) [DecidableRel G.Adj] (K R : Finset V) : Prop where
  dis : Disjoint K R
  edge : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → H.Adj x y
  few : ∀ x ∈ K, cnt G x R ≤ 1
  avoid : ∀ A ⊆ R, Ind H A → ∃ x ∈ K, Miss G x A

def Spare (G : SimpleGraph V) (U E : Finset V) (c : V → I) (i : I) : Prop :=
  ∀ x ∈ E, ∀ y ∈ U, c y = i → ¬G.Adj x y

noncomputable def seen (G : SimpleGraph V) (K E : Finset V) : Finset V := by
  classical exact K.filter fun x => ∃ y ∈ E, G.Adj x y

end

section
variable {V I : Type}   {G H : SimpleGraph V}
     {K R U E : Finset V} {L M : Finset I} {b : I → ℕ}
    {c : V → I} {i : I}

lemma mem_seen {x : V} : x ∈ seen G K E ↔ x ∈ K ∧ ∃ y ∈ E, G.Adj x y := by
  classical exact mem_filter

end

section
variable {V I : Type} [DecidableEq V] [DecidableEq I] {G H : SimpleGraph V}
    [DecidableRel G.Adj] {K R U E : Finset V} {L M : Finset I} {b : I → ℕ}
    {c : V → I} {i : I}

lemma Ports.raise (h : Ports G H K R) (sub : U ⊆ R) (hm : M ⊆ L) (he : K.card = M.card)
    (hp : ∀ j ∈ M, 0 < b j) (hc : Paint H U L (cut b M) c) (es : E ⊆ U)
    (ei : Ind H E) (sp : Spare H U E c i) (small : (seen G K E).card + 2 ≤ K.card) :
    ∃ d, Paint G (K ∪ U) L b d ∧ (∀ v ∈ U, d v = c v) ∧ Spare G (K ∪ U) E d i := by
  classical
  have : Nonempty I := ⟨i⟩
  let A (j : I) := U.filter fun x => c x = j ∨ (x ∈ E ∧ j = i)
  have hi (j) : Ind H (A j) := by
    intro x hx₀ y hy₀ a
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx₀
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy₀
    rcases hx' with e|⟨ex,rfl⟩
    · rcases hy' with f|⟨ey,rfl⟩
      · exact hc.edge _ hx _ hy a (e.trans f.symm)
      exact sp _ ey _ hx e a.symm
    rcases hy' with f|⟨ey,_⟩
    · exact sp _ ex _ hy f a
    exact ei _ ex _ ey a
  have hall (j) (_ : j ∈ M) := h.avoid (A j) ((filter_subset _ _).trans sub) (hi j)
  have few (x) (hx : x ∈ K) : ∃ D : Finset I,
      D.card ≤ 1 + (if x ∈ seen G K E then 1 else 0) ∧
        ∀ j ∈ M, j ∉ D → Miss G x (A j) := by
    let D := (R.filter (G.Adj x)).image c
    have hd : D.card ≤ 1 := card_image_le.trans (h.few x hx)
    refine ⟨D ∪ (if x ∈ seen G K E then {i} else ∅),?_,?_⟩
    · apply le_trans (card_union_le _ _)
      split <;> simp [hd]
    intro j _ hn y hy a
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    apply hn
    rcases e with e|⟨hy',rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨sub hy,a⟩,e⟩)
    apply mem_union_right
    rw [if_pos (mem_seen.mpr ⟨hx,y,hy',a⟩)]
    exact mem_singleton_self _
  obtain ⟨f,inj,eq,good⟩ := port_hall (fun x j => Miss G x (A j)) he small hall few
  have hc' : Paint G U L (cut b M) c :=
    ⟨hc.mem,fun x hx y hy a => hc.edge x hx y hy (h.edge x (sub hx) y (sub hy) a),hc.size⟩
  obtain ⟨d,hd,dk,du⟩ := hc'.lift (h.dis.mono_right sub) hm hp inj eq
    (fun x hx y hy a e => good x hx y (mem_filter.mpr ⟨hy,.inl e.symm⟩) a)
  refine ⟨d,hd,du,?_⟩
  intro x hx y hy e a
  rcases mem_union.mp hy with hy|hy
  · rw [dk _ hy] at e
    exact good y hy x (mem_filter.mpr ⟨es hx,.inr ⟨hx,e⟩⟩) a.symm
  rw [du _ hy] at e
  exact sp x hx y hy e (h.edge x (sub (es hx)) y (sub hy) a)

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

def bridge (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ∈ D ∧ y ∈ D ∧ x ≠ y)
  symm := by
    constructor
    exact fun _ _ h => h.imp SimpleGraph.Adj.symm (fun e => ⟨e.2.1,e.1,e.2.2.symm⟩)
  loopless := by
    constructor
    exact fun x h => h.elim (fun a => a.ne rfl) (fun e => e.2.2 rfl)

end

section
variable {V : Type}  {G H : SimpleGraph V}
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma bridge_adj : (bridge G D).Adj x y ↔ G.Adj x y ∨ (x ∈ D ∧ y ∈ D ∧ x ≠ y) := Iff.rfl

lemma bridge_proper (h : Proper G q U f) (sub : R ⊆ U) (inj : Set.InjOn f D) :
    Proper (bridge G D) q R f := by
  intro x hx y hy a e
  rcases bridge_adj.mp a with a|⟨hx,hy,ne⟩
  · exact h x (sub hx) y (sub hy) a e
  exact ne (inj hx hy e)

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma bridge_degree [DecidableRel (bridge G D).Adj] (hD : D.card ≤ 2)
    (h : ∀ x ∈ D, ∃ y ∈ S, G.Adj x y) (sub : S ⊆ U) (x : V) :
    cnt (bridge G D) x (U \ S) ≤ cnt G x U := by
  by_cases hx : x ∈ D
  · have hsub : ((U \ S).filter ((bridge G D).Adj x)) ⊆
        ((U \ S).filter (G.Adj x)) ∪ D.erase x := by
      intro y hy
      obtain ⟨hy,a⟩ := mem_filter.mp hy
      rcases bridge_adj.mp a with e|⟨_,hd,hn⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,e⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨hn.symm,hd⟩)
    obtain ⟨y,hy,a⟩ := h x hx
    have lt : cnt G x (U \ S) < cnt G x U := by
      by_contra! hn
      exact (mem_sdiff.mp (cnt_sat sdiff_subset hn (sub hy) a)).2 hy
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := card_erase_add_one hx
    unfold cnt at *
    omega
  apply card_le_card
  intro y hy
  obtain ⟨hy,a⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,(bridge_adj.mp a).resolve_right (fun e => hx e.1)⟩

end

section
variable {V : Type}  {G H : SimpleGraph V} [DecidableRel G.Adj]
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma one_pin (few : ∀ x ∈ K, cnt G x R ≤ 1) {A : Finset V} (ha : A ⊆ R)
    (hit : ∀ x ∈ K, ∃ y ∈ A, G.Adj x y)
    (hx : x ∈ K) (hy : y ∈ R) (a : G.Adj x y) : y ∈ A := by
  obtain ⟨u,hu,b⟩ := hit x hx
  have he := card_le_one.mp (few x hx) _ (mem_filter.mpr ⟨hy,a⟩) _
    (mem_filter.mpr ⟨ha hu,b⟩)
  exact he.symm ▸ hu

end

section
variable {V : Type}  {G H : SimpleGraph V}
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma port_pair (hq : 2 ≤ q) (hc : S.card = q) (sub : S ⊆ U)
    (p : Proper G q U f) (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hr : R ⊆ U) (hit : ∀ x ∈ S, ∃ y ∈ R, G.Adj x y) :
    ∃ x ∈ S, ∃ y ∈ R, G.Adj x y ∧ ∃ u ∈ S, ∃ v ∈ R, G.Adj u v ∧ f y ≠ f v := by
  have inj : Set.InjOn f S := by
    intro x hx y hy e
    exact by_contra fun ne => p x (sub hx) y (sub hy) (cl x hx y hy ne) e
  have all : S.image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn inj,hc,card_univ,Fintype.card_fin])
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy,a⟩ := hit x hx
  obtain ⟨u,hu,e⟩ := mem_image.mp (all.symm ▸ mem_univ (f y) : f y ∈ S.image f)
  obtain ⟨v,hv,b⟩ := hit u hu
  exact ⟨x,hx,y,hy,a,u,hu,v,hv,b,by rw [← e]; exact p u (sub hu) v (hr hv) b⟩

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

structure Pick (G : SimpleGraph V) (q : ℕ) (f : V → Fin q) (S R D : Finset V) : Prop where
  sub : D ⊆ R
  inj : Set.InjOn f D
  link : ∀ y ∈ D, ∃ x ∈ S, G.Adj y x
  size : D.card ≤ 2
  full : (∀ x ∈ S, ∃ y ∈ R, G.Adj x y) → D.card = 2
  empty : ¬(∀ x ∈ S, ∃ y ∈ R, G.Adj x y) → D = ∅

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma pick (hq : 2 ≤ q) (hc : S.card = q) (sub : S ⊆ U)
    (p : Proper G q U f) (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hr : R ⊆ U) : ∃ D, Pick G q f S R D := by
  by_cases hit : ∀ x ∈ S, ∃ y ∈ R, G.Adj x y
  · obtain ⟨x,hx,y,hy,a,u,hu,v,hv,b,ne⟩ := port_pair hq hc sub p cl hr hit
    have hne : y ≠ v := by rintro rfl; contradiction
    refine ⟨{y,v},insert_subset hy (singleton_subset_iff.mpr hv),?_,?_,
      (card_pair hne).le,fun _ => card_pair hne,fun hn => (hn hit).elim⟩
    · intro w hw z hz eq
      simp only [mem_coe,mem_insert,mem_singleton] at hw hz
      rcases hw with rfl|rfl <;> rcases hz with rfl|rfl <;> first | rfl | contradiction | exact (ne eq.symm).elim
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · exact ⟨x,hx,a.symm⟩
    rw [mem_singleton.mp h]
    exact ⟨u,hu,b.symm⟩
  exact ⟨∅,empty_subset _,by simp,by simp,by simp,fun h => (hit h).elim,fun _ => rfl⟩

end

section
variable {V : Type}  {G H : SimpleGraph V} [DecidableRel G.Adj]
    {K S U R C D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Pick.ports (h : Pick G q f S U D) (hs : S ⊆ K) (hu : U ⊆ R)
    (hd : Disjoint K R) (few : ∀ x ∈ K, cnt G x R ≤ 1)
    (outside : ∀ x ∈ S, ∀ y ∈ R, G.Adj x y → y ∈ U) :
    Ports G (bridge G D) K R := by
  refine ⟨hd,fun _ _ _ _ a => bridge_adj.mpr (.inl a),few,?_⟩
  intro A sub hi
  by_contra! hn
  have hit (x) (hx : x ∈ K) : ∃ y ∈ A, G.Adj x y := by
    have := hn x hx
    unfold Miss at this
    push Not at this
    exact this
  have hfull := h.full (by
    intro x hx
    obtain ⟨y,hy,a⟩ := hit x (hs hx)
    exact ⟨y,outside x hx y (sub hy) a,a⟩)
  have hsub : D ⊆ A := by
    intro y hy
    obtain ⟨x,hx,a⟩ := h.link y hy
    exact one_pin few sub hit (hs hx) (hu (h.sub hy)) a.symm
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  exact hi _ (hsub hx) _ (hsub hy) (bridge_adj.mpr (.inr ⟨hx,hy,ne⟩))

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

structure Stage (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (q : ℕ) (f : V → Fin q) (X B C U : Finset V) : Prop where
  left : C ⊆ X
  right : U ⊆ B
  dis : Disjoint C U
  ind : Ind H C
  proper : Proper H q U f
  deg : ∀ v ∈ U, cnt H v U ≤ cnt G v B
  cross : ∀ x ∈ C, ∀ v ∈ U, H.Adj x v ↔ G.Adj x v
  intact : ∀ x ∈ C, ∀ v ∈ B, G.Adj x v → v ∈ U
  more : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → H.Adj v w

def Lone (H : SimpleGraph V) (C : Finset V) (v z : V) : Prop :=
  H.Adj v z ∧ ∀ x ∈ C, H.Adj v x → x = z

structure Site (H : SimpleGraph V) [DecidableRel H.Adj] (q : ℕ) (C U : Finset V)
    (z : V) (S : Finset V) : Prop where
  mem : z ∈ C
  deg : cnt H z U ≤ q+1
  sub : S ⊆ U
  size : S.card = q
  cl : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → H.Adj v u
  lone : ∀ v ∈ S, Lone H C v z

end

section
variable {V : Type}  {G H : SimpleGraph V} [DecidableRel G.Adj]
     {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma first_stage (h : Ind G X) (hd : Disjoint X B) (hp : Proper G q B f) :
    Stage G G q f X B X B :=
  ⟨Subset.refl _,Subset.refl _,hd,h,hp,fun _ _ => le_rfl,fun _ _ _ _ => Iff.rfl,
    fun _ _ _ h _ => h,fun _ _ _ _ a => a⟩

end

section
variable {V : Type}  {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Stage.cnt_left (h : Stage G H q f X B C U) (hz : z ∈ C) :
    cnt H z U = cnt G z B := by
  unfold cnt
  congr 1
  ext v
  simp only [mem_filter]
  exact ⟨fun a => ⟨h.right a.1,(h.cross z hz v a.1).mp a.2⟩, fun a =>
    ⟨h.intact z hz v a.1 a.2,(h.cross z hz v (h.intact z hz v a.1 a.2)).mpr a.2⟩⟩

lemma Stage.cnt_right (h : Stage G H q f X B C U) (hv : y ∈ U) :
    cnt H y C = cnt G y C := by
  unfold cnt
  congr 1
  apply filter_congr
  intro x hx
  exact ⟨fun a => ((h.cross x hx y hv).mp a.symm).symm,
    fun a => ((h.cross x hx y hv).mpr a.symm).symm⟩

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Stage.next [DecidableRel (bridge H D).Adj] (h : Stage G H q f X B C U)
    (s : Site H q C U z S) (p : Pick H q f S (U \ S) D) :
    Stage G (bridge H D) q f X B (C.erase z) (U \ S) := by
  have nd (x) (hx : x ∈ C) : x ∉ D := fun hd =>
    Finset.disjoint_left.mp h.dis hx (mem_sdiff.mp (p.sub hd)).1
  refine ⟨(erase_subset _ _).trans h.left,sdiff_subset.trans h.right,
    h.dis.mono (erase_subset _ _) sdiff_subset,?_,bridge_proper h.proper sdiff_subset p.inj,
    fun v hv => (bridge_degree p.size p.link s.sub v).trans
      (h.deg v (mem_sdiff.mp hv).1),?_,?_,?_⟩
  · intro x hx y hy a
    exact h.ind x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
      ((bridge_adj.mp a).resolve_right (fun g => nd x (mem_erase.mp hx).2 g.1))
  · intro x hx v hv
    rw [bridge_adj,or_iff_left (fun e => nd x (mem_erase.mp hx).2 e.1)]
    exact h.cross x (mem_erase.mp hx).2 v (mem_sdiff.mp hv).1
  · intro x hx v hv a
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    have hu := h.intact x hx v hv a
    exact mem_sdiff.mpr ⟨hu,fun hs => ne ((s.lone v hs).2 _ hx ((h.cross x hx v hu).mpr a).symm)⟩
  exact fun v hv w hw a => bridge_adj.mpr (.inl
    (h.more v (mem_sdiff.mp hv).1 w (mem_sdiff.mp hw).1 a))

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type}  {G H : SimpleGraph V}
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Lone.cnt (h : Lone H C y z) : KX.cnt H y C ≤ 1 :=
  card_le_one.mpr fun _ hv _ hw =>
    (h.2 _ (mem_filter.mp hv).1 (mem_filter.mp hv).2).trans
      (h.2 _ (mem_filter.mp hw).1 (mem_filter.mp hw).2).symm

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Site.clique (s : Site H q C U z S) : ∀ u ∈ insert z S, ∀ v ∈ insert z S,
    u ≠ v → H.Adj u v := by
  intro u hu₀ v hv₀ ne
  rcases mem_insert.mp hu₀ with rfl|hu <;> rcases mem_insert.mp hv₀ with rfl|hv
  · contradiction
  · exact (s.lone v hv).1.symm
  · exact (s.lone u hu).1
  exact s.cl u hu v hv ne

end

section
variable {V : Type}  {G H : SimpleGraph V}
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Site.not_mem (s : Site H q C U z S) : z ∉ S :=
  fun hz => (s.lone z hz).1.ne rfl

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Site.card (s : Site H q C U z S) : (insert z S).card = q + 1 := by
  rw [card_insert_of_notMem s.not_mem,s.size]

lemma Site.union (s : Site H q C U z S) :
    insert z S ∪ (C.erase z ∪ (U \ S)) = C ∪ U := by
  ext v
  simp only [mem_union,mem_insert,mem_erase,mem_sdiff]
  have hv : v ∈ S → v ∈ U := fun h => s.sub h
  have : v = z → v ∈ C := by rintro rfl; exact s.mem
  tauto

lemma Site.out (s : Site H q C U z S) :
    ∀ x ∈ S, ∀ y ∈ C.erase z ∪ (U \ S), H.Adj x y → y ∈ U \ S := by
  intro x hx y hy a
  rcases mem_union.mp hy with h|h
  · exact ((mem_erase.mp h).1 ((s.lone x hx).2 y (mem_erase.mp h).2 a)).elim
  exact h

lemma Site.dis (s : Site H q C U z S) (hd : Disjoint C U) :
    Disjoint (insert z S) (C.erase z ∪ (U \ S)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases mem_insert.mp hx with rfl|hx <;> rcases mem_union.mp hy with hy|hy
  · exact notMem_erase _ _ hy
  · exact Finset.disjoint_left.mp hd s.mem (mem_sdiff.mp hy).1
  · exact Finset.disjoint_left.mp hd (mem_erase.mp hy).2 (s.sub hx)
  exact (mem_sdiff.mp hy).2 hx

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Stage.ports (h : Stage G H q f X B C U) (s : Site H q C U z S)
    (hm : ∀ v ∈ B, cnt G v B ≤ q) (p : Pick H q f S (U \ S) D) :
    Ports H (bridge H D) (insert z S) (C.erase z ∪ (U \ S)) := by
  apply p.ports (subset_insert _ _) subset_union_right (s.dis h.dis) _ s.out
  intro x hx
  have le : cnt H x (C ∪ U) ≤ q + 1 := by
    rw [cnt_plus H _ h.dis]
    rcases mem_insert.mp hx with rfl|hx
    · have he : cnt H x C = 0 := by
        simp only [cnt,card_eq_zero,filter_eq_empty_iff]
        exact h.ind x s.mem
      rw [he,zero_add]; exact s.deg
    have := (h.deg x (s.sub hx)).trans (hm x (h.right (s.sub hx)))
    have := (s.lone x hx).cnt
    omega
  have lo : q ≤ cnt H x (insert z S) := by
    have hh := card_erase_add_one hx
    rw [s.card] at hh
    rw [show q = ((insert z S).erase x).card by omega]
    apply card_le_card
    intro y hy
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨hy,s.clique x hx y hy ne.symm⟩
  rw [← s.union,cnt_plus H _ (s.dis h.dis)] at le
  omega

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}

lemma Site.spare (s : Site H q C U z S) (p : Proper H q U f)
    (hq : 2 ≤ q) {E : Finset V} (he : E ⊆ U) (one : E.card ≤ 1) (miss : Miss H z E) :
    (seen H (insert z S) E).card + 2 ≤ (insert z S).card := by
  have sub : seen H (insert z S) E ⊆ S := by
    intro x hx
    obtain ⟨hx,y,hy,a⟩ := mem_seen.mp hx
    exact (mem_insert.mp hx).resolve_left (by rintro rfl; exact miss y hy a)
  rw [s.card]
  rcases E.eq_empty_or_nonempty with e|⟨v,hv⟩
  · have eq : seen H (insert z S) E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,y,hy,_⟩ := mem_seen.mp hx
      rw [e] at hy
      contradiction
    rw [eq,card_empty]; omega
  have inj : Set.InjOn f S := by
    intro x hx y hy eq
    exact by_contra fun ne => p x (s.sub hx) y (s.sub hy) (s.cl x hx y hy ne) eq
  have all : S.image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn inj,s.size,card_univ,Fintype.card_fin])
  obtain ⟨x,hx,eq⟩ := mem_image.mp (all.symm ▸ mem_univ (f v) : f v ∈ S.image f)
  have hlt : (seen H (insert z S) E).card < S.card := by
    refine card_lt_card ⟨sub,fun h => ?_⟩
    obtain ⟨_,y,hy,a⟩ := mem_seen.mp (h hx)
    rw [card_le_one.mp one _ hy _ hv] at a
    exact p _ (s.sub hx) _ (he hv) a eq
  rw [s.size] at hlt
  omega

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}
variable {I : Type} [DecidableEq I] {L M : Finset I} {b : I → ℕ} {i : I} {E W : Finset V}
    {c : V → I}

def TraceLift (G H : SimpleGraph V) (X B C U : Finset V) (i : I)
    (L : Finset I) (a b : I → ℕ) : Prop :=
  ∀ (W E : Finset V) (c : V → I), W ⊆ C ∪ U → E ⊆ W → E ⊆ U → E.card ≤ 1 →
    (∀ v ∈ E, Miss G v (X \ C)) → Spare H W E c i → Paint H W L b c →
    ∃ d, Paint G (((X ∪ B) \ (C ∪ U)) ∪ W) L a d ∧
      (∀ v ∈ W, d v = c v) ∧ Spare G (((X ∪ B) \ (C ∪ U)) ∪ W) E d i

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
     {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}
variable {I : Type} [DecidableEq I] {L M : Finset I} {b : I → ℕ} {i : I} {E W : Finset V}
    {c : V → I}

lemma trace_start : TraceLift G G X B X B i L b b := by
  intro W E c _ _ _ _ _ sp hc
  simp
  exact ⟨c,hc,fun _ _ => rfl,sp⟩

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
     {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}
variable {I : Type}  {L M : Finset I} {b : I → ℕ} {i : I} {E W : Finset V}
    {c : V → I}

lemma union_recover {J K L W : Finset V} (sub : K ⊆ J) (dis : Disjoint K L) :
    (J \ (K ∪ L)) ∪ (K ∪ W) = (J \ L) ∪ W := by
  ext v
  have a : v ∈ K → v ∈ J := fun h => sub h
  have b : v ∈ K → v ∉ L := fun h => Finset.disjoint_left.mp dis h
  simp only [mem_union,mem_sdiff]
  tauto

end

section
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {X B C U S D : Finset V} {q : ℕ} {f : V → Fin q} {x y z : V}
variable {I : Type} [DecidableEq I] {L M : Finset I} {b : I → ℕ} {i : I} {E W : Finset V}
    {c : V → I}

lemma Stage.lift_next {a : I → ℕ} (h : Stage G H q f X B C U) (s : Site H q C U z S)
    (p : Pick H q f S (U \ S) D) (hq : 2 ≤ q) (hm : ∀ v ∈ B, cnt G v B ≤ q)
    (tl : TraceLift G H X B C U i L a b)
    (sub : M ⊆ L) (hc : M.card = q+1) (pos : ∀ j ∈ M, 0 < b j) :
    TraceLift G (bridge H D) X B (C.erase z) (U \ S) i L a (cut b M) := by
  intro W E c hw ew eu one miss sp hp
  have hs (v) (hv : v ∈ E) : Miss G v (X \ C) := by
    intro x hx
    exact miss v hv x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
      fun he => (mem_sdiff.mp hx).2 (mem_erase.mp he).2⟩)
  have hz : Miss H z E := by
    intro v hv e
    have a := h.cross z s.mem v (mem_sdiff.mp (eu hv)).1
    exact miss v hv z (mem_sdiff.mpr ⟨h.left s.mem,notMem_erase _ _⟩) (a.mp e).symm
  have ei : Ind (bridge H D) E := fun x hx y hy e =>
    e.ne (card_le_one.mp one _ hx _ hy)
  obtain ⟨d,hd,eq,sp'⟩ := (h.ports s hm p).raise hw sub (s.card.trans hc.symm) pos hp ew ei sp
    (s.spare h.proper hq (eu.trans sdiff_subset) one hz)
  have hu : insert z S ∪ W ⊆ C ∪ U := by
    rw [← s.union]
    exact union_subset_union (Subset.refl _) hw
  obtain ⟨g,hg,eg,sg⟩ := tl _ _ d hu (ew.trans subset_union_right) (eu.trans sdiff_subset)
    one hs sp' hd
  have e : ((X ∪ B) \ (C ∪ U)) ∪ (insert z S ∪ W) =
      ((X ∪ B) \ (C.erase z ∪ (U \ S))) ∪ W := by
    rw [← s.union]
    exact union_recover (fun _ hv => union_subset_union h.left h.right
      (hu (mem_union_left _ hv))) (s.dis h.dis)
  rw [e] at hg sg
  exact ⟨g,hg,fun v hv => (eg v (mem_union_right _ hv)).trans (eq v hv),sg⟩

end

end KX


-- Strip records successive deletions. A surviving center keeps its payer contacts, which is also useful during replay.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

inductive Strip (P : Box G R T) (i : I) (q : ℕ) (f : V → Fin q) :
    (H : SimpleGraph V) → [DecidableRel H.Adj] → Finset V → Finset V → ℕ → Prop
  | start : Strip P i q f G (P.A i) P.pay 0
  | step {H : SimpleGraph V} [DecidableRel H.Adj] {C U S J : Finset V} {n} {z}
      [DecidableRel (bridge H J).Adj] :
      Strip P i q f H C U n → Site H q C U z S → Pick H q f S (U \ S) J →
      (¬P.Witness i z) → (∀ x ∈ insert z S, Allowed R T i x) →
      Strip P i q f (bridge H J) (C.erase z) (U \ S) (n+1)

structure Field (P : Box G R T) (i : I) (q : ℕ) (f : V → Fin q)
    (b : I → ℕ) (D s m : ℕ) : Prop extends P.Worst b where
  req : Request G D s m b R T
  eq : q + P.acc.card = D
  lower : 2 ≤ q
  good : Good q
  terminal : P.Terminal i
  auxColor : Proper G q P.pay f

lemma Field.stage (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n) :
    Stage G H q f (P.A i) P.pay C U := by
  induction r with
  | start =>
    exact first_stage (fun _ hx _ hy => P.ind hx hy)
      (disjoint_left.mpr fun _ hx hv => mem_pay.mp hv i w.terminal.1 hx) w.auxColor
  | step _ h p _ _ ih => exact ih.next h p

lemma Strip.initialSegment (r : P.Strip i q f H C U n) {k : ℕ} (hk : k ≤ n) :
    ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj) (A B : Finset V), P.Strip i q f L A B k := by
  induction r with
  | start =>
    have : k = 0 := by omega
    subst k
    exact ⟨G,_,_,_,.start⟩
  | step r h p e a ih =>
    rcases hk.eq_or_lt with eq|lt
    · subst k; exact ⟨_,_,_,_,.step r h p e a⟩
    exact ih (Nat.le_of_lt_succ lt)

lemma Strip.sizes (r : P.Strip i q f H C U n) :
    C.card+n = (P.A i).card ∧ U.card + q*n = P.pay.card := by
  induction r with
  | start => simp
  | step r h _ _ _ ih =>
    rw [card_sdiff_of_subset h.sub,h.size,Nat.mul_succ]
    have := card_erase_add_one h.mem
    have := h.size.symm.le.trans (card_le_card h.sub)
    omega

lemma Strip.keeps (r : P.Strip i q f H C U n) (hw : P.Witness i x) : x ∈ C := by
  induction r with
  | start => exact hw.1
  | step _ _ _ h _ ih => exact mem_erase.mpr ⟨by rintro rfl; contradiction,ih⟩

lemma Strip.legal (r : P.Strip i q f H C U n) :
    ∀ x ∈ ((P.A i ∪ P.pay) \ (C ∪ U)), Allowed R T i x := by
  induction r with
  | start => simp
  | @step H inst C U S J n z inst' _ h _ _ a ih =>
    intro x hx
    by_cases h' : x ∈ insert z S
    · exact a x h'
    apply ih x
    rw [← h.union]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
      fun e => (mem_union.mp e).elim h' (mem_sdiff.mp hx).2⟩

lemma Field.target (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n) :
    n ≤ s := by
  have h := (r.sizes).1
  have := w.req.fits.cap i
  have ht := w.short i
  by_cases e : i = R
  · rw [if_pos e] at ht; omega
  obtain ⟨x,hx⟩ := witness_of_acc w.terminal.1 e
  have := card_pos.mpr (show C.Nonempty from ⟨x,r.keeps hx⟩)
  omega

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {I : Type} [DecidableEq I] {i : I} {L M : Finset I} {a b : I → ℕ} {n : ℕ}

def adjust (a : I → ℕ) (i : I) (k : ℕ) (j : I) : ℕ := if j = i then k else a j

def minus (a : I → ℕ) (M : Finset I) (n : ℕ) (j : I) : ℕ :=
  a j - if j ∈ M then n else 0

lemma minus_succ (a : I → ℕ) (M : Finset I) (n : ℕ) :
    minus a M (n+1) = cut (minus a M n) M := by
  funext j
  unfold cut minus
  split <;> omega

lemma cut_adjust (a : I → ℕ) (i : I) (M : Finset I) (n : ℕ) :
    adjust (cut a M) i n = cut (adjust a i (n+1)) (insert i M) := by
  funext j
  by_cases e : j = i <;> simp [adjust,cut,e]

end

namespace Box
section
variable {I : Type} [DecidableEq I] {i : I} {L M : Finset I} {a b : I → ℕ} {n : ℕ}
variable {V : Type} [Fintype V] [Fintype I] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {q s m D : ℕ} {P : Box G R T} {f : V → Fin q} {C U : Finset V}

lemma Field.fixed (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (sub : M ⊆ L) (hc : M.card = q+1) (hp : ∀ k ∈ M, n ≤ a k) :
    TraceLift G H (P.A i) P.pay C U i L a (minus a M n) := by
  induction r with
  | start =>
    rw [show minus a M 0 = a from by funext j; simp [minus]]
    exact trace_start
  | @step H _ C U S J n z _ r e p _ _ ih =>
    rw [minus_succ]
    apply (w.stage r).lift_next e p w.lower (w.deg w.req w.eq)
      (ih (fun k hk => Nat.le_of_succ_le (hp k hk))) sub hc
    intro k hk
    unfold minus
    rw [if_pos hk]
    have := hp k hk
    omega

lemma Field.mass_bound (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n) :
    q*(s-n)+2 ≤ U.card := by
  have h := w.surplus w.req
  rw [show D-P.acc.card = q by have := w.eq; omega] at h
  have := r.sizes.2
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left q (w.target r)
  omega

lemma Field.reduced (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n) :
    ∃ t a, Usable q t P.rest a ∧ (∑ k ∈ P.rest, a k) + 1 = U.card ∧
      ∀ d, TraceLift G H (P.A i) P.pay C U i (insert i P.rest)
        (adjust b i ((P.A i).card+d)) (adjust a i (C.card+d)) := by
  induction r with
  | start => exact ⟨s,b,w.usable w.req w.eq,w.total_pay.symm,fun _ => trace_start⟩
  | @step H _ C U S J n z _ r e p nz ok ih =>
    obtain ⟨t,a,ha,ht,lift⟩ := ih
    have hs := w.target (r.step e p nz ok)
    have hm := w.mass_bound r
    have hh := Nat.mul_le_mul_left q (show 1 ≤ s-n by omega)
    rw [mul_one] at hh
    obtain ⟨M,k,top,hb⟩ := ha.reduce (lt_of_lt_of_le (by decide : 0 < 2) w.lower) (by omega)
    have hi : i ∉ M := fun h => mem_rest.mp (top.1 h) w.terminal.1
    refine ⟨k,cut a M,hb,?_,?_⟩
    · rw [card_sdiff_of_subset e.sub,e.size]
      have := sum_cut top.1 top.2.2.1
      have := top.2.1
      omega
    intro d
    have card : C.card + d = (C.erase z).card + d + 1 := by
      have := card_erase_add_one e.mem
      omega
    rw [cut_adjust,← card]
    apply (w.stage r).lift_next e p w.lower (w.deg w.req w.eq) (lift d)
      (insert_subset_insert i top.1) (by rw [card_insert_of_notMem hi,top.2.1])
    intro j hj
    unfold adjust
    split
    · omega
    next hn => exact top.2.2.1 _ ((mem_insert.mp hj).resolve_left hn)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

def Leave (P : Box G R T) (i : I) (C A : Finset V) : Prop :=
  (i = R ∧ A = C) ∨ (i ≠ R ∧ ∃ z, P.Witness i z ∧ A = C.erase z)

end

section
variable {V I : Type}  [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V}  [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

lemma leave_some (t : P.Terminal i) (C : Finset V) : ∃ A, P.Leave i C A := by
  by_cases e : i = R
  · exact ⟨C,.inl ⟨e,rfl⟩⟩
  obtain ⟨z,hz⟩ := witness_of_acc t.1 e
  exact ⟨_,.inr ⟨e,z,hz,rfl⟩⟩

lemma Witness.leave (h : P.Witness i z) (C : Finset V) : P.Leave i C (C.erase z) := by
  refine .inr ⟨?_,z,h,rfl⟩
  intro e
  subst i
  obtain ⟨_,j,_,p⟩ := h
  exact (via_root (mem_erase.mp p.mem).2).2 p

end

section
variable {V I : Type}  [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V}  [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {A : Finset V} {c : V → I}

lemma Leave.sub (h : P.Leave i C A) : A ⊆ C := by
  rcases h with ⟨_,rfl⟩|⟨_,z,_,rfl⟩
  · exact Subset.refl _
  exact erase_subset _ _

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {A : Finset V} {c : V → I}

lemma Strip.count (r : P.Strip i q f H C U n) (h : P.Leave i C A) :
    A.card+1 = C.card + if i = R then 1 else 0 := by
  rcases h with ⟨e,rfl⟩|⟨e,z,hz,rfl⟩
  · rw [if_pos e]
  rw [if_neg e,add_zero]
  exact card_erase_add_one (r.keeps hz)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V}  [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {A : Finset V} {c : V → I}

lemma Terminal.root_all (t : P.Terminal R) :
    P.A R ∪ P.pay = univ ∧ insert R P.rest = univ := by
  have e (j) (hj : j ∈ P.acc) := t.unique (via_root hj)
  constructor
  · apply eq_univ_of_forall
    intro v
    by_cases h : v ∈ P.A R
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_pay.mpr (fun j hj => by rwa [e j hj]))
  apply eq_univ_of_forall
  intro j
  by_cases hj : j ∈ P.acc
  · exact mem_insert.mpr (.inl (e j hj))
  exact mem_insert_of_mem (mem_rest.mpr hj)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {A : Finset V} {c : V → I}

lemma Field.avoid (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (l : P.Leave i C A)
    (paint : Paint G ((((P.A i ∪ P.pay) \ (C ∪ U))) ∪ (A ∪ U)) (insert i P.rest) b c)
    (safe : ∀ x ∈ A ∪ U, c x = i → Allowed R T i x) : False := by
  have h := w.stage r
  have sub := union_subset_union h.left h.right
  rcases l with ⟨e,rfl⟩|⟨ne,z,hz,rfl⟩
  · subst i
    obtain ⟨all,labels⟩ := w.terminal.root_all
    rw [sdiff_union_of_subset sub,all,labels] at paint
    refine w.no ⟨c,fun x y => paint.edge _ (mem_univ x) _ (mem_univ y),
      fun k => paint.size k (mem_univ _),?_⟩
    intro x hx e
    by_cases h' : x ∈ A ∪ U
    · exact safe _ h' e rfl hx
    exact r.legal x (mem_sdiff.mpr ⟨all.symm ▸ mem_univ _,h'⟩) rfl hx
  obtain ⟨hzC,j,ready,p⟩ := hz
  obtain ⟨Q,hQ⟩ := p.shift w.short
  obtain ⟨L,hl,e⟩ := hQ.prepend w.terminal.1 p.mem hzC ready
  have hk : z ∈ C := r.keeps ⟨hzC,j,ready,p⟩
  apply w.splice hl ne
  apply paint.patch.mono
  rw [e]
  intro v hv
  rcases mem_union.mp hv with hw|hw
  · obtain ⟨hv,hn⟩ := mem_sdiff.mp hw
    refine mem_union.mpr ((mem_union.mp hv).imp (fun g => mem_erase.mpr ⟨?_,g⟩) id)
    exact fun e => hn (mem_union_left _ (e.symm ▸ hk))
  exact union_subset_union (erase_subset_erase z h.left) h.right hw

end

end Box

end KX


-- Finish the reduced instance on the payer side. The short class may require special treatment.
open Finset SimpleGraph
namespace KX
section
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} {A Z F U C : Finset V} {L : Finset I} {a b : I → ℕ}
    {i R : I} {T : Finset V} {c : V → I}

lemma Paint.addClass (h : Paint H F L a c) (hi : i ∉ L) (hd : Disjoint Z F)
    (hz : Ind H Z) : ∃ d, Paint H (Z ∪ F) (insert i L) (adjust a i Z.card) d ∧
      ∀ x ∈ Z ∪ F, d x = i ↔ x ∈ Z := by
  let d (x) := if x ∈ Z then i else c x
  have e (x) (hx : x ∈ Z ∪ F) : d x = i ↔ x ∈ Z := by
    by_cases ha : x ∈ Z
    · simp [d,ha]
    have hf := h.mem x ((mem_union.mp hx).resolve_left ha)
    have hn : c x ≠ i := fun he => hi (he ▸ hf)
    simp [d,ha,hn]
  refine ⟨d,⟨?_,?_,?_⟩,e⟩
  · intro x hx
    by_cases ha : x ∈ Z
    · rw [(e x hx).mpr ha]; exact mem_insert_self _ _
    simp only [d,if_neg ha]
    exact mem_insert_of_mem (h.mem x ((mem_union.mp hx).resolve_left ha))
  · intro x hx y hy adj eq
    have he : x ∈ Z ↔ y ∈ Z := by rw [← e x hx,eq,e y hy]
    by_cases ha : x ∈ Z
    · exact hz _ ha _ (he.mp ha) adj
    have hb := mt he.mpr ha
    simp only [d,if_neg ha,if_neg hb] at eq
    exact h.edge x ((mem_union.mp hx).resolve_left ha) y
      ((mem_union.mp hy).resolve_left hb) adj eq
  intro j hj
  by_cases he : j = i
  · subst j
    simp only [adjust]
    congr 1
    ext x
    rw [mem_filter]
    exact ⟨fun g => (e _ g.1).mp g.2,fun g =>
      ⟨mem_union_left _ g,(e x (mem_union_left _ g)).mpr g⟩⟩
  rw [adjust,if_neg he,← h.size j ((mem_insert.mp hj).resolve_left he)]
  congr 1
  ext x
  simp only [mem_filter,d]
  by_cases hx : x ∈ Z
  · simp [hx,Ne.symm he,Finset.disjoint_left.mp hd hx]
  simp [hx]

end

namespace Box
section
variable {V I : Type} [DecidableEq V]
    {G H : SimpleGraph V} {A Z F U C : Finset V} {L : Finset I} {a b : I → ℕ}
    {i R : I} {T : Finset V} {c : V → I}
variable   [DecidableRel G.Adj] [DecidableRel H.Adj]
    {q s m D n : ℕ} {P : Box G R T} {f : V → Fin q} {x v z : V}

lemma clean_sub (h : Proper H q U f) (sub : F ⊆ U) (hm : ∀ v ∈ U, cnt H v U ≤ q) :
    Clean (H.induce (F : Set V)) q := by
  apply clean_induced
  · exact fun v hv => (cnt_mono sub).trans (hm _ (sub hv))
  intro K hk r
  obtain ⟨x,hx,y,hy,a,e⟩ := r.chrom f
  exact h _ (sub (hk hx)) _ (sub (hk hy)) a e

end

section
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} {A Z F U C : Finset V} {L : Finset I} {a b : I → ℕ}
    {i R : I} {T : Finset V} {c : V → I}
variable [Fintype V] [Fintype I] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {q s m D n : ℕ} {P : Box G R T} {f : V → Fin q} {x v z : V}

lemma Field.boundU (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n) :
    ∀ v ∈ U, cnt H v U ≤ q := by
  have h := w.stage r
  exact fun v hv => (h.deg _ hv).trans (w.deg w.req w.eq _ (h.right hv))

lemma Field.no_part (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (l : P.Leave i C A) (hz : Ind H Z) (ha : ∀ x ∈ Z, Allowed R T i x)
    (hd : Disjoint Z F) (hu : Z ∪ F = A ∪ U)
    (hs : Z.card = A.card + 1) (hf : Clean (H.induce (F : Set V)) q) : False := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨t,a,us,ht,lift⟩ := w.reduced r
  have nd := (w.stage r).dis.mono_left l.sub
  have he := congrArg card hu
  rw [card_union_of_disjoint hd,card_union_of_disjoint nd] at he
  obtain ⟨c,hc⟩ := Good.openPaint w.good w.lower hf us (by omega)
  have hn : i ∉ P.rest := fun hi => mem_rest.mp hi w.terminal.1
  obtain ⟨d,pd,ed⟩ := hc.addClass hn hd hz
  rw [hu,hs,r.count l] at pd
  rw [hu] at ed
  obtain ⟨g,hg,eg,_⟩ := lift (if i = R then 1 else 0) (A ∪ U) ∅ d
    (union_subset_union l.sub (Subset.refl _)) (empty_subset _) (empty_subset _)
    (by simp) (by simp) (by simp [Spare]) pd
  have hb : adjust b i ((P.A i).card + if i = R then 1 else 0) = b := by
    funext j
    by_cases e : j = i
    · subst j; rw [adjust,if_pos rfl]; exact w.short i
    simp [adjust,e]
  rw [hb] at hg
  exact w.avoid r l hg (fun x hx e => ha _ ((ed x hx).mp ((eg x hx).symm.trans e)))

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {A : Finset V}

lemma Field.must (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (l : P.Leave i C A) (hv : v ∈ U) (ha : Allowed R T i v) (miss : Miss H v A) : False := by
  have h := w.stage r
  have hd := h.dis.mono_left l.sub
  have hn : v ∉ A := Finset.disjoint_left.mp hd.symm hv
  apply w.no_part r l (Z := insert v A) (F := U.erase v)
  · intro x hx y hy e
    rcases mem_insert.mp hx with rfl|h₁ <;> rcases mem_insert.mp hy with rfl|h₂
    · exact e.ne rfl
    · exact miss _ h₂ e
    · exact miss _ h₁ e.symm
    exact h.ind _ (l.sub h₁) _ (l.sub h₂) e
  · intro x hx
    rcases mem_insert.mp hx with rfl|h₁
    · exact ha
    exact P.safe (h.left (l.sub h₁))
  · exact disjoint_insert_left.mpr ⟨notMem_erase _ _,hd.mono_right (erase_subset _ _)⟩
  · rw [insert_union,union_comm,← insert_union,insert_erase hv,union_comm]
  · exact card_insert_of_notMem hn
  exact clean_sub h.proper (erase_subset _ _) (w.boundU r)

lemma Field.touch (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hv : v ∈ U) (ha : Allowed R T i v) : 0 < cnt H v C := by
  rw [cnt_pos]
  by_contra! hn
  obtain ⟨A,l⟩ := leave_some w.terminal C
  exact w.must r l hv ha (fun x hx => hn x (l.sub hx))

lemma Field.fixed_center (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hv : v ∈ U) (ha : Allowed R T i v) (l : Lone H C v z) : ¬P.Witness i z := by
  intro hz
  exact w.must r (hz.leave C) hv ha (fun x hx a =>
    (mem_erase.mp hx).1 (l.2 x (mem_erase.mp hx).2 a))

lemma Field.center_bound (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hz : z ∈ C) (hn : ¬P.Witness i z) : cnt H z U ≤ q+1 := by
  rw [(w.stage r).cnt_left hz]
  have h := P.budget w.req z {i} (by
    intro j hj hne ha
    by_contra h
    rw [cnt_pos] at h
    push Not at h
    exact hn ⟨(w.stage r).left hz,j,⟨ha,h⟩,w.terminal.2 j hj (by simpa using hne)⟩)
  rw [card_singleton] at h
  have := w.eq
  omega

lemma Field.two_degrees (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hv : v ∈ U) : cnt H v U + cnt H v C ≤ q+1 := by
  have a := w.stage r
  have h := P.budget w.req v {i} (fun k hk _ ha => cnt_pos.mpr (w.contact (a.right hv) hk ha))
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr w.terminal.1),sum_singleton,card_singleton] at h
  rw [a.cnt_right hv]
  have := a.deg v hv
  have := cnt_mono (G := G) (v := v) a.left
  have := w.eq
  omega

lemma Field.spare (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hv : v ∈ U) (hd : q ≤ cnt H v U) :
    Allowed R T i v ∧ Miss G v (P.A i \ C) := by
  have a := w.stage r
  have hg := a.deg _ hv
  have eq := w.eq
  obtain ⟨hm,ht,one⟩ := w.bound w.req (a.right hv)
  have allow : Allowed R T i v := fun _ h => by have := ht h; omega
  have he := one (by omega) i w.terminal.1
  have hh := w.touch r hv allow
  rw [a.cnt_right hv] at hh
  refine ⟨allow,?_⟩
  intro x hx e
  exact (mem_sdiff.mp hx).2 (cnt_sat a.left (by omega) (mem_sdiff.mp hx).1 e)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type}  [Fintype I]  [DecidableEq I]
    {G H : SimpleGraph V}  [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {W : Finset V} {c : V → I} {Q : Box G R T}

lemma Terminal.preserve (t : P.Terminal i)
    (ho : ∀ k ∈ P.acc.erase i, Q.A k = P.A k)
    (keep : ∀ x, P.Witness i x → x ∈ Q.A i) : P.acc ⊆ Q.acc := by
  intro k hk
  apply mem_acc.mpr
  by_cases e : k = i
  · subst k
    by_cases er : i = R
    · subst i; exact .base (mem_univ _)
    obtain ⟨y,hy⟩ := witness_of_acc t.1 er
    have hh := keep y hy
    obtain ⟨_,j,r,p⟩ := hy
    refine ((p.same ho).mono (subset_univ _)).prepend (mem_univ i) ⟨y,hh,?_⟩
    unfold Ready
    rw [ho _ p.mem]
    exact r
  exact ((t.2 k hk e).same ho).mono (subset_univ _)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {W : Finset V} {c : V → I} {Q : Box G R T}

lemma Field.spare_failure (w : P.Field i q f b D s m)
    (hc : Paint G W (insert i P.rest) (adjust b i (P.A i).card) c)
    (sub : W ⊆ P.A i ∪ P.pay) (hp : v ∈ P.pay)
    (ha : Allowed R T i v) (safe : ∀ x ∈ W, c x = i → Allowed R T i x)
    (keep : ∀ x, P.Witness i x → x ∈ W ∧ c x = i)
    (sp : Spare G W {v} c i) (ne : c v ≠ i) : False := by
  have hd (k) (hk : k ∈ insert i P.rest) :
      adjust b i (P.A i).card k + (if k = R then 1 else 0) = b k := by
    by_cases e : k = i
    · subst k
      rw [adjust,if_pos rfl]
      exact w.short i
    ·
      have hr : k ≠ R := by
        rintro rfl
        have := (mem_insert.mp hk).resolve_left e
        exact mem_rest.mp this P.root_mem
      simp [adjust,e,hr]
  have ht (x) (hx : x ∈ W) : Allowed R T (c x) x := by
    by_cases e : c x = i
    · rw [e]; exact safe x hx e
    have hh := mem_rest.mp ((mem_insert.mp (hc.mem _ hx)).resolve_left e)
    exact fun g => (hh (g.symm ▸ P.root_mem)).elim
  have outside (k) (hk : k ∉ insert i P.rest) : Disjoint (P.A k) W := by
    have h : k ≠ i ∧ k ∈ P.acc := by simpa [mem_rest] using hk
    apply Finset.disjoint_left.mpr
    intro y hy he
    exact (mem_union.mp (sub he)).elim (fun g => h.1 (P.uniq hy g))
      (fun g => mem_pay.mp g _ h.2 hy)
  obtain ⟨Q,hQ,ho,hl⟩ := hc.rebox w.short hd ht outside
  have other (k) (hk : k ∈ P.acc.erase i) : Q.A k = P.A k :=
    ho k (by simpa [mem_rest] using mem_erase.mp hk)
  have here := hl i (mem_insert_self _ _)
  have hsub := w.terminal.preserve other (fun x hx => (here x).mpr (keep x hx))
  obtain ⟨w',e⟩ := w.transport hQ hsub
  have pv : v ∈ Q.pay := by
    rw [mem_pay,← e]
    intro k hk
    by_cases h : k = i
    · subst k; exact fun g => ne ((here _).mp g).2
    rw [other _ (mem_erase.mpr ⟨h,hk⟩)]
    exact mem_pay.mp hp k hk
  obtain ⟨x,hx,a⟩ := w'.contact pv (hsub w.terminal.1) ha
  obtain ⟨hx,ex⟩ := (here _).mp hx
  exact sp v (mem_singleton_self _) x hx ex a

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type}   [DecidableEq V]
    {G H : SimpleGraph V}   {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {u y : V}

lemma erase_add (ind : Ind H C) (l : Lone H C u z) : Ind H (insert u (C.erase z)) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|h₁ <;> rcases mem_insert.mp hy with rfl|h₂
  · exact e.ne rfl
  · exact (mem_erase.mp h₂).1 (l.2 _ (mem_erase.mp h₂).2 e)
  · exact (mem_erase.mp h₁).1 (l.2 _ (mem_erase.mp h₁).2 e.symm)
  exact ind _ (mem_erase.mp h₁).2 _ (mem_erase.mp h₂).2 e

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {u y : V}

lemma Field.pair (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hz : z ∈ C) (hu : u ∈ U) (au : Allowed R T i u) (lu : Lone H C u z)
    (hv : v ∈ U) (av : Allowed R T i v) (lv : Lone H C v z)
    (ne : v ≠ u) (extra : Miss G v (P.A i \ C)) : H.Adj v u := by
  by_contra miss
  have : Nonempty I := ⟨i⟩
  let Z := insert u (C.erase z)
  let W := Z ∪ U.erase u
  have vw : v ∈ W := mem_union_right _ (mem_erase.mpr ⟨ne,hv⟩)
  have sub : W ⊆ C ∪ U := union_subset
    (insert_subset (mem_union_right _ hu) ((erase_subset _ _).trans subset_union_left))
    ((erase_subset _ _).trans subset_union_right)
  have h := w.stage r
  have nu := Finset.disjoint_left.mp h.dis.symm hu
  have nv := Finset.disjoint_left.mp h.dis.symm hv
  have nd : Disjoint Z (U.erase u) := disjoint_insert_left.mpr
    ⟨notMem_erase _ _,h.dis.mono (erase_subset _ _) (erase_subset _ _)⟩
  obtain ⟨t,a,us,ht,lift⟩ := w.reduced r
  have hf := clean_sub h.proper (erase_subset u U) (w.boundU r)
  obtain ⟨c,hc⟩ := Good.openPaint w.good w.lower hf us
    (by have := card_erase_add_one hu; omega)
  have hn : i ∉ P.rest := fun hi => mem_rest.mp hi w.terminal.1
  obtain ⟨d,pd,ed⟩ := hc.addClass hn nd (erase_add h.ind lu)
  have size : Z.card = C.card := by
    unfold Z
    rw [card_insert_of_notMem (fun h => nu (mem_erase.mp h).2),card_erase_add_one hz]
  change Paint H W _ (adjust a i Z.card) d at pd
  rw [size] at pd
  have sp : Spare H W {v} d i := by
    intro y hy x hx e adj
    rw [mem_singleton.mp hy] at adj
    rcases mem_insert.mp ((ed _ hx).mp e) with rfl|h'
    · exact miss adj
    exact (mem_erase.mp h').1 (lv.2 _ (mem_erase.mp h').2 adj)
  have restore := lift 0
  simp only [add_zero] at restore
  obtain ⟨g,hg,eg,sg⟩ := restore W {v} d sub (singleton_subset_iff.mpr vw)
    (singleton_subset_iff.mpr hv) (by simp) (by simpa using extra) sp pd
  apply w.spare_failure hg (union_subset sdiff_subset
    (sub.trans (union_subset_union h.left h.right))) (h.right hv) av _ _ sg
  · rw [eg _ vw,Ne,ed _ vw]
    exact fun e => (mem_insert.mp e).elim ne (fun k => nv (mem_erase.mp k).2)
  · intro x hx e
    rcases mem_union.mp hx with h'|h'
    · exact r.legal _ h'
    rw [eg _ h'] at e
    rcases mem_insert.mp ((ed x h').mp e) with rfl|k
    · exact au
    exact P.safe (h.left (mem_erase.mp k).2)
  · intro x hx
    have ne' : x ≠ z := by rintro rfl; exact w.fixed_center r hu au lu hx
    have xz : x ∈ Z := mem_insert_of_mem (mem_erase.mpr ⟨ne',r.keeps hx⟩)
    have xw : x ∈ W := mem_union_left _ xz
    exact ⟨mem_union_right _ xw,(eg x xw).trans ((ed x xw).mpr xz)⟩

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {u y : V}

lemma Field.replant (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hz : z ∈ C) (hu : u ∈ U) (au : Allowed R T i u) (lu : Lone H C u z)
    (hv : v ∈ U) (lv : Lone H C v z) (ne : v ≠ u) :
    Clean (H.induce (↑(insert z ((U.erase u).erase v)) : Set V)) q := by
  have h := w.stage r
  let B := (U.erase u).erase v
  have sub : B ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have zo := Finset.disjoint_left.mp h.dis hz
  have zb : z ∉ B := fun g => zo (sub g)
  have low : cnt H z (insert z B) < q := by
    have max := w.center_bound r hz (w.fixed_center r hu au lu)
    have mem : v ∈ U.erase u := mem_erase.mpr ⟨ne,hv⟩
    have he : U = insert u (insert v B) := by unfold B; rw [insert_erase mem,insert_erase hu]
    have ub : u ∉ insert v B := by rw [show insert v B = U.erase u from insert_erase mem]; simp
    rw [he,cnt_insert _ _ ub,cnt_insert _ _ (show v ∉ B from notMem_erase _ _),
      if_pos lu.1.symm,if_pos lv.1.symm] at max
    rw [cnt_insert _ _ zb,if_neg (H.loopless.irrefl z)]
    omega
  apply clean_induced
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact low.le
    have hb := cnt_mono (G := H) (v := x) sub
    have hu' := w.boundU r _ (sub hx)
    rw [cnt_insert _ _ zb]
    split
    · next adj =>
      by_contra! bad
      have sat : q ≤ cnt H x U := by omega
      have deg := w.two_degrees r (sub hx)
      have pos : 0 < cnt H x C := cnt_pos.mpr ⟨z,hz,adj⟩
      have lone : Lone H C x z := ⟨adj,cnt_one (by omega : cnt H x C = 1) hz adj⟩
      obtain ⟨ax,miss⟩ := w.spare r (sub hx) sat
      have xu := (mem_erase.mp (mem_erase.mp hx).2).1
      have a := w.pair r hz hu au lu (sub hx) ax lone xu miss
      have := cnt_sat sub (by omega : cnt H x U ≤ cnt H x B) hu a
      exact notMem_erase _ _ (mem_erase.mp this).2
    omega
  intro K hk rigid
  have hn : z ∉ K := by
    intro hh
    have := cnt_mono (G := H) (v := z) hk
    rw [rigid.regular _ hh] at this
    exact low.not_ge this
  have hs : K ⊆ U := fun x hx => sub ((mem_insert.mp (hk hx)).resolve_left
    (fun he => hn (he ▸ hx)))
  obtain ⟨x,hx,y,hy,a,e⟩ := rigid.chrom f
  exact h.proper _ (hs hx) _ (hs hy) a e

lemma Field.clique (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (hz : z ∈ C) (hu : u ∈ U) (au : Allowed R T i u) (lu : Lone H C u z)
    (hv : v ∈ U) (av : Allowed R T i v) (lv : Lone H C v z)
    (ne : v ≠ u) : H.Adj v u := by
  by_contra miss
  have h := w.stage r
  have fresh := w.fixed_center r hu au lu
  obtain ⟨A,l⟩ := leave_some w.terminal C
  have za : z ∈ A := by
    rcases l with ⟨_,rfl⟩|⟨_,x,hx,rfl⟩
    · exact hz
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hz⟩
  have hd := h.dis.mono_left l.sub
  let Z := insert v (insert u (A.erase z))
  let F := insert z ((U.erase u).erase v)
  have hi : Ind H (insert u (A.erase z)) :=
    erase_add (h.ind.mono l.sub) ⟨lu.1,fun x hx => lu.2 x (l.sub hx)⟩
  have miss' : Miss H v (insert u (A.erase z)) := by
    intro x hx a
    rcases mem_insert.mp hx with rfl|g
    · contradiction
    exact (mem_erase.mp g).1 (lv.2 x (l.sub (mem_erase.mp g).2) a)
  apply w.no_part r l (Z := Z) (F := F) _ _ _ _ _ (w.replant r hz hu au lu hv lv ne)
  · intro x hx y hy a
    rcases mem_insert.mp hx with rfl|h₁ <;> rcases mem_insert.mp hy with rfl|h₂
    · exact a.ne rfl
    · exact miss' _ h₂ a
    · exact miss' _ h₁ a.symm
    exact hi _ h₁ _ h₂ a
  · intro x hx
    rcases mem_insert.mp hx with rfl|h₁
    · exact av
    rcases mem_insert.mp h₁ with rfl|h₂
    · exact au
    exact P.safe (h.left (l.sub (mem_erase.mp h₂).2))
  · have zn := Finset.disjoint_left.mp hd za
    have uZ : u ≠ z := by rintro rfl; contradiction
    have vZ : v ≠ z := by rintro rfl; contradiction
    unfold Z F
    rw [disjoint_insert_left,disjoint_insert_left,disjoint_insert_right]
    exact ⟨by simp [vZ],by simp [uZ],notMem_erase _ _,
      hd.mono (erase_subset _ _) ((erase_subset _ _).trans (erase_subset _ _))⟩
  · ext x
    have ex : x = z → x ∈ A := by rintro rfl; exact za
    have eu : x = u → x ∈ U := by rintro rfl; exact hu
    have ev : x = v → x ∈ U := by rintro rfl; exact hv
    simp only [Z,F,mem_union,mem_insert,mem_erase]
    tauto
  · have na := Finset.disjoint_left.mp hd.symm hu
    have nb := Finset.disjoint_left.mp hd.symm hv
    unfold Z
    rw [card_insert_of_notMem (by simp [ne,nb]),card_insert_of_notMem (by simp [na]),
      card_erase_add_one za]

end

end Box

end KX


-- Continue deletions until all surviving centers satisfy the incidence bound.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

noncomputable def pins (_P : Box G R T) (i : I) (H : SimpleGraph V) (C U : Finset V) (z : V) :
    Finset V := by classical exact U.filter fun v => Allowed R T i v ∧ Lone H C v z

end

section
variable {V I : Type}
    {G H : SimpleGraph V}   {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

lemma mem_pins : v ∈ P.pins i H C U z ↔ v ∈ U ∧ Allowed R T i v ∧ Lone H C v z := by
  classical exact mem_filter

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

noncomputable def freeCenters (P : Box G R T) (i : I) (H : SimpleGraph V) (C U : Finset V) :
    Finset V := by classical exact C.filter fun z => P.pins i H C U z = ∅

end

section
variable {V I : Type}   [DecidableEq V]
    {G H : SimpleGraph V}   {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

lemma mem_freeCenters : z ∈ P.freeCenters i H C U ↔ z ∈ C ∧ P.pins i H C U z = ∅ := by
  classical exact mem_filter

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

def Exhausted (P : Box G R T) (i : I) (H : SimpleGraph V) [DecidableRel H.Adj]
    (q : ℕ) (C U : Finset V) : Prop :=
  ∀ z ∈ C, (P.pins i H C U z).Nonempty → cnt H z U + (P.pins i H C U z).card ≤ 2*q

lemma Field.pin_info (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n) (hz : z ∈ C) :
    (P.pins i H C U z).card ≤ q ∧
      ∀ u ∈ P.pins i H C U z, ∀ v ∈ P.pins i H C U z, u ≠ v → H.Adj u v := by
  have cl : ∀ u ∈ P.pins i H C U z, ∀ v ∈ P.pins i H C U z, u ≠ v → H.Adj u v := by
    intro u hu v hv ne
    obtain ⟨hu,au,lu⟩ := mem_pins.mp hu
    obtain ⟨hv,av,lv⟩ := mem_pins.mp hv
    exact w.clique r hz hv av lv hu au lu ne
  have hinj : Set.InjOn f (P.pins i H C U z) := by
    intro u hu v hv e
    exact by_contra fun ne => (w.stage r).proper u (mem_pins.mp hu).1 v (mem_pins.mp hv).1
      (cl u hu v hv ne) e
  refine ⟨?_,cl⟩
  rw [← card_image_of_injOn hinj]
  exact (card_le_univ _).trans (Fintype.card_fin q).le

lemma Field.advance (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (bad : ¬P.Exhausted i H q C U) :
    ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj) (A B : Finset V), P.Strip i q f L A B (n+1) := by
  classical
  unfold Exhausted at bad
  push Not at bad
  obtain ⟨z,hz,⟨v,hv⟩,gt⟩ := bad
  obtain ⟨hv,av,lv⟩ := mem_pins.mp hv
  have hn := w.fixed_center r hv av lv
  have h := w.stage r
  obtain ⟨le,cl⟩ := w.pin_info r hz
  have := w.center_bound r hz hn
  have sub : P.pins i H C U z ⊆ U := fun _ hv => (mem_pins.mp hv).1
  have site : Site H q C U z (P.pins i H C U z) :=
    ⟨hz,by omega,sub,by omega,cl,fun _ hu => (mem_pins.mp hu).2.2⟩
  obtain ⟨J,p⟩ := pick w.lower site.size sub h.proper cl
    (show U \ P.pins i H C U z ⊆ U from sdiff_subset)
  refine ⟨_,_,_,_,r.step site p hn ?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|e
  · exact P.safe (h.left hz)
  exact (mem_pins.mp e).2.1

lemma Field.endStrip (w : P.Field i q f b D s m) :
    ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj) (A B : Finset V) (k : ℕ),
      P.Strip i q f L A B k ∧ P.Exhausted i L q A B := by
  classical
  let can (n) := ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj) (A B : Finset V),
    P.Strip i q f L A B n
  have h : can 0 := ⟨G,_,_,_,.start⟩
  let W := (range (s+1)).filter can
  have hs {n} (h : can n) : n ∈ W := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    obtain ⟨L,inst,A,B,r⟩ := h
    exact Nat.lt_succ_of_le (w.target r)
  obtain ⟨k,hk,hm⟩ := exists_max_image W id ⟨0,hs h⟩
  obtain ⟨L,inst,A,B,r⟩ := (mem_filter.mp hk).2
  refine ⟨L,inst,A,B,k,r,?_⟩
  intro z hz e
  by_contra! bad
  have hh : ¬P.Exhausted i L q A B := fun h => bad.not_ge (h _ hz e)
  exact Nat.not_succ_le_self k (hm _ (hs (w.advance r hh)))

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}
variable {W : Finset V}

lemma Field.incidence (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (sub : W ⊆ U) (good : ∀ v ∈ W, Allowed R T i v) :
    2*W.card + (W.filter fun v => 3 ≤ cnt H v C).card ≤
      ∑ x ∈ C, (cnt H x U + (P.pins i H C U x).card) := by
  have hs : (W.filter fun v => cnt H v C = 1) ⊆ C.biUnion (P.pins i H C U) := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨z,hz,a⟩ := cnt_pos.mp (show 0 < cnt H v C by omega)
    exact mem_biUnion.mpr ⟨z,hz,mem_pins.mpr ⟨sub hv,good v hv,a,cnt_one he hz a⟩⟩
  have hl : (∑ _ ∈ W, 2) + (W.filter fun v => 3 ≤ cnt H v C).card ≤
      (∑ v ∈ W, cnt H v C) + (W.filter fun v => cnt H v C = 1).card := by
    rw [← Nat.cast_id (W.filter fun v => 3 ≤ cnt H v C).card,
      ← Nat.cast_id (W.filter fun v => cnt H v C = 1).card,
      ← sum_boole,← sum_boole,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro v hv
    have := w.touch r (sub hv) (good v hv)
    split <;> split <;> omega
  rw [sum_const,smul_eq_mul,mul_comm] at hl
  rw [sum_add_distrib,cnt_symm]
  exact hl.trans (Nat.add_le_add (sum_le_sum_of_subset sub)
    ((card_le_card hs).trans card_biUnion_le))

lemma Field.not_root (w : P.Field i q f b D s m) : i ≠ R := by
  intro e
  subst i
  obtain ⟨H,inst,C,U,n,r,fin⟩ := w.endStrip
  have bound (x) (hx : x ∈ C) : cnt H x U + (P.pins R H C U x).card ≤ 2*q := by
    rcases (P.pins R H C U x).eq_empty_or_nonempty with h|h
    · have hh : ¬P.Witness R x := by
        intro hw
        obtain ⟨_,j,_,p⟩ := hw
        exact (via_root (mem_erase.mp p.mem).2).2 p
      have := w.center_bound r hx hh
      have := w.lower
      rw [h,card_empty]
      omega
    exact fin x hx h
  have le := (w.incidence r (show U \ T ⊆ U from sdiff_subset)
    (fun v hv _ => (mem_sdiff.mp hv).2)).trans (sum_le_sum bound)
  rw [sum_const,smul_eq_mul,mul_comm C.card,mul_assoc] at le
  have hh : U.card ≤ q*C.card + T.card := by
    have := card_sdiff_add_card_inter U T
    have := card_le_card (show U ∩ T ⊆ T from inter_subset_right)
    omega
  have hu : P.pay.card ≤ q*(P.A R).card + T.card := by
    rw [← r.sizes.1,← r.sizes.2,mul_add]
    omega
  have a : P.acc.card = 1 := by
    have e : P.acc = {R} := by
      ext j
      rw [mem_singleton]
      exact ⟨fun hj => w.terminal.unique (via_root hj),by rintro rfl; exact P.root_mem⟩
    rw [e,card_singleton]
  have eq := w.eq
  have h := w.surplus w.req
  rw [show D-P.acc.card = q by omega] at h
  have hc : (P.A R).card+1 = b R := by simpa using w.short R
  rcases T.eq_empty_or_nonempty with ht|ht
  · have := w.req.fits.cap R
    have := Nat.mul_le_mul_left q (show (P.A R).card ≤ s by omega)
    have hc := card_eq_zero.mpr ht
    omega
  have ht' := w.req.small ht
  have := Nat.mul_le_mul_left q (show (P.A R).card+2 ≤ s by omega)
  rw [mul_add] at this
  have := w.req.bound
  omega

lemma Field.charge (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (fin : P.Exhausted i H q C U) :
    2*P.pay.card + (U.filter fun v => 3 ≤ cnt H v C).card +
        2*q*(P.freeCenters i H C U).card ≤
      (∑ z ∈ P.freeCenters i H C U, cnt G z P.pay) + 2*q*(P.A i).card := by
  let A := P.freeCenters i H C U
  have sub : A ⊆ C := fun _ hx => (mem_freeCenters.mp hx).1
  let g (z) := cnt H z U + (P.pins i H C U z).card
  have le : 2*U.card + (U.filter fun v => 3 ≤ cnt H v C).card ≤ ∑ x ∈ C, g x :=
    w.incidence r (Subset.refl _) (fun _ _ e => (w.not_root e).elim)
  have he : (∑ z ∈ A, g z) = ∑ z ∈ A, cnt G z P.pay := by
    refine sum_congr rfl (fun z hz => ?_)
    obtain ⟨hz,hs⟩ := mem_freeCenters.mp hz
    unfold g; rw [hs,card_empty,add_zero,(w.stage r).cnt_left hz]
  have hl : ∑ z ∈ C \ A, g z ≤ ∑ _ ∈ C \ A, (2*q) := by
    apply sum_le_sum
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    exact fin _ hz (nonempty_iff_ne_empty.mpr (fun e => hn (mem_freeCenters.mpr ⟨hz,e⟩)))
  rw [← sum_sdiff sub,he] at le
  rw [sum_const,smul_eq_mul,mul_comm] at hl
  have h := congrArg (2*q*·) (card_sdiff_add_card_eq_card sub)
  rw [mul_add] at h
  rw [← r.sizes.1,← r.sizes.2,mul_add,mul_add _ C.card,mul_assoc 2 q n]
  unfold A at *
  omega

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {I : Type} [DecidableEq I] {L A J M : Finset I} {b : I → ℕ} {Y : I}
    {s q N h d : ℕ}

structure Supply (b : I → ℕ) (L : Finset I) (s q N : ℕ) : Prop where
  total : ∑ i ∈ L, b i = s+N
  cap : ∀ i ∈ L, b i ≤ s+1
  pos : ∀ i ∈ L, 0 < b i
  lower : q*s + (L.filter fun i => b i = s+1).card + 1 ≤ N
  upper : N ≤ q*s+q+1

structure Reserve (b : I → ℕ) (L A J M : Finset I) (Y : I) (s q N h : ℕ) : Prop
    extends Supply b L s q N where
  split : J = L \ A
  sub : A ⊆ L
  sum : (∑ i ∈ A, b i) + h = s
  outside : ∀ i ∈ J, h < b i ∧ (b i ≤ s → b i + h ≤ s)
  many : q < J.card
  least : ∀ i ∈ J, b Y ≤ b i
  small : b Y ≤ s
  mem : Y ∈ M
  full : ∀ i ∈ J, b i = s+1 → i ∈ M
  count : M.card = q+1
  incl : M ⊆ J

lemma Supply.reserve (w : Supply b L s q N) :
    ∃ A J M Y h, Reserve b L A J M Y s q N h := by
  obtain ⟨A,ha,le,mx⟩ := maxSubset b L s
  let h := s - ∑ i ∈ A, b i
  let J := L \ A
  have total : (∑ i ∈ J, b i) = N+h := by
    have hh := sum_sdiff (f := b) ha
    rw [w.total] at hh
    unfold J h
    omega
  have out (i) (hi : i ∈ J) : h < b i ∧ (b i ≤ s → b i+h ≤ s) := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    constructor
    · by_contra! e
      have hs : (∑ j ∈ insert i A, b j) ≤ s := by rw [sum_insert hn]; unfold h at e; omega
      have := mx _ (insert_subset hi ha) hs
      rw [sum_insert hn] at this
      have := w.pos i hi
      omega
    intro e
    have := mx {i} (singleton_subset_iff.mpr hi) (by simpa using e)
    rw [sum_singleton] at this
    unfold h; omega
  let B := J.filter fun i => b i = s+1
  have count : q*s + B.card + 1 ≤ N := by
    have hb := card_le_card (filter_subset_filter (fun i => b i = s+1)
      (show J ⊆ L from sdiff_subset))
    have := w.lower
    unfold B; omega
  have hsum : (∑ i ∈ J, b i) ≤ (∑ _ ∈ J, s) + B.card := by
    rw [← Nat.cast_id B.card]
    unfold B
    rw [← sum_boole,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have := w.cap i (mem_sdiff.mp hi).1
    split <;> omega
  rw [sum_const,smul_eq_mul] at hsum
  have many : q < J.card := by
    by_contra! hn
    have := Nat.mul_le_mul_right s hn
    omega
  have ub := w.upper
  have low : B.card ≤ q := by omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card (low.trans_lt many)
  obtain ⟨Y,hy,hm⟩ := exists_min_image J b ⟨x,hx⟩
  have hsmall : b Y ≤ s := by
    have := hm x hx
    have := w.cap x (mem_sdiff.mp hx).1
    have hn : b x ≠ s+1 := fun e => hx' (mem_filter.mpr ⟨hx,e⟩)
    omega
  obtain ⟨M,sub,incl,card⟩ := exists_subsuperset_card_eq
    (insert_subset hy (show B ⊆ J from filter_subset _ _))
    (show (insert Y B).card ≤ q+1 from (card_insert_le _ _).trans (by omega)) many
  exact ⟨A,J,M,Y,h,w,rfl,ha,by unfold h; omega,out,many,hm,hsmall,
    sub (mem_insert_self _ _),fun i hi e => sub (mem_insert_of_mem (mem_filter.mpr ⟨hi,e⟩)),
    card,incl⟩

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {I : Type} [DecidableEq I] {L A J M : Finset I} {b : I → ℕ} {Y : I}
    {s q N h d : ℕ}

def shortList (b : I → ℕ) (M : Finset I) (Y : I) (h d : ℕ) :=
  adjust (minus b M d) Y (b Y - h)

end

namespace Reserve
section
variable {I : Type} [DecidableEq I] {L A J M : Finset I} {b : I → ℕ} {Y : I}
    {s q N h d : ℕ}

lemma big (w : Reserve b L A J M Y s q N h) (i) (hi : i ∈ M) : h < b i :=
  (w.outside i (w.incl hi)).1

lemma low (w : Reserve b L A J M Y s q N h) : b Y + h ≤ s :=
  (w.outside Y (w.incl w.mem)).2 w.small

lemma min_size (w : Reserve b L A J M Y s q N h) (le : d ≤ h) (i) (hi : i ∈ J) :
    b Y - h ≤ shortList b M Y h d i := by
  have := w.least i hi
  unfold shortList adjust minus
  split
  · exact le_rfl
  split <;> omega

lemma pos' (w : Reserve b L A J M Y s q N h) (le : d ≤ h) :
    ∀ i ∈ J, 0 < shortList b M Y h d i := by
  intro i hi
  exact lt_of_lt_of_le (Nat.sub_pos_of_lt (w.big _ w.mem)) (w.min_size le i hi)

lemma pay_sum (w : Reserve b L A J M Y s q N h) (le : d ≤ h) :
    (∑ i ∈ J, shortList b M Y h d i) + q*d = N := by
  have ha : (∑ i ∈ J, b i) = N+h := by
    rw [w.split]
    have hh := sum_sdiff (f := b) w.sub
    rw [w.total] at hh
    have := w.sum
    omega
  have hb : (∑ i ∈ J, minus b M d i) + M.card*d = ∑ i ∈ J, b i := by
    have he : (∑ i ∈ J, if i ∈ M then d else 0) = M.card*d := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr w.incl,sum_const,smul_eq_mul]
    rw [← he,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := (w.outside i hi).1
    unfold minus; split <;> omega
  have hy := w.incl w.mem
  have hh : (∑ i ∈ J, shortList b M Y h d i) + (h-d) = ∑ i ∈ J, minus b M d i := by
    rw [← add_sum_erase _ _ hy,← add_sum_erase J (fun j => minus b M d j) hy]
    have eq (i) (hi : i ∈ J.erase Y) :
        shortList b M Y h d i = minus b M d i := by simp [shortList,adjust,(mem_erase.mp hi).1]
    rw [sum_congr rfl eq]
    have := w.big _ w.mem
    rw [show shortList b M Y h d Y = b Y - h by simp [shortList,adjust],
      show minus b M d Y = b Y - d by simp [minus,w.mem]]
    rw [add_right_comm]
    exact congrArg (fun x => x + ∑ j ∈ J.erase Y, minus b M d j) (show b Y - h + (h-d) = b Y - d by omega)
  rw [w.count,Nat.succ_mul] at hb
  omega

lemma admitList (w : Reserve b L A J M Y s q N h) (le : d ≤ h) :
    Admits q (s-d) J (shortList b M Y h d) := by
  have low := w.low
  have js : J ⊆ L := by rw [w.split]; exact sdiff_subset
  have hh (i) (hi : i ∈ J) : shortList b M Y h d i ≤
      (s-d) + (if b i = s+1 then 1 else 0) := by
    have cap := w.cap i (js hi)
    unfold shortList adjust minus
    by_cases e : b i = s+1
    · rw [if_pos e,if_pos (w.full i hi e)]
      split <;> omega
    have := (w.outside i hi).2 (by omega)
    rw [if_neg e]; split <;> omega
  refine ⟨fun i hi => (hh i hi).trans (by split <;> omega),?_⟩
  have hu : (∑ i ∈ J, shortList b M Y h d i) ≤
      (∑ i ∈ J, min (shortList b M Y h d i) (s-d)) +
      (J.filter fun i => b i = s+1).card := by
    rw [← Nat.cast_id (J.filter fun i => b i = s+1).card,← sum_boole,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have := hh i hi
    by_cases e : b i = s+1 <;> simp [e] at this ⊢ <;> omega
  have := card_le_card (filter_subset_filter (fun i => b i = s+1) js)
  have := w.pay_sum le
  have := w.lower
  have := Nat.mul_le_mul_left q (show d ≤ s by omega)
  rw [Nat.mul_sub]
  omega

end

end Reserve

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

def Large (P : Box G R T) (q : ℕ) (A : Finset V) : Prop :=
  2*q*A.card + 3 ≤ ∑ z ∈ A, cnt G z P.pay

lemma Field.supply (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (fin : P.Exhausted i H q C U) (small : ¬P.Large q (P.freeCenters i H C U)) :
    b i = s+1 ∧ Supply b (insert i P.rest) s q P.pay.card ∧
      (U.filter fun v => 3 ≤ cnt H v C).card ≤ 2*(q-1) := by
  have h := w.charge r fin
  have e := w.eq
  have low := w.surplus w.req
  rw [show D-P.acc.card = q by omega] at low
  unfold Large at small
  have size : (P.A i).card = b i := by simpa [w.not_root] using w.short i
  rw [size,mul_assoc 2 q (b i)] at h
  have cap := w.req.fits.cap i
  have bi : b i = s+1 := by
    by_contra! hn
    have := Nat.mul_le_mul_left q (show b i ≤ s by omega)
    omega
  rw [bi,Nat.mul_succ] at h
  have hi : i ∉ P.rest := fun he => mem_rest.mp he w.terminal.1
  refine ⟨bi,⟨?_,fun k _ => w.req.fits.cap k,fun k _ => w.req.pos k,?_,by omega⟩,by omega⟩
  · rw [sum_insert hi,bi,w.total_pay]; omega
  rw [filter_insert,if_pos bi,card_insert_of_notMem (fun g => hi (mem_filter.mp g).1)]
  omega

end

end Box

end KX

open Finset SimpleGraph
namespace KX
section
variable {I V : Type} [DecidableEq I] [DecidableEq V] {G : SimpleGraph V}
    {L A J M : Finset I} {a b : I → ℕ} {Y : I}
    {s q N h d : ℕ} {U F B X Z : Finset V} {c : V → I}

lemma Patch.complete [Nonempty I] (h : Patch G b L U) (total : ∑ i ∈ L, b i = U.card) :
    ∃ c, Paint G U L b c := by
  classical
  obtain ⟨K,hk,hd⟩ := h
  have eq : L.biUnion K = U := by
    apply eq_of_subset_of_card_le (biUnion_subset.mpr fun i hi => (hk i hi).1)
    rw [card_biUnion (fun i hi j hj => hd i hi j hj),← total]
    exact sum_le_sum fun i hi => (hk i hi).2.2.ge
  have ex (x) (hx : x ∈ U) : ∃ i, i ∈ L ∧ x ∈ K i :=
    mem_biUnion.mp (eq.symm ▸ hx)
  choose! c hc hc' using ex
  refine ⟨c,hc,fun x hx y hy e he => ?_,fun i hi => ?_⟩
  · exact (hk _ (hc x hx)).2.1 x (hc' x hx) y (he.symm ▸ hc' y hy) e
  rw [← (hk i hi).2.2]
  congr 1
  ext x
  rw [mem_filter]
  refine ⟨fun e => e.2 ▸ hc' _ e.1,fun h => ?_⟩
  have hx := (hk i hi).1 h
  exact ⟨hx,by_contra fun hn => Finset.disjoint_left.mp (hd _ (hc x hx) _ hi hn) (hc' x hx) h⟩

lemma Paint.erase (hp : Paint G U J a c) (he : ∀ i ∈ J, i ≠ Y → a i = b i) :
    Patch G b (J.erase Y) (U \ (U.filter fun x => c x = Y)) := by
  refine ⟨fun i => U.filter fun x => c x = i,?_,?_⟩
  · intro i hi
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    refine ⟨?_,?_,(hp.size i hi).trans (he i hi hn)⟩
    · intro x hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hx,fun g => hn (e.symm.trans (mem_filter.mp g).2)⟩
    intro x hx y hy adj
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    obtain ⟨hy,f⟩ := mem_filter.mp hy
    exact hp.edge _ hx _ hy adj (e.trans f.symm)
  exact fun _ _ _ _ hn => disjoint_left.mpr fun _ hx hy =>
    hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

end

namespace Reserve
section
variable {I V : Type} [DecidableEq I]  {G : SimpleGraph V}
    {L A J M : Finset I} {a b : I → ℕ} {Y : I}
    {s q N h d : ℕ} {U F B X Z : Finset V} {c : V → I}

lemma remain_total (w : Reserve b L A J M Y s q N h) (le : d ≤ h) (hu : U.card+q*d = N)
    (hb : B.card + d = s) : (∑ i ∈ L, minus b M d i) = B.card + U.card := by
  have sub : M ⊆ L := w.incl.trans (by rw [w.split]; exact sdiff_subset)
  have he : (∑ i ∈ L, minus b M d i) + M.card*d = ∑ i ∈ L, b i := by
    have ht : (∑ i ∈ L, if i ∈ M then d else 0) = M.card*d := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul]
    rw [← ht,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold minus
    split
    · next hh => have := w.big i hh; omega
    omega
  rw [w.count,Nat.succ_mul,w.total] at he
  omega

end

section
variable {I V : Type} [DecidableEq I] [DecidableEq V] {G : SimpleGraph V}
    {L A J M : Finset I} {a b : I → ℕ} {Y : I}
    {s q N h d : ℕ} {U F B X Z : Finset V} {c : V → I}

lemma rejoin (w : Reserve b L A J M Y s q N h) (le : d ≤ h) (hu : U.card+q*d = N)
    (hb : B.card+d = s) (hd : Disjoint B U)
    (hp : Paint G U J (shortList b M Y h d) c)
    (hx : Ind G X) (hz : Ind G Z) (hd' : Disjoint X Z)
    (he : X ∪ Z = B ∪ (U.filter fun x => c x = Y))
    (xsize : X.card = s-h) (zsize : Z.card = b Y-d) :
    ∃ c, Paint G (B ∪ U) L (minus b M d) c := by
  have : Nonempty I := ⟨Y⟩
  let F := U.filter fun x => c x = Y
  have hz' : Patch G (minus b M d) {Y} Z :=
    Patch.single hz (by simpa [minus,w.mem] using zsize)
  have hA : Patch G (minus b M d) A X := by
    apply Patch.slots hx
    have hh (i) (hi : i ∈ A) : minus b M d i = b i := by
      have hn : i ∉ M := fun h => (mem_sdiff.mp (w.split ▸ w.incl h)).2 hi
      simp [minus,hn]
    rw [sum_congr rfl hh]
    rw [xsize,← w.sum,Nat.add_sub_cancel]
  have hJ := hp.erase (b := minus b M d) (Y := Y)
    (fun i _ hn => by simp [shortList,adjust,hn])
  have de : Disjoint (X ∪ Z) (U \ F) := by
    rw [he]
    exact disjoint_union_left.mpr ⟨hd.mono_right sdiff_subset,disjoint_left.mpr
      fun _ hx hy => (mem_sdiff.mp hy).2 hx⟩
  have p := (hA.join hz' hd').join hJ de
  have eq : A ∪ {Y} ∪ J.erase Y = L := by
    rw [union_assoc,singleton_union,insert_erase (w.incl w.mem),w.split,union_sdiff_of_subset w.sub]
  rw [eq,he,union_assoc,union_sdiff_of_subset (filter_subset _ _)] at p
  apply p.complete
  rw [card_union_of_disjoint hd,w.remain_total le hu hb]

end

end Reserve

end KX

open Finset SimpleGraph
namespace KX
section
variable {I V : Type} [DecidableEq I] [DecidableEq V] {G : SimpleGraph V}
    {L A J M : Finset I} {a b : I → ℕ} {Y : I}
    {s q N h d : ℕ} {U F B X Z : Finset V} {c : V → I}

lemma Reserve.reassemble [Fintype V] [DecidableRel G.Adj] (w : Reserve b L A J M Y s q N h)
    (le : d ≤ h) (hu : U.card+q*d = N) (hb : B.card+d = s) (hd : Disjoint B U)
    (hi : Ind G B) (hg : Clean (G.induce (U : Set V)) q) (hq : 2 ≤ q) (ih : Good q)
    (low : ∀ v ∈ U, cnt G v U + cnt G v B ≤ q+1)
    (heavy : d < h → (U.filter fun v => 3 ≤ cnt G v B).card ≤ 2*(q-1)) :
    ∃ c, Paint G (B ∪ U) L (minus b M d) c := by
  let T := if d < h then U.filter fun v => 3 ≤ cnt G v B else ∅
  have cap : T.card ≤ 2*(q-1) := by
    unfold T
    split
    · exact heavy ‹_›
    simp
  have link (v) (hv : v ∈ T) : d < h ∧ v ∈ U ∧ 3 ≤ cnt G v B := by
    unfold T at hv
    split at hv
    · exact ⟨‹_›,mem_filter.mp hv⟩
    contradiction
  have lowT (v) (hv : v ∈ T) : cnt G v U + 2 ≤ q := by
    obtain ⟨_,h₁,h₂⟩ := link v hv
    have := low v h₁; omega
  have hY : shortList b M Y h d Y = b Y - h := by simp [shortList,adjust]
  have size : ∑ i ∈ J, shortList b M Y h d i = U.card := by have := w.pay_sum le; omega
  have hy := w.incl w.mem
  obtain ⟨c,hc,safe⟩ := ih.paint hq hg (w.admitList le) size (w.pos' le)
    (fun e => (w.many.ne e.symm).elim) hy cap lowT (by
      rintro ⟨v,hv⟩
      rw [hY]
      have := (link v hv).1
      have := w.low
      have := w.big _ w.mem
      exact ⟨w.many,by omega,w.min_size le⟩)
  let F := U.filter fun v => c v = Y
  have hf : Ind G F := by
    intro x hx y hy e
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact hc.edge x hx y hy e (ex.trans ey.symm)
  have cf : F.card = b Y - h := (hc.size Y hy).trans hY
  have df : Disjoint B F := hd.mono_right (filter_subset _ _)
  rcases le.eq_or_lt with e|lt
  · exact w.rejoin le hu hb hd hc hi hf df rfl (by omega) (by omega)
  have val (v) (hv : v ∈ F) : cnt G v B ≤ 2 := by
    obtain ⟨hv,e⟩ := mem_filter.mp hv
    by_contra! gt
    exact safe v hv (by unfold T; rw [if_pos lt]; exact mem_filter.mpr ⟨hv,gt⟩) e
  have := w.low
  have := w.big _ w.mem
  obtain ⟨X,Z,hx,hz,nd,eq,cx,cz⟩ := rotate hi hf df val
    (show F.card+(h-d) ≤ B.card by omega)
  exact w.rejoin le hu hb hd hc hx hz nd eq (by omega) (by omega)

end

end KX


-- Lower bound for the total payer degree at the surviving centers without a solo payer.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {q s m D n : ℕ} {P : Box G R T} {i : I} {f : V → Fin q}
    {C U S : Finset V} {x v z : V}

lemma Field.large (w : P.Field i q f b D s m) (r : P.Strip i q f H C U n)
    (fin : P.Exhausted i H q C U) : P.Large q (P.freeCenters i H C U) := by
  classical
  by_contra small
  obtain ⟨size,sup,heavy⟩ := w.supply r fin small
  obtain ⟨A,J,M,Y,h,res⟩ := sup.reserve
  have pre : ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj) (B W : Finset V) (d : ℕ),
      P.Strip i q f L B W d ∧ d ≤ h ∧
      (d < h → (W.filter fun v => 3 ≤ cnt L v B).card ≤ 2*(q-1)) := by
    rcases le_total n h with he|he
    · exact ⟨H,_,C,U,n,r,he,fun _ => heavy⟩
    obtain ⟨L,inst,B,W,g⟩ := r.initialSegment he
    exact ⟨L,inst,B,W,h,g,le_rfl,fun hh => (hh.ne rfl).elim⟩
  obtain ⟨L,inst,B,W,d,g,le,hde⟩ := pre
  have st := w.stage g
  obtain ⟨Z,l⟩ := leave_some w.terminal B
  have card : Z.card+d = s := by
    have hz := g.count l
    have hi := w.short i
    rw [if_neg w.not_root] at hi hz
    have := g.sizes.1
    omega
  have sub := l.sub
  have hm (v) (hv : v ∈ W) : cnt L v W + cnt L v Z ≤ q+1 :=
    le_trans (Nat.add_le_add_left (cnt_mono sub) _) (w.two_degrees g hv)
  have hh (lt : d < h) : (W.filter fun v => 3 ≤ cnt L v Z).card ≤ 2*(q-1) := by
    apply le_trans _ (hde lt)
    apply card_le_card
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,he.trans (cnt_mono sub)⟩
  obtain ⟨c,hc⟩ := res.reassemble le g.sizes.2 card (st.dis.mono_left sub) (st.ind.mono sub)
    (clean_sub st.proper (Subset.refl _) (w.boundU g)) w.lower w.good hm hh
  have incl : M ⊆ insert i P.rest := res.incl.trans (by rw [res.split]; exact sdiff_subset)
  have lift := w.fixed g incl res.count (a := b)
    (fun j hj => le.trans (res.big _ hj).le)
  obtain ⟨e,he,_⟩ := lift (Z ∪ W) ∅ c (union_subset_union sub (Subset.refl _))
    (empty_subset _) (empty_subset _) (by simp) (by simp) (by simp [Spare]) hc
  exact w.avoid g l he (fun _ _ _ e => (w.not_root e).elim)

end

end Box

end KX


-- Choose a minimal group of accessible classes that must pass through the same parent.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {R : I} {T : Finset V} {P Q : Box G R T}
    {p i j k : I} {J S : Finset I}

structure Group (P : Box G R T) (p : I) (J : Finset I) : Prop where
  par : p ∈ P.acc
  ne : J.Nonempty
  iff_mem : ∀ i, i ∈ J ↔ i ≠ p ∧ P.Via i p

end

namespace Group
section
variable {V I : Type} [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {R : I} {T : Finset V} {P Q : Box G R T}
    {p i j k : I} {J S : Finset I}

lemma out (g : P.Group p J) : p ∉ J := fun h => ((g.iff_mem p).mp h).1 rfl

lemma sub (g : P.Group p J) : J ⊆ P.acc := fun i hi => ((g.iff_mem i).mp hi).2.1

lemma all (g : P.Group p J) : insert p J ⊆ P.acc := insert_subset g.par g.sub

lemma size (g : P.Group p J) : (P.children p).card = J.card+1 := by
  have e : J = (P.children p).erase p := by
    ext i
    rw [g.iff_mem,mem_erase,mem_children]
  rw [e,card_erase_add_one (mem_children.mpr (via_self g.par))]

lemma not_root (g : P.Group p J) (hi : i ∈ J) : i ≠ R := by
  obtain ⟨hn,hv⟩ := (g.iff_mem i).mp hi
  exact fun e => hn (hv.antisymm (e.symm ▸ via_root g.par))

lemma route (g : P.Group p J) (hj : j ∈ P.acc) (hn : j ∉ insert p J) :
    P.Route (P.acc \ insert p J) j := by
  simp only [mem_insert,not_or] at hn
  have h : P.Route (P.acc.erase p) j := by
    by_contra he
    exact hn.2 ((g.iff_mem j).mpr ⟨hn.1,hj,he⟩)
  apply h.trim
  intro k hk r
  obtain ⟨nk,hk⟩ := mem_erase.mp hk
  exact mem_sdiff.mpr ⟨hk,fun hh => (mem_insert.mp hh).elim nk
    (fun h => ((g.iff_mem _).mp h).2.2 r)⟩

lemma no_exit (g : P.Group p J) (hi : i ∈ J) (hj : j ∈ P.acc \ insert p J) :
    ¬P.Arc i j := by
  obtain ⟨hn,hv⟩ := (g.iff_mem i).mp hi
  obtain ⟨hj,ne⟩ := mem_sdiff.mp hj
  intro a
  apply hv.2
  refine Route.prepend ?_ (mem_erase.mpr ⟨hn,hv.1⟩) a
  exact (g.route hj ne).mono fun k hk => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hk).2 (mem_insert.mpr (.inl e)),(mem_sdiff.mp hk).1⟩

lemma par_exit (g : P.Group p J) (hn : p ≠ R) :
    ∃ x ∈ P.A p, ∃ j ∈ P.acc \ insert p J, P.Ready j x := by
  obtain ⟨x,hx,j,hj,r⟩ := witness_of_acc g.par hn
  obtain ⟨ne,h⟩ := mem_erase.mp r.mem
  refine ⟨x,hx,j,mem_sdiff.mpr ⟨h,?_⟩,hj⟩
  exact fun e => (mem_insert.mp e).elim ne (fun h => ((g.iff_mem j).mp h).2.2 r)

lemma of_routes (hp : p ∈ P.acc) (hne : J.Nonempty) (out : p ∉ J) (nr : R ∉ J) (sub : J ⊆ P.acc)
    (outside : ∀ j ∈ P.acc \ insert p J, P.Route (P.acc \ insert p J) j)
    (no : ∀ i ∈ J, ∀ j ∈ P.acc \ insert p J, ¬P.Arc i j) : P.Group p J := by
  refine ⟨hp,hne,fun i => ⟨fun hi => ?_,?_⟩⟩
  · have hn : i ≠ p := by rintro rfl; contradiction
    refine ⟨hn,sub hi,fun r => ?_⟩
    have aux {S k} (h : P.Route S k) (hs : S ⊆ P.acc.erase p) (hk : k ∈ J) : False := by
      induction h with
      | base _ => exact nr hk
      | @step S k l h a r ih =>
        by_cases hl : l ∈ J
        · exact ih ((erase_subset _ _).trans hs) hl
        obtain ⟨ne,he⟩ := mem_erase.mp (hs (mem_erase.mp r.mem).2)
        exact no _ hk _ (mem_sdiff.mpr ⟨he,by simp [ne,hl]⟩) a
    exact aux r (Subset.refl _) hi
  rintro ⟨hn,hv⟩
  by_contra h
  have hj : i ∈ P.acc \ insert p J := mem_sdiff.mpr ⟨hv.1,by simp [hn,h]⟩
  exact hv.2 ((outside i hj).mono fun k hk =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hk).2 (mem_insert.mpr (.inl e)),(mem_sdiff.mp hk).1⟩)

end

end Group

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}

structure World (P : Box G R T) (b : I → ℕ) (D s m q : ℕ) : Prop extends P.Worst b where
  req : Request G D s m b R T
  eq : q + P.acc.card = D
  lower : 2 ≤ q
  good : Good q
  proper : ∃ f, Proper G q P.pay f

structure Court (P : Box G R T) (b : I → ℕ) (D s m q : ℕ) (p : I) (J : Finset I) : Prop
    extends P.World b D s m q, P.Group p J where
  least : ∀ (Q : Box G R T) (j : I) (L : Finset I),
    Q.World b D s m q → Q.Group j L → J.card ≤ L.card

lemma World.field (w : P.World b D s m q) (t : P.Terminal i) :
    ∃ f, P.Field i q f b D s m := by
  obtain ⟨f,hf⟩ := w.proper
  exact ⟨f,w.toWorst,w.req,w.eq,w.lower,w.good,t,hf⟩

lemma World.clean (w : P.World b D s m q) : Clean (G.induce (P.pay : Set V)) q := by
  obtain ⟨f,hf⟩ := w.proper
  exact clean_sub hf (Subset.refl _) (w.deg w.req w.eq)

lemma World.expose (w : P.World b D s m q) (hv : v ∈ P.pay) :
    ∃ Q, P.Same Q b ∧ Q.FreeAt v := by
  obtain ⟨Q,hQ,hf,eq,c,e⟩ := w.release w.req w.eq w.lower w.good w.clean hv
  exact ⟨Q,⟨hQ,eq,c,e⟩,hf⟩

lemma World.at_least_two (w : P.World b D s m q) : 2 ≤ P.acc.card := by
  by_contra! hn
  obtain ⟨i,h,_⟩ := terminal_above P.root_mem
  obtain ⟨f,a⟩ := w.field h
  exact a.not_root (card_le_one.mp (by omega : P.acc.card ≤ 1) _ h.1 _ P.root_mem)

end

section
variable {V I : Type}  [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}

lemma group_of_not_terminal (hi : i ∈ P.acc) (h : ¬P.Terminal i) :
    P.Group i ((P.children i).erase i) := by
  refine ⟨hi,?_,fun j => by rw [mem_erase,mem_children]⟩
  by_contra hn
  apply h
  refine ⟨hi,fun j hj e => ?_⟩
  by_contra g
  exact hn ⟨j,mem_erase.mpr ⟨e,mem_children.mpr ⟨hj,g⟩⟩⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}

lemma World.court (w : P.World b D s m q) :
    ∃ (Q : Box G R T) (p : I) (J : Finset I), Q.Court b D s m q p J := by
  classical
  let feasible (n : ℕ) := ∃ (Q : Box G R T) (p : I) (J : Finset I),
    Q.World b D s m q ∧ Q.Group p J ∧ J.card = n
  have g := group_of_not_terminal P.root_mem (fun t => t.not_root w.at_least_two rfl)
  have ex : ∃ n, feasible n := ⟨_,P,R,_,w,g,rfl⟩
  obtain ⟨Q,p,J,a,b',e⟩ := Nat.find_spec ex
  exact ⟨Q,p,J,a,b',fun S j L hs hg => e.le.trans
    (Nat.find_min' ex (show feasible L.card from ⟨S,j,L,hs,hg,rfl⟩))⟩

lemma Court.terminal (w : P.Court b D s m q p J) (hi : i ∈ J) : P.Terminal i := by
  by_contra h
  have g := group_of_not_terminal (w.sub hi) h
  have le := w.least _ _ _ w.toWorld g
  obtain ⟨ne,hv⟩ := (w.iff_mem i).mp hi
  have lt := hv.less ne
  rw [w.size,g.size] at lt
  omega

lemma World.large (w : P.World b D s m q) (t : P.Terminal i) :
    ∃ A ⊆ P.A i, P.Large q A := by
  obtain ⟨f,h⟩ := w.field t
  obtain ⟨H,inst,C,U,n,r,fin⟩ := h.endStrip
  exact ⟨_,fun _ hz => (h.stage r).left (mem_freeCenters.mp hz).1,h.large r fin⟩

lemma World.solo_fixed (w : P.World b D s m q) (hi : i ∈ P.acc)
    (hv : v ∈ P.pay) (ha : Allowed R T i v) (l : Lone G (P.A i) v x)
    : ¬P.Witness i x := by
  obtain ⟨Q,same,hf⟩ := w.expose hv
  rintro ⟨hx,j,r,a⟩
  have eq (k) (hk : k ∈ P.acc.erase i) := same.classes k (mem_erase.mp hk).2
  apply same.worst.solo hf ha (u := x)
  · refine ⟨by rwa [same.classes _ hi],j,?_,?_⟩
    · unfold Ready; rw [eq _ a.mem]; exact r
    rw [same.acc]; exact a.same eq
  rw [same.classes _ hi]
  exact l.2

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}

lemma meter (P : Box G R T) (req : Request G D s m b R T) (x : V) (S : Finset I)
    (lo : ∀ i ∈ P.acc, i ∉ S → Allowed R T i x → 0 < cnt G x (P.A i)) :
    cnt G x P.pay + P.acc.card + (∑ i ∈ S ∩ P.acc, cnt G x (P.A i)) + (if x ∈ T then 1 else 0) ≤ D + S.card := by
  let A := P.acc \ S
  have hb : A.card ≤ (∑ i ∈ A, cnt G x (P.A i)) + (if x ∈ T then 1 else 0) := by
    by_cases ht : x ∈ T
    · have hh : ∑ _ ∈ A.erase R, 1 ≤ ∑ i ∈ A.erase R, cnt G x (P.A i) :=
        sum_le_sum fun i hi => lo i (mem_sdiff.mp (mem_erase.mp hi).2).1
          (mem_sdiff.mp (mem_erase.mp hi).2).2 (fun e => ((mem_erase.mp hi).1 e).elim)
      have hs := sum_le_sum_of_subset (f := fun i => cnt G x (P.A i)) (erase_subset R A)
      simp only [sum_const,smul_eq_mul,mul_one] at hh
      rw [if_pos ht]
      by_cases h : R ∈ A
      · have := card_erase_add_one h; omega
      rw [erase_eq_of_notMem h] at hh; omega
    have hh : ∑ _ ∈ A, 1 ≤ ∑ i ∈ A, cnt G x (P.A i) :=
      sum_le_sum fun i hi => lo i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 (fun _ => ht)
    simpa [ht] using hh
  have hd : G.degree x + (if x ∈ T then 2 else 0) ≤ D := by
    split
    · next ht => have := req.low x ht; omega
    simpa using (G.degree_le_maxDegree x).trans req.clean.degree
  have hdeg := P.split_degree x
  have sub : S ∩ P.acc ⊆ P.acc := inter_subset_right
  have hsum := sum_sdiff (f := fun i => cnt G x (P.A i)) sub
  have he := card_sdiff_add_card_eq_card sub
  have ha : P.acc \ (S ∩ P.acc) = A := by ext; simp [A]
  rw [ha] at hsum he
  have := card_le_card (show S ∩ P.acc ⊆ S from inter_subset_left)
  by_cases ht : x ∈ T <;> simp [ht] at hd hb ⊢ <;> omega

lemma Court.meter (w : P.Court b D s m q p J) (hi : i ∈ J) (hx : x ∈ P.A i) :
    cnt G x P.pay + (∑ j ∈ insert p J, cnt G x (P.A j)) +
      (if x ∈ T then 1 else 0) ≤ q + J.card + 1 := by
  have hh := P.meter w.req x (insert p J) (by
    intro j hj hn ha
    by_contra h
    rw [cnt_pos] at h
    push Not at h
    exact w.no_exit hi (mem_sdiff.mpr ⟨hj,hn⟩) ⟨x,hx,ha,h⟩)
  rw [inter_eq_left.mpr w.all,card_insert_of_notMem w.out] at hh
  have := w.eq
  omega

lemma Court.many (w : P.Court b D s m q p J) : q ≤ J.card := by
  by_contra! hn
  obtain ⟨i,hi⟩ := w.ne
  obtain ⟨A,sub,h⟩ := w.large (w.terminal hi)
  unfold Large at h
  have le : ∑ x ∈ A, cnt G x P.pay ≤ ∑ _ ∈ A, (2*q) := by
    apply sum_le_sum
    intro x hx
    have := w.meter hi (sub hx)
    omega
  rw [sum_const,smul_eq_mul,mul_comm] at le
  omega

lemma Court.direct (w : P.Court b D s m q p J) (hi : i ∈ J) (hx : x ∈ P.A i)
    (high : q + J.card + 1 ≤ cnt G x P.pay) : x ∉ T ∧ P.Ready p x := by
  have h := w.meter hi hx
  have hp : cnt G x (P.A p) ≤ ∑ j ∈ insert p J, cnt G x (P.A j) :=
    single_le_sum (f := fun j => cnt G x (P.A j)) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
  have hn : x ∉ T := by intro e; rw [if_pos e] at h; omega
  refine ⟨hn,fun _ => hn,fun y hy a => ?_⟩
  have := cnt_pos.mpr (show ∃ y ∈ P.A p, G.Adj x y from ⟨y,hy,a⟩)
  omega

lemma Court.three (w : P.Court b D s m q p J) (he : J.card = q) (hi : i ∈ J) :
    3 ≤ ((P.A i).filter fun x => q + J.card + 1 ≤ cnt G x P.pay).card := by
  obtain ⟨A,sub,h⟩ := w.large (w.terminal hi)
  unfold Large at h
  have le : ∑ x ∈ A, cnt G x P.pay ≤ (∑ _ ∈ A, (2*q)) +
      (A.filter fun x => q + J.card + 1 ≤ cnt G x P.pay).card := by
    rw [← Nat.cast_id (A.filter fun x => q + J.card + 1 ≤ cnt G x P.pay).card,
      ← sum_boole,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := w.meter hi (sub hx)
    split <;> omega
  rw [sum_const,smul_eq_mul,mul_comm] at le
  exact le_trans (by omega) (card_le_card (filter_subset_filter _ sub))

end

end Box

end KX


-- Discrete potential of a target class. Removing a neighbor saves fall at the old degree. Adding one costs fall at the next degree.
open Finset SimpleGraph
namespace KX
section
variable {q k n m : ℕ}

def level (q : ℕ) := if q = 2 then 3 else q+2

def fall (q n : ℕ) := n - level q

def worth (q n : ℕ) := ∑ i ∈ range (n+1), fall q i

def rate (q k : ℕ) := if q = 2 then 3*k+4 else (q-1)*(2*k+q)

lemma level_eq (hq : 2 ≤ q) : q+1 ≤ level q ∧ level q ≤ 2*q := by
  unfold level
  split <;> omega

lemma worth_next (q n : ℕ) : worth q (n+1) = worth q n + fall q (n+1) :=
  sum_range_succ _ _

lemma worth_le (q : ℕ) (h : m ≤ n) : worth q m ≤ worth q n :=
  sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))

lemma worth_zero (h : n ≤ level q) : worth q n = 0 := by
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  unfold fall; omega

lemma worth_low (q n : ℕ) : fall q n ≤ worth q n := single_le_sum
  (f := fall q) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))

lemma rate_pos (hq : 2 ≤ q) (k : ℕ) : 0 < rate q k := by
  unfold rate
  split
  · omega
  exact Nat.mul_pos (by omega) (by omega)

lemma rate_bound (hq : 2 ≤ q) (hk : 0 < k) (hn : n ≤ 2*q+k) :
    q * (2*q+k-n) * fall q (n+1) + rate q k * n ≤
      k * n * fall q n + rate q k * (2*q) := by
  by_cases low : n < level q
  · have hl := (level_eq hq).2
    have hf : fall q (n+1) = 0 := by unfold fall; omega
    rw [hf,mul_zero,zero_add]
    exact le_trans (Nat.mul_le_mul_left _ (by omega : n ≤ 2*q)) (Nat.le_add_left _ _)
  have hm : level q ≤ n := by omega
  have hu : level q ≤ n+1 := by omega
  unfold fall
  by_cases e : q = 2
  · subst q
    simp only [level,rate,ite_true] at *
    zify [hn,hm,hu]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k+2 by omega) (sq_nonneg ((n : ℤ)-4))]
  simp only [level,rate,if_neg e] at *
  have he : 1 ≤ q := by omega
  zify [hn,hm,hu,he]
  have pos : 0 ≤ ((q : ℤ)*k)*(q-3) :=
    mul_nonneg (by positivity) (by omega)
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ k+q by omega) (sq_nonneg ((n : ℤ)-2*q))]

end

end KX

open Finset SimpleGraph
namespace KX
section
variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X B F Y : Finset V} {q k : ℕ}

def bill (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (f : V → ℕ) (v : V) :=
  ∑ x ∈ A, if G.Adj v x then f x else 0

abbrev loss (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B X : Finset V) :=
  bill G X (fun x => fall q (cnt G x B))

abbrev gain (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B F : Finset V) :=
  bill G F (fun x => fall q (cnt G x B+1))

lemma bill_sum (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (f : V → ℕ) :
    ∑ v ∈ B, bill G A f v = ∑ x ∈ A, cnt G x B * f x := by
  unfold bill
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he (v : V) : (if G.Adj v x then f x else 0) = if G.Adj x v then f x else 0 :=
    if_congr (G.adj_comm v x) rfl rfl
  simp_rw [he]
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

lemma balance {l g : V → ℕ} {t : V → V → ℕ}
    (row : ∀ v ∈ B, 0 < l v → k ≤ ∑ z ∈ Y, t v z)
    (col : ∀ z ∈ Y, (∑ v ∈ B, t v z) ≤ q)
    (pair : ∀ v ∈ B, ∀ z ∈ Y, 0 < t v z → l v ≤ g z) :
    k * (∑ v ∈ B, l v) ≤ q * ∑ z ∈ Y, g z := by
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ v ∈ B, ∑ z ∈ Y, t v z * g z := by
      apply sum_le_sum
      intro v hv
      by_cases h : 0 < l v
      · apply le_trans (Nat.mul_le_mul_right (l v) (row v hv h))
        rw [sum_mul]
        apply sum_le_sum
        intro z hz
        by_cases hh : 0 < t v z
        · exact Nat.mul_le_mul_left _ (pair v hv z hz hh)
        simp [show t v z = 0 by omega]
      simp [show l v = 0 by omega]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro z hz
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (col z hz)

lemma charge_impossible (hq : 2 ≤ q) (hk : 0 < k) (sub : F ⊆ X)
    (hl : 2*q*F.card+3 ≤ ∑ x ∈ F, cnt G x B)
    (hm : ∀ x ∈ X, cnt G x B + cnt G x Y ≤ 2*q+k)
    (h : k*(∑ v ∈ B, loss G q B X v) ≤ q * ∑ z ∈ Y, gain G q B F z) : False := by
  unfold loss gain at h
  rw [bill_sum,bill_sum,mul_sum,mul_sum] at h
  have inc := sum_le_sum_of_subset (f := fun x => k*(cnt G x B * fall q (cnt G x B))) sub
  have hs : ∑ x ∈ F, (q*(cnt G x Y * fall q (cnt G x B+1)) + rate q k * cnt G x B) ≤
      ∑ x ∈ F, (k*(cnt G x B * fall q (cnt G x B)) + rate q k*(2*q)) := by
    apply sum_le_sum
    intro x hx
    have he := hm x (sub hx)
    rw [← mul_assoc,← mul_assoc k]
    exact le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q
        (by omega : cnt G x Y ≤ 2*q+k-cnt G x B))) _)
      (rate_bound hq hk (by omega))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum _ _ (rate q k),sum_const,smul_eq_mul,
    mul_comm F.card,mul_assoc] at hs
  have lt := Nat.mul_lt_mul_of_pos_left (show 2*q*F.card < ∑ x ∈ F, cnt G x B by omega)
    (rate_pos hq k)
  omega

end

end KX


-- Minimize potential with the group and target name fixed. Fix one exhausted deletion sequence for this minimizer.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V}

noncomputable def cost (P : Box G R T) (q : ℕ) (i : I) : ℕ :=
  ∑ x ∈ P.A i, worth q (cnt G x P.pay)

structure Optimal (P : Box G R T) (b : I → ℕ) (D s m q : ℕ) (p : I) (J : Finset I)
    (i : I) (A : Finset V) : Prop extends P.Court b D s m q p J where
  target : i ∈ J
  mincost : ∀ (Q : Box G R T), Q.Court b D s m q p J → P.cost q i ≤ Q.cost q i
  stage_data : ∃ (f : V → Fin q) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
    (C U : Finset V) (n : ℕ), P.Field i q f b D s m ∧ P.Strip i q f H C U n ∧
      P.Exhausted i H q C U ∧ A = P.freeCenters i H C U

lemma Court.optimal (w : P.Court b D s m q p J) :
    ∃ (Q : Box G R T) (i : I) (A : Finset V), Q.Optimal b D s m q p J i A := by
  classical
  obtain ⟨i,hi⟩ := w.ne
  let feasible (n) := ∃ Q : Box G R T, Q.Court b D s m q p J ∧ Q.cost q i = n
  have ex : ∃ n, feasible n := ⟨_,P,w,rfl⟩
  obtain ⟨Q,hQ,e⟩ := Nat.find_spec ex
  obtain ⟨f,h⟩ := hQ.field (hQ.terminal hi)
  obtain ⟨H,inst,C,U,n,r,fin⟩ := h.endStrip
  refine ⟨Q,i,_,hQ,hi,?_,f,H,inst,C,U,n,h,r,fin,rfl⟩
  intro S hs
  exact e.le.trans (Nat.find_min' ex (show feasible (S.cost q i) from ⟨S,hs,rfl⟩))

lemma Optimal.large_set (o : P.Optimal b D s m q p J i A) : A ⊆ P.A i ∧ P.Large q A := by
  obtain ⟨f,H,inst,C,U,n,h,r,e,rfl⟩ := o.stage_data
  exact ⟨fun _ hx => (h.stage r).left (mem_freeCenters.mp hx).1,h.large r e⟩

lemma Field.no_solo {f : V → Fin q} (w : P.Field i q f b D s m) {H : SimpleGraph V} [DecidableRel H.Adj]
    {C U : Finset V} {n : ℕ} (r : P.Strip i q f H C U n)
    (hx : x ∈ P.A i) (high : q+1 < cnt G x P.pay) : x ∈ P.freeCenters i H C U := by
  have hc : x ∈ C := by
    induction r with
    | start => exact hx
    | step r h _ _ _ ih =>
      refine mem_erase.mpr ⟨?_,ih⟩
      intro e
      subst x
      have le := h.deg
      rw [(w.stage r).cnt_left h.mem] at le
      exact high.not_ge le
  refine mem_freeCenters.mpr ⟨hc,eq_empty_of_forall_notMem ?_⟩
  intro v hv
  obtain ⟨hv,ha,l⟩ := mem_pins.mp hv
  have le := w.center_bound r hc (w.fixed_center r hv ha l)
  rw [(w.stage r).cnt_left hc] at le
  exact high.not_ge le

lemma Optimal.contains (o : P.Optimal b D s m q p J i A)
    (hx : x ∈ P.A i) (high : q+1 < cnt G x P.pay) : x ∈ A := by
  obtain ⟨f,H,inst,C,U,n,h,r,_,rfl⟩ := o.stage_data
  exact h.no_solo r hx high

lemma World.single_cost (w : P.World b D s m q) (t : P.Terminal i)
    (hv : v ∈ P.pay) (ha : Allowed R T i v) (hx : x ∈ P.A i) (a : G.Adj v x)
    (one : cnt G v (P.A i) ≤ 1) : cnt G x P.pay ≤ q+1 := by
  obtain ⟨f,h⟩ := w.field t
  have pos := cnt_pos.mpr (show ∃ y ∈ P.A i, G.Adj v y from ⟨x,hx,a⟩)
  have l : Lone G (P.A i) v x := ⟨a,cnt_one (by omega : cnt G v (P.A i) = 1) hx a⟩
  exact h.center_bound .start hx (w.solo_fixed t.1 hv ha l)

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V}

def Root (P : Box G R T) (q : ℕ) (i : I) (v : V) : Prop :=
  v ∈ P.pay ∧ 0 < loss G q P.pay (P.A i) v

def Helper (P : Box G R T) (p : I) (J : Finset I) (j : I) (v : V) : Prop :=
  j ∈ insert p J ∧ Allowed R T j v ∧ cnt G v (P.A j) = 1 ∧
  (j = p → ∀ k ∈ J, ∃ x ∈ P.A k, P.Ready p x ∧ ¬G.Adj v x)

lemma Optimal.root_high (_o : P.Optimal b D s m q p J i A) (r : P.Root q i v) :
    ∃ x ∈ P.A i, G.Adj v x ∧ level q < cnt G x P.pay := by
  by_contra! hn
  have h : loss G q P.pay (P.A i) v = 0 := by
    apply sum_eq_zero
    intro x hx
    split
    · next e => exact Nat.sub_eq_zero_of_le (hn x hx e)
    rfl
  exact r.2.ne h.symm

lemma Optimal.double (o : P.Optimal b D s m q p J i A) (r : P.Root q i v) :
    2 ≤ cnt G v (P.A i) := by
  obtain ⟨x,hx,a,h⟩ := o.root_high r
  have := (level_eq o.lower).1
  by_contra! hn
  have := o.single_cost (o.terminal o.target) r.1 (fun e => (o.not_root o.target e).elim)
    hx a (by omega)
  omega

lemma Optimal.root_deg (o : P.Optimal b D s m q p J i A) (r : P.Root q i v) :
    cnt G v P.pay < q := by
  have e := o.eq
  obtain ⟨h,_,one⟩ := o.bound o.req r.1
  by_contra! hn
  have := one (by omega) _ (o.sub o.target)
  have := o.double r
  omega

noncomputable def available (P : Box G R T) (J : Finset I) (v : V) :=
  J.filter fun j => cnt G v (P.A j) = 1

lemma Court.options (o : P.Court b D s m q p J) (hv : v ∈ P.pay) :
    J.card + cnt G v P.pay + (if v ∈ T then 1 else 0) ≤
      q + (P.available J v).card := by
  have h := P.meter o.req v J
    (fun k hk _ ha => cnt_pos.mpr (o.contact hv hk ha))
  rw [inter_eq_left.mpr o.sub] at h
  have hl : (∑ _ ∈ J, 2) ≤ (∑ j ∈ J, cnt G v (P.A j)) + (P.available J v).card := by
    rw [← Nat.cast_id (P.available J v).card]
    unfold available
    rw [← sum_boole,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have := cnt_pos.mpr (o.contact hv (o.sub hj) (fun e => (o.not_root hj e).elim))
    split <;> omega
  rw [sum_const,smul_eq_mul] at hl
  have := o.eq
  omega

lemma Optimal.sibling (o : P.Optimal b D s m q p J i A) (r : P.Root q i v)
    (hj : j ∈ P.available J v) : j ≠ i ∧ P.Helper p J j v := by
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have ne : j ≠ i := by
    intro e
    subst j
    have := o.double r
    omega
  exact ⟨ne,mem_insert_of_mem hj,fun e => (o.not_root hj e).elim,he,
    fun e => (o.out (e ▸ hj)).elim⟩

lemma Court.parent (o : P.Court b D s m q p J) (hv : v ∈ P.pay)
    (empty : (P.available J v).card = 0) : P.Helper p J p v := by
  have h := o.options hv
  have := o.many
  have he : J.card = q := by omega
  have ord : v ∉ T := by intro a; rw [if_pos a] at h; omega
  have lo (j) (hj : j ∈ J) : 2 ≤ cnt G v (P.A j) := by
    have pos := cnt_pos.mpr (o.contact hv (o.sub hj) (fun _ => ord))
    by_contra! hn
    have hi : j ∈ P.available J v := mem_filter.mpr ⟨hj,by omega⟩
    rw [card_eq_zero.mp empty] at hi
    contradiction
  have cap := P.meter o.req v (insert p J)
    (fun k hk _ ha => cnt_pos.mpr (o.contact hv hk ha))
  rw [inter_eq_left.mpr o.all,card_insert_of_notMem o.out,sum_insert o.out] at cap
  have hl := sum_le_sum lo
  rw [sum_const,smul_eq_mul] at hl
  have hp := cnt_pos.mpr (o.contact hv o.par (fun _ => ord))
  have := o.eq
  refine ⟨mem_insert_self _ _,fun _ => ord,by omega,?_⟩
  intro _ k hk
  have deg : cnt G v (P.A k) ≤ 2 := by
    by_contra! hn
    have ht : (∑ _ ∈ J, 2) < ∑ j ∈ J, cnt G v (P.A j) := sum_lt_sum lo ⟨k,hk,hn⟩
    rw [sum_const,smul_eq_mul] at ht
    omega
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (deg.trans_lt
    (lt_of_lt_of_le (by decide : 2 < 3) (o.three he hk)))
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact ⟨x,hx,(o.direct hk hx hh).2,fun a => hn (mem_filter.mpr ⟨hx,a⟩)⟩

end

end Box

end KX


-- Double counting rules out a sufficiently large assignment of tickets whose endpoints cover the losses.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V}

noncomputable def need (P : Box G R T) (v : V) := if cnt G v P.pay = 0 then 2 else 1

lemma Optimal.row (o : P.Optimal b D s m q p J i A) (r : P.Root q i v) (t : V → ℕ)
    (enough : ∀ j, P.Helper p J j v → P.need v ≤ ∑ z ∈ P.A j, t z) :
    J.card-q+1 ≤ ∑ z ∈ (insert p J).biUnion P.A, t z := by
  rw [sum_biUnion (P.disj _)]
  have hl : ∑ _ ∈ P.available J v, P.need v ≤ ∑ j ∈ P.available J v, ∑ z ∈ P.A j, t z :=
    sum_le_sum fun j hj => enough j (o.sibling r hj).2
  rw [sum_const,smul_eq_mul] at hl
  have bound := hl.trans (sum_le_sum_of_subset
    (show P.available J v ⊆ insert p J from (filter_subset _ _).trans (subset_insert _ _)))
  have hh := o.options r.1
  have := o.many
  by_cases h : (P.available J v).card = 0
  · have hp := enough p (o.parent r.1 h)
    rw [sum_insert o.out]
    unfold need at hp
    split at hp <;> omega
  unfold need at bound
  split at bound <;> omega

end

section
variable {V I : Type}   [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V}

lemma team_degree (P : Box G R T) (J : Finset I) (x : V) :
    cnt G x (J.biUnion P.A) = ∑ j ∈ J, cnt G x (P.A j) := by
  have eq : ((J.biUnion P.A).filter (G.Adj x)) =
      J.biUnion (fun j => (P.A j).filter (G.Adj x)) := by
    ext v
    simp only [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨j,hj,hv⟩,a⟩; exact ⟨j,hj,hv,a⟩
    rintro ⟨j,hj,hv,a⟩; exact ⟨⟨j,hj,hv⟩,a⟩
  unfold cnt
  rw [eq,card_biUnion]
  intro j hj k hk hn
  exact (P.disj J hj hk hn).mono (filter_subset _ _) (filter_subset _ _)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V}

lemma Optimal.no_bills (o : P.Optimal b D s m q p J i A) (t : V → V → ℕ)
    (enough : ∀ v, P.Root q i v → ∀ j, P.Helper p J j v → P.need v ≤ ∑ z ∈ P.A j, t v z)
    (bound : ∀ j ∈ insert p J, ∀ z ∈ P.A j, (∑ v ∈ P.pay, t v z) ≤ q)
    (fair : ∀ v ∈ P.pay, ∀ z, 0 < t v z → loss G q P.pay (P.A i) v ≤ gain G q P.pay A z) :
    False := by
  let Y := (insert p J).biUnion P.A
  have col (z) (hz : z ∈ Y) : (∑ v ∈ P.pay, t v z) ≤ q := by
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hz
    exact bound j hj z h
  obtain ⟨sub,h⟩ := o.large_set
  have row (v) (hv : v ∈ P.pay) (h : 0 < loss G q P.pay (P.A i) v) :
      J.card-q+1 ≤ ∑ z ∈ Y, t v z := o.row ⟨hv,h⟩ (t v) (enough v ⟨hv,h⟩)
  have hm (x) (hx : x ∈ P.A i) : cnt G x P.pay + cnt G x Y ≤ 2*q + (J.card-q+1) := by
    unfold Y
    rw [team_degree]
    have := o.meter o.target hx
    have := o.many
    omega
  exact charge_impossible o.lower (Nat.succ_pos _) sub h hm
    (balance row col (fun v hv z _ => fair v hv z))

def Settle (G : SimpleGraph V) [DecidableRel G.Adj] (b : I → ℕ) (R : I) (T : Finset V)
    (D s m q : ℕ) : Prop :=
  ∀ (P : Box G R T) (p i : I) (J : Finset I) (A : Finset V), P.Optimal b D s m q p J i A → False

lemma World.impossible (w : P.World b D s m q) (settle : Settle G b R T D s m q) : False := by
  obtain ⟨Q,p,J,g⟩ := w.court
  obtain ⟨L,i,A,h⟩ := g.optimal
  exact settle L p i J A h

end

end Box

def Settlement : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : I → ℕ) (R : I) (T : Finset V)
    (D s m q : ℕ), Box.Settle G b R T D s m q

lemma descend (solution : Settlement) : Descent := by
  intro D _ ih base V I _ _ _ _ G _ s m b R T req near
  by_contra hn
  obtain ⟨P,w⟩ := Box.worst_exists near.box_short req.total hn
  let q := D-P.acc.card
  obtain ⟨Q,h,eq⟩ := w.best q
  have hl : 0 < P.acc.card := card_pos.mpr ⟨R,P.root_mem⟩
  have lt := w.acc_lt req
  have he : q + Q.acc.card = D := by unfold q; omega
  by_cases e : q = 1
  · rw [e] at h he
    exact h.not_one req he base
  have lo : 2 ≤ q := by unfold q at *; omega
  have good : Good q := ih q lo (by omega)
  have clean := h.induce req he lo
  have world : Q.World b D s m q :=
    ⟨h.toWorst,req,he,lo,good,h.toWorst.aux req he lo good clean⟩
  exact world.impossible (solution G b R T D s m q)

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {S : Finset I} {u z : V}

lemma Worst.reciprocal (w : P.Worst b) (path : P.Route S j) (nk : i ∉ S)
    (hu : P.FreeAt u) (ha : Allowed R T j u) (l : Lone G (P.A j) u z)
    (rx : P.Ready i z) (hx : x ∈ P.A i) (ry : P.Ready j x)
    (na : ¬G.Adj u x) : False := by
  have ne : i ≠ j := by rintro rfl; exact nk path.mem
  obtain ⟨Q,h⟩ := path.shift w.short
  have f := h.2.1 _ hu
  have sub := h.2.2.2
  have eq := h.2.2.1 i nk
  by_cases here : z ∈ Q.A j
  · have hy : x ∈ Q.A i := by rwa [eq]
    have re : Q.Ready j x := ⟨ry.1,fun _ he => ry.2 _ (sub he)⟩
    let L := Q.move i j x re
    obtain ⟨e₁,e₂,_⟩ := Q.moved hy ne re
    have hz' : z ∈ L.A j := by
      unfold L
      rw [e₂]
      exact mem_insert_of_mem here
    have rz : L.Ready i z := by
      unfold Ready L
      rw [e₁,eq]
      exact ⟨rx.1,fun _ he => rx.2 _ (mem_erase.mp he).2⟩
    let M := L.move j i z rz
    have sc : M.Short b j := L.moved_short hz' ne.symm rz (Q.moved_short hy ne re h.1)
    have ff : M.FreeAt u := L.move_free hz' ne.symm rz (Q.move_free hy ne re f)
    have ready : M.Ready j u := by
      refine ⟨ha,?_⟩
      have em : M.A j = (L.A j).erase z := (L.moved hz' ne.symm rz).1
      have el : L.A j = insert x (Q.A j) := e₂
      rw [em,el]
      intro y hy a
      obtain ⟨nz,hy⟩ := mem_erase.mp hy
      rcases mem_insert.mp hy with rfl|h'
      · contradiction
      exact nz (l.2 _ (sub h') a)
    exact w.no ((M.put j u ff ready).full (M.short_put sc) w.total)
  have ready : Q.Ready j u := ⟨ha,fun y hy a => here ((l.2 _ (sub hy) a) ▸ hy)⟩
  exact w.no ((Q.put j u f ready).full (Q.short_put h.1) w.total)

end

end Box

end KX


-- An exchange changes a helper class while preserving the accessible names and the required routes.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

structure Frame (P Q : Box G R T) (b : I → ℕ) (p : I) (J : Finset I) (j : I) : Prop where
  worst : Q.Worst b
  acc : Q.acc = P.acc
  fixed : ∀ k ∈ P.acc, k ≠ j → Q.A k = P.A k
  retain : ∀ x, P.Witness j x → x ∈ Q.A j
  direct : j = p → ∀ k ∈ J, ∃ x ∈ P.A k, P.Witness k x ∧ Q.Ready p x
  outside : j ∈ J → ∀ k ∈ P.acc \ insert p J, ¬Q.Arc j k

end

section
variable {V I : Type}  [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

lemma Group.par_route (g : P.Group p J) : P.Route (insert p (P.acc \ insert p J)) p := by
  by_cases e : p = R
  · subst p; exact .base (mem_insert_self _ _)
  obtain ⟨x,hx,j,hj,r⟩ := g.par_exit e
  have h := g.route (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  exact (h.mono (subset_insert _ _)).prepend (mem_insert_self _ _) ⟨x,hx,r⟩

lemma Group.mark (g : P.Group p J) (hi : i ∈ J) (hx : x ∈ P.A i)
    (hr : P.Ready p x) : P.Witness i x := by
  refine ⟨hx,p,hr,g.par_route.mono ?_⟩
  intro k hk
  rcases mem_insert.mp hk with rfl|h
  · exact mem_erase.mpr ⟨((g.iff_mem i).mp hi).1.symm,g.par⟩
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  exact mem_erase.mpr ⟨fun e => h' (e.symm ▸ mem_insert_of_mem hi),h⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

lemma Court.initial (w : P.Court b D s m q p J) (h : P.Helper p J j v) :
    P.Frame P b p J j := by
  refine ⟨w.toWorst,rfl,fun _ _ _ => rfl,fun _ hw => hw.1,?_,?_⟩
  · intro e k hk
    obtain ⟨x,hx,hr,_⟩ := h.2.2.2 e k hk
    exact ⟨x,hx,w.mark hk hx hr,hr⟩
  exact fun hj _ hk => w.no_exit hj hk

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

lemma Frame.copy (g : P.Group p J) (r : P.Frame Q b p J j) (h : Q.Same L b) : P.Frame L b p J j := by
  have eq (k) (hk : k ∈ P.acc) := h.classes k (r.acc.symm ▸ hk)
  refine ⟨h.worst,h.acc.trans r.acc,fun k hk ne => (eq k hk).trans (r.fixed k hk ne),?_,?_,?_⟩
  · intro x hx
    obtain ⟨hy,l,a,g⟩ := hx
    have hj : j ∈ P.acc := mem_acc.mpr
      ((g.mono (subset_univ _)).prepend (mem_univ _) ⟨x,hy,a⟩)
    rw [eq _ hj]
    exact r.retain x ⟨hy,l,a,g⟩
  · intro e k hk
    obtain ⟨x,hx,hw,hr⟩ := r.direct e k hk
    refine ⟨x,hx,hw,?_⟩
    unfold Ready
    rw [eq _ g.par]; exact hr
  intro hj k hk
  unfold Arc Ready
  rw [eq _ (mem_sdiff.mp hk).1,eq _ (g.sub hj)]
  exact r.outside hj _ hk

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

lemma Frame.group (r : P.Frame Q b p J j) (g : P.Group p J) (hj : j ∈ insert p J) :
    Q.Group p J := by
  have eq (k) (hk : k ∈ P.acc \ insert p J) : Q.A k = P.A k :=
    r.fixed k (mem_sdiff.mp hk).1 (fun e => (mem_sdiff.mp hk).2 (e.symm ▸ hj))
  apply Group.of_routes (r.acc.symm ▸ g.par) g.ne g.out
    (fun h => g.not_root h rfl) (by rw [r.acc]; exact g.sub)
  · rw [r.acc]
    intro k hk
    exact (g.route (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2).same eq
  rw [r.acc]
  intro i hi k hk
  by_cases e : i = j
  · subst i; exact r.outside hi k hk
  unfold Arc Ready
  rw [eq k hk,r.fixed i (g.sub hi) e]
  exact g.no_exit hi hk

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

lemma Frame.court (r : P.Frame Q b p J j) (w : P.Court b D s m q p J)
    (hj : j ∈ insert p J) (hf : ∃ f, Proper G q Q.pay f) : Q.Court b D s m q p J :=
  ⟨⟨r.worst,w.req,by rw [r.acc]; exact w.eq,w.lower,w.good,hf⟩,
    r.group w.toGroup hj,w.least⟩

lemma Frame.terminal (r : P.Frame Q b p J j) (w : P.Court b D s m q p J) (hj : j ∈ J) :
    Q.Terminal j := by
  unfold Terminal
  rw [r.acc]
  refine ⟨w.sub hj,fun k hk hn => ?_⟩
  exact ((w.terminal hj).2 _ hk hn).same
    (fun l hl => r.fixed _ (mem_erase.mp hl).2 (mem_erase.mp hl).1)

lemma Frame.immovable (r : P.Frame Q b p J j) (w : P.Court b D s m q p J)
    (hj : j ∈ insert p J) (hu : Q.FreeAt u) (ha : Allowed R T j u) (l : Lone G (Q.A j) u z)
    (hz : z ∈ Q.A j)
    (direct : j = p → ∀ k ∈ J, ∃ x ∈ P.A k, Q.Ready p x ∧ ¬G.Adj u x)
    (hk : k ∈ P.acc) (hn : k ≠ j) : ¬Q.Ready k z := by
  intro ready
  rcases mem_insert.mp hj with e|h
  · subst j
    have g := r.group w.toGroup (mem_insert_self _ _)
    by_cases h : k ∈ J
    · obtain ⟨x,hx,hp,na⟩ := direct rfl k h
      have out : k ∉ insert p (Q.acc \ insert p J) := by
        simp [hn,h]
      have here : x ∈ Q.A k := by rwa [r.fixed k hk hn]
      exact r.worst.reciprocal g.par_route out hu ha l ready here hp na
    have hg := g.route (r.acc.symm ▸ hk : k ∈ Q.acc) (by simp [hn,h])
    apply r.worst.solo hu ha ⟨hz,k,ready,?_⟩ l.2
    exact hg.mono fun t ht => mem_erase.mpr ⟨fun e => (mem_sdiff.mp ht).2
      (mem_insert.mpr (.inl e)),(mem_sdiff.mp ht).1⟩
  exact r.worst.solo hu ha ⟨hz,k,ready,(r.terminal w h).2 k (r.acc.symm ▸ hk) hn⟩ l.2

lemma Court.constructFrame (w : P.Court b D s m q p J)
    (hj : j ∈ insert p J) (hQ : Q.Short b R)
    (fixed : ∀ k ∈ P.acc, k ≠ j → Q.A k = P.A k)
    (retain : ∀ x, P.Witness j x → x ∈ Q.A j)
    (direct : j = p → ∀ k ∈ J, ∃ x ∈ P.A k, P.Witness k x ∧ Q.Ready p x)
    (outside : j ∈ J → ∀ k ∈ P.acc \ insert p J, ¬Q.Arc j k) :
    P.Frame Q b p J j := by
  have sub : P.acc ⊆ Q.acc := by
    rcases mem_insert.mp hj with e|hj
    · subst j
      have out (k) (hk : k ∈ P.acc \ insert p J) : k ∈ Q.acc := by
        have h := w.route (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
        have eq (x) (hx : x ∈ P.acc \ insert p J) : Q.A x = P.A x :=
          fixed _ (mem_sdiff.mp hx).1 (fun he => (mem_sdiff.mp hx).2 (mem_insert.mpr (.inl he)))
        exact mem_acc.mpr ((h.same eq).mono (subset_univ _))
      have par : p ∈ Q.acc := by
        by_cases hr : p = R
        · subst p; exact Q.root_mem
        obtain ⟨x,hx,k,hk,r⟩ := w.par_exit hr
        have hy := w.route (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
        have hw : P.Witness p x := by
          refine ⟨hx,k,r,hy.mono ?_⟩
          exact fun _ hh => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hh).2
            (mem_insert.mpr (.inl e)),(mem_sdiff.mp hh).1⟩
        apply mem_acc.mpr
        apply (mem_acc.mp (out k hk)).prepend (mem_univ _)
        refine ⟨x,retain x hw,?_⟩
        unfold Ready
        rw [fixed k (mem_sdiff.mp hk).1
          (fun e => (mem_sdiff.mp hk).2 (mem_insert.mpr (.inl e)))]
        exact r
      intro k hk
      by_cases hn : k = p
      · rwa [hn]
      by_cases h : k ∈ J
      · obtain ⟨x,hx,_,hr⟩ := direct rfl k h
        exact mem_acc.mpr ((mem_acc.mp par).prepend (mem_univ _)
          ⟨x,by rwa [fixed k hk hn],hr⟩)
      exact out k (mem_sdiff.mpr ⟨hk,by simp [hn,h]⟩)
    exact (w.terminal hj).preserve
      (fun k hk => fixed _ (mem_erase.mp hk).2 (mem_erase.mp hk).1) retain
  obtain ⟨w',eq⟩ := w.transport hQ sub
  exact ⟨w',eq.symm,fixed,retain,direct,outside⟩

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

structure Turn (P Q : Box G R T) (j : I) (u z : V) : Prop where
  before : u ∈ P.pay
  site : z ∈ P.A j
  lone : Lone G (P.A j) u z
  locked : ∀ k ∈ P.acc, k ≠ j → ¬P.Ready k z
  pay : Q.pay = insert z (P.pay.erase u)
  here : Q.A j = insert u ((P.A j).erase z)
  vacant : Q.FreeAt z

def Direct (P Q : Box G R T) (p : I) (J : Finset I) (j : I) (u : V) : Prop :=
  j = p → ∀ k ∈ J, ∃ x ∈ P.A k, P.Witness k x ∧ Q.Ready p x ∧ ¬G.Adj u x

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

lemma Direct.copy (d : P.Direct Q p J j u) (h : Q.Same L b) (hp : p ∈ Q.acc) :
    P.Direct L p J j u := by
  intro e k hk
  obtain ⟨x,hx,hw,r,na⟩ := d e k hk
  exact ⟨x,hx,hw,by unfold Ready; rw [h.classes _ hp]; exact r,na⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}

lemma Frame.turn (r : P.Frame Q b p J j) (w : P.Court b D s m q p J)
    (hj : j ∈ insert p J) (dr : P.Direct Q p J j u)
    (hu : u ∈ Q.pay) (exp : ∃ W, Q.Same W b ∧ W.FreeAt u) (ha : Allowed R T j u)
    (hz : z ∈ Q.A j) (l : Lone G (Q.A j) u z) :
    ∃ L, P.Frame L b p J j ∧ Q.Turn L j u z := by
  obtain ⟨W,h,hf⟩ := exp
  have g := r.copy w.toGroup h
  have hj' : j ∈ Q.acc := r.acc.symm ▸ w.all hj
  have eq := h.classes j hj'
  have d := dr.copy h (r.acc.symm ▸ w.par)
  have hz' : z ∈ W.A j := by rwa [eq]
  have l' : Lone G (W.A j) u z := by rwa [eq]
  have fixed (k : I) := g.immovable (k := k) w hj hf ha l' hz' (by
    intro e k hk
    obtain ⟨x,hx,_,rx,ne⟩ := d e k hk
    exact ⟨x,hx,rx,ne⟩)
  have stop (k) (hk : k ∈ P.acc) (ne : k ≠ j) : ¬P.Ready k z := by
    have := fixed k hk ne
    unfold Ready at *
    rwa [g.fixed k hk ne] at this
  obtain ⟨L,hL,sw⟩ := swap h.worst.short hz' hf ha l'.2
  have f (k) (hk : k ∈ P.acc) (ne : k ≠ j) : L.A k = P.A k :=
    (sw.other k ne).trans (g.fixed k hk ne)
  have fr : P.Frame L b p J j := by
    apply w.constructFrame hj hL f
    · intro x hx
      have hw := g.retain x hx
      rw [sw.here]
      apply mem_insert_of_mem
      refine mem_erase.mpr ⟨?_,hw⟩
      intro e
      subst x
      obtain ⟨_,k,hr,p⟩ := hx
      exact stop k (mem_erase.mp p.mem).2 (mem_erase.mp p.mem).1 hr
    · intro e k hk
      subst j
      obtain ⟨x,hx,hw,hr,ne⟩ := d rfl k hk
      refine ⟨x,hx,hw,hr.1,?_⟩
      rw [sw.here]
      intro y hy a
      rcases mem_insert.mp hy with rfl|h'
      · exact ne a.symm
      exact hr.2 _ (mem_erase.mp h').2 a
    · intro ht k hk arc
      obtain ⟨y,hy,hr⟩ := arc
      have ne : k ≠ j := fun e => (mem_sdiff.mp hk).2 (e.symm ▸ hj)
      have hW : W.Ready k y := by
        unfold Ready at *
        rwa [sw.other k ne] at hr
      rw [sw.here] at hy
      rcases mem_insert.mp hy with e|e
      · subst y
        exact h.worst.forbid hf (g.acc.symm ▸ (mem_sdiff.mp hk).1) hW
      exact g.outside ht k hk ⟨_,(mem_erase.mp e).2,hW⟩
  refine ⟨L,fr,hu,hz,l,?_,?_,?_,sw.free⟩
  · intro k hk ne
    have hh := fixed k (r.acc ▸ hk) ne
    unfold Ready at hh
    rwa [h.classes k hk] at hh
  · rw [sw.pay_eq (h.acc.symm ▸ hj') (fr.acc.trans g.acc.symm),h.pay]
  rw [sw.here,eq]

lemma Optimal.first_turn (o : P.Optimal b D s m q p J i A)
    (h : P.Helper p J j v) (hv : v ∈ P.pay) :
    ∃ Q z, P.Frame Q b p J j ∧ P.Turn Q j v z := by
  obtain ⟨z,hz,a⟩ := cnt_pos.mp (show 0 < cnt G v (P.A j) by rw [h.2.2.1]; decide)
  have d : P.Direct P p J j v := by
    intro e k hk
    obtain ⟨x,hx,r,ne⟩ := h.2.2.2 e k hk
    exact ⟨x,hx,o.mark hk hx r,r,ne⟩
  obtain ⟨Q,r,t⟩ := (o.initial h).turn o.toCourt h.1 d hv (o.expose hv)
    h.2.1 hz ⟨a,cnt_one h.2.2.1 hz a⟩
  exact ⟨Q,z,r,t⟩

end

end Box

end KX


-- After leaving a rigid component, a deficient vertex keeps the surviving piece out of future rigid components.
open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {B U W K L Y : Finset V} {u v z y x : V}

structure Scar (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (B Y W : Finset V) (v z : V) (U : Finset V) : Prop where
  initial : U ⊆ B.erase v
  now : U ⊆ W
  sealedPart : Sealed G (B.erase v) U
  damaged : ∀ x ∈ W, x ≠ z → x ∉ U →
    ∃ L ⊆ W, x ∈ L ∧ Joined G L ∧ ∃ r ∈ L, r ∈ Y ∧ cnt G r W < q

lemma damaged_out (h : Rigid G q K) (sub : K ⊆ W) (hm : ∀ x ∈ W, cnt G x W ≤ q)
    (hs : L ⊆ W) (hj : Joined G L) (hx : x ∈ L) (lo : cnt G x W < q) : Disjoint L K := by
  apply Finset.disjoint_left.mpr
  intro a ha hak
  have hh := hj.contain (h.sat sub hm) hs ha hak hx
  exact lo.not_ge ((h.regular _ hh).ge.trans (cnt_mono sub))

lemma Scar.fresh (r : Scar G q B Y W v z U) (h : Rigid G q K) (sub : K ⊆ W)
    (hm : ∀ x ∈ W, cnt G x W ≤ q) (hx : x ∈ K) (ne : x ≠ z) : x ∈ U := by
  by_contra hn
  obtain ⟨L,hs,hl,hj,y,hy,_,lo⟩ := r.damaged x (sub hx) ne hn
  exact Finset.disjoint_left.mp (damaged_out h sub hm hs hj hy lo) hl hx

lemma Scar.inserted (r : Scar G q B Y W v z U) (h : Rigid G q K) (sub : K ⊆ W)
    (hm : ∀ x ∈ W, cnt G x W ≤ q) (f : V → Fin q) (p : Proper G q B f) : z ∈ K := by
  by_contra hn
  have hk : K ⊆ B := by
    intro x hx
    exact (mem_erase.mp (r.initial (r.fresh h sub hm hx (fun e => hn (e ▸ hx))))).2
  obtain ⟨a,ha,b,hb,e,he⟩ := h.chrom f
  exact p _ (hk ha) _ (hk hb) e he

lemma Scar.sealed (r : Scar G q B Y W v z U) (h : Rigid G q K) (sub : K ⊆ W)
    (hm : ∀ x ∈ W, cnt G x W ≤ q) (nz : z ∉ B) :
    Sealed G (B.erase v) (K.erase z) := by
  intro x hx y hy a
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  have fx := r.fresh h sub hm hx ne
  have fy := r.sealedPart x fx y hy a
  exact mem_erase.mpr ⟨by rintro rfl; exact nz (mem_erase.mp hy).2,h.sat sub hm x hx y (r.now fy) a⟩

lemma Scar.next (r : Scar G q B Y W v z U) (h : Rigid G q K) (sub : K ⊆ W)
    (hm : ∀ x ∈ W, cnt G x W ≤ q) (iy : Ind G Y) (hz : z ∈ Y) (hy : y ∈ Y)
    (nz : z ∉ B) (iz : z ∈ K) (hu : u ∈ K) (a : G.Adj u z) :
    Scar G q B Y (insert y (W.erase u)) v y (U \ K) := by
  have cl := r.sealed h sub hm nz
  have low (x) (hx : x ∈ Y) : cnt G x (insert y (W.erase u)) ≤ cnt G x W := by
    unfold cnt
    rw [filter_insert,if_neg (iy x hx y hy)]
    exact card_le_card (filter_subset_filter _ (erase_subset _ _))
  refine ⟨sdiff_subset.trans r.initial,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx,hne⟩ := mem_sdiff.mp hx
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hne (e.symm ▸ hu),r.now hx⟩)
  · intro x hx w hw adj
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    have hh := r.sealedPart _ hx _ hw adj
    refine mem_sdiff.mpr ⟨hh,fun hwk => ?_⟩
    have ne : w ≠ z := by intro e; exact nz (e ▸ (mem_erase.mp hw).2)
    exact no (mem_erase.mp (cl w (mem_erase.mpr ⟨ne,hwk⟩) x (r.initial hx) adj.symm)).2
  intro x hx ne hn
  obtain ⟨xu,xw⟩ := mem_erase.mp ((mem_insert.mp hx).resolve_left ne)
  by_cases xk : x ∈ K
  · refine ⟨K.erase u,(erase_subset_erase _ sub).trans (subset_insert _ _),
      mem_erase.mpr ⟨xu,xk⟩,h.survive u hu,z,mem_erase.mpr ⟨a.ne.symm,iz⟩,hz,?_⟩
    have bound := hm z (sub iz)
    unfold cnt
    rw [filter_insert,if_neg (iy z hz y hy)]
    by_contra! hn
    exact notMem_erase _ _ (cnt_sat (erase_subset u W) (bound.trans hn) (sub hu) a.symm)
  have nf : x ∉ U := fun g => hn (mem_sdiff.mpr ⟨g,xk⟩)
  obtain ⟨L,hs,hl,hj,d,hd,hdy,lo⟩ := r.damaged x xw (fun e => xk (e.symm ▸ iz)) nf
  have dis := damaged_out h sub hm hs hj hd lo
  exact ⟨L,fun w hw => mem_insert_of_mem (mem_erase.mpr
    ⟨fun e => Finset.disjoint_left.mp dis hw (e.symm ▸ hu),hs hw⟩),
    hl,hj,d,hd,hdy,(low d hdy).trans_lt lo⟩

end

end KX


-- Recover the initial payer and the first branch from a terminal directed edge.
open Finset SimpleGraph
namespace KX
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B X Y W : Finset V} {v u z y w x t : V}

def Link (G : SimpleGraph V) [DecidableRel G.Adj] (B X Y : Finset V)
    (u z x y : V) : Prop :=
  z ∈ Y ∧ G.Adj x z ∧ z ≠ y ∧ (∀ r ∈ Y, G.Adj x r → r = z ∨ r = y) ∧
  ∃ W ⊆ B.filter (fun b => cnt G b X = 1), x ∈ W ∧ Joined G W ∧
    Sealed G (B.filter (fun b => cnt G b X = 1)) W ∧
    u ∈ B ∧ G.Adj u z ∧ u ∉ W ∧ ∀ a ∈ B, G.Adj a z → a ≠ u → a ∈ W

end

section
variable {V : Type}  {G : SimpleGraph V} [DecidableRel G.Adj]
    {B X Y W : Finset V} {v u z y w x t : V}

lemma Link.one (h : Link G B X Y u z x y) : cnt G x X = 1 := by
  obtain ⟨_,_,_,_,W,sub,hx,_⟩ := h
  exact (mem_filter.mp (sub hx)).2

lemma Link.unique {a b : V} (h : Link G B X Y u z x y) (h' : Link G B X Y a b x y) :
    u = a ∧ z = b := by
  obtain ⟨hz,ad,ne,_,W,sub,hx,hj,_,hu,e,_,hit⟩ := h
  obtain ⟨_,_,_,only,L,_,hl,_,cl,ha,ab,hn,_⟩ := h'
  have eq := (only _ hz ad).resolve_right ne
  subst b
  exact ⟨by_contra fun no => hn (hj.contain cl sub hx hl (hit _ ha ab (Ne.symm no))),rfl⟩

-- The second vertex tag records the choice of first continuation, or the root at a first stop.
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B X Y W : Finset V} {v u z y w x t : V}

inductive Trail (G : SimpleGraph V) [DecidableRel G.Adj] (B X Y : Finset V) :
    V → V → V → V → Prop
  | first {v z : V} (h : 2 ≤ cnt G v X) : Trail G B X Y v v v z
  | next {v t u z x y : V} (h : Trail G B X Y v t u z) (l : Link G B X Y u z x y) :
      Trail G B X Y v (if u = v then x else t) x y

lemma Trail.unique {v' t' : V} (h : Trail G B X Y v t u z) (h' : Trail G B X Y v' t' u z) :
    v = v' ∧ t = t' := by
  induction h generalizing v' t' with
  | first h =>
    cases h' with
    | first => exact ⟨rfl,rfl⟩
    | next _ l => have := l.one; omega
  | next h l ih =>
    cases h' with
    | first h => have := l.one; omega
    | next g l' =>
      obtain ⟨e,rfl⟩ := l.unique l'
      subst e
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

end

end KX


-- The run invariant after exchanging an original payer for a vertex of the helper class.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}
variable {t y a : V} {U K : Finset V}

structure Flight (P Q : Box G R T) (b : I → ℕ) (q : ℕ) (p : I) (J : Finset I) (i j : I)
    (v t u z : V) (U : Finset V) : Prop extends P.Frame Q b p J j where
  helper : P.Helper p J j v
  root : P.Root q i v
  trail : Trail G P.pay (P.A i) (P.A j) v t u z
  scar : Scar G q P.pay (P.A j) Q.pay v z U
  fromB : u ∈ P.pay
  fromH : z ∈ P.A j
  edge : G.Adj u z
  arrived : u ∈ Q.A j
  initial : v ∈ Q.A j
  hole : Q.FreeAt z
  locked : ∀ k ∈ P.acc, k ≠ j → ¬P.Ready k z
  union : Q.pay ∪ Q.A j = P.pay ∪ P.A j
  fresh : ∀ x ∈ P.A j, x ∈ Q.A j → ∀ w ∈ P.pay, G.Adj w x → w ∈ Q.pay
  last : ∀ w ∈ P.pay, G.Adj w z → w ≠ u → w ∈ Q.pay
  thin : ∀ x ∈ Q.pay, x ∉ P.pay → x ≠ z → cnt G x (P.A i) = 1
  spend : ∀ x ∈ P.pay, x ∉ Q.pay → x ≠ v → cnt G x (P.A i) = 1
  first : u = v → Lone G (P.A j) v z

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}
variable {t y a : V} {U K : Finset V}

lemma Turn.union (h : P.Turn Q j u z) :
    Q.pay ∪ Q.A j = P.pay ∪ P.A j := by
  ext x
  have hb : x = u → x ∈ P.pay := by rintro rfl; exact h.before
  have hz : x = z → x ∈ P.A j := by rintro rfl; exact h.site
  rw [h.pay,h.here]
  simp only [mem_union,mem_insert,mem_erase]
  tauto

end

namespace Flight
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j : I} {J : Finset I} {v x : V}
variable {A : Finset V} {k : I} {u z : V} {L : Box G R T}
variable {t y a : V} {U K : Finset V}

lemma in_old (r : P.Flight Q b q p J i j v t u z U) (hx : x ∈ Q.pay) (hn : x ∉ P.pay) :
    x ∈ P.A j := by
  have hh : x ∈ Q.pay ∪ Q.A j := mem_union_left _ hx
  rw [r.union] at hh
  exact (mem_union.mp hh).resolve_left hn

lemma side (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A) : j ≠ i := by
  intro e
  subst j
  have := r.helper.2.2.1
  have := o.double r.root
  omega

lemma target_eq (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A) : Q.A i = P.A i :=
  r.fixed i (o.sub o.target) (r.side o).symm

lemma deg (r : P.Flight Q b q p J i j v t u z U) (w : P.Court b D s m q p J) : ∀ x ∈ Q.pay, cnt G x Q.pay ≤ q :=
  r.worst.deg w.req (by rw [r.acc]; exact w.eq)

lemma not_now (r : P.Flight Q b q p J i j v t u z U) (w : P.Court b D s m q p J) (hx : x ∈ Q.A j) : x ∉ Q.pay :=
  fun h => mem_pay.mp h j (r.acc.symm ▸ w.all r.helper.1) hx

lemma not_old (r : P.Flight Q b q p J i j v t u z U) (w : P.Court b D s m q p J) (hx : x ∈ P.A j) : x ∉ P.pay :=
  fun h => mem_pay.mp h j (w.all r.helper.1) hx

end

end Flight

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}

structure Coil (P Q : Box G R T) (b : I → ℕ) (D s m q : ℕ) (p : I) (J : Finset I)
    (i j : I) (v t u z : V) (U A K : Finset V) : Prop
    extends P.Flight Q b q p J i j v t u z U where
  opt : P.Optimal b D s m q p J i A
  sub : K ⊆ Q.pay
  hard : Rigid G q K

end

namespace Coil
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}

lemma current (r : P.Coil Q b D s m q p J i j v t u z U A K) : z ∈ K := by
  obtain ⟨f,hf⟩ := r.opt.proper
  exact r.scar.inserted r.hard r.sub (r.deg r.opt.toCourt) f hf

lemma freshPiece (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K.erase z) : x ∈ U :=
  r.scar.fresh r.hard r.sub (r.deg r.opt.toCourt) (mem_erase.mp hx).2 (mem_erase.mp hx).1

lemma orig (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K.erase z) : x ∈ P.pay :=
  (mem_erase.mp (r.scar.initial (r.freshPiece hx))).2

lemma one (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) : x ∉ T ∧ ∀ k ∈ Q.acc, cnt G x (Q.A k) = 1 :=
  r.worst.rigid r.opt.req (by rw [r.acc]; exact r.opt.eq) r.hard r.sub hx

lemma same_one (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) (hk : k ∈ P.acc) (ne : k ≠ j) : cnt G x (P.A k) = 1 := by
  rw [← r.fixed k hk ne]
  exact (r.one hx).2 k (r.acc.symm ▸ hk)

lemma target_one (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) : cnt G x (P.A i) = 1 :=
  r.same_one hx (r.opt.sub r.opt.target) (r.side r.opt).symm

lemma sealedPiece (r : P.Coil Q b D s m q p J i j v t u z U A K) : Sealed G (P.pay.erase v) (K.erase z) :=
  r.scar.sealed r.hard r.sub (r.deg r.opt.toCourt) (r.not_old r.opt.toCourt r.fromH)

lemma joinedPiece (r : P.Coil Q b D s m q p J i j v t u z U A K) : Joined G (K.erase z) := r.hard.survive z r.current

lemma last_piece (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ P.pay) (a : G.Adj x z) (ne : x ≠ u) : x ∈ K.erase z := by
  have nz : x ≠ z := a.ne
  exact mem_erase.mpr ⟨nz,r.hard.sat r.sub (r.deg r.opt.toCourt) z r.current x
    (r.last _ hx a ne) a.symm⟩

lemma link (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) (ax : G.Adj x z) (hy : y ∈ Q.A j) (ay : G.Adj x y) :
    Link G P.pay (P.A i) (P.A j) u z x y := by
  have ne : z ≠ y := by rintro rfl; exact r.hole _ hy
  have one := (r.one hx).2 j (r.acc.symm ▸ r.opt.all r.helper.1)
  refine ⟨r.fromH,ax,ne,?_,K.erase z,?_,mem_erase.mpr ⟨ax.ne,hx⟩,
    r.joinedPiece,?_,r.fromB,r.edge,?_,fun _ => r.last_piece⟩
  · intro w hw a
    by_cases e : w = z
    · exact .inl e
    have h : w ∈ Q.pay ∪ Q.A j := by rw [r.union]; exact mem_union_right _ hw
    rcases mem_union.mp h with h|h
    · have g := r.hard.sat r.sub (r.deg r.opt.toCourt) _ hx _ h a
      exact (r.not_old r.opt.toCourt hw (r.orig (mem_erase.mpr ⟨e,g⟩))).elim
    exact .inr (cnt_one one hy ay _ h a)
  · intro w hw
    exact mem_filter.mpr ⟨r.orig hw,r.target_one (mem_erase.mp hw).2⟩
  · intro a ha w hw e
    obtain ⟨hb,h₁⟩ := mem_filter.mp hw
    have ne' : w ≠ v := by
      intro he
      subst w
      have := r.opt.double r.root
      omega
    exact r.sealedPiece _ ha _ (mem_erase.mpr ⟨ne',hb⟩) e
  exact fun h => r.not_now r.opt.toCourt r.arrived (r.sub (mem_erase.mp h).2)

lemma contact_old (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) (ax : G.Adj x z) (miss : ¬G.Adj x v)
    (hy : y ∈ Q.A j) (ay : G.Adj x y) : y ∈ P.A j := by
  have h : y ∈ P.pay ∪ P.A j := by rw [← r.union]; exact mem_union_right _ hy
  refine (mem_union.mp h).resolve_left ?_
  intro hb
  have ne : y ≠ v := by rintro rfl; contradiction
  have hk := r.sealedPiece _ (mem_erase.mpr ⟨ax.ne,hx⟩) y (mem_erase.mpr ⟨ne,hb⟩) ay
  exact r.not_now r.opt.toCourt hy (r.sub (mem_erase.mp hk).2)

lemma options (r : P.Coil Q b D s m q p J i j v t u z U A K) : (K.filter (G.Adj z)).card = q := r.hard.regular _ r.current

lemma many (r : P.Coil Q b D s m q p J i j v t u z U A K) : q ≤ (K.filter (fun x => G.Adj z x ∧ ¬G.Adj v x)).card + cnt G v P.pay := by
  have sub : K.filter (G.Adj z) ⊆ K.filter (fun x => G.Adj z x ∧ ¬G.Adj v x) ∪
      P.pay.filter (G.Adj v) := by
    intro x hx
    obtain ⟨hx,a⟩ := mem_filter.mp hx
    by_cases e : G.Adj v x
    · exact mem_union_right _ (mem_filter.mpr ⟨r.orig (mem_erase.mpr ⟨a.ne.symm,hx⟩),e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,a,e⟩)
  exact r.options.ge.trans ((card_le_card sub).trans (card_union_le _ _))

end

end Coil

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

abbrev branch (v t u x : V) := if u = v then x else t

end

namespace Coil
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma mark_safe (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K.erase z) (hk : k ∈ P.acc) (ne : k ≠ j)
    (hw : P.Witness k y) : ¬G.Adj x y := by
  intro adj
  have hh := (mem_erase.mp hx).2
  have lone : Lone G (P.A k) x y :=
    ⟨adj,cnt_one (r.same_one hh hk ne) hw.1 adj⟩
  exact r.opt.solo_fixed hk (r.orig hx) (fun _ => (r.one hh).1) lone hw

lemma direct_next (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K.erase z) : P.Direct Q p J j x := by
  intro e k hk
  obtain ⟨a,ha,hw,ready⟩ := r.direct e k hk
  have ne : k ≠ j := by rintro rfl; exact r.opt.out (e ▸ hk)
  exact ⟨a,ha,hw,ready,r.mark_safe hx (r.opt.sub hk) ne hw⟩

lemma extend (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) (ax : G.Adj x z) (miss : ¬G.Adj x v)
    (fr : P.Frame L b p J j) (step : Q.Turn L j x y) :
    P.Flight L b q p J i j v (branch v t u x) x y (U \ K) := by
  have h := r.opt.toCourt
  have xB := r.orig (mem_erase.mpr ⟨ax.ne,hx⟩)
  have yH := r.contact_old hx ax miss step.site step.lone.1
  have yB := r.not_old h yH
  have xv : x ≠ v := by
    intro e
    subst x
    exact r.not_now h r.initial (r.sub hx)
  have sc : Scar G q P.pay (P.A j) L.pay v y (U \ K) := by
    rw [step.pay]
    exact r.scar.next r.hard r.sub (r.deg h) (fun _ h₁ _ h₂ => P.ind h₁ h₂)
      r.fromH yH (r.not_old h r.fromH) r.current hx ax
  have keep (a) (ha : a ∈ Q.pay) (ne : a ≠ x) : a ∈ L.pay := by
    rw [step.pay]; exact mem_insert_of_mem (mem_erase.mpr ⟨ne,ha⟩)
  refine ⟨fr,r.helper,r.root,.next r.trail (r.link hx ax step.site step.lone.1),sc,
    xB,yH,step.lone.1,?_,?_,step.vacant,?_,step.union.trans r.union,?_,?_,?_,?_,?_⟩
  · rw [step.here]; exact mem_insert_self _ _
  · rw [step.here]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => yB (e ▸ r.root.1),r.initial⟩)
  · intro k hk ne
    have := step.locked k (r.acc.symm ▸ hk) ne
    unfold Ready at this
    rwa [r.fixed k hk ne] at this
  · intro a ha he w hw adj
    rw [step.here] at he
    obtain ⟨ne,hq⟩ := mem_erase.mp ((mem_insert.mp he).resolve_left
      (fun e => r.not_old h ha (e.symm ▸ xB)))
    exact keep w (r.fresh a ha hq w hw adj) (by rintro rfl; exact ne (step.lone.2 _ hq adj))
  · exact fun w hw a ne => keep _ (r.fresh _ yH step.site w hw a) ne
  · intro w hw hn ne
    rw [step.pay] at hw
    have hq := (mem_erase.mp ((mem_insert.mp hw).resolve_left ne)).2
    by_cases e : w = z
    · subst w; exact r.target_one r.current
    exact r.thin w hq hn e
  · intro w hw hnot ne
    by_cases e : w = x
    · subst w; exact r.target_one hx
    exact r.spend w hw (fun hq => hnot (keep _ hq e)) ne
  exact fun e => (xv e).elim

lemma smaller (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) (ax : G.Adj x z) : (U \ K).card < U.card :=
  card_lt_card ⟨sdiff_subset,fun h => (mem_sdiff.mp
    (h (r.freshPiece (mem_erase.mpr ⟨ax.ne,hx⟩)))).2 hx⟩

end

end Coil

end Box

end KX


-- Ordinary and exceptional stops, and the uniqueness needed to bound their multiplicities.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma Optimal.condition (o : P.Optimal b D s m q p J i A)
    (r : P.Flight Q b q p J i j v t u z U)
    (hf : ¬∃ K ⊆ Q.pay, Rigid G q K) : Q.Court b D s m q p J := by
  have clean := clean_induced (r.deg o.toCourt) (fun K h g => hf ⟨K,h,g⟩)
  have eq : q + Q.acc.card = D := by rw [r.acc]; exact o.eq
  exact r.toFrame.court o.toCourt r.helper.1 (r.worst.aux o.req eq o.lower o.good clean)

structure Win (P : Box G R T) (b : I → ℕ) (D s m q : ℕ) (p : I) (J : Finset I)
    (i j : I) (A : Finset V) (v t u z : V) : Prop where
  ok : loss G q P.pay (P.A i) v ≤ gain G q P.pay A z
  end_at : ∃ (Q : Box G R T) (U : Finset V), P.Flight Q b q p J i j v t u z U ∧
    ((2 ≤ cnt G z (P.A i) ∧ cnt G z P.pay ≤ q) ∨
      ∃ K, P.Coil Q b D s m q p J i j v t u z U A K ∧
        ∀ a ∈ K.erase z, ∃ x ∈ K.erase z, G.Adj a x ∧ G.Adj x z)

end

namespace Win
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {v' t' u' : V}

lemma flight (w : P.Win b D s m q p J i j A v t u z) : ∃ Q U, P.Flight Q b q p J i j v t u z U := by
  obtain ⟨Q,U,h,_⟩ := w.end_at
  exact ⟨Q,U,h⟩

lemma unique (w : P.Win b D s m q p J i j A v t u z) (w' : P.Win b D s m q p J i j A v' t' u z) : v = v' ∧ t = t' := by
  obtain ⟨Q,U,h⟩ := w.flight
  obtain ⟨L,W,h'⟩ := w'.flight
  exact h.trail.unique h'.trail

lemma exclusive (w : P.Win b D s m q p J i j A v t u z) (low : cnt G z (P.A i) ≤ 1) (w' : P.Win b D s m q p J i j A v' t' u' z) :
    u' = u := by
  obtain ⟨Q,U,r,h⟩ := w.end_at
  obtain ⟨L,W,r',h'⟩ := w'.end_at
  obtain ⟨K,a,pair⟩ := h.resolve_left (fun h => by have := h.1; omega)
  obtain ⟨K',a',_⟩ := h'.resolve_left (fun h => by have := h.1; omega)
  by_contra ne
  have hu' := a.last_piece r'.fromB r'.edge ne
  obtain ⟨x,hx,e,ex⟩ := pair u' hu'
  have hx' := a'.last_piece (a.orig hx) ex e.ne.symm
  have hn : u' ≠ v' := by
    intro eq
    have hi := a.target_one (mem_erase.mp hu').2
    have := a'.opt.double r'.root
    rw [eq] at hi
    omega
  have hh := a'.sealedPiece _ hx' _ (mem_erase.mpr ⟨hn,r'.fromB⟩) e.symm
  exact r'.not_now a'.opt.toCourt r'.arrived (a'.sub (mem_erase.mp hh).2)

lemma isolated (w : P.Win b D s m q p J i j A v t u z) (o : P.Optimal b D s m q p J i A) (e : u = v) (iso : cnt G v P.pay = 0)
    (w' : P.Win b D s m q p J i j A v' t' u' z) : u' = v := by
  subst u
  obtain ⟨Q,U,r⟩ := w.flight
  obtain ⟨L,W,r'⟩ := w'.flight
  by_contra ne
  have hv := r'.last v r.root.1 r.edge (Ne.symm ne)
  obtain ⟨x,hx,adj⟩ := r'.worst.contact hv
    (r'.acc.symm ▸ o.all r'.helper.1) r.helper.2.1
  have hh : x ∈ P.pay ∪ P.A j := by rw [← r'.union]; exact mem_union_right _ hx
  rcases mem_union.mp hh with h|h
  · have hp := cnt_pos.mpr (show ∃ x ∈ P.pay, G.Adj v x from ⟨x,h,adj⟩)
    omega
  exact r'.hole j ((r.first rfl).2 _ h adj ▸ hx)

end

end Win

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

/-- Each winning departure contributes a slot. An isolated first stop uses two. -/
noncomputable def slots (P : Box G R T) (b : I → ℕ) (D s m q : ℕ) (p : I) (J : Finset I)
    (i : I) (A : Finset V) (v z : V) : Finset V := by
  classical
  exact univ.filter (fun a => ∃ j t u, P.Win b D s m q p J i j A v t u z ∧
    (a = u ∨ (a = z ∧ u = v ∧ cnt G v P.pay = 0)))

lemma Win.slot (w : P.Win b D s m q p J i j A v t u z) : u ∈ (P.slots b D s m q p J i A) v z := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,j,t,u,w,.inl rfl⟩

lemma slot_of (hz : z ∈ P.A j) (hx : x ∈ (P.slots b D s m q p J i A) v z) :
    ∃ t u, P.Win b D s m q p J i j A v t u z ∧
    (x = u ∨ (x = z ∧ u = v ∧ cnt G v P.pay = 0)) := by
  classical
  obtain ⟨_,k,t,u,w,h⟩ := mem_filter.mp hx
  obtain ⟨Q,U,r⟩ := w.flight
  obtain rfl := P.uniq r.fromH hz
  exact ⟨t,u,w,h⟩

end

namespace Optimal
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma cap (o : P.Optimal b D s m q p J i A) (hz : z ∈ P.A j) : (∑ v ∈ P.pay, ((P.slots b D s m q p J i A) v z).card) ≤ q := by
  classical
  have dis : Set.PairwiseDisjoint (P.pay : Set V) (fun v => (P.slots b D s m q p J i A) v z) := by
    intro a _ b' _ ne
    apply Finset.disjoint_left.mpr
    intro x ha hb
    obtain ⟨t,u,w,h⟩ := slot_of hz ha
    obtain ⟨t',u',w',h'⟩ := slot_of hz hb
    obtain ⟨Q,U,r⟩ := w.flight
    obtain ⟨L,W,r'⟩ := w'.flight
    rcases h with rfl|⟨rfl,rfl,hi⟩ <;> rcases h' with h'|⟨h',e',_⟩
    · subst u'; exact ne (w.unique w').1
    · exact r.not_old o.toCourt (h'.symm ▸ hz) r.fromB
    · exact r'.not_old o.toCourt (h' ▸ hz) r'.fromB
    ·
      exact ne ((w.isolated o rfl hi w').symm.trans e')
  rw [← card_biUnion dis]
  by_cases he : ∃ v t, P.Win b D s m q p J i j A v t v z ∧ cnt G v P.pay = 0
  · obtain ⟨v,t,w,iso⟩ := he
    have sub : P.pay.biUnion (fun a => (P.slots b D s m q p J i A) a z) ⊆ {v,z} := by
      intro x hx
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
      obtain ⟨t',u',w',h⟩ := slot_of hz ha
      rcases h with rfl|⟨rfl,_⟩
      · rw [w.isolated o rfl iso w']; simp
      · simp
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simpa using o.lower))
  have data (x) (hx : x ∈ P.pay.biUnion (fun a => (P.slots b D s m q p J i A) a z)) :
      ∃ a t, P.Win b D s m q p J i j A a t x z := by
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    obtain ⟨t',u',w',h⟩ := slot_of hz ha
    rcases h with rfl|⟨_,rfl,iso⟩
    · exact ⟨a,t',w'⟩
    exact (he ⟨_,_,w',iso⟩).elim
  by_cases small : cnt G z P.pay ≤ q
  · apply le_trans _ small
    apply card_le_card
    intro x hx
    obtain ⟨a,t',w⟩ := data x hx
    obtain ⟨Q,U,r⟩ := w.flight
    exact mem_filter.mpr ⟨r.fromB,r.edge.symm⟩
  apply le_trans _ (show 1 ≤ q by have := o.lower; omega)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a,t',w⟩ := data x hx
  obtain ⟨a',t'',w'⟩ := data y hy
  obtain ⟨Q,U,r,h⟩ := w.end_at
  obtain ⟨K,c,_⟩ := h.resolve_left (fun h => small h.2)
  exact (w.exclusive (c.target_one c.current).le w').symm

end

end Optimal

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

def Delivery (P : Box G R T) (b : I → ℕ) (D s m q : ℕ) (p : I) (J : Finset I)
    (i j : I) (A : Finset V) (v : V) : Prop :=
  ∃ t u z, P.Win b D s m q p J i j A v t u z ∧
    (cnt G v P.pay = 0 → u ≠ v → ∃ t' u' z', P.Win b D s m q p J i j A v t' u' z' ∧ t ≠ t')

lemma Optimal.enough (_o : P.Optimal b D s m q p J i A)
    (d : P.Delivery b D s m q p J i j A v) :
    P.need v ≤ ∑ z ∈ P.A j, ((P.slots b D s m q p J i A) v z).card := by
  classical
  obtain ⟨t,u,z,w,h⟩ := d
  obtain ⟨Q,U,r⟩ := w.flight
  have aux : ((P.slots b D s m q p J i A) v z).card ≤ ∑ x ∈ P.A j, ((P.slots b D s m q p J i A) v x).card :=
    single_le_sum (f := fun x => ((P.slots b D s m q p J i A) v x).card) (fun _ _ => Nat.zero_le _) r.fromH
  unfold need
  split
  next iso =>
    by_cases e : u = v
    · have hz : z ∈ (P.slots b D s m q p J i A) v z := mem_filter.mpr ⟨mem_univ _,j,t,u,w,.inr ⟨rfl,e,iso⟩⟩
      exact le_trans (show 1 < ((P.slots b D s m q p J i A) v z).card from one_lt_card.mpr
        ⟨u,w.slot,z,hz,r.edge.ne⟩) aux
    obtain ⟨t',u',z',w',ne⟩ := h iso e
    by_cases ez : z' = z
    · subst z'
      have hu : u ≠ u' := by
        rintro rfl
        exact ne (w.unique w').2
      exact le_trans (show 1 < ((P.slots b D s m q p J i A) v z).card from one_lt_card.mpr
        ⟨u,w.slot,u',w'.slot,hu⟩) aux
    obtain ⟨L,W,r'⟩ := w'.flight
    have sub : ({z',z} : Finset V) ⊆ P.A j := by simp [insert_subset_iff,r'.fromH,r.fromH]
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [sum_insert (by simpa using ez),sum_singleton]
    exact Nat.add_le_add (card_pos.mpr ⟨_,w'.slot⟩) (card_pos.mpr ⟨_,w.slot⟩)
  next => exact le_trans (card_pos.mpr ⟨_,w.slot⟩) aux

lemma Optimal.settle (o : P.Optimal b D s m q p J i A)
    (h : ∀ v, P.Root q i v → ∀ j, P.Helper p J j v → P.Delivery b D s m q p J i j A v) :
    False := by
  classical
  refine o.no_bills (fun v z => ((P.slots b D s m q p J i A) v z).card) (fun v hv j hj => o.enough (h v hv j hj))
    (fun _ _ _ hz => o.cap hz) ?_
  intro v _ z hz
  obtain ⟨_,ha⟩ := card_pos.mp hz
  obtain ⟨_,_,_,_,w,_⟩ := mem_filter.mp ha
  exact w.ok

end

end Box

end KX


-- Compare a final potential with its original minimum. Only high final degrees need a local estimate.
open Finset SimpleGraph
namespace KX
lemma toll (q n m : ℕ) (a b : Prop) [Decidable a] [Decidable b]
    (h : level q < m → m + (if a then 1 else 0) ≤ n + (if b then 1 else 0)) :
    worth q m + (if a then fall q n else 0) ≤ worth q n + (if b then fall q (n+1) else 0) := by
  by_cases lo : m ≤ level q
  · rw [worth_zero lo]
    have := worth_low q n
    split <;> omega
  specialize h (by omega)
  by_cases ha : a <;> by_cases hb : b <;> simp only [ha,hb,ite_true,ite_false] at h ⊢
  · have := worth_le q (show m ≤ n by omega)
    unfold fall
    omega
  · have := worth_le q (show m ≤ n-1 by omega)
    have e : worth q n = worth q (n-1) + fall q n := by
      simpa only [show n-1+1 = n by omega] using worth_next q (n-1)
    omega
  · rw [← worth_next]
    exact worth_le q h
  exact worth_le q h

namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma Optimal.balance (o : P.Optimal b D s m q p J i A) (w : Q.Court b D s m q p J)
    {F : Finset V} (sub : F ⊆ P.A i) (hv : v ∉ Q.pay)
    (bound : Q.cost q i ≤ ∑ x ∈ P.A i, worth q (cnt G x Q.pay))
    (debit : ∀ x ∈ P.A i, level q < cnt G x Q.pay →
      cnt G x (insert v Q.pay) ≤ cnt G x P.pay + (if x ∈ F ∧ G.Adj z x then 1 else 0)) :
    loss G q P.pay (P.A i) v ≤ gain G q P.pay F z := by
  classical
  have h := (o.mincost Q w).trans bound
  unfold cost at h
  unfold loss gain bill
  have e : F = (P.A i).filter (· ∈ F) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨sub hx,hx⟩,fun hx => hx.2⟩
  rw [e]
  rw [sum_filter]
  apply Nat.le_of_add_le_add_left (a := P.cost q i)
  apply le_trans (Nat.add_le_add_right h _)
  unfold cost
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hh := toll q (cnt G x P.pay) (cnt G x Q.pay) (G.Adj v x) (x ∈ F ∧ G.Adj z x)
    (by intro g; simpa only [cnt_insert x v hv,G.adj_comm x v] using debit x hx g)
  simpa only [ite_and] using hh

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma Optimal.charge (o : P.Optimal b D s m q p J i A) (w : Q.Court b D s m q p J)
    {F : Finset V} (sub : F ⊆ P.A i) (hv : v ∉ Q.pay) (rv : v ∈ P.pay) (hz : z ∉ P.pay)
    (bound : Q.cost q i ≤ ∑ x ∈ P.A i, worth q (cnt G x Q.pay))
    (only : ∀ x ∈ P.A i, level q < cnt G x Q.pay →
      ∀ y ∈ Q.pay, G.Adj y x → y ≠ z → y ∈ P.pay)
    (guard : ∀ x ∈ P.A i, level q < cnt G x Q.pay → G.Adj z x →
      level q ≤ cnt G x P.pay → (∀ y ∈ P.pay, G.Adj y x → y ∈ insert v Q.pay) → x ∈ F) :
    loss G q P.pay (P.A i) v ≤ gain G q P.pay F z := by
  refine o.balance w sub hv bound ?_
  intro x hx h
  have inc : (insert v Q.pay).filter (G.Adj x) ⊆ (insert z P.pay).filter (G.Adj x) := by
    intro y hy
    obtain ⟨hy,a⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_,a⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_insert_of_mem rv
    by_cases e : y = z
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (only x hx h y hy a.symm e)
  have upper : cnt G x (insert v Q.pay) ≤ cnt G x (insert z P.pay) := card_le_card inc
  simp only [cnt_insert x z hz,G.adj_comm x z] at upper
  by_cases g : cnt G x (insert v Q.pay) ≤ cnt G x P.pay
  · exact g.trans (Nat.le_add_right _ _)
  have a : G.Adj z x := by by_contra hn; rw [if_neg hn] at upper; omega
  rw [if_pos a] at upper
  have eq : cnt G x (insert z P.pay) ≤ cnt G x (insert v Q.pay) := by
    rw [cnt_insert x z hz,if_pos a.symm]; omega
  have ge := cnt_mono (G := G) (v := x) (subset_insert v Q.pay)
  have hi := guard x hx h a (by omega) (by
    intro y hy ay
    have hh := eq_of_subset_of_card_le inc eq
    have : y ∈ (insert z P.pay).filter (G.Adj x) :=
      mem_filter.mpr ⟨mem_insert_of_mem hy,ay.symm⟩
    rw [← hh] at this
    exact (mem_filter.mp this).1)
  rwa [if_pos (And.intro hi a)]

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
namespace Flight
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma end_degree (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A) (many : 2 ≤ cnt G z (P.A i)) : cnt G z P.pay ≤ q := by
  have sub : ({i,j} : Finset I) ⊆ P.acc := by
    simp [insert_subset_iff,o.sub o.target,o.all r.helper.1]
  have met := P.meter o.req z {i,j} (by
    intro k hk hn ha
    by_contra h
    rw [cnt_pos] at h
    push Not at h
    exact r.locked _ hk (by rintro rfl; simp at hn) ⟨ha,h⟩)
  rw [inter_eq_left.mpr sub,card_insert_of_notMem (by simpa using (r.side o).symm),
    card_singleton,sum_insert (by simpa using (r.side o).symm),sum_singleton] at met
  have := o.eq
  omega

lemma normal (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A) (w : Q.Court b D s m q p J)
    (replay : q = 2 → ∀ x ∈ P.A i, level q < cnt G x Q.pay → G.Adj z x →
      (∀ y ∈ P.pay, G.Adj y x → y ∈ insert v Q.pay) → x ∈ A) :
    P.Win b D s m q p J i j A v t u z := by
  have bound : Q.cost q i ≤ ∑ x ∈ P.A i, worth q (cnt G x Q.pay) := by
    unfold cost; rw [r.target_eq o]
  have forbid (x) (hx : x ∈ P.A i) (high : level q < cnt G x Q.pay)
      (y) (hy : y ∈ Q.pay) (a : G.Adj y x) : 2 ≤ cnt G y (P.A i) := by
    by_contra! lo
    rw [← r.target_eq o] at hx lo
    have := w.single_cost (w.terminal o.target) hy (fun e => (o.not_root o.target e).elim)
      hx a (by omega)
    have := (level_eq o.lower).1
    omega
  have only (x) (hx : x ∈ P.A i) (high : level q < cnt G x Q.pay)
      (y) (hy : y ∈ Q.pay) (a : G.Adj y x) (ne : y ≠ z) : y ∈ P.pay := by
    by_contra no
    have := r.thin y hy no ne
    have := forbid x hx high y hy a
    omega
  have pay := o.charge (v := v) (z := z) (F := A) w o.large_set.1
    (r.not_now o.toCourt r.initial) r.root.1 (r.not_old o.toCourt r.fromH) bound only (by
      intro x hx h a hd hs
      by_cases e : q = 2
      · exact replay e x hx h a hs
      apply o.contains hx
      simp only [level,if_neg e] at hd
      omega)
  have many : 2 ≤ cnt G z (P.A i) := by
    by_contra low
    have hh := o.charge (v := v) (z := z) (F := ∅) w (empty_subset _)
      (r.not_now o.toCourt r.initial) r.root.1 (r.not_old o.toCourt r.fromH) bound only (by
        intro x hx h a _ _
        exact (low (forbid x hx h z (mem_pay.mpr fun k _ => r.hole k) a)).elim)
    simp only [gain,bill,sum_empty,nonpos_iff_eq_zero] at hh
    exact (Nat.ne_of_gt r.root.2) hh
  exact ⟨pay,Q,U,r,.inl ⟨many,r.end_degree o many⟩⟩

end

end Flight

end Box

end KX


-- Represent deleted payers by their target contacts. At replay each new clique follows from the solo test, independently of earlier added edges.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {H L' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel L'.Adj]
    {C E W S : Finset V} {f g : V → Fin q} {n : ℕ}

structure Cover (P Q : Box G R T) (i : I) (E : Finset V) (z : V) (d : V → V) : Prop where
  lands : ∀ x ∈ P.pay \ E, d x ∈ Q.pay.erase z
  fresh : ∀ x ∈ P.pay \ E, d x ∈ P.pay → d x = x
  inj : Set.InjOn d (P.pay \ E : Finset V)
  same : ∀ x ∈ P.pay \ E, ∀ y ∈ P.A i, G.Adj (d x) y ↔ G.Adj x y

lemma replay_lone (a : Stage G H q f (P.A i) P.pay C U)
    (a' : Stage G L' q g (Q.A i) Q.pay C W) (hx : x ∈ C) (hy : y ∈ U)
    (l : Lone H C y x) (ht : t ∈ Q.pay)
    (same : ∀ u ∈ P.A i, G.Adj t u ↔ G.Adj y u) :
    t ∈ W ∧ Lone L' C t x := by
  have h := ((same _ (a.left hx)).mpr ((a.cross _ hx _ hy).mp l.1.symm).symm).symm
  have e := a'.intact _ hx _ ht h
  refine ⟨e,((a'.cross _ hx _ e).mpr h).symm,?_⟩
  intro u hu adj
  exact l.2 u hu ((a.cross _ hu _ hy).mpr
    ((same _ (a.left hu)).mp ((a'.cross _ hu _ e).mp adj.symm).symm).symm).symm

lemma replay (h : P.Field i q f b D s m) (h' : Q.Field i q g b D s m)
    (eq : Q.A i = P.A i) (ne : i ≠ R) {d : V → V} (c : P.Cover Q i E z d)
    (r : P.Strip i q f H C U n) (sub : E ⊆ U) :
    ∃ (B : SimpleGraph V) (_ : DecidableRel B.Adj) (W : Finset V), Q.Strip i q g B C W n := by
  classical
  induction r with
  | start => rw [← eq]; exact ⟨G,_,_,.start⟩
  | @step H _ C U S J n x _ r a _ _ _ ih =>
    obtain ⟨B,inst,W,r'⟩ := ih (sub.trans sdiff_subset)
    have del : S ⊆ P.pay \ E := by
      intro y hy
      exact mem_sdiff.mpr ⟨(h.stage r).right (a.sub hy), fun ey => (mem_sdiff.mp (sub ey)).2 hy⟩
    have transfer : S.image d ⊆ Q.pins i B C W x := by
      intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      obtain ⟨e,l⟩ := replay_lone (h.stage r) (h'.stage r') a.mem (a.sub hy) (a.lone y hy)
        (mem_erase.mp (c.lands y (del hy))).2 (c.same y (del hy))
      exact mem_pins.mpr ⟨e,fun g => (ne g).elim,l⟩
    have size : (S.image d).card = q :=
      (card_image_of_injOn (c.inj.mono (show (S : Set V) ⊆ ↑(P.pay \ E : Finset V) from del))).trans a.size
    have pos : 0 < (S.image d).card := by rw [size]; have := h.lower; omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨mem,ok,l⟩ := mem_pins.mp (transfer hy)
    have fixed := h'.fixed_center r' mem ok l
    have site : Site B q C W x (S.image d) :=
      ⟨a.mem,h'.center_bound r' a.mem fixed,fun _ hx => (mem_pins.mp (transfer hx)).1,
        size,fun _ ha _ hb => (h'.pin_info r' a.mem).2 _ (transfer ha) _ (transfer hb),
        fun _ hx => (mem_pins.mp (transfer hx)).2.2⟩
    obtain ⟨J',p'⟩ := pick h.lower site.size site.sub (h'.stage r').proper site.cl
      (show W \ S.image d ⊆ W from sdiff_subset)
    exact ⟨_,_,_,r'.step site p' fixed (fun _ _ e => (ne e).elim)⟩

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {E : Finset V}

/-- The residual payer set is fixed throughout one run. -/
def Plan (P : Box G R T) (b : I → ℕ) (D s m q : ℕ) (i : I) (A E : Finset V) : Prop :=
  ∃ (f : V → Fin q) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
    (C : Finset V) (n : ℕ), P.Field i q f b D s m ∧ P.Strip i q f H C E n ∧
      A = P.freeCenters i H C E

lemma Optimal.plan (o : P.Optimal b D s m q p J i A) :
    ∃ E, P.Plan b D s m q i A E := by
  obtain ⟨f,H,inst,C,E,n,h,r,_,e⟩ := o.stage_data
  exact ⟨E,f,H,inst,C,n,h,r,e⟩

lemma Optimal.root_stays (o : P.Optimal b D s m q p J i A) (hv : P.Root q i v)
    {H : SimpleGraph V} [DecidableRel H.Adj] {C : Finset V} {n} {f : V → Fin q}
    (h : P.Field i q f b D s m) (r : P.Strip i q f H C E n) : v ∈ E := by
  obtain ⟨x,hx,a,g⟩ := o.root_high hv
  have hc := (mem_freeCenters.mp (h.no_solo r hx (lt_of_le_of_lt (level_eq o.lower).1 g))).1
  exact (h.stage r).intact _ hc _ hv.1 a.symm

lemma Flight.stop (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A)
    (pl : P.Plan b D s m q i A E)
    (cov : q = 2 → ∃ d, P.Cover Q i E z d) (w : Q.Court b D s m q p J) :
    P.Win b D s m q p J i j A v t u z := by
  apply r.normal o w
  intro two x hx high _ all
  obtain ⟨f,H,inst,C,n,h,strip,rfl⟩ := pl
  obtain ⟨d,c⟩ := cov two
  obtain ⟨g,h'⟩ := w.field (w.terminal o.target)
  obtain ⟨B,dec,W,s'⟩ := replay h h' (r.target_eq o) (o.not_root o.target) c strip (Subset.refl _)
  have high' := h'.no_solo s' ((r.target_eq o).symm ▸ hx) ((level_eq o.lower).1.trans_lt high)
  obtain ⟨hc,no⟩ := mem_freeCenters.mp high'
  refine mem_freeCenters.mpr ⟨hc,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro y hy
  obtain ⟨he,ok,l⟩ := mem_pins.mp hy
  have adj := ((h.stage strip).cross _ hc _ he).mp l.1.symm
  have stay := all y ((h.stage strip).right he) adj.symm
  have stay' : y ∈ Q.pay := by
    rcases mem_insert.mp stay with rfl|m
    · obtain ⟨a,ha,aa,hh⟩ := o.root_high r.root
      obtain ⟨ha',no'⟩ := mem_freeCenters.mp
        (h.no_solo strip ha ((level_eq o.lower).1.trans_lt hh))
      have ex := l.2 a ha' (((h.stage strip).cross _ ha' _ he).mpr aa.symm).symm
      subst a
      have bad := (mem_pins.mpr ⟨he,ok,l⟩ : y ∈ P.pins i H C E x)
      rw [no'] at bad
      simp at bad
    exact m
  obtain ⟨e,g'⟩ := replay_lone (h.stage strip) (h'.stage s') hc he l stay' (fun _ _ => Iff.rfl)
  exact (mem_pins.mpr ⟨e,ok,g'⟩ : y ∈ Q.pins i B C W x) |> fun hy => by rw [no] at hy; simp at hy

end

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type}  [Fintype I]  [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma Route.bypass {S : Finset I} (r : P.Route S k) (sub : S ⊆ P.acc.erase j)
    (keep : ∀ a ∈ P.acc.erase j, ∀ x, P.Witness a x → x ∈ L.A a)
    (ready : ∀ a ∈ P.acc.erase j, ∀ x, P.Witness a x →
      ∀ l ∈ P.acc.erase j, P.Ready l x → L.Ready l x) : L.Route S k := by
  induction r with
  | base h => exact .base h
  | @step S a l h arc r ih =>
    obtain ⟨x,hx,rx⟩ := arc
    have w : P.Witness a x :=
      ⟨hx,l,rx,r.mono (erase_subset_erase _ (sub.trans (erase_subset _ _)))⟩
    have hl := sub (mem_erase.mp r.mem).2
    exact .step h ⟨x,keep a (sub h) x w,ready a (sub h) x w l hl rx⟩
      (ih ((erase_subset _ _).trans sub))

lemma Route.first_kept {S : Finset I} (r : P.Route S j) (sub : S ⊆ P.acc)
    (keep : ∀ x, P.Witness j x → x ∈ L.A j)
    (fixed : ∀ k ∈ S, k ≠ j → L.A k = P.A k) : L.Route S j := by
  cases r with
  | base h => exact .base h
  | @step S a l h arc r =>
    obtain ⟨x,hx,rx⟩ := arc
    have w : P.Witness j x := ⟨hx,l,rx,r.mono (erase_subset_erase _ sub)⟩
    have eq (k) (hk : k ∈ S.erase j) := fixed k (mem_erase.mp hk).2 (mem_erase.mp hk).1
    refine .step h ⟨x,keep x w,?_⟩ (r.same eq)
    unfold Ready
    rw [eq l r.mem]
    exact rx

end

namespace Flight
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma helper_path (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A) (same : L.A j = Q.A j)
    (eq : ∀ k ∈ P.acc, k ≠ j → k ≠ i → L.A k = P.A k) :
    L.Route (P.acc.erase i) j := by
  refine ((o.terminal o.target).2 j (o.all r.helper.1) (r.side o)).first_kept
    (erase_subset _ _) (fun x hx => same.symm ▸ r.retain x hx) ?_
  exact fun _ hk hn => eq _ (mem_erase.mp hk).2 hn (mem_erase.mp hk).1

lemma target_access (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A) (same : L.A j = Q.A j)
    (eq : ∀ k ∈ P.acc, k ≠ j → k ≠ i → L.A k = P.A k)
    (keep : ∀ a ∈ P.acc.erase j, ∀ x, P.Witness a x → x ∈ L.A a)
    (ready : ∀ a ∈ P.acc.erase j, ∀ x, P.Witness a x →
      ∀ l ∈ P.acc.erase j, P.Ready l x → L.Ready l x) : P.acc ⊆ L.acc := by
  have helper := r.helper_path o same eq
  intro k hk
  apply mem_acc.mpr
  by_cases e : k = j
  · subst k; exact helper.mono (subset_univ _)
  rcases mem_insert.mp r.helper.1 with hj|hj
  · by_cases h : k ∈ J
    · obtain ⟨x,_,w,hr⟩ := r.direct hj k h
      apply (helper.mono (subset_univ _)).prepend (mem_univ _)
      refine ⟨x,keep k (mem_erase.mpr ⟨e,hk⟩) x w,?_⟩
      subst j
      unfold Ready; rw [same]; exact hr
    have path := o.route hk (by simp [← hj,e,h])
    exact (path.same (fun a ha => eq a (mem_sdiff.mp ha).1
      (fun h => (mem_sdiff.mp ha).2 (by simp [h,hj]))
      (fun h => (mem_sdiff.mp ha).2 (h.symm ▸ mem_insert_of_mem o.target)))).mono (subset_univ _)
  exact (((o.terminal hj).2 k hk e).bypass (Subset.refl _) keep ready).mono (subset_univ _)

end

end Flight

end Box

end KX


-- If a prescribed pair lies on an active component, exchange one of its vertices into the target class.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c : V}

structure Pivot (Q L : Box G R T) (b : I → ℕ) (p : I) (J : Finset I) (i : I)
    (x c : V) : Prop extends L.Worst b, L.Group p J where
  acc : L.acc = Q.acc
  pay : L.pay = insert c (Q.pay.erase x)
  here : L.A i = insert x ((Q.A i).erase c)

end

namespace Coil
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c : V}

lemma price (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) (hc : c ∈ P.A i) (adj : G.Adj x c) (fixed : ¬P.Witness i c) :
    cnt G c Q.pay ≤ q+1 := by
  have o := r.opt
  have h := Q.budget o.req c {i} (by
    intro k hk ne ok
    by_contra h
    rw [cnt_pos] at h
    push Not at h
    have ne' : k ≠ i := by simpa using ne
    have hk' : k ∈ P.acc := r.acc ▸ hk
    by_cases e : k = j
    · subst k
      obtain ⟨W,sa,free⟩ := r.worst.hard_expose (lt_of_lt_of_le (by decide) o.lower)
        r.hard r.sub (r.deg o.toCourt) hx
      have eq (l) (hl : l ∈ P.acc) := sa.classes l (r.acc.symm ▸ hl)
      have eqi := (eq i (o.sub o.target)).trans (r.target_eq o)
      have route := r.helper_path o (eq j hk')
        (fun l hl hn _ => (eq l hl).trans (r.fixed l hl hn))
      have same : W.acc = P.acc := sa.acc.trans r.acc
      apply sa.worst.solo free (fun _ => (r.one hx).1)
        (show W.Witness i c from ⟨by rwa [eqi],j,
          ⟨ok,by rw [eq j hk']; exact h⟩,by rwa [same]⟩)
      rw [eqi]
      exact cnt_one (r.target_one hx) hc adj
    exact fixed ⟨hc,k,⟨ok,by rwa [r.fixed k hk' e] at h⟩,(o.terminal o.target).2 k hk' ne'⟩)
  rw [card_singleton,r.acc] at h
  have := o.eq
  omega

lemma original_fixed (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K.erase z) (_hc : c ∈ P.A i) (adj : G.Adj x c) :
    ¬P.Witness i c := fun w => r.mark_safe hx (r.opt.sub r.opt.target) (r.side r.opt).symm w adj

lemma change (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K.erase z) (hc : c ∈ P.A i) (adj : G.Adj x c) :
    ∃ L, Q.Pivot L b p J i x c := by
  have o := r.opt
  have xk := (mem_erase.mp hx).2
  have hi := o.sub o.target
  have fixed := r.original_fixed hx hc adj
  obtain ⟨W,sa,free⟩ := r.worst.hard_expose (lt_of_lt_of_le (by decide) o.lower)
    r.hard r.sub (r.deg o.toCourt) xk
  have eq (l) (hl : l ∈ P.acc) := sa.classes l (r.acc.symm ▸ hl)
  have eqi := (eq i hi).trans (r.target_eq o)
  obtain ⟨L,short,sw⟩ := swap sa.worst.short (show c ∈ W.A i by rwa [eqi]) free
    (fun _ => (r.one xk).1) (by rw [eqi]; exact cnt_one (r.target_one xk) hc adj)
  have other (k) (hk : k ∈ P.acc) (ne : k ≠ i) := (sw.other k ne).trans (eq k hk)
  have same (k) (hk : k ∈ P.acc) (nj : k ≠ j) (ni : k ≠ i) :=
    (other k hk ni).trans (r.fixed k hk nj)
  have sub : P.acc ⊆ L.acc := by
    apply r.target_access o (other j (o.all r.helper.1) (r.side o)) same
    · intro a ha y w
      obtain ⟨nj,h⟩ := mem_erase.mp ha
      by_cases e : a = i
      · subst a
        rw [sw.here,eqi]
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => fixed (e ▸ w),w.1⟩)
      rw [same a h nj e]
      exact w.1
    intro a ha y w k hk ready
    obtain ⟨nj,h⟩ := mem_erase.mp hk
    unfold Ready
    by_cases e : k = i
    · subst k
      rw [sw.here,eqi]
      refine ⟨ready.1,?_⟩
      intro y' hy a'
      rcases mem_insert.mp hy with rfl|hy
      · exact r.mark_safe hx (mem_erase.mp ha).2 (mem_erase.mp ha).1 w a'.symm
      exact ready.2 _ (mem_erase.mp hy).2 a'
    rw [same k h nj e]
    exact ready
  obtain ⟨worst,acc⟩ := o.transport short sub
  have aq := acc.symm.trans r.acc.symm
  have g := r.group o.toGroup r.helper.1
  refine ⟨L,worst,?_,aq,?_,?_⟩
  · have out (k) (hk : k ∈ Q.acc \ insert p J) : k ≠ i := fun e =>
      (mem_sdiff.mp hk).2 (e.symm ▸ mem_insert_of_mem o.target)
    have old (k) (hk : k ∈ Q.acc \ insert p J) :=
      other k (r.acc ▸ (mem_sdiff.mp hk).1) (out k hk)
    apply Group.of_routes (aq.symm ▸ g.par) g.ne g.out
      (fun h => g.not_root h rfl) (by rw [aq]; exact g.sub)
    · rw [aq]
      intro k hk
      exact (g.route (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2).same old
    rw [aq]
    intro a ha k hk arc
    obtain ⟨y,hy,ready⟩ := arc
    unfold Ready at ready
    rw [old k hk] at ready
    apply g.no_exit ha hk
    by_cases e : a = i
    · subst a
      rw [sw.here,eq i hi] at hy
      rcases mem_insert.mp hy with rfl|hy
      · apply False.elim
        apply sa.worst.forbid free (sa.acc.symm ▸ (mem_sdiff.mp hk).1)
        unfold Ready
        rw [sa.classes _ (mem_sdiff.mp hk).1]
        exact ready
      exact ⟨y,(mem_erase.mp hy).2,ready⟩
    rw [other a (o.sub ha) e] at hy
    exact ⟨y,hy,ready⟩
  · rw [sw.pay_eq (sa.acc.symm ▸ r.acc.symm ▸ hi) (aq.trans sa.acc.symm),sa.pay]
  rw [sw.here,eq i hi]

end

end Coil

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c a : V}

structure Duo (G : SimpleGraph V) (X K : Finset V) (z x y c : V) : Prop where
  fst : x ∈ K.erase z
  snd : y ∈ K.erase z
  ne : x ≠ y
  site : c ∈ X
  left : G.Adj x c
  right : G.Adj y c

end

section
variable {V I : Type}  [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c a : V}

lemma Duo.flip (h : Duo G A K z x y c) : Duo G A K z y x c :=
  ⟨h.snd,h.fst,h.ne.symm,h.site,h.right,h.left⟩

end

namespace Coil
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c a : V}

lemma pin (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K.erase z) (hc : c ∈ P.A i) (a : G.Adj x c) :
    x ∈ P.pins i G (P.A i) P.pay c :=
  mem_pins.mpr ⟨r.orig hx,fun _ => (r.one (mem_erase.mp hx).2).1,a,
    cnt_one (r.target_one (mem_erase.mp hx).2) hc a⟩

lemma pair_edge (r : P.Coil Q b D s m q p J i j v t u z U A K) (d : Duo G (P.A i) K z x y c) : G.Adj x y := by
  obtain ⟨f,h⟩ := r.opt.field (r.opt.terminal r.opt.target)
  exact (h.pin_info .start d.site).2 x (r.pin d.fst d.site d.left)
    y (r.pin d.snd d.site d.right) d.ne

lemma pair_only (r : P.Coil Q b D s m q p J i j v t u z U A K) (two : q = 2) (d : Duo G (P.A i) K z x y c)
    (ha : a ∈ K.erase z) (adj : G.Adj a c) : a = x ∨ a = y := by
  obtain ⟨f,h⟩ := r.opt.field (r.opt.terminal r.opt.target)
  have sub : ({x,y} : Finset V) ⊆ P.pins i G (P.A i) P.pay c := by
    simp [insert_subset_iff,r.pin d.fst d.site d.left,r.pin d.snd d.site d.right]
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (by simpa using d.ne),card_singleton]
    exact (h.pin_info .start d.site).1.trans two.le)
  have g := r.pin ha d.site adj
  rw [← eq] at g
  simpa using g

lemma third (r : P.Coil Q b D s m q p J i j v t u z U A K) (d : Duo G (P.A i) K z x y c) (adj : G.Adj z c) : G.Adj z x := by
  obtain ⟨L,l⟩ := r.change d.fst d.site d.left
  have hz : z ∈ L.pay := by
    rw [l.pay]
    exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp d.fst).1.symm,r.sub r.current⟩)
  obtain ⟨a,ha,aa⟩ := l.contact hz
    (show i ∈ L.acc by rw [l.acc,r.acc]; exact r.opt.sub r.opt.target)
    (fun _ => (r.one r.current).1)
  rw [l.here,r.target_eq r.opt] at ha
  rcases mem_insert.mp ha with rfl|ha
  · exact aa
  exact ((mem_erase.mp ha).1 (cnt_one (r.target_one r.current) d.site adj a
    (mem_erase.mp ha).2 aa)).elim

lemma tri (r : P.Coil Q b D s m q p J i j v t u z U A K) (two : q = 2) (d : Duo G (P.A i) K z x y c)
    (ax : G.Adj z x) (ay : G.Adj z y) : K.erase z = {x,y} := by
  let S : Finset V := {z,x,y}
  have zx := (mem_erase.mp d.fst).1
  have zy := (mem_erase.mp d.snd).1
  have sub : S ⊆ K := by
    simp [S,insert_subset_iff,r.current,(mem_erase.mp d.fst).2,(mem_erase.mp d.snd).2]
  have e := r.pair_edge d
  have deg : ∀ a ∈ S, cnt G a K ≤ cnt G a S := by
    intro a ha
    rw [r.hard.regular a (sub ha),two]
    simp only [S,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨by simp [S],ax⟩,y,
        mem_filter.mpr ⟨by simp [S],ay⟩,d.ne⟩
    · exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨by simp [S],ax.symm⟩,y,
        mem_filter.mpr ⟨by simp [S],e⟩,zy.symm⟩
    exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨by simp [S],ay.symm⟩,x,
      mem_filter.mpr ⟨by simp [S],e.symm⟩,zx.symm⟩
  have h : Sealed G K S := fun _ ha _ hb => cnt_sat sub (deg _ ha) hb
  have eq := Subset.antisymm (r.hard.joined.contain h (Subset.refl _) r.current
    (show z ∈ S from mem_insert_self _ _)) sub
  rw [eq,erase_insert (by simp [zx.symm,zy.symm])]

end

end Coil

end Box

end KX

open Finset SimpleGraph
namespace KX
namespace Box
namespace Coil
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c : V}

lemma pivot_court (r : P.Coil Q b D s m q p J i j v t u z U A K) (two : q = 2) (d : Duo G (P.A i) K z x y c) (miss : ¬G.Adj z c)
    (l : Q.Pivot L b p J i x c) : L.Court b D s m q p J := by
  have o := r.opt
  have xk := (mem_erase.mp d.fst).2
  have yk := (mem_erase.mp d.snd).2
  have eq : q + L.acc.card = D := by rw [l.acc,r.acc]; exact o.eq
  have deg := l.deg o.req eq
  have broken : Broken G q (Q.pay.erase x) (K.erase x) {c} := by
    apply r.hard.damage r.sub (r.deg o.toCourt) xk
    intro a ha
    have := mem_singleton.mp ha
    subst a
    have n : 1 < (K.filter (G.Adj x)).card := by
      change 1 < cnt G x K
      rw [r.hard.regular x xk,two]; decide
    obtain ⟨a,ha,b',hb,ne⟩ := one_lt_card.mp n
    have aux (w) (hw : w ∈ K.filter (G.Adj x)) (h : G.Adj w c) : w = y := by
      obtain ⟨hw,aw⟩ := mem_filter.mp hw
      have nw : w ≠ z := by rintro rfl; contradiction
      exact (r.pair_only two d (mem_erase.mpr ⟨nw,hw⟩) h).resolve_left aw.ne.symm
    by_cases h : G.Adj a c
    · exact ⟨b',(mem_filter.mp hb).1,(mem_filter.mp hb).2,
        fun g => ne ((aux a ha h).trans (aux b' hb g).symm)⟩
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,h⟩
  have clean : Clean (G.induce (L.pay : Set V)) q := by
    apply clean_induced deg
    intro H sub hard
    have left : K.erase x ⊆ L.pay := by
      rw [l.pay]
      exact (erase_subset_erase x r.sub).trans (subset_insert _ _)
    have dis := broken.avoid hard (mem_singleton_self c) left l.pay.subset sub deg
    have nc : c ∉ H := by
      intro cc
      have rem : y ∈ K.erase x := mem_erase.mpr ⟨d.ne.symm,yk⟩
      exact Finset.disjoint_left.mp dis (hard.sat sub deg c cc y (left rem) d.right.symm) rem
    have old : H ⊆ Q.pay := by
      intro a ha
      have g := sub ha
      rw [l.pay] at g
      exact (mem_erase.mp ((mem_insert.mp g).resolve_left (fun e => nc (e ▸ ha)))).2
    obtain ⟨f,hf⟩ := o.proper
    have hz := r.scar.inserted hard old (r.deg o.toCourt) f hf
    exact Finset.disjoint_left.mp dis hz (mem_erase.mpr ⟨(mem_erase.mp d.fst).1.symm,r.current⟩)
  exact ⟨⟨l.toWorst,o.req,eq,o.lower,o.good,l.aux o.req eq o.lower o.good clean⟩,
    l.toGroup,o.least⟩

lemma pivot_cost (r : P.Coil Q b D s m q p J i j v t u z U A K) (d : Duo G (P.A i) K z x y c) (l : Q.Pivot L b p J i x c) :
    L.cost q i ≤ ∑ a ∈ P.A i, worth q (cnt G a L.pay) := by
  have low : cnt G x L.pay ≤ q+1 := by
    have sub : L.pay ⊆ insert c Q.pay := by
      rw [l.pay]; exact insert_subset_iff.mpr ⟨mem_insert_self _ _,(erase_subset _ _).trans (subset_insert _ _)⟩
    have nc : c ∉ Q.pay := fun h => mem_pay.mp h i (r.acc.symm ▸ r.opt.sub r.opt.target)
      ((r.target_eq r.opt).symm ▸ d.site)
    have le := cnt_mono (G := G) (v := x) sub
    rw [cnt_insert x c nc,if_pos d.left] at le
    exact le.trans (Nat.add_le_add_right (r.deg r.opt.toCourt _ (r.sub (mem_erase.mp d.fst).2)) _)
  have ne : x ∉ P.A i := mem_pay.mp (r.orig d.fst) i (r.opt.sub r.opt.target)
  unfold cost
  rw [l.here,r.target_eq r.opt,sum_insert (fun h => ne (mem_erase.mp h).2),
    worth_zero (low.trans (level_eq r.opt.lower).1),zero_add]
  exact sum_le_sum_of_subset (erase_subset _ _)

end

end Coil

end Box

end KX


-- A positive loss forces an extra contact at the new target entrant. Applying the comparison to both ends forces a triangle.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c a : V}

lemma Optimal.mark_in (o : P.Optimal b D s m q p J i A) (h : P.Witness i x) : x ∈ A := by
  obtain ⟨f,H,inst,C,W,n,w,r,_,rfl⟩ := o.stage_data
  refine mem_freeCenters.mpr ⟨r.keeps h,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro y hy
  obtain ⟨mem,ok,l⟩ := mem_pins.mp hy
  exact w.fixed_center r mem ok l h

end

namespace Coil
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {c a : V}

lemma pivot_gain (r : P.Coil Q b D s m q p J i j v t u z U A K) (two : q = 2) (d : Duo G (P.A i) K z x y c) (miss : ¬G.Adj z c) :
    loss G q P.pay (P.A i) v ≤ gain G q P.pay A z ∧ G.Adj z x := by
  obtain ⟨L,l⟩ := r.change d.fst d.site d.left
  have o := r.opt
  have w := r.pivot_court two d miss l
  have xk := (mem_erase.mp d.fst).2
  have eq : L.A i = insert x ((P.A i).erase c) := by rw [l.here,r.target_eq o]
  have smaller (a) (ha : a ∈ P.A i) : cnt G a L.pay ≤ cnt G a Q.pay := by
    apply card_le_card
    intro b hb
    obtain ⟨hb,e⟩ := mem_filter.mp hb
    rw [l.pay] at hb
    rcases mem_insert.mp hb with rfl|hb
    · exact (P.ind ha d.site e).elim
    exact mem_filter.mpr ⟨(mem_erase.mp hb).2,e⟩
  have single (a) (ha : a ∈ P.A i) (high : level q < cnt G a L.pay)
      (f) (hf : f ∈ L.pay) (ad : G.Adj f a) (lo : cnt G f (P.A i) = 1) : G.Adj f x := by
    have hne : a ≠ c := by
      intro e; subst a
      exact high.not_ge ((smaller _ d.site).trans ((r.price xk d.site d.left
        (r.original_fixed d.fst d.site d.left)).trans (level_eq o.lower).1))
    have ha' : a ∈ L.A i := by rw [eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨hne,ha⟩)
    by_contra hn
    apply high.not_ge
    apply le_trans _ (level_eq o.lower).1
    refine w.single_cost (w.terminal o.target) hf (fun e => (o.not_root o.target e).elim) ha' ad ?_
    rw [eq]
    unfold cnt
    rw [filter_insert,if_neg hn]
    exact (cnt_mono (G := G) (v := f) (erase_subset c (P.A i))).trans lo.le
  have nv : v ∉ L.pay := by
    rw [l.pay]
    intro h
    rcases mem_insert.mp h with e|h
    · exact mem_pay.mp r.root.1 i (o.sub o.target) (e.symm ▸ d.site)
    exact r.not_now o.toCourt r.initial (mem_erase.mp h).2
  have hz : z ∈ L.pay := by
    rw [l.pay]
    exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp d.fst).1.symm,r.sub r.current⟩)
  let F := if G.Adj z x then A else ∅
  have sub : F ⊆ P.A i := by unfold F; split; exact o.large_set.1; exact empty_subset _
  have pay := o.charge w sub nv r.root.1 (r.not_old o.toCourt r.fromH) (r.pivot_cost d l)
    (by
      intro a ha high f hf ad ne
      have hq : f ∈ Q.pay := by
        have g := hf
        rw [l.pay] at g
        rcases mem_insert.mp g with e|e
        · subst f; exact (P.ind d.site ha ad).elim
        exact (mem_erase.mp e).2
      by_contra hn
      have ax := single a ha high f hf ad (r.thin f hq hn ne)
      exact hn (r.orig (mem_erase.mpr ⟨ne,r.hard.sat r.sub (r.deg o.toCourt) x xk f hq ax.symm⟩)))
    (by
      intro a ha high az _ _
      have ax := single a ha high z hz az (r.target_one r.current)
      rw [show F = A from if_pos ax]
      apply o.mark_in
      by_contra hn
      exact high.not_ge ((smaller a ha).trans ((r.price r.current ha az hn).trans
        (level_eq o.lower).1)))
  by_cases ax : G.Adj z x
  · rw [show F = A from if_pos ax] at pay
    exact ⟨pay,ax⟩
  rw [show F = ∅ from if_neg ax] at pay
  simp only [gain,bill,sum_empty,nonpos_iff_eq_zero] at pay
  exact ((Nat.ne_of_gt r.root.2) pay).elim

lemma exceptional (r : P.Coil Q b D s m q p J i j v t u z U A K) (two : q = 2) (d : Duo G (P.A i) K z x y c) (miss : ¬G.Adj z c) :
    P.Win b D s m q p J i j A v t u z := by
  obtain ⟨g,ax⟩ := r.pivot_gain two d miss
  have ay := (r.pivot_gain two d.flip miss).2
  refine ⟨g,Q,U,r.toFlight,.inr ⟨K,r,?_⟩⟩
  intro a ha
  rw [r.tri two d ax ay] at ha
  rcases mem_insert.mp ha with rfl|h
  · exact ⟨y,d.snd,r.pair_edge d,ay.symm⟩
  rw [mem_singleton.mp h]
  exact ⟨x,d.fst,(r.pair_edge d).symm,ax.symm⟩

end

end Coil

end Box

end KX


-- Prior to the first prescribed pair meeting the active component, every edge at that component is original.
open Finset SimpleGraph
namespace KX
namespace Box
namespace Coil
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {E C : Finset V} {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ} {f : V → Fin q}

lemma untouched (r : P.Coil Q b D s m q p J i j v t u z U A K) (field : P.Field i q f b D s m) (strip : P.Strip i q f H C E n)
    (avoid : ¬∃ x y c, Duo G (P.A i) K z x y c) :
    ∀ x ∈ K.erase z, x ∈ E ∧ ∀ y ∈ E, H.Adj x y → G.Adj x y := by
  induction strip with
  | start => exact fun x hx => ⟨r.orig hx,fun _ _ h => h⟩
  | @step H _ C E S J n c _ strip site pick fixed allowed ih =>
    have stage := field.stage strip
    have nv := r.opt.root_stays r.root field (strip.step site pick
      fixed allowed)
    have off (x) (hx : x ∈ K.erase z) : x ∉ S := by
      intro xs
      have many : 1 < S.card := by rw [site.size]; exact field.lower
      obtain ⟨a,ha,b',hb,ne⟩ := one_lt_card.mp many
      obtain ⟨y,hy,nxy⟩ : ∃ y ∈ S, x ≠ y := by
        by_cases e : x = a
        · subst x; exact ⟨b',hb,ne⟩
        exact ⟨a,ha,e⟩
      have a := (ih x hx).2 y (site.sub hy) (site.cl x xs y hy nxy)
      have ny : y ≠ v := by rintro rfl; exact (mem_sdiff.mp nv).2 hy
      have ky := r.sealedPiece _ hx y (mem_erase.mpr ⟨ny,stage.right (site.sub hy)⟩) a
      have solo (w) (hw : w ∈ S) : G.Adj w c :=
        ((stage.cross _ site.mem _ (site.sub hw)).mp (site.lone _ hw).1.symm).symm
      exact avoid ⟨x,y,c,hx,ky,nxy,stage.left site.mem,solo x xs,solo y hy⟩
    intro x hx
    refine ⟨mem_sdiff.mpr ⟨(ih _ hx).1,off _ hx⟩,?_⟩
    intro y hy adj
    rcases bridge_adj.mp adj with old|new
    · exact (ih x hx).2 y (mem_sdiff.mp hy).1 old
    obtain ⟨a,ha,ax⟩ := pick.link x new.1
    have na : a ≠ v := by rintro rfl; exact (mem_sdiff.mp nv).2 ha
    have ka := r.sealedPiece _ hx a (mem_erase.mpr ⟨na,stage.right (site.sub ha)⟩)
      ((ih x hx).2 a (site.sub ha) ax)
    exact (off _ ka ha).elim

lemma decision (r : P.Coil Q b D s m q p J i j v t u z U A K) (two : q = 2) (pl : P.Plan b D s m q i A E) :
    P.Win b D s m q p J i j A v t u z ∨
    ∀ x ∈ K.erase z, x ∈ E ∨ ∀ a ∈ P.A i, G.Adj z a ↔ G.Adj x a := by
  by_cases meet : ∃ x y c, Duo G (P.A i) K z x y c
  · obtain ⟨x,y,c,d⟩ := meet
    by_cases a : G.Adj z c
    · right
      intro b hb
      right
      have ax := r.third d a
      have ay := r.third d.flip a
      have ab : G.Adj b c := by
        rw [r.tri two d ax ay] at hb
        rcases mem_insert.mp hb with rfl|h
        · exact d.left
        rw [mem_singleton.mp h]
        exact d.right
      intro l hl
      exact ⟨fun e => (cnt_one (r.target_one r.current) d.site a l hl e).symm ▸ ab,
        fun e => (cnt_one (r.target_one (mem_erase.mp hb).2) d.site ab l hl e).symm ▸ a⟩
    exact .inl (r.exceptional two d a)
  obtain ⟨f,H,inst,C,n,h,s,_⟩ := pl
  exact .inr (fun _ hx => .inl (r.untouched h s meet _ hx).1)

end

end Coil

end Box

end KX


-- Keep the representation of deleted payers while continuing through an active component.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}

lemma Optimal.launch (o : P.Optimal b D s m q p J i A) (h : P.Helper p J j v)
    (rv : P.Root q i v) :
    ∃ Q z, P.Turn Q j v z ∧ P.Flight Q b q p J i j v v v z (P.pay.erase v) := by
  obtain ⟨Q,z,r,g⟩ := o.first_turn h rv.1
  have here : v ∈ Q.A j := by rw [g.here]; exact mem_insert_self _ _
  have sub : P.pay.erase v ⊆ Q.pay := by rw [g.pay]; exact subset_insert _ _
  have sc : Scar G q P.pay (P.A j) Q.pay v z (P.pay.erase v) := by
    refine ⟨Subset.refl _,sub,fun _ _ _ hy _ => hy,?_⟩
    intro x hx ne hn
    rw [g.pay] at hx
    exact (hn ((mem_insert.mp hx).resolve_left ne)).elim
  refine ⟨Q,z,g,r,h,rv,.first (o.double rv),sc,rv.1,g.site,g.lone.1,here,here,g.vacant,
    g.locked,g.union,?_,?_,?_,?_,fun _ => g.lone⟩
  · intro x hx xq y hy a
    have xz : x ≠ z := by rintro rfl; exact g.vacant _ xq
    exact sub (mem_erase.mpr ⟨by rintro rfl; exact xz (g.lone.2 _ hx a),hy⟩)
  · exact fun _ hw _ ne => sub (mem_erase.mpr ⟨ne,hw⟩)
  · intro x hx hn ne
    rw [g.pay] at hx
    exact (hn (mem_erase.mp ((mem_insert.mp hx).resolve_left ne)).2).elim
  exact fun _ hx hn ne => (hn (sub (mem_erase.mpr ⟨ne,hx⟩))).elim

lemma Coil.advance_step (r : P.Coil Q b D s m q p J i j v t u z U A K) (hx : x ∈ K) (ax : G.Adj x z) (miss : ¬G.Adj x v) :
    ∃ L y, Q.Turn L j x y ∧ P.Flight L b q p J i j v (branch v t u x) x y (U \ K) := by
  have h := r.opt.toCourt
  have ex := r.worst.hard_expose (by have := h.lower; omega) r.hard r.sub (r.deg h) hx
  have he := (r.one hx).2 j (r.acc.symm ▸ h.all r.helper.1)
  obtain ⟨y,hy,a⟩ := cnt_pos.mp (show 0 < cnt G x (Q.A j) by omega)
  have lone : Lone G (Q.A j) x y := ⟨a,cnt_one he hy a⟩
  obtain ⟨L,fr,g⟩ := r.toFrame.turn h r.helper.1
    (r.direct_next (mem_erase.mpr ⟨ax.ne,hx⟩)) (r.sub hx) ex (fun _ => (r.one hx).1) hy lone
  exact ⟨L,y,g,r.extend hx ax miss fr g⟩

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {E : Finset V}

lemma Optimal.first_cover (o : P.Optimal b D s m q p J i A)
    (rv : P.Root q i v) (pl : P.Plan b D s m q i A E) (hj : j ∈ P.acc) (turn : P.Turn Q j v z) :
    ∃ d, P.Cover Q i E z d := by
  obtain ⟨f,H,inst,C,n,h,s,_⟩ := pl
  have stay := o.root_stays rv h s
  refine ⟨id,?_,fun _ _ _ => rfl,Set.injOn_id _,fun _ _ _ _ => Iff.rfl⟩
  intro a ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  have nz : a ≠ z := by
    intro e; subst a
    exact mem_pay.mp ha _ hj turn.site
  refine mem_erase.mpr ⟨nz,?_⟩
  rw [turn.pay]
  exact mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,ha⟩)

end

section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V}  {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {E : Finset V}

lemma Cover.carry {d : V → V} (h : P.Cover Q i E z d)
    (turn : Q.Turn L j x y) (old : x ∈ P.pay) (new : z ∉ P.pay)
    (here : z ∈ Q.pay) (off : y ∉ Q.pay)
    (rule : x ∈ E ∨ ∀ a ∈ P.A i, G.Adj z a ↔ G.Adj x a) :
    ∃ d', P.Cover L i E y d' := by
  let f (a) := if d a = x then z else d a
  have nz (a) (ha : a ∈ P.pay \ E) : d a ≠ z := (mem_erase.mp (h.lands a ha)).1
  have keep (a) (ha : a ∈ P.pay \ E) : f a ∈ Q.pay.erase x := by
    unfold f
    split
    · exact mem_erase.mpr ⟨by rintro rfl; contradiction,here⟩
    next ne => exact mem_erase.mpr ⟨ne,(mem_erase.mp (h.lands a ha)).2⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a ha
    have hh := keep a ha
    refine mem_erase.mpr ⟨fun e => off (e ▸ (mem_erase.mp hh).2),?_⟩
    rw [turn.pay]; exact mem_insert_of_mem hh
  · intro a ha
    unfold f; split
    · exact fun h => (new h).elim
    exact h.fresh a ha
  · intro a ha b hb eq
    apply h.inj ha hb
    have := nz a ha
    have := nz b hb
    unfold f at eq
    split at eq <;> split at eq <;> grind
  intro a ha b hb
  unfold f; split
  next eq =>
    have ha' := h.fresh a ha (eq.symm ▸ old)
    have ne : x ∉ E := by rw [← eq,ha']; exact (mem_sdiff.mp ha).2
    rw [← h.same a ha b hb,eq]
    exact rule.resolve_left ne b hb
  exact h.same a ha b hb

end

end Box

end KX


-- Induct on the number of unspent payers. For isolated roots use two branches or count the first stop twice.
open Finset SimpleGraph
namespace KX
namespace Box
section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : I} {T : Finset V}
    {b : I → ℕ} {D q s m : ℕ} {P Q : Box G R T} {p i j k : I} {J : Finset I}
    {A U K : Finset V} {v u z x y t : V}
variable {L : Box G R T}
variable {E : Finset V}

lemma Flight.move (r : P.Flight Q b q p J i j v t u z U) (o : P.Optimal b D s m q p J i A)
    (pl : P.Plan b D s m q i A E) (cov : q = 2 → ∃ d, P.Cover Q i E z d) :
    P.Win b D s m q p J i j A v t u z ∨
      ∃ S : Finset V, q ≤ S.card + cnt G v P.pay ∧
        ∀ x ∈ S, x ≠ v ∧ ∃ L y, ∃ W : Finset V, W.card < U.card ∧
          P.Flight L b q p J i j v (branch v t u x) x y W ∧
            (q = 2 → ∃ d, P.Cover L i E y d) := by
  classical
  by_cases win : P.Win b D s m q p J i j A v t u z
  · exact .inl win
  by_cases hard : ∃ K ⊆ Q.pay, Rigid G q K
  · obtain ⟨K,hk,h⟩ := hard
    have c : P.Coil Q b D s m q p J i j v t u z U A K := ⟨r,o,hk,h⟩
    refine .inr ⟨_,c.many,?_⟩
    intro x hx
    obtain ⟨hx,ax,miss⟩ := mem_filter.mp hx
    obtain ⟨L,y,g,r'⟩ := c.advance_step hx ax.symm (fun e => miss e.symm)
    have e : x ∈ K.erase z := mem_erase.mpr ⟨ax.ne.symm,hx⟩
    refine ⟨(mem_erase.mp (r.scar.initial (c.freshPiece e))).1,L,y,_,c.smaller hx ax.symm,r',?_⟩
    intro two
    obtain ⟨d,dh⟩ := cov two
    exact dh.carry g (c.orig e) (r.not_old o.toCourt r.fromH) (hk c.current)
      (r.not_now o.toCourt g.site) ((c.decision two pl).resolve_left win x e)
  exact .inl (r.stop o pl cov (o.condition r hard))

lemma Optimal.run (o : P.Optimal b D s m q p J i A) (pl : P.Plan b D s m q i A E)
    (r : P.Flight Q b q p J i j v t u z U) (ne : u ≠ v)
    (cov : q = 2 → ∃ d, P.Cover Q i E z d) :
    ∃ a y, P.Win b D s m q p J i j A v t a y := by
  induction n : U.card using Nat.strong_induction_on generalizing Q u z U with
  | h n ih =>
    rcases r.move o pl cov with w|⟨S,many,proceed⟩
    · exact ⟨u,z,w⟩
    have deg := o.root_deg r.root
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨nv,L,y,W,lt,r',cov'⟩ := proceed x hx
    rw [show branch v t u x = t from if_neg ne] at r'
    exact ih W.card (by omega) r' nv cov' rfl

lemma Optimal.deliver (o : P.Optimal b D s m q p J i A)
    (rv : P.Root q i v) (h : P.Helper p J j v) : P.Delivery b D s m q p J i j A v := by
  obtain ⟨E,pl⟩ := o.plan
  obtain ⟨Q,z,g,r⟩ := o.launch h rv
  rcases r.move o pl (fun _ => o.first_cover rv pl (o.all h.1) g) with w|⟨S,many,proceed⟩
  · exact ⟨v,v,z,w,fun _ hn => (hn rfl).elim⟩
  have send (x) (hx : x ∈ S) : ∃ a y, P.Win b D s m q p J i j A v x a y := by
    obtain ⟨nv,L,y,W,_,r',cov'⟩ := proceed x hx
    rw [show branch v v v x = x from if_pos rfl] at r'
    exact o.run pl r' nv cov'
  have deg := o.root_deg rv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,y,w⟩ := send x hx
  refine ⟨x,a,y,w,?_⟩
  intro iso _
  have := o.lower
  obtain ⟨b',hb,c,hc,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨x',hx',nn⟩ : ∃ x' ∈ S, x ≠ x' := by
    by_cases e : x = b'
    · subst x; exact ⟨c,hc,ne⟩
    exact ⟨b',hb,e⟩
  obtain ⟨a',y',w'⟩ := send x' hx'
  exact ⟨x',a',y',w',nn⟩

end

end Box

lemma actualSettlement : Settlement := by
  intro V I _ _ _ _ G _ b R T D s m q P p i J A o
  exact o.settle (fun _ rv _ h => o.deliver rv h)

end KX

theorem OMA.solution : OMA.R_prescribed_class_sizes_connected_max_degree_delta_R1.H3 := by
  exact KX.finish (KX.descend KX.actualSettlement)
