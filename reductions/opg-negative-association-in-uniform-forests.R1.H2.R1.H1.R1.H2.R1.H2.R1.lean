import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1

-- Reduction opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @Magicalliuning

/-!
# Uniform forests: a four-corner necessary test on every remaining edge

Source: Open Problem Garden, Negative association in uniform forests.
Parent split: upstream PR #287233. The final marked count cancellation is
the deletion pairing of the earlier blocked-forest reduction.
Prepared for Liuning Peng with OpenAI Codex (GPT-6).

Choose a failure with the fewest free background edges, allowing arbitrary
forced forests and changes of the two marks. This keeps the graph and
individual edge labels, even when pinning makes two labels parallel.
Write n,a,b,u for the counts with neither, only the first, only the second,
and both marks required, with the unrequired marks excluded. On every free
edge the corresponding counts containing that edge are r,s,t,h. The four
products must each dominate a multiple of the least possible positive
excess n*u-a*b at fixed n,a,b. No optimization over real weights is used.
The hypotheses separate whether the forced forest joins a vertex of one
mark to a vertex of the other. Both are open residual inequalities.
-/

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    0 < u → (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r ≤ n ∧ 2*s ≤ a ∧ 2*t ≤ b ∧ 2*h ≤ u ∧
      0 < x ∧ 0 < y ∧ 0 ≤ l ∧ 0 ≤ m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) →
    n*u ≤ a*b

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    0 < u → (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r ≤ n ∧ 2*s ≤ a ∧ 2*t ≤ b ∧ 2*h ≤ u ∧
      0 < x ∧ 0 < y ∧ 0 ≤ l ∧ 0 ≤ m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) →
    n*u ≤ a*b

lemma pressure (n a b u r s t h : ℤ)
    (hu : a * b < n * u) (hr : 0 < r) (hr' : r < n)
    (hs : n*s ≤ a*r) (ht : n*t ≤ b*r)
    (hl : a*h ≤ s*u) (hm : b*h ≤ t*u)
    (hp : r*h ≤ s*t) (hq : (n-r)*(u-h) ≤ (a-s)*(b-t))
    (hs0 : 0 ≤ s) (hs1 : s ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ b)
    (hh0 : 0 ≤ h) (hh1 : h ≤ u) :
    let D := n*u-a*b
    let x := a*r-n*s
    let y := b*r-n*t
    let l := s*u-a*h
    let m := t*u-b*h
    0 < x ∧ 0 < y ∧ 0 ≤ l ∧ 0 ≤ m ∧
    r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
    t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m := by
  let p := s*t-r*h
  let q := (a-s)*(b-t)-(n-r)*(u-h)
  have pn : 0 ≤ p := sub_nonneg.mpr hp
  have qn : 0 ≤ q := sub_nonneg.mpr hq
  have idn : r*(n-r)*(n*u-a*b) ≤ (a*r-n*s)*(b*r-n*t) := by
    have e : 0 ≤ n*((n-r)*p+r*q) := by
      have : 0 < n := hr.trans hr'
      have : 0 < n-r := sub_pos.mpr hr'
      positivity
    unfold p q at e
    linarith only [e]
  have hxy := lt_of_lt_of_le (mul_pos (mul_pos hr (sub_pos.mpr hr')) (sub_pos.mpr hu)) idn
  have hx := sub_nonneg.mpr hs
  have hy := sub_nonneg.mpr ht
  refine ⟨pos_of_mul_pos_left hxy hy, pos_of_mul_pos_right hxy hx,
    sub_nonneg.mpr hl, sub_nonneg.mpr hm, idn, ?_, ?_, ?_⟩
  · have e : 0 ≤ a*((a-s)*p+s*q) := mul_nonneg (hs0.trans hs1)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) pn) (mul_nonneg hs0 qn))
    unfold p q at e
    linarith only [e]
  · have e : 0 ≤ b*((b-t)*p+t*q) := mul_nonneg (ht0.trans ht1)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) pn) (mul_nonneg ht0 qn))
    unfold p q at e
    linarith only [e]
  · have e : 0 ≤ u*((u-h)*p+h*q) := mul_nonneg (hh0.trans hh1)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hh1) pn) (mul_nonneg hh0 qn))
    unfold p q at e
    linarith only [e]

variable {V : Type} [Fintype V]

lemma splitCount (P B : Set (Sym2 V)) (g : Sym2 V) (hg : g ∈ B) :
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    Z P B = Z P (B \ {g}) + Z (insert g P) (B \ {g}) := by
  classical
  let S := {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic}
  let T := {F : Set (Sym2 V) | F ⊆ B \ {g} ∧ (fromEdgeSet (P ∪ F)).IsAcyclic}
  let R := {F ∈ S | g ∈ F}
  have union : S = T ∪ R := by
    ext F
    constructor
    · intro h
      by_cases hm : g ∈ F
      · exact Or.inr ⟨h,hm⟩
      exact Or.inl ⟨fun i hi => ⟨h.1 hi, fun he => hm ((show i = g from he) ▸ hi)⟩,h.2⟩
    · rintro (h|h)
      · exact ⟨h.1.trans Set.sdiff_subset,h.2⟩
      exact h.1
  have hd : Disjoint T R := Set.disjoint_left.mpr fun _ a b => (a.1 b.2).2 rfl
  have card : R.ncard =
      {F : Set (Sym2 V) | F ⊆ B \ {g} ∧
        (fromEdgeSet (insert g P ∪ F)).IsAcyclic}.ncard := by
    symm
    refine Set.ncard_congr (fun F _ => insert g F) ?_ ?_ ?_
    · rintro F ⟨hF, ac⟩
      refine ⟨⟨Set.insert_subset hg (hF.trans Set.sdiff_subset), ?_⟩,Set.mem_insert _ _⟩
      rwa [show P ∪ insert g F = insert g P ∪ F by ext; simp; tauto]
    · intro F H hF hH eq
      have h1 : g ∉ F := fun h => (hF.1 h).2 rfl
      have h2 : g ∉ H := fun h => (hH.1 h).2 rfl
      ext x
      by_cases hx : x = g
      · simp [hx,h1,h2]
      have h : x ∈ insert g F ↔ x ∈ insert g H := by rw [eq]
      simpa [hx] using h
    · rintro F ⟨⟨hf, ac⟩, h⟩
      have back : insert g (F \ {g}) = F := by
        rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem h]
      refine ⟨F \ {g}, ⟨fun x hx => ⟨hf hx.1,hx.2⟩,?_⟩,back⟩
      rwa [show insert g P ∪ (F \ {g}) = P ∪ F by
        calc
          _ = P ∪ insert g (F \ {g}) := by ext; simp; tauto
          _ = _ := by rw [back]]
  dsimp only
  change (S.ncard : ℤ) = (T.ncard : ℤ) + _
  rw [union,Set.ncard_union_eq hd,card,Nat.cast_add]

lemma monoCount (P Q B : Set (Sym2 V)) (hs : P ⊆ Q) :
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    Z Q B ≤ Z P B := by
  dsimp only
  apply Int.ofNat_le.mpr
  refine Set.ncard_le_ncard ?_
  exact fun F h => ⟨h.1,h.2.anti (fromEdgeSet_mono (Set.union_subset_union_left _ hs))⟩

omit [Fintype V] in
lemma initialCount (G : SimpleGraph V) (P : Set (Sym2 V)) (hP : P ⊆ G.edgeSet) :
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    (numForests G P : ℤ) = Z P (G.edgeSet \ P) := by
  classical
  simp only [numForests,Nat.cast_inj]
  symm
  refine Set.ncard_congr (fun F _ => P ∪ F) ?_ ?_ ?_
  · intro F h
    exact ⟨Set.union_subset hP (h.1.trans Set.sdiff_subset),h.2,Set.subset_union_left⟩
  · intro F H hF hH eq
    have dF : Disjoint F P := Set.disjoint_left.mpr fun _ h => (hF.1 h).2
    have dH : Disjoint H P := Set.disjoint_left.mpr fun _ h => (hH.1 h).2
    ext x
    have h : x ∈ P ∪ F ↔ x ∈ P ∪ H := by rw [eq]
    by_cases hx : x ∈ P
    · exact iff_of_false (fun k => Set.disjoint_left.mp dF k hx)
        (fun k => Set.disjoint_left.mp dH k hx)
    simpa [hx] using h
  · rintro F ⟨hF,ac,sub⟩
    have eq : P ∪ (F \ P) = F := Set.union_sdiff_cancel sub
    exact ⟨F \ P,⟨fun _ h => ⟨hF h.1,h.2⟩,by rw [eq]; exact ac⟩,eq⟩

set_option maxHeartbeats 900000 in
lemma globalSign (h1 : H1) (h2 : H2) (G : SimpleGraph V) :
    let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
    ∀ (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    Z P B * Z (insert e (insert f P)) B ≤ Z (insert e P) B * Z (insert f P) B := by
  classical
  let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
  let ok := fun (P B : Set (Sym2 V)) (e f : Sym2 V) =>
    P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B
  let bad := fun k : ℕ => ∃ (P B : Set (Sym2 V)) (e f : Sym2 V),
    B.ncard = k ∧ ok P B e f ∧
    Z (insert e P) B * Z (insert f P) B < Z P B * Z (insert e (insert f P)) B
  suffices no : ¬ ∃ k, bad k by
    dsimp only
    intro P B e f w
    exact le_of_not_gt fun h => no ⟨_,P,B,e,f,rfl,w,h⟩
  intro ex
  obtain ⟨P,B,e,f,card,w,fail⟩ := Nat.find_spec ex
  obtain ⟨hP,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ := w
  have smaller (C : Set (Sym2 V)) (hc : C.ncard < B.ncard) (Q : Set (Sym2 V))
      (i j : Sym2 V) (hw : ok Q C i j) :
      Z Q C * Z (insert i (insert j Q)) C ≤ Z (insert i Q) C * Z (insert j Q) C := by
    apply le_of_not_gt
    intro h
    exact Nat.find_min ex (hc.trans_eq card) ⟨Q,C,i,j,rfl,hw,h⟩
  have nn (Q C : Set (Sym2 V)) : 0 ≤ Z Q C := Int.natCast_nonneg _
  let n := Z P B
  let a := Z (insert e P) B
  let b := Z (insert f P) B
  let u := Z (insert e (insert f P)) B
  change a*b < n*u at fail
  have pos := lt_of_le_of_lt (mul_nonneg (nn _ _) (nn _ _)) fail
  have hn : 0 < n := pos_of_mul_pos_left pos (nn _ _)
  have hu : 0 < u := pos_of_mul_pos_right pos (nn _ _)
  have residual : (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r ≤ n ∧ 2*s ≤ a ∧ 2*t ≤ b ∧ 2*h ≤ u ∧
      0 < x ∧ 0 < y ∧ 0 ≤ l ∧ 0 ≤ m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) → n*u ≤ a*b := by
    by_cases hc : (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j)
    · exact h1 V G P B e f ⟨hP,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ hc hu
    · exact h2 V G P B e f ⟨hP,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ hc hu
  apply (not_le_of_gt fail)
  apply residual
  intro g hg
  let C := B \ {g}
  have hc : C.ncard < B.ncard := by
    have h : 0 < B.ncard := (Set.ncard_pos (Set.toFinite B)).mpr ⟨_,hg⟩
    unfold C
    rw [Set.ncard_sdiff_singleton_of_mem hg]
    omega
  have cs : C ⊆ B := Set.sdiff_subset
  have sub := cs.trans hB
  have dc := hd.mono_right cs
  have gp : g ∉ P := fun h => Set.disjoint_left.mp hd h hg
  have gc : g ∉ C := fun h => h.2 rfl
  have ec : e ∉ C := fun h => heb (cs h)
  have fc : f ∉ C := fun h => hfb (cs h)
  have eg : e ≠ g := fun h => heb (h.symm ▸ hg)
  have fg : f ≠ g := fun h => hfb (h.symm ▸ hg)
  let r := Z (insert g P) C
  let s := Z (insert e (insert g P)) C
  let t := Z (insert f (insert g P)) C
  let h := Z (insert e (insert f (insert g P))) C
  have subg := Set.insert_subset (hB hg) hP
  have dg := Set.disjoint_insert_left.mpr ⟨gc,dc⟩
  have exg : e ∉ insert g P := by simp [eg,hep]
  have fxg : f ∉ insert g P := by simp [fg,hfp]
  have nn0 : n-r = Z P C := sub_eq_of_eq_add (splitCount P B g hg)
  have aa : a-s = Z (insert e P) C := by
    have d := splitCount (insert e P) B g hg
    dsimp only at d
    rw [Set.insert_comm g e] at d
    exact sub_eq_of_eq_add d
  have bb : b-t = Z (insert f P) C := by
    have d := splitCount (insert f P) B g hg
    dsimp only at d
    rw [Set.insert_comm g f] at d
    exact sub_eq_of_eq_add d
  have uu : u-h = Z (insert e (insert f P)) C := by
    have d := splitCount (insert e (insert f P)) B g hg
    dsimp only at d
    rw [Set.insert_comm g e, Set.insert_comm g f] at d
    exact sub_eq_of_eq_add d
  have hr2 : 2*r ≤ n := by
    have k : r ≤ n-r := nn0.symm ▸
      (show r ≤ Z P C from monoCount P (insert g P) C (Set.subset_insert _ _))
    linarith only [k]
  have hs2 : 2*s ≤ a := by
    have k : s ≤ Z (insert e P) C :=
      monoCount _ _ C (Set.insert_subset_insert (Set.subset_insert g P))
    rw [← aa] at k
    linarith only [k]
  have ht2 : 2*t ≤ b := by
    have k : t ≤ Z (insert f P) C :=
      monoCount _ _ C (Set.insert_subset_insert (Set.subset_insert g P))
    rw [← bb] at k
    linarith only [k]
  have hh2 : 2*h ≤ u := by
    have k : h ≤ Z (insert e (insert f P)) C :=
      monoCount _ _ C (Set.insert_subset_insert (Set.insert_subset_insert (Set.subset_insert g P)))
    rw [← uu] at k
    linarith only [k]
  have hp : r*h ≤ s*t := smaller C hc _ e f ⟨subg,sub,dg,he,hf,hne,exg,fxg,ec,fc⟩
  have hq : (n-r)*(u-h) ≤ (a-s)*(b-t) := by
    rw [nn0,uu,aa,bb]
    exact smaller C hc P e f ⟨hP,sub,dc,he,hf,hne,hep,hfp,ec,fc⟩
  have hs : n*s ≤ a*r := by
    have k : (n-r)*s ≤ (a-s)*r := by
      rw [nn0,aa]
      exact smaller C hc P e g ⟨hP,sub,dc,he,hB hg,eg,hep,gp,ec,gc⟩
    linarith only [k]
  have ht : n*t ≤ b*r := by
    have k : (n-r)*t ≤ (b-t)*r := by
      rw [nn0,bb]
      exact smaller C hc P f g ⟨hP,sub,dc,hf,hB hg,fg,hfp,gp,fc,gc⟩
    linarith only [k]
  have hl : a*h ≤ s*u := by
    have k : (a-s)*h ≤ (u-h)*s := by
      have j := smaller C hc (insert e P) f g
        ⟨Set.insert_subset he hP,sub,Set.disjoint_insert_left.mpr ⟨ec,dc⟩,hf,hB hg,fg,
          by simp [hne.symm,hfp],by simp [eg.symm,gp],fc,gc⟩
      rw [Set.insert_comm g e,Set.insert_comm f e,Set.insert_comm f e] at j
      rw [aa,uu]
      exact j
    linarith only [k]
  have hm : b*h ≤ t*u := by
    have k : (b-t)*h ≤ (u-h)*t := by
      have j := smaller C hc (insert f P) e g
        ⟨Set.insert_subset hf hP,sub,Set.disjoint_insert_left.mpr ⟨fc,dc⟩,he,hB hg,eg,
          by simp [hne,hep],by simp [fg.symm,gp],ec,gc⟩
      rw [Set.insert_comm g f] at j
      rw [bb,uu]
      exact j
    linarith only [k]
  have hs0 : 0 ≤ s := nn _ _
  have ht0 : 0 ≤ t := nn _ _
  have hh0 : 0 ≤ h := nn _ _
  have hr : 0 < r := by
    by_contra! neg
    have er : r = 0 := le_antisymm neg (nn _ _)
    have es : s = 0 := le_antisymm
      ((show s ≤ r from monoCount _ _ C (Set.subset_insert _ _)).trans neg) hs0
    have et : t = 0 := le_antisymm
      ((show t ≤ r from monoCount _ _ C (Set.subset_insert _ _)).trans neg) ht0
    have eh : h = 0 := le_antisymm
      ((show h ≤ t from monoCount _ _ C (Set.subset_insert _ _)).trans et.le) hh0
    rw [er,es,et,eh,sub_zero,sub_zero,sub_zero,sub_zero] at hq
    exact (not_le_of_gt fail) hq
  have sa : s ≤ a := by linarith only [hs2,hs0]
  have tb : t ≤ b := by linarith only [ht2,ht0]
  have hu' : h ≤ u := by linarith only [hh2,hh0]
  have rn : r < n := by linarith only [hr2,hr]
  obtain ⟨hx,hy,hl',hm',k₁,k₂,k₃,k₄⟩ :=
    pressure n a b u r s t h fail hr rn hs ht hl hm hp hq hs0 sa ht0 tb hh0 hu'
  have d : n * (a*b/n+1) - a*b ≤ n*u - a*b := by
    have k : a*b/n < u := Int.ediv_lt_of_lt_mul hn (by rwa [mul_comm u])
    exact sub_le_sub (mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt k) hn.le) le_rfl
  exact ⟨hr,hr2,hs2,ht2,hh2,hx,hy,hl',hm',
    (mul_le_mul_of_nonneg_left d (mul_nonneg hr.le (sub_nonneg.mpr rn.le))).trans k₁,
    (mul_le_mul_of_nonneg_left d (mul_nonneg hs0 (sub_nonneg.mpr sa))).trans k₂,
    (mul_le_mul_of_nonneg_left d (mul_nonneg ht0 (sub_nonneg.mpr tb))).trans k₃,
    (mul_le_mul_of_nonneg_left d (mul_nonneg hh0 (sub_nonneg.mpr hu'))).trans k₄⟩

private lemma partition (G : SimpleGraph V) (f : Sym2 V) (hf : f ∈ G.edgeSet) {S : Set (Sym2 V)} (hs : f ∉ S) :
    numForests G S = 2 * numForests G (insert f S) + {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧
      (fromEdgeSet F).IsAcyclic ∧ S ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard := by
  classical
  let marked (S : Set (Sym2 V)) :=
    {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}

  let ready (S : Set (Sym2 V)) :=
    {F : Set (Sym2 V) | F ∈ marked S ∧ f ∉ F ∧ (fromEdgeSet (insert f F)).IsAcyclic}

  let blocked (S : Set (Sym2 V)) :=
    {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        S ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}
  have ready_ncard :
      (ready S).ncard = numForests G (insert f S) := by
    change _ = (marked (insert f S)).ncard
    refine Set.ncard_congr (fun A _ ↦ insert f A) ?_ ?_ ?_
    · rintro A ⟨⟨ha, _, hsa⟩, _, hac⟩
      exact ⟨Set.insert_subset hf ha, hac,
        Set.insert_subset (Set.mem_insert _ _) (hsa.trans (Set.subset_insert _ _))⟩
    · intro A B hA hB heq
      ext x
      by_cases hx : x = f
      · subst x
        simp only [hA.2.1, hB.2.1]
      have h : x ∈ insert f A ↔ x ∈ insert f B := by rw [heq]
      simpa [hx] using h
    · rintro B ⟨hb, ac, hsb⟩
      have he : insert f (B \ {f}) = B := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (hsb (Set.mem_insert _ _))]
      refine ⟨B \ {f}, ⟨⟨Set.sdiff_subset.trans hb, ac.anti (fromEdgeSet_mono Set.sdiff_subset), ?_⟩,
        fun h ↦ h.2 rfl, he.symm ▸ ac⟩, he⟩
      intro x hx
      refine ⟨hsb (Set.mem_insert_of_mem _ hx), ?_⟩
      rintro rfl
      exact hs hx
  have eq : marked S =
      (marked (insert f S) ∪ ready S) ∪ blocked S := by
    ext A
    constructor
    · intro h
      by_cases hmem : f ∈ A
      · exact Or.inl (Or.inl ⟨h.1, h.2.1, Set.insert_subset hmem h.2.2⟩)
      by_cases hac : (fromEdgeSet (insert f A)).IsAcyclic
      · exact Or.inl (Or.inr ⟨h, hmem, hac⟩)
      exact Or.inr ⟨h.1, h.2.1, h.2.2, hmem, hac⟩
    · rintro ((h|h)|h)
      · exact ⟨h.1,h.2.1,(Set.subset_insert _ _).trans h.2.2⟩
      · exact h.1
      · exact ⟨h.1,h.2.1,h.2.2.1⟩
  have dis₁ : Disjoint (marked (insert f S)) (ready S) :=
    Set.disjoint_left.mpr (fun _ ha hb ↦ hb.2.1 (ha.2.2 (Set.mem_insert _ _)))
  have dis₂ : Disjoint (marked (insert f S) ∪ ready S) (blocked S) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (ha|ha) hb
    · exact hb.2.2.2.1 (ha.2.2 (Set.mem_insert _ _))
    · exact hb.2.2.2.2 ha.2.2
  change (marked S).ncard = _
  rw [eq, Set.ncard_union_eq dis₂, Set.ncard_union_eq dis₁, ready_ncard, two_mul]
  rfl

theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 V _ G e f _ he hf hne _ _ _ _
  let Z := fun (Q C : Set (Sym2 V)) =>
      ({F : Set (Sym2 V) | F ⊆ C ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard : ℤ)
  let B := G.edgeSet \ {e,f}
  have heb : e ∉ B := by simp [B]
  have hfb : f ∉ B := by simp [B]
  have ie : insert e (∅ : Set (Sym2 V)) = {e} := by ext; simp
  have jf : insert f (∅ : Set (Sym2 V)) = {f} := by ext; simp
  have hs : Z ∅ B * Z {e,f} B ≤ Z {e} B * Z {f} B :=
    by
      simpa only [ie,jf] using globalSign h1 h2 G ∅ B e f
        ⟨Set.empty_subset _,Set.sdiff_subset,Set.empty_disjoint _,he,hf,hne,by simp,by simp,heb,hfb⟩
  have heq : (G.edgeSet \ {e}) \ {f} = B := by ext; simp [B]; tauto
  have hfq : (G.edgeSet \ {f}) \ {e} = B := by ext; simp [B]; tauto
  have ee := splitCount ({e} : Set (Sym2 V)) (G.edgeSet \ {e}) f
    ⟨hf,by simpa using hne.symm⟩
  have ff := splitCount ({f} : Set (Sym2 V)) (G.edgeSet \ {f}) e
    ⟨he,by simpa using hne⟩
  have zz := splitCount (∅ : Set (Sym2 V)) G.edgeSet e he
  have tt := splitCount (∅ : Set (Sym2 V)) (G.edgeSet \ {e}) f
    ⟨hf,by simpa using hne.symm⟩
  have pair : insert f ({e} : Set (Sym2 V)) = {e,f} := Set.pair_comm f e
  dsimp only at ee ff zz tt
  rw [heq,pair] at ee
  rw [hfq] at ff
  rw [heq,jf] at tt
  rw [ie] at zz
  have bound : (numForests G {e,f} : ℤ)*numForests G ∅ ≤
      (numForests G {e} : ℤ)*numForests G {f} := by
    rw [initialCount G {e,f} (Set.insert_subset he (Set.singleton_subset_iff.mpr hf)),initialCount G ∅ (Set.empty_subset _),
        initialCount G {e} (Set.singleton_subset_iff.mpr he),initialCount G {f} (Set.singleton_subset_iff.mpr hf)]
    dsimp only
    rw [Set.sdiff_empty,zz,tt,ee,ff]
    change Z {e,f} B * ((Z ∅ B + Z {f} B) + (Z {e} B + Z {e,f} B)) ≤
      (Z {e} B + Z {e,f} B) * (Z {f} B + Z {e,f} B)
    linarith only [hs]
  have natBound : numForests G {e,f} * numForests G ∅ ≤
      numForests G {e} * numForests G {f} := by exact_mod_cast bound
  have p0 := partition G f hf (S := ∅) (by simp)
  have p1 := partition G f hf (S := {e}) (by simpa using hne.symm)
  rw [pair] at p1
  rw [jf] at p0
  rw [p0,p1] at natBound
  linarith only [natBound]

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1
