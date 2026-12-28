import OMAReductions.R_mo_396784_R1
import Mathlib

-- Credit: @GusEllerm

/-!
# Proof of `mo-396784.R1.H2`

`κ` is the least size of a family of members of the σ-ideal `I` whose union is not in `I`, and
`g` is such a family, reindexed by `κ.out`. Choosing for each point `x` of `⋃ i, g i` an index
`π x` with `x ∈ g (π x)`, the ideal `J = {E | π⁻¹(E) ∈ I}` on `κ.out` is `κ`-complete, proper,
contains the sets of size `< κ` and is c.c.c. (by countable density of `I`). With a well-order of
type `κ.ord` on `κ.out` this gives regularity, and Ulam's matrix shows `κ` is not a successor.
`J` is atomless since `κ ≤ 𝔠`, and countably dense by Zorn's lemma and c.c.c.
-/

open OMA.S_mo_396784 Cardinal Set Order in
theorem OMA.solution : OMA.R_mo_396784_R1.H2 :=
by
  intro I hu hm hU hat ⟨A, hA, hd⟩
  have h0 : ∅ ∈ I := by
    obtain ⟨n, hn⟩ := hd _ hu
    simpa using hn
  have h1 (x : CantorSpace) : {x} ∈ I := by_contra fun h => by
    obtain ⟨t, ht, h1, h2⟩ := hat _ h
    rcases subset_singleton_iff_eq.1 ht with rfl | rfl
    exacts [h1 h0, h2 (by simpa)]
  have hs : ⋃ x : CantorSpace, {x} ∉ I := by rwa [iUnion_of_singleton]
  obtain ⟨κ, ⟨K, g, hK, hg, hgX⟩, hmin⟩ := wellFounded_lt.has_min
    {μ | ∃ (ι : Type) (g : ι → Set CantorSpace), #ι = μ ∧
      (∀ i, g i ∈ I) ∧ ⋃ i, g i ∉ I} ⟨_, _, _, rfl, h1, hs⟩
  have hcomp (ι : Type) (h : #ι < κ) (f : ι → Set CantorSpace) (hf : ∀ i, f i ∈ I) :
      ⋃ i, f i ∈ I :=
    by_contra fun h' => hmin _ ⟨ι, f, rfl, hf, h'⟩ h
  have hle : κ ≤ #CantorSpace := le_of_not_gt fun h => hs (hcomp _ h _ h1)
  have h2 : ℵ₀ < κ := lt_of_not_ge fun h => by
    have := mk_le_aleph0_iff.1 (hK.trans_le h)
    have := Encodable.ofCountable K
    exact hgX (Encodable.iUnion_decode₂ g ▸ hU _ fun _ =>
      Encodable.iUnion_decode₂_cases (C := (· ∈ I)) h0 hg)
  have hun (s t) (hs : s ∈ I) (ht : t ∈ I) : s ∪ t ∈ I := by
    rw [union_eq_iUnion]
    exact hcomp _ ((lt_aleph0_of_finite _).trans h2) _ (Bool.forall_bool.2 ⟨ht, hs⟩)
  obtain ⟨o⟩ : Nonempty (κ.out ≃ K) := Cardinal.eq.1 (by simp [hK])
  choose π hπ using fun x : ⋃ i, g (o i) => mem_iUnion.1 x.2
  let P (E : Set κ.out) : Set CantorSpace := (↑) '' (π ⁻¹' E)
  let J : Set (Set κ.out) := P ⁻¹' I
  have hPd {s t : Set κ.out} (h : Disjoint s t) : Disjoint (P s) (P t) :=
    disjoint_image_of_injective Subtype.val_injective (h.preimage _)
  have hJu : ⊤ ∉ J := fun h =>
    hgX (o.surjective.iUnion_comp g ▸ hm (⋃ i, g (o i)) (P ⊤) (fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩) h)
  have hJd (s t) (h : s ⊆ t) (ht : t ∈ J) : s ∈ J := hm _ _ (image_mono (preimage_mono h)) ht
  have hJc (ι : Type) (h : #ι < κ) (f : ι → Set κ.out) (hf : ∀ i, f i ∈ J) :
      ⋃ i, f i ∈ J := by
    show P _ ∈ I
    simp only [P, preimage_iUnion, image_iUnion]
    exact hcomp ι h _ hf
  have hJun (s t) (hs : s ∈ J) (ht : t ∈ J) : s ∪ t ∈ J := by
    show P _ ∈ I
    simp only [P, preimage_union, image_union]
    exact hun _ _ hs ht
  have hJ1 (i : κ.out) : {i} ∈ J :=
    hm _ (g (o i)) (by rintro _ ⟨x, rfl, rfl⟩; exact hπ x) (hg _)
  have hJs (E : Set κ.out) (h : #E < κ) : E ∈ J := by
    simpa using hJc E h _ fun x => hJ1 x
  have hccc {ι : Type} (F : ι → Set κ.out) (hF : ∀ i, F i ∉ J)
      (h : Pairwise fun i j => Disjoint (F i) (F j)) : Countable ι := by
    choose φ hφ using fun i => hd (P (F i)) (hF i)
    refine ⟨φ, fun i j hij => by_contra fun hne => hA (φ i) ?_⟩
    have := hun _ _ (hφ i) (hij ▸ hφ j)
    rwa [← sdiff_inter, (hPd (h hne)).inter_eq, sdiff_empty] at this
  obtain ⟨_, _, ho⟩ := exists_ord_eq_type_lt κ.out
  have hIic (x : κ.out) : Iic x ∈ J :=
    hJs _ ((mk_Iic_lt x ho (by simpa using h2.le)).trans_eq (mk_out κ))
  have hreg : κ.IsRegular := by
    have : κ ≤ Order.cof κ.out := le_cof_iff.2 fun s hs => le_of_not_gt fun h => by
      refine hJu (hJd _ _ (fun i _ => ?_) (hJc s h _ fun y => hIic y))
      obtain ⟨y, hy, h'⟩ := hs i
      exact mem_iUnion.2 ⟨⟨y, hy⟩, h'⟩
    exact ⟨h2.le, by simpa [← Ordinal.cof_type, ← ho] using this⟩
  have hlim : IsSuccLimit κ := Cardinal.isSuccLimit_iff.2 ⟨hreg.ne_zero,
    isSuccPrelimit_of_succ_ne fun μ hμ => by
    have hμ' : μ < κ := (lt_succ μ).trans_eq hμ
    have hf (γ : κ.out) : Nonempty (Iio γ ↪ μ.out) := by
      rw [← le_def, mk_out, ← lt_succ_iff, hμ]
      exact (mk_Iio_lt γ ho).trans_eq (mk_out κ)
    let U (a : μ.out) (b : κ.out) : Set κ.out := {γ | ∃ h : b < γ, (hf γ).some ⟨b, h⟩ = a}
    have hα (b) : ∃ a, U a b ∉ J := by
      by_contra! h
      refine hJu (hJd _ _ (fun i _ => ?_)
        (hJun _ _ (hJc _ ((mk_out μ).trans_lt hμ') _ h) (hIic b)))
      rcases le_or_gt i b with h' | h'
      exacts [Or.inr h', Or.inl (mem_iUnion.2 ⟨_, h', rfl⟩)]
    choose α hα using hα
    have := mk_le_mk_mul_of_mk_preimage_le α (c := ℵ₀) fun a => by
      have : Countable (α ⁻¹' {a}) := hccc (fun b : α ⁻¹' {a} => U a b)
        (fun b h => hα b (by rwa [show α b = a from b.2]))
        fun b c h => disjoint_left.2 fun γ ⟨_, e⟩ ⟨_, e'⟩ =>
          h (Subtype.ext (Subtype.mk.inj ((hf γ).some.injective (e.trans e'.symm))))
      exact mk_le_aleph0
    simp only [mk_out] at this
    exact this.not_gt (mul_lt_of_lt h2.le hμ' h2)⟩
  have hJa (E : Set κ.out) (hE : E ∉ J) : ∃ T ⊆ E, T ∉ J ∧ E \ T ∉ J := by
    by_contra! h
    obtain ⟨ι⟩ : Nonempty (κ.out ↪ CantorSpace) := (le_def _ _).1 ((mk_out _).trans_le hle)
    have hb (n) : ∃ b, {i ∈ E | ι i n ≠ b} ∈ J := by
      by_cases hn : {i ∈ E | ι i n ≠ false} ∈ J
      · exact ⟨_, hn⟩
      · refine ⟨true, hJd _ _ (fun i h' => ?_) (h _ (sep_subset _ _) hn)⟩
        exact ⟨h'.1, fun h'' => h''.2 (by simpa using h'.2)⟩
    choose b hb using hb
    refine hE (hJd _ _ (fun i hi => ?_) (hJun _ _ (hJc ℕ (by simpa) _ hb)
      (hJs _ (((finite_singleton b).preimage ι.injective.injOn).lt_aleph0.trans h2))))
    by_cases h' : ι i = b
    · exact Or.inr h'
    obtain ⟨n, hn⟩ := Function.ne_iff.1 h'
    exact Or.inl (mem_iUnion.2 ⟨n, hi, hn⟩)
  have hB (n) : ∃ B : Set κ.out, A n ∩ P Bᶜ ∈ I ∧ ∀ E, A n \ P E ∈ I → B \ E ∈ J := by
    obtain ⟨M, hM⟩ := zorn_subset
      {M : Set (Set κ.out) | (∀ D ∈ M, D ∉ J ∧ A n ∩ P D ∈ I) ∧ M.Pairwise Disjoint}
      fun C hC h => ⟨⋃₀ C, ⟨fun D ⟨M, hM, hD⟩ => (hC hM).1 D hD,
        (pairwise_sUnion h.directedOn).2 fun M hM => (hC hM).2⟩, fun _ => subset_sUnion_of_mem⟩
    have := hccc (fun D : M => D.1) (fun D => (hM.1.1 _ D.2).1) hM.1.2.subtype
    refine ⟨(⋃₀ M)ᶜ, ?_, fun E hE => by_contra fun hn => ?_⟩
    · rw [compl_compl, sUnion_eq_iUnion]
      simp only [P, preimage_iUnion, image_iUnion, inter_iUnion]
      exact hcomp M (mk_le_aleph0.trans_lt h2) _ fun D => (hM.1.1 _ D.2).2
    have hD (D) (h : D ∈ M) : Disjoint ((⋃₀ M)ᶜ \ E) D :=
      disjoint_compl_left.mono sdiff_subset (subset_sUnion_of_mem h)
    have : (⋃₀ M)ᶜ \ E ∈ M := hM.mem_of_prop_insert
      ⟨forall_mem_insert.2 ⟨⟨hn, hm _ (A n \ P E)
          (fun x hx => ⟨hx.1, disjoint_left.1 (hPd disjoint_sdiff_left) hx.2⟩) hE⟩, hM.1.1⟩,
        hM.1.2.insert_of_symm fun D h _ => hD D h⟩
    exact hn (disjoint_self.1 (hD _ this) ▸ hJs ∅ (by simpa using hreg.pos))
  choose B hB hB' using hB
  have hpos (n E) (hE : A n \ P E ∈ I) : B n ∉ J := fun h => by
    refine hA n (hm _ _ (fun x hx => ?_) (hun _ _ (hun _ _ hE (hB n)) h))
    by_cases hxE : x ∈ P E
    · obtain ⟨y, -, rfl⟩ := hxE
      by_cases hy : π y ∈ B n
      exacts [Or.inr ⟨y, hy, rfl⟩, Or.inl (Or.inr ⟨hx, y, hy, rfl⟩)]
    · exact Or.inl (Or.inl ⟨hx, hxE⟩)
  classical
  refine ⟨κ, J, h2, hreg, hlim, hle.trans_eq (by simp), hJu, hJd, hJc, hJa,
    fun n => if B n ∈ J then ⊤ else B n,
    fun n => by dsimp only; split_ifs <;> assumption, fun E hE => ?_⟩
  obtain ⟨n, hn⟩ := hd _ hE
  exact ⟨n, by simp only [if_neg (hpos n E hn)]; exact hB' n E hn⟩
