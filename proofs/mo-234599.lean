import OMAStatements.S_mo_234599

open Set TopologicalSpace OMA.S_mo_234599

-- 在 s 的相对拓扑中应用 Baire 定理，找到一块与闭集局部重合的非空部分。
private theorem closedPiece {s : Set ℝ} (hne : s.Nonempty)
    (hs : IsGδ s) (hc : IsGδ sᶜ) :
    ∃ U K : Set ℝ, IsOpen U ∧ IsClosed K ∧ (s ∩ U).Nonempty ∧ s ∩ U = K ∩ U := by
  let : Nonempty s := hne.to_subtype
  let : BaireSpace s := hs.baireSpace_of_t2Space_locallyCompactSpace
  obtain ⟨V, hV, he⟩ := hc.eq_iInter_nat
  let K : ℕ → Set ℝ := fun n => (V n)ᶜ
  have hK : (⋃ n, K n) = s := by
    dsimp only [K]
    rw [← compl_iInter, ← he, compl_compl]
  let A : ℕ → Set s := fun n => Subtype.val ⁻¹' K n
  have hclosed : ∀ n, IsClosed (A n) :=
    fun n => (hV n).isClosed_compl.preimage continuous_subtype_val
  have hcover : (⋃ n, A n) = univ := by
    dsimp only [A]
    rw [← preimage_iUnion, hK]
    exact eq_univ_of_forall fun x => x.property
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨U, hU, hu⟩ := isOpen_induced_iff.mp (isOpen_interior (s := A n))
  have hxU : x.val ∈ U := by
    change x ∈ (Subtype.val : s → ℝ) ⁻¹' U
    rwa [hu]
  refine ⟨U, K n, hU, (hV n).isClosed_compl, ⟨x.val, x.property, hxU⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨hys, hyU⟩
    have hy : (⟨y, hys⟩ : s) ∈ interior (A n) := by
      rw [← hu]
      exact hyU
    exact ⟨show (⟨y, hys⟩ : s) ∈ A n from interior_subset hy, hyU⟩
  · rintro ⟨hyk, hyU⟩
    exact ⟨hK ▸ mem_iUnion.mpr ⟨n, hyk⟩, hyU⟩

-- 只需证明有可用的区间，构造代表元时不依赖闭集覆盖的选取。
private theorem representative_mem {s : Set ℝ} (hne : s.Nonempty)
    (hs : IsGδ s) (hc : IsGδ sᶜ) : representative s ∈ s := by
  obtain ⟨U, K, hU, hK, ⟨x, hxs, hxU⟩, he⟩ := closedPiece hne hs hc
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hxU)
  obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hax
  obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
  let I : Set ℝ := Icc (p : ℝ) (q : ℝ)
  have hI : I ⊆ U := fun _ hy => hab ⟨hap.trans_le hy.1, hy.2.trans_lt hqb⟩
  have hEq : s ∩ I = K ∩ I := by
    calc
      s ∩ I = (s ∩ U) ∩ I := by rw [inter_assoc, inter_eq_self_of_subset_right hI]
      _ = K ∩ I := by rw [he, inter_assoc, inter_eq_self_of_subset_right hI]
  let good := {k : ℕ | (s ∩ ratInterval k).Nonempty ∧ IsClosed (s ∩ ratInterval k)}
  have hgood : good.Nonempty := by
    let k := Denumerable.eqv (ℚ × ℚ) (p, q)
    have hk : ratInterval k = I := by simp [ratInterval, k, I]
    refine ⟨k, ?_⟩
    change (s ∩ ratInterval k).Nonempty ∧ IsClosed (s ∩ ratInterval k)
    rw [hk]
    refine ⟨⟨x, hxs, hpx.le, hxq.le⟩, ?_⟩
    rw [hEq]
    exact hK.inter isClosed_Icc
  obtain ⟨hne', hcl⟩ := Nat.sInf_mem hgood
  have hb : BddBelow (s ∩ ratInterval (sInf good)) :=
    ⟨((Denumerable.eqv (ℚ × ℚ)).symm (sInf good)).1, fun _ hy => hy.2.1⟩
  exact (hcl.csInf_mem hne' hb).1

theorem OMA.solution : type_of% @OMA.S_mo_234599.main := by
  intro E F
  constructor
  · intro f hf
    let g : Quotient E → Quotient F := Quotient.map' f (fun x y => (hf x y).mp)
    have hg : Function.Injective g := by
      intro a b
      refine Quotient.inductionOn₂' a b ?_
      intro x y h
      exact Quotient.sound ((hf x y).mpr (Quotient.exact h))
    exact ⟨⟨g, hg⟩, fun _ => rfl⟩
  · intro hF j
    let f := fun x => representative {y | Quotient.mk F y = j (Quotient.mk E x)}
    have lift : ∀ x, Quotient.mk F (f x) = j (Quotient.mk E x) := by
      intro x
      let q := j (Quotient.mk E x)
      exact representative_mem (s := {y | Quotient.mk F y = q})
        (Quotient.mk_surjective q) (hF q).1 (hF q).2
    refine ⟨lift, ?_⟩
    intro x y
    change E.r x y ↔ F.r (f x) (f y)
    rw [← Quotient.eq, ← Quotient.eq, lift, lift, j.injective.eq_iff]
