import OMAStatements.S_mo_125636_c2

/-!
# A solid lattice cone in infinite dimension fails regularity

Credit: @mjkang-estrella using OpenAI Codex (gpt-6.3-astra).
Source: https://mathoverflow.net/questions/125636
Exercise of Krasnosel'skii, Lifshits and Sobolev. Corrected statement
and the suggestion of using disjoint elements by @yhay81.

We order the space by the given cone. Call an order interval small if
it lies in some finite dimensional subspace. Below an interior point
there is a nonsmall interval. To split any such interval [0,y], pick x
in it off the line through y. Closedness gives two distinct scalars a,b
between 0 and 1 with a < b, neither multiple of y comparable to x.
The positive part of x - a y and the negative part of x - b y together
dominate (b - a)y, so one generates a nonsmall interval. At its own
cut the opposite part is nonzero and disjoint. Scale that part to fixed
norm, add it to the partial sum and keep the nonsmall interval in
reserve. This constructs a bounded increasing sequence with constant
positive step length. No representation theorem is required.
-/

namespace OMA.S_mo_125636_c2

open Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Set Filter Topology

section Ordered

variable [Lattice V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]

/-- The interval [0,y] lies in a finite dimensional subspace. -/
private def SmallInterval (y : V) : Prop :=
  ∃ P : Submodule ℝ V, FiniteDimensional ℝ P ∧ ∀ x, 0 ≤ x → x ≤ y → x ∈ P

private theorem small_of_cover {y f g : V} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {d : ℝ} (hd : 0 < d) (hcov : d • y ≤ f + g)
    (hfs : SmallInterval f) (hgs : SmallInterval g) : SmallInterval y := by
  obtain ⟨P,hP,hp⟩ := hfs
  obtain ⟨Q,hQ,hq⟩ := hgs
  refine ⟨P ⊔ Q, inferInstance, ?_⟩
  intro x hx hxy
  let t := d • x
  have ht : 0 ≤ t := smul_nonneg hd.le hx
  have htg : t ≤ f + g := (smul_le_smul_of_nonneg_left hxy hd.le).trans hcov
  have h1 : t ⊓ f ∈ P := hp _ (le_inf ht hf) inf_le_right
  have h2 : t - t ⊓ f ∈ Q := by
    apply hq _ (sub_nonneg.mpr inf_le_left)
    rw [sub_inf, sub_self]
    exact sup_le hg (sub_le_iff_le_add.mpr (by rw [add_comm]; exact htg))
  have hm : t ∈ P ⊔ Q := Submodule.mem_sup.mpr ⟨_,h1,_,h2,by abel⟩
  simpa only [t, inv_smul_smul₀ hd.ne'] using (P ⊔ Q).smul_mem d⁻¹ hm

private theorem large_interior (hV : ¬ FiniteDimensional ℝ V)
    {u : V} {r : ℝ} (hr : 0 < r)
    (hu' : ∀ z : V, ‖z‖ ≤ r → z ≤ u) : ¬ SmallInterval u := by
  rintro ⟨P,hP,hp⟩
  have hall (x : V) (hx : 0 ≤ x) : x ∈ P := by
    by_cases hz : x = 0
    · exact hz.symm ▸ P.zero_mem
    have ht : 0 < r / ‖x‖ := div_pos hr (norm_pos_iff.mpr hz)
    have he : ‖(r / ‖x‖) • x‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    have hm := hp _ (smul_nonneg ht.le hx) (hu' _ he.le)
    simpa only [inv_smul_smul₀ ht.ne'] using P.smul_mem (r / ‖x‖)⁻¹ hm
  apply hV
  apply FiniteDimensional.of_surjective P.subtype
  intro x
  have hx := P.sub_mem (hall x⁺ (posPart_nonneg x)) (hall x⁻ (negPart_nonneg x))
  rw [posPart_sub_negPart] at hx
  exact ⟨⟨x,hx⟩,rfl⟩

omit [IsOrderedModule ℝ V] in
private theorem cut_points (hc : IsClosed {z : V | 0 ≤ z})
    {x y : V} (hx : 0 ≤ x) (hxy : x ≤ y) (hn : x ∉ Submodule.span ℝ {y}) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ¬ a • y ≤ x ∧ ¬ x ≤ b • y := by
  let A := {t : ℝ | t • y ≤ x}
  let B := {t : ℝ | x ≤ t • y}
  have ha : IsClosed A := by
    simpa only [A,Set.preimage_ofPred_eq,sub_nonneg] using
      hc.preimage (show Continuous (fun t : ℝ => x - t • y) by fun_prop)
  have hb : IsClosed B := by
    simpa only [B,Set.preimage_ofPred_eq,sub_nonneg] using
      hc.preimage (show Continuous (fun t : ℝ => t • y - x) by fun_prop)
  have h0 : 0 ∈ A := by simpa [A] using hx
  have h1 : 1 ∈ B := by simpa [B] using hxy
  have hmiss : ¬ Set.Icc (0:ℝ) 1 ⊆ A ∪ B := by
    intro h
    obtain ⟨t,_,ht,ht'⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc A B ha hb h
      ⟨0,left_mem_Icc.mpr zero_le_one,h0⟩ ⟨1,right_mem_Icc.mpr zero_le_one,h1⟩
    exact hn (Submodule.mem_span_singleton.mpr ⟨t,le_antisymm ht ht'⟩)
  obtain ⟨a,haI,haU⟩ := Set.not_subset.mp hmiss
  have hna : a ∉ A := fun h => haU (Or.inl h)
  have hnb : a ∉ B := fun h => haU (Or.inr h)
  have halt : a < 1 := haI.2.lt_of_ne (fun h => hnb (h.symm ▸ h1))
  have hne : Bᶜ ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds (hb.isOpen_compl.mem_nhds hnb)
  obtain ⟨b,hb',hba,hb1⟩ := Filter.nonempty_of_mem (Filter.inter_mem hne (Ioo_mem_nhdsGT halt))
  exact ⟨a,b,haI.1,hba,hb1.le,hna,hb'⟩

private theorem large_split (hc : IsClosed {z : V | 0 ≤ z}) {y : V}
    (hy : 0 ≤ y) (hl : ¬ SmallInterval y) :
    ∃ f g : V, 0 ≤ f ∧ f ≠ 0 ∧ f ≤ y ∧ 0 ≤ g ∧ g ≤ y ∧ f ⊓ g = 0 ∧ ¬ SmallInterval g := by
  have hex : ∃ x : V, 0 ≤ x ∧ x ≤ y ∧ x ∉ Submodule.span ℝ {y} := by
    by_contra! hn
    exact hl ⟨_, FiniteDimensional.span_singleton ℝ y,hn⟩
  obtain ⟨x,hx,hxy,hxn⟩ := hex
  obtain ⟨a,b,ha,hab,hb,han,hbn⟩ := cut_points hc hx hxy hxn
  have hpart (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      (x - t • y)⁺ ≤ y ∧ (x - t • y)⁻ ≤ y := by
    have ht1 : t • y ≤ y := by simpa using smul_le_smul_of_nonneg_right ht' hy
    rw [posPart_def, negPart_def, neg_sub]
    exact ⟨sup_le ((sub_le_self _ (smul_nonneg ht hy)).trans hxy) hy,
      sup_le ((sub_le_self _ hx).trans ht1) hy⟩
  have hpa := hpart a ha (hab.le.trans hb)
  have hpb := hpart b (ha.trans hab.le) hb
  have han' : (x - a • y)⁻ ≠ 0 := by
    intro h
    apply han
    apply sub_nonpos.mp
    rw [negPart_def, neg_sub] at h
    exact le_sup_left.trans h.le
  have hbn' : (x - b • y)⁺ ≠ 0 := by
    intro h
    apply hbn
    apply sub_nonpos.mp
    exact (show x - b • y ≤ (x - b • y)⁺ from le_sup_left).trans h.le
  by_cases hs : SmallInterval (x - a • y)⁺
  · refine ⟨_,_,posPart_nonneg _,hbn',hpb.1,negPart_nonneg _,hpb.2,
      posPart_inf_negPart_eq_zero _,?_⟩
    intro ht
    apply hl
    refine small_of_cover (posPart_nonneg _) (negPart_nonneg _) (sub_pos.mpr hab) ?_ hs ht
    calc
      (b - a) • y = (x - a • y) + -(x - b • y) := by rw [sub_smul]; abel
      _ ≤ _ := add_le_add le_sup_left le_sup_left
  · exact ⟨_,_,negPart_nonneg _,han',hpa.2,posPart_nonneg _,hpa.1,
      (inf_comm _ _).trans (posPart_inf_negPart_eq_zero _),hs⟩

private theorem scale_inf {x y : V} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ⊓ y = 0)
    {a : ℝ} (ha : 0 < a) : (a • x) ⊓ y = 0 := by
  have ht : 0 ≤ (a • x) ⊓ y := le_inf (smul_nonneg ha.le hx) hy
  refine le_antisymm ?_ ht
  rcases le_total a 1 with h|h
  · have h1 : a • x ≤ x := by simpa using smul_le_smul_of_nonneg_right h hx
    exact (le_inf (inf_le_left.trans h1) inf_le_right).trans hxy.le
  · have hinv : 0 < a⁻¹ := by positivity
    have h1 := smul_le_smul_of_nonneg_left
      (show (a • x) ⊓ y ≤ a • x from inf_le_left) hinv.le
    rw [inv_smul_smul₀ ha.ne'] at h1
    have h2 : a⁻¹ • y ≤ y := by
      simpa using smul_le_smul_of_nonneg_right (inv_le_one_of_one_le₀ h) hy
    have h3 := (le_inf h1 ((smul_le_smul_of_nonneg_left inf_le_right hinv.le).trans h2)).trans hxy.le
    simpa only [smul_inv_smul₀ ha.ne', smul_zero] using smul_le_smul_of_nonneg_left h3 ha.le

private def Extendible (u x : V) : Prop :=
  0 ≤ x ∧ x ≤ u ∧ ∃ y : V, 0 ≤ y ∧ x ⊓ y = 0 ∧ ¬ SmallInterval y

private theorem extend (hc : IsClosed {z : V | 0 ≤ z}) {u x : V}
    {r : ℝ} (hr : 0 < r) (hu : ∀ z : V, ‖z‖ ≤ r → z ≤ u)
    (hx : Extendible u x) : ∃ z, Extendible u z ∧ x ≤ z ∧ ‖z-x‖ = r := by
  obtain ⟨hx,hxu,y,hy,hxy,hly⟩ := hx
  obtain ⟨f,g,hf,hf',hfy,hg,hgy,hfg,hlg⟩ := large_split hc hy hly
  let a : ℝ := r / ‖f‖
  have ha : 0 < a := div_pos hr (norm_pos_iff.mpr hf')
  have hn : ‖a • f‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact div_mul_cancel₀ r (norm_ne_zero_iff.mpr hf')
  have hxf : f ⊓ x = 0 :=
    le_antisymm ((le_inf inf_le_right (inf_le_left.trans hfy)).trans hxy.le) (le_inf hf hx)
  have hxg : x ⊓ g = 0 :=
    le_antisymm ((le_inf inf_le_left (inf_le_right.trans hgy)).trans hxy.le) (le_inf hx hg)
  have hsum : (a • f) ⊔ x = a • f + x := by
    simpa only [scale_inf hf hx hxf ha, zero_add] using inf_add_sup (a • f) x
  refine ⟨(a • f) ⊔ x, ⟨hx.trans le_sup_right, sup_le (hu _ hn.le) hxu,
    g,hg,?_,hlg⟩,le_sup_right,?_⟩
  · let : DistribLattice V := AddCommGroup.toDistribLattice V
    rw [inf_sup_right, scale_inf hf hg hfg ha, hxg, sup_idem]
  · rw [hsum,add_sub_cancel_right,hn]

private theorem impossible (hV : ¬ FiniteDimensional ℝ V)
    (hc : IsClosed {z : V | 0 ≤ z}) {u : V} (hu : 0 ≤ u)
    {r : ℝ} (hr : 0 < r) (hb : ∀ z : V, ‖z‖ ≤ r → z ≤ u)
    (reg : ∀ x : ℕ → V, (∀ n, x n ≤ x (n+1)) → (∀ n, x n ≤ u) →
      ∃ l, Tendsto x atTop (𝓝 l)) : False := by
  have hz : Extendible u 0 :=
    ⟨le_rfl,hu,u,hu,inf_eq_left.mpr hu,large_interior hV hr hb⟩
  let S := {z : V // Extendible u z}
  have hh (x : S) : ∃ z : S, x.val ≤ z.val ∧ ‖z.val - x.val‖ = r := by
    obtain ⟨z,hz',h⟩ := extend hc hr hb x.property
    exact ⟨⟨z,hz'⟩,h⟩
  choose step hs using hh
  let seq : ℕ → S := Nat.rec ⟨0,hz⟩ (fun _ x => step x)
  let x : ℕ → V := fun n => (seq n).val
  have hstep (n : ℕ) : x n ≤ x (n+1) ∧ ‖x (n+1) - x n‖ = r := hs (seq n)
  obtain ⟨l,hl⟩ := reg x (fun n => (hstep n).1) (fun n => (seq n).property.2.1)
  have hlim : Tendsto (fun n => ‖x (n+1) - x n‖) atTop (𝓝 ‖l-l‖) :=
    ((hl.comp (tendsto_add_atTop_nat 1)).sub hl).norm
  have he : (fun n => ‖x (n+1) - x n‖) = fun _ => r := funext fun n => (hstep n).2
  rw [he, sub_self, norm_zero] at hlim
  exact hr.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

end Ordered

private abbrev coneOrder (C : Set V) (hc : IsCone C) : PartialOrder V where
  le x y := y - x ∈ C
  le_refl x := by
    rw [sub_self]
    have h : (0:V) ∈ C ∩ -C := by rw [hc.2.2.1]; exact Set.mem_singleton _
    exact h.1
  le_trans x y z h k := by
    change y - x ∈ C at h
    change z - y ∈ C at k
    simpa using hc.2.2.2 _ k _ h
  le_antisymm x y h k := by
    have ht : y - x ∈ C ∩ -C := ⟨h, Set.mem_neg.mpr (by rw [neg_sub]; exact k)⟩
    rw [hc.2.2.1, Set.mem_singleton_iff, sub_eq_zero] at ht
    exact ht.symm

private theorem result : ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    ¬ FiniteDimensional ℝ V →
    ∀ C : Set V, IsCone C → Solid C → Minihedral C → ¬ Regular C := by
  intro W _ _ _ hinf C hc hsol hmini hreg
  let : PartialOrder W := coneOrder C hc
  have le_iff (x y : W) : x ≤ y ↔ y - x ∈ C := Iff.rfl
  have zero_iff (y : W) : 0 ≤ y ↔ y ∈ C := by rw [le_iff, sub_zero]
  let : IsOrderedAddMonoid W := by
    refine { add_le_add_left := ?_ }
    intro a b hab c
    rw [le_iff, add_sub_add_right_eq_sub]
    exact hab
  let : IsOrderedModule ℝ W := by
    refine { smul_le_smul_of_nonneg_left := ?_,smul_le_smul_of_nonneg_right := ?_ }
    · intro a ha x y hxy
      rw [le_iff, ← smul_sub]
      exact hc.2.1 a ha _ hxy
    · intro x hx a b hab
      rw [le_iff, ← sub_smul]
      exact hc.2.1 _ (sub_nonneg.mpr hab) _ ((zero_iff x).mp hx)
  have hs (a b : W) : ∃ z, IsLUB ({a,b} : Set W) z :=
    hmini _ (Set.finite_singleton b |>.insert a) (Set.insert_nonempty a {b})
  choose s hs using hs
  have hi (a b : W) : IsGLB ({a,b} : Set W) (-s (-a) (-b)) := by
    simpa using (hs (-a) (-b)).neg
  let : Lattice W := Lattice.ofIsLUBofIsGLB s (fun a b => -s (-a) (-b)) hs hi
  have hcl : IsClosed {z : W | 0 ≤ z} := by simpa only [zero_iff,Set.ofPred_mem_eq] using hc.1
  obtain ⟨u,hu⟩ := hsol
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hu' : 0 ≤ u := (zero_iff u).mpr (interior_subset hu)
  refine impossible hinf hcl hu' (half_pos hr) ?_ (fun x hx hb' => hreg x u hx hb')
  intro z hz
  apply hb
  rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact hz.trans_lt (half_lt_self hr)

end OMA.S_mo_125636_c2

theorem OMA.solution : type_of% @OMA.S_mo_125636_c2.main := by
  exact OMA.S_mo_125636_c2.result
