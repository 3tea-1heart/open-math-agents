import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- The two-state rank argument is motivated by work on paired states in Barnette’s conjecture.
https://github.com/openai/math/tree/main/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026 -/
open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
/- A rank-two term in a generic alternating form has two adjacent positions.
The arguments use only additive changes of coordinates preserving orthogonality. -/
namespace Gillibert.Clique.Polar
open LinearMap Module
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]

theorem radical {B : BilinForm K V} {v : V} :
    v ∈ B.ker ↔ ∀ w, B v w = 0 := by
  rw [mem_ker]
  exact ⟨fun h w => LinearMap.congr_fun h w,fun h => LinearMap.ext h⟩

theorem ker_le {B : BilinForm K V} (alt : B.IsAlt) (J : Submodule K V) :
    B.ker ≤ B.orthogonal J := by
  intro v hv
  exact BilinForm.mem_orthogonal_iff.mpr (fun w _ => alt.eq_iff.mpr (radical.mp hv w))

structure Transfer (B C : BilinForm K V) (Q : E → BilinForm K V) (σ : E ≃ E)
    (t : V ≃+ V) : Prop where
  zero : ∀ v w, B v w = 0 ↔ C (t v) (t w) = 0
  core : ∀ i v, v ∈ (Q i).ker ↔ t v ∈ (Q (σ i)).ker

variable {B C : BilinForm K V} {Q : E → BilinForm K V} {σ : E ≃ E} {t : V ≃+ V}

theorem Transfer.ker (h : Transfer B C Q σ t) (v : V) :
    v ∈ B.ker ↔ t v ∈ C.ker := by
  rw [radical,radical]
  constructor
  · intro hv w
    obtain ⟨y,rfl⟩ := t.surjective w
    exact (h.zero v y).mp (hv y)
  · exact fun hv y => (h.zero v y).mpr (hv (t y))

theorem Transfer.sup (h : Transfer B C Q σ t) (i : E) (v : V) :
    v ∈ B.ker ⊔ (Q i).ker ↔ t v ∈ C.ker ⊔ (Q (σ i)).ker := by
  rw [Submodule.mem_sup,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,(h.ker x).mp hx,_,(h.core i y).mp hy,(map_add _ _ _).symm⟩
  · rintro ⟨x,hx,y,hy,eq⟩
    obtain ⟨a,rfl⟩ := t.surjective x
    obtain ⟨b,rfl⟩ := t.surjective y
    exact ⟨_,(h.ker a).mpr hx,_,(h.core i b).mpr hy,t.injective ((map_add _ _ _).trans eq)⟩

theorem Transfer.orth (h : Transfer B C Q σ t) (i : E) (v : V) :
    v ∈ B.orthogonal (Q i).ker ↔ t v ∈ C.orthogonal (Q (σ i)).ker := by
  rw [BilinForm.mem_orthogonal_iff,BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv w hw
    obtain ⟨y,rfl⟩ := t.surjective w
    exact (h.zero _ _).mp (hv _ ((h.core i y).mpr hw))
  · exact fun hv y hy => (h.zero _ _).mpr (hv _ ((h.core i y).mp hy))

structure Regular (B : BilinForm K V) (Q : E → BilinForm K V) : Prop where
  alt : B.IsAlt
  altQ : ∀ i, (Q i).IsAlt
  codim : ∀ i, finrank K (Q i).ker + 2 = finrank K V
  active : ∀ i, ¬B.ker ≤ (Q i).ker
  shift : ∀ i, ∃ t, Transfer B (B + Q i) Q (Equiv.refl E) t

variable [FiniteDimensional K V]

theorem polar_twice (alt : B.IsAlt) (J : Submodule K V) :
    B.orthogonal (B.orthogonal J) = B.ker ⊔ J := by
  have hh : B.ker ⊔ J ≤ B.orthogonal (B.orthogonal J) := by
    refine sup_le (ker_le alt _) ?_
    intro x hx
    exact BilinForm.mem_orthogonal_iff.mpr (fun y hy =>
      alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp hy x hx))
  apply (Submodule.eq_of_le_of_finrank_le hh _).symm
  have a := BilinForm.finrank_add_finrank_orthogonal' (B := B) J
  have b := BilinForm.finrank_add_finrank_orthogonal' (B := B) (B.orthogonal J)
  rw [inf_eq_right.mpr (ker_le alt _)] at b
  rw [sup_comm]
  have c := Submodule.finrank_sup_add_finrank_inf_eq J B.ker
  omega

theorem Regular.polar (h : Regular B Q) (i : E) :
    B.orthogonal (Q i).ker = B.ker ⊔ (B + Q i).ker ∧
      finrank K (B.orthogonal (Q i).ker) = finrank K B.ker + 1 := by
  have le : B.ker ⊔ (B + Q i).ker ≤ B.orthogonal (Q i).ker := by
    refine sup_le (ker_le h.alt _) ?_
    intro v hv
    apply BilinForm.mem_orthogonal_iff.mpr
    intro w hw
    have hh := (h.alt.add (h.altQ i)).eq_iff.mpr (radical.mp hv w)
    change B w v + Q i w v = 0 at hh
    rwa [radical.mp hw v,add_zero] at hh
  have lt : B.ker < B.ker ⊔ (B + Q i).ker := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro hn
    obtain ⟨t,ht⟩ := h.shift i
    apply h.active i
    intro x hx
    have k := (ht.ker x).mp hx
    have l := hn (Submodule.mem_sup_right k)
    apply (ht.core i x).mpr
    apply radical.mpr
    intro y
    have hh := radical.mp k y
    change B (t x) y + Q i (t x) y = 0 at hh
    rw [radical.mp l y,zero_add] at hh
    exact hh
  have lo := Submodule.finrank_lt_finrank_of_lt lt
  have hi := Submodule.finrank_mono le
  have hk : (Q i).ker ⊓ B.ker < B.ker :=
    lt_of_le_not_ge inf_le_right (fun k => h.active i (k.trans inf_le_left))
  have hr := Submodule.finrank_lt_finrank_of_lt hk
  have hf := BilinForm.finrank_add_finrank_orthogonal' (B := B) (Q i).ker
  have := h.codim i
  exact ⟨(Submodule.eq_of_le_of_finrank_le le (by omega)).symm,by omega⟩

theorem Regular.plane (h : Regular B Q) (i : E) :
    finrank K (B.ker ⊔ (Q i).ker : Submodule K V) + 1 = finrank K V := by
  have hp := BilinForm.finrank_add_finrank_orthogonal' (B := B) (B.orthogonal (Q i).ker)
  rw [polar_twice h.alt,inf_eq_right.mpr (ker_le h.alt _),(h.polar i).2] at hp
  omega

def Pair (B : BilinForm K V) (Q : E → BilinForm K V) (i j : E) : Prop :=
  ¬ B.orthogonal (Q i).ker ≤ B.ker ⊔ (Q j).ker

omit [FiniteDimensional K V] in
theorem Transfer.pair (h : Transfer B C Q σ t) (i j : E) :
    Pair B Q i j ↔ Pair C Q (σ i) (σ j) := by
  apply not_congr
  constructor
  · intro hl y hy
    obtain ⟨x,rfl⟩ := t.surjective y
    exact (h.sup j x).mp (hl ((h.orth i x).mpr hy))
  · exact fun hl x hx => (h.sup j x).mpr (hl ((h.orth i x).mp hx))

theorem pair_symm (alt : B.IsAlt) {i j : E} (h : Pair B Q i j) : Pair B Q j i := by
  unfold Pair at *
  rw [← polar_twice alt] at h ⊢
  intro hl
  apply h
  intro x hx
  exact BilinForm.mem_orthogonal_iff.mpr (fun y hy =>
    alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp (hl hy) x hx))

theorem Regular.cross (h : Regular B Q) {i j : E} (p : Pair B Q i j)
    {v : V} (a : v ∈ B.ker ⊔ (Q j).ker) (b : v ∈ (B + Q i).ker ⊔ (Q j).ker) :
    v ∈ (Q j).ker := by
  let T := B.ker ⊔ (Q j).ker
  let S := (B + Q i).ker ⊔ (Q j).ker
  have ne : ¬S ≤ T := by
    intro hs
    apply p
    rw [(h.polar i).1]
    exact sup_le le_sup_left (le_sup_left.trans hs)
  have st : T ⊔ S = ⊤ := by
    have lt := lt_of_le_not_ge (le_sup_left : T ≤ T ⊔ S) (fun l => ne (le_sup_right.trans l))
    have hi := Submodule.finrank_lt_finrank_of_lt lt
    have e : finrank K T + 1 = finrank K V := h.plane j
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top]; omega)
  have ss : S < ⊤ := by
    apply lt_of_le_not_ge le_top
    intro hs
    obtain ⟨t,ht⟩ := h.shift i
    have eq : T = ⊤ := top_unique (fun x _ => (ht.sup j x).mpr (hs (Submodule.mem_top)))
    have e : finrank K T + 1 = finrank K V := h.plane j
    rw [eq,finrank_top] at e
    omega
  have eq : (Q j).ker = T ⊓ S := by
    apply Submodule.eq_of_le_of_finrank_le (le_inf le_sup_right le_sup_right)
    have t : finrank K T + 1 = finrank K V := h.plane j
    have s := Submodule.finrank_lt_finrank_of_lt ss
    have r := Submodule.finrank_sup_add_finrank_inf_eq T S
    rw [st,finrank_top] at r
    rw [finrank_top] at s
    have := h.codim j
    change finrank K ↥(T ⊓ S) ≤ finrank K (Q j).ker
    omega
  rw [eq]
  exact ⟨a,b⟩

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Relation
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  {B C : BilinForm K V} {Q : E → BilinForm K V} {σ : E ≃ E} {t : V ≃+ V}

def part (B : BilinForm K V) (Q : E → BilinForm K V) (i : E) : Set E :=
  {j | ReflTransGen (Pair B Q) i j}

theorem mem_part {i j : E} : j ∈ part B Q i ↔ ReflTransGen (Pair B Q) i j := Iff.rfl
theorem self_part (i : E) : i ∈ part B Q i := ReflTransGen.refl
theorem next_part {a i j : E} (h : i ∈ part B Q a) (p : Pair B Q i j) :
    j ∈ part B Q a := (mem_part.mp h).tail p

theorem Transfer.part (h : Transfer B C Q σ t) (i j : E) :
    j ∈ part B Q i ↔ σ j ∈ part C Q (σ i) := by
  constructor
  · intro p
    rw [mem_part] at p
    induction p with
    | refl => exact self_part _
    | tail _ q ih => exact next_part ih ((h.pair _ _).mp q)
  · intro p
    have le : Pair C Q ≤ Function.onFun (Pair B Q) σ.symm := by
      intro a b hab
      apply (h.pair _ _).mpr
      simpa using hab
    have hp : ReflTransGen (Pair B Q) (σ.symm (σ i)) (σ.symm (σ j)) :=
      ReflTransGen.lift σ.symm le (σ i) (σ j) p
    simpa [mem_part] using hp

def core (Q : E → BilinForm K V) (S : Set E) : Submodule K V := ⨅ i ∈ S, (Q i).ker

theorem mem_core {S : Set E} {v : V} :
    v ∈ Polar.core Q S ↔ ∀ i ∈ S, v ∈ (Q i).ker := by
  simp only [core,Submodule.mem_iInf]

theorem Transfer.wide (h : Transfer B C Q (Equiv.refl E) t) (S : Set E) (x : V) :
    x ∈ B.orthogonal (Polar.core Q S) ↔ t x ∈ C.orthogonal (Polar.core Q S) := by
  have hh : ∀ y, y ∈ Polar.core Q S ↔ t y ∈ Polar.core Q S := by
    intro y
    rw [mem_core,mem_core]
    exact forall_congr' (fun i => forall_congr' (fun _ => h.core i y))
  rw [BilinForm.mem_orthogonal_iff,BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx w hw
    obtain ⟨y,rfl⟩ := t.surjective w
    exact (h.zero _ _).mp (hx _ ((hh y).mpr hw))
  · exact fun hx y hy => (h.zero _ _).mpr (hx _ ((hh y).mp hy))

theorem stay {I : Submodule K V} {i : E} {x : V}
    (hx : x ∈ B.orthogonal I) (hi : x ∈ (Q i).ker) (alt : (Q i).IsAlt) :
    x ∈ (B + Q i).orthogonal I := by
  apply BilinForm.mem_orthogonal_iff.mpr
  intro v hv
  change B v x + Q i v x = 0
  rw [BilinForm.mem_orthogonal_iff.mp hx v hv,zero_add]
  exact alt.eq_iff.mpr (radical.mp hi v)

variable [FiniteDimensional K V]

theorem part_symm (alt : B.IsAlt) {i j : E} (q : j ∈ part B Q i) : i ∈ part B Q j := by
  rw [mem_part] at q
  induction q with
  | refl => exact self_part _
  | tail _ p ih => exact ReflTransGen.head (pair_symm alt p) ih

theorem part_eq (alt : B.IsAlt) {i j : E} (q : j ∈ part B Q i) : part B Q i = part B Q j := by
  ext k
  exact ⟨fun h => (mem_part.mp (part_symm alt q)).trans h,fun h => (mem_part.mp q).trans h⟩

theorem Regular.pair_diff (h : Regular B Q) {i j : E} (p : Pair B Q i j) :
    (Q i).ker ≠ (Q j).ker := by
  intro eq
  have hil : ¬B.orthogonal (Q i).ker ≤ B.ker := by
    intro le
    have t := Submodule.finrank_mono le
    rw [(h.polar i).2] at t
    omega
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp hil
  have za : B.orthogonal (Q i).ker = B.ker ⊔ Submodule.span K {z} := by
    have le : B.ker ⊔ Submodule.span K {z} ≤ B.orthogonal (Q i).ker :=
      sup_le (ker_le h.alt _) ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    have lt : B.ker < B.ker ⊔ Submodule.span K {z} :=
      lt_of_le_not_ge le_sup_left (fun hn => nz ((Submodule.span_singleton_le_iff_mem _ _).mp
        (le_sup_right.trans hn)))
    exact (Submodule.eq_of_le_of_finrank_le le (by
      have := Submodule.finrank_lt_finrank_of_lt lt
      rw [(h.polar i).2]
      omega)).symm
  apply p
  rw [← eq,← polar_twice h.alt,za]
  refine sup_le (ker_le h.alt _) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  apply BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,radical.mp ha z,
    h.alt z,smul_zero,zero_add]

theorem Regular.propagate (h : Regular B Q) (i : E) (S : Set E)
    (bounds : ∀ j ∈ part B Q i, B.orthogonal (core Q S) ≤ B.ker ⊔ (Q j).ker) :
    B.orthogonal (core Q S) ≤ B.ker ⊔ core Q (part B Q i) := by
  let I := core Q S
  intro v hv
  obtain ⟨a,ha,x,hx,rfl⟩ := Submodule.mem_sup.mp (bounds i (self_part _) hv)
  have he : x ∈ B.orthogonal I :=
    (add_mem_cancel_left (ker_le h.alt _ ha)).mp hv
  refine Submodule.mem_sup.mpr ⟨a,ha,x,mem_core.mpr ?_,rfl⟩
  intro j hj
  rw [mem_part] at hj
  induction hj with
  | refl => exact hx
  | @tail k j path p ih =>
    obtain ⟨t,ht⟩ := h.shift k
    obtain ⟨y,rfl⟩ := t.surjective x
    have hy : y ∈ B.orthogonal I :=
      (ht.wide S y).mpr (stay he ih (h.altQ k))
    have hj' := bounds j (next_part path p)
    exact h.cross p (hj' he) ((ht.sup j y).mp (hj' hy))

theorem Regular.single_out (h : Regular B Q) {i j : E} (outside : j ∉ part B Q i) :
    B.orthogonal (Q j).ker ≤ B.ker ⊔ core Q (part B Q i) := by
  have e : core Q {j} = (Q j).ker := by ext x; simp [mem_core]
  rw [← e]
  apply h.propagate
  intro k hk
  rw [e]
  by_contra hn
  exact outside (next_part hk (pair_symm h.alt hn))

theorem Regular.disjoint (h : Regular B Q) {i j : E} (ne : part B Q i ≠ part B Q j) :
    B.orthogonal (core Q (part B Q j)) ≤ B.ker ⊔ core Q (part B Q i) := by
  apply h.propagate
  intro k hk
  have nk : k ∉ part B Q j := fun hj => ne ((part_eq h.alt hk).trans (part_eq h.alt hj).symm)
  have sl := h.single_out nk
  rw [← polar_twice h.alt] at sl ⊢
  intro x hx
  exact BilinForm.mem_orthogonal_iff.mpr (fun y hy =>
    h.alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp (sl hy) x hx))

theorem Regular.one_direction (h : Regular B Q) (i : E) :
    B.ker ⊓ (Q i).ker ≤ core Q (part B Q i) := by
  intro x hx
  apply mem_core.mpr
  intro j hj
  rw [mem_part] at hj
  induction hj with
  | refl => exact hx.2
  | @tail k j path p ih =>
    have hv : x ∈ (B + Q k).ker := by
      rw [mem_ker,LinearMap.add_apply,mem_ker.mp hx.1,mem_ker.mp ih,zero_add]
    exact h.cross p (Submodule.mem_sup_left hx.1) (Submodule.mem_sup_left hv)

theorem Regular.dim_direction (h : Regular B Q) (i : E) :
    finrank K B.ker ≤ finrank K ↥(core Q (part B Q i) ⊓ B.ker) + 1 := by
  have le : B.ker ⊓ (Q i).ker ≤ core Q (part B Q i) ⊓ B.ker :=
    le_inf (h.one_direction i) inf_le_left
  have ht := Submodule.finrank_mono le
  have s := Submodule.finrank_sup_add_finrank_inf_eq B.ker (Q i).ker
  have a := h.plane i
  have b := h.codim i
  omega

end
end Gillibert.Clique.Polar
end

section
/- A dimension estimate for mutually orthogonal classes of interactions. -/
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

def fan (L : E → Submodule K V) (S : Finset E) : Submodule K V := ⨆ i ∈ S, L i

theorem fan_bound (L : E → Submodule K V) (F : Finset E)
    (alt : B.IsAlt) (cross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → L i ≤ B.orthogonal (L j)) :
    let M := fan L F
    let T := M ⊓ B.orthogonal M
    (∑ i ∈ F, finrank K (L i)) + finrank K T ≤
      finrank K M + ∑ i ∈ F, finrank K ↥(L i ⊓ T) := by
  intro M T
  have inside : ∀ i ∈ F, L i ≤ M := fun i hi => le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  have aux : ∀ S ⊆ F, (∑ i ∈ S, finrank K (L i)) + finrank K T ≤
      finrank K ↥(T ⊔ fan L S) + ∑ i ∈ S, finrank K ↥(L i ⊓ T) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp only [sum_empty,zero_add,add_zero]; exact Submodule.finrank_mono le_sup_left
    | @insert i S hn ih =>
      intro sub
      have hi := sub (mem_insert_self i S)
      have hs := (insert_subset_iff.mp sub).2
      have subset : L i ⊓ (T ⊔ fan L S) ≤ L i ⊓ T := by
        intro x hx
        refine ⟨hx.1,inside i hi hx.1,?_⟩
        have ax : x ∈ B.orthogonal (L i) := by
          have le : T ⊔ fan L S ≤ B.orthogonal (L i) := by
            refine sup_le ?_ (iSup_le (fun j => iSup_le (fun hj => cross j (hs hj) i hi
              (fun h => hn (h ▸ hj)))))
            exact fun y hy => BilinForm.mem_orthogonal_iff.mpr (fun z hz =>
              BilinForm.mem_orthogonal_iff.mp hy.2 z (inside i hi hz))
          exact le hx.2
        have e : M ≤ B.orthogonal (Submodule.span K {x}) := by
          refine iSup_le (fun j => iSup_le (fun hj => ?_))
          have h : x ∈ B.orthogonal (L j) := by
            by_cases he : i = j
            · exact he ▸ ax
            · exact cross i hi j hj he hx.1
          intro z hz
          apply BilinForm.mem_orthogonal_iff.mpr
          intro y hy
          obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
          simp only [map_smul,LinearMap.smul_apply,alt.eq_iff.mpr
            (BilinForm.mem_orthogonal_iff.mp h z hz),smul_zero]
        exact BilinForm.mem_orthogonal_iff.mpr (fun y hy => alt.eq_iff.mpr
          (BilinForm.mem_orthogonal_iff.mp (e hy) _ (Submodule.subset_span (Set.mem_singleton x))))
      have eq : T ⊔ fan L (insert i S) = L i ⊔ (T ⊔ fan L S) := by
        have e : fan L (insert i S) = L i ⊔ fan L S := by
          apply le_antisymm
          · refine iSup_le (fun j => iSup_le (fun hj => ?_))
            rcases mem_insert.mp hj with rfl|hj
            · exact le_sup_left
            · exact (le_iSup_of_le j (le_iSup_of_le hj le_rfl) : L j ≤ fan L S).trans le_sup_right
          · refine sup_le (le_iSup_of_le i (le_iSup_of_le (mem_insert_self _ _) le_rfl))
              (iSup_le (fun j => iSup_le (fun hj => ?_)))
            exact le_iSup_of_le j (le_iSup_of_le (mem_insert_of_mem hj) le_rfl)
        rw [e,sup_left_comm]
      rw [sum_insert hn,sum_insert hn,eq]
      have ht := Submodule.finrank_mono subset
      have add := Submodule.finrank_sup_add_finrank_inf_eq (L i) (T ⊔ fan L S)
      have := ih hs
      omega
  have e : T ⊔ fan L F = M := sup_eq_right.mpr inf_le_left
  have h := aux F (Subset.refl _)
  rw [e] at h
  exact h

/-- Sample independent coordinates detecting the quotient by U. -/
theorem sample (q : A → V →ₗ[K] K) (U : Submodule K V)
    (det : ∀ v, v ∈ U ↔ ∀ a, q a v = 0)
    (T : Submodule K V) (le : U ≤ T) :
    ∃ F : Finset A, F.card + finrank K U ≤ finrank K T ∧
      ∀ v ∈ T, (∀ a ∈ F, q a v = 0) → v ∈ U := by
  suffices ∀ n : ℕ, ∀ T : Submodule K V, U ≤ T → finrank K T ≤ n →
      ∃ F : Finset A, F.card + finrank K U ≤ finrank K T ∧
        ∀ v ∈ T, (∀ a ∈ F, q a v = 0) → v ∈ U from this _ T le le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T ht hn
    by_cases h : T ≤ U
    · exact ⟨∅,by simpa using Submodule.finrank_mono ht,fun _ hv _ => h hv⟩
    obtain ⟨v,hv,nv⟩ := Set.not_subset.mp h
    change v ∉ U at nv
    rw [det v] at nv
    push Not at nv
    obtain ⟨a,ha⟩ := nv
    let P := T ⊓ (q a).ker
    have hu : U ≤ P := le_inf ht (fun x hx => mem_ker.mpr ((det x).mp hx a))
    have lt : P < T := lt_of_le_not_ge inf_le_left (fun h => ha (mem_ker.mp (h hv).2))
    have sl := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨F,hF,hs⟩ := ih _ (lt_of_lt_of_le sl hn) P hu le_rfl
    refine ⟨insert a F,?_,fun w hw hz => hs w ⟨hw,mem_ker.mpr (hz a (mem_insert_self _ _))⟩
      (fun b hb => hz b (mem_insert_of_mem hb))⟩
    have := card_insert_le a F
    omega

theorem test_rank (q : A → V →ₗ[K] K) (F : Finset A) (L U : Submodule K V)
    (test : ∀ v ∈ L, (∀ a ∈ F, q a v = 0) → v ∈ U) :
    finrank K L ≤ F.card + finrank K U := by
  let m : L →ₗ[K] (↥F → K) :=
    { toFun := fun v a => q a.val v.val
      map_add' := by intro x y; ext; simp
      map_smul' := by intro r x; ext; simp }
  let g : m.ker →ₗ[K] U :=
    { toFun := fun v => ⟨v.val.val,test _ v.val.property (fun a ha =>
        congrFun (mem_ker.mp v.property) ⟨a,ha⟩)⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : U => x.val) h))
  have hk := LinearMap.finrank_le_finrank_of_injective inj
  have hr := m.range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at hr
  rw [← m.finrank_range_add_finrank_ker]
  exact Nat.add_le_add hr hk

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

variable {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

theorem incidence (F : Finset E) (S : E → Finset A) (d : ℕ)
    (degree : ∀ a, (F.filter (fun i => a ∈ S i)).card = d) (P : Finset A) :
    ∑ i ∈ F, (P ∩ S i).card = P.card * d := by
  have eq : ∀ i, (P ∩ S i).card = ∑ a ∈ P, if a ∈ S i then (1 : ℕ) else 0 := by
    intro i
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  simp_rw [eq]
  rw [sum_comm]
  have e : ∀ a, (∑ i ∈ F, if a ∈ S i then (1 : ℕ) else 0) = d := by
    intro a
    rw [← sum_filter]
    simpa using degree a
  simp [e]

theorem incompatible [Fintype A] (dim : finrank K V = Fintype.card A)
    (alt : B.IsAlt) (pos : 0 < finrank K B.ker)
    (F : Finset E) (ne : F.Nonempty) (L : E → Submodule K V)
    (contains : ∀ i ∈ F, B.ker ≤ L i)
    (cross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → L i ≤ B.orthogonal (L j))
    (q : A → V →ₗ[K] K) (det : ∀ v, v ∈ B.ker ↔ ∀ a, q a v = 0)
    (S : E → Finset A) (d : ℕ) (large : 2 ≤ d)
    (degree : ∀ a, (F.filter (fun i => a ∈ S i)).card = d)
    (support : ∀ i ∈ F, ∀ v ∈ L i, ∀ a ∉ S i, q a v = 0)
    (lb : ∀ i ∈ F, (S i).card + 2 * finrank K B.ker ≤ 2 * finrank K (L i)) : False := by
  let M := fan L F
  let T := M ⊓ B.orthogonal M
  have tm : T ≤ M := inf_le_left
  obtain ⟨j,hj⟩ := ne
  have um : B.ker ≤ M := (contains j hj).trans (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  have ut : B.ker ≤ T := le_inf um (ker_le alt _)
  have st : finrank K M + finrank K T ≤ Fintype.card A + finrank K B.ker := by
    have e := BilinForm.finrank_add_finrank_orthogonal' (B := B) M
    rw [dim,inf_eq_right.mpr um] at e
    exact (Nat.add_le_add_left (Submodule.finrank_mono
      (show T ≤ B.orthogonal M from inf_le_right)) _).trans e.le
  obtain ⟨P,hP,hp⟩ := sample q _ det T ut
  have lower : Fintype.card A * d + F.card * (2 * finrank K B.ker) ≤
      2 * ∑ i ∈ F, finrank K (L i) := by
    have s := incidence F S d degree univ
    simp only [univ_inter,card_univ] at s
    have le := sum_le_sum lb
    rw [sum_add_distrib,s,sum_const,smul_eq_mul,← mul_sum] at le
    exact le
  have upper : (∑ i ∈ F, finrank K ↥(L i ⊓ T)) ≤ P.card * d + F.card * finrank K B.ker := by
    rw [← incidence F S d degree P,← smul_eq_mul (a := F.card),← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    apply test_rank q
    intro v hv ht
    apply hp v hv.2
    intro a ha
    by_cases h : a ∈ S i
    · exact ht a (mem_inter.mpr ⟨ha,h⟩)
    · exact support i hi v hv.1 a h
  have sum : (∑ i ∈ F, finrank K (L i)) + finrank K T ≤
      finrank K M + ∑ i ∈ F, finrank K ↥(L i ⊓ T) := fan_bound L F alt cross
  have mt := Submodule.finrank_mono tm
  have left : 2 * P.card + finrank K B.ker ≤ Fintype.card A := by omega
  have inc : 2 * (Fintype.card A - 2 * P.card) ≤ d * (Fintype.card A - 2 * P.card) :=
    Nat.mul_le_mul_right _ large
  let z := Fintype.card A - 2 * P.card
  have ez : Fintype.card A = 2 * P.card + z := by unfold z; omega
  have mul : Fintype.card A * d = 2 * (P.card * d) + z * d := by
    conv_lhs => rw [ez]
    ring
  change 2 * z ≤ d * z at inc
  rw [mul_comm d] at inc
  rw [mul,show F.card * (2 * finrank K B.ker) = 2 * (F.card * finrank K B.ker) by ring] at lower
  omega

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Param
open scoped Classical
noncomputable section

abbrev FieldOf (E k : Type) [Field k] := FractionRing (MvPolynomial E k)

variable {E k : Type} [Field k]

def coord (i : E) : FieldOf E k := algebraMap (MvPolynomial E k) _ (MvPolynomial.X i)

theorem coord_injective : Function.Injective (coord (E := E) (k := k)) :=
  (IsFractionRing.injective (MvPolynomial E k) (FieldOf E k)).comp MvPolynomial.X_injective

theorem coord_ne {i j : E} (h : i ≠ j) : coord (k := k) i ≠ coord j :=
  coord_injective.ne h

theorem coord_ne_zero (i : E) : coord (k := k) i ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero i ((IsFractionRing.injective (MvPolynomial E k) (FieldOf E k))
    (h.trans (map_zero _).symm))

def rename (σ : E ≃ E) : FieldOf E k ≃+* FieldOf E k :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv k σ).toRingEquiv

@[simp] theorem rename_coord (σ : E ≃ E) (i : E) :
    rename (k := k) σ (coord i) = coord (σ i) := by
  unfold rename coord
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [MvPolynomial.renameEquiv_apply]

def translatePoly (s : E → Prop) : MvPolynomial E k ≃ₐ[k] MvPolynomial E k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i => if s i then MvPolynomial.X i + 1 else MvPolynomial.X i))
    (MvPolynomial.aeval (fun i => if s i then MvPolynomial.X i - 1 else MvPolynomial.X i))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases h : s i <;> simp [h])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases h : s i <;> simp [h])

def translate (s : E → Prop) : FieldOf E k ≃+* FieldOf E k :=
  IsFractionRing.ringEquivOfRingEquiv (translatePoly (k := k) s).toRingEquiv

@[simp] theorem translate_coord (s : E → Prop) (i : E) :
    translate (k := k) s (coord i) = if s i then coord i + 1 else coord i := by
  unfold translate coord
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (MvPolynomial E k) _ ((MvPolynomial.aeval (R := k)
    (fun j => if s j then MvPolynomial.X j + 1 else MvPolynomial.X j)) (MvPolynomial.X i)) = _
  by_cases h : s i <;> simp [h]

def shift (i : E) : FieldOf E k ≃+* FieldOf E k := translate (fun j => j = i)

@[simp] theorem shift_coord (i j : E) :
    shift (k := k) i (coord j) = if j = i then coord j + 1 else coord j :=
  translate_coord _ _

end
end Gillibert.Clique.Param
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
open scoped Classical
noncomputable section

/-- Ordered triples. Different indices may represent the same triple. -/
structure Tri (A E : Type) where
  x : E → A
  y : E → A
  z : E → A
  xy : ∀ i, x i ≠ y i
  xz : ∀ i, x i ≠ z i
  yz : ∀ i, y i ≠ z i

namespace Tri
variable {A E K : Type} [Field K] (t : Tri A E)

def cells (i : E) : Finset A := {t.x i,t.y i,t.z i}

@[simp] theorem mem_cells {a : A} {i : E} :
    a ∈ t.cells i ↔ a = t.x i ∨ a = t.y i ∨ a = t.z i := by simp [cells]

@[simp] theorem card_cells (i : E) : (t.cells i).card = 3 := by
  simp [cells,t.xy i,t.xz i,t.yz i]

def Connected : Prop := ∀ P : A → Prop, (∀ i, P (t.x i) ↔ P (t.y i)) → ∀ a b, P a ↔ P b

def Cyclic : Prop := ∀ i, (∃ j, t.x j = t.y i ∧ t.y j = t.z i) ∧
  ∃ k, t.x k = t.z i ∧ t.y k = t.x i

def Auto (σ : E ≃ E) (τ : A ≃ A) : Prop :=
  (∀ i, t.x (σ i) = τ (t.x i)) ∧ (∀ i, t.y (σ i) = τ (t.y i)) ∧
    ∀ i, t.z (σ i) = τ (t.z i)

def Uniform : Prop :=
  Function.Surjective t.x ∧ ∀ i j, ∃ σ τ, t.Auto σ τ ∧ σ i = j

theorem Connected.const (hc : t.Connected) {D : Type} (f : A → D)
    (h : ∀ i, f (t.x i) = f (t.y i)) (a b : A) : f a = f b :=
  (hc (fun u => f a = f u) (fun i => by rw [h i]) a b).mp rfl

def delta (a : A) : A → K := fun b => if b = a then 1 else 0

def plane (i : E) : BilinForm K (A → K) :=
  { toFun := fun f =>
      { toFun := fun g => (f (t.x i) - f (t.y i)) * (g (t.x i) - g (t.z i)) -
          (f (t.x i) - f (t.z i)) * (g (t.x i) - g (t.y i))
        map_add' := by intro u v; simp; ring
        map_smul' := by intro c v; simp; ring }
    map_add' := by intro u v; ext; simp; ring
    map_smul' := by intro c v; ext; simp; ring }

theorem plane_apply (i : E) (f g : A → K) :
    t.plane i f g = (f (t.x i) - f (t.y i)) * (g (t.x i) - g (t.z i)) -
      (f (t.x i) - f (t.z i)) * (g (t.x i) - g (t.y i)) := rfl

theorem alt (i : E) : (t.plane (K := K) i).IsAlt := by
  intro f
  rw [plane_apply]
  ring

theorem inker (i : E) (f : A → K) :
    f ∈ (t.plane i).ker ↔ f (t.x i) = f (t.y i) ∧ f (t.x i) = f (t.z i) := by
  rw [radical]
  constructor
  · intro h
    have a := h (delta (t.z i))
    have b := h (delta (t.y i))
    simp [plane_apply,delta,t.xy i,t.xz i,t.yz i,(t.yz i).symm] at a b
    exact ⟨(sub_eq_zero.mp a).symm,sub_eq_zero.mp b⟩
  · rintro ⟨a,b⟩ g
    simp [plane_apply,← a,← b]

theorem inker' (i : E) (f : A → K) :
    f ∈ (t.plane i).ker ↔ ∀ a ∈ t.cells i, ∀ b ∈ t.cells i, f a = f b := by
  simp only [inker,mem_cells]
  grind

variable [Fintype A]

theorem codim (i : E) : finrank K (t.plane (K := K) i).ker + 2 = finrank K (A → K) := by
  let L : (A → K) →ₗ[K] (K × K) :=
    { toFun := fun f => (f (t.y i) - f (t.x i),f (t.z i) - f (t.x i))
      map_add' := by intro u v; ext <;> simp <;> ring
      map_smul' := by intro c v; ext <;> simp [mul_sub] }
  have ker : L.ker = (t.plane i).ker := by
    ext f
    rw [inker,mem_ker]
    change (f (t.y i) - f (t.x i),f (t.z i) - f (t.x i)) = ((0 : K),(0 : K)) ↔ _
    rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero]
    exact and_congr eq_comm eq_comm
  have onto : Function.Surjective L := by
    rintro ⟨u,v⟩
    refine ⟨fun a => if a = t.y i then u else if a = t.z i then v else 0,?_⟩
    simp [L,t.xy i,t.xz i,(t.yz i).symm]
  have e := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_self,ker] at e
  omega

theorem delta_sum (f : A → K) : ∑ a, f a • delta a = f := by
  ext a
  simp [Finset.sum_apply,delta]

def observe (B : BilinForm K (A → K)) (a : A) : (A → K) →ₗ[K] K := B (delta a)

theorem observe_ker {B : BilinForm K (A → K)} (alt : B.IsAlt) (f : A → K) :
    f ∈ B.ker ↔ ∀ a, observe B a f = 0 := by
  rw [radical]
  constructor
  · exact fun h a => alt.eq_iff.mpr (h (delta a))
  · intro h g
    rw [← delta_sum g,map_sum]
    exact sum_eq_zero (fun a _ => by rw [map_smul,alt.eq_iff.mpr (h a),smul_zero])

def support (S : Set E) : Finset A := univ.filter (fun a => ∃ i ∈ S, a ∈ t.cells i)

@[simp] theorem mem_support {a : A} {S : Set E} :
    a ∈ t.support S ↔ ∃ i ∈ S, a ∈ t.cells i := by simp [support]

theorem outside {B : BilinForm K (A → K)} (S : Set E) (v : A → K)
    (hv : v ∈ B.orthogonal (core t.plane S)) (a : A) (ha : a ∉ t.support S) :
    observe B a v = 0 := by
  apply BilinForm.mem_orthogonal_iff.mp hv
  apply mem_core.mpr
  intro i hi
  apply (t.inker' _ _).mpr
  have hn : ∀ x ∈ t.cells i, x ≠ a := fun x hx e => ha ((t.mem_support).mpr ⟨i,hi,e ▸ hx⟩)
  intro x hx y hy
  simp [delta,hn x hx,hn y hy]

omit [Fintype A]
variable [Fintype E]

def weighted (r : E → K) : BilinForm K (A → K) := ∑ i, r i • t.plane i

theorem weighted_apply (r : E → K) (f g : A → K) :
    t.weighted r f g = ∑ i, r i * t.plane i f g := by
  simp [weighted,LinearMap.sum_apply]

theorem weighted_alt (r : E → K) : (t.weighted r).IsAlt := by
  intro f
  simp [weighted_apply,t.alt (K := K) _ f]

end Tri
end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K k : Type} [Field K] [Field k]
  {t : Tri A E} {σ : E ≃ E} {τ : A ≃ A}

def transport (τ : A ≃ A) (φ : K ≃+* K) : (A → K) ≃+ (A → K) where
  toFun := fun f a => φ (f (τ.symm a))
  invFun := fun f a => φ.symm (f (τ a))
  left_inv := by intro f; ext a; simp
  right_inv := by intro f; ext a; simp
  map_add' := by intro f g; ext a; simp

@[simp] theorem transport_apply (τ : A ≃ A) (φ : K ≃+* K) (f : A → K) (a : A) :
    transport τ φ f (τ a) = φ (f a) := by simp [transport]

variable [Fintype E]

theorem Auto.transfer (h : t.Auto σ τ) (φ : K ≃+* K) (r s : E → K)
    (eq : ∀ i, s (σ i) = φ (r i)) :
    Transfer (t.weighted r) (t.weighted s) t.plane σ (transport τ φ) := by
  constructor
  · intro f g
    have e : t.weighted s (transport τ φ f) (transport τ φ g) = φ (t.weighted r f g) := by
      rw [weighted_apply,weighted_apply,map_sum,← Equiv.sum_comp σ]
      apply sum_congr rfl
      intro i _
      simp [plane_apply,h.1,h.2.1,h.2.2,eq]
    rw [e]
    simp
  · intro i f
    rw [inker,inker]
    simp [h.1,h.2.1,h.2.2]

def generic (k : Type) [Field k] (t : Tri A E) : BilinForm (FieldOf E k) (A → FieldOf E k) :=
  t.weighted coord

theorem Auto.generic (h : t.Auto σ τ) :
    Transfer (t.generic k) (t.generic k) t.plane σ (transport τ (rename σ)) :=
  h.transfer _ _ _ (fun i => (rename_coord σ i).symm)

theorem shift_generic (t : Tri A E) (i : E) :
    Transfer (t.generic k) (t.generic k + t.plane i) t.plane (Equiv.refl E)
      (transport (Equiv.refl A) (shift i)) := by
  let s : E → FieldOf E k := fun j => shift i (coord j)
  have he : t.weighted s = t.generic k + t.plane i := by
    unfold generic weighted
    have h : ∀ j, s j • t.plane (K := FieldOf E k) j =
        coord (k := k) j • t.plane j + (if j = i then t.plane j else 0) := by
      intro j
      by_cases hj : j = i <;> simp [s,hj,add_smul]
    simp_rw [h]
    rw [sum_add_distrib]
    simp
  rw [← he]
  exact Auto.transfer ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ _ _ _ (fun _ => rfl)

omit [Fintype E] in
theorem Auto.cells (h : t.Auto σ τ) (i : E) (a : A) :
    a ∈ t.cells i ↔ τ a ∈ t.cells (σ i) := by
  simp [mem_cells,h.1,h.2.1,h.2.2]

variable [Fintype A]

omit [Fintype E] in
theorem ker_small (t : Tri A E) (hc : t.Connected) (i : E)
    (B : BilinForm K (A → K)) (sub : B.ker ≤ core t.plane Set.univ) : finrank K B.ker ≤ 1 := by
  let q := fun a => LinearMap.proj (R := K) (φ := fun _ : A => K) a
  have ht : ∀ f ∈ B.ker, (∀ a ∈ ({t.x i} : Finset A), q a f = 0) → f ∈ (⊥ : Submodule K (A → K)) := by
    intro f hf hz
    have hv : ∀ j, f (t.x j) = f (t.y j) :=
      fun j => ((t.inker j f).mp ((mem_core.mp (sub hf)) j (Set.mem_univ _))).1
    rw [Submodule.mem_bot]
    ext a
    exact (hc.const t f hv a (t.x i)).trans (hz _ (mem_singleton_self _))
  simpa using test_rank q _ B.ker _ ht

theorem separated (t : Tri A E) (hc : t.Connected) (hu : t.Uniform)
    (big : 1 < finrank (FieldOf E k) (t.generic k).ker) (i : E) :
    ∃ f ∈ (t.generic k).ker, f (t.x i) ≠ f (t.y i) := by
  have ex : ∃ f ∈ (t.generic k).ker, ∃ j, f (t.x j) ≠ f (t.y j) := by
    by_contra hn
    push Not at hn
    apply (not_le_of_gt big)
    apply t.ker_small hc i
    intro f hf
    apply mem_core.mpr
    intro j _
    exact (t.inker _ _).mpr ⟨hn _ hf _,hc.const t f (hn f hf) _ _⟩
  obtain ⟨f,hf,j,hj⟩ := ex
  obtain ⟨σ,τ,h,rfl⟩ := hu.2 j i
  exact ⟨_,(h.generic.ker _).mp hf,by
    rw [h.1,h.2.1,transport_apply,transport_apply]
    exact (rename σ).injective.ne hj⟩

theorem regular (t : Tri A E) (hc : t.Connected) (hu : t.Uniform)
    (big : 1 < finrank (FieldOf E k) (t.generic k).ker) :
    Regular (t.generic k) t.plane := by
  refine ⟨weighted_alt _ _,alt _,codim _,?_,fun i => ⟨_,t.shift_generic i⟩⟩
  intro i hi
  obtain ⟨f,hf,hne⟩ := t.separated hc hu big i
  exact hne ((t.inker i f).mp (hi hf)).1

end
end Gillibert.Clique.Polar.Tri
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K : Type} [Fintype A] [Field K]
  (t : Tri A E) {B : BilinForm K (A → K)}

theorem component_count (S : Set E) :
    ∃ d : ℕ, 3 * d ≤ (t.support S).card ∧
      finrank K (core (t.plane (K := K)) S) + (t.support S).card ≤ Fintype.card A + d := by
  let L := core (t.plane (K := K)) S
  let P := t.support S
  let q : A → L →ₗ[K] K := fun a => (LinearMap.proj a).domRestrict L
  let R := P.image q
  refine ⟨R.card,?_,?_⟩
  · have lower : ∀ p ∈ R, 3 ≤ (P.filter (fun a => q a = p)).card := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨i,hi,hx⟩ := (t.mem_support).mp ha
      rw [← t.card_cells i]
      apply card_le_card
      intro b hb
      refine mem_filter.mpr ⟨(t.mem_support).mpr ⟨i,hi,hb⟩,?_⟩
      apply LinearMap.ext
      intro f
      exact (t.inker' i f.val).mp ((mem_core.mp f.property) i hi) b hb a hx
    have e := sum_fiberwise_of_maps_to (g := q) (s := P) (t := R)
      (fun a ha => mem_image_of_mem _ ha) (fun _ => (1 : ℕ))
    have l := sum_le_sum lower
    simp only [sum_const,smul_eq_mul,mul_one] at e l
    rw [mul_comm]
    exact l.trans e.le
  · let m : L →ₗ[K] ((↥R → K) × (↥Pᶜ → K)) :=
      { toFun := fun f => (fun r => r.val f,fun a => f.val a)
        map_add' := by intro f g; ext <;> simp
        map_smul' := by intro c f; ext <;> simp }
    have inj : Function.Injective m := by
      intro f g h
      apply Subtype.ext
      ext a
      by_cases ha : a ∈ P
      · exact congrFun (congrArg Prod.fst h) ⟨q a,mem_image_of_mem _ ha⟩
      · exact congrFun (congrArg Prod.snd h) ⟨a,mem_compl.mpr ha⟩
    have l := LinearMap.finrank_le_finrank_of_injective inj
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_coe] at l
    have eq := card_add_card_compl P
    change finrank K L + P.card ≤ Fintype.card A + R.card
    omega

theorem support_large (h : Regular B t.plane) {i j : E} (p : Pair B t.plane i j) :
    4 ≤ (t.support (part B t.plane i)).card := by
  let S := t.support (part B t.plane i)
  have sub : ∀ a ∈ part B t.plane i, t.cells a ⊆ S :=
    fun a ha b hb => (t.mem_support).mpr ⟨a,ha,hb⟩
  by_contra hn
  have eq : ∀ a ∈ part B t.plane i, t.cells a = S := by
    intro a ha
    apply eq_of_subset_of_card_le (sub a ha)
    rw [card_cells]
    unfold S
    omega
  have he := (eq i (self_part _)).trans (eq j (next_part (self_part _) p)).symm
  apply h.pair_diff p
  ext f
  rw [inker',inker',he]

theorem lower (h : Regular B t.plane) {i j : E} (p : Pair B t.plane i j) :
    (t.support (part B t.plane i)).card + 2 * finrank K B.ker ≤
      2 * finrank K (B.orthogonal (core t.plane (part B t.plane i))) := by
  have lo := t.support_large h p
  obtain ⟨d,hd,le⟩ := t.component_count (K := K) (part B t.plane i)
  have dir := h.dim_direction i
  have e := BilinForm.finrank_add_finrank_orthogonal' (B := B) (core t.plane (part B t.plane i))
  rw [finrank_pi] at e
  omega

end
end Gillibert.Clique.Polar.Tri
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K k : Type} [Fintype A] [Field K] [Field k]
  (t : Tri A E) {B : BilinForm K (A → K)}

theorem small_test [Nonempty E] (hc : t.Connected) (P : Submodule K (A → K))
    (rule : ∀ f ∈ P, ∀ i,
      (f (t.x i) = 0 → f (t.y i) = 0 → f (t.z i) = 0) ∧
      (f (t.x i) = 0 → f (t.z i) = 0 → f (t.y i) = 0) ∧
      (f (t.y i) = 0 → f (t.z i) = 0 → f (t.x i) = 0)) :
    2 * finrank K P ≤ Fintype.card A + 1 := by
  let T := {p : Finset A × Finset A // p.1.Nonempty ∧ 2 * p.2.card ≤ p.1.card + 1 ∧
    ∀ f ∈ P, (∀ a ∈ p.2, f a = 0) → ∀ a ∈ p.1, f a = 0}
  let a := t.x (Classical.arbitrary E)
  have : Nonempty T := ⟨⟨({a},{a}),singleton_nonempty _,by simp,fun _ _ h => h⟩⟩
  obtain ⟨p,hp⟩ := Finite.exists_max (fun p : T => p.val.1.card)
  let S := p.val.1
  let M := p.val.2
  obtain ⟨ne,le,test⟩ := p.property
  have grow : ∀ i, (t.x i ∈ S ↔ t.y i ∈ S) := by
    intro i
    suffices ∀ x y, x ∈ S → y ∉ S → t.z i ≠ y →
        (∀ f ∈ P, f x = 0 → f (t.z i) = 0 → f y = 0) →
        (∀ f ∈ P, f x = 0 → f y = 0 → f (t.z i) = 0) → False by
      exact ⟨fun h => by_contra (fun hn => this _ _ h hn (t.yz i).symm
          (fun f hf => (rule _ hf i).2.1) (fun f hf => (rule _ hf i).1)),
        fun h => by_contra (fun hn => this _ _ h hn (t.xz i).symm
          (fun f hf => (rule _ hf i).2.2) (fun f hf hy hx => (rule _ hf i).1 hx hy))⟩
    intro x y hx ny nz fy fz
    change 2 * M.card ≤ S.card + 1 at le
    by_cases hz : t.z i ∈ S
    · have h : ∀ f ∈ P, (∀ a ∈ M, f a = 0) → ∀ a ∈ insert y S, f a = 0 := by
        intro f hf h a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact fy f hf (test f hf h _ hx) (test f hf h _ hz)
        · exact test f hf h _ ha
      have l := hp ⟨(insert y S,M),insert_nonempty _ _,by
        change 2 * M.card ≤ (insert y S).card + 1
        rw [card_insert_of_notMem ny]; omega,h⟩
      change (insert y S).card ≤ S.card at l
      rw [card_insert_of_notMem ny] at l
      omega
    · have hz' : t.z i ∉ insert y S := by simp [hz,nz]
      have h : ∀ f ∈ P, (∀ a ∈ insert y M, f a = 0) →
          ∀ a ∈ insert (t.z i) (insert y S), f a = 0 := by
        intro f hf h a ha
        have first := test f hf (fun b hb => h b (mem_insert_of_mem hb))
        have second := h y (mem_insert_self _ _)
        rcases mem_insert.mp ha with rfl|ha
        · exact fz f hf (first _ hx) second
        rcases mem_insert.mp ha with rfl|ha
        · exact second
        · exact first _ ha
      have l := hp ⟨(insert (t.z i) (insert y S),insert y M),insert_nonempty _ _,by
        change 2 * (insert y M).card ≤ (insert (t.z i) (insert y S)).card + 1
        rw [card_insert_of_notMem hz',card_insert_of_notMem ny]
        have := card_insert_le y M
        omega,h⟩
      change (insert (t.z i) (insert y S)).card ≤ S.card at l
      rw [card_insert_of_notMem hz',card_insert_of_notMem ny] at l
      omega
  obtain ⟨b,hb⟩ := ne
  have all : ∀ c, c ∈ S := fun c => (hc (· ∈ S) grow b c).mp hb
  let q := fun c => LinearMap.proj (R := K) (φ := fun _ : A => K) c
  have ht := test_rank q M P ⊥ (fun f hf h => by
    rw [Submodule.mem_bot]
    exact funext fun c => test f hf h c (all c))
  rw [finrank_bot,add_zero] at ht
  change 2 * M.card ≤ S.card + 1 at le
  have := card_le_univ S
  omega

variable [Fintype E]

theorem inactive_bound [Nonempty E] (hc : t.Connected) (hu : t.Uniform) (cy : t.Cyclic)
    (big : 1 < finrank (FieldOf E k) (t.generic k).ker)
    (none : ∀ i j, ¬Pair (t.generic k) t.plane i j) : False := by
  let K := FieldOf E k
  let B := t.generic k
  let L := fun i => B.orthogonal (t.plane i).ker
  let M := ⨆ i, L i
  let P := B.orthogonal M
  have h := t.regular hc hu big
  have le : M ≤ P := by
    apply iSup_le
    intro i x hx
    have ex : M ≤ B.orthogonal (Submodule.span K {x}) := by
      apply iSup_le
      intro j y hy
      have q : L i ≤ B.ker ⊔ (t.plane j).ker := not_not.mp (none i j)
      rw [← polar_twice h.alt] at q
      apply BilinForm.mem_orthogonal_iff.mpr
      intro z hz
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      have e : B x y = 0 := h.alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp (q hx) y hy)
      rw [map_smul,LinearMap.smul_apply,e,smul_zero]
    exact BilinForm.mem_orthogonal_iff.mpr (fun y hy => h.alt.eq_iff.mpr
      (BilinForm.mem_orthogonal_iff.mp (ex hy) _ (Submodule.subset_span (Set.mem_singleton x))))
  have u : B.ker ≤ M := (ker_le h.alt _).trans (le_iSup L (Classical.arbitrary E))
  have iso : ∀ f ∈ P, ∀ i, ∀ g ∈ (B + t.plane i).ker, t.plane i g f = 0 := by
    intro f hf i g hg
    have m : g ∈ M := by
      apply (show L i ≤ M from le_iSup L i)
      unfold L
      rw [(h.polar i).1]
      exact Submodule.mem_sup_right hg
    have a := radical.mp hg f
    change B g f + t.plane i g f = 0 at a
    rwa [BilinForm.mem_orthogonal_iff.mp hf g m,zero_add] at a
  have sep : ∀ i j, ∃ g ∈ (B + t.plane i).ker, g (t.x j) ≠ g (t.y j) := by
    intro i j
    obtain ⟨g,hg,d⟩ := t.separated hc hu big j
    exact ⟨_,((t.shift_generic i).ker g).mp hg,fun eq => d ((shift i).injective eq)⟩
  have bound : 2 * finrank K P ≤ Fintype.card A + 1 := by
    apply t.small_test hc P
    intro f hf i
    obtain ⟨⟨j,hj,hj'⟩,⟨m,hm,hm'⟩⟩ := cy i
    refine ⟨?_,?_,?_⟩
    · intro hx hy
      obtain ⟨g,hg,ne⟩ := sep i i
      have a := iso f hf i g hg
      simpa [plane_apply,hx,hy,sub_ne_zero.mpr ne] using a
    · intro hx hz
      obtain ⟨g,hg,ne⟩ := sep i m
      rw [hm,hm'] at ne
      have a := iso f hf i g hg
      simpa [plane_apply,hx,hz,sub_ne_zero.mpr ne.symm] using a
    · intro hy hz
      obtain ⟨g,hg,ne⟩ := sep i j
      rw [hj,hj'] at ne
      have a := iso f hf i g hg
      rw [plane_apply,hy,hz,sub_zero,← sub_mul] at a
      have n : g (t.x i) - g (t.y i) - (g (t.x i) - g (t.z i)) ≠ 0 := by
        rw [show g (t.x i) - g (t.y i) - (g (t.x i) - g (t.z i)) =
          g (t.z i) - g (t.y i) by ring]
        exact sub_ne_zero.mpr ne.symm
      exact (mul_eq_zero.mp a).resolve_left n
  have eq := BilinForm.finrank_add_finrank_orthogonal' (B := B) M
  rw [finrank_pi,inf_eq_right.mpr u] at eq
  have mt : finrank K M ≤ finrank K P := Submodule.finrank_mono le
  change finrank K M + finrank K P = Fintype.card A + finrank K B.ker at eq
  change 1 < finrank K B.ker at big
  omega

end
end Gillibert.Clique.Polar.Tri
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E k : Type} [Fintype A] [Fintype E] [Field k]
  {t : Tri A E} {σ : E ≃ E} {τ : A ≃ A}

def families (k : Type) [Field k] (t : Tri A E) : Finset (Set E) :=
  univ.image (part (t.generic k) t.plane)

omit [Fintype A] in
theorem part_mem (t : Tri A E) (i : E) :
    part (t.generic k) t.plane i ∈ t.families k := mem_image_of_mem _ (mem_univ i)

omit [Fintype A] in
theorem Auto.move (h : t.Auto σ τ) (i : E) :
    σ '' part (t.generic k) t.plane i = part (t.generic k) t.plane (σ i) := by
  ext j
  obtain ⟨x,rfl⟩ := σ.surjective j
  simp only [Set.mem_image,EmbeddingLike.apply_eq_iff_eq,exists_eq_right]
  exact h.generic.part _ _

theorem degree_le (hu : t.Uniform) (a b : A) :
    ((t.families k).filter (fun S => a ∈ t.support S)).card ≤
    ((t.families k).filter (fun S => b ∈ t.support S)).card := by
  obtain ⟨i,rfl⟩ := hu.1 a
  obtain ⟨j,rfl⟩ := hu.1 b
  obtain ⟨σ,τ,h,rfl⟩ := hu.2 i j
  refine card_le_card_of_injOn (fun S => σ '' S) ?_ (Set.image_injective.mpr σ.injective).injOn
  intro S hs
  obtain ⟨f,s⟩ := mem_filter.mp hs
  obtain ⟨a,_,rfl⟩ := mem_image.mp f
  apply mem_filter.mpr
  dsimp only
  rw [h.move]
  refine ⟨t.part_mem _,?_⟩
  obtain ⟨r,hr,hx⟩ := (t.mem_support).mp s
  rw [h.1]
  exact (t.mem_support).mpr ⟨σ r,(h.generic.part _ _).mp hr,(h.cells _ _).mp hx⟩

theorem overlap (hc : t.Connected)
    (big : 2 < finrank (FieldOf E k) (t.generic k).ker)
    (hr : Regular (t.generic k) t.plane) (i : E) :
    ∃ a : A, 2 ≤ ((t.families k).filter (fun S => a ∈ t.support S)).card := by
  let C := part (t.generic k) t.plane i
  have sm : ∃ j, j ∉ C := by
    by_contra hn
    push Not at hn
    have e : C = Set.univ := Set.eq_univ_of_forall hn
    have low : finrank (FieldOf E k) ↥(core t.plane C ⊓ (t.generic k).ker) ≤ 1 := by
      let F := (core t.plane C ⊓ (t.generic k).ker)
      let q := fun a => LinearMap.proj (R := FieldOf E k) (φ := fun _ : A => FieldOf E k) a
      have test : ∀ f ∈ F, (∀ a ∈ ({t.x i} : Finset A), q a f = 0) →
          f ∈ (⊥ : Submodule (FieldOf E k) (A → FieldOf E k)) := by
        intro f hf hx
        have hxy : ∀ j, f (t.x j) = f (t.y j) :=
          fun j => ((t.inker _ _).mp ((mem_core.mp hf.1) j (hn _))).1
        rw [Submodule.mem_bot]
        exact funext fun a => (hc.const t f hxy a (t.x i)).trans (hx _ (mem_singleton_self _))
      simpa using test_rank q _ F _ test
    exact (not_le_of_gt big) ((hr.dim_direction i).trans (Nat.add_le_add_right low 1))
  by_contra h
  push Not at h
  have same : ∀ a ∈ t.support C, ∀ j, a ∈ t.cells j → j ∈ C := by
    intro a ha j hj
    by_contra hn
    let D := part (t.generic k) t.plane j
    have ne : C ≠ D := fun he => hn (he.symm ▸ self_part j)
    have sub : ({C,D} : Finset (Set E)) ⊆ (t.families k).filter (fun S => a ∈ t.support S) := by
      intro S hS
      rcases mem_insert.mp hS with rfl|hs
      · exact mem_filter.mpr ⟨t.part_mem i,ha⟩
      · rw [mem_singleton.mp hs]
        exact mem_filter.mpr ⟨t.part_mem j,(t.mem_support).mpr ⟨j,self_part _,hj⟩⟩
    have le := card_le_card sub
    rw [card_pair ne] at le
    exact (not_le_of_gt (h a)) le
  have eq : ∀ j, t.x j ∈ t.support C ↔ t.y j ∈ t.support C := by
    intro j
    have hx : t.x j ∈ t.cells j := by simp
    have hy : t.y j ∈ t.cells j := by simp
    exact ⟨fun h => (t.mem_support).mpr ⟨j,same _ h _ hx,hy⟩,
      fun h => (t.mem_support).mpr ⟨j,same _ h _ hy,hx⟩⟩
  obtain ⟨j,hj⟩ := sm
  have hi : t.x i ∈ t.support C := (t.mem_support).mpr ⟨i,self_part _,by simp⟩
  exact hj (same (t.x j) ((hc (· ∈ t.support C) eq _ _).mp hi) j (by simp))

/-- The generic alternating form of a connected flag-transitive triple
system has nullity at most two, counting constant functions. -/
theorem rank [Nonempty E] (t : Tri A E) (hc : t.Connected) (hu : t.Uniform) (cy : t.Cyclic) :
    finrank (FieldOf E k) (t.generic k).ker ≤ 2 := by
  by_contra hn
  have big := lt_of_not_ge hn
  have big' : 1 < finrank (FieldOf E k) (t.generic k).ker := by omega
  have h := t.regular hc hu big'
  obtain ⟨i,j,p⟩ : ∃ i j, Pair (t.generic k) t.plane i j := by
    by_contra! h'
    exact t.inactive_bound hc hu cy big' h'
  obtain ⟨a,ha⟩ := overlap hc big h i
  let L := fun S => (t.generic k).orthogonal (core t.plane S)
  refine incompatible (finrank_pi _ (ι := A)) h.alt (by omega) (t.families k) ⟨_,t.part_mem i⟩
    L (fun _ _ => ker_le h.alt _) ?_ (observe (t.generic k)) (observe_ker h.alt) t.support _
    ha (fun b => le_antisymm (degree_le hu b a) (degree_le hu a b))
    (fun S _ => t.outside S) ?_
  · intro S hS D hD ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp hS
    obtain ⟨v,_,rfl⟩ := mem_image.mp hD
    unfold L
    rw [polar_twice h.alt]
    exact h.disjoint ne.symm
  · intro S hS
    obtain ⟨u,_,rfl⟩ := mem_image.mp hS
    obtain ⟨σ,τ,move,rfl⟩ := hu.2 i u
    exact t.lower h ((move.generic.pair _ _).mp p)


end
end Gillibert.Clique.Polar.Tri
end

section
/- Trace pivoting for sums of rank-two alternating forms in characteristic zero. -/
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  {B Q : BilinForm K V}

theorem generalized_inverse {W : Type} [AddCommGroup W] [Module K W] (B : V →ₗ[K] W) :
    ∃ J : W →ₗ[K] V, ∀ x, B (J (B x)) = B x := by
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨f,hf⟩ := B.range.subtype.exists_leftInverse_of_injective B.range.ker_subtype
  refine ⟨g.comp f,?_⟩
  intro x
  have eq : f (B x) = B.rangeRestrict x := LinearMap.congr_fun hf (B.rangeRestrict x)
  rw [LinearMap.comp_apply,eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (B.rangeRestrict x))

variable [FiniteDimensional K V]

theorem range_alt (h : B.IsAlt) : B.range = B.ker.dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (fun x hx => h.eq_iff.mpr (radical.mp hx v))
  · have := B.finrank_range_add_finrank_ker
    have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq B.ker
    exact le_of_eq (Nat.add_left_cancel (eq.trans (by rw [add_comm]; exact this.symm)))

theorem two_dimensions (alt : B.IsAlt) (M N : Submodule K V)
    (orth : M ≤ B.orthogonal N) (ne : ¬ M ≤ B.orthogonal M) :
    finrank K ↥(M ⊓ N) + 2 ≤ finrank K M := by
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp ne
  have l : M ⊓ N < M ⊓ B.orthogonal (Submodule.span K {x}) := by
    refine lt_of_le_not_ge (inf_le_inf_left M ?_) ?_
    · intro v hv
      apply BilinForm.mem_orthogonal_iff.mpr
      intro y hy
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul,LinearMap.smul_apply,alt.eq_iff.mpr
        (BilinForm.mem_orthogonal_iff.mp (orth hx) v hv),smul_zero]
    · intro rev
      have hh : x ∈ B.orthogonal (Submodule.span K {x}) := by
        apply BilinForm.mem_orthogonal_iff.mpr
        intro y hy
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [map_smul,LinearMap.smul_apply,alt x,smul_zero]
      have hN := (rev ⟨hx,hh⟩).2
      exact nx (BilinForm.mem_orthogonal_iff.mpr (fun z hz => alt.eq_iff.mpr
        (BilinForm.mem_orthogonal_iff.mp (orth hz) x hN)))
  have r : M ⊓ B.orthogonal (Submodule.span K {x}) < M := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro rev
    exact nx (BilinForm.mem_orthogonal_iff.mpr (fun z hz => alt.eq_iff.mpr
      (BilinForm.mem_orthogonal_iff.mp (rev hz).2 x (Submodule.subset_span (Set.mem_singleton x)))))
  have := Submodule.finrank_lt_finrank_of_lt l
  have := Submodule.finrank_lt_finrank_of_lt r
  omega

theorem pivot_bound (alt : B.IsAlt) (aq : Q.IsAlt)
    (rank : finrank K Q.ker + 2 = finrank K V)
    (J : Dual K V →ₗ[K] V) (hj : ∀ x, B (J (B x)) = B x)
    (nz : trace K V (J.comp Q) ≠ 0) :
    finrank K ↥(B.orthogonal Q.ker ⊓ Q.ker) ≤ finrank K B.ker := by
  have eq := BilinForm.finrank_add_finrank_orthogonal' (B := B) Q.ker
  by_cases sub : B.ker ≤ Q.ker
  · have ne : ¬ B.orthogonal Q.ker ≤ B.orthogonal (B.orthogonal Q.ker) := by
      rw [polar_twice alt,sup_eq_right.mpr sub]
      intro h
      have nil : IsNilpotent (J.comp Q) := by
        refine ⟨2,?_⟩
        rw [pow_two]
        apply LinearMap.ext
        intro x
        have hi : Q x ∈ B.range := by
          rw [range_alt alt]
          exact (Submodule.mem_dualAnnihilator _).mpr (fun z hz =>
            aq.eq_iff.mpr (radical.mp (sub hz) x))
        obtain ⟨y,hy⟩ := hi
        have ha : J (Q x) ∈ B.orthogonal Q.ker := by
          apply BilinForm.mem_orthogonal_iff.mpr
          intro z hz
          apply alt.eq_iff.mpr
          rw [← hy,hj,hy]
          exact aq.eq_iff.mpr (radical.mp hz x)
        change J (Q (J (Q x))) = 0
        rw [mem_ker.mp (h ha),map_zero]
      exact nz (isNilpotent_trace_of_isNilpotent nil).eq_zero
    have b := two_dimensions alt _ _ (le_refl (B.orthogonal Q.ker)) ne
    rw [inf_eq_right.mpr sub] at eq
    omega
  · have l : Q.ker ⊓ B.ker < B.ker :=
      lt_of_le_not_ge inf_le_right (fun k => sub (k.trans inf_le_left))
    have r : B.orthogonal Q.ker ⊓ Q.ker < B.orthogonal Q.ker :=
      lt_of_le_not_ge inf_le_left (fun k => sub ((ker_le alt _).trans (k.trans inf_le_right)))
    have := Submodule.finrank_lt_finrank_of_lt l
    have := Submodule.finrank_lt_finrank_of_lt r
    omega

theorem pivot [CharZero K] [Fintype E] (alt : B.IsAlt) (ne : B ≠ 0)
    (q : E → BilinForm K V) (aq : ∀ i, (q i).IsAlt)
    (rank : ∀ i, q i ≠ 0 → finrank K (q i).ker + 2 = finrank K V)
    (r : E → K) (sum : B = ∑ i, r i • q i) :
    ∃ i, q i ≠ 0 ∧ finrank K ↥(B.orthogonal (q i).ker ⊓ (q i).ker) ≤ finrank K B.ker := by
  obtain ⟨J,hj⟩ := generalized_inverse B
  have idm : IsIdempotentElem (J.comp B) := by
    apply LinearMap.ext
    intro x
    exact congrArg J (hj x)
  have nz : trace K V (J.comp B) ≠ 0 := by
    intro h
    have e := (LinearMap.IsIdempotentElem.trace_eq_zero_iff idm).mp h
    apply ne
    apply LinearMap.ext
    intro x
    have hx : J (B x) = 0 := LinearMap.congr_fun e x
    simpa [hx] using (hj x).symm
  have eq : J.comp B = ∑ i, r i • J.comp (q i) := by
    apply LinearMap.ext
    intro x
    rw [sum]
    simp [LinearMap.sum_apply]
  rw [eq,map_sum] at nz
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero nz
  have h : trace K V (J.comp (q i)) ≠ 0 := fun h => hi (by rw [map_smul,h,smul_zero])
  have n : q i ≠ 0 := fun he => h (by rw [he]; simp)
  exact ⟨i,n,pivot_bound alt (aq i) (rank i n) J hj h⟩


end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar
open LinearMap Module Finset
open LinearMap (BilinForm)
noncomputable section

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  {B Q : BilinForm K V}

theorem lift_polar (B : BilinForm K V) (D : Submodule K V) (L : Submodule K D) :
    (((B.restrict D).orthogonal L ⊓ L : Submodule K D).map D.subtype) =
      B.orthogonal (L.map D.subtype) ⊓ L.map D.subtype := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hL⟩,rfl⟩
    refine ⟨BilinForm.mem_orthogonal_iff.mpr ?_,⟨y,hL,rfl⟩⟩
    rintro z ⟨a,ha,rfl⟩
    exact BilinForm.mem_orthogonal_iff.mp hy a ha
  · rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨BilinForm.mem_orthogonal_iff.mpr (fun z hz =>
      BilinForm.mem_orthogonal_iff.mp hx _ ⟨z,hz,rfl⟩),hy⟩,rfl⟩

theorem lift_ker (alt : B.IsAlt) (D : Submodule K V) :
    (B.restrict D).ker.map D.subtype = B.orthogonal D ⊓ D := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨BilinForm.mem_orthogonal_iff.mpr (fun y hy => alt.eq_iff.mpr
      (radical.mp hv ⟨y,hy⟩)),v.property⟩
  · rintro ⟨hx,hD⟩
    exact ⟨⟨x,hD⟩,radical.mpr (fun y =>
      alt.eq_iff.mpr (BilinForm.mem_orthogonal_iff.mp hx y.val y.property)),rfl⟩

variable [FiniteDimensional K V]

theorem rank_alt (alt : B.IsAlt) (ne : B ≠ 0) :
    finrank K B.ker + 2 ≤ finrank K V := by
  have n : ¬ (⊤ : Submodule K V) ≤ B.orthogonal ⊤ := by
    intro h
    apply ne
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact BilinForm.mem_orthogonal_iff.mp (h (Submodule.mem_top : w ∈ (⊤ : Submodule K V)))
      v Submodule.mem_top
  have l := two_dimensions alt ⊤ B.ker (fun v _ => BilinForm.mem_orthogonal_iff.mpr
    (fun z hz => radical.mp hz v)) n
  rw [top_inf_eq,finrank_top] at l
  exact l

theorem rank_cut (alt : Q.IsAlt) (dim : finrank K Q.ker + 2 = finrank K V)
    (D : Submodule K V) (ne : Q.restrict D ≠ 0) :
    finrank K (Q.restrict D).ker + 2 = finrank K D ∧
      (Q.restrict D).ker.map D.subtype = D ⊓ Q.ker := by
  have le : D ⊓ Q.ker ≤ (Q.restrict D).ker.map D.subtype := by
    rintro v ⟨hv,hq⟩
    exact ⟨⟨v,hv⟩,radical.mpr (fun y => radical.mp hq y.val),rfl⟩
  have top := (D ⊔ Q.ker : Submodule K V).finrank_le
  have sup := Submodule.finrank_sup_add_finrank_inf_eq D Q.ker
  have hi := rank_alt (B := Q.restrict D) (fun v => alt v.val) ne
  have low := Submodule.finrank_mono le
  rw [Submodule.finrank_map_subtype_eq] at low
  exact ⟨by omega,(Submodule.eq_of_le_of_finrank_le le (by
    rw [Submodule.finrank_map_subtype_eq]
    omega)).symm⟩

theorem restrict_pivot [CharZero K] [Fintype E] (alt : B.IsAlt)
    (q : E → BilinForm K V) (aq : ∀ i, (q i).IsAlt)
    (dim : ∀ i, finrank K (q i).ker + 2 = finrank K V)
    (r : E → K) (sum : B = ∑ i, r i • q i) (D : Submodule K V)
    (lt : finrank K ↥(B.orthogonal D ⊓ D) < finrank K D) :
    ∃ i, (q i).restrict D ≠ 0 ∧ finrank K ↥(D ⊓ (q i).ker) + 2 = finrank K D ∧
      finrank K ↥(B.orthogonal (D ⊓ (q i).ker) ⊓ (D ⊓ (q i).ker)) ≤
        finrank K ↥(B.orthogonal D ⊓ D) := by
  have nr : B.restrict D ≠ 0 := by
    intro h
    rw [← lift_ker alt D,h,LinearMap.ker_zero,Submodule.finrank_map_subtype_eq,finrank_top] at lt
    omega
  have eq : B.restrict D = ∑ i, r i • (q i).restrict D := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [sum,LinearMap.sum_apply,LinearMap.sum_apply]
    change (∑ i, r i • q i) x.val y.val = ∑ i, r i • q i x.val y.val
    simp [LinearMap.sum_apply]
  obtain ⟨i,hi,hb⟩ := pivot (B := B.restrict D) (fun x => alt x.val) nr
    (fun i => (q i).restrict D) (fun i x => aq i x.val)
    (fun i hn => (rank_cut (aq i) (dim i) D hn).1) r eq
  obtain ⟨rk,kr⟩ := rank_cut (aq i) (dim i) D hi
  refine ⟨i,hi,?_,?_⟩
  · rw [← kr,Submodule.finrank_map_subtype_eq,rk]
  · rw [← kr,← lift_polar,← lift_ker alt D,Submodule.finrank_map_subtype_eq,
      Submodule.finrank_map_subtype_eq]
    exact hb

end
end Gillibert.Clique.Polar
end

section
namespace Gillibert.Clique.Polar.Tri
open LinearMap Module Finset
open LinearMap (BilinForm)
open Param
open scoped Classical
noncomputable section

variable {A E K : Type} [Field K] (t : Tri A E)

/-- Repeatedly merge triples meeting three different current components. -/
inductive Loose : Submodule K (A → K) → Prop
  | done {D : Submodule K (A → K)} (small : finrank K D ≤ 2) : Loose D
  | step {D : Submodule K (A → K)} (i : E) (sep : ∀ a ∈ t.cells i, ∀ b ∈ t.cells i,
        a ≠ b → ∃ f ∈ D, f a ≠ f b)
      (rest : Loose (D ⊓ (t.plane i).ker)) : Loose D

theorem separate (D : Submodule K (A → K)) (i : E) (h : (t.plane i).restrict D ≠ 0) :
    ∀ a ∈ t.cells i, ∀ b ∈ t.cells i, a ≠ b → ∃ f ∈ D, f a ≠ f b := by
  intro a ha b hb ne
  by_contra hn
  push Not at hn
  apply h
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro g
  change t.plane i f.val g.val = 0
  rw [plane_apply]
  have x := hn f.val f.property
  have y := hn g.val g.property
  rcases (t.mem_cells).mp ha with rfl|rfl|rfl <;>
    rcases (t.mem_cells).mp hb with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | rw [x,y]; ring

variable [Fintype A] [Fintype E] [CharZero K]

theorem reduce (r : E → K) (D : Submodule K (A → K))
    (ok : finrank K ↥((t.weighted r).orthogonal D ⊓ D) ≤ 2) : t.Loose D := by
  suffices ∀ n : ℕ, ∀ L : Submodule K (A → K), finrank K L ≤ n →
      finrank K ↥((t.weighted r).orthogonal L ⊓ L) ≤ 2 → t.Loose L from
    this _ D le_rfl ok
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hn hl
    by_cases small : finrank K L ≤ 2
    · exact .done small
    obtain ⟨i,hi,lt,le⟩ := restrict_pivot (t.weighted_alt r) t.plane t.alt t.codim r rfl L
      (lt_of_le_of_lt hl (lt_of_not_ge small))
    exact .step i (t.separate L i hi) (ih _ (by omega : finrank K ↥(L ⊓ (t.plane i).ker) < n)
      _ le_rfl (le.trans hl))

/-- A connected flag-transitive triple system admits a loose spanning
forest with at most two components. -/
theorem loose_forest [Nonempty E] (hc : t.Connected) (hu : t.Uniform) (cy : t.Cyclic) :
    t.Loose (⊤ : Submodule (FieldOf E ℚ) (A → FieldOf E ℚ)) := by
  have h := t.rank (k := ℚ) hc hu cy
  apply t.reduce coord
  have eq : (t.generic ℚ).orthogonal ⊤ = (t.generic ℚ).ker := by
    ext x
    rw [BilinForm.mem_orthogonal_iff,radical]
    have a : (t.generic ℚ).IsAlt := weighted_alt _ _
    exact ⟨fun hx y => a.eq_iff.mpr (hx y Submodule.mem_top),fun hx y _ => a.eq_iff.mpr (hx y)⟩
  rw [inf_top_eq]
  exact eq.symm ▸ h


end
end Gillibert.Clique.Polar.Tri
end

section
/- A representative selection argument via uncrossing subspaces over F₂.
The labels may each have many possible linear constraints.  We choose one
per label, preserving an upper bound on the common nullity. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Space (V : Type) [AddCommGroup V] [Module Bit V] := Submodule Bit V

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
  (κ : E → I → Space V) (P : E → Set I)

/-- A label sees U if one of its possible constraints fails somewhere on U. -/
def seen (U : Space V) : Finset E :=
  univ.filter (fun e => ∃ i ∈ P e, ¬ U ≤ κ e i)

@[simp] theorem mem_seen {U : Space V} {e : E} :
    e ∈ seen κ P U ↔ ∃ i ∈ P e, ¬ U ≤ κ e i := by
  simp [seen]

theorem seen_mono {U W : Space V} (h : U ≤ W) : seen κ P U ⊆ seen κ P W := by
  intro e he
  obtain ⟨i,hi,hu⟩ := (mem_seen κ P).mp he
  exact (mem_seen κ P).mpr ⟨i,hi,fun hw => hu (h.trans hw)⟩

theorem seen_sup (U W : Space V) :
    seen κ P (U ⊔ W) = seen κ P U ∪ seen κ P W := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi,h⟩ := (mem_seen κ P).mp he
    rw [sup_le_iff,not_and_or] at h
    exact mem_union.mpr (h.imp (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩)
      (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩))
  · exact union_subset (seen_mono κ P le_sup_left) (seen_mono κ P le_sup_right)

def Bound (m : ℕ) : Prop := ∀ U : Space V, finrank Bit U ≤ (seen κ P U).card + m
def Tight (m : ℕ) (U : Space V) : Prop := finrank Bit U = (seen κ P U).card + m

variable [Finite V]

/-- At equality the intersection sees every label seen by both inputs. -/
theorem uncross {m : ℕ} (h : Bound κ P m) {U W : Space V}
    (hu : Tight κ P m U) (hw : Tight κ P m W) :
    Tight κ P m (U ⊔ W) ∧ Tight κ P m (U ⊓ W) ∧
    seen κ P (U ⊓ W) = seen κ P U ∩ seen κ P W := by
  have bi : seen κ P (U ⊓ W) ⊆ seen κ P U ∩ seen κ P W :=
    subset_inter (seen_mono κ P inf_le_left) (seen_mono κ P inf_le_right)
  have a := h (U ⊔ W)
  have b := h (U ⊓ W)
  have c := card_le_card bi
  have d := card_union_add_card_inter (seen κ P U) (seen κ P W)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← seen_sup] at d
  unfold Tight at *
  exact ⟨by omega,by omega,eq_of_subset_of_card_le bi (by omega)⟩

/-- It suffices to check a largest tight space for a worst possible deficit. -/
theorem bound_of_max (k : ℕ)
    (test : ∀ m U, Bound κ P m → Tight κ P m U →
      (∀ W, Tight κ P m W → W ≤ U) → m ≤ k) :
    Bound κ P k := by
  let d := fun U : Space V => finrank Bit U - (seen κ P U).card
  obtain ⟨U,hU⟩ := Finite.exists_max d
  let m := d U
  have hb : Bound κ P m := by
    intro W
    have := hU W
    change finrank Bit W - _ ≤ m at this
    omega
  by_cases hk : m ≤ k
  · exact fun W => le_trans (hb W) (Nat.add_le_add_left hk _)
  have hu : Tight κ P m U := by
    have e : m = finrank Bit U - (seen κ P U).card := rfl
    unfold Tight
    omega
  let T := {W : Space V // Tight κ P m W}
  have : Nonempty T := ⟨⟨U,hu⟩⟩
  obtain ⟨W,hw⟩ := Finite.exists_max (fun W : T => finrank Bit W.val)
  refine (hk (test m W.val hb W.property ?_)).elim
  intro A ha
  have hsup := (uncross κ P hb W.property ha).1
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W.val ≤ W.val ⊔ A)
    (hw ⟨_,hsup⟩)
  exact le_sup_right.trans heq.ge

/-- Fix one label without spoiling the bound. -/
theorem fix_label {m : ℕ} (h : Bound κ P m) (e : E) (he : (P e).Nonempty) :
    ∃ i ∈ P e, Bound κ (Function.update P e {i}) m := by
  have hchoose : ∃ i ∈ P e, ∀ U, Tight κ P m U → e ∈ seen κ P U → ¬ U ≤ κ e i := by
    let T := {U : Space V // Tight κ P m U ∧ e ∈ seen κ P U}
    by_cases hT : Nonempty T
    · obtain ⟨W,hw⟩ := Finite.exists_min (fun W : T => finrank Bit W.val)
      obtain ⟨i,hi,hwi⟩ := (mem_seen κ P).mp W.property.2
      refine ⟨i,hi,?_⟩
      intro U hu hu' hle
      obtain ⟨_,ha,hb⟩ := uncross κ P h W.property.1 hu
      have hh : e ∈ seen κ P (W.val ⊓ U) := hb.symm ▸ mem_inter.mpr ⟨W.property.2,hu'⟩
      have heq := Submodule.eq_of_le_of_finrank_le (inf_le_left : W.val ⊓ U ≤ W.val)
        (hw ⟨_,ha,hh⟩)
      exact hwi (heq.ge.trans (inf_le_right.trans hle))
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,fun U hu hu' => (hT ⟨⟨U,hu,hu'⟩⟩).elim⟩
  obtain ⟨i,hi,ht⟩ := hchoose
  refine ⟨i,hi,?_⟩
  intro U
  let R := seen κ (Function.update P e {i}) U
  have embed : ∀ a ∈ seen κ P U, a ≠ e → a ∈ R := by
    intro a ha hne
    unfold R
    rw [mem_seen,Function.update_of_ne hne]
    exact (mem_seen κ P).mp ha
  have bound := h U
  by_cases htight : Tight κ P m U
  · have sub : seen κ P U ⊆ R := by
      intro a ha
      by_cases hae : a = e
      · subst a
        unfold R
        rw [mem_seen,Function.update_self]
        exact ⟨i,rfl,ht U htight ha⟩
      · exact embed a ha hae
    exact le_trans bound (Nat.add_le_add_right (card_le_card sub) m)
  · have sub : seen κ P U ⊆ insert e R := by
      intro a ha
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (embed a ha)
    have hle := (card_le_card sub).trans (card_insert_le e R)
    unfold Tight at htight
    change finrank Bit U ≤ R.card + m
    omega

theorem select {m : ℕ} (h : Bound κ P m) (hne : ∀ e, (P e).Nonempty) :
    ∃ i : E → I, (∀ e, i e ∈ P e) ∧ finrank Bit (↥(⨅ e, κ e (i e) : Space V)) ≤ m := by
  have step : ∀ F : Finset E, ∃ Q : E → Set I,
      Bound κ Q m ∧ (∀ e, Q e ⊆ P e) ∧ (∀ e, (Q e).Nonempty) ∧
      ∀ e ∈ F, ∃ i, Q e = {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨P,h,fun _ => Set.Subset.rfl,hne,by simp⟩
    | @insert e F hmem ih =>
      obtain ⟨R,hr,hrs,hrn,hrf⟩ := ih
      obtain ⟨i,hi,hb⟩ := fix_label κ R hr e (hrn e)
      refine ⟨Function.update R e {i},hb,?_,?_,?_⟩
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_subset_iff.mpr (hrs e hi)
        · rw [Function.update_of_ne ha]
          exact hrs a
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_nonempty _
        · rw [Function.update_of_ne ha]
          exact hrn a
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨i,Function.update_self _ _ _⟩
        · have hne' : a ≠ e := fun h' => hmem (h' ▸ ha)
          rw [Function.update_of_ne hne']
          exact hrf a ha
  obtain ⟨Q,hb,hs,_,hf⟩ := step univ
  choose i hi using fun e => hf e (mem_univ _)
  refine ⟨i,fun e => hs e (by rw [hi]; exact rfl),?_⟩
  have empty : seen κ Q (⨅ e, κ e (i e)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨j,hj,hne'⟩ := (mem_seen κ Q).mp he
    rw [hi,Set.mem_singleton_iff] at hj
    exact hne' (hj.symm ▸ iInf_le _ e)
  simpa only [empty,card_empty,zero_add] using hb (⨅ e, κ e (i e))

end
end Gillibert.Clique
end

section
/- A representative is an edge between two points sharing a label,
chosen for one of two independent colors. We allow a loop. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev ChoiceEdge (A : Type) := Bool × A × A
abbrev Signals (A : Type) := A → Bool → Bit

variable {A E : Type}

def kernels (_ : E) (i : ChoiceEdge A) : Space (Signals A) where
  carrier := {f | f i.2.1 i.1 = f i.2.2 i.1}
  add_mem' := by
    intro f g hf hg
    change f _ _ + g _ _ = f _ _ + g _ _
    exact congrArg₂ (· + ·) hf hg
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    exact congrArg (c • ·) (show f i.2.1 i.1 = f i.2.2 i.1 from hf)

def admissible (H : E → A → Prop) (e : E) : Set (ChoiceEdge A) :=
  {i | H e i.2.1 ∧ H e i.2.2}

/-- A cut cannot avoid every chosen representative. -/
def Linked (l r : E → A) : Prop :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ x y, f x = f y

def Balanced [Fintype E] (l r : E → A) : Prop :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = 0

def LinkedBy (c : E → Bool) (l r : E → A) (b : Bool) : Prop :=
  ∀ f : A → Bit, (∀ e, c e = b → f (l e) = f (r e)) → ∀ x y, f x = f y

theorem linked_of_dim [Finite A] [Nonempty A] (p : E → ChoiceEdge A)
    (h : finrank Bit (↥(⨅ e, kernels e (p e) : Space (Signals A))) ≤ 2) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  have sub : k.range ≤ ⨅ e, kernels e (p e) := by
    apply le_iInf
    rintro e _ ⟨f,rfl⟩
    exact rfl
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.trans dim.ge)
  intro f hf x y
  let g : Signals A := fun a i => if i = b then f a else 0
  have hg : g ∈ ⨅ e, kernels e (p e) := by
    rw [Submodule.mem_iInf]
    intro e
    change g (p e).2.1 (p e).1 = g (p e).2.2 (p e).1
    by_cases hbe : (p e).1 = b
    · simp [g,hbe,hf e hbe]
    · simp [g,hbe]
  obtain ⟨a,ha⟩ := eq.ge hg
  have he : g x b = g y b := by rw [← ha]; rfl
  simpa [g] using he

theorem bit_add (a : Bit) : a + a = 0 := by
  exact (by decide : ∀ a : Bit, a + a = 0) a

theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ a : Bit, a ≠ 0 → a = 1) a ha

variable [Fintype E]

/-- Every linear combination of endpoint sums lies in the span of those
from any one connected color. The separation argument works in the full
space of functions, so no choice of basis is required. -/
theorem parity_correction (c : E → Bool) (l r : E → A)
    (h : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ g : A → Bit,
      ∑ e, ((if c e then 0 else (g (l e) + g (r e))) +
        a e * (if c e then (g (l e) + g (r e)) else 0)) = 0 := by
  let R : A → (A → Bit) → Bit := fun x g => g x
  let u := fun e => if c e then 0 else R (l e) + R (r e)
  let t := fun e => if c e then R (l e) + R (r e) else 0
  let m := ∑ e, u e
  let L : (E → Bit) →ₗ[Bit] ((A → Bit) → Bit) :=
    { toFun := fun a => ∑ e, a e • t e
      map_add' := by intro a d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro x a; simp [Finset.smul_sum,mul_smul] }
  have ht : ∀ e, t e ∈ L.range := by
    intro e
    refine ⟨Pi.single e 1,?_⟩
    change ∑ j, (Pi.single e (1 : Bit) : E → Bit) j • t j = t e
    simp [Pi.single_apply,ite_smul]
  have hm : -m ∈ L.range := by
    by_contra hn
    obtain ⟨f,hf,hfn⟩ := LinearMap.exists_extend_of_notMem
      (0 : L.range →ₗ[Bit] Bit) hn 1
    have hf' : ∀ e, f (t e) = 0 := by
      intro e
      exact LinearMap.congr_fun hf ⟨t e,ht e⟩
    have hf'' : ∀ x y, f (R x) = f (R y) := by
      apply h (fun x => f (R x))
      intro e he
      have hh := hf' e
      simp only [t,he,if_true,map_add] at hh
      exact add_right_cancel (hh.trans (bit_add _).symm)
    have hfu : ∀ e, f (u e) = 0 := by
      intro e
      by_cases he : c e = true
      · simp [u,he]
      · simp [u,he,hf'' (l e) (r e),bit_add]
    simp [m,hfu] at hfn
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,?_⟩
  have heq : m + L a = 0 := by rw [ha,add_neg_cancel]
  intro g
  have he := congrFun heq g
  change (∑ e, u e) g + (∑ e, a e • t e) g = 0 at he
  rw [Finset.sum_add_distrib]
  simpa [Finset.sum_apply,u,t,R,ite_apply,mul_add] using he

theorem corrected (c : E → Bool) (l r : E → A)
    (h0 : LinkedBy c l r false) (h1 : LinkedBy c l r true) :
    ∃ r' : E → A, Linked l r' ∧ Balanced l r' ∧ ∀ e, r' e = l e ∨ r' e = r e := by
  obtain ⟨a,ha⟩ := parity_correction c l r h1
  let r' := fun e => if c e ∧ a e = 0 then l e else r e
  refine ⟨r',?_,?_,?_⟩
  · intro f hf
    apply h0 f
    intro e he
    simpa [r',he] using hf e
  · intro f
    rw [← ha f]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [r',he,hz,bit_add]
      · simp [r',he,bit_nonzero _ hz]
    · simp [r',he]
  · intro e
    unfold r'
    split <;> simp

theorem representatives [Finite A] [Nonempty A] (H : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2) :
    ∃ l r : E → A, Linked l r ∧ Balanced l r ∧ ∀ e, H e (l e) ∧ H e (r e) := by
  have hne : ∀ e, (admissible H e).Nonempty := by
    intro e
    obtain ⟨x,hx⟩ := hn e
    exact ⟨(false,x,x),hx,hx⟩
  obtain ⟨p,hp,hd⟩ := select kernels _ hb hne
  obtain ⟨r,hl,hr,he⟩ := corrected _ _ _ (linked_of_dim p hd false) (linked_of_dim p hd true)
  refine ⟨_,r,hl,hr,?_⟩
  intro e
  exact ⟨(hp e).1,(he e).elim (fun h => h.symm ▸ (hp e).1) (fun h => h.symm ▸ (hp e).2)⟩

end
end Gillibert.Clique
end

section
/- A parity exchange on a square factor.  A perfect matching between
the squares can be joined to a choice of one pairing inside each square
so as to give connected support. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {A : Type}

structure Swap (f : A → A) : Prop where
  inv : Function.Involutive f
  ne : ∀ x, f x ≠ x

def Locks (a b : A → A) (s : A → Bool) : Prop := ∀ x, s (a x) = s x ∧ s (b x) = s x
def choosePair (a b : A → A) (s : A → Bool) (x : A) := if s x then a x else b x

variable {a b c : A → A}

theorem swap_of_locks (ha : Swap a) (hb : Swap b) {s : A → Bool} (hs : Locks a b s) :
    Swap (choosePair a b s) := by
  constructor
  · intro x
    cases t : s x <;> simp [choosePair,t,(hs x).1,(hs x).2,hb.inv x,ha.inv x]
  · intro x
    unfold choosePair
    split
    · exact ha.ne x
    · exact hb.ne x

def square (a b : A → A) (x : A) : Finset A := {x,a x,b x,a (b x)}

theorem square_closed (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    (x z : A) : (a z ∈ square a b x ↔ z ∈ square a b x) ∧
                  (b z ∈ square a b x ↔ z ∈ square a b x) := by
  have h : ∀ w ∈ square a b x, a w ∈ square a b x ∧ b w ∈ square a b x := by
    intro w hw
    simp only [square,mem_insert,mem_singleton] at hw ⊢
    rcases hw with rfl|rfl|rfl|rfl <;>
      simp [ha.inv _,hb.inv _,← comm _]
  constructor
  · exact ⟨fun hz => ha.inv z ▸ (h _ hz).1,fun hz => (h _ hz).1⟩
  · exact ⟨fun hz => hb.inv z ▸ (h _ hz).2,fun hz => (h _ hz).2⟩

def toggle (a b : A → A) (s : A → Bool) (x z : A) : Bool :=
  if z ∈ square a b x then !(s z) else s z

theorem locks_toggle (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    {s : A → Bool} (hs : Locks a b s) (x : A) : Locks a b (toggle a b s x) := by
  intro z
  simp [toggle,(square_closed ha hb comm x z).1,(square_closed ha hb comm x z).2,
    (hs z).1,(hs z).2]

theorem square_distinct (ha : Swap a) (hb : Swap b) (diff : ∀ x, a x ≠ b x) (x : A) :
    x ≠ a x ∧ x ≠ b x ∧ x ≠ a (b x) ∧ a x ≠ b x ∧ a x ≠ a (b x) ∧ b x ≠ a (b x) := by
  refine ⟨(ha.ne _).symm,(hb.ne _).symm,?_,diff x,?_,(ha.ne _).symm⟩
  · intro h
    exact diff x ((congrArg a h).trans (ha.inv _))
  · exact fun h => hb.ne x (ha.inv.injective h).symm

variable [Fintype A]

theorem sum_swap (hc : Swap c) {g : A → Bit} (h : ∀ x, g (c x) = g x) :
    ∑ x, g x = 0 := by
  exact sum_ninvolution c (fun x => by rw [h]; exact bit_add _)
    (fun x _ => hc.ne x) (fun _ => mem_univ _) hc.inv

theorem square_sum (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    (g : A → Bit) (gc : ∀ z, g (c z) = g z)
    (gm : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z) :
    g x + (g (a x) + (g (b x) + g (a (b x)))) = 0 := by
  let Q := square a b x
  let g' := fun z => if z ∈ Q then 0 else g z
  have hpair : ∀ z, g' (choosePair a b s z) = g' z := by
    intro z
    have iff : choosePair a b s z ∈ Q ↔ z ∈ Q := by
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1
      · exact (square_closed ha hb comm x z).2
    by_cases hz : z ∈ Q
    · simp [g',hz,iff]
    · simp [g',hz,iff,gm z hz]
  have hsum : ∑ z ∈ Q, g z = 0 := by
    calc
      _ = ∑ z ∈ Q, (g z + g' z) := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [g',hz]
      _ = ∑ z, (g z + g' z) := by
        apply Finset.sum_subset (subset_univ _)
        intro z _ hz
        simpa [g',hz] using bit_add (g z)
      _ = 0 := by rw [sum_add_distrib,sum_swap hc gc,sum_swap (swap_of_locks ha hb hs) hpair,zero_add]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := square_distinct ha hb diff x
  simpa [Q,square,h1,h2,h3,h4,h5,h6] using hsum

def Obs (c m : A → A) : Finset (A → Bit) :=
  univ.filter (fun f => (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z)

@[simp] theorem mem_obs {m : A → A} {f : A → Bit} :
    f ∈ Obs c m ↔ (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z := by
  simp [Obs]

theorem obs_decrease (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    {f : A → Bit} (hf : f ∈ Obs c (choosePair a b s)) (ne : f (a x) ≠ f (b x)) :
    Obs c (choosePair a b (toggle a b s x)) ⊂ Obs c (choosePair a b s) := by
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  let t := toggle a b s x
  have tx : t x = !(s x) := by simp [t,toggle,square]
  constructor
  · intro g hg
    obtain ⟨gc,gm⟩ := mem_obs.mp hg
    have hout : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z := by
      intro z hz
      simpa [choosePair,toggle,hz] using gm z
    let w := fun z => if f z = f x then g z else 0
    have wc : ∀ z, w (c z) = w z := fun z => by simp [w,fc,gc]
    have wm : ∀ z, z ∉ square a b x → w (choosePair a b s z) = w z := by
      intro z hz
      simp [w,fm,hout z hz]
    have eq := square_sum ha hb hc comm diff hs x w wc wm
    have wx := fm x
    have wa := fm (a x)
    have wb := fm (b x)
    have gx := gm x
    have ga := gm (a x)
    have gb := gm (b x)
    have ht := locks_toggle ha hb comm hs x
    change g (choosePair a b t x) = _ at gx
    change g (choosePair a b t (a x)) = _ at ga
    change g (choosePair a b t (b x)) = _ at gb
    have ht' : Locks a b t := ht
    have all : g (a x) = g x ∧ g (b x) = g x ∧ g (a (b x)) = g x := by
      cases h : s x
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_false, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (a x) ≠ f x := wx ▸ ne
        simp only [w,wa,wx,hn,if_false,if_true,zero_add,add_zero] at eq
        have he : g (b x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨gx,he,gb.trans he⟩
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_true, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (b x) ≠ f x := wx ▸ ne.symm
        simp only [w,wb,wx,hn,if_false,if_true,add_zero] at eq
        have he : g (a x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨he,gx,ga.trans he⟩
    have const : ∀ z ∈ square a b x, g z = g x := by
      intro z hz
      simp only [square,mem_insert,mem_singleton] at hz
      rcases hz with h|h|h|h <;> rw [h]
      · exact all.1
      · exact all.2.1
      · exact all.2.2
    refine mem_obs.mpr ⟨gc,?_⟩
    intro z
    by_cases hz : z ∈ square a b x
    · apply Eq.trans _ (const z hz).symm
      apply const
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1.mpr hz
      · exact (square_closed ha hb comm x z).2.mpr hz
    · exact hout z hz
  · intro hin
    have ht := (mem_obs.mp (hin hf)).2 x
    change f (choosePair a b t x) = _ at ht
    have hx := fm x
    cases e : s x <;> simp [choosePair,tx,e] at ht hx <;> exact ne (by rw [ht,hx])

theorem square_linked (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    (joint : ∀ f : A → Bit, (∀ z, f (c z) = f z) → (∀ z, f (a z) = f z) →
      (∀ z, f (b z) = f z) → ∀ x y, f x = f y) :
    ∃ s : A → Bool, Locks a b s ∧ ∀ f ∈ Obs c (choosePair a b s), ∀ x y, f x = f y := by
  let T := {s : A → Bool // Locks a b s}
  have : Nonempty T := ⟨⟨fun _ => true,fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨s,hs⟩ := Finite.exists_min (fun s : T => (Obs c (choosePair a b s.val)).card)
  refine ⟨s.val,s.property,?_⟩
  intro f hf
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  have same : ∀ x, f (a x) = f (b x) := by
    intro x
    by_contra hn
    have lt := card_lt_card (obs_decrease ha hb hc comm diff s.property x hf hn)
    exact lt.not_ge (hs ⟨_,locks_toggle ha hb comm s.property x⟩)
  apply joint f fc
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open Polar Param Module Finset
open scoped Classical
noncomputable section

variable {G A : Type}

/-- The six ports of an alternating a,b-cycle are three a-pairs. The
quotient map t.x identifies the a,c-cycles of the initial state. -/
structure Hex (t : Tri A G) (a b c : G → G) : Prop where
  sa : Swap a
  sb : Swap b
  sc : Swap c
  xa : ∀ z, t.x (a z) = t.x z
  xc : ∀ z, t.x (c z) = t.x z
  y : ∀ z, t.x (a (b z)) = t.y z
  z : ∀ z, t.x (a (b (a (b z)))) = t.z z
  third : ∀ z, a (b (a (b (a (b z))))) = z

namespace Hex
variable {t : Tri A G} {a b c : G → G} (h : Hex t a b c)

def ports (a b : G → G) (i : G) : Finset G := {i, a (b i), a (b (a (b i)))}
def inside (a b : G → G) (i z : G) : Prop := z ∈ ports a b i ∨ a z ∈ ports a b i
def change (a b : G → G) (s : G → Bool) (i z : G) := if inside a b i z then false else s z

theorem anchor (a b : G → G) (i : G) : inside a b i i := .inl (by simp [ports])

include h

theorem cycle {i z : G} (hz : z ∈ ports a b i) : a (b z) ∈ ports a b i := by
  simp only [ports,mem_insert,mem_singleton] at hz ⊢
  rcases hz with rfl|rfl|rfl <;> simp [h.third _]

theorem closedA (i z : G) : inside a b i (a z) ↔ inside a b i z := by
  simp only [inside,h.sa.inv z]
  exact or_comm

theorem closedB (i z : G) : inside a b i (b z) ↔ inside a b i z := by
  have one : ∀ x, inside a b i x → inside a b i (b x) := by
    intro x hx
    rcases hx with hx|hx
    · exact .inr (h.cycle hx)
    · have eq : a (b (a (b (a x)))) = b x := by
        apply h.sb.inv.injective
        apply h.sa.inv.injective
        rw [h.third,h.sb.inv x]
      exact .inl (eq ▸ h.cycle (h.cycle hx))
  exact ⟨fun hz => h.sb.inv z ▸ one _ hz,one _⟩

theorem locks {s : G → Bool} (hs : Locks a b s) (i : G) : Locks a b (change a b s i) := by
  intro z
  simp only [change,h.closedA,h.closedB,(hs z).1,(hs z).2,true_and]

theorem cell {i z : G} (hz : inside a b i z) : t.x z ∈ t.cells i := by
  have aux : ∀ w ∈ ports a b i, t.x w ∈ t.cells i := by
    intro w hw
    simp only [ports,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact (t.mem_cells).mpr (.inl rfl)
    · exact (t.mem_cells).mpr (.inr (.inl (h.y _)))
    · exact (t.mem_cells).mpr (.inr (.inr (h.z _)))
  exact hz.elim (aux z) (fun u => h.xa z ▸ aux _ u)

theorem fibers {i z w : G} (hz : inside a b i z) (hw : inside a b i w)
    (eq : t.x w = t.x z) : w = z ∨ w = a z := by
  have inj : ∀ u ∈ ports a b i, ∀ v ∈ ports a b i, t.x u = t.x v → u = v := by
    intro u hu v hv e
    simp only [ports,mem_insert,mem_singleton] at hu hv
    have := h.y i
    have := h.z i
    have := t.xy i
    have := t.xz i
    have := t.yz i
    grind
  rcases hz with hz|hz <;> rcases hw with hw|hw
  · exact .inl (inj _ hw _ hz eq)
  · have e := inj _ hw _ hz ((h.xa _).trans eq)
    exact .inr ((h.sa.inv _).symm.trans (congrArg a e))
  · exact .inr (inj _ hw _ hz (eq.trans (h.xa _).symm))
  · exact .inl (h.sa.inv.injective (inj _ hw _ hz ((h.xa _).trans (eq.trans (h.xa _).symm))))

theorem different (z : G) : t.x z ≠ t.x (b z) := by
  rw [← h.xa (b z),h.y z]
  exact t.xy z

omit h in
theorem parity [Fintype G] {m : G → G} (hc : Swap c) (hm : Swap m)
    (x : G) (w : G → Bit) (wc : ∀ z, w (c z) = w z)
    (wm : ∀ z, z ≠ x → z ≠ m x → w (m z) = w z) : w (m x) = w x := by
  let d := fun z => if z = m x ∨ z = x then 0 else w z
  have hd : ∀ z, d (m z) = d z := by
    intro z
    have h1 : m z = x ↔ z = m x := ⟨fun e => (hm.inv _).symm.trans (congrArg m e),
      fun e => e.symm ▸ hm.inv x⟩
    by_cases h : z = m x ∨ z = x
    · simp only [d,hm.inv.injective.eq_iff,h1,if_pos h,if_pos h.symm]
    · obtain ⟨a,b⟩ := not_or.mp h
      simp [d,hm.inv.injective.eq_iff,h1,a,b,wm z b a]
  have sum : ∑ z ∈ ({m x,x} : Finset G), (w z + d z) = 0 := by
    calc
      _ = ∑ z, (w z + d z) := by
        apply sum_subset (subset_univ _)
        intro z _ hz
        have hn : ¬(z = m x ∨ z = x) := by simpa using hz
        simp [d,hn,bit_add]
      _ = 0 := by rw [sum_add_distrib,sum_swap hc wc,sum_swap hm hd,zero_add]
  simp [d,hm.ne x] at sum
  exact add_right_cancel (sum.trans (bit_add _).symm)

end Hex
end
end Gillibert.Clique
end

section
namespace Gillibert.Clique.Hex
open Polar Param Module Finset
open scoped Classical
noncomputable section

variable {G A K : Type} [Fintype G] [Field K] {t : Tri A G} {a b c : G → G}

def value (x : Bit) : K := if x = 0 then 0 else 1

theorem value_inj : Function.Injective (value (K := K)) := by
  intro x y he
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · exact hx.trans hy.symm
  · simp [value,hx,hy] at he
  · simp [value,hx,hy] at he
  · exact (bit_nonzero _ hx).trans (bit_nonzero _ hy).symm

structure State (t : Tri A G) (a b c : G → G) (s : G → Bool) (D : Submodule K (A → K)) : Prop where
  locks : Locks a b s
  preserve : ∀ f ∈ D, ∀ z, f (t.x (choosePair a b s z)) = f (t.x z)
  extendsColor : ∀ g ∈ Obs c (choosePair a b s),
    ∃ f ∈ D, ∀ z, f (t.x z) = value (g z)

variable {s : G → Bool} {D : Submodule K (A → K)} (h : Hex t a b c)
  (st : State t a b c s D)

include h st

theorem unmarked {i : G}
    (sep : ∀ x ∈ t.cells i, ∀ y ∈ t.cells i, x ≠ y → ∃ f ∈ D, f x ≠ f y)
    (z : G) (hz : inside a b i z) : s z = true := by
  obtain ⟨f,hf,ne⟩ := sep _ (h.cell hz) _ (h.cell ((h.closedB i z).mpr hz)) (h.different z)
  have he := st.preserve f hf z
  by_contra hn
  simp only [choosePair,if_neg hn] at he
  exact ne he.symm

theorem unchanged {i : G}
    (sep : ∀ x ∈ t.cells i, ∀ y ∈ t.cells i, x ≠ y → ∃ f ∈ D, f x ≠ f y)
    {g : G → Bit} (hg : g ∈ Obs c (choosePair a b (change a b s i))) :
    g ∈ Obs c (choosePair a b s) := by
  obtain ⟨gc,gm⟩ := mem_obs.mp hg
  let m := choosePair a b s
  have sm := swap_of_locks h.sa h.sb st.locks
  have outside : ∀ z, ¬ inside a b i z → g (m z) = g z := by
    intro z hz
    simpa [change,m,choosePair,hz] using gm z
  refine mem_obs.mpr ⟨gc,?_⟩
  intro x
  by_cases hx : inside a b i x
  · let P := fun z => ∀ f ∈ D, f (t.x z) = f (t.x x)
    let w := fun z => if P z then g z else 0
    have wc : ∀ z, w (c z) = w z := fun z => by simp [w,P,gc,h.xc]
    have pm : ∀ z, P (m z) ↔ P z := by
      intro z
      unfold P
      exact forall_congr' (fun f => forall_congr' (fun hf =>
        iff_of_eq (congrArg (· = f (t.x x)) (st.preserve f hf z))))
    have mx : m x = a x := by simp [m,choosePair,h.unmarked st sep x hx]
    have wm : ∀ z, z ≠ x → z ≠ m x → w (m z) = w z := by
      intro z hn1 hn2
      by_cases hz : inside a b i z
      · have np : ¬ P z := by
          intro p
          have e : t.x z = t.x x := by
            by_contra ne
            obtain ⟨f,hf,neq⟩ := sep _ (h.cell hz) _ (h.cell hx) ne
            exact neq (p f hf)
          exact (h.fibers hx hz e).elim hn1 (fun t => hn2 (t.trans mx.symm))
        simp [w,pm z,np]
      · simp [w,pm z,outside z hz]
    have eq := parity h.sc sm x w wc wm
    have px : P x := fun _ _ => rfl
    change g (m x) = g x
    change w (m x) = w x at eq
    simpa [w,pm x,px] using eq
  · exact outside x hx

theorem next {i : G}
    (sep : ∀ x ∈ t.cells i, ∀ y ∈ t.cells i, x ≠ y → ∃ f ∈ D, f x ≠ f y) :
    State t a b c (change a b s i) (D ⊓ (t.plane i).ker) := by
  refine ⟨h.locks st.locks i,?_,?_⟩
  · intro f hf z
    by_cases hz : inside a b i z
    · have eq := (t.inker' i f).mp hf.2 _ (h.cell ((h.closedB i z).mpr hz)) _ (h.cell hz)
      simpa [choosePair,change,hz] using eq
    · simpa [choosePair,change,hz] using st.preserve f hf.1 z
  · intro g hg
    obtain ⟨f,hf,eq⟩ := st.extendsColor g (h.unchanged st sep hg)
    have pair : ∀ z, inside a b i z → f (t.x z) = f (t.x (a (b z))) := by
      intro z hz
      have gm := (mem_obs.mp hg).2 z
      simp only [choosePair,change,if_pos hz,Bool.false_eq_true,if_false] at gm
      rw [h.xa,eq,eq,gm]
    have x := pair i (anchor _ _ _)
    have y := pair (a (b i)) (.inl (by simp [ports]))
    refine ⟨f,⟨hf,(t.inker _ _).mpr ?_⟩,eq⟩
    rw [← h.y,← h.z]
    exact ⟨x,x.trans y⟩

omit h in
theorem count [Fintype A] (onto : Function.Surjective t.x)
    (small : finrank K D ≤ 2) : (Obs c (choosePair a b s)).card ≤ 4 := by
  let q := fun x => LinearMap.proj (R := K) (φ := fun _ : A => K) x
  have det : ∀ f, f ∈ (⊥ : Submodule K (A → K)) ↔ ∀ x, q x f = 0 := by
    intro f
    rw [Submodule.mem_bot]
    exact ⟨fun e x => congrFun e x,fun h => funext h⟩
  obtain ⟨F,le,hf⟩ := sample q _ det D bot_le
  choose p hp using onto
  let obs := Obs c (choosePair a b s)
  let look : ↥obs → (↥F → Bit) := fun g x => g.val (p x.val)
  have inj : Function.Injective look := by
    intro g j eq
    obtain ⟨f,hf',fe⟩ := st.extendsColor g.val g.property
    obtain ⟨k,hk,ke⟩ := st.extendsColor j.val j.property
    have zero : f - k ∈ (⊥ : Submodule K (A → K)) := by
      apply hf _ (D.sub_mem hf' hk)
      intro x hx
      change f x - k x = 0
      apply sub_eq_zero.mpr
      have he : g.val (p x) = j.val (p x) := congrFun eq ⟨x,hx⟩
      rw [← hp x,fe,ke,he]
    rw [Submodule.mem_bot,sub_eq_zero] at zero
    apply Subtype.ext
    ext z
    apply value_inj (K := K)
    rw [← fe,← ke,zero]
  have bound := Fintype.card_le_of_injective look inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,ZMod.card] at bound
  exact bound.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : F.card ≤ 2)).trans (by decide))

theorem exhaust [Fintype A] (onto : Function.Surjective t.x) (forest : t.Loose D) :
    ∃ u, Locks a b u ∧ (Obs c (choosePair a b u)).card ≤ 4 := by
  induction forest generalizing s with
  | done small => exact ⟨s,st.locks,count st onto small⟩
  | step i sep _ ih => exact ih (h.next st sep)

omit st in
theorem solve [Fintype A] [Nonempty G] (hc : t.Connected) (hu : t.Uniform) (cy : t.Cyclic)
    (initial : ∀ g ∈ Obs c a, ∃ f : A → Bit, ∀ z, f (t.x z) = g z) :
    ∃ u, Locks a b u ∧ (Obs c (choosePair a b u)).card ≤ 4 := by
  let s := fun _ : G => true
  let K := FieldOf G ℚ
  have same : choosePair a b s = a := rfl
  have start : State t a b c s (⊤ : Submodule K (A → K)) := by
    refine ⟨fun _ => ⟨rfl,rfl⟩,?_,?_⟩
    · intro f _ z
      rw [same,h.xa]
    · intro g hg
      rw [same] at hg
      obtain ⟨f,hf⟩ := initial _ hg
      exact ⟨fun x => value (f x),Submodule.mem_top,fun z => congrArg value (hf z)⟩
  exact h.exhaust start hu.1 (t.loose_forest hc hu cy)


end
end Gillibert.Clique.Hex
end

section
/- An Euler trail argument on edge *labels*.  Repeated endpoints, loops
and parallel edges are all allowed and use no multigraph library. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A}

def Step (l r : E → A) (e : E) (x y : A) : Prop :=
  (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y)

def Touch (l r : E → A) (e : E) (x : A) : Prop := l e = x ∨ r e = x

inductive Trace (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trace l r x x []
  | cons {x y z : A} {e : E} {s : List E} :
      Step l r e x y → Trace l r y z s → Trace l r x z (e :: s)

variable {x y z : A} {e : E} {s t : List E}

theorem Step.left (h : Step l r e x y) : Touch l r e x :=
  h.elim (fun a => .inl a.1) (fun b => .inr b.1)

theorem Step.right (h : Step l r e x y) : Touch l r e y :=
  h.elim (fun a => .inr a.2) (fun b => .inl b.2)

theorem Trace.append (h : Trace l r x y s) (h' : Trace l r y z t) :
    Trace l r x z (s ++ t) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Trace.split (p : A) (h : Trace l r x y s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ a b : List E, s = a ++ b ∧ Trace l r x p a ∧ Trace l r p y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · have hxy : p = x ∨ p = y := by unfold Step at hu; unfold Touch at hp; grind
      rcases hxy with rfl|rfl
      · exact ⟨[],_,rfl,.nil _,.cons hu h⟩
      · exact ⟨[e],_,rfl,.cons hu (.nil _),h⟩
    · obtain ⟨a,b,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.rotate (p : A) (h : Trace l r x x s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ t, Trace l r p p t ∧ s.Perm t := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.split p he hp
  exact ⟨b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.boundary [DecidableEq E] (h : Trace l r x y s) (hn : s.Nodup) (f : A → Bit) :
    ∑ e ∈ s.toFinset, (f (l e) + f (r e)) = f x + f y := by
  induction h with
  | nil => simp [bit_add]
  | @cons x y z e s he _ ih =>
    obtain ⟨he',hs⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using he'),ih hs]
    have hxy : f (l e) + f (r e) = f x + f y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
    rw [hxy,add_assoc,← add_assoc (f y),bit_add,zero_add]

theorem Trace.chain {R : E → E → Prop}
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → R i j)
    (h : Trace l r x y s) (hn : s.Nodup) : s.IsChain R := by
  induction h with
  | nil => simp
  | @cons x y z e s he hs ih =>
    obtain ⟨he',hn'⟩ := List.nodup_cons.mp hn
    cases s with
    | nil => simp
    | cons i t =>
      have hi : Touch l r i y := by cases hs with | cons a _ => exact a.left
      exact List.isChain_cons_cons.mpr ⟨adj y e i he.right hi
        (fun h => he' (List.mem_cons.mpr (.inl h))),ih hn'⟩

variable [Fintype E] [Nonempty E]

/-- Every connected even collection of indexed edges can be exhausted by one trail. -/
theorem euler (h : Linked l r) (b : Balanced l r) :
    ∃ x s, Trace l r x x s ∧ s.Nodup ∧ ∀ e, e ∈ s := by
  let T := {s : Finset E // ∃ x y t, Trace l r x y t ∧ t.Nodup ∧ t.toFinset = s}
  let e₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l e₀,l e₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨u,hu⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,hs,hn,hse⟩ := u.property
  have maximal : ∀ {p q t}, Trace l r p q t → t.Nodup → t.toFinset.card ≤ s.toFinset.card :=
    fun {p q t} ht nt => by rw [hse]; exact hu ⟨_,p,q,t,ht,nt,rfl⟩
  have start : ∀ {p q t}, Trace l r p q t → s.Perm t →
      ∀ e, Touch l r e p → e ∈ s := by
    intro p q t ht perm e he
    by_contra hn'
    have hnt : e ∉ t := fun h' => hn' (perm.mem_iff.mpr h')
    obtain ⟨a,ha⟩ : ∃ a, Step l r e a p := by
      rcases he with he|he
      · exact ⟨r e,.inr ⟨rfl,he⟩⟩
      · exact ⟨l e,.inl ⟨rfl,he⟩⟩
    have nd := perm.nodup_iff.mp hn
    have le := maximal (.cons ha ht) (List.nodup_cons.mpr ⟨hnt,nd⟩)
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnt,nd⟩),
        List.toFinset_card_of_nodup hn,List.length_cons,perm.length_eq] at le
    omega
  have hx : ∀ e, Touch l r e x → e ∈ s := start hs (.refl s)
  have heq : y = x := by
    by_contra ne
    let f : A → Bit := fun p => if p = x then 1 else 0
    have hf := b f
    have red : ∑ e ∈ s.toFinset, (f (l e) + f (r e)) =
        ∑ e, (f (l e) + f (r e)) := by
      apply Finset.sum_subset (subset_univ _)
      intro e _ hn'
      have hn'' : e ∉ s := fun he => hn' (List.mem_toFinset.mpr he)
      have hl : l e ≠ x := fun a => hn'' (hx e (.inl a))
      have hr : r e ≠ x := fun a => hn'' (hx e (.inr a))
      simp [f,hl,hr]
    have bz := (hs.boundary hn f).symm.trans (red.trans hf)
    simp [f,ne] at bz
  subst y
  let used (a : A) := ∃ i ∈ s, Touch l r i a
  have all_inc : ∀ a, used a → ∀ e, Touch l r e a → e ∈ s := by
    rintro a ⟨i,hi,ha⟩
    obtain ⟨t,ht,pt⟩ := hs.rotate a hi ha
    exact start ht pt
  have used_some : ∃ a, used a := by
    have le := maximal (Trace.cons (.inl ⟨rfl,rfl⟩ : Step l r e₀ (l e₀) (r e₀))
      (.nil _)) (by simp)
    have pos : 0 < s.toFinset.card := by simpa using le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨_,i,List.mem_toFinset.mp hi,.inl rfl⟩
  let f : A → Bit := fun a => if used a then 1 else 0
  have hconstant : ∀ x y, f x = f y := by
    apply h f
    intro i
    have he : used (l i) ↔ used (r i) := by
      constructor
      · intro hl
        exact ⟨i,all_inc _ hl i (.inl rfl),.inr rfl⟩
      · intro hr
        exact ⟨i,all_inc _ hr i (.inr rfl),.inl rfl⟩
    simp [f,he]
  refine ⟨x,s,hs,hn,?_⟩
  intro i
  obtain ⟨a,ha⟩ := used_some
  have hli : used (l i) := by
    by_contra hn'
    have eq := hconstant a (l i)
    simp [f,ha,hn'] at eq
  exact all_inc _ hli i (.inl rfl)

theorem path_of_incidence [Finite A] [Nonempty A] [DecidableEq E]
    (H : E → A → Prop) (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,r,hl,hr,he⟩ := representatives H hn hb
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A} {x y : A} {s : List E}

theorem Trace.splitEdge {e : E} (h : Trace l r x y s) (he : e ∈ s) :
    ∃ a b p q, s = a ++ e :: b ∧ Trace l r x p a ∧ Trace l r q y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · exact ⟨[],s,x,y,rfl,.nil x,h⟩
    · obtain ⟨a,b,p,q,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,p,q,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.dropEdge {e : E} (h : Trace l r x x s) (he : e ∈ s) :
    ∃ a b t, Trace l r a b t ∧ s.Perm (e :: t) := by
  obtain ⟨a,b,p,q,rfl,ha,hb⟩ := h.splitEdge he
  exact ⟨q,p,b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.option_to_list {f g : Option E → A} {t : List (Option E)}
    (h : Trace f g x y t) (hn : none ∉ t) :
    ∃ u : List E, t = u.map some ∧ Trace (fun e => f (some e)) (fun e => g (some e)) x y u := by
  induction h with
  | nil => exact ⟨[],rfl,.nil _⟩
  | @cons x y z e s he _ ih =>
    rw [List.mem_cons,not_or] at hn
    obtain ⟨hne,hn'⟩ := hn
    cases e with
    | none => exact (hne rfl).elim
    | some i =>
      obtain ⟨u,hu,ut⟩ := ih hn'
      exact ⟨i :: u,by rw [hu]; rfl,.cons he ut⟩

variable [Fintype E]

def Boundary (l r : E → A) (x y : A) :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = f x + f y

theorem euler_any (hl : Linked l r) (hb : Boundary l r x y) :
    ∃ a b t, Trace l r a b t ∧ t.Nodup ∧ ∀ e, e ∈ t := by
  let L : Option E → A := fun o => o.elim x l
  let R : Option E → A := fun o => o.elim y r
  have hc : Linked L R := by
    intro f hf
    exact hl f (fun e => hf (some e))
  have bal : Balanced L R := by
    intro f
    rw [Fintype.sum_option]
    exact (congrArg (fun z => f x + f y + z) (hb f)).trans (bit_add _)
  obtain ⟨a,t,ht,nd,cover⟩ := euler hc bal
  obtain ⟨b,c,u,hu,perm⟩ := ht.dropEdge (cover none)
  obtain ⟨ne,d⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨v,hv,trace⟩ := hu.option_to_list ne
  subst u
  refine ⟨b,c,v,trace,d.of_map _,?_⟩
  intro e
  have he := perm.mem_iff.mp (cover (some e))
  simpa using he

theorem path_of_open [Nonempty E] [DecidableEq E] (Γ : SimpleGraph E)
    (hl : Linked l r) (hb : Boundary l r x y)
    (ha : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨x,y,s,hs,nd,cover⟩ := euler_any hl hb
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E))) (hs.chain ha nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} [Fintype E] [Fintype A]

def Pairs (J : E → A → Prop) : Prop :=
  ∀ e x, J e x → ∃ y, y ≠ x ∧ ∀ z, J e z ↔ z = x ∨ z = y

def EvenAt (J : E → A → Prop) : Prop :=
  ∀ x, ∑ e, (if J e x then (1 : Bit) else 0) = 0

def LinksAll (J : E → A → Prop) : Prop :=
  ∀ f : A → Bit, (∀ e x y, J e x → J e y → f x = f y) → ∀ x y, f x = f y

lemma two_sum {I : Type} [Fintype I] (p : I → Prop) (x y : I) (h : y ≠ x)
    (hp : ∀ i, p i ↔ i = x ∨ i = y) (f : I → Bit) :
    ∑ i, (if p i then f i else 0) = f x + f y := by
  calc
    _ = ∑ i ∈ ({x,y} : Finset I), (if p i then f i else 0) := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro i _ hi
      have h' : ¬ p i := fun e => hi (by simpa using (hp i).mp e)
      exact if_neg h'
    _ = _ := by simp [hp,h.symm]

theorem path_of_even [Nonempty E] [DecidableEq E] (H J : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hj : ∀ e x, J e x → H e x)
    (pair : Pairs J) (even : EvenAt J) (linked : LinksAll J)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  have pick : ∀ e, ∃ x y, H e x ∧ H e y ∧
      (∀ f : A → Bit, (∑ z, if J e z then f z else 0) = f x + f y) ∧
      ∀ z, J e z → z = x ∨ z = y := by
    intro e
    by_cases h : ∃ z, J e z
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hne,hxy⟩ := pair e x hx
      exact ⟨x,y,hj e x hx,hj e y ((hxy _).mpr (.inr rfl)),two_sum _ x y hne hxy,
        fun z => (hxy z).mp⟩
    · push Not at h
      obtain ⟨x,hx⟩ := hn e
      exact ⟨x,x,hx,hx,fun f => by simp [h,bit_add],fun z hz => (h z hz).elim⟩
  choose l r he using pick
  have hl : Linked l r := by
    intro f hf
    apply linked f
    intro e x y hx hy
    rcases (he e).2.2.2 x hx with rfl|rfl <;>
      rcases (he e).2.2.2 y hy with rfl|rfl <;> simp [hf]
  have hr : Balanced l r := by
    intro f
    calc
      _ = ∑ e, ∑ z, if J e z then f z else 0 := by
        exact Finset.sum_congr rfl fun e _ => ((he e).2.2.1 f).symm
      _ = 0 := by
        rw [sum_comm]
        apply Finset.sum_eq_zero
        intro z _
        simpa only [Finset.mul_sum,mul_ite,mul_zero,mul_one] using congrArg (f z * ·) (even z)
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2.1
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
/- At most two Euler components suffice when every edge is either wholly
active or wholly unused. A crossing unused edge contributes the two odd ends. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type}

def Respects (J : E → A → Prop) (f : A → Bit) : Prop :=
  ∀ e x y, J e x → J e y → f x = f y

def AtMostTwo (J : E → A → Prop) : Prop :=
  ∃ p : A → Bit, Respects J p ∧ ∀ f, Respects J f → ∀ x y, p x = p y → f x = f y

theorem bit_split (a b : Bit) (h : a ≠ b) (c : Bit) : c = a ∨ c = b :=
  (by decide : ∀ a b : Bit, a ≠ b → ∀ c : Bit, c = a ∨ c = b) a b h c

theorem control_of_card [Fintype A] [Nonempty A] (C : Finset (A → Bit))
    (h0 : 0 ∈ C) (h1 : 1 ∈ C) (hc : ∀ f ∈ C, f + 1 ∈ C) (small : C.card ≤ 4) :
    ∃ p ∈ C, ∀ f ∈ C, ∀ x y, p x = p y → f x = f y := by
  by_cases hn : ∃ f ∈ C, ∃ x y, f x ≠ f y
  · obtain ⟨p,hp,x,y,ne⟩ := hn
    have d0 : p ≠ 0 := by intro h; exact ne (by rw [h]; rfl)
    have d1 : p ≠ 1 := by intro h; exact ne (by rw [h]; rfl)
    have a0 : p + 1 ≠ 0 := by intro h; exact ne (add_right_cancel
      ((congrFun h x).trans (congrFun h y).symm) : p x = p y)
    have a1 : p + 1 ≠ 1 := by simpa using d0
    have ap : p + 1 ≠ p := by simp
    have sub : ({p + 1,p,0,1} : Finset (A → Bit)) ⊆ C := by
      intro f hf
      simp only [mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl|rfl
      · exact hc _ hp
      · exact hp
      · exact h0
      · exact h1
    have eq := eq_of_subset_of_card_le sub (by simpa [ap,a0,a1,d0,d1] using small)
    refine ⟨p,hp,?_⟩
    intro f hf u v huv
    rw [← eq,mem_insert,mem_insert,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> simp [huv]
  · push Not at hn
    exact ⟨0,h0,fun f hf u v _ => hn f hf u v⟩

variable [Fintype E] [Fintype A]

theorem path_of_atMostTwo [Nonempty E] [Nonempty A] [DecidableEq E]
    (H J : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hj : ∀ e x, J e x → H e x)
    (sat : ∀ e x y, J e x → H e y → J e y)
    (pair : Pairs J) (even : EvenAt J) (linked : LinksAll H) (two : AtMostTwo J)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨p,hp,controller⟩ := two
  by_cases good : Respects H p
  · exact path_of_even H J hn hj pair even
      (fun f hf x y => controller f hf x y (linked p good x y)) Γ adj
  unfold Respects at good
  push Not at good
  obtain ⟨e,x,y,hx,hy,hxy⟩ := good
  have off : ∀ z, ¬ J e z := fun z h =>
    hxy (hp e x y (sat e z x h hx) (sat e z y h hy))
  have pick : ∀ i, ∃ u v, H i u ∧ H i v ∧
      (i = e → u = x ∧ v = y) ∧
      (∀ f : A → Bit, f u + f v =
        (∑ z, if J i z then f z else 0) + if i = e then f x + f y else 0) ∧
      ∀ z, J i z → z = u ∨ z = v := by
    intro i
    by_cases hie : i = e
    · subst i
      exact ⟨x,y,hx,hy,fun _ => ⟨rfl,rfl⟩,fun f => by simp [off],fun z h => (off z h).elim⟩
    by_cases h : ∃ z, J i z
    · obtain ⟨z,hz⟩ := h
      obtain ⟨w,hne,hzw⟩ := pair i z hz
      refine ⟨z,w,hj i z hz,hj i w ((hzw _).mpr (.inr rfl)),by simp [hie],?_,fun a => (hzw a).mp⟩
      intro f
      rw [two_sum _ z w hne hzw,if_neg hie,add_zero]
    · push Not at h
      obtain ⟨z,hz⟩ := hn i
      exact ⟨z,z,hz,hz,by simp [hie],fun f => by simp [h,hie,bit_add],fun z h' => (h z h').elim⟩
  choose l r he using pick
  have link : Linked l r := by
    intro f hf
    have jf : Respects J f := by
      intro i a b ha hb
      rcases (he i).2.2.2.2 a ha with rfl|rfl <;>
        rcases (he i).2.2.2.2 b hb with rfl|rfl <;> simp [hf]
    obtain ⟨he1,he2⟩ := (he e).2.2.1 rfl
    have heq : f x = f y := by simpa [he1,he2] using hf e
    have const : ∀ z, f z = f x := by
      intro z
      rcases bit_split _ _ hxy (p z) with h|h
      · exact controller f jf _ _ h
      · exact (controller f jf _ _ h).trans heq.symm
    exact fun a b => (const a).trans (const b).symm
  have bound : Boundary l r x y := by
    intro f
    have clear : (∑ i, ∑ z, if J i z then f z else 0) = 0 := by
      rw [sum_comm]
      apply Finset.sum_eq_zero
      intro z _
      simpa only [Finset.mul_sum,mul_ite,mul_zero,mul_one] using congrArg (f z * ·) (even z)
    calc
      _ = ∑ i, ((∑ z, if J i z then f z else 0) + if i = e then f x + f y else 0) :=
        Finset.sum_congr rfl fun i _ => (he i).2.2.2.1 f
      _ = _ := by rw [sum_add_distrib,clear]; simp
  have hit : ∀ i a, Touch l r i a → H i a := by
    intro i a hi
    rcases hi with rfl|rfl
    · exact (he i).1
    · exact (he i).2.1
  exact path_of_open Γ link bound (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj))

end
end Gillibert.Clique
end

section
/- Right translation preserves the coset incidence structure.  A canonical
worst obstruction in the linear selection theorem is therefore invariant. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def hit (v : Vertex G S) (x : G) : Prop := point v.1 x = v

theorem hit_iff {v : Vertex G S} {x : G} :
    hit v x ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,a⟩ := v
  simp [hit,point]

theorem hit_adj (x : G) (v w : Vertex G S) (hv : hit v x) (hw : hit w x) (h : v ≠ w) :
    (gGraph G S).Adj v w := by
  refine ⟨?_,x,hit_iff.mp hv,hit_iff.mp hw⟩
  exact fun eq => h ((show point v.1 x = v from hv).symm.trans
    ((congrArg (fun s : S => point s x) eq).trans hw))

theorem point_translate {s : S} {x y : G} (g : G) (hxy : point s x = point s y) :
    point s (x*g) = point s (y*g) := by
  rw [pt_eq] at hxy ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hxy

def translate (g : G) (v : Vertex G S) : Vertex G S :=
  point v.1 ((pt_covers v).choose * g)

theorem translate_hit (g : G) {v : Vertex G S} {x : G} (hx : hit v x) :
    hit (translate g v) (x*g) := by
  exact point_translate g ((show point v.1 x = v from hx).trans (pt_covers v).choose_spec.symm)

theorem translate_injective (g : G) :
    Function.Injective (translate g : Vertex G S → Vertex G S) := by
  have inv : Function.LeftInverse (translate g⁻¹) (translate g : Vertex G S → Vertex G S) := by
    intro v
    obtain ⟨x,hx⟩ := pt_covers v
    have hu := translate_hit g⁻¹ (translate_hit g (v := v) (x := x) hx)
    change point v.1 (x*g*g⁻¹) = translate g⁻¹ (translate g v) at hu
    rw [mul_inv_cancel_right,hx] at hu
    exact hu.symm
  exact inv.injective

def shift (g : G) : Signals G ≃ₗ[Bit] Signals G :=
  LinearEquiv.funCongrLeft Bit (Bool → Bit) (Equiv.mulRight g)

theorem crossed [Fintype (Vertex G S)] {U : Space (Signals G)} {v : Vertex G S} :
    v ∈ seen kernels (admissible hit) U ↔
      ∃ x y, hit v x ∧ hit v y ∧ ∃ f ∈ U, ∃ b, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,⟨hx,hy⟩,hu⟩
    refine ⟨x,y,hx,hy,?_⟩
    by_contra hn
    apply hu
    intro f hf
    exact Classical.byContradiction fun h => hn ⟨f,hf,b,h⟩
  · rintro ⟨x,y,hx,hy,f,hf,b,hb⟩
    exact ⟨(b,x,y),⟨hx,hy⟩,fun h => hb (h hf)⟩

def Stable (U : Space (Signals G)) : Prop :=
  ∀ (g : G) (f : Signals G), f ∈ U → (fun x => f (x*g)) ∈ U

theorem stable_of_max [Fintype (Vertex G S)]
    {m : ℕ} {U : Space (Signals G)}
    (hb : Bound kernels (admissible (hit (G := G) (S := S))) m)
    (hu : Tight kernels (admissible (hit (G := G) (S := S))) m U)
    (hc : ∀ W, Tight kernels (admissible (hit (G := G) (S := S))) m W → W ≤ U) :
    Stable U := by
  intro g f hf
  let W := U.map (shift g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (shift g).toLinearMap (shift g).injective U).finrank_eq
  have le : (seen kernels (admissible (hit (G := G) (S := S))) W).card ≤
            (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
    apply Finset.card_le_card_of_injOn (translate g) _ (translate_injective g).injOn
    intro v hv
    obtain ⟨x,y,hx,hy,_,⟨p,hp,rfl⟩,b,hn⟩ := crossed.mp hv
    exact crossed.mpr ⟨_,_,translate_hit g hx,translate_hit g hy,p,hp,b,hn⟩
  have hw : Tight kernels (admissible (hit (G := G) (S := S))) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)

def constGroup {U : Space (Signals G)} (hs : Stable U) : Subgroup G where
  carrier := {x | ∀ f ∈ U, f x = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy f hf
    have h := hx _ (hs y f hf)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hy f hf)
  inv_mem' := by
    intro x hx f hf
    have h := hx _ (hs x⁻¹ f hf)
    simpa only [one_mul,mul_inv_cancel] using h.symm

theorem const_right {U : Space (Signals G)} (hs : Stable U)
    {x y : G} (h : y * x⁻¹ ∈ constGroup hs) {f : Signals G} (hf : f ∈ U) :
    f y = f x := by
  have hh := h _ (hs x f hf)
  simpa only [one_mul,inv_mul_cancel_right] using hh

theorem crossing_outside [Fintype (Vertex G S)]
    {U : Space (Signals G)} (hs : Stable U) (v : Vertex G S)
    (hv : (v.1 : G) ∉ constGroup hs) :
    v ∈ seen kernels (admissible hit) U := by
  apply crossed.mpr
  obtain ⟨x,hx⟩ := pt_covers v
  let s : G := v.1
  have hx' : hit v (s*x) := by
    refine Eq.trans ?_ hx
    apply Eq.symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  refine ⟨s*x,x,hx',hx,?_⟩
  by_contra hn
  apply hv
  intro f hf
  ext b
  have he : (fun y => f (y*x⁻¹)) (s*x) b = (fun y => f (y*x⁻¹)) x b :=
    Classical.byContradiction fun ne => hn ⟨_,hs x⁻¹ f hf,b,ne⟩
  simpa only [mul_inv_cancel_right,mul_inv_cancel] using he

/-- Connectivity forces every subgroup containing S to be the full group. -/
theorem generated_by (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hsub : S ⊆ H) : H = ⊤ := by
  let good := fun v : Vertex G S => ∀ x, hit v x → x ∈ H
  have extend : ∀ v x, hit v x → x ∈ H → good v := by
    intro v x hx hx' y hy
    have hxy := (pt_eq v.1 x y).mp
      ((show point v.1 x = v from hx).trans (show point v.1 y = v from hy).symm)
    have h' : y * x⁻¹ ∈ H := (Subgroup.zpowers_le.mpr (hsub v.1.property)) hxy
    simpa using H.mul_mem h' hx'
  have walk : ∀ {u v}, (gGraph G S).Walk u v → good u → good v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h _ ih =>
      intro hu
      obtain ⟨_,x,hx,hy⟩ := h
      exact ih (extend w x (hit_iff.mpr hy) (hu x (hit_iff.mpr hx)))
  let s : S := ⟨hs.choose,hs.choose_spec⟩
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected (point s 1) (point s x)
  exact walk p (extend _ 1 rfl H.one_mem) x rfl

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem point_step (s : S) (x : G) : point s x = point s (s * x) := by
  rw [pt_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem point_pair [Finite G] (s : S) (hs : orderOf (s : G) = 2)
    (x z : G) (hz : point s x = point s z) : z = x ∨ z = s * x := by
  have hh := (pt_eq s x z).mp hz
  obtain ⟨i,hi⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hh)
  rw [← pow_mod_orderOf,hs] at hi
  have aux : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have he := (congrArg (· * x) hi).symm
  rw [inv_mul_cancel_right] at he
  rcases aux with h|h
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)

def byTag (s : S) (x : G) := (s : G) * x

theorem swap_tag (s : S) (hs : orderOf (s : G) = 2) : Swap (byTag s) := by
  constructor
  · intro x
    have hh := pow_orderOf_eq_one (s : G)
    rw [hs,pow_two] at hh
    simp [byTag,← mul_assoc,hh]
  · intro x he
    have h : (s : G) = 1 := mul_right_cancel (he.trans (one_mul x).symm)
    have h' := orderOf_eq_one_iff.mpr h
    omega

variable [Finite G]

theorem tags_observe (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2)
    (same : ∀ x, a (byTag (a x) x) = a x)
    (x : G) :
    ∃ y, y ≠ x ∧ ∀ z, (point (a x) x = point (a z) z ∨ point (a x) x = point (b z) z) ↔
      z = x ∨ z = y := by
  refine ⟨byTag (a x) x,(swap_tag _ (ha x)).ne x,?_⟩
  intro z
  constructor
  · rintro (h|h)
    · have he : a x = a z := congrArg Sigma.fst h
      rw [← he] at h
      exact point_pair _ (ha x) x z h
    · have he : a x = b z := congrArg Sigma.fst h
      rw [← he] at h
      rcases point_pair _ (ha x) x z h with rfl|rfl
      · exact (ne _ he.symm).elim
      · exact (ne _ (he.symm.trans (same x).symm)).elim
  · rintro (rfl|rfl)
    · exact .inl rfl
    · left
      rw [same]
      exact point_step _ _

/-- Two pointwise distinct labels per point yield a tour if both choices
give involutions on points and their joint orbit is all of G. -/
theorem path_of_pairings (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2) (hb : ∀ x, orderOf (b x : G) = 2)
    (sa : ∀ x, a (byTag (a x) x) = a x) (sb : ∀ x, b (byTag (b x) x) = b x)
    (joint : ∀ f : G → Bit, (∀ x, f (byTag (a x) x) = f x) →
      (∀ x, f (byTag (b x) x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (a 1) 1⟩
  let J := fun v x => v = point (a x) x ∨ v = point (b x) x
  refine path_of_even hit J pt_covers ?_ ?_ ?_ ?_ _ hit_adj
  · intro v x hv
    rcases hv with rfl|rfl <;> exact rfl
  · intro e x he
    rcases he with rfl|rfl
    · exact tags_observe a b ne ha sa x
    · obtain ⟨y,hne,h⟩ := tags_observe b a (fun z => (ne z).symm) hb sb x
      exact ⟨y,hne,fun z => or_comm.trans (h z)⟩
  · intro x
    have hne : point (b x) x ≠ point (a x) x := fun h => ne x (congrArg Sigma.fst h)
    exact (two_sum (fun e => J e x) _ _ hne (fun _ => Iff.rfl) (fun _ => 1)).trans
      (bit_add _)
  · intro f hf
    apply joint f
    · intro x
      apply hf (point (a x) x) _ x _ (.inl rfl)
      exact .inl (by rw [sa]; exact point_step _ _)
    · intro x
      apply hf (point (b x) x) _ x _ (.inr rfl)
      exact .inr (by rw [sb]; exact point_step _ _)

theorem path_of_square_system (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : orderOf (a : G) = 2) (hb : orderOf (b : G) = 2) (hc : orderOf (c : G) = 2)
    (comm : Commute (a : G) (b : G))
    (joint : ∀ f : G → Bit, (∀ x, f (byTag c x) = f x) →
       (∀ x, f (byTag a x) = f x) → (∀ x, f (byTag b x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have com : Function.Commute (byTag a) (byTag b) := by
    intro x
    simp only [byTag,← mul_assoc,comm.eq]
  have diff : ∀ x, byTag a x ≠ byTag b x := fun _ h => ab (Subtype.ext (mul_right_cancel h))
  obtain ⟨s,hs,obs⟩ := square_linked (swap_tag a ha) (swap_tag b hb) (swap_tag c hc)
    com diff joint
  let m := fun x => if s x then a else b
  refine path_of_pairings (fun _ => c) m ?_ (fun _ => hc) ?_ (fun _ => rfl) ?_ ?_
  · intro x
    unfold m
    split <;> assumption
  · intro x
    unfold m
    split <;> assumption
  · intro x
    cases t : s x <;> simp [m,t,(hs x).1,(hs x).2]
  · intro f fc fm
    apply obs f
    refine mem_obs.mpr ⟨fc,?_⟩
    intro x
    cases t : s x <;> simpa [choosePair,m,t] using fm x

omit [Finite G] in
theorem coloring_constant (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (f : G → Bit) (keep : ∀ s : S, ∀ x, f (byTag s x) = f x) :
    ∀ x y, f x = f y := by
  let K : Subgroup G :=
    { carrier := {g | ∀ x, f (g*x) = f x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc,ha _,hb _]
      inv_mem' := by
        intro a ha x
        simpa using (ha (a⁻¹*x)).symm }
  have eq := generated_by hs hc K (fun a ha => keep ⟨a,ha⟩)
  intro x y
  have h : x*y⁻¹ ∈ K := eq.ge (Subgroup.mem_top _)
  simpa using h y

/-- Three distinct involutions with a commuting pair. -/
theorem square_tags (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (orders : ∀ s : S, orderOf (s : G) = 2)
    (comm : Commute (a : G) (b : G)) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_square_system a b c ab ac bc (orders a) (orders b) (orders c) comm
  intro f fc fa fb
  apply coloring_constant (S := S) ⟨(a : G),a.property⟩ hc f
  intro s
  rcases all s with h|h|h <;> rw [h] <;> assumption


end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Fintype G]

theorem path_of_cover (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ord : ∀ s : S, orderOf (s : G) = 2)
    (sa : ∀ x, a (byTag (a x) x) = a x) (sb : ∀ x, b (byTag (b x) x) = b x)
    (connected : (gGraph G S).Connected)
    (count : (Obs (fun x => byTag (a x) x) (fun x => byTag (b x) x)).card ≤ 4) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (a 1) 1⟩
  let J := fun v x => v = point (a x) x ∨ v = point (b x) x
  have sub : ∀ v x, J v x → hit v x := by
    intro v x hv
    rcases hv with rfl|rfl <;> exact rfl
  have pairs : Pairs J := by
    intro e x he
    rcases he with rfl|rfl
    · exact tags_observe a b ne (fun x => ord _) sa x
    · obtain ⟨y,hne,h⟩ := tags_observe b a (fun z => (ne z).symm) (fun x => ord _) sb x
      exact ⟨y,hne,fun z => or_comm.trans (h z)⟩
  have sat : ∀ e x y, J e x → hit e y → J e y := by
    intro e x y hx hy
    obtain ⟨u,hne,hxu⟩ := pairs e x hx
    have hu := sub e u ((hxu u).mpr (.inr rfl))
    have hu' := point_pair e.1 (ord _) x u ((sub e x hx).trans hu.symm)
    have hy' := point_pair e.1 (ord _) x y ((sub e x hx).trans hy.symm)
    exact (hxu y).mpr (hy'.imp_right (fun h => h.trans (hu'.resolve_left hne).symm))
  have even : EvenAt J := by
    intro x
    have hne : point (b x) x ≠ point (a x) x := fun h => ne x (congrArg Sigma.fst h)
    exact (two_sum (fun e => J e x) _ _ hne (fun _ => Iff.rfl) (fun _ => 1)).trans
      (bit_add _)
  have link : LinksAll (hit (G := G) (S := S)) := by
    intro f hf
    apply coloring_constant (S := S) ⟨_,(a 1).property⟩ connected f
    intro s x
    exact hf (point s x) _ x (point_step s x).symm rfl
  have two : AtMostTwo J := by
    let C := Obs (fun x => byTag (a x) x) (fun x => byTag (b x) x)
    have iff : ∀ f, f ∈ C ↔ Respects J f := by
      intro f
      constructor
      · intro hf e x y hx hy
        have hxy := point_pair e.1 (ord _) x y ((sub e x hx).trans (sub e y hy).symm)
        rcases hxy with h|h
        · rw [h]
        rw [h]
        rcases hx with rfl|rfl
        · exact ((mem_obs.mp hf).1 x).symm
        · exact ((mem_obs.mp hf).2 x).symm
      · intro h
        refine mem_obs.mpr ⟨?_,?_⟩ <;> intro x
        · apply h (point (a x) x) _ x _ (.inl rfl)
          exact .inl (by rw [sa]; exact point_step _ _)
        · apply h (point (b x) x) _ x _ (.inr rfl)
          exact .inr (by rw [sb]; exact point_step _ _)
    have add : ∀ f ∈ C, f + 1 ∈ C := by
      intro f hf
      apply (iff _).mpr
      intro e x y hx hy
      exact congrArg (· + 1) ((iff _).mp hf e x y hx hy)
    obtain ⟨p,hp,hc⟩ := control_of_card C ((iff _).mpr (fun _ _ _ _ _ => rfl))
      ((iff _).mpr (fun _ _ _ _ _ => rfl)) add count
    exact ⟨p,(iff _).mp hp,fun f hf => hc f ((iff _).mpr hf)⟩
  exact path_of_atMostTwo hit J pt_covers sub sat pairs even link two _ hit_adj

/-- On each alternating a,b-cycle choose the a- or b-matching.
The other fixed color c joins those edges. Even two components suffice. -/
theorem turns (a b c : S) (ac : a ≠ c) (bc : b ≠ c)
    (ord : ∀ s : S, orderOf (s : G) = 2)
    (connected : (gGraph G S).Connected)
    (s : G → Bool) (hs : Locks (byTag a) (byTag b) s)
    (count : (Obs (byTag c) (choosePair (byTag a) (byTag b) s)).card ≤ 4) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let m := fun x => if s x then a else b
  apply path_of_cover (fun _ => c) m _ ord (fun _ => rfl) _ connected
  · have eq : (fun x => byTag (m x) x) = choosePair (byTag a) (byTag b) s := by
      ext x
      cases t : s x <;> simp [m,choosePair,t]
    rw [eq]
    exact count
  · intro x
    unfold m
    split <;> assumption
  · intro x
    cases t : s x <;> simp [m,t,(hs x).1,(hs x).2]


end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz Polar
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Fintype G]

namespace Hex

def same (a c : S) : Setoid G where
  r := fun x y => ∀ f ∈ Obs (byTag c) (byTag a), f x = f y
  iseqv := ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,
    fun h k f hf => (h f hf).trans (k f hf)⟩

abbrev Node (a c : S) := Quotient (same a c)
def node (a c : S) (x : G) : Node a c := Quotient.mk _ x

theorem nodeA (a c : S) (x : G) : node a c (byTag a x) = node a c x :=
  Quotient.sound (fun _ hf => (mem_obs.mp hf).2 x)

theorem nodeC (a c : S) (x : G) : node a c (byTag c x) = node a c x :=
  Quotient.sound (fun _ hf => (mem_obs.mp hf).1 x)

theorem node_initial (a c : S) (g : G → Bit) (hg : g ∈ Obs (byTag c) (byTag a)) :
    ∃ f : Node a c → Bit, ∀ z, f (node a c z) = g z :=
  ⟨Quotient.lift g (fun _ _ h => h _ hg),fun _ => rfl⟩

theorem right (a c : S) (x y g : G) (h : (same a c).r x y) :
    (same a c).r (x*g) (y*g) := by
  intro f hf
  apply h (fun z => f (z*g))
  obtain ⟨hc,ha⟩ := mem_obs.mp hf
  apply mem_obs.mpr
  constructor
  · intro z
    simpa [byTag,mul_assoc] using hc (z*g)
  · intro z
    simpa [byTag,mul_assoc] using ha (z*g)

def translate (a c : S) (g : G) : Node a c ≃ Node a c :=
  Quotient.congr (Equiv.mulRight g) (by
    intro x y
    refine ⟨right a c x y g,?_⟩
    intro h
    simpa using right a c (x*g) (y*g) g⁻¹ h)

omit [Fintype G] in
def r (a b : S) (z : G) := byTag a (byTag b z)

omit [Fintype G] in
theorem r_mul (a b : S) (z g : G) : r a b (z*g) = r a b z * g := by
  simp [r,byTag,mul_assoc]

omit [Fintype G] in
theorem r3 (a b : S) (m : ((a : G) * b)^3 = 1) (z : G) :
    r a b (r a b (r a b z)) = z := by
  simpa [r,byTag,pow_succ,mul_assoc] using congrArg (· * z) m

theorem node_diff {a b c : S} {x : G} (diff : node a c x ≠ node a c (r a b x)) :
    ∀ z, node a c z ≠ node a c (r a b z) := by
  intro z eq
  have he : node a c (z*(z⁻¹*x)) = node a c (r a b z*(z⁻¹*x)) :=
    congrArg (translate a c (z⁻¹*x)) eq
  rw [← r_mul,mul_inv_cancel_left] at he
  exact diff he

def triple (a b c : S) (m : ((a : G) * b)^3 = 1)
    (diff : ∀ z, node a c z ≠ node a c (r a b z)) : Tri (Node a c) G where
  x := node a c
  y := fun z => node a c (r a b z)
  z := fun z => node a c (r a b (r a b z))
  xy := diff
  xz := fun z => by simpa [r3 a b m] using (diff (r a b (r a b z))).symm
  yz := fun z => diff (r a b z)

theorem triple_uniform (a b c : S) (m : ((a : G) * b)^3 = 1)
    (diff : ∀ z, node a c z ≠ node a c (r a b z)) : (triple a b c m diff).Uniform := by
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    exact ⟨x,rfl⟩
  · intro i j
    let g := i⁻¹*j
    refine ⟨Equiv.mulRight g,translate a c g,⟨fun _ => rfl,?_,?_⟩,mul_inv_cancel_left _ _⟩
    · intro z
      exact congrArg (node a c) (r_mul a b z g)
    · intro z
      change node a c (r a b (r a b (z*g))) = node a c (r a b (r a b z)*g)
      rw [r_mul,r_mul]

theorem triple_cyclic (a b c : S) (m : ((a : G) * b)^3 = 1)
    (diff : ∀ z, node a c z ≠ node a c (r a b z)) : (triple a b c m diff).Cyclic :=
  fun i => ⟨⟨r a b i,rfl,rfl⟩,r a b (r a b i),rfl,congrArg (node a c) (r3 a b m i)⟩

theorem triple_connected (a b c : S) (m : ((a : G) * b)^3 = 1)
    (diff : ∀ z, node a c z ≠ node a c (r a b z))
    (joint : ∀ f : G → Bit, (∀ x, f (byTag c x) = f x) →
       (∀ x, f (byTag a x) = f x) → (∀ x, f (byTag b x) = f x) → ∀ x y, f x = f y) :
    (triple a b c m diff).Connected := by
  intro P hp u v
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  obtain ⟨y,rfl⟩ := Quotient.exists_rep v
  let f : G → Bit := fun z => if P (node a c z) then 1 else 0
  have hc : ∀ z, f (byTag c z) = f z := by intro z; simp [f,nodeC]
  have ha : ∀ z, f (byTag a z) = f z := by intro z; simp [f,nodeA]
  have hb : ∀ z, f (byTag b z) = f z := by
    intro z
    have e : P (node a c z) ↔ P (node a c (byTag a (byTag b z))) := hp z
    rw [nodeA] at e
    simp [f,e]
  have same := joint f hc ha hb x y
  change P (node a c x) ↔ P (node a c y)
  by_cases hx : P (node a c x) <;> by_cases hy : P (node a c y) <;>
    simp [f,hx,hy] at same ⊢

end Hex

/-- An alternating a,b-hexagon can serve as one triple in the loose forest
on a,c-cycles. A switch on a selected hexagon joins three cycles. -/
theorem hex_tags (a b c : S) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (ord : ∀ s : S, orderOf (s : G) = 2)
    (m : ((a : G) * b)^3 = 1) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have joint : ∀ f : G → Bit, (∀ x, f (byTag c x) = f x) →
      (∀ x, f (byTag a x) = f x) → (∀ x, f (byTag b x) = f x) → ∀ x y, f x = f y := by
    intro f fc fa fb
    apply coloring_constant ⟨_,a.property⟩ hc f
    intro s x
    rcases all s with rfl|rfl|rfl
    · exact fa _
    · exact fb _
    · exact fc _
  by_cases h : ∀ z, Hex.node a c z = Hex.node a c (Hex.r a b z)
  · apply path_of_pairings (fun _ => c) (fun _ => a) (fun _ => ac)
      (fun _ => ord _) (fun _ => ord _) (fun _ => rfl) (fun _ => rfl)
    intro f fc fa
    apply joint f fc fa
    have obs : f ∈ Obs (byTag c) (byTag a) := mem_obs.mpr ⟨fc,fa⟩
    intro z
    exact ((fa (byTag b z)).symm.trans ((Quotient.exact (h z)) _ obs).symm)
  push Not at h
  obtain ⟨z,hz⟩ := h
  have diff := Hex.node_diff hz
  let t := Hex.triple a b c m diff
  have sys : Hex t (byTag a) (byTag b) (byTag c) :=
    ⟨swap_tag _ (ord _),swap_tag _ (ord _),swap_tag _ (ord _),
      Hex.nodeA _ _,Hex.nodeC _ _,fun _ => rfl,fun _ => rfl,Hex.r3 a b m⟩
  let _ := Fintype.ofFinite (Hex.Node a c)
  obtain ⟨s,hs,obs⟩ := sys.solve (Hex.triple_connected _ _ _ _ _ joint)
    (Hex.triple_uniform _ _ _ _ _) (Hex.triple_cyclic _ _ _ _ _) (Hex.node_initial _ _)
  exact turns a b c ac bc ord hc s hs obs


end
end Gillibert.Clique
end

section
open Gillibert
open OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro G grp fin S hc three ord a b ab h
  let _ := Fintype.ofFinite G
  obtain ⟨c,ac,bc,all⟩ := third three a b ab
  rcases h with m|m
  · exact Clique.square_tags a b c ab ac bc all ord m hc
  · exact Clique.hex_tags a b c ac bc all ord m hc
end
