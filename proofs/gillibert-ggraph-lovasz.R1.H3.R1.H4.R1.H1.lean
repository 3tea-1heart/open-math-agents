import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1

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
/- Local symplectic coordinates over a field of characteristic two. -/
namespace Gillibert.Medial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [CharP K 2]
abbrev V2 (K : Type) := K × K

theorem twice (a : K) : a+a=0 := by
  rw [← two_mul,show (2:K)=0 by exact_mod_cast CharP.cast_eq_zero K 2,zero_mul]

theorem cancel₂ {a b : K} : a+b=0 ↔ a=b := by
  constructor
  · intro h
    calc
      a = a+(b+b) := by rw [twice,add_zero]
      _ = b := by rw [← add_assoc,h,zero_add]
  · rintro rfl; exact twice _

omit [CharP K 2] in
def pair (x y : V2 K) : K := x.1*y.2 + x.2*y.1

theorem pair_self (x : V2 K) : pair x x = 0 := by
  unfold pair
  rw [mul_comm x.2,twice]

omit [CharP K 2] in
theorem pair_symm (x y : V2 K) : pair x y = pair y x := by unfold pair; ring

omit [CharP K 2] in
@[simp] theorem pair_zero (x : V2 K) : pair x 0 = 0 := by simp [pair]

omit [CharP K 2] in
@[simp] theorem zero_pair (x : V2 K) : pair 0 x = 0 := by simp [pair]

omit [CharP K 2] in
theorem pair_add (x y z : V2 K) : pair x (y+z) = pair x y + pair x z := by
  simp [pair]; ring

omit [CharP K 2] in
theorem add_pair (x y z : V2 K) : pair (x+y) z = pair x z + pair y z := by
  simp [pair]; ring

omit [CharP K 2] in
@[simp] theorem pair_smul (x : V2 K) (a : K) (y : V2 K) :
    pair x (a • y) = a * pair x y := by simp [pair]; ring

omit [CharP K 2] in
@[simp] theorem smul_pair (a : K) (x y : V2 K) :
    pair (a • x) y = a * pair x y := by simp [pair]; ring

theorem scale {x y : V2 K} (hx : x ≠ 0) (e : pair x y = 0) : ∃ t : K, t • x = y := by
  have eq := cancel₂.mp e
  by_cases a : x.1 = 0
  · have b : x.2 ≠ 0 := fun h => hx (Prod.ext a h)
    have c : y.1 = 0 := (mul_eq_zero.mp (eq.symm.trans (by rw [a,zero_mul]))).resolve_left b
    exact ⟨y.2/x.2,Prod.ext (by simp [a,c]) (div_mul_cancel₀ _ b)⟩
  refine ⟨y.1/x.1,Prod.ext (div_mul_cancel₀ _ a) ?_⟩
  change y.1/x.1*x.2 = y.2
  rw [div_mul_eq_mul_div,div_eq_iff a,mul_comm y.1,← eq,mul_comm]

theorem pair_trans {x y z : V2 K} (hy : y ≠ 0)
    (a : pair x y = 0) (b : pair y z = 0) : pair x z = 0 := by
  obtain ⟨c,rfl⟩ := scale hy b
  rw [pair_smul,a,mul_zero]

omit [CharP K 2] in
def move (σ : K ≃+* K) (x : V2 K) : V2 K := (σ x.1,σ x.2)

omit [CharP K 2] in
theorem pair_move (σ : K ≃+* K) (x y : V2 K) :
    pair (move σ x) (move σ y) = σ (pair x y) := by simp [move,pair]

omit [CharP K 2] in
theorem move_ne (σ : K ≃+* K) {x : V2 K} (hx : x ≠ 0) : move σ x ≠ 0 := by
  intro e
  exact hx (Prod.ext (by simpa [move] using congrArg Prod.fst e)
    (by simpa [move] using congrArg Prod.snd e))

omit [CharP K 2] in
theorem move_smul (σ : K ≃+* K) (a : K) (x : V2 K) :
    move σ (a • x) = σ a • move σ x := by ext <;> simp [move]

theorem twice_vec (x : V2 K) : x+x=0 := Prod.ext (twice _) (twice _)

end
end Gillibert.Medial
end

section
/- Each node has a two-coordinate displacement x and a residual r.
Changing one parameter changes r there by x. -/
namespace Gillibert.Medial
open scoped Classical
noncomputable section

structure Form (I W K : Type) [Fintype I] [Field K] where
  U : Submodule K (W → K)
  x : I → (W → K) →ₗ[K] V2 K
  r : I → (W → K) →ₗ[K] V2 K
  τ : I → K ≃+* K
  keep : ∀ i f, f ∈ U → (τ i ∘ f) ∈ U
  x_move : ∀ i j f, x j (τ i ∘ f) = move (τ i) (x j f)
  r_self : ∀ i f, r i (τ i ∘ f) = move (τ i) (r i f + x i f)
  r_other : ∀ i j f, j ≠ i → r j (τ i ∘ f) = move (τ i) (r j f)
  total : ∀ f ∈ U, ∀ g ∈ U,
    ∑ i, (pair (x i f) (r i g) + pair (r i f) (x i g)) = 0

namespace Form
variable {I W K : Type} [Fintype I] [Field K] (D : Form I W K)

def B : Submodule K (W → K) where
  carrier := {f | f ∈ D.U ∧ ∀ i, D.r i f = 0}
  add_mem' := fun {f g} h k => ⟨D.U.add_mem h.1 k.1,fun i => by rw [map_add,h.2,k.2,add_zero]⟩
  zero_mem' := ⟨D.U.zero_mem,fun _ => map_zero _⟩
  smul_mem' := fun a _ h => ⟨D.U.smul_mem a h.1,fun i => by rw [map_smul,h.2,smul_zero]⟩

def ω (i : I) (f g : W → K) : K :=
  pair (D.x i f) (D.r i g) + pair (D.r i f) (D.x i g)

def Shift (s : Set I) (f : W → K) : Prop :=
  f ∈ D.U ∧ ∀ i, D.r i f = if i ∈ s then D.x i f else 0

variable {D} {f g : W → K} {i j : I} {s t : Set I}

theorem Shift.mem (h : D.Shift s f) : f ∈ D.U := h.1

theorem Shift.at_node (h : D.Shift s f) (hi : i ∈ s) : D.r i f = D.x i f := by
  rw [h.2,if_pos hi]

theorem Shift.off (h : D.Shift s f) (hi : i ∉ s) : D.r i f = 0 := by
  rw [h.2,if_neg hi]

theorem base_shift (h : f ∈ D.B) : D.Shift ∅ f :=
  ⟨h.1,fun i => by simpa using h.2 i⟩

theorem shift_insert (h : D.Shift s f) (hi : i ∉ s) : D.Shift (insert i s) (D.τ i ∘ f) := by
  refine ⟨D.keep i _ h.1,?_⟩
  intro j
  by_cases e : j = i
  · subst j
    rw [D.r_self,D.x_move,h.off hi,zero_add,if_pos (Set.mem_insert _ _)]
  rw [D.r_other _ _ _ e,D.x_move,h.2]
  by_cases m : j ∈ s <;> simp [e,m,move]

theorem shift_one (i : I) (h : f ∈ D.B) : D.Shift {i} (D.τ i ∘ f) :=
  by simpa using shift_insert (base_shift h) (Set.notMem_empty i)

theorem shift_two (ne : i ≠ j) (h : f ∈ D.B) : D.Shift {i,j} (D.τ i ∘ (D.τ j ∘ f)) :=
  shift_insert (shift_one j h) ne

theorem ω_symm (D : Form I W K) (i : I) (f g : W → K) :
    D.ω i f g = D.ω i g f := by
  unfold ω
  rw [pair_symm (D.x i f),pair_symm (D.r i f),add_comm]

theorem ω_off (hf : D.Shift s f) (hg : D.Shift t g) (hs : i ∉ s) (ht : i ∉ t) :
    D.ω i f g = 0 := by simp [ω,hf.off hs,hg.off ht]

theorem ω_on (hf : D.Shift s f) (hg : D.Shift t g) (hs : i ∈ s) (ht : i ∉ t) :
    D.ω i f g = pair (D.x i f) (D.x i g) := by simp [ω,hf.at_node hs,hg.off ht]

theorem single_pair (hf : D.Shift {i} f) (hg : g ∈ D.B) : pair (D.x i f) (D.x i g) = 0 := by
  have z : ∑ k, D.ω k f g = 0 := D.total _ hf.1 _ hg.1
  rw [Finset.sum_eq_single i,ω_on hf (base_shift hg) rfl (Set.notMem_empty _)] at z
  · exact z
  · exact fun _ _ h => ω_off hf (base_shift hg) h (Set.notMem_empty _)
  · simp

theorem two_pair (ne : i ≠ j) (hf : D.Shift {i,j} f) (hg : g ∈ D.B) :
    pair (D.x i f) (D.x i g) + pair (D.x j f) (D.x j g) = 0 := by
  have z : ∑ k, D.ω k f g = 0 := D.total _ hf.1 _ hg.1
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset I)),
    Finset.sum_pair ne,ω_on hf (base_shift hg) (by simp) (Set.notMem_empty _),
    ω_on hf (base_shift hg) (by simp) (Set.notMem_empty _)] at z
  · exact z
  · intro k _ h
    exact ω_off hf (base_shift hg) (by simpa using h) (Set.notMem_empty _)

/-- A node is active if the unshifted solutions have nonzero projection there. -/
structure Active (D : Form I W K) where
  f : I → W → K
  ok : ∀ i, f i ∈ D.B
  nz : ∀ i, D.x i (f i) ≠ 0

namespace Active
variable (A : Active D)
def v (i : I) : V2 K := D.x i (A.f i)
def one (i : I) : W → K := D.τ i ∘ A.f i
def two (i j : I) : W → K := D.τ i ∘ (D.τ j ∘ A.f i)
theorem vn (i : I) : A.v i ≠ 0 := A.nz i
theorem one_mem (i : I) : D.Shift {i} (A.one i) := shift_one _ (A.ok i)
theorem two_mem (ne : i ≠ j) : D.Shift {i,j} (A.two i j) := shift_two ne (A.ok i)

theorem one_ne (i : I) : D.x i (A.one i) ≠ 0 := by
  rw [one,D.x_move]
  exact move_ne _ (A.nz i)

variable [CharP K 2]
theorem base_line (A : Active D) (i : I) (h : f ∈ D.B) : pair (A.v i) (D.x i f) = 0 :=
  pair_trans (A.one_ne i) ((pair_symm _ _).trans (single_pair (A.one_mem i) (A.ok i)))
    (single_pair (A.one_mem i) h)

omit [CharP K 2] in
theorem shift_line (i : I) : pair (A.v i) (move (D.τ i) (A.v i)) = 0 := by
  have h := single_pair (A.one_mem i) (A.ok i)
  rw [one,D.x_move] at h
  exact (pair_symm _ _).trans h

end Active
end Form
end
end Gillibert.Medial
end

section
namespace Gillibert.Medial.Form
open scoped Classical
noncomputable section
variable {I W K : Type} [Fintype I] [Field K] [CharP K 2] {D : Form I W K}
variable {f g : W → K} {i j k : I}

theorem ω_both {s t : Set I} (hf : D.Shift s f) (hg : D.Shift t g) (hs : i ∈ s) (ht : i ∈ t) :
    D.ω i f g = 0 := by
  rw [ω,hf.at_node hs,hg.at_node ht,twice]

theorem single_double (ne : i ≠ j) (hf : D.Shift {j} f) (hg : D.Shift {i,j} g) :
    pair (D.x i f) (D.x i g) = 0 := by
  have z : ∑ k, D.ω k g f = 0 := D.total _ hg.1 _ hf.1
  rw [Finset.sum_eq_single i,ω_on hg hf (by simp) ne, pair_symm] at z
  · exact z
  · intro k _ h
    by_cases e : k=j
    · exact ω_both hg hf (by simp [e]) e
    · exact ω_off hg hf (by simp [e,h]) e
  · simp

namespace Active
variable (A : Active D)

def Edge (i j : I) := pair (A.v i) (move (D.τ j) (A.v i)) ≠ 0

omit [CharP K 2] in
theorem irrefl (i : I) : ¬A.Edge i i := fun e => e (A.shift_line i)

theorem ne (e : A.Edge i j) : i ≠ j := by rintro rfl; exact A.irrefl _ e

theorem no_move (no : ¬A.Edge i j) {v : V2 K} (h : pair (A.v i) v = 0) :
    pair (A.v i) (move (D.τ j) v) = 0 :=
  pair_trans (move_ne _ (A.vn i)) (not_not.mp no) (by rw [pair_move,h,map_zero])

theorem no_cross (no : ¬A.Edge i j) (ne : i ≠ j) (hg : D.Shift {i,j} g) :
    pair (A.v i) (D.x i g) = 0 := by
  have h := single_double ne (shift_one j (A.ok i)) hg
  rw [D.x_move] at h
  exact pair_trans (move_ne _ (A.vn i)) (not_not.mp no) h

theorem first_cross (e : A.Edge i j) : pair (A.v i) (D.x i (A.two i j)) ≠ 0 := by
  intro z
  have a : pair (move (D.τ i) (A.v i)) (D.x i (A.two i j)) = 0 :=
    pair_trans (A.vn i) ((pair_symm _ _).trans (A.shift_line i)) z
  rw [two,D.x_move,D.x_move,pair_move] at a
  exact e ((map_eq_zero_iff _ (D.τ i).injective).mp a)

theorem edge_iff :
    A.Edge i j ↔ i ≠ j ∧ ∃ f ∈ D.B, ∃ g, D.Shift {i,j} g ∧ pair (D.x i f) (D.x i g) ≠ 0 := by
  constructor
  · exact fun e => ⟨A.ne e,_,A.ok i,_,A.two_mem (A.ne e),A.first_cross e⟩
  rintro ⟨ne,f,hf,g,hg,z⟩ bad
  exact z (pair_trans (A.vn i) ((pair_symm _ _).trans (A.base_line i hf)) (A.no_cross (fun n => n bad) ne hg))

theorem second_cross (e : A.Edge i j) : pair (A.v j) (D.x j (A.two i j)) ≠ 0 := by
  intro h
  have eq := cancel₂.mp (two_pair (A.ne e) (A.two_mem (A.ne e)) (A.ok i))
  have z : pair (D.x j (A.two i j)) (D.x j (A.f i)) = 0 :=
    pair_trans (A.vn j) ((pair_symm _ _).trans h) (A.base_line j (A.ok i))
  exact A.first_cross e ((pair_symm _ _).trans (eq.trans z))

theorem symm (e : A.Edge i j) : A.Edge j i := by
  rw [A.edge_iff]
  refine ⟨(A.ne e).symm,_,A.ok j,A.two i j,?_,A.second_cross e⟩
  rw [Set.pair_comm]
  exact A.two_mem (A.ne e)

theorem detect (e : A.Edge i j) (hf : f ∈ D.B) (z : D.x i f = 0) :
    D.x j f = 0 := by
  have h := cancel₂.mp (two_pair (A.ne e) (A.two_mem (A.ne e)) hf)
  rw [z,pair_zero] at h
  by_contra nz
  exact A.second_cross e (pair_trans nz (A.base_line _ hf) ((pair_symm _ _).trans h.symm))

theorem double_off (h : ¬A.Edge k i) (l : ¬A.Edge k j) :
    pair (A.v k) (D.x k (A.two i j)) = 0 := by
  rw [two,D.x_move,D.x_move]
  exact A.no_move h (A.no_move l (A.base_line _ (A.ok _)))

/-- The projective directions at two interacting nodes vary together.
Toggling an outside parameter preserves their joint projection. -/
theorem linked_scale (e : A.Edge i j) (ki : ¬ A.Edge i k) (kj : ¬ A.Edge j k)
    (ik : i ≠ k) (jk : j ≠ k) (hf : f ∈ D.B) :
    ∃ c : K, D.x i (D.τ k ∘ f) = c • D.x i (A.f i) ∧
      D.x j (D.τ k ∘ f) = c • D.x j (A.f i) := by
  let h := A.two i j
  let g := D.τ k ∘ f
  have hh : D.Shift {i,j} h := A.two_mem (A.ne e)
  have hg : D.Shift {k} g := shift_one _ hf
  have gp (q : I) (qk : ¬A.Edge q k) : pair (A.v q) (D.x q g) = 0 := by
    unfold g
    rw [D.x_move]
    exact A.no_move qk (A.base_line _ hf)
  have zk : pair (D.x k h) (D.x k g) = 0 := by
    apply pair_trans (A.vn k)
    · rw [pair_symm]
      exact A.double_off (fun p => ki (A.symm p)) (fun p => kj (A.symm p))
    · exact (pair_symm _ _).trans (single_pair hg (A.ok k))
  have z : ∑ q, D.ω q h g = 0 := D.total _ hh.1 _ hg.1
  have eq : pair (D.x i h) (D.x i g) = pair (D.x j h) (D.x j g) := by
    apply cancel₂.mp
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset I)),
      Finset.sum_pair (A.ne e),ω_on hh hg (by simp) ik,ω_on hh hg (by simp) jk] at z
    · exact z
    · intro l _ hl
      by_cases d : l = k
      · subst l
        rw [ω_symm,ω_on hg hh rfl (by simp [ik.symm,jk.symm]),pair_symm,zk]
      exact ω_off hh hg (by simpa using hl) d
  obtain ⟨c,hc⟩ := scale (A.vn i) (gp i ki)
  refine ⟨c,hc.symm,?_⟩
  obtain ⟨d,hd⟩ := scale (A.vn j) (gp j kj)
  obtain ⟨a,ha⟩ := scale (A.vn j) (A.base_line j (A.ok i))
  have eq' := cancel₂.mp (two_pair (A.ne e) hh (A.ok i))
  change c • D.x i (A.f i) = D.x i g at hc
  rw [← hc,← hd,pair_smul,pair_smul,eq',← ha,pair_smul,← mul_assoc] at eq
  have nn : pair (D.x j h) (A.v j) ≠ 0 := by rw [pair_symm]; exact A.second_cross e
  have ed := mul_right_cancel₀ nn eq
  change D.x j g = _
  rw [← hd,← ha,smul_smul,ed]

end Active
end
end Gillibert.Medial.Form
end

section
/- The space generated by one- and two-parameter changes is isotropic
for every weighting constant along interactions. -/
namespace Gillibert.Medial.Form
open scoped Classical
noncomputable section
variable {I W K : Type} [Fintype I] [Field K] {D : Form I W K}
variable {f g : W → K} {i j k : I}

def half (D : Form I W K) (f g : W → K) : K := ∑ i, pair (D.r i f) (D.x i g)

def weighted (D : Form I W K) (d : I → K) (f g : W → K) : K :=
  ∑ i, d i * D.ω i f g

namespace Active
variable (A : Active D)
def Patch (i : I) (f : W → K) : Prop :=
  f ∈ D.B ∨ f = A.one i ∨ ∃ j, A.Edge i j ∧ f = A.two i j

def space : Submodule K (W → K) := Submodule.span K {f | ∃ i, A.Patch i f}
theorem base_mem [Nonempty I] : D.B ≤ A.space :=
  fun _ h => Submodule.subset_span ⟨Classical.arbitrary I,Or.inl h⟩
theorem one_space (i : I) : A.one i ∈ A.space :=
  Submodule.subset_span ⟨i,Or.inr (Or.inl rfl)⟩
theorem two_space (e : A.Edge i j) : A.two i j ∈ A.space :=
  Submodule.subset_span ⟨i,Or.inr (Or.inr ⟨j,e,rfl⟩)⟩

theorem patch_mem (h : A.Patch i f) : f ∈ D.U := by
  rcases h with h | rfl | ⟨j,_,rfl⟩
  · exact h.1
  · exact (A.one_mem i).mem
  · exact D.keep _ _ (D.keep _ _ (A.ok _).1)

theorem space_le : A.space ≤ D.U :=
  Submodule.span_le.mpr (by rintro f ⟨i,h⟩; exact A.patch_mem h)

variable [CharP K 2] {d : I → K}
theorem off_patch (hd : ∀ i j, A.Edge i j → d i = d j)
    (h : A.Patch i f) (neq : d j ≠ d i) : D.r j f = 0 := by
  rcases h with h | rfl | ⟨k,e,rfl⟩
  · exact h.2 j
  · exact (A.one_mem i).off (fun e => neq (congrArg d e))
  · apply (A.two_mem (A.ne e)).off
    simp [show j ≠ i from fun p => neq (p ▸ rfl),
      show j ≠ k from fun p => neq ((congrArg d p).trans (hd i k e).symm)]

theorem far_single (hd : ∀ i j, A.Edge i j → d i = d j)
    (neq : d i ≠ d k) (hg : A.Patch k g) : pair (A.v i) (D.x i g) = 0 := by
  have ik : ¬A.Edge i k := fun e => neq (hd i k e)
  rcases hg with h | rfl | ⟨l,e,rfl⟩
  · exact A.base_line _ h
  · rw [one,D.x_move]
    exact A.no_move ik (A.base_line _ (A.ok _))
  · exact A.double_off ik (fun h => neq ((hd i _ h).trans (hd k l e).symm))

theorem far_scale (hd : ∀ i j, A.Edge i j → d i = d j)
    (neq : d i ≠ d k) (e : A.Edge i j) (hf : f ∈ D.B) :
    ∃ c : K, D.x i (D.τ k ∘ f) = c • D.x i (A.f i) ∧
      D.x j (D.τ k ∘ f) = c • D.x j (A.f i) := by
  have neq' : d j ≠ d k := fun h => neq ((hd i j e).trans h)
  exact A.linked_scale e (fun h => neq (hd i k h)) (fun h => neq' (hd j k h))
    (fun p => neq (congrArg d p)) (fun p => neq' (congrArg d p)) hf

theorem far_double (hd : ∀ i j, A.Edge i j → d i = d j)
    (neq : d i ≠ d k) (e : A.Edge i j) (hg : A.Patch k g) :
    ∃ g' ∈ D.B, D.x i g = D.x i g' ∧ D.x j g = D.x j g' := by
  rcases hg with h | rfl | ⟨l,h,rfl⟩
  · exact ⟨_,h,rfl,rfl⟩
  · obtain ⟨c,hi,hj⟩ := A.far_scale hd neq e (A.ok k)
    exact ⟨c • A.f i,D.B.smul_mem c (A.ok _),by rw [map_smul]; exact hi,
      by rw [map_smul]; exact hj⟩
  have ne' : d i ≠ d l := fun p => neq (p.trans (hd k l h).symm)
  obtain ⟨c,ci,cj⟩ := A.far_scale hd ne' e (A.ok k)
  obtain ⟨b,bi,bj⟩ := A.far_scale hd neq e (A.ok i)
  refine ⟨D.τ k c • b • A.f i,D.B.smul_mem _ (D.B.smul_mem _ (A.ok _)),?_,?_⟩
  · rw [two,D.x_move,ci,move_smul,← D.x_move,bi,map_smul,map_smul]
  · rw [two,D.x_move,cj,move_smul,← D.x_move,bj,map_smul,map_smul]

omit [CharP K 2] in
theorem half_zero (hf : f ∈ D.U) (hg : g ∈ D.B) : D.half f g = 0 := by
  simpa [half,hg.2] using D.total _ hf _ hg.1

theorem far_half (hd : ∀ i j, A.Edge i j → d i = d j)
    (neq : d i ≠ d k) (hf : A.Patch i f) (hg : A.Patch k g) : D.half f g = 0 := by
  rcases hf with h | rfl | ⟨j,e,rfl⟩
  · simp [half,h.2]
  · have h := A.one_mem i
    unfold half
    rw [Finset.sum_eq_single i,h.at_node rfl]
    · exact pair_trans (A.vn i) (single_pair h (A.ok i)) (A.far_single hd neq hg)
    · intro l _ hl
      rw [h.off hl,zero_pair]
    · simp
  · obtain ⟨g',h',gi,gj⟩ := A.far_double hd neq e hg
    have h := A.two_mem (A.ne e)
    refine Eq.trans ?_ (half_zero h.1 h')
    apply Finset.sum_congr rfl
    intro l _
    by_cases q : l ∈ ({i,j} : Set I)
    · rcases q with rfl|q
      · rw [gi]
      · have : l = j := q
        subst l; rw [gj]
    · rw [h.off q,zero_pair,zero_pair]

theorem patch_pair (hd : ∀ i j, A.Edge i j → d i = d j)
    (hf : A.Patch i f) (hg : A.Patch k g) : D.weighted d f g = 0 := by
  have split : D.weighted d f g = d i * D.half f g + d k * D.half g f := by
    unfold weighted half
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ω,pair_symm (D.x j f),mul_add,add_comm]
    congr 1
    · by_cases eq : d j = d i
      · rw [eq]
      · rw [A.off_patch hd hf eq,zero_pair,mul_zero,mul_zero]
    · by_cases eq : d j = d k
      · rw [eq]
      · rw [A.off_patch hd hg eq,zero_pair,mul_zero,mul_zero]
  rw [split]
  by_cases eq : d i = d k
  · have z := D.total _ (A.patch_mem hf) _ (A.patch_mem hg)
    rw [eq,← mul_add,half,half,← Finset.sum_add_distrib]
    convert! mul_eq_zero_of_right (d k) z using 2
    exact Finset.sum_congr rfl fun _ _ => by rw [pair_symm (D.r _ g),add_comm]
  rw [A.far_half hd eq hf hg,A.far_half hd (Ne.symm eq) hg hf,mul_zero,mul_zero,zero_add]

theorem space_pair (hd : ∀ i j, A.Edge i j → d i = d j)
    (hf : f ∈ A.space) (hg : g ∈ A.space) : D.weighted d f g = 0 := by
  have add (l m n : W → K) : D.weighted d (l+m) n = D.weighted d l n + D.weighted d m n := by
    unfold weighted
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [ω,map_add,add_pair]; ring
  have mul (a : K) (l n : W → K) : D.weighted d (a • l) n = a * D.weighted d l n := by
    unfold weighted
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [ω,map_smul,smul_pair]; ring
  have sym (l m : W → K) : D.weighted d l m = D.weighted d m l :=
    Finset.sum_congr rfl fun i _ => by rw [ω_symm]
  induction hf using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨i,hi⟩ := hl
    rw [sym]
    induction hg using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j,hj⟩ := hm
      exact A.patch_pair hd hj hi
    | zero => simp [weighted,ω]
    | add x y _ _ hx hy => rw [add,hx,hy,zero_add]
    | smul a x _ hx => rw [mul,hx,mul_zero]
  | zero => simp [weighted,ω]
  | add x y _ _ hx hy => rw [add,hx,hy,zero_add]
  | smul a x _ hx => rw [mul,hx,mul_zero]

end Active
end
end Gillibert.Medial.Form
end

section
namespace Gillibert.Medial
open scoped Classical
open Module Finset
noncomputable section

variable {K V Y I W : Type} [Field K]

theorem rank_sum [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Y] [Module K Y] (p : Submodule K V) (f : V →ₗ[K] Y) :
    finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K V) = finrank K p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  have e := (Submodule.equivMapOfInjective p.subtype p.subtype_injective
    (LinearMap.ker (f.domRestrict p))).finrank_eq
  rw [e,LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.map_comap_eq,
    Submodule.range_subtype] at h
  exact h

variable [Fintype I]

/-- A vector with its last nonzero coordinate prescribed at each index
of a set gives a rank lower bound. -/
theorem tri_rank [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    {v : Submodule K (I → Y)} (s : Finset I) (w : I → ℕ)
    (diag : ∀ i ∈ s, ∃ f ∈ v, f i ≠ 0 ∧ ∀ j, j ≠ i → w i ≤ w j → f j = 0) :
    s.card ≤ finrank K v := by
  choose f hf hn hz using fun i : s => diag i.1 i.2
  let g : s → v := fun i => ⟨f i,hf i⟩
  have li : LinearIndependent K g := by
    refine linearIndependent_iff'.mpr ?_
    intro u c h i hi
    by_contra ci
    let nz := u.filter fun j => c j ≠ 0
    obtain ⟨k,hk,hmax⟩ := nz.exists_max_image (fun j => w j.1)
      ⟨i,mem_filter.mpr ⟨hi,ci⟩⟩
    have e : ∑ j ∈ u, c j • f j k = (0 : Y) := by
      have := congrArg (fun z : v => z.val k) h
      simpa [g,Submodule.coe_sum,Finset.sum_apply] using this
    rw [Finset.sum_eq_single k] at e
    · exact (mem_filter.mp hk).2 ((smul_eq_zero.mp e).resolve_right (hn k))
    · intro j hj ne
      by_cases z : c j = 0
      · rw [z,zero_smul]
      have jk : k.1 ≠ j.1 := fun q => ne (Subtype.ext q.symm)
      rw [hz j k jk (hmax _ (mem_filter.mpr ⟨hj,z⟩)),smul_zero]
    · exact fun kn => (kn (mem_filter.mp hk).1).elim
  simpa using li.fintype_card_le_finrank

namespace Form
variable {D : Form I W K} {i j : I}
def residual (D : Form I W K) : (W → K) →ₗ[K] I → V2 K := LinearMap.pi D.r

namespace Active
variable (A : Active D)
def projected : (W → K) →ₗ[K] I → K where
  toFun f i := pair (A.v i) (D.r i f)
  map_add' f g := by ext; simp [pair_add]
  map_smul' c f := by ext; simp

def first : Submodule K (W → K) := A.space ⊓ LinearMap.ker A.projected

theorem one_first (i : I) : A.one i ∈ A.first := by
  refine ⟨A.one_space i,LinearMap.mem_ker.mpr ?_⟩
  ext j
  change pair (A.v j) (D.r j (A.one i)) = 0
  by_cases e : j = i
  · subst j
    rw [(A.one_mem i).at_node rfl,pair_symm]
    exact single_pair (A.one_mem i) (A.ok i)
  rw [(A.one_mem i).off e,pair_zero]

theorem first_rank [Nonempty I] [Finite W] :
    Fintype.card I + finrank K D.B ≤ finrank K A.first := by
  have le : D.B ≤ A.first ⊓ LinearMap.ker D.residual := by
    intro f h
    exact ⟨⟨A.base_mem h,LinearMap.mem_ker.mpr (funext fun i => by
      change pair (A.v i) (D.r i f) = 0
      rw [h.2,pair_zero])⟩,LinearMap.mem_ker.mpr (funext h.2)⟩
  have mt : Fintype.card I ≤ finrank K (A.first.map D.residual) := by
    rw [← card_univ]
    refine tri_rank _ (fun _ => 0) ?_
    intro i _
    refine ⟨_,⟨_,A.one_first i,rfl⟩,?_,fun j ne _ => (A.one_mem i).off ne⟩
    change D.r i (A.one i) ≠ 0
    rw [(A.one_mem i).at_node rfl]
    exact A.one_ne i
  rw [← rank_sum A.first D.residual]
  exact Nat.add_le_add mt (Submodule.finrank_mono le)

variable [CharP K 2]
theorem bound_ascent (w : I → ℕ) :
    (univ.filter fun i => ∃ j, A.Edge i j ∧ w j < w i).card ≤
    finrank K (A.space.map A.projected) := by
  apply tri_rank _ w
  intro i hi
  obtain ⟨j,e,hj⟩ := (mem_filter.mp hi).2
  have h := A.two_mem (A.ne e)
  refine ⟨_,⟨_,A.two_space e,rfl⟩,?_,?_⟩
  · change pair (A.v i) (D.r i (A.two i j)) ≠ 0
    rw [h.at_node (Set.mem_insert _ _)]
    exact A.first_cross e
  · intro l hl le
    have lj : l ≠ j := fun z => hj.not_ge (z ▸ le)
    change pair (A.v l) (D.r l (A.two i j)) = 0
    rw [h.off (by simp [hl,lj]),pair_zero]

theorem second_rank (many : ∀ i, ∃ j, A.Edge i j) :
    Fintype.card I ≤ 2 * finrank K (A.space.map A.projected) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let w := fun i => (e i).val
  let u := fun i => Fintype.card I - w i
  let T (f : I → ℕ) := univ.filter (fun i => ∃ j, A.Edge i j ∧ f j < f i)
  have both : T w ∪ T u = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨j,h⟩ := many i
    have ne : w i ≠ w j := fun p => A.ne h (e.injective (Fin.ext p))
    rcases lt_or_gt_of_ne ne with a|a
    · have l : w j < Fintype.card I := (e j).isLt
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,j,h,by unfold u; omega⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,j,h,a⟩))
  rw [← card_univ,← both,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (A.bound_ascent w) (A.bound_ascent u))

theorem space_large [Nonempty I] [Finite W] (many : ∀ i, ∃ j, A.Edge i j) :
    3 * Fintype.card I + 2 * finrank K D.B ≤ 2 * finrank K A.space := by
  have h : finrank K (A.space.map A.projected) + finrank K A.first = finrank K A.space :=
    rank_sum A.space A.projected
  have := A.first_rank
  have := A.second_rank many
  omega

end Active
end Form
end
end Gillibert.Medial
end

section
namespace Gillibert.Medial
open scoped Classical
open Module
noncomputable section
variable {K I W : Type} [Field K]

theorem pick {v : V2 K} (nv : v ≠ 0) : ∃ ℓ : V2 K →ₗ[K] K, ℓ v ≠ 0 := by
  by_cases a : v.1 = 0
  · exact ⟨LinearMap.snd _ _ _,fun h => nv (Prod.ext a h)⟩
  exact ⟨LinearMap.fst _ _ _,a⟩

theorem pick_zero [CharP K 2] {v w : V2 K} {ℓ : V2 K →ₗ[K] K}
    (nv : ℓ v ≠ 0) (e : pair v w = 0) (z : ℓ w = 0) : w = 0 := by
  obtain ⟨c,rfl⟩ := scale (show v ≠ 0 from fun e => nv (by rw [e,map_zero])) e
  rw [map_smul,smul_eq_mul] at z
  rw [(mul_eq_zero.mp z).resolve_right nv,zero_smul]

namespace Form
variable [Fintype I] [CharP K 2] {D : Form I W K} {i j : I}

/-- In the absence of residuals, no displacement means a constant label. -/
def Rigid (D : Form I W K) := ∀ f ∈ D.B, (∀ i, D.x i f = 0) → ∀ u v, f u = f v

namespace Active
variable (A : Active D)
def Same (i j : I) := ∀ d : I → K, (∀ a b, A.Edge a b → d a = d b) → d i = d j

theorem same_refl (i : I) : A.Same i i := fun _ _ => rfl
theorem same_symm (h : A.Same i j) : A.Same j i := fun d e => (h d e).symm
theorem same_trans {k : I} (h : A.Same i j) (h' : A.Same j k) : A.Same i k :=
  fun d e => (h d e).trans (h' d e)

theorem same_push (s : I → I) (keep : ∀ a b, A.Edge a b → A.Edge (s a) (s b))
    (h : A.Same i j) : A.Same (s i) (s j) :=
  fun d hd => h (d ∘ s) fun a b e => hd _ _ (keep a b e)

theorem colors (z : I → K) (inj : Function.Injective z) :
    ∃ d : I → K, (∀ i j, A.Edge i j → d i = d j) ∧
      ∀ i j, d i = d j ↔ A.Same i j := by
  let c (i : I) := {j | A.Same i j}
  let l (i : I) := Classical.choose (show (c i).Nonempty from ⟨i,A.same_refl i⟩)
  have hl (i : I) : A.Same i (l i) := Classical.choose_spec
    (show (c i).Nonempty from ⟨i,A.same_refl i⟩)
  have iff (i j : I) : z (l i) = z (l j) ↔ A.Same i j := by
    constructor
    · intro h
      exact A.same_trans (hl i) (A.same_symm ((inj h).symm ▸ hl j))
    · intro h
      have e : c i = c j := Set.ext fun _ =>
        ⟨A.same_trans (A.same_symm h),A.same_trans h⟩
      have hj : l i = l j := by
        unfold l
        congr 1
      rw [hj]
  exact ⟨fun i => z (l i),fun a b e => (iff _ _).mpr (fun d hd => hd a b e),iff⟩

theorem separated [Finite W] [Nonempty W] [Nonempty I] (rigid : D.Rigid)
    (many : 2 < finrank K D.B) : ∃ i j, ¬ A.Same i j := by
  by_contra! same
  let i := Classical.arbitrary I
  let w := Classical.arbitrary W
  obtain ⟨ℓ,hℓ⟩ := pick (A.vn i)
  let L : (W → K) →ₗ[K] V2 K :=
    (ℓ.comp (D.x i)).prod (LinearMap.proj w)
  have inj : Function.Injective (L.domRestrict D.B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have e : ℓ (D.x i f) = 0 := congrArg Prod.fst hf
    have z := pick_zero hℓ (A.base_line i f.2) e
    have ew : (f : W → K) w = 0 := congrArg Prod.snd hf
    have all (j : I) : D.x j f = 0 := by
      let d : I → K := fun k => if D.x k f = 0 then 0 else 1
      have hd : ∀ a b, A.Edge a b → d a = d b := by
        intro a b h
        have eq : D.x a f = 0 ↔ D.x b f = 0 :=
          ⟨A.detect h f.2,A.detect (A.symm h) f.2⟩
        simp [d,eq]
      by_contra hn
      simpa [d,z,hn] using same i j d hd
    exact Subtype.ext (funext fun u => (rigid _ f.2 all u w).trans ew)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  exact many.not_ge (by simpa [V2,Module.finrank_prod] using le)

theorem isolated_x (iso : ∀ i j, ¬A.Edge i j) {f} (hf : f ∈ A.space) (i : I) :
    pair (A.v i) (D.x i f) = 0 ∧ pair (A.v i) (D.r i f) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨j,h⟩ := h
    rcases h with h | rfl | ⟨l,e,_⟩
    · exact ⟨A.base_line _ h,by rw [h.2,pair_zero]⟩
    · have a : pair (A.v i) (D.x i (A.one j)) = 0 := by
        rw [one,D.x_move]
        exact A.no_move (iso i j) (A.base_line i (A.ok j))
      exact ⟨a,by rw [(A.one_mem j).2]; split <;> simp [a]⟩
    · exact (iso _ _ e).elim
  | zero => simp
  | add x y _ _ hx hy => simp [pair_add,hx,hy]
  | smul a x _ hx => simp [hx]

/-- If the interactions vanish, every reparametrization coming from a
permutation of the edge coordinates preserves each local line. -/
theorem isolated_line [Nonempty I] [Finite W] (iso : ∀ i j, ¬A.Edge i j)
    (L : (W → K) ≃ₗ[K] (W → K)) (c : I → K)
    (pull : ∀ f ∈ D.U, (∀ i, D.r i f = c i • D.x i f) → L.symm f ∈ D.B)
    (i : I) (f : W → K) (hf : f ∈ D.B) :
    pair (A.v i) (D.x i (L f)) = 0 := by
  choose ℓ hℓ using fun j => pick (A.vn j)
  let R : (W → K) →ₗ[K] I → K := LinearMap.pi fun j =>
    (ℓ j).comp (D.r j + c j • D.x j)
  let E := A.space ⊓ LinearMap.ker R
  let F := D.B.map L.toLinearMap
  have le : E ≤ F := by
    intro x h
    have hx : x ∈ A.space := h.1
    refine ⟨L.symm x,pull _ (A.space_le hx) ?_,L.apply_symm_apply x⟩
    intro j
    have e : ℓ j (D.r j x + c j • D.x j x) = 0 :=
      congrFun (LinearMap.mem_ker.mp h.2) j
    have h' := A.isolated_x iso hx j
    have z := pick_zero (hℓ j) (w := D.r j x + c j • D.x j x)
      (by rw [pair_add,pair_smul,h'.1,h'.2,mul_zero,zero_add]) e
    exact Prod.ext (cancel₂.mp (congrArg Prod.fst z)) (cancel₂.mp (congrArg Prod.snd z))
  have card : finrank K F = finrank K D.B :=
    (Submodule.equivMapOfInjective L.toLinearMap L.injective D.B).finrank_eq.symm
  have b : finrank K F ≤ finrank K E := by
    have r : finrank K (A.space.map R) + finrank K E = finrank K A.space := rank_sum _ _
    have u := Submodule.finrank_le (A.space.map R)
    rw [finrank_pi] at u
    have l := A.first_rank
    have w : finrank K A.first ≤ finrank K A.space :=
      Submodule.finrank_mono inf_le_left
    omega
  have e := Submodule.eq_of_le_of_finrank_eq le ((Submodule.finrank_mono le).antisymm b)
  have ef : L f ∈ E := e.symm ▸ (show L f ∈ F from ⟨f,hf,rfl⟩)
  exact (A.isolated_x iso ef.1 i).1

end Active
end Form
end
end Gillibert.Medial
end

section
/- Specializing each parameter to one of two allowed values. -/
namespace Gillibert.Medial.Form
open scoped Classical
open Module
noncomputable section
variable {K I W : Type} [Field K] [Fintype I] (D : Form I W K)

def solutions (t : I → K) : Submodule K (W → K) where
  carrier := {f | f ∈ D.U ∧ ∀ i, D.r i f = t i • D.x i f}
  add_mem' := fun {f g} h k => ⟨D.U.add_mem h.1 k.1,fun i => by
    rw [map_add,map_add,h.2,k.2,smul_add]⟩
  zero_mem' := ⟨D.U.zero_mem,fun _ => by simp⟩
  smul_mem' := fun a _ h => ⟨D.U.smul_mem a h.1,fun i => by
    rw [map_smul,map_smul,h.2,smul_comm]⟩

theorem sol_zero : D.solutions 0 = D.B := by
  ext
  change (_ ∧ ∀ i, _ = (0 : I → K) i • _) ↔ _ ∧ ∀ _, _ = 0
  simp

variable [CharP K 2] {f g : W → K} {i j : I} {s t : I → K} {D}

omit [CharP K 2] in
theorem ω_param (hf : f ∈ D.solutions s) (hg : g ∈ D.solutions t) (i : I) :
    D.ω i f g = (t i + s i) * pair (D.x i f) (D.x i g) := by
  rw [ω,hf.2,hg.2,smul_pair,pair_smul,add_mul]

theorem local_line (hf : f ∈ D.solutions s) (hg : g ∈ D.solutions t)
    (diff : t i ≠ s i) (agree : ∀ j, j ≠ i → t j = s j) :
    pair (D.x i f) (D.x i g) = 0 := by
  have z : ∑ j, D.ω j f g = 0 := D.total _ hf.1 _ hg.1
  rw [Finset.sum_eq_single i,ω_param hf hg] at z
  · exact (mul_eq_zero.mp z).resolve_left (fun h => diff (cancel₂.mp h))
  · intro j _ h
    rw [ω_param hf hg,agree j h,twice,zero_mul]
  · simp

theorem choose_coord [Finite W] (D : Form I W K) (t : I → K) (i : I) (a b : K)
    (ab : a ≠ b) : ∃ c : K, (c = a ∨ c = b) ∧
      finrank K (D.solutions (Function.update t i c)) ≤ finrank K (D.solutions t) := by
  let T (c : K) := Function.update t i c
  have same (c) (j : I) (h : j ≠ i) : T c j = t j := Function.update_of_ne h _ _
  have here (c) : T c i = c := Function.update_self _ _ _
  by_cases h : ∃ g ∈ D.solutions (T b), D.x i g ≠ 0
  · obtain ⟨g,hg,ng⟩ := h
    have le : (D.solutions (T a)).map (D.x i) ≤ (D.solutions t).map (D.x i) := by
      rintro _ ⟨f,hf,rfl⟩
      have e : pair (D.x i g) (D.x i f) = 0 := local_line hg hf
        (by rwa [here,here]) (fun j hj => by rw [same _ j hj,same _ j hj])
      obtain ⟨d,hd⟩ := scale ng e
      let g' := d • g
      have hg' : g' ∈ D.solutions (T b) := (D.solutions (T b)).smul_mem d hg
      have h' : D.x i g' = D.x i f := (map_smul _ _ _).trans hd
      let z := (t i - a)/(b-a)
      let y := (1-z) • f + z • g'
      have xy : D.x i y = D.x i f := by
        unfold y
        rw [map_add,map_smul,map_smul,h',← add_smul,sub_add_cancel,one_smul]
      refine ⟨y,⟨D.U.add_mem (D.U.smul_mem _ hf.1) (D.U.smul_mem _ hg'.1),?_⟩,xy⟩
      intro j
      by_cases ji : j = i
      · subst j
        have ez : (1-z)*a + z*b = t i := by
          have e : z*(b-a) = t i-a := div_mul_cancel₀ _ (sub_ne_zero.mpr ab.symm)
          linear_combination e
        rw [xy]
        unfold y
        rw [map_add,map_smul,map_smul,hf.2,hg'.2,here,here,h',smul_smul,smul_smul,← add_smul,ez]
      unfold y
      rw [map_add,map_add,map_smul (D.r j) (1-z) f,map_smul (D.r j) z g',
          map_smul (D.x j) (1-z) f,map_smul (D.x j) z g',hf.2,hg'.2,same _ j ji,
          same _ j ji,smul_add,smul_comm (1-z),smul_comm z]
    have ker : (D.solutions (T a) ⊓ LinearMap.ker (D.x i) : Submodule K (W → K)) ≤
        D.solutions t ⊓ LinearMap.ker (D.x i) := by
      rintro f ⟨hf,hi⟩
      refine ⟨⟨hf.1,?_⟩,hi⟩
      intro j
      by_cases h : j=i
      · subst j; rw [hf.2,LinearMap.mem_ker.mp hi,smul_zero,smul_zero]
      rw [hf.2,same _ _ h]
    refine ⟨a,Or.inl rfl,?_⟩
    change finrank K (D.solutions (T a)) ≤ _
    rw [← rank_sum _ (D.x i),← rank_sum (D.solutions t) (D.x i)]
    exact Nat.add_le_add (Submodule.finrank_mono le) (Submodule.finrank_mono ker)
  push Not at h
  refine ⟨b,Or.inr rfl,Submodule.finrank_mono ?_⟩
  intro f hf
  change f ∈ D.solutions (T b) at hf
  refine ⟨hf.1,?_⟩
  intro j
  by_cases e : j = i
  · subst j; rw [hf.2,h f hf,smul_zero,smul_zero]
  rw [hf.2,same _ _ e]

theorem specialize [Finite W] (D : Form I W K) (a b : I → K) (ne : ∀ i, a i ≠ b i) :
    ∃ t : I → K, (∀ i, t i = a i ∨ t i = b i) ∧
      finrank K (D.solutions t) ≤ finrank K D.B := by
  suffices ∀ s : Finset I, ∃ t : I → K, (∀ i ∈ s, t i = a i ∨ t i = b i) ∧
      finrank K (D.solutions t) ≤ finrank K D.B by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by rw [sol_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht,le⟩ := ih
    obtain ⟨c,hc,cl⟩ := D.choose_coord t i _ _ (ne i)
    refine ⟨_,?_,cl.trans le⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|e
    · simpa using hc
    have ji : j ≠ i := fun h => hi (h ▸ e)
    rw [Function.update_of_ne ji]
    exact ht j e

end
end Gillibert.Medial.Form
end

section
/- A rank criterion for at most two circuits. -/
namespace Gillibert.Medial.Form
open scoped Classical
open Module
noncomputable section

variable {K I W : Type} [Field K] [Fintype I] (D : Form I W K)

/-- A symmetry of the parameterized system. It may act on the coefficients
as well as the node and edge coordinates. -/
structure Action (D : Form I W K) (s : I ≃ I) where
  onV : (W → K) → (W → K)
  base : ∀ f ∈ D.B, onV f ∈ D.B
  project : ∀ i f, D.x i f ≠ 0 → D.x (s i) (onV f) ≠ 0
  changes : ∀ i j g, D.Shift {i,j} g → D.Shift {s i,s j} (onV g)
  pairing : ∀ i f g, pair (D.x i f) (D.x i g) ≠ 0 →
    pair (D.x (s i) (onV f)) (D.x (s i) (onV g)) ≠ 0

def Moves := ∀ i j, ∃ s : I ≃ I, s i = j ∧ Nonempty (D.Action s)

def NoLine := ∀ i f, f ∈ D.B → D.x i f ≠ 0 →
    ∃ (L : (W → K) ≃ₗ[K] (W → K)) (c : I → K),
      (∀ h ∈ D.U, (∀ j, D.r j h = c j • D.x j h) → L.symm h ∈ D.B) ∧
      pair (D.x i f) (D.x i (L f)) ≠ 0

/-- The diagonal form estimates needed in the geometric application. -/
def Estimate := ∀ d : I → K, (∃ i j, d i ≠ d j) →
  (∀ s : I ≃ I, D.Action s → ∀ i j, d i = d j → d (s i) = d (s j)) →
  ∀ P : Submodule K (W → K), P ≤ D.U →
    (∀ f ∈ P, ∀ g ∈ P, D.weighted d f g = 0) →
    2 * finrank K P ≤ 3 * Fintype.card I

variable [CharP K 2] {D}
theorem Action.edge {s : I ≃ I} (a : D.Action s) (A : Active D)
    (i j : I) (e : A.Edge i j) : A.Edge (s i) (s j) := by
  obtain ⟨ne,f,hf,g,hg,nn⟩ := A.edge_iff.mp e
  exact A.edge_iff.mpr ⟨s.injective.ne ne,_,a.base f hf,_,a.changes i j g hg,a.pairing i f g nn⟩

theorem active_nonempty [Finite W] [Nonempty W] (rigid : D.Rigid)
    (many : 2 < finrank K D.B) (trans : D.Moves) : Nonempty D.Active := by
  have some : ∃ f ∈ D.B, ∃ i, D.x i f ≠ 0 := by
    by_contra! h
    let w := Classical.arbitrary W
    let p : (W → K) →ₗ[K] K := LinearMap.proj w
    have inj : Function.Injective (p.domRestrict D.B) := by
      intro f g e
      exact Subtype.ext (funext fun u => (rigid _ f.2 (h _ f.2) u w).trans
        (Eq.trans (show f.val w = g.val w from e) (rigid _ g.2 (h _ g.2) u w).symm))
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_self] at le
    omega
  obtain ⟨f,hf,i,hi⟩ := some
  have all (j : I) : ∃ g ∈ D.B, D.x j g ≠ 0 := by
    obtain ⟨s,rfl,⟨a⟩⟩ := trans i j
    exact ⟨_,a.base f hf,a.project i f hi⟩
  choose g h n using all
  exact ⟨⟨g,h,n⟩⟩

theorem small [Nonempty I] [Finite W] [Nonempty W] (rigid : D.Rigid)
    (trans : D.Moves) (local_symm : D.NoLine)
    (z : I → K) (nz : Function.Injective z) (est : D.Estimate) :
    finrank K D.B ≤ 2 := by
  by_contra! many
  obtain ⟨A⟩ := active_nonempty rigid many trans
  have occ : ∃ i j, A.Edge i j := by
    by_contra! iso
    let i := Classical.arbitrary I
    obtain ⟨L,c,h,ne⟩ := local_symm i (A.f i) (A.ok i) (A.nz i)
    exact ne (A.isolated_line iso L c h i _ (A.ok i))
  obtain ⟨i,j,e⟩ := occ
  have all (k : I) : ∃ l, A.Edge k l := by
    obtain ⟨s,rfl,⟨a⟩⟩ := trans i k
    exact ⟨_,a.edge _ _ _ e⟩
  obtain ⟨d,hd,iff⟩ := A.colors z nz
  obtain ⟨i,j,ne⟩ := A.separated rigid many
  have h := est d ⟨i,j,fun p => ne ((iff i j).mp p)⟩
    (fun s a u v h => (iff _ _).mpr (A.same_push s (a.edge _) ((iff _ _).mp h)))
    A.space A.space_le (fun _ f _ g => A.space_pair hd f g)
  have := A.space_large all
  omega


end
end Gillibert.Medial.Form
end

section
/- Rank estimates for an edge-weighted scalar product and for the
even subspace of a simple cubic graph. -/
namespace Gillibert.Medial
open scoped Classical
open Module Finset
noncomputable section
variable {K I E : Type} [Field K] [Fintype I] [Fintype E]

theorem orth_rank (P Q : Submodule K (E → K)) (d : E → K) (nz : ∀ i, d i ≠ 0)
    (orth : ∀ x ∈ P, ∀ y ∈ Q, ∑ i, d i * x i * y i = 0) :
    finrank K P + finrank K Q ≤ Fintype.card E := by
  let L : (E → K) →ₗ[K] Dual K (E → K) := {
    toFun := fun x => {
      toFun := fun y => ∑ i, d i * x i * y i
      map_add' := fun y z => by simp [mul_add,Finset.sum_add_distrib]
      map_smul' := fun a y => by
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
    map_add' := fun x y => by
      apply LinearMap.ext; intro z
      simp [mul_add,add_mul,Finset.sum_add_distrib]
    map_smul' := fun a x => by
      apply LinearMap.ext; intro y
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,LinearMap.smul_apply,
        LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    funext j
    have e : ∑ i, d i * x i * (Pi.single j (1 : K) : E → K) i = 0 :=
      LinearMap.congr_fun h (Pi.single j 1)
    rw [sum_eq_single j,Pi.single_eq_same,mul_one] at e
    · exact (mul_eq_zero.mp e).resolve_left (nz j)
    · intro i _ ne
      rw [Pi.single_eq_of_ne ne,mul_zero]
    · simp
  have le : P.map L ≤ Q.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (orth _ hx)
  have := Submodule.finrank_mono le
  rw [← (Submodule.equivMapOfInjective L inj P).finrank_eq] at this
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq Q
  rw [finrank_pi] at h
  omega

theorem repeated_values (P : Submodule K (I → K)) (m : ℕ)
    (h : ∀ i, m ≤ {j | ∀ f ∈ P, f i = f j}.ncard) :
    m * finrank K P ≤ Fintype.card I := by
  let ev (i : I) := fun f : P => f.val i
  let B := Set.range ev
  let _ := Fintype.ofFinite B
  let e (i : I) : B := ⟨ev i,i,rfl⟩
  let L : P →ₗ[K] (B → K) := {
    toFun := fun f b => b.val f
    map_add' := fun x y => by
      funext b
      obtain ⟨i,hi⟩ := b.2
      change b.val (x+y) = b.val x + b.val y
      rw [← hi]; rfl
    map_smul' := fun a x => by
      funext b
      obtain ⟨i,hi⟩ := b.2
      change b.val (a • x) = a * b.val x
      rw [← hi]; rfl }
  have inj : Function.Injective L := fun f g h => Subtype.ext (funext fun i => congrFun h (e i))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi] at le
  have hb (b : B) : m ≤ (univ.filter fun i => e i = b).card := by
    obtain ⟨i,hi⟩ := b.2
    rw [← Set.ncard_coe_finset]
    refine (h i).trans (Set.ncard_le_ncard ?_)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,Subtype.ext ((funext fun f : P =>
      (hj f.val f.property).symm).trans hi)⟩
  have q := Finset.sum_le_sum (s:=univ) (fun b _ => hb b)
  have z := Finset.sum_fiberwise univ e (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at q z
  exact (Nat.mul_le_mul_left m le).trans (by rw [Nat.mul_comm]; exact q.trans_eq z)

abbrev Three := Fin 3

/-- A simple cubic graph via the three edge labels at each node. -/
structure Side (I E : Type) where
  row : I → Three → E
  inj : ∀ i, Function.Injective (row i)
  left : E → I
  right : E → I
  ne : ∀ e, left e ≠ right e
  occ : ∀ i e, (∃ j, row i j = e) ↔ i = left e ∨ i = right e
  spread : ∀ i, 4 ≤ {j | j=i ∨ ∃ e, (i=left e ∨ i=right e) ∧ (j=left e ∨ j=right e)}.ncard

namespace Side
variable (S : Side I E)

theorem sum_slots {Y : Type} [AddCommMonoid Y] (f : I → E → Y) :
    ∑ i, ∑ j, f i (S.row i j) = ∑ e, (f (S.left e) e + f (S.right e) e) := by
  let Q (i : I) := univ.image (S.row i)
  have mem (i e) : e ∈ Q i ↔ i=S.left e ∨ i=S.right e := by
    simp [Q,← S.occ]
  calc
    _ = ∑ i, ∑ e ∈ Q i, f i e :=
      sum_congr rfl fun i _ => (sum_image (S.inj i).injOn).symm
    _ = ∑ i, ∑ e, if e ∈ Q i then f i e else 0 := by
      exact sum_congr rfl fun i _ => by rw [← sum_filter]; simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      have eq : univ.filter (fun i => e ∈ Q i) = {S.left e,S.right e} := by
        ext i; simp [mem]
      rw [← sum_filter,eq,Finset.sum_pair (S.ne e)]

include S in
theorem card_eq : 3 * Fintype.card I = 2 * Fintype.card E := by
  have h := S.sum_slots (fun _ _ => (1:ℕ))
  simpa [Three,Nat.mul_comm] using h

def differential (K : Type) [Field K] : (I → K) →ₗ[K] E → K where
  toFun x e := x (S.left e) + x (S.right e)
  map_add' x y := by ext; simp; ring
  map_smul' a x := by ext; simp [mul_add]

variable [CharP K 2]
theorem cycles (P : Submodule K (E → K)) (even : ∀ f ∈ P, ∀ i, ∑ j, f (S.row i j) = 0) :
    4 * finrank K P ≤ 3 * Fintype.card I := by
  let T := S.differential K
  have small : 4 * finrank K (LinearMap.ker T) ≤ Fintype.card I := by
    apply repeated_values
    intro i
    refine (S.spread i).trans (Set.ncard_le_ncard ?_)
    intro j hj f hf
    rcases hj with rfl|⟨e,hi,hj⟩
    · rfl
    have eq : f (S.left e) = f (S.right e) :=
      cancel₂.mp (congrFun (LinearMap.mem_ker.mp hf) e)
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [eq]
  have ort : finrank K (LinearMap.range T) + finrank K P ≤ Fintype.card E := by
    apply orth_rank _ _ (fun _ => 1) (fun _ => one_ne_zero)
    rintro _ ⟨x,rfl⟩ f hf
    have h := S.sum_slots (fun i e => x i * f e)
    simp_rw [← Finset.mul_sum, even _ hf,mul_zero,Finset.sum_const_zero] at h
    simpa [T,differential,add_mul] using h.symm
  have q := T.finrank_range_add_finrank_ker
  rw [finrank_pi] at q
  have c := S.card_eq
  omega

end Side
end
end Gillibert.Medial
end

section
namespace Gillibert.Medial
open scoped Classical
open Module
noncomputable section
variable {K I W E F : Type} [Field K] [CharP K 2] [Fintype I] [Fintype W] [Fintype E] [Fintype F]

theorem one_color (P : Submodule K (W → K)) (s : Side I E) (t : Side I F)
    (a : E → W) (b : F → W) (cover : ∀ w, (∃ i, a i = w) ∨ ∃ j, b j = w)
    (d : E → K) (nz : ∀ i, d i ≠ 0)
    (orth : ∀ x ∈ P, ∀ y ∈ P, ∑ i, d i * x (a i) * y (a i) = 0)
    (even : ∀ x ∈ P, ∀ i,
      (∑ j, x (a (s.row i j))) + (∑ j, x (b (t.row i j))) = 0) :
    2 * finrank K P ≤ 3 * Fintype.card I := by
  let L : (W → K) →ₗ[K] E → K := LinearMap.pi fun i => LinearMap.proj (a i)
  let R : (W → K) →ₗ[K] F → K := LinearMap.pi fun i => LinearMap.proj (b i)
  let Z := P ⊓ LinearMap.ker L
  have eq : finrank K (Z.map R) = finrank K Z := by
    have z : Z ⊓ LinearMap.ker R = ⊥ := by
      apply bot_unique
      rintro x ⟨⟨_,hx⟩,hy⟩
      change x = 0
      funext w
      rcases cover w with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact congrFun (LinearMap.mem_ker.mp hx) i
      · exact congrFun (LinearMap.mem_ker.mp hy) i
    have h := rank_sum Z R
    rw [z,finrank_bot,add_zero] at h
    exact h
  have le : 4 * finrank K (Z.map R) ≤ 3 * Fintype.card I := by
    apply t.cycles
    rintro _ ⟨x,hx,rfl⟩ i
    have h := even _ hx.1 i
    have z (e : E) : x (a e) = 0 := congrFun (LinearMap.mem_ker.mp hx.2) e
    change ∑ j, x (b (t.row i j)) = 0
    simpa [z] using h
  have bound : finrank K (P.map L) + finrank K (P.map L) ≤ Fintype.card E := by
    apply orth_rank _ _ d nz
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact orth _ hx _ hy
  have total : finrank K (P.map L) + finrank K Z = finrank K P := rank_sum P L
  have c := s.card_eq
  omega

namespace Side
def weight (s : Side I E) (d : I → K) (e : E) := d (s.left e) + d (s.right e)

omit [CharP K 2] in
theorem weighted_sum (s : Side I E) (d : I → K) (f g : E → K) :
    ∑ i, d i * ∑ j, f (s.row i j) * g (s.row i j) = ∑ e, s.weight d e * f e * g e := by
  simp_rw [Finset.mul_sum]
  rw [s.sum_slots (fun i e => d i * (f e * g e))]
  exact Finset.sum_congr rfl fun _ _ => by unfold weight; ring

def internal (s : Side I E) (d : I → K) := ∀ e, d (s.left e) = d (s.right e)
def uniform (s : Side I E) (d : I → K) :=
  s.internal d ∨ ∀ e, d (s.left e) ≠ d (s.right e)

omit [Fintype I] [Fintype E] in
theorem no_weight {s : Side I E} {d : I → K} (h : s.internal d) (e : E) :
    s.weight d e = 0 := cancel₂.mpr (h e)

omit [Fintype I] [Fintype E] in
theorem positive {s : Side I E} {d : I → K} (h : ¬s.internal d) (u : s.uniform d) :
    ∀ e, s.weight d e ≠ 0 := fun e z => (u.resolve_left h) e (cancel₂.mp z)

end Side
open Sum

theorem estimate (P : Submodule K (E ⊕ F → K)) (s : Side I E) (t : Side I F)
    (d : I → K) (hs : s.uniform d) (ht : t.uniform d) (notBoth : ¬ (s.internal d ∧ t.internal d))
    (orth : ∀ x ∈ P, ∀ y ∈ P, (∑ i, s.weight d i * x (inl i) * y (inl i)) +
      (∑ i, t.weight d i * x (inr i) * y (inr i)) = 0)
    (even : ∀ x ∈ P, ∀ i,
      (∑ j, x (inl (s.row i j))) + (∑ j, x (inr (t.row i j))) = 0) :
    2 * finrank K P ≤ 3 * Fintype.card I := by
  have cov : ∀ w : E ⊕ F, (∃ i, inl i = w) ∨ ∃ j, inr j = w := by
    rintro (e|f) <;> simp
  by_cases a : s.internal d
  · have b : ¬t.internal d := fun h => notBoth ⟨a,h⟩
    apply one_color P t s inr inl (fun w => (cov w).symm) (t.weight d) (Side.positive b ht)
    · intro x hx y hy; simpa [Side.no_weight a] using orth x hx y hy
    · intro x hx i; rw [add_comm]; exact even x hx i
  by_cases b : t.internal d
  · refine one_color P s t inl inr cov (s.weight d) (Side.positive a hs) ?_ even
    intro x hx y hy; simpa [Side.no_weight b] using orth x hx y hy
  have h := orth_rank P P (Sum.elim (s.weight d) (t.weight d))
    (by rintro (e|f); exact Side.positive a hs e; exact Side.positive b ht f)
    (fun x hx y hy => by rw [Fintype.sum_sum_type]; exact orth x hx y hy)
  rw [Fintype.card_sum] at h
  have e := s.card_eq
  have f := t.card_eq
  omega

end
end Gillibert.Medial
end

section
/- Coordinates of the two matchings around a hexagon. -/
namespace Gillibert.Medial
open scoped Classical
open Sum
noncomputable section

structure Frame (I E F : Type) where
  s : Side I E
  t : Side I F

variable {K I E F : Type} [Field K]
def firstTwo (x : Three → K) : V2 K := (x 0,x 1)
theorem last_coord [CharP K 2] {x : Three → K} (h : ∑ i, x i = 0) : x 2 = x 0 + x 1 := by
  rw [Fin.sum_univ_three] at h
  exact (cancel₂.mp h).symm

theorem first_inj [CharP K 2] {x y : Three → K} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (h : firstTwo x = firstTwo y) : x = y := by
  have a : x 0 = y 0 := congrArg Prod.fst h
  have b : x 1 = y 1 := congrArg Prod.snd h
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact (last_coord hx).trans ((congrArg₂ (·+·) a b).trans (last_coord hy).symm)

theorem first_zero [CharP K 2] {x : Three → K} (hx : ∑ i, x i = 0)
    (e : firstTwo x = 0) (i : Three) : x i = 0 :=
  congrFun (first_inj (y:=fun _ => 0) hx (by simp) e) i

theorem triple_pair [CharP K 2] {x y : Three → K} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    pair (firstTwo x) (firstTwo y) = ∑ i, x i * y i := by
  rw [Fin.sum_univ_three,last_coord hx,last_coord hy]
  simp only [pair,firstTwo]
  calc
    _ = (x 0*y 1+x 1*y 0) + (x 0*y 0+x 0*y 0) + (x 1*y 1+x 1*y 1) := by rw [twice,twice,add_zero,add_zero]
    _ = _ := by ring

namespace Frame
variable (H : Frame I E F)
def a (f : E ⊕ F → K) (i : I) (j : Three) : K := f (inl (H.s.row i j))
def b (f : E ⊕ F → K) (i : I) (j : Three) : K := f (inr (H.t.row i j))
def u (f : E ⊕ F → K) (i : I) (j : Three) : K := H.a f i j + H.b f i (j-1)
def v (f : E ⊕ F → K) (i : I) (j : Three) : K := H.a f i (j+1) + H.b f i (j+1)
def x3 (f : E ⊕ F → K) (i : I) (j : Three) : K := H.u f i j + H.v f i j

def X (K : Type) [Field K] (i : I) : (E ⊕ F → K) →ₗ[K] V2 K where
  toFun f := firstTwo (H.x3 f i)
  map_add' f g := by ext <;> simp [firstTwo,x3,u,v,a,b] <;> ring
  map_smul' c f := by ext <;> simp [firstTwo,x3,u,v,a,b,mul_add]

def Y (K : Type) [Field K] (i : I) : (E ⊕ F → K) →ₗ[K] V2 K where
  toFun f := firstTwo (H.v f i)
  map_add' f g := by ext <;> simp [firstTwo,v,a,b] <;> ring
  map_smul' c f := by ext <;> simp [firstTwo,v,a,b,mul_add]

def even (K : Type) [Field K] : Submodule K (E ⊕ F → K) where
  carrier := {f | ∀ i, ∑ j, H.a f i j + ∑ j, H.b f i j = 0}
  add_mem' := by
    intro f g hf hg i
    change (∑ j, H.a (f+g) i j) + (∑ j, H.b (f+g) i j) = 0
    simp only [a,b,Pi.add_apply,Finset.sum_add_distrib]
    rw [add_add_add_comm]
    exact (congrArg₂ (·+·) (hf i) (hg i)).trans (zero_add _)
  zero_mem' := by intro i; simp [a,b]
  smul_mem' := by
    intro c f hf i
    change (∑ j, H.a (c • f) i j) + (∑ j, H.b (c • f) i j) = 0
    simp only [a,b,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,← mul_add]
    exact (congrArg (c * ·) (hf i)).trans (mul_zero _)

variable {H} {f g : E ⊕ F → K}
theorem sum_u (hf : f ∈ H.even K) (i : I) : ∑ j, H.u f i j = 0 := by
  unfold u
  rw [Finset.sum_add_distrib]
  exact (congrArg ((∑ j, H.a f i j) + ·) (Equiv.sum_comp (Equiv.subRight (1 : Three)) (H.b f i))).trans (hf i)

theorem sum_v (hf : f ∈ H.even K) (i : I) : ∑ j, H.v f i j = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (1:Three)) (fun k => H.a f i k + H.b f i k)
  simp only [Finset.sum_add_distrib] at h
  unfold v
  rw [Finset.sum_add_distrib]
  exact h.trans (hf i)

theorem sum_x (hf : f ∈ H.even K) (i : I) : ∑ j, H.x3 f i j = 0 := by
  unfold x3
  rw [Finset.sum_add_distrib,sum_u hf,sum_v hf,zero_add]

variable [CharP K 2]

theorem dot (hf : f ∈ H.even K) (hg : g ∈ H.even K) (i : I) :
    pair (H.X K i f) (H.Y K i g) + pair (H.Y K i f) (H.X K i g) =
      (∑ j, H.a f i j * H.a g i j) + (∑ j, H.b f i j * H.b g i j) := by
  have cf := hf i
  have cg := hg i
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at cf cg
  have third (p : E ⊕ F → K) (e : H.a p i 0 + H.a p i 1 + H.a p i 2 +
      (H.b p i 0 + H.b p i 1 + H.b p i 2) = 0) :
      H.a p i 2 = H.a p i 0 + H.a p i 1 + (H.b p i 0 + H.b p i 1 + H.b p i 2) := by
    apply cancel₂.mp
    rwa [← add_assoc,add_comm (H.a p i 2)]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change pair (firstTwo (H.x3 f i)) (firstTwo (H.v g i)) +
    pair (firstTwo (H.v f i)) (firstTwo (H.x3 g i)) = _
  simp only [pair,firstTwo,x3,u,v,show (0:Three)-1=2 by decide,
    show (1:Three)-1=0 by decide,show (0:Three)+1=1 by decide,show (1:Three)+1=2 by decide,
    third f cf,third g cg]
  have two : (2:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have three : (3:K) = 1 := by linear_combination two
  have four : (4:K) = 0 := by linear_combination 2 * two
  have five : (5:K) = 1 := by linear_combination 2 * two
  have six : (6:K) = 0 := by linear_combination 3 * two
  ring_nf
  simp only [two,three,four,five,six,mul_zero,mul_one,zero_add,add_zero]

end Frame
end
end Gillibert.Medial
end

section
namespace Gillibert.Medial
open scoped Classical
open Sum
noncomputable section

structure Parameters (I K : Type) [Field K] where
  t : I → K
  inj : Function.Injective t
  change : ∀ (s : I ≃ I) (b : I → Prop), ∃ σ : K ≃+* K, ∀ i,
    σ (t i) = if b i then t (s i) + 1 else t (s i)
  shift : I → K ≃+* K
  shift_eq : ∀ i j, shift i (t j) = if j=i then t j + 1 else t j

open Gillibert.Clique.Param in
def generic (I : Type) : Parameters I (FieldOf I (ZMod 2)) where
  t := coord
  inj := coord_injective
  change := by
    intro s b
    refine ⟨(translate b).trans (rename s),?_⟩
    intro i
    by_cases h : b i <;> simp [h]
  shift := shift
  shift_eq := shift_coord

namespace Frame
variable {K I E F : Type} [Field K] (H : Frame I E F) (p : Parameters I K)
variable {f g : E ⊕ F → K}

def R (i : I) := H.Y K i + p.t i • H.X K i
theorem r_app (f : E ⊕ F → K) (i : I) : H.R p i f = H.Y K i f + p.t i • H.X K i f := rfl
theorem move_x (σ : K ≃+* K) (i : I) (h : E ⊕ F → K) :
    H.X K i (σ ∘ h) = move σ (H.X K i h) := by
  ext <;> simp [X,move,firstTwo,x3,u,v,a,b]
theorem move_y (σ : K ≃+* K) (i : I) (h : E ⊕ F → K) :
    H.Y K i (σ ∘ h) = move σ (H.Y K i h) := by
  ext <;> simp [Y,move,firstTwo,v,a,b]

theorem keep_even (σ : K ≃+* K) (hf : f ∈ H.even K) : (σ ∘ f) ∈ H.even K := by
  intro i
  have h := congrArg σ (hf i)
  simpa [map_sum,a,b] using h

variable [CharP K 2]
theorem dot_res (hf : f ∈ H.even K) (hg : g ∈ H.even K) (i : I) :
    pair (H.X K i f) (H.R p i g) + pair (H.R p i f) (H.X K i g) =
      (∑ j, H.a f i j * H.a g i j) + (∑ j, H.b f i j * H.b g i j) := by
  rw [r_app,r_app,pair_add,add_pair,pair_smul,smul_pair,add_add_add_comm,twice,add_zero]
  exact dot hf hg i

variable [Fintype I] [Fintype E] [Fintype F]

theorem weight_res (d : I → K) (hf : f ∈ H.even K) (hg : g ∈ H.even K) :
    ∑ i, d i * (pair (H.X K i f) (H.R p i g) + pair (H.R p i f) (H.X K i g)) =
      (∑ e, H.s.weight d e * f (inl e) * g (inl e)) +
      (∑ e, H.t.weight d e * f (inr e) * g (inr e)) := by
  simp_rw [H.dot_res p hf hg,mul_add,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (H.s.weighted_sum d (f ∘ inl) (g ∘ inl))
    (H.t.weighted_sum d (f ∘ inr) (g ∘ inr))

def form (H : Frame I E F) (p : Parameters I K) : Form I (E ⊕ F) K where
  U := H.even K
  x := H.X K
  r := H.R p
  τ := p.shift
  keep _ _ := H.keep_even _
  x_move i := H.move_x (p.shift i)
  r_self := by
    intro i f
    rw [r_app,move_x,move_y,r_app]
    ext <;> simp [move,p.shift_eq,add_mul,add_assoc,twice]
  r_other := by
    intro i j f h
    rw [r_app,move_x,move_y,r_app]
    ext <;> simp [move,p.shift_eq,h]
  total := by
    intro f hf g hg
    have := H.weight_res p (fun _ => 1) hf hg
    simpa [Side.weight,twice] using this

theorem form_estimate (d : I → K) (hs : H.s.uniform d) (ht : H.t.uniform d)
    (nb : ¬ (H.s.internal d ∧ H.t.internal d)) (P : Submodule K (E ⊕ F → K))
    (le : P ≤ (H.form p).U)
    (iso : ∀ f ∈ P, ∀ g ∈ P, (H.form p).weighted d f g = 0) :
    2 * Module.finrank K P ≤ 3 * Fintype.card I := by
  apply estimate P H.s H.t d hs ht nb
  · intro f hf g hg
    exact (H.weight_res p d (le hf) (le hg)).symm.trans (iso f hf g hg)
  · exact fun f hf i => le hf i

end Frame
end
end Gillibert.Medial
end

section
namespace Gillibert.Medial.Frame
open scoped Classical
open Sum
noncomputable section
variable {K I E F : Type} [Field K] {H : Frame I E F}

/-- Change of hexagon representatives, preserving the two edge types. -/
structure Motion (H : Frame I E F) where
  node : I ≃ I
  l : E ≃ E
  r : F ≃ F
  flip : I → Bool
  delta : I → Three
  left : ∀ i j, l (H.s.row i j) =
    H.s.row (node i) (if flip i then delta i - j else delta i + j)
  right : ∀ i j, r (H.t.row i j) =
    H.t.row (node i) (if flip i then delta i - j - 1 else delta i + j)

namespace Motion
variable (M : H.Motion)

def ix (i : I) (j : Three) := if M.flip i then M.delta i - j - 1 else M.delta i + j

theorem bij (i : I) : Function.Bijective (M.ix i) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro j k
  unfold ix
  split <;> simp

def perm : (E ⊕ F) ≃ E ⊕ F := Equiv.sumCongr M.l M.r

def act (K : Type) [Field K] : (E ⊕ F → K) ≃ₗ[K] (E ⊕ F → K) where
  toFun f w := f (M.perm.symm w)
  invFun f w := f (M.perm w)
  left_inv f := by funext; simp
  right_inv f := by funext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem act_l (i : I) (j : Three) (f : E ⊕ F → K) :
    H.a (M.act K f) (M.node i) (if M.flip i then M.delta i - j else M.delta i + j) = H.a f i j := by
  unfold a
  rw [← M.left]
  change f (M.perm.symm (M.perm (inl _))) = _
  rw [M.perm.symm_apply_apply]

theorem act_r (i : I) (j : Three) (f : E ⊕ F → K) :
    H.b (M.act K f) (M.node i) (M.ix i j) = H.b f i j := by
  unfold b ix
  rw [← M.right]
  change f (M.perm.symm (M.perm (inr _))) = _
  rw [M.perm.symm_apply_apply]

theorem v_act (i : I) (j : Three) (f : E ⊕ F → K) :
    H.v (M.act K f) (M.node i) (M.ix i j) = if M.flip i then H.u f i j else H.v f i j := by
  unfold v u
  by_cases e : M.flip i = true
  · have l := M.act_l i j f
    have r := M.act_r i (j-1) f
    simp only [ix,e,if_true] at l r ⊢
    rw [sub_add_cancel,l,← r]
    congr 2
    abel
  · have l := M.act_l i (j+1) f
    have r := M.act_r i (j+1) f
    simp only [ix,if_neg e] at l r ⊢
    rw [add_assoc,l,r]

theorem u_act (i : I) (j : Three) (f : E ⊕ F → K) :
    H.u (M.act K f) (M.node i) (M.ix i j) = if M.flip i then H.v f i j else H.u f i j := by
  unfold u v
  by_cases e : M.flip i = true
  · have l := M.act_l i (j+1) f
    have r := M.act_r i (j+1) f
    simp only [ix,e,if_true] at l r ⊢
    rw [sub_add_eq_sub_sub] at l r
    rw [l,r]
  · have l := M.act_l i j f
    have r := M.act_r i (j-1) f
    simp only [ix,if_neg e] at l r ⊢
    rw [l,add_sub_assoc,r]

theorem x_act (i : I) (j : Three) (f : E ⊕ F → K) :
    H.x3 (M.act K f) (M.node i) (M.ix i j) = H.x3 f i j := by
  unfold x3
  rw [M.u_act,M.v_act]
  split <;> simp [add_comm]

theorem even_act {f : E ⊕ F → K} : M.act K f ∈ H.even K ↔ f ∈ H.even K := by
  have eq (i : I) :
      (∑ j, H.a (M.act K f) (M.node i) j) + (∑ j, H.b (M.act K f) (M.node i) j) =
        (∑ j, H.a f i j) + (∑ j, H.b f i j) := by
    let l := fun j : Three => if M.flip i then M.delta i - j else M.delta i + j
    have bl : Function.Bijective l := by
      apply (Nat.bijective_iff_injective_and_card _).mpr
      refine ⟨?_,rfl⟩
      intro j k
      unfold l; split <;> simp
    rw [← Equiv.sum_comp (Equiv.ofBijective l bl),← Equiv.sum_comp (Equiv.ofBijective _ (M.bij i))
      (H.b (M.act K f) (M.node i))]
    exact congrArg₂ (·+·) (Finset.sum_congr rfl fun j _ => M.act_l i j f)
      (Finset.sum_congr rfl fun j _ => M.act_r i j f)
  constructor
  · exact fun h i => (eq i).symm.trans (h _)
  · intro h k
    obtain ⟨i,rfl⟩ := M.node.surjective k
    exact (eq i).trans (h i)

variable [CharP K 2]
theorem sum_x_all (H : Frame I E F) (f : E ⊕ F → K) (i : I) : ∑ j, H.x3 f i j = 0 := by
  have a : ∑ j, H.u f i j = (∑ j, H.a f i j) + ∑ j, H.b f i j := by
    unfold u
    rw [Finset.sum_add_distrib]
    exact congrArg ((∑ j, H.a f i j) + ·) (Equiv.sum_comp (Equiv.subRight (1 : Three)) (H.b f i))
  have b : ∑ j, H.v f i j = (∑ j, H.a f i j) + ∑ j, H.b f i j := by
    rw [← Finset.sum_add_distrib]
    exact Equiv.sum_comp (Equiv.addRight (1:Three)) (fun k => H.a f i k + H.b f i k)
  unfold x3
  rw [Finset.sum_add_distrib,a,b,twice]

theorem det_act (f g : E ⊕ F → K)
    (i : I) : pair (H.X K (M.node i) (M.act K f)) (H.X K (M.node i) (M.act K g)) =
      pair (H.X K i f) (H.X K i g) := by
  exact (triple_pair (sum_x_all H (M.act K f) (M.node i)) (sum_x_all H (M.act K g) (M.node i))).trans
    ((Equiv.sum_comp (Equiv.ofBijective _ (M.bij i))
      (fun j => H.x3 (M.act K f) (M.node i) j * H.x3 (M.act K g) (M.node i) j)).symm.trans
      ((Finset.sum_congr rfl fun j _ => congrArg₂ (·*·) (M.x_act i j f) (M.x_act i j g)).trans
      (triple_pair (sum_x_all H f i) (sum_x_all H g i)).symm))

end Motion
end
end Gillibert.Medial.Frame
end

section
namespace Gillibert.Medial.Frame
open scoped Classical
noncomputable section
variable {K I E F : Type} [Field K] [CharP K 2]
variable {H : Frame I E F} {f : E ⊕ F → K} (p : Parameters I K)

def Rule (H : Frame I E F) (i : I) (f : E ⊕ F → K) (c : K) :=
  ∀ j, H.v f i j = c * H.x3 f i j

theorem rule_iff (hf : f ∈ H.even K) (i : I) (c : K) :
    H.Rule i f c ↔ H.Y K i f = c • H.X K i f := by
  constructor
  · intro h; exact Prod.ext (h 0) (h 1)
  · intro h
    have z : ∑ j, c * H.x3 f i j = 0 := by rw [← Finset.mul_sum,sum_x hf,mul_zero]
    exact congrFun (first_inj (sum_v hf i) z h)

theorem residual_iff (hf : f ∈ H.even K) (i : I) (c : K) :
    H.R p i f = c • H.X K i f ↔ H.Rule i f (p.t i + c) := by
  rw [rule_iff hf,r_app,add_smul]
  generalize H.Y K i f = y
  generalize p.t i • H.X K i f = u
  generalize c • H.X K i f = v
  constructor
  · intro e; rw [← e,add_left_comm,twice_vec,add_zero]
  · intro e; rw [e,add_comm u,add_assoc,twice_vec,add_zero]

theorem zero_iff (hf : f ∈ H.even K) (i : I) :
    H.R p i f = 0 ↔ H.Rule i f (p.t i) := by
  simpa using residual_iff p hf i 0

omit [CharP K 2] in
theorem rule_move {i : I} {c : K} (σ : K ≃+* K) (h : H.Rule i f c) :
    H.Rule i (σ ∘ f) (σ c) := by
  intro j
  simpa [x3,u,v,a,b] using congrArg σ (h j)

namespace Motion
variable (M : H.Motion)
def bit (K : Type) [Field K] (i : I) : K := if M.flip i then 1 else 0

theorem act_rule (i : I) (f : E ⊕ F → K) (c : K) :
    H.Rule (M.node i) (M.act K f) (c + M.bit K i) ↔ H.Rule i f c := by
  have eq (j : Three) :
      H.v (M.act K f) (M.node i) (M.ix i j) =
        (c + M.bit K i) * H.x3 (M.act K f) (M.node i) (M.ix i j) ↔
      H.v f i j = c * H.x3 f i j := by
    rw [M.v_act,M.x_act,bit]
    split
    · rw [add_mul,one_mul]
      generalize c * H.x3 f i j = z
      unfold x3
      constructor
      · intro h
        have a := (cancel₂.mpr h)
        rw [add_left_comm,← add_assoc (H.u f i j),twice,zero_add] at a
        exact (cancel₂.mp a).symm
      · intro h
        rw [← h,add_left_comm,twice,add_zero]
    · rw [add_zero]
  exact ⟨fun h j => (eq j).mp (h _),fun h k => by
    obtain ⟨j,rfl⟩ := (M.bij i).surjective k; exact (eq j).mpr (h j)⟩

theorem pullback : ∃ c : I → K, ∀ h ∈ H.even K, (∀ j, H.R p j h = c j • H.X K j h) →
    (M.act K).symm h ∈ H.even K ∧ ∀ i, H.R p i ((M.act K).symm h) = 0 := by
  refine ⟨fun j => p.t j + (p.t (M.node.symm j) + M.bit K (M.node.symm j)),?_⟩
  intro h even res
  have he : (M.act K).symm h ∈ H.even K :=
    M.even_act.mp (by rw [LinearEquiv.apply_symm_apply]; exact even)
  refine ⟨he,?_⟩
  intro i
  rw [zero_iff p he,← M.act_rule,LinearEquiv.apply_symm_apply]
  have z := (residual_iff p even (M.node i) _).mp (res _)
  simpa only [M.node.symm_apply_apply,← add_assoc,twice,zero_add] using z

variable [Fintype I] [Fintype E] [Fintype F]
theorem action : Nonempty ((H.form p).Action M.node) := by
  obtain ⟨σ,hσ⟩ := p.change M.node (fun i => M.flip i)
  have σt (i : I) : σ (p.t i) = p.t (M.node i) + M.bit K i := by
    rw [hσ,bit]; split <;> simp
  let T (f : E ⊕ F → K) := σ ∘ (M.act K f)
  have good (f : E ⊕ F → K) (hf : f ∈ H.even K) : T f ∈ H.even K :=
    H.keep_even σ (M.even_act.mpr hf)
  have transfer (f : E ⊕ F → K) (hf : f ∈ H.even K) (i : I) (c : K)
      (e : H.R p i f = c • H.X K i f) :
      H.R p (M.node i) (T f) = σ c • H.X K (M.node i) (T f) := by
    have h := (M.act_rule _ _ _).mpr ((residual_iff p hf i c).mp e)
    have h' := rule_move σ h
    have b : σ (M.bit K i) = M.bit K i := by unfold bit; split <;> simp
    rw [map_add,map_add,b,σt,add_right_comm,add_assoc (p.t _) (M.bit K i),twice,add_zero] at h'
    exact (residual_iff p (good _ hf) _ _).mpr h'
  refine ⟨⟨T,?_,?_,?_,?_⟩⟩
  · intro f hf
    refine ⟨good f hf.1,?_⟩
    intro k
    obtain ⟨i,rfl⟩ := M.node.surjective k
    change H.R p _ _ = 0
    simpa using transfer f hf.1 i 0 (by rw [zero_smul]; exact hf.2 i)
  · intro i f ne h
    change H.X K (M.node i) (σ ∘ M.act K f) = 0 at h
    rw [H.move_x] at h
    have eq : H.X K (M.node i) (M.act K f) = 0 := by
      by_contra n; exact move_ne σ n h
    have zero := first_zero (sum_x_all H (M.act K f) (M.node i)) eq
    have z (j : Three) : H.x3 f i j = 0 := (M.x_act i j f).symm.trans (zero _)
    exact ne (Prod.ext (z 0) (z 1))
  · intro i j g hg
    refine ⟨good g hg.1,?_⟩
    intro k
    obtain ⟨l,rfl⟩ := M.node.surjective k
    by_cases h : l ∈ ({i,j} : Set I)
    · rw [if_pos (show M.node l ∈ ({M.node i,M.node j} : Set I) by simpa using h)]
      have z := transfer g hg.1 l 1 (by rw [one_smul]; exact hg.at_node h)
      rw [map_one,one_smul] at z
      exact z
    · rw [if_neg (show M.node l ∉ ({M.node i,M.node j} : Set I) by simpa using h)]
      have z := transfer g hg.1 l 0 (by rw [zero_smul]; exact hg.off h)
      rw [map_zero,zero_smul] at z
      exact z
  · intro i f g ne
    change pair (H.X K _ (σ ∘ M.act K f)) (H.X K _ (σ ∘ M.act K g)) ≠ 0
    rw [H.move_x,H.move_x,pair_move,M.det_act]
    exact (map_ne_zero_iff _ σ.injective).mpr ne

end Motion
end
end Gillibert.Medial.Frame
end

section
namespace Gillibert.Medial.Frame
open scoped Classical
open Sum
noncomputable section
variable {K I E F : Type} [Field K] [CharP K 2] {H : Frame I E F}

/-- The connectivity and symmetry needed to make the rank estimates uniform. -/
structure Regular (H : Frame I E F) : Prop where
  constant : ∀ {V : Type} (f : E ⊕ F → V),
    (∀ i j, f (inl (H.s.row i j)) = f (inr (H.t.row i j))) →
    (∀ i j, f (inl (H.s.row i j)) = f (inr (H.t.row i (j-1)))) →
    ∀ x y, f x = f y
  nodes : ∀ i j, ∃ M : H.Motion, M.node i = j
  left : ∀ e f, ∃ M : H.Motion, M.l e = f
  right : ∀ e f, ∃ M : H.Motion, M.r e = f
  reflect : ∀ i j, ∃ M : H.Motion, M.node i = i ∧ M.flip i = true ∧ M.delta i = j

theorem internal_constant (reg : H.Regular) (d : I → K) (hs : H.s.internal d)
    (ht : H.t.internal d) (i j : I) : d i = d j := by
  let f := Sum.elim (d ∘ H.s.left) (d ∘ H.t.left)
  have l (k : I) (m : Three) : f (inl (H.s.row k m)) = d k := by
    let x := H.s.row k m
    change d (H.s.left x) = d k
    rcases (H.s.occ k x).mp ⟨m,rfl⟩ with e|e
    · exact congrArg d e.symm
    · exact (hs x).trans (congrArg d e.symm)
  have r (k : I) (m : Three) : f (inr (H.t.row k m)) = d k := by
    let x := H.t.row k m
    change d (H.t.left x) = d k
    rcases (H.t.occ k x).mp ⟨m,rfl⟩ with e|e
    · exact congrArg d e.symm
    · exact (ht x).trans (congrArg d e.symm)
  have all := reg.constant f (fun k m => (l k m).trans (r k m).symm)
    (fun k m => (l k m).trans (r k (m-1)).symm)
  exact (l i 0).symm.trans ((all _ _).trans (l j 0))

theorem uniform_of_action {A : Type} (s : Side I A) (d : I → K)
    (act : ∀ e f : A, ∃ M : I ≃ I, (∀ i j, d i = d j → d (M i) = d (M j)) ∧
      ∀ i, (∃ j, s.row i j = e) → ∃ j, s.row (M i) j = f) : s.uniform d := by
  by_cases h : ∃ e, d (s.left e) = d (s.right e)
  · obtain ⟨e,he⟩ := h
    left
    intro f
    obtain ⟨M,hd,keep⟩ := act e f
    have eq := hd _ _ he
    have ne := M.injective.ne (s.ne e)
    have h₁ := (s.occ _ _).mp (keep _ ((s.occ _ _).mpr (.inl rfl)))
    have h₂ := (s.occ _ _).mp (keep _ ((s.occ _ _).mpr (.inr rfl)))
    rcases h₁ with l|l <;> rcases h₂ with r|r <;> rw [l,r] at ne eq
    · contradiction
    · exact eq
    · exact eq.symm
    · contradiction
  exact Or.inr fun e he => h ⟨e,he⟩

namespace Regular
variable [Fintype I] [Fintype E] [Fintype F] (reg : H.Regular) (p : Parameters I K)
include reg

theorem estimates : (H.form p).Estimate := by
  intro d diff hd
  apply H.form_estimate p d
  · apply uniform_of_action
    intro e f
    obtain ⟨M,rfl⟩ := reg.left e f
    refine ⟨M.node,hd _ (M.action p).some,?_⟩
    rintro i ⟨j,rfl⟩
    exact ⟨_,(M.left i j).symm⟩
  · apply uniform_of_action
    intro e f
    obtain ⟨M,rfl⟩ := reg.right e f
    refine ⟨M.node,hd _ (M.action p).some,?_⟩
    rintro i ⟨j,rfl⟩
    exact ⟨_,(M.right i j).symm⟩
  · obtain ⟨i,j,ne⟩ := diff
    exact fun h => ne (internal_constant reg d h.1 h.2 i j)

theorem rigid : (H.form p).Rigid := by
  intro f hf hx
  have he : f ∈ H.even K := hf.1
  have z (i : I) := first_zero (sum_x he i) (hx i)
  have y (i : I) (j : Three) : H.v f i j = 0 := by
    have h := (zero_iff p he i).mp (hf.2 i) j
    rwa [z,mul_zero] at h
  apply reg.constant f
  · intro i j
    have h := y i (j-1)
    rw [v,sub_add_cancel] at h
    exact cancel₂.mp h
  · intro i j
    have h := z i j
    rw [x3,y,add_zero] at h
    exact cancel₂.mp h

theorem transitive : (H.form p).Moves := by
  intro i j
  obtain ⟨M,h⟩ := reg.nodes i j
  exact ⟨M.node,h,M.action p⟩

theorem noLine : (H.form p).NoLine := by
  intro i f hf nz
  have he : f ∈ H.even K := hf.1
  let x := H.x3 f i
  have ex : ∃ d : Three, ∑ j : Three, x j * x (d-j-1) ≠ 0 := by
    by_cases h : x 0 = 0
    · have h' : x 1 ≠ 0 := fun h' => nz (Prod.ext h h')
      refine ⟨0,?_⟩
      rw [Fin.sum_univ_three,show (0:Three)-0-1=2 by decide,
        show (0:Three)-1-1=1 by decide,show (0:Three)-2-1=0 by decide]
      simp [h,h']
    refine ⟨1,?_⟩
    rw [Fin.sum_univ_three,show (1:Three)-0-1=0 by decide,
        show (1:Three)-1-1=2 by decide,show (1:Three)-2-1=1 by decide,
        add_assoc,mul_comm (x 2),twice,add_zero]
    exact mul_ne_zero h h
  obtain ⟨d,h⟩ := ex
  obtain ⟨M,fix,flip,delta⟩ := reg.reflect i d
  obtain ⟨c,hc⟩ := M.pullback p
  refine ⟨M.act K,c,hc,?_⟩
  have eq (j : Three) : H.x3 (M.act K f) i j = x (d-j-1) := by
    have hi : M.ix i (d-j-1) = j := by unfold Motion.ix; rw [if_pos flip,delta]; abel
    have ht := M.x_act i (d-j-1) f
    rwa [fix,hi] at ht
  change pair (firstTwo x) (firstTwo (H.x3 (M.act K f) i)) ≠ 0
  rw [triple_pair (sum_x he _) (sum_x (M.even_act.mpr he) _)]
  simpa only [eq] using h

theorem small [Nonempty I] [Nonempty (E ⊕ F)] :
    Module.finrank K (H.form p).B ≤ 2 :=
  Form.small (reg.rigid p) (reg.transitive p) (reg.noLine p) p.t p.inj (reg.estimates p)


end Regular
end
end Gillibert.Medial.Frame
end

section
/- Every selected transition is represented by one label. -/
namespace Gillibert.Medial
open scoped Classical
open Module Sum
noncomputable section

structure Pairing (V E : Type) where
  l : E → V
  r : E → V
  diff : ∀ e, l e ≠ r e
  few : ∀ x e f g, (l e = x ∨ r e = x) → (l f = x ∨ r f = x) → (l g = x ∨ r g = x) →
    e = f ∨ e = g ∨ f = g

namespace Frame
variable {K I E F : Type} [Field K] [CharP K 2] (H : Frame I E F)

def partner (u : Bool) : Three ≃ Three := if u then Equiv.subRight 1 else Equiv.refl _

omit [Field K] [CharP K 2] in
theorem side_few {A : Type} (s : Side I A) (p : I → Three ≃ Three)
    (x : A) (a b c : I × Three)
    (ha : s.row a.1 (p a.1 a.2) = x)
    (hb : s.row b.1 (p b.1 b.2) = x)
    (hc : s.row c.1 (p c.1 c.2) = x) :
    a = b ∨ a = c ∨ b = c := by
  let W := fun d : I × Three => s.row d.1 (p d.1 d.2) = x
  have eq {e f : I × Three} (he : W e) (hf : W f) (h : e.1 = f.1) : e = f := by
    obtain ⟨i,u⟩ := e
    obtain ⟨j,v⟩ := f
    change i = j at h; subst j
    exact Prod.ext rfl ((p i).injective (s.inj i (he.trans hf.symm)))
  have two {e : I × Three} (he : W e) : e.1 = s.left x ∨ e.1 = s.right x :=
    (s.occ _ _).mp ⟨_,he⟩
  rcases two (e:=a) ha with l|l <;> rcases two (e:=b) hb with m|m <;>
      rcases two (e:=c) hc with n|n <;>
    first | exact .inl (eq ha hb (l.trans m.symm))
          | exact .inr (.inl (eq ha hc (l.trans n.symm)))
          | exact .inr (.inr (eq hb hc (m.trans n.symm)))

def pairs (t : I → Bool) : Pairing (E ⊕ F) (I × Three) where
  l e := inl (H.s.row e.1 e.2)
  r e := inr (H.t.row e.1 (partner (t e.1) e.2))
  diff _ := by simp
  few := by
    rintro (x|x) a b c ha hb hc <;> simp only [inl.injEq,inr.injEq,reduceCtorEq,
      or_false,false_or] at ha hb hc
    · exact side_few H.s (fun _ => Equiv.refl _) x a b c ha hb hc
    · exact side_few H.t (fun i => partner (t i)) x a b c ha hb hc

variable [Fintype I] [Fintype E] [Fintype F]

theorem pairs_even (t : I → Bool) (f : E ⊕ F → K) :
    ∑ e, (f ((H.pairs t).l e) + f ((H.pairs t).r e)) = 0 := by
  have q (A : Type) [Fintype A] (s : Side I A) (g : A → K) :
      ∑ i, ∑ j, g (s.row i j) = 0 := by
    simpa [twice] using s.sum_slots (fun _ => g)
  simp_rw [Fintype.sum_prod_type,Finset.sum_add_distrib]
  have z : ∑ i, ∑ j, f ((H.pairs t).r (i,j)) = ∑ i, ∑ j, (f ∘ inr) (H.t.row i j) :=
    Finset.sum_congr rfl fun i _ => Equiv.sum_comp (partner (t i)) (fun j => f (inr (H.t.row i j)))
  rw [z,q _ H.t,add_zero]
  exact q _ H.s (f ∘ inl)

theorem choices (p : Parameters I K) (reg : H.Regular) [Nonempty I] [Nonempty (E ⊕ F)] :
    ∃ (t : I → Bool) (P : Submodule K (E ⊕ F → K)), finrank K P ≤ 2 ∧
      ∀ f, (∀ e, f ((H.pairs t).l e) = f ((H.pairs t).r e)) → f ∈ P := by
  let D := H.form p
  obtain ⟨z,hz,le⟩ := D.specialize p.t (fun i => p.t i + 1) (fun i => by simp)
  let t (i : I) := decide (z i = p.t i + 1)
  refine ⟨t,D.solutions z,le.trans (reg.small p),?_⟩
  intro f h
  have matched (i : I) (j : Three) : H.a f i j = H.b f i (partner (t i) j) := h (i,j)
  have he : f ∈ H.even K := by
    intro i
    apply cancel₂.mpr
    exact (Finset.sum_congr rfl fun j _ => matched i j).trans (Equiv.sum_comp _ _)
  refine ⟨he,?_⟩
  intro i
  apply (residual_iff p he _ _).mpr
  by_cases e : z i = p.t i + 1
  · have hi : t i = true := by simp [t,e]
    rw [e,← add_assoc,twice,zero_add]
    intro j
    have r := matched i j
    rw [hi] at r
    have zero : H.u f i j = 0 := cancel₂.mpr r
    rw [x3,zero,zero_add,one_mul]
  · have hi : t i = false := by simp [t,e]
    rw [(hz i).resolve_right e,twice]
    intro j
    have r := matched i (j+1)
    rw [hi] at r
    rw [zero_mul]
    exact cancel₂.mpr r

end Frame
end
end Gillibert.Medial
end

section
/- A paired multigraph with at most two components gives a spanning path
in any connected graph containing its transitions. -/
namespace Gillibert.Medial.Pairing
open scoped Classical
open Module
noncomputable section
variable {V E K : Type} (P : Pairing V E)

def Joins (e : E) (x y : V) :=
  (P.l e = x ∧ P.r e = y) ∨ (P.r e = x ∧ P.l e = y)

def Rel (x y : V) := ∃ e, P.Joins e x y

variable {P} {x y z u : V} {e : E}
theorem Joins.touch (h : P.Joins e x y) : P.l e = x ∨ P.r e = x :=
  h.imp And.left And.left

theorem Joins.symm (h : P.Joins e x y) : P.Joins e y x :=
  (Or.symm h).imp And.symm And.symm

theorem Joins.eq (h : P.Joins e x y) (k : P.Joins e x z) : y = z := by
  rcases h with ⟨hl,hr⟩|⟨hr,hl⟩ <;> rcases k with ⟨a,b⟩|⟨b,a⟩
  · exact hr.symm.trans b
  · exact (P.diff e (hl.trans b.symm)).elim
  · exact (P.diff e (a.trans hr.symm)).elim
  · exact hl.symm.trans a

theorem Rel.symm (h : P.Rel x y) : P.Rel y x := h.imp fun _ he => he.symm

theorem Rel.two (h : P.Rel x y) (k : P.Rel x z) (m : P.Rel x u) :
    y = z ∨ y = u ∨ z = u := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨c,hc⟩ := m
  rcases P.few x a b c ha.touch hb.touch hc.touch with rfl|rfl|rfl
  · exact .inl (ha.eq hb)
  · exact .inr (.inl (ha.eq hc))
  · exact .inr (.inr (hb.eq hc))

theorem starting [Finite V] (P : Pairing V E) (u : V) :
    ∃ l : List V, (u::l).Nodup ∧ (u::l).IsChain P.Rel ∧
      ∀ p : List V, (u::p).Nodup → (u::p).IsChain P.Rel → p.length ≤ l.length := by
  let _ := Fintype.ofFinite V
  let U := {n | ∃ l : List V, (u::l).Nodup ∧ (u::l).IsChain P.Rel ∧ l.length = n}
  have b : BddAbove U := by
    refine ⟨Fintype.card V,?_⟩
    rintro n ⟨l,h,_,rfl⟩
    exact (List.nodup_cons.mp h).2.length_le_card
  have one : 0 ∈ U := ⟨[],by simp⟩
  obtain ⟨l,hl,c,e⟩ := Nat.sSup_mem (Set.nonempty_of_mem one) b
  exact ⟨l,hl,c,fun p n h => by rw [e]; exact le_csSup b ⟨p,n,h,rfl⟩⟩

theorem border {l : List V} (nd : (u::l).Nodup) (chain : (u::l).IsChain P.Rel)
    (maxi : ∀ p : List V, (u::p).Nodup → (u::p).IsChain P.Rel → p.length ≤ l.length)
    (hx : x ∈ u::l) (hy : y ∉ u::l) (h : P.Rel x y) : x = u ∧ l ≠ [] := by
  have ne : l ≠ [] := by
    rintro rfl
    have e : x = u := List.mem_singleton.mp hx
    subst x
    have := maxi [y] (by simpa [List.nodup_cons,ne_comm] using hy) (by simp [h])
    simp at this
  refine ⟨?_,ne⟩
  rcases List.mem_cons.mp hx with e|m
  · exact e
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  cases r with
  | nil =>
    have nd' : ((u::(l ++ [x])) ++ [y]).Nodup := by
      exact List.nodup_append.mpr ⟨nd, by simp, fun a ha b hb => by
        obtain rfl := List.mem_singleton.mp hb
        exact fun e => hy (e ▸ ha)⟩
    have c' : ((u::(l ++ [x])) ++ [y]).IsChain P.Rel := by
      apply List.IsChain.append chain (by simp)
      intro a ha b hb
      change ((u :: l) ++ [x]).getLast? = some a at ha
      rw [List.getLast?_append] at ha
      simp at ha hb
      subst a b; exact h
    have := maxi _ nd' c'
    simp at this
  | cons b r =>
    change ((u::l) ++ x::b::r).IsChain P.Rel at chain
    change ((u::l) ++ x::b::r).Nodup at nd
    change y ∉ ((u::l) ++ x::b::r) at hy
    obtain ⟨a,z,hz⟩ := (List.eq_nil_or_concat (u::l)).resolve_left (by simp)
    rw [hz,List.concat_eq_append,List.append_assoc,List.singleton_append] at chain nd hy
    have c := chain.right_of_append
    have zb : z ≠ b := by
      have := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      exact fun he => this (by simp [he])
    rcases (c.rel.symm.two c.of_cons.rel h) with e|e|e
    · exact (zb e).elim
    · exact (hy (by simp [e])).elim
    · exact (hy (by simp [e])).elim

variable [Field K] [CharP K 2] [Fintype E]
omit [CharP K 2] [Fintype E] in
theorem Joins.sum (h : P.Joins e x y) (f : V → K) :
    f (P.l e)+f (P.r e) = f x+f y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [add_comm]

theorem closed [Finite V] (P : Pairing V E)
    (even : ∀ f : V → K, ∑ e, (f (P.l e)+f (P.r e)) = 0) (u : V) :
    ∃ l : List V, (u::l).Nodup ∧ (u::l).IsChain P.Rel ∧
      ∀ x y, x ∈ u::l → P.Rel x y → y ∈ u::l := by
  obtain ⟨l,nd,chain,maxi⟩ := starting P u
  refine ⟨l,nd,chain,?_⟩
  intro x y hx h
  by_contra hy
  obtain ⟨rfl,ne⟩ := border nd chain maxi hx hy h
  obtain ⟨e,he⟩ := h
  cases l with
  | nil => contradiction
  | cons v l =>
    obtain ⟨a,ha⟩ := chain.rel
    have mv : v ∈ x::v::l := by simp
    have ae : a ≠ e := fun g => hy ((g ▸ ha : P.Joins e x v).eq he ▸ mv)
    let w := fun z : V => if z ∈ x::v::l then (1:K) else 0
    have only (d : E) (de : d ≠ e) (b c : V) (hd : P.Joins d b c)
        (hb : b ∈ x::v::l) : c ∈ x::v::l := by
      by_contra hc
      have bd := (border nd chain maxi hb hc ⟨d,hd⟩).1
      subst b
      rcases P.few x d a e hd.touch ha.touch he.touch with rfl|eq|eq
      · exact hc ((ha.eq hd) ▸ mv)
      · exact de eq
      · exact ae eq
    have z := even w
    rw [Finset.sum_eq_single e,he.sum w] at z
    · have a : w x = 1 := if_pos hx
      have b : w y = 0 := if_neg hy
      rw [a,b,add_zero] at z
      exact one_ne_zero z
    · intro d _ de
      apply cancel₂.mpr
      exact if_congr ⟨only d de _ _ (.inl ⟨rfl,rfl⟩),only d de _ _ (.inr ⟨rfl,rfl⟩)⟩ rfl rfl
    · simp

end
end Gillibert.Medial.Pairing
end

section
namespace Gillibert.Medial
open scoped Classical
open Module
noncomputable section

namespace Pairing
variable {V E K : Type} [Field K] [Finite V] {P : Pairing V E}

theorem two_values (Z : Submodule K (V → K)) (low : finrank K Z ≤ 2)
    (test : ∀ f, (∀ e, f (P.l e) = f (P.r e)) → f ∈ Z)
    (q : V → Prop) (back : ∀ x y, q x → P.Rel x y → q y)
    (x y : V) (hx : q x) (hy : ¬q y) :
    ∀ f ∈ Z, ∀ z, f z = if q z then f x else f y := by
  let L : (K × K) →ₗ[K] (V → K) := {
    toFun u z := if q z then u.1 else u.2
    map_add' a b := by funext z; by_cases h : q z <;> simp [h]
    map_smul' a b := by funext z; by_cases h : q z <;> simp [h] }
  have le : LinearMap.range L ≤ Z := by
    rintro _ ⟨a,rfl⟩
    apply test
    intro e
    have h : q (P.l e) ↔ q (P.r e) :=
      ⟨fun h => back _ _ h ⟨e,.inl ⟨rfl,rfl⟩⟩,fun h => back _ _ h ⟨e,.inr ⟨rfl,rfl⟩⟩⟩
    simp [L,h]
  have inj : Function.Injective L := by
    intro a b h
    exact Prod.ext (by simpa [L,hx] using congrFun h x) (by simpa [L,hy] using congrFun h y)
  have eq : LinearMap.range L = Z := by
    refine Submodule.eq_of_le_of_finrank_eq le ((Submodule.finrank_mono le).antisymm ?_)
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_self]
    exact low
  intro f hf z
  obtain ⟨a,rfl⟩ := (show f ∈ LinearMap.range L from eq.symm ▸ hf)
  simp [L,hx,hy]

theorem same_part (Z : Submodule K (V → K)) (low : finrank K Z ≤ 2)
    (test : ∀ f, (∀ e, f (P.l e) = f (P.r e)) → f ∈ Z)
    (q : V → Prop) (back : ∀ x y, q x → P.Rel x y → q y)
    (x y : V) (hx : q x) (hy : ¬q y) (l : List V) (head : x ∈ l)
    (stay : ∀ a b, a ∈ l → P.Rel a b → b ∈ l) (c : l.IsChain P.Rel) :
    ∀ z, z ∈ l ↔ q z := by
  have far : y ∉ l := by
    have link : ∀ a ∈ l, ∀ b ∈ l, q a → q b := by
      have hw : l.IsChain (fun a b => q a ↔ q b) :=
        c.imp fun {a b} h => ⟨fun h' => back _ _ h' h,fun h' => back _ _ h' h.symm⟩
      intro a ha b hb
      have n := List.ne_nil_of_mem ha
      have h := hw.induction (fun z => q (l.head n) ↔ q z) _
        (fun _ _ h e => e.trans h) (fun _ => Iff.rfl)
      exact ((h a ha).symm.trans (h b hb)).mp
    exact fun m => hy (link x head y m hx)
  let f := fun z => if z ∈ l then (1:K) else 0
  have hf : f ∈ Z := by
    apply test
    intro e
    exact if_congr ⟨fun h => stay _ _ h ⟨e,.inl ⟨rfl,rfl⟩⟩,
      fun h => stay _ _ h ⟨e,.inr ⟨rfl,rfl⟩⟩⟩ rfl rfl
  intro z
  have e := two_values Z low test q back x y hx hy f hf z
  by_cases a : z ∈ l <;> by_cases b : q z <;> simp_all only [f,if_pos,if_neg,
    one_ne_zero,zero_ne_one,not_false_eq_true]

variable [CharP K 2] [Fintype E] [DecidableEq V]
theorem walk_of_small (P : Pairing V E) (Z : Submodule K (V → K)) (low : finrank K Z ≤ 2)
    (test : ∀ f, (∀ e, f (P.l e) = f (P.r e)) → f ∈ Z)
    (even : ∀ f : V → K, ∑ e, (f (P.l e)+f (P.r e)) = 0)
    {Γ : SimpleGraph V} (conn : Γ.Connected) (join : ∀ e, Γ.Adj (P.l e) (P.r e)) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  have adj {x y : V} (h : P.Rel x y) : Γ.Adj x y := by
    obtain ⟨e,h⟩ := h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact join e
    · exact (join e).symm
  obtain ⟨u⟩ := conn.nonempty
  obtain ⟨l,nd,chain,stay⟩ := P.closed even u
  by_cases full : ∀ x, x ∈ u::l
  · exact path_of_order _ (by simp) (chain.imp (fun {_ _} h => adj h)) nd full
  have cut : ∃ x ∈ u::l, ∃ y ∉ u::l, Γ.Adj x y := by
    by_contra! h
    apply full
    intro v
    have p := conn.preconnected u v
    rw [SimpleGraph.reachable_eq_reflTransGen] at p
    induction p with
    | refl => simp
    | @tail a b _ e ih => exact by_contra fun hn => h a ih b hn e
  obtain ⟨x,hx,y,hy,e⟩ := cut
  obtain ⟨a,da,ca,sa⟩ := P.closed even x
  obtain ⟨b,db,cb,sb⟩ := P.closed even y
  let q := fun z => z ∈ u::l
  have hold : ∀ z w, ¬q z → P.Rel z w → ¬q w := fun z w hn e h => hn (stay w z h e.symm)
  have left := same_part Z low test q stay x y hx hy (x::a) (by simp) sa ca
  have right := same_part Z low test (fun z => ¬q z) hold y x hy (not_not.mpr hx) (y::b)
    (by simp) sb cb
  refine path_of_order ((x::a).reverse ++ y::b) (by simp) ?_ ?_ ?_
  · apply List.IsChain.append (List.isChain_reverse.mpr (ca.imp (fun {_ _} h => (adj h).symm))) (cb.imp (fun {_ _} h => adj h))
    simpa using e
  · refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr da,db,?_⟩
    rintro z hz _ hm rfl
    exact (right _).mp hm ((left _).mp (List.mem_reverse.mp hz))
  · intro z
    rw [List.mem_append,List.mem_reverse,left,right]
    exact Classical.em _

end Pairing
end
end Gillibert.Medial
end

section
namespace Gillibert.Medial.Frame
open Sum
open scoped Classical

theorem path {I E F : Type} [Fintype I] [Fintype E] [Fintype F] [Nonempty I]
    [DecidableEq (E ⊕ F)] {H : Frame I E F} (reg : H.Regular)
    {Γ : SimpleGraph (E ⊕ F)} (conn : Γ.Connected)
    (join₀ : ∀ i j, Γ.Adj (inl (H.s.row i j)) (inr (H.t.row i j)))
    (join₁ : ∀ i j, Γ.Adj (inl (H.s.row i j)) (inr (H.t.row i (j-1)))) :
    ∃ (u v : E ⊕ F) (p : Γ.Walk u v), p.IsHamiltonian := by
  have := conn.nonempty
  obtain ⟨t,P,low,h⟩ := H.choices (generic I) reg
  refine (H.pairs t).walk_of_small P low h (H.pairs_even t) conn ?_
  rintro ⟨i,j⟩
  change Γ.Adj (inl (H.s.row i j)) (inr (H.t.row i (partner (t i) j)))
  unfold partner
  split
  · exact join₁ i j
  · exact join₀ i j


end Gillibert.Medial.Frame
end

section
namespace Gillibert.Quartic
open Medial
noncomputable section

structure Pair (G : Type) [Group G] where
  a : G
  b : G
  ha : orderOf a = 4
  hb : orderOf b = 4
  hz : orderOf (a^2 * b^2) = 3

namespace Pair
variable {G : Type} [Group G] (D : Pair G)

def z := D.a^2 * D.b^2
def Z (j : Three) := D.z^j.val
def tag (e : G) : Prop := e = D.a ∨ e = D.b

theorem ord {e} (p : D.tag e) : orderOf e = 4 := by
  rcases p with rfl|rfl
  · exact D.ha
  · exact D.hb

theorem sq {e} (p : D.tag e) : e^2 * e^2 = 1 := by
  rw [← pow_add]
  exact (orderOf_dvd_iff_pow_eq_one.mp (by rw [D.ord p]))

theorem sq_inv {e} (p : D.tag e) : (e^2)⁻¹ = e^2 :=
  inv_eq_of_mul_eq_one_right (D.sq p)

@[simp] theorem zero : D.Z 0 = 1 := pow_zero D.z
@[simp] theorem first : D.Z 1 = D.z := pow_one D.z

theorem add (i j : Three) : D.Z (i + j) = D.Z i * D.Z j := by
  unfold Z
  rw [← pow_add, pow_inj_mod, show orderOf D.z = 3 from D.hz, Fin.val_add, Nat.mod_mod]

theorem inj : Function.Injective D.Z := by
  intro i j h
  unfold Z at h
  rw [pow_inj_mod, show orderOf D.z = 3 from D.hz, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at h
  exact Fin.ext h

theorem neg (i : Three) : D.Z (-i) = (D.Z i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.add,neg_add_cancel,D.zero]

theorem sub (i j : Three) : D.Z (i-j) = D.Z i * (D.Z j)⁻¹ := by
  rw [sub_eq_add_neg,D.add,D.neg]

theorem rot {e} (p : D.tag e) : D.z * e^2 = e^2 * D.z⁻¹ := by
  unfold z
  rw [mul_inv_rev, D.sq_inv (e := D.b) (.inr rfl), D.sq_inv (e := D.a) (.inl rfl)]
  rcases p with rfl|rfl
  · rw [← mul_assoc]
  · rw [mul_assoc, D.sq (.inr rfl),mul_one,← mul_assoc,D.sq (.inr rfl),one_mul]

theorem refl {e} (p : D.tag e) (j : Three) : D.Z j * e^2 = e^2 * D.Z (-j) := by
  rw [D.neg]
  unfold Z
  rw [← inv_pow]
  generalize j.val = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc,D.rot p,← mul_assoc,ih,mul_assoc,← pow_succ]

theorem ab : D.a^2 = D.b^2 * D.Z (-1) := by
  rw [D.neg, D.first,z,mul_inv_rev, D.sq_inv (.inl rfl),D.sq_inv (.inr rfl),
    ← mul_assoc,D.sq (.inr rfl),one_mul]

theorem same {e} (p : D.tag e) (j : Three) : ∃ k, D.a^2 * D.Z j = e^2 * D.Z k := by
  rcases p with rfl|rfl
  · exact ⟨j,rfl⟩
  · exact ⟨-1+j, by rw [D.ab,mul_assoc,D.add]⟩

def L : Subgroup G where
  carrier := {x | ∃ j, x = D.Z j ∨ x = D.a^2 * D.Z j}
  one_mem' := ⟨0,.inl D.zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨j,rfl|rfl⟩ ⟨k,rfl|rfl⟩
    · exact ⟨j+k,.inl (D.add _ _).symm⟩
    · exact ⟨-j+k,.inr (by rw [← mul_assoc,D.refl (.inl rfl),mul_assoc,D.add])⟩
    · exact ⟨j+k,.inr (by rw [mul_assoc,D.add])⟩
    · exact ⟨-j+k,.inl (by rw [mul_assoc,← mul_assoc (D.Z _),D.refl (.inl rfl),
        ← mul_assoc,← mul_assoc,D.sq (.inl rfl),one_mul,D.add])⟩
  inv_mem' := by
    rintro _ ⟨j,rfl|rfl⟩
    · exact ⟨-j,.inl (D.neg _).symm⟩
    · exact ⟨j,.inr (by rw [mul_inv_rev,← D.neg,D.sq_inv (.inl rfl),D.refl (.inl rfl),
        neg_neg])⟩

theorem Z_mem (j) : D.Z j ∈ D.L := ⟨j,.inl rfl⟩
theorem sq_mem {e} (p : D.tag e) : e^2 ∈ D.L := by
  rcases p with rfl|rfl
  · exact ⟨0,.inr (by rw [D.zero,mul_one])⟩
  · exact ⟨1,.inr (by rw [D.first,z,← mul_assoc,D.sq (.inl rfl),one_mul])⟩

theorem view {e} (p : D.tag e) {x : G} (h : x ∈ D.L) :
    ∃ j, x = D.Z j ∨ x = e^2 * D.Z j := by
  obtain ⟨j,rfl|rfl⟩ := h
  · exact ⟨j,.inl rfl⟩
  obtain ⟨k,hk⟩ := D.same p j
  exact ⟨k,.inr hk⟩

theorem cube (j : Three) : D.Z j ^ 3 = 1 := by
  rw [pow_succ, pow_two,← D.add,← D.add, show j+j+j = 0 by revert j; decide, D.zero]

theorem square (j : Three) : (D.a^2 * D.Z j)^2 = 1 := by
  rw [pow_two (D.a^2 * _),mul_assoc,← mul_assoc (D.Z j),D.refl (.inl rfl),
    ← mul_assoc,← mul_assoc,D.sq (.inl rfl),one_mul,← D.add,neg_add_cancel,D.zero]

theorem outside {e} (p : D.tag e) : e ∉ D.L := by
  intro h
  have E := D.ord p
  obtain ⟨j,hj|hj⟩ := h
  · have := orderOf_dvd_iff_pow_eq_one.mpr (D.cube j)
    rw [← hj,E] at this
    omega
  · have := orderOf_dvd_iff_pow_eq_one.mpr (D.square j)
    rw [← hj,E] at this
    omega

end Pair
end
end Gillibert.Quartic
end

section
namespace Gillibert.Quartic.Pair
open Medial
noncomputable section
variable {G : Type} [Group G] (D : Pair G)

theorem rotation {w : G} (h : w ∈ D.L) (hw : w^3 = 1) : ∃ k, w = D.Z k := by
  obtain ⟨j,rfl|rfl⟩ := h
  · exact ⟨j,rfl⟩
  rw [pow_succ,D.square,one_mul] at hw
  exact ⟨0,hw.trans D.zero.symm⟩

theorem conj {e : G} (p : D.tag e) (j : Three)
    (h : e * D.Z j * e⁻¹ ∈ D.L) : j = 0 := by
  obtain ⟨k,hk⟩ := D.rotation h (by rw [conj_pow,D.cube,mul_one,mul_inv_cancel])
  have eq : e * D.Z j = D.Z k * e := by rw [← hk,inv_mul_cancel_right]
  by_cases z : k = 0
  · rw [z,D.zero,one_mul] at eq
    exact D.inj (by rw [D.zero]; exact mul_left_cancel <| eq.trans (mul_one e).symm)
  by_cases x : j = 0
  · exact x
  have two : k = j ∨ k = -j :=
    (show ∀ j k : Three, j ≠ 0 → k ≠ 0 → k = j ∨ k = -j by decide) j k x z
  have rev : e * D.Z k = D.Z j * e := by
    rcases two with rfl|rfl
    · exact eq
    rw [D.neg] at eq ⊢
    calc
      _ = D.Z j * ((D.Z j)⁻¹ * e) * (D.Z j)⁻¹ := by rw [mul_inv_cancel_left]
      _ = D.Z j * e := by rw [← eq,← mul_assoc,mul_inv_cancel_right]
  have h2 : e^2 * D.Z j = D.Z j * e^2 := by
    rw [pow_two,mul_assoc,eq,← mul_assoc,rev,mul_assoc]
  rw [D.refl p] at h2
  exact (show ∀ i : Three, i = -i → i = 0 by decide) _ (D.inj <| mul_left_cancel h2)

/-- A rotation cannot also belong to a cyclic subgroup generated by a tag. -/
theorem inter {e : G} (p : D.tag e) (j) (h : D.Z j ∈ Subgroup.zpowers e) : j = 0 := by
  have co : Commute e (D.Z j) := by
    obtain ⟨n,hn⟩ := h
    rw [← hn]
    exact (Commute.refl _).zpow_right _
  exact D.conj p j (by rw [co.eq,mul_inv_cancel_right]; exact D.Z_mem _)

end
end Gillibert.Quartic.Pair
end

section
namespace Gillibert.Quartic
open OMA.S_gillibert_ggraph_lovasz Medial
noncomputable section
variable {G : Type} [Group G]

abbrev Classes (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)

def cls (H : Subgroup G) (x : G) : Classes H := Quotient.mk _ x

theorem ceq (H : Subgroup G) (x y : G) : cls H x = cls H y ↔ y*x⁻¹ ∈ H :=
  by rw [cls,cls,Quotient.eq,QuotientGroup.rightRel_apply]

theorem cgroup {H : Subgroup G} {y : G} (h : y ∈ H) (x : G) : cls H (y*x) = cls H x := by
  symm
  rw [ceq,mul_inv_cancel_right]
  exact h

theorem cout {H : Subgroup G} (x : Classes H) : cls H x.out = x := x.out_eq

def shift (H : Subgroup G) (h : G) : Classes H → Classes H :=
  Quotient.map (· * h) (by
    intro x y he
    have he := (ceq H x y).mp (Quotient.sound he)
    apply Quotient.exact
    apply (ceq H (x*h) (y*h)).mpr
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact he)

def tr (H : Subgroup G) (h : G) : Classes H ≃ Classes H where
  toFun := shift H h
  invFun := shift H h⁻¹
  left_inv := by
    intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    change cls H (x * h * h⁻¹) = _
    rw [mul_inv_cancel_right]
    rfl
  right_inv := by
    intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    change cls H (x * h⁻¹ * h) = _
    rw [inv_mul_cancel_right]
    rfl

theorem tr_mk (H : Subgroup G) (h x : G) : tr H h (cls H x) = cls H (x*h) := rfl
theorem moving {H : Subgroup G} (x y : Classes H) : ∃ h, tr H h x = y := by
  refine ⟨x.out⁻¹ * y.out,?_⟩
  have eq := tr_mk H (x.out⁻¹ * y.out) x.out
  rw [cout,← mul_assoc,mul_inv_cancel,one_mul,cout] at eq
  exact eq

namespace Pair
variable (D : Pair G)
abbrev Node := Classes D.L
def node := cls D.L
def spot (e : G) := cls (Subgroup.zpowers e)
def row (e : G) (i : D.Node) (j : Three) := spot e (D.Z j * i.out)

theorem change_rep (x : G) :
    ∃ j, x = D.Z j * (D.node x).out ∨ x = D.a^2 * D.Z j * (D.node x).out := by
  have E : D.node (D.node x).out = D.node x := (D.node x).out_eq
  obtain ⟨j,hj|hj⟩ := (ceq _ _ _).mp E
  · exact ⟨j,.inl <| (mul_inv_eq_iff_eq_mul.mp hj)⟩
  · exact ⟨j,.inr <| (mul_inv_eq_iff_eq_mul.mp hj)⟩

theorem row_inj {e} (p : D.tag e) (i : D.Node) : Function.Injective (D.row e i) := by
  intro j k h
  have h' := (ceq _ _ _).mp h
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,← D.sub] at h'
  exact (sub_eq_zero.mp <| D.inter p _ h').symm

theorem separate {e} (p : D.tag e) (x : G) : D.node x ≠ D.node (e*x) := by
  intro he
  have h := (ceq _ _ _).mp he
  rw [mul_inv_cancel_right] at h
  exact D.outside p h

theorem spread_inj {e} (p : D.tag e) (i : D.Node) :
    Function.Injective (fun j => D.node (e * (D.Z j * i.out))) := by
  intro j k he
  have h := (ceq _ _ _).mp he
  rw [mul_inv_rev,mul_inv_rev,← mul_assoc,mul_assoc e,← mul_assoc (D.Z _ * i.out),
    mul_inv_cancel_right,← D.sub] at h
  exact (sub_eq_zero.mp <| D.conj p _ h).symm

theorem spot_mul (e x : G) : spot e (e*x) = spot e x := cgroup (Subgroup.mem_zpowers _) x

theorem spot_sq (e x : G) : spot e (e^2*x) = spot e x := by
  rw [pow_two,mul_assoc,spot_mul,spot_mul]

theorem occurs_self {e} (p : D.tag e) (x : G) :
    ∃ j, D.row e (D.node x) j = spot e x := by
  obtain ⟨j,hj|hj⟩ := D.change_rep x
  · exact ⟨j,congrArg (spot e) hj.symm⟩
  obtain ⟨k,hk⟩ := D.same p j
  rw [hk,mul_assoc] at hj
  exact ⟨k,((congrArg (spot e) hj).trans (spot_sq e _)).symm⟩

theorem ends [Finite G] {e} (p : D.tag e) {x y} (h : spot e x = spot e y) :
    D.node y = D.node x ∨ D.node y = D.node (e*x) := by
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr ((ceq _ _ _).mp h)
  change e^n = y * x⁻¹ at hn
  rw [← pow_mod_orderOf e n, D.ord p] at hn
  have hy : y = e^(n%4) * x := mul_inv_eq_iff_eq_mul.mp hn.symm
  rw [hy]
  have z : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases z with z|z|z|z <;> rw [z]
  · left; rw [pow_zero,one_mul]
  · right; rw [pow_one]
  · exact .inl (cgroup (D.sq_mem p) _)
  · right; rw [pow_succ,mul_assoc]; exact cgroup (D.sq_mem p) _

theorem occ [Finite G] {e} (p : D.tag e) (i : D.Node) (v : Cycles e) :
    (∃ j, D.row e i j = v) ↔ i = D.node v.out ∨ i = D.node (e * v.out) := by
  have he : spot e v.out = v := v.out_eq
  constructor
  · rintro ⟨j,hj⟩
    have h := D.ends p (he.trans hj.symm)
    have eq : D.node (D.Z j * i.out) = i := (cgroup (D.Z_mem j) _).trans i.out_eq
    rwa [eq] at h
  · rintro (rfl|rfl)
    · obtain ⟨k,hk⟩ := D.occurs_self p v.out
      exact ⟨k,hk.trans he⟩
    obtain ⟨k,hk⟩ := D.occurs_self p (e*v.out)
    exact ⟨k,hk.trans ((spot_mul _ _).trans he)⟩

end Pair
end
end Gillibert.Quartic
end

section
namespace Gillibert.Quartic.Pair
open OMA.S_gillibert_ggraph_lovasz Medial
noncomputable section
variable {G : Type} [Group G] [Finite G] (D : Pair G)

def side (e : G) (p : D.tag e) : Side D.Node (Cycles e) where
  row := D.row e
  inj := D.row_inj p
  left v := D.node v.out
  right v := D.node (e * v.out)
  ne v := D.separate p v.out
  occ := D.occ p
  spread i := by
    let f := fun j => D.node (e * (D.Z j * i.out))
    have out : i ∉ Set.range f := by
      rintro ⟨j,hj⟩
      have eq : D.node (D.Z j * i.out) = i := (cgroup (D.Z_mem j) _).trans i.out_eq
      exact D.separate p (D.Z j * i.out) (eq.trans hj.symm)
    have size : (insert i (Set.range f)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem out,Set.ncard_range_of_injective (D.spread_inj p i)]
      simp [Three]
    rw [← size]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro u (hu|⟨j,rfl⟩)
    · exact .inl hu
    refine .inr ⟨D.row e i j,(D.occ p _ _).mp ⟨j,rfl⟩,?_⟩
    obtain ⟨k,hk⟩ := D.occurs_self p (e * (D.Z j * i.out))
    exact (D.occ p _ _).mp ⟨k,hk.trans (spot_mul _ _)⟩

def frame : Frame D.Node (Cycles D.a) (Cycles D.b) :=
  ⟨D.side D.a (.inl rfl), D.side D.b (.inr rfl)⟩

end
end Gillibert.Quartic.Pair
end

section
namespace Gillibert.Quartic.Pair
open OMA.S_gillibert_ggraph_lovasz Medial
noncomputable section
variable {G : Type} [Group G] (D : Pair G)

theorem disjoint (j k) : D.Z j ≠ D.a^2 * D.Z k := by
  intro h
  have E : D.Z (j-k) = D.a^2 := by rw [D.sub,h,mul_inv_cancel_right]
  have C := D.cube (j-k)
  rw [E,← pow_mul,← orderOf_dvd_iff_pow_eq_one,D.ha] at C
  omega

theorem as_left (j : Three) (x : G) : spot D.a (D.a^2 * D.Z j * x) = spot D.a (D.Z j * x) := by
  rw [mul_assoc,spot_sq]

theorem as_right (j : Three) (x : G) :
    spot D.b (D.a^2 * D.Z j * x) = spot D.b (D.Z (j-1) * x) := by
  rw [D.ab, mul_assoc (D.b^2),← D.add, mul_assoc, spot_sq, add_comm, sub_eq_add_neg]

theorem rotate_left (j k : Three) (x : G) :
    D.Z j * (D.a^2 * D.Z k * x) = D.a^2 * D.Z (k-j) * x := by
  rw [← mul_assoc,← mul_assoc, D.refl (.inl rfl),mul_assoc (D.a^2),← D.add,
    add_comm,sub_eq_add_neg]

theorem motion [Finite G] (h : G) :
    ∃ M : D.frame.Motion, M.node = tr D.L h ∧ M.l = tr (Subgroup.zpowers D.a) h ∧
      M.r = tr (Subgroup.zpowers D.b) h ∧
      ∀ i j, i.out*h = D.a^2 * D.Z j * (M.node i).out → M.flip i = true ∧ M.delta i = j := by
  let T := tr D.L h
  have rep (i : D.Node) :
      ∃ (j : Three) (b : Bool), i.out*h = if b then D.a^2 * D.Z j * (T i).out
        else D.Z j * (T i).out := by
    have eq : D.node (i.out*h) = T i := by
      change cls D.L (i.out*h) = tr D.L h i
      rw [← tr_mk,cout]
    obtain ⟨j,hj|hj⟩ := D.change_rep (i.out*h)
    · exact ⟨j,false,by rw [eq] at hj; exact hj⟩
    · exact ⟨j,true,by rw [eq] at hj; exact hj⟩
  choose d b hb using rep
  let M : D.frame.Motion := {
    node := T
    l := tr (Subgroup.zpowers D.a) h
    r := tr (Subgroup.zpowers D.b) h
    flip := b
    delta := d
    left := by
      intro i j
      change spot D.a (D.Z j * i.out * h) =
        spot D.a (D.Z (if b i then d i - j else d i + j) * (T i).out)
      rw [mul_assoc,hb]
      split
      · rw [D.rotate_left,D.as_left]
      · rw [← mul_assoc,← D.add,add_comm]
    right := by
      intro i j
      change spot D.b (D.Z j * i.out * h) =
        spot D.b (D.Z (if b i then d i - j - 1 else d i + j) * (T i).out)
      rw [mul_assoc,hb]
      split
      · rw [D.rotate_left,D.as_right]
      · rw [← mul_assoc,← D.add,add_comm] }
  refine ⟨M,rfl,rfl,rfl,?_⟩
  intro i j eq
  change i.out*h = D.a^2 * D.Z j * (T i).out at eq
  change b i = true ∧ d i = j
  rw [hb] at eq
  split at eq
  · exact ⟨by assumption,D.inj (mul_left_cancel (mul_right_cancel eq))⟩
  · exact (D.disjoint _ _ (mul_right_cancel eq)).elim

theorem reflect [Finite G] (i : D.Node) (j : Three) :
    ∃ M : D.frame.Motion, M.node i = i ∧ M.flip i = true ∧ M.delta i = j := by
  let h := i.out⁻¹ * (D.a^2 * D.Z j * i.out)
  have he : i.out*h = D.a^2 * D.Z j * i.out := mul_inv_cancel_left _ _
  obtain ⟨M,act,_,_,ref⟩ := D.motion h
  have fix : M.node i = i := by
    rw [act]
    have eq := tr_mk D.L h i.out
    rw [he,cout,cgroup (D.L.mul_mem (D.sq_mem (.inl rfl)) (D.Z_mem j)),cout] at eq
    exact eq
  exact ⟨M,fix,ref i j (by rw [fix]; exact he)⟩

end
end Gillibert.Quartic.Pair
end

section
namespace Gillibert.Quartic
open OMA.S_gillibert_ggraph_lovasz Medial Sum
open scoped Classical
noncomputable section
variable {G : Type} [Group G]
namespace Pair
variable [Finite G] (D : Pair G)

theorem path {Γ : SimpleGraph (Cycles D.a ⊕ Cycles D.b)} (hc : Γ.Connected)
    (join : ∀ x, Γ.Adj (inl (spot D.a x)) (inr (spot D.b x)))
    (edges : ∀ u v, Γ.Adj u v → ∃ x,
      (u = inl (spot D.a x) ∧ v = inr (spot D.b x)) ∨
      (v = inl (spot D.a x) ∧ u = inr (spot D.b x))) :
    ∃ (u v : Cycles D.a ⊕ Cycles D.b) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite D.Node
  let _ := Fintype.ofFinite (Cycles D.a)
  let _ := Fintype.ofFinite (Cycles D.b)
  let _ : Nonempty D.Node := ⟨D.node 1⟩
  apply Frame.path (H := D.frame) _ hc
  · intro i j
    exact join (D.Z j * i.out)
  · intro i j
    have e := join (D.a^2 * D.Z j * i.out)
    rw [D.as_left,D.as_right] at e
    exact e
  constructor
  · intro V f h₀ h₁ u v
    have eq (x : G) : f (inl (spot D.a x)) = f (inr (spot D.b x)) := by
      obtain ⟨j,hj|hj⟩ := D.change_rep x
      · rw [hj]
        exact h₀ (D.node x) j
      · rw [hj,D.as_left,D.as_right]
        exact h₁ (D.node x) j
    have p := hc.preconnected u v
    rw [SimpleGraph.reachable_eq_reflTransGen] at p
    induction p with
    | refl => rfl
    | @tail a b _ e ih =>
      apply ih.trans
      obtain ⟨x,⟨ha,hb⟩|⟨hb,ha⟩⟩ := edges a b e
      · rw [ha,hb,eq]
      · rw [ha,hb,eq]
  · intro i j
    obtain ⟨h,hh⟩ := moving i j
    obtain ⟨M,act,_⟩ := D.motion h
    exact ⟨M,by rw [act]; exact hh⟩
  · intro i j
    obtain ⟨h,hh⟩ := moving i j
    obtain ⟨M,_,act,_⟩ := D.motion h
    exact ⟨M,by rw [act]; exact hh⟩
  · intro i j
    obtain ⟨h,hh⟩ := moving i j
    obtain ⟨M,_,_,act,_⟩ := D.motion h
    exact ⟨M,by rw [act]; exact hh⟩
  · exact D.reflect
end Pair

variable {S : Set G}

def layers (s t : S) (ne : s ≠ t) (all : ∀ a : S, a = s ∨ a = t) :
    (Cycles (s : G) ⊕ Cycles (t : G)) ≃ Vertex G S :=
  Equiv.ofBijective (Sum.elim (fun v => (⟨s,v⟩ : Vertex G S)) (fun v => (⟨t,v⟩ : Vertex G S))) (by
    constructor
    · rintro (a|a) (b|b) e
      · exact congrArg inl (sigma_mk_injective (β := fun u : S => Cycles (u : G)) e)
      · exact (ne (congrArg Sigma.fst e)).elim
      · exact (ne (congrArg Sigma.fst e).symm).elim
      · exact congrArg inr (sigma_mk_injective (β := fun u : S => Cycles (u : G)) e)
    · rintro ⟨a,c⟩
      rcases all a with rfl|rfl
      · exact ⟨inl c,rfl⟩
      · exact ⟨inr c,rfl⟩)

/-- Two cyclic subgroups of order four, with the product of their squares
of order three. No transitivity is required. -/
theorem quartic [Finite G] (hc : (gGraph G S).Connected)
    (s t : S) (ne : s ≠ t) (all : ∀ a : S, a = s ∨ a = t)
    (hs : orderOf (s : G) = 4) (ht : orderOf (t : G) = 4)
    (hz : orderOf ((s : G)^2 * (t : G)^2) = 3) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let D : Pair G := ⟨s,t,hs,ht,hz⟩
  let F := layers s t ne all
  let Γ := (gGraph G S).comap F
  let iso : Γ ≃g gGraph G S := ⟨F,Iff.rfl⟩
  have join (x : G) : Γ.Adj (inl (Pair.spot D.a x)) (inr (Pair.spot D.b x)) :=
    ⟨ne,x,rfl,rfl⟩
  have edges (u v) (e : Γ.Adj u v) : ∃ x,
      (u = inl (Pair.spot D.a x) ∧ v = inr (Pair.spot D.b x)) ∨
      (v = inl (Pair.spot D.a x) ∧ u = inr (Pair.spot D.b x)) := by
    rcases u with a|a <;> rcases v with b|b
    · exact (e.1 rfl).elim
    · obtain ⟨x,hx,hy⟩ := e.2
      exact ⟨x,.inl ⟨congrArg inl (show Pair.spot D.a x = a from hx).symm,
        congrArg inr (show Pair.spot D.b x = b from hy).symm⟩⟩
    · obtain ⟨x,hx,hy⟩ := e.2
      exact ⟨x,.inr ⟨congrArg inl (show Pair.spot D.a x = b from hy).symm,
        congrArg inr (show Pair.spot D.b x = a from hx).symm⟩⟩
    · exact (e.1 rfl).elim
  obtain ⟨u,v,p,hp⟩ := D.path (iso.connected_iff.mpr hc) join edges
  exact ⟨iso u,iso v,p.map iso.toHom,hp.map iso.toHom iso.bijective⟩


end
end Gillibert.Quartic
end

section
/- Equal cyclic orders give a matching between any two layers by Hall's theorem. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
open Finset
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem count_coset [Fintype G] (s : S) (c : Cycles (s : G)) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) = c).card =
      orderOf (s : G) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  rw [← Nat.card_zpowers]
  let A := Subgroup.zpowers (s : G)
  let _ := Fintype.ofFinite A
  change _ = Nat.card A
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have h (x : G) : (Quotient.mk _ x : Cycles (s:G)) = Quotient.mk _ z ↔ x*z⁻¹ ∈ A :=
    by rw [eq_comm,Quotient.eq,QuotientGroup.rightRel_apply]
  refine card_bij' (fun x hx => (⟨x*z⁻¹,(h x).mp (mem_filter.mp hx).2⟩ : A))
    (fun a _ => a.val*z) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (by rw [mul_inv_cancel_right]; exact a.2)⟩
  · intro x _
    exact inv_mul_cancel_right _ _
  · intro a _
    exact Subtype.ext (mul_inv_cancel_right _ _)

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  let _ := Fintype.ofFinite (Cycles (s : G))
  let p := fun x : G => (Quotient.mk _ x : Cycles (s:G))
  rw [card_filter,← sum_fiberwise _ p]
  calc
    _ = ∑ c : Cycles (s : G), if c ∈ D then orderOf (s : G) else 0 := by
      apply sum_congr rfl
      intro c _
      have h : ∑ x ∈ univ.filter (fun x => p x = c), (if p x ∈ D then 1 else 0) =
          ∑ _x ∈ univ.filter (fun x => p x = c), (if c ∈ D then (1:ℕ) else 0) :=
        sum_congr rfl fun x hx => if_congr (by rw [(mem_filter.mp hx).2]) rfl rfl
      rw [h,sum_const,show (univ.filter fun x => p x = c).card = _ from count_coset s c]
      split <;> simp
    _ = _ := by rw [← sum_filter]; simp

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) ≃ Cycles (t : G), ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t:G))
  let R (c : Cycles (s:G)) (d : Cycles (t:G)) :=
    ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d
  have pos := orderOf_pos (s : G)
  have hc : Nat.card (Cycles (s:G)) = Nat.card (Cycles (t:G)) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [General.classes_mul_order,eq,General.classes_mul_order]
  suffices ∃ f, Function.Injective f ∧ ∀ x, R x (f x) by
    obtain ⟨f,inj,hf⟩ := this
    exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,hc⟩),hf⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro D
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← count_layer s D,eq,← count_layer t]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Quotient.mk _ x,(mem_filter.mp hx).2,x,rfl,rfl⟩⟩

theorem layer_permutation [Finite G] (σ : Equiv.Perm S)
    (ord : ∀ s : S, orderOf (s:G) = orderOf (σ s:G)) (ne : ∀ s, σ s ≠ s) :
    ∃ f : Equiv.Perm (Vertex G S), ∀ v, (f v).1 = σ v.1 ∧ (gGraph G S).Adj v (f v) := by
  choose e he using fun s : S => layer_matching s (σ s) (ord s)
  refine ⟨Equiv.sigmaCongr σ e,?_⟩
  rintro ⟨s,c⟩
  exact ⟨rfl,(ne s).symm,he s c⟩


end Gillibert.Core
end

section
/- Euler splicing between two sets of ports. A matching can be chosen
to connect every component of the graph of all allowed pairs, provided
the permitted pairs form disjoint bicliques and each vertex occurs evenly. -/
namespace Gillibert.Double
open Medial Finset
open scoped Classical
noncomputable section
abbrev Bit := ZMod 2
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

def obs (l : U → W) (r : V → W) (p : U ≃ V) :=
  Finset.univ.filter fun f : W → Bit => ∀ u, f (l u) = f (r (p u))

omit [Fintype V] in
theorem mem_obs {l : U → W} {r : V → W} {p : U ≃ V} {f : W → Bit} :
    f ∈ obs l r p ↔ ∀ u, f (l u) = f (r (p u)) := by simp [obs]

theorem splice (l : U → W) (r : V → W)
    (even : ∀ f : W → Bit, ∑ u, f (l u) + ∑ v, f (r v) = 0)
    (p : U ≃ V) (x y : U) {f} (hf : f ∈ obs l r p) (ne : f (l x) ≠ f (l y)) :
    obs l r ((Equiv.swap x y).trans p) ⊂ obs l r p := by
  have step := mem_obs.mp hf
  constructor
  · intro g hg
    have h := mem_obs.mp hg
    have hx : g (l x) = g (r (p y)) := by simpa using h x
    have hy : g (l y) = g (r (p x)) := by simpa using h y
    have away (u : U) (n : u ≠ x) (m : u ≠ y) : g (l u) = g (r (p u)) := by
      simpa [Equiv.swap_apply_of_ne_of_ne n m] using h u
    let F (z : W) := if f z = f (l x) then g z else 0
    have total : ∑ u, (F (l u) + F (r (p u))) = 0 := by
      rw [sum_add_distrib,Equiv.sum_comp p (fun y => F (r y))]
      exact even F
    rw [sum_eq_single x] at total
    · have hxx : g (l x) = g (r (p x)) := by
        apply cancel₂.mp
        simpa [F,← step] using total
      apply mem_obs.mpr
      intro u
      by_cases n : u = x
      · exact n.symm ▸ hxx
      by_cases m : u = y
      · rw [m,hy,← hxx,hx]
      exact away u n m
    · intro u _ n
      by_cases m : u = y
      · subst u
        simp [F,← step,ne.symm]
      simp [F,← step,← away u n m,twice]
    · simp
  · intro sub
    have h : f (l x) = f (r (p y)) := by simpa using mem_obs.mp (sub hf) x
    exact ne (h.trans (step y).symm)

theorem links (l : U → W) (r : V → W) (B : U → V → Prop)
    (even : ∀ f : W → Bit, ∑ u, f (l u) + ∑ v, f (r v) = 0)
    (match₀ : ∃ p : U ≃ V, ∀ u, B u (p u))
    (cross : ∀ x y v w, B x v → B y w → B x w → B y v) :
    ∃ p : U ≃ V, (∀ u, B u (p u)) ∧ ∀ f : W → Bit,
      (∀ u, f (l u) = f (r (p u))) → ∀ u v, B u v → f (l u) = f (r v) := by
  let T := {p : U ≃ V // ∀ u, B u (p u)}
  let _ : Nonempty T := ⟨match₀.choose,match₀.choose_spec⟩
  obtain ⟨p,hp⟩ := Finite.exists_min (fun p : T => (obs l r p.val).card)
  refine ⟨p.val,p.property,?_⟩
  intro f h x v hx
  obtain ⟨y,rfl⟩ := p.val.surjective v
  rw [← h y]
  by_contra ne
  let q := (Equiv.swap x y).trans p.val
  have hq : ∀ u, B u (q u) := by
    intro u
    by_cases n : u = x
    · simpa [q,n] using hx
    by_cases m : u = y
    · simpa [q,m] using cross x y _ _ (p.property x) (p.property y) hx
    simpa [q,Equiv.swap_apply_of_ne_of_ne n m] using p.property u
  exact (not_lt_of_ge (hp ⟨q,hq⟩)) (card_lt_card (splice l r even p.val x y (mem_obs.mpr h) ne))

end
end Gillibert.Double
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Double
open Medial
open scoped Classical Pointwise
noncomputable section
variable {G : Type} [Group G] {S : Set G}

abbrev Port (a : S) := Cycles ((a:G)^2)
def port (a : S) (x : G) : Port a := Quotient.mk _ x
def proj (a : S) (u : Port a) := point a u.out

theorem port_eq (a : S) (x y : G) :
    port a x = port a y ↔ y*x⁻¹ ∈ Subgroup.zpowers ((a:G)^2) := by
  rw [port,port,Quotient.eq,QuotientGroup.rightRel_apply]

theorem proj_port (a : S) (x : G) : proj a (port a x) = point a x := by
  apply (pt_eq _ _ _).mpr
  have le : Subgroup.zpowers ((a:G)^2) ≤ Subgroup.zpowers (a:G) :=
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
  exact le ((port_eq _ _ _).mp (port a x).out_eq)

def other (a : S) (v : Port a) := port a ((a:G) * v.out)

theorem proj_other (a : S) (v : Port a) : proj a (other a v) = proj a v := by
  rw [other,proj_port]
  symm
  apply (pt_eq a v.out _).mpr
  rw [mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem other_ne [Finite G] (a : S) (h : 2 ∣ orderOf (a:G)) (v : Port a) : other a v ≠ v := by
  intro e
  have mem := (port_eq a _ _).mp (v.out_eq.trans e.symm)
  rw [mul_inv_cancel_right] at mem
  have d := orderOf_dvd_of_mem_zpowers mem
  rw [orderOf_pow' _ (by decide : 2 ≠ 0),Nat.gcd_eq_right h] at d
  have pos := orderOf_pos (a:G)
  have ge := Nat.le_of_dvd (by omega) d
  omega

variable [Finite G]
theorem fiber (a : S) (u v : Port a) (e : proj a u = proj a v) :
    v = u ∨ v = other a u := by
  have eq := (pt_eq a u.out v.out).mp e
  obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr eq
  change (a:G)^k = v.out * u.out⁻¹ at hk
  rcases Nat.even_or_odd k with ⟨m,hm⟩|⟨m,hm⟩
  · have h : port a u.out = port a v.out := by
      rw [port_eq,← hk,hm,← two_mul,pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    exact Or.inl <| v.out_eq.symm.trans (h.symm.trans u.out_eq)
  right
  have h : port a ((a:G) * u.out) = port a v.out := by
    rw [port_eq,mul_inv_rev,← mul_assoc,← hk,hm,pow_succ _ (2*m),mul_inv_cancel_right,pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  exact v.out_eq.symm.trans h.symm

theorem few (a : S) (u v w : Port a) (e : proj a u = proj a v)
    (e' : proj a u = proj a w) : u = v ∨ u = w ∨ v = w := by
  rcases fiber a u v e with h|h
  · exact .inl h.symm
  exact .inr ((fiber a u w e').imp Eq.symm fun t => h.trans t.symm)

theorem sum_proj (a : S) (h : 2 ∣ orderOf (a:G)) [Fintype (Port a)] (f : Vertex G S → Bit) :
    ∑ u, f (proj a u) = 0 := by
  apply Finset.sum_ninvolution (other a)
  · intro u; rw [proj_other,twice]
  · exact fun u _ => other_ne a h u
  · exact fun _ => Finset.mem_univ _
  · intro u
    exact ((fiber a (other a u) u (proj_other _ _)).resolve_left (other_ne a h u).symm).symm

end
end Gillibert.Double
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Double
open Medial
open scoped Classical Pointwise
noncomputable section
variable {G : Type} [Group G] {S : Set G} (a b : S)

def meets (u : Port a) (v : Port b) : Prop := ∃ x : G, port a x = u ∧ port b x = v

theorem square
    (perm : (Subgroup.zpowers ((a:G)^2) : Set G) * (Subgroup.zpowers ((b:G)^2) : Set G) =
      (Subgroup.zpowers ((b:G)^2) : Set G) * (Subgroup.zpowers ((a:G)^2) : Set G))
    (u v : Port a) (j k : Port b) (h : meets a b u j) (g : meets a b v k)
    (e : meets a b u k) : meets a b v j := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨z,rfl,rfl⟩ := g
  obtain ⟨y,hx,hz⟩ := e
  have ab : x*z⁻¹ ∈ (Subgroup.zpowers ((b:G)^2) : Set G) *
      (Subgroup.zpowers ((a:G)^2) : Set G) := by
    rw [← perm]
    exact ⟨_,(port_eq _ _ _).mp hx,_,(port_eq _ _ _).mp hz.symm,by group⟩
  obtain ⟨t,ht,s,hs,w⟩ := ab
  refine ⟨s*z, ((port_eq _ _ _).mpr ?_).symm, (port_eq _ _ _).mpr ?_⟩
  · rw [mul_inv_cancel_right]
    exact hs
  · rw [mul_inv_rev,← mul_assoc,← w,mul_inv_cancel_right]
    exact ht

theorem through [Finite G] (eq : orderOf (a:G) = orderOf (b:G)) :
    ∃ p : Port a ≃ Port b, ∀ u, meets a b u (p u) := by
  exact Core.layer_matching (S := Set.univ) ⟨(a:G)^2,Set.mem_univ _⟩ ⟨(b:G)^2,Set.mem_univ _⟩
    (by change orderOf ((a:G)^2) = orderOf ((b:G)^2)
        rw [orderOf_pow' _ (by decide : 2 ≠ 0),orderOf_pow' _ (by decide : 2 ≠ 0),eq])

theorem common (ne : a ≠ b) {u v} (h : meets a b u v) :
    (gGraph G S).Adj (proj a u) (proj b v) := by
  obtain ⟨x,rfl,rfl⟩ := h
  rw [proj_port,proj_port]
  exact adj_point a b x ne

theorem trace [Finite G] (hc : (gGraph G S).Connected)
    (ne : a ≠ b) (all : ∀ t : S, t = a ∨ t = b) (eq : orderOf (a:G) = orderOf (b:G))
    (h : 2 ∣ orderOf (a:G))
    (perm : (Subgroup.zpowers ((a:G)^2) : Set G) * (Subgroup.zpowers ((b:G)^2) : Set G) =
      (Subgroup.zpowers ((b:G)^2) : Set G) * (Subgroup.zpowers ((a:G)^2) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite (Port a)
  let _ := Fintype.ofFinite (Port b)
  have := finite_vertex (G := G) (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have e (f : Vertex G S → Bit) :
      ∑ u, f (proj a u) + ∑ v, f (proj b v) = 0 := by
    rw [sum_proj a h,sum_proj b (eq ▸ h),zero_add]
  obtain ⟨p,hp,glue⟩ :=
    links (proj a) (proj b) (meets a b) e (through a b eq) (square a b perm)
  let P : Pairing (Vertex G S) (Port a) := {
    l := proj a
    r := fun u => proj b (p u)
    diff := fun u => (common a b ne (hp u)).ne
    few := by
      intro x u v w hu hv hw
      by_cases h : x.1 = a
      · have side (i : Port a) : proj a i = x ∨ proj b (p i) = x → proj a i = x :=
          fun d => d.resolve_right fun m => ne ((congrArg Sigma.fst m).trans h).symm
        exact few _ _ _ _ ((side _ hu).trans (side _ hv).symm) ((side _ hu).trans (side _ hw).symm)
      · have side (i : Port a) : proj a i = x ∨ proj b (p i) = x → proj b (p i) = x :=
          fun d => d.resolve_left fun m => h (congrArg Sigma.fst m).symm
        exact (few b (p u) (p v) (p w) ((side _ hu).trans (side _ hv).symm)
          ((side _ hu).trans (side _ hw).symm)).imp (fun h => p.injective h) (Or.imp (fun h => p.injective h) (fun h => p.injective h)) }
  have even (f : Vertex G S → Bit) : ∑ u, (f (P.l u) + f (P.r u)) = 0 := by
    change ∑ u, (f (proj a u) + f (proj b (p u))) = 0
    rw [Finset.sum_add_distrib,Equiv.sum_comp p (fun v => f (proj b v))]
    exact e f
  let x := point a 1
  obtain ⟨l,nd,ch,stay⟩ := P.closed even x
  let f (z : Vertex G S) : Bit := if z ∈ x::l then 1 else 0
  have test (u) : f (proj a u) = f (proj b (p u)) := by
    change f (P.l u) = f (P.r u)
    exact if_congr ⟨fun h => stay _ _ h ⟨u,.inl ⟨rfl,rfl⟩⟩,
      fun h => stay _ _ h ⟨u,.inr ⟨rfl,rfl⟩⟩⟩ rfl rfl
  have same (z : G) : f (point a z) = f (point b z) := by
    simpa only [proj_port] using glue f test (port a z) (port b z) ⟨z,rfl,rfl⟩
  have edge {v w} (hw : (gGraph G S).Adj v w) : f v = f w := by
    obtain ⟨z,hv,hw⟩ := hw.2
    have q (u : Vertex G S) (hu : Quotient.mk _ z = u.2) : f u = f (point b z) := by
      have g := congrArg f ((Core.pt_rep_iff u z).mpr hu).symm
      exact g.trans (by rcases all u.1 with h|h <;> rw [h]; exact same z)
    exact (q v hv).trans (q w hw).symm
  have span (v) : f x = f v := by
    have m := hc.preconnected x v
    rw [SimpleGraph.reachable_eq_reflTransGen] at m
    induction m with
    | refl => rfl
    | tail _ g ih => exact ih.trans (edge g)
  refine path_of_order (x::l) (by simp) (ch.imp ?_) nd ?_
  · rintro u v ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact common _ _ ne (hp i)
    · exact (common _ _ ne (hp i)).symm
  · intro v
    by_contra n
    have hv : f v = 0 := if_neg n
    have hx : f x = 1 := if_pos (by simp)
    exact one_ne_zero (hx.symm.trans ((span v).trans hv))


end
end Gillibert.Double
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H4_R1.H1 := by
  intro G grp fin S hc _ s t ne all eq h
  rcases h with ⟨even,perm⟩|⟨hs,hz⟩
  · exact Double.trace s t hc ne all eq even perm
  · exact Quartic.quartic hc s t ne all hs (eq.symm.trans hs) hz
end
