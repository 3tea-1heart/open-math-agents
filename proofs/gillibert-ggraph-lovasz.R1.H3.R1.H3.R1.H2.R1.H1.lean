import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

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
/- A parity form of multilinear interpolation on the product of ternary sets.
Any product with fewer linear factors than zero-mean coordinates vanishes
after summing against the signed weight. -/
namespace Gillibert.Rainbow
open Finset
open scoped Classical
noncomputable section
abbrev Bit := ZMod 2
abbrev Three := Fin 3
abbrev States (I : Type) := I → Three
variable {I : Type} [DecidableEq I]

@[simp] theorem twice (a : Bit) : a+a = 0 := by
  rw [← two_mul,show (2:Bit)=0 by decide,zero_mul]

def Cancels (μ : States I → Bit) (U : Finset I) : Prop :=
  ∀ i ∈ U, ∀ σ : States I, μ σ + μ (σ + Pi.single i 1) + μ (σ + Pi.single i 2) = 0

theorem Cancels.prod {μ : States I → Bit} {U : Finset I}
    (h : Cancels μ U) (x : I) (f : Three → Bit) :
    Cancels (fun σ => μ σ * f (σ x)) (U.erase x) := by
  intro i hi σ
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  simp only [Pi.add_apply,Pi.single_eq_of_ne ne.symm,add_zero,← add_mul,h i mem σ,zero_mul]

variable [Fintype I]

theorem total {μ : States I → Bit} {U : Finset I} (h : Cancels μ U) (i : I) (hi : i ∈ U) :
    ∑ σ, μ σ = 0 := by
  have E (v : States I) : (∑ σ, μ (σ + v)) = ∑ σ, μ σ := Equiv.sum_comp (Equiv.addRight v) μ
  have z : ∑ σ, (μ σ + μ (σ + Pi.single i 1) + μ (σ + Pi.single i 2)) = 0 :=
    sum_eq_zero fun σ _ => h i hi σ
  rwa [sum_add_distrib,sum_add_distrib,E,E,twice,zero_add] at z

def line (d : I → Three → I → Bit) (σ : States I) (x : I) : Bit :=
  ∑ i, d i (σ i) x

theorem low (d : I → Three → I → Bit) (T U : Finset I)
    (μ : States I → Bit) (h : Cancels μ U) (lt : T.card < U.card) :
    ∑ σ, μ σ * ∏ x ∈ T, line d σ x = 0 := by
  induction T using Finset.induction_on generalizing μ U with
  | empty =>
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) lt)
    simpa using total h i hi
  | @insert a T ha ih =>
    rw [card_insert_of_notMem ha] at lt
    have expand (σ : States I) : μ σ * ∏ x ∈ insert a T, line d σ x =
        ∑ i, μ σ * d i (σ i) a * ∏ x ∈ T, line d σ x := by
      rw [prod_insert ha,← sum_mul,← mul_sum, mul_assoc]
      rfl
    simp_rw [expand]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    apply ih (U.erase i) _ (h.prod i (fun j => d i j a))
    have := card_le_card (show U ⊆ insert i (U.erase i) by intro x hx; by_cases e : x = i <;> simp [e,hx])
    have := card_insert_le i (U.erase i)
    omega

end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def mark (i : I) := (Pi.single i (1 : Bit) : I → Bit)
def evaluate (d : I → Three → I → Bit) (μ : States I → Bit) (D : Finset I) (q : I → Bit) :=
  ∑ σ, μ σ * ∏ x ∈ D, (line d σ x + (1 + q x))

theorem expanded (d : I → Three → I → Bit) (μ : States I → Bit) (D : Finset I) (q : I → Bit) :
    evaluate d μ D q =
    ∑ T ∈ D.powerset, (∑ σ, μ σ * ∏ x ∈ T, line d σ x) * ∏ x ∈ D \ T, (1 + q x) := by
  unfold evaluate
  simp_rw [prod_add _ _ D, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem short (q : I → Bit) (hq : ∑ i, q i = 1) (T : Finset I) (le : T.card ≤ 1) :
    ∏ x ∈ T, (1 + q x) = ∑ z, q z * ∏ x ∈ T, (1 + mark z x) := by
  by_cases zero : T.card = 0
  · rw [card_eq_zero.mp zero]
    simp [hq]
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  simp only [prod_singleton,mul_add,mul_one,sum_add_distrib,hq]
  rw [sum_eq_single x]
  · simp [mark]
  · intro y _ h
    rw [mark,Pi.single_eq_of_ne h.symm,mul_zero]
  · simp

theorem interpolation (d : I → Three → I → Bit) (μ : States I → Bit) (D U : Finset I)
    (h : Cancels μ U) (le : D.card ≤ U.card + 1) (q : I → Bit) (hq : ∑ i, q i = 1) :
    evaluate d μ D q = ∑ z, q z * evaluate d μ D (mark z) := by
  simp_rw [expanded,mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro T ht
  by_cases small : T.card < U.card
  · simp [low d T U μ h small]
  have card : (D \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset (mem_powerset.mp ht)]
    omega
  rw [short q hq _ card, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem one_only (d : I → Three → I → Bit) (μ : States I → Bit) (D : Finset I)
    (q : I → Bit) (ne : evaluate d μ D q ≠ 0) :
    ∃ σ, μ σ ≠ 0 ∧ ∀ x ∈ D, line d σ x = q x := by
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨m,n⟩ := mul_ne_zero_iff.mp hσ
  refine ⟨σ,m,?_⟩
  intro x hx
  have v := (prod_ne_zero_iff.mp n) x hx
  exact (show ∀ a b : Bit, a + (1 + b) ≠ 0 → a = b by decide) _ _ v

end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def test (d : I → Three → I → Bit) (σ : States I) : Matrix I I Bit :=
  Matrix.of fun i => d i (σ i)

def weight (d : I → Three → I → Bit) (b : I) (j : Three) (σ : States I) : Bit :=
  if σ b = j then (test d σ).det else 0

omit [Fintype I] in
theorem update (d : I → Three → I → Bit) (σ : States I) (i : I) (k : Three) :
    (test d σ).updateRow i (d i (σ i + k)) = test d (σ + Pi.single i k) := by
  ext u x
  by_cases e : u = i
  · subst u; simp [test,Matrix.updateRow_apply]
  · simp [test,Matrix.updateRow_apply,e]

theorem cancel_det (d : I → Three → I → Bit) (a b : I) (j : Three)
    (tri : ∀ i, i ≠ a → ∀ k, d i k + d i (k+1) = d i (k+2)) :
    Cancels (weight d b j) ((univ.erase a).erase b) := by
  intro i hi σ
  have nb := (mem_erase.mp hi).1
  have na := (mem_erase.mp (mem_erase.mp hi).2).1
  simp only [weight,Pi.add_apply,Pi.single_eq_of_ne nb.symm,add_zero]
  split
  · have h := Matrix.det_updateRow_add (test d σ) i (d i (σ i)) (d i (σ i + 1))
    rw [tri i na,update,update] at h
    have e : (test d σ).updateRow i (d i (σ i)) = test d σ := by
      simpa using update d σ i 0
    rw [e] at h
    rw [← h, twice]
  · simp

theorem same (s : I) {q t : I → Bit} (h : ∀ i ∈ univ.erase s, q i = t i)
    (hq : ∑ i, q i = 1) (ht : ∑ i, t i = 1) : q = t := by
  funext i
  by_cases he : i = s
  · subst i
    have g : ∑ i ∈ univ.erase s, q i = ∑ i ∈ univ.erase s, t i := sum_congr rfl h
    rw [← add_sum_erase _ q (mem_univ s),g] at hq
    rw [← add_sum_erase _ t (mem_univ s)] at ht
    exact add_right_cancel (hq.trans ht.symm)
  exact h i (by simp [he])

/-- An odd count at one boundary with one fixed choice forces a selection
at a singleton boundary. The first coordinate is the exceptional row. -/
theorem select (d : I → Three → I → Bit) (a b : I) (j : Three)
    (tri : ∀ i, i ≠ a → ∀ k, d i k + d i (k+1) = d i (k+2))
    (sums : ∀ σ, ∑ i, line d σ i = 1)
    (q : I → Bit) (hq : ∑ i, q i = 1)
    (odd : evaluate d (weight d b j) (univ.erase a) q ≠ 0) :
    ∃ (σ : States I) (z : I), (test d σ).det ≠ 0 ∧ line d σ = mark z := by
  have le : (univ.erase a).card ≤ ((univ.erase a).erase b).card + 1 := by
    have := card_le_card (show univ.erase a ⊆ insert b ((univ.erase a).erase b) by
      intro x hx; by_cases e : x = b <;> simp [e,hx])
    have := card_insert_le b ((univ.erase a).erase b)
    omega
  rw [interpolation d _ _ _ (cancel_det d a b j tri) le _ hq] at odd
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero odd
  obtain ⟨σ,hσ,e⟩ := one_only _ _ _ _ (mul_ne_zero_iff.mp hz).2
  refine ⟨σ,z,?_,same a e (sums σ) ?_⟩
  · unfold weight at hσ
    split at hσ
    · exact hσ
    · contradiction
  · simp [mark,Pi.single_apply]

end
end Gillibert.Rainbow
end

section
/- A nonsingular selection is a tree. Reading its rows along a simple path
adds the endpoint vectors. When the total equals a singleton, row
independence forces this path to use every row. -/
namespace Gillibert.Rainbow
open Sum Finset
open scoped Classical
noncomputable section

structure Tree (I : Type) where
  root : I
  base : I
  l : I → I
  r : I → I

namespace Tree
variable {I : Type} (P : Tree I)

def Links (i x y : I) := (P.l i = x ∧ P.r i = y) ∨ (P.l i = y ∧ P.r i = x)

inductive Track : I → List (I ⊕ I) → Prop
  | start : Track P.base [inl P.base,inr P.root]
  | step {i x y l} : i ≠ P.root → P.Links i x y → Track y l →
      Track x (inl x :: inr i :: l)

def Good (x : I) := ∃ l, P.Track x l ∧ l.Nodup

variable {P} {x y i : I} {l : List (I ⊕ I)}

theorem start_good (P : Tree I) : P.Good P.base := ⟨_,.start,by simp⟩

theorem Track.basic (p : P.Track x l) : ∃ t, l = inl x :: t := by
  cases p <;> exact ⟨_,rfl⟩

theorem Track.left (p : P.Track x l) (d : l.Nodup) {v : I} (h : inl v ∈ l) : P.Good v := by
  induction p with
  | start => simp at h; rw [h]; exact start_good _
  | @step i x y l e hn t ih =>
    simp at h
    rcases h with rfl|h
    · exact ⟨_,.step e hn t,d⟩
    · exact ih (List.nodup_cons.mp (List.nodup_cons.mp d).2).2 h

theorem Track.right (p : P.Track x l) {v : I} (h : inr v ∈ l) (e : v ≠ P.root) :
    inl (P.l v) ∈ l ∧ inl (P.r v) ∈ l := by
  induction p with
  | start => simp [e] at h
  | @step i x y l _ link t ih =>
    simp at h
    rcases h with rfl|h
    · obtain ⟨s,rfl⟩ := t.basic
      rcases link with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k]
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h).1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h).2)⟩

theorem extend (e : i ≠ P.root) (link : P.Links i x y) (hy : P.Good y) : P.Good x := by
  by_contra hx
  obtain ⟨l,p,d⟩ := hy
  have n : inl x ∉ l := fun h => hx (p.left d h)
  have m : inr i ∉ l := by
    intro h
    have := p.right h e
    rcases link with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact n this.1
    · exact n this.2
  exact hx ⟨_,.step e link p,by simp [n,m,d]⟩

variable [DecidableEq I]

def mat (P : Tree I) : Matrix I I Bit :=
  Matrix.of fun i => if i = P.root then mark P.base else mark (P.l i) + mark (P.r i)

theorem root_row (P : Tree I) : P.mat P.root = mark P.base := by
  funext x; simp [mat]

theorem row (e : i ≠ P.root) : P.mat i = mark (P.l i) + mark (P.r i) := by
  funext x; simp [mat,e]

theorem row_step (e : i ≠ P.root) (link : P.Links i x y) : P.mat i = mark x + mark y := by
  rw [row e]
  rcases link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [add_comm]

variable [Fintype I]

theorem reachable (P : Tree I) (h : P.mat.det ≠ 0) (z : I) : P.Good z := by
  let f (x : I) : Bit := if P.Good x then 0 else 1
  have zero : P.mat.mulVec f = 0 := by
    ext1 i
    change P.mat i ⬝ᵥ f = 0
    by_cases e : i = P.root
    · subst i; rw [root_row]
      simp [mark,f,P.start_good]
    have iff : P.Good (P.l i) ↔ P.Good (P.r i) :=
      ⟨extend e (.inr ⟨rfl,rfl⟩),extend e (.inl ⟨rfl,rfl⟩)⟩
    rw [row e,add_dotProduct]
    simp [mark,f,iff]
  have zf : f = 0 := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    (zero.trans P.mat.mulVec_zero.symm)
  by_contra n
  have e : f z = 0 := congrFun zf z
  simp [f,n] at e

end Tree
end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow.Tree
open Sum Finset
open scoped Classical Matrix
noncomputable section
variable {I : Type} [DecidableEq I] {P : Tree I} {x : I} {l : List (I ⊕ I)}

def pick (l : List (I ⊕ I)) (i : I) : Bit := if inr i ∈ l then 1 else 0

theorem pick_step (i x : I) (h : inr i ∉ l) :
    pick (inl x :: inr i :: l) = mark i + pick l := by
  funext j
  by_cases e : j = i
  · subst j; simp [pick,mark,h]
  · simp [pick,mark,e]

omit [DecidableEq I] in
theorem Track.base (p : P.Track x l) : inl P.base ∈ l := by
  induction p with
  | start => simp
  | step _ _ _ ih => simp [ih]

variable [Fintype I]

theorem mark_mul (P : Tree I) (i : I) : (mark i) ᵥ* P.mat = P.mat i := by
  rw [mark,Matrix.single_vecMul,one_smul]; rfl

theorem Track.sum (p : P.Track x l) (d : l.Nodup) : pick l ᵥ* P.mat = mark x := by
  induction p with
  | start =>
    have e : pick [inl P.base,inr P.root] = mark P.root := by
      funext i; simp [pick,mark,Pi.single_apply]
    rw [e,mark_mul,root_row]
  | @step i x y l e link _ ih =>
    obtain ⟨hl,dl⟩ := List.nodup_cons.mp (List.nodup_cons.mp d).2
    rw [pick_step i x hl,Matrix.add_vecMul,ih dl,mark_mul,row_step e link,add_assoc]
    have eq : mark y + mark y = 0 := by funext j; exact twice _
    rw [eq,add_zero]

theorem Track.full (p : P.Track x l) (d : l.Nodup)
    (det : P.mat.det ≠ 0) (target : (1 : I → Bit) ᵥ* P.mat = mark x) :
    ∀ z, z ∈ l := by
  have eq : pick l = (1 : I → Bit) :=
    Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr det)) ((p.sum d).trans target.symm)
  have right (i : I) : inr i ∈ l := by
    by_contra n
    have := congrFun eq i
    simp [pick,n] at this
  rintro (v|i)
  · by_contra n
    have z : P.mat.mulVec (mark v) = 0 := by
      ext1 i
      change P.mat i ⬝ᵥ mark v = 0
      by_cases e : i = P.root
      · subst i
        have h : v ≠ P.base := fun he => n (he.symm ▸ p.base)
        rw [root_row]
        simp [mark,h]
      obtain ⟨a,b⟩ := p.right (right i) e
      have ha : v ≠ P.l i := fun he => n (he.symm ▸ a)
      have hb : v ≠ P.r i := fun he => n (he.symm ▸ b)
      rw [row e,add_dotProduct]
      simp [mark,ha,hb]
    have c := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr det)) (z.trans P.mat.mulVec_zero.symm)
    have := congrFun c v
    simp [mark] at this
  · exact right i

omit [DecidableEq I] [Fintype I] in
theorem Track.chain (p : P.Track x l) {Γ : SimpleGraph (I ⊕ I)}
    (first : Γ.Adj (inl P.base) (inr P.root))
    (join : ∀ i, i ≠ P.root → Γ.Adj (inl (P.l i)) (inr i) ∧ Γ.Adj (inl (P.r i)) (inr i)) :
    l.IsChain Γ.Adj := by
  induction p with
  | start => simp [first]
  | @step i x y l e link t ih =>
    obtain ⟨m,rfl⟩ := t.basic
    have g := join i e
    rcases link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .cons_cons g.1 (.cons_cons g.2.symm ih)
    · exact .cons_cons g.2 (.cons_cons g.1.symm ih)

theorem path {Γ : SimpleGraph (I ⊕ I)}
    (first : Γ.Adj (inl P.base) (inr P.root))
    (join : ∀ i, i ≠ P.root → Γ.Adj (inl (P.l i)) (inr i) ∧ Γ.Adj (inl (P.r i)) (inr i))
    (det : P.mat.det ≠ 0) (target : (1 : I → Bit) ᵥ* P.mat = mark x) :
    ∃ (u v : I ⊕ I) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,p,d⟩ := P.reachable det x
  exact path_of_order l (List.ne_nil_of_mem p.base) (p.chain first join) d (p.full d det target)

end
end Gillibert.Rainbow.Tree
end

section
namespace Gillibert.Rainbow
open Sum Finset
open scoped Classical Matrix
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def rows (u a : I) (N : I → Three → I) (i : I) (k : Three) : I → Bit :=
  if i = u then mark a else mark (N i k) + mark (N i (k+1))

omit [Fintype I] in
theorem triangle (u a : I) (N : I → Three → I) (i : I) (ne : i ≠ u) (k : Three) :
    rows u a N i k + rows u a N i (k+1) = rows u a N i (k+2) := by
  have E : k + 1 + 1 = k + 2 := by revert k; decide
  have F : k + 2 + 1 = k := by revert k; decide
  simp only [rows,if_neg ne,E,F]
  rw [add_assoc,← add_assoc (mark (N i (k+1)))]
  have z : mark (N i (k+1)) + mark (N i (k+1)) = 0 := by funext j; exact twice _
  rw [z,zero_add,add_comm]

theorem sums (u a : I) (N : I → Three → I) (σ : States I) :
    ∑ i, line (rows u a N) σ i = 1 := by
  unfold line
  rw [sum_comm,sum_eq_single u]
  · simp [rows,mark,Pi.single_apply]
  · intro j _ h
    simp [rows,h,Pi.add_apply,mark,Pi.single_apply,sum_add_distrib]
  · simp

def picked (u a : I) (N : I → Three → I) (σ : States I) : Tree I :=
  ⟨u,a,fun i => N i (σ i),fun i => N i (σ i + 1)⟩

omit [Fintype I] in
theorem mat_eq (u a : I) (N : I → Three → I) (σ : States I) :
    (picked u a N σ).mat = test (rows u a N) σ := rfl

theorem output (u a : I) (N : I → Three → I) (σ : States I) :
    (1 : I → Bit) ᵥ* (picked u a N σ).mat = line (rows u a N) σ := by
  funext i
  simp [mat_eq,Matrix.vecMul,dotProduct,line,test]

/-- It suffices that a single parity count is nonzero. The prescribed
boundary used for this test can have any odd cardinality. -/
theorem path {Γ : SimpleGraph (I ⊕ I)} (u a : I) (N : I → Three → I)
    (first : Γ.Adj (inl a) (inr u)) (join : ∀ i, i ≠ u → ∀ k, Γ.Adj (inl (N i k)) (inr i))
    (b : I) (j : Three) (q : I → Bit) (hq : ∑ i, q i = 1)
    (odd : evaluate (rows u a N) (weight (rows u a N) b j) (univ.erase u) q ≠ 0) :
    ∃ (x y : I ⊕ I) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨σ,z,det,eq⟩ := select _ _ _ _ (triangle u a N) (sums u a N) q hq odd
  apply Tree.path (P := picked u a N σ) (x := z) first _ det
  · exact (output u a N σ).trans eq
  · exact fun i h => ⟨join i h _,join i h _⟩


end
end Gillibert.Rainbow
end

section
/- With two choices fixed, the resulting parity function can be quadratic.
A minimal nonzero evaluation has at most two nonzero coordinates. -/
namespace Gillibert.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def active (D : Finset I) (q : I → Bit) := D.filter (fun i => q i ≠ 0)

theorem low_eval {d : I → Three → I → Bit} {μ : States I → Bit} {D U : Finset I}
    (h : Cancels μ U) (lt : D.card < U.card) (q : I → Bit) : evaluate d μ D q = 0 := by
  rw [expanded]
  apply sum_eq_zero
  intro T ht
  rw [low d T U μ h ((card_le_card (mem_powerset.mp ht)).trans_lt lt),zero_mul]

theorem difference (d : I → Three → I → Bit) (μ : States I → Bit) {D : Finset I}
    {x} (hx : x ∈ D) (q : I → Bit) :
    evaluate d μ (D.erase x) q = evaluate d μ D q + evaluate d μ D (Function.update q x (1+q x)) := by
  unfold evaluate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have E : ∏ i ∈ D.erase x, (line d σ i + (1 + Function.update q x (1+q x) i)) =
      ∏ i ∈ D.erase x, (line d σ i + (1 + q i)) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [← mul_add,← mul_prod_erase _ (fun i => line d σ i + (1+ q i)) hx,
    ← mul_prod_erase _ (fun i => line d σ i + (1 + Function.update q x (1+q x) i)) hx,
    E, ← add_mul, Function.update_self, add_add_add_comm,twice,zero_add,add_left_comm,twice,add_zero,one_mul]

omit [Fintype I] in
theorem count_change (D : Finset I) (x : I) (q : I → Bit) :
    (active D (Function.update q x (1+q x))).card ≤ (active (D.erase x) q).card + 1 := by
  apply le_trans _ (card_insert_le x (active (D.erase x) q))
  apply card_le_card
  intro i hi
  by_cases e : i = x
  · exact mem_insert.mpr (.inl e)
  obtain ⟨h,n⟩ := mem_filter.mp hi
  rw [Function.update_of_ne e] at n
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨e,h⟩,n⟩))

theorem minimal (d : I → Three → I → Bit) (μ : States I → Bit) (U : Finset I)
    (h : Cancels μ U) (D : Finset I) (q : I → Bit)
    (ne : evaluate d μ D q ≠ 0)
    (mn : ∀ p : I → Bit, (active D p).card < (active D q).card → evaluate d μ D p = 0) :
    U.card + (active D q).card ≤ D.card := by
  induction D using Finset.strongInductionOn
  rename_i D ih
  by_cases small : active D q = ∅
  · rw [small,card_empty,add_zero]
    exact le_of_not_gt fun lt => ne (low_eval h lt q)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr small
  obtain ⟨mem,n⟩ := mem_filter.mp hx
  have card : (active (D.erase x) q).card + 1 = (active D q).card := by
    have e : active (D.erase x) q = (active D q).erase x := by ext; simp [active,and_assoc]
    rw [e,card_erase_add_one hx]
  have z : 1 + q x = 0 := (show ∀ a : Bit, a ≠ 0 → 1 + a = 0 by decide) _ n
  have e : active D (Function.update q x (1+q x)) = active (D.erase x) q := by
    ext i
    by_cases m : i = x
    · subst i; simp [active,z]
    simp [active,m]
  have small : evaluate d μ (D.erase x) q ≠ 0 := by
    rw [difference d μ mem,mn (Function.update q x (1+q x)) (by rw [e]; omega),add_zero]
    exact ne
  have hc := card_erase_add_one mem
  have call := ih (D.erase x) (erase_ssubset mem) small
  suffices ∀ p : I → Bit, (active (D.erase x) p).card < (active (D.erase x) q).card →
      evaluate d μ (D.erase x) p = 0 by
    have := call this
    omega
  intro p hp
  have hh := count_change D x p
  have le : (active D p).card ≤ (active (D.erase x) p).card + 1 := by
    apply le_trans _ (card_insert_le x (active (D.erase x) p))
    apply card_le_card
    intro i hi
    by_cases m : i = x
    · exact mem_insert.mpr (.inl m)
    simp [active,m] at hi ⊢
    exact hi
  rw [difference d μ mem,mn _ (by omega),mn _ (by omega),add_zero]

end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def pairWeight (d : I → Three → I → Bit) (b c : I) (j k : Three) (σ : States I) : Bit :=
  if σ c = k then weight d b j σ else 0

theorem cancels_two (u a : I) (N : I → Three → I) (b c : I) (j k : Three) :
    Cancels (pairWeight (rows u a N) b c j k) (((univ.erase u).erase b).erase c) := by
  intro i hi σ
  obtain ⟨ne,m⟩ := mem_erase.mp hi
  simp only [pairWeight, Pi.add_apply, Pi.single_eq_of_ne ne.symm, add_zero]
  split
  · exact cancel_det _ _ b j (triangle u a N) i m σ
  · simp

theorem two_points (y : I) (q : I → Bit)
    (le : (active (univ.erase y) q).card ≤ 2) :
    ∃ i j : I, ∀ x ∈ univ.erase y, q x = (mark y + mark i + mark j) x := by
  let T := active (univ.erase y) q
  have E (x) (hx : x ∈ univ.erase y) : (q x ≠ 0) ↔ x ∈ T := by simp [T,active,hx]
  have z (x) (hx : x ∈ univ.erase y) : mark y x = 0 :=
    Pi.single_eq_of_ne (mem_erase.mp hx).1 _
  have P (x) (hx : x ∈ univ.erase y) : q x = if x ∈ T then 1 else 0 := by
    simp only [← E x hx]
    exact (show ∀ u : Bit, u = if u ≠ 0 then 1 else 0 by decide) _
  change T.card ≤ 2 at le
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with e|e|e
  · refine ⟨y,y,fun x hx => ?_⟩
    rw [P x hx,card_eq_zero.mp e]; simp [z x hx]
  · obtain ⟨i,hi⟩ := card_eq_one.mp e
    refine ⟨i,y,fun x hx => ?_⟩
    rw [P x hx,hi,Pi.add_apply,Pi.add_apply,z x hx]
    simp [mark,Pi.single_apply]
  obtain ⟨i,j,ne,h⟩ := card_eq_two.mp e
  refine ⟨i,j,fun x hx => ?_⟩
  rw [P x hx,h,Pi.add_apply,Pi.add_apply,z x hx]
  by_cases r : x = i
  · subst x; simp [mark,ne]
  · simp [mark,Pi.single_apply,r]

theorem sample_two (u a y : I) (N : I → Three → I)
    (b c : I) (j k : Three) (q : I → Bit)
    (odd : evaluate (rows u a N) (pairWeight (rows u a N) b c j k) (univ.erase y) q ≠ 0) :
    ∃ (σ : States I) (x z : I), (test (rows u a N) σ).det ≠ 0 ∧
      line (rows u a N) σ = mark y + mark x + mark z := by
  let d := rows u a N
  let μ := pairWeight d b c j k
  let D := univ.erase y
  let T := {p : I → Bit // evaluate d μ D p ≠ 0}
  let _ : Nonempty T := ⟨q,odd⟩
  obtain ⟨p,hp⟩ := Finite.exists_min (fun p : T => (active D p.val).card)
  have size := minimal d μ _ (cancels_two u a N b c j k) D p.val p.2
    (by intro w hw; by_contra hn; exact (hp ⟨w,hn⟩).not_gt hw)
  have drop (F : Finset I) (i : I) : F.card ≤ (F.erase i).card + 1 := by
    apply le_trans _ (card_insert_le i (F.erase i))
    exact card_le_card (by intro x hx; by_cases e : x = i <;> simp [e,hx])
  have le : (active D p.val).card ≤ 2 := by
    have := drop (univ.erase u) b
    have := drop ((univ.erase u).erase b) c
    have e : (univ.erase u).card = D.card := by simp [D]
    omega
  obtain ⟨x,z,hz⟩ := two_points y p.val le
  obtain ⟨σ,hσ,e⟩ := one_only d μ D p.val p.2
  refine ⟨σ,x,z,?_,same y (fun i hi => (e i hi).trans (hz i hi)) (sums u a N σ) ?_⟩
  · unfold μ pairWeight weight at hσ
    split at hσ <;> try contradiction
    split at hσ <;> try contradiction
    exact hσ
  · simp [sum_add_distrib,mark,Pi.single_apply]

end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow
open Finset
open scoped Classical Matrix
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

theorem cancel {a b : Bit} : a + b = 0 ↔ a = b := by revert a b; decide
theorem one {a : Bit} (h : a ≠ 0) : a = 1 := (show ∀ x : Bit, x ≠ 0 → x = 1 by decide) a h

variable (l r : I → I)
omit [Fintype I] in
def raw : Matrix I I Bit := Matrix.of fun i => mark (l i) + mark (r i)

omit [Fintype I] in
def pin (j w : I) := (Tree.mk j w l r).mat

theorem raw_apply (i : I) (f : I → Bit) :
    (raw l r *ᵥ f) i = f (l i) + f (r i) := by
  change (mark _ + mark _) ⬝ᵥ f = _
  rw [add_dotProduct]
  simp [mark]

theorem pin_apply (j w i : I) (f : I → Bit) :
    (pin l r j w *ᵥ f) i = if i = j then f w else f (l i) + f (r i) := by
  change (Tree.mk j w l r).mat i ⬝ᵥ f = _
  by_cases h : i = j
  · subst i; rw [Tree.root_row]; simp [mark]
  rw [Tree.row h,if_neg h,add_dotProduct]
  simp [mark]

def Linked : Prop := ∀ f : I → Bit, (∀ i, f (l i) = f (r i)) → ∀ u v, f u = f v

theorem linked (j w : I) (det : (pin l r j w).det ≠ 0) : Linked l r := by
  intro f h x y
  let g := fun _ : I => f w
  have eq : pin l r j w *ᵥ f = pin l r j w *ᵥ g := by
    funext i; simp [pin_apply,h,g]
  have e := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)) eq
  rw [e]

theorem cycle (u : I) : ∃ c : I → Bit, c ᵥ* raw l r = 0 ∧ ∃ i, c i ≠ 0 := by
  have n : ¬ IsUnit (raw l r) := by
    intro h
    have e : raw l r *ᵥ (1 : I → Bit) = raw l r *ᵥ (0 : I → Bit) := by
      funext i; simp [raw_apply]
    have := congrFun (Matrix.mulVec_injective_of_isUnit h e) u
    simp at this
  have h := mt Matrix.vecMul_injective_iff_isUnit.mp n
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,hxy,ne⟩ := h
  refine ⟨x+y,?_,?_⟩
  · rw [Matrix.add_vecMul,hxy]
    funext i; simp
  by_contra! h
  exact ne (funext fun i => cancel.mp (h i))

theorem pin_det (h : Linked l r) (c : I → Bit) (cy : c ᵥ* raw l r = 0)
    (j w : I) (nz : c j ≠ 0) : (pin l r j w).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v e
  have zf (f : I → Bit) (hf : pin l r j w *ᵥ f = 0) : f = 0 := by
    have hw : f w = 0 := by simpa [pin_apply] using congrFun hf j
    have eq (i : I) (ne : i ≠ j) : (raw l r *ᵥ f) i = 0 := by
      simpa [pin_apply,ne,raw_apply] using congrFun hf i
    have all : c ⬝ᵥ (raw l r *ᵥ f) = 0 := by rw [Matrix.dotProduct_mulVec,cy,zero_dotProduct]
    unfold dotProduct at all
    rw [sum_eq_single j] at all
    · have e := (mul_eq_zero.mp all).resolve_left nz
      have m (i : I) : f (l i) = f (r i) := by
        apply cancel.mp
        rw [← raw_apply]
        exact if hi : i = j then hi.symm ▸ e else eq i hi
      exact funext fun i => (h f m i w).trans hw
    · intro i _ ne
      rw [eq i ne,mul_zero]
    · simp
  apply sub_eq_zero.mp
  apply zf
  rw [Matrix.mulVec_sub,e,sub_self]

theorem pin_sum (j w v : I) (touch : mark (l j) + mark (r j) = mark w + mark v) :
    (1 : I → Bit) ᵥ* pin l r j w = (1 : I → Bit) ᵥ* raw l r + mark v := by
  have eq : pin l r j w = raw l r + Matrix.of (fun i z => (mark j i) * (mark v z)) := by
    ext i z
    by_cases h : i = j
    · subst i
      change (Tree.mk j w l r).mat j z = (mark (l j) + mark (r j)) z + mark j j * mark v z
      rw [Tree.root_row,touch,Pi.add_apply,add_assoc]
      simp [mark]
    · change (Tree.mk j w l r).mat i z = (mark (l i) + mark (r i)) z + mark j i * mark v z
      rw [Tree.row h]
      simp [mark,h]
  rw [eq,Matrix.vecMul_add]
  congr 1
  funext i
  simp [Matrix.vecMul,dotProduct,mark,Pi.single_apply]

end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow
open Finset
open scoped Classical Matrix
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

def nonzero (w : I → Bit) := univ.filter (fun i => w i ≠ 0)

omit [DecidableEq I] in
theorem at_least_two (w : I → Bit) (h : ∑ i, w i = 0) {i : I} (n : w i ≠ 0) :
    2 ≤ (nonzero w).card := by
  by_contra! hle
  have pos := card_pos.mpr (show (nonzero w).Nonempty from ⟨i,by simp [nonzero,n]⟩)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (nonzero w).card = 1 by omega)
  have he : i = j := by simpa [hj] using (show i ∈ nonzero w by simp [nonzero,n])
  subst j
  rw [sum_eq_single i] at h
  · exact n h
  · intro j _ ne
    by_contra h
    have := show j ∈ nonzero w by simp [nonzero,h]
    simp [hj,ne] at this
  · simp

theorem uncross (f c : I → Bit) (few : (nonzero f).card ≤ 3)
    (test : ∑ i, c i * f i = 0) (even : ∑ i, f i = 0)
    (touch : ∃ i, c i ≠ 0 ∧ f i ≠ 0) (j : I) (nj : f j ≠ 0) : c j ≠ 0 := by
  intro z
  let v (k : I) := c k * f k
  let w (k : I) := f k + v k
  obtain ⟨i,ci,fi⟩ := touch
  have a := at_least_two v test (mul_ne_zero ci fi)
  have b := at_least_two w (by unfold w; rw [sum_add_distrib,even,zero_add]; exact test)
    (i := j) (by simpa [w,v,z] using nj)
  have D : Disjoint (nonzero v) (nonzero w) := by
    apply disjoint_left.mpr
    intro k hv hw
    have ck := one ((mul_ne_zero_iff.mp (mem_filter.mp hv).2).1)
    simp [nonzero,w,v,ck] at hw
  have sub : nonzero v ∪ nonzero w ⊆ nonzero f := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e
    simp [nonzero,w,v,e] at hk
  have := card_le_card sub
  rw [card_union_of_disjoint D] at this
  omega

variable {l r : I → I}

omit [Fintype I] in
theorem touch (ne : ∀ i, l i ≠ r i) (i x : I) : raw l r i x ≠ 0 ↔ l i = x ∨ r i = x := by
  change mark (l i) x + mark (r i) x ≠ 0 ↔ _
  by_cases e : l i = x
  · subst x; simp [mark,ne i]
  by_cases g : r i = x
  · subst x; simp [mark,(ne i).symm]
  simp [mark,e,g,Ne.symm e,Ne.symm g]

def Thin (l r : I → I) : Prop := ∀ x, (nonzero (fun i => raw l r i x)).card ≤ 3

theorem touch_defect (ne : ∀ i, l i ≠ r i) (few : Thin l r) (h : Linked l r)
    (c : I → Bit) (cy : c ᵥ* raw l r = 0) (nz : ∃ i, c i ≠ 0)
    {x : I} (defect : ((1 : I → Bit) ᵥ* raw l r) x ≠ 0) :
    ∃ v i, c i ≠ 0 ∧ raw l r i v ≠ 0 ∧ ((1 : I → Bit) ᵥ* raw l r) v ≠ 0 := by
  let U (v : I) := ∃ i, c i ≠ 0 ∧ raw l r i v ≠ 0
  by_cases cut : ∃ v, U v ∧ ((1 : I → Bit) ᵥ* raw l r) v ≠ 0
  · obtain ⟨v,⟨i,ni,vi⟩,d⟩ := cut
    exact ⟨v,i,ni,vi,d⟩
  have none : ¬U x := fun hx => cut ⟨x,hx,defect⟩
  have all (v) (hv : U v) (j) (hj : raw l r j v ≠ 0) : c j ≠ 0 := by
    have eq : ((1 : I → Bit) ᵥ* raw l r) v = 0 := by_contra fun m => cut ⟨v,hv,m⟩
    apply uncross _ c (few v) _ _ hv j hj
    · exact congrFun cy v
    · simpa only [Matrix.vecMul_apply_eq_sum, Pi.one_apply, one_mul] using eq
  have iff (j) : U (l j) ↔ U (r j) := by
    have a := (touch ne j (l j)).mpr (.inl rfl)
    have b := (touch ne j (r j)).mpr (.inr rfl)
    exact ⟨fun u => ⟨j,all _ u j a,b⟩,fun v => ⟨j,all _ v j b,a⟩⟩
  let f := fun v => if U v then (1:Bit) else 0
  obtain ⟨j,nj⟩ := nz
  have member : U (l j) := ⟨j,nj,(touch ne j _).mpr (.inl rfl)⟩
  have q := h f (fun i => if_congr (iff i) rfl rfl) x (l j)
  simp [f,member,none] at q

end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow
open Finset Sum
open scoped Classical Matrix
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

theorem cut_path {l r : I → I}
    {Γ : SimpleGraph (I ⊕ I)} (join : ∀ i, Γ.Adj (inl (l i)) (inr i) ∧ Γ.Adj (inl (r i)) (inr i))
    (ne : ∀ i, l i ≠ r i) (few : Thin l r) (h : Linked l r)
    (x z : I) (d : (1 : I → Bit) ᵥ* raw l r = mark x + mark z) :
    ∃ (u v : I ⊕ I) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨c,cy,nz⟩ := cycle l r x
  have mark_twice (i : I) : mark i + mark i = 0 := by funext j; exact twice _
  have choose : ∃ v j w t, c j ≠ 0 ∧ (l j = w ∧ r j = v ∨ r j = w ∧ l j = v) ∧
      (mark x + mark z) + mark v = mark t := by
    by_cases e : x = z
    · obtain ⟨j,hj⟩ := nz
      exact ⟨r j,j,l j,r j,hj,.inl ⟨rfl,rfl⟩,by rw [e,mark_twice,zero_add]⟩
    have nonzero : ((1 : I → Bit) ᵥ* raw l r) x ≠ 0 := by rw [d]; simp [mark,e]
    obtain ⟨v,j,nj,tv,dv⟩ := touch_defect ne few h c cy nz nonzero
    rw [d] at dv
    have q : ∃ t, mark x + mark z + mark v = mark t := by
      by_cases a : v = x
      · exact ⟨z,by rw [a,add_comm (mark x),add_assoc,mark_twice,add_zero]⟩
      by_cases b : v = z
      · exact ⟨x,by rw [b,add_assoc,mark_twice,add_zero]⟩
      simp [mark,a,b] at dv
    obtain ⟨t,ht⟩ := q
    rcases (touch ne _ _).mp tv with E|E
    · exact ⟨v,j,r j,t,nj,.inr ⟨rfl,E⟩,ht⟩
    · exact ⟨v,j,l j,t,nj,.inl ⟨rfl,E⟩,ht⟩
  obtain ⟨v,j,w,t,nj,pair,ht⟩ := choose
  apply Tree.path (P := ⟨j,w,l,r⟩) (x := t) _ _ (pin_det l r h c cy j w nj)
  · change (1 : I → Bit) ᵥ* pin l r j w = mark t
    have eq : mark (l j) + mark (r j) = mark w + mark v := by
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [add_comm]
    rw [pin_sum l r j w v eq,d,ht]
  · rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (join j).1
    · exact (join j).2
  · exact fun i _ => join i

/-- Two marked choices suffice. Closing the tree through the extra vertex
leaves at most two odd vertices, and an edge of the cycle can be cut. -/
theorem parity_path {Γ : SimpleGraph (I ⊕ I)} (u : I) (N : I → Three → I)
    (inj : ∀ i, Function.Injective (N i))
    (join : ∀ i k, Γ.Adj (inl (N i k)) (inr i))
    (few : ∀ v, (univ.filter fun i => ∃ k, N i k = v).card ≤ 3)
    (b c : I) (j k : Three) (q : I → Bit)
    (odd : let d := rows u (N u 0) N
           evaluate d (pairWeight d b c j k) (univ.erase (N u 1)) q ≠ 0) :
    ∃ (x y : I ⊕ I) (p : Γ.Walk x y), p.IsHamiltonian := by
  let a := N u 0
  let y := N u 1
  obtain ⟨σ,x,z,det,eq⟩ := sample_two u a y N b c j k q odd
  let L : States I := Function.update σ u 0
  let l i := N i (L i)
  let r i := N i (L i + 1)
  have different (i) : l i ≠ r i := (inj i).ne ((show ∀ m : Three, m ≠ m+1 by decide) _)
  have thin : Thin l r := by
    intro w
    apply le_trans _ (few w)
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (touch different i w).mp (mem_filter.mp hi).2 with e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
  have A : pin l r u a = test (rows u a N) σ := by
    ext i v
    by_cases h : i = u
    · subst i; simp [pin,Tree.mat,test,rows]
    simp [pin,Tree.mat,test,rows,h,l,r,L]
  refine cut_path (l := l) (r := r) (fun i => ⟨join i _,join i _⟩) different thin
    (linked l r u a (by rwa [A])) x z ?_
  have step : mark (l u) + mark (r u) = mark a + mark y := by
    simp [a,y,l,r,L]
  have e := pin_sum l r u a y step
  rw [A,← mat_eq,output,eq] at e
  apply add_right_cancel (b := mark y)
  rw [← e,add_assoc,add_comm (mark x + mark z)]


end
end Gillibert.Rainbow
end

section
namespace Gillibert.Rainbow
open OMA.S_gillibert_ggraph_lovasz Sum Finset
open scoped Classical
noncomputable section
variable {G : Type} [Group G] {S : Set G} (s t : S)
variable (e : Cycles (t:G) ≃ Cycles (s:G))

def vertices (ne : s ≠ t) (all : ∀ a : S, a = s ∨ a = t) :
    (Cycles (t:G) ⊕ Cycles (t:G)) ≃ Vertex G S :=
  Equiv.ofBijective (Sum.elim (fun v => (⟨s,e v⟩ : Vertex G S)) (fun v => (⟨t,v⟩ : Vertex G S)))
    (by
      constructor
      · rintro (a|a) (b|b) h
        · exact congrArg inl (e.injective
            (sigma_mk_injective (β := fun u : S => Cycles (u : G)) h))
        · exact (ne (congrArg Sigma.fst h)).elim
        · exact (ne (congrArg Sigma.fst h).symm).elim
        · exact congrArg inr (sigma_mk_injective (β := fun u : S => Cycles (u : G)) h)
      · rintro ⟨a,c⟩
        rcases all a with h|h
        · subst a
          exact ⟨inl (e.symm c), congrArg (Sigma.mk (β := fun u : S => Cycles (u:G)) s)
            (e.apply_symm_apply c)⟩
        · subst a; exact ⟨inr c,rfl⟩)

def nb (i : Cycles (t:G)) (k : Three) : Cycles (t:G) :=
  e.symm (Quotient.mk _ ((t:G)^k.val * i.out))

theorem join (ne : s ≠ t) (i : Cycles (t:G)) (k : Three) :
    (gGraph G S).Adj ⟨s,e (nb s t e i k)⟩ ⟨t,i⟩ := by
  rw [nb,Equiv.apply_symm_apply]
  refine ⟨ne,_,rfl,?_⟩
  have E : (Quotient.mk _ i.out : Cycles (t:G)) =
      Quotient.mk _ ((t:G)^k.val * i.out) := by
    rw [Quotient.eq,QuotientGroup.rightRel_apply,mul_inv_cancel_right]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  exact E.symm.trans i.out_eq

theorem distinct (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥)
    (ht : orderOf (t:G) = 3) (i : Cycles (t:G)) : Function.Injective (nb s t e i) := by
  intro j k h
  have E := e.symm.injective h
  rw [Quotient.eq,QuotientGroup.rightRel_apply,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at E
  have h' : (t:G)^k.val * ((t:G)^j.val)⁻¹ ∈ Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) :=
    ⟨E,Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))⟩
  rw [disj,Subgroup.mem_bot,mul_inv_eq_one,pow_inj_mod,ht,
    Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] at h'
  exact Fin.ext h'.symm

theorem degree [Fintype (Cycles (t:G))] (ne : s ≠ t) (hs : orderOf (s:G) = 3)
    (v : Cycles (t:G)) :
    (univ.filter fun i => ∃ k, nb s t e i k = v).card ≤ 3 := by
  let f (z : Subgroup.zpowers (s:G)) := (Quotient.mk _ (z.val * (e v).out) : Cycles (t:G))
  have card : Nat.card (Subgroup.zpowers (s:G)) = 3 := (Nat.card_zpowers _).trans hs
  have : Finite (Subgroup.zpowers (s:G)) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (Subgroup.zpowers (s:G))
  apply le_trans (b := (univ.image f).card) _ (card_image_le.trans (by
    rw [card_univ,← Nat.card_eq_fintype_card,card]))
  apply card_le_card
  intro i hi
  obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
  have J := join s t e ne i k
  rw [hk] at J
  obtain ⟨z,a,b⟩ := J.2
  have E : (Quotient.mk _ (e v).out : Cycles (s:G)) = Quotient.mk _ z :=
    (e v).out_eq.trans a.symm
  rw [Quotient.eq, QuotientGroup.rightRel_apply] at E
  refine mem_image.mpr ⟨⟨_,E⟩,mem_univ _,?_⟩
  change Quotient.mk _ (z * (e v).out⁻¹ * (e v).out) = i
  rw [inv_mul_cancel_right]
  exact b

theorem path_of_parity [Fintype (Cycles (t:G))]
    (ne : s ≠ t) (all : ∀ a : S, a = s ∨ a = t)
    (disj : Subgroup.zpowers (s:G) ⊓ Subgroup.zpowers (t:G) = ⊥)
    (hs : orderOf (s:G) = 3) (ht : orderOf (t:G) = 3)
    (u b c : Cycles (t:G)) (j k : Three) (q : Cycles (t:G) → Bit)
    (odd : let d := rows u (nb s t e u 0) (nb s t e)
           evaluate d (pairWeight d b c j k) (univ.erase (nb s t e u 1)) q ≠ 0) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  let F := vertices s t e ne all
  let Γ := (gGraph G S).comap F
  let iso : Γ ≃g gGraph G S := ⟨F,Iff.rfl⟩
  obtain ⟨x,y,p,hp⟩ := parity_path (Γ := Γ) u (nb s t e) (distinct s t e disj ht)
    (join s t e ne) (degree s t e ne hs) b c j k q odd
  exact ⟨iso x,iso y,p.map iso.toHom,hp.map iso.toHom iso.bijective⟩


end
end Gillibert.Rainbow
end

section
open Gillibert

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro G grp fin S _ _ s t ne pair disj hs ht h
  obtain ⟨ft,e,u,b,c,j,k,q,odd⟩ := h
  exact Rainbow.path_of_parity s t e ne pair disj hs ht u b c j k q odd
end
