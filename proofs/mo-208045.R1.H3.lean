import OMAReductions.R_mo_208045_R1
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace PlusProof
open OMA.S_mo_208045 Finset
noncomputable section

variable {G : Type} [Group G]

lemma gc {S : G → Prop} {K : Subgroup G} (h : ∀ x, S x → x ∈ K) {x} (hx : GenClosure S x) :
    x ∈ K := by
  induction hx with
  | of u => exact h _ u
  | one => exact one_mem _
  | mul _ _ a b => exact mul_mem a b
  | inv _ a => exact inv_mem a

section Chains
variable {X Y M : Type} [AddCommGroup M] {n : ℕ}

def mk (l : List (ℤ × X)) : FreeAb X := Quotient.mk _ l
def unitC (x : X) := mk [(1,x)]

lemma mk_cons (k : ℤ) (x : X) (l : List (ℤ × X)) :
    mk ((k,x)::l) = k • unitC x + mk l := by
  have h := AddMonoidHom.apply_int _ (AddMonoidHom.mk' (fun j => mk [(j,x)]) fun a b =>
    Quotient.sound fun y => by simp [evalChain,ite_add_ite]) k
  exact congrArg (· + mk l) h

lemma hom_ext (f g : FreeAb X →+ M) (h : ∀ x, f (unitC x) = g (unitC x)) (c : FreeAb X) :
    f c = g c := by
  refine Quotient.inductionOn c fun l => show f (mk l) = g (mk l) from ?_
  induction l with
  | nil => exact (map_zero f).trans (map_zero g).symm
  | cons p l ih => rw [mk_cons p.1 p.2]; simp [h,ih]

def extC (f : X → List (ℤ × Y)) : FreeAb X →+ FreeAb Y :=
  AddMonoidHom.mk' (freeAbExtend f) fun x y => by
    refine Quotient.inductionOn₂ x y fun l r =>
      congrArg mk (show listExtend f (l ++ r) = listExtend f l ++ listExtend f r from ?_)
    induction l with
    | nil => rfl
    | cons p l ih => cases p; simp [listExtend,ih]

lemma ext_u (f : X → List (ℤ × Y)) (x : X) : extC f (unitC x) = mk (f x) := by
  change mk (listExtend f [(1,x)]) = _
  simp [listExtend]

def D (n : ℕ) : BarChain G (n+1) →+ BarChain G n := extC (barBoundaryList n)
def F (f : G → G) (n : ℕ) : BarChain G n →+ BarChain G n :=
  extC (fun t => [(1,fun i => f (t i))])

lemma F_u (f : G → G) (n : ℕ) (t : Fin n → G) :
    F f n (unitC t) = unitC (fun i => f (t i)) := ext_u _ _

def getN (t : Fin n → G) (j : ℕ) := if h : j < n then t ⟨j,h⟩ else 1

def face (n j : ℕ) (t : Fin (n+1) → G) (l : Fin n) : G :=
  if l.val+1 < j then getN t l.val
  else if j < l.val+1 then getN t (l.val+1)
  else getN t l.val * getN t (l.val+1)

lemma face_eq (t : Fin (n+1) → G) (i : Fin (n+2)) :
    barFace n i t = face n i.val t := by
  funext l
  unfold barFace face getN
  split_ifs <;> first | rfl | omega | (congr 2 <;> apply Fin.ext <;> dsimp <;> omega)

lemma Du (t : Fin (n+1) → G) :
    D n (unitC t) = ∑ j ∈ range (n+2), signInt j • unitC (face n j t) := by
  rw [D,ext_u]
  suffices ∀ k (h : k ≤ n+2), mk (barBoundaryList.go n t k h) =
      ∑ j ∈ range k, signInt j • unitC (face n j t) from this _ _
  intro k h
  induction k with
  | zero => rfl
  | succ k ih => rw [barBoundaryList.go,mk_cons,ih,face_eq,sum_range_succ,add_comm]
end Chains

lemma H1 (hp : IsPerfect (topSubgroup G)) (x : GroupHomology G 1) : x = 0 := by
  let f := QuotientAddGroup.mk' (D (G := G) 1).range
  let s (a : G) := f (unitC fun _ => a)
  have m (a b : G) : s (a*b) = s a + s b := by
    have t : f (D 1 (unitC ![a,b])) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
    have e : face 1 0 ![a,b] = (fun _ => b) ∧ face 1 1 ![a,b] = (fun _ => a*b) ∧
        face 1 2 ![a,b] = fun _ => a := by
      refine ⟨?_,?_,?_⟩ <;> funext l <;> fin_cases l <;> rfl
    simp [Du,sum_range_succ,signInt,e] at t
    exact sub_eq_zero.mp (by rw [← neg_eq_zero,← t]; abel)
  let φ : G →* Multiplicative (BarChain G 1 ⧸ (D (G := G) 1).range) := .mk' s m
  have z (a : G) : s a = 0 :=
    gc (K := φ.ker) (by rintro _ ⟨b,d,_,_,rfl⟩; simp) (hp a trivial)
  refine Quotient.inductionOn x fun c => Quotient.sound ?_
  obtain ⟨b,h⟩ := (QuotientAddGroup.eq_zero_iff _).mp (hom_ext f 0 (fun t => by
    rw [show t = fun _ => t 0 from funext fun i => congrArg t (Subsingleton.elim _ _)]
    exact z (t 0)) c.val)
  exact ⟨b,h.trans (sub_zero _).symm⟩

abbrev P (G : Type) [Group G] := SubgroupCarrier (perfectRadical G)

lemma perfectP : IsPerfect (topSubgroup (P G)) := by
  intro x _
  let f : P G →* G := ⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩
  let M := derivedSubgroup (topSubgroup (P G))
  let K : Subgroup (P G) := ⟨⟨⟨M.mem,M.mul_mem⟩,M.one_mem⟩,M.inv_mem⟩
  have : x.val ∈ K.map f := by
    refine gc ?_ x.property
    rintro y ⟨A,h,k⟩
    refine gc ?_ (h y k)
    rintro _ ⟨a,b,ha,hb,rfl⟩
    exact ⟨_,GenClosure.of ⟨⟨a,GenClosure.of ⟨A,h,ha⟩⟩,⟨b,GenClosure.of ⟨A,h,hb⟩⟩,
      trivial,trivial,rfl⟩,rfl⟩
  obtain ⟨y,hy,e⟩ := this
  exact (Subtype.ext e : y = x) ▸ hy

section Prism
variable {M : Type} [AddCommGroup M] {n : ℕ}

def C (p a : G) := p*a*p⁻¹

def ins (p : G) (i : ℕ) (t : Fin n → G) (l : Fin (n+1)) :=
  if l.val < i then C p (getN t l.val) else if i < l.val then getN t (l.val-1) else p

lemma gi (p : G) (i : ℕ) (t : Fin n → G) (k : ℕ) (h : k < n+1) : getN (ins p i t) k =
    if k < i then C p (getN t k) else if i < k then getN t (k-1) else p := dif_pos h

lemma gf (t : Fin (n+1) → G) (j k : ℕ) (h : k < n) : getN (face n j t) k =
    if k+1 < j then getN t k else if j < k+1 then getN t (k+1) else getN t k * getN t (k+1) :=
  dif_pos h

lemma faces (p : G) (t : Fin (n+1) → G) (i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) :
    (j ≤ i → i ≤ n → face (n+1) j (ins p (i+1) t) = ins p i (face n j t)) ∧
    (i < j → face (n+1) (j+1) (ins p i t) = ins p i (face n j t)) ∧
    (i ≤ n → face (n+1) (i+1) (ins p i t) = face (n+1) (i+1) (ins p (i+1) t)) ∧
    face (n+1) 0 (ins p 0 t) = t ∧
    face (n+1) (n+2) (ins p (n+1) t) = fun k => C p (t k) := by
  refine ⟨fun _ _ => ?_,fun _ => ?_,fun _ => ?_,?_,?_⟩
  all_goals funext l; have := l.isLt; simp (disch := omega) only [face,ins,gi,gf]
  all_goals repeat' (split <;> try omega)
  all_goals first | rfl | simp (disch := omega) [getN,dif_pos,C,mul_assoc,Nat.sub_add_cancel]

lemma grid (k : ℕ) (A B : ℕ → ℕ → M)
    (l : ∀ i j, i < k → j ≤ i → A (i+1) j = -B i j)
    (r : ∀ i j, i < j → j ≤ k → A i (j+1) = -B i j)
    (d : ∀ i, i < k → A i (i+1) = -A (i+1) (i+1)) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k+2), A i j) +
      (∑ j ∈ range (k+1), ∑ i ∈ range k, B i j) = A 0 0 + A k (k+1) := by
  induction k with
  | zero => simp [sum_range_succ]
  | succ k ih =>
    have h := ih (fun i j hi => l i j (by omega)) (fun i j hi hj => r i j hi (by omega))
      (fun i hi => d i (by omega))
    have e1 : ∑ j ∈ range (k+1), A (k+1) j = -∑ j ∈ range (k+1), B k j :=
      (sum_congr rfl fun j hj => l k j k.lt_succ_self (mem_range_succ_iff.mp hj)).trans
        (sum_neg_distrib _)
    have e2 : ∑ i ∈ range (k+1), A i (k+2) = -∑ i ∈ range (k+1), B i (k+1) :=
      (sum_congr rfl fun i hi => r i _ (mem_range.mp hi) le_rfl).trans (sum_neg_distrib _)
    rw [sum_range_succ,sum_range_succ (fun j => ∑ i ∈ range (k+1), B i j),
      sum_congr rfl (fun i _ => sum_range_succ (A i) (k+2)),sum_add_distrib,
      sum_congr rfl (fun j _ => sum_range_succ (B · j) k),sum_add_distrib,
      sum_range_succ (A (k+1)),sum_range_succ (A (k+1)),e1,e2,eq_sub_of_add_eq h,
      d k k.lt_succ_self]
    abel

lemma sign_next (i : ℕ) : signInt (i+1) = -signInt i := by
  unfold signInt
  split_ifs <;> omega

lemma sign_sq (i : ℕ) : signInt i * signInt i = 1 := by
  unfold signInt
  split <;> rfl

def S (p : G) (n : ℕ) : BarChain G n →+ BarChain G (n+1) :=
  extC (fun t => Quotient.out (∑ i ∈ range (n+1), signInt i • unitC (ins p i t) :))

lemma Su (p : G) (t : Fin n → G) :
    S p n (unitC t) = ∑ i ∈ range (n+1), signInt i • unitC (ins p i t) :=
  (ext_u _ _).trans (Quotient.out_eq _)

lemma prism (p : G) (t : Fin (n+1) → G) :
    D (n+1) (S p (n+1) (unitC t)) + S p n (D n (unitC t)) =
      unitC t - F (C p) (n+1) (unitC t) := by
  let A (i j : ℕ) := (signInt i * signInt j) • unitC (face (n+1) j (ins p i t))
  let B (i j : ℕ) := (signInt j * signInt i) • unitC (ins p i (face n j t))
  simp only [Su,Du,map_sum,map_zsmul,Finset.smul_sum,smul_smul,F_u]
  refine (grid (n+1) A B (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun i hi => ?_)).trans ?_
  · dsimp [A,B]
    rw [(faces p t i j (by omega) (by omega)).1 hj (by omega),sign_next,neg_mul,neg_smul,mul_comm]
  · dsimp [A,B]
    rw [(faces p t i j (by omega) hj).2.1 hi,sign_next,mul_neg,neg_smul,mul_comm]
  · dsimp [A]
    rw [(faces p t i 0 (by omega) (by omega)).2.2.1 (by omega),sign_sq,sign_next,mul_neg,
      sign_sq,neg_smul]
  · have h := (faces p t 0 0 (by omega) (by omega)).2.2.2
    unfold A
    rw [h.1,h.2,sign_sq,sign_next (n+1),mul_neg,sign_sq,neg_smul,one_smul,one_smul,
      sub_eq_add_neg]

lemma actInner (g : G) (p : P G) (h : conjOnPerfectRadical g = C p)
    (x : GroupHomology (P G) n) : (conjHomologyAction G n).act g x = x := by
  refine Quotient.inductionOn x fun c => Quotient.sound ?_
  change IsBarBoundary n (F (conjOnPerfectRadical g) n c.val - c.val)
  rw [h]
  cases n with
  | zero =>
    rw [hom_ext (F (C p) 0) (.id _) (fun t => by
      rw [F_u]; exact congrArg unitC (Subsingleton.elim _ _)),AddMonoidHom.id_apply,sub_self]
    exact ⟨0,rfl⟩
  | succ n =>
    have h := hom_ext ((D (n+1)).comp (S p (n+1)) + (S p n).comp (D n))
      (.id _ - F (C p) (n+1)) (prism p) c.val
    simp [show D n c.val = 0 from c.property] at h
    refine ⟨-S p (n+1) c.val,?_⟩
    change D (n+1) _ = _
    rw [map_neg,h,neg_sub]
end Prism
end
end PlusProof

-- Corollary of the proved root proofs/mo-208045.lean (PR 296367): H3 part (A) is the root's
-- own `actInner` (inner automorphisms act trivially on the radical's bar homology), and
-- part (B) is the root's `H1` (degree-one homology of a perfect group vanishes) applied to the
-- perfect group P(G) = SubgroupCarrier (perfectRadical G) through `perfectP`.
theorem OMA.solution : OMA.R_mo_208045_R1.H3 := by
  refine ⟨fun G _ g p hp hc n x => ?_, fun G _ _ x => PlusProof.H1 PlusProof.perfectP x⟩
  exact PlusProof.actInner g ⟨p,hp⟩ (funext fun a => Subtype.ext (hc _ a.property)) x
