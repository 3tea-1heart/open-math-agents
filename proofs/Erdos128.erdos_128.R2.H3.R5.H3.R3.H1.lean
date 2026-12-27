import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Option

-- Credit: @gaogentleman-beep
-- Erdős 128 (https://www.erdosproblems.com/128), structural threshold in
-- @damred's reduction https://github.com/lefttosolve2/open-math-agents/pull/384092
-- Choose independent columns anchored at the common neighbor. One extra
-- row can be adjoined without changing interpolation. Density > 3/4 then
-- forces a Boolean affine function on the sampled rows to be a literal
-- or a constant. The extension to the extra row realizes the outer labels.


namespace NeighbourCube
open Finset Matrix SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V]
variable {J : SimpleGraph V} [DecidableRel J.Adj] {k d : ℕ} {v : V} {t : Fin k → V} {u : Fin d → V}

noncomputable abbrev negs (J : SimpleGraph V) [DecidableRel J.Adj] : ℕ :=
  {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard

noncomputable def hit (J : SimpleGraph V) [DecidableRel J.Adj] (x y : V) : ℝ :=
  (J.adjMatrix ℝ) x y

noncomputable def lin (J : SimpleGraph V) [DecidableRel J.Adj] (v : V) (t : Fin k → V)
    (x : V) (c : ℝ) (a : Fin k → ℝ) : ℝ :=
  c * hit J x v + ∑ i, a i * hit J x (t i)

def FreeRows (J : SimpleGraph V) [DecidableRel J.Adj] (r : I → V) (v : V) (t : Fin k → V) : Prop :=
  ∀ (c : ℝ) (a : Fin k → ℝ), (∀ j, lin J v t (r j) c a = 0) → c = 0 ∧ ∀ i, a i = 0

def offRows (J : SimpleGraph V) (u : Fin d → V) (z : V) : Prop :=
  ∀ i, ¬ J.Adj z (u i)

def bits (J : SimpleGraph V) [DecidableRel J.Adj] (t : Fin k → V) (x : V) (i : Fin k) : Bool :=
  decide (J.Adj x (t i))

def valB (b : Bool) : ℝ := if b then 1 else 0
noncomputable def af (c : ℝ) (a : Fin k → ℝ) (b : Fin k → Bool) : ℝ :=
  c + ∑ i, a i * valB (b i)
def DenseRows (b : Fin d → Fin k → Bool) : Prop := Function.Injective b ∧ 3 * 2^k < 4 * d
def flipBit (i : Fin k) (b : Fin k → Bool) (j : Fin k) : Bool :=
  if j = i then !(b j) else b j
abbrev Mark (k : ℕ) := Option (Fin k × Bool) ⊕ (Fin k → Bool)
def allowed {k : ℕ} (f g : Mark k) : Prop :=
  match f, g with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i=j ∧ a≠b
  | .inr w, .inl (some (i,a)) => w i=a
  | .inl (some (i,a)), .inr w => a=w i
  | _, _ => False
def Realizes (J : SimpleGraph V) [DecidableRel J.Adj] (u : Fin d → V) (t : Fin k → V)
    (y : V) (m : Mark k) : Prop :=
  match m with
  | .inl none => ∀ j, J.Adj (u j) y
  | .inl (some (i,b)) =>
    (∀ j, J.Adj (u j) y ↔ bits J t (u j) i = b) ∧
    ∀ x, offRows J u x → J.Adj x y → bits J t x i = b
  | .inr w => offRows J u y ∧ w = bits J t y ∧ ∀ x, offRows J u x → ¬ J.Adj x y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H1.lean
-- Credit: @damred (ErdosIsotropicCross.lower, adapted to use the ancestor countMatrix).
private lemma lower(A:Matrix V V ℝ)(h:A.IsHermitian)(X Y:Matrix V (Fin k) ℝ)
 (xx:Xᵀ*A*X=0)(xy:Xᵀ*A*Y=1):k≤{i|h.eigenvalues i<0}.ncard:=by
 have sy:Aᵀ=A:=by rw[←conjTranspose_eq_transpose_of_trivial,h.eq]
 have yx:Yᵀ*A*X=1:=by
  calc
   _=(Xᵀ*A*Y)ᵀ:=by simp only[Matrix.transpose_mul,Matrix.transpose_transpose,sy,Matrix.mul_assoc]
   _=_:=by rw[xy,Matrix.transpose_one]
 let L:=Yᵀ*A*Y+1
 have sl:Lᵀ=L:=by simp only[L,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,sy,Matrix.transpose_transpose,Matrix.mul_assoc]
 have e1:(X*L)ᵀ*A*Y=L:=by
  calc
   _=Lᵀ*(Xᵀ*A*Y):=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   _=_:=by rw[xy,Matrix.mul_one,sl]
 have e2:Yᵀ*A*(X*L)=L:=by rw[←Matrix.mul_assoc,yx,Matrix.one_mul]
 have e3:(X*L)ᵀ*A*(X*L)=0:=by
  calc
   _=Lᵀ*(Xᵀ*A*X)*L:=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   _=_:=by rw[xx,Matrix.mul_zero,Matrix.zero_mul]
 let W:=Y+Y-X*L
 have gram:Wᵀ*A*W= -(1+1+1+1):=by
  simp only[W,Matrix.transpose_sub,Matrix.transpose_add,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,e1,e2,e3]
  dsimp only[L]
  abel
 apply OMA.R_Erdos128_erdos_128_R2_H3_R5.countMatrix A h W
 intro x nz;rw[gram]
 have sq:0<x ⬝ᵥ x:=by
  obtain ⟨i,hi⟩:∃i,x i≠0:=by by_contra! h;exact nz (funext h)
  exact sum_pos' (fun j _=>mul_self_nonneg (x j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
 simp only[Matrix.neg_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_neg,dotProduct_add]
 linarith only[sq]

omit [Fintype V] [DecidableEq V] in
private lemma oneHit {x y : V} : hit J x y = 1 ↔ J.Adj x y := by
  by_cases h : J.Adj x y <;> simp [hit, SimpleGraph.adjMatrix_apply, h]

omit [Fintype V] [DecidableEq V] in
private lemma zeroHit {x y : V} : hit J x y = 0 ↔ ¬ J.Adj x y := by
  by_cases h : J.Adj x y <;> simp [hit, SimpleGraph.adjMatrix_apply, h]

omit [Fintype V] [DecidableEq V] in
private lemma isBit (J : SimpleGraph V) [DecidableRel J.Adj] (x y : V) : hit J x y = 0 ∨ hit J x y = 1 := by
  by_cases h : J.Adj x y
  · exact Or.inr (oneHit.mpr h)
  · exact Or.inl (zeroHit.mpr h)

omit [Fintype V] [DecidableEq V] in
private lemma bit_hit (J : SimpleGraph V) [DecidableRel J.Adj] (t : Fin k → V) (x : V) (i : Fin k) :
    hit J x (t i) = valB (bits J t x i) := by
  by_cases h : J.Adj x (t i) <;> simp [hit, SimpleGraph.adjMatrix_apply, bits, valB, h]

-- Adapted from ErdosCenters.independentNeighborhood in
-- proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H1.lean.
omit [Fintype V] [DecidableRel J.Adj] in
private lemma noTri {x y z : V} (ht : J.CliqueFree 3) (hxy : J.Adj x y)
    (hx : J.Adj z x) (hy : J.Adj z y) : False := by
  exact ht {z, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)

private lemma pick_pair {I W : Type} (A : Matrix V V ℝ) (r : I → V) (s : W → V) :
    (1 : Matrix V V ℝ).submatrix r (Equiv.refl V) * A *
      (1 : Matrix V V ℝ).submatrix (Equiv.refl V) s =
      A.submatrix r s := by
  rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]; rfl

private lemma rank_bound {I W : Type} [Fintype I] [Fintype W] [DecidableEq W]
    (r : I → V) (s : W → V) (hi : ∀ i j, ¬ J.Adj (r i) (r j))
    (hinj : ∀ a : W → ℝ, (∀ j, (∑ l, a l * hit J (r j) (s l)) = 0) → ∀ l, a l = 0) :
    Fintype.card W ≤ negs J := by
  classical
  let A := J.adjMatrix ℝ
  let M := A.submatrix r s
  have hk : LinearMap.ker M.mulVecLin = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro a ha
    funext l
    refine hinj a ?_ l
    intro j
    have hj := congrFun ha j
    change (fun l => M j l) ⬝ᵥ a = (0 : ℝ) at hj
    rw [dotProduct_comm] at hj
    exact hj
  obtain ⟨g, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective hk
  let L : Matrix W I ℝ := LinearMap.toMatrix' g
  have hL : L * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    rw [show Matrix.toLin' L = g from Matrix.toLin'_toMatrix' g]
    exact hg
  let R : Matrix I V ℝ := (1 : Matrix V V ℝ).submatrix r (Equiv.refl V)
  let Y : Matrix V W ℝ := (1 : Matrix V V ℝ).submatrix (Equiv.refl V) s
  have hr : R * A * Rᵀ = 0 := by
    have h : Rᵀ = (1 : Matrix V V ℝ).submatrix (Equiv.refl V) r := by
      unfold R
      rw [Matrix.transpose_submatrix, Matrix.transpose_one]
    rw [h]
    have h' : R * A * (1 : Matrix V V ℝ).submatrix (Equiv.refl V) r = A.submatrix r r :=
      pick_pair A r r
    rw [h']
    ext i j
    exact (zeroHit (J := J)).mpr (hi i j)
  have hs : R * A * Y = M := pick_pair A r s
  let X : Matrix V W ℝ := (L * R)ᵀ
  have xx : Xᵀ * A * X = 0 := by
    unfold X
    rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.mul_assoc L R A,
      Matrix.mul_assoc L (R * A) _, ← Matrix.mul_assoc (R * A) Rᵀ Lᵀ, hr, Matrix.zero_mul,
      Matrix.mul_zero]
  have xy : Xᵀ * A * Y = 1 := by
    unfold X
    rw [Matrix.transpose_transpose, Matrix.mul_assoc L R A, Matrix.mul_assoc L (R * A) Y, hs, hL]
  let e := (Fintype.equivFin W).symm
  let iV := Equiv.refl V
  have pair (Z : Matrix V W ℝ) :
      (X.submatrix iV e)ᵀ * A * Z.submatrix iV e = (Xᵀ * A * Z).submatrix e e := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul (Xᵀ * A) Z e iV e iV.bijective,
      Matrix.submatrix_mul Xᵀ A e iV iV iV.bijective]; rfl
  refine lower A (J.isHermitian_adjMatrix ℝ) (X.submatrix iV e) (Y.submatrix iV e) ?_ ?_
  · rw [pair X, xx]; rfl
  · rw [pair Y, xy, Matrix.submatrix_one e e.injective]

private lemma bound_free {I : Type} [Fintype I] {r : I → V}
    (hi : ∀ i j, ¬ J.Adj (r i) (r j)) (h : FreeRows J r v t) : k + 1 ≤ negs J := by
  let s : Option (Fin k) → V
    | none => v
    | some i => t i
  have hb : Fintype.card (Option (Fin k)) ≤ negs J := by
    apply rank_bound r s hi
    intro a ha
    have hz := h (a none) (fun i => a (some i)) (by
      intro j
      have hj := ha j
      rw [Fintype.sum_option] at hj
      exact hj)
    rintro (_ | i)
    · exact hz.1
    · exact hz.2 i
  simpa only [Fintype.card_option, Fintype.card_fin] using hb

-- The new column is first. A nonzero coefficient there would give
-- a representation of that column using the old ones.
omit [Fintype V] [DecidableEq V] in
private lemma free_extend {r : I → V} (h : FreeRows J r v t) (y : V)
    (hn : ¬ ∃ (c : ℝ) (a : Fin k → ℝ), ∀ j, hit J (r j) y = lin J v t (r j) c a) :
    FreeRows J r v (Fin.cons y t : Fin (k+1) → V) := by
  intro c a he
  let b : Fin k → ℝ := fun i => a i.succ
  have hs (j : I) : a 0 * hit J (r j) y + lin J v t (r j) c b = 0 := by
    have hj := he j
    rw [lin, Fin.sum_univ_succ] at hj
    simp only [Fin.cons_zero, Fin.cons_succ] at hj
    rw [add_left_comm] at hj
    exact hj
  by_cases h0 : a 0 = 0
  · obtain ⟨hc, hb⟩ := h c b (fun j => by simpa only [h0, zero_mul, zero_add] using hs j)
    exact ⟨hc, fun i => Fin.cases (motive := fun l => a l = 0) h0 hb i⟩
  · exfalso
    refine hn ⟨-(a 0)⁻¹ * c, fun i => -(a 0)⁻¹ * b i, ?_⟩
    intro j
    symm
    calc
      lin J v t (r j) (-(a 0)⁻¹ * c) (fun i => -(a 0)⁻¹ * b i) =
          -(a 0)⁻¹ * lin J v t (r j) c b := by
        simp only [lin, mul_add, Finset.mul_sum, mul_assoc]
      _ = hit J (r j) y := by
        rw [eq_neg_of_add_eq_zero_right (hs j), neg_mul_neg, inv_mul_cancel_left₀ h0]

omit [Fintype V] [DecidableEq V] in
private lemma unique_lin {r : I → V} (h : FreeRows J r v t) {c c' : ℝ} {a a' : Fin k → ℝ}
    (e : ∀ j, lin J v t (r j) c a = lin J v t (r j) c' a') : c = c' ∧ a = a' := by
  have hz (j : I) : lin J v t (r j) (c - c') (fun i => a i - a' i) = 0 := by
    simp only [lin, sub_mul, Finset.sum_sub_distrib]
    rw [sub_add_sub_comm]
    exact sub_eq_zero.mpr (e j)
  obtain ⟨hc, ha⟩ := h (c - c') (fun i => a i - a' i) hz
  exact ⟨sub_eq_zero.mp hc, funext (fun i => sub_eq_zero.mp (ha i))⟩

private lemma select_tests (hd : 0 < d) (hcom : ∀ i, J.Adj v (u i))
    (hi : ∀ i j, ¬ J.Adj (u i) (u j)) :
    ∃ (k : ℕ) (t : Fin k → V), FreeRows J u v t ∧ k + 1 ≤ negs J ∧
      ∀ y : V, ∃ (c : ℝ) (a : Fin k → ℝ), ∀ j, hit J (u j) y = lin J v t (u j) c a := by
  classical
  let S := (Finset.range (negs J + 1)).filter fun l =>
    ∃ s : Fin l → V, FreeRows J u v s
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
    refine ⟨fun _ => v, ?_⟩
    intro c a he
    have hv : hit J (u ⟨0, hd⟩) v = 1 := oneHit.mpr (hcom ⟨0, hd⟩).symm
    refine ⟨?_, fun i => Fin.elim0 i⟩
    simpa [lin, hv] using he ⟨0, hd⟩
  let l := S.max' hS
  have hl : l ∈ S := Finset.max'_mem S hS
  obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hl).2
  refine ⟨l, s, hs, bound_free hi hs, ?_⟩
  intro y
  by_contra hn
  have he := free_extend hs y hn
  have hb := bound_free hi he
  have hm : l + 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨_, he⟩⟩
    omega
  exact (Nat.not_succ_le_self l) (Finset.le_max' S (l + 1) hm)

-- Appending a row disjoint from the old rows cannot increase the column rank.
private lemma extrapolate (hi : ∀ i j, ¬ J.Adj (u i) (u j)) (h : FreeRows J u v t)
    (hq : k + 1 = negs J) {y : V} {c : ℝ} {a : Fin k → ℝ}
    (repr : ∀ j, hit J (u j) y = lin J v t (u j) c a) :
    ∀ z, offRows J u z → hit J z y = lin J v t z c a := by
  intro z hz
  let r : Option (Fin d) → V := fun j => j.elim z u
  have hir : ∀ i j, ¬ J.Adj (r i) (r j) := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact fun e => e.ne rfl
      | some j => exact hz j
    | some i =>
      cases j with
      | none => exact fun e => hz i e.symm
      | some j => exact hi i j
  have hr : FreeRows J r v t := by
    intro b w hw
    exact h b w (fun j => hw (some j))
  have repR : ∃ (b : ℝ) (w : Fin k → ℝ), ∀ j, hit J (r j) y = lin J v t (r j) b w := by
    by_contra hn
    have tooMany := bound_free hir (free_extend hr y hn)
    exact Nat.not_succ_le_self (k + 1) (tooMany.trans hq.ge)
  obtain ⟨b, w, hw⟩ := repR
  have same : ∀ j, lin J v t (u j) c a = lin J v t (u j) b w :=
    fun j => (repr j).symm.trans (hw (some j))
  obtain ⟨hc, ha⟩ := unique_lin h same
  rw [hc, ha]
  exact hw none

-- The tests distinguish the rows because they determine every column.
private lemma count_codes (hc : ∀ i, J.Adj v (u i))
    (uniq : ∀ i j, (∀ x, J.Adj (u i) x ↔ J.Adj (u j) x) → i = j)
    (hd : 3 * 2^(negs J) < 8*d) (hk : k+1 ≤ negs J)
    (repr : ∀ y : V, ∃ (c : ℝ) (a : Fin k → ℝ), ∀ j, hit J (u j) y = lin J v t (u j) c a) :
    k+1 = negs J ∧ DenseRows (fun j => bits J t (u j)) := by
  have inj : Function.Injective (fun j => bits J t (u j)) := by
    intro i j hij
    change bits J t (u i) = bits J t (u j) at hij
    apply uniq i j
    intro y
    obtain ⟨c, a, h⟩ := repr y
    have eq : hit J (u i) y = hit J (u j) y := by
      rw [h i, h j]
      unfold lin
      rw [oneHit.mpr (hc i).symm, oneHit.mpr (hc j).symm]
      apply congrArg (fun z : ℝ => c * 1 + z)
      apply Finset.sum_congr rfl
      intro l _
      rw [bit_hit J t (u i) l, bit_hit J t (u j) l, hij]
    rw [← oneHit, ← oneHit, eq]
  have n : d ≤ 2^k := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Fintype.card_le_of_injective _ inj
  have exactRank : k+1 = negs J := by
    apply Nat.le_antisymm hk
    by_contra h
    have hp : (2 : ℕ)^(k+1+1) ≤ 2^(negs J) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ, pow_succ] at hp
    omega
  refine ⟨exactRank, inj, ?_⟩
  rw [← exactRank, pow_succ] at hd
  omega

-- Intersecting with a flipped copy at most doubles the number of missing
-- words. After two such intersections the complement is still not full.
private lemma full_face {b : Fin d → Fin k → Bool} (hd : DenseRows b) (i j : Fin k) :
    ∃ x : Fin k → Bool, x ∈ Set.range b ∧ flipBit i x ∈ Set.range b ∧
      flipBit j x ∈ Set.range b ∧ flipBit i (flipBit j x) ∈ Set.range b := by
  classical
  have inv (r : Fin k) : Function.Involutive (flipBit r) := by
    intro x
    funext l
    by_cases h : l = r <;> simp [flipBit, h]
  have bound (s : Finset (Fin k → Bool)) (r : Fin k) :
      2 * s.card ≤ 2^k + (s ∩ s.image (flipBit r)).card := by
    have tot := card_inter_add_card_union s (s.image (flipBit r))
    rw [card_image_of_injective _ (inv r).injective] at tot
    have ub : (s ∪ s.image (flipBit r)).card ≤ 2^k := by
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        card_le_univ (s ∪ s.image (flipBit r))
    omega
  have pairMem {s : Finset (Fin k → Bool)} {r : Fin k} {x : Fin k → Bool}
      (hx : x ∈ s ∩ s.image (flipBit r)) : x ∈ s ∧ flipBit r x ∈ s := by
    obtain ⟨h, h'⟩ := mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h'
    exact ⟨h, (inv r y).symm ▸ hy⟩
  let S : Finset (Fin k → Bool) := univ.image b
  let A := S ∩ S.image (flipBit i)
  have sz : S.card = d := by
    unfold S
    rw [card_image_of_injective _ hd.1, card_univ, Fintype.card_fin]
  have pos : 0 < (A ∩ A.image (flipBit j)).card := by
    have h₁ : 2 * S.card ≤ 2^k + A.card := bound S i
    have h₂ := bound A j
    have h₃ := hd.2
    omega
  obtain ⟨x, hx⟩ := card_pos.mp pos
  obtain ⟨hx₁, hx₂⟩ := pairMem (s := A) (r := j) hx
  obtain ⟨h₁,h₂⟩ := pairMem (s := S) (r := i) hx₁
  obtain ⟨h₃,h₄⟩ := pairMem (s := S) (r := i) hx₂
  have realize {y : Fin k → Bool} (hy : y ∈ S) : y ∈ Set.range b := by
    obtain ⟨l, _, hl⟩ := mem_image.mp hy
    exact ⟨l, hl⟩
  exact ⟨x, realize h₁, realize h₂, realize h₃, realize h₄⟩

private lemma both_bits {b : Fin d → Fin k → Bool} (hd : DenseRows b) {i j : Fin k} (hne : i ≠ j)
    (s t : Bool) : ∃ l, b l i = s ∧ b l j = t := by
  obtain ⟨x, ⟨l, hl⟩, ⟨li, hi⟩, ⟨lj, hj⟩, ⟨lij, hij⟩⟩ := full_face hd i j
  have opp : ∀ a c : Bool, a ≠ c → (!a) = c := by decide
  by_cases hs : x i = s
  · by_cases ht : x j = t
    · refine ⟨l, ?_⟩
      rw [hl]
      exact ⟨hs, ht⟩
    · refine ⟨lj, ?_⟩
      simp only [hj, flipBit, if_neg hne]
      exact ⟨hs, opp _ _ ht⟩
  · by_cases ht : x j = t
    · refine ⟨li, ?_⟩
      simp only [hi, flipBit, if_neg hne.symm]
      exact ⟨opp _ _ hs, ht⟩
    · refine ⟨lij, ?_⟩
      simp only [hij, flipBit, if_neg hne, if_neg hne.symm]
      exact ⟨opp _ _ hs, opp _ _ ht⟩

private lemma one_bit {b : Fin d → Fin k → Bool} (hd : DenseRows b) (i : Fin k) (s : Bool) :
    ∃ l, b l i = s := by
  obtain ⟨x, ⟨l, hl⟩, ⟨li, hi⟩, _, _⟩ := full_face hd i i
  by_cases hs : x i = s
  · exact ⟨l, by rw [hl, hs]⟩
  · have opp : ∀ a c : Bool, a ≠ c → (!a) = c := by decide
    refine ⟨li, ?_⟩
    simp only [hi, flipBit]
    exact opp _ _ hs

-- Flipping a coordinate changes exactly one summand, independently of the other bits.
private lemma af_flip_diff (c : ℝ) (a : Fin k → ℝ) (i : Fin k) (x : Fin k → Bool) :
    af c a (flipBit i x) - af c a x = a i * (valB (!(x i)) - valB (x i)) := by
  unfold af
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [flipBit, mul_sub]
  · intro j _ hji
    simp [flipBit, hji]
  · simp

private lemma af_flip_nonzero (c : ℝ) (a : Fin k → ℝ) (i : Fin k) (x : Fin k → Bool)
    (hi : a i ≠ 0) : af c a (flipBit i x) - af c a x ≠ 0 := by
  rw [af_flip_diff]
  apply mul_ne_zero hi
  cases h : x i <;> simp [valB]

-- Two parallel Boolean edges with the same nonzero increment have the same start.
private lemma same_start_bit {x y z w : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz : z = 0 ∨ z = 1) (hw : w = 0 ∨ w = 1)
    (hne : y - x ≠ 0) (he : y - x = w - z) : z - x = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num at *

private lemma only_one {b : Fin d → Fin k → Bool} (hd : DenseRows b) {c : ℝ} {a : Fin k → ℝ}
    (hb : ∀ l, af c a (b l) = 0 ∨ af c a (b l) = 1)
    {i j : Fin k} (hi : a i ≠ 0) (hj : a j ≠ 0) : i = j := by
  by_contra hij
  obtain ⟨x, hx, hy, hz, hw⟩ := full_face hd i j
  have bit {z : Fin k → Bool} (hz : z ∈ Set.range b) : af c a z = 0 ∨ af c a z = 1 := by
    obtain ⟨l, rfl⟩ := hz
    exact hb l
  apply af_flip_nonzero c a j x hj
  refine same_start_bit (bit hx) (bit hy) (bit hz) (bit hw) (af_flip_nonzero c a i x hi) ?_
  have unchanged : flipBit j x i = x i := if_neg hij
  rw [af_flip_diff, af_flip_diff, unchanged]

private lemma literal {b : Fin d → Fin k → Bool} (hd : DenseRows b) {c : ℝ} {a : Fin k → ℝ}
    (hb : ∀ l, af c a (b l) = 0 ∨ af c a (b l) = 1) :
    ((c = 0 ∨ c = 1) ∧ ∀ i, a i = 0) ∨
      ∃ i, (∀ j, j ≠ i → a j = 0) ∧ ((c = 0 ∧ a i = 1) ∨ (c = 1 ∧ a i = -1)) := by
  by_cases hz : ∀ i, a i = 0
  · have hdpos : 0 < d := by
      have h := hd.2
      omega
    left
    refine ⟨?_, hz⟩
    simpa [af, hz] using hb ⟨0, hdpos⟩
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  have hrest : ∀ j, j ≠ i → a j = 0 := by
    intro j hji
    by_contra hj
    exact hji (only_one hd hb hj hi)
  refine Or.inr ⟨i, hrest, ?_⟩
  have evalOne (l : Fin d) : af c a (b l) = c + a i * valB (b l i) := by
    unfold af
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    intro j _ hji
    rw [hrest j hji, zero_mul]
  obtain ⟨l₀, h₀⟩ := one_bit hd i false
  obtain ⟨l₁, h₁⟩ := one_bit hd i true
  have hc : c = 0 ∨ c = 1 := by
    simpa [evalOne, h₀, valB] using hb l₀
  have hca : c + a i = 0 ∨ c + a i = 1 := by
    simpa [evalOne, h₁, valB] using hb l₁
  rcases hc with hc | hc
  · left
    refine ⟨hc, ?_⟩
    simpa [hc, hi] using hca
  · right
    refine ⟨hc, ?_⟩
    rcases hca with h | h
    · linarith
    · exact (hi (by linarith)).elim

omit [Fintype V] [DecidableEq V] in
private lemma make_mark (hc : ∀ i, J.Adj v (u i)) (hi : ∀ i j, ¬ J.Adj (u i) (u j))
    (hd : DenseRows (fun j => bits J t (u j))) {y : V} {c : ℝ} {a : Fin k → ℝ}
    (repr : ∀ z, offRows J u z → hit J z y = lin J v t z c a) :
    ∃ m : Mark k, Realizes J u t y m := by
  have hv (j : Fin d) : hit J (u j) v = 1 := oneHit.mpr (hc j).symm
  have hb : ∀ j, af c a (bits J t (u j)) = 0 ∨ af c a (bits J t (u j)) = 1 := by
    intro j
    have hr : hit J (u j) y = af c a (bits J t (u j)) := by
      simpa only [lin, hv j, mul_one, bit_hit, af] using repr (u j) (hi j)
    rw [← hr]
    exact isBit J (u j) y
  rcases literal hd hb with ⟨hc', ha⟩ | ⟨i, ha, hs⟩
  · rcases hc' with hzero | hone
    · have hz (z : V) (h : offRows J u z) : ¬ J.Adj z y := by
        apply zeroHit.mp
        simpa [lin, hzero, ha] using repr z h
      refine ⟨.inr (bits J t y), ?_⟩
      exact ⟨fun j hy => hz (u j) (hi j) hy.symm, rfl, hz⟩
    · refine ⟨.inl none, ?_⟩
      intro j
      apply oneHit.mp
      simpa [lin, hone, ha, hv j] using repr (u j) (hi j)
  · have hsng (z : V) (h : offRows J u z) :
        hit J z y = c * hit J z v + a i * hit J z (t i) := by
      have hsum : (∑ j, a j * hit J z (t j)) = a i * hit J z (t i) := by
        apply Finset.sum_eq_single
        · intro j _ hji
          rw [ha j hji, zero_mul]
        · intro hbad
          exact (hbad (Finset.mem_univ i)).elim
      rw [repr z h, lin, hsum]
    rcases hs with ⟨hzero, hone⟩ | ⟨hone, hneg⟩
    · have hp (z : V) (h : offRows J u z) : hit J z y = hit J z (t i) := by
        simpa only [hzero, hone, zero_mul, one_mul, zero_add] using hsng z h
      refine ⟨.inl (some (i, true)), ?_⟩
      constructor
      · intro j
        rw [← oneHit, hp (u j) (hi j), oneHit]
        simp [bits]
      · intro z h hzy
        have hzt : J.Adj z (t i) := oneHit.mp ((hp z h).symm.trans (oneHit.mpr hzy))
        simp [bits, hzt]
    · have hn (z : V) (h : offRows J u z) : hit J z y = hit J z v - hit J z (t i) := by
        rw [hsng z h, hone, hneg]
        ring
      refine ⟨.inl (some (i, false)), ?_⟩
      constructor
      · intro j
        have he : (1 : ℝ) - hit J (u j) (t i) = 1 ↔ hit J (u j) (t i) = 0 := by
          constructor <;> intro h <;> linarith
        rw [← oneHit, hn (u j) (hi j), hv j, he, zeroHit]
        simp [bits]
      · intro z h hzy
        have he := (hn z h).symm.trans (oneHit.mpr hzy)
        have hzt : ¬ J.Adj z (t i) := by
          intro hzt
          rw [oneHit.mpr hzt] at he
          rcases isBit J z v with h0 | h1 <;> linarith
        simp [bits, hzt]

omit [Fintype V] in
private lemma edge_marks (ht : J.CliqueFree 3) (hd : DenseRows (fun j => bits J t (u j)))
    {x y : V} {m n : Mark k} (hx : Realizes J u t x m) (hy : Realizes J u t y n)
    (hxy : J.Adj x y) : allowed m n := by
  have sep (l : Fin d) (hl : J.Adj (u l) x) (hr : J.Adj (u l) y) : False :=
    noTri ht hxy hl hr
  rcases m with p | w
  · rcases p with _ | ⟨i, a⟩
    · rcases n with q | z
      · rcases q with _ | ⟨j, b⟩
        · have hd' := hd.2
          have hp : 0 < d := by omega
          let l : Fin d := ⟨0, hp⟩
          exact (sep l (hx l) (hy l)).elim
        · obtain ⟨l, hl⟩ := one_bit hd j b
          exact (sep l (hx l) ((hy.1 l).mpr hl)).elim
      · exact True.intro
    · rcases n with q | z
      · rcases q with _ | ⟨j, b⟩
        · obtain ⟨l, hl⟩ := one_bit hd i a
          exact (sep l ((hx.1 l).mpr hl) (hy l)).elim
        · by_cases hij : i = j
          · subst j
            change i = i ∧ a ≠ b
            refine ⟨rfl, ?_⟩
            intro hab
            subst b
            obtain ⟨l, hl⟩ := one_bit hd i a
            exact sep l ((hx.1 l).mpr hl) ((hy.1 l).mpr hl)
          · obtain ⟨l, hi, hj⟩ := both_bits hd hij a b
            exact (sep l ((hx.1 l).mpr hi) ((hy.1 l).mpr hj)).elim
      · exact (hx.2 y hy.1 hxy.symm).symm.trans (congrFun hy.2.1 i).symm
  · rcases n with q | z
    · rcases q with _ | ⟨j, b⟩
      · exact True.intro
      · exact (congrFun hx.2.1 j).trans (hy.2 x hx.1 hxy)
    · exact (hy.2.2 x hx.1 hxy).elim

end NeighbourCube

open NeighbourCube in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R3.H1 := by
  intro V _ _ J _ ht h
  obtain ⟨d, v, u, hd, hc, uniq, big⟩ := h
  have hi : ∀ i j, ¬ J.Adj (u i) (u j) :=
    fun i j e => noTri ht e (hc i) (hc j)
  obtain ⟨k, t, hf, hk, repr⟩ := select_tests hd hc hi
  obtain ⟨he, dense⟩ := count_codes hc uniq big hk repr
  have labels (y : V) : ∃ m : Mark k, Realizes J u t y m := by
    obtain ⟨c, a, r⟩ := repr y
    exact make_mark hc hi dense (extrapolate hi hf he r)
  choose f hf' using labels
  refine ⟨k, he, f, ?_⟩
  intro x y hxy
  have ok := edge_marks ht dense (hf' x) (hf' y) hxy
  exact ok
