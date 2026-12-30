import OMAStatements.S_mo_311696
import Mathlib

/-!
# 在有限群的自同构塔中构造无限的第一极限层

有限阶段采用 Kristaps John Balodis 的 A finite group with divergent automorphism tower
及其 Lean 形式化 https://github.com/kr1staps237/Automorphism-Towers (cace403)。
这里沿用本地 mo-446759 证明对该构造和位运算验证的改写，并将递推直接用于
本题的 GrpCat 与共轭映射。

起点 G₀ 是四个二面体群、四维二元向量群和一个 32 阶半直积的直积。
四个二面体群的阶分别为 6、10、14、22。它们在第一步产生四个仿射群，
同时每一步都提供四个独立的二元特征。可变因子 A 在下一步变为 F4 A，
即四份中心与全自同构群的半直积。Proof.recurrence 和 Iteration.identify
给出各层的坐标群，其中第 i+1 层含有 GL(dim i, 𝔽₂)。

Limit.meets 证明商中相等的两点沿共轭映射前进后有共同像。同层的两点
必定走过相同步数。由 Limit.persist，无中心子群在每一步上都保持单射，
所以这些一般线性群分别嵌入 omegaStage。固定一列的初等变换已足以在
极限层中构造任意大的有限子集。
-/

-- Cohom
/-! # Binary transvections and crossed maps -/

namespace Tower.Cohom
open Matrix

abbrev F := ZMod 2
abbrev Vec (ι : Type*) := ι → F
abbrev G₂ (ι : Type*) [DecidableEq ι] [Fintype ι] := Matrix.GeneralLinearGroup ι F

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def act (g : G₂ ι) (x : Vec ι) : Vec ι := g.val *ᵥ x

@[simp] theorem act_one (v : Vec ι) : act 1 v = v := by
  simp [act]

theorem act_mul (g h : G₂ ι) (v : Vec ι) : act (g*h) v = act g (act h v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_add (g : G₂ ι) (u v : Vec ι) : act g (u+v) = act g u + act g v :=
  Matrix.mulVec_add _ _ _

theorem act_ext {g h : G₂ ι} (he : ∀ v, act g v = act h v) : g = h := by
  apply Units.ext
  exact Matrix.ext_of_mulVec_single fun i => he (Pi.single i 1)

def tr (i j : ι) (h : i ≠ j) : G₂ ι :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j (1 : F))
    (by rw [Matrix.det_transvection_of_ne i j h]; exact one_ne_zero)

theorem tr_act (i j : ι) (h : i ≠ j) (v : Vec ι) (l : ι) :
    act (tr i j h) v l = v l + if l = i then v j else 0 := by
  change ((Matrix.transvection i j (1 : F)) *ᵥ v) l = _
  simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec, Function.update_apply]

theorem tr_comm {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) :
    tr i j hij * tr k l hkl = tr k l hkl * tr i j hij := by
  apply act_ext
  intro x
  funext m
  simp only [act_mul, tr_act, if_neg hjk, if_neg hli, add_zero]
  ac_rfl

theorem tr_relation {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tr i j hij * tr j k hjk = tr j k hjk * (tr i k hik * tr i j hij) := by
  apply act_ext
  intro x
  funext m
  by_cases h : m = i
  · subst m
    simp [act_mul, tr_act, hij, hik.symm, add_comm, add_left_comm]
  · simp [act_mul, tr_act, h, hik.symm]

private theorem binary (x : F) : x = 0 ∨ x = 1 := by revert x; decide

/-- Over the binary field, elimination only needs the elementary transvections. -/
theorem induction_tr (P : G₂ ι → Prop) (h1 : P 1)
    (ht : ∀ i j h, P (tr i j h)) (hm : ∀ g h, P g → P h → P (g*h)) (g : G₂ ι) : P g := by
  let Q : Matrix ι ι F → Prop := fun m => ∀ x : G₂ ι, x.val = m → P x
  suffices h : Q g.val from h g rfl
  have q1 : Q 1 := by
    intro x hx
    have : x = 1 := Units.ext hx
    exact this.symm ▸ h1
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero Q g.val
    (Matrix.GeneralLinearGroup.det_ne_zero g)
  · intro D hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    have : D = fun _ => 1 := funext fun i => (binary (D i)).resolve_left (hd i (Finset.mem_univ i))
    rw [this, Matrix.diagonal_one]
    exact q1
  · rintro ⟨i,j,h,c⟩
    rw [Matrix.TransvectionStruct.toMatrix_mk]
    rcases binary c with rfl | rfl
    · rw [Matrix.transvection_zero]
      exact q1
    · intro x hx
      have : x = tr i j h := Units.ext hx
      rw [this]
      exact ht i j h
  · intro a b ha hb qa qb x hx
    let y := Matrix.GeneralLinearGroup.mkOfDetNeZero a ha
    let z := Matrix.GeneralLinearGroup.mkOfDetNeZero b hb
    have : x = y*z := Units.ext hx
    rw [this]
    exact hm y z (qa y rfl) (qb z rfl)

theorem fourth (hd : 4 ≤ Fintype.card ι) (i j k : ι) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  have hc : ({i,j,k} : Finset ι).card < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    have h₁ := Finset.card_insert_le i {j,k}
    have h₂ := Finset.card_insert_le j {k}
    rw [Finset.card_singleton] at h₂
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨l, by simpa using hl⟩

def Crossed (q : G₂ ι → Vec ι) : Prop :=
  ∀ g h, q (g*h) = q g + act g (q h)

variable {q : G₂ ι → Vec ι}

theorem Crossed.support (hq : Crossed q) (hd : 4 ≤ Fintype.card ι)
    {i j l : ι} (hij : i ≠ j) (hli : l ≠ i) : q (tr i j hij) l = 0 := by
  obtain ⟨k,hki,hkj,hkl⟩ := fourth hd i j l
  have a := congrFun (congrArg q (tr_comm hij hkl hkj.symm hli)) k
  simp only [hq _ _, Pi.add_apply, tr_act, if_neg hki, add_zero, ite_true] at a
  rw [add_comm (q (tr i j hij) k), ← add_assoc] at a
  exact (add_eq_left.mp a.symm)

theorem Crossed.coeff (hq : Crossed q) (hd : 4 ≤ Fintype.card ι)
    {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) :
    q (tr i k hik) i = q (tr j k hjk) j := by
  by_cases hij : i = j
  · subst j; rfl
  have a := congrFun (congrArg q (tr_relation hij hjk hik)) i
  simp only [hq _ _, Pi.add_apply, tr_act, if_neg hij, ite_true,
    hq.support hd hij hik.symm, hq.support hd hjk hij, add_zero, zero_add] at a
  exact add_left_cancel ((add_comm _ _).trans a.symm)

/-- Every crossed map for the natural representation is a coboundary. -/
theorem Crossed.principal (hq : Crossed q) (hd : 4 ≤ Fintype.card ι) :
    ∃ v : Vec ι, ∀ g : G₂ ι, q g = act g v - v := by
  have ex (j : ι) : ∃ i, i ≠ j := by
    obtain ⟨i, h, _⟩ := fourth hd j j j
    exact ⟨i, h⟩
  choose r hr using ex
  let v : Vec ι := fun j => q (tr (r j) j (hr j)) (r j)
  refine ⟨v, ?_⟩
  have hrule : ∀ g, q g + v = act g v := by
    apply induction_tr
    · have a := hq 1 1
      simp at a
      simp [a]
    · intro i j hij
      funext k
      by_cases hki : k = i
      · subst k
        rw [Pi.add_apply, tr_act, if_pos rfl, hq.coeff hd hij (hr j), add_comm]
      · rw [Pi.add_apply, tr_act, if_neg hki, hq.support hd hij hki, zero_add, add_zero]
    · intro g h hg hh
      rw [hq, act_mul, ← hh, act_add, ← hg, add_right_comm, add_comm]
  exact fun g => eq_sub_iff_add_eq.mpr (hrule g)

/-- Inverse transpose, written so that the dual coordinates use the same indexing type. -/
def twist (g : G₂ ι) : G₂ ι :=
  ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp⟩

@[simp] theorem twist_twist (g : G₂ ι) : twist (twist g) = g := by
  apply Units.ext
  exact Matrix.transpose_transpose g.val

theorem twist_mul (g h : G₂ ι) : twist (g*h) = twist g * twist h := by
  apply Units.ext
  change ((g*h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Every crossed map for the contragredient representation is a coboundary. -/
theorem dual_principal (hd : 4 ≤ Fintype.card ι)
    (hq : ∀ g h, q (g*h) = q g + act (twist g) (q h)) :
    ∃ v : Vec ι, ∀ g : G₂ ι, q g = act (twist g) v - v := by
  have h : Crossed (fun g => q (twist g)) := by
    intro g k
    simp only [twist_mul, hq, twist_twist]
  obtain ⟨v, hv⟩ := h.principal hd
  exact ⟨v, fun g => by simpa only [twist_twist] using hv (twist g)⟩

/-- Every homomorphism to an abelian group is trivial. -/
theorem perfect (hd : 4 ≤ Fintype.card ι) {A : Type*} [CommGroup A]
    (f : G₂ ι →* A) : ∀ g, f g = 1 := by
  apply induction_tr
  · exact map_one f
  · intro i k hik
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    have a := congrArg f (tr_relation hji.symm hjk hik)
    simp only [map_mul] at a
    rw [mul_comm _ (f (tr j k hjk))] at a
    exact mul_eq_right.mp (mul_left_cancel a.symm)
  · intro g h hg hh
    rw [map_mul, hg, hh, mul_one]

/-- Inverse transpose exchanges the row and column of a transvection. -/
theorem twist_tr (i j : ι) (h : i ≠ j) : twist (tr i j h) = tr j i h.symm := by
  have hs : tr i j h * tr i j h = 1 := by
    apply Units.ext
    change Matrix.transvection i j (1 : F) * Matrix.transvection i j 1 = 1
    rw [Matrix.transvection_mul_transvection_same i j h, CharTwo.add_self_eq_zero,
      Matrix.transvection_zero]
  apply Units.ext
  change ((tr i j h)⁻¹).valᵀ = _
  rw [inv_eq_of_mul_eq_one_right hs]
  change (Matrix.transvection i j (1 : F))ᵀ = Matrix.transvection j i 1
  simp [Matrix.transvection]

theorem tr_add (i j : ι) (h : i ≠ j) (x : Vec ι) :
    act (tr i j h) x = x + Pi.single i (x j) := by
  funext l
  rw [tr_act, Pi.add_apply, Pi.single_apply]

theorem coord_sum (x : Vec ι) : x = ∑ i, Pi.single i (x i) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- A nonzero invariant additive subgroup of the natural module is the whole module. -/
theorem simple (hd : 4 ≤ Fintype.card ι) (H : AddSubgroup (Vec ι))
    (hinv : ∀ g x, x ∈ H → act g x ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : ∀ x, x ∈ H := by
  have extract (i j : ι) (hij : i ≠ j) (x : Vec ι) (hx : x ∈ H) (hj : x j = 1) :
      Pi.single i (1 : F) ∈ H := by
    have ha := H.sub_mem (hinv (tr i j hij) x hx) hx
    rwa [tr_add, add_sub_cancel_left, hj] at ha
  obtain ⟨x,hx,hne⟩ := hnz
  have : ∃ j, x j = 1 := by
    by_contra! h
    exact hne (funext fun j => (binary (x j)).resolve_right (h j))
  obtain ⟨j,hj⟩ := this
  intro y
  rw [coord_sum y]
  apply H.sum_mem
  intro i _
  rcases binary (y i) with hy|hy
  · rw [hy, Pi.single_zero]
    exact H.zero_mem
  · obtain ⟨k,hki,hkj,_⟩ := fourth hd i j j
    rw [hy]
    exact extract i k hki.symm _ (extract k j hkj x hx hj) (Pi.single_eq_same _ _)

theorem dual_simple (hd : 4 ≤ Fintype.card ι) (H : AddSubgroup (Vec ι))
    (hinv : ∀ g x, x ∈ H → act (twist g) x ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : ∀ x, x ∈ H :=
  simple hd H (fun g x hx => by simpa using hinv (twist g) x hx) hnz

/-- Every equivariant additive endomorphism acts by a single scalar. -/
theorem scalar (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act g x) = act g (f x)) :
    ∃ c : F, ∀ x j, f x j = c * x j := by
  have coord (x : Vec ι) {i j : ι} (hij : i ≠ j) :
      f x j = f (Pi.single i (x j)) i := by
    have h := he (tr i j hij) x
    rw [tr_add, map_add, tr_add] at h
    have h' := congrFun (add_left_cancel h) i
    rwa [Pi.single_eq_same, eq_comm] at h'
  have ex : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := ex
  let e : Vec ι := fun _ => 1
  refine ⟨f e a, ?_⟩
  intro x j
  obtain ⟨i,hia,hij,_⟩ := fourth hd a j j
  rw [coord x hij, coord e hia]
  rcases binary (x j) with hx|hx
  · rw [hx, mul_zero, Pi.single_zero, map_zero]; rfl
  · rw [hx, mul_one]

theorem dual_scalar (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act (twist g) x) = act (twist g) (f x)) :
    ∃ c : F, ∀ x j, f x j = c * x j :=
  scalar hd f (fun g x => by simpa using he (twist g) x)

/-- Every additive intertwiner from the natural to the dual module is zero. -/
theorem to_dual_zero (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act g x) = act (twist g) (f x)) : ∀ x, f x = 0 := by
  have basis (k : ι) (c : F) : f (Pi.single k c) = 0 := by
    funext i
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    have a := he (tr i j hji.symm) (Pi.single k c)
    rw [twist_tr, tr_add, Pi.single_eq_of_ne hjk, Pi.single_zero, add_zero] at a
    have b := congrFun a j
    rw [tr_act, if_pos rfl] at b
    exact add_eq_left.mp b.symm
  intro x
  rw [coord_sum x, map_sum]
  exact Finset.sum_eq_zero fun i _ => basis i (x i)

theorem from_dual_zero (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act (twist g) x) = act g (f x)) : ∀ x, f x = 0 :=
  to_dual_zero hd f (fun g x => by simpa using he (twist g) x)

/-- A central group element acts by a nonzero binary scalar, hence by the identity. -/
theorem center_eq_bot (hd : 4 ≤ Fintype.card ι) : Subgroup.center (G₂ ι) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro z hz
  let f : Vec ι →+ Vec ι :=
    { toFun := act z, map_add' := act_add z, map_zero' := Matrix.mulVec_zero z.val }
  have he (g : G₂ ι) (x : Vec ι) : f (act g x) = act g (f x) := by
    change act z (act g x) = act g (act z x)
    rw [← act_mul, ← act_mul, Subgroup.mem_center_iff.mp hz g]
  obtain ⟨c, hc⟩ := scalar hd f he
  apply act_ext
  intro x
  rw [act_one]
  rcases binary c with h|h
  · have hzero : f (act z⁻¹ x) = 0 := by
      funext j
      rw [hc, h, zero_mul]; rfl
    change act z (act z⁻¹ x) = 0 at hzero
    rw [← act_mul, mul_inv_cancel, act_one] at hzero
    rw [hzero]
    exact Matrix.mulVec_zero z.val
  · funext j
    change f x j = x j
    rw [hc, h, one_mul]

/-! ## The extension by the fixed line

To bound the commutant and the lattice of invariant subgroups it suffices
to commute with the linear part and the individual coordinate shears. -/

abbrev B (ι : Type*) := Vec ι × F

def line (s : F) : B ι := (0, s)

def linear (g : G₂ ι) (x : B ι) : B ι := (act g x.1, x.2)
def shear (i : ι) (x : B ι) : B ι := (x.1, x.2 + x.1 i)

omit [DecidableEq ι] [Fintype ι] in
theorem shear_add_line (i : ι) (x : B ι) : shear i x = x + line (x.1 i) := by
  cases x; simp [shear, line, Prod.mk_add_mk]

omit [DecidableEq ι] [Fintype ι] in
theorem shear_fixed (x : B ι) :
    (∀ i, shear i x = x) ↔ x = line x.2 := by
  constructor
  · intro h
    refine Prod.ext ?_ rfl
    funext i
    exact add_eq_left.mp (congrArg Prod.snd (h i))
  · intro h i
    rw [h]; simp [line, shear]

omit [DecidableEq ι] [Fintype ι] in
theorem invariant_line (H : AddSubgroup (B ι))
    (hs : ∀ i x, x ∈ H → shear i x ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : line 1 ∈ H := by
  obtain ⟨x, hx, hn⟩ := hnz
  by_cases h : ∀ i, shear i x = x
  · have he := (shear_fixed x).mp h
    rcases binary x.2 with hz|ho
    · rw [hz] at he
      exact (hn he).elim
    · rw [ho] at he
      exact he ▸ hx
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have ha := H.sub_mem (hs i x hx) hx
    rw [shear_add_line, add_sub_cancel_left] at ha
    rcases binary (x.1 i) with hz|ho
    · apply (hi _).elim
      simp [shear, hz]
    · rwa [ho] at ha

omit [DecidableEq ι] [Fintype ι] in
theorem invariant_power {α : Type*} (H : AddSubgroup (α → B ι))
    (hs : ∀ i x, x ∈ H → (fun a => shear i (x a)) ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : ∃ y ∈ H, y ≠ 0 ∧ ∀ a, y a = line (y a).2 := by
  obtain ⟨x, hx, hn⟩ := hnz
  by_cases h : ∀ i, (fun a => shear i (x a)) = x
  · exact ⟨x, hx, hn, fun a => (shear_fixed (x a)).mp (fun i => congrFun (h i) a)⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨_, H.sub_mem (hs i x hx) hx, sub_ne_zero.mpr hi, ?_⟩
    intro a
    simp [Pi.sub_apply, shear_add_line, line]

private theorem linear_snd (hd : 4 ≤ Fintype.card ι) (f : B ι →+ B ι)
    (hl : ∀ g x, f (linear g x) = linear g (f x)) (u : Vec ι) : (f (u, 0)).2 = 0 := by
  have basis (i : ι) (c : F) : (f (Pi.single i c, 0)).2 = 0 := by
    obtain ⟨j,hji,_⟩ := fourth hd i i i
    have a := congrArg Prod.snd (hl (tr i j hji.symm) (Pi.single j c, 0))
    have eq : linear (tr i j hji.symm) (Pi.single j c, 0) =
        (Pi.single j c, 0) + ((Pi.single i c, 0) : B ι) := by
      simp [linear, tr_add, Prod.mk_add_mk]
    rw [eq, map_add] at a
    exact add_eq_left.mp a
  let l : Vec ι →+ F := (AddMonoidHom.snd (Vec ι) F).comp (f.comp (AddMonoidHom.inl (Vec ι) F))
  change l u = 0
  rw [coord_sum u, map_sum]
  exact Finset.sum_eq_zero fun i _ => basis i (u i)

/-- Commutation with all linear substitutions and coordinate shears forces
an additive endomorphism of the extension to be zero or the identity. -/
theorem end_extension (hd : 4 ≤ Fintype.card ι) (f : B ι →+ B ι)
    (hl : ∀ g x, f (linear g x) = linear g (f x))
    (hs : ∀ i x, f (shear i x) = shear i (f x)) :
    (∀ x, f x = 0) ∨ (∀ x, f x = x) := by
  let c := (f (line 1)).2
  have coeff (s : F) : (f (line s)).2 = c * s := by
    rcases binary s with rfl|rfl
    · change (f 0).2 = _
      rw [map_zero, mul_zero]; rfl
    · rw [mul_one]
  have fst (x : B ι) (i : ι) : (f x).1 i = c * x.1 i := by
    have a := hs i x
    rw [shear_add_line, shear_add_line, map_add] at a
    exact (congrArg Prod.snd (add_left_cancel a)).symm.trans (coeff _)
  have snd (x : B ι) : (f x).2 = c * x.2 := by
    have hx : x = (x.1, 0) + line x.2 := by simp [line, Prod.mk_add_mk]
    conv => lhs; rw [hx, map_add]
    rw [Prod.snd_add, linear_snd hd f hl, zero_add, coeff]
  rcases binary c with hc|hc
  · left; intro x
    exact Prod.ext (funext fun i => by rw [fst, hc, zero_mul]; rfl)
      (by rw [snd, hc, zero_mul]; rfl)
  · right; intro x
    exact Prod.ext (funext fun i => by rw [fst, hc, one_mul]) (by rw [snd, hc, one_mul])

end Tower.Cohom

-- Growth
/-! # Cardinalities in the finite tower -/
namespace Tower
open Subgroup

variable {A B Q : Type} [Group A] [Group B] [Group Q]

def transportAut (e : A ≃* B) : MulAut A ≃* MulAut B where
  toFun f := (e.symm.trans f).trans e
  invFun f := (e.trans f).trans e.symm
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_mul' f g := by ext; simp

/-- A diagonal action on functions, including the powers of the center. -/
def diagonal (n : ℕ) (ρ : Q →* MulAut A) : Q →* MulAut (Fin n → A) where
  toFun g := {
    toFun := fun x i => ρ g (x i)
    invFun := fun x i => (ρ g).symm (x i)
    left_inv := by intro x; funext i; exact (ρ g).symm_apply_apply _
    right_inv := by intro x; funext i; exact (ρ g).apply_symm_apply _
    map_mul' := by intro x y; funext i; exact map_mul _ _ _ }
  map_one' := by ext x i; change ρ 1 (x i) = x i; rw [map_one]; rfl
  map_mul' := by
    intro g h
    ext x i
    change ρ (g*h) (x i) = ρ g (ρ h (x i))
    rw [map_mul]; rfl

def centerAction (A : Type) [Group A] : MulAut A →* MulAut (center A) where
  toFun e := centerCongr e
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

abbrev F4 (A : Type) [Group A] :=
  (Fin 4 → center A) ⋊[diagonal 4 (centerAction A)] MulAut A

theorem ker_conj (A : Type) [Group A] : (MulAut.conj (G := A)).ker = center A := by
  ext a
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h b
    have he := DFunLike.congr_fun h b
    change a * b * a⁻¹ = b at he
    exact ((mul_inv_eq_iff_eq_mul).mp he).symm
  · intro h
    ext b
    change a * b * a⁻¹ = b
    exact (mul_inv_eq_iff_eq_mul).mpr (h b).symm

section Center
variable {V : Type} [CommGroup V] (n : ℕ) (ρ : Q →* MulAut V)

abbrev Fixed := {v : V // ∀ g, ρ g v = v}

/-- The center calculation of (5), separating the action hypotheses from
the description of the group acting. -/
def centerDiagonal (hz : ∀ z : center Q, ρ z.val = 1) :
    center ((Fin n → V) ⋊[diagonal n ρ] Q) ≃ ((Fin n → Fixed ρ) × center Q) where
  toFun x := (fun i => ⟨x.val.left i, fun g => by
    have h := congrArg (fun y => y.left i)
      (mem_center_iff.mp x.property (SemidirectProduct.inr g))
    change 1 * ρ g (x.val.left i) = x.val.left i * ρ x.val.right 1 at h
    simpa using h⟩, ⟨x.val.right, mem_center_iff.mpr fun g =>
      congrArg SemidirectProduct.right (mem_center_iff.mp x.property (SemidirectProduct.inr g))⟩)
  invFun x := ⟨⟨fun i => (x.1 i).val, x.2.val⟩, mem_center_iff.mpr fun g => by
    refine SemidirectProduct.ext ?_ (mem_center_iff.mp x.2.property _)
    funext i
    change g.left i * ρ g.right (x.1 i).val = (x.1 i).val * ρ x.2.val (g.left i)
    rw [(x.1 i).property, hz x.2, MulAut.one_apply, mul_comm]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem center_size (hz : ∀ z : center Q, ρ z.val = 1)
    (hf : Nat.card (Fixed ρ) = 2) (hq : Nat.card (center Q) = 2) :
    Nat.card (center ((Fin n → V) ⋊[diagonal n ρ] Q)) = 2 ^ (n+1) := by
  rw [Nat.card_congr (centerDiagonal n ρ hz), Nat.card_prod, Nat.card_fun, hf, hq,
    Nat.card_fin, pow_succ]
end Center
end Tower

-- Graph
/-! # A fixed involution and the image of translations -/
namespace Tower.Graph
open SemidirectProduct Subgroup
variable {V G : Type} [CommGroup V] [Group G] {n : ℕ} {ρ : G →* MulAut V}

abbrev H (n : ℕ) (ρ : G →* MulAut V) := (Fin n → V) ⋊[diagonal n ρ] G

def put (j : Fin n) : V →* (Fin n → V) where
  toFun v i := if i = j then v else 1
  map_one' := by ext; simp
  map_mul' x y := by ext i; by_cases hi : i = j <;> simp [hi]

@[simp] theorem put_self (j : Fin n) (v : V) : put j v j = v := by simp [put]
@[simp] theorem put_ne {i j : Fin n} (h : i ≠ j) (v : V) : put j v i = 1 := by simp [put,h]

def shift (ρ : G →* MulAut V) (j : Fin n) : V →* H n ρ := inl.comp (put j)
@[simp] theorem shift_left (j : Fin n) (v : V) : (shift ρ j v).left = put j v := rfl
@[simp] theorem shift_right (j : Fin n) (v : V) : (shift ρ j v).right = 1 := rfl

theorem conjl (x : H n ρ) (v : Fin n → V) :
    x * inl v * x⁻¹ = inl (diagonal n ρ x.right v) := by
  apply SemidirectProduct.ext
  · simp [mul_comm, mul_assoc]
  · simp

def Copy (ρ : G →* MulAut V) (f : V →* H n ρ) : Prop :=
  ∀ (x : H n ρ) v, x * f v * x⁻¹ = f (ρ x.right v)

theorem shift_copy (j : Fin n) : Copy ρ (shift ρ j) := by
  intro x v
  change x * inl (put j v) * x⁻¹ = inl (put j (ρ x.right v))
  rw [conjl]
  apply congrArg inl
  funext i
  change ρ x.right (put j v i) = _
  by_cases h : i = j
  · subst i; simp
  · simp [h]

structure Socle (ρ : G →* MulAut V) (b : V) : Prop where
  nonzero : b ≠ 1
  fixed : ∀ g, ρ g b = b
  unique : ∀ v, (∀ g, ρ g v = v) → v = 1 ∨ v = b
  minimal : ∀ S : Subgroup V, (∀ g w, w ∈ S → ρ g w ∈ S) →
    (∃ w, w ∈ S ∧ w ≠ 1) → b ∈ S

variable {b : V} {f : V →* H n ρ}
theorem pull (hb : Socle ρ b) (hf : Copy ρ f) (inj : Function.Injective f)
    (a : MulAut (H n ρ)) (j : Fin n) (w t : V) (hw : w ≠ 1)
    (ht : a (f t) = shift ρ j w) : a (f b) = shift ρ j b := by
  let S := (MonoidHom.range (a.toMonoidHom.comp f)).comap (shift ρ j)
  have hstable : ∀ g v, v ∈ S → ρ g v ∈ S := by
    intro g v hv
    obtain ⟨u, hu⟩ := hv
    change a (f u) = shift ρ j v at hu
    let x := a.symm (inr g)
    refine ⟨ρ x.right u, ?_⟩
    change a (f (ρ x.right u)) = shift ρ j (ρ g v)
    rw [← hf, map_mul, map_mul, map_inv, hu, show a x = inr g from a.apply_symm_apply _]
    exact shift_copy j (inr g) v
  obtain ⟨u,hu⟩ := hb.minimal S hstable ⟨w,⟨t,ht⟩,hw⟩
  change a (f u) = shift ρ j b at hu
  have h1 : shift ρ j b ≠ 1 := by
    intro h
    apply hb.nonzero
    simpa using congrArg (fun y => y.left j) h
  have fix : ∀ g, ρ g u = u := by
    intro g
    apply inj
    apply a.injective
    rw [← show (inr g : H n ρ).right = g from rfl, ← hf,
      map_mul, map_mul, map_inv, hu, shift_copy j, hb.fixed]
  rcases hb.unique _ fix with he | he
  · exact (h1 (by rw [← hu, he, map_one, map_one])).elim
  · exact he ▸ hu

/-- If one of the new copies moved the translations, its intersection with
every single-coordinate copy would contain the distinguished vector. -/
theorem centralizes (hb : Socle ρ b) (hf : Copy ρ f) (inj : Function.Injective f)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) (v : V) :
    ρ (a (f v)).right = 1 := by
  ext c
  by_contra h
  let w := ρ (a (f v)).right c * c⁻¹
  have hw : w ≠ 1 := fun hw => h (mul_inv_eq_one.mp hw)
  have hit : ∀ j : Fin n, a (f b) = shift ρ j b := by
    intro j
    let x := a.symm (shift ρ j c)
    apply pull hb hf inj a j w (v * ρ x.right v⁻¹) hw
    rw [map_mul, ← hf, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv,
      show a x = shift ρ j c from a.apply_symm_apply _]
    change _ = shift ρ j (ρ (a (f v)).right c * c⁻¹)
    rw [map_mul, map_inv, ← shift_copy]
    group
  let j : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨1,by omega⟩
  have hjk : j ≠ k := by simp [j,k]
  have he := congrArg (fun x => x.left j) ((hit j).symm.trans (hit k))
  exact hb.nonzero (by simpa [hjk] using he)

def component (a : MulAut (H n ρ)) (f : V →* H n ρ)
    (hc : ∀ v, ρ (a (f v)).right = 1) (l : Fin n) : V →* V where
  toFun v := (a (f v)).left l
  map_one' := by simp
  map_mul' v w := by
    rw [map_mul, map_mul]
    change _ * ρ (a (f v)).right ((a (f w)).left l) = _
    rw [hc]; rfl

theorem conjugate_coord (x y : H n ρ) (h : ρ y.right = 1) (l : Fin n) :
    (x * y * x⁻¹).left l = ρ x.right (y.left l) := by
  change x.left l * ρ x.right (y.left l) *
    ρ (x.right * y.right) (ρ x.right⁻¹ (x.left l)⁻¹) = _
  rw [map_mul, h, mul_one, ← MulAut.mul_apply, ← map_mul]
  simp [mul_comm]

theorem intertwine (a : MulAut (H n ρ)) (hf : Copy ρ f)
    (hc : ∀ v, ρ (a (f v)).right = 1) (l : Fin n) (g : G) (v : V) :
    component a f hc l (ρ g v) =
      ρ (a (inr g)).right (component a f hc l v) := by
  change (a (f (ρ g v))).left l = _
  rw [← show (inr g : H n ρ).right = g from rfl, ← hf, map_mul, map_mul, map_inv]
  exact conjugate_coord _ _ (hc v) _

structure Embedded (ρ : G →* MulAut V) (i : V →* G) (b : V) : Prop where
  inj : Function.Injective i
  eqv : ∀ g v, g * i v * g⁻¹ = i (ρ g v)
  trivial : ∀ v, ρ (i v) = 1
  vanish : ∀ q : G → V, (∀ g h, q (g*h) = q g * ρ g (q h)) → q (i b) = 1
  center : ∀ y ∈ center G, y = 1 ∨ y = i b

variable {i : V →* G}

theorem embedded_copy (hi : Embedded ρ i b) :
    Copy ρ ((inr : G →* H n ρ).comp i) := by
  intro x v
  apply SemidirectProduct.ext
  · funext l
    exact (conjugate_coord x (inr (i v)) (hi.trivial v) l).trans (map_one _)
  · exact hi.eqv _ _

theorem kills_component [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) (l : Fin n) :
    (a (inr (i b))).left l = 1 := by
  let f := (inr : G →* H n ρ).comp i
  have hf : Copy ρ f := embedded_copy hi
  have hc := centralizes hb hf (inr_injective.comp hi.inj) hn a
  let h := component a f hc l
  have he : ∀ g v, h (ρ g v) = ρ (a (inr g)).right (h v) := intertwine a hf hc l
  change h b = 1
  by_contra hne
  have hinj : Function.Injective h := by
    apply (injective_iff_map_eq_one h).mpr
    intro v hv
    by_contra vn
    have hk := hb.minimal h.ker (by
      intro g w hw
      rw [MonoidHom.mem_ker] at hw ⊢
      rw [he, hw, map_one]) ⟨v,hv,vn⟩
    exact hne hk
  let e := MulEquiv.ofBijective h (Finite.injective_iff_bijective.mp hinj)
  let q := fun g => e.symm ((a (inr g)).left l)
  have hq : ∀ g, h (q g) = (a (inr g)).left l := fun g => e.apply_symm_apply _
  have hmul : ∀ g k, q (g*k) = q g * ρ g (q k) := by
    intro g k
    apply hinj
    rw [hq, map_mul h, he, hq, hq, map_mul, map_mul]
    rfl
  exact hne (show (a (inr (i b))).left l = 1 from
    (hq (i b)).symm.trans (by rw [hi.vanish q hmul, map_one]))
end Tower.Graph

-- Shears
/-! # The automorphisms in Lemma 6 -/

namespace Tower.Shear

variable {A B G : Type} [CommGroup A] [CommGroup B] [Group G]
  {ρ : G →* MulAut A} {σ : G →* MulAut B}

/-- The embedded module and its relation to the translation action. -/
structure Data (ρ : G →* MulAut A) (σ : G →* MulAut B) where
  i : B →* G
  inj : Function.Injective i
  equiv : ∀ g b, i (σ g b) = g * i b * g⁻¹
  trivial : ∀ b, ρ (i b) = 1

variable (D : Data ρ σ)

theorem Data.trivialB (b : B) : σ (D.i b) = 1 := by
  apply MulEquiv.ext
  intro x
  apply D.inj
  rw [D.equiv, MulAut.one_apply, ← map_mul, mul_comm b x, map_mul]
  group

/-- The equivariant rows. -/
def rows (ρ : G →* MulAut A) (σ : G →* MulAut B) : Subgroup (A →* B) where
  carrier := {w | ∀ g x, w (ρ g x) = σ g (w x)}
  one_mem' := by intro g x; simp
  mul_mem' {w v} hw hv := by
    intro g x
    rw [MonoidHom.mul_apply, hw, hv, MonoidHom.mul_apply, map_mul]
  inv_mem' {w} hw := by
    intro g x
    rw [MonoidHom.inv_apply, hw, MonoidHom.inv_apply, map_inv]

/-- Crossed homomorphisms vanishing on the embedded module. -/
def cocycles (ρ : G →* MulAut A) (i : B →* G) : Subgroup (G → A) where
  carrier := {q | (∀ g h, q (g*h) = q g * ρ g (q h)) ∧ ∀ b, q (i b) = 1}
  one_mem' := by constructor <;> intros <;> simp
  mul_mem' {q r} hq hr := by
    constructor
    · intro g h
      simp only [Pi.mul_apply, hq.1, hr.1, map_mul]
      ac_rfl
    · intro b
      simp only [Pi.mul_apply, hq.2, hr.2, mul_one]
  inv_mem' {q} hq := by
    constructor
    · intro g h
      rw [Pi.inv_apply, hq.1, Pi.inv_apply, Pi.inv_apply, map_inv, mul_inv_rev, mul_comm]
    · intro b
      rw [Pi.inv_apply, hq.2, inv_one]

theorem cocycle_const (q : cocycles ρ D.i) (b : B) (g : G) :
    q.val (D.i b * g) = q.val g := by
  rw [q.property.1, q.property.2, D.trivial, MulAut.one_apply, one_mul]

theorem cocycle_one {i : B →* G} (q : cocycles ρ i) : q.val 1 = 1 := by
  simpa using q.property.2 1

/-- Contraction of a tuple of crossed maps by a row. -/
def contract {i : B →* G} (w : rows ρ σ) : cocycles ρ i →* cocycles σ i where
  toFun q := ⟨fun g => w.val (q.val g), by
    constructor
    · intro g h
      simp only [q.property.1, map_mul]
      rw [w.property]
    · intro b
      simp only [q.property.2, map_one]⟩
  map_one' := by
    apply Subtype.ext
    funext g
    exact map_one _
  map_mul' q r := by
    apply Subtype.ext
    funext g
    exact map_mul _ _ _

/-- Add a row of translation coordinates to the embedded module. -/
def s : rows ρ σ →* MulAut (A ⋊[ρ] G) where
  toFun w := {
    toFun x := ⟨x.left, D.i (w.val x.left) * x.right⟩
    invFun x := ⟨x.left, (D.i (w.val x.left))⁻¹ * x.right⟩
    left_inv x := SemidirectProduct.ext rfl (inv_mul_cancel_left _ _)
    right_inv x := SemidirectProduct.ext rfl (mul_inv_cancel_left _ _)
    map_mul' x y := by
      apply SemidirectProduct.ext
      · change x.left * ρ x.right y.left = x.left * ρ (D.i (w.val x.left) * x.right) y.left
        rw [map_mul, D.trivial, one_mul]
      · change D.i (w.val (x.left * ρ x.right y.left)) * (x.right * y.right) =
          (D.i (w.val x.left) * x.right) * (D.i (w.val y.left) * y.right)
        rw [map_mul, w.property, map_mul, D.equiv]
        group }
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext rfl (show D.i 1 * x.right = x.right by simp)
  map_mul' w v := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change D.i (w.val x.left * v.val x.left) * x.right =
      D.i (w.val x.left) * (D.i (v.val x.left) * x.right)
    rw [map_mul, mul_assoc]

/-- Translate by a tuple of crossed maps. -/
def t (ρ : G →* MulAut A) (i : B →* G) : cocycles ρ i →* MulAut (A ⋊[ρ] G) where
  toFun q := {
    toFun x := ⟨x.left * q.val x.right, x.right⟩
    invFun x := ⟨x.left * (q.val x.right)⁻¹, x.right⟩
    left_inv x := SemidirectProduct.ext (mul_inv_cancel_right _ _) rfl
    right_inv x := SemidirectProduct.ext (inv_mul_cancel_right _ _) rfl
    map_mul' x y := by
      refine SemidirectProduct.ext ?_ rfl
      change x.left * ρ x.right y.left * q.val (x.right * y.right) =
        x.left * q.val x.right * ρ x.right (y.left * q.val y.right)
      rw [q.property.1, map_mul]
      ac_rfl }
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext (mul_one _) rfl
  map_mul' q r := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext ?_ rfl
    change x.left * (q.val x.right * r.val x.right) = x.left * r.val x.right * q.val x.right
    ac_rfl

/-- Add a single crossed map inside G. -/
def theta : cocycles σ D.i →* MulAut G where
  toFun q := {
    toFun g := D.i (q.val g) * g
    invFun g := D.i ((q.val g)⁻¹) * g
    left_inv := by
      intro g
      change D.i ((q.val (D.i (q.val g) * g))⁻¹) * (D.i (q.val g) * g) = g
      rw [q.property.1, q.property.2, D.trivialB, MulAut.one_apply, one_mul, map_inv,
        inv_mul_cancel_left]
    right_inv := by
      intro g
      change D.i (q.val (D.i (q.val g)⁻¹ * g)) * (D.i (q.val g)⁻¹ * g) = g
      rw [q.property.1, q.property.2, D.trivialB, MulAut.one_apply, one_mul, map_inv,
        mul_inv_cancel_left]
    map_mul' := by
      intro g h
      rw [q.property.1, map_mul, D.equiv]
      group }
  map_one' := by
    apply MulEquiv.ext
    intro g
    change D.i 1 * g = g
    simp
  map_mul' q r := by
    apply MulEquiv.ext
    intro g
    change D.i (q.val g * r.val g) * g = D.i (q.val (D.i (r.val g) * g)) * (D.i (r.val g) * g)
    rw [q.property.1, q.property.2, D.trivialB, MulAut.one_apply, one_mul, map_mul, mul_assoc]

theorem theta_inj : Function.Injective (theta D) := by
  intro q r h
  apply Subtype.ext
  funext g
  apply D.inj
  exact mul_right_cancel (b := g) (DFunLike.congr_fun h g)

theorem theta_i (q : cocycles σ D.i) (b : B) : theta D q (D.i b) = D.i b := by
  change D.i (q.val (D.i b)) * D.i b = D.i b
  rw [q.property.2, map_one, one_mul]

theorem theta_invariant (q : cocycles σ D.i) (g : G) :
    ρ (theta D q g) = ρ g := by
  change ρ (D.i (q.val g) * g) = ρ g
  rw [map_mul, D.trivial, one_mul]

theorem cocycle_theta (r : cocycles ρ D.i) (q : cocycles σ D.i) (g : G) :
    r.val (theta D q g) = r.val g :=
  cocycle_const D r _ _

/-- A compatible pair of automorphisms acts diagonally on the semidirect product. -/
def lift (ρ : G →* MulAut A) (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) : MulAut (A ⋊[ρ] G) :=
  SemidirectProduct.congr a η (fun g => MulEquiv.ext (ha g))

theorem lift_inj {a b : MulAut A} {η ε : MulAut G}
    {ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)}
    {hb : ∀ g x, b (ρ g x) = ρ (ε g) (b x)}
    (h : lift ρ a η ha = lift ρ b ε hb) : a = b ∧ η = ε :=
  ⟨MulEquiv.ext fun x => congrArg SemidirectProduct.left (DFunLike.congr_fun h (⟨x,1⟩ : A ⋊[ρ] G)),
   MulEquiv.ext fun g => congrArg SemidirectProduct.right (DFunLike.congr_fun h (⟨1,g⟩ : A ⋊[ρ] G))⟩

/-- The lift of θ fixes all of A. -/
def liftTheta : cocycles σ D.i →* MulAut (A ⋊[ρ] G) where
  toFun q := lift ρ 1 (theta D q) (fun g x => by rw [theta_invariant]; rfl)
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change theta D 1 x.right = x.right
    rw [map_one]; rfl
  map_mul' q r := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change theta D (q*r) x.right = theta D q (theta D r x.right)
    rw [map_mul]; rfl

/-- The nontrivial commutator in the automorphism calculation. -/
theorem conjugate (w : rows ρ σ) (q : cocycles ρ D.i) :
    s D w * t ρ D.i q * (s D w)⁻¹ = t ρ D.i q * liftTheta D (contract w q) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply MulEquiv.ext
  intro x
  apply SemidirectProduct.ext
  · change x.left * q.val x.right = x.left * q.val (theta D (contract w q)
      (D.i (w.val x.left) * x.right))
    rw [cocycle_theta, cocycle_const]
  · change D.i (w.val (x.left * q.val x.right)) * x.right =
      D.i (w.val (q.val (D.i (w.val x.left) * x.right))) * (D.i (w.val x.left) * x.right)
    rw [cocycle_const, map_mul, mul_comm, map_mul, mul_assoc]

open SemidirectProduct

/-- A diagonal lift conjugates a row by its action on the two coordinates. -/
theorem lift_s (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x))
    (w v : rows ρ σ) (hw : ∀ x, η (D.i (w.val x)) = D.i (v.val (a x))) :
    lift ρ a η ha * s D w * (lift ρ a η ha)⁻¹ = s D v := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext rfl ?_
  change η (D.i (w.val x.left) * x.right) = D.i (v.val (a x.left)) * η x.right
  rw [map_mul, hw]

/-- Conjugation of a crossed translation agrees with transport of its cocycle. -/
theorem lift_t (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x))
    (q r : cocycles ρ D.i) (hq : ∀ g, a (q.val g) = r.val (η g)) :
    lift ρ a η ha * t ρ D.i q * (lift ρ a η ha)⁻¹ = t ρ D.i r := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext ?_ rfl
  change a (x.left * q.val x.right) = a x.left * r.val (η x.right)
  rw [map_mul, hq]

theorem compatible (f : MulAut (A ⋊[ρ] G)) (a : MulAut A) (η : MulAut G)
    (hp : ∀ x, f (inl x) = inl (a x)) (hr : ∀ g, (f (inr g)).right = η g) :
    ∀ g x, a (ρ g x) = ρ (η g) (a x) := by
  intro g x
  have h : (inr g : A ⋊[ρ] G) * inl x = inl (ρ g x) * inr g := by
    apply SemidirectProduct.ext <;> simp
  have h' := congrArg f h
  rw [map_mul, map_mul, hp, hp] at h'
  have hh := congrArg SemidirectProduct.left h'
  simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, hr] at hh
  rw [mul_comm (a _)] at hh
  exact (mul_left_cancel hh).symm

/-- An automorphism preserving translations induces an automorphism on each
coordinate. Its translation displacement is recorded separately. -/
theorem coordinates [Finite A] [Finite G] (f : MulAut (A ⋊[ρ] G))
    (pres : ∀ x, (f (inl x)).right = 1) :
    ∃ (a : MulAut A) (η : MulAut G),
      (∀ x, f (inl x) = inl (a x)) ∧
      (∀ g, (f (inr g)).right = η g) ∧
      (∀ g x, a (ρ g x) = ρ (η g) (a x)) := by
  let a₀ : A →* A := MonoidHom.mk' (fun x => (f (inl x)).left) (by
    intro x y
    simp only [map_mul, mul_left, pres, map_one, MulAut.one_apply])
  have h₀ (x) : f (inl x) = inl (a₀ x) := SemidirectProduct.ext rfl (pres x)
  have hi : Function.Injective a₀ := by
    intro x y he
    apply (inl_injective (φ := ρ))
    apply f.injective
    rw [h₀, h₀, he]
  let η₀ : G →* G := rightHom.comp (f.toMonoidHom.comp inr)
  have hs : Function.Surjective η₀ := by
    intro g
    obtain ⟨x,hx⟩ := f.surjective (inr g)
    refine ⟨x.right, ?_⟩
    change (f (inr x.right)).right = g
    rw [← inl_left_mul_inr_right x, map_mul, h₀] at hx
    simpa using congrArg SemidirectProduct.right hx
  let a : MulAut A := MulEquiv.ofBijective a₀ ⟨hi, Finite.surjective_of_injective hi⟩
  let η : MulAut G := MulEquiv.ofBijective η₀ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hp (x) : f (inl x) = inl (a x) := h₀ x
  have hr (g) : (f (inr g)).right = η g := rfl
  refine ⟨a, η, hp, hr, ?_⟩
  exact compatible f a η hp hr

/-- The graph hypothesis and the vanishing of cocycles suffice to obtain the
full factorization into a row, a diagonal lift and a crossed translation. -/
theorem factor [Finite A] [Finite G] (α : MulAut (A ⋊[ρ] G))
    (kill : ∀ q : G → A, (∀ g h, q (g*h) = q g * ρ g (q h)) → ∀ b, q (D.i b) = 1)
    (graph : ∃ w : A →* B, (∀ x, (α (inl x)).right = D.i (w (α (inl x)).left)) ∧
      (∀ g x, w (ρ g x) = σ g (w x))) :
    ∃ (w : rows ρ σ) (a : MulAut A) (η : MulAut G)
      (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) (q : cocycles ρ D.i),
      α = s D w * lift ρ a η ha * t ρ D.i q := by
  obtain ⟨v,hv,he⟩ := graph
  let w : rows ρ σ := ⟨v,he⟩
  let f := (s D w)⁻¹ * α
  have pres (x) : (f (inl x)).right = 1 := by
    change (D.i (v (α (inl x)).left))⁻¹ * (α (inl x)).right = 1
    rw [hv, inv_mul_cancel]
  obtain ⟨a,η,hp,hr,ha⟩ := coordinates f pres
  let r := fun g => a.symm (f (inr g)).left
  have hq (g h) : r (g*h) = r g * ρ g (r h) := by
    apply a.injective
    rw [map_mul, ha]
    simp only [r, MulEquiv.apply_symm_apply, map_mul, mul_left, hr]
  let q : cocycles ρ D.i := ⟨r, hq, kill r hq⟩
  refine ⟨w,a,η,ha,q,?_⟩
  rw [mul_assoc, ← inv_mul_eq_iff_eq_mul]
  change f = lift ρ a η ha * t ρ D.i q
  apply MulEquiv.ext
  intro x
  apply SemidirectProduct.ext
  · change (f x).left = a (x.left * a.symm (f (inr x.right)).left)
    conv => lhs; rw [← inl_left_mul_inr_right x, map_mul, hp]
    simp
  · change (f x).right = η x.right
    conv => lhs; rw [← inl_left_mul_inr_right x, map_mul, hp]
    simp [hr]

theorem factors_inl (w : rows ρ σ) (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) (q : cocycles ρ D.i) (x : A) :
    (s D w * lift ρ a η ha * t ρ D.i q) (inl x) = ⟨a x, D.i (w.val (a x))⟩ := by
  change (⟨a (x * q.val 1), D.i (w.val (a (x * q.val 1))) * η 1⟩ : A ⋊[ρ] G) = _
  rw [cocycle_one, mul_one, map_one, mul_one]

theorem factors_inr (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) (q : cocycles ρ D.i) (g : G) :
    (lift ρ a η ha * t ρ D.i q) (inr g) = ⟨a (q.val g), η g⟩ := by
  change (⟨a (1 * q.val g), η g⟩ : A ⋊[ρ] G) = _
  rw [one_mul]

/-- The four parameters of the factorization are unique. -/
theorem unique {w v : rows ρ σ} {a b : MulAut A} {η ε : MulAut G}
    {ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)}
    {hb : ∀ g x, b (ρ g x) = ρ (ε g) (b x)}
    {q r : cocycles ρ D.i}
    (he : s D w * lift ρ a η ha * t ρ D.i q = s D v * lift ρ b ε hb * t ρ D.i r) :
    w = v ∧ a = b ∧ η = ε ∧ q = r := by
  have hl (x : A) :
      (⟨a x, D.i (w.val (a x))⟩ : A ⋊[ρ] G) = ⟨b x, D.i (v.val (b x))⟩ := by
    rw [← factors_inl D w a η ha q x, ← factors_inl D v b ε hb r x, he]
  have hab : a = b := MulEquiv.ext fun x => congrArg SemidirectProduct.left (hl x)
  subst b
  have hwv : w = v := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := a.surjective y
    exact D.inj (congrArg SemidirectProduct.right (hl x))
  subst v
  rw [mul_assoc, mul_assoc] at he
  have hr (g : G) : (⟨a (q.val g),η g⟩ : A ⋊[ρ] G) = ⟨a (r.val g),ε g⟩ := by
    rw [← factors_inr D a η ha q g, ← factors_inr D a ε hb r g, mul_left_cancel he]
  exact ⟨rfl, rfl, MulEquiv.ext fun g => congrArg SemidirectProduct.right (hr g),
    Subtype.ext (funext fun g => a.injective (congrArg SemidirectProduct.left (hr g)))⟩

/-- If the embedded module is the center of the action kernel, the
automorphism on the acting group necessarily preserves that module. -/
theorem preserve (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x))
    (hz : ∀ x : G, x ∈ D.i.range ↔
      ρ x = 1 ∧ ∀ g : G, ρ g = 1 → x * g = g * x) :
    ∀ x : G, η x ∈ D.i.range ↔ x ∈ D.i.range := by
  have hk (x : G) : ρ (η x) = 1 ↔ ρ x = 1 := by
    constructor
    · intro h
      apply MulEquiv.ext
      intro y
      apply a.injective
      rw [ha, h, MulAut.one_apply, MulAut.one_apply]
    · intro h
      apply MulEquiv.ext
      intro y
      obtain ⟨z,rfl⟩ := a.surjective y
      rw [← ha, h, MulAut.one_apply, MulAut.one_apply]
  intro x
  rw [hz, hz, hk]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h g hg
    apply η.injective
    rw [map_mul, map_mul, h _ ((hk g).mpr hg)]
  · intro h g hg
    obtain ⟨y,rfl⟩ := η.surjective g
    rw [← map_mul, ← map_mul, h _ ((hk y).mp hg)]

end Tower.Shear

-- CohomBridge
/-! # The fixed line and vanishing of the restriction of crossed maps -/

namespace Tower.Cohom
open Multiplicative

abbrev V (ι : Type) := Multiplicative (B ι)
def b {ι : Type} : V ι := ofAdd (line 1)

variable {ι G : Type} [DecidableEq ι] [Fintype ι] [Group G] {σ : G →* MulAut (V ι)}

structure ActionHyp (σ : G →* MulAut (V ι)) : Prop where
  fixes : ∀ g, σ g b = b
  shears : ∀ i, ∃ g, ∀ x, σ g (ofAdd x) = ofAdd (shear i x)
  changes : ∀ k, ∃ g, ∀ x, σ g (ofAdd x) = ofAdd (linear k x)

/-- The representation hypotheses imply the exact socle condition of the graph proof. -/
theorem socle (h : ActionHyp σ) : Tower.Graph.Socle σ b where
  nonzero := by
    intro h1
    exact one_ne_zero (congrArg (fun x : V ι => (toAdd x).2) h1)
  fixed := h.fixes
  unique := by
    intro v hv
    have he : toAdd v = line (toAdd v).2 := by
      apply (shear_fixed _).mp
      intro i
      obtain ⟨g,hg⟩ := h.shears i
      exact ofAdd.injective ((hg (toAdd v)).symm.trans (hv g))
    have binary : ∀ c : F, c = 0 ∨ c = 1 := by decide
    rcases binary (toAdd v).2 with hz|ho
    · rw [hz] at he
      exact Or.inl (toAdd.injective he)
    · rw [ho] at he
      exact Or.inr (toAdd.injective he)
  minimal := by
    intro S hs hn
    apply invariant_line (Subgroup.toAddSubgroup' S) _ hn
    intro i x hx
    obtain ⟨g,hg⟩ := h.shears i
    change ofAdd (shear i x) ∈ S
    rw [← hg]
    exact hs g (ofAdd x) hx

/-- In any such action a commuting endomorphism is trivial or the identity. -/
theorem scalar_mul (hd : 4 ≤ Fintype.card ι) (h : ActionHyp σ) (f : V ι →* V ι)
    (hf : ∀ g x, f (σ g x) = σ g (f x)) : (∀ x, f x = 1) ∨ (∀ x, f x = x) := by
  let a : B ι →+ B ι :=
    { toFun x := toAdd (f (ofAdd x))
      map_zero' := map_one f
      map_add' := map_mul f }
  have comm (u : B ι → B ι) (hu : ∃ g, ∀ x, σ g (ofAdd x) = ofAdd (u x)) (x : B ι) :
      a (u x) = u (a x) := by
    obtain ⟨g,hg⟩ := hu
    apply ofAdd.injective
    change f (ofAdd (u x)) = ofAdd (u (a x))
    rw [← hg, ← hg, hf]
    rfl
  exact end_extension hd a (fun k => comm _ (h.changes k)) (fun i => comm _ (h.shears i))

variable {A : Type} [CommGroup A] {ρ : G →* MulAut A}

/-- The image of the fixed vector is a commutator in the action kernel. -/
def KernelCommutator (σ : G →* MulAut (V ι)) (i : V ι →* G) : Prop :=
  ∃ x y : G, σ x = 1 ∧ σ y = 1 ∧ x * y = i b * (y * x)

omit [Fintype ι] [DecidableEq ι] in
theorem vanish_line (D : Tower.Shear.Data ρ σ)
    (hz : KernelCommutator σ D.i) (q : G → V ι)
    (hq : ∀ g k, q (g*k) = q g * σ g (q k)) : q (D.i b) = 1 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hz
  have he := congrArg q hxy
  rw [hq _ (y*x), D.trivialB, hq x y, hq y x, hx, hy, MulAut.one_apply, MulAut.one_apply,
    MulAut.one_apply, mul_comm (q x)] at he
  exact mul_eq_right.mp he.symm

omit [Fintype ι] [DecidableEq ι] in
theorem embedded (D : Tower.Shear.Data ρ σ) (hz : KernelCommutator σ D.i)
    (hc : ∀ y ∈ Subgroup.center G, y = 1 ∨ y = D.i b) :
    Tower.Graph.Embedded σ D.i b :=
  ⟨D.inj, fun g x => (D.equiv g x).symm, D.trivialB, vanish_line D hz, hc⟩

/-- The restriction of any crossed map to the embedded module is zero. -/
theorem restriction_zero (hd : 4 ≤ Fintype.card ι) (h : ActionHyp σ)
    (D : Tower.Shear.Data ρ σ) (hz : KernelCommutator σ D.i)
    (q : G → V ι) (hq : ∀ g k, q (g*k) = q g * σ g (q k)) :
    ∀ v, q (D.i v) = 1 := by
  have q1 : q 1 = 1 := by
    have a := hq 1 1
    simp at a
    exact a
  have qi (v : V ι) (g : G) : q (D.i v * g) = q (D.i v) * q g := by
    rw [hq, D.trivialB, MulAut.one_apply]
  let f : V ι →* V ι :=
    { toFun v := q (D.i v)
      map_one' := by rw [map_one, q1]
      map_mul' v w := by rw [map_mul, qi] }
  have hf : ∀ g v, f (σ g v) = σ g (f v) := by
    intro g v
    change q (D.i (σ g v)) = σ g (q (D.i v))
    apply mul_right_cancel (b := q g)
    rw [← qi, D.equiv, inv_mul_cancel_right, hq, mul_comm]
  rcases scalar_mul hd h f hf with h0|hid
  · exact h0
  exact ((socle h).nonzero ((hid b).symm.trans (vanish_line D hz q hq))).elim

end Tower.Cohom

-- Exhaustion
namespace Tower.Graph
open SemidirectProduct Subgroup
variable {V G : Type} [CommGroup V] [Group G] {n : ℕ} {ρ : G →* MulAut V}
variable {b : V} {i : V →* G}

theorem fixed_involution [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) : a (inr (i b)) = inr (i b) := by
  have ht : (a (inr (i b))).left = 1 := funext (kills_component hb hi hn a)
  have hz : (a (inr (i b))).right ∈ center G := by
    rw [mem_center_iff]
    intro g
    let x := a.symm (inr g)
    have he : x * inr (i b) * x⁻¹ = inr (i b) :=
      (embedded_copy hi x b).trans (by rw [hb.fixed]; rfl)
    have he' := congrArg a (mul_inv_eq_iff_eq_mul.mp he)
    rw [map_mul, map_mul, show a x = inr g from a.apply_symm_apply _] at he'
    exact congrArg SemidirectProduct.right he'
  rcases hi.center _ hz with h | h
  · have he : a (inr (i b)) = 1 := SemidirectProduct.ext ht h
    have hv : i b = 1 := congrArg SemidirectProduct.right (a.injective (he.trans (map_one a).symm))
    exact (hb.nonzero (hi.inj (hv.trans (map_one i).symm))).elim
  · exact SemidirectProduct.ext ht h

theorem shift_inj (j : Fin n) : Function.Injective (shift ρ j) := by
  intro x y h
  simpa using congrArg (fun a => a.left j) h

theorem centralizes_all (hb : Socle ρ b) (hn : 2 ≤ n) (a : MulAut (H n ρ)) (x : Fin n → V) :
    ρ (a (inl x)).right = 1 := by
  ext v
  let j : Fin n := ⟨0, by omega⟩
  let y := a.symm (shift ρ j v)
  have hy : ρ y.right = 1 := centralizes hb (shift_copy j) (shift_inj j) hn a.symm v
  have hy' : y * inl x * y⁻¹ = inl x := by
    rw [conjl]
    apply congrArg inl
    funext k
    change ρ y.right (x k) = x k
    rw [hy]; rfl
  have hc := congrArg a (mul_inv_eq_iff_eq_mul.mp hy')
  rw [map_mul, map_mul, show a y = shift ρ j v from a.apply_symm_apply _] at hc
  apply shift_inj (ρ := ρ) j
  rw [← shift_copy]
  exact mul_inv_eq_iff_eq_mul.mpr hc.symm

def leftMap (hb : Socle ρ b) (hn : 2 ≤ n) (a : MulAut (H n ρ)) :
    (Fin n → V) →* (Fin n → V) where
  toFun x := (a (inl x)).left
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul]
    funext j
    change _ * ρ (a (inl x)).right ((a (inl y)).left j) = _
    rw [centralizes_all hb hn]; rfl

theorem left_conj (hb : Socle ρ b) (hn : 2 ≤ n) (a : MulAut (H n ρ))
    (y : H n ρ) (x : Fin n → V) :
    leftMap hb hn a (diagonal n ρ y.right x) =
    diagonal n ρ (a y).right (leftMap hb hn a x) := by
  change (a (inl (diagonal n ρ y.right x))).left = _
  rw [← conjl, map_mul, map_mul, map_inv]
  exact funext (conjugate_coord _ _ (centralizes_all hb hn a x))

/-- A nontrivial invariant subgroup contains a fixed vector. -/
theorem stable_fixed (hb : Socle ρ b) (S : Subgroup (Fin n → V))
    (hs : ∀ g x, x ∈ S → diagonal n ρ g x ∈ S)
    (x : Fin n → V) (hx : x ∈ S) (hne : x ≠ 1) :
    ∃ y ∈ S, y ≠ 1 ∧ ∀ g, diagonal n ρ g y = y := by
  classical
  suffices aux : ∀ t : Finset (Fin n), ∀ v ∈ S, v ≠ 1 →
      (∀ j, j ∉ t → v j = 1) → ∃ y ∈ S, y ≠ 1 ∧ ∀ g, diagonal n ρ g y = y by
    exact aux Finset.univ x hx hne (by simp)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro v hv hnv hv0
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 1 := not_forall.mp (fun h => hnv (funext h))
    have hjt : j ∈ t := Classical.byContradiction fun h => hj (hv0 j h)
    let P : Subgroup V := {
      carrier := {u | ∃ w ∈ S, (∀ k, k ∉ t → w k = 1) ∧ w j = u}
      one_mem' := ⟨1,S.one_mem,by simp,rfl⟩
      mul_mem' := by
        rintro _ _ ⟨w,hw,hw0,rfl⟩ ⟨y,hy,hy0,rfl⟩
        exact ⟨w*y,S.mul_mem hw hy,by intro k hk; simp [hw0 k hk,hy0 k hk],rfl⟩
      inv_mem' := by
        rintro _ ⟨w,hw,hw0,rfl⟩
        exact ⟨w⁻¹,S.inv_mem hw,by intro k hk; simp [hw0 k hk],rfl⟩ }
    have hP : ∀ g u, u ∈ P → ρ g u ∈ P := by
      rintro g _ ⟨w,hw,hw0,rfl⟩
      exact ⟨diagonal n ρ g w,hs _ _ hw,by
        intro k hk
        change ρ g (w k) = 1
        rw [hw0 k hk,map_one],rfl⟩
    obtain ⟨w,hw,hw0,hb'⟩ := hb.minimal P hP ⟨v j,⟨v,hv,hv0,rfl⟩,hj⟩
    by_cases h : ∀ g, diagonal n ρ g w = w
    · refine ⟨w,hw,?_,h⟩
      intro he
      exact hb.nonzero (by rw [← hb',he]; rfl)
    obtain ⟨g,hg⟩ := not_forall.mp h
    refine ih (t.erase j) (Finset.erase_ssubset hjt) (diagonal n ρ g w * w⁻¹)
      (S.mul_mem (hs _ _ hw) (S.inv_mem hw)) (fun he => hg (mul_inv_eq_one.mp he)) ?_
    intro k hk
    change ρ g (w k) * (w k)⁻¹ = 1
    by_cases he : k = j
    · rw [he,hb',hb.fixed,mul_inv_cancel]
    · have hkt : k ∉ t := fun hkt => hk (Finset.mem_erase.mpr ⟨he,hkt⟩)
      rw [hw0 k hkt,map_one]; simp

theorem left_bijective [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) : Function.Bijective (leftMap hb hn a) := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_one _).mpr
  intro v hv
  by_contra hne
  have hs : ∀ g x, x ∈ (leftMap hb hn a).ker → diagonal n ρ g x ∈ (leftMap hb hn a).ker := by
    intro g x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [← show (inr g : H n ρ).right = g from rfl, left_conj, hx, map_one]
  obtain ⟨y,hy,hy1,hfix⟩ := stable_fixed hb _ hs v hv hne
  have hz : (a (inl y)).right ∈ center G := by
    apply mem_center_iff.mpr
    intro g
    let x := a.symm (inr g)
    have he : x * inl y * x⁻¹ = inl y := by rw [conjl,hfix]
    have he' := congrArg a (mul_inv_eq_iff_eq_mul.mp he)
    rw [map_mul, map_mul, show a x = inr g from a.apply_symm_apply _] at he'
    exact congrArg SemidirectProduct.right he'
  apply hy1
  rcases hi.center _ hz with h | h
  · have h' : a (inl y) = 1 := SemidirectProduct.ext hy h
    exact congrArg SemidirectProduct.left (a.injective (h'.trans (map_one a).symm))
  · have h' : a (inl y) = inr (i b) := SemidirectProduct.ext hy h
    exact congrArg SemidirectProduct.left
      (a.injective (h'.trans (fixed_involution hb hi hn a).symm))

/-- The graph, before identifying its image with a copy of V. -/
theorem raw_graph [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) :
    ∃ w : (Fin n → V) →* G, (∀ x, (a (inl x)).right = w (a (inl x)).left) ∧
      (∀ g x, w (diagonal n ρ g x) = g * w x * g⁻¹) ∧ (∀ x, ρ (w x) = 1) := by
  let l := MulEquiv.ofBijective (leftMap hb hn a) (left_bijective hb hi hn a)
  let r : (Fin n → V) →* G :=
    { toFun := fun x => (a (inl x)).right
      map_one' := by simp
      map_mul' := by intro x y; rw [map_mul, map_mul]; rfl }
  let w := r.comp l.symm.toMonoidHom
  have hw : ∀ x, (a (inl x)).right = w (a (inl x)).left := by
    intro x
    change r x = r (l.symm (l x))
    rw [l.symm_apply_apply]
  refine ⟨w,hw,?_,fun x => centralizes_all hb hn a (l.symm x)⟩
  intro g x
  obtain ⟨y,rfl⟩ := l.surjective x
  let z := a.symm (inr g)
  have he : a z = inr g := a.apply_symm_apply _
  have ht := left_conj hb hn a z y
  rw [he,right_inr] at ht
  change w (diagonal n ρ g (leftMap hb hn a y)) = g * w (a (inl y)).left * g⁻¹
  rw [← ht, ← hw]
  change w (a (inl (diagonal n ρ z.right y))).left = _
  rw [← hw, ← conjl, map_mul, map_mul, map_inv, he]
  simp

def KernelCenter (ρ : G →* MulAut V) (i : V →* G) : Prop :=
  ∀ y, ρ y = 1 → (∀ t, ρ t = 1 → t * y = y * t) → ∃ v, i v = y

theorem graph [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b) (hc : KernelCenter ρ i)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) :
    ∃ w : (Fin n → V) →* V, (∀ x, (a (inl x)).right = i (w (a (inl x)).left)) ∧
      ∀ g x, w (diagonal n ρ g x) = ρ g (w x) := by
  obtain ⟨u,hu,he,ht⟩ := raw_graph hb hi hn a
  have hm : ∀ x, ∃ v, i v = u x := by
    intro x
    apply hc _ (ht _)
    intro t h
    have heq : diagonal n ρ t x = x := by
      ext j
      change ρ t (x j) = x j
      rw [h]; rfl
    exact mul_inv_eq_iff_eq_mul.mp ((he t x).symm.trans (congrArg u heq))
  choose w hw using hm
  let r : (Fin n → V) →* V :=
    { toFun := w
      map_one' := hi.inj (by rw [hw, map_one, map_one])
      map_mul' := fun x y => hi.inj (by rw [hw, map_mul, map_mul, hw, hw]) }
  refine ⟨r,fun x => (hu x).trans (hw _).symm,?_⟩
  intro g x
  apply hi.inj
  change i (w _) = i (ρ g (w x))
  rw [hw, he, ← hi.eqv, hw]

end Tower.Graph

-- Variable
/-! # Automorphisms of the variable group -/

namespace Tower.Variable
open Cohom Tower.Graph Shear SemidirectProduct Subgroup
variable {ι G : Type} [DecidableEq ι] [Fintype ι] [Group G] [Finite G]
variable {σ : G →* MulAut (V ι)} {n : ℕ}

structure Input (n : ℕ) (σ : G →* MulAut (V ι)) where
  data : Data (diagonal n σ) σ
  hd : 4 ≤ Fintype.card ι
  hn : 4 ≤ n
  act : ActionHyp σ
  comm : KernelCommutator σ data.i
  cent : ∀ y ∈ center G, y = 1 ∨ y = data.i b
  kc : KernelCenter σ data.i

variable (d : Input n σ)

omit [Finite G] in
theorem Input.vanish (q : G → (Fin n → V ι))
    (hq : ∀ g h, q (g*h) = q g * diagonal n σ g (q h)) (v : V ι) :
    q (d.data.i v) = 1 := by
  funext l
  exact restriction_zero d.hd d.act d.data d.comm (fun g => q g l)
    (fun g h => congrFun (hq g h) l) v

omit [Finite G] in
theorem Input.fixes (α : MulAut (H n σ)) :
    α (inr (d.data.i b)) = inr (d.data.i b) :=
  fixed_involution (socle d.act) (embedded d.data d.comm d.cent)
    (le_trans (by decide : 2 ≤ 4) d.hn) α

theorem Input.exhaust (α : MulAut (H n σ)) :
    ∃ (w : rows (diagonal n σ) σ) (a : MulAut (Fin n → V ι)) (η : MulAut G)
      (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ (η g) (a x))
      (q : cocycles (diagonal n σ) d.data.i),
      α = s d.data w * lift (diagonal n σ) a η ha * t (diagonal n σ) d.data.i q := by
  apply factor d.data α d.vanish
  exact graph (socle d.act) (embedded d.data d.comm d.cent) d.kc
    (le_trans (by decide : 2 ≤ 4) d.hn) α

omit [Finite G] [Fintype ι] [DecidableEq ι] in
theorem diag_one (hn : 0 < n) (g : G) :
    diagonal n σ g = 1 ↔ σ g = 1 := by
  constructor
  · intro h; apply MulEquiv.ext; intro v
    exact congrFun (DFunLike.congr_fun h (fun _ => v)) ⟨0,hn⟩
  · intro h
    apply MulEquiv.ext; intro x; funext j
    change σ g (x j) = x j
    rw [h]; rfl

omit [Finite G] in
theorem Input.center_kernel (x : G) : x ∈ d.data.i.range ↔
    diagonal n σ x = 1 ∧ ∀ g : G, diagonal n σ g = 1 → x * g = g * x := by
  have hn := (by omega : 0 < 4).trans_le d.hn
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨d.data.trivial v,?_⟩
    intro g hg
    have hh := d.data.equiv g v
    rw [(diag_one hn g).mp hg, MulAut.one_apply] at hh
    exact (mul_inv_eq_iff_eq_mul.mp hh.symm).symm
  · rintro ⟨hx,h⟩
    exact d.kc x ((diag_one hn x).mp hx)
      (fun g hg => (h g ((diag_one hn g).mpr hg)).symm)

theorem Input.exhaust_stabilizer (α : MulAut (H n σ)) :
    ∃ (w : rows (diagonal n σ) σ) (a : MulAut (Fin n → V ι)) (η : MulAut G)
      (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ (η g) (a x))
      (q : cocycles (diagonal n σ) d.data.i),
      (∀ x, η x ∈ d.data.i.range ↔ x ∈ d.data.i.range) ∧
      α = s d.data w * lift (diagonal n σ) a η ha * t (diagonal n σ) d.data.i q := by
  obtain ⟨w,a,η,ha,q,he⟩ := d.exhaust α
  exact ⟨w,a,η,ha,q, preserve d.data a η ha d.center_kernel,he⟩

/-- Packaging the two-element fixed line as an equivalence. -/
noncomputable def twoEquiv {T : Type} [One T] {x : T} (hn : x ≠ 1) (P : T → Prop)
    (h1 : P 1) (hx : P x) (h : ∀ y, P y → y = 1 ∨ y = x) :
    Bool ≃ { y // P y } := by
  classical
  exact {
    toFun := fun t => if t then ⟨x,hx⟩ else ⟨1,h1⟩
    invFun := fun y => decide (y.val = x)
    left_inv := by intro t; cases t <;> simp [Ne.symm hn]
    right_inv := by
      rintro ⟨y,hy⟩
      rcases h y hy with he | he <;> subst y <;> simp [Ne.symm hn] }

omit [Finite G] in
theorem Input.center_order (d : Input n σ) :
    Nat.card (center (H n σ)) = 2^(n+1) := by
  have hb := socle d.act
  have hne : d.data.i b ≠ 1 := fun he =>
    hb.nonzero (d.data.inj (he.trans (map_one _).symm))
  apply center_size
  · rintro ⟨z,hz⟩
    change σ z = 1
    rcases d.cent z hz with rfl | rfl
    · exact map_one _
    · exact d.data.trivialB _
  · let e := twoEquiv hb.nonzero (fun v => ∀ g, σ g v = v)
      (fun g => map_one _) hb.fixed hb.unique
    exact (Nat.card_congr e).symm.trans (by simp)
  · have hz : d.data.i b ∈ center G := by
      rw [mem_center_iff]
      intro g
      apply mul_inv_eq_iff_eq_mul.mp
      rw [← d.data.equiv, hb.fixed]
    let e := twoEquiv hne (fun z => z ∈ center G) (center G).one_mem hz d.cent
    exact (Nat.card_congr e).symm.trans (by simp)

omit [Finite G] in
theorem Input.center_exponent (d : Input n σ) (z : center (H n σ)) : z^2 = 1 := by
  let u := z.val
  have hu (x : H n σ) : x * u = u * x := mem_center_iff.mp z.property x
  have hr : u.right ∈ center G := mem_center_iff.mpr fun g =>
    congrArg SemidirectProduct.right (hu (inr g))
  have ht : σ u.right = 1 := by
    rcases d.cent _ hr with h | h
    · rw [h,map_one]
    · rw [h,d.data.trivialB]
  have twice (x : V ι) : x * x = 1 := by
    apply Multiplicative.toAdd.injective
    change x.toAdd + x.toAdd = 0
    have hh : (2 : F) = 0 := by decide
    rw [← two_smul F, hh, zero_smul]
  apply Subtype.ext
  change u ^ 2 = 1
  rw [pow_two]
  apply SemidirectProduct.ext
  · funext l
    change u.left l * σ u.right (u.left l) = 1
    rw [ht,MulAut.one_apply,twice]
  · change u.right * u.right = 1
    rcases d.cent _ hr with h | h
    · simp [h]
    · rw [h, ← map_mul, twice, map_one]

end Tower.Variable

-- Linear
/-! # The binary tensor action -/

namespace Tower.Linear
open Tower.Cohom Matrix

variable {ι C D : Type} [Fintype ι] [CommGroup C] [CommGroup D]

def mask (a : F) (c : C) : C := if a = 0 then 1 else c

def dot (w : Vec ι) (v : ι → C) : C := ∏ j, mask (w j) (v j)

@[simp] theorem dot_zero (v : ι → C) : dot 0 v = 1 := by simp [dot, mask]
@[simp] theorem dot_one (w : Vec ι) : dot w (1 : ι → C) = 1 := by simp [dot, mask]

theorem dot_mul (w : Vec ι) (v u : ι → C) : dot w (v * u) = dot w v * dot w u := by
  unfold dot
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j = 0 <;> simp [mask, h]

theorem dot_natural (f : C →* D) (w : Vec ι) (v : ι → C) :
    f (dot w v) = dot w (fun i => f (v i)) := by
  unfold dot
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j = 0 <;> simp [mask, h]

variable (hC : ∀ c : C, c*c=1) (hD : ∀ d : D, d*d=1)

private theorem binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

include hC in
theorem mask_add (a b : F) (c : C) :
    mask (a+b) c = mask a c * mask b c := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [mask, CharTwo.add_self_eq_zero, hC]

include hC in
theorem dot_add (w z : Vec ι) (v : ι → C) : dot (w + z) v = dot w v * dot z v := by
  simp only [dot, Pi.add_apply, mask_add hC, Finset.prod_mul_distrib]

include hC in
omit [Fintype ι] in
theorem mask_sum (s : Finset ι) (f : ι → F) (c : C) :
    mask (∑ i ∈ s, f i) c = ∏ i ∈ s, mask (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mask]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, mask_add hC, ih]

/-- The action of an arbitrary square matrix, before restricting to units. -/
def applyMat (m : Matrix ι ι F) (v : ι → C) : ι → C := fun i => dot (m i) v

theorem applyMat_mul (m : Matrix ι ι F) (v u : ι → C) :
    applyMat m (v*u) = applyMat m v * applyMat m u :=
  funext fun i => dot_mul (m i) v u

include hC in
/-- Moving a matrix from the vector to the row transposes it. -/
theorem transpose_dot (m : Matrix ι ι F) (w : Vec ι) (v : ι → C) :
    dot w (applyMat m v) = dot (mᵀ *ᵥ w) v := by
  change (∏ j, mask (w j) (∏ i, mask (m j i) (v i))) =
    ∏ i, mask (∑ j, m j i * w j) (v i)
  simp only [mask_sum hC]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j = 0
  · simp [h, mask]
  · have ho := (binary (w j)).resolve_left h
    simp [ho, mask]

include hC in
theorem applyMat_comp (m n : Matrix ι ι F) (v : ι → C) :
    applyMat (m*n) v = applyMat m (applyMat n v) := by
  funext i
  change dot ((m*n) i) v = dot (m i) (applyMat n v)
  rw [transpose_dot hC]
  congr 1
  funext j
  change (∑ k, m i k * n k j) = ∑ k, n k j * m i k
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable [DecidableEq ι]

theorem applyMat_one (v : ι → C) : applyMat 1 v = v := by
  funext i
  change (∏ j, mask ((1 : Matrix ι ι F) i j) (v j)) = _
  rw [← Fintype.prod_ite_eq i v]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i = j <;> simp [Matrix.one_apply, mask, h]

/-- The tensor representation on a power of C. -/
def tensor : G₂ ι →* MulAut (ι → C) where
  toFun g :=
    { toFun := applyMat g.val
      invFun := applyMat (g⁻¹).val
      left_inv v := by rw [← applyMat_comp hC, ← Units.val_mul, inv_mul_cancel, Units.val_one, applyMat_one]
      right_inv v := by rw [← applyMat_comp hC, ← Units.val_mul, mul_inv_cancel, Units.val_one, applyMat_one]
      map_mul' := applyMat_mul _ }
  map_one' := MulEquiv.ext applyMat_one
  map_mul' g k := MulEquiv.ext (applyMat_comp hC g.val k.val)

theorem tensor_apply (g : G₂ ι) (v : ι → C) (i : ι) :
    tensor hC g v i = dot (g.val i) v := rfl

theorem tensor_natural (f : C →* D) (g : G₂ ι) (v : ι → C) :
    (fun i => f (tensor hC g v i)) = tensor hD g (fun i => f (v i)) :=
  funext fun i => dot_natural f (g.val i) v

theorem dot_invariant (g : G₂ ι) (w : Vec ι) (v : ι → C) :
    dot (act (twist g) w) (tensor hC g v) = dot w v := by
  change dot ((g⁻¹).valᵀ *ᵥ w) (applyMat g.val v) = _
  rw [transpose_dot hC, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]

@[simp] theorem dot_single (i : ι) (v : ι → C) :
    dot (Pi.single i 1) v = v i := by
  unfold dot
  rw [← Fintype.prod_ite_eq' i v]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i <;> simp [mask, h]

theorem dot_mulSingle (w : Vec ι) (i : ι) (c : C) :
    dot w (Pi.mulSingle i c) = mask (w i) c := by
  unfold dot
  rw [← Fintype.prod_ite_eq' i (fun j => mask (w j) c)]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i <;> simp [mask, h]

theorem tensor_tr (i j : ι) (hij : i ≠ j) (v : ι → C) (k : ι) :
    tensor hC (tr i j hij) v k = v k * if k = i then v j else 1 := by
  have row : (tr i j hij).val k = Pi.single k (1 : F) +
      if k = i then Pi.single j 1 else 0 := by
    funext l
    change Matrix.transvection i j (1 : F) k l = _
    by_cases hki : k = i <;>
      simp [Matrix.transvection, Matrix.one_apply, Matrix.single, Pi.single_apply,
        hki, eq_comm]
    exact fun h => (hki h.symm).elim
  rw [tensor_apply, row, dot_add hC, dot_single]
  by_cases hki : k = i <;> simp [hki]

theorem tensor_tr_vec (i j : ι) (hij : i ≠ j) (v : ι → C) :
    tensor hC (tr i j hij) v = v * Pi.mulSingle i (v j) := by
  funext k
  rw [tensor_tr, Pi.mul_apply, Pi.mulSingle_apply]

theorem tensor_fixed (hd : 4 ≤ Fintype.card ι) (v : ι → C)
    (hv : ∀ g, tensor hC g v = v) : v = 1 := by
  funext j
  obtain ⟨i,hij,_⟩ := fourth hd j j j
  have he := congrFun (hv (tr i j hij)) i
  rw [tensor_tr, if_pos rfl] at he
  exact mul_eq_left.mp he

theorem coord_prod (v : ι → C) : v = ∏ i, Pi.mulSingle i (v i) := by
  funext k
  simp [Finset.prod_apply, Pi.mulSingle_apply]

/-- A homomorphism invariant under all substitutions on the tensor power vanishes. -/
theorem tensor_coinvariant {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι)
    (f : (ι → C) →* E) (hf : ∀ g v, f (tensor hC g v) = f v) :
    ∀ v, f v = 1 := by
  have basis (i : ι) (c : C) : f (Pi.mulSingle i c) = 1 := by
    obtain ⟨j,hji,_⟩ := fourth hd i i i
    have a := hf (tr i j hji.symm) (Pi.mulSingle j c)
    rw [tensor_tr_vec, Pi.mulSingle_eq_same, map_mul] at a
    exact mul_eq_left.mp a
  intro v
  rw [coord_prod v]
  suffices ∀ s : Finset ι, f (∏ i ∈ s, Pi.mulSingle i (v i)) = 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, map_mul, basis, ih, one_mul]

/-- Multiplicative crossed maps for the tensor representation. -/
def Cross (q : G₂ ι → ι → C) : Prop :=
  ∀ g h, q (g*h) = q g * tensor hC g (q h)

variable {q : G₂ ι → ι → C}
variable {hC}

theorem Cross.support (hq : Cross hC q) (hd : 4 ≤ Fintype.card ι)
    {i j l : ι} (hij : i ≠ j) (hli : l ≠ i) : q (tr i j hij) l = 1 := by
  obtain ⟨k,hki,hkj,hkl⟩ := fourth hd i j l
  have a := congrFun (congrArg q (tr_comm hij hkl hkj.symm hli)) k
  simp only [hq _ _, Pi.mul_apply, tensor_tr, if_neg hki, mul_one, ite_true] at a
  rw [mul_comm (q (tr i j hij) k), ← mul_assoc] at a
  exact mul_eq_left.mp a.symm

theorem Cross.coeff (hq : Cross hC q) (hd : 4 ≤ Fintype.card ι)
    {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) :
    q (tr i k hik) i = q (tr j k hjk) j := by
  by_cases hij : i = j
  · subst j; rfl
  have a := congrFun (congrArg q (tr_relation hij hjk hik)) i
  simp only [hq _ _, Pi.mul_apply, tensor_tr, if_neg hij, ite_true,
    hq.support hd hij hik.symm, hq.support hd hjk hij, mul_one, one_mul] at a
  exact mul_left_cancel ((mul_comm _ _).trans a.symm)

/-- The tensor representation has trivial first cohomology in every dimension at least four. -/
theorem Cross.principal (hq : Cross hC q) (hd : 4 ≤ Fintype.card ι) :
    ∃ v : ι → C, ∀ g : G₂ ι, q g = tensor hC g v * v⁻¹ := by
  have ex (j : ι) : ∃ i, i ≠ j := by
    obtain ⟨i, h, _⟩ := fourth hd j j j
    exact ⟨i, h⟩
  choose r hr using ex
  let v : ι → C := fun j => q (tr (r j) j (hr j)) (r j)
  refine ⟨v, ?_⟩
  have hrule : ∀ g, q g * v = tensor hC g v := by
    apply induction_tr
    · have a := hq 1 1
      simp at a
      simp [a]
    · intro i j hij
      funext k
      by_cases hki : k = i
      · subst k
        rw [Pi.mul_apply, tensor_tr, if_pos rfl, hq.coeff hd hij (hr j), mul_comm]
      · rw [Pi.mul_apply, tensor_tr, if_neg hki, hq.support hd hij hki, one_mul, mul_one]
    · intro g h hg hh
      rw [hq, map_mul, MulAut.mul_apply, ← hh, map_mul, ← hg, mul_right_comm, mul_comm]
  exact fun g => eq_mul_inv_iff_mul_eq.mpr (hrule g)

theorem Cross.unique (hd : 4 ≤ Fintype.card ι) {u v : ι → C}
    (hu : ∀ g, q g = tensor hC g u * u⁻¹) (hv : ∀ g, q g = tensor hC g v * v⁻¹) : u = v := by
  apply mul_inv_eq_one.mp
  apply tensor_fixed hC hd
  intro g
  rw [map_mul, map_inv, ← eq_mul_inv_iff_mul_eq.mp (hu g), ← eq_mul_inv_iff_mul_eq.mp (hv g),
    _root_.mul_inv_rev]
  simp [mul_assoc, mul_comm]

/-! ## Equivariant maps of powers -/

variable (hC)

/-- Coefficient of a homomorphism on a fixed coordinate. -/
def coeff (f : (ι → C) →* (ι → D)) (i : ι) : C →* D where
  toFun c := f (Pi.mulSingle i c) i
  map_one' := by rw [Pi.mulSingle_one, map_one]; rfl
  map_mul' c d := by rw [Pi.mulSingle_mul, map_mul]; rfl

theorem tensor_coeff (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD g (f v)) {i j : ι} (hij : i ≠ j) (v : ι → C) :
    coeff f i (v j) = f v j := by
  have h := hf (tr i j hij) v
  rw [tensor_tr_vec, map_mul, tensor_tr_vec] at h
  have a := congrFun (mul_left_cancel h) i
  rw [Pi.mulSingle_eq_same] at a
  exact a

/-- Any intertwining group homomorphism acts by the same coefficient on each coordinate. -/
theorem tensor_hom (hd : 4 ≤ Fintype.card ι) (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD g (f v)) :
    ∃! d : C →* D, ∀ v i, f v i = d (v i) := by
  have ex : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k⟩ := ex
  refine ⟨coeff f k, ?_, ?_⟩
  · intro v j
    obtain ⟨i,hik,hij,_⟩ := fourth hd k j j
    have a := tensor_coeff hC hD f hf hik (Pi.mulSingle k (v j))
    rw [Pi.mulSingle_eq_same] at a
    exact (tensor_coeff hC hD f hf hij v).symm.trans a
  · intro d h
    apply MonoidHom.ext
    intro c
    have a := h (Pi.mulSingle k c) k
    rw [Pi.mulSingle_eq_same] at a
    exact a.symm

/-- The coefficient of an intertwining isomorphism is itself an isomorphism. -/
theorem tensor_iso (hd : 4 ≤ Fintype.card ι) (f : (ι → C) ≃* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD g (f v)) :
    ∃! d : C ≃* D, ∀ v i, f v i = d (v i) := by
  obtain ⟨d,hd',_⟩ := tensor_hom hC hD hd f.toMonoidHom hf
  change ∀ v i, f v i = d (v i) at hd'
  have ex : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k⟩ := ex
  have bij : Function.Bijective d := by
    constructor
    · intro c e h
      have eq : f (fun _ => c) = f (fun _ => e) := by
        funext i; rw [hd', hd', h]
      exact congrFun (f.injective eq) k
    · intro y
      obtain ⟨v,hv⟩ := f.surjective (fun _ => y)
      exact ⟨v k, (hd' v k).symm.trans (congrFun hv k)⟩
  refine ⟨MulEquiv.ofBijective d bij, hd', ?_⟩
  intro e he
  apply MulEquiv.ext
  intro c
  exact (he (fun _ => c) k).symm.trans (hd' (fun _ => c) k)

/-- Intertwiners from a natural tensor module into a contragredient one vanish. -/
theorem tensor_to_dual_zero (hd : 4 ≤ Fintype.card ι) (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD (twist g) (f v)) : ∀ v, f v = 1 := by
  have basis (k : ι) (c : C) : f (Pi.mulSingle k c) = 1 := by
    funext i
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    have h := hf (tr i j hji.symm) (Pi.mulSingle k c)
    rw [twist_tr, tensor_tr_vec, Pi.mulSingle_eq_of_ne hjk, Pi.mulSingle_one, mul_one] at h
    have a := congrFun h j
    rw [tensor_tr, if_pos rfl] at a
    exact mul_eq_left.mp a.symm
  intro v
  rw [coord_prod v, map_prod]
  exact Finset.prod_eq_one fun i _ => basis i (v i)

/-- Intertwiners in the opposite direction vanish as well. -/
theorem tensor_from_dual_zero (hd : 4 ≤ Fintype.card ι) (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC (twist g) v) = tensor hD g (f v)) : ∀ v, f v = 1 :=
  tensor_to_dual_zero hC hD hd f (fun g v => by simpa using hf (twist g) v)

open Multiplicative
/-! ## Binary coefficient and the contragredient summand -/

theorem binary_exp (x : Multiplicative F) : x*x = 1 :=
  toAdd.injective (CharTwo.add_self_eq_zero (toAdd x))

/-- Moving the multiplicative type tag through a product. -/
def binaryCoords : Multiplicative (Vec ι) ≃* (ι → Multiplicative F) where
  toFun w i := ofAdd (w.toAdd i)
  invFun v := ofAdd (fun i => (v i).toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

omit [DecidableEq ι] in
theorem dot_binary (w : Vec ι) (v : Vec ι) :
    dot w (binaryCoords (ofAdd v)) = ofAdd (∑ i, w i * v i) := by
  unfold dot
  rw [ofAdd_sum]
  apply Finset.prod_congr rfl
  intro i _
  have bin : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases bin (w i) with h|h <;> simp [h, mask]
  rfl

theorem tensor_binary (g : G₂ ι) (w : Multiplicative (Vec ι)) :
    binaryCoords (ofAdd (act g w.toAdd)) = tensor binary_exp g (binaryCoords w) := by
  funext i
  exact (dot_binary (g.val i) w.toAdd).symm

include hC in
theorem tensor_pure (g : G₂ ι) (x : Vec ι) (c : C) :
    tensor hC g (fun i => mask (x i) c) = fun i => mask (act g x i) c := by
  funext j
  change (∏ i, mask (g.val j i) (mask (x i) c)) = mask (∑ i, g.val j i * x i) c
  rw [mask_sum hC]
  apply Finset.prod_congr rfl
  intro i _
  have bin : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases bin (g.val j i) with h|h <;> simp [h, mask]

/-- A row transforms by the inverse transpose. This formula avoids requiring
a separate parabolic group in the statements on the two linear summands. -/
def onRow (g : G₂ ι) (w : Multiplicative (Vec ι)) : Multiplicative (Vec ι) :=
  ofAdd (act (twist g) w.toAdd)

@[simp] theorem onRow_one (g : G₂ ι) : onRow g 1 = 1 := by
  apply binaryCoords.injective
  unfold onRow
  rw [tensor_binary, map_one, map_one]

theorem tensor_to_row_zero (hd : 4 ≤ Fintype.card ι)
    (f : (ι → C) →* Multiplicative (Vec ι))
    (hf : ∀ g v, f (tensor hC g v) = onRow g (f v)) : ∀ v, f v = 1 := by
  let a := binaryCoords.toMonoidHom.comp f
  have ha (g : G₂ ι) (v : ι → C) : a (tensor hC g v) = tensor binary_exp (twist g) (a v) := by
    change binaryCoords (f (tensor hC g v)) = _
    rw [hf, onRow, tensor_binary]
    rfl
  intro v
  apply binaryCoords.injective
  rw [map_one]
  exact tensor_to_dual_zero hC binary_exp hd a ha v

theorem row_to_tensor_zero (hd : 4 ≤ Fintype.card ι)
    (f : Multiplicative (Vec ι) →* (ι → C))
    (hf : ∀ g w, f (onRow g w) = tensor hC g (f w)) : ∀ w, f w = 1 := by
  let a := f.comp binaryCoords.symm.toMonoidHom
  have ha (g : G₂ ι) (v : ι → Multiplicative F) :
      a (tensor binary_exp (twist g) v) = tensor hC g (a v) := by
    obtain ⟨w, rfl⟩ := binaryCoords.surjective v
    rw [← tensor_binary]
    exact hf g w
  intro w
  exact tensor_from_dual_zero binary_exp hC hd a ha (binaryCoords w)

theorem row_rigid (hd : 4 ≤ Fintype.card ι) (f : Multiplicative (Vec ι) →* Multiplicative (Vec ι))
    (hinj : Function.Injective f)
    (hf : ∀ g w, f (onRow g w) = onRow g (f w)) : ∀ w, f w = w := by
  let a : Vec ι →+ Vec ι :=
    { toFun x := toAdd (f (ofAdd x))
      map_zero' := map_one f
      map_add' := map_mul f }
  obtain ⟨c,hc⟩ := dual_scalar hd a fun g x => congrArg toAdd (hf g (ofAdd x))
  have bin : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases bin c with h|h
  · intro w
    apply hinj
    have hz (x : Multiplicative (Vec ι)) : f x = 1 := by
      apply toAdd.injective
      funext j
      change a x.toAdd j = 0
      rw [hc, h, zero_mul]
    rw [hz, hz]
  · intro w
    apply toAdd.injective
    funext j
    change a w.toAdd j = w.toAdd j
    rw [hc, h, one_mul]

/-- The linear step of the normalization lemma. On the quotient by the image
of the commutator map, every equivariant isomorphism acts by the coefficient
isomorphism on the tensor coordinates and fixes every row. -/
theorem block_iso (hd : 4 ≤ Fintype.card ι)
    (f : (ι → C) × Multiplicative (Vec ι) ≃* (ι → D) × Multiplicative (Vec ι))
    (hf : ∀ g v w, f (tensor hC g v, onRow g w) =
        (tensor hD g (f (v,w)).1, onRow g (f (v,w)).2)) :
    ∃! d : C ≃* D, ∀ v w, f (v,w) = (fun i => d (v i), w) := by
  let W := Multiplicative (Vec ι)
  let a : (ι → C) →* (ι → D) := (MonoidHom.fst _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inl _ _))
  let b : W →* (ι → D) := (MonoidHom.fst _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inr _ _))
  let c : (ι → C) →* W := (MonoidHom.snd _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inl _ _))
  let r : W →* W := (MonoidHom.snd _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inr _ _))
  have hL (g : G₂ ι) (v : ι → C) :
      f (tensor hC g v, 1) = (tensor hD g (f (v,1)).1, onRow g (f (v,1)).2) := by
    simpa only [onRow_one] using hf g v 1
  have hR (g : G₂ ι) (w : W) :
      f (1, onRow g w) = (tensor hD g (f (1,w)).1, onRow g (f (1,w)).2) := by
    simpa only [map_one] using hf g 1 w
  have hb := row_to_tensor_zero hD hd b (fun g w => congrArg Prod.fst (hR g w))
  have hc := tensor_to_row_zero hC hd c (fun g v => congrArg Prod.snd (hL g v))
  have dec (v : ι → C) (w : W) : f (v,w) = (a v, r w) := by
    have hh : (v,w) = ((v,1) : (ι → C) × W) * (1,w) := by simp
    rw [hh, map_mul]
    change (a v, c v) * (b w, r w) = _
    rw [hb, hc]
    simp
  have hai : Function.Injective a := by
    intro u v he
    have : f (u,1) = f (v,1) := by rw [dec, dec, he]
    exact congrArg Prod.fst (f.injective this)
  have has : Function.Surjective a := by
    intro y
    obtain ⟨⟨x,w⟩, hx⟩ := f.surjective (y,1)
    rw [dec] at hx
    exact ⟨x, congrArg Prod.fst hx⟩
  have hri : Function.Injective r := by
    intro u v he
    have : f (1,u) = f (1,v) := by rw [dec, dec, he]
    exact congrArg Prod.snd (f.injective this)
  have hr := row_rigid hd r hri (fun g w => congrArg Prod.snd (hR g w))
  obtain ⟨d,hd',hu⟩ := tensor_iso hC hD hd (MulEquiv.ofBijective a ⟨hai,has⟩)
    (fun g v => congrArg Prod.fst (hL g v))
  change ∀ v i, a v i = d (v i) at hd'
  refine ⟨d, ?_, ?_⟩
  · intro v w
    rw [dec, hr]
    exact Prod.ext (funext (hd' v)) rfl
  · intro e he
    apply hu
    intro v i
    exact congrFun (congrArg Prod.fst (he v 1)) i

theorem row_fixed (hd : 4 ≤ Fintype.card ι) (w : Multiplicative (Vec ι))
    (hw : ∀ g, onRow g w = w) : w = 1 := by
  apply binaryCoords.injective
  rw [map_one]
  apply tensor_fixed binary_exp hd
  intro g
  rw [← tensor_binary, ← twist_twist g]
  exact congrArg binaryCoords (hw (twist g))

theorem row_coinvariant {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι)
    (f : Multiplicative (Vec ι) →* E) (hf : ∀ g w, f (onRow g w) = f w) :
    ∀ w, f w = 1 := by
  let a := f.comp binaryCoords.symm.toMonoidHom
  have ha (g : G₂ ι) (v : ι → Multiplicative F) : a (tensor binary_exp g v) = a v := by
    obtain ⟨w, rfl⟩ := binaryCoords.surjective v
    rw [← tensor_binary, ← twist_twist g]
    exact hf (twist g) w
  intro w
  exact tensor_coinvariant binary_exp hd a ha (binaryCoords w)

theorem row_crossed (hd : 4 ≤ Fintype.card ι)
    (q : G₂ ι → Multiplicative (Vec ι)) (hq : ∀ g k, q (g*k) = q g * onRow g (q k)) :
    ∃! w, ∀ g, q g = onRow g w * w⁻¹ := by
  let a : G₂ ι → Vec ι := fun g => (q g).toAdd
  have ha (g k : G₂ ι) : a (g*k) = a g + act (twist g) (a k) :=
    congrArg toAdd (hq g k)
  obtain ⟨w,hw⟩ := dual_principal hd ha
  have h (g : G₂ ι) : q g = onRow g (ofAdd w) * (ofAdd w)⁻¹ := by
    apply toAdd.injective
    exact (hw g).trans (sub_eq_add_neg _ _)
  refine ⟨ofAdd w, h, ?_⟩
  intro v hv
  apply mul_inv_eq_one.mp
  apply row_fixed hd
  intro g
  have hmul : onRow g (v * (ofAdd w)⁻¹) = onRow g v * (onRow g (ofAdd w))⁻¹ := by
    apply toAdd.injective
    change act (twist g) (v.toAdd + -w) = act (twist g) v.toAdd + -act (twist g) w
    rw [act_add]
    simp only [act, Matrix.mulVec_neg]
  rw [hmul, ← eq_mul_inv_iff_mul_eq.mp (hv g), ← eq_mul_inv_iff_mul_eq.mp (h g),
    _root_.mul_inv_rev]
  simp [mul_assoc, mul_comm]

/-- In the normalization calculation, the displacement modulo the image of
the commutator map has a unique conjugating vector in the two summands. -/
theorem block_principal (hd : 4 ≤ Fintype.card ι)
    (q : G₂ ι → (ι → C) × Multiplicative (Vec ι))
    (hq : ∀ g k, q (g*k) = q g * (tensor hC g (q k).1, onRow g (q k).2)) :
    ∃! p : (ι → C) × Multiplicative (Vec ι),
      ∀ g, q g = (tensor hC g p.1, onRow g p.2) * p⁻¹ := by
  have hc : Cross hC (fun g => (q g).1) := fun g k => congrArg Prod.fst (hq g k)
  obtain ⟨v,hv⟩ := hc.principal hd
  obtain ⟨w,hw,hu⟩ := row_crossed hd (fun g => (q g).2)
    (fun g k => congrArg Prod.snd (hq g k))
  refine ⟨(v,w), fun g => Prod.ext (hv g) (hw g), ?_⟩
  intro p hp
  apply Prod.ext
  · exact Cross.unique hd (fun g => congrArg Prod.fst (hp g)) hv
  · exact hu p.2 (fun g => congrArg Prod.snd (hp g))

end Tower.Linear

-- Construction
/-! # The auxiliary group with a linear action -/
namespace Tower.Construction
open Cohom Linear Multiplicative SemidirectProduct

/-- The compatibility conditions on the middle group and its coefficient module. -/
structure Datum (M C : Type) [Group M] [CommGroup C] where
  exp : ∀ c : C, c*c=1
  ρ : M →* MulAut C
  j : C →* M
  equiv : ∀ m c, j (ρ m c) = m * j c * m⁻¹
  trivial : ∀ c, ρ (j c) = 1

variable {ι M C : Type} [Group M] [CommGroup C]

/-- The middle group acts on the coefficient of every coordinate. -/
def baseAct (ι : Type) (d : Datum M C) : M →* MulAut (ι → C) where
  toFun m := {
    toFun x i := d.ρ m (x i)
    invFun x i := (d.ρ m).symm (x i)
    left_inv x := funext fun _ => (d.ρ m).symm_apply_apply _
    right_inv x := funext fun _ => (d.ρ m).apply_symm_apply _
    map_mul' x y := funext fun _ => map_mul _ _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    funext i
    change d.ρ 1 (x i) = x i
    rw [map_one]; rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    funext i
    change d.ρ (g*h) (x i) = d.ρ g (d.ρ h (x i))
    rw [map_mul]; rfl

variable (d : Datum M C)

@[simp] theorem baseAct_apply (m : M) (x : ι → C) (i : ι) :
    baseAct ι d m x i = d.ρ m (x i) := rfl

@[simp] theorem baseAct_j (ι : Type) (c : C) : baseAct ι d (d.j c) = 1 := by
  apply MulEquiv.ext
  intro x
  funext i
  rw [baseAct_apply, d.trivial]; rfl

abbrev Base (ι : Type) (d : Datum M C) := (ι → C) ⋊[baseAct ι d] M
abbrev W (ι : Type) := Multiplicative (Vec ι)

variable [Fintype ι] [DecidableEq ι]

@[simp] theorem twist_identity : twist (1 : G₂ ι) = 1 := by
  apply Units.ext
  change ((1 : G₂ ι)⁻¹).val.transpose = _
  rw [inv_one, Units.val_one, Matrix.transpose_one]

/-- The contragredient action on binary rows. -/
def dual (ι : Type) [Fintype ι] [DecidableEq ι] : G₂ ι →* MulAut (W ι) where
  toFun k := {
    toFun w := ofAdd (act (twist k) w.toAdd)
    invFun w := ofAdd (act (twist k⁻¹) w.toAdd)
    left_inv w := by
      change ofAdd (act (twist k⁻¹) (act (twist k) w.toAdd)) = w
      rw [← act_mul, ← twist_mul, inv_mul_cancel, twist_identity, act_one]; rfl
    right_inv w := by
      change ofAdd (act (twist k) (act (twist k⁻¹) w.toAdd)) = w
      rw [← act_mul, ← twist_mul, mul_inv_cancel, twist_identity, act_one]; rfl
    map_mul' w v := congrArg ofAdd (act_add (twist k) w.toAdd v.toAdd) }
  map_one' := by
    apply MulEquiv.ext
    intro w
    change ofAdd (act (twist (1 : G₂ ι)) w.toAdd) = w
    rw [twist_identity, act_one]; rfl
  map_mul' k l := by
    apply MulEquiv.ext
    intro w
    change ofAdd (act (twist (k*l)) w.toAdd) = _
    rw [twist_mul, act_mul]; rfl

@[simp] theorem dual_apply (k : G₂ ι) (w : W ι) :
    (dual ι k w).toAdd = act (twist k) w.toAdd := rfl

abbrev Parabolic (ι : Type) [Fintype ι] [DecidableEq ι] := W ι ⋊[dual ι] G₂ ι

omit [DecidableEq ι] in
theorem dot_baseAct (m : M) (w : Vec ι) (v : ι → C) :
    dot w (baseAct ι d m v) = d.ρ m (dot w v) :=
  (dot_natural (d.ρ m).toMonoidHom w v).symm

/-- The row action fixes the middle group M pointwise. On the tensor space
it adds the image under j of the contraction with the row. -/
def rowAct : W ι →* MulAut (Base ι d) where
  toFun w := {
    toFun x := ⟨x.left, d.j (dot w.toAdd x.left) * x.right⟩
    invFun x := ⟨x.left, (d.j (dot w.toAdd x.left))⁻¹ * x.right⟩
    left_inv x := SemidirectProduct.ext rfl (inv_mul_cancel_left _ _)
    right_inv x := SemidirectProduct.ext rfl (mul_inv_cancel_left _ _)
    map_mul' x y := by
      apply SemidirectProduct.ext
      · change x.left * baseAct ι d x.right y.left =
          x.left * baseAct ι d (d.j (dot w.toAdd x.left) * x.right) y.left
        rw [map_mul, baseAct_j, one_mul]
      · change d.j (dot w.toAdd (x.left * baseAct ι d x.right y.left)) *
          (x.right * y.right) = (d.j (dot w.toAdd x.left) * x.right) *
          (d.j (dot w.toAdd y.left) * y.right)
        rw [dot_mul, dot_baseAct, map_mul, d.equiv]
        group }
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change d.j (dot 0 x.left) * x.right = x.right
    rw [dot_zero, map_one, one_mul]
  map_mul' w z := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change d.j (dot (w.toAdd + z.toAdd) x.left) * x.right =
      d.j (dot w.toAdd x.left) * (d.j (dot z.toAdd x.left) * x.right)
    rw [dot_add d.exp, map_mul, mul_assoc]

theorem tensor_baseAct (m : M) (k : G₂ ι) (v : ι → C) :
    tensor d.exp k (baseAct ι d m v) = baseAct ι d m (tensor d.exp k v) :=
  (tensor_natural d.exp d.exp (d.ρ m).toMonoidHom k v).symm

/-- Coordinate changes commute with the middle group and act on the tensor factor. -/
def linearAct : G₂ ι →* MulAut (Base ι d) where
  toFun k := Shear.lift (baseAct ι d) (tensor d.exp k) 1 (fun g v => tensor_baseAct d g k v)
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext ?_ rfl
    change tensor d.exp (1 : G₂ ι) x.left = x.left
    rw [map_one]; rfl
  map_mul' k l := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext ?_ rfl
    change tensor d.exp (k*l) x.left = tensor d.exp k (tensor d.exp l x.left)
    rw [map_mul]; rfl

theorem row_linear (k : G₂ ι) (w : W ι) :
    rowAct d (dual ι k w) = linearAct d k * rowAct d w * (linearAct d k)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext rfl ?_
  change d.j (dot (act (twist k) w.toAdd) (tensor d.exp k x.left)) * x.right =
      d.j (dot w.toAdd x.left) * x.right
  rw [dot_invariant d.exp]

/-- The joint action of the rows and the general linear group. -/
def action : Parabolic ι →* MulAut (Base ι d) :=
  SemidirectProduct.lift (rowAct d) (linearAct d) (fun k =>
    MonoidHom.ext (fun w => row_linear d k w))

/-- The iterated semidirect product of equation (1) of the article. -/
abbrev Total (ι : Type) [Fintype ι] [DecidableEq ι] (d : Datum M C) :=
  Base ι d ⋊[action d] Parabolic ι

@[simp] theorem action_left (p : Parabolic ι) (x : Base ι d) :
    (action d p x).left = tensor d.exp p.right x.left := rfl

@[simp] theorem action_right (p : Parabolic ι) (x : Base ι d) :
    (action d p x).right = d.j (dot p.left.toAdd (tensor d.exp p.right x.left)) * x.right := rfl

@[simp] theorem action_inl (w : W ι) (x : Base ι d) :
    action d (inl w) x = ⟨x.left, d.j (dot w.toAdd x.left) * x.right⟩ := by
  apply SemidirectProduct.ext <;> simp

@[simp] theorem action_inr (k : G₂ ι) (x : Base ι d) :
    action d (inr k) x = ⟨tensor d.exp k x.left, x.right⟩ := by
  apply SemidirectProduct.ext <;> simp

/-- The two projections π and κ in the article. -/
def proj : Total ι d →* Parabolic ι := rightHom
def kappa : Total ι d →* G₂ ι := rightHom.comp (proj d)

@[simp] theorem proj_apply (x : Total ι d) : proj d x = x.right := rfl
@[simp] theorem kappa_apply (x : Total ι d) : kappa d x = x.right.right := rfl

def vec : (ι → C) →* Total ι d := inl.comp inl
def mid : M →* Total ι d := inl.comp inr
def row : W ι →* Total ι d := inr.comp inl
def mat : G₂ ι →* Total ι d := inr.comp inr

@[simp] theorem vec_left (x : ι → C) : (vec d x).left = inl x := rfl
@[simp] theorem vec_right (x : ι → C) : (vec d x).right = 1 := rfl
@[simp] theorem mid_left (m : M) : (mid (ι := ι) d m).left = inr m := rfl
@[simp] theorem mid_right (m : M) : (mid (ι := ι) d m).right = 1 := rfl
@[simp] theorem row_left (w : W ι) : (row d w).left = 1 := rfl
@[simp] theorem row_right (w : W ι) : (row d w).right = inl w := rfl
@[simp] theorem mat_left (k : G₂ ι) : (mat d k).left = 1 := rfl
@[simp] theorem mat_right (k : G₂ ι) : (mat d k).right = inr k := rfl

theorem vec_injective : Function.Injective (vec (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.left.left) h
theorem mid_injective : Function.Injective (mid (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.left.right) h
theorem row_injective : Function.Injective (row (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.right.left) h
theorem mat_injective : Function.Injective (mat (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.right.right) h

/-- Unique normal coordinates, in the order of the two semidirect products. -/
theorem normal (x : Total ι d) :
    (vec d x.left.left * mid d x.left.right) * (row d x.right.left * mat d x.right.right) = x := by
  change (inl (inl x.left.left) * inl (inr x.left.right)) *
    (inr (inl x.right.left) * inr (inr x.right.right)) = x
  rw [← map_mul, ← map_mul, inl_left_mul_inr_right, inl_left_mul_inr_right, inl_left_mul_inr_right]

/-- The four coordinates of multiplication. -/
theorem mul_vec (x y : Total ι d) : (x*y).left.left =
    x.left.left * baseAct ι d x.left.right (tensor d.exp x.right.right y.left.left) := rfl

theorem mul_mid (x y : Total ι d) : (x*y).left.right =
    x.left.right * (d.j (dot x.right.left.toAdd (tensor d.exp x.right.right y.left.left)) *
      y.left.right) := rfl

theorem mul_row (x y : Total ι d) : (x*y).right.left =
    x.right.left * dual ι x.right.right y.right.left := rfl

theorem mul_mat (x y : Total ι d) : (x*y).right.right = x.right.right * y.right.right := rfl

/-- The twisting commutator [w,v] is j applied to the contraction w(v). -/
theorem row_vec (w : W ι) (v : ι → C) :
    row d w * vec d v * (row d w)⁻¹ = vec d v * mid d (d.j (dot w.toAdd v)) := by
  change inr (inl w) * inl (inl v) * (inr (inl w))⁻¹ =
    inl (inl v) * inl (inr (d.j (dot w.toAdd v)))
  rw [← map_inv, ← inl_aut, ← map_mul, action_inl, right_inl, left_inl, mul_one,
    mk_eq_inl_mul_inr]

theorem mid_vec (m : M) (v : ι → C) :
    mid d m * vec d v * (mid d m)⁻¹ = vec d (baseAct ι d m v) := by
  change inl (inr m) * inl (inl v) * (inl (inr m))⁻¹ = inl (inl (baseAct ι d m v))
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← inl_aut]

theorem commutator (w : W ι) (v : ι → C) :
    row d w * vec d v * (row d w)⁻¹ * (vec d v)⁻¹ = mid d (d.j (dot w.toAdd v)) := by
  have h := mid_vec d (d.j (dot w.toAdd v)) v
  rw [baseAct_j, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h
  rw [row_vec, ← h, mul_inv_cancel_right]

theorem mat_vec (k : G₂ ι) (v : ι → C) :
    mat d k * vec d v * (mat d k)⁻¹ = vec d (tensor d.exp k v) := by
  change inr (inr k) * inl (inl v) * (inr (inr k))⁻¹ = inl (inl (tensor d.exp k v))
  rw [← map_inv, ← inl_aut, action_inr]; rfl

theorem mat_row (k : G₂ ι) (w : W ι) :
    mat d k * row d w * (mat d k)⁻¹ = row d (dual ι k w) := by
  change inr (inr k) * inr (inl w) * (inr (inr k))⁻¹ = inr (inl (dual ι k w))
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← inl_aut]

theorem action_mid (p : Parabolic ι) (m : M) : action d p (inr m) = inr m := by
  apply SemidirectProduct.ext <;> simp

theorem para_mid (p : Parabolic ι) (m : M) :
    inr p * mid d m * (inr p)⁻¹ = mid d m := by
  change inr p * inl (inr m) * (inr p)⁻¹ = inl (inr m)
  rw [← map_inv, ← inl_aut, action_mid]

instance finiteBase [Finite M] [Finite C] : Finite (Base ι d) :=
  Finite.of_equiv ((ι → C) × M) SemidirectProduct.equivProd.symm

instance finiteParabolic : Finite (Parabolic ι) :=
  Finite.of_equiv (W ι × G₂ ι) SemidirectProduct.equivProd.symm

instance finiteTotal [Finite M] [Finite C] : Finite (Total ι d) :=
  Finite.of_equiv (Base ι d × Parabolic ι) SemidirectProduct.equivProd.symm

theorem total_card : Nat.card (Total ι d) =
    (Nat.card C ^ Nat.card ι * Nat.card M) * (2 ^ Nat.card ι * Nat.card (G₂ ι)) := by
  have hw : Nat.card (W ι) = 2 ^ Nat.card ι := by
    change Nat.card (ι → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod]
  rw [SemidirectProduct.card, SemidirectProduct.card, SemidirectProduct.card, hw, Nat.card_fun]

/-! ## Characters and abelian quotients -/

theorem dual_fixed (hd : 4 ≤ Fintype.card ι) (w : W ι)
    (hw : ∀ k, dual ι k w = w) : w = 1 := by
  apply toAdd.injective
  funext j
  obtain ⟨i,hij,_⟩ := fourth hd j j j
  have h := congrFun (congrArg toAdd (hw (tr j i hij.symm))) i
  rw [dual_apply, twist_tr, tr_act, if_pos rfl] at h
  exact add_eq_left.mp h

theorem dual_coinvariant {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι)
    (f : W ι →* E) (hf : ∀ k w, f (dual ι k w) = f w) : ∀ w, f w = 1 := by
  have basis (i : ι) (c : F) : f (ofAdd (Pi.single i c)) = 1 := by
    obtain ⟨j,hji,_⟩ := fourth hd i i i
    let v : Vec ι := Pi.single j c
    have h := hf (tr j i hji) (ofAdd v)
    change f (ofAdd (act (twist (tr j i hji)) v)) = f (ofAdd v) at h
    rw [twist_tr, tr_add, show v j = c from Pi.single_eq_same _ _, ofAdd_add, map_mul] at h
    exact mul_eq_left.mp h
  intro w
  suffices ∀ s : Finset ι, f (ofAdd (∑ i ∈ s, Pi.single i (w.toAdd i))) = 1 by
    have h := this Finset.univ
    rw [← coord_sum w.toAdd] at h
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ofAdd_add, map_mul, basis, ih, one_mul]

section Characters
variable {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι) (f : Total ι d →* E)
  (kills : ∀ k, f (mat d k) = 1)

include hd kills in
theorem kills_vec (v : ι → C) : f (vec d v) = 1 := by
  apply tensor_coinvariant d.exp hd (f.comp (vec d)) _ v
  intro k x
  change f (vec d (tensor d.exp k x)) = f (vec d x)
  rw [← mat_vec, map_mul, map_mul, map_inv, kills, inv_one, one_mul, mul_one]

include hd kills in
theorem kills_row (w : W ι) : f (row d w) = 1 := by
  apply dual_coinvariant hd (f.comp (row d)) _ w
  intro k z
  change f (row d (dual ι k z)) = f (row d z)
  rw [← mat_row, map_mul, map_mul, map_inv, kills, inv_one, one_mul, mul_one]

include hd kills in
theorem kills_j (c : C) : f (mid d (d.j c)) = 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
  have h := commutator d (ofAdd (Pi.single i 1)) (fun _ => c)
  rw [toAdd_ofAdd, dot_single] at h
  rw [← h, map_mul, map_mul, map_mul, map_inv, map_inv, kills_vec d hd f kills,
    kills_row d hd f kills, inv_one, one_mul, one_mul, one_mul]

include hd kills in
theorem through_mid (x : Total ι d) : f x = f (mid d x.left.right) := by
  conv => lhs; rw [← normal d x]
  rw [map_mul, map_mul, map_mul, kills_vec d hd f kills, kills_row d hd f kills, kills,
    one_mul, one_mul, mul_one]

end Characters

variable {T : Type} [CommGroup T]

/-- The characters of M trivial on j(C), viewed as a subgroup. -/
def annihilator (T : Type) [CommGroup T] : Subgroup (M →* T) where
  carrier := {μ | ∀ c, μ (d.j c) = 1}
  one_mem' := by intro c; rfl
  mul_mem' {μ ν} hμ hν := by
    intro c
    rw [MonoidHom.mul_apply, hμ, hν, one_mul]
  inv_mem' {μ} hμ := by
    intro c
    rw [MonoidHom.inv_apply, hμ, inv_one]

/-- Equation (2), with an arbitrary abelian target. -/
def characters (hd : 4 ≤ Fintype.card ι) (T : Type) [CommGroup T] :
    (Total ι d →* T) ≃* annihilator d T where
  toFun f := ⟨f.comp (mid d), kills_j d hd f (perfect hd (f.comp (mat d)))⟩
  invFun μ := MonoidHom.mk' (fun x => μ.val x.left.right) (by
    intro x y
    change μ.val (x*y).left.right = μ.val x.left.right * μ.val y.left.right
    rw [mul_mid, map_mul, map_mul, μ.property, one_mul])
  left_inv f := MonoidHom.ext fun x => (through_mid d hd f (perfect hd (f.comp (mat d))) x).symm
  right_inv μ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro m
    rfl
  map_mul' f g := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro m
    rfl

/-! ## The centralizer of the linear group -/

/-- Commuting with all coordinate changes forces an element into M. -/
theorem centralizer_mat (hd : 4 ≤ Fintype.card ι) (x : Total ι d)
    (hc : ∀ k, mat d k * x = x * mat d k) : x = mid d x.left.right := by
  have hv : x.left.left = 1 := by
    apply tensor_fixed d.exp hd
    intro k
    have h := congrArg (fun y => y.left.left) (hc k)
    change (mat d k * x).left.left = (x * mat d k).left.left at h
    rw [mul_vec, mul_vec, mat_left, mat_right] at h
    simpa only [one_left, one_right, right_inr, map_one, MulAut.one_apply,
      one_mul, mul_one] using h
  have hw : x.right.left = 1 := by
    apply dual_fixed hd
    intro k
    have h := congrArg (fun y => y.right.left) (hc k)
    change (mat d k * x).right.left = (x * mat d k).right.left at h
    rw [mul_row, mul_row, mat_right] at h
    simpa only [left_inr, right_inr, map_one, one_mul, mul_one] using h
  have hk : x.right.right = 1 := by
    have h : x.right.right ∈ Subgroup.center (G₂ ι) :=
      Subgroup.mem_center_iff.mpr fun k => congrArg (fun y => y.right.right) (hc k)
    rw [Cohom.center_eq_bot hd] at h
    exact h
  have hn := normal d x
  rw [hv, hw, hk, map_one, map_one, map_one, one_mul, one_mul, mul_one] at hn
  exact hn.symm

theorem mid_center_iff (hd : 4 ≤ Fintype.card ι) (m : M) :
    mid (ι := ι) d m ∈ Subgroup.center (Total ι d) ↔
      m ∈ Subgroup.center M ∧ d.ρ m = 1 := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro hc
    constructor
    · intro n
      apply mid_injective (ι := ι) d
      rw [map_mul, map_mul]
      exact hc _
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
      apply MulEquiv.ext
      intro c
      have h := mid_vec d m (ι := ι) (fun _ => c)
      rw [← hc, mul_inv_cancel_right] at h
      exact congrFun (vec_injective d h.symm) i
  · rintro ⟨hm,hr⟩ x
    have base : baseAct ι d m = 1 := by
      apply MulEquiv.ext
      intro v
      funext i
      rw [baseAct_apply, hr]
      rfl
    apply SemidirectProduct.ext
    · rw [mul_left, mul_left, mid_left, mid_right, action_mid, map_one, MulAut.one_apply]
      apply SemidirectProduct.ext
      · simp [base]
      · exact hm _
    · rw [mul_right, mul_right, mid_right, one_mul, mul_one]

theorem center_iff (hd : 4 ≤ Fintype.card ι) (x : Total ι d) :
    x ∈ Subgroup.center (Total ι d) ↔
      x = mid d x.left.right ∧ x.left.right ∈ Subgroup.center M ∧ d.ρ x.left.right = 1 := by
  constructor
  · intro hc
    have h := centralizer_mat d hd x (fun k => Subgroup.mem_center_iff.mp hc _)
    exact ⟨h, (mid_center_iff d hd _).mp (h ▸ hc : mid (ι := ι) d x.left.right ∈ _)⟩
  · rintro ⟨h, hm⟩
    rw [h]
    exact (mid_center_iff d hd _).mpr hm

/-! ## Isomorphisms on the two middle coordinates -/

variable {N D : Type} [Group N] [CommGroup D] (e : Datum N D)

/-- An isomorphism of the two coefficient systems as in equation (3). -/
structure Pair (d : Datum M C) (e : Datum N D) where
  η : M ≃* N
  f : C ≃* D
  square : ∀ c, η (d.j c) = e.j (f c)
  intertwine : ∀ m c, f (d.ρ m c) = e.ρ (η m) (f c)

namespace Pair
variable {d e} (p : Pair d e)

/-- The induced isomorphism on tensor powers is pointwise. -/
def power (ι : Type) : (ι → C) ≃* (ι → D) where
  toFun v i := p.f (v i)
  invFun v i := p.f.symm (v i)
  left_inv _ := funext fun _ => p.f.symm_apply_apply _
  right_inv _ := funext fun _ => p.f.apply_symm_apply _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def base (ι : Type) : Base ι d ≃* Base ι e :=
  SemidirectProduct.congr (p.power ι) p.η fun m =>
    MulEquiv.ext fun v => funext fun i => p.intertwine m (v i)

theorem base_action (u : Parabolic ι) (x : Base ι d) :
    p.base ι (action d u x) = action e u (p.base ι x) := by
  apply SemidirectProduct.ext
  · exact tensor_natural d.exp e.exp p.f.toMonoidHom u.right x.left
  · change p.η (d.j (dot u.left.toAdd (tensor d.exp u.right x.left)) * x.right) =
      e.j (dot u.left.toAdd (tensor e.exp u.right (fun i => p.f (x.left i)))) * p.η x.right
    rw [map_mul, p.square]
    have h := dot_natural p.f.toMonoidHom u.left.toAdd (tensor d.exp u.right x.left)
    rw [tensor_natural d.exp e.exp p.f.toMonoidHom] at h
    exact congrArg (fun y => e.j y * p.η x.right) h

/-- Lift the pair, acting trivially on the row and matrix factors. -/
def total (ι : Type) [Fintype ι] [DecidableEq ι] : Total ι d ≃* Total ι e :=
  SemidirectProduct.congr (p.base ι) (MulEquiv.refl _) fun u =>
    MulEquiv.ext (p.base_action u)

@[simp] theorem total_vec_coord (x : Total ι d) (i : ι) :
    (p.total ι x).left.left i = p.f (x.left.left i) := rfl

@[simp] theorem total_mid_coord (x : Total ι d) :
    (p.total ι x).left.right = p.η x.left.right := rfl

@[simp] theorem total_right (x : Total ι d) : (p.total ι x).right = x.right := rfl

@[simp] theorem total_vec (v : ι → C) :
    p.total ι (vec d v) = vec e (fun i => p.f (v i)) := by
  apply SemidirectProduct.ext
  · exact SemidirectProduct.ext rfl (map_one p.η)
  · rfl

@[simp] theorem total_mid (m : M) :
    p.total ι (mid d m) = mid e (p.η m) := by
  apply SemidirectProduct.ext
  · exact SemidirectProduct.ext (map_one (p.power ι)) rfl
  · rfl

@[simp] theorem total_row (w : W ι) :
    p.total ι (row d w) = row e w :=
  SemidirectProduct.ext (map_one (p.base ι)) rfl

@[simp] theorem total_mat (k : G₂ ι) :
    p.total ι (mat d k) = mat e k :=
  SemidirectProduct.ext (map_one (p.base ι)) rfl

theorem total_injective [Nonempty ι] :
    Function.Injective (fun q : Pair d e => q.total ι) := by
  intro q r h
  have he : q.η = r.η := by
    apply MulEquiv.ext
    intro m
    have eq := DFunLike.congr_fun h (mid d m)
    rw [total_mid, total_mid] at eq
    exact mid_injective e eq
  have hf : q.f = r.f := by
    apply MulEquiv.ext
    intro c
    have eq := DFunLike.congr_fun h (vec d (fun _ => c))
    rw [total_vec, total_vec] at eq
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact congrFun (vec_injective e eq) i
  cases q
  cases r
  simp_all

end Pair

/-- The final step of the normalization calculation. Once the tensor and
middle factors have been preserved and the row and matrix factors fixed
pointwise, the isomorphism comes from a unique pair. -/
theorem normalized (hd : 4 ≤ Fintype.card ι) (α : Total ι d ≃* Total ι e)
    (a : (ι → C) ≃* (ι → D)) (η : M ≃* N)
    (hv : ∀ v, α (vec d v) = vec e (a v))
    (hm : ∀ m, α (mid d m) = mid e (η m))
    (hw : ∀ w, α (row d w) = row e w)
    (hk : ∀ k, α (mat d k) = mat e k) :
    ∃! p : Pair d e, α = p.total ι := by
  have hnat : ∀ k v, a (tensor d.exp k v) = tensor e.exp k (a v) := by
    intro k v
    have h := congrArg α (mat_vec d k v)
    rw [map_mul, map_mul, map_inv, hk, hv, hv, mat_vec] at h
    exact vec_injective e h.symm
  obtain ⟨f,hf,_⟩ := tensor_iso d.exp e.exp hd a hnat
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hι
  have hj (c) : η (d.j c) = e.j (f c) := by
    have h := congrArg α (commutator d (ofAdd (Pi.single i 1)) (fun _ => c))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hw, hv, hm, commutator,
      toAdd_ofAdd, dot_single, dot_single, hf] at h
    exact mid_injective e h.symm
  have he (m c) : f (d.ρ m c) = e.ρ (η m) (f c) := by
    have h := congrArg α (mid_vec d m (ι := ι) (fun _ => c))
    rw [map_mul, map_mul, map_inv, hm, hv, hv, mid_vec] at h
    have hi := congrFun (vec_injective e h.symm) i
    rw [hf, baseAct_apply, baseAct_apply, hf] at hi
    exact hi
  let p : Pair d e := ⟨η,f,hj,he⟩
  refine ⟨p, ?_, ?_⟩
  · apply MulEquiv.ext
    intro x
    rw [← normal d x, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      hv, hm, hw, hk, Pair.total_vec, Pair.total_mid, Pair.total_row, Pair.total_mat,
      show a x.left.left = (fun i => p.f (x.left.left i)) from funext (hf x.left.left)]
  · intro q hq
    have hη : q.η = η := by
      apply MulEquiv.ext
      intro m
      have h := hm m
      rw [hq, Pair.total_mid] at h
      exact mid_injective e h
    have hφ : q.f = f := by
      apply MulEquiv.ext
      intro c
      have h := hv (fun _ => c)
      rw [hq, Pair.total_vec] at h
      exact (congrFun (vec_injective e h) i).trans (hf _ _)
    cases q
    simp_all only [p]

end Tower.Construction

-- Natural
/-! # The natural module for the parabolic group -/
namespace Tower.Natural
open Construction Cohom Linear Multiplicative SemidirectProduct
abbrev C₂ := Multiplicative F

def scalar : Datum C₂ C₂ where
  exp := binary_exp
  ρ := 1
  j := MonoidHom.id _
  equiv := by intro m x; change x = m*x*m⁻¹; rw [mul_comm m, mul_inv_cancel_right]
  trivial := by intro; rfl

def plane (ι : Type) : Base ι scalar ≃* V ι where
  toFun x := ofAdd (fun i => (x.left i).toAdd, x.right.toAdd)
  invFun x := ⟨fun i => ofAdd (x.toAdd.1 i), ofAdd x.toAdd.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def natural (ι : Type) [Fintype ι] [DecidableEq ι] : Parabolic ι →* MulAut (V ι) :=
  (MulAut.congr (plane ι)).toMonoidHom.comp (Construction.action scalar)

theorem formula (p : Parabolic ι) (v : V ι) :
    natural ι p v = ofAdd
      (act p.right v.toAdd.1, (∑ i, p.left.toAdd i * act p.right v.toAdd.1 i) + v.toAdd.2) := by
  change plane ι (Construction.action scalar p ((plane ι).symm v)) = _
  let u := act p.right v.toAdd.1
  have hl : tensor scalar.exp p.right ((plane ι).symm v).left = binaryCoords (ofAdd u) :=
    (tensor_binary p.right (ofAdd v.toAdd.1)).symm
  apply toAdd.injective
  apply Prod.ext
  · exact funext fun i => congrArg toAdd (congrFun hl i)
  · change (dot p.left.toAdd (tensor scalar.exp p.right ((plane ι).symm v).left)).toAdd +
      v.toAdd.2 = _
    rw [hl, dot_binary]; rfl

theorem formula_row (w : W ι) (v : V ι) :
    natural ι (inl w) v =
      ofAdd (v.toAdd.1, (∑ i, w.toAdd i * v.toAdd.1 i) + v.toAdd.2) := by
  rw [formula, right_inl, act_one, left_inl]

theorem formula_mat (k : G₂ ι) (v : V ι) :
    natural ι (inr k) v = ofAdd (linear k v.toAdd) := by
  rw [formula, left_inr, right_inr]
  simp [linear]

theorem fixes (p : Parabolic ι) : natural ι p b = b := by
  rw [formula]
  simp [b,line,act]

theorem faithful (p : Parabolic ι) (hp : natural ι p = 1) : p = 1 := by
  have hk : p.right = 1 := by
    apply act_ext
    intro x
    rw [act_one]
    have hh := DFunLike.congr_fun hp (ofAdd (x,0))
    rw [formula] at hh
    exact congrArg (fun y => (toAdd y).1) hh
  apply SemidirectProduct.ext _ hk
  apply toAdd.injective
  funext i
  have hh := DFunLike.congr_fun hp (ofAdd (Pi.single i 1,0))
  rw [formula,hk,act_one,MulAut.one_apply] at hh
  have hh' := congrArg (fun y => (toAdd y).2) hh
  simp [Pi.single_apply] at hh'
  exact hh'

def onTotal {M C : Type} [Group M] [CommGroup C] (ι : Type) [Fintype ι] [DecidableEq ι]
    (d : Datum M C) : Total ι d →* MulAut (V ι) :=
  (natural ι).comp (proj d)

theorem actionHyp {M C : Type} [Group M] [CommGroup C] (d : Datum M C) :
    ActionHyp (onTotal ι d) where
  fixes p := fixes p.right
  shears j := by
    refine ⟨row d (ofAdd (Pi.single j 1)),?_⟩
    intro x
    change natural ι (inl (ofAdd (Pi.single j 1))) (ofAdd x) = _
    rw [formula_row]
    simp [shear, Pi.single_apply, add_comm]
  changes k := ⟨mat d k,fun x => formula_mat k (ofAdd x)⟩

end Tower.Natural

-- Marked
/-! # The embedded module for the group with a marked subgroup -/

namespace Tower.Marked
open Construction Cohom Linear Multiplicative SemidirectProduct Subgroup

variable {ι Q R : Type} [Group Q] [CommGroup R] (d : Datum Q R) (z : R)

/-- The base coordinates of the embedded module. -/
def base : V ι →* Base ι d where
  toFun v := ⟨fun j => mask (v.toAdd.1 j) z, d.j (mask v.toAdd.2 z)⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext j
      change mask 0 z = 1
      simp [mask]
    · change d.j (mask 0 z) = 1
      simp [mask]
  map_mul' v w := by
    apply SemidirectProduct.ext
    · rw [mul_left]
      change (fun j => mask (v.toAdd.1 j + w.toAdd.1 j) z) =
        (fun j => mask (v.toAdd.1 j) z) *
          baseAct ι d (d.j (mask v.toAdd.2 z)) (fun j => mask (w.toAdd.1 j) z)
      rw [baseAct_j, MulAut.one_apply]
      exact funext fun j => mask_add d.exp _ _ _
    · change d.j (mask (v.toAdd.2 + w.toAdd.2) z) =
        d.j (mask v.toAdd.2 z) * d.j (mask w.toAdd.2 z)
      rw [mask_add d.exp, map_mul]

private theorem binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

private theorem mask_inj (hz : z ≠ 1) : Function.Injective (fun a : F => mask a z) := by
  intro a b h
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;>
    simp [mask, ha, hb, hz, Ne.symm hz] at h ⊢

private theorem central_mask (hz : d.j z ∈ center Q) (s : F) : d.j (mask s z) ∈ center Q := by
  rcases binary s with rfl|rfl <;> simp [mask, hz]

theorem fixes_mask (hj : Function.Injective d.j) (hz : d.j z ∈ center Q) (m : Q) (s : F) :
    d.ρ m (mask s z) = mask s z := by
  apply hj
  rw [d.equiv, mem_center_iff.mp (central_mask d z hz s) m, mul_inv_cancel_right]

theorem base_central (hj : Function.Injective d.j) (hz : d.j z ∈ center Q)
    (v : V ι) : base d z v ∈ center (Base ι d) := by
  rw [mem_center_iff]
  intro x
  apply SemidirectProduct.ext
  · let u := fun j => mask (v.toAdd.1 j) z
    have hu : baseAct ι d x.right u = u :=
      funext fun j => fixes_mask d z hj hz x.right (v.toAdd.1 j)
    change x.left * baseAct ι d x.right u =
      u * baseAct ι d (d.j (mask v.toAdd.2 z)) x.left
    rw [hu, baseAct_j, MulAut.one_apply, mul_comm]
  · exact mem_center_iff.mp (central_mask d z hz v.toAdd.2) x.right

variable [Fintype ι] [DecidableEq ι]

/-- The marked embedding, with scalar coordinate applied to j z. -/
def i : V ι →* Total ι d := inl.comp (base d z)

theorem i_apply (u : Vec ι) (s : F) :
    i d z (ofAdd (u,s)) = (⟨⟨fun j => mask (u j) z, d.j (mask s z)⟩,1⟩ : Total ι d) := rfl

@[simp] theorem i_vec (v : V ι) : (i d z v).left.left = fun j => mask (v.toAdd.1 j) z := rfl
@[simp] theorem i_mid (v : V ι) : (i d z v).left.right = d.j (mask v.toAdd.2 z) := rfl
@[simp] theorem i_right (v : V ι) : (i d z v).right = 1 := rfl

@[simp] theorem i_b : i d z (b : V ι) = mid d (d.j z) := by
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
  · funext j
    change mask 0 z = 1
    simp [mask]
  · change d.j (mask 1 z) = d.j z
    simp [mask]

theorem i_injective (hj : Function.Injective d.j) (hz : z ≠ 1) :
    Function.Injective (i (ι := ι) d z) := by
  intro x y h
  apply toAdd.injective
  apply Prod.ext
  · exact funext fun j => mask_inj z hz (congrArg (fun a => a.left.left j) h)
  · exact mask_inj z hz (hj (congrArg (fun a => a.left.right) h))

omit [DecidableEq ι] in
include d in
theorem dot_pure (w x : Vec ι) :
    dot w (fun j => mask (x j) z) = mask (∑ j, w j * x j) z := by
  unfold dot
  rw [mask_sum d.exp]
  apply Finset.prod_congr rfl
  intro j _
  rcases binary (w j) with h|h <;> simp [mask, h]

theorem base_action (p : Parabolic ι) (v : V ι) :
    action d p (base d z v) = base d z (Natural.natural ι p v) := by
  rw [Natural.formula]
  apply SemidirectProduct.ext
  · exact tensor_pure d.exp p.right v.toAdd.1 z
  · change d.j (dot p.left.toAdd (tensor d.exp p.right (fun j => mask (v.toAdd.1 j) z))) *
      d.j (mask v.toAdd.2 z) = d.j (mask
        ((∑ j, p.left.toAdd j * act p.right v.toAdd.1 j) + v.toAdd.2) z)
    rw [tensor_pure d.exp, dot_pure d z, mask_add d.exp, map_mul]

theorem i_equiv (hj : Function.Injective d.j) (hz : d.j z ∈ center Q)
    (g : Total ι d) (v : V ι) :
    i d z (Natural.onTotal ι d g v) = g * i d z v * g⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left]
    change base d z (Natural.natural ι g.right v) * action d 1 g.left =
      g.left * action d g.right (base d z v)
    rw [map_one, MulAut.one_apply, base_action]
    exact (mem_center_iff.mp (base_central d z hj hz _) g.left).symm
  · rw [mul_right, mul_right, i_right, i_right, one_mul, mul_one]

theorem kernel_iff (x : Total ι d) : Natural.onTotal ι d x = 1 ↔ x.right = 1 := by
  change Natural.natural ι x.right = 1 ↔ _
  exact ⟨Natural.faithful x.right, fun h => by rw [h, map_one]⟩

theorem i_trivial (v : V ι) : Natural.onTotal ι d (i d z v) = 1 := (kernel_iff d _).mpr rfl

def data (n : ℕ) (hj : Function.Injective d.j) (hz : z ≠ 1) (hc : d.j z ∈ center Q) :
    Shear.Data (diagonal n (Natural.onTotal ι d)) (Natural.onTotal ι d) where
  i := i d z
  inj := i_injective d z hj hz
  equiv := i_equiv d z hj hc
  trivial v := by
    apply MulEquiv.ext
    intro x
    funext j
    change Natural.onTotal ι d (i d z v) (x j) = x j
    rw [i_trivial, MulAut.one_apply]

/-- The commutator in Q lifts to a commutator inside the action kernel. -/
theorem kernel_commutator (hcomm : ∃ a b : Q, a*b = d.j z * (b*a)) :
    KernelCommutator (Natural.onTotal ι d) (i d z) := by
  obtain ⟨a,c,hac⟩ := hcomm
  refine ⟨mid d a, mid d c, (kernel_iff d _).mpr rfl, (kernel_iff d _).mpr rfl, ?_⟩
  rw [i_b, ← map_mul, ← map_mul, ← map_mul, hac]

variable (hc : ∀ q : Q, q ∈ center Q ↔ q = 1 ∨ q = d.j z)

include hc in
/-- The center consists of the identity and the embedded fixed vector. -/
theorem total_center (hd : 4 ≤ Fintype.card ι) (g : Total ι d) :
    g ∈ center (Total ι d) ↔ g = 1 ∨ g = i d z b := by
  rw [i_b]
  constructor
  · intro h
    obtain ⟨he,hm,_⟩ := (Construction.center_iff d hd g).mp h
    rcases (hc _).mp hm with h1|hz
    · exact Or.inl (by rw [he,h1,map_one])
    · exact Or.inr (by rw [he,hz])
  · rintro (rfl | rfl)
    · exact (center _).one_mem
    · exact (mid_center_iff d hd _).mpr ⟨(hc _).mpr (Or.inr rfl), d.trivial z⟩

private theorem central_coords (g : Total ι d) (hg : g.right = 1)
    (hm : ∀ m, mid d m * g = g * mid d m) :
    g.left.right ∈ center Q ∧ ∀ j, d.j (g.left.left j) ∈ center Q := by
  constructor
  · rw [mem_center_iff]
    intro m
    have h := congrArg (fun x => x.left.right) (hm m)
    change ((mid d m * g).left).right = ((g * mid d m).left).right at h
    rw [mul_left, mul_left, mid_right, hg, map_one, MulAut.one_apply, MulAut.one_apply] at h
    exact h
  · intro j
    apply mem_center_iff.mpr
    intro m
    have h := congrArg SemidirectProduct.left (hm m)
    rw [mul_left, mul_left, mid_right, hg, map_one, MulAut.one_apply, MulAut.one_apply,
      mid_left] at h
    have h' := congrArg SemidirectProduct.left h
    rw [mul_left, mul_left, left_inr, right_inr, one_mul, map_one, mul_one] at h'
    have hfix : d.ρ m (g.left.left j) = g.left.left j := congrFun h' j
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← d.equiv, hfix]

include hc in
private theorem marked_coord (q : Q) (hq : q ∈ center Q) : ∃ s : F, d.j (mask s z) = q := by
  rcases (hc _).mp hq with rfl|rfl
  · exact ⟨0, by simp [mask]⟩
  · exact ⟨1, by simp [mask]⟩

include hc in
/-- Within the action kernel, centralizing the middle group alone forces
membership in the embedded module. -/
theorem kernel_center (hj : Function.Injective d.j) :
    Graph.KernelCenter (Natural.onTotal ι d) (i d z) := by
  intro g hker hcent
  have hg := (kernel_iff d g).mp hker
  obtain ⟨hmid,hvec⟩ := central_coords d g hg
    (fun m => hcent (mid d m) ((kernel_iff d _).mpr rfl))
  obtain ⟨s,hs⟩ := marked_coord d z hc _ hmid
  have coord (j : ι) : ∃ c : F, mask c z = g.left.left j := by
    obtain ⟨c,h⟩ := marked_coord d z hc _ (hvec j)
    exact ⟨c,hj h⟩
  refine ⟨ofAdd (fun j => (coord j).choose,s),
    SemidirectProduct.ext (SemidirectProduct.ext ?_ hs) hg.symm⟩
  exact funext fun j => (coord j).choose_spec

/-- Construct all hypotheses of the calculation of the full automorphism
group of the variable semidirect product. -/
def input (n : ℕ) (hj : Function.Injective d.j) (hz : z ≠ 1)
    (hc : ∀ q : Q, q ∈ center Q ↔ q = 1 ∨ q = d.j z)
    (hcomm : ∃ a b : Q, a*b = d.j z * (b*a))
    (hd : 4 ≤ Fintype.card ι) (hn : 4 ≤ n) :
    Variable.Input n (Natural.onTotal ι d) where
  data := data d z n hj hz ((hc _).mpr (Or.inr rfl))
  hd := hd
  hn := hn
  act := Natural.actionHyp d
  comm := kernel_commutator d z hcomm
  cent g := (total_center d z hc hd g).mp
  kc := kernel_center d z hc hj

@[simp] theorem input_i (n : ℕ) (hj : Function.Injective d.j) (hz : z ≠ 1)
    (hc : ∀ q : Q, q ∈ center Q ↔ q = 1 ∨ q = d.j z)
    (hcomm : ∃ a b : Q, a*b = d.j z * (b*a))
    (hd : 4 ≤ Fintype.card ι) (hn : 4 ≤ n) :
    (input d z n hj hz hc hcomm hd hn).data.i = i d z := rfl

end Tower.Marked

-- Stabilizer
/-! # The stabilizer of the embedded module and its representation on cocycles -/
noncomputable section
namespace Tower.Model
open Shear Cohom Linear
variable {B G : Type} [CommGroup B] [Group G] {i : B →* G}

def L (i : B →* G) : Subgroup (MulAut B × MulAut G) where
  carrier := {p | ∀ x, p.2 (i x) = i (p.1 x)}
  one_mem' _ := rfl
  mul_mem' := by
    intro x y hx hy v
    change x.2 (y.2 (i v)) = i (x.1 (y.1 v))
    rw [hy, hx]
  inv_mem' := by
    intro x hx v
    apply x.2.injective
    change x.2 (x.2.symm (i v)) = x.2 (i (x.1.symm v))
    rw [MulEquiv.apply_symm_apply, hx, MulEquiv.apply_symm_apply]

def stabilizer (i : B →* G) : Subgroup (MulAut G) where
  carrier := {η | ∀ x, η x ∈ i.range ↔ x ∈ i.range}
  one_mem' _ := Iff.rfl
  mul_mem' := by
    intro x y hx hy v
    exact (hx _).trans (hy _)
  inv_mem' := by
    intro x hx v
    exact (hx (x.symm v)).symm.trans (by rw [x.apply_symm_apply])

theorem L_mem (p : L i) (x : G) : p.val.2 x ∈ i.range ↔ x ∈ i.range := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨p.val.1.symm v,p.val.2.injective (by rw [p.property, MulEquiv.apply_symm_apply, hv])⟩
  · rintro ⟨v,rfl⟩
    exact ⟨p.val.1 v,(p.property v).symm⟩

def forget (i : B →* G) : L i →* stabilizer i where
  toFun p := ⟨p.val.2, L_mem p⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem L_ext (hi : Function.Injective i) {p q : L i}
    (h : p.val.2 = q.val.2) : p = q := by
  apply Subtype.ext
  refine Prod.ext (MulEquiv.ext fun x => hi ?_) h
  rw [← p.property, ← q.property,h]

def restrictEquiv (hi : Function.Injective i) : L i ≃* stabilizer i := by
  apply MulEquiv.ofBijective (forget i)
  constructor
  · intro p q h
    exact L_ext hi (congrArg Subtype.val h)
  · intro η
    have mem (x : B) : ∃ y, i y = η.val (i x) :=
      (η.property _).mpr ⟨x,rfl⟩
    choose f hf using mem
    have surj : Function.Surjective f := by
      intro y
      have h : η.val.symm (i y) ∈ i.range :=
        (η.property _).mp (by rw [MulEquiv.apply_symm_apply]; exact ⟨y,rfl⟩)
      obtain ⟨x,hx⟩ := h
      exact ⟨x, hi (by rw [hf,hx,MulEquiv.apply_symm_apply])⟩
    have inj : Function.Injective f := by
      intro x y h
      exact hi (η.val.injective (by rw [← hf, ← hf, h]))
    let e : MulAut B := {
      toEquiv := Equiv.ofBijective f ⟨inj,surj⟩
      map_mul' := by
        intro x y
        apply hi
        change i (f (x*y)) = i (f x * f y)
        rw [hf,map_mul,map_mul,map_mul,hf,hf] }
    exact ⟨⟨(e,η.val),fun v => (hf v).symm⟩,rfl⟩

variable {A : Type} [CommGroup A] {ρ : G →* MulAut A} {σ : G →* MulAut B}
variable (D : Data ρ σ)

theorem equivariant (p : L D.i) (g : G) (x : B) :
    p.val.1 (σ g x) = σ (p.val.2 g) (p.val.1 x) := by
  apply D.inj
  rw [← p.property,D.equiv,D.equiv,map_mul,map_mul,map_inv,p.property]

abbrev T (σ : G →* MulAut B) (i : B →* G) := cocycles σ i

def move (p : L D.i) (q : T σ D.i) : T σ D.i := by
  refine ⟨fun g => p.val.1 (q.val (p.val.2.symm g)),?_,?_⟩
  · intro g h
    dsimp only
    rw [map_mul,q.property.1,map_mul,equivariant D,p.val.2.apply_symm_apply]
  · intro x
    dsimp only
    rw [show p.val.2.symm (D.i x) = D.i (p.val.1.symm x) from
      (p⁻¹ : L D.i).property x, q.property.2,map_one]

def action : L D.i →* MulAut (T σ D.i) where
  toFun p := {
    toFun := move D p
    invFun := move D p⁻¹
    left_inv := by
      intro q
      apply Subtype.ext
      funext g
      change p.val.1.symm (p.val.1 (q.val (p.val.2.symm (p.val.2 g)))) = q.val g
      simp
    right_inv := by
      intro q
      apply Subtype.ext
      funext g
      change p.val.1 (p.val.1.symm (q.val (p.val.2 (p.val.2.symm g)))) = q.val g
      simp
    map_mul' := by
      intro q r
      exact Subtype.ext (funext fun _ => map_mul _ _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl

def mark : T σ D.i →* L D.i where
  toFun q := ⟨(1,theta D q),theta_i D q⟩
  map_one' := by apply L_ext D.inj; exact map_one (theta D)
  map_mul' _ _ := by apply L_ext D.inj; exact map_mul (theta D) _ _

theorem mark_injective : Function.Injective (mark D) := by
  intro p q h
  apply theta_inj D
  exact congrArg (fun l => l.val.2) h

theorem mark_equiv (p : L D.i) (q : T σ D.i) :
    mark D (action D p q) = p * mark D q * p⁻¹ := by
  apply L_ext D.inj
  apply MulEquiv.ext
  intro x
  change D.i (p.val.1 (q.val (p.val.2.symm x))) * x =
    p.val.2 (D.i (q.val (p.val.2.symm x)) * p.val.2.symm x)
  rw [map_mul,p.property,MulEquiv.apply_symm_apply]

theorem mark_trivial (q : T σ D.i) : action D (mark D q) = 1 := by
  apply MulEquiv.ext
  intro r
  apply mark_injective D
  rw [mark_equiv, MulAut.one_apply, ← map_mul, mul_comm q r, map_mul, mul_inv_cancel_right]

def datum (hB : ∀ x : B, x*x = 1) : Construction.Datum (L D.i) (T σ D.i) where
  exp := fun q => Subtype.ext (funext fun g => hB (q.val g))
  ρ := action D
  j := mark D
  equiv := mark_equiv D
  trivial := mark_trivial D

theorem expV {ι : Type} (x : V ι) : x*x = 1 := by
  apply Multiplicative.toAdd.injective
  change x.toAdd + x.toAdd = 0
  have hh : (2 : F) = 0 := by decide
  rw [← two_smul F, hh, zero_smul]

end Tower.Model
end

-- NormalizeGL
/-! # Aligning the general linear group -/

namespace Tower.Normalize

open Tower.Cohom Tower.Linear Tower.Construction SemidirectProduct Multiplicative

variable {ι M C : Type} [Group M] [CommGroup C] (d : Datum M C)
variable [Fintype ι] [DecidableEq ι]

local instance image_normal : d.j.range.Normal where
  conj_mem := by
    rintro _ ⟨c,rfl⟩ m
    exact ⟨d.ρ m c, d.equiv _ _⟩

private theorem kill_image (c : C) :
    QuotientGroup.mk' d.j.range (d.j c) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨c,rfl⟩

/-- The middle coordinate becomes a homomorphism after killing j(C). -/
def projection : Total ι d →* M ⧸ d.j.range :=
  MonoidHom.mk' (fun x => QuotientGroup.mk' d.j.range x.left.right) (by
    intro x y
    simp only [mul_mid, map_mul, kill_image, one_mul])

theorem projection_eq (x : Total ι d) :
    projection d x = 1 ↔ x.left.right ∈ d.j.range :=
  QuotientGroup.eq_one_iff _

theorem projection_mat (k : G₂ ι) : projection d (mat d k) = 1 := by
  apply (projection_eq d _).mpr
  simp

/-- The two projections determine the subgroup called D₀ in the article. -/
def Deep (x : Total ι d) : Prop := kappa d x = 1 ∧ projection d x = 1

private def br {A : Type} [Group A] (x y : A) : A := x⁻¹ * y * x * y⁻¹

private theorem br_mul {A : Type} [Group A] (x y : A) : x * (br x y * y) = y*x := by
  unfold br
  group

private theorem br_map {A B : Type} [Group A] [Group B] (f : A →* B) (x y : A) :
    f (br x y) = br (f x) (f y) := by
  simp only [br, map_mul, map_inv]

private theorem tr_br {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    br (tr j k hjk) (tr i j hij) = tr i k hik := by
  apply mul_right_cancel (b := tr i j hij)
  apply mul_left_cancel (a := tr j k hjk)
  rw [br_mul, tr_relation hij hjk hik]

private theorem deep_of_br (k : G₂ ι) (y : Total ι d) (hy : kappa d y = 1) :
    Deep d (br (mat d k) y) := by
  unfold Deep
  rw [br_map, br_map, hy, projection_mat]
  simp [br]

private theorem deep_br {x y : Total ι d} (hx : Deep d x) (hy : Deep d y) :
    Deep d (br x y) := by
  unfold Deep
  rw [br_map, br_map, hx.1, hy.2]
  simp [br]

private theorem deep_trivial {x : Total ι d} (hx : Deep d x) :
    baseAct ι d x.left.right = 1 := by
  obtain ⟨c,hc⟩ := (projection_eq d x).mp hx.2
  rw [← hc, baseAct_j]

/-- The homomorphism from D₀ onto the two linear summands. -/
def coords (x : Total ι d) : (ι → C) × W ι := (x.left.left,x.right.left)

private theorem coords_mul {x : Total ι d} (hx : Deep d x) (y : Total ι d) :
    coords d (x*y) = coords d x * coords d y := by
  have hk : x.right.right = 1 := hx.1
  apply Prod.ext
  · change (x*y).left.left = x.left.left * y.left.left
    rw [mul_vec, deep_trivial d hx, hk, map_one, MulAut.one_apply, MulAut.one_apply]
  · change (x*y).right.left = x.right.left * y.right.left
    rw [mul_row, hk, map_one, MulAut.one_apply]

private theorem second_br {x y : Total ι d} (hx : Deep d x) (hy : Deep d y) :
    ∃ c, br x y = mid d (d.j c) := by
  let z := br x y
  have hz : Deep d z := deep_br d hx hy
  have hc : coords d z = 1 := by
    have a := congrArg (coords d) (br_mul x y)
    rw [coords_mul d hx, coords_mul d hz, coords_mul d hy, mul_comm (coords d y)] at a
    exact mul_eq_right.mp (mul_left_cancel a)
  obtain ⟨c,he⟩ := (projection_eq d z).mp hz.2
  refine ⟨c, ?_⟩
  have hv : z.left.left = 1 := congrArg Prod.fst hc
  have hw : z.right.left = 1 := congrArg Prod.snd hc
  have hk : z.right.right = 1 := hz.1
  have a := normal d z
  rw [hv, hw, hk, ← he, map_one, map_one, map_one, one_mul, one_mul, mul_one] at a
  exact a.symm

private theorem image_central (c : C) (x : Total ι d) (hx : Deep d x) :
    mid d (d.j c) * x = x * mid d (d.j c) := by
  obtain ⟨t,ht⟩ := (projection_eq d x).mp hx.2
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · rw [mul_vec, mul_vec]
      simp [baseAct_j]
    · rw [mul_mid, mul_mid]
      simp only [mid_left, mid_right, left_inr, right_inr, one_left, one_right, toAdd_one,
        map_one, MulAut.one_apply, dot_zero, dot_one, one_mul, ← ht]
      rw [← map_mul, ← map_mul, mul_comm]
  · simp

private theorem third_br {x : Total ι d} (hx : Deep d x) (c : C) :
    br x (mid d (d.j c)) = 1 := by
  apply mul_right_cancel (b := mid d (d.j c))
  apply mul_left_cancel (a := x)
  rw [br_mul, one_mul, image_central d c x hx]

variable (hd : 4 ≤ Fintype.card ι)
variable (α : MulAut (Total ι d)) (h : ∀ x, kappa d (α x) = kappa d x)

include hd h in
/-- The projection of a moved matrix vanishes modulo j(C). The first lift
uses surjectivity and the preservation of κ. Each commutator step lowers
the subgroup in which we need to find the next lift. -/
theorem projection_trivial (k : G₂ ι) : (α (mat d k)).left.right ∈ d.j.range := by
  let f := (projection d).comp α.toMonoidHom
  let g := f.comp (mat d)
  have lift₀ (l : G₂ ι) : ∃ y : Total ι d, kappa d y = 1 ∧ f y = g l := by
    obtain ⟨y,hy⟩ := α.surjective (α (mat d l) * (mat d l)⁻¹)
    refine ⟨y, ?_, ?_⟩
    · rw [← h y, hy, map_mul, map_inv, h, mul_inv_cancel]
    · change projection d (α y) = projection d (α (mat d l))
      rw [hy, map_mul, map_inv, projection_mat, inv_one, mul_one]
  have lift₁ {i k : ι} (hik : i ≠ k) :
      ∃ y : Total ι d, Deep d y ∧ f y = g (tr i k hik) := by
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    obtain ⟨x,hx,hfx⟩ := lift₀ (tr i j hji.symm)
    refine ⟨_, deep_of_br d (tr j k hjk) x hx, ?_⟩
    rw [br_map, hfx, ← tr_br hji.symm hjk hik, br_map]
    rfl
  have lift₂ {i k : ι} (hik : i ≠ k) :
      ∃ c : C, f (mid d (d.j c)) = g (tr i k hik) := by
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    obtain ⟨x,hx,hfx⟩ := lift₁ hjk
    obtain ⟨y,hy,hfy⟩ := lift₁ hji.symm
    obtain ⟨c,hc⟩ := second_br d hx hy
    refine ⟨c, ?_⟩
    rw [← hc, br_map, hfx, hfy, ← tr_br hji.symm hjk hik, br_map]
  apply (projection_eq d _).mp
  change g k = 1
  apply induction_tr (fun l => g l = 1)
  · exact map_one g
  · intro i l hil
    obtain ⟨j,hji,hjl,_⟩ := fourth hd i l l
    obtain ⟨x,hx,hfx⟩ := lift₁ hjl
    obtain ⟨c,hfc⟩ := lift₂ hji.symm
    rw [← tr_br hji.symm hjl hil, br_map, ← hfx, ← hfc, ← br_map, third_br d hx, map_one]
  · intro r s hr hs
    rw [map_mul, hr, hs, one_mul]

include hd h in
/-- The image of the tensor and row subgroup stays in the same subgroup. -/
theorem preserves_deep (x : Total ι d) (hx : Deep d x) : Deep d (α x) := by
  refine ⟨(h x).trans hx.1, ?_⟩
  let f := (projection d).comp α.toMonoidHom
  have kills (k : G₂ ι) : f (mat d k) = 1 :=
    (projection_eq d _).mpr (projection_trivial d hd α h k)
  obtain ⟨c,hc⟩ := (projection_eq d x).mp hx.2
  change f x = 1
  rw [through_mid d hd f kills, ← hc]
  exact kills_j d hd f kills c

private theorem coords_twist {x : Total ι d} (hx : x.left.right ∈ d.j.range)
    (y : Total ι d) :
    coords d (x*y) = coords d x *
      (tensor d.exp (kappa d x) y.left.left, dual ι (kappa d x) y.right.left) := by
  obtain ⟨c,hc⟩ := hx
  apply Prod.ext
  · change (x*y).left.left = x.left.left * tensor d.exp x.right.right y.left.left
    rw [mul_vec, ← hc, baseAct_j, MulAut.one_apply]
  · rfl

include hd h in
private theorem displacement :
    ∃ p : (ι → C) × W ι, ∀ k : G₂ ι,
      coords d (α (mat d k)) = (tensor d.exp k p.1, dual ι k p.2) * p⁻¹ := by
  let q (k : G₂ ι) := coords d (α (mat d k))
  have crossed (g k : G₂ ι) :
      q (g*k) = q g * (tensor d.exp g (q k).1, onRow g (q k).2) := by
    unfold q
    rw [map_mul, map_mul, coords_twist d (projection_trivial d hd α h g), h]
    rfl
  exact (block_principal d.exp hd q crossed).exists

include hd in
private theorem abelian_image (f : G₂ ι →* M) (hf : ∀ k, f k ∈ d.j.range) :
    ∀ k, f k = 1 := by
  apply induction_tr
  · exact map_one f
  · intro i k hik
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    obtain ⟨c,hc⟩ := hf (tr j k hjk)
    obtain ⟨e,he⟩ := hf (tr i j hji.symm)
    rw [← tr_br hji.symm hjk hik, br_map, ← hc, ← he, ← br_map]
    have hb : br c e = 1 := by
      unfold br
      rw [mul_comm _ e, mul_assoc e, inv_mul_cancel, mul_one, mul_inv_cancel]
    rw [hb, map_one]
  · intro g k hg hk
    rw [map_mul, hg, hk, one_mul]

include hd in
/-- A homomorphic lift of the matrix factor whose displacement is confined
to the embedded image of j is the original matrix factor. -/
private theorem rigid_lift (β : G₂ ι →* Total ι d)
    (hk : ∀ k, kappa d (β k) = k) (hp : ∀ k, projection d (β k) = 1)
    (hc : ∀ k, coords d (β k) = 1) (k : G₂ ι) : β k = mat d k := by
  have hv (g : G₂ ι) : (β g).left.left = 1 := congrArg Prod.fst (hc g)
  have hw (g : G₂ ι) : (β g).right.left = 1 := congrArg Prod.snd (hc g)
  let f : G₂ ι →* M := MonoidHom.mk' (fun g => (β g).left.right) (by
    intro g l
    simp only [map_mul, mul_mid, hw, toAdd_one, dot_zero, map_one, one_mul])
  have hm : (β k).left.right = 1 :=
    abelian_image d hd f (fun g => (projection_eq d _).mp (hp g)) k
  have hk' : (β k).right.right = k := hk k
  have a := normal d (β k)
  rw [hv, hw, hm, hk', map_one, map_one, map_one, mul_one, one_mul, one_mul] at a
  exact a.symm

include hd h in
/-- An automorphism preserving κ agrees on the linear subgroup with
conjugation by a product of a vector and a row. -/
theorem align : ∃ v : ι → C, ∃ w : W ι, ∀ k,
    α (mat d k) = (vec d v * row d w) * mat d k * (vec d v * row d w)⁻¹ := by
  obtain ⟨p,hp⟩ := displacement d hd α h
  let u := vec d p.1⁻¹ * row d p.2⁻¹
  have hu : Deep d u := by
    constructor
    · simp [u]
    · apply (projection_eq d _).mpr
      simp [u]
  have huq : coords d u = p⁻¹ := by
    apply Prod.ext <;> simp [u, coords]
  let β : G₂ ι →* Total ι d :=
    (MulAut.conj u⁻¹).toMonoidHom.comp (α.toMonoidHom.comp (mat d))
  have he (k : G₂ ι) : u * β k = α (mat d k) * u := by
    change u * (u⁻¹ * α (mat d k) * (u⁻¹)⁻¹) = _
    rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]
  have hk (k : G₂ ι) : kappa d (β k) = k := by
    have a := congrArg (kappa d) (he k)
    rw [map_mul _ u (β k), map_mul _ (α (mat d k)) u, hu.1, h, one_mul, mul_one] at a
    exact a
  have hz (k : G₂ ι) : projection d (β k) = 1 := by
    have a := congrArg (projection d) (he k)
    rw [map_mul _ u (β k), map_mul _ (α (mat d k)) u, hu.2, (projection_eq d _).mpr (projection_trivial d hd α h k),
      one_mul, one_mul] at a
    exact a
  have hc (k : G₂ ι) : coords d (β k) = 1 := by
    have hv : u.left.left = p.1⁻¹ := congrArg Prod.fst huq
    have hw : u.right.left = p.2⁻¹ := congrArg Prod.snd huq
    apply mul_left_cancel (a := coords d u)
    rw [mul_one, ← coords_mul d hu, he, coords_twist d (projection_trivial d hd α h k), h,
        hv, hw, hp, huq, map_inv, map_inv]
    change (tensor d.exp k p.1, dual ι k p.2) * p⁻¹ *
      (tensor d.exp k p.1, dual ι k p.2)⁻¹ = p⁻¹
    rw [mul_comm _ p⁻¹, mul_inv_cancel_right]
  refine ⟨p.1⁻¹,p.2⁻¹,?_⟩
  intro k
  apply eq_mul_inv_iff_mul_eq.mpr
  change α (mat d k) * u = u * mat d k
  rw [← he, rigid_lift d hd β hk hz hc]

end Tower.Normalize

-- Normalize
/-! # Normalization of automorphisms of the auxiliary group -/
namespace Tower.Normalize
open Construction Cohom Linear SemidirectProduct

variable {ι M C : Type} [Group M] [CommGroup C] [Fintype ι] [DecidableEq ι]
  (d : Datum M C)

section Projections
variable {E : Type} [Group E] (s : E →* Total ι d)

/-- The row coordinate is a homomorphism on the kernel of κ. -/
def rowHom (h : ∀ x, (s x).right.right = 1) : E →* W ι :=
  MonoidHom.mk' (fun x => (s x).right.left) (by
    intro x y
    change (s (x*y)).right.left = (s x).right.left * (s y).right.left
    rw [map_mul, mul_row, h, map_one, MulAut.one_apply])

/-- The action of the middle coordinate is always multiplicative. -/
def reprHom : E →* MulAut C :=
  MonoidHom.mk' (fun x => d.ρ (s x).left.right) (by
    intro x y
    rw [map_mul, mul_mid, map_mul, map_mul, d.trivial, one_mul])

def vecHom (h : ∀ x, (s x).right.right = 1)
    (ht : ∀ x, d.ρ (s x).left.right = 1) : E →* (ι → C) :=
  MonoidHom.mk' (fun x => (s x).left.left) (by
    intro x y
    change (s (x*y)).left.left = (s x).left.left * (s y).left.left
    rw [map_mul, mul_vec, h, map_one, MulAut.one_apply]
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, baseAct_apply, ht, MulAut.one_apply])

def midHom (h : ∀ x, (s x).right.right = 1)
    (ht : ∀ x y, dot (s x).right.left.toAdd (s y).left.left = 1) : E →* M :=
  MonoidHom.mk' (fun x => (s x).left.right) (by
    intro x y
    rw [map_mul, mul_mid, h, map_one, MulAut.one_apply, ht, map_one, one_mul])

/-- An injective map into an isomorphic finite coordinate group
has invertible restriction as soon as all other coordinates vanish. -/
theorem restrictFinite [Finite E] (j : E →* Total ι d) (a : E → E)
    (hi : Function.Injective j) (hs : Function.Injective s)
    (he : ∀ x, s x = j (a x)) : ∃ f : MulAut E, ∀ x, s x = j (f x) := by
  let f : E →* E := MonoidHom.mk' a (by
    intro x y
    apply hi
    rw [← he, map_mul, map_mul, he x, he y])
  have hinj : Function.Injective f := by
    intro x y h
    apply hs
    rw [he, he]
    exact congrArg j h
  exact ⟨MulEquiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩,he⟩

end Projections

/-- Read the three relevant coordinates across a conjugation by a matrix. -/
theorem matrix_coords (k : G₂ ι) (x y : Total ι d)
    (h : mat d k * x * (mat d k)⁻¹ = y) :
    y.left.left = tensor d.exp k x.left.left ∧
    y.left.right = x.left.right ∧
    y.right.left = dual ι k x.right.left := by
  rw [mul_inv_eq_iff_eq_mul] at h
  have hl := congrArg SemidirectProduct.left h
  have hr := congrArg (fun t => t.right.left) h
  rw [mul_left, mul_left, mat_left, mat_right, one_mul, map_one, mul_one, action_inr] at hl
  change (mat d k * x).right.left = (y * mat d k).right.left at hr
  rw [mul_row, mul_row, mat_right, left_inr, right_inr, one_mul, map_one, mul_one] at hr
  have hmid := congrArg SemidirectProduct.right hl.symm
  exact ⟨congrArg SemidirectProduct.left hl.symm, hmid, hr.symm⟩

variable (hd : 4 ≤ Fintype.card ι) (α : MulAut (Total ι d))
  (h : ∀ x, kappa d (α x) = kappa d x)
  (hm : ∀ k, α (mat d k) = mat d k)

include hm in
theorem apply_conjugate (k : G₂ ι) (x y : Total ι d)
    (hxy : mat d k * x * (mat d k)⁻¹ = y) :
    mat d k * α x * (mat d k)⁻¹ = α y := by
  rw [← hxy, map_mul, map_mul, map_inv, hm]

include h hm hd in
/-- On the tensor factor, the row projection vanishes by disjointness
of the natural module and its dual. The remaining middle projection
vanishes by the absence of coinvariants. -/
theorem vector_restriction [Finite C] :
    ∃ a : MulAut (ι → C), ∀ v, α (vec d v) = vec d (a v) := by
  let s := α.toMonoidHom.comp (vec d)
  have hκ (v) : (s v).right.right = 1 := h (vec d v)
  have he (k : G₂ ι) (v : ι → C) :
      mat d k * s v * (mat d k)⁻¹ = s (tensor d.exp k v) :=
    apply_conjugate d α hm k _ _ (mat_vec d k v)
  have hw (v) : (s v).right.left = 1 :=
    tensor_to_row_zero d.exp hd (rowHom d s hκ)
      (fun k u => (matrix_coords d k _ _ (he k u)).2.2) v
  have hz (x y) : dot (s x).right.left.toAdd (s y).left.left = 1 := by
    rw [hw]
    exact dot_zero _
  have hm' (v) : (s v).left.right = 1 :=
    tensor_coinvariant d.exp hd (midHom d s hκ hz)
      (fun k u => (matrix_coords d k _ _ (he k u)).2.1) v
  refine restrictFinite d s (vec d) (fun v => (s v).left.left)
    (vec_injective d) (α.injective.comp (vec_injective d)) ?_
  intro v
  exact SemidirectProduct.ext (SemidirectProduct.ext rfl (hm' v))
      (SemidirectProduct.ext (hw v) (hκ v))

include h hm hd in
/-- The row projection on the image of W intertwines the two row actions.
It is injective once the other two coordinates are shown to be trivial,
so it is the identity over the binary field. -/
theorem row_restriction (w : W ι) : α (row d w) = row d w := by
  let s := α.toMonoidHom.comp (row d)
  have hκ (v) : (s v).right.right = 1 := h (row d v)
  have he (k : G₂ ι) (v : W ι) :
      mat d k * s v * (mat d k)⁻¹ = s (dual ι k v) :=
    apply_conjugate d α hm k _ _ (mat_row d k v)
  have ht (v) : d.ρ (s v).left.right = 1 :=
    dual_coinvariant hd (reprHom d s)
      (fun k u => congrArg d.ρ (matrix_coords d k _ _ (he k u)).2.1) v
  have hv (v) : (s v).left.left = 1 :=
    row_to_tensor_zero d.exp hd (vecHom d s hκ ht)
      (fun k u => (matrix_coords d k _ _ (he k u)).1) v
  have hz (x y) : dot (s x).right.left.toAdd (s y).left.left = 1 := by
    rw [hv, dot_one]
  have hm' (v) : (s v).left.right = 1 :=
    dual_coinvariant hd (midHom d s hκ hz)
      (fun k u => (matrix_coords d k _ _ (he k u)).2.1) v
  let r := rowHom d s hκ
  have hs (v) : s v = row d (r v) :=
    SemidirectProduct.ext (SemidirectProduct.ext (hv v) (hm' v))
      (SemidirectProduct.ext rfl (hκ v))
  have hr : Function.Injective r := by
    intro v u h₀
    apply row_injective d (ι := ι)
    apply α.injective
    change s v = s u
    rw [hs, hs, h₀]
  have hw := row_rigid hd r hr (fun k u => (matrix_coords d k _ _ (he k u)).2.2) w
  exact (hs w).trans (congrArg (row d) hw)

include hm hd in
/-- The middle group is the centralizer of the matrices. -/
theorem middle_restriction [Finite M] :
    ∃ η : MulAut M, ∀ m, α (mid d m) = mid d (η m) := by
  let s := α.toMonoidHom.comp (mid d)
  refine restrictFinite d s (mid d) (fun m => (s m).left.right)
    (mid_injective d) (α.injective.comp (mid_injective d)) ?_
  intro m
  apply centralizer_mat d hd
  intro k
  apply mul_inv_eq_iff_eq_mul.mp
  exact apply_conjugate d α hm k _ _ (para_mid d (inr k) m)

include h hm hd in
/-- Matrix-fixing form of the normalization lemma. -/
theorem fixed_pair [Finite M] [Finite C] :
    ∃! p : Pair d d, α = p.total ι := by
  obtain ⟨a,ha⟩ := vector_restriction d hd α h hm
  obtain ⟨η,hη⟩ := middle_restriction d hd α hm
  exact Construction.normalized d d hd α a η ha hη (row_restriction d hd α h hm) hm

/-! ## Uniqueness of the four parameters -/

/-- The four parameters in the normal form. -/
structure NormalForm (ι : Type) [Fintype ι] [DecidableEq ι] (d : Datum M C) where
  v : ι → C
  w : W ι
  k : G₂ ι
  p : Pair d d

namespace NormalForm
variable {d} (u : NormalForm ι d)

def conjugator : Total ι d := vec d u.v * row d u.w * mat d u.k

def realize : MulAut (Total ι d) := MulAut.conj u.conjugator * u.p.total ι

theorem formula : u.realize = MulAut.conj (vec d u.v) * MulAut.conj (row d u.w) *
    MulAut.conj (mat d u.k) * u.p.total ι := by
  rw [realize, conjugator, map_mul, map_mul]

theorem left_coord : u.conjugator.left.left = u.v := by
  rw [conjugator, mul_vec, mul_vec]
  simp

theorem right_coord : u.conjugator.right = ⟨u.w,u.k⟩ := by
  rw [conjugator, mul_right, mul_right, vec_right, row_right, mat_right, one_mul,
    ← mk_eq_inl_mul_inr]

theorem matrix_image (l : G₂ ι) :
    u.realize (mat d l) = MulAut.conj u.conjugator (mat d l) := by
  rw [realize, MulAut.mul_apply, Pair.total_mat]

theorem kappa_image (x : Total ι d) :
    kappa d (u.realize x) = u.k * kappa d x * u.k⁻¹ := by
  have ha : kappa d u.conjugator = u.k := congrArg SemidirectProduct.right u.right_coord
  have hb : kappa d (u.p.total ι x) = kappa d x := rfl
  rw [realize, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, ha, hb]

include hd in
/-- Two conjugations that agree on the matrices have conjugators differing
by a middle coordinate on the right. -/
theorem same_coords (x y : Total ι d)
    (hc : ∀ k, MulAut.conj x (mat d k) = MulAut.conj y (mat d k)) :
    x.left.left = y.left.left ∧ x.right = y.right := by
  have h (k) : mat d k * (x⁻¹*y) = x⁻¹*y * mat d k := by
    have he : MulAut.conj (x⁻¹*y) (mat d k) = mat d k := by
      rw [map_mul, map_inv, MulAut.mul_apply, ← hc, MulAut.inv_apply, MulEquiv.symm_apply_apply]
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have hh := centralizer_mat d hd (x⁻¹*y) h
  rw [inv_mul_eq_iff_eq_mul] at hh
  generalize (x⁻¹*y).left.right = m at hh
  rw [hh, mul_vec, mul_right, mid_left, mid_right, left_inr, map_one, map_one, mul_one, mul_one]
  exact ⟨rfl,rfl⟩

include hd in
theorem injective : Function.Injective (realize (ι := ι) (d := d)) := by
  intro a b he
  have h (k : G₂ ι) : MulAut.conj a.conjugator (mat d k) =
      MulAut.conj b.conjugator (mat d k) := by
    rw [← matrix_image, ← matrix_image, he]
  have ⟨hv,hr⟩ := same_coords hd a.conjugator b.conjugator h
  rw [left_coord, left_coord] at hv
  rw [right_coord, right_coord] at hr
  have hw : a.w = b.w := congrArg SemidirectProduct.left hr
  have hk : a.k = b.k := congrArg SemidirectProduct.right hr
  have hp : a.p = b.p := by
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    apply Pair.total_injective (ι := ι)
    rw [formula, formula, hv, hw, hk] at he
    exact mul_left_cancel he
  cases a
  cases b
  simp_all only

end NormalForm

/-! ## Combining the two normalization steps -/

private theorem conj_map {X Y : Type} [Group X] [Group Y] (f : X →* Y) (x u : X) :
    f (MulAut.conj x u) = MulAut.conj (f x) (f u) := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, MulAut.conj_apply]

private theorem untwist {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (a : MulAut Y) (k : X) (u : Y)
    (ha : ∀ l, (a * MulAut.conj ((f k)⁻¹)) (f l) = MulAut.conj u (f l)) (l : X) :
    a (f l) = MulAut.conj (u * f k) (f l) := by
  have h₀ := ha (MulAut.conj k l)
  rw [conj_map, MulAut.mul_apply, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply] at h₀
  rw [map_mul, MulAut.mul_apply, h₀]

include hd in
private theorem assemble [Finite M] [Finite C] (k : G₂ ι)
    (hk : ∀ x, kappa d (α x) = k * kappa d x * k⁻¹)
    (v : ι → C) (w : W ι)
    (ha : ∀ l, (α * MulAut.conj ((mat d k)⁻¹)) (mat d l) =
      (vec d v * row d w) * mat d l * (vec d v * row d w)⁻¹) :
    ∃ p : Pair d d, α = MulAut.conj (vec d v * row d w * mat d k) * p.total ι := by
  let z := vec d v * row d w * mat d k
  have hz : kappa d z = k := by
    rw [show z = vec d v * row d w * mat d k from rfl, map_mul, map_mul]
    change (1 : G₂ ι) * 1 * k = k
    rw [one_mul, one_mul]
  let γ := (MulAut.conj z)⁻¹ * α
  have hγ (x) : kappa d (γ x) = kappa d x := by
    change kappa d (((MulAut.conj z)⁻¹ * α) x) = _
    rw [MulAut.mul_apply, ← map_inv, conj_map, map_inv, hz, map_inv, hk]
    exact MulEquiv.symm_apply_apply (MulAut.conj k) _
  have hγm (l) : γ (mat d l) = mat d l := by
    have hu : α (mat d l) = MulAut.conj z (mat d l) :=
      untwist (mat d) α k (vec d v * row d w) ha l
    change ((MulAut.conj z)⁻¹ * α) (mat d l) = _
    rw [MulAut.mul_apply, hu, MulAut.inv_apply, MulEquiv.symm_apply_apply]
  obtain ⟨p,hp,_⟩ := fixed_pair d hd γ hγ hγm
  exact ⟨p, inv_mul_eq_iff_eq_mul.mp hp⟩

include hd in
/-- The normalization lemma. The matrix factor may initially move by an
arbitrary inner change of coordinates on the quotient. The four parameters
are unique as a tuple. See `NormalForm.formula` for the expanded product. -/
theorem normalization [Finite M] [Finite C]
    (hk : ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹) :
    ∃! u : NormalForm ι d, α = u.realize := by
  obtain ⟨k,hk⟩ := hk
  let β := α * MulAut.conj ((mat d k)⁻¹)
  have hβ (x) : kappa d (β x) = kappa d x := by
    change kappa d ((α * MulAut.conj ((mat d k)⁻¹)) x) = _
    rw [MulAut.mul_apply, hk, conj_map, map_inv, map_inv]
    exact MulEquiv.apply_symm_apply (MulAut.conj k) _
  obtain ⟨v,w,ha⟩ := align d hd β hβ
  obtain ⟨p,hp⟩ := assemble d hd α k hk v w ha
  refine ⟨⟨v,w,k,p⟩,hp,?_⟩
  intro u hu
  exact NormalForm.injective hd (hu.symm.trans hp)

include hd in
theorem normalization_iff [Finite M] [Finite C] :
    (∃! u : NormalForm ι d, α = u.realize) ↔
    (∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹) := by
  constructor
  · rintro ⟨u,hu,_⟩
    rw [hu]
    exact ⟨u.k, u.kappa_image⟩
  · exact normalization d hd α

end Tower.Normalize

-- Equipped
/-! # Realizing groups of normalized automorphisms -/
namespace Tower.Equipped

open Construction Cohom Linear SemidirectProduct

variable {M C N : Type} [Group M] [CommGroup C] [Group N]
  {d : Datum M C} {ι : Type} [Fintype ι] [DecidableEq ι]

structure System (d : Datum M C) (N : Type) [Group N] where
  η : N →* MulAut M
  f : N →* MulAut C
  square : ∀ n c, η n (d.j c) = d.j (f n c)
  intertwine : ∀ n m c, f n (d.ρ m c) = d.ρ (η n m) (f n c)
  faithful : ∀ n, η n = 1 → f n = 1 → n = 1
  j : C →* N
  inner : ∀ c, η (j c) = MulAut.conj (d.j c)
  trivial : ∀ c, f (j c) = 1

/-- Change of coordinates carries inner automorphisms to inner automorphisms. -/
theorem conj_natural {G : Type} [Group G] (α : MulAut G) (x : G) :
    α * MulAut.conj x * α⁻¹ = MulAut.conj (α x) := by
  apply MulEquiv.ext
  intro y
  simp [MulAut.mul_apply, MulAut.conj_apply]

namespace System
variable (S : System d N)

theorem joint {x y : N} (hη : S.η x = S.η y) (hf : S.f x = S.f y) : x = y := by
  apply mul_inv_eq_one.mp
  apply S.faithful <;> rw [map_mul, map_inv, mul_inv_eq_one]
  · exact hη
  · exact hf

/-- The induced datum on the group of compatible pairs. -/
def datum : Datum N C where
  exp := d.exp
  ρ := S.f
  j := S.j
  equiv n c := by
    apply S.joint
    · rw [map_mul, map_mul, map_inv, S.inner, S.inner, conj_natural, S.square]
    · rw [map_mul, map_mul, map_inv, S.trivial, S.trivial, mul_one, mul_inv_cancel]
  trivial := S.trivial

def pair (n : N) : Pair d d where
  η := S.η n
  f := S.f n
  square := S.square n
  intertwine := S.intertwine n

/-- The normalized automorphisms act on the coefficients and middle group
while fixing rows and linear maps pointwise. -/
def lift (ι : Type) [Fintype ι] [DecidableEq ι] : N →* MulAut (Total ι d) where
  toFun n := (S.pair n).total ι
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
    · funext i
      change S.f 1 (x.left.left i) = x.left.left i
      rw [map_one]; rfl
    · change S.η 1 x.left.right = x.left.right
      rw [map_one]; rfl
  map_mul' n m := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
    · funext i
      change S.f (n*m) (x.left.left i) = S.f n (S.f m (x.left.left i))
      rw [map_mul]; rfl
    · change S.η (n*m) x.left.right = S.η n (S.η m x.left.right)
      rw [map_mul]; rfl

theorem lift_pair (n : N) :
    S.lift ι n = (S.pair n).total ι := rfl

theorem lift_inr (n : N) (p : Parabolic ι) : S.lift ι n (inr p) = inr p :=
  SemidirectProduct.ext (map_one ((S.pair n).base ι)) rfl

theorem lift_commutes (n : N) (p : Parabolic ι) :
    Commute (S.lift ι n) (MulAut.conj (inr p)) := by
  have h := conj_natural (S.lift ι n) (inr p)
  rw [S.lift_inr, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The lift of j(c) is conjugation by the old j(c). -/
theorem lift_j (ι : Type) [Fintype ι] [DecidableEq ι] (c : C) :
    S.lift ι (S.j c) = MulAut.conj (mid d (d.j c)) := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.conj_apply, eq_mul_inv_iff_mul_eq, S.lift_pair]
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left, mid_left, mid_right, action_mid, map_one, MulAut.one_apply]
    apply SemidirectProduct.ext
    · funext i
      rw [mul_left, mul_left, Pi.mul_apply, Pi.mul_apply, left_inr, right_inr, baseAct_j,
        map_one, Pi.one_apply, mul_one, one_mul, MulAut.one_apply, Pair.total_vec_coord]
      change S.f (S.j c) _ = _
      rw [S.trivial]; rfl
    · rw [mul_right, mul_right, right_inr, Pair.total_mid_coord]
      change S.η (S.j c) _ * d.j c = _
      rw [S.inner, MulAut.conj_apply, inv_mul_cancel_right]
  · rw [mul_right, mul_right, mid_right, Pair.total_right, one_mul, mul_one]

theorem lower_compat (n : N) (v : ι → C) :
    MulAut.conj (vec d (baseAct ι S.datum n v)) =
      S.lift ι n * MulAut.conj (vec d v) * (S.lift ι n)⁻¹ := by
  rw [conj_natural]
  exact congrArg MulAut.conj ((S.pair n).total_vec v).symm

/-- The tensor subgroup acts by conjugation, and N acts by compatible pairs. -/
def lower (ι : Type) [Fintype ι] [DecidableEq ι] : Base ι S.datum →* MulAut (Total ι d) :=
  SemidirectProduct.lift (MulAut.conj.comp (vec d)) (S.lift ι)
    (fun n => MonoidHom.ext fun v => S.lower_compat n v)

/-- Conjugation by a parabolic element sends the tensor subgroup into
the tensor subgroup times the inner automorphisms supplied by j. -/
theorem para_vec (p : Parabolic ι) (v : ι → C) :
    (inr p : Total ι d) * vec d v * (inr p)⁻¹ =
      vec d (tensor d.exp p.right v) * mid d (d.j (dot p.left.toAdd (tensor d.exp p.right v))) := by
  change inr p * inl (inl v) * (inr p)⁻¹ = inl (inl _) * inl (inr _)
  rw [← map_inv, ← inl_aut, ← map_mul]
  apply congrArg inl
  apply SemidirectProduct.ext
  · simp
  · simp

theorem compat_lower (p : Parabolic ι) (x : Base ι S.datum) :
    S.lower ι (Construction.action S.datum p x) =
      MulAut.conj (inr p) * S.lower ι x * (MulAut.conj (inr p))⁻¹ := by
  change MulAut.conj (vec d (tensor d.exp p.right x.left)) *
    S.lift ι (S.j (dot p.left.toAdd (tensor d.exp p.right x.left)) * x.right) =
    MulAut.conj (inr p) * (MulAut.conj (vec d x.left) * S.lift ι x.right) *
      (MulAut.conj (inr p))⁻¹
  rw [map_mul, S.lift_j, ← mul_assoc, ← map_mul, ← para_vec (d := d)]
  rw [map_mul, map_mul, map_inv]
  simp only [mul_assoc, (S.lift_commutes x.right p).inv_right.eq]

/-- The homomorphism from the new total group to the old automorphism group. -/
def realize (ι : Type) [Fintype ι] [DecidableEq ι] :
    Total ι S.datum →* MulAut (Total ι d) :=
  SemidirectProduct.lift (S.lower ι) (MulAut.conj.comp inr)
    (fun p => MonoidHom.ext fun x => S.compat_lower p x)

theorem unroll (x : Total ι S.datum) :
    S.realize ι x = MulAut.conj (vec d x.left.left) * (S.pair x.left.right).total ι *
      MulAut.conj (inr x.right) := rfl

@[simp] theorem realize_vec (v : ι → C) :
    S.realize ι (vec S.datum v) = MulAut.conj (vec d v) := by
  change S.realize ι (inl (inl v)) = _
  rw [realize, lift_inl, lower, lift_inl]
  rfl

@[simp] theorem realize_mid (ι : Type) [Fintype ι] [DecidableEq ι] (n : N) :
    S.realize ι (mid S.datum n) = (S.pair n).total ι := by
  change S.realize ι (inl (inr n)) = _
  rw [realize, lift_inl, lower, SemidirectProduct.lift_inr]
  rfl

@[simp] theorem realize_row (w : W ι) :
    S.realize ι (row S.datum w) = MulAut.conj (row d w) := by
  change S.realize ι (inr (inl w)) = _
  rw [realize, SemidirectProduct.lift_inr]
  rfl

@[simp] theorem realize_mat (k : G₂ ι) :
    S.realize ι (mat S.datum k) = MulAut.conj (mat d k) := by
  change S.realize ι (inr (inr k)) = _
  rw [realize, SemidirectProduct.lift_inr]
  rfl

/-- Equivalent order of the factors, putting the normalized automorphism last. -/
theorem normalized_form (x : Total ι S.datum) :
    S.realize ι x =
      MulAut.conj (vec d x.left.left * inr x.right) * S.lift ι x.left.right := by
  change MulAut.conj (vec d x.left.left) * S.lift ι x.left.right *
      MulAut.conj (inr x.right) = _
  rw [map_mul, mul_assoc, (S.lift_commutes x.left.right x.right).eq, mul_assoc]

theorem lift_one [Nonempty ι] (n : N) (h : S.lift ι n = 1) : n = 1 := by
  apply S.faithful
  · apply MulEquiv.ext
    intro m
    have he := DFunLike.congr_fun h (mid d m)
    exact congrArg (fun y => y.left.right) he
  · obtain ⟨i⟩ := ‹Nonempty ι›
    apply MulEquiv.ext
    intro c
    have he := DFunLike.congr_fun h (vec d (fun _ => c))
    exact congrArg (fun y => y.left.left i) he

/-- The inner part of a normalized expression centralizes all linear
transformations if the expression acts trivially. It therefore belongs
to the old middle group. Its middle coordinate is one, so it vanishes. -/
theorem realize_injective (hd : 4 ≤ Fintype.card ι) : Function.Injective (S.realize ι) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [MonoidHom.mem_ker, S.normalized_form] at hx
  let y : Total ι d := vec d x.left.left * inr x.right
  have hc (k : G₂ ι) : mat d k * y = y * mat d k := by
    have h := DFunLike.congr_fun hx (mat d k)
    change MulAut.conj y (S.lift ι x.left.right (inr (inr k))) = mat d k at h
    rw [S.lift_inr] at h
    change y * mat d k * y⁻¹ = mat d k at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have hy := centralizer_mat d hd y hc
  have hyl : y.left = inl x.left.left := by simp [y]
  have hyr : y.right = x.right := by simp [y]
  rw [hyl, right_inl, map_one] at hy
  change MulAut.conj y * S.lift ι x.left.right = 1 at hx
  rw [hy, map_one, one_mul] at hx
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · have h := congrArg SemidirectProduct.left hyl
      rw [hy, one_left, one_left, left_inl] at h
      exact h.symm
    · exact S.lift_one x.left.right hx
  · rw [← hyr, hy, one_right, one_right]

end System
end Tower.Equipped

-- CoordinateChange
/-! # Recovering the coordinate change from a preserved module -/

namespace Tower.Normalize
open Construction Cohom Multiplicative

variable {ι M C : Type} [Group M] [CommGroup C] [Fintype ι] [DecidableEq ι]

private theorem two_values (c : F) : c = 0 ∨ c = 1 := by revert c; decide

/-- A group automorphism of the additive binary space is represented by one matrix. -/
theorem binary_matrix (f : MulAut (Multiplicative (Vec ι))) :
    ∃! k : G₂ ι, ∀ v : Vec ι, f (ofAdd v) = ofAdd (act k v) := by
  let a : Vec ι ≃+ Vec ι :=
    { toFun x := toAdd (f (ofAdd x))
      invFun x := toAdd (f.symm (ofAdd x))
      left_inv x := congrArg toAdd (f.symm_apply_apply (ofAdd x))
      right_inv x := congrArg toAdd (f.apply_symm_apply (ofAdd x))
      map_add' x y := congrArg toAdd (map_mul f (ofAdd x) (ofAdd y)) }
  let e : Vec ι ≃ₗ[F] Vec ι := a.toLinearEquiv (by
    intro c x
    rcases two_values c with rfl|rfl <;> simp)
  let L := LinearMap.GeneralLinearGroup.ofLinearEquiv e
  let k : G₂ ι := Matrix.GeneralLinearGroup.toLin.symm L
  have hk (v : Vec ι) : f (ofAdd v) = ofAdd (act k v) := by
    apply toAdd.injective
    change L.val v = k.val.mulVec v
    rw [← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.toLin_apply,
      show Matrix.GeneralLinearGroup.toLin k = L from MulEquiv.apply_symm_apply _ _]
  refine ⟨k,hk,?_⟩
  intro l hl
  exact act_ext (fun v => ofAdd.injective ((hl v).symm.trans (hk v)))

/-- Forget the last coefficient. Its kernel is the distinguished line. -/
def forgetLine : V ι →* Multiplicative (Vec ι) where
  toFun v := ofAdd v.toAdd.1
  map_one' := rfl
  map_mul' _ _ := rfl

def splitLine : Multiplicative (Vec ι) →* V ι where
  toFun u := ofAdd (u.toAdd, 0)
  map_one' := rfl
  map_mul' _ _ := by
    apply toAdd.injective
    apply Prod.ext
    · rfl
    · exact (zero_add (0 : F)).symm

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem forget_split (v : Multiplicative (Vec ι)) : forgetLine (splitLine v) = v := rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem forget_b : forgetLine (b : V ι) = 1 := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem line_cases (v : V ι) :
    v = splitLine (forgetLine v) ∨ v = splitLine (forgetLine v) * b := by
  rcases two_values v.toAdd.2 with h|h
  · left
    apply toAdd.injective
    exact Prod.ext rfl h
  · right
    apply toAdd.injective
    change v.toAdd = (v.toAdd.1, (0 : F)) + line 1
    simp [line, Prod.mk_add_mk]
    exact Prod.ext rfl h

private def descendHom (f : MulAut (V ι)) : W ι →* W ι :=
  forgetLine.comp (f.toMonoidHom.comp splitLine)

omit [Fintype ι] [DecidableEq ι] in
private theorem descendHom_apply (f : MulAut (V ι)) (hb : f b = b) (v : V ι) :
    descendHom f (forgetLine v) = forgetLine (f v) := by
  change forgetLine (f (splitLine (forgetLine v))) = _
  rcases line_cases v with h|h
  · exact congrArg (fun u => forgetLine (f u)) h.symm
  · conv => rhs; rw [h, map_mul, hb, map_mul, forget_b, mul_one]

/-- An automorphism preserving the line descends to the vector quotient. -/
def descend (f : MulAut (V ι)) (hb : f b = b) : MulAut (W ι) where
  toFun := descendHom f
  invFun := descendHom f.symm
  left_inv v := by
    change descendHom f.symm (forgetLine (f (splitLine v))) = v
    have h : f.symm b = b := f.injective ((f.apply_symm_apply b).trans hb.symm)
    rw [descendHom_apply f.symm h, f.symm_apply_apply, forget_split]
  right_inv v := by
    change descendHom f (forgetLine (f.symm (splitLine v))) = v
    rw [descendHom_apply f hb, f.apply_symm_apply, forget_split]
  map_mul' := map_mul (descendHom f)

omit [Fintype ι] [DecidableEq ι] in
theorem descend_apply (f : MulAut (V ι)) (hb : f b = b) (v : V ι) :
    descend f hb (forgetLine v) = forgetLine (f v) := descendHom_apply f hb v

variable (d : Datum M C) (α : MulAut (Total ι d))

/-- Transport the automorphism along the given embedding. -/
theorem restrict_image {E : Type} [Group E] [Finite E] (i : E →* Total ι d)
    (hi : Function.Injective i) (ha : ∀ x, α x ∈ i.range ↔ x ∈ i.range) :
    ∃ f : MulAut E, ∀ v, α (i v) = i (f v) := by
  have mem (v : E) : ∃ w, i w = α (i v) := (ha _).mpr ⟨v,rfl⟩
  choose a he using mem
  exact restrictFinite d (α.toMonoidHom.comp i) i a hi (α.injective.comp hi)
    (fun v => (he v).symm)

private theorem recover (f : MulAut (Multiplicative (Vec ι)))
    (h : ∀ x v, f (ofAdd (act (kappa d x) v)) =
      ofAdd (act (kappa d (α x)) (toAdd (f (ofAdd v))))) :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ := by
  obtain ⟨k,hk,_⟩ := binary_matrix f
  refine ⟨k, ?_⟩
  intro x
  apply eq_mul_inv_iff_mul_eq.mpr
  apply act_ext
  intro v
  rw [act_mul, act_mul]
  have a := h x v
  rw [hk, hk, toAdd_ofAdd] at a
  exact ofAdd.injective a.symm

/-- Criterion for a preserved natural vector subgroup. -/
theorem kappa_of_vec (i : Multiplicative (Vec ι) →* Total ι d)
    (hi : Function.Injective i)
    (he : ∀ x v, i (ofAdd (act (kappa d x) v)) = x * i (ofAdd v) * x⁻¹)
    (ha : ∀ x, α x ∈ i.range ↔ x ∈ i.range) :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ := by
  obtain ⟨f,hf⟩ := restrict_image d α i hi ha
  apply recover d α f
  intro x v
  apply hi
  rw [← hf, he, he, ofAdd_toAdd, map_mul, map_mul, map_inv, hf]

theorem forget_action (x : Total ι d) (v : V ι) :
    forgetLine (Natural.onTotal ι d x v) = ofAdd (act (kappa d x) (forgetLine v).toAdd) := by
  change forgetLine (Natural.natural ι x.right v) = _
  rw [Natural.formula]
  rfl

variable (i : V ι →* Total ι d) (hi : Function.Injective i)
  (he : ∀ x v, i (Natural.onTotal ι d x v) = x * i v * x⁻¹)
  (ha : ∀ x, α x ∈ i.range ↔ x ∈ i.range)

include hi he in
theorem transport_action (f : MulAut (V ι)) (hf : ∀ v, α (i v) = i (f v))
    (x : Total ι d) (v : V ι) :
    f (Natural.onTotal ι d x v) = Natural.onTotal ι d (α x) (f v) := by
  apply hi
  rw [← hf, he, he, map_mul, map_mul, map_inv, hf]

include hi he ha in
/-- Criterion for a preserved extension of the natural module by its fixed line. -/
theorem kappa_of_module (hb : α (i b) = i b) :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ := by
  obtain ⟨f,hf⟩ := restrict_image d α i hi ha
  have hfb : f b = b := hi ((hf b).symm.trans hb)
  apply recover d α (descend f hfb)
  intro x v
  let u := splitLine (ofAdd v)
  change descend f hfb (ofAdd (act (kappa d x) (forgetLine u).toAdd)) =
    ofAdd (act (kappa d (α x)) (descend f hfb (forgetLine u)).toAdd)
  rw [← forget_action, descend_apply, transport_action d α i hi he f hf, forget_action,
    descend_apply]

include hi he ha in
/-- The fixed vector is forced since there is just one nonidentity fixed point
for the given action. -/
theorem fixed_embedded_line : α (i b) = i b := by
  obtain ⟨f,hf⟩ := restrict_image d α i hi ha
  have h := Cohom.socle (Natural.actionHyp (ι := ι) d)
  have fixed (x : Total ι d) : Natural.onTotal ι d x (f b) = f b := by
    obtain ⟨y,rfl⟩ := α.surjective x
    rw [← transport_action d α i hi he f hf, h.fixed]
  rcases h.unique (f b) fixed with h₀|h₁
  · exact (h.nonzero (f.injective (h₀.trans (map_one f).symm))).elim
  · rw [hf, h₁]

include hi he ha in
theorem kappa_of_module_auto :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ :=
  kappa_of_module d α i hi he ha (fixed_embedded_line d α i hi he ha)

end Tower.Normalize

-- Recover
/-! # Recovering the stabilizer of the embedded module -/

noncomputable section
namespace Tower.Recover

open Construction Cohom Linear Subgroup SemidirectProduct Equipped Normalize Model

variable {M C ι : Type} [Group M] [CommGroup C] (d : Datum M C)

/-- The element j(c) acts trivially on the marked subgroup. -/
def inner : C →* L d.j where
  toFun c := ⟨(1, MulAut.conj (d.j c)), by
    intro a
    change d.j c * d.j a * (d.j c)⁻¹ = d.j a
    rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]⟩
  map_one' := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change MulAut.conj (d.j 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    refine Prod.ext (one_mul _).symm ?_
    change MulAut.conj (d.j (x*y)) = MulAut.conj (d.j x) * MulAut.conj (d.j y)
    rw [map_mul, map_mul]

/-- Since j is injective, preserving its square forces equivariance. -/
theorem intertwines (hj : Function.Injective d.j) (p : L d.j) (m : M) (c : C) :
    p.val.1 (d.ρ m c) = d.ρ (p.val.2 m) (p.val.1 c) := by
  apply hj
  rw [← p.property, d.equiv, map_mul, map_mul, map_inv, p.property, d.equiv]

/-- The normalized automorphisms and their action on C. -/
def system (hj : Function.Injective d.j) : System d (L d.j) where
  η := (MonoidHom.snd _ _).comp (L d.j).subtype
  f := (MonoidHom.fst _ _).comp (L d.j).subtype
  square p := p.property
  intertwine := intertwines d hj
  faithful _ hη hf := Subtype.ext (Prod.ext hf hη)
  j := inner d
  inner _ := rfl
  trivial _ := rfl

@[simp] theorem system_η (hj : Function.Injective d.j) (p : L d.j) :
    (system d hj).η p = p.val.2 := rfl
@[simp] theorem system_f (hj : Function.Injective d.j) (p : L d.j) :
    (system d hj).f p = p.val.1 := rfl
@[simp] theorem system_j (hj : Function.Injective d.j) (c : C) :
    ((system d hj).datum.j c).val = (1, MulAut.conj (d.j c)) := rfl

/-- A normalized pair yields a unique element of the middle group. -/
def ofPair (p : Pair d d) : L d.j := ⟨(p.f, p.η), p.square⟩

@[simp] theorem pair_ofPair (hj : Function.Injective d.j) (p : Pair d d) :
    (system d hj).pair (ofPair d p) = p := rfl

variable (z : C) (hj : Function.Injective d.j) (hz : z ≠ 1)
  (hc : ∀ q, q ∈ center M ↔ q = 1 ∨ q = d.j z)

include hc in
/-- Every automorphism fixes the generator of the two-element center. -/
theorem fixes_center (η : MulAut M) : η (d.j z) = d.j z := by
  have h : d.j z ∈ center M := (hc _).mpr (Or.inr rfl)
  have h' : η (d.j z) ∈ center M := by
    apply mem_center_iff.mpr
    intro x
    obtain ⟨y,rfl⟩ := η.surjective x
    rw [← map_mul, ← map_mul, mem_center_iff.mp h y]
  rcases (hc _).mp h' with hh | hh
  · have h1 : d.j z = 1 := η.injective (hh.trans (map_one η).symm)
    exact hh.trans h1.symm
  · exact hh

include hj hc in
theorem pair_fixes (p : Pair d d) : p.f z = z :=
  hj ((p.square z).symm.trans (fixes_center d z hc p.η))

include hj hc in
private theorem pair_mask (p : Pair d d) (s : F) : p.f (mask s z) = mask s z := by
  by_cases h : s = 0
  · simp [mask,h]
  · simp [mask,h,pair_fixes d z hj hc p]

variable [Fintype ι] [DecidableEq ι]

include hj hc in
/-- The normalized lifts fix i(B) pointwise. -/
theorem pair_i (p : Pair d d) (v : V ι) :
    p.total ι (Marked.i d z v) = Marked.i d z v := by
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
  · funext l
    exact pair_mask d z hj hc p (v.toAdd.1 l)
  · rw [Pair.total_mid_coord, Marked.i_mid, p.square, pair_mask d z hj hc]

/-- The four coordinates of the normal form read directly from the proposed
total group. -/
def form (x : Total ι (system d hj).datum) : NormalForm ι d :=
  ⟨x.left.left, x.right.left, x.right.right, (system d hj).pair x.left.right⟩

def fromForm (u : NormalForm ι d) : Total ι (system d hj).datum :=
  ⟨⟨u.v, ofPair d u.p⟩, ⟨u.w, u.k⟩⟩

@[simp] theorem form_fromForm (u : NormalForm ι d) :
    form d hj (fromForm d hj u) = u := rfl

@[simp] theorem fromForm_form (x : Total ι (system d hj).datum) :
    fromForm d hj (form d hj x) = x := rfl

include hj hc in
/-- The action on i(B) is the parabolic action on B. -/
theorem form_i (x : Total ι (system d hj).datum) (v : V ι) :
    (form d hj x).realize (Marked.i d z v) =
      Marked.i d z (Natural.natural ι x.right v) := by
  let u := form d hj x
  have hu : u.conjugator.right = x.right := u.right_coord
  have ha : Natural.onTotal ι d u.conjugator = Natural.natural ι x.right :=
    congrArg (Natural.natural ι) hu
  change u.realize (Marked.i d z v) = _
  rw [NormalForm.realize, MulAut.mul_apply, pair_i d z hj hc, MulAut.conj_apply,
    ← Marked.i_equiv d z hj ((hc _).mpr (Or.inr rfl)), ha]

/-- The normal form uses the same realization as the homomorphism attached
to the system. The normalized pair commutes with the parabolic factor. -/
theorem form_realize (x : Total ι (system d hj).datum) :
    (form d hj x).realize = (system d hj).realize ι x := by
  have he : (form d hj x).conjugator = vec d x.left.left * inr x.right := by
    change vec d x.left.left * inr (inl x.right.left) * inr (inr x.right.right) = _
    rw [mul_assoc, ← map_mul, inl_left_mul_inr_right]
  rw [NormalForm.realize, he, System.normalized_form]
  rfl

/-- The realization with its restriction to the embedded module recorded. -/
def toL (hc : ∀ q, q ∈ center M ↔ q = 1 ∨ q = d.j z) :
    Total ι (system d hj).datum →* L (Marked.i (ι := ι) d z) where
  toFun x := ⟨(Natural.natural ι x.right, (system d hj).realize ι x), by
    intro v
    change (system d hj).realize ι x (Marked.i d z v) =
      Marked.i d z (Natural.natural ι x.right v)
    rw [← form_realize, form_i d z hj hc]⟩
  map_one' := Subtype.ext (Prod.ext (map_one (Natural.natural ι))
    (map_one ((system d hj).realize ι)))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul (Natural.natural ι) x.right y.right)
    (map_mul ((system d hj).realize ι) x y))

include hc in
theorem toL_injective (hd : 4 ≤ Fintype.card ι) :
    Function.Injective (toL (ι := ι) d z hj hc) := by
  intro x y h
  exact (system d hj).realize_injective hd (congrArg (fun p => p.val.2) h)

variable [Finite M]

include hj hz hc in
/-- Every stabilizing automorphism induces a change of coordinates on the
matrix quotient. Normalization now gives all four coordinates. -/
theorem toL_surjective (hd : 4 ≤ Fintype.card ι) :
    Function.Surjective (toL (ι := ι) d z hj hc) := by
  intro p
  let : Finite C := Finite.of_injective _ hj
  have hi := Marked.i_injective (ι := ι) d z hj hz
  have hconj := Marked.i_equiv (ι := ι) d z hj ((hc _).mpr (Or.inr rfl))
  have hk := kappa_of_module_auto d p.val.2 (Marked.i d z) hi hconj (L_mem p)
  obtain ⟨u,hu,_⟩ := normalization d hd p.val.2 hk
  refine ⟨fromForm d hj u, L_ext hi ?_⟩
  change (system d hj).realize ι (fromForm d hj u) = p.val.2
  rw [← form_realize, form_fromForm, hu]

/-- The group isomorphism of Lemma 7. -/
def equiv (hz : z ≠ 1) (hc : ∀ q, q ∈ center M ↔ q = 1 ∨ q = d.j z)
    (hd : 4 ≤ Fintype.card ι) :
    Total ι (system d hj).datum ≃* L (Marked.i (ι := ι) d z) :=
  MulEquiv.ofBijective (toL d z hj hc)
    ⟨toL_injective d z hj hc hd, toL_surjective d z hj hz hc hd⟩

@[simp] theorem equiv_apply (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (system d hj).datum) :
    (equiv d z hj hz hc hd x).val.2 = (system d hj).realize ι x := rfl

@[simp] theorem equiv_restriction (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (system d hj).datum) :
    (equiv d z hj hz hc hd x).val.1 = Natural.natural ι x.right := rfl

end Tower.Recover
end

-- RecoverMark
/-! # Recovering the image of the crossed maps -/

namespace Tower.RecoverMark
open Construction Normalize Cohom Linear SemidirectProduct Subgroup Multiplicative

section General
variable {A B G : Type} [CommGroup A] [CommGroup B] [Group G]
  {ρ : G →* MulAut A} {σ : G →* MulAut B}
  (D : Shear.Data ρ σ)

/-- An automorphism with displacements in the module determines a crossed
map into that module. This is the converse to the definition of θ. -/
theorem mark_iff
    (kill : ∀ q : G → B, (∀ g h, q (g*h) = q g * σ g (q h)) → ∀ b, q (D.i b) = 1)
    (p : Model.L D.i) :
    p ∈ (Model.mark D).range ↔ ∀ x, p.val.2 x * x⁻¹ ∈ D.i.range := by
  constructor
  · rintro ⟨q,rfl⟩ x
    refine ⟨q.val x, ?_⟩
    change D.i (q.val x) = D.i (q.val x) * x * x⁻¹
    rw [mul_inv_cancel_right]
  · intro hx
    have ht (x) : ∃ b, D.i b = p.val.2 x * x⁻¹ := hx x
    choose q hq using ht
    have hc (g h) : q (g*h) = q g * σ g (q h) := by
      apply D.inj
      rw [hq, map_mul, map_mul, mul_inv_rev, D.equiv, hq, hq]
      group
    let f : Model.T σ D.i := ⟨q,hc,kill q hc⟩
    refine ⟨f, Model.L_ext D.inj ?_⟩
    apply MulEquiv.ext
    intro x
    change D.i (q x) * x = p.val.2 x
    rw [hq, inv_mul_cancel_right]

end General

variable {ι M C : Type} [Group M] [CommGroup C] (d : Datum M C) (z : C)
  (hj : Function.Injective d.j)
  (hc : ∀ q : M, q ∈ center M ↔ q = 1 ∨ q = d.j z)
  [Fintype ι] [DecidableEq ι] (hd : 4 ≤ Fintype.card ι)

private theorem mask_iff (c : C) : (∃ r : F, mask r z = c) ↔ c = 1 ∨ c = z := by
  constructor
  · rintro ⟨r,rfl⟩
    by_cases hr : r = 0 <;> simp [mask, hr]
  · rintro (rfl | rfl)
    · exact ⟨0,by simp [mask]⟩
    · exact ⟨1,by simp [mask]⟩

include hc in
private theorem mask_mid (m : M) :
    (∃ r : F, d.j (mask r z) = m) ↔ m ∈ center M := by
  rw [hc]
  constructor
  · rintro ⟨r,rfl⟩
    by_cases hr : r = 0 <;> simp [mask, hr]
  · rintro (rfl | rfl)
    · exact ⟨0,by simp [mask]⟩
    · exact ⟨1,by simp [mask]⟩

private theorem i_move (v : V ι) (x : Total ι d) :
    (Marked.i d z v * x).left.left = (fun j => mask (v.toAdd.1 j) z) * x.left.left ∧
    (Marked.i d z v * x).left.right = d.j (mask v.toAdd.2 z) * x.left.right ∧
    (Marked.i d z v * x).right = x.right := by
  rw [mul_vec, mul_mid, mul_right, Marked.i_right, Marked.i_mid, Marked.i_vec, baseAct_j,
    one_right, one_left, map_one, MulAut.one_apply, MulAut.one_apply, toAdd_one,
    dot_zero, map_one, one_mul, one_mul]
  exact ⟨rfl,rfl,rfl⟩

include hc in
/-- A test for two elements to lie in the same coset of the embedded module.
The tensor comparison is coordinatewise and the middle comparison uses Z(M). -/
theorem displacement (x y : Total ι d) :
    y * x⁻¹ ∈ (Marked.i d z).range ↔
      y.right = x.right ∧
      (∀ j, y.left.left j * (x.left.left j)⁻¹ = 1 ∨ y.left.left j * (x.left.left j)⁻¹ = z) ∧
      y.left.right * x.left.right⁻¹ ∈ center M := by
  constructor
  · rintro ⟨v,hv⟩
    have h := i_move d z v x
    rw [eq_mul_inv_iff_mul_eq.mp hv] at h
    refine ⟨h.2.2, fun j => (mask_iff z _).mp ⟨v.toAdd.1 j,?_⟩,
      (mask_mid d z hc _).mp ⟨v.toAdd.2,?_⟩⟩
    · rw [eq_mul_inv_iff_mul_eq]
      exact (congrFun h.1 j).symm
    · exact eq_mul_inv_iff_mul_eq.mpr h.2.1.symm
  · rintro ⟨hr, hv, hm⟩
    choose w hw using fun j => (mask_iff z _).mpr (hv j)
    obtain ⟨r,hj'⟩ := (mask_mid d z hc _).mpr hm
    let v : V ι := ofAdd (w,r)
    refine ⟨v, eq_mul_inv_iff_mul_eq.mpr ?_⟩
    have ht := i_move d z v x
    apply SemidirectProduct.ext
    · apply SemidirectProduct.ext
      · rw [ht.1]
        exact funext fun j => eq_mul_inv_iff_mul_eq.mp (hw j)
      · rw [ht.2.1]
        exact eq_mul_inv_iff_mul_eq.mp hj'
    · exact ht.2.2.trans hr.symm

include hj hc in
theorem pair_iff (p : Pair d d) :
    (∀ x : Total ι d, p.total ι x * x⁻¹ ∈ (Marked.i d z).range) ↔
      ∀ m, p.η m * m⁻¹ ∈ center M := by
  constructor
  · intro h m
    have hm := (displacement d z hc _ _).mp (h (mid d m))
    exact hm.2.2
  · intro hm x
    apply (displacement d z hc _ _).mpr
    refine ⟨rfl, fun j => ?_, hm x.left.right⟩
    let c := x.left.left j
    change p.f c * c⁻¹ = 1 ∨ p.f c * c⁻¹ = z
    have h := (hc _).mp (hm (d.j c))
    rw [p.square, ← map_inv, ← map_mul] at h
    exact h.imp (fun he => hj (he.trans (map_one d.j).symm)) (fun he => hj he)

include hj hc in
/-- Conjugation by a vector already in i(B) acts trivially modulo i(B). -/
theorem inner_move (v : V ι) (x y : Total ι d) :
    (MulAut.conj (Marked.i d z v) y) * x⁻¹ ∈ (Marked.i d z).range ↔
      y * x⁻¹ ∈ (Marked.i d z).range := by
  have hy : MulAut.conj (Marked.i d z v) y * y⁻¹ ∈ (Marked.i d z).range := by
    refine ⟨v * Natural.onTotal ι d y v⁻¹,?_⟩
    rw [map_mul, Marked.i_equiv d z hj ((hc _).mpr (Or.inr rfl)), map_inv,
      MulAut.conj_apply, mul_assoc, mul_assoc, mul_assoc]
  have he := (Marked.i d z).range.mul_mem_cancel_left (y := y*x⁻¹) hy
  rw [mul_assoc, inv_mul_cancel_left] at he
  exact he

include hc hd in
/-- The row and matrix parameters are detected on the matrix subgroup. -/
theorem linear_identity (u : NormalForm ι d)
    (h : ∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range) : u.k = 1 ∧ u.w = 1 := by
  have hp (l : G₂ ι) : (u.realize (mat d l)).right = inr l :=
    ((displacement d z hc _ _).mp (h (mat d l))).1
  have hk : u.k ∈ center (G₂ ι) := by
    apply mem_center_iff.mpr
    intro l
    have he : kappa d (u.realize (mat d l)) = l :=
      congrArg SemidirectProduct.right (hp l)
    rw [u.kappa_image, kappa_apply, mat_right, right_inr] at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  rw [Cohom.center_eq_bot hd] at hk
  refine ⟨hk,dual_fixed hd u.w ?_⟩
  intro l
  have hh := hp l
  rw [u.matrix_image, MulAut.conj_apply, mul_right, mul_right, inv_right, u.right_coord,
    mat_right, mul_inv_eq_iff_eq_mul] at hh
  have hl := congrArg SemidirectProduct.left hh
  rw [mul_left, mul_left, left_inr, right_inr, map_one, mul_one, one_mul] at hl
  exact hl.symm

private theorem vector_move (v : ι → C) (k : G₂ ι) :
    MulAut.conj (vec d v) (mat d k) * (mat d k)⁻¹ =
      vec d (v * (tensor d.exp k v)⁻¹) := by
  rw [MulAut.conj_apply, map_mul, map_inv, ← mat_vec, mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [mul_assoc]

include hc hd in
/-- A transvection extracts one coordinate of v as the displacement
in a different coordinate. -/
theorem vector_line (u : NormalForm ι d)
    (h : ∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range)
    (hu : u.conjugator = vec d u.v) (j : ι) : u.v j = 1 ∨ u.v j = z := by
  obtain ⟨l,hlj,_⟩ := fourth hd j j j
  let k := tr l j hlj
  have ha := h (mat d k)
  rw [u.matrix_image, hu, vector_move] at ha
  let v := u.v * (tensor d.exp k u.v)⁻¹
  have hb : vec d v * (1 : Total ι d)⁻¹ ∈ (Marked.i d z).range := by
    rw [inv_one,mul_one]
    exact ha
  have hh := ((displacement d z hc _ _).mp hb).2.1 l
  change v l * (1 : C)⁻¹ = 1 ∨ v l * (1 : C)⁻¹ = z at hh
  have hv : v l = u.v j := by
    change u.v l * (tensor d.exp (tr l j hlj) u.v l)⁻¹ = u.v j
    rw [tensor_tr, if_pos rfl, mul_comm (u.v l) (u.v j), mul_inv_rev,
      ← mul_assoc, mul_inv_cancel, one_mul, inv_eq_of_mul_eq_one_right (d.exp (u.v j))]
  rw [inv_one, mul_one, hv] at hh
  exact hh

include hj hc in
private theorem marked_vector (u : NormalForm ι d)
    (hu : u.conjugator = vec d u.v)
    (hv : ∀ j, u.v j = 1 ∨ u.v j = z) :
    (∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range) ↔
      ∀ m, u.p.η m * m⁻¹ ∈ center M := by
  have hvec : vec d u.v * (1 : Total ι d)⁻¹ ∈ (Marked.i d z).range := by
    apply (displacement d z hc _ _).mpr
    refine ⟨rfl, fun j => ?_, ?_⟩
    · change u.v j * (1 : C)⁻¹ = 1 ∨ u.v j * (1 : C)⁻¹ = z
      rw [inv_one, mul_one]
      exact hv j
    · simp
  rw [inv_one, mul_one] at hvec
  obtain ⟨v,hv'⟩ := hvec
  rw [← pair_iff (ι := ι) d z hj hc u.p]
  apply forall_congr'
  intro x
  rw [NormalForm.realize, MulAut.mul_apply, hu, ← hv']
  exact inner_move d z hj hc v x _

include hj hc hd in
/-- The complete criterion in normal coordinates. -/
theorem form_iff (u : NormalForm ι d) :
    (∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range) ↔
      u.k = 1 ∧ u.w = 1 ∧ (∀ j, u.v j = 1 ∨ u.v j = z) ∧
      ∀ m, u.p.η m * m⁻¹ ∈ center M := by
  have he (hk : u.k = 1) (hw : u.w = 1) : u.conjugator = vec d u.v := by
    rw [NormalForm.conjugator, hk, hw, map_one, map_one, mul_one, mul_one]
  constructor
  · intro h
    obtain ⟨hk,hw⟩ := linear_identity d z hc hd u h
    have hv := vector_line d z hc hd u h (he hk hw)
    exact ⟨hk, hw, hv, (marked_vector d z hj hc u (he hk hw) hv).mp h⟩
  · rintro ⟨hk,hw,hv,hm⟩
    exact (marked_vector d z hj hc u (he hk hw) hv).mpr hm

section Combined
variable [Finite M]

include hd in
/-- Under the stabilizer isomorphism the mark consists of the tensor
line and precisely the central shears of the middle group. -/
theorem equiv_mark (hz : z ≠ 1)
    (hcomm : ∃ a b : M, a*b = d.j z * (b*a)) (n : ℕ)
    (x : Total ι (Recover.system d hj).datum) :
    Recover.equiv d z hj hz hc hd x ∈
      (Model.mark (Marked.data d z n hj hz ((hc _).mpr (Or.inr rfl)))).range ↔
      x.right = 1 ∧ (∀ j, x.left.left j = 1 ∨ x.left.left j = z) ∧
      ∀ m, x.left.right.val.2 m * m⁻¹ ∈ center M := by
  let D := Marked.data (ι := ι) d z n hj hz ((hc _).mpr (Or.inr rfl))
  have hk := Cohom.restriction_zero hd (Natural.actionHyp d) D
    (Marked.kernel_commutator d z hcomm)
  have ht := mark_iff D hk (Recover.equiv d z hj hz hc hd x)
  have hu := form_iff d z hj hc hd (Recover.form d hj x)
  rw [Recover.form_realize] at hu
  refine ht.trans (hu.trans ?_)
  change (x.right.right = 1 ∧ x.right.left = 1 ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨SemidirectProduct.ext h₂ h₁,h₃,h₄⟩
  · rintro ⟨hr,h₃,h₄⟩
    exact ⟨congrArg SemidirectProduct.right hr, congrArg SemidirectProduct.left hr,h₃,h₄⟩

end Combined

/-! ## The direct product inside the recovered group -/

def shears : Subgroup (Model.L d.j) where
  carrier := {p | ∀ m, p.val.2 m * m⁻¹ ∈ center M}
  one_mem' := by
    intro m
    change m*m⁻¹ ∈ center M
    simp
  mul_mem' {p q} hp hq := by
    intro m
    have h := (center M).mul_mem (hp (q.val.2 m)) (hq m)
    rw [mul_assoc, inv_mul_cancel_left] at h
    exact h
  inv_mem' {p} hp := by
    intro m
    have h := (center M).inv_mem (hp (p.val.2.symm m))
    rw [MulEquiv.apply_symm_apply, mul_inv_rev, inv_inv] at h
    exact h

noncomputable section

/-- The scalar tensor and the middle shear give independent coordinates.
Here the copy of the binary space simply indexes the tensor line. -/
def direct (hc : ∀ q : M, q ∈ center M ↔ q = 1 ∨ q = d.j z) :
    W ι × shears d →* Total ι (Recover.system d hj).datum where
  toFun p := ⟨⟨fun l => mask (p.1.toAdd l) z, p.2.val⟩,1⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply SemidirectProduct.ext
      · funext l
        change mask 0 z = 1
        simp [mask]
      · rfl
    · rfl
  map_mul' p q := by
    let a := (Recover.system d hj).pair p.2.val
    have ha : p.2.val.val.1 z = z := Recover.pair_fixes d z hj hc a
    have hmask (r : F) : p.2.val.val.1 (mask r z) = mask r z := by
      by_cases h : r = 0 <;> simp [mask,h,ha]
    apply SemidirectProduct.ext
    · rw [mul_left]
      change _ = _ * Construction.action (Recover.system d hj).datum 1 _
      rw [map_one, MulAut.one_apply]
      apply SemidirectProduct.ext
      · funext l
        change mask (p.1.toAdd l + q.1.toAdd l) z =
          mask (p.1.toAdd l) z * p.2.val.val.1 (mask (q.1.toAdd l) z)
        rw [hmask, mask_add d.exp]
      · rfl
    · exact (one_mul _).symm

include hc in
theorem direct_injective (hz : z ≠ 1) :
    Function.Injective (direct (ι := ι) d z hj hc) := by
  apply (injective_iff_map_eq_one _).mpr
  intro p he
  apply Prod.ext
  · apply toAdd.injective
    funext l
    have h : mask (p.1.toAdd l) z = 1 := congrArg (fun x => x.left.left l) he
    by_cases hr : p.1.toAdd l = 0
    · exact hr
    · exact (hz (by simpa [mask,hr] using h)).elim
  · exact Subtype.ext (congrArg (fun x => x.left.right) he)

include hc in
theorem direct_iff (x : Total ι (Recover.system d hj).datum) :
    x ∈ (direct d z hj hc).range ↔
      x.right = 1 ∧ (∀ j, x.left.left j = 1 ∨ x.left.left j = z) ∧
      ∀ m, x.left.right.val.2 m * m⁻¹ ∈ center M := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨rfl, fun j => (mask_iff z _).mp ⟨p.1.toAdd j,rfl⟩,p.2.property⟩
  · rintro ⟨hr,hv,hm⟩
    choose u hu using fun j => (mask_iff z _).mpr (hv j)
    exact ⟨(ofAdd u, ⟨x.left.right,hm⟩),
      SemidirectProduct.ext (SemidirectProduct.ext (funext hu) rfl) hr.symm⟩

include hd in
/-- Under the isomorphism of Lemma 7 the image of this embedded direct
product equals the entire subgroup θ(T). -/
theorem direct_image [Finite M] (hz : z ≠ 1)
    (hcomm : ∃ a b : M, a*b = d.j z * (b*a)) (n : ℕ) :
    (direct d z hj hc).range.map (Recover.equiv d z hj hz hc hd).toMonoidHom =
      (Model.mark (Marked.data d z n hj hz ((hc _).mpr (Or.inr rfl)))).range := by
  ext p
  obtain ⟨x,rfl⟩ := (Recover.equiv d z hj hz hc hd).surjective p
  erw [equiv_mark d z hj hc hd hz hcomm n x, ← direct_iff d z hj hc x]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Recover.equiv d z hj hz hc hd).injective he ▸ hy
  · intro h
    exact ⟨x,h,rfl⟩

end
end Tower.RecoverMark

-- Bits
/-! 将布尔命题化为逐位运算，把所有赋值的结果存入一个自然数。 -/
namespace Tower.Bits

def bx (a b : Bool) := a ^^ b
def ba (a b : Bool) := a && b
def bo (a b : Bool) := a || b
def mux (a b c : Bool) := bif a then b else c
def Holds (a : Bool) := a = true

theorem eqH (a b : Bool) : (a = b) ↔ Holds (mux a b (mux b false true)) := by
  cases a <;> cases b <;> simp [mux, Holds]
theorem andH (a b : Bool) : (Holds a ∧ Holds b) ↔ Holds (mux a b false) := by
  cases a <;> simp [mux, Holds]
theorem orH (a b : Bool) : (Holds a ∨ Holds b) ↔ Holds (mux a true b) := by
  cases a <;> simp [mux, Holds]
theorem notH (a : Bool) : ¬ Holds a ↔ Holds (mux a false true) := by
  cases a <;> simp [mux, Holds]
theorem iffH (a b : Bool) : (Holds a ↔ Holds b) ↔ Holds (mux a b (mux b false true)) := by
  cases a <;> cases b <;> simp [mux, Holds]
theorem impH (a b : Bool) : (Holds a → Holds b) ↔ Holds (mux a b true) := by
  cases a <;> simp [mux, Holds]
theorem andB (a b : Bool) : (a && b) = ba a b := rfl
theorem orB (a b : Bool) : (a || b) = bo a b := rfl
theorem xorB (a b : Bool) : (a ^^ b) = bx a b := by cases a <;> cases b <;> rfl
theorem bneB (a b : Bool) : (a != b) = bx a b := by cases a <;> cases b <;> rfl
theorem beqB (a b : Bool) : (a == b) = mux a b (mux b false true) := by cases a <;> cases b <;> rfl
theorem notB (a : Bool) : (!a) = mux a false true := by cases a <;> rfl
theorem iteB (a b c : Bool) [Decidable (Holds a)] : (if Holds a then b else c) = mux a b c := by
  cases a <;> simp [Holds, mux]
theorem decideB (a : Bool) [Decidable (Holds a)] : decide (Holds a) = a := by
  cases a <;> simp [Holds]
end Tower.Bits
/-!
Bit-vector simplifications for the small widths in the construction.
Specialized append lemmas let simp match even after it reduces a width
such as 2 + 3 to a numeral. The second pass maps Boolean formulas to
conditionals evaluated on all rows by the kernel.
-/
namespace Tower.Bits

theorem bitIf {w i : Nat} {x y : BitVec w} {p : Prop} [Decidable p] :
    (if p then x else y).getLsbD i = if p then x.getLsbD i else y.getLsbD i := by
  split <;> rfl

theorem eq2 {x y : BitVec 2} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> simp_all

theorem eq3 {x y : BitVec 3} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 ∧ x.getLsbD 2 = y.getLsbD 2 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> simp_all

theorem eq5 {x y : BitVec 5} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 ∧ x.getLsbD 2 = y.getLsbD 2 ∧ x.getLsbD 3 = y.getLsbD 3 ∧ x.getLsbD 4 = y.getLsbD 4 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem eq6 {x y : BitVec 6} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 ∧ x.getLsbD 2 = y.getLsbD 2 ∧ x.getLsbD 3 = y.getLsbD 3 ∧ x.getLsbD 4 = y.getLsbD 4 ∧ x.getLsbD 5 = y.getLsbD 5 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem iteEq (a b c d : Bool) [Decidable (a = b)] :
    (if a = b then c else d) = mux (mux a b (mux b false true)) c d := by
  cases a <;> cases b <;> simp [mux]
theorem append23 (x : BitVec 2) (y : BitVec 3) (i : Nat) :
    BitVec.getLsbD (w := 5) (x ++ y) i = if i < 3 then y.getLsbD i else x.getLsbD (i - 3) :=
  BitVec.getLsbD_append

theorem append41 (x : BitVec 4) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 5) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append11 (x : BitVec 1) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 2) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append21 (x : BitVec 2) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 3) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append31 (x : BitVec 3) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 4) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append51 (x : BitVec 5) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 6) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

end Tower.Bits
namespace Tower.Bits

/-- 第 k 个输入在 2^n 行真值表中对应的列。 -/
def full (n : ℕ) : ℕ := (1 <<< (2^n)) - 1

def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k =>
    if k = n then full n <<< (2^n)
    else column n k ||| (column n k <<< (2^n))

theorem bit_full (n j : ℕ) : (full n).testBit j = decide (j < 2^n) := by
  simp [full, Nat.shiftLeft_eq]

theorem bit_col (n k j : ℕ) (hk : k < n) :
    (column n k).testBit j = (decide (j < 2^n) && j.testBit k) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [column, pow_succ]
    by_cases e : k = n
    · subst k
      rw [if_pos rfl, Nat.testBit_shiftLeft, bit_full]
      by_cases h : j < 2^n
      · simp [Nat.testBit_lt_two_pow h, Nat.not_le.mpr h]
      by_cases h' : j < 2^n * 2
      · have he : j.testBit n = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
          (by omega) (by rw [pow_succ]; omega)
        simp [he, h', show j - 2^n < 2^n by omega, show j ≥ 2^n by omega]
      simp [h', show ¬ j - 2^n < 2^n by omega]
    have lt : k < n := by omega
    rw [if_neg e,Nat.testBit_or,Nat.testBit_shiftLeft,ih j lt,ih _ lt]
    by_cases h : j < 2^n
    · simp [h, Nat.not_le.mpr h, show j < 2^n * 2 by omega]
    by_cases h' : j < 2^n * 2
    · have he := Nat.testBit_two_pow_add_gt lt (j - 2^n)
      rw [Nat.add_sub_of_le (by omega)] at he
      simp [h, h', he, show j - 2^n < 2^n by omega, show j ≥ 2^n by omega]
    simp [h, h', show ¬ j - 2^n < 2^n by omega]

def atRow {n : ℕ} (r : Fin (2^n)) (m : ℕ) : Bool := m.testBit r.val

theorem rows (f : ℕ → Bool) (n : ℕ) :
    ∃ r : Fin (2^n), ∀ k, k < n → f k = atRow r (column n k) := by
  induction n with
  | zero => exact ⟨0,by intros; omega⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    have h := i.isLt
    let j := if f n then 2^n + i.val else i.val
    have hj : j < 2^(n+1) := by unfold j; rw [pow_succ]; split <;> omega
    refine ⟨⟨j,hj⟩,?_⟩
    intro k hk
    change f k = (column (n+1) k).testBit j
    rw [bit_col _ _ _ hk, decide_eq_true hj, Bool.true_and]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · unfold j
      split <;> simp_all only [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h,
        Bool.not_false, Bool.not_eq_true]
    have he := hi k lt
    unfold atRow at he
    rw [bit_col _ _ _ lt, decide_eq_true h, Bool.true_and] at he
    unfold j
    split <;> simp only [Nat.testBit_two_pow_add_gt lt, he]

variable {n : ℕ} (r : Fin (2^n))
def flag (n w x i : ℕ) := if (OfNat.ofNat x : BitVec w).getLsbD i then full n else 0
theorem yes : true = atRow r (full n) := by simp [atRow, bit_full]
theorem no : false = atRow r 0 := by simp [atRow]
theorem lit (w x i : ℕ) :
    (OfNat.ofNat x : BitVec w).getLsbD i =
      atRow r (flag n w x i) := by
  unfold flag
  split <;> simp_all [atRow, bit_full]

def select (n a b c : ℕ) := (a &&& b) ||| ((full n ^^^ a) &&& c)
theorem combine (a b c : ℕ) :
    mux (atRow r a) (atRow r b) (atRow r c) = atRow r (select n a b c) := by
  simp only [atRow,select,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,bit_full,
    decide_eq_true r.isLt]
  cases a.testBit r.val <;> simp [mux]

theorem ops (a b : ℕ) :
    bx (atRow r a) (atRow r b) = atRow r (a ^^^ b) ∧
    ba (atRow r a) (atRow r b) = atRow r (a &&& b) ∧
    bo (atRow r a) (atRow r b) = atRow r (a ||| b) := by
  simp [bx,ba,bo,atRow]
theorem check {m : ℕ} (h : m = full n) : Holds (atRow r m) := by
  rw [h, ← yes]; rfl

end Tower.Bits

open Tower.Bits (atRow column rows eq2 eq3 eq5 eq6 bitIf iteEq append23 append51
  append41 append31 append21 append11 eqH andH orH notH iffH impH andB orB xorB bneB beqB
  notB iteB decideB yes no lit ops)
theorem Tower.Bits.row666 (a0 : BitVec 6) (a1 : BitVec 6) (a2 : BitVec 6) :
    ∃ r : Fin (2^18),
      a0.getLsbD 0 = atRow r (column 18 0) ∧
      a0.getLsbD 1 = atRow r (column 18 1) ∧
      a0.getLsbD 2 = atRow r (column 18 2) ∧
      a0.getLsbD 3 = atRow r (column 18 3) ∧
      a0.getLsbD 4 = atRow r (column 18 4) ∧
      a0.getLsbD 5 = atRow r (column 18 5) ∧
      a1.getLsbD 0 = atRow r (column 18 6) ∧
      a1.getLsbD 1 = atRow r (column 18 7) ∧
      a1.getLsbD 2 = atRow r (column 18 8) ∧
      a1.getLsbD 3 = atRow r (column 18 9) ∧
      a1.getLsbD 4 = atRow r (column 18 10) ∧
      a1.getLsbD 5 = atRow r (column 18 11) ∧
      a2.getLsbD 0 = atRow r (column 18 12) ∧
      a2.getLsbD 1 = atRow r (column 18 13) ∧
      a2.getLsbD 2 = atRow r (column 18 14) ∧
      a2.getLsbD 3 = atRow r (column 18 15) ∧
      a2.getLsbD 4 = atRow r (column 18 16) ∧
      a2.getLsbD 5 = atRow r (column 18 17) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a1.getLsbD 5, a2.getLsbD 0, a2.getLsbD 1, a2.getLsbD 2, a2.getLsbD 3, a2.getLsbD 4, a2.getLsbD 5].getD k false) 18
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide),h 16 (by decide),h 17 (by decide)⟩

theorem Tower.Bits.row6 (a0 : BitVec 6) :
    ∃ r : Fin (2^6),
      a0.getLsbD 0 = atRow r (column 6 0) ∧
      a0.getLsbD 1 = atRow r (column 6 1) ∧
      a0.getLsbD 2 = atRow r (column 6 2) ∧
      a0.getLsbD 3 = atRow r (column 6 3) ∧
      a0.getLsbD 4 = atRow r (column 6 4) ∧
      a0.getLsbD 5 = atRow r (column 6 5) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5].getD k false) 6
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)⟩

theorem Tower.Bits.row66 (a0 : BitVec 6) (a1 : BitVec 6) :
    ∃ r : Fin (2^12),
      a0.getLsbD 0 = atRow r (column 12 0) ∧
      a0.getLsbD 1 = atRow r (column 12 1) ∧
      a0.getLsbD 2 = atRow r (column 12 2) ∧
      a0.getLsbD 3 = atRow r (column 12 3) ∧
      a0.getLsbD 4 = atRow r (column 12 4) ∧
      a0.getLsbD 5 = atRow r (column 12 5) ∧
      a1.getLsbD 0 = atRow r (column 12 6) ∧
      a1.getLsbD 1 = atRow r (column 12 7) ∧
      a1.getLsbD 2 = atRow r (column 12 8) ∧
      a1.getLsbD 3 = atRow r (column 12 9) ∧
      a1.getLsbD 4 = atRow r (column 12 10) ∧
      a1.getLsbD 5 = atRow r (column 12 11) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a1.getLsbD 5].getD k false) 12
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide)⟩

theorem Tower.Bits.row6660 (a0 : BitVec 6) (a1 : BitVec 6) (a2 : BitVec 6) (a3 : Bool) :
    ∃ r : Fin (2^19),
      a0.getLsbD 0 = atRow r (column 19 0) ∧
      a0.getLsbD 1 = atRow r (column 19 1) ∧
      a0.getLsbD 2 = atRow r (column 19 2) ∧
      a0.getLsbD 3 = atRow r (column 19 3) ∧
      a0.getLsbD 4 = atRow r (column 19 4) ∧
      a0.getLsbD 5 = atRow r (column 19 5) ∧
      a1.getLsbD 0 = atRow r (column 19 6) ∧
      a1.getLsbD 1 = atRow r (column 19 7) ∧
      a1.getLsbD 2 = atRow r (column 19 8) ∧
      a1.getLsbD 3 = atRow r (column 19 9) ∧
      a1.getLsbD 4 = atRow r (column 19 10) ∧
      a1.getLsbD 5 = atRow r (column 19 11) ∧
      a2.getLsbD 0 = atRow r (column 19 12) ∧
      a2.getLsbD 1 = atRow r (column 19 13) ∧
      a2.getLsbD 2 = atRow r (column 19 14) ∧
      a2.getLsbD 3 = atRow r (column 19 15) ∧
      a2.getLsbD 4 = atRow r (column 19 16) ∧
      a2.getLsbD 5 = atRow r (column 19 17) ∧
      a3 = atRow r (column 19 18) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a1.getLsbD 5, a2.getLsbD 0, a2.getLsbD 1, a2.getLsbD 2, a2.getLsbD 3, a2.getLsbD 4, a2.getLsbD 5, a3].getD k false) 19
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide),h 16 (by decide),h 17 (by decide),h 18 (by decide)⟩

theorem Tower.Bits.row66600 (a0 : BitVec 6) (a1 : BitVec 6) (a2 : BitVec 6) (a3 : Bool) (a4 : Bool) :
    ∃ r : Fin (2^20),
      a0.getLsbD 0 = atRow r (column 20 0) ∧
      a0.getLsbD 1 = atRow r (column 20 1) ∧
      a0.getLsbD 2 = atRow r (column 20 2) ∧
      a0.getLsbD 3 = atRow r (column 20 3) ∧
      a0.getLsbD 4 = atRow r (column 20 4) ∧
      a0.getLsbD 5 = atRow r (column 20 5) ∧
      a1.getLsbD 0 = atRow r (column 20 6) ∧
      a1.getLsbD 1 = atRow r (column 20 7) ∧
      a1.getLsbD 2 = atRow r (column 20 8) ∧
      a1.getLsbD 3 = atRow r (column 20 9) ∧
      a1.getLsbD 4 = atRow r (column 20 10) ∧
      a1.getLsbD 5 = atRow r (column 20 11) ∧
      a2.getLsbD 0 = atRow r (column 20 12) ∧
      a2.getLsbD 1 = atRow r (column 20 13) ∧
      a2.getLsbD 2 = atRow r (column 20 14) ∧
      a2.getLsbD 3 = atRow r (column 20 15) ∧
      a2.getLsbD 4 = atRow r (column 20 16) ∧
      a2.getLsbD 5 = atRow r (column 20 17) ∧
      a3 = atRow r (column 20 18) ∧
      a4 = atRow r (column 20 19) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a1.getLsbD 5, a2.getLsbD 0, a2.getLsbD 1, a2.getLsbD 2, a2.getLsbD 3, a2.getLsbD 4, a2.getLsbD 5, a3, a4].getD k false) 20
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide),h 16 (by decide),h 17 (by decide),h 18 (by decide),h 19 (by decide)⟩

theorem Tower.Bits.row60 (a0 : BitVec 6) (a1 : Bool) :
    ∃ r : Fin (2^7),
      a0.getLsbD 0 = atRow r (column 7 0) ∧
      a0.getLsbD 1 = atRow r (column 7 1) ∧
      a0.getLsbD 2 = atRow r (column 7 2) ∧
      a0.getLsbD 3 = atRow r (column 7 3) ∧
      a0.getLsbD 4 = atRow r (column 7 4) ∧
      a0.getLsbD 5 = atRow r (column 7 5) ∧
      a1 = atRow r (column 7 6) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1].getD k false) 7
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide)⟩

theorem Tower.Bits.row6600 (a0 : BitVec 6) (a1 : BitVec 6) (a2 : Bool) (a3 : Bool) :
    ∃ r : Fin (2^14),
      a0.getLsbD 0 = atRow r (column 14 0) ∧
      a0.getLsbD 1 = atRow r (column 14 1) ∧
      a0.getLsbD 2 = atRow r (column 14 2) ∧
      a0.getLsbD 3 = atRow r (column 14 3) ∧
      a0.getLsbD 4 = atRow r (column 14 4) ∧
      a0.getLsbD 5 = atRow r (column 14 5) ∧
      a1.getLsbD 0 = atRow r (column 14 6) ∧
      a1.getLsbD 1 = atRow r (column 14 7) ∧
      a1.getLsbD 2 = atRow r (column 14 8) ∧
      a1.getLsbD 3 = atRow r (column 14 9) ∧
      a1.getLsbD 4 = atRow r (column 14 10) ∧
      a1.getLsbD 5 = atRow r (column 14 11) ∧
      a2 = atRow r (column 14 12) ∧
      a3 = atRow r (column 14 13) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a1.getLsbD 5, a2, a3].getD k false) 14
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide)⟩

theorem Tower.Bits.row660 (a0 : BitVec 6) (a1 : BitVec 6) (a2 : Bool) :
    ∃ r : Fin (2^13),
      a0.getLsbD 0 = atRow r (column 13 0) ∧
      a0.getLsbD 1 = atRow r (column 13 1) ∧
      a0.getLsbD 2 = atRow r (column 13 2) ∧
      a0.getLsbD 3 = atRow r (column 13 3) ∧
      a0.getLsbD 4 = atRow r (column 13 4) ∧
      a0.getLsbD 5 = atRow r (column 13 5) ∧
      a1.getLsbD 0 = atRow r (column 13 6) ∧
      a1.getLsbD 1 = atRow r (column 13 7) ∧
      a1.getLsbD 2 = atRow r (column 13 8) ∧
      a1.getLsbD 3 = atRow r (column 13 9) ∧
      a1.getLsbD 4 = atRow r (column 13 10) ∧
      a1.getLsbD 5 = atRow r (column 13 11) ∧
      a2 = atRow r (column 13 12) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a1.getLsbD 5, a2].getD k false) 13
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide)⟩

theorem Tower.Bits.row555 (a0 : BitVec 5) (a1 : BitVec 5) (a2 : BitVec 5) :
    ∃ r : Fin (2^15),
      a0.getLsbD 0 = atRow r (column 15 0) ∧
      a0.getLsbD 1 = atRow r (column 15 1) ∧
      a0.getLsbD 2 = atRow r (column 15 2) ∧
      a0.getLsbD 3 = atRow r (column 15 3) ∧
      a0.getLsbD 4 = atRow r (column 15 4) ∧
      a1.getLsbD 0 = atRow r (column 15 5) ∧
      a1.getLsbD 1 = atRow r (column 15 6) ∧
      a1.getLsbD 2 = atRow r (column 15 7) ∧
      a1.getLsbD 3 = atRow r (column 15 8) ∧
      a1.getLsbD 4 = atRow r (column 15 9) ∧
      a2.getLsbD 0 = atRow r (column 15 10) ∧
      a2.getLsbD 1 = atRow r (column 15 11) ∧
      a2.getLsbD 2 = atRow r (column 15 12) ∧
      a2.getLsbD 3 = atRow r (column 15 13) ∧
      a2.getLsbD 4 = atRow r (column 15 14) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a2.getLsbD 0, a2.getLsbD 1, a2.getLsbD 2, a2.getLsbD 3, a2.getLsbD 4].getD k false) 15
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide)⟩

theorem Tower.Bits.row5 (a0 : BitVec 5) :
    ∃ r : Fin (2^5),
      a0.getLsbD 0 = atRow r (column 5 0) ∧
      a0.getLsbD 1 = atRow r (column 5 1) ∧
      a0.getLsbD 2 = atRow r (column 5 2) ∧
      a0.getLsbD 3 = atRow r (column 5 3) ∧
      a0.getLsbD 4 = atRow r (column 5 4) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4].getD k false) 5
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

theorem Tower.Bits.row55 (a0 : BitVec 5) (a1 : BitVec 5) :
    ∃ r : Fin (2^10),
      a0.getLsbD 0 = atRow r (column 10 0) ∧
      a0.getLsbD 1 = atRow r (column 10 1) ∧
      a0.getLsbD 2 = atRow r (column 10 2) ∧
      a0.getLsbD 3 = atRow r (column 10 3) ∧
      a0.getLsbD 4 = atRow r (column 10 4) ∧
      a1.getLsbD 0 = atRow r (column 10 5) ∧
      a1.getLsbD 1 = atRow r (column 10 6) ∧
      a1.getLsbD 2 = atRow r (column 10 7) ∧
      a1.getLsbD 3 = atRow r (column 10 8) ∧
      a1.getLsbD 4 = atRow r (column 10 9) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4].getD k false) 10
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide)⟩

theorem Tower.Bits.row655 (a0 : BitVec 6) (a1 : BitVec 5) (a2 : BitVec 5) :
    ∃ r : Fin (2^16),
      a0.getLsbD 0 = atRow r (column 16 0) ∧
      a0.getLsbD 1 = atRow r (column 16 1) ∧
      a0.getLsbD 2 = atRow r (column 16 2) ∧
      a0.getLsbD 3 = atRow r (column 16 3) ∧
      a0.getLsbD 4 = atRow r (column 16 4) ∧
      a0.getLsbD 5 = atRow r (column 16 5) ∧
      a1.getLsbD 0 = atRow r (column 16 6) ∧
      a1.getLsbD 1 = atRow r (column 16 7) ∧
      a1.getLsbD 2 = atRow r (column 16 8) ∧
      a1.getLsbD 3 = atRow r (column 16 9) ∧
      a1.getLsbD 4 = atRow r (column 16 10) ∧
      a2.getLsbD 0 = atRow r (column 16 11) ∧
      a2.getLsbD 1 = atRow r (column 16 12) ∧
      a2.getLsbD 2 = atRow r (column 16 13) ∧
      a2.getLsbD 3 = atRow r (column 16 14) ∧
      a2.getLsbD 4 = atRow r (column 16 15) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a2.getLsbD 0, a2.getLsbD 1, a2.getLsbD 2, a2.getLsbD 3, a2.getLsbD 4].getD k false) 16
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide)⟩

theorem Tower.Bits.row665 (a0 : BitVec 6) (a1 : BitVec 6) (a2 : BitVec 5) :
    ∃ r : Fin (2^17),
      a0.getLsbD 0 = atRow r (column 17 0) ∧
      a0.getLsbD 1 = atRow r (column 17 1) ∧
      a0.getLsbD 2 = atRow r (column 17 2) ∧
      a0.getLsbD 3 = atRow r (column 17 3) ∧
      a0.getLsbD 4 = atRow r (column 17 4) ∧
      a0.getLsbD 5 = atRow r (column 17 5) ∧
      a1.getLsbD 0 = atRow r (column 17 6) ∧
      a1.getLsbD 1 = atRow r (column 17 7) ∧
      a1.getLsbD 2 = atRow r (column 17 8) ∧
      a1.getLsbD 3 = atRow r (column 17 9) ∧
      a1.getLsbD 4 = atRow r (column 17 10) ∧
      a1.getLsbD 5 = atRow r (column 17 11) ∧
      a2.getLsbD 0 = atRow r (column 17 12) ∧
      a2.getLsbD 1 = atRow r (column 17 13) ∧
      a2.getLsbD 2 = atRow r (column 17 14) ∧
      a2.getLsbD 3 = atRow r (column 17 15) ∧
      a2.getLsbD 4 = atRow r (column 17 16) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4, a1.getLsbD 5, a2.getLsbD 0, a2.getLsbD 1, a2.getLsbD 2, a2.getLsbD 3, a2.getLsbD 4].getD k false) 17
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide),h 16 (by decide)⟩

theorem Tower.Bits.row600 (a0 : BitVec 6) (a1 : Bool) (a2 : Bool) :
    ∃ r : Fin (2^8),
      a0.getLsbD 0 = atRow r (column 8 0) ∧
      a0.getLsbD 1 = atRow r (column 8 1) ∧
      a0.getLsbD 2 = atRow r (column 8 2) ∧
      a0.getLsbD 3 = atRow r (column 8 3) ∧
      a0.getLsbD 4 = atRow r (column 8 4) ∧
      a0.getLsbD 5 = atRow r (column 8 5) ∧
      a1 = atRow r (column 8 6) ∧
      a2 = atRow r (column 8 7) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1, a2].getD k false) 8
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)⟩

theorem Tower.Bits.row65 (a0 : BitVec 6) (a1 : BitVec 5) :
    ∃ r : Fin (2^11),
      a0.getLsbD 0 = atRow r (column 11 0) ∧
      a0.getLsbD 1 = atRow r (column 11 1) ∧
      a0.getLsbD 2 = atRow r (column 11 2) ∧
      a0.getLsbD 3 = atRow r (column 11 3) ∧
      a0.getLsbD 4 = atRow r (column 11 4) ∧
      a0.getLsbD 5 = atRow r (column 11 5) ∧
      a1.getLsbD 0 = atRow r (column 11 6) ∧
      a1.getLsbD 1 = atRow r (column 11 7) ∧
      a1.getLsbD 2 = atRow r (column 11 8) ∧
      a1.getLsbD 3 = atRow r (column 11 9) ∧
      a1.getLsbD 4 = atRow r (column 11 10) := by
  obtain ⟨r,h⟩ := rows (fun k => [a0.getLsbD 0, a0.getLsbD 1, a0.getLsbD 2, a0.getLsbD 3, a0.getLsbD 4, a0.getLsbD 5, a1.getLsbD 0, a1.getLsbD 1, a1.getLsbD 2, a1.getLsbD 3, a1.getLsbD 4].getD k false) 11
  exact ⟨r,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)⟩

-- Core
/-! # 四阶上单位三角矩阵群的指定子群。六个坐标从低位起依次为 23、12、34、13、24、14。 -/

namespace Tower.Core

abbrev X := BitVec 6

def mul (x y : X) : X :=
  x ^^^ y ^^^ ((x &&& (y <<< 1) &&& 2) <<< 2)
          ^^^ ((x &&& (y >>> 2) &&& 1) <<< 4)
          ^^^ ((x &&& (y >>> 3) &&& 2) <<< 4)
          ^^^ ((x &&& (y <<< 1) &&& 8) <<< 2)

def inD (x : X) : Prop := x = 0 ∨ x = 24 ∨ x = 32 ∨ x = 56

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem mul_assoc (x y z : X) : mul (mul x y) z = mul x (mul y z) := by
  unfold mul
  unfold X at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17⟩ := Tower.Bits.row666 x y z
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem zero_mul (x : X) : mul 0 x = x := by
  unfold mul
  unfold X at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 x
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem mul_zero (x : X) : mul x 0 = x := by
  unfold mul
  unfold X at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 x
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

def inv (x : X) : X := mul x (mul x x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem mul_inv (x : X) : mul x (inv x) = 0 := by
  unfold inv mul
  unfold X at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 x
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem inv_mul (x : X) : mul (inv x) x = 0 := by
  unfold inv mul
  unfold X at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 x
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem center (x : X) : (∀ y, mul x y = mul y x) ↔ x = 0 ∨ x = 32 := by
  constructor
  · intro h
    have h₁ := h 1
    have h₂ := h 2
    have h₄ := h 4
    unfold mul at *
    unfold X at *
    revert h₁ h₂ h₄
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
       Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [eqH, andH, orH, impH, andB, xorB, notB]
      obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 x
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel
  · intro h y
    unfold mul
    unfold X at *
    revert h
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
       Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [eqH, andH, orH, impH, andB, xorB, notB]
      obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 x y
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem D_normal (x y : X) (h : inD x) : inD (mul (mul y x) (inv y)) := by
  unfold inD at *
  unfold inv mul X at *
  revert h
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, orH, impH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 x y
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem D_plane (x y : X) (hx : inD x) (hy : inD y) :
    inD (mul x y) ∧ mul x x = 0 ∧ mul x y = mul y x := by
  unfold inD at *
  unfold mul X at *
  revert hx hy
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, orH, impH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 x y
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

def α (x : X) : Bool := x.getLsbD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem character (x y : X) : α (mul x y) = (α x ^^ α y) := by
  unfold α mul X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, Nat.reduceSub]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 x y
    simp (config := { maxSteps := 1000000 }) only
      [b0, b6, b8, b9, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

private def pack (a b c d e z : Bool) : X :=
  (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) |||
  (if d then 8 else 0) ||| (if e then 16 else 0) ||| (if z then 32 else 0)

/-- The automorphism interchanging the second and third generators. -/
def swap (y : X) : X :=
  let A := y.getLsbD 0
  let B := y.getLsbD 1
  let C := y.getLsbD 2
  let D := y.getLsbD 3
  let E := y.getLsbD 4
  let F := y.getLsbD 5
  pack A C B ((A && C) ^^ E) ((A && B) ^^ D)
    ((A && B && C) ^^ (C && D) ^^ (B && E) ^^ F)

/-- The automorphisms inducing the identity on the abelianization.
The six entries of the parameter are the exponents p, q, r, s, u, v
in the generator images in the proof of the recurring pair lemma. -/
private def kernelMap (w y : X) : X :=
  let p := w.getLsbD 0
  let q := w.getLsbD 1
  let r := w.getLsbD 2
  let s := w.getLsbD 3
  let u := w.getLsbD 4
  let v := w.getLsbD 5
  let A := y.getLsbD 0
  let B := y.getLsbD 1
  let C := y.getLsbD 2
  let D := y.getLsbD 3
  let E := y.getLsbD 4
  let F := y.getLsbD 5
  pack A B C (D ^^ (A && p) ^^ (B && s)) (E ^^ (A && q) ^^ (C && s))
    (F ^^ (E && p) ^^ (D && q) ^^ (A && r) ^^ (B && u) ^^ (C && v))

private def swapped (x : X) : Bool := x.getLsbD 1 ^^ x.getLsbD 2

/-- Coordinates of the normalized part of the action. -/
private def normalized (x : X) (ε : Bool) : X :=
  let a := x.getLsbD 0
  let b := x.getLsbD 1
  let c := x.getLsbD 2
  let d := x.getLsbD 3
  let e := x.getLsbD 4
  let z := x.getLsbD 5
  let p := (a && c) ^^ d ^^ e
  let r := d ^^ (a && d) ^^ e ^^ (a && e) ^^ ε
  let h := (a && b && c) ^^ (b && d) ^^ (c && d) ^^ (b && e) ^^ z
  pack p (a ^^ p) r b ((a && b) ^^ h) (d ^^ h)

/-- The isomorphism from X × C₂ to the stabilizer of D, evaluated at y. -/
def act (x : X) (ε : Bool) (y : X) : X :=
  kernelMap (normalized x ε) (if swapped x then swap y else y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_id (y : X) : act 0 false y = y := by
  unfold act kernelMap normalized swapped swap pack X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_or, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 y
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_mul (x : X) (ε : Bool) (u v : X) :
    act x ε (mul u v) = mul (act x ε u) (act x ε v) := by
  unfold act kernelMap normalized swapped swap pack mul X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
     BitVec.getLsbD_ushiftRight, Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false,
     Nat.reduceSub, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18⟩ := Tower.Bits.row6660 x u v ε
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_comp (x y : X) (ε δ : Bool) (t : X) :
    act (mul x y) (ε ^^ δ) t = act x ε (act y δ t) := by
  unfold act kernelMap normalized swapped swap pack mul X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
     BitVec.getLsbD_ushiftRight, Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false,
     Nat.reduceSub, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := Tower.Bits.row66600 x y t ε δ
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

structure IsAut (f : X → X) : Prop where
  map_mul : ∀ u v, f (mul u v) = mul (f u) (f v)
  injective : Function.Injective f
  surjective : Function.Surjective f

theorem act_inverse (x : X) (ε : Bool) (y : X) : act (inv x) ε (act x ε y) = y := by
  rw [← act_comp, inv_mul, Bool.xor_self, act_id]

theorem act_isAut (x : X) (ε : Bool) : IsAut (act x ε) where
  map_mul := act_mul x ε
  injective := (show Function.LeftInverse (act (inv x) ε) (act x ε) from
    act_inverse x ε).injective
  surjective := by
    intro y
    refine ⟨act (inv x) ε y, ?_⟩
    rw [← act_comp, mul_inv, Bool.xor_self, act_id]

theorem IsAut.map_zero {f : X → X} (hf : IsAut f) : f 0 = 0 := by
  obtain ⟨x,hx⟩ := hf.surjective 0
  have e := hf.map_mul 0 x
  rw [zero_mul, hx, mul_zero] at e
  exact e.symm

theorem IsAut.map_z {f : X → X} (hf : IsAut f) : f 32 = 32 := by
  have h : ∀ y, mul (f 32) y = mul y (f 32) := by
    intro y
    obtain ⟨w,rfl⟩ := hf.surjective y
    rw [← hf.map_mul, ← hf.map_mul, (center 32).mpr (Or.inr rfl) w]
  rcases (center _).mp h with h'|h'
  · have hz := hf.injective (h'.trans hf.map_zero.symm)
    exact False.elim (by revert hz; decide)
  · exact h'

/-- The word x y x y is the commutator when x and y are involutions. -/
private def rel (x y : X) := mul (mul x y) (mul x y)

private theorem map_rel {f : X → X} (hf : IsAut f) (x y : X) :
    f (rel x y) = rel (f x) (f y) := by
  simp only [rel, hf.map_mul]

/-- Relations needed to constrain images of the three generators. -/
private def relations (A B C : X) : Prop :=
  mul A A = 0 ∧ mul B B = 0 ∧ mul C C = 0 ∧ mul B C = mul C B ∧
  rel B (rel A C) = 32

private theorem images {f : X → X} (hf : IsAut f) : relations (f 1) (f 2) (f 4) := by
  unfold relations
  rw [← hf.map_mul, ← hf.map_mul, ← hf.map_mul, ← hf.map_mul, ← hf.map_mul,
      ← map_rel hf, ← map_rel hf]
  exact ⟨hf.map_zero, hf.map_zero, hf.map_zero, rfl, hf.map_z⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem alphaImages (A B C : X) (h : relations A B C) :
    α A = true ∧ α B = false ∧ α C = false := by
  unfold relations rel mul α X at *
  revert h
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, impH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17⟩ := Tower.Bits.row666 A B C
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

private def bitpower (b : Bool) (y : X) : X := if b then y else 0

/-- Word c^k a^i e^m d^l b^j z^n in the three generators. -/
private def word (x A B C : X) : X :=
  let D := rel A B
  let E := rel A C
  let Z := rel B E
  mul (bitpower (x.getLsbD 2) C) (mul (bitpower (x.getLsbD 0) A)
    (mul (bitpower (x.getLsbD 4) E) (mul (bitpower (x.getLsbD 3) D)
      (mul (bitpower (x.getLsbD 1) B) (bitpower (x.getLsbD 5) Z)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem normal_form (x : X) : word x 1 2 4 = x := by
  revert x
  decide +kernel

private theorem apply_word {f : X → X} (hf : IsAut f) (x : X) :
    f x = word x (f 1) (f 2) (f 4) := by
  have power (b : Bool) (y : X) : f (bitpower b y) = bitpower b (f y) := by
    cases b
    · exact hf.map_zero
    · rfl
  calc
    f x = f (word x 1 2 4) := congrArg f (normal_form x).symm
    _ = _ := by simp only [word, hf.map_mul, power, map_rel hf]

theorem IsAut.preserve_α {f : X → X} (hf : IsAut f) (x : X) : α (f x) = α x := by
  have power (b : Bool) (y : X) : α (bitpower b y) = (b && α y) := by
    cases b
    · rw [Bool.false_and]; change α 0 = false; decide
    · simp [bitpower]
  have hrel (u v : X) : α (rel u v) = false := by
    rw [rel, character, Bool.xor_self]
  obtain ⟨ha,hb,hc⟩ := alphaImages _ _ _ (images hf)
  rw [apply_word hf x]
  simp only [word, character, power, hrel, ha, hb, hc]
  simp
  rfl

/-- Recover the element of the new copy of X from the images of a,b,c. -/
private def decode (A B C : X) : X :=
  let p := A.getLsbD 3
  let q := A.getLsbD 4
  let u := B.getLsbD 5
  let v := C.getLsbD 5
  let a := p ^^ q
  let b := B.getLsbD 3 ^^ B.getLsbD 4
  let c := B.getLsbD 2 ^^ b
  let d := (a && b) ^^ u ^^ v
  let e := q ^^ u ^^ v ^^ (a && B.getLsbD 1)
  pack a b c d e ((b && e) ^^ u)

private def parity (A : X) : Bool :=
  (A.getLsbD 3 && A.getLsbD 4) ^^ A.getLsbD 5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem recover (x : X) (ε : Bool) :
    decode (act x ε 1) (act x ε 2) (act x ε 4) = x ∧ parity (act x ε 1) = ε := by
  unfold decode parity act kernelMap normalized swapped swap pack X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_or, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6⟩ := Tower.Bits.row60 x ε
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem realize (A B C : X) (h : relations A B C)
    (hm : inD (mul (rel A B) (rel A C))) :
    act (decode A B C) (parity A) 1 = A ∧
    act (decode A B C) (parity A) 2 = B ∧
    act (decode A B C) (parity A) 4 = C := by
  unfold relations inD rel mul decode parity act kernelMap normalized swapped swap pack X at *
  revert h hm
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
     BitVec.getLsbD_ushiftRight, Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false,
     Nat.reduceSub, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17⟩ := Tower.Bits.row666 A B C
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

theorem act_unique (x y : X) (ε δ : Bool) (h : act x ε = act y δ) : x = y ∧ ε = δ := by
  have u := recover x ε
  rw [h] at u
  have v := recover y δ
  exact ⟨u.1.symm.trans v.1, u.2.symm.trans v.2⟩

theorem act_exhaustion {f : X → X} (hf : IsAut f) (hm : inD (f 24)) :
    ∃ x ε, act x ε = f := by
  have h : inD (mul (rel (f 1) (f 2)) (rel (f 1) (f 4))) := by
    rw [← map_rel hf, ← map_rel hf, ← hf.map_mul]
    exact hm
  obtain ⟨ha,hb,hc⟩ := realize _ _ _ (images hf) h
  refine ⟨decode (f 1) (f 2) (f 4), parity (f 1), ?_⟩
  funext t
  rw [apply_word (act_isAut _ _) t, apply_word hf t, ha, hb, hc]

/-! ## Identifying the action and the distinguished subgroups -/

def conj (x y : X) : X := mul (mul x y) (inv x)

def shear (μ : X → Bool) (x : X) : X := mul x (if μ x then 32 else 0)

def IsCharacter (μ : X → Bool) : Prop :=
  ∀ u v, μ (mul u v) = (μ u ^^ μ v)

def IsShear (f : X → X) : Prop := ∃ μ, IsCharacter μ ∧ f = shear μ

theorem character_z {μ : X → Bool} (h : IsCharacter μ) : μ 32 = false := by
  have h' : μ (mul 18 18) = false := by rw [h, Bool.xor_self]
  exact h'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem shear_isAut {μ : X → Bool} (h : IsCharacter μ) : IsAut (shear μ) := by
  have hz := character_z h
  have h₀ : μ 0 = false := by rw [← zero_mul 0, h, Bool.xor_self]
  have h₂ (x : X) : shear μ (shear μ x) = x := by
    unfold shear
    rw [h]
    cases hh : μ x <;> simp only [Bool.false_eq_true, ↓reduceIte, hz, h₀] <;>
      unfold mul X
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
         Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6,
         ↓ bitIf]
      all_goals
        simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
          [↓ iteEq, eqH, andH, andB, xorB, notB]
        obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 x
        simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
        apply Tower.Bits.check
        decide +kernel
  refine ⟨?_, (show Function.LeftInverse (shear μ) (shear μ) from h₂).injective,
          fun y => ⟨shear μ y, h₂ y⟩⟩
  intro u v
  unfold shear
  rw [h]
  generalize μ u = m
  generalize μ v = n
  unfold mul X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13⟩ := Tower.Bits.row6600 u v m n
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxHeartbeats 4000000 in
theorem act_generators :
    act 1 false = conj 4 ∧ act 2 false = (conj 1 ∘ swap) ∧ act 4 false = swap ∧
    act 0 true = shear α ∧ act 32 false = conj 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext y <;>
    revert y <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_D (x : X) (ε : Bool) :
    act x ε 32 = 32 ∧ act x ε 24 = mul 24 (if α x then 32 else 0) := by
  unfold act kernelMap normalized swapped swap pack α mul X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
     BitVec.getLsbD_ushiftRight, Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false,
     Nat.reduceSub, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6⟩ := Tower.Bits.row60 x ε
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_preserves (x : X) (ε : Bool) (y : X) :
    inD (act x ε y) ↔ inD y := by
  unfold inD act kernelMap normalized swapped swap pack X
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_or, eq6, ↓ bitIf]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, orH, iffH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := Tower.Bits.row660 x y ε
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

/-- Central displacement is the only possible shear exponent. -/
def displacement (f : X → X) (y : X) : Bool := (f y).getLsbD 5 ^^ y.getLsbD 5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem shear_of_displacement {f : X → X} (hf : IsAut f)
    (h : ∀ y, f y = y ∨ f y = mul y 32) : IsShear f := by
  refine ⟨displacement f, ?_, ?_⟩
  · intro x y
    have hx := h x
    have hy := h y
    unfold displacement
    rw [hf.map_mul]
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] <;> unfold mul X
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
         Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub]
      all_goals
        simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
          [eqH, andB, xorB, notB]
        obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 x y
        simp (config := { maxSteps := 1000000 }) only
          [b0, b1, b3, b5, b6, b7, b8, b9, b10, b11, yes r, no r, lit r, Tower.Bits.combine, ops]
        apply Tower.Bits.check
        decide +kernel
  · funext y
    have hy := h y
    unfold shear displacement
    generalize f y = p at *
    unfold mul X at *
    revert hy
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
       Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6, ↓ bitIf]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, orH, impH, andB, xorB, notB]
      obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 y p
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel

theorem shear_disp {f : X → X} (h : IsShear f) (y : X) :
    f y = y ∨ f y = mul y 32 := by
  obtain ⟨μ,_,rfl⟩ := h
  unfold shear
  cases μ y
  · exact Or.inl (mul_zero y)
  · exact Or.inr rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_shear_iff (x : X) (ε : Bool) : IsShear (act x ε) ↔ inD x := by
  constructor
  · intro h
    have h₁ := shear_disp h 1
    have h₂ := shear_disp h 2
    have h₄ := shear_disp h 4
    clear h
    unfold inD act kernelMap normalized swapped swap pack mul X at *
    revert h₁ h₂ h₄
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
       BitVec.getLsbD_ushiftRight, Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false,
       Nat.reduceSub, eq6, ↓ bitIf]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB, notB]
      obtain ⟨r,b0,b1,b2,b3,b4,b5,b6⟩ := Tower.Bits.row60 x ε
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel
  · intro h
    apply shear_of_displacement (act_isAut x ε)
    intro y
    unfold inD act kernelMap normalized swapped swap pack mul X at *
    revert h
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
       BitVec.getLsbD_ushiftRight, Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false,
       Nat.reduceSub, eq6, ↓ bitIf]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB, notB]
      obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := Tower.Bits.row660 x y ε
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel

theorem shear_exhaustion {f : X → X} (h : IsShear f) :
    ∃ x ε, inD x ∧ act x ε = f := by
  have hf : IsAut f := by
    obtain ⟨μ,hμ,rfl⟩ := h
    exact shear_isAut hμ
  have hm : inD (f 24) := by
    rcases shear_disp h 24 with hy|hy <;> rw [hy]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨x,ε,hx⟩ := act_exhaustion hf hm
  exact ⟨x, ε, (act_shear_iff x ε).mp (hx.symm ▸ h), hx⟩

end Tower.Core

-- Seed
/-! # 32 阶半直积中，低三位表示二元向量，高两位表示作用的循环群元素。 -/

namespace Tower.Seed

open Tower.Core (X inD)

abbrev P := BitVec 5

/-- The upper triangular unipotent Jordan block acts on the low three bits. -/
def jordan (v : P) : P := (v &&& (7 : BitVec 5)) ^^^ ((v &&& (7 : BitVec 5)) >>> 1)

/-- Action of the exponent in the high two bits of p. -/
def rotate (p q : P) : P :=
  let r := if p.getLsbD 3 then jordan q else (q &&& (7 : BitVec 5))
  if p.getLsbD 4 then jordan (jordan r) else r

def mul (p q : P) : P :=
  ((p &&& (7 : BitVec 5)) ^^^ rotate p q) ||| ((p + (q &&& 24)) &&& 24)

def inv (p : P) : P := mul p (mul p p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem mul_assoc (p q r : P) : mul (mul p q) r = mul p (mul q r) := by
  unfold mul rotate jordan
  unfold P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
     Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
     Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14⟩ := Tower.Bits.row555 p q r
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem zero_mul (p : P) : mul 0 p = p := by
  unfold mul rotate jordan
  unfold P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
     Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
     Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem mul_zero (p : P) : mul p 0 = p := by
  unfold mul rotate jordan
  unfold P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
     Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
     Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem mul_inv (p : P) : mul p (inv p) = 0 := by
  unfold inv mul rotate jordan
  unfold P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
     Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
     Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem inv_mul (p : P) : mul (inv p) p = 0 := by
  unfold inv mul rotate jordan
  unfold P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
     Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
     Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem center (p : P) : (∀ q, mul p q = mul q p) ↔ p = 0 ∨ p = 1 := by
  constructor
  · intro h
    have x := h 8
    have y := h 4
    unfold mul rotate jordan at *
    unfold P at *
    revert x y
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
       BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
       Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
       Bool.atLeastTwo]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB]
      obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel
  · intro h q
    unfold mul rotate jordan
    unfold P at *
    revert h
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
       BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
       Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
       Bool.atLeastTwo]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB]
      obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := Tower.Bits.row55 p q
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel

/-- The central involution is the commutator of 8 and 2.
In particular it belongs to the subgroup generated by commutators and squares. -/
theorem central_involution :
    1 ≠ (0 : P) ∧ mul 1 1 = 0 ∧ (∀ q, mul 1 q = mul q 1) ∧
    mul (mul (mul 8 2) (inv 8)) (inv 2) = 1 := by
  exact ⟨by decide, by decide, (center 1).mpr (.inr rfl), by decide⟩

/-- Functional version of an automorphism. -/
def IsAut (f : P → P) : Prop :=
  (∀ p q, f (mul p q) = mul (f p) (f q)) ∧ Function.Injective f ∧
  (∀ p, ∃ q, f q = p)

/-- Boolean coordinate form of the marked map from the unitriangular group.
The coordinates a,b,c,d,e,z are in the order used in Tower.Core.
The substitution sending b to bc has already been applied. -/
def act (m : X) (p : P) : P :=
  let a := m.getLsbD 0
  let b := m.getLsbD 1
  let c := m.getLsbD 2
  let d := m.getLsbD 3
  let e := m.getLsbD 4
  let z := m.getLsbD 5
  let i := p.getLsbD 0
  let j := p.getLsbD 1
  let k := p.getLsbD 2
  let r := p.getLsbD 3
  let s := p.getLsbD 4
  let base₁ := i ^^ (a && j) ^^ ((b ^^ (a && b) ^^ d) && k)
  let base₂ := j ^^ (b && k)
  let tx := b ^^ c
  let ty := b ^^ ((a ^^ b) && c) ^^ d ^^ e
  let tz := b ^^ (a && b) ^^ ((a ^^ b) && c) ^^ d ^^ (a && d) ^^ ((a ^^ b) && e) ^^ z
  let u := base₁ ^^ (tz && r) ^^ (((a && b) ^^ d ^^ e) && s) ^^ (tx && r && s)
  let v := base₂ ^^ (ty && r) ^^ (tx && s)
  let w := k ^^ (tx && r)
  let h := s ^^ ((a ^^ b) && r)
  BitVec.ofBool h ++ BitVec.ofBool r ++ BitVec.ofBool w ++ BitVec.ofBool v ++ BitVec.ofBool u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_zero (p : P) : act 0 p = p := by
  unfold act
  unfold P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, Bool.true_and, ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff, true_and,
     Nat.reduceAdd, decide_true, Nat.reduceSub, eq5, append41, append31, append21, append11,
     BitVec.getLsbD_ofBool]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_mul (m : X) (p q : P) :
    act m (mul p q) = mul (act m p) (act m q) := by
  unfold act mul rotate jordan
  unfold X P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.true_and, Bool.or_false,
     ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, decide_true, Nat.reduceSub, eq5,
     ↓ bitIf, append41, append31, append21, append11, BitVec.getLsbD_ofBool, BitVec.getLsbD_add,
     BitVec.carry_succ, Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15⟩ := Tower.Bits.row655 m p q
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem act_comp (m n : X) (p : P) :
    act (Core.mul m n) p = act m (act n p) := by
  unfold act Core.mul
  unfold X P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
     BitVec.getLsbD_ushiftRight, Bool.true_and, ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff,
     true_and, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq5, append41, append31, append21,
     append11, BitVec.getLsbD_ofBool]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := Tower.Bits.row665 m n p
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

theorem action_is_aut (m : X) : IsAut (act m) := by
  refine ⟨act_mul m, ?_, ?_⟩
  · intro p q h
    have hh := congrArg (act (Core.inv m)) h
    simpa only [← act_comp, Core.inv_mul, act_zero] using hh
  · intro p
    exact ⟨act (Core.inv m) p, by rw [← act_comp, Core.mul_inv, act_zero]⟩

/-- Inverse to the parameterization, evaluated on the generator images. -/
def decode (x y : P) : X :=
  let p := x.getLsbD 0
  let q := x.getLsbD 1
  let r := x.getLsbD 2
  let s := x.getLsbD 4
  let t := y.getLsbD 0
  let u := y.getLsbD 1
  let a := s ^^ u
  let b := u
  let c := r ^^ u
  let d := t ^^ (s && u)
  let e := q ^^ (r && s) ^^ t ^^ u
  let z := p ^^ (q && s) ^^ t ^^ (t && u)
  BitVec.ofBool z ++ BitVec.ofBool e ++ BitVec.ofBool d ++
    BitVec.ofBool c ++ BitVec.ofBool b ++ BitVec.ofBool a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem recover (m : X) : decode (act m 8) (act m 4) = m := by
  unfold decode act
  unfold X P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, Bool.true_and, ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff,
     Nat.reduceAdd, decide_true, Nat.reduceSub, eq6, append51, append41, append31, append21, append11,
     BitVec.getLsbD_ofBool]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 m
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

theorem action_faithful : Function.Injective act := by
  intro m n h
  calc
    m = decode (act m 8) (act m 4) := (recover m).symm
    _ = decode (act n 8) (act n 4) := by rw [h]
    _ = n := recover n

/- The necessary relations on the images of 8 and 4 suffice.
The square of the first generator fails to commute with the second. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem images (x y : P) (h₁ : mul y y = 0)
    (h₂ : mul (mul x x) y ≠ mul y (mul x x)) :
    act (decode x y) 8 = x ∧ act (decode x y) 4 = y := by
  unfold decode act mul rotate jordan at *
  unfold P at *
  revert h₁ h₂
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.true_and, Bool.or_false,
     ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff, ne_eq, Nat.reduceAdd, decide_true,
     Nat.reduceSub, eq5, ↓ bitIf, append51, append41, append31, append21, append11, BitVec.getLsbD_ofBool,
     BitVec.getLsbD_add, BitVec.carry_succ, Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, notH, impH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := Tower.Bits.row55 x y
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

private def word (p : P) : P :=
  mul (if p.getLsbD 0 then 1 else 0)
    (mul (if p.getLsbD 1 then 2 else 0)
      (mul (if p.getLsbD 2 then 4 else 0)
        (mul (if p.getLsbD 3 then 8 else 0) (if p.getLsbD 4 then 16 else 0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem normal (p : P) : word p = p := by
  revert p
  decide +kernel

theorem aut_ext {f g : P → P} (hf : IsAut f) (hg : IsAut g)
    (hx : f 8 = g 8) (hy : f 4 = g 4) : f = g := by
  have agree {p q : P} (hp : f p = g p) (hq : f q = g q) : f (mul p q) = g (mul p q) :=
    by rw [hf.1, hg.1, hp, hq]
  have h₀ : f 0 = g 0 := agree hy hy
  have h₁₆ : f 16 = g 16 := agree hx hx
  have h₂₄ : f 24 = g 24 := agree h₁₆ hx
  have h₂ : f 2 = g 2 := agree (agree (agree hx hy) h₂₄) hy
  have h₁ : f 1 = g 1 := agree (agree (agree hx h₂) h₂₄) h₂
  funext p
  rw [← normal p]
  unfold word
  simp only [hf.1, hg.1, apply_ite f, apply_ite g, h₀, h₁, h₂, hy, hx, h₁₆]

theorem aut_decode {f : P → P} (hf : IsAut f) : act (decode (f 8) (f 4)) = f := by
  have h₀ : f 0 = 0 := by
    obtain ⟨p, hp⟩ := hf.2.2 0
    have h := hf.1 0 p
    rw [zero_mul, hp, mul_zero] at h
    exact h.symm
  have h₁ : mul (f 4) (f 4) = 0 := by rw [← hf.1]; exact h₀
  have h₂ : mul (mul (f 8) (f 8)) (f 4) ≠ mul (f 4) (mul (f 8) (f 8)) := by
    rw [← hf.1, ← hf.1, ← hf.1]
    exact fun h => (by decide : mul (mul 8 8) 4 ≠ mul 4 (mul 8 8)) (hf.2.1 h)
  obtain ⟨hx, hy⟩ := images (f 8) (f 4) h₁ h₂
  exact aut_ext (action_is_aut _) hf hx hy

def Character (μ : P → Bool) : Prop :=
  ∀ p q, μ (mul p q) = (μ p ^^ μ q)

theorem character_central {μ : P → Bool} (hμ : Character μ) : μ 1 = false := by
  have h : μ 1 = (((μ 8 ^^ μ 2) ^^ μ 24) ^^ μ 2) := by
    change μ (mul (mul (mul 8 2) 24) 2) = _
    rw [hμ, hμ, hμ]
  have h' : μ 24 = ((μ 8 ^^ μ 8) ^^ μ 8) := by
    change μ (mul (mul 8 8) 8) = _
    rw [hμ, hμ]
  rw [h, h']
  cases μ 8 <;> cases μ 2 <;> rfl

def IsShear (f : P → P) : Prop :=
  ∃ μ : P → Bool, Character μ ∧ ∀ p, f p = if μ p then mul p 1 else p

def shearChar (m : X) (p : P) : Bool :=
  (m.getLsbD 3 && p.getLsbD 2) ^^
  ((m.getLsbD 3 ^^ m.getLsbD 5) && p.getLsbD 3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem action_marked (m : X) : IsShear (act m) ↔ inD m := by
  constructor
  · rintro ⟨μ, _, h⟩
    have hx := h 8
    have hy := h 4
    clear h
    generalize μ 8 = a at hx
    generalize μ 4 = b at hy
    unfold inD
    unfold act mul rotate jordan at *
    unfold X P at *
    revert hx hy
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
       BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.true_and, Bool.or_false,
       ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, decide_true, Nat.reduceSub,
       eq5, eq6, ↓ bitIf, append41, append31, append21, append11, BitVec.getLsbD_ofBool,
       BitVec.getLsbD_add, BitVec.carry_succ, Bool.atLeastTwo]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB]
      obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7⟩ := Tower.Bits.row600 m a b
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel
  · intro h
    refine ⟨shearChar m, ?_, ?_⟩
    · intro p q
      unfold shearChar mul rotate jordan
      unfold X P at *
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
         BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
         Nat.reduceLeDiff, Nat.reduceAdd, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ, Bool.atLeastTwo]
      all_goals
        simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
          [↓ iteEq, eqH, andB, orB, xorB]
        obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15⟩ := Tower.Bits.row655 m p q
        simp (config := { maxSteps := 1000000 }) only
          [b3, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, yes r, no r, lit r, Tower.Bits.combine,
           ops]
        apply Tower.Bits.check
        decide +kernel
    · intro p
      unfold inD at h
      unfold act shearChar mul rotate jordan
      unfold X P at *
      revert h
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
         BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.true_and, Bool.or_false,
         ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, decide_true, Nat.reduceSub,
         eq5, eq6, ↓ bitIf, append41, append31, append21, append11, BitVec.getLsbD_ofBool,
         BitVec.getLsbD_add, BitVec.carry_succ, Bool.atLeastTwo]
      all_goals
        simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
          [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB]
        obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩ := Tower.Bits.row65 m p
        simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10, yes r, no r, lit r, Tower.Bits.combine, ops]
        apply Tower.Bits.check
        decide +kernel

end Tower.Seed

-- SeedGroup
/-! # A marked equivalence for the first finite group in the construction -/

namespace Tower

/-- Automorphisms acting trivially on the quotient by the center.
In the applications here the center is generated by an involution in
the derived group. Every such map is then a shear by a binary character. -/
def centralShears (G : Type*) [Group G] : Subgroup (MulAut G) where
  carrier := {f | ∀ x : G, f x * x⁻¹ ∈ Subgroup.center G}
  one_mem' := by
    intro x
    change x * x⁻¹ ∈ Subgroup.center G
    simp
  mul_mem' := by
    intro f g hf hg x
    have h := (Subgroup.center G).mul_mem (hf (g x)) (hg x)
    rw [mul_assoc, inv_mul_cancel_left] at h
    exact h
  inv_mem' := by
    intro f hf x
    have h := (Subgroup.center G).inv_mem (hf (f.symm x))
    rw [f.apply_symm_apply, mul_inv_rev, inv_inv] at h
    exact h

theorem mem_centralShears {G : Type*} [Group G] {f : MulAut G} :
    f ∈ centralShears G ↔ ∀ x, f x * x⁻¹ ∈ Subgroup.center G := Iff.rfl

structure XGroup where
  val : Core.X
  deriving DecidableEq

structure PGroup where
  val : Seed.P
  deriving DecidableEq

theorem XGroup.ext {x y : XGroup} (h : x.val = y.val) : x = y := congrArg XGroup.mk h
theorem PGroup.ext {x y : PGroup} (h : x.val = y.val) : x = y := congrArg PGroup.mk h

namespace XGroup

instance : Group XGroup where
  one := ⟨0⟩
  mul x y := ⟨Core.mul x.val y.val⟩
  inv x := ⟨Core.inv x.val⟩
  one_mul x := XGroup.ext (Core.zero_mul x.val)
  mul_one x := XGroup.ext (Core.mul_zero x.val)
  mul_assoc x y z := XGroup.ext (Core.mul_assoc x.val y.val z.val)
  inv_mul_cancel x := XGroup.ext (Core.inv_mul x.val)

private def codes : Fin 64 ≃ XGroup where
  toFun i := ⟨BitVec.ofFin i⟩
  invFun x := x.val.toFin

instance : Fintype XGroup := Fintype.ofEquiv (Fin 64) codes

theorem card : Nat.card XGroup = 64 := (Nat.card_congr codes.symm).trans (Nat.card_fin _)

def z : XGroup := ⟨32⟩

theorem mem_center (x : XGroup) :
    x ∈ Subgroup.center XGroup ↔ x = 1 ∨ x = z := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hm := (Core.center x.val).mp (fun y => congrArg val (h ⟨y⟩).symm)
    exact hm.imp (fun e => XGroup.ext e) (fun e => XGroup.ext e)
  · intro h y
    apply XGroup.ext
    exact ((Core.center x.val).mpr (h.imp (congrArg val) (congrArg val)) y.val).symm

/-- The subgroup generated by the codes 24 and 32. -/
def D : Subgroup XGroup where
  carrier := {x | Core.inD x.val}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro ⟨x⟩ ⟨y⟩ hx hy
    change Core.inD x at hx
    change Core.inD y at hy
    change Core.inD (Core.mul x y)
    exact (Core.D_plane x y hx hy).1
  inv_mem' := by
    rintro ⟨x⟩ hx
    change Core.inD x at hx
    change Core.inD (Core.inv x)
    rw [Core.inv, (Core.D_plane x x hx hx).2.1, Core.mul_zero]
    exact hx

theorem mem_D (x : XGroup) : x ∈ D ↔ Core.inD x.val := Iff.rfl

instance : D.Normal where
  conj_mem := by
    rintro ⟨x⟩ hx ⟨g⟩
    change Core.inD x at hx
    change Core.inD (Core.mul (Core.mul g x) (Core.inv g))
    exact Core.D_normal x g hx

theorem D_square {x : XGroup} (hx : x ∈ D) : x * x = 1 :=
  XGroup.ext (Core.D_plane x.val x.val hx hx).2.1

theorem involution :
    z ≠ 1 ∧ z * z = 1 ∧ ∃ p q : XGroup, p * q * p⁻¹ * q⁻¹ = z := by
  refine ⟨by decide, by decide, ⟨2⟩, ⟨16⟩, by decide⟩

theorem center_le_D : Subgroup.center XGroup ≤ D := by
  intro x hx
  rcases (mem_center x).mp hx with rfl | rfl
  · exact D.one_mem
  · exact (mem_D z).mpr (Or.inr (Or.inr (Or.inl rfl)))

theorem D_commute {x y : XGroup} (hx : x ∈ D) (hy : y ∈ D) : x * y = y * x := by
  have h (g : XGroup) (hg : g ∈ D) : g⁻¹ = g := inv_eq_of_mul_eq_one_right (D_square hg)
  calc
    x * y = (x * y)⁻¹ := (h _ (D.mul_mem hx hy)).symm
    _ = y * x := by rw [mul_inv_rev, h x hx, h y hy]

private def dCodes : (Bool × Bool) ≃ D where
  toFun b :=
    if b.1 then
      if b.2 then ⟨⟨56⟩, Or.inr (Or.inr (Or.inr rfl))⟩
      else ⟨⟨24⟩, Or.inr (Or.inl rfl)⟩
    else if b.2 then ⟨⟨32⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    else ⟨⟨0⟩, Or.inl rfl⟩
  invFun x := (x.val.val.getLsbD 3, x.val.val.getLsbD 5)
  left_inv := by rintro ⟨(_|_), (_|_)⟩ <;> rfl
  right_inv := by
    rintro ⟨⟨x⟩, hx⟩
    change Core.inD x at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem card_D : Nat.card D = 4 := by
  rw [Nat.card_congr dCodes.symm, Nat.card_eq_fintype_card]
  decide

end XGroup

namespace PGroup

instance : Group PGroup where
  one := ⟨0⟩
  mul x y := ⟨Seed.mul x.val y.val⟩
  inv x := ⟨Seed.inv x.val⟩
  one_mul x := PGroup.ext (Seed.zero_mul x.val)
  mul_one x := PGroup.ext (Seed.mul_zero x.val)
  mul_assoc x y z := PGroup.ext (Seed.mul_assoc x.val y.val z.val)
  inv_mul_cancel x := PGroup.ext (Seed.inv_mul x.val)

private def codes : Fin 32 ≃ PGroup where
  toFun i := ⟨BitVec.ofFin i⟩
  invFun x := x.val.toFin

instance : Fintype PGroup := Fintype.ofEquiv (Fin 32) codes

theorem card : Nat.card PGroup = 32 := (Nat.card_congr codes.symm).trans (Nat.card_fin _)

def z : PGroup := ⟨1⟩

theorem mem_center (x : PGroup) :
    x ∈ Subgroup.center PGroup ↔ x = 1 ∨ x = z := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hm := (Seed.center x.val).mp (fun y => congrArg val (h ⟨y⟩).symm)
    exact hm.imp (fun e => PGroup.ext e) (fun e => PGroup.ext e)
  · intro h y
    apply PGroup.ext
    exact ((Seed.center x.val).mpr (h.imp (congrArg val) (congrArg val)) y.val).symm

theorem involution :
    z ≠ 1 ∧ z * z = 1 ∧ ∃ p q : PGroup, p * q * p⁻¹ * q⁻¹ = z := by
  refine ⟨fun h => Seed.central_involution.1 (congrArg val h), ?_, ⟨8⟩, ⟨2⟩, ?_⟩
  · exact PGroup.ext Seed.central_involution.2.1
  · exact PGroup.ext Seed.central_involution.2.2.2

/-- A unitriangular matrix acts by the automorphism calculated in Seed.lean. -/
def action (m : XGroup) : MulAut PGroup where
  toFun p := ⟨Seed.act m.val p.val⟩
  invFun p := ⟨Seed.act (Core.inv m.val) p.val⟩
  left_inv p := by
    apply PGroup.ext
    change Seed.act (Core.inv m.val) (Seed.act m.val p.val) = p.val
    rw [← Seed.act_comp, Core.inv_mul, Seed.act_zero]
  right_inv p := by
    apply PGroup.ext
    change Seed.act m.val (Seed.act (Core.inv m.val) p.val) = p.val
    rw [← Seed.act_comp, Core.mul_inv, Seed.act_zero]
  map_mul' p q := PGroup.ext (Seed.act_mul m.val p.val q.val)

theorem raw_aut (f : MulAut PGroup) : Seed.IsAut (fun p => (f ⟨p⟩).val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    change (f ((⟨p⟩ : PGroup) * ⟨q⟩)).val = (f ⟨p⟩ * f ⟨q⟩).val
    rw [map_mul]
  · intro p q h
    have he : (⟨p⟩ : PGroup) = ⟨q⟩ := f.injective (PGroup.ext h)
    exact congrArg val he
  · intro p
    obtain ⟨q, h⟩ := f.surjective ⟨p⟩
    exact ⟨q.val, congrArg val h⟩

/-- The marked isomorphism in the direction from X to Aut(P). -/
def autEquiv : XGroup ≃* MulAut PGroup where
  toFun := action
  invFun f := ⟨Seed.decode (f ⟨8⟩).val (f ⟨4⟩).val⟩
  left_inv x := XGroup.ext (Seed.recover x.val)
  right_inv f := MulEquiv.ext (fun p =>
    PGroup.ext (congrFun (Seed.aut_decode (raw_aut f)) p.val))
  map_mul' x y := MulEquiv.ext (fun p => PGroup.ext (Seed.act_comp x.val y.val p.val))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem detect (m : Core.X)
    (hx : Seed.act m 8 = 8 ∨ Seed.act m 8 = Seed.mul 8 1)
    (hy : Seed.act m 4 = 4 ∨ Seed.act m 4 = Seed.mul 4 1) :
    Core.inD m := by
  unfold Core.inD
  unfold Seed.act Seed.mul Seed.rotate Seed.jordan at *
  unfold Core.X Seed.P at *
  revert hx hy
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.true_and, Bool.or_false,
     ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff, true_and, Nat.reduceAdd, decide_true,
     Nat.reduceSub, eq5, eq6, ↓ bitIf, append41, append31, append21, append11, BitVec.getLsbD_ofBool,
     BitVec.getLsbD_add, BitVec.carry_succ, Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, orH, impH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5⟩ := Tower.Bits.row6 m
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

theorem mem_shears (f : MulAut PGroup) :
    f ∈ centralShears PGroup ↔ ∀ p, f p = p ∨ f p = p * z := by
  rw [mem_centralShears]
  apply forall_congr'
  intro p
  have hc := Subgroup.mem_center_iff.mp ((mem_center z).mpr (Or.inr rfl)) p
  rw [mem_center, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, hc]

theorem marked (x : XGroup) :
    autEquiv x ∈ centralShears PGroup ↔ x ∈ XGroup.D := by
  rw [mem_shears, XGroup.mem_D]
  constructor
  · intro h
    have hc (p : Seed.P) :
        Seed.act x.val p = p ∨ Seed.act x.val p = Seed.mul p 1 :=
      (h ⟨p⟩).imp (congrArg val) (congrArg val)
    exact detect x.val (hc 8) (hc 4)
  · intro h p
    obtain ⟨μ, _, hm⟩ := (Seed.action_marked x.val).mpr h
    have ha := hm p.val
    split at ha
    · exact Or.inr (PGroup.ext ha)
    · exact Or.inl (PGroup.ext ha)

/-- In the seed, the automorphisms that are trivial modulo the center
are precisely the shears by binary characters in the paper. -/
theorem shear_iff (f : MulAut PGroup) :
    f ∈ centralShears PGroup ↔ Seed.IsShear (fun p => (f ⟨p⟩).val) := by
  obtain ⟨x, rfl⟩ := autEquiv.surjective f
  rw [marked, XGroup.mem_D]
  exact (Seed.action_marked x.val).symm

/-- The isomorphism of pairs takes D onto the entire subgroup of shears. -/
theorem map_D :
    XGroup.D.map autEquiv.toMonoidHom = centralShears PGroup := by
  ext f
  rw [Subgroup.mem_map_equiv, ← marked, MulEquiv.apply_symm_apply]

theorem card_aut : Nat.card (MulAut PGroup) = 64 :=
  (Nat.card_congr autEquiv.symm.toEquiv).trans XGroup.card

end PGroup
end Tower

-- CoreGroup
/-! # The isomorphism of marked groups for the recurring pair -/

namespace Tower

/-- Setwise stabilizer of a subgroup, inside the full automorphism group. -/
def autStab {G : Type*} [Group G] (S : Subgroup G) : Subgroup (MulAut G) where
  carrier := {f | ∀ x, f x ∈ S ↔ x ∈ S}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {f g} hf hg x => (hf (g x)).trans (hg x)
  inv_mem' := by
    intro f hf x
    have h := hf (f⁻¹ x)
    rw [MulAut.apply_inv_self] at h
    exact h.symm

theorem mem_autStab {G : Type*} [Group G] {S : Subgroup G} {f : MulAut G} :
    f ∈ autStab S ↔ ∀ x, f x ∈ S ↔ x ∈ S := Iff.rfl

namespace XGroup

abbrev CTwo := Multiplicative (ZMod 2)

def flag (ε : CTwo) : Bool := ε.toAdd == 1

theorem flag_mul (x y : CTwo) : flag (x * y) = (flag x ^^ flag y) := by
  exact (show ∀ x y : ZMod 2, flag (Multiplicative.ofAdd x * Multiplicative.ofAdd y) =
    (flag (Multiplicative.ofAdd x) ^^ flag (Multiplicative.ofAdd y)) from by decide)
      x.toAdd y.toAdd

theorem flag_injective : Function.Injective flag := by
  intro x y h
  exact (show ∀ x y : ZMod 2, flag (Multiplicative.ofAdd x) =
    flag (Multiplicative.ofAdd y) → x = y from by decide) x.toAdd y.toAdd h

theorem flag_surjective : Function.Surjective flag := by
  intro b
  cases b
  · exact ⟨1, by decide⟩
  · exact ⟨Multiplicative.ofAdd 1, by decide⟩

theorem raw_aut (f : MulAut XGroup) : Core.IsAut (fun x => (f ⟨x⟩).val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have h : f (⟨x⟩ * ⟨y⟩) = f ⟨x⟩ * f ⟨y⟩ := map_mul f _ _
    exact congrArg val h
  · intro x y h
    exact congrArg val (f.injective (XGroup.ext h))
  · intro x
    obtain ⟨y, h⟩ := f.surjective ⟨x⟩
    exact ⟨y.val, congrArg val h⟩

theorem preserve_α (f : MulAut XGroup) (x : XGroup) :
    Core.α (f x).val = Core.α x.val :=
  (raw_aut f).preserve_α x.val

def action (x : XGroup) (ε : CTwo) : MulAut XGroup where
  toFun y := ⟨Core.act x.val (flag ε) y.val⟩
  invFun y := ⟨Core.act (Core.inv x.val) (flag ε) y.val⟩
  left_inv y := XGroup.ext (Core.act_inverse x.val (flag ε) y.val)
  right_inv y := by
    apply XGroup.ext
    change Core.act x.val (flag ε) (Core.act (Core.inv x.val) (flag ε) y.val) = y.val
    rw [← Core.act_comp, Core.mul_inv, Bool.xor_self, Core.act_id]
  map_mul' y t := XGroup.ext (Core.act_mul x.val (flag ε) y.val t.val)

/-- The group homomorphism parametrizing the stabilizer. -/
def toStab : XGroup × CTwo →* autStab D where
  toFun p := ⟨action p.1 p.2, fun y => Core.act_preserves p.1.val (flag p.2) y.val⟩
  map_one' := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    exact XGroup.ext (Core.act_id y.val)
  map_mul' p q := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    apply XGroup.ext
    change Core.act (Core.mul p.1.val q.1.val) (flag (p.2 * q.2)) y.val = _
    rw [flag_mul, Core.act_comp]
    rfl

theorem toStab_bijective : Function.Bijective toStab := by
  constructor
  · intro p q h
    have h' : Core.act p.1.val (flag p.2) = Core.act q.1.val (flag q.2) :=
      funext fun y => congrArg (fun r : autStab D => (r.val ⟨y⟩).val) h
    obtain ⟨hx,he⟩ := Core.act_unique _ _ _ _ h'
    exact Prod.ext (XGroup.ext hx) (flag_injective he)
  · intro f
    have h : Core.inD (f.val ⟨24⟩).val :=
      ((mem_autStab.mp f.property) ⟨24⟩).mpr (Or.inr (Or.inl rfl))
    obtain ⟨x,b,hx⟩ := Core.act_exhaustion (raw_aut f.val) h
    obtain ⟨ε,rfl⟩ := flag_surjective b
    refine ⟨(⟨x⟩,ε), ?_⟩
    apply Subtype.ext
    exact MulEquiv.ext fun y => XGroup.ext (congrFun hx y.val)

noncomputable def recurringEquiv : XGroup × CTwo ≃* autStab D :=
  MulEquiv.ofBijective toStab toStab_bijective

theorem recurring_val (x : XGroup) (ε : CTwo) :
    (recurringEquiv (x, ε)).val = action x ε := rfl

def de : XGroup := ⟨24⟩

theorem recurring_z : (recurringEquiv (z, 1)).val = MulAut.conj de := by
  apply MulEquiv.ext
  intro y
  exact XGroup.ext (congrFun Core.act_generators.2.2.2.2 y.val)

theorem recurring_action_D (x : XGroup) (ε : CTwo) :
    (recurringEquiv (x, ε)).val z = z ∧
    (recurringEquiv (x, ε)).val de = de * (if Core.α x.val then z else 1) := by
  have hm := Core.act_D x.val (flag ε)
  refine ⟨XGroup.ext hm.1, XGroup.ext (hm.2.trans ?_)⟩
  cases Core.α x.val <;> rfl

theorem mem_shears_iff (f : MulAut XGroup) :
    f ∈ centralShears XGroup ↔ Core.IsShear (fun x => (f ⟨x⟩).val) := by
  have hz (x : XGroup) : x * z = z * x :=
    Subgroup.mem_center_iff.mp ((mem_center z).mpr (Or.inr rfl)) x
  constructor
  · intro h
    apply Core.shear_of_displacement (raw_aut f)
    intro v
    let x : XGroup := ⟨v⟩
    rcases (mem_center _).mp (mem_centralShears.mp h x) with e|e
    · exact Or.inl (congrArg val (mul_inv_eq_one.mp e))
    · have ex : f x = x * z := (eq_mul_of_mul_inv_eq e).trans (hz x).symm
      exact Or.inr (congrArg val ex)
  · intro h
    apply mem_centralShears.mpr
    intro x
    apply (mem_center _).mpr
    rcases Core.shear_disp h x.val with e|e
    · have hx : f x = x := XGroup.ext e
      exact Or.inl (mul_inv_eq_one.mpr hx)
    · have hx : f x = x * z := XGroup.ext e
      exact Or.inr (by rw [hx, hz, mul_inv_cancel_right])

/-- The full preimage of the shears is D × C₂. -/
theorem recurring_shears (x : XGroup) (ε : CTwo) :
    (recurringEquiv (x, ε)).val ∈ centralShears XGroup ↔ x ∈ D := by
  rw [mem_shears_iff]
  exact Core.act_shear_iff x.val (flag ε)

/-- The entire subgroup of central shears is obtained, including the
assertion that each shear lies in the stabilizer. -/
theorem map_mark :
    (D.prod (⊤ : Subgroup CTwo)).map ((autStab D).subtype.comp recurringEquiv.toMonoidHom) =
      centralShears XGroup := by
  apply Subgroup.ext
  intro f
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨⟨x, ε⟩, hx, rfl⟩
    exact (recurring_shears x ε).mpr hx.1
  · intro hf
    obtain ⟨x,b,hx,hf'⟩ := Core.shear_exhaustion ((mem_shears_iff f).mp hf)
    obtain ⟨ε,rfl⟩ := flag_surjective b
    refine ⟨(⟨x⟩, ε), ⟨hx, Subgroup.mem_top _⟩, ?_⟩
    exact MulEquiv.ext fun y => XGroup.ext (congrFun hf' y.val)

/-- The second direct factor acts through the shear defined by α. -/
theorem recurring_extra (y : XGroup) :
    (recurringEquiv (1, Multiplicative.ofAdd 1)).val y =
      y * (if Core.α y.val then z else 1) := by
  have hm := congrFun Core.act_generators.2.2.2.1 y.val
  unfold Core.shear at hm
  refine XGroup.ext (hm.trans ?_)
  cases Core.α y.val <;> rfl

theorem card_stab : Nat.card (autStab D) = 128 := by
  have e : CTwo ≃ ZMod 2 := Multiplicative.toAdd
  rw [Nat.card_congr recurringEquiv.symm.toEquiv, Nat.card_prod, card,
      Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

end XGroup
end Tower

-- Auxiliary
/-! # Coefficient systems for the two auxiliary groups -/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup
abbrev S := C₂ × C₂
def bit : C₂ := ofAdd (1 : F)
def t : S := (bit,1)
def f : S := (1,bit)

theorem cases₂ (a : C₂) : a = 1 ∨ a = bit :=
  (show ∀ x : F, ofAdd x = (1 : C₂) ∨ ofAdd x = bit by decide) a.toAdd

theorem bit_ne : bit ≠ 1 := by decide
theorem expS (s : S) : s*s = 1 := Prod.ext (binary_exp _) (binary_exp _)

def rho : C₂ →* MulAut S where
  toFun p := {
    toFun x := (x.1,x.2 * mask p.toAdd x.1)
    invFun x := (x.1,x.2 * mask p.toAdd x.1)
    left_inv x := Prod.ext rfl (by change x.2 * mask _ _ * mask _ _ = x.2; rw [mul_assoc,binary_exp,mul_one])
    right_inv x := Prod.ext rfl (by change x.2 * mask _ _ * mask _ _ = x.2; rw [mul_assoc,binary_exp,mul_one])
    map_mul' x y := by
      refine Prod.ext rfl ?_
      change x.2 * y.2 * mask p.toAdd (x.1 * y.1) = x.2 * mask p.toAdd x.1 * (y.2 * mask p.toAdd y.1)
      by_cases h : p.toAdd = 0 <;> simp [mask,h,mul_comm,mul_left_comm] }
  map_one' := MulEquiv.ext fun x => Prod.ext rfl (show x.2 * mask 0 x.1 = x.2 by simp [mask])
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    refine Prod.ext rfl ?_
    change x.2 * mask (a.toAdd + b.toAdd) x.1 = x.2 * mask b.toAdd x.1 * mask a.toAdd x.1
    rw [mask_add binary_exp]; ac_rfl

def alpha : XGroup →* C₂ where
  toFun x := if Core.α x.val then bit else 1
  map_one' := rfl
  map_mul' x y := by
    change (if Core.α (Core.mul x.val y.val) then bit else 1 : C₂) = _
    rw [Core.character]
    cases Core.α x.val <;> cases Core.α y.val <;> decide

def zpow : C₂ →* XGroup where
  toFun x := if x = 1 then 1 else XGroup.z
  map_one' := rfl
  map_mul' x y := by
    rcases cases₂ x with rfl|rfl <;> rcases cases₂ y with rfl|rfl <;> decide

theorem alpha_zpow (c : C₂) : alpha (zpow c) = 1 := by
  rcases cases₂ c with rfl|rfl <;> rfl

theorem zpow_cent (c : C₂) : zpow c ∈ center XGroup := by
  rw [XGroup.mem_center]
  rcases cases₂ c with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zpow_inj : Function.Injective zpow := by
  intro a b
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> decide

structure Good {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H) : Prop where
  inj : Function.Injective y.j
  cent : center Y = ⊥
  coinv : ∀ u : H →* C₂, (∀ m h, u (y.ρ m h) = u h) → u = 1
  inner : ∀ τ : MulAut Y, (∀ x, τ x ∈ y.j.range ↔ x ∈ y.j.range) →
    ∃ a, τ = MulAut.conj a

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
abbrev Coef (H : Type) := S × H

def combine (M : Type) [Group M] (χ : M →* C₂) : M × Y →* MulAut (Coef H) where
  toFun p := MulEquiv.prodCongr (rho (χ p.1)) (y.ρ p.2)
  map_one' := by
    apply MulEquiv.ext
    intro c
    exact Prod.ext (DFunLike.congr_fun (map_one (rho.comp χ)) c.1)
      (DFunLike.congr_fun (map_one y.ρ) c.2)
  map_mul' a b := by
    apply MulEquiv.ext
    intro c
    exact Prod.ext (DFunLike.congr_fun (map_mul (rho.comp χ) a.1 b.1) c.1)
      (DFunLike.congr_fun (map_mul y.ρ a.2 b.2) c.2)

def dY : Datum (C₂ × Y) (Coef H) where
  exp c := Prod.ext (expS c.1) (y.exp c.2)
  ρ := combine y C₂ (MonoidHom.id _)
  j := MonoidHom.mk' (fun c => (1,y.j c.2)) (fun a b => Prod.ext (one_mul _).symm (map_mul _ _ _))
  equiv m c := Prod.ext (show 1 = m.1 * 1 * m.1⁻¹ by simp) (y.equiv _ _)
  trivial c := MulEquiv.ext fun v => Prod.ext (DFunLike.congr_fun (map_one rho) v.1)
    (DFunLike.congr_fun (y.trivial c.2) v.2)

def dQ : Datum (XGroup × Y) (Coef H) where
  exp c := Prod.ext (expS c.1) (y.exp c.2)
  ρ := combine y XGroup alpha
  j := MonoidHom.mk' (fun c => (zpow c.1.1,y.j c.2))
    (fun a b => Prod.ext (map_mul _ _ _) (map_mul _ _ _))
  equiv m c := Prod.ext
    (show zpow c.1.1 = m.1 * zpow c.1.1 * m.1⁻¹ by
      rw [mem_center_iff.mp (zpow_cent _) _,mul_inv_cancel_right]) (y.equiv _ _)
  trivial c := MulEquiv.ext fun v => Prod.ext
    (DFunLike.congr_fun (show rho (alpha (zpow c.1.1)) = 1 by rw [alpha_zpow, map_one]) v.1)
    (DFunLike.congr_fun (y.trivial c.2) v.2)

end Tower.Aux
end

-- Next
/-! # The two successor groups and the injections of their normal subgroups -/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct

def dpow : C₂ →* XGroup where
  toFun x := if x = 1 then 1 else XGroup.de
  map_one' := rfl
  map_mul' x y := by
    rcases cases₂ x with rfl|rfl <;> rcases cases₂ y with rfl|rfl <;> decide

def markD : S →* XGroup where
  toFun s := dpow s.1 * zpow s.2
  map_one' := by change dpow 1 * zpow 1 = 1; simp
  map_mul' x y := by
    change dpow (x.1*y.1) * zpow (x.2*y.2) = _
    simp only [map_mul,mul_assoc]
    rw [← mul_assoc (dpow y.1), mem_center_iff.mp (zpow_cent x.2) (dpow y.1), mul_assoc]

theorem markD_t : markD t = XGroup.de := rfl
theorem markD_f : markD f = XGroup.z := rfl
theorem markD_inj : Function.Injective markD := by
  apply (injective_iff_map_eq_one markD).mpr
  rintro ⟨i,j⟩
  rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;> decide

theorem markD_range : markD.range = XGroup.D := by
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;>
      change Core.inD _ <;> unfold Core.inD <;> decide
  · intro h
    change Core.inD x.val at h
    rcases h with h|h|h|h
    · exact ⟨1,XGroup.ext h.symm⟩
    · exact ⟨t,XGroup.ext h.symm⟩
    · exact ⟨f,XGroup.ext h.symm⟩
    · exact ⟨t*f,XGroup.ext h.symm⟩

theorem alpha_D (s : S) : alpha (markD s) = 1 := by
  obtain ⟨a,b⟩ := s
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> rfl

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Ynext (ι : Type) [Fintype ι] [DecidableEq ι] := Total ι (dY y)
abbrev Qnext (ι : Type) [Fintype ι] [DecidableEq ι] := Total ι (dQ y)
abbrev Hnext (ι : Type) := ι → C₂

def lineCoeffs (H : Type) [CommGroup H] : C₂ →* Coef H where
  toFun s := ((1,s),1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (Prod.ext (one_mul _).symm rfl) (one_mul _).symm

def putH (H : Type) [CommGroup H] (ι : Type) : Hnext ι →* (ι → Coef H) where
  toFun v j := lineCoeffs H (v j)
  map_one' := rfl
  map_mul' v w := funext fun j => map_mul (lineCoeffs H) (v j) (w j)

theorem putH_inj (H : Type) [CommGroup H] (ι : Type) : Function.Injective (putH H ι) :=
  fun _ _ h => funext fun j => congrArg (fun v => (v j).1.2) h

def jY (ι : Type) [Fintype ι] [DecidableEq ι] : Hnext ι →* Ynext y ι :=
  (vec (dY y)).comp (putH _ _)

def jQ (ι : Type) [Fintype ι] [DecidableEq ι] : Coef (Hnext ι) →* Qnext y ι where
  toFun x := ⟨⟨putH H ι x.2,(markD x.1,1)⟩,1⟩
  map_one' := by
    change (⟨⟨putH H ι 1,(markD 1,1)⟩,1⟩ : Qnext y ι) = 1
    rw [map_one,map_one]; rfl
  map_mul' a b := by
    refine SemidirectProduct.ext ?_ (one_mul _).symm
    change (⟨putH H ι (a.2*b.2),(markD (a.1*b.1),1)⟩ : Base ι (dQ y)) =
      _ * Construction.action (dQ y) 1 _
    rw [map_one, MulAut.one_apply]
    refine SemidirectProduct.ext ?_ (Prod.ext (map_mul markD _ _) (one_mul _).symm)
    rw [map_mul]
    funext j
    change _ = _ * (dQ y).ρ (markD a.1,1) _
    change _ = _ * (rho (alpha (markD a.1)) _, y.ρ 1 _)
    rw [alpha_D,map_one,map_one]; rfl
end Aux
end Tower
end

-- Commutant
/-! # The endomorphisms of a power of the extended natural module -/

namespace Tower.Commutant
open Cohom Tower.Graph Linear Shear Variable

variable {ι G : Type} {n : ℕ}

/-- The chosen vector also detects rows when the action is unspecified. -/
private theorem b_ne_one : (b : V ι) ≠ 1 := by
  intro h
  exact one_ne_zero (congrArg (fun v : V ι => v.toAdd.2) h)

theorem dot_put {C : Type} [CommGroup C] (l : Vec (Fin n)) (i : Fin n) (v : C) :
    dot l (put i v) = mask (l i) v := by
  unfold dot
  rw [Fintype.prod_eq_single i, put_self]
  intro j h
  simp [put_ne h, mask]

private theorem binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

theorem row_inj {l r : Vec (Fin n)}
    (h : ∀ x : Fin n → V ι, dot l x = dot r x) : l = r := by
  funext i
  have he := h (put i b)
  rw [dot_put, dot_put] at he
  rcases binary (l i) with hl|hl <;> rcases binary (r i) with hr|hr <;>
    simp [mask, hl, hr, b_ne_one, Ne.symm b_ne_one] at he ⊢

private theorem mat_inj {m p : Matrix (Fin n) (Fin n) F}
    (h : ∀ x : Fin n → V ι, applyMat m x = applyMat p x) : m = p := by
  apply Matrix.ext
  intro i j
  exact congrFun (row_inj (ι := ι) (l := m i) (r := p i)
    (fun x => congrFun (h x) i)) j

theorem matrix_inj (hV : ∀ v : V ι, v * v = 1) :
    Function.Injective (tensor (ι := Fin n) hV) := by
  intro k r h
  apply Units.ext
  exact mat_inj (ι := ι) (fun x => DFunLike.congr_fun h x)

private theorem prod_put (x : Fin n → V ι) : (∏ i, put i (x i)) = x := by
  funext j
  rw [Fintype.prod_apply, Fintype.prod_eq_single j, put_self]
  intro i hi
  exact put_ne (Ne.symm hi) _

variable [Group G] {σ : G →* MulAut (V ι)}

private theorem put_diag (g : G) (j : Fin n) (v : V ι) :
    put j (σ g v) = diagonal n σ g (put j v) := by
  funext i
  change put j (σ g v) i = σ g (put j v i)
  by_cases h : i = j
  · subst i; rw [put_self, put_self]
  · rw [put_ne h, put_ne h, map_one]

variable [DecidableEq ι] [Fintype ι]

/-- Every equivariant row is a binary row. -/
theorem row_exists (d : Input n σ) (w : rows (diagonal n σ) σ) :
    ∃ l : Vec (Fin n), ∀ x, w.val x = dot l x := by
  have hw : ∀ g x, w.val (diagonal n σ g x) = σ g (w.val x) := w.property
  have coord (i : Fin n) : ∃ c : F, ∀ v, w.val (put i v) = mask c v := by
    let f := w.val.comp (put i)
    have hf (g : G) (v : V ι) : f (σ g v) = σ g (f v) := by
      change w.val (put i (σ g v)) = σ g (w.val (put i v))
      rw [put_diag, hw]
    rcases scalar_mul d.hd d.act f hf with hz | ho
    · exact ⟨0, fun v => (hz v).trans (by simp [mask])⟩
    · exact ⟨1, fun v => (ho v).trans (by simp [mask])⟩
  refine ⟨fun i => (coord i).choose, fun x => ?_⟩
  conv => lhs; rw [← prod_put x, map_prod]
  exact Finset.prod_congr rfl (fun i _ => (coord i).choose_spec (x i))

private theorem end_exists (d : Input n σ) (a : MulAut (Fin n → V ι))
    (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ g (a x)) :
    ∃ m : Matrix (Fin n) (Fin n) F, ∀ x, a x = applyMat m x := by
  let w (i : Fin n) : rows (diagonal n σ) σ :=
    ⟨(Pi.evalMonoidHom (fun _ : Fin n => V ι) i).comp a.toMonoidHom,
      fun g x => congrFun (ha g x) i⟩
  refine ⟨Matrix.of (fun i => (row_exists d (w i)).choose), fun x => ?_⟩
  exact funext fun i => (row_exists d (w i)).choose_spec x

/-- The full commutant in the automorphism group consists of tensor actions
of invertible binary matrices. -/
theorem matrix_exists (d : Input n σ) (hV : ∀ v : V ι, v * v = 1)
    (a : MulAut (Fin n → V ι))
    (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ g (a x)) :
    ∃ k : G₂ (Fin n), a = tensor hV k := by
  have ha' (g : G) (x : Fin n → V ι) :
      a.symm (diagonal n σ g x) = diagonal n σ g (a.symm x) := by
    apply a.injective
    rw [a.apply_symm_apply, ha, a.apply_symm_apply]
  obtain ⟨m, hm⟩ := end_exists d a ha
  obtain ⟨p, hp⟩ := end_exists d a.symm ha'
  have hmp : m * p = 1 := by
    apply mat_inj (ι := ι)
    intro x
    rw [applyMat_comp hV, ← hp, ← hm, a.apply_symm_apply, applyMat_one]
  have hpm : p * m = 1 := by
    apply mat_inj (ι := ι)
    intro x
    rw [applyMat_comp hV, ← hm, ← hp, a.symm_apply_apply, applyMat_one]
  exact ⟨⟨m, p, hmp, hpm⟩, MulEquiv.ext hm⟩

end Tower.Commutant

-- AutModel
/-! # The homomorphism from the next structured group to the automorphism group -/
noncomputable section
namespace Tower.Model
open Shear Cohom Linear Construction Variable
open SemidirectProduct
variable {n : ℕ} {B G : Type} [CommGroup B] [Group G] {σ : G →* MulAut B}
variable (D : Data (diagonal n σ) σ) (hB : ∀ x : B, x*x = 1)
abbrev Target (n : ℕ) (σ : G →* MulAut B) := MulAut (Graph.H n σ)

def row (σ : G →* MulAut B) (hB : ∀ x : B, x*x = 1) :
    W (Fin n) →* rows (diagonal n σ) σ where
  toFun w := ⟨{ toFun := dot w.toAdd
                map_one' := dot_one _
                map_mul' := dot_mul _ }, fun g v => (dot_natural (σ g).toMonoidHom w.toAdd v).symm⟩
  map_one' := Subtype.ext (MonoidHom.ext fun x => dot_zero x)
  map_mul' w v := Subtype.ext (MonoidHom.ext fun x => dot_add hB w.toAdd v.toAdd x)

def pack (i : B →* G) :
    (Fin n → T σ i) →* cocycles (diagonal n σ) i where
  toFun x := ⟨fun g j => (x j).val g,fun g h => funext fun j => (x j).property.1 g h,
    fun v => funext fun j => (x j).property.2 v⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def unpack {i : B →* G} (q : cocycles (diagonal n σ) i) : Fin n → T σ i :=
  fun j => ⟨fun g => q.val g j,fun g h => congrFun (q.property.1 g h) j,
    fun v => congrFun (q.property.2 v) j⟩

def S : W (Fin n) →* Target n σ := (s D).comp (row σ hB)
def R : (Fin n → T σ D.i) →* Target n σ := (t (diagonal n σ) D.i).comp (pack D.i)

def middle (i : B →* G) : L i →* MulAut B where
  toFun p := p.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem middle_compat (p : L D.i) (g : G) (x : Fin n → B) :
    diagonal n (middle D.i) p (diagonal n σ g x) =
      diagonal n σ (p.val.2 g) (diagonal n (middle D.i) p x) :=
  funext fun j => equivariant D p g (x j)

def U : L D.i →* Target n σ where
  toFun p := Shear.lift (diagonal n σ) (diagonal n (middle D.i) p) p.val.2 (middle_compat D p)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem matrix_compat (k : G₂ (Fin n)) (g : G) (x : Fin n → B) :
    tensor hB k (diagonal n σ g x) = diagonal n σ ((1 : MulAut G) g) (tensor hB k x) :=
  (tensor_natural hB hB (σ g).toMonoidHom k x).symm

def K (σ : G →* MulAut B) (hB : ∀ x : B, x*x = 1) : G₂ (Fin n) →* Target n σ where
  toFun k := Shear.lift (diagonal n σ) (tensor hB k) 1 (matrix_compat hB k)
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext (DFunLike.congr_fun (map_one (tensor hB)) x.left) rfl
  map_mul' k k' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext (DFunLike.congr_fun (map_mul (tensor hB) k k') x.left) rfl

theorem ks (k : G₂ (Fin n)) (w : W (Fin n)) :
    K σ hB k * S D hB w * (K σ hB k)⁻¹ = S D hB (dual _ k w) := by
  refine lift_s D _ _ (matrix_compat hB k) _ _ ?_
  intro x
  change D.i (dot w.toAdd x) = D.i (dot (act (twist k) w.toAdd) (tensor hB k x))
  rw [dot_invariant]

theorem ur (p : L D.i) (x : Fin n → T σ D.i) :
    U D p * R D x * (U D p)⁻¹ = R D (baseAct (Fin n) (datum D hB) p x) := by
  refine lift_t D _ _ (middle_compat D p) _ _ ?_
  intro g
  funext j
  change p.val.1 ((x j).val g) = p.val.1 ((x j).val (p.val.2.symm (p.val.2 g)))
  rw [MulEquiv.symm_apply_apply]

def ev (i : B →* G) (σ : G →* MulAut B) (g : G) : T σ i →* B where
  toFun q := q.val g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem kr (k : G₂ (Fin n)) (x : Fin n → T σ D.i) :
    K σ hB k * R D x * (K σ hB k)⁻¹ = R D (tensor (datum D hB).exp k x) := by
  refine lift_t D _ _ (matrix_compat hB k) _ _ ?_
  intro g
  exact (tensor_natural (datum D hB).exp hB (ev D.i σ g) k x).symm

theorem sr (w : W (Fin n)) (x : Fin n → T σ D.i) :
    S D hB w * R D x * (S D hB w)⁻¹ = R D x * U D (mark D (dot w.toAdd x)) := by
  have e : contract (row σ hB w) (pack D.i x) = dot w.toAdd x :=
    Subtype.ext (funext fun g => (dot_natural (ev D.i σ g) w.toAdd x).symm)
  have hh := conjugate D (row σ hB w) (pack D.i x)
  rw [e] at hh
  exact hh

theorem us (p : L D.i) (w : W (Fin n)) : U D p * S D hB w = S D hB w * U D p := by
  apply mul_inv_eq_iff_eq_mul.mp
  refine lift_s D _ _ (middle_compat D p) _ _ ?_
  intro x
  rw [p.property]
  exact congrArg D.i (dot_natural p.val.1.toMonoidHom w.toAdd x)

theorem ku (k : G₂ (Fin n)) (p : L D.i) : K σ hB k * U D p = U D p * K σ hB k := by
  apply MulEquiv.ext
  intro x
  exact SemidirectProduct.ext (tensor_natural hB hB p.val.1.toMonoidHom k x.left).symm rfl

def lower : Base (Fin n) (datum D hB) →* Target n σ :=
  SemidirectProduct.lift (R D) (U D) fun p => MonoidHom.ext fun x => (ur D hB p x).symm

def upper : Parabolic (Fin n) →* Target n σ :=
  SemidirectProduct.lift (S D hB) (K σ hB) fun k => MonoidHom.ext fun w => (ks D hB k w).symm

theorem compat_lower (p : Parabolic (Fin n)) (x : Base (Fin n) (datum D hB)) :
    lower D hB (Construction.action (datum D hB) p x) =
      upper D hB p * lower D hB x * (upper D hB p)⁻¹ := by
  change R D (tensor (datum D hB).exp p.right x.left) *
    U D (mark D (dot p.left.toAdd (tensor (datum D hB).exp p.right x.left)) * x.right) =
    (S D hB p.left * K σ hB p.right) * (R D x.left * U D x.right) *
      (S D hB p.left * K σ hB p.right)⁻¹
  rw [map_mul, ← mul_assoc, ← sr D hB, ← kr D hB, mul_inv_rev]
  have hu := us D hB x.right p.left
  have hk := ku D hB p.right x.right
  have hu' : U D x.right * (S D hB p.left)⁻¹ =
      (S D hB p.left)⁻¹ * U D x.right := (Commute.inv_right hu)
  have hk' : U D x.right * (K σ hB p.right)⁻¹ =
      (K σ hB p.right)⁻¹ * U D x.right := (Commute.inv_right hk.symm)
  simp only [mul_assoc,hu',hk',← mul_assoc (U D x.right) (K σ hB p.right)⁻¹]

def realize : Total (Fin n) (datum D hB) →* Target n σ :=
  SemidirectProduct.lift (lower D hB) (upper D hB)
    fun p => MonoidHom.ext fun x => compat_lower D hB p x

theorem unroll (x : Total (Fin n) (datum D hB)) :
    realize D hB x = R D x.left.left * U D x.left.right *
      (S D hB x.right.left * K σ hB x.right.right) := rfl

theorem upper_inr (p : Parabolic (Fin n)) (g : G) :
    upper D hB p (inr g) = inr g := by
  apply SemidirectProduct.ext
  · exact map_one (tensor hB p.right)
  · change D.i (dot p.left.toAdd (tensor hB p.right 1)) * g = g
    rw [map_one,dot_one,map_one,one_mul]

theorem lower_one (x : Total (Fin n) (datum D hB)) (h : realize D hB x = 1) :
    x.left = 1 := by
  have eq (g : G) : lower D hB x.left (inr g) = inr g := by
    have he := DFunLike.congr_fun h (inr g)
    change lower D hB x.left (upper D hB x.right (inr g)) = inr g at he
    rwa [upper_inr] at he
  have hp : x.left.right = 1 := L_ext D.inj
    (MulEquiv.ext fun g => congrArg SemidirectProduct.right (eq g))
  apply SemidirectProduct.ext _ hp
  funext j
  apply Subtype.ext
  funext g
  have he := eq g
  change (R D x.left.left * U D x.left.right) (inr g) = inr g at he
  rw [hp,map_one,mul_one] at he
  have he' := congrArg (fun z => z.left j) he
  change 1 * (x.left.left j).val g = 1 at he'
  exact (one_mul _).symm.trans he'

theorem in_range (x : Base (Fin n) (datum D hB)) (p : Parabolic (Fin n)) :
    lower D hB x * upper D hB p ∈ (realize D hB).range :=
  ⟨⟨x,p⟩,rfl⟩

section Concrete
variable {ι : Type} [DecidableEq ι] [Fintype ι] {τ : G →* MulAut (V ι)}
  (d : Input n τ)

theorem realize_inj : Function.Injective (realize d.data expV) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x h
  have hx := lower_one d.data expV x h
  apply SemidirectProduct.ext hx
  change lower d.data expV x.left * upper d.data expV x.right = 1 at h
  rw [hx,map_one,one_mul] at h
  have hm : tensor expV x.right.right = (1 : MulAut (Fin n → V ι)) :=
    MulEquiv.ext fun v => congrArg SemidirectProduct.left (DFunLike.congr_fun h (inl v))
  have hk : x.right.right = 1 := Commutant.matrix_inj (ι := ι) expV
    (hm.trans (map_one _).symm)
  apply SemidirectProduct.ext _ hk
  change S d.data expV x.right.left * K τ expV x.right.right = 1 at h
  rw [hk,map_one,mul_one] at h
  apply Multiplicative.toAdd.injective
  apply Commutant.row_inj (ι := ι)
  intro v
  have he := congrArg SemidirectProduct.right (DFunLike.congr_fun h (inl v))
  change d.data.i (dot x.right.left.toAdd v) * 1 = 1 at he
  change dot x.right.left.toAdd v = dot 0 v
  rw [dot_zero]
  exact d.data.inj (by rw [mul_one] at he; rw [he,map_one])

theorem coordinates {a : MulAut (Fin n → V ι)} {η : MulAut G}
    (he : ∀ g x, a (diagonal n τ g x) = diagonal n τ (η g) (a x))
    (hη : ∀ g, η g ∈ d.data.i.range ↔ g ∈ d.data.i.range) :
    ∃ p : L d.data.i, ∃ k : G₂ (Fin n),
      Shear.lift (diagonal n τ) a η he = U d.data p * K τ expV k := by
  obtain ⟨p,hp⟩ := (restrictEquiv d.data.inj).surjective ⟨η,hη⟩
  have hz : p.val.2 = η := congrArg Subtype.val hp
  let l := diagonal n (middle d.data.i) p
  have hh : ∀ g x, l (diagonal n τ g x) = diagonal n τ (η g) (l x) := by
    rw [← hz]
    exact middle_compat d.data p
  have hc : ∀ g x, (a.trans l.symm) (diagonal n τ g x) =
      diagonal n τ g ((a.trans l.symm) x) := by
    intro g x
    apply l.injective
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, he, hh]
  obtain ⟨k,hk⟩ := Commutant.matrix_exists d expV _ hc
  refine ⟨p,k,?_⟩
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext ?_ (DFunLike.congr_fun hz.symm x.right)
  change a x.left = l (tensor expV k x.left)
  rw [← hk,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]

theorem realize_surj [Finite G] : Function.Surjective (realize d.data expV) := by
  intro α
  obtain ⟨w,a,η,ha,q,hη,h⟩ := d.exhaust_stabilizer α
  obtain ⟨p,k,he⟩ := coordinates d ha hη
  obtain ⟨l,hl⟩ := Commutant.row_exists d w
  let u : W (Fin n) := Multiplicative.ofAdd l
  have hw : w = row τ expV u := Subtype.ext (MonoidHom.ext hl)
  have hk : Shear.lift (diagonal n τ) a η ha ∈ (realize d.data expV).range := by
    rw [he]
    have hh := in_range d.data expV (inr p) (inr k)
    change R d.data 1 * U d.data p * (S d.data expV 1 * K τ expV k) ∈ _ at hh
    rwa [map_one,map_one,one_mul,one_mul] at hh
  have hs : s d.data w ∈ (realize d.data expV).range := by
    rw [hw]
    have hh := in_range d.data expV 1 (inl u)
    rw [map_one,one_mul] at hh
    change S d.data expV u * K τ expV 1 ∈ _ at hh
    rwa [map_one,mul_one] at hh
  have ht : t (diagonal n τ) d.data.i q ∈ (realize d.data expV).range := by
    have hh := in_range d.data expV (inl (unpack q)) 1
    rw [map_one,mul_one] at hh
    change R d.data (unpack q) * U d.data 1 ∈ _ at hh
    rw [map_one,mul_one] at hh
    exact hh
  change α ∈ (realize d.data expV).range
  rw [h]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hk) ht

/-- The group isomorphism of Lemma 6, including the exhaustion argument. -/
def fullAut [Finite G] :
    Total (Fin n) (datum d.data expV) ≃* MulAut (Graph.H n τ) :=
  MulEquiv.ofBijective (realize d.data expV) ⟨realize_inj d,realize_surj d⟩

end Concrete
end Tower.Model
end

-- CenterAction
/-! # The center action and the formula for F₄ -/
noncomputable section
namespace Tower.Model
open SemidirectProduct Cohom Linear Multiplicative Variable Natural Subgroup
variable {ι G : Type} [Group G] [Fintype ι] [DecidableEq ι]
variable {σ : G →* MulAut (V ι)} {n : ℕ} (d : Input n σ)

abbrev Next (d : Input n σ) := Construction.Total (Fin n) (datum d.data expV)
abbrev nextAction (d : Input n σ) := onTotal (Fin n) (datum d.data expV)

def point (d : Input n σ) (v : V (Fin n)) : Graph.H n σ :=
  ⟨fun j => mask (v.toAdd.1 j) b, d.data.i (mask v.toAdd.2 b)⟩

include d in
theorem line_fixed (c : F) (g : G) :
    σ g (mask c b) = mask c b := by
  by_cases h : c = 0
  · simp [mask,h]
  · simpa [mask,h] using d.act.fixes g

theorem point_central (v : V (Fin n)) : point d v ∈ center (Graph.H n σ) := by
  rw [mem_center_iff]
  intro x
  apply SemidirectProduct.ext
  · funext j
    change x.left j * σ x.right (mask (v.toAdd.1 j) b) =
      mask (v.toAdd.1 j) b * σ (d.data.i (mask v.toAdd.2 b)) (x.left j)
    rw [line_fixed d,d.data.trivialB,MulAut.one_apply,mul_comm]
  · apply mul_inv_eq_iff_eq_mul.mp
    change x.right * d.data.i (mask v.toAdd.2 b) * x.right⁻¹ = _
    rw [← d.data.equiv, line_fixed d]; rfl

def points : V (Fin n) →* center (Graph.H n σ) where
  toFun v := ⟨point d v,point_central d v⟩
  map_one' := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext j
      exact show mask (0 : F) b = (1 : V ι) by simp [mask]
    · exact show d.data.i (mask (0 : F) b) = 1 by simp [mask]
  map_mul' v w := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext j
      change mask (v.toAdd.1 j + w.toAdd.1 j) b = mask (v.toAdd.1 j) b *
        σ (d.data.i (mask v.toAdd.2 b)) (mask (w.toAdd.1 j) b)
      rw [d.data.trivialB,MulAut.one_apply,mask_add expV]
    · change d.data.i (mask (v.toAdd.2 + w.toAdd.2) b) = _
      rw [mask_add expV,map_mul]; rfl

theorem mask_inj (ι : Type) : Function.Injective (fun c : F => mask c (b (ι := ι))) := by
  have bin : ∀ c : F, c = 0 ∨ c = 1 := by decide
  have hb : (b : V ι) ≠ 1 := by
    intro h
    exact one_ne_zero (congrArg (fun x : V ι => x.toAdd.2) h)
  intro x y he
  rcases bin x with rfl | rfl <;> rcases bin y with rfl | rfl <;>
    simp [mask,hb,Ne.symm hb] at he ⊢

def centerIso (d : Input n σ) : V (Fin n) ≃* center (Graph.H n σ) := by
  apply MulEquiv.ofBijective (points d)
  have hi : Function.Injective (points d) := by
    intro x y h
    apply toAdd.injective
    apply Prod.ext
    · exact funext fun j => mask_inj ι (congrArg (fun z => z.val.left j) h)
    · exact mask_inj ι (d.data.inj (congrArg (fun z => z.val.right) h))
  have hc : Nat.card (V (Fin n)) = Nat.card (center (Graph.H n σ)) := by
    rw [d.center_order]
    change Nat.card ((Fin n → F) × F) = _
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card,pow_succ]
  have : Finite (center (Graph.H n σ)) := (Nat.card_pos_iff.mp (hc ▸ (Nat.card_pos (α := V (Fin n))))).2
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩

theorem mask_dot {C : Type} [CommGroup C] (h : ∀ c : C, c*c=1) (c : C)
    (w x : Vec (Fin n)) :
    dot w (fun j => mask (x j) c) = mask (∑ j, w j * x j) c := by
  rw [mask_sum h]
  apply Finset.prod_congr rfl
  intro j _
  have hf : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases hf (w j) with he|he <;> simp [mask,he]

theorem K_point (k : G₂ (Fin n)) (x : V (Fin n)) :
    K σ expV k (point d x) = point d (natural (Fin n) (inr k) x) := by
  rw [formula_mat]
  exact SemidirectProduct.ext (tensor_pure expV k _ _) rfl

theorem S_point (w : Construction.W (Fin n)) (x : V (Fin n)) :
    S d.data expV w (point d x) = point d (natural (Fin n) (inl w) x) := by
  rw [formula_row]
  refine SemidirectProduct.ext rfl ?_
  change d.data.i (dot w.toAdd (fun j => mask (x.toAdd.1 j) b)) *
    d.data.i (mask x.toAdd.2 b) =
    d.data.i (mask ((∑ j, w.toAdd j * x.toAdd.1 j) + x.toAdd.2) b)
  rw [mask_dot expV,mask_add expV,map_mul]

theorem U_b (p : L d.data.i) : p.val.1 b = b := by
  have ht : ∀ g, σ g (p.val.1 b) = p.val.1 b := by
    intro g
    obtain ⟨h,rfl⟩ := p.val.2.surjective g
    rw [← equivariant d.data, d.act.fixes]
  exact ((socle d.act).unique _ ht).resolve_left
    (fun h => (socle d.act).nonzero (p.val.1.injective (h.trans (map_one _).symm)))

theorem U_point (p : L d.data.i) (x : V (Fin n)) :
    U d.data p (point d x) = point d x := by
  have he (c : F) : p.val.1 (mask c b) = mask c b := by
    by_cases hc : c = 0 <;> simp [mask,hc,U_b d p]
  refine SemidirectProduct.ext (funext fun j => he (x.toAdd.1 j)) ?_
  change p.val.2 (d.data.i (mask x.toAdd.2 b)) = _
  rw [p.property,he]; rfl

theorem R_point (v : Fin n → T σ d.data.i) (x : V (Fin n)) :
    R d.data v (point d x) = point d x := by
  refine SemidirectProduct.ext ?_ rfl
  change (point d x).left * (pack d.data.i v).val (d.data.i (mask x.toAdd.2 b)) = _
  rw [(pack d.data.i v).property.2, mul_one]

theorem on_center [Finite G] (g : Next d) (x : V (Fin n)) :
    fullAut d g (point d x) = point d (nextAction d g x) := by
  change realize d.data expV g (point d x) = point d (natural (Fin n) g.right x)
  rw [unroll, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, K_point,
    S_point, U_point, R_point, ← MulAut.mul_apply, ← map_mul, inl_left_mul_inr_right]

def centerPower (r : ℕ) :
    (Fin r → V (Fin n)) ≃* (Fin r → center (Graph.H n σ)) where
  toFun v l := centerIso d (v l)
  invFun z l := (centerIso d).symm (z l)
  left_inv v := funext fun l => (centerIso d).symm_apply_apply (v l)
  right_inv z := funext fun l => (centerIso d).apply_symm_apply (z l)
  map_mul' _ _ := funext fun _ => map_mul _ _ _

/-- The form of F₄ immediately before splitting off the elementary abelian
factor. The action on each of the four copies is through the same projection. -/
def nextIso [Finite G] :
    Graph.H 4 (nextAction d) ≃* F4 (Graph.H n σ) := by
  apply SemidirectProduct.congr (centerPower d 4) (fullAut d)
  intro g
  apply MulEquiv.ext
  intro x
  exact funext fun j => Subtype.ext (on_center d g (x j)).symm

end Tower.Model
end

-- Extend
/-! # Splitting a marked direct factor -/
noncomputable section
namespace Tower.Extend
open Tower.Construction Tower.Linear Tower.Natural Tower.Cohom Tower.Model
open SemidirectProduct Multiplicative
variable {M C : Type} [Group M] [CommGroup C] (d : Datum M C)
variable {n e : ℕ}

abbrev E (e : ℕ) := Fin e → C₂

def extended (e : ℕ) : Datum (M × E e) (C × E e) where
  exp x := Prod.ext (d.exp x.1) (funext fun _ => binary_exp _)
  ρ := {
    toFun m := MulEquiv.prodCongr (d.ρ m.1) (MulEquiv.refl _)
    map_one' := by
      apply MulEquiv.ext
      intro p
      exact Prod.ext (DFunLike.congr_fun (map_one d.ρ) p.1) rfl
    map_mul' x y := by
      apply MulEquiv.ext
      intro p
      exact Prod.ext (DFunLike.congr_fun (map_mul d.ρ x.1 y.1) p.1) rfl }
  j := MonoidHom.prodMap d.j (MonoidHom.id _)
  equiv m c := Prod.ext (d.equiv _ _)
    (show c.2 = m.2 * c.2 * m.2⁻¹ by rw [mul_comm m.2, mul_inv_cancel_right])
  trivial c := by
    apply MulEquiv.ext
    intro p
    exact Prod.ext (DFunLike.congr_fun (d.trivial c.1) p.1) rfl

def remove : Base (Fin n) (extended d e) →* Base (Fin n) d where
  toFun x := ⟨fun j => (x.left j).1,x.right.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def get (j : Fin e) : Base (Fin n) (extended d e) →* Base (Fin n) scalar where
  toFun x := ⟨fun k => (x.left k).2 j,x.right.2 j⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def extract (j : Fin e) : C × E e →* C₂ where
  toFun p := p.2 j
  map_one' := rfl
  map_mul' _ _ := rfl

theorem remove_act (p : Parabolic (Fin n)) (x : Base (Fin n) (extended d e)) :
    remove d (Construction.action (extended d e) p x) = Construction.action d p (remove d x) := by
  let f : C × E e →* C := MonoidHom.fst _ _
  apply SemidirectProduct.ext
  · exact tensor_natural (extended d e).exp d.exp f p.right x.left
  · have h := dot_natural f p.left.toAdd (tensor (extended d e).exp p.right x.left)
    rw [tensor_natural (extended d e).exp d.exp] at h
    exact congrArg (fun t => d.j t * x.right.1) h

theorem get_act (j : Fin e) (p : Parabolic (Fin n)) (x : Base (Fin n) (extended d e)) :
    get d j (Construction.action (extended d e) p x) =
      Construction.action scalar p (get d j x) := by
  apply SemidirectProduct.ext
  · exact tensor_natural (extended d e).exp scalar.exp (extract j) p.right x.left
  · have h := dot_natural (extract j) p.left.toAdd (tensor (extended d e).exp p.right x.left)
    rw [tensor_natural (extended d e).exp scalar.exp] at h
    exact congrArg (fun t => t * x.right.2 j) h

abbrev act (n : ℕ) := onTotal (Fin n) d

def recover (v : Fin e → V (Fin n)) (x : Total (Fin n) d) :
    Total (Fin n) (extended d e) :=
  ⟨⟨fun k => (x.left.left k,fun j => ofAdd ((v j).toAdd.1 k)),
    (x.left.right,fun j => ofAdd (v j).toAdd.2)⟩,x.right⟩

def toH (x : Total (Fin n) (extended d e)) : Graph.H e (act d n) :=
  ⟨fun j => plane (Fin n) (get d j x.left),⟨remove d x.left,x.right⟩⟩

def takeOut (n e : ℕ) : Total (Fin n) (extended d e) ≃* Graph.H e (act d n) where
  toFun := toH d
  invFun x := recover d x.left x.right
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · funext j
      change plane _ (get d j (x.left * Construction.action (extended d e) x.right y.left)) = _
      rw [map_mul,map_mul,get_act]
      rfl
    · refine SemidirectProduct.ext ?_ rfl
      change remove d (x.left * Construction.action (extended d e) x.right y.left) = _
      rw [map_mul,remove_act]; rfl

section Merge
variable {G B : Type} [Group G] [CommGroup B] (σ : G →* MulAut B)
abbrev nested (r e : ℕ) := Graph.H r (σ.comp (rightHom (φ := diagonal e σ)))

def together (r e : ℕ) (x : nested σ r e) : Graph.H (r+e) σ :=
  ⟨fun i => Sum.elim x.left x.right.left (finSumFinEquiv.symm i), x.right.right⟩

def merge (r e : ℕ) : nested σ r e ≃* Graph.H (r+e) σ where
  toFun := together σ r e
  invFun x := ⟨fun i => x.left (finSumFinEquiv (.inl i)),
    ⟨fun j => x.left (finSumFinEquiv (.inr j)), x.right⟩⟩
  left_inv x := by
    apply SemidirectProduct.ext
    · funext j; simp [together]
    · refine SemidirectProduct.ext ?_ rfl
      funext j; simp [together]
  right_inv x := by
    refine SemidirectProduct.ext ?_ rfl
    funext j
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective j
    cases k <;> simp [together]
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    funext j
    change Sum.elim _ _ (finSumFinEquiv.symm j) =
      Sum.elim _ _ (finSumFinEquiv.symm j) *
        σ x.right.right (Sum.elim _ _ (finSumFinEquiv.symm j))
    cases finSumFinEquiv.symm j <;> rfl
end Merge

variable {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
   {σ : G →* MulAut (V ι)} (D : Variable.Input n σ)

/-- An isomorphism of the two middle factors retaining the designated
subgroup suffices for the entire next step. -/
def step (p : Pair (datum D.data expV) (extended d e)) :
    F4 (Graph.H n σ) ≃* Graph.H (4+e) (act d n) := by
  let a := (p.total (Fin n)).trans (takeOut d n e)
  have h : ∀ x : Next D, nextAction D x = act d n (a x).right := fun _ => rfl
  let i : Graph.H 4 (nextAction D) ≃* nested (act d n) 4 e :=
    SemidirectProduct.congr (MulEquiv.refl _) a (by
      intro x
      apply MulEquiv.ext
      intro u
      funext j
      exact DFunLike.congr_fun (h x) (u j))
  exact ((nextIso D).symm.trans i).trans (merge (act d n) 4 e)
end Tower.Extend
end

-- Link
/-! # The recurrence from a marked stabilizer -/
noncomputable section
namespace Tower.Aux
open Construction Cohom Linear Extend Subgroup SemidirectProduct Natural
variable {Y H Q R : Type} [Group Y] [CommGroup H] [Group Q] [CommGroup R]
  {q : Datum Q R} {z : R} {y : Datum Y H} {e : ℕ}

/-- Equivariance on R, its inner map, and identification of all central shears. -/
structure Link (q : Datum Q R) (z : R) (y : Datum Y H) (e : ℕ) where
  η : Model.L q.j ≃* ((XGroup × Y) × E e)
  ℓ : R ≃* Coef H
  line : ℓ z = (f,1)
  inner : ∀ c, η (Recover.inner q c) = ((dQ y).j (ℓ c), 1)
  act : ∀ m c, ℓ (m.val.1 c) = (dQ y).ρ (η m).1 (ℓ c)
  shears : ∀ m, (∀ x, m.val.2 x * x⁻¹ ∈ center Q) ↔ (η m).1.1 ∈ XGroup.D ∧ (η m).1.2 = 1

structure Valid (q : Datum Q R) (z : R) : Prop where
  inj : Function.Injective q.j
  nez : z ≠ 1
  cent : ∀ x, x ∈ center Q ↔ x = 1 ∨ x = q.j z
  comm : ∃ a b, a*b = q.j z * (b*a)

namespace Link
variable (l : Link q z y e) (a : Valid q z)
  {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev source (ι : Type) [Fintype ι] [DecidableEq ι] (a : Valid q z) :=
  Total ι (Recover.system q a.inj).datum

def split (ι : Type) [Fintype ι] [DecidableEq ι] (l : Link q z y e) (a : Valid q z) :
    source ι a ≃* (Qnext y ι × E e) where
  toFun x := (⟨⟨fun j => l.ℓ (x.left.left j), (l.η x.left.right).1⟩,x.right⟩, (l.η x.left.right).2)
  invFun x := ⟨⟨fun j => l.ℓ.symm (x.1.left.left j), l.η.symm (x.1.left.right,x.2)⟩, x.1.right⟩
  left_inv x := by
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
    · exact funext fun _ => l.ℓ.symm_apply_apply _
    · exact l.η.symm_apply_apply _
  right_inv x := by
    refine Prod.ext (SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl) ?_
    · exact funext fun _ => l.ℓ.apply_symm_apply _
    · exact congrArg Prod.fst (l.η.apply_symm_apply _)
    · exact congrArg (@Prod.snd (XGroup × Y) (E e)) (l.η.apply_symm_apply (x.1.left.right,x.2))
  map_mul' x w := by
    let d := (Recover.system q a.inj).datum
    let v : ι → Coef H := fun j => l.ℓ (w.left.left j)
    have hv : (fun j => l.ℓ (tensor d.exp x.right.right w.left.left j)) =
        tensor (dQ y).exp x.right.right v :=
      tensor_natural d.exp (dQ y).exp l.ℓ.toMonoidHom x.right.right w.left.left
    have hm : l.η (x*w).left.right =
        l.η x.left.right * (((dQ y).j (dot x.right.left.toAdd (tensor (dQ y).exp x.right.right v)),1)
          * l.η w.left.right) := by
      rw [mul_mid,map_mul,map_mul]
      have hh := dot_natural l.ℓ.toMonoidHom x.right.left.toAdd (tensor d.exp x.right.right w.left.left)
      change l.ℓ _ = dot _ (fun j => l.ℓ _) at hh
      rw [hv] at hh
      rw [← hh,← l.inner]; rfl
    refine Prod.ext (SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl) ?_
    · funext j
      change l.ℓ ((x*w).left.left j) = _
      rw [mul_vec,Pi.mul_apply, map_mul]
      exact congrArg (l.ℓ (x.left.left j) * ·)
        ((l.act x.left.right _).trans (congrArg ((dQ y).ρ (l.η x.left.right).1) (congrFun hv j)))
    · exact congrArg Prod.fst hm
    · exact (congrArg Prod.snd hm).trans (by simp)

theorem fiber (x : R) :
    (x = 1 ∨ x = z) ↔ ∃ t : C₂, l.ℓ x = lineCoeffs H t := by
  constructor
  · rintro (rfl|rfl)
    · exact ⟨1,map_one l.ℓ⟩
    · exact ⟨bit,l.line⟩
  · rintro ⟨t,ht⟩
    rcases cases₂ t with rfl | rfl
    · exact Or.inl (l.ℓ.injective (ht.trans (map_one l.ℓ).symm))
    · exact Or.inr (l.ℓ.injective (ht.trans l.line.symm))

theorem split_criterion (x : source ι a) :
    (x.right = 1 ∧ (∀ j, x.left.left j = 1 ∨ x.left.left j = z) ∧
      ∀ m, x.left.right.val.2 m * m⁻¹ ∈ center Q) ↔
    (split ι l a x).1 ∈ (jQ y ι).range := by
  rw [l.shears,← markD_range]
  constructor
  · rintro ⟨hp,hv,⟨u,hu⟩,h1⟩
    choose w hw using fun j => (l.fiber _).mp (hv j)
    exact ⟨(u,w), SemidirectProduct.ext
      (SemidirectProduct.ext (funext fun j => (hw j).symm) (Prod.ext hu h1.symm)) hp.symm⟩
  · rintro ⟨⟨u,v⟩,he⟩
    refine ⟨congrArg SemidirectProduct.right he.symm,?_,⟨u,?_⟩,?_⟩
    · intro j
      exact (l.fiber _).mpr ⟨v j,congrArg (fun w => w.left.left j) he.symm⟩
    · exact congrArg (fun w => w.left.right.1) he
    · exact congrArg (fun w => w.left.right.2) he.symm

section
variable [Finite Q] [Finite R] (hd : 4 ≤ Fintype.card ι)

def middleIso (l : Link q z y e) (a : Valid q z) (hd : 4 ≤ Fintype.card ι) :
    Model.L (Marked.i (ι := ι) q z) ≃* (Qnext y ι × E e) :=
  (Recover.equiv q z a.inj a.nez a.cent hd).symm.trans (split ι l a)

include hd in
omit [Finite R] in
theorem marked_criterion (n : ℕ) (x : Model.L (Marked.i (ι := ι) q z)) :
    x ∈ (Model.mark (Marked.data q z n a.inj a.nez ((a.cent _).mpr (Or.inr rfl)))).range ↔
    (middleIso l a hd x).1 ∈ (jQ y ι).range := by
  obtain ⟨x,rfl⟩ := (Recover.equiv q z a.inj a.nez a.cent hd).surjective x
  have h := RecoverMark.equiv_mark q z a.inj a.cent hd a.nez a.comm n x
  rw [h, l.split_criterion, middleIso, MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
end
end Link
end Aux
end Tower
end

-- Split
/-! # Automorphisms of a product with a characteristic second factor -/

namespace Tower.Split

open Subgroup
open scoped IsMulCommutative

variable {J A K : Type} [Group J] [Group A] [Group K]

/-- The condition that every automorphism carries the right factor to itself.
The reverse inclusion follows by applying this condition to the inverse. -/
def RightCharacteristic (J A : Type) [Group J] [Group A] : Prop :=
  ∀ α : MulAut (J × A), ∀ a : A, (α (1,a)).1 = 1

theorem rightCharacteristic_iff :
    RightCharacteristic J A ↔ ((⊥ : Subgroup J).prod (⊤ : Subgroup A)).Characteristic := by
  rw [characteristic_iff_map_le]
  constructor
  · intro h α y hy
    rcases hy with ⟨⟨j,a⟩, ⟨hj,_⟩, rfl⟩
    change j = 1 at hj
    subst j
    exact ⟨h α a, mem_top _⟩
  · intro h α a
    exact (h α (mem_map_of_mem (f := α.toMonoidHom)
      (show ((1 : J),a) ∈ (⊥ : Subgroup J).prod (⊤ : Subgroup A) from
        ⟨rfl, mem_top _⟩))).1

/-- The parameter space for homomorphisms taking values in the center. -/
structure Coordinates (J A : Type) [Group J] [Group A] where
  encode : (Fin 4 → center A) ≃* (J →* center A)
  invariant : ∀ (u : Fin 4 → center A) (σ : MulAut J) (j : J), encode u (σ j) = encode u j
  equivariant : ∀ (u : Fin 4 → center A) (τ : MulAut A) (j : J),
    encode (diagonal 4 (centerAction A) τ u) j = centerAction A τ (encode u j)

section Extraction

variable (h : RightCharacteristic J A)

theorem fst_apply (α : MulAut (J × A)) (j : J) (a : A) :
    (α (j,a)).1 = (α (j,1)).1 * (α (1,a)).1 := by
  rw [← Prod.fst_mul, ← map_mul]
  simp

theorem snd_apply (α : MulAut (J × A)) (j : J) (a : A) :
    (α (j,a)).2 = (α (j,1)).2 * (α (1,a)).2 := by
  rw [← Prod.snd_mul, ← map_mul]
  simp

include h

theorem fst_only (α : MulAut (J × A)) (j : J) (a : A) :
    (α (j,a)).1 = (α (j,1)).1 := by rw [fst_apply, h, mul_one]

private theorem inv_fst (α : MulAut (J × A)) (j : J) :
    (α.symm ((α (j,1)).1,1)).1 = j := by
  rw [← fst_only h α.symm _ (α (j,1)).2, Prod.mk.eta, α.symm_apply_apply]

private theorem inv_snd (α : MulAut (J × A)) (a : A) :
    (α.symm (1,(α (1,a)).2)).2 = a := by
  have hp : (1, (α (1,a)).2) = α (1,a) := Prod.ext (h α a).symm rfl
  rw [hp, α.symm_apply_apply]

omit h in
private theorem fst_mul (α : MulAut (J × A)) (x y : J) :
    (α (x*y,1)).1 = (α (x,1)).1 * (α (y,1)).1 := by
  rw [← Prod.fst_mul, ← map_mul]
  simp

/-- The action on the quotient by the second factor. -/
def first (h : RightCharacteristic J A) (α : MulAut (J × A)) : MulAut J where
  toFun j := (α (j,1)).1
  invFun j := (α.symm (j,1)).1
  left_inv := inv_fst h α
  right_inv := inv_fst h α.symm
  map_mul' := fst_mul α

/-- The restriction to the characteristic factor. -/
def second (h : RightCharacteristic J A) (α : MulAut (J × A)) : MulAut A where
  toFun a := (α (1,a)).2
  invFun a := (α.symm (1,a)).2
  left_inv := inv_snd h α
  right_inv := inv_snd h α.symm
  map_mul' x y := by
    rw [← Prod.snd_mul, ← map_mul]
    simp

theorem central_value (α : MulAut (J × A)) (j : J) : (α (j,1)).2 ∈ center A := by
  rw [mem_center_iff]
  intro a
  obtain ⟨b, rfl⟩ := (second h α).surjective a
  change (α (1,b)).2 * (α (j,1)).2 = (α (j,1)).2 * (α (1,b)).2
  rw [← Prod.snd_mul, ← Prod.snd_mul, ← map_mul, ← map_mul]
  simp

def shear (h : RightCharacteristic J A) (α : MulAut (J × A)) : J →* center A where
  toFun j := ⟨(α (j,1)).2, central_value h α j⟩
  map_one' := by
    apply Subtype.ext
    change (α 1).2 = 1
    rw [map_one]
    rfl
  map_mul' x y := by
    apply Subtype.ext
    change (α (x*y,1)).2 = (α (x,1)).2 * (α (y,1)).2
    rw [← Prod.snd_mul, ← map_mul]
    simp

theorem factorization (α : MulAut (J × A)) (j : J) (a : A) :
    α (j,a) = (first h α j, (shear h α j).val * second h α a) :=
  Prod.ext (fst_only h α j a) (snd_apply α j a)
end Extraction

section Assembly

variable (C : Coordinates J A)

/-- The automorphism with the three prescribed coordinates. -/
def realize (p : MulAut J × F4 A) : MulAut (J × A) where
  toFun x := (p.1 x.1, (C.encode p.2.left x.1).val * p.2.right x.2)
  invFun y := (p.1.symm y.1,
    p.2.right.symm ((C.encode p.2.left (p.1.symm y.1)).val⁻¹ * y.2))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    refine Prod.ext (map_mul _ _ _) ?_
    change (C.encode p.2.left (x.1 * y.1)).val * p.2.right (x.2 * y.2) =
      ((C.encode p.2.left x.1).val * p.2.right x.2) *
        ((C.encode p.2.left y.1).val * p.2.right y.2)
    rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc,
      ← mul_assoc (C.encode p.2.left y.1).val,
      ← mem_center_iff.mp (C.encode p.2.left y.1).property, mul_assoc, mul_assoc]

theorem realize_apply (p : MulAut J × F4 A) (j : J) (a : A) :
    realize C p (j,a) = (p.1 j, (C.encode p.2.left j).val * p.2.right a) := rfl

def assemble : (MulAut J × F4 A) →* MulAut (J × A) where
  toFun := realize C
  map_one' := by
    apply MulEquiv.ext
    rintro ⟨j,a⟩
    rw [realize_apply]
    change (j, (C.encode 1 j).val * a) = (j,a)
    rw [map_one]
    simp
  map_mul' p q := by
    apply MulEquiv.ext
    rintro ⟨j,a⟩
    change realize C (p*q) (j,a) = realize C p (realize C q (j,a))
    rw [realize_apply, realize_apply, realize_apply, Prod.snd_mul,
      SemidirectProduct.mul_left, SemidirectProduct.mul_right, C.invariant,
      map_mul, MonoidHom.mul_apply, C.equivariant, Subgroup.coe_mul,
      MulAut.mul_apply, map_mul, mul_assoc]
    rfl

theorem assemble_injective : Function.Injective (assemble C) := by
  intro p q he
  have h (j : J) (a : A) := DFunLike.congr_fun he (j,a)
  refine Prod.ext (MulEquiv.ext fun j => congrArg Prod.fst (h j 1)) ?_
  apply SemidirectProduct.ext
  · apply C.encode.injective
    apply MonoidHom.ext
    intro j
    apply Subtype.ext
    have hh := congrArg Prod.snd (h j 1)
    change (C.encode p.2.left j).val * p.2.right 1 =
      (C.encode q.2.left j).val * q.2.right 1 at hh
    simpa using hh
  · apply MulEquiv.ext
    intro a
    have hh := congrArg Prod.snd (h 1 a)
    change (C.encode p.2.left 1).val * p.2.right a =
      (C.encode q.2.left 1).val * q.2.right a at hh
    simpa using hh

theorem assemble_surjective (h : RightCharacteristic J A) : Function.Surjective (assemble C) := by
  intro α
  refine ⟨(first h α, ⟨C.encode.symm (shear h α), second h α⟩), ?_⟩
  apply MulEquiv.ext
  rintro ⟨j,a⟩
  change (first h α j, (C.encode (C.encode.symm (shear h α)) j).val * second h α a) =
    α (j,a)
  rw [C.encode.apply_symm_apply, ← factorization]

/-- The split product isomorphism of Lemma 2. -/
noncomputable def splitAut (h : RightCharacteristic J A) (κ : MulAut J ≃* K) :
    MulAut (J × A) ≃* (K × F4 A) :=
  (MulEquiv.ofBijective (assemble C)
    ⟨assemble_injective C, assemble_surjective C h⟩).symm.trans
      (κ.prodCongr (MulEquiv.refl _))

end Assembly

section BinaryCharacters

/-- Four characters on J, dual to four elements generating J together
with elements of odd order. In Lemma 2 these elements lift generators
of the scalar groups, and the odd-order elements include the translations. -/
structure BinaryBasis (J : Type) [Group J] where
  χ : Fin 4 → J → Bool
  unit : ∀ i, χ i 1 = false
  product : ∀ i x y, χ i (x * y) = (χ i x ^^ χ i y)
  fixed : ∀ i (σ : MulAut J) x, χ i (σ x) = χ i x
  lifts : Fin 4 → J
  dual : ∀ i j, χ i (lifts j) = decide (i = j)
  generate : Subgroup.closure (Set.range lifts ∪ {x : J | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤

namespace BinaryBasis
variable (B : BinaryBasis J) (h₂ : ∀ z : center A, z^2 = 1)

private theorem eq_of_odd (h₂ : ∀ z : center A, z^2 = 1)
    (f : J →* center A) {x : J} {n : ℕ} (hx : x^(2*n+1) = 1) : f x = 1 := by
  have e := congrArg f hx
  rw [map_pow, map_one, pow_succ, pow_mul, h₂, one_pow, one_mul] at e
  exact e

include h₂ in
theorem determined (f g : J →* center A) (hl : ∀ i, f (B.lifts i) = g (B.lifts i)) :
    f = g := by
  have h : ⊤ ≤ f.eqLocus g := by
    rw [← B.generate, Subgroup.closure_le]
    rintro x (⟨i,rfl⟩ | ⟨n,hx⟩)
    · exact hl i
    · exact (eq_of_odd h₂ f hx).trans (eq_of_odd h₂ g hx).symm
  exact MonoidHom.ext fun x => h (mem_top x)

/-- The homomorphism taking the i-th chosen lift to the i-th coordinate. -/
def makeHom (B : BinaryBasis J) (h₂ : ∀ z : center A, z^2 = 1)
    (u : Fin 4 → center A) : J →* center A where
  toFun x := ∏ i, if B.χ i x then u i else 1
  map_one' := by simp [B.unit]
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : u i * u i = 1 := by rw [← pow_two, h₂]
    rw [B.product]
    cases B.χ i x <;> cases B.χ i y <;> simp [hi]

@[simp] theorem makeHom_lifts (u : Fin 4 → center A) (i : Fin 4) :
    makeHom B h₂ u (B.lifts i) = u i := by
  change (∏ j, if B.χ j (B.lifts i) then u j else 1) = u i
  simp [B.dual, Finset.prod_ite_eq']

def makeEquiv : (Fin 4 → center A) ≃* (J →* center A) where
  toFun := makeHom B h₂
  invFun f i := f (B.lifts i)
  left_inv u := funext (makeHom_lifts B h₂ u)
  right_inv f := determined B h₂ _ f (fun i => makeHom_lifts B h₂ _ i)
  map_mul' u v := by
    apply determined B h₂
    intro i
    rw [MonoidHom.mul_apply, makeHom_lifts, makeHom_lifts, makeHom_lifts]
    rfl

def coordinates (B : BinaryBasis J) (h₂ : ∀ z : center A, z^2 = 1) :
    Coordinates J A where
  encode := makeEquiv B h₂
  invariant u σ x := by
    change (∏ i, if B.χ i (σ x) then u i else 1) = ∏ i, if B.χ i x then u i else 1
    simp only [B.fixed]
  equivariant u τ x := by
    change (∏ i, if B.χ i x then centerAction A τ (u i) else 1) =
      centerAction A τ (∏ i, if B.χ i x then u i else 1)
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases B.χ i x <;> simp

end BinaryBasis
end BinaryCharacters

section NormalSubgroups

/-- The condition $O_p(A)=1$ written without constructing the p-core. -/
def TrivialCore (p : ℕ) (A : Type) [Group A] : Prop :=
  ∀ H : Subgroup A, H.Normal → IsPGroup p H → H = ⊥

/-- If A has trivial p-core, the image of any normal p-subgroup of J under
an automorphism of J × A has trivial projection onto A. -/
theorem normal_image {p : ℕ} (h : TrivialCore p A)
    {N : Subgroup J} (hn : N.Normal) (hp : IsPGroup p N)
    (α : MulAut (J × A)) {t : J} (ht : t ∈ N) : (α (t,1)).2 = 1 := by
  let S := N.prod (⊥ : Subgroup A)
  have hS : S.Normal := Subgroup.prod_normal _ _
  have hP : IsPGroup p S := by
    intro x
    obtain ⟨k,hk⟩ := hp ⟨x.val.1,x.property.1⟩
    refine ⟨k, Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [Subgroup.coe_pow]
      exact (map_pow (MonoidHom.fst J A) x.val (p^k)).trans
        (by exact congrArg Subtype.val hk)
    · have hx : (MonoidHom.snd J A) x.val = 1 := x.property.2
      rw [Subgroup.coe_pow]
      exact (map_pow (MonoidHom.snd J A) x.val (p^k)).trans (by rw [hx, one_pow]; rfl)
  let f := (MonoidHom.snd J A).comp α.toMonoidHom
  have hf : Function.Surjective f := by
    intro a
    exact ⟨α.symm (1,a), congrArg Prod.snd (α.apply_symm_apply (1,a))⟩
  have hm := mem_map_of_mem f (show (t,(1 : A)) ∈ S from ⟨ht,rfl⟩)
  rw [h _ (hS.map f hf) (hP.map f)] at hm
  exact hm

theorem centralizes_normal {p : ℕ} (h : TrivialCore p A) {N : Subgroup J}
    (hn : N.Normal) (hp : IsPGroup p N) (α : MulAut (J × A)) (a : A) :
    (α (1,a)).1 ∈ centralizer (N : Set J) := by
  rw [mem_centralizer_iff]
  intro t ht
  have ht' := normal_image h hn hp α.symm ht
  have e : α.symm (t,1) * (1,a) = (1,a) * α.symm (t,1) := by
    apply Prod.ext <;> simp [ht']
  have eh := congrArg α e
  rw [map_mul, map_mul, α.apply_symm_apply] at eh
  exact congrArg Prod.fst eh

/-- For the affine and dihedral products, take Nᵢ to be the translation
subgroup for the i-th prime. Its simultaneous centralizer with the other
translation groups is abelian. No maximality assumption on Nᵢ is needed. -/
theorem characteristic_of_normal {ι : Type} (p : ι → ℕ) (N : ι → Subgroup J)
    (hn : ∀ i, (N i).Normal) (hp : ∀ i, IsPGroup (p i) (N i))
    (ht : ∀ i, TrivialCore (p i) A)
    (hc : ∀ x y : J, (∀ i, x ∈ centralizer (N i : Set J)) →
      (∀ i, y ∈ centralizer (N i : Set J)) → x * y = y * x)
    (hz : center J = ⊥) : RightCharacteristic J A := by
  intro α a
  apply mem_bot.mp
  rw [← hz, mem_center_iff]
  intro x
  obtain ⟨⟨j,b⟩,he⟩ := α.surjective (x,1)
  have hfirst : (α (j,1)).1 * (α (1,a)).1 = (α (1,a)).1 * (α (j,1)).1 := by
    rw [← Prod.fst_mul, ← Prod.fst_mul, ← map_mul, ← map_mul]
    simp
  have hsecond := hc (α (1,b)).1 (α (1,a)).1
    (fun i => centralizes_normal (ht i) (hn i) (hp i) α b)
    (fun i => centralizes_normal (ht i) (hn i) (hp i) α a)
  have hx : (α (j,b)).1 = x := congrArg Prod.fst he
  rw [← hx, fst_apply, mul_assoc, hsecond, ← mul_assoc, hfirst, mul_assoc]

/-- Splitting with the group-specific hypotheses of the application displayed.
All data about the first factor are independent of A. -/
noncomputable def splitWithCores {ι : Type} (p : ι → ℕ) (N : ι → Subgroup J)
    (hn : ∀ i, (N i).Normal) (hp : ∀ i, IsPGroup (p i) (N i))
    (hc : ∀ x y : J, (∀ i, x ∈ centralizer (N i : Set J)) →
      (∀ i, y ∈ centralizer (N i : Set J)) → x * y = y * x)
    (hz : center J = ⊥) (B : BinaryBasis J) (κ : MulAut J ≃* K)
    (ht : ∀ i, TrivialCore (p i) A) (h₂ : ∀ z : center A, z^2 = 1) :
    MulAut (J × A) ≃* (K × F4 A) :=
  splitAut (B.coordinates h₂) (characteristic_of_normal p N hn hp ht hc hz) κ

end NormalSubgroups

section CorePreservation

variable {p : ℕ}

/-- A normal p-subgroup of Aut A can contain no nonidentity inner
automorphism if A has trivial p-core. In the preimage D, each Sylow
p-subgroup maps onto the given group of inner automorphisms. Its conjugation
action on D therefore accounts for every conjugation in D. -/
theorem inner_trivial [Finite A] [Fact p.Prime] (ht : TrivialCore p A)
    {P : Subgroup (MulAut A)} (hn : P.Normal) (hp : IsPGroup p P)
    {a : A} (ha : MulAut.conj a ∈ P) : MulAut.conj a = 1 := by
  let D := P.comap MulAut.conj
  have hD : D.Normal := hn.comap _
  let f : D →* P := (MulAut.conj.comp D.subtype).codRestrict P (fun d => d.property)
  let S : Sylow p D := Classical.choice inferInstance
  have cover : ∀ x : D, ∃ y : D, y ∈ S.toSubgroup ∧ MulAut.conj y.val = MulAut.conj x.val := by
    intro x
    have htop : S.toSubgroup.map f.rangeRestrict = ⊤ := by
      rw [← Sylow.coe_mapSurjective f.rangeRestrict_surjective]
      symm
      exact (S.mapSurjective f.rangeRestrict_surjective).is_maximal'
        ((hp.to_subgroup f.range).to_subgroup ⊤) le_top
    have hx : f.rangeRestrict x ∈ S.toSubgroup.map f.rangeRestrict := by rw [htop]; exact mem_top _
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨y,hy,congrArg (fun z : f.range => z.val.val) he⟩
  have hs : S.toSubgroup.Normal := by
    constructor
    intro d hd x
    obtain ⟨y,hy,he⟩ := cover x
    have eq : y * d * y⁻¹ = x * d * x⁻¹ := Subtype.ext (DFunLike.congr_fun he d.val)
    rw [← eq]
    exact S.toSubgroup.mul_mem (S.toSubgroup.mul_mem hy hd) (S.toSubgroup.inv_mem hy)
  have hc : S.toSubgroup.Characteristic := S.characteristic_of_normal hs
  have hbot := ht (S.toSubgroup.map D.subtype) inferInstance (S.isPGroup'.map _)
  obtain ⟨y,hy,he⟩ := cover ⟨a,ha⟩
  have hy' := mem_map_of_mem D.subtype hy
  rw [hbot, mem_bot] at hy'
  change y.val = 1 at hy'
  change MulAut.conj y.val = MulAut.conj a at he
  rw [← he, hy', map_one]

theorem displacement [Finite A] [Fact p.Prime] (ht : TrivialCore p A)
    {P : Subgroup (MulAut A)} (hn : P.Normal) (hp : IsPGroup p P)
    {α : MulAut A} (hα : α ∈ P) (a : A) : α a * a⁻¹ ∈ center A := by
  rw [← ker_conj, MonoidHom.mem_ker]
  apply inner_trivial ht hn hp
  have eq : MulAut.conj (α a) = α * MulAut.conj a * α⁻¹ := by
    apply MulEquiv.ext
    intro b
    simp [MulAut.mul_apply, MulAut.conj_apply]
  rw [map_mul, eq, map_inv, mul_assoc α, mul_assoc α]
  exact P.mul_mem hα (by simpa only [mul_assoc] using hn.conj_mem _ (P.inv_mem hα) (MulAut.conj a))

private theorem odd_involution {G : Type} [Group G] (ho : Odd p)
    {H : Subgroup G} (hp : IsPGroup p H) {g : G} (hg : g ∈ H) (h2 : g^2 = 1) : g = 1 := by
  obtain ⟨n,hn⟩ := hp ⟨g,hg⟩
  obtain ⟨k,hk⟩ := ho.pow (n := n)
  have he : g^(p^n) = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hn
  rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul] at he
  exact he

private theorem right_one_square (h₂ : ∀ z : center A, z^2 = 1)
    {x : F4 A} (hx : x.right = 1) : x^2 = 1 := by
  rw [pow_two]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, hx, map_one, MulAut.one_apply]
    funext i
    exact (pow_two (x.left i)).symm.trans (h₂ _)
  · simp [hx]

open SemidirectProduct

private theorem fixes_center (ho : Odd p) (h₂ : ∀ z : center A, z^2 = 1)
    {R : Subgroup (F4 A)} (hn : R.Normal) (hp : IsPGroup p R)
    {r : F4 A} (hr : r ∈ R) (z : center A) : r.right z.val = z.val := by
  let v : F4 A := inl (fun _ => z)
  have hv : v.right = 1 := rfl
  have hh := R.mul_mem hr (hn.conj_mem _ (R.inv_mem hr) v)
  have he := odd_involution ho hp hh (right_one_square h₂ (by simp [hv]))
  have eq : r * v = v * r := by
    rw [mul_assoc v, ← mul_assoc r, ← mul_assoc] at he
    rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one]
    exact he
  have el := congrArg SemidirectProduct.left eq
  rw [mul_left, mul_left, hv, map_one, MulAut.one_apply, mul_comm v.left] at el
  exact congrArg (fun y : Fin 4 → center A => (y 0).val) (mul_left_cancel el)

/-- The last assertion of Lemma 2, for any odd prime. -/
theorem trivialCore_F4 [Finite A] [Fact p.Prime] (ho : Odd p)
    (ht : TrivialCore p A) (h₂ : ∀ z : center A, z^2 = 1) : TrivialCore p (F4 A) := by
  intro R hn hp
  apply (eq_bot_iff_forall R).mpr
  intro r hr
  let P := R.map rightHom
  have hP : P.Normal := hn.map _ rightHom_surjective
  have hQ : IsPGroup p P := hp.map _
  have hr' : r.right ∈ P := mem_map_of_mem rightHom hr
  have hright : r.right = 1 := by
    apply odd_involution ho hQ hr'
    rw [pow_two]
    apply MulEquiv.ext
    intro x
    let z : center A := ⟨r.right x * x⁻¹, displacement ht hP hQ hr' x⟩
    have hz : r.right x = z.val * x := by simp [z]
    have hzz : z.val * z.val = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, pow_two, Subgroup.coe_mul] using
        congrArg Subtype.val (h₂ z)
    change r.right (r.right x) = x
    rw [hz, map_mul, fixes_center ho h₂ hn hp hr, hz, ← mul_assoc, hzz, one_mul]
  exact odd_involution ho hp hr (right_one_square h₂ hright)

end CorePreservation

/-- Transport of the p-core hypothesis to the next chosen representative. -/
theorem TrivialCore.transport {p : ℕ} (ht : TrivialCore p A) (e : A ≃* J) :
    TrivialCore p J := by
  intro H hn hp
  have hm := ht _ (hn.map e.symm.toMonoidHom e.symm.surjective) (hp.map _)
  apply (eq_bot_iff_forall H).mpr
  intro x hx
  have hx' := mem_map_of_mem e.symm.toMonoidHom hx
  rw [hm, mem_bot] at hx'
  exact e.symm.injective (hx'.trans (map_one e.symm).symm)

/-- The p-core hypothesis at the initial 2-group. -/
theorem trivialCore_of_two_group {p : ℕ} (ho : Odd p) (h : IsPGroup 2 A) :
    TrivialCore p A := by
  intro H _ hp
  apply (eq_bot_iff_forall H).mpr
  intro x hx
  obtain ⟨n,hn⟩ := h x
  obtain ⟨m,hm⟩ := hp ⟨x,hx⟩
  have he : x^(p^m) = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hm
  have hc : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨k,hk⟩ := ho
    omega)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one he)
  rw [((hc.pow_left n).pow_right m).gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

end Tower.Split

-- Recurrence
/-! # 根据 F₄ 的递推构造各阶段，并与题设的自同构塔逐层建立同构。 -/
namespace Tower.Iteration
open Tower.Split Tower.Cohom Subgroup

noncomputable section
def extra : ℕ → ℕ
  | 0 => 1
  | i+1 => i+1

def copies : ℕ → ℕ
  | 0 => 4
  | i+1 => 4 + extra i

def dim : ℕ → ℕ
  | 0 => 4
  | i+1 => copies i

local instance finiteSDP {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {φ : B →* MulAut A} : Finite (A ⋊[φ] B) :=
  Finite.of_equiv (A × B) SemidirectProduct.equivProd.symm

structure FixedFactor (p : Fin 4 → ℕ) (J K : Type) [Group J] [Group K] where
  N : Fin 4 → Subgroup J
  normal : ∀ j, (N j).Normal
  primary : ∀ j, IsPGroup (p j) (N j)
  commuting : ∀ x y : J, (∀ j, x ∈ centralizer (N j : Set J)) →
    (∀ j, y ∈ centralizer (N j : Set J)) → x * y = y * x
  centerless : center J = ⊥
  chars : BinaryBasis J
  iso : MulAut J ≃* K

structure Start (J K A : Type) [Group J] [Group K] [Group A] where
  p : Fin 4 → ℕ
  prime : ∀ j, (p j).Prime
  odd : ∀ j, Odd (p j)
  first : FixedFactor p J K
  later : FixedFactor p K K
  order : Nat.card J ∣ Nat.card K
  small : IsPGroup 2 A
  size : Nat.card (center A) = 32
  exp : ∀ z : center A, z^2 = 1

/-- The groups Γ_i and their representations on the individual translation
modules. Only the action-on-B conditions are needed here. -/
structure Block (i : ℕ) where
  Γ : Type
  [grp : Group Γ]
  [fin : Finite Γ]
  σ : Γ →* MulAut (V (Fin (dim i)))
  input : Variable.Input (copies i) σ
  linear : G₂ (Fin (dim i)) →* Γ
  inj : Function.Injective linear

instance {i : ℕ} (b : Block i) : Group b.Γ := b.grp
instance {i : ℕ} (b : Block i) : Finite b.Γ := b.fin

abbrev Block.H {i} (D : Block i) := Graph.H (copies i) D.σ

/-- These two equivalences are the initialization and the uniform
one-step computation for the family. They are real proof obligations. -/
structure Recurrence (A : Type) [Group A] where
  data : ∀ i, Block i
  init : F4 A ≃* (data 0).H
  next : ∀ i, F4 (data i).H ≃* (data (i+1)).H

variable {J K A : Type} [Group J] [Group K] [Group A]
variable (s : Start J K A) (r : Recurrence A)
variable [Finite J] [Finite K] [Finite A]

omit [Finite J] [Finite K] in
include s in
theorem cores (r : Recurrence A) (j : Fin 4) (i : ℕ) :
    TrivialCore (s.p j) (r.data i).H := by
  let : Fact (s.p j).Prime := ⟨s.prime j⟩
  induction i with
  | zero =>
    have h := trivialCore_of_two_group (s.odd j) s.small
    exact (trivialCore_F4 (s.odd j) h s.exp).transport r.init
  | succ i ih =>
    exact (trivialCore_F4 (s.odd j) ih (r.data i).input.center_exponent).transport (r.next i)

def stage (J K : Type) {A : Type} [Group A] (r : Recurrence A) : ℕ → Type
  | 0 => J × A
  | i+1 => K × (r.data i).H

instance stageGroup : ∀ m, Group (stage J K r m)
  | 0 => inferInstanceAs (Group (J × A))
  | i+1 => inferInstanceAs (Group (K × (r.data i).H))

instance stageFinite : ∀ m, Finite (stage J K r m)
  | 0 => inferInstanceAs (Finite (J × A))
  | i+1 => inferInstanceAs (Finite (K × (r.data i).H))

def FixedFactor.apply {p : Fin 4 → ℕ} (D : FixedFactor p J K)
    (ht : ∀ j, TrivialCore (p j) A) (he : ∀ z : center A, z^2 = 1) :
    MulAut (J × A) ≃* (K × F4 A) :=
  splitWithCores p D.N D.normal D.primary D.commuting D.centerless D.chars D.iso ht he

def step (s : Start J K A) (r : Recurrence A) :
    ∀ m, stage J K r (m+1) ≃* MulAut (stage J K r m)
  | 0 =>
    ((s.first.apply (fun j => trivialCore_of_two_group (s.odd j) s.small) s.exp).trans
      (MulEquiv.prodCongr (MulEquiv.refl K) r.init)).symm
  | i+1 =>
    ((s.later.apply (fun j => cores s r j i) (r.data i).input.center_exponent).trans
      (MulEquiv.prodCongr (MulEquiv.refl K) (r.next i))).symm

/-- 将题设中的每一层与递推得到的坐标群对齐。 -/
def identify (s : Start J K A) (r : Recurrence A) :
    ∀ m, OMA.S_mo_311696.stage (GrpCat.of (J × A)) m ≃* stage J K r m
  | 0 => MulEquiv.refl (J × A)
  | i+1 => (transportAut (identify s r i)).trans (step s r i).symm

end
end Tower.Iteration

-- NextQ
/-! # The successor marked pair -/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct

private theorem markD_conj_mem (x : XGroup) (s : S) :
    ∃ r, markD r = x * markD s * x⁻¹ := by
  change x * markD s * x⁻¹ ∈ markD.range
  rw [markD_range]
  apply (inferInstance : XGroup.D.Normal).conj_mem
  rw [← markD_range]
  exact ⟨s,rfl⟩

/-- Conjugation on the marked plane, written in the two coordinates t,f. -/
def dConj (x : XGroup) : MulAut S where
  toFun s := (markD_conj_mem x s).choose
  invFun s := (markD_conj_mem x⁻¹ s).choose
  left_inv s := by
    apply markD_inj
    rw [(markD_conj_mem _ _).choose_spec, (markD_conj_mem _ _).choose_spec]
    group
  right_inv s := by
    apply markD_inj
    rw [(markD_conj_mem _ _).choose_spec, (markD_conj_mem _ _).choose_spec]
    group
  map_mul' s t := by
    apply markD_inj
    rw [(markD_conj_mem x (s*t)).choose_spec, map_mul markD, map_mul markD, (markD_conj_mem x s).choose_spec,
      (markD_conj_mem x t).choose_spec]
    group

theorem markD_dConj (x : XGroup) (s : S) :
    markD (dConj x s) = x * markD s * x⁻¹ := (markD_conj_mem x s).choose_spec

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jQ_inj (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (jQ y ι) := by
  intro r s h
  exact Prod.ext (markD_inj (congrArg (fun g => g.left.right.1) h))
    (putH_inj H ι (congrArg (fun g => g.left.left) h))

omit [Fintype ι] [DecidableEq ι] in
private theorem baseAct_mark (s : S) : baseAct ι (dQ y) (markD s, 1) = 1 := by
  apply MulEquiv.ext
  intro v
  funext j
  change (rho (alpha (markD s)) (v j).1, y.ρ 1 (v j).2) = v j
  rw [alpha_D,map_one,map_one]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem baseAct_line (m : XGroup × Y) (v : Hnext ι) :
    baseAct ι (dQ y) m (putH H ι v) = putH H ι v := by
  funext j
  change ((1,v j * mask (alpha m.1).toAdd (1 : C₂)), y.ρ m.2 1) = ((1,v j),1)
  simp [mask]

private theorem tensor_line (k : G₂ ι) (v : Hnext ι) :
    tensor (dQ y).exp k (putH H ι v) = putH H ι (tensor binary_exp k v) :=
  (tensor_natural binary_exp (dQ y).exp (lineCoeffs H) k v).symm

omit [DecidableEq ι] in
private theorem dot_line (w : Vec ι) (v : Hnext ι) :
    (dQ y).j (dot w (putH H ι v)) = 1 := by
  have he : dot w (putH H ι v) = lineCoeffs H (dot w v) :=
    (dot_natural (lineCoeffs H) w v).symm
  rw [he]
  exact Prod.ext (map_one zpow) (map_one y.j)

/-- The two actions on the successor mark. -/
def actionQ (g : Qnext y ι) : MulAut (Coef (Hnext ι)) :=
  MulEquiv.prodCongr (dConj g.left.right.1) (tensor binary_exp (kappa (dQ y) g))

theorem actionQ_spec (g : Qnext y ι) (r : Coef (Hnext ι)) :
    jQ y ι (actionQ y g r) = g * jQ y ι r * g⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left]
    change (⟨putH H ι (tensor binary_exp g.right.right r.2),
        (markD (dConj g.left.right.1 r.1),1)⟩ : Base ι (dQ y)) *
          Construction.action (dQ y) 1 g.left =
      g.left * Construction.action (dQ y) g.right ⟨putH H ι r.2,(markD r.1,1)⟩
    rw [map_one, MulAut.one_apply]
    apply SemidirectProduct.ext
    · rw [mul_left, mul_left, action_left]
      dsimp only
      rw [baseAct_mark, MulAut.one_apply, tensor_line y, baseAct_line y, mul_comm]
    · rw [mul_right, mul_right, action_right]
      dsimp only
      rw [tensor_line y, dot_line y, one_mul]
      refine Prod.ext ?_ ?_
      · change markD (dConj g.left.right.1 r.1) * g.left.right.1 = g.left.right.1 * markD r.1
        rw [markD_dConj, inv_mul_cancel_right]
      · exact (one_mul _).trans (mul_one _).symm
  · exact (one_mul g.right).trans (mul_one g.right).symm

/-- The datum for (Q⁺,R⁺), with the mark represented by jQ. -/
def nextQ (ι : Type) [Fintype ι] [DecidableEq ι] :
    Datum (Qnext y ι) (Coef (Hnext ι)) where
  exp r := Prod.ext (expS r.1) (funext fun j => binary_exp _)
  ρ := MonoidHom.mk' (actionQ y) (by
    intro g h
    apply MulEquiv.ext
    intro r
    apply jQ_inj y ι
    change jQ y ι _ = jQ y ι (actionQ y g (actionQ y h r))
    rw [actionQ_spec, actionQ_spec, actionQ_spec]
    group)
  j := jQ y ι
  equiv := actionQ_spec y
  trivial r := by
    apply MulEquiv.ext
    intro s
    apply jQ_inj y ι
    change jQ y ι (actionQ y (jQ y ι r) s) = jQ y ι s
    rw [actionQ_spec, ← map_mul, mul_comm r s, map_mul, mul_inv_cancel_right]

@[simp] theorem nextQ_j (r : Coef (Hnext ι)) : (nextQ y ι).j r = jQ y ι r := rfl
theorem nextQ_ρ (g : Qnext y ι) (r : Coef (Hnext ι)) :
    (nextQ y ι).ρ g r =
      (dConj g.left.right.1 r.1, tensor binary_exp (kappa (dQ y) g) r.2) := rfl

theorem nextQ_inj (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (nextQ y ι).j := jQ_inj y ι

theorem nextQ_nez (ι : Type) : ((f,1) : Coef (Hnext ι)) ≠ 1 := by
  intro h
  exact bit_ne (congrArg (fun s => s.1.2) h)

theorem jQ_f (ι : Type) [Fintype ι] [DecidableEq ι] :
    jQ y ι (f,1) = mid (dQ y) (ι := ι) (XGroup.z,1) := by
  exact SemidirectProduct.ext (SemidirectProduct.ext (map_one (putH H ι)) (Prod.ext markD_f rfl)) rfl

private theorem next_mid_center (hy : Good y) (m : XGroup × Y) :
    m ∈ center (XGroup × Y) ↔ m = 1 ∨ m = (XGroup.z,1) := by
  constructor
  · intro hm
    have hx : m.1 ∈ center XGroup :=
      mem_center_iff.mpr fun x => congrArg Prod.fst (mem_center_iff.mp hm (x,1))
    have hh : m.2 ∈ center Y :=
      mem_center_iff.mpr fun a => congrArg Prod.snd (mem_center_iff.mp hm (1,a))
    rw [hy.cent,mem_bot] at hh
    exact ((XGroup.mem_center m.1).mp hx).imp (fun h => Prod.ext h hh) (fun h => Prod.ext h hh)
  · rintro (rfl|rfl)
    · exact (center _).one_mem
    · apply mem_center_iff.mpr
      intro g
      have hz : XGroup.z ∈ center XGroup := (XGroup.mem_center _).mpr (Or.inr rfl)
      exact Prod.ext (mem_center_iff.mp hz g.1) ((mul_one _).trans (one_mul _).symm)

theorem nextQ_center (hy : Good y) (hd : 4 ≤ Fintype.card ι) (q : Qnext y ι) :
    q ∈ center (Qnext y ι) ↔ q = 1 ∨ q = (nextQ y ι).j (f,1) := by
  rw [nextQ_j, jQ_f]
  constructor
  · intro h
    obtain ⟨he,hm,_⟩ := (Construction.center_iff (dQ y) hd q).mp h
    rcases (next_mid_center y hy _).mp hm with h1|hz
    · exact Or.inl (by rw [he,h1,map_one])
    · exact Or.inr (by rw [he,hz])
  · rintro (rfl|rfl)
    · exact (center _).one_mem
    · apply (mid_center_iff _ hd _).mpr
      refine ⟨(next_mid_center y hy _).mpr (Or.inr rfl), ?_⟩
      have h : (dQ y).j (t,1) = (XGroup.z,1) := Prod.ext rfl (map_one y.j)
      rw [← h, (dQ y).trivial]

theorem nextQ_comm (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ a b : Qnext y ι, a*b = (nextQ y ι).j (f,1) * (b*a) := by
  obtain ⟨p,q,h⟩ := XGroup.involution.2.2
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc] at h
  refine ⟨mid (dQ y) (p,1), mid (dQ y) (q,1), ?_⟩
  rw [nextQ_j, jQ_f, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg (mid (dQ y)) (Prod.ext h (by simp))

/-- The input for the variable group at the successor. -/
def nextQ_input (hy : Good y) (n : ℕ) (hd : 4 ≤ Fintype.card ι) (hn : 4 ≤ n)
    {κ : Type} [Fintype κ] [DecidableEq κ] (hk : 4 ≤ Fintype.card κ) :
    Variable.Input n (onTotal κ (nextQ y ι)) :=
  Marked.input (nextQ y ι) (f,1) n (nextQ_inj y ι) (nextQ_nez ι)
    (nextQ_center y hy hd) (nextQ_comm y ι) hk hn

/-! ## Intrinsic recovery of the natural module

The image of the natural module under an automorphism preserving the mark
could a priori project to the two-dimensional plane. We rule out its
first coordinate by coinvariance on the module and triviality on the
plane quotient, then its second coordinate by triviality on the fixed
line of the plane. This is the two-commutator argument of the article.
-/

theorem dConj_fixed (x : XGroup) (s : S) (hs : s.1 = 1) :
    dConj x s = s := by
  have hm : markD s = zpow s.2 := by
    change dpow s.1 * zpow s.2 = _
    rw [hs,map_one,one_mul]
  apply markD_inj
  rw [markD_dConj, hm, mem_center_iff.mp (zpow_cent s.2) x, mul_inv_cancel_right]

theorem dConj_first (x : XGroup) (s : S) : (dConj x s).1 = s.1 := by
  by_cases h : s.1 = 1
  · rw [dConj_fixed x s h]
  by_cases h' : (dConj x s).1 = 1
  · exact congrArg Prod.fst ((dConj x).injective (dConj_fixed x _ h'))
  exact ((cases₂ _).resolve_left h').trans ((cases₂ _).resolve_left h).symm

/-- The vector summand of the successor mark. -/
def jQline (ι : Type) [Fintype ι] [DecidableEq ι] : Hnext ι →* Qnext y ι :=
  (jQ y ι).comp (MonoidHom.inr _ _)

theorem jQline_eq (v : Hnext ι) : jQline y ι v = jQ y ι (1,v) := rfl

theorem jQline_vec (v : Hnext ι) :
    jQline y ι v = vec (dQ y) (putH H ι v) := by
  refine SemidirectProduct.ext (SemidirectProduct.ext rfl ?_) rfl
  exact Prod.ext (map_one markD) rfl

theorem jQline_conj (g : Qnext y ι) (v : Hnext ι) :
    jQline y ι (tensor binary_exp (kappa (dQ y) g) v) = g * jQline y ι v * g⁻¹ := by
  rw [jQline_eq,jQline_eq, ← actionQ_spec]
  apply congrArg (jQ y ι)
  exact Prod.ext (map_one (dConj g.left.right.1)).symm rfl

theorem jQline_inj (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (jQline y ι) := by
  intro a b h
  rw [jQline_vec,jQline_vec] at h
  exact putH_inj H ι (vec_injective _ h)

theorem jQline_image (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) (v : Hnext ι) :
    a (jQline y ι v) ∈ (jQline y ι).range := by
  obtain ⟨τ,hτ⟩ := Normalize.restrict_image (dQ y) a (jQ y ι) (jQ_inj y ι) ha
  let u : Hnext ι →* S :=
    (MonoidHom.fst S _).comp (τ.toMonoidHom.comp (MonoidHom.inr _ _))
  have key (k : G₂ ι) (w : Hnext ι) :
      u (tensor binary_exp k w) = dConj (a (mat (dQ y) k)).left.right.1 (u w) := by
    have hh := congrArg a (jQline_conj y (mat (dQ y) k) w)
    rw [jQline_eq, jQline_eq, hτ, map_mul, map_mul, map_inv, hτ, ← actionQ_spec] at hh
    exact congrArg Prod.fst (jQ_inj y ι hh)
  have hfst (w : Hnext ι) : (u w).1 = 1 := by
    apply tensor_coinvariant binary_exp hd ((MonoidHom.fst C₂ C₂).comp u) _ w
    intro k b
    change (u (tensor binary_exp k b)).1 = (u b).1
    rw [key,dConj_first]
  have hu : u v = 1 := by
    apply tensor_coinvariant binary_exp hd u _ v
    intro k b
    rw [key,dConj_fixed _ _ (hfst b)]
  refine ⟨(τ (1,v)).2, ?_⟩
  rw [jQline_eq,jQline_eq,hτ]
  exact congrArg (jQ y ι) (Prod.ext hu.symm rfl)

theorem jQline_preserved (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) (x : Qnext y ι) :
    a x ∈ (jQline y ι).range ↔ x ∈ (jQline y ι).range := by
  constructor
  · rintro ⟨v,hv⟩
    have hsymm (g) : a.symm g ∈ (jQ y ι).range ↔ g ∈ (jQ y ι).range := by
      rw [← ha (a.symm g), a.apply_symm_apply]
    have h := jQline_image y hd a.symm hsymm v
    rw [hv,a.symm_apply_apply] at h
    exact h
  · rintro ⟨v,rfl⟩
    exact jQline_image y hd a ha v

/-- An automorphism stabilizing the successor mark induces an inner
coordinate change on the general linear quotient. -/
theorem nextQ_hk (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ k : G₂ ι, ∀ x, kappa (dQ y) (a x) = k * kappa (dQ y) x * k⁻¹ := by
  let J := (jQline y ι).comp binaryCoords.toMonoidHom
  have hJ : Function.Injective J := (jQline_inj y ι).comp binaryCoords.injective
  have herr : J.range = (jQline y ι).range := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨binaryCoords v,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨binaryCoords.symm w,rfl⟩
  apply Normalize.kappa_of_vec (dQ y) a J hJ
  · intro x v
    change jQline y ι (binaryCoords (ofAdd (act _ v))) =
      x * jQline y ι (binaryCoords (ofAdd v)) * x⁻¹
    rw [← jQline_conj, ← tensor_binary]
    rfl
  · rw [herr]
    exact jQline_preserved y hd a ha

end Tower.Aux
end

-- Chain
/-! # Passage from marked stabilizers to iterated automorphisms -/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct
open Tower.Iteration Tower.Extend

def pairOfRange {A B C D : Type} [Group A] [Group B] [CommGroup C] [CommGroup D]
    {d : Datum A C} {e : Datum B D} (hd : Function.Injective d.j)
    (he : Function.Injective e.j) (η : A ≃* B)
    (h : ∀ x, x ∈ d.j.range ↔ η x ∈ e.j.range) : Pair d e := by
  have ex : ∀ c, ∃ z, e.j z = η (d.j c) := fun c => (h _).mp ⟨c,rfl⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro c c' eq
    exact hd (η.injective (by rw [← hf, eq, hf]))
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := η.surjective (e.j z)
    obtain ⟨c,rfl⟩ := (h _).mpr ⟨z,hx.symm⟩
    exact ⟨c,he ((hf c).trans hx)⟩
  let t : C ≃* D :=
    { toEquiv := Equiv.ofBijective f ⟨inj,surj⟩
      map_mul' := fun c c' => he (show e.j (f (c*c')) = e.j (f c * f c') by
        rw [hf,map_mul,map_mul,map_mul,hf,hf]) }
  refine ⟨η,t,fun c => (hf c).symm,?_⟩
  intro a c
  apply he
  change e.j (f (d.ρ a c)) = e.j (e.ρ (η a) (f c))
  rw [hf,e.equiv,hf,d.equiv,map_mul,map_mul,map_inv]

theorem copies_ge (i : ℕ) : 4 ≤ copies i := by
  cases i <;> simp [copies]

theorem dim_ge (i : ℕ) : 4 ≤ Fintype.card (Fin (dim i)) := by
  rw [Fintype.card_fin]
  cases i with
  | zero => exact le_rfl
  | succ i => exact copies_ge i

variable {Y H Q R : Type} [Group Y] [CommGroup H] [Group Q] [CommGroup R]
  {q : Datum Q R} {z : R} {y : Datum Y H} {e : ℕ}

local instance finiteSDP {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {φ : B →* MulAut A} : Finite (A ⋊[φ] B) :=
  Finite.of_equiv (A × B) SemidirectProduct.equivProd.symm

variable [Finite Q] [Finite R]

def Valid.block (a : Valid q z) (m : ℕ) : Block m where
  Γ := Total (Fin (dim m)) q
  σ := onTotal _ q
  input := Marked.input q z (copies m) a.inj a.nez a.cent a.comm (dim_ge m) (copies_ge m)
  linear := mat q
  inj := mat_injective q

def Link.advance {m : ℕ} (l : Link q z y (extra m)) (a : Valid q z) :
    F4 (a.block m).H ≃*
      Graph.H (copies (m+1)) (onTotal (Fin (dim (m+1))) (nextQ y (Fin (dim m)))) := by
  let d := (a.block m).input
  let q' := nextQ y (Fin (dim m))
  have hj' : Function.Injective (extended q' (extra m)).j := by
    intro x x' he
    exact Prod.ext (jQ_inj y _ (congrArg Prod.fst he)) (congrArg (@Prod.snd (Qnext y (Fin (dim m))) (E (extra m))) he)
  let p : Pair (Model.datum d.data Model.expV) (extended q' (extra m)) := by
    apply pairOfRange (Model.mark_injective d.data) hj' (l.middleIso a (dim_ge m))
    intro x
    have hh := l.marked_criterion a (dim_ge m) (copies m) x
    refine hh.trans ?_
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨(r,(l.middleIso a (dim_ge m) x).2),Prod.ext hr rfl⟩
    · rintro ⟨r,hr⟩
      exact ⟨r.1,congrArg Prod.fst hr⟩
  exact Extend.step q' d p
end Tower.Aux
end

-- NormalizedY
/-! # Normalized pairs on the auxiliary groups -/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup

variable {Y H M : Type} [Group Y] [CommGroup H] [Group M] {y : Datum Y H}

/-- The first factor maps trivially to Y after applying the automorphism. -/
def PreservesFirst (M Y : Type) [Group M] [Group Y] : Prop :=
  ∀ (η : MulAut (M × Y)) (m : M), (η (m,1)).2 = 1

theorem commutative_first {A : Type} [CommGroup A] (hy : Good y) : PreservesFirst A Y := by
  intro η m
  have hc : (m,(1 : Y)) ∈ center (A × Y) := by
    rw [mem_center_iff]
    intro x
    exact Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm)
  have h : η (m,1) ∈ center (A × Y) := (centerCongr η ⟨_,hc⟩).property
  have hs : (η (m,1)).2 ∈ center Y :=
    mem_center_iff.mpr fun x => congrArg Prod.snd (mem_center_iff.mp h (1,x))
  rw [hy.cent] at hs
  exact hs

/-- An automorphism preserving the first factor descends to the second. -/
theorem second_equiv (hp : PreservesFirst M Y) (η : MulAut (M × Y)) :
    ∃ τ : MulAut Y, ∀ m, (η m).2 = τ m.2 := by
  let q (e : MulAut (M × Y)) : Y →* Y :=
    (MonoidHom.snd _ _).comp (e.toMonoidHom.comp (MonoidHom.inr _ _))
  have h (e : MulAut (M × Y)) (x : M × Y) : (e x).2 = q e x.2 := by
    have hprod : (x.1,(1 : Y)) * (1,x.2) = x := by simp
    calc
      _ = (e ((x.1,1) * (1,x.2))).2 := congrArg (fun z => (e z).2) hprod.symm
      _ = _ := by rw [map_mul, Prod.snd_mul, hp e, one_mul]; rfl
  have hinv (e : MulAut (M × Y)) (a : Y) : q e.symm (q e a) = a := by
    change q e.symm (e (1,a)).2 = _
    rw [← h, MulEquiv.symm_apply_apply]
  have bij : Function.Bijective (q η) :=
    ⟨(show Function.LeftInverse (q η.symm) (q η) from hinv η).injective,
     fun a => ⟨q η.symm a, hinv η.symm a⟩⟩
  exact ⟨MulEquiv.ofBijective (q η) bij, h η⟩

/-- The square condition on H forces an inner automorphism of Y and
determines the H-coordinate of the coefficient map. -/
theorem second_inner (hy : Good y) (hp : PreservesFirst M Y)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H)) (j : Coef H → M)
    (hsq : ∀ c, (η (j c, y.j c.2)).2 = y.j (φ c).2) :
    ∃ a : Y, (∀ m, (η m).2 = a * m.2 * a⁻¹) ∧ (∀ c, (φ c).2 = y.ρ a c.2) := by
  obtain ⟨τ,hτ⟩ := second_equiv hp η
  have h (c : Coef H) : τ (y.j c.2) = y.j (φ c).2 := by
    have he := hsq c
    rw [hτ] at he
    exact he
  have stable (x : Y) : τ x ∈ y.j.range ↔ x ∈ y.j.range := by
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨c,hc⟩ := φ.surjective (1,b)
      refine ⟨c.2,τ.injective ?_⟩
      rw [h,hc]
      exact hb
    · rintro ⟨b,rfl⟩
      exact ⟨(φ (1,b)).2,(h (1,b)).symm⟩
  obtain ⟨a,ha⟩ := hy.inner τ stable
  refine ⟨a,fun m => by rw [hτ,ha,MulAut.conj_apply], ?_⟩
  intro c
  apply hy.inj
  rw [← h, ha, MulAut.conj_apply, y.equiv]

private theorem transvection_on_t (a b : C₂) :
    rho a (rho b t) = (bit, b*a) := by
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> decide

private theorem transvection_comm (a b : C₂) :
    rho a (rho b t) = rho b (rho a t) := by
  rw [transvection_on_t, transvection_on_t, mul_comm]

private theorem transvection_moves (s : S) (h : s ≠ rho bit s) :
    ∃ ε : C₂, s = rho ε t := by
  rcases s with ⟨a,b⟩
  rcases cases₂ a with rfl|rfl
  · exact False.elim (h (by rcases cases₂ b with rfl|rfl <;> decide))
  · exact ⟨b,by rcases cases₂ b with rfl|rfl <;> decide⟩

private theorem span_plane (s : S) : s = 1 ∨ s = t ∨ s = rho bit t ∨ s = t * rho bit t := by
  rcases s with ⟨a,b⟩
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> decide

/-- Restrict an intertwiner to the plane. The vector t is moved by the
nonidentity transvection. Its image must be one of t and t f. This
identifies both the action character and the linear map of the plane. -/
theorem plane_intertwine (y : Datum Y H) (χ : M →* C₂) (hχ : ∃ k, χ k = bit)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H))
    (he : ∀ m c, φ (combine y M χ m c) = combine y M χ (η m) (φ c))
    (h0 : (φ (t,1)).2 = 1) :
    ∃ ε : C₂, (∀ m, χ (η m).1 = χ m.1) ∧ (∀ s, φ (s,1) = (rho ε s,1)) := by
  obtain ⟨k,hk⟩ := hχ
  let s := (φ (t,1)).1
  have hs : φ (t,1) = (s,1) := Prod.ext rfl h0
  have ht (m : M × Y) : φ (rho (χ m.1) t,1) = (rho (χ (η m).1) s,1) := by
    have h := he m (t,1)
    rw [hs] at h
    change φ (rho (χ m.1) t, y.ρ m.2 1) =
      (rho (χ (η m).1) s, y.ρ (η m).2 1) at h
    rwa [map_one, map_one] at h
  have hf (m : M × Y) : rho (χ (η m).1) s = s ↔ rho (χ m.1) t = t := by
    constructor
    · intro h
      have hu := ht m
      rw [h, ← hs] at hu
      exact congrArg Prod.fst (φ.injective hu)
    · intro h
      have hu := ht m
      rw [h,hs] at hu
      exact congrArg Prod.fst hu.symm
  have hbt : rho bit t ≠ t := by decide
  have hbs : rho bit s ≠ s := by
    intro h
    have hf' := hf (k,1)
    change _ ↔ rho (χ k) t = t at hf'
    rw [hk] at hf'
    apply hbt
    apply hf'.mp
    rcases cases₂ (χ (η (k,1)).1) with heq | heq
    · rw [heq,map_one,MulAut.one_apply]
    · rw [heq,h]
  have hchar (m : M × Y) : χ (η m).1 = χ m.1 := by
    have hh := hf m
    rcases cases₂ (χ (η m).1) with h1|h1 <;> rcases cases₂ (χ m.1) with h2|h2 <;>
      rw [h1,h2] at hh ⊢
    · exact False.elim (hbt (hh.mp (by rw [map_one,MulAut.one_apply])))
    · exact False.elim (hbs (hh.mpr (by rw [map_one,MulAut.one_apply])))
  obtain ⟨ε,hε⟩ := transvection_moves s (Ne.symm hbs)
  rw [hε] at hs
  have htf := ht (k,1)
  rw [hchar] at htf
  change φ (rho (χ k) t,1) = (rho (χ k) s,1) at htf
  rw [hk,hε,transvection_comm] at htf
  refine ⟨ε,hchar,?_⟩
  intro u
  rcases span_plane u with rfl|rfl|rfl|rfl
  · rw [map_one]
    exact map_one φ
  · exact hs
  · exact htf
  · have hprod : (t * rho bit t,(1 : H)) = (t,1) * (rho bit t,1) := by simp
    rw [hprod, map_mul, hs, htf, map_mul]
    exact Prod.ext rfl (one_mul _)

/-- There are two possible components H → C₂. Each one is Y-invariant. -/
theorem no_plane_component (hy : Good y) (χ : M →* C₂)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H))
    (he : ∀ m c, φ (combine y M χ m c) = combine y M χ (η m) (φ c))
    (hchar : ∀ m, χ (η m).1 = χ m.1) :
    ∀ h, (φ (1,h)).1 = 1 := by
  have hinv (m : Y) (h : H) : (φ (1, y.ρ m h)).1 = (φ (1,h)).1 := by
    have h' := congrArg Prod.fst (he (1,m) (1,h))
    change (φ (rho (χ 1) 1,y.ρ m h)).1 = rho (χ (η (1,m)).1) (φ (1,h)).1 at h'
    rw [map_one (rho _),hchar] at h'
    change _ = rho (χ 1) (φ (1,h)).1 at h'
    rwa [map_one,map_one,MulAut.one_apply] at h'
  intro h
  let β : H →* S := (MonoidHom.fst _ _).comp (φ.toMonoidHom.comp (MonoidHom.inr _ _))
  have hz (π : S →* C₂) : π ((φ (1,h)).1) = 1 := by
    have hu := hy.coinv (π.comp β) (fun m b => congrArg π (hinv m b))
    exact DFunLike.congr_fun hu h
  exact Prod.ext (hz (MonoidHom.fst _ _)) (hz (MonoidHom.snd _ _))

/-- Common calculation for the two middle groups C₂ × Y and X × Y.
Only the first coordinate of the attaching map differs. -/
theorem normalized_common (hy : Good y) (hp : PreservesFirst M Y)
    (χ : M →* C₂) (hχ : ∃ k, χ k = bit)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H)) (j : Coef H → M)
    (hsq : ∀ c, (η (j c, y.j c.2)).2 = y.j (φ c).2)
    (he : ∀ m c, φ (combine y M χ m c) = combine y M χ (η m) (φ c)) :
    ∃ (ε : C₂) (a : Y), (∀ m, χ (η m).1 = χ m.1) ∧
      (∀ m, (η m).2 = a * m.2 * a⁻¹) ∧
      (∀ c, φ c = (rho ε c.1, y.ρ a c.2)) := by
  obtain ⟨a,hτ,hφ⟩ := second_inner hy hp η φ j hsq
  have h0 : (φ (t,1)).2 = 1 := (hφ (t,1)).trans (map_one _)
  obtain ⟨ε,hχ',hρ⟩ := plane_intertwine y χ hχ η φ he h0
  have hν := no_plane_component hy χ η φ he hχ'
  refine ⟨ε,a,hχ',hτ,?_⟩
  intro c
  apply Prod.ext
  · have hprod : (c.1, (1 : H)) * (1,c.2) = c := by simp
    have h := congrArg (fun q => (φ q).1) hprod
    rw [map_mul, Prod.fst_mul, hρ, hν, mul_one] at h
    exact h.symm
  · exact hφ c

/-- Every normalized pair of the first auxiliary datum is induced by
conjugation by an element of its middle group. -/
theorem normalizedY (hy : Good y) (p : Pair (dY y) (dY y)) :
    ∃ m : C₂ × Y, p.η = MulAut.conj m ∧ p.f = (dY y).ρ m := by
  obtain ⟨ε,a,hχ,hτ,hφ⟩ :=
    normalized_common hy (commutative_first hy) (MonoidHom.id C₂) ⟨bit,rfl⟩
      p.η p.f (fun _ => 1) (fun c => congrArg Prod.snd (p.square c)) p.intertwine
  refine ⟨(ε,a),?_,MulEquiv.ext hφ⟩
  apply MulEquiv.ext
  intro m
  rw [MulAut.conj_apply]
  apply Prod.ext
  · change (p.η m).1 = ε * m.1 * ε⁻¹
    rw [mul_comm ε, mul_inv_cancel_right]
    exact hχ m
  · exact hτ m

end Tower.Aux
end

-- NextY
/-! # The centerless auxiliary pair at the next stage -/

noncomputable section
namespace Tower.Aux

open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem line_fixed (a : C₂) (c : C₂) : rho a (1,c) = (1,c) := by
  change ((1 : C₂), c * mask a.toAdd 1) = _
  simp [mask]

theorem fixed_coeff (m : C₂ × Y) (s : C₂) :
    (dY y).ρ m (lineCoeffs H s) = lineCoeffs H s := by
  change (rho m.1 (1,s), y.ρ m.2 1) = _
  rw [line_fixed, map_one]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem fixed_power (m : C₂ × Y) (v : Hnext ι) :
    baseAct ι (dY y) m (putH H ι v) = putH H ι v :=
  funext fun _ => fixed_coeff y m _

theorem line_tensor (g : G₂ ι) (v : Hnext ι) :
    tensor (dY y).exp g (putH H ι v) = putH H ι (tensor binary_exp g v) :=
  (tensor_natural binary_exp (dY y).exp (lineCoeffs H) g v).symm

omit [DecidableEq ι] in
theorem line_contract (w : Vec ι) (v : Hnext ι) :
    (dY y).j (dot w (putH H ι v)) = 1 := by
  have h : dot w (putH H ι v) = lineCoeffs H (dot w v) :=
    (dot_natural (lineCoeffs H) w v).symm
  rw [h]
  exact Prod.ext rfl (map_one y.j)

/-- Conjugation on the indicated line is the binary matrix action. -/
theorem jY_conjugate (x : Ynext y ι) (v : Hnext ι) :
    jY y ι (tensor binary_exp (kappa (dY y) x) v) = x * jY y ι v * x⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  change vec (dY y) (putH H ι (tensor binary_exp x.right.right v)) * x =
    x * vec (dY y) (putH H ι v)
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · rw [mul_vec, mul_vec, vec_left, vec_left, vec_right, right_inl, left_inl, left_inl,
        one_right, map_one, map_one, MulAut.one_apply, MulAut.one_apply,
        line_tensor y, fixed_power y, mul_comm]
    · rw [mul_mid, mul_mid, vec_left, vec_left, vec_right, left_inl, right_inl, right_inl,
        one_left, toAdd_one, dot_zero, line_tensor y, line_contract y, map_one]
      simp
  · rw [mul_right, mul_right, vec_right, vec_right, mul_one, one_mul]

/-- The successor datum of the auxiliary centerless group. -/
def nextY (ι : Type) [Fintype ι] [DecidableEq ι] : Datum (Ynext y ι) (Hnext ι) where
  exp v := funext fun i => binary_exp (v i)
  ρ := (tensor binary_exp).comp (kappa (dY y))
  j := jY y ι
  equiv := jY_conjugate y
  trivial v := by
    change tensor binary_exp (1 : G₂ ι) = 1
    exact map_one _

theorem jY_inj (ι : Type) [Fintype ι] [DecidableEq ι] : Function.Injective (jY y ι) :=
  (vec_injective (dY y)).comp (putH_inj H ι)

/-- The line of the plane is fixed by the middle group and by the row
translations, so preservation of its tensor power gives the matrix criterion. -/
theorem kappa_Y (a : MulAut (Ynext y ι))
    (ha : ∀ x, a x ∈ (jY y ι).range ↔ x ∈ (jY y ι).range) :
    ∃ k : G₂ ι, ∀ x, kappa (dY y) (a x) = k * kappa (dY y) x * k⁻¹ := by
  let i := (jY y ι).comp binaryCoords.toMonoidHom
  have hi : Function.Injective i := (jY_inj y ι).comp binaryCoords.injective
  have hr : i.range = (jY y ι).range := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨binaryCoords v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨binaryCoords.symm v,rfl⟩
  apply Normalize.kappa_of_vec (dY y) a i hi
  · intro x v
    change jY y ι (binaryCoords (ofAdd (act (kappa (dY y) x) v))) =
      x * jY y ι (binaryCoords (ofAdd v)) * x⁻¹
    rw [← jY_conjugate]
    exact congrArg (jY y ι) (tensor_binary (kappa (dY y) x) (ofAdd v))
  · rw [hr]
    exact ha

/-- A normalized pair induced by a middle element lifts to conjugation
by exactly that middle element in the entire semidirect product. -/
theorem middle_conj {M C : Type} [Group M] [CommGroup C] (d : Datum M C) (p : Pair d d)
    (m : M) (he : p.η = MulAut.conj m) (hf : p.f = d.ρ m) :
    p.total ι = MulAut.conj (mid d m) := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.conj_apply, eq_mul_inv_iff_mul_eq]
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · rw [mul_vec, mul_vec, mid_left, mid_right, left_inr, right_inr, one_right,
        map_one, map_one, map_one, MulAut.one_apply, mul_one, one_mul]
      funext i
      rw [Pair.total_vec_coord, hf, baseAct_apply]
    · rw [mul_mid, mul_mid, mid_left, mid_right, left_inr, right_inr, one_left, toAdd_one,
        map_one, dot_zero, dot_one, map_one, one_mul, one_mul,
        Pair.total_mid_coord, he, MulAut.conj_apply, inv_mul_cancel_right]
  · rw [mul_right, mul_right, mid_right, one_mul, mul_one, Pair.total_right]

variable {y} (hy : Good y) (hd : 4 ≤ Fintype.card ι)

include hy hd in
theorem center_Y : center (Ynext y ι) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  obtain ⟨hm,hc,ha⟩ := (Construction.center_iff (dY y) hd g).mp hg
  have hs : g.left.right.2 ∈ center Y :=
    mem_center_iff.mpr fun x => congrArg Prod.snd (mem_center_iff.mp hc (1,x))
  rw [hy.cent] at hs
  have hp : g.left.right.1 = 1 := by
    have ht : rho g.left.right.1 t = t :=
      congrArg Prod.fst (DFunLike.congr_fun ha (t,1))
    rcases cases₂ g.left.right.1 with h|h
    · exact h
    · rw [h] at ht
      exact (show rho bit t ≠ t by decide) ht |>.elim
  have e : g.left.right = 1 := Prod.ext hp hs
  exact hm.trans ((congrArg (mid (dY y)) e).trans (map_one _))

include hd in
theorem coinv_Y (u : Hnext ι →* C₂)
    (hu : ∀ m v, u ((nextY y ι).ρ m v) = u v) : u = 1 := by
  apply MonoidHom.ext
  exact tensor_coinvariant binary_exp hd u (fun k v => hu (mat (dY y) k) v)

include hy in
theorem kills_mark (u : Y →* C₂) (h : H) : u (y.j h) = 1 := by
  have hi (m : Y) (x : H) : (u.comp y.j) (y.ρ m x) = (u.comp y.j) x := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, y.equiv, map_mul, map_mul,
      map_inv, mul_comm (u m), mul_inv_cancel_right]
  exact DFunLike.congr_fun (hy.coinv (u.comp y.j) hi) h

include hy hd in
/-- Every automorphism preserving the successor mark is inner. -/
theorem inner_Y [Finite Y] [Finite H] (a : MulAut (Ynext y ι))
    (ha : ∀ x, a x ∈ (jY y ι).range ↔ x ∈ (jY y ι).range) :
    ∃ g, a = MulAut.conj g := by
  obtain ⟨u,hu,_⟩ := Normalize.normalization (dY y) hd a (kappa_Y y a ha)
  obtain ⟨m,he,hf⟩ := normalizedY hy u.p
  refine ⟨u.conjugator * mid (dY y) m, ?_⟩
  rw [hu, Normalize.NormalForm.realize, middle_conj (dY y) u.p m he hf, map_mul]

include hy hd in
/-- The entire auxiliary hypothesis reproduces itself. -/
theorem good_nextY [Finite Y] [Finite H] : Good (nextY y ι) where
  inj := jY_inj y ι
  cent := center_Y hy hd
  coinv := coinv_Y hd
  inner := inner_Y hy hd

/-- Extend a character by prescribing its value on the extra involution. -/
def extendY (c : C₂) (u : Y →* C₂) : C₂ × Y →* C₂ where
  toFun p := mask p.1.toAdd c * u p.2
  map_one' := by
    change mask 0 c * u 1 = 1
    simp [mask]
  map_mul' p q := by
    rw [Prod.fst_mul, Prod.snd_mul, toAdd_mul, mask_add binary_exp, map_mul]
    ac_rfl

theorem extendY_left (c : C₂) (u : Y →* C₂) : extendY c u (bit,1) = c := by
  change mask 1 c * u 1 = c
  simp [mask]

theorem extendY_right (c : C₂) (u : Y →* C₂) (a : Y) : extendY c u (1,a) = u a := by
  change mask 0 c * u a = u a
  simp [mask]

def annY (hy : Good y) : annihilator (dY y) C₂ ≃* C₂ × (Y →* C₂) where
  toFun μ := (μ.val (bit,1), μ.val.comp (MonoidHom.inr _ _))
  invFun p := ⟨extendY p.1 p.2, fun c =>
    (extendY_right p.1 p.2 (y.j c.2)).trans (kills_mark hy p.2 c.2)⟩
  left_inv μ := by
    apply Subtype.ext
    apply MonoidHom.ext
    rintro ⟨a,m⟩
    change extendY (μ.val (bit,1)) (μ.val.comp (MonoidHom.inr _ _)) (a,m) = μ.val (a,m)
    rcases cases₂ a with rfl|rfl
    · rw [extendY_right]
      rfl
    · change mask 1 (μ.val (bit,1)) * μ.val (1,m) = μ.val (bit,m)
      simp [mask, ← map_mul]
  right_inv p := Prod.ext (extendY_left p.1 p.2)
    (MonoidHom.ext (fun a => extendY_right p.1 p.2 a))
  map_mul' _ _ := Prod.ext rfl (MonoidHom.ext fun _ => rfl)

/-- One independent binary character is added at each step. -/
def nextY_characters (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    (Ynext y ι →* C₂) ≃* C₂ × (Y →* C₂) :=
  (Construction.characters (dY y) hd C₂).trans (annY hy)

theorem nextY_characters_apply (hy : Good y) (hd : 4 ≤ Fintype.card ι)
    (u : Ynext y ι →* C₂) :
    nextY_characters hy hd u =
      (u (mid (dY y) (bit,1)), (u.comp (mid (dY y))).comp (MonoidHom.inr _ _)) :=
  rfl

theorem nextY_card_chars (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    Nat.card (Ynext y ι →* C₂) = 2 * Nat.card (Y →* C₂) := by
  rw [Nat.card_congr (nextY_characters hy hd).toEquiv, Nat.card_prod]
  have card : Nat.card C₂ = 2 := (Nat.card_congr (Multiplicative.toAdd (α := F))).trans (Nat.card_zmod 2)
  rw [card]

/-- Put the new coordinate before the previous list of character values. -/
def prepend_bit (n : ℕ) : C₂ × (Fin n → C₂) ≃* (Fin (n+1) → C₂) where
  toFun x := Fin.cons x.1 x.2
  invFun v := (v 0, fun j => v j.succ)
  left_inv x := by simp
  right_inv v := by
    funext j
    cases j using Fin.cases <;> simp
  map_mul' x y := by
    funext j
    cases j using Fin.cases <;> simp

/-- A chosen coordinate system of rank n on the previous character group
therefore gives one of rank n+1 on the new character group. -/
def nextY_rank {n : ℕ} (hy : Good y) (hd : 4 ≤ Fintype.card ι)
    (e : (Y →* C₂) ≃* (Fin n → C₂)) :
    (Ynext y ι →* C₂) ≃* (Fin (n+1) → C₂) :=
  ((nextY_characters hy hd).trans (MulEquiv.prodCongr (MulEquiv.refl _) e)).trans
    (prepend_bit n)

end Tower.Aux
end

-- QSystem
/-! # The normalized automorphism group for Q⁺ -/
noncomputable section
namespace Tower.Aux

open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct Equipped

abbrev Extra (Y : Type) [Group Y] := C₂ × (Y →* C₂)
abbrev N (Y : Type) [Group Y] := XGroup × (C₂ × Y) × Extra Y

variable {Y H : Type} [Group Y] [CommGroup H]

theorem recurring_zpow (a : XGroup) (δ c : C₂) :
    (XGroup.recurringEquiv (a,δ)).val (zpow c) = zpow c := by
  rcases cases₂ c with rfl|rfl
  · rw [map_one,map_one]
  · exact (XGroup.recurring_action_D a δ).1

private theorem q_character_inner (μ : Y →* C₂) (u v : Y) :
    μ (u * v * u⁻¹) = μ v := by
  rw [map_mul,map_mul,map_inv,mul_comm (μ u),mul_inv_cancel_right]

/-- Action of a normalized parameter on the middle group X × Y. -/
def qMap (n : N Y) : XGroup × Y →* XGroup × Y where
  toFun x := ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 * zpow (n.2.2.2 x.2),
    n.2.1.2 * x.2 * n.2.1.2⁻¹)
  map_one' := by
    refine Prod.ext ?_ (show n.2.1.2 * 1 * n.2.1.2⁻¹ = 1 by simp)
    change (XGroup.recurringEquiv _).val 1 * zpow (n.2.2.2 1) = 1
    simp
  map_mul' x y := by
    refine Prod.ext ?_ (map_mul (MulAut.conj n.2.1.2) x.2 y.2)
    change (XGroup.recurringEquiv (n.1,n.2.2.1)).val (x.1 * y.1) *
      zpow (n.2.2.2 (x.2 * y.2)) = (_ * _) * (_ * _)
    rw [map_mul,map_mul,map_mul,mul_assoc,← mul_assoc _ (zpow (n.2.2.2 x.2)),
      mem_center_iff.mp (zpow_cent (n.2.2.2 x.2)),mul_assoc,mul_assoc]

theorem qMap_one (x : XGroup × Y) : qMap 1 x = x := by
  apply Prod.ext
  · change (XGroup.recurringEquiv 1).val x.1 * zpow 1 = x.1
    rw [map_one,map_one,mul_one]
    rfl
  · change 1 * x.2 * (1:Y)⁻¹ = x.2
    simp

theorem qMap_mul (m n : N Y) (x : XGroup × Y) :
    qMap (m*n) x = qMap m (qMap n x) := by
  apply Prod.ext
  · change (XGroup.recurringEquiv ((m.1,m.2.2.1) * (n.1,n.2.2.1))).val x.1 *
        zpow (m.2.2.2 x.2 * n.2.2.2 x.2) =
      (XGroup.recurringEquiv (m.1,m.2.2.1)).val
        ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 * zpow (n.2.2.2 x.2)) *
      zpow (m.2.2.2 (n.2.1.2 * x.2 * n.2.1.2⁻¹))
    rw [map_mul, Subgroup.coe_mul, MulAut.mul_apply, map_mul, map_mul,
      recurring_zpow, q_character_inner, mul_assoc,
      mem_center_iff.mp (zpow_cent (n.2.2.2 x.2))]
  · exact DFunLike.congr_fun (map_mul MulAut.conj m.2.1.2 n.2.1.2) x.2

def qEta (Y : Type) [Group Y] : N Y →* MulAut (XGroup × Y) where
  toFun n := {
    toFun := qMap n
    invFun := qMap n⁻¹
    left_inv x := by rw [← qMap_mul,inv_mul_cancel,qMap_one]
    right_inv x := by rw [← qMap_mul,mul_inv_cancel,qMap_one]
    map_mul' := map_mul (qMap n) }
  map_one' := MulEquiv.ext qMap_one
  map_mul' a b := MulEquiv.ext (qMap_mul a b)

variable (y : Datum Y H)

def qF : N Y →* MulAut (Coef H) :=
  (dY y).ρ.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))

def qJ : Coef H →* N Y :=
  MonoidHom.mk' (fun c => (1,(1,y.j c.2),1)) (fun _ _ =>
    Prod.ext (one_mul _).symm (Prod.ext (Prod.ext (one_mul _).symm (map_mul _ _ _))
      (one_mul _).symm))

theorem qEta_apply (n : N Y) (x : XGroup × Y) :
    qEta Y n x = ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 *
      zpow (n.2.2.2 x.2), n.2.1.2 * x.2 * n.2.1.2⁻¹) := rfl

theorem qF_apply (n : N Y) (c : Coef H) :
    qF y n c = (rho n.2.1.1 c.1, y.ρ n.2.1.2 c.2) := rfl

theorem qJ_apply (c : Coef H) :
    qJ y c = (1,(1,y.j c.2),1) := rfl

variable (hy : Good y)

include hy in
theorem q_character_kills (μ : Y →* C₂) (h : H) : μ (y.j h) = 1 := by
  have he : μ.comp y.j = 1 := by
    apply hy.coinv
    intro u v
    change μ (y.j (y.ρ u v)) = μ (y.j v)
    rw [y.equiv, q_character_inner]
  exact DFunLike.congr_fun he h

include hy in
theorem q_square (n : N Y) (c : Coef H) :
    qEta Y n ((dQ y).j c) = (dQ y).j (qF y n c) := by
  apply Prod.ext
  · change (XGroup.recurringEquiv (n.1,n.2.2.1)).val (zpow c.1.1) *
        zpow (n.2.2.2 (y.j c.2)) = zpow c.1.1
    rw [recurring_zpow, q_character_kills y hy, map_one, mul_one]
  · exact (y.equiv _ _).symm

theorem q_alpha (n : N Y) (x : XGroup × Y) :
    alpha (qEta Y n x).1 = alpha x.1 := by
  rw [qEta_apply, map_mul, alpha_zpow, mul_one]
  change (if Core.α _ then bit else 1 : C₂) =
    (if Core.α x.1.val then bit else 1 : C₂)
  rw [XGroup.preserve_α]

theorem q_intertwine (n : N Y) (x : XGroup × Y) (c : Coef H) :
    qF y n ((dQ y).ρ x c) = (dQ y).ρ (qEta Y n x) (qF y n c) := by
  apply Prod.ext
  · change rho n.2.1.1 (rho (alpha x.1) c.1) =
      rho (alpha (qEta Y n x).1) (rho n.2.1.1 c.1)
    rw [q_alpha, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, mul_comm]
  · change y.ρ n.2.1.2 (y.ρ x.2 c.2) =
      y.ρ (n.2.1.2 * x.2 * n.2.1.2⁻¹) (y.ρ n.2.1.2 c.2)
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

include hy in
theorem q_faithful (n : N Y) (hη : qEta Y n = 1) (hf : qF y n = 1) : n = 1 := by
  have he (x : XGroup × Y) : qEta Y n x = x := DFunLike.congr_fun hη x
  have hr : (n.1,n.2.2.1) = (1,1) := by
    apply XGroup.recurringEquiv.injective
    change XGroup.recurringEquiv _ = XGroup.recurringEquiv 1
    rw [map_one]
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    have hh := congrArg Prod.fst (he (x,1))
    change (XGroup.recurringEquiv (n.1,n.2.2.1)).val x * zpow (n.2.2.2 1) = x at hh
    rw [map_one, map_one, mul_one] at hh
    exact hh
  have hμ : n.2.2.2 = 1 := by
    apply MonoidHom.ext
    intro u
    have hh := congrArg Prod.fst (he (1,u))
    change (XGroup.recurringEquiv (n.1,n.2.2.1)).val 1 * zpow (n.2.2.2 u) = 1 at hh
    rw [map_one, one_mul] at hh
    exact zpow_inj (hh.trans (map_one zpow).symm)
  have hu : n.2.1.2 = 1 := by
    apply mem_bot.mp
    rw [← hy.cent, mem_center_iff]
    intro v
    have hh := congrArg Prod.snd (he (1,v))
    change n.2.1.2 * v * n.2.1.2⁻¹ = v at hh
    exact (mul_inv_eq_iff_eq_mul.mp hh).symm
  have hε : n.2.1.1 = 1 := by
    have ht := congrArg Prod.fst (DFunLike.congr_fun hf (t,1))
    change rho n.2.1.1 t = t at ht
    rcases cases₂ n.2.1.1 with h|h
    · exact h
    · rw [h] at ht
      exact False.elim ((show rho bit t ≠ t by decide) ht)
  exact Prod.ext (Prod.mk.inj hr).1
    (Prod.ext (Prod.ext hε hu) (Prod.ext (Prod.mk.inj hr).2 hμ))

theorem q_inner (c : Coef H) : qEta Y (qJ y c) = MulAut.conj ((dQ y).j c) := by
  apply MulEquiv.ext
  intro x
  apply Prod.ext
  · change (XGroup.recurringEquiv 1).val x.1 * zpow 1 =
      zpow c.1.1 * x.1 * (zpow c.1.1)⁻¹
    rw [map_one,map_one,mul_one,← mem_center_iff.mp (zpow_cent _),mul_inv_cancel_right]
    rfl
  · rfl

def qSystem (y : Datum Y H) (hy : Good y) : Equipped.System (dQ y) (N Y) where
  η := qEta Y
  f := qF y
  square := q_square y hy
  intertwine := q_intertwine y
  faithful := q_faithful y hy
  j := qJ y
  inner := q_inner y
  trivial c := (dY y).trivial c

@[simp] theorem qSystem_eta (n : N Y) (x : XGroup × Y) :
    (qSystem y hy).η n x = ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 *
      zpow (n.2.2.2 x.2), n.2.1.2 * x.2 * n.2.1.2⁻¹) := rfl

@[simp] theorem qSystem_f (n : N Y) (c : Coef H) :
    (qSystem y hy).f n c = (rho n.2.1.1 c.1, y.ρ n.2.1.2 c.2) := rfl

@[simp] theorem qSystem_j (c : Coef H) :
    (qSystem y hy).j c = (1,(1,y.j c.2),1) := rfl

/-- Separate the X and Extra factors. Neither acts on the coefficient
space or receives a component of the contraction, so the remaining
factor is exactly the auxiliary group Y⁺. -/
def distribute (ι : Type) [Fintype ι] [DecidableEq ι] :
    Total ι (qSystem y hy).datum ≃* XGroup × Ynext y ι × Extra Y where
  toFun x := (x.left.right.1, ⟨⟨x.left.left,x.left.right.2.1⟩,x.right⟩, x.left.right.2.2)
  invFun q := ⟨⟨q.2.1.left.left,(q.1,q.2.1.left.right,q.2.2)⟩, q.2.1.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x.left.right.1 * (1 * w.left.right.1) = x.left.right.1 * w.left.right.1
      rw [one_mul]
    · rfl
    · change x.left.right.2.2 * (1 * w.left.right.2.2) = x.left.right.2.2 * w.left.right.2.2
      rw [one_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem distribute_apply (x : Total ι (qSystem y hy).datum) :
    distribute y hy ι x =
    (x.left.right.1, ⟨⟨x.left.left,x.left.right.2.1⟩,x.right⟩, x.left.right.2.2) := rfl

theorem distribute_symm_apply (q : XGroup × Ynext y ι × Extra Y) :
    (distribute y hy ι).symm q =
      ⟨⟨q.2.1.left.left,(q.1,q.2.1.left.right,q.2.2)⟩, q.2.1.right⟩ := rfl

@[simp] theorem distribute_vec (v : ι → Coef H) :
    distribute y hy ι (vec (qSystem y hy).datum v) = (1,vec (dY y) v,1) := rfl

@[simp] theorem distribute_mid (ι : Type) [Fintype ι] [DecidableEq ι] (n : N Y) :
    distribute y hy ι (mid (qSystem y hy).datum n) = (n.1,mid (dY y) n.2.1,n.2.2) := rfl

@[simp] theorem distribute_row (w : W ι) :
    distribute y hy ι (row (qSystem y hy).datum w) = (1,row (dY y) w,1) := rfl

@[simp] theorem distribute_mat (k : G₂ ι) :
    distribute y hy ι (mat (qSystem y hy).datum k) = (1,mat (dY y) k,1) := rfl

@[simp] theorem distribute_symm_vec (v : ι → Coef H) :
    (distribute y hy ι).symm (1,vec (dY y) v,1) = vec (qSystem y hy).datum v := rfl

@[simp] theorem distribute_symm_mid (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : XGroup) (u : C₂ × Y) (e : Extra Y) :
    (distribute y hy ι).symm (a,mid (dY y) u,e) = mid (qSystem y hy).datum (a,u,e) := rfl

@[simp] theorem distribute_symm_outer (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : XGroup) (e : Extra Y) :
    (distribute y hy ι).symm (a,1,e) = mid (qSystem y hy).datum (a,1,e) := rfl

@[simp] theorem distribute_symm_row (w : W ι) :
    (distribute y hy ι).symm (1,row (dY y) w,1) = row (qSystem y hy).datum w := rfl

@[simp] theorem distribute_symm_mat (k : G₂ ι) :
    (distribute y hy ι).symm (1,mat (dY y) k,1) = mat (qSystem y hy).datum k := rfl

end Tower.Aux
end

-- QNormalized
/-! # Normalized pairs and the full stabilizer for the successor mark -/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup

variable {Y H : Type} [Group Y] [CommGroup H] {y : Datum Y H}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem first_comm (x a : Core.X) :
    Core.mul (Core.mul (Core.mul x a) (Core.inv x)) (Core.inv a) &&& 7 = 0 := by
  unfold Core.inv Core.mul Core.X at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 x a
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem second_comm (x a : Core.X) (hx : x &&& 7 = 0) :
    let r := Core.mul (Core.mul (Core.mul x a) (Core.inv x)) (Core.inv a)
    r = 0 ∨ r = 32 := by
  unfold Core.inv Core.mul Core.X at *
  revert hx
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
     Bool.true_and, Nat.reduceLT, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq6]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [eqH, andH, orH, impH, andB, xorB, notB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := Tower.Bits.row66 x a
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

private theorem X_center_step (x a : XGroup) (hx : x.val &&& 7 = 0) :
    x * a * x⁻¹ * a⁻¹ ∈ center XGroup := by
  rw [XGroup.mem_center]
  exact (second_comm x.val a.val hx).imp (fun h => XGroup.ext h) (fun h => XGroup.ext h)

/-- A surjection to a centerless group kills each successive
term of the upper central series of the domain. -/
private theorem descend (π : XGroup × Y →* Y) (hp : Function.Surjective π)
    (hc : center Y = ⊥) (x : XGroup)
    (hx : ∀ a : XGroup, π (x * a * x⁻¹ * a⁻¹, 1) = 1) : π (x,1) = 1 := by
  suffices h : π (x,1) ∈ center Y by rw [hc] at h; exact h
  apply mem_center_iff.mpr
  intro v
  obtain ⟨⟨a,b⟩, rfl⟩ := hp v
  have h : ((x,1) : XGroup × Y) * (a,b) * (x,1)⁻¹ * (a,b)⁻¹ =
      (x*a*x⁻¹*a⁻¹,1) := Prod.ext rfl (by simp)
  have he := hx a
  rw [← h, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul] at he
  exact he.symm

theorem X_factor (hy : Good y) (η : MulAut (XGroup × Y)) (x : XGroup) : (η (x,1)).2 = 1 := by
  let π := (MonoidHom.snd XGroup Y).comp η.toMonoidHom
  have hs : Function.Surjective π := fun v => ⟨η.symm (1,v),congrArg Prod.snd (η.apply_symm_apply (1,v))⟩
  apply descend π hs hy.cent
  intro a
  apply descend π hs hy.cent
  intro b
  apply descend π hs hy.cent
  intro c
  have h := X_center_step (x*a*x⁻¹*a⁻¹) b (first_comm x.val a.val)
  rw [← mem_center_iff.mp h c, mul_inv_cancel_right, mul_inv_cancel]
  exact map_one π

/-- The automorphism induced on X by restriction. -/
def firstEquiv (hy : Good y) (η : MulAut (XGroup × Y)) : MulAut XGroup where
  toFun x := (η (x,1)).1
  invFun x := (η.symm (x,1)).1
  left_inv x := by
    change (η.symm ((η (x,1)).1,1)).1 = x
    have he : ((η (x,1)).1, (1:Y)) = η (x,1) := Prod.ext rfl (X_factor hy η x).symm
    rw [he, MulEquiv.symm_apply_apply]
  right_inv x := by
    change (η ((η.symm (x,1)).1,1)).1 = x
    have he : ((η.symm (x,1)).1, (1:Y)) = η.symm (x,1) :=
      Prod.ext rfl (X_factor hy η.symm x).symm
    rw [he, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    rw [← Prod.fst_mul, ← map_mul]
    simp

theorem cross_to_center (hy : Good y) (η : MulAut (XGroup × Y)) (v : Y) :
    (η (1,v)).1 ∈ center XGroup := by
  apply mem_center_iff.mpr
  intro x
  obtain ⟨a,rfl⟩ := (firstEquiv hy η).surjective x
  have h : ((a,1) : XGroup × Y) * (1,v) = (1,v) * (a,1) := by simp
  exact congrArg Prod.fst (show η (a,1)*η (1,v) = η (1,v)*η (a,1) by rw [← map_mul,← map_mul,h])

/-- The component from Y to X is the power of z specified by a character. -/
theorem cross_char (hy : Good y) (η : MulAut (XGroup × Y)) :
    ∃ μ : Y →* C₂, ∀ v, (η (1,v)).1 = zpow (μ v) := by
  have h (v : Y) : ∃ c : C₂, (η (1,v)).1 = zpow c := by
    rcases (XGroup.mem_center _).mp (cross_to_center hy η v) with he|he
    · exact ⟨1,he⟩
    · exact ⟨bit,he⟩
  let μ (v : Y) := (h v).choose
  have hp (v : Y) : (η (1,v)).1 = zpow (μ v) := (h v).choose_spec
  have hm (a b : Y) : μ (a*b) = μ a * μ b := by
    apply zpow_inj
    rw [map_mul, ← hp, ← hp, ← hp, ← Prod.fst_mul, ← map_mul]
    simp
  exact ⟨MonoidHom.mk' μ hm,hp⟩

theorem first_decomposition (hy : Good y) (η : MulAut (XGroup × Y))
    (hp : ∀ x : XGroup, (η (x,1)).1 ∈ XGroup.D ↔ x ∈ XGroup.D) :
    ∃ (a : XGroup) (δ : C₂) (μ : Y →* C₂), ∀ m,
      (η m).1 = (XGroup.recurringEquiv (a,δ)).val m.1 * zpow (μ m.2) := by
  let τ : autStab XGroup.D := ⟨firstEquiv hy η, hp⟩
  obtain ⟨⟨a,δ⟩,ha⟩ := XGroup.recurringEquiv.surjective τ
  obtain ⟨μ,hμ⟩ := cross_char hy η
  refine ⟨a,δ,μ,?_⟩
  rintro ⟨x,v⟩
  change (η (x,v)).1 = (XGroup.recurringEquiv (a,δ)).val x * zpow (μ v)
  rw [ha, ← hμ]
  change _ = (η (x,1)).1 * (η (1,v)).1
  rw [← Prod.fst_mul, ← map_mul]
  simp

section Normalized

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)

private theorem q_pair_ext {p q : Pair (dQ y) (dQ y)}
    (hη : p.η = q.η) (hf : p.f = q.f) : p = q := by
  cases p
  cases q
  simp_all

/-- All normalized pairs on the middle group and the coefficient group
are obtained from the explicit parameter system. -/
theorem q_normalized (hy : Good y) (p : Pair (dQ y) (dQ y))
    (hp : ∀ x : XGroup, (p.η (x,1)).1 ∈ XGroup.D ↔ x ∈ XGroup.D) :
    ∃ n : N Y, p = (qSystem y hy).pair n := by
  obtain ⟨a,δ,μ,ha⟩ := first_decomposition hy p.η hp
  obtain ⟨ε,u,_,hu,hφ⟩ :=
    normalized_common hy (X_factor hy) alpha ⟨⟨1⟩,rfl⟩
      p.η p.f (fun c => zpow c.1.1) (fun c => congrArg Prod.snd (p.square c)) p.intertwine
  refine ⟨(a,(ε,u),(δ,μ)), q_pair_ext y ?_ ?_⟩
  · apply MulEquiv.ext
    intro m
    exact Prod.ext (ha m) (hu m)
  · exact MulEquiv.ext hφ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restricting the designated subgroup to the old copy of X gives D. -/
theorem q_mid_mem (x : XGroup) :
    mid (dQ y) (x,1) ∈ (jQ y ι).range ↔ x ∈ XGroup.D := by
  rw [← markD_range]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c.1, congrArg (fun g => g.left.right.1) hc⟩
  · rintro ⟨s,rfl⟩
    refine ⟨(s,1), ?_⟩
    exact SemidirectProduct.ext (SemidirectProduct.ext (map_one (putH H ι)) rfl) rfl

/-- It suffices to know that the induced map on Q preserves the whole
designated subgroup. -/
theorem q_normalized_stable (hy : Good y) (p : Pair (dQ y) (dQ y))
    (hp : ∀ x, p.total ι x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ n : N Y, p = (qSystem y hy).pair n := by
  apply q_normalized y hy p
  intro x
  have he : p.total ι (mid (dQ y) (x,1)) = mid (dQ y) ((p.η (x,1)).1,1) := by
    have h : p.η (x,1) = ((p.η (x,1)).1,1) := Prod.ext rfl (X_factor hy p.η x)
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ h) rfl
    exact funext (fun _ => map_one p.f)
  have hh := hp (mid (dQ y) (x,1))
  rwa [he,q_mid_mem,q_mid_mem] at hh

open SemidirectProduct Normalize

theorem q_mem_conj (g x : Qnext y ι) :
    g * x * g⁻¹ ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨actionQ y g⁻¹ r, ?_⟩
    rw [actionQ_spec,h]
    group
  · rintro ⟨r,rfl⟩
    exact ⟨actionQ y g r, actionQ_spec y g r⟩

/-- A normal form preserving the designated subgroup belongs to the image
of the full parameter group. The conjugating factor is unrestricted. -/
theorem q_realize_form (hy : Good y) (u : NormalForm ι (dQ y))
    (hu : ∀ x, u.realize x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ m : Total ι (qSystem y hy).datum, (qSystem y hy).realize ι m = u.realize := by
  have hp (x) : u.p.total ι x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range := by
    have h := hu x
    rwa [NormalForm.realize,MulAut.mul_apply,MulAut.conj_apply,q_mem_conj] at h
  obtain ⟨n,hn⟩ := q_normalized_stable y hy u.p hp
  refine ⟨⟨⟨u.v,n⟩,⟨u.w,u.k⟩⟩,?_⟩
  rw [Equipped.System.normalized_form, NormalForm.realize, hn]
  have hc : u.conjugator = vec (dQ y) u.v * inr (⟨u.w,u.k⟩ : Parabolic ι) := by
    rw [NormalForm.conjugator, mul_assoc]
    congr 1
    change inr (inl u.w) * inr (inr u.k) = inr _
    rw [← map_mul,mk_eq_inl_mul_inr]
  rw [hc]
  rfl

/-- After the matrix quotient has been identified, the normalization
theorem and the calculation of Q's normalized pairs give surjectivity. -/
theorem q_realize_surj [Finite Y] [Finite H] (hy : Good y)
    (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ m : Total ι (qSystem y hy).datum, (qSystem y hy).realize ι m = a := by
  obtain ⟨u,hu,_⟩ := normalization (dQ y) hd a (nextQ_hk y hd a ha)
  rw [hu] at ha ⊢
  exact q_realize_form y hy u ha

/-- The parameter in the preceding theorem is unique. -/
theorem q_realize_unique [Finite Y] [Finite H] (hy : Good y)
    (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃! m : Total ι (qSystem y hy).datum, (qSystem y hy).realize ι m = a := by
  obtain ⟨m,hm⟩ := q_realize_surj y hy hd a ha
  exact ⟨m,hm,fun _ h => (qSystem y hy).realize_injective hd (h.trans hm.symm)⟩

end Normalized
end Tower.Aux
end

-- QShear
/-! # Identifying the central shears of the auxiliary group Q⁺ -/
noncomputable section
namespace Tower.Aux
open scoped IsMulCommutative
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct Equipped

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section System
variable {M C L : Type} [Group M] [CommGroup C] [Group L]
    {d : Datum M C}

/-- The displacement is a homomorphism when its values are central. -/
def centralDelta {G : Type} [Group G] (φ : MulAut G)
    (h : ∀ g, φ g * g⁻¹ ∈ center G) : G →* center G :=
  MonoidHom.mk' (fun g => ⟨φ g * g⁻¹, h g⟩) fun x y => by
    apply Subtype.ext
    change φ (x*y) * (x*y)⁻¹ = φ x * x⁻¹ * (φ y * y⁻¹)
    rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (φ y), mul_assoc (φ x) x⁻¹,
      mem_center_iff.mp (h y) x⁻¹]

theorem central_fixes_mat (hd : 4 ≤ Fintype.card ι) (φ : MulAut (Total ι d))
    (h : ∀ g, φ g * g⁻¹ ∈ center (Total ι d)) (k : G₂ ι) :
    φ (mat d k) = mat d k := by
  have e := perfect hd ((centralDelta φ h).comp (mat d)) k
  exact mul_inv_eq_one.mp (congrArg Subtype.val e)

theorem central_fixes_vec (hd : 4 ≤ Fintype.card ι) (φ : MulAut (Total ι d))
    (h : ∀ g, φ g * g⁻¹ ∈ center (Total ι d)) (v : ι → C) :
    φ (vec d v) = vec d v := by
  have e := kills_vec d hd (centralDelta φ h) (perfect hd ((centralDelta φ h).comp (mat d))) v
  exact mul_inv_eq_one.mp (congrArg Subtype.val e)

variable (E : System d L)

/-- Fixing the linear group forces the two conjugating coordinates to vanish. -/
theorem shear_coordinates (hd : 4 ≤ Fintype.card ι) (x : Total ι E.datum)
    (h : ∀ g, E.realize ι x g * g⁻¹ ∈ center (Total ι d)) :
    x.left.left = 1 ∧ x.right = 1 := by
  let b : Total ι d := vec d x.left.left * inr x.right
  have hb (k : G₂ ι) : mat d k * b = b * mat d k := by
    have he := central_fixes_mat hd _ h k
    rw [E.normalized_form] at he
    change MulAut.conj b (E.lift ι x.left.right (inr (inr k))) = mat d k at he
    rw [E.lift_inr] at he
    change b * mat d k * b⁻¹ = mat d k at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have h₁ := centralizer_mat d hd b hb
  have hl : b.left = inl x.left.left := by simp [b]
  have hr : b.right = x.right := by simp [b]
  rw [hl,right_inl,map_one] at h₁
  constructor
  · have hl' := congrArg SemidirectProduct.left hl
    rw [h₁,one_left,one_left,left_inl] at hl'
    exact hl'.symm
  · rw [← hr,h₁,one_right]

theorem at_middle (x : Total ι E.datum) (hv : x.left.left = 1) (hr : x.right = 1) :
    E.realize ι x = (E.pair x.left.right).total ι := by
  rw [E.normalized_form,hv,hr,map_one,map_one,one_mul,map_one,one_mul,E.lift_pair]

/-- For a normalized automorphism, the coefficient action must be trivial.
The remaining condition is exactly central displacement on the middle group. -/
theorem shear_pair_iff (hd : 4 ≤ Fintype.card ι) (n : L) :
    (∀ g, (E.pair n).total ι g * g⁻¹ ∈ center (Total ι d)) ↔
    E.f n = 1 ∧ ∀ m, mid d (E.η n m * m⁻¹) ∈ center (Total ι d) := by
  constructor
  · intro h
    constructor
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
      apply MulEquiv.ext
      intro c
      have hc := central_fixes_vec hd _ h (fun _ => c)
      exact congrArg (fun a => a.left.left i) hc
    · intro m
      have hm := h (mid d m)
      rw [Pair.total_mid] at hm
      rw [map_mul,map_inv]
      exact hm
  · rintro ⟨hf,hm⟩ g
    have hvec (v : ι → C) : (E.pair n).total ι (vec d v) = vec d v := by
      rw [Pair.total_vec]
      change vec d (fun i => E.f n (v i)) = vec d v
      rw [hf]
      rfl
    have hnormal (v : ι → C) (m : M) (p : Parabolic ι) :
        (E.pair n).total ι (vec d v * mid d m * inr p) * (vec d v * mid d m * inr p)⁻¹ ∈
        center (Total ι d) := by
      have hdisp := hm m
      rw [map_mul,map_inv] at hdisp
      have hinr : (E.pair n).total ι (inr p) = inr p := E.lift_inr n p
      rw [map_mul,map_mul,hvec,Pair.total_mid,hinr,mul_inv_rev,
        ← mul_assoc, mul_inv_cancel_right, mul_inv_rev]
      change vec d v * mid d (E.η n m) * ((mid d m)⁻¹ * (vec d v)⁻¹) ∈ _
      rw [← mul_assoc, mul_assoc (vec d v) (mid d (E.η n m)),
        mem_center_iff.mp hdisp, mul_inv_cancel_right]
      exact hdisp
    have hdecomp : vec d g.left.left * mid d g.left.right * inr g.right = g := by
      change inl (inl g.left.left) * inl (inr g.left.right) * inr g.right = g
      rw [← map_mul, inl_left_mul_inr_right, inl_left_mul_inr_right]
    have h := hnormal g.left.left g.left.right g.right
    rwa [hdecomp] at h

theorem shear_system_iff (hd : 4 ≤ Fintype.card ι) (x : Total ι E.datum) :
    (∀ g, E.realize ι x g * g⁻¹ ∈ center (Total ι d)) ↔
    x.left.left = 1 ∧ x.right = 1 ∧ E.f x.left.right = 1 ∧
    ∀ m, mid d (E.η x.left.right m * m⁻¹) ∈ center (Total ι d) := by
  constructor
  · intro h
    obtain ⟨hv,hr⟩ := shear_coordinates E hd x h
    rw [at_middle E x hv hr] at h
    exact ⟨hv,hr,(shear_pair_iff E hd _).mp h⟩
  · rintro ⟨hv,hr,h⟩
    rw [at_middle E x hv hr]
    exact (shear_pair_iff E hd _).mpr h

end System

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H) (hy : Good y)

include hy in
/-- The middle coordinates of the two central elements of Q⁺. -/
theorem shear_mid_center (hd : 4 ≤ Fintype.card ι) (m : XGroup × Y) :
    mid (dQ y) m ∈ center (Qnext y ι) ↔ m.1 ∈ center XGroup ∧ m.2 = 1 := by
  rw [nextQ_center y hy hd, nextQ_j, jQ_f, XGroup.mem_center]
  constructor
  · rintro (h|h)
    · have hm : m = 1 := mid_injective (dQ y) (ι := ι) (h.trans (map_one _).symm)
      rw [hm]
      exact ⟨Or.inl rfl,rfl⟩
    · have hm := mid_injective (dQ y) h
      rw [hm]
      exact ⟨Or.inr rfl,rfl⟩
  · rintro ⟨h|h,h₂⟩
    · left
      rw [show m = 1 from Prod.ext h h₂, map_one]
    · right
      rw [show m = (XGroup.z,1) from Prod.ext h h₂]

/-- On the X factor we obtain the old marked subgroup D. On the Y
factor central displacement forces the conjugating element to be trivial.
The remaining character of Y has values in the central involution. -/
theorem q_eta_shear_iff (hd : 4 ≤ Fintype.card ι) (n : N Y) :
    (∀ m, mid (dQ y) ((qSystem y hy).η n m * m⁻¹) ∈ center (Qnext y ι)) ↔
      n.1 ∈ XGroup.D ∧ n.2.1.2 = 1 := by
  constructor
  · intro hm
    constructor
    · apply (XGroup.recurring_shears n.1 n.2.2.1).mp
      apply mem_centralShears.mpr
      intro x
      have h := ((shear_mid_center y hy hd _).mp (hm (x,1))).1
      change (XGroup.recurringEquiv (n.1,n.2.2.1)).val x *
        zpow (n.2.2.2 1) * x⁻¹ ∈ center XGroup at h
      rwa [map_one, map_one, mul_one] at h
    · apply mem_bot.mp
      rw [← hy.cent, mem_center_iff]
      intro v
      have h := ((shear_mid_center y hy hd _).mp (hm (1,v))).2
      change n.2.1.2 * v * n.2.1.2⁻¹ * v⁻¹ = 1 at h
      exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)).symm
  · rintro ⟨hx,hu⟩ m
    apply (shear_mid_center y hy hd _).mpr
    constructor
    · have hz := zpow_cent (n.2.2.2 m.2)
      have h := mem_centralShears.mp ((XGroup.recurring_shears _ n.2.2.1).mpr hx) m.1
      change (XGroup.recurringEquiv (n.1,n.2.2.1)).val m.1 *
        zpow (n.2.2.2 m.2) * m.1⁻¹ ∈ center XGroup
      rw [mul_assoc, ← mem_center_iff.mp hz m.1⁻¹, ← mul_assoc]
      exact (center _).mul_mem h hz
    · change n.2.1.2 * m.2 * n.2.1.2⁻¹ * m.2⁻¹ = 1
      rw [hu]
      simp

/-- The full criterion for a shear, with the coordinates in QSystem order. -/
theorem qShear (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (qSystem y hy).datum) :
    (∀ g, (qSystem y hy).realize ι x g * g⁻¹ ∈ center (Qnext y ι)) ↔
      x.left.right.1 ∈ XGroup.D ∧ x.left.left = 1 ∧ x.right = 1 ∧
      x.left.right.2.1 = 1 := by
  rw [shear_system_iff (qSystem y hy) hd, q_eta_shear_iff y hy hd]
  constructor
  · rintro ⟨hv,hr,hf,hx,hu⟩
    refine ⟨hx,hv,hr,Prod.ext ?_ hu⟩
    have ht := congrArg Prod.fst (DFunLike.congr_fun hf (t,1))
    change rho x.left.right.2.1.1 t = t at ht
    rcases cases₂ x.left.right.2.1.1 with he|he
    · exact he
    · rw [he] at ht
      exact False.elim ((show rho bit t ≠ t from by decide) ht)
  · rintro ⟨hx,hv,hr,hm⟩
    refine ⟨hv,hr,?_,hx,congrArg Prod.snd hm⟩
    change (dY y).ρ x.left.right.2.1 = 1
    rw [hm, map_one]

/-- Equivalently the coordinate in the next Y is the identity. -/
theorem qShear_next (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (qSystem y hy).datum) :
    (∀ g, (qSystem y hy).realize ι x g * g⁻¹ ∈ center (Qnext y ι)) ↔
      x.left.right.1 ∈ XGroup.D ∧
      (⟨⟨x.left.left,x.left.right.2.1⟩,x.right⟩ : Ynext y ι) = 1 := by
  rw [qShear y hy hd]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hv,hr,hm⟩
    exact SemidirectProduct.ext (SemidirectProduct.ext hv hm) hr
  · intro h
    exact ⟨congrArg (fun a => a.left.left) h, congrArg SemidirectProduct.right h,
      congrArg (fun a => a.left.right) h⟩

end Tower.Aux
end

-- QAction
/-! # Transporting the successor mark -/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct Equipped

/-- The recurring copy of X acts on the old plane via its binary character.
The additional central involution acts trivially. -/
theorem recurring_markD (a : XGroup) (δ : C₂) (s : S) :
    (XGroup.recurringEquiv (a,δ)).val (markD s) = markD (rho (alpha a) s) := by
  have ht : (XGroup.recurringEquiv (a,δ)).val (markD t) = markD (rho (alpha a) t) := by
    rw [markD_t, (XGroup.recurring_action_D a δ).2]
    unfold alpha
    change XGroup.de * (if Core.α a.val then XGroup.z else 1) =
      markD (rho (if Core.α a.val then bit else 1) t)
    cases Core.α a.val <;> decide
  have hf : (XGroup.recurringEquiv (a,δ)).val (markD f) = markD (rho (alpha a) f) := by
    have h : rho (alpha a) f = f := line_fixed (alpha a) bit
    rw [h,markD_f,(XGroup.recurring_action_D a δ).1]
  obtain ⟨u,v⟩ := s
  rcases cases₂ u with rfl|rfl <;> rcases cases₂ v with rfl|rfl
  · change (XGroup.recurringEquiv (a,δ)).val (markD 1) = markD (rho (alpha a) 1)
    rw [map_one,map_one,map_one,map_one]
  · exact hf
  · exact ht
  · have he : (bit,bit) = t * f := by decide
    rw [he,map_mul,map_mul,ht,hf,map_mul,map_mul]

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H) (hy : Good y)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Normalized lifts change only the plane of the mark. -/
theorem q_lift_mark (n : N Y) (r : Coef (Hnext ι)) :
    (qSystem y hy).lift ι n (jQ y ι r) =
      jQ y ι (rho (alpha n.1) r.1, r.2) := by
  rw [System.lift_pair]
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
  · funext j
    change (rho n.2.1.1 (1,r.2 j),y.ρ n.2.1.2 1) = ((1,r.2 j),1)
    rw [line_fixed, map_one]
  · change qEta Y n (markD r.1,1) = (markD (rho (alpha n.1) r.1),1)
    rw [qEta_apply]
    simp only [map_one, mul_one, mul_inv_cancel, recurring_markD]

private theorem dConj_one (s : S) : dConj 1 s = s := by
  apply markD_inj
  rw [markD_dConj, one_mul, inv_one, mul_one]

/-- The remaining conjugation affects only the vector summand. -/
theorem q_conj_mark (v : ι → Coef H) (p : Parabolic ι) (r : Coef (Hnext ι)) :
    MulAut.conj (vec (dQ y) v * inr p) (jQ y ι r) =
      jQ y ι (r.1,tensor binary_exp p.right r.2) := by
  rw [MulAut.conj_apply, ← actionQ_spec]
  apply congrArg (jQ y ι)
  have he : vec (dQ y) v * inr p = (⟨inl v,p⟩ : Qnext y ι) :=
    (mk_eq_inl_mul_inr _ _).symm
  rw [he]
  exact Prod.ext (dConj_one _) rfl

/-- The action on R⁺ agrees with the coefficient action used in the next
iteration. This includes the trivial action of the entire extra factor. -/
theorem q_action (x : Total ι (qSystem y hy).datum) (r : Coef (Hnext ι)) :
    (qSystem y hy).realize ι x (jQ y ι r) =
      jQ y ι ((dQ (nextY y ι)).ρ
        ((distribute y hy ι x).1,(distribute y hy ι x).2.1) r) := by
  rw [System.normalized_form, MulAut.mul_apply, q_lift_mark, q_conj_mark]
  rfl

/-- The old generator de induces the central involution of the recurring
factor. The old z contributes no conjugation. -/
theorem recurring_inner_mark (s : S) :
    (XGroup.recurringEquiv (zpow s.1,1)).val = MulAut.conj (markD s) := by
  have hz : MulAut.conj (zpow s.2) = 1 := by
    apply MulEquiv.ext
    intro x
    rw [MulAut.conj_apply, ← mem_center_iff.mp (zpow_cent _), mul_inv_cancel_right]
    rfl
  change _ = MulAut.conj (dpow s.1 * zpow s.2)
  rw [map_mul,hz,mul_one]
  rcases cases₂ s.1 with h|h
  · rw [h,map_one,map_one,map_one]
    change (XGroup.recurringEquiv 1).val = 1
    rw [map_one]
    rfl
  · rw [h]
    exact XGroup.recurring_z

private theorem qEta_inner_mark (s : S) (m : XGroup × Y) :
    qEta Y (zpow s.1,1,1) m = MulAut.conj (markD s,1) m := by
  rw [qEta_apply]
  change ((XGroup.recurringEquiv (zpow s.1,1)).val m.1 * zpow 1, (1:Y) * m.2 * 1⁻¹) =
    (MulAut.conj (markD s) m.1, (1:Y) * m.2 * 1⁻¹)
  rw [recurring_inner_mark, map_one, mul_one]

omit [Fintype ι] [DecidableEq ι] in
private theorem qAct_mark (s : S) : baseAct ι (dQ y) (markD s,1) = 1 := by
  apply MulEquiv.ext
  intro v
  funext i
  change (rho (alpha (markD s)) (v i).1,y.ρ 1 (v i).2) = v i
  rw [alpha_D,map_one,map_one]
  rfl

theorem q_lift_inner_mark (ι : Type) [Fintype ι] [DecidableEq ι] (s : S) :
    (qSystem y hy).lift ι (zpow s.1,1,1) = MulAut.conj (mid (dQ y) (markD s,1)) := by
  apply MulEquiv.ext
  intro x
  rw [System.lift_pair,MulAut.conj_apply,eq_mul_inv_iff_mul_eq]
  let p := (qSystem y hy).pair (zpow s.1,1,1)
  have hf : p.f = 1 := map_one (dY y).ρ
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left, mid_left, action_mid, mid_right, map_one, MulAut.one_apply]
    apply SemidirectProduct.ext
    · rw [mul_left,mul_left,left_inr,right_inr,map_one,mul_one,qAct_mark,
        MulAut.one_apply,one_mul]
      funext i
      change p.f (x.left.left i) = x.left.left i
      rw [hf]; rfl
    · change qEta Y (zpow s.1,1,1) x.left.right * (markD s,1) =
        (markD s,1) * x.left.right
      rw [qEta_inner_mark,MulAut.conj_apply,inv_mul_cancel_right]
  · rw [mul_right,mul_right,mid_right,one_mul,mul_one,Pair.total_right]

theorem jQ_parts (r : Coef (Hnext ι)) :
    jQ y ι r = vec (dQ y) (putH H ι r.2) * mid (dQ y) (markD r.1,1) := by
  change inl (⟨putH H ι r.2,(markD r.1,1)⟩ : Base ι (dQ y)) =
    inl (inl (putH H ι r.2)) * inl (inr (markD r.1,1))
  rw [← map_mul, ← mk_eq_inl_mul_inr]

/-- The inner map on the successor mark is exactly the next j₁, with
trivial extra coordinate. -/
theorem q_inner_formula (r : Coef (Hnext ι)) :
    (qSystem y hy).realize ι ((distribute y hy ι).symm (zpow r.1.1, jY y ι r.2, 1)) =
      MulAut.conj (jQ y ι r) := by
  rw [System.normalized_form]
  change MulAut.conj (vec (dQ y) (putH H ι r.2) * inr (1 : Parabolic ι)) *
    (qSystem y hy).lift ι (zpow r.1.1,1,1) = _
  rw [map_one, mul_one, q_lift_inner_mark, ← map_mul, ← jQ_parts]

end Tower.Aux
end

-- QStep
/-! # The stabilizer calculation for the successor pair -/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct
open Tower.Iteration Tower.Extend
variable {Y H ι : Type} [Group Y] [CommGroup H] [Fintype ι] [DecidableEq ι]
   {y : Datum Y H} (hy : Good y)

def intoL (ι : Type) [Fintype ι] [DecidableEq ι] (hy : Good y) :
    Total ι (qSystem y hy).datum →* Model.L (nextQ y ι).j where
  toFun x :=
    ⟨((dQ (nextY y ι)).ρ ((distribute y hy ι x).1,(distribute y hy ι x).2.1),
        (qSystem y hy).realize ι x),q_action y hy x⟩
  map_one' := by
    apply Model.L_ext (nextQ_inj y ι)
    exact map_one ((qSystem y hy).realize ι)
  map_mul' x z := by
    apply Model.L_ext (nextQ_inj y ι)
    exact map_mul ((qSystem y hy).realize ι) x z

variable [Finite Y] [Finite H]

def ontoL (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    Total ι (qSystem y hy).datum ≃* Model.L (nextQ y ι).j := by
  apply MulEquiv.ofBijective (intoL ι hy)
  constructor
  · intro x z h
    exact (qSystem y hy).realize_injective hd (congrArg (fun p => p.val.2) h)
  · intro p
    obtain ⟨x,hx⟩ := q_realize_surj y hy hd p.val.2 (Model.L_mem p)
    exact ⟨x,Model.L_ext (nextQ_inj y ι) hx⟩

def reindex {e : ℕ} (u : Extra Y ≃* E e) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (XGroup × Ynext y ι × Extra Y) ≃* ((XGroup × Ynext y ι) × E e) where
  toFun x := ((x.1,x.2.1),u x.2.2)
  invFun x := (x.1.1,x.1.2,u.symm x.2)
  left_inv _ := Prod.ext rfl (Prod.ext rfl (u.symm_apply_apply _))
  right_inv _ := Prod.ext rfl (u.apply_symm_apply _)
  map_mul' _ _ := Prod.ext rfl (map_mul u _ _)

variable {e : ℕ} (u : Extra Y ≃* E e) (hd : 4 ≤ Fintype.card ι)

def identify (hy : Good y) (hd : 4 ≤ Fintype.card ι) (u : Extra Y ≃* E e) :
    Model.L (nextQ y ι).j ≃* ((XGroup × Ynext y ι) × E e) :=
  (ontoL hy hd).symm.trans ((distribute y hy ι).trans (reindex (y := y) u ι))

theorem identify_map (x : Total ι (qSystem y hy).datum) :
    identify hy hd u (ontoL hy hd x) = reindex (y := y) u ι (distribute y hy ι x) := by
  rw [identify,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,MulEquiv.trans_apply]

theorem identify_shears (p : Model.L (nextQ y ι).j) :
    (∀ x, p.val.2 x * x⁻¹ ∈ center (Qnext y ι)) ↔
      (identify hy hd u p).1.1 ∈ XGroup.D ∧ (identify hy hd u p).1.2 = 1 := by
  obtain ⟨x,rfl⟩ := (ontoL hy hd).surjective p
  rw [identify_map]
  exact qShear_next y hy hd x

theorem identify_act (p : Model.L (nextQ y ι).j) (r : Coef (Hnext ι)) :
    p.val.1 r = (dQ (nextY y ι)).ρ (identify hy hd u p).1 r := by
  obtain ⟨x,rfl⟩ := (ontoL hy hd).surjective p
  rw [identify_map]
  rfl

theorem identify_inner (r : Coef (Hnext ι)) :
    identify hy hd u (Recover.inner (nextQ y ι) r) =
      ((dQ (nextY y ι)).j r,1) := by
  let a : XGroup × Ynext y ι × Extra Y := (zpow r.1.1, jY y ι r.2,1)
  have h : Recover.inner (nextQ y ι) r =
      ontoL hy hd ((distribute y hy ι).symm a) :=
    Model.L_ext (nextQ_inj y ι) (q_inner_formula y hy r).symm
  rw [h,identify_map,MulEquiv.apply_symm_apply]
  exact Prod.ext rfl (map_one u)

/-- The next marked stabilizer. The arbitrary equivalence u just lists
the binary characters of Y together with the extra bit. -/
def nextLink (hy : Good y) (hd : 4 ≤ Fintype.card ι) (u : Extra Y ≃* E e) :
    Link (nextQ y ι) (f,1) (nextY y ι) e where
  η := identify hy hd u
  ℓ := MulEquiv.refl _
  line := rfl
  inner := identify_inner hy u hd
  act := identify_act hy u hd
  shears := identify_shears hy u hd

omit [Finite Y] [Finite H] in
theorem nextValid (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    Valid (nextQ y ι) (f,1) :=
  ⟨nextQ_inj y ι, nextQ_nez ι, nextQ_center y hy hd, nextQ_comm y ι⟩

end Tower.Aux
end

-- StartBase
/-! # The initial variable factor and the action on its center -/

noncomputable section
namespace Tower.Start
open Cohom Subgroup Multiplicative

abbrev I := Fin 4
abbrev U := Multiplicative (Vec I)
abbrev Hseed := U × PGroup
abbrev Γ := MulAut Hseed

theorem card_U : Nat.card U = 16 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin 4 → ZMod 2) = 16
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rfl

theorem card_Hseed : Nat.card Hseed = 512 := by
  rw [Nat.card_prod, card_U, PGroup.card]

theorem two_group : IsPGroup 2 Hseed := IsPGroup.of_card (n := 9) card_Hseed

theorem central (p : Hseed) :
    p ∈ center Hseed ↔ p.2 = 1 ∨ p.2 = PGroup.z := by
  rw [← PGroup.mem_center, mem_center_iff, mem_center_iff]
  exact ⟨fun h x => congrArg Prod.snd (h (1,x)), fun h y => Prod.ext (mul_comm _ _) (h y.2)⟩

def zz (s : F) : PGroup := if s = 0 then 1 else PGroup.z

@[simp] theorem zz_zero : zz 0 = 1 := if_pos rfl
@[simp] theorem zz_one : zz 1 = PGroup.z := if_neg one_ne_zero

theorem binary (s : F) : s = 0 ∨ s = 1 := by revert s; decide

theorem zz_add (s t : F) : zz (s + t) = zz s * zz t := by
  rcases binary s with rfl|rfl <;> rcases binary t with rfl|rfl <;>
    simp [show (1:F)+1 = 0 from by decide, PGroup.involution.2.1]

theorem zz_inj : Function.Injective zz := by
  intro s t h
  rcases binary s with rfl|rfl <;> rcases binary t with rfl|rfl <;>
    simp [PGroup.involution.1, Ne.symm PGroup.involution.1] at h ⊢

/-- The embedding of the binary module B into Hseed. -/
def C : V I →* Hseed where
  toFun v := (ofAdd v.toAdd.1, zz v.toAdd.2)
  map_one' := Prod.ext rfl zz_zero
  map_mul' v w := Prod.ext rfl (zz_add v.toAdd.2 w.toAdd.2)

theorem C_inj : Function.Injective C := by
  intro v w h
  apply toAdd.injective
  have he : ofAdd (v.toAdd.1) = ofAdd (w.toAdd.1) := congrArg (fun p : Hseed => p.1) h
  have hs : zz (v.toAdd.2) = zz (w.toAdd.2) := congrArg (fun p : Hseed => p.2) h
  exact Prod.ext (ofAdd.injective he) (zz_inj hs)

theorem C_central (v : V I) : C v ∈ center Hseed := by
  rw [central]
  change zz _ = 1 ∨ zz _ = PGroup.z
  unfold zz
  split <;> simp

theorem C_range {p : Hseed} (h : p ∈ center Hseed) : ∃ v, C v = p := by
  rcases (central p).mp h with h|h
  · exact ⟨ofAdd (p.1.toAdd,0), Prod.ext rfl (zz_zero.trans h.symm)⟩
  · exact ⟨ofAdd (p.1.toAdd,1), Prod.ext rfl (zz_one.trans h.symm)⟩

def centerEquiv : V I ≃* center Hseed :=
  MulEquiv.ofBijective (C.codRestrict (center Hseed) C_central) (by
    constructor
    · intro v w h
      exact C_inj (congrArg Subtype.val h)
    · intro p
      obtain ⟨v, hv⟩ := C_range p.property
      exact ⟨v, Subtype.ext hv⟩)

theorem card_center : Nat.card (center Hseed) = 32 := by
  rw [Nat.card_congr centerEquiv.symm.toEquiv]
  change Nat.card (U × F) = 32
  rw [Nat.card_prod, card_U, Nat.card_eq_fintype_card, ZMod.card]

theorem twice (v : V I) : v * v = 1 := by
  apply toAdd.injective
  change v.toAdd + v.toAdd = 0
  rw [← two_smul F, show (2:F) = 0 from by decide, zero_smul]

theorem center_exponent (p : center Hseed) : p ^ 2 = 1 := by
  obtain ⟨v,rfl⟩ := centerEquiv.surjective p
  rw [pow_two, ← map_mul, twice, map_one]

theorem C_twice (v : V I) : C v * C v = 1 := by rw [← map_mul, twice, map_one]

theorem C_b : C b = (1, PGroup.z) := Prod.ext rfl zz_one

/-- The full automorphism group acts on B through its restriction to the center. -/
def σ : Γ →* MulAut (V I) :=
  (transportAut centerEquiv.symm).toMonoidHom.comp (centerAction Hseed)

theorem C_action (g : Γ) (v : V I) : C (σ g v) = g (C v) :=
  congrArg Subtype.val (centerEquiv.apply_symm_apply (centerAction Hseed g (centerEquiv v)))

theorem ker_iff (g : Γ) : σ g = 1 ↔ ∀ p ∈ center Hseed, g p = p := by
  constructor
  · intro h p hp
    obtain ⟨v,rfl⟩ := C_range hp
    rw [← C_action, h, MulAut.one_apply]
  · intro h
    apply MulEquiv.ext
    intro v
    apply C_inj
    exact (C_action g v).trans (h _ (C_central v))

theorem fixes (g : Γ) : σ g b = b := by
  apply C_inj
  rw [C_action]
  have hc : g (C b) ∈ center Hseed := C_action g b ▸ C_central (σ g b)
  have hfst : (g (C b)).1 = 1 := by
    obtain ⟨p,q,h⟩ := PGroup.involution.2.2
    have h' : ((1,p) : Hseed) * (1,q) * (1,p)⁻¹ * (1,q)⁻¹ = C b := by
      rw [C_b]
      exact Prod.ext (by simp) h
    rw [← h']
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv]
    rw [mul_comm _ (g (1,q)).1, mul_assoc _ _ (g (1,p)).1⁻¹, mul_inv_cancel,
      mul_one, mul_inv_cancel]
  rcases (central _).mp hc with h|h
  · have h' : C b = 1 := g.injective ((Prod.ext hfst h).trans (map_one g).symm)
    exact (PGroup.involution.1 (zz_one.symm.trans (congrArg Prod.snd h'))).elim
  · rw [C_b] at hfst h ⊢
    exact Prod.ext hfst h

theorem zz_center (s : F) : zz s ∈ center PGroup := by
  rw [PGroup.mem_center]
  unfold zz
  split <;> simp

def trans (j : I) (p : Hseed) : Hseed := (p.1, p.2 * zz (p.1.toAdd j))

theorem trans_involutive (j : I) : Function.Involutive (trans j) := by
  intro p
  refine Prod.ext rfl ?_
  change p.2 * zz (p.1.toAdd j) * zz (p.1.toAdd j) = p.2
  rw [mul_assoc, ← zz_add]
  rcases binary (p.1.toAdd j) with he|he <;>
    simp [he, show (1:F)+1 = 0 from by decide]

def shearLift (j : I) : Γ where
  toFun := trans j
  invFun := trans j
  left_inv := trans_involutive j
  right_inv := trans_involutive j
  map_mul' p q := by
    refine Prod.ext rfl ?_
    change (p.2 * q.2) * zz (p.1.toAdd j + q.1.toAdd j) =
      p.2 * zz (p.1.toAdd j) * (q.2 * zz (q.1.toAdd j))
    rw [zz_add, mul_assoc p.2 q.2, ← mul_assoc q.2,
        mem_center_iff.mp (zz_center _) q.2, mul_assoc, mul_assoc]

def linearLift (k : G₂ I) : Γ where
  toFun p := (ofAdd (act k p.1.toAdd), p.2)
  invFun p := (ofAdd (act k⁻¹ p.1.toAdd), p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    change ofAdd (act k⁻¹ (act k p.1.toAdd)) = p.1
    rw [← act_mul, inv_mul_cancel, act_one]; rfl
  right_inv p := by
    refine Prod.ext ?_ rfl
    change ofAdd (act k (act k⁻¹ p.1.toAdd)) = p.1
    rw [← act_mul, mul_inv_cancel, act_one]; rfl
  map_mul' p q := Prod.ext (congrArg ofAdd (act_add k p.1.toAdd q.1.toAdd)) rfl

theorem action : ActionHyp σ where
  fixes := fixes
  shears j := by
    refine ⟨shearLift j, ?_⟩
    intro x
    apply C_inj
    rw [C_action]
    exact Prod.ext rfl (zz_add x.2 (x.1 j)).symm
  changes k := by
    refine ⟨linearLift k, ?_⟩
    intro x
    apply C_inj
    rw [C_action]
    rfl

/-- Automorphisms of P, extended by the identity on U. -/
def lift : MulAut PGroup →* Γ where
  toFun g := MulEquiv.prodCongr (MulEquiv.refl U) g
  map_one' := by apply MulEquiv.ext; intro p; rfl
  map_mul' g h := by apply MulEquiv.ext; intro p; rfl

theorem lift_apply (g : MulAut PGroup) (p : Hseed) : lift g p = (p.1,g p.2) := rfl

theorem fix_z (g : MulAut PGroup) : g PGroup.z = PGroup.z := by
  have h := congrArg Prod.snd (C_action (lift g) b)
  rw [fixes, C_b] at h
  exact h.symm

theorem ker_lift (g : MulAut PGroup) : σ (lift g) = 1 := by
  apply (ker_iff _).mpr
  intro p hp
  refine Prod.ext rfl ?_
  change g p.2 = p.2
  rcases (central _).mp hp with he|he
  · rw [he,map_one]
  · rw [he,fix_z]

end Tower.Start
end

-- Start
/-! # The first instance of the variable group -/

noncomputable section
namespace Tower.Start
open Cohom Subgroup Multiplicative

/-- The parity of the exponent of the generator of C₄. -/
def parity (p : Hseed) : Bool := p.2.val.getLsbD 3

def x : Hseed := (1, ⟨8⟩)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem parity_mul (p q : Hseed) : parity (p*q) = (parity p ^^ parity q) := by
  rcases p with ⟨_,⟨p⟩⟩
  rcases q with ⟨_,⟨q⟩⟩
  change (Seed.mul p q).getLsbD 3 = (p.getLsbD 3 ^^ q.getLsbD 3)
  unfold Seed.mul Seed.rotate Seed.jordan Seed.P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
     Nat.reduceLeDiff, Nat.reduceAdd, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ, Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := Tower.Bits.row55 p q
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem parity_iff (p : Hseed) :
    parity p = false ↔ p * p ∈ center Hseed := by
  rw [central]
  rcases p with ⟨_,⟨p⟩⟩
  have he : p.getLsbD 3 = false ↔ Seed.mul p p = 0 ∨ Seed.mul p p = 1 := by
    unfold Seed.mul Seed.rotate Seed.jordan Seed.P at *
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
       BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
       Nat.reduceLeDiff, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
       Bool.atLeastTwo]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, orH, iffH, andB, orB, xorB]
      obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel
  exact he.trans ⟨fun h => h.imp (fun e => PGroup.ext e) (fun e => PGroup.ext e),
    fun h => h.imp (congrArg PGroup.val) (congrArg PGroup.val)⟩

theorem parity_action (g : Γ) (p : Hseed) : parity (g p) = parity p := by
  have he : parity (g p) = false ↔ parity p = false := by
    rw [parity_iff, parity_iff, ← map_mul]
    constructor
    · intro h
      have hp : g.symm (g (p*p)) ∈ center Hseed := (centerCongr g.symm ⟨_,h⟩).property
      rwa [g.symm_apply_apply] at hp
    · intro h
      exact (centerCongr g ⟨_,h⟩).property
  simpa using he

theorem parity_central {p : Hseed} (hp : p ∈ center Hseed) : parity p = false :=
  (parity_iff p).mpr ((center Hseed).mul_mem hp hp)

def twist (v : V I) (p : Hseed) : Hseed :=
  if parity p then C v * p else p

theorem twist_x (v : V I) : twist v x = C v * x := rfl

theorem twist_mul (v : V I) (p q : Hseed) :
    twist v (p*q) = twist v p * twist v q := by
  have hc := mem_center_iff.mp (C_central v) p
  unfold twist
  rw [parity_mul]
  cases parity p <;> cases parity q <;> simp only [Bool.false_xor, Bool.true_xor,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  · rw [← mul_assoc, ← hc, mul_assoc]
  · rw [mul_assoc]
  · rw [mul_assoc, ← mul_assoc p, hc, mul_assoc, ← mul_assoc (C v) (C v),
      C_twice, one_mul]

theorem twist_comp (v w : V I) (p : Hseed) :
    twist v (twist w p) = twist (v*w) p := by
  unfold twist
  cases hp : parity p <;> simp [hp, parity_mul, parity_central (C_central w), map_mul, mul_assoc]

theorem twist_one (p : Hseed) : twist 1 p = p := by simp [twist]

theorem twist_twice (v : V I) (p : Hseed) : twist v (twist v p) = p := by
  rw [twist_comp, twice, twist_one]

/-- The embedding v ↦ (p ↦ C(v)^{parity(p)} p). -/
def i : V I →* Γ where
  toFun v :=
    { toFun := twist v
      invFun := twist v
      left_inv := twist_twice v
      right_inv := twist_twice v
      map_mul' := twist_mul v }
  map_one' := MulEquiv.ext twist_one
  map_mul' v w := MulEquiv.ext (fun p => (twist_comp v w p).symm)

theorem i_inj : Function.Injective i := by
  intro v w h
  have he : C v * x = C w * x := DFunLike.congr_fun h x
  exact C_inj (mul_right_cancel he)

theorem i_equiv (g : Γ) (v : V I) : i (σ g v) = g * i v * g⁻¹ := by
  apply (mul_inv_eq_iff_eq_mul.mpr _).symm
  apply MulEquiv.ext
  intro p
  change g (twist v p) = twist (σ g v) (g p)
  unfold twist
  rw [parity_action, C_action]
  cases parity p <;> simp

theorem i_trivial (v : V I) : σ (i v) = 1 := by
  apply (ker_iff _).mpr
  intro p hp
  change twist v p = p
  simp [twist, parity_central hp]

def data : Shear.Data (diagonal 4 σ) σ where
  i := i
  inj := i_inj
  equiv := i_equiv
  trivial v := (Variable.diag_one (by decide : 0 < 4) _).mpr (i_trivial v)

/-- The lift of the unitriangular group into Γ. -/
def embedX : XGroup →* Γ := lift.comp PGroup.autEquiv.toMonoidHom

theorem embedX_ker (m : XGroup) : σ (embedX m) = 1 := ker_lift _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem act_z (p : Seed.P) :
    Seed.act 32 p = if p.getLsbD 3 then Seed.mul 1 p else p := by
  unfold Seed.act Seed.mul Seed.rotate Seed.jordan Seed.P at *
  simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.true_and, Bool.or_false,
     ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, decide_true, Nat.reduceSub, eq5,
     ↓ bitIf, append41, append31, append21, append11, BitVec.getLsbD_ofBool, BitVec.getLsbD_add,
     BitVec.carry_succ, Bool.atLeastTwo]
  all_goals
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ iteEq, eqH, andH, andB, orB, xorB]
    obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 p
    simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
    apply Tower.Bits.check
    decide +kernel

theorem i_b : i b = embedX XGroup.z := by
  apply MulEquiv.ext
  intro p
  change twist b p = (p.1, PGroup.autEquiv XGroup.z p.2)
  unfold twist
  rw [C_b]
  have he := act_z p.2.val
  cases hp : parity p
  · change p.2.val.getLsbD 3 = false at hp
    rw [hp, if_neg (by decide : false ≠ true)] at he
    exact Prod.ext rfl (PGroup.ext he.symm)
  · change p.2.val.getLsbD 3 = true at hp
    rw [hp, if_pos rfl] at he
    exact Prod.ext (one_mul p.1) (PGroup.ext he.symm)

theorem comm : KernelCommutator σ i := by
  obtain ⟨p,q,h⟩ := XGroup.involution.2.2
  refine ⟨embedX p, embedX q, embedX_ker _, embedX_ker _, ?_⟩
  have h' := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp h)
  rw [mul_assoc] at h'
  rw [i_b, ← map_mul, ← map_mul, ← map_mul, h']

theorem ker_inner (p : Hseed) : σ (MulAut.conj p) = 1 := by
  apply (ker_iff _).mpr
  intro q hq
  rw [MulAut.conj_apply, mem_center_iff.mp hq p, mul_inv_cancel_right]

/-- Commuting with all inner automorphisms forces the displacements
to lie in the center of Hseed. -/
theorem displacement (g : Γ)
    (hg : ∀ t : Γ, σ t = 1 → t * g = g * t) (p : Hseed) :
    g p * p⁻¹ ∈ center Hseed := by
  rw [← ker_conj, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  apply mul_right_cancel (b := g)
  rw [hg _ (ker_inner p)]
  apply MulEquiv.ext
  intro q
  change g p * g q * (g p)⁻¹ = g (p * q * p⁻¹)
  rw [map_mul, map_mul, map_inv]

/- All elements of P with odd exponent of x are images of x.
Take the second generator to itself and use the explicit inverse
parameterization of the seed automorphisms. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd_orbit (q : PGroup) (h : q.val.getLsbD 3 = true) :
    ∃ g : MulAut PGroup, g ⟨8⟩ = q := by
  have hn : Seed.mul (Seed.mul q.val q.val) 4 ≠ Seed.mul 4 (Seed.mul q.val q.val) := by
    rcases q with ⟨q⟩
    change q.getLsbD 3 = true at h
    change Seed.mul (Seed.mul q q) 4 ≠ Seed.mul 4 (Seed.mul q q)
    unfold Seed.mul Seed.rotate Seed.jordan Seed.P at *
    revert h
    simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
      [↓ BitVec.getLsbD_of_ge, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
       BitVec.getLsbD_ushiftRight, BitVec.carry_zero, Bool.and_false, Bool.or_false, Nat.reduceLT,
       Nat.reduceLeDiff, ne_eq, Nat.reduceAdd, eq5, ↓ bitIf, BitVec.getLsbD_add, BitVec.carry_succ,
       Bool.atLeastTwo]
    all_goals
      simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
        [↓ iteEq, eqH, andH, notH, impH, andB, orB, xorB]
      obtain ⟨r,b0,b1,b2,b3,b4⟩ := Tower.Bits.row5 q
      simp (config := { maxSteps := 1000000 }) only [b0,b1,b2,b3,b4, yes r, no r, lit r, Tower.Bits.combine, ops]
      apply Tower.Bits.check
      decide +kernel
  have hx := (Seed.images q.val 4 (by decide) hn).1
  exact ⟨PGroup.autEquiv ⟨Seed.decode q.val 4⟩, PGroup.ext hx⟩

theorem kc : Graph.KernelCenter σ i := by
  intro g hg hcomm
  obtain ⟨v,hv⟩ := C_range (displacement g hcomm x)
  have hx : g x = C v * x := mul_inv_eq_iff_eq_mul.mp hv.symm
  have hodd (p : Hseed) (hp : parity p = true) : g p = C v * p := by
    obtain ⟨f,hf⟩ := odd_orbit p.2 hp
    have hfx : g (lift f x) = C v * lift f x := by
      have he : lift f (g x) = g (lift f x) :=
        DFunLike.congr_fun (hcomm _ (ker_lift f)) x
      rw [← he, hx, map_mul, (ker_iff _).mp (ker_lift f) _ (C_central v)]
    have hc : (p.1, (1:PGroup)) ∈ center Hseed :=
      (central _).mpr (Or.inl rfl)
    have hpx : (p.1, (1:PGroup)) * lift f x = p := by
      change (p.1 * 1, 1 * f ⟨8⟩) = p
      rw [mul_one, one_mul, hf]
    calc
      g p = g ((p.1,1) * lift f x) := congrArg g hpx.symm
      _ = (p.1,1) * (C v * lift f x) := by rw [map_mul, (ker_iff _).mp hg _ hc, hfx]
      _ = C v * p := by rw [← mul_assoc, mem_center_iff.mp (C_central v), mul_assoc, hpx]
  refine ⟨v, ?_⟩
  apply MulEquiv.ext
  intro p
  change twist v p = g p
  unfold twist
  cases hp : parity p with
  | true => exact (hodd p hp).symm
  | false =>
    have hpx : parity (p*x) = true := by rw [parity_mul, hp]; rfl
    change p = g p
    apply mul_right_cancel (b := g x)
    rw [← map_mul, hodd _ hpx, hx, ← mul_assoc, mem_center_iff.mp (C_central v),
      mul_assoc]

theorem cent (y : Γ) (hy : y ∈ center Γ) : y = 1 ∨ y = i b := by
  have hh := mem_center_iff.mp hy
  have hker : σ y = 1 := by
    apply MulEquiv.ext
    intro v
    apply i_inj
    rw [i_equiv, ← hh, mul_inv_cancel_right]
    rfl
  obtain ⟨v,rfl⟩ := kc y hker (fun t _ => hh t)
  have hf (t : Γ) : σ t v = v := by
    apply i_inj
    rw [i_equiv, hh, mul_inv_cancel_right]
  rcases (socle action).unique v hf with h|h
  · exact Or.inl (h ▸ map_one i)
  · exact Or.inr (congrArg i h)

/-- Unconditional input for the first instance of the full automorphism
calculation. No hypothesis about this automorphism tower is needed. -/
def input : Variable.Input 4 σ where
  data := data
  hd := by decide
  hn := le_rfl
  act := action
  comm := comm
  cent := cent
  kc := kc

end Tower.Start
end

-- StartBlock
/-! # Initialization of the recurrence -/
noncomputable section
namespace Tower.Start
open Cohom Subgroup

def generalLinear : G₂ I →* Γ where
  toFun := linearLift
  map_one' := by
    apply MulEquiv.ext
    intro p
    refine Prod.ext ?_ rfl
    change Multiplicative.ofAdd (act 1 p.1.toAdd) = p.1
    rw [act_one]; rfl
  map_mul' k l := by
    apply MulEquiv.ext
    intro p
    refine Prod.ext ?_ rfl
    exact congrArg Multiplicative.ofAdd (act_mul k l p.1.toAdd)

theorem generalLinear_injective : Function.Injective generalLinear := by
  intro k l h
  apply Cohom.act_ext
  intro v
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd v, 1)
  exact congrArg (fun p : Hseed => p.1.toAdd) he

def block : Iteration.Block 0 where
  Γ := Γ
  σ := σ
  input := input
  linear := generalLinear
  inj := generalLinear_injective

def centerVec : (Fin 4 → center Hseed) ≃* (Fin 4 → V I) where
  toFun p j := centerEquiv.symm (p j)
  invFun w j := centerEquiv (w j)
  left_inv p := funext (fun j => centerEquiv.apply_symm_apply (p j))
  right_inv w := funext (fun j => centerEquiv.symm_apply_apply (w j))
  map_mul' p q := funext (fun j => map_mul centerEquiv.symm (p j) (q j))

/-- The initialization isomorphism from the article. -/
def init : F4 Hseed ≃* block.H := by
  change F4 Hseed ≃* Graph.H 4 σ
  apply SemidirectProduct.congr centerVec (MulEquiv.refl Γ)
  intro g
  apply MulEquiv.ext
  intro p
  funext j
  change centerEquiv.symm (centerAction Hseed g (p j)) =
    σ g (centerEquiv.symm (p j))
  apply C_inj
  rw [C_action]
  have he (a : center Hseed) : C (centerEquiv.symm a) = a.val :=
    congrArg Subtype.val (centerEquiv.apply_symm_apply a)
  rw [he, he]
  rfl

theorem first_center : Nat.card (center (F4 Hseed)) = 32 :=
  (Nat.card_congr (centerCongr init).toEquiv).trans input.center_order

theorem first_exponent (z : center (F4 Hseed)) : z^2 = 1 := by
  apply (centerCongr init).injective
  rw [map_pow, map_one]
  exact input.center_exponent _

end Tower.Start
end

-- SeedIsoData
/-! # Binary characters of P and the designated subgroup of X -/
noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Subgroup

abbrev D := ↥XGroup.D

instance : CommGroup D where
  __ := (inferInstance : Group D)
  mul_comm a b := Subtype.ext (XGroup.D_commute a.property b.property)

def z : D := ⟨XGroup.z, XGroup.center_le_D ((XGroup.mem_center _).mpr (Or.inr rfl))⟩

def rho : XGroup →* MulAut D where
  toFun x :=
    { toFun c := ⟨MulAut.conj x c.val, (inferInstance : XGroup.D.Normal).conj_mem _ c.property x⟩
      invFun c := ⟨MulAut.conj x⁻¹ c.val, (inferInstance : XGroup.D.Normal).conj_mem _ c.property x⁻¹⟩
      left_inv c := Subtype.ext (by simp; group)
      right_inv c := Subtype.ext (by simp; group)
      map_mul' a b := Subtype.ext (map_mul (MulAut.conj x) a.val b.val) }
  map_one' := MulEquiv.ext fun c => Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun c => Subtype.ext (by simp)

def d₀ : Datum XGroup D where
  exp c := Subtype.ext (XGroup.D_square c.property)
  ρ := rho
  j := XGroup.D.subtype
  equiv _ _ := rfl
  trivial c := by
    apply MulEquiv.ext
    intro v
    apply Subtype.ext
    change c.val * v.val * c.val⁻¹ = v.val
    rw [XGroup.D_commute c.property v.property, mul_inv_cancel_right]

theorem d_inj : Function.Injective d₀.j := Subtype.val_injective
theorem d_center (x : XGroup) : x ∈ center XGroup ↔ x = 1 ∨ x = d₀.j z := XGroup.mem_center x
theorem d_nonzero : z ≠ 1 := fun h => XGroup.involution.1 (congrArg Subtype.val h)
theorem d_comm : ∃ a b : XGroup, a*b = d₀.j z * (b*a) := by
  obtain ⟨p,q,h⟩ := XGroup.involution.2.2
  have h' := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp h)
  rw [mul_assoc] at h'
  exact ⟨p,q,h'⟩

abbrev T := Total I d₀
abbrev Two := Multiplicative F

/-- The binary value of the displacement of p under c. -/
def value (p : PGroup) (c : D) : Two :=
  ofAdd (if PGroup.autEquiv c.val p = p then 0 else 1)

theorem eval_eq (p : PGroup) (c : D) :
    PGroup.autEquiv c.val p = p * zz (value p c).toAdd := by
  have hh := (PGroup.mem_shears _).mp ((PGroup.marked c.val).mpr c.property) p
  change _ = p * zz (if PGroup.autEquiv c.val p = p then 0 else 1)
  split
  · simpa using ‹PGroup.autEquiv c.val p = p›
  · simpa using hh.resolve_left ‹PGroup.autEquiv c.val p ≠ p›

theorem fix_zz (g : MulAut PGroup) (s : F) : g (zz s) = zz s := by
  rcases Start.binary s with rfl|rfl <;> simp [fix_z]

theorem val_mul (p q : PGroup) (c : D) : value (p*q) c = value p c * value q c := by
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := p*q)
  change p*q * zz (value (p*q) c).toAdd =
    p*q * zz ((value p c).toAdd + (value q c).toAdd)
  rw [← eval_eq, map_mul, eval_eq p, eval_eq q, zz_add, mul_assoc,
    ← mul_assoc (zz _) q, ← mem_center_iff.mp (zz_center _) q]
  simp only [mul_assoc]

def ev (p : PGroup) : D →* Two := MonoidHom.mk' (value p) (by
  intro a b
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := p)
  change p * zz (value p (a*b)).toAdd = p * zz ((value p a).toAdd + (value p b).toAdd)
  rw [← eval_eq, zz_add]
  change PGroup.autEquiv (a.val*b.val) p = _
  rw [map_mul, MulAut.mul_apply, eval_eq p b, map_mul, fix_zz, eval_eq p a, mul_assoc])

theorem ev_z (c : D) : ev PGroup.z c = 1 := by
  change value PGroup.z c = 1
  unfold value
  rw [fix_z, if_pos rfl]
  rfl

theorem ev_one (c : D) : ev 1 c = 1 := by
  change value 1 c = 1
  unfold value
  rw [map_one, if_pos rfl]
  rfl

theorem ev_sep {c : D} (h : ∀ p, ev p c = 1) : c = 1 := by
  apply Subtype.ext
  apply PGroup.autEquiv.injective
  change PGroup.autEquiv c.val = PGroup.autEquiv 1
  rw [map_one]
  apply MulEquiv.ext
  intro p
  rw [eval_eq]
  have he : (value p c).toAdd = 0 := congrArg toAdd (h p)
  rw [he, zz_zero, mul_one]
  rfl

theorem ev_eqv (m : XGroup) (p : PGroup) (c : D) :
    ev (PGroup.autEquiv m p) (d₀.ρ m c) = ev p c := by
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := PGroup.autEquiv m p)
  change _ * zz (value _ _).toAdd = _ * zz (value _ _).toAdd
  rw [← eval_eq]
  change PGroup.autEquiv (m*c.val*m⁻¹) (PGroup.autEquiv m p) = _
  rw [map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply_self,
      MulAut.mul_apply, eval_eq p c, map_mul, fix_zz]

def eval (v : I → D) : PGroup →* U := MonoidHom.mk'
  (fun p => ofAdd fun j => (ev p (v j)).toAdd)
  (fun p q => toAdd.injective (funext fun j => congrArg toAdd (val_mul p q (v j))))

theorem eval_eqv (v : I → D) (m : XGroup) (p : PGroup) :
    eval (baseAct I d₀ m v) (PGroup.autEquiv m p) = eval v p :=
  toAdd.injective (funext fun j => congrArg toAdd (ev_eqv m p (v j)))

theorem eval_mul (v w : I → D) (p : PGroup) : eval (v*w) p = eval v p * eval w p :=
  toAdd.injective (funext fun j => congrArg toAdd (map_mul (ev p) (v j) (w j)))

theorem eval_zz (v : I → D) (s : F) : eval v (zz s) = 1 := by
  rcases Start.binary s with rfl|rfl
  · rw [zz_zero,map_one]
  · rw [zz_one]
    exact toAdd.injective (funext fun j => congrArg toAdd (ev_z (v j)))

theorem eval_tensor (v : I → D) (k : G₂ I) (p : PGroup) :
    eval (tensor d₀.exp k v) p = ofAdd (act k (eval v p).toAdd) := by
  apply binaryCoords.injective
  rw [tensor_binary]
  exact tensor_natural d₀.exp binary_exp (ev p) k v

theorem eval_dot (v : I → D) (w : Vec I) (p : PGroup) :
    PGroup.autEquiv (d₀.j (dot w v)) p =
      p * zz (∑ j, w j * (eval v p).toAdd j) := by
  have h : ev p (dot w v) = ofAdd (∑ j, w j * (eval v p).toAdd j) :=
    (dot_natural (ev p) w v).trans (dot_binary w (eval v p).toAdd)
  change PGroup.autEquiv (dot w v).val p = _
  rw [eval_eq, show (value p (dot w v)).toAdd = _ from congrArg toAdd h]
  rfl

end Tower.SeedIso
end

-- SeedIsoAction
/-! # The homomorphism from the structured group to Aut(U × P) -/

noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Subgroup Natural

def hor (u : U) : V I := ofAdd (u.toAdd, 0)
def inc (p : PGroup) : Hseed := (1,p)

def vecAct (t : T) (p : PGroup) : Hseed :=
  let y := PGroup.autEquiv t.left.right p
  (eval t.left.left y,y)

def run (t : T) (h : Hseed) : Hseed :=
  vecAct t h.2 * C (natural I t.right (hor h.1))

theorem run_hom (t : T) (h l : Hseed) :
    run t (h*l) = run t h * run t l := by
  have hv : vecAct t (h.2*l.2) = vecAct t h.2 * vecAct t l.2 := by
    unfold vecAct
    simp only [map_mul]; rfl
  have hh : hor (h.1*l.1) = hor h.1 * hor l.1 := by
    apply toAdd.injective
    exact Prod.ext rfl (zero_add _).symm
  unfold run
  rw [Prod.fst_mul,Prod.snd_mul,hv,hh,map_mul,map_mul,mul_assoc,
    ← mul_assoc (vecAct t l.2),mem_center_iff.mp (C_central _) (vecAct t l.2)]
  simp only [mul_assoc]

theorem run_inc (t : T) (p : PGroup) : run t (inc p) = vecAct t p := by
  change vecAct _ _ * C (natural _ _ 1) = _
  rw [map_one,map_one,mul_one]
  rfl

theorem run_center (t : T) (v : V I) : run t (C v) = C (natural I t.right v) := by
  have hv : vecAct t (C v).2 = C (ofAdd (line v.toAdd.2)) := by
    change (eval t.left.left (PGroup.autEquiv t.left.right (zz v.toAdd.2)),
      PGroup.autEquiv t.left.right (zz v.toAdd.2)) = (1, zz v.toAdd.2)
    rw [fix_zz, eval_zz]
  have hb : natural I t.right (ofAdd (line v.toAdd.2)) = ofAdd (line v.toAdd.2) := by
    rcases Start.binary v.toAdd.2 with h|h
    · rw [h]; exact map_one _
    · rw [h]; exact Natural.fixes t.right
  have hs : ofAdd (line v.toAdd.2) * hor (C v).1 = v := by
    apply toAdd.injective
    change (0 + v.toAdd.1, v.toAdd.2 + 0) = v.toAdd
    rw [zero_add,add_zero]
  unfold run
  rw [hv, ← map_mul, ← hb, ← map_mul, hs]

theorem vec_comp (t s : T) (p : PGroup) :
    vecAct (t*s) p = run t (vecAct s p) := by
  let y := PGroup.autEquiv s.left.right p
  let w := t.right.left.toAdd
  let v := tensor d₀.exp t.right.right s.left.left
  let h := ∑ j, w j * (eval v y).toAdd j
  have hy : PGroup.autEquiv (t*s).left.right p =
      PGroup.autEquiv t.left.right y * zz h := by
    rw [mul_mid,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply]
    change PGroup.autEquiv t.left.right (PGroup.autEquiv (d₀.j (dot w v)) y) = _
    rw [eval_dot,map_mul,fix_zz]
  have hc : C (natural I t.right (hor (eval s.left.left y))) = (eval v y,zz h) := by
    rw [Natural.formula]
    change (ofAdd (act t.right.right (eval s.left.left y).toAdd),
      zz ((∑ j, w j * act t.right.right (eval s.left.left y).toAdd j) + 0)) = _
    rw [add_zero]
    unfold h v
    rw [eval_tensor]
    rfl
  change (eval (t*s).left.left (PGroup.autEquiv (t*s).left.right p),
    PGroup.autEquiv (t*s).left.right p) =
    (eval t.left.left (PGroup.autEquiv t.left.right y), PGroup.autEquiv t.left.right y) *
    C (natural I t.right (hor (eval s.left.left y)))
  rw [hy,hc,map_mul,eval_zz,mul_one,mul_vec,eval_mul,eval_eqv]
  rfl

theorem run_one (h : Hseed) : run 1 h = h := by
  have h0 : eval 1 h.2 = 1 :=
    toAdd.injective (funext fun j => congrArg toAdd (map_one (ev h.2)))
  change (eval 1 (PGroup.autEquiv 1 h.2),PGroup.autEquiv 1 h.2) *
    C (natural I 1 (hor h.1)) = h
  rw [map_one,map_one,MulAut.one_apply,MulAut.one_apply,h0]
  change (1*h.1,h.2*zz 0) = h
  rw [one_mul,zz_zero,mul_one]

theorem run_comp (t s : T) (h : Hseed) :
    run (t*s) h = run t (run s h) := by
  change vecAct (t*s) h.2 * C (natural I (t*s).right (hor h.1)) =
    run t (vecAct s h.2 * C (natural I s.right (hor h.1)))
  rw [vec_comp, SemidirectProduct.mul_right, map_mul, MulAut.mul_apply,
    run_hom, run_center]

def realize : T →* Γ where
  toFun t :=
    { toFun := run t
      invFun := run t⁻¹
      left_inv h := by rw [← run_comp, inv_mul_cancel, run_one]
      right_inv h := by rw [← run_comp, mul_inv_cancel, run_one]
      map_mul' := run_hom t }
  map_one' := MulEquiv.ext run_one
  map_mul' t s := MulEquiv.ext (run_comp t s)

theorem realize_action (t : T) : σ (realize t) = Natural.onTotal I d₀ t := by
  apply MulEquiv.ext
  intro v
  apply C_inj
  rw [C_action]
  exact run_center t v

theorem realize_inj : Function.Injective realize := by
  apply (injective_iff_map_eq_one realize).mpr
  intro t ht
  have ha : t.right = 1 := Natural.faithful _ (by
    change Natural.onTotal I d₀ t = 1
    rw [← realize_action, ht, map_one])
  have hv (p : PGroup) : vecAct t p = inc p := by
    rw [← run_inc]
    exact DFunLike.congr_fun ht _
  have hm : t.left.right = 1 := by
    apply PGroup.autEquiv.injective
    rw [map_one]
    apply MulEquiv.ext
    intro p
    exact congrArg Prod.snd (hv p)
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ hm) ha
  funext j
  apply ev_sep
  intro p
  have he : eval t.left.left (PGroup.autEquiv t.left.right p) = 1 :=
    congrArg Prod.fst (hv p)
  rw [hm,map_one,MulAut.one_apply] at he
  exact congrArg (fun u : U => ofAdd (u.toAdd j)) he

end Tower.SeedIso
end

-- SeedIsoSurj
/-! # Exhausting the automorphisms of U × P -/
noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Natural

section Parabolic
open Matrix

private theorem row_repr (f : Vec I →+ F) :
    ∃ w : Vec I, ∀ u, f u = ∑ j, w j * u j := by
  refine ⟨fun j => f (Pi.single j 1), ?_⟩
  intro u
  conv => lhs; rw [coord_sum u, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases Start.binary (u j) with h|h <;> simp [h]

private theorem matrix_repr (f : Vec I →+ Vec I) :
    ∃ m : Matrix I I F, ∀ u, f u = m *ᵥ u := by
  let a (j : I) : Vec I →+ F :=
    { toFun u := f u j
      map_zero' := congrFun (map_zero f) j
      map_add' u v := congrFun (map_add f u v) j }
  refine ⟨Matrix.of (fun j => (row_repr (a j)).choose), ?_⟩
  intro u
  exact funext (fun j => (row_repr (a j)).choose_spec u)

private def horProj (f : MulAut (V I)) : Vec I →+ Vec I where
  toFun u := (f (ofAdd (u,0))).toAdd.1
  map_zero' := congrArg (fun y : V I => y.toAdd.1) (map_one f)
  map_add' u v := by
    have he : ofAdd ((u+v), (0:F)) = ofAdd (u,0) * ofAdd (v,0) :=
      congrArg ofAdd (Prod.ext rfl (zero_add _).symm)
    rw [he,map_mul]
    rfl

private def endProj (f : MulAut (V I)) : Vec I →+ F where
  toFun u := (f (ofAdd (u,0))).toAdd.2
  map_zero' := congrArg (fun y : V I => y.toAdd.2) (map_one f)
  map_add' u v := by
    have he : ofAdd ((u+v), (0:F)) = ofAdd (u,0) * ofAdd (v,0) :=
      congrArg ofAdd (Prod.ext rfl (zero_add _).symm)
    rw [he,map_mul]
    rfl

private theorem project (f : MulAut (V I)) (hf : f b = b) (v : V I) :
    f v = ofAdd (horProj f v.toAdd.1, endProj f v.toAdd.1 + v.toAdd.2) := by
  have he : v = ofAdd (v.toAdd.1,(0:F)) * ofAdd (line v.toAdd.2) := by
    apply toAdd.injective
    change v.toAdd = (v.toAdd.1 + 0, 0 + v.toAdd.2)
    rw [add_zero,zero_add]
  have hb : f (ofAdd (line v.toAdd.2)) = ofAdd (line v.toAdd.2) := by
    rcases Start.binary v.toAdd.2 with h|h
    · rw [h]; exact map_one _
    · rw [h]; exact hf
  conv => lhs; rw [he,map_mul,hb]
  apply toAdd.injective
  exact Prod.ext (add_zero _) rfl

theorem parabolic_exists (f : MulAut (V I)) (hf : f b = b) :
    ∃ p : Parabolic I, natural I p = f := by
  have hfi : f.symm b = b := f.injective ((f.apply_symm_apply b).trans hf.symm)
  obtain ⟨m,hm⟩ := matrix_repr (horProj f)
  obtain ⟨n,hn⟩ := matrix_repr (horProj f.symm)
  have hmn : m*n = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have he := f.apply_symm_apply (ofAdd (Pi.single j 1,(0:F)))
    rw [project f hf, project f.symm hfi] at he
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, ← hn, ← hm]
    exact congrArg (fun u : V I => u.toAdd.1) he
  have hnm : n*m = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have he := f.symm_apply_apply (ofAdd (Pi.single j 1,(0:F)))
    rw [project f.symm hfi, project f hf] at he
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, ← hm, ← hn]
    exact congrArg (fun u : V I => u.toAdd.1) he
  let k : G₂ I := ⟨m,n,hmn,hnm⟩
  let a : Vec I →+ Vec I :=
    { toFun := act k⁻¹
      map_zero' := by simp [act]
      map_add' := act_add _ }
  obtain ⟨w,hw⟩ := row_repr ((endProj f).comp a)
  have hw' (u : Vec I) : endProj f u = ∑ j, w j * act k u j := by
    have he := hw (act k u)
    change endProj f (act k⁻¹ (act k u)) = _ at he
    rwa [← act_mul,inv_mul_cancel,act_one] at he
  refine ⟨⟨ofAdd w,k⟩, ?_⟩
  apply MulEquiv.ext
  intro v
  rw [Natural.formula,project f hf,hm,hw']
  rfl

end Parabolic

section Characters

private theorem char_z (f : PGroup →* Two) : f PGroup.z = 1 := by
  obtain ⟨p,q,h⟩ := PGroup.involution.2.2
  rw [← h,map_mul,map_mul,map_mul,map_inv,map_inv,mul_comm (f p) (f q),
    mul_assoc _ (f p),mul_inv_cancel,mul_one,mul_inv_cancel]

private def shearFn (f : PGroup →* Two) (p : PGroup) : PGroup := p * zz (f p).toAdd

private theorem shear_twice (f : PGroup →* Two) (p : PGroup) : shearFn f (shearFn f p) = p := by
  have hz (s : F) : f (zz s) = 1 := by
    rcases Start.binary s with rfl | rfl <;> simp [char_z]
  unfold shearFn
  rw [map_mul, hz, mul_one, mul_assoc, ← zz_add, CharTwo.add_self_eq_zero,
      zz_zero, mul_one]

private def fromChar (f : PGroup →* Two) : MulAut PGroup where
  toFun := shearFn f
  invFun := shearFn f
  left_inv := shear_twice f
  right_inv := shear_twice f
  map_mul' p q := by
    unfold shearFn
    rw [map_mul]
    change p*q * zz ((f p).toAdd + (f q).toAdd) = _
    rw [zz_add, mul_assoc, ← mul_assoc q, Subgroup.mem_center_iff.mp (zz_center _) q]
    simp only [mul_assoc]

theorem char_exists (f : PGroup →* Two) : ∃ c : D, ∀ p, ev p c = f p := by
  let m := PGroup.autEquiv.symm (fromChar f)
  have h : m ∈ XGroup.D := by
    apply (PGroup.marked m).mp
    unfold m
    rw [MulEquiv.apply_symm_apply, PGroup.mem_shears]
    intro p
    change p * zz (f p).toAdd = p ∨ p * zz (f p).toAdd = p * PGroup.z
    rcases Start.binary (f p).toAdd with h | h <;> simp [h]
  refine ⟨⟨m,h⟩,?_⟩
  intro p
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := p)
  change p * zz (value p ⟨m,h⟩).toAdd = _
  rw [← eval_eq]
  exact DFunLike.congr_fun (PGroup.autEquiv.apply_symm_apply (fromChar f)) p

theorem eval_exists (f : PGroup →* U) : ∃ v, eval v = f := by
  let F' (j : I) : PGroup →* Two := MonoidHom.mk' (fun p => ofAdd ((f p).toAdd j))
    (fun p q => by rw [map_mul]; rfl)
  refine ⟨fun j => (char_exists (F' j)).choose,?_⟩
  apply MonoidHom.ext
  intro p
  apply toAdd.injective
  exact funext (fun j => congrArg toAdd ((char_exists (F' j)).choose_spec p))

end Characters

end Tower.SeedIso
end

-- SeedIso
/-! # Identification of the initial automorphism group -/
noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Natural Subgroup

theorem snd_exists (g : Γ) : ∃ m : XGroup, ∀ p, PGroup.autEquiv m p = (g (inc p)).2 := by
  let f := (MonoidHom.snd U PGroup).comp (g.toMonoidHom.comp (MonoidHom.inr U PGroup))
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro p hp
    have h : g (inc p) ∈ center Hseed := (central _).mpr (Or.inl hp)
    have hc : g.symm (g (inc p)) ∈ center Hseed := (centerCongr g.symm ⟨_,h⟩).property
    rw [g.symm_apply_apply] at hc
    rcases (central _).mp hc with h1|h1
    · exact h1
    · change p = PGroup.z at h1
      subst p
      have hz : g (inc PGroup.z) = inc PGroup.z := by
        change g (1,PGroup.z) = (1,PGroup.z)
        rw [← C_b, ← C_action, Start.fixes]
      exact (PGroup.involution.1 ((congrArg Prod.snd hz.symm).trans hp)).elim
  let a : MulAut PGroup := MulEquiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
  exact ⟨PGroup.autEquiv.symm a, fun p => DFunLike.congr_fun (PGroup.autEquiv.apply_symm_apply a) p⟩

theorem ext_seed {a g : Γ} (hc : σ a = σ g) (hp : ∀ p, a (inc p) = g (inc p)) : a = g := by
  apply MulEquiv.ext
  intro h
  have he : h = inc h.2 * C (hor h.1) := by
    change h = (1*h.1,h.2*zz 0)
    rw [zz_zero,mul_one,one_mul]
  rw [he,map_mul,map_mul,hp,← C_action,← C_action,hc]

theorem realize_surj : Function.Surjective realize := by
  intro g
  obtain ⟨a,ha⟩ := parabolic_exists _ (Start.fixes g)
  obtain ⟨m,hm⟩ := snd_exists g
  let f := (MonoidHom.fst U PGroup).comp (g.toMonoidHom.comp (MonoidHom.inr U PGroup))
  obtain ⟨v,hv⟩ := eval_exists (f.comp (PGroup.autEquiv m).symm.toMonoidHom)
  let t : T := ⟨⟨v,m⟩,a⟩
  refine ⟨t,ext_seed ((realize_action t).trans ha) ?_⟩
  intro p
  change run t (inc p) = _
  rw [run_inc]
  change (eval v (PGroup.autEquiv m p), PGroup.autEquiv m p) = _
  rw [hv, MonoidHom.comp_apply]
  refine Prod.ext ?_ (hm p)
  change f ((PGroup.autEquiv m).symm (PGroup.autEquiv m p)) = f p
  rw [MulEquiv.symm_apply_apply]

theorem ev_mask (p : PGroup) (s : F) :
    (ev p (mask s z)).toAdd = if parity (inc p) then s else 0 := by
  rcases Start.binary s with rfl|rfl
  · simp [mask]
  rw [show mask 1 z = z by simp [mask]]
  apply zz_inj
  apply mul_left_cancel (a := p)
  change p * zz (value p z).toAdd = _
  rw [← eval_eq]
  have hh : Start.twist b (inc p) = (1, PGroup.autEquiv XGroup.z p) :=
    DFunLike.congr_fun Start.i_b (inc p)
  unfold Start.twist at hh
  rw [C_b] at hh
  cases hp : parity (inc p) <;> rw [hp] at hh
  · rw [if_neg (by decide : false ≠ true), zz_zero, mul_one]
    exact congrArg Prod.snd hh.symm
  · rw [if_pos rfl, zz_one, mem_center_iff.mp ((PGroup.mem_center _).mpr (Or.inr rfl)) p]
    exact congrArg Prod.snd hh.symm

theorem eval_mask (v : V I) (p : PGroup) :
    eval (fun j => mask (v.toAdd.1 j) z) p =
      if parity (inc p) then ofAdd v.toAdd.1 else 1 := by
  apply toAdd.injective
  funext j
  change (ev p (mask (v.toAdd.1 j) z)).toAdd = _
  rw [ev_mask]
  cases parity (inc p) <;> rfl

theorem realize_i (v : V I) : realize (Marked.i d₀ z v) = Start.i v := by
  apply ext_seed
  · rw [realize_action, Marked.i_trivial, i_trivial]
  intro p
  change run (Marked.i d₀ z v) (inc p) = Start.twist v (inc p)
  rw [run_inc]
  unfold vecAct
  rw [Marked.i_vec, Marked.i_mid]
  have hy : PGroup.autEquiv (d₀.j (mask v.toAdd.2 z)) p =
      p * zz (if parity (inc p) then v.toAdd.2 else 0) := by
    rw [← ev_mask]
    exact eval_eq p _
  rw [hy]
  dsimp only
  rw [map_mul,eval_zz,mul_one,eval_mask]
  unfold Start.twist
  cases parity (inc p)
  · rw [if_neg (by decide : false ≠ true), if_neg (by decide : false ≠ true),
        if_neg (by decide : false ≠ true), zz_zero, mul_one]
    rfl
  · rw [if_pos rfl, if_pos rfl, if_pos rfl, mem_center_iff.mp (zz_center _) p]
    change (ofAdd v.toAdd.1, zz v.toAdd.2*p) =
      (ofAdd v.toAdd.1 * 1, zz v.toAdd.2*p)
    rw [mul_one]

/-- The initial identification in the direction from Γ to the group built
from the marked pair (X,D). -/
def iso : Γ ≃* T := (MulEquiv.ofBijective realize ⟨realize_inj, realize_surj⟩).symm

theorem iso_action (g : Γ) : Natural.onTotal I d₀ (iso g) = σ g := by
  rw [← realize_action]
  exact congrArg σ (iso.symm_apply_apply g)

theorem iso_i (v : V I) : iso (Start.i v) = Marked.i d₀ z v :=
  by
    rw [← realize_i]
    exact iso.apply_symm_apply _

theorem iso_i_coords (u : Vec I) (s : F) :
    iso (Start.i (ofAdd (u,s))) =
      (⟨⟨fun j => mask (u j) z, d₀.j (mask s z)⟩,1⟩ : T) := iso_i _

/-- The initial block now has the same form as an arbitrary marked total group. -/
def block : Iteration.Block 0 where
  Γ := T
  σ := Natural.onTotal I d₀
  input := Marked.input d₀ z 4 d_inj d_nonzero d_center d_comm (by decide) le_rfl
  linear := mat d₀
  inj := mat_injective d₀

def initialIso : Start.block.H ≃* block.H := by
  change Graph.H 4 σ ≃* Graph.H 4 (Natural.onTotal I d₀)
  apply SemidirectProduct.congr (MulEquiv.refl _) iso
  intro g
  apply MulEquiv.ext
  intro v
  funext j
  change σ g (v j) = Natural.onTotal I d₀ (iso g) (v j)
  rw [iso_action]

/-- Initialization of the recurrence, with the marked pair (X,D) in the
first term and the genuine group U × P as the variable starting factor. -/
def init : F4 Hseed ≃* block.H := Start.init.trans initialIso

end Tower.SeedIso
end

-- FirstLink
/-! # The first marked stabilizer -/
noncomputable section
namespace Tower.Aux
open Construction Natural Extend Subgroup

/-- Both auxiliary groups are trivial at index zero. -/
def trivialY : Datum Unit Unit where
  exp _ := rfl
  ρ := 1
  j := 1
  equiv _ _ := rfl
  trivial _ := rfl

theorem trivialGood : Good trivialY where
  inj := fun _ _ _ => Subsingleton.elim _ _
  cent := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro u _
    exact Subsingleton.elim _ _
  coinv := by
    intro g _
    apply MonoidHom.ext
    intro u
    rw [Subsingleton.elim u 1, map_one, map_one]
  inner := by
    intro g _
    exact ⟨1,MulEquiv.ext fun _ => Subsingleton.elim _ _⟩

theorem seedValid : Valid SeedIso.d₀ SeedIso.z :=
  ⟨SeedIso.d_inj,SeedIso.d_nonzero,SeedIso.d_center,SeedIso.d_comm⟩

namespace Initial

def mapPlane : Coef Unit →* SeedIso.D where
  toFun s := ⟨markD s.1, by rw [← markD_range]; exact ⟨s.1,rfl⟩⟩
  map_one' := Subtype.ext (map_one markD)
  map_mul' s r := Subtype.ext (map_mul markD s.1 r.1)

theorem mapPlane_bijective : Function.Bijective mapPlane := by
  constructor
  · intro u v h
    exact Prod.ext (markD_inj (congrArg Subtype.val h)) (Subsingleton.elim _ _)
  · intro v
    have h : v.val ∈ markD.range := by rw [markD_range]; exact v.property
    obtain ⟨s,hs⟩ := h
    exact ⟨(s,1),Subtype.ext hs⟩

/-- In the binary plane the first generator represents de and the second z. -/
def plane : Coef Unit ≃* SeedIso.D := MulEquiv.ofBijective mapPlane mapPlane_bijective

theorem plane_val (s : Coef Unit) : SeedIso.d₀.j (plane s) = markD s.1 := rfl

theorem line : plane.symm SeedIso.z = (f,1) := by
  apply plane.symm_apply_eq.mpr
  rfl

theorem d_range : SeedIso.d₀.j.range = XGroup.D := XGroup.D.range_subtype

def stabilizer : Model.stabilizer SeedIso.d₀.j ≃* autStab XGroup.D where
  toFun m := ⟨m.val, fun x => by rw [← d_range]; exact m.property x⟩
  invFun m := ⟨m.val, fun x => by rw [d_range]; exact m.property x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Make the one extra binary coordinate explicit. -/
def sides : XGroup × XGroup.CTwo ≃* ((XGroup × Unit) × E 1) where
  toFun x := ((x.1,1), fun _ => x.2)
  invFun x := (x.1.1,x.2 0)
  left_inv _ := rfl
  right_inv x := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
    (funext fun _ => congrArg x.2 (Subsingleton.elim _ _))
  map_mul' _ _ := rfl

def η : Model.L SeedIso.d₀.j ≃* ((XGroup × Unit) × E 1) :=
  (((Model.restrictEquiv SeedIso.d_inj).trans stabilizer).trans
    XGroup.recurringEquiv.symm).trans sides

theorem recover (m : Model.L SeedIso.d₀.j) :
    (XGroup.recurringEquiv (sides.symm (η m))).val = m.val.2 := by
  unfold η
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  rfl

theorem conj_plane (s : S) :
    MulAut.conj (markD s) = (XGroup.recurringEquiv (zpow s.1,1)).val := by
  change MulAut.conj (dpow s.1 * zpow s.2) = _
  have hz : MulAut.conj (zpow s.2) = 1 := by
    apply MulEquiv.ext
    intro x
    rw [MulAut.conj_apply, ← mem_center_iff.mp (zpow_cent s.2) x,
      mul_inv_cancel_right, MulAut.one_apply]
  rw [map_mul, hz, mul_one]
  rcases cases₂ s.1 with h|h
  · rw [h, map_one, map_one, map_one]
    exact (congrArg Subtype.val (map_one XGroup.recurringEquiv)).symm
  · rw [h]
    exact XGroup.recurring_z.symm

theorem inner (c : SeedIso.D) :
    η (Recover.inner SeedIso.d₀ c) = ((dQ trivialY).j (plane.symm c), 1) := by
  obtain ⟨s,rfl⟩ := plane.surjective c
  rw [MulEquiv.symm_apply_apply]
  apply sides.symm.injective
  apply XGroup.recurringEquiv.injective
  apply Subtype.ext
  rw [recover]
  exact conj_plane s.1

theorem act_plane (x : XGroup) (ε : XGroup.CTwo) (s : S) :
    (XGroup.recurringEquiv (x, ε)).val (markD s) = markD (rho (alpha x) s) := by
  have ht : (XGroup.recurringEquiv (x, ε)).val (markD t) = markD (rho (alpha x) t) := by
    rw [markD_t, (XGroup.recurring_action_D x ε).2]
    change _ = markD (rho (if Core.α x.val then bit else 1) t)
    cases Core.α x.val <;> rfl
  have hf : (XGroup.recurringEquiv (x, ε)).val (markD f) = markD (rho (alpha x) f) := by
    rw [markD_f, (XGroup.recurring_action_D x ε).1]
    change _ = markD (rho (if Core.α x.val then bit else 1) f)
    cases Core.α x.val <;> rfl
  obtain ⟨a,b⟩ := s
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl
  · change (XGroup.recurringEquiv _).val (markD 1) = markD (rho _ 1)
    rw [map_one,map_one,map_one,map_one]
  · exact hf
  · exact ht
  · change (XGroup.recurringEquiv _).val (markD (t*f)) = markD (rho _ (t*f))
    rw [map_mul, map_mul, map_mul, map_mul, ht, hf]

theorem act (m : Model.L SeedIso.d₀.j) (c : SeedIso.D) :
    plane.symm (m.val.1 c) = (dQ trivialY).ρ (η m).1 (plane.symm c) := by
  obtain ⟨s,rfl⟩ := plane.surjective c
  rw [MulEquiv.symm_apply_apply]
  apply plane.injective
  apply SeedIso.d_inj
  rw [MulEquiv.apply_symm_apply,← m.property,← recover, plane_val, plane_val]
  exact act_plane (η m).1.1 ((η m).2 0) s.1

theorem shears (m : Model.L SeedIso.d₀.j) :
    (∀ x, m.val.2 x * x⁻¹ ∈ center XGroup) ↔ (η m).1.1 ∈ XGroup.D ∧ (η m).1.2 = 1 := by
  rw [← mem_centralShears, ← recover, and_iff_left (Subsingleton.elim (η m).1.2 1)]
  exact XGroup.recurring_shears (η m).1.1 ((η m).2 0)

end Initial

/-- The initial stabilizer has one extra binary factor. In its action
on the old plane, the new middle matrix entry controls the transvection. -/
def firstLink : Link SeedIso.d₀ SeedIso.z trivialY 1 where
  η := Initial.η
  ℓ := Initial.plane.symm
  line := Initial.line
  inner := Initial.inner
  act := Initial.act
  shears := Initial.shears

end Tower.Aux
end

-- Product
/-! # Products of factors with distinguished normal subgroups -/
namespace Tower.Product
open Subgroup

/-- Data needed from an individual affine or dihedral factor. -/
structure Factor (p : ℕ) (G : Type) [Group G] where
  T : Subgroup G
  normal : T.Normal
  pgroup : IsPGroup p T
  self : Subgroup.centralizer (T : Set G) = T
  centerless : Subgroup.center G = ⊥
  χ : G → Bool
  unit : χ 1 = false
  product : ∀ x y, χ (x*y) = (χ x ^^ χ y)
  fixed : ∀ (σ : MulAut G) x, χ (σ x) = χ x
  lift : G
  dual : χ lift = true
  generate : Subgroup.closure ({lift} ∪ {x : G | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤

section OnePrime
variable {p q : ℕ} {G : Type} [Group G] (d : Factor p G)

theorem Factor.comm {x y : G} (hx : x ∈ d.T) (hy : y ∈ d.T) :
    x*y = y*x := by
  apply mem_centralizer_iff.mp (show y ∈ Subgroup.centralizer (d.T : Set G) from d.self.symm ▸ hy)
  exact hx

/-- A self-centralizing normal p-subgroup excludes every other prime
from the set of nontrivial normal prime-power subgroups. -/
theorem Factor.other_prime (d : Factor p G) [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    Split.TrivialCore q G := by
  intro H hn hp
  have hd := IsPGroup.disjoint_of_ne p q h d.T H d.pgroup hp
  apply (eq_bot_iff_forall H).mpr
  intro x hx
  refine disjoint_def.mp hd ?_ hx
  rw [← d.self, mem_centralizer_iff]
  intro t ht
  exact (commute_of_normal_of_disjoint _ _ d.normal hn hd t x ht hx).eq
end OnePrime

section Product
variable {ι : Type} [DecidableEq ι] {p : ι → ℕ} {F : ι → Type} [∀ i, Group (F i)]
variable (d : ∀ i, Factor (p i) (F i))

/-- The embedded translation group of coordinate i. -/
def translations (i : ι) : Subgroup (∀ i, F i) :=
  (d i).T.map (MonoidHom.mulSingle F i)

theorem translations_normal (i : ι) : (translations d i).Normal := by
  constructor
  rintro _ ⟨t,ht,rfl⟩ x
  refine ⟨x i * t * (x i)⁻¹, (d i).normal.conj_mem t ht (x i), ?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne h]

theorem translations_pgroup (i : ι) : IsPGroup (p i) (translations d i) :=
  (d i).pgroup.map _

theorem centralizer_at (i : ι) (x : ∀ i, F i)
    (hx : x ∈ Subgroup.centralizer (translations d i : Set (∀ i, F i))) :
    x i ∈ (d i).T := by
  rw [← (d i).self, mem_centralizer_iff]
  intro t ht
  have he := mem_centralizer_iff.mp hx _ (mem_map_of_mem (MonoidHom.mulSingle F i) ht)
  simpa using congrFun he i

theorem centralizer_abelian (x y : ∀ i, F i)
    (hx : ∀ i, x ∈ Subgroup.centralizer (translations d i : Set (∀ i, F i)))
    (hy : ∀ i, y ∈ Subgroup.centralizer (translations d i : Set (∀ i, F i))) :
    x*y = y*x := funext fun i =>
  (d i).comm (centralizer_at d i x (hx i)) (centralizer_at d i y (hy i))

include d in
theorem centerless : center (∀ i, F i) = ⊥ := by
  apply (eq_bot_iff_forall _).mpr
  intro x hx
  funext i
  apply mem_bot.mp
  rw [← (d i).centerless, mem_center_iff]
  intro y
  simpa using congrFun (mem_center_iff.mp hx (Pi.mulSingle i y)) i

private theorem commute_single {i : ι} {x : ∀ i, F i} (hx : x i = 1) (y : F i) :
    Pi.mulSingle (M := F) i y * x = x * Pi.mulSingle i y := by
  funext j
  by_cases h : j = i
  · subst j
    simp [hx]
  · simp [Pi.mulSingle_eq_of_ne h]

variable (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)

include d prime inj

/-- Characteristicity is needed only in the following weaker form.
The image of an element of the i-th translation group is supported at i. -/
theorem supported (α : MulAut (∀ i, F i)) {i j : ι} (h : j ≠ i)
    {t : F i} (ht : t ∈ (d i).T) : α (Pi.mulSingle i t) j = 1 := by
  have : Fact (p i).Prime := ⟨prime i⟩
  have : Fact (p j).Prime := ⟨prime j⟩
  let g := (Pi.evalMonoidHom F j).comp α.toMonoidHom
  have hg : Function.Surjective g := by
    intro a
    refine ⟨α.symm (Pi.mulSingle j a), ?_⟩
    change α (α.symm _) j = a
    rw [α.apply_symm_apply, Pi.mulSingle_eq_same]
  have hb := (d j).other_prime (show p j ≠ p i from fun eq => h (inj eq))
    _ ((translations_normal d i).map g hg) ((translations_pgroup d i).map g)
  have hx := mem_map_of_mem g
    (show Pi.mulSingle i t ∈ translations d i from
      mem_map_of_mem (MonoidHom.mulSingle F i) ht)
  rw [hb, mem_bot] at hx
  exact hx

/-- Every element supported away from i maps in coordinate i into Tᵢ.
We first use the inverse automorphism on Tᵢ and then apply α. -/
theorem off_in_T (α : MulAut (∀ i, F i)) {i : ι} {x : ∀ i, F i} (hx : x i = 1) :
    α x i ∈ (d i).T := by
  rw [← (d i).self, mem_centralizer_iff]
  intro t ht
  have he : α.symm (Pi.mulSingle i t) * x = x * α.symm (Pi.mulSingle i t) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [hx]
    · rw [Pi.mul_apply, Pi.mul_apply, supported d prime inj α.symm h ht, one_mul, mul_one]
  have eh := congrArg α he
  rw [map_mul, map_mul, α.apply_symm_apply] at eh
  simpa using congrFun eh i

/-- Consequently the off-diagonal image commutes with all off-diagonal
images. It also commutes with the image of the i-th factor. -/
theorem off_eq_one (α : MulAut (∀ i, F i)) {i : ι} {x : ∀ i, F i} (hx : x i = 1) :
    α x i = 1 := by
  apply mem_bot.mp
  rw [← (d i).centerless, mem_center_iff]
  intro a
  obtain ⟨z,hz⟩ := α.surjective (Pi.mulSingle i a)
  let u := Pi.mulSingle (M := F) i (z i)
  let v := u⁻¹ * z
  have hv : v i = 1 := by simp [v,u]
  have hu : α u i * α x i = α x i * α u i := by
    have he := congrArg α (commute_single hx (z i))
    rw [map_mul, map_mul] at he
    exact congrFun he i
  have hv' := (d i).comm (off_in_T d prime inj α hv) (off_in_T d prime inj α hx)
  have ha : α u i * α v i = a := by
    rw [← Pi.mul_apply, ← map_mul, show u*v = z by simp [v], hz, Pi.mulSingle_eq_same]
  rw [← ha, mul_assoc, hv', ← mul_assoc, hu, mul_assoc]

theorem coordinate (α : MulAut (∀ i, F i)) (i : ι) (x : ∀ i, F i) :
    α x i = α (Pi.mulSingle i (x i)) i := by
  let y := Pi.mulSingle (M := F) i (x i)
  have h : (x * y⁻¹) i = 1 := by simp [y]
  have hh := off_eq_one d prime inj α h
  rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, mul_inv_eq_one] at hh
  exact hh

/-- The induced automorphism of one coordinate. -/
def restriction (d : ∀ i, Factor (p i) (F i)) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (α : MulAut (∀ i, F i)) (i : ι) : MulAut (F i) where
  toFun x := α (Pi.mulSingle i x) i
  invFun x := α.symm (Pi.mulSingle i x) i
  left_inv x := by
    dsimp only
    rw [← coordinate d prime inj α.symm i (α (Pi.mulSingle i x)), α.symm_apply_apply,
      Pi.mulSingle_eq_same]
  right_inv x := by
    dsimp only
    rw [← coordinate d prime inj α i (α.symm (Pi.mulSingle i x)), α.apply_symm_apply,
      Pi.mulSingle_eq_same]
  map_mul' x y := by rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply]

/-- Every automorphism acts coordinatewise, and all coordinatewise
automorphisms occur. No finiteness assumption on the index set is needed. -/
def automorphisms (d : ∀ i, Factor (p i) (F i)) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) :
    MulAut (∀ i, F i) ≃* (∀ i, MulAut (F i)) where
  toFun α i := restriction d prime inj α i
  invFun σ := MulEquiv.piCongrRight σ
  left_inv α := by
    apply MulEquiv.ext
    intro x
    funext i
    exact (coordinate d prime inj α i x).symm
  right_inv σ := by
    funext i
    apply MulEquiv.ext
    intro x
    change σ i (Pi.mulSingle (M := F) i x i) = σ i x
    rw [Pi.mulSingle_eq_same]
  map_mul' α β := by
    funext i
    apply MulEquiv.ext
    intro x
    exact coordinate d prime inj α i (β (Pi.mulSingle i x))
end Product

section Generation
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p : ι → ℕ}
  {F : ι → Type} [∀ i, Group (F i)] (d : ∀ i, Factor (p i) (F i))

def lift (i : ι) : ∀ j, F j := Pi.mulSingle i (d i).lift

/-- A lift on each coordinate together with all odd-order elements
generates the full product. -/
theorem generate : Subgroup.closure
    (Set.range (lift d) ∪ {x : ∀ i, F i | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤ := by
  let H := Subgroup.closure
    (Set.range (lift d) ∪ {x : ∀ i, F i | ∃ n : ℕ, x^(2*n+1) = 1})
  have hi (i : ι) : ⊤ ≤ H.comap (MonoidHom.mulSingle F i) := by
    rw [← (d i).generate, Subgroup.closure_le]
    rintro y (hy | ⟨n,hy⟩)
    · change y = (d i).lift at hy
      subst y
      exact Subgroup.subset_closure (Or.inl ⟨i,rfl⟩)
    · apply Subgroup.subset_closure
      right
      refine ⟨n, ?_⟩
      change (MonoidHom.mulSingle F i y) ^ (2*n+1) = 1
      rw [← map_pow, hy, map_one]
  apply top_unique
  intro x _
  rw [← Finset.noncommProd_mulSingle x]
  apply H.noncommProd_mem
  intro i _
  exact hi i (mem_top (x i))
end Generation

section Four
variable {p : Fin 4 → ℕ} {F : Fin 4 → Type} [∀ i, Group (F i)]
  (d : ∀ i, Factor (p i) (F i)) (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)

/-- Four binary characters on a product of four factors. -/
def basis : Split.BinaryBasis (∀ i, F i) where
  χ i x := (d i).χ (x i)
  unit i := (d i).unit
  product i x y := (d i).product (x i) (y i)
  fixed i σ x := by
    rw [coordinate d prime inj σ i x]
    exact (d i).fixed (restriction d prime inj σ i) (x i)
  lifts := lift d
  dual i j := by
    by_cases h : i = j
    · subst j
      simp [lift, (d i).dual]
    · simp [lift, (d i).unit, h]
  generate := generate d

variable {K : Fin 4 → Type} [∀ i, Group (K i)]
  (κ : ∀ i, K i ≃* MulAut (F i))

/-- The product of the given component automorphism calculations. -/
def identify : MulAut (∀ i, F i) ≃* (∀ i, K i) :=
  (automorphisms d prime inj).trans (MulEquiv.piCongrRight fun i => (κ i).symm)

/-- Application to the product decomposition of the tower. -/
noncomputable def split {A : Type} [Group A]
    (ht : ∀ i, Split.TrivialCore (p i) A) (h₂ : ∀ z : center A, z^2 = 1) :
    MulAut ((∀ i, F i) × A) ≃* ((∀ i, K i) × F4 A) :=
  Split.splitWithCores p (translations d) (translations_normal d)
    (translations_pgroup d) (centralizer_abelian d) (centerless d)
    (basis d prime inj) (identify d prime inj κ) ht h₂

/-- The same calculation, bundled in the form used by the iteration theorem. -/
def fixed : Iteration.FixedFactor p (∀ i, F i) (∀ i, K i) where
  N := translations d
  normal := translations_normal d
  primary := translations_pgroup d
  commuting := centralizer_abelian d
  centerless := centerless d
  chars := basis d prime inj
  iso := identify d prime inj κ

/-- Assemble the fixed part of the iteration from the two lists of
factor data. The only assumptions about the initial variable group
are its 2-group property and the order and exponent of its center. -/
def start (dK : ∀ i, Factor (p i) (K i)) (later : ∀ i, K i ≃* MulAut (K i))
    (odd : ∀ i, Odd (p i)) (order : ∀ i, Nat.card (F i) ∣ Nat.card (K i))
    {A : Type} [Group A] (small : IsPGroup 2 A) (size : Nat.card (center A) = 32)
    (exp : ∀ z : center A, z^2 = 1) : Iteration.Start (∀ i, F i) (∀ i, K i) A where
  p := p
  prime := prime
  odd := odd
  first := fixed d prime inj κ
  later := fixed dK prime inj later
  order := by
    rw [Nat.card_pi, Nat.card_pi]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => order i)
  small := small
  size := size
  exp := exp

end Four
end Tower.Product

-- Affine
/-! # The affine and dihedral factors -/

noncomputable section
namespace Tower.Affine

open SemidirectProduct
variable {p : ℕ} [Fact p.Prime]

def action (C : Subgroup (ZMod p)ˣ) : C →* MulAut (Multiplicative (ZMod p)) :=
  ((MulAutMultiplicative (ZMod p)).symm.toMonoidHom.comp AddAut.mulLeft).comp C.subtype

abbrev G (C : Subgroup (ZMod p)ˣ) := Multiplicative (ZMod p) ⋊[action C] C

abbrev Full (p : ℕ) [Fact p.Prime] := G (⊤ : Subgroup (ZMod p)ˣ)
abbrev Signs (p : ℕ) := Subgroup.zpowers (-1 : (ZMod p)ˣ)
abbrev Dihedral (p : ℕ) [Fact p.Prime] := G (Signs p)

variable {C : Subgroup (ZMod p)ˣ}

/-- Translation and scalar coordinates. -/
def v (x : G C) : ZMod p := x.left.toAdd
def a (x : G C) : ZMod p := x.right.val

def T (C : Subgroup (ZMod p)ˣ) (t : ZMod p) : G C := ⟨Multiplicative.ofAdd t, 1⟩
def S (c : C) : G C := ⟨1, c⟩

@[simp] theorem v_one : v (1 : G C) = 0 := rfl
@[simp] theorem a_one : a (1 : G C) = 1 := rfl
@[simp] theorem v_mul (x y : G C) : v (x * y) = v x + a x * v y := rfl
@[simp] theorem a_mul (x y : G C) : a (x * y) = a x * a y := rfl
@[simp] theorem v_T (t : ZMod p) : v (T C t) = t := rfl
@[simp] theorem a_T (t : ZMod p) : a (T C t) = 1 := rfl
@[simp] theorem v_S (c : C) : v (S c) = 0 := rfl
@[simp] theorem a_S (c : C) : a (S c) = (c.val : ZMod p) := rfl

theorem ga_ext {x y : G C} (hv : v x = v y) (ha : a x = a y) : x = y :=
  SemidirectProduct.ext hv (Subtype.ext (Units.ext ha))

theorem a_ne_zero (x : G C) : a x ≠ 0 := x.right.val.ne_zero

theorem scalar_exists (hC : C ≠ ⊥) : ∃ c : C, (c.val : ZMod p) ≠ 1 := by
  have : Nontrivial C := (C.nontrivial_iff_ne_bot).mpr hC
  obtain ⟨c,hc⟩ := exists_ne (1 : C)
  exact ⟨c, fun h => hc (Subtype.ext (Units.ext h))⟩

theorem T_add (t u : ZMod p) : T C (t + u) = T C t * T C u := by
  apply ga_ext <;> simp

theorem T_decomp (x : G C) : T C (v x) * S x.right = x := by
  apply ga_ext <;> simp
  rfl

theorem conjugate_T (x : G C) (t : ZMod p) :
    x * T C t = T C (a x * t) * x := by
  apply ga_ext <;> simp [add_comm]

def trans (C : Subgroup (ZMod p)ˣ) : Subgroup (G C) :=
  (rightHom : G C →* C).ker

instance trans_normal (C : Subgroup (ZMod p)ˣ) : (trans C).Normal := by
  unfold trans
  infer_instance

theorem trans_iff (x : G C) : x ∈ trans C ↔ a x = 1 :=
  ⟨fun h => congrArg (fun u : C => (u.val : ZMod p)) (show x.right = 1 from h),
   fun h => show x.right = 1 from Subtype.ext (Units.ext h)⟩

theorem trans_pgroup (C : Subgroup (ZMod p)ˣ) : IsPGroup p (trans C) := by
  have h : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])
  unfold trans
  rw [← range_inl_eq_ker_rightHom]
  exact h.of_surjective _ (MonoidHom.rangeRestrict_surjective _)

theorem centralizer_trans (C : Subgroup (ZMod p)ˣ) :
    Subgroup.centralizer (trans C : Set (G C)) = trans C := by
  apply Subgroup.ext
  intro x
  rw [Subgroup.mem_centralizer_iff, trans_iff]
  constructor
  · intro h
    have hv := congrArg v (h (T C 1) ((trans_iff _).mpr rfl))
    simpa [add_comm] using hv.symm
  · intro h y hy
    have hy' := (trans_iff y).mp hy
    apply ga_ext <;> simp [hy', h, add_comm]

theorem centerless (hC : C ≠ ⊥) : Subgroup.center (G C) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hc := Subgroup.mem_center_iff.mp hx
  have ha : x ∈ trans C := by
    rw [← centralizer_trans, Subgroup.mem_centralizer_iff]
    exact fun y _ => hc y
  obtain ⟨c,hc'⟩ := scalar_exists hC
  have hv := congrArg v (hc (S c))
  simp at hv
  apply ga_ext
  · by_cases h : v x = 0
    · exact h
    · exact (hc' ((mul_eq_right₀ h).mp hv)).elim
  · exact (trans_iff _).mp ha

/-- Every homomorphism to an abelian group kills translations. -/
theorem kill_T (hC : C ≠ ⊥) {A : Type*} [CommGroup A] (f : G C →* A) (t : ZMod p) :
    f (T C t) = 1 := by
  obtain ⟨c,hc⟩ := scalar_exists hC
  have hne : a (S c) - 1 ≠ 0 := sub_ne_zero.mpr hc
  let u := t / (a (S c) - 1)
  have he : a (S c) * u = t + u := by
    have hu : (a (S c) - 1) * u = t := mul_div_cancel₀ _ hne
    rw [sub_mul, one_mul] at hu
    exact sub_eq_iff_eq_add.mp hu
  have heq := congrArg f (conjugate_T (S c) u)
  rw [he, T_add, map_mul, map_mul, map_mul, mul_comm (f (S c))] at heq
  apply mul_right_cancel (b := f (T C u))
  rw [one_mul]
  exact (mul_right_cancel heq).symm

theorem aut_trans (hC : C ≠ ⊥) (f : MulAut (G C)) (t : ZMod p) : a (f (T C t)) = 1 := by
  apply (trans_iff _).mp
  exact kill_T hC (rightHom.comp f.toMonoidHom) t

/-- Restriction to the characteristic translation subgroup is scalar. -/
theorem aut_scalar (hC : C ≠ ⊥) (f : MulAut (G C)) (t : ZMod p) :
    v (f (T C t)) = v (f (T C 1)) * t := by
  let F : ZMod p →+ ZMod p := AddMonoidHom.mk' (fun x => v (f (T C x))) (by
    intro x y
    rw [T_add, map_mul, v_mul, aut_trans hC, one_mul])
  change F t = F 1 * t
  rw [mul_comm, ← t.intCast_zmod_cast, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]

theorem aut_scalar_ne (hC : C ≠ ⊥) (f : MulAut (G C)) : v (f (T C 1)) ≠ 0 := by
  intro hv
  have heq : f (T C 1) = f 1 := by
    rw [map_one]
    exact ga_ext hv (aut_trans hC _ _)
  exact one_ne_zero (α := ZMod p) (congrArg v (f.injective heq))

theorem aut_a (hC : C ≠ ⊥) (f : MulAut (G C)) (x : G C) : a (f x) = a x := by
  have h := congrArg (fun y => v (f y)) (conjugate_T x 1)
  rw [map_mul, map_mul, v_mul, v_mul, aut_trans hC, one_mul, mul_one,
      aut_scalar hC f (a x), add_comm _ (v (f x))] at h
  apply mul_right_cancel₀ (aut_scalar_ne hC f)
  rw [mul_comm (a x)]
  exact add_left_cancel h

theorem aut_right (hC : C ≠ ⊥) (f : MulAut (G C)) (x : G C) : (f x).right = x.right :=
  Subtype.ext (Units.ext (aut_a hC f x))

/-- Conjugation in the affine group, restricted to the chosen subgroup. -/
def act (g : Full p) (x : G C) : G C :=
  ⟨Multiplicative.ofAdd (a g * v x + (1 - a x) * v g), x.right⟩

@[simp] theorem act_a (g : Full p) (x : G C) : a (act g x) = a x := rfl
@[simp] theorem act_v (g : Full p) (x : G C) :
    v (act g x) = a g * v x + (1 - a x) * v g := rfl

theorem act_identity (x : G C) : act (1 : Full p) x = x := by
  apply ga_ext <;> simp

theorem act_comp (g h : Full p) (x : G C) : act (g * h) x = act g (act h x) := by
  apply ga_ext <;> simp
  ring

theorem act_mul (g : Full p) (x y : G C) : act g (x * y) = act g x * act g y := by
  apply ga_ext <;> simp
  ring

def autHom (C : Subgroup (ZMod p)ˣ) : Full p →* MulAut (G C) where
  toFun g :=
    { toFun := act g
      invFun := act g⁻¹
      left_inv := fun x => by rw [← act_comp, inv_mul_cancel, act_identity]
      right_inv := fun x => by rw [← act_comp, mul_inv_cancel, act_identity]
      map_mul' := act_mul g }
  map_one' := MulEquiv.ext fun x => act_identity x
  map_mul' g h := MulEquiv.ext fun x => act_comp g h x

theorem aut_inj (hC : C ≠ ⊥) : Function.Injective (autHom C) := by
  intro g h he
  have h' (x : G C) : a g * v x + (1 - a x) * v g = a h * v x + (1 - a x) * v h :=
    congrArg (fun f : MulAut (G C) => v (f x)) he
  obtain ⟨c,hc⟩ := scalar_exists hC
  apply ga_ext
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hc.symm)
    simpa using h' (S c)
  · simpa using h' (T C 1)

theorem aut_surj (hC : C ≠ ⊥) : Function.Surjective (autHom C) := by
  intro f
  obtain ⟨c,hc⟩ := scalar_exists hC
  let b := v (f (S c)) / (1 - a (S c))
  have hb : (1 - a (S c)) * b = v (f (S c)) := mul_div_cancel₀ _ (sub_ne_zero.mpr hc.symm)
  let d := Units.mk0 _ (aut_scalar_ne hC f)
  let g : Full p := ⟨Multiplicative.ofAdd b, ⟨d, Subgroup.mem_top _⟩⟩
  have vS (r : C) : v (f (S r)) = (1 - a (S r)) * b := by
    have hcomm : S c * S r = S r * S c := by
      apply ga_ext <;> simp [mul_comm]
    have h := congrArg (fun x => v (f x)) hcomm
    rw [map_mul, map_mul, v_mul, v_mul, aut_a hC, aut_a hC, ← hb] at h
    apply mul_left_cancel₀ (show 1 - a (S c) ≠ 0 from sub_ne_zero.mpr hc.symm)
    calc
      _ = (v (f (S r)) + a (S r) * ((1 - a (S c)) * b)) -
          a (S c) * v (f (S r)) - a (S r) * ((1 - a (S c)) * b) := by ring
      _ = _ := by rw [← h]; ring
  refine ⟨g, MulEquiv.ext fun x => ?_⟩
  change act g x = f x
  apply ga_ext
  · rw [act_v]
    have hde := congrArg (fun y => v (f y)) (T_decomp x)
    rw [map_mul, v_mul, aut_trans hC, aut_scalar hC, one_mul, vS] at hde
    exact hde
  · rw [act_a, aut_a hC]

/-- All automorphisms arise by conjugation by a unique full affine transformation. -/
def autEquiv (C : Subgroup (ZMod p)ˣ) (hC : C ≠ ⊥) : Full p ≃* MulAut (G C) :=
  MulEquiv.ofBijective (autHom C) ⟨aut_inj hC, aut_surj hC⟩

instance finite_G (C : Subgroup (ZMod p)ˣ) : Finite (G C) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem card_G (C : Subgroup (ZMod p)ˣ) : Nat.card (G C) = p * Nat.card C := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem card_units_top (p : ℕ) [Fact p.Prime] :
    Nat.card (⊤ : Subgroup (ZMod p)ˣ) = p - 1 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_units, Nat.card_zmod]

theorem card_full (p : ℕ) [Fact p.Prime] : Nat.card (Full p) = p * (p - 1) := by
  rw [card_G, card_units_top]

theorem card_signs (hp : Odd p) : Nat.card (Signs p) = 2 := by
  have hp' := (Fact.out : p.Prime).two_le
  obtain ⟨k,hk⟩ := hp
  have : Fact (2 < p) := ⟨by omega⟩
  rw [Nat.card_zpowers]
  apply orderOf_eq_prime
  · simp
  · intro h
    exact ZMod.neg_one_ne_one (n := p) (congrArg Units.val h)

theorem card_dihedral (hp : Odd p) : Nat.card (Dihedral p) = p * 2 := by
  rw [card_G, card_signs hp]

theorem ne_bot (h : 2 ∣ Nat.card C) : C ≠ ⊥ := by
  intro hc
  rw [hc, Subgroup.card_bot] at h
  exact absurd h (by decide)

theorem full_even (hp : Odd p) : 2 ∣ Nat.card (⊤ : Subgroup (ZMod p)ˣ) := by
  rw [card_units_top]
  obtain ⟨k,hk⟩ := hp
  exact ⟨k, by omega⟩

theorem signs_even (hp : Odd p) : 2 ∣ Nat.card (Signs p) := by
  rw [card_signs hp]

def fullEquiv (hp : Odd p) : Full p ≃* MulAut (Full p) :=
  autEquiv _ (ne_bot (full_even hp))

def signEquiv (hp : Odd p) : Full p ≃* MulAut (Dihedral p) :=
  autEquiv _ (ne_bot (signs_even hp))

/-! ## The invariant character and its lift -/

def cyclic (C : Subgroup (ZMod p)ˣ) : Multiplicative (ZMod (Nat.card C)) ≃* C :=
  zmodCyclicMulEquiv inferInstance

def gen (C : Subgroup (ZMod p)ˣ) : C :=
  cyclic C (Multiplicative.ofAdd 1)

theorem gen_zpow (c : C) : ∃ k : ℤ, gen C ^ k = c := by
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective ((cyclic C).symm c).toAdd
  refine ⟨k, ?_⟩
  rw [gen, ← map_zpow, ← ofAdd_zsmul, zsmul_one, hk]
  exact (cyclic C).apply_symm_apply c

def residue (h : 2 ∣ Nat.card C) (c : C) : ZMod 2 :=
  ZMod.castHom h (ZMod 2) ((cyclic C).symm c).toAdd

theorem residue_mul (h : 2 ∣ Nat.card C) (c d : C) :
    residue h (c * d) = residue h c + residue h d := by
  unfold residue
  rw [map_mul, ← map_add]
  rfl

def χ (h : 2 ∣ Nat.card C) (x : G C) : Bool := residue h x.right == 1

theorem χ_one (h : 2 ∣ Nat.card C) : χ h 1 = false := by
  have h₀ : residue h 1 = 0 := by
    unfold residue
    rw [map_one]
    exact map_zero _
  change (residue h 1 == 1) = false
  rw [h₀]
  decide

theorem χ_mul (h : 2 ∣ Nat.card C) (x y : G C) :
    χ h (x * y) = (χ h x ^^ χ h y) := by
  unfold χ
  rw [mul_right, residue_mul]
  exact (show ∀ r s : ZMod 2, ((r + s) == 1) = ((r == 1) ^^ (s == 1))
         from by decide) _ _

theorem χ_gen (h : 2 ∣ Nat.card C) : χ h (S (gen C)) = true := by
  change (residue h (gen C) == 1) = true
  unfold residue gen
  rw [MulEquiv.symm_apply_apply]
  change ((ZMod.castHom h (ZMod 2)) 1 == 1) = true
  rw [map_one]
  decide

theorem T_pow (t : ZMod p) : (T C t) ^ p = 1 := by
  have he : (Multiplicative.ofAdd t) ^ p = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  change (inl (Multiplicative.ofAdd t) : G C) ^ p = 1
  rw [← map_pow, he, map_one]

theorem generate (C : Subgroup (ZMod p)ˣ) (hp : Odd p) :
    Subgroup.closure ({S (gen C)} ∪ {x : G C | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  rw [← T_decomp x]
  apply Subgroup.mul_mem
  · apply Subgroup.subset_closure
    right
    obtain ⟨k,hk⟩ := hp
    exact ⟨k, by rw [← hk, T_pow]⟩
  · obtain ⟨k,hk⟩ := gen_zpow x.right
    rw [← hk]
    change (inr (gen C ^ k) : G C) ∈ _
    rw [map_zpow]
    apply Subgroup.zpow_mem
    exact Subgroup.subset_closure (Or.inl rfl)

def factor (C : Subgroup (ZMod p)ˣ) (hp : Odd p) (hC : 2 ∣ Nat.card C) :
    Tower.Product.Factor p (G C) where
  T := trans C
  normal := trans_normal C
  pgroup := trans_pgroup C
  self := centralizer_trans C
  centerless := centerless (ne_bot hC)
  χ := χ hC
  unit := χ_one hC
  product := χ_mul hC
  fixed := by intro f x; unfold χ; rw [aut_right (ne_bot hC)]
  lift := S (gen C)
  dual := χ_gen hC
  generate := generate C hp

def fullFactor (hp : Odd p) : Tower.Product.Factor p (Full p) :=
  factor _ hp (full_even hp)

def signFactor (hp : Odd p) : Tower.Product.Factor p (Dihedral p) :=
  factor _ hp (signs_even hp)
end Affine
end Tower
end

-- AffineStart
/-! # 构造起始群并验证四个因子的分解条件。 -/

noncomputable section
namespace Tower.Affine

def degrees : Fin 4 → ℕ := ![3, 5, 7, 11]

theorem degrees_prime : ∀ i, (degrees i).Prime := by decide

theorem degrees_odd : ∀ i, Odd (degrees i) := by
  intro i
  exact (degrees_prime i).odd_of_ne_two
    ((show ∀ j, degrees j ≠ 2 from by decide) i)

theorem degrees_inj : Function.Injective degrees := by
  intro i j h
  exact (show ∀ k l, degrees k = degrees l → k = l from by decide) i j h

instance prime_degree (i : Fin 4) : Fact (degrees i).Prime := ⟨degrees_prime i⟩

abbrev K₀ := ∀ i : Fin 4, Dihedral (degrees i)
abbrev K := ∀ i : Fin 4, Full (degrees i)
abbrev G₀ := K₀ × Start.Hseed

theorem card_K₀ : Nat.card K₀ = 18480 := by
  rw [Nat.card_pi, Fin.prod_univ_four]
  rw [card_dihedral (degrees_odd 0), card_dihedral (degrees_odd 1),
      card_dihedral (degrees_odd 2), card_dihedral (degrees_odd 3)]
  decide

theorem card_K : Nat.card K = 554400 := by
  rw [Nat.card_pi, Fin.prod_univ_four]
  simp only [card_full]
  decide

theorem card_G₀ : Nat.card G₀ = 9461760 := by
  rw [Nat.card_prod, card_K₀, Start.card_Hseed]

/- The fixed factors in the first step and all later steps. -/
set_option maxHeartbeats 4000000 in
def start : Iteration.Start K₀ K Start.Hseed :=
  Product.start (F := fun i => Dihedral (degrees i)) (K := fun i => Full (degrees i))
    (fun i => signFactor (degrees_odd i)) degrees_prime degrees_inj
    (fun i => signEquiv (degrees_odd i))
    (fun i => fullFactor (degrees_odd i))
    (fun i => fullEquiv (degrees_odd i)) degrees_odd
    (fun i => by
      rw [card_dihedral (degrees_odd i), card_full]
      apply Nat.mul_dvd_mul_left
      have h := full_even (degrees_odd i)
      rwa [card_units_top] at h)
    Start.two_group Start.card_center Start.center_exponent
end Affine
end Tower
end

-- Divergence
/-! # 组合初始数据和归纳步骤，构造每一层的坐标群。 -/
noncomputable section
namespace Tower.Proof
open Aux Iteration Extend Construction Natural
open Tower.Affine

structure State (m : ℕ) where
  Q : Type
  R : Type
  Y : Type
  H : Type
  [gQ : Group Q]
  [gR : CommGroup R]
  [gY : Group Y]
  [gH : CommGroup H]
  [finQ : Finite Q]
  [finR : Finite R]
  [finY : Finite Y]
  [finH : Finite H]
  q : Datum Q R
  y : Datum Y H
  z : R
  valid : Valid q z
  good : Good y
  chars : (Y →* C₂) ≃* E m
  link : Link q z y (extra m)

instance {m : ℕ} (a : State m) : Group a.Q := a.gQ
instance {m : ℕ} (a : State m) : Finite a.Q := a.finQ
instance {m : ℕ} (a : State m) : CommGroup a.R := a.gR
instance {m : ℕ} (a : State m) : Finite a.R := a.finR
instance {m : ℕ} (a : State m) : Group a.Y := a.gY
instance {m : ℕ} (a : State m) : Finite a.Y := a.finY
instance {m : ℕ} (a : State m) : CommGroup a.H := a.gH
instance {m : ℕ} (a : State m) : Finite a.H := a.finH

local instance finiteSDP {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {φ : B →* MulAut A} : Finite (A ⋊[φ] B) :=
  Finite.of_equiv (A × B) SemidirectProduct.equivProd.symm

set_option maxHeartbeats 4000000 in
def initial : State 0 where
  Q := XGroup
  R := SeedIso.D
  Y := Unit
  H := Unit
  q := SeedIso.d₀
  y := trivialY
  z := SeedIso.z
  valid := seedValid
  good := trivialGood
  chars := {
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := by
      intro x
      apply MonoidHom.ext
      intro u
      have h : u = 1 := Subsingleton.elim _ _
      rw [h]; exact (map_one x).symm
    right_inv := fun v => funext fun j => Fin.elim0 j
    map_mul' := fun _ _ => (one_mul _).symm }
  link := firstLink

set_option maxHeartbeats 4000000 in
def advance {m : ℕ} (s : State m) : State (m+1) where
  Q := Qnext s.y (Fin (dim m))
  R := Coef (Hnext (Fin (dim m)))
  Y := Ynext s.y (Fin (dim m))
  H := Hnext (Fin (dim m))
  q := nextQ s.y _
  y := nextY s.y _
  z := (f,1)
  valid := nextValid s.good (dim_ge m)
  good := good_nextY s.good (dim_ge m)
  chars := nextY_rank s.good (dim_ge m) s.chars
  link := nextLink s.good (dim_ge m)
    ((MulEquiv.prodCongr (MulEquiv.refl C₂) s.chars).trans (prepend_bit m))

def states : ∀ m, State m
  | 0 => initial
  | m+1 => advance (states m)

set_option maxHeartbeats 4000000 in
def recurrence : Iteration.Recurrence Start.Hseed where
  data i := (states i).valid.block i
  init := SeedIso.init
  next i := Link.advance (m := i) (states i).link (states i).valid

end Tower.Proof
end

namespace Tower.Limit
open OMA.S_mo_311696

variable (G : GrpCat.{0})

/-- 把所有层放在不交并中，使相邻层间的共轭成为一个自映射。 -/
def advance (a : Σ n : ℕ, stage G n) : Σ n : ℕ, stage G n :=
  ⟨a.1 + 1, OMA.S_mo_311696.next G a.1 a.2⟩

/-- 与给定轨道相交的性质在每条生成关系的两端相同。 -/
def meets (a : Σ n : ℕ, stage G n) : omegaStage G → Prop :=
  Quot.lift (fun b => ∃ i j : ℕ, (advance G)^[i] a = (advance G)^[j] b) (by
    rintro _ _ ⟨n, g, rfl, rfl⟩
    let b : Σ n : ℕ, stage G n := ⟨n, g⟩
    change (∃ i j, (advance G)^[i] a = (advance G)^[j] b) =
      (∃ i j, (advance G)^[i] a = (advance G)^[j] (advance G b))
    apply propext
    constructor
    · rintro ⟨i, j, h⟩
      refine ⟨i+1, j, ?_⟩
      rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply']
    · rintro ⟨i, j, h⟩
      refine ⟨i, j+1, ?_⟩
      rw [Function.iterate_succ_apply, h])

theorem level (a : Σ n : ℕ, stage G n) (i : ℕ) :
    ((advance G)^[i] a).1 = a.1 + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg Nat.succ ih

variable {L : Type} [Group L]

/-- 无中心子群的元素在任意有限次共轭后仍然彼此可分。 -/
theorem persist (hz : Subgroup.center L = ⊥) (i : ℕ) {n : ℕ}
    (e : L →* stage G n) (he : Function.Injective e) :
    Function.Injective (fun x => (advance G)^[i] ⟨n, e x⟩) := by
  induction i generalizing n with
  | zero =>
    intro x y h
    exact he (eq_of_heq (Sigma.mk.inj h).2)
  | succ i ih =>
    let e' := (OMA.S_mo_311696.next G n).comp e
    have he' : Function.Injective e' := by
      apply (injective_iff_map_eq_one e').mpr
      intro x hx
      have hc : x ∈ Subgroup.center L := by
        apply Subgroup.mem_center_iff.mpr
        intro y
        have hx' : MulAut.conj (e x) = 1 := hx
        have h := DFunLike.congr_fun hx' (e y)
        change e x * e y * (e x)⁻¹ = e y at h
        apply he
        rw [map_mul, map_mul]
        exact (mul_inv_eq_iff_eq_mul.mp h).symm
      rwa [hz, Subgroup.mem_bot] at hc
    intro x y h
    simp only [Function.iterate_succ_apply] at h
    exact ih e' he' h

def point (n : ℕ) (x : stage G n) : omegaStage G := Quot.mk _ ⟨n, x⟩

/-- 同一层中两点的轨道相交时，它们走过的步数相等。 -/
theorem intoLimit (hz : Subgroup.center L = ⊥) {n : ℕ}
    (e : L →* stage G n) (he : Function.Injective e) :
    Function.Injective (fun x => point G n (e x)) := by
  intro x y h
  change point G n (e x) = point G n (e y) at h
  have hm : meets G ⟨n, e x⟩ (point G n (e y)) := by
    rw [← h]
    exact ⟨0, 0, rfl⟩
  obtain ⟨i, j, hij⟩ := hm
  have t := congrArg Sigma.fst hij
  rw [level, level] at t
  have : i = j := Nat.add_left_cancel t
  subst j
  exact persist G hz i e he hij
end Tower.Limit

namespace Tower.Limit
open OMA.S_mo_311696 Cohom
open Iteration (dim)

/-- 固定第 t 列，分别用下标小于 t 的行作初等变换。 -/
theorem many (t d : ℕ) (ht : t < d) :
    ∃ f : Fin t → G₂ (Fin d), Function.Injective f := by
  let j : Fin d := ⟨t, ht⟩
  let row : Fin t → Fin d := fun i => ⟨i.val, i.isLt.trans ht⟩
  have ne (i : Fin t) : row i ≠ j :=
    fun h => i.isLt.ne (congrArg Fin.val h)
  refine ⟨fun i => tr (row i) j (ne i), ?_⟩
  intro x y h
  by_contra hn
  have hne : row x ≠ row y := by
    intro e
    have hval := congrArg Fin.val e
    exact hn (Fin.ext hval)
  have hh := congrArg (fun g : G₂ (Fin d) => act g (fun _ => 1) (row x)) h
  change act (tr (row x) j (ne x)) (fun _ => 1) (row x) =
    act (tr (row y) j (ne y)) (fun _ => 1) (row x) at hh
  rw [tr_act, tr_act, if_pos rfl, if_neg hne] at hh
  exact one_ne_zero (add_left_cancel hh)

/-- 维度无界的二元一般线性群嵌入各层，给出极限中任意大的有限集。 -/
theorem infinite_of_blocks (G : GrpCat.{0}) (K : Type) [Group K]
    (D : ∀ i, Iteration.Block i)
    (align : ∀ i, stage G (i+1) ≃* (K × (D i).H)) :
    Infinite (omegaStage G) := by
  apply not_finite_iff_infinite.mp
  intro hfin
  let t := Nat.card (omegaStage G) + 1
  let i := t + 3
  have hd : dim i = 4 + (t+1) := rfl
  obtain ⟨f, hf⟩ := many t (dim i) (by omega)
  let b : G₂ (Fin (dim i)) →* (D i).H := SemidirectProduct.inr.comp (D i).linear
  have hb : Function.Injective b := SemidirectProduct.inr_injective.comp (D i).inj
  let e := (align i).symm.toMonoidHom.comp ((MonoidHom.inr K (D i).H).comp b)
  have he : Function.Injective e := by
    intro x y h
    exact hb (congrArg Prod.snd ((align i).symm.injective h))
  have hc := Cohom.center_eq_bot (ι := Fin (dim i)) (by rw [Fintype.card_fin, hd]; omega)
  have bound := Nat.card_le_card_of_injective _ ((intoLimit G hc e he).comp hf)
  rw [Nat.card_fin] at bound
  exact Nat.not_succ_le_self _ bound

end Tower.Limit

theorem OMA.solution : type_of% @OMA.S_mo_311696.main := by
  refine ⟨GrpCat.of Tower.Affine.G₀, inferInstance, ?_⟩
  exact Tower.Limit.infinite_of_blocks _ Tower.Affine.K Tower.Proof.recurrence.data
    (fun i => Tower.Iteration.identify Tower.Affine.start Tower.Proof.recurrence (i+1))
