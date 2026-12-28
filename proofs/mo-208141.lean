import OMAStatements.S_mo_208141

/-!
先允许所有在 p 以外非分歧的有限 Galois p 扩张。对每一层 L 证明两个估计。

* 基域上取值于阶 p 群的特征至多有 p² 个，故可同时选取两个拓扑生成元。
* 在 L 上可以得到至少 p^([L : Base] + 1) 个取值于阶 p 群的特征。

第二个估计达到自由群的 Schreier 界，因而可逐层提升到任意有限 p 群。
取有限 Heisenberg 群得到阶任意大的交换子，再在题设的二步幂零商中用
p 进幂构造坐标。两个算术估计分别处理 p = 2 和奇素数。
-/

open OMA.S_mo_208141
open scoped commutatorElement
noncomputable section
namespace GaussianTower

abbrev Ω := AlgebraicClosure Base
abbrev Γ := Ω ≃ₐ[Base] Ω

theorem galois (p : ℕ) : IsGalois Base (heisenbergField p) := by
  unfold heisenbergField
  rw [sSup_eq_iSup']
  refine isGalois_iff.mpr ⟨inferInstance, ?_⟩
  exact IntermediateField.normal_iSup _ _ _ (h := fun i => i.property.2.1.to_normal)

instance normal (p : ℕ) : Normal Base (heisenbergField p) := (galois p).to_normal

abbrev res (L : OMA.S_mo_208141.Subfield) [Normal Base L] : Γ →* (L ≃ₐ[Base] L) :=
  AlgEquiv.restrictNormalHom L

lemma ker_iff {p : ℕ} {H : Subgroup Γ} :
    H ≤ (res (heisenbergField p)).ker ↔
    ∀ L, ∀ h : Admissible p L, H ≤ (@res L h.2.1.to_normal).ker := by
  unfold res
  simp_rw [IntermediateField.restrictNormalHom_ker, ← IntermediateField.le_iff_le,
    heisenbergField, sSup_le_iff]
  rfl

theorem class_two (p : ℕ) :
    (⊤ : Subgroup ((heisenbergField p) ≃ₐ[Base] (heisenbergField p))).lowerCentralSeries 2 = ⊥ := by
  have h : (⊤ : Subgroup Γ).lowerCentralSeries 2 ≤ (res (heisenbergField p)).ker := by
    apply ker_iff.mpr
    intro L hL
    have := hL.2.1
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective Ω)]
    exact hL.2.2.2.1
  rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective Ω)] at h
  exact h

abbrev GalH (p : ℕ) := (heisenbergField p) ≃ₐ[Base] (heisenbergField p)

variable {p : ℕ} [Fact p.Prime]

lemma pow_cont {G : Type*} [Group G] [TopologicalSpace G]
    (g : G) (h : ∃ n : ℕ, g ^ (p ^ n) = 1) :
    ∃ f : ℤ_[p] → G, Continuous f ∧ ∀ n : ℕ, f n = g ^ n := by
  obtain ⟨k, hk⟩ := h
  let f := fun x : ℤ_[p] => g ^ (PadicInt.toZModPow k x).val
  refine ⟨f, continuous_iff_continuousAt.mpr (fun x => ?_), fun n => ?_⟩
  · apply Filter.EventuallyEq.continuousAt (y := f x)
    have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    filter_upwards [Metric.ball_mem_nhds x (show 0 < (p : ℝ) ^ (-(k : ℤ)) by positivity)]
      with y hy
    have hy' : y - x ∈ RingHom.ker (PadicInt.toZModPow k) := by
      rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hy'
    simp only [f, hy']
  · apply pow_eq_pow_of_modEq _ hk
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, map_natCast]

lemma gal_powers (g : GalH p) :
    ∃ f : ℤ_[p] → GalH p, Continuous f ∧ ∀ n : ℕ, f n = g ^ n := by
  obtain ⟨a, rfl⟩ := (show Function.Surjective (res (heisenbergField p)) from
    AlgEquiv.restrictNormalHom_surjective Ω) g
  let D := closure (Set.range fun n : ℕ => ((n : ℤ_[p]), a ^ n))
  have hd : IsClosed D := isClosed_closure
  have : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
  let π : D → ℤ_[p] := fun x => x.val.1
  let v : D → GalH p := fun x => res (heisenbergField p) x.val.2
  have hc : Continuous π := continuous_fst.comp continuous_subtype_val
  have hv : Continuous v := (InfiniteGalois.restrictNormalHom_continuous _).comp
    (continuous_snd.comp continuous_subtype_val)
  let pt : ℕ → D := fun n => ⟨(_, _), subset_closure ⟨n, rfl⟩⟩
  have hs : Function.Surjective π := by
    intro z
    apply PadicInt.denseRange_natCast.induction_on (p := fun z => z ∈ Set.range π) z
      (isCompact_range hc).isClosed
    exact fun n => ⟨pt n, rfl⟩
  have he : ∀ x y : D, π x = π y → v x = v y := by
    intro x y hxy
    rw [← div_eq_one]
    change res (heisenbergField p) x.val.2 / res (heisenbergField p) y.val.2 = 1
    rw [← map_div, ← MonoidHom.mem_ker, ← Subgroup.zpowers_le, ker_iff]
    intro L hL
    have := hL.2.1
    obtain ⟨f, hf, fn⟩ := pow_cont (p := p) (res L a) (hL.2.2.1 _)
    have hD : D ⊆ {t : ℤ_[p] × Γ | res L t.2 = f t.1} := by
      apply closure_minimal _ (isClosed_eq
        ((InfiniteGalois.restrictNormalHom_continuous _).comp continuous_snd)
        (hf.comp continuous_fst))
      rintro _ ⟨n, rfl⟩
      exact (map_pow (res L) a n).trans (fn n).symm
    have ht (z : D) : res L z.val.2 = f (π z) := hD z.property
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_div, ht, ht, hxy, div_eq_one]
  let s := Function.surjInv hs
  have he' : (v ∘ s) ∘ π = v := funext fun x => he _ _ (Function.surjInv_eq hs _)
  refine ⟨v ∘ s, ?_, fun n => ?_⟩
  · rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff, he']
    exact hv
  · exact (congrFun he' (pt n)).trans (map_pow (res (heisenbergField p)) a n)

section Powers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {a b c : G}

structure Powers (p : ℕ) [Fact p.Prime] (a : G) where
  f : ℤ_[p] → G
  cont : Continuous f
  nat : ∀ n : ℕ, f n = a ^ n

namespace Powers

variable (A : Powers p a) (B : Powers p b) (C : Powers p c)

omit [IsTopologicalGroup G] [T2Space G] in
@[simp] lemma zero : A.f 0 = 1 := by simpa using A.nat 0
omit [IsTopologicalGroup G] [T2Space G] in
@[simp] lemma one : A.f 1 = a := by simpa using A.nat 1

lemma add (x y : ℤ_[p]) : A.f (x + y) = A.f x * A.f y := by
  apply isClosed_property2 PadicInt.denseRange_natCast _ _ x y
  · exact isClosed_eq (A.cont.comp (continuous_fst.add continuous_snd))
      ((A.cont.comp continuous_fst).mul (A.cont.comp continuous_snd))
  · intro m n
    rw [← Nat.cast_add, A.nat, A.nat, A.nat, pow_add]

lemma eq_zero_of_infinite (h : ∀ n : ℕ, a ^ (p ^ n) ≠ 1)
    {x : ℤ_[p]} (hx : A.f x = 1) : x = 0 := by
  by_contra hn
  have hz (y : ℤ_[p]) : A.f (y * x) = 1 := by
    refine PadicInt.denseRange_natCast.induction_on y ?_ ?_
    · exact isClosed_eq (A.cont.comp (continuous_id.mul continuous_const)) continuous_const
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, A.add, ih, hx, one_mul]
  have ht := hz (↑(PadicInt.unitCoeff hn)⁻¹)
  conv at ht => lhs; rhs; rhs; rw [PadicInt.unitCoeff_spec hn]
  rw [← mul_assoc, Units.inv_mul, one_mul, ← Nat.cast_pow,
    A.nat] at ht
  exact h _ ht

lemma central (h : c ∈ Subgroup.center G) (x : ℤ_[p]) (g : G) :
    Commute (C.f x) g := by
  change C.f x * g = g * C.f x
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq (C.cont.mul continuous_const) (continuous_const.mul C.cont)
  intro n
  rw [C.nat]
  exact (Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem h n) g).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
lemma switch_nat (hc : c ∈ Subgroup.center G) (h : a * b = b * a * c) (m n : ℕ) :
    a ^ m * b ^ n = b ^ n * a ^ m * c ^ (m * n) := by
  have hc' (g : G) : Commute c g := (Subgroup.mem_center_iff.mp hc g).symm
  have ha (r : ℕ) : a ^ r * b = b * a ^ r * c ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_assoc, h, ← mul_assoc, ← mul_assoc, ih,
        ((hc' a).pow_left r).right_comm, pow_succ]
      simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, ((hc' b).pow_left _).right_comm,
      mul_assoc (b ^ n), ha, ← mul_assoc, ← mul_assoc, mul_assoc,
      Nat.mul_succ, pow_add, (Commute.pow_pow (Commute.refl c) m (m * n)).eq]

lemma switch (hc : c ∈ Subgroup.center G) (h : a * b = b * a * c) (x y : ℤ_[p]) :
    A.f x * B.f y = B.f y * A.f x * C.f (x * y) := by
  apply isClosed_property2 PadicInt.denseRange_natCast _ _ x y
  · exact isClosed_eq ((A.cont.comp continuous_fst).mul (B.cont.comp continuous_snd))
      (((B.cont.comp continuous_snd).mul (A.cont.comp continuous_fst)).mul
        (C.cont.comp (continuous_fst.mul continuous_snd)))
  · intro m n
    rw [← Nat.cast_mul, A.nat, B.nat, C.nat, switch_nat hc h]

def word (u : Coordinates p) : G := B.f u.2.1 * A.f u.1 * C.f u.2.2

lemma word_mul (hc : c ∈ Subgroup.center G) (h : a * b = b * a * c) (u v : Coordinates p) :
    word A B C (matrixProduct u v) = word A B C u * word A B C v := by
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨x',y',z'⟩
  simp only [matrixProduct, word, A.add, B.add, C.add]
  conv_rhs =>
    rw [mul_assoc (B.f y * A.f x), (C.central hc z _).eq]
    simp only [← mul_assoc]
    rw [mul_assoc (B.f y) (A.f x) (B.f y'), switch A B C hc h]
    simp only [← mul_assoc]
    rw [(C.central hc (x * y') (A.f x')).right_comm, (C.central hc (x * y') (C.f z')).right_comm,
      (C.central hc (x * y') (C.f z)).right_comm, (C.central hc z' (C.f z)).right_comm]
  simp only [mul_assoc]

lemma word_ker (hc : c ∈ Subgroup.center G) (h : a * b = b * a * c)
    (hi : ∀ n : ℕ, c ^ (p ^ n) ≠ 1) (u : Coordinates p) (hu : word A B C u = 1) :
    u = (0,0,0) := by
  rcases u with ⟨x,y,z⟩
  change B.f y * A.f x * C.f z = 1 at hu
  have hxy : B.f y * A.f x = (C.f z)⁻¹ := eq_inv_of_mul_eq_one_left hu
  have hx : x = 0 := by
    have e : Commute (B.f y * A.f x) (B.f 1) := by rw [hxy]; exact (C.central hc z _).inv_left
    have t := e.eq
    rw [mul_assoc, switch A B C hc h, mul_one, ← mul_assoc,
      ← mul_assoc, (show Commute (B.f y) (B.f 1) by
        change B.f y * B.f 1 = B.f 1 * B.f y
        rw [← B.add, add_comm, B.add]).eq] at t
    apply C.eq_zero_of_infinite hi
    apply mul_left_cancel (a := B.f 1 * (B.f y * A.f x))
    simpa only [mul_assoc, mul_one] using t
  subst x
  rw [A.zero, mul_one] at hxy hu
  have hy : y = 0 := by
    have e : Commute (A.f 1) (B.f y) := by rw [hxy]; exact (C.central hc z _).inv_left.symm
    have t := e.eq
    rw [switch A B C hc h, one_mul] at t
    exact C.eq_zero_of_infinite hi (mul_left_cancel (t.trans (mul_one _).symm))
  subst y
  rw [B.zero, one_mul] at hu
  rw [C.eq_zero_of_infinite hi hu]

lemma word_bijective (hc : c ∈ Subgroup.center G) (h : a * b = b * a * c)
    (hi : ∀ n : ℕ, c ^ (p ^ n) ≠ 1)
    (hd : (Subgroup.closure ({a,b} : Set G)).topologicalClosure = ⊤) :
    Function.Bijective (word A B C) := by
  let w := word A B C
  have hw : Continuous w := by
    unfold w word
    exact ((B.cont.comp continuous_snd.fst).mul (A.cont.comp continuous_fst)).mul
      (C.cont.comp continuous_snd.snd)
  have mul : ∀ u v : Coordinates p, w (matrixProduct u v) = w u * w v :=
    word_mul A B C hc h
  have wo : w (0,0,0) = 1 := by simp [w, word]
  let i : Coordinates p → Coordinates p := fun u => (-u.1,-u.2.1,u.1*u.2.1-u.2.2)
  have winv (u : Coordinates p) : w (i u) = (w u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← mul, show matrixProduct (i u) u = (0,0,0) by
      simp [matrixProduct, i], wo]
  constructor
  · intro u v huv
    have t := word_ker A B C hc h hi (matrixProduct (i u) v) (by
      change w _ = _
      rw [mul, winv, ← show w u = w v from huv, inv_mul_cancel])
    rcases u with ⟨x,y,z⟩
    rcases v with ⟨r,s,t'⟩
    simp only [matrixProduct, i, Prod.mk.injEq] at t
    have hr : r = x := by linear_combination t.1
    have hs : s = y := by linear_combination t.2.1
    subst r s
    have ht : t' = z := by linear_combination t.2.2
    rw [ht]
  · let R : Subgroup G := {
      carrier := Set.range w
      one_mem' := ⟨_, wo⟩
      mul_mem' := by rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨_, mul u v⟩
      inv_mem' := by rintro _ ⟨u,rfl⟩; exact ⟨_, winv u⟩ }
    have hR : Subgroup.closure ({a,b} : Set G) ≤ R := by
      apply (Subgroup.closure_le _).mpr
      rintro g (rfl | hg)
      · exact ⟨(1,0,0), by simp [w, word]⟩
      · rw [Set.mem_singleton_iff] at hg
        subst g
        exact ⟨(0,1,0), by simp [w, word]⟩
    have hr := Subgroup.topologicalClosure_minimal _ hR (isCompact_range hw).isClosed
    rw [hd] at hr
    exact fun g => hr (Subgroup.mem_top g)

end Powers
end Powers

theorem coordinates_of_generators (a b : GalH p)
    (hd : (Subgroup.closure ({a,b} : Set (GalH p))).topologicalClosure = ⊤)
    (hi : ∀ n : ℕ, ⁅a,b⁆ ^ (p ^ n) ≠ 1) :
    ∃ f : GalH p ≃ₜ Coordinates p, ∀ σ τ, f (σ * τ) = matrixProduct (f σ) (f τ) := by
  have hc : ⁅a,b⁆ ∈ Subgroup.center (GalH p) := by
    have h := class_two p
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_top_right_eq_bot_iff_le_center] at h
    exact h (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  have he : a * b = b * a * ⁅a,b⁆ := by
    rw [Subgroup.mem_center_iff.mp hc, commutatorElement_def]
    group
  obtain ⟨x, hx, hxn⟩ := gal_powers a
  obtain ⟨y, hy, hyn⟩ := gal_powers b
  obtain ⟨z, hz, hzn⟩ := gal_powers ⁅a,b⁆
  let A : Powers p a := ⟨x, hx, hxn⟩
  let B : Powers p b := ⟨y, hy, hyn⟩
  let C : Powers p ⁅a,b⁆ := ⟨z, hz, hzn⟩
  let e := Equiv.ofBijective _ (Powers.word_bijective A B C hc he hi hd)
  have hw : Continuous e := by
    change Continuous (Powers.word A B C)
    unfold Powers.word
    exact ((B.cont.comp continuous_snd.fst).mul (A.cont.comp continuous_fst)).mul
      (C.cont.comp continuous_snd.snd)
  let F := hw.homeoOfEquivCompactToT2
  refine ⟨F.symm, fun σ τ => F.injective ?_⟩
  have hf (u v) : F (matrixProduct u v) = F u * F v :=
    Powers.word_mul A B C hc he u v
  rw [hf, F.apply_symm_apply, F.apply_symm_apply, F.apply_symm_apply]

abbrev W := FreeGroup Bool
abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

section Count
variable {Q : Type*} [Group Q] [Finite Q]

/-- 用 Cayley 图的边标号计数。给核的一个特征配上每个顶点的一个值，
再记录单位元处的值和沿两个生成元的增量。 -/
theorem character_bound (r : W →* Q) (hs : Function.Surjective r) :
    Finite (r.ker →* Cp p) ∧ Nat.card (r.ker →* Cp p) ≤ p ^ (Nat.card Q + 1) := by
  let s := Function.surjInv hs
  have sec (q : Q) : r (s q) = q := Function.surjInv_eq hs q
  let k : W → r.ker := fun x => ⟨x * (s (r x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, sec, mul_inv_cancel]⟩
  have kk (x y : W) : k (x * y) = k x * k (s (r x) * y) := by
    apply Subtype.ext
    simp only [k, Subgroup.coe_mul, map_mul, sec]
    group
  let D := (r.ker →* Cp p) × (Q → Cp p)
  let v := fun (d : D) (x : W) => d.1 (k x) * d.2 (r x)
  let edge := fun (d : D) (q : Q) (i : Bool) =>
    d.1 (k (s q * FreeGroup.of i)) * d.2 (q * r (FreeGroup.of i)) / d.2 q
  have step (d : D) (x : W) (i : Bool) :
      v d (x * FreeGroup.of i) = v d x * edge d (r x) i := by
    simp only [v, edge, kk x (FreeGroup.of i), map_mul]
    simp only [mul_assoc, mul_div_cancel]
  let encode : D → Cp p × (Q → Bool → Cp p) := fun d => (v d 1, edge d)
  have hinj : Function.Injective encode := by
    intro d e h
    have h₀ : v d 1 = v e 1 := congrArg Prod.fst h
    have h₁ : edge d = edge e := congrArg Prod.snd h
    have he (x : W) : v d x = v e x := by
      have hx : x ∈ Subgroup.closure (Set.range (FreeGroup.of : Bool → W)) := by rw [FreeGroup.closure_range_of]; trivial
      induction hx using Subgroup.closure_induction_right with
      | one => exact h₀
      | mul_right x _ t ht ih =>
        obtain ⟨i,rfl⟩ := ht
        rw [step, step, h₁, ih]
      | mul_inv_cancel x _ t ht ih =>
        obtain ⟨i,rfl⟩ := ht
        apply mul_right_cancel (b := edge e (r (x * (FreeGroup.of i)⁻¹)) i)
        rw [← step e, ← h₁, ← step d, inv_mul_cancel_right, ih]
    have hk (q : Q) : k (s q) = 1 := Subtype.ext (by simp [k, sec])
    have hu : d.2 = e.2 := funext fun q => by simpa [v, hk, sec] using he (s q)
    refine Prod.ext (MonoidHom.ext fun a => ?_) hu
    have ha : k (a.val * s 1) = a := by
      apply Subtype.ext
      simp [k, sec, MonoidHom.mem_ker.mp a.property]
    simpa only [v, hu, ha, mul_left_inj] using he (a.val * s 1)
  have hf := Finite.of_injective encode hinj
  have hcard := Nat.card_le_card_of_injective encode hinj
  have hf' : Finite (r.ker →* Cp p) :=
    Finite.of_injective (fun a => (⟨a,1⟩ : D)) (fun _ _ h => congrArg Prod.fst h)
  have hp : Nat.card (Cp p) = p := by simp [Cp, Nat.card_eq_fintype_card]
  simp only [D, Nat.card_prod, Nat.card_fun, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card], hp] at hcard
  refine ⟨hf', le_of_mul_le_mul_right ?_ (show 0 < p ^ Nat.card Q from pow_pos (Fact.out : p.Prime).pos _)⟩
  rw [← pow_add, show Nat.card Q + 1 + Nat.card Q = 2 * Nat.card Q + 1 by omega,
    pow_succ', pow_mul]
  exact hcard
end Count

section Lifting
variable {Q T M : Type*} [Group Q] [Group T] [Group M] [Finite Q]

omit [Finite Q] in
lemma lift_factor {D : Type*} [Group D] (f : D →* M) (s : Function.Surjective f)
    (g : D →* Q) (h : f.ker ≤ g.ker) : ∃ l : M →* Q, l.comp f = g :=
  ⟨f.liftOfSurjective s ⟨g,h⟩, f.liftOfRightInverse_comp _ _ _⟩

/-- 核上的特征数达到 Schreier 上界时，所有阶为 p 的提升都通过这一层。 -/
lemma lift_step (g : W →* T) (N : Subgroup T) [N.Normal] (hn : Nat.card N = p)
    (h : W →* M)
    (r : W →* Q) (hr : Function.Surjective r) (hk : h.ker ≤ r.ker)
    (hrn : ∀ x, x ∈ r.ker ↔ g x ∈ N)
    (big : p ^ (Nat.card Q + 1) ≤ Nat.card ((r.ker.map h) →* Cp p)) :
    h.ker ≤ g.ker := by
  let u : r.ker →* r.ker.map h := (h.comp r.ker.subtype).codRestrict _ fun x =>
    ⟨x, x.property, rfl⟩
  have hu : Function.Surjective u := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  let pull := fun t : (r.ker.map h) →* Cp p => t.comp u
  have hinj : Function.Injective pull := by
    intro t t' ht
    exact MonoidHom.ext fun x => by
      obtain ⟨a,rfl⟩ := hu x
      exact DFunLike.congr_fun ht a
  have hfin := (character_bound (p := p) r hr).1
  have hbij := hinj.bijective_of_nat_card_le ((character_bound r hr).2.trans big)
  let e : N ≃* Cp p := mulEquivOfPrimeCardEq hn (by simp [Cp, Nat.card_eq_fintype_card])
  let j : r.ker →* N := (g.comp r.ker.subtype).codRestrict _ fun x => (hrn _).mp x.property
  obtain ⟨t,ht⟩ := hbij.2 (e.toMonoidHom.comp j)
  intro x hx
  let z : r.ker := ⟨x,hk hx⟩
  have hz : u z = 1 := Subtype.ext hx
  have hj : e (j z) = 1 := by
    change (e.toMonoidHom.comp j) z = 1
    rw [← ht]
    change t (u z) = 1
    rw [hz, map_one]
  exact congrArg Subtype.val (e.injective (hj.trans (map_one e).symm))

lemma central_prime [Finite T] [Nontrivial T] (h : IsPGroup p T) :
    ∃ (N : Subgroup T) (_ : N.Normal), Nat.card N = p ∧ Nat.card (T ⧸ N) < Nat.card T := by
  have hp : p.Prime := Fact.out
  have lt := (Subgroup.one_lt_card_iff_ne_bot _).mpr h.bot_lt_center.ne'
  obtain ⟨n,hn⟩ := (h.to_subgroup (Subgroup.center T)).exists_card_eq
  have hn' : 1 ≤ n := by
    by_contra! hx
    rw [show n = 0 by omega, pow_zero] at hn
    omega
  obtain ⟨N,hle,hc⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card hp h
    (show p ^ 1 ≤ Nat.card (Subgroup.center T) by rw [hn]; exact Nat.pow_le_pow_right hp.pos hn')
  rw [pow_one] at hc
  have hnml : N.Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.mp (hle hx), mul_inv_cancel_right]
    exact hx⟩
  refine ⟨N, hnml, hc, ?_⟩
  have hi := N.index_mul_card
  rw [Subgroup.index_eq_card, hc] at hi
  exact (lt_mul_of_one_lt_right Nat.card_pos hp.one_lt).trans_eq hi

end Lifting

open NumberField
abbrev FieldIn := OMA.S_mo_208141.Subfield
abbrev Aut (L : FieldIn) := L ≃ₐ[Base] L

def Away (p : ℕ) (L : FieldIn) : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsMaximal → (p : 𝓞 L) ∉ P → P.ramificationIdx (𝓞 Base) = 1

structure Layer (p : ℕ) (L : FieldIn) : Prop where
  fin : FiniteDimensional Base L
  gal : IsGalois Base L
  pg : IsPGroup p (Aut L)
  away : Away p L

lemma numberField (L : FieldIn) [FiniteDimensional Base L] : NumberField L :=
  NumberField.of_module_finite Base L

omit [Fact p.Prime] in
lemma away_down {L M : FieldIn} (le : L ≤ M)
    [FiniteDimensional Base L] [FiniteDimensional Base M] (h : Away p M) : Away p L := by
  have := numberField L
  have := numberField M
  let : Algebra L M := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower Base L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro P hP hp
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
  have hq : (p : 𝓞 M) ∉ Q := by
    intro h'
    apply hp
    rw [Ideal.mem_of_liesOver Q P, map_natCast]
    exact h'
  exact Nat.eq_one_of_dvd_one ((Ideal.ramificationIdx_below_dvd (R := 𝓞 Base) P Q).trans
    (h Q hQ hq).dvd)

lemma inertia_size (L : FieldIn) [FiniteDimensional Base L] [IsGalois Base L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    Nat.card (P.inertia (Aut L)) = P.ramificationIdx (𝓞 Base) := by
  have := numberField L
  have := IsGaloisGroup.of_isFractionRing (Aut L) (𝓞 Base) (𝓞 L) Base L
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.under (𝓞 Base)) P,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P (Aut L)]

omit [Fact p.Prime] in
lemma inertia_trivial {L M : FieldIn} (le : L ≤ M)
    [FiniteDimensional Base L] [FiniteDimensional Base M] [IsGalois Base L]
    (hl : Away p L) (P : Ideal (𝓞 M)) [P.IsMaximal] (hp : (p : 𝓞 M) ∉ P)
    (g : Aut M) (hg : g ∈ P.inertia (Aut M)) : ∀ x : L, g (IntermediateField.inclusion le x) =
      IntermediateField.inclusion le x := by
  have := numberField L
  have := numberField M
  let : Algebra L M := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower Base L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Q := P.under (𝓞 L)
  have hq : (p : 𝓞 L) ∉ Q := by
    simpa [Q, Ideal.under, Ideal.mem_comap] using hp
  have hi : g.restrictNormal L ∈ Q.inertia (Aut L) := by
    intro x
    change algebraMap (𝓞 L) (𝓞 M) (_ - _) ∈ P
    rw [map_sub]
    have he : algebraMap (𝓞 L) (𝓞 M) (g.restrictNormal L • x) =
        g • algebraMap (𝓞 L) (𝓞 M) x := Subtype.ext (g.restrictNormal_commutes L (x : L))
    rw [he]
    exact hg _
  have hc : Nat.card (Q.inertia (Aut L)) = 1 := (inertia_size L Q).trans (hl Q inferInstance hq)
  have he : g.restrictNormal L = 1 := by
    rw [Subgroup.card_eq_one.mp hc] at hi
    exact hi
  intro x
  exact (g.restrictNormal_commutes L x).symm.trans (by rw [he]; rfl)

lemma res_surj (L : FieldIn) [Normal Base L] : Function.Surjective (res L) :=
  AlgEquiv.restrictNormalHom_surjective Ω

lemma ker_res (L : FieldIn) [Normal Base L] : (res L).ker = L.fixingSubgroup :=
  IntermediateField.restrictNormalHom_ker L

lemma layer_bot (p : ℕ) : Layer p ⊥ := by
  have hn : Nat.card (Aut ⊥) = 1 := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot]
  have hs : Subsingleton (Aut ⊥) := (Nat.card_eq_one_iff_unique.mp hn).1
  refine ⟨inferInstance, inferInstance, IsPGroup.of_subsingleton p _, ?_⟩
  intro P hP _
  rw [← inertia_size]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

omit [Fact p.Prime] in
lemma Layer.sup {L M : FieldIn} (a : Layer p L) (b : Layer p M) : Layer p (L ⊔ M) := by
  have := a.fin
  have := b.fin
  have := a.gal
  have := b.gal
  have := IntermediateField.finiteDimensional_sup L M
  have hg : IsGalois Base (L ⊔ M : FieldIn) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  refine ⟨inferInstance,hg,?_,?_⟩
  · intro g
    obtain ⟨x,rfl⟩ := res_surj (L ⊔ M) g
    obtain ⟨i,hi⟩ := a.pg (res L x)
    obtain ⟨j,hj⟩ := b.pg (res M x)
    refine ⟨i+j, ?_⟩
    rw [← map_pow, ← MonoidHom.mem_ker, ker_res, IntermediateField.fixingSubgroup_sup,
      ← ker_res L, ← ker_res M, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker,
      map_pow, map_pow, pow_add]
    constructor
    · rw [pow_mul, hi, one_pow]
    · rw [mul_comm, pow_mul, hj, one_pow]
  · intro P hP hp
    rw [← inertia_size, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
    intro g h
    obtain ⟨x,rfl⟩ := res_surj (L ⊔ M) g
    have hx {K : FieldIn} (hk : Layer p K) (le : K ≤ L ⊔ M) : x ∈ K.fixingSubgroup := by
      have := hk.fin
      have := hk.gal
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      exact (x.restrictNormal_commutes (L ⊔ M : FieldIn)
        (IntermediateField.inclusion le ⟨y,hy⟩)).symm.trans
        (congrArg Subtype.val (inertia_trivial le hk.away P hp _ h ⟨y,hy⟩))
    rw [← MonoidHom.mem_ker, ker_res, IntermediateField.fixingSubgroup_sup]
    exact ⟨hx a le_sup_left, hx b le_sup_right⟩

abbrev Layers (p : ℕ) := {L : FieldIn // Layer p L}

instance (p : ℕ) : Nonempty (Layers p) := ⟨⟨⊥, layer_bot p⟩⟩

def proj (L : Layers p) : Γ →* Aut L.val := @res L.val L.property.gal.to_normal

omit [Fact p.Prime] in
lemma proj_ker (L : Layers p) : (proj L).ker = L.val.fixingSubgroup :=
  @ker_res _ L.property.gal.to_normal

omit [Fact p.Prime] in
lemma proj_surj (L : Layers p) : Function.Surjective (proj L) :=
  @res_surj _ L.property.gal.to_normal

omit [Fact p.Prime] in
lemma proj_cont (L : Layers p) : Continuous (proj L) := by
  have := L.property.gal
  exact InfiniteGalois.restrictNormalHom_continuous _

omit [Fact p.Prime] in
lemma proj_mono {L M : Layers p} (le : L.val ≤ M.val) :
    (proj M).ker ≤ (proj L).ker := by
  rw [proj_ker, proj_ker]
  exact IntermediateField.fixingSubgroup_le le

omit [Fact p.Prime] in
lemma compact_layers {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Layers p → Set X) (cl : ∀ i, IsClosed (s i)) (ne : ∀ i, (s i).Nonempty)
    (mono : ∀ i j, i.val ≤ j.val → s j ⊆ s i) : ∃ x, ∀ i, x ∈ s i := by
  have dir : Directed (· ⊇ ·) s := fun i j =>
    ⟨⟨_,i.property.sup j.property⟩,mono _ _ le_sup_left, mono _ _ le_sup_right⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    s dir ne (fun i => (cl i).isCompact) cl
  exact ⟨x,Set.mem_iInter.mp hx⟩

def Small (p : ℕ) : Prop :=
  ∀ L : Layers p, ∃ b : Bool → Aut L.val, Function.Surjective (FreeGroup.lift b)

def Growth (p : ℕ) : Prop :=
  ∀ L : Layers p, ∃ M : Layers p, L.val ≤ M.val ∧
    p ^ (Nat.card (Aut L.val) + 1) ≤ Nat.card (((proj L).ker.map (proj M)) →* Cp p)

def Generates (p : ℕ) (w : W →* Γ) : Prop :=
  ∀ L : Layers p, Function.Surjective ((proj L).comp w)

omit [Fact p.Prime] in
lemma generators (h : Small p) : ∃ w, Generates p w := by
  let s : Layers p → Set (Bool → Γ) := fun L =>
    {b | Function.Surjective ((proj L).comp (FreeGroup.lift b))}
  suffices ∃ b, ∀ i, b ∈ s i by
    obtain ⟨b,hb⟩ := this
    exact ⟨FreeGroup.lift b,hb⟩
  apply compact_layers
  · intro L
    have := L.property.fin
    let t : Set (Bool → Aut L.val) := {b | Function.Surjective (FreeGroup.lift b)}
    have eq (b : Bool → Γ) :
        (proj L).comp (FreeGroup.lift b) = FreeGroup.lift (proj L ∘ b) := by
      ext i
      simp
    have he : s L = (fun b => proj L ∘ b) ⁻¹' t := by
      ext b
      change Function.Surjective ((proj L).comp (FreeGroup.lift b)) ↔ _
      rw [eq]
      rfl
    rw [he]
    exact (Set.toFinite t).isClosed.preimage
      (continuous_pi fun i => (proj_cont L).comp (continuous_apply i))
  · intro L
    obtain ⟨b,hb⟩ := h L
    choose a ha using fun i => proj_surj L (b i)
    refine ⟨a, ?_⟩
    change Function.Surjective ((proj L).comp (FreeGroup.lift a))
    rwa [show (proj L).comp (FreeGroup.lift a) = FreeGroup.lift b by ext i; simp [ha]]
  · intro L M hLM b hb
    change Function.Surjective ((proj M).comp (FreeGroup.lift b)) at hb
    intro g
    obtain ⟨x,rfl⟩ := proj_surj L g
    obtain ⟨v,hv⟩ := hb (proj M x)
    refine ⟨v, ?_⟩
    rw [MonoidHom.comp_apply, ← div_eq_one, ← map_div, ← MonoidHom.mem_ker]
    apply proj_mono hLM
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    exact hv

omit [Fact p.Prime] in
lemma Generates.dense {w : W →* Γ} (hw : Generates p w) :
    ((res (heisenbergField p)).comp w).range.topologicalClosure = ⊤ := by
  let r := res (heisenbergField p)
  let D := (r.comp w).range.topologicalClosure
  apply top_unique
  intro g _
  obtain ⟨y,rfl⟩ := res_surj (heisenbergField p) g
  let s : Layers p → Set Γ := fun L => {x | r x ∈ D ∧ proj L x = proj L y}
  have hc : ∀ i, IsClosed (s i) := fun i =>
    (((r.comp w).range.isClosed_topologicalClosure).preimage
      (InfiniteGalois.restrictNormalHom_continuous (heisenbergField p))).inter
      (isClosed_eq (proj_cont i) continuous_const)
  have hn : ∀ i, (s i).Nonempty := by
    intro i
    obtain ⟨v,hv⟩ := hw i (proj i y)
    exact ⟨w v, (r.comp w).range.le_topologicalClosure ⟨v,rfl⟩, hv⟩
  have hm : ∀ i j : Layers p, i.val ≤ j.val → s j ⊆ s i := by
    rintro i j hij x ⟨hx,he⟩
    refine ⟨hx,?_⟩
    rw [← div_eq_one, ← map_div, ← MonoidHom.mem_ker]
    exact proj_mono hij (by rw [MonoidHom.mem_ker,map_div,he,div_eq_one])
  obtain ⟨x,hx⟩ := compact_layers s hc hn hm
  have he : r x = r y := by
    rw [← div_eq_one, ← map_div, ← MonoidHom.mem_ker, ← Subgroup.zpowers_le, ker_iff]
    intro L hL
    let i : Layers p := ⟨L, hL.1,hL.2.1,hL.2.2.1,hL.2.2.2.2⟩
    change _ ≤ (proj i).ker
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_div, div_eq_one]
    exact (hx i).2
  change r y ∈ D
  rw [← he]
  exact (hx (Classical.arbitrary _)).1

section Realization
variable {w : W →* Γ}

omit [Fact p.Prime] in
lemma shrink_layer (hw : Generates p w) (M : Layers p) {T : Type*} [Group T]
    (f : W →* T) (h : ((proj M).comp w).ker ≤ f.ker) :
    ∃ L : Layers p, ((proj L).comp w).ker = f.ker := by
  obtain ⟨a,ha⟩ := lift_factor _ (hw M) f h
  let g := a.comp (proj M)
  let L := IntermediateField.fixedField g.ker
  have hk : M.val.fixingSubgroup ≤ g.ker := by
    rw [← proj_ker]
    intro x hx
    rw [MonoidHom.mem_ker, show g x = a (proj M x) from rfl, MonoidHom.mem_ker.mp hx, map_one]
  have ho : IsOpen (g.ker : Set Γ) :=
    Subgroup.isOpen_mono hk ((InfiniteGalois.isOpen_iff_finite _).mpr M.property.fin)
  have he : L.fixingSubgroup = g.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨g.ker, g.ker.isClosed_of_isOpen ho⟩
  have hfin : FiniteDimensional Base L :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [he]; exact ho)
  have hgal : IsGalois Base L := (InfiniteGalois.normal_iff_isGalois L).mp (by rw [he]; infer_instance)
  have hle : L ≤ M.val := by
    exact (IntermediateField.fixedField_le hk).trans_eq
      (InfiniteGalois.fixedField_fixingSubgroup M.val)
  have hpg : IsPGroup p (Aut L) := by
    obtain ⟨t,ht⟩ := lift_factor _ (proj_surj M) (res L) (by
      rw [proj_ker, ker_res, he]; exact hk)
    have hs : Function.Surjective t := by
      intro y
      obtain ⟨x,rfl⟩ := res_surj L y
      exact ⟨proj M x, DFunLike.congr_fun ht x⟩
    exact M.property.pg.of_surjective t hs
  have := M.property.fin
  let i : Layers p := ⟨L,hfin,hgal,hpg,away_down hle M.property.away⟩
  refine ⟨i,?_⟩
  have he' : (proj i).ker = g.ker := (proj_ker i).trans he
  rw [← MonoidHom.comap_ker, he', MonoidHom.comap_ker, show g.comp w = f from ha]

lemma realize (hw : Generates p w) (hg : Growth p) {T : Type*} [Finite T] [gt : Group T]
    (ht : IsPGroup p T) (f : W →* T) : ∃ L : Layers p, ((proj L).comp w).ker = f.ker := by
  revert gt
  induction T using Finite.induction_subsingleton_or_nontrivial with
  | hbase =>
    intro gt ht f
    apply shrink_layer hw ⟨⊥,layer_bot p⟩
    exact fun _ _ => Subsingleton.elim _ _
  | hstep T ih =>
    intro gt ht f
    obtain ⟨N,hn,hnc,lt⟩ := central_prime ht
    obtain ⟨L,hL⟩ := ih (T ⧸ N) lt (ht.to_quotient N) ((QuotientGroup.mk' N).comp f)
    obtain ⟨M,hle,hM⟩ := hg L
    have := L.property.fin
    let r := (proj L).comp w
    let h := (proj M).comp w
    have hk : h.ker ≤ r.ker := fun x hx => proj_mono hle hx
    have hm : r.ker.map h = (proj L).ker.map (proj M) := by
      apply le_antisymm
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨w x,hx,rfl⟩
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨y,hy⟩ := hw M (proj M x)
        refine ⟨y,?_,hy⟩
        have hy' : w y / x ∈ (proj M).ker := by
          rw [MonoidHom.mem_ker, map_div, div_eq_one]; exact hy
        have hh := (proj L).ker.mul_mem (proj_mono hle hy') hx
        rw [div_mul_cancel] at hh
        exact hh
    apply shrink_layer hw M
    refine lift_step f N hnc h r (hw L) hk ?_ (by rw [hm]; exact hM)
    intro x
    change x ∈ ((proj L).comp w).ker ↔ _
    rw [hL, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rfl

lemma realize_class_two (hw : Generates p w) (hg : Growth p) {T : Type*} [Group T] [Finite T]
    (ht : IsPGroup p T) (hc : (⊤ : Subgroup T).lowerCentralSeries 2 = ⊥) (f : W →* T) :
    ((res (heisenbergField p)).comp w).ker ≤ f.ker := by
  obtain ⟨L,hL⟩ := realize hw hg ht f
  have hd : (⊤ : Subgroup W).lowerCentralSeries 2 ≤ f.ker := by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries]
    exact eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_mono 2 le_top).trans_eq hc)
  rw [← hL] at hd ⊢
  have ha : Admissible p L.val := by
    refine ⟨L.property.fin,L.property.gal,L.property.pg,?_,L.property.away⟩
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (hw L)] at hd
    exact hd
  rw [← MonoidHom.comap_ker, ← MonoidHom.comap_ker]
  exact Subgroup.comap_mono (ker_iff.mp le_rfl _ ha)

end Realization

structure UT (R : Type) where
  x : R
  y : R
  z : R

namespace UT
variable {R : Type} [CommRing R]

lemma same {u v : UT R} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; congr

instance : One (UT R) := ⟨ ⟨0,0,0⟩⟩
instance : Mul (UT R) := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩⟩
instance : Inv (UT R) := ⟨fun u => ⟨-u.x,-u.y,u.x*u.y-u.z⟩⟩

lemma mul_def (u v : UT R) : u * v = ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩ := rfl
lemma inv_def (u : UT R) : u⁻¹ = ⟨-u.x,-u.y,u.x*u.y-u.z⟩ := rfl
lemma one_def : (1 : UT R) = ⟨0,0,0⟩ := rfl

instance : Group (UT R) where
  one_mul := by rintro ⟨a,b,c⟩; simp [mul_def, one_def]
  mul_one := by rintro ⟨a,b,c⟩; simp [mul_def, one_def]
  mul_assoc := by intros; apply same <;> simp only [mul_def] <;> ring
  inv_mul_cancel := by intros; apply same <;> simp only [mul_def, inv_def, one_def] <;> ring

def equiv (R : Type) : UT R ≃ R × R × R :=
  ⟨fun u => (u.x,u.y,u.z), fun v => ⟨v.1,v.2.1,v.2.2⟩, fun _ => rfl,fun _ => rfl⟩

instance [Finite R] : Finite (UT R) := Finite.of_equiv _ (equiv R).symm

lemma comm (u v : UT R) : ⁅u,v⁆ = ⟨0,0,u.x*v.y-v.x*u.y⟩ := by
  rw [commutatorElement_def]
  change (⟨u.x + v.x + -u.x + -v.x, u.y + v.y + -u.y + -v.y,
    u.z + v.z + u.x * v.y + (u.x*u.y-u.z) + (u.x + v.x) * -u.y +
    (v.x*v.y-v.z) + (u.x + v.x + -u.x) * -v.y⟩ : UT R) = _
  apply same <;> dsimp <;> ring

lemma nil : (⊤ : Subgroup (UT R)).lowerCentralSeries 2 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_top_right_eq_bot_iff_le_center,
    Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro u _ v _
  rw [Subgroup.mem_center_iff]
  intro a
  rw [← commutatorElement_eq_one_iff_mul_comm, comm u v, comm]
  change (⟨0,0,a.x * 0 - 0 * a.y⟩ : UT R) = ⟨0,0,0⟩
  simp

lemma pgroup (p m : ℕ) [Fact p.Prime] : IsPGroup p (UT (ZMod (p ^ m))) := by
  apply IsPGroup.of_card (n := m + (m + m))
  rw [Nat.card_congr (equiv _), Nat.card_prod, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, pow_add]

lemma zpow_nat (z : R) (n : ℕ) : (⟨0,0,z⟩ : UT R) ^ n = ⟨0,0,n*z⟩ := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    change (⟨0+0,0+0,n*z+z+0*0⟩ : UT R) = _
    simp [add_mul]

lemma test (n : ℕ) :
    ∃ f : W →* UT (ZMod (p ^ (n+1))),
      f (⁅FreeGroup.of false, FreeGroup.of true⁆ ^ (p ^ n)) ≠ 1 := by
  let a : Bool → UT (ZMod (p ^ (n+1))) := fun i => if i then ⟨0,1,0⟩ else ⟨1,0,0⟩
  refine ⟨FreeGroup.lift a,?_⟩
  rw [map_pow, map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    comm, zpow_nat]
  intro h
  have he : ((p ^ n : ℕ) : ZMod (p ^ (n+1))) = 0 := by
    have ht := congrArg UT.z h
    change _ = (0 : ZMod _) at ht
    simpa [a] using ht
  have hp := (Fact.out : p.Prime)
  exact (Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos n)
    (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n))) ((CharP.cast_eq_zero_iff _ _ _).mp he)
end UT

theorem of_bounds (small : ∀ (p : ℕ) [Fact p.Prime], Small p)
    (growth : ∀ (p : ℕ) [Fact p.Prime], Growth p) :
    type_of% @OMA.S_mo_208141.main := by
  intro p hp
  obtain ⟨w, hw⟩ := generators (small p)
  let r := (res (heisenbergField p)).comp w
  refine ⟨galois p, coordinates_of_generators (r (FreeGroup.of false)) (r (FreeGroup.of true)) ?_ ?_⟩
  · have hd : r.range.topologicalClosure = ⊤ := hw.dense
    have he : r = FreeGroup.lift (fun i => r (FreeGroup.of i)) :=
      MonoidHom.ext fun _ => FreeGroup.lift_unique r (fun _ => rfl)
    rwa [he, FreeGroup.range_lift_eq_closure, Bool.range_eq] at hd
  · intro n hn
    obtain ⟨f,hf⟩ := UT.test (p := p) n
    apply hf
    apply realize_class_two hw (growth p) (UT.pgroup p (n+1)) UT.nil f
    change r _ = 1
    rw [map_pow, map_commutatorElement]
    exact hn

section Generation
variable {G : Type*} [Group G] [Finite G]

lemma cp_card (p : ℕ) [Fact p.Prime] : Nat.card (Cp p) = p := by
  simp [Cp, Nat.card_eq_fintype_card]

lemma detect (hg : IsPGroup p G) (H : Subgroup G) (hne : H ≠ ⊤) :
    ∃ χ : G →* Cp p, H ≤ χ.ker ∧ χ ≠ 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ := (hg.to_subgroup H).exists_card_eq
  obtain ⟨m, hm⟩ := hg.exists_card_eq
  have hlt : n < m := by
    rw [← Nat.pow_lt_pow_iff_right hp.one_lt, ← hn, ← hm]
    exact lt_of_le_of_ne (Nat.card_le_card_of_injective _ H.subtype_injective)
      (mt H.card_eq_iff_eq_top.mp hne)
  obtain _ | m := m
  · omega
  obtain ⟨K,hk,hle⟩ := Sylow.exists_subgroup_card_pow_prime_le p
    (show p ^ m ∣ Nat.card G by rw [hm]; exact pow_dvd_pow _ (by omega)) H hn (by omega)
  have hi : K.index = p := by
    have he := K.index_mul_card
    rw [hm,hk,pow_succ'] at he
    exact mul_right_cancel₀ (pow_ne_zero _ hp.ne_zero) he
  have : K.Normal := K.normal_of_index_eq_minFac_card (by rw [hi, hm, hp.pow_minFac (by omega)])
  let e : (G ⧸ K) ≃* Cp p := mulEquivOfPrimeCardEq ((Subgroup.index_eq_card K).symm.trans hi)
    (cp_card p)
  let χ := e.toMonoidHom.comp (QuotientGroup.mk' K)
  have he : χ.ker = K := by
    rw [show χ = _ from rfl, MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  refine ⟨χ,he.symm ▸ hle,fun h => ?_⟩
  have : K = ⊤ := by rw [← he,h,MonoidHom.ker_one]
  rw [this,Subgroup.index_top] at hi
  exact hp.ne_one hi.symm

omit [Finite G] in
lemma eval_count (H : Subgroup (G →* Cp p)) {x : G} (h : ∃ a ∈ H, a x ≠ 1) :
    Nat.card (H ⊓ (MonoidHom.eval x : (G →* Cp p) →* Cp p).ker : Subgroup (G →* Cp p)) * p =
      Nat.card H := by
  let f := (MonoidHom.eval x : (G →* Cp p) →* Cp p)
  let u := f.comp H.subtype
  have hu : u.range = ⊤ := by
    obtain ⟨a,ha,hn⟩ := h
    have ht : Subgroup.zpowers (a x) ≤ u.range := Subgroup.zpowers_le.mpr ⟨⟨a,ha⟩,rfl⟩
    rwa [zpowers_eq_top_of_prime_card (cp_card p) hn, top_le_iff] at ht
  have hcard := u.ker.card_mul_index
  rw [Subgroup.index_ker, hu, Subgroup.card_top, cp_card] at hcard
  have he : u.ker.map H.subtype = H ⊓ f.ker := by
    rw [← MonoidHom.comap_ker, Subgroup.map_comap_eq, Subgroup.subtype_range]
  rw [← he, Nat.card_congr (u.ker.equivMapOfInjective H.subtype H.subtype_injective).symm.toEquiv]
  exact hcard

lemma two_gen (hg : IsPGroup p G) (hb : Nat.card (G →* Cp p) ≤ p ^ 2) :
    ∃ b : Bool → G, Function.Surjective (FreeGroup.lift b) := by
  have hf : Finite (G →* Cp p) := Finite.of_injective (fun f : G →* Cp p => ⇑f)
    (fun f g h => MonoidHom.ext (congrFun h))
  by_contra! h
  have bad (x y : G) : ∃ χ : G →* Cp p, χ x = 1 ∧ χ y = 1 ∧ χ ≠ 1 := by
    have he := h (fun i => if i then y else x)
    rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, Bool.range_eq] at he
    obtain ⟨χ,hχ,hne⟩ := detect hg _ he
    rw [Subgroup.closure_le] at hχ
    exact ⟨χ,hχ (by simp),hχ (by simp),hne⟩
  obtain ⟨χ,_,_,hχ⟩ := bad 1 1
  obtain ⟨x,hx⟩ : ∃ x, χ x ≠ 1 := by
    by_contra! ht; exact hχ (MonoidHom.ext ht)
  let A := (MonoidHom.eval x : (G →* Cp p) →* Cp p).ker
  have ha : Nat.card A * p = Nat.card (G →* Cp p) := by
    simpa only [top_inf_eq, Subgroup.card_top] using
      eval_count (p := p) (x := x) ⊤ ⟨χ,Subgroup.mem_top _,hx⟩
  obtain ⟨ψ,hψx,_,hψ⟩ := bad x 1
  obtain ⟨y,hy⟩ : ∃ y, ψ y ≠ 1 := by
    by_contra! ht; exact hψ (MonoidHom.ext ht)
  let B := A ⊓ (MonoidHom.eval y : (G →* Cp p) →* Cp p).ker
  have hb' : Nat.card B * p = Nat.card A :=
    eval_count (p := p) (x := y) A ⟨ψ,hψx,hy⟩
  obtain ⟨θ,hx',hy',hθ⟩ := bad x y
  have hlt : 1 < Nat.card B := (Subgroup.one_lt_card_iff_ne_bot _).mpr fun e =>
    hθ (show θ ∈ (⊥ : Subgroup (G →* Cp p)) by rw [← e]; exact ⟨hx',hy'⟩)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← ha, ← hb', mul_assoc, ← sq] at hb
  exact (lt_mul_of_one_lt_left (pow_pos hp 2) hlt).not_ge hb

end Generation

lemma small_of_bound (h : ∀ L : Layers p, Nat.card (Aut L.val →* Cp p) ≤ p^2) : Small p := by
  intro L
  have := L.property.fin
  exact two_gen L.property.pg (h L)

open Module

local instance base_cyclo : IsCyclotomicExtension {4} ℚ Base := by
  convert! CyclotomicField.isCyclotomicExtension 4 ℚ using 1

lemma base_rank : finrank ℚ Base = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) Base (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

lemma base_discr : (NumberField.discr Base).natAbs = 4 := by
  have : IsCyclotomicExtension {2 ^ 2} ℚ Base := base_cyclo
  rw [IsCyclotomicExtension.Rat.discr_prime_pow 2 2 Base]
  decide

lemma complex_base : IsTotallyComplex Base :=
  IsCyclotomicExtension.Rat.isTotallyComplex Base (n := 4) (by decide)

lemma minkowski_est (n : ℕ) (hn : 3 ≤ n) :
    (4:ℝ)^n < 4/9 * (3 * Real.pi / 4) ^ (2*n) := by
  have hpi : (23:ℝ)/10 ≤ 3 * Real.pi / 4 := by linarith [Real.pi_gt_d2]
  have he : (4:ℝ)^n < 4/9 * (23/10) ^ (2*n) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n _ ih =>
      rw [pow_succ, Nat.mul_succ, pow_add]
      nlinarith [show (0:ℝ) < (23/10) ^ (2*n) by positivity]
  exact he.trans_le (by gcongr)

theorem no_unramified {L : Type*} [Field L] [NumberField L] [Algebra Base L]
    (h : ∀ P : Ideal (𝓞 L), P.IsMaximal → P.ramificationIdx (𝓞 Base) = 1) :
    finrank Base L = 1 := by
  have hd : differentIdeal (𝓞 Base) (𝓞 L) = ⊤ := by
    by_contra hne
    obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal _ hne
    exact (not_dvd_differentIdeal_iff.mpr (Ideal.ramificationIdx_eq_one_iff.mp
      (h P hP))) (Ideal.dvd_iff_le.mpr hle)
  have he := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow Base (𝓞 Base) L (𝓞 L)
  rw [hd, Ideal.absNorm_top, one_mul, base_discr] at he
  have he' : |(NumberField.discr L : ℝ)| = 4 ^ finrank Base L := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, he]
    norm_cast
  have hn : finrank ℚ L = 2 * finrank Base L := by
    rw [← finrank_mul_finrank ℚ Base L, base_rank]
  have hp : 0 < finrank Base L := finrank_pos
  by_contra hne
  by_cases h2 : finrank Base L = 2
  · have := complex_base
    have := NumberField.isTotallyComplex_of_algebra Base L
    have hb := abs_discr_ge_of_isTotallyComplex L
    rw [Int.cast_abs, he', hn, h2] at hb
    norm_num [Nat.factorial] at hb
    have ht : 0 < (4:ℝ) / Real.pi := by positivity
    have hu : (4:ℝ) / Real.pi ≤ 4 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
    have hu' := pow_le_pow_left₀ ht.le hu 4
    rw [div_le_iff₀ (by positivity)] at hb
    linarith
  · have hb := abs_discr_ge (K := L) (by omega)
    rw [Int.cast_abs, he',hn] at hb
    exact (minkowski_est _ (by omega : 3 ≤ finrank Base L)).not_ge hb

lemma gaussian_pid : IsPrincipalIdealRing (𝓞 Base) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have := complex_base
  have hr := NumberField.IsTotallyComplex.finrank Base
  rw [base_rank] at hr
  rw [← Int.natCast_natAbs, base_discr, base_rank,
    show InfinitePlace.nrComplexPlaces Base = 1 by omega]
  norm_num [Nat.factorial]
  nlinarith [Real.pi_gt_three]

lemma gaussian_prime : ∃ q : 𝓞 Base, Prime q ∧ (2 : 𝓞 Base) ∣ q^2 := by
  have : IsCyclotomicExtension {2 ^ (1+1)} ℚ Base := base_cyclo
  have hz := IsCyclotomicExtension.zeta_spec (2 ^ (1+1)) ℚ Base
  refine ⟨_,hz.zeta_sub_one_prime,?_⟩
  have he := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow 2 1 hz
  rw [Ideal.map_span, Set.image_singleton, base_rank, Ideal.span_singleton_pow] at he
  exact (Ideal.span_singleton_eq_span_singleton.mp (by simpa using he :
    Ideal.span {(2:𝓞 Base)} = Ideal.span {(hz.toInteger - 1)^2})).dvd

lemma units_rank {L : Type*} [Field L] [NumberField L] [Algebra Base L] :
    NumberField.Units.rank L + 1 = finrank Base L := by
  have := complex_base
  have := NumberField.isTotallyComplex_of_algebra Base L
  have hd := NumberField.IsTotallyComplex.finrank L
  rw [← finrank_mul_finrank ℚ Base L, base_rank] at hd
  have hp : 0 < finrank Base L := finrank_pos
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyComplex.nrRealPlaces_eq_zero]
  omega

section Dyadic
local instance : IsPrincipalIdealRing (𝓞 Base) := gaussian_pid

lemma square_part {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R] (a : R) (ha : a ≠ 0) :
    ∃ b c : R, a = b^2*c ∧ Squarefree c := by
  induction a using (wellFounded_dvdNotUnit (α := R)).induction with
  | h a ih =>
    by_cases hs : Squarefree a
    · exact ⟨1,a,by simp,hs⟩
    rw [squarefree_iff_no_irreducibles ha] at hs
    push Not at hs
    obtain ⟨q,hq,d,hd⟩ := hs
    have hd' : d ≠ 0 := by rintro rfl; simp [hd] at ha
    obtain ⟨b,c,hbc,hc⟩ := ih d ⟨hd',q*q,fun h => hq.not_isUnit (isUnit_of_mul_isUnit_left h),
      hd.trans (mul_comm (q*q) d)⟩ hd'
    exact ⟨q*b,c,by rw [hd,hbc]; ring,hc⟩

lemma square_class (a : Base) (ha : a ≠ 0) :
    ∃ (b : Base) (c : 𝓞 Base), b ≠ 0 ∧ Squarefree c ∧ a = b^2 * (c : Base) := by
  obtain ⟨n,d,hd,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 Base) a
  have hd' := nonZeroDivisors.ne_zero hd
  have hd'' := RingOfIntegers.coe_ne_zero_iff.mpr hd'
  have hn : n ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨b,c,hbc,hc⟩ := square_part (n*d) (mul_ne_zero hn hd')
  have hb : b ≠ 0 := by rintro rfl; simp [hn,hd'] at hbc
  refine ⟨(b : Base) / (d : Base),c,
    div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb) hd'',hc,?_⟩
  have he := congrArg (algebraMap (𝓞 Base) Base) hbc
  rw [map_mul, map_mul, map_pow] at he
  simp only [RingOfIntegers.coe_eq_algebraMap]
  field_simp
  exact he

lemma ramified_factor {L : FieldIn} [NumberField L] (hL : Away 2 L)
    {a : 𝓞 Base} (ha : Squarefree a) {y : 𝓞 L} (hy : algebraMap (𝓞 Base) (𝓞 L) a = y ^ 2)
    {t : 𝓞 Base} (ht : Prime t) (hd : t ∣ a) : t ∣ 2 := by
  let P := Ideal.span ({t} : Set (𝓞 Base))
  have : P.IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
  have hp : P ≠ ⊥ := by simpa [P] using ht.ne_zero
  have : P.IsMaximal := this.isMaximal hp
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have qprime : Prime Q := (Ideal.prime_iff_isPrime (NeZero.ne Q)).mpr inferInstance
  by_contra h
  have he : Q.ramificationIdx (𝓞 Base) = 1 := by
    apply hL Q hQ
    simpa only [map_ofNat,Nat.cast_ofNat] using (mt (Ideal.mem_of_liesOver Q P 2).mpr
      (show (2 : 𝓞 Base) ∉ P from fun h' => h (Ideal.mem_span_singleton.mp h')))
  let f := algebraMap (𝓞 Base) (𝓞 L)
  have h0 : P.map f ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P Q h0] at he
  obtain ⟨s,rfl⟩ := hd
  have hs : ¬ Q ∣ Ideal.span {f s} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    intro h'
    have hd' : t ∣ s := Ideal.mem_span_singleton.mp ((Ideal.mem_of_liesOver Q P s).mpr h')
    exact ht.not_isUnit (ha _ (mul_dvd_mul dvd_rfl hd'))
  have hq : y ∈ Q := by
    apply hQ.isPrime.mem_of_pow_mem 2
    rw [← hy, ← Ideal.mem_of_liesOver Q P]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right t s)
  have h2 : Q ^ 2 ∣ P.map f := by
    apply qprime.pow_dvd_of_dvd_mul_right _ hs
    unfold P
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      ← map_mul, show f (t*s) = y^2 from hy, ← Ideal.span_singleton_pow]
    exact pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hq)) _
  have hle := (FiniteMultiplicity.of_prime_left qprime h0).le_multiplicity_of_pow_dvd h2
  exact absurd (hle.trans_eq he) (by decide)

lemma square_shape {L : FieldIn} [NumberField L] (hL : Away 2 L)
    {a : 𝓞 Base} (ha : Squarefree a) {y : 𝓞 L} (hy : algebraMap (𝓞 Base) (𝓞 L) a = y ^ 2)
    {q : 𝓞 Base} (hq : Prime q) (h2 : (2 : 𝓞 Base) ∣ q^2) :
    ∃ (i : Bool) (u : (𝓞 Base)ˣ), a = (if i then q else 1) * u.val := by
  have hs {t : 𝓞 Base} (ht : Prime t) (hd : t ∣ a) : q ∣ t :=
    (ht.irreducible.associated_of_dvd hq.irreducible
      (ht.dvd_of_dvd_pow ((ramified_factor hL ha hy ht hd).trans h2))).symm.dvd
  by_cases hu : IsUnit a
  · exact ⟨false,hu.unit, by simp⟩
  obtain ⟨t,ht,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu ha.ne_zero
  obtain ⟨s,hs'⟩ := (hs ht.prime hd).trans hd
  have hu' : IsUnit s := by
    by_contra h
    have hn : s ≠ 0 := by rintro rfl; exact ha.ne_zero (by simp [hs'])
    obtain ⟨t',ht',hd'⟩ := WfDvdMonoid.exists_irreducible_factor h hn
    have hd'' := (hs ht'.prime (hd'.trans (Dvd.intro_left q hs'.symm))).trans hd'
    exact hq.not_isUnit (ha q (by rw [hs']; exact mul_dvd_mul dvd_rfl hd''))
  exact ⟨true,hu'.unit,hs'⟩

end Dyadic

section Eigen
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]

def rootsHom {ζ : Kˣ} (hz : IsPrimitiveRoot ζ p) : Cp p →* Kˣ :=
  (Subgroup.zpowers ζ).subtype.comp hz.zmodEquivZPowers.toMultiplicative.toMonoidHom

lemma rootsHom_inj {ζ : Kˣ} (hz : IsPrimitiveRoot ζ p) :
    Function.Injective (rootsHom hz) :=
  (Subgroup.zpowers ζ).subtype_injective.comp hz.zmodEquivZPowers.toMultiplicative.injective

lemma eigen [IsGalois K E] {ζ : Kˣ} (hz : IsPrimitiveRoot ζ p) (χ : (E ≃ₐ[K] E) →* Cp p) :
    ∃ (x : E) (a : K), x ≠ 0 ∧ x^p = algebraMap K E a ∧
      ∀ g : E ≃ₐ[K] E, g x = algebraMap K E (rootsHom hz (χ g) : K) * x := by
  let f := (Units.map (algebraMap K E).toMonoidHom).comp ((rootsHom hz).comp χ)
  have hf : groupCohomology.IsMulCocycle₁ (⇑f) := by
    intro g h
    rw [map_mul, mul_comm]
    congr 1
    apply Units.ext
    exact (g.commutes (rootsHom hz (χ h) : K)).symm
  obtain ⟨x,hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hf
  have he (g : E ≃ₐ[K] E) : g (x : E) = algebraMap K E (rootsHom hz (χ g) : K) * x :=
    congrArg Units.val (div_eq_iff_eq_mul.mp (hx g))
  have hpow : (x : E)^p ∈ Set.range (algebraMap K E) := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro g
    have hc : χ g ^ p = 1 := by
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans (cp_card p).dvd)
    rw [map_pow, he, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
      hc, map_one, Units.val_one, map_one, one_mul]
  obtain ⟨a,ha⟩ := hpow
  exact ⟨x,a,x.ne_zero,ha.symm,he⟩
end Eigen

lemma gaussian_unit : ∃ u : (𝓞 Base)ˣ, ∀ v : (𝓞 Base)ˣ,
    ∃ (j : Bool) (d : (𝓞 Base)ˣ), v = (if j then u else 1) * d^2 := by
  have hr : NumberField.Units.rank Base = 0 := by
    have h := units_rank (L := Base)
    rw [finrank_self] at h
    omega
  have ht : NumberField.Units.torsion Base = ⊤ := by
    have h := NumberField.Units.closure_fundSystem_sup_torsion_eq_top Base
    have he : IsEmpty (Fin (NumberField.Units.rank Base)) := by rw [hr]; infer_instance
    rw [Set.range_eq_empty, Subgroup.closure_empty, bot_sup_eq] at h
    exact h
  obtain ⟨u,hu⟩ := IsCyclic.exists_monoid_generator (α := NumberField.Units.torsion Base)
  refine ⟨u.val,fun v => ?_⟩
  obtain ⟨n,hn⟩ := hu ⟨v,by rw [ht]; trivial⟩
  have h : u.val ^ n = v := congrArg Subtype.val hn
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨false,u.val ^ k,by simp [← h, hk, pow_add, sq]⟩
  · refine ⟨true,u.val ^ k,?_⟩
    rw [← h,hk,pow_succ',mul_comm 2, pow_mul]
    rfl

lemma square_lift {K E : Type*} [Field K] [Field E] [Algebra K E] [NumberField E]
    {x : E} {a : 𝓞 K} (ha : x^2 = algebraMap K E (a : K)) :
    ∃ y : 𝓞 E, algebraMap (𝓞 K) (𝓞 E) a = y^2 := by
  have h : x^2 = algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) a) := ha
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := 𝓞 E) (x := x) (n := 2) (by decide) (by rw [h]; exact isIntegral_algebraMap)
  exact ⟨y,RingOfIntegers.coe_injective (by rw [map_pow, hy,h])⟩

lemma square_reps {L : FieldIn} [NumberField L] (h : Away 2 L) :
    ∃ r : Bool × Bool → Base, ∀ (a : Base) (_ : a ≠ 0) (x : L), x^2 = algebraMap Base L a →
      ∃ (i : Bool × Bool) (b : Base), b ≠ 0 ∧ a = b^2 * r i := by
  obtain ⟨q,hq,h2⟩ := gaussian_prime
  obtain ⟨u,hu⟩ := gaussian_unit
  refine ⟨fun i => (if i.1 then (q : Base) else 1) *
    (if i.2 then (u.val : Base) else 1), ?_⟩
  intro a ha x hx
  obtain ⟨b,c,hb,hc,he⟩ := square_class a ha
  have hy : (x / algebraMap Base L b)^2 = algebraMap Base L (c : Base) := by
    rw [div_pow,hx,he,map_mul,map_pow,mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr hb))
  obtain ⟨y,hy'⟩ := square_lift hy
  obtain ⟨i,v,hv⟩ := square_shape h hc hy' hq h2
  obtain ⟨j,d,hd⟩ := hu v
  refine ⟨(i,j),b*(d.val : Base),
    mul_ne_zero hb (RingOfIntegers.coe_ne_zero_iff.mpr d.ne_zero),?_⟩
  rw [he,hv,hd]
  cases i <;> cases j <;> simp [RingOfIntegers.coe_eq_algebraMap] <;> ring

theorem dyadic_bound (L : Layers 2) : Nat.card (Aut L.val →* Cp 2) ≤ 2 ^ 2 := by
  have := L.property.fin
  have := L.property.gal
  have := numberField L.val
  obtain ⟨r,hr⟩ := square_reps L.property.away
  have hz : IsPrimitiveRoot (-1 : Baseˣ) 2 :=
    IsPrimitiveRoot.coe_units_iff.mp (by simpa using (IsPrimitiveRoot.neg_one (R := Base) 0 (by decide)))
  let E := fun (χ : Aut L.val →* Cp 2) (x : L.val) =>
    ∀ g : Aut L.val, g x = algebraMap Base L.val (rootsHom hz (χ g) : Base) * x
  have hyp (χ : Aut L.val →* Cp 2) : ∃ (i : Bool × Bool) (x : L.val),
      x ≠ 0 ∧ x^2 = algebraMap Base L.val (r i) ∧ E χ x := by
    obtain ⟨x,a,hx,ha,he⟩ := eigen hz χ
    have hn : a ≠ 0 := by
      intro h
      rw [h,map_zero] at ha
      exact pow_ne_zero _ hx ha
    obtain ⟨i,b,hb,hbi⟩ := hr a hn x ha
    refine ⟨i,x / algebraMap Base L.val b,div_ne_zero hx ((map_ne_zero _).mpr hb),?_,?_⟩
    · rw [div_pow,ha,hbi,map_mul,map_pow,mul_comm]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr hb))
    · intro g
      rw [map_div₀,he,g.commutes,mul_div_assoc]
  choose i x hx ha he using hyp
  have hi : Function.Injective i := by
    intro χ ψ h
    have hs : x χ ^ 2 = x ψ ^ 2 := by rw [ha,ha,h]
    have e : E ψ (x χ) := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with e | e
      · rw [e]; exact he ψ
      · intro g
        rw [e,map_neg,he ψ g,mul_neg]
    apply MonoidHom.ext
    intro g
    apply rootsHom_inj hz
    apply Units.ext
    apply (algebraMap Base L.val).injective
    exact mul_right_cancel₀ (hx χ) ((he χ g).symm.trans (e g))
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective i hi

section Radicals

def PUnitAt (p : ℕ) (x : Ω) : Prop :=
  x ≠ 0 ∧ IsIntegral ℤ x ∧ ∃ n : ℕ, IsIntegral ℤ ((p : Ω)^n / x)

omit [Fact p.Prime] in
lemma PUnitAt.map {x : Ω} (h : PUnitAt p x) (σ : Γ) : PUnitAt p (σ x) := by
  obtain ⟨hne,hi,n,hn⟩ := h
  refine ⟨(map_ne_zero σ).mpr hne,hi.map σ,n,?_⟩
  simpa only [map_div₀,map_pow,map_natCast] using hn.map σ

lemma PUnitAt.root {x : Ω} (h : PUnitAt p (x^p)) : PUnitAt p x := by
  obtain ⟨hne,hi,n,hn⟩ := h
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun hx => hne (by rw [hx,zero_pow hp.ne']),hi.of_pow hp,n,?_⟩
  apply IsIntegral.of_pow hp
  rw [div_pow, ← pow_mul, show n*p = n*(p-1) + n by
    rw [← Nat.mul_succ, show (p-1).succ = p by omega], pow_add,mul_div_assoc]
  exact (((isIntegral_natCast (R := ℤ) (B := Ω) p).pow _)).mul hn

omit [Fact p.Prime] in
lemma inertia_root {M : FieldIn} {P : Ideal (𝓞 M)} [P.IsMaximal] (hp : (p : 𝓞 M) ∉ P)
    {g : Aut M} (hg : g ∈ P.inertia (Aut M))
    (x : 𝓞 M) (hn : x ∉ P) (hpow : (g • x)^p = x^p) : g • x = x := by
  by_contra hne
  have hh := geom_sum₂_mul (g • x) x p
  rw [hpow,sub_self] at hh
  replace hh := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
  let f := Ideal.Quotient.mk P
  have he : f (g • x) = f x := Ideal.Quotient.eq.mpr (hg x)
  have hc := congrArg f hh
  simp only [map_sum,map_zero,map_mul,map_pow,he,geom_sum₂_self] at hc
  have h1 : (p : 𝓞 M ⧸ P) ≠ 0 := by
    rw [← map_natCast f]
    exact fun ht => hp (Ideal.Quotient.eq_zero_iff_mem.mp ht)
  exact mul_ne_zero h1 (pow_ne_zero _ (fun ht => hn (Ideal.Quotient.eq_zero_iff_mem.mp ht))) hc

omit [Fact p.Prime] in
lemma inertia_root_abs {M : FieldIn} [Normal Base M] {P : Ideal (𝓞 M)} [P.IsMaximal]
    (hp : (p : 𝓞 M) ∉ P) {g : Γ} (hg : res M g ∈ P.inertia (Aut M))
    {x : Ω} (hx : x ∈ M) (hu : PUnitAt p x) (he : g (x^p) = x^p) : g x = x := by
  obtain ⟨hne,hi,n,hn⟩ := hu
  let t : M := ⟨x,hx⟩
  let f := M.val.restrictScalars ℤ
  have int (a : M) : IsIntegral ℤ (f a) → IsIntegral ℤ a := (isIntegral_algHom_iff f f.injective).mp
  let a : 𝓞 M := ⟨t,int t hi⟩
  have hb : IsIntegral ℤ ((p : M)^n / t) := by
    apply int
    rw [map_div₀, map_pow, map_natCast]
    exact hn
  let b : 𝓞 M := ⟨_,hb⟩
  have hab : a*b = (p : 𝓞 M)^n := by
    apply RingOfIntegers.coe_injective
    rw [map_mul,map_pow,map_natCast]
    exact mul_div_cancel₀ _ (show t ≠ 0 from fun ht => hne (congrArg Subtype.val ht))
  have ha : a ∉ P := fun h => hp ((inferInstance : P.IsPrime).mem_of_pow_mem n
    (hab ▸ P.mul_mem_right b h))
  have hu : (res M g • a)^p = a^p := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_pow]
    apply M.val.injective
    rw [map_pow,map_pow]
    change ((algebraMap M Ω) (g.restrictNormal M t))^p = x^p
    rw [g.restrictNormal_commutes, ← map_pow]
    exact he
  have he' : g.restrictNormal M t = t := congrArg (algebraMap (𝓞 M) M)
    (inertia_root hp hg a ha hu)
  exact (g.restrictNormal_commutes M t).symm.trans (by rw [he']; rfl)

def cover (L : FieldIn) (S : Set Ω) : FieldIn :=
  IntermediateField.normalClosure Base (L ⊔ IntermediateField.adjoin Base S : FieldIn) Ω

lemma cover_le (L : FieldIn) (S : Set Ω) : L ⊔ IntermediateField.adjoin Base S ≤ cover L S :=
  IntermediateField.le_normalClosure _

lemma cover_finite {L : FieldIn} [FiniteDimensional Base L] {S : Set Ω} (hS : S.Finite) :
    FiniteDimensional Base (cover L S) := by
  have := hS.to_subtype
  have := IntermediateField.finiteDimensional_adjoin (S := S)
    (fun x _ => Algebra.IsIntegral.isIntegral (R := Base) x)
  unfold cover
  infer_instance

instance (L : FieldIn) (S : Set Ω) : IsGalois Base (cover L S) :=
  IsGalois.normalClosure _ _ _

omit [Fact p.Prime] in
lemma cover_away {L : FieldIn} [FiniteDimensional Base L] [IsGalois Base L]
    (hl : Away p L) {S : Set Ω} (hS : S.Finite) (hs : ∀ x ∈ S, PUnitAt p x ∧ x^p ∈ L) :
    Away p (cover L S) := by
  let M := cover L S
  have : FiniteDimensional Base M := cover_finite hS
  intro P hP hp
  rw [← inertia_size, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  intro g hg
  obtain ⟨σ,rfl⟩ := res_surj M g
  have hL : L ≤ M := le_sup_left.trans (cover_le L S)
  have hfix (x : Ω) (hx : x ∈ L) : σ x = x :=
    (σ.restrictNormal_commutes M (IntermediateField.inclusion hL ⟨x,hx⟩)).symm.trans
      (congrArg Subtype.val (inertia_trivial hL hl P hp _ hg ⟨x,hx⟩))
  have hmap {K : FieldIn} [Normal Base K] (τ : Γ) {x : Ω} (hx : x ∈ K) : τ x ∈ K :=
    (IntermediateField.normal_iff_forall_map_le'.mp inferInstance τ) ⟨x,hx,rfl⟩
  rw [← MonoidHom.mem_ker, ker_res, ← Subgroup.zpowers_le, ← IntermediateField.le_iff_le]
  unfold M cover
  rw [IntermediateField.normalClosure_def'', iSup_le_iff]
  intro τ
  rw [IntermediateField.map_sup, IntermediateField.adjoin_map, sup_le_iff,
    IntermediateField.adjoin_le_iff]
  constructor
  · exact le_trans (IntermediateField.normal_iff_forall_map_le'.mp inferInstance τ)
      ((IntermediateField.le_iff_le _ _).mpr (Subgroup.zpowers_le.mpr
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr hfix)))
  · rintro _ ⟨x,hx,rfl⟩
    have hmem : x ∈ M := (show IntermediateField.adjoin Base S ≤ M from le_sup_right.trans (cover_le L S)) (IntermediateField.subset_adjoin _ _ hx)
    have hτ := hmap τ hmem
    have ht : (τ x)^p ∈ L := by rw [← map_pow]; exact hmap τ (hs x hx).2
    have hσ := inertia_root_abs hp hg hτ ((hs x hx).1.map τ) (hfix _ ht)
    change τ x ∈ IntermediateField.fixedField (Subgroup.zpowers σ)
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨n,rfl⟩ := hf
    exact show (σ ^ n) (τ x) = τ x from by
      change (σ ^ n) • τ x = τ x
      exact (show σ ^ n ∈ MulAction.stabilizer Γ (τ x) from
        Subgroup.zpow_mem _ (show σ ∈ MulAction.stabilizer Γ (τ x) from hσ) _)
end Radicals

def Enough (p : ℕ) (L : Layers p) : Prop :=
  ∃ M : Layers p, L.val ≤ M.val ∧
    p ^ (Nat.card (Aut L.val) + 1) ≤ Nat.card (((proj L).ker.map (proj M)) →* Cp p)

/-- 一族特征的公共核取正规核后，对应的扩张仍为 p-扩张。 -/
lemma enough_characters (L : Layers p) (M : FieldIn) [FiniteDimensional Base M]
    [IsGalois Base M] (le : L.val ≤ M) (hu : Away p M)
    {I : Type*} (χ : I → (L.val.fixingSubgroup →* Cp p)) (hi : Function.Injective χ)
    (hc : p ^ (Nat.card (Aut L.val) + 1) ≤ Nat.card I)
    (hk : ∀ i σ, σ.val ∈ M.fixingSubgroup → χ i σ = 1) : Enough p L := by
  let D := L.val.fixingSubgroup
  have dn : D.Normal := (InfiniteGalois.normal_iff_isGalois _).mpr L.property.gal
  let H := (⨅ i, (χ i).ker).map D.subtype
  let N := H.normalCore
  have hn : N ≤ D := H.normalCore_le.trans (Subgroup.map_subtype_le _)
  have hm : M.fixingSubgroup ≤ N := by
    have : M.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).mpr inferInstance
    apply Subgroup.normal_le_normalCore.mpr
    intro σ hσ
    exact ⟨⟨σ,IntermediateField.fixingSubgroup_le le hσ⟩,
      Subgroup.mem_iInf.mpr fun i => hk _ _ hσ, rfl⟩
  have op : IsOpen (N : Set Γ) := Subgroup.isOpen_mono hm M.fixingSubgroup_isOpen
  let K := IntermediateField.fixedField N
  have he : K.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N,N.isClosed_of_isOpen op⟩
  have hfin : FiniteDimensional Base K :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [he]; exact op)
  have hgal : IsGalois Base K := (InfiniteGalois.normal_iff_isGalois K).mp (by rw [he]; infer_instance)
  have hle : K ≤ M := (IntermediateField.fixedField_le hm).trans_eq
    (InfiniteGalois.fixedField_fixingSubgroup M)
  have hpg : IsPGroup p (Aut K) := by
    intro τ
    obtain ⟨x,rfl⟩ := res_surj K τ
    obtain ⟨k,hx⟩ := L.property.pg (proj L x)
    rw [← map_pow, ← MonoidHom.mem_ker, proj_ker] at hx
    refine ⟨k+1,?_⟩
    rw [← map_pow, ← MonoidHom.mem_ker,ker_res,he,pow_succ,pow_mul]
    intro g
    rw [← conj_pow]
    let v : D := ⟨_,dn.conj_mem _ hx g⟩
    refine ⟨v^p,Subgroup.mem_iInf.mpr fun i => ?_,rfl⟩
    rw [MonoidHom.mem_ker,map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans (cp_card p).dvd)
  let J : Layers p := ⟨K,hfin,hgal,hpg,away_down hle hu⟩
  have hj : L.val ≤ J.val := (IntermediateField.le_iff_le _ _).mpr hn
  refine ⟨J,hj,?_⟩
  rw [proj_ker]
  let f : D →* D.map (proj J) :=
    ((proj J).comp D.subtype).codRestrict _ (fun x => ⟨x,x.property,rfl⟩)
  have hs : Function.Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hf (i : I) : f.ker ≤ (χ i).ker := by
    intro x hx
    have h : x.val ∈ (proj J).ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    rw [proj_ker,show J.val.fixingSubgroup = N from he] at h
    obtain ⟨y,hy,hyx⟩ := H.normalCore_le h
    have h' : y = x := Subtype.ext hyx
    rw [← h']
    exact Subgroup.mem_iInf.mp hy i
  choose ψ hψ using fun i => lift_factor f hs (χ i) (hf i)
  have hψi : Function.Injective ψ := fun i j hij => hi (by rw [← hψ, ← hψ, hij])
  have := J.property.fin
  have : Finite (D.map (proj J) →* Cp p) :=
    Finite.of_injective (fun t : D.map (proj J) →* Cp p => ⇑t)
      (fun _ _ hh => MonoidHom.ext (congrFun hh))
  exact hc.trans (Nat.card_le_card_of_injective ψ hψi)

section UnitClasses
variable (K : Type*) [Field K] [NumberField K]

abbrev FreeU := (𝓞 K)ˣ ⧸ (NumberField.Units.torsion K)
def powSub (p : ℕ) : Subgroup (FreeU K) := (powMonoidHom (α := FreeU K) p).range
instance powSubNormal (p : ℕ) : (powSub K p).Normal := ⟨fun a ha b => by
  rw [mul_comm b, mul_inv_cancel_right]; exact ha⟩
abbrev UClass (p : ℕ) := FreeU K ⧸ powSub K p
def unitClass (p : ℕ) : (𝓞 K)ˣ →* UClass K p :=
  (QuotientGroup.mk' _).comp (QuotientGroup.mk' (NumberField.Units.torsion K))

omit [NumberField K] in
lemma unitClass_surj (p : ℕ) : Function.Surjective (unitClass K p) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

lemma unitClass_card (p : ℕ) : Nat.card (UClass K p) = p ^ NumberField.Units.rank K := by
  have h := AddSubgroup.index_range_nsmul (Additive (FreeU K)) p
  rw [NumberField.Units.finrank_modTorsion] at h
  exact h

omit [NumberField K] in
lemma unitClass_pow (p : ℕ) (u : (𝓞 K)ˣ) : unitClass K p (u^p) = 1 := by
  unfold unitClass
  rw [MonoidHom.comp_apply,map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩

omit [NumberField K] in
lemma unitClass_torsion (p : ℕ) (u : NumberField.Units.torsion K) :
    unitClass K p u.val = 1 := by
  have he : QuotientGroup.mk' (NumberField.Units.torsion K) u.val = 1 :=
    (QuotientGroup.eq_one_iff _).mpr u.property
  rw [unitClass,MonoidHom.comp_apply,he,map_one]

lemma nonsquare_unit : ∃ t : NumberField.Units.torsion K, ∀ u : (𝓞 K)ˣ, u^2 ≠ t.val := by
  by_contra! h
  let f : NumberField.Units.torsion K → NumberField.Units.torsion K := fun t => t ^ 2
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨u,hu⟩ := h t
    have hu' : u ∈ NumberField.Units.torsion K := by
      rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      have ht : t.val ∈ NumberField.Units.torsion K := t.property
      change IsOfFinOrder t.val at ht
      rw [isOfFinOrder_iff_pow_eq_one] at ht
      obtain ⟨k,hk,hk'⟩ := ht
      exact ⟨2*k,by positivity,by rw [pow_mul,hu,hk']⟩
    exact ⟨⟨u,hu'⟩,Subtype.ext hu⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  let t : NumberField.Units.torsion K := ⟨-1,by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2,by decide,by simp⟩⟩
  have e : t = 1 := hi (by apply Subtype.ext; simp [f,t])
  have he : (-1 : 𝓞 K) = 1 := congrArg (fun x : NumberField.Units.torsion K => x.val.val) e
  norm_num at he

lemma unit_root {u : (𝓞 K)ˣ} {x : K} (h : x ^ p = (u : K)) :
    ∃ a : (𝓞 K)ˣ, a ^ p = u := by
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := 𝓞 K) (x := x) (Fact.out : p.Prime).pos
    (by rw [h]; exact isIntegral_algebraMap)
  have h' : y ^ p = u.val := RingOfIntegers.coe_injective (by rw [map_pow,hy]; exact h)
  have hu : IsUnit y := (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
    (by rw [h']; exact u.isUnit)
  exact ⟨hu.unit,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h')⟩

lemma min_divisor (p : ℕ) [Fact p.Prime] :
    ∃ b : 𝓞 K, b ≠ 0 ∧ b ∣ (p : 𝓞 K) ∧
      ∀ (u : (𝓞 K)ˣ) (y : K), y^2 ≠ (b : K) * u := by
  have hnu : ¬IsUnit (p : 𝓞 K) := by
    have hpi : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
        (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime)))
    let P := Ideal.span {(p : ℤ)}
    obtain ⟨Q⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 K)))
    have := Q.property.2
    have hm : (p : 𝓞 K) ∈ Q.val := by
      simpa using (Ideal.mem_of_liesOver Q.val P (p : ℤ)).mp (Ideal.subset_span (by simp))
    exact fun h => Q.property.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hm h)
  let S := {a : 𝓞 K | a ∣ (p : 𝓞 K) ∧ ¬IsUnit a}
  obtain ⟨b,⟨hb,hb'⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min S ⟨p,dvd_rfl,hnu⟩
  have hp0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hb0 := ne_zero_of_dvd_ne_zero hp0 hb
  refine ⟨b,hb0,hb,fun u y hy => ?_⟩
  have h : y^2 = algebraMap (𝓞 K) K (b * u.val) := by rw [map_mul]; exact hy
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := 𝓞 K) (x := y) (n := 2) (by decide) (by rw [h]; exact isIntegral_algebraMap)
  have he : a^2 = b * u.val := RingOfIntegers.coe_injective (by rw [map_pow,ha,h])
  have he' : b = a * (a * (↑u⁻¹ : 𝓞 K)) := by
    rw [← mul_assoc, ← sq,he,mul_assoc,Units.mul_inv,mul_one]
  have hna : ¬IsUnit a := fun hh => hb' (he'.symm ▸ hh.mul (hh.mul u⁻¹.isUnit))
  have hd : a ∣ b := ⟨_,he'⟩
  exact hmin a ⟨hd.trans hb,hna⟩ ⟨ne_zero_of_dvd_ne_zero hb0 hd,_,fun h =>
    hna (isUnit_of_mul_isUnit_left h),he'⟩
end UnitClasses

section Representatives
variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
lemma coe_div_units (u v : (𝓞 K)ˣ) : ((u/v : (𝓞 K)ˣ) : K) = (u:K) / (v:K) := by
  apply (eq_div_iff (NumberField.Units.coe_ne_zero v)).mpr
  rw [← NumberField.Units.coe_mul,div_mul_cancel]

lemma unit_reps_two :
    ∃ r : Bool × UClass K 2 → (𝓞 K)ˣ, ∀ i j (x : K), x^2 = (r i : K) / (r j : K) → i = j := by
  obtain ⟨t,ht⟩ := nonsquare_unit K
  let f := unitClass K 2
  let v := Function.surjInv (unitClass_surj K 2)
  have hv (i : UClass K 2) : f (v i) = i := Function.surjInv_eq _ i
  let r := fun i : Bool × UClass K 2 => (if i.1 then t.val else 1) * v i.2
  have hr (i) : f (r i) = i.2 := by
    have hh : f t.val = 1 := unitClass_torsion _ _ _
    simp only [r,map_mul,hv]
    split <;> simp [hh]
  refine ⟨r,?_⟩
  intro i j x hx
  rw [← coe_div_units] at hx
  obtain ⟨a,ha⟩ := unit_root (p := 2) K hx
  have h' : i.2 = j.2 := by
    have he : f (a^2) = 1 := unitClass_pow _ _ _
    rw [ha,map_div,hr,hr,div_eq_one] at he
    exact he
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  change i = j at h'
  subst j
  cases b <;> cases c
  · rfl
  · exact (ht a⁻¹ (by rw [inv_pow,ha]; simp [r])).elim
  · exact (ht a (by rw [ha]; simp [r])).elim
  · rfl

lemma dyadic_reps :
    ∃ r : Bool × Bool × UClass K 2 → 𝓞 K, (∀ i, r i ∣ (2 : 𝓞 K)) ∧
      ∀ i j (x : K), x^2 = (r i : K) / (r j : K) → i = j := by
  obtain ⟨b,hb,hb',hn⟩ := min_divisor K 2
  obtain ⟨v,hv⟩ := unit_reps_two K
  let r := fun i : Bool × Bool × UClass K 2 => (if i.1 then b else 1) * (v i.2).val
  refine ⟨r,fun i => ?_,?_⟩
  · unfold r
    apply dvd_trans (mul_dvd_mul (dvd_refl _) (isUnit_iff_dvd_one.mp (v i.2).isUnit))
    rw [mul_one]
    split
    · exact hb'
    · exact one_dvd _
  have he (i j : Bool × UClass K 2) (x : K) :
      x^2 ≠ (r (true,i) : K) / (r (false,j) : K) := by
    have h := hn (v i / v j) x
    rw [coe_div_units,← mul_div_assoc] at h
    simpa only [r, if_true, Bool.false_eq_true, if_false, one_mul,
      RingOfIntegers.coe_eq_algebraMap, map_mul] using h
  rintro ⟨a,i⟩ ⟨c,j⟩ x hx
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
  cases a <;> cases c
  · exact Prod.ext rfl (hv _ _ x (by simpa [r] using hx))
  · exact (he j i x⁻¹ (by rw [inv_pow,hx,inv_div])).elim
  · exact (he i j x hx).elim
  · exact Prod.ext rfl (hv _ _ x (by
      simpa [r, RingOfIntegers.coe_eq_algebraMap, mul_div_mul_left _ _ hbK] using hx))
end Representatives
section Kummer

variable {F : FieldIn}

lemma fixed_zeta {ζ : Ω} (hz : IsPrimitiveRoot ζ p) (hzF : ζ ∈ F)
    (σ : F.fixingSubgroup) {y : Ω} (hy : y^p = 1) : σ.val y = y := by
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hy
  exact (F.mem_fixingSubgroup_iff _).mp σ.property _ (F.toSubalgebra.pow_mem hzF i)

def radChar {ζ : Ω} (hz : IsPrimitiveRoot ζ p) (hzF : ζ ∈ F) (x : Ω)
    (hx : x ≠ 0) (hxF : x^p ∈ F) : F.fixingSubgroup →* rootsOfUnity p Ω := by
  have he (σ : F.fixingSubgroup) : (σ.val x / x)^p = 1 := by
    rw [div_pow,← map_pow,(F.mem_fixingSubgroup_iff _).mp σ.property _ hxF,
      div_self (pow_ne_zero _ hx)]
  refine { toFun := fun σ => rootsOfUnity.mkOfPowEq _ (he σ)
           map_one' := ?_
           map_mul' := ?_ }
  · apply rootsOfUnity.coe_injective
    exact div_self hx
  · intro σ τ
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val x) / x = σ.val x / x * (τ.val x / x)
    have h := fixed_zeta hz hzF σ (he τ)
    rw [map_div₀] at h
    rw [← h]
    have hσ : σ.val x ≠ 0 := (map_ne_zero _).mpr hx
    field_simp

lemma radChar_kernel {ζ : Ω} (hz : IsPrimitiveRoot ζ p) (hzF : ζ ∈ F)
    {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) (hxF : x^p ∈ F) (hyF : y^p ∈ F)
    (h : radChar hz hzF x hx hxF = radChar hz hzF y hy hyF) : x / y ∈ F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hh := congrArg (fun z : rootsOfUnity p Ω => (z.val : Ω))
    (DFunLike.congr_fun h ⟨σ,hσ⟩)
  change σ x / x = σ y / y at hh
  rw [map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr hy) hy]
  rw [div_eq_div_iff hx hy] at hh
  exact hh.trans (mul_comm _ _)

lemma punit_of_dvd (u : 𝓞 F) (hd : u ∣ (p : 𝓞 F)) :
    PUnitAt p (algebraMap F Ω (u : F)) := by
  obtain ⟨v,hv⟩ := hd
  have he : (p : Ω) = algebraMap F Ω (u : F) * algebraMap F Ω (v : F) := by
    simpa only [map_natCast,map_mul] using! congrArg (algebraMap (𝓞 F) Ω) hv
  have hu : algebraMap F Ω (u : F) ≠ 0 := left_ne_zero_of_mul
    (he ▸ (show (p : Ω) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  refine ⟨hu,u.isIntegral_coe.algebraMap,1,?_⟩
  rw [pow_one,he,mul_div_cancel_left₀ _ hu]
  exact v.isIntegral_coe.algebraMap

lemma dyadic_growth (L : Layers 2) : Enough 2 L := by
  have := L.property.fin
  have := L.property.gal
  have := numberField L.val
  let I := Bool × Bool × UClass L.val 2
  have hi : Nat.card (UClass L.val 2) ≠ 0 := by rw [unitClass_card]; positivity
  have := Nat.finite_of_card_ne_zero hi
  have hc : 2^(Nat.card (Aut L.val)+1) ≤ Nat.card I := by
    rw [IsGalois.card_aut_eq_finrank, ← units_rank, pow_succ,pow_succ]
    simp only [I,Nat.card_prod,unitClass_card,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
    exact le_of_eq (by ring)
  obtain ⟨a,ha,he⟩ := dyadic_reps L.val
  choose x hx using fun i : I =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap L.val Ω (a i : L.val)) (n := 2) (by decide)
  have hu (i : I) : PUnitAt 2 (x i) := by
    apply PUnitAt.root
    rw [hx]
    exact punit_of_dvd _ (by simpa using ha i)
  have hm (i : I) : x i ^ 2 ∈ L.val := by rw [hx]; exact (a i : L.val).property
  have hz := IsPrimitiveRoot.neg_one (R := Ω) 0 (by decide)
  have hF : (-1 : Ω) ∈ L.val := L.val.neg_mem L.val.one_mem
  let c (i : I) := radChar hz hF (x i) (hu i).1 (hm i)
  let e : rootsOfUnity 2 Ω ≃* Cp 2 := mulEquivOfPrimeCardEq hz.card_rootsOfUnity (cp_card 2)
  let χ := fun i => e.toMonoidHom.comp (c i)
  have hχ : Function.Injective χ := by
    intro i j hij
    have h : c i = c j := MonoidHom.ext fun σ => e.injective (DFunLike.congr_fun hij σ)
    have hxy := radChar_kernel hz hF (hu i).1 (hu j).1 (hm i) (hm j) h
    apply he i j ⟨_,hxy⟩
    apply (algebraMap L.val Ω).injective
    rw [map_pow,map_div₀,← hx,← hx]
    exact div_pow (x i) (x j) 2
  let M := cover L.val (Set.range x)
  have : FiniteDimensional Base M := cover_finite (Set.finite_range _)
  have hle : L.val ⊔ IntermediateField.adjoin Base (Set.range x) ≤ M := cover_le _ _
  have hm' : Away 2 M := cover_away L.property.away (Set.finite_range _) (by
    rintro _ ⟨i,rfl⟩; exact ⟨hu i,hm i⟩)
  apply enough_characters L M (le_sup_left.trans hle) hm' χ hχ hc
  intro i σ hσ
  have hxM : x i ∈ M :=
    (show IntermediateField.adjoin Base (Set.range x) ≤ M from le_sup_right.trans hle)
      (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  suffices c i σ = 1 by rw [show χ i σ = e (c i σ) from rfl,this,map_one]
  apply rootsOfUnity.coe_injective
  change σ.val (x i) / x i = 1
  rw [(M.mem_fixingSubgroup_iff _).mp hσ _ hxM,div_self (hu i).1]

end Kummer

section Cyclo

abbrev Delta (p : ℕ) := (ZMod p)ˣ

lemma delta_card (p : ℕ) [hp : Fact p.Prime] : Nat.card (Delta p) = p-1 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out]

variable {ζ : Ω}

lemma cyc_fix (hz : IsPrimitiveRoot ζ p) (σ : Γ) :
    hz.autToPow Base σ = 1 ↔ σ ζ = ζ := by
  have h := hz.autToPow_spec Base σ
  constructor
  · intro he
    rw [he,Units.val_one,ZMod.val_one,pow_one] at h
    exact h.symm
  · intro he
    apply Units.ext
    apply ZMod.val_injective
    rw [Units.val_one,ZMod.val_one]
    exact hz.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt
      (by rw [h,he,pow_one])

lemma cyc_ker (hz : IsPrimitiveRoot ζ p) (L : FieldIn) [Normal Base L] :
    (cover L {ζ}).fixingSubgroup = L.fixingSubgroup ⊓ (hz.autToPow Base).ker := by
  let D := L.fixingSubgroup ⊓ (hz.autToPow Base).ker
  apply le_antisymm
  · refine le_inf (IntermediateField.fixingSubgroup_le (le_sup_left.trans (cover_le _ _))) ?_
    intro σ hσ
    rw [MonoidHom.mem_ker,cyc_fix]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ ζ
      ((show IntermediateField.adjoin Base {ζ} ≤ cover L {ζ} from le_sup_right.trans
        (cover_le _ _)) (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  · rw [← IntermediateField.le_iff_le]
    unfold cover
    rw [IntermediateField.normalClosure_def'',iSup_le_iff]
    intro τ
    rw [IntermediateField.map_sup,IntermediateField.adjoin_map,sup_le_iff,
      IntermediateField.adjoin_le_iff]
    constructor
    · exact le_trans (IntermediateField.normal_iff_forall_map_le'.mp inferInstance τ)
        ((IntermediateField.le_iff_le _ _).mpr inf_le_left)
    · rintro _ ⟨x,hx,rfl⟩
      obtain rfl := Set.mem_singleton_iff.mp hx
      change τ x ∈ IntermediateField.fixedField D; rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      rw [← hz.autToPow_spec Base τ,map_pow,(cyc_fix hz σ).mp hσ.2]

lemma cyc_surj (hp : p ≠ 2) (hz : IsPrimitiveRoot ζ p) :
    Function.Surjective (hz.autToPow Base) := by
  let F := cover ⊥ {ζ}
  have : FiniteDimensional Base F := cover_finite (Set.finite_singleton _)
  have := numberField F
  have hm : ζ ∈ F := (show IntermediateField.adjoin Base {ζ} ≤ F from le_sup_right.trans
    (cover_le _ _)) (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  have hzF : IsPrimitiveRoot (⟨ζ,hm⟩ : F) p :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap F Ω) hz (algebraMap F Ω).injective
  have hi := (IsCyclotomicExtension.zeta_spec 4 ℚ Base).map_of_injective
    (algebraMap Base F).injective
  have hq : Nat.Coprime 4 p := by
    rw [show 4 = 2^2 by decide]
    exact ((Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr hp.symm).pow_left _
  have he := hi.lcm_totient_le_finrank hzF (Polynomial.cyclotomic.irreducible_rat
    (Nat.lcm_pos (by decide) (Fact.out : p.Prime).pos))
  rw [hq.lcm_eq_mul,Nat.totient_mul hq,Nat.totient_prime (Fact.out : p.Prime),
    show Nat.totient 4 = 2 by decide,← finrank_mul_finrank ℚ Base F,base_rank,
    IntermediateField.finrank_eq_fixingSubgroup_index Ω] at he
  unfold F at he
  rw [cyc_ker hz,IntermediateField.fixingSubgroup_bot,top_inf_eq,Subgroup.index_ker] at he
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  rw [delta_card]
  exact le_antisymm (by simpa only [delta_card] using (Subgroup.card_le_card_group (hz.autToPow Base).range)) (by omega)

def joint (L : Layers p) (hz : IsPrimitiveRoot ζ p) : Γ →* Aut L.val × Delta p := (proj L).prod (hz.autToPow Base)

lemma joint_surj (hp : p ≠ 2) (L : Layers p) (hz : IsPrimitiveRoot ζ p) :
    Function.Surjective (joint L hz) := by
  have := L.property.fin
  let q := joint L hz
  have hd : Nat.card (Aut L.val) ∣ Nat.card q.range := by
    apply Subgroup.card_dvd_of_surjective ((MonoidHom.fst _ _).comp q.range.subtype)
    intro g
    obtain ⟨σ,rfl⟩ := proj_surj L g
    exact ⟨q.rangeRestrict σ,rfl⟩
  have he : Nat.card (Delta p) ∣ Nat.card q.range := by
    apply Subgroup.card_dvd_of_surjective ((MonoidHom.snd _ _).comp q.range.subtype)
    intro g
    obtain ⟨σ,rfl⟩ := cyc_surj hp hz g
    exact ⟨q.rangeRestrict σ,rfl⟩
  obtain ⟨n,hn⟩ := L.property.pg.exists_card_eq
  have hc : Nat.Coprime (Nat.card (Aut L.val)) (Nat.card (Delta p)) := by
    rw [hn,delta_card]
    apply Nat.Coprime.pow_left
    have h := (Fact.out : p.Prime)
    exact h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by have := h.two_le; omega)
      (Nat.sub_lt h.pos (by decide)))
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  apply le_antisymm (Subgroup.card_le_card_group _)
  rw [Nat.card_prod]
  exact Nat.le_of_dvd Nat.card_pos (hc.mul_dvd_of_dvd_of_dvd hd he)

lemma joint_equiv (hp : p ≠ 2) (L : Layers p) (hz : IsPrimitiveRoot ζ p) :
    ∃ e : Aut L.val × Delta p ≃* Aut (cover L.val {ζ}),
      ∀ σ, e (joint L hz σ) = res (cover L.val {ζ}) σ := by
  have := L.property.gal
  have hk : (joint L hz).ker = (res (cover L.val {ζ})).ker := by
    rw [ker_res,cyc_ker hz,joint,MonoidHom.ker_prod,proj_ker]
  obtain ⟨g,hg⟩ := lift_factor _ (joint_surj hp L hz) _ hk.le
  have hbij : Function.Bijective g := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
      intro x hx
      obtain ⟨σ,rfl⟩ := joint_surj hp L hz x
      change σ ∈ (joint L hz).ker
      rwa [hk,← hg]
    · intro y
      obtain ⟨σ,rfl⟩ := res_surj (cover L.val {ζ}) y
      exact ⟨_,DFunLike.congr_fun hg σ⟩
  exact ⟨MulEquiv.ofBijective g hbij,fun σ => DFunLike.congr_fun hg σ⟩

end Cyclo

/- 对 L 加入 p 次单位根。在所得域上构造 Kummer 特征，再沿分圆群取转移。
限制回原来的子群时，转移就是按逆分圆特征加权的共轭乘积。 -/
section Descent
variable {L F : FieldIn} {ζ : Ω}
variable (hz : IsPrimitiveRoot ζ p)
variable (s : Delta p → Γ) (hs : ∀ a, hz.autToPow Base (s a) = a)
  (hsL : ∀ a, s a ∈ L.fixingSubgroup)
  (hk : F.fixingSubgroup = L.fixingSubgroup ⊓ (hz.autToPow Base).ker)

def step (g : L.fixingSubgroup) (a : Delta p) : F.fixingSubgroup :=
  ⟨(s (hz.autToPow Base g.val * a))⁻¹ * g.val * s a,by
    rw [hk,Subgroup.mem_inf]
    exact ⟨mul_mem (mul_mem (inv_mem (hsL _)) g.property) (hsL _),by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hs,hs]; group⟩⟩

def descent (χ : F.fixingSubgroup →* rootsOfUnity p Ω) : L.fixingSubgroup →* rootsOfUnity p Ω where
  toFun g := ∏ a, χ (step hz s hs hsL hk g a)
  map_one' := by
    have h (a : Delta p) : step hz s hs hsL hk 1 a = 1 := by
      apply Subtype.ext
      simp [step]
    simp [h]
  map_mul' g h := by
    have he (a : Delta p) : step hz s hs hsL hk (g*h) a =
        step hz s hs hsL hk g (hz.autToPow Base h.val * a) * step hz s hs hsL hk h a := by
      apply Subtype.ext
      simp only [step,Subgroup.coe_mul,map_mul,mul_assoc]
      group
    simp_rw [he,map_mul,Finset.prod_mul_distrib]
    exact congrArg (· * _) (Equiv.prod_comp (Equiv.mulLeft (hz.autToPow Base h.val))
      (fun a => χ (step hz s hs hsL hk g a)))

def wt (a : Delta p) := ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val

def twistRoot (x : Ω) := ∏ a : Delta p, s a x ^ wt a

lemma twist_ne (x : Ω) (hx : x ≠ 0) : twistRoot s x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ ((map_ne_zero _).mpr hx)

lemma twist_desc (hzF : ζ ∈ F) (x : Ω) (hx : x ≠ 0) (hm : x ^ p ∈ F)
    (g : L.fixingSubgroup) (hg : g.val ∈ F.fixingSubgroup) :
    ((descent hz s hs hsL hk (radChar hz hzF x hx hm) g).val : Ω) =
      g.val (twistRoot s x) / twistRoot s x := by
  have hg1 : hz.autToPow Base g.val = 1 := (show g.val ∈ _ ⊓ (hz.autToPow Base).ker
    from hk ▸ hg).2
  let c := radChar hz hzF x hx hm
  have he (a : Delta p) : ((c (step hz s hs hsL hk g a)).val : Ω) =
      (g.val (s a x) / s a x) ^ wt a := by
    have hu : (g.val (s a x) / s a x)^p = 1 := by
      have hsa : s a (x^p) ∈ F := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup F,IntermediateField.mem_fixedField_iff]
        intro τ hτ
        have hd : (s a)⁻¹ * τ * s a ∈ F.fixingSubgroup := by
          rw [hk,Subgroup.mem_inf] at hτ ⊢
          refine ⟨mul_mem (mul_mem (inv_mem (hsL _)) hτ.1) (hsL _),?_⟩
          have ht : hz.autToPow Base τ = 1 := hτ.2
          rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,ht,mul_one,inv_mul_cancel]
        have e := (F.mem_fixingSubgroup_iff _).mp hd _ hm
        exact (s a).symm.injective (e.trans ((s a).symm_apply_apply _).symm)
      rw [div_pow,← map_pow,← map_pow,(F.mem_fixingSubgroup_iff _).mp hg _ hsa,
        div_self ((map_ne_zero _).mpr (pow_ne_zero _ hx))]
    change (s (hz.autToPow Base g.val * a))⁻¹ (g.val (s a x)) / x = _
    rw [hg1,one_mul,show (s a)⁻¹ (g.val (s a x)) / x = (s a)⁻¹ (g.val (s a x) / s a x)
      by rw [map_div₀,show (s a)⁻¹ (s a x) = x from (s a).symm_apply_apply x]]
    obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one hu
    rw [← hi,map_pow,← hz.autToPow_spec Base (s a)⁻¹,map_inv,hs, pow_right_comm]
    rfl
  let co : rootsOfUnity p Ω →* Ω := (_root_.Units.coeHom Ω).comp (rootsOfUnity p Ω).subtype
  change co (∏ a, c (step hz s hs hsL hk g a)) = _
  rw [map_prod,twistRoot,map_prod,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun a _ => (he a).trans (by rw [map_pow,div_pow])

end Descent

section Norm
variable {F : FieldIn}

def embedU (F : FieldIn) : (𝓞 F)ˣ →* Ω :=
  (algebraMap F Ω).toMonoidHom.comp ((algebraMap (𝓞 F) F).toMonoidHom.comp (_root_.Units.coeHom _))

lemma embed_inj (F : FieldIn) : Function.Injective (embedU F) :=
  (algebraMap F Ω).injective.comp (NumberField.Units.coe_injective F)

def actionU (σ : Aut F) : (𝓞 F)ˣ →* (𝓞 F)ˣ :=
  _root_.Units.map (RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom).toMonoidHom

def twistU (r : Delta p → Aut F) : (𝓞 F)ˣ →* (𝓞 F)ˣ :=
  ∏ a, (actionU (r a)) ^ wt a

lemma twistU_apply (r : Delta p → Aut F) (u : (𝓞 F)ˣ) :
    twistU r u = ∏ a, actionU (r a) u ^ wt a := by
  simp [twistU, MonoidHom.finsetProd_apply]

lemma twistU_embed [Normal Base F] (s : Delta p → Γ) (r : Delta p → Aut F)
    (hr : ∀ a, r a = res F (s a)) (u : (𝓞 F)ˣ) :
    embedU F (twistU r u) = twistRoot s (embedU F u) := by
  rw [twistU_apply,map_prod,twistRoot]
  apply Finset.prod_congr rfl
  intro a _
  rw [map_pow,hr]
  exact congrArg (· ^ wt a) ((s a).restrictNormal_commutes F (u:F))

lemma twist_primitive (s : Delta p → Γ) {ζ : Ω} (hz : IsPrimitiveRoot ζ p)
    (hs : ∀ a, hz.autToPow Base (s a) = a) : twistRoot s ζ = ζ ^ (p-1) := by
  have he (a : Delta p) : (s a ζ) ^ wt a = ζ := by
    rw [← hz.autToPow_spec Base (s a),hs,← pow_mul]
    apply Eq.trans _ (pow_one ζ)
    apply (hz.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.mpr
    rw [← hz.eq_orderOf,← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,wt,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Nat.cast_one]
    exact a.mul_inv
  simp only [twistRoot,he,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    delta_card]

lemma twist_tor [Normal Base F] [NumberField F] {ζ : Ω} (hz : IsPrimitiveRoot ζ p)
    (hm : ζ ∈ F) (s : Delta p → Γ) (hs : ∀ a, hz.autToPow Base (s a) = a)
    (r : Delta p → Aut F) (hr : ∀ a, r a = res F (s a)) :
    ∃ t : (𝓞 F)ˣ, IsOfFinOrder (twistU r t) ∧
      ∀ i j : Fin p, ∀ v : (𝓞 F)ˣ, (twistU r t)^i.val / (twistU r t)^j.val = v^p → i = j := by
  have hp := (Fact.out : p.Prime)
  have hzF : IsPrimitiveRoot (⟨ζ,hm⟩ : F) p :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap F Ω) hz (algebraMap F Ω).injective
  let z := (hzF.toInteger_isPrimitiveRoot.isUnit hp.ne_zero).unit
  have hz' : embedU F z = ζ := rfl
  have hzp : z ^ p = 1 := embed_inj F (by rw [map_pow,hz',hz.pow_eq_one,map_one])
  obtain ⟨t,ht⟩ := IsCyclic.exists_monoid_generator (α := NumberField.Units.torsion F)
  obtain ⟨n,hn⟩ := ht ⟨z,show IsOfFinOrder z from isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,hzp⟩⟩
  have ht' : t.val ^ n = z := congrArg Subtype.val hn
  let y := twistU r t.val
  have hy : embedU F (y ^ n) = ζ^(p-1) := by
    rw [show y = twistU r t.val from rfl,← map_pow,ht',twistU_embed s r hr,hz',twist_primitive s hz hs]
  have ht0 : IsOfFinOrder t.val := t.property
  have hyt : IsOfFinOrder (twistU r t.val) := by
    obtain ⟨k,hk,hkk⟩ := isOfFinOrder_iff_pow_eq_one.mp ht0
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [← map_pow,hkk,map_one]⟩
  refine ⟨t.val,hyt,?_⟩
  intro i j v hv
  have hv' : IsOfFinOrder v := by
    rw [isOfFinOrder_iff_pow_eq_one]
    obtain ⟨k,hk,hk'⟩ := isOfFinOrder_iff_pow_eq_one.mp hyt
    exact ⟨p*k,Nat.mul_pos hp.pos hk,by rw [pow_mul,← hv,div_pow,pow_right_comm _ i.val,
      pow_right_comm _ j.val,hk',one_pow,one_pow,div_one]⟩
  obtain ⟨m,hm'⟩ := ht ⟨v,hv'⟩
  have hv0 : t.val ^ m = v := congrArg Subtype.val hm'
  have he : y^i.val / y^j.val = v^p := hv
  have he' := congrArg (fun u => u ^ n) he
  rw [div_pow,pow_right_comm y i.val,pow_right_comm y j.val,← hv0,
    pow_right_comm _ p n,pow_right_comm t.val m n,ht',pow_right_comm z m p,hzp,
    one_pow,div_eq_one] at he'
  replace he' := congrArg (embedU F) he'
  rw [map_pow,hy,map_pow,hy,← pow_mul,← pow_mul] at he'
  have hmod := (hz.isOfFinOrder hp.ne_zero).pow_eq_pow_iff_modEq.mp he'
  rw [← hz.eq_orderOf,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul] at hmod
  have hne : ((p-1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_sub hp.one_le,ZMod.natCast_self,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hmod' := congrArg ZMod.val (mul_left_cancel₀ hne hmod)
  exact Fin.ext (by simpa [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using hmod')

end Norm

/- 在对数嵌入下，补上一维常数后，单位格上的加权和与无穷位上的加权置换和相似。
先把特征多项式的等式降到整数，再模 p。置换表示的每个轨道都贡献一个
特征值 −1 的向量，故单位格模 p 上的像至少有 [L : Base] 维。 -/
section Matrix
open Matrix
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fact p.Prime] in
lemma charpoly_transport (M : Matrix J J ℤ) (N : Matrix I I ℤ) (B : Matrix I J ℝ)
    (hi : Function.Injective B.mulVec) (hc : Fintype.card J = Fintype.card I)
    (he : B * M.map (Int.castRingHom ℝ) = N.map (Int.castRingHom ℝ) * B) :
    (M.map (Int.castRingHom (ZMod p))).charpoly = (N.map (Int.castRingHom (ZMod p))).charpoly := by
  let b := B.mulVecLin
  have hb : Function.Bijective b :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := b)
      (by simpa using hc)).mp hi⟩
  let e := LinearEquiv.ofBijective b hb
  have h : e.conj (M.map (Int.castRingHom ℝ)).toLin' = (N.map (Int.castRingHom ℝ)).toLin' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change e ((M.map (Int.castRingHom ℝ)).toLin' (e.symm (e y))) = _
    rw [e.symm_apply_apply]
    change B *ᵥ ((M.map (Int.castRingHom ℝ)) *ᵥ y) = (N.map (Int.castRingHom ℝ)) *ᵥ B *ᵥ y
    rw [mulVec_mulVec,he,mulVec_mulVec]
  have hh := e.charpoly_conj (M.map (Int.castRingHom ℝ)).toLin'
  rw [h,charpoly_toLin',charpoly_toLin',charpoly_map,charpoly_map] at hh
  rw [charpoly_map,charpoly_map,Polynomial.map_injective _ (Int.cast_injective (α := ℝ)) hh]

lemma rank_bound {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (M : Module.End (ZMod p) V) :
    M.charpoly.rootMultiplicity (-1) ≤ finrank (ZMod p) (LinearMap.range M) := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  apply Submodule.finrank_mono
  intro v hv
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  clear hv
  induction k generalizing v with
  | zero => change v = 0 at hk; rw [hk]; exact (LinearMap.range M).zero_mem
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    have h := ih hk
    simp only [neg_smul,one_smul,
      sub_neg_eq_add] at h
    simpa using (LinearMap.range M).sub_mem h (LinearMap.mem_range_self M v)

variable {D : Type} [Fintype D] [DecidableEq D]

def orbitMatrix (D : Type) [DecidableEq D] (p : ℕ) [Fact p.Prime] :
    Matrix (D × Delta p) (D × Delta p) ℤ :=
  Matrix.of fun i j => if i.1 = j.1 then (wt (i.2⁻¹ * j.2) : ℤ) else 0

lemma orbit_apply {R : Type} [CommRing R] (x : D × Delta p → R) (i : D × Delta p) :
    ((orbitMatrix D p).map (Int.castRingHom R) *ᵥ x) i =
      ∑ a : Delta p, (wt a : R) * x (i.1,i.2*a) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  simp [orbitMatrix,ite_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft i.2) (fun j => (wt (i.2⁻¹ * j) : R) * x (i.1,j))]
  simp

lemma orbit_bound (D : Type) [Fintype D] [DecidableEq D] (p : ℕ) [Fact p.Prime] :
    Fintype.card D ≤ ((orbitMatrix D p).map (Int.castRingHom (ZMod p))).charpoly.rootMultiplicity (-1) := by
  let f := ((orbitMatrix D p).map (Int.castRingHom (ZMod p))).toLin'
  let b : (D → ZMod p) →ₗ[ZMod p] (D × Delta p → ZMod p) :=
    { toFun := fun x i => x i.1 * (i.2 : ZMod p)
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun a x => by ext i; simp [mul_assoc] }
  have hb : Function.Injective b := by
    intro x y h
    exact funext fun i => by simpa [b] using congrFun h (i,1)
  have he : LinearMap.range b ≤ Module.End.eigenspace f (-1) := by
    rintro _ ⟨x,rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    funext i
    rw [show f (b x) i = _ from orbit_apply (b x) i]
    have ht (a : Delta p) : (wt a : ZMod p) * b x (i.1,i.2*a) = b x i := by
      simp only [wt,ZMod.natCast_zmod_val,b,LinearMap.coe_mk,AddHom.coe_mk,Units.val_mul]
      rw [← mul_assoc (x i.1),mul_comm _ (x i.1 * _ * _),mul_assoc,Units.mul_inv,mul_one]
    simp_rw [ht,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,delta_card,nsmul_eq_mul,
      Nat.cast_sub (Fact.out : p.Prime).one_le,ZMod.natCast_self,Nat.cast_one,zero_sub,Pi.smul_apply,
      smul_eq_mul]
  have h := (Submodule.finrank_mono he).trans (LinearMap.finrank_eigenspace_le f (-1))
  rw [LinearMap.finrank_range_of_inj hb,Module.finrank_pi] at h
  simpa only [f,charpoly_toLin'] using h

end Matrix

section Lattice
open NumberField.Units Additive
variable {F : FieldIn} [NumberField F]
abbrev J (F : FieldIn) [NumberField F] := Fin (NumberField.Units.rank F)

def dataU (u : (𝓞 F)ˣ) := (exist_unique_eq_mul_prod F u).exists.choose

lemma dataU_spec (u : (𝓞 F)ˣ) :
    u = (dataU u).1.val * ∏ i, fundSystem F i ^ (dataU u).2 i :=
  (exist_unique_eq_mul_prod F u).exists.choose_spec

lemma dataU_eq {u : (𝓞 F)ˣ} {t : torsion F} {f : J F → ℤ}
    (h : u = t.val * ∏ i, fundSystem F i ^ f i) : dataU u = (t,f) :=
  (exist_unique_eq_mul_prod F u).unique (dataU_spec u) h

def coord (i : J F) : Additive (𝓞 F)ˣ →+ ℤ where
  toFun u := (dataU u.toMul).2 i
  map_zero' := by
    rw [toMul_zero,dataU_eq (u := 1) (t := 1) (f := 0) (by simp)]
    rfl
  map_add' u v := by
    rw [toMul_add]
    have h : dataU (u.toMul * v.toMul) = ((dataU u.toMul).1 * (dataU v.toMul).1,
        (dataU u.toMul).2 + (dataU v.toMul).2) := by
      apply dataU_eq
      simp only [Subgroup.coe_mul,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]
      rw [mul_mul_mul_comm,← dataU_spec,← dataU_spec]
    rw [h]
    rfl

lemma coord_tor (u : (𝓞 F)ˣ) (hu : IsOfFinOrder u) (i : J F) :
    coord i (Additive.ofMul u) = 0 := by
  change (dataU u).2 i = 0
  rw [dataU_eq (u := u) (t := ⟨u,hu⟩) (f := 0) (by simp)]
  rfl

def logAt (w : InfinitePlace F) : Additive (𝓞 F)ˣ →+ ℝ where
  toFun x := w.mult * Real.log (w (x.toMul:F))
  map_zero' := by simp
  map_add' x y := by simp [Real.log_mul,mul_add]

lemma log_decomp (u : (𝓞 F)ˣ) (w : InfinitePlace F) :
    logAt w (Additive.ofMul u) = ∑ i : J F, (coord i (Additive.ofMul u) : ℝ) *
      logAt w (Additive.ofMul (fundSystem F i)) := by
  obtain ⟨⟨t,f⟩,ht,_⟩ := exist_unique_eq_mul_prod F u
  have hf : ∀ i, coord i (Additive.ofMul u) = f i :=
    fun i => congrArg (fun d : torsion F × (J F → ℤ) => d.2 i) (dataU_eq (t := t) (f := f) ht)
  have h0 : logAt w (Additive.ofMul t.val) = 0 := by
    change (w.mult : ℝ) * Real.log (w (t.val : F)) = 0
    rw [(NumberField.Units.mem_torsion F).mp t.property w,Real.log_one,mul_zero]
  simp_rw [hf]
  change u = t.val * ∏ i, fundSystem F i ^ f i at ht
  rw [ht,ofMul_mul,map_add,h0,zero_add,ofMul_prod,map_sum]
  simp [ofMul_zpow,zsmul_eq_mul]

open Matrix
def logMatrix {I : Type} (w : I ≃ InfinitePlace F) : Matrix I (Option (J F)) ℝ :=
  Matrix.of fun i j => Option.elim j 1 fun k => logAt (w i) (ofMul (fundSystem F k))

lemma log_inj {I : Type} (w : I ≃ InfinitePlace F) : Function.Injective (logMatrix w).mulVec := by
  classical
  suffices ∀ x, (logMatrix w).mulVec x = 0 → x = 0 by
    intro x y he
    exact sub_eq_zero.mp (this _ (by rw [mulVec_sub,he,sub_self]))
  intro x hx
  have h (v : InfinitePlace F) : x none + ∑ k, logAt v (ofMul (fundSystem F k)) * x (some k) = 0 := by
    obtain ⟨i,rfl⟩ := w.surjective v
    simpa [mulVec,dotProduct,Fintype.sum_option,logMatrix] using congrFun hx i
  have h0 : x none = 0 := by
    have hh := Finset.sum_eq_zero (s := Finset.univ) (fun v _ => h v)
    rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun v k => logAt v (ofMul (fundSystem F k)) *
      x (some k))] at hh
    have hp (k : J F) : ∑ v, logAt v (ofMul (fundSystem F k)) = 0 :=
      NumberField.Units.sum_mult_mul_log (fundSystem F k)
    simpa [← Finset.sum_mul,hp, nsmul_eq_mul] using hh
  have hi := Fintype.linearIndependent_iff.mp (isMaxRank_fundSystem F)
  have he : ∑ k, x (some k) • logEmbedding F (ofMul (fundSystem F k)) = 0 := by
    ext v
    rw [Finset.sum_apply]
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm (x (some _)),h0,zero_add] using! h v.val
  exact funext fun j => by cases j with
    | none => exact h0
    | some k => exact hi _ he k

variable {D : Type} [Group D] [Fintype D] [DecidableEq D]

def matU (r : Delta p → Aut F) : Matrix (Option (J F)) (Option (J F)) ℤ :=
  Matrix.of fun i j => match i,j with
    | none,none => ∑ a : Delta p, (wt a : ℤ)
    | some k,some l => coord k (ofMul (twistU r (fundSystem F l)))
    | _,_ => 0

omit [DecidableEq D] in
lemma place_equiv [IsGalois Base F] (e : D × Delta p ≃* Aut F) :
    ∃ w : (D × Delta p) ≃ InfinitePlace F, ∀ i a u,
      logAt (w i) (ofMul (actionU (e (1,a)) u)) =
      logAt (w (i.1,i.2*a)) (ofMul u) := by
  classical
  have hu : Subsingleton (InfinitePlace Base) := by
    have h := units_rank (L := Base)
    rw [finrank_self,NumberField.Units.rank] at h
    exact Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let v := Classical.arbitrary (InfinitePlace F)
  let f := fun i => (e i)⁻¹ • v
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨g,hg⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
      (Subsingleton.elim (v.comap (algebraMap Base F)) (t.comap (algebraMap Base F)))
    exact ⟨e.symm g⁻¹,by simp [f,hg]⟩
  have hc : Fintype.card (D × Delta p) = Fintype.card (InfinitePlace F) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr e.toEquiv,IsGalois.card_aut_eq_finrank,
      ← units_rank,NumberField.Units.rank,Nat.sub_add_cancel Fintype.card_pos]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs,hc⟩),?_⟩
  have := complex_base
  have := NumberField.isTotallyComplex_of_algebra Base F
  have hmult (w : InfinitePlace F) : w.mult = 2 :=
    InfinitePlace.mult_isComplex ⟨w,IsTotallyComplex.isComplex w⟩
  intro i a u
  change ((f i).mult : ℝ) * Real.log (f i (e (1,a) (u:F))) =
    ((f (i.1,i.2*a)).mult : ℝ) * Real.log (f (i.1,i.2*a) (u:F))
  rw [hmult,hmult,show (i.1,i.2*a) = i * (1,a) by exact Prod.ext (mul_one i.1).symm rfl]
  unfold f
  rw [map_mul,_root_.mul_inv_rev,mul_smul]
  rfl

lemma lattice_relation (e : D × Delta p ≃* Aut F) (w : (D × Delta p) ≃ InfinitePlace F)
    (hw : ∀ i a u, logAt (w i) (ofMul (actionU (e (1,a)) u)) =
      logAt (w (i.1,i.2*a)) (ofMul u)) :
    logMatrix w * (matU (fun a => e (1,a))).map (Int.castRingHom ℝ) =
      (orbitMatrix D p).map (Int.castRingHom ℝ) * logMatrix w := by
  ext i j
  rw [Matrix.mul_apply]
  change _ = ((orbitMatrix D p).map (Int.castRingHom ℝ) *ᵥ fun k => logMatrix w k j) i
  rw [orbit_apply,Fintype.sum_option]
  cases j with
  | none => simp [logMatrix,matU]
  | some l =>
    simp [logMatrix,matU,mul_comm (logAt _ _)]
    rw [← log_decomp,twistU_apply,ofMul_prod,map_sum]
    simp [ofMul_pow,hw,nsmul_eq_mul,mul_comm]

lemma wt_sum (hp : p ≠ 2) : (∑ a : Delta p, (wt a : ZMod p)) = 0 := by
  let z := ∑ a : Delta p, (wt a : ZMod p)
  have he : z = -z := by
    unfold z
    rw [← Finset.sum_neg_distrib,← Equiv.sum_comp (Equiv.mulLeft (-1 : Delta p))
      (fun a => (wt a : ZMod p))]
    simp [wt,-Units.val_inv_eq_inv_val]
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h := (Fact.out : p.Prime).two_le
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 by rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact (mul_eq_zero.mp (show (2:ZMod p) * z = 0 by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he)).resolve_left htwo

def rep (_r : Delta p → Aut F) (x : Option (J F) → ZMod p) : (𝓞 F)ˣ :=
  ∏ j : J F, (fundSystem F j) ^ (x (some j)).val

lemma matU_apply (hp : p ≠ 2) (r : Delta p → Aut F) (x : Option (J F) → ZMod p) :
    (matU r).map (Int.castRingHom (ZMod p)) *ᵥ x =
      fun i => Option.elim i 0 fun j => (coord j (ofMul (twistU r (rep r x))) : ZMod p) := by
  ext i
  rw [Matrix.mulVec,dotProduct,Fintype.sum_option]
  cases i with
  | none => simp [matU,wt_sum hp]
  | some k =>
    simp [matU,rep,map_prod,ofMul_prod,ofMul_pow,mul_comm]

abbrev ImU (r : Delta p → Aut F) :=
  LinearMap.range ((matU r).map (Int.castRingHom (ZMod p))).toLin'

lemma imU_card [IsGalois Base F] (e : D × Delta p ≃* Aut F) :
    p ^ Nat.card D ≤ Nat.card (ImU (fun a => e (1,a))) := by
  classical
  let r := fun a => e (1,a)
  let M := (matU r).map (Int.castRingHom (ZMod p))
  obtain ⟨w,hw⟩ := place_equiv e
  have hc : Fintype.card (Option (J F)) = Fintype.card (D × Delta p) := by
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_congr w,NumberField.Units.rank,
      Nat.sub_add_cancel Fintype.card_pos]
  have h := orbit_bound D p
  rw [← charpoly_transport _ _ _ (log_inj w) hc (lattice_relation e w hw),← charpoly_toLin'] at h
  have hh : Nat.card D ≤ finrank (ZMod p) (ImU r) := by
    rw [Nat.card_eq_fintype_card]
    exact h.trans (rank_bound M.toLin')
  let := Fintype.ofFinite (ImU r)
  change _ ≤ Nat.card (ImU r)
  rw [@Nat.card_eq_fintype_card (ImU r),Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hh

lemma unit_sep (hp : p ≠ 2) (r : Delta p → Aut F) (t : (𝓞 F)ˣ)
    (ht : IsOfFinOrder (twistU r t))
    (ht' : ∀ i j : Fin p, ∀ v : (𝓞 F)ˣ, (twistU r t)^i.val / (twistU r t)^j.val = v^p → i = j) :
    ∃ u : ImU r × Fin p → (𝓞 F)ˣ, ∀ i j, ∀ v : (𝓞 F)ˣ, twistU r (u i) / twistU r (u j) = v ^ p → i = j := by
  let x := fun i : ImU r => i.property.choose
  let y := fun i : ImU r => rep r (x i)
  have hh (i : ImU r) : i.val =
      fun k => Option.elim k 0 fun j => (coord j (ofMul (twistU r (y i))) : ZMod p) :=
    i.property.choose_spec.symm.trans (matU_apply hp r (x i))
  refine ⟨fun i => y i.1 * t ^ i.2.val,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ v hv
  simp only [map_mul,map_pow] at hv
  have hij : i = j := by
    apply Subtype.ext
    rw [hh,hh]
    funext k
    cases k with
    | none => rfl
    | some k =>
      have h := congrArg (fun u => (coord k (ofMul u) : ZMod p)) hv
      simp only [ofMul_div,ofMul_mul,ofMul_pow,map_sub,map_add,map_nsmul,coord_tor _ ht,
        smul_zero,add_zero,nsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_self,zero_mul,sub_eq_zero] at h
      exact h
  subst j
  rw [mul_div_mul_left_eq_div] at hv
  exact Prod.ext rfl (ht' a b v hv)
end Lattice

section Lower

lemma cyc_cover_away (L : Layers p) {ζ : Ω} (hz : IsPrimitiveRoot ζ p) :
    Away p (cover L.val {ζ}) := by
  have := L.property.fin
  have := L.property.gal
  apply cover_away L.property.away (Set.finite_singleton _)
  rintro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact ⟨PUnitAt.root (by rw [hz.pow_eq_one]; exact ⟨one_ne_zero,isIntegral_one,0,by
    rw [pow_zero,div_one]; exact isIntegral_one⟩),hz.pow_eq_one.symm ▸ L.val.one_mem⟩

lemma twist_pow {F : FieldIn} [Normal Base F] (s : Delta p → Γ) (r : Delta p → Aut F)
    (hr : ∀ a, r a = res F (s a)) (u : (𝓞 F)ˣ) (x : Ω) (hx : x^p = embedU F u) :
    twistRoot s x ^ p = embedU F (twistU r u) := by
  rw [twistU_embed s r hr,← hx,twistRoot,twistRoot,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun a _ => by rw [map_pow,pow_right_comm]

lemma descend_units (L : Layers p) (F : FieldIn) [FiniteDimensional Base F] [IsGalois Base F]
    (le : L.val ≤ F) (ha : Away p F)
    {ζ : Ω} (hz : IsPrimitiveRoot ζ p) (hzF : ζ ∈ F)
    (s : Delta p → Γ) (hs : ∀ a, hz.autToPow Base (s a) = a)
    (hsL : ∀ a, s a ∈ L.val.fixingSubgroup)
    (hk : F.fixingSubgroup = L.val.fixingSubgroup ⊓ (hz.autToPow Base).ker)
    (r : Delta p → Aut F) (hr : ∀ a, r a = res F (s a))
    {I : Type} [Finite I] (hc : p ^ (Nat.card (Aut L.val) + 1) ≤ Nat.card I)
    (u : I → (𝓞 F)ˣ)
    (hu : ∀ i j v, twistU r (u i) / twistU r (u j) = v ^ p → i = j) : Enough p L := by
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (embedU F (u i))
    (n := p) (Fact.out : p.Prime).pos
  have hpu (i : I) : PUnitAt p (x i) := by
    apply PUnitAt.root
    rw [hx]
    exact punit_of_dvd (u i).val ((u i).isUnit.dvd)
  have hm (i : I) : x i ^ p ∈ F := by rw [hx]; exact (u i : F).property
  let c i := descent hz s hs hsL hk (radChar hz hzF (x i) (hpu i).1 (hm i))
  let e : rootsOfUnity p Ω ≃* Cp p := mulEquivOfPrimeCardEq hz.card_rootsOfUnity (cp_card p)
  let χ := fun i => e.toMonoidHom.comp (c i)
  let y i := twistRoot s (x i)
  have hny i : y i ≠ 0 := twist_ne s _ (hpu i).1
  have hy i : y i ^ p = embedU F (twistU r (u i)) := twist_pow s r hr _ _ (hx i)
  have hχ : Function.Injective χ := by
    intro i j hij
    have h : c i = c j := MonoidHom.ext fun σ => e.injective (DFunLike.congr_fun hij σ)
    have ht : y i / y j ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F,IntermediateField.mem_fixedField_iff]
      intro σ hσ
      let g : L.val.fixingSubgroup := ⟨σ,IntermediateField.fixingSubgroup_le le hσ⟩
      have h1 : σ (y i) / y i = σ (y j) / y j := by
        exact (twist_desc hz s hs hsL hk hzF _ (hpu i).1 (hm i) g hσ).symm.trans
          ((congrArg (fun z : rootsOfUnity p Ω => (z.val : Ω)) (DFunLike.congr_fun h g)).trans
            (twist_desc hz s hs hsL hk hzF _ (hpu j).1 (hm j) g hσ))
      rw [map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr (hny j)) (hny j)]
      rw [div_eq_div_iff (hny i) (hny j)] at h1
      exact h1.trans (mul_comm _ _)
    have ht' : (⟨_,ht⟩ : F)^p = ((twistU r (u i) / twistU r (u j) : (𝓞 F)ˣ) : F) := by
      apply (algebraMap F Ω).injective
      rw [coe_div_units,map_div₀,map_pow]
      exact (div_pow (y i) (y j) p).trans (by rw [hy,hy]; rfl)
    have := numberField F
    obtain ⟨v,hv⟩ := unit_root F ht'
    exact hu i j v hv.symm
  let M := cover F (Set.range x)
  have : FiniteDimensional Base M := cover_finite (Set.finite_range _)
  have hle : F ⊔ IntermediateField.adjoin Base (Set.range x) ≤ M := cover_le _ _
  have hm' : Away p M := cover_away ha (Set.finite_range _) (by
    rintro _ ⟨i,rfl⟩; exact ⟨hpu i,hm i⟩)
  apply enough_characters L M (le.trans (le_sup_left.trans hle)) hm' χ hχ hc
  intro i g hg
  have hxM : x i ∈ M :=
    (show IntermediateField.adjoin Base (Set.range x) ≤ M from le_sup_right.trans hle)
      (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  suffices c i g = 1 by rw [show χ i g = e (c i g) from rfl,this,map_one]
  apply Finset.prod_eq_one
  intro a _
  apply rootsOfUnity.coe_injective
  have hg0 : hz.autToPow Base g.val = 1 := (Subgroup.mem_inf.mp (hk ▸
    (show g.val ∈ F.fixingSubgroup from
      IntermediateField.fixingSubgroup_le (le_sup_left.trans hle) hg))).2
  have hg1 : (step hz s hs hsL hk g a).val ∈ M.fixingSubgroup := by
    have hn : M.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).mpr inferInstance
    simp only [step,hg0,one_mul]
    exact hn.conj_mem' _ hg _
  change (step hz s hs hsL hk g a).val (x i) / x i = 1
  rw [(M.mem_fixingSubgroup_iff _).mp hg1 _ hxM,div_self (hpu i).1]

theorem odd_growth (hp : p ≠ 2) (L : Layers p) : Enough p L := by
  classical
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  have := L.property.fin
  have := L.property.gal
  let := Fintype.ofFinite (Aut L.val)
  let F := cover L.val {ζ}
  have : FiniteDimensional Base F := cover_finite (Set.finite_singleton _)
  have := numberField F
  have hle : L.val ≤ F := le_sup_left.trans (cover_le _ _)
  have hzF : ζ ∈ F := (show IntermediateField.adjoin Base {ζ} ≤ F from le_sup_right.trans
    (cover_le _ _)) (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  obtain ⟨e,he⟩ := joint_equiv hp L hz
  choose s hs using fun a => joint_surj hp L hz (1,a)
  have hsL (a : Delta p) : s a ∈ L.val.fixingSubgroup := by
    rw [← proj_ker]
    exact congrArg Prod.fst (hs a)
  have hs' (a : Delta p) : hz.autToPow Base (s a) = a := congrArg Prod.snd (hs a)
  let r := fun a : Delta p => e (1,a)
  have hr (a) : r a = res F (s a) := (congrArg e (hs a).symm).trans (he _)
  obtain ⟨t,ht,ht'⟩ := twist_tor hz hzF s hs' r hr
  obtain ⟨u,hu⟩ := unit_sep hp r t ht ht'
  refine descend_units L F hle (cyc_cover_away L hz) hz hzF s hs' hsL (cyc_ker hz _) r hr ?_ u hu
  rw [Nat.card_prod,Nat.card_fin,pow_succ]
  exact Nat.mul_le_mul_right _ (imU_card e)
end Lower

/- 以下在初等交换 p 扩张的惯性群中工作。若 g 在一致化元 π 上的差落在 P³ 中，
对任一非平凡特征的核 H 取 π 的范数 y。共轭多项式给出 g • y − y ∈ P^(3|H|)。
在 H 不变元上展开 g^p = (1 + (g − 1))^p，利用 p 为奇数可知 g 必固定 y。 -/
section Local
open scoped Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R]
  {P : Ideal R} [P.IsMaximal] [NeZero P]

def OrdAt (P : Ideal R) (x : R) (n : ℕ) : Prop := x ∈ P^n ∧ x ∉ P^(n+1)

lemma lower {m n : ℕ} {x : R} (h : x ∈ P ^ m) (hle : n ≤ m) : x ∈ P ^ n :=
  Ideal.pow_le_pow_right hle h

lemma mul_mem_pows {m n : ℕ} {x y : R} (hx : x ∈ P ^ m) (hy : y ∈ P ^ n) :
    x * y ∈ P ^ (m+n) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

lemma ord_eq {n : ℕ} {x : R} : OrdAt P x n ↔ emultiplicity P (Ideal.span {x}) = n := by
  have he (k : ℕ) : P^k ∣ Ideal.span {x} ↔ x ∈ P^k := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨h,h'⟩
    exact emultiplicity_eq_of_dvd_of_not_dvd ((he n).mpr h) (mt (he _).mp h')
  · intro h
    rw [OrdAt,← he,← he,pow_dvd_iff_le_emultiplicity,pow_dvd_iff_le_emultiplicity,h]
    exact ⟨le_rfl,not_le.mpr (by exact_mod_cast Nat.lt_succ_self n)⟩

lemma OrdAt.ne {n : ℕ} {x : R} (h : OrdAt P x n) : x ≠ 0 :=
  fun he => h.2 (by rw [he]; exact Ideal.zero_mem _)

lemma exists_ord (P : Ideal R) [P.IsMaximal] [NeZero P] {x : R} (hx : x ≠ 0) :
    ∃ n, OrdAt P x n := by
  have hp := (Ideal.prime_iff_isPrime (NeZero.ne P)).mpr (inferInstance : P.IsPrime)
  exact ⟨_,ord_eq.mpr (FiniteMultiplicity.of_prime_left hp
    (show Ideal.span {x} ≠ ⊥ by simpa using hx)).emultiplicity_eq_multiplicity⟩

lemma OrdAt.mul {m n : ℕ} {x y : R} (hx : OrdAt P x m) (hy : OrdAt P y n) :
    OrdAt P (x*y) (m+n) := by
  rw [ord_eq,← Ideal.span_singleton_mul_span_singleton,
    emultiplicity_mul ((Ideal.prime_iff_isPrime (NeZero.ne P)).mpr inferInstance),
    ord_eq.mp hx,ord_eq.mp hy,Nat.cast_add]

lemma OrdAt.pow {n : ℕ} {x : R} (hx : OrdAt P x n) (k : ℕ) : OrdAt P (x^k) (n*k) := by
  rw [ord_eq,← Ideal.span_singleton_pow,
    emultiplicity_pow ((Ideal.prime_iff_isPrime (NeZero.ne P)).mpr inferInstance),
    ord_eq.mp hx,Nat.cast_mul,mul_comm]

lemma OrdAt.bound {n m : ℕ} {x : R} (hx : OrdAt P x n) (hm : x ∈ P^m) : m ≤ n :=
  by_contra fun h => hx.2 (lower hm (by omega))

lemma OrdAt.approx {n : ℕ} {y : R} (hy : OrdAt P y n) {x : R} (hx : x ∈ P^n)
    (m : ℕ) (hm : n ≤ m) : ∃ a : R, x - a * y ∈ P^m := by
  have hp := (Ideal.prime_iff_isPrime (NeZero.ne P)).mpr (inferInstance : P.IsPrime)
  have he := ord_eq.mp hy
  have ht := Ideal.irreducible_pow_sup_of_ge
    (show Ideal.span {y} ≠ ⊥ by simpa using hy.ne) hp.irreducible m (by rw [he]; exact_mod_cast hm)
  rw [multiplicity_eq_of_emultiplicity_eq_some he] at ht
  rw [← ht,Submodule.mem_sup] at hx
  obtain ⟨b,hb,c,hc,h⟩ := hx
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hc
  exact ⟨a,by rw [← h,add_sub_cancel_right]; exact hb⟩

variable {G : Type} [Group G] [MulSemiringAction G R]

lemma fixed_pow {g : G} (hg : g ∈ MulAction.stabilizer G P) {n : ℕ} {x : R} :
    g • x ∈ P^n ↔ x ∈ P^n := by
  have he : g • (P^n) = P^n := by
    rw [Ideal.pointwise_smul_def,Ideal.map_pow,← Ideal.pointwise_smul_def,
      show g • P = P from hg]
  simpa only [he] using (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P^n) (x := x))

variable [Finite G]

def InvBy (H : Subgroup G) (x : R) : Prop := ∀ g : H, g.val • x = x

structure LocalData (G : Type) [Group G] [Finite G] [MulSemiringAction G R]
    (P : Ideal R) (p : ℕ) : Prop where
  pg : IsPGroup p G
  comm : ∀ g h : G, g * h = h * g
  inert : ∀ g : G, g ∈ P.inertia G
  ram : OrdAt P (p : R) (Nat.card G)
  divides : ∀ (H : Subgroup G) (x : R) (n : ℕ), InvBy H x → OrdAt P x n → Nat.card H ∣ n

variable [Finite (R ⧸ P)] [CharP (R ⧸ P) p] (d : LocalData G P p)

include d

lemma digit (x : R) : ∃ a, x - a ∈ P ∧ ∀ g : G, g • a = a := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨n,hn⟩ := d.pg.exists_card_eq
  obtain ⟨b,hb⟩ := (iterateFrobeniusEquiv (R ⧸ P) p n).surjective (Ideal.Quotient.mk P x)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨∏ g : G, g • y,?_,?_⟩
  · apply Ideal.Quotient.eq.mp
    rw [map_prod]
    have h (g : G) : Ideal.Quotient.mk P (g • y) = Ideal.Quotient.mk P y :=
      Ideal.Quotient.eq.mpr (d.inert g y)
    simp only [h,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,hn]
    exact hb.symm
  · intro g
    rw [Finset.smul_prod']
    simp_rw [smul_smul]
    exact Equiv.prod_comp (Equiv.mulLeft g) (fun h => h • y)

lemma stable (g : G) {m : ℕ} {x : R} : g • x ∈ P^m ↔ x ∈ P^m :=
  fixed_pow (Ideal.inertia_le_stabilizer P (d.inert g))

lemma stable_ord (g : G) {m : ℕ} {x : R} (h : OrdAt P x m) : OrdAt P (g • x) m :=
  ⟨(stable d g).mpr h.1,mt (stable d g).mp h.2⟩

lemma tame_zero {π : R} (hπ : OrdAt P π 1) (g : G) : g • π - π ∈ P^2 := by
  obtain ⟨b,hb⟩ := hπ.approx (stable_ord d g hπ).1 2 (by decide)
  obtain ⟨a,ha,ha'⟩ := digit d b
  have he : g • π - a * π ∈ P^2 := by
    convert (P^2).add_mem hb (mul_mem_pows (show b-a ∈ P^1 by simpa using ha) hπ.1) using 1
    ring
  have hn (n : ℕ) : g^n • π - a^n * π ∈ P^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' g,mul_smul,pow_succ a,mul_assoc]
      have h := (stable d g).mpr ih
      rw [smul_sub,smul_mul',smul_pow',ha'] at h
      convert (P^2).add_mem h ((P^2).mul_mem_left (a^n) he) using 1
      ring
  obtain ⟨n,hn'⟩ := d.pg g
  have hx := hn (p^n)
  rw [hn',one_smul,← one_sub_mul] at hx
  have hz : 1 - a^(p^n) ∈ P := by
    by_contra h
    exact ((show OrdAt P (1-a^(p^n)) 0 from ⟨by simp,by simpa using h⟩).mul hπ).2 hx
  have ha1 : 1 - a ∈ P := by
    apply Ideal.Quotient.eq.mp
    apply (iterateFrobeniusEquiv (R ⧸ P) p n).injective
    change Ideal.Quotient.mk P 1 ^ (p^n) = Ideal.Quotient.mk P a ^ (p^n)
    rw [← map_pow,← map_pow,one_pow]
    exact Ideal.Quotient.eq.mpr hz
  convert (P^2).sub_mem he (mul_mem_pows (show 1-a ∈ P^1 by simpa using ha1) hπ.1) using 1
  ring

lemma round_up (H : Subgroup G) {x : R} (hx : InvBy H x) {k : ℕ}
    (h : x ∈ P^(Nat.card H * k + 1)) : x ∈ P^(Nat.card H * (k+1)) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨n,hn⟩ := exists_ord P hx0
  obtain ⟨a,rfl⟩ := d.divides H x n hx hn
  have hh := hn.bound h
  exact lower hn.1 (Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left hh))

omit d in
lemma fixed_sub (H : Subgroup G) {x y : R} (hx : InvBy H x) (hy : InvBy H y) :
    InvBy H (x-y) := fun a => by rw [smul_sub,hx a,hy a]

lemma fixed_diff (H : Subgroup G) {x : R} (hx : InvBy H x) (g : G) : InvBy H (g • x - x) := by
  intro a
  rw [smul_sub,← mul_smul,d.comm,mul_smul,hx a]

lemma digitH (H : Subgroup G) {y : R} (hy : InvBy H y) (ho : OrdAt P y (Nat.card H))
    {x : R} (hx : InvBy H x) {k : ℕ} (hm : x ∈ P^(Nat.card H*k)) :
    ∃ a : R, (∀ g : G, g • a = a) ∧ x - a*y^k ∈ P^(Nat.card H*(k+1)) := by
  obtain ⟨b,hb⟩ := (ho.pow k).approx hm _ (Nat.le_succ _)
  obtain ⟨a,ha,ha'⟩ := digit d b
  refine ⟨a,ha',round_up d H (fixed_sub H hx (fun g => by rw [smul_mul',ha',smul_pow',hy g])) ?_⟩
  have hc := mul_mem_pows (ho.pow k).1 (show b-a ∈ P^1 by simpa using ha)
  convert (P^(Nat.card H*k+1)).add_mem hb hc using 1
  ring

lemma diff_power {y : R} (g : G) {n b : ℕ} (ho : OrdAt P y n)
    (hg : g • y - y ∈ P^(n*(1+b))) (k : ℕ) :
    g • y^k - y^k ∈ P^(n*(k+b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_mem_pows ih ho.1
    have h2 := mul_mem_pows (stable_ord d g (ho.pow k)).1 hg
    rw [← Nat.mul_succ,show (k+b).succ = k+1+b by omega] at h1
    rw [← Nat.left_distrib,← add_assoc] at h2
    rw [pow_succ,smul_mul']
    convert (P^(n*(k+1+b))).add_mem h1 h2 using 1
    ring

lemma gain (H : Subgroup G) {y : R} (hy : InvBy H y) (ho : OrdAt P y (Nat.card H))
    (g : G) (b : ℕ) (hg : g • y - y ∈ P^(Nat.card H*(1+b)))
    {x : R} (hx : InvBy H x) {k : ℕ} (hm : x ∈ P^(Nat.card H*k)) :
    g • x - x ∈ P^(Nat.card H*(k+b)) := by
  induction b generalizing x k with
  | zero => exact (P^_).sub_mem ((stable d g).mpr hm) hm
  | succ b ih =>
    obtain ⟨a,ha,he⟩ := digitH d H hy ho hx hm
    have ht := ih (lower hg (Nat.mul_le_mul_left _ (by omega)))
      (fixed_sub H hx (show InvBy H (a*y^k) from fun s => by rw [smul_mul',ha,smul_pow',hy s])) he
    rw [smul_sub,smul_mul',ha,show k+1+b = k+b.succ by omega] at ht
    convert (P^_).add_mem ht ((P^_).mul_mem_left a (diff_power d g ho hg k)) using 1
    ring

lemma gain_one {π : R} (hπ : OrdAt P π 1) (g : G) {x : R} {k : ℕ} (hx : x ∈ P^k) :
    g • x - x ∈ P^(k+1) := by
  have he (x : R) : InvBy (⊥ : Subgroup G) x := by
    intro h
    rw [show h.val = 1 from h.property,one_smul]
  have hc : Nat.card (⊥ : Subgroup G) = 1 := Subgroup.card_eq_one.mpr rfl
  simpa only [hc,one_mul] using (gain d ⊥ (he π) (by rwa [hc]) g 1
    (by simpa [hc] using tame_zero d hπ g) (he x) (k := k) (by rwa [hc,one_mul]))

lemma gain_fixed {π : R} (hπ : OrdAt P π 1) (g : G)
    (H : Subgroup G) {y : R} (hy : InvBy H y) (ho : OrdAt P y (Nat.card H))
    {x : R} (hx : InvBy H x) : g • x - x ∈ P^(Nat.card H * 2) := by
  have h : g • y - y ∈ P^(Nat.card H*(1+1)) :=
    round_up d H (fixed_diff d H hy g) (by rw [mul_one]; exact gain_one d hπ g ho.1)
  obtain ⟨a,ha,ha'⟩ := digit d x
  have hm : x-a ∈ P^(Nat.card H*1) :=
    round_up d H (k := 0) (fixed_sub H hx (fun s => ha' _)) (by simpa using ha)
  simpa only [smul_sub,ha',sub_sub_sub_cancel_right] using
    gain d H hy ho g 1 h (fixed_sub H hx (fun s => ha' _)) hm

omit d in
lemma prod_order {A : Type} (f : A → R) (s : Finset A) (k : ℕ) (h : ∀ a, OrdAt P (f a) k) :
    OrdAt P (∏ a ∈ s, f a) (s.card*k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp : (1 : R) ∉ P := fun h => Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).mpr h)
    simp [OrdAt,hp]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
    exact (h a).mul ih

omit d in
lemma prod_lower {A : Type} (f : A → R) (s : Finset A) (k : ℕ) (h : ∀ a, f a ∈ P^k) :
    ∏ a ∈ s, f a ∈ P^(s.card*k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
    exact mul_mem_pows (h a) ih

open Polynomial in
lemma deep_norm {π : R} (hπ : OrdAt P π 1) (g : G) (hg : g • π - π ∈ P^3)
    (H : Subgroup G) :
    ∃ y : R, InvBy H y ∧ OrdAt P y (Nat.card H) ∧ g • y - y ∈ P^(Nat.card H*3) := by
  classical
  letI := Fintype.ofFinite H
  let f : R[X] := ∏ h : H, (C (h.val • π) - X)
  have hf (h : H) : f.map (MulSemiringAction.toRingHom G R h.val) = f := by
    unfold f
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,
      MulSemiringAction.toRingHom_apply,smul_smul]
    exact Equiv.prod_comp (Equiv.mulLeft h) (fun a : H => C (a.val • π) - X)
  have hc (i : ℕ) : InvBy H (f.coeff i) := by
    intro h
    exact (Polynomial.coeff_map (p := f) (MulSemiringAction.toRingHom G R h.val) i).symm.trans
      (congrArg (fun q : R[X] => q.coeff i) (hf h))
  have ho : OrdAt P (f.coeff 0) (Nat.card H) := by
    simpa [f,Polynomial.coeff_zero_prod, Nat.card_eq_fintype_card] using
      prod_order (fun h : H => h.val • π) Finset.univ 1 (fun h => stable_ord d h.val hπ)
  refine ⟨_,hc 0,ho,round_up d H (k := 2) (fixed_diff d H (hc 0) g) ?_⟩
  have hπ' : f.eval π = 0 := by
    unfold f
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp)
  let K := P ^ (Nat.card H * 2 + 1)
  have hx : f.eval (g • π) ∈ K := by
    unfold f
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
    let u := fun h : H => h.val • π - g • π
    have ht (h : H) : u h ∈ P^2 := by
      simpa [u] using (P^2).sub_mem (tame_zero d hπ h.val) (tame_zero d hπ g)
    have he : u 1 ∈ P^3 := by simpa [u] using (P^3).neg_mem hg
    have hcard : 3 + (Finset.univ.erase (1:H)).card * 2 = Nat.card H * 2 + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Nat.card_eq_fintype_card]
      have : 0 < Fintype.card H := Fintype.card_pos
      omega
    change ∏ h : H, u h ∈ P^_
    rw [← Finset.mul_prod_erase _ u (Finset.mem_univ 1),← hcard]
    exact mul_mem_pows he (prod_lower u _ _ ht)
  have hsum : ∑ i ∈ Finset.range (f.natDegree+1),
      (g • f.coeff i - f.coeff i) * (g • π)^i ∈ K := by
    have hh : g • f.eval π - f.eval (g • π) ∈ K := by
      rw [hπ',smul_zero,zero_sub]; exact K.neg_mem hx
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,Finset.smul_sum,
      ← Finset.sum_sub_distrib] at hh
    simpa only [smul_mul',smul_pow',sub_mul] using hh
  rw [Finset.sum_range_succ',pow_zero,mul_one,add_comm] at hsum
  apply (K.add_mem_iff_left ?_).mp hsum
  apply Ideal.sum_mem
  intro i _
  exact mul_mem_pows (gain_fixed d hπ g H (hc 0) ho (hc _))
    (lower ((stable_ord d g hπ).pow (i+1)).1 (by simp))

def diffOp (g : G) : AddMonoid.End R :=
  (show AddMonoid.End R from (MulSemiringAction.toRingHom G R g).toAddMonoidHom) - 1

omit d in
lemma diff_sum (g : G) (y : R) (m : ℕ) (he : g^m • y = y) :
    (∑ i ∈ Finset.range m, (m.choose (i+1) : R) * (diffOp g ^ (i+1)) y) = 0 := by
  let δ : AddMonoid.End R := diffOp g
  have ha (i : ℕ) : ((δ+1)^i) y = g^i • y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' (δ+1),pow_succ' g,mul_smul]
      change (δ+1) (((δ+1)^i) y) = _
      rw [ih]
      exact sub_add_cancel (g • (g^i • y)) (g^i • y)
  have hb (i k : ℕ) : ((δ^i * (k : AddMonoid.End R)) y) = (k:R) * (δ^i) y := by
    change (δ^i) ((k : AddMonoid.End R) y) = _
    rw [AddMonoid.End.natCast_apply,map_nsmul,nsmul_eq_mul]
  have h := (ha m).trans he
  have hsum (f : ℕ → AddMonoid.End R) (s : Finset ℕ) : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y :=
    AddMonoidHom.finsetSum_apply (fun i => f i) s y
  rw [(Commute.one_right δ).add_pow,hsum,Finset.sum_range_succ'] at h
  simp only [one_pow,mul_one,hb,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,
    AddMonoid.End.one_apply] at h
  exact add_right_cancel (h.trans (zero_add y).symm)

lemma no_deep (hp : p ≠ 2) (g : G) (H : Subgroup G) (hcard : Nat.card G = Nat.card H * p)
    (hg : g^p ∈ H) {y : R} (hy : InvBy H y) (ho : OrdAt P y (Nat.card H))
    (hd : g • y - y ∈ P^(Nat.card H*3)) : g • y = y := by
  by_contra hne
  obtain ⟨m,hm⟩ := exists_ord P (sub_ne_zero.mpr hne)
  let n := Nat.card H
  have hn : 0 < n := Nat.card_pos
  have hi := fixed_diff d H hy g
  obtain ⟨k,hk⟩ := d.divides H _ _ hi hm
  let δ : AddMonoid.End R := diffOp g
  have ht (i : ℕ) : InvBy H ((δ^(i+1)) y) ∧ (δ^(i+1)) y ∈ P^(n*(k+2*i)) := by
    induction i with
    | zero =>
      simp only [zero_add,pow_one,mul_zero,add_zero]
      exact ⟨hi,hk ▸ hm.1⟩
    | succ i ih =>
      rw [pow_succ' δ (i+1),Nat.mul_succ,← add_assoc]
      exact ⟨fixed_diff d H ih.1 g,gain d H hy ho g 2 hd ih.1 ih.2⟩
  have hp' := (Fact.out : p.Prime)
  have he : g^p • y = y := hy ⟨_,hg⟩
  have hs := diff_sum g y p he
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp'.pos),zero_add,Nat.choose_one_right,
    pow_one] at hs
  apply (d.ram.mul hm).2
  change (p:R) * diffOp g y ∈ _
  rw [add_eq_zero_iff_eq_neg.mp hs]
  apply (P^_).neg_mem
  apply Ideal.sum_mem
  intro i h
  obtain ⟨hi0,hi'⟩ := Finset.mem_erase.mp h
  have hi1 := Finset.mem_range.mp hi'
  rw [hcard,hk]
  rcases eq_or_lt_of_le (show i+1 ≤ p by omega) with he'|he'
  · apply Ideal.mul_mem_left
    apply lower (ht i).2
    rw [show Nat.card H = n from rfl,← Nat.left_distrib]
    have h2 := hp'.two_le
    exact (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) hn))
  · obtain ⟨a,ha⟩ := hp'.dvd_choose_self (Nat.succ_ne_zero i) he'
    rw [ha,Nat.cast_mul,mul_right_comm]
    apply Ideal.mul_mem_right
    apply lower (mul_mem_pows d.ram.1 (ht i).2)
    rw [hcard,Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) hn)) _

lemma deep_trivial (hp : p ≠ 2) {π : R} (hπ : OrdAt P π 1) (g : G)
    (hg : g • π - π ∈ P^3) (χ : G →* Cp p) : χ g = 1 := by
  by_contra hne
  have hz := zpowers_eq_top_of_prime_card (cp_card p) hne
  have htop : χ.range = ⊤ := by
    have h : Subgroup.zpowers (χ g) ≤ χ.range := Subgroup.zpowers_le.mpr ⟨g,rfl⟩
    rwa [hz,top_le_iff] at h
  have hc := χ.ker.card_mul_index
  rw [Subgroup.index_ker,htop,Subgroup.card_top,cp_card] at hc
  obtain ⟨y,hy,ho,hd⟩ := deep_norm d hπ g hg χ.ker
  have hp' : g^p ∈ χ.ker := by
    rw [MonoidHom.mem_ker,map_pow]
    exact by simpa only [cp_card] using (pow_card_eq_one' (x := χ g))
  have hey := no_deep d hp g χ.ker hc.symm hp' hy ho hd
  have hall : InvBy (⊤ : Subgroup G) y := by
    intro a
    obtain ⟨n,hn⟩ := (show χ a.val ∈ Subgroup.zpowers (χ g) by rw [hz]; trivial)
    have hh : g^n ∈ MulAction.stabilizer G y :=
      Subgroup.zpow_mem _ (show g ∈ MulAction.stabilizer G y from hey) n
    have hm : a.val / g^n ∈ χ.ker := by
      rw [MonoidHom.mem_ker,map_div,map_zpow,show χ g ^ n = χ a.val from hn,div_self']
    exact show a.val ∈ MulAction.stabilizer G y from
      (div_mul_cancel a.val (g^n)) ▸ mul_mem (show a.val / g^n ∈ MulAction.stabilizer G y
        from hy ⟨_,hm⟩) hh
  have hd' := d.divides _ _ _ hall ho
  rw [Subgroup.card_top,← hc] at hd'
  exact (lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt).not_ge
    (Nat.le_of_dvd Nat.card_pos hd')

end Local

/- 以一个非零差为基准，比较 g • π − π 在 P² / P³ 中的系数。
交换性使系数之比在分解群下不变，故这些比值实际来自基域的剩余域。 -/
section Residues
open scoped Pointwise
variable {R G : Type} [CommRing R] [IsDedekindDomain R]
    [Group G] [MulSemiringAction G R] [Finite G]
    {P : Ideal R} [P.IsMaximal] [NeZero P]
    [Finite (R ⧸ P)] [CharP (R ⧸ P) p]
    (d : LocalData G P p)

include d

lemma ratio_move {π : R} (hπ : OrdAt P π 1)
    (s : R →+* R) (hs : ∀ x n, s x ∈ P^n ↔ x ∈ P^n)
    (hc : ∀ g : G, ∀ x, s (g • x) = g • s x) :
    ∃ a : R, ∀ g : G, s (g • π - π) - a * (g • π - π) ∈ P^3 := by
  obtain ⟨b,hb⟩ := hπ.approx ((hs π 1).mpr hπ.1) 2 (by decide)
  obtain ⟨a,ha,ha'⟩ := digit d b
  have he : s π - a * π ∈ P^2 := by
    convert (P^2).add_mem hb (mul_mem_pows (show b-a ∈ P^1 by simpa using ha) hπ.1) using 1
    ring
  refine ⟨a,fun g => ?_⟩
  have h := gain_one d hπ g he
  rw [smul_sub,smul_mul',ha'] at h
  rw [map_sub,hc]
  convert h using 1
  ring

lemma ratio_fixed {π : R} (hπ : OrdAt P π 1)
    (s : R →+* R) (hs : ∀ x n, s x ∈ P^n ↔ x ∈ P^n)
    (hc : ∀ g : G, ∀ x, s (g • x) = g • s x)
    {u : G} (hu : OrdAt P (u • π - π) 2) {g : G} {c : R}
    (h : (g • π - π) - c * (u • π - π) ∈ P^3) : s c - c ∈ P := by
  obtain ⟨a,ha⟩ := ratio_move d hπ s hs hc
  have ht := (hs _ 3).mpr h
  rw [map_sub,map_mul] at ht
  have h' : (s c - c) * s (u • π - π) ∈ P^3 := by
    convert (P^3).sub_mem ((P^3).add_mem (ha g) ((P^3).mul_mem_left a h))
      ((P^3).add_mem ht ((P^3).mul_mem_left c (ha u))) using 1
    ring
  by_contra hh
  have ho : OrdAt P (s (u • π - π)) 2 := ⟨(hs _ _).mpr hu.1,mt (hs _ _).mp hu.2⟩
  exact ((show OrdAt P (s c-c) 0 from ⟨by simp,by simpa using hh⟩).mul ho).2 h'

variable (A : Type) [CommRing A] [Algebra A R] [Finite (A ⧸ P.under A)]
    [IsDomain A] [Algebra.IsIntegral A R]
    (T : Type) [Group T] [Finite T] [MulSemiringAction T R] [SMulCommClass T A R] [Algebra.IsInvariant A R T]

lemma residue_bound (hp : p ≠ 2)
    (hsep : ∀ g : G, (∀ χ : G →* Cp p, χ g = 1) → g = 1)
    (hcom : ∀ (t : T) (g : G) (x : R), t • (g • x) = g • (t • x)) :
    Nat.card G ≤ Nat.card (A ⧸ P.under A) := by
  classical
  by_cases h : Subsingleton G
  · rw [Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩]
    exact Nat.card_pos
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨u,hu⟩ := exists_ne (1:G)
  obtain ⟨π,hπ1,hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P (NeZero.ne P)
    (Ideal.IsPrime.ne_top inferInstance) 1
  have hπ : OrdAt P π 1 := ⟨hπ1,hπ2⟩
  have ho : OrdAt P (u • π - π) 2 := ⟨tame_zero d hπ u,
    fun hh => hu (hsep u (deep_trivial d hp hπ u hh))⟩
  choose c hc using fun g => ho.approx (tame_zero d hπ g) 3 (by decide)
  let f g := Ideal.Quotient.mk P (c g)
  have hf : Function.Injective f := by
    intro a b hab
    have ht := mul_mem_pows (show c a - c b ∈ P^1 by simpa using Ideal.Quotient.eq.mp hab) ho.1
    have he : a • π - b • π ∈ P^3 := by
      convert (P^3).add_mem ((P^3).sub_mem (hc a) (hc b)) ht using 1
      ring
    have hm : (b⁻¹*a) • π - π ∈ P^3 := by
      rw [mul_smul]
      simpa [smul_sub] using (stable d b⁻¹).mpr he
    exact (inv_mul_eq_one.mp (hsep _ (deep_trivial d hp hπ _ hm))).symm
  have hb (g : G) : ∃ b : A ⧸ P.under A, algebraMap _ (R ⧸ P) b = f g := by
    have := Ideal.IsMaximal.under A P
    letI := Ideal.Quotient.field (P.under A)
    letI := Ideal.Quotient.field P
    suffices f g ∈ (⊥ : IntermediateField (A ⧸ P.under A) (R ⧸ P)) from IntermediateField.mem_bot.mp this
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro σ
    obtain ⟨t,rfl⟩ := Ideal.Quotient.stabilizerHom_surjective T (P.under A) P σ
    exact Ideal.Quotient.eq.mpr (ratio_fixed d hπ (MulSemiringAction.toRingHom T R t.val)
      (fun x n => fixed_pow t.property) (hcom t.val) ho (hc g))
  choose b hb using hb
  exact Nat.card_le_card_of_injective b fun i j hij =>
    hf ((hb i).symm.trans (by rw [hij,hb]))
end Residues

section Arithmetic
open scoped Pointwise ENat
variable {F : FieldIn} [FiniteDimensional Base F] [IsGalois Base F]

lemma inertia_fixed (P : Ideal (𝓞 F)) [P.IsMaximal] (H : Subgroup (Aut F)) :
    Nat.card (P.inertia H) = P.ramificationIdx (𝓞 (IntermediateField.fixedField H)) := by
  let K := IntermediateField.fixedField H
  have := numberField F
  have : NumberField K := NumberField.of_module_finite Base K
  have : IsGaloisGroup H K F := IsGaloisGroup.subgroup (Aut F) Base F H
  have := IsGaloisGroup.of_isFractionRing H (𝓞 K) (𝓞 F) K F
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.under (𝓞 K)) P,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P H]

lemma ord_map {A B : Type} [CommRing A] [CommRing B] [IsDedekindDomain A]
    [IsDedekindDomain B] [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B] [Module.IsTorsionFree A B]
    (P : Ideal B) [P.IsMaximal] [NeZero P]
    (x : A) {n : ℕ} (hx : OrdAt P (algebraMap A B x) n) :
    P.ramificationIdx A ∣ n := by
  let Q := P.under A
  have hq : Q ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot (NeZero.ne P)
  have h₁ := (Ideal.prime_iff_isPrime hq).mpr (inferInstance : Q.IsPrime)
  have h₂ := (Ideal.prime_iff_isPrime (NeZero.ne P)).mpr (inferInstance : P.IsPrime)
  have h0 : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr
    (fun h => hx.ne (by rw [h,map_zero]))
  have h := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul h0
    h₁.irreducible h₂.irreducible (NeZero.ne P)
  rw [Ideal.map_span,Set.image_singleton,ord_eq.mp hx,
    (FiniteMultiplicity.of_prime_left h₁ h0).emultiplicity_eq_multiplicity,
    Ideal.ramificationIdx'_eq_ramificationIdx Q P hq,← Nat.cast_mul] at h
  exact ⟨_,Nat.cast_injective (R := ℕ∞) h⟩

lemma ord_fixed (P : Ideal (𝓞 F)) [P.IsMaximal] (H : Subgroup (P.inertia (Aut F)))
    (x : 𝓞 F) (n : ℕ) (hx : InvBy H x) (ho : OrdAt P x n) : Nat.card H ∣ n := by
  have := numberField F
  let I := P.inertia (Aut F)
  let N := H.map I.subtype
  let K := IntermediateField.fixedField N
  have : NumberField K := NumberField.of_module_finite Base K
  have hi : P.inertia N = ⊤ := by
    rw [eq_top_iff]
    exact fun g _ => (Ideal.coe_mem_inertia).mp ((Subgroup.map_subtype_le H) g.property)
  have hm : (x : F) ∈ K := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨a,ha,rfl⟩
    exact congrArg (algebraMap (𝓞 F) F) (hx ⟨a,ha⟩)
  let y : K := ⟨_,hm⟩
  have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (algebraMap K F).injective).mp
    x.isIntegral_coe
  have hN : Nat.card H = P.ramificationIdx (𝓞 K) := by
    rw [← inertia_fixed P N,hi,Subgroup.card_top]
    exact Nat.card_congr (H.equivMapOfInjective I.subtype I.subtype_injective).toEquiv
  rw [hN]
  exact ord_map (A := 𝓞 K) (B := 𝓞 F) P (⟨y,hy⟩ : 𝓞 K) ho

lemma ord_prime (hp : p ≠ 2) (P : Ideal (𝓞 F)) [P.IsMaximal] (h : (p:𝓞 F) ∈ P) :
    OrdAt P (p:𝓞 F) (Nat.card (P.inertia (Aut F))) := by
  have := numberField F
  let Q := P.under (𝓞 Base)
  have hp' := (Fact.out : p.Prime)
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp'
  have hu : ¬ (p:ℤ) ∣ NumberField.discr Base := by
    rw [← Int.natAbs_dvd_natAbs,base_discr,Int.natAbs_natCast,show 4 = 2^2 by decide]
    exact fun h' => hp (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two |>.mp (hp'.dvd_of_dvd_pow h'))
  have he : Q.ramificationIdx ℤ = 1 := by
    apply Ideal.ramificationIdx_eq_one_iff.mpr
    apply (NumberField.not_dvd_discr_iff_forall_mem Base (𝓞 Base) hpr).mp hu Q inferInstance
    simpa [Q,Ideal.under,Ideal.mem_comap] using h
  have ho : P.LiesOver (Ideal.span {(p:ℤ)}) :=
    (Ideal.liesOver_span_iff (Ideal.IsPrime.ne_top inferInstance) hpr).mpr (by simpa using h)
  have hn : (Ideal.span {(p:ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (Ideal.span_singleton_eq_bot.not.mpr hpr.ne_zero)
  have ht := Ideal.ramificationIdx_tower (R := ℤ) Q P
  rw [he,one_mul,Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn,
    Ideal.map_span, Set.image_singleton] at ht
  have hmap : algebraMap ℤ (𝓞 F) (p : ℤ) = (p : 𝓞 F) := by simp
  rw [hmap] at ht
  rw [inertia_size,← ht,ord_eq]
  exact (FiniteMultiplicity.of_prime_left ((Ideal.prime_iff_isPrime (NeZero.ne P)).mpr inferInstance)
    (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp'.ne_zero))).emultiplicity_eq_multiplicity

lemma inertia_bound (hp : p ≠ 2) (pg : IsPGroup p (Aut F))
    (hc : ∀ g h : Aut F, g * h = h * g)
    (hs : ∀ g : Aut F, (∀ χ : Aut F →* Cp p, χ g = 1) → g = 1)
    (P : Ideal (𝓞 F)) [P.IsMaximal] (h : (p : 𝓞 F) ∈ P) :
    Nat.card (P.inertia (Aut F)) ≤ Nat.card (𝓞 Base ⧸ P.under (𝓞 Base)) := by
  have := numberField F
  have := IsGaloisGroup.of_isFractionRing (Aut F) (𝓞 Base) (𝓞 F) Base F
  have : CharP (𝓞 F ⧸ P) p := (CharP.charP_iff_prime_eq_zero (R := 𝓞 F ⧸ P)
    (Fact.out : p.Prime)).mpr (by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  let I := P.inertia (Aut F)
  have d : LocalData I P p := ⟨pg.to_subgroup _,fun g a => Subtype.ext (hc g.val a.val),
    fun g => g.property,ord_prime hp P h,ord_fixed P⟩
  apply residue_bound d (𝓞 Base) (Aut F) hp
  · intro g hg
    exact Subtype.ext (hs g.val fun χ => hg (χ.comp I.subtype))
  · intro t g x
    change t • (g.val • x) = g.val • (t • x)
    rw [← mul_smul,hc,mul_smul]

lemma inertia_generates (H : Subgroup (Aut F))
    (h : ∀ P : Ideal (𝓞 F), P.IsMaximal → P.inertia (Aut F) ≤ H) : H = ⊤ := by
  have := numberField F
  let K := IntermediateField.fixedField H
  have : NumberField K := NumberField.of_module_finite Base K
  have ht : finrank Base K = 1 := by
    apply no_unramified
    intro Q hQ
    obtain ⟨P,hP,hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) Q
    have he : Nat.card (P.inertia H) = Nat.card (P.inertia (Aut F)) := by
      let e := (P.inertia H).equivMapOfInjective H.subtype H.subtype_injective
      have hh : (P.inertia H).map H.subtype = P.inertia (Aut F) := by
        ext g
        constructor
        · rintro ⟨x,hx,rfl⟩; exact hx
        · intro hg; exact ⟨⟨g,h _ hP hg⟩,hg,rfl⟩
      exact (Nat.card_congr e.toEquiv).trans (by rw [hh])
    have ht := Ideal.ramificationIdx_tower (R := 𝓞 Base) Q P
    rw [← inertia_size,← inertia_fixed P H,he] at ht
    exact mul_right_cancel₀ Nat.card_pos.ne' (ht.symm.trans (one_mul _).symm)
  have he : IntermediateField.fixedField H = ⊥ := IntermediateField.finrank_eq_one_iff.mp ht
  rw [← IntermediateField.fixingSubgroup_fixedField H,he,IntermediateField.fixingSubgroup_bot]

end Arithmetic

/- 每个基域素理想上方选一个惯性群。交换性保证共轭素理想给出相同的惯性群。
由处处非分歧扩张的平凡性，这些群生成全群，再用中国剩余定理合并各自的界。 -/
section GlobalCount
open scoped Pointwise

abbrev Above (p : ℕ) := ↥((Ideal.span {(p : ℤ)}).primesOver (𝓞 Base))

lemma prime_int_max (p : ℕ) [Fact p.Prime] : (Ideal.span {(p:ℤ)}).IsMaximal := by
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have h : (Ideal.span {(p:ℤ)}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  exact h.isMaximal (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)

lemma base_crt (p : ℕ) [Fact p.Prime] :
    Nat.card (∀ i : Above p, 𝓞 Base ⧸ i.val) ≤ p^2 := by
  classical
  have := prime_int_max p
  let P : Ideal (𝓞 Base) := Ideal.span {↑p}
  have hp : P.absNorm = p^2 := by
    unfold P
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,base_rank]
  have hle : P ≤ ⨅ i : Above p, i.val := by
    apply le_iInf
    intro i
    apply (Ideal.span_singleton_le_iff_mem i.val).mpr
    have h := (Ideal.liesOver_span_iff (Ideal.IsPrime.ne_top (i.property.1))
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).mp (i.property.2)
    simpa using h
  have hc : Pairwise (Function.onFun IsCoprime (fun i : Above p => i.val)) := by
    intro i j h
    exact Ideal.isCoprime_of_isMaximal (fun he => h (Subtype.ext he))
  let e := Ideal.quotientInfRingEquivPiQuotient _ hc
  rw [← Nat.card_congr e.toEquiv,← hp]
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  exact Nat.le_of_dvd (hp.symm ▸ (show 0 < p^2 from pow_pos (Fact.out : p.Prime).pos _)) hd

lemma generated_card {G : Type} [Group G] [Finite G] (hc : ∀ g h : G, g*h = h*g)
    {I : Type} [Fintype I] (H : I → Subgroup G)
    (hg : ∀ N : Subgroup G, (∀ i, H i ≤ N) → N = ⊤) :
    Nat.card G ≤ Nat.card (∀ i, H i) := by
  classical
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
  let u : (∀ i, H i) →* G :=
    { toFun := fun f => ∏ i, (f i).val
      map_one' := by simp
      map_mul' := fun f g => by simp [Finset.prod_mul_distrib] }
  have hs : u.range = ⊤ := by
    apply hg
    intro i x hx
    refine ⟨Pi.mulSingle i (⟨x,hx⟩ : H i),?_⟩
    change (∏ j, ((Pi.mulSingle i (⟨x,hx⟩ : H i) : ∀ j, H j) j).val) = x
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [hj])]
    simp
  exact Nat.card_le_card_of_surjective u (MonoidHom.range_eq_top.mp hs)

lemma elementary_bound {F : FieldIn} [FiniteDimensional Base F] [IsGalois Base F]
    (hp : p ≠ 2) (pg : IsPGroup p (Aut F)) (ha : Away p F)
    (hc : ∀ g h : Aut F, g * h = h * g)
    (hs : ∀ g : Aut F, (∀ χ : Aut F →* Cp p, χ g = 1) → g = 1) :
    Nat.card (Aut F) ≤ p^2 := by
  classical
  have := numberField F
  have := IsGaloisGroup.of_isFractionRing (Aut F) (𝓞 Base) (𝓞 F) Base F
  have := prime_int_max p
  choose P hP hPQ using fun i : Above p =>
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) i.val
  let H := fun i => (P i).inertia (Aut F)
  have hi (i : Above p) : Nat.card (H i) ≤ Nat.card (𝓞 Base ⧸ i.val) := by
    have : (P i).IsMaximal := hP i
    have : (P i).LiesOver i.val := hPQ i
    have h := (Ideal.liesOver_span_iff (Ideal.IsPrime.ne_top (i.property.1))
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).mp (i.property.2)
    have h' := (Ideal.mem_of_liesOver (P i) i.val _).mp h
    rw [Ideal.over_def (P i) i.val]
    exact inertia_bound hp pg hc hs _ (by simpa using h')
  refine le_trans (generated_card hc H ?_) (le_trans ?_ (base_crt p))
  · intro N hn
    apply inertia_generates
    intro Q hQ
    by_cases h : (p : 𝓞 F) ∈ Q
    · let i : Above p := ⟨Q.under (𝓞 Base),inferInstance,
        (Ideal.liesOver_span_iff (Ideal.IsPrime.ne_top inferInstance)
          (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).mpr (by
          simpa [Ideal.under,Ideal.mem_comap] using h)⟩
      have : (P i).IsMaximal := hP i
      have : (P i).LiesOver i.val := hPQ i
      have : Q.LiesOver i.val := inferInstanceAs (Q.LiesOver (Q.under (𝓞 Base)))
      obtain ⟨t,ht⟩ := Ideal.exists_smul_eq_of_isGaloisGroup i.val Q (P i) (Aut F)
      intro g hg
      apply hn i
      intro x
      change g • x - x ∈ P i
      rw [← ht,Ideal.mem_pointwise_smul_iff_inv_smul_mem,smul_sub,← mul_smul,hc,mul_smul]
      exact hg _
    · rw [Subgroup.card_eq_one.mp ((inertia_size F Q).trans (ha Q hQ h))]
      exact bot_le
  · rw [Nat.card_pi,Nat.card_pi]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => hi i

lemma char_card {G : Type} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    Nat.card (G →* Cp p) ≤ Nat.card G := by
  classical
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  let h := hζ.isUnit_unit (Fact.out : p.Prime).ne_zero
  let a := (_root_.Units.coeHom Ω).comp (rootsHom h)
  have ha : Function.Injective a := _root_.Units.val_injective.comp (rootsHom_inj h)
  let b := fun χ : G →* Cp p => a.comp χ
  have hb : Function.Injective b := fun _ _ he =>
    MonoidHom.ext fun x => ha (DFunLike.congr_fun he x)
  let := Fintype.ofFinite G
  have : Finite (G →* Cp p) := Finite.of_injective (fun f : G →* Cp p => ⇑f)
    (fun f g he => MonoidHom.ext (congrFun he))
  let := Fintype.ofFinite (G →* Cp p)
  have ht := ((linearIndependent_monoidHom G Ω).comp b hb).fintype_card_le_finrank
  simpa only [Nat.card_eq_fintype_card,Module.finrank_pi] using ht

theorem odd_bound (hp : p ≠ 2) (L : Layers p) : Nat.card (Aut L.val →* Cp p) ≤ p^2 := by
  let N := ⨅ χ : Aut L.val →* Cp p, (χ.comp (proj L)).ker
  have hN : L.val.fixingSubgroup ≤ N := by
    rw [← proj_ker]
    apply le_iInf
    intro χ g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]
  have := L.property.fin
  have := L.property.gal
  have op : IsOpen (N : Set Γ) := Subgroup.isOpen_mono hN L.val.fixingSubgroup_isOpen
  let F := IntermediateField.fixedField N
  have he : F.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N,N.isClosed_of_isOpen op⟩
  have hfin : FiniteDimensional Base F :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [he]; exact op)
  have hgal : IsGalois Base F := (InfiniteGalois.normal_iff_isGalois F).mp (by
    rw [he]; exact Subgroup.normal_iInf_normal fun χ => inferInstance)
  have hle : F ≤ L.val := (IntermediateField.fixedField_le hN).trans_eq
    (InfiniteGalois.fixedField_fixingSubgroup L.val)
  have hk : (res F).ker = N := (ker_res F).trans he
  have hpg : IsPGroup p (Aut F) := by
    intro τ
    obtain ⟨g,rfl⟩ := res_surj F τ
    obtain ⟨n,hn⟩ := L.property.pg (proj L g)
    refine ⟨n,?_⟩
    rw [← map_pow,← MonoidHom.mem_ker,hk]
    apply hN
    rw [← proj_ker,MonoidHom.mem_ker,map_pow,hn]
  have hl (χ : Aut L.val →* Cp p) : (res F).ker ≤ (χ.comp (proj L)).ker := by
    rw [hk]; exact iInf_le _ χ
  choose ψ hψ using fun χ => lift_factor (res F) (res_surj F) _ (hl χ)
  have hi : Function.Injective ψ := by
    intro χ χ' h
    ext1 x
    obtain ⟨g,rfl⟩ := proj_surj L x
    have he' : χ.comp (proj L) = χ'.comp (proj L) := by rw [← hψ,← hψ,h]
    exact DFunLike.congr_fun he' g
  have hsep (g : Aut F) (h : ∀ χ : Aut F →* Cp p, χ g = 1) : g = 1 := by
    obtain ⟨x,rfl⟩ := res_surj F g
    rw [← MonoidHom.mem_ker,hk]
    apply Subgroup.mem_iInf.mpr
    intro χ
    rw [MonoidHom.mem_ker,← hψ,MonoidHom.comp_apply,h]
  have hc (g t : Aut F) : g*t = t*g := by
    apply div_eq_one.mp
    exact hsep _ fun χ => by rw [map_div,map_mul,map_mul,mul_comm,div_self']
  have : Finite (Aut F →* Cp p) := Finite.of_injective (fun f : Aut F →* Cp p => ⇑f)
    (fun f g h => MonoidHom.ext (congrFun h))
  exact (Nat.card_le_card_of_injective ψ hi).trans ((char_card p).trans
    (elementary_bound hp hpg (away_down hle L.property.away) hc hsep))

end GlobalCount

theorem all_small (p : ℕ) [Fact p.Prime] : Small p := by
  apply small_of_bound
  by_cases hp : p = 2
  · subst p; exact dyadic_bound
  · exact odd_bound hp

theorem all_growth (p : ℕ) [Fact p.Prime] : Growth p := by
  by_cases hp : p = 2
  · subst p; exact dyadic_growth
  · exact odd_growth hp

end GaussianTower
end

theorem OMA.solution : type_of% @OMA.S_mo_208141.main :=
  GaussianTower.of_bounds GaussianTower.all_small GaussianTower.all_growth
