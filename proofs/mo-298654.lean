import OMAStatements.S_mo_298654
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Fin

/-
Crux: for every field K, type I, and A B C : CoverPresheaf K I, and
every ι : CoverMap A B and π : CoverMap B C satisfying ShortExactCover ι π,
there exists a K-linear map δ : KLin (CechH0 C) (CechH1 A) such that
for every c : (CechH0 C).carrier and every σ : CechC0 B satisfying
∀ i : I, (π.f1 i).toFun (σ i) = c.1 i, there exists α : CechZ1 A with
(∀ i j : I, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j) and
δ.toFun c = Quotient.mk (cechSetoid A) α.
-/

namespace OMA

open S_mo_298654

section Cech

variable {K : Type*} [Field K]
variable {I : Type*} {A B C F : CoverPresheaf K I} {ι : CoverMap A B} {π : CoverMap B C}

private theorem linZero {V W : KSpace K} (f : KLin V W) : f.toFun 0 = 0 :=
  (AddMonoidHom.mk' _ f.map_add).map_zero

private theorem linSub {V W : KSpace K} (f : KLin V W) (x y : V.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y :=
  (AddMonoidHom.mk' _ f.map_add).map_sub x y

private theorem zeroScalar {V : KSpace K} (x : V.carrier) : V.smul 0 x = 0 :=
  (AddMonoidHom.mk' (V.smul · x) (V.add_smul · · x)).map_zero

private theorem differentialSquare (s : CechC0 F) (i j k : I) :
    cechD1 F (cechD0 F s) i j k = 0 := by
  simp only [cechD1, cechD0, linSub, F.compat_0, F.compat_1, F.compat_2]
  abel

private theorem differentialSub (s t : CechC0 F) (i j : I) :
    cechD0 F (fun k => s k - t k) i j = cechD0 F s i j - cechD0 F t i j := by
  simp only [cechD0, linSub]
  abel

private theorem secondDifferentialSub (s t : CechC1 F) (i j k : I) :
    cechD1 F (fun u v => s u v - t u v) i j k =
      cechD1 F s i j k - cechD1 F t i j k := by
  simp only [cechD1, linSub]
  abel

private theorem mapDifferential (f : CoverMap A B) (s : CechC0 A) (i j : I) :
    (f.f2 i j).toFun (cechD0 A s i j) =
      cechD0 B (fun k => (f.f1 k).toFun (s k)) i j := by
  simp only [cechD0, linSub, f.comm_r2L, f.comm_r2R]

private abbrev classOf (t : CechZ1 F) : (CechH1 F).carrier :=
  Quotient.mk (cechSetoid F) t

private theorem classZero (t : CechZ1 F) :
    classOf t = 0 ↔ ∃ s : CechC0 F, ∀ i j, t.1 i j = cechD0 F s i j :=
  Quotient.eq.trans <| exists_congr fun _ => forall₂_congr fun _ _ => (congrArg (· = _) (sub_zero _)).to_iff

private theorem liftCocycle (h : ShortExactCover ι π) (ω : CechC1 B)
    (hω : ∀ i j k, cechD1 B ω i j k = 0) (hz : ∀ i j, (π.f2 i j).toFun (ω i j) = 0) :
    ∃ α : CechZ1 A, ∀ i j, (ι.f2 i j).toFun (α.1 i j) = ω i j := by
  choose t ht using fun i j => (h.exact2 i j _).mp (hz i j)
  refine ⟨⟨t, fun i j k => h.inj3 i j k ?_⟩, ht⟩
  rw [linZero, ← hω i j k]
  simp only [cechD1, KLin.map_add, linSub, ι.comm_r3_01, ι.comm_r3_02, ι.comm_r3_12, ht]

private theorem liftClassIndependent (h : ShortExactCover ι π) (s s' : CechC0 B) (t t' : CechZ1 A)
    (hs : ∀ i, (π.f1 i).toFun (s i) = (π.f1 i).toFun (s' i))
    (ht : ∀ i j, (ι.f2 i j).toFun (t.1 i j) = cechD0 B s i j)
    (ht' : ∀ i j, (ι.f2 i j).toFun (t'.1 i j) = cechD0 B s' i j) :
    classOf t = classOf t' := by
  choose v hv using fun i => (h.exact1 i (s i - s' i)).mp (by rw [linSub, hs, sub_self])
  refine Quotient.sound ⟨v, fun i j => h.inj2 i j ?_⟩
  rw [linSub, ht, ht', mapDifferential ι v, funext hv, differentialSub]

private theorem existsConnecting (h : ShortExactCover ι π) :
    ∃ δ : KLin (CechH0 C) (CechH1 A), IsCechConnecting ι π δ ∧
      ∀ δ' : KLin (CechH0 C) (CechH1 A), IsCechConnecting ι π δ' → ∀ c, δ'.toFun c = δ.toFun c := by
  choose s hs using fun (c : (CechH0 C).carrier) i => h.surj1 i (c.1 i)
  have lift (c : (CechH0 C).carrier) (σ : CechC0 B) (hσ : ∀ i, (π.f1 i).toFun (σ i) = c.1 i) :
      ∃ α : CechZ1 A, ∀ i j, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j :=
    liftCocycle h _ (differentialSquare σ) fun i j => by rw [mapDifferential π, funext hσ, c.2]
  choose t ht using fun c => lift c (s c) (hs c)
  have key (c) (σ : CechC0 B) (hσ : ∀ i, (π.f1 i).toFun (σ i) = c.1 i) (α : CechZ1 A)
      (hα : ∀ i j, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j) : classOf (t c) = classOf α :=
    liftClassIndependent h (s c) σ (t c) α (fun i => (hs c i).trans (hσ i).symm) (ht c) hα
  refine ⟨⟨fun c => classOf (t c), fun c d => ?_, fun r c => ?_⟩, fun c σ hσ => ?_, fun δ' hd c => ?_⟩
  · refine key _ (fun i => s c i + s d i) (fun i => ?_) _ fun i j => ?_
    · rw [(π.f1 i).map_add, hs, hs]; rfl
    · simp only [KLin.map_add, ht, cechD0, add_sub_add_comm]
  · refine key _ (fun i => (B.sec1 i).smul r (s c i)) (fun i => ?_) _ fun i j => ?_
    · rw [(π.f1 i).map_smul, hs]; rfl
    · simp only [KLin.map_smul, ht, cechD0]
      exact (AddMonoidHom.mk' _ ((B.sec2 i j).smul_add r)).map_sub _ _
  · obtain ⟨α, hα⟩ := lift c σ hσ
    exact ⟨α, hα, key c σ hσ α hα⟩
  · obtain ⟨α, hα, e⟩ := hd c (s c) (hs c)
    exact e.trans (key c _ (hs c) α hα).symm

private theorem h0Exact (h : ShortExactCover ι π) (b : (CechH0 B).carrier) :
    (cechH0Map π).toFun b = 0 ↔ ∃ a, (cechH0Map ι).toFun a = b := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => e ▸ Subtype.ext (funext fun i => (h.exact1 i _).2 ⟨_, rfl⟩)⟩
  choose s hs using fun i => (h.exact1 i _).mp (congrFun (congrArg Subtype.val e) i)
  refine ⟨⟨s, fun i j => h.inj2 i j ?_⟩, Subtype.ext (funext hs)⟩
  rw [mapDifferential ι s, funext hs, b.2, linZero]

private theorem connectingExact (h : ShortExactCover ι π) {δ : KLin (CechH0 C) (CechH1 A)}
    (hd : IsCechConnecting ι π δ) (c : (CechH0 C).carrier) :
    δ.toFun c = 0 ↔ ∃ b, (cechH0Map π).toFun b = c := by
  refine ⟨fun e => ?_, fun ⟨b, e⟩ => ?_⟩
  · choose s hs using fun i => h.surj1 i (c.1 i)
    obtain ⟨α, hα, hδ⟩ := hd c s hs
    obtain ⟨v, hv⟩ := (classZero α).mp (hδ.symm.trans e)
    refine ⟨⟨fun i => s i - (ι.f1 i).toFun (v i), fun i j => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · rw [differentialSub s (fun k => (ι.f1 k).toFun (v k)), ← mapDifferential ι v, ← hv, hα, sub_self]
    · exact (linSub (π.f1 i) _ _).trans (by rw [(h.exact1 i _).2 ⟨_, rfl⟩, sub_zero, hs])
  · obtain ⟨α, hα, hδ⟩ := hd c b.1 (congrFun (congrArg Subtype.val e))
    refine hδ.trans <| (classZero α).mpr ⟨fun _ => 0, fun i j => h.inj2 i j ?_⟩
    rw [hα, b.2]
    simp [cechD0, linZero]

private theorem h1LeftExact (h : ShortExactCover ι π) {δ : KLin (CechH0 C) (CechH1 A)}
    (hd : IsCechConnecting ι π δ) (a : (CechH1 A).carrier) :
    (cechH1Map ι).toFun a = 0 ↔ ∃ c, δ.toFun c = a := by
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => ?_⟩
  · obtain ⟨α, rfl⟩ := Quotient.exists_rep a
    obtain ⟨s, hs⟩ := (classZero _).mp e
    have hs' (i j : I) : (ι.f2 i j).toFun (α.1 i j) = cechD0 B s i j := hs i j
    let c : (CechH0 C).carrier := ⟨fun i => (π.f1 i).toFun (s i), fun i j => by
      rw [← mapDifferential π s, ← hs', (h.exact2 i j _).2 ⟨_, rfl⟩]⟩
    obtain ⟨β, hβ, hδ⟩ := hd c s fun _ => rfl
    exact ⟨c, hδ.trans (liftClassIndependent h s s β α (fun _ => rfl) hβ hs')⟩
  · choose s hs using fun i => h.surj1 i (c.1 i)
    obtain ⟨α, hα, hδ⟩ := hd c s hs
    rw [← e, hδ]
    exact (classZero _).mpr ⟨s, hα⟩

private theorem h1RightExact (h : ShortExactCover ι π) (b : (CechH1 B).carrier) :
    (cechH1Map π).toFun b = 0 ↔ ∃ a, (cechH1Map ι).toFun a = b := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨β, rfl⟩ := Quotient.exists_rep b
    obtain ⟨v, hv⟩ := (classZero _).mp e
    choose s hs using fun i => h.surj1 i (v i)
    obtain ⟨α, hα⟩ := liftCocycle h (fun i j => β.1 i j - cechD0 B s i j)
      (fun i j k => (secondDifferentialSub β.1 (cechD0 B s) i j k).trans
        (by rw [β.2, differentialSquare s, sub_zero]))
      fun i j => (linSub _ _ _).trans <| sub_eq_zero.mpr <|
        (hv i j).trans (by rw [mapDifferential π s, funext hs])
    refine ⟨classOf α, (Quotient.sound ?_).symm⟩
    exact ⟨s, fun i j => (congrArg (β.1 i j - ·) (hα i j)).trans (sub_sub_cancel _ _)⟩
  · obtain ⟨α, rfl⟩ := Quotient.exists_rep a
    rw [← e]
    exact (classZero _).mpr ⟨fun _ => 0, fun i j =>
      ((h.exact2 i j _).2 ⟨_, rfl⟩).trans (by simp [cechD0, linZero])⟩

private theorem oneDimBijective {V W : KSpace K} (f : KLin V W)
    {v₀ : V.carrier} {w₀ : W.carrier} (hv : IsOneDim V v₀) (hw : IsOneDim W w₀) :
    f.toFun v₀ ≠ 0 ↔ Function.Bijective f.toFun := by
  refine ⟨fun hn => ⟨fun x y e => ?_, fun y => ?_⟩,
    fun hf e => hv.1 (hf.1 (e.trans (linZero f).symm))⟩
  · obtain ⟨r, hr⟩ := hv.2 (x - y)
    have h : W.smul r (f.toFun v₀) = 0 := by rw [← f.map_smul, ← hr, linSub, e, sub_self]
    have h0 : r = 0 := of_not_not fun h0 => hn (by
      rw [← W.one_smul (f.toFun v₀), ← inv_mul_cancel₀ h0, W.mul_smul, h]
      exact (AddMonoidHom.mk' _ (W.smul_add _)).map_zero)
    rw [← sub_eq_zero, hr, h0, zeroScalar]
  · obtain ⟨s, hs⟩ := hw.2 (f.toFun v₀)
    obtain ⟨r, hr⟩ := hw.2 y
    refine ⟨V.smul (r * s⁻¹) v₀, ?_⟩
    rw [f.map_smul, hs, ← W.mul_smul, inv_mul_cancel_right₀, ← hr]
    rintro rfl
    exact hn (hs.trans (zeroScalar w₀))

private theorem bijectiveIffVanish (h : ShortExactCover ι π) {δ : KLin (CechH0 C) (CechH1 A)}
    (hd : IsCechConnecting ι π δ) (ha : ∀ a : (CechH0 A).carrier, a = 0)
    (hc : ∀ c : (CechH1 C).carrier, c = 0) :
    Function.Bijective δ.toFun ↔
      (∀ b : (CechH0 B).carrier, b = 0) ∧ (∀ b : (CechH1 B).carrier, b = 0) := by
  refine ⟨fun hb => ⟨fun b => ?_, fun b => ?_⟩,
    fun ⟨h0, h1⟩ => ⟨fun x y e => ?_, fun a => (h1LeftExact h hd a).mp (h1 _)⟩⟩
  · obtain ⟨a, rfl⟩ := (h0Exact h b).mp <| hb.1 <|
      ((connectingExact h hd _).mpr ⟨b, rfl⟩).trans (linZero δ).symm
    rw [ha a, linZero]
  · obtain ⟨a, rfl⟩ := (h1RightExact h b).mp (hc _)
    exact (h1LeftExact h hd a).mpr (hb.2 a)
  · obtain ⟨b, hb⟩ := (connectingExact h hd (x - y)).mp (by rw [linSub, e, sub_self])
    rwa [h0 b, linZero, eq_comm, sub_eq_zero] at hb

end Cech

section Matrix

variable {K : Type*} [Field K] {l : ℕ}

private theorem negativeTwoSupport (hl : 2 ≤ l) (a b : Fin (2 * l + 1)) :
    alpha2Weight l a - alpha2Weight l b = -2 ↔ 2 * l - 1 ≤ a.val ∧ b.val < 2 := by
  unfold alpha2Weight
  split_ifs <;> omega

private theorem lowestRootGrade (hl : 2 ≤ l) : HasGrade (-2) (lowestRootVec K l hl) := fun a b hd =>
  (if_neg fun _ => hd ((negativeTwoSupport hl a b).mpr (by omega))).trans
    (if_neg fun _ => hd ((negativeTwoSupport hl a b).mpr (by omega)))

private theorem lowestRootSpans (hl : 2 ≤ l) (htwo : (2 : K) ≠ 0)
    (Z : SoOdd K l) (hZ : HasGrade (-2) Z) :
    ∃ c : K, ∀ a b, Z.1 a b = c * (lowestRootVec K l hl).1 a b := by
  refine ⟨Z.1 ⟨2 * l - 1, by omega⟩ ⟨0, by omega⟩, fun a b => ?_⟩
  have hm (x y : Fin (2 * l + 1)) (h : 2 * l - x.val = y.val) : mirrorIdx l x = y := Fin.ext h
  simp only [lowestRootVec]
  split_ifs with h₁ h₂
  · rw [mul_one]
    refine congrArg₂ Z.1 ?_ ?_ <;> apply Fin.ext
    exacts [h₁.1, h₁.2]
  · have e := Z.2 a b
    rw [hm b ⟨2 * l - 1, by omega⟩ (by dsimp; omega), hm a ⟨0, by omega⟩ (by dsimp; omega)] at e
    rw [mul_neg_one]
    exact eq_neg_of_add_eq_zero_left e
  · rw [mul_zero]
    by_cases hd : alpha2Weight l a - alpha2Weight l b = -2
    · rw [negativeTwoSupport hl] at hd
      have := a.isLt
      have e := Z.2 a b
      rw [hm b a (by omega), hm a b (by omega), ← two_mul] at e
      exact (mul_eq_zero.mp e).resolve_left htwo
    · exact hZ a b hd

private def raisingMatrix (K : Type*) [Field K] (l : ℕ) (hl : 2 ≤ l) : SoOdd K l :=
  ⟨fun a b => if a.val = 0 ∧ b.val = 2 then 1
    else if a.val = 2 * l - 2 ∧ b.val = 2 * l then -1 else 0, fun a b => by
    have := a.isLt
    have := b.isLt
    dsimp only [mirrorIdx]
    split_ifs <;> first | (exfalso; omega) | simp⟩

private theorem raisingGrade (hl : 2 ≤ l) : HasGrade 1 (raisingMatrix K l hl) := by
  intro a b hd
  refine (if_neg fun h => hd ?_).trans (if_neg fun h => hd ?_) <;>
  · unfold alpha2Weight
    split_ifs <;> omega

private theorem finSumAsSum {n : ℕ} (f : Fin n → K) : finSum f = ∑ i, f i := by
  induction n <;> simp [finSum, Fin.sum_univ_castSucc, *]

private theorem noInvariantLift (hl : 2 ≤ l) :
    ¬ ∃ Z : SoOdd K l, IsParabolicInvariantLift hl Z := by
  rintro ⟨Z, hproj, hinv⟩
  let a : Fin (2 * l + 1) := ⟨2 * l - 2, by omega⟩
  let b : Fin (2 * l + 1) := ⟨1, by omega⟩
  let d : Fin (2 * l + 1) := ⟨2 * l, by omega⟩
  have hZ : Z.1 d b = -1 :=
    (if_pos ((negativeTwoSupport hl d b).mpr ⟨Nat.sub_le _ _, Nat.one_lt_two⟩)).symm.trans <|
      (congrFun (congrFun hproj d) b).trans <|
        (if_neg fun h => Nat.one_ne_zero h.2).trans (if_pos ⟨rfl, rfl⟩)
  have hPa (c : Fin (2 * l + 1)) : (raisingMatrix K l hl).1 a c = if c = d then -1 else 0 :=
    (if_neg (show ¬(2 * l - 2 = 0 ∧ c.val = 2) by omega)).trans <|
      if_congr (by simp [a, d, Fin.ext_iff]) rfl rfl
  have hPb (c : Fin (2 * l + 1)) : (raisingMatrix K l hl).1 c b = 0 :=
    (if_neg (show ¬(c.val = 0 ∧ 1 = 2) by omega)).trans
      (if_neg (show ¬(c.val = 2 * l - 2 ∧ 1 = 2 * l) by omega))
  have hw : alpha2Weight l a - alpha2Weight l b < 0 := by
    simp only [alpha2Weight, a, b]
    split_ifs <;> omega
  have e := hinv _ (raisingGrade hl) a b hw
  simp [matBracket, matMul, finSumAsSum, ite_mul, hPa, hPb, hZ] at e

end Matrix

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_298654.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ I A B C ι π h
    obtain ⟨δ, hd, hu⟩ := existsConnecting h
    exact ⟨δ, hd, hu,
      fun _ _ e => Subtype.ext (funext fun i => h.inj1 i (congrFun (congrArg Subtype.val e) i)),
      h0Exact h, connectingExact h hd, h1LeftExact h hd, h1RightExact h⟩
  · intro K _ I A B C ι π δ c₀ a₀ h hd ha hc hc₀ ha₀
    exact ⟨connectingExact h hd c₀, oneDimBijective δ hc₀ ha₀, bijectiveIffVanish h hd ha hc⟩
  · intro K _ l hl htwo
    exact ⟨lowestRootGrade hl, lowestRootSpans hl htwo, noInvariantLift hl⟩
  · intro K _ l hl _ I A B C ι π δ c₀ a₀ h hd ha hc hc₀ ha₀ hLift
    have hb := (oneDimBijective δ hc₀ ha₀).mp fun e =>
      noInvariantLift hl (hLift ((connectingExact h hd c₀).mp e))
    exact ⟨hb, (bijectiveIffVanish h hd ha hc).mp hb⟩
