import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Incidence.WideProductIncidence
section
namespace OAI
namespace Falconer
open scoped Classical
theorem wide_product_incidence {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let α := (1/2:ℝ)^N
      let δ := 4*α
      let W := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (Y : Finset ℝ) (P : ℝ → Finset (Space 2)) (T : Space 2 → Finset (Space 2))
        (s KP KT KY n m M R : ℝ) (NP : ℕ),
      δ ≤ 1/8 → Y.Nonempty → κ ≤ s → s ≤ 1 → 1 ≤ KP → 1 ≤ KT → 0 ≤ KY →
      0 < n → 0 < m → 0 ≤ M → 0 < R → 0 < NP →
      (∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt δ (P y) ∧
        NormalizedFiniteBallBound δ s KP (P y) ∧ n ≤ ((P y).card:ℝ) ∧
        (P y).card ≤ NP ∧ ∀ x ∈ P y, x 0 = y) →
      (∀ y ∈ Y, ∀ x ∈ P y, InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
        NormalizedFiniteBallBound δ s KT (T x) ∧ m ≤ ((T x).card:ℝ) ∧
        ((T x).card:ℝ) ≤ M ∧ ∀ l ∈ T x, TubeIncident (3*δ) x l) →
      (∀ u r : ℝ, α ≤ r → r ≤ 1 → scalarBallMass Y u r ≤ KY*r^(2*κ)*(Y.card:ℝ)) →
      4*(361^2*R) ≤ W → 4*(361^2*R)*KY ≤ W →
      4*(361^2*R)^2*((4:ℝ)^(2*s)+25*(KP*(4:ℝ)^s)*
        ((361*KT*(10:ℝ)^s)*(4:ℝ)^s)*(M/(m/361))*(4:ℝ)^s) ≤ W →
      ((7*NP:ℕ):ℝ)^2 ≤ W*(n*(m/361)/50) →
      Real.log ((7*NP:ℕ):ℝ) ≤ (1-4*κ)*(N:ℝ)*Real.log 2 →
      R*(n*m/25) < ((Y.biUnion fun y => (P y).biUnion T).card:ℝ) := by
  obtain ⟨ε,N0,hε,hN0,hmain⟩ := regular_product_incidence hκ hκ1
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro N hN
  dsimp only
  intro Y P T s KP KT KY n m M R NP hsmall hY hs hs1 hKP hKT hKY hn hm hM hR hNP
    hrows hpencils hYball hRc hYc hGc hPc hlog
  let α := (1/2:ℝ)^N
  let δ := 4*α
  let Q := fun y => (P y).image verticalQuarter
  let U := normalizedRowPencils δ T
  let F := Y.biUnion P
  have hδ : 0 < δ := by dsimp [δ,α]; positivity
  have hscale : δ/4 = α := by dsimp [δ]; ring
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hQrows : ∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt α (Q y) ∧
      NormalizedFiniteBallBound α s (KP*(4:ℝ)^s) (Q y) ∧ n ≤ ((Q y).card:ℝ) ∧
      (Q y).card ≤ NP ∧ ∀ x ∈ Q y, x 0 = y := by
    intro y hy
    obtain ⟨hy1,hsep,hreg,hlo,hup,hrow⟩ := hrows y hy
    refine ⟨hy1,?_,?_,?_,?_,?_⟩
    · simpa only [hscale,Q] using verticalQuarter_row_separated (δ := δ) (P y) hrow hsep
    · simpa only [hscale,Q] using verticalQuarter_row_regular hδ hs0 hKP (P y) hrow hreg
    · simpa only [Q,Finset.card_image_of_injective _ verticalQuarter_injective] using hlo
    · simpa only [Q,Finset.card_image_of_injective _ verticalQuarter_injective] using hup
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact hrow p hp
  have hUpencils : ∀ y ∈ Y, ∀ x ∈ Q y, InBoundedLineChart (U x) ∧
      NormalizedFiniteBallBound α s ((361*KT*(10:ℝ)^s)*(4:ℝ)^s) (U x) ∧
      m/361 ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ M ∧
      ∀ l ∈ U x, TubeIncident α x l := by
    intro y hy x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hp0 : |p 0| ≤ 1 := by rw [(hrows y hy).2.2.2.2.2 p hp]; exact (hrows y hy).1
    obtain ⟨hchart,hsep,hreg,hlo,hup,hinc⟩ := hpencils y hy p hp
    simp only [U,normalizedRowPencils,verticalFour_verticalQuarter]
    refine ⟨normalizedPencil_chart hδ hsmall p (T p) hp0 hchart hinc,?_,?_,?_,?_⟩
    · simpa only [hscale] using normalizedPencil_regular hδ hs0 hKT p (T p) hp0 hsep hchart hinc hreg
    · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 361)).2
      have hh := hlo.trans (normalizedPencil_card_lower hδ p (T p) hp0 hsep
        (fun l hl => ⟨(hchart l hl).1,hinc l hl⟩))
      simpa only [mul_comm] using hh
    · exact (Nat.cast_le.mpr (normalizedPencil_card_upper δ p (T p))).trans hup
    · simpa only [hscale] using normalizedPencil_incident hδ p (T p)
  have hF0 : ∀ p ∈ F, |p 0| ≤ 1 := by
    intro p hp
    obtain ⟨y,hy,hp⟩ := Finset.mem_biUnion.mp hp
    rw [(hrows y hy).2.2.2.2.2 p hp]
    exact (hrows y hy).1
  have hFT : ∀ p ∈ F, ∀ l ∈ T p, |l 0| ≤ 1 ∧ TubeIncident (3*δ) p l := by
    intro p hp l hl
    obtain ⟨y,hy,hp⟩ := Finset.mem_biUnion.mp hp
    exact ⟨((hpencils y hy p hp).1 l hl).1,(hpencils y hy p hp).2.2.2.2.2 l hl⟩
  have he : Y.biUnion (fun y => (Q y).biUnion U) =
      (F.image verticalQuarter).biUnion U := by
    simp only [F,Q,Finset.biUnion_image,Finset.biUnion_biUnion]
  have hsep : FiniteSeparatedAt α (Y.biUnion fun y => (Q y).biUnion U) := by
    rw [he]
    simpa only [hscale,U] using normalizedRowPencils_union_separated hδ F T
  have hupper : ((Y.biUnion fun y => (Q y).biUnion U).card:ℝ) ≤
      361*((Y.biUnion fun y => (P y).biUnion T).card:ℝ) := by
    rw [he]
    simpa only [U,F,Finset.biUnion_biUnion] using normalizedRowPencils_union_card hδ F T hF0 hFT
  have hgrowth := hmain N hN Y Q U s (KP*(4:ℝ)^s) ((361*KT*(10:ℝ)^s)*(4:ℝ)^s)
    KY n (m/361) M (361^2*R) NP hY hs hs1 (by positivity) (by positivity) hKY
    hn (by positivity) hM (by positivity) hNP hQrows hUpencils hsep hYball hRc hYc hGc hPc hlog
  nlinarith only [hgrowth,hupper]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.RegularProductParameters
section
namespace OAI
namespace Falconer
 theorem regular_product_parameters {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let x := (N:ℝ)*Real.log 2
      let D := Real.exp (ε*x)
      let R := Real.exp (η*x)
      let W := Real.exp (θ*x)
      1 ≤ D ∧ 1 ≤ R ∧ 4*R ≤ W ∧ 4*R*D ≤ W ∧
        4*R^2*(16+400*D^4) ≤ W ∧ 2450*D^4 ≤ W ∧
        Real.log 7+ε*x ≤ 4*κ*x ∧ 25*D^2 ≤ Real.exp ((η/2)*x) := by
  let η := min θ κ/100
  let ε := η/100
  have hη : 0 < η := by dsimp [η]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hηθ : η ≤ θ/100 := by
    dsimp [η]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hηκ : η ≤ κ/100 := by
    dsimp [η]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hεη : ε = η/100 := rfl
  obtain ⟨N1,hN1,hcost⟩ := scalar_fixed_losses hθ (by norm_num : (0:ℝ) < 1664) (by norm_num : (0:ℝ) < 2450)
  obtain ⟨N2,hN2,hsmall⟩ := scalar_fixed_losses (by positivity : 0 < η/2)
    (by norm_num : (0:ℝ) < 25) (by norm_num : (0:ℝ) < 7)
  refine ⟨ε,η,max N1 N2,hε,hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  let x := (N:ℝ)*Real.log 2
  let D := Real.exp (ε*x)
  let R := Real.exp (η*x)
  let W := Real.exp (θ*x)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hD : 1 ≤ D := Real.one_le_exp_iff.mpr (mul_nonneg hε.le hx)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (mul_nonneg hη.le hx)
  obtain ⟨h1664,h2450⟩ := hcost N ((le_max_left _ _).trans hN)
  obtain ⟨h25,h7⟩ := hsmall N ((le_max_right _ _).trans hN)
  have hpoly : R^2*D^4 ≤ Real.exp ((θ/4)*x) := by
    change (Real.exp (η*x))^2*(Real.exp (ε*x))^4 ≤ _
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : 2*η+4*ε ≤ θ/4 := by rw [hεη]; linarith only [hηθ,hη]
    have hm := mul_le_mul_of_nonneg_right hh hx
    nlinarith only [hm]
  have hbase : 1664*R^2*D^4 ≤ W := by
    calc
      _ = 1664*(R^2*D^4) := by ring
      _ ≤ 1664*Real.exp ((θ/4)*x) := mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ ≤ W := by simpa only [x,W,mul_assoc] using h1664
  have hR2 : R ≤ R^2 := by nlinarith only [hR]
  have hD4 : 1 ≤ D^4 := one_le_pow₀ hD
  have hD14 : D ≤ D^4 := by simpa only [pow_one] using pow_le_pow_right₀ hD (show 1 ≤ (4:ℕ) by omega)
  have hR2pos : 0 ≤ R^2 := sq_nonneg R
  have hRbase : 4*R ≤ 1664*R^2*D^4 := by
    have hm := mul_le_mul_of_nonneg_left hD4 hR2pos
    nlinarith only [hR2,hR,hR2pos,hm]
  have hRDbase : 4*R*D ≤ 1664*R^2*D^4 := by
    have hm := mul_le_mul hR2 hD14 (zero_le_one.trans hD) hR2pos
    have hp : 0 ≤ R*D := by positivity
    nlinarith only [hm,hp]
  have hG : 4*R^2*(16+400*D^4) ≤ W := by
    have hh : 16+400*D^4 ≤ 416*D^4 := by linarith only [hD4]
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*R^2 by positivity)
    exact hm.trans_eq (by ring) |>.trans hbase
  have hDpoly : D^4 ≤ Real.exp ((θ/4)*x) := by
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ R^2 by nlinarith only [hR]) (pow_nonneg (zero_le_one.trans hD) 4)
    have hmul : D^4 ≤ R^2*D^4 := by simpa only [one_mul] using hm
    exact hmul.trans hpoly
  have hP : 2450*D^4 ≤ W :=
    (mul_le_mul_of_nonneg_left hDpoly (by norm_num)).trans (by
      simpa only [x,W,mul_assoc] using h2450)
  have hsmallD : D^2 ≤ Real.exp ((η/8)*x) := by
    change (Real.exp (ε*x))^2 ≤ _
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hh : 2*ε ≤ η/8 := by rw [hεη]; linarith only [hη]
    have hm := mul_le_mul_of_nonneg_right hh hx
    nlinarith only [hm]
  have h25' : 25*D^2 ≤ Real.exp ((η/2)*x) := by
    apply (mul_le_mul_of_nonneg_left hsmallD (by norm_num)).trans
    have he : (η/2/4)*(N:ℝ)*Real.log 2 = (η/8)*x := by dsimp [x]; ring
    have he' : (η/2)*(N:ℝ)*Real.log 2 = (η/2)*x := by dsimp [x]; ring
    rwa [he,he'] at h25
  have h7log : Real.log 7+(η/8)*x ≤ (η/2)*x := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < 7*Real.exp (((η/2)/4)*(N:ℝ)*Real.log 2)) h7
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp] at hh
    convert hh using 1 <;> dsimp [x] <;> ring
  have hlog : Real.log 7+ε*x ≤ 4*κ*x := by
    have he : ε ≤ κ := by rw [hεη]; linarith only [hηκ,hκ]
    have hh := mul_le_mul_of_nonneg_right hηκ hx
    have he' := mul_le_mul_of_nonneg_right he hx
    nlinarith only [h7log,hh,he',hx,hη,hκ]
  exact ⟨hD,hR,hRbase.trans hbase,hRDbase.trans hbase,hG,hP,hlog,h25'⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.WideProductParameters
section
namespace OAI
namespace Falconer
theorem wide_product_parameters {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let x := (N:ℝ)*Real.log 2
      let D := Real.exp (ε*x)
      let R := Real.exp (η*x)
      let W := Real.exp (θ*x)
      1 ≤ D ∧ 1 ≤ R ∧ 4*(361^2*R) ≤ W ∧ 4*(361^2*R)*D ≤ W ∧
        (10:ℝ)^22*R^2*D^4 ≤ W ∧ 884450*D^4 ≤ W ∧
        Real.log 7+ε*x ≤ 4*κ*x ∧ 25*D^2 ≤ Real.exp ((η/2)*x) := by
  obtain ⟨ε,η,N1,hε,hη,hN1,hbase⟩ := regular_product_parameters
    (by positivity : 0 < θ/4) hκ
  obtain ⟨N2,hN2,hlarge⟩ := scalar_fixed_losses hθ
    (by norm_num : (0:ℝ) < 10^22) (by norm_num : (0:ℝ) < 1)
  refine ⟨ε,η,max N1 N2,hε,hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  let x := (N:ℝ)*Real.log 2
  let D := Real.exp (ε*x)
  let R := Real.exp (η*x)
  let W0 := Real.exp ((θ/4)*x)
  let W := Real.exp (θ*x)
  have hD0 : 0 ≤ D := (Real.exp_pos _).le
  have hW0 : 0 ≤ W0 := (Real.exp_pos _).le
  obtain ⟨hD,hR,hRc,hRD,hGc,hPc,hlog,h25⟩ := hbase N ((le_max_left _ _).trans hN)
  have hfixed : (10:ℝ)^22*W0 ≤ W := by
    simpa only [W0,W,x,mul_assoc] using (hlarge N ((le_max_right _ _).trans hN)).1
  have hRcost : 4*(361^2*R) ≤ W := by
    have hh := mul_le_mul_of_nonneg_left hRc (by norm_num : (0:ℝ) ≤ 361^2)
    have hh' : (361:ℝ)^2*W0 ≤ (10:ℝ)^22*W0 :=
      mul_le_mul_of_nonneg_right (by norm_num) hW0
    exact (show 4*(361^2*R) ≤ (361:ℝ)^2*W0 by nlinarith only [hh]).trans (hh'.trans hfixed)
  have hRDcost : 4*(361^2*R)*D ≤ W := by
    have hh := mul_le_mul_of_nonneg_left hRD (by norm_num : (0:ℝ) ≤ 361^2)
    have hh' : (361:ℝ)^2*W0 ≤ (10:ℝ)^22*W0 :=
      mul_le_mul_of_nonneg_right (by norm_num) hW0
    exact (show 4*(361^2*R)*D ≤ (361:ℝ)^2*W0 by nlinarith only [hh]).trans (hh'.trans hfixed)
  have hpoly : R^2*D^4 ≤ W0 := by
    have hpos : 0 ≤ R^2*D^4 := mul_nonneg (sq_nonneg _) (pow_nonneg hD0 _)
    have hh : R^2*D^4 ≤ 4*R^2*(16+400*D^4) := by
      nlinarith only [hpos,sq_nonneg R]
    exact hh.trans hGc
  have hGcost : (10:ℝ)^22*R^2*D^4 ≤ W := by
    have hh := mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ) ≤ 10^22)
    exact (show (10:ℝ)^22*R^2*D^4 ≤ (10:ℝ)^22*W0 by nlinarith only [hh]).trans hfixed
  have hDpoly : D^4 ≤ W0 := by nlinarith only [hPc,pow_nonneg hD0 4]
  have hPcost : 884450*D^4 ≤ W := by
    calc
      _ ≤ 884450*W0 := mul_le_mul_of_nonneg_left hDpoly (by norm_num)
      _ ≤ (10:ℝ)^22*W0 := mul_le_mul_of_nonneg_right (by norm_num) hW0
      _ ≤ W := hfixed
  exact ⟨hD,hR,hRcost,hRDcost,hGcost,hPcost,hlog,h25⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.WideProductPower
section
namespace OAI
namespace Falconer
 theorem wide_product_power {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let α := (1/2:ℝ)^N
      let δ := 4*α
      let D := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (s : ℝ) (Y : Finset ℝ) (P : ℝ → Finset (Space 2))
        (T : Space 2 → Finset (Space 2)) (NP : ℕ),
      let L := Real.exp ((s-ε)*(N:ℝ)*Real.log 2)
      let U := Real.exp ((s+ε)*(N:ℝ)*Real.log 2)
      κ ≤ s → s ≤ 1-8*κ → Y.Nonempty → 0 < NP → (NP:ℝ) ≤ U →
      (∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt δ (P y) ∧
        NormalizedFiniteBallBound δ s D (P y) ∧ L ≤ ((P y).card:ℝ) ∧
        (P y).card ≤ NP ∧ ∀ x ∈ P y, x 0 = y) →
      (∀ y ∈ Y, ∀ x ∈ P y, InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
        NormalizedFiniteBallBound δ s D (T x) ∧ L ≤ ((T x).card:ℝ) ∧
        ((T x).card:ℝ) ≤ U ∧ ∀ l ∈ T x, TubeIncident (3*δ) x l) →
      (∀ u r : ℝ, α ≤ r → r ≤ 1 → scalarBallMass Y u r ≤ D*r^(2*κ)*(Y.card:ℝ)) →
      Real.exp ((2*s+η)*(N:ℝ)*Real.log 2) ≤ ((Y.biUnion fun y => (P y).biUnion T).card:ℝ) := by
  obtain ⟨θ,Nmin,hθ,_,hmain⟩ := wide_product_incidence hκ hκ1
  obtain ⟨ε,η,Np,hε,hη,hNp,hparams⟩ := wide_product_parameters hθ hκ
  refine ⟨ε,η/2,max Nmin (max Np 5),hε,by positivity,lt_of_lt_of_le hNp ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro N hN
  dsimp only
  intro s Y P T NP hs hs1 hY hNP hNPupper hrows hpencils hYball
  let x := (N:ℝ)*Real.log 2
  let α := (1/2:ℝ)^N
  let δ := 4*α
  let D := Real.exp (ε*x)
  let R := Real.exp (η*x)
  let W := Real.exp (θ*x)
  let L := Real.exp ((s-ε)*x)
  let U := Real.exp ((s+ε)*x)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hDpos : 0 < D := Real.exp_pos _
  have hLpos : 0 < L := Real.exp_pos _
  have hUpos : 0 < U := Real.exp_pos _
  have hRpos : 0 < R := Real.exp_pos _
  obtain ⟨hD,hR,hRc,hRD,hGc,hPc,hlogc,h25⟩ := hparams N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hUL : U/L = D^2 := by
    change Real.exp ((s+ε)*x)/Real.exp ((s-ε)*x) = (Real.exp (ε*x))^2
    rw [← Real.exp_sub,← Real.exp_nat_mul]
    congr 1
    ring
  have hUeq : U = D^2*L := (div_eq_iff hLpos.ne').1 hUL
  have h4s : (4:ℝ)^s ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show s ≤ 1 by linarith only [hs1,hκ])
    simpa only [Real.rpow_one] using hh
  have h42s : (4:ℝ)^(2*s) ≤ 16 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show 2*s ≤ 2 by linarith only [hs1,hκ])
    norm_num only [Real.rpow_two,Nat.reducePow] at hh
    exact hh
  have h10s : (10:ℝ)^s ≤ 10 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
      (show s ≤ 1 by linarith only [hs1,hκ])
    simpa only [Real.rpow_one] using hh
  have hULwide : U/(L/361) = 361*D^2 := by
    calc
      _ = 361*(U/L) := by field_simp
      _ = _ := by rw [hUL]
  have hrow : (4:ℝ)^(2*s)+25*(D*(4:ℝ)^s)*((361*D*(10:ℝ)^s)*(4:ℝ)^s)*
      (U/(L/361))*(4:ℝ)^s ≤ 16+2085136000*D^4 := by
    rw [hULwide]
    calc
      _ ≤ 16+25*(D*4)*((361*D*10)*4)*(361*D^2)*4 := by
        apply add_le_add h42s
        gcongr
      _ = _ := by ring
  have hD4 : 1 ≤ D^4 := one_le_pow₀ hD
  have hrow' : 16+2085136000*D^4 ≤ (16+2085136000)*D^4 := by linarith only [hD4]
  have hGcost : 4*(361^2*R)^2*((4:ℝ)^(2*s)+25*(D*(4:ℝ)^s)*
      ((361*D*(10:ℝ)^s)*(4:ℝ)^s)*(U/(L/361))*(4:ℝ)^s) ≤ W := by
    calc
      _ ≤ 4*(361^2*R)^2*((16+2085136000)*D^4) :=
        mul_le_mul_of_nonneg_left (hrow.trans hrow') (by positivity)
      _ = (4*361^4*(16+2085136000))*(R^2*D^4) := by ring
      _ ≤ (10:ℝ)^22*(R^2*D^4) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (10:ℝ)^22*R^2*D^4 := by ring
      _ ≤ W := hGc
  have hPupper : ((7*NP:ℕ):ℝ) ≤ 7*U := by
    have hh := mul_le_mul_of_nonneg_left hNPupper (by norm_num : (0:ℝ) ≤ 7)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,U,x,mul_assoc] using hh
  have hPcost : ((7*NP:ℕ):ℝ)^2 ≤ W*(L*(L/361)/50) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (7*NP)) hPupper 2
    have hm := mul_le_mul_of_nonneg_right hPc (sq_nonneg L)
    calc
      _ ≤ (7*U)^2 := hsq
      _ = (884450*D^4)*L^2/18050 := by rw [hUeq]; ring
      _ ≤ W*L^2/18050 := div_le_div_of_nonneg_right hm (by norm_num)
      _ = _ := by ring
  have hlogNP : Real.log (NP:ℝ) ≤ (s+ε)*x := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr hNP) hNPupper
    simpa only [U,x,Real.log_exp,mul_assoc] using hh
  have hlog : Real.log ((7*NP:ℕ):ℝ) ≤ (1-4*κ)*x := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (Nat.cast_pos.mpr hNP).ne']
    have hsx := mul_le_mul_of_nonneg_right hs1 hx
    nlinarith only [hlogNP,hlogc,hsx]
  have hN5 : 5 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hsmall : δ ≤ 1/8 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) hN5
    norm_num at hh
    dsimp [δ,α]
    linarith only [hh]
  have hgrowth := hmain N ((le_max_left _ _).trans hN) Y P T s D D D L L U R NP
    hsmall hY hs (by linarith only [hs1,hκ]) hD hD hDpos.le hLpos hLpos hUpos.le hRpos hNP
    (by simpa only [D,L,x,mul_assoc] using hrows)
    (by simpa only [D,L,U,x,mul_assoc] using hpencils)
    (by simpa only [D,x,mul_assoc] using hYball)
    (by simpa only [W,x,mul_assoc] using hRc)
    (by simpa only [W,x,mul_assoc] using hRD)
    (by simpa only [W,x,mul_assoc] using hGcost)
    (by simpa only [W,x,mul_assoc] using hPcost)
    (by simpa only [x,mul_assoc] using hlog)
  have hfinal : Real.exp ((2*s+η/2)*x) ≤ R*(L*L/25) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).1
    have hh := Real.log_le_log (by positivity : 0 < 25*D^2) h25
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    simp only [D,Real.log_exp] at hh
    change Real.log (Real.exp ((2*s+η/2)*x)) ≤ Real.log (R*(L*L/25))
    rw [Real.log_exp,Real.log_mul hRpos.ne' (by positivity),Real.log_div (by positivity) (by norm_num),
      Real.log_mul hLpos.ne' hLpos.ne']
    simp only [R,L,Real.log_exp]
    norm_num only [Nat.cast_ofNat] at hh
    nlinarith only [hh]
  simpa only [x,mul_assoc] using hfinal.trans hgrowth.le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CenteredPacketPower
section
namespace OAI
namespace Falconer
open scoped Classical
theorem centered_packet_product_power {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let Δ := 4*(1/2:ℝ)^N
      let D := Real.exp (ε*(N:ℝ)*Real.log 2)
      ∀ (s c b : ℝ) (Y : Finset ℝ) (P : ℝ → Finset (Space 2))
        (S : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (NP : ℕ),
      let L := Real.exp ((s-ε)*(N:ℝ)*Real.log 2)
      let U := Real.exp ((s+ε)*(N:ℝ)*Real.log 2)
      κ ≤ s → s ≤ 1-8*κ → Y.Nonempty → 0 < NP → (NP:ℝ) ≤ U →
      (∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt Δ (P y) ∧
        NormalizedFiniteBallBound Δ s D (P y) ∧ L ≤ ((P y).card:ℝ) ∧
        (P y).card ≤ NP ∧ ∀ x ∈ P y, x 0 = y) →
      (∀ y ∈ Y, ∀ x ∈ P y, ∃ p ∈ S, p 1+c*p 0-b = Δ*x 1 ∧ |p 0-y| ≤ Δ) →
      (∀ p ∈ S, FiniteSeparatedAt (Δ^2) (T p) ∧
        NormalizedFiniteBallBound (Δ^2) s (D/Δ^s) (T p) ∧
        L ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ U ∧
        ∀ l ∈ T p, |l 0| ≤ 1 ∧ |l 0+c| ≤ Δ ∧ |l 1-b| ≤ Δ ∧ TubeIncident (Δ^2) p l) →
      (∀ u r : ℝ, (1/2:ℝ)^N ≤ r → r ≤ 1 →
        scalarBallMass Y u r ≤ D*r^(2*κ)*(Y.card:ℝ)) →
      Real.exp ((2*s+η)*(N:ℝ)*Real.log 2) ≤ ((S.biUnion T).card:ℝ) := by
  obtain ⟨ε,η,Nmin,hε,hη,hNmin,hmain⟩ := wide_product_power hκ hκ1
  refine ⟨ε,η,max Nmin 5,hε,hη,lt_of_lt_of_le hNmin (le_max_left _ _),?_⟩
  intro N hN
  dsimp only
  intro s c b Y P S T NP hs hs1 hY hNP hNPup hrows hrep hT hYball
  let Δ := 4*(1/2:ℝ)^N
  let D := Real.exp (ε*(N:ℝ)*Real.log 2)
  let L := Real.exp ((s-ε)*(N:ℝ)*Real.log 2)
  let U := Real.exp ((s+ε)*(N:ℝ)*Real.log 2)
  let Z := Y.biUnion P
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hN5 : 5 ≤ N := (le_max_right _ _).trans hN
  have hΔ1 : Δ ≤ 1 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) hN5
    norm_num at hh
    dsimp [Δ]
    linarith only [hh]
  have hrepZ : ∀ x ∈ Z, ∃ p ∈ S, p 1+c*p 0-b = Δ*x 1 ∧ |p 0-x 0| ≤ Δ := by
    intro x hx
    obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p,hp,h1,h0⟩ := hrep y hy x hx
    refine ⟨p,hp,h1,?_⟩
    rwa [(hrows y hy).2.2.2.2.2 x hx]
  obtain ⟨V,hcard,hV⟩ := centered_packet_pencil_lift hΔ hΔ1 Z S T hrepZ hT
  have hVp : ∀ y ∈ Y, ∀ x ∈ P y, InBoundedLineChart (V x) ∧
      FiniteSeparatedAt Δ (V x) ∧ NormalizedFiniteBallBound Δ s D (V x) ∧
      L ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ U ∧
      ∀ l ∈ V x, TubeIncident (3*Δ) x l := by
    intro y hy x hx
    obtain ⟨hc,hs,hr,hl,hu,hi⟩ := hV x (Finset.mem_biUnion.mpr ⟨y,hy,hx⟩)
    have he : (D/Δ^s)*Δ^s = D := div_mul_cancel₀ D (Real.rpow_pos_of_pos hΔ s).ne'
    rw [he] at hr
    exact ⟨hc,hs,hr,hl,hu,hi⟩
  have hgain := hmain N ((le_max_left _ _).trans hN) s Y P V NP hs hs1 hY hNP hNPup
    hrows hVp hYball
  have hunion : Y.biUnion (fun y => (P y).biUnion V) = Z.biUnion V := by
    simp only [Z,Finset.biUnion_biUnion]
  rw [hunion] at hgain
  exact hgain.trans hcard
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DirectedPacketRows
section
namespace OAI
namespace Falconer
open scoped Classical
theorem directed_local_packet_row (N : ℕ) {s t KI KP ρ y a c b : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP) (hρ : 0 < ρ)
    (hc : |c| ≤ 1) (P A : Finset (Space 2)) (hP : P.Nonempty) (hAP : A ⊆ P)
    (hsize : ρ*(P.card:ℝ) ≤ (A.card:ℝ))
    (hcell : ∀ p ∈ P, |p 0-y| ≤ 1/(2:ℝ)^N ∧ |p 1-a| ≤ 1/(2:ℝ)^N)
    (henergy : planarProjectionEnergy N s c
      (P.image (localPacketPoint (1/(2:ℝ)^N) y a)) ≤
      2*projectionEnergyBudget N s t KI KP*(P.card:ℝ)^2) :
    let Δ := 1/(2:ℝ)^N
    let K := projectedSubsetSampleConstant N s t KI KP ρ/(4:ℝ)^s
    ∃ R : Finset (Space 2), R.Nonempty ∧
      R.card ≤ Nat.ceil ((Δ/4)^(-s)) ∧ FiniteSeparatedAt Δ R ∧
      NormalizedFiniteBallBound Δ s K R ∧ 1 ≤ K*Δ^s*(R.card:ℝ) ∧
      ∀ x ∈ R, x 0 = y ∧ ∃ p ∈ A,
        p 1+c*p 0-b = Δ*x 1 ∧ |p 0-x 0| ≤ Δ := by
  dsimp only
  let Δ := 1/(2:ℝ)^N
  let F := localPacketPoint Δ y a
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ1 : Δ ≤ 1 := (div_le_one (by positivity : (0:ℝ) < (2:ℝ)^N)).2
    (one_le_pow₀ (by norm_num))
  have hcardP : (P.image F).card = P.card :=
    Finset.card_image_of_injective _ (localPacketPoint_injective hΔ y a)
  have hcardA : (A.image F).card = A.card :=
    Finset.card_image_of_injective _ (localPacketPoint_injective hΔ y a)
  have hsize' : ρ*((P.image F).card:ℝ) ≤ ((A.image F).card:ℝ) := by
    rwa [hcardP,hcardA]
  have henergy' : planarProjectionEnergy N s c (P.image F) ≤
      2*projectionEnergyBudget N s t KI KP*((P.image F).card:ℝ)^2 := by
    rwa [hcardP]
  obtain ⟨Q,hQ,hQA,hsep,hreg,_,hcardQ,_⟩ := robust_projection_subset N hs hst hKI hKP hc hρ
    (P.image F) (A.image F) (hP.image _)
    (localPacketPoint_chart hΔ P hcell) (Finset.image_subset_image hAP) hsize' henergy'
  let S := A.image (packetCenterPoint c b)
  let a' := a+c*y-b
  have hQS : Q ⊆ S.image (fun p => rowPoint 0 ((p 1-a')/(4*Δ))) := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hQA hq)
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨packetCenterPoint c b p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
    have he : lineParameterProjection c (F p)/4 =
        (packetCenterPoint c b p 1-a')/(4*Δ) := by
      dsimp [F,localPacketPoint,lineParameterProjection,packetCenterPoint,a']
      field_simp
      ring
    rw [he]
  have hnear : ∀ p ∈ S, |p 0-y| ≤ Δ := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hcell q (hAP hq)).1
  obtain ⟨R,hR,hRQ,hRsep,hRreg,hrep⟩ := projected_packet_row hΔ S Q hQ hQS hnear hsep hreg
  refine ⟨R,hR,?_,hRsep,hRreg,finite_ball_bound_card_lower hΔ hΔ1 hR hRreg,?_⟩
  · rwa [hRQ]
  · intro x hx
    obtain ⟨hx0,p,hp,hp1,hp0⟩ := hrep x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hx0,q,hq,hp1,hp0⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DirectedSampledRows
section
namespace OAI
namespace Falconer
open scoped Classical
theorem directed_sampled_packet_rows (n : ℕ) {s t KI KP ρ D c b : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP) (hρ : 0 < ρ)
    (hc : |c| ≤ 1) (hD : 0 ≤ D) (hbudget : projectedSubsetSampleConstant n s t KI KP ρ ≤ D)
    (Y : Finset ℝ) (P A : ℝ → Finset (Space 2)) (a : ℝ → ℝ)
    (S : Finset (Space 2))
    (hdata : ∀ y ∈ Y, (P y).Nonempty ∧ A y ⊆ P y ∧ A y ⊆ S ∧
      ρ*((P y).card:ℝ) ≤ ((A y).card:ℝ) ∧
      (∀ p ∈ P y, |p 0-y| ≤ 1/(2:ℝ)^n ∧ |p 1-a y| ≤ 1/(2:ℝ)^n) ∧
      planarProjectionEnergy n s c ((P y).image (localPacketPoint (1/(2:ℝ)^n) y (a y))) ≤
        2*projectionEnergyBudget n s t KI KP*((P y).card:ℝ)^2) :
    let Δ := 1/(2:ℝ)^n
    let α := Δ/4
    ∃ R : ℝ → Finset (Space 2), ∀ y ∈ Y,
      (R y).Nonempty ∧ FiniteSeparatedAt Δ (R y) ∧
      NormalizedFiniteBallBound Δ s D (R y) ∧
      1 ≤ D*α^s*((R y).card:ℝ) ∧ (R y).card ≤ Nat.ceil (α^(-s)) ∧
      ∀ x ∈ R y, x 0 = y ∧ ∃ p ∈ S, p 1+c*p 0-b = Δ*x 1 ∧ |p 0-x 0| ≤ Δ := by
  dsimp only
  let Δ := 1/(2:ℝ)^n
  let α := Δ/4
  let K := projectedSubsetSampleConstant n s t KI KP ρ
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have h4 : (1:ℝ) ≤ (4:ℝ)^s := Real.one_le_rpow (by norm_num) hs
  have h4p : 0 < (4:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) _
  have hK : K/(4:ℝ)^s ≤ D := (div_le_iff₀ h4p).2
    (hbudget.trans (le_mul_of_one_le_right hD h4))
  have hlocal (y : ℝ) (hy : y ∈ Y) := directed_local_packet_row n (c := c) (b := b) hs hst hKI hKP hρ hc
    (P y) (A y) (hdata y hy).1 (hdata y hy).2.1 (hdata y hy).2.2.2.1
    (hdata y hy).2.2.2.2.1 (hdata y hy).2.2.2.2.2
  let R : ℝ → Finset (Space 2) := fun y =>
    if hy : y ∈ Y then Classical.choose (hlocal y hy) else ∅
  refine ⟨R,?_⟩
  intro y hy
  have hr := Classical.choose_spec (hlocal y hy)
  have heR : R y = Classical.choose (hlocal y hy) := dif_pos hy
  rw [← heR] at hr
  obtain ⟨hne,hcard,hsep,hreg,hlow,hrep⟩ := hr
  have hcoef : (K/(4:ℝ)^s)*Δ^s = K*α^s := by
    have he : Δ = 4*α := by dsimp [α]; ring
    rw [he,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hα.le]
    field_simp
  have hlow' : 1 ≤ K*α^s*((R y).card:ℝ) := by
    change 1 ≤ (K/(4:ℝ)^s)*Δ^s*((R y).card:ℝ) at hlow
    rwa [hcoef] at hlow
  refine ⟨hne,hsep,?_,?_,hcard,?_⟩
  · intro z r hdr hr1
    have hr0 : 0 ≤ r := hΔ.le.trans hdr
    exact (hreg z r hdr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _))
  · exact hlow'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hα.le _)) (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨hx0,p,hp,hp1,hp0⟩ := hrep x hx
    exact ⟨hx0,p,(hdata y hy).2.2.1 hp,hp1,hp0⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CenteredPacketGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem centered_packet_gain_of_local_energy {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let L := fun s : ℝ => Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2)
      let U := fun s : ℝ => Real.exp ((s+ε)*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t KI KP ρ c b : ℝ) (Y : Finset ℝ)
        (P A : ℝ → Finset (Space 2)) (a : ℝ → ℝ)
        (S : Finset (Space 2)) (T : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → s < t → 0 ≤ KI → 0 ≤ KP → 0 < ρ → |c| ≤ 1 →
      Y.Nonempty → (∀ y ∈ Y, |y| ≤ 1) → 2 ≤ D →
      projectedSubsetSampleConstant n s t KI KP ρ ≤ D →
      (∀ y ∈ Y, (P y).Nonempty ∧ A y ⊆ P y ∧ A y ⊆ S ∧
        ρ*((P y).card:ℝ) ≤ ((A y).card:ℝ) ∧
        (∀ p ∈ P y, |p 0-y| ≤ Δ ∧ |p 1-a y| ≤ Δ) ∧
        planarProjectionEnergy n s c ((P y).image (localPacketPoint Δ y (a y))) ≤
          2*projectionEnergyBudget n s t KI KP*((P y).card:ℝ)^2) →
      (∀ p ∈ S, FiniteSeparatedAt (Δ^2) (T p) ∧
        NormalizedFiniteBallBound (Δ^2) s (D/Δ^s) (T p) ∧
        L s ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ U s ∧
        ∀ l ∈ T p, |l 0| ≤ 1 ∧ |l 0+c| ≤ Δ ∧ |l 1-b| ≤ Δ ∧ TubeIncident (Δ^2) p l) →
      (∀ u r : ℝ, Δ/4 ≤ r → r ≤ 1 → scalarBallMass Y u r ≤ D*r^(2*κ)*(Y.card:ℝ)) →
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((S.biUnion T).card:ℝ) := by
  obtain ⟨ε,η,N0,hε,hη,hN0,hmain⟩ := centered_packet_product_power hκ hκ1
  refine ⟨ε,η,N0,hε,hη,hN0,?_⟩
  intro n hn
  dsimp only
  intro s t KI KP ρ c b Y P A a S T hs hs1 hst hKI hKP hρ hc hY hYbound hD2 hbudget hdata hT hYball
  let Δ := 1/(2:ℝ)^n
  let α := (1/2:ℝ)^(n+2)
  let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let NP := Nat.ceil (α^(-s))
  have hscale : Δ = 4*α := by
    dsimp [Δ,α]
    rw [pow_add]
    norm_num
    rw [div_pow,one_pow]
    ring
  have hαeq : Δ/4 = α := by rw [hscale]; ring
  have hscale' : 1/(2:ℝ)^n = 4*(1/2:ℝ)^(n+2) := hscale
  have hs0 : 0 ≤ s := hκ.le.trans hs
  obtain ⟨R,hR⟩ := directed_sampled_packet_rows n (c := c) (b := b) hs0 hst hKI hKP hρ hc
    (zero_le_two.trans hD2) hbudget Y P A a S hdata
  obtain ⟨hNPup,hsize⟩ := sampled_row_cardinality_bounds (n+2) hs0 hD2
  have hNP : 0 < NP := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by dsimp [α]; positivity) _)
  have hrows : ∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt (4*α) (R y) ∧
      NormalizedFiniteBallBound (4*α) s D (R y) ∧
      Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((R y).card:ℝ) ∧
      (R y).card ≤ NP ∧ ∀ x ∈ R y, x 0 = y := by
    intro y hy
    obtain ⟨_,hsep,hreg,hlow,hup,hrep⟩ := hR y hy
    have hlow' : 1 ≤ D*α^s*((R y).card:ℝ) := by
      change 1 ≤ D*(Δ/4)^s*((R y).card:ℝ) at hlow
      rwa [hαeq] at hlow
    have hlo := hsize ((R y).card:ℝ) hlow'
    refine ⟨hYbound y hy,?_,?_,hlo,?_,?_⟩
    · simpa only [← hscale] using hsep
    · simpa only [← hscale] using hreg
    · simpa only [NP,← hαeq] using hup
    · exact fun x hx => (hrep x hx).1
  have hrep : ∀ y ∈ Y, ∀ x ∈ R y, ∃ p ∈ S,
      p 1+c*p 0-b = (4*α)*x 1 ∧ |p 0-y| ≤ 4*α := by
    intro y hy x hx
    obtain ⟨hx0,p,hp,hp1,hp0⟩ := (hR y hy).2.2.2.2.2 x hx
    rw [hx0] at hp0
    exact ⟨p,hp,by simpa only [← hscale] using hp1,by simpa only [← hscale] using hp0⟩
  apply hmain (n+2) hn s c b Y R S T NP hs hs1 hY hNP hNPup hrows hrep
  · simpa only [← hscale'] using hT
  · intro u r hr hr1
    apply hYball u r ?_ hr1
    change Δ/4 ≤ r
    rwa [hαeq]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LocalPencilPacketGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem centered_packet_gain_from_local_pencils {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let L := fun s : ℝ => Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2)
      let U := fun s : ℝ => Real.exp ((s+ε)*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t KI KP ρ c b : ℝ) (Y : Finset ℝ)
        (P A : ℝ → Finset (Space 2)) (a : ℝ → ℝ)
        (T : ℝ → Space 2 → Finset (Space 2)) (G : Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → s < t → 0 ≤ KI → 0 ≤ KP → 0 < ρ → |c| ≤ 1 →
      Y.Nonempty → (∀ y ∈ Y, |y| ≤ 1) → 2 ≤ D →
      projectedSubsetSampleConstant n s t KI KP ρ ≤ D →
      (∀ y ∈ Y, (P y).Nonempty ∧ A y ⊆ P y ∧
        ρ*((P y).card:ℝ) ≤ ((A y).card:ℝ) ∧
        (∀ p ∈ P y, |p 0-y| ≤ Δ ∧ |p 1-a y| ≤ Δ) ∧
        planarProjectionEnergy n s c ((P y).image (localPacketPoint Δ y (a y))) ≤
          2*projectionEnergyBudget n s t KI KP*((P y).card:ℝ)^2) →
      (∀ y ∈ Y, ∀ p ∈ A y, T y p ⊆ G ∧ FiniteSeparatedAt (Δ^2) (T y p) ∧
        NormalizedFiniteBallBound (Δ^2) s (D/Δ^s) (T y p) ∧
        L s ≤ ((T y p).card:ℝ) ∧ ((T y p).card:ℝ) ≤ U s ∧
        ∀ l ∈ T y p, |l 0| ≤ 1 ∧ |l 0+c| ≤ Δ ∧ |l 1-b| ≤ Δ ∧ TubeIncident (Δ^2) p l) →
      (∀ u r : ℝ, Δ/4 ≤ r → r ≤ 1 → scalarBallMass Y u r ≤ D*r^(2*κ)*(Y.card:ℝ)) →
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ (G.card:ℝ) := by
  obtain ⟨ε,η,N0,hε,hη,hN0,hmain⟩ := centered_packet_gain_of_local_energy hκ hκ1
  refine ⟨ε,η,N0,hε,hη,hN0,?_⟩
  intro n hn
  dsimp only
  intro s t KI KP ρ c b Y P A a T G hs hs1 hst hKI hKP hρ hc hY hYbound hD hbudget hdata hT hYball
  let S := Y.biUnion A
  have hrep (p : Space 2) (hp : p ∈ S) : ∃ y ∈ Y, p ∈ A y := Finset.mem_biUnion.mp hp
  let V := fun p => if hp : p ∈ S then T (Classical.choose (hrep p hp)) p else ∅
  have hV (p : Space 2) (hp : p ∈ S) := by
    have hw := Classical.choose_spec (hrep p hp)
    have ht := hT (Classical.choose (hrep p hp)) hw.1 p hw.2
    have he : V p = T (Classical.choose (hrep p hp)) p := dif_pos hp
    rw [← he] at ht
    exact ht
  have hgain := hmain n hn s t KI KP ρ c b Y P A a S V hs hs1 hst hKI hKP hρ hc hY hYbound hD hbudget
    (by
      intro y hy
      obtain ⟨hp,hap,hsize,hcell,henergy⟩ := hdata y hy
      exact ⟨hp,hap,Finset.subset_biUnion_of_mem A hy,hsize,hcell,henergy⟩)
    (fun p hp => (hV p hp).2) hYball
  have hcover : S.biUnion V ⊆ G := by
    intro l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    exact (hV p hp).1 hl
  exact hgain.trans (Nat.cast_le.mpr (Finset.card_le_card hcover))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CoarsePacketGain
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem coarse_packet_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let Lo := fun s : ℝ => Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2)
      let Up := fun s : ℝ => Real.exp ((s+ε)*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t K KP KF m M mF MF L J B R : ℝ) (C : Finset (Space 2))
        (T P : Space 2 → Finset (Space 2))
        (V : Space 2 → Space 2 → Finset (Space 2)) (q : Space 2 → Space 2 → Space 2)
        (G : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      1 ≤ K → 1 ≤ KP → 1 ≤ KF → 0 < m → 0 < L → 0 < mF → 0 < MF →
      0 < J → 0 < B → 1 ≤ R → C.Nonempty → InBoundedLineChart C →
      FiniteSeparatedAt (1/(2:ℝ)^(n+3)) C →
      NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) t K C →
      (∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
        InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^(n+3)) (T x) ∧
        NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) s K (T x) ∧
        ∀ a ∈ T x, TubeIncident (1/(2:ℝ)^(n+3)) x a) →
      ((C.biUnion T).card:ℝ) ≤ L →
      (∀ x ∈ C, (P x).Nonempty ∧
        (∀ p ∈ P x, |p 0-x 0| ≤ Δ ∧ |p 1-x 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t KP ((P x).image (localPacketPoint Δ (x 0) (x 1)))) →
      (∀ x ∈ C, ∀ p ∈ P x, mF ≤ ((V x p).card:ℝ) ∧ ((V x p).card:ℝ) ≤ MF ∧
        FiniteSeparatedAt (Δ^2) (V x p) ∧ NormalizedFiniteBallBound (Δ^2) s KF (V x p) ∧
        ∀ l ∈ V x p, |l 0| ≤ 1 ∧ TubeIncident (Δ^2) p l) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, dist l (q x l) ≤ Δ) →
      (∀ x ∈ C, ∀ a ∈ T x,
        ((∑ p ∈ P x, (V x p).card):ℝ) ≤ 2*J*B*(coarsePencilWeight (P x) (V x) (q x) a:ℝ)) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, l ∈ G (q x l)) →
      4*pencilEnergyCutoff (n+3) s t (50*K) M (m/50) C*
        (4*L/((m/50)*(C.card:ℝ)))^2*(2:ℝ)^(t-s) ≤ R →
      100*R ≤ D → 2 ≤ D →
      Lo s ≤ mF/(4*J*B) → KF*Δ^s*MF ≤ Up s → KF*(4*J*B*MF/mF) ≤ D/Δ^s →
      projectedSubsetSampleConstant n s t (25*K*(4:ℝ)^s) KP
        (mF/(4*J*B*(KF*Δ^s*MF))) ≤ D →
      ∃ a ∈ C.biUnion T,
        Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((G a).card:ℝ) := by
  obtain ⟨ε,η,N0,hε,hη,hN0,hmain⟩ := centered_packet_gain_from_local_pencils hκ hκ1
  refine ⟨ε,η,N0,hε,hη,hN0,?_⟩
  intro n hn
  dsimp only
  intro s t K KP KF m M mF MF L J B R C T P V q G
    hs hs1 hgap ht hK hKP hKF hm hL hmF hMF hJ hB hR hC hCchart hCsep hCball
    hT hunion hP hV hnear hweight hG hfiber hrow hD hlo hup hreg hsample
  let Δ := 1/(2:ℝ)^n
  let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Q := fun x => (P x).image (localPacketPoint Δ (x 0) (x 1))
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ1 : Δ ≤ 1 := (div_le_one (by positivity : (0:ℝ) < 2^n)).2
    (one_le_pow₀ (by norm_num))
  have hδΔ : Δ^2 ≤ Δ := by nlinarith only [hΔ,hΔ1]
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hst : s < t := by linarith only [hκ,hgap]
  obtain ⟨a,ha,Y,hY,_,hYball,c,hc⟩ := good_coarse_rows n hs0 hst
    (show 2*κ ≤ 1 by linarith only [hs,hs1]) hgap hK hKP hm hL hR
    C T Q hC hCchart hCsep hCball hT (by
      intro x hx
      exact ⟨(hP x hx).1.image _,localPacketPoint_chart hΔ (P x) (hP x hx).2.1,(hP x hx).2.2⟩)
    hunion hfiber
  have chooseA (x : Space 2) (hx : x ∈ C ∧ a ∈ T x) :=
    quantitative_packet_points (pow_pos hΔ 2) hΔ hδΔ hs0 hKF hmF hMF hJ hB
      (P x) (V x) (hP x hx.1).1 (q x) a (hnear x hx.1) (hV x hx.1) (hweight x hx.1 a hx.2)
  let A := fun x => if hx : x ∈ C ∧ a ∈ T x then Classical.choose (chooseA x hx) else ∅
  have hA (x : Space 2) (hx : x ∈ C ∧ a ∈ T x) := by
    have hh := Classical.choose_spec (chooseA x hx)
    have he : A x = Classical.choose (chooseA x hx) := dif_pos hx
    rw [← he] at hh
    exact hh
  have ha0 : |a 0| ≤ 1 := by
    obtain ⟨x,hx,hax⟩ := Finset.mem_biUnion.mp ha
    exact ((hT x hx).2.2.1 a hax).1
  refine ⟨a,ha,?_⟩
  apply hmain n hn s t (25*K*(4:ℝ)^s) KP (mF/(4*J*B*(KF*Δ^s*MF)))
    (-a 0) (a 1) Y (fun y => P (c y)) (fun y => A (c y)) (fun y => c y 1)
    (fun y p => (V (c y) p).filter fun l => q (c y) l = a) (G a)
    hs hs1 hst (by positivity) (zero_le_one.trans hKP) (by positivity)
    (by simpa only [abs_neg] using ha0) hY (fun y hy => (hc y hy).2.2.1) hD hsample
  · intro y hy
    have hcy := hc y hy
    have hh := hA (c y) ⟨hcy.1,hcy.2.2.2.1⟩
    refine ⟨(hP (c y) hcy.1).1,hh.1,hh.2.2.1,?_,?_⟩
    · intro p hp
      simpa only [hcy.2.1] using (hP (c y) hcy.1).2.1 p hp
    · have he := hcy.2.2.2.2
      dsimp only [Q] at he
      rw [Finset.card_image_of_injective _ (localPacketPoint_injective hΔ _ _)] at he
      simpa only [hcy.2.1] using he
  · intro y hy p hp
    have hcy := hc y hy
    have hh := hA (c y) ⟨hcy.1,hcy.2.2.2.1⟩
    obtain ⟨_,hlo',hup',hsep',hball',hinc'⟩ := hh.2.2.2 p hp
    refine ⟨?_,hsep',?_,hlo.trans hlo',hup'.trans hup,?_⟩
    · intro l hl
      obtain ⟨hlV,hlq⟩ := Finset.mem_filter.mp hl
      simpa only [hlq] using hG (c y) hcy.1 p (hh.1 hp) l hlV
    · intro z r hr hr1
      exact (hball' z r hr hr1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hreg (Real.rpow_nonneg ((pow_nonneg hΔ.le 2).trans hr) _))
        (Nat.cast_nonneg _))
    · intro l hl
      simpa only [sub_eq_add_neg] using hinc' l hl
  · intro u r hr hr1
    have hscale : 1/(2:ℝ)^(n+3) = Δ/8 := by
      dsimp [Δ]
      rw [pow_add]
      norm_num
      ring
    have hr' : 1/(2:ℝ)^(n+3) ≤ r := by rw [hscale]; linarith only [hr,hΔ]
    exact (hYball u r hr' hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrow (Real.rpow_nonneg (le_trans (by positivity : 0 ≤ (1/(2:ℝ)^n)/4) hr) _))
      (Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiberRegularityBudget
section
namespace OAI
namespace Falconer
theorem planarCriticalConstant_upper (N : ℕ) {t : ℝ} (ht : t ≤ 2) :
    planarCriticalConstant N t ≤ 21*((N:ℝ)+1) := by
  have h2 : (2:ℝ)^t ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
      _ = 4 := by norm_num
  unfold planarCriticalConstant
  calc
    _ ≤ 1+4*(1+(N:ℝ)*4) := by gcongr
    _ ≤ _ := by have := Nat.cast_nonneg (α := ℝ) N; linarith
theorem regular_fiber_constant_eq (N : ℕ) (s t K M m L : ℝ)
    (P : Finset (Space 2)) (hm : m ≠ 0) (hP : (P.card:ℝ) ≠ 0) :
    4*pencilEnergyCutoff N s t K M m P*(4*L/(m*(P.card:ℝ)))^2*(2:ℝ)^(t-s) =
      1024*(K*(80*(1/(2:ℝ)^N))^s*M)^2*(L/m^2)^2*
        (1+2*K*planarCriticalConstant N t)*(1+K*planarPotentialConstant s t)*
        (2:ℝ)^(t-s) := by
  unfold pencilEnergyCutoff pencilEnergyBudget pencilMomentBudget
  field_simp
  ring
theorem regular_fiber_constant_upper (N : ℕ) {κ s t K M m L D : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : t ≤ 2) (hgap : κ ≤ t-s)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hm : 0 < m) (hL : 0 ≤ L)
    (hD : 1 ≤ D) (hKD : K ≤ D)
    (hMD : M ≤ D/(1/(2:ℝ)^N)^s)
    (hmD : 1/(D*(1/(2:ℝ)^N)^s) ≤ m)
    (hLD : L ≤ D/((1/(2:ℝ)^N)^s)^2)
    (P : Finset (Space 2)) (hP : P.Nonempty) :
    4*pencilEnergyCutoff N s t K M m P*(4*L/(m*(P.card:ℝ)))^2*(2:ℝ)^(t-s) ≤
      (1127219200*(1+projectionGapConstant κ))*((N:ℝ)+1)*D^12 := by
  have hst : s < t := by linarith only [hκ,hgap]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hδ _
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hs1
  have hA : K*(80*(1/(2:ℝ)^N))^s*M ≤ 80*D^2 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hδ.le]
    calc
      _ ≤ D*(80*(1/(2:ℝ)^N)^s)*(D/(1/(2:ℝ)^N)^s) := by gcongr
      _ = _ := by field_simp
  have hB : L/m^2 ≤ D^3 := by
    calc
      _ ≤ (D/((1/(2:ℝ)^N)^s)^2)/(1/(D*(1/(2:ℝ)^N)^s))^2 := by
        gcongr
      _ = _ := by field_simp
  have hcrit0 : 0 ≤ planarCriticalConstant N t := by
    unfold planarCriticalConstant
    positivity
  have hpot0 : 0 ≤ planarPotentialConstant s t := (planarPotentialConstant_pos hst).le
  have hcrit : 1+2*K*planarCriticalConstant N t ≤ 43*D*((N:ℝ)+1) := by
    calc
      _ ≤ 1+2*D*(21*((N:ℝ)+1)) := by
        gcongr
        exact planarCriticalConstant_upper N ht
      _ ≤ _ := by
        have hh : 1 ≤ D*((N:ℝ)+1) := by
          calc
            1 ≤ D := hD
            _ ≤ D*((N:ℝ)+1) := by nlinarith only [mul_nonneg hD0.le (Nat.cast_nonneg (α := ℝ) N)]
        nlinarith only [hh]
  have hH : 0 < projectionGapConstant κ := projectionGapConstant_pos hκ
  have hpot : 1+K*planarPotentialConstant s t ≤ (1+projectionGapConstant κ)*D := by
    calc
      _ ≤ 1+D*projectionGapConstant κ := by
        gcongr
        exact planarPotentialConstant_gap hκ hs1 hgap
      _ ≤ _ := by nlinarith only [hD]
  have h2 : (2:ℝ)^(t-s) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [ht,hs])
      _ = 4 := by norm_num
  rw [regular_fiber_constant_eq N s t K M m L P (ne_of_gt hm)
    (ne_of_gt (Nat.cast_pos.mpr hP.card_pos))]
  calc
    _ ≤ 1024*(80*D^2)^2*(D^3)^2*(43*D*((N:ℝ)+1))*
        ((1+projectionGapConstant κ)*D)*4 := by
      gcongr
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketParameterBounds
section
namespace OAI
namespace Falconer
theorem packet_parameter_bounds {Δ s E KF J B m M : ℝ}
    (hΔ : 0 < Δ) (hE : 1 ≤ E) (hKF : 1 ≤ KF) (hKFup : KF ≤ E)
    (hJ : 0 < J) (hJup : J ≤ E) (hB : 0 < B) (hBup : B ≤ E/Δ^s)
    (hm : 1/(E*(Δ^s)^2) ≤ m) (hM : 0 < M) (hMup : M ≤ E/(Δ^s)^2) :
    1/(4*E^3*Δ^s) ≤ m/(4*J*B) ∧
    KF*Δ^s*M ≤ E^2/Δ^s ∧
    KF*(4*J*B*M/m) ≤ 4*E^5/Δ^s ∧
    1/(4*E^5) ≤ m/(4*J*B*(KF*Δ^s*M)) := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hpow : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hm0 : 0 < m := (by positivity : 0 < 1/(E*(Δ^s)^2)).trans_le hm
  have hKF0 : 0 < KF := zero_lt_one.trans_le hKF
  constructor
  · calc
      _ = (1/(E*(Δ^s)^2))/(4*E*(E/Δ^s)) := by field_simp
      _ ≤ _ := by gcongr
  constructor
  · calc
      _ ≤ E*Δ^s*(E/(Δ^s)^2) := by gcongr
      _ = _ := by field_simp
  constructor
  · calc
      _ ≤ E*(4*E*(E/Δ^s)*(E/(Δ^s)^2)/(1/(E*(Δ^s)^2))) := by gcongr
      _ = _ := by field_simp
  · calc
      _ = (1/(E*(Δ^s)^2))/(4*E*(E/Δ^s)*(E*Δ^s*(E/(Δ^s)^2))) := by
        field_simp
      _ ≤ _ := by gcongr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketCardinalityScales
section
namespace OAI
namespace Falconer
theorem shifted_packet_powers (N : ℕ) (s ε : ℝ) :
    Real.exp ((s-ε)*((N+2:ℕ):ℝ)*Real.log 2) =
      (4:ℝ)^s/(Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)*(1/(2:ℝ)^N)^s) ∧
    Real.exp ((s+ε)*((N+2:ℕ):ℝ)*Real.log 2) =
      (4:ℝ)^s*Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)/(1/(2:ℝ)^N)^s := by
  have hpow : (1/(2:ℝ)^N)^s = Real.exp (-s*(N:ℝ)*Real.log 2) := by
    simpa only [div_pow,one_pow] using half_power_rpow_exp N s
  have h4 : (4:ℝ)^s = Real.exp (2*s*Real.log 2) := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.rpow_def_of_pos (by positivity),Real.log_pow]
    congr 1
    ring
  rw [hpow,h4]
  constructor
  · rw [← Real.exp_add,← Real.exp_sub]
    congr 1
    push_cast
    ring
  · rw [← Real.exp_add,← Real.exp_sub]
    congr 1
    push_cast
    ring
theorem packet_cardinality_scales (N : ℕ) {s ε E KF J B m M : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hE : 1 ≤ E) (hKF : 1 ≤ KF) (hKFup : KF ≤ E)
    (hJ : 0 < J) (hJup : J ≤ E) (hB : 0 < B) (hBup : B ≤ E/(1/(2:ℝ)^N)^s)
    (hm : 1/(E*((1/(2:ℝ)^N)^s)^2) ≤ m)
    (hM : 0 < M) (hMup : M ≤ E/((1/(2:ℝ)^N)^s)^2)
    (hloss : 16*E^5 ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)) :
    Real.exp ((s-ε)*((N+2:ℕ):ℝ)*Real.log 2) ≤ m/(4*J*B) ∧
    KF*(1/(2:ℝ)^N)^s*M ≤ Real.exp ((s+ε)*((N+2:ℕ):ℝ)*Real.log 2) ∧
    KF*(4*J*B*M/m) ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)/(1/(2:ℝ)^N)^s := by
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hδ _
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hE3 : E^3 ≤ E^5 := pow_le_pow_right₀ hE (by norm_num)
  have hE2 : E^2 ≤ E^5 := pow_le_pow_right₀ hE (by norm_num)
  have h4up : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) hs1
  have h4lo : (1:ℝ) ≤ 4^s := Real.one_le_rpow (by norm_num) hs
  obtain ⟨hlo,hup,hreg,_⟩ := packet_parameter_bounds hδ hE hKF hKFup hJ hJup hB hBup hm hM hMup
  obtain ⟨hshiftlo,hshiftup⟩ := shifted_packet_powers N s ε
  refine ⟨?_,?_,?_⟩
  · rw [hshiftlo]
    apply le_trans _ hlo
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hL : 16*E^3 ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2) :=
      (mul_le_mul_of_nonneg_left hE3 (by norm_num)).trans hloss
    have hh := mul_le_mul_of_nonneg_left h4up (show 0 ≤ 4*E^3 by positivity)
    have hh' : (4:ℝ)^s*(4*E^3) ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2) := by
      nlinarith only [hh,hL]
    nlinarith only [mul_le_mul_of_nonneg_right hh' hδs.le]
  · apply hup.trans
    rw [hshiftup]
    apply div_le_div_of_nonneg_right _ hδs.le
    have hD : E^2 ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2) := by
      have hh : E^5 ≤ 16*E^5 := by nlinarith only [pow_nonneg hE0.le 5]
      exact hE2.trans (hh.trans hloss)
    exact hD.trans (le_mul_of_one_le_left (Real.exp_pos _).le h4lo)
  · exact hreg.trans (div_le_div_of_nonneg_right
      ((show 4*E^5 ≤ 16*E^5 by nlinarith only [pow_nonneg hE0.le 5]).trans hloss) hδs.le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketSamplingBudget
section
namespace OAI
namespace Falconer
theorem packet_sampling_budget (N : ℕ) {κ s t E K KP KF J B m M : ℝ}
    (hκ : 0 < κ) (hs : s ≤ 1) (hgap : κ ≤ t-s)
    (hE : 1 ≤ E) (hK : 0 ≤ K) (hKup : K ≤ E) (hKP : 0 ≤ KP) (hKPup : KP ≤ E)
    (hKF : 1 ≤ KF) (hKFup : KF ≤ E) (hJ : 0 < J) (hJup : J ≤ E)
    (hB : 0 < B) (hBup : B ≤ E/(1/(2:ℝ)^N)^s)
    (hm : 1/(E*((1/(2:ℝ)^N)^s)^2) ≤ m)
    (hM : 0 < M) (hMup : M ≤ E/((1/(2:ℝ)^N)^s)^2) :
    projectedSubsetSampleConstant N s t (25*K*(4:ℝ)^s) KP
      (m/(4*J*B*(KF*(1/(2:ℝ)^N)^s*M))) ≤
        ((100:ℝ)^8*(512*(64*Real.exp 1*(1+32*projectionGapConstant κ)+100)^2))*
          ((N:ℝ)+1)^2*E^40 := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hE5 : E ≤ E^5 := by simpa only [pow_one] using pow_le_pow_right₀ hE (by norm_num : 1 ≤ 5)
  have hE51 : 1 ≤ E^5 := one_le_pow₀ hE
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hδ _
  have hm0 : 0 < m := (by positivity : 0 < 1/(E*((1/(2:ℝ)^N)^s)^2)).trans_le hm
  have h4 : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) hs
  have hKI : 25*K*(4:ℝ)^s ≤ 100*E^5 := by
    calc
      _ ≤ 25*E*4 := by gcongr
      _ ≤ _ := by nlinarith only [hE5]
  have hKPI : KP ≤ 100*E^5 := by
    have hh : E^5 ≤ 100*E^5 := by nlinarith only [hE51]
    exact hKPup.trans (hE5.trans hh)
  have hρ := (packet_parameter_bounds hδ hE hKF hKFup hJ hJup hB hBup hm hM hMup).2.2.2
  have hρ' : 1/(100*E^5) ≤ m/(4*J*B*(KF*(1/(2:ℝ)^N)^s*M)) := by
    apply le_trans _ hρ
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith only [hE51] : 4*E^5 ≤ 100*E^5)
  have hst : s < t := by linarith only [hκ,hgap]
  have hH := projectionGapConstant_pos hκ
  have hb := projectedSubsetSampleConstant_upper N hst hs (by positivity) hKP
    (show 1 ≤ 100*E^5 by nlinarith only [hE51]) hKI hKPI
    (by positivity : 0 < m/(4*J*B*(KF*(1/(2:ℝ)^N)^s*M))) hρ' hH.le
    (planarPotentialConstant_gap hκ hs hgap)
  convert hb using 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CoarsePacketParameters
section
namespace OAI
namespace Falconer
theorem coarse_packet_parameters {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let δ := 1/(2:ℝ)^(n+3)
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let D := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
      1 ≤ E ∧ 100 ≤ D ∧ ∀ s t K KP KF m M mF MF L J B : ℝ,
      0 ≤ s → s ≤ 1 → t ≤ 2 → κ ≤ t-s → 1 ≤ K → K ≤ E → 0 ≤ KP → KP ≤ E →
      1 ≤ KF → KF ≤ E → 0 < m → 0 ≤ M → M ≤ E/δ^s → 1/(E*δ^s) ≤ m →
      0 ≤ L → L ≤ E/(δ^s)^2 → 0 < J → J ≤ E → 0 < B → B ≤ E/Δ^s →
      1/(E*(Δ^s)^2) ≤ mF → 0 < MF → MF ≤ E/(Δ^s)^2 →
      (∀ C : Finset (Space 2), C.Nonempty →
        4*pencilEnergyCutoff (n+3) s t (50*K) M (m/50) C*
          (4*L/((m/50)*(C.card:ℝ)))^2*(2:ℝ)^(t-s) ≤ D/100) ∧
      Real.exp ((s-θ)*((n+2:ℕ):ℝ)*Real.log 2) ≤ mF/(4*J*B) ∧
      KF*Δ^s*MF ≤ Real.exp ((s+θ)*((n+2:ℕ):ℝ)*Real.log 2) ∧
      KF*(4*J*B*MF/mF) ≤ D/Δ^s ∧
      projectedSubsetSampleConstant n s t (25*K*(4:ℝ)^s) KP
        (mF/(4*J*B*(KF*Δ^s*MF))) ≤ D := by
  let H := projectionGapConstant κ
  let CF := 2*100*1127219200*(1+H)*(50:ℝ)^12
  let CS := (100:ℝ)^8*(512*(64*Real.exp 1*(1+32*H)+100)^2)
  let A := CF+CS
  have hH : 0 < H := projectionGapConstant_pos hκ
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCS : 0 ≤ CS := by dsimp [CS]; positivity
  obtain ⟨ε,N0,hε,hN0,hcost⟩ := packet_polynomial_loss hθ (show 0 ≤ A by dsimp [A]; positivity)
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro n hn
  dsimp only
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  obtain ⟨hE,hD,h16,hall⟩ := hcost (n+2) hn
  refine ⟨hE,hD,?_⟩
  intro s t K KP KF m M mF MF L J B hs hs1 ht hgap hK hKE hKP hKPE hKF hKFE hm hM hME hmE
    hL hLE hJ hJE hB hBE hmFE hMF hMFE
  have hst : s < t := by linarith only [hκ,hgap]
  have hE0 : 0 < E := Real.exp_pos _
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hE12 : E^12 ≤ E^48 := pow_le_pow_right₀ hE (by norm_num)
  have hE40 : E^40 ≤ E^48 := pow_le_pow_right₀ hE (by norm_num)
  have hdepth : (n:ℝ)+4 ≤ 2*((n:ℝ)+3)^2 := by nlinarith only [hN]
  have hall' : A*((n:ℝ)+3)^2*E^48 ≤ D := by
    have heq : (n:ℝ)+3 = ((n+2:ℕ):ℝ)+1 := by push_cast; ring
    rw [heq]
    exact hall
  have hCFall : CF*((n:ℝ)+3)^2*E^48 ≤ D := by
    apply le_trans _ hall'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show CF ≤ A by dsimp [A]; linarith only [hCS]) (sq_nonneg _)) (pow_nonneg hE0.le _)
  have hCSall : CS*((n:ℝ)+3)^2*E^48 ≤ D := by
    apply le_trans _ hall'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show CS ≤ A by dsimp [A]; linarith only [hCF]) (sq_nonneg _)) (pow_nonneg hE0.le _)
  obtain ⟨hlo,hup,hreg⟩ := packet_cardinality_scales n hs hs1 hE hKF hKFE hJ hJE hB hBE hmFE hMF hMFE h16
  refine ⟨?_,hlo,hup,hreg,?_⟩
  · intro C hC
    have hδs : 0 < (1/(2:ℝ)^(n+3))^s := by positivity
    have hE50 : 1 ≤ 50*E := by linarith only [hE]
    have hM50 : M ≤ (50*E)/(1/(2:ℝ)^(n+3))^s := hME.trans
      (div_le_div_of_nonneg_right (by linarith only [hE]) hδs.le)
    have hm50 : 1/((50*E)*(1/(2:ℝ)^(n+3))^s) ≤ m/50 := by
      have hh := div_le_div_of_nonneg_right hmE (by norm_num : (0:ℝ) ≤ 50)
      exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
    have hL50 : L ≤ (50*E)/((1/(2:ℝ)^(n+3))^s)^2 := hLE.trans
      (div_le_div_of_nonneg_right (by linarith only [hE]) (sq_nonneg _))
    have hf := regular_fiber_constant_upper (n+3) hκ hs hs1 ht hgap
      (show 0 ≤ 50*K by linarith only [hK]) hM (show 0 < m/50 by positivity) hL hE50
      (show 50*K ≤ 50*E by linarith only [hKE]) hM50 hm50 hL50 C hC
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 100)).2
    calc
      _ ≤ (1127219200*(1+H))*(((n+3:ℕ):ℝ)+1)*(50*E)^12*100 :=
        mul_le_mul_of_nonneg_right hf (by norm_num)
      _ = (100*1127219200*(1+H)*(50:ℝ)^12)*((n:ℝ)+4)*E^12 := by push_cast; ring
      _ ≤ (100*1127219200*(1+H)*(50:ℝ)^12)*(2*((n:ℝ)+3)^2)*E^48 := by gcongr
      _ = CF*((n:ℝ)+3)^2*E^48 := by dsimp [CF]; ring
      _ ≤ D := hCFall
  · have hb := packet_sampling_budget n hκ hs1 hgap hE (zero_le_one.trans hK) hKE hKP hKPE
      hKF hKFE hJ hJE hB hBE hmFE hMF hMFE
    apply hb.trans
    change CS*((n:ℝ)+1)^2*E^40 ≤ D
    calc
      _ ≤ CS*((n:ℝ)+3)^2*E^48 := by gcongr; linarith only [hN]
      _ ≤ D := hCSall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.WeakCoarsePacketGain
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem weak_coarse_packet_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let δ := 1/(2:ℝ)^(n+3)
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t m M mF MF L J B : ℝ) (C : Finset (Space 2))
        (T P : Space 2 → Finset (Space 2))
        (V : Space 2 → Space 2 → Finset (Space 2)) (q : Space 2 → Space 2 → Space 2)
        (G : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      0 < m → 0 ≤ M → M ≤ E/δ^s → 1/(E*δ^s) ≤ m →
      0 < L → L ≤ E/(δ^s)^2 → 0 < J → J ≤ E → 0 < B → B ≤ E/Δ^s →
      1/(E*(Δ^s)^2) ≤ mF → 0 < MF → MF ≤ E/(Δ^s)^2 →
      C.Nonempty → InBoundedLineChart C → FiniteSeparatedAt δ C →
      NormalizedFiniteBallBound δ t E C →
      (∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
        InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
        NormalizedFiniteBallBound δ s E (T x) ∧ ∀ a ∈ T x, TubeIncident δ x a) →
      ((C.biUnion T).card:ℝ) ≤ L →
      (∀ x ∈ C, (P x).Nonempty ∧
        (∀ p ∈ P x, |p 0-x 0| ≤ Δ ∧ |p 1-x 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t E ((P x).image (localPacketPoint Δ (x 0) (x 1)))) →
      (∀ x ∈ C, ∀ p ∈ P x, mF ≤ ((V x p).card:ℝ) ∧ ((V x p).card:ℝ) ≤ MF ∧
        FiniteSeparatedAt (Δ^2) (V x p) ∧ NormalizedFiniteBallBound (Δ^2) s E (V x p) ∧
        ∀ l ∈ V x p, |l 0| ≤ 1 ∧ TubeIncident (Δ^2) p l) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, dist l (q x l) ≤ Δ) →
      (∀ x ∈ C, ∀ a ∈ T x,
        ((∑ p ∈ P x, (V x p).card):ℝ) ≤ 2*J*B*(coarsePencilWeight (P x) (V x) (q x) a:ℝ)) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, l ∈ G (q x l)) →
      ∃ a ∈ C.biUnion T,
        Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((G a).card:ℝ) := by
  obtain ⟨θ,η,N1,hθ,hη,hN1,hmain⟩ := coarse_packet_gain hκ hκ1
  obtain ⟨ε,N2,hε,hN2,hpar⟩ := coarse_packet_parameters hκ hθ
  refine ⟨ε,η,max N1 N2,hε,hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m M mF MF L J B C T P V q G hs hs1 hgap ht hm hM hME hmE hL hLE
    hJ hJE hB hBE hmFE hMF hMFE hC hCchart hCsep hCball hT hunion hP hV hnear hweight hG
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hgap' : κ ≤ t-s := by linarith only [hκ,hgap]
  obtain ⟨hE,hD,hcost⟩ := hpar n ((le_max_right _ _).trans hn)
  obtain ⟨hfiber,hlo,hup,hreg,hsample⟩ := hcost s t E E E m M mF MF L J B hs0 hsone ht hgap'
    hE le_rfl (Real.exp_pos _).le le_rfl hE le_rfl hm hM hME hmE hL.le hLE hJ hJE hB hBE hmFE hMF hMFE
  have hmF : 0 < mF := (by positivity : 0 < 1/(E*((1/(2:ℝ)^n)^s)^2)).trans_le hmFE
  exact hmain n ((le_max_left _ _).trans hn) s t E E E m M mF MF L J B (D/100)
    C T P V q G hs hs1 hgap ht hE hE hE hm hL hmF hMF hJ hB
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 100)).2 (by simpa only [one_mul] using hD))
    hC hCchart hCsep hCball hT hunion hP hV hnear hweight hG (hfiber C hC)
    (by dsimp [D]; linarith) ((by norm_num : (2:ℝ) ≤ 100).trans hD) hlo hup hreg hsample
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FrozenCoarseObstruction
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem frozen_coarse_packet_impossible {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let δ := 1/(2:ℝ)^(n+3)
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t m M mF MF L J B : ℝ) (C : Finset (Space 2))
        (T P : Space 2 → Finset (Space 2))
        (V : Space 2 → Space 2 → Finset (Space 2)) (q : Space 2 → Space 2 → Space 2)
        (G : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      0 < m → 0 ≤ M → M ≤ E/δ^s → 1/(E*δ^s) ≤ m →
      0 < L → L ≤ E/(δ^s)^2 → 0 < J → J ≤ E → 0 < B → B ≤ E/Δ^s →
      1/(E*(Δ^s)^2) ≤ mF → 0 < MF → MF ≤ E/(Δ^s)^2 →
      C.Nonempty → InBoundedLineChart C → FiniteSeparatedAt δ C →
      NormalizedFiniteBallBound δ t E C →
      (∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
        InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
        NormalizedFiniteBallBound δ s E (T x) ∧ ∀ a ∈ T x, TubeIncident δ x a) →
      ((C.biUnion T).card:ℝ) ≤ L →
      (∀ x ∈ C, (P x).Nonempty ∧
        (∀ p ∈ P x, |p 0-x 0| ≤ Δ ∧ |p 1-x 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t E ((P x).image (localPacketPoint Δ (x 0) (x 1)))) →
      (∀ x ∈ C, ∀ p ∈ P x, mF ≤ ((V x p).card:ℝ) ∧ ((V x p).card:ℝ) ≤ MF ∧
        FiniteSeparatedAt (Δ^2) (V x p) ∧ NormalizedFiniteBallBound (Δ^2) s E (V x p) ∧
        ∀ l ∈ V x p, |l 0| ≤ 1 ∧ TubeIncident (Δ^2) p l) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, dist l (q x l) ≤ Δ) →
      (∀ x ∈ C, ∀ a ∈ T x,
        ((∑ p ∈ P x, (V x p).card):ℝ) ≤ 2*J*B*(coarsePencilWeight (P x) (V x) (q x) a:ℝ)) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, l ∈ G (q x l)) →
      (∃ k : ℕ, ∀ a ∈ C.biUnion T, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1)) →
      (∑ a ∈ C.biUnion T, ((G a).card:ℝ)) ≤ E/(Δ^s)^4 → False := by
  obtain ⟨εg,η,N1,hεg,hη,hN1,hgain⟩ := weak_coarse_packet_gain hκ hκ1
  let C0 := 160*(1+projectionGapConstant κ)
  have hC0 : 0 ≤ C0 := by
    have := projectionGapConstant_pos hκ
    dsimp [C0]
    positivity
  obtain ⟨εb,N2,hεb,hN2,hgapmain⟩ := packet_growth_gap hη hC0
  let ε := min εg εb
  refine ⟨ε,max N1 N2,lt_min hεg hεb,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m M mF MF L J B C T P V q G hs hs1 hgap ht hm hM hME hmE hL hLE
    hJ hJE hB hBE hmFE hMF hMFE hC hCchart hCsep hCball hT hunion hP hV hnear hweight hG hband htotal
  let Δ := 1/(2:ℝ)^n
  let δ := 1/(2:ℝ)^(n+3)
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Eg := Real.exp (εg*((n+2:ℕ):ℝ)*Real.log 2)
  have hε : 0 < ε := lt_min hεg hεb
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hEE : E ≤ Eg := Real.exp_le_exp.mpr (by
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδs : 0 < δ^s := Real.rpow_pos_of_pos hδ _
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have ball_mono {d u : ℝ} (hd : 0 ≤ d) {F : Finset (Space 2)}
      (h : NormalizedFiniteBallBound d u E F) : NormalizedFiniteBallBound d u Eg F := by
    intro z r hr hr1
    exact (h z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEE (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hMEg : M ≤ Eg/δ^s := hME.trans (div_le_div_of_nonneg_right hEE hδs.le)
  have hmEg : 1/(Eg*δ^s) ≤ m := le_trans (by gcongr) hmE
  have hLEg : L ≤ Eg/(δ^s)^2 := hLE.trans (div_le_div_of_nonneg_right hEE (sq_nonneg _))
  have hBEg : B ≤ Eg/Δ^s := hBE.trans (div_le_div_of_nonneg_right hEE hΔs.le)
  have hmFEg : 1/(Eg*(Δ^s)^2) ≤ mF := le_trans (by gcongr) hmFE
  have hMFEg : MF ≤ Eg/(Δ^s)^2 := hMFE.trans (div_le_div_of_nonneg_right hEE (sq_nonneg _))
  obtain ⟨a,ha,hlarge⟩ := hgain n ((le_max_left _ _).trans hn) s t m M mF MF L J B C T P V q G
    hs hs1 hgap ht hm hM hMEg hmEg hL hLEg hJ (hJE.trans hEE) hB hBEg hmFEg hMF hMFEg
    hC hCchart hCsep (ball_mono hδ.le hCball) (by
      intro x hx
      obtain ⟨hlo,hup,hchart,hsep,hball,hinc⟩ := hT x hx
      exact ⟨hlo,hup,hchart,hsep,ball_mono hδ.le hball,hinc⟩) hunion (by
      intro x hx
      obtain ⟨hp,hcell,hball⟩ := hP x hx
      exact ⟨hp,hcell,ball_mono hΔ.le hball⟩) (by
      intro x hx p hp
      obtain ⟨hlo,hup,hsep,hball,hinc⟩ := hV x hx p hp
      exact ⟨hlo,hup,hsep,ball_mono (sq_nonneg _) hball,hinc⟩) hnear hweight hG
  obtain ⟨k,hband⟩ := hband
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have hfrozen := frozen_packet_card_upper (n+3) k hs0 hst hE hm hM C T G hC hCchart hCball
    (fun x hx => ⟨(hT x hx).1,(hT x hx).2.1,(hT x hx).2.2.1,
      (hT x hx).2.2.2.2.1,(hT x hx).2.2.2.2.2⟩) hband htotal a ha
  have hρΔ : δ ≤ Δ := by
    dsimp [δ,Δ]
    exact one_div_le_one_div_of_le (pow_pos (by norm_num : (0:ℝ) < 2) n)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right n 3))
  have hsmall := frozen_packet_upper_power (n+3) hκ hs0 hsone hge (zero_le_one.trans hE)
    le_rfl hm hM hME hmE (by positivity : 0 ≤ E/(Δ^s)^4) le_rfl hE hΔ hρΔ
  exact hgapmain n ε s ((G a).card:ℝ) ((le_max_right _ _).trans hn) hε.le (min_le_right _ _)
    hs0 hlarge (hfrozen.trans hsmall)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.UniformSmallCoverPencils
section
namespace OAI
namespace Falconer
open scoped Classical
theorem uniform_small_cover_pencils (N : ℕ) {s t K L : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hunion : ((P.biUnion T).card:ℝ) ≤ L) :
    let J := Nat.log 2 (P.biUnion T).card+1
    ∃ k : ℕ, ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ (J:ℝ)*(R.card:ℝ) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) t (K*(J:ℝ)) R ∧
      1/(2*K*(1/(2:ℝ)^N)^s) ≤ (2:ℝ)^k ∧
      (2:ℝ)^k ≤ 2*L*(K*(J:ℝ))*(80*(1/(2:ℝ)^N))^s*
        (1+(K*(J:ℝ))*planarPotentialConstant s t) ∧
      ∀ x ∈ R, (2:ℝ)^k ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*(2:ℝ)^k := by
  let J := Nat.log 2 (P.biUnion T).card+1
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδ1 : 1/(2:ℝ)^N ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hJ : (1:ℝ) ≤ J := by dsimp [J]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hKJ : 1 ≤ K*(J:ℝ) := hK.trans (le_mul_of_one_le_right hK0 hJ)
  obtain ⟨k,R,hRP,hR,hsize,hRball,hband⟩ := uniform_pencil_size_band hδ.le hK0 P T hP hPball
    (fun x hx => (hT x hx).1)
  have hTball (x : Space 2) (hx : x ∈ R) :
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s (K*(J:ℝ)) (T x) := by
    intro z r hr hr1
    have hr0 : 0 ≤ r := hδ.le.trans hr
    have hk : K ≤ K*(J:ℝ) := le_mul_of_one_le_right hK0 hJ
    exact ((hT x (hRP hx)).2.2.1 z r hr hr1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _))
  have hlarge := comparable_pencil_size_upper N hs hst hKJ (by positivity : 0 < (2:ℝ)^k) hL
    R T hR (fun x hx => hPchart x (hRP hx)) hRball (by
      intro x hx
      exact ⟨(hband x hx).1,(hband x hx).2,(hT x (hRP hx)).2.1,hTball x hx,(hT x (hRP hx)).2.2.2⟩)
    ((Nat.cast_le.mpr (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left T hRP))).trans hunion)
  refine ⟨k,R,hRP,hR,hsize,hRball,?_,hlarge,hband⟩
  obtain ⟨x,hx⟩ := hR
  have hlow := finite_ball_bound_card_lower hδ hδ1 (hT x (hRP hx)).1 (hT x (hRP hx)).2.2.1
  have hh := mul_le_mul_of_nonneg_left (hband x hx).2 (show 0 ≤ K*(1/(2:ℝ)^N)^s by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 2*K*(1/(2:ℝ)^N)^s)).2
  nlinarith only [hlow,hh]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RegularPacketScaleBudget
section
namespace OAI
namespace Falconer
theorem regular_packet_scale_budget {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let N := n+2
      let K := Real.exp (ε*(N:ℝ)*Real.log 2)
      let D := K^2
      3 ≤ n ∧ 80 ≤ D ∧ projectionGapConstant κ ≤ D ∧
        13*K ≤ D ∧ 8*K ≤ D ∧ 10*(N:ℝ) ≤ D ∧
        D^40 ≤ Real.exp (θ*(N:ℝ)*Real.log 2) := by
  let ε := min (θ/80) 1
  let C := 80+projectionGapConstant κ
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hH := projectionGapConstant_pos hκ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N1,hN1,hpoly⟩ := dyadic_quadratic_loss hε hC
  refine ⟨ε,max N1 5,hε,min_le_right _ _,by omega,?_⟩
  intro n hn
  dsimp only
  let N := n+2
  let K := Real.exp (ε*(N:ℝ)*Real.log 2)
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hpoly' : C*((N:ℝ)+1)^2 ≤ K := hpoly N ((le_max_left _ _).trans hn)
  have hpoly1 : (1:ℝ) ≤ ((N:ℝ)+1)^2 := one_le_pow₀ (by linarith only [hN])
  have hCK : C ≤ K := (le_mul_of_one_le_right hC hpoly1).trans hpoly'
  have hK80 : 80 ≤ K := (show 80 ≤ C by dsimp [C]; linarith only [hH]).trans hCK
  have hK1 : 1 ≤ K := by linarith only [hK80]
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hKD : K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_left hK1 hK0]
  have h80poly : 80*((N:ℝ)+1)^2 ≤ K :=
    (mul_le_mul_of_nonneg_right (show 80 ≤ C by dsimp [C]; linarith only [hH]) (sq_nonneg _)).trans hpoly'
  have h13 : 13*K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_right hK80 hK0]
  have h8 : 8*K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_right hK80 hK0]
  refine ⟨by omega,hK80.trans hKD,?_,h13,h8,?_,?_⟩
  · exact (show projectionGapConstant κ ≤ C by dsimp [C]; linarith).trans (hCK.trans hKD)
  · have hh : 10*(N:ℝ) ≤ K := by nlinarith only [h80poly,hN,sq_nonneg (N:ℝ)]
    exact hh.trans hKD
  · change (K^2)^40 ≤ _
    rw [← pow_mul]
    change (Real.exp (ε*(N:ℝ)*Real.log 2))^(2*40) ≤ _
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have he : 80*ε ≤ θ := by
      have hh := min_le_left (θ/80) (1:ℝ)
      dsimp [ε]
      linarith only [hh]
    have hh := mul_le_mul_of_nonneg_right he (mul_nonneg hN (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    exact (le_of_eq (by dsimp [N]; push_cast; ring)).trans (hh.trans_eq (by dsimp [N]; push_cast; ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularSetAlternative
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_coarse_cover_alternative {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ FiniteSeparatedAt (Δ^2) (V p) ∧
          NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          1/(K*(Δ^s)^2) ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K/(Δ^s)^2 ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ (((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 ∧
          (((P.biUnion V).image (coarsePlanarRound ρ)).card:ℝ) ≤ K/(ρ^s)^2) := by
  obtain ⟨θ,N1,hθ,hN1,hfalse⟩ := frozen_coarse_packet_impossible hκ hκ1
  obtain ⟨ε,N2,hε,hε1,hN2,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  let S := fun c => P.filter fun p => coarsePlanarRound ρ p = c
  let Jv := Nat.log 2 (∑ p ∈ P, (V p).card)+1
  let Jf := Nat.log 2 (P.biUnion V).card+1
  obtain ⟨hn3,hD80,hHD,h13,h8,hdepth,hDE⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hdepth' : 10*((n:ℝ)+2) ≤ D := by
    change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hρs : 0 < ρ^s := Real.rpow_pos_of_pos hρ _
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hD1 : 1 ≤ D := by change 1 ≤ K^2; exact one_le_pow₀ hK1
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have ht0 : 0 ≤ t := hs0.trans hst.le
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have powE (a : ℕ) (ha : a ≤ 40) : D^a ≤ E :=
    (pow_le_pow_right₀ hD1 ha).trans hDE
  have hDE' : D ≤ E := by simpa only [pow_one] using powE 1 (by norm_num)
  have hKE : K ≤ E := hKD.trans hDE'
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  obtain ⟨hJp,hJf,hJv⟩ := small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall.1
  have hJpD : (Nat.log 2 P.card+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr hJp).trans (by push_cast; linarith only [hdepth',hn0])
  have hJvD : (Jv:ℝ) ≤ D :=
    (Nat.cast_le.mpr hJv).trans (by push_cast; linarith only [hdepth',hn0])
  have hJfD : (Jf:ℝ) ≤ D :=
    (Nat.cast_le.mpr hJf).trans (by push_cast; linarith only [hdepth',hn0])
  have hJv0 : 0 < (Jv:ℝ) := by dsimp [Jv]; positivity
  have hJf0 : 0 < (Jf:ℝ) := by dsimp [Jf]; positivity
  obtain ⟨C,hCP,hC,hCchart,hCsep,hCball,hcells,T,hT,hTU,hTUorig,hG,hGsum,hGmem,hnear⟩ :=
    regular_coarse_preparation n hn3 hs0 hsone ht0 ht hK1 hKD hD80 h13 P V hP hPsmall hPball
      (fun p hp => ⟨(hV p hp).1,(hV p hp).2.2.1,(hV p hp).2.2.2.2.2⟩)
      hJpD hJvD hpoint hsmall.2 hsmall.1
  let G := fineCoarsePacket ρ C (fun c => (S c).biUnion V)
  let Jc := Nat.log 2 (C.biUnion T).card+1
  have hCpow : (C.biUnion T).card ≤ 2^(5*n+6) := by
    have hu := small_union_card_dyadic n hε1 hsone (P.biUnion V).card hsmall.1
    have hc : (C.biUnion T).card ≤ 13*(P.biUnion V).card := by exact_mod_cast hTUorig
    calc
      _ ≤ 13*2^(5*n+2) := hc.trans (Nat.mul_le_mul_left _ hu)
      _ ≤ 16*2^(5*n+2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by rw [show 5*n+6 = (5*n+2)+4 by omega,pow_add]; norm_num; ring
  have hJcD : (Jc:ℝ) ≤ D := by
    have hh := packet_log_of_card_bound hCpow
    have hh' : Jc ≤ 5*n+7 := by dsimp [Jc]; omega
    exact (Nat.cast_le.mpr hh').trans (by push_cast; linarith only [hdepth',hn0])
  have hJc1 : (1:ℝ) ≤ Jc := by dsimp [Jc]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hD5 : 1 ≤ D^5 := one_le_pow₀ hD1
  obtain ⟨k,R,hRC,hR,_,hRball,hmlow,hmup,hband⟩ := uniform_small_cover_pencils (n+3) hs0 hst hD5
    (show 0 ≤ D/(ρ^s)^2 by positivity) C T hC hCchart hCball
    (fun c hc => ⟨(hT c hc).1,(hT c hc).2.1,(hT c hc).2.2.2.1,
      fun a ha => ((hT c hc).2.2.2.2 a ha).1⟩) hTU
  let m := (2:ℝ)^k
  let Kc := D^5*(Jc:ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hKc : 1 ≤ Kc := hD5.trans (le_mul_of_one_le_right (pow_nonneg hD0 _) hJc1)
  have hKc6 : Kc ≤ D^6 := by
    calc
      _ ≤ D^5*D := mul_le_mul_of_nonneg_left hJcD (pow_nonneg hD0 _)
      _ = _ := by ring
  have hMM : 2*m ≤ D^20/ρ^s := coarse_comparable_size_bound hρ hκ hs0 hsone hge hD80
    (zero_le_one.trans hKc) hKc6 (by positivity) le_rfl hHD hmup
  have hmlow6 : 1/(D^6*ρ^s) ≤ m := by
    apply le_trans _ hmlow
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hh : 2*D^5 ≤ D^6 := by
      calc
        _ ≤ D*D^5 := mul_le_mul_of_nonneg_right (by linarith only [hD80]) (pow_nonneg hD0 _)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hh hρs.le
  have mono_ball {d u A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d u A F) : NormalizedFiniteBallBound d u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hTreg (c : Space 2) (hc : c ∈ R) : NormalizedFiniteBallBound ρ s Kc (T c) :=
    mono_ball hρ.le (le_mul_of_one_le_right (pow_nonneg hD0 _) hJc1) (hT c (hRC hc)).2.2.2.1
  have hRu : R.biUnion T ⊆ C.biUnion T := Finset.biUnion_subset_biUnion_of_subset_left T hRC
  obtain ⟨Q,hQR,hQ,_,hQball,U,hU,hUsub,hUsum,hUband⟩ := frozen_coarse_configuration hρ
    (zero_le_one.trans hKc) hm (show 0 < 2*m by positivity) R T G hR hRball (by
      intro c hc
      exact ⟨(hband c hc).1,(hband c hc).2,(hT c (hRC hc)).2.1,(hT c (hRC hc)).2.2.1,
        hTreg c hc,fun a ha => ((hT c (hRC hc)).2.2.2.2 a ha).1⟩)
    (P.biUnion V).card (fun a ha => hG a (hRu ha))
  have hQC : Q ⊆ C := hQR.trans hRC
  have hUC : Q.biUnion U ⊆ C.biUnion T := hUsub.trans hRu
  have hF : 2*(Jf:ℝ)*(2*m)/m = 4*(Jf:ℝ) := by field_simp; norm_num
  have hF2 : 2*(Jf:ℝ)*(2*m)/m ≤ D^2 := by
    rw [hF]
    have hh : 4*D ≤ D^2 := by nlinarith only [hD80,hD0]
    exact (mul_le_mul_of_nonneg_left hJfD (by norm_num)).trans hh
  have hKF : Kc*(2*(Jf:ℝ)*(2*m)/m) ≤ E := by
    calc
      _ ≤ D^6*D^2 := mul_le_mul hKc6 hF2 (by positivity) (pow_nonneg hD0 _)
      _ = D^8 := by ring
      _ ≤ _ := powE 8 (by norm_num)
  have hm8 : 1/(D^8*ρ^s) ≤ m/(2*(Jf:ℝ)) := by
    calc
      _ ≤ (1/(D^6*ρ^s))/(2*D) := by
        rw [div_div]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hh : 2*D ≤ D^2 := by nlinarith only [hD80,hD0]
        calc
          _ = (2*D)*(D^6*ρ^s) := by ring
          _ ≤ D^2*(D^6*ρ^s) := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by ring
      _ ≤ _ := by gcongr
  have hMfinal : 2*m ≤ E/ρ^s := hMM.trans (div_le_div_of_nonneg_right (powE 20 (by norm_num)) hρs.le)
  have hmfinal : 1/(E*ρ^s) ≤ m/(2*(Jf:ℝ)) := by
    apply le_trans _ hm8
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_right (powE 8 (by norm_num)) hρs.le
  have hρeq : ρ = Δ/8 := by dsimp [ρ,Δ]; rw [pow_add]; norm_num; ring
  have hBfinal : 2*m ≤ E/Δ^s := by
    have hh := coarse_weight_scale_bound hΔ hsone hD80 (B := 2*m) (by simpa only [hρeq] using hMM)
    exact hh.trans (div_le_div_of_nonneg_right (powE 21 (by norm_num)) hΔs.le)
  apply hfalse n ((le_max_left _ _).trans hn) s t (m/(2*(Jf:ℝ))) (2*m)
    (1/(K*(Δ^s)^2)) (K/(Δ^s)^2) (D/(ρ^s)^2) (Jv:ℝ) (2*m) Q U S
    (fun _ p => V p) (fun c l => roundedIncidentLine ρ c (l 0)) G hs hs1 hgap ht
    (by positivity) (by positivity) hMfinal hmfinal (by positivity)
    (div_le_div_of_nonneg_right hDE' (sq_nonneg _)) hJv0 (hJvD.trans hDE') (by positivity) hBfinal
    (by gcongr) (by positivity) (by gcongr) hQ
    (fun c hc => hCchart c (hQC hc)) (finiteSeparatedAt_subset hQC hCsep)
    (mono_ball hρ.le hKF hQball)
  · intro c hc
    obtain ⟨_,_,hlo,hup,hchart,hsep,hball,hinc⟩ := hU c hc
    exact ⟨hlo,hup,hchart,hsep,mono_ball hρ.le hKF hball,hinc⟩
  · exact (Nat.cast_le.mpr (Finset.card_le_card hUC)).trans hTU
  · intro c hc
    obtain ⟨hne,hrect,hball⟩ := hcells c (hQC hc)
    exact ⟨hne,hrect,mono_ball hΔ.le (powE 5 (by norm_num)) hball⟩
  · intro c hc p hp
    have hpP := (Finset.mem_filter.mp hp).1
    obtain ⟨_,hsep,hball,hlo,hup,hinc⟩ := hV p hpP
    exact ⟨hlo,hup,hsep,mono_ball (sq_nonneg Δ) hKE hball,
      fun l hl => ⟨(hinc l hl).1.trans (by norm_num),(hinc l hl).2⟩⟩
  · exact fun c hc p hp l hl => hnear c (hQC hc) p hp l hl
  · intro c hc a ha
    have haT := (hU c hc).1 ha
    have hw := ((hT c (hQC hc)).2.2.2.2 a haT).2
    have hcard := (hband c (hQR hc)).2
    exact hw.trans (by gcongr)
  · exact fun c hc p hp l hl => hGmem c (hQC hc) p hp l hl
  · exact hUband
  · exact (hUsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hRu (fun a _ _ => Nat.cast_nonneg _))).trans
      (hGsum.trans (div_le_div_of_nonneg_right hDE' (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.UniformPacketBounds
section
namespace OAI
namespace Falconer
open scoped Classical
theorem uniform_packet_bounds (N : ℕ) {κ s t K D : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hgap : κ ≤ t-s)
    (hK : 1 ≤ K) (hKD : K ≤ D) (hD : 80 ≤ D) (hH : projectionGapConstant κ ≤ D)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hunion : ((P.biUnion T).card:ℝ) ≤ D/((1/(2:ℝ)^N)^s)^2)
    (hlog : (Nat.log 2 (P.biUnion T).card+1:ℕ) ≤ D) :
    ∃ k : ℕ, ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ D*(R.card:ℝ) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) t (D^2) R ∧
      1/(D^2*(1/(2:ℝ)^N)^s) ≤ (2:ℝ)^k ∧
      (2:ℝ)^k ≤ D^9/(1/(2:ℝ)^N)^s ∧
      ∀ x ∈ R, (2:ℝ)^k ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*(2:ℝ)^k := by
  let J := Nat.log 2 (P.biUnion T).card+1
  let δ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδs : 0 < δ^s := Real.rpow_pos_of_pos hδ _
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hJ0 : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  have hKJ : K*(J:ℝ) ≤ D^2 := by
    calc
      _ ≤ D*D := mul_le_mul hKD hlog hJ0 hD0
      _ = _ := by ring
  have hst : s < t := by linarith only [hκ,hgap]
  have hp := planarPotentialConstant_pos hst
  have hpot : planarPotentialConstant s t ≤ D := (planarPotentialConstant_gap hκ hs1 hgap).trans hH
  have hD3 : 1 ≤ D^3 := one_le_pow₀ hD1
  have h320 : 320 ≤ D^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 80) hD 3
    norm_num at hh
    linarith only [hh]
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 80) hs1
  obtain ⟨k,R,hRP,hR,hsize,hRball,hlo,hup,hband⟩ := uniform_small_cover_pencils N hs hst hK
    (show 0 ≤ D/((1/(2:ℝ)^N)^s)^2 by positivity) P T hP hPchart hPball hT hunion
  refine ⟨k,R,hRP,hR,hsize.trans (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)),?_,?_,?_,hband⟩
  · intro z r hr hr1
    exact (hRball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKJ (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  · apply le_trans _ hlo
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hh : 2*K ≤ D^2 := by
      have hd : 2 ≤ D := by linarith only [hD]
      have hh := mul_le_mul_of_nonneg_right hd hD0
      nlinarith only [hh,hKD]
    nlinarith only [mul_le_mul_of_nonneg_right hh hδs.le]
  · have hp' : 1+(K*(J:ℝ))*planarPotentialConstant s t ≤ 2*D^3 := by
      calc
        _ ≤ 1+D^2*D := by gcongr
        _ ≤ _ := by nlinarith only [hD3]
    calc
      (2:ℝ)^k ≤ 2*(D/(δ^s)^2)*(K*(J:ℝ))*(80*δ)^s*(1+(K*(J:ℝ))*planarPotentialConstant s t) := hup
      _ = 2*(D/(δ^s)^2)*(K*(J:ℝ))*((80:ℝ)^s*δ^s)*(1+(K*(J:ℝ))*planarPotentialConstant s t) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hδ.le]
      _ ≤ 2*(D/(δ^s)^2)*D^2*(80*δ^s)*(2*D^3) := by gcongr
      _ = 320*D^6/δ^s := by field_simp; ring
      _ ≤ D^9/δ^s := by
        apply div_le_div_of_nonneg_right _ hδs.le
        calc
          _ ≤ D^3*D^6 := mul_le_mul_of_nonneg_right h320 (pow_nonneg hD0 _)
          _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GeneralRegularSetAlternative
section
namespace OAI
namespace Falconer
open scoped Classical
theorem general_regular_coarse_cover_alternative {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ (((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 ∧
          (((P.biUnion V).image (coarsePlanarRound ρ)).card:ℝ) ≤ K/(ρ^s)^2) := by
  obtain ⟨θ,N1,hθ,_,hN1,hmain⟩ := regular_coarse_cover_alternative hκ hκ1
  obtain ⟨ε,N2,hε,hε1,hN2,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let δ := 1/(2:ℝ)^(2*n)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  obtain ⟨_,hD80,hHD,_,_,hdepth,hDE⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδ : δ = Δ^2 := by
    dsimp [δ,Δ]
    rw [show 2*n = n*2 by omega,pow_mul,div_pow,one_pow]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδs : δ^s = (Δ^s)^2 := by
    rw [hδ,← Real.rpow_natCast_mul hΔ.le 2 s]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*s = s*2 by ring]
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hΔ.le s 2
  have hδs2 : (δ^s)^2 = (Δ^s)^4 := by rw [hδs]; ring
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hD1 : 1 ≤ D := by change 1 ≤ K^2; exact one_le_pow₀ hK1
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have powE (a : ℕ) (ha : a ≤ 40) : D^a ≤ E := (pow_le_pow_right₀ hD1 ha).trans hDE
  have hKE : K ≤ E := hKD.trans (by simpa only [pow_one] using powE 1 (by norm_num))
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  have hlog : (Nat.log 2 (P.biUnion V).card+1:ℕ) ≤ D := by
    have hh := (small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall.1).2.1
    have hd : 10*((n:ℝ)+2) ≤ D := by
      change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
    exact (Nat.cast_le.mpr hh).trans (by push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [hd,this])
  have hunion : ((P.biUnion V).card:ℝ) ≤ D/(δ^s)^2 := by
    rw [hδs2]
    exact hsmall.1.trans (div_le_div_of_nonneg_right hKD (pow_nonneg (Real.rpow_nonneg hΔ.le _) _))
  have hPballδ : NormalizedFiniteBallBound δ t K P := by rw [hδ]; exact hPball
  have hVδ (p : Space 2) (hp : p ∈ P) : (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
      NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l := by
    rw [hδ]
    exact ⟨(hV p hp).1,(hV p hp).2.1,(hV p hp).2.2.2.1,
      fun l hl => ((hV p hp).2.2.2.2 l hl).2⟩
  obtain ⟨k,R,hRP,hR,_,hRball,hlo,hup,hband⟩ := uniform_packet_bounds (2*n) hκ hs0 hsone hge
    hK1 hKD hD80 hHD P V hP hPchart hPballδ hVδ hunion hlog
  have hRU : R.biUnion V ⊆ P.biUnion V := Finset.biUnion_subset_biUnion_of_subset_left V hRP
  have mono_ball {d u A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d u A F) : NormalizedFiniteBallBound d u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hRball' : NormalizedFiniteBallBound (Δ^2) t E R := by
    rw [← hδ]
    exact mono_ball hδ0.le (powE 2 (by norm_num)) hRball
  refine hmain n ((le_max_left _ _).trans hn) s t hs hs1 hgap ht R hR
    (fun p hp => hPsmall p (hRP hp)) (finiteSeparatedAt_subset hRP hPsep) hRball' ?_ V ?_ ?_
  · calc
      _ ≤ ((P.image (coarsePlanarRound ρ)).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRP))
      _ ≤ K/Δ^t := hpoint
      _ ≤ _ := div_le_div_of_nonneg_right hKE (Real.rpow_nonneg hΔ.le _)
  · intro p hp
    have htube := hV p (hRP hp)
    refine ⟨htube.1,htube.2.2.1,mono_ball (sq_nonneg Δ) hKE htube.2.2.2.1,?_,?_,htube.2.2.2.2⟩
    · have hc := (hband p hp).1
      have hl : 1/(E*δ^s) ≤ (2:ℝ)^k := by
        apply le_trans _ hlo
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right (powE 2 (by norm_num)) (Real.rpow_nonneg hδ0.le _))
      rw [hδs] at hl
      exact hl.trans hc
    · have hu : 2*(2:ℝ)^k ≤ E/δ^s := by
        calc
          _ ≤ 2*(D^9/δ^s) := mul_le_mul_of_nonneg_left hup (by norm_num)
          _ ≤ D^10/δ^s := by
            rw [← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hδ0.le _)
            calc
              _ ≤ D*D^9 := mul_le_mul_of_nonneg_right (by linarith only [hD80]) (pow_nonneg hD0 _)
              _ = _ := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (powE 10 (by norm_num)) (Real.rpow_nonneg hδ0.le _)
      rw [hδs] at hu
      exact (hband p hp).2.trans hu
  · constructor
    · exact (Nat.cast_le.mpr (Finset.card_le_card hRU)).trans
        (hsmall.1.trans (div_le_div_of_nonneg_right hKE (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRU))).trans
        (hsmall.2.trans (div_le_div_of_nonneg_right hKE (sq_nonneg _)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CommonTubePacking
section
namespace OAI
namespace Falconer
open scoped Classical
theorem common_tube_packing_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (T : Finset (Space 2)) (x y : Space 2) (hx0 : |x 0| ≤ 1)
    (hchart : InBoundedLineChart T) (hsep : FiniteSeparatedAt δ T)
    (hinc : ∀ l ∈ T, TubeIncident δ x l) :
    ((T.filter (fun l => TubeIncident δ y l)).card:ℝ) ≤
      (25921:ℝ)*(1/truncatedPlanarDistance δ x y)^2 := by
  let r := truncatedPlanarDistance δ x y
  obtain ⟨hr,hr1⟩ := truncatedPlanarDistance_bounds hδ hδ1 x y
  change 0 < r at hr
  change r ≤ 1 at hr1
  let S := T.filter fun l => TubeIncident δ y l
  by_cases hsmall : 16*δ ≤ r
  · have hrδ : δ < r := by linarith only [hδ,hsmall]
    have hxy : r ≤ dist x y := by
      have hh : δ < min 1 (dist x y) := (lt_max_iff.mp hrδ).resolve_left (lt_irrefl _)
      exact (max_eq_right hh.le).trans_le (min_le_right _ _)
    by_cases hS : S.Nonempty
    · obtain ⟨m,hm⟩ := hS
      have hmT := (Finset.mem_filter.mp hm).1
      have hmy := (Finset.mem_filter.mp hm).2
      have hball : ∀ l ∈ S, dist l m ≤ 80*δ/r := by
        intro l hl
        obtain ⟨hlT,hly⟩ := Finset.mem_filter.mp hl
        exact two_point_tube_parameters_close hδ.le hr hr1 hsmall hx0
          (hchart l hlT).1 (hchart m hmT).1 (hinc l hlT) hly (hinc m hmT) hmy hxy
      have hb := separated_ball_card S m hδ (by positivity : 0 ≤ 80*δ/r)
        (finiteSeparatedAt_subset (Finset.filter_subset _ _) hsep) hball
      have he : 2*(80*δ/r)/δ+1 = (160+r)/r := by field_simp; ring
      rw [he] at hb
      calc
        _ ≤ ((160+r)/r)^2 := hb
        _ ≤ (161/r)^2 := by gcongr; linarith only [hr1]
        _ = _ := by change (161/r)^2 = 25921*(1/r)^2; ring
    · change (S.card:ℝ) ≤ _
      rw [show S = ∅ from Finset.not_nonempty_iff_eq_empty.mp hS]
      simp only [Finset.card_empty,Nat.cast_zero]
      positivity
  · have hball : ∀ l ∈ T, dist l 0 ≤ 2 := by
      intro l hl
      have hh := planar_dist_le_coordinate_sum l 0
      simp only [PiLp.zero_apply,sub_zero] at hh
      linarith only [hh,(hchart l hl).1,(hchart l hl).2]
    have hb := separated_ball_card T 0 hδ (by norm_num : (0:ℝ) ≤ 2) hsep hball
    have hratio : 4/δ+1 ≤ 80/r := by
      apply (le_div_iff₀ hr).2
      have hrδ : r ≤ 16*δ := (lt_of_not_ge hsmall).le
      have hrd : r/δ ≤ 16 := (div_le_iff₀ hδ).2 hrδ
      calc
        (4/δ+1)*r = 4*(r/δ)+r := by ring
        _ ≤ 4*16+1 := by gcongr
        _ ≤ 80 := by norm_num
    calc
      _ ≤ (T.card:ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ (4/δ+1)^2 := by norm_num only [show (2:ℝ)*2 = 4 by norm_num] at hb; exact hb
      _ ≤ (80/r)^2 := by gcongr
      _ ≤ (161/r)^2 := by gcongr; norm_num
      _ = _ := by change (161/r)^2 = 25921*(1/r)^2; ring
theorem intersect_tube_packing_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (T U : Finset (Space 2)) (x y : Space 2) (hx0 : |x 0| ≤ 1)
    (hchart : InBoundedLineChart T) (hsep : FiniteSeparatedAt δ T)
    (hx : ∀ l ∈ T, TubeIncident δ x l) (hy : ∀ l ∈ U, TubeIncident δ y l) :
    ((T ∩ U).card:ℝ) ≤ (25921:ℝ)*(1/truncatedPlanarDistance δ x y)^2 := by
  have hsub : T ∩ U ⊆ T.filter (fun l => TubeIncident δ y l) := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hl).1,hy l (Finset.mem_inter.mp hl).2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (common_tube_packing_bound hδ hδ1 T x y hx0 hchart hsep hx)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InterpolatedTubeKernel
section
namespace OAI
namespace Falconer
open scoped Classical
theorem interpolate_two_power_bounds {z A B r s u θ : ℝ}
    (hz : 0 ≤ z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hθ : 0 < θ) (hθ1 : θ < 1) (he : s*θ+2*(1-θ) = u)
    (hfirst : z ≤ A*r^s) (hsecond : z ≤ B*r^2) :
    z ≤ A^θ*B^(1-θ)*r^u := by
  by_cases hz0 : z = 0
  · rw [hz0]
    positivity
  have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  calc
    z = z^θ*z^(1-θ) := by rw [← Real.rpow_add hzpos]; norm_num
    _ ≤ (A*r^s)^θ*(B*r^2)^(1-θ) := by
      exact mul_le_mul (Real.rpow_le_rpow hz hfirst hθ.le)
        (Real.rpow_le_rpow hz hsecond (by linarith only [hθ1]))
        (Real.rpow_nonneg hz _) (by positivity)
    _ = A^θ*B^(1-θ)*r^u := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg hr.le _),
        Real.mul_rpow hB (sq_nonneg r),← Real.rpow_mul hr.le,
        ← Real.rpow_natCast_mul hr.le 2 (1-θ)]
      norm_num only [Nat.cast_ofNat]
      rw [show A^θ*r^(s*θ)*(B^(1-θ)*r^(2*(1-θ))) =
        (A^θ*B^(1-θ))*(r^(s*θ)*r^(2*(1-θ))) by ring,
        ← Real.rpow_add hr,he]
theorem intersect_tube_interpolated_bound {δ s u θ K M : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hθ : 0 < θ) (hθ1 : θ < 1) (he : s*θ+2*(1-θ) = u)
    (T U : Finset (Space 2)) (x y : Space 2) (hx0 : |x 0| ≤ 1)
    (hchart : InBoundedLineChart T) (hsep : FiniteSeparatedAt δ T)
    (hball : NormalizedFiniteBallBound δ s K T) (hM : (T.card:ℝ) ≤ M)
    (hx : ∀ l ∈ T, TubeIncident δ x l) (hy : ∀ l ∈ U, TubeIncident δ y l) :
    ((T ∩ U).card:ℝ) ≤
      (K*(80*δ)^s*M)^θ*(25921:ℝ)^(1-θ)*(1/truncatedPlanarDistance δ x y)^u := by
  have hr := (truncatedPlanarDistance_bounds hδ hδ1 x y).1
  have hm0 : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  have hfirst : ((T ∩ U).card:ℝ) ≤
      (K*(80*δ)^s*M)*(1/truncatedPlanarDistance δ x y)^s := by
    have hh := intersect_tube_kernel_bound hδ hδ1 hs hK T U x y hx0 hchart hx hy hball
    rw [show 80*δ/truncatedPlanarDistance δ x y =
      (80*δ)*(1/truncatedPlanarDistance δ x y) by ring,
      Real.mul_rpow (by positivity : 0 ≤ 80*δ) (by positivity)] at hh
    calc
      _ ≤ _ := hh
      _ = (K*(80*δ)^s*(T.card:ℝ))*(1/truncatedPlanarDistance δ x y)^s := by ring
      _ ≤ _ := by gcongr
  exact interpolate_two_power_bounds (Nat.cast_nonneg _) (by positivity)
    (by norm_num) (by positivity) hθ hθ1 he hfirst
    (intersect_tube_packing_bound hδ hδ1 T U x y hx0 hchart hsep hx hy)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.InterpolatedIncidence
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem pencil_interpolated_second_moment (N : ℕ) {s t u θ K M : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hut : u < t) (hK : 1 ≤ K) (hM0 : 0 ≤ M)
    (hθ : 0 < θ) (hθ1 : θ < 1) (he : s*θ+2*(1-θ) = u)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ((T x).card:ℝ) ≤ M ∧ ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    (∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card:ℝ)) ≤
      ((K*(80*(1/(2:ℝ)^N))^s*M)^θ*(25921:ℝ)^(1-θ))*
        (1+K*planarPotentialConstant u t)*(P.card:ℝ)^2 := by
  let δ := 1/(2:ℝ)^N
  let A := (K*(80*δ)^s*M)^θ*(25921:ℝ)^(1-θ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrow (x : Space 2) (hx : x ∈ P) :
      (∑ y ∈ P, ((T x ∩ T y).card:ℝ)) ≤ A*(1+K*planarPotentialConstant u t)*(P.card:ℝ) := by
    have hpot := finite_dyadic_truncated_potential_real P x N hK hu hut hPball
    calc
      _ ≤ ∑ y ∈ P, A*(1+(1/max (dist x y) δ)^u) := by
        apply Finset.sum_le_sum
        intro y hy
        exact (intersect_tube_interpolated_bound hδ hδ1 hs hK hθ hθ1 he (T x) (T y)
          x y (hPchart x hx).1 (hT x hx).1 (hT x hx).2.1 (hT x hx).2.2.1
          (hT x hx).2.2.2.1 (hT x hx).2.2.2.2 (hT y hy).2.2.2.2).trans
          (mul_le_mul_of_nonneg_left (truncatedPlanarDistance_inverse_power_le hδ hδ1 x y) hA)
      _ = A*((P.card:ℝ)+∑ y ∈ P, (1/max (dist x y) δ)^u) := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [← Finset.mul_sum]
        ring
      _ ≤ A*((P.card:ℝ)+K*planarPotentialConstant u t*(P.card:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpot) hA
      _ = _ := by ring
  calc
    _ ≤ ∑ _x ∈ P, A*(1+K*planarPotentialConstant u t)*(P.card:ℝ) := Finset.sum_le_sum hrow
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; dsimp [A]; ring
theorem planar_interpolated_incidence (N : ℕ) {s t u θ K m M : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hut : u < t) (hK : 1 ≤ K) (hm : 0 ≤ m)
    (hθ : 0 < θ) (hθ1 : θ < 1) (he : s*θ+2*(1-θ) = u)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m^2 ≤ ((P.biUnion T).card:ℝ)*
      (((K*(80*(1/(2:ℝ)^N))^s*M)^θ*(25921:ℝ)^(1-θ))*
        (1+K*planarPotentialConstant u t)) := by
  let B := ((K*(80*(1/(2:ℝ)^N))^s*M)^θ*(25921:ℝ)^(1-θ))*
    (1+K*planarPotentialConstant u t)
  have hI : m*(P.card:ℝ) ≤ ∑ x ∈ P, ((T x).card:ℝ) := by
    calc
      _ = ∑ _x ∈ P, m := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun x hx => (hT x hx).1
  have hM0 : 0 ≤ M := by
    obtain ⟨p,hp⟩ := hP
    exact (Nat.cast_nonneg _).trans (hT p hp).2.1
  have hE := pencil_interpolated_second_moment N hs hu hut hK hM0 hθ hθ1 he P T hPchart hPball
    (fun x hx => ⟨(hT x hx).2.2.1,(hT x hx).2.2.2.1,(hT x hx).2.2.2.2.1,
      (hT x hx).2.1,(hT x hx).2.2.2.2.2⟩)
  have hh : (m*(P.card:ℝ))^2 ≤ ((P.biUnion T).card:ℝ)*(B*(P.card:ℝ)^2) := by
    calc
      _ ≤ (∑ x ∈ P, ((T x).card:ℝ))^2 :=
        (sq_le_sq₀ (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).2 hI
      _ ≤ ((P.biUnion T).card:ℝ)*(∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card:ℝ)) :=
        tube_union_second_moment P T
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hPc)).1
  exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TwoScaleRatio
section
namespace OAI
namespace Falconer
theorem two_scale_ratio_bound {x a C F β : ℝ}
    (hx : 0 < x) (ha : 0 ≤ a) (hC : 0 ≤ C) (hF : 1 ≤ F)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hcoarse : x^2 ≤ C*a*x^(1-β)) (hlocal : a ≤ F*x) :
    a^β ≤ C*F^2 := by
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  have hfac : 0 < x*x^(1-β) := mul_pos hx (Real.rpow_pos_of_pos hx _)
  have hxeq : x^β*(x*x^(1-β)) = x^2 := by
    rw [mul_left_comm,← Real.rpow_add hx]
    norm_num
    ring
  have hxp : x^β ≤ C*F := by
    apply (mul_le_mul_iff_left₀ hfac).1
    calc
      x^β*(x*x^(1-β)) = x^2 := hxeq
      _ ≤ C*a*x^(1-β) := hcoarse
      _ ≤ C*(F*x)*x^(1-β) := by gcongr
      _ = (C*F)*(x*x^(1-β)) := by ring
  have hFp : F^β ≤ F := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hF hβ1
  calc
    a^β ≤ (F*x)^β := Real.rpow_le_rpow ha hlocal hβ.le
    _ = F^β*x^β := Real.mul_rpow hF0 hx.le
    _ ≤ F*(C*F) := mul_le_mul hFp hxp (Real.rpow_nonneg hx.le _) hF0
    _ = C*F^2 := by ring
theorem normalize_interpolated_incidence {ρ s m B K L A H β : ℝ}
    (hρ : 0 < ρ) (hB : 0 < B) (hm : 0 < m) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hraw : (m/B)^2 ≤ A*
      (((K*(80*ρ)^s*(L*m))^(1-β)*(25921:ℝ)^β)*H)) :
    (m*ρ^s)^2 ≤
      (B^2*(L*K*80^s)^(1-β)*(25921:ℝ)^β*H)*(A*(ρ^s)^2)*(m*ρ^s)^(1-β) := by
  have hr : 0 < ρ^s := Real.rpow_pos_of_pos hρ _
  have hbase : K*(80*ρ)^s*(L*m) = (L*K*80^s)*(m*ρ^s) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hρ.le]
    ring
  rw [hbase,Real.mul_rpow (by positivity : 0 ≤ L*K*80^s) (mul_pos hm hr).le] at hraw
  have hh := mul_le_mul_of_nonneg_right hraw (sq_nonneg (B*ρ^s))
  exact (le_of_eq (by field_simp [hB.ne'])).trans (hh.trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularScaleCoefficients
section
namespace OAI
namespace Falconer
theorem regular_local_coefficient_bound {D Δ s p : ℝ}
    (hD : 80 ≤ D) (hΔ : 0 < Δ) (_hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 0 ≤ p) (hpD : p ≤ D) :
    ((D*3^s)*(80*Δ)^s*(D/(Δ^s)^2))*(1+(D*3^s)*p) ≤ D^8/Δ^s := by
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have h3 : (3:ℝ)^s ≤ D := by
    apply le_trans _ (show (3:ℝ) ≤ D by linarith only [hD])
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
  have h80 : (80:ℝ)^s ≤ D := by
    apply le_trans _ hD
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
  have hpterm : 1+(D*3^s)*p ≤ D^4 := by
    calc
      _ ≤ 1+(D*D)*D := by gcongr
      _ = 1+D^3 := by ring
      _ ≤ D^4 := by
        have hh : 2 ≤ D := by linarith only [hD]
        have hpow := one_le_pow₀ hD1 (n := 3)
        nlinarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hD0 3),hpow]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hΔ.le]
  calc
    _ ≤ ((D*D)*(D*Δ^s)*(D/(Δ^s)^2))*D^4 := by gcongr
    _ = _ := by field_simp
theorem regular_coarse_coefficient_bound {D s p β : ℝ}
    (hD : 80 ≤ D) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 0 ≤ p) (hpD : p ≤ D) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    D^2*(D^2*80^s)^(1-β)*(25921:ℝ)^β*(1+D*p) ≤ D^11 := by
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have h80 : (80:ℝ)^s ≤ D := by
    apply le_trans _ hD
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
  have hbase : 1 ≤ D^2*80^s := by
    have hpow : 1 ≤ (80:ℝ)^s := Real.one_le_rpow (by norm_num) hs
    nlinarith only [one_le_pow₀ hD1 (n := 2),hpow]
  have hfirst : (D^2*80^s)^(1-β) ≤ D^3 := by
    calc
      _ ≤ D^2*80^s := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (y := 1-β) (z := 1) hbase (by linarith only [hβ])
      _ ≤ D^2*D := mul_le_mul_of_nonneg_left h80 (sq_nonneg D)
      _ = _ := by ring
  have hsecond : (25921:ℝ)^β ≤ D^3 := by
    calc
      (25921:ℝ)^β ≤ (25921:ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 25921) hβ1
      _ ≤ 80^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hD 3
  have hlast : 1+D*p ≤ D^3 := by
    have hpow := one_le_pow₀ hD1 (n := 2)
    have hh : 2 ≤ D := by linarith only [hD]
    have hp2 : D*p ≤ D^2 := by nlinarith only [mul_le_mul_of_nonneg_left hpD hD0]
    nlinarith only [hp2,hpow,mul_le_mul_of_nonneg_right hh (sq_nonneg D)]
  calc
    _ ≤ D^2*D^3*D^3*D^3 := by gcongr
    _ = _ := by ring
theorem regular_local_ratio_bound {D Δ ρ s p A U m : ℝ}
    (hD : 80 ≤ D) (hΔ : 0 < Δ) (hρ : 0 < ρ) (hρΔ : ρ ≤ Δ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p) (hpD : p ≤ D)
    (hU : 0 ≤ U) (hm : 0 ≤ m) (hsmall : U ≤ D/(Δ^s)^4)
    (hproduct : (1/(D*(Δ^s)^2))^2*A ≤ 26*U*(D*m)*
      (((D*3^s)*(80*Δ)^s*(D/(Δ^s)^2))*(1+(D*3^s)*p))) :
    A*(ρ^s)^2 ≤ D^13*(m*ρ^s) := by
  have hD0 : 0 < D := by linarith only [hD]
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hρs : 0 < ρ^s := Real.rpow_pos_of_pos hρ _
  have hscale : ρ^s ≤ Δ^s := Real.rpow_le_rpow hρ.le hρΔ hs
  have hcoeff := regular_local_coefficient_bound hD hΔ hs hs1 hp hpD
  have hraw : (1/(D*(Δ^s)^2))^2*A ≤ D^11*m/(Δ^s)^5 := by
    calc
      _ ≤ _ := hproduct
      _ ≤ D*U*(D*m)*(D^8/Δ^s) := by gcongr; linarith only [hD]
      _ ≤ D*(D/(Δ^s)^4)*(D*m)*(D^8/Δ^s) := by gcongr
      _ = _ := by field_simp
  have hh := mul_le_mul_of_nonneg_right hraw (sq_nonneg (D*(Δ^s)^2))
  have hA : A ≤ D^13*m/Δ^s := by
    exact (le_of_eq (by field_simp [hD0.ne', hΔs.ne'])).trans (hh.trans_eq (by field_simp [hD0.ne', hΔs.ne']))
  calc
    A*(ρ^s)^2 ≤ (D^13*m/Δ^s)*(ρ^s)^2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    _ = (D^13*m*ρ^s)*(ρ^s/Δ^s) := by ring
    _ ≤ (D^13*m*ρ^s)*1 := mul_le_mul_of_nonneg_left
      ((div_le_one hΔs).2 hscale) (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularRefinementBound
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_refinement_coarse_bound (N k : ℕ) {s t u β D m : ℝ}
    (hN : 3 ≤ N) (hD : 80 ≤ D) (hm : 0 < m)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hst : s < t) (hu : 0 ≤ u) (hut : u < t)
    (hβ : 0 < β) (hβ1 : β < 1) (huEq : u = s*(1-β)+2*β)
    (hp : planarPotentialConstant s t ≤ D) (hpu : planarPotentialConstant u t ≤ D)
    (C P U₀ : Finset (Space 2)) (T V G : Space 2 → Finset (Space 2))
    (c : Space 2) (hc : c ∈ C) (hP : P.Nonempty)
    (hCchart : InBoundedLineChart C)
    (hCball : NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) t D C)
    (hT : ∀ x ∈ C, m/D ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ D*m ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^(N+3)) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) s D (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^(N+3)) x l)
    (hcell : ∀ p ∈ P, |p 0-c 0| ≤ (1/(2:ℝ)^N)/4 ∧ |p 1-c 1| ≤ (1/(2:ℝ)^N)/4)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t D
      (P.image (localPacketPoint (1/(2:ℝ)^N) (c 0) (c 1))))
    (hV : ∀ p ∈ P, 1/(D*((1/(2:ℝ)^N)^s)^2) ≤ ((V p).card:ℝ) ∧
      ((V p).card:ℝ) ≤ D/((1/(2:ℝ)^N)^s)^2 ∧
      NormalizedFiniteBallBound ((1/(2:ℝ)^N)^2) s D (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident ((1/(2:ℝ)^N)^2) p l)
    (hcover : ∀ p ∈ P, ∀ l ∈ V p, ∃ a ∈ T c, l ∈ G a)
    (hband : ∀ a ∈ C.biUnion T, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1))
    (htotal : (∑ a ∈ C.biUnion T, ((G a).card:ℝ)) ≤ 13*(U₀.card:ℝ))
    (hsmall : (U₀.card:ℝ) ≤ D/((1/(2:ℝ)^N)^s)^4) :
    (((C.biUnion T).card:ℝ)*((1/(2:ℝ)^(N+3))^s)^2)^β ≤ D^37 := by
  let Δ := 1/(2:ℝ)^N
  let ρ := 1/(2:ℝ)^(N+3)
  let A : ℝ := (C.biUnion T).card
  let a := A*(ρ^s)^2
  let x := m*ρ^s
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hρΔ : ρ ≤ Δ := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpot := planarPotentialConstant_pos hst
  have hpotu := planarPotentialConstant_pos hut
  have hbandR : ∀ b ∈ C.biUnion T, (2:ℝ)^k ≤ ((G b).card:ℝ) ∧
      ((G b).card:ℝ) ≤ 2*(2:ℝ)^k := by
    intro b hb
    constructor
    · exact_mod_cast (hband b hb).1
    · have hh : ((G b).card:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast (hband b hb).2
      simpa only [pow_succ,mul_comm] using hh.le
  have hlocal := local_cell_packet_scale_combination N hN hs hst hD1
    (by positivity : 0 ≤ 1/(D*(Δ^s)^2)) (mul_pos hD0 hm).le
    (by positivity : 0 ≤ (2:ℝ)^k) (hCchart c hc).1 P (C.biUnion T) (T c) U₀ V G hP
    hcell hPball hV (Finset.subset_biUnion_of_mem T hc) (hT c hc).2.1 hcover hbandR htotal
  have hlocal' : a ≤ D^13*x := by
    exact regular_local_ratio_bound hD hΔ hρ hρΔ hs hs1 hpot.le hp
      (Nat.cast_nonneg _) hm.le hsmall (by
        convert hlocal using 1
        simp only [Δ]
        ring)
  have hθ : 0 < 1-β := sub_pos.mpr hβ1
  have hθ1 : 1-β < 1 := by linarith only [hβ]
  have he : s*(1-β)+2*(1-(1-β)) = u := by rw [huEq]; ring
  have hcoarse := planar_interpolated_incidence (N+3) hs hu hut hD1
    (div_pos hm hD0).le hθ hθ1 he C T ⟨c,hc⟩ hCchart hCball hT
  rw [show 1-(1-β) = β by ring] at hcoarse
  have hnorm := normalize_interpolated_incidence hρ hD0 hm hD0.le hD0.le hcoarse
  have hcoef := regular_coarse_coefficient_bound hD hs hs1 hpotu.le hpu hβ.le hβ1.le
  have hcoarse' : x^2 ≤ D^11*a*x^(1-β) := by
    have heq : D*D*80^s = D^2*80^s := by ring
    rw [heq] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity))
      (by positivity))
  have hh := two_scale_ratio_bound (by positivity) (by positivity)
    (pow_nonneg hD0.le 11) (one_le_pow₀ hD1 (n := 13)) hβ hβ1.le hcoarse' hlocal'
  calc
    a^β ≤ D^11*(D^13)^2 := hh
    _ = D^37 := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularCellConfiguration
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_cell_configuration (n : ℕ) {s t K : ℝ}
    (hn : 3 ≤ n) (hs : 0 ≤ s) (ht : 0 ≤ t) (ht1 : t ≤ 2) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : ∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8)
    (hPball : NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) t K P)
    (hV : ∀ p ∈ P, (V p).Nonempty ∧
      NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident ((1/(2:ℝ)^n)^2) p l)
    (hpoint : ((P.image (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤
      K/(1/(2:ℝ)^n)^t) :
    let Δ := 1/(2:ℝ)^n
    let ρ := 1/(2:ℝ)^(n+3)
    let q := coarsePlanarRound ρ
    let S := fun c => P.filter fun p => q p = c
    let Jp := Nat.log 2 P.card+1
    let Jv := Nat.log 2 (∑ p ∈ P, (V p).card)+1
    ∃ k : ℕ, ∃ C ⊆ P.image q, C.Nonempty ∧
      (∀ c ∈ C, |c 0| ≤ 1/4 ∧ |c 1| ≤ 1/4) ∧ FiniteSeparatedAt ρ C ∧
      NormalizedFiniteBallBound ρ t (8*K*(Jp:ℝ)) C ∧
      (P.card:ℝ) ≤ (Jp:ℝ)*(∑ c ∈ C, ((S c).card:ℝ)) ∧
      (∀ c ∈ C, (S c).Nonempty ∧ 2^k ≤ (S c).card ∧ (S c).card < 2^(k+1) ∧
        (∀ p ∈ S c, |p 0-c 0| ≤ Δ/4 ∧ |p 1-c 1| ≤ Δ/4) ∧
        NormalizedFiniteBallBound Δ t (2*K*(Jp:ℝ)*K)
          ((S c).image (localPacketPoint Δ (c 0) (c 1)))) ∧
      ∃ T : Space 2 → Finset (Space 2),
        (∀ c ∈ C, (T c).Nonempty ∧ InBoundedLineChart (T c) ∧ FiniteSeparatedAt ρ (T c) ∧
          NormalizedFiniteBallBound ρ s (2*(K*7^s)*(Jv:ℝ)) (T c) ∧
          ∀ a ∈ T c, TubeIncident ρ c a ∧
            ((∑ p ∈ S c, (V p).card):ℝ) ≤ 2*(Jv:ℝ)*((T c).card:ℝ)*
              (coarsePencilWeight (S c) V (fun l => roundedIncidentLine ρ c (l 0)) a:ℝ)) ∧
        ((C.biUnion T).card:ℝ) ≤ 13*(((P.biUnion V).image q).card:ℝ) ∧
        let G := fineCoarsePacket ρ C (fun c => (S c).biUnion V)
        (∀ a ∈ C.biUnion T, (G a).Nonempty ∧ (G a).card ≤ (P.biUnion V).card) ∧
        (∑ a ∈ C.biUnion T, ((G a).card:ℝ)) ≤ 13*((P.biUnion V).card:ℝ) ∧
        (∀ c ∈ C, ∀ p ∈ S c, ∀ l ∈ V p, l ∈ G (roundedIncidentLine ρ c (l 0))) := by
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let q := coarsePlanarRound ρ
  let S := fun c => P.filter fun p => q p = c
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hscale : ρ = Δ/8 := by dsimp [ρ,Δ]; rw [pow_add]; norm_num; ring
  have hΔ8 : Δ ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
    norm_num at hh
    exact hh
  have hδρ : Δ^2 ≤ ρ := by rw [hscale]; nlinarith only [hΔ8,hΔ]
  have hρΔ : ρ ≤ Δ := by rw [hscale]; linarith only [hΔ]
  have hρ8 : ρ ≤ 1/8 := hρΔ.trans hΔ8
  have hnear : ∀ p ∈ P, dist p (q p) ≤ ρ := fun p _ => coarsePlanarRound_near hρ p
  have hqchart : ∀ c ∈ P.image q, |c 0| ≤ 1/4 ∧ |c 1| ≤ 1/4 := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    have bound (i : Fin 2) (hi : |p i| ≤ 1/8) : |q p i| ≤ 1/4 := by
      have hd : |q p i-p i| ≤ ρ := (show |q p i-p i| ≤ dist (q p) p by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le (q p) p i).trans
          (by simpa only [dist_comm] using hnear p hp)
      calc
        _ ≤ |q p i-p i|+|p i| := by simpa using abs_add_le (q p i-p i) (p i)
        _ ≤ 1/4 := by linarith only [hd,hi,hρ8]
    exact ⟨bound 0 (hPchart p hp).1,bound 1 (hPchart p hp).2⟩
  obtain ⟨k,C,hCP,hC,hCb,hmass,hcells⟩ := heavy_regular_packet_cells hΔ
    (hΔ8.trans (by norm_num)) hρ hδρ hρΔ ht ht1 hK (zero_le_one.trans hK)
    P hP q hnear hPball hpoint
  have hCchart := fun c hc => hqchart c (hCP hc)
  obtain ⟨T,hT⟩ := coarse_cell_pencils (sq_nonneg Δ) hρ (hρ8.trans (by norm_num)) hδρ
    hs hK P C V q hCP hnear hCchart hV
  obtain ⟨hGne,hGsub,hGmem,hGsum,hTsum⟩ := original_coarse_packets (sq_nonneg Δ)
    hρ hδρ P C V T q hnear (fun c hc => (hCchart c hc).1.trans (by norm_num))
    (fun p hp l hl => ⟨((hV p hp).2.2 l hl).1.trans (by norm_num),(hV p hp).2.2 l hl |>.2⟩)
    (fun c hc => (hT c hc).1)
  refine ⟨k,C,hCP,hC,hCchart,finiteSeparatedAt_subset hCP (coarsePlanarRound_separated hρ P),
    hCb,hmass,?_,T,?_,hTsum,?_,hGsum,?_⟩
  · intro c hc
    obtain ⟨_,hne,hlo,hup,_,hball⟩ := hcells c hc
    refine ⟨hne,hlo,hup,?_,hball⟩
    intro p hp
    have hd := hnear p (Finset.mem_filter.mp hp).1
    have hpc : q p = c := (Finset.mem_filter.mp hp).2
    rw [hpc] at hd
    have h0 : |p 0-c 0| ≤ dist p c := by simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 0
    have h1 : |p 1-c 1| ≤ dist p c := by simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 1
    rw [hscale] at hd
    constructor <;> linarith only [h0,h1,hd,hΔ]
  · intro c hc
    obtain ⟨_,hne,hchart,hsep,hreg,hweight,_⟩ := hT c hc
    exact ⟨hne,hchart,hsep,hreg,hweight⟩
  · exact fun a ha => ⟨hGne a ha,Finset.card_le_card (hGsub a)⟩
  · exact fun c hc p hp l hl => hGmem c hc p (Finset.mem_filter.mp hp).1
      (Finset.mem_filter.mp hp).2 l hl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.CellRefinementMass
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem cell_refinement_mass {J L F w : ℝ}
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (_hF : 0 ≤ F) (hw : 0 ≤ w)
    (P C R : Finset (Space 2)) (q : Space 2 → Space 2)
    (A : Space 2 → Finset (Space 2)) (hRC : R ⊆ C)
    (hmass : (P.card:ℝ) ≤ J*∑ c ∈ C, ((P.filter fun p => q p = c).card:ℝ))
    (hband : ∀ c ∈ C, w ≤ ((P.filter fun p => q p = c).card:ℝ) ∧
      ((P.filter fun p => q p = c).card:ℝ) ≤ 2*w)
    (hcount : (C.card:ℝ) ≤ L*(R.card:ℝ))
    (hA : ∀ c ∈ R, A c ⊆ P.filter (fun p => q p = c) ∧
      ((P.filter fun p => q p = c).card:ℝ) ≤ F*((A c).card:ℝ)) :
    R.biUnion A ⊆ P ∧ (P.card:ℝ) ≤ (2*J*L*F)*((R.biUnion A).card:ℝ) := by
  have hsub : R.biUnion A ⊆ P := by
    intro p hp
    obtain ⟨c,hc,hp⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp ((hA c hc).1 hp)).1
  have hd : (R : Set (Space 2)).PairwiseDisjoint A := by
    intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro p hpc hpd
    have hqc := (Finset.mem_filter.mp ((hA c hc).1 hpc)).2
    have hqd := (Finset.mem_filter.mp ((hA d hd).1 hpd)).2
    exact hcd (hqc.symm.trans hqd)
  have hcard : ((R.biUnion A).card:ℝ) = ∑ c ∈ R, ((A c).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion hd
  have hlocal : w*(R.card:ℝ) ≤ F*((R.biUnion A).card:ℝ) := by
    calc
      _ = ∑ _c ∈ R, w := by simp; ring
      _ ≤ ∑ c ∈ R, F*((A c).card:ℝ) := Finset.sum_le_sum fun c hc =>
        ((hband c (hRC hc)).1.trans (hA c hc).2)
      _ = _ := by rw [← Finset.mul_sum,hcard]
  refine ⟨hsub,?_⟩
  calc
    (P.card:ℝ) ≤ J*∑ c ∈ C, ((P.filter fun p => q p = c).card:ℝ) := hmass
    _ ≤ J*∑ _c ∈ C, 2*w := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun c hc => (hband c hc).2) hJ
    _ = 2*J*w*(C.card:ℝ) := by simp; ring
    _ ≤ 2*J*w*(L*(R.card:ℝ)) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (2*J*L)*(w*(R.card:ℝ)) := by ring
    _ ≤ (2*J*L)*(F*((R.biUnion A).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hlocal (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RetainedRegularCells
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem retained_regular_cells {δ Δ s t K m M H B b J L w : ℝ}
    (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) (hK : 1 ≤ K) (hm : 0 < m) (hM : 0 < M)
    (hH : 0 < H) (hB : 0 < B) (hb : 0 < b) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (P C R : Finset (Space 2)) (q : Space 2 → Space 2)
    (T U : Space 2 → Finset (Space 2)) (ql X : Space 2 → Space 2 → Space 2)
    (hR : R.Nonempty) (hRC : R ⊆ C)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hmass : (P.card:ℝ) ≤ J*∑ c ∈ C, ((P.filter fun p => q p = c).card:ℝ))
    (hband : ∀ c ∈ C, w ≤ ((P.filter fun p => q p = c).card:ℝ) ∧
      ((P.filter fun p => q p = c).card:ℝ) ≤ 2*w)
    (hcount : (C.card:ℝ) ≤ L*(R.card:ℝ))
    (hcell : ∀ c ∈ R, (P.filter fun p => q p = c).Nonempty ∧
      Function.Injective (X c) ∧
      NormalizedFiniteBallBound Δ t K ((P.filter fun p => q p = c).image (X c)))
    (hT : ∀ p ∈ P, m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound δ s K (T p))
    (hU : ∀ c ∈ R, b ≤ ((U c).card:ℝ) ∧
      ∀ a ∈ U c, (∑ p ∈ P.filter (fun p => q p = c), ((T p).card:ℝ)) ≤
        H*B*(coarsePencilWeight (P.filter (fun p => q p = c)) T (ql c) a:ℝ)) :
    let E := H*B/b
    let F := 2*E*M/m
    let V := fun p => (T p).filter fun l => ql (q p) l ∈ U (q p)
    ∃ A : Space 2 → Finset (Space 2),
      (∀ c ∈ R, A c ⊆ P.filter (fun p => q p = c) ∧ (A c).Nonempty ∧
        ((P.filter fun p => q p = c).card:ℝ) ≤ F*((A c).card:ℝ) ∧
        NormalizedFiniteBallBound Δ t (K*F) ((A c).image (X c)) ∧
        ∀ p ∈ A c, V p ⊆ T p ∧ m/(2*E) ≤ ((V p).card:ℝ) ∧
          ((V p).card:ℝ) ≤ M ∧ NormalizedFiniteBallBound δ s (K*F) (V p) ∧
          ∀ l ∈ V p, ql c l ∈ U c) ∧
      R.biUnion A ⊆ P ∧ (R.biUnion A).Nonempty ∧
      (P.card:ℝ) ≤ (2*J*L*F)*((R.biUnion A).card:ℝ) ∧
      NormalizedFiniteBallBound δ t (K*(2*J*L*F)) (R.biUnion A) := by
  let S := fun c => P.filter fun p => q p = c
  let E := H*B/b
  let F := 2*E*M/m
  let V := fun p => (T p).filter fun l => ql (q p) l ∈ U (q p)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hF : 0 ≤ F := by dsimp [F,E]; positivity
  have hzero (c : Space 2) : NormalizedFiniteBallBound δ 0 K (S c) := by
    intro z r _ _
    simp only [Real.rpow_zero,mul_one]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)
  have hchoice (c : Space 2) (hc : c ∈ R) := retain_coarse_incidences hδ hK0 hm hM hH hB hb
    (S c) (U c) T (ql c) (hcell c hc).1 (hU c hc).1 (hzero c)
    (fun p hp => hT p (Finset.mem_filter.mp hp).1) (hU c hc).2
  let A := fun c => if hc : c ∈ R then Classical.choose (hchoice c hc) else ∅
  have hdata (c : Space 2) (hc : c ∈ R) :
      A c ⊆ S c ∧ (A c).Nonempty ∧ ((S c).card:ℝ) ≤ F*((A c).card:ℝ) ∧
      NormalizedFiniteBallBound Δ t (K*F) ((A c).image (X c)) ∧
      ∀ p ∈ A c, V p ⊆ T p ∧ m/(2*E) ≤ ((V p).card:ℝ) ∧
        ((V p).card:ℝ) ≤ M ∧ NormalizedFiniteBallBound δ s (K*F) (V p) ∧
        ∀ l ∈ V p, ql c l ∈ U c := by
    have hh := Classical.choose_spec (hchoice c hc)
    have he : A c = Classical.choose (hchoice c hc) := dif_pos hc
    rw [← he] at hh
    obtain ⟨hAS,hA,hsize,_,hfine⟩ := hh
    refine ⟨hAS,hA,hsize,?_,?_⟩
    · have hi := (hcell c hc).2.1
      have himage : (((S c).image (X c)).card:ℝ) ≤ F*(((A c).image (X c)).card:ℝ) := by
        simpa only [Finset.card_image_of_injective _ hi] using hsize
      exact normalized_finite_ball_bound_subset hΔ hK0 (Finset.image_subset_image hAS)
        himage (hcell c hc).2.2
    · intro p hp
      have hpc : q p = c := (Finset.mem_filter.mp (hAS hp)).2
      have hv : V p = (T p).filter (fun l => ql c l ∈ U c) := by dsimp [V]; rw [hpc]
      rw [hv]
      obtain ⟨hsub,hlo,hup,hreg⟩ := hfine p hp
      exact ⟨hsub,hlo,hup,hreg,fun l hl => (Finset.mem_filter.mp hl).2⟩
  obtain ⟨hsub,hmass'⟩ := cell_refinement_mass hJ hL hF hw P C R q A hRC hmass hband hcount
    (fun c hc => ⟨(hdata c hc).1,(hdata c hc).2.2.1⟩)
  have hne : (R.biUnion A).Nonempty := by
    obtain ⟨c,hc⟩ := hR
    obtain ⟨p,hp⟩ := (hdata c hc).2.1
    exact ⟨p,Finset.mem_biUnion.mpr ⟨c,hc,hp⟩⟩
  exact ⟨A,hdata,hsub,hne,hmass',normalized_finite_ball_bound_subset hδ hK0 hsub hmass' hPball⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RetainedCoarseCover
section
namespace OAI
namespace Falconer
open scoped Classical
theorem rounded_candidates_reverse {δ : ℝ} (hδ : 0 < δ)
    (l a : Space 2) (L : ℕ) (ha : a ∈ roundedStripCandidates δ (l 0) (l 1) L) :
    coarsePlanarRound δ l ∈ roundedStripCandidates δ (a 0) (a 1) L := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  have hjb := Finset.mem_Icc.mp hj
  apply Finset.mem_image.mpr
  refine ⟨round (l 1/δ),?_,?_⟩
  · simp only [gridLine_snd,mul_div_cancel_left₀ _ hδ.ne',round_intCast]
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · simp only [gridLine_fst,mul_div_cancel_left₀ _ hδ.ne',round_intCast]
    rfl
theorem retained_coarse_cover_card {δ : ℝ} (hδ : 0 < δ)
    (C : Finset (Space 2)) (T D : Space 2 → Finset (Space 2))
    (hc : ∀ c ∈ C, |c 0| ≤ 1)
    (hres : ∀ c ∈ C, ∀ l ∈ T c, |c 1-l 0*c 0-l 1| ≤ 4*δ)
    (hretain : ∀ c ∈ C, ∀ l ∈ T c, roundedIncidentLine δ c (l 0) ∈ D c) :
    (((C.biUnion T).image (coarsePlanarRound δ)).card:ℝ) ≤
      13*((C.biUnion D).card:ℝ) := by
  have hsub : (C.biUnion T).image (coarsePlanarRound δ) ⊆
      (C.biUnion D).biUnion (fun a => roundedStripCandidates δ (a 0) (a 1) 6) := by
    intro b hb
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,hcC,hl⟩ := Finset.mem_biUnion.mp hl
    refine Finset.mem_biUnion.mpr ⟨roundedIncidentLine δ c (l 0),
      Finset.mem_biUnion.mpr ⟨c,hcC,hretain c hcC l hl⟩,?_⟩
    exact rounded_candidates_reverse hδ l _ 6
      (roundedIncidentLine_mem_candidates hδ c (hc c hcC) (hres c hcC l hl) 6 (by norm_num))
  calc
    _ ≤ ∑ a ∈ C.biUnion D, ((roundedStripCandidates δ (a 0) (a 1) 6).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ C.biUnion D, (13:ℝ) := Finset.sum_le_sum fun a _ => by
      exact_mod_cast roundedStripCandidates_card_le δ (a 0) (a 1) 6
    _ = _ := by simp; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularRefinementData
section
namespace OAI
namespace Falconer
open scoped BigOperators
structure RegularRefinementData (n : ℕ) (s t D : ℝ)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) where
  cells : Finset (Space 2)
  pencils : Space 2 → Finset (Space 2)
  points : Space 2 → Finset (Space 2)
  fine : Space 2 → Finset (Space 2)
  packets : Space 2 → Finset (Space 2)
  width : ℝ
  level : ℕ
  width_pos : 0 < width
  cells_nonempty : cells.Nonempty
  cells_chart : InBoundedLineChart cells
  cells_regular : NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) t D cells
  pencil_data : ∀ c ∈ cells, width/D ≤ ((pencils c).card:ℝ) ∧
    ((pencils c).card:ℝ) ≤ D*width ∧ InBoundedLineChart (pencils c) ∧
    FiniteSeparatedAt (1/(2:ℝ)^(n+3)) (pencils c) ∧
    NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) s D (pencils c) ∧
    ∀ l ∈ pencils c, TubeIncident (1/(2:ℝ)^(n+3)) c l
  point_data : ∀ c ∈ cells, points c ⊆ P.filter (fun p => coarsePlanarRound (1/(2:ℝ)^(n+3)) p = c) ∧
    (points c).Nonempty ∧
    (∀ p ∈ points c, |p 0-c 0| ≤ (1/(2:ℝ)^n)/4 ∧ |p 1-c 1| ≤ (1/(2:ℝ)^n)/4) ∧
    NormalizedFiniteBallBound (1/(2:ℝ)^n) t D
      ((points c).image (localPacketPoint (1/(2:ℝ)^n) (c 0) (c 1)))
  point_mass : (P.card:ℝ) ≤ D*((cells.biUnion points).card:ℝ)
  fine_data : ∀ c ∈ cells, ∀ p ∈ points c, fine p ⊆ V p ∧
    1/(D*((1/(2:ℝ)^n)^s)^2) ≤ ((fine p).card:ℝ) ∧
    ((fine p).card:ℝ) ≤ D/((1/(2:ℝ)^n)^s)^2 ∧
    NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) s D (fine p)
  packet_cover : ∀ c ∈ cells, ∀ p ∈ points c, ∀ l ∈ fine p, ∃ a ∈ pencils c, l ∈ packets a
  packet_sum : (∑ a ∈ cells.biUnion pencils, ((packets a).card:ℝ)) ≤ 13*((P.biUnion V).card:ℝ)
  packet_band : ∀ a ∈ cells.biUnion pencils, 2^level ≤ (packets a).card ∧ (packets a).card < 2^(level+1)
  coarse_cover : ((((cells.biUnion points).biUnion fine).image
    (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤ 13*((cells.biUnion pencils).card:ℝ)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularRefinementContradiction
section
namespace OAI
namespace Falconer
open scoped Classical
theorem regular_refinement_contradiction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N₀ : ℕ, 0 < ε ∧ 0 < N₀ ∧
      ∀ n : ℕ, N₀ ≤ n+2 → 3 ≤ n →
      let Δ := 1/(2:ℝ)^n
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t u β D : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
        0 ≤ u → u < t → 0 < β → β < 1 → u = s*(1-β)+2*β →
        80 ≤ D → D^2 ≤ E → D^40 < E^β →
        planarPotentialConstant s t ≤ D → planarPotentialConstant u t ≤ D →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t D P →
        ((P.image (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤ D/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, InBoundedLineChart (V p) ∧ FiniteSeparatedAt (Δ^2) (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        RegularRefinementData n s t D P V → ¬ ((P.biUnion V).card:ℝ) ≤ D/(Δ^s)^4 := by
  obtain ⟨ε,N₀,hε,_,hN₀,hmain⟩ := general_regular_coarse_cover_alternative hκ (hκ1.trans (by norm_num))
  refine ⟨ε,N₀,hε,hN₀,?_⟩
  intro n hn hn3
  dsimp only
  intro s t u β D hs hs1 hgap ht hu hut hβ hβ1 huEq hD hDE hpower hp hpu
    P hP hPsmall hPsep hPball hPcover V hV F hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Q := F.cells.biUnion F.points
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hDle : D ≤ E := (by nlinarith only [hD1] : D ≤ D^2).trans hDE
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have hQP : Q ⊆ P := by
    intro p hp
    obtain ⟨c,hc,hp⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp ((F.point_data c hc).1 hp)).1
  have hQ : Q.Nonempty := by
    obtain ⟨c,hc⟩ := F.cells_nonempty
    obtain ⟨p,hp⟩ := (F.point_data c hc).2.1
    exact ⟨p,Finset.mem_biUnion.mpr ⟨c,hc,hp⟩⟩
  have mono {d v A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {S : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d v A S) : NormalizedFiniteBallBound d v B S := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hQball : NormalizedFiniteBallBound (Δ^2) t E Q := by
    have hb := normalized_finite_ball_bound_subset (sq_nonneg Δ) hD0.le hQP F.point_mass hPball
    exact mono (sq_nonneg Δ) (by simpa only [pow_two] using hDE) hb
  have hQunion : Q.biUnion F.fine ⊆ P.biUnion V := by
    intro l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨c,hc,hpc⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨p,hQP hp,(F.fine_data c hc p hpc).1 hl⟩
  have hAupper : ¬ ((F.cells.biUnion F.pencils).card:ℝ) ≤ E/(13*(ρ^s)^2) := by
    intro hA
    apply hmain n hn s t hs hs1 hgap ht Q hQ (fun p hp => hPsmall p (hQP hp))
      (finiteSeparatedAt_subset hQP hPsep) hQball
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hQP))).trans
        (hPcover.trans (div_le_div_of_nonneg_right hDle (Real.rpow_nonneg hΔ.le _)))
    · intro p hp
      obtain ⟨c,hc,hpc⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hsub,hlo,_,hb⟩ := F.fine_data c hc p hpc
      have hpos : 0 < ((F.fine p).card:ℝ) := (by positivity : 0 < 1/(D*(Δ^s)^2)).trans_le hlo
      exact ⟨Finset.card_pos.mp (Nat.cast_pos.mp hpos),
        fun l hl => (hV p (hQP hp)).1 l (hsub hl),
        finiteSeparatedAt_subset hsub (hV p (hQP hp)).2.1,
        mono (sq_nonneg Δ) hDle hb,
        fun l hl => (hV p (hQP hp)).2.2 l (hsub hl)⟩
    · constructor
      · exact (Nat.cast_le.mpr (Finset.card_le_card hQunion)).trans
          (hsmall.trans (div_le_div_of_nonneg_right hDle (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
      · apply F.coarse_cover.trans
        have hh := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 13)
        change 13*((F.cells.biUnion F.pencils).card:ℝ) ≤ E/(ρ^s)^2
        exact hh.trans_eq (by field_simp)
  have ha : E/13 ≤ ((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2 := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 13*(ρ^s)^2)).1 (lt_of_not_ge hAupper)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 13)).2
    nlinarith only [hh]
  obtain ⟨c,hc⟩ := F.cells_nonempty
  have hbounded := regular_refinement_coarse_bound n F.level hn3 hD F.width_pos hs0 hsone hst
    hu hut hβ hβ1 huEq hp hpu F.cells (F.points c) (P.biUnion V) F.pencils F.fine F.packets c hc
    (F.point_data c hc).2.1 F.cells_chart F.cells_regular F.pencil_data
    (F.point_data c hc).2.2.1 (F.point_data c hc).2.2.2
    (fun p hp => ⟨(F.fine_data c hc p hp).2.1,(F.fine_data c hc p hp).2.2.1,
      (F.fine_data c hc p hp).2.2.2,
      fun l hl => (hV p (Finset.mem_filter.mp ((F.point_data c hc).1 hp)).1).2.2 l
        ((F.fine_data c hc p hp).1 hl)⟩)
    (F.packet_cover c hc) F.packet_band F.packet_sum hsmall
  have hEp : E^β ≤ 13^β*D^37 := by
    have hEE : E ≤ 13*(((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2) :=
      by
        exact (le_of_eq (by ring)).trans (((div_le_iff₀ (by norm_num : (0:ℝ) < 13)).1 ha).trans_eq (by ring))
    calc
      E^β ≤ (13*(((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2))^β :=
        Real.rpow_le_rpow (Real.exp_pos _).le hEE hβ.le
      _ = 13^β*(((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2)^β :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbounded (by positivity)
  have h13 : (13:ℝ)^β ≤ D := by
    apply le_trans _ (show (13:ℝ) ≤ D by linarith only [hD])
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 13) hβ1.le
  have hh : E^β ≤ D^40 := calc
    E^β ≤ 13^β*D^37 := hEp
    _ ≤ D*D^37 := mul_le_mul_of_nonneg_right h13 (pow_nonneg hD0.le _)
    _ = D^38 := by ring
    _ ≤ D^40 := pow_le_pow_right₀ hD1 (by norm_num)
  exact (not_lt_of_ge hh) hpower
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.BuildRegularRefinement
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
private theorem ball_constant_mono {δ s A B : ℝ} {P : Finset (Space 2)}
    (hδ : 0 ≤ δ) (hAB : A ≤ B) (h : NormalizedFiniteBallBound δ s A P) :
    NormalizedFiniteBallBound δ s B P := by
  intro z r hr hr1
  exact (h z r hr hr1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hδ.trans hr) _)) (Nat.cast_nonneg _))
theorem build_regular_refinement (n k : ℕ) {s t D : ℝ}
    (hn : 3 ≤ n) (hD : 80 ≤ D)
    (P C : Finset (Space 2)) (V T G : Space 2 → Finset (Space 2))
    (hC : C.Nonempty) (hCchart : InBoundedLineChart C)
    (hPball : NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) t (D^4) P)
    (hCb : NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) t (D^4) C)
    (hJp : (Nat.log 2 P.card+1:ℕ) ≤ D)
    (hJv : (Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ) ≤ D)
    (hJc : (Nat.log 2 (C.biUnion T).card+1:ℕ) ≤ D)
    (hJg : (Nat.log 2 (P.biUnion V).card+1:ℕ) ≤ D)
    (hmass : (P.card:ℝ) ≤ (Nat.log 2 P.card+1:ℕ)*
      ∑ c ∈ C, ((P.filter fun p => coarsePlanarRound (1/(2:ℝ)^(n+3)) p = c).card:ℝ))
    (hcell : ∀ c ∈ C,
      let S := P.filter fun p => coarsePlanarRound (1/(2:ℝ)^(n+3)) p = c
      S.Nonempty ∧ 2^k ≤ S.card ∧ S.card < 2^(k+1) ∧
      (∀ p ∈ S, |p 0-c 0| ≤ (1/(2:ℝ)^n)/4 ∧ |p 1-c 1| ≤ (1/(2:ℝ)^n)/4) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^n) t (D^4)
        (S.image (localPacketPoint (1/(2:ℝ)^n) (c 0) (c 1))))
    (hV : ∀ p ∈ P,
      1/(D*((1/(2:ℝ)^n)^s)^2) ≤ ((V p).card:ℝ) ∧
      ((V p).card:ℝ) ≤ D/((1/(2:ℝ)^n)^s)^2 ∧
      NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) s (D^4) (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident ((1/(2:ℝ)^n)^2) p l)
    (hT : ∀ c ∈ C, (T c).Nonempty ∧ InBoundedLineChart (T c) ∧
      FiniteSeparatedAt (1/(2:ℝ)^(n+3)) (T c) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) s (D^4) (T c) ∧
      ∀ a ∈ T c, TubeIncident (1/(2:ℝ)^(n+3)) c a ∧
        ((∑ p ∈ P.filter (fun p => coarsePlanarRound (1/(2:ℝ)^(n+3)) p = c), (V p).card):ℝ) ≤
          2*(Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ)*((T c).card:ℝ)*
            (coarsePencilWeight (P.filter (fun p => coarsePlanarRound (1/(2:ℝ)^(n+3)) p = c))
              V (fun l => roundedIncidentLine (1/(2:ℝ)^(n+3)) c (l 0)) a:ℝ))
    (hG : ∀ a ∈ C.biUnion T, (G a).Nonempty ∧ (G a).card ≤ (P.biUnion V).card)
    (hGsum : (∑ a ∈ C.biUnion T, ((G a).card:ℝ)) ≤ 13*((P.biUnion V).card:ℝ))
    (hGcap : ∀ c ∈ C, ∀ p ∈ P.filter (fun p => coarsePlanarRound (1/(2:ℝ)^(n+3)) p = c),
      ∀ l ∈ V p, l ∈ G (roundedIncidentLine (1/(2:ℝ)^(n+3)) c (l 0))) :
    Nonempty (RegularRefinementData n s t (D^40) P V) := by
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let q := coarsePlanarRound ρ
  let S := fun c => P.filter fun p => q p = c
  let Jp : ℝ := ((Nat.log 2 P.card+1:ℕ):ℝ)
  let Jv : ℝ := ((Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ):ℝ)
  let Jc : ℝ := ((Nat.log 2 (C.biUnion T).card+1:ℕ):ℝ)
  let Jg : ℝ := ((Nat.log 2 (P.biUnion V).card+1:ℕ):ℝ)
  let L := 4*Jc*Jg
  let mF := 1/(D*(Δ^s)^2)
  let MF := D/(Δ^s)^2
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hmF : 0 < mF := by dsimp [mF]; positivity
  have hMF : 0 < MF := by dsimp [MF]; positivity
  have hJp0 : 0 ≤ Jp := by dsimp [Jp]; positivity
  have hJv0 : 0 < Jv := by dsimp [Jv]; positivity
  have hJg0 : 0 < Jg := by dsimp [Jg]; positivity
  have hJc0 : 0 < Jc := by dsimp [Jc]; positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hJpR : Jp ≤ D := by
    simpa only [Jp,Nat.cast_add,Nat.cast_one] using hJp
  have hJvR : Jv ≤ D := by
    simpa only [Jv,Nat.cast_add,Nat.cast_one] using hJv
  have hJcR : Jc ≤ D := by
    simpa only [Jc,Nat.cast_add,Nat.cast_one] using hJc
  have hJgR : Jg ≤ D := by
    simpa only [Jg,Nat.cast_add,Nat.cast_one] using hJg
  have hL : L ≤ D^3 := by
    calc
      L ≤ 4*D*D := by dsimp [L]; gcongr
      _ ≤ D*D*D := by gcongr; linarith only [hD]
      _ = _ := by ring
  have pow40 (a : ℕ) (ha : a ≤ 40) : D^a ≤ D^40 := pow_le_pow_right₀ hD1 ha
  obtain ⟨m,hm,R,hRC,hR,hRsize,hRb,U,hU,hUT,hGsumR,j,hGband⟩ := comparable_frozen_pencils
    hρ (one_le_pow₀ hD1 (n := 4)) C T G hC hCb
    (fun c hc => ⟨(hT c hc).1,(hT c hc).2.1,(hT c hc).2.2.1,
      (hT c hc).2.2.2.1,fun l hl => ((hT c hc).2.2.2.2 l hl).1⟩) (P.biUnion V).card hG
  let E := (2*Jv)*(2*m)/(m/(2*Jg))
  let F := 2*E*MF/mF
  have hEeq : E = 8*Jv*Jg := by dsimp [E]; field_simp; ring
  have hE : E ≤ D^3 := by
    rw [hEeq]
    calc
      8*Jv*Jg ≤ 8*D*D := by gcongr
      _ ≤ D*D*D := by gcongr; linarith only [hD]
      _ = _ := by ring
  have hE0 : 0 < E := by rw [hEeq]; positivity
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hFeq : F = 2*E*D^2 := by dsimp [F,MF,mF]; field_simp
  have hF : F ≤ D^7 := by
    rw [hFeq]
    calc
      _ ≤ D*D^3*D^2 := by gcongr; linarith only [hD]
      _ = D^6 := by ring
      _ ≤ D^7 := pow_le_pow_right₀ hD1 (by norm_num)
  have hmassbound : 2*Jp*L*F ≤ D^40 := by
    calc
      _ ≤ D*D*D^3*D^7 := by gcongr; linarith only [hD]
      _ = D^12 := by ring
      _ ≤ _ := pow40 12 (by norm_num)
  have hregbound : D^4*F ≤ D^40 := by
    calc
      _ ≤ D^4*D^7 := mul_le_mul_of_nonneg_left hF (pow_nonneg hD0.le _)
      _ = D^11 := by ring
      _ ≤ _ := pow40 11 (by norm_num)
  have hcregbound : D^4*L ≤ D^40 := by
    calc
      _ ≤ D^4*D^3 := mul_le_mul_of_nonneg_left hL (pow_nonneg hD0.le _)
      _ = D^7 := by ring
      _ ≤ _ := pow40 7 (by norm_num)
  let W := fun p => (V p).filter fun l => roundedIncidentLine ρ (q p) (l 0) ∈ U (q p)
  obtain ⟨A,hA,hAP,hAne,hAsize,_⟩ := retained_regular_cells (sq_nonneg Δ) hΔ.le
    (one_le_pow₀ hD1 (n := 4)) hmF hMF (mul_pos (by norm_num : (0:ℝ) < 2) hJv0)
    (mul_pos (by norm_num : (0:ℝ) < 2) hm) (div_pos hm (mul_pos (by norm_num : (0:ℝ) < 2) hJg0)) hJp0 hL0
    (by positivity : 0 ≤ (2:ℝ)^k) P C R q V U
    (fun c l => roundedIncidentLine ρ c (l 0)) (fun c => localPacketPoint Δ (c 0) (c 1)) hR hRC
    hPball hmass (fun c hc => ⟨by
      have hh : 2^k ≤ (S c).card := (hcell c hc).2.1
      exact_mod_cast hh,by
      have hhN : (S c).card < 2^(k+1) := (hcell c hc).2.2.1
      have hh : ((S c).card:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast hhN
      simpa only [pow_succ,mul_comm] using hh.le⟩) hRsize
    (fun c hc => ⟨(hcell c (hRC hc)).1,localPacketPoint_injective hΔ _ _,(hcell c (hRC hc)).2.2.2.2⟩)
    (fun p hp => ⟨(hV p hp).1,(hV p hp).2.1,(hV p hp).2.2.1⟩) (fun c hc => by
      refine ⟨(hU c hc).2.2.2.2.1,?_⟩
      intro a ha
      have hh := ((hT c (hRC hc)).2.2.2.2 a ((hU c hc).2.2.1 ha)).2
      have hupper := (hU c hc).2.1
      have hweight0 : 0 ≤ (coarsePencilWeight (S c) V
        (fun l => roundedIncidentLine ρ c (l 0)) a:ℝ) := Nat.cast_nonneg _
      apply (show (∑ p ∈ S c, ((V p).card:ℝ)) ≤ _ by simpa only [Nat.cast_sum] using hh).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper (show 0 ≤ 2*Jv by positivity)) hweight0)
  have hRchart : InBoundedLineChart R := fun c hc => hCchart c (hRC hc)
  have hmin : ∀ c ∈ R, m/(D^40) ≤ ((U c).card:ℝ) := by
    intro c hc
    apply le_trans _ (hU c hc).2.2.2.2.1
    apply div_le_div_of_nonneg_left hm.le (by positivity)
    exact (show 2*Jg ≤ D^2 by nlinarith only [hJgR,hD]).trans (pow40 2 (by norm_num))
  have hfinemin : 1/(D^40*(Δ^s)^2) ≤ mF/(2*E) := by
    have hcoef : 2*D*E ≤ D^40 := by
      calc
        _ ≤ D*D*D^3 := by gcongr; linarith only [hD]
        _ = D^5 := by ring
        _ ≤ _ := pow40 5 (by norm_num)
    calc
      _ ≤ 1/((2*D*E)*(Δ^s)^2) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
      _ = _ := by dsimp [mF]; field_simp
  refine ⟨{
    cells := R
    pencils := U
    points := A
    fine := W
    packets := G
    width := m
    level := j
    width_pos := hm
    cells_nonempty := hR
    cells_chart := hRchart
    cells_regular := ball_constant_mono hρ.le hcregbound hRb
    pencil_data := ?_
    point_data := ?_
    point_mass := ?_
    fine_data := ?_
    packet_cover := ?_
    packet_sum := hGsumR.trans hGsum
    packet_band := hGband
    coarse_cover := ?_ }⟩
  · intro c hc
    obtain ⟨_,hmax,hsub,hne,hlo,hup,hchart,hsep,hball,hinc⟩ := hU c hc
    refine ⟨hmin c hc,hup.trans ?_,hchart,hsep,ball_constant_mono hρ.le hcregbound hball,hinc⟩
    exact mul_le_mul_of_nonneg_right (show 2 ≤ D^40 from
      (show (2:ℝ) ≤ D by linarith only [hD]).trans (by simpa using pow40 1 (by norm_num))) hm.le
  · intro c hc
    refine ⟨(hA c hc).1,(hA c hc).2.1,?_,ball_constant_mono hΔ.le hregbound (hA c hc).2.2.2.1⟩
    exact fun p hp => (hcell c (hRC hc)).2.2.2.1 p ((hA c hc).1 hp)
  · exact hAsize.trans (mul_le_mul_of_nonneg_right hmassbound (Nat.cast_nonneg _))
  · intro c hc p hp
    obtain ⟨hsub,hlo,hup,hball,_⟩ := (hA c hc).2.2.2.2 p hp
    refine ⟨hsub,hfinemin.trans hlo,hup.trans ?_,ball_constant_mono (sq_nonneg Δ) hregbound hball⟩
    exact div_le_div_of_nonneg_right (by simpa using pow40 1 (by norm_num)) (sq_nonneg _)
  · intro c hc p hp l hl
    have hd := (hA c hc).2.2.2.2 p hp
    refine ⟨roundedIncidentLine ρ c (l 0),hd.2.2.2.2 l hl,?_⟩
    exact hGcap c (hRC hc) p ((hA c hc).1 hp) l (hd.1 hl)
  · have hδρ : Δ^2 ≤ ρ := by
      have he : ρ = Δ/8 := by dsimp [ρ,Δ]; rw [pow_add]; norm_num; ring
      have hd : Δ ≤ 1/8 := by
        apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
        have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
        norm_num at hh
        exact hh
      rw [he]
      nlinarith only [hd,hΔ]
    have hres : ∀ c ∈ R, ∀ l ∈ (A c).biUnion W, |c 1-l 0*c 0-l 1| ≤ 4*ρ := by
      intro c hc l hl
      obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
      have hpc : q p = c := (Finset.mem_filter.mp ((hA c hc).1 hp)).2
      have hpP := (Finset.mem_filter.mp ((hA c hc).1 hp)).1
      have hVpl := (hA c hc).2.2.2.2 p hp |>.1 hl
      exact moved_point_residual (sq_nonneg Δ) hρ hδρ p c l
        (by simpa only [← hpc] using coarsePlanarRound_near hρ p)
        (((hV p hpP).2.2.2 l hVpl).1.trans (by norm_num)) ((hV p hpP).2.2.2 l hVpl).2
    have hc := retained_coarse_cover_card hρ R (fun c => (A c).biUnion W) U
      (fun c hc => (hRchart c hc).1) hres (fun c hc l hl => by
        obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
        exact (hA c hc).2.2.2.2 p hp |>.2.2.2.2 l hl)
    simpa only [Finset.biUnion_biUnion] using hc
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularRefinementPreparation
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_refinement_preparation (n : ℕ) {s t K D : ℝ}
    (hn : 3 ≤ n) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 2)
    (hK : 1 ≤ K) (hKD : K ≤ D) (hD : 80 ≤ D)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPsmall : ∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8)
    (hPball : NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) t K P)
    (hV : ∀ p ∈ P, 1/(D*((1/(2:ℝ)^n)^s)^2) ≤ ((V p).card:ℝ) ∧
      ((V p).card:ℝ) ≤ D/((1/(2:ℝ)^n)^s)^2 ∧
      NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident ((1/(2:ℝ)^n)^2) p l)
    (hJp : (Nat.log 2 P.card+1:ℕ) ≤ D)
    (hJv : (Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ) ≤ D)
    (hJall : (Nat.log 2 (13*(P.biUnion V).card)+1:ℕ) ≤ D)
    (hpoint : ((P.image (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤ K/(1/(2:ℝ)^n)^t) :
    Nonempty (RegularRefinementData n s t (D^40) P V) := by
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let q := coarsePlanarRound ρ
  let S := fun c => P.filter fun p => q p = c
  let Jp : ℝ := ((Nat.log 2 P.card+1:ℕ):ℝ)
  let Jv : ℝ := ((Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ):ℝ)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hJpR : Jp ≤ D := hJp
  have hJvR : Jv ≤ D := hJv
  have hK4 : K ≤ D^4 := hKD.trans (by simpa using pow_le_pow_right₀ hD1 (show 1 ≤ 4 by norm_num))
  have mono {δ v A B : ℝ} (hd : 0 ≤ δ) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound δ v A F) : NormalizedFiniteBallBound δ v B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hVne (p : Space 2) (hp : p ∈ P) : (V p).Nonempty := by
    have hh : 0 < ((V p).card:ℝ) := (by positivity : 0 < 1/(D*(Δ^s)^2)).trans_le (hV p hp).1
    exact Finset.card_pos.mp (Nat.cast_pos.mp hh)
  obtain ⟨k,C,_,hC,hCsmall,_,hCb,hmass,hcell,T,hT,hTU,hG,hGsum,hGcap⟩ :=
    regular_cell_configuration n hn hs ht ht1 hK P V hP hPsmall hPball
      (fun p hp => ⟨hVne p hp,(hV p hp).2.2.1,(hV p hp).2.2.2⟩) hpoint
  have hCp : 8*K*Jp ≤ D^4 := by
    calc
      _ ≤ 8*D*D := by gcongr
      _ ≤ D*D*D := by gcongr; linarith only [hD]
      _ = D^3 := by ring
      _ ≤ D^4 := pow_le_pow_right₀ hD1 (by norm_num)
  have hCl : 2*K*Jp*K ≤ D^4 := by
    calc
      _ ≤ 2*D*D*D := by gcongr
      _ ≤ D*D*D*D := by gcongr; linarith only [hD]
      _ = _ := by ring
  have h7 : (7:ℝ)^s ≤ 7 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
  have hCt : 2*(K*7^s)*Jv ≤ D^4 := by
    calc
      _ ≤ 2*(D*7)*D := by gcongr
      _ = 14*D*D := by ring
      _ ≤ D*D*D := by gcongr; linarith only [hD]
      _ = D^3 := by ring
      _ ≤ D^4 := pow_le_pow_right₀ hD1 (by norm_num)
  have hTcard : (C.biUnion T).card ≤ 13*(P.biUnion V).card := by
    have hh := hTU.trans (mul_le_mul_of_nonneg_left
      (show (((P.biUnion V).image q).card:ℝ) ≤ ((P.biUnion V).card:ℝ) by
        exact_mod_cast Finset.card_image_le) (by norm_num : (0:ℝ) ≤ 13))
    exact_mod_cast hh
  have hJc : (Nat.log 2 (C.biUnion T).card+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right hTcard) 1)).trans hJall
  have hJg : (Nat.log 2 (P.biUnion V).card+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right
      (show (P.biUnion V).card ≤ 13*(P.biUnion V).card by omega)) 1)).trans hJall
  apply build_regular_refinement n k hn hD P C V T
    (fineCoarsePacket ρ C (fun c => (S c).biUnion V)) hC
    (fun c hc => ⟨(hCsmall c hc).1.trans (by norm_num),(hCsmall c hc).2.trans (by norm_num)⟩)
    (mono (sq_nonneg Δ) hK4 hPball) (mono hρ.le hCp hCb) hJp hJv hJc hJg hmass
  · intro c hc
    exact ⟨(hcell c hc).1,(hcell c hc).2.1,(hcell c hc).2.2.1,(hcell c hc).2.2.2.1,
      mono hΔ.le hCl (hcell c hc).2.2.2.2⟩
  · intro p hp
    exact ⟨(hV p hp).1,(hV p hp).2.1,mono (sq_nonneg Δ) hK4 (hV p hp).2.2.1,(hV p hp).2.2.2⟩
  · intro c hc
    exact ⟨(hT c hc).1,(hT c hc).2.1,(hT c hc).2.2.1,
      mono hρ.le hCt (hT c hc).2.2.2.1,(hT c hc).2.2.2.2⟩
  · exact hG
  · exact hGsum
  · exact hGcap
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularFineGain
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, InBoundedLineChart (V p) ∧ FiniteSeparatedAt (Δ^2) (V p) ∧
          NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          1/(K*(Δ^s)^2) ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K/(Δ^s)^2 ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨η,N1,hη,hN1,hfalse⟩ := regular_refinement_contradiction hκ hκ1
  let β := κ/4
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β < 1 := by dsimp [β]; linarith only [hκ1]
  let θ := η*β/80
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨ε,N2,hε,hε1,_,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let B := D^40
  let E := Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2)
  let u := s*(1-β)+2*β
  obtain ⟨hn3,hD80,hHD,_,_,hdepth,hDB⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have hD1 : 1 ≤ D := by linarith only [hD80]
  have hDB' : D ≤ B := by simpa only [pow_one] using pow_le_pow_right₀ hD1 (show 1 ≤ 40 by norm_num)
  have hKB : K ≤ B := hKD.trans hDB'
  have hB80 : 80 ≤ B := hD80.trans hDB'
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have ht0 : 0 ≤ t := hs0.trans hst.le
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ 1-β by linarith only [hβ1])
    dsimp [u,β] at hh ⊢
    nlinarith only [hh,hκ,hκ1,sq_nonneg κ]
  have hgu : κ ≤ t-u := by
    have hh := mul_nonneg hs0 hβ.le
    dsimp [u,β] at hh ⊢
    nlinarith only [hgap,hκ,hh]
  have hut : u < t := by linarith only [hgu,hκ]
  have hp : planarPotentialConstant s t ≤ B :=
    (planarPotentialConstant_gap hκ hsone (by linarith only [hgap,hκ])).trans (hHD.trans hDB')
  have hpu : planarPotentialConstant u t ≤ B :=
    (planarPotentialConstant_gap hκ hu1 hgu).trans (hHD.trans hDB')
  have hN : 0 < ((n+2:ℕ):ℝ)*Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hB2 : B^2 ≤ E := by
    calc
      B^2 ≤ (Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2))^2 := pow_le_pow_left₀ (by positivity) hDB _
      _ = Real.exp (2*(θ*((n+2:ℕ):ℝ)*Real.log 2)) := (Real.exp_nat_mul _ 2).symm
      _ ≤ E := by
        apply Real.exp_le_exp.mpr
        have hh : 2*θ ≤ η := by dsimp [θ]; nlinarith only [hη,hβ1]
        nlinarith only [mul_le_mul_of_nonneg_right hh hN.le]
  have hB40 : B^40 < E^β := by
    calc
      B^40 ≤ (Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2))^40 := pow_le_pow_left₀ (by positivity) hDB _
      _ = Real.exp (40*(θ*((n+2:ℕ):ℝ)*Real.log 2)) := (Real.exp_nat_mul _ 40).symm
      _ < Real.exp ((η*((n+2:ℕ):ℝ)*Real.log 2)*β) := by
        apply Real.exp_lt_exp.mpr
        have hh : 40*θ < η*β := by dsimp [θ]; nlinarith only [mul_pos hη hβ]
        nlinarith only [mul_lt_mul_of_pos_right hh hN]
      _ = E^β := Real.exp_mul _ _
  have hdepth' : 10*((n:ℝ)+2) ≤ D := by
    change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  obtain ⟨hJp,_,hJv⟩ := small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall
  have hJpD : (Nat.log 2 P.card+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr hJp).trans (by push_cast; linarith only [hdepth',hn0])
  have hJvD : (Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr hJv).trans (by push_cast; linarith only [hdepth',hn0])
  have hUpow : 13*(P.biUnion V).card ≤ 2^(5*n+6) := by
    have hh := small_union_card_dyadic n hε1 hsone (P.biUnion V).card hsmall
    calc
      _ ≤ 13*2^(5*n+2) := Nat.mul_le_mul_left _ hh
      _ ≤ 16*2^(5*n+2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by rw [show 5*n+6 = (5*n+2)+4 by omega,pow_add]; norm_num; ring
  have hJall : (Nat.log 2 (13*(P.biUnion V).card)+1:ℕ) ≤ D := by
    have hh := packet_log_of_card_bound hUpow
    exact (Nat.cast_le.mpr hh).trans (by push_cast; linarith only [hdepth',hn0])
  obtain ⟨F⟩ := regular_refinement_preparation n hn3 hs0 hsone ht0 ht hK1 hKD hD80 P V hP hPsmall hPball
    (fun p hp => ⟨(div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right hKD (sq_nonneg _))).trans (hV p hp).2.2.2.1,
      (hV p hp).2.2.2.2.1.trans (div_le_div_of_nonneg_right hKD (sq_nonneg _)),
      (hV p hp).2.2.1,(hV p hp).2.2.2.2.2⟩) hJpD hJvD hJall hpoint
  have hPballB : NormalizedFiniteBallBound (Δ^2) t B P := by
    intro z r hr hr1
    exact (hPball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKB (Real.rpow_nonneg ((sq_nonneg Δ).trans hr) _))
      (Nat.cast_nonneg _))
  exact hfalse n ((le_max_left _ _).trans hn) hn3 s t u β B hs hs1 hgap ht
    hu0 hut hβ hβ1 rfl hB80 hB2 hB40 hp hpu P hP hPsmall hPsep hPballB
    (hpoint.trans (div_le_div_of_nonneg_right hKB (Real.rpow_nonneg hΔ.le _))) V
    (fun p hp => ⟨(hV p hp).1,(hV p hp).2.1,(hV p hp).2.2.2.2.2⟩) F
    (hsmall.trans (div_le_div_of_nonneg_right hKB (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GeneralRegularFineGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem general_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨θ,N1,hθ,_,hN1,hmain⟩ := regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,hN2,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let δ := 1/(2:ℝ)^(2*n)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  obtain ⟨_,hD80,hHD,_,_,hdepth,hDE⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδ : δ = Δ^2 := by
    dsimp [δ,Δ]
    rw [show 2*n = n*2 by omega,pow_mul,div_pow,one_pow]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδs : δ^s = (Δ^s)^2 := by
    rw [hδ,← Real.rpow_natCast_mul hΔ.le 2 s]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*s = s*2 by ring]
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hΔ.le s 2
  have hδs2 : (δ^s)^2 = (Δ^s)^4 := by rw [hδs]; ring
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hD1 : 1 ≤ D := by change 1 ≤ K^2; exact one_le_pow₀ hK1
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have powE (a : ℕ) (ha : a ≤ 40) : D^a ≤ E := (pow_le_pow_right₀ hD1 ha).trans hDE
  have hKE : K ≤ E := hKD.trans (by simpa only [pow_one] using powE 1 (by norm_num))
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  have hlog : (Nat.log 2 (P.biUnion V).card+1:ℕ) ≤ D := by
    have hh := (small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall).2.1
    have hd : 10*((n:ℝ)+2) ≤ D := by
      change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
    exact (Nat.cast_le.mpr hh).trans (by push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [hd,this])
  have hunion : ((P.biUnion V).card:ℝ) ≤ D/(δ^s)^2 := by
    rw [hδs2]
    exact hsmall.trans (div_le_div_of_nonneg_right hKD (pow_nonneg (Real.rpow_nonneg hΔ.le _) _))
  have hPballδ : NormalizedFiniteBallBound δ t K P := by rw [hδ]; exact hPball
  have hVδ (p : Space 2) (hp : p ∈ P) : (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
      NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l := by
    rw [hδ]
    exact ⟨(hV p hp).1,(hV p hp).2.1,(hV p hp).2.2.2.1,
      fun l hl => ((hV p hp).2.2.2.2 l hl).2⟩
  obtain ⟨k,R,hRP,hR,_,hRball,hlo,hup,hband⟩ := uniform_packet_bounds (2*n) hκ hs0 hsone hge
    hK1 hKD hD80 hHD P V hP hPchart hPballδ hVδ hunion hlog
  have hRU : R.biUnion V ⊆ P.biUnion V := Finset.biUnion_subset_biUnion_of_subset_left V hRP
  have mono_ball {d u A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d u A F) : NormalizedFiniteBallBound d u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hRball' : NormalizedFiniteBallBound (Δ^2) t E R := by
    rw [← hδ]
    exact mono_ball hδ0.le (powE 2 (by norm_num)) hRball
  refine hmain n ((le_max_left _ _).trans hn) s t hs hs1 hgap ht R hR
    (fun p hp => hPsmall p (hRP hp)) (finiteSeparatedAt_subset hRP hPsep) hRball' ?_ V ?_ ?_
  · calc
      _ ≤ ((P.image (coarsePlanarRound ρ)).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRP))
      _ ≤ K/Δ^t := hpoint
      _ ≤ _ := div_le_div_of_nonneg_right hKE (Real.rpow_nonneg hΔ.le _)
  · intro p hp
    have htube := hV p (hRP hp)
    refine ⟨htube.2.1,htube.2.2.1,mono_ball (sq_nonneg Δ) hKE htube.2.2.2.1,?_,?_,htube.2.2.2.2⟩
    · have hc := (hband p hp).1
      have hl : 1/(E*δ^s) ≤ (2:ℝ)^k := by
        apply le_trans _ hlo
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right (powE 2 (by norm_num)) (Real.rpow_nonneg hδ0.le _))
      rw [hδs] at hl
      exact hl.trans hc
    · have hu : 2*(2:ℝ)^k ≤ E/δ^s := by
        calc
          _ ≤ 2*(D^9/δ^s) := mul_le_mul_of_nonneg_left hup (by norm_num)
          _ ≤ D^10/δ^s := by
            rw [← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hδ0.le _)
            calc
              _ ≤ D*D^9 := mul_le_mul_of_nonneg_right (by linarith only [hD80]) (pow_nonneg hD0 _)
              _ = _ := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (powE 10 (by norm_num)) (Real.rpow_nonneg hδ0.le _)
      rw [hδs] at hu
      exact (hband p hp).2.trans hu
  · exact (Nat.cast_le.mpr (Finset.card_le_card hRU)).trans
      (hsmall.trans (div_le_div_of_nonneg_right hKE (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartGainBudget
section
namespace OAI
namespace Falconer
theorem chart_gain_budget {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      400*Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
        Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2) := by
  let ε := min (θ/2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_quadratic_loss (by positivity : 0 < θ/2)
    (by norm_num : (0:ℝ) ≤ 400)
  refine ⟨ε,N0,hε,min_le_right _ _,hN0,?_⟩
  intro n hn
  have hN : 0 ≤ ((n+2:ℕ):ℝ) := Nat.cast_nonneg _
  have hsq : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by linarith only [hN])
  have h400 : (400:ℝ) ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) :=
    (by nlinarith only [hsq] : (400:ℝ) ≤ 400*(((n+2:ℕ):ℝ)+1)^2).trans (hpoly (n+2) hn)
  have hexp : Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
      Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  calc
    _ ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2)*
        Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) :=
      mul_le_mul h400 hexp (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstep : ((n+2:ℕ):ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (by omega : n+2 ≤ n+3)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hθ.le) hlog
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.QuarterPencilGeometry
section
namespace OAI
namespace Falconer
open scoped Classical
theorem unlocalCellLine_four_dist (l m : Space 2) :
    dist (unlocalCellLine 4 0 0 l) (unlocalCellLine 4 0 0 m) ≤ 4*dist l m := by
  have h := EuclideanSpace.dist_sq_eq l m
  have h' := EuclideanSpace.dist_sq_eq (unlocalCellLine 4 0 0 l) (unlocalCellLine 4 0 0 m)
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs] at h h'
  change dist (unlocalCellLine 4 0 0 l) (unlocalCellLine 4 0 0 m)^2 =
    (l 0-m 0)^2+((4*l 1-l 0*0+0)-(4*m 1-m 0*0+0))^2 at h'
  nlinarith [sq_nonneg (l 0-m 0),dist_nonneg (x := l) (y := m),
    dist_nonneg (x := unlocalCellLine 4 0 0 l) (y := unlocalCellLine 4 0 0 m)]
theorem localCellLine_four_separated {δ : ℝ} (T : Finset (Space 2))
    (hT : FiniteSeparatedAt δ T) :
    FiniteSeparatedAt (δ/4) (T.image (localCellLine 4 0 0)) := by
  intro l hl m hm hlm
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
  have hsep := hT a ha b hb (fun he => hlm (congrArg (localCellLine 4 0 0) he))
  have hd := unlocalCellLine_four_dist (localCellLine 4 0 0 a) (localCellLine 4 0 0 b)
  rw [localCellLine_leftInverse (by norm_num) 0 0 a,
    localCellLine_leftInverse (by norm_num) 0 0 b] at hd
  linarith
theorem localCellLine_four_regular {δ s K : ℝ} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (T : Finset (Space 2))
    (hT : NormalizedFiniteBallBound δ s K T) :
    NormalizedFiniteBallBound (δ/4) s (K*4^s) (T.image (localCellLine 4 0 0)) := by
  intro z r hr _
  have hr0 : 0 < r := (by linarith : 0 < δ/4).trans_le hr
  let w := unlocalCellLine 4 0 0 z
  have hsub : (T.image (localCellLine 4 0 0)).filter (fun l => dist l z ≤ r) ⊆
      (T.filter (fun l => dist l w ≤ 4*r)).image (localCellLine 4 0 0) := by
    intro l hl
    obtain ⟨hl,hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,rfl⟩
    have hh := unlocalCellLine_four_dist (localCellLine 4 0 0 a) z
    rw [localCellLine_leftInverse (by norm_num) 0 0 a] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hlr (by norm_num))
  rw [Finset.card_image_of_injective _ (localCellLine_injective (by norm_num) 0 0)]
  calc
    _ ≤ ((T.filter (fun l => dist l w ≤ 4*r)).card:ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
    _ ≤ K*(4*r)^s*(T.card:ℝ) := normalized_ball_bound_all_radii hs hK hT w (4*r)
      (by linarith only [hr])
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le]; ring
theorem planarQuarter_eq_local (p : Space 2) : planarQuarter p = localPacketPoint 4 0 0 p := by
  ext i
  fin_cases i <;> simp [planarQuarter_apply,localPacketPoint]
theorem planarQuarter_incident {δ : ℝ} {p l : Space 2} (h : TubeIncident δ p l) :
    TubeIncident (δ/4) (planarQuarter p) (localCellLine 4 0 0 l) := by
  rw [planarQuarter_eq_local]
  exact localCellLine_incident (by norm_num) 0 0 p l h
theorem localCellLine_four_chart (T : Finset (Space 2)) (hT : InBoundedLineChart T) :
    InBoundedLineChart (T.image (localCellLine 4 0 0)) := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  constructor
  · exact (hT a ha).1
  · change |(a 0*0+a 1-0)/(4:ℝ)| ≤ 1
    rw [abs_div]
    norm_num only [mul_zero,zero_add,sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [(hT a ha).2]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.QuarterCoarseCover
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem planarQuarter_coarse_cover {ρ : ℝ} (hρ : 0 < ρ) (P : Finset (Space 2)) :
    (((P.image planarQuarter).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤
      25*((P.image (coarsePlanarRound ρ)).card:ℝ) := by
  let C := P.image (coarsePlanarRound ρ)
  let S := fun c => P.filter fun p => coarsePlanarRound ρ p = c
  let A := fun c => ((S c).image planarQuarter).image (coarsePlanarRound (ρ/2))
  have hρ' : 0 < ρ/2 := by positivity
  have hA (c : Space 2) (_hc : c ∈ C) : ((A c).card:ℝ) ≤ 25 := by
    have hwithin : ∀ z ∈ A c, dist z (planarQuarter c) ≤ 2*(ρ/2) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      have hpc := (Finset.mem_filter.mp hp).2
      have hd := coarsePlanarRound_near hρ p
      rw [hpc] at hd
      have hquarter : dist (planarQuarter p) (planarQuarter c) ≤ ρ/4 := by
        rw [planarQuarter_dist]
        exact div_le_div_of_nonneg_right hd (by norm_num)
      have hnear := coarsePlanarRound_near hρ' (planarQuarter p)
      rw [dist_comm] at hnear
      have htri := dist_triangle (coarsePlanarRound (ρ/2) (planarQuarter p))
        (planarQuarter p) (planarQuarter c)
      linarith
    have hh := separated_ball_card (A c) (planarQuarter c) hρ'
      (r := 2*(ρ/2)) (by positivity)
      (coarsePlanarRound_separated hρ' ((S c).image planarQuarter)) hwithin
    have he : (2*(2*(ρ/2))/(ρ/2)+1)^2 = (25:ℝ) := by field_simp; ring
    rwa [he] at hh
  have hcover : (P.image planarQuarter).image (coarsePlanarRound (ρ/2)) ⊆ C.biUnion A := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_biUnion.mpr ⟨coarsePlanarRound ρ p,Finset.mem_image_of_mem _ hp,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,rfl⟩))
  calc
    _ ≤ ((C.biUnion A).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ c ∈ C, ((A c).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, (25:ℝ) := Finset.sum_le_sum hA
    _ = _ := by simp; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.QuarterPencils
section
namespace OAI
namespace Falconer
open scoped Classical
noncomputable def quarterPencils (V : Space 2 → Finset (Space 2)) (z : Space 2) :
    Finset (Space 2) := (V ((4:ℝ) • z)).image (localCellLine 4 0 0)
theorem planarQuarter_left_inverse (p : Space 2) : (4:ℝ) • planarQuarter p = p := by
  rw [planarQuarter,smul_smul]
  norm_num
theorem quarterPencils_at (V : Space 2 → Finset (Space 2)) (p : Space 2) :
    quarterPencils V (planarQuarter p) = (V p).image (localCellLine 4 0 0) := by
  rw [quarterPencils,planarQuarter_left_inverse]
theorem quarterPencils_union (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    (P.image planarQuarter).biUnion (quarterPencils V) =
      (P.biUnion V).image (localCellLine 4 0 0) := by
  ext l
  constructor
  · intro hl
    obtain ⟨z,hz,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [quarterPencils_at] at hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,ha⟩)
  · intro hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_biUnion.mpr ⟨planarQuarter p,Finset.mem_image_of_mem _ hp,?_⟩
    rw [quarterPencils_at]
    exact Finset.mem_image_of_mem _ ha
theorem quarterPencils_union_card (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    ((P.image planarQuarter).biUnion (quarterPencils V)).card = (P.biUnion V).card := by
  rw [quarterPencils_union,Finset.card_image_of_injective _ (localCellLine_injective (by norm_num) 0 0)]
theorem quarterPencils_data {δ s K : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hV : ∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
      FiniteSeparatedAt δ (V p) ∧ NormalizedFiniteBallBound δ s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l) :
    ∀ z ∈ P.image planarQuarter,
      (quarterPencils V z).Nonempty ∧ InBoundedLineChart (quarterPencils V z) ∧
      FiniteSeparatedAt (δ/4) (quarterPencils V z) ∧
      NormalizedFiniteBallBound (δ/4) s (K*4^s) (quarterPencils V z) ∧
      ∀ l ∈ quarterPencils V z, |l 0| ≤ 1/2 ∧ TubeIncident (δ/4) z l := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  rw [quarterPencils_at]
  have hv := hV p hp
  refine ⟨hv.1.image _,localCellLine_four_chart _ hv.2.1,
    localCellLine_four_separated _ hv.2.2.1,
    localCellLine_four_regular hδ hs hK _ hv.2.2.2.1,?_⟩
  intro l hl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  exact ⟨(hv.2.2.2.2 a ha).1,planarQuarter_incident (hv.2.2.2.2 a ha).2⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.QuarterChartFineGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem quarter_chart_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/4 ∧ |p 1| ≤ 1/4) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨θ,N1,hθ,_,hN1,hgain⟩ := general_regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,_,hbudget⟩ := chart_gain_budget hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let Δ' := 1/(2:ℝ)^(n+1)
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E := Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ' : 0 < Δ' := by dsimp [Δ']; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hK : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hEK : 400*K ≤ E := hbudget n ((le_max_right _ _).trans hn)
  have hKE : K ≤ E := (by linarith only [hK] : K ≤ 400*K).trans hEK
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have ht0 : 0 ≤ t := by linarith only [hs0,hgap,hκ]
  have h4s : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hsone
  have h4t : (4:ℝ)^t ≤ 16 := by
    calc
      _ ≤ (4:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
      _ = 16 := by norm_num
  have hKs : K*4^s ≤ E := (mul_le_mul_of_nonneg_left h4s hK.le).trans
    ((by linarith only [hK] : K*4 ≤ 400*K).trans hEK)
  have hKt : K*4^t ≤ E := (mul_le_mul_of_nonneg_left h4t hK.le).trans
    ((by linarith only [hK] : K*16 ≤ 400*K).trans hEK)
  have h25 : 25*K ≤ E := (by linarith only [hK] : 25*K ≤ 400*K).trans hEK
  have hΔeq : Δ' = Δ/2 := by dsimp [Δ',Δ]; rw [pow_succ]; ring
  have hδeq : Δ^2/4 = Δ'^2 := by rw [hΔeq]; ring
  have hρeq : 1/(2:ℝ)^((n+1)+3) = ρ/2 := by
    dsimp [ρ]
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]
    ring
  have hΔle : Δ' ≤ Δ := by rw [hΔeq]; linarith only [hΔ]
  have mono {δ u A B : ℝ} (hd : 0 ≤ δ) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound δ u A F) : NormalizedFiniteBallBound δ u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hPball' : NormalizedFiniteBallBound (Δ'^2) t E (P.image planarQuarter) := by
    rw [← hδeq]
    exact mono (by positivity) hKt (planarQuarter_regular (by positivity) ht0 hK1 P hPball)
  have hPcover' : (((P.image planarQuarter).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤ E/Δ'^t := by
    calc
      _ ≤ 25*((P.image (coarsePlanarRound ρ)).card:ℝ) := planarQuarter_coarse_cover hρ P
      _ ≤ 25*(K/Δ^t) := mul_le_mul_of_nonneg_left hPcover (by norm_num)
      _ = (25*K)/Δ^t := by ring
      _ ≤ E/Δ'^t := by gcongr
  have hV' := quarterPencils_data (by positivity : 0 < Δ^2) hs0 hK1 P V hV
  refine hgain (n+1) (by omega) s t hs hs1 hgap ht (P.image planarQuarter) (hP.image _) ?_ ?_
    hPball' ?_ (quarterPencils V) ?_ ?_
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [planarQuarter_apply,planarQuarter_apply,abs_div,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
    constructor <;> linarith only [(hPsmall p hp).1,(hPsmall p hp).2]
  · rw [← hδeq]
    exact planarQuarter_separated P hPsep
  · rw [hρeq]
    exact hPcover'
  · intro z hz
    obtain ⟨hne,hch,hsep,hball,hinc⟩ := hV' z hz
    rw [hδeq] at hsep hball hinc
    exact ⟨hne,hch,hsep,mono (by positivity) hKs hball,hinc⟩
  · rw [quarterPencils_union_card]
    exact hsmall.trans (by gcongr)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.BoundedChartFineGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem bounded_chart_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        InBoundedLineChart P →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨θ,N1,hθ,_,hN1,hgain⟩ := quarter_chart_regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,_,hbudget⟩ := chart_gain_budget hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let Δ' := 1/(2:ℝ)^(n+1)
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E := Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ' : 0 < Δ' := by dsimp [Δ']; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hK : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hEK : 400*K ≤ E := hbudget n ((le_max_right _ _).trans hn)
  have hKE : K ≤ E := (by linarith only [hK] : K ≤ 400*K).trans hEK
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have ht0 : 0 ≤ t := by linarith only [hs0,hgap,hκ]
  have h4s : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hsone
  have h4t : (4:ℝ)^t ≤ 16 := by
    calc
      _ ≤ (4:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
      _ = 16 := by norm_num
  have hKs : K*4^s ≤ E := (mul_le_mul_of_nonneg_left h4s hK.le).trans
    ((by linarith only [hK] : K*4 ≤ 400*K).trans hEK)
  have hKt : K*4^t ≤ E := (mul_le_mul_of_nonneg_left h4t hK.le).trans
    ((by linarith only [hK] : K*16 ≤ 400*K).trans hEK)
  have h25 : 25*K ≤ E := (by linarith only [hK] : 25*K ≤ 400*K).trans hEK
  have hΔeq : Δ' = Δ/2 := by dsimp [Δ',Δ]; rw [pow_succ]; ring
  have hδeq : Δ^2/4 = Δ'^2 := by rw [hΔeq]; ring
  have hρeq : 1/(2:ℝ)^((n+1)+3) = ρ/2 := by
    dsimp [ρ]
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]
    ring
  have hΔle : Δ' ≤ Δ := by rw [hΔeq]; linarith only [hΔ]
  have mono {δ u A B : ℝ} (hd : 0 ≤ δ) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound δ u A F) : NormalizedFiniteBallBound δ u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hPball' : NormalizedFiniteBallBound (Δ'^2) t E (P.image planarQuarter) := by
    rw [← hδeq]
    exact mono (by positivity) hKt (planarQuarter_regular (by positivity) ht0 hK1 P hPball)
  have hPcover' : (((P.image planarQuarter).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤ E/Δ'^t := by
    calc
      _ ≤ 25*((P.image (coarsePlanarRound ρ)).card:ℝ) := planarQuarter_coarse_cover hρ P
      _ ≤ 25*(K/Δ^t) := mul_le_mul_of_nonneg_left hPcover (by norm_num)
      _ = (25*K)/Δ^t := by ring
      _ ≤ E/Δ'^t := by gcongr
  have hV' := quarterPencils_data (by positivity : 0 < Δ^2) hs0 hK1 P V hV
  refine hgain (n+1) (by omega) s t hs hs1 hgap ht (P.image planarQuarter) (hP.image _) ?_ ?_
    hPball' ?_ (quarterPencils V) ?_ ?_
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [planarQuarter_apply,planarQuarter_apply,abs_div,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
    constructor <;> linarith only [(hPsmall p hp).1,(hPsmall p hp).2]
  · rw [← hδeq]
    exact planarQuarter_separated P hPsep
  · rw [hρeq]
    exact hPcover'
  · intro z hz
    obtain ⟨hne,hch,hsep,hball,hinc⟩ := hV' z hz
    rw [hδeq] at hsep hball hinc
    exact ⟨hne,hch,hsep,mono (by positivity) hKs hball,hinc⟩
  · rw [quarterPencils_union_card]
    exact hsmall.trans (by gcongr)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.InterpolatedPencilGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem interpolated_pencil_normalized (N : ℕ) {s t u θ K m R : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hut : u < t) (hK : 1 ≤ K)
    (hm : 0 < m) (hR : 0 ≤ R) (hθ : 0 < θ) (hθ1 : θ < 1)
    (he : s*θ+2*(1-θ) = u)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ R*m ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m*m^(1-θ) ≤ ((P.biUnion T).card:ℝ)*
      (((K*(80*(1/(2:ℝ)^N))^s*R)^θ*(25921:ℝ)^(1-θ))*
        (1+K*planarPotentialConstant u t)) := by
  have hb := planar_interpolated_incidence N hs hu hut hK hm.le hθ hθ1 he
    P T hP hPchart hPball hT
  have heq : (K*(80*(1/(2:ℝ)^N))^s*(R*m))^θ =
      (K*(80*(1/(2:ℝ)^N))^s*R)^θ*m^θ := by
    rw [← mul_assoc,Real.mul_rpow (by positivity) hm.le]
  rw [heq] at hb
  have hmexp : m^(1-θ)*m^θ = m := by
    rw [← Real.rpow_add hm]
    norm_num
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hm θ)).1
  exact (le_of_eq (by rw [mul_assoc, hmexp, pow_two])).trans (hb.trans_eq (by ring))
theorem large_pencil_growth (N : ℕ) {κ s t K m : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) (hs : 0 ≤ s) (hs1 : s ≤ 1-8*κ)
    (hgap : 2*κ ≤ t-s) (hK : 1 ≤ K) (hm : 0 < m)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ K*m ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m*m^(κ/2) ≤ ((P.biUnion T).card:ℝ)*
      ((80*25921*(1+projectionGapConstant κ))*K^3*
        (1/(2:ℝ)^N)^(s*(1-κ/2))) := by
  let θ := 1-κ/2
  let u := s*θ+2*(1-θ)
  have hθ : 0 < θ := by dsimp [θ]; linarith only [hκ1]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith only [hκ]
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hugap : κ ≤ t-u := by
    dsimp [u,θ]
    nlinarith only [hgap,mul_nonneg hs hκ.le]
  have hu1 : u ≤ 1 := by
    dsimp [u,θ]
    nlinarith only [hs1,hκ,mul_nonneg hs hκ.le]
  have hut : u < t := by linarith only [hugap,hκ]
  have hb := interpolated_pencil_normalized N hs hu hut hK hm
    (zero_le_one.trans hK) hθ hθ1 rfl P T hP hPchart hPball hT
  have hH := projectionGapConstant_pos hκ
  have hpot := planarPotentialConstant_gap hκ hu1 hugap
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have h80 : (80:ℝ)^s ≤ 80 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show s ≤ 1 by linarith only [hs1,hκ])).trans
    norm_num
  have hKθ : (K*K)^θ ≤ K^2 := by
    simpa only [Real.rpow_one,pow_two] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ K*K by nlinarith only [hK]) hθ1.le
  have h80θ : ((80:ℝ)^s)^θ ≤ 80 := by
    calc
      _ ≤ (80:ℝ)^θ := Real.rpow_le_rpow (by positivity) h80 hθ.le
      _ ≤ 80 := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hθ1.le
  have hB : (25921:ℝ)^(1-θ) ≤ 25921 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 25921) (show 1-θ ≤ 1 by linarith only [hθ])
  have hker : (K*(80*(1/(2:ℝ)^N))^s*K)^θ ≤
      80*K^2*(1/(2:ℝ)^N)^(s*θ) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hδ.le]
    rw [show K*((80:ℝ)^s*(1/(2:ℝ)^N)^s)*K =
      ((K*K)*(80:ℝ)^s)*(1/(2:ℝ)^N)^s by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hδ.le]
    calc
      _ ≤ K^2*80*(1/(2:ℝ)^N)^(s*θ) := by gcongr
      _ = _ := by ring
  have hpotbound : 1+K*planarPotentialConstant u t ≤ K*(1+projectionGapConstant κ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hpot hK0.le,hK]
  have hbound : ((K*(80*(1/(2:ℝ)^N))^s*K)^θ*(25921:ℝ)^(1-θ))*
      (1+K*planarPotentialConstant u t) ≤
        (80*25921*(1+projectionGapConstant κ))*K^3*(1/(2:ℝ)^N)^(s*θ) := by
    calc
      _ ≤ (80*K^2*(1/(2:ℝ)^N)^(s*θ))*25921*(K*(1+projectionGapConstant κ)) := by
        apply mul_le_mul
        · exact mul_le_mul hker hB (by positivity) (by positivity)
        · exact hpotbound
        · have hp := planarPotentialConstant_pos hut; positivity
        · positivity
      _ = _ := by ring
  have hexp : 1-θ = κ/2 := by dsimp [θ]; ring
  rw [hexp] at hb hbound
  exact hb.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PencilGainAlgebra
section
namespace OAI
namespace Falconer
theorem small_pencil_gain_bound {δ Δ s γ η E m : ℝ} (hδ : 0 < δ)
    (hΔ : 0 < Δ) (he : δ = Δ^2)
    (hbudget : δ^(-(γ+η)) ≤ E) (hm : m ≤ 1/δ^(s+γ)) :
    m/δ^(s+η) ≤ E/(Δ^s)^4 := by
  have hden : (Δ^s)^4 = δ^(2*s) := by
    rw [he,← Real.rpow_mul_natCast hΔ.le s 4,← Real.rpow_natCast_mul hΔ.le 2 (2*s)]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hinv (a : ℝ) : 1/δ^a = δ^(-a) := by
    rw [Real.rpow_neg hδ.le,one_div]
  calc
    _ ≤ (1/δ^(s+γ))/δ^(s+η) := div_le_div_of_nonneg_right hm (by positivity)
    _ = δ^(-(γ+η))/δ^(2*s) := by
      rw [div_eq_mul_one_div,hinv,hinv,div_eq_mul_one_div,hinv,
        ← Real.rpow_add hδ,← Real.rpow_add hδ]
      congr 1
      ring
    _ ≤ E/δ^(2*s) := div_le_div_of_nonneg_right hbudget (by positivity)
    _ = _ := by rw [hden]
theorem large_pencil_gain_contradiction {δ κ s γ η A K m U : ℝ}
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hm : 0 < m)
    (hrel : γ*(κ/2) = 4*η) (hbudget : 2*A*K^3 ≤ δ^(-3*η))
    (hlarge : 1/δ^(s+γ) ≤ m)
    (hgrowth : m*m^(κ/2) ≤ U*(A*K^3*δ^(s*(1-κ/2)))) :
    ¬ U ≤ m/δ^(s+η) := by
  intro hsmall
  have hcost : A*K^3*δ^(s*(1-κ/2))/δ^(s+η) ≤
      (1/2)*δ^(-(s+γ)*(κ/2)) := by
    calc
      _ = (A*K^3)*δ^(s*(1-κ/2)-(s+η)) := by
        rw [Real.rpow_sub hδ]
        ring
      _ ≤ (δ^(-3*η)/2)*δ^(s*(1-κ/2)-(s+η)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hbudget]) (by positivity)
      _ = (1/2)*δ^(-3*η+(s*(1-κ/2)-(s+η))) := by
        rw [Real.rpow_add hδ]
        ring
      _ = _ := by congr 2; nlinarith only [hrel]
  have hgrowth' : m^(κ/2) ≤ A*K^3*δ^(s*(1-κ/2))/δ^(s+η) := by
    apply (mul_le_mul_iff_right₀ hm).1
    calc
      _ ≤ U*(A*K^3*δ^(s*(1-κ/2))) := hgrowth
      _ ≤ (m/δ^(s+η))*(A*K^3*δ^(s*(1-κ/2))) := by
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  have hlower : δ^(-(s+γ)*(κ/2)) ≤ m^(κ/2) := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1/δ^(s+γ)) hlarge
      (show 0 ≤ κ/2 by positivity)
    rw [one_div,← Real.rpow_neg hδ.le,← Real.rpow_mul hδ.le] at hh
    exact hh
  have hpos : 0 < δ^(-(s+γ)*(κ/2)) := by positivity
  linarith only [hlower,hgrowth'.trans hcost,hpos]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NormalizedRegularGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem normalized_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
      ∀ n : ℕ, N0 ≤ n+2 →
        let Δ := 1/(2:ℝ)^n
        let δ := 1/(2:ℝ)^(2*n)
        let ρ := 1/(2:ℝ)^(n+3)
        let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
        ∀ s t m : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 0 < m →
        ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P →
          FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ t K P →
          ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
        ∀ V : Space 2 → Finset (Space 2),
          (∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K*m ∧
            InBoundedLineChart (V p) ∧ FiniteSeparatedAt δ (V p) ∧
            NormalizedFiniteBallBound δ s K (V p) ∧
            ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l) →
          ¬ ((P.biUnion V).card:ℝ) ≤ m/δ^(s+η) := by
  obtain ⟨θ,N1,hθ,_,hN1,hgain⟩ := bounded_chart_regular_fine_gain hκ hκ1
  let A := 80*25921*(1+projectionGapConstant κ)
  have hA : 0 ≤ A := by
    have hh := projectionGapConstant_pos hκ
    dsimp [A]
    positivity
  obtain ⟨ε,γ,η,N2,hε,hε1,_,hη,hN2,hrel,hbudget⟩ :=
    normalized_regular_gain_budget hκ hκ1 hθ hA
  refine ⟨ε,η,max N1 N2,hε,hε1,hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m hs hs1 hgap ht hm P hP hPchart hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let δ := 1/(2:ℝ)^(2*n)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδeq : δ = Δ^2 := by
    dsimp [δ,Δ]
    rw [show 2*n = n*2 by omega,pow_mul,div_pow,one_pow]
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  obtain ⟨hKE,hEpower,hcost⟩ := hbudget n ((le_max_right _ _).trans hn)
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have mono {u : ℝ} {F : Finset (Space 2)} (hb : NormalizedFiniteBallBound δ u K F) :
      NormalizedFiniteBallBound δ u E F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKE (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  by_cases hmSmall : m ≤ 1/δ^(s+γ)
  · have hsmall' : ((P.biUnion V).card:ℝ) ≤ E/(Δ^s)^4 :=
      hsmall.trans (small_pencil_gain_bound hδ hΔ hδeq hEpower hmSmall)
    refine hgain n ((le_max_left _ _).trans hn) s t hs hs1 hgap ht P hP hPchart
      ?_ ?_ ?_ V ?_ hsmall'
    · rw [← hδeq]
      exact hPsep
    · rw [← hδeq]
      exact mono hPball
    · exact hPcover.trans (div_le_div_of_nonneg_right hKE (by positivity))
    · intro p hp
      have hv := hV p hp
      refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hv.1)),hv.2.2.1,?_,?_,?_⟩
      · rw [← hδeq]
        exact hv.2.2.2.1
      · rw [← hδeq]
        exact mono hv.2.2.2.2.1
      · rw [← hδeq]
        exact hv.2.2.2.2.2
  · have hlarge := large_pencil_growth (2*n) hκ hκ1 hs0 hs1 hgap hK hm
      P V hP hPchart hPball (fun p hp => by
        have hv := hV p hp
        exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2.1,
          fun l hl => (hv.2.2.2.2.2 l hl).2⟩)
    exact large_pencil_gain_contradiction hδ hκ.le hA (zero_le_one.trans hK) hm
      hrel hcost (le_of_lt (lt_of_not_ge hmSmall)) hlarge hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SeparatedThinning
section
namespace OAI
namespace Falconer
open scoped Classical
theorem quadruple_separated_subset {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Space 2)) (hS : S.Nonempty) (hsep : FiniteSeparatedAt δ S) :
    ∃ P ⊆ S, P.Nonempty ∧ FiniteSeparatedAt (4*δ) P ∧ (S.card:ℝ) ≤ 81*(P.card:ℝ) := by
  obtain ⟨P,hPS,hPsep,hcover⟩ := exists_separated_cover S (show 0 ≤ 4*δ by positivity)
  have hP : P.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy,_⟩ := hcover x hx
    exact ⟨y,hy⟩
  refine ⟨P,hPS,hP,hPsep,?_⟩
  have hc : ∀ y ∈ P, ((S.filter fun x => dist x y ≤ 4*δ).card:ℝ) ≤ 81 := by
    intro y _
    have hh := separated_ball_card (S.filter fun x => dist x y ≤ 4*δ) y hδ
      (show 0 ≤ 4*δ by positivity)
      (fun x hx z hz hne => hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hne)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have he : 2*(4*δ)/δ+1 = (9:ℝ) := by field_simp; ring
    rw [he] at hh
    norm_num only [Nat.cast_ofNat,show (9:ℝ)^2 = 81 by norm_num] at hh
    exact hh
  simpa only [mul_comm] using selected_points_card_lower S id P hcover hc
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarSquash
section
namespace OAI
namespace Falconer
open scoped Classical
noncomputable def planarSquash (p : Space 2) : Space 2 := rowPoint (p 0/4) (p 1/16)
noncomputable def planarUnsquash (p : Space 2) : Space 2 := rowPoint (4*p 0) (16*p 1)
theorem planarSquash_leftInverse : Function.LeftInverse planarUnsquash planarSquash := by
  intro p
  ext i
  fin_cases i <;> simp [planarSquash,planarUnsquash,rowPoint] <;> ring
theorem planarSquash_rightInverse : Function.RightInverse planarUnsquash planarSquash := by
  intro p
  ext i
  fin_cases i <;> simp [planarSquash,planarUnsquash,rowPoint]
theorem planarSquash_injective : Function.Injective planarSquash :=
  planarSquash_leftInverse.injective
theorem planarSquash_dist_bounds (p q : Space 2) :
    dist (planarSquash p) (planarSquash q) ≤ dist p q/4 ∧
      dist p q ≤ 16*dist (planarSquash p) (planarSquash q) := by
  have h := EuclideanSpace.dist_sq_eq p q
  have h' := EuclideanSpace.dist_sq_eq (planarSquash p) (planarSquash q)
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs] at h h'
  change dist (planarSquash p) (planarSquash q)^2 =
    (p 0/4-q 0/4)^2+(p 1/16-q 1/16)^2 at h'
  constructor <;> nlinarith [sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1),
    dist_nonneg (x := p) (y := q),dist_nonneg (x := planarSquash p) (y := planarSquash q)]
theorem planarSquash_separated {δ : ℝ} (P : Finset (Space 2))
    (hP : FiniteSeparatedAt (4*δ) P) :
    FiniteSeparatedAt (δ/4) (P.image planarSquash) := by
  intro x hx y hy hxy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  have hs := hP p hp q hq (fun he => hxy (congrArg planarSquash he))
  linarith only [hs,(planarSquash_dist_bounds p q).2]
theorem planarSquash_chart (P : Finset (Space 2)) (hP : InBoundedLineChart P) :
    InBoundedLineChart (P.image planarSquash) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  change |p 0/4| ≤ 1 ∧ |p 1/16| ≤ 1
  rw [abs_div,abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 16)]
  constructor <;> linarith only [(hP p hp).1,(hP p hp).2]
theorem planarSquash_slope {p : Space 2} (hp : |p 0| ≤ 1) :
    |planarSquash p 0| ≤ 1/2 := by
  change |p 0/4| ≤ 1/2
  rw [abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hp]
theorem planarSquash_incident {δ : ℝ} (hδ : 0 ≤ δ) {p l : Space 2}
    (h : TubeIncident δ p l) : TubeIncident (δ/4) (planarSquash p) (planarSquash l) := by
  have hd : 0 < Real.sqrt (1+(l 0)^2) := Real.sqrt_pos.2 (by positivity)
  have hd' : 0 < Real.sqrt (1+(l 0/4)^2) := Real.sqrt_pos.2 (by positivity)
  have hb : Real.sqrt (1+(l 0)^2) ≤ 4*Real.sqrt (1+(l 0/4)^2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+(l 0)^2 by positivity),
      Real.sq_sqrt (show 0 ≤ 1+(l 0/4)^2 by positivity)]
  have hh := (div_le_iff₀ hd).1 h
  change |p 1/16-(l 0/4)*(p 0/4)-l 1/16|/Real.sqrt (1+(l 0/4)^2) ≤ δ/4
  rw [show p 1/16-(l 0/4)*(p 0/4)-l 1/16 = (p 1-l 0*p 0-l 1)/16 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  apply (div_le_iff₀ hd').2
  nlinarith only [hh,mul_le_mul_of_nonneg_left hb hδ]
theorem planarSquash_regular {δ s K : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (hP : NormalizedFiniteBallBound δ s K P) :
    NormalizedFiniteBallBound (δ/4) s (K*16^s) (P.image planarSquash) := by
  intro z r hr _
  have hr0 : 0 < r := (by linarith : 0 < δ/4).trans_le hr
  have hsub : (P.image planarSquash).filter (fun p => dist p z ≤ r) ⊆
      (P.filter (fun p => dist p (planarUnsquash z) ≤ 16*r)).image planarSquash := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    have hh := (planarSquash_dist_bounds x (planarUnsquash z)).2
    rw [planarSquash_rightInverse z] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hpr (by norm_num))
  have hc : (((P.image planarSquash).filter (fun p => dist p z ≤ r)).card:ℝ) ≤
      ((P.filter (fun p => dist p (planarUnsquash z) ≤ 16*r)).card:ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hb := normalized_ball_bound_all_radii hs hK hP (planarUnsquash z) (16*r)
    (by linarith only [hr,hδ])
  rw [Finset.card_image_of_injective _ planarSquash_injective]
  calc
    _ ≤ ((P.filter (fun p => dist p (planarUnsquash z) ≤ 16*r)).card:ℝ) := hc
    _ ≤ K*(16*r)^s*(P.card:ℝ) := hb
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hr0.le]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SquashCover
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem planarSquash_coarse_cover {ρ : ℝ} (hρ : 0 < ρ) (P : Finset (Space 2)) :
    (((P.image planarSquash).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤
      25*((P.image (coarsePlanarRound ρ)).card:ℝ) := by
  let C := P.image (coarsePlanarRound ρ)
  let S := fun c => P.filter fun p => coarsePlanarRound ρ p = c
  let A := fun c => ((S c).image planarSquash).image (coarsePlanarRound (ρ/2))
  have hρ' : 0 < ρ/2 := by positivity
  have hA (c : Space 2) (_hc : c ∈ C) : ((A c).card:ℝ) ≤ 25 := by
    have hwithin : ∀ z ∈ A c, dist z (planarSquash c) ≤ 2*(ρ/2) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      have hpc := (Finset.mem_filter.mp hp).2
      have hd := coarsePlanarRound_near hρ p
      rw [hpc] at hd
      have hsq : dist (planarSquash p) (planarSquash c) ≤ ρ/4 :=
        (planarSquash_dist_bounds p c).1.trans (div_le_div_of_nonneg_right hd (by norm_num))
      have hnear := coarsePlanarRound_near hρ' (planarSquash p)
      rw [dist_comm] at hnear
      have htri := dist_triangle (coarsePlanarRound (ρ/2) (planarSquash p))
        (planarSquash p) (planarSquash c)
      linarith only [hnear,htri,hsq,hρ]
    have hh := separated_ball_card (A c) (planarSquash c) hρ'
      (r := 2*(ρ/2)) (by positivity)
      (coarsePlanarRound_separated hρ' ((S c).image planarSquash)) hwithin
    have he : (2*(2*(ρ/2))/(ρ/2)+1)^2 = (25:ℝ) := by field_simp; ring
    rwa [he] at hh
  have hcover : (P.image planarSquash).image (coarsePlanarRound (ρ/2)) ⊆ C.biUnion A := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_biUnion.mpr ⟨coarsePlanarRound ρ p,Finset.mem_image_of_mem _ hp,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,rfl⟩))
  calc
    _ ≤ ((C.biUnion A).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ c ∈ C, ((A c).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, (25:ℝ) := Finset.sum_le_sum hA
    _ = _ := by simp; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.SquashedPencils
section
namespace OAI
namespace Falconer
open scoped Classical
noncomputable def squashedPencils (V : Space 2 → Finset (Space 2)) (z : Space 2) :
    Finset (Space 2) := (V (planarUnsquash z)).image planarSquash
theorem squashedPencils_at (V : Space 2 → Finset (Space 2)) (p : Space 2) :
    squashedPencils V (planarSquash p) = (V p).image planarSquash := by
  rw [squashedPencils,planarSquash_leftInverse]
theorem squashedPencils_union (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    (P.image planarSquash).biUnion (squashedPencils V) = (P.biUnion V).image planarSquash := by
  ext l
  constructor
  · intro hl
    obtain ⟨z,hz,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [squashedPencils_at] at hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,ha⟩)
  · intro hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_biUnion.mpr ⟨planarSquash p,Finset.mem_image_of_mem _ hp,?_⟩
    rw [squashedPencils_at]
    exact Finset.mem_image_of_mem _ ha
theorem squashedPencils_union_card (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    ((P.image planarSquash).biUnion (squashedPencils V)).card = (P.biUnion V).card := by
  rw [squashedPencils_union,Finset.card_image_of_injective _ planarSquash_injective]
theorem squashed_pencil_configuration {δ s t K m M : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hs2 : s ≤ 2) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hK : 1 ≤ K) (hm : 0 < m)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : P.Nonempty) (hPchart : InBoundedLineChart P) (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hV : ∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ M ∧
      InBoundedLineChart (V p) ∧ FiniteSeparatedAt δ (V p) ∧
      NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l) :
    ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ 81*(R.card:ℝ) ∧
      let Q := R.image planarSquash
      InBoundedLineChart Q ∧ FiniteSeparatedAt (δ/4) Q ∧
      NormalizedFiniteBallBound (δ/4) t (20736*K) Q ∧
      ∃ W : Space 2 → Finset (Space 2),
        (∀ p ∈ R, W p ⊆ V p) ∧
        (∀ q ∈ Q, m/81 ≤ ((squashedPencils W q).card:ℝ) ∧
          ((squashedPencils W q).card:ℝ) ≤ M ∧
          InBoundedLineChart (squashedPencils W q) ∧
          FiniteSeparatedAt (δ/4) (squashedPencils W q) ∧
          NormalizedFiniteBallBound (δ/4) s (20736*K) (squashedPencils W q) ∧
          ∀ l ∈ squashedPencils W q, |l 0| ≤ 1/2 ∧ TubeIncident (δ/4) q l) ∧
        (((Q.biUnion (squashedPencils W)).card:ℝ) ≤ ((P.biUnion V).card:ℝ)) := by
  obtain ⟨R,hRP,hR,hRsep,hRcard⟩ := quadruple_separated_subset hδ P hP hPsep
  have hselect : ∀ p, ∃ S : Finset (Space 2), p ∈ R →
      S ⊆ V p ∧ S.Nonempty ∧ FiniteSeparatedAt (4*δ) S ∧ ((V p).card:ℝ) ≤ 81*(S.card:ℝ) := by
    intro p
    by_cases hp : p ∈ R
    · have hv := hV p (hRP hp)
      have hn : (V p).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hv.1))
      obtain ⟨S,hS⟩ := quadruple_separated_subset hδ (V p) hn hv.2.2.2.1
      exact ⟨S,fun _ => hS⟩
    · exact ⟨∅,fun h => False.elim (hp h)⟩
  choose W hW using hselect
  have h81 : 1 ≤ K*81 := by linarith only [hK]
  have hpow (u : ℝ) (hu : u ≤ 2) : (K*81)*(16:ℝ)^u ≤ 20736*K := by
    have hh : (16:ℝ)^u ≤ 256 := by
      calc
        _ ≤ (16:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
        _ = 256 := by norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hh (by linarith only [hK] : 0 ≤ K*81)]
  have mono {u A B : ℝ} {S : Finset (Space 2)} (hAB : A ≤ B)
      (hball : NormalizedFiniteBallBound (δ/4) u A S) :
      NormalizedFiniteBallBound (δ/4) u B S := by
    intro z r hr hr1
    exact (hball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (by linarith only [hr,hδ]) _))
        (Nat.cast_nonneg _))
  refine ⟨R,hRP,hR,hRcard,planarSquash_chart R (fun p hp => hPchart p (hRP hp)),
    planarSquash_separated R hRsep,?_,W,(fun p hp => (hW p hp).1),?_,?_⟩
  · exact mono (hpow t ht2) (planarSquash_regular hδ ht h81 R
      (normalized_finite_ball_bound_subset hδ.le (zero_le_one.trans hK) hRP hRcard hPball))
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [squashedPencils_at,Finset.card_image_of_injective _ planarSquash_injective]
    obtain ⟨hWV,hWne,hWsep,hWcard⟩ := hW p hp
    have hv := hV p (hRP hp)
    refine ⟨?_,?_,planarSquash_chart (W p) (fun l hl => hv.2.2.1 l (hWV hl)),
      planarSquash_separated (W p) hWsep,?_,?_⟩
    · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 81)).2 (by linarith only [hv.1,hWcard])
    · exact (Nat.cast_le.mpr (Finset.card_le_card hWV)).trans hv.2.1
    · exact mono (hpow s hs2) (planarSquash_regular hδ hs h81 (W p)
        (normalized_finite_ball_bound_subset hδ.le (zero_le_one.trans hK) hWV hWcard hv.2.2.2.2.1))
    · intro l hl
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨planarSquash_slope (hv.2.2.1 a (hWV ha)).1,
        planarSquash_incident hδ.le (hv.2.2.2.2.2 a (hWV ha))⟩
  · rw [squashedPencils_union_card]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨p,hRP hp,(hW p hp).1 hl⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FullChartRegularGain
section
namespace OAI
namespace Falconer
open scoped Classical
theorem full_chart_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
      ∀ n : ℕ, N0 ≤ n+2 →
        let Δ := 1/(2:ℝ)^n
        let δ := 1/(2:ℝ)^(2*n)
        let ρ := 1/(2:ℝ)^(n+3)
        let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
        ∀ s t m : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 0 < m →
        ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P →
          FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ t K P →
          ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
        ∀ V : Space 2 → Finset (Space 2),
          (∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K*m ∧
            InBoundedLineChart (V p) ∧ FiniteSeparatedAt δ (V p) ∧
            NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l) →
          ¬ ((P.biUnion V).card:ℝ) ≤ m/δ^(s+η) := by
  obtain ⟨θ,η,N1,hθ,_,hη,hN1,hgain⟩ := normalized_regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,_,hbudget⟩ := squash_gain_budget hθ hη
  refine ⟨ε,η/2,max N1 N2,hε,hε1,half_pos hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m hs hs1 hgap ht hm P hP hPchart hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let δ := 1/(2:ℝ)^(2*n)
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Δ' := 1/(2:ℝ)^(n+1)
  let E := Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ' : 0 < Δ' := by dsimp [Δ']; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hK0 : 0 < K := Real.exp_pos _
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hs2 : s ≤ 2 := by linarith only [hs1,hκ]
  have ht0 : 0 ≤ t := by linarith only [hs0,hgap,hκ]
  obtain ⟨hKE,h81⟩ := hbudget n ((le_max_right _ _).trans hn)
  have hΔeq : Δ' = Δ/2 := by dsimp [Δ',Δ]; rw [pow_succ]; ring
  have hδeq : 1/(2:ℝ)^(2*(n+1)) = δ/4 := by
    dsimp [δ]
    rw [show 2*(n+1) = 2*n+2 by omega,pow_add]
    norm_num
    ring
  have hρeq : 1/(2:ℝ)^((n+1)+3) = ρ/2 := by
    dsimp [ρ]
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]
    ring
  obtain ⟨R,hRP,hR,_,hchart,hsep,hball,W,_,hdata,hunion⟩ :=
    squashed_pencil_configuration hδ hs0 hs2 ht0 ht hK hm P V hP hPchart hPsep hPball hV
  have h25 : 25*K ≤ E := (by linarith only [hK0] : 25*K ≤ 20736*K).trans hKE
  have h81K : 81*K ≤ E := (by linarith only [hK0] : 81*K ≤ 20736*K).trans hKE
  have mono {u : ℝ} {S : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound (δ/4) u (20736*K) S) :
      NormalizedFiniteBallBound (δ/4) u E S := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKE (Real.rpow_nonneg (by linarith only [hr,hδ]) _))
        (Nat.cast_nonneg _))
  have hcover : ((((R.image planarSquash).image (coarsePlanarRound (ρ/2))).card:ℝ)) ≤ E/Δ'^t := by
    calc
      _ ≤ 25*((R.image (coarsePlanarRound ρ)).card:ℝ) := planarSquash_coarse_cover hρ R
      _ ≤ 25*((P.image (coarsePlanarRound ρ)).card:ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRP))) (by norm_num)
      _ ≤ 25*(K/Δ^t) := mul_le_mul_of_nonneg_left hPcover (by norm_num)
      _ = (25*K)/Δ^t := by ring
      _ ≤ E/Δ'^t := by
        gcongr
        rw [hΔeq]
        linarith only [hΔ]
  have hden : 81*(δ/4)^(s+η) ≤ δ^(s+η/2) := by
    calc
      _ ≤ 81*δ^(s+η) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [hδ]) (by linarith only [hs0,hη]))
        (by norm_num)
      _ ≤ δ^(-η/2)*δ^(s+η) := mul_le_mul_of_nonneg_right h81 (by positivity)
      _ = δ^(s+η/2) := by rw [← Real.rpow_add hδ]; congr 1; ring
  have hsize : m/δ^(s+η/2) ≤ (m/81)/(δ/4)^(s+η) := by
    calc
      _ ≤ m/(81*(δ/4)^(s+η)) := div_le_div_of_nonneg_left hm.le (by positivity) hden
      _ = _ := by ring
  refine hgain (n+1) (by have := (le_max_left N1 N2).trans hn; omega) s t (m/81) hs hs1 hgap ht
    (by positivity) (R.image planarSquash) (hR.image _) hchart ?_ ?_ ?_
      (squashedPencils W) ?_ ?_
  · rw [hδeq]
    exact hsep
  · rw [hδeq]
    convert mono hball using 1
  · rw [hρeq]
    convert hcover using 1
  · intro q hq
    obtain ⟨hlo,hhi,hch,hsp,hb,hinc⟩ := hdata q hq
    rw [hδeq]
    refine ⟨hlo,?_,hch,hsp,?_,hinc⟩
    · calc
        _ ≤ K*m := hhi
        _ = (81*K)*(m/81) := by ring
        _ ≤ E*(m/81) := mul_le_mul_of_nonneg_right h81K (by positivity)
    · convert mono hb using 1
  · rw [hδeq]
    exact hunion.trans (hsmall.trans hsize)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CriticalPencilIncidence
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem pencil_critical_second_moment (N : ℕ) {s K M : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) s K P)
    (hT : ∀ x ∈ P, InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ((T x).card:ℝ) ≤ M ∧ ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    (∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card:ℝ)) ≤
      (K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarCriticalConstant N s)*(P.card:ℝ)^2 := by
  let δ := 1/(2:ℝ)^N
  let C := K*(80*δ)^s*M
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hrow (x : Space 2) (hx : x ∈ P) :
      (∑ y ∈ P, ((T x ∩ T y).card:ℝ)) ≤
        C*(1+K*planarCriticalConstant N s)*(P.card:ℝ) := by
    have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hT x hx).2.2.1
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hpot := finite_dyadic_critical_potential_real P x N hK hs hPball
    calc
      _ ≤ ∑ y ∈ P, C*(1+(1/max (dist x y) δ)^s) := by
        apply Finset.sum_le_sum
        intro y hy
        apply (intersect_tube_power_bound hδ hδ1 hs hK (T x) (T y) x y
          (hPchart x hx).1 (hT x hx).1 (hT x hx).2.2.2
          (hT y hy).2.2.2 (hT x hx).2.1).trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT x hx).2.2.1
          (by positivity)) (by positivity)
      _ = C*((P.card:ℝ)+∑ y ∈ P, (1/max (dist x y) δ)^s) := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [← Finset.mul_sum]
        ring
      _ ≤ C*((P.card:ℝ)+K*planarCriticalConstant N s*(P.card:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpot) hC
      _ = _ := by ring
  calc
    _ ≤ ∑ _x ∈ P, C*(1+K*planarCriticalConstant N s)*(P.card:ℝ) :=
      Finset.sum_le_sum hrow
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; dsimp [C]; ring
theorem planar_critical_variable_incidence (N : ℕ) {s K m M : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hm : 0 ≤ m)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) s K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m^2 ≤ ((P.biUnion T).card:ℝ)*
      ((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarCriticalConstant N s)) := by
  let C := (K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarCriticalConstant N s)
  have hI : m*(P.card:ℝ) ≤ ∑ x ∈ P, ((T x).card:ℝ) := by
    calc
      _ = ∑ _x ∈ P, m := by simp; ring
      _ ≤ ∑ x ∈ P, ((T x).card:ℝ) := Finset.sum_le_sum fun x hx => (hT x hx).1
  have hE := pencil_critical_second_moment N hs hK P T hPchart hPball
    (fun x hx => ⟨(hT x hx).2.2.1,(hT x hx).2.2.2.1,(hT x hx).2.1,(hT x hx).2.2.2.2⟩)
  have hh : (m*(P.card:ℝ))^2 ≤ ((P.biUnion T).card:ℝ)*(C*(P.card:ℝ)^2) := by
    calc
      _ ≤ (∑ x ∈ P, ((T x).card:ℝ))^2 :=
        (sq_le_sq₀ (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).2 hI
      _ ≤ ((P.biUnion T).card:ℝ)*(∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card:ℝ)) :=
        tube_union_second_moment P T
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hPc)).1
  exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
theorem planar_critical_normalized_incidence (N : ℕ) {s K m R : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hm : 0 < m)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) s K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ R*m ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m ≤ ((P.biUnion T).card:ℝ)*
      (R*K*(80*(1/(2:ℝ)^N))^s*(1+K*planarCriticalConstant N s)) := by
  have hh := planar_critical_variable_incidence N hs hK hm.le P T hP hPchart hPball hT
  apply (mul_le_mul_iff_left₀ hm).1
  exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.NormalProfileIncidence
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem planar_critical_normalized_ratio (N : ℕ) {s K m R : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hm : 0 < m)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) s K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ R*m ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    (1/(2:ℝ)^N)^(-s) ≤
      (R*K*80^s*(1+K*planarCriticalConstant N s))*(((P.biUnion T).card:ℝ)/m) := by
  have hh := planar_critical_normalized_incidence N hs hK hm P T hP hPchart hPball hT
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hδ.le] at hh
  rw [← mul_div_assoc,Real.rpow_neg hδ.le]
  apply (le_div_iff₀ hm).2
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hδ s)).2
  exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParentChildRetention
section
namespace OAI
namespace Falconer.Regularization
open scoped BigOperators
open scoped Classical
theorem blockClass_parent_child_retention {N a : ℕ}
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a r₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a r₀).card:ℝ) ≤
      M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (ha : a ≤ blockDepth N B i) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i))) :
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    ((prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤
      (M*(2:ℝ)^(2*i+2*j))*
        ((prefixChildren S (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) := by
  let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
  let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
  have hsubC : S ⊆ C := hsub.trans (Finset.filter_subset _ _)
  let u : ℝ := blockProduct L (blockLabel L N B f K) N B j p
  let v : ℝ := blockProduct L' (blockLabel L' N B g K) N B j q
  have hu : 0 < u := Nat.cast_pos.mpr (blockProduct_pos _ _ _ _ _ _)
  have hc (r : CellPath 2) (hr : r ∈ C.image (List.take (blockDepth N B j))) :
      u ≤ ((prefixFiber C (blockDepth N B j) r).card:ℝ) ∧
      ((prefixFiber C (blockDepth N B j) r).card:ℝ) ≤ (2:ℝ)^j*u := by
    dsimp only [u,C]
    exact_mod_cast blockClass_leaf_count hL B f K p (hji.trans hi) hr
  have hs (r : CellPath 2) (hr : r ∈ S.image (List.take (blockDepth N B j))) :
      v ≤ ((prefixFiber S (blockDepth N B j) r).card:ℝ) ∧
      ((prefixFiber S (blockDepth N B j) r).card:ℝ) ≤ (2:ℝ)^j*v := by
    dsimp only [v,S]
    exact_mod_cast blockClass_leaf_count hL' B g K q (hji.trans hi) hr
  obtain ⟨z,hz⟩ := prefixFiber_nonempty hp₀
  let r := z.take (blockDepth N B j)
  have hrS : r ∈ S.image (List.take (blockDepth N B j)) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mp hz).1
  have hrC : r ∈ C.image (List.take (blockDepth N B j)) := Finset.image_subset_image hsubC hrS
  have hvu : v ≤ (2:ℝ)^j*u := by
    apply (hs r hrS).1.trans
    apply le_trans _ (hc r hrC).2
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubC)
  have hCmass := (prefix_children_mass_bounds C (blockDepth_antitone N B hji) p₀
    (fun r hr => hc r (prefixChildren_mem_image hr))).1
  have hSmass := (prefix_children_mass_bounds S (blockDepth_antitone N B hji) p₀
    (fun r hr => hs r (prefixChildren_mem_image hr))).2
  have hretain := blockClass_parent_prefix_retention hL hL' B f g K p q r₀ hsub hM hmass hi ha hp₀
  apply (mul_le_mul_iff_left₀ hu).1
  calc
    _ ≤ ((prefixFiber C (blockDepth N B i) p₀).card:ℝ) := hCmass
    _ ≤ (M*(2:ℝ)^(2*i))*((prefixFiber S (blockDepth N B i) p₀).card:ℝ) := hretain
    _ ≤ (M*(2:ℝ)^(2*i))*
        (((prefixChildren S (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ)*((2:ℝ)^j*v)) :=
      mul_le_mul_of_nonneg_left hSmass (by positivity)
    _ ≤ (M*(2:ℝ)^(2*i))*
        (((prefixChildren S (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ)*((2:ℝ)^j*((2:ℝ)^j*u))) := by
      gcongr
    _ = _ := by
      rw [pow_add,pow_mul]
      ring
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ParentEndpointGeometry
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockClass_parent_endpoint_geometry {N a₀ : ℕ}
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀).card:ℝ) ≤
      M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (ha₀ : a₀ ≤ blockDepth N B i) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i))) :
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let a := blockDepth N B i
    let b := blockDepth N B j
    let F := localPacketPoint (1/(2:ℝ)^a) ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1)
    let ZC := ((prefixChildren C a b p₀).image (fun r => (Q.descendant r).center)).image F
    let ZS := ((prefixChildren S a b p₀).image (fun r => (Q.descendant r).center)).image F
    ZS.Nonempty ∧ ZS ⊆ ZC ∧ InBoundedLineChart ZS ∧
      FiniteSeparatedAt (1/(2:ℝ)^(b-a)) ZS ∧
      (ZC.card:ℝ) ≤ (M*(2:ℝ)^(2*i+2*j))*(ZS.card:ℝ) ∧
      ∀ s A : ℝ, 0 ≤ A → NormalizedFiniteBallBound (1/(2:ℝ)^(b-a)) s A ZC →
        NormalizedFiniteBallBound (1/(2:ℝ)^(b-a)) s (A*(M*(2:ℝ)^(2*i+2*j))) ZS := by
  let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
  let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
  have hsubC : S ⊆ C := hsub.trans (Finset.filter_subset _ _)
  let a := blockDepth N B i
  let b := blockDepth N B j
  let F := localPacketPoint (1/(2:ℝ)^a) ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1)
  let DC := prefixChildren C a b p₀
  let DS := prefixChildren S a b p₀
  let ZC := (DC.image (fun r => (Q.descendant r).center)).image F
  let ZS := (DS.image (fun r => (Q.descendant r).center)).image F
  have hCN : C ⊆ cubePaths 2 N := (Finset.filter_subset _ _).trans hL
  have hSN : S ⊆ cubePaths 2 N := (Finset.filter_subset _ _).trans hL'
  have hab : a ≤ b := blockDepth_antitone N B hji
  have hbn : b ≤ N := Nat.sub_le _ _
  obtain ⟨hcC,_,_⟩ := local_prefix_centers_geometry Q hQ C hCN hab hbn p₀
  obtain ⟨hcS,hchart,hsep⟩ := local_prefix_centers_geometry Q hQ S hSN hab hbn p₀
  have hDS : DS ⊆ DC := Finset.image_subset_image (Finset.filter_subset_filter _ hsubC)
  have hZS : ZS ⊆ ZC := Finset.image_subset_image (Finset.image_subset_image hDS)
  have hne : ZS.Nonempty := ((prefixFiber_nonempty hp₀).image _).image _ |>.image _
  have hret := blockClass_parent_child_retention hL hL' B f g K p q r₀ hsub hM hmass hji hi ha₀ hp₀
  change (DC.card:ℝ) ≤ (M*(2:ℝ)^(2*i+2*j))*(DS.card:ℝ) at hret
  have hcount : (ZC.card:ℝ) ≤ (M*(2:ℝ)^(2*i+2*j))*(ZS.card:ℝ) := by
    change ZC.card = DC.card at hcC
    change ZS.card = DS.card at hcS
    simpa only [hcC,hcS] using hret
  refine ⟨hne,hZS,hchart,hsep,hcount,?_⟩
  intro s A hA hball
  exact normalized_finite_ball_bound_subset (by positivity) hA hZS hcount hball
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentProfileBounds
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockClass_parent_endpoint_ball {N a₀ : ℕ} (hN : 0 < N)
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K)
      (blockLabel L N B f K p)) a₀ r₀).card:ℝ) ≤
        M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (ha₀ : a₀ ≤ blockDepth N B i) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
    {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))) :
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(M*(2:ℝ)^(2*i+2*j))
    let Z := blockEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    Z.Nonempty ∧ InBoundedLineChart Z ∧
      FiniteSeparatedAt (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i)) Z ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i)) s C Z ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2)) s
        ((max 1 C)*4^s)
        (quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀) := by
  have hsubC := hsub.trans (Finset.filter_subset _ _)
  have hpC := Finset.image_subset_image hsubC hp₀
  obtain ⟨_,_,hball⟩ := blockClass_truncated_local_ball hN hL B f K p Q hQ hji hi hpC
    hs hA hprofile ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1)
  obtain ⟨hne,_,hchart,hsep,_,htransfer⟩ := blockClass_parent_endpoint_geometry
    hL hL' B f g K p q r₀ hsub hM hmass Q hQ hji hi ha₀ hp₀
  have hretained := htransfer s _ (by positivity) hball
  refine ⟨hne,hchart,hsep,hretained,?_⟩
  rw [quarterEndpointSet_eq]
  have he : (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i))/4 =
      1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2) := by
    rw [pow_add]
    norm_num
    ring
  rw [← he]
  apply planarQuarter_regular (by positivity) hs (le_max_left _ _)
  exact normalizedFiniteBallBound_mono_constant (by positivity) (le_max_right _ _) hretained
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.ParentQuarterIncidence
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
section Parent
variable {N a₀ : ℕ} (hN : 0 < N)
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K)
      (blockLabel L N B f K p)) a₀ r₀).card:ℝ) ≤
        M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (ha₀ : a₀ ≤ blockDepth N B i) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
include hN hL hL' hsub hM hmass hQ hji hi ha₀ hp₀ in
theorem blockClass_parent_quarter_normal_ratio {s A KL : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))) :
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    let D := blockDepth N B j-blockDepth N B i+2
    let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(M*(2:ℝ)^(2*i+2*j))
    let H := max 1 (max KL ((max 1 C)*4^s))
    ∀ m R : ℝ, 0 < m → ∀ T : Space 2 → Finset (Space 2),
      (∀ x ∈ Z, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ R*m ∧
        InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^D) s KL (T x) ∧
        ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^D) x l) →
      (1/(2:ℝ)^D)^(-s) ≤
        (R*H*80^s*(1+H*planarCriticalConstant D s))*(((Z.biUnion T).card:ℝ)/m) := by
  obtain ⟨hne,_,_,_,hball⟩ := blockClass_parent_endpoint_ball hN hL hL' B f g K p q r₀
    hsub hM hmass Q hQ hji hi ha₀ hp₀ hs hA hprofile
  have hquarter := hne.image planarQuarter
  rw [← quarterEndpointSet_eq] at hquarter
  have hchart := (quarterEndpointSet_geometry Q hQ
    (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
    ((Finset.filter_subset _ _).trans hL') (blockDepth_antitone N B hji)
    (Nat.sub_le _ _) p₀).2.1
  dsimp only
  intro m R hm T hT
  apply planar_critical_normalized_ratio _ hs (le_max_left _ _) hm _ T hquarter
  · intro x hx
    exact ⟨(hchart x hx).1.trans (by norm_num),(hchart x hx).2.trans (by norm_num)⟩
  · exact normalizedFiniteBallBound_mono_constant (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _)) hball
  · intro x hx
    obtain ⟨hlo,hhi,hch,hb,hinc⟩ := hT x hx
    exact ⟨hlo,hhi,hch,normalizedFiniteBallBound_mono_constant (by positivity)
      ((le_max_left _ _).trans (le_max_right _ _)) hb,hinc⟩
include hN hL hsub hQ hji hi hp₀ in
theorem blockClass_parent_quarter_midscale_cover {n : ℕ} (hn : 3 ≤ n)
    (hlen : blockDepth N B j-blockDepth N B i = 2*n) {t A : ℝ} (ht : 0 ≤ t)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
        regularizedProfile L F N B K p (blockDepth N B i)) ≤
          t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) :
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    ((Z.image (coarsePlanarRound (1/(2:ℝ)^((n+1)+3)))).card:ℝ) ≤
      (25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))))/(1/(2:ℝ)^(n+1))^t := by
  have hc := blockClass_retained_midscale_cover hN hL B f g K p q
    (hsub.trans (Finset.filter_subset _ _)) Q hQ hji hi hp₀ hn hlen ht hprofile
  dsimp only
  rw [quarterEndpointSet_eq]
  have he : 1/(2:ℝ)^((n+1)+3) = (1/(2:ℝ)^(n+3))/2 := by
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]; ring
  rw [he]
  calc
    _ ≤ 25*((blockEndpointSet Q _ _ _ p₀ |>.image
        (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) :=
      planarQuarter_coarse_cover (by positivity) _
    _ ≤ 25*((49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A)))/(1/(2:ℝ)^n)^t) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ _ := by
      simp only [← mul_div_assoc]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ ht
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
end Parent
theorem blockClass_parent_quarter_good_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s t m : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 0 < m →
    ∀ N a₀ : ℕ, 0 < N → ∀ L L' : Finset (CellPath 2),
      L ⊆ cubePaths 2 N → L' ⊆ cubePaths 2 N →
    ∀ (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2),
      classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
        prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀ →
    ∀ M : ℝ, 0 ≤ M →
      ((prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
        a₀ r₀).card:ℝ) ≤
        M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ) →
    ∀ Q : DyadicCube 2, Q.side = 1 → ∀ i j : ℕ, j ≤ i → i ≤ K → a₀ ≤ blockDepth N B i →
    ∀ p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)), blockDepth N B j-blockDepth N B i = 2*n →
    ∀ A : ℝ, 0 ≤ A →
      (∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
        let v := (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))
        t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤ v ∧
          v ≤ t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) →
      let E := Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2)
      (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
        (M*(2:ℝ)^(2*i+2*j))))*4^t ≤ E →
      25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))) ≤ E →
      let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
      let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
      let δ := 1/(2:ℝ)^(2*n+2)
      ∀ V : Space 2 → Finset (Space 2),
        (∀ z ∈ Z, m ≤ ((V z).card:ℝ) ∧ ((V z).card:ℝ) ≤ E*m ∧
          InBoundedLineChart (V z) ∧ FiniteSeparatedAt δ (V z) ∧
          NormalizedFiniteBallBound δ s E (V z) ∧ ∀ l ∈ V z, TubeIncident δ z l) →
        ¬ ((Z.biUnion V).card:ℝ) ≤ m/δ^(s+η) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgain⟩ := full_chart_regular_fine_gain hκ hκ1
  refine ⟨ε,η,max N0 6,hε,hε1,hη,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro n hn s t m hs hs1 hgap ht hm N a₀ hN L L' hL hL' B f g K p q r₀ hsub
    M hM hmass Q hQ i j hji hi ha₀ p₀ hp₀ hlen A hA hprofile
  dsimp only
  intro hpointBudget hcoverBudget V hV
  have hn3 : 3 ≤ n := by have := (le_max_right N0 6).trans hn; omega
  have ht0 : 0 ≤ t := by linarith only [hκ,hs,hgap]
  obtain ⟨hne,_,_,_,hball⟩ := blockClass_parent_endpoint_ball hN hL hL' B f g K p q r₀
    hsub hM hmass Q hQ hji hi ha₀ hp₀ ht0 hA (fun k hjk hki => (hprofile k hjk hki).1)
  have hquarter := hne.image planarQuarter
  rw [← quarterEndpointSet_eq] at hquarter
  obtain ⟨_,hchart,hsep⟩ := quarterEndpointSet_geometry Q hQ
    (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
    ((Finset.filter_subset _ _).trans hL') (blockDepth_antitone N B hji) (Nat.sub_le _ _) p₀
  have hcover := blockClass_parent_quarter_midscale_cover hN hL B f g K p q r₀ hsub
    Q hQ hji hi hp₀ hn3 hlen ht0 (fun k hjk hki => (hprofile k hjk hki).2)
  rw [hlen] at hball hsep
  have he : 2*(n+1) = 2*n+2 := by omega
  have hh := hgain (n+1) (by simpa only [Nat.add_assoc] using (le_max_left N0 6).trans hn)
    s t m hs hs1 hgap ht hm _ hquarter
    (fun x hx => ⟨(hchart x hx).1.trans (by norm_num),(hchart x hx).2.trans (by norm_num)⟩)
  rw [he] at hh
  apply hh hsep
  · exact normalizedFiniteBallBound_mono_constant (by positivity) hpointBudget hball
  · exact hcover.trans (div_le_div_of_nonneg_right hcoverBudget (by positivity))
  · simpa only [Nat.add_assoc] using hV
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileEndpointBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
def QuarterPencilData (δ s W m : ℝ) (P : Finset (Space 2))
    (V : Space 2 → Finset (Space 2)) : Prop :=
  ∀ x ∈ P, m ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ W*m ∧
    InBoundedLineChart (V x) ∧ FiniteSeparatedAt δ (V x) ∧
    NormalizedFiniteBallBound δ s W (V x) ∧
    ∀ l ∈ V x, |l 0| ≤ 1/2 ∧ TubeIncident δ x l
def ProfileEndpointBound (N B K : ℕ) (L : Finset (CellPath 2))
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2)
    (i j : ℕ) (s W A : ℝ) : Prop :=
  ∀ (L' : Finset (CellPath 2)) (g : CellPath 2 → List ℕ) (q : CellPath 2)
    (a₀ : ℕ) (r₀ : CellPath 2), L' ⊆ cubePaths 2 N →
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    S ⊆ prefixFiber C a₀ r₀ → ((prefixFiber C a₀ r₀).card:ℝ) ≤ W*(S.card:ℝ) →
    a₀ ≤ blockDepth N B i → ∀ p₀ ∈ S.image (List.take (blockDepth N B i)),
    ∀ m : ℝ, 0 < m → ∀ V : Space 2 → Finset (Space 2),
    let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    QuarterPencilData (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2)) s W m Z V →
    A ≤ ((Z.biUnion V).card:ℝ)/m
theorem QuarterPencilData.mono {δ s U W m : ℝ} {P P' : Finset (Space 2)}
    {V : Space 2 → Finset (Space 2)} (h : QuarterPencilData δ s U m P V)
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hUW : U ≤ W) (hP : P' ⊆ P) :
    QuarterPencilData δ s W m P' V := by
  intro x hx
  obtain ⟨hlo,hhi,hch,hsep,hball,hinc⟩ := h x (hP hx)
  exact ⟨hlo,hhi.trans (mul_le_mul_of_nonneg_right hUW hm),hch,hsep,
    normalizedFiniteBallBound_mono_constant hδ hUW hball,hinc⟩
theorem profileEndpointBound_trivial (N B K : ℕ) (L : Finset (CellPath 2))
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2)
    (i j : ℕ) (s W : ℝ) : ProfileEndpointBound N B K L f p Q i j s W 1 := by
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  apply pencil_union_ratio_one_le hm Z V
  · exact ((prefixFiber_nonempty hp₀).image _).image _
  · intro x hx
    exact (hV x hx).1
theorem ProfileEndpointBound.mono_budget {N B K i j : ℕ} {L : Finset (CellPath 2)}
    {f : CellPath 2 → List ℕ} {p : CellPath 2} {Q : DyadicCube 2} {s U W A : ℝ}
    (h : ProfileEndpointBound N B K L f p Q i j s W A) (hUW : U ≤ W) :
    ProfileEndpointBound N B K L f p Q i j s U A := by
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  exact h L' g q a₀ r₀ hL' hsub
    (hmass.trans (mul_le_mul_of_nonneg_right hUW (Nat.cast_nonneg _))) ha₀ p₀ hp₀ m hm V
    (hV.mono (by positivity) hm.le hUW Finset.Subset.rfl)
theorem ProfileEndpointBound.mono_value {N B K i j : ℕ} {L : Finset (CellPath 2)}
    {f : CellPath 2 → List ℕ} {p : CellPath 2} {Q : DyadicCube 2} {s W A D : ℝ}
    (h : ProfileEndpointBound N B K L f p Q i j s W A) (hDA : D ≤ A) :
    ProfileEndpointBound N B K L f p Q i j s W D := by
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  exact hDA.trans (h L' g q a₀ r₀ hL' hsub hmass ha₀ p₀ hp₀ m hm V hV)
theorem profileEndpointBound_retained_subset {N B K : ℕ} {L L' : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (f g : CellPath 2 → List ℕ) (p q : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {a₀ : ℕ} (r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀)
    {W U H W' A s m : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) (hm : 0 < m)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K)
      (blockLabel L N B f K p)) a₀ r₀).card:ℝ) ≤
        W*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (ha₀ : a₀ ≤ blockDepth N B i) (p₀ : CellPath 2)
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
    (P : Finset (Space 2)) (hP : P.Nonempty)
    (hPsub : P ⊆ quarterEndpointSet Q
      (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
      (blockDepth N B i) (blockDepth N B j) p₀)
    (hsize : ((quarterEndpointSet Q
      (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
      (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤ H*(P.card:ℝ))
    (hbudget : (W*(2:ℝ)^(2*i))*((H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K) ≤ W')
    (hUW : U ≤ W') (hbound : ProfileEndpointBound N B K L f p Q i j s W' A)
    (V : Space 2 → Finset (Space 2))
    (hV : QuarterPencilData (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2)) s U m P V) :
    A ≤ ((P.biUnion V).card:ℝ)/m := by
  obtain ⟨E,hES,hEN,hEC,u,hu,hT,hTne,hmassT,hTP⟩ :=
    blockClass_parent_refine_quarter_endpoint_subset hL hL' B f g K p q r₀
      hsub hW hmass Q hQ hji hi ha₀ p₀ hp₀ P hP hPsub hH hsize
  let T := classLeaves E (blockLabel E N B (fun _ => []) K)
    (blockLabel E N B (fun _ => []) K u)
  have hparent : p₀ ∈ T.image (List.take (blockDepth N B i)) := by
    obtain ⟨v,hv⟩ := hTne
    refine Finset.mem_image.mpr ⟨v,hv,?_⟩
    exact (Finset.mem_filter.mp (hES (hT hv))).2
  have hh := hbound E (fun _ => []) u (blockDepth N B i) p₀ hEN
    (hT.trans hEC) (hmassT.trans (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)))
    le_rfl p₀ hparent m hm V (hV.mono (by positivity) hm.le hUW hTP)
  exact hh.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left V hTP))) hm.le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.ProfileBlockBudget
section
namespace OAI
namespace Falconer
theorem exists_even_profile_block_budget {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∀ m : ℕ, 0 < m →
      (((2*B+1:ℕ):ℝ)^(m+1))*(2:ℝ)^(c*(m+1)) ≤
        (2:ℝ)^(ε*((B*m:ℕ):ℝ)) := by
  obtain ⟨B0,hB0,hbudget⟩ := dyadic_quadratic_loss (half_pos hε)
    (show 0 ≤ 3*(2:ℝ)^c by positivity)
  let B := 2*B0
  have hB : 0 < B := by dsimp [B]; omega
  have hBge : B0 ≤ B := by dsimp [B]; omega
  have hbase : ((2*B+1:ℕ):ℝ)*(2:ℝ)^c ≤ (2:ℝ)^((ε/2)*(B:ℝ)) := by
    have hh := hbudget B hBge
    have hdom : ((2*B+1:ℕ):ℝ) ≤ 3*((B:ℝ)+1)^2 := by
      push_cast
      nlinarith only [sq_nonneg (B:ℝ),Nat.cast_nonneg (α := ℝ) B]
    calc
      _ ≤ (3*((B:ℝ)+1)^2)*(2:ℝ)^c := mul_le_mul_of_nonneg_right hdom (by positivity)
      _ = (3*(2:ℝ)^c)*((B:ℝ)+1)^2 := by ring
      _ ≤ Real.exp ((ε/2)*(B:ℝ)*Real.log 2) := hh
      _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; congr 1; ring
  refine ⟨B,hB,⟨B0,by dsimp [B]; omega⟩,?_⟩
  intro m hm
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlength : (ε/2)*(B:ℝ)*(m+1:ℕ) ≤ ε*((B*m:ℕ):ℝ) := by
    push_cast
    have hh := mul_le_mul_of_nonneg_left (show (m:ℝ)+1 ≤ 2*(m:ℝ) by linarith only [hmR])
      (show 0 ≤ (ε/2)*(B:ℝ) by positivity)
    nlinarith only [hh]
  calc
    _ = (((2*B+1:ℕ):ℝ)*(2:ℝ)^c)^(m+1) := by rw [mul_pow,pow_mul]
    _ ≤ ((2:ℝ)^((ε/2)*(B:ℝ)))^(m+1) := pow_le_pow_left₀ (by positivity) hbase _
    _ = (2:ℝ)^((ε/2)*(B:ℝ)*(m+1:ℕ)) :=
      (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlength
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileStepBudget
section
namespace OAI
namespace Falconer
noncomputable def profileStepBudget (H G W : ℝ) : ℝ := 1024*W^2*H^3*G
theorem profile_retention_cost_le {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H)
    {i j K : ℕ} (hi : i ≤ K) (hj : j ≤ K) (B : ℕ) :
    (W*(2:ℝ)^(2*i))*((H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K) ≤
      W*H*((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) := by
  calc
    _ = W*H*((2:ℝ)^(2*i+j)*((2*B+1:ℕ):ℝ)^K) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega : 2*i+j ≤ 3*K)) (by positivity))
      (mul_nonneg hW hH)
theorem profile_step_budget_bounds {H G W : ℝ} (hH : 1 ≤ H) (hG : 1 ≤ G) (hW : 1 ≤ W) :
    W ≤ profileStepBudget H G W ∧ 4*H ≤ profileStepBudget H G W ∧
      280*W*H^3 ≤ profileStepBudget H G W ∧
      672*W^2*H^3 ≤ profileStepBudget H G W ∧
      32*W*H^3 ≤ profileStepBudget H G W ∧
      W*(20*H^2)*G ≤ profileStepBudget H G W ∧
      W*(16*W*H^3)*G ≤ profileStepBudget H G W := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hW2 : W ≤ W^2 := by nlinarith only [hW]
  have hH2 : H^2 ≤ H^3 := by nlinarith only [sq_nonneg H,mul_le_mul_of_nonneg_left hH (sq_nonneg H)]
  have hH3 : 1 ≤ H^3 := one_le_pow₀ hH
  have hW21 : 1 ≤ W^2 := one_le_pow₀ hW
  have hHH3 : H ≤ H^3 := (show H ≤ H^2 by nlinarith only [hH]).trans hH2
  have hcore : W^2*H^3 ≤ profileStepBudget H G W := by
    dsimp [profileStepBudget]
    calc
      _ ≤ 1024*(W^2*H^3) := by nlinarith only [mul_nonneg (sq_nonneg W) (pow_nonneg hH0 3)]
      _ ≤ _ := by
        exact (le_of_eq (by ring)).trans ((le_mul_of_one_le_right (show 0 ≤ 1024*(W^2*H^3) by positivity) hG).trans_eq (by ring))
  have bound {c : ℝ} (_hc : 0 ≤ c) (hc' : c ≤ 1024) :
      c*W^2*H^3*G ≤ profileStepBudget H G W := by
    dsimp [profileStepBudget]
    gcongr
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hW2.trans (le_mul_of_one_le_right (sq_nonneg W) hH3)).trans hcore
  · calc
      4*H ≤ 4*W^2*H^3*G := by
        calc
          _ ≤ 4*W^2*H^3 := by
            calc
              _ ≤ 4*H^3 := mul_le_mul_of_nonneg_left hHH3 (by norm_num)
              _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hW21 (pow_nonneg hH0 3)]
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hG
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · calc
      _ ≤ 280*W^2*H^3 := by gcongr
      _ ≤ 280*W^2*H^3*G := le_mul_of_one_le_right (by positivity) hG
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · exact (le_mul_of_one_le_right (by positivity) hG).trans
      (bound (c := 672) (by norm_num) (by norm_num))
  · calc
      _ ≤ 32*W^2*H^3 := by gcongr
      _ ≤ 32*W^2*H^3*G := le_mul_of_one_le_right (by positivity) hG
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · calc
      _ = 20*W*H^2*G := by ring
      _ ≤ 20*W^2*H^3*G := by gcongr
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · calc
      _ = 16*W^2*H^3*G := by ring
      _ ≤ _ := bound (by norm_num) (by norm_num)
theorem profile_label_cost_one_le (B K : ℕ) :
    1 ≤ (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (by norm_num)
  · apply one_le_pow₀
    exact_mod_cast (show 1 ≤ 2*B+1 by omega)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.BudgetedEndpointProduct
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
open scoped Classical
theorem quarter_endpoint_budgeted_scale_product {N a b c : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (Q : DyadicCube 2) (hQ : Q.side = 1)
    (C : Finset (CellPath 2)) (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N)
    (p₀ : CellPath 2) (hp₀ : p₀ ∈ C.image (List.take a))
    {s W m : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hW : 1 ≤ W) (hm : 0 < m)
    (V : Space 2 → Finset (Space 2))
    (hV : QuarterPencilData (1/(2:ℝ)^(b-a+2)) s W m (quarterEndpointSet Q C a b p₀) V) :
    let H : ℝ := (4*(N+2)+11:ℕ)
    let U0 := profileStepBudget H 1 W
    let P := quarterEndpointSet Q C a b p₀
    let D := quarterEndpointSet Q C a c p₀
    ∃ R ⊆ D, R.Nonempty ∧ (D.card:ℝ) ≤ (20*H^2)*(R.card:ℝ) ∧
      ∃ m₀ : ℝ, 0 < m₀ ∧ ∃ U : Space 2 → Finset (Space 2),
        QuarterPencilData (1/(2:ℝ)^(c-a+2)) s U0 m₀ R U ∧
        ∀ r ∈ prefixChildren C a c p₀, quarterEndpointPoint Q a p₀ r ∈ R →
          ∃ P' ⊆ quarterEndpointSet Q C c b r, P'.Nonempty ∧
            ((quarterEndpointSet Q C c b r).card:ℝ) ≤ (16*W*H^3)*(P'.card:ℝ) ∧
            ∃ m₁ : ℝ, 0 < m₁ ∧ ∃ T : Space 2 → Finset (Space 2),
              QuarterPencilData (1/(2:ℝ)^(b-c+2)) s U0 m₁ P' T ∧
              (((R.biUnion U).card:ℝ)/m₀)*(((P'.biUnion T).card:ℝ)/m₁) ≤
                (43264*H^4)*(((P.biUnion V).card:ℝ)/m) := by
  let H : ℝ := (4*(N+2)+11:ℕ)
  let P := quarterEndpointSet Q C a b p₀
  let Jv := Nat.log 2 (∑ x ∈ P, (V x).card)+1
  let Jg := Nat.log 2 (P.biUnion V).card+1
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hδ : 0 ≤ 1/(2:ℝ)^(b-a+2) := by positivity
  obtain ⟨_,hchart,hsep⟩ := quarterEndpointSet_geometry Q hQ C hC (hac.trans hcb) hbN p₀
  have hmesh : 1/(2:ℝ)^(N+2) ≤ 1/(2:ℝ)^(b-a+2) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlogs := separated_pencil_configuration_logs (N+2) P V
    (fun x hx => ⟨(hchart x hx).1.trans (by norm_num),(hchart x hx).2.trans (by norm_num)⟩)
    (fun x hx y hy hxy => hmesh.trans (hsep x hx y hy hxy))
    (fun x hx => ⟨(hV x hx).2.2.1,
      fun u hu v hv huv => hmesh.trans ((hV x hx).2.2.2.1 u hu v hv huv)⟩)
  have hJvH : (Jv:ℝ) ≤ H := by dsimp [Jv,H]; exact_mod_cast hlogs.1
  have hJgH : (Jg:ℝ) ≤ H := by dsimp [Jg,H]; exact_mod_cast hlogs.2
  have hJv : 0 < (Jv:ℝ) := by dsimp [Jv]; positivity
  have hJg : 0 < (Jg:ℝ) := by dsimp [Jg]; positivity
  have hball : ∀ r ∈ prefixChildren C a c p₀,
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-c+2)) 0 1 (quarterEndpointSet Q C c b r) := by
    intro r hr z ρ hρ hρ1
    simp only [Real.rpow_zero,mul_one,one_mul]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  obtain ⟨L,E,F,w,hL,hLb,hE,hF,hw,R,hRD,hR,hRcount,U,hU,hcells⟩ :=
    quarter_endpoint_scale_product hac hcb Q hQ C hC hbN p₀ hp₀ hs hW
      (by norm_num) hm (mul_pos (zero_lt_one.trans_le hW) hm) hball V
      (fun x hx => ⟨(hV x hx).1,(hV x hx).2.1,(hV x hx).2.2.2.2.1,(hV x hx).2.2.2.2.2⟩)
  have hE0 : 0 < E := by rw [hE]; positivity
  have hFE : F = 2*E*W := by rw [hF]; field_simp
  obtain ⟨hLH,_,_,hcoarse,hfine,hpoint,hratio,hprod⟩ :=
    uniform_scale_cost_bounds hJv.le hJg.le (zero_le_one.trans hH) hJvH hJgH hL.le hLb hE hFE
      hW0 (by norm_num : (0:ℝ) ≤ 1) hW0 hs1
  obtain ⟨_,hsizeC,hballC,hballF,hsizeF,_,_⟩ := profile_step_budget_bounds (G := 1) hH (by norm_num) hW
  have hpoint' : F*(Jg:ℝ) ≤ 16*W*H^3 := by simpa only [one_mul,mul_one] using hpoint
  have hfine' : 2*(((W*F)*3^s)*7^s)*(Jg:ℝ) ≤ 672*W^2*H^3 := by
    exact (le_of_eq (by ring)).trans (hfine.trans_eq (by ring))
  let m₀ := w/(2*(Jg:ℝ))
  have hm₀ : 0 < m₀ := by dsimp [m₀]; positivity
  have hratioC : 2*w ≤ profileStepBudget H 1 W*m₀ := by
    apply (div_le_iff₀ hm₀).mp
    rw [coarse_pencil_size_ratio hw hJg]
    exact (mul_le_mul_of_nonneg_left hJgH (by norm_num)).trans hsizeC
  refine ⟨R,hRD,hR,hRcount.trans (mul_le_mul_of_nonneg_right hLH (Nat.cast_nonneg _)),
    m₀,hm₀,U,?_,?_⟩
  · intro z hz
    obtain ⟨hlo,hhi,hch,hsp,hb,hinc⟩ := hU z hz
    exact ⟨hlo,hhi.trans hratioC,hch,hsp,
      normalizedFiniteBallBound_mono_constant (by positivity) (hcoarse.trans hballC) hb,hinc⟩
  · intro r hr hrR
    obtain ⟨j,P',hPsub,hP,hPcount,_,_,_,T,hT,hproduct⟩ := hcells r hr hrR
    let m₁ := (m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j)
    have hm₁ : 0 < m₁ := by dsimp [m₁]; positivity
    have hratioF : (W*m)/(2:ℝ)^j ≤ profileStepBudget H 1 W*m₁ := by
      apply (div_le_iff₀ hm₁).mp
      rw [rescaled_pencil_size_ratio hm hE0 hJg]
      have he : (W*m)/m = W := by field_simp
      rw [he]
      exact hratio.trans hsizeF
    refine ⟨P',hPsub,hP,hPcount.trans
      (mul_le_mul_of_nonneg_right hpoint' (Nat.cast_nonneg _)),m₁,hm₁,T,?_,?_⟩
    · intro x hx
      obtain ⟨_,hch,hsp,hb,hinc,hlo,hhi⟩ := hT x hx
      exact ⟨hlo,hhi.trans hratioF,hch,hsp,
        normalizedFiniteBallBound_mono_constant (by positivity) (hfine'.trans hballF) hb,hinc⟩
    · exact hproduct.trans (mul_le_mul_of_nonneg_right hprod (by positivity))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileScaleInduction
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem profileEndpointBound_split {N B K : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (f : CellPath 2 → List ℕ) (p : CellPath 2)
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) (hi : i ≤ K)
    {s W A D : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hW : 1 ≤ W) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hleft : ProfileEndpointBound N B K L f p Q i k s
      (profileStepBudget (4*(N+2)+11:ℕ) ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) W) A)
    (hright : ProfileEndpointBound N B K L f p Q k j s
      (profileStepBudget (4*(N+2)+11:ℕ) ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) W) D) :
    ProfileEndpointBound N B K L f p Q i j s W (A*D/(43264*((4*(N+2)+11:ℕ):ℝ)^4)) := by
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K
  let W' := profileStepBudget H G W
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hG : 1 ≤ G := profile_label_cost_one_le B K
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hU : profileStepBudget H 1 W ≤ W' := by
    dsimp [W',profileStepBudget]
    gcongr
  obtain ⟨_,_,_,_,_,hcoarseCost,hfineCost⟩ := profile_step_budget_bounds hH hG hW
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  have hSN : S ⊆ cubePaths 2 N := (Finset.filter_subset _ _).trans hL'
  obtain ⟨R,hRD,hR,hRcount,m₀,hm₀,U,hUdata,hcells⟩ :=
    quarter_endpoint_budgeted_scale_product (blockDepth_antitone N B hki)
      (blockDepth_antitone N B hjk) Q hQ S hSN (Nat.sub_le _ _) p₀ hp₀ hs hs1 hW hm V hV
  have hcoarseBudget : (W*(2:ℝ)^(2*i))*
      (((20*H^2)*(2:ℝ)^k)*((2*B+1:ℕ):ℝ)^K) ≤ W' := by
    exact (profile_retention_cost_le hW0 (by positivity) hi (hki.trans hi) B).trans hcoarseCost
  have hleftValue : A ≤ ((R.biUnion U).card:ℝ)/m₀ :=
    profileEndpointBound_retained_subset hL hL' f g p q Q hQ hki hi r₀ hsub
      hW0 (by positivity) hm₀ hmass ha₀ p₀ hp₀ R hR hRD hRcount hcoarseBudget hU hleft U hUdata
  obtain ⟨z,hz⟩ := hR
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp (hRD hz)
  have hrR : quarterEndpointPoint Q (blockDepth N B i) p₀ r ∈ R := by rw [he]; exact hz
  obtain ⟨P',hPsub,hP,hPcount,m₁,hm₁,T,hT,hproduct⟩ := hcells r hr hrR
  have hfineBudget : (W*(2:ℝ)^(2*k))*
      (((16*W*H^3)*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K) ≤ W' := by
    exact (profile_retention_cost_le hW0 (by positivity) (hki.trans hi)
      (hjk.trans (hki.trans hi)) B).trans hfineCost
  have hrightValue : D ≤ ((P'.biUnion T).card:ℝ)/m₁ :=
    profileEndpointBound_retained_subset hL hL' f g p q Q hQ hjk (hki.trans hi) r₀ hsub
      hW0 (by positivity) hm₁ hmass (ha₀.trans (blockDepth_antitone N B hki)) r
      (prefixChildren_mem_image hr) P' hP hPsub hPcount hfineBudget hU hright T hT
  apply (div_le_iff₀ (show 0 < 43264*H^4 by positivity)).2
  calc
    A*D ≤ (((R.biUnion U).card:ℝ)/m₀)*(((P'.biUnion T).card:ℝ)/m₁) :=
      mul_le_mul hleftValue hrightValue hD (hA.trans hleftValue)
    _ ≤ (43264*H^4)*(((Z.biUnion V).card:ℝ)/m) := hproduct
    _ = _ := mul_comm _ _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileIntervalChain
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
noncomputable def profileBudgetSequence (H G W : ℝ) : ℕ → ℝ
  | 0 => W
  | n+1 => profileStepBudget H G (profileBudgetSequence H G W n)
theorem profileBudgetSequence_one_le {H G W : ℝ}
    (hH : 1 ≤ H) (hG : 1 ≤ G) (hW : 1 ≤ W) (n : ℕ) :
    1 ≤ profileBudgetSequence H G W n := by
  induction n with
  | zero => exact hW
  | succ n ih => exact ih.trans (profile_step_budget_bounds hH hG ih).1
theorem profileBudgetSequence_monotone {H G W : ℝ}
    (hH : 1 ≤ H) (hG : 1 ≤ G) (hW : 1 ≤ W) :
    Monotone (profileBudgetSequence H G W) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (profile_step_budget_bounds hH hG (profileBudgetSequence_one_le hH hG hW n)).1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.OrderedEndpointIntervals
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
def OrderedBlockIntervals (i j : ℕ) : List (ℕ × ℕ) → Prop
  | [] => j ≤ i
  | (a,b)::R => a ≤ i ∧ b ≤ a ∧ OrderedBlockIntervals b j R
theorem OrderedBlockIntervals.end_le {i j : ℕ} {R : List (ℕ × ℕ)}
    (h : OrderedBlockIntervals i j R) : j ≤ i := by
  induction R generalizing i with
  | nil => exact h
  | cons c R ih => exact (ih h.2.2).trans (h.2.1.trans h.1)
theorem profileEndpointBound_ordered_intervals {N B K : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (f : CellPath 2 → List ℕ) (p : CellPath 2)
    (Q : DyadicCube 2) (hQ : Q.side = 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (R : List (ℕ × ℕ)) (i j : ℕ) (hR : OrderedBlockIntervals i j R) (hi : i ≤ K)
    (F : ℕ × ℕ → ℝ) (hF : ∀ c ∈ R, 0 ≤ F c)
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k) (hWmono : Monotone W)
    (hWstep : ∀ k, W (k+1) = profileStepBudget (4*(N+2)+11:ℕ)
      ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) (W k))
    (hbase : ∀ c ∈ R, ProfileEndpointBound N B K L f p Q c.1 c.2 s (W (2*R.length)) (F c)) :
    ProfileEndpointBound N B K L f p Q i j s (W 0)
      ((R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length)) := by
  induction R generalizing i W with
  | nil => simpa using profileEndpointBound_trivial N B K L f p Q i j s (W 0)
  | cons c R ih =>
    obtain ⟨hci,hcc,hrest⟩ := hR
    have hcK : c.1 ≤ K := hci.trans hi
    have hdK : c.2 ≤ K := hcc.trans hcK
    have hhead := (hbase c (by simp)).mono_budget
      (hWmono (show 2 ≤ 2*(c::R).length by simp))
    have htail := ih c.2 hrest hdK (fun c hc => hF c (by simp [hc]))
      (fun k => W (k+2)) (fun k => hW (k+2))
      (fun a b hab => hWmono (Nat.add_le_add_right hab 2))
      (fun k => by simpa only [Nat.add_assoc] using hWstep (k+2)) (by
        intro d hd
        have hh := hbase d (by simp [hd])
        exact hh)
    have htail0 : 0 ≤ (R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length) := by
      apply div_nonneg
      · apply List.prod_nonneg
        intro x hx
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
        exact hF d (by simp [hd])
      · positivity
    have hFc : 0 ≤ F c := hF c (by simp)
    rw [hWstep 1] at hhead htail
    have hmid := profileEndpointBound_split hL f p Q hQ hrest.end_le hcc hcK
      hs hs1 (hW 1) hFc htail0 hhead htail
    have hmid0 : 0 ≤ F c*((R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length))/
        (43264*((4*(N+2)+11:ℕ):ℝ)^4) := by positivity
    have hgap := profileEndpointBound_trivial N B K L f p Q i c.1 s (W 1)
    rw [hWstep 0] at hgap hmid
    have hh := profileEndpointBound_split hL f p Q hQ (hrest.end_le.trans hcc) hci hi
      hs hs1 (hW 0) (by norm_num : (0:ℝ) ≤ 1) hmid0 hgap hmid
    have he : 1*(F c*((R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length))/
        (43264*((4*(N+2)+11:ℕ):ℝ)^4))/(43264*((4*(N+2)+11:ℕ):ℝ)^4) =
        (((c::R).map F).prod)/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*(c::R).length) := by
      rw [List.map_cons,List.prod_cons,List.length_cons,
        show 2*(R.length+1) = 2*R.length+2 by omega,pow_add]
      ring
    simpa only [he] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RoundedBlockIntervals
section
namespace OAI
namespace Falconer
open Regularization
theorem OrderedBlockIntervals.of_pairwise {i j : ℕ} {R : List (ℕ × ℕ)}
    (hji : j ≤ i) (hp : R.Pairwise (fun c d => d.1 ≤ c.2))
    (hb : ∀ c ∈ R, j ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ i) :
    OrderedBlockIntervals i j R := by
  induction R generalizing i with
  | nil => exact hji
  | cons c R ih =>
    have hh := hb c (by simp)
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hp
    refine ⟨hh.2.2,hh.2.1,ih hh.1 htail ?_⟩
    intro d hd
    have hd' := hb d (by simp [hd])
    exact ⟨hd'.1,hd'.2.1,hhead d hd⟩
theorem normalized_blockDepth_le_imp {m B i j : ℕ} (hm : 0 < m) (hB : 0 < B)
    (hi : i ≤ m) (hj : j ≤ m)
    (h : (blockDepth (m*B) B i:ℝ)/(m*B:ℕ) ≤ (blockDepth (m*B) B j:ℝ)/(m*B:ℕ)) :
    j ≤ i := by
  have hN : (0:ℝ) < (m*B:ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hm hB)
  have hh := (div_le_div_iff_of_pos_right hN).mp h
  have hiB : i*B ≤ m*B := Nat.mul_le_mul_right B hi
  have hjB : j*B ≤ m*B := Nat.mul_le_mul_right B hj
  simp only [blockDepth,Nat.cast_sub hiB,Nat.cast_sub hjB,Nat.cast_mul] at hh
  have hB' : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hji : (j:ℝ) ≤ i := by nlinarith only [hh,hB']
  exact_mod_cast hji
theorem exists_rounded_block_interval_map {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (S : List (ℝ × ℝ))
    (hbound : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+c.2 ≤ 1)
    (hpos : ∀ c ∈ S, 0 < (innerProfileCell m c).2)
    (hordered : (S.map (innerProfileCell m)).Pairwise (fun c d => c.1+c.2 ≤ d.1)) :
    ∃ I : (ℝ × ℝ) → (ℕ × ℕ),
      (∀ c ∈ S, (I c).2 < (I c).1 ∧ (I c).1 ≤ m ∧
        (innerProfileCell m c).1 = (blockDepth (m*B) B (I c).1:ℝ)/(m*B:ℕ) ∧
        (innerProfileCell m c).1+(innerProfileCell m c).2 =
          (blockDepth (m*B) B (I c).2:ℝ)/(m*B:ℕ)) ∧
      (S.map I).Pairwise (fun c d => d.1 ≤ c.2) ∧ OrderedBlockIntervals m 0 (S.map I) := by
  classical
  have hex (c : ℝ × ℝ) (hc : c ∈ S) : ∃ r : ℕ × ℕ,
      r.2 < r.1 ∧ r.1 ≤ m ∧
      (innerProfileCell m c).1 = (blockDepth (m*B) B r.1:ℝ)/(m*B:ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B r.2:ℝ)/(m*B:ℕ) := by
    obtain ⟨i,j,hji,hi,ha,hb⟩ := innerProfileCell_block_endpoints hm hB c
      (hbound c hc).1 (hbound c hc).2 (hpos c hc)
    exact ⟨(i,j),hji,hi,ha,hb⟩
  let I := fun c => if hc : c ∈ S then Classical.choose (hex c hc) else (0,0)
  have hI (c : ℝ × ℝ) (hc : c ∈ S) :
      (I c).2 < (I c).1 ∧ (I c).1 ≤ m ∧
      (innerProfileCell m c).1 = (blockDepth (m*B) B (I c).1:ℝ)/(m*B:ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B (I c).2:ℝ)/(m*B:ℕ) := by
    simpa only [I,dif_pos hc] using Classical.choose_spec (hex c hc)
  have hp : (S.map I).Pairwise (fun c d => d.1 ≤ c.2) := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp hordered).imp_of_mem
    intro c d hc hd hcd
    have hc' := hI c hc
    have hd' := hI d hd
    rw [hc'.2.2.2,hd'.2.2.1] at hcd
    exact normalized_blockDepth_le_imp hm hB (hc'.1.le.trans hc'.2.1) hd'.2.1 hcd
  refine ⟨I,hI,hp,OrderedBlockIntervals.of_pairwise (Nat.zero_le _) hp ?_⟩
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact ⟨Nat.zero_le _,(hI c hc).1.le,(hI c hc).2.1⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockIntervalLengths
section
namespace OAI
namespace Falconer
open Regularization
theorem exists_half_block_length {m B i j : ℕ} (hB : Even B) :
    ∃ n : ℕ, blockDepth (m*B) B j-blockDepth (m*B) B i = 2*n := by
  have sub_even {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a-b) := by
    rcases le_total b a with h | h
    · exact (Nat.even_sub h).2 ⟨fun _ => hb,fun _ => ha⟩
    · simp [Nat.sub_eq_zero_of_le h]
  have hN : Even (m*B) := hB.mul_left m
  have hi : Even (blockDepth (m*B) B i) := by
    dsimp [blockDepth]
    exact sub_even hN (hB.mul_left i)
  have hj : Even (blockDepth (m*B) B j) := by
    dsimp [blockDepth]
    exact sub_even hN (hB.mul_left j)
  obtain ⟨n,hn⟩ := sub_even hj hi
  exact ⟨n,by omega⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileChordBounds
section
namespace OAI
namespace Falconer
open Set
theorem scaled_intervalSecantError (g : ℝ → ℝ) {N : ℝ} (hN : N ≠ 0)
    (a b x : ℝ) :
    N*intervalSecantError (fun t => g (N*t)) (a/N) ((b-a)/N) (x/N) =
      N*(g x-g a)-intervalSecantSlope (fun t => g (N*t)) (a/N) ((b-a)/N)*(x-a) := by
  unfold intervalSecantError
  dsimp only
  rw [mul_div_cancel₀ _ hN,mul_div_cancel₀ _ hN]
  field_simp
theorem normalized_chord_lower (g : ℝ → ℝ) {N : ℝ} (hN : 0 < N)
    {a b x s ε : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (hs : s ≤ intervalSecantSlope (fun t => g (N*t)) (a/N) ((b-a)/N))
    (herr : ∀ t ∈ Icc (a/N) (b/N), -ε*((b-a)/N) ≤
      intervalSecantError (fun u => g (N*u)) (a/N) ((b-a)/N) t) :
    s*(x-a)-ε*(b-a) ≤ N*(g x-g a) := by
  have hx' : x/N ∈ Icc (a/N) (b/N) :=
    ⟨(div_le_div_iff_of_pos_right hN).2 hx.1,(div_le_div_iff_of_pos_right hN).2 hx.2⟩
  have he := mul_le_mul_of_nonneg_left (herr _ hx') hN.le
  rw [scaled_intervalSecantError g hN.ne'] at he
  have hcancel : N*(-ε*((b-a)/N)) = -ε*(b-a) := by field_simp
  rw [hcancel] at he
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx.1)
  linarith
theorem normalized_chord_upper (g : ℝ → ℝ) {N : ℝ} (hN : 0 < N)
    {a b x s ε : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (hs : intervalSecantSlope (fun t => g (N*t)) (a/N) ((b-a)/N) ≤ s)
    (herr : ∀ t ∈ Icc (a/N) (b/N),
      intervalSecantError (fun u => g (N*u)) (a/N) ((b-a)/N) t ≤ ε*((b-a)/N)) :
    N*(g x-g a) ≤ s*(x-a)+ε*(b-a) := by
  have hx' : x/N ∈ Icc (a/N) (b/N) :=
    ⟨(div_le_div_iff_of_pos_right hN).2 hx.1,(div_le_div_iff_of_pos_right hN).2 hx.2⟩
  have he := mul_le_mul_of_nonneg_left (herr _ hx') hN.le
  rw [scaled_intervalSecantError g hN.ne'] at he
  have hcancel : N*(ε*((b-a)/N)) = ε*(b-a) := by field_simp
  rw [hcancel] at he
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx.1)
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.OrderedProfilePower
section
namespace OAI
namespace Falconer
open Regularization
theorem list_prod_two_rpow {α : Type*} (S : List α) (e : α → ℝ) :
    (S.map fun c => (2:ℝ)^(e c)).prod = (2:ℝ)^((S.map e).sum) := by
  induction S with
  | nil => simp
  | cons c S ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih]
    exact (Real.rpow_add (by norm_num) _ _).symm
theorem profileEndpointBound_ordered_power {N B K : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (f : CellPath 2 → List ℕ) (p : CellPath 2)
    (Q : DyadicCube 2) (hQ : Q.side = 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (R : List (ℕ × ℕ)) (i j : ℕ) (hR : OrderedBlockIntervals i j R) (hi : i ≤ K)
    (e : ℕ × ℕ → ℝ) (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k) (hWmono : Monotone W)
    (hWstep : ∀ k, W (k+1) = profileStepBudget (4*(N+2)+11:ℕ)
      ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) (W k))
    (hbase : ∀ c ∈ R, ProfileEndpointBound N B K L f p Q c.1 c.2 s (W (2*R.length)) ((2:ℝ)^(e c)))
    {target loss : ℝ} (hgain : target+loss ≤ (R.map e).sum)
    (hcost : (43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length) ≤ (2:ℝ)^loss) :
    ProfileEndpointBound N B K L f p Q i j s (W 0) ((2:ℝ)^target) := by
  have hh := profileEndpointBound_ordered_intervals hL f p Q hQ hs hs1 R i j hR hi
    (fun c => (2:ℝ)^(e c)) (fun _ _ => by positivity) W hW hWmono hWstep hbase
  apply hh.mono_value
  apply (le_div_iff₀ (show 0 < (43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length) by positivity)).2
  calc
    _ ≤ (2:ℝ)^target*(2:ℝ)^loss := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (2:ℝ)^(target+loss) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2:ℝ)^((R.map e).sum) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgain
    _ = _ := (list_prod_two_rpow R e).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileHighMass
section
namespace OAI
namespace Falconer
open Set
noncomputable def profileHighLength (f : ℝ → ℝ) (u : ℝ) (S : List (ℝ × ℝ)) : ℝ :=
  ((S.filter fun c => u ≤ intervalSecantSlope f c.1 c.2).map Prod.snd).sum
private theorem profileHighLength_cons (f : ℝ → ℝ) (u : ℝ) (c : ℝ × ℝ)
    (S : List (ℝ × ℝ)) :
    profileHighLength f u (c::S) =
      (if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0)+profileHighLength f u S := by
  by_cases hc : u ≤ intervalSecantSlope f c.1 c.2 <;> simp [profileHighLength,hc]
theorem profile_increment_le_high_length {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (u : ℝ) (S : List (ℝ × ℝ)) (hpos : ∀ c ∈ S, 0 < c.2) :
    (S.map (fun c => f (c.1+c.2)-f c.1)).sum ≤
      u*(S.map Prod.snd).sum+(2-u)*profileHighLength f u S := by
  induction S with
  | nil => simp [profileHighLength]
  | cons c S ih =>
    have hp := hpos c (by simp)
    have ht := ih (fun d hd => hpos d (by simp [hd]))
    have he : f (c.1+c.2)-f c.1 = intervalSecantSlope f c.1 c.2*c.2 := by
      unfold intervalSecantSlope
      rw [div_mul_cancel₀ _ hp.ne']
    have hbound := (le_abs_self (intervalSecantSlope f c.1 c.2)).trans
      (intervalSecantSlope_abs_le hf c.1 hp)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,profileHighLength_cons]
    by_cases hc : u ≤ intervalSecantSlope f c.1 c.2
    · rw [if_pos hc]
      have hm := mul_le_mul_of_nonneg_right hbound hp.le
      rw [← he] at hm
      nlinarith
    · rw [if_neg hc]
      have hm := mul_le_mul_of_nonneg_right (le_of_not_ge hc) hp.le
      rw [← he] at hm
      nlinarith
theorem structured_profile_high_length_lower {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {r θ s u t m κ ε : ℝ} (hr : 0 < r) (hm : 0 < m) (hu : 0 ≤ u)
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f r θ s m S)
    (hf0 : f 0 = 0) (hfm : t*m-ε*m ≤ f m)
    (hcover : m*(1-κ) ≤ (S.map Prod.snd).sum) :
    (t-u-ε-2*κ)*m ≤ (2-u)*profileHighLength f u S := by
  have hb : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+c.2 ≤ m ∧ 0 ≤ c.2 := by
    intro c hc
    have h := hS.bounds c hc
    exact ⟨h.1,h.2.1,hr.le.trans h.2.2⟩
  have hlen := ordered_interval_length_le hm.le hS.ordered hb
  have hinc := ordered_profile_increment_lower hf hm.le hS.ordered hb
  have hup := profile_increment_le_high_length hf u S (by
    intro c hc
    exact hr.trans_le (hS.bounds c hc).2.2)
  rw [hf0,sub_zero] at hinc
  have hw := mul_le_mul_of_nonneg_left hlen hu
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RoundedHighProfile
section
namespace OAI
namespace Falconer
theorem profileHighLength_eq_sum (f : ℝ → ℝ) (u : ℝ) (S : List (ℝ × ℝ)) :
    profileHighLength f u S =
      (S.map fun c => if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0).sum := by
  induction S with
  | nil => simp [profileHighLength]
  | cons c S ih =>
    by_cases hc : u ≤ intervalSecantSlope f c.1 c.2 <;>
      simp [profileHighLength,hc,← ih]
theorem rounded_profile_high_length_lower {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) (hmesh : 2/(n:ℝ) ≤ τ/2)
    (S : List (ℝ × ℝ)) (hmin : ∀ c ∈ S, τ ≤ c.2) (u : ℝ) :
    profileHighLength f u S-(2/(n:ℝ))*(S.length:ℝ) ≤
      profileHighLength f (u-16/((n:ℝ)*τ)) (S.map (innerProfileCell n)) := by
  have hpoint (c : ℝ × ℝ) (hc : c ∈ S) :
      (if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0)-2/(n:ℝ) ≤
        if u-16/((n:ℝ)*τ) ≤ intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2
          then (innerProfileCell n c).2 else 0 := by
    have hslope := (abs_le.mp (rounded_profile_uniform_slope hf hn hτ hmesh c (hmin c hc))).1
    have hlength := (innerProfileCell_length_bounds hn c).1
    have hpos : 0 < (innerProfileCell n c).2 := by
      have hh := hmin c hc
      linarith
    by_cases hu : u ≤ intervalSecantSlope f c.1 c.2
    · have hu' : u-16/((n:ℝ)*τ) ≤
          intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2 := by linarith
      simpa only [if_pos hu,if_pos hu'] using hlength
    · rw [if_neg hu]
      split_ifs <;> have hnonneg : (0:ℝ) ≤ 2/(n:ℝ) := by positivity
      all_goals linarith
  rw [profileHighLength_eq_sum,profileHighLength_eq_sum,List.map_map]
  induction S with
  | nil => simp
  | cons c S ih =>
    have hh := hpoint c (by simp)
    have ht := ih (fun d hd => hmin d (by simp [hd])) (fun d hd => hpoint d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,Function.comp_apply]
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileGainAccounting
section
namespace OAI
namespace Falconer
open scoped Classical
noncomputable def profileGainExponent (f : ℝ → ℝ) (u s η a loss N : ℝ)
    (c : ℝ × ℝ) : ℝ :=
  N*((s-a)*c.2+η*(if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0)-loss)
theorem profile_gain_exponent_sum (S : List (ℝ × ℝ)) (f : ℝ → ℝ) (u s η a loss N : ℝ) :
    (S.map (profileGainExponent f u s η a loss N)).sum =
      N*((s-a)*(S.map Prod.snd).sum+η*profileHighLength f u S-loss*(S.length:ℝ)) := by
  rw [profileHighLength_eq_sum]
  induction S with
  | nil => simp
  | cons c S ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [ih]
    dsimp [profileGainExponent]
    ring
theorem profile_gain_exponent_lower (S : List (ℝ × ℝ)) (f : ℝ → ℝ)
    {u s η a loss N κ h J target : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s)
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hloss : 0 ≤ loss)
    (hcover : 1-κ ≤ (S.map Prod.snd).sum) (hlength : (S.map Prod.snd).sum ≤ 1)
    (hhigh : h ≤ profileHighLength f u S) (hcount : (S.length:ℝ) ≤ J)
    (hgap : target ≤ s*(1-κ)+η*h-a-loss*J) :
    target*N ≤ (S.map (profileGainExponent f u s η a loss N)).sum := by
  rw [profile_gain_exponent_sum]
  have hbase := mul_le_mul_of_nonneg_left hcover hs
  have herror := mul_le_mul_of_nonneg_left hlength ha
  have hbonus := mul_le_mul_of_nonneg_left hhigh hη
  have htotal := mul_le_mul_of_nonneg_left hcount hloss
  have hsum : target ≤ (s-a)*(S.map Prod.snd).sum+
      η*profileHighLength f u S-loss*(S.length:ℝ) := by
    nlinarith only [hgap,hbase,herror,hbonus,htotal]
  simpa only [mul_comm N] using mul_le_mul_of_nonneg_right hsum hN
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockProfileCells
section
namespace OAI
namespace Falconer
open Set Regularization
noncomputable def blockProfileCell (N B : ℕ) (r : ℕ × ℕ) : ℝ × ℝ :=
  ((blockDepth N B r.1:ℝ)/N,
    ((blockDepth N B r.2:ℝ)-(blockDepth N B r.1:ℝ))/N)
theorem blockProfileCell_eq_of_endpoints {N B : ℕ} {r : ℕ × ℕ} {c : ℝ × ℝ}
    (ha : c.1 = (blockDepth N B r.1:ℝ)/N)
    (hb : c.1+c.2 = (blockDepth N B r.2:ℝ)/N) : c = blockProfileCell N B r := by
  apply Prod.ext ha
  change c.2 = ((blockDepth N B r.2:ℝ)-(blockDepth N B r.1:ℝ))/N
  calc
    c.2 = (blockDepth N B r.2:ℝ)/N-(blockDepth N B r.1:ℝ)/N := by linarith only [ha,hb]
    _ = _ := by ring
theorem rounded_block_gain_sum {m B : ℕ} (S : List (ℝ × ℝ))
    (I : (ℝ × ℝ) → (ℕ × ℕ))
    (hI : ∀ c ∈ S,
      (innerProfileCell m c).1 = (blockDepth (m*B) B (I c).1:ℝ)/(m*B:ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B (I c).2:ℝ)/(m*B:ℕ))
    (g : ℝ → ℝ) (u s η a loss N : ℝ) :
    ((S.map I).map fun r => profileGainExponent g u s η a loss N (blockProfileCell (m*B) B r)).sum =
      ((S.map (innerProfileCell m)).map (profileGainExponent g u s η a loss N)).sum := by
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  dsimp only [Function.comp_apply]
  rw [blockProfileCell_eq_of_endpoints (hI c hc).1 (hI c hc).2]
theorem blockProfileCell_chord_lower (g : ℝ → ℝ) {N B i j : ℕ} (hN : 0 < N)
    {s ε : ℝ}
    (hs : s ≤ intervalSecantSlope (fun x => g ((N:ℝ)*x))
      (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2)
    (herr : ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
        ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
      -ε*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError (fun u => g ((N:ℝ)*u))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x) :
    ∀ k, j ≤ k → k ≤ i →
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-
        ε*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) ≤
          (N:ℝ)*(g (blockDepth N B k)-g (blockDepth N B i)) := by
  intro k hjk hki
  apply normalized_chord_lower g (Nat.cast_pos.mpr hN)
    ⟨Nat.cast_le.mpr (blockDepth_antitone N B hki),
      Nat.cast_le.mpr (blockDepth_antitone N B hjk)⟩ hs
  intro x hx
  apply herr x
  change (blockDepth N B i:ℝ)/N ≤ x ∧
    x ≤ (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N
  rw [show (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N =
    (blockDepth N B j:ℝ)/N by ring]
  exact hx
theorem blockProfileCell_chord_upper (g : ℝ → ℝ) {N B i j : ℕ} (hN : 0 < N)
    {s ε : ℝ}
    (hs : intervalSecantSlope (fun x => g ((N:ℝ)*x))
      (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 ≤ s)
    (herr : ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
        ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
      intervalSecantError (fun u => g ((N:ℝ)*u))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x ≤
          ε*(blockProfileCell N B (i,j)).2) :
    ∀ k, j ≤ k → k ≤ i →
      (N:ℝ)*(g (blockDepth N B k)-g (blockDepth N B i)) ≤
        s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+
          ε*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) := by
  intro k hjk hki
  apply normalized_chord_upper g (Nat.cast_pos.mpr hN)
    ⟨Nat.cast_le.mpr (blockDepth_antitone N B hki),
      Nat.cast_le.mpr (blockDepth_antitone N B hjk)⟩ hs
  intro x hx
  apply herr x
  change (blockDepth N B i:ℝ)/N ≤ x ∧
    x ≤ (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N
  rw [show (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N =
    (blockDepth N B j:ℝ)/N by ring]
  exact hx
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileNormalBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem profileEndpointBound_normal {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s A W : ℝ}
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hW : 1 ≤ W)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))) :
    let D := blockDepth N B j-blockDepth N B i+2
    let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(W*(2:ℝ)^(2*i+2*j))
    let H := max 1 (max W ((max 1 C)*4^s))
    ProfileEndpointBound N B K L f p Q i j s W
      ((1/(2:ℝ)^D)^(-s)/(W*H*80^s*(1+H*planarCriticalConstant D s))) := by
  let D := blockDepth N B j-blockDepth N B i+2
  let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(W*(2:ℝ)^(2*i+2*j))
  let H := max 1 (max W ((max 1 C)*4^s))
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcrit : 0 ≤ planarCriticalConstant D s := by unfold planarCriticalConstant; positivity
  have hcost : 0 < W*H*80^s*(1+H*planarCriticalConstant D s) := by positivity
  dsimp only
  intro L' g q a₀ r₀ hL' C₀ S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  have hh := blockClass_parent_quarter_normal_ratio hN hL hL' B f g K p q r₀
    hsub (zero_le_one.trans hW) hmass Q hQ hji hi ha₀ hp₀ hs hA hprofile m W hm V
    (fun x hx => ⟨(hV x hx).1,(hV x hx).2.1,(hV x hx).2.2.1,
      (hV x hx).2.2.2.2.1,fun l hl => ((hV x hx).2.2.2.2.2 l hl).2⟩)
  apply (div_le_iff₀ hcost).2
  exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileNormalBudget
section
namespace OAI
namespace Falconer
open Regularization
theorem planarCriticalConstant_le_depth {s : ℝ} (hs : s ≤ 1) {D N : ℕ} (hD : D ≤ N+2) :
    planarCriticalConstant D s ≤ 7*((N:ℝ)+3) := by
  have h2 : (2:ℝ)^s ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  have hD' : (D:ℝ) ≤ N+2 := by exact_mod_cast hD
  calc
    _ ≤ 1+2*(1+(D:ℝ)*2) := by unfold planarCriticalConstant; gcongr
    _ ≤ _ := by linarith
theorem planar_normal_cost_bound {s H W E : ℝ} {D N : ℕ}
    (hs : s ≤ 1) (hD : D ≤ N+2) (hH : 1 ≤ H) (hW : 1 ≤ W) (hE : 1 ≤ E)
    (hHE : H ≤ E) (hWE : W ≤ E) :
    W*H*80^s*(1+H*planarCriticalConstant D s) ≤ 640*E^3*((N:ℝ)+3) := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hs
  have hcrit := planarCriticalConstant_le_depth hs hD
  have hcrit0 : 0 ≤ planarCriticalConstant D s := by unfold planarCriticalConstant; positivity
  have hparent : 1+H*planarCriticalConstant D s ≤ 8*E*((N:ℝ)+3) := by
    have hprod : H*planarCriticalConstant D s ≤ E*(7*((N:ℝ)+3)) :=
      mul_le_mul hHE hcrit (by unfold planarCriticalConstant; positivity) hE0
    have hlarge : 1 ≤ E*((N:ℝ)+3) := one_le_mul_of_one_le_of_one_le hE
      (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
    nlinarith only [hprod,hlarge]
  calc
    _ ≤ E*E*80*(8*E*((N:ℝ)+3)) := by gcongr
    _ = _ := by ring
theorem profileEndpointBound_normal_budget {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s A W E : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hA : 0 ≤ A) (hW : 1 ≤ W) (hE : 1 ≤ E) (hWE : W ≤ E)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i)))
    (hpoint : (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*
      (W*(2:ℝ)^(2*i+2*j))))*4^s ≤ E) :
    ProfileEndpointBound N B K L f p Q i j s W
      ((1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2))^(-s)/(640*E^3*((N:ℝ)+3))) := by
  have hh := profileEndpointBound_normal hN hL f p Q hQ hji hi hs hA hW hprofile
  let D := blockDepth N B j-blockDepth N B i+2
  let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(W*(2:ℝ)^(2*i+2*j))
  let H := max 1 (max W ((max 1 C)*4^s))
  have hH : 1 ≤ H := le_max_left _ _
  have hHE : H ≤ E := max_le hE (max_le hWE hpoint)
  have hD : D ≤ N+2 := by dsimp [D,blockDepth]; omega
  have hcost := planar_normal_cost_bound hs1 hD hH hW hE hHE hWE
  have hcrit : 0 ≤ planarCriticalConstant D s := by unfold planarCriticalConstant; positivity
  have hcost0 : 0 < W*H*80^s*(1+H*planarCriticalConstant D s) := by positivity
  exact hh.mono_value (div_le_div_of_nonneg_left (by positivity) hcost0 hcost)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileGeometryBudget
section
namespace OAI
namespace Falconer
theorem profile_geometry_costs {K i j B : ℕ} (hi : i ≤ K) (hj : j ≤ K)
    {t A W : ℝ} (_ht : 0 ≤ t) (ht2 : t ≤ 2) (hA : 0 ≤ A) (hW : 1 ≤ W) :
    (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
      (W*(2:ℝ)^(2*i+2*j))))*4^t ≤
        100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) ∧
    25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))) ≤
        100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) := by
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have h4 : (4:ℝ)^t ≤ 16 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) ht2
    norm_num only [Real.rpow_two] at hh
    exact hh
  have hB : ((2:ℝ)^B)^t ≤ (2:ℝ)^(2*B) := by
    have hh := Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ (2:ℝ)^B from one_le_pow₀ (by norm_num)) ht2
    simpa only [Real.rpow_two,← pow_mul,Nat.mul_comm] using hh
  let D := W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B)
  have hD : 1 ≤ D := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · exact one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ (by norm_num))
      · exact Real.one_le_rpow (by norm_num) hA
    · exact one_le_pow₀ (by norm_num)
  have hC : (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
      (W*(2:ℝ)^(2*i+2*j)) ≤ 784*D := by
    have hp : (2:ℝ)^((i+j)+(2*i+2*j)) ≤ (2:ℝ)^(6*K) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*(2:ℝ)^(2*B))*16)*
          (W*(2:ℝ)^(2*i+2*j)) := by gcongr
      _ = 784*W*(2:ℝ)^((i+j)+(2*i+2*j))*(2:ℝ)^A*(2:ℝ)^(2*B) := by rw [pow_add]; ring
      _ ≤ 784*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hmax : max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
      (W*(2:ℝ)^(2*i+2*j))) ≤ 784*D := max_le (by linarith only [hD]) hC
  constructor
  · calc
      _ ≤ (784*D)*16 := mul_le_mul hmax h4 (Real.rpow_nonneg (by norm_num) _) (by linarith only [hD])
      _ ≤ 100000*D := by nlinarith only [hD]
      _ = _ := by dsimp [D]; ring
  · have hexp : t*((B:ℝ)+3)+A ≤ (2*B:ℕ)+6+A := by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right ht2 (show 0 ≤ (B:ℝ)+3 by positivity)]
    calc
      _ ≤ 25*(49*((2:ℝ)^i*(2:ℝ)^(((2*B:ℕ):ℝ)+6+A))) := by gcongr; norm_num
      _ = 78400*(2:ℝ)^i*(2:ℝ)^A*(2:ℝ)^(2*B) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
          Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast]
        norm_num
        ring
      _ ≤ 100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) := by
        have hp : (2:ℝ)^i ≤ (2:ℝ)^(6*K) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hh : (78400:ℝ) ≤ 100000*W := by linarith only [hW]
        gcongr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileGeometryPower
section
namespace OAI
namespace Falconer
theorem profile_normal_power_cost {N : ℕ} {q r A : ℝ}
    (hpoly : 640*((N:ℝ)+3) ≤ (2:ℝ)^(r*(N:ℝ))) :
    640*((2:ℝ)^(q*(N:ℝ)+A))^3*((N:ℝ)+3) ≤
      (2:ℝ)^((3*q+r)*(N:ℝ)+3*A) := by
  calc
    _ = (640*((N:ℝ)+3))*((2:ℝ)^(q*(N:ℝ)+A))^3 := by ring
    _ ≤ (2:ℝ)^(r*(N:ℝ))*((2:ℝ)^(q*(N:ℝ)+A))^3 :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      norm_num
      ring
theorem dyadic_power_below_normal_factor (D : ℕ) {s loss C : ℝ} (hC : 0 < C)
    (hcost : C ≤ (2:ℝ)^loss) :
    (2:ℝ)^(s*(D:ℝ)-loss) ≤ (1/(2:ℝ)^D)^(-s)/C := by
  rw [dyadic_inverse_power_eq,neg_neg,Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_left (by positivity) hC hcost
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockCellNormalGain
section
namespace OAI
namespace Falconer
open Set Regularization
noncomputable def profileGeometryConstant (K B : ℕ) (W A : ℝ) : ℝ :=
  100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B)
theorem profileGeometryConstant_ge {W A : ℝ} (hW : 1 ≤ W) (hA : 0 ≤ A) (K B : ℕ) :
    W ≤ profileGeometryConstant K B W A := by
  have h1 : W ≤ 100000*W := by nlinarith only [hW]
  have h2 : 100000*W ≤ 100000*W*(2:ℝ)^(6*K) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h3 : 100000*W*(2:ℝ)^(6*K) ≤ 100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hA)
  exact h1.trans (h2.trans (h3.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num)))))
theorem block_cell_normal_gain {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s θ W : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 0 ≤ θ) (hW : 1 ≤ W)
    (hslope : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      s ≤ intervalSecantSlope (fun x => g ((N:ℝ)*x))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2)
    (herr : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
          ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
        -θ*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError (fun u => g ((N:ℝ)*u))
          (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x) :
    let A := θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))
    let E := profileGeometryConstant K B W A
    ProfileEndpointBound N B K L f p Q i j s W
      ((1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2))^(-s)/(640*E^3*((N:ℝ)+3))) := by
  let A := θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))
  have hA : 0 ≤ A := mul_nonneg hθ (sub_nonneg.mpr (Nat.cast_le.mpr (blockDepth_antitone N B hji)))
  have hWE := profileGeometryConstant_ge hW hA K B
  have hpoint := (profile_geometry_costs (B := B) hi (hji.trans hi) hs
    (hs1.trans (by norm_num)) hA hW).1
  have hprofile := blockProfileCell_chord_lower (B := B) (i := i) (j := j)
    (regularizedProfile L (blockLabel L N B f K) N B K p) hN hslope herr
  exact profileEndpointBound_normal_budget hN hL f p Q hQ hji hi hs hs1 hA hW
    (hW.trans hWE) hWE hprofile hpoint
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileGoodBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem profileEndpointBound_good {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s t W : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 1 ≤ W →
    ∀ N B K : ℕ, 0 < N → ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 N →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ i j : ℕ, j ≤ i → i ≤ K → blockDepth N B j-blockDepth N B i = 2*n →
    ∀ A : ℝ, 0 ≤ A →
      (∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
        let v := (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))
        t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤ v ∧
          v ≤ t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) →
      let E := Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2)
      (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
        (W*(2:ℝ)^(2*i+2*j))))*4^t ≤ E →
      25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))) ≤ E → W ≤ E →
      ProfileEndpointBound N B K L f p Q i j s W ((1/(2:ℝ)^(2*n+2))^(-(s+η))) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgain⟩ := blockClass_parent_quarter_good_gain hκ hκ1
  refine ⟨ε,η,N0,hε,hε1,hη,hN0,?_⟩
  intro n hn s t W hs hs1 hgap ht hW N B K hN L hL f p Q hQ i j hji hi hlen A hA hprofile
  dsimp only
  intro hpoint hcover hWE L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  have hbad := hgain n hn s t m hs hs1 hgap ht hm N a₀ hN L L' hL hL'
    B f g K p q r₀ hsub W (zero_le_one.trans hW) hmass Q hQ i j hji hi ha₀ p₀ hp₀ hlen
    A hA hprofile hpoint hcover V (by
      intro x hx
      obtain ⟨hlo,hhi,hch,hsp,hb,hinc⟩ := hV x hx
      rw [hlen] at hsp hb hinc
      exact ⟨hlo,hhi.trans (mul_le_mul_of_nonneg_right hWE hm.le),hch,hsp,
        normalizedFiniteBallBound_mono_constant (by positivity) hWE hb,
        fun l hl => (hinc l hl).2⟩)
  have hh := (lt_of_not_ge hbad).le
  apply (le_div_iff₀ hm).2
  rw [Real.rpow_neg (by positivity : 0 ≤ 1/(2:ℝ)^(2*n+2))]
  simpa only [div_eq_mul_inv,mul_comm] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockCellGoodGain
section
namespace OAI
namespace Falconer
open Set Regularization
theorem block_cell_good_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s t W θ : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 1 ≤ W → 0 ≤ θ →
    ∀ N B K : ℕ, 0 < N → ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 N →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ i j : ℕ, j ≤ i → i ≤ K → blockDepth N B j-blockDepth N B i = 2*n →
      (let g := regularizedProfile L (blockLabel L N B f K) N B K p;
        t = intervalSecantSlope (fun x => g ((N:ℝ)*x))
          (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2) →
      (let g := regularizedProfile L (blockLabel L N B f K) N B K p;
        ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
            ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
          |intervalSecantError (fun u => g ((N:ℝ)*u))
            (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x| ≤
              θ*(blockProfileCell N B (i,j)).2) →
      profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
        Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2) →
      ProfileEndpointBound N B K L f p Q i j s W ((1/(2:ℝ)^(2*n+2))^(-(s+η))) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgood⟩ := profileEndpointBound_good hκ hκ1
  refine ⟨ε,η,N0,hε,hε1,hη,hN0,?_⟩
  intro n hn s t W θ hs hs1 hgap ht hW hθ N B K hN L hL f p Q hQ i j hji hi hlen
    hslope herr hbudget
  let A := θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))
  have hA : 0 ≤ A := mul_nonneg hθ (sub_nonneg.mpr (Nat.cast_le.mpr (blockDepth_antitone N B hji)))
  have ht0 : 0 ≤ t := by linarith only [hκ,hs,hgap]
  obtain ⟨hpoint,hcover⟩ := profile_geometry_costs (B := B) hi (hji.trans hi) ht0 ht hA hW
  have hlo := blockProfileCell_chord_lower (B := B) (i := i) (j := j) (ε := θ)
    (regularizedProfile L (blockLabel L N B f K) N B K p) hN hslope.le
    (fun x hx => by simpa only [neg_mul] using (abs_le.mp (herr x hx)).1)
  have hhi := blockProfileCell_chord_upper (B := B) (i := i) (j := j) (ε := θ)
    (regularizedProfile L (blockLabel L N B f K) N B K p) hN hslope.symm.le
    (fun x hx => (abs_le.mp (herr x hx)).2)
  have hprofile := fun k hjk hki => And.intro (hlo k hjk hki) (hhi k hjk hki)
  exact hgood n hn s t W hs hs1 hgap ht hW N B K hN L hL f p Q hQ i j hji hi hlen A hA
    hprofile (hpoint.trans hbudget) (hcover.trans hbudget)
    ((profileGeometryConstant_ge hW hA K B).trans hbudget)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockCellNormalPower
section
namespace OAI
namespace Falconer
open Set Regularization
theorem block_cell_normal_power {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s θ W q r : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 0 ≤ θ) (hW : 1 ≤ W)
    (hslope : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      s ≤ intervalSecantSlope (fun x => g ((N:ℝ)*x))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2)
    (herr : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
          ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
        -θ*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError (fun u => g ((N:ℝ)*u))
          (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x)
    (hgeometry : profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
      (2:ℝ)^(q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))))
    (hpoly : 640*((N:ℝ)+3) ≤ (2:ℝ)^(r*(N:ℝ))) :
    ProfileEndpointBound N B K L f p Q i j s W
      ((2:ℝ)^((s-3*θ)*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))-(3*q+r)*(N:ℝ))) := by
  let d := (blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)
  let A := θ*d
  let E := profileGeometryConstant K B W A
  let loss := (3*q+r)*(N:ℝ)+3*A
  have hE0 : 0 < E := by dsimp [E,profileGeometryConstant]; positivity
  have hcost : 640*E^3*((N:ℝ)+3) ≤ (2:ℝ)^loss := by
    calc
      _ ≤ 640*((2:ℝ)^(q*(N:ℝ)+A))^3*((N:ℝ)+3) := by gcongr
      _ ≤ _ := profile_normal_power_cost hpoly
  have hcost0 : 0 < 640*E^3*((N:ℝ)+3) := by positivity
  have hbound := block_cell_normal_gain hN hL f p Q hQ hji hi hs hs1 hθ hW hslope herr
  apply hbound.mono_value
  have hdepth : ((blockDepth N B j-blockDepth N B i+2:ℕ):ℝ) = d+2 := by
    rw [Nat.cast_add,Nat.cast_sub (blockDepth_antitone N B hji)]
    norm_num
    rfl
  calc
    _ ≤ (2:ℝ)^(s*((blockDepth N B j-blockDepth N B i+2:ℕ):ℝ)-loss) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hdepth]
      dsimp [loss,A,d]
      nlinarith only [hs]
    _ ≤ (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2))^(-s)/(640*E^3*((N:ℝ)+3)) :=
      dyadic_power_below_normal_factor _ hcost0 hcost
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockCellPower
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockProfileCell_gain_exponent {N B i j : ℕ} (hN : 0 < N)
    (g : ℝ → ℝ) (u s η θ loss : ℝ) :
    profileGainExponent g u s η (3*θ) loss N (blockProfileCell N B (i,j)) =
      (s-3*θ)*( (blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))+
        (if u ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1
          (blockProfileCell N B (i,j)).2
          then η*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) else 0)-loss*N := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold profileGainExponent
  split_ifs
  all_goals dsimp [blockProfileCell]
  all_goals field_simp
  all_goals ring
theorem dyadic_good_power_weaken {N D n : ℕ} {s η θ loss : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hloss : 0 ≤ loss)
    (hD : D = 2*n) :
    (2:ℝ)^((s+η-3*θ)*(D:ℝ)-loss*N) ≤ (1/(2:ℝ)^(2*n+2))^(-(s+η)) := by
  rw [dyadic_inverse_power_eq,neg_neg]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ht : 0 ≤ 3*θ*(D:ℝ) := by positivity
  have hl : 0 ≤ loss*(N:ℝ) := by positivity
  rw [hD] at ht ⊢
  push_cast
  push_cast at ht
  nlinarith only [ht,hl,hs,hη]
theorem block_cell_power {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s W θ q r : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 1 ≤ W → 0 ≤ θ → 0 ≤ 3*q+r →
    ∀ N B K : ℕ, 0 < N → ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 N →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ i j : ℕ, j ≤ i → i ≤ K → blockDepth N B j-blockDepth N B i = 2*n →
      (let g := fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x);
        s ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 ∧
        intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 ≤ 2 ∧
        (∀ x ∈ Icc (blockProfileCell N B (i,j)).1
            ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
          -θ*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError g
            (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x) ∧
        (s+2*κ ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 →
          ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
              ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
            |intervalSecantError g (blockProfileCell N B (i,j)).1
              (blockProfileCell N B (i,j)).2 x| ≤ θ*(blockProfileCell N B (i,j)).2)) →
      profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
        (2:ℝ)^(q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) →
      q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) ≤ ε*((n+3:ℕ):ℝ) →
      640*((N:ℝ)+3) ≤ (2:ℝ)^(r*(N:ℝ)) →
      ProfileEndpointBound N B K L f p Q i j s W
        ((2:ℝ)^(profileGainExponent
          (fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x))
          (s+2*κ) s η (3*θ) (3*q+r) N (blockProfileCell N B (i,j)))) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgood⟩ := block_cell_good_gain hκ hκ1
  refine ⟨ε,η,N0,hε,hε1,hη,hN0,?_⟩
  intro n hn s W θ q r hs hs1 hW hθ hloss N B K hN L hL f p Q hQ i j hji hi hlen
    hprofile hgeometry hscale hpoly
  obtain ⟨hslope,ht,hlo,hlinear⟩ := hprofile
  let g := fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x)
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hs1' : s ≤ 1 := by linarith
  have hcast : ((blockDepth N B j-blockDepth N B i:ℕ):ℝ) =
      (blockDepth N B j:ℝ)-(blockDepth N B i:ℝ) :=
    Nat.cast_sub (blockDepth_antitone N B hji)
  rw [blockProfileCell_gain_exponent hN]
  by_cases hh : s+2*κ ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2
  · rw [if_pos hh]
    have hbudget : profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
        Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2) := by
      calc
        _ ≤ (2:ℝ)^(q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) := hgeometry
        _ ≤ (2:ℝ)^(ε*((n+3:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hscale
        _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; congr 1; ring
    have hb := hgood n hn s (intervalSecantSlope g (blockProfileCell N B (i,j)).1
      (blockProfileCell N B (i,j)).2) W θ hs hs1 (by linarith only [hh]) ht hW hθ
      N B K hN L hL f p Q hQ i j hji hi hlen rfl (hlinear hh) hbudget
    apply hb.mono_value
    convert dyadic_good_power_weaken (N := N) hs0 hη.le hθ hloss hlen using 1
    rw [hcast]
    congr 1
    ring
  · rw [if_neg hh,add_zero]
    exact block_cell_normal_power hN hL f p Q hQ hji hi hs0 hs1' hθ hW hslope hlo hgeometry hpoly
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileIterationBudget
section
namespace OAI
namespace Falconer
theorem profileBudgetSequence_eq (H G W : ℝ) (n : ℕ) :
    profileBudgetSequence H G W n =
      (1024*H^3*G)^(2^n-1)*W^(2^n) := by
  induction n with
  | zero => simp [profileBudgetSequence]
  | succ n ih =>
    rw [profileBudgetSequence,ih]
    let C := 1024*H^3*G
    have hp : 1 ≤ 2^n := Nat.one_le_pow n 2 (by omega)
    calc
      _ = C*((C^(2^n-1))^2*(W^(2^n))^2) := by dsimp [profileStepBudget,C]; ring
      _ = C^(1+(2^n-1)*2)*W^((2^n)*2) := by
        rw [← pow_mul,← pow_mul,pow_add,pow_one]
        ring
      _ = _ := by
        have he : 1+(2^n-1)*2 = 2^(n+1)-1 := by rw [pow_succ]; omega
        rw [he,pow_succ]
theorem profileBudgetSequence_power_bound {H G W lam ξ : ℝ} {N : ℕ}
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hC : 1024*H^3*G ≤ (2:ℝ)^(ξ*(N:ℝ)))
    (hWb : W ≤ (2:ℝ)^(lam*(N:ℝ))) (n : ℕ) :
    profileBudgetSequence H G W n ≤
      (2:ℝ)^((((2^n-1:ℕ):ℝ)*ξ+((2^n:ℕ):ℝ)*lam)*(N:ℝ)) := by
  rw [profileBudgetSequence_eq]
  calc
    _ ≤ ((2:ℝ)^(ξ*(N:ℝ)))^(2^n-1)*((2:ℝ)^(lam*(N:ℝ)))^(2^n) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hC _)
        (pow_le_pow_left₀ hW hWb _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileUniformIterationBudget
section
namespace OAI
namespace Falconer
theorem exists_uniform_profile_iteration_budget {ε : ℝ} (hε : 0 < ε) (J : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ N0 : ℕ, 0 < N0 ∧
      ∀ m : ℕ, 0 < m → N0 ≤ B*m → ∀ j : ℕ, j ≤ J →
        let N := B*m
        let H : ℝ := (4*(N+2)+11:ℕ)
        let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
        profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ))) j ≤ (2:ℝ)^(ε*(N:ℝ)) ∧
        G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
  let p : ℝ := ((2^J:ℕ):ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  let lam := ε/(4*p)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  obtain ⟨B,hB,hBeven,hblock⟩ := exists_even_profile_block_budget (show 0 < lam/4 by positivity) 3
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_polynomial_loss hlam
    (show 0 ≤ (1024:ℝ)*19^3 by positivity) 3
  refine ⟨B,hB,hBeven,lam,hlam,N0,hN0,?_⟩
  intro m hm hN j hj
  let N := B*m
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
  have hN0' : N0 ≤ N := hN
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hG : 1 ≤ G := profile_label_cost_one_le B (m+1)
  have hGsmall : G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
    simpa only [G,N,mul_comm] using hblock m hm
  have hGbound : G ≤ (2:ℝ)^(lam*(N:ℝ)) := hGsmall.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hlam] : lam/4 ≤ lam) (Nat.cast_nonneg N)))
  have hHbound : H ≤ 19*((N:ℝ)+1) := by
    dsimp [H]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) N]
  have hpolybound : 1024*H^3 ≤ (2:ℝ)^(lam*(N:ℝ)) := by
    calc
      _ ≤ (1024:ℝ)*(19*((N:ℝ)+1))^3 := by gcongr
      _ = (1024:ℝ)*19^3*((N:ℝ)+1)^3 := by ring
      _ ≤ Real.exp (lam*(N:ℝ)*Real.log 2) := hpoly N hN0'
      _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; congr 1; ring
  have hC : 1024*H^3*G ≤ (2:ℝ)^((2*lam)*(N:ℝ)) := by
    calc
      _ ≤ (2:ℝ)^(lam*(N:ℝ))*(2:ℝ)^(lam*(N:ℝ)) :=
        mul_le_mul hpolybound hGbound (zero_le_one.trans hG) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
  have hW : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hlast := profileBudgetSequence_power_bound hH0 (zero_le_one.trans hG)
    (show 0 ≤ (2:ℝ)^(lam*(N:ℝ)) by positivity) hC le_rfl J
  have hpow : (((2^J-1:ℕ):ℝ)*(2*lam)+((2^J:ℕ):ℝ)*lam) ≤ ε := by
    have hsub : ((2^J-1:ℕ):ℝ) ≤ p := by dsimp [p]; exact_mod_cast Nat.sub_le (2^J) 1
    have he : p*lam = ε/4 := by dsimp [lam]; field_simp
    have hh := mul_le_mul_of_nonneg_right hsub (show 0 ≤ 2*lam by positivity)
    nlinarith only [hh,he,hε]
  refine ⟨?_,hGsmall⟩
  calc
    _ ≤ profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ))) J :=
      profileBudgetSequence_monotone hH hG hW hj
    _ ≤ (2:ℝ)^((((2^J-1:ℕ):ℝ)*(2*lam)+((2^J:ℕ):ℝ)*lam)*(N:ℝ)) := hlast
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg N))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileApplicationBudget
section
namespace OAI
namespace Falconer
theorem profile_label_le_first_iterate {H W : ℝ} (hH : 1 ≤ H) (hW : 1 ≤ W)
    (B K : ℕ) :
    (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K ≤
      profileBudgetSequence H ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) W 1 := by
  rw [profileBudgetSequence]
  change _ ≤ 1024*W^2*H^3*((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K)
  apply le_mul_of_one_le_left (by positivity)
  have hw : (1:ℝ) ≤ W^2 := one_le_pow₀ hW
  have hh : (1:ℝ) ≤ H^3 := one_le_pow₀ hH
  nlinarith only [mul_le_mul hw hh (by norm_num) (sq_nonneg W)]
theorem profile_sixth_power_le_label_square (B K : ℕ) :
    (2:ℝ)^(6*K) ≤ ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K)^2 := by
  have hb : (1:ℝ) ≤ ((2*B+1:ℕ):ℝ)^K := by
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ 2*B+1 by omega)
  have hh := le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^(3*K) by positivity) hb
  have hpow := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^(3*K) by positivity) hh 2
  exact (le_of_eq (by rw [← pow_mul]; congr 1; omega)).trans hpow
theorem exists_profile_application_budget {ε : ℝ} (hε : 0 < ε) (J : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ N0 : ℕ, 0 < N0 ∧
    ∀ m : ℕ, 0 < m → N0 ≤ B*m →
      let N := B*m
      let H : ℝ := (4*(N+2)+11:ℕ)
      let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
      let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
      (∀ j ≤ 2*J+1, W j ≤ (2:ℝ)^(ε*(N:ℝ))) ∧
      (∀ j ≤ 2*J, ∀ A : ℝ,
        profileGeometryConstant (m+1) B (W j) A ≤ (2:ℝ)^((4*ε)*(N:ℝ)+A)) ∧
      640*((N:ℝ)+3) ≤ (2:ℝ)^(ε*(N:ℝ)) ∧
      (43264*H^4)^(2*J) ≤ (2:ℝ)^(ε*(N:ℝ)) ∧
      G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
  obtain ⟨B,hB,hBeven,lam,hlam,N1,hN1,hiter⟩ := exists_uniform_profile_iteration_budget hε (2*J+1)
  obtain ⟨N2,hN2,hfixed⟩ := dyadic_polynomial_loss hε
    (show 0 ≤ 100000*(2:ℝ)^(2*B) by positivity) 0
  obtain ⟨N3,hN3,hpoly⟩ := dyadic_polynomial_loss hε (show 0 ≤ (1920:ℝ) by norm_num) 1
  obtain ⟨N4,hN4,hcomp⟩ := dyadic_polynomial_loss hε
    (show 0 ≤ ((43264:ℝ)*19^4)^(2*J) by positivity) (8*J)
  refine ⟨B,hB,hBeven,lam,hlam,max N1 (max N2 (max N3 N4)),by omega,?_⟩
  intro m hm hN
  dsimp only
  let N := B*m
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
  let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
  have h1 : N1 ≤ N := by dsimp [N]; omega
  have h2 : N2 ≤ N := by dsimp [N]; omega
  have h3 : N3 ≤ N := by dsimp [N]; omega
  have h4 : N4 ≤ N := by dsimp [N]; omega
  have exp_eq (a : ℝ) : Real.exp (a*(N:ℝ)*Real.log 2) = (2:ℝ)^(a*(N:ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hW (j : ℕ) (hj : j ≤ 2*J+1) : W j ≤ (2:ℝ)^(ε*(N:ℝ)) := (hiter m hm h1 j hj).1
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hW0 : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hG : G ≤ (2:ℝ)^(ε*(N:ℝ)) :=
    (profile_label_le_first_iterate hH hW0 B (m+1)).trans (hW 1 (by omega))
  have hK : (2:ℝ)^(6*(m+1)) ≤ (2:ℝ)^((2*ε)*(N:ℝ)) := by
    calc
      _ ≤ G^2 := profile_sixth_power_le_label_square B (m+1)
      _ ≤ ((2:ℝ)^(ε*(N:ℝ)))^2 := pow_le_pow_left₀ (by positivity) hG 2
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        norm_num
        ring
  have hfixed' : 100000*(2:ℝ)^(2*B) ≤ (2:ℝ)^(ε*(N:ℝ)) := by
    simpa only [pow_zero,mul_one,exp_eq] using hfixed N h2
  refine ⟨hW,?_,?_,?_,(hiter m hm h1 0 (by omega)).2⟩
  · intro j hj A
    have hWj := hW j (show j ≤ 2*J+1 by omega)
    have hWj0 : 0 ≤ W j := zero_le_one.trans
      (profileBudgetSequence_one_le hH (profile_label_cost_one_le B (m+1)) hW0 j)
    calc
      _ = (100000*(2:ℝ)^(2*B))*(W j)*(2:ℝ)^(6*(m+1))*(2:ℝ)^A := by
        dsimp [profileGeometryConstant]
        ring
      _ ≤ (2:ℝ)^(ε*(N:ℝ))*(2:ℝ)^(ε*(N:ℝ))*(2:ℝ)^((2*ε)*(N:ℝ))*(2:ℝ)^A := by
        gcongr
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
  · calc
      _ ≤ 1920*((N:ℝ)+1)^1 := by
        change 640*((N:ℝ)+3) ≤ 1920*((N:ℝ)+1)^1
        rw [pow_one]
        nlinarith only [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ Real.exp (ε*(N:ℝ)*Real.log 2) := hpoly N h3
      _ = _ := exp_eq ε
  · have hHle : H ≤ 19*((N:ℝ)+1) := by
      dsimp [H]
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) N]
    calc
      _ ≤ (43264*(19*((N:ℝ)+1))^4)^(2*J) := by gcongr
      _ = ((43264:ℝ)*19^4)^(2*J)*((N:ℝ)+1)^(8*J) := by
        simp only [mul_pow,← pow_mul]
        rw [show 4*(2*J) = 8*J by omega]
        ring
      _ ≤ Real.exp (ε*(N:ℝ)*Real.log 2) := hcomp N h4
      _ = _ := exp_eq ε
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RoundedProfileGain
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem profileHighLength_nonneg {f : ℝ → ℝ} (u : ℝ) {S : List (ℝ × ℝ)}
    (hS : ∀ c ∈ S, 0 ≤ c.2) : 0 ≤ profileHighLength f u S := by
  rw [profileHighLength_eq_sum]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  split_ifs
  · exact hS c hc
  · rfl
theorem profileHighLength_antitone {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    {S : List (ℝ × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2) :
    profileHighLength f v S ≤ profileHighLength f u S := by
  rw [profileHighLength_eq_sum,profileHighLength_eq_sum]
  induction S with
  | nil => simp
  | cons c S ih =>
    have ht := ih (fun d hd => hS d (by simp [hd]))
    have hc := hS c (by simp)
    simp only [List.map_cons,List.sum_cons]
    have hh : (if v ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0) ≤
        if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0 := by
      by_cases hv : v ≤ intervalSecantSlope f c.1 c.2
      · simp only [if_pos hv,if_pos (huv.trans hv),le_refl]
      · rw [if_neg hv]
        split_ifs <;> linarith
    linarith
theorem rounded_profile_gain_cells {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {m : ℕ} (hm : 0 < m) {τ ε s κ : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε) (hκ : 0 < κ)
    (hmesh : 2/(m:ℝ) ≤ τ/2) (herror : 4/(m:ℝ) ≤ ε*(τ/2))
    (hslack : 16/((m:ℝ)*τ) ≤ κ/2)
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f τ ε (s+κ) 1 S) :
    ∀ c ∈ S.map (innerProfileCell m),
      0 ≤ c.1 ∧ c.1+c.2 ≤ 1 ∧ τ/2 ≤ c.2 ∧
      s ≤ intervalSecantSlope f c.1 c.2 ∧ intervalSecantSlope f c.1 c.2 ≤ 2 ∧
      (∀ x ∈ Icc c.1 (c.1+c.2), -(3*ε)*c.2 ≤ intervalSecantError f c.1 c.2 x) ∧
      (s+2*κ ≤ intervalSecantSlope f c.1 c.2 →
        ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ (3*ε)*c.2) := by
  intro c hc
  obtain ⟨ha,hb,hlen,hslope,halt⟩ :=
    (rounded_structured_profile_pieces hf hm hτ hε hmesh herror hS).2 c hc
  have hpos : 0 < c.2 := (half_pos hτ).trans_le hlen
  refine ⟨ha,hb,hlen,by linarith,?_,?_,?_⟩
  · exact (le_abs_self _).trans (intervalSecantSlope_abs_le hf c.1 hpos)
  · rcases halt with hlin | hsup
    · intro x hx
      simpa only [neg_mul] using (abs_le.mp (hlin x hx)).1
    · exact hsup.2
  · intro hh
    rcases halt with hlin | hsup
    · exact hlin
    · exfalso
      linarith [hsup.1]
theorem rounded_profile_good_length {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {m : ℕ} (hm : 0 < m) {τ ε s κ t χ weak : ℝ}
    (hτ : 0 < τ) (hκ : 0 < κ) (hs : 0 ≤ s)
    (hmesh : 2/(m:ℝ) ≤ τ/2) (hslack : 16/((m:ℝ)*τ) ≤ κ)
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f τ ε (s+κ) 1 S)
    (hf0 : f 0 = 0) (hgrowth : t-weak ≤ f 1)
    (hcover : 1-χ ≤ (S.map Prod.snd).sum)
    (hgap : s+8*κ ≤ t) (hweak : weak+2*χ ≤ κ)
    (hround : (2/(m:ℝ))*(S.length:ℝ) ≤ κ) :
    κ ≤ profileHighLength f (s+2*κ) (S.map (innerProfileCell m)) := by
  have hraw := structured_profile_high_length_lower (κ := χ) (ε := weak) (t := t) hf hτ (by norm_num : (0:ℝ) < 1)
    (show 0 ≤ s+3*κ by positivity) hS hf0 (by simpa only [mul_one] using hgrowth)
    (by simpa only [mul_one,one_mul] using hcover)
  have hnonneg := profileHighLength_nonneg (f := f) (s+3*κ)
    (fun c hc => hτ.le.trans (hS.bounds c hc).2.2)
  have hhigh : 2*κ ≤ profileHighLength f (s+3*κ) S := by
    have hh : 0 ≤ (s+3*κ)*profileHighLength f (s+3*κ) S := mul_nonneg (by positivity) hnonneg
    simp only [mul_one] at hraw
    nlinarith only [hraw,hgap,hweak,hh]
  have hrounded := rounded_profile_high_length_lower hf hm hτ hmesh S
    (fun c hc => (hS.bounds c hc).2.2) (s+3*κ)
  have hmono := profileHighLength_antitone (f := f)
    (show s+2*κ ≤ s+3*κ-16/((m:ℝ)*τ) by linarith)
    (fun c hc => (half_pos hτ).le.trans (innerProfileCells_min_length hm hmesh
      (fun d hd => (hS.bounds d hd).2.2) c hc))
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RoundedEndpointGain
section
namespace OAI
namespace Falconer
open Set Regularization
theorem rounded_profile_endpoint_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ eg η : ℝ, ∃ Ng : ℕ, 0 < eg ∧ eg ≤ 1 ∧ 0 < η ∧ 0 < Ng ∧
    ∀ m B : ℕ, 0 < m → 0 < B → Even B →
    ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 (m*B) →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ s t α τ β lam χ r ζ : ℝ, κ ≤ s → s ≤ 1-8*κ → 0 ≤ α → 0 < τ → 0 < β → 0 < lam →
    ∀ J : ℕ, ∀ S : List (ℝ × ℝ),
      (let N := m*B;
       let g := fun x => regularizedProfile L (blockLabel L N B f (m+1)) N B (m+1) p ((N:ℝ)*x);
       StructuredProfilePieces g τ α (s+κ) 1 S) →
      (let N := m*B;
       let g := fun x => regularizedProfile L (blockLabel L N B f (m+1)) N B (m+1) p ((N:ℝ)*x);
       t-lam ≤ g 1) →
      1-χ ≤ (S.map Prod.snd).sum → s+8*κ ≤ t → lam+2*χ ≤ κ →
      2/(m:ℝ) ≤ τ/2 → 4/(m:ℝ) ≤ α*(τ/2) → 16/((m:ℝ)*τ) ≤ κ/2 →
      (2/(m:ℝ))*(S.length:ℝ) ≤ r → r ≤ κ → S.length ≤ J →
      4*(Ng:ℝ) ≤ τ*(m*B:ℕ) → 4*β ≤ eg*τ/8 → 3*α ≤ eg/4 →
      s+ζ+β ≤ s*(1-χ-r)+η*κ-9*α-13*β*(J:ℝ) →
      (let N := m*B;
       let H : ℝ := (4*(N+2)+11:ℕ);
       let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1);
       let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)));
       (∀ j ≤ 2*J, ∀ A : ℝ,
         profileGeometryConstant (m+1) B (W j) A ≤ (2:ℝ)^((4*β)*(N:ℝ)+A)) ∧
       640*((N:ℝ)+3) ≤ (2:ℝ)^(β*(N:ℝ)) ∧
       (43264*H^4)^(2*J) ≤ (2:ℝ)^(β*(N:ℝ))) →
      ProfileEndpointBound (m*B) B (m+1) L f p Q m 0 s ((2:ℝ)^(lam*(m*B:ℕ)))
        ((2:ℝ)^((s+ζ)*(m*B:ℕ))) := by
  obtain ⟨eg,η,Ng,heg,heg1,hη,hNg,hcell⟩ := block_cell_power hκ hκ1
  refine ⟨eg,η,Ng,heg,heg1,hη,hNg,?_⟩
  intro m B hm hB hBeven L hL f p Q hQ s t α τ β lam χ r ζ hs hs1 hα hτ hβ hlam J S
    hS hgrowth hcover hgap hweak hmesh herror hslack hround hr hcount hlarge hbeta halpha hgain hbudget
  let N := m*B
  let K := m+1
  let g := fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x)
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K
  let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
  have hN : 0 < N := Nat.mul_pos hm hB
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hf : LipschitzWith 2 g := planarProfile_lipschitz hN hL _ B K p
  have hg0 : g 0 = 0 := by simp [g,regularizedProfile_zero]
  obtain ⟨hgeom,hpoly,hcost⟩ := hbudget
  have hrounded := rounded_profile_gain_cells hf hm hτ hα hκ hmesh herror hslack hS
  have hhigh : κ ≤ profileHighLength g (s+2*κ) (S.map (innerProfileCell m)) :=
    rounded_profile_good_length hf hm hτ hκ (hκ.le.trans hs) hmesh
      (by linarith only [hslack,hκ]) hS hg0 hgrowth hcover hgap hweak (hround.trans hr)
  have hord := (rounded_structured_profile_pieces hf hm hτ hα hmesh herror hS).1
  obtain ⟨I,hI,_,hordered⟩ := exists_rounded_block_interval_map hm hB S
    (fun c hc => ⟨(hS.bounds c hc).1,(hS.bounds c hc).2.1⟩)
    (fun c hc => (half_pos hτ).trans_le (hrounded _ (List.mem_map.mpr ⟨c,hc,rfl⟩)).2.2.1) hord
  let R := S.map I
  let e := fun c : ℕ × ℕ => profileGainExponent g (s+2*κ) s η (9*α) (13*β) N
    (blockProfileCell N B c)
  have hRlen : R.length = S.length := by simp [R]
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hG : 1 ≤ G := profile_label_cost_one_le B K
  have hW0 : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hW (k : ℕ) : 1 ≤ W k := profileBudgetSequence_one_le hH hG hW0 k
  have hWmono : Monotone W := profileBudgetSequence_monotone hH hG hW0
  have hbase (c : ℕ × ℕ) (hc : c ∈ R) :
      ProfileEndpointBound N B K L f p Q c.1 c.2 s (W (2*R.length)) ((2:ℝ)^(e c)) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have hi := hI a ha
    have heq : innerProfileCell m a = blockProfileCell N B (I a) :=
      blockProfileCell_eq_of_endpoints hi.2.2.1 hi.2.2.2
    have hh := hrounded (innerProfileCell m a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [heq] at hh
    obtain ⟨n,hn⟩ := exists_half_block_length (m := m) (i := (I a).1) (j := (I a).2) hBeven
    have hcast : ((blockDepth N B (I a).2-blockDepth N B (I a).1:ℕ):ℝ) =
        (blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ) :=
      Nat.cast_sub (blockDepth_antitone N B hi.1.le)
    have hd : τ*(N:ℝ)/2 ≤ (2*n:ℕ) := by
      have hl := hh.2.2.1
      change τ/2 ≤ ((blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ))/N at hl
      have hl' := (le_div_iff₀ hNR).mp hl
      rw [← hcast,hn] at hl'
      linarith only [hl']
    have hnlarge : Ng ≤ n+3 := by
      have hnn : (Ng:ℝ) ≤ n := by
        push_cast at hd
        nlinarith only [hd,hlarge]
      have : Ng ≤ n := Nat.cast_le.mp hnn
      omega
    have hscale : (4*β)*(N:ℝ)+(3*α)*
        ((blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ)) ≤ eg*((n+3:ℕ):ℝ) := by
      rw [← hcast,hn]
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h1 := mul_le_mul_of_nonneg_right hbeta hNR.le
      have h2 := mul_le_mul_of_nonneg_left hd heg.le
      have h3 := mul_le_mul_of_nonneg_right halpha (show (0:ℝ) ≤ (2*n:ℕ) by positivity)
      push_cast at h1 h2 h3 ⊢
      nlinarith only [h1,h2,h3,heg]
    have hgeometry := hgeom (2*R.length) (by rw [hRlen]; omega)
      ((3*α)*((blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ)))
    have hdata : s ≤ intervalSecantSlope g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 ∧
        intervalSecantSlope g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 ≤ 2 ∧
        (∀ x ∈ Icc (blockProfileCell N B (I a)).1
          ((blockProfileCell N B (I a)).1+(blockProfileCell N B (I a)).2),
          -(3*α)*(blockProfileCell N B (I a)).2 ≤ intervalSecantError g
            (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 x) ∧
        (s+2*κ ≤ intervalSecantSlope g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 →
          ∀ x ∈ Icc (blockProfileCell N B (I a)).1
            ((blockProfileCell N B (I a)).1+(blockProfileCell N B (I a)).2),
            |intervalSecantError g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 x| ≤
              (3*α)*(blockProfileCell N B (I a)).2) := hh.2.2.2
    have hb := hcell n hnlarge s (W (2*R.length)) (3*α) (4*β) β hs hs1
      (hW _) (by positivity) (by positivity) N B K hN L hL f p Q hQ (I a).1 (I a).2
      hi.1.le (by dsimp [K]; omega) hn hdata hgeometry hscale hpoly
    convert hb using 1
    dsimp [e,g]
    ring_nf
  have hcover' : 1-χ-r ≤ ((S.map (innerProfileCell m)).map Prod.snd).sum := by
    have hh := innerProfileCells_length_lower hm S
    linarith only [hh,hcover,hround]
  have hlength : ((S.map (innerProfileCell m)).map Prod.snd).sum ≤ 1 := by
    simpa only [sub_zero] using ordered_interval_length_le (by norm_num : (0:ℝ) ≤ 1) hord
      (fun c hc => ⟨(hrounded c hc).1,(hrounded c hc).2.1,
        (half_pos hτ).le.trans (hrounded c hc).2.2.1⟩)
  have hsum : ((s+ζ)+β)*(N:ℝ) ≤ (R.map e).sum := by
    have hh := profile_gain_exponent_lower (S.map (innerProfileCell m)) g
      hNR.le (hκ.le.trans hs) hη.le (by positivity : 0 ≤ 9*α) (by positivity : 0 ≤ 13*β)
      (κ := χ+r) (h := κ) (J := J) (target := (s+ζ)+β)
      (by exact (le_of_eq (by ring)).trans (hcover'.trans_eq (by ring))) hlength hhigh
      (by simpa only [List.length_map] using (Nat.cast_le.mpr hcount : (S.length:ℝ) ≤ J))
      (by exact (le_of_eq (by ring)).trans (hgain.trans_eq (by ring)))
    have he := rounded_block_gain_sum S I (fun a ha => ⟨(hI a ha).2.2.1,(hI a ha).2.2.2⟩)
      g (s+2*κ) s η (9*α) (13*β) N
    change ((s+ζ)+β)*(N:ℝ) ≤ ((S.map I).map fun c =>
      profileGainExponent g (s+2*κ) s η (9*α) (13*β) N (blockProfileCell N B c)).sum
    rw [he]
    exact hh
  have hcost' : (43264*H^4)^(2*R.length) ≤ (2:ℝ)^(β*(N:ℝ)) := by
    apply le_trans _ hcost
    apply pow_le_pow_right₀
    · have hh : (1:ℝ) ≤ H^4 := one_le_pow₀ hH
      linarith
    · rw [hRlen]
      omega
  exact profileEndpointBound_ordered_power hL f p Q hQ (hκ.le.trans hs) (by linarith) R m 0 hordered
    (by dsimp [K]; omega) e W hW hWmono (fun _ => rfl) hbase
    (target := (s+ζ)*(N:ℝ)) (loss := β*(N:ℝ)) (by nlinarith only [hsum]) hcost'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileGainParameters
section
namespace OAI
namespace Falconer
theorem exists_profile_gain_accuracy {κ η eg : ℝ} (hκ : 0 < κ) (hη : 0 < η) (heg : 0 < eg) :
    ∃ α : ℝ, 0 < α ∧ α ≤ κ/100 ∧ α ≤ η*κ/100 ∧ 6*α ≤ eg/4 := by
  let α := min κ (min (η*κ) eg)/100
  have ha : 0 < α := div_pos (lt_min hκ (lt_min (mul_pos hη hκ) heg)) (by norm_num)
  refine ⟨α,ha,?_,?_,?_⟩
  · exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  · exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  · have hh : α ≤ eg/100 := div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
theorem exists_profile_gain_budget {α κ η eg τ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hη : 0 < η) (heg : 0 < eg) (hτ : 0 < τ) (J : ℕ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ α*κ ∧ β*(13*(J:ℝ)+1) ≤ η*κ/4 ∧ 4*β ≤ eg*τ/8 := by
  let β := min (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))/2
  have hden : 0 < 4*(13*(J:ℝ)+1) := by positivity
  have hp : 0 < min (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32)) :=
    lt_min (mul_pos hα hκ) (lt_min (div_pos (mul_pos hη hκ) hden) (by positivity))
  have hb : 0 < β := half_pos hp
  have hb1 : β ≤ α*κ := by
    have hh := min_le_left (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))
    dsimp [β]
    linarith
  have hb2 : β ≤ η*κ/(4*(13*(J:ℝ)+1)) := by
    have hh := (min_le_right (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))).trans (min_le_left _ _)
    dsimp [β]
    linarith
  have hb3 : β ≤ eg*τ/32 := by
    have hh := (min_le_right (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))).trans (min_le_right _ _)
    dsimp [β]
    linarith
  refine ⟨β,hb,hb1,?_,by linarith⟩
  have hh := (le_div_iff₀ hden).mp hb2
  nlinarith only [hh]
theorem profile_gain_parameters_close {κ η α β lam s t : ℝ} {J : ℕ}
    (_hκ : 0 < κ) (hκ1 : κ ≤ 1/100) (hα : 0 < α) (hακ : α ≤ κ/100)
    (hαη : α ≤ η*κ/100)
    (hβα : β ≤ α*κ) (hβη : β*(13*(J:ℝ)+1) ≤ η*κ/4)
    (hlam : 0 ≤ lam) (hlamb : lam ≤ β) (hs1 : s ≤ 1)
    (ht : s+8*κ ≤ t) :
    let χ := α^2+α+lam/(t-(s+κ));
    lam+2*χ ≤ κ ∧
      s+(η*κ/2)+β ≤ s*(1-χ-α)+η*κ-18*α-13*β*(J:ℝ) := by
  dsimp only
  have ha1 : α ≤ 1 := by linarith
  have hak : α*κ ≤ α := mul_le_of_le_one_right hα.le (by linarith)
  have hd : 0 < t-(s+κ) := by linarith
  have hdiv : lam/(t-(s+κ)) ≤ α/7 := by
    apply (div_le_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_left (show 7*κ ≤ t-(s+κ) by linarith) (show 0 ≤ α/7 by positivity)
    nlinarith only [hh,hlamb,hβα]
  have hχ : α^2+α+lam/(t-(s+κ)) ≤ 3*α := by
    have hsquare : α^2 ≤ α := by nlinarith only [hα.le,ha1]
    linarith
  have hχ0 : 0 ≤ α^2+α+lam/(t-(s+κ)) := by positivity
  have hprod : s*(α^2+α+lam/(t-(s+κ))+α) ≤ 4*α := by
    exact (mul_le_mul_of_nonneg_right hs1 (by positivity)).trans (by linarith only [hχ])
  constructor
  · linarith only [hlamb,hβα,hak,hχ,hακ,hα.le]
  · nlinarith only [hprod,hβη,hαη,hα.le]
theorem exists_incidence_profile_grid_threshold {α τ κ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hκ : 0 < κ)
    (Ng N0 : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m → ∀ B : ℕ, 0 < B →
      N0 ≤ B*m ∧ 2/(m:ℝ) ≤ τ/2 ∧ 4/(m:ℝ) ≤ α*τ ∧
      16/((m:ℝ)*τ) ≤ κ/2 ∧ 2/((m:ℝ)*τ) ≤ α ∧ 4*(Ng:ℝ) ≤ τ*(m*B:ℕ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((N0:ℝ)+1+4/τ+4/(α*τ)+32/(κ*τ)+4*(Ng:ℝ)/τ)
  have hterms : 0 ≤ 4/τ ∧ 0 ≤ 4/(α*τ) ∧ 0 ≤ 32/(κ*τ) ∧ 0 ≤ 4*(Ng:ℝ)/τ := by
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  have hMpos : 0 < M := by
    have : (0:ℝ) < M := by linarith only [hM,hterms.1,hterms.2.1,hterms.2.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
    exact_mod_cast this
  refine ⟨M,hMpos,?_⟩
  intro m hm B hB
  have hm0 : 0 < m := hMpos.trans_le hm
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hbound := hM.trans_le (Nat.cast_le.mpr hm)
  have hNm : (N0:ℝ) ≤ m := by linarith only [hbound,hterms.1,hterms.2.1,hterms.2.2.1,hterms.2.2.2]
  have h1 : 4/τ ≤ (m:ℝ) := by linarith only [hbound,hterms.2.1,hterms.2.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
  have h2 : 4/(α*τ) ≤ (m:ℝ) := by linarith only [hbound,hterms.1,hterms.2.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
  have h3 : 32/(κ*τ) ≤ (m:ℝ) := by linarith only [hbound,hterms.1,hterms.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
  have h4 : 4*(Ng:ℝ)/τ ≤ (m:ℝ) := by linarith only [hbound,hterms.1,hterms.2.1,hterms.2.2.1,Nat.cast_nonneg (α := ℝ) N0]
  have hmB : m ≤ m*B := Nat.le_mul_of_pos_right m hB
  have hmBR : (m:ℝ) ≤ (m*B:ℕ) := Nat.cast_le.mpr hmB
  have h1' := (div_le_iff₀ hτ).mp h1
  have h2' := (div_le_iff₀ (mul_pos hα hτ)).mp h2
  have h3' := (div_le_iff₀ (mul_pos hκ hτ)).mp h3
  have h4' := (div_le_iff₀ hτ).mp h4
  refine ⟨(Nat.cast_le.mp hNm).trans (by simpa only [Nat.mul_comm] using hmB),?_,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ hmR).2
    nlinarith only [h1']
  · apply (div_le_iff₀ hmR).2
    nlinarith only [h2']
  · apply (div_le_iff₀ (mul_pos hmR hτ)).2
    nlinarith only [h3']
  · apply (div_le_iff₀ (mul_pos hmR hτ)).2
    nlinarith only [h2']
  · nlinarith only [h4',mul_le_mul_of_nonneg_left hmBR hτ.le]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileMergeStep
section
namespace OAI
namespace Falconer
open Set
theorem exists_superlinear_merge_left {f : ℝ → ℝ} (hf : Continuous f)
    {a c b s ε : ℝ} (hac : a < c) (hcb : c < b) (hε : 0 ≤ ε)
    (hab : s*(b-a) < f b-f a)
    (hk : intervalSecantSlope f c (b-c) < s)
    (herr : ∀ x ∈ Icc c b, -ε*(b-c) ≤ intervalSecantError f c (b-c) x) :
    ∃ u ∈ Ioo a c, f b-f u = s*(b-u) ∧
      ∀ x ∈ Icc u b, f u+s*(x-u)-ε*(b-u) ≤ f x := by
  let k := intervalSecantSlope f c (b-c)
  have hbc : b-c ≠ 0 := sub_ne_zero.mpr hcb.ne'
  have hkb : f b-f c = k*(b-c) := by
    dsimp [k,intervalSecantSlope]
    rw [show c+(b-c) = b by ring,div_mul_cancel₀ _ hbc]
  let g : ℝ → ℝ := fun x => f x-s*x-(f b-s*b)
  have hg : Continuous g := (hf.sub (continuous_const.mul continuous_id)).sub continuous_const
  have hga : g a < 0 := by dsimp [g]; nlinarith
  have hgc : 0 < g c := by
    have hm := mul_lt_mul_of_pos_right hk (sub_pos.mpr hcb)
    dsimp [g]
    change k*(b-c) < s*(b-c) at hm
    nlinarith [hkb]
  let Z := Icc a c ∩ {x | g x = 0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hZne : Z.Nonempty := by
    obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc hac.le hg.continuousOn ⟨hga.le,hgc.le⟩
    exact ⟨u,hu,hgu⟩
  obtain ⟨u,hu,hmax⟩ := hZ.exists_isGreatest hZne
  have hgu : g u = 0 := hu.2
  have hua : a < u := lt_of_le_of_ne hu.1.1 (by
    intro he
    have hz := hgu
    rw [← he] at hz
    linarith)
  have huc : u < c := lt_of_le_of_ne hu.1.2 (by
    intro he
    have hz := hgu
    rw [he] at hz
    linarith)
  have hleft : ∀ x ∈ Icc u c, 0 ≤ g x := by
    intro x hx
    by_contra hn
    have hneg : g x < 0 := lt_of_not_ge hn
    have hux : u < x := lt_of_le_of_ne hx.1 (by
      intro he
      rw [← he,hgu] at hneg
      linarith)
    obtain ⟨v,hv,hgv⟩ := intermediate_value_Icc hx.2 hg.continuousOn ⟨hneg.le,hgc.le⟩
    have hvZ : v ∈ Z := ⟨⟨hu.1.1.trans (hx.1.trans hv.1),hv.2⟩,hgv⟩
    have hle := hmax hvZ
    linarith [hv.1]
  refine ⟨u,⟨hua,huc⟩,?_,?_⟩
  · have hz := hgu
    dsimp [g] at hz
    linarith
  · intro x hx
    have hz := hgu
    dsimp [g] at hz
    by_cases hxc : x ≤ c
    · have hgx := hleft x ⟨hx.1,hxc⟩
      dsimp [g] at hgx
      have heps := mul_nonneg hε (sub_nonneg.mpr (hx.1.trans hx.2))
      nlinarith
    · have hx' : x ∈ Icc c b := ⟨le_of_not_ge hxc,hx.2⟩
      have he := herr x hx'
      change -ε*(b-c) ≤ f x-f c-k*(x-c) at he
      have hslope := mul_le_mul_of_nonneg_right hk.le (sub_nonneg.mpr hx.2)
      change k*(b-x) ≤ s*(b-x) at hslope
      have herrscale := mul_le_mul_of_nonneg_left (sub_le_sub_left huc.le b) hε
      nlinarith [hkb]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ProfileMergeCutoff
section
namespace OAI
namespace Falconer
open Set
theorem exists_superlinear_merge_above_cutoff {f : ℝ → ℝ} (hf : Continuous f)
    {c b s t m ε η : ℝ} (hcb : c < b) (hc : 0 < c) (hbm : b ≤ m)
    (hst : s < t) (hη : 0 ≤ η) (hf0 : f 0 = 0)
    (hlower : ∀ x ∈ Icc 0 m, t*x-ε*m ≤ f x)
    (hcut : ε*m/(t-s) < b)
    (hk : intervalSecantSlope f c (b-c) < s)
    (herr : ∀ x ∈ Icc c b, -η*(b-c) ≤ intervalSecantError f c (b-c) x) :
    ∃ u ∈ Ioo 0 c, f b-f u = s*(b-u) ∧ b-c ≤ b-u ∧
      ∀ x ∈ Icc u b, f u+s*(x-u)-η*(b-u) ≤ f x := by
  have hmul := (div_lt_iff₀ (sub_pos.mpr hst)).mp hcut
  have hb := hlower b ⟨(hc.trans hcb).le,hbm⟩
  have hwhole : s*(b-0) < f b-f 0 := by rw [hf0]; nlinarith
  obtain ⟨u,hu,hs,he⟩ := exists_superlinear_merge_left hf hc hcb hη hwhole hk herr
  exact ⟨u,hu,hs,sub_le_sub_left hu.2.le b,he⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileMerging
section
namespace OAI
namespace Falconer
open Set
theorem merge_profile_cells {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {H η m ε s t : ℝ} (hH : 0 < H) (hη : 0 < η) (hm : 0 < m)
    (hε : 0 ≤ ε) (hst : s < t) (hf0 : f 0 = 0)
    (hlower : ∀ x ∈ Icc 0 m, t*x-ε*m ≤ f x) :
    ∀ (S : List (ℝ × ℝ)) (b : ℝ), 0 ≤ b → b ≤ m →
      ProfileCellFamily f H (η*H) η m b S →
      ∃ R : List (ℝ × ℝ), StructuredProfilePieces f (η*H) (2*η) s b R ∧
        (S.map Prod.snd).sum-η*H*(S.length : ℝ)-ε*m/(t-s) ≤ (R.map Prod.snd).sum := by
  let r := η*H
  let q := ε*m/(t-s)
  have hr : 0 < r := mul_pos hη hH
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hε hm.le) (sub_pos.mpr hst).le
  suffices hmain : ∀ n : ℕ, ∀ (S : List (ℝ × ℝ)), S.length = n →
      ∀ b : ℝ, 0 ≤ b → b ≤ m → ProfileCellFamily f H r η m b S →
      ∃ R, StructuredProfilePieces f r (2*η) s b R ∧
        (S.map Prod.snd).sum-r*(S.length : ℝ)-q ≤ (R.map Prod.snd).sum by
    intro S b hb hbm hF
    exact hmain S.length S rfl b hb hbm hF
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn b hb hbm hF
    rcases List.eq_nil_or_concat S with he | ⟨P,c,he⟩
    · subst S
      refine ⟨[],StructuredProfilePieces.nil _ _ _ _ _,?_⟩
      simpa using neg_nonpos.mpr hq
    · rw [he] at hn hF ⊢
      simp only [List.concat_eq_append] at hn hF ⊢
      have hc : c ∈ P++[c] := by simp
      have hcB := hF.bounds c hc
      have hcpos : 0 < c.2 := hr.trans_le hcB.2.2.1
      have hPlt : P.length < n := by
        have hh : P.length+1 = n := by simpa only [List.length_append,List.length_singleton] using hn
        omega
      have hPO := (List.pairwise_append.mp hF.ordered).1
      have hcross : ∀ d ∈ P, d.1+H ≤ c.1 := by
        intro d hd
        exact (List.pairwise_append.mp hF.ordered).2.2 d hd c (by simp)
      have hPF : ProfileCellFamily f H r η m c.1 P := by
        refine ⟨hPO,?_,?_⟩
        · intro d hd
          have hdB := hF.bounds d (by simp [hd])
          exact ⟨hdB.1,hdB.2.1,hdB.2.2.1,hdB.2.2.2.1,
            (add_le_add le_rfl hdB.2.2.2.1).trans (hcross d hd)⟩
        · intro d hd
          exact hF.linear d (by simp [hd])
      have hclin := hF.active_linear hη hH hc
      by_cases hs : s ≤ intervalSecantSlope f c.1 c.2
      · obtain ⟨R,hR,hlen⟩ := ih P.length hPlt P rfl c.1 hcB.1 (by linarith [hcB.2.1]) hPF
        refine ⟨R++[c],hR.append_interval c le_rfl hcB.2.2.2.2 hcB.2.2.1 hcB.1
          (Or.inl ⟨hs,hclin⟩) hcpos.le,?_⟩
        simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
          List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
        nlinarith
      · have hslow : intervalSecantSlope f c.1 c.2 < s := lt_of_not_ge hs
        let D := c.1+c.2
        have hD : 0 < D := by dsimp [D]; linarith [hcB.1]
        have hSD : ∀ d ∈ P++[c], d.1+d.2 ≤ D ∧ 0 ≤ d.2 := by
          intro d hd
          have hdB := hF.bounds d hd
          refine ⟨?_,hr.le.trans hdB.2.2.1⟩
          rcases List.mem_append.mp hd with hd | hd
          · have hdc := hcross d hd
            dsimp [D]
            linarith [hdB.2.2.2.1]
          · have hed : d = c := by simpa only [List.mem_singleton] using hd
            subst d
            exact le_rfl
        by_cases hcut : D ≤ q
        · have hsum := ordered_interval_length_le hD.le hF.actual_ordered (by
            intro d hd
            exact ⟨(hF.bounds d hd).1,hSD d hd⟩)
          refine ⟨[],StructuredProfilePieces.nil _ _ _ _ _,?_⟩
          simp only [List.map_nil,List.sum_nil]
          have hrcount : 0 ≤ r*((P++[c]).length : ℝ) := mul_nonneg hr.le (by positivity)
          linarith
        · have hwhole : s*D < f D := by
            have hlow := hlower D ⟨hD.le,hcB.2.2.2.2.trans hbm⟩
            have hqD : ε*m < D*(t-s) := (div_lt_iff₀ (sub_pos.mpr hst)).mp (lt_of_not_ge hcut)
            nlinarith
          have hc0 : 0 < c.1 := by
            by_contra hh
            have he0 : c.1 = 0 := le_antisymm (le_of_not_gt hh) hcB.1
            have hs' := (div_lt_iff₀ hcpos).mp hslow
            change (f (c.1+c.2)-f c.1)/c.2 < s at hslow
            rw [he0,hf0,zero_add] at hs'
            dsimp [D] at hwhole
            rw [he0,zero_add] at hwhole
            linarith
          have hterm : ∀ x ∈ Icc c.1 D,
              -(2*η)*(D-c.1) ≤ intervalSecantError f c.1 (D-c.1) x := by
            intro x hx
            have hh := (abs_le.mp (hclin x hx)).1
            simpa only [D,add_sub_cancel_left,neg_mul] using hh
          have hslow' : intervalSecantSlope f c.1 (D-c.1) < s := by
            simpa only [D,add_sub_cancel_left] using hslow
          obtain ⟨u,hu,hend,hw,huerr⟩ := exists_superlinear_merge_above_cutoff hf.continuous
            (show c.1 < D by dsimp [D]; linarith) hc0
            (hcB.2.2.2.2.trans hbm) hst (by positivity : 0 ≤ 2*η) hf0 hlower
            (lt_of_not_ge hcut) hslow' hterm
          let Q := clipProfilePrefix u r (P++[c])
          have hQF : ProfileCellFamily f H r η m u Q := hF.clip
          have hQlt : Q.length < n := by
            rw [← hn]
            exact clipProfilePrefix_length_lt hr (fun d hd => (hF.bounds d hd).2.2.1)
              ⟨c,hc,hu.2.le⟩
          obtain ⟨R,hR,hlen⟩ := ih Q.length hQlt Q rfl u hu.1.le
            (hu.2.le.trans (by linarith [hcB.2.1])) hQF
          have hdu : 0 < D-u := by dsimp [D]; linarith [hu.2]
          have heSlope : intervalSecantSlope f u (D-u) = s := by
            unfold intervalSecantSlope
            rw [show u+(D-u) = D by ring]
            exact (div_eq_iff hdu.ne').2 hend
          have hpiece : ∀ x ∈ Icc u (u+(D-u)),
              -(2*η)*(D-u) ≤ intervalSecantError f u (D-u) x := by
            intro x hx
            rw [show u+(D-u) = D by ring] at hx
            have hh := huerr x hx
            unfold intervalSecantError
            rw [heSlope]
            linarith
          have hnew := hR.append_interval (b := b) (u,D-u) le_rfl
            (by dsimp; linarith [hcB.2.2.2.2])
            (by dsimp [D] at hw; dsimp; linarith [hcB.2.2.1]) hu.1.le
            (Or.inr ⟨heSlope,hpiece⟩) hdu.le
          refine ⟨R++[(u,D-u)],hnew,?_⟩
          have hloss := clipProfilePrefix_loss hr.le (hu.2.le.trans (by dsimp [D]; linarith))
            hF.actual_ordered hSD
          have hcount : ((Q.length : ℕ) : ℝ)+1 ≤ ((P++[c]).length : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (show Q.length < (P++[c]).length by simpa [hn] using hQlt)
          have hcost := mul_le_mul_of_nonneg_left hcount hr.le
          simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
          change (P++[c] |>.map Prod.snd).sum ≤ (Q.map Prod.snd).sum+(D-u)+r at hloss
          simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at hloss
          nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileDecomposition
section
namespace OAI
namespace Falconer
open Set
private theorem equal_width_sum (H : ℝ) (S : List (ℝ × ℝ))
    (hw : ∀ c ∈ S, c.2 = H) : (S.map Prod.snd).sum = H*(S.length : ℝ) := by
  induction S with
  | nil => simp
  | cons c S ih =>
    have ht := ih (fun d hd => hw d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [hw c (by simp),ht]
    ring
theorem quantitative_profile_slope_decomposition {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (f : ℝ → ℝ), LipschitzWith 2 f →
      ∀ (m ε s t : ℝ), 0 < m → 0 ≤ ε → s < t → f 0 = 0 →
      (∀ x ∈ Icc 0 m, t*x-ε*m ≤ f x) →
      ∃ R : List (ℝ × ℝ), StructuredProfilePieces f (τ*m) (2*η) s m R ∧
        m*(1-η^2-η-ε/(t-s)) ≤ (R.map Prod.snd).sum := by
  obtain ⟨τ,hτ,ht⟩ := quantitative_uniform_linear_decomposition (sq_pos_of_pos hη)
  refine ⟨η*τ,mul_pos hη hτ,?_⟩
  intro f hf m ε s t hm hε hst hf0 hlower
  obtain ⟨S,⟨H,hH,hHm,hHlow,hwidth⟩,hord,hcover,hcells⟩ := ht f hf 0 m hm
  have hF : ProfileCellFamily f H (η*H) η m m S := by
    constructor
    · apply hord.imp_of_mem
      intro c d hc _ hcd
      simpa only [hwidth c hc] using hcd
    · intro c hc
      have hb := hcells c hc
      have he := hwidth c hc
      refine ⟨hb.1,?_,?_,he.le,?_⟩
      · simpa only [zero_add,he] using hb.2.1
      · rw [he]
        nlinarith [mul_le_mul_of_nonneg_right hη1 hH.le]
      · simpa only [zero_add] using hb.2.1
    · intro c hc x hx
      have he := hwidth c hc
      simpa only [he] using (hcells c hc).2.2.2 x (by simpa only [he] using hx)
  obtain ⟨R,hR,hlen⟩ := merge_profile_cells hf hH hη hm hε hst hf0 hlower S m hm.le le_rfl hF
  have hsum := equal_width_sum H S hwidth
  have hsumBound : (S.map Prod.snd).sum ≤ m := by
    simpa only [sub_zero] using ordered_interval_length_le hm.le hord (by
      intro c hc
      have hb := hcells c hc
      exact ⟨hb.1,by simpa only [zero_add] using hb.2.1,by rw [hwidth c hc]; exact hH.le⟩)
  have hcost : η*H*(S.length : ℝ) ≤ η*m := by
    calc
      _ = η*(S.map Prod.snd).sum := by rw [hsum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumBound hη.le
  refine ⟨R,⟨hR.ordered,?_,hR.alternatives⟩,?_⟩
  · intro c hc
    have hb := hR.bounds c hc
    refine ⟨hb.1,hb.2.1,?_⟩
    have he := mul_le_mul_of_nonneg_left hHlow hη.le
    nlinarith [hb.2.2]
  · have he : m*(1-η^2-η-ε/(t-s)) = m*(1-η^2)-η*m-ε*m/(t-s) := by ring
    rw [he]
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileBetweenNodes
section
namespace OAI
namespace Falconer.Regularization
theorem finiteRampProfile_affine_on_block (d c : ℕ → ℝ) {K i : ℕ}
    (hd : Antitone d) (hi : i < K) {u : ℝ} (hu : d (i+1) ≤ u ∧ u ≤ d i) :
    finiteRampProfile d c K u = finiteRampProfile d c K (d (i+1))+c i*(u-d (i+1)) := by
  classical
  have hr (j : ℕ) : intervalRamp (d (j+1)) (d j) u-
      intervalRamp (d (j+1)) (d j) (d (i+1)) =
      if j = i then u-d (i+1) else 0 := by
    unfold intervalRamp
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl,min_eq_left hu.2,min_eq_right hu.1,
        min_eq_left (hd (Nat.le_succ i)),min_self]
      ring
    · rw [if_neg hj]
      rcases lt_or_gt_of_ne hj with hj | hj
      · have h1 := hu.2.trans (hd (Nat.succ_le_of_lt hj))
        have h2 := hu.2.trans (hd (Nat.le_of_lt hj))
        have h3 := hd (show j+1 ≤ i+1 by omega)
        have h4 := hd (show j ≤ i+1 by omega)
        rw [min_eq_left h2,min_eq_left h1,min_eq_left h4,min_eq_left h3]
        ring
      · have h1 := (hd (show i+1 ≤ j by omega)).trans hu.1
        have h2 := (hd (show i+1 ≤ j+1 by omega)).trans hu.1
        have h3 := hd (show i+1 ≤ j by omega)
        have h4 := hd (show i+1 ≤ j+1 by omega)
        rw [min_eq_right h1,min_eq_right h2,min_eq_right h3,min_eq_right h4]
        ring
  have he : finiteRampProfile d c K u-finiteRampProfile d c K (d (i+1)) =
      ∑ j ∈ Finset.range K, c j*(intervalRamp (d (j+1)) (d j) u-
        intervalRamp (d (j+1)) (d j) (d (i+1))) := by
    simp only [finiteRampProfile,← Finset.sum_sub_distrib,mul_sub]
  simp_rw [hr] at he
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji])
    (fun hni => False.elim (hni (Finset.mem_range.mpr hi)))] at he
  simp only [ite_true] at he
  linarith
theorem exists_profile_block (d : ℕ → ℝ) (_hd : Antitone d) (K : ℕ) {u : ℝ}
    (hu : d K ≤ u ∧ u ≤ d 0) :
    u = d 0 ∨ ∃ i < K, d (i+1) ≤ u ∧ u ≤ d i := by
  induction K with
  | zero => exact Or.inl (le_antisymm hu.2 hu.1)
  | succ K ih =>
    by_cases hlast : u ≤ d K
    · exact Or.inr ⟨K,Nat.lt_succ_self K,hu.1,hlast⟩
    · rcases ih ⟨(le_of_not_ge hlast),hu.2⟩ with he | ⟨i,hi,hui⟩
      · exact Or.inl he
      · exact Or.inr ⟨i,Nat.lt_succ_of_lt hi,hui⟩
theorem finiteRampProfile_lower_between_nodes (d c : ℕ → ℝ) (K : ℕ)
    (hd : Antitone d) {t A u : ℝ}
    (hnodes : ∀ i ≤ K, t*d i-A ≤ finiteRampProfile d c K (d i))
    (hu : d K ≤ u ∧ u ≤ d 0) : t*u-A ≤ finiteRampProfile d c K u := by
  rcases exists_profile_block d hd K hu with rfl | ⟨i,hi,hui⟩
  · exact hnodes 0 (Nat.zero_le _)
  · have hlow := hnodes (i+1) hi
    have hhigh := hnodes i hi.le
    have hf := finiteRampProfile_affine_on_block d c hd hi hui
    by_cases hs : t ≤ c i
    · have hm := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hui.1)
      nlinarith
    · have hf' := finiteRampProfile_affine_on_block d c hd hi
        (show d (i+1) ≤ d i ∧ d i ≤ d i from ⟨hd (Nat.le_succ i),le_rfl⟩)
      have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hui.2)
      nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileLowerBound
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem regularizedProfile_lower_from_ratios {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    {B : ℕ} (hB : 0 < B) (p : CellPath d) {t A : ℝ}
    (hbound : ∀ i ≤ N/B+1,
      (blockProduct L F N B i p : ℝ)/(blockProduct L F N B (N/B+1) p : ℝ) ≤
        (2 : ℝ)^(A-t*(blockDepth N B i : ℝ)))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    t*x-A/(N : ℝ) ≤ regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnodes : ∀ i ≤ N/B+1, (t/(N : ℝ))*(blockDepth N B i : ℝ)-A/(N : ℝ) ≤
      regularizedProfile L F N B (N/B+1) p (blockDepth N B i) := by
    intro i hi
    have hb := regularizedProfile_lower_of_ratio_bound hN hL F hB p hi (hbound i hi)
    rw [show (t/(N : ℝ))*(blockDepth N B i : ℝ)-A/(N : ℝ) =
        (t*(blockDepth N B i : ℝ)-A)/(N : ℝ) by ring]
    apply (div_le_iff₀ hNR).2
    nlinarith
  have hbetween : (blockDepth N B (N/B+1) : ℝ) ≤ (N : ℝ)*x ∧
      (N : ℝ)*x ≤ (blockDepth N B 0 : ℝ) := by
    simp only [blockDepth_terminal N hB,Nat.cast_zero,blockDepth,Nat.zero_mul,Nat.sub_zero]
    constructor
    · exact mul_nonneg hNR.le hx.1
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 hNR.le]
  have hp := finiteRampProfile_lower_between_nodes
    (fun i => (blockDepth N B i : ℝ)) (fun i => blockSlope L F N B i p) (N/B+1)
    (fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)) hnodes hbetween
  have he : (t/(N : ℝ))*((N : ℝ)*x)-A/(N : ℝ) = t*x-A/(N : ℝ) := by
    field_simp
  change t*x-A/(N : ℝ) ≤ finiteRampProfile _ _ _ _
  rw [← he]
  exact hp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileScaleSelection
section
namespace OAI
namespace Falconer.Regularization
theorem planar_profile_scale_selection {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (N : ℕ), 0 < N → ∀ L : Finset (CellPath 2),
      L ⊆ cubePaths 2 N → ∀ (F : CellPath 2 → List ℕ) (B : ℕ), 0 < B →
      ∀ (p : CellPath 2) (ε s t : ℝ), 0 ≤ ε → s < t →
      (∀ i ≤ N/B+1,
        (blockProduct L F N B i p : ℝ)/(blockProduct L F N B (N/B+1) p : ℝ) ≤
          (2 : ℝ)^(ε*(N : ℝ)-t*(blockDepth N B i : ℝ))) →
      ∃ R : List (ℝ × ℝ),
        StructuredProfilePieces (fun x => regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x))
          τ (2*η) s 1 R ∧
        1-η^2-η-ε/(t-s) ≤ (R.map Prod.snd).sum := by
  obtain ⟨τ,hτ,ht⟩ := quantitative_profile_slope_decomposition hη hη1
  refine ⟨τ,hτ,?_⟩
  intro N hN L hL F B hB p ε s t hε hst hcounts
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hlo : ∀ x ∈ Set.Icc (0 : ℝ) 1, t*x-ε*1 ≤
      regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x) := by
    intro x hx
    have hh := regularizedProfile_lower_from_ratios hN hL F hB p hcounts hx
    simpa only [mul_div_cancel_right₀ ε hNR,mul_one] using hh
  have hz : (fun x : ℝ => regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x)) 0 = 0 := by
    simp [regularizedProfile_zero]
  have hd := ht (fun x => regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x))
    (planarProfile_lipschitz hN hL F B (N/B+1) p) 1 ε s t (by norm_num) hε hst hz hlo
  simpa only [mul_one,one_mul] using hd
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.UniformProfileGain
section
namespace OAI
namespace Falconer
open Set Regularization
theorem uniform_profile_endpoint_gain {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 (m*B) →
    (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1) ≤ (2:ℝ)^((lam/4)*(m*B:ℕ)) ∧
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
      (∀ i ≤ m+1,
        (blockProduct L (blockLabel L (m*B) B f (m+1)) (m*B) B i p:ℝ)/
          (blockProduct L (blockLabel L (m*B) B f (m+1)) (m*B) B (m+1) p:ℝ) ≤
        (2:ℝ)^(lam*(m*B:ℕ)-t*(blockDepth (m*B) B i:ℝ))) →
      ProfileEndpointBound (m*B) B (m+1) L f p Q m 0 s ((2:ℝ)^(lam*(m*B:ℕ)))
        ((2:ℝ)^((s+ζ)*(m*B:ℕ))) := by
  obtain ⟨eg,η,Ng,heg,heg1,hη,hNg,hendpoint⟩ := rounded_profile_endpoint_gain hκ hκ1
  obtain ⟨α,hα,hακ,hαη,hαe⟩ := exists_profile_gain_accuracy hκ hη heg
  have hα1 : α ≤ 1 := by linarith
  obtain ⟨τ,hτ,hselect⟩ := planar_profile_scale_selection hα hα1
  let J := Nat.ceil (1/τ)
  obtain ⟨β,hβ,hβα,hβη,hβe⟩ := exists_profile_gain_budget hα hκ hη heg hτ J
  obtain ⟨B,hB,hBeven,lam,hlam,N0,hN0,hbudget⟩ := exists_profile_application_budget hβ J
  obtain ⟨M,hM,hgrid⟩ := exists_incidence_profile_grid_threshold hα hτ hκ Ng N0
  refine ⟨B,hB,hBeven,lam,η*κ/2,hlam,by positivity,M,hM,?_⟩
  intro m hm L hL
  have hm0 : 0 < m := hM.trans_le hm
  have hNmin := (hgrid m hm B hB).1
  have hentry := (hbudget m hm0 hNmin).2.2.2.2
  rw [Nat.mul_comm B m] at hentry
  refine ⟨hentry,?_⟩
  intro f p Q hQ hcounts
  let N := m*B
  let K := m+1
  let F := blockLabel L N B f K
  let g := fun x => regularizedProfile L F N B K p ((N:ℝ)*x)
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K
  let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
  have hN : 0 < N := Nat.mul_pos hm0 hB
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hNmin,hmesh,herror,hslack,hround,hlarge⟩ := hgrid m hm B hB
  have hb := hbudget m hm0 hNmin
  dsimp only at hb
  rw [Nat.mul_comm B m] at hb
  change (∀ j ≤ 2*J+1, W j ≤ (2:ℝ)^(β*(N:ℝ))) ∧
    (∀ j ≤ 2*J, ∀ A : ℝ, profileGeometryConstant K B (W j) A ≤ (2:ℝ)^((4*β)*(N:ℝ)+A)) ∧
    640*((N:ℝ)+3) ≤ (2:ℝ)^(β*(N:ℝ)) ∧ (43264*H^4)^(2*J) ≤ (2:ℝ)^(β*(N:ℝ)) ∧
    G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) at hb
  have hlamβ : lam ≤ β := by
    have hh := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp (hb.1 0 (by omega))
    change lam*(N:ℝ) ≤ β*(N:ℝ) at hh
    exact (mul_le_mul_iff_left₀ hNR).mp hh
  have hK : N/B+1 = K := by dsimp [N,K]; rw [Nat.mul_div_cancel m hB]
  have hcounts' : ∀ i ≤ N/B+1,
      (blockProduct L F N B i p:ℝ)/(blockProduct L F N B (N/B+1) p:ℝ) ≤
        (2:ℝ)^(lam*(N:ℝ)-t*(blockDepth N B i:ℝ)) := by
    rw [hK]
    exact hcounts
  obtain ⟨S,hS,hcover⟩ := hselect N hN L hL F B hB p lam (s+κ) t hlam.le (by linarith) hcounts'
  rw [hK] at hS
  change StructuredProfilePieces g τ (2*α) (s+κ) 1 S at hS
  let χ := α^2+α+lam/(t-(s+κ))
  have hcover' : 1-χ ≤ (S.map Prod.snd).sum := by
    dsimp [χ]
    linarith only [hcover]
  have hgrowth : t-lam ≤ g 1 := by
    have hh := regularizedProfile_lower_from_ratios hN hL F hB p hcounts'
      (x := 1) (show (1:ℝ) ∈ Icc 0 1 by simp)
    rw [hK] at hh
    simpa only [g,mul_one,mul_div_cancel_right₀ lam hNR.ne'] using hh
  have hcount : S.length ≤ J := by
    have hh := ordered_interval_count_bound (by norm_num : (0:ℝ) ≤ 1) hS.ordered
      (fun c hc => ⟨(hS.bounds c hc).1,(hS.bounds c hc).2.1,hτ.le.trans (hS.bounds c hc).2.2⟩)
      (fun c hc => (hS.bounds c hc).2.2)
    have hh' : (S.length:ℝ) ≤ 1/τ := by
      apply (le_div_iff₀ hτ).2
      simpa only [sub_zero,mul_comm] using hh
    exact Nat.cast_le.mp (hh'.trans (Nat.le_ceil _))
  have hround' : (2/(m:ℝ))*(S.length:ℝ) ≤ α := by
    have hcountR : (S.length:ℝ) ≤ 1/τ := by
      have hh := ordered_interval_count_bound (by norm_num : (0:ℝ) ≤ 1) hS.ordered
        (fun c hc => ⟨(hS.bounds c hc).1,(hS.bounds c hc).2.1,hτ.le.trans (hS.bounds c hc).2.2⟩)
        (fun c hc => (hS.bounds c hc).2.2)
      apply (le_div_iff₀ hτ).2
      simpa only [sub_zero,mul_comm] using hh
    calc
      _ ≤ (2/(m:ℝ))*(1/τ) := mul_le_mul_of_nonneg_left hcountR (by positivity)
      _ = 2/((m:ℝ)*τ) := by ring
      _ ≤ α := hround
  obtain ⟨hweak,hgain⟩ := profile_gain_parameters_close hκ hκ1 hα hακ hαη
    hβα hβη hlam.le hlamβ (show s ≤ 1 by linarith) ht
  exact hendpoint m B hm0 hB hBeven L hL f p Q hQ s t (2*α) τ β lam χ α (η*κ/2)
    hs hs1 (by positivity) hτ hβ hlam J S hS hgrowth hcover' ht hweak hmesh
    (by exact (le_of_eq (by ring)).trans (herror.trans_eq (by ring))) hslack hround' (by linarith) hcount hlarge hβe
    (by nlinarith only [hαe]) (by exact (le_of_eq (by ring)).trans (hgain.trans_eq (by ring)))
    ⟨hb.2.1,hb.2.2.1,hb.2.2.2.1⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.InitialProfileClass
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem block_profile_ratios_from_prefix {N B : ℕ} (hB : 0 < B)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) {p : CellPath 2} (hp : p ∈ L)
    {A D t : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hmass : (L.card:ℝ) ≤ D*((classLeaves L (blockLabel L N B f (N/B+1))
      (blockLabel L N B f (N/B+1) p)).card:ℝ))
    (hprefix : ∀ k ≤ N, ∀ q : CellPath 2,
      ((prefixFiber L k q).card:ℝ) ≤ A*(2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ)) :
    ∀ i ≤ N/B+1,
      (blockProduct L (blockLabel L N B f (N/B+1)) N B i p:ℝ)/
        (blockProduct L (blockLabel L N B f (N/B+1)) N B (N/B+1) p:ℝ) ≤
      ((2:ℝ)^(N/B+1)*D*A)*(2:ℝ)^(-t*(blockDepth N B i:ℝ)) := by
  intro i hi
  let K := N/B+1
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  have hpC : p ∈ C := by simp [C,classLeaves,hp]
  have hCsub : C ⊆ L := Finset.filter_subset _ _
  have hc := blockClass_leaf_count hL B f K p hi (Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  have hr := blockClass_root_count hL hB f hp
  apply (div_le_iff₀ (Nat.cast_pos.mpr (blockProduct_pos L F N B K p))).2
  calc
    (blockProduct L F N B i p:ℝ) ≤ ((prefixFiber C (blockDepth N B i)
        (p.take (blockDepth N B i))).card:ℝ) := Nat.cast_le.mpr hc.1
    _ ≤ ((prefixFiber L (blockDepth N B i) (p.take (blockDepth N B i))).card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hCsub))
    _ ≤ A*(2:ℝ)^(-t*(blockDepth N B i:ℝ))*(L.card:ℝ) :=
      hprefix _ (Nat.sub_le N _) _
    _ ≤ A*(2:ℝ)^(-t*(blockDepth N B i:ℝ))*(D*(C.card:ℝ)) := by gcongr
    _ ≤ A*(2:ℝ)^(-t*(blockDepth N B i:ℝ))*(D*((2:ℝ)^K*
        (blockProduct L F N B K p:ℝ))) := by
      gcongr
      exact_mod_cast hr.2
    _ = _ := by ring
theorem exists_initial_profile_class {N B : ℕ} (hB : 0 < B)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hLne : L.Nonempty)
    {A t lam : ℝ} (hA : 0 ≤ A)
    (hprefix : ∀ k ≤ N, ∀ q : CellPath 2,
      ((prefixFiber L k q).card:ℝ) ≤ A*(2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ))
    (hcost : (2:ℝ)^(N/B+1)*((2*B+1:ℕ):ℝ)^(N/B+1)*A ≤ (2:ℝ)^(lam*(N:ℝ))) :
    ∃ p ∈ L,
      (L.card:ℝ) ≤ ((2*B+1:ℕ):ℝ)^(N/B+1)*
        ((classLeaves L (blockLabel L N B (fun _ => []) (N/B+1))
          (blockLabel L N B (fun _ => []) (N/B+1) p)).card:ℝ) ∧
      ∀ i ≤ N/B+1,
        (blockProduct L (blockLabel L N B (fun _ => []) (N/B+1)) N B i p:ℝ)/
          (blockProduct L (blockLabel L N B (fun _ => []) (N/B+1)) N B (N/B+1) p:ℝ) ≤
        (2:ℝ)^(lam*(N:ℝ)-t*(blockDepth N B i:ℝ)) := by
  obtain ⟨p,hp,hmass⟩ := exists_large_planar_block_class hL hLne B (N/B+1)
  have hmassR : (L.card:ℝ) ≤ ((2*B+1:ℕ):ℝ)^(N/B+1)*
      ((classLeaves L (blockLabel L N B (fun _ => []) (N/B+1))
        (blockLabel L N B (fun _ => []) (N/B+1) p)).card:ℝ) := by exact_mod_cast hmass
  refine ⟨p,hp,hmassR,?_⟩
  have hh := block_profile_ratios_from_prefix hB hL (fun _ => []) hp hA (by positivity) hmassR hprefix
  intro i hi
  calc
    _ ≤ ((2:ℝ)^(N/B+1)*((2*B+1:ℕ):ℝ)^(N/B+1)*A)*
        (2:ℝ)^(-t*(blockDepth N B i:ℝ)) := hh i hi
    _ ≤ (2:ℝ)^(lam*(N:ℝ))*(2:ℝ)^(-t*(blockDepth N B i:ℝ)) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LeafIncidenceGain
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem uniform_leaf_incidence_gain {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 (m*B) → L.Nonempty →
      (∀ k ≤ m*B, ∀ q : CellPath 2,
        ((prefixFiber L k q).card:ℝ) ≤
          (2:ℝ)^((lam/4)*(m*B:ℕ))*(2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ)) →
    ∀ Q : DyadicCube 2, Q.side = 1 →
    ∃ p ∈ L,
      let C := classLeaves L (blockLabel L (m*B) B (fun _ => []) (m+1))
        (blockLabel L (m*B) B (fun _ => []) (m+1) p);
      C.Nonempty ∧ (L.card:ℝ) ≤ (2:ℝ)^((lam/4)*(m*B:ℕ))*(C.card:ℝ) ∧
      ∀ a : ℝ, 0 < a → ∀ V : Space 2 → Finset (Space 2),
        QuarterPencilData (1/(2:ℝ)^(m*B+2)) s ((2:ℝ)^(lam*(m*B:ℕ))) a
          (quarterEndpointSet Q C 0 (m*B) []) V →
        (2:ℝ)^((s+ζ)*(m*B:ℕ)) ≤
          (((quarterEndpointSet Q C 0 (m*B) []).biUnion V).card:ℝ)/a := by
  obtain ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,hgain⟩ := uniform_profile_endpoint_gain hκ hκ1 hs hs1 ht
  refine ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,?_⟩
  intro m hm L hL hLne hprefix Q hQ
  have hm0 : 0 < m := hM.trans_le hm
  let N := m*B
  let K := m+1
  have hK : N/B+1 = K := by dsimp [N,K]; rw [Nat.mul_div_cancel m hB]
  obtain ⟨hlabel,hprofile⟩ := hgain m hm L hL
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hsmall : (2:ℝ)^(lam/4*(N:ℝ)) ≤ (2:ℝ)^(lam*(N:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hlam] : lam/4 ≤ lam) hN0)
  have hbase : (2:ℝ)^K*((2*B+1:ℕ):ℝ)^K ≤ (2:ℝ)^(lam/4*(N:ℝ)) := by
    apply le_trans _ hlabel
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [K]
    omega
  have hcost : (2:ℝ)^(N/B+1)*((2*B+1:ℕ):ℝ)^(N/B+1)*
      (2:ℝ)^((lam/4)*(N:ℝ)) ≤ (2:ℝ)^(lam*(N:ℝ)) := by
    rw [hK]
    calc
      _ ≤ (2:ℝ)^((lam/4)*(N:ℝ))*(2:ℝ)^((lam/4)*(N:ℝ)) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = (2:ℝ)^((lam/2)*(N:ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hlam] : lam/2 ≤ lam) hN0)
  obtain ⟨p,hp,hmass,hcounts⟩ := exists_initial_profile_class hB hL hLne (by positivity) hprefix hcost
  rw [hK] at hmass hcounts
  let C := classLeaves L (blockLabel L N B (fun _ => []) K) (blockLabel L N B (fun _ => []) K p)
  have hpC : p ∈ C := by simp [C,classLeaves,hp]
  have hlabel' : ((2*B+1:ℕ):ℝ)^K ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
    apply le_trans _ hbase
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨p,hp,⟨p,hpC⟩,hmass.trans (mul_le_mul_of_nonneg_right hlabel' (Nat.cast_nonneg _)),?_⟩
  intro a ha V hV
  have hb := hprofile (fun _ => []) p Q hQ hcounts
  have hzero : blockDepth N B m = 0 := by simp [blockDepth,N]
  have hroot : blockDepth N B 0 = N := by simp [blockDepth]
  have hW : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hsub : C ⊆ prefixFiber C 0 [] := by simp [prefixFiber_zero]
  have hmassSelf : ((prefixFiber C 0 []).card:ℝ) ≤ (2:ℝ)^(lam*(N:ℝ))*(C.card:ℝ) := by
    rw [prefixFiber_zero]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hW
  have hp0 : [] ∈ C.image (List.take (blockDepth N B m)) := by
    rw [hzero]
    exact Finset.mem_image.mpr ⟨p,hpC,by simp⟩
  have hv : QuarterPencilData (1/(2:ℝ)^(blockDepth N B 0-blockDepth N B m+2)) s
      ((2:ℝ)^(lam*(N:ℝ))) a (quarterEndpointSet Q C (blockDepth N B m) (blockDepth N B 0) []) V := by
    simpa only [hzero,hroot,Nat.sub_zero,N] using hV
  have hh := hb L (fun _ => []) p 0 [] hL hsub hmassSelf (Nat.zero_le _) [] hp0 a ha V hv
  simpa only [hzero,hroot,N] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LeafCenterIncidence
section
namespace OAI
namespace Falconer
open Set Regularization
theorem cube_center_incident {δ : ℝ} (hδ : 0 ≤ δ) (Q : DyadicCube 2)
    {x l : Space 2} (hx : x ∈ Q.carrier) (hl : |l 0| ≤ 1/2)
    (hi : TubeIncident δ x l) (hsmall : 16*δ ≤ Q.side) :
    TubeIncident Q.side Q.center l := by
  have hside : 0 ≤ Q.side := (by positivity : 0 ≤ 16*δ).trans hsmall
  have h0 := Q.center_coordinate_bound hx 0
  have h1 := Q.center_coordinate_bound hx 1
  have hres := tube_residual_le hδ (hl.trans (by norm_num)) hi
  have hm : |l 0*(x 0-Q.center 0)| ≤ Q.side/4 := by
    rw [abs_mul]
    calc
      _ ≤ (1/2)*(Q.side/2) := mul_le_mul hl h0 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hres' : |Q.center 1-l 0*Q.center 0-l 1| ≤ Q.side := by
    calc
      _ = |(x 1-l 0*x 0-l 1)+(Q.center 1-x 1)+l 0*(x 0-Q.center 0)| := by congr 1; ring
      _ ≤ |(x 1-l 0*x 0-l 1)+(Q.center 1-x 1)|+|l 0*(x 0-Q.center 0)| := abs_add_le _ _
      _ ≤ (|x 1-l 0*x 0-l 1|+|Q.center 1-x 1|)+|l 0*(x 0-Q.center 0)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 2*δ+Q.side/2+Q.side/4 := by rw [abs_sub_comm (Q.center 1)]; gcongr
      _ ≤ _ := by linarith
  have hden : 0 < Real.sqrt (1+(l 0)^2) := Real.sqrt_pos.mpr (by positivity)
  have hden1 : 1 ≤ Real.sqrt (1+(l 0)^2) := by
    exact (Real.one_le_sqrt).mpr (by nlinarith only [sq_nonneg (l 0)])
  apply (div_le_iff₀ hden).2
  exact hres'.trans (le_mul_of_one_le_right hside hden1)
theorem root_leaf_quarter_incident {N : ℕ} (Q : DyadicCube 2) (hQ : Q.side = 1)
    {r : CellPath 2} (hr : r ∈ cubePaths 2 N) {δ : ℝ} (hδ : 0 ≤ δ)
    {x l : Space 2} (hx : x ∈ (Q.descendant r).carrier) (hl : |l 0| ≤ 1/2)
    (hi : TubeIncident δ x l) (hsmall : 16*δ ≤ 1/(2:ℝ)^N) :
    TubeIncident (1/(2:ℝ)^(N+2)) (quarterEndpointPoint Q 0 [] r)
      (localCellLine 4 (Q.center 0) (Q.center 1) l) := by
  have hside : (Q.descendant r).side = 1/(2:ℝ)^N := by
    rw [Q.descendant_side,(mem_cubePaths _ _ _).mp hr,hQ]
  have hc := cube_center_incident hδ (Q.descendant r) hx hl hi (hside.symm ▸ hsmall)
  have hh := localCellLine_incident (by norm_num : (0:ℝ) < 4)
    (Q.center 0) (Q.center 1) (Q.descendant r).center l hc
  have hwidth : (Q.descendant r).side/4 = 1/(2:ℝ)^(N+2) := by
    rw [hside,pow_add]
    norm_num
    ring
  rw [hwidth] at hh
  simpa only [quarterEndpointPoint,pow_zero,div_one,DyadicCube.descendant] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LeafPencilTransport
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem quarterEndpointSet_root {N : ℕ} (Q : DyadicCube 2)
    {C : Finset (CellPath 2)} (hC : C ⊆ cubePaths 2 N) :
    quarterEndpointSet Q C 0 N [] = C.image (quarterEndpointPoint Q 0 []) := by
  have he : C.image (List.take N) = C := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      have hlen := (mem_cubePaths _ _ _).mp (hC hq)
      simpa only [← hlen,List.take_length] using hq
    · intro hp
      exact Finset.mem_image.mpr ⟨p,hp,by rw [← (mem_cubePaths _ _ _).mp (hC hp),List.take_length]⟩
  rw [quarterEndpointSet,prefixChildren,prefixFiber_zero,he]
theorem transport_pencils_to_leaf_centers {N : ℕ} (Q : DyadicCube 2)
    (hQ : Q.side = 1) (hcenter : Q.center = 0)
    (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    {C : Finset (CellPath 2)} (hCP : C ⊆ P.image l)
    {δ s K W a b : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hsmall : 16*δ ≤ 1/(2:ℝ)^N) (hsize : b ≤ W*a) (hbudget : K*4^s ≤ W)
    (V : Space 2 → Finset (Space 2))
    (hV : ∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
      InBoundedLineChart (V x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (V x) ∧
      NormalizedFiniteBallBound δ s K (V x) ∧
      ∀ u ∈ V x, |u 0| ≤ 1/2 ∧ TubeIncident δ x u) :
    ∃ T : Space 2 → Finset (Space 2),
      QuarterPencilData (1/(2:ℝ)^(N+2)) s W a (quarterEndpointSet Q C 0 N []) T ∧
      (((quarterEndpointSet Q C 0 N []).biUnion T).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := by
  have hCN : C ⊆ cubePaths 2 N := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hCP hr)
    exact (hleaf x hx).1
  let F := fun x => quarterEndpointPoint Q 0 [] (l x)
  let Z := quarterEndpointSet Q C 0 N []
  have hZP : Z ⊆ P.image F := by
    dsimp [Z]
    rw [quarterEndpointSet_root Q hCN]
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hCP hr)
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  let q := Function.invFunOn F (P : Set (Space 2))
  have hq (z : Space 2) (hz : z ∈ Z) : q z ∈ P ∧ F (q z) = z :=
    Function.invFunOn_pos (Finset.mem_image.mp (hZP hz))
  let A := localCellLine 4 0 0
  let T := fun z => (V (q z)).image A
  have hwidth : (1/(2:ℝ)^N)/4 = 1/(2:ℝ)^(N+2) := by rw [pow_add]; norm_num; ring
  have hδwidth : δ/4 ≤ 1/(2:ℝ)^(N+2) := by rw [← hwidth]; linarith
  refine ⟨T,?_,?_⟩
  · intro z hz
    obtain ⟨hqP,hqz⟩ := hq z hz
    obtain ⟨hlo,hhi,hchart,hsep,hball,hinc⟩ := hV (q z) hqP
    have hcard : ((T z).card:ℝ) = ((V (q z)).card:ℝ) := by
      dsimp [T,A]
      rw [Finset.card_image_of_injective _ (localCellLine_injective (by norm_num) 0 0)]
    refine ⟨hlo.trans_eq hcard.symm,hcard.trans_le (hhi.trans hsize),
      localCellLine_four_chart _ hchart,?_,?_,?_⟩
    · rw [← hwidth]
      exact localCellLine_four_separated _ hsep
    · have hb := localCellLine_four_regular hδ hs hK _ hball
      intro w r hr hr1
      have hh := hb w r (hδwidth.trans hr) hr1
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ δ/4).trans (hδwidth.trans hr)) _)) (Nat.cast_nonneg _))
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      have hv' := hinc v hv
      refine ⟨hv'.1,?_⟩
      have hh := root_leaf_quarter_incident Q hQ (hleaf (q z) hqP).1 hδ.le
        (hleaf (q z) hqP).2 hv'.1 hv'.2 hsmall
      simp only [hcenter,PiLp.zero_apply] at hh
      change TubeIncident _ (F (q z)) (A v) at hh
      simpa only [hqz] using hh
  · apply Nat.cast_le.mpr
    apply le_trans (Finset.card_le_card (show Z.biUnion T ⊆ (P.biUnion V).image A from ?_))
      Finset.card_image_le
    intro u hu
    obtain ⟨z,hz,hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨q z,(hq z hz).1,hv⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LeafPrefixPower
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem leaf_image_prefix_power_bound {δ t K : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    {P : Finset (Space 2)} (hball : NormalizedFiniteBallBound δ t K P)
    (Q : DyadicCube 2) (hQ : Q.side = 1) {N : ℕ}
    (l : Space 2 → CellPath 2) (hl : Set.InjOn l (P : Set (Space 2)))
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    (hsmall : δ ≤ 1/(2:ℝ)^N) :
    ∀ k ≤ N, ∀ p : CellPath 2,
      ((prefixFiber (P.image l) k p).card:ℝ) ≤
        (K*2^t)*(2:ℝ)^(-t*(k:ℝ))*((P.image l).card:ℝ) := by
  intro k hk p
  let r := 2/(2:ℝ)^k
  have hr : 0 < r := by dsimp [r]; positivity
  have hdr : δ ≤ r := by
    calc
      _ ≤ 1/(2:ℝ)^N := hsmall
      _ ≤ 1/(2:ℝ)^k := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
      _ ≤ _ := by
        dsimp [r]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hc : ((prefixFiber (P.image l) k p).card:ℝ) ≤ K*r^t*((P.image l).card:ℝ) := by
    by_cases hr1 : r ≤ 1
    · apply leaf_image_prefix_count_bound hδ (zero_le_one.trans hK) hball Q (by rw [hQ]; norm_num)
        hk hl hleaf hdr hr1
      rw [hQ]
      have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      dsimp [r]
      calc
        _ ≤ 2*(1/(2:ℝ)^k) := mul_le_mul_of_nonneg_right hsqrt (by positivity)
        _ = _ := by ring
    · have htotal : ((prefixFiber (P.image l) k p).card:ℝ) ≤ ((P.image l).card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hp : 1 ≤ r^t := Real.one_le_rpow (le_of_lt (lt_of_not_ge hr1)) ht
      exact htotal.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (one_le_mul_of_one_le_of_one_le hK hp))
  have hpow : r^t = (2:ℝ)^t*(2:ℝ)^(-t*(k:ℝ)) := by
    dsimp [r]
    rw [show (2:ℝ)/(2:ℝ)^k = 2*(1/(2:ℝ)^k) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),dyadic_inverse_power_eq]
  rw [hpow] at hc
  convert hc using 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CenteredPlanarIncidence
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem uniform_centered_planar_incidence {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ Q : DyadicCube 2, Q.side = 1 → Q.center = 0 →
    ∀ δ K a b : ℝ, 0 < δ → 1 ≤ K → 0 < a →
      16*δ ≤ 1/(2:ℝ)^(m*B) →
      K*2^t ≤ (2:ℝ)^((lam/4)*(m*B:ℕ)) →
      K*4^s ≤ (2:ℝ)^(lam*(m*B:ℕ)) → b ≤ (2:ℝ)^(lam*(m*B:ℕ))*a →
    ∀ P : Finset (Space 2), P.Nonempty → (∀ x ∈ P, x ∈ Q.carrier) →
      FiniteSeparatedAt (2/(2:ℝ)^(m*B)) P → NormalizedFiniteBallBound δ t K P →
    ∀ V : Space 2 → Finset (Space 2),
      (∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
        InBoundedLineChart (V x) ∧ FiniteSeparatedAt (1/(2:ℝ)^(m*B)) (V x) ∧
        NormalizedFiniteBallBound δ s K (V x) ∧
        ∀ u ∈ V x, |u 0| ≤ 1/2 ∧ TubeIncident δ x u) →
      (2:ℝ)^((s+ζ)*(m*B:ℕ)) ≤ ((P.biUnion V).card:ℝ)/a := by
  obtain ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,hgain⟩ := uniform_leaf_incidence_gain hκ hκ1 hs hs1 ht
  refine ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,?_⟩
  intro m hm Q hQ hcenter δ K a b hδ hK ha hsmall hpointbudget hpencilbudget hsize P hP hcarry hsep hball V hV
  have ht0 : 0 ≤ t := by linarith
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hsmall' : Real.sqrt 2*(Q.side/(2:ℝ)^(m*B)) < 2/(2:ℝ)^(m*B) := by
    rw [hQ]
    have hh : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
    have hp := mul_lt_mul_of_pos_right hh (show 0 < 1/(2:ℝ)^(m*B) by positivity)
    exact lt_of_eq_of_lt (by ring) (hp.trans_eq (by ring))
  obtain ⟨l,hleaf,hinj⟩ := exists_planar_leaf_injection hsep Q hQpos hcarry (m*B) hsmall'
  let L := P.image l
  have hL : L ⊆ cubePaths 2 (m*B) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact (hleaf x hx).1
  have hpref := leaf_image_prefix_power_bound hδ ht0 hK hball Q hQ l hinj hleaf
    (show δ ≤ 1/(2:ℝ)^(m*B) by linarith)
  have hpref' : ∀ k ≤ m*B, ∀ q : CellPath 2,
      ((prefixFiber L k q).card:ℝ) ≤ (2:ℝ)^((lam/4)*(m*B:ℕ))*
        (2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ) := by
    intro k hk q
    exact (hpref k hk q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpointbudget (by positivity)) (Nat.cast_nonneg _))
  obtain ⟨p,_,_,_,hCG⟩ := hgain m hm L hL (hP.image l) hpref' Q hQ
  let C := classLeaves L (blockLabel L (m*B) B (fun _ => []) (m+1))
    (blockLabel L (m*B) B (fun _ => []) (m+1) p)
  have hCP : C ⊆ P.image l := Finset.filter_subset _ _
  obtain ⟨T,hT,hunion⟩ := transport_pencils_to_leaf_centers Q hQ hcenter P l hleaf hCP
    hδ hs0 hK hsmall hsize hpencilbudget V hV
  exact (hCG a ha T hT).trans (div_le_div_of_nonneg_right hunion ha.le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidenceScaleChoice
section
namespace OAI
namespace Falconer
theorem incidence_block_scale_choice {B M : ℕ} (hB : 0 < B) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 1/(4*(2:ℝ)^(B*M))) :
    ∃ m : ℕ, M ≤ m ∧ 4*δ ≤ 1/(2:ℝ)^(m*B) ∧
      1/(2:ℝ)^(m*B) ≤ 4*(2:ℝ)^B*δ := by
  have hp : 1 < (2:ℝ)^B := one_lt_pow₀ (by norm_num) hB.ne'
  have hxM : ((2:ℝ)^B)^M ≤ 1/(4*δ) := by
    rw [← pow_mul]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*δ)).2
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(2:ℝ)^(B*M))).mp hsmall
    nlinarith only [hh]
  have hx1 : 1 ≤ 1/(4*δ) := (one_le_pow₀ hp.le).trans hxM
  obtain ⟨m,hmlo,hmhi⟩ := exists_nat_pow_near hx1 hp
  have hMm : M ≤ m := by
    by_contra h
    have hle : m+1 ≤ M := by omega
    have hh := pow_le_pow_right₀ hp.le hle
    exact (not_lt_of_ge (hh.trans hxM)) hmhi
  refine ⟨m,hMm,?_,?_⟩
  · rw [← pow_mul] at hmlo
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(m*B))).2
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 4*δ)).mp hmlo
    simpa only [mul_comm,Nat.mul_comm] using hh
  · rw [pow_succ,← pow_mul] at hmhi
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(m*B))).2
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < 4*δ)).mp hmhi
    convert hh.le using 1
    simp only [Nat.mul_comm]
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.OriginalPencilEqualization
section
namespace OAI
namespace Falconer
open scoped Classical
theorem original_pencil_equalization {δ s t K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 1 ≤ K) (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : P.Nonempty) (hPchart : InBoundedLineChart P) (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hV : ∀ x ∈ P, (V x).Nonempty ∧ InBoundedLineChart (V x) ∧
      FiniteSeparatedAt δ (V x) ∧ NormalizedFiniteBallBound δ s K (V x) ∧
      ∀ l ∈ V x, TubeIncident δ x l) :
    let M := Nat.ceil ((4/δ+1)^2)
    let J : ℝ := (Nat.log 2 M+1:ℕ)
    ∃ k : ℕ, ∃ R : Finset (Space 2), ∃ U : Space 2 → Finset (Space 2),
      R.Nonempty ∧ R ⊆ P ∧ InBoundedLineChart R ∧ FiniteSeparatedAt δ R ∧
      NormalizedFiniteBallBound δ t (K*J) R ∧
      1 ≤ 2*K*δ^s*(2:ℝ)^k ∧
      (∀ x ∈ R, (U x).card = 2^k ∧ InBoundedLineChart (U x) ∧
        FiniteSeparatedAt δ (U x) ∧ NormalizedFiniteBallBound δ s (2*K) (U x) ∧
        ∀ l ∈ U x, TubeIncident δ x l) ∧
      ((R.biUnion U).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := by
  dsimp only
  let M := Nat.ceil ((4/δ+1)^2)
  let J : ℝ := (Nat.log 2 M+1:ℕ)
  have hmax (x : Space 2) (hx : x ∈ P) : (V x).card ≤ M := by
    have hbound : ∀ l ∈ V x, dist l 0 ≤ 2 := by
      intro l hl
      have hb := (hV x hx).2.1 l hl
      have hd := planar_dist_le_coordinate_sum l 0
      simp only [PiLp.zero_apply,sub_zero] at hd
      linarith only [hd,hb.1,hb.2]
    have hh := separated_ball_card (V x) 0 hδ (by norm_num : (0:ℝ) ≤ 2)
      ((hV x hx).2.2.1) hbound
    norm_num only [show (2:ℝ)*2 = 4 by norm_num] at hh
    exact Nat.cast_le.mp (hh.trans (Nat.le_ceil _))
  obtain ⟨k,R,U,hR,hRP,hsize,hU⟩ := exists_equal_size_tube_pencils P V hP
    (fun x hx => (hV x hx).1) hmax
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hUsize (x : Space 2) (hx : x ∈ R) : ((V x).card:ℝ) ≤ 2*((U x).card:ℝ) := by
    exact_mod_cast (hU x hx).2.2
  have hnumber : 1 ≤ 2*K*δ^s*(2:ℝ)^k := by
    obtain ⟨x,hx⟩ := hR
    have hh := finite_ball_bound_card_lower hδ hδ1 (hV x (hRP hx)).1
      (hV x (hRP hx)).2.2.2.1
    have hcard : ((U x).card:ℝ) = (2:ℝ)^k := by exact_mod_cast (hU x hx).2.1
    have hc := mul_le_mul_of_nonneg_left (hUsize x hx) (mul_nonneg hK0 (Real.rpow_nonneg hδ.le s))
    rw [hcard] at hc
    nlinarith only [hh,hc]
  refine ⟨k,R,U,hR,hRP,(fun x hx => hPchart x (hRP hx)),finiteSeparatedAt_subset hRP hPsep,
    normalized_finite_ball_bound_subset hδ.le hK0 hRP hsize hPball,hnumber,?_,?_⟩
  · intro x hx
    have hu := hU x hx
    have hv := hV x (hRP hx)
    refine ⟨hu.2.1,(fun l hl => hv.2.1 l (hu.1 hl)),finiteSeparatedAt_subset hu.1 hv.2.2.1,?_,
      (fun l hl => hv.2.2.2.2 l (hu.1 hl))⟩
    have hb := normalized_finite_ball_bound_subset hδ.le hK0 hu.1 (hUsize x hx) hv.2.2.2.1
    simpa only [mul_comm K 2] using hb
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x,hRP hx,(hU x hx).1 hl⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidenceBucketBudget
section
namespace OAI
namespace Falconer
theorem incidence_bucket_count_bound {δ : ℝ} (hδ : 0 < δ) (N B : ℕ)
    (hscale : 1 ≤ 4*(2:ℝ)^(N+B)*δ) :
    Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1 ≤ 2*N+2*B+11 := by
  have hpow : 1 ≤ (2:ℝ)^(N+B) := one_le_pow₀ (by norm_num)
  have hdiv : 4/δ ≤ 16*(2:ℝ)^(N+B) := by
    apply (div_le_iff₀ hδ).2
    nlinarith only [hscale]
  have hbase : 4/δ+1 ≤ 32*(2:ℝ)^(N+B) := by linarith only [hdiv,hpow]
  have hsq : (4/δ+1)^2 ≤ (2:ℝ)^(2*N+2*B+10) := by
    calc
      _ ≤ (32*(2:ℝ)^(N+B))^2 := pow_le_pow_left₀ (by positivity) hbase 2
      _ = _ := by
        rw [mul_pow,← pow_mul]
        rw [show 2*N+2*B+10 = (N+B)*2+10 by omega,pow_add]
        norm_num
        ring
  have hceil : Nat.ceil ((4/δ+1)^2) ≤ 2^(2*N+2*B+10) := by
    apply Nat.ceil_le.mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hsq
  have hh := Nat.log_mono_right (b := 2) hceil
  rw [Nat.log_pow (by norm_num)] at hh
  omega
theorem incidence_packing_factor_bound {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (B : ℕ) (hscale : ρ ≤ 4*(2:ℝ)^B*δ) :
    (16*ρ/δ+1)^2 ≤ (64*(2:ℝ)^B+1)^2 := by
  apply pow_le_pow_left₀ (by positivity)
  have hh := mul_le_mul_of_nonneg_left hscale (by norm_num : (0:ℝ) ≤ 16)
  have hh' := div_le_div_of_nonneg_right hh hδ.le
  have he : 16*(4*(2:ℝ)^B*δ)/δ = 64*(2:ℝ)^B := by field_simp; ring
  rw [he] at hh'
  linarith only [hh']
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidencePowerBudget
section
namespace OAI
namespace Falconer
theorem incidence_inverse_scale_power {δ C a : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (N : ℕ) (hscale : 1/(2:ℝ)^N ≤ C*δ) :
    δ^(-a) ≤ C^a*(2:ℝ)^(a*(N:ℝ)) := by
  have hi : δ⁻¹ ≤ C*(2:ℝ)^N := by
    rw [← one_div]
    apply (div_le_iff₀ hδ).2
    have hh := (div_le_iff₀ (show (0:ℝ) < (2:ℝ)^N by positivity)).mp hscale
    nlinarith only [hh]
  rw [Real.rpow_neg_eq_inv_rpow]
  calc
    _ ≤ (C*(2:ℝ)^N)^a := Real.rpow_le_rpow (by positivity) hi ha
    _ = _ := by
      rw [Real.mul_rpow hC (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 2
      ring
theorem incidence_bucket_linear_bound {δ : ℝ} (hδ : 0 < δ) (N B : ℕ)
    (hscale : 1/(2:ℝ)^N ≤ (4*(2:ℝ)^B)*δ) :
    ((Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ):ℝ) ≤ (2*(B:ℝ)+13)*((N:ℝ)+1) := by
  have hh : 1 ≤ 4*(2:ℝ)^(N+B)*δ := by
    have ht := (div_le_iff₀ (show (0:ℝ) < (2:ℝ)^N by positivity)).mp hscale
    rw [pow_add]
    nlinarith only [ht]
  have hc : ((Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ):ℝ) ≤ (2*N+2*B+11:ℕ) :=
    Nat.cast_le.mpr (incidence_bucket_count_bound hδ N B hh)
  push_cast at hc
  have hBN : 0 ≤ (B:ℝ)*(N:ℝ) := mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg N)
  push_cast
  nlinarith only [hc,hBN,Nat.cast_nonneg (α := ℝ) N]
theorem exists_incidence_absorption_parameters {lam ζ : ℝ}
    (hlam : 0 < lam) (hζ : 0 < ζ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ ε ≤ lam/16 ∧ ε ≤ ζ/8 ∧
      ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
        C*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) ≤ (2:ℝ)^((lam/4)*(N:ℝ)) ∧
        C*(2:ℝ)^((2*ε)*(N:ℝ)) ≤ (2:ℝ)^(ζ*(N:ℝ)) := by
  let ε := min (1/8:ℝ) (min (lam/16) (ζ/8))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1/8 := min_le_left _ _
  have he_lam : ε ≤ lam/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hεζ : ε ≤ ζ/8 := (min_le_right _ _).trans (min_le_right _ _)
  let σ := min (lam/8) (ζ/2)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_polynomial_loss hσ hC 1
  refine ⟨ε,hε,hε1,he_lam,hεζ,N0,hN0,?_⟩
  intro N hN
  have hc : C*((N:ℝ)+1) ≤ (2:ℝ)^(σ*(N:ℝ)) := by
    have hh := hpoly N hN
    rw [pow_one] at hh
    simpa only [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm (Real.log 2)] using hh
  have hsigma_lam : σ ≤ lam/8 := min_le_left _ _
  have hσζ : σ ≤ ζ/2 := min_le_right _ _
  constructor
  · calc
      _ ≤ (2:ℝ)^(σ*(N:ℝ))*(2:ℝ)^(ε*(N:ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2:ℝ)^((σ+ε)*(N:ℝ)) := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hsigma_lam,he_lam,hlam]) (Nat.cast_nonneg N))
  · have hCsmall : C ≤ (2:ℝ)^(σ*(N:ℝ)) :=
      (le_mul_of_one_le_right hC (by linarith only [Nat.cast_nonneg (α := ℝ) N])).trans hc
    calc
      _ ≤ (2:ℝ)^(σ*(N:ℝ))*(2:ℝ)^((2*ε)*(N:ℝ)) := mul_le_mul_of_nonneg_right hCsmall (by positivity)
      _ = (2:ℝ)^((σ+2*ε)*(N:ℝ)) := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hσζ,hεζ,hζ]) (Nat.cast_nonneg N))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OriginalWeakCosts
section
namespace OAI
namespace Falconer
noncomputable def originalIncidenceCost (B : ℕ) : ℝ :=
  max (165888*(4*(2:ℝ)^B)*(2*(B:ℝ)+13)*(64*(2:ℝ)^B+1)^2)
    (162*(64*(2:ℝ)^B+1)^2*(4*(2:ℝ)^B)^2)
theorem original_weak_costs {N B : ℕ} {δ ε lam ζ s t : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/8)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hs1 : s ≤ 1) (_ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hscale : 1/(2:ℝ)^N ≤ (4*(2:ℝ)^B)*δ)
    (hpoly : originalIncidenceCost B*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) ≤ (2:ℝ)^((lam/4)*(N:ℝ)))
    (hfinal : originalIncidenceCost B*(2:ℝ)^((2*ε)*(N:ℝ)) ≤ (2:ℝ)^(ζ*(N:ℝ))) :
    let K := δ^(-ε);
    let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ);
    let F := (16*(1/(2:ℝ)^N)/δ+1)^2;
    (41472*K*J*F*2^t ≤ (2:ℝ)^((lam/4)*(N:ℝ)) ∧
      41472*K*J*F*4^s ≤ (2:ℝ)^(lam*(N:ℝ)) ∧
      81*F ≤ (2:ℝ)^(lam*(N:ℝ))) ∧
    (162*K*δ^s*F)*δ^(-2*s-ε) ≤ (2:ℝ)^((s+ζ)*(N:ℝ)) := by
  dsimp only
  let K := δ^(-ε)
  let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ)
  let F := (16*(1/(2:ℝ)^N)/δ+1)^2
  let C := 4*(2:ℝ)^B
  let D := 2*(B:ℝ)+13
  let F0 := (64*(2:ℝ)^B+1)^2
  have hC1 : 1 ≤ C := by
    have hh : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
    dsimp [C]
    linarith
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hF0 : 0 ≤ F0 := sq_nonneg _
  have hK1 : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hJ1 : 1 ≤ J := by dsimp [J]; exact_mod_cast (show 1 ≤ Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1 by omega)
  have hF : 0 ≤ F := sq_nonneg _
  have hCb : C^ε ≤ C := by
    calc
      _ ≤ C^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 (by linarith)
      _ = _ := Real.rpow_one _
  have hKb : K ≤ C*(2:ℝ)^(ε*(N:ℝ)) :=
    (incidence_inverse_scale_power hδ (zero_le_one.trans hC1) hε N hscale).trans
      (mul_le_mul_of_nonneg_right hCb (by positivity))
  have hJb : J ≤ D*((N:ℝ)+1) := incidence_bucket_linear_bound hδ N B hscale
  have hFb : F ≤ F0 := incidence_packing_factor_bound hδ (by positivity) B hscale
  have hweak : 41472*K*J*F*4 ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
    calc
      _ ≤ 41472*(C*(2:ℝ)^(ε*(N:ℝ)))*(D*((N:ℝ)+1))*F0*4 := by gcongr
      _ = (165888*C*D*F0)*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) := by ring
      _ ≤ originalIncidenceCost B*((N:ℝ)+1)*(2:ℝ)^(ε*(N:ℝ)) := by
        gcongr
        exact le_max_left _ _
      _ ≤ _ := hpoly
  have hweakbig : (2:ℝ)^((lam/4)*(N:ℝ)) ≤ (2:ℝ)^(lam*(N:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith : lam/4 ≤ lam) (Nat.cast_nonneg N))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · apply le_trans _ hweak
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 4 := by norm_num
  · apply le_trans _ (hweak.trans hweakbig)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (4:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 4 := by norm_num
  · apply le_trans _ (hweak.trans hweakbig)
    have hKJ := one_le_mul_of_one_le_of_one_le hK1 hJ1
    have hh := mul_le_mul_of_nonneg_right hKJ (show 0 ≤ 165888*F by positivity)
    nlinarith only [hh,hF]
  · have ha : 0 ≤ s+2*ε := by positivity
    have ha2 : s+2*ε ≤ 2 := by linarith
    have hCa : C^(s+2*ε) ≤ C^2 := by
      calc
        _ ≤ C^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 ha2
        _ = C^2 := by norm_num
    have he : K*δ^s*δ^(-2*s-ε) = δ^(-(s+2*ε)) := by
      dsimp [K]
      rw [← Real.rpow_add hδ,← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ = 162*F*(K*δ^s*δ^(-2*s-ε)) := by ring
      _ = 162*F*δ^(-(s+2*ε)) := by rw [he]
      _ ≤ 162*F0*(C^(s+2*ε)*(2:ℝ)^((s+2*ε)*(N:ℝ))) := by
        gcongr
        exact incidence_inverse_scale_power hδ (zero_le_one.trans hC1) ha N hscale
      _ ≤ 162*F0*(C^2*(2:ℝ)^((s+2*ε)*(N:ℝ))) := by gcongr
      _ ≤ originalIncidenceCost B*(2:ℝ)^((s+2*ε)*(N:ℝ)) := by
        have hh : 162*F0*C^2 ≤ originalIncidenceCost B := le_max_right _ _
        nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^((s+2*ε)*(N:ℝ)) by positivity)]
      _ = (2:ℝ)^(s*(N:ℝ))*(originalIncidenceCost B*(2:ℝ)^((2*ε)*(N:ℝ))) := by
        rw [show (s+2*ε)*(N:ℝ) = s*(N:ℝ)+(2*ε)*(N:ℝ) by ring,
          Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        ring
      _ ≤ (2:ℝ)^(s*(N:ℝ))*(2:ℝ)^(ζ*(N:ℝ)) := mul_le_mul_of_nonneg_left hfinal (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScaleThinning
section
namespace OAI
namespace Falconer
open scoped Classical
theorem planar_separated_subset_at {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (S : Finset (Space 2)) (hS : S.Nonempty) (hsep : FiniteSeparatedAt δ S) :
    ∃ P ⊆ S, P.Nonempty ∧ FiniteSeparatedAt ρ P ∧
      (S.card:ℝ) ≤ (2*ρ/δ+1)^2*(P.card:ℝ) := by
  obtain ⟨P,hPS,hPsep,hcover⟩ := exists_separated_cover S hρ
  have hP : P.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy,_⟩ := hcover x hx
    exact ⟨y,hy⟩
  refine ⟨P,hPS,hP,hPsep,?_⟩
  have hc : ∀ y ∈ P, ((S.filter fun x => dist x y ≤ ρ).card:ℝ) ≤ (2*ρ/δ+1)^2 := by
    intro y _
    exact separated_ball_card (S.filter fun x => dist x y ≤ ρ) y hδ hρ
      (fun x hx z hz hne => hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hne)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  simpa only [mul_comm] using selected_points_card_lower S id P hcover hc
theorem thin_pencils_to_scale {δ ρ s K a b : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hK : 1 ≤ K) (ha : 0 < a) (P : Finset (Space 2))
    (V : Space 2 → Finset (Space 2))
    (hV : ∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
      FiniteSeparatedAt δ (V x) ∧ NormalizedFiniteBallBound δ s K (V x)) :
    ∃ U : Space 2 → Finset (Space 2), ∀ x ∈ P,
      U x ⊆ V x ∧ a/(2*ρ/δ+1)^2 ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ b ∧
      FiniteSeparatedAt ρ (U x) ∧
      NormalizedFiniteBallBound δ s (K*(2*ρ/δ+1)^2) (U x) := by
  have hF : 0 < (2*ρ/δ+1)^2 := by positivity
  have hex : ∀ x, ∃ T : Finset (Space 2), x ∈ P →
      T ⊆ V x ∧ T.Nonempty ∧ FiniteSeparatedAt ρ T ∧
      ((V x).card:ℝ) ≤ (2*ρ/δ+1)^2*(T.card:ℝ) := by
    intro x
    by_cases hx : x ∈ P
    · have hv := hV x hx
      have hn : (V x).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (ha.trans_le hv.1))
      obtain ⟨T,hT⟩ := planar_separated_subset_at hδ hρ (V x) hn hv.2.2.1
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => False.elim (hx h)⟩
  choose U hU using hex
  refine ⟨U,?_⟩
  intro x hx
  obtain ⟨hUV,_,hsep,hsize⟩ := hU x hx
  have hv := hV x hx
  refine ⟨hUV,(div_le_iff₀ hF).2 (by simpa only [mul_comm] using hv.1.trans hsize),
    (Nat.cast_le.mpr (Finset.card_le_card hUV)).trans hv.2.1,hsep,?_⟩
  exact normalized_finite_ball_bound_subset hδ.le (zero_le_one.trans hK) hUV hsize hv.2.2.2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CoarseSquashedPencils
section
namespace OAI
namespace Falconer
open scoped Classical
theorem planarSquash_in_centeredUnitCube {p : Space 2} (hp : |p 0| ≤ 1 ∧ |p 1| ≤ 1) :
    planarSquash p ∈ (centeredUnitCube 2).carrier := by
  intro i
  change -(1/2:ℝ) ≤ planarSquash p i ∧ planarSquash p i < -(1/2:ℝ)+1
  fin_cases i
  · change -(1/2:ℝ) ≤ p 0/4 ∧ p 0/4 < -(1/2:ℝ)+1
    rcases abs_le.mp hp.1 with ⟨hl,hu⟩
    constructor <;> linarith
  · change -(1/2:ℝ) ≤ p 1/16 ∧ p 1/16 < -(1/2:ℝ)+1
    rcases abs_le.mp hp.2 with ⟨hl,hu⟩
    constructor <;> linarith
theorem coarse_squashed_pencil_configuration {δ ρ s t K a b : ℝ}
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hs2 : s ≤ 2) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hK : 1 ≤ K) (ha : 0 < a)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : P.Nonempty) (hPchart : InBoundedLineChart P) (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hV : ∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
      InBoundedLineChart (V x) ∧ FiniteSeparatedAt δ (V x) ∧
      NormalizedFiniteBallBound δ s K (V x) ∧ ∀ l ∈ V x, TubeIncident δ x l) :
    let F := (16*ρ/δ+1)^2;
    ∃ R : Finset (Space 2), R.Nonempty ∧ (∀ x ∈ R, x ∈ (centeredUnitCube 2).carrier) ∧
      FiniteSeparatedAt (2*ρ) R ∧ NormalizedFiniteBallBound (δ/4) t (20736*K*F) R ∧
    ∃ U : Space 2 → Finset (Space 2),
      (∀ x ∈ R, a/(81*F) ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ b ∧
        InBoundedLineChart (U x) ∧ FiniteSeparatedAt ρ (U x) ∧
        NormalizedFiniteBallBound (δ/4) s (20736*K*F) (U x) ∧
        ∀ l ∈ U x, |l 0| ≤ 1/2 ∧ TubeIncident (δ/4) x l) ∧
      ((R.biUnion U).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := by
  obtain ⟨P0,hP0P,hP0,_,hchart,hsep,hball,V0,_,hV0,hunion⟩ :=
    squashed_pencil_configuration hδ hs hs2 ht ht2 hK ha P V hP hPchart hPsep hPball hV
  let Q := P0.image planarSquash
  let T := squashedPencils V0
  let F := (16*ρ/δ+1)^2
  let E := (2*ρ/(δ/4)+1)^2
  have hδ4 : 0 < δ/4 := by positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hK0 : 1 ≤ 20736*K := by linarith
  obtain ⟨R,hRQ,hR,hRsep,hRcard⟩ := planar_separated_subset_at hδ4
    (show 0 ≤ 2*ρ by positivity) Q (hP0.image planarSquash) hsep
  have hFformula : (2*(2*ρ)/(δ/4)+1)^2 = F := by dsimp [F]; field_simp; ring
  rw [hFformula] at hRcard
  have hEF : E ≤ F := by
    change (2*ρ/(δ/4)+1)^2 ≤ (16*ρ/δ+1)^2
    apply pow_le_pow_left₀ (by positivity)
    have he : 2*ρ/(δ/4) = 8*ρ/δ := by field_simp; ring
    rw [he]
    have hh : 8*ρ/δ ≤ 16*ρ/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    linarith
  have hdata : ∀ x ∈ R, a/81 ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ b ∧
      FiniteSeparatedAt (δ/4) (T x) ∧ NormalizedFiniteBallBound (δ/4) s (20736*K) (T x) := by
    intro x hx
    have hh := hV0 x (hRQ hx)
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩
  obtain ⟨U,hU⟩ := thin_pencils_to_scale hδ4 hρ hK0 (show 0 < a/81 by positivity) R T hdata
  refine ⟨R,hR,?_,hRsep,?_,U,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hRQ hx)
    exact planarSquash_in_centeredUnitCube (hPchart p (hP0P hp))
  · exact normalized_finite_ball_bound_subset hδ4.le (by linarith) hRQ hRcard hball
  · intro x hx
    obtain ⟨hUT,hlo,hhi,hsep',hball'⟩ := hU x hx
    have hh := hV0 x (hRQ hx)
    refine ⟨?_,hhi,(fun l hl => hh.2.2.1 l (hUT hl)),hsep',?_,
      (fun l hl => hh.2.2.2.2.2 l (hUT hl))⟩
    · calc
        a/(81*F) ≤ a/(81*E) := div_le_div_of_nonneg_left ha.le (by positivity) (by gcongr)
        _ = (a/81)/E := by rw [div_mul_eq_div_div]
        _ ≤ ((U x).card:ℝ) := hlo
    · intro z r hr hr1
      have hb := hball' z r hr hr1
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEF (by linarith))
          (Real.rpow_nonneg (hδ4.le.trans hr) _)) (Nat.cast_nonneg _))
  · apply le_trans _ hunion
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x,hRQ hx,(hU x hx).1 hl⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.OriginalBlockIncidence
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem original_block_incidence {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) (ht2 : t ≤ 2) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ δ K : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ K → 4*δ ≤ 1/(2:ℝ)^(m*B) →
      (let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ);
       let F := (16*(1/(2:ℝ)^(m*B))/δ+1)^2;
       41472*K*J*F*2^t ≤ (2:ℝ)^((lam/4)*(m*B:ℕ)) ∧
       41472*K*J*F*4^s ≤ (2:ℝ)^(lam*(m*B:ℕ)) ∧
       81*F ≤ (2:ℝ)^(lam*(m*B:ℕ))) →
    ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P → FiniteSeparatedAt δ P →
      NormalizedFiniteBallBound δ t K P →
    ∀ V : Space 2 → Finset (Space 2),
      (∀ x ∈ P, (V x).Nonempty ∧ InBoundedLineChart (V x) ∧ FiniteSeparatedAt δ (V x) ∧
        NormalizedFiniteBallBound δ s K (V x) ∧ ∀ l ∈ V x, TubeIncident δ x l) →
      (2:ℝ)^((s+ζ)*(m*B:ℕ)) ≤
        (162*K*δ^s*(16*(1/(2:ℝ)^(m*B))/δ+1)^2)*((P.biUnion V).card:ℝ) := by
  obtain ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,hcentered⟩ := uniform_centered_planar_incidence hκ hκ1 hs hs1 ht
  refine ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,?_⟩
  intro m hm δ K hδ hδ1 hK hscale hcost P hP hPchart hPsep hPball V hV
  let N := m*B
  let J : ℝ := (Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1:ℕ)
  let F := (16*(1/(2:ℝ)^N)/δ+1)^2
  have hJ : 1 ≤ J := by dsimp [J]; exact_mod_cast (show 1 ≤ Nat.log 2 (Nat.ceil ((4/δ+1)^2))+1 by omega)
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨hcost1,hcost2,hcost3⟩ := hcost
  obtain ⟨k,P0,V0,hP0,_hP0P,hchart0,hsep0,hball0,hnumber,hV0,hunion0⟩ :=
    original_pencil_equalization hδ hδ1 hK P V hP hPchart hPsep hPball hV
  let K0 := 2*K*J
  have hK0 : 1 ≤ K0 := by
    have hh := one_le_mul_of_one_le_of_one_le hK hJ
    dsimp [K0]
    nlinarith only [hh]
  have hKJ : K*J ≤ K0 := by dsimp [K0]; nlinarith only [mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hJ)]
  have h2K : 2*K ≤ K0 := by
    dsimp [K0]
    exact le_mul_of_one_le_right (by linarith) hJ
  have mono {a b u : ℝ} {S : Finset (Space 2)} (hab : a ≤ b)
      (hb : NormalizedFiniteBallBound δ u a S) : NormalizedFiniteBallBound δ u b S := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  have hv0 : ∀ x ∈ P0, (2:ℝ)^k ≤ ((V0 x).card:ℝ) ∧ ((V0 x).card:ℝ) ≤ (2:ℝ)^k ∧
      InBoundedLineChart (V0 x) ∧ FiniteSeparatedAt δ (V0 x) ∧
      NormalizedFiniteBallBound δ s K0 (V0 x) ∧ ∀ l ∈ V0 x, TubeIncident δ x l := by
    intro x hx
    have hh := hV0 x hx
    have hc : ((V0 x).card:ℝ) = (2:ℝ)^k := by exact_mod_cast hh.1
    exact ⟨hc.ge,hc.le,hh.2.1,hh.2.2.1,mono h2K hh.2.2.2.1,hh.2.2.2.2⟩
  obtain ⟨R,hR,hcarry,hRsep,hRball,U,hU,hunion⟩ := coarse_squashed_pencil_configuration hδ
    (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^N) (hκ.le.trans hs) (by linarith) (by linarith) ht2
    hK0 (by positivity : (0:ℝ) < (2:ℝ)^k) P0 V0 hP0 hchart0 hsep0 (mono hKJ hball0) hv0
  have hKfinal : 1 ≤ 20736*K0*F := by
    have hF1 : 1 ≤ F := by
      dsimp [F]
      have hh : 0 ≤ 16*(1/(2:ℝ)^N)/δ := by positivity
      nlinarith only [hh]
    have hh := one_le_mul_of_one_le_of_one_le hK0 hF1
    nlinarith only [hh]
  have hQside : (centeredUnitCube 2).side = 1 := rfl
  have hQcenter : (centeredUnitCube 2).center = 0 := by
    ext i
    change -(1/2:ℝ)+1/2 = 0
    ring
  have hsize : (2:ℝ)^k ≤ (2:ℝ)^(lam*(N:ℝ))*((2:ℝ)^k/(81*F)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 81*F)).2
    have hh := mul_le_mul_of_nonneg_left hcost3 (show 0 ≤ (2:ℝ)^k by positivity)
    nlinarith only [hh]
  have hgain := hcentered m hm (centeredUnitCube 2) hQside hQcenter (δ/4) (20736*K0*F)
    ((2:ℝ)^k/(81*F)) ((2:ℝ)^k) (by positivity) hKfinal (by positivity)
    (by nlinarith only [hscale])
    (by dsimp [K0]; exact (le_of_eq (by ring)).trans (hcost1.trans_eq (by ring)))
    (by dsimp [K0]; exact (le_of_eq (by ring)).trans (hcost2.trans_eq (by ring))) hsize R hR hcarry (by simpa only [mul_one_div,N] using hRsep) hRball U hU
  have hUorig : ((R.biUnion U).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := hunion.trans hunion0
  have hga := (le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^k/(81*F))).mp hgain
  have hmul := mul_le_mul_of_nonneg_right (hga.trans hUorig) (show 0 ≤ 81*F by positivity)
  have hcancel : (2:ℝ)^((s+ζ)*(N:ℝ))*((2:ℝ)^k/(81*F))*(81*F) =
      (2:ℝ)^((s+ζ)*(N:ℝ))*(2:ℝ)^k := by field_simp
  rw [hcancel] at hmul
  calc
    _ ≤ (2:ℝ)^((s+ζ)*(N:ℝ))*(2*K*δ^s*(2:ℝ)^k) :=
      le_mul_of_one_le_right (by positivity) hnumber
    _ = (2*K*δ^s)*((2:ℝ)^((s+ζ)*(N:ℝ))*(2:ℝ)^k) := by ring
    _ ≤ (2*K*δ^s)*(((P.biUnion V).card:ℝ)*(81*F)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by dsimp [F]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Campaign123PlanarFurstenbergProof
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
theorem publishedPlanarFurstenberg_proved : PublishedPlanarFurstenberg := by
  intro b f hb hbhalf hbf hf1
  let κ := min b (min (f-b) (1/100:ℝ))/16
  have hκ : 0 < κ := div_pos (lt_min hb (lt_min (sub_pos.mpr hbf) (by norm_num))) (by norm_num)
  have hκb : κ ≤ b/16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hκg : κ ≤ (f-b)/16 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hκone : κ ≤ (1/100:ℝ)/16 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨B,hB,_,lam,ζ,hlam,hζ,M,hM,hblock⟩ := original_block_incidence hκ
    (by linarith : κ ≤ 1/100) (by linarith : κ ≤ b) (by linarith : b ≤ 1-8*κ)
    (by linarith : b+8*κ ≤ f) (by linarith : f ≤ 2)
  have hC : 0 ≤ originalIncidenceCost B := by unfold originalIncidenceCost; positivity
  obtain ⟨ε,hε,hε1,_,_,N0,hN0,habsorb⟩ := exists_incidence_absorption_parameters hlam hζ
    (originalIncidenceCost B) hC
  let δ0 := min 1 (1/(4*(2:ℝ)^(B*(M+N0+1))))
  have hδ0 : 0 < δ0 := lt_min (by norm_num) (by positivity)
  refine ⟨ε,δ0,hε,hδ0,min_le_left _ _,?_⟩
  intro δ hδ hδsmall P hP hPchart hPsep hPball V hV
  have hδ1 : δ ≤ 1 := hδsmall.le.trans (min_le_left _ _)
  have hsmall : δ ≤ 1/(4*(2:ℝ)^(B*(M+N0+1))) := hδsmall.le.trans (min_le_right _ _)
  obtain ⟨m,hm,hscale,hscale'⟩ := incidence_block_scale_choice hB hδ hsmall
  have hmM : M ≤ m := by omega
  have hNm : m ≤ m*B := Nat.le_mul_of_pos_right m hB
  have hNN : N0 ≤ m*B := by omega
  obtain ⟨hpoly,hfinal⟩ := habsorb (m*B) hNN
  have hcost := original_weak_costs hδ hδ1 hε.le hε1 hlam.le hb.le
    (by linarith : b ≤ 1) (by linarith : 0 ≤ f) (by linarith : f ≤ 2) hscale' hpoly hfinal
  have hK : 1 ≤ δ^(-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hcard := hblock m hmM δ (δ^(-ε)) hδ hδ1 hK hscale hcost.1
    P hP hPchart hPsep hPball V hV
  have hcoeff : 0 < 162*δ^(-ε)*δ^b*(16*(1/(2:ℝ)^(m*B))/δ+1)^2 := by positivity
  exact (mul_le_mul_iff_right₀ hcoeff).mp (hcost.2.trans hcard)
theorem falconer_distance_conjecture :
    ∀ (d : ℕ), 2 ≤ d → ∀ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E →
      (d : ℝ≥0∞) / 2 < dimH E →
        0 < volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r} :=
  mainTarget_of_planar_furstenberg publishedPlanarFurstenberg_proved
end Falconer
end OAI
end


theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ d hd S hS _ hdim
  exact (OAI.Falconer.falconer_distance_conjecture d hd S hS hdim).ne'
