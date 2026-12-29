import OMAStatements.S_mo_142468

/-!
# 一级模形式模素数的降权

在两个尖点都取系数为有理数、分母的 p 部分有界的展开。设目标权为 2n。
记 d(n) 为这个有理向量空间的维数，V(n) 为无穷尖点常数项和零尖点前 p 项组成的像。
除以 Δ 给出 dim V(n) = d(n) - d(n-6)。由 E₄³ - E₆² = 1728Δ 可算出相邻像的交。
Serre 导数在这些初始系数上的作用给出一个迹恒等式。

当 p ≥ 5 时，取 H(z) = E_{p-1}(z) - p^{p-1} E_{p-1}(pz)。
将 g 送到 gH 的迹以及 p(g|S)(pz) H^{2n-2} 的迹。两个尖点的系数方程给出单射，
并表明第二个迹为零时，第一个迹的 p 整性可传给 g。上述维数恒等式迫使单射满射。
当 p = 3 时，改用权 4 的辅助形式，并构造与 Δ 同余的低权形式。
-/

/- 二素数的障碍、系数同余运算及按权重递推的归约。 -/
section
open OMA.S_mo_142468 UpperHalfPlane ModularForm EisensteinSeries
open CongruenceSubgroup MatrixGroups
open scoped ArithmeticFunction.sigma

namespace WeightReduction

lemma level_one : level 1 = 𝒮ℒ := by
  have h : Gamma0 1 = ⊤ := by
    ext γ
    simp [Gamma0_mem, eq_iff_true_of_subsingleton]
  rw [level, h, ← Gamma_one_top, Gamma_one_coe_eq_SL]

lemma odd_vanish (N : ℕ) {k : ℤ} (hk : Odd k) (g : ModularForm (level N) k) :
    g = 0 := by
  unfold level at g
  apply ModularForm.eq_zero_of_neg_one_mem _ hk
  exact ⟨-1, by simp [Gamma0_mem], by ext; simp⟩

lemma odd_case (p : ℕ) {k : ℤ} (hk : Odd k) (f : ModularForm (level 1) k)
    (hf : IsIntegralAt p f) :
    ∃ g : ModularForm (level p) (k - ((p : ℤ) - 1)), CongruentAt p f g := by
  refine ⟨0, ?_⟩
  rw [odd_vanish 1 hk f] at hf ⊢
  intro n
  obtain ⟨r, hr⟩ := hf n
  exact ⟨r, hr, hr⟩

lemma reduces_int (p : ℕ) [Fact p.Prime] (a : ℤ) : ReducesTo p a a :=
  ⟨a, 1, by simp, by simp, by simp⟩

lemma E4_integral (p : ℕ) [Fact p.Prime] : IsIntegralAt p E₄ := by
  intro n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  split
  · exact ⟨1, by simpa using reduces_int p 1⟩
  · let a : ℤ := 240 * (σ 3 n : ℤ)
    refine ⟨(a : ZMod p), ?_⟩
    convert reduces_int p a using 1
    norm_num [a, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma reduces_unique {p : ℕ} [Fact p.Prime] {z : ℂ} {r s : ZMod p}
    (hr : ReducesTo p z r) (hs : ReducesTo p z s) : r = s := by
  obtain ⟨a, b, hb, hz, ha⟩ := hr
  obtain ⟨c, d, hd, hz', hc⟩ := hs
  have e : a * d = c * b := by
    suffices (a : ℂ) * d = (c : ℂ) * b by exact_mod_cast this
    rw [← hz, ← hz']
    ring
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [← mul_assoc, ha, mul_comm (b : ZMod p), ← mul_assoc, hc]
  rw [← Int.cast_mul, ← Int.cast_mul, e]

lemma at_two :
    ∃ f : ModularForm (level 1) 4, IsIntegralAt 2 f ∧
      ¬ ∃ g : ModularForm (level 2) 3, CongruentAt 2 f g := by
  rw [level_one]
  refine ⟨E₄, E4_integral 2, ?_⟩
  rintro ⟨g, hg⟩
  rw [odd_vanish 2 (by decide : Odd (3 : ℤ)) g] at hg
  obtain ⟨r, h, h'⟩ := hg 0
  rw [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero] at h'
  have h1 : r = 1 := reduces_unique h (by simpa using reduces_int 2 1)
  have h0 : r = 0 := reduces_unique h' (by simpa using reduces_int 2 0)
  exact one_ne_zero (h1.symm.trans h0)

end WeightReduction

namespace WeightReduction
open PowerSeries

variable {p : ℕ} [Fact p.Prime]

def Pair (p : ℕ) (x y : ℂ) := ∃ r : ZMod p, ReducesTo p x r ∧ ReducesTo p y r

lemma red_mul {x y : ℂ} {r s : ZMod p} (hx : ReducesTo p x r) (hy : ReducesTo p y s) :
    ReducesTo p (x*y) (r*s) := by
  obtain ⟨a,b,hb,hx,hr⟩ := hx
  obtain ⟨c,d,hd,hy,hs⟩ := hy
  refine ⟨a*c,b*d, by simpa using mul_ne_zero hb hd, ?_, ?_⟩
  · push_cast
    rw [← hx, ← hy]
    ring
  · push_cast
    rw [← hr, ← hs]
    ring

lemma red_add {x y : ℂ} {r s : ZMod p} (hx : ReducesTo p x r) (hy : ReducesTo p y s) :
    ReducesTo p (x+y) (r+s) := by
  obtain ⟨a,b,hb,hx,hr⟩ := hx
  obtain ⟨c,d,hd,hy,hs⟩ := hy
  refine ⟨a*d+c*b,b*d, by simpa using mul_ne_zero hb hd, ?_, ?_⟩
  · push_cast
    rw [← hx, ← hy]
    ring
  · push_cast
    rw [← hr, ← hs]
    ring

lemma Pair.int (a : ℤ) : Pair p a a := ⟨_, reduces_int p a, reduces_int p a⟩

lemma Pair.mul {a b c d : ℂ} (h : Pair p a b) (g : Pair p c d) :
    Pair p (a*c) (b*d) := by
  obtain ⟨_,ha,hb⟩ := h
  obtain ⟨_,hc,hd⟩ := g
  exact ⟨_, red_mul ha hc, red_mul hb hd⟩

lemma Pair.add {a b c d : ℂ} (h : Pair p a b) (g : Pair p c d) :
    Pair p (a+c) (b+d) := by
  obtain ⟨_,ha,hb⟩ := h
  obtain ⟨_,hc,hd⟩ := g
  exact ⟨_, red_add ha hc, red_add hb hd⟩

lemma Pair.sub {a b c d : ℂ} (h : Pair p a b) (g : Pair p c d) :
    Pair p (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using h.add ((Pair.int (-1)).mul g)

lemma Pair.sum {ι : Type} (s : Finset ι) {f g : ι → ℂ} (h : ∀ i ∈ s, Pair p (f i) (g i)) :
    Pair p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pair.int (p := p) 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

def Match (p : ℕ) (A B : PowerSeries ℂ) := ∀ n, Pair p (A.coeff n) (B.coeff n)

variable {A B C D : PowerSeries ℂ}

lemma Match.mul (ha : Match p A B) (hb : Match p C D) : Match p (A*C) (B*D) := by
  intro n
  rw [coeff_mul, coeff_mul]
  exact Pair.sum _ fun i _ => (ha i.1).mul (hb i.2)

lemma Match.add (ha : Match p A B) (hb : Match p C D) : Match p (A+C) (B+D) := by
  intro n
  rw [map_add, map_add]
  exact (ha n).add (hb n)

lemma Match.sub (ha : Match p A B) (hb : Match p C D) : Match p (A-C) (B-D) := by
  intro n
  rw [map_sub, map_sub]
  exact (ha n).sub (hb n)

lemma Match.scale {z : ℂ} (hz : Pair p z z) (ha : Match p A B) : Match p (z • A) (z • B) := by
  intro n
  rw [coeff_smul, coeff_smul]
  exact hz.mul (ha n)

omit [Fact p.Prime] in
lemma selfMatch {f : ℍ → ℂ} (hf : IsIntegralAt p f) :
    Match p (qExpansion 1 f) (qExpansion 1 f) := by
  intro n
  obtain ⟨r,h⟩ := hf n
  exact ⟨r,h,h⟩

omit [Fact p.Prime] in
lemma Match.integral {f : ℍ → ℂ} (h : Match p (qExpansion 1 f) B) : IsIntegralAt p f := by
  intro n
  obtain ⟨r,h,_⟩ := h n
  exact ⟨r,h⟩

lemma divide_series (h : Match p (A*B) (A*B)) (ha : Match p A A)
    (h0 : A.coeff 0 = 0) (h1 : A.coeff 1 = 1) : Match p B B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := h (n+1)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, h0, zero_mul, zero_add] at e
    by_cases hn : n = 0
    · subst n
      simpa [Finset.Nat.antidiagonal_zero, h1, -coeff_zero_eq_constantCoeff] using e
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Finset.Nat.sum_antidiagonal_succ, zero_add, h1, one_mul] at e
    let t := ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, A.coeff (i.1+1+1) * B.coeff i.2
    have ht : Pair p t t := by
      apply Pair.sum
      intro i hi
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      exact (ha _).mul (ih i.2 (by omega))
    simpa [t] using e.sub ht

lemma E6_integral : IsIntegralAt p E₆ := by
  intro n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  split
  · exact ⟨1, by simpa using reduces_int p 1⟩
  · let a : ℤ := -504 * (σ 5 n : ℤ)
    refine ⟨(a : ZMod p), ?_⟩
    convert reduces_int p a using 1
    norm_num [a, show bernoulli 6 = 1 / 42 by decide +kernel]

end WeightReduction

namespace WeightReduction

variable {p : ℕ} [Fact p.Prime]

lemma unit_form {k : ℤ} (hk : Even k) (h : 4 ≤ k) :
    ∃ f : ModularForm 𝒮ℒ k, IsIntegralAt p f ∧ (qExpansion 1 f).coeff 0 = 1 := by
  by_cases h4 : k = 4
  · subst k
    exact ⟨E₄, E4_integral p, E_qExpansion_coeff_zero _ ⟨2, rfl⟩⟩
  by_cases h6 : k = 6
  · subst k
    exact ⟨E₆, E6_integral, E_qExpansion_coeff_zero _ ⟨3, rfl⟩⟩
  have h8 : 8 ≤ k := by obtain ⟨a, ha⟩ := hk; omega
  obtain ⟨g,hg,hg0⟩ := unit_form (k := k-4) (hk.sub ⟨2, rfl⟩) (by omega)
  let f : ModularForm 𝒮ℒ k := (E₄.mul g).mcast (by ring)
  have eq : qExpansion 1 f = qExpansion 1 E₄ * qExpansion 1 g :=
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL _ _
  refine ⟨f, Match.integral (B := qExpansion 1 f) ?_, ?_⟩
  · rw [eq]
    exact (selfMatch (E4_integral p)).mul (selfMatch hg)
  · rw [eq, PowerSeries.coeff_mul]
    simp [hg0, E_qExpansion_coeff_zero _ ⟨2, rfl⟩, -PowerSeries.coeff_zero_eq_constantCoeff]
termination_by k.toNat
decreasing_by omega

lemma level_sub (N : ℕ) : level N ≤ 𝒮ℒ := by
  rintro _ ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

noncomputable def toLevel (N : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ModularForm (level N) k where
  toFun := f
  slash_action_eq' γ h := f.slash_action_eq' γ (level_sub N h)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono (level_sub N))

lemma period (N : ℕ) : (1 : ℝ) ∈ (level N).strictPeriods := by
  simp [level]

def Drop (p : ℕ) (k : ℤ) : Prop :=
  ∀ f : ModularForm 𝒮ℒ k, IsIntegralAt p f →
    ∃ g : ModularForm (level p) (k - ((p : ℤ) - 1)), CongruentAt p f g

local instance levelDet (N : ℕ) : (level N).HasDetOne := by unfold level; infer_instance

lemma lift_mul {a b k : ℤ} (e : a + b = k) (L : ModularForm 𝒮ℒ a)
    (hL : IsIntegralAt p L) (F : ModularForm 𝒮ℒ b) (hF : IsIntegralAt p F)
    (h : Drop p b) :
    ∃ g : ModularForm (level p) (k - ((p : ℤ) - 1)),
      Match p (qExpansion 1 L * qExpansion 1 F) (qExpansion 1 g) := by
  obtain ⟨G,hG⟩ := h F hF
  refine ⟨((toLevel p L).mul G).mcast (by omega), ?_⟩
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos (period p)]
  exact (selfMatch hL).mul (show Match p (qExpansion 1 F) (qExpansion 1 G) from hG)

end WeightReduction

namespace WeightReduction

variable {p : ℕ} [Fact p.Prime]

local instance levelDet' (N : ℕ) : (level N).HasDetOne := by unfold level; infer_instance

lemma drop_step {k : ℤ} (hk : Even k) (hl : 8 ≤ k) (hd : IsIntegralAt p discriminant)
    (h4 : Drop p (k-4)) (h12 : Drop p (k-12)) : Drop p k := by
  intro f hf
  obtain ⟨u, hu, hu0⟩ := unit_form (p := p) (k := k-4) (hk.sub ⟨2,rfl⟩) (by omega)
  let c := (qExpansion 1 f).coeff 0
  let v : ModularForm 𝒮ℒ k := (E₄.mul u).mcast (by ring)
  have hv : qExpansion 1 v = qExpansion 1 E₄ * qExpansion 1 u :=
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL _ _
  have hv0 : (qExpansion 1 v).coeff 0 = 1 := by
    rw [hv, PowerSeries.coeff_mul]
    simp [hu0, E_qExpansion_coeff_zero _ ⟨2,rfl⟩, -PowerSeries.coeff_zero_eq_constantCoeff]
  let d := f - c • v
  have he : qExpansion 1 d = qExpansion 1 f - c • qExpansion 1 v := by
    rw [show d = f - c • v from rfl, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  have hd0 : (qExpansion 1 d).coeff 0 = 0 := by
    rw [he, map_sub, PowerSeries.coeff_smul, hv0, smul_eq_mul, mul_one, sub_self]
  let w := CuspForm.discriminantEquiv (toCuspForm d hd0)
  have hw : qExpansion 1 d = qExpansion 1 discriminant * qExpansion 1 w :=
    qExpansion_eq_qExpansion_discriminant_mul d hd0
  have hc : Pair p c c := selfMatch hf 0
  have hwi : IsIntegralAt p w := by
    apply Match.integral (B := qExpansion 1 w)
    refine divide_series (A := qExpansion 1 discriminant) ?_ (selfMatch hd) ?_
      discriminant_qExpansion_coeff_one
    · rw [← hw, he, hv]
      exact (selfMatch hf).sub (Match.scale hc ((selfMatch (E4_integral p)).mul (selfMatch hu)))
    · exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  obtain ⟨a,ha⟩ := lift_mul (k := k) (by ring) E₄ (E4_integral p) u hu h4
  obtain ⟨b,hb⟩ := lift_mul (k := k) (by ring)
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12) hd w hwi h12
  change Match p (qExpansion 1 discriminant * qExpansion 1 w) _ at hb
  rw [← hw, he] at hb
  rw [← hv] at ha
  refine ⟨b + c • a, ?_⟩
  change Match p (qExpansion 1 f) (qExpansion 1 ⇑(b + c • a))
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (period p), FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (period p)]
  simpa only [sub_add_cancel] using hb.add (Match.scale hc ha)

lemma drop_by_induction (hp : 3 ≤ p) (hd : IsIntegralAt p discriminant)
    (base : ∀ w : ℤ, Even w → (p : ℤ)+1 ≤ w → w < (p : ℤ)+13 → Drop p w)
    {k : ℤ} (hk : Even k) (hl : (p : ℤ)+1 ≤ k) : Drop p k := by
  by_cases h : k < (p : ℤ)+13
  · exact base k hk hl h
  refine drop_step hk (by omega) hd ?_ ?_
  · exact drop_by_induction hp hd base (hk.sub ⟨2,rfl⟩) (by omega)
  · exact drop_by_induction hp hd base (hk.sub ⟨6,rfl⟩) (by omega)
termination_by k.toNat
decreasing_by all_goals omega

end WeightReduction

namespace WeightReduction
open PowerSeries

noncomputable def sigSeries (k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (σ k n : ℂ)

lemma sigma_dvd (n : ℕ) : 12 ∣ 5 * σ 3 n + 7 * σ 5 n := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro d _
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact (show ∀ x : ZMod 12, 5*x^3+7*x^5 = 0 by decide +kernel) _

lemma delta_all {p : ℕ} [Fact p.Prime] : IsIntegralAt p discriminant := by
  let X := sigSeries 3
  let Y := sigSeries 5
  let Z := (1/12 : ℂ) • ((5 : ℂ) • X + (7 : ℂ) • Y)
  have hZ : Match p Z Z := by
    intro n
    obtain ⟨m,hm⟩ := sigma_dvd n
    have hm' : 5 * (σ 3 n : ℂ) + 7 * (σ 5 n : ℂ) = 12 * m := by exact_mod_cast hm
    have h : Z.coeff n = (m : ℂ) := by
      simp only [Z, coeff_smul, map_add, smul_eq_mul, X, Y, sigSeries, coeff_mk]
      rw [hm']
      ring
    rw [h]
    simpa using Pair.int (p := p) (m : ℤ)
  have hS (k : ℕ) : Match p (sigSeries k) (sigSeries k) := by
    intro n
    simpa [sigSeries] using Pair.int (p := p) (σ k n : ℤ)
  have h4 : qExpansion 1 E₄ = 1 + (240 : ℂ) • X := by
    ext n
    rw [E_qExpansion_coeff _ ⟨2,rfl⟩, map_add, coeff_smul, coeff_one]
    by_cases hn : n = 0
    · subst n; simp [X, sigSeries]
    · norm_num [X,sigSeries,hn,show bernoulli 4 = -1 / 30 by decide +kernel]
  have h6 : qExpansion 1 E₆ = 1 - (504 : ℂ) • Y := by
    ext n
    rw [E_qExpansion_coeff _ ⟨3,rfl⟩, map_sub, coeff_smul, coeff_one]
    by_cases hn : n = 0
    · subst n; simp [Y, sigSeries]
    · norm_num [Y,sigSeries,hn,show bernoulli 6 = 1 / 42 by decide +kernel]
  have he : discriminant = (1/1728 : ℂ) • (⇑(E₄.pow 3) - ⇑(E₆.pow 2)) := by
    funext z
    simp only [discriminant_eq_E₄_cube_sub_E₆_sq, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      ModularForm.coe_pow, Pi.pow_apply]
    ring
  have hq : qExpansion 1 discriminant =
      Z + (100 : ℂ) • (X*X) + (8000 : ℂ) • (X*X*X) - (147 : ℂ) • (Y*Y) := by
    rw [he]
    let F : ModularForm 𝒮ℒ 12 := (E₄.pow 3).mcast (by decide) - (E₆.pow 2).mcast (by decide)
    change qExpansion 1 ((1/1728 : ℂ) • ⇑F) = _
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [F, FunLike.coe_sub, coe_mcast, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, h4, h6, Z, Algebra.smul_def]
    have hi : (algebraMap ℂ (PowerSeries ℂ)) (1 / 1728) * 1728 = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (algebraMap ℂ (PowerSeries ℂ)) (show (1 / 1728 : ℂ) * 1728 = 1 by norm_num)
    rw [show (1 / 12 : ℂ) = (1 / 1728 : ℂ) * 144 by norm_num]
    simp only [map_mul, map_ofNat]
    linear_combination (100 * X^2 + 8000 * X^3 - 147 * Y^2) * hi
  have hx := hS 3
  have hy := hS 5
  have hs (a : ℕ) : Pair p a a := by simpa using Pair.int (p := p) (a : ℤ)
  apply Match.integral (B := qExpansion 1 discriminant)
  rw [hq]
  exact ((hZ.add (Match.scale (by simpa using hs 100) (hx.mul hx))).add
    (Match.scale (by simpa using hs 8000) ((hx.mul hx).mul hx))).sub
    (Match.scale (by simpa using hs 147) (hy.mul hy))

end WeightReduction

namespace WeightReduction

/-- 每个奇素数只需验证从 p+1 到 p+11 的六个偶权。 -/
theorem reduction :
    (type_of% @OMA.S_mo_142468.main) ↔
    ∀ p : ℕ, p.Prime → 3 ≤ p →
      ∀ k : ℤ, Even k → (p : ℤ)+1 ≤ k → k < (p : ℤ)+13 → Drop p k := by
  constructor
  · intro h p hp h3 k _ hl _
    have e := h.1 p k hp h3 hl
    rw [level_one] at e
    exact e
  · intro base
    refine ⟨?_, at_two⟩
    intro p k hp h3 hl
    have : Fact p.Prime := ⟨hp⟩
    rcases Int.even_or_odd k with hk | hk
    · rw [level_one]
      exact drop_by_induction h3 delta_all (base p hp h3) hk hl
    · exact odd_case p hk

end WeightReduction
end

/- IS 表示所有系数在 p 处整，BS 表示乘以同一个 p 的幂后所有系数在 p 处整。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 PowerSeries
variable {p : ℕ} [Fact p.Prime] {x y : ℂ} {X Y : PowerSeries ℂ}

def Integral (p : ℕ) (x : ℂ) := ∃ r, ReducesTo p x r
def IS (p : ℕ) (X : PowerSeries ℂ) := ∀ i, Integral p (X.coeff i)
def BS (p : ℕ) (X : PowerSeries ℂ) := ∃ m : ℕ, IS p (((p : ℂ)^m) • X)

lemma Integral.int (a : ℤ) : Integral p a := ⟨_, reduces_int p a⟩
lemma Integral.nat (a : ℕ) : Integral p a := by simpa using Integral.int (p:=p) a
lemma Integral.zero : Integral p 0 := by simpa using Integral.int (p:=p) 0
lemma Integral.one : Integral p 1 := by simpa using Integral.int (p:=p) 1
lemma Integral.add (h : Integral p x) (g : Integral p y) : Integral p (x+y) := by
  obtain ⟨_,hx⟩ := h
  obtain ⟨_,hy⟩ := g
  exact ⟨_,red_add hx hy⟩
lemma Integral.mul (h : Integral p x) (g : Integral p y) : Integral p (x*y) := by
  obtain ⟨_,hx⟩ := h
  obtain ⟨_,hy⟩ := g
  exact ⟨_,red_mul hx hy⟩
lemma Integral.sub (h : Integral p x) (g : Integral p y) : Integral p (x-y) := by
  simpa [sub_eq_add_neg] using h.add ((Integral.int (-1)).mul g)
lemma Integral.pow (h : Integral p x) (n : ℕ) : Integral p (x^n) := by
  induction n with
  | zero => simpa using Integral.one (p:=p)
  | succ n ih => rw [pow_succ]; exact ih.mul h
lemma Integral.sum {ι : Type} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, Integral p (f i)) : Integral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Integral.zero (p:=p)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma p_ne (p : ℕ) [Fact p.Prime] : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma red_zero (h : Integral p x) : ReducesTo p (p*x) 0 := by
  obtain ⟨r,hr⟩ := h
  simpa using red_mul (reduces_int p p) hr

lemma div_p {r : ZMod p} (a : ReducesTo p x r) (b : ReducesTo p y r) :
    Integral p ((x-y) / p) := by
  obtain ⟨m,n,hn,hx,hx'⟩ := a
  obtain ⟨u,v,hv,hy,hy'⟩ := b
  have he : (p:ℤ) ∣ m*v-u*n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hx', ← hy']
    ring
  obtain ⟨c,hc⟩ := he
  have hnv : ((n*v:ℤ) : ZMod p) ≠ 0 := by simpa using mul_ne_zero hn hv
  refine ⟨(c:ZMod p) / ((n*v:ℤ):ZMod p), c, n*v, hnv, ?_, div_mul_cancel₀ _ hnv⟩
  have hc' : (m:ℂ)*v-u*n = p*(c:ℂ) := by exact_mod_cast hc
  rw [← hx, ← hy] at hc'
  rw [Int.cast_mul, div_mul_eq_mul_div, div_eq_iff (p_ne p)]
  linear_combination hc'

lemma match_of_div (h : Integral p x) (g : Integral p ((x-y)/p)) : Pair p x y := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,hr,?_⟩
  have hz := red_add hr (red_zero ((Integral.int (-1)).mul g))
  rw [add_zero, show x + (p:ℂ) * ((↑(-1:ℤ) : ℂ) * ((x-y)/p)) = y by
    push_cast; field_simp [p_ne p]; ring] at hz
  exact hz

lemma Integral.rat (h : Integral p x) : ∃ q : ℚ, (q : ℂ) = x := by
  obtain ⟨r,a,b,hb,e,_⟩ := h
  have hn : b ≠ 0 := by rintro rfl; simp at hb
  exact ⟨a/b, by push_cast; exact (div_eq_iff (by exact_mod_cast hn : (b:ℂ) ≠ 0)).mpr e.symm⟩

lemma bound_rat (p : ℕ) [Fact p.Prime] (x : ℚ) : ∃ m : ℕ, Integral p ((p : ℂ)^m * x) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m,b,hb,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_pos.ne' p hp.ne_one
  have hn : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨m, x.num / (b : ZMod p), x.num, b, by simpa using hn, ?_, by simpa using div_mul_cancel₀ (x.num : ZMod p) hn⟩
  have h : (x:ℂ) * x.den = x.num := by exact_mod_cast Rat.mul_den_eq_num x
  rw [e] at h
  push_cast at *
  linear_combination h

omit [Fact p.Prime] in
lemma IS.matchSelf (h : IS p X) : Match p X X := fun i => by
  obtain ⟨r,hr⟩ := h i
  exact ⟨r,hr,hr⟩
omit [Fact p.Prime] in
lemma Match.left (h : Match p X Y) : IS p X := fun i => by
  obtain ⟨r,hr,_⟩ := h i
  exact ⟨r,hr⟩

lemma IS.mul (h : IS p X) (g : IS p Y) : IS p (X*Y) := (h.matchSelf.mul g.matchSelf).left
lemma IS.add (h : IS p X) (g : IS p Y) : IS p (X+Y) := (h.matchSelf.add g.matchSelf).left
lemma IS.sub (h : IS p X) (g : IS p Y) : IS p (X-Y) := (h.matchSelf.sub g.matchSelf).left
lemma IS.scale (hx : Integral p x) (h : IS p X) : IS p (x • X) := by
  intro i
  rw [coeff_smul]
  exact hx.mul (h i)
lemma IS.zero : IS p 0 := fun i => by rw [map_zero]; exact Integral.zero
lemma IS.one : IS p 1 := fun i => by
  rw [coeff_one]; split
  · exact Integral.one
  · exact Integral.zero
lemma IS.pow (h : IS p X) (n : ℕ) : IS p (X^n) := by
  induction n with
  | zero => rw [pow_zero]; exact IS.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

omit [Fact p.Prime] in
lemma IS.bs (h : IS p X) : BS p X := ⟨0, by simpa using h⟩

lemma BS.up {m n : ℕ} (h : IS p ((p:ℂ)^m • X)) (hle : m ≤ n) : IS p ((p:ℂ)^n • X) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm,pow_add,mul_smul]
  exact IS.scale ((Integral.nat p).pow b) h

lemma BS.add (h : BS p X) (g : BS p Y) : BS p (X+Y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b, by rw [smul_add]; exact (BS.up ha (by omega)).add (BS.up hb (by omega))⟩

lemma BS.mul (h : BS p X) (g : BS p Y) : BS p (X*Y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b, by simpa only [add_comm a b, pow_add, mul_smul, smul_mul_assoc, mul_smul_comm] using ha.mul hb⟩

lemma BS.smul (r : ℚ) (h : BS p X) : BS p ((r : ℂ) • X) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := bound_rat p r
  exact ⟨a+b, by simpa only [pow_add, mul_smul, smul_comm (r:ℂ), smul_comm ((p:ℂ)^b) ((p:ℂ)^a)]
    using IS.scale hb ha⟩

lemma BS.rat (h : BS p X) (i : ℕ) : ∃ r : ℚ, (r : ℂ) = X.coeff i := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨r,hr⟩ := (hm i).rat
  rw [coeff_smul, smul_eq_mul] at hr
  exact ⟨r/p^m, by push_cast; rw [hr,mul_div_cancel_left₀ _ (pow_ne_zero _ (p_ne p))]⟩

def ratMap : ℂ →ₗ[ℚ] ℚ :=
  (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)).choose

lemma ratMap_cast (r : ℚ) : ratMap r = r := by
  have h := (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)).choose_spec
  exact DFunLike.congr_fun h r

lemma BS.cast (h : BS p X) (i : ℕ) : ((ratMap (X.coeff i) : ℚ) : ℂ) = X.coeff i := by
  obtain ⟨r,hr⟩ := h.rat i
  rw [← hr,ratMap_cast]

end WeightReduction
end

/- 在任意正整数宽度下，从收敛的 q 展开推导有界性和逐项求导公式。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma

abbrev FunH := ℍ → ℂ
abbrev qp := Function.Periodic.qParam
def Expands (h : ℕ) (f : FunH) (X : PowerSeries ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun i => X.coeff i * qp h z ^ i) (f z)

structure Reg (h : ℕ) (f : FunH) : Prop where
  pos : 0 < (h : ℝ)
  holo : MDiff f
  per : Periodic (f ∘ ofComplex) (h : ℂ)
  bdd : IsBoundedAtImInfty f

variable {h p : ℕ} {f g : FunH} {X : PowerSeries ℂ}
lemma Reg.ana (a : Reg h f) : AnalyticAt ℂ (cuspFunction h f) 0 :=
  analyticAt_cuspFunction_zero a.pos (by simpa using a.per) a.holo a.bdd

lemma Reg.series (a : Reg h f) : Expands h f (qExpansion h f) :=
  fun z => UpperHalfPlane.hasSum_qExpansion a.pos (by simpa using a.per) a.holo a.bdd z

lemma Expands.reg (a : Expands h f X) (hh : 0 < (h : ℝ)) (hf : MDiff f) : Reg h f := by
  refine ⟨hh,hf,?_,isBoundedAtImInfty_of_hasSum_qExpansion hh a⟩
  intro w
  by_cases! hw : 0 < w.im
  · have hw' : 0 < (w + h).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    have he : qp h (w+h) = qp h w := by
      have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by exact_mod_cast hh.ne')
      unfold qp Periodic.qParam
      push_cast
      rw [show 2 * (π:ℂ) * I * (w+h) / h = 2 * π * I * w / h + 2 * π * I by field_simp,
        Complex.exp_periodic]
    have hx := a ⟨w+h,hw'⟩
    simp only [he] at hx
    exact hx.unique (a ⟨w,hw⟩)
  · have hw' : (w + h).im ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw', ofComplex_apply_of_im_nonpos hw]

lemma Expands.eq (a : Expands h f X) (hh : 0 < (h : ℝ)) (hf : MDiff f) :
    qExpansion h f = X := by
  ext i
  exact (UpperHalfPlane.qExpansion_coeff_unique (⟨f,hf.continuous⟩ : C(ℍ,ℂ)) hh (a.reg hh hf).ana a i).symm

lemma Reg.zero (hh : 0 < (h:ℝ)) : Reg h 0 :=
  ⟨hh, mdifferentiable_const, fun _ => rfl, zero_form_isBoundedAtImInfty⟩
lemma Reg.one (hh : 0 < (h:ℝ)) : Reg h 1 :=
  ⟨hh, mdifferentiable_const, fun _ => rfl, (boundedAtImInftySubalgebra ℂ).one_mem⟩
lemma Reg.add (a : Reg h f) (b : Reg h g) : Reg h (f+g) :=
  ⟨a.pos,a.holo.add b.holo, a.per.add b.per, (boundedAtImInftySubalgebra ℂ).add_mem a.bdd b.bdd⟩
lemma Reg.sub (a : Reg h f) (b : Reg h g) : Reg h (f-g) :=
  ⟨a.pos,a.holo.sub b.holo, a.per.sub b.per, (boundedAtImInftySubalgebra ℂ).sub_mem a.bdd b.bdd⟩
lemma Reg.mul (a : Reg h f) (b : Reg h g) : Reg h (f*g) :=
  ⟨a.pos,a.holo.mul b.holo, a.per.mul b.per, (boundedAtImInftySubalgebra ℂ).mul_mem a.bdd b.bdd⟩
lemma Reg.scale (c : ℂ) (a : Reg h f) : Reg h (c • f) :=
  ⟨a.pos,mdifferentiable_const.mul a.holo, fun z => congrArg (c * ·) (a.per z),
    (boundedAtImInftySubalgebra ℂ).smul_mem a.bdd c⟩

lemma Reg.pow (a : Reg h f) (i : ℕ) : Reg h (f^i) := by
  induction i with
  | zero => rw [pow_zero]; exact Reg.one a.pos
  | succ n ih => rw [pow_succ]; exact ih.mul a

lemma Reg.qpow (a : Reg h f) (i : ℕ) : qExpansion h (f^i) = qExpansion h f ^ i := by
  induction i with
  | zero => simp [UpperHalfPlane.qExpansion_one]
  | succ n ih => rw [pow_succ,UpperHalfPlane.qExpansion_mul (a.pow n).ana a.ana, ih, pow_succ]

lemma Reg.sl {k : ℤ} (F : ModularForm 𝒮ℒ k) : Reg 1 F :=
  ⟨by norm_num, F.holo', by simpa using
    SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL,
    ModularFormClass.bdd_at_infty F⟩

lemma Expands.wide (a : Expands 1 f X) (hh : h ≠ 0) :
    Expands h f (expand h hh X) := by
  intro z
  have hq : (qp h z)^h = qp 1 z := by
    unfold qp Periodic.qParam
    have : (h:ℂ) ≠ 0 := by exact_mod_cast hh
    rw [← exp_nat_mul]
    push_cast
    congr 1
    field
  have hI : Injective (fun i : ℕ => h*i) := fun _ _ he => Nat.eq_of_mul_eq_mul_left (by omega) he
  rw [← hI.hasSum_iff (by
    intro b hb
    rw [coeff_expand,if_neg (show ¬ h ∣ b from fun ⟨i,hi⟩ => hb ⟨i,hi.symm⟩),zero_mul])]
  simpa only [Function.comp_def, coeff_expand, dvd_mul_right, if_true, Nat.mul_div_cancel_left _
    (Nat.pos_of_ne_zero hh), pow_mul, hq, Nat.cast_one] using a z

lemma Reg.wide (a : Reg 1 f) (hh : h ≠ 0) : Reg h f :=
  (a.series.wide hh).reg (by exact_mod_cast Nat.pos_of_ne_zero hh) a.holo

lemma Reg.expand (a : Reg 1 f) (hh : h ≠ 0) :
    qExpansion h f = PowerSeries.expand h hh (qExpansion 1 f) := by
  simpa using (a.series.wide hh).eq (by exact_mod_cast Nat.pos_of_ne_zero hh) a.holo

lemma Reg.derivedSeries (a : Reg h f) :
    Expands h (Derivative.normalizedDerivOfComplex f)
      (PowerSeries.mk fun i => (i:ℂ) / h * (qExpansion h f).coeff i) := by
  intro z
  let c := fun i => (qExpansion h f).coeff i
  let F := fun (i : ℕ) (w : ℂ) => c i * qp h w ^ i
  let w : ℍ := ⟨⟨0,z.im/2⟩, half_pos z.im_pos⟩
  let U := {x : ℂ | w.im < x.im}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_im
  have hz : (z:ℂ) ∈ U := half_lt_self z.im_pos
  have hc := (a.series w).summable.norm
  have hD (i : ℕ) : DifferentiableOn ℂ (F i) U :=
    (differentiable_const _ |>.mul ((Periodic.differentiable_qParam (h := (h:ℝ))).pow i)).differentiableOn
  have hB (i : ℕ) (x : ℂ) (hx : x ∈ U) :
      ‖F i x‖ ≤ ‖(qExpansion h f).coeff i * qp h w ^ i‖ := by
    simp only [F, c, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
    rw [Periodic.norm_qParam,Periodic.norm_qParam, Real.exp_le_exp, div_le_div_iff_of_pos_right a.pos]
    exact mul_le_mul_of_nonpos_left (le_of_lt hx) (by have := Real.pi_pos; linarith)
  have hd := Complex.hasSum_deriv_of_summable_norm hc hD hu hB hz
  have he : (fun v => ∑' i, F i v) =ᶠ[𝓝 (z:ℂ)] f ∘ ofComplex := by
    filter_upwards [hu.mem_nhds hz] with v hv
    have hv' := lt_trans w.im_pos hv
    rw [Function.comp_apply,ofComplex_apply_of_im_pos hv']
    exact (a.series ⟨v,hv'⟩).tsum_eq
  rw [he.deriv_eq] at hd
  refine (hd.mul_left (2 * π * I)⁻¹).congr_fun ?_
  intro i
  have hder : HasDerivAt (qp h) (qp h z * (2 * π * I / h)) (z:ℂ) := by
    simpa [qp, Periodic.qParam] using!
      ((((hasDerivAt_id' (z:ℂ)).const_mul (2 * π * I)).div_const (h:ℂ)).cexp)
  have hi := ((hder.pow i).const_mul (c i)).deriv
  change deriv (F i) (z:ℂ) = _ at hi
  rw [hi,coeff_mk]
  unfold c
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ]
    have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp

lemma Reg.derived (a : Reg h f) : Reg h (Derivative.normalizedDerivOfComplex f) :=
  a.derivedSeries.reg a.pos (Derivative.normalizedDerivOfComplex_mdifferentiable a.holo)
lemma Reg.qderived (a : Reg h f) (i : ℕ) :
    (qExpansion h (Derivative.normalizedDerivOfComplex f)).coeff i =
     (i:ℂ) / h * (qExpansion h f).coeff i := by
  rw [a.derivedSeries.eq a.pos a.derived.holo,coeff_mk]
end WeightReduction
end

/- 除以 Δ。宽度 h 的展开必须先消去前 h 项。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
variable {p h : ℕ} [Fact p.Prime] {f g : FunH} {X Y : PowerSeries ℂ}

lemma IS.expand (a : IS p X) (hh : h ≠ 0) : IS p (PowerSeries.expand h hh X) := by
  intro i
  rw [coeff_expand]; split
  · exact a _
  · exact Integral.zero

lemma IS.cancel (a : IS p X) (g : IS p (X*Y)) (hz : ∀ i < h, X.coeff i = 0)
    (ho : X.coeff h = 1) : IS p Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 := g (h+n)
    rw [coeff_mul] at h0
    let S := Finset.HasAntidiagonal.antidiagonal (h+n)
    have hs : (h,n) ∈ S := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase S _ hs,ho,one_mul] at h0
    have h1 : Integral p (∑ i ∈ S.erase (h,n), X.coeff i.1 * Y.coeff i.2) := by
      apply Integral.sum
      rintro ⟨i,j⟩ hij
      obtain ⟨he,hm⟩ := Finset.mem_erase.mp hij
      have he' : i+j = h+n := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
      by_cases hi : i < h
      · simp only [hz i hi,zero_mul]; exact Integral.zero
      have hj : j < n := by
        simp only [ne_eq, Prod.mk.injEq] at he
        omega
      exact (a i).mul (ih j hj)
    simpa using h0.sub h1

lemma BS.cancel (a : IS p X) (g : BS p (X*Y)) (hz : ∀ i < h, X.coeff i = 0)
    (ho : X.coeff h = 1) : BS p Y := by
  obtain ⟨m,hm⟩ := g
  rw [← mul_smul_comm] at hm
  exact ⟨m,a.cancel hm hz ho⟩

def cusp (h : ℕ) (f : FunH) : Prop := ∀ i < h, (qExpansion h f).coeff i = 0

lemma delta_reg (hh : h ≠ 0) : Reg h discriminant :=
  (Reg.sl (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).wide hh

lemma delta_q (hh : h ≠ 0) :
    qExpansion h discriminant = expand h hh (qExpansion 1 discriminant) := by
  simpa only [Nat.cast_one] using! (Reg.sl (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).expand hh

lemma delta_lt (hh : h ≠ 0) : cusp h discriminant := by
  intro i hi
  rw [delta_q hh, coeff_expand]
  split
  · rw [Nat.div_eq_of_lt hi]
    exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  · rfl

lemma delta_lead (hh : h ≠ 0) : (qExpansion h discriminant).coeff h = 1 := by
  rw [delta_q hh,coeff_expand,if_pos (dvd_refl _),Nat.div_self (Nat.pos_of_ne_zero hh)]
  exact discriminant_qExpansion_coeff_one

lemma delta_IS (hh : h ≠ 0) : IS p (qExpansion h discriminant) := by
  rw [delta_q hh]
  exact IS.expand (show IS p (qExpansion 1 discriminant) from delta_all) hh

lemma qp_pow (hh : h ≠ 0) (z : ℍ) : (qp h z)^h = qp 1 z := by
  unfold qp Periodic.qParam
  have : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  rw [← exp_nat_mul]
  push_cast
  congr 1
  field

lemma Reg.divDelta (a : Reg h f) (hz : cusp h f) : Reg h (f / discriminant) := by
  have hh : h ≠ 0 := by exact_mod_cast a.pos.ne'
  have b := delta_reg hh
  refine ⟨a.pos,a.holo.div b.holo discriminant_ne_zero, a.per.div b.per,?_⟩
  have hc : IsBoundedAtImInfty (fun z : ℍ => f z / qp 1 z) := by
    refine isBoundedAtImInfty_of_hasSum_qExpansion (c:=fun i => (qExpansion h f).coeff (i+h)) a.pos ?_
    intro z
    have hs := (hasSum_nat_add_iff' h).mpr (a.series z)
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i (Finset.mem_range.mp hi), zero_mul]),sub_zero] at hs
    simpa only [pow_add,qp_pow hh, ← mul_assoc, mul_div_cancel_right₀ _ (Periodic.qParam_ne_zero _),
      smul_eq_mul] using hs.div_const (qp 1 z)
  have ht : Tendsto (fun z : ℍ => qp 1 z / discriminant z) atImInfty (𝓝 1) := by
    have l := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ (by simp)
    rw [inv_one] at l
    refine l.congr (fun z => ?_)
    rw [discriminant_eq_q_prod]
    unfold qp
    rw [div_eq_mul_inv,mul_inv,←mul_assoc,mul_inv_cancel₀ (Periodic.qParam_ne_zero _),one_mul]
  have hf : (f / discriminant) = (fun z : ℍ => f z / qp 1 z) * (fun z : ℍ => qp 1 z / discriminant z) := by
    funext z
    rw [Pi.div_apply,Pi.mul_apply,div_mul_div_cancel₀ (Periodic.qParam_ne_zero _)]
  rw [hf]
  exact (boundedAtImInftySubalgebra ℂ).mul_mem hc (ht.isBigO_one ℝ)

structure Good (p h : ℕ) (f : FunH)  : Prop extends Reg h f where
  bs : BS p (qExpansion h f)

omit [Fact p.Prime] in
lemma Good.hh (a : Good p h f) : h ≠ 0 := by exact_mod_cast a.pos.ne'

lemma Good.zero (hh : h ≠ 0) : Good p h 0 :=
  ⟨Reg.zero (by exact_mod_cast Nat.pos_of_ne_zero hh),by rw [qExpansion_zero]; exact IS.zero.bs⟩
lemma Good.one (hh : h ≠ 0) : Good p h 1 :=
  ⟨Reg.one (by exact_mod_cast Nat.pos_of_ne_zero hh),by rw [UpperHalfPlane.qExpansion_one]; exact IS.one.bs⟩
lemma Good.add (a : Good p h f) (b : Good p h g) : Good p h (f+g) :=
  ⟨a.toReg.add b.toReg,by rw [UpperHalfPlane.qExpansion_add a.ana b.ana]; exact a.bs.add b.bs⟩
lemma Good.mul (a : Good p h f) (b : Good p h g) : Good p h (f*g) :=
  ⟨a.toReg.mul b.toReg,by rw [UpperHalfPlane.qExpansion_mul a.ana b.ana]; exact a.bs.mul b.bs⟩
lemma Good.scale (r : ℚ) (a : Good p h f) : Good p h ((r:ℂ) • f) :=
  ⟨a.toReg.scale _,by rw [UpperHalfPlane.qExpansion_smul a.ana]; exact a.bs.smul r⟩
lemma Good.sub (a : Good p h f) (b : Good p h g) : Good p h (f-g) := by
  simpa [sub_eq_add_neg] using a.add (b.scale (-1))
lemma Good.pow (a : Good p h f) (i : ℕ) : Good p h (f^i) := by
  induction i with
  | zero => rw [pow_zero]; exact Good.one a.hh
  | succ n ih => rw [pow_succ]; exact ih.mul a
lemma Good.divDelta (a : Good p h f) (hz : cusp h f) : Good p h (f / discriminant) := by
  have b := a.toReg.divDelta hz
  refine ⟨b,BS.cancel (delta_IS a.hh) ?_ (delta_lt a.hh) (delta_lead a.hh)⟩
  rw [← UpperHalfPlane.qExpansion_mul (delta_reg a.hh).ana b.ana,
    show discriminant * (f / discriminant) = f from funext fun z => mul_div_cancel₀ _ (discriminant_ne_zero z)]
  exact a.bs
end WeightReduction
end

/- Γ₀(p) 的陪集、两个尖点的正则性以及有理向量空间。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {f g : FunH} {k l : ℤ}

def rep (p : ℕ) : Option (ZMod p) → SL(2, ℤ)
  | none => 1
  | some i => S * T ^ (i.val : ℤ)

lemma coset (A B : SL(2, ℤ)) :
    A * B⁻¹ ∈ Gamma0 p ↔ (A 1 0 : ZMod p) * B 1 1 = (A 1 1 : ZMod p) * B 1 0 := by
  rw [Gamma0_mem,show (A*B⁻¹).1 = A.1 * (B⁻¹).1 from rfl,
    (Matrix.two_mul_expl A.1 (B⁻¹).1).2.2.1,SL2_inv_expl]
  simp [←sub_eq_add_neg,sub_eq_zero]

lemma rep_row (i : ZMod p) : (rep p (some i)).1 = !![0,-1;1,(i.val:ℤ)] := by
  change S.1 * (T^(i.val:ℤ)).1 = _
  rw [coe_T_zpow]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [S,Matrix.mul_apply,Fin.sum_univ_two]

lemma reps (p : ℕ) [Fact p.Prime] (A : SL(2, ℤ)) :
    ∃ i, A * (rep p i)⁻¹ ∈ Gamma0 p := by
  by_cases h : (A 1 0 : ZMod p) = 0
  · exact ⟨none, by simp [rep,Gamma0_mem,h]⟩
  refine ⟨some ((A 1 1 : ZMod p) / A 1 0), ?_⟩
  rw [coset]
  rw [rep_row]
  simp [mul_div_cancel₀ _ h]

lemma reps_inj {i j : Option (ZMod p)} (h : rep p i * (rep p j)⁻¹ ∈ Gamma0 p) : i = j := by
  rw [coset] at h
  cases i <;> cases j <;>
    simp only [rep_row, show rep p none = 1 from rfl] at h <;> simp_all [eq_comm]

def InvF (p : ℕ) (k : ℤ) (f : FunH) := ∀ A ∈ Gamma0 p, f ∣[k] A = f

omit [Fact p.Prime] in
lemma InvF.eq (h : InvF p k f) {A B : SL(2, ℤ)} (hx : A * B⁻¹ ∈ Gamma0 p) :
    f ∣[k] A = f ∣[k] B := by
  calc
    _ = f ∣[k] (A * B⁻¹ * B) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [slash_mul,h _ hx]

def trF (p : ℕ) [Fact p.Prime] (k : ℤ) (f : FunH) := ∑ i, f ∣[k] (rep p i)

lemma InvF.trace (h : InvF p k f) (A : SL(2, ℤ)) : trF p k f ∣[k] A = trF p k f := by
  choose e he using fun i => reps p (rep p i * A)
  have hi : Injective e := by
    intro i j hij
    have hh := he i
    rw [hij] at hh
    apply reps_inj
    have hx := (Gamma0 p).mul_mem hh ((Gamma0 p).inv_mem (he j))
    simpa [mul_assoc] using hx
  unfold trF
  rw [sum_slash]
  exact Fintype.sum_equiv (Equiv.ofBijective e (⟨hi,Finite.surjective_of_injective hi⟩)) _ _
    fun i => by rw [← slash_mul]; exact h.eq (he i)

omit [Fact p.Prime] in
lemma slashT (k i : ℤ) (f : FunH) (z : ℍ) : (f ∣[k] (T^i)) z = f (T^i • z) := by
  rw [SL_slash_apply]
  simp [ModularGroup.denom_apply,coe_T_zpow,-map_zpow]

structure Form (p : ℕ) (k : ℤ) (f : FunH) : Prop where
  inv : InvF p k f
  inf : Good p 1 f
  oth : Good p p (f ∣[k] S)

lemma Form.mf (a : Form p k f) : ∃ F : ModularForm (level p) k, ⇑F = f := by
  refine ⟨{ toFun := f, holo' := a.inf.holo, slash_action_eq' := ?_, bdd_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨A,hA,rfl⟩
    exact a.inv A hA
  · intro c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (level_sub p))]
    intro A _
    obtain ⟨i,hi⟩ := reps p A
    rw [a.inv.eq hi]
    cases i with
    | none => rw [rep,slash_one]; exact a.inf.bdd
    | some i =>
      rw [rep,slash_mul]
      simp only [isBoundedAtImInfty_iff] at *
      obtain ⟨C,y,hy⟩ := isBoundedAtImInfty_iff.mp a.oth.bdd
      exact ⟨C,y, fun z hz => by rw [slashT]; exact hy _ (by rw [im_T_zpow_smul]; exact hz)⟩

lemma Form.zero : Form p k 0 :=
  ⟨fun _ _ => zero_slash _ _, Good.zero one_ne_zero, by rw [zero_slash]; exact Good.zero (Fact.out : p.Prime).ne_zero⟩

lemma Form.one : Form p 0 1 :=
  ⟨fun A _ => is_invariant_one A, Good.one one_ne_zero, by rw [is_invariant_one]; exact Good.one (Fact.out : p.Prime).ne_zero⟩

lemma Form.add (a : Form p k f) (b : Form p k g) : Form p k (f+g) :=
  ⟨fun A h => by rw [add_slash,a.inv A h,b.inv A h], a.inf.add b.inf,
    by rw [add_slash]; exact a.oth.add b.oth⟩

lemma Form.scale (c : ℚ) (a : Form p k f) : Form p k ((c:ℂ) • f) :=
  ⟨fun A h => by rw [SL_smul_slash,a.inv A h], a.inf.scale c,
    by rw [SL_smul_slash]; exact a.oth.scale c⟩

lemma Form.sub (a : Form p k f) (b : Form p k g) : Form p k (f-g) := by
  simpa [sub_eq_add_neg] using a.add (b.scale (-1))

lemma Form.mul (a : Form p k f) (b : Form p l g) : Form p (k+l) (f*g) :=
  ⟨fun A h => by rw [mul_slash_SL2,a.inv A h,b.inv A h], a.inf.mul b.inf,
    by rw [mul_slash_SL2]; exact a.oth.mul b.oth⟩

lemma Form.pow (a : Form p k f) (m : ℕ) : Form p (m*k) (f^m) := by
  induction m with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact Form.one
  | succ m ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul a

omit [Fact p.Prime] in
lemma slashSL (F : ModularForm 𝒮ℒ k) (A : SL(2, ℤ)) : (⇑F ∣[k] A) = F :=
  F.slash_action_eq' _ ⟨A,rfl⟩

lemma Form.sl (F : ModularForm 𝒮ℒ k) (a : IsIntegralAt p F) : Form p k F := by
  have hp := (Fact.out : p.Prime).ne_zero
  have ha : IS p (qExpansion 1 F) := a
  refine ⟨fun A _ => slashSL F A, ⟨Reg.sl F,by simpa using ha.bs⟩,?_⟩
  rw [slashSL]
  exact ⟨(Reg.sl F).wide hp,by rw [(Reg.sl F).expand hp]; simpa using (ha.expand hp).bs⟩

lemma slashD (A : SL(2, ℤ)) : discriminant ∣[(12:ℤ)] A = discriminant :=
  slashSL (CuspForm.discriminant : ModularForm 𝒮ℒ 12) A

lemma Form.divDelta (a : Form p k f) (h : cusp 1 f) (h' : cusp p (f ∣[k] S)) :
    Form p (k-12) (f / discriminant) :=
  ⟨fun A ha => by rw [div_slash_SL2,a.inv _ ha,slashD],a.inf.divDelta h,
    by rw [div_slash_SL2,slashD]; exact a.oth.divDelta h'⟩

def space (p : ℕ) [Fact p.Prime] (k : ℤ) : Submodule ℚ FunH where
  carrier := {f | Form p k f}
  zero_mem' := Form.zero
  add_mem' := Form.add
  smul_mem' c f h := by
    change Form p k (c • f)
    rw [← Rat.cast_smul_eq_qsmul ℂ]
    exact Form.scale c h
end WeightReduction
end

/- 变换 z ↦ pz 和交换两个尖点的 Fricke 变换。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {f : FunH} {k : ℤ}
def dil (p : ℕ) [Fact p.Prime] (z : ℍ) : ℍ :=
  ⟨p * (z:ℂ), by simpa using mul_pos (show 0 < (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).pos) z.im_pos⟩
def shr (p : ℕ) [Fact p.Prime] (z : ℍ) : ℍ :=
  ⟨(z:ℂ)/p, by
    rw [show (p : ℂ) = ((p:ℝ):ℂ) by simp, div_ofReal_im]
    exact div_pos z.im_pos (by exact_mod_cast (Fact.out : p.Prime).pos)⟩
def up (p : ℕ) [Fact p.Prime] (f : FunH) := f ∘ dil p
def down (p : ℕ) [Fact p.Prime] (f : FunH) := f ∘ shr p

lemma holo_up (p : ℕ) [Fact p.Prime] (a : MDiff f) : MDiff (up p f) := by
  intro z
  rw [mdifferentiableAt_iff]
  have h := mdifferentiableAt_iff.mp (a (dil p z))
  have h' : DifferentiableAt ℂ ((f ∘ ofComplex) ∘ (fun x : ℂ => p*x)) (z:ℂ) :=
    h.comp (z:ℂ) (show DifferentiableAt ℂ (fun x : ℂ => p*x) (z:ℂ) by fun_prop)
  apply h'.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with x hx
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos hx,up]
  exact (congrArg f (ofComplex_apply (dil p ⟨x,hx⟩))).symm

lemma qp_dil (z : ℍ) : qp p (dil p z) = qp 1 z := by
  unfold qp Periodic.qParam
  change exp (_ * ((p:ℂ)*z) / _) = _
  push_cast
  congr 1
  field_simp [p_ne p]

lemma qp_shr (z : ℍ) : qp 1 (shr p z) = qp p z := by
  unfold qp Periodic.qParam
  change exp (_ * ((z:ℂ)/p) / _) = _
  push_cast
  congr 1
  ring

lemma Reg.upSeries (a : Reg p f) : Expands 1 (up p f) (qExpansion p f) := by
  intro z
  simpa only [qp_dil, Nat.cast_one] using! a.series (dil p z)

lemma Reg.qup (a : Reg p f) : qExpansion 1 (up p f) = qExpansion p f := by
  simpa using a.upSeries.eq (by norm_num) (holo_up p a.holo)

lemma Reg.qdown (a : Reg 1 f) (p : ℕ) [Fact p.Prime] (hd : MDiff (down p f)) :
    Reg p (down p f) ∧ qExpansion p (down p f) = qExpansion 1 f := by
  have b : Expands p (down p f) (qExpansion 1 f) := by
    intro z
    simpa only [Nat.cast_one,qp_shr] using! a.series (shr p z)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  exact ⟨b.reg hp hd,b.eq hp hd⟩

lemma up_S (p : ℕ) [Fact p.Prime] (k : ℤ) (f : FunH) :
    (up p f ∣[k] S) = ((p:ℂ)^(-k)) • down p (f ∣[k] S) := by
  funext z
  simp only [up,down,comp_apply,SL_slash_apply,denom_S, Pi.smul_apply, smul_eq_mul]
  have he : dil p (S • z) = S • shr p z := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul,modular_S_smul]
    change (p:ℂ) * (- (z:ℂ))⁻¹ = (- ((z:ℂ)/p))⁻¹
    rw [← neg_div,inv_div,div_eq_mul_inv]
  rw [he, mul_comm ((p:ℂ)^(-k)), mul_assoc, ←mul_zpow, show (shr p z:ℂ) = z/p from rfl,
    div_mul_cancel₀ _ (p_ne p)]

set_option maxHeartbeats 700000 in
lemma Reg.upS (a : Reg p f) (b : Good p 1 (f ∣[k] S)) : Good p p (up p f ∣[k] S) := by
  have h : MDiff (up p f ∣[k] S) := (holo_up p a.holo).slash k (S : GL (Fin 2) ℝ)
  rw [up_S] at h ⊢
  have h' : MDiff (down p (f ∣[k] S)) := by
    have he : MDiff (((p:ℂ)^(-k))⁻¹ • ((p:ℂ)^(-k) • down p (f ∣[k] S))) :=
      mdifferentiable_const.mul h
    rwa [inv_smul_smul₀ (zpow_ne_zero _ (p_ne p))] at he
  obtain ⟨hr,hq⟩ := b.toReg.qdown p h'
  have hh : Good p p (down p (f ∣[k] S)) := ⟨hr, by rw [hq]; simpa using b.bs⟩
  simpa using hh.scale ((p:ℚ)^(-k))

lemma inv_up (a : ∀ A : SL(2, ℤ), (A 0 1 : ZMod p) = 0 → f ∣[k] A = f) :
    InvF p k (up p f) := by
  intro A ha
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp ha)
  let B : SL(2, ℤ) := ⟨!![A 0 0,(p:ℤ)*A 0 1;c,A 1 1],by
    have hx := A.property
    rw [Matrix.det_fin_two,hc] at hx
    simp [Matrix.det_fin_two]
    linear_combination hx⟩
  have hb : (B 0 1 : ZMod p) = 0 := by simp [B]
  funext z
  have hd : (denom B (dil p z) : ℂ) = denom A z := by
    rw [ModularGroup.denom_apply,ModularGroup.denom_apply]
    change (c:ℂ) * ((p:ℂ)*z) + ↑(A 1 1) = ↑(A 1 0) * (z:ℂ) + ↑(A 1 1)
    rw [hc]
    push_cast
    ring
  have he : dil p (A • z) = B • dil p z := by
    apply UpperHalfPlane.ext
    change (p:ℂ) * ↑(A • z) = _
    rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
    simp [B,hc,show (dil p z:ℂ) = p*(z:ℂ) from rfl]
    ring
  rw [SL_slash_apply]
  change f (dil p (A • z)) * _ = f (dil p z)
  rw [he,←hd,← SL_slash_apply,a B hb]

lemma old (p : ℕ) [Fact p.Prime] (F : ModularForm 𝒮ℒ k) (hi : IsIntegralAt p F) :
    Form p k (up p F) := by
  have a := Form.sl F hi
  have b := (Reg.sl F).wide (Fact.out : p.Prime).ne_zero
  refine ⟨inv_up (fun A _ => slashSL F A),
    ⟨b.upSeries.reg (by norm_num) (holo_up p b.holo),?_⟩,b.upS (by rw [slashSL]; exact a.inf)⟩
  rw [Nat.cast_one,b.qup]
  have o := a.oth
  rw [slashSL] at o
  exact o.bs

def flipF (p : ℕ) [Fact p.Prime] (k : ℤ) (f : FunH) := up p (f ∣[k] S)

lemma twice (a : Form p k f) : (f ∣[k] S) ∣[k] S = f := by
  rw [← slash_mul]
  apply a.inv
  rw [Gamma0_mem,show (S*S).1 = S.1 * S.1 from rfl,S_mul_S_eq]
  simp

lemma Form.flip (a : Form p k f) : Form p k (flipF p k f) := by
  refine ⟨inv_up ?_, ⟨a.oth.upSeries.reg (by norm_num) (holo_up p a.oth.holo),
    by rw [flipF,Nat.cast_one,a.oth.qup]; exact a.oth.bs⟩, a.oth.toReg.upS (by rw [twice a]; exact a.inf)⟩
  intro A hA
  rw [← slash_mul]
  apply a.inv.eq
  rw [coset,show (S*A).1 = S.1*A.1 from rfl,
    (Matrix.two_mul_expl S.1 A.1).2.2.1,(Matrix.two_mul_expl S.1 A.1).2.2.2]
  simp [S,hA]

lemma Form.qflip (a : Form p k f) : qExpansion 1 (flipF p k f) = qExpansion p (f ∣[k] S) :=
  a.oth.qup
lemma Form.qflipS (a : Form p k f) :
    qExpansion p (flipF p k f ∣[k] S) = ((p:ℂ)^(-k)) • qExpansion 1 f := by
  have h := a.flip.oth.toReg
  rw [flipF,up_S,twice a] at h ⊢
  have h' := h.scale ((p:ℂ)^(-k))⁻¹
  rw [inv_smul_smul₀ (zpow_ne_zero _ (p_ne p))] at h'
  rw [UpperHalfPlane.qExpansion_smul h'.ana,(a.inf.toReg.qdown p h'.holo).2]
end WeightReduction
end

/- 对平移求和，只保留下标被 p 整除的系数。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {f g : FunH} {k : ℤ}

lemma zsum (r : ℂ) : ∑ i : ZMod p, r^i.val = ∑ i ∈ Finset.range p, r^i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (ZMod.finEquiv p).symm.toEquiv _ _ fun i => by
    cases p with
    | zero => exact absurd rfl (Fact.out : Nat.Prime 0).ne_zero
    | succ p => rfl

lemma rot_sum (z : ℍ) (n : ℕ) :
    ∑ i : ZMod p, qp p (T ^ (i.val:ℤ) • z : ℍ) ^ n =
      if p ∣ n then (p:ℂ) * qp p z ^ n else 0 := by
  let r := exp (2 * π * I / p)
  have hr : IsPrimitiveRoot r p := Complex.isPrimitiveRoot_exp _ (Fact.out : p.Prime).ne_zero
  have he (i : ZMod p) : qp p (T ^ (i.val:ℤ) • z : ℍ)^n = (r^n)^i.val * qp p z^n := by
    rw [← pow_mul,mul_comm n i.val,pow_mul,← mul_pow, coe_T_zpow_smul_eq]
    congr 1
    unfold r qp Periodic.qParam
    rw [←exp_nat_mul,←exp_add]
    push_cast
    congr 1
    ring
  simp_rw [he,←Finset.sum_mul,zsum]
  split
  · rename_i h
    rw [(hr.pow_eq_one_iff_dvd n).mpr h]
    simp
  · rename_i h
    have hn : r^n ≠ 1 := mt (hr.pow_eq_one_iff_dvd n).mp h
    rw [geom_sum_eq hn,← pow_mul, mul_comm n p, pow_mul,hr.pow_eq_one,one_pow,sub_self,zero_div,zero_mul]

lemma Reg.avg (a : Reg p g) (z : ℍ) :
    HasSum (fun n => ((p:ℂ)*(qExpansion p g).coeff (p*n)) * qp 1 z ^ n)
      (∑ i : ZMod p, g (T ^ (i.val:ℤ) • z)) := by
  have e (n : ℕ) : (∑ i : ZMod p, (qExpansion p g).coeff n * qp p (T^(i.val:ℤ) • z : ℍ)^n) =
      (qExpansion p g).coeff n * (if p ∣ n then (p:ℂ)*qp p z^n else 0) := by
    rw [←Finset.mul_sum,rot_sum]
  have hs := hasSum_sum (s:=Finset.univ) (fun (i : ZMod p) _ => a.series (T^(i.val:ℤ) • z))
  simp_rw [e] at hs
  have hp := (Fact.out : p.Prime).ne_zero
  have hI : Injective (fun i : ℕ => p*i) := fun _ _ he => Nat.eq_of_mul_eq_mul_left (by omega) he
  rw [← hI.hasSum_iff (by
    intro b hb
    rw [if_neg (show ¬ p ∣ b from fun ⟨i,hi⟩ => hb ⟨i,hi.symm⟩),mul_zero])] at hs
  simpa only [Function.comp_def,dvd_mul_right,if_true,pow_mul,qp_pow hp,mul_comm,mul_assoc,
    mul_left_comm] using hs

def traceQ (p : ℕ) (X Y : PowerSeries ℂ) :=
  X + PowerSeries.mk (fun n => (p:ℂ) * Y.coeff (p*n))

lemma Form.traceSeries (a : Form p k f) :
    Expands 1 (trF p k f) (traceQ p (qExpansion 1 f) (qExpansion p (f ∣[k] S))) := by
  intro z
  simp only [trF,Fintype.sum_option,rep,slash_one,slash_mul,Finset.sum_apply,slashT]
  simpa only [traceQ,map_add,coeff_mk,add_mul,Nat.cast_one] using
    (a.inf.series z).add (a.oth.avg z)

lemma Form.traceMF (a : Form p k f) : ∃ F : ModularForm 𝒮ℒ k, ⇑F = trF p k f := by
  have hd : MDiff (trF p k f) := by
    unfold trF
    exact MDifferentiable.sum (fun i _ => a.inf.holo.slash k (rep p i))
  have hb := (a.traceSeries.reg (by norm_num) hd).bdd
  refine ⟨{toFun := trF p k f, holo' := hd, slash_action_eq' := ?_, bdd_at_cusps' := ?_},rfl⟩
  · rintro _ ⟨A,rfl⟩
    exact a.inv.trace A
  · intro c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro A _
    rw [a.inv.trace A]
    exact hb

lemma Form.qtr (a : Form p k f) :
    qExpansion 1 (trF p k f) = traceQ p (qExpansion 1 f) (qExpansion p (f ∣[k] S)) := by
  obtain ⟨F,hF⟩ := a.traceMF
  have hd : MDiff (⇑F) := F.holo'
  rw [hF] at hd
  simpa using a.traceSeries.eq (by norm_num) hd

lemma Form.goodTr (a : Form p k f) : Good p 1 (trF p k f) := by
  obtain ⟨F,hF⟩ := a.traceMF
  have hx := Reg.sl F
  rw [hF] at hx
  refine ⟨hx,?_⟩
  rw [Nat.cast_one,a.qtr]
  apply BS.add (by simpa using a.inf.bs : BS p (qExpansion 1 f))
  obtain ⟨n,hn⟩ := a.oth.bs
  refine ⟨n,fun i => ?_⟩
  have h := (Integral.nat p (p:=p)).mul (hn (p*i))
  rw [coeff_smul,coeff_mk,smul_eq_mul]
  simpa only [coeff_smul,smul_eq_mul,mul_left_comm] using h
end WeightReduction
end

/- 抽象的维数计算。对相邻两层之和作投影，利用平方为零的算子迹为零。 -/
noncomputable section
namespace WeightReduction
open Module LinearMap
variable {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

def dimQ (A : Submodule ℚ E) : ℤ := (finrank ℚ A : ℤ)
def layer (V : ℤ → Submodule ℚ E) (n : ℤ) := V n ⊔ V (n-1)

lemma traceProj (P : E →ₗ[ℚ] E) (A : Submodule ℚ E) (ha : ∀ x, P x ∈ A)
    (hb : ∀ x ∈ A, P x = x) : trace ℚ E P = (dimQ A : ℚ) := by
  let L := P.codRestrict A ha
  have h : L.comp A.subtype = LinearMap.id := LinearMap.ext fun x => Subtype.ext (hb _ x.property)
  change trace ℚ E (A.subtype.comp L) = _
  rw [trace_comp_comm', h, trace_id]
  simp [dimQ]

lemma splitProj (A B : Submodule ℚ E) :
    ∃ P : E →ₗ[ℚ] E, (∀ x, P x ∈ A) ∧ (∀ x ∈ A, P x = x) ∧
      ∀ x ∈ A ⊔ B, x - P x ∈ B := by
  obtain ⟨U,hU,hu⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (inf_le_right : A ⊓ B ≤ B)
  have uB : U ≤ B := hu ▸ (le_sup_right : U ≤ A ⊓ B ⊔ U)
  have hd : Disjoint U A := by
    rw [Submodule.disjoint_def] at *
    exact fun x hx ha => hU x ⟨ha, uB hx⟩ hx
  obtain ⟨C,uc,hc⟩ := hd.exists_isCompl
  let P := A.projection C hc.symm
  refine ⟨P, Submodule.projection_apply_mem hc.symm, fun x hx =>
    Submodule.projection_apply_of_mem_left hc.symm hx, ?_⟩
  have he : A ⊔ B = A ⊔ U := by
    calc A ⊔ B = A ⊔ (A ⊓ B ⊔ U) := congrArg (A ⊔ ·) hu.symm
         _ = _ := by rw [← sup_assoc, sup_inf_self]
  rw [he]
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, show P a = a from Submodule.projection_apply_of_mem_left hc.symm ha,
    show P b = 0 from Submodule.projection_apply_of_mem_right hc.symm (uc hb)]
  simpa using uB hb

structure Filtration (V : ℤ → Submodule ℚ E) (d : ℤ → ℤ) (D : E →ₗ[ℚ] E) : Prop where
  neg : ∀ n, n < 0 → d n = 0
  size : ∀ n, dimQ (V n) = d n - d (n-6)
  two : ∀ n, V (n-2) ≤ V n
  cap : ∀ n, V n ⊓ V (n-1) = layer V (n-3)
  deriv : ∀ n, ∀ x ∈ V n, D x - (n : ℚ) • x ∈ V (n+1)

namespace Filtration
variable {V : ℤ → Submodule ℚ E} {d : ℤ → ℤ} {D : E →ₗ[ℚ] E} (H : Filtration V d D)
include H

lemma size_layer (n : ℤ) : dimQ (layer V n) =
    d n + d (n-1) - d (n-3) - d (n-4) := by
  by_cases hn : n < 0
  · have hz (m : ℤ) (hm : m < 0) : V m = ⊥ := by
      have hh := H.size m
      rw [H.neg m hm, H.neg _ (by omega : m - 6 < 0)] at hh
      apply Submodule.finrank_eq_zero.mp
      unfold dimQ at hh
      omega
    rw [layer, hz n hn, hz (n-1) (by omega)]
    simp [ H.neg n hn, H.neg (n-1) (by omega),
      H.neg (n-3) (by omega), H.neg (n-4) (by omega), dimQ]
  have he : dimQ (layer V n) + dimQ (V n ⊓ V (n-1)) = dimQ (V n) + dimQ (V (n-1)) := by
    unfold dimQ layer
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (V n) (V (n-1))
  rw [H.cap, size_layer (n-3), H.size, H.size, show n-3-1 = n-4 by omega,
    show n-3-3 = n-6 by omega, show n-3-4 = n-1-6 by omega] at he
  omega
termination_by (n+1).toNat
decreasing_by omega

def total (d : ℤ → ℤ) (n : ℤ) := d (n-1) + 2*d (n-2) + 2*d (n-3) + d (n-4)

lemma trace_layer (n : ℤ) (P : E →ₗ[ℚ] E)
    (hp : ∀ x, P x ∈ layer V n) (hi : ∀ x ∈ layer V n, P x = x)
    (hx : ∀ x ∈ V (n+1), P x ∈ layer V (n-1)) :
    trace ℚ E (D.comp P) = (n : ℚ) * (dimQ (layer V n) : ℚ) - total d n := by
  by_cases hn : n < 0
  · have hz : dimQ (layer V n) = 0 := by
      rw [H.size_layer, H.neg n hn, H.neg _ (by omega : n-1 < 0),
        H.neg _ (by omega : n-3 < 0), H.neg _ (by omega : n-4 < 0)]
      norm_num
    have he : layer V n = ⊥ := Submodule.finrank_eq_zero.mp (by unfold dimQ at hz; omega)
    have hP : P = 0 := LinearMap.ext fun x => by simpa [he] using hp x
    simp [hP,hz,total,H.neg _ (by omega : n-1 < 0), H.neg _ (by omega : n-2 < 0),
      H.neg _ (by omega : n-3 < 0), H.neg _ (by omega : n-4 < 0)]
  have hw : layer V (n-1) ⊔ V n = layer V n := by
    unfold layer
    rw [show n-1-1 = n-2 by omega, sup_comm _ (V n), ← sup_assoc,
      sup_eq_left.mpr ((H.two n).trans le_sup_left)]
  obtain ⟨L,hl,hli,hls⟩ := splitProj (layer V (n-1)) (V n)
  rw [hw] at hls
  have hle : layer V (n-1) ≤ layer V n := hw ▸ (le_sup_left : layer V (n-1) ≤ layer V (n-1) ⊔ V n)
  let Q := L.comp P
  have hq (x) : Q x ∈ layer V (n-1) := hl _
  have hqi (x) (h : x ∈ layer V (n-1)) : Q x = x := by
    simp only [Q, comp_apply, hi x (hle h), hli x h]
  have hdiff (x) : (P-Q) x ∈ V n := hls _ (hp x)
  have hqx (x) (h : x ∈ V (n-1+1)) : Q x ∈ layer V (n-1-1) := by
    rw [sub_add_cancel] at h
    have hu : Q x ∈ V n := by
      have hh := hdiff x
      rw [LinearMap.sub_apply, hi x (show x ∈ layer V n from Submodule.mem_sup_left h)] at hh
      simpa using (V n).sub_mem h hh
    have hb : Q x ∈ V (n-1) ⊔ V (n-2) := by simpa [layer,sub_sub] using hq x
    obtain ⟨a,ha,b,hb',hab⟩ := Submodule.mem_sup.mp hb
    have ham : a ∈ V n := by simpa [← hab] using (V n).sub_mem hu (H.two n hb')
    have hac : a ∈ layer V (n-3) := (H.cap n) ▸ (show a ∈ V n ⊓ V (n-1) from ⟨ham,ha⟩)
    have has : layer V (n-3) ≤ layer V (n-2) := by
      unfold layer
      rw [show n-2-1=n-3 by omega, show n-3-1=n-2-2 by omega]
      exact sup_le le_sup_right ((H.two _).trans le_sup_left)
    rw [show n-1-1=n-2 by omega, ← hab]
    exact (layer V _).add_mem (has hac) (Submodule.mem_sup_left hb')
  have ih := trace_layer (n-1) Q hq hqi hqx
  let R := (D - (n : ℚ) • LinearMap.id).comp (P-Q)
  have hr : IsNilpotent R := by
    refine ⟨2, ?_⟩
    rw [sq]
    apply LinearMap.ext
    intro x
    have hR : R x ∈ V (n+1) := H.deriv n _ (hdiff x)
    have hz : (P-Q) (R x) = 0 := sub_eq_zero.mpr (hli _ (hx _ hR)).symm
    change (D - (n : ℚ) • LinearMap.id : E →ₗ[ℚ] E) ((P-Q) (R x)) = 0
    rw [hz, map_zero]
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hr).eq_zero
  simp only [R, sub_comp, smul_comp, id_comp, comp_sub, map_sub, map_smul, smul_eq_mul,
    traceProj P _ hp hi, traceProj Q _ hq hqi] at ht
  have ha : total d n = total d (n-1) + dimQ (layer V (n-1)) := by
    rw [H.size_layer]
    unfold total
    simp only [sub_sub, show (1:ℤ)+1=2 by decide, show (1:ℤ)+2=3 by decide,
      show (1:ℤ)+3=4 by decide]
    omega
  rw [ha]
  push_cast at *
  linear_combination ht + ih
termination_by (n+1).toNat
decreasing_by omega

end Filtration
end WeightReduction
end

/- 一级空间的维数为 count。各层的维数上界与迹恒等式共同确定每层维数。 -/
noncomputable section
namespace WeightReduction
open Module LinearMap Filtration

def count (n : ℤ) : ℤ := n / 6 + if n % 6 = 1 then 0 else 1
def bound (p n : ℤ) := count (n+(p-1)/2) + count (1+(n-1)*p)

lemma count_add (a b : ℤ) : count (a + b*6) = count a + b := by
  simp [count, Int.add_mul_ediv_right, Int.add_mul_emod_self_right, add_right_comm]

lemma sum_count (a : ℤ) : total count a = a := by
  unfold total count
  have h : a%6 = 0 ∨ a%6 = 1 ∨ a%6 = 2 ∨ a%6 = 3 ∨ a%6 = 4 ∨ a%6 = 5 := by omega
  rcases h with h|h|h|h|h|h <;> split_ifs <;> omega

lemma total_bound (p n : ℤ) (hp : p % 6 = 1 ∨ p % 6 = 5) :
    total (bound p) n = n*(p+1) - 3*(p-1) := by
  have h1 := sum_count (n+(p-1)/2)
  unfold total at h1 ⊢
  unfold bound
  have ha (i : ℤ) : n-i+(p-1)/2 = n+(p-1)/2-i := by ring
  rw [ha,ha,ha,ha]
  rcases hp with h|h
  · obtain ⟨b,hb⟩ : ∃ b, p = b*6 + 1 := ⟨p/6,by omega⟩
    have he (i : ℤ) : 1+(n-i-1)*p = (n-i)+(n-i-1)*b*6 := by rw [hb]; ring
    rw [he,he,he,he,count_add,count_add,count_add,count_add]
    have h2 := sum_count n
    unfold total at h2
    rw [show (p-1)/2=3*b by omega] at h1 ⊢
    rw [hb]
    linear_combination h1 + h2
  · obtain ⟨b,hb⟩ : ∃ b, p = b*6 - 1 := ⟨p/6+1,by omega⟩
    have he (i : ℤ) : 1+(n-i-1)*p = (7-n-(5-i))+(n-i-1)*b*6 := by rw [hb]; ring
    rw [he,he,he,he,count_add,count_add,count_add,count_add]
    have h2 := sum_count (7-n)
    unfold total at h2
    rw [show (p-1)/2=3*b-1 by omega] at h1 ⊢
    rw [hb]
    norm_num
    linear_combination h1 + h2

lemma bound_step (p n : ℤ) : bound p (n+6) = bound p n + (p+1) := by
  unfold bound
  rw [show n+6+(p-1)/2=n+(p-1)/2+1*6 by ring,
      show 1+(n+6-1)*p=1+(n-1)*p+p*6 by ring,count_add,count_add]
  ring

variable {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  {V : ℤ → Submodule ℚ E} {d : ℤ → ℤ} {D : E →ₗ[ℚ] E}

lemma Filtration.exact_dim (H : Filtration V d D) {p : ℤ} (hp : p%6=1 ∨ p%6=5)
    (hd : (finrank ℚ E : ℤ) = p+1)
    (htr : trace ℚ E D = 3*((p:ℚ)-1))
    (hu : ∀ n, 1 ≤ n → d n ≤ bound p n)
    (ht : ∃ N, layer V N = ⊤) (n : ℤ) (hn : 1 ≤ n) : d n = bound p n := by
  obtain ⟨N,hN⟩ := ht
  have hm : Monotone (layer V) := by
    apply monotone_int_of_le_succ
    intro i
    unfold layer
    rw [add_sub_cancel_right]
    exact sup_le le_sup_right (by rw [show i-1=i+1-2 by omega]; exact (H.two _).trans le_sup_left)
  have htop (i : ℤ) (hi : N ≤ i) : layer V i = ⊤ :=
    top_unique (hN ▸ hm hi : ⊤ ≤ layer V i)
  have hc (i : ℤ) (hi : N+3 ≤ i) (hi' : 4 ≤ i) : d i = bound p i := by
    have h := H.trace_layer (i+1) LinearMap.id (by simp [htop _ (by omega : N ≤ i+1)])
      (by simp) (by rw [show i+1-1=i by omega,htop i (by omega)]; simp)
    rw [htop _ (by omega), comp_id, htr, show dimQ (⊤ : Submodule ℚ E) = p+1 by
      simpa [dimQ] using hd] at h
    have ht' : 3*(p-1) = (i+1)*(p+1) - total d (i+1) := by exact_mod_cast h
    have hb := total_bound p (i+1) hp
    unfold total at ht' hb
    rw [add_sub_cancel_right] at ht' hb
    have := hu i (by omega)
    have h2 := hu (i+1-2) (by omega)
    have h3 := hu (i+1-3) (by omega)
    have h4 := hu (i+1-4) (by omega)
    omega
  have hstep (i : ℤ) (hi : 1 ≤ i) : bound p i - d i ≤ bound p (i+6) - d (i+6) := by
    have hs := H.size (i+6)
    rw [add_sub_cancel_right] at hs
    have hx : dimQ (V (i+6)) ≤ p+1 := by
      rw [← hd]
      unfold dimQ
      exact_mod_cast Submodule.finrank_le (V (i+6))
    rw [bound_step]
    omega
  have hmany (m : ℕ) : bound p n - d n ≤ bound p (n+6*m) - d (n+6*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show n+6*((m.succ : ℕ):ℤ) = n+6*m+6 by push_cast; ring]
      exact ih.trans (hstep _ (by omega))
  have hf := hmany (N.toNat + 4)
  rw [hc (n+6*↑(N.toNat + 4)) (by omega) (by omega)] at hf
  have := hu n hn
  omega

end WeightReduction
end

/- 两个尖点的初始系数映射及相邻两权的像的交。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
open Module LinearMap
variable {p : ℕ} [Fact p.Prime] {f g : FunH} {k l : ℤ} {h : ℕ}

def ratCoeff (h : ℕ) (f : FunH) (i : ℕ) : ℚ := ratMap ((qExpansion h f).coeff i)

lemma Good.rat (a : Good p h f) (i : ℕ) :
    (ratCoeff h f i : ℂ) = (qExpansion h f).coeff i := a.bs.cast i

lemma rat_add (a : Reg h f) (b : Reg h g) (i : ℕ) :
    ratCoeff h (f+g) i = ratCoeff h f i + ratCoeff h g i := by
  simp only [ratCoeff,UpperHalfPlane.qExpansion_add a.ana b.ana,map_add]

lemma rat_scale (c : ℚ) (a : Reg h f) (i : ℕ) :
    ratCoeff h (c • f) i = c • ratCoeff h f i := by
  rw [← Rat.cast_smul_eq_qsmul ℂ c f]
  unfold ratCoeff
  rw [UpperHalfPlane.qExpansion_smul a.ana,coeff_smul,Rat.cast_smul_eq_qsmul, map_smul]

abbrev Jets (p : ℕ) := Option (Fin p) → ℚ
def jet (p : ℕ) (k : ℤ) (f : FunH) : Jets p
  | none => ratCoeff 1 f 0
  | some i => ratCoeff p (f ∣[k] S) i

omit [Fact p.Prime] in
lemma jet_add (a : Form p k f) (b : Form p k g) :
    jet p k (f+g) = jet p k f + jet p k g := by
  funext j
  cases j with
  | none => exact rat_add a.inf.toReg b.inf.toReg 0
  | some i => simp only [jet,Pi.add_apply,add_slash,rat_add a.oth.toReg b.oth.toReg]

omit [Fact p.Prime] in
lemma jet_scale (a : Form p k f) (c : ℚ) :
    jet p k (c • f) = c • jet p k f := by
  funext j
  cases j with
  | none => exact rat_scale c a.inf.toReg 0
  | some i => simp only [jet,Pi.smul_apply,SL_smul_slash,rat_scale c a.oth.toReg]

lemma jet_sub (a : Form p k f) (b : Form p k g) :
    jet p k (f-g) = jet p k f - jet p k g := by
  have h : Form p k (-g) := by simpa using b.scale (-1)
  have he := jet_scale b (-1)
  simp only [neg_one_smul] at he
  rw [sub_eq_add_neg,jet_add a h,he,sub_eq_add_neg]

def jets (p : ℕ) [Fact p.Prime] (k : ℤ) : space p k →ₗ[ℚ] Jets p where
  toFun F := jet p k F.val
  map_add' F G := jet_add F.property G.property
  map_smul' c F := jet_scale F.property c

def V (p : ℕ) [Fact p.Prime] (n : ℤ) := LinearMap.range (jets p (2*n))

lemma memV {x : Jets p} {n : ℤ} : x ∈ V p n ↔ ∃ f, Form p (2*n) f ∧ jet p (2*n) f = x := by
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨_,F.property,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,hf⟩,rfl⟩

lemma jet_zero (a : Form p k f) : jet p k f = 0 ↔ cusp 1 f ∧ cusp p (f ∣[k] S) := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain rfl : i = 0 := by omega
      rw [← a.inf.rat 0,show ratCoeff 1 f 0 = 0 from congrFun h none,Rat.cast_zero]
    · intro i hi
      rw [← a.oth.rat i,show ratCoeff p (f ∣[k] S) i = 0 from congrFun h (some ⟨i,hi⟩),Rat.cast_zero]
  · rintro ⟨ha,hb⟩
    funext j
    cases j with
    | none => exact show ratMap _ = (0:ℚ) by rw [ha 0 one_pos,map_zero]
    | some i => exact show ratMap _ = (0:ℚ) by rw [hb i i.isLt,map_zero]

omit [Fact p.Prime] in
lemma mul_initial {X Y : PowerSeries ℂ} {i : ℕ}
    (h : ∀ j, 0 < j → j ≤ i → X.coeff j = 0) :
    (X*Y).coeff i = X.coeff 0 * Y.coeff i := by
  rw [coeff_mul]
  apply Finset.sum_eq_single_of_mem (0,i) (by simp)
  rintro ⟨u,v⟩ huv hn
  have he : u+v = i := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have hu : 0 < u := by simp only [ne_eq,Prod.mk.injEq] at hn; omega
  simp [h u hu (by omega)]

omit [Fact p.Prime] in
lemma q_wide_mul (a : Reg 1 f) (b : Reg h g) (i : ℕ) (hi : i < h) :
    (qExpansion h (f*g)).coeff i = (qExpansion 1 f).coeff 0 * (qExpansion h g).coeff i := by
  have hh : h ≠ 0 := by omega
  rw [UpperHalfPlane.qExpansion_mul (a.wide hh).ana b.ana,a.expand hh,mul_initial,
    coeff_expand, if_pos (dvd_zero _),Nat.zero_div]
  intro j hj hji
  rw [coeff_expand,if_neg (Nat.not_dvd_of_pos_of_lt hj (by omega))]

omit [Fact p.Prime] in
lemma jet_mulSL (a : Form p k f) (G : ModularForm 𝒮ℒ l)
    (hG : (qExpansion 1 G).coeff 0 = 1) :
    jet p (l+k) (⇑G * f) = jet p k f := by
  funext j
  cases j with
  | none => simp only [jet, ratCoeff, q_wide_mul (Reg.sl G) a.inf.toReg 0 one_pos,hG,one_mul]
  | some i =>
    simp only [jet, ratCoeff,mul_slash_SL2,slashSL,q_wide_mul (Reg.sl G) a.oth.toReg i i.isLt,hG,one_mul]

omit [Fact p.Prime] in
lemma jet_delta (a : Form p k f) : jet p (12+k) (discriminant * f) = 0 := by
  have h0 : (qExpansion 1 discriminant).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  funext j
  cases j with
  | none =>
    simp only [jet, ratCoeff, q_wide_mul (delta_reg one_ne_zero) a.inf.toReg 0 one_pos,h0,
      zero_mul,map_zero,Pi.zero_apply]
  | some i =>
    simp only [jet,ratCoeff,mul_slash_SL2,slashD,q_wide_mul (delta_reg one_ne_zero) a.oth.toReg i i.isLt,
      h0,zero_mul,map_zero,Pi.zero_apply]

lemma shiftV {n m : ℤ} (G : ModularForm 𝒮ℒ k) (a : IsIntegralAt p G)
    (u : (qExpansion 1 G).coeff 0 = 1) (e : k + 2*m = 2*n) : V p m ≤ V p n := by
  intro x hx
  obtain ⟨f,b,rfl⟩ := memV.mp hx
  apply memV.mpr
  rw [← e]
  exact ⟨_, (Form.sl G a).mul b, jet_mulSL b G u⟩

lemma V_two (p : ℕ) [Fact p.Prime] (n : ℤ) : V p (n-2) ≤ V p n :=
  shiftV E₄ (E4_integral p) (E_qExpansion_coeff_zero _ ⟨2,rfl⟩) (by ring)
lemma V_three (p : ℕ) [Fact p.Prime] (n : ℤ) : V p (n-3) ≤ V p n :=
  shiftV E₆ E6_integral (E_qExpansion_coeff_zero _ ⟨3,rfl⟩) (by ring)

lemma divide_equal (a : Form p k f) (b : Form p k g) (e : jet p k f = jet p k g) :
    Form p (k-12) ((f-g)/discriminant) := by
  have h := (jet_zero (a.sub b)).mp (by rw [jet_sub a b,e,sub_self])
  exact (a.sub b).divDelta h.1 h.2

lemma V_cap (p : ℕ) [Fact p.Prime] (n : ℤ) :
    V p n ⊓ V p (n-1) = layer (V p) (n-3) := by
  apply le_antisymm
  · rintro x ⟨ha,hb⟩
    obtain ⟨f,a,rfl⟩ := memV.mp ha
    obtain ⟨g,b,e⟩ := memV.mp hb
    have h4 := Form.sl E₄ (E4_integral p)
    have h6 := Form.sl E₆ (E6_integral (p:=p))
    have u4 := E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩
    have u6 := E_qExpansion_coeff_zero (by decide : 3 ≤ 6) ⟨3,rfl⟩
    let y := (⇑E₄*f-⇑E₆*g)/discriminant
    let z := (⇑E₄*(⇑E₄*g)-⇑E₆*f)/discriminant
    have by' := h6.mul b
    have ey := jet_mulSL b E₆ u6
    rw [show 6 + 2*(n-1) = 4 + 2*n by ring] at by' ey
    have hy : Form p (2*(n-3-1)) y := by
      rw [show 2*(n-3-1) = 4+2*n-12 by ring]
      exact divide_equal (h4.mul a) by' ((jet_mulSL a E₄ u4).trans (ey.trans e).symm)
    have bz := h4.mul (h4.mul b)
    have ez := (jet_mulSL (h4.mul b) E₄ u4).trans (jet_mulSL b E₄ u4)
    rw [show 4+(4+2*(n-1)) = 6+2*n by ring] at bz ez
    have hz : Form p (2*(n-3)) z := by
      rw [show 2*(n-3) = 6+2*n-12 by ring]
      exact divide_equal bz (h6.mul a) ((ez.trans e).trans (jet_mulSL a E₆ u6).symm)
    let c := (1/1728:ℚ)
    have ae : f = c • (⇑E₆*z + ⇑E₄*(⇑E₄*y)) := by
      funext t
      rw [← Rat.cast_smul_eq_qsmul ℂ]
      simp only [y,z,c,Pi.smul_apply,Pi.div_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,
        smul_eq_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      have hD := discriminant_ne_zero t
      have hd := discriminant_eq_E₄_cube_sub_E₆_sq t
      field_simp
      linear_combination 1728 * f t * hd
    have hz' := h6.mul hz
    have ez' := jet_mulSL hz E₆ u6
    have hy' := h4.mul (h4.mul hy)
    have ey' := (jet_mulSL (h4.mul hy) E₄ u4).trans (jet_mulSL hy E₄ u4)
    rw [show 6+2*(n-3)=2*n by ring] at hz' ez'
    rw [show 4+(4+2*(n-3-1))=2*n by ring] at hy' ey'
    rw [ae,jet_scale (hz'.add hy'),jet_add hz' hy',ez',ey']
    exact (layer (V p) _).smul_mem _ (Submodule.add_mem_sup (memV.mpr ⟨z,hz,rfl⟩) (memV.mpr ⟨y,hy,rfl⟩))
  · unfold layer
    apply sup_le
    · exact le_inf (V_three p n) (by rw [show n-3=n-1-2 by omega];exact V_two p _)
    · exact le_inf (by rw [show n-3-1=n-2-2 by omega];exact (V_two p _).trans (V_two p _))
        (by rw [show n-3-1=n-1-3 by omega];exact V_three p _)
end WeightReduction
end

/- 六倍 Serre 导数在初始系数上的作用为 diagD 减去 n 倍恒等映射。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
open Derivative Module LinearMap
variable {p h : ℕ} [Fact p.Prime] {f : FunH}

lemma eTwo_exp : Expands 1 E2 (PowerSeries.mk fun i => if i = 0 then 1 else -24*(σ 1 i : ℂ)) := by
  intro z
  simpa [qp,Periodic.qParam,smul_eq_mul] using hasSum_qExpansion_E2 z

lemma eTwo_reg : Reg 1 E2 := eTwo_exp.reg (by norm_num) E2_mdifferentiable

lemma eTwo_q : qExpansion 1 E2 = PowerSeries.mk (fun i => if i = 0 then 1 else -24*(σ 1 i : ℂ)) := by
  simpa using eTwo_exp.eq (by norm_num) E2_mdifferentiable

lemma eTwo_good (p : ℕ) [Fact p.Prime] (hh : h ≠ 0) : Good p h E2 := by
  refine ⟨eTwo_reg.wide hh,?_⟩
  rw [eTwo_reg.expand hh,eTwo_q]
  apply IS.bs
  apply IS.expand
  intro i
  rw [coeff_mk]
  split
  · exact Integral.one
  · exact Integral.mul (by simpa using Integral.int (p:=p) (-24)) (Integral.nat _)

lemma Good.deriv (a : Good p h f) : Good p h (normalizedDerivOfComplex f) := by
  refine ⟨a.derived,?_⟩
  obtain ⟨m,hm⟩ := a.bs.smul ((h:ℚ)⁻¹)
  refine ⟨m,fun i => ?_⟩
  have e := (Integral.nat i (p:=p)).mul (hm i)
  rw [coeff_smul, a.qderived,smul_eq_mul]
  rw [coeff_smul,smul_eq_mul,coeff_smul,smul_eq_mul] at e
  push_cast at e
  convert e using 1
  ring

def sd (n : ℤ) (f : FunH) := (6:ℂ) • serreDerivative ((2*n:ℤ):ℂ) f

lemma sd_eq (n : ℤ) (f : FunH) : sd n f =
    (6:ℂ) • normalizedDerivOfComplex f - (n:ℂ) • (E2*f) := by
  funext z
  simp only [sd,serreDerivative_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  push_cast
  ring

lemma sd_slash (n : ℤ) (a : MDiff f) (A : SL(2, ℤ)) :
    sd n f ∣[2*(n+1)] A = sd n (f ∣[2*n] A) := by
  rw [show 2*(n+1)=2*n+2 by ring,sd,SL_smul_slash,serreDerivative_slash_equivariant a]
  rfl

lemma Good.sd (n : ℤ) (a : Good p h f) : Good p h (WeightReduction.sd n f) := by
  rw [sd_eq]
  simpa using (a.deriv.scale 6).sub (((eTwo_good p a.hh).mul a).scale n)

lemma rat_sd (n : ℤ) (a : Good p h f) (i : ℕ) (hi : i < h) :
    ratCoeff h (sd n f) i = (6*(i:ℚ)/h) * ratCoeff h f i - n * ratCoeff h f i := by
  apply Rat.cast_injective (α:=ℂ)
  push_cast
  rw [(a.sd n).rat,a.rat,sd_eq, UpperHalfPlane.qExpansion_sub (a.derived.scale _).ana
    (((eTwo_reg.wide a.hh).mul a.toReg).scale _).ana, map_sub,
    UpperHalfPlane.qExpansion_smul a.derived.ana,coeff_smul,a.qderived,
    UpperHalfPlane.qExpansion_smul ((eTwo_reg.wide a.hh).mul a.toReg).ana,
    coeff_smul,q_wide_mul eTwo_reg a.toReg i hi,eTwo_q,coeff_mk]
  simp only [if_true,one_mul,smul_eq_mul]
  ring

def eigen (p : ℕ) : Option (Fin p) → ℚ
  | none => 0
  | some i => 6*(i.val:ℚ)/p
def diagD (p : ℕ) : Jets p →ₗ[ℚ] Jets p where
  toFun x i := eigen p i * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' a x := by ext; simp [mul_left_comm]

lemma v_deriv (p : ℕ) [Fact p.Prime] (n : ℤ) (x : Jets p) (hx : x ∈ V p n) :
    diagD p x - (n:ℚ) • x ∈ V p (n+1) := by
  obtain ⟨f,a,rfl⟩ := memV.mp hx
  refine memV.mpr ⟨sd n f,⟨fun A h => by rw [sd_slash n a.inf.holo,a.inv _ h],
    a.inf.sd n,by rw [sd_slash n a.inf.holo]; exact a.oth.sd n⟩,?_⟩
  funext j
  cases j with
  | none => simpa [diagD,eigen,jet] using rat_sd n a.inf 0 one_pos
  | some i =>
    simp only [jet,sd_slash n a.inf.holo,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact rat_sd n a.oth i i.isLt

lemma traceD (p : ℕ) [Fact p.Prime] : trace ℚ (Jets p) (diagD p) = 3*((p:ℚ)-1) := by
  classical
  rw [trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Option (Fin p))), Matrix.trace]
  have h (i : Option (Fin p)) : (LinearMap.toMatrix (Pi.basisFun ℚ (Option (Fin p)))
      (Pi.basisFun ℚ (Option (Fin p))) (diagD p)) i i = eigen p i := by
    simp [diagD]
  simp only [Matrix.diag_apply,h,Fintype.sum_option,eigen,zero_add,← Finset.sum_div,← Finset.mul_sum]
  have e : (∑ i : Fin p,(i.val:ℚ))*2 = (p:ℚ)*(p-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℚ))]
    have hs := congrArg (Nat.cast : ℕ → ℚ) (Finset.sum_range_id_mul_two p)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_sub (Fact.out : p.Prime).one_lt.le,
      Nat.cast_one,Nat.cast_ofNat] at hs
    exact hs
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [div_eq_iff hp]
  linear_combination 3 * e
end WeightReduction
end

/- 乘以 Δ 把低一层的空间同构到初始系数映射的核。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
open Module LinearMap
variable {p : ℕ} [Fact p.Prime] {k : ℤ}

lemma deltaF (p : ℕ) [Fact p.Prime] : Form p 12 discriminant :=
  Form.sl (CuspForm.discriminant : ModularForm 𝒮ℒ 12) delta_all

def timesD (p : ℕ) [Fact p.Prime] (k : ℤ) : space p (k-12) →ₗ[ℚ] ker (jets p k) where
  toFun x := ⟨⟨discriminant * x.val,by
    have he := (deltaF p).mul (show Form p (k-12) x.val from x.property)
    rwa [show 12+(k-12)=k by omega] at he⟩,by
      change jet p k (discriminant * x.val) = 0
      have he := jet_delta (show Form p (k-12) x.val from x.property)
      rwa [show 12+(k-12)=k by omega] at he⟩
  map_add' x y := Subtype.ext (Subtype.ext (mul_add discriminant x.val y.val))
  map_smul' c x := Subtype.ext (Subtype.ext (mul_smul_comm c discriminant x.val))

lemma timesD_bij (p : ℕ) [Fact p.Prime] (k : ℤ) : Function.Bijective (timesD p k) := by
  constructor
  · intro x y e
    apply Subtype.ext
    funext z
    apply mul_left_cancel₀ (discriminant_ne_zero z)
    exact congrArg (fun t : ker (jets p k) => t.val.val z) e
  · rintro ⟨⟨f,hf⟩,he⟩
    have a : Form p k f := hf
    obtain ⟨h1,h2⟩ := (jet_zero a).mp he
    exact ⟨⟨_,a.divDelta h1 h2⟩,Subtype.ext (Subtype.ext (funext fun z =>
      mul_div_cancel₀ (f z) (discriminant_ne_zero z)))⟩

lemma bot_space (p : ℕ) [Fact p.Prime] (hk : k < 0) : space p k = ⊥ := by
  have : (level p).IsArithmetic := by unfold level; infer_instance
  apply bot_unique
  intro f hf
  obtain ⟨F,rfl⟩ := (show Form p k f from hf).mf
  rw [ModularForm.isZero_of_neg_weight hk F,FunLike.coe_zero]
  exact Submodule.zero_mem _

lemma finite_space (p : ℕ) [Fact p.Prime] (k : ℤ) : FiniteDimensional ℚ (space p k) := by
  by_cases hk : k < 0
  · rw [bot_space p hk]; infer_instance
  have := finite_space p (k-12)
  have : FiniteDimensional ℚ (ker (jets p k)) :=
    Module.Finite.of_surjective _ (timesD_bij p k).surjective
  have : FiniteDimensional ℚ ((space p k) ⧸ ker (jets p k)) :=
    Module.Finite.of_injective _ (jets p k).quotKerEquivRange.injective
  exact Module.Finite.of_submodule_quotient (ker (jets p k))
termination_by (k+1).toNat
decreasing_by omega

def d (p : ℕ) [Fact p.Prime] (n : ℤ) : ℤ := finrank ℚ (space p (2*n))

lemma filtration (p : ℕ) [Fact p.Prime] : Filtration (V p) (d p) (diagD p) := by
  refine ⟨fun n hn => ?_,fun n => ?_,V_two p,V_cap p,v_deriv p⟩
  · unfold d
    rw [bot_space p (by omega : 2*n < 0)]
    simp
  · have := finite_space p (2*n)
    have ha := (jets p (2*n)).finrank_range_add_finrank_ker
    have he := (LinearEquiv.ofBijective _ (timesD_bij p (2*n))).finrank_eq
    unfold dimQ V d
    rw [show 2*(n-6)=2*n-12 by ring]
    omega

lemma jetDim (p : ℕ) : (finrank ℚ (Jets p):ℤ) = p+1 := by simp [Jets]

lemma v_mono (p : ℕ) [Fact p.Prime] : Monotone (layer (V p)) := by
  apply monotone_int_of_le_succ
  intro i
  unfold layer
  rw [add_sub_cancel_right]
  exact sup_le le_sup_right (by rw [show i-1=i+1-2 by omega]; exact (V_two p _).trans le_sup_left)
end WeightReduction
end

/- Δ(pz) 的幂给出逐项消元所需的主元，从而高权的初始系数可以任意指定。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
open Module LinearMap
variable {p : ℕ} [Fact p.Prime] {k : ℤ}

abbrev big (p : ℕ) [Fact p.Prime] := layer (V p) (6*(p:ℤ))

lemma memBig {n : ℤ} {f : FunH} (a : Form p k f) (hk : k=2*n) (hn : n ≤ 6*(p:ℤ)) :
    jet p k f ∈ big p := by
  subst k
  exact v_mono p hn (Submodule.mem_sup_left (memV.mpr ⟨f,a,rfl⟩))

lemma old_q (p : ℕ) [Fact p.Prime] (F : ModularForm 𝒮ℒ k) (hi : IsIntegralAt p F) :
    qExpansion 1 (up p F) = expand p (Fact.out : p.Prime).ne_zero (qExpansion 1 F) ∧
    qExpansion p (up p F ∣[k] S) = (p:ℂ)^(-k) • qExpansion 1 F := by
  have h := Form.sl F hi
  have e : flipF p k F = up p F := by rw [flipF,slashSL]
  have ha := h.qflip
  rw [e,slashSL,(Reg.sl F).expand (Fact.out : p.Prime).ne_zero] at ha
  have hb := h.qflipS
  rw [e] at hb
  exact ⟨ha,hb⟩

lemma pivots (m : Fin p) (hm : 0 < m.val) :
    ∃ x ∈ big p, x none = 0 ∧ x (some m) ≠ 0 ∧ ∀ i : Fin p, i < m → x (some i) = 0 := by
  let G : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  have a := old p G delta_all
  let F := up p G ^ m.val
  have b : Form p (m.val*12) F := a.pow m
  refine ⟨_,memBig (n:=m.val*6) b (by ring) (by omega),?_⟩
  obtain ⟨ha,hb⟩ := old_q p G delta_all
  have h0 : (qExpansion 1 G).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hs : F ∣[(↑m.val:ℤ)*12] S = (up p G ∣[(12:ℤ)] S)^m.val := by
    funext z
    simp only [F, SL_slash_apply,Pi.pow_apply, mul_pow]
    rw [neg_mul_eq_mul_neg, mul_comm (↑m.val:ℤ), zpow_mul, zpow_natCast]
  have ho : (qExpansion p (up p G ∣[(12:ℤ)] S)).order = 1 := by
    rw [hb, ← Nat.cast_one (R:=ℕ∞), PowerSeries.order_eq_nat]
    constructor
    · rw [coeff_smul,smul_eq_mul,show (qExpansion 1 G).coeff 1 = 1 from discriminant_qExpansion_coeff_one,mul_one]
      exact zpow_ne_zero _ (p_ne p)
    · intro i hi
      obtain rfl : i = 0 := by omega
      rw [coeff_smul,h0,smul_zero]
  have hor : (qExpansion p (F ∣[(↑m.val:ℤ)*12] S)).order = m.val := by
    rw [hs,a.oth.qpow,PowerSeries.order_pow,ho,nsmul_eq_mul,mul_one]
  obtain ⟨h1,h2⟩ := PowerSeries.order_eq_nat.mp hor
  refine ⟨?_,fun he => h1 ?_,fun i hi => ?_⟩
  · change ratMap _ = 0
    rw [Nat.cast_one, show qExpansion 1 F = qExpansion 1 (up p G) ^ m.val by
      simpa [F] using a.inf.qpow m.val, ha,coeff_zero_eq_constantCoeff,map_pow,
      ←coeff_zero_eq_constantCoeff,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,h0,zero_pow hm.ne',map_zero]
  · rw [← b.oth.rat,show ratCoeff p (F ∣[(↑m.val:ℤ)*12] S) m = 0 from he,Rat.cast_zero]
  · change ratMap _ = 0
    rw [h2 _ hi,map_zero]

lemma zero_pair (p : ℕ) [Fact p.Prime] :
    ∃ u ∈ big p, ∃ v ∈ big p, u none = 1 ∧ v none = 1 ∧
      u (some 0) = 1 ∧ v (some 0) ≠ 1 := by
  have a := Form.one (p:=p)
  have b := old p E₄ (E4_integral p)
  have hp := (Fact.out : p.Prime).one_lt
  refine ⟨_,memBig (n:=0) a (by ring) (by omega),_,memBig (n:=2) b (by ring) (by omega),?_⟩
  have h0 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2,rfl⟩
  obtain ⟨hu,hv⟩ := old_q p E₄ (E4_integral p)
  have hrat : ratMap 1 = 1 := by simpa using ratMap_cast 1
  refine ⟨?_,?_,?_,?_⟩
  · simp [jet,ratCoeff,UpperHalfPlane.qExpansion_one,hrat]
  · change ratMap _ = 1
    rw [Nat.cast_one,hu,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,h0,hrat]
  · simp [jet,ratCoeff,is_invariant_one,UpperHalfPlane.qExpansion_one,hrat]
  · intro e
    have he := b.oth.rat 0
    rw [show ratCoeff p (up p E₄ ∣[(4:ℤ)] S) 0 = 1 from e,hv,coeff_smul,h0,smul_eq_mul,mul_one,
      Rat.cast_one, zpow_neg,eq_comm,inv_eq_one, zpow_ofNat] at he
    have hlt : (1:ℕ) < p^4 := one_lt_pow₀ hp (by decide)
    exact hlt.ne (by exact_mod_cast he.symm)

lemma fill (x : Jets p) (h : x none = 0) (m : ℕ) (hm : 0 < m)
    (hx : ∀ i : Fin p, i.val < m → x (some i) = 0) : x ∈ big p := by
  by_cases he : m < p
  · let i : Fin p := ⟨m,he⟩
    obtain ⟨u,hu,h0,h1,h2⟩ := pivots i hm
    let c := x (some i) / u (some i)
    have hmem : x - c • u ∈ big p := by
      apply fill _ (by simp [h,h0]) (m+1) (by omega)
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [c,div_mul_cancel₀ _ h1]
      have hlt : j.val < m := by
        have : j.val ≠ m := fun e => hji (Fin.ext e)
        omega
      simp [hx j hlt,h2 j hlt]
    simpa using (big p).add_mem hmem ((big p).smul_mem c hu)
  · have h0 : x = 0 := by
      funext j
      cases j with
      | none => exact h
      | some i => exact hx i (by omega)
    rw [h0]
    exact (big p).zero_mem
termination_by p-m
decreasing_by omega

lemma full (p : ℕ) [Fact p.Prime] : big p = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨u,hu,v,hv,h1,h2,h3,h4⟩ := zero_pair p
  let c := (x (some 0) - x none) / (v (some 0) - 1)
  let y := x none • u + c • (v-u)
  have hy : y ∈ big p := (big p).add_mem ((big p).smul_mem _ hu)
    ((big p).smul_mem _ ((big p).sub_mem hv hu))
  have hmem : x-y ∈ big p := by
    apply fill _ (by simp [y,h1,h2]) 1 one_pos
    intro i hi
    obtain rfl : i = 0 := Fin.ext (by simpa using hi)
    simp [y,c,h3,div_mul_cancel₀ _ (sub_ne_zero.mpr h4)]
  simpa using (big p).add_mem hmem hy
end WeightReduction
end

/- 一级模形式由最初 count 个系数确定。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
open Module LinearMap

variable {p : ℕ} [Fact p.Prime] {n : ℤ} {f g : FunH}

lemma count_pos (h : 0 ≤ n) (h' : n ≠ 1) : 0 < count n := by
  unfold count
  split <;> omega

lemma count_ge (h : 0 ≤ n) : 0 ≤ count n := by
  unfold count
  split <;> omega

lemma count_shift (n : ℤ) : count (n-6) = count n - 1 := by
  unfold count
  rw [show (n-6)%6=n%6 by omega]
  omega

lemma miller {n : ℤ} (F : ModularForm 𝒮ℒ (2*n))
    (e : ∀ i : ℕ, (i:ℤ) < count n → (qExpansion 1 F).coeff i = 0) : F = 0 := by
  by_cases hn : n < 0
  · exact ModularForm.isZero_of_neg_weight (by omega) F
  by_cases h : n = 1
  · subst n
    exact rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero F
  have hc := e 0 (by simpa using count_pos (by omega) h)
  let w := CuspForm.discriminantEquiv (toCuspForm F hc)
  have eq : qExpansion 1 F = qExpansion 1 discriminant * qExpansion 1 w :=
    qExpansion_eq_qExpansion_discriminant_mul F hc
  have he : ∀ i : ℕ, (i:ℤ) < count (n-6) → (qExpansion 1 w).coeff i = 0 := by
    intro i hi
    have hq : (count n).toNat ≤ (qExpansion 1 F).order :=
      PowerSeries.nat_le_order _ _ fun j hj => e j (by omega)
    rw [count_shift] at hi
    have hh : (↑(i+1 : ℕ) : ℕ∞) < (qExpansion 1 F).order :=
      lt_of_lt_of_le (by exact_mod_cast (show i+1 < (count n).toNat by omega)) hq
    rw [eq,PowerSeries.order_mul,discriminant_qExpansion_order,add_comm 1,Nat.cast_add,Nat.cast_one] at hh
    exact coeff_of_lt_order _ (lt_of_not_ge fun hle => (not_lt_of_ge (add_le_add_left hle 1)) hh)
  have hw : w = 0 := by
    have ew : 2*n-12=2*(n-6) := by ring
    have hz := miller (n:=n-6) (ModularForm.mcast ew w) (by simpa only [ModularForm.qExpansion_mcast] using he)
    apply DFunLike.ext
    intro z
    exact DFunLike.congr_fun hz z
  apply (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL F).mp
  rw [eq,hw,FunLike.coe_zero,qExpansion_zero,mul_zero]
termination_by (n+1).toNat
decreasing_by omega

lemma agree {k : ℤ} (e : k=2*n) (a : ∃ F : ModularForm 𝒮ℒ k, ⇑F = f)
    (b : ∃ G : ModularForm 𝒮ℒ k, ⇑G = g)
    (h : ∀ i : ℕ, (i:ℤ) < count n → (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) :
    f = g := by
  subst k
  obtain ⟨F,rfl⟩ := a
  obtain ⟨G,rfl⟩ := b
  have hfg : F-G = 0 := by
    apply miller
    intro i hi
    rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,map_sub,h i hi,sub_self]
  rw [sub_eq_zero.mp hfg]

lemma zeroSL (k : ℤ) : ∃ F : ModularForm 𝒮ℒ k, ⇑F = 0 := ⟨0,rfl⟩

lemma tr_zero {k : ℤ} (a : Form p k f) (hk : k=2*n)
    (hz : ∀ i : Fin (count n).toNat, ratCoeff 1 (trF p k f) i = 0) :
    trF p k f = 0 := by
  apply agree hk a.traceMF (zeroSL k)
  intro i hi
  have h := a.goodTr.rat i
  rw [show ratCoeff 1 (trF p k f) i = 0 from hz ⟨i,by omega⟩,Nat.cast_one,Rat.cast_zero] at h
  rw [qExpansion_zero,map_zero,← h]

lemma tr_eq {k : ℤ} (a : Form p k f) (hk : k=2*n)
    (G : ModularForm 𝒮ℒ k) (gI : IsIntegralAt p G)
    (hz : ∀ i : Fin (count n).toNat, ratCoeff 1 (trF p k f) i = ratCoeff 1 G i) :
    trF p k f = G := by
  apply agree hk a.traceMF ⟨G,rfl⟩
  intro i hi
  have h := a.goodTr.rat i
  rw [show ratCoeff 1 (trF p k f) i = ratCoeff 1 G i from hz ⟨i,by omega⟩,
    (Form.sl G gI).inf.rat,Nat.cast_one] at h
  exact h.symm
end WeightReduction
end

/- 由 von Staudt–Clausen 定理得到辅助形式在两个尖点所需的同余。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {r : ZMod p} {x : ℂ} {X Y : PowerSeries ℂ}

lemma inv_integral (h : ReducesTo p x r) (hr : r ≠ 0) : Integral p x⁻¹ := by
  obtain ⟨a,b,hb,e,h⟩ := h
  have ha : (a : ZMod p) ≠ 0 := h ▸ mul_ne_zero hr hb
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    have e' : a = 0 := by exact_mod_cast e.symm
    simp [e'] at ha
  exact ⟨r⁻¹,b,a,ha,by rw [←e,inv_mul_cancel_left₀ hx],by rw [←h,inv_mul_cancel_left₀ hr]⟩

lemma bern_inv (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    Integral p ((p:ℂ)*(bernoulli (p-1):ℂ))⁻¹ := by
  have pr := (Fact.out : p.Prime)
  obtain ⟨k,hk⟩ := pr.odd_of_ne_two (by omega)
  have e : 2*k=p-1 := by omega
  let s := (Finset.range (p-1+2)).filter fun q => q.Prime ∧ q-1 ∣ p-1
  have h := Bernoulli.vonStaudt_clausen k
  rw [e] at h
  obtain ⟨a,ha⟩ := h
  have h0 : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pr,dvd_refl _⟩
  rw [← Finset.add_sum_erase s _ h0] at ha
  have hc : (a:ℂ) = (bernoulli (p-1):ℂ) + (1/(p:ℂ) + ∑ q ∈ s.erase p, 1/(q:ℂ)) := by
    simpa only [Rat.cast_intCast,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℂ) ha
  have hi : Integral p (∑ q ∈ s.erase p, 1/(q:ℂ)) := by
    apply Integral.sum
    intro q hq
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    have hq' := (Finset.mem_filter.mp hq).2.1
    rw [one_div]
    apply inv_integral (r := (q:ZMod p)) (by simpa using reduces_int p q)
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq pr hq').mp hd).symm
  apply inv_integral (r := -1) _ (neg_ne_zero.mpr one_ne_zero)
  have hr := red_add (red_zero ((Integral.int a).sub hi)) (reduces_int p (-1))
  rw [hc] at hr
  convert hr using 1
  · push_cast
    field_simp [p_ne p]
    ring
  · simp

lemma red_one : ReducesTo p 1 1 := by simpa using reduces_int p 1
lemma red_z : ReducesTo p 0 0 := by simpa using reduces_int p 0

lemma eisen_one (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Match p (qExpansion 1 (E (by omega : 3 ≤ p-1))) 1 := by
  have hp2 := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hev : Even (p-1) := by obtain ⟨k,hk⟩ := hp2; exact ⟨k,by omega⟩
  intro i
  rw [E_qExpansion_coeff _ hev,coeff_one]
  by_cases hi : i=0
  · simp only [if_pos hi]
    exact ⟨1,red_one,red_one⟩
  simp only [if_neg hi]
  refine ⟨0,?_,red_z⟩
  have h := red_zero (((Integral.int (p:=p) (-2)).mul (Integral.nat (p-1))).mul
    ((bern_inv p (by omega)).mul (Integral.nat (σ (p-1-1) i))))
  convert h using 1
  push_cast
  rw [mul_inv]
  have := p_ne p
  field_simp

instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma four_three : Match 3 (qExpansion 1 E₄) 1 := by
  intro i
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩,coeff_one]
  by_cases hi : i=0
  · simp only [if_pos hi]; exact ⟨1,red_one,red_one⟩
  simp only [if_neg hi]
  refine ⟨0,?_,red_z⟩
  convert red_zero (p:=3) ((Integral.nat (p:=3) 80).mul (Integral.nat (p:=3) (σ 3 i))) using 1
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
  ring

omit [Fact p.Prime] in
lemma Match.symm (a : Match p X Y) : Match p Y X := by
  intro i
  obtain ⟨r,h,g⟩ := a i
  exact ⟨r,g,h⟩
lemma Match.trans {Z : PowerSeries ℂ} (a : Match p X Y) (b : Match p Y Z) : Match p X Z := by
  intro i
  obtain ⟨r,h,g⟩ := a i
  obtain ⟨s,u,v⟩ := b i
  exact ⟨r,h, (reduces_unique g u).symm ▸ v⟩
lemma Match.pow (a : Match p X Y) (m : ℕ) : Match p (X^m) (Y^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero];exact IS.one.matchSelf
  | succ i ih => rw [pow_succ,pow_succ];exact ih.mul a

lemma Match.expand (a : Match p X Y) (hp : p ≠ 0) :
    Match p (PowerSeries.expand p hp X) (PowerSeries.expand p hp Y) := by
  intro i
  rw [coeff_expand,coeff_expand]
  split
  · exact a _
  · exact ⟨0,red_z,red_z⟩

lemma Match.diff (a : Match p X Y) : ∃ Z, IS p Z ∧ X-Y=(p:ℂ) • Z := by
  refine ⟨(p:ℂ)⁻¹ • (X-Y),?_, (smul_inv_smul₀ (p_ne p) _).symm⟩
  intro i
  obtain ⟨r,hx,hy⟩ := a i
  rw [coeff_smul,map_sub,smul_eq_mul,←div_eq_inv_mul]
  exact div_p hx hy

lemma Match.add_p (a : Match p X Y) {Z : PowerSeries ℂ} (h : IS p Z) :
    Match p (X + (p:ℂ) • Z) Y := by
  intro i
  obtain ⟨r,hx,hy⟩ := a i
  rw [map_add,coeff_smul]
  exact ⟨r,by simpa using red_add hx (red_zero (h i)),hy⟩

structure Raise (p : ℕ) (j : ℤ) (H : FunH) : Prop where
  form : Form p (2*j) H
  inf : Match p (qExpansion 1 H) 1
  oth : ∃ Y, IS p Y ∧ qExpansion p (H ∣[2*j] S) = (p:ℂ) • Y

lemma mkRaise {m : ℕ} {j : ℤ} (hm : 0 < m) (e : (m:ℤ) = 2*j)
    (F : ModularForm 𝒮ℒ m) (h : Match p (qExpansion 1 F) 1) :
    ∃ H, Raise p j H := by
  have a : IsIntegralAt p F := h.left
  have b := old p F a
  have c := Form.sl F a
  let H := ⇑F - (p:ℂ)^m • up p F
  obtain ⟨h1,h2⟩ := old_q p F a
  have ha : Form p m H := by simpa [H] using c.sub (b.scale ((p:ℚ)^m))
  refine ⟨H, e ▸ ha, ?_, ?_⟩
  · unfold H
    rw [UpperHalfPlane.qExpansion_sub (by simpa using c.inf.ana)
      (by simpa using (b.inf.toReg.scale ((p:ℂ)^m)).ana),
      UpperHalfPlane.qExpansion_smul (by simpa using b.inf.ana),h1]
    have hp := (Fact.out : p.Prime).ne_zero
    have hb := (h.left.expand hp)
    have hd := h.add_p (IS.scale (((Integral.int (p:=p) (-1)).mul
      ((Integral.nat p).pow (m-1)))) hb)
    rw [← mul_smul,show (p:ℂ) * (((-1:ℤ):ℂ) * (p:ℂ)^(m-1)) = -((p:ℂ)^m) by
      push_cast; rw [← mul_assoc, mul_neg_one,neg_mul, ←pow_succ',Nat.sub_add_cancel hm],
      ] at hd
    convert hd using 1
    ext i
    rw [map_sub,map_add,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul,neg_mul,sub_eq_add_neg]
  · have hh := h.expand (Fact.out : p.Prime).ne_zero
    rw [map_one] at hh
    obtain ⟨Y,hY,hY'⟩ := (hh.trans h.symm).diff
    refine ⟨Y,hY,?_⟩
    rw [←e]
    unfold H
    rw [sub_eq_add_neg,add_slash,neg_slash,SL_smul_slash,slashSL,← sub_eq_add_neg,
      UpperHalfPlane.qExpansion_sub ((Reg.sl F).wide (Fact.out : p.Prime).ne_zero).ana
        (b.oth.toReg.scale _).ana,UpperHalfPlane.qExpansion_smul b.oth.ana,
      (Reg.sl F).expand (Fact.out : p.Prime).ne_zero,h2,zpow_neg,zpow_natCast,
      smul_inv_smul₀ (pow_ne_zero _ (p_ne p))]
    exact hY'
end WeightReduction
end

/- 两个迹的系数方程。第二个迹为零时同时消去两个展开中的 p 分母。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {A B J K R : PowerSeries ℂ} {m : ℕ}

def extractP (p : ℕ) (A : PowerSeries ℂ) := PowerSeries.mk fun i => A.coeff (p*i)

omit [Fact p.Prime] in
lemma IS.extractP (a : IS p A) : IS p (WeightReduction.extractP p A) := by
  intro i
  rw [WeightReduction.extractP,coeff_mk]
  exact a _

lemma extract_scale (p : ℕ) (c : ℂ) (A : PowerSeries ℂ) :
    extractP p (c • A) = c • extractP p A := by
  ext i
  simp [extractP]

lemma traceQ_eq (p : ℕ) (A B : PowerSeries ℂ) :
    traceQ p A B = A + extractP p ((p:ℂ) • B) := by
  ext i
  simp [traceQ,extractP]

structure Sys (p m : ℕ) (A B J K R : PowerSeries ℂ) : Prop where
  c : Match p J 1
  k : IS p K
  first : R = A*J + (p:ℂ) • extractP p (B*K)
  second : B*J^m + extractP p (A*K^m) = 0

omit [Fact p.Prime] in
lemma Sys.scale (s : Sys p m A B J K R) (r : ℂ) : Sys p m (r • A) (r • B) J K (r • R) := by
  refine ⟨s.c,s.k,?_,?_⟩
  · rw [s.first,smul_add,smul_mul_assoc,smul_mul_assoc,extract_scale,smul_comm r (p:ℂ)]
  · rw [smul_mul_assoc,smul_mul_assoc,extract_scale,←smul_add,s.second,smul_zero]

lemma Sys.matchA (s : Sys p m A B J K R) (a : IS p A) (b : IS p B) : Match p R A := by
  rw [s.first]
  have h := (a.matchSelf.mul s.c).add_p (b.mul s.k).extractP
  rwa [mul_one] at h

lemma Match.divide (h : Match p A 0) : IS p ((p:ℂ)⁻¹ • A) := by
  obtain ⟨Z,hZ,e⟩ := h.diff
  rw [sub_zero] at e
  rw [e,inv_smul_smul₀ (p_ne p)]
  exact hZ

lemma Sys.lower (s : Sys p m A B J K R) (a : IS p A) (b : IS p B) (r : Match p R 0) :
    IS p ((p:ℂ)⁻¹ • A) ∧ IS p ((p:ℂ)⁻¹ • B) := by
  have ha := (s.matchA a b).symm.trans r
  have hb := b.matchSelf.mul (s.c.pow m)
  have hz := ha.mul (s.k.matchSelf.pow m)
  have he : Match p (extractP p (A*K^m)) (extractP p (0*K^m)) := by
    intro i
    simp only [extractP,coeff_mk]
    exact hz _
  have h := hb.add he
  rw [s.second,one_pow,mul_one,zero_mul,show extractP p 0 = 0 by ext; simp [extractP],add_zero] at h
  exact ⟨ha.divide,h.symm.divide⟩

lemma Sys.integral (s : Sys p m A B J K R) (a : BS p A) (b : BS p B) (r : IS p R) :
    IS p A ∧ IS p B := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  suffices ∀ n : ℕ, IS p ((p:ℂ)^n • A) → IS p ((p:ℂ)^n • B) → IS p A ∧ IS p B from
    this (i+j) (BS.up hi (by omega)) (BS.up hj (by omega))
  intro n
  induction n with
  | zero => simp; exact And.intro
  | succ n ih =>
    intro ha hb
    have h : Match p ((p:ℂ)^(n+1) • R) 0 := by
      rw [pow_succ',mul_smul]
      simpa using (IS.zero (p:=p)).matchSelf.add_p (IS.scale ((Integral.nat p).pow n) r)
    have hl := (s.scale _).lower ha hb h
    rw [pow_succ',mul_smul,mul_smul,inv_smul_smul₀ (p_ne p),inv_smul_smul₀ (p_ne p)] at hl
    exact ih hl.1 hl.2

lemma integral_vanish {x : ℂ} (h : ∀ n : ℕ, Integral p (((p:ℂ)^n)⁻¹ * x)) : x = 0 := by
  have h0 : Integral p x := by simpa using h 0
  obtain ⟨r,a,b,hb,e,_⟩ := h0
  have hb' : b ≠ 0 := by rintro rfl; simp at hb
  suffices ha : a = 0 by
    rw [ha,Int.cast_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast hb')
  by_contra ha
  obtain ⟨m,d',hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr ha) p
    (Fact.out : p.Prime).ne_one
  have hi := (h (m+1)).mul (Integral.int b)
  rw [mul_assoc,e] at hi
  have hnat : Integral p (((p:ℂ)^(m+1))⁻¹ * a.natAbs) := by
    rcases le_total 0 a with hx | hx
    · rw [← Int.cast_natCast a.natAbs,Int.natAbs_of_nonneg hx]
      exact hi
    · rw [← Int.cast_natCast a.natAbs,Int.ofNat_natAbs_of_nonpos hx]
      simpa using (Integral.int (-1)).mul hi
  rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ,mul_inv,mul_comm ((p:ℂ)^m)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero m (p_ne p))] at hnat
  have hz := red_zero hnat
  rw [mul_inv_cancel_left₀ (p_ne p)] at hz
  have hn : (d' : ZMod p) = 0 := reduces_unique (by simpa using reduces_int p d') hz
  exact hd ((ZMod.natCast_eq_zero_iff _ _).mp hn)

lemma Sys.unique (s : Sys p m A B J K 0) (a : BS p A) (b : BS p B) : A = 0 := by
  have h : ∀ n : ℕ, IS p (((p:ℂ)^n)⁻¹ • A) ∧ IS p (((p:ℂ)^n)⁻¹ • B) := by
    intro n
    induction n with
    | zero => simpa using s.integral a b IS.zero
    | succ n ih =>
      have l := s.scale ((p:ℂ)^n)⁻¹
      rw [smul_zero] at l
      rw [pow_succ',mul_inv,mul_smul,mul_smul]
      exact l.lower ih.1 ih.2 IS.zero.matchSelf
  ext i
  rw [map_zero]
  exact integral_vanish (p:=p) (fun n => by simpa only [coeff_smul,smul_eq_mul] using (h n).1 i)
end WeightReduction
end

/- 把两个迹组成线性映射，并由系数方程证明单射。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {k j : ℤ} {H f : FunH}
def firstTr (p : ℕ) [Fact p.Prime] (k j : ℤ) (H f : FunH) :=
  trF p (k+2*j) (f*H)
def secondF (p : ℕ) [Fact p.Prime] (k : ℤ) (m : ℕ) (H f : FunH) :=
  ((p:ℂ) • flipF p k f) * H^m
def secondTr (p : ℕ) [Fact p.Prime] (k j : ℤ) (m : ℕ) (H f : FunH) :=
  trF p (k+m*(2*j)) (secondF p k m H f)

lemma secondForm (u : Raise p j H) (a : Form p k f) (m : ℕ) :
    Form p (k+m*(2*j)) (secondF p k m H f) :=
  (show Form p k ((p:ℂ) • flipF p k f) by simpa using a.flip.scale p).mul (u.form.pow m)

lemma Reg.ana1 (a : Reg 1 f) : AnalyticAt ℂ (cuspFunction 1 f) 0 := by simpa using a.ana

lemma first_formula (u : Raise p j H) (a : Form p k f) {K : PowerSeries ℂ}
    (he : qExpansion p (H ∣[2*j] S) = (p:ℂ) • K) :
    qExpansion 1 (firstTr p k j H f) = qExpansion 1 f * qExpansion 1 H +
      (p:ℂ) • extractP p (((p:ℂ) • qExpansion p (f ∣[k] S))*K) := by
  rw [firstTr,(a.mul u.form).qtr,traceQ_eq,UpperHalfPlane.qExpansion_mul a.inf.ana1 u.form.inf.ana1,
    mul_slash_SL2,UpperHalfPlane.qExpansion_mul a.oth.ana u.form.oth.ana,he,mul_smul_comm,
    extract_scale,smul_mul_assoc]

lemma slash_powS (k : ℤ) (H : FunH) (m : ℕ) :
    (H^m) ∣[m*k] S = (H ∣[k] S)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul,is_invariant_one]
  | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ,mul_slash_SL2,ih]

lemma cancel_weight (p : ℕ) [Fact p.Prime] (m : ℕ) (k : ℤ) (hk : k=m+2)
    (X Y : PowerSeries ℂ) :
    (p:ℂ) • (((p:ℂ) • ((p:ℂ)^(-k) • X))*((p:ℂ) • Y)^m) = X*Y^m := by
  rw [smul_pow,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← mul_smul,← mul_smul,← mul_smul,
    hk, zpow_neg,show (m:ℤ)+2 = ((m+2:ℕ):ℤ) by omega,zpow_natCast]
  suffices (p:ℂ)*p*((p:ℂ)^(m+2))⁻¹*p^m=1 by rw [this,one_smul]
  rw [pow_add]
  field_simp [p_ne p]

lemma second_formula (u : Raise p j H) (a : Form p k f) {K : PowerSeries ℂ}
    (he : qExpansion p (H ∣[2*j] S) = (p:ℂ) • K) (hk : k=m+2) :
    qExpansion 1 (secondTr p k j m H f) = ((p:ℂ) • qExpansion p (f ∣[k] S)) * qExpansion 1 H^m +
      extractP p (qExpansion 1 f * K^m) := by
  have af := a.flip
  have uf := u.form.pow m
  have qh : qExpansion 1 (H^m) = qExpansion 1 H ^ m := by simpa using u.form.inf.qpow m
  rw [secondTr,(secondForm u a m).qtr,traceQ_eq,secondF,
    UpperHalfPlane.qExpansion_mul (af.inf.toReg.scale _).ana1 uf.inf.ana1,
    UpperHalfPlane.qExpansion_smul af.inf.ana1,qh,a.qflip,
    mul_slash_SL2, SL_smul_slash,slash_powS,UpperHalfPlane.qExpansion_mul
      (af.oth.toReg.scale _).ana (u.form.oth.toReg.pow m).ana,
    UpperHalfPlane.qExpansion_smul af.oth.ana, a.qflipS,u.form.oth.qpow,he,cancel_weight p m k hk]

lemma getSys (u : Raise p j H) (a : Form p k f) (hk : k=m+2)
    (hs : secondTr p k j m H f = 0) :
    ∃ K, Sys p m (qExpansion 1 f) ((p:ℂ) • qExpansion p (f ∣[k] S))
      (qExpansion 1 H) K (qExpansion 1 (firstTr p k j H f)) := by
  obtain ⟨K,hK,he⟩ := u.oth
  exact ⟨K,u.inf,hK,first_formula u a he,by rw [←second_formula u a he hk,hs,qExpansion_zero]⟩

lemma boundAtZero (a : Form p k f) : BS p ((p:ℂ) • qExpansion p (f ∣[k] S)) := by
  simpa using a.oth.bs.smul p

omit [Fact p.Prime] in
lemma boundAtInf (a : Form p k f) : BS p (qExpansion 1 f) := by simpa using a.inf.bs

lemma compare_tr (u : Raise p j H) (a : Form p k f) (hk : k=m+2)
    (hs : secondTr p k j m H f = 0) (hr : IS p (qExpansion 1 (firstTr p k j H f))) :
    Match p (qExpansion 1 (firstTr p k j H f)) (qExpansion 1 f) := by
  obtain ⟨K,s⟩ := getSys u a hk hs
  obtain ⟨h1,h2⟩ := s.integral (boundAtInf a) (boundAtZero a) hr
  exact s.matchA h1 h2

lemma tr_unique (u : Raise p j H) (a : Form p k f) (hk : k=m+2)
    (h1 : firstTr p k j H f = 0) (h2 : secondTr p k j m H f = 0) : f = 0 := by
  obtain ⟨K,s⟩ := getSys u a hk h2
  rw [h1,qExpansion_zero] at s
  have hz := s.unique (boundAtInf a) (boundAtZero a)
  obtain ⟨F,rfl⟩ := a.mf
  rw [(ModularForm.qExpansion_eq_zero_iff one_pos (period p) F).mp hz,FunLike.coe_zero]

lemma tr_add (p : ℕ) [Fact p.Prime] (k : ℤ) (f g : FunH) :
    trF p k (f+g) = trF p k f + trF p k g := by simp [trF,Finset.sum_add_distrib]
lemma tr_scale (p : ℕ) [Fact p.Prime] (k : ℤ) (f : FunH) (c : ℚ) :
    trF p k (c • f) = c • trF p k f := by simp [trF, Finset.smul_sum]

lemma sec_add (p : ℕ) [Fact p.Prime] (k : ℤ) (m : ℕ) (H f g : FunH) :
    secondF p k m H (f+g) = secondF p k m H f + secondF p k m H g := by
  simp only [secondF,flipF,add_slash,up,Pi.add_comp,smul_add,add_mul]
lemma sec_scale (p : ℕ) [Fact p.Prime] (k : ℤ) (m : ℕ) (H f : FunH) (c : ℚ) :
    secondF p k m H (c • f) = c • secondF p k m H f := by
  simp only [secondF,flipF,SL_smul_slash,up,Pi.smul_comp,smul_comm (p:ℂ) c,smul_mul_assoc]

def tpMap (u : Raise p j H) (k : ℤ) (m : ℕ) (r s : ℤ) :
    space p k →ₗ[ℚ] (Fin (count r).toNat → ℚ) × (Fin (count s).toNat → ℚ) where
  toFun x := (fun i => ratCoeff 1 (firstTr p k j H x.val) i,
              fun i => ratCoeff 1 (secondTr p k j m H x.val) i)
  map_add' x y := by
    have a : Form p k x.val := x.property
    have b : Form p k y.val := y.property
    apply Prod.ext <;> funext i
    · simp only [firstTr, Submodule.coe_add, add_mul, tr_add]
      exact rat_add (a.mul u.form).goodTr.toReg (b.mul u.form).goodTr.toReg i
    · simp only [secondTr, Submodule.coe_add, sec_add, tr_add]
      exact rat_add (secondForm u a m).goodTr.toReg (secondForm u b m).goodTr.toReg i
  map_smul' c x := by
    have a : Form p k x.val := x.property
    apply Prod.ext <;> funext i
    · simp only [firstTr,Submodule.coe_smul_of_tower,smul_mul_assoc,tr_scale]
      exact rat_scale c (a.mul u.form).goodTr.toReg i
    · simp only [secondTr,Submodule.coe_smul_of_tower,sec_scale,tr_scale]
      exact rat_scale c (secondForm u a m).goodTr.toReg i

lemma tp_inj (u : Raise p j H) (hk : k=m+2) {r s : ℤ}
    (hr : k+2*j=2*r) (hs : k+m*(2*j)=2*s) :
    Injective (tpMap u k m r s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x he
  have a : Form p k x.val := x.property
  exact Subtype.ext (tr_unique u a hk
    (tr_zero (a.mul u.form) hr (congrFun (congrArg Prod.fst he)))
    (tr_zero (secondForm u a m) hs (congrFun (congrArg Prod.snd he))))
end WeightReduction
end

/- 对 p ≥ 5，由维数相等得到满射，取原像时令第二个迹为零。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
open Module LinearMap
variable {p : ℕ} [Fact p.Prime] {n j r s : ℤ} {m : ℕ} {H : FunH}

lemma tp_dim (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (finrank ℚ ((Fin (count r).toNat → ℚ) × (Fin (count s).toNat → ℚ)) : ℤ) = count r + count s := by
  simp [Module.finrank_prod, Int.toNat_of_nonneg (count_ge hr),Int.toNat_of_nonneg (count_ge hs)]

lemma tp_bound (u : Raise p j H) (hk : 2*n=m+2) (hr : 2*n+2*j=2*r)
    (hs : 2*n+m*(2*j)=2*s) (hr' : 0 ≤ r) (hs' : 0 ≤ s) :
    d p n ≤ count r + count s := by
  rw [←tp_dim r s hr' hs']
  exact Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective (tp_inj u hk hr hs))

lemma tp_lift (u : Raise p j H) (hk : 2*n=m+2) (hr : 2*n+2*j=2*r)
    (hs : 2*n+m*(2*j)=2*s) (hr' : 0 ≤ r) (hs' : 0 ≤ s)
    (hd : d p n = count r + count s) (F : ModularForm 𝒮ℒ (2*n+2*j)) (hF : IsIntegralAt p F) :
    ∃ g : ModularForm (level p) (2*n), Match p (qExpansion 1 F) (qExpansion 1 g) := by
  have := finite_space p (2*n)
  rw [←tp_dim r s hr' hs'] at hd
  unfold d at hd
  have hsur : Surjective (tpMap u (2*n) m r s) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Int.ofNat_inj.mp hd)).mp
      (tp_inj u hk hr hs)
  obtain ⟨x,hx⟩ := hsur (fun i => ratCoeff 1 F i,0)
  have a : Form p (2*n) x.val := x.property
  have e : firstTr p (2*n) j H x.val = F :=
    tr_eq (a.mul u.form) hr F hF (congrFun (congrArg Prod.fst hx))
  have e' : secondTr p (2*n) j m H x.val = 0 :=
    tr_zero (secondForm u a m) hs (congrFun (congrArg Prod.snd hx))
  obtain ⟨g,hg⟩ := a.mf
  refine ⟨g,?_⟩
  rw [hg,←e]
  exact compare_tr u a hk e' (by rw [e];exact hF)

lemma arithmetic (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p:ℤ)%6=1 ∨ (p:ℤ)%6=5 := by
  have h := (Fact.out : p.Prime)
  have h2 := h.odd_of_ne_two (by omega)
  have h3 : ¬3 ∣ p := fun hd => absurd ((Nat.prime_dvd_prime_iff_eq (by decide) h).mp hd) (by omega)
  obtain ⟨k,hk⟩ := h2
  omega

lemma large_raise (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ H, Raise p (((p:ℤ)-1)/2) H := by
  have ha := arithmetic p hp
  exact mkRaise (m:=p-1) (by omega) (by omega) (E (by omega)) (eisen_one p hp)

lemma identities (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℤ) (hn : 1 ≤ n) :
    2*n = ((2*n-2).toNat:ℤ)+2 ∧
    2*n+((2*n-2).toNat:ℤ)*(2*(((p:ℤ)-1)/2))=2*(1+(n-1)*p) ∧ 0 ≤ 1+(n-1)*(p:ℤ) := by
  have ha := arithmetic p hp
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ 2*n-2),show 2*(((p:ℤ)-1)/2)=(p:ℤ)-1 by omega]
  exact ⟨by omega,by ring,add_nonneg one_pos.le (mul_nonneg (by omega) (by omega))⟩

lemma large_dim (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℤ) (hn : 1 ≤ n) :
    d p n = bound p n := by
  apply (filtration p).exact_dim (arithmetic p hp) (jetDim p) (by simpa using traceD p) _
    ⟨_,full p⟩ n hn
  intro i hi
  obtain ⟨H,hH⟩ := large_raise p hp
  obtain ⟨h1,h2,h3⟩ := identities p hp i hi
  exact tp_bound hH h1 (r:=i+((p:ℤ)-1)/2) (by ring) h2 (by omega) h3

lemma large_drop (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (k : ℤ) (hk : Even k)
    (hl : (p:ℤ)+1 ≤ k) : Drop p k := by
  obtain ⟨H,hH⟩ := large_raise p hp
  let j := ((p:ℤ)-1)/2
  let n := (k-((p:ℤ)-1))/2
  have hodd := arithmetic p hp
  obtain ⟨l,hl'⟩ := hk
  have hn : 1 ≤ n := by unfold n; omega
  have he : k=2*n+2*j := by unfold n j; omega
  have ht : k-((p:ℤ)-1)=2*n := by unfold n; omega
  have hU : ∀ F : ModularForm 𝒮ℒ k, IsIntegralAt p F →
      ∃ g : ModularForm (level p) (2*n), CongruentAt p F g := by
    have h1 := identities p hp n hn
    rw [he]
    intro F hF
    exact tp_lift hH h1.1 (r:=n+j) (by unfold j;ring) h1.2.1 (by unfold j;omega)
      h1.2.2 (large_dim p hp n hn) F hF
  unfold Drop
  rw [ht]
  exact hU
end WeightReduction
end

/- 由迹恒等式和低权的维数上界确定三级权 2 的维数。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
open Module LinearMap Filtration

lemma three_raise : ∃ H, Raise 3 2 H := mkRaise (m:=4) (by norm_num) (by norm_num) E₄ four_three

lemma zero_dim (p : ℕ) [Fact p.Prime] : d p 0 ≤ 1 := by
  have : (level p).IsArithmetic := by unfold level; infer_instance
  let l : space p 0 →ₗ[ℚ] ℚ := (LinearMap.proj none).comp (jets p 0)
  have hi : Injective l := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    have a : Form p 0 x.val := x.property
    have hc := a.inf.rat 0
    rw [show ratCoeff 1 x.val 0 = 0 from e, Rat.cast_zero,Nat.cast_one] at hc
    obtain ⟨F,hF⟩ := a.mf
    obtain ⟨c,hc'⟩ := ModularForm.eq_const_of_weight_zero F
    have hx : x.val = c • (1:FunH) := by
      rw [← hF,hc']
      ext z
      simp
    have har : AnalyticAt ℂ (cuspFunction 1 (1:FunH)) 0 := (Reg.one (h:=1) (by norm_num)).ana1
    rw [hx,UpperHalfPlane.qExpansion_smul har,UpperHalfPlane.qExpansion_one,coeff_smul,coeff_one,
      if_pos rfl,smul_eq_mul,mul_one] at hc
    apply Subtype.ext
    rw [hx,←hc,zero_smul]
    rfl
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  unfold d
  rw [mul_zero]
  simpa using hb

lemma three_dim : d 3 1 = 1 := by
  obtain ⟨H,u⟩ := three_raise
  have h1 : d 3 1 ≤ 1 := by
    have := tp_bound (n:=1) (m:=0) (r:=3) (s:=1) u (by decide) (by decide) (by decide)
      (by decide) (by decide)
    norm_num [count] at this
    exact this
  have h2 : d 3 2 ≤ 3 := by
    have := tp_bound (n:=2) (m:=2) (r:=4) (s:=6) u (by decide) (by decide) (by decide)
      (by decide) (by decide)
    norm_num [count] at this
    exact this
  have hd : ∀ i, dimQ (layer (V 3) i) ≤ 4 := by
    intro i
    have e := Submodule.finrank_le (layer (V 3) i)
    rw [show finrank ℚ (Jets 3) = 4 by simp [Jets]] at e
    exact Int.ofNat_le.mpr e
  have hm : Monotone (fun i : ℤ => 4*i-total (d 3) i) := by
    apply monotone_int_of_le_succ
    intro i
    have h := hd i
    rw [(filtration 3).size_layer] at h
    simp only [total,show i+1-1=i by omega,show i+1-2=i-1 by omega,
      show i+1-3=i-2 by omega,show i+1-4=i-3 by omega]
    omega
  have ht (n : ℤ) (hn : 18 ≤ n) : layer (V 3) n = ⊤ :=
    top_unique (le_trans (show ⊤ ≤ layer (V 3) 18 by exact (full 3).ge) (v_mono 3 hn))
  have h := (filtration 3).trace_layer 19 LinearMap.id
    (by rw [ht _ (by decide)];simp) (by simp) (by rw [ht _ (by decide)];simp)
  rw [LinearMap.comp_id,traceD,ht _ (by decide),show dimQ (⊤ : Submodule ℚ (Jets 3)) = 4 by simp [dimQ,Jets]] at h
  have he : total (d 3) 19 = 70 := by
    have hq : (total (d 3) 19 : ℚ) = 70 := by push_cast at h; linarith
    exact_mod_cast hq
  have h3 : 4*3-total (d 3) 3 ≤ 4*19-total (d 3) 19 := hm (by decide : (3:ℤ) ≤ 19)
  rw [he] at h3
  norm_num [total,(filtration 3).neg (-1) (by decide)] at h3
  have := zero_dim 3
  omega

lemma six_three : Match 3 (qExpansion 1 E₆) 1 := by
  intro i
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩,coeff_one]
  by_cases hi : i=0
  · simp only [if_pos hi]; exact ⟨1,red_one,red_one⟩
  simp only [if_neg hi]
  refine ⟨0,?_,red_z⟩
  convert red_zero (p:=3) ((Integral.int (p:=3) (-168)).mul (Integral.nat (p:=3) (σ 5 i))) using 1
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]
  ring

lemma A_three : ∃ A : ModularForm (level 3) 2, Match 3 (qExpansion 1 A) 1 := by
  obtain ⟨H,u⟩ := three_raise
  obtain ⟨g,hg⟩ := tp_lift (n:=1) (m:=0) (r:=3) (s:=1) u (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [three_dim];decide) E₆ E6_integral
  exact ⟨g,hg.symm.trans six_three⟩
end WeightReduction
end

/- 在三级考察 (E₄(3z) - E₄(z))/3，乘以辅助形式的五次幂后取迹。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {k j : ℤ} {H f : FunH}

lemma raise_trace (u : Raise p j H) (a : Form p k f) (m : ℕ)
    (hi : IS p (qExpansion 1 f)) (hs : IS p ((p:ℂ)^m • qExpansion p (f ∣[k] S))) :
    ∃ g : ModularForm 𝒮ℒ (k+m*(2*j)), Match p (qExpansion 1 g) (qExpansion 1 f) := by
  have h := a.mul (u.form.pow m)
  obtain ⟨g,hg⟩ := h.traceMF
  obtain ⟨K,hK,he⟩ := u.oth
  refine ⟨g,?_⟩
  have qh : qExpansion 1 (H^m) = qExpansion 1 H ^ m := by simpa using u.form.inf.qpow m
  rw [hg,h.qtr,traceQ_eq,UpperHalfPlane.qExpansion_mul a.inf.ana1 (u.form.pow m).inf.ana1,qh,
    mul_slash_SL2,slash_powS, UpperHalfPlane.qExpansion_mul a.oth.ana (u.form.oth.toReg.pow m).ana,
    u.form.oth.qpow,he,smul_pow,mul_smul_comm,←smul_mul_assoc ((p:ℂ)^m),extract_scale]
  simpa using (hi.matchSelf.mul (u.inf.pow m)).add_p (hs.mul (hK.pow m)).extractP

def smallB : FunH := (-1/3:ℂ) • (⇑E₄ - up 3 E₄)

lemma smallForm : Form 3 4 smallB := by
  simpa [smallB] using ((Form.sl E₄ (E4_integral 3)).sub
    (old 3 E₄ (E4_integral 3))).scale (-1/3)

lemma smallQ : qExpansion 1 smallB =
    (-1/3:ℂ) • (qExpansion 1 E₄ - expand 3 (by decide) (qExpansion 1 E₄)) := by
  have a := (Form.sl E₄ (E4_integral 3)).inf.toReg
  have b := (old 3 E₄ (E4_integral 3)).inf.toReg
  rw [smallB,UpperHalfPlane.qExpansion_smul (a.sub b).ana1,
    UpperHalfPlane.qExpansion_sub a.ana1 b.ana1,(old_q 3 E₄ (E4_integral 3)).1]

lemma smallIS : IS 3 (qExpansion 1 smallB) := by
  have h := four_three.expand (by decide)
  rw [map_one] at h
  obtain ⟨Z,hZ,e⟩ := (four_three.trans h.symm).diff
  rw [smallQ,e,← mul_smul]
  norm_num
  simpa using IS.scale (Integral.int (p:=3) (-1)) hZ

lemma smallS : IS 3 ((3:ℂ)^5 • qExpansion 3 (smallB ∣[(4:ℤ)] S)) := by
  have a := ((Reg.sl E₄).wide (by decide : 3 ≠ (0:ℕ)))
  have b := (old 3 E₄ (E4_integral 3)).oth.toReg
  change IS 3 ((3:ℂ)^5 • qExpansion ((3:ℕ):ℝ) (smallB ∣[(4:ℤ)] S))
  rw [smallB,SL_smul_slash,sub_eq_add_neg,add_slash,neg_slash,← sub_eq_add_neg,slashSL,
    UpperHalfPlane.qExpansion_smul (a.sub b).ana,UpperHalfPlane.qExpansion_sub a.ana b.ana,
    (old_q 3 E₄ (E4_integral 3)).2,(Reg.sl E₄).expand (by decide : 3 ≠ (0:ℕ)),
    ←mul_smul,smul_sub,←mul_smul]
  norm_num
  have hb : IS 3 (qExpansion 1 E₄) := E4_integral 3
  simpa using (IS.scale (Integral.int (p:=3) (-81)) (hb.expand (by decide : 3 ≠ (0:ℕ)))).add hb

lemma small_low :
    (qExpansion 1 smallB).coeff 0 = 0 ∧ (qExpansion 1 smallB).coeff 1 = -80 ∧
    (qExpansion 1 smallB).coeff 2 = -720 := by
  rw [smallQ]
  norm_num [coeff_smul,coeff_expand,E_qExpansion_coeff _ ⟨2,rfl⟩,
    show bernoulli 4 = -1 / 30 by decide +kernel,show σ 3 2 = 9 by decide +kernel]

lemma coeff_two_mul (X Y : PowerSeries ℂ) :
    (X*Y).coeff 2 = X.coeff 0 * Y.coeff 2 + X.coeff 1 * Y.coeff 1 + X.coeff 2 * Y.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma qD2 : (qExpansion 1 discriminant).coeff 2 = -24 := by
  let F : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3) -
    ModularForm.mcast (by decide) (E₆.pow 2)
  have he : discriminant = (1/1728:ℂ) • ⇑F := by
    funext z
    simp only [F,discriminant_eq_E₄_cube_sub_E₆_sq,Pi.smul_apply,smul_eq_mul,
      FunLike.coe_sub,Pi.sub_apply,ModularForm.coe_pow,coe_mcast, Pi.pow_apply]
    ring
  rw [he,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [F,FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast,ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,coeff_smul,
    smul_eq_mul,map_sub,pow_succ,pow_zero,one_mul,coeff_two_mul,coeff_one_mul,← coeff_zero_eq_constantCoeff]
  norm_num [E_qExpansion_coeff _ ⟨2,rfl⟩,E_qExpansion_coeff _ ⟨3,rfl⟩,
    show bernoulli 4 = -1 / 30 by decide +kernel,show bernoulli 6 = 1 / 42 by decide +kernel,
    show σ 3 2 = 9 by decide +kernel,show σ 5 2 = 33 by decide +kernel,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
end WeightReduction
end

/- 在权 24 逐项校正前三个系数，得到 smallB 与 Δ 的同余。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction
variable {p : ℕ} [Fact p.Prime] {k : ℤ}

lemma correct (G L : ModularForm 𝒮ℒ k) (hg : Match 3 (qExpansion 1 G) (qExpansion 1 smallB))
    (hl : IS 3 (qExpansion 1 L)) (i : ℕ)
    (hi : (qExpansion 1 L).coeff i = 1) (hl0 : ∀ j < i, (qExpansion 1 L).coeff j = 0)
    (D : ModularForm 𝒮ℒ k)
    (hp : Pair 3 ((qExpansion 1 D).coeff i) ((qExpansion 1 smallB).coeff i))
    (hprev : ∀ j < i, (qExpansion 1 G).coeff j = (qExpansion 1 D).coeff j) :
    ∃ G' : ModularForm 𝒮ℒ k, Match 3 (qExpansion 1 G') (qExpansion 1 smallB) ∧
      ∀ j < i+1, (qExpansion 1 G').coeff j = (qExpansion 1 D).coeff j := by
  let c := (qExpansion 1 G).coeff i - (qExpansion 1 D).coeff i
  have hc : Pair 3 c 0 := by simpa only [sub_self] using (hg i).sub hp
  refine ⟨G - c • L,?_⟩
  rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  constructor
  · intro j
    rw [map_sub,coeff_smul,smul_eq_mul]
    simpa only [zero_mul,sub_zero] using (hg j).sub (hc.mul (hl.matchSelf j))
  · intro j hj
    rw [map_sub,coeff_smul,smul_eq_mul]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [hl0 j h,mul_zero,sub_zero,hprev j h]
    · rw [hi,mul_one]
      simp [c]

lemma deltaC : (qExpansion 1 discriminant).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

lemma integralD : IS 3 (qExpansion 1 discriminant) := delta_all

lemma deltaB : Match 3 (qExpansion 1 discriminant) (qExpansion 1 smallB) := by
  obtain ⟨H,hH⟩ := three_raise
  obtain ⟨G,hG⟩ := raise_trace hH smallForm 5 smallIS smallS
  let D : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  let U : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
  let L : ModularForm 𝒮ℒ 24 := D.mul U
  let W : ModularForm 𝒮ℒ 24 := D.mul D
  have hL : qExpansion 1 L = qExpansion 1 discriminant * qExpansion 1 E₄ ^ 3 := by
    change qExpansion 1 (D.mul U) = _
    rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
    congr 1
    exact ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL _ _
  have hW : qExpansion 1 W = qExpansion 1 discriminant * qExpansion 1 discriminant :=
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL D D
  have hL' : Match 3 (qExpansion 1 L) (qExpansion 1 discriminant) := by
    rw [hL]
    simpa using integralD.matchSelf.mul (four_three.pow 3)
  have h0 : (qExpansion 1 L).coeff 0 = 0 := by
    rw [hL,coeff_zero_eq_constantCoeff,map_mul,←coeff_zero_eq_constantCoeff,deltaC,zero_mul]
  have h1 : (qExpansion 1 L).coeff 1 = 1 := by
    rw [hL,coeff_one_mul,map_pow,←coeff_zero_eq_constantCoeff,
      deltaC,discriminant_qExpansion_coeff_one,E_qExpansion_coeff_zero _ ⟨2,rfl⟩]
    ring
  have w2 : (qExpansion 1 W).coeff 2 = 1 := by
    rw [hW,coeff_two_mul,deltaC,discriminant_qExpansion_coeff_one]
    ring
  have w01 : ∀ j < 2, (qExpansion 1 W).coeff j = 0 := by
    intro j hj
    rw [hW]
    interval_cases j
    · rw [coeff_zero_eq_constantCoeff,map_mul,←coeff_zero_eq_constantCoeff,deltaC,zero_mul]
    · rw [coeff_one_mul,←coeff_zero_eq_constantCoeff,deltaC,mul_zero,add_zero]
  have hpair (i : ℕ) (hi : i < 3) :
      Pair 3 ((qExpansion 1 L).coeff i) ((qExpansion 1 smallB).coeff i) := by
    have h : Pair 3 ((qExpansion 1 discriminant).coeff i) ((qExpansion 1 smallB).coeff i) := by
      obtain ⟨e0,e1,e2⟩ := small_low
      interval_cases i
      · rw [deltaC,e0];exact ⟨0,red_z,red_z⟩
      · rw [discriminant_qExpansion_coeff_one,e1]
        exact ⟨1,red_one,by
          have hh := reduces_int 3 (-80)
          rw [show ((-80:ℤ):ZMod 3)=1 by decide] at hh
          simpa using hh⟩
      · rw [qD2,e2]
        refine ⟨0,?_,?_⟩
        · have hh := reduces_int 3 (-24)
          rw [show ((-24:ℤ):ZMod 3)=0 by decide] at hh
          simpa using hh
        · have hh := reduces_int 3 (-720)
          rw [show ((-720:ℤ):ZMod 3)=0 by decide] at hh
          simpa using hh
    obtain ⟨r,hr,hr'⟩ := hL' i
    obtain ⟨s,hs,hs'⟩ := h
    exact ⟨r,hr,(reduces_unique hr' hs).symm ▸ hs'⟩
  obtain ⟨V,hV,hV0⟩ := unit_form (p:=3) (k:=24) ⟨12,rfl⟩ (by decide)
  obtain ⟨G1,hG1,e1⟩ := correct G V hG hV 0 hV0 (by simp) L (hpair 0 (by decide)) (by simp)
  obtain ⟨G2,hG2,e2⟩ := correct G1 L hG1 hL'.left 1 h1 (by simpa using h0) L (hpair 1 (by decide)) e1
  obtain ⟨G3,hG3,e3⟩ := correct G2 W hG2 (by rw [hW];exact integralD.mul integralD) 2 w2 w01 L
    (hpair 2 (by decide)) e2
  have eg : ⇑G3 = ⇑L :=
    agree (k:=24) (n:=12) (by decide) ⟨G3,rfl⟩ ⟨L,rfl⟩
      (fun i hi => e3 i (by norm_num [count] at hi;omega))
  rw [eg] at hG3
  exact hL'.symm.trans hG3
end WeightReduction
end

/- 三级的起始权重及总命题。 -/
noncomputable section
namespace WeightReduction
open OMA.S_mo_142468 ModularForm EisensteinSeries MatrixGroups
open UpperHalfPlane hiding I
open Function PowerSeries Filter Complex
open scoped Manifold Topology Real ArithmeticFunction.sigma
open ModularGroup CongruenceSubgroup Matrix.SpecialLinearGroup SlashAction

lemma unit3 (k : ℤ) (hk : Even k) (hl : 4 ≤ k) :
    ∃ F : ModularForm 𝒮ℒ k, Match 3 (qExpansion 1 F) 1 ∧ (qExpansion 1 F).coeff 0 = 1 := by
  by_cases h4 : k = 4
  · subst k; exact ⟨E₄,four_three,E_qExpansion_coeff_zero _ ⟨2,rfl⟩⟩
  by_cases h6 : k = 6
  · subst k; exact ⟨E₆,six_three,E_qExpansion_coeff_zero _ ⟨3,rfl⟩⟩
  have h8 : 8 ≤ k := by obtain ⟨a,ha⟩ := hk; omega
  obtain ⟨F,hF,e⟩ := unit3 (k-4) (hk.sub ⟨2,rfl⟩) (by omega)
  refine ⟨ModularForm.mcast (by ring) (E₄.mul F),?_⟩
  rw [ModularForm.qExpansion_mcast,ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  constructor
  · simpa using four_three.mul hF
  · rw [coeff_zero_eq_constantCoeff,map_mul,←coeff_zero_eq_constantCoeff,e,
      E_qExpansion_coeff_zero _ ⟨2,rfl⟩,one_mul]
termination_by k.toNat
decreasing_by omega

local instance detThree : (level 3).HasDetOne := by unfold level; infer_instance

lemma target3 (k : ℤ) (hk : Even k) (hl : 0 ≤ k) :
    ∃ g : ModularForm (level 3) k, Match 3 (qExpansion 1 g) 1 := by
  obtain ⟨A,hA⟩ := A_three
  obtain ⟨a,e⟩ := hk
  refine ⟨ModularForm.mcast (by omega) (A.pow a.toNat),?_⟩
  rw [ModularForm.qExpansion_mcast,ModularForm.qExpansion_pow one_pos (period 3)]
  simpa using hA.pow a.toNat

lemma liftD : ∃ g : ModularForm (level 3) 10,
    Match 3 (qExpansion 1 discriminant) (qExpansion 1 g) := by
  obtain ⟨B,hB⟩ := smallForm.mf
  obtain ⟨A,hA⟩ := target3 6 ⟨3,rfl⟩ (by decide)
  refine ⟨B.mul A,?_⟩
  rw [ModularForm.qExpansion_mul one_pos (period 3),hB]
  simpa using deltaB.mul hA.symm

lemma drop3 (k : ℤ) (hk : Even k) (hl : 4 ≤ k) (hu : k < 16) : Drop 3 k := by
  obtain ⟨U,hU,u0⟩ := unit3 k hk hl
  obtain ⟨V,hV⟩ := target3 (k-((3:ℕ):ℤ)+1) (by obtain ⟨a,ha⟩ := hk; exact ⟨a-1,by omega⟩) (by omega)
  have hUV := hU.trans hV.symm
  intro F hF
  let c := (qExpansion 1 F).coeff 0
  have hc : Pair 3 c c := selfMatch hF 0
  let P := F - c • U
  have e : qExpansion 1 P = qExpansion 1 F - c • qExpansion 1 U := by
    unfold P
    rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  have p0 : (qExpansion 1 P).coeff 0 = 0 := by
    rw [e,map_sub,coeff_smul,u0,smul_eq_mul,mul_one]
    exact sub_self _
  have hP : IS 3 (qExpansion 1 P) := by
    rw [e]
    exact ((selfMatch hF).sub (Match.scale hc hU.left.matchSelf)).left
  have hq : ∃ g : ModularForm (level 3) (k-3+1), Match 3 (qExpansion 1 P) (qExpansion 1 g) := by
    by_cases h12 : k = 12
    · subst k
      let b := (qExpansion 1 P).coeff 1
      let D : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
      have hb : Pair 3 b b := hP.matchSelf 1
      have he : ⇑P = ⇑(b • D) := by
        apply agree (k:=12) (n:=6) (by decide) ⟨P,rfl⟩ ⟨b • D,rfl⟩
        intro i hi
        rw [FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,coeff_smul,
          smul_eq_mul]
        change (qExpansion 1 P).coeff i = b * (qExpansion 1 discriminant).coeff i
        norm_num [count] at hi
        have : i < 2 := by omega
        interval_cases i
        · rw [p0,deltaC,mul_zero]
        · rw [discriminant_qExpansion_coeff_one,mul_one]
      obtain ⟨g,hg⟩ := liftD
      refine ⟨b • g,?_⟩
      rw [he,FunLike.coe_smul,FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_smul one_pos (period 3)]
      exact Match.scale hb hg
    obtain ⟨a,ha⟩ := hk
    have he : ⇑P = (0:FunH) := by
      refine agree (k:=k) (n:=a) (by omega) ⟨P,rfl⟩ (zeroSL k) ?_
      intro i hi
      have hi0 : i=0 := by unfold count at hi;split at hi <;> omega
      rw [hi0,p0,qExpansion_zero,map_zero]
    exact ⟨0,by rw [he,FunLike.coe_zero,qExpansion_zero]; exact IS.zero.matchSelf⟩
  obtain ⟨g,hg⟩ := hq
  rw [e] at hg
  rw [show k-(((3:ℕ):ℤ)-1)=k-3+1 by omega]
  refine ⟨g+c • V,?_⟩
  change Match 3 (qExpansion 1 F) (qExpansion 1 ⇑(g+c • V))
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (period 3),FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (period 3)]
  simpa only [sub_add_cancel] using hg.add (Match.scale hc hUV)
end WeightReduction
end

theorem OMA.solution : type_of% @OMA.S_mo_142468.main := by
  apply WeightReduction.reduction.mpr
  intro p hp h3 k hk hl hu
  have : Fact p.Prime := ⟨hp⟩
  by_cases he : p = 3
  · subst p
    exact WeightReduction.drop3 k hk (by omega) (by omega)
  have hp5 : 5 ≤ p := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    omega
  exact WeightReduction.large_drop p hp5 k hk hl
