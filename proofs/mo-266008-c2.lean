import OMAStatements.S_mo_266008_c2

namespace OMA.P_mo_266008_c2
open OMA.S_mo_266008_c2 Filter Topology

lemma conc {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    k / (k + 1) * Real.log s ≤ Real.log ((k * s + 1) / (k + 1)) ∧
    (k / (k + 1) * Real.log s = Real.log ((k * s + 1) / (k + 1)) → s = 1) := by
  have hab : k / (k + 1) + 1 / (k + 1) = 1 := by field_simp
  have e : k / (k + 1) * s + 1 / (k + 1) * 1 = (k * s + 1) / (k + 1) := by field_simp
  by_cases h : s = 1
  · subst h
    refine ⟨?_, fun _ => rfl⟩
    rw [show (k * 1 + 1) / (k + 1) = 1 by field_simp]
    simp
  · have := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hs) (Set.mem_Ioi.2 one_pos) h
      (by positivity : 0 < k / (k + 1)) (by positivity : 0 < 1 / (k + 1)) hab
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at this
    rw [e] at this
    exact ⟨this.le, fun h' => absurd h' this.ne⟩

/-- the bound for `s (k+1) / (k s + 1)` -/
lemma conc' {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Real.log (s * (k + 1) / (k * s + 1)) ≤ Real.log s / (k + 1) ∧
    (Real.log (s * (k + 1) / (k * s + 1)) = Real.log s / (k + 1) → s = 1) := by
  have h := conc hk hs
  have e1 : Real.log (s * (k + 1) / (k * s + 1)) =
      Real.log s - Real.log ((k * s + 1) / (k + 1)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have e2 : Real.log s / (k + 1) = Real.log s - k / (k + 1) * Real.log s := by
    field_simp
    ring
  rw [e1, e2]
  exact ⟨by linarith [h.1], fun h' => h.2 (by linarith)⟩

lemma key {p K x : ℝ} (hp : 2 ≤ p) (hK : 1 < K) (hx0 : 0 ≤ x) (hx1 : x < 1) (y : ℝ)
    (hy : y = if p < K + 1 then 1 - (p - 1) / K else 0) :
    Real.log (1 - x * p⁻¹)⁻¹ - Real.log (1 - y * p⁻¹)⁻¹ ≤
      (Real.log (1 - x)⁻¹ - Real.log (1 - y)⁻¹) / (K + 1) ∧
    (Real.log (1 - x * p⁻¹)⁻¹ - Real.log (1 - y * p⁻¹)⁻¹ =
      (Real.log (1 - x)⁻¹ - Real.log (1 - y)⁻¹) / (K + 1) → x = y) := by
  have ha : 0 < 1 - x := by linarith
  have hq : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hb : 0 < p - x := by linarith
  have e0 : (1 - x * p⁻¹)⁻¹ = p / (p - x) := by
    have : 1 - x * p⁻¹ = (p - x) / p := by field_simp
    rw [this, inv_div]
  split_ifs at hy with h
  · have hs : 0 < (p - 1) / (K * (1 - x)) := by positivity
    have c := conc' (k := K) (by linarith) hs
    have e1 : (1 - y)⁻¹ = K / (p - 1) := by
      rw [hy, sub_sub_cancel, inv_div]
    have e2 : (1 - y * p⁻¹)⁻¹ = p * K / ((p - 1) * (K + 1)) := by
      have : 1 - y * p⁻¹ = (p - 1) * (K + 1) / (p * K) := by
        rw [hy]; field_simp; ring
      rw [this, inv_div]
    have e3 : Real.log (1 - x * p⁻¹)⁻¹ - Real.log (1 - y * p⁻¹)⁻¹ =
        Real.log ((p - 1) / (K * (1 - x)) * (K + 1) /
          (K * ((p - 1) / (K * (1 - x))) + 1)) := by
      rw [e0, e2, ← Real.log_div (by positivity) (by positivity)]
      congr 1
      have : K * ((p - 1) / (K * (1 - x))) + 1 = (p - x) / (1 - x) := by
        field_simp; ring
      rw [this]
      field_simp
    have e4 : Real.log (1 - x)⁻¹ - Real.log (1 - y)⁻¹ =
        Real.log ((p - 1) / (K * (1 - x))) := by
      rw [e1, ← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [e3, e4]
    refine ⟨c.1, fun h' => ?_⟩
    have := c.2 h'
    rw [div_eq_one_iff_eq (by positivity)] at this
    rw [hy]
    field_simp
    linarith
  · subst hy
    have hs : 0 < (1 - x)⁻¹ := by positivity
    have c := conc' (k := p - 1) hq hs
    have e3 : Real.log (1 - x * p⁻¹)⁻¹ =
        Real.log ((1 - x)⁻¹ * (p - 1 + 1) / ((p - 1) * (1 - x)⁻¹ + 1)) := by
      rw [e0]
      congr 1
      have : (p - 1) * (1 - x)⁻¹ + 1 = (p - x) / (1 - x) := by
        field_simp; ring
      rw [this]
      field_simp
      ring
    have hl : 0 ≤ Real.log (1 - x)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ ha).2 (by linarith))
    have h2 : Real.log (1 - x)⁻¹ / (p - 1 + 1) ≤ Real.log (1 - x)⁻¹ / (K + 1) :=
      div_le_div_of_nonneg_left hl (by linarith) (by linarith)
    rw [e3]
    simp only [zero_mul, sub_zero, inv_one, Real.log_one]
    refine ⟨c.1.trans h2, fun h' => ?_⟩
    have := c.2 (le_antisymm c.1 (h2.trans h'.ge))
    have := inv_eq_one.1 this
    linarith

lemma one_le_pr {ι : Type*} {t : ι → ℝ} (s : Finset ι) (ht : ∀ i ∈ s, 1 ≤ t i) :
    1 ≤ ∏ i ∈ s, t i := by
  have := Finset.prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := t)
    (fun _ _ => zero_le_one) ht
  simpa using this

lemma pr_mono {ι : Type*} [DecidableEq ι] {t : ι → ℝ} {s s' : Finset ι} (h : s ⊆ s')
    (ht : ∀ i, 1 ≤ t i) : ∏ i ∈ s, t i ≤ ∏ i ∈ s', t i := by
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (by linarith [one_le_pr s fun i _ => ht i])
    (one_le_pr _ fun i _ => ht i)

lemma hasSum_log {ι : Type*} {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) (h : Multipliable t) :
    1 ≤ ∏' i, t i ∧ HasSum (fun i => Real.log (t i)) (Real.log (∏' i, t i)) := by
  have h1 : 1 ≤ ∏' i, t i := by
    refine ge_of_tendsto' h.hasProd (fun s => ?_)
    exact one_le_pr s fun i _ => ht i
  refine ⟨h1, ?_⟩
  have h2 : Tendsto (fun s : Finset ι => Real.log (∏ i ∈ s, t i)) atTop
      (𝓝 (Real.log (∏' i, t i))) := (h.hasProd).log (by linarith)
  refine h2.congr fun s => ?_
  exact Real.log_prod fun i _ => by linarith [ht i]

lemma hasProd_of_log {ι : Type*} {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) {a : ℝ}
    (h : HasSum (fun i => Real.log (t i)) a) : HasProd t (Real.exp a) := by
  have := h.rexp
  have e : Real.exp ∘ (fun i => Real.log (t i)) = t := by
    funext i
    simp [Real.exp_log (by linarith [ht i] : 0 < t i)]
  rwa [e] at this

lemma two_le (p : Nat.Primes) : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le

lemma t_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 1 ≤ (1 - x)⁻¹ :=
  (one_le_inv₀ (by linarith)).2 (by linarith)

lemma fac_bd {f : Nat.Primes → ℝ} (hf : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1) (p : Nat.Primes) :
    1 ≤ factor f p ∧ factor f p ≤ (1 - f p)⁻¹ := by
  have h2 := two_le p
  obtain ⟨h0, h1⟩ := hf p
  have hi : ((p : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hi0 : 0 ≤ ((p : ℕ) : ℝ)⁻¹ := by positivity
  have hle : f p * ((p : ℕ) : ℝ)⁻¹ ≤ f p := mul_le_of_le_one_right h0 hi
  refine ⟨t_ge (by positivity) (by linarith), ?_⟩
  unfold factor
  gcongr

lemma fac_mult {f : Nat.Primes → ℝ} (hf : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1)
    (h : Multipliable (fun p : Nat.Primes => (1 - f p)⁻¹)) : Multipliable (factor f) := by
  have hs := (hasSum_log (fun p => t_ge (hf p).1 (hf p).2) h).2.summable
  have : Summable fun p => Real.log (factor f p) :=
    Summable.of_nonneg_of_le (fun p => Real.log_nonneg (fac_bd hf p).1)
      (fun p => Real.log_le_log (by linarith [(fac_bd hf p).1]) (fac_bd hf p).2) hs
  exact (hasProd_of_log (fun p => (fac_bd hf p).1) this.hasSum).multipliable

lemma mem_up {K : ℝ} {p : ℕ} : p ∈ primesUpTo K ↔ p.Prime ∧ (p : ℝ) < K + 1 := by
  simp [primesUpTo, Nat.lt_ceil, and_comm]

/-- products over all primes of functions equal to one beyond `K + 1` -/
lemma tprod_up {K : ℝ} (g : ℕ → ℝ) (h : Nat.Primes → ℝ)
    (h1 : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) < K + 1 → h p = g p)
    (h2 : ∀ p : Nat.Primes, ¬ ((p : ℕ) : ℝ) < K + 1 → h p = 1) :
    HasProd h (∏ p ∈ primesUpTo K, g p) := by
  have e : ∏ p ∈ primesUpTo K, g p = ∏ p ∈ (primesUpTo K).subtype Nat.Prime, h p := by
    rw [← Finset.prod_subtype_of_mem g (fun x hx => (mem_up.1 hx).1)]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Finset.mem_subtype, mem_up] at hp
    exact (h1 p hp.2).symm
  rw [e]
  refine hasProd_prod_of_ne_finset_one fun p hp => h2 p fun h' => hp ?_
  exact Finset.mem_subtype.2 (mem_up.2 ⟨p.2, h'⟩)

noncomputable def G (N : ℕ) (K : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range N).filter Nat.Prime, max 1 (K / ((p : ℝ) - 1))

lemma pr_two {N p : ℕ} (h : p ∈ (Finset.range N).filter Nat.Prime) : (2 : ℝ) ≤ p := by
  exact_mod_cast (Finset.mem_filter.1 h).2.two_le

lemma up_eq_G {N : ℕ} {K : ℝ} (hN : K + 1 ≤ N) :
    ∏ p ∈ primesUpTo K, K / ((p : ℝ) - 1) = G N K := by
  have hsub : primesUpTo K ⊆ (Finset.range N).filter Nat.Prime := by
    intro p hp
    rw [mem_up] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by exact_mod_cast hp.2.trans_le hN, hp.1⟩
  unfold G
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have h2 := pr_two (hsub hp)
    rw [mem_up] at hp
    rw [max_eq_right]
    rw [one_le_div (by linarith)]
    linarith [hp.2]
  · intro p hp hp'
    have h2 := pr_two hp
    have : ¬ (p : ℝ) < K + 1 := fun h => hp' (mem_up.2 ⟨(Finset.mem_filter.1 hp).2, h⟩)
    rw [max_eq_left]
    rw [div_le_one (by linarith)]
    linarith

lemma two_mem {N : ℕ} (hN : 3 ≤ N) : 2 ∈ (Finset.range N).filter Nat.Prime := by
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, Nat.prime_two⟩

lemma G_strict {N : ℕ} (hN : 3 ≤ N) {K K' : ℝ} (h1 : 1 ≤ K) (h : K < K') : G N K < G N K' := by
  refine Finset.prod_lt_prod (fun p _ => by positivity) (fun p hp => ?_) ⟨2, two_mem hN, ?_⟩
  · have h2 := pr_two hp
    have : 0 < (p : ℝ) - 1 := by linarith
    gcongr
  · have : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [this, div_one, div_one, max_eq_right h1, max_eq_right (h1.trans h.le)]
    exact h

lemma level_unique {Y : ℝ} (hY : 1 < Y) : ∃! K : ℝ, IsLevel Y K := by
  have ex : ∃ K : ℝ, IsLevel Y K := by
    obtain ⟨N, hN⟩ := exists_nat_ge (Y + 2)
    have hN3 : 3 ≤ N := by
      have : (3 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hc : Continuous (G N) := by
      unfold G
      exact continuous_finsetProd _ fun p _ => by fun_prop
    have g1 : G N 1 = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have h2 := pr_two hp
      rw [max_eq_left]
      rw [div_le_one (by linarith)]
      linarith
    have gY : Y ≤ G N Y := by
      unfold G
      rw [← Finset.mul_prod_erase _ _ (two_mem hN3)]
      have a : 1 ≤ ∏ p ∈ ((Finset.range N).filter Nat.Prime).erase 2,
          max 1 (Y / ((p : ℝ) - 1)) := one_le_pr _ fun p _ => le_max_left _ _
      have : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
      rw [this, div_one, max_eq_right hY.le]
      nlinarith
    obtain ⟨K, hK, hKY⟩ := intermediate_value_Icc hY.le hc.continuousOn
      (show Y ∈ Set.Icc (G N 1) (G N Y) from ⟨by rw [g1]; exact hY.le, gY⟩)
    refine ⟨K, lt_of_le_of_ne hK.1 ?_, ?_⟩
    · rintro rfl
      linarith
    · rw [up_eq_G (N := N) (by linarith [hK.2]), hKY]
  obtain ⟨K, hK⟩ := ex
  refine ⟨K, hK, fun K' hK' => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (K + K' + 3)
  have h1 := hK.1
  have h2 := hK'.1
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have e1 := hK.2
  have e2 := hK'.2
  rw [up_eq_G (N := N) (by linarith)] at e1 e2
  rcases lt_trichotomy K' K with h | h | h
  · linarith [G_strict hN3 h2.le h]
  · exact h
  · linarith [G_strict hN3 h1.le h]

lemma opt_mem {K : ℝ} (hK : 1 < K) (p : Nat.Primes) : optimal K p ∈ Set.Ico (0 : ℝ) 1 := by
  have h2 := two_le p
  unfold optimal
  split_ifs with h
  · have a : (((p : ℕ) : ℝ) - 1) / K ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have b : 0 < (((p : ℕ) : ℝ) - 1) / K := div_pos (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · simp

lemma opt_prod {Y K : ℝ} (hK : IsLevel Y K) :
    HasProd (fun p : Nat.Primes => (1 - optimal K p)⁻¹) Y := by
  have := tprod_up (K := K) (fun p : ℕ => K / ((p : ℝ) - 1))
    (fun p : Nat.Primes => (1 - optimal K p)⁻¹) (fun p h => ?_) (fun p h => ?_)
  · rwa [hK.2] at this
  · simp only [optimal, if_pos h]
    rw [sub_sub_cancel, inv_div]
  · simp only [optimal, if_neg h]
    simp

lemma opt_fac {K : ℝ} (hK : 1 < K) : HasProd (factor (optimal K)) (maxValue K) := by
  refine tprod_up (K := K) (fun p : ℕ => ((p : ℝ) / ((p : ℝ) - 1)) * (K / (K + 1)))
    _ (fun p h => ?_) (fun p h => ?_)
  · have h2 := two_le p
    have h3 : 0 < ((p : ℕ) : ℝ) - 1 := by linarith
    simp only [factor, optimal, if_pos h]
    have : 1 - (1 - (((p : ℕ) : ℝ) - 1) / K) * ((p : ℕ) : ℝ)⁻¹ =
        (((p : ℕ) : ℝ) - 1) * (K + 1) / (((p : ℕ) : ℝ) * K) := by
      field_simp; ring
    rw [this, inv_div]
    field_simp
  · simp only [factor, optimal, if_neg h]
    simp

lemma upper {Y K : ℝ} (hK : IsLevel Y K) {f : Nat.Primes → ℝ}
    (hf : ∀ p, f p ∈ Set.Ico (0 : ℝ) 1) (hF : Feasible Y f) :
    Multipliable (factor f) ∧ ∏' p, factor f p ≤ maxValue K ∧
      (∏' p, factor f p = maxValue K → f = optimal K) := by
  have hK1 := hK.1
  have ho := opt_mem hK1
  have hm := fac_mult hf hF.1
  obtain ⟨a1, A⟩ := hasSum_log (fun p => t_ge (hf p).1 (hf p).2) hF.1
  obtain ⟨b1, B⟩ := hasSum_log (fun p => t_ge (ho p).1 (ho p).2) (opt_prod hK).multipliable
  obtain ⟨c1, C⟩ := hasSum_log (fun p => (fac_bd hf p).1) hm
  obtain ⟨d1, D⟩ := hasSum_log (fun p => (fac_bd ho p).1) (opt_fac hK1).multipliable
  rw [(opt_prod hK).tprod_eq] at b1 B
  rw [(opt_fac hK1).tprod_eq] at d1 D
  have H := ((A.sub B).div_const (K + 1)).sub (C.sub D)
  have k := fun p : Nat.Primes => key (two_le p) hK1 (hf p).1 (hf p).2 (optimal K p) rfl
  have hn : ∀ p : Nat.Primes, 0 ≤ (Real.log (1 - f p)⁻¹ - Real.log (1 - optimal K p)⁻¹) / (K + 1) -
      (Real.log (factor f p) - Real.log (factor (optimal K) p)) :=
    fun p => sub_nonneg.2 (k p).1
  have h0 := H.nonneg hn
  have hl : Real.log (∏' p : Nat.Primes, (1 - f p)⁻¹) ≤ Real.log Y :=
    Real.log_le_log (by linarith) hF.2
  have hl' : (Real.log (∏' p : Nat.Primes, (1 - f p)⁻¹) - Real.log Y) / (K + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  refine ⟨hm, (Real.log_le_log_iff (by linarith) (by linarith)).1 (by linarith), fun he => ?_⟩
  rw [he] at H h0
  have hz := le_antisymm (by linarith) h0
  rw [hz] at H
  have := (hasSum_zero_iff_of_nonneg hn).1 H
  funext p
  exact (k p).2 (sub_eq_zero.1 (congrFun this p)).symm

lemma fin_le {t : Nat.Primes → ℝ} (ht : ∀ i, 1 ≤ t i) (h : Multipliable t)
    (s : Finset Nat.Primes) : ∏ i ∈ s, t i ≤ ∏' i, t i := by
  classical
  refine ge_of_tendsto h.hasProd ?_
  filter_upwards [eventually_ge_atTop s] with s' hs'
  exact pr_mono hs' ht

lemma lub {Y K : ℝ} (hY : 1 < Y) (hK : IsLevel Y K) :
    IsLUB {v : ℝ | ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
          v = ∏' p, factor f p} (maxValue K) := by
  have hK1 := hK.1
  have ho := opt_mem hK1
  have hL : 0 < Real.log Y := Real.log_pos hY
  constructor
  · rintro v ⟨f, hf, hF, rfl⟩
    exact (upper hK (fun p => ⟨(hf p).1.le, (hf p).2⟩) hF).2.1
  · intro b hb
    have : Encodable Nat.Primes := Encodable.ofCountable _
    obtain ⟨w, hw, c, hc, hc1⟩ := posSumOfEncodable one_pos Nat.Primes
    obtain ⟨b1, B⟩ := hasSum_log (fun p => t_ge (ho p).1 (ho p).2) (opt_prod hK).multipliable
    rw [(opt_prod hK).tprod_eq] at b1 B
    let u : ℝ → Nat.Primes → ℝ := fun e p =>
      (1 - e) * Real.log (1 - optimal K p)⁻¹ + e * Real.log Y * w p
    let g : ℝ → Nat.Primes → ℝ := fun e p => 1 - Real.exp (-(u e p))
    have hu : ∀ e, 0 < e → e < 1 → ∀ p, 0 < u e p := by
      intro e h0 h1 p
      have : 0 ≤ Real.log (1 - optimal K p)⁻¹ := Real.log_nonneg (t_ge (ho p).1 (ho p).2)
      have h3 := hw p
      have h4 : 0 ≤ 1 - e := by linarith
      positivity
    have hg : ∀ e, 0 < e → e < 1 → ∀ p, g e p ∈ Set.Ioo (0 : ℝ) 1 := by
      intro e h0 h1 p
      have := hu e h0 h1 p
      have h2 : Real.exp (-(u e p)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h3 := Real.exp_pos (-(u e p))
      exact ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
    have hinv : ∀ e p, (1 - g e p)⁻¹ = Real.exp (u e p) := by
      intro e p
      simp only [g, sub_sub_cancel, Real.exp_neg, inv_inv]
    have hF : ∀ e, 0 < e → e < 1 → Feasible Y (g e) := by
      intro e h0 h1
      have s : HasSum (u e) ((1 - e) * Real.log Y + e * Real.log Y * c) :=
        (B.mul_left _).add (hc.mul_left _)
      have P := s.rexp
      have E : Real.exp ∘ u e = fun p => (1 - g e p)⁻¹ := by
        funext p
        rw [hinv]
        rfl
      rw [E] at P
      refine ⟨P.multipliable, ?_⟩
      rw [P.tprod_eq, ← Real.le_log_iff_exp_le (by linarith)]
      have : e * Real.log Y * c ≤ e * Real.log Y * 1 := by gcongr
      linarith
    let s : Finset Nat.Primes := (primesUpTo K).subtype Nat.Prime
    have hM : maxValue K = ∏ p ∈ s, factor (optimal K) p := by
      rw [← (opt_fac hK1).tprod_eq]
      refine tprod_eq_prod fun p hp => ?_
      have : ¬ ((p : ℕ) : ℝ) < K + 1 := fun h =>
        hp (Finset.mem_subtype.2 (mem_up.2 ⟨p.2, h⟩))
      simp only [factor, optimal, if_neg this]
      simp
    have g0 : ∀ p, g 0 p = optimal K p := by
      intro p
      have : 0 < (1 - optimal K p)⁻¹ := by linarith [t_ge (ho p).1 (ho p).2]
      simp only [g, u, sub_zero, one_mul, zero_mul, add_zero, Real.exp_neg, Real.exp_log this,
        inv_inv, sub_sub_cancel]
    have hT : Tendsto (fun e => ∏ p ∈ s, factor (g e) p) (𝓝 0) (𝓝 (maxValue K)) := by
      rw [hM]
      refine tendsto_finsetProd _ fun p _ => ?_
      have hne : 1 - g 0 p * ((p : ℕ) : ℝ)⁻¹ ≠ 0 := by
        intro h
        have := (fac_bd ho p).1
        rw [g0] at h
        unfold factor at this
        rw [h] at this
        norm_num at this
      have hcont : ContinuousAt (fun e => factor (g e) p) 0 := by
        unfold factor
        refine ContinuousAt.inv₀ ?_ hne
        simp only [g, u]
        fun_prop
      have := hcont.tendsto
      have e : factor (g 0) p = factor (optimal K) p := by
        unfold factor; rw [g0]
      rwa [e] at this
    refine le_of_tendsto (hT.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with e he
    have hi : ∀ p, g e p ∈ Set.Ico (0 : ℝ) 1 := fun p =>
      ⟨(hg e he.1 he.2 p).1.le, (hg e he.1 he.2 p).2⟩
    have hFe := hF e he.1 he.2
    exact (fin_le (fun p => (fac_bd hi p).1) (fac_mult hi hFe.1) s).trans
      (hb ⟨g e, hg e he.1 he.2, hFe, rfl⟩)

lemma not_att {Y K : ℝ} (hK : IsLevel Y K) :
    ¬ ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
          ∏' p, factor f p = maxValue K := by
  rintro ⟨f, hf, hF, he⟩
  have h := (upper hK (fun p => ⟨(hf p).1.le, (hf p).2⟩) hF).2.2 he
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes ⌈K + 1⌉₊
  have h1 := (hf ⟨q, hqp⟩).1
  have h2 : ¬ ((q : ℕ) : ℝ) < K + 1 := not_lt.2 (Nat.ceil_le.1 hq)
  rw [h] at h1
  simp only [optimal] at h1
  rw [if_neg h2] at h1
  exact lt_irrefl _ h1

end OMA.P_mo_266008_c2

open OMA.P_mo_266008_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_266008_c2.main := by
  intro Y hY
  refine ⟨level_unique hY, fun K hK => ⟨⟨opt_mem hK.1, ⟨(opt_prod hK).multipliable,
    (opt_prod hK).tprod_eq.le⟩, (opt_fac hK.1).tprod_eq⟩, fun f hf hF => upper hK hf hF,
    lub hY hK, not_att hK⟩⟩
