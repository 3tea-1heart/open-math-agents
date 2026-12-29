import OMAStatements.S_mo_272443

section

open Filter Finset OMA.S_mo_272443
open scoped Topology

theorem tendsto_rearranged {a : ℕ → ℝ} {S : Set ℕ} {σ : ℕ ≃ ℕ} {L : ℝ}
    (hfix : ∀ n ∉ S, σ n = n) (hs : Summable (S.indicator a))
    (hL : Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 L)) :
    Tendsto (fun N => ∑ n ∈ range N, a (σ n)) atTop (𝓝 L) := by
  have h : HasSum (fun n => a (σ n) - a n) 0 := by
    have hd := (σ.hasSum_iff.2 hs.hasSum).sub hs.hasSum
    rw [sub_self] at hd
    refine hd.congr_fun fun n => ?_
    by_cases hn : n ∈ S
    · have hσ : σ n ∈ S := by_contra fun h => h (by rwa [σ.injective (hfix _ h)])
      simp [hn, hσ]
    · simp [hn, hfix _ hn]
  simpa using h.tendsto_sum_nat.add hL

theorem summable_of_preserve {a : ℕ → ℝ} {S : Set ℕ} {L : ℝ}
    (hL : Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 L)) (ha : Tendsto a atTop (𝓝 0))
    (H : ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → OrderedTranspositions σ →
      (∀ n ∉ S, σ n = n) → Tendsto (fun N => ∑ n ∈ range N, a (σ n)) atTop (𝓝 L)) :
    Summable (S.indicator a) := by
  classical
  by_contra hn
  have hS : S.Infinite := fun hs =>
    hn (summable_of_hasFiniteSupport (hs.subset Set.support_indicator_subset))
  rw [summable_iff_vanishing_norm] at hn
  push Not at hn
  obtain ⟨ε, hε, h⟩ := hn
  have block (lo : ℕ) : ∃ mid hi, ∃ f : ℕ → ℕ, lo ≤ mid ∧ mid < hi ∧ Function.Involutive f ∧
      OrderedTranspositions f ∧ (∀ x ∉ S, f x = x) ∧
      (∀ x, lo ≤ x ∧ x < hi → lo ≤ f x ∧ f x < hi) ∧
      ε / 2 ≤ ‖∑ x ∈ Ico lo mid, (a x - a (f x))‖ := by
    obtain ⟨t, ht, hmass⟩ := h (range lo)
    rw [sum_indicator_eq_sum_filter] at hmass
    have hP (x) (hx : x ∈ t.filter (· ∈ S)) : lo ≤ x ∧ x ∈ S := by
      rw [mem_filter] at hx
      exact ⟨by simpa using disjoint_left.1 ht hx.1, hx.2⟩
    generalize t.filter (· ∈ S) = P at hmass hP
    obtain ⟨m, hm⟩ := P.exists_nat_subset_range
    have hPm (x) (hx : x ∈ P) : x < lo + m := (mem_range.1 (hm hx)).trans_le (by omega)
    obtain ⟨Q, hQ, hcard⟩ := (Nat.frequently_atTop_iff_infinite.1
      ((Nat.frequently_atTop_iff_infinite.2 hS).and_eventually ((eventually_ge_atTop (lo + m)).and
        (ha.norm.eventually_lt_const (u := ε / 2 / (P.card + 1))
          (norm_zero.trans_lt (by positivity)))))).exists_subset_card_eq P.card
    obtain ⟨n, hn⟩ := Q.exists_nat_subset_range
    let e := (P.orderIsoOfFin rfl).symm.trans (Q.orderIsoOfFin hcard)
    let f (x : ℕ) : ℕ := if hx : x ∈ P then e ⟨x, hx⟩ else if hx : x ∈ Q then e.symm ⟨x, hx⟩ else x
    have fP (x) (hx : x ∈ P) : f x = e ⟨x, hx⟩ := dif_pos hx
    have f0 (x) (hp : x ∉ P) (hq : x ∉ Q) : f x = x := (dif_neg hp).trans (dif_neg hq)
    have fQ (x) (hx : x ∈ Q) : f x = e.symm ⟨x, hx⟩ :=
      (dif_neg fun hp => ((hQ hx).2.1.trans_lt (hPm x hp)).false).trans (dif_pos hx)
    have hinv : Function.Involutive f := fun x => by
      by_cases hp : x ∈ P
      · rw [fP x hp, fQ _ (e _).2]; simp
      by_cases hq : x ∈ Q
      · rw [fQ x hq, fP _ (e.symm _).2]; simp
      · rw [f0 x hp hq, f0 x hp hq]
    refine ⟨lo + m, lo + m + n + 1, f, by omega, by omega, hinv, fun i j hij hi hj => ?_,
      fun x hx => f0 x (fun h => hx (hP x h).2) (fun h => hx (hQ h).1), fun x hx => ?_, ?_⟩
    · have up (x) (hx : x < f x) : x ∈ P := by
        by_contra hp
        by_cases hq : x ∈ Q
        · rw [fQ x hq] at hx
          have := hPm _ (e.symm ⟨x, hq⟩).2
          have := (hQ hq).2.1
          omega
        · rw [f0 x hp hq] at hx
          omega
      rw [fP i (up i hi), fP j (up j hj)]
      exact e.strictMono (a := ⟨i, up i hi⟩) (b := ⟨j, up j hj⟩) hij
    · by_cases hf : f x = x
      · rwa [hf]
      have hbox : f x ∈ P ∨ f x ∈ Q := by
        by_contra! h'
        exact hf ((f0 _ h'.1 h'.2).symm.trans (hinv x))
      rcases hbox with h' | h'
      · have := hP _ h'
        have := hPm _ h'
        omega
      · have := (hQ h').2.1
        have := mem_range.1 (hn h')
        omega
    · have e1 : ∑ x ∈ Ico lo (lo + m), (a x - a (f x)) = ∑ x ∈ P, (a x - a (f x)) :=
        (sum_subset (fun x hx => mem_Ico.2 ⟨(hP x hx).1, hPm x hx⟩) fun x hx hp => by
          rw [f0 x hp fun hq => ((hQ hq).2.1.trans_lt (mem_Ico.1 hx).2).false, sub_self]).symm
      have e2 : ‖∑ x ∈ P, a (f x)‖ ≤ ∑ x ∈ P, ε / 2 / (P.card + 1) :=
        norm_sum_le_of_le P fun x hx => by
          rw [fP x hx]; exact (hQ (e _).2).2.2.le
      have e3 : (P.card : ℝ) * (ε / 2 / (P.card + 1)) ≤ ε / 2 := by
        rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith
      rw [sum_const, nsmul_eq_mul] at e2
      rw [e1, sum_sub_distrib]
      linarith [norm_sub_norm_le (∑ x ∈ P, a x) (∑ x ∈ P, a (f x))]
  choose mid hi f hlm hmh hinv hord hfix hstay hgap using block
  let cuts : ℕ → ℕ := Nat.rec 0 fun _ m => hi m
  have hc : StrictMono cuts := strictMono_nat_of_lt_succ fun _ => (hlm _).trans_lt (hmh _)
  have hk (x : ℕ) : ∃ n, x < cuts (n + 1) := ⟨x, hc.id_le (x + 1)⟩
  let k x := Nat.find (hk x)
  let σ x := f (cuts (k x)) x
  have keq (n x : ℕ) (h : cuts n ≤ x ∧ x < cuts (n + 1)) : k x = n :=
    (Nat.find_eq_iff _).2 ⟨h.2, fun m hm h' => (h'.trans_le ((hc.monotone hm).trans h.1)).false⟩
  have blk (x : ℕ) : cuts (k x) ≤ x ∧ x < cuts (k x + 1) := by
    refine ⟨?_, Nat.find_spec (hk x)⟩
    rcases h : k x with _ | m
    · exact Nat.zero_le _
    · exact not_lt.1 (Nat.find_min (hk x) (h.ge : m < k x))
  have hmap (x : ℕ) : cuts (k x) ≤ σ x ∧ σ x < cuts (k x + 1) := hstay _ _ (blk x)
  have hσ : Function.Involutive σ := fun x =>
    (congrArg (fun m => f (cuts m) (σ x)) (keq _ _ (hmap x))).trans (hinv _ x)
  have hlim := hL.sub (H (hσ.toPerm σ) hσ (fun i j hij hi' hj' => by
    rcases (Nat.find_mono fun n (h : j < cuts (n + 1)) => hij.trans h : k i ≤ k j).lt_or_eq with h | h
    · exact (hmap i).2.trans_le ((hc.monotone h).trans (hmap j).1)
    · have e : σ j = f (cuts (k i)) j := congrArg (fun m => f (cuts m) j) h.symm
      exact (hord _ i j hij hi' (hj'.trans_eq e)).trans_eq e.symm) fun x hx => hfix _ x hx)
  simp only [← sum_sub_distrib, sub_self] at hlim
  have key (n : ℕ) : ε / 2 ≤ ‖∑ x ∈ range (mid (cuts n)), (a x - a (σ x))‖ := by
    have h0 : ∑ x ∈ range (cuts n), (a x - a (σ x)) = 0 := by
      refine sum_involution (fun x _ => σ x) (fun x _ => by simp [hσ x])
        (fun x _ h e => h (by rw [e, sub_self])) (fun x hx => ?_) fun x _ => hσ x
      rw [mem_range] at hx ⊢
      exact (hmap x).2.trans_le (hc.monotone (hc.lt_iff_lt.1 ((blk x).1.trans_lt hx)))
    rw [← sum_range_add_sum_Ico _ (hlm _), h0, zero_add]
    refine (hgap _).trans_eq (congrArg _ (sum_congr rfl fun x hx => ?_))
    rw [mem_Ico] at hx
    simp only [σ, keq n x ⟨hx.1, hx.2.trans (hmh _)⟩]
  linarith [(ge_of_tendsto' (hlim.comp (tendsto_atTop_mono (fun n => (hc.id_le n).trans (hlm _))
    tendsto_id)).norm key).trans_eq norm_zero]

theorem OMA.solution : type_of% @OMA.S_mo_272443.main := by
  intro I
  constructor
  · intro h w hw hnull hdiv
    by_contra! hS
    let s : ℕ → ℝ := Nat.rec 0 fun n x => if 0 ≤ x then x - w n else x + w n
    let a n := s (n + 1) - s n
    have hnorm (n : ℕ) : ‖a n‖ = w n := by
      dsimp only [a, s]
      split_ifs <;> simp [abs_of_nonneg (hw n)]
    have hlim : Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 0) := by
      simp only [a, sum_range_sub, show s 0 = 0 from rfl, sub_zero]
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hnull.eventually_le_const (half_pos hε))
      have key (n) (hn : N ≤ n) : |s n| ≤ max (|s N| - ∑ i ∈ Ico N n, w i) (ε / 2) := by
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have h1 : |s (n + 1)| = |(|s n| - w n)| := by
            dsimp only [s]
            split_ifs with h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg (not_le.1 h), ← neg_add', abs_neg]
          rw [h1, sum_Ico_succ_top hn]
          have := hN n hn
          refine abs_sub_le_iff.2 ⟨?_, le_max_of_le_right (by linarith [abs_nonneg (s n)])⟩
          rcases le_max_iff.1 ih with h | h
          · exact le_max_of_le_left (by linarith)
          · exact le_max_of_le_right (by linarith [hw n])
      filter_upwards [eventually_ge_atTop N,
        ((not_summable_iff_tendsto_nat_atTop_of_nonneg hw).1 hdiv).eventually_ge_atTop
          (|s N| + ∑ i ∈ range N, w i)] with n hn hm
      rw [← sum_range_add_sum_Ico w hn] at hm
      rw [Real.dist_0_eq_abs]
      exact (key n hn).trans_lt (max_lt (by linarith) (half_lt_self hε))
    have ha : Tendsto a atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [hnorm])
    have habs (S : Set ℕ) (hSi : S ∈ I) : Summable (S.indicator a) :=
      .of_norm ((hS S hSi).congr fun n => by simp [norm_indicator_eq_indicator_norm, hnorm])
    have hall := h a 0 hlim fun S hSi σ _ _ hfix => tendsto_rearranged hfix (habs S hSi) hlim
    apply hdiv
    have := summable_of_preserve (S := Set.univ) hlim ha fun σ _ _ _ => hall σ
    simpa [hnorm] using this.norm
  · intro h a L hlim ht σ
    have ha : Tendsto a atTop (𝓝 0) := by
      simpa [sum_range_succ] using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
    have habs : Summable a := by
      by_contra hn
      obtain ⟨S, hSi, hbad⟩ := h _ (fun n => norm_nonneg (a n)) (by simpa using ha.norm)
        (mt Summable.of_norm hn)
      exact hbad ((summable_of_preserve hlim ha (ht S hSi)).norm.congr
        (norm_indicator_eq_indicator_norm a))
    exact tendsto_rearranged (S := Set.univ) (by simp) (by simpa) hlim

end
