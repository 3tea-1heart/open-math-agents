import OMAStatements.S_mo_282953_c2

namespace OMA.P_mo_282953_c2
open OMA.S_mo_282953_c2 Finset

/-- auxiliary partial sums -/
def T (f : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j ∈ range n, (f (j + 1) + f j)

def row (u : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun _ => u 0
  | m + 1 => fun n => u (m + 1) - T (row u m) (m + 1) + T (row u m) n

lemma part1 (u : ℕ → ℂ) : ∃ D : ℕ → ℕ → ℂ,
    (∀ m n, D (m + 1) (n + 1) = D m (n + 1) + D m n + D (m + 1) n) ∧ ∀ n, u n = D n n := by
  refine ⟨row u, fun m n => ?_, fun n => ?_⟩
  · simp only [row, T, sum_range_succ _ n]; ring
  · cases n <;> simp [row]

lemma fact_prec : IsPRecursive (fun n => (n.factorial : ℂ)) := by
  refine ⟨1, fun i => if i = 0 then -(Polynomial.X + 1) else 1, by simp, fun n => ?_⟩
  simp [sum_range_succ, Nat.factorial_succ]
  ring

/-- the greedy walk -/
lemma walk {d : ℕ} (H : Finset (Fin d → ℤ)) (s : Fin d → ℤ)
    (wf : WellFounded (fun m n : Fin d → ℤ => s ≤ n ∧ ∃ h ∈ H, m = n - h))
    (t : (Fin d → ℤ) → ℝ) (ht : ∀ h ∈ H, 0 ≤ t h) (hsum : ∑ h ∈ H, t h = 1)
    (hneg : ∀ i, ∑ h ∈ H, t h * (h i : ℝ) ≤ 0) : False := by
  classical
  -- positions
  set k : ℕ → (Fin d → ℤ) → ℕ := fun N h => ⌊(N : ℝ) * t h⌋₊ with hk
  set B : ℤ := ∑ h ∈ H, ∑ i, |h i| with hB
  -- any partial position is bounded below
  have key : ∀ (N : ℕ) (e : (Fin d → ℤ) → ℕ), (∀ h ∈ H, k N h ≤ e h ∧ e h ≤ k (N + 1) h) →
      s ≤ (s + fun _ => 2 * B) - ∑ h ∈ H, (e h : ℤ) • h := by
    intro N e he i
    have h1 : ∑ h ∈ H, (e h : ℝ) * (h i : ℝ) ≤ 2 * (B : ℝ) := by
      have h2 : ∀ h ∈ H, (e h : ℝ) * (h i : ℝ) ≤ N * (t h * (h i : ℝ)) + 2 * |(h i : ℝ)| := by
        intro h hh
        obtain ⟨a, b⟩ := he h hh
        have a1 : (N : ℝ) * t h - 1 < k N h := Nat.sub_one_lt_floor _
        have b1 : (k (N + 1) h : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * t h :=
          Nat.floor_le (mul_nonneg (by positivity) (ht h hh))
        have a2 : (k N h : ℝ) ≤ e h := by exact_mod_cast a
        have b2 : (e h : ℝ) ≤ k (N + 1) h := by exact_mod_cast b
        have t1 : t h ≤ 1 := by rw [← hsum]; exact single_le_sum ht hh
        push_cast at b1
        have c : |(e h : ℝ) - N * t h| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
        have := abs_mul ((e h : ℝ) - N * t h) (h i)
        have := le_abs_self (((e h : ℝ) - N * t h) * (h i))
        nlinarith [abs_nonneg (h i : ℝ)]
      have h3 := sum_le_sum h2
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h3
      have h4 : ∑ h ∈ H, |(h i : ℝ)| ≤ (B : ℝ) := by
        rw [hB]; push_cast
        exact sum_le_sum fun h _ =>
          single_le_sum (f := fun i => |(h i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (neg_nonneg.2 (hneg i))
      linarith
    have h5 : ∑ h ∈ H, (e h : ℤ) * (h i) ≤ 2 * B := by exact_mod_cast h1
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  -- no accessible position
  have main : ∀ x : Fin d → ℤ, ∀ (N : ℕ) (e : (Fin d → ℤ) → ℕ),
      (∀ h ∈ H, k N h ≤ e h ∧ e h ≤ k (N + 1) h) →
      x = (s + fun _ => 2 * B) - ∑ h ∈ H, (e h : ℤ) • h → False := by
    intro x
    induction x using wf.induction with
    | _ x ih =>
      intro N e he hx
      -- find a later block with a strict step
      obtain ⟨h0, hh0, hpos⟩ : ∃ h ∈ H, 0 < t h := by
        by_contra hcon
        push Not at hcon
        have := sum_nonpos hcon
        linarith
      have mono : ∀ h ∈ H, Monotone (fun N => k N h) := fun h hh a b hab =>
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (ht h hh))
      have hex : ∃ M, N ≤ M ∧ ∃ h ∈ H, e h < k (M + 1) h := by
        obtain ⟨M, hM⟩ := exists_nat_gt (((e h0 : ℝ) + 1) / t h0)
        refine ⟨max N M, le_max_left _ _, h0, hh0, ?_⟩
        refine lt_of_lt_of_le ?_ (mono h0 hh0 (show M ≤ max N M + 1 by omega))
        rw [div_lt_iff₀ hpos] at hM
        exact Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact hM.le))
      obtain ⟨⟨hNM, h, hh, hlt⟩, hmin⟩ := And.intro (Nat.find_spec hex) (fun m => Nat.find_min hex (m := m))
      set M := Nat.find hex
      have he' : ∀ g ∈ H, k M g ≤ e g ∧ e g ≤ k (M + 1) g := by
        intro g hg
        refine ⟨?_, (he g hg).2.trans (mono g hg (by omega))⟩
        rcases Nat.eq_or_lt_of_le hNM with h1 | h1
        · rw [← h1]; exact (he g hg).1
        · by_contra hcon
          push Not at hcon
          exact hmin (M - 1) (by omega) ⟨by omega, g, hg, by rwa [Nat.sub_add_cancel (by omega)]⟩
      refine ih (x - h) ⟨hx ▸ key N e he, h, hh, rfl⟩ M (Function.update e h (e h + 1)) ?_ ?_
      · intro g hg
        by_cases hgh : g = h
        · subst hgh; simp only [Function.update_self]
          have := he' g hg
          omega
        · rw [Function.update_of_ne hgh]; exact he' g hg
      · have : ∑ g ∈ H, ((Function.update e h (e h + 1) g : ℕ) : ℤ) • g
            = ∑ g ∈ H, (e g : ℤ) • g + h := by
          rw [← add_sum_erase _ _ hh, ← add_sum_erase _ (fun g => (e g : ℤ) • g) hh]
          rw [sum_congr rfl (g := fun g => (e g : ℤ) • g)]
          · simp only [Function.update_self]; push_cast; rw [add_smul, one_smul]; abel
          · intro g hg
            rw [Function.update_of_ne (ne_of_mem_erase hg)]
        rw [this, hx]; abel
  exact main _ 0 (k 0) (fun h hh => ⟨le_rfl, Nat.floor_mono
    (mul_le_mul_of_nonneg_right (by simp) (ht h hh))⟩) rfl

lemma weight {d : ℕ} (H : Finset (Fin d → ℤ)) (s : Fin d → ℤ)
    (wf : WellFounded (fun m n : Fin d → ℤ => s ≤ n ∧ ∃ h ∈ H, m = n - h)) :
    ∃ (w : Fin d → ℝ) (ε : ℝ), 0 < ε ∧ (∀ i, 0 ≤ w i) ∧ ∀ h ∈ H, ε ≤ ∑ i, w i * (h i : ℝ) := by
  classical
  set φ : (Fin d → ℤ) → (Fin d → ℝ) := fun h i => (h i : ℝ) with hφ
  have hc : IsCompact (convexHull ℝ (φ '' (H : Set (Fin d → ℤ)))) :=
    (H.finite_toSet.image φ).isCompact_convexHull (𝕜 := ℝ)
  have hdis : Disjoint (convexHull ℝ (φ '' (H : Set (Fin d → ℤ)))) (Set.Iic (0 : Fin d → ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx hx0
    rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
    obtain ⟨t, ht, hs, hxe⟩ := hx
    have inj : Set.InjOn φ H := fun a _ b _ hab => by
      ext i; have := congrFun hab i; simpa [hφ] using this
    rw [sum_image inj] at hs hxe
    refine walk H s wf (fun h => t (φ h)) (fun h hh => ht _ (mem_image_of_mem _ hh)) hs ?_
    intro i
    have := hx0 i
    rw [← hxe] at this
    simpa [Finset.sum_apply, hφ] using this
  obtain ⟨f, u, v, h1, huv, h2⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) hc
    (convex_Iic (0 : Fin d → ℝ)) isClosed_Iic hdis
  have hv : v < 0 := by simpa using h2 0 (by simp)
  have hf : ∀ x : Fin d → ℝ, f x = ∑ i, x i * f (Pi.single i 1) := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum]
  refine ⟨fun i => - f (Pi.single i 1), -v, by linarith, fun i => ?_, fun h hh => ?_⟩
  · by_contra hcon
    push Not at hcon
    have hp : 0 < f (Pi.single i 1) := by linarith
    have := h2 ((v / f (Pi.single i 1)) • Pi.single i 1) (by
      intro j
      have : v / f (Pi.single i 1) ≤ 0 := (div_neg_of_neg_of_pos hv hp).le
      by_cases hj : j = i
      · subst hj; simpa using this
      · simp [hj])
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at this
    exact lt_irrefl _ this
  · have := h1 (φ h) (subset_convexHull ℝ _ ⟨h, hh, rfl⟩)
    rw [hf] at this
    have e : ∑ i, -f (Pi.single i 1) * (h i : ℝ) = -∑ i, φ h i * f (Pi.single i 1) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by simp only [hφ]; ring
    rw [e]; linarith

lemma growth {d : ℕ} (H : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (s : Fin d → ℤ)
    (D : (Fin d → ℤ) → ℂ) (hD : IsConstCoeffRec H c s D) (hb : ExpBoundary s D) :
    ∃ A Q : ℝ, ∃ N0 : ℕ, 0 ≤ A ∧ 0 ≤ Q ∧ ∀ n : ℕ, N0 ≤ n → ‖D (fun _ => (n : ℤ))‖ ≤ A * Q ^ n := by
  classical
  obtain ⟨wf, hrec⟩ := hD
  obtain ⟨C0, K0, hb⟩ := hb
  obtain ⟨w, ε, hε, hw, hwH⟩ := weight H s wf
  set C := |C0|
  set K := max |K0| 1
  have hK : 1 ≤ K := le_max_right _ _
  have hC : 0 ≤ C := abs_nonneg _
  have hb' : ∀ n, ¬ s ≤ n → ‖D n‖ ≤ C * K ^ (∑ i, (n i).natAbs) := by
    intro n hn
    refine (hb n hn).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _) hC
  set L : ℕ := ∑ h ∈ H, ∑ i, (h i).natAbs
  set M : ℝ := max ((∑ h ∈ H, ‖c h‖) * K ^ L) 1
  have hM : 1 ≤ M := le_max_right _ _
  have key : ∀ k : ℕ, ∀ n, s ≤ n → ∑ i, w i * ((n i : ℝ) - s i) < k * ε →
      ‖D n‖ ≤ C * K ^ (∑ i, (n i).natAbs) * M ^ k := by
    intro k
    induction k with
    | zero =>
      intro n hn hlt
      have : 0 ≤ ∑ i, w i * ((n i : ℝ) - s i) := sum_nonneg fun i _ =>
        mul_nonneg (hw i) (by have := hn i; exact sub_nonneg.2 (by exact_mod_cast this))
      simp at hlt; linarith
    | succ k ih =>
      intro n hn hlt
      rw [hrec n hn]
      have step : ∀ h ∈ H, ‖c h * D (n - h)‖ ≤
          ‖c h‖ * (C * K ^ (∑ i, (n i).natAbs) * K ^ L * M ^ k) := by
        intro h hh
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hl : ∑ i, ((n - h) i).natAbs ≤ ∑ i, (n i).natAbs + L := by
          have h1 : ∑ i, (h i).natAbs ≤ L :=
            single_le_sum (f := fun h : Fin d → ℤ => ∑ i, (h i).natAbs) (fun _ _ => Nat.zero_le _) hh
          have h2 : ∑ i, ((n - h) i).natAbs ≤ ∑ i, ((n i).natAbs + (h i).natAbs) :=
            sum_le_sum fun i _ => by simp only [Pi.sub_apply]; omega
          rw [sum_add_distrib] at h2; omega
        have hp : C * K ^ (∑ i, ((n - h) i).natAbs) ≤ C * K ^ (∑ i, (n i).natAbs) * K ^ L := by
          rw [mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hl) hC
        have hMk : 1 ≤ M ^ k := one_le_pow₀ hM
        have hq : 0 ≤ C * K ^ (∑ i, (n i).natAbs) * K ^ L := by positivity
        by_cases hs : s ≤ n - h
        · refine (ih _ hs ?_).trans (mul_le_mul_of_nonneg_right hp (by positivity))
          have h1 := hwH h hh
          have h2 : ∑ i, w i * (((n - h) i : ℤ) - (s i : ℝ)) =
              ∑ i, w i * ((n i : ℝ) - s i) - ∑ i, w i * (h i : ℝ) := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; push_cast; ring
          rw [h2]; push_cast at hlt; linarith
        · exact (hb' _ hs).trans (hp.trans (le_mul_of_one_le_right hq hMk))
      refine (norm_sum_le _ _).trans ((sum_le_sum step).trans ?_)
      rw [← sum_mul]
      have h1 : (∑ h ∈ H, ‖c h‖) * K ^ L ≤ M := le_max_left _ _
      calc _ = (C * K ^ (∑ i, (n i).natAbs) * M ^ k) * ((∑ h ∈ H, ‖c h‖) * K ^ L) := by ring
        _ ≤ (C * K ^ (∑ i, (n i).natAbs) * M ^ k) * M :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  -- linear bound for the number of steps on the diagonal
  obtain ⟨a, ha⟩ := exists_nat_gt ((∑ i, w i) / ε)
  obtain ⟨b, hb2⟩ := exists_nat_gt ((-∑ i, w i * (s i : ℝ)) / ε)
  rw [div_lt_iff₀ hε] at ha hb2
  refine ⟨C * M ^ b, K ^ d * M ^ a, ∑ i, (s i).natAbs, by positivity, by positivity, fun n hn => ?_⟩
  have hs : s ≤ fun _ => (n : ℤ) := by
    intro i
    have := single_le_sum (f := fun i => (s i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only at this ⊢
    omega
  refine (key (a * n + b) _ hs ?_).trans (le_of_eq ?_)
  · have : ∑ i, w i * (((n : ℤ) : ℝ) - s i) = n * ∑ i, w i + -∑ i, w i * (s i : ℝ) := by
      rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by push_cast; ring
    rw [this]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg (α := ℝ) n)]
  · simp only [Int.natAbs_natCast, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

lemma part2 : ¬ ∀ u : ℕ → ℂ, IsPRecursive u → IsDiagonal u := by
  intro hall
  obtain ⟨d, H, c, s, D, hD, hb, hu⟩ := hall _ fact_prec
  obtain ⟨A, Q, N0, hA, hQ, hg⟩ := growth H c s D hD hb
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop Q).const_mul A
  rw [mul_zero] at hlim
  obtain ⟨n, hn, hn0⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (Filter.eventually_ge_atTop N0)).exists
  have h1 := hg n hn0
  rw [← hu n] at h1
  have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  simp only [Complex.norm_natCast] at h1
  rw [← mul_div_assoc, div_lt_one h2] at hn
  linarith

end OMA.P_mo_282953_c2

theorem OMA.solution : type_of% @OMA.S_mo_282953_c2.main :=
  ⟨OMA.P_mo_282953_c2.part1, OMA.P_mo_282953_c2.part2⟩
