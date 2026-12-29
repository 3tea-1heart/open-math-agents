import OMAStatements.S_mo_392342_c2

namespace OMA.P_mo_392342_c2
open OMA.S_mo_392342_c2

/-- average over a finite type -/
noncomputable def E {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

section
variable {α β : Type} [Fintype α] [Fintype β]

lemma E_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : E f ≤ E g := by
  unfold E; gcongr; exact h _

lemma E_add (f g : α → ℝ) : E (fun a => f a + g a) = E f + E g := by
  unfold E; rw [Finset.sum_add_distrib, mul_add]

lemma E_mul (c : ℝ) (f : α → ℝ) : E (fun a => c * f a) = c * E f := by
  unfold E; rw [← Finset.mul_sum]; ring

lemma E_const [Nonempty α] (c : ℝ) : E (fun _ : α => c) = c := by
  unfold E; simp

lemma E_equiv (e : α ≃ β) (f : β → ℝ) : E (fun a => f (e a)) = E f := by
  unfold E; rw [Equiv.sum_comp e f, Fintype.card_congr e]

lemma E_comm (f : α → β → ℝ) : E (fun a => E (f a)) = E (fun b => E (fun a => f a b)) := by
  unfold E; simp only [← Finset.mul_sum]; rw [Finset.sum_comm]; ring

lemma E_cons {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    E f = E (fun a : α => E (fun g : Fin n → α => f (Fin.cons a g))) := by
  unfold E
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => α)) f, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fin.consEquiv]
  push_cast
  rw [pow_succ, mul_inv]
  simp
  ring

lemma E_bool (f : Bool → ℝ) : E f = (f true + f false) / 2 := by
  unfold E; simp; ring

lemma E_jensen [Nonempty α] {F : ℝ → ℝ} (hF : ConvexOn ℝ Set.univ F) (f : α → ℝ) :
    F (E f) ≤ E (fun a => F (f a)) := by
  have h := hF.map_sum_le (t := Finset.univ) (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity) (by simp) (fun _ _ => Set.mem_univ _)
  simpa [E, Finset.mul_sum] using h
end

/-- linear form -/
noncomputable def L {d : ℕ} (ε : Fin d → Bool) (x : Fin d → ℝ) : ℝ := ∑ k, sgn (ε k) * x k

lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]

def flip (d : ℕ) : (Fin d → Bool) ≃ (Fin d → Bool) :=
  ⟨fun ε k => !(ε k), fun ε k => !(ε k), fun ε => by simp, fun ε => by simp⟩

lemma L_flip {d : ℕ} (ε : Fin d → Bool) (x : Fin d → ℝ) : L (flip d ε) x = - L ε x := by
  simp [L, flip, sgn_not]

lemma L_sub {d : ℕ} (ε : Fin d → Bool) (x y : Fin d → ℝ) :
    L ε (fun k => x k - y k) = L ε x - L ε y := by
  simp [L, mul_sub]

lemma moments : ∀ (d : ℕ) (x : Fin d → ℝ),
    E (fun ε => L ε x ^ 2) = ∑ k, x k ^ 2 ∧ E (fun ε => L ε x ^ 4) ≤ 3 * (∑ k, x k ^ 2) ^ 2
  | 0, x => by simp [L, E]
  | d + 1, x => by
    obtain ⟨h2, h4⟩ := moments d (fun k => x k.succ)
    have hL : ∀ (b : Bool) (g : Fin d → Bool), L (Fin.cons b g : Fin (d + 1) → Bool) x =
        sgn b * x 0 + L g (fun k => x k.succ) := by
      intro b g; simp [L, Fin.sum_univ_succ]
    rw [E_cons, E_cons, E_comm, E_comm (fun a g => L (Fin.cons a g : Fin (d + 1) → Bool) x ^ 4)]
    simp only [hL, E_bool, sgn, Fin.sum_univ_succ]
    have e2 : (fun g : Fin d → Bool => (((if True then (1:ℝ) else -1) * x 0 + L g (fun k => x k.succ)) ^ 2 +
        ((if false = true then (1:ℝ) else -1) * x 0 + L g (fun k => x k.succ)) ^ 2) / 2) =
        fun g => x 0 ^ 2 + L g (fun k => x k.succ) ^ 2 := by
      funext g; simp; ring
    have e4 : (fun g : Fin d → Bool => (((if True then (1:ℝ) else -1) * x 0 + L g (fun k => x k.succ)) ^ 4 +
        ((if false = true then (1:ℝ) else -1) * x 0 + L g (fun k => x k.succ)) ^ 4) / 2) =
        fun g => (x 0 ^ 4 + 6 * x 0 ^ 2 * L g (fun k => x k.succ) ^ 2) + L g (fun k => x k.succ) ^ 4 := by
      funext g; simp; ring
    rw [e2, e4, E_add, E_add, E_add, E_const, E_const, E_mul, h2]
    refine ⟨rfl, ?_⟩
    nlinarith [sq_nonneg (x 0 ^ 2)]

lemma khintchine {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ E (fun ε => √3 * |L ε (fun k => x k)|) := by
  obtain ⟨h2, h4⟩ := moments d (fun k => x k)
  have hn : ∑ k, x k ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [hn] at h2 h4
  rcases (norm_nonneg x).eq_or_lt with h | hs
  · rw [← h]
    have := E_mono (α := Fin d → Bool) (f := fun _ => 0) (g := fun ε => √3 * |L ε (fun k => x k)|)
      (fun _ => by positivity)
    rwa [E_const] at this
  · set σ := ‖x‖
    have h3 : √3 ^ 2 = 3 := by norm_num
    have hp : 0 < √3 := by positivity
    -- pointwise
    have key : ∀ y : ℝ, 0 ≤ y → 9 * σ ^ 2 * y ^ 2 + (-1) * y ^ 4 ≤ 6 * σ ^ 3 * (√3 * y) := by
      intro y hy
      have : 0 ≤ y * (y - √3 * σ) ^ 2 * (y + 2 * √3 * σ) := by positivity
      have e : y * (y - √3 * σ) ^ 2 * (y + 2 * √3 * σ) =
        y ^ 4 - 3 * √3 ^ 2 * σ ^ 2 * y ^ 2 + 2 * √3 ^ 2 * √3 * σ ^ 3 * y := by ring
      rw [e, h3] at this
      linarith
    have := E_mono (α := Fin d → Bool)
      (f := fun ε => 9 * σ ^ 2 * L ε (fun k => x k) ^ 2 + (-1) * L ε (fun k => x k) ^ 4)
      (g := fun ε => 6 * σ ^ 3 * (√3 * |L ε (fun k => x k)|))
      (fun ε => by
        have := key |L ε (fun k => x k)| (abs_nonneg _)
        rwa [sq_abs, (by decide : Even 4).pow_abs] at this)
    rw [E_add, E_mul, E_mul, E_mul, h2] at this
    have h6 : 6 * σ ^ 3 * σ ≤ 6 * σ ^ 3 * E (fun ε => √3 * |L ε (fun k => x k)|) := by nlinarith
    exact le_of_mul_le_mul_left h6 (by positivity)

lemma two_point {F : ℝ → ℝ} (hm : Monotone F) (hF : ConvexOn ℝ Set.univ F) {A B P Q : ℝ}
    (hA : A ≤ P) (hB : B ≤ P) (hs : A + B ≤ P + Q) : F A + F B ≤ F P + F Q := by
  have hQ : F (A + B - P) ≤ F Q := hm (by linarith)
  rcases (show A + B - P ≤ P by linarith).eq_or_lt with h | h
  · have h1 : A = P := by linarith
    have h2 : B = P := by linarith
    have h3 : A + B - P = P := h
    rw [h3] at hQ; rw [h1, h2]; linarith
  · have hd : 0 < P - (A + B - P) := by linarith
    set R := A + B - P with hR
    have a1 : 0 ≤ (A - R) / (P - R) := div_nonneg (by linarith) hd.le
    have a2 : 0 ≤ (P - A) / (P - R) := div_nonneg (by linarith) hd.le
    have a3 : (A - R) / (P - R) + (P - A) / (P - R) = 1 := by field_simp; ring
    have c1 := hF.2 (Set.mem_univ P) (Set.mem_univ R) a1 a2 a3
    have c2 := hF.2 (Set.mem_univ R) (Set.mem_univ P) a1 a2 a3
    simp only [smul_eq_mul] at c1 c2
    have e1 : (A - R) / (P - R) * P + (P - A) / (P - R) * R = A := by field_simp; ring
    have e2 : (A - R) / (P - R) * R + (P - A) / (P - R) * P = B := by
      have : B = P + R - A := by linarith
      rw [this]; field_simp; ring
    rw [e1] at c1; rw [e2] at c2
    have : F A + F B ≤ ((A - R) / (P - R) + (P - A) / (P - R)) * (F P + F R) := by linarith
    rw [a3] at this; linarith

lemma abs_L_le {d : ℕ} (ε : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    |L ε (fun k => x k)| ≤ d * ‖x‖ := by
  unfold L
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ Finset.univ, |sgn (ε k) * x k| ≤ ‖x‖ := by
    intro k _
    have h1 : |sgn (ε k)| = 1 := by unfold sgn; split_ifs <;> simp
    rw [abs_mul, h1, one_mul]
    simpa using PiLp.norm_apply_le x k
  simpa using Finset.sum_le_sum this

lemma step {τ : Type} [Nonempty τ] {d : ℕ} {F : ℝ → ℝ} (hm : Monotone F)
    (hF : ConvexOn ℝ Set.univ F) (u : τ → ℝ) (s : τ → EuclideanSpace ℝ (Fin d))
    (hu : ∃ M, ∀ t, |u t| ≤ M) (hs : ∃ M, ∀ t, ‖s t‖ ≤ M)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : LipschitzWith 1 φ) (h0 : φ 0 = 0) :
    E (fun b : Bool => F (⨆ t, (u t + sgn b * φ (s t)))) ≤
      E (fun ε : Fin d → Bool => F (⨆ t, (u t + √3 * L ε (fun k => s t k)))) := by
  obtain ⟨M, hM⟩ := hu
  obtain ⟨N, hN⟩ := hs
  have hφ1 : ∀ x y, φ x - φ y ≤ ‖x - y‖ := by
    intro x y
    have := hφ.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at this
    simpa using (le_abs_self _).trans this
  set Y : (Fin d → Bool) → ℝ := fun ε => ⨆ t, (u t + √3 * L ε (fun k => s t k)) with hY
  have hb : ∀ ε, BddAbove (Set.range fun t => u t + √3 * L ε (fun k => s t k)) := by
    intro ε
    refine ⟨M + √3 * (d * N), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := (le_abs_self _).trans (hM t)
    have h2 := (le_abs_self _).trans ((abs_L_le ε (s t)).trans
      (mul_le_mul_of_nonneg_left (hN t) (Nat.cast_nonneg d)))
    dsimp only
    gcongr
  have hYt : ∀ ε t, u t + √3 * L ε (fun k => s t k) ≤ Y ε := fun ε t => le_ciSup (hb ε) t
  have hYt' : ∀ ε t, u t - √3 * L ε (fun k => s t k) ≤ Y (flip d ε) := fun ε t => by
    have := hYt (flip d ε) t
    rw [L_flip] at this; linarith
  set P := E (fun ε => max (Y ε) (Y (flip d ε))) with hP
  set Q := E (fun ε => min (Y ε) (Y (flip d ε))) with hQ
  have hPQ : P + Q = E (fun ε => Y ε + Y (flip d ε)) := by
    rw [hP, hQ, ← E_add]; simp only [max_add_min]
  have hP1 : ∀ t, u t + ‖s t‖ ≤ P := by
    intro t
    have h1 := khintchine (s t)
    have h2 := E_mono (f := fun ε => u t + √3 * |L ε (fun k => s t k)|)
      (g := fun ε => max (Y ε) (Y (flip d ε))) (fun ε => by
        rcases abs_choice (L ε (fun k => s t k)) with h | h <;> rw [h]
        · exact le_max_of_le_left (hYt ε t)
        · exact le_max_of_le_right (by linarith [hYt' ε t]))
    rw [E_add, E_const] at h2
    linarith
  have hS : ∀ t t', (u t + φ (s t)) + (u t' - φ (s t')) ≤ P + Q := by
    intro t t'
    have h1 := khintchine (s t - s t')
    have h2 := E_mono (f := fun ε => (u t + u t') + √3 * |L ε (fun k => (s t - s t') k)|)
      (g := fun ε => Y ε + Y (flip d ε)) (fun ε => by
        have e : L ε (fun k => (s t - s t') k) = L ε (fun k => s t k) - L ε (fun k => s t' k) := by
          rw [← L_sub]; rfl
        rcases abs_choice (L ε (fun k => (s t - s t') k)) with h | h <;> rw [h, e]
        · linarith [hYt ε t, hYt' ε t']
        · linarith [hYt ε t', hYt' ε t])
    rw [E_add, E_const] at h2
    rw [hPQ]
    linarith [hφ1 (s t) (s t')]
  have h01 : ∀ x, φ x ≤ ‖x‖ := fun x => by simpa [h0] using hφ1 x 0
  have h02 : ∀ x, -φ x ≤ ‖x‖ := fun x => by simpa [h0] using hφ1 0 x
  have hA : (⨆ t, (u t + φ (s t))) ≤ P := ciSup_le fun t => by linarith [hP1 t, h01 (s t)]
  have hB : (⨆ t, (u t - φ (s t))) ≤ P := ciSup_le fun t => by linarith [hP1 t, h02 (s t)]
  have hAB : (⨆ t, (u t + φ (s t))) + (⨆ t, (u t - φ (s t))) ≤ P + Q := by
    have : (⨆ t, (u t + φ (s t))) ≤ P + Q - (⨆ t, (u t - φ (s t))) := by
      refine ciSup_le fun t => ?_
      have : (⨆ t, (u t - φ (s t))) ≤ P + Q - (u t + φ (s t)) :=
        ciSup_le fun t' => by linarith [hS t t']
      linarith
    linarith
  have h1 := two_point hm hF hA hB hAB
  have h2 := E_jensen hF (fun ε => max (Y ε) (Y (flip d ε)))
  have h3 := E_jensen hF (fun ε => min (Y ε) (Y (flip d ε)))
  have h4 : E (fun ε => F (max (Y ε) (Y (flip d ε)))) + E (fun ε => F (min (Y ε) (Y (flip d ε))))
      = E (fun ε => F (Y ε)) + E (fun ε => F (Y ε)) := by
    have e := E_equiv (flip d) (fun ε => F (Y ε))
    have e2 : E (fun ε => F (Y ε)) + E (fun ε => F (Y ε)) =
        E (fun ε => F (Y ε)) + E (fun ε => F (Y (flip d ε))) := by rw [e]
    rw [e2, ← E_add, ← E_add]
    congr 1; funext ε
    rcases le_total (Y ε) (Y (flip d ε)) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  rw [E_bool]
  simp only [sgn, if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul, ← sub_eq_add_neg]
  linarith

lemma part1 {τ : Type} [Nonempty τ] {d : ℕ} {F : ℝ → ℝ} (hm : Monotone F)
    (hF : ConvexOn ℝ Set.univ F) : ∀ (n : ℕ) (u : τ → ℝ) (s : Fin n → τ → EuclideanSpace ℝ (Fin d))
    (_ : ∃ M, ∀ t, |u t| ≤ M) (_ : ∀ i, ∃ M, ∀ t, ‖s i t‖ ≤ M)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (_ : ∀ i, LipschitzWith 1 (φ i))
    (_ : ∀ i, φ i 0 = 0),
    E (fun ε : Fin n → Bool => F (⨆ t, (u t + ∑ i, sgn (ε i) * φ i (s i t)))) ≤
      E (fun ε : Fin n → Fin d → Bool => F (⨆ t, (u t + √3 * ∑ i, L (ε i) (fun k => s i t k))))
  | 0, u, s, _, _, φ, _, _ => by simp [E]
  | n + 1, u, s, hu, hs, φ, hφ, h0 => by
    have hφb : ∀ i x, |φ i x| ≤ ‖x‖ := by
      intro i x
      have := (hφ i).dist_le_mul x 0
      simpa [Real.dist_eq, h0 i] using this
    rw [E_cons, E_cons, E_comm]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have A : ∀ g : Fin n → Bool,
        E (fun b : Bool => F (⨆ t, (u t + (sgn b * φ 0 (s 0 t) + ∑ i : Fin n, sgn (g i) * φ i.succ (s i.succ t))))) ≤
        E (fun η : Fin d → Bool => F (⨆ t, ((u t + √3 * L η (fun k => s 0 t k)) +
          ∑ i : Fin n, sgn (g i) * φ i.succ (s i.succ t)))) := by
      intro g
      have hb : ∃ M, ∀ t, |u t + ∑ i : Fin n, sgn (g i) * φ i.succ (s i.succ t)| ≤ M := by
        obtain ⟨M, hM⟩ := hu
        choose N hN using hs
        refine ⟨M + ∑ i : Fin n, N i.succ, fun t => (abs_add_le _ _).trans (add_le_add (hM t) ?_)⟩
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h1 : |sgn (g i)| = 1 := by unfold sgn; split_ifs <;> simp
        rw [abs_mul, h1, one_mul]
        exact (hφb _ _).trans (hN _ t)
      have := step hm hF (fun t => u t + ∑ i : Fin n, sgn (g i) * φ i.succ (s i.succ t)) (s 0) hb (hs 0)
        (φ 0) (hφ 0) (h0 0)
      convert this using 6 <;> ring
    refine (E_mono A).trans ?_
    rw [E_comm]
    refine E_mono fun η => ?_
    have hb : ∃ M, ∀ t, |u t + √3 * L η (fun k => s 0 t k)| ≤ M := by
      obtain ⟨M, hM⟩ := hu
      obtain ⟨N, hN⟩ := hs 0
      refine ⟨M + √3 * (d * N), fun t => (abs_add_le _ _).trans (add_le_add (hM t) ?_)⟩
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
      have := (abs_L_le η (s 0 t)).trans
        (mul_le_mul_of_nonneg_left (hN t) (Nat.cast_nonneg d))
      gcongr
    have := part1 hm hF n (fun t => u t + √3 * L η (fun k => s 0 t k)) (fun i => s i.succ) hb
      (fun i => hs i.succ) (fun i => φ i.succ) (fun i => hφ _) (fun i => h0 _)
    refine this.trans (le_of_eq ?_)
    congr 1; funext ε; congr 2; funext t; ring

lemma E_card1 {n : ℕ} (f : (Fin n → Bool) → ℝ) : (∑ ε, f ε) / 2 ^ n = E f := by
  unfold E; simp; ring

lemma E_card2 {n d : ℕ} (f : (Fin n → Fin d → Bool) → ℝ) : (∑ ε, f ε) / 2 ^ (n * d) = E f := by
  unfold E; simp [← pow_mul, mul_comm d n]; ring

lemma part1' {n d : ℕ} (T : Set (Fin n → EuclideanSpace ℝ (Fin d)))
    (hT : Bornology.IsBounded T) (hne : T.Nonempty)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ∀ i, LipschitzWith 1 (φ i))
    (h0 : ∀ i, φ i 0 = 0) {F : ℝ → ℝ} (hm : Monotone F) (hF : ConvexOn ℝ Set.univ F) :
    E (fun ε : Fin n → Bool => F (⨆ t : T, lhs φ ε t)) ≤
      E (fun ε : Fin n → Fin d → Bool => F (√3 * ⨆ t : T, rhs ε t)) := by
  have := hne.to_subtype
  obtain ⟨M, hM⟩ := hT.exists_norm_le
  have := part1 (τ := T) hm hF n (fun _ => 0) (fun i t => (t : Fin n → EuclideanSpace ℝ (Fin d)) i)
    ⟨0, by simp⟩ (fun i => ⟨M, fun t => (norm_le_pi_norm _ i).trans (hM _ t.2)⟩) φ hφ h0
  simp only [zero_add] at this
  simp only [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg 3)]
  exact this

lemma lhs_bdd {n d : ℕ} (T : Set (Fin n → EuclideanSpace ℝ (Fin d)))
    (hT : Bornology.IsBounded T)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ∀ i, LipschitzWith 1 (φ i))
    (h0 : ∀ i, φ i 0 = 0) (ε : Fin n → Bool) : ∃ M, ∀ t : T, |lhs φ ε t| ≤ M := by
  obtain ⟨M, hM⟩ := hT.exists_norm_le
  refine ⟨∑ _i : Fin n, M, fun t => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)⟩
  have h1 : |sgn (ε i)| = 1 := by unfold sgn; split_ifs <;> simp
  rw [abs_mul, h1, one_mul]
  have := (hφ i).dist_le_mul ((t : Fin n → EuclideanSpace ℝ (Fin d)) i) 0
  have h2 : |φ i ((t : Fin n → EuclideanSpace ℝ (Fin d)) i)| ≤
      ‖(t : Fin n → EuclideanSpace ℝ (Fin d)) i‖ := by simpa [Real.dist_eq, h0 i] using this
  exact h2.trans ((norm_le_pi_norm _ i).trans (hM _ t.2))

lemma part2 {n d : ℕ} (T : Set (Fin n → EuclideanSpace ℝ (Fin d)))
    (hT : Bornology.IsBounded T) (hne : T.Nonempty)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ∀ i, LipschitzWith 1 (φ i))
    (h0 : ∀ i, φ i 0 = 0) {F : ℝ → ℝ} (hm : MonotoneOn F (Set.Ici 0))
    (hF : ConvexOn ℝ (Set.Ici 0) F) :
    E (fun ε : Fin n → Bool => F (1 / 2 * ⨆ t : T, |lhs φ ε t|)) ≤
      E (fun ε : Fin n → Fin d → Bool => F (√3 * |⨆ t : T, rhs ε t|)) := by
  have := hne.to_subtype
  set G : ℝ → ℝ := fun x => F (max x 0) with hG
  have hGm : Monotone G := fun x y h =>
    hm (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 h)
  have hGc : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hx := le_max_right x 0
    have hy := le_max_right y 0
    refine le_trans (hm (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 ?_) ?_)
      (hF.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) ha hb hab)
    · simp only [smul_eq_mul]; positivity
    · simp only [smul_eq_mul]
      refine max_le ?_ (by positivity)
      have := le_max_left x 0
      have := le_max_left y 0
      gcongr
  have p1 := part1' T hT hne φ hφ h0 hGm hGc
  have p2 := part1' T hT hne (fun i x => - φ i x) (fun i => (hφ i).neg) (fun i => by simp [h0 i])
    hGm hGc
  have hneg : ∀ ε t, lhs (fun i x => - φ i x) ε t = - lhs φ ε t := by
    intro ε t; simp [lhs]
  simp only [hneg] at p2
  have hr : E (fun ε : Fin n → Fin d → Bool => G (√3 * ⨆ t : T, rhs ε t)) ≤
      E (fun ε : Fin n → Fin d → Bool => F (√3 * |⨆ t : T, rhs ε t|)) := by
    refine E_mono fun ε => hm (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (by positivity)) ?_
    refine max_le ?_ (by positivity)
    gcongr
    exact le_abs_self _
  have hl : E (fun ε : Fin n → Bool => F (1 / 2 * ⨆ t : T, |lhs φ ε t|)) ≤
      E (fun ε : Fin n → Bool => 1 / 2 * G (⨆ t : T, lhs φ ε t) + 1 / 2 * G (⨆ t : T, - lhs φ ε t)) := by
    refine E_mono fun ε => ?_
    obtain ⟨M, hM⟩ := lhs_bdd T hT φ hφ h0 ε
    have b1 : BddAbove (Set.range fun t : T => lhs φ ε t) :=
      ⟨M, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hM t)⟩
    have b2 : BddAbove (Set.range fun t : T => - lhs φ ε t) :=
      ⟨M, by rintro _ ⟨t, rfl⟩; exact (neg_le_abs _).trans (hM t)⟩
    have hx := le_max_right (⨆ t : T, lhs φ ε t) 0
    have hy := le_max_right (⨆ t : T, - lhs φ ε t) 0
    have hx' := le_max_left (⨆ t : T, lhs φ ε t) 0
    have hy' := le_max_left (⨆ t : T, - lhs φ ε t) 0
    have hsup : (⨆ t : T, |lhs φ ε t|) ≤
        max (⨆ t : T, lhs φ ε t) 0 + max (⨆ t : T, - lhs φ ε t) 0 := by
      refine ciSup_le fun t => ?_
      have c1 := le_ciSup b1 t
      have c2 := le_ciSup b2 t
      rcases abs_choice (lhs φ ε t) with h | h <;> rw [h] <;> linarith
    have h00 : 0 ≤ ⨆ t : T, |lhs φ ε t| := Real.iSup_nonneg fun t => abs_nonneg _
    have hc := hF.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    refine le_trans (hm (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) ?_) hc
    linarith
  rw [E_add, E_mul, E_mul] at hl
  linarith

end OMA.P_mo_392342_c2

open OMA.S_mo_392342_c2 OMA.P_mo_392342_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_392342_c2.main := by
  intro n d T hT hne φ hφ h0
  refine ⟨fun F hm hF => ?_, fun F _ hm hF => ?_⟩
  · rw [E_card1 (fun ε => F (⨆ t : T, lhs φ ε t)),
      E_card2 (n := n) (d := d) (fun ε => F (√3 * ⨆ t : T, rhs ε t))]
    exact part1' T hT hne φ hφ h0 hm hF
  · rw [E_card1 (fun ε => F (1 / 2 * ⨆ t : T, |lhs φ ε t|)),
      E_card2 (n := n) (d := d) (fun ε => F (√3 * |⨆ t : T, rhs ε t|))]
    exact part2 T hT hne φ hφ h0 hm hF
