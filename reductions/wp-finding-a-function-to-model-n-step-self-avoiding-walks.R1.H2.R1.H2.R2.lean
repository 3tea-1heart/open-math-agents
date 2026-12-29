import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1
import Mathlib

-- Credit: @kumagi
/-!
# Joining stretched walks and iterating the doubling inequality

Write S(n) for self-avoiding walks whose endpoint distance exceeds n^(3/4).
Neither hypothesis involves the connective constant. The first asks how many
ordered pairs in S(n) concatenate without collision. The second controls
endpoint cancellation among successful joins. We show the two estimates
suffice via a one-sided dyadic comparison with the full walk count.
-/

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1_H2_R2
open Filter Finset
open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/wp-finding-a-function-to-model-n-step-self-avoiding-walks.R1.lean#L59-L189 (via LTS Wiki)
private lemma card_filter_fin_lt {n : ℕ} (j : Fin (n + 1)) :
    (Finset.univ.filter (fun i : Fin n => i.val < j.val)).card = j.val := by
  have hbij :
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).card = (Finset.range j.val).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hkj : k < j.val := Finset.mem_range.mp hk
      have hkn : k < n := by omega
      exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma two_pow_le_walkCount (n : ℕ) : 2 ^ n ≤ walkCount n := by
  classical
  let f : (Fin n → Fin 2) → (Fin n → Fin 4) :=
    fun b i => if b i = 0 then (0 : Fin 4) else (2 : Fin 4)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    funext i
    have hi := congrFun h i
    dsimp [f] at hi
    by_cases h1 : b₁ i = 0 <;> by_cases h2 : b₂ i = 0
    · rw [h1, h2]
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · apply Fin.ext
      have hb1 : (b₁ i).val < 2 := (b₁ i).isLt
      have hb2 : (b₂ i).val < 2 := (b₂ i).isLt
      have h1' : (b₁ i).val ≠ 0 := fun hz => h1 (Fin.ext hz)
      have h2' : (b₂ i).val ≠ 0 := fun hz => h2 (Fin.ext hz)
      omega
  have hf_mem :
      Finset.univ.image f ⊆
        Finset.univ.filter (fun w : Fin n → Fin 4 => Function.Injective (vertex w)) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsum : ∀ j : Fin (n + 1), (vertex (f b) j).1 + (vertex (f b) j).2 = (j.val : ℤ) := by
      intro j
      unfold vertex
      rw [Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin n, (step (f b i)).1 + (step (f b i)).2 = (1 : ℤ) := by
        intro i
        dsimp [f]
        split_ifs <;> decide
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val),
            ((step (f b i)).1 + (step (f b i)).2)
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), (1 : ℤ) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact hterm i
        _ = ((Finset.univ.filter (fun i : Fin n => i.val < j.val)).card : ℤ) := by
              simp
        _ = (j.val : ℤ) := by
              rw [card_filter_fin_lt j]
    intro j₁ j₂ hj
    have hval : (j₁.val : ℤ) = (j₂.val : ℤ) := by
      rw [← hsum j₁, ← hsum j₂, hj]
    exact Fin.ext (Int.ofNat.inj hval)
  have hcard : 2 ^ n = (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_pi]
    simp
  rw [hcard]
  unfold walkCount
  exact Finset.card_le_card hf_mem

private lemma walkCount_pos (n : ℕ) : 0 < walkCount n :=
  lt_of_lt_of_le (pow_pos (by norm_num) n) (two_pow_le_walkCount n)

/-! ### Part 2: Submultiplicativity of `walkCount` -/

private lemma vertex_prefix {m n : ℕ} (w : Fin (m + n) → Fin 4) (j : Fin (m + 1)) :
    vertex (fun i : Fin m => w ⟨i.val, by omega⟩) j = vertex w ⟨j.val, by omega⟩ := by
  unfold vertex
  refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (m + n))) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    have hkj : k.val < j.val := (Finset.mem_filter.mp hk).2
    have hkm : k.val < m := by omega
    exact ⟨⟨k.val, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, Fin.ext rfl⟩
  · intro i _
    rfl

private lemma vertex_suffix {m n : ℕ} (w : Fin (m + n) → Fin 4) (j : Fin (n + 1)) :
    vertex w ⟨m + j.val, by omega⟩ =
      vertex w ⟨m, by omega⟩ + vertex (fun i : Fin n => w ⟨m + i.val, by omega⟩) j := by
  unfold vertex
  let S₁ : Finset (Fin (m + n)) := Finset.univ.filter (fun i : Fin (m + n) => i.val < m)
  let S₂ : Finset (Fin (m + n)) :=
    Finset.univ.filter (fun i : Fin (m + n) => m ≤ i.val ∧ i.val < m + j.val)
  have hunion :
      Finset.univ.filter (fun i : Fin (m + n) => i.val < m + j.val) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij
    (fun i hi => (⟨i.val - m, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := (Finset.mem_filter.mp hi₁).2.1
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro k hk
    have hkj : k.val < j.val := (Finset.mem_filter.mp hk).2
    refine ⟨⟨m + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by simp)
  · intro i hi
    have h1 := (Finset.mem_filter.mp hi).2.1
    dsimp only
    have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (m + n)) = i := Fin.ext (by dsimp; omega)
    rw [hidx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/wp-finding-a-function-to-model-n-step-self-avoiding-walks.R1.lean#L190-L226 (via LTS Wiki)
private lemma walkCount_submultiplicative (m n : ℕ) :
    walkCount (m + n) ≤ walkCount m * walkCount n := by
  classical
  let split : (Fin (m + n) → Fin 4) → (Fin m → Fin 4) × (Fin n → Fin 4) :=
    fun w => (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨m + i.val, by omega⟩)
  have hsplit_inj : Function.Injective split := by
    intro w₁ w₂ h
    funext k
    by_cases hkm : k.val < m
    · have h1 := congrFun (congrArg Prod.fst h) ⟨k.val, hkm⟩
      simpa [split] using h1
    · have h2 := congrFun (congrArg Prod.snd h) ⟨k.val - m, by omega⟩
      have hidx : (⟨m + (k.val - m), by omega⟩ : Fin (m + n)) = k := Fin.ext (by dsimp; omega)
      simpa [split, hidx] using h2
  let SAWm := Finset.univ.filter (fun w : Fin m → Fin 4 => Function.Injective (vertex w))
  let SAWn := Finset.univ.filter (fun w : Fin n → Fin 4 => Function.Injective (vertex w))
  let SAWmn := Finset.univ.filter (fun w : Fin (m + n) → Fin 4 => Function.Injective (vertex w))
  have hsub : SAWmn.image split ⊆ SAWm ×ˢ SAWn := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    have hinj : Function.Injective (vertex w) := (Finset.mem_filter.mp hw).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro j₁ j₂ hj
      rw [vertex_prefix, vertex_prefix] at hj
      have := congrArg Fin.val (hinj hj)
      exact Fin.ext this
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro j₁ j₂ hj
      have hEq : vertex w ⟨m + j₁.val, by omega⟩ = vertex w ⟨m + j₂.val, by omega⟩ := by
        rw [vertex_suffix, vertex_suffix, hj]
      have := congrArg Fin.val (hinj hEq)
      dsimp at this
      exact Fin.ext (by omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hsplit_inj, Finset.card_product] at hcard
  exact hcard

private theorem count_limit :
    Tendsto (fun n : ℕ => Real.log (walkCount n : ℝ) / (n : ℝ)) atTop
      (nhds (sInf {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ)})) := by
  let f (n : ℕ) := Real.log (walkCount n : ℝ)
  have pos (n : ℕ) : 0 < (walkCount n : ℝ) := by exact_mod_cast walkCount_pos n
  have hs : Subadditive f := by
    intro m n
    unfold f
    rw [← Real.log_mul (pos m).ne' (pos n).ne']
    apply Real.log_le_log (pos _)
    exact_mod_cast walkCount_submultiplicative m n
  have hb : BddBelow (Set.range fun n : ℕ => f n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast walkCount_pos n)) (by positivity)
  have he : hs.lim = sInf {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ)} := by
    unfold Subadditive.lim
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_ofPred_eq, f]
    constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, rfl⟩
  rw [← he]
  exact hs.tendsto_lim hb

/-- The correction a log(2n) absorbs all future losses in the doubling tree.
Only a single ratio limit for the upper majorant is needed. -/
private theorem dyadic (s c : ℕ → ℝ) (a L : ℝ) (ha : 0 ≤ a)
    (hs : ∀ n, s n ≤ c n)
    (hc : Tendsto (fun n : ℕ => Real.log (c n) / (n : ℝ)) atTop (nhds L))
    (hd : ∀ᶠ n : ℕ in atTop, s n ^ 2 ≤ (n : ℝ) ^ a * s (n+n)) :
    ∀ᶠ n : ℕ in atTop, s n ≤ (2 * (n : ℝ)) ^ a * Real.exp (n * L) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have np : (0 : ℝ) < n := by exact_mod_cast hn1
  by_cases sn : 0 < s n
  swap
  · exact (le_of_not_gt sn).trans (by positivity)
  let b := (Real.log (s n) - a * Real.log (2 * n)) / (n : ℝ)
  let M (j : ℕ) := n * 2^j
  have low (j : ℕ) : n ≤ M j := Nat.le_mul_of_pos_right _ (by positivity)
  have grow (j : ℕ) : 0 < s (M j) ∧
      b * M j + a * Real.log (2 * M j) ≤ Real.log (s (M j)) := by
    induction j with
    | zero =>
      have mz : M 0 = n := by simp [M]
      rw [mz]
      exact ⟨sn, by unfold b; rw [div_mul_cancel₀ _ np.ne']; linarith⟩
    | succ j ih =>
      have mp : (0 : ℝ) < M j := np.trans_le (by exact_mod_cast low j)
      have eq : M (j+1) = M j + M j := by unfold M; ring
      rw [eq]
      have h := hN _ (hn.trans (low j))
      have sp := ih.1
      have rp := Real.rpow_pos_of_pos mp a
      have pos := (sq_pos_of_pos sp).trans_le h
      have sp' := pos_of_mul_pos_right pos rp.le
      refine ⟨sp', ?_⟩
      have ll := Real.log_le_log (sq_pos_of_pos sp) h
      rw [Real.log_pow, Real.log_mul rp.ne' sp'.ne', Real.log_rpow mp] at ll
      push_cast at ll ⊢
      rw [← two_mul, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
      have eqlog := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) mp.ne'
      have prev := ih.2
      rw [eqlog] at prev ⊢
      linarith only [prev, ll]
  have mt : Tendsto M atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
    intro j
    exact Nat.le_mul_of_pos_left _ hn1
  have bl : b ≤ L := by
    apply ge_of_tendsto (hc.comp mt)
    apply Eventually.of_forall
    intro j
    have mp : (0 : ℝ) < M j := np.trans_le (by exact_mod_cast low j)
    have ml : (1 : ℝ) ≤ M j := by exact_mod_cast hn1.trans (low j)
    have lp := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * M j)
    apply (le_div_iff₀ mp).2
    exact (le_add_of_nonneg_right (mul_nonneg ha lp)).trans
      ((grow j).2.trans (Real.log_le_log (grow j).1 (hs _)))
  have rr := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * n) a
  apply (Real.log_le_log_iff sn (mul_pos rr (Real.exp_pos _))).mp
  rw [Real.log_mul rr.ne' (Real.exp_pos _).ne', Real.log_rpow (by positivity), Real.log_exp]
  unfold b at bl
  linarith [(div_le_iff₀ np).mp bl]

/-- A lower estimate for the probability that two independently sampled
stretched walks can be concatenated without a collision. -/
def H1 : Prop :=
  let S (n : ℕ) := univ.filter fun w : Fin n → Fin 4 =>
    Function.Injective (vertex w) ∧
      n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4
  let J (n : ℕ) := ((S n) ×ˢ (S n)).filter fun p => Function.Injective (vertex (Fin.append p.1 p.2))
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ((S n).card : ℝ) ^ 2 ≤ (n : ℝ) ^ ((11 / 32 : ℝ) + δ) * ((J n).card : ℝ)

/-- Conditional on a successful join, the fraction retaining stretch
at the doubled scale should lose at most a subpolynomial factor. -/
def H2 : Prop :=
  let S (n : ℕ) := univ.filter fun w : Fin n → Fin 4 =>
    Function.Injective (vertex w) ∧
      n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4
  let J (n : ℕ) := ((S n) ×ˢ (S n)).filter fun p => Function.Injective (vertex (Fin.append p.1 p.2))
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ((J n).card : ℝ) ≤ (n : ℝ) ^ δ *
      (((J n).filter fun p => Fin.append p.1 p.2 ∈ S (n+n)).card : ℝ)

theorem main : H1 → H2 → OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1.H2 := by
  intro h₁ h₂ _ ε hε
  let S (n : ℕ) := univ.filter fun w : Fin n → Fin 4 =>
    Function.Injective (vertex w) ∧
      n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4
  let J (n : ℕ) := ((S n) ×ˢ (S n)).filter fun p => Function.Injective (vertex (Fin.append p.1 p.2))
  let s (n : ℕ) : ℝ := (S n).card
  let c (n : ℕ) : ℝ := walkCount n
  let L := sInf {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ)}
  have major (n : ℕ) : s n ≤ c n := by
    unfold s c walkCount
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1⟩
  have join (n : ℕ) :
      (((J n).filter fun p => Fin.append p.1 p.2 ∈ S (n+n)).card : ℝ) ≤ s (n+n) := by
    let glue (p : (Fin n → Fin 4) × (Fin n → Fin 4)) := Fin.append p.1 p.2
    have inj : Function.Injective glue := by
      intro p q eq
      apply Prod.ext
      · funext i
        simpa only [glue, Fin.append_left] using congrFun eq (Fin.castAdd n i)
      · funext i
        simpa only [glue, Fin.append_right] using congrFun eq (Fin.natAdd n i)
    apply Nat.cast_le.mpr
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hp).2
  let a : ℝ := 11/32 + ε/2
  have ha : 0 ≤ a := by unfold a; positivity
  have δ : 0 < ε / 4 := by positivity
  have hd : ∀ᶠ n : ℕ in atTop, s n ^ 2 ≤ (n : ℝ) ^ a * s (n+n) := by
    filter_upwards [h₁ _ δ, h₂ _ δ, eventually_ge_atTop 1] with n u v hn
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      s n ^ 2 ≤ (n : ℝ) ^ ((11 / 32 : ℝ) + ε / 4) * ((J n).card : ℝ) := u
      _ ≤ (n : ℝ) ^ ((11 / 32 : ℝ) + ε / 4) * ((n : ℝ) ^ (ε / 4) * s (n+n)) :=
        mul_le_mul_of_nonneg_left
          (v.trans (mul_le_mul_of_nonneg_left (join n) (by positivity))) (by positivity)
      _ = (n : ℝ) ^ a * s (n+n) := by
        rw [← mul_assoc, ← Real.rpow_add np]
        unfold a
        ring_nf
  have bound := dyadic s c a L ha major count_limit hd
  have large : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ a ≤ (n : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [bound, large, eventually_ge_atTop 1] with n h hl hn
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) np.le]
  calc
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ a := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by
      rw [← Real.rpow_add np]
      unfold a
      congr 1
      ring

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1_H2_R2
