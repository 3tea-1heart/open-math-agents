import OMAReductions.R_Erdos86_erdos_86_R3
import Mathlib

/-!
# Missing pairs and adaptive coordinate deletion

Count ordered pairs of distinct missing directions at a vertex. The row
of direction i counts pairs with first coordinate i. Deleting i removes
twice its row, while the other pairs survive in the two opposite faces.

H1, proved here, allows the deletion coordinate to depend on the graph.
H2 asks for a finite list of lower bounds on the largest row. At each
dimension the maximizing direction may be different, and the increments
can compensate for one another. Beyond the certificate dimension we
switch to the smallest row, which costs at most the average. This keeps
the normalized missing-pair count from decreasing.

A dense graph with small degree variance has mean squared missing degree
strictly below one quarter of the squared dimension. This contradicts
the transferred bound after absorbing the diagonal correction.
-/

namespace OMA.R_Erdos86_erdos_86_R3_H2_R1

open Filter SimpleGraph Finset
open scoped Classical

/-- Every direction gives a lower bound from its two opposite faces. -/
def H1 : Prop :=
  let P (n : ℕ) (G : SimpleGraph (Fin n → Bool)) :=
    ∑ v, ((n : ℝ) - G.degree v) * (n - G.degree v - 1 : ℝ)
  ∀ (n : ℕ) (B : ℝ),
    (∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n → ¬ cycleGraph 4 ⊑ G →
      B * 2^n ≤ P n G) →
    ∀ G : SimpleGraph (Fin (n+1) → Bool), G ≤ hypercube (n+1) → ¬ cycleGraph 4 ⊑ G →
      ∀ i : Fin (n+1), B * 2^(n+1) + 2 * (∑ v,
        if G.Adj v (Function.update v i (!v i)) then (0 : ℝ) else (n : ℝ) - G.degree v)
        ≤ P (n+1) G

/-- A finite sequence of directional estimates with a cumulative target. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 2 ≤ m ∧ ∃ a : ℕ → ℝ, a 0 = 0 ∧
    (1/4 - δ) * m * (m - 1 : ℝ) ≤ a m ∧
    ∀ n : ℕ, n < m → ∀ G : SimpleGraph (Fin (n+1) → Bool), G ≤ hypercube (n+1) →
      ¬ cycleGraph 4 ⊑ G → ∃ i : Fin (n+1),
        (a (n+1) - a n) * 2^(n+1) ≤ 2 * (∑ v,
          if G.Adj v (Function.update v i (!v i)) then (0 : ℝ) else (n : ℝ) - G.degree v)

section Faces

variable {n : ℕ}

lemma degree_dirs (G : SimpleGraph (Fin n → Bool)) (hG : G ≤ hypercube n)
    (v : Fin n → Bool) :
    (G.degree v : ℝ) = ∑ i, if G.Adj v (Function.update v i (!v i)) then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_neighborFinset_eq_degree]
  congr 1
  symm
  apply card_bij (fun i _ => Function.update v i (!v i))
  · intro i hi
    exact (mem_neighborFinset ..).mpr (mem_filter.mp hi).2
  · intro i _ j _ he
    by_contra h
    have := congrFun he i
    simp [h] at this
  · intro w hw
    have e := (mem_neighborFinset ..).mp hw
    obtain ⟨i, hi⟩ := card_eq_one.mp (hypercube_adj.mp (hG e))
    have he : Function.update v i (!v i) = w := by
      funext j
      have hj : v j ≠ w j ↔ j = i := by
        simpa using congrArg (fun s : Finset (Fin n) => j ∈ s) hi
      by_cases h : j = i
      · subst j
        have hne := hj.mpr rfl
        rw [Function.update_self]
        cases hv : v i <;> cases hw' : w i <;> simp_all
      · rw [Function.update_of_ne h]
        exact not_ne_iff.mp (mt hj.mp h)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, he.symm ▸ e⟩, he⟩

lemma face_cube (G : SimpleGraph (Fin (n+1) → Bool)) (hG : G ≤ hypercube (n+1))
    (i : Fin (n+1)) (t : Bool) :
    G.comap (fun v : Fin n → Bool => i.insertNth (α := fun _ => Bool) t v) ≤ hypercube n := by
  intro v w h
  have e := hypercube_adj.mp (hG (comap_adj.mp h))
  rw [card_filter, Fin.sum_univ_succAbove _ i] at e
  rw [hypercube_adj, card_filter]
  simpa only [Fin.insertNth_apply_same, ne_eq, not_true_eq_false, if_false,
    zero_add, Fin.insertNth_apply_succAbove] using e

lemma face_degree (G : SimpleGraph (Fin (n+1) → Bool)) (hG : G ≤ hypercube (n+1))
    (i : Fin (n+1)) (t : Bool) (v : Fin n → Bool) :
    let f := fun x : Fin n → Bool => i.insertNth (α := fun _ => Bool) t x
    ((G.comap f).degree v : ℝ) = G.degree (f v) -
      (if G.Adj (f v) (Function.update (f v) i (!(f v i))) then (1 : ℝ) else 0) := by
  intro f
  have hf : G.comap f ≤ hypercube n := face_cube G hG i t
  refine (degree_dirs (G.comap f) hf v).trans ?_
  rw [degree_dirs G hG, Fin.sum_univ_succAbove _ i, add_sub_cancel_left]
  refine sum_congr rfl fun j _ => ?_
  have hflip : f (Function.update v j (!v j)) =
      Function.update (f v) (i.succAbove j) (!(f v (i.succAbove j))) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [f, (i.succAbove_ne j).symm]
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    by_cases hl : l = j
    · subst l
      simp [f]
    · simp [f, hl, (Fin.succAbove_right_injective.ne hl : i.succAbove l ≠ i.succAbove j)]
  simp only [comap_adj, hflip]

theorem deletion : H1 := by
  unfold H1
  intro P n B h G hG hf i
  let row (v : Fin (n+1) → Bool) :=
    if G.Adj v (Function.update v i (!v i)) then (0 : ℝ) else (n : ℝ) - G.degree v
  let cost (v : Fin (n+1) → Bool) :=
    ((n : ℝ) + 1 - G.degree v) * (n - G.degree v : ℝ) - 2 * row v
  have lower : B * 2^(n+1) ≤ ∑ v, cost v := by
    let E := Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) i
    rw [← Equiv.sum_comp E cost, Fintype.sum_prod_type]
    have c : B * 2^(n+1) = ∑ _t : Bool, B * 2^n := by simp [pow_succ]; ring
    rw [c]
    refine sum_le_sum fun t _ => ?_
    let f := fun v : Fin n → Bool => i.insertNth (α := fun _ => Bool) t v
    have hi : Function.Injective f := by
      intro x y heq
      funext j
      simpa [f] using congrFun heq (i.succAbove j)
    have hc : G.comap f ⊑ G := ⟨⟨⟨f, fun {_ _} e => e⟩, hi⟩⟩
    refine (h (G.comap f) (face_cube G hG i t) (fun bad => hf (bad.trans hc))).trans_eq ?_
    refine sum_congr rfl fun v _ => ?_
    change ((n : ℝ) - (G.comap f).degree v) * (n - (G.comap f).degree v - 1 : ℝ) =
      cost (f v)
    have hd : ((G.comap f).degree v : ℝ) = G.degree (f v) -
        (if G.Adj (f v) (Function.update (f v) i (!(f v i))) then (1 : ℝ) else 0) :=
      face_degree G hG i t v
    rw [hd]
    unfold cost row
    split <;> ring
  unfold cost at lower
  rw [sum_sub_distrib, ← mul_sum] at lower
  apply (le_sub_iff_add_le.mp lower).trans_eq
  unfold P
  push_cast
  exact sum_congr rfl fun v _ => by ring

lemma rows_total (G : SimpleGraph (Fin (n+1) → Bool)) (hG : G ≤ hypercube (n+1)) :
    (∑ i : Fin (n+1), ∑ v, if G.Adj v (Function.update v i (!v i)) then (0 : ℝ)
      else (n : ℝ) - G.degree v) =
    ∑ v, (↑(n+1 : ℕ) - G.degree v : ℝ) * (↑(n+1 : ℕ) - G.degree v - 1 : ℝ) := by
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have eq (i : Fin (n+1)) :
      (if G.Adj v (Function.update v i (!v i)) then (0 : ℝ) else (n : ℝ) - G.degree v) =
      (1 - (if G.Adj v (Function.update v i (!v i)) then (1 : ℝ) else 0)) *
        (n - G.degree v : ℝ) := by split <;> ring
  simp_rw [eq]
  rw [← sum_mul, sum_sub_distrib, ← degree_dirs G hG, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Faces

/-- Lift the cumulative target, using the mean of the rows after the last test. -/
lemma propagate (h : H1) (test : H2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n →
      ¬ cycleGraph 4 ⊑ G →
      (1/4 - δ) * n * (n - 1 : ℝ) * 2^n ≤
        ∑ v, ((n : ℝ) - G.degree v) * (n - G.degree v - 1 : ℝ) := by
  obtain ⟨m, hm, a, a0, am, step⟩ := test δ hδ
  let P (n : ℕ) (G : SimpleGraph (Fin n → Bool)) :=
    ∑ v, ((n : ℝ) - G.degree v) * (n - G.degree v - 1 : ℝ)
  let valid (n : ℕ) (B : ℝ) := ∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n →
    ¬ cycleGraph 4 ⊑ G → B * 2^n ≤ P n G
  have start (n : ℕ) (hn : n ≤ m) : valid n (a n) := by
    induction n with
    | zero =>
      intro G _ _
      rw [a0, zero_mul]
      refine sum_nonneg fun v _ => ?_
      simp only [Nat.cast_zero, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (by simp) (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree v)])
    | succ n ih =>
      intro G hG hf
      obtain ⟨i, hi⟩ := step n hn G hG hf
      have hl := h n (a n) (ih (by omega)) G hG hf i
      refine le_trans ?_ hl
      linarith only [hi]
  filter_upwards [eventually_ge_atTop m] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro G hG hf
    exact (mul_le_mul_of_nonneg_right am (by positivity)).trans (start m le_rfl G hG hf)
  | succ n hn ih =>
    intro G hG hf
    let B := (1/4 - δ) * n * (n - 1 : ℝ)
    have tot := sum_le_sum (s := univ) (fun i _ => h n B ih G hG hf i)
    rw [sum_add_distrib, sum_const, ← mul_sum, rows_total G hG, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at tot
    change (↑(n+1 : ℕ) * (B * 2^(n+1)) + 2 * P (n+1) G ≤
      ↑(n+1 : ℕ) * P (n+1) G) at tot
    change (1/4 - δ) * ↑(n+1 : ℕ) * (↑(n+1 : ℕ) - 1) * 2^(n+1) ≤ P (n+1) G
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hm.trans hn
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) - 1 by linarith)
    unfold B at tot
    push_cast at tot ⊢
    linarith only [tot]

lemma missing_center {V : Type} [Fintype V] (d : V → ℝ) (u n : ℝ)
    (hs : ∑ v, d v = Fintype.card V * u) :
    (∑ v, (n - d v) * (n - d v - 1)) =
      (∑ v, (d v - u)^2) + Fintype.card V * ((n-u) * (n-u-1)) := by
  have term (v : V) :
      (n - d v) * (n - d v - 1) =
      (d v - u)^2 + (2*u - 2*n + 1) * d v + (n^2 - n - u^2) := by ring
  simp_rw [term]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul]
  ring

lemma gap (ε n u : ℝ) (he : 0 < ε) (he' : ε < 13/100)
    (hn : 0 < n) (ht : 2 < ε*n) (hu : (1/2+ε)*n ≤ u) (hu' : u ≤ n) :
    ε/2 * n^2 + (n-u) * (n-u-1) < (1/4-ε/8) * n * (n-1) := by
  have hsq : (n-u)^2 ≤ ((1/2-ε)*n)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h₁ := mul_pos (mul_pos he (show 0 < 1/4-ε by linarith)) (sq_pos_of_pos hn)
  have h₂ := mul_pos hn (show 0 < ε*n/8-1/4+ε/8 by linarith)
  linarith only [hu', hsq, h₁, h₂]

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R3.H2 := by
  intro lift test ε he he'
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [propagate lift test (ε/8) (by positivity), eventually_ge_atTop N,
    eventually_ge_atTop 1] with n hl hnN hn G hG hd hv
  by_contra hf
  have ht : 2 < ε * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hnN))
  let u : ℝ := 2 * (G.edgeSet.ncard : ℝ) / 2^n
  have hu : (1/2+ε) * n ≤ u := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^n)).mpr
    rw [show (2 : ℝ)^n = 2^(n-1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hn]]
    linarith only [hd]
  have card : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by simp
  have hs : ∑ v, (G.degree v : ℝ) = Fintype.card (Fin n → Bool) * u := by
    have hdeg : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
      rw [sum_degrees_eq_twice_card_edges, edgeFinset_card, Set.ncard_eq_toFinset_card']
      simp
    rw [card]
    unfold u
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ)^n ≠ 0)]
    exact_mod_cast hdeg
  have hu' : u ≤ n := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card (Fin n → Bool) by
      rw [card]; positivity)
    rw [← hs, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    rw [degree_dirs G hG v]
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by split <;> norm_num
      _ = _ := by simp
  have lower := hl G hG hf
  rw [missing_center (fun v => (G.degree v : ℝ)) u n hs, card] at lower
  have hg := gap ε n u he he' (by exact_mod_cast (show 0 < n from hn)) ht hu hu'
  change (∑ v, ((G.degree v : ℝ) - u)^2) < _ at hv
  linarith only [hv, lower, mul_lt_mul_of_pos_right hg (by positivity : (0 : ℝ) < 2^n)]

end OMA.R_Erdos86_erdos_86_R3_H2_R1
