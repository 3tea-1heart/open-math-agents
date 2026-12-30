import OMAReductions.R_Erdos86_erdos_86_R3
import Mathlib

/-!
# A finite edge and wedge test for the irregular case

At a vertex of degree d in dimension n use the score
d(d-1) + c(n-1)d - b n(n-1). Its terms count ordered pairs of incident
edges, single edges with a spare direction, and ordered direction pairs.
Deleting one coordinate in all possible ways preserves each configuration
exactly n-2 times, including the constant term.

The first step, proved below, transfers any affine bound on these two
densities to all larger cubes. The second asks for a single finite test
dimension and a nonnegative integer edge weight at each reciprocal
integer tolerance. For fixed parameters all bounds are rational. The
test involves neither a variance hypothesis nor a limit in the dimension.
The spare quarter of the tolerance absorbs the diagonal correction.
-/

namespace OMA.R_Erdos86_erdos_86_R3_H3_R1

open Filter SimpleGraph Finset
open scoped Classical

/-- One-step transfer of affine bounds for ordered wedges and edges. -/
def H1 : Prop :=
  ∀ (c b : ℝ) (n : ℕ), 2 ≤ n →
    let valid (m : ℕ) := ∀ H : SimpleGraph (Fin m → Bool), H ≤ hypercube m →
      ¬ cycleGraph 4 ⊑ H →
      (∑ v : Fin m → Bool, ((H.degree v : ℝ) * (H.degree v - 1 : ℝ) +
        c * (m - 1 : ℝ) * H.degree v - b * m * (m - 1 : ℝ))) ≤ 0
    valid n → valid (n+1)

/-- A finite test on all square-free masks in one dimension per tolerance. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ m C : ℕ, 2 ≤ m ∧
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    let p := 1 / 2 + ε
    ∀ H : SimpleGraph (Fin m → Bool), H ≤ hypercube m → ¬ cycleGraph 4 ⊑ H →
      (∑ v : Fin m → Bool, ((H.degree v : ℝ) * (H.degree v - 1 : ℝ) +
        C * (m - 1 : ℝ) * H.degree v - (p^2 + ε/4 + C*p) * m * (m - 1 : ℝ))) ≤ 0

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

lemma delete_sum (c b d : ℝ) (e : Fin (n+1) → ℝ)
    (he : ∀ i, e i = 0 ∨ e i = 1) (hs : ∑ i, e i = d) :
    (∑ i, ((d - e i) * (d - e i - 1) + c * (n - 1 : ℝ) * (d - e i) -
      b * n * (n - 1 : ℝ))) =
    (n - 1 : ℝ) * (d * (d - 1) + c * n * d - b * (n + 1) * n) := by
  have term (i : Fin (n+1)) :
      (d - e i) * (d - e i - 1) + c * (n - 1 : ℝ) * (d - e i) - b * n * (n - 1 : ℝ) =
      (d * (d - 1) + c * (n - 1 : ℝ) * d - b * n * (n - 1 : ℝ)) -
        (2 * (d - 1) + c * (n - 1 : ℝ)) * e i := by
    rcases he i with h | h <;> rw [h] <;> ring
  simp_rw [term]
  rw [sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The two faces perpendicular to each coordinate partition the vertices.
Summing their scores gives the lifting factor n-1 from n to n+1. -/
theorem transfer : H1 := by
  intro c b n hn valid h G hG hfree
  let score (m d : ℝ) := d * (d - 1) + c * (m - 1) * d - b * m * (m - 1)
  let e (x : Fin (n+1) → Bool) (i : Fin (n+1)) : ℝ :=
    if G.Adj x (Function.update x i (!x i)) then 1 else 0
  have face (i : Fin (n+1)) :
      (∑ x, score n ((G.degree x : ℝ) - e x i)) ≤ 0 := by
    let E := Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) i
    rw [← Equiv.sum_comp E (fun x => score n ((G.degree x : ℝ) - e x i)),
      Fintype.sum_prod_type]
    refine sum_nonpos fun t _ => ?_
    let f := fun v : Fin n → Bool => i.insertNth (α := fun _ => Bool) t v
    have hinj : Function.Injective f := by
      intro x y heq
      funext j
      simpa [f] using congrFun heq (i.succAbove j)
    have hc : G.comap f ⊑ G := ⟨⟨⟨f, fun {_ _} a => a⟩, hinj⟩⟩
    refine le_trans (le_of_eq ?_) (h (G.comap f) (face_cube G hG i t)
      (fun bad => hfree (bad.trans hc)))
    refine sum_congr rfl fun v _ => ?_
    change score n ((G.degree (f v) : ℝ) - e (f v) i) = score n ((G.comap f).degree v)
    exact congrArg (score n) (face_degree G hG i t v).symm
  have total := sum_nonpos (s := univ) (fun i _ => face i)
  rw [sum_comm] at total
  have ident (x : Fin (n+1) → Bool) :
      (∑ i, score n ((G.degree x : ℝ) - e x i)) =
        (n - 1 : ℝ) * score (↑(n+1 : ℕ)) (G.degree x) := by
    have bin : ∀ i, e x i = 0 ∨ e x i = 1 := by
      intro i
      unfold e
      split <;> simp
    simpa [score] using delete_sum c b (G.degree x) (e x) bin (degree_dirs G hG x).symm
  simp_rw [ident, ← mul_sum] at total
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact nonpos_of_mul_nonpos_right total (by linarith)

end Faces

/-- Center the quadratic at the actual average degree. -/
lemma centered {V : Type} [Fintype V] (d : V → ℝ) (u n c b : ℝ)
    (hs : ∑ v, d v = Fintype.card V * u) :
    (∑ v, (d v * (d v - 1) + c * (n - 1) * d v - b * n * (n - 1))) =
      (∑ v, (d v - u)^2) +
        Fintype.card V * (u * (u - 1) + c * (n - 1) * u - b * n * (n - 1)) := by
  have term (v : V) :
      d v * (d v - 1) + c * (n - 1) * d v - b * n * (n - 1) =
      (d v - u)^2 + (2*u - 1 + c*(n-1)) * d v - (u^2 + b*n*(n-1)) := by ring
  simp_rw [term]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul]
  ring

lemma margin (ε n c u p : ℝ) (he : 0 < ε) (hn : 2 ≤ n) (ht : 4 < ε*n)
    (hc : 0 ≤ c) (hp : 1/2 ≤ p) (hu : p*n ≤ u) :
    0 < ε/2 * n^2 + (u * (u - 1) + c * (n - 1) * u -
      (p^2 + ε/4 + c*p) * n * (n - 1)) := by
  have hn' : 0 < n := by linarith
  have hpn : 1 ≤ p*n := by nlinarith
  have h₁ : 0 ≤ (u - p*n) * (u + p*n - 1 + c * (n-1)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h₂ : 0 < n * (ε*n/4 + ε/4 + (p-1/2)^2 - 1/4) :=
    mul_pos hn' (by nlinarith [sq_nonneg (p-1/2)])
  linarith only [h₁, h₂]

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R3.H3 := by
  intro lift test δ hδ _
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hεδ : ε ≤ δ := hk.le
  obtain ⟨m, C, hm, htest⟩ := test k
  let p := 1/2 + ε
  let b := p^2 + ε/4 + C*p
  have all (n : ℕ) (hn : m ≤ n) :
      ∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n → ¬ cycleGraph 4 ⊑ G →
      (∑ v, ((G.degree v : ℝ) * (G.degree v - 1 : ℝ) +
        C * (n - 1 : ℝ) * G.degree v - b * n * (n - 1 : ℝ))) ≤ 0 := by
    induction n, hn using Nat.le_induction with
    | base => exact htest
    | succ n hn ih => exact lift C b n (hm.trans hn) ih
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop N] with n hn hnN G hG hd hv
  by_contra hfree
  have hn2 : 2 ≤ n := hm.trans hn
  have ht : 4 < ε * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hnN))
  let u : ℝ := 2 * (G.edgeSet.ncard : ℝ) / 2^n
  have hu : p * n ≤ u := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^n)).mpr
    have hpw : (2 : ℝ)^n = 2^(n-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hpw]
    have hd' : p * n * 2^(n-1) ≤ (G.edgeSet.ncard : ℝ) := by
      refine le_trans ?_ hd
      unfold p
      gcongr
    linarith only [hd']
  have card : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by simp
  have hs : ∑ v, (G.degree v : ℝ) = Fintype.card (Fin n → Bool) * u := by
    have hdeg : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
      rw [sum_degrees_eq_twice_card_edges, edgeFinset_card, Set.ncard_eq_toFinset_card']
      simp
    rw [card]
    unfold u
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ)^n ≠ 0)]
    exact_mod_cast hdeg
  have upper := all n hn G hG hfree
  rw [centered (fun v => (G.degree v : ℝ)) u n C b hs, card] at upper
  have hpos := margin ε n C u p he (by exact_mod_cast hn2) ht (by positivity)
    (by unfold p; linarith) hu
  change 0 < ε/2 * (n : ℝ)^2 + (u * (u - 1) + C * (n - 1 : ℝ) * u -
    b * n * (n - 1 : ℝ)) at hpos
  have hv' : ε/2 * (n : ℝ)^2 * 2^n ≤ ∑ v, ((G.degree v : ℝ) - u)^2 := by
    refine le_trans ?_ hv
    gcongr
  linarith only [hv', upper, mul_pos (by positivity : (0 : ℝ) < 2^n) hpos]

end OMA.R_Erdos86_erdos_86_R3_H3_R1

