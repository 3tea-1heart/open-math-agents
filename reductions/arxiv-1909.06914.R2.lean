import OMAStatements.S_arxiv_1909_06914

/-!
# Reducing the longest-period conjecture by return times and binomial moments

Credit @PythonProgrammer77. Source Gravner and Liu, arXiv:1909.06914,
Conjecture 6.2. See @perturbedmuffin, note 2920066, and @kkvirani, R1,
on the one-site action. The least common multiple can be maximal on
cycles of lengths 6 and 10, for example. No coprimality is imposed.

For r=1 primitive words can be replaced exactly by tuples containing
two different letters when s>1. For r ≥ 2 and 2r>s, use a common law
and common binomial moments of counts detecting long cycles, allowing
an asymptotically negligible error in the avoidance event. The intended
counts use cycles with sufficiently many private transitions.
-/

namespace OMA.R_arxiv_1909_06914_R2

open MeasureTheory Filter Finset
open scoped Topology
open Classical

/-- The one-letter random map, tested only on the set of letters in a tuple.
The distinctness condition concerns letters, not their cycle lengths. -/
def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    let R (n : ℕ) := ((Fin 1 → Fin n) → Fin n)
    let B {n : ℕ} (g : R n) := (sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
      (s = 1 ∨ ∃ i j, w i ≠ w j) ∧ (∀ i, (fun a : Fin n => g (fun _ => a))^[t] (w i) = w i) ∧
      ∀ u : ℕ, 0 < u → u < t → ¬∀ i, (fun a : Fin n => g (fun _ => a))^[u] (w i) = w i})
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x : ℝ, μ {x} ≠ 1) ∧
      ∀ x : ℝ, μ {x} = 0 →
        Tendsto (fun n : ℕ => ((univ.filter (fun g : R n =>
          (B g : ℝ) / (n : ℝ)^((s : ℝ)/2) ≤ x)).card : ℝ) /
            (Fintype.card (R n) : ℝ)) atTop (𝓝 (μ (Set.Iic x)).toReal)

/-- Common limiting binomial moments including the dependent range
s > r with 2r > s. For positive x the witness can count retained
cycles with expanded length exceeding x times the normalization. -/
def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x : ℝ, μ {x} ≠ 1) ∧
      ∀ x : ℝ, μ {x} = 0 → ∃ c : ℕ → ℝ,
        HasSum (fun j => (-1 : ℝ)^j * c j) (μ (Set.Iic x)).toReal ∧
        ∀ r : ℕ, 2 ≤ r → s < 2*r →
          let R (n : ℕ) := (Fin r → Fin n) → Fin n
          let E {n : ℕ} (g : R n) (w : ZMod s → Fin n) (i : ZMod s) :=
            g (fun j => w (i + (j.val : ZMod s) - ((r-1 : ℕ) : ZMod s)))
          let L {n : ℕ} (g : R n) := sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
            (∀ a : ZMod s, a ≠ 0 → ∃ i, w (i+a) ≠ w i) ∧
            (E g)^[t] w = w ∧ ∀ u : ℕ, 0 < u → u < t → (E g)^[u] w ≠ w}
          let F (n : ℕ) (x : ℝ) := ((univ.filter (fun g : R n =>
            (L g : ℝ) / (n : ℝ)^((s : ℝ)/2) ≤ x)).card : ℝ) / (Fintype.card (R n) : ℝ)
          ∃ Y : ∀ n, R n → ℕ,
            Tendsto (fun n => F n x - ((univ.filter (fun g : R n => Y n g = 0)).card : ℝ)
              / (Fintype.card (R n) : ℝ)) atTop (𝓝 0) ∧
            ∀ j, Tendsto (fun n =>
              (∑ g : R n, ((Y n g).choose j : ℝ)) / (Fintype.card (R n) : ℝ))
              atTop (𝓝 (c j))

/-- Shorter neighborhoods, where the same law need not be assumed. -/
def H3 : Prop :=
  ∀ r s : ℕ, 2 ≤ r → 1 ≤ s → 2*r ≤ s →
    let R (n : ℕ) := (Fin r → Fin n) → Fin n
    let E {n : ℕ} (g : R n) (w : ZMod s → Fin n) (i : ZMod s) :=
      g (fun j => w (i + (j.val : ZMod s) - ((r-1 : ℕ) : ZMod s)))
    let L {n : ℕ} (g : R n) := sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
      (∀ a : ZMod s, a ≠ 0 → ∃ i, w (i+a) ≠ w i) ∧
      (E g)^[t] w = w ∧ ∀ u : ℕ, 0 < u → u < t → (E g)^[u] w ≠ w}
    let F (n : ℕ) (x : ℝ) := ((univ.filter (fun g : R n =>
      (L g : ℝ) / (n : ℝ)^((s : ℝ)/2) ≤ x)).card : ℝ) / (Fintype.card (R n) : ℝ)
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x : ℝ, μ {x} ≠ 1) ∧
      ∀ x : ℝ, μ {x} = 0 →
        Tendsto (fun n : ℕ => F n x) atTop (𝓝 (μ (Set.Iic x)).toReal)

lemma pointwise {s n : ℕ} (g : ((Fin 1 → Fin n) → Fin n)) (w : ZMod s → Fin n) (t : ℕ) :
    (fun w : ZMod s → Fin n => fun i : ZMod s =>
        g (fun j => w (i + (j.val : ZMod s) - ((1-1 : ℕ) : ZMod s))))^[t] w = w ↔ ∀ i, (fun a : Fin n => g (fun _ => a))^[t] (w i) = w i := by
  let E := (fun w : ZMod s → Fin n => fun i : ZMod s =>
        g (fun j => w (i + (j.val : ZMod s) - ((1-1 : ℕ) : ZMod s))))
  let f := (fun a : Fin n => g (fun _ => a))
  have h : ∀ k (i : ZMod s), (E^[k] w) i = f^[k] (w i) := by
    intro k
    induction k with
    | zero => exact fun i => rfl
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
      apply congrArg g
      funext j
      have hj : j.val = 0 := by omega
      simpa [hj] using ih i
  change E^[t] w = w ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [h]

lemma arrange {s n : ℕ} (w : ZMod s → Fin n) (h : (s = 1 ∨ ∃ i j, w i ≠ w j)) :
    ∃ v : ZMod s → Fin n, (∀ a : ZMod s, a ≠ 0 → ∃ i, v (i+a) ≠ v i) ∧
    ∀ P : Fin n → Prop, (∀ i, P (v i)) ↔ ∀ i, P (w i) := by
  rcases h with hs | ⟨a,b,ne⟩
  · subst s
    refine ⟨w, ?_, fun _ => Iff.rfl⟩
    exact fun d nd => False.elim (nd (Subsingleton.elim _ _))
  let v (i : ZMod s) := if i=a then w a else if w i = w a then w b else w i
  have va : v a = w a := by simp [v]
  refine ⟨v, ?_, ?_⟩
  · intro d nd
    have e : a+d ≠ a := fun u => nd (add_left_cancel (u.trans (add_zero a).symm))
    refine ⟨a,?_⟩
    rw [va]
    simp only [v, if_neg e]
    split
    · exact ne.symm
    · assumption
  intro P
  constructor
  · intro hv i
    by_cases eq : w i = w a
    · rw [eq, ← va]; exact hv a
    · have ia : i ≠ a := fun h => eq (by rw [h])
      have hv' := hv i
      simpa [v,ia,eq] using hv'
  · intro hw i
    unfold v
    split
    · exact hw a
    split
    · exact hw b
    · exact hw i

lemma one_site {s n : ℕ} (g : ((Fin 1 → Fin n) → Fin n)) :
    (sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
      (∀ a : ZMod s, a ≠ 0 → ∃ i, w (i+a) ≠ w i) ∧ (fun w : ZMod s → Fin n => fun i : ZMod s =>
        g (fun j => w (i + (j.val : ZMod s) - ((1-1 : ℕ) : ZMod s))))^[t] w = w ∧
      ∀ u : ℕ, 0 < u → u < t → (fun w : ZMod s → Fin n => fun i : ZMod s =>
        g (fun j => w (i + (j.val : ZMod s) - ((1-1 : ℕ) : ZMod s))))^[u] w ≠ w}) = (sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
      (s = 1 ∨ ∃ i j, w i ≠ w j) ∧ (∀ i, (fun a : Fin n => g (fun _ => a))^[t] (w i) = w i) ∧
      ∀ u : ℕ, 0 < u → u < t → ¬∀ i, (fun a : Fin n => g (fun _ => a))^[u] (w i) = w i}) := by
  apply congrArg sSup
  ext t
  change (_ ∧ ∃ w : ZMod s → Fin n, _) ↔ (_ ∧ ∃ w : ZMod s → Fin n, _)
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w,hw,ret,first⟩
    have hit : (s = 1 ∨ ∃ i j, w i ≠ w j) := by
      by_cases e : s=1
      · exact Or.inl e
      obtain ⟨i,hi⟩ := hw 1 (fun h => e (ZMod.one_eq_zero_iff.mp h))
      exact Or.inr ⟨i+1,i,hi⟩
    exact ⟨w,hit,(pointwise g w t).mp ret,
      fun u hu lt ru => first u hu lt ((pointwise g w u).mpr ru)⟩
  · rintro ⟨w,hw,ret,first⟩
    obtain ⟨v,hv,eq⟩ := arrange w hw
    refine ⟨v,hv,(pointwise g v t).mpr ((eq (fun x => (fun a : Fin n => g (fun _ => a))^[t] x = x)).mpr ret), ?_⟩
    intro u hu lt ru
    exact first u hu lt ((eq (fun x => (fun a : Fin n => g (fun _ => a))^[u] x = x)).mp ((pointwise g v u).mp ru))

lemma trunc (m k : ℕ) :
    (∑ j ∈ range (k+1), (-1:ℝ)^j * ((m+1).choose j : ℝ)) =
      (-1:ℝ)^k * (m.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

lemma bonferroni (m k : ℕ) :
    (∑ j ∈ range (2*k+2), (-1:ℝ)^j * (m.choose j : ℝ)) ≤
      (if m=0 then (1:ℝ) else 0) ∧
    (if m=0 then (1:ℝ) else 0) ≤
      ∑ j ∈ range (2*k+1), (-1:ℝ)^j * (m.choose j : ℝ) := by
  cases m with
  | zero =>
    have h : ∀ a : ℕ, (∑ j ∈ range (a+1), (-1:ℝ)^j * (Nat.choose 0 j : ℝ)) = 1 := by
      intro a
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp
      intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      simp
    rw [h (2*k+1),h]
    simp
  | succ m =>
    rw [trunc m (2*k+1),trunc, pow_succ, pow_mul]
    simp

lemma mean_sum {A : Type} [Fintype A] (Y : A → ℕ) (l : ℕ) :
    (∑ j ∈ range l, (-1:ℝ)^j *
      ((∑ a : A, ((Y a).choose j : ℝ)) / (Fintype.card A : ℝ))) =
    (∑ a : A, ∑ j ∈ range l, (-1:ℝ)^j * ((Y a).choose j : ℝ)) /
      (Fintype.card A : ℝ) := by
  simp_rw [← mul_div_assoc,mul_sum]
  rw [← sum_div,sum_comm]

lemma mean_bounds {A : Type} [Fintype A] (Y : A → ℕ) (k : ℕ) :
    (∑ j ∈ range (2*k+2), (-1:ℝ)^j *
      ((∑ a : A, ((Y a).choose j : ℝ)) / (Fintype.card A : ℝ))) ≤
    ((univ.filter (fun a => Y a = 0)).card : ℝ) / (Fintype.card A : ℝ) ∧
    ((univ.filter (fun a => Y a = 0)).card : ℝ) / (Fintype.card A : ℝ) ≤
    (∑ j ∈ range (2*k+1), (-1:ℝ)^j *
      ((∑ a : A, ((Y a).choose j : ℝ)) / (Fintype.card A : ℝ))) := by
  rw [mean_sum,mean_sum,← sum_boole]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun a _ => (bonferroni (Y a) k).1)
    (by positivity), div_le_div_of_nonneg_right
      (sum_le_sum fun a _ => (bonferroni (Y a) k).2) (by positivity)⟩

lemma avoidance {A : ℕ → Type} [∀ n, Fintype (A n)] (Y : ∀ n, A n → ℕ)
    {c : ℕ → ℝ} {p : ℝ}
    (hs : HasSum (fun j => (-1:ℝ)^j*c j) p)
    (hc : ∀ j, Tendsto (fun n =>
      (∑ a : A n, ((Y n a).choose j : ℝ)) / (Fintype.card (A n) : ℝ))
      atTop (𝓝 (c j))) :
    Tendsto (fun n => ((univ.filter (fun a : A n => Y n a = 0)).card : ℝ)
      / (Fintype.card (A n) : ℝ)) atTop (𝓝 p) := by
  have cut (l : ℕ) : Tendsto (fun n =>
      ∑ j ∈ range l, (-1:ℝ)^j *
        ((∑ a : A n, ((Y n a).choose j : ℝ)) / (Fintype.card (A n) : ℝ)))
      atTop (𝓝 (∑ j ∈ range l, (-1:ℝ)^j*c j)) :=
    tendsto_finsetSum _ fun j _ => (hc j).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hs.tendsto_sum_nat) (ε/2) (by positivity))
  have a := hk (2*k+2) (by omega)
  have b := hk (2*k+1) (by omega)
  filter_upwards [Metric.tendsto_nhds.mp (cut (2*k+2)) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (cut (2*k+1)) (ε/2) (by positivity)] with n u v
  obtain ⟨h1,h2⟩ := mean_bounds (Y n) k
  simp only [Real.dist_eq,abs_lt] at a b u v ⊢
  constructor <;> linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1909_06914.main := by
  intro h1 h2 h3 r s hr hs
  by_cases one : r=1
  · subst r
    obtain ⟨μ,hμ,hn,lim⟩ := h1 s hs
    refine ⟨μ,hμ,hn,?_⟩
    intro x hx
    have eq (n : ℕ) :
        ((univ.filter (fun g : ((Fin 1 → Fin n) → Fin n) => (((sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
      (∀ a : ZMod s, a ≠ 0 → ∃ i, w (i+a) ≠ w i) ∧ (fun w : ZMod s → Fin n => fun i : ZMod s =>
        g (fun j => w (i + (j.val : ZMod s) - ((1-1 : ℕ) : ZMod s))))^[t] w = w ∧
      ∀ u : ℕ, 0 < u → u < t → (fun w : ZMod s → Fin n => fun i : ZMod s =>
        g (fun j => w (i + (j.val : ZMod s) - ((1-1 : ℕ) : ZMod s))))^[u] w ≠ w}) : ℕ) : ℝ) /
          (n : ℝ)^((s : ℝ)/2) ≤ x)).card : ℝ) / (Fintype.card ((Fin 1 → Fin n) → Fin n) : ℝ) =
        ((univ.filter (fun g : ((Fin 1 → Fin n) → Fin n) => (((sSup {t : ℕ | 0 < t ∧ ∃ w : ZMod s → Fin n,
      (s = 1 ∨ ∃ i j, w i ≠ w j) ∧ (∀ i, (fun a : Fin n => g (fun _ => a))^[t] (w i) = w i) ∧
      ∀ u : ℕ, 0 < u → u < t → ¬∀ i, (fun a : Fin n => g (fun _ => a))^[u] (w i) = w i}) : ℕ) : ℝ) /
          (n : ℝ)^((s : ℝ)/2) ≤ x)).card : ℝ) / (Fintype.card ((Fin 1 → Fin n) → Fin n) : ℝ) := by
      simp_rw [one_site]
    exact (lim x hx).congr (fun n => (eq n).symm)
  have two : 2 ≤ r := by omega
  by_cases long : s < 2*r
  · obtain ⟨μ,hμ,hn,lim⟩ := h2 s hs
    refine ⟨μ,hμ,hn,?_⟩
    intro x hx
    obtain ⟨c,hc,h⟩ := lim x hx
    obtain ⟨Y,err,mom⟩ := h r two long
    have res := err.add (avoidance Y hc mom)
    simp only [sub_add_cancel, zero_add] at res
    exact res
  exact h3 r s two hs (by omega)

end OMA.R_arxiv_1909_06914_R2
