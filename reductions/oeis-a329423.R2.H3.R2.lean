import OMAReductions.R_oeis_a329423_R2

-- Reduction of oeis-a329423.R2.H3
-- Credit: @William7743
-- Source: https://oeis.org/A329423
-- Uses visited, fresh_label and sparse from @AvPrince26's R2.

/-!
Write t i for the visit time of the site i+1. The cutoff N below is
spatial: it does not require that the first N visits lie in [1,N].

If a prime d is absent, t(i+d) < t(i) forces a prime departure
from i+d+1. These departures have distinct lengths below N. If a
composite d is absent, the reverse inequality forces either a prime
departure or a label at most d. Thus, apart from a sparse set, the
differences at lag d have one sign. Telescoping and Cauchy-Schwarz
give a finite obstruction using only the visit times.

The two open estimates concern the second moment of visit times and
the absolute variation at fixed lag. Together they would force every
label, even without the premise that a particular square occurs.
-/

namespace OMA.R_oeis_a329423_R2_H3_R2

open Finset OMA.S_oeis_a329423 OMA.R_oeis_a329423_R2


private lemma telescoping (n : ℕ) (u v : ℕ → ℕ) :
    (∑ i ∈ range n, Nat.dist (u i) (v i)) + (∑ i ∈ range n, u i) ≤
      (∑ i ∈ range n, v i) + 2 * ∑ i ∈ (range n).filter (fun i => v i < u i), u i := by
  rw [sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : v i < u i
  · rw [if_pos h, Nat.dist_eq_sub_of_le_right h.le]
    omega
  · rw [if_neg h, Nat.dist_eq_sub_of_le (by omega)]
    omega

private lemma energy (f : ℕ → ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℕ)) f

private lemma combine (v b c h : ℕ) (hv : v ≤ b + 2*c)
    (hb : b^2 ≤ h) (hc : c^2 ≤ h) : v^2 ≤ 9*h := by
  rcases le_total b c with hbc|hcb
  · have hl : v ≤ 3*c := by omega
    have := Nat.pow_le_pow_left hl 2
    nlinarith
  · have hl : v ≤ 3*b := by omega
    have := Nat.pow_le_pow_left hl 2
    nlinarith

/-- The cost of variation when only a few comparisons go against the trend. -/
private lemma variation (n E M : ℕ) (u v : ℕ → ℕ) (b : ℕ)
    (hshift : (∑ i ∈ range n, v i) ≤ (∑ i ∈ range n, u i) + b)
    (he : (∑ i ∈ range n, (u i)^2) ≤ E)
    (hb : b^2 ≤ M*E)
    (hd : ((range n).filter (fun i => v i < u i)).card ≤ M) :
    (∑ i ∈ range n, Nat.dist (u i) (v i))^2 ≤ 9*(M*E) := by
  let D := (range n).filter (fun i => v i < u i)
  apply combine _ b (∑ i ∈ D, u i)
  · have h := telescoping n u v
    unfold D
    omega
  · exact hb
  · exact (energy u D).trans (Nat.mul_le_mul hd
      ((sum_le_sum_of_subset (filter_subset _ _)).trans he))

section
variable {x l t : ℕ → ℕ} (x0 : x 0 = 1) (l0 : l 0 = 1)
  (step : ∀ i, x (i+1) = nextPosition (x i) (l i))
  (rule : ∀ i, greedyChoice x l (i+1))
  {N T : ℕ} (ht : ∀ i < N, x (t i) = i+1 ∧ t i < T)

include x0 l0 step rule ht in
private lemma obstruction (d a b : ℕ) (hd : 1 < d) (miss : ∀ i < T, l i ≠ d)
    (hu : a < N) (hv : b < N)
    (ha : nextPosition (a+1) d = b+1) (h : t a < t b) :
    ((l (t a)).Prime ∧ l (t a) ≤ a) ∨ l (t a) ≤ d := by
  by_cases hp : (l (t a)).Prime
  · left
    have hpos := (visited x0 l0 step rule).1 (t a+1)
    rw [step,(ht a hu).1,nextPosition,if_pos hp] at hpos
    exact ⟨hp,by omega⟩
  right
  by_cases hz : t a = 0
  · rw [hz,l0]; omega
  have hav : available x l (t a) d := by
    refine ⟨hd,fun i hi => miss i (hi.trans (ht a hu).2), ?_, ?_⟩
    · rw [(ht a hu).1,ha]; omega
    · intro j hj he
      rw [(ht a hu).1,ha,← (ht b hv).1] at he
      have := (visited x0 l0 step rule).2 he
      omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hi] at hp hav ⊢
  have g := (rule i).2
  rw [if_neg hp] at g
  exact g.2 d hav

include rule ht in
private lemma source_count (s : Finset ℕ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (d : ℕ) (hle : ∀ i ∈ s, f i < N) (hs : ∀ i ∈ s,
      ((l (t (f i))).Prime ∧ l (t (f i)) ≤ N) ∨ l (t (f i)) ≤ d) :
    s.card ≤ N.primeCounting + (d+1) := by
  calc
    _ ≤ (N.primesLE ∪ range (d+1)).card := by
      apply card_le_card_of_injOn (fun i => l (t (f i)))
      · intro i h
        rcases hs i h with ⟨hp,hb⟩|hl
        · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hb,hp⟩)
        · exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le hl))
      · intro i hi j hj he
        have h := congrArg x (fresh_label rule he)
        change x (t (f i)) = x (t (f j)) at h
        rw [(ht _ (hle i hi)).1, (ht _ (hle j hj)).1] at h
        exact hf (Nat.succ.inj h)
    _ ≤ _ := by simpa only [Nat.primesLE_card_eq_primeCounting,card_range] using
      card_union_le N.primesLE (range (d+1))


include x0 l0 step rule ht in
/-- Count comparisons going against the order forced by a missing label.
Only coverage of the sites 1,...,N before time T is required. -/
lemma omission_count (d : ℕ) (hd : 1 < d) (miss : ∀ i < T, l i ≠ d) :
    ((range (N-d)).filter (fun i => if d.Prime then t (i+d) < t i else t i < t (i+d))).card
      ≤ N.primeCounting + (d+1) := by
  by_cases hp : d.Prime
  · simp only [if_pos hp]
    apply source_count rule ht _ (fun i => i+d)
      (fun i j he => Nat.add_right_cancel he) d
    · intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      omega
    · intro i hi
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      have hlt := mem_range.mp hi
      have hv := obstruction x0 l0 step rule ht d (i+d) i hd miss (by omega) (by omega)
        (by rw [nextPosition,if_pos hp];omega) hh
      exact hv.imp_left (fun h => ⟨h.1,h.2.trans (by omega)⟩)
  · simp only [if_neg hp]
    apply source_count rule ht _ id Function.injective_id d
    · intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      exact lt_of_lt_of_le this (Nat.sub_le N d)
    · intro i hi
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      have hlt := mem_range.mp hi
      have hv := obstruction x0 l0 step rule ht d i (i+d) hd miss (by omega) (by omega)
        (by rw [nextPosition,if_neg hp];omega) hh
      exact hv.imp_left (fun h => ⟨h.1,h.2.trans (by omega)⟩)

include x0 l0 step rule ht in
/-- A single violated inequality certifies the presence of label d.
No assumption on the asymptotic statistics of the walk is needed. -/
lemma omission_bound (d : ℕ) (hd : 1 < d) (hle : d ≤ N) (miss : ∀ i < T, l i ≠ d) :
    (∑ i ∈ range (N-d), Nat.dist (t i) (t (i+d)))^2 ≤
      9*((N.primeCounting + (d+1)) * ∑ i ∈ range N, (t i)^2) := by
  let n := N-d
  let u (i : ℕ) := t (i+d)
  let E := ∑ i ∈ range N, (t i)^2
  let M := N.primeCounting + (d+1)
  have hnd : n+d = N := Nat.sub_add_cancel hle
  have hdn : d+n = N := by omega
  have hmain := sum_range_add t d n
  rw [hdn] at hmain
  simp only [add_comm d] at hmain
  have hbase := sum_range_add t n d
  rw [hnd] at hbase
  have hsq := sum_range_add (fun i => (t i)^2) d n
  rw [hdn] at hsq
  simp only [add_comm d] at hsq
  have hsq' := sum_range_add (fun i => (t i)^2) n d
  rw [hnd] at hsq'
  have hm : (range d).card ≤ M := by rw [card_range]; unfold M; omega
  have hc := omission_count x0 l0 step rule ht d hd miss
  by_cases hp : d.Prime
  · apply variation n E M t u (∑ i ∈ range d, t (n+i))
    · unfold u; omega
    · exact sum_le_sum_of_subset (range_mono (by omega))
    · apply (energy (fun i => t (n+i)) (range d)).trans
      apply Nat.mul_le_mul hm
      unfold E; omega
    · simpa only [if_pos hp] using hc
  · simp_rw [Nat.dist_comm (t _) (t (_+d))]
    apply variation n E M u t (∑ i ∈ range d, t i)
    · unfold u; omega
    · unfold E u; omega
    · exact (energy t (range d)).trans (Nat.mul_le_mul hm
        (sum_le_sum_of_subset (range_mono hle)))
    · simpa only [if_neg hp] using hc
end

/-- The mean square of the first N spatial visit times is O(N²).
The ordering t is indexed by site minus one, starting with t 0 = 0. -/
def H1 : Prop :=
  ∀ x l t : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ i, x (t i) = i+1) →
    ∃ C A : ℕ, ∀ N : ℕ, A ≤ N → (∑ i ∈ range N, (t i)^2) ≤ C*N^3

/-- At each fixed lag d > 1 the total absolute variation over sites
through N has a quadratic lower bound. The constant may depend on d. -/
def H2 : Prop :=
  ∀ x l t : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ i, x (t i) = i+1) →
    ∀ d : ℕ, 1 < d → ∃ K A : ℕ, ∀ N : ℕ, A ≤ N →
      N^2 ≤ K * ∑ i ∈ range (N-d), Nat.dist (t i) (t (i+d))


private lemma large_cutoff (L d A : ℕ) :
    ∃ N : ℕ, A ≤ N ∧ d ≤ N ∧ L*(N.primeCounting+(d+1)) < N := by
  obtain ⟨N,hN,hπ⟩ := sparse (2*L) 1 (A+d+2*L*(d+1)) (by decide)
  rw [one_mul] at hπ
  refine ⟨N,by omega,by omega,?_⟩
  nlinarith only [hN,hπ,Nat.zero_le A,Nat.zero_le d]

private lemma compare_growth (N E M V C K : ℕ)
    (he : E ≤ C*N^3) (hv : N^2 ≤ K*V) (hb : V^2 ≤ 9*(M*E))
    (hlt : (9*K^2*C)*M < N) : False := by
  have hp : 0 < N := by omega
  have hle : N*N^3 ≤ ((9*K^2*C)*M)*N^3 := by
    calc
      _ = (N^2)^2 := by ring
      _ ≤ (K*V)^2 := Nat.pow_le_pow_left hv 2
      _ = K^2 * V^2 := mul_pow K V 2
      _ ≤ K^2 * (9 * (M * (C*N^3))) :=
        Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)))
      _ = _ := by ring
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < N^3))) hle

/-- The estimates suffice for full label coverage on any covering walk. -/
lemma all_labels (h1 : H1) (h2 : H2) (x l : ℕ → ℕ) (x0 : x 0 = 1) (l0 : l 0 = 1)
    (step : ∀ i, x (i+1) = nextPosition (x i) (l i))
    (rule : ∀ i, greedyChoice x l (i+1))
    (cover : ∀ a : ℕ, 0 < a → ∃ i, x i = a) (d : ℕ) (hd : 0 < d) :
    ∃ i, l i = d := by
  by_cases h : d = 1
  · exact ⟨0, l0.trans h.symm⟩
  have hd' : 1 < d := by omega
  have existsTime : ∀ i : ℕ, ∃ j, x j = i+1 := fun i => cover (i+1) (by omega)
  choose t ht using existsTime
  obtain ⟨C,A,hE⟩ := h1 x l t x0 l0 step rule ht
  obtain ⟨K,B,hV⟩ := h2 x l t x0 l0 step rule ht d hd'
  obtain ⟨N,hN,hle,hlt⟩ := large_cutoff (9*K^2*C) d (A+B)
  let T := (range N).sup t + 1
  have htimes : ∀ i < N, x (t i) = i+1 ∧ t i < T := by
    intro i hi
    exact ⟨ht i, Nat.lt_succ_of_le (le_sup (f := t) (mem_range.mpr hi))⟩
  by_contra! miss
  exact compare_growth _ _ _ _ _ _ (hE N (by omega)) (hV N (by omega))
    (omission_bound x0 l0 step rule htimes d hd' hle (fun i _ => miss i)) hlt

theorem main : H1 → H2 → OMA.R_oeis_a329423_R2.H3 := by
  intro h1 h2 x l x0 l0 step rule cover _i P hp _hsq
  exact all_labels h1 h2 x l x0 l0 step rule cover P hp.pos

end OMA.R_oeis_a329423_R2_H3_R2
