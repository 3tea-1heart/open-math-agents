import FormalConjectures.Wikipedia.SidorenkoConjecture

-- Credit: @LordMike (original path recurrence and entropy proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a17f7792f170d5775e6ffc9ea53dc3a0b49373c1/proofs/SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy.lean (via LTS Wiki)
-- Source: Blakley and Roy, A Hölder type inequality for symmetric matrices with nonnegative entries (1965)
-- Source: https://homepages.math.uic.edu/~mubayi/papers/counting-treesNov22.2.pdf
/-!
A refinement of Blakley–Roy by degree-weighted logarithms. Write D for
the sum of degrees and H for the sum of d log d. For every a > 0 the
number of walks of length m+1 is at least a^m (D + m(H - D log a)).
In particular one can take a = exp(H/D) when D > 0. Choosing the mean
degree gives the usual Sidorenko bound and a nonnegative correction.
Equality for walks of length at least two forces regularity.
-/

namespace OMA.PathCount
open Finset SimpleGraph Real

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

private def walks : ℕ → W → ℕ
  | 0, _ => 1
  | k+1, x => ∑ y ∈ G.neighborFinset x, walks k y

private lemma count (k : ℕ) [DecidableRel (pathGraph (k+1)).Adj] :
    homCount (pathGraph (k+1)) G = ∑ x, walks G k x := by
  let P (m : ℕ) (f : Fin (m + 1) → W) : Prop := ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)
  have hfib : ∀ m x, (univ.filter fun f : Fin (m + 1) → W => P m f ∧ f 0 = x).card = walks G m x := by
    intro m; induction m with
    | zero =>
      intro x; refine card_eq_one.mpr ⟨fun _ => x, ?_⟩; ext f
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨_, h⟩ => funext fun i => by fin_cases i; exact h,
        fun h => h ▸ ⟨fun i => i.elim0, rfl⟩⟩
    | succ m ih =>
      intro x
      rw [card_eq_sum_card_fiberwise (f := fun f => f (Fin.succ 0)) (t := G.neighborFinset x) fun f hf => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, mem_neighborFinset] at hf ⊢
        rw [← hf.2]; exact hf.1 0]
      refine sum_congr rfl fun y hy => ?_
      rw [← ih y]; rw [mem_neighborFinset] at hy
      refine card_nbij' Fin.tail (Fin.cons (α := fun _ => W) x) ?_ ?_ ?_ ?_
      · intro f hf; simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
        exact ⟨fun i => by simpa only [Fin.tail, ← Fin.succ_castSucc] using hf.1.1 i.succ, hf.2⟩
      · intro g hg; simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
        refine ⟨⟨Fin.cases (by simp [hg.2, hy]) fun j => by simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hg.1 j, rfl⟩,
          by simp [hg.2]⟩
      · intro f hf; simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
        rw [← hf.1.2]; exact Fin.cons_self_tail f
      · intro g _; funext i; simp [Fin.tail]
  have e : (pathGraph (k + 1) →g G) ≃ {f : Fin (k + 1) → W // P k f} :=
    ⟨fun φ => ⟨φ, fun i => φ.map_adj (by rw [pathGraph_adj]; left; simp)⟩,
     fun f => ⟨f.1, fun {u v} h => by
      rw [pathGraph_adj] at h; rcases h with h | h
      · let i : Fin k := ⟨u.1, by omega⟩; convert f.2 i using 2 <;> exact Fin.ext (by simp [i, h])
      · let i : Fin k := ⟨v.1, by omega⟩; convert (f.2 i).symm using 2 <;> exact Fin.ext (by simp [i, h])⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [homCount, Fintype.card_congr e, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  exact sum_congr rfl fun x _ => by rw [← hfib k x, filter_filter]

omit [DecidableEq W] in
private lemma collect (F : W → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, F y = ∑ y, (G.degree y : ℝ) * F y := by
  rw [sum_comm' (t' := univ) (s' := fun y => G.neighborFinset y)]
  · simp
  · intro x y; simp [G.adj_comm]

omit [DecidableEq W] in
private lemma positive (m : ℕ) (x : W) (h : 0 < G.degree x) : 0 < walks G m x := by
  induction m generalizing x with
  | zero => simp [walks]
  | succ m ih =>
    rw [← card_neighborFinset_eq_degree, card_pos] at h
    obtain ⟨y,hy⟩ := h
    exact (ih y (by rw [← card_neighborFinset_eq_degree, card_pos]; exact ⟨x,
      (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hy).symm⟩)).trans_le
        (single_le_sum (f := walks G m) (fun _ _ => Nat.zero_le _) hy)

private lemma tangent {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q * (log p - log q + 1) ≤ p := by
  have h := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at h
  rw [mul_comm, ← le_div_iff₀ hq]
  linarith

omit [DecidableEq W] in
private lemma step (m : ℕ) (x : W) :
    (G.degree x : ℝ) * log (G.degree x) + ∑ y ∈ G.neighborFinset x, log (walks G m y) ≤
      (G.degree x : ℝ) * log (walks G (m+1) x) := by
  rcases (Nat.eq_zero_or_pos (G.degree x)) with hd|hd
  · have hn : G.neighborFinset x = ∅ := by simp [← card_eq_zero,hd]
    simp [hd,hn]
  let d := (G.degree x : ℝ)
  let p := (walks G (m+1) x : ℝ)
  have hd' : 0 < d := by unfold d;exact_mod_cast hd
  have hp : 0 < p := by unfold p;exact_mod_cast positive G _ x hd
  have h := sum_le_sum (s := G.neighborFinset x) fun y hy =>
    tangent (show (0:ℝ) < walks G m y by
      norm_cast
      apply positive
      rw [← card_neighborFinset_eq_degree,card_pos]
      exact ⟨x,(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hy).symm⟩) (div_pos hp hd')
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    card_neighborFinset_eq_degree,nsmul_eq_mul,nsmul_eq_mul,log_div hp.ne' hd'.ne',← Nat.cast_sum] at h
  change p / d * (_ - d * _ + d * 1) ≤ p at h
  rw [div_mul_eq_mul_div,div_le_iff₀ hd'] at h
  have := le_of_mul_le_mul_left h hp
  change d * log d + _ ≤ d * log p
  linarith

theorem walk_bound (m : ℕ) [DecidableRel (pathGraph (m+2)).Adj] (a : ℝ) (ha : 0 < a) :
    a^m * ((∑ x, (G.degree x : ℝ)) + m *
      ((∑ x, (G.degree x : ℝ) * log (G.degree x)) - (∑ x, (G.degree x : ℝ)) * log a)) ≤
      homCount (pathGraph (m+2)) G := by
  have hlog (k : ℕ) : (k:ℝ) * ∑ x, (G.degree x : ℝ) * log (G.degree x) ≤
      ∑ x, (G.degree x : ℝ) * log (walks G k x) := by
    induction k with
    | zero => simp [walks]
    | succ k ih =>
      have h := sum_le_sum (s := univ) (fun x _ => step G k x)
      rw [sum_add_distrib, collect] at h
      push_cast
      linarith
  have h := sum_le_sum (s := univ) fun x _ =>
    show (G.degree x:ℝ) * (a^m * (log (walks G m x) - log (a^m) + 1)) ≤
      G.degree x * (walks G m x:ℝ) by
      rcases Nat.eq_zero_or_pos (G.degree x) with h|h
      · simp [h]
      · exact mul_le_mul_of_nonneg_left
          (tangent (by exact_mod_cast positive G _ x h) (by positivity)) (by positivity)
  simp only [show ∀ u z : ℝ, u * (a^m * z) = a^m * (u*z) by intros; ring, ← mul_sum] at h
  simp only [log_pow,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul] at h
  rw [count, Nat.cast_sum, show (∑ x, (walks G (m+1) x:ℝ)) = ∑ y, (G.degree y:ℝ) * walks G m y by
    rw [← collect];simp [walks]]
  linarith [mul_le_mul_of_nonneg_left (hlog m) (show 0 ≤ a^m by positivity)]

/-- Entropy bound with degree-biased geometric mean. -/
theorem entropy_bound (m : ℕ) [DecidableRel (pathGraph (m+2)).Adj]
    (hd : 0 < ∑ x, (G.degree x : ℝ)) :
    (∑ x, (G.degree x : ℝ)) *
      exp ((∑ x, (G.degree x : ℝ)*log (G.degree x)) / (∑ x, (G.degree x : ℝ))) ^ m ≤
      homCount (pathGraph (m+2)) G := by
  let H := ∑ x, (G.degree x : ℝ)*log (G.degree x)
  have h := walk_bound G m _ (exp_pos (H / ∑ x, (G.degree x : ℝ)))
  rw [log_exp,mul_div_cancel₀ _ hd.ne',show (∑ x, (G.degree x : ℝ)*log (G.degree x)) = H from rfl,
    sub_self,mul_zero,add_zero,mul_comm] at h
  exact h

/-- Equality at any length at least two forces every degree to equal the mean. -/
theorem mean_bound (m : ℕ) [DecidableRel (pathGraph (m+2)).Adj] [Nonempty W] :
    let D := ∑ x, (G.degree x : ℝ)
    let a := D / Fintype.card W
    D * a^m ≤ homCount (pathGraph (m+2)) G ∧
    (0 < m → D * a^m = homCount (pathGraph (m+2)) G → ∀ x, (G.degree x : ℝ) = a) := by
  intro D a
  have hN : (0:ℝ) < Fintype.card W := by positivity
  have hD : 0 ≤ D := by unfold D; positivity
  rcases hD.eq_or_lt with h|h
  · have ha : a = 0 := by simp [a,← h]
    rw [← h,zero_mul,ha]
    refine ⟨by positivity, fun _ _ x => le_antisymm ?_ (by positivity)⟩
    exact (single_le_sum (f := fun v => (G.degree v : ℝ)) (fun _ _ => by positivity)
      (mem_univ x)).trans h.ge
  have ha := div_pos h hN
  let F (x : W) := (G.degree x : ℝ) * (log a - log (G.degree x) + 1)
  have hf (x : W) (_ : x ∈ univ) : F x ≤ a := by
    rcases Nat.eq_zero_or_pos (G.degree x) with hx|hx
    · simpa [F,hx] using ha.le
    · exact tangent ha (by exact_mod_cast hx)
  let H := ∑ x, (G.degree x : ℝ)*log (G.degree x)
  have he : (∑ x : W, a) - (∑ x, F x) = H - D * log a := by
    have he : Fintype.card W * a = D := by unfold a;field_simp
    simp only [F,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,
      sum_const,card_univ,nsmul_eq_mul,he]
    unfold H D
    ring
  have hw := walk_bound G m a ha
  constructor
  · refine le_trans ?_ hw
    rw [mul_comm D]
    have hp := sub_nonneg.mpr (sum_le_sum hf)
    rw [he] at hp
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by positivity) hp))
      (pow_nonneg ha.le _)
  intro hm eq x
  by_contra hx
  have hl : F x < a := by
    rcases Nat.eq_zero_or_pos (G.degree x) with hd|hd
    · simpa [F,hd] using ha
    have hp : (0:ℝ) < G.degree x := by exact_mod_cast hd
    have ht := log_lt_sub_one_of_pos (div_pos ha hp) (by
      intro ht;exact hx ((div_eq_one_iff_eq hp.ne').mp ht).symm)
    rw [log_div ha.ne' hp.ne'] at ht
    unfold F
    rw [mul_comm,← lt_div_iff₀ hp]
    linarith
  have hp := sub_pos.mpr (sum_lt_sum hf ⟨x,mem_univ _,hl⟩)
  rw [he] at hp
  rw [← eq,mul_comm D (a^m)] at hw
  exact (not_lt_of_ge hw) (mul_lt_mul_of_pos_left
    (lt_add_of_pos_right D (mul_pos (show (0:ℝ) < m by exact_mod_cast hm) hp)) (pow_pos ha m))

end OMA.PathCount

open SimpleGraph Finset OMA.PathCount in
theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy := by
  intro n _ W _ _ _ G _
  have hL : homDensity (completeGraph (Fin 2)) G =
      (∑ c : W, (G.degree c : ℝ)) / (Fintype.card W : ℝ)^2 := by
    rw [homDensity, SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
      ← G.sum_degrees_eq_twice_card_edges]
    simp
  rcases n with _|k
  · have h0 : (pathGraph 0).edgeFinset.card = 0 := card_eq_zero.mpr <|
      eq_empty_of_forall_notMem fun e _ => Sym2.ind (fun u _ => u.elim0) e
    have h1 : homCount (pathGraph 0) G = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun _ => RelHom.ext fun i => i.elim0⟩
    rw [h0,pow_zero,homDensity,h1]; simp
  have hpe : k ≤ (pathGraph (k+1)).edgeFinset.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin,card_edgeSet,add_le_add_iff_right] using
      (pathGraph_connected k).card_vert_le_card_edgeSet_add_one
  refine le_trans (pow_le_pow_of_le_one (by rw [hL];positivity) (homDensity_le_one ..) hpe) ?_
  rw [hL,homDensity,Fintype.card_fin]
  cases k with
  | zero =>
    rw [count]
    simp [walks]
  | succ m =>
    have h := (mean_bound G m).1
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h
    rw [div_pow,div_pow,pow_succ,pow_succ]
    field_simp
    ring
