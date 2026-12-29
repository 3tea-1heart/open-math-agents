import OMAReductions.R_Erdos82_erdos_82_R1_H2_R1_H2_R1

-- Reduction Erdos82.erdos_82.R1.H2.R1.H2.R1.H1.R1 of step Erdos82.erdos_82.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos82_erdos_82_R1_H2_R1_H2_R1_H1_R1

open Filter Finset SimpleGraph
open scoped Classical

/-!
For fixed even order t, F t w h counts sets in which the degrees outside at
most h exceptions lie in one of the progressions d, d+2, ..., d+2w.
All degrees are computed before discarding any exceptions.

H1 halves the number of steps in this progression. H2 halves the exception
allowance. Each estimate is conditional on a large count at the preceding
scale. Neither estimate changes the order t.
-/

def H1 : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2^k)),
    G.indepNum < 301*k → G.cliqueNum < 301*k →
    ∀ T : Finset (Fin (2^k)), 2^(7*(k/8)) ≤ T.card →
    (∀ x ∈ T, ∀ y ∈ T,
        ((T.filter (fun v => G.Adj x v)).card : ℝ) ≤
          (T.filter (fun v => G.Adj y v)).card + 16*(1/(r:ℝ))*T.card) →
    let F := fun (t w h : ℕ) =>
        ((T.powersetCard t).filter fun S =>
          ∃ D ⊆ S, D.card ≤ h ∧ ∃ d : ℕ, ∀ u ∈ S \ D,
            ∃ j ≤ w, (S.filter (fun v => G.Adj u v)).card = d+2*j).card
    ∀ t ≤ 302*k, Even t → 0 < t → ∀ i : ℕ, i ≤ 20 →
      2^(k/4*t + (2*i+2)*(2048*k)) ≤ F t (2^i) (2^i) →
      2^(k/4*t + (2*i+1)*(2048*k)) ≤ F t (2^i/2) (2^i)

def H2 : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2^k)),
    G.indepNum < 301*k → G.cliqueNum < 301*k →
    ∀ T : Finset (Fin (2^k)), 2^(7*(k/8)) ≤ T.card →
    (∀ x ∈ T, ∀ y ∈ T,
        ((T.filter (fun v => G.Adj x v)).card : ℝ) ≤
          (T.filter (fun v => G.Adj y v)).card + 16*(1/(r:ℝ))*T.card) →
    let F := fun (t w h : ℕ) =>
        ((T.powersetCard t).filter fun S =>
          ∃ D ⊆ S, D.card ≤ h ∧ ∃ d : ℕ, ∀ u ∈ S \ D,
            ∃ j ≤ w, (S.filter (fun v => G.Adj u v)).card = d+2*j).card
    ∀ t ≤ 302*k, Even t → 0 < t → ∀ i : ℕ, i ≤ 20 →
      2^(k/4*t + (2*i+1)*(2048*k)) ≤ F t (2^i/2) (2^i) →
      2^(k/4*t + (2*i)*(2048*k)) ≤ F t (2^i/2) (2^i/2)

lemma split_degree {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (h : Disjoint A B) (u : V) :
    ((A∪B).filter fun v => G.Adj u v).card =
      (A.filter fun v => G.Adj u v).card + (B.filter fun v => G.Adj u v).card := by
  rw [filter_union,card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

-- Deleting a low-degree batch raises density. If there is no such batch,
-- summing degrees bounds both tails and gives a large set of small spread.
set_option maxHeartbeats 3000000 in
lemma uniform_core {k r : ℕ} (G : SimpleGraph (Fin (2^k))) (hr : 10 ≤ r)
    (hk : 8*(r^4+1) ≤ k) :
    ∃ T : Finset (Fin (2^k)), 2^(7*(k/8)) ≤ T.card ∧
    (∀ x ∈ T, ∀ y ∈ T,
        ((T.filter (fun v => G.Adj x v)).card : ℝ) ≤
          (T.filter (fun v => G.Adj y v)).card + 16*(1/(r:ℝ))*T.card) := by
  let V := Fin (2^k)
  let deg (G : SimpleGraph V) (s : Finset V) (u : V) :=
    (s.filter fun v => G.Adj u v).card

  have deg_union (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (u : V) :
      deg G (A ∪ B) u = deg G A u + deg G B u := split_degree G A B h u

  let W (G : SimpleGraph V) (A B : Finset V) : ℝ :=
    ∑ u ∈ A, (deg G B u : ℝ)

  have d_le (G : SimpleGraph V) (B : Finset V) (u : V) : deg G B u ≤ B.card :=
    card_filter_le _ _

  have W_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ W G A B := by
    unfold W
    exact sum_nonneg fun i _ => Nat.cast_nonneg _

  have W_symm (G : SimpleGraph V) (A B : Finset V) : W G A B = W G B A := by
    simp only [W, deg, ← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp only [G.adj_comm x y]

  have W_add (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (S : Finset V) :
      W G (A ∪ B) S = W G A S + W G B S := by
    simp only [W,sum_union h]

  have loss (G : SimpleGraph V) {A S : Finset V} (ha : A ⊆ S) :
      W G S S - 2*W G A S ≤ W G (S \ A) (S \ A) := by
    have dis : Disjoint A (S \ A) := disjoint_sdiff_self_right
    have h (T : Finset V) : W G S T = W G A T + W G (S \ A) T := by
      simpa only [union_sdiff_of_subset ha] using W_add G dis T
    linarith [h S,h A,h (S \ A), W_symm G S A, W_symm G S (S \ A), W_symm G A (S \ A), W_nonneg G A A]

  let dens (G : SimpleGraph V) (S : Finset V) : ℝ :=
    W G S S / (S.card : ℝ)^2

  have dens_mul (G : SimpleGraph V) {S : Finset V} (hs : 0 < S.card) :
      dens G S * (S.card : ℝ)^2 = W G S S := by
    have hp : (0 : ℝ) < S.card := by exact_mod_cast hs
    exact div_mul_cancel₀ _ (by positivity)

  have dens_le (G : SimpleGraph V) (S : Finset V) : dens G S ≤ 1 := by
    by_cases h : S.card = 0
    · simp [dens,h]
    have hp : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    calc
      W G S S ≤ ∑ _u ∈ S, (S.card : ℝ) :=
        sum_le_sum fun u _ => by exact_mod_cast d_le G S u
      _ = _ := by simp [sq]

  have gain_arith {p n b q : ℝ} (hp : p ≤ 1) (hn : 0 < n) (hq : 0 < q)
      (hl : q^2*n ≤ b) (hb : b ≤ 2*q^2*n) (hbn : b ≤ n) :
      (p+q^4)*(n-b)^2 ≤ p*n^2 - 2*(b*((p-2*q^2)*n)) := by
    have pb : p*b^2 ≤ b^2 := mul_le_of_le_one_left (sq_nonneg _) hp
    have b0 : 0 ≤ b := le_trans (by positivity) hl
    have h₁ := mul_le_mul_of_nonneg_left hb b0
    have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ q^2*n by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hbn)
        (sub_le_self n b0) 2) (show 0 ≤ q^4 by positivity)
    linarith [show 0 ≤ q^4*n^2 by positivity]

  have gain_from_low (G : SimpleGraph V) (S : Finset V) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/10)
      (hn : 1 ≤ q^2*(S.card : ℝ))
      (hlow : q^2*(S.card : ℝ) ≤
        ((S.filter fun v => (deg G S v : ℝ) < (dens G S-2*q^2)*S.card).card : ℝ)) :
      ∃ T ⊆ S, S.card ≤ 2*T.card ∧ dens G S+q^4 ≤ dens G T := by
    let L := S.filter fun v => (deg G S v : ℝ) < (dens G S-2*q^2)*S.card
    let n := (S.card : ℝ)
    have hs : 0 < S.card := by
      by_contra! hs
      rw [Nat.eq_zero_of_le_zero hs, Nat.cast_zero, mul_zero] at hn
      norm_num at hn
    have hn' : 0 < n := by unfold n; exact_mod_cast hs
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hlow)
    have has : A ⊆ S := ha.trans (filter_subset _ _)
    have hlo : q^2*n ≤ A.card := by rw [hc]; exact Nat.le_ceil _
    have hhi : (A.card : ℝ) ≤ 2*q^2*n := by
      rw [hc]
      have h' := Nat.ceil_lt_add_one (show 0 ≤ q^2*n by positivity)
      change 1 ≤ q^2*n at hn
      linarith
    have hhalf : 2*(A.card : ℝ) ≤ n := by
      have hq2 : 4*q^2 ≤ 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hq2 hn'.le]
    have hhalf' : 2*A.card ≤ S.card := by unfold n at hhalf; exact_mod_cast hhalf
    have hct := card_sdiff_add_card_eq_card has
    refine ⟨S \ A,sdiff_subset,by omega,?_⟩
    have ht : (0 : ℝ) < (S \ A).card := by exact_mod_cast (show 0 < (S \ A).card by omega)
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    have hx : ((S \ A).card : ℝ) = n - (A.card : ℝ) := by
      rw [eq_sub_iff_add_eq]
      unfold n
      exact_mod_cast hct
    have hw : W G A S ≤ (A.card : ℝ)*((dens G S-2*q^2)*n) := by
      simpa only [W,sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := A) (f := fun u => (deg G S u : ℝ))
          (g := fun _ => (dens G S-2*q^2)*n)
          (fun u hu => (mem_filter.mp (ha hu)).2.le))
    rw [hx]
    refine (gain_arith (dens_le G S) hn' hq hlo hhi (by linarith)).trans ?_
    unfold n
    rw [dens_mul G hs]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) _).trans
      (loss G has)

  have degree_drop (G : SimpleGraph V) (S R : Finset V) (u : V) :
      deg G (S \ R) u ≤ deg G S u ∧ deg G S u ≤ deg G (S \ R) u + R.card := by
    have h : Disjoint (S \ R) (S ∩ R) := by
      exact disjoint_left.mpr (fun v hv h' => (mem_sdiff.mp hv).2 (mem_inter.mp h').2)
    have hs : (S \ R) ∪ (S ∩ R) = S := by ext; simp; tauto
    have he := deg_union G h u
    rw [hs] at he
    have hl := (d_le G (S ∩ R) u).trans (card_le_card inter_subset_right)
    omega

  let closeDeg (G : SimpleGraph V) (S : Finset V) (q : ℝ) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, (deg G S x : ℝ) ≤ deg G S y + 16*q*S.card

  have low_or_close (G : SimpleGraph V) (S : Finset V) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/10)
      (hs : 0 < S.card)
      (hlow : ((S.filter fun v => (deg G S v : ℝ) < (dens G S-2*q^2)*S.card).card : ℝ)
        ≤ q^2*(S.card : ℝ)) :
      ∃ T ⊆ S, S.card ≤ 2*T.card ∧ closeDeg G T q := by
    let n : ℝ := S.card
    let p := dens G S
    let l := fun u => (deg G S u : ℝ) < (p-2*q^2)*n
    let h := fun u => (p+4*q)*n < (deg G S u : ℝ)
    let L := S.filter l
    let H := S.filter h
    have hn : 0 < n := by unfold n; exact_mod_cast hs
    have hp : p ≤ 1 := dens_le G _
    have loc (u : V) :
        (p-2*q^2)*n + (if h u then 1 else 0)* (4*q*n) ≤
        (deg G S u : ℝ) + (if l u then 1 else 0)*n := by
      have h₀ : 0 ≤ (deg G S u : ℝ) := Nat.cast_nonneg _
      have e : 0 ≤ q^2*n := by positivity
      split_ifs with hh hl hl
      · unfold h at hh
        linarith
      · unfold h at hh
        linarith
      · linarith [mul_le_mul_of_nonneg_right hp hn.le]
      · exact (by simpa using (le_of_not_gt hl : (p-2*q^2)*n ≤ _))
    have tot := sum_le_sum (s := S) (fun u _ => loc u)
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
        ← sum_mul,← sum_mul,sum_boole,sum_boole] at tot
    change n*((p-2*q^2)*n)+(H.card : ℝ)*(4*q*n) ≤ W G S S+(L.card : ℝ)*n at tot
    have e : p*n^2 = W G S S := dens_mul G hs
    change (L.card : ℝ) ≤ q^2*n at hlow
    have hh : (H.card : ℝ) ≤ q*n := by
      apply le_of_mul_le_mul_right _ (show 0 < q*n by positivity)
      linarith [mul_le_mul_of_nonneg_right hlow hn.le, show 0 ≤ q^2*n^2 by positivity]
    let R := L ∪ H
    have hR : (R.card : ℝ) ≤ 2*q*n := by
      have c : (R.card : ℝ) ≤ (L.card : ℝ) + H.card := by exact_mod_cast card_union_le L H
      have h₂ : q^2 ≤ q := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h₂ hn.le]
    have hsub : R ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have hcard := card_sdiff_add_card_eq_card hsub
    have hhalf : 2*R.card ≤ S.card := by
      have h : 2*(R.card : ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right hq' hn.le]
      unfold n at h
      exact_mod_cast h
    have ht : n ≤ 2*((S \ R).card : ℝ) := by
      unfold n
      exact_mod_cast (by omega : S.card ≤ 2*(S \ R).card)
    refine ⟨S \ R,sdiff_subset,by omega,?_⟩
    intro x hx y hy
    have hx' : (deg G S x : ℝ) ≤ (p+4*q)*n := by
      apply le_of_not_gt
      intro he
      exact (mem_sdiff.mp hx).2 (mem_union_right L (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩))
    have hy' : (p-2*q^2)*n ≤ (deg G S y : ℝ) := by
      apply le_of_not_gt
      intro he
      exact (mem_sdiff.mp hy).2 (mem_union_left H (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,he⟩))
    have a : (deg G (S \ R) x : ℝ) ≤ deg G S x := by exact_mod_cast (degree_drop G S R x).1
    have b : (deg G S y : ℝ) ≤ deg G (S \ R) y + (R.card : ℝ) := by
      exact_mod_cast (degree_drop G S R y).2
    have h₂ : q^2 ≤ q := by nlinarith
    linarith [mul_le_mul_of_nonneg_left ht hq.le, mul_le_mul_of_nonneg_right h₂ hn.le]

  have iterate (G : SimpleGraph V) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/10)
      {L : ℕ} (hl : 1 ≤ q^2*(L : ℝ)) (m : ℕ) (S : Finset V)
      (hs : 2^m * L ≤ S.card) :
      (∃ T ⊆ S, L ≤ T.card ∧ closeDeg G T q) ∨ dens G S + (m : ℝ)*q^4 ≤ 1 := by
    induction m generalizing S with
    | zero => exact Or.inr (by simpa using dens_le G S)
    | succ m ih =>
      have h₂ : 2^m*L ≤ S.card/2 := by
        rw [pow_succ, mul_right_comm] at hs
        omega
      have h₁ : L ≤ 2^m * L := Nat.le_mul_of_pos_left _ (by positivity)
      have h₀ : L ≤ S.card := by omega
      have hn : 1 ≤ q^2*(S.card : ℝ) :=
        hl.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₀) (sq_nonneg q))
      have hp : 0 < S.card := by
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at hn
        norm_num at hn
      rcases le_total (q^2*(S.card : ℝ))
          ((S.filter fun v => (deg G S v : ℝ) < (dens G S-2*q^2)*S.card).card : ℝ)
        with hlow|hlow
      · obtain ⟨T,ht,hsize,hd⟩ := gain_from_low G S hq hq' hn hlow
        rcases ih T (by omega) with ⟨U,hu,hul,hc⟩|h
        · exact Or.inl ⟨U,hu.trans ht,hul,hc⟩
        · right
          push_cast
          linarith
      · obtain ⟨T,ht,hsize,hc⟩ := low_or_close G S hq hq' hp hlow
        exact Or.inl ⟨T,ht,by omega,hc⟩

  have large_close (G : SimpleGraph V) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/10)
      {L m : ℕ} (hl : 1 ≤ q^2*(L : ℝ)) (hm : 1 < (m : ℝ)*q^4)
      (S : Finset V) (hs : 2^m * L ≤ S.card) :
      ∃ T ⊆ S, L ≤ T.card ∧ closeDeg G T q := by
    rcases iterate G hq hq' hl m S hs with h|h
    · exact h
    · have h₀ : 0 ≤ dens G S := div_nonneg (W_nonneg _ _ _) (sq_nonneg _)
      linarith

  have scaled_close (G : SimpleGraph V) {r : ℕ} (hr : 10 ≤ r)
      {j : ℕ} (hj : r ≤ j) (S : Finset V) (hs : 2^(r^4+1) * 2^j ≤ S.card) :
      ∃ T ⊆ S, 2^j ≤ T.card ∧ closeDeg G T (1/(r:ℝ)) := by
    have hr' : (10:ℝ) ≤ r := by exact_mod_cast hr
    have hp : (0:ℝ) < r := by linarith
    refine large_close G (q := 1/(r:ℝ)) (m := r^4+1)
      (by positivity) (one_div_le_one_div_of_le (by norm_num) hr') ?_ ?_ S hs
    · have h : r^2 ≤ 2^r := by
        clear hs hj hr' hp
        induction r,hr using Nat.le_induction with
        | base => decide
        | succ n h ih =>
          rw [pow_succ 2]
          nlinarith
      rw [div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      have h' : r^2 ≤ 2^j := h.trans (Nat.pow_le_pow_right (by decide) hj)
      exact_mod_cast h'
    · rw [div_pow, one_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
      push_cast
      linarith

  have h : 2^(r^4+1)*2^(7*(k/8)) ≤ (univ : Finset (Fin (2^k))).card := by
    rw [← pow_add, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : r ≤ 7*(k/8) := by
    have h₁ : r ≤ r^4 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨T,_,ht,hc⟩ := scaled_close G hr hl univ h
  exact ⟨T,ht,hc⟩

-- Choose the largest even order with at least 2^((k/4)*m) regular sets.
-- The extension count and the two estimates increase this order unless
-- it is already large enough.
set_option maxHeartbeats 4200000 in
lemma enlarge {k : ℕ} (G : SimpleGraph (Fin (2^k))) (T : Finset (Fin (2^k)))
    (hk : 1048576 ≤ k) (hn : 2^(7*(k/8)) ≤ T.card) :
    let F := fun (t w h : ℕ) =>
        ((T.powersetCard t).filter fun S =>
          ∃ D ⊆ S, D.card ≤ h ∧ ∃ d : ℕ, ∀ u ∈ S \ D,
            ∃ j ≤ w, (S.filter (fun v => G.Adj u v)).card = d+2*j).card
    (∀ t ≤ 302*k, Even t → 0 < t → ∀ i : ℕ, i ≤ 20 →
      2^(k/4*t + (2*i+2)*(2048*k)) ≤ F t (2^i) (2^i) →
      2^(k/4*t + (2*i+1)*(2048*k)) ≤ F t (2^i/2) (2^i)) →
    (∀ t ≤ 302*k, Even t → 0 < t → ∀ i : ℕ, i ≤ 20 →
      2^(k/4*t + (2*i+1)*(2048*k)) ≤ F t (2^i/2) (2^i) →
      2^(k/4*t + (2*i)*(2048*k)) ≤ F t (2^i/2) (2^i/2)) →
    ∃ S : Finset (Fin (2^k)), 301*k ≤ S.card ∧
      ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d := by
  let V := Fin (2^k)
  let deg (G : SimpleGraph V) (s : Finset V) (u : V) :=
    (s.filter fun v => G.Adj u v).card

  let level (G : SimpleGraph V) (s : Finset V) (d : ℕ) :=
    ∀ u ∈ s, deg G s u = d

  have deg_union (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (u : V) :
      deg G (A ∪ B) u = deg G A u + deg G B u := split_degree G A B h u

  have d_le (G : SimpleGraph V) (B : Finset V) (u : V) : deg G B u ≤ B.card :=
    card_filter_le _ _

  let box (G : SimpleGraph V) (T : Finset V) (m w h : ℕ) : Finset (Finset V) :=
    (T.powersetCard m).filter fun S =>
      ∃ D ⊆ S, D.card ≤ h ∧ ∃ d : ℕ, ∀ u ∈ S \ D, ∃ j ≤ w, deg G S u = d+2*j

  have exact_box {G : SimpleGraph V} {T S : Finset V} {m : ℕ} :
      S ∈ box G T m 0 0 ↔ S ⊆ T ∧ S.card = m ∧ ∃ d, level G S d := by
    unfold box
    rw [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hc⟩,D,_,hd,d,h⟩
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
      subst D
      rw [sdiff_empty] at h
      refine ⟨hs,hc,d,fun u hu => ?_⟩
      obtain ⟨j,hj,he⟩ := h u hu
      omega
    · rintro ⟨hs,hc,d,h⟩
      refine ⟨⟨hs,hc⟩,∅,empty_subset _,by simp,d,?_⟩
      rw [sdiff_empty]
      intro u hu
      simp [h u hu]

  have diff_split (G : SimpleGraph V) (B C : Finset V) (u : V) :
      deg G B u = deg G (B \ C) u + deg G (B ∩ C) u := by
    have dis : Disjoint (B \ C) (B ∩ C) := disjoint_left.mpr
      fun _ hv hw => (mem_sdiff.mp hv).2 (mem_inter.mp hw).2
    have eq : (B \ C) ∪ (B ∩ C) = B := by ext; simp; tauto
    simpa only [eq] using deg_union G dis u

  -- The symmetric difference of two equal-size samples with the same
  -- neighborhood parities adds an even number of neighbors at every old vertex.
  have same_odd (G : SimpleGraph V) {A B C : Finset V} {s : ℕ}
      (hb : B.card = s) (hc : C.card = s)
      (hp : A.filter (fun x => deg G B x % 2 = 1) = A.filter (fun x => deg G C x % 2 = 1)) :
      let Z := (B \ C) ∪ (C \ B)
      Even Z.card ∧ Z.card ≤ s+s ∧ ∀ x ∈ A, ∃ j ≤ s, deg G Z x = 2*j := by
    intro Z
    have dis : Disjoint (B \ C) (C \ B) :=
      disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hv).2 (mem_sdiff.mp hw).1
    have hsum : Z.card = (B \ C).card + (C \ B).card := card_union_of_disjoint dis
    have hbc : (B \ C).card = (C \ B).card := by
      rw [card_sdiff,card_sdiff,inter_comm B C,hb,hc]
    have hs : Z.card ≤ s+s := hsum.le.trans (Nat.add_le_add
      ((card_le_card sdiff_subset).trans hb.le) ((card_le_card sdiff_subset).trans hc.le))
    refine ⟨⟨(C \ B).card,by rw [hsum,hbc]⟩,hs,?_⟩
    intro x hx
    have hi : (deg G B x % 2 = 1) ↔ (deg G C x % 2 = 1) := by
      have h := congrArg (fun t : Finset V => x ∈ t) hp
      simpa only [mem_filter,hx,true_and,eq_iff_iff] using h
    have ha := diff_split G B C x
    have hb' := diff_split G C B x
    rw [inter_comm C B] at hb'
    have hz := (d_le G Z x).trans hs
    have hz' : deg G Z x = _ := deg_union G dis x
    exact ⟨deg G Z x / 2,by omega,by omega⟩

  let pool (G : SimpleGraph V) (T : Finset V) (m s : ℕ) :=
    ((Ioc m (m+(s+s))).filter Even).biUnion (fun t => box G T t (s+s) (s+s))

  have member_pool {G : SimpleGraph V} {T A B C : Finset V} {m s : ℕ}
      (hm : Even m) (ha : A ∈ box G T m 0 0)
      (hb : B ∈ (T \ A).powersetCard s) (hc : C ∈ (T \ A).powersetCard s)
      (hp : A.filter (fun x => deg G B x % 2 = 1) = A.filter (fun x => deg G C x % 2 = 1)) :
      A ∪ ((B \ C) ∪ (C \ B)) ∈ insert A ((pool G T m s).filter (fun S => A ⊆ S)) := by
    let Z := (B \ C) ∪ (C \ B)
    obtain ⟨hs,hA,d,h⟩ := exact_box.mp ha
    obtain ⟨hbt,hbc⟩ := mem_powersetCard.mp hb
    obtain ⟨hct,hcc⟩ := mem_powersetCard.mp hc
    have hz : Z ⊆ T \ A := union_subset (sdiff_subset.trans hbt) (sdiff_subset.trans hct)
    have dis : Disjoint A Z := disjoint_sdiff_self_right.mono_right hz
    have hu : (A ∪ Z).card = m + Z.card := by rw [card_union_of_disjoint dis,hA]
    by_cases he : Z = ∅
    · exact mem_insert.mpr (Or.inl (by change A ∪ Z = A; simp [he]))
    obtain ⟨heven,hsize,hrow⟩ := same_odd G hbc hcc hp
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨?_,subset_union_left⟩))
    refine mem_biUnion.mpr ⟨m+Z.card,mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by omega, Nat.add_le_add_left hsize _⟩,hm.add heven⟩,?_⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hs (hz.trans sdiff_subset),hu⟩,Z,subset_union_right,hsize,d,?_⟩
    intro x hx
    have xa := (mem_union.mp (mem_sdiff.mp hx).1).resolve_right (mem_sdiff.mp hx).2
    obtain ⟨j,hj,hx'⟩ := hrow x xa
    exact ⟨j,by omega,by rw [deg_union G dis,h x xa,hx']⟩

  -- Fix a reference sample in each nonempty parity class. The enlarged
  -- set recovers the other sample given the original set and the reference.
  have pool_bound (G : SimpleGraph V) {T A : Finset V} {m : ℕ}
      (hm : Even m) (ha : A ∈ box G T m 0 0) (s : ℕ) :
      (T.card-m).choose s ≤ 2^m * (((pool G T m s).filter (fun S => A ⊆ S)).card + 1) := by
    let X := (T \ A).powersetCard s
    let f := fun B => A.filter (fun x => deg G B x % 2 = 1)
    let Y := (pool G T m s).filter (fun S => A ⊆ S)
    obtain ⟨hat,hac,_⟩ := exact_box.mp ha
    have hb : (T.card-m).choose s = X.card := by
      unfold X
      rw [card_powersetCard,card_sdiff_of_subset hat,hac]
    have hf : Set.MapsTo f (↑X) (↑A.powerset) :=
      fun _ _ => mem_powerset.mpr (filter_subset _ _)
    rw [hb,card_eq_sum_card_fiberwise hf]
    trans ∑ _i ∈ A.powerset, (Y.card + 1)
    · refine sum_le_sum fun i _ => ?_
      by_cases he : (X.filter fun B => f B = i).Nonempty
      · obtain ⟨C,hC⟩ := he
        refine le_trans ?_ (card_insert_le A Y)
        refine card_le_card_of_injOn (fun B => A ∪ ((B \ C) ∪ (C \ B))) ?_ ?_
        · intro B hB
          exact member_pool hm ha (mem_filter.mp hB).1 (mem_filter.mp hC).1
            ((mem_filter.mp hB).2.trans (mem_filter.mp hC).2.symm)
        · intro B hB D hD heq
          have hb' := (mem_powersetCard.mp (mem_filter.mp hB).1).1
          have hd' := (mem_powersetCard.mp (mem_filter.mp hD).1).1
          ext x
          have eq := congrArg (fun F : Finset V => x ∈ F) heq
          have hx (h : x ∈ B) := (mem_sdiff.mp (hb' h)).2
          have hy (h : x ∈ D) := (mem_sdiff.mp (hd' h)).2
          change (x ∈ A ∪ ((B \ C) ∪ (C \ B))) = (x ∈ A ∪ ((D \ C) ∪ (C \ D))) at eq
          simp only [mem_union,eq_iff_iff] at eq
          by_cases h : x ∈ A
          · exact iff_of_false (fun u => hx u h) (fun u => hy u h)
          · by_cases u : x ∈ C
            · simp [h,u] at eq
              exact not_iff_not.mp eq
            · simpa [h,u] using eq
      · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
        exact Nat.zero_le _
    · simp only [sum_const,smul_eq_mul,card_powerset,hac,Y,le_refl]

  -- Count pairs of original and enlarged sets, allowing the empty extension once.
  have incidence (G : SimpleGraph V) (T : Finset V) {m : ℕ}
      (hm : Even m) (s : ℕ) :
      (box G T m 0 0).card * (T.card-m).choose s ≤
        2^m * ((pool G T m s).card * 2^(m+(s+s)) + (box G T m 0 0).card) := by
    let X := box G T m 0 0
    let Y := pool G T m s
    have h (S : Finset V) (hS : S ∈ Y) : (X.filter (fun A => A ⊆ S)).card ≤ 2^(m+(s+s)) := by
      obtain ⟨t,ht,he⟩ := mem_biUnion.mp hS
      have hle := (mem_Ioc.mp (mem_filter.mp ht).1).2
      have hc := (mem_powersetCard.mp (mem_filter.mp he).1).2
      have sub : X.filter (fun A => A ⊆ S) ⊆ S.powerset :=
        fun _ hg => mem_powerset.mpr (mem_filter.mp hg).2
      exact (card_le_card sub).trans (by rw [card_powerset,hc]; exact Nat.pow_le_pow_right (by decide) hle)
    have hswap : ∑ A ∈ X, (Y.filter (fun S => A ⊆ S)).card ≤ Y.card * 2^(m+(s+s)) := by
      have hcard (Z : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p] :
          (Z.filter p).card = ∑ u ∈ Z, if p u then 1 else 0 := by simp
      simp only [hcard]
      rw [sum_comm]
      trans ∑ S ∈ Y, 2^(m+(s+s))
      · refine sum_le_sum fun S hS => ?_
        exact (hcard X (fun A => A ⊆ S)).symm.le.trans (h S hS)
      · simp
    calc
      _ = ∑ _A ∈ X, (T.card-m).choose s := by simp [X]
      _ ≤ ∑ A ∈ X, 2^m * ((Y.filter (fun S => A ⊆ S)).card + 1) :=
        sum_le_sum fun _ ha => pool_bound G hm ha s
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib]
        simp only [sum_const,smul_eq_mul,mul_one]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hswap _)

  have choose_power {n b z : ℕ} (hb : b*z ≤ n+1-b) : z^b ≤ n.choose b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos b)
    calc
      b.factorial * z^b ≤ b^b * z^b := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
      _ = (b*z)^b := (mul_pow b z b).symm
      _ ≤ (n+1-b)^b := Nat.pow_le_pow_left hb _
      _ ≤ n.descFactorial b := Nat.pow_sub_le_descFactorial _ _
      _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

  have plenty {n k m b : ℕ} (hk : 1048576 ≤ k) (hb : b ≤ 1048576)
      (hn : 2^(7*(k/8)) ≤ n) (hm : m+b ≤ 302*k) :
      2^(6*(k/8)*b) ≤ (n-m).choose b := by
    let l := k/8
    have hl : 131072 ≤ l := by unfold l; omega
    have hp (i : ℕ) (hi : 10 ≤ i) : i^2 ≤ 2^i := by
      induction i,hi using Nat.le_induction with
      | base => decide
      | succ i hi ih =>
        rw [pow_succ 2]
        nlinarith
    have he : m+b+b ≤ 2^l := by
      refine le_trans ?_ (hp l (by omega))
      have : k ≤ 8*l+7 := by unfold l; omega
      nlinarith [Nat.mul_le_mul_left l hl]
    rw [pow_mul]
    apply choose_power
    have hn' : 2^l*2^(6*l) ≤ n := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (show l+6*l ≤ 7*(k/8) by unfold l; omega)).trans hn
    have h := (Nat.mul_le_mul_right (2^(6*l)) he).trans hn'
    rw [add_mul] at h
    have : (m+b) ≤ (m+b)*2^(6*l) := Nat.le_mul_of_pos_right _ (by positivity)
    change b*2^(6*l) ≤ n-m+1-b
    omega

  have pool_arith {k m X Y R : ℕ} (hk : 1048576 ≤ k) (hm : m ≤ 301*k)
      (hx : 2^(6*(k/8)*524288) ≤ X)
      (hr : 2^(k/4*m) ≤ R)
      (hi : R * X ≤ 2^m * (Y * 2^(m+1048576) + R)) :
      2^(k/4*(m+1048576) + 42*(2048*k) + 21) ≤ Y := by
    let a := 6*(k/8)*524288 - 1
    have ha : m ≤ a := by unfold a; omega
    have ha' : a+1 = 6*(k/8)*524288 := by unfold a; omega
    have he : 2^a + 2^m ≤ X := by
      refine (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
        (2^a)).trans ?_
      rw [← mul_two,← pow_succ,ha']
      exact hx
    have hy : R*2^a ≤ 2^m * (Y*2^(m+1048576)) := by
      have hl := (Nat.mul_le_mul_left R he).trans hi
      rw [mul_add,mul_add,mul_comm R (2^m)] at hl
      exact Nat.le_of_add_le_add_right hl
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^m * 2^(m+1048576) by positivity)
    rw [mul_left_comm Y]
    refine le_trans ?_ ((Nat.mul_le_mul_right (2^a) hr).trans hy)
    rw [← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hv : 4*(k/4) ≤ k := by omega
    have hu : k ≤ 8*(k/8)+7 := by omega
    rw [mul_add (k/4)]
    linarith only [hv,hu,hk,hm,ha']

  -- Samples have size 2^19. There are at most 2^20 new orders. At least
  -- one carries enough mass for the 42 successive estimates.
  have next_size (G : SimpleGraph V) {T : Finset V} {k m : ℕ}
      (hk : 1048576 ≤ k) (hn : 2^(7*(k/8)) ≤ T.card)
      (hm : m ≤ 301*k) (he : Even m)
      (h : 2^(k/4*m) ≤ (box G T m 0 0).card) :
      ∃ t, m < t ∧ t ≤ 302*k ∧ Even t ∧ 2^(k/4*t + 42*(2048*k)) ≤
        (box G T t 1048576 1048576).card := by
    have hp := pool_arith hk hm
      (plenty hk (by decide : 524288 ≤ 1048576) hn (by omega : m+524288 ≤ 302*k)) h
      (incidence G T he 524288)
    let I := (Ioc m (m+1048576)).filter Even
    have hi : I.card ≤ 2^20 := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc,Nat.add_sub_cancel_left]
      decide
    let a := k/4*(m+1048576) + 42*(2048*k)
    by_contra! hx
    have hu : (pool G T m 524288).card ≤ 2^20 * 2^a := by
      change (I.biUnion fun t => box G T t 1048576 1048576).card ≤ _
      refine card_biUnion_le.trans ?_
      trans ∑ _t ∈ I, 2^a
      · refine sum_le_sum (fun t ht => ?_)
        obtain ⟨ht',he'⟩ := mem_filter.mp ht
        obtain ⟨lo,up⟩ := mem_Ioc.mp ht'
        exact (hx t lo (by omega) he').le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left _ up) _))
      · rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hi
    have hc : 2^(a+21) ≤ (2:ℕ)^20 * 2^a := hp.trans hu
    rw [← pow_add] at hc
    exact (not_lt_of_ge hc) (Nat.pow_lt_pow_right (by decide) (by omega))

  have narrow {a c : ℕ} (F : ℕ → ℕ → ℕ)
      (hor : ∀ i : ℕ, i ≤ 20 →
        2^(a+(2*i+2)*c) ≤ F (2^i) (2^i) → 2^(a+(2*i+1)*c) ≤ F (2^i/2) (2^i))
      (ver : ∀ i : ℕ, i ≤ 20 →
        2^(a+(2*i+1)*c) ≤ F (2^i/2) (2^i) → 2^(a+(2*i)*c) ≤ F (2^i/2) (2^i/2))
      (i : ℕ) (hi : i ≤ 20) (h : 2^(a+(2*i+2)*c) ≤ F (2^i) (2^i)) : 2^a ≤ F 0 0 := by
    induction i with
    | zero => simpa using ver 0 hi (hor 0 hi h)
    | succ i ih =>
      have h' := ver (i+1) hi (hor (i+1) hi h)
      rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),mul_add 2,mul_one] at h'
      exact ih (by omega) h'

  have boost (G : SimpleGraph V) {T : Finset V} {k : ℕ}
      (hk : 1048576 ≤ k) (hn : 2^(7*(k/8)) ≤ T.card)
      (hor : ∀ t ≤ 302*k, Even t → 0 < t → ∀ i : ℕ, i ≤ 20 →
        2^(k/4*t + (2*i+2)*(2048*k)) ≤ (box G T t (2^i) (2^i)).card →
        2^(k/4*t + (2*i+1)*(2048*k)) ≤ (box G T t (2^i/2) (2^i)).card)
      (ver : ∀ t ≤ 302*k, Even t → 0 < t → ∀ i : ℕ, i ≤ 20 →
        2^(k/4*t + (2*i+1)*(2048*k)) ≤ (box G T t (2^i/2) (2^i)).card →
        2^(k/4*t + (2*i)*(2048*k)) ≤ (box G T t (2^i/2) (2^i/2)).card) :
      ∃ S : Finset V, 301*k ≤ S.card ∧ ∃ d, level G S d := by
    let I := (range (302*k+1)).filter fun m => Even m ∧ 2^(k/4*m) ≤ (box G T m 0 0).card
    have hi : I.Nonempty := by
      refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),⟨0,rfl⟩,?_⟩⟩
      simp only [mul_zero,pow_zero]
      exact card_pos.mpr ⟨∅,exact_box.mpr ⟨empty_subset _,rfl,0,by simp [level]⟩⟩
    let m := I.max' hi
    have hmem : m ∈ I := max'_mem _ _
    obtain ⟨he,h⟩ := (mem_filter.mp hmem).2
    have hm : 301*k ≤ m := by
      by_contra! hh
      obtain ⟨t,ht,hu,hen,hs⟩ := next_size G hk hn hh.le he h
      have hp : 0 < t := (Nat.zero_le _).trans_lt ht
      have htm : t ∈ I := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),hen,?_⟩
        exact narrow (fun w j => (box G T t w j).card)
          (hor t hu hen hp) (ver t hu hen hp) 20 le_rfl hs
      exact ht.not_ge (le_max' _ _ htm)
    obtain ⟨S,hS⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) h)
    obtain ⟨_,heq,hd⟩ := exact_box.mp hS
    exact ⟨S,heq.symm ▸ hm,hd⟩

  exact boost G hk hn

theorem main : H1 → H2 → OMA.R_Erdos82_erdos_82_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ M _ hm
  obtain ⟨r,⟨h₁r,h₂r⟩,hr⟩ := ((h₁.and h₂).and (eventually_ge_atTop 10)).exists
  filter_upwards [h₁r,h₂r,eventually_ge_atTop (8*(r^4+1)),
    eventually_ge_atTop 1048576] with k h₁k h₂k hk hk'
  intro G hi hc _ _ _ _
  have hs := Nat.mul_le_mul_right k hm
  have hi' := hi.trans_le hs
  have hc' := hc.trans_le hs
  obtain ⟨T,ht,hu⟩ := uniform_core G hr hk
  obtain ⟨S,hS,hreg⟩ := enlarge G T hk' ht (h₁k G hi' hc' T ht hu) (h₂k G hi' hc' T ht hu)
  exact ⟨S,hs.trans hS,hreg⟩

end OMA.R_Erdos82_erdos_82_R1_H2_R1_H2_R1_H1_R1
