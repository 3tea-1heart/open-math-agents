import OMAReductions.R_finance_monotone_count_vector_blocks_R3
import Mathlib

/-!
# Removing 0, 1 and 2 from the short-support case

Liuning Peng (@Magicalliuning), with OpenAI Codex. The parent is by @dataventurex
(PR 394521), using the statement by @SkylerIreland. The d=1 threshold follows
the cutoff discussed by @brownjasonlee and @minimumnz. The sparse construction
is within ranges discussed informally by @Alex-Bouchet in notes 3262445 and
3264765. See also the independent proofs and the converse in
https://github.com/Magicalliuning/math-research-supplements/tree/75227764b376748ff59942e87b2d0c324f95995e/increments/blocks

Here K = k+2. The only entries to group in the three steps are those from
3 to K. In all cases there are strictly more than m of them. The sums left
after assigning these entries must fit the available ones for parity.
Above n we also need a budget of zeros. Above 2n a lower bound on the
sum in each row appears. These conditions are necessary as well as sufficient.
The proof fills the erased entries by integer interpolation. It handles the
case of at most m large entries unconditionally by giving them separate rows.
-/

open Finset OMA.S_finance_monotone_count_vector_blocks
namespace OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1

/-- Only the upper sum and the parity count remain. -/
def H1 : Prop :=
  ∀ n k m c : ℕ, 2 ≤ n → k+3 < m → k+2 ≤ c → c ≤ n →
    ∀ y : ℕ → ℕ, (∀ i < k+2, y (i+1) ≤ y i) →
    ∑ i ∈ range (k+2+1), y i = n*m →
    ∑ i ∈ range (k+2+1), i*y i = c*m →
    m < (∑ v ∈ range k, y (3+v)) →
    ∃ t : Fin m → Multiset ℕ,
      (∑ i, t i) = ∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v) ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c-(t i).sum)%2) ≤ y 1

/-- Also bound the total number of forced zeros. -/
def H2 : Prop :=
  ∀ n k m c : ℕ, 2 ≤ n → k+3 < m → k+2 ≤ c → n < c → c ≤ 2*n →
    ∀ y : ℕ → ℕ, (∀ i < k+2, y (i+1) ≤ y i) →
    ∑ i ∈ range (k+2+1), y i = n*m →
    ∑ i ∈ range (k+2+1), i*y i = c*m →
    m < (∑ v ∈ range k, y (3+v)) →
    ∃ t : Fin m → Multiset ℕ,
      (∑ i, t i) = ∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v) ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c-(t i).sum)%2) ≤ y 1 ∧
      (∑ i, ((n-(t i).card)-(c-(t i).sum))) ≤ y 0

/-- The capacity of each row now imposes a lower sum too. -/
def H3 : Prop :=
  ∀ n k m c : ℕ, 2 ≤ n → k+3 < m → k+2 ≤ c → 2*n < c →
    ∀ y : ℕ → ℕ, (∀ i < k+2, y (i+1) ≤ y i) →
    ∑ i ∈ range (k+2+1), y i = n*m →
    ∑ i ∈ range (k+2+1), i*y i = c*m →
    m < (∑ v ∈ range k, y (3+v)) →
    ∃ t : Fin m → Multiset ℕ,
      (∑ i, t i) = ∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v) ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c-(t i).sum)%2) ≤ y 1 ∧
      (∑ i, ((n-(t i).card)-(c-(t i).sum))) ≤ y 0 ∧
      (∀ i, c+2*(t i).card ≤ 2*n+(t i).sum)

lemma interpolate {α : Type} (s : Finset α) (l u : α → ℕ) (n : ℕ)
    (h : ∀ i ∈ s, l i ≤ u i) (lo : (∑ i ∈ s, l i) ≤ n) (hi : n ≤ ∑ i ∈ s, u i) :
    ∃ f : α → ℕ, (∀ i ∈ s, l i ≤ f i ∧ f i ≤ u i) ∧ ∑ i ∈ s, f i = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨l,by simp,by simp at hi; simp [hi]⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at lo hi
    have hs (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    have hl := h a (mem_insert_self _ _)
    have le := sum_le_sum hs
    let k := max (∑ i ∈ s, l i) (n-u a)
    have hk : k ≤ ∑ i ∈ s, u i := by dsimp [k]; omega
    obtain ⟨f,hf,he⟩ := ih k hs (le_max_left _ _) hk
    refine ⟨fun i => if i = a then n-k else f i,?_,?_⟩
    · intro i hi
      dsimp only
      rcases mem_insert.mp hi with rfl|hi
      · rw [if_pos rfl]; dsimp [k]; omega
      · rw [if_neg (show i ≠ a by rintro rfl; contradiction)]
        exact hf i hi
    · rw [sum_insert ha, if_pos rfl]
      have g : (∑ i ∈ s, if i = a then n-k else f i) = ∑ i ∈ s, f i :=
        sum_congr rfl fun i hi => if_neg (by rintro rfl; contradiction)
      rw [g,he]; dsimp [k]; omega

lemma distribute {m y0 y1 y2 : ℕ} (N W : Fin m → ℕ)
    (mass : (∑ i, N i) = y0 + y1 + y2)
    (wt : (∑ i, W i) = y1 + 2*y2)
    (cap : ∀ i, W i ≤ 2*N i)
    (zeros : (∑ i, (N i - W i)) ≤ y0)
    (odd : (∑ i, W i % 2) ≤ y1) :
    ∃ a b d : Fin m → ℕ, (∀ i, a i+b i+d i = N i ∧ b i+2*d i = W i) ∧
        (∑ i, a i) = y0 ∧ (∑ i, b i) = y1 ∧ (∑ i, d i) = y2 := by
  have lo : (∑ i, (W i - N i)) ≤ y2 := by
    have eq : (∑ i, (W i - N i)) + (∑ i, N i) = (∑ i, (N i-W i)) + ∑ i, W i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by omega
    omega
  have hi : y2 ≤ ∑ i, W i / 2 := by
    have eq : (∑ i, W i % 2) + 2 * (∑ i, W i / 2) = ∑ i, W i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by omega
    omega
  obtain ⟨d,hd,ed⟩ := interpolate univ (fun i => W i - N i) (fun i => W i / 2) y2
    (fun i _ => by have := cap i; omega) lo hi
  let b := fun i => W i - 2*d i
  let a := fun i => N i - (b i + d i)
  have eq (i) : a i + b i + d i = N i ∧ b i + 2*d i = W i := by
    have hi := hd i (mem_univ _)
    dsimp [a,b]; omega
  have ea := sum_congr (s₁:=univ) rfl (fun i _ => (eq i).1)
  have eb := sum_congr (s₁:=univ) rfl (fun i _ => (eq i).2)
  simp only [sum_add_distrib,← mul_sum] at ea eb
  rw [show univ.sum N = _ from mass] at ea
  rw [show univ.sum W = _ from wt] at eb
  exact ⟨a,b,d,eq,by omega,by omega,ed⟩

lemma pool {m : ℕ} (a : Fin m → ℕ) (v : ℕ) :
    ∑ i, Multiset.replicate (a i) v = Multiset.replicate (∑ i, a i) v := by
  let f : ℕ →+ Multiset ℕ :=
    { toFun := fun k => Multiset.replicate k v
      map_zero' := by simp
      map_add' := fun _ _ => Multiset.replicate_add _ _ _ }
  exact (map_sum f a univ).symm

lemma finish {m n K c y0 y1 y2 : ℕ} {H : Multiset ℕ} {y : ℕ → ℕ}
    (tags : Fin m → Multiset ℕ) (ht : ∑ i, tags i = H)
    (bag : (Multiset.replicate y0 0 + Multiset.replicate y1 1 + Multiset.replicate y2 2) + H = countMultiset K y)
    (hc : ∀ i, (tags i).card ≤ n) (hs : ∀ i, (tags i).sum ≤ c)
    (mass : y0+y1+y2+H.card = n*m) (wt : y1+2*y2+H.sum = c*m)
    (cap : ∀ i, c - (tags i).sum ≤ 2*(n-(tags i).card))
    (zeros : (∑ i, ((n-(tags i).card) - (c-(tags i).sum))) ≤ y0)
    (odd : (∑ i, (c-(tags i).sum)%2) ≤ y1) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  let N := fun i => n-(tags i).card
  let W := fun i => c-(tags i).sum
  have hn : (∑ i, N i) + H.card = n*m := by
    rw [← ht,Multiset.card_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (hc i)
      _ = _ := by simp [mul_comm]
  have hw : (∑ i, W i) + H.sum = c*m := by
    rw [← ht,Multiset.sum_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, c := sum_congr rfl fun i _ => Nat.sub_add_cancel (hs i)
      _ = _ := by simp [mul_comm]
  obtain ⟨a,b,d,eq,ea,eb,ed⟩ := distribute N W (hn.trans mass.symm |> Nat.add_right_cancel)
    (hw.trans wt.symm |> Nat.add_right_cancel) cap zeros odd
  let B := fun i => (Multiset.replicate (a i) 0 + Multiset.replicate (b i) 1 + Multiset.replicate (d i) 2) + tags i
  have cover : ∑ i, B i = countMultiset K y := by
    simp only [B,sum_add_distrib,pool,ht,ea,eb,ed]
    exact bag
  refine ⟨B,fun i => ⟨?_,?_,?_⟩,cover⟩
  · simp only [B,Multiset.card_add,Multiset.card_replicate,(eq i).1]
    exact Nat.sub_add_cancel (hc i)
  · intro v hv
    have h : v ∈ countMultiset K y := by
      rw [← cover]
      exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
    obtain ⟨x,hx,he⟩ := Multiset.mem_sum.mp h
    rw [(Multiset.mem_replicate.mp he).2]
    exact Nat.le_of_lt_succ (mem_range.mp hx)
  · have h := (eq i).2
    dsimp [W] at h
    have := hs i
    simp [B,Multiset.sum_replicate,smul_eq_mul]
    omega

lemma deal {m : ℕ} (H : Multiset ℕ) (hm : H.card ≤ m) :
    ∃ t : Fin m → Multiset ℕ, (∑ i, t i) = H ∧
      (∀ i, t i = 0 ∨ ∃ v ∈ H, t i = {v}) ∧
      (H.card = m → ∀ i, (t i).card = 1) := by
  induction m generalizing H with
  | zero =>
    have hz : H = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨fun _ => 0,by simp [hz],fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    induction H using Multiset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,fun _ => Or.inl rfl,by simp⟩
    | cons v S _ =>
      rw [Multiset.card_cons] at hm
      obtain ⟨t,e,w,full⟩ := ih S (by omega)
      let u : Fin (m+1) → Multiset ℕ := Fin.cons {v} t
      refine ⟨u,?_,?_,?_⟩
      · rw [Fin.sum_univ_succ]; simp [u,e,Multiset.singleton_add]
      · intro i
        refine Fin.cases (Or.inr ⟨v,by simp,by simp [u]⟩) (fun j => ?_) i
        simp only [u,Fin.cons_succ]
        rcases w j with h|⟨x,hx,ex⟩
        · exact Or.inl h
        · exact Or.inr ⟨x,by simp [hx],ex⟩
      · intro he i
        rw [Multiset.card_cons] at he
        refine Fin.cases (by simp [u]) (fun j => ?_) i
        simpa [u] using full (by omega) j

lemma expand (k : ℕ) (y : ℕ → ℕ) :
    (Multiset.replicate (y 0) 0 + Multiset.replicate (y 1) 1 + Multiset.replicate (y 2) 2) + (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v)) = countMultiset (k+2) y := by
  unfold countMultiset
  rw [show k+2+1 = 3+k by omega, sum_range_add]
  simp [sum_range_succ]

lemma high_card (k : ℕ) (y : ℕ → ℕ) :
    ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card = ∑ i ∈ range k, y (3+i) := by simp [Multiset.card_sum]

lemma high_sum (k : ℕ) (y : ℕ → ℕ) :
    ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum = ∑ i ∈ range k, (3+i)*y (3+i) := by
  simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
  exact sum_congr rfl fun _ _ => Nat.mul_comm _ _

lemma high_mem {k v : ℕ} {y : ℕ → ℕ} (h : v ∈ (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) : 3 ≤ v ∧ v ≤ k+2 := by
  obtain ⟨i,hi,he⟩ := Multiset.mem_sum.mp h
  have := mem_range.mp hi
  have := (Multiset.mem_replicate.mp he).2
  omega

lemma weighted {k : ℕ} {f : ℕ → ℕ} (mono : ∀ i j, i ≤ j → j < k → f j ≤ f i) :
    2 * (∑ i ∈ range k, (3+i)*f i) ≤ (k+5) * (∑ i ∈ range k, f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have sub := ih (fun i j hij hj => mono i j hij (by omega))
    have much : k * f k ≤ ∑ i ∈ range k, f i := by
      calc
        _ = ∑ _i ∈ range k, f k := by simp
        _ ≤ _ := sum_le_sum fun i hi => mono i k (mem_range.mp hi).le (by omega)
    rw [sum_range_succ,sum_range_succ f]
    nlinarith only [sub,much]

lemma high_avg {k c : ℕ} {y : ℕ → ℕ} (hk : k+2 ≤ c)
    (hy : ∀ i, i < k+2 → y (i+1) ≤ y i) :
    2 * ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum ≤ (c+3)*((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card := by
  rw [high_sum,high_card]
  refine le_trans (weighted (k:=k) (f:=fun i => y (3+i)) ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro i j ij
  induction j,ij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro hj
    exact (hy (3+j) (by omega)).trans (ih (by omega))

private theorem discrete (z : ℤ) : 0 ≤ z*(z-1) := by
  rcases le_or_gt z 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem middle (n d s z : ℤ) (hn : 2 ≤ n) (hd : 0 ≤ d)
    (hz : 0 ≤ z) :
    0 ≤ d * ((d+1)*s*(s-1)+(n*d+1)*z*(n*(z+1)-2*s)) := by
  have hn' : 0 < n := by omega
  have hnn : 0 ≤ n-1 := by omega
  apply mul_nonneg hd
  have h1 := discrete (s-n*z)
  have h2 := discrete s
  have ha : 0 ≤ (n*d+1)*((s-n*z)*(s-n*z-1) + n*(n-1)*z) + (n-1)*(s*(s-1)) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg h1 (by positivity)))
      (mul_nonneg hnn h2)
  have hid : n*((d+1)*s*(s-1)+(n*d+1)*z*(n*(z+1)-2*s)) =
      (n*d+1)*((s-n*z)*(s-n*z-1) + n*(n-1)*z) + (n-1)*(s*(s-1)) := by ring
  rw [← hid] at ha
  exact nonneg_of_mul_nonneg_right ha hn'

theorem polynomial (n c d j : ℤ) (hn : 2 ≤ n) (hd : 0 ≤ d)
    (hnd : n*d < c) (hj : 0 ≤ j) (hjc : j ≤ c) :
    0 ≤ c*(c+1) * (d*(d+1)- max (d-j) 0 * (max (d-j) 0-1) -
        max (j-(c-(n-1)*d)) 0 * (max (j-(c-(n-1)*d)) 0+1)) +
      d*(n*d+1)*(j+1)*(n*j-2*c) := by
  have hn' : 0 < n := by omega
  have hnn : 0 ≤ n-1 := by omega
  have hnd' : 0 ≤ n*d := by positivity
  have hc : 0 ≤ c := by omega
  have hs : 0 ≤ c-n*d := by omega
  by_cases h : j ≤ d
  · rw [max_eq_left (by omega : 0 ≤ d-j),
      max_eq_right (by nlinarith : j-(c-(n-1)*d) ≤ 0)]
    have h1 := discrete (c-n*d)
    have hdj : 0 ≤ d-j := by omega
    have he : 0 ≤ (j+1)*(d*((c-n*d)*(c-n*d-1))+(d-j)*(c-n*d)*(c+n*d+1)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hd h1) (by positivity))
    convert he using 1; ring
  rw [max_eq_right (by omega : d-j ≤ 0)]
  by_cases hh : j ≤ c-(n-1)*d
  · rw [max_eq_right (by omega : j-(c-(n-1)*d) ≤ 0)]
    convert middle n d (c-n*d) (j-d) hn hd (by omega) using 1; ring
  rw [max_eq_left (by omega : 0 ≤ j-(c-(n-1)*d))]
  have h1 : 0 ≤ c-j := by omega
  have h2 : 0 ≤ j-(c-(n-1)*d) := by omega
  have he : 0 ≤ (c-j)*(c-n*d)*(((n-1)*d+1)*(c-n*d)+(n+1)*d+1+
      (j-(c-(n-1)*d))*(c+n*d+1)) := by positivity
  convert he using 1; ring

private theorem prevL (x : ℤ) : max x 0 * (max x 0-1) =
    max (x-1) 0 * (max (x-1) 0-1) + 2*max (x-1) 0 := by
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_right h,max_eq_right (by omega : x-1 ≤ 0)]; ring
  · rw [max_eq_left (by omega : 0 ≤ x),max_eq_left (by omega : 0 ≤ x-1)]; ring

private theorem prevR (x : ℤ) : max x 0 * (max x 0+1) =
    max (x+1) 0 * (max (x+1) 0+1) - 2*max (x+1) 0 := by
  rcases le_or_gt 0 x with h|h
  · rw [max_eq_left h,max_eq_left (by omega : 0 ≤ x+1)]; ring
  · rw [max_eq_right (by omega : x ≤ 0),max_eq_right (by omega : x+1 ≤ 0)]; ring

private theorem abel (f : ℕ → ℤ) (y : ℕ → ℕ) (K : ℕ)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hp : ∀ j, j ≤ K → 0 ≤ ∑ i ∈ range (j+1), f i) :
    (y K : ℤ) * (∑ i ∈ range (K+1), f i) ≤
      ∑ i ∈ range (K+1), (y i : ℤ) * f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h := ih (fun v hv => hy v (by omega)) (fun j hj => hp j (by omega))
    have hle : (y (K+1):ℤ) ≤ y K := by exact_mod_cast hy K (by omega)
    have h' := (mul_le_mul_of_nonneg_right hle (hp K (by omega))).trans h
    rw [sum_range_succ,sum_range_succ (fun i => (y i : ℤ)*f i) (K+1),mul_add]
    exact add_le_add_left h' _

set_option maxHeartbeats 3000000 in
lemma zero_budget {k n m c : ℕ} (y : ℕ → ℕ)
    (hn : 2 ≤ n) (hk : k+2 ≤ c) (nc : n < c)
    (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) :
    (∑ i ∈ range k, y (3+i)*(3+i-(c-n+1))) ≤ y 0 := by
  let hinge (d B i : ℤ) := max (d-i) 0 - max (i-B) 0

  let score (n c d i : ℤ) :=
    c*(c+1) * hinge d (c-(n-1)*d) i + d*(n*d+1)*(n*i-c)

  have prefix_identity (n c d : ℤ) (_hn : 2 ≤ n) (hd : 0 ≤ d)
      (hnd : n*d < c) (j : ℕ) :
      2 * (∑ i ∈ range (j+1), score n c d i) =
        c*(c+1) * (d*(d+1)- max (d-j) 0 * (max (d-j) 0-1) -
          max (j-(c-(n-1)*d)) 0 * (max (j-(c-(n-1)*d)) 0+1)) +
        d*(n*d+1)*(j+1)*(n*j-2*c) := by
    have hB : 0 ≤ c-(n-1)*d := by nlinarith
    induction j with
    | zero =>
      simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,score,hinge,
        sub_zero,zero_sub,max_eq_left hd,max_eq_right (neg_nonpos.mpr hB)]
      ring
    | succ j ih =>
      rw [sum_range_succ, mul_add, ih]
      simp only [Nat.cast_add,Nat.cast_one,score,hinge]
      rw [prevL (d-j), prevR ((j:ℤ)-(c-(n-1)*d)),
        show d-(j:ℤ)-1 = d-(j+1:ℤ) by ring,
        show (j:ℤ)-(c-(n-1)*d)+1 = (j+1:ℤ)-(c-(n-1)*d) by ring]
      ring

  have threshold {n m K c d : ℕ} (y : ℕ → ℕ) (hn : 2 ≤ n) (hK : K ≤ c)
      (hnd : n*d < c) (hy : ∀ v, v < K → y (v+1) ≤ y v)
      (hmass : ∑ v ∈ range (K+1), y v = n*m)
      (hweight : ∑ v ∈ range (K+1), v*y v = c*m) :
      0 ≤ ∑ i ∈ range (K+1), (y i : ℤ) * hinge d (c-((n:ℤ)-1)*d) i := by
    have hn' : (2:ℤ) ≤ n := by exact_mod_cast hn
    have hd : (n:ℤ)*d < c := by exact_mod_cast hnd
    have hzero : (0:ℤ) ≤ d := by omega
    let f : ℕ → ℤ := fun i => score n c d i
    have hp (j : ℕ) (hj : j ≤ K) : 0 ≤ ∑ i ∈ range (j+1), f i := by
      have h := polynomial n c d j hn' hzero hd (by omega) (by omega)
      rw [← prefix_identity n c d hn' hzero hd j] at h
      unfold f
      omega
    have h := (mul_nonneg (Int.natCast_nonneg _) (hp K le_rfl)).trans (abel f y K hy hp)
    have hm : ∑ i ∈ range (K+1), (y i:ℤ) = n*(m:ℤ) := by
      simpa only [Nat.cast_sum,Nat.cast_mul] using congrArg (fun w : ℕ => (w : ℤ)) hmass
    have hw : ∑ i ∈ range (K+1), (i:ℤ)*y i = c*(m:ℤ) := by
      simpa only [Nat.cast_sum,Nat.cast_mul] using congrArg (fun w : ℕ => (w : ℤ)) hweight
    let B : ℤ := c-((n:ℤ)-1)*d
    have hf (i : ℕ) : (y i:ℤ) * f i =
        c*((c:ℤ)+1)*((y i:ℤ)*hinge d B i) +
          d*((n:ℤ)*d+1)*((n:ℤ)*((i:ℤ)*y i) - c*y i) := by
      unfold f score B
      ring
    simp only [hf,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,hm,hw] at h
    have hz : (n:ℤ)*(c*(m:ℤ)) - c*(n*(m:ℤ))=0 := by ring
    rw [hz, mul_zero,add_zero] at h
    have hc : 0 < (c:ℤ) := by omega
    exact nonneg_of_mul_nonneg_right h (by positivity)

  have h := threshold (d:=1) y hn hk (by omega) hy mass wt
  rw [show k+2+1 = 3+k by omega, sum_range_add] at h
  let B : ℤ := (c:ℤ)-((n:ℤ)-1)
  have b : 2 ≤ B := by dsimp [B]; omega
  have h0 : hinge 1 B 0 = 1 := by unfold hinge; omega
  have h1 : hinge 1 B 1 = 0 := by unfold hinge; omega
  have h2 : hinge 1 B 2 = 0 := by unfold hinge; omega
  have ht (i : ℕ) : hinge 1 B (↑(3+i : ℕ)) =
      -((↑(3+i-(c-n+1) : ℕ)):ℤ) := by
    unfold hinge B; omega
  simp only [Nat.cast_one, mul_one] at h
  change 0 ≤ (∑ i ∈ range 3, (y i : ℤ) * hinge 1 B i) +
    (∑ i ∈ range k, (y (3+i) : ℤ) * hinge 1 B (↑(3+i : ℕ))) at h
  have init : (∑ i ∈ range 3, (y i : ℤ) * hinge 1 B i) = y 0 := by
    simp [sum_range_succ,h0,h1,h2]
  rw [init] at h
  simp only [ht,mul_neg,sum_neg_distrib] at h
  exact_mod_cast (show (∑ i ∈ range k, (y (3+i) : ℤ) * (↑(3+i-(c-n+1) : ℕ))) ≤ (y 0 : ℤ) by omega)

lemma zero_total {k m n c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) (hs : ∀ i, t i = 0 ∨ ∃ v ∈ (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v)), t i = {v})
    (hn : 2 ≤ n) (hk : k+2 ≤ c) (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) :
    ∑ i, ((n-(t i).card) - (c-(t i).sum)) ≤ y 0 := by
  let excess (z : ℕ) : Multiset ℕ →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun v => v-z))

  have excess_high (k z : ℕ) (y : ℕ → ℕ) :
      excess z ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) = ∑ i ∈ range k, y (3+i)*(3+i-z) := by
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change ((Multiset.replicate (y (3+i)) (3+i)).map (fun v => v-z)).sum = _
    simp [Multiset.sum_replicate,smul_eq_mul]

  by_cases nc : n < c
  · have hz := zero_budget y hn hk nc hy mass wt
    rw [← excess_high,← ht,map_sum] at hz
    refine le_trans (sum_le_sum ?_) hz
    intro i _
    rcases hs i with e|⟨v,hv,e⟩
    · rw [e]; simp; omega
    · have := high_mem hv
      rw [e,Multiset.card_singleton,Multiset.sum_singleton]
      have ev : excess (c-n+1) {v} = v-(c-n+1) := by
        change (({v} : Multiset ℕ).map (fun v => v-(c-n+1))).sum = _
        simp
      rw [ev]; omega
  · have le (i) : c-(t i).sum ≤ n-(t i).card := by
      rcases hs i with e|⟨v,hv,e⟩
      · rw [e]; simp; omega
      · have := high_mem hv
        rw [e,Multiset.card_singleton,Multiset.sum_singleton]
        omega
    have N : (∑ i, (n-(t i).card)) + ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card = n*m := by
      rw [← ht,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := by
          apply sum_congr rfl
          intro i _
          apply Nat.sub_add_cancel
          rcases hs i with e|⟨v,_,e⟩ <;> simp [e]; omega
        _ = _ := by simp [mul_comm]
    have W : (∑ i, (c-(t i).sum)) + ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum = c*m := by
      rw [← ht,Multiset.sum_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, c := by
          apply sum_congr rfl
          intro i _
          apply Nat.sub_add_cancel
          rcases hs i with e|⟨v,hv,e⟩
          · simp [e]
          · have := high_mem hv
            simp [e]; omega
        _ = _ := by simp [mul_comm]
    have eq : (∑ i, ((n-(t i).card) - (c-(t i).sum))) + (∑ i, (c-(t i).sum)) =
        ∑ i, (n-(t i).card) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (le i)
    rw [show k+2+1 = 3+k by omega,sum_range_add] at mass wt
    rw [← high_card] at mass
    rw [← high_sum] at wt
    simp only [sum_range_succ,sum_range_zero,zero_add,zero_mul,one_mul] at mass wt
    omega

lemma odd_total {k m c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) (hs : ∀ i, t i = 0 ∨ ∃ v ∈ (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v)), t i = {v})
    (hk : k+2 ≤ c) (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (wt : y 1 + 2*y 2 + ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum = c*m) :
    ∑ i, (c-(t i).sum)%2 ≤ y 1 := by
  let ct (v : ℕ) : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.count v
      map_zero' := by simp
      map_add' := by intros; simp }

  have ct_high {k v : ℕ} (y : ℕ → ℕ) :
      ct v ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) = if 3 ≤ v ∧ v ≤ k+2 then y v else 0 := by
    rw [map_sum]
    have rep (w r : ℕ) : ct v (Multiset.replicate r w) = if w = v then r else 0 :=
      Multiset.count_replicate v w r
    simp only [rep]
    by_cases hv : 3 ≤ v
    · have e (i) : 3+i = v ↔ i = v-3 := by omega
      simp only [e,sum_ite_eq',mem_range]
      split_ifs <;> first | omega | rw [show 3+(v-3) = v by omega]
    · rw [if_neg (by omega)]
      exact sum_eq_zero fun i _ => if_neg (by omega)

  have ct_single (v w : ℕ) : ct v {w} = if v = w then 1 else 0 :=
    Multiset.count_singleton v w

  have h21 : y 2 ≤ y 1 := hy 1 (by omega)
  by_cases four : c = 4
  · subst c
    have h3 : ct 3 ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) ≤ y 1 := by
      rw [ct_high]
      split
      · have := hy 2 (by omega)
        exact le_trans this h21
      · omega
    rw [← ht,map_sum] at h3
    apply le_trans (sum_le_sum ?_) h3
    intro i _
    rcases hs i with e|⟨v,hv,e⟩
    · simp [e]
    · have := high_mem hv
      rw [e,ct_single,Multiset.sum_singleton]
      split <;> omega
  have mono : ct (c-1) ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) ≤ ct (c-2) ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) := by
    rw [ct_high,ct_high]
    split
    · next h =>
      have e := hy (c-2) (by omega)
      rw [show c-2+1 = c-1 by omega] at e
      rwa [if_pos (by omega)]
    · omega
  have bound (i : Fin m) :
      3*((c-(t i).sum)%2) + 2*ct (c-2) (t i) + (t i).sum ≤ c + 2*ct (c-1) (t i) := by
    rcases hs i with e|⟨v,hv,e⟩
    · simp [e]; omega
    · have := high_mem hv
      rw [e,ct_single,ct_single,Multiset.sum_singleton]
      split_ifs <;> omega
  have all := sum_le_sum (s:=univ) fun i _ => bound i
  simp only [sum_add_distrib, ← mul_sum, ← map_sum, ← Multiset.sum_sum, ht, sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul] at all
  rw [Nat.mul_comm m c] at all
  omega

lemma ceiling {k m n c : ℕ} {y : ℕ → ℕ} (hm : 1 ≤ m) (hk : k+2 ≤ c)
    (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (sparse : ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card ≤ m)
    (mass : y 0+y 1+y 2+((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card = n*m)
    (wt : y 1+2*y 2+((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum = c*m) :
    c ≤ 2*n ∨ (c = 2*n+1 ∧ ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card = m) := by
  have avg := high_avg hk hy
  have h0 := hy 0 (by omega)
  have h1 := hy 1 (by omega)
  have le : 2*c*m ≤ 2*n*m + (c+1)*((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card := by
    nlinarith only [mass,wt,h0,h1,avg]
  have up := Nat.mul_le_mul_left (c+1) sparse
  have h : c ≤ 2*n+1 := by
    apply Nat.le_of_mul_le_mul_right _ hm
    nlinarith only [up,le]
  rcases h.eq_or_lt with e|e
  · right
    refine ⟨e,le_antisymm sparse ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < c+1 by omega)
    nlinarith only [le,congrArg (fun z => z*m) e]
  · left; omega

theorem sparse {k n m c : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hk : k+2 ≤ c)
    (y : ℕ → ℕ) (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m)
    (few : ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card ≤ m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n (k+2) c (B i)) ∧
      ∑ i, B i = countMultiset (k+2) y := by
  have M : y 0 + y 1 + y 2 + ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card = n*m := by
    rw [high_card]
    rw [show k+2+1 = 3+k by omega,sum_range_add] at mass
    simpa [sum_range_succ] using mass
  have W : y 1 + 2 * y 2 + ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum = c*m := by
    rw [high_sum]
    rw [show k+2+1 = 3+k by omega,sum_range_add] at wt
    simpa [sum_range_succ] using wt
  obtain ⟨t,ht,hs,hf⟩ := deal ((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) few
  have up := ceiling hm hk hy few M W
  refine finish t ht (expand k y) ?_ ?_ M W ?_
    (zero_total t ht hs hn hk hy mass wt) (odd_total t ht hs hk hy W)
  · intro i
    rcases hs i with e|⟨v,_,e⟩ <;> simp [e]; omega
  · intro i
    rcases hs i with e|⟨v,hv,e⟩
    · simp [e]
    · have := high_mem hv
      simp [e]; omega
  · intro i
    rcases hs i with e|⟨v,hv,e⟩
    · have : c ≤ 2*n := by
        rcases up with h|⟨_,h⟩
        · exact h
        · have := hf h i
          simp [e] at this
      simpa [e]
    · have := high_mem hv
      rw [e,Multiset.card_singleton,Multiset.sum_singleton]
      omega

lemma binary {n m c : ℕ} (hm : 1 ≤ m) (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (1+1), y i = n*m)
    (wt : ∑ i ∈ range (1+1), i*y i = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n 1 c (B i)) ∧
      ∑ i, B i = countMultiset 1 y := by
  simp [sum_range_succ] at mass wt
  have cn : c ≤ n := Nat.le_of_mul_le_mul_right (by omega) hm
  have eq : (n-c)*m = y 0 := by rw [Nat.sub_mul]; omega
  let B : Multiset ℕ := Multiset.replicate (n-c) 0 + Multiset.replicate c 1
  refine ⟨fun _ => B,fun _ => ⟨?_,?_,?_⟩,?_⟩
  · simp [B]; omega
  · intro v hv
    simp only [B,Multiset.mem_add,Multiset.mem_replicate] at hv
    omega
  · simp [B,Multiset.sum_replicate]
  · unfold B
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,Multiset.nsmul_replicate]
    rw [mul_comm m (n-c),mul_comm m c,eq,← wt]
    simp [countMultiset,sum_range_succ]

lemma totals {k m n c : ℕ} (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) :
    y 0+y 1+y 2+((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card = n*m ∧
    y 1+2*y 2+((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum = c*m := by
  rw [show k+2+1 = 3+k by omega,sum_range_add] at mass wt
  rw [high_card,high_sum]
  constructor
  · simpa [sum_range_succ] using mass
  · simpa [sum_range_succ] using wt

lemma heavy {s : Multiset ℕ} (h : ∀ v ∈ s, 3 ≤ v) :
    3*s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    have hi := h i (by simp)
    have h' := ih (fun v hv => h v (by simp [hv]))
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega

lemma spare {k m n c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v)))
    (hs : ∀ i, (t i).sum ≤ c)
    (hc : c ≤ 2*n ∨ ∀ i, c + 2*(t i).card ≤ 2*n+(t i).sum) :
    ∀ i, (t i).card ≤ n ∧ c-(t i).sum ≤ 2*(n-(t i).card) := by
  intro i
  have hw := hs i
  rcases hc with h|h
  · have hi : 3*(t i).card ≤ (t i).sum := by
      apply heavy
      intro v hv
      have hmem : v ∈ (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v)) := by
        rw [← ht]
        exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (high_mem hmem).1
    omega
  · have := h i
    omega

lemma free_zero {k m n c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))) (hs : ∀ i, (t i).sum ≤ c)
    (hc : c ≤ n)
    (mass : y 0+y 1+y 2+((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).card = n*m)
    (wt : y 1+2*y 2+((∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v))).sum = c*m) :
    (∑ i, ((n-(t i).card)-(c-(t i).sum))) ≤ y 0 := by
  have row (i) : (n-(t i).card)-(c-(t i).sum) + (t i).card + c = n+(t i).sum := by
    have hi : 3*(t i).card ≤ (t i).sum := by
      apply heavy
      intro v hv
      have hmem : v ∈ (∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v)) := by
        rw [← ht]
        exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (high_mem hmem).1
    have := hs i
    omega
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => row i)
  simp only [sum_add_distrib,← Multiset.card_sum,← Multiset.sum_sum,ht,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul] at eq
  rw [mul_comm m c,mul_comm m n] at eq
  omega

theorem main : H1 → H2 → H3 → OMA.R_finance_monotone_count_vector_blocks_R3.H1 := by
  intro first second third n K m c hn hK short hc y hy mass wt
  obtain _|_|k := K
  · omega
  · exact binary (by omega) y mass wt
  by_cases few : (∑ v ∈ range k, y (3+v)) ≤ m
  · exact sparse hn (by omega) hc y hy mass wt (by rw [high_card]; exact few)
  have many := Nat.lt_of_not_ge few
  obtain ⟨M,W⟩ := totals y mass wt
  rcases le_or_gt c n with h|h
  · obtain ⟨t,ht,hs,odd⟩ := first n k m c hn short hc h y hy mass wt many
    have bd := spare (n:=n) t ht hs (Or.inl (by omega))
    exact finish t ht (expand k y) (fun i => (bd i).1) hs M W (fun i => (bd i).2)
      (free_zero t ht hs h M W) odd
  rcases le_or_gt c (2*n) with e|e
  · obtain ⟨t,ht,hs,odd,hz⟩ := second n k m c hn short hc h e y hy mass wt many
    have bd := spare (n:=n) t ht hs (Or.inl e)
    exact finish t ht (expand k y) (fun i => (bd i).1) hs M W (fun i => (bd i).2) hz odd
  · obtain ⟨t,ht,hs,odd,hz,cap⟩ := third n k m c hn short hc e y hy mass wt many
    have bd := spare (n:=n) t ht hs (Or.inr cap)
    exact finish t ht (expand k y) (fun i => (bd i).1) hs M W (fun i => (bd i).2) hz odd
end OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1
