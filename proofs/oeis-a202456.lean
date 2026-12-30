import OMAStatements.S_oeis_a202456

-- Source: The row inclusion criterion is adapted from proofs/oeis-a202457.lean.
open OMA.S_oeis_a202456 Finset PowerSeries

-- A one with at least three following entries forces the entire suffix.
private lemma front (x : Bool) (l : List Bool) (h : 3 ≤ l.length) :
    windowsOK (x::l) = true ↔ windowsOK l = true ∧ (x = true → ∀ b ∈ l,b=true) := by
  have q : ∀ a b c d, win a b c ≤ win b c d ↔ (a=true → b=true ∧ c=true ∧ d=true) := by decide
  induction l generalizing x with
  | nil => simp at h
  | cons a l ih =>
    rcases l with _|⟨b,_|⟨c,l⟩⟩ <;> try simp at h
    rw [windowsOK,Bool.and_eq_true,decide_eq_true_eq,q]
    simp only [List.forall_mem_cons]
    cases l with
    | nil => simp; tauto
    | cons d l =>
      have e := ih a (by simp)
      simp only [List.forall_mem_cons] at e ⊢
      tauto

private abbrev Row := Fin 5 → Bool
private def rows := univ.filter fun r : Row => windowsOK (List.ofFn r) = true
private def up (r : Row) := rows.filter fun s => ∀ j, r j ≤ s j

private def fits {n : ℕ} (r : Row) (f : Fin n → Row) :=
  (∀ i,f i ∈ up r) ∧ ∀ j, windowsOK (List.ofFn fun i => f i j) = true

private instance {n : ℕ} (r : Row) (f : Fin n → Row) : Decidable (fits r f) := by
  unfold fits
  infer_instance

private lemma peel {n : ℕ} (r s : Row) (f : Fin (n+3) → Row) :
    fits r (Fin.cons s f : Fin (n+4) → Row) ↔ s ∈ up r ∧ fits s f := by
  have rule (j : Fin 5) := front (s j) (List.ofFn fun i => f i j) (by simp)
  unfold fits
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,List.ofFn_succ
    (n := n+3),rule,List.forall_mem_ofFn_iff,forall_and]
  simp only [up,mem_filter]
  constructor
  · rintro ⟨⟨p,h⟩,u,v⟩
    exact ⟨p,fun i => ⟨(h i).1,fun j => Bool.le_iff_imp.mpr fun b => v j b i⟩,u⟩
  · rintro ⟨p,h,u⟩
    exact ⟨⟨p,fun i => ⟨(h i).1,fun j => (p.2 j).trans ((h i).2 j)⟩⟩,u,
      fun j b i => Bool.le_iff_imp.mp ((h i).2 j) b⟩

-- The last three rows are independent after the weakly increasing prefix.
private def W : ℕ → Row → ℤ
  | 0,r => ((up r).card:ℤ)^3
  | n+1,r => ∑ s ∈ up r, W n s

private lemma count (n : ℕ) (r : Row) :
    ((univ.filter fun f : Fin (n+3) → Row => fits r f).card : ℤ) = W n r := by
  induction n generalizing r with
  | zero =>
    have e : (univ.filter fun f : Fin 3 → Row => fits r f) =
        Fintype.piFinset (fun _ : Fin 3 => up r) := by
      ext f
      simp [fits,List.ofFn_succ,windowsOK]
    rw [W,e]
    simp
  | succ n ih =>
    rw [card_filter,← (Fin.consEquiv (fun _ => Row)).sum_comp,Fintype.sum_prod_type,
      Nat.cast_sum,W,show up r = univ.filter (· ∈ up r) by ext; simp,sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s ∈ up r
    · rw [if_pos h,← ih,card_filter]
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,peel,h,true_and]
    · simp [Fin.consEquiv,peel,h]

private lemma value (n : ℕ) : (a (n+1):ℤ) = W n (fun _ => false) := by
  rw [← count,a]
  congr 2
  ext f
  simp [fits,up,rows,good,Row]

-- Rows of the same weight have identical upper intervals up to symmetry.
-- The kernel checks the complete set of initial values and transitions.
private def V (i : ℕ) (r : Row) : ℤ :=
  (([[1000,216,64,27,8,1],
     [1876,380,100,36,9,1],
     [3362,626,146,46,10,1],
     [5735,975,203,57,11,1],
     [9338,1450,272,69,12,1],
     [14586,2076,354,82,13,1],
     [21972,2880,450,96,14,1]]
    : List (List ℤ)).getD i []).getD (univ.filter fun j => r j).card 0

set_option maxHeartbeats 2200000 in
private lemma dataOK : ∀ r ∈ rows,
    W 0 r = V 0 r ∧ (∀ i < 6, V (i+1) r = ∑ s ∈ up r, V i s) ∧
    V 6 r = 6*V 5 r - 15*V 4 r + 20*V 3 r - 15*V 2 r + 6*V 1 r - V 0 r := by decide +kernel

private lemma first (i : ℕ) (h : i ≤ 6) (r : Row) (hr : r ∈ rows) : W i r = V i r := by
  induction i generalizing r with
  | zero => exact (dataOK r hr).1
  | succ i ih =>
    rw [W,(dataOK r hr).2.1 i h]
    exact sum_congr rfl fun s hs => ih (by omega) s (mem_filter.mp hs).1

private lemma recW (m : ℕ) (r : Row) (hr : r ∈ rows) : W (m+6) r =
    6*W (m+5) r - 15*W (m+4) r + 20*W (m+3) r - 15*W (m+2) r + 6*W (m+1) r - W (m+0) r := by
  induction m generalizing r with
  | zero =>
    have h (i : ℕ) (hi : i ≤ 6) := first i hi r hr
    simp (disch := decide) only [Nat.zero_add,h]
    exact (dataOK r hr).2.2
  | succ m ih =>
    have e (i) := W.eq_2 r i
    rw [e (m+6), e (m+5), e (m+4), e (m+3), e (m+2), e (m+1), e (m+0)]
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun s hs => ih s (mem_filter.mp hs).1

set_option maxHeartbeats 2200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202456.main := by
  have b : (fun _ => false) ∈ rows := by decide
  have val (i : ℕ) (h : 1 ≤ i) : (a i : ℤ) = W (i-1) (fun _ => false) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact value i
  have recA (n : ℕ) (hn : 6<n) : (a n:ℤ) =
      6*a (n-1) - 15*a (n-2) + 20*a (n-3) - 15*a (n-4) + 6*a (n-5) - a (n-6) := by
    obtain ⟨m,rfl⟩ : ∃ m,n=m+7 := ⟨n-7,by omega⟩
    simp (disch := omega) only [Nat.reduceSubDiff,val]
    exact recW m _ b
  refine ⟨recA,?_⟩
  have small (i : ℕ) (h : 1 ≤ i) (u : i ≤ 6) : (a i:ℤ) = V (i-1) (fun _ => false) :=
    (val _ h).trans (first _ (by omega) _ b)
  ring_nf
  ext n
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_mk]
  by_cases h : n ≤ 6
  · interval_cases n <;>
      simp (disch := decide) [small] <;>
      norm_num [V,List.getD]
  have step (p : ℤ⟦X⟧) : coeff n (p*X) = coeff (n-1) p := by
    simpa only [pow_one,if_pos (show 1≤n by omega)] using coeff_mul_X_pow' p 1 n
  simp (disch := omega) [step,if_neg,if_pos]
  linear_combination recA n (by omega)
