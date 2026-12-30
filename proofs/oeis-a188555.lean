import OMAStatements.S_oeis_a188555

open OMA.S_oeis_a188555 Finset PowerSeries
private abbrev Col := Fin 4 → Fin 2
private def legal (c : Col) := ∀ i : Fin 3, ¬ (c i.castSucc = 0 ∧ c i.succ = 1)
private def nextCol (c d : Col) := (∀ i, ¬ (c i = 0 ∧ d i = 1)) ∧
  ∀ i : Fin 3, ¬ (c i.castSucc = 0 ∧ d i.succ = 1) ∧ ¬ (d i.castSucc = 0 ∧ c i.succ = 1)
private instance : DecidablePred legal := fun _ => by unfold legal; infer_instance
private instance (c : Col) : DecidablePred (nextCol c) :=
  fun _ => by unfold nextCol; infer_instance

private def good := univ.filter legal
private def choices (c : Col) := good.filter (nextCol c)
private def blocks : ℕ → Finset Col → Finset (List Col)
  | 0,_ => {[]}
  | n+1,s => s.biUnion fun c => (blocks n (choices c)).image (c :: ·)

private lemma membership (n : ℕ) (s : Finset Col) (hs : s ⊆ good) (l : List Col) :
    l ∈ blocks n s ↔ l.length = n ∧ IsSolution l ∧ ∀ c ∈ l.head?, c ∈ s := by
  induction n generalizing s l with
  | zero => cases l <;> simp [blocks,IsSolution]
  | succ n ih =>
    cases l with
    | nil => simp [blocks]
    | cons c l =>
      have e : c ∈ s → legal c := fun h => (mem_filter.mp (hs h)).2
      have eq (d : Col) : d ∈ choices c ↔ legal d ∧ nextCol c d := by
        simp [choices,good]
      have t : choices c ⊆ good := filter_subset _ _
      have v (m : List Col) : IsSolution m ↔ (∀ x ∈ m,legal x) ∧ m.IsChain nextCol := Iff.rfl
      cases l <;> simp [blocks,ih _ t,v,List.isChain_cons,eq] <;> tauto

private lemma enumerate (n : ℕ) : a n = (blocks n good).card := by
  have e : {l : List Col // l.length = n ∧ IsSolution l} ≃ {l // l ∈ blocks n good} :=
    Equiv.subtypeEquivRight fun l => by
      rw [membership n good (Subset.rfl)]
      cases l <;> simp [good,IsSolution,legal]
      tauto
  rw [a,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

private lemma step (n : ℕ) (s : Finset Col) :
    (blocks (n+1) s).card = ∑ c ∈ s, (blocks n (choices c)).card := by
  rw [blocks,card_biUnion]
  · exact sum_congr rfl fun _ _ => card_image_of_injective _ fun _ _ e => (List.cons.inj e).2
  intro c _ d _ h
  exact disjoint_left.mpr fun _ u v => by
    obtain ⟨_,_,rfl⟩ := mem_image.mp u
    obtain ⟨_,_,e⟩ := mem_image.mp v
    exact h (List.cons.inj e).1.symm

-- From a legal column the height of the initial run of ones either
-- stays the same or drops by one. Count paths by the number of drops.
private def weight (c : Col) (i : ℕ) := if i ≤ (univ.filter fun j => c j = 1).card then 1 else 0
private def B (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => B x i * (x-i)/(i+1)
private def total (x : ℚ) (f : ℕ → ℕ) := ∑ i ∈ range 5, (f i:ℚ)*B x i

private lemma shift (x : ℚ) (f : ℕ → ℕ) (h : f 5 = 0) :
    total (x+1) f = total x (fun i => f i + f (i+1)) := by
  simp [total,sum_range_succ,B,h]
  ring

private lemma sumTotal (s : Finset Col) (f : ℕ → ℕ) (x : ℚ)
    (h : ∀ i < 5, (∑ c ∈ s, weight c i) = f i) :
    ∑ c ∈ s, total x (weight c) = total x f := by
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul,← Nat.cast_sum,h i (mem_range.mp hi)]

private lemma count (n : ℕ) (c : Col) (hc : c ∈ good) :
    ((blocks n (choices c)).card:ℚ) = total n (weight c) := by
  have data : ∀ d ∈ good, weight d 0 = 1 ∧ weight d 5 = 0 ∧
      ∀ i < 5, (∑ e ∈ choices d, weight e i) = weight d i + weight d (i+1) := by
    decide +kernel
  induction n generalizing c with
  | zero => simp [blocks,total,sum_range_succ,B,(data c hc).1]
  | succ n ih =>
    rw [step,Nat.cast_sum,Nat.cast_succ,shift _ _ (data c hc).2.1,
      ← sumTotal _ _ _ (data c hc).2.2]
    exact sum_congr rfl fun d hd => ih d (mem_filter.mp hd).1

private lemma closed (n : ℕ) (h : 1 ≤ n) :
    (a n : ℚ) = (1 / 24) * n ^ 4 - (1 / 12) * n ^ 3 + (23 / 24) * n ^ 2 + (13 / 12) * n + 3 := by
  obtain _|n := n
  · omega
  have totals : ∀ i < 5, (∑ c ∈ good, weight c i) = 5-i := by decide +kernel
  rw [enumerate,step,Nat.cast_sum,sum_congr rfl (count n),sumTotal _ (fun i => 5-i) _ totals]
  norm_num [total,sum_range_succ,B]
  ring

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188555.main := by
  have zero : a 0 = 1 := by rw [enumerate,blocks,card_singleton]
  refine ⟨closed,?_,?_⟩
  · ring_nf
    ext n
    by_cases h : n ≤ 5
    · interval_cases n <;>
        simp (disch := decide) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,zero,closed] <;> norm_num
    have shiftX (p : ℚ⟦X⟧) : coeff n (p*X) = coeff (n-1) p := by
      simpa only [pow_one,if_pos (show 1≤n by omega)] using coeff_mul_X_pow' p 1 n
    simp (disch := omega) [shiftX,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,
      if_neg,if_pos,closed,Nat.cast_sub]
    ring
  intro n hn
  apply Int.cast_injective (α := ℚ)
  simp (disch := omega) [closed,Nat.cast_sub]
  ring
