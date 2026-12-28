import OMAStatements.S_arxiv_2610_37351

-- Reduction arxiv-2610.37351.R2
-- Credit: @PythonProgrammer77
-- The comparison map basics below adapt the cited proof of R1.H1 by @dynamicwebpaige.

namespace OMA.R_arxiv_2610_37351_R2

open OMA.S_arxiv_2610_37351

/-- Ordinary finite double shuffle tested just on word pairs with neither ending in one. -/
def H1 : Prop :=
  ∀ v w : StWord, v.getLast? ≠ some 1 → w.getLast? ≠ some 1 →
    rho (stuffleWord v w) - shuffle (rhoWord v) (rhoWord w) ∈ Submodule.map rho conjSpace

/-- The mixed products of a stuffle multiple of one with an arbitrary word, taken on the
shuffle side after comparison. This only needs products of the indicated basis elements. -/
def H2 : Prop :=
  ∀ v w : StWord,
    shuffle (rho (stuffleWord [1] v)) (rhoWord w) ∈ Submodule.map rho conjSpace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_zero {β : Type} {P : β → Prop} :
    ∀ s ∈ (0 : β →₀ ℚ).support, P s := by
  intro s hs
  simp at hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_single {β : Type} {P : β → Prop} {w : β} {c : ℚ} (hw : P w) :
    ∀ s ∈ (Finsupp.single w c).support, P s := by
  intro s hs
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
  exact hw

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_add {β : Type} {P : β → Prop} {x y : β →₀ ℚ}
    (hx : ∀ s ∈ x.support, P s) (hy : ∀ s ∈ y.support, P s) :
    ∀ s ∈ (x + y).support, P s := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact hx s h
  · exact hy s h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_neg {β : Type} {P : β → Prop} {x : β →₀ ℚ}
    (hx : ∀ s ∈ x.support, P s) :
    ∀ s ∈ (-x).support, P s := by
  intro s hs
  exact hx s (by simpa using hs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_sub {β : Type} {P : β → Prop} {x y : β →₀ ℚ}
    (hx : ∀ s ∈ x.support, P s) (hy : ∀ s ∈ y.support, P s) :
    ∀ s ∈ (x - y).support, P s := by
  rw [sub_eq_add_neg]
  exact supp_add hx (supp_neg hy)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_smul {β : Type} {P : β → Prop} {x : β →₀ ℚ} {c : ℚ}
    (hx : ∀ s ∈ x.support, P s) :
    ∀ s ∈ (c • x).support, P s := by
  intro s hs
  exact hx s (Finsupp.support_smul hs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_finset_sum {ι β : Type} {P : β → Prop}
    (S : Finset ι) (f : ι → (β →₀ ℚ))
    (hf : ∀ i ∈ S, ∀ s ∈ (f i).support, P s) :
    ∀ s ∈ (∑ i ∈ S, f i).support, P s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro s hs
    simp at hs
  | @insert a t ha ih =>
    intro s hs
    rw [Finset.sum_insert ha] at hs
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h1 | h2
    · exact hf a (Finset.mem_insert_self a t) s h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) s h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_sum {α β : Type} {P : β → Prop} {x : α →₀ ℚ} {g : α → ℚ → (β →₀ ℚ)}
    (hg : ∀ a ∈ x.support, ∀ s ∈ (g a (x a)).support, P s) :
    ∀ s ∈ (x.sum g).support, P s := by
  rw [Finsupp.sum]
  exact supp_finset_sum x.support (fun a => g a (x a)) hg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_consL {α : Type} {P : List α → Prop} {a : α} {x : List α →₀ ℚ}
    (hx : ∀ w ∈ x.support, P (a :: w)) :
    ∀ s ∈ (consL a x).support, P s := by
  unfold consL Finsupp.mapDomain
  exact supp_sum (fun w hw => supp_single (hx w hw))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma supp_bilin {α β γ : Type} {P : γ → Prop} {f : α → β → (γ →₀ ℚ)}
    {x : α →₀ ℚ} {y : β →₀ ℚ}
    (hf : ∀ u ∈ x.support, ∀ v ∈ y.support, ∀ s ∈ (f u v).support, P s) :
    ∀ s ∈ (bilin f x y).support, P s := by
  unfold bilin
  exact supp_sum (fun u hu => supp_sum (fun v hv => supp_smul (hf u hu v hv)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma bilin_zero_left {α β γ : Type} {f : α → β → (γ →₀ ℚ)} (y : β →₀ ℚ) :
    bilin f 0 y = 0 := by
  unfold bilin
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma bilin_zero_right {α β γ : Type} {f : α → β → (γ →₀ ℚ)} (x : α →₀ ℚ) :
    bilin f x 0 = 0 := by
  unfold bilin
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma bilin_single_left {α β γ : Type} {f : α → β → (γ →₀ ℚ)}
    (u : α) (c : ℚ) (y : β →₀ ℚ) :
    bilin f (Finsupp.single u c) y = y.sum fun v d => (c * d) • f u v := by
  unfold bilin
  rw [Finsupp.sum_single_index]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma bilin_comm {α γ : Type} {f : α → α → (γ →₀ ℚ)}
    (hf : ∀ u v, f u v = f v u) (x y : α →₀ ℚ) :
    bilin f x y = bilin f y x := by
  unfold bilin
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr (fun v _ => Finsupp.sum_congr (fun u _ => ?_))
  rw [mul_comm, hf]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma bilin_single_one_left {α : Type} {f : α → α → (α →₀ ℚ)} {e : α}
    (he : ∀ v, f e v = Finsupp.single v 1) (y : α →₀ ℚ) :
    bilin f (Finsupp.single e 1) y = y := by
  rw [bilin_single_left]
  conv_rhs => rw [← Finsupp.sum_single y]
  refine Finsupp.sum_congr (fun v _ => ?_)
  rw [one_mul, he, Finsupp.smul_single, smul_eq_mul, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma stuffleWord_comm : ∀ u v : StWord, stuffleWord u v = stuffleWord v u
  | [], [] => rfl
  | [], b :: v => by simp [stuffleWord]
  | a :: u, [] => by simp [stuffleWord]
  | a :: u, b :: v => by
    simp only [stuffleWord]
    rw [stuffleWord_comm u (b :: v), stuffleWord_comm (a :: u) v, stuffleWord_comm u v,
      add_comm a b, add_comm (consL a (stuffleWord (b :: v) u))]
termination_by u v => u.length + v.length

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma stuffle_comm (x y : StWord →₀ ℚ) : stuffle x y = stuffle y x :=
  bilin_comm stuffleWord_comm x y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma stuffle_empty_left (y : StWord →₀ ℚ) :
    stuffle (Finsupp.single [] 1) y = y :=
  bilin_single_one_left (fun v => by simp [stuffleWord]) y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma shuffle_empty_left (y : ShWord →₀ ℚ) :
    shuffle (Finsupp.single [] 1) y = y :=
  bilin_single_one_left (fun v => by simp [shuffleWord]) y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma shuffle_zero_left (y : ShWord →₀ ℚ) : shuffle 0 y = 0 :=
  bilin_zero_left y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma shuffle_zero_right (x : ShWord →₀ ℚ) : shuffle x 0 = 0 :=
  bilin_zero_right x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma depth_nil : List.count (1 : Fin 2) ([] : ShWord) = 0 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma depth_cons (a : Fin 2) (s : ShWord) :
    List.count (1 : Fin 2) (a :: s) = (if a = (1 : Fin 2) then 1 else 0) + List.count (1 : Fin 2) s := by
  fin_cases a <;> simp [add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma depth_append (s t : ShWord) : List.count (1 : Fin 2) (s ++ t) = List.count (1 : Fin 2) s + List.count (1 : Fin 2) t := by
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma depth_replicate_zero (n : ℕ) : List.count (1 : Fin 2) (List.replicate n (0 : Fin 2)) = 0 := by
  simp [List.count_replicate]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma shuffleWord_isSh {u v : ShWord} (hu : (u = [] ∨ u.head? = some (1 : Fin 2))) (hv : (v = [] ∨ v.head? = some (1 : Fin 2))) :
    IsShElem (shuffleWord u v) := by
  cases u with
  | nil =>
    simp only [shuffleWord]
    exact supp_single hv
  | cons a u' =>
    cases v with
    | nil =>
      simp only [shuffleWord]
      exact supp_single hu
    | cons b v' =>
      have ha : a = (1 : Fin 2) := by
        rcases hu with h | h
        · cases h
        · simpa using h
      have hb : b = (1 : Fin 2) := by
        rcases hv with h | h
        · cases h
        · simpa using h
      subst ha
      subst hb
      simp only [shuffleWord]
      exact supp_add
        (supp_consL (fun _ _ => Or.inr rfl))
        (supp_consL (fun _ _ => Or.inr rfl))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma isShElem_shuffle {x y : ShWord →₀ ℚ} (hx : IsShElem x) (hy : IsShElem y) :
    IsShElem (shuffle x y) :=
  supp_bilin (fun u hu v hv => shuffleWord_isSh (hx u hu) (hy v hv))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma shuffleWord_depth : ∀ u v : ShWord,
    ∀ s ∈ (shuffleWord u v).support, List.count (1 : Fin 2) s = List.count (1 : Fin 2) u + List.count (1 : Fin 2) v
  | [], v => by
    simp only [shuffleWord, depth_nil, zero_add]
    exact supp_single rfl
  | a :: u, [] => by
    simp only [shuffleWord, depth_nil, add_zero]
    exact supp_single rfl
  | a :: u, b :: v => by
    simp only [shuffleWord]
    refine supp_add ?_ ?_
    · refine supp_consL (fun t ht => ?_)
      have ih := shuffleWord_depth u (b :: v) t ht
      rw [depth_cons, depth_cons, ih, add_assoc]
    · refine supp_consL (fun t ht => ?_)
      have ih := shuffleWord_depth (a :: u) v t ht
      rw [depth_cons, ih, depth_cons b v]
      omega
termination_by u v => u.length + v.length

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma shuffle_depth {P : ℕ → Prop} {x y : ShWord →₀ ℚ}
    (h : ∀ u ∈ x.support, ∀ v ∈ y.support, P (List.count (1 : Fin 2) u + List.count (1 : Fin 2) v)) :
    ∀ s ∈ (shuffle x y).support, P (List.count (1 : Fin 2) s) :=
  supp_bilin (fun u hu v hv s hs => by rw [shuffleWord_depth u v s hs]; exact h u hu v hv)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma gammaWord_cons (i : ℕ+) (w : StWord) :
    gammaWord (i :: w) =
      (1 : Fin 2) :: (List.replicate ((i : ℕ) - 1) (0 : Fin 2) ++ gammaWord w) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma gammaWord_isSh (w : StWord) : ((gammaWord w) = [] ∨ (gammaWord w).head? = some (1 : Fin 2)) := by
  cases w with
  | nil => exact Or.inl rfl
  | cons i w' => rw [gammaWord_cons]; exact Or.inr rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma gammaWord_depth (w : StWord) : List.count (1 : Fin 2) (gammaWord w) = w.length := by
  induction w with
  | nil => rfl
  | cons i w' ih =>
    rw [gammaWord_cons, depth_cons, depth_append, depth_replicate_zero, ih]
    simp only [↓reduceIte, zero_add, List.length_cons]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma split_leading_zeros (t : ShWord) :
    ∃ (k : ℕ) (r : ShWord),
      t = List.replicate k (0 : Fin 2) ++ r ∧ (r = [] ∨ r.head? = some (1 : Fin 2)) ∧ r.length ≤ t.length := by
  induction t with
  | nil => exact ⟨0, [], rfl, Or.inl rfl, le_rfl⟩
  | cons b t' ih =>
    fin_cases b
    · obtain ⟨k, r, htr, hr, hlen⟩ := ih
      refine ⟨k + 1, r, ?_, hr, ?_⟩
      · simp [List.replicate_succ, htr]
      · simp
        omega
    · exact ⟨0, (1 : Fin 2) :: t', rfl, Or.inr rfl, le_rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma gammaWord_surjective_aux :
    ∀ n : ℕ, ∀ s : ShWord, s.length ≤ n → (s = [] ∨ s.head? = some (1 : Fin 2)) → ∃ w : StWord, gammaWord w = s := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    cases s with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp at hs
  | succ n ih =>
    intro s hlen hs
    cases s with
    | nil => exact ⟨[], rfl⟩
    | cons a t =>
      have ha : a = (1 : Fin 2) := by
        rcases hs with h | h
        · cases h
        · simpa using h
      subst ha
      obtain ⟨k, r, htr, hr, hrlen⟩ := split_leading_zeros t
      have hrn : r.length ≤ n := by
        simp at hlen
        omega
      obtain ⟨u, hu⟩ := ih r hrn hr
      let i : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      refine ⟨i :: u, ?_⟩
      rw [gammaWord_cons, hu]
      have hi : (i : ℕ) - 1 = k := Nat.add_sub_cancel k 1
      rw [hi, ← htr]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma gammaWord_surjective (s : ShWord) (hs : (s = [] ∨ s.head? = some (1 : Fin 2))) :
    ∃ w : StWord, gammaWord w = s :=
  gammaWord_surjective_aux s.length s le_rfl hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma oneZeros_isSh (m : ℕ) : ((oneZeros m) = [] ∨ (oneZeros m).head? = some (1 : Fin 2)) := Or.inr rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma oneZeros_depth (m : ℕ) : List.count (1 : Fin 2) (oneZeros m) = 1 := by
  simp [oneZeros, depth_replicate_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma powCoeff_eq_zero_of_lt : ∀ n k : ℕ, k < 2 * n → powCoeff n k = 0
  | 0, k, h => by omega
  | n + 1, k, h => by
    simp only [powCoeff]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k + 1 := (Finset.mem_Ico.mp hm).2
    rw [powCoeff_eq_zero_of_lt n (k - m) (by omega), shuffle_zero_right, smul_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma powCoeff_isSh : ∀ n k : ℕ, IsShElem (powCoeff n k)
  | 0, k => by
    simp only [powCoeff]
    split_ifs
    · exact supp_single (Or.inl rfl)
    · exact supp_zero
  | n + 1, k => by
    simp only [powCoeff]
    refine supp_finset_sum _ _ (fun m _ => supp_smul ?_)
    exact isShElem_shuffle (supp_single (oneZeros_isSh m)) (powCoeff_isSh n (k - m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma powCoeff_depth : ∀ n k : ℕ, ∀ s ∈ (powCoeff n k).support, List.count (1 : Fin 2) s = n
  | 0, k => by
    simp only [powCoeff]
    split_ifs
    · exact supp_single rfl
    · exact supp_zero
  | n + 1, k => by
    simp only [powCoeff]
    refine supp_finset_sum _ _ (fun m _ => supp_smul ?_)
    refine shuffle_depth (P := fun d => d = n + 1) (fun u hu v hv => ?_)
    have hu' : u = oneZeros m := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [hu', oneZeros_depth, powCoeff_depth n (k - m) v hv]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma lam_zero : lam 0 = Finsupp.single [] 1 := by
  simp [lam, powCoeff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma lam_one : lam 1 = 0 := by
  simp [lam, Finset.sum_range_succ, powCoeff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma lam_isSh (k : ℕ) : IsShElem (lam k) := by
  unfold lam
  exact supp_finset_sum _ _ (fun n _ => supp_smul (powCoeff_isSh n k))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma lam_depth_bound (k : ℕ) : ∀ s ∈ (lam k).support, 2 * List.count (1 : Fin 2) s ≤ k := by
  unfold lam
  refine supp_finset_sum _ _ (fun n _ => supp_smul ?_)
  by_cases h : k < 2 * n
  · rw [powCoeff_eq_zero_of_lt n k h]
    exact supp_zero
  · intro s hs
    rw [powCoeff_depth n k s hs]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma rhoWord_isSh (w : StWord) : IsShElem (rhoWord w) := by
  unfold rhoWord
  refine supp_finset_sum _ _ (fun k _ => ?_)
  split_ifs
  · exact isShElem_shuffle (lam_isSh k) (supp_single (gammaWord_isSh _))
  · exact supp_zero

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma rho_isSh (x : StWord →₀ ℚ) : IsShElem (rho x) := by
  change IsShElem (Finsupp.linearCombination ℚ rhoWord x)
  rw [Finsupp.linearCombination_apply]
  exact supp_sum (fun w _ => supp_smul (rhoWord_isSh w))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma rhoWord_stOne : rhoWord [(1 : ℕ+)] = shOne := by
  unfold rhoWord
  simp [Finset.sum_range_succ, lam_zero, lam_one, shuffle_empty_left, shuffle_zero_left,
    gammaWord, shOne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma rho_stOne : rho stOne = shOne := by
  simp [rho, stOne, rhoWord_stOne]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma rho_tail (w : StWord) :
    ∀ s ∈ (rhoWord w - Finsupp.single (gammaWord w) 1).support,
      List.count (1 : Fin 2) s < w.length := by
  have e : rhoWord w =
      Finsupp.single (gammaWord w) 1 + (∑ k ∈ Finset.range w.length,
    if w.drop (w.length - (k + 1)) = List.replicate (k + 1) (1 : ℕ+) then
      shuffle (lam (k + 1)) (Finsupp.single (gammaWord (w.take (w.length - (k + 1)))) 1)
    else 0) := by
    unfold rhoWord
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    simp [lam_zero, shuffle_empty_left]
  rw [e, add_sub_cancel_left]
  refine supp_finset_sum _ _ (fun k hk => ?_)
  have hkw : k < w.length := Finset.mem_range.mp hk
  split_ifs
  · cases k with
    | zero =>
      rw [lam_one, shuffle_zero_left]
      exact supp_zero
    | succ k' =>
      refine shuffle_depth (P := fun d => d < w.length) (fun u hu v hv => ?_)
      have hv' : v = gammaWord (w.take (w.length - (k' + 2))) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
      have hu_bound : 2 * List.count (1 : Fin 2) u ≤ k' + 2 := lam_depth_bound (k' + 2) u hu
      rw [hv', gammaWord_depth, List.length_take]
      omega
  · exact supp_zero

lemma range_from_words (u : ShWord →₀ ℚ)
    (h : ∀ s ∈ u.support, Finsupp.single s 1 ∈ LinearMap.range rho) :
    u ∈ LinearMap.range rho := by
  have he := Finsupp.sum_single u
  rw [← he]
  refine Submodule.sum_mem _ ?_
  intro s hs
  simpa using (LinearMap.range rho).smul_mem (u s) (h s hs)

lemma rho_word_range (w : StWord) :
    Finsupp.single (gammaWord w) 1 ∈ LinearMap.range rho := by
  have h : rhoWord w ∈ LinearMap.range rho :=
    ⟨Finsupp.single w 1, by simp [rho]⟩
  have ht : rhoWord w - Finsupp.single (gammaWord w) 1 ∈ LinearMap.range rho := by
    have hsub : IsShElem (rhoWord w - Finsupp.single (gammaWord w) 1) :=
      supp_sub (rhoWord_isSh w) (supp_single (gammaWord_isSh w))
    refine range_from_words _ (fun s hs => ?_)
    obtain ⟨a, ha⟩ := gammaWord_surjective s (hsub s hs)
    have hlt : a.length < w.length := by
      rw [← gammaWord_depth, ha]
      exact rho_tail w s hs
    rw [← ha]
    exact rho_word_range a
  simpa using (LinearMap.range rho).sub_mem h ht
termination_by w.length

lemma rho_surj (u : ShWord →₀ ℚ) (hu : IsShElem u) : ∃ x, rho x = u := by
  apply LinearMap.mem_range.mp
  refine range_from_words _ (fun s hs => ?_)
  obtain ⟨w, rfl⟩ := gammaWord_surjective s (hu s hs)
  exact rho_word_range w

lemma shuffleWord_comm : ∀ u v : ShWord, shuffleWord u v = shuffleWord v u
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by simp [shuffleWord]
  | a :: u, b :: v => by
    simp only [shuffleWord]
    rw [shuffleWord_comm u (b :: v), shuffleWord_comm (a :: u) v, add_comm]
termination_by u v => u.length + v.length

lemma shuffle_comm (x y : ShWord →₀ ℚ) : shuffle x y = shuffle y x :=
  bilin_comm shuffleWord_comm x y

lemma b_lin {α : Type} (f : α → α → (α →₀ ℚ)) (y : α →₀ ℚ) :
    ∃ L : (α →₀ ℚ) →ₗ[ℚ] (α →₀ ℚ), ∀ x, L x = bilin f x y := by
  refine ⟨Finsupp.linearCombination ℚ (fun u => y.sum (fun v c => c • f u v)), fun x => ?_⟩
  rw [Finsupp.linearCombination_apply]
  unfold bilin
  refine Finsupp.sum_congr (fun u _ => ?_)
  simp only [Finsupp.smul_sum, mul_smul]

lemma c_unit {α : Type} (a : α) (u : List α) :
    consL a (Finsupp.single u 1) = Finsupp.single (a :: u) 1 :=
  Finsupp.mapDomain_single

lemma c_add {α : Type} (a : α) (u v : List α →₀ ℚ) :
    consL a (u + v) = consL a u + consL a v :=
  map_add (Finsupp.lmapDomain ℚ ℚ (List.cons a)) u v

lemma c_smul {α : Type} (a : α) (c : ℚ) (u : List α →₀ ℚ) :
    consL a (c • u) = c • consL a u :=
  map_smul (Finsupp.lmapDomain ℚ ℚ (List.cons a)) c u

lemma c_zero {α : Type} (a : α) : consL a 0 = 0 :=
  map_zero (Finsupp.lmapDomain ℚ ℚ (List.cons a))

lemma on_basis {α : Type} (P : (α →₀ ℚ) → Prop) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u + v)) (hs : ∀ c : ℚ, ∀ u, P u → P (c • u))
    (ho : ∀ w, P (Finsupp.single w 1)) (x) : P x := by
  refine Finsupp.induction_linear x hz ha (fun w c => ?_)
  simpa using hs c _ (ho w)

lemma stuffle_atom (u v : StWord) :
    stuffle (Finsupp.single u 1) (Finsupp.single v 1) = stuffleWord u v := by
  unfold stuffle
  rw [bilin_single_left, Finsupp.sum_single_index (by simp)]
  simp

lemma stuffle_add (u v w : StWord →₀ ℚ) :
    stuffle (u + v) w = stuffle u w + stuffle v w := by
  obtain ⟨L,h⟩ := b_lin stuffleWord w
  unfold stuffle
  simp only [← h, map_add]

lemma stuffle_add' (u v w : StWord →₀ ℚ) :
    stuffle u (v + w) = stuffle u v + stuffle u w := by
  rw [stuffle_comm, stuffle_add, stuffle_comm v, stuffle_comm w]

lemma stuffle_smul (c : ℚ) (v w : StWord →₀ ℚ) :
    stuffle (c • v) w = c • stuffle v w := by
  obtain ⟨L,h⟩ := b_lin stuffleWord w
  unfold stuffle
  simp only [← h, map_smul]

lemma stuffle_smul' (c : ℚ) (v w : StWord →₀ ℚ) :
    stuffle v (c • w) = c • stuffle v w := by
  rw [stuffle_comm, stuffle_smul, stuffle_comm w]


lemma shuffle_atom (u v : ShWord) :
    shuffle (Finsupp.single u 1) (Finsupp.single v 1) = shuffleWord u v := by
  unfold shuffle
  rw [bilin_single_left, Finsupp.sum_single_index (by simp)]
  simp

lemma shuffle_add (u v w : ShWord →₀ ℚ) :
    shuffle (u + v) w = shuffle u w + shuffle v w := by
  obtain ⟨L,h⟩ := b_lin shuffleWord w
  unfold shuffle
  simp only [← h, map_add]

lemma shuffle_add' (u v w : ShWord →₀ ℚ) :
    shuffle u (v + w) = shuffle u v + shuffle u w := by
  rw [shuffle_comm, shuffle_add, shuffle_comm v, shuffle_comm w]

lemma shuffle_smul (c : ℚ) (v w : ShWord →₀ ℚ) :
    shuffle (c • v) w = c • shuffle v w := by
  obtain ⟨L,h⟩ := b_lin shuffleWord w
  unfold shuffle
  simp only [← h, map_smul]

lemma shuffle_smul' (c : ℚ) (v w : ShWord →₀ ℚ) :
    shuffle v (c • w) = c • shuffle v w := by
  rw [shuffle_comm, shuffle_smul, shuffle_comm w]


lemma stuffle_zero_left (y : StWord →₀ ℚ) : stuffle 0 y = 0 := bilin_zero_left y
lemma stuffle_zero_right (y : StWord →₀ ℚ) : stuffle y 0 = 0 := bilin_zero_right y

lemma stuffle_cons (a b : ℕ+) (X Y : StWord →₀ ℚ) :
    stuffle (consL a X) (consL b Y) =
      consL a (stuffle X (consL b Y)) + consL b (stuffle (consL a X) Y) +
      consL (a + b) (stuffle X Y) := by
  induction X using on_basis with
  | hz => simp only [c_zero, stuffle_zero_left, add_zero]
  | ha _ _ h k => simp only [c_add, stuffle_add, h, k]; abel
  | hs _ _ h => simp only [c_smul, stuffle_smul, h, smul_add]
  | ho x =>
    induction Y using on_basis with
    | hz => simp only [c_zero, stuffle_zero_right, add_zero]
    | ha _ _ h k => simp only [c_add, stuffle_add', h, k]; abel
    | hs _ _ h => simp only [c_smul, stuffle_smul', h, smul_add]
    | ho y => simp only [c_unit, stuffle_atom, stuffleWord]

lemma stuffle_one_cons (a : ℕ+) (X : StWord →₀ ℚ) :
    stuffle stOne (consL a X) =
      consL 1 (consL a X) + consL a (stuffle stOne X) + consL (1 + a) X := by
  rw [show stOne = consL 1 (Finsupp.single [] 1) from (c_unit _ _).symm]
  rw [stuffle_cons, stuffle_empty_left, c_unit, stuffle_empty_left]


lemma shuffle_cons (a b : Fin 2) (X Y : ShWord →₀ ℚ) :
    shuffle (consL a X) (consL b Y) =
      consL a (shuffle X (consL b Y)) + consL b (shuffle (consL a X) Y) := by
  induction X using on_basis with
  | hz => simp only [c_zero, shuffle_zero_left, add_zero]
  | ha _ _ h k => simp only [c_add, shuffle_add, h, k]; abel
  | hs _ _ h => simp only [c_smul, shuffle_smul, h, smul_add]
  | ho x =>
    induction Y using on_basis with
    | hz => simp only [c_zero, shuffle_zero_right, add_zero]
    | ha _ _ h k => simp only [c_add, shuffle_add', h, k]; abel
    | hs _ _ h => simp only [c_smul, shuffle_smul', h, smul_add]
    | ho y => simp only [c_unit, shuffle_atom, shuffleWord]

lemma shuffle_one_cons (a : Fin 2) (X : ShWord →₀ ℚ) :
    shuffle shOne (consL a X) =
      consL 1 (consL a X) + consL a (shuffle shOne X) := by
  rw [show shOne = consL 1 (Finsupp.single [] 1) from (c_unit _ _).symm]
  rw [shuffle_cons, shuffle_empty_left, c_unit]



lemma stuffle_one_assoc_atom : ∀ u v : StWord,
    stuffle stOne (stuffle (Finsupp.single u 1) (Finsupp.single v 1)) =
      stuffle (stuffle stOne (Finsupp.single u 1)) (Finsupp.single v 1)
  | [], v => by
    rw [stuffle_empty_left, stuffle_comm stOne (Finsupp.single [] 1), stuffle_empty_left]
  | a :: u, [] => by
    have hr : ∀ w, stuffle w (Finsupp.single [] 1) = w :=
      fun w => (stuffle_comm _ _).trans (stuffle_empty_left w)
    rw [hr, hr]
  | a :: u, b :: v => by
    have i := stuffle_one_assoc_atom u (b :: v)
    have j := stuffle_one_assoc_atom (a :: u) v
    rw [← c_unit] at i j
    rw [← c_unit, ← c_unit, stuffle_cons]
    simp only [stuffle_add', stuffle_one_cons, i, j, stuffle_one_assoc_atom u v]
    simp only [stuffle_add, stuffle_cons, c_add, add_assoc]
    abel
termination_by u v => u.length + v.length

lemma stuffle_one_assoc (U V : StWord →₀ ℚ) :
    stuffle stOne (stuffle U V) = stuffle (stuffle stOne U) V := by
  induction U using on_basis with
  | hz => simp only [stuffle_zero_left, stuffle_zero_right]
  | ha _ _ h k => simp only [stuffle_add, stuffle_add', h, k]
  | hs _ _ h => simp only [stuffle_smul, stuffle_smul', h]
  | ho u =>
    induction V using on_basis with
    | hz => simp only [stuffle_zero_right]
    | ha _ _ h k => simp only [stuffle_add', h, k]
    | hs _ _ h => simp only [stuffle_smul', h]
    | ho v => exact stuffle_one_assoc_atom u v


lemma shuffle_one_assoc_atom : ∀ u v : ShWord,
    shuffle shOne (shuffle (Finsupp.single u 1) (Finsupp.single v 1)) =
      shuffle (shuffle shOne (Finsupp.single u 1)) (Finsupp.single v 1)
  | [], v => by
    rw [shuffle_empty_left, shuffle_comm shOne (Finsupp.single [] 1), shuffle_empty_left]
  | a :: u, [] => by
    have hr : ∀ w, shuffle w (Finsupp.single [] 1) = w :=
      fun w => (shuffle_comm _ _).trans (shuffle_empty_left w)
    rw [hr, hr]
  | a :: u, b :: v => by
    have i := shuffle_one_assoc_atom u (b :: v)
    have j := shuffle_one_assoc_atom (a :: u) v
    rw [← c_unit] at i j
    rw [← c_unit, ← c_unit, shuffle_cons]
    simp only [shuffle_add', shuffle_one_cons, i, j]
    simp only [shuffle_add, shuffle_cons, c_add]
    abel
termination_by u v => u.length + v.length

lemma shuffle_one_assoc (U V : ShWord →₀ ℚ) :
    shuffle shOne (shuffle U V) = shuffle (shuffle shOne U) V := by
  induction U using on_basis with
  | hz => simp only [shuffle_zero_left, shuffle_zero_right]
  | ha _ _ h k => simp only [shuffle_add, shuffle_add', h, k]
  | hs _ _ h => simp only [shuffle_smul, shuffle_smul', h]
  | ho u =>
    induction V using on_basis with
    | hz => simp only [shuffle_zero_right]
    | ha _ _ h k => simp only [shuffle_add', h, k]
    | hs _ _ h => simp only [shuffle_smul', h]
    | ho v => exact shuffle_one_assoc_atom u v


/-- After killing words with a nonempty admissible prefix and at most n trailing ones,
multiplying n ones by one leaves just the (n+1) identical insertion terms. -/
lemma run_pivot {V : Type} [AddCommGroup V] [Module ℚ V]
    (n : ℕ) (f : (StWord →₀ ℚ) →ₗ[ℚ] V)
    (h : ∀ k ≤ n, ∀ u : StWord, u ≠ [] → u.getLast? ≠ some 1 →
      f (Finsupp.single (u ++ List.replicate k 1) 1) = 0) :
    f (stuffleWord [1] (List.replicate n 1)) =
      ((n : ℚ) + 1) • f (Finsupp.single (List.replicate (n+1) 1) 1) := by
  induction n generalizing f with
  | zero => simp [stuffleWord]
  | succ n ih =>
    let g := f.comp (Finsupp.lmapDomain ℚ ℚ (List.cons (1 : ℕ+)))
    have hg : ∀ k ≤ n, ∀ u : StWord, u ≠ [] → u.getLast? ≠ some 1 →
        g (Finsupp.single (u ++ List.replicate k 1) 1) = 0 := by
      intro k hk u hu he
      simp only [g, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact h k (by omega) (1 :: u) (by simp)
        (by rwa [List.getLast?_cons_of_ne_nil hu])
    have hi := ih g hg
    simp only [g, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] at hi
    have hm := h n (by omega) [1+1] (by simp) (by decide)
    rw [List.replicate_succ, stuffleWord]
    simp only [stuffleWord, map_add, consL, Finsupp.mapDomain_single,
      List.replicate_succ, List.singleton_append, Nat.cast_succ] at hm hi ⊢
    rw [hi, hm, add_zero, add_comm]
    simp only [add_smul, one_smul]

/-- The pivot formula with an arbitrary admissible prefix. -/
lemma prefix_pivot {V : Type} [AddCommGroup V] [Module ℚ V]
    (n : ℕ) (f : (StWord →₀ ℚ) →ₗ[ℚ] V)
    (h : ∀ k ≤ n, ∀ u : StWord, u ≠ [] → u.getLast? ≠ some 1 →
      f (Finsupp.single (u ++ List.replicate k 1) 1) = 0)
    (u : StWord) (hu : u.getLast? ≠ some 1) :
    f (stuffleWord [1] (u ++ List.replicate n 1)) =
      ((n : ℚ) + 1) • f (Finsupp.single (u ++ List.replicate (n+1) 1) 1) := by
  induction u generalizing f with
  | nil => exact run_pivot n f h
  | cons a u ih =>
    let g := f.comp (Finsupp.lmapDomain ℚ ℚ (List.cons a))
    have hg : ∀ k ≤ n, ∀ v : StWord, v ≠ [] → v.getLast? ≠ some 1 →
        g (Finsupp.single (v ++ List.replicate k 1) 1) = 0 := by
      intro k hk v hv he
      simp only [g, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact h k hk (a :: v) (by simp) (by rwa [List.getLast?_cons_of_ne_nil hv])
    have he : u.getLast? ≠ some 1 := by
      by_cases h0 : u = []
      · simp [h0]
      · rwa [List.getLast?_cons_of_ne_nil h0] at hu
    have hi := ih g hg he
    have hl := h n le_rfl (1 :: a :: u) (by simp) (by rwa [List.getLast?_cons_cons])
    have hm := h n le_rfl ((1+a) :: u) (by simp) (by
      by_cases h0 : u = []
      · subst u
        simp
        intro e
        have heq := congrArg (fun a : ℕ+ => (a : ℕ)) e
        simp at heq
      · rwa [List.getLast?_cons_of_ne_nil h0])
    simp only [List.cons_append, g, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] at hl hm hi ⊢
    rw [stuffleWord]
    simp only [stuffleWord, consL, Finsupp.mapDomain_single, map_add, hl, hm, hi, zero_add,
      add_zero]

lemma suffices_admissible (M : Submodule ℚ (StWord →₀ ℚ))
    (h : ∀ u : StWord, u.getLast? ≠ some 1 → Finsupp.single u 1 ∈ M)
    (ha : ∀ x, stuffle stOne x ∈ M) : ∀ x, x ∈ M := by
  have run : ∀ n : ℕ, ∀ u : StWord, u.getLast? ≠ some 1 →
      Finsupp.single (u ++ List.replicate n 1) 1 ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu
      cases n with
      | zero => simpa using h u hu
      | succ n =>
        have p := prefix_pivot n M.mkQ (fun k hk v _ hv =>
          (Submodule.Quotient.mk_eq_zero M).mpr (ih k (by omega) v hv)) u hu
        have ha' := ha (Finsupp.single (u ++ List.replicate n 1) 1)
        rw [stOne, stuffle_atom] at ha'
        have hz : M.mkQ (stuffleWord [1] (u ++ List.replicate n 1)) = 0 :=
          (Submodule.Quotient.mk_eq_zero M).mpr ha'
        rw [hz, eq_comm, smul_eq_zero] at p
        exact (Submodule.Quotient.mk_eq_zero M).mp (p.resolve_left (by positivity))
  have split : ∀ w : StWord, ∃ u : StWord, ∃ k : ℕ,
      u.getLast? ≠ some 1 ∧ w = u ++ List.replicate k 1 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨[], 0, by simp, rfl⟩
    | append_singleton w a ih =>
      by_cases ha1 : a = 1
      · obtain ⟨u, k, hu, rfl⟩ := ih
        exact ⟨u, k+1, hu, by simp [ha1, List.replicate_succ']⟩
      · exact ⟨w ++ [a], 0, by simpa, by simp⟩
  intro x
  induction x using on_basis with
  | hz => exact M.zero_mem
  | ha _ _ h k => exact M.add_mem h k
  | hs c _ h => exact M.smul_mem c h
  | ho w =>
    obtain ⟨u,k,hu,rfl⟩ := split w
    exact run k u hu

lemma A_mem (x : StWord →₀ ℚ) : stuffle stOne x ∈ conjSpace :=
  (show Submodule.span ℚ {a | ∃ b, a = stuffle stOne b} ≤ conjSpace from
    le_sup_left) (Submodule.subset_span ⟨x, rfl⟩)

lemma shOne_ok : IsShElem shOne := supp_single (Or.inr rfl)

lemma B_image (u : ShWord →₀ ℚ) (hu : IsShElem u) :
    shuffle shOne u ∈ Submodule.map rho conjSpace := by
  obtain ⟨z, hz⟩ := rho_surj _ (isShElem_shuffle shOne_ok hu)
  refine ⟨z, ?_, hz⟩
  unfold conjSpace
  apply Submodule.mem_sup_right
  rw [Submodule.mem_comap, hz]
  exact Submodule.subset_span ⟨u, hu, rfl⟩

lemma from_image (x : StWord →₀ ℚ)
    (h : rho x ∈ Submodule.map rho conjSpace) : x ∈ conjSpace := by
  obtain ⟨y,hy,e⟩ := h
  have hk : x-y ∈ conjSpace := by
    unfold conjSpace
    apply Submodule.mem_sup_right
    rw [Submodule.mem_comap, map_sub, e, sub_self]
    exact zero_mem _
  simpa using conjSpace.add_mem hk hy

lemma mixed (h2 : H2) (a b : StWord →₀ ℚ) :
    shuffle (rho (stuffle stOne a)) (rho b) ∈ Submodule.map rho conjSpace := by
  induction a using on_basis with
  | hz => rw [stuffle_zero_right, map_zero, shuffle_zero_left]; exact zero_mem _
  | ha _ _ h k =>
    rw [stuffle_add', map_add, shuffle_add]
    exact Submodule.add_mem _ h k
  | hs c _ h =>
    rw [stuffle_smul', map_smul, shuffle_smul]
    exact Submodule.smul_mem _ c h
  | ho v =>
    induction b using on_basis with
    | hz => rw [map_zero, shuffle_zero_right]; exact zero_mem _
    | ha _ _ h k =>
      rw [map_add, shuffle_add']
      exact Submodule.add_mem _ h k
    | hs c _ h =>
      rw [map_smul, shuffle_smul']
      exact Submodule.smul_mem _ c h
    | ho w =>
      rw [stOne, stuffle_atom]
      have eq : rho (Finsupp.single w 1) = rhoWord w := by simp [rho]
      rw [eq]
      exact h2 v w

/-- Stability on the shuffle side is forced by just the mixed tests. -/
lemma image_closed (h2 : H2) {a : StWord →₀ ℚ}
    (ha : a ∈ conjSpace) (b : StWord →₀ ℚ) :
    shuffle (rho a) (rho b) ∈ Submodule.map rho conjSpace := by
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp ha
  clear ha
  rw [map_add, shuffle_add]
  apply Submodule.add_mem
  · induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨c, rfl⟩ := h
      exact mixed h2 c b
    | zero => rw [map_zero, shuffle_zero_left]; exact zero_mem _
    | add _ _ _ _ h k =>
      rw [map_add, shuffle_add]
      exact Submodule.add_mem _ h k
    | smul c _ _ h =>
      rw [map_smul, shuffle_smul]
      exact Submodule.smul_mem _ c h
  · rw [Submodule.mem_comap] at hw
    generalize rho w = z at hw ⊢
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨c, hc, rfl⟩ := h
      rw [← shuffle_one_assoc]
      exact B_image _ (isShElem_shuffle hc (rho_isSh b))
    | zero => rw [shuffle_zero_left]; exact zero_mem _
    | add _ _ _ _ h k =>
      rw [shuffle_add]
      exact Submodule.add_mem _ h k
    | smul c _ _ h =>
      rw [shuffle_smul]
      exact Submodule.smul_mem _ c h

lemma extend_finite (h2 : H2) (b : StWord →₀ ℚ)
    (h : ∀ v : StWord, v.getLast? ≠ some 1 →
      rho (stuffle (Finsupp.single v 1) b) - shuffle (rho (Finsupp.single v 1)) (rho b)
        ∈ Submodule.map rho conjSpace) (a : StWord →₀ ℚ) :
    rho (stuffle a b) - shuffle (rho a) (rho b) ∈ Submodule.map rho conjSpace := by
  obtain ⟨L, hl⟩ := b_lin stuffleWord b
  obtain ⟨M, hm⟩ := b_lin shuffleWord (rho b)
  let D := rho.comp L - M.comp rho
  have he (x) : D x = rho (stuffle x b) - shuffle (rho x) (rho b) := by
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, hl, hm, stuffle, shuffle]
  rw [← he]
  change a ∈ Submodule.comap D (Submodule.map rho conjSpace)
  refine suffices_admissible _ (fun v hv => ?_) (fun x => ?_) a
  · rw [Submodule.mem_comap, he]
    exact h v hv
  · rw [Submodule.mem_comap, he, ← stuffle_one_assoc]
    exact Submodule.sub_mem _ ⟨_, A_mem _, rfl⟩ (mixed h2 x b)

lemma all_pairs (h1 : H1) (h2 : H2) (a b : StWord →₀ ℚ) :
    rho (stuffle a b) - shuffle (rho a) (rho b) ∈ Submodule.map rho conjSpace := by
  refine extend_finite h2 b (fun v hv => ?_) a
  rw [stuffle_comm, shuffle_comm]
  refine extend_finite h2 _ (fun w hw => ?_) b
  rw [stuffle_atom]
  have e (u : StWord) : rho (Finsupp.single u 1) = rhoWord u := by simp [rho]
  rw [e, e]
  exact h1 w v hw hv

lemma closed (h1 : H1) (h2 : H2) {a : StWord →₀ ℚ} (ha : a ∈ conjSpace)
    (b : StWord →₀ ℚ) : stuffle a b ∈ conjSpace := by
  apply from_image
  simpa using (Submodule.map rho conjSpace).add_mem
    (all_pairs h1 h2 a b) (image_closed h2 ha b)

lemma upper (h1 : H1) (h2 : H2) : edsKernel ≤ conjSpace := by
  unfold edsKernel
  rw [Submodule.span_le]
  rintro _ ⟨a, g, h, rfl⟩
  rw [stuffle_comm]
  rcases h with rfl | ⟨v, w, y, hy, rfl⟩
  · exact A_mem a
  · apply closed h1 h2 _ a
    apply from_image
    rw [map_sub, hy]
    exact all_pairs h1 h2 v w

-- The kernel of rho is in the defining ideal by using zero for both inputs.
lemma rho_kernel (x : StWord →₀ ℚ) (h : rho x = 0) : x ∈ edsKernel := by
  have hn : -x ∈ edsKernel := by
    apply Submodule.subset_span
    refine ⟨Finsupp.single [] 1, -x, Or.inr ⟨0, 0, x, ?_, ?_⟩, (stuffle_empty_left _).symm⟩
    · rw [h, map_zero, shuffle_zero_left]
    · rw [stuffle_zero_left, zero_sub]
  simpa using edsKernel.neg_mem hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma stuffle_stOne_mem_edsKernel (a : StWord →₀ ℚ) :
    stuffle stOne a ∈ edsKernel := by
  refine Submodule.subset_span ?_
  exact ⟨a, stOne, Or.inl rfl, stuffle_comm stOne a⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/proofs/arxiv-2610.37351.R1.H1.lean (via LTS Wiki)
lemma lower : conjSpace ≤ edsKernel := by
  unfold conjSpace
  refine sup_le ?_ ?_
  · rw [Submodule.span_le]
    rintro x ⟨a, rfl⟩
    exact stuffle_stOne_mem_edsKernel a
  · have hspan :
        Submodule.span ℚ {z | ∃ u : ShWord →₀ ℚ, IsShElem u ∧ z = shuffle shOne u} ≤
          Submodule.map rho edsKernel := by
      rw [Submodule.span_le]
      rintro z ⟨u, hu, rfl⟩
      obtain ⟨w, hw⟩ := rho_surj u hu
      obtain ⟨y, hy⟩ := rho_surj (shuffle shOne u) (isShElem_shuffle shOne_ok hu)
      have hy_rel : rho y = shuffle (rho stOne) (rho w) := by
        rw [hy, rho_stOne, hw]
      have hgen : stuffle stOne w - y ∈ edsKernel := by
        refine Submodule.subset_span ?_
        refine ⟨Finsupp.single [] 1, stuffle stOne w - y, ?_, ?_⟩
        · exact Or.inr ⟨stOne, w, y, hy_rel, rfl⟩
        · exact (stuffle_empty_left _).symm
      have hy_mem : y ∈ edsKernel := by
        have hsub := edsKernel.sub_mem (stuffle_stOne_mem_edsKernel w) hgen
        simpa [sub_sub_cancel] using hsub
      exact ⟨y, hy_mem, hy⟩
    intro x hx
    have hmap : rho x ∈ Submodule.map rho edsKernel := hspan hx
    obtain ⟨y,hy,e⟩ := hmap
    have hker := rho_kernel (x-y) (by rw [map_sub, e, sub_self])
    simpa using edsKernel.add_mem hker hy

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_37351.main := by
  intro h1 h2
  exact le_antisymm (upper h1 h2) lower

end OMA.R_arxiv_2610_37351_R2
