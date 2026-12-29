import OMAStatements.S_oeis_a246055

-- Credit: @bjquinn
-- The initial parameter is specified by an infinite continued fraction.
-- A block of four additions returns to the same configuration with a smaller gap.
-- The queue viewpoint was also described by @wzwzwz9394 in the problem notes.

namespace MeanMedianReturn
open OMA.S_oeis_a246055

-- A decreasing map on sequences need not have a fixed point. Its square does,
-- and we can interlace the two sequences because each term uses only its successor.
lemma tails_exist : ∃ t : ℕ → ℝ, ∀ j : ℕ,
    0 < t j ∧ t j < 1/4 ∧ (2 * (j : ℝ) + 9/2 + t (j+1)) * t j = 1 := by
  let I := Set.Icc (0 : ℝ) 1
  let g : (ℕ → I) → (ℕ → I) := fun z j =>
    ⟨1 / (2 * (j : ℝ) + 9/2 + (z (j+1)).val), by
      have hz := (z (j+1)).property.1
      have h : 1 < 2 * (j : ℝ) + 9/2 + (z (j+1)).val := by
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact ⟨by positivity, (div_le_iff₀ (by linarith : 0 < 2 * (j : ℝ) + 9/2 +
        (z (j+1)).val)).mpr (by linarith)⟩⟩
  have hg : Antitone g := by
    intro z w h j
    change 1 / (2 * (j : ℝ) + 9/2 + (w (j+1)).val) ≤
      1 / (2 * (j : ℝ) + 9/2 + (z (j+1)).val)
    have hz := (z (j+1)).property.1
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (le_refl _) (show (z (j+1)).val ≤ (w (j+1)).val from h (j+1)))
  let f : (ℕ → I) →o (ℕ → I) := ⟨fun z => g (g z), hg.comp hg⟩
  let z := f.lfp
  have hz : g (g z) = z := f.map_lfp
  let t : ℕ → ℝ := fun j => if j % 2 = 0 then (z j).val else (g z j).val
  have ht (j : ℕ) : 0 ≤ t j := by
    dsimp only [t]
    split
    · exact (z j).property.1
    · exact (g z j).property.1
  refine ⟨t, fun j => ?_⟩
  have he : t j = 1 / (2 * (j : ℝ) + 9/2 + t (j+1)) := by
    dsimp only [t]
    by_cases h : j % 2 = 0
    · rw [if_pos h, if_neg (show ¬ (j+1) % 2 = 0 by omega)]
      exact congrArg (fun w : ℕ → I => (w j).val) hz.symm
    · rw [if_neg h, if_pos (show (j+1) % 2 = 0 by omega)]
  have hd : 4 < 2 * (j : ℝ) + 9/2 + t (j+1) := by
    linarith [ht (j+1), Nat.cast_nonneg (α := ℝ) j]
  have hp : 0 < 2 * (j : ℝ) + 9/2 + t (j+1) := by linarith
  rw [he]
  exact ⟨by positivity, (div_lt_iff₀ hp).mpr (by linarith), by rw [mul_comm]; exact div_mul_cancel₀ _ hp.ne'⟩

-- Median partition lemmas adapted from @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d86f59107803e37fd8d957c08a8d37e7ea4b3dbb/reductions/oeis-a246055.R1.H2.R1.lean (via LTS Wiki)

lemma eq_of_perm_pairwise_le {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => le_antisymm h12 h21) h₁ h₂

lemma getD_middle_replicate (A B : List ℝ) (c : ℕ) (m : ℝ) (i : ℕ)
    (hi1 : A.length ≤ i) (hi2 : i < A.length + c) :
    (A ++ List.replicate c m ++ B).getD i 0 = m := by
  have h1 : i < (A ++ List.replicate c m).length := by
    simp only [List.length_append, List.length_replicate]; omega
  have h2 : i < (A ++ List.replicate c m ++ B).length := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
    List.getElem_append_left h1, List.getElem_append_right hi1, List.getElem_replicate]

lemma median_eq_of_bracket (l A B : List ℝ) (c : ℕ) (m : ℝ)
    (hperm : l.Perm (A ++ List.replicate c m ++ B))
    (hA_sort : A.Pairwise (· ≤ ·)) (hB_sort : B.Pairwise (· ≤ ·))
    (hA_le : ∀ u ∈ A, u ≤ m) (hB_ge : ∀ v ∈ B, m ≤ v)
    (hAB1 : A.length < B.length + c) (hAB2 : B.length < A.length + c) :
    median l = m := by
  have hsort : l.insertionSort (· ≤ ·) = A ++ List.replicate c m ++ B := by
    apply eq_of_perm_pairwise_le
    · exact (List.perm_insertionSort (· ≤ ·) l).trans hperm
    · exact List.pairwise_insertionSort (· ≤ ·) l
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hA_sort, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩, hB_sort, ?_⟩
      · intro u hu v hv
        rw [(List.mem_replicate.mp hv).2]
        exact hA_le u hu
      · intro u hu v hv
        simp only [List.mem_append, List.mem_replicate] at hu
        rcases hu with huA | ⟨_, rfl⟩
        · exact (hA_le u huA).trans (hB_ge v hv)
        · exact hB_ge v hv
  unfold median
  dsimp only
  rw [hsort]
  have hlen : l.length = A.length + c + B.length := by
    rw [hperm.length_eq, List.length_append, List.length_append, List.length_replicate]
  split_ifs with hodd
  · rw [getD_middle_replicate A B c m (l.length / 2) (by omega) (by omega)]
  · rw [getD_middle_replicate A B c m (l.length / 2 - 1) (by omega) (by omega),
      getD_middle_replicate A B c m (l.length / 2) (by omega) (by omega)]
    ring

lemma median_eq_of_odd_split (l L R : List ℝ) (m : ℝ)
    (hperm : l.Perm (L ++ [m] ++ R)) (hlen : L.length = R.length)
    (hL : ∀ u ∈ L, u ≤ m) (hR : ∀ v ∈ R, m ≤ v) :
    median l = m := by
  let A := L.insertionSort (· ≤ ·)
  let B := R.insertionSort (· ≤ ·)
  have hAL : A.Perm L := List.perm_insertionSort (· ≤ ·) L
  have hBR : B.Perm R := List.perm_insertionSort (· ≤ ·) R
  refine median_eq_of_bracket l A B 1 m ?_
    (List.pairwise_insertionSort (· ≤ ·) L)
    (List.pairwise_insertionSort (· ≤ ·) R)
    (fun u hu => hL u (hAL.subset hu))
    (fun v hv => hR v (hBR.subset hv))
    (by rw [hAL.length_eq, hBR.length_eq]; omega)
    (by rw [hAL.length_eq, hBR.length_eq]; omega)
  exact hperm.trans ((hAL.symm.append (List.Perm.refl [m])).append hBR.symm)

lemma median_eq_of_even_split (l L R : List ℝ) (m₁ m₂ : ℝ)
    (hperm : l.Perm (L ++ [m₁, m₂] ++ R)) (hlen : L.length = R.length)
    (hm : m₁ ≤ m₂) (hL : ∀ u ∈ L, u ≤ m₁) (hR : ∀ v ∈ R, m₂ ≤ v) :
    median l = (m₁ + m₂) / 2 := by
  let A := L.insertionSort (· ≤ ·)
  let B := R.insertionSort (· ≤ ·)
  have hAL : A.Perm L := List.perm_insertionSort (· ≤ ·) L
  have hBR : B.Perm R := List.perm_insertionSort (· ≤ ·) R
  have hperm' : l.Perm (A ++ [m₁, m₂] ++ B) :=
    hperm.trans ((hAL.symm.append (List.Perm.refl [m₁, m₂])).append hBR.symm)
  have hA_le : ∀ u ∈ A, u ≤ m₁ := fun u hu => hL u (hAL.subset hu)
  have hB_ge : ∀ v ∈ B, m₂ ≤ v := fun v hv => hR v (hBR.subset hv)
  have hsort : l.insertionSort (· ≤ ·) = A ++ [m₁, m₂] ++ B := by
    apply eq_of_perm_pairwise_le
    · exact (List.perm_insertionSort (· ≤ ·) l).trans hperm'
    · exact List.pairwise_insertionSort (· ≤ ·) l
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨List.pairwise_insertionSort (· ≤ ·) L, ?_, ?_⟩,
        List.pairwise_insertionSort (· ≤ ·) R, ?_⟩
      · simp [hm]
      · intro u hu v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hA_le u hu
        · exact (hA_le u hu).trans hm
      · intro u hu v hv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with huA | rfl | rfl
        · exact ((hA_le u huA).trans hm).trans (hB_ge v hv)
        · exact hm.trans (hB_ge v hv)
        · exact hB_ge v hv
  have hAB : A.length = B.length := by rw [hAL.length_eq, hBR.length_eq, hlen]
  have hlen_l : l.length = A.length + 2 + B.length := by
    rw [hperm'.length_eq, List.length_append, List.length_append]
    rfl
  have hnotodd : ¬ l.length % 2 = 1 := by omega
  have hi1 : l.length / 2 - 1 = A.length := by omega
  have hi2 : l.length / 2 = A.length + 1 := by omega
  have hget1 : (A ++ [m₁, m₂] ++ B).getD A.length 0 = m₁ := by
    have hlt1 : A.length < (A ++ [m₁, m₂]).length := by simp
    have hlt2 : A.length < (A ++ [m₁, m₂] ++ B).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_left hlt1, List.getElem_append_right le_rfl]
    simp
  have hget2 : (A ++ [m₁, m₂] ++ B).getD (A.length + 1) 0 = m₂ := by
    have hlt1 : A.length + 1 < (A ++ [m₁, m₂]).length := by simp
    have hlt2 : A.length + 1 < (A ++ [m₁, m₂] ++ B).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
    simp
  unfold median
  dsimp only
  rw [if_neg hnotodd, hsort, hi1, hi2, hget1, hget2]


-- End of the adapted partition lemmas.

lemma count (x : ℝ) (k : ℕ) : (terms x k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_append, List.length_singleton, ih]

lemma total (x : ℝ) (k : ℕ) :
    (terms x (k+1)).sum = ((k : ℝ) + 4) * median (terms x k) := by
  rw [terms, List.sum_append, List.sum_singleton, OMA.S_oeis_a246055.next, count]
  push_cast
  ring

lemma put (l L R : List ℝ) (v : ℝ) (h : l.Perm (L ++ R)) :
    (l ++ [v]).Perm (L ++ (v :: R)) :=
  ((List.perm_append_singleton v l).trans (h.cons v)).trans List.perm_middle.symm

-- From the even central pair p,q we generate A and A+(q-p).
-- After the first insertion q is the odd median.
lemma advance (x : ℝ) (k : ℕ) (L R : List ℝ) (p q a A : ℝ)
    (hp : (terms x k).Perm (L ++ [p,q] ++ R)) (hl : L.length = R.length)
    (hpq : p < q) (hL : ∀ v ∈ L, v ≤ p) (hR : ∀ v ∈ R, q ≤ v)
    (hs : (terms x k).sum = ((k : ℝ) + 3) * p)
    (ha : (k : ℝ) + 2 = 2*a) (hA : A = q + a*(q-p)) :
    median (terms x (k+1)) = q ∧
    (terms x (k+2)).Perm ((p :: L) ++ [q] ++ (A :: (A+(q-p)) :: R)) ∧
    (terms x (k+2)).sum = (((k+2 : ℕ) : ℝ) + 3) * q := by
  have hm := median_eq_of_even_split _ L R p q hp hl hpq.le hL hR
  have hfirst : OMA.S_oeis_a246055.next (terms x k) = A := by
    rw [OMA.S_oeis_a246055.next, count, hm, hs, hA]
    push_cast
    rw [show (k : ℝ) = 2*a - 2 by linarith]
    ring
  have hp' : (terms x k).Perm ((p :: L) ++ [q] ++ R) := by
    apply hp.trans
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.perm_middle (l₁ := L) (a := p) (l₂ := q :: R))
  have hpo : (terms x (k+1)).Perm ((p :: L) ++ [q] ++ (A :: R)) := by
    rw [terms, hfirst]
    exact put _ _ _ _ hp'
  have hqa : q ≤ A := by
    rw [hA]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (sub_nonneg.mpr hpq.le))
  have hmo : median (terms x (k+1)) = q := by
    apply median_eq_of_odd_split _ _ _ _ hpo
    · simp [hl]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hpq.le
      · exact (hL v hv).trans hpq.le
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hqa
      · exact hR v hv
  have hsecond : OMA.S_oeis_a246055.next (terms x (k+1)) = A + (q-p) := by
    rw [OMA.S_oeis_a246055.next, count, hmo, total, hm, hA]
    push_cast
    rw [show (k : ℝ) = 2*a - 2 by linarith]
    ring
  refine ⟨hmo, ?_, ?_⟩
  · rw [terms, hsecond]
    exact (put _ _ _ _ hpo).trans ((List.Perm.swap A (A+(q-p)) R).append_left _)
  · rw [total x (k+1), hmo]
    push_cast
    ring

-- At length 4j+4 the middle entries are p,q. Of the entries above q,
-- only C is near the first new term A. All members of D are far away.
def Frame (x : ℝ) (j : ℕ) (s : ℝ) : Prop :=
  ∃ (L D : List ℝ) (p q A C : ℝ),
    (terms x (4*j+1)).Perm (L ++ [p,q] ++ (C :: D)) ∧
    L.length = (C :: D).length ∧
    p < q ∧ (∀ v ∈ L, v ≤ p) ∧ (∀ v ∈ D, A + 3*(q-p) ≤ v) ∧
    (terms x (4*j+1)).sum = (((4*j+1 : ℕ) : ℝ) + 3) * p ∧
    A = q + (2*(j : ℝ) + 3/2)*(q-p) ∧ C = A + s*(q-p)

set_option maxHeartbeats 1200000 in
lemma returns (x : ℝ) (j : ℕ) (s t : ℝ)
    (hs : 0 < s) (hs' : s < 1/4) (ht : 0 < t)
    (he : (2*(j : ℝ) + 9/2 + t)*s = 1) (h : Frame x j s) :
    Frame x (j+1) t ∧ median (terms x (4*j+2)) < median (terms x (4*j+4)) := by
  obtain ⟨L,D,p,q,A,C,hp,hl,hpq,hL,hD,hsum,hA,hC⟩ := h
  let k := 4*j+1
  let a : ℝ := 2*(j : ℝ) + 3/2
  let d := q-p
  let B := A+d
  have hd : 0 < d := sub_pos.mpr hpq
  have ha : 3/2 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hA' : A = q + a*d := hA
  have hC' : C = A + s*d := hC
  have hbig : 3/2*d ≤ A-q := by
    rw [hA', add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right ha hd.le
  have hqa : q < A := by linarith
  have hac : A < C := by linarith [mul_pos hs hd]
  have hsmall : 4*(C-A) < d := by linarith [mul_lt_mul_of_pos_right hs' hd]
  have hcb : C < B := by dsimp [B]; linarith
  have hD' : ∀ v ∈ D, A + 3*d ≤ v := hD
  have hR : ∀ v ∈ C :: D, q ≤ v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hqa.trans hac).le
    · linarith [hD' v hv]
  have hka : (k : ℝ) + 2 = 2*a := by dsimp [k,a]; push_cast; ring
  obtain ⟨hm₁,hp₁,hs₁⟩ :=
    advance x k L (C :: D) p q a A hp hl hpq hL hR hsum hka hA'
  have hp₂ : (terms x (k+2)).Perm ((p :: L) ++ [q,A] ++ (C :: B :: D)) := by
    apply hp₁.trans
    have sw := ((List.Perm.swap C B D).cons A).append_left ((p :: L) ++ [q])
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using sw
  let E := A+(a+1)*(A-q)
  let F := E+(A-q)
  have hE : A+3*d ≤ E := by
    have hh := mul_le_mul_of_nonneg_right (show (5:ℝ)/2 ≤ a+1 by linarith)
      (sub_nonneg.mpr hqa.le)
    dsimp only [E]
    linarith
  have hL₂ : ∀ v ∈ p :: L, v ≤ q := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hpq.le
    · exact (hL v hv).trans hpq.le
  have hR₂ : ∀ v ∈ C :: B :: D, A ≤ v := by
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact hac.le
    · exact (hac.trans hcb).le
    · linarith [hD' v hv]
  obtain ⟨hm₂,hp₃,hs₃⟩ := advance x (k+2) (p :: L) (C :: B :: D) q A (a+1) E
    hp₂ (by simp [hl]) hqa hL₂ hR₂ hs₁ (by push_cast; linarith) rfl
  have hmed : median (terms x (4*j+2)) < median (terms x (4*j+4)) := by
    change median (terms x (k+1)) < median (terms x (k+2+1))
    rw [hm₁,hm₂]
    exact hqa
  -- The old second insertion B is the next distinguished upper element.
  let Z := C + (a+2)*(C-A)
  have hB : B = Z + t*(C-A) := by
    have he' : (a+3+t)*s = 1 := by dsimp only [a]; linarith
    calc
      B = A + ((a+3+t)*s)*d := by rw [he', one_mul]
      _ = Z + t*(C-A) := by dsimp only [Z]; rw [hC']; ring
  have hbound : Z + 3*(C-A) ≤ A + 3*d := by
    have hz : Z < B := by linarith [mul_pos ht (sub_pos.mpr hac)]
    dsimp only [B] at hz
    linarith
  refine ⟨?_,hmed⟩
  unfold Frame
  rw [show 4*(j+1)+1 = k+2+2 by dsimp only [k]; omega]
  refine ⟨q :: p :: L, E :: F :: D, A,C,Z,B,?_,?_,hac,?_,?_,hs₃,?_,hB⟩
  · apply hp₃.trans
    have sw := (List.perm_append_comm (l₁ := [E,F]) (l₂ := [C,B])).append_right D
    have sw' := sw.append_left ((q :: p :: L) ++ [A])
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using sw'
  · simp [hl]
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hqa.le
    · exact (hL₂ v hv).trans hqa.le
  · intro v hv
    apply hbound.trans
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact hE
    · dsimp only [F]; linarith
    · exact hD' v hv
  · dsimp only [Z,a]
    push_cast
    ring

-- The initial gap d is 1/(6+2s). The fourth entry is x+d, and
-- the original 1 plays the role of C in the first block.
lemma start (s : ℝ) (hs : 0 < s) : ∃ x : ℝ, Frame x 0 s := by
  let d : ℝ := 1/(6+2*s)
  let x := (1+d)/2
  let q := x+d
  have hd : 0 < d := by dsimp only [d]; positivity
  have he : (6+2*s)*d = 1 := by
    dsimp only [d]
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have hd' : d < 1 := by linarith [mul_pos hs hd]
  have hx : 0 ≤ x := by dsimp only [x]; linarith
  have hx' : x ≤ 1 := by dsimp only [x]; linarith
  have hm : median (terms x 0) = x :=
    median_eq_of_odd_split _ [0] [1] x (List.Perm.refl _) rfl
      (by simp [hx]) (by simp [hx'])
  have hnext : OMA.S_oeis_a246055.next (terms x 0) = q := by
    rw [OMA.S_oeis_a246055.next, hm, count]
    simp only [terms, List.sum_cons, List.sum_nil]
    dsimp only [q,x]
    ring
  refine ⟨x,[0],[],x,q,q+3/2*d,1,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · change (terms x (0+1)).Perm _
    rw [terms, hnext]
    exact ((List.Perm.swap q 1 []).cons x).cons 0
  · exact lt_add_of_pos_right _ hd
  · simp [hx]
  · simp
  · rw [total x 0, hm]
    norm_num
  · dsimp only [q]
    push_cast
    ring
  · dsimp only [q,x]
    linarith

end MeanMedianReturn

open MeanMedianReturn OMA.S_oeis_a246055

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246055.main) := by
  intro h
  obtain ⟨t,ht⟩ := tails_exist
  obtain ⟨x,hx⟩ := start (t 0) (ht 0).1
  have allFrames (j : ℕ) : Frame x j (t j) := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      exact (returns x j _ _ (ht j).1 (ht j).2.1 (ht (j+1)).1 (ht j).2.2 ih).1
  obtain ⟨N,hN⟩ := h x
  have hlt := (returns x N _ _ (ht N).1 (ht N).2.1 (ht (N+1)).1 (ht N).2.2
    (allFrames N)).2
  exact (ne_of_lt hlt) ((hN _ (by omega)).trans (hN _ (by omega)).symm)
