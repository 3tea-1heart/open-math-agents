import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1_H2_R1

/-
Step `KotzigConjecture.kotzig_conjecture.R1.H2.R1.H2.R1.H2.R1.H1`: hypothesis `H1` of reduction
`KotzigConjecture.kotzig_conjecture.R1.H2.R1.H2.R1.H2.R1`.

Credit: `@bdolan02`.
Reduction credit: `@walterreade` (`KotzigConjecture.kotzig_conjecture.R1.H2.R1.H2.R1.H2.R1`).

Every finite tree on at most 10 vertices with a vertex of degree at least 4 admits a graceful
labeling, hence a cyclic ρ-labeling / dart-difference-injective embedding into `Fin (2*n + 1)`
(Rosa 1967). We classify all 128 canonical rooted trees of size at most 10 with root degree at
least 4 and kernel-check an explicit graceful labeling for each.
-/

-- Credit: @bdolan02

namespace KotzigH1Proof

open SimpleGraph

/- ### Part 1: Canonical rooted trees, total order, and enumeration -/

private inductive RTree where
  | node (ch : List RTree)

mutual
  private def RTree.size : RTree → ℕ
    | .node ch => 1 + RTree.sizeList ch

  private def RTree.sizeList : List RTree → ℕ
    | [] => 0
    | t :: ts => t.size + RTree.sizeList ts
end

private theorem RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t with
  | node ch => simp [RTree.size]

private theorem RTree.sizeList_eq_sum : ∀ cs : List RTree, RTree.sizeList cs = (cs.map RTree.size).sum
  | [] => rfl
  | c :: cs => by simp [RTree.sizeList, RTree.sizeList_eq_sum cs]

private theorem RTree.mem_size_lt {c : RTree} {cs : List RTree} (h : c ∈ cs) :
    c.size < (RTree.node cs).size := by
  rw [RTree.size, RTree.sizeList_eq_sum]
  have hle : c.size ≤ (cs.map RTree.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  omega

private def natCmp (a b : ℕ) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

private theorem natCmp_swap (a b : ℕ) : natCmp b a = (natCmp a b).swap := by
  unfold natCmp
  split_ifs <;> first | rfl | omega

private theorem natCmp_eq_iff (a b : ℕ) : natCmp a b = .eq ↔ a = b := by
  unfold natCmp
  split_ifs <;> simp <;> omega

private theorem natCmp_lt_iff (a b : ℕ) : natCmp a b = .lt ↔ a < b := by
  unfold natCmp
  split_ifs <;> simp <;> try omega

private theorem natCmp_gt_iff (a b : ℕ) : natCmp a b = .gt ↔ b < a := by
  unfold natCmp
  split_ifs <;> simp <;> try omega

mutual
  private def RTree.cmp : RTree → RTree → Ordering
    | .node cs, .node ds =>
      match natCmp (RTree.size (.node cs)) (RTree.size (.node ds)) with
      | .eq => RTree.cmpList cs ds
      | o => o

  private def RTree.cmpList : List RTree → List RTree → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | a :: as, b :: bs =>
      match RTree.cmp a b with
      | .eq => RTree.cmpList as bs
      | o => o
end

private def RTree.lt (a b : RTree) : Bool := RTree.cmp a b == .lt
private def RTree.le (a b : RTree) : Bool := RTree.cmp a b != .gt

private theorem RTree.cmp_eq_iff_aux :
    ∀ n (a b : RTree), a.size ≤ n → (RTree.cmp a b = .eq ↔ a = b) := by
  intro n
  induction n with
  | zero =>
    intro a _ ha
    have := RTree.size_pos a
    omega
  | succ n ih =>
    intro a b ha
    cases a with
    | node cs =>
      cases b with
      | node ds =>
        simp only [RTree.cmp]
        have hlist : ∀ (xs ys : List RTree), (∀ x ∈ xs, x.size ≤ n) →
            (RTree.cmpList xs ys = .eq ↔ xs = ys) := by
          intro xs
          induction xs with
          | nil =>
            intro ys _
            cases ys <;> simp [RTree.cmpList]
          | cons x xs ihxs =>
            intro ys hxs
            cases ys with
            | nil => simp [RTree.cmpList]
            | cons y ys =>
              simp only [RTree.cmpList]
              have hx : x.size ≤ n := hxs x List.mem_cons_self
              have hxy := ih x y hx
              cases hcmp : RTree.cmp x y with
              | lt =>
                simp only [reduceCtorEq, false_iff]
                intro h
                injection h with h1 _
                have : RTree.cmp x y = .eq := hxy.mpr h1
                rw [hcmp] at this
                cases this
              | gt =>
                simp only [reduceCtorEq, false_iff]
                intro h
                injection h with h1 _
                have : RTree.cmp x y = .eq := hxy.mpr h1
                rw [hcmp] at this
                cases this
              | eq =>
                have h1 : x = y := hxy.mp hcmp
                subst h1
                rw [ihxs ys (fun z hz => hxs z (List.mem_cons_of_mem _ hz))]
                simp
        cases hnc : natCmp (RTree.node cs).size (RTree.node ds).size with
        | lt =>
          simp only [reduceCtorEq, false_iff]
          intro h
          rw [h, natCmp_lt_iff] at hnc
          omega
        | gt =>
          simp only [reduceCtorEq, false_iff]
          intro h
          rw [h, natCmp_gt_iff] at hnc
          omega
        | eq =>
          have hsub : ∀ c ∈ cs, c.size ≤ n := fun c hc => by
            have := RTree.mem_size_lt hc
            omega
          rw [hlist cs ds hsub]
          simp

private theorem RTree.cmp_eq_iff (a b : RTree) : RTree.cmp a b = .eq ↔ a = b :=
  RTree.cmp_eq_iff_aux a.size a b (Nat.le_refl _)

private theorem RTree.cmp_refl (a : RTree) : RTree.cmp a a = .eq :=
  (RTree.cmp_eq_iff a a).mpr rfl

private theorem RTree.cmp_swap_aux :
    ∀ n (a b : RTree), a.size ≤ n → RTree.cmp b a = (RTree.cmp a b).swap := by
  intro n
  induction n with
  | zero =>
    intro a _ ha
    have := RTree.size_pos a
    omega
  | succ n ih =>
    intro a b ha
    cases a with
    | node cs =>
      cases b with
      | node ds =>
        simp only [RTree.cmp]
        rw [natCmp_swap (RTree.node cs).size (RTree.node ds).size]
        cases hnc : natCmp (RTree.node cs).size (RTree.node ds).size with
        | lt => rfl
        | gt => rfl
        | eq =>
          simp only [Ordering.swap]
          have hlist : ∀ (xs ys : List RTree), (∀ x ∈ xs, x.size ≤ n) →
              RTree.cmpList ys xs = (RTree.cmpList xs ys).swap := by
            intro xs
            induction xs with
            | nil =>
              intro ys _
              cases ys <;> rfl
            | cons x xs ihxs =>
              intro ys hxs
              cases ys with
              | nil => rfl
              | cons y ys =>
                simp only [RTree.cmpList]
                rw [ih x y (hxs x List.mem_cons_self)]
                cases RTree.cmp x y with
                | lt => rfl
                | gt => rfl
                | eq => exact ihxs ys (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
          exact hlist cs ds (fun c hc => by have := RTree.mem_size_lt hc; omega)

private theorem RTree.cmp_swap (a b : RTree) : RTree.cmp b a = (RTree.cmp a b).swap :=
  RTree.cmp_swap_aux a.size a b (Nat.le_refl _)

private theorem RTree.size_le_of_cmp_ne_gt {a b : RTree} (h : RTree.cmp a b ≠ .gt) :
    a.size ≤ b.size := by
  cases a with
  | node cs =>
    cases b with
    | node ds =>
      simp only [RTree.cmp] at h
      cases hnc : natCmp (RTree.node cs).size (RTree.node ds).size with
      | lt => exact Nat.le_of_lt ((natCmp_lt_iff _ _).mp hnc)
      | eq => exact Nat.le_of_eq ((natCmp_eq_iff _ _).mp hnc)
      | gt => rw [hnc] at h; exact absurd rfl h

private theorem RTree.cmp_lt_trans_aux :
    ∀ n (a b c : RTree), a.size ≤ n →
      RTree.cmp a b = .lt → RTree.cmp b c = .lt → RTree.cmp a c = .lt := by
  intro n
  induction n with
  | zero =>
    intro a _ _ ha
    have := RTree.size_pos a
    omega
  | succ n ih =>
    intro a b c ha hab hbc
    cases a with
    | node cs =>
      cases b with
      | node ds =>
        cases c with
        | node es =>
          have h1 : (RTree.node cs).size ≤ (RTree.node ds).size :=
            RTree.size_le_of_cmp_ne_gt (by rw [hab]; decide)
          have h2 : (RTree.node ds).size ≤ (RTree.node es).size :=
            RTree.size_le_of_cmp_ne_gt (by rw [hbc]; decide)
          by_cases hlt : (RTree.node cs).size < (RTree.node es).size
          · simp only [RTree.cmp]
            rw [(natCmp_lt_iff _ _).mpr hlt]
          · have heq1 : (RTree.node cs).size = (RTree.node ds).size := by omega
            have heq2 : (RTree.node ds).size = (RTree.node es).size := by omega
            have heq3 : (RTree.node cs).size = (RTree.node es).size := by omega
            simp only [RTree.cmp] at hab hbc ⊢
            rw [(natCmp_eq_iff _ _).mpr heq1] at hab
            rw [(natCmp_eq_iff _ _).mpr heq2] at hbc
            rw [(natCmp_eq_iff _ _).mpr heq3]
            have hlist : ∀ (xs ys zs : List RTree), (∀ x ∈ xs, x.size ≤ n) →
                RTree.cmpList xs ys = .lt → RTree.cmpList ys zs = .lt →
                RTree.cmpList xs zs = .lt := by
              intro xs
              induction xs with
              | nil =>
                intro ys zs _ hxy hyz
                cases ys with
                | nil => simp [RTree.cmpList] at hxy
                | cons y ys =>
                  cases zs with
                  | nil => simp [RTree.cmpList] at hyz
                  | cons z zs => rfl
              | cons x xs ihxs =>
                intro ys zs hxs hxy hyz
                cases ys with
                | nil => simp [RTree.cmpList] at hxy
                | cons y ys =>
                  cases zs with
                  | nil => simp [RTree.cmpList] at hyz
                  | cons z zs =>
                    simp only [RTree.cmpList] at hxy hyz ⊢
                    have hx : x.size ≤ n := hxs x List.mem_cons_self
                    have hxs' : ∀ w ∈ xs, w.size ≤ n := fun w hw => hxs w (List.mem_cons_of_mem _ hw)
                    cases h1 : RTree.cmp x y with
                    | gt => rw [h1] at hxy; cases hxy
                    | eq =>
                      rw [h1] at hxy
                      have hxy_eq : x = y := (RTree.cmp_eq_iff x y).mp h1
                      subst hxy_eq
                      cases h2 : RTree.cmp x z with
                      | gt => rw [h2] at hyz; cases hyz
                      | lt => rfl
                      | eq =>
                        rw [h2] at hyz
                        exact ihxs ys zs hxs' hxy hyz
                    | lt =>
                      cases h2 : RTree.cmp y z with
                      | gt => rw [h2] at hyz; cases hyz
                      | eq =>
                        have hyz_eq : y = z := (RTree.cmp_eq_iff y z).mp h2
                        subst hyz_eq
                        rw [h1]
                      | lt =>
                        rw [ih x y z hx h1 h2]
            exact hlist cs ds es (fun w hw => by have := RTree.mem_size_lt hw; omega) hab hbc

private theorem RTree.cmp_lt_trans {a b c : RTree}
    (hab : RTree.cmp a b = .lt) (hbc : RTree.cmp b c = .lt) : RTree.cmp a c = .lt :=
  RTree.cmp_lt_trans_aux a.size a b c (Nat.le_refl _) hab hbc

private theorem RTree.lt_iff (a b : RTree) : RTree.lt a b = true ↔ RTree.cmp a b = .lt := by
  simp [RTree.lt]

private theorem RTree.le_iff (a b : RTree) : RTree.le a b = true ↔ RTree.cmp a b ≠ .gt := by
  simp [RTree.le]

private theorem RTree.le_refl (a : RTree) : RTree.le a a = true := by
  rw [RTree.le_iff, RTree.cmp_refl]; decide

private theorem RTree.le_of_lt {a b : RTree} (h : RTree.lt a b = true) : RTree.le a b = true := by
  rw [RTree.lt_iff] at h
  rw [RTree.le_iff, h]
  decide

private theorem RTree.lt_trans {a b c : RTree}
    (hab : RTree.lt a b = true) (hbc : RTree.lt b c = true) : RTree.lt a c = true := by
  rw [RTree.lt_iff] at hab hbc ⊢
  exact RTree.cmp_lt_trans hab hbc

private theorem RTree.lt_of_lt_of_le {a b c : RTree}
    (hab : RTree.lt a b = true) (hbc : RTree.le b c = true) : RTree.lt a c = true := by
  rw [RTree.lt_iff] at hab ⊢
  rw [RTree.le_iff] at hbc
  cases h : RTree.cmp b c with
  | gt => exact absurd h hbc
  | eq =>
    have := (RTree.cmp_eq_iff b c).mp h
    subst this
    exact hab
  | lt => exact RTree.cmp_lt_trans hab h

private theorem RTree.le_trans {a b c : RTree}
    (hab : RTree.le a b = true) (hbc : RTree.le b c = true) : RTree.le a c = true := by
  rw [RTree.le_iff] at hab hbc ⊢
  cases h1 : RTree.cmp a b with
  | gt => exact absurd h1 hab
  | eq =>
    have := (RTree.cmp_eq_iff a b).mp h1
    subst this
    exact hbc
  | lt =>
    cases h2 : RTree.cmp b c with
    | gt => exact absurd h2 hbc
    | eq =>
      have := (RTree.cmp_eq_iff b c).mp h2
      subst this
      rw [h1]; decide
    | lt =>
      rw [RTree.cmp_lt_trans h1 h2]; decide

private theorem RTree.le_of_not_le {a b : RTree} (h : RTree.le a b = false) :
    RTree.le b a = true := by
  have hgt : RTree.cmp a b = .gt := by
    simp [RTree.le] at h
    exact h
  rw [RTree.le_iff, RTree.cmp_swap a b, hgt]
  decide

private theorem RTree.ne_of_lt {a b : RTree} (h : RTree.lt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rw [RTree.lt_iff, RTree.cmp_refl] at h
  cases h

private theorem RTree.size_le_of_le {a b : RTree} (h : RTree.le a b = true) : a.size ≤ b.size :=
  RTree.size_le_of_cmp_ne_gt ((RTree.le_iff a b).mp h)

/- ### Part 2: Canonical rooted trees and completeness of `allDeg4Trees` -/

private inductive IsCanon : RTree → Prop where
  | node {cs : List RTree} :
      cs.Pairwise (fun a b => RTree.le a b = true) →
      (∀ c ∈ cs, IsCanon c) →
      IsCanon (.node cs)

private def sortedListsOfSumAux : ℕ → List RTree → ℕ → ℕ → List (List RTree)
  | _, _, 0, 0 => [[]]
  | _, _, 0, _ + 1 => []
  | _, [], _ + 1, _ => []
  | 0, _ :: _, _ + 1, _ => []
  | fuel + 1, x :: xs, k + 1, minLen =>
    let k' := k + 1
    let m2 := minLen - 1
    if x.size + m2 > k' then []
    else
      let take := (sortedListsOfSumAux fuel (x :: xs) (k' - x.size) m2).map (x :: ·)
      let skip := sortedListsOfSumAux fuel xs k' minLen
      take ++ skip

private def sortedListsOfSum (xs : List RTree) (k minLen : ℕ) : List (List RTree) :=
  sortedListsOfSumAux (k + xs.length) xs k minLen

private theorem list_len_le_sum_size (cs : List RTree) : cs.length ≤ (cs.map RTree.size).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := RTree.size_pos c
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem mem_sortedListsOfSumAux :
    ∀ (fuel : ℕ) (xs : List RTree) (k minLen : ℕ) (ch : List RTree),
      k + xs.length ≤ fuel →
      xs.Pairwise (fun a b => RTree.lt a b = true) →
      ch.Pairwise (fun a b => RTree.le a b = true) →
      (∀ c ∈ ch, c ∈ xs) →
      minLen ≤ ch.length →
      (ch.map RTree.size).sum = k →
      ch ∈ sortedListsOfSumAux fuel xs k minLen := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs k minLen ch hfuel _ _ _ hmin hsum
    have hk : k = 0 := by omega
    subst hk
    have hlen : ch.length = 0 := by
      have := list_len_le_sum_size ch
      omega
    have hch : ch = [] := List.eq_nil_of_length_eq_zero hlen
    subst hch
    have hm : minLen = 0 := by simpa using hmin
    subst hm
    simp [sortedListsOfSumAux]
  | succ fuel ih =>
    intro xs k minLen ch hfuel hxs hch hmem hmin hsum
    cases k with
    | zero =>
      have hlen : ch.length = 0 := by
        have := list_len_le_sum_size ch
        omega
      have hch' : ch = [] := List.eq_nil_of_length_eq_zero hlen
      subst hch'
      have hm : minLen = 0 := by simpa using hmin
      subst hm
      simp [sortedListsOfSumAux]
    | succ k =>
      cases ch with
      | nil => simp at hsum
      | cons c cs =>
        cases xs with
        | nil =>
          have := hmem c List.mem_cons_self
          simp at this
        | cons x xs' =>
          simp only [sortedListsOfSumAux]
          have hxc_le : RTree.le x c = true := by
            rcases List.mem_cons.mp (hmem c List.mem_cons_self) with rfl | hmem'
            · exact RTree.le_refl c
            · exact RTree.le_of_lt ((List.pairwise_cons.mp hxs).1 c hmem')
          have hx_sz : x.size ≤ c.size := RTree.size_le_of_le hxc_le
          have hcs_len : cs.length ≤ (cs.map RTree.size).sum := list_len_le_sum_size cs
          have hsum' : c.size + (cs.map RTree.size).sum = k + 1 := by
            simpa [List.map_cons, List.sum_cons] using hsum
          have hmin' : minLen - 1 ≤ cs.length := by
            simp only [List.length_cons] at hmin
            omega
          have hnocut : ¬ (x.size + (minLen - 1) > k + 1) := by omega
          rw [if_neg hnocut]
          rw [List.mem_append]
          by_cases hcx : c = x
          · left
            subst hcx
            rw [List.mem_map]
            refine ⟨cs, ?_, rfl⟩
            have hxpos := RTree.size_pos c
            have hfuel' : (k + 1 - c.size) + (c :: xs').length ≤ fuel := by
              simp only [List.length_cons] at hfuel ⊢
              omega
            exact ih (c :: xs') (k + 1 - c.size) (minLen - 1) cs hfuel' hxs
              (List.pairwise_cons.mp hch).2
              (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
              hmin' (by omega)
          · right
            have hc_in : c ∈ xs' := by
              rcases List.mem_cons.mp (hmem c List.mem_cons_self) with rfl | hmem'
              · exact absurd rfl hcx
              · exact hmem'
            have hxc_lt : RTree.lt x c = true := (List.pairwise_cons.mp hxs).1 c hc_in
            have hmem_xs' : ∀ y ∈ c :: cs, y ∈ xs' := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hc_in
              · have hcy : RTree.le c y = true := (List.pairwise_cons.mp hch).1 y hy'
                have hxy : RTree.lt x y = true := RTree.lt_of_lt_of_le hxc_lt hcy
                rcases List.mem_cons.mp (hmem y (List.mem_cons_of_mem _ hy')) with rfl | hy_in
                · exact absurd rfl (RTree.ne_of_lt hxy)
                · exact hy_in
            have hfuel' : (k + 1) + xs'.length ≤ fuel := by
              simp only [List.length_cons] at hfuel
              omega
            exact ih xs' (k + 1) minLen (c :: cs) hfuel'
              (List.pairwise_cons.mp hxs).2 hch hmem_xs' hmin hsum

private theorem mem_sortedListsOfSum {xs ch : List RTree} {k minLen : ℕ}
    (hxs : xs.Pairwise (fun a b => RTree.lt a b = true))
    (hch : ch.Pairwise (fun a b => RTree.le a b = true))
    (hmem : ∀ c ∈ ch, c ∈ xs)
    (hmin : minLen ≤ ch.length)
    (hsum : (ch.map RTree.size).sum = k) :
    ch ∈ sortedListsOfSum xs k minLen :=
  mem_sortedListsOfSumAux (k + xs.length) xs k minLen ch (Nat.le_refl _) hxs hch hmem hmin hsum

private abbrev L : RTree := .node []
private abbrev N (cs : List RTree) : RTree := .node cs

private def branchesLe6 : List RTree := [
  L,
  N [L],
  N [L, L],
  N [N [L]],
  N [L, L, L],
  N [L, N [L]],
  N [N [L, L]],
  N [N [N [L]]],
  N [L, L, L, L],
  N [L, L, N [L]],
  N [L, N [L, L]],
  N [L, N [N [L]]],
  N [N [L], N [L]],
  N [N [L, L, L]],
  N [N [L, N [L]]],
  N [N [N [L, L]]],
  N [N [N [N [L]]]],
  N [L, L, L, L, L],
  N [L, L, L, N [L]],
  N [L, L, N [L, L]],
  N [L, L, N [N [L]]],
  N [L, N [L], N [L]],
  N [L, N [L, L, L]],
  N [L, N [L, N [L]]],
  N [L, N [N [L, L]]],
  N [L, N [N [N [L]]]],
  N [N [L], N [L, L]],
  N [N [L], N [N [L]]],
  N [N [L, L, L, L]],
  N [N [L, L, N [L]]],
  N [N [L, N [L, L]]],
  N [N [L, N [N [L]]]],
  N [N [N [L], N [L]]],
  N [N [N [L, L, L]]],
  N [N [N [L, N [L]]]],
  N [N [N [N [L, L]]]],
  N [N [N [N [N [L]]]]]
]

private def isStrictlySorted : List RTree → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => RTree.lt a b && isStrictlySorted (b :: rest)

private theorem pairwise_of_isStrictlySorted :
    ∀ xs : List RTree, isStrictlySorted xs = true → xs.Pairwise (fun a b => RTree.lt a b = true)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySorted, Bool.and_eq_true] at h
    have hrest := pairwise_of_isStrictlySorted (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, hrest⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h.1
    · exact RTree.lt_trans h.1 ((List.pairwise_cons.mp hrest).1 c hc')

private def containsRTree (xs : List RTree) (t : RTree) : Bool :=
  xs.any (fun x => RTree.cmp x t == .eq)

private theorem mem_of_containsRTree {xs : List RTree} {t : RTree}
    (h : containsRTree xs t = true) : t ∈ xs := by
  simp only [containsRTree, List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨x, hx, hcmp⟩
  have hxt : x = t := (RTree.cmp_eq_iff x t).mp hcmp
  subst hxt
  exact hx

private def generatedLe6 : List RTree :=
  [0, 1, 2, 3, 4, 5].flatMap (fun k => (sortedListsOfSum branchesLe6 k 0).map RTree.node)

private theorem branchesLe6_ok :
    (isStrictlySorted branchesLe6 && generatedLe6.all (containsRTree branchesLe6)) = true := by
  decide +kernel

private theorem branchesLe6_pairwise :
    branchesLe6.Pairwise (fun a b => RTree.lt a b = true) :=
  pairwise_of_isStrictlySorted branchesLe6 (Bool.and_eq_true _ _ |>.mp branchesLe6_ok).1

private theorem generatedLe6_subset {t : RTree} (ht : t ∈ generatedLe6) : t ∈ branchesLe6 := by
  have hall := (Bool.and_eq_true _ _ |>.mp branchesLe6_ok).2
  exact mem_of_containsRTree (List.all_eq_true.mp hall t ht)

private theorem canon_mem_branchesLe6_aux :
    ∀ n (t : RTree), t.size ≤ n → t.size ≤ 6 → IsCanon t → t ∈ branchesLe6 := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have := RTree.size_pos t
    omega
  | succ n ih =>
    intro t ht hle hcan
    cases hcan with
    | @node cs hpw hsub =>
      have hmem : ∀ c ∈ cs, c ∈ branchesLe6 := by
        intro c hc
        have hlt := RTree.mem_size_lt hc
        exact ih c (by omega) (by omega) (hsub c hc)
      have hsum : (cs.map RTree.size).sum = (RTree.node cs).size - 1 := by
        rw [← RTree.sizeList_eq_sum]
        simp [RTree.size]
      have hk_mem : (RTree.node cs).size - 1 ∈ ([0, 1, 2, 3, 4, 5] : List ℕ) := by
        have hpos := RTree.size_pos (RTree.node cs)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hcs_mem : cs ∈ sortedListsOfSum branchesLe6 ((RTree.node cs).size - 1) 0 :=
        mem_sortedListsOfSum branchesLe6_pairwise hpw hmem (Nat.zero_le _) hsum
      apply generatedLe6_subset
      simp only [generatedLe6, List.mem_flatMap, List.mem_map]
      exact ⟨(RTree.node cs).size - 1, hk_mem, cs, hcs_mem, rfl⟩

private theorem canon_mem_branchesLe6 {t : RTree} (hle : t.size ≤ 6) (hcan : IsCanon t) :
    t ∈ branchesLe6 :=
  canon_mem_branchesLe6_aux t.size t (Nat.le_refl _) hle hcan

private def allDeg4Trees : List RTree :=
  [4, 5, 6, 7, 8, 9].flatMap (fun k => (sortedListsOfSum branchesLe6 k 4).map RTree.node)

private theorem canon_mem_allDeg4Trees {cs : List RTree}
    (hcan : IsCanon (.node cs)) (hle : (RTree.node cs).size ≤ 10) (hdeg : 4 ≤ cs.length) :
    RTree.node cs ∈ allDeg4Trees := by
  cases hcan with
  | node hpw hsub =>
    have hsum : (cs.map RTree.size).sum = (RTree.node cs).size - 1 := by
      rw [← RTree.sizeList_eq_sum]
      simp [RTree.size]
    have hmem : ∀ c ∈ cs, c ∈ branchesLe6 := by
      intro c hc
      have hle6 : c.size ≤ 6 := by
        -- c.size + (cs.length - 1) ≤ sum of sizes ≤ 9
        have hpart : ∀ (xs : List RTree), c ∈ xs → c.size + (xs.length - 1) ≤ (xs.map RTree.size).sum := by
          intro xs
          induction xs with
          | nil => intro h; simp at h
          | cons y ys ihy =>
            intro h
            rcases List.mem_cons.mp h with rfl | hy
            · have := list_len_le_sum_size ys
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              omega
            · have := ihy hy
              have hypos := RTree.size_pos y
              have hne : 1 ≤ ys.length := List.length_pos_of_mem hy
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              omega
        have := hpart cs hc
        omega
      exact canon_mem_branchesLe6 hle6 (hsub c hc)
    have hcs_sum_ge : 4 ≤ (cs.map RTree.size).sum := by
      have := list_len_le_sum_size cs
      omega
    have hk_mem : (RTree.node cs).size - 1 ∈ ([4, 5, 6, 7, 8, 9] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hcs_mem : cs ∈ sortedListsOfSum branchesLe6 ((RTree.node cs).size - 1) 4 :=
      mem_sortedListsOfSum branchesLe6_pairwise hpw hmem hdeg hsum
    simp only [allDeg4Trees, List.mem_flatMap, List.mem_map]
    exact ⟨(RTree.node cs).size - 1, hk_mem, cs, hcs_mem, rfl⟩

/- ### Part 3: Edge indexing, graceful checker, and 128-tree certificate table -/

mutual
  private def RTree.edgeIdxAux : RTree → ℕ → List (ℕ × ℕ)
    | .node ch, idx => RTree.edgeIdxList ch idx (idx + 1)

  private def RTree.edgeIdxList : List RTree → ℕ → ℕ → List (ℕ × ℕ)
    | [], _, _ => []
    | c :: cs, p, next =>
      (p, next) :: (c.edgeIdxAux next ++ RTree.edgeIdxList cs p (next + c.size))
end

private def RTree.edgeIdx (t : RTree) : List (ℕ × ℕ) :=
  t.edgeIdxAux 0

private def allDistinctNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && allDistinctNat xs

private theorem nodup_of_allDistinctNat : ∀ xs : List ℕ, allDistinctNat xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [allDistinctNat, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodup_of_allDistinctNat xs h.2⟩

private def natDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

private theorem natDiff_eq (a b : ℕ) : natDiff a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  unfold natDiff
  split_ifs <;> omega

private def checkGraceful (t : RTree) (lab : List ℕ) : Bool :=
  let sz := t.size
  (lab.length == sz) &&
  lab.all (· < sz) &&
  allDistinctNat lab &&
  allDistinctNat (t.edgeIdx.map fun p => natDiff (lab.getD p.1 0) (lab.getD p.2 0))

private def certLabels : List (List ℕ) := [
  [0, 4, 3, 2, 1],
  [0, 5, 4, 3, 2, 1],
  [0, 5, 4, 3, 2, 1],
  [0, 6, 5, 4, 3, 2, 1],
  [0, 6, 5, 4, 3, 2, 1],
  [0, 6, 5, 4, 3, 2, 1],
  [0, 6, 5, 4, 3, 1, 2],
  [0, 6, 5, 4, 1, 2, 3],
  [0, 7, 6, 5, 4, 3, 2, 1],
  [0, 7, 6, 5, 4, 3, 2, 1],
  [0, 7, 6, 5, 4, 3, 2, 1],
  [0, 7, 6, 5, 4, 3, 1, 2],
  [0, 7, 6, 5, 4, 1, 2, 3],
  [0, 7, 6, 5, 4, 3, 2, 1],
  [0, 7, 6, 5, 4, 1, 2, 3],
  [0, 7, 6, 5, 4, 1, 3, 2],
  [0, 7, 6, 5, 4, 1, 3, 2],
  [0, 7, 5, 6, 2, 3, 4, 1],
  [0, 7, 6, 5, 3, 4, 1, 2],
  [0, 7, 6, 4, 5, 1, 3, 2],
  [0, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 8, 7, 6, 5, 4, 3, 1, 2],
  [0, 8, 7, 6, 5, 4, 1, 2, 3],
  [0, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 8, 7, 6, 5, 4, 1, 2, 3],
  [0, 8, 7, 6, 5, 4, 1, 3, 2],
  [0, 8, 7, 6, 5, 4, 1, 3, 2],
  [0, 8, 7, 5, 6, 2, 3, 4, 1],
  [0, 8, 7, 6, 5, 3, 4, 1, 2],
  [0, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 8, 7, 6, 5, 4, 2, 1, 3],
  [0, 8, 7, 6, 5, 3, 1, 4, 2],
  [0, 8, 7, 6, 5, 2, 1, 3, 4],
  [0, 8, 7, 6, 5, 3, 2, 1, 4],
  [0, 8, 7, 6, 5, 1, 4, 3, 2],
  [0, 8, 7, 6, 5, 1, 4, 3, 2],
  [0, 8, 7, 6, 5, 1, 4, 3, 2],
  [0, 8, 7, 6, 5, 1, 4, 2, 3],
  [0, 8, 7, 6, 4, 5, 1, 3, 2],
  [0, 8, 7, 4, 2, 6, 5, 3, 1],
  [0, 8, 7, 6, 4, 5, 1, 2, 3],
  [0, 8, 7, 6, 1, 4, 5, 3, 2],
  [0, 8, 7, 6, 3, 5, 1, 2, 4],
  [0, 8, 7, 6, 3, 1, 4, 5, 2],
  [0, 8, 7, 6, 4, 3, 5, 1, 2],
  [0, 8, 7, 6, 1, 5, 3, 4, 2],
  [0, 8, 7, 5, 3, 4, 6, 2, 1],
  [0, 8, 7, 4, 5, 3, 6, 2, 1],
  [0, 8, 6, 7, 1, 5, 2, 4, 3],
  [0, 9, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 9, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 9, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 9, 8, 7, 6, 5, 4, 3, 1, 2],
  [0, 9, 8, 7, 6, 5, 4, 1, 2, 3],
  [0, 9, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 9, 8, 7, 6, 5, 4, 1, 2, 3],
  [0, 9, 8, 7, 6, 5, 4, 1, 3, 2],
  [0, 9, 8, 7, 6, 5, 4, 1, 3, 2],
  [0, 9, 8, 7, 5, 6, 2, 3, 4, 1],
  [0, 9, 8, 7, 6, 5, 3, 4, 1, 2],
  [0, 9, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 9, 8, 7, 6, 5, 4, 2, 1, 3],
  [0, 9, 8, 7, 6, 5, 3, 1, 4, 2],
  [0, 9, 8, 7, 6, 5, 2, 1, 3, 4],
  [0, 9, 8, 7, 6, 5, 3, 2, 1, 4],
  [0, 9, 8, 7, 6, 5, 1, 4, 3, 2],
  [0, 9, 8, 7, 6, 5, 1, 4, 3, 2],
  [0, 9, 8, 7, 6, 5, 1, 4, 3, 2],
  [0, 9, 8, 7, 6, 5, 1, 4, 2, 3],
  [0, 9, 8, 7, 6, 4, 5, 1, 3, 2],
  [0, 9, 8, 7, 4, 2, 6, 5, 3, 1],
  [0, 9, 8, 7, 6, 4, 5, 1, 2, 3],
  [0, 9, 8, 7, 6, 1, 4, 5, 3, 2],
  [0, 9, 8, 7, 6, 3, 5, 1, 2, 4],
  [0, 9, 8, 7, 6, 3, 1, 4, 5, 2],
  [0, 9, 8, 7, 6, 4, 3, 5, 1, 2],
  [0, 9, 8, 7, 6, 1, 5, 3, 4, 2],
  [0, 9, 8, 7, 6, 5, 4, 3, 2, 1],
  [0, 9, 8, 7, 6, 5, 3, 1, 2, 4],
  [0, 9, 8, 7, 6, 5, 2, 1, 4, 3],
  [0, 9, 8, 7, 6, 3, 1, 2, 4, 5],
  [0, 9, 8, 7, 6, 4, 3, 2, 1, 5],
  [0, 9, 8, 7, 6, 1, 2, 5, 4, 3],
  [0, 9, 8, 7, 6, 3, 1, 5, 2, 4],
  [0, 9, 8, 7, 6, 1, 2, 5, 4, 3],
  [0, 9, 8, 7, 6, 4, 1, 5, 2, 3],
  [0, 9, 8, 6, 7, 2, 5, 3, 4, 1],
  [0, 9, 8, 7, 6, 4, 3, 1, 5, 2],
  [0, 9, 8, 7, 6, 1, 5, 4, 3, 2],
  [0, 9, 8, 7, 6, 1, 5, 4, 3, 2],
  [0, 9, 8, 7, 6, 1, 5, 4, 3, 2],
  [0, 9, 8, 7, 6, 1, 5, 4, 2, 3],
  [0, 9, 8, 7, 6, 1, 5, 2, 3, 4],
  [0, 9, 8, 7, 6, 1, 5, 4, 3, 2],
  [0, 9, 8, 7, 6, 1, 5, 2, 3, 4],
  [0, 9, 8, 7, 6, 1, 5, 2, 4, 3],
  [0, 9, 8, 7, 6, 1, 5, 2, 4, 3],
  [0, 9, 8, 7, 5, 3, 4, 6, 2, 1],
  [0, 9, 8, 7, 4, 5, 3, 6, 2, 1],
  [0, 9, 7, 8, 2, 1, 6, 5, 4, 3],
  [0, 9, 8, 7, 5, 6, 2, 1, 3, 4],
  [0, 9, 8, 6, 4, 7, 3, 2, 5, 1],
  [0, 9, 8, 7, 5, 6, 2, 1, 4, 3],
  [0, 9, 8, 7, 5, 6, 2, 3, 1, 4],
  [0, 9, 8, 7, 4, 6, 1, 5, 3, 2],
  [0, 9, 8, 7, 4, 6, 1, 5, 3, 2],
  [0, 9, 8, 7, 3, 6, 1, 4, 5, 2],
  [0, 9, 8, 7, 4, 6, 1, 5, 3, 2],
  [0, 9, 7, 8, 3, 2, 4, 6, 5, 1],
  [0, 9, 8, 7, 5, 4, 6, 1, 2, 3],
  [0, 9, 8, 7, 5, 3, 6, 1, 4, 2],
  [0, 9, 8, 7, 4, 2, 6, 5, 1, 3],
  [0, 9, 8, 7, 5, 4, 6, 3, 2, 1],
  [0, 9, 8, 7, 4, 5, 6, 2, 1, 3],
  [0, 9, 8, 7, 3, 5, 6, 1, 4, 2],
  [0, 9, 8, 7, 2, 3, 6, 4, 1, 5],
  [0, 9, 8, 6, 7, 1, 5, 2, 4, 3],
  [0, 9, 8, 4, 7, 1, 5, 6, 3, 2],
  [0, 9, 8, 6, 5, 2, 7, 1, 3, 4],
  [0, 9, 8, 4, 7, 1, 5, 3, 6, 2],
  [0, 9, 8, 5, 7, 3, 6, 1, 2, 4],
  [0, 9, 8, 6, 7, 3, 1, 5, 4, 2],
  [0, 9, 8, 5, 6, 4, 1, 7, 3, 2],
  [0, 9, 8, 5, 7, 1, 6, 4, 2, 3],
  [0, 9, 7, 8, 1, 5, 4, 6, 3, 2],
  [0, 9, 6, 8, 4, 7, 1, 5, 3, 2]
]

private theorem certs_ok :
    (allDeg4Trees.length == certLabels.length &&
     (allDeg4Trees.zip certLabels).all (fun p => checkGraceful p.1 p.2)) = true := by
  decide +kernel

private theorem exists_graceful_of_zip :
    ∀ (xs : List RTree) (ys : List (List ℕ)),
      xs.length = ys.length →
      (xs.zip ys).all (fun p => checkGraceful p.1 p.2) = true →
      ∀ t ∈ xs, ∃ lab, checkGraceful t lab = true
  | [], [], _, _, _, h => by cases h
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hall, t, ht => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨y, hall.1⟩
    · exact exists_graceful_of_zip xs ys (by simpa using hlen) hall.2 t ht'

private theorem exists_graceful_of_mem {t : RTree} (ht : t ∈ allDeg4Trees) :
    ∃ lab, checkGraceful t lab = true :=
  exists_graceful_of_zip allDeg4Trees certLabels
    (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp certs_ok).1)
    (Bool.and_eq_true _ _ |>.mp certs_ok).2 t ht

/- ### Part 4: Vertex-labeled rooted trees (`LTree V`) and DFS preorder alignment -/

private inductive LTree (V : Type) where
  | node (root : V) (ch : List (LTree V))

private def LTree.root {V : Type} : LTree V → V
  | .node r _ => r

mutual
  private def LTree.shape {V : Type} : LTree V → RTree
    | .node _ ch => .node (LTree.shapeList ch)

  private def LTree.shapeList {V : Type} : List (LTree V) → List RTree
    | [] => []
    | c :: cs => c.shape :: LTree.shapeList cs
end

private theorem LTree.shapeList_eq_map {V : Type} :
    ∀ cs : List (LTree V), LTree.shapeList cs = cs.map LTree.shape
  | [] => rfl
  | c :: cs => by simp [LTree.shapeList, LTree.shapeList_eq_map cs]

mutual
  private def LTree.verts {V : Type} : LTree V → List V
    | .node r ch => r :: LTree.vertsList ch

  private def LTree.vertsList {V : Type} : List (LTree V) → List V
    | [] => []
    | c :: cs => c.verts ++ LTree.vertsList cs
end

mutual
  private def LTree.edges {V : Type} : LTree V → List (V × V)
    | .node r ch => LTree.edgesList r ch

  private def LTree.edgesList {V : Type} (r : V) : List (LTree V) → List (V × V)
    | [] => []
    | c :: cs => (r, c.root) :: (c.edges ++ LTree.edgesList r cs)
end

private theorem LTree.verts_length_aux {V : Type} :
    (∀ lt : LTree V, lt.verts.length = lt.shape.size) ∧
    (∀ cs : List (LTree V), (LTree.vertsList cs).length = RTree.sizeList (LTree.shapeList cs)) := by
  have h : ∀ lt : LTree V, lt.verts.length = lt.shape.size := by
    intro lt
    exact LTree.rec (motive_1 := fun t => t.verts.length = t.shape.size)
      (motive_2 := fun cs => (LTree.vertsList cs).length = RTree.sizeList (LTree.shapeList cs))
      (fun r ch ih => by simp [LTree.verts, LTree.shape, RTree.size, ih]; omega)
      (by simp [LTree.vertsList, LTree.shapeList, RTree.sizeList])
      (fun c cs ihc ihcs => by
        simp [LTree.vertsList, LTree.shapeList, RTree.sizeList, ihc, ihcs])
      lt
  refine ⟨h, fun cs => ?_⟩
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [LTree.vertsList, LTree.shapeList, RTree.sizeList, h c, ih]

private theorem LTree.verts_length {V : Type} (lt : LTree V) : lt.verts.length = lt.shape.size :=
  LTree.verts_length_aux.1 lt

private theorem LTree.head_verts {V : Type} (lt : LTree V) : lt.verts[0]? = some lt.root := by
  cases lt; rfl

private theorem list_getElem?_append_middle {α : Type} (pre mid suf : List α) {k : ℕ}
    (hk : k < mid.length) :
    (pre ++ mid ++ suf)[pre.length + k]? = mid[k]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  have hsub : pre.length + k - pre.length = k := by omega
  rw [hsub, List.getElem?_append_left hk]

private theorem LTree.edgeIdx_map_verts_aux {V : Type} (lt : LTree V) :
    ∀ (vs pre suf : List V), vs = pre ++ lt.verts ++ suf →
      (lt.shape.edgeIdxAux pre.length).map (fun q => (vs[q.1]?, vs[q.2]?)) =
        lt.edges.map (fun e => (some e.1, some e.2)) := by
  exact LTree.rec
    (motive_1 := fun t => ∀ (vs pre suf : List V), vs = pre ++ t.verts ++ suf →
      (t.shape.edgeIdxAux pre.length).map (fun q => (vs[q.1]?, vs[q.2]?)) =
        t.edges.map (fun e => (some e.1, some e.2)))
    (motive_2 := fun cs => ∀ (r : V) (vs pre₁ pre₂ suf : List V),
      vs = pre₁ ++ [r] ++ pre₂ ++ LTree.vertsList cs ++ suf →
      (RTree.edgeIdxList (LTree.shapeList cs) pre₁.length (pre₁.length + 1 + pre₂.length)).map
        (fun q => (vs[q.1]?, vs[q.2]?)) =
        (LTree.edgesList r cs).map (fun e => (some e.1, some e.2)))
    (fun r ch ih vs pre suf hvs => by
      simp only [LTree.shape, RTree.edgeIdxAux, LTree.edges]
      have hvs' : vs = pre ++ [r] ++ [] ++ LTree.vertsList ch ++ suf := by
        simpa [LTree.verts, List.append_assoc] using hvs
      simpa using ih r vs pre [] suf hvs')
    (fun r vs pre₁ pre₂ suf _ => by
      simp [LTree.shapeList, RTree.edgeIdxList, LTree.edgesList])
    (fun c cs ihc ihcs r vs pre₁ pre₂ suf hvs => by
      simp only [LTree.shapeList, RTree.edgeIdxList, LTree.edgesList, List.map_cons, List.map_append]
      have hr : vs[pre₁.length]? = some r := by
        have h1 : vs = pre₁ ++ [r] ++ (pre₂ ++ LTree.vertsList (c :: cs) ++ suf) := by
          simpa [List.append_assoc] using hvs
        rw [h1]
        simp
      have hcroot : vs[pre₁.length + 1 + pre₂.length]? = some c.root := by
        have h1 : vs = (pre₁ ++ [r] ++ pre₂) ++ c.verts ++ (LTree.vertsList cs ++ suf) := by
          simpa [LTree.vertsList, List.append_assoc] using hvs
        have hlen : (pre₁ ++ [r] ++ pre₂).length = pre₁.length + 1 + pre₂.length := by simp; omega
        have hcpos : 0 < c.verts.length := by rw [c.verts_length]; exact RTree.size_pos c.shape
        rw [h1, ← hlen]
        simpa [LTree.head_verts] using
          list_getElem?_append_middle (pre₁ ++ [r] ++ pre₂) c.verts (LTree.vertsList cs ++ suf) hcpos
      have h1 : (c.shape.edgeIdxAux (pre₁.length + 1 + pre₂.length)).map (fun q => (vs[q.1]?, vs[q.2]?)) =
          c.edges.map (fun e => (some e.1, some e.2)) := by
        have hlen : (pre₁ ++ [r] ++ pre₂).length = pre₁.length + 1 + pre₂.length := by simp; omega
        rw [← hlen]
        exact ihc vs (pre₁ ++ [r] ++ pre₂) (LTree.vertsList cs ++ suf)
          (by simpa [LTree.vertsList, List.append_assoc] using hvs)
      have h2 : (RTree.edgeIdxList (LTree.shapeList cs) pre₁.length
            (pre₁.length + 1 + pre₂.length + c.shape.size)).map (fun q => (vs[q.1]?, vs[q.2]?)) =
          (LTree.edgesList r cs).map (fun e => (some e.1, some e.2)) := by
        have hlen : pre₁.length + 1 + (pre₂ ++ c.verts).length =
            pre₁.length + 1 + pre₂.length + c.shape.size := by
          simp [c.verts_length]; omega
        rw [← hlen]
        exact ihcs r vs pre₁ (pre₂ ++ c.verts) suf
          (by simpa [LTree.vertsList, List.append_assoc] using hvs)
      rw [hr, hcroot, h1, h2])
    lt

private theorem LTree.edgeIdx_map_verts {V : Type} (lt : LTree V) :
    lt.shape.edgeIdx.map (fun q => (lt.verts[q.1]?, lt.verts[q.2]?)) =
      lt.edges.map (fun e => (some e.1, some e.2)) := by
  simpa [RTree.edgeIdx] using LTree.edgeIdx_map_verts_aux lt lt.verts [] [] (by simp)

/- ### Part 5: Sorting child subtrees by canonical `RTree` order -/

private def insertLTree {V : Type} (x : LTree V) : List (LTree V) → List (LTree V)
  | [] => [x]
  | y :: ys => if RTree.le x.shape y.shape then x :: y :: ys else y :: insertLTree x ys

private def sortLTrees {V : Type} : List (LTree V) → List (LTree V)
  | [] => []
  | x :: xs => insertLTree x (sortLTrees xs)

private theorem insertLTree_perm {V : Type} (x : LTree V) :
    ∀ xs : List (LTree V), (insertLTree x xs).Perm (x :: xs)
  | [] => .refl _
  | y :: ys => by
    simp only [insertLTree]
    split_ifs
    · exact .refl _
    · exact ((insertLTree_perm x ys).cons y).trans (List.Perm.swap x y ys)

private theorem sortLTrees_perm {V : Type} :
    ∀ xs : List (LTree V), (sortLTrees xs).Perm xs
  | [] => .refl _
  | x :: xs => (insertLTree_perm x (sortLTrees xs)).trans ((sortLTrees_perm xs).cons x)

private theorem insertLTree_sorted {V : Type} (x : LTree V) :
    ∀ xs : List (LTree V),
      (xs.map LTree.shape).Pairwise (fun a b => RTree.le a b = true) →
      ((insertLTree x xs).map LTree.shape).Pairwise (fun a b => RTree.le a b = true)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    simp only [insertLTree]
    cases hxy : RTree.le x.shape y.shape with
    | true =>
      simp only [↓reduceIte, List.map_cons]
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact RTree.le_trans hxy ((List.pairwise_cons.mp h).1 z hz')
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      have hyx : RTree.le y.shape x.shape = true := RTree.le_of_not_le hxy
      have hrec := insertLTree_sorted x ys (List.pairwise_cons.mp h).2
      refine List.pairwise_cons.mpr ⟨?_, hrec⟩
      intro z hz
      have hperm : ((insertLTree x ys).map LTree.shape).Perm (x.shape :: ys.map LTree.shape) :=
        (insertLTree_perm x ys).map LTree.shape
      rcases List.mem_cons.mp (hperm.mem_iff.mp hz) with rfl | hz'
      · exact hyx
      · exact (List.pairwise_cons.mp h).1 z hz'

private theorem sortLTrees_sorted {V : Type} :
    ∀ xs : List (LTree V),
      ((sortLTrees xs).map LTree.shape).Pairwise (fun a b => RTree.le a b = true)
  | [] => .nil
  | x :: xs => insertLTree_sorted x (sortLTrees xs) (sortLTrees_sorted xs)

private theorem mem_vertsList_iff {V : Type} {cs : List (LTree V)} {v : V} :
    v ∈ LTree.vertsList cs ↔ ∃ c ∈ cs, v ∈ c.verts := by
  induction cs with
  | nil => simp [LTree.vertsList]
  | cons c cs ih =>
    simp only [LTree.vertsList, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨c', hc', h⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', h⟩
    · rintro ⟨c', rfl | hc', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', hc', h⟩

private theorem mem_edgesList_iff {V : Type} {u : V} {cs : List (LTree V)} {e : V × V} :
    e ∈ LTree.edgesList u cs ↔ ∃ c ∈ cs, e = (u, c.root) ∨ e ∈ c.edges := by
  induction cs with
  | nil => simp [LTree.edgesList]
  | cons c cs ih =>
    simp only [LTree.edgesList, List.mem_cons, List.mem_append, ih]
    constructor
    · rintro (rfl | h | ⟨c', hc', h⟩)
      · exact ⟨c, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨c, Or.inl rfl, Or.inr h⟩
      · exact ⟨c', Or.inr hc', h⟩
    · rintro ⟨c', rfl | hc', rfl | h⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨c', hc', Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨c', hc', Or.inr h⟩)

private theorem vertsList_perm {V : Type} {cs ds : List (LTree V)} (hp : cs.Perm ds) :
    (LTree.vertsList cs).Perm (LTree.vertsList ds) := by
  induction hp with
  | nil => exact .refl _
  | cons x _ ih => exact ih.append_left x.verts
  | swap x y l =>
    simp only [LTree.vertsList, ← List.append_assoc]
    exact (List.perm_append_comm).append_right (LTree.vertsList l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem vertsList_nodup_of_perm {V : Type} {cs ds : List (LTree V)} (hp : cs.Perm ds)
    (h : (LTree.vertsList ds).Nodup) : (LTree.vertsList cs).Nodup :=
  (List.Perm.nodup_iff (vertsList_perm hp)).mpr h

/- ### Part 6: Building a canonical `LTree V` from a finite graph tree `(T, r)` -/

section TreeBuild

variable {V : Type} (T : SimpleGraph V) (hT : T.IsTree) (r : V)

private noncomputable def pathTo (v : V) : T.Walk r v :=
  (hT.existsUnique_path r v).choose

private theorem pathTo_isPath (v : V) : (pathTo T hT r v).IsPath :=
  (hT.existsUnique_path r v).choose_spec.1

private theorem pathTo_unique {v : V} (p : T.Walk r v) (hp : p.IsPath) :
    p = pathTo T hT r v :=
  (hT.existsUnique_path r v).choose_spec.2 p hp

private def isChild (u v : V) : Prop :=
  T.Adj u v ∧ u ∈ (pathTo T hT r v).support

private noncomputable def depth (v : V) : ℕ :=
  (pathTo T hT r v).length

private theorem pathTo_eq_concat {u v : V} (h : isChild T hT r u v) :
    pathTo T hT r v = (pathTo T hT r u).concat h.1 :=
  hT.isAcyclic.path_concat (pathTo_isPath T hT r u) (pathTo_isPath T hT r v) h.1 h.2

private theorem depth_of_isChild {u v : V} (h : isChild T hT r u v) :
    depth T hT r v = depth T hT r u + 1 := by
  simp [depth, pathTo_eq_concat T hT r h]

private theorem not_mem_support_of_isChild {u v : V} (h : isChild T hT r u v) :
    v ∉ (pathTo T hT r u).support :=
  hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
    (pathTo_isPath T hT r v) (pathTo_isPath T hT r u) h.1.symm h.2

private theorem takeUntil_pathTo [DecidableEq V] {u v : V} (huv : u ∈ (pathTo T hT r v).support) :
    (pathTo T hT r v).takeUntil u huv = pathTo T hT r u :=
  pathTo_unique T hT r _ ((pathTo_isPath T hT r v).takeUntil huv)

private theorem mem_support_trans {u v w : V}
    (huv : u ∈ (pathTo T hT r v).support) (hvw : v ∈ (pathTo T hT r w).support) :
    u ∈ (pathTo T hT r w).support := by
  classical
  rw [← takeUntil_pathTo T hT r hvw] at huv
  exact (pathTo T hT r w).support_takeUntil_subset_support hvw huv

private theorem pathTo_split [DecidableEq V] {u v : V} (huv : u ∈ (pathTo T hT r v).support) :
    pathTo T hT r v = (pathTo T hT r u).append ((pathTo T hT r v).dropUntil u huv) := by
  have h := (pathTo T hT r v).take_spec huv
  rw [takeUntil_pathTo T hT r huv] at h
  exact h.symm

private theorem depth_le_of_mem_support {u v : V} (huv : u ∈ (pathTo T hT r v).support) :
    depth T hT r u ≤ depth T hT r v := by
  classical
  have h := pathTo_split T hT r huv
  have hlen : (pathTo T hT r v).length =
      (pathTo T hT r u).length + ((pathTo T hT r v).dropUntil u huv).length := by
    conv_lhs => rw [h]
    exact Walk.length_append _ _
  simp only [depth]; omega

private theorem eq_of_mem_support_of_depth_le {u v : V}
    (huv : u ∈ (pathTo T hT r v).support) (hle : depth T hT r v ≤ depth T hT r u) :
    u = v := by
  classical
  have h := pathTo_split T hT r huv
  have hlen : (pathTo T hT r v).length =
      (pathTo T hT r u).length + ((pathTo T hT r v).dropUntil u huv).length := by
    conv_lhs => rw [h]
    exact Walk.length_append _ _
  simp only [depth] at hle
  have hzero : ((pathTo T hT r v).dropUntil u huv).length = 0 := by omega
  exact Walk.eq_of_length_eq_zero hzero

private theorem exists_isChild_of_mem_support_ne {u v : V}
    (huv : u ∈ (pathTo T hT r v).support) (hne : u ≠ v) :
    ∃ w, isChild T hT r u w ∧ w ∈ (pathTo T hT r v).support := by
  classical
  let p₁ := (pathTo T hT r v).dropUntil u huv
  have hsplit : pathTo T hT r v = (pathTo T hT r u).append p₁ := pathTo_split T hT r huv
  cases hp₁ : p₁ with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj tail =>
    refine ⟨w, ⟨hadj, ?_⟩, ?_⟩
    · have hw_not_in : w ∉ (pathTo T hT r u).support := by
        have hnodup : (pathTo T hT r v).support.Nodup := (pathTo_isPath T hT r v).support_nodup
        rw [hsplit, hp₁, Walk.support_append] at hnodup
        simp only [Walk.support_cons, List.tail_cons] at hnodup
        intro hwu
        have hw_tail : w ∈ tail.support := tail.start_mem_support
        have := (List.nodup_append.mp hnodup).2.2 w hwu w hw_tail
        exact this rfl
      have hp_concat : ((pathTo T hT r u).concat hadj).IsPath :=
        (pathTo_isPath T hT r u).concat hw_not_in hadj
      have hpw : pathTo T hT r w = (pathTo T hT r u).concat hadj :=
        (pathTo_unique T hT r _ hp_concat).symm
      rw [hpw]
      exact (pathTo T hT r u).support_subset_support_concat hadj (pathTo T hT r u).end_mem_support
    · rw [hsplit, hp₁, Walk.support_append]
      exact List.mem_append_right _ (by simp [Walk.support_cons])

private theorem isChild_unique_on_path {u w₁ w₂ v : V}
    (hw₁ : isChild T hT r u w₁) (hw₂ : isChild T hT r u w₂)
    (h1 : w₁ ∈ (pathTo T hT r v).support) (h2 : w₂ ∈ (pathTo T hT r v).support) :
    w₁ = w₂ := by
  classical
  have huv : u ∈ (pathTo T hT r v).support := mem_support_trans T hT r hw₁.2 h1
  let p₁ := (pathTo T hT r v).dropUntil u huv
  have hsplit : pathTo T hT r v = (pathTo T hT r u).append p₁ := pathTo_split T hT r huv
  have hp₁ : p₁.IsPath := (pathTo_isPath T hT r v).dropUntil huv
  have hmem_p1 : ∀ w, isChild T hT r u w → w ∈ (pathTo T hT r v).support → w ∈ p₁.support := by
    intro w hw hmv
    rw [hsplit, Walk.support_append] at hmv
    rcases List.mem_append.mp hmv with hmu | hmt
    · exact absurd hmu (not_mem_support_of_isChild T hT r hw)
    · exact List.mem_of_mem_tail hmt
  have hsnd1 := hT.isAcyclic.eq_snd_of_adj_start hp₁ hw₁.1 (hmem_p1 w₁ hw₁ h1)
  have hsnd2 := hT.isAcyclic.eq_snd_of_adj_start hp₁ hw₂.1 (hmem_p1 w₂ hw₂ h2)
  exact hsnd1.trans hsnd2.symm

variable [Fintype V]

private theorem depth_lt_card (v : V) : depth T hT r v < Fintype.card V := by
  have hnodup : (pathTo T hT r v).support.Nodup := (pathTo_isPath T hT r v).support_nodup
  have hle : (pathTo T hT r v).support.length ≤ Fintype.card V := hnodup.length_le_card
  have hlen : (pathTo T hT r v).support.length = (pathTo T hT r v).length + 1 :=
    Walk.length_support _
  simp only [depth]; omega

private noncomputable def buildLTree : ℕ → V → LTree V
  | 0, u => .node u []
  | fuel + 1, u => by
    classical
    let cs := (Finset.univ.filter (fun w => isChild T hT r u w)).toList.map
      (fun w => buildLTree fuel w)
    exact .node u (sortLTrees cs)

private theorem buildLTree_root (fuel : ℕ) (u : V) : (buildLTree T hT r fuel u).root = u := by
  cases fuel <;> rfl

private theorem buildLTree_mem_verts_imp :
    ∀ fuel u v, v ∈ (buildLTree T hT r fuel u).verts → u ∈ (pathTo T hT r v).support := by
  intro fuel
  induction fuel with
  | zero =>
    intro u v hv
    simp only [buildLTree, LTree.verts, LTree.vertsList, List.mem_singleton] at hv
    subst hv
    exact (pathTo T hT r v).end_mem_support
  | succ fuel ih =>
    intro u v hv
    classical
    simp only [buildLTree, LTree.verts, List.mem_cons, mem_vertsList_iff] at hv
    rcases hv with rfl | ⟨c, hc, hvc⟩
    · exact (pathTo T hT r v).end_mem_support
    · have hc' := (sortLTrees_perm _).mem_iff.mp hc
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      rcases hc' with ⟨w, huw, rfl⟩
      exact mem_support_trans T hT r huw.2 (ih w v hvc)

private theorem buildLTree_mem_verts_of_le :
    ∀ fuel u v, u ∈ (pathTo T hT r v).support →
      depth T hT r v ≤ depth T hT r u + fuel →
      v ∈ (buildLTree T hT r fuel u).verts := by
  intro fuel
  induction fuel with
  | zero =>
    intro u v huv hle
    have heq : u = v := eq_of_mem_support_of_depth_le T hT r huv (by omega)
    subst heq
    simp [buildLTree, LTree.verts]
  | succ fuel ih =>
    intro u v huv hle
    by_cases heq : u = v
    · subst heq
      simp [buildLTree, LTree.verts]
    · obtain ⟨w, huw, hwv⟩ := exists_isChild_of_mem_support_ne T hT r huv heq
      have hdw : depth T hT r w = depth T hT r u + 1 := depth_of_isChild T hT r huw
      have hvw : v ∈ (buildLTree T hT r fuel w).verts := ih w v hwv (by omega)
      classical
      simp only [buildLTree, LTree.verts, List.mem_cons, mem_vertsList_iff]
      right
      refine ⟨buildLTree T hT r fuel w, ?_, hvw⟩
      rw [(sortLTrees_perm _).mem_iff]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w, huw, rfl⟩

private theorem buildLTree_verts_nodup :
    ∀ fuel u, (buildLTree T hT r fuel u).verts.Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro u
    simp [buildLTree, LTree.verts, LTree.vertsList]
  | succ fuel ih =>
    intro u
    classical
    simp only [buildLTree, LTree.verts, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hu
      rw [mem_vertsList_iff] at hu
      rcases hu with ⟨c, hc, huc⟩
      have hc' := (sortLTrees_perm _).mem_iff.mp hc
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      rcases hc' with ⟨w, huw, rfl⟩
      have hw_in_u := buildLTree_mem_verts_imp T hT r fuel w u huc
      exact not_mem_support_of_isChild T hT r huw hw_in_u
    · apply vertsList_nodup_of_perm (sortLTrees_perm _)
      have hws_nd : (Finset.univ.filter (fun w => isChild T hT r u w)).toList.Nodup :=
        Finset.nodup_toList _
      have hws_mem : ∀ w ∈ (Finset.univ.filter (fun w => isChild T hT r u w)).toList,
          isChild T hT r u w := by
        intro w hw
        simpa using hw
      generalize (Finset.univ.filter (fun w => isChild T hT r u w)).toList = ws at hws_nd hws_mem
      induction ws with
      | nil => simp [LTree.vertsList]
      | cons w ws ihws =>
        simp only [List.map_cons, LTree.vertsList, List.nodup_append]
        have hnd := List.nodup_cons.mp hws_nd
        refine ⟨ih w, ihws hnd.2 (fun z hz => hws_mem z (List.mem_cons_of_mem _ hz)), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [mem_vertsList_iff] at hb
        rcases hb with ⟨c, hc, hac⟩
        simp only [List.mem_map] at hc
        rcases hc with ⟨w', hw', rfl⟩
        have h1 := buildLTree_mem_verts_imp T hT r fuel w a ha
        have h2 := buildLTree_mem_verts_imp T hT r fuel w' a hac
        have heq := isChild_unique_on_path T hT r (hws_mem w List.mem_cons_self)
          (hws_mem w' (List.mem_cons_of_mem _ hw')) h1 h2
        subst heq
        exact hnd.1 hw'

private theorem buildLTree_isChild_mem_edges :
    ∀ fuel u a b, isChild T hT r a b → u ∈ (pathTo T hT r a).support →
      depth T hT r b ≤ depth T hT r u + fuel →
      (a, b) ∈ (buildLTree T hT r fuel u).edges := by
  intro fuel
  induction fuel with
  | zero =>
    intro u a b hab hua hle
    have hda : depth T hT r u ≤ depth T hT r a := depth_le_of_mem_support T hT r hua
    have hdb : depth T hT r b = depth T hT r a + 1 := depth_of_isChild T hT r hab
    omega
  | succ fuel ih =>
    intro u a b hab hua hle
    classical
    simp only [buildLTree, LTree.edges, mem_edgesList_iff]
    by_cases heq : u = a
    · subst heq
      refine ⟨buildLTree T hT r fuel b, ?_, Or.inl (by rw [buildLTree_root])⟩
      rw [(sortLTrees_perm _).mem_iff]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, hab, rfl⟩
    · obtain ⟨w, huw, hwa⟩ := exists_isChild_of_mem_support_ne T hT r hua heq
      have hdw : depth T hT r w = depth T hT r u + 1 := depth_of_isChild T hT r huw
      have hrec := ih w a b hab hwa (by omega)
      refine ⟨buildLTree T hT r fuel w, ?_, Or.inr hrec⟩
      rw [(sortLTrees_perm _).mem_iff]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w, huw, rfl⟩

private theorem buildLTree_adj_mem_edges {a b : V} (hadj : T.Adj a b) :
    (a, b) ∈ (buildLTree T hT r (Fintype.card V) r).edges ∨
    (b, a) ∈ (buildLTree T hT r (Fintype.card V) r).edges := by
  have hdepth_r : depth T hT r r = 0 := by
    have : pathTo T hT r r = .nil := (pathTo_unique T hT r .nil .nil).symm
    simp [depth, this]
  by_cases ha : a ∈ (pathTo T hT r b).support
  · left
    have hdb : depth T hT r b < Fintype.card V := depth_lt_card T hT r b
    exact buildLTree_isChild_mem_edges T hT r (Fintype.card V) r a b ⟨hadj, ha⟩
      (pathTo T hT r a).start_mem_support (by omega)
  · right
    have hb : b ∈ (pathTo T hT r a).support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (pathTo_isPath T hT r a) (pathTo_isPath T hT r b) hadj ha
    have hda : depth T hT r a < Fintype.card V := depth_lt_card T hT r a
    exact buildLTree_isChild_mem_edges T hT r (Fintype.card V) r b a ⟨hadj.symm, hb⟩
      (pathTo T hT r b).start_mem_support (by omega)

private theorem buildLTree_isCanon :
    ∀ fuel u, IsCanon (buildLTree T hT r fuel u).shape := by
  intro fuel
  induction fuel with
  | zero =>
    intro u
    exact IsCanon.node .nil (fun _ h => by cases h)
  | succ fuel ih =>
    intro u
    classical
    simp only [buildLTree, LTree.shape, LTree.shapeList_eq_map]
    refine IsCanon.node (sortLTrees_sorted _) ?_
    intro c hc
    simp only [List.mem_map] at hc
    rcases hc with ⟨lt, hlt, rfl⟩
    have hlt' := (sortLTrees_perm _).mem_iff.mp hlt
    simp only [List.mem_map] at hlt'
    rcases hlt' with ⟨w, _, rfl⟩
    exact ih w

end TreeBuild

/- ### Part 7: Graceful labeling implies cyclic ρ-labeling (Rosa 1967) -/

private theorem rho_of_graceful {V : Type} (T : SimpleGraph V) (n : ℕ)
    (edges : List (V × V)) (g : V → ℕ)
    (hg_inj : Function.Injective g)
    (hg_le : ∀ v, g v ≤ n)
    (hcover : ∀ a b, T.Adj a b → (a, b) ∈ edges ∨ (b, a) ∈ edges)
    (hdiff_nd : (edges.map fun e => Int.natAbs ((g e.1 : ℤ) - (g e.2 : ℤ))).Nodup) :
    ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst) := by
  let e : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨g v, by have := hg_le v; omega⟩,
     fun u v huv => hg_inj (congrArg Fin.val huv)⟩
  refine ⟨e, fun d₁ d₂ hd => ?_⟩
  have hval : (e d₁.snd - e d₁.fst).val = (e d₂.snd - e d₂.fst).val := congrArg Fin.val hd
  have hsub_val : ∀ (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n), a ≠ b →
      ((⟨b, by omega⟩ : Fin (2 * n + 1)) - ⟨a, by omega⟩).val =
        if a < b then b - a else 2 * n + 1 - (a - b) := by
    intro a b ha hb hne
    change (2 * n + 1 - a + b) % (2 * n + 1) = _
    split_ifs with hlt
    · have : 2 * n + 1 - a + b = (2 * n + 1) + (b - a) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hne1 : g d₁.fst ≠ g d₁.snd := fun h => d₁.adj.ne (hg_inj h)
  have hne2 : g d₂.fst ≠ g d₂.snd := fun h => d₂.adj.ne (hg_inj h)
  have ha1 := hg_le d₁.fst; have hb1 := hg_le d₁.snd
  have ha2 := hg_le d₂.fst; have hb2 := hg_le d₂.snd
  have hv1 := hsub_val (g d₁.fst) (g d₁.snd) ha1 hb1 hne1
  have hv2 := hsub_val (g d₂.fst) (g d₂.snd) ha2 hb2 hne2
  change ((⟨g d₁.snd, _⟩ : Fin (2 * n + 1)) - ⟨g d₁.fst, _⟩).val =
      ((⟨g d₂.snd, _⟩ : Fin (2 * n + 1)) - ⟨g d₂.fst, _⟩).val at hval
  rw [hv1, hv2] at hval
  have hsign_abs :
      (g d₁.fst < g d₁.snd ↔ g d₂.fst < g d₂.snd) ∧
      Int.natAbs ((g d₁.fst : ℤ) - (g d₁.snd : ℤ)) =
        Int.natAbs ((g d₂.fst : ℤ) - (g d₂.snd : ℤ)) := by
    split_ifs at hval with h1 h2 h2
    · exact ⟨⟨fun _ => h2, fun _ => h1⟩, by omega⟩
    · omega
    · omega
    · exact ⟨⟨fun h => absurd h h1, fun h => absurd h h2⟩, by omega⟩
  have hdiff_symm : ∀ a b : V,
      Int.natAbs ((g a : ℤ) - (g b : ℤ)) = Int.natAbs ((g b : ℤ) - (g a : ℤ)) := by
    intro a b; omega
  have hmem_eq : ∀ {e₁ e₂ : V × V}, e₁ ∈ edges → e₂ ∈ edges →
      Int.natAbs ((g e₁.1 : ℤ) - (g e₁.2 : ℤ)) = Int.natAbs ((g e₂.1 : ℤ) - (g e₂.2 : ℤ)) →
      e₁ = e₂ := by
    intro e₁ e₂ h1 h2 hdiff
    rcases List.mem_iff_getElem.mp h1 with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp h2 with ⟨j, hj, rfl⟩
    have hij : i = j := by
      let m := edges.map fun e => Int.natAbs ((g e.1 : ℤ) - (g e.2 : ℤ))
      have hi' : i < m.length := by simpa [m] using hi
      have hj' : j < m.length := by simpa [m] using hj
      have hget : m[i]'hi' = m[j]'hj' := by simpa [m] using hdiff
      exact (List.Nodup.getElem_inj_iff hdiff_nd).mp hget
    subst hij; rfl
  have hex1 : ∃ e₁ ∈ edges, (e₁ = (d₁.fst, d₁.snd) ∨ e₁ = (d₁.snd, d₁.fst)) := by
    rcases hcover d₁.fst d₁.snd d₁.adj with h | h
    · exact ⟨(d₁.fst, d₁.snd), h, Or.inl rfl⟩
    · exact ⟨(d₁.snd, d₁.fst), h, Or.inr rfl⟩
  have hex2 : ∃ e₂ ∈ edges, (e₂ = (d₂.fst, d₂.snd) ∨ e₂ = (d₂.snd, d₂.fst)) := by
    rcases hcover d₂.fst d₂.snd d₂.adj with h | h
    · exact ⟨(d₂.fst, d₂.snd), h, Or.inl rfl⟩
    · exact ⟨(d₂.snd, d₂.fst), h, Or.inr rfl⟩
  rcases hex1 with ⟨e₁, he₁, hcase1⟩
  rcases hex2 with ⟨e₂, he₂, hcase2⟩
  have heq_diff1 : Int.natAbs ((g e₁.1 : ℤ) - (g e₁.2 : ℤ)) =
      Int.natAbs ((g d₁.fst : ℤ) - (g d₁.snd : ℤ)) := by
    rcases hcase1 with rfl | rfl
    · rfl
    · exact hdiff_symm _ _
  have heq_diff2 : Int.natAbs ((g e₂.1 : ℤ) - (g e₂.2 : ℤ)) =
      Int.natAbs ((g d₂.fst : ℤ) - (g d₂.snd : ℤ)) := by
    rcases hcase2 with rfl | rfl
    · rfl
    · exact hdiff_symm _ _
  have he₁₂ : e₁ = e₂ := hmem_eq he₁ he₂ (by rw [heq_diff1, heq_diff2, hsign_abs.2])
  subst he₁₂
  rcases hcase1 with h1 | h1 <;> rcases hcase2 with h2 | h2
  · have hpair : (d₁.fst, d₁.snd) = (d₂.fst, d₂.snd) := h1.symm.trans h2
    exact SimpleGraph.Dart.ext _ _ hpair
  · have hpair : (d₁.fst, d₁.snd) = (d₂.snd, d₂.fst) := h1.symm.trans h2
    have hf : d₁.fst = d₂.snd := congrArg Prod.fst hpair
    have hs : d₁.snd = d₂.fst := congrArg Prod.snd hpair
    rw [hf, hs] at hsign_abs hne1
    omega
  · have hpair : (d₁.snd, d₁.fst) = (d₂.fst, d₂.snd) := h1.symm.trans h2
    have hf : d₁.snd = d₂.fst := congrArg Prod.fst hpair
    have hs : d₁.fst = d₂.snd := congrArg Prod.snd hpair
    rw [hf, hs] at hsign_abs hne1
    omega
  · have hpair : (d₁.snd, d₁.fst) = (d₂.snd, d₂.fst) := h1.symm.trans h2
    have hf : d₁.fst = d₂.fst := congrArg Prod.snd hpair
    have hs : d₁.snd = d₂.snd := congrArg Prod.fst hpair
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hf hs)

/- ### Part 8: Main theorem -/

private theorem main_proof :
    OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V hFin T hCard hT _ _ n hEdge _ hDeg4
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hDeg4 with ⟨r, hr⟩
  have hV_le : Fintype.card V ≤ 10 := by
    simpa [Nat.card_eq_fintype_card] using hCard
  have hn_card : n + 1 = Fintype.card V := by
    have htree := hT.card_edgeFinset
    have hedge : T.edgeFinset.card = n := by
      have : T.edgeSet.ncard = T.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    omega
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  let lt := buildLTree T hT r (Fintype.card V) r
  have hverts_nd : lt.verts.Nodup := buildLTree_verts_nodup T hT r (Fintype.card V) r
  have hverts_mem : ∀ v : V, v ∈ lt.verts := fun v => by
    have hdepth_r : depth T hT r r = 0 := by
      have : pathTo T hT r r = .nil := (pathTo_unique T hT r .nil .nil).symm
      simp [depth, this]
    have hdv : depth T hT r v < Fintype.card V := depth_lt_card T hT r v
    exact buildLTree_mem_verts_of_le T hT r (Fintype.card V) r v
      (pathTo T hT r v).start_mem_support (by omega)
  have hverts_len : lt.verts.length = Fintype.card V := by
    have htoFinset : lt.verts.toFinset = Finset.univ := by
      ext v
      simp [hverts_mem v]
    have := List.toFinset_card_of_nodup hverts_nd
    rw [htoFinset, Finset.card_univ] at this
    exact this.symm
  have hshape_sz : lt.shape.size = Fintype.card V := by
    rw [← lt.verts_length, hverts_len]
  have hcanon : IsCanon lt.shape := buildLTree_isCanon T hT r (Fintype.card V) r
  -- Show root has at least 4 children in `lt`
  have hshape_mem : lt.shape ∈ allDeg4Trees := by
    have hcard_eq : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
    have hlt_eq : lt = .node r (sortLTrees ((Finset.univ.filter (fun w => isChild T hT r r w)).toList.map
        (fun w => buildLTree T hT r (Fintype.card V - 1) w))) := by
      show buildLTree T hT r (Fintype.card V) r = _
      conv_lhs => rw [hcard_eq]
      rfl
    have hch_len : (sortLTrees ((Finset.univ.filter (fun w => isChild T hT r r w)).toList.map
        (fun w => buildLTree T hT r (Fintype.card V - 1) w))).length ≥ 4 := by
      rw [(sortLTrees_perm _).length_eq, List.length_map, Finset.length_toList]
      have hfilt_eq : Finset.univ.filter (fun w => isChild T hT r r w) = T.neighborFinset r := by
        apply Finset.ext
        intro w
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2.1, fun h => ⟨Finset.mem_univ w, h, (pathTo T hT r w).start_mem_support⟩⟩
      rw [hfilt_eq]
      have hnc : (T.neighborSet r).ncard = (T.neighborFinset r).card := by
        rw [← Set.ncard_coe_finset (T.neighborFinset r)]
        simp [SimpleGraph.coe_neighborFinset]
      omega
    rw [hlt_eq] at hcanon hshape_sz ⊢
    simp only [LTree.shape, LTree.shapeList_eq_map] at hcanon hshape_sz ⊢
    exact canon_mem_allDeg4Trees hcanon (by omega) (by simpa using hch_len)
  obtain ⟨lab, hcheck⟩ := exists_graceful_of_mem hshape_mem
  simp only [checkGraceful, Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hlab_len, hlab_lt⟩, hlab_nd⟩, hdiff_nd⟩
  have hlab_nodup : lab.Nodup := nodup_of_allDistinctNat lab hlab_nd
  have hdiff_nodup : (lt.shape.edgeIdx.map fun p =>
      natDiff (lab.getD p.1 0) (lab.getD p.2 0)).Nodup :=
    nodup_of_allDistinctNat _ hdiff_nd
  let g : V → ℕ := fun v => lab.getD (lt.verts.idxOf v) 0
  have hidx_lt : ∀ v : V, lt.verts.idxOf v < lab.length := fun v => by
    rw [hlab_len, ← lt.verts_length]
    exact List.idxOf_lt_length_of_mem (hverts_mem v)
  have hg_eq_get : ∀ v : V, g v = lab[lt.verts.idxOf v]'(hidx_lt v) := fun v => by
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hidx_lt v)]
  have hg_inj : Function.Injective g := by
    intro u v huv
    rw [hg_eq_get u, hg_eq_get v] at huv
    have hidx_eq : lt.verts.idxOf u = lt.verts.idxOf v :=
      (List.Nodup.getElem_inj_iff hlab_nodup).mp huv
    have hu_lt : lt.verts.idxOf u < lt.verts.length :=
      List.idxOf_lt_length_of_mem (hverts_mem u)
    have hv_lt : lt.verts.idxOf v < lt.verts.length :=
      List.idxOf_lt_length_of_mem (hverts_mem v)
    have hget_u : lt.verts[lt.verts.idxOf u]'hu_lt = u := List.getElem_idxOf hu_lt
    have hget_v : lt.verts[lt.verts.idxOf v]'hv_lt = v := List.getElem_idxOf hv_lt
    rw [← hget_u, ← hget_v]
    congr 1
  have hg_le : ∀ v : V, g v ≤ n := fun v => by
    rw [hg_eq_get v]
    have hmem : lab[lt.verts.idxOf v]'(hidx_lt v) ∈ lab := List.getElem_mem (hidx_lt v)
    have hlt : lab[lt.verts.idxOf v]'(hidx_lt v) < lt.shape.size := by
      simpa using List.all_eq_true.mp hlab_lt _ hmem
    omega
  have hmap_eq :
      (lt.edges.map fun e => Int.natAbs ((g e.1 : ℤ) - (g e.2 : ℤ))) =
      (lt.shape.edgeIdx.map fun p => natDiff (lab.getD p.1 0) (lab.getD p.2 0)) := by
    have halign := lt.edgeIdx_map_verts
    have hopt := congrArg (List.map fun (p : Option V × Option V) =>
      match p.1, p.2 with
      | some a, some b => Int.natAbs ((g a : ℤ) - (g b : ℤ))
      | _, _ => 0) halign
    simp only [List.map_map, Function.comp_def] at hopt
    rw [← hopt]
    refine List.map_congr_left ?_
    intro q hq
    have hq_mem : (lt.verts[q.1]?, lt.verts[q.2]?) ∈
        lt.edges.map (fun e => (some e.1, some e.2)) := by
      rw [← halign]
      exact List.mem_map_of_mem hq
    simp only [List.mem_map] at hq_mem
    rcases hq_mem with ⟨⟨a, b⟩, _, hpair⟩
    have hq1 : lt.verts[q.1]? = some a := (congrArg Prod.fst hpair).symm
    have hq2 : lt.verts[q.2]? = some b := (congrArg Prod.snd hpair).symm
    have hq1_lt : q.1 < lt.verts.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hq1
      cases hq1
    have hq2_lt : q.2 < lt.verts.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hq2
      cases hq2
    have ha_eq : lt.verts[q.1]'hq1_lt = a := by
      rw [List.getElem?_eq_getElem hq1_lt] at hq1
      exact Option.some.inj hq1
    have hb_eq : lt.verts[q.2]'hq2_lt = b := by
      rw [List.getElem?_eq_getElem hq2_lt] at hq2
      exact Option.some.inj hq2
    have hidx1 : lt.verts.idxOf a = q.1 := by
      rw [← ha_eq]
      exact List.Nodup.idxOf_getElem hverts_nd q.1 hq1_lt
    have hidx2 : lt.verts.idxOf b = q.2 := by
      rw [← hb_eq]
      exact List.Nodup.idxOf_getElem hverts_nd q.2 hq2_lt
    rw [hq1, hq2, natDiff_eq]
    simp [g, hidx1, hidx2]
  have hedges_nd : (lt.edges.map fun e => Int.natAbs ((g e.1 : ℤ) - (g e.2 : ℤ))).Nodup := by
    rw [hmap_eq]
    exact hdiff_nodup
  exact rho_of_graceful T n lt.edges g hg_inj hg_le
    (fun a b hadj => buildLTree_adj_mem_edges T hT r hadj) hedges_nd

end KotzigH1Proof

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 :=
  KotzigH1Proof.main_proof
