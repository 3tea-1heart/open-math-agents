import OMAReductions.R_srs_aaa_babb_R2_H1_R1

-- Credit: @GusEllerm

open OMA.S_srs_aaa_babb Relation

private def normZero : Word → Word
  | 0 :: 0 :: rest => rest
  | rest => 0 :: rest

private def norm : Word → Word
  | [] => []
  | 0 :: w => normZero (norm w)
  | 1 :: w => 1 :: norm w

private def leadBonus : Word → ℕ
  | 0 :: 0 :: _ => 2
  | 0 :: _ => 1
  | _ => 0

private lemma norm_inv (w : Word) :
    (∀ r, norm w = 0 :: 0 :: r → r.head? ≠ some 0) ∧
    (norm w).length ≤ 3 * w.count 1 + leadBonus (norm w) := by
  induction w with
  | nil => simp [norm, leadBonus]
  | cons a t ih =>
    rcases ih with ⟨hno, hlen⟩
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · have hcount : (0 :: t).count 1 = t.count 1 := by simp
      rw [hcount]
      simp only [norm]
      match ht : norm t with
      | [] =>
        rw [ht] at hlen
        simp only [normZero, leadBonus, List.length_cons, List.length_nil] at hlen ⊢
        exact ⟨(fun _ h => nomatch h), by omega⟩
      | 1 :: r =>
        rw [ht] at hlen
        simp only [normZero, leadBonus, List.length_cons] at hlen ⊢
        exact ⟨(fun _ h => nomatch h), by omega⟩
      | 0 :: [] =>
        rw [ht] at hlen
        simp only [normZero, leadBonus, List.length_cons, List.length_nil] at hlen ⊢
        exact ⟨(fun r hr => by cases hr; simp), by omega⟩
      | 0 :: 1 :: r =>
        rw [ht] at hlen
        simp only [normZero, leadBonus, List.length_cons] at hlen ⊢
        exact ⟨(fun r' hr => by cases hr; simp), by omega⟩
      | 0 :: 0 :: r =>
        have hr0 : r.head? ≠ some 0 := hno r ht
        rw [ht] at hlen
        simp only [normZero, leadBonus, List.length_cons] at hlen ⊢
        cases r with
        | nil =>
          simp only [List.length_nil] at hlen ⊢
          exact ⟨(fun _ h => nomatch h), by omega⟩
        | cons b r' =>
          have hb : b = 1 := by
            have : b ≠ 0 := by intro h0; subst h0; exact hr0 rfl
            omega
          subst hb
          simp only [List.length_cons] at hlen ⊢
          exact ⟨(fun _ h => nomatch h), by omega⟩
    · have hcount : (1 :: t).count 1 = t.count 1 + 1 := by simp
      rw [hcount]
      simp only [norm, leadBonus, List.length_cons]
      refine ⟨(fun _ h => nomatch h), ?_⟩
      match ht : norm t with
      | [] => rw [ht] at hlen; simp only [leadBonus] at hlen; omega
      | 1 :: _ => rw [ht] at hlen; simp only [leadBonus] at hlen; omega
      | 0 :: [] => rw [ht] at hlen; simp only [leadBonus] at hlen; omega
      | 0 :: 1 :: _ => rw [ht] at hlen; simp only [leadBonus] at hlen; omega
      | 0 :: 0 :: _ => rw [ht] at hlen; simp only [leadBonus] at hlen; omega

private lemma leadBonus_le_two (w : Word) : leadBonus w ≤ 2 := by
  match w with
  | [] => simp [leadBonus]
  | 1 :: _ => simp [leadBonus]
  | 0 :: [] => simp [leadBonus]
  | 0 :: 1 :: _ => simp [leadBonus]
  | 0 :: 0 :: _ => simp [leadBonus]

private lemma norm_length_le (w : Word) : (norm w).length ≤ 3 * w.count 1 + 2 :=
  (norm_inv w).2.trans (Nat.add_le_add_left (leadBonus_le_two (norm w)) _)

private lemma norm_cons_one (w : Word) : norm (1 :: w) = 1 :: norm w := rfl

private lemma step_rule1 (u v : Word) : Step (u ++ [0, 0, 0] ++ v) (u ++ v) :=
  ⟨u, v, [0, 0, 0], [], by simp [rules], rfl, by simp⟩

private lemma step_rule2 (u v : Word) :
    Step (u ++ [1, 0, 1, 1] ++ v) (u ++ [0, 1, 1, 1, 0] ++ v) :=
  ⟨u, v, [1, 0, 1, 1], [0, 1, 1, 1, 0], by simp [rules], rfl, rfl⟩

private lemma step_append_left (p : Word) {x y : Word} (h : Step x y) :
    Step (p ++ x) (p ++ y) := by
  rcases h with ⟨u, v, l, r, hlr, rfl, rfl⟩
  exact ⟨p ++ u, v, l, r, hlr, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private lemma rtg_append_left (p : Word) {x y : Word} (h : ReflTransGen Step x y) :
    ReflTransGen Step (p ++ x) (p ++ y) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (step_append_left p hstep)

private lemma rtg_cons_zero (w : Word) : ReflTransGen Step (0 :: norm w) (norm (0 :: w)) := by
  simp only [norm]
  match ht : norm w with
  | [] => exact ReflTransGen.refl
  | 1 :: _ => exact ReflTransGen.refl
  | 0 :: [] => exact ReflTransGen.refl
  | 0 :: 1 :: _ => exact ReflTransGen.refl
  | 0 :: 0 :: r =>
    exact ReflTransGen.single (by simpa [normZero] using step_rule1 [] r)

private lemma norm_three_zeros (w : Word) : norm (0 :: 0 :: 0 :: w) = norm w := by
  have hno := (norm_inv w).1
  simp only [norm]
  match ht : norm w with
  | [] => rfl
  | 1 :: _ => rfl
  | 0 :: [] => rfl
  | 0 :: 1 :: _ => rfl
  | 0 :: 0 :: r =>
    have hr0 : r.head? ≠ some 0 := hno r ht
    cases r with
    | nil => rfl
    | cons b r' =>
      have hb : b = 1 := by
        have : b ≠ 0 := by intro h0; subst h0; exact hr0 rfl
        omega
      subst hb
      rfl

private lemma norm_replicate_three_mul (q : ℕ) (w : Word) :
    norm (List.replicate (3 * q) 0 ++ w) = norm w := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hrep : List.replicate (3 * (q + 1)) (0 : Fin 2) =
        0 :: 0 :: 0 :: List.replicate (3 * q) 0 := by
      rw [show 3 * (q + 1) = 3 * q + 3 by omega]
      simp [List.replicate_succ]
    rw [hrep, List.cons_append, List.cons_append, List.cons_append, norm_three_zeros, ih]

private lemma norm_contains_one (u : Word) : (1 : Fin 2) ∈ norm (u ++ [1]) := by
  induction u with
  | nil => simp [norm]
  | cons a t ih =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · simp only [List.cons_append, norm]
      match ht : norm (t ++ [1]) with
      | [] => rw [ht] at ih; simp at ih
      | 1 :: r => simp [normZero]
      | 0 :: [] => rw [ht] at ih; simp at ih
      | 0 :: 1 :: r => simp [normZero]
      | 0 :: 0 :: r =>
        rw [ht] at ih
        simp only [List.mem_cons] at ih
        rcases ih with h | h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · simpa [normZero] using h
    · simp [norm]

private lemma normZero_append_of_mem_one {s w : Word} (hs : (1 : Fin 2) ∈ s) :
    normZero (s ++ w) = normZero s ++ w := by
  match s with
  | [] => simp at hs
  | 1 :: r => rfl
  | 0 :: [] => simp at hs
  | 0 :: 1 :: r => rfl
  | 0 :: 0 :: r => rfl

private lemma norm_append_one (u w : Word) :
    norm (u ++ 1 :: w) = norm (u ++ [1]) ++ norm w := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · simp only [List.cons_append, norm, ih]
      exact normZero_append_of_mem_one (norm_contains_one t)
    · simp only [List.cons_append, norm, ih]

private lemma split_trailing_zeros (u : Word) :
    ∃ p : Word, ∃ k : ℕ, u = p ++ List.replicate k 0 ∧ (p = [] ∨ ∃ p', p = p' ++ [1]) := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, Or.inl rfl⟩
  | append_singleton t a ih =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · rcases ih with ⟨p, k, rfl, hp⟩
      refine ⟨p, k + 1, ?_, hp⟩
      rw [List.append_assoc, List.replicate_succ']
    · exact ⟨t ++ [1], 0, by simp, Or.inr ⟨t, rfl⟩⟩

private lemma norm_rule1 (u v : Word) : norm (u ++ [0, 0, 0] ++ v) = norm (u ++ v) := by
  induction u with
  | nil => simpa using norm_three_zeros v
  | cons a t ih =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · simp only [List.cons_append, norm, ih]
    · simp only [List.cons_append, norm, ih]

private lemma norm_rule2_zeros (k : ℕ) (v : Word) :
    ReflTransGen Step
      (norm (List.replicate k 0 ++ [1, 0, 1, 1] ++ v))
      (norm (List.replicate k 0 ++ [0, 1, 1, 1, 0] ++ v)) := by
  have hk : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  rw [hk, List.replicate_add, List.append_assoc, List.append_assoc,
    List.append_assoc, List.append_assoc,
    norm_replicate_three_mul, norm_replicate_three_mul]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · rw [h0]
    simp only [List.replicate_zero, List.nil_append, List.cons_append]
    change ReflTransGen Step (1 :: 0 :: 1 :: 1 :: norm v)
      (0 :: 1 :: 1 :: 1 :: norm (0 :: v))
    have hs1 : Step (1 :: 0 :: 1 :: 1 :: norm v) (0 :: 1 :: 1 :: 1 :: 0 :: norm v) := by
      simpa using step_rule2 [] (norm v)
    have hs2 : ReflTransGen Step (0 :: 1 :: 1 :: 1 :: 0 :: norm v)
        (0 :: 1 :: 1 :: 1 :: norm (0 :: v)) :=
      rtg_append_left [0, 1, 1, 1] (rtg_cons_zero v)
    exact ReflTransGen.head hs1 hs2
  · rw [h1]
    simp only [List.replicate_one, List.cons_append]
    change ReflTransGen Step (0 :: 1 :: 0 :: 1 :: 1 :: norm v)
      (0 :: 0 :: 1 :: 1 :: 1 :: norm (0 :: v))
    have hs1 : Step (0 :: 1 :: 0 :: 1 :: 1 :: norm v) (0 :: 0 :: 1 :: 1 :: 1 :: 0 :: norm v) := by
      simpa using step_rule2 [0] (norm v)
    have hs2 : ReflTransGen Step (0 :: 0 :: 1 :: 1 :: 1 :: 0 :: norm v)
        (0 :: 0 :: 1 :: 1 :: 1 :: norm (0 :: v)) :=
      rtg_append_left [0, 0, 1, 1, 1] (rtg_cons_zero v)
    exact ReflTransGen.head hs1 hs2
  · rw [h2]
    simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
    change ReflTransGen Step (0 :: 0 :: 1 :: 0 :: 1 :: 1 :: norm v)
      (1 :: 1 :: 1 :: norm (0 :: v))
    have hs1 : Step (0 :: 0 :: 1 :: 0 :: 1 :: 1 :: norm v)
        (0 :: 0 :: 0 :: 1 :: 1 :: 1 :: 0 :: norm v) := by
      simpa using step_rule2 [0, 0] (norm v)
    have hs2 : Step (0 :: 0 :: 0 :: 1 :: 1 :: 1 :: 0 :: norm v)
        (1 :: 1 :: 1 :: 0 :: norm v) := by
      simpa using step_rule1 [] (1 :: 1 :: 1 :: 0 :: norm v)
    have hs3 : ReflTransGen Step (1 :: 1 :: 1 :: 0 :: norm v)
        (1 :: 1 :: 1 :: norm (0 :: v)) :=
      rtg_append_left [1, 1, 1] (rtg_cons_zero v)
    exact ReflTransGen.head hs1 (ReflTransGen.head hs2 hs3)

private lemma norm_step {x y : Word} (h : Step x y) : ReflTransGen Step (norm x) (norm y) := by
  rcases h with ⟨u, v, l, r, hlr, rfl, rfl⟩
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [norm_rule1 u v, List.append_nil]
  · obtain ⟨p, k, rfl, hp⟩ := split_trailing_zeros u
    rcases hp with rfl | ⟨p', rfl⟩
    · simpa using norm_rule2_zeros k v
    · have hl : (p' ++ [1]) ++ List.replicate k 0 ++ [1, 0, 1, 1] ++ v =
          p' ++ 1 :: (List.replicate k 0 ++ [1, 0, 1, 1] ++ v) := by
        simp [List.append_assoc]
      have hr : (p' ++ [1]) ++ List.replicate k 0 ++ [0, 1, 1, 1, 0] ++ v =
          p' ++ 1 :: (List.replicate k 0 ++ [0, 1, 1, 1, 0] ++ v) := by
        simp [List.append_assoc]
      have hn1 := norm_append_one p' (List.replicate k 0 ++ [1, 0, 1, 1] ++ v)
      have hn2 := norm_append_one p' (List.replicate k 0 ++ [0, 1, 1, 1, 0] ++ v)
      rw [hl, hr, hn1, hn2]
      exact rtg_append_left _ (norm_rule2_zeros k v)

theorem OMA.solution : OMA.R_srs_aaa_babb_R2_H1_R1.H2 :=
  ⟨norm, norm_length_le, norm_cons_one, rtg_cons_zero, fun _ _ h => norm_step h⟩
