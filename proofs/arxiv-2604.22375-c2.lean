import OMAStatements.S_arxiv_2604_22375_c2

namespace OMA.P_arxiv_2604_22375_c2

open OMA.S_arxiv_2604_22375_c2

variable {A Q Γ : Type*}

theorem run_append (M : VPA A Q Γ) (C : Set (Q × List Γ)) (u v : List A) :
    M.run C (u ++ v) = M.run (M.run C u) v := by
  simp [VPA.run, List.foldl_append]

/-- one step of the set of reachable configurations -/
def stp (M : VPA A Q Γ) (C : Set (Q × List Γ)) (a : A) : Set (Q × List Γ) :=
  {d | ∃ c ∈ C, d ∈ M.next c a}

theorem run_cons (M : VPA A Q Γ) (C : Set (Q × List Γ)) (a : A) (v : List A) :
    M.run C (a :: v) = M.run (stp M C a) v := rfl

theorem run_nil (M : VPA A Q Γ) (C : Set (Q × List Γ)) : M.run C [] = C := rfl

/-- acceptance from a set of configurations -/
def Acc (M : VPA A Q Γ) (C : Set (Q × List Γ)) : Prop := ∃ c ∈ C, c.1 ∈ M.accept

def init (M : VPA A Q Γ) : Set (Q × List Γ) := {c | c.1 ∈ M.start ∧ c.2 = []}

theorem mem_accepts (M : VPA A Q Γ) (w : List A) :
    w ∈ M.accepts ↔ Acc M (M.run (init M) w) := Iff.rfl

/-- configurations with empty stack and state in `P` -/
def emb (P : Set Q) : Set (Q × List Γ) := {c | c.1 ∈ P ∧ c.2 = []}

theorem fst_emb (P : Set Q) : Prod.fst '' (emb P : Set (Q × List Γ)) = P := by
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hc.1
  · intro h
    exact ⟨(q, []), ⟨h, rfl⟩, rfl⟩

theorem eq_emb (C : Set (Q × List Γ)) (h : ∀ c ∈ C, c.2.length = 0) :
    C = emb (Prod.fst '' C) := by
  ext ⟨q, s⟩
  constructor
  · intro hc
    exact ⟨⟨_, hc, rfl⟩, List.eq_nil_of_length_eq_zero (h _ hc)⟩
  · rintro ⟨⟨⟨q', s'⟩, hc, hq⟩, hs⟩
    have h1 := List.eq_nil_of_length_eq_zero (h _ hc)
    simp only at hq hs h1
    subst hq hs h1
    exact hc

theorem stp_len (M : VPA A Q Γ) (C : Set (Q × List Γ)) (a : A) (n : ℕ)
    (h : ∀ c ∈ C, c.2.length ≤ n) : ∀ c ∈ stp M C a, c.2.length ≤ n + 1 := by
  rintro d ⟨c, hc, hd⟩
  have h1 := h c hc
  unfold VPA.next at hd
  split at hd
  · obtain ⟨γ, _, h2⟩ := hd
    rw [h2]; simpa using h1
  · rw [hd.2]; omega
  · rw [hd.2, List.length_tail]; omega

theorem run_len (M : VPA A Q Γ) (w : List A) : ∀ (C : Set (Q × List Γ)) (n : ℕ),
    (∀ c ∈ C, c.2.length ≤ n) → ∀ c ∈ M.run C w, c.2.length ≤ n + w.length := by
  induction w with
  | nil => intro C n h; simpa [run_nil] using h
  | cons a w ih =>
    intro C n h c hc
    rw [run_cons] at hc
    have := ih _ (n + 1) (stp_len M C a n h) c hc
    simp only [List.length_cons]
    omega

theorem stp_len_response (M : VPA A Q Γ) (C : Set (Q × List Γ)) (b : A)
    (hb : M.kind b = .response) (n : ℕ)
    (h : ∀ c ∈ C, c.2.length ≤ n) : ∀ c ∈ stp M C b, c.2.length ≤ n - 1 := by
  rintro d ⟨c, hc, hd⟩
  have h1 := h c hc
  simp only [VPA.next, hb] at hd
  rw [hd.2, List.length_tail]; omega

theorem run_len_response (M : VPA A Q Γ) (b : A) (hb : M.kind b = .response) (k : ℕ) :
    ∀ (C : Set (Q × List Γ)) (n : ℕ), (∀ c ∈ C, c.2.length ≤ n) →
      ∀ c ∈ M.run C (List.replicate k b), c.2.length ≤ n - k := by
  induction k with
  | zero => intro C n h; simpa [run_nil] using h
  | succ k ih =>
    intro C n h c hc
    rw [List.replicate_succ, run_cons] at hc
    have := ih _ (n - 1) (stp_len_response M C b hb n h) c hc
    omega

/-- after enough response letters all stacks are empty -/
theorem run_empty (M : VPA A Q Γ) (b : A) (hb : M.kind b = .response) (w : List A) (k : ℕ)
    (hk : w.length ≤ k) :
    M.run (init M) (w ++ List.replicate k b)
      = emb (Prod.fst '' M.run (init M) (w ++ List.replicate k b)) := by
  apply eq_emb
  intro c hc
  rw [run_append] at hc
  have h0 : ∀ c ∈ init M, c.2.length ≤ 0 := by
    intro c hc; rw [hc.2]; simp
  have := run_len_response M b hb k _ _ (run_len M w _ 0 h0) c hc
  omega

/-- the action of a response letter on sets of states with empty stack -/
def act (M : VPA A Q Γ) (b : A) (P : Set Q) : Set Q :=
  Prod.fst '' stp M (emb P) b

theorem run_emb (M : VPA A Q Γ) (b : A) (hb : M.kind b = .response) (k : ℕ) :
    ∀ P : Set Q, M.run (emb P) (List.replicate k b) = emb ((act M b)^[k] P) := by
  induction k with
  | zero => intro P; rfl
  | succ k ih =>
    intro P
    rw [List.replicate_succ, run_cons, Function.iterate_succ_apply, ← ih]
    congr 1
    apply eq_emb
    intro c hc
    have h0 : ∀ c ∈ (emb P : Set (Q × List Γ)), c.2.length ≤ 0 := by
      intro c hc; rw [hc.2]; simp
    have := stp_len_response M _ b hb 0 h0 c hc
    omega

/-- an iterate of a self-map of a finite type is idempotent -/
theorem exists_iter {T : Type*} [Finite T] (f : T → T) :
    ∃ m, 0 < m ∧ ∀ (j : ℕ) (x : T), f^[m * (j + 1)] x = f^[m] x := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n])
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm h.symm (by omega)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h1 : ∀ n x, f^[a + n + (p + 1)] x = f^[a + n] x := by
    intro n x
    have e : a + n + (p + 1) = (a + p + 1) + n := by omega
    rw [e, Function.iterate_add_apply, ← congrFun h, ← Function.iterate_add_apply]
  have h2 : ∀ t n x, f^[a + n + (p + 1) * t] x = f^[a + n] x := by
    intro t
    induction t with
    | zero => intro n x; simp
    | succ t ih =>
      intro n x
      have e : a + n + (p + 1) * (t + 1) = a + (n + (p + 1) * t) + (p + 1) := by ring
      rw [e, h1, ← add_assoc, ih]
  refine ⟨(p + 1) * (a + 1), by positivity, fun j x => ?_⟩
  have e1 : a ≤ (p + 1) * (a + 1) := by nlinarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le e1
  have e2 : (p + 1) * (a + 1) * (j + 1) = a + n + (p + 1) * ((a + 1) * j) := by
    rw [← hn]; ring
  rw [e2, h2, ← hn]

theorem finite_range_of_factor {α β T : Type*} [Finite T] (f : α → β) (g : α → T)
    (h : ∀ x y, g x = g y → f x = f y) : (Set.range f).Finite := by
  classical
  have : Set.range f ⊆ Set.range (fun t : Set.range g => f t.2.choose) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨g x, x, rfl⟩, ?_⟩
    exact h _ _ (Set.mem_range_self x : g x ∈ Set.range g).choose_spec
  exact (Set.finite_range _).subset this

/-- without response letters the stack is never inspected -/
theorem acc_no_response (M : VPA A Q Γ) (hM : ∀ a, M.kind a ≠ .response) (v : List A) :
    ∀ C D : Set (Q × List Γ), Prod.fst '' C = Prod.fst '' D →
      (Acc M (M.run C v) → Acc M (M.run D v)) := by
  induction v with
  | nil =>
    rintro C D h ⟨c, hc, h1⟩
    have : c.1 ∈ Prod.fst '' D := h ▸ ⟨c, hc, rfl⟩
    obtain ⟨d, hd, e⟩ := this
    exact ⟨d, hd, e ▸ h1⟩
  | cons a v ih =>
    intro C D h
    rw [run_cons, run_cons]
    apply ih
    have key : ∀ C D : Set (Q × List Γ), Prod.fst '' C = Prod.fst '' D →
        Prod.fst '' stp M C a ⊆ Prod.fst '' stp M D a := by
      rintro C D h _ ⟨d, ⟨c, hc, hd⟩, rfl⟩
      have : c.1 ∈ Prod.fst '' D := h ▸ ⟨c, hc, rfl⟩
      obtain ⟨c', hc', e⟩ := this
      cases hk : M.kind a with
      | call =>
        simp only [VPA.next, hk] at hd
        obtain ⟨γ, h1, h2⟩ := hd
        refine ⟨(d.1, γ :: c'.2), ⟨c', hc', ?_⟩, rfl⟩
        simp only [VPA.next, hk]
        exact ⟨γ, by rw [e]; exact h1, rfl⟩
      | internal =>
        simp only [VPA.next, hk] at hd
        refine ⟨(d.1, c'.2), ⟨c', hc', ?_⟩, rfl⟩
        simp only [VPA.next, hk]
        exact ⟨by rw [e]; exact hd.1, rfl⟩
      | response => exact absurd hk (hM a)
    exact Set.Subset.antisymm (key C D h) (key D C h.symm)

section grp
variable {G : Type*} [Group G] (X : Set G)

theorem eval_append (u v : List (X × Bool)) : eval X (u ++ v) = eval X u * eval X v := by
  simp [eval]

theorem eval_replicate (k : ℕ) (b : X × Bool) :
    eval X (List.replicate k b) = (if b.2 then (b.1 : G) else (b.1 : G)⁻¹) ^ k := by
  simp [eval]

theorem eval_cancel (w v : List (X × Bool)) (k : ℕ) (b : X × Bool) :
    eval X (w ++ List.replicate k b ++ (List.replicate k (b.1, !b.2) ++ v)) = eval X (w ++ v) := by
  rw [eval_append, eval_append, eval_append, eval_append, eval_replicate, eval_replicate]
  rcases b with ⟨x, _ | _⟩ <;> simp [mul_assoc]

theorem forward (S : Set G) (M : VPA (X × Bool) Q Γ) [Finite Q]
    (hM : M.accepts = fullPreimage X S) :
    (Set.range (fullPreimage X S).leftQuotient).Finite := by
  have hq : ∀ w v, v ∈ (fullPreimage X S).leftQuotient w ↔ Acc M (M.run (init M) (w ++ v)) := by
    intro w v
    rw [← mem_accepts, hM]; rfl
  by_cases hr : ∃ b, M.kind b = .response
  · obtain ⟨b, hb⟩ := hr
    obtain ⟨m, hm, hiter⟩ := exists_iter (act M b)
    -- the invariant of a word
    let g : List (X × Bool) → Set Q := fun w =>
      (act M b)^[m] (Prod.fst '' M.run (init M) (w ++ List.replicate (m * w.length) b))
    have hg : ∀ (w : List (X × Bool)) (j : ℕ),
        M.run (init M) (w ++ List.replicate (m * (w.length + (j + 1))) b) = emb (g w) := by
      intro w j
      rw [mul_add, List.replicate_add, ← List.append_assoc, run_append,
        run_empty M b hb w _ (Nat.le_mul_of_pos_left _ hm), run_emb M b hb, hiter]
    have hv : ∀ (w v : List (X × Bool)) (j : ℕ), v ∈ (fullPreimage X S).leftQuotient w ↔
        Acc M (M.run (emb (g w))
          (List.replicate (m * (w.length + (j + 1))) (b.1, !b.2) ++ v)) := by
      intro w v j
      rw [← hg w j, ← run_append, ← mem_accepts, hM]
      change eval X (w ++ v) ∈ S ↔ eval X _ ∈ S
      rw [eval_cancel]
    apply finite_range_of_factor _ g
    intro w w' h
    ext v
    rw [hv w v w'.length, hv w' v w.length, h]
    have e : w.length + (w'.length + 1) = w'.length + (w.length + 1) := by omega
    rw [e]
  · push Not at hr
    apply finite_range_of_factor _ (fun w => Prod.fst '' M.run (init M) w)
    intro w w' h
    ext v
    rw [hq, hq, run_append, run_append]
    exact ⟨acc_no_response M hr v _ _ h, acc_no_response M hr v _ _ h.symm⟩

end grp

/-- a finite automaton is a visibly pushdown automaton with internal letters only -/
theorem backward (L : Language A) (hL : L.IsRegular) : IsVisiblyPushdown L := by
  obtain ⟨σ, hσ, D, rfl⟩ := hL
  let M : VPA A σ Unit :=
    { kind := fun _ => .internal
      start := {D.start}
      accept := D.accept
      onCall := fun _ _ => ∅
      onInternal := fun q a => {D.step q a}
      onResponse := fun _ _ _ => ∅ }
  refine ⟨σ, Unit, inferInstance, inferInstance, M, ?_⟩
  have h : ∀ (w : List A) (q : σ), M.run {(q, [])} w = {(D.evalFrom q w, [])} := by
    intro w
    induction w with
    | nil => intro q; rfl
    | cons a w ih =>
      intro q
      rw [run_cons]
      have : stp M {(q, [])} a = {(D.step q a, [])} := by
        ext ⟨p, s⟩
        simp [stp, VPA.next, M]
      rw [this, ih]; rfl
  have h0 : init M = {(D.start, [])} := by
    ext ⟨p, s⟩
    simp [init, M]
  ext w
  rw [mem_accepts, h0, h]
  simp [Acc, M, DFA.mem_accepts, DFA.eval]

end OMA.P_arxiv_2604_22375_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375_c2.main := by
  intro G _ X _ _ S
  constructor
  · rintro ⟨Q, Γ, _, _, M, hM⟩
    rw [Language.isRegular_iff_finite_range_leftQuotient]
    exact OMA.P_arxiv_2604_22375_c2.forward X S M hM
  · exact OMA.P_arxiv_2604_22375_c2.backward _
