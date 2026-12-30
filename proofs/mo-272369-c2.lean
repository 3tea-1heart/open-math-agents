import OMAStatements.S_mo_272369_c2

namespace OMA.P_mo_272369_c2
open Finset

/-- partial injective -/
def PI {α β : Type*} (f : α → Option β) : Prop := ∀ a a' d, f a = some d → f a' = some d → a = a'

/-- number of empty rows -/
def nn {α β : Type*} [Fintype α] [DecidableEq β] (f : α → Option β) : ℕ := ∑ a, if f a = none then 1 else 0

/-- below the diagonal -/
def Bd {k N : ℕ} (f : Fin k → Option (Fin N)) : Prop := ∀ a d, f a = some d → (d : ℕ) ≤ a

/-- used columns -/
def U {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → Option β) : Finset β :=
  univ.filter fun d => ∃ a, f a = some d

theorem U_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → Option β) (hf : PI f) :
    (U f).card + nn f = Fintype.card α := by
  classical
  have h1 : (U f).card = (univ.filter fun a => ¬ f a = none).card := by
    symm
    refine Finset.card_bij (fun a ha => (f a).get (Option.isSome_iff_ne_none.2 (by simpa using ha))) ?_ ?_ ?_
    · intro a ha
      simp only [U, mem_filter, mem_univ, true_and]
      exact ⟨a, by simp⟩
    · intro a ha b hb h
      have ha' : (f a).isSome = true := Option.isSome_iff_ne_none.2 (by simpa using ha)
      refine hf a b ((f a).get ha') (Option.some_get ha').symm ?_
      rw [h]; simp
    · intro d hd
      simp only [U, mem_filter, mem_univ, true_and] at hd
      obtain ⟨a, ha⟩ := hd
      exact ⟨a, by simp [ha], by simp [ha]⟩
  have h2 : nn f = (univ.filter fun a => f a = none).card := by
    simp [nn]
  rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not]
  simp

open Classical in
/-- placements with m empty rows -/
noncomputable def G (k N m : ℕ) : Finset (Fin k → Option (Fin N)) :=
  univ.filter fun f => PI f ∧ Bd f ∧ nn f = m

theorem nn_snoc {k N : ℕ} (f : Fin k → Option (Fin N)) (o : Option (Fin N)) :
    nn (Fin.snoc f o : Fin (k+1) → Option (Fin N)) = nn f + if o = none then 1 else 0 := by
  simp [nn, Fin.sum_univ_castSucc, -Finset.sum_boole]

theorem Bd_snoc {k N : ℕ} (f : Fin k → Option (Fin N)) (o : Option (Fin N)) :
    Bd (Fin.snoc f o : Fin (k+1) → Option (Fin N)) ↔ Bd f ∧ ∀ d, o = some d → (d : ℕ) ≤ k := by
  simp [Bd, Fin.forall_fin_succ']

theorem PI_snoc {k N : ℕ} (f : Fin k → Option (Fin N)) (o : Option (Fin N)) :
    PI (Fin.snoc f o : Fin (k+1) → Option (Fin N)) ↔ PI f ∧ ∀ d, o = some d → d ∉ U f := by
  constructor
  · intro h
    refine ⟨fun a a' d h1 h2 => ?_, fun d hd hU => ?_⟩
    · have := h a.castSucc a'.castSucc d (by simpa using h1) (by simpa using h2)
      exact Fin.castSucc_injective _ this
    · simp only [U, mem_filter, mem_univ, true_and] at hU
      obtain ⟨a, ha⟩ := hU
      have := h a.castSucc (Fin.last k) d (by simpa using ha) (by simpa using hd)
      exact absurd this (Fin.castSucc_lt_last a).ne
  · rintro ⟨h1, h2⟩ a a' d
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun a' => ?_) a'
    · simp
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      intro h3 h4
      exact absurd (by simp only [U, mem_filter, mem_univ, true_and]; exact ⟨a', h4⟩) (h2 d h3)
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      intro h4 h3
      exact absurd (by simp only [U, mem_filter, mem_univ, true_and]; exact ⟨a, h4⟩) (h2 d h3)
    · simp only [Fin.snoc_castSucc]
      intro h3 h4
      rw [h1 a a' d h3 h4]

theorem free_count {k N : ℕ} (hk : k + 1 ≤ N) (f : Fin k → Option (Fin N)) (hf : PI f) (hb : Bd f) :
    (univ.filter fun d : Fin N => (d : ℕ) ≤ k ∧ d ∉ U f).card = nn f + 1 := by
  have h1 := U_card f hf
  have hs : U f ⊆ Finset.Iic (⟨k, hk⟩ : Fin N) := by
    intro d hd
    simp only [U, mem_filter, mem_univ, true_and] at hd
    obtain ⟨a, ha⟩ := hd
    have := hb a d ha
    simp only [mem_Iic, Fin.le_def]
    omega
  have h2 : (univ.filter fun d : Fin N => (d : ℕ) ≤ k ∧ d ∉ U f) = Finset.Iic (⟨k, hk⟩ : Fin N) \ U f := by
    ext d; simp [Fin.le_def]
  rw [h2, Finset.card_sdiff_of_subset hs, Fin.card_Iic]
  simp at h1 ⊢
  omega

theorem G_card (N : ℕ) : ∀ k, k ≤ N → ∀ m, (G k N m).card = Nat.stirlingSecond (k + 1) (m + 1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ m
    have : ∀ f : Fin 0 → Option (Fin N), PI f ∧ Bd f ∧ nn f = m ↔ m = 0 := by
      intro f; simp [PI, Bd, nn, eq_comm]
    simp only [G, this]
    rcases m with _ | m
    · simp [Nat.stirlingSecond]
    · simp [Nat.stirlingSecond]
  | succ k ih =>
    intro hk m
    have ih' := ih (by omega)
    have h1 : (G (k+1) N m).card = ∑ f : Fin k → Option (Fin N), ∑ o : Option (Fin N),
        if PI (Fin.snoc f o : Fin (k+1) → Option (Fin N)) ∧ Bd (Fin.snoc f o : Fin (k+1) → Option (Fin N)) ∧
          nn (Fin.snoc f o : Fin (k+1) → Option (Fin N)) = m then 1 else 0 := by
      rw [G, Finset.card_filter, ← Equiv.sum_comp (Fin.snocEquiv fun _ => Option (Fin N)),
        Fintype.sum_prod_type_right]
      rfl
    have h2 : ∀ f : Fin k → Option (Fin N), (∑ o : Option (Fin N),
        if PI (Fin.snoc f o : Fin (k+1) → Option (Fin N)) ∧ Bd (Fin.snoc f o : Fin (k+1) → Option (Fin N)) ∧
          nn (Fin.snoc f o : Fin (k+1) → Option (Fin N)) = m then 1 else 0) =
        (if PI f ∧ Bd f ∧ nn f + 1 = m then 1 else 0) +
          (m + 1) * (if PI f ∧ Bd f ∧ nn f = m then 1 else 0) := by
      intro f
      rw [Fintype.sum_option]
      congr 1
      · simp [PI_snoc, Bd_snoc, nn_snoc]
      · by_cases hg : PI f ∧ Bd f ∧ nn f = m
        · have := free_count hk f hg.1 hg.2.1
          rw [Finset.card_filter, hg.2.2] at this
          rw [if_pos hg, mul_one, ← this]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp [PI_snoc, Bd_snoc, nn_snoc, hg.1, hg.2.1, hg.2.2, and_comm]
        · rw [if_neg hg, mul_zero]
          refine Finset.sum_eq_zero fun d _ => if_neg ?_
          simp only [PI_snoc, Bd_snoc, nn_snoc]
          rintro ⟨h3, h4, h5⟩
          exact hg ⟨h3.1, h4.1, by simpa using h5⟩
    rw [h1, Finset.sum_congr rfl fun f _ => h2 f, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.card_filter, ← Finset.card_filter]
    have h3 : (univ.filter fun f : Fin k → Option (Fin N) => PI f ∧ Bd f ∧ nn f = m).card =
      Nat.stirlingSecond (k + 1) (m + 1) := ih' m
    rw [h3, Nat.stirlingSecond_succ_succ (k+1) m]
    rcases m with _ | m
    · simp
    · have h4 : (univ.filter fun f : Fin k → Option (Fin N) => PI f ∧ Bd f ∧ nn f + 1 = m + 1).card =
        Nat.stirlingSecond (k + 1) (m + 1) := by simpa [G] using ih' m
      rw [h4]; ring

theorem fiber {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (hAD : Fintype.card A = Fintype.card D) (hBC : Fintype.card B = Fintype.card C)
    (f : A → Option D) (g : B → Option C) (hf : PI f) (hg : PI g) :
    Nat.card {σ : A ⊕ B ≃ C ⊕ D // (∀ a d, σ (.inl a) = .inr d ↔ f a = some d) ∧
      (∀ b c, σ (.inr b) = .inl c ↔ g b = some c)} =
    Nat.card (({a // f a = none} ↪ {c // ∀ b, g b ≠ some c}) ×
      ({b // g b = none} ↪ {d // ∀ a, f a ≠ some d})) := by
  symm
  have hcard : Fintype.card (A ⊕ B) = Fintype.card (C ⊕ D) := by
    simp [hAD, hBC, add_comm]
  let F : (({a // f a = none} ↪ {c // ∀ b, g b ≠ some c}) ×
      ({b // g b = none} ↪ {d // ∀ a, f a ≠ some d})) → A ⊕ B → C ⊕ D := fun p x =>
    match x with
    | .inl a => if h : f a = none then .inl (p.1 ⟨a, h⟩).1 else .inr ((f a).get (Option.isSome_iff_ne_none.2 h))
    | .inr b => if h : g b = none then .inr (p.2 ⟨b, h⟩).1 else .inl ((g b).get (Option.isSome_iff_ne_none.2 h))
  have F1 : ∀ p a (h : f a = none), F p (.inl a) = .inl (p.1 ⟨a, h⟩).1 := fun p a h => by simp [F, h]
  have F2 : ∀ p a d (h : f a = some d), F p (.inl a) = .inr d := fun p a d h => by simp [F, h]
  have F3 : ∀ p a (h : g a = none), F p (.inr a) = .inr (p.2 ⟨a, h⟩).1 := fun p a h => by simp [F, h]
  have F4 : ∀ p a d (h : g a = some d), F p (.inr a) = .inl d := fun p a d h => by simp [F, h]
  have Finj : ∀ p, Function.Injective (F p) := by
    rintro p (a | b) (a' | b') h
    · rcases ha : f a with _ | d <;> rcases ha' : f a' with _ | d'
      · rw [F1 p a ha, F1 p a' ha'] at h
        have := p.1.injective (Subtype.ext (Sum.inl.inj h))
        simpa using this
      · rw [F1 p a ha, F2 p a' d' ha'] at h; cases h
      · rw [F2 p a d ha, F1 p a' ha'] at h; cases h
      · rw [F2 p a d ha, F2 p a' d' ha'] at h
        cases h; rw [hf _ _ _ ha ha']
    · rcases ha : f a with _ | d <;> rcases ha' : g b' with _ | d'
      · rw [F1 p a ha, F3 p b' ha'] at h; cases h
      · rw [F1 p a ha, F4 p b' d' ha'] at h
        exact absurd ha' ((Sum.inl.inj h) ▸ (p.1 ⟨a, ha⟩).2 b')
      · rw [F2 p a d ha, F3 p b' ha'] at h
        exact absurd ha ((Sum.inr.inj h) ▸ (p.2 ⟨b', ha'⟩).2 a)
      · rw [F2 p a d ha, F4 p b' d' ha'] at h; cases h
    · rcases ha : g b with _ | d <;> rcases ha' : f a' with _ | d'
      · rw [F3 p b ha, F1 p a' ha'] at h; cases h
      · rw [F3 p b ha, F2 p a' d' ha'] at h
        exact absurd ha' ((Sum.inr.inj h) ▸ (p.2 ⟨b, ha⟩).2 a')
      · rw [F4 p b d ha, F1 p a' ha'] at h
        exact absurd ha ((Sum.inl.inj h) ▸ (p.1 ⟨a', ha'⟩).2 b)
      · rw [F4 p b d ha, F2 p a' d' ha'] at h; cases h
    · rcases ha : g b with _ | d <;> rcases ha' : g b' with _ | d'
      · rw [F3 p b ha, F3 p b' ha'] at h
        have := p.2.injective (Subtype.ext (Sum.inr.inj h))
        simpa using this
      · rw [F3 p b ha, F4 p b' d' ha'] at h; cases h
      · rw [F4 p b d ha, F3 p b' ha'] at h; cases h
      · rw [F4 p b d ha, F4 p b' d' ha'] at h
        cases h; rw [hg _ _ _ ha ha']
  refine Nat.card_eq_of_bijective (f := fun p =>
    ⟨Equiv.ofBijective (F p) ((Fintype.bijective_iff_injective_and_card _).2 ⟨Finj p, hcard⟩), ?_, ?_⟩) ⟨?_, ?_⟩
  · intro a d
    rw [Equiv.ofBijective_apply]
    rcases ha : f a with _ | d'
    · rw [F1 p a ha]; simp
    · rw [F2 p a d' ha]; simp
  · intro a d
    rw [Equiv.ofBijective_apply]
    rcases ha : g a with _ | d'
    · rw [F3 p a ha]; simp
    · rw [F4 p a d' ha]; simp
  · intro p q h
    have h' : F p = F q := by
      have := congrArg (fun s => (s.1 : A ⊕ B → C ⊕ D)) h
      simpa using this
    refine Prod.ext ?_ ?_
    · ext ⟨a, ha⟩
      have := congrFun h' (.inl a)
      rw [F1 p a ha, F1 q a ha] at this
      exact Sum.inl.inj this
    · ext ⟨a, ha⟩
      have := congrFun h' (.inr a)
      rw [F3 p a ha, F3 q a ha] at this
      exact Sum.inr.inj this
  · rintro ⟨σ, h1, h2⟩
    have e1 : ∀ a : {a // f a = none}, ∃ c : {c // ∀ b, g b ≠ some c}, σ (.inl a.1) = .inl c.1 := by
      rintro ⟨a, ha⟩
      rcases hs : σ (.inl a) with c | d
      · refine ⟨⟨c, fun b hb => ?_⟩, rfl⟩
        have := σ.injective (hs.trans ((h2 b c).2 hb).symm)
        cases this
      · rw [h1] at hs; rw [ha] at hs; cases hs
    have e2 : ∀ a : {a // g a = none}, ∃ c : {c // ∀ b, f b ≠ some c}, σ (.inr a.1) = .inr c.1 := by
      rintro ⟨a, ha⟩
      rcases hs : σ (.inr a) with c | d
      · rw [h2] at hs; rw [ha] at hs; cases hs
      · refine ⟨⟨d, fun b hb => ?_⟩, rfl⟩
        have := σ.injective (hs.trans ((h1 b d).2 hb).symm)
        cases this
    choose u hu using e1
    choose v hv using e2
    refine ⟨(⟨u, fun x y h => ?_⟩, ⟨v, fun x y h => ?_⟩), ?_⟩
    · have := σ.injective ((hu x).trans ((congrArg (fun z => (Sum.inl z.1 : C ⊕ D)) h).trans (hu y).symm))
      exact Subtype.ext (Sum.inl.inj this)
    · have := σ.injective ((hv x).trans ((congrArg (fun z => (Sum.inr z.1 : C ⊕ D)) h).trans (hv y).symm))
      exact Subtype.ext (Sum.inr.inj this)
    · apply Subtype.ext
      apply Equiv.ext
      rintro (a | b)
      · rw [Equiv.ofBijective_apply]
        rcases ha : f a with _ | d
        · rw [F1 _ a ha, hu ⟨a, ha⟩]; rfl
        · rw [F2 _ a d ha, (h1 a d).2 ha]
      · rw [Equiv.ofBijective_apply]
        rcases ha : g b with _ | d
        · rw [F3 _ b ha, hv ⟨b, ha⟩]; rfl
        · rw [F4 _ b d ha, (h2 b d).2 ha]

theorem fiber_value {k n : ℕ} (f : Fin k → Option (Fin k)) (g : Fin n → Option (Fin n))
    (hf : PI f) (hg : PI g) :
    Nat.card (({a // f a = none} ↪ {c // ∀ b, g b ≠ some c}) ×
      ({b // g b = none} ↪ {d // ∀ a, f a ≠ some d})) =
    if nn f = nn g then (Nat.factorial (nn f)) ^ 2 else 0 := by
  have h1 : ∀ {k : ℕ} (f : Fin k → Option (Fin k)), Fintype.card {a // f a = none} = nn f := by
    intro k f
    rw [Fintype.card_subtype]; simp [nn]
  have h2 : ∀ {k : ℕ} (f : Fin k → Option (Fin k)), PI f →
      Fintype.card {d // ∀ a, f a ≠ some d} = nn f := by
    intro k f hf
    have h := U_card f hf
    have h3 : (univ.filter fun d => ∀ a, f a ≠ some d) = (U f)ᶜ := by
      ext d; simp [U]
    rw [Fintype.card_subtype, h3, Finset.card_compl]
    omega
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_embedding_eq, h1, h1, h2 f hf, h2 g hg]
  split_ifs with h
  · rw [h, Nat.descFactorial_self, sq]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h, mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h, zero_mul]

def Gd {k n : ℕ} (σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k) : Prop :=
  (∀ a d, σ (.inl a) = .inr d → (d : ℕ) ≤ a) ∧ (∀ b c, σ (.inr b) = .inl c → (c : ℕ) ≤ b)

def Ph {k n : ℕ} (σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k) :
    (Fin k → Option (Fin k)) × (Fin n → Option (Fin n)) :=
  (fun a => (σ (.inl a)).getRight?, fun b => (σ (.inr b)).getLeft?)

theorem Ph_eq {k n : ℕ} (σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k) (f : Fin k → Option (Fin k))
    (g : Fin n → Option (Fin n)) : Ph σ = (f, g) ↔
    (∀ a d, σ (.inl a) = .inr d ↔ f a = some d) ∧ (∀ b c, σ (.inr b) = .inl c ↔ g b = some c) := by
  simp only [Ph, Prod.mk.injEq, funext_iff]
  refine and_congr (forall_congr' fun a => ?_) (forall_congr' fun b => ?_)
  · rw [Option.ext_iff]
    exact forall_congr' fun d => by rw [Sum.getRight?_eq_some_iff]
  · rw [Option.ext_iff]
    exact forall_congr' fun d => by rw [Sum.getLeft?_eq_some_iff]

theorem nn_le {k N : ℕ} (f : Fin k → Option (Fin N)) (hf : PI f) : nn f ≤ k := by
  have := U_card f hf
  simp at this; omega

theorem count (n k : ℕ) [DecidablePred (Gd (k := k) (n := n))] :
    (univ.filter fun σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k => Gd σ).card =
    ∑ m ∈ Finset.range (min n k + 1), (Nat.factorial m) ^ 2 * (G n n m).card * (G k k m).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Ph) (t := univ) (by simp)]
  have key : ∀ p : (Fin k → Option (Fin k)) × (Fin n → Option (Fin n)),
      ((univ.filter fun σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k => Gd σ).filter fun σ => Ph σ = p).card =
      ∑ m ∈ Finset.range (min n k + 1), (Nat.factorial m) ^ 2 *
        ((if p.2 ∈ G n n m then 1 else 0) * (if p.1 ∈ G k k m then 1 else 0)) := by
    rintro ⟨f, g⟩
    rw [Finset.filter_filter]
    by_cases h : (PI f ∧ Bd f) ∧ (PI g ∧ Bd g)
    · obtain ⟨⟨hf, hf'⟩, hg, hg'⟩ := h
      have e1 : (univ.filter fun σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k => Gd σ ∧ Ph σ = (f, g)) =
          univ.filter fun σ => (∀ a d, σ (.inl a) = .inr d ↔ f a = some d) ∧
            (∀ b c, σ (.inr b) = .inl c ↔ g b = some c) := by
        refine Finset.filter_congr fun σ _ => ?_
        rw [Ph_eq]
        refine ⟨fun h => h.2, fun h => ⟨⟨fun a d had => hf' a d ((h.1 a d).1 had),
          fun b c hbc => hg' b c ((h.2 b c).1 hbc)⟩, h⟩⟩
      rw [e1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, fiber (by simp) (by simp) f g hf hg,
        fiber_value f g hf hg]
      have e2 : ∀ m, f ∈ G k k m ↔ nn f = m := fun m => by simp [G, hf, hf']
      have e3 : ∀ m, g ∈ G n n m ↔ nn g = m := fun m => by simp [G, hg, hg']
      simp only [e2, e3]
      split_ifs with h
      · rw [Finset.sum_eq_single (nn f)]
        · simp [h]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hb
          have := nn_le f hf
          have := nn_le g hg
          simp at hb; omega
      · symm
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : nn f = m
        · have : ¬ nn g = m := fun h2 => h (h1.trans h2.symm)
          simp [this]
        · simp [h1]
    · have e1 : (univ.filter fun σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k => Gd σ ∧ Ph σ = (f, g)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun σ _ => ?_
        rw [Ph_eq]
        rintro ⟨h1, h2, h3⟩
        refine h ⟨⟨fun a a' d ha ha' => ?_, fun a d ha => h1.1 a d ((h2 a d).2 ha)⟩,
          fun a a' d ha ha' => ?_, fun a d ha => h1.2 a d ((h3 a d).2 ha)⟩
        · exact Sum.inl.inj (σ.injective (((h2 a d).2 ha).trans ((h2 a' d).2 ha').symm))
        · exact Sum.inr.inj (σ.injective (((h3 a d).2 ha).trans ((h3 a' d).2 ha').symm))
      rw [e1, Finset.card_empty]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases h1 : f ∈ G k k m
      · have : g ∉ G n n m := fun h2 => by
          simp only [G, mem_filter, mem_univ, true_and] at h1 h2
          exact h ⟨⟨h1.1, h1.2.1⟩, h2.1, h2.2.1⟩
        simp [this]
      · simp [h1]
  rw [Finset.sum_congr rfl fun p _ => key p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type_right, mul_assoc]
  congr 1
  refine (Finset.sum_mul_sum univ univ (fun y => if y ∈ G n n m then 1 else 0)
    (fun x => if x ∈ G k k m then 1 else 0)).symm.trans ?_
  simp

def e1 (n k : ℕ) : Fin (n + k) ≃ Fin k ⊕ Fin n :=
  (((Equiv.sumCongr (Equiv.refl (Fin k)) Fin.revPerm).trans finSumFinEquiv).trans
    (finCongr (add_comm k n))).symm

def e2 (n k : ℕ) : Fin (n + k) ≃ Fin n ⊕ Fin k :=
  ((Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin k))).trans finSumFinEquiv).symm

theorem e1l (n k : ℕ) (a : Fin k) : (((e1 n k).symm (.inl a) : Fin (n + k)) : ℕ) = a := by
  simp [e1]
theorem e1r (n k : ℕ) (a : Fin n) : (((e1 n k).symm (.inr a) : Fin (n + k)) : ℕ) = k + (n - (a + 1)) := by
  simp [e1, Fin.val_rev, add_comm]
theorem e2l (n k : ℕ) (a : Fin n) : (((e2 n k).symm (.inl a) : Fin (n + k)) : ℕ) = n - (a + 1) := by
  simp [e2]
theorem e2r (n k : ℕ) (a : Fin k) : (((e2 n k).symm (.inr a) : Fin (n + k)) : ℕ) = n + a := by
  simp [e2]

theorem transport (n k : ℕ) (π : Equiv.Perm (Fin (n + k))) :
    π ∈ OMA.S_mo_272369_c2.B n k ↔ Gd (Equiv.equivCongr (e1 n k) (e2 n k) π) := by
  have hs : ∀ x y, Equiv.equivCongr (e1 n k) (e2 n k) π x = y ↔ π ((e1 n k).symm x) = (e2 n k).symm y := by
    intro x y
    rw [Equiv.equivCongr_apply_apply, ← Equiv.eq_symm_apply]
  simp only [OMA.S_mo_272369_c2.B, mem_filter, mem_univ, true_and, Gd, hs]
  constructor
  · intro h
    refine ⟨fun a d had => ?_, fun b c hbc => ?_⟩
    · have := h ((e1 n k).symm (.inl a))
      rw [had, e1l, e2r] at this
      omega
    · have := h ((e1 n k).symm (.inr b))
      rw [hbc, e1r, e2l] at this
      omega
  · rintro ⟨h1, h2⟩ j
    obtain ⟨x, rfl⟩ := (e1 n k).symm.surjective j
    obtain ⟨y, hy⟩ := (e2 n k).symm.surjective (π ((e1 n k).symm x))
    rw [← hy]
    rcases x with a | b <;> rcases y with c | d
    · rw [e1l, e2l]; omega
    · have := h1 a d hy.symm
      rw [e1l, e2r]; omega
    · have := h2 b c hy.symm
      rw [e1r, e2l]; omega
    · rw [e1r, e2r]; omega

end OMA.P_mo_272369_c2

theorem OMA.solution : type_of% @OMA.S_mo_272369_c2.main := by
  classical
  intro n k
  have h : (OMA.S_mo_272369_c2.B n k).card =
      (Finset.univ.filter fun σ : Fin k ⊕ Fin n ≃ Fin n ⊕ Fin k => OMA.P_mo_272369_c2.Gd σ).card := by
    refine Finset.card_equiv (Equiv.equivCongr (OMA.P_mo_272369_c2.e1 n k) (OMA.P_mo_272369_c2.e2 n k)) ?_
    intro π
    rw [OMA.P_mo_272369_c2.transport]
    simp
  rw [h, OMA.P_mo_272369_c2.count]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [OMA.P_mo_272369_c2.G_card n n le_rfl, OMA.P_mo_272369_c2.G_card k k le_rfl]
