import OMAStatements.S_mo_365877

open OMA.S_mo_365877

namespace OMA.Mo365877

/-! ## Basic syntactic and semantic lemmas -/

lemma vars_finite {A : Type} : ∀ p : Formula A, (freeVars p).Finite
  | .equal x y => by simp [freeVars]
  | .rel _ xs => by
    change ({x | x ∈ xs} : Set A).Finite
    exact xs.finite_toSet
  | .not p => vars_finite p
  | .and p q => (vars_finite p).union (vars_finite q)
  | .existsBlock u p => (vars_finite p).sdiff
  | .subst f p => (vars_finite p).image f.map

lemma sat_congr {A : Type} (M : Structure A) :
    ∀ (p : Formula A) (v w : A → A), (∀ x ∈ freeVars p, v x = w x) → (Satisfies M p v ↔ Satisfies M p w)
  | .equal x y, v, w, h => by
    simp only [Satisfies, freeVars, Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rw [h x (Or.inl rfl), h y (Or.inr rfl)]
  | .rel r xs, v, w, h => by
    simp only [Satisfies, freeVars, Set.mem_ofPred_eq] at *
    have hmap : xs.map v = xs.map w := List.map_congr_left h
    rw [hmap]
  | .not p, v, w, h => by
    simp only [Satisfies]
    exact not_congr (sat_congr M p v w h)
  | .and p q, v, w, h => by
    simp only [Satisfies, freeVars, Set.mem_union] at *
    exact and_congr
      (sat_congr M p v w (fun x hx => h x (Or.inl hx)))
      (sat_congr M q v w (fun x hx => h x (Or.inr hx)))
  | .existsBlock u p, v, w, h => by
    simp only [Satisfies, freeVars, Set.mem_sdiff] at *
    constructor
    · rintro ⟨v', hv', hval, hsat⟩
      classical
      let w' : A → A := fun x => if x ∈ u.val then v' x else w x
      refine ⟨w', fun x hx => if_neg hx, ?_, ?_⟩
      · intro a ha
        simp only [w', if_pos ha]
        exact hval a ha
      · refine (sat_congr M p v' w' ?_).mp hsat
        intro x hx
        by_cases hxu : x ∈ u.val
        · simp [w', hxu]
        · simp only [w', if_neg hxu, hv' x hxu]
          exact h x ⟨hx, hxu⟩
    · rintro ⟨w', hw', hval, hsat⟩
      classical
      let v' : A → A := fun x => if x ∈ u.val then w' x else v x
      refine ⟨v', fun x hx => if_neg hx, ?_, ?_⟩
      · intro a ha
        simp only [v', if_pos ha]
        exact hval a ha
      · refine (sat_congr M p w' v' ?_).mp hsat
        intro x hx
        by_cases hxu : x ∈ u.val
        · simp [v', hxu]
        · simp only [v', if_neg hxu, hw' x hxu]
          exact (h x ⟨hx, hxu⟩).symm
  | .subst f p, v, w, h => by
    simp only [Satisfies, freeVars, Set.mem_image] at *
    refine sat_congr M p (v ∘ f.map) (w ∘ f.map) ?_
    intro x hx
    exact h (f.map x) ⟨x, hx, rfl⟩

lemma sat_closed_iff {A : Type} (M : Structure A) (p : Formula A) (hc : IsSentence p) (v : A → A) :
    Satisfies M p v ↔ Eval M p :=
  sat_congr M p v id (fun x hx => by simp [IsSentence] at hc; rw [hc] at hx; exact hx.elim)

lemma valid_closed {A : Type} (M : Structure A) (p : Formula A) (hc : IsSentence p) (v : A → A) :
    InCarrier M (freeVars p) v :=
  fun x hx => by simp [IsSentence] at hc; rw [hc] at hx; exact hx.elim

lemma valid_mono {A : Type} {M N : Structure A} {s t : Set A} {v : A → A}
    (hdom : M.carrier ⊆ N.carrier) (hst : t ⊆ s) (hv : InCarrier M s v) : InCarrier N t v :=
  fun a ha => hdom (hv a (hst ha))

lemma agrees_mono_depth {A : Type} {n m : ℕ} {M N : Structure A}
    (hnm : n ≤ m) (h : ElemAgree m M N) : ElemAgree n M N :=
  fun p hp v hv => h p (le_trans hp hnm) v hv

lemma agrees_symm_of_sub {A : Type} {n : ℕ} {M N P : Structure A}
    (hdom : M.carrier ⊆ N.carrier) (h1 : ElemAgree n M P) (h2 : ElemAgree n N P) : ElemAgree n M N :=
  fun p hp v hv => (h1 p hp v hv).trans (h2 p hp v (valid_mono hdom subset_rfl hv)).symm

lemma agrees_max {A : Type} {n m : ℕ} {M N : Structure A}
    (h1 : ElemAgree n M N) (h2 : ElemAgree m M N) : ElemAgree (max n m) M N := by
  intro p hp v hv
  by_cases h : n ≤ m
  · exact h2 p (by rwa [max_eq_right h] at hp) v hv
  · exact h1 p (by rwa [max_eq_left (le_of_not_ge h)] at hp) v hv

lemma agrees_of_models {A : Type} {n : ℕ} {M N : Structure A}
    (hpres : ∀ p : Formula A, qDepth p ≤ n → freeVars p ⊆ M.carrier → Eval M p → Eval N p) :
    ElemAgree n M N := by
  intro p hp v hv
  have hfin : (freeVars p).Finite := vars_finite p
  classical
  let f : Renamer A := {
    map := fun x => if x ∈ freeVars p then v x else x
    finite_support := hfin.subset (fun x hx => by
      by_contra hxn
      simp [hxn] at hx)
  }
  have hfvars : freeVars (.subst f p) ⊆ M.carrier := by
    rintro y ⟨x, hx, rfl⟩
    simp only [f, if_pos hx]
    exact hv x hx
  have hfdep : qDepth (.subst f p) ≤ n := hp
  have hM : Eval M (.subst f p) ↔ Satisfies M p v := by
    simp only [Eval, Satisfies]
    refine sat_congr M p (id ∘ f.map) v ?_
    intro x hx
    simp [f, hx]
  have hN : Eval N (.subst f p) ↔ Satisfies N p v := by
    simp only [Eval, Satisfies]
    refine sat_congr N p (id ∘ f.map) v ?_
    intro x hx
    simp [f, hx]
  constructor
  · intro hpM
    exact hN.mp (hpres (.subst f p) hfdep hfvars (hM.mpr hpM))
  · intro hpN
    by_contra hpM
    have hnegM : Eval M (.not (.subst f p)) := fun h => hpM (hM.mp h)
    have hnegN : Eval N (.not (.subst f p)) :=
      hpres (.not (.subst f p)) hfdep hfvars hnegM
    exact hnegN (hN.mpr hpN)

lemma agrees_succ_of_ex {B : Type} {n : ℕ} {M N P : Structure B}
    (hMN : M.carrier ⊆ N.carrier) (hNP : N.carrier ⊆ P.carrier)
    (h1 : ElemAgree (n + 1) M P) (h2 : ElemAgree n N P) :
    ElemAgree (n + 1) M N := by
  have h1n : ElemAgree n M P := agrees_mono_depth (Nat.le_succ n) h1
  have hbase : ElemAgree n M N := agrees_symm_of_sub hMN h1n h2
  have hstep : ∀ p : Formula B, qDepth p ≤ n + 1 → ∀ v, InCarrier M (freeVars p) v →
      (Satisfies M p v ↔ Satisfies N p v) := by
    intro p
    induction p with
    | equal x y => intro _ v hv; exact hbase (.equal x y) (Nat.zero_le n) v hv
    | rel r xs => intro _ v hv; exact hbase (.rel r xs) (Nat.zero_le n) v hv
    | not p ih =>
      intro hp v hv
      exact not_congr (ih hp v hv)
    | and p q ihp ihq =>
      intro hp v hv
      simp only [qDepth, max_le_iff] at hp
      exact and_congr
        (ihp hp.1 v (valid_mono subset_rfl Set.subset_union_left hv))
        (ihq hp.2 v (valid_mono subset_rfl Set.subset_union_right hv))
    | subst f p ih =>
      intro hp v hv
      refine ih hp (v ∘ f.map) ?_
      intro x hx
      exact hv (f.map x) ⟨x, hx, rfl⟩
    | existsBlock u p _ =>
      intro hp v hv
      simp only [qDepth, Nat.add_le_add_iff_right] at hp
      constructor
      · rintro ⟨w, hw, hval, hsat⟩
        have hwp : InCarrier M (freeVars p) w := by
          intro x hx
          by_cases hxu : x ∈ u.val
          · exact hval x hxu
          · rw [hw x hxu]
            exact hv x ⟨hx, hxu⟩
        exact ⟨w, hw, valid_mono hMN subset_rfl hval, (hbase p hp w hwp).mp hsat⟩
      · rintro ⟨w, hw, hval, hsat⟩
        have hwp : InCarrier N (freeVars p) w := by
          intro x hx
          by_cases hxu : x ∈ u.val
          · exact hval x hxu
          · rw [hw x hxu]
            exact hMN (hv x ⟨hx, hxu⟩)
        have hsatP : Satisfies P p w := (h2 p hp w hwp).mp hsat
        have hexP : Satisfies P (.existsBlock u p) v := ⟨w, hw, valid_mono hNP subset_rfl hval, hsatP⟩
        exact (h1 (.existsBlock u p) (Nat.add_le_add_right hp 1) v hv).mpr hexP
  exact hstep

/-! ## Existential closure and tautology -/

def exClose {A : Type} (p : Formula A) : Formula A :=
  .existsBlock ⟨freeVars p, vars_finite p⟩ p

lemma closed_exClose {A : Type} (p : Formula A) : IsSentence (exClose p) := by
  simp [exClose, IsSentence, freeVars]

lemma depth_exClose {A : Type} (p : Formula A) : qDepth (exClose p) = qDepth p + 1 := rfl

lemma holds_exClose_of_holds {A : Type} (M : Structure A) (p : Formula A)
    (hv : freeVars p ⊆ M.carrier) (hp : Eval M p) : Eval M (exClose p) :=
  ⟨id, fun _ _ => rfl, hv, hp⟩

lemma exists_sat_of_holds_exClose {A : Type} (M : Structure A) (p : Formula A)
    (h : Eval M (exClose p)) : ∃ v, InCarrier M (freeVars p) v ∧ Satisfies M p v := by
  rcases h with ⟨w, _, hval, hsat⟩
  exact ⟨w, hval, hsat⟩

def taut (A : Type) : Formula A :=
  .not (.and (.rel 0 []) (.not (.rel 0 [])))

lemma taut_closed (A : Type) : IsSentence (taut A) := by
  simp [taut, IsSentence, freeVars]

lemma taut_depth (A : Type) : qDepth (taut A) = 0 := rfl

lemma taut_holds {A : Type} (M : Structure A) : Eval M (taut A) := by
  simp [taut, Eval, Satisfies]

/-! ## Budget lemmas -/

lemma budget_lt_succ {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F) (k : ℕ) :
    probeDepth O k < probeDepth O (k + 1) :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

lemma budget_strictMono {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F) :
    StrictMono (probeDepth O) :=
  strictMono_nat_of_lt_succ (budget_lt_succ O)

lemma budget_ge_succ {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F) :
    ∀ k : ℕ, k + 1 ≤ probeDepth O k
  | 0 => le_rfl
  | k + 1 => le_trans (Nat.add_le_add_right (budget_ge_succ O k) 1) (le_max_left _ _)

lemma depth_message_le_budget_succ {I A : Type} [LinearOrder I] {F : TargetFramework I A}
    (O : DiagOracle F) (k : ℕ) :
    qDepth (codingSentence O k) ≤ probeDepth O (k + 1) :=
  le_max_right _ _

lemma message_closed {I A : Type} [LinearOrder I] {F : TargetFramework I A}
    (O : DiagOracle F) (k : ℕ) :
    IsSentence (codingSentence O k) :=
  O.probe_sentence (probeDepth O k)

/-! ## Diagonal independence from `DiagOracle` -/

lemma exists_model_deciding {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F)
    (n : ℕ) (φ : Formula A) (b : Prop)
    (hclosed : IsSentence φ) (hdepth : qDepth φ ≤ n)
    (hM0 : ∃ M0 : Structure A, Admissible F.theory F.isSmall M0 ∧ Eval M0 φ) :
    ∃ M : Structure A, Admissible F.theory F.isSmall M ∧ Eval M φ ∧ (Eval M (O.probe n) ↔ b) := by
  by_contra hnone
  have hall : ∀ M : Structure A, Admissible F.theory F.isSmall M → Eval M φ → (Eval M (O.probe n) ↔ ¬ b) := by
    intro M hok hφ
    have hne : ¬ (Eval M (O.probe n) ↔ b) := fun h => hnone ⟨M, hok, hφ, h⟩
    tauto
  rcases hM0 with ⟨M0, hok0, hφ0⟩
  have hex : ∃ k, O.witnessed n k M0 := O.complete n φ (¬ b) hclosed hdepth hall M0 hok0 hφ0
  classical
  let k0 := Nat.find hex
  have hseen : O.witnessed n k0 M0 := Nat.find_spec hex
  have hmin : ∀ j < k0, ¬ O.witnessed n j M0 := fun j hj => Nat.find_min hex hj
  have hs := O.sound n k0 M0 hok0 hseen
  have hd := O.diagonal n k0 M0 hok0 hseen hmin
  tauto

noncomputable def signedMsg {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F)
    (k : ℕ) (b : Prop) : Formula A := by
  classical
  exact if b then codingSentence O k else .not (codingSentence O k)

lemma closed_signedMsg {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F)
    (k : ℕ) (b : Prop) : IsSentence (signedMsg O k b) := by
  classical
  by_cases hb : b
  · simp [signedMsg, hb, message_closed]
  · simp only [signedMsg, hb, if_false, IsSentence, freeVars]
    exact message_closed O k

lemma depth_signedMsg_le {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F)
    (k : ℕ) (b : Prop) : qDepth (signedMsg O k b) ≤ probeDepth O (k + 1) := by
  classical
  by_cases hb : b
  · simp [signedMsg, hb, depth_message_le_budget_succ]
  · simp [signedMsg, hb, qDepth, depth_message_le_budget_succ]

lemma holds_signedMsg_iff {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F)
    (M : Structure A) (k : ℕ) (b : Prop) :
    Eval M (signedMsg O k b) ↔ (Eval M (codingSentence O k) ↔ b) := by
  classical
  by_cases hb : b
  · simp [signedMsg, hb]
  · simp [signedMsg, hb, Eval, Satisfies]

/-! ## Strict sorting of natural numbers (deduplicating) -/

def insertNat (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | x :: xs =>
    if k < x then k :: x :: xs
    else if k = x then x :: xs
    else x :: insertNat k xs

def sortDedupNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortDedupNat xs)

lemma mem_insertNat {k a : ℕ} : ∀ {xs : List ℕ}, a ∈ insertNat k xs ↔ a = k ∨ a ∈ xs
  | [] => by simp [insertNat]
  | x :: xs => by
    unfold insertNat
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp [mem_insertNat, or_left_comm]

lemma mem_sortDedupNat {a : ℕ} : ∀ {xs : List ℕ}, a ∈ sortDedupNat xs ↔ a ∈ xs
  | [] => by simp [sortDedupNat]
  | x :: xs => by simp [sortDedupNat, mem_insertNat, mem_sortDedupNat]

lemma pairwise_insertNat {k : ℕ} :
    ∀ {xs : List ℕ}, xs.Pairwise (· < ·) → (insertNat k xs).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, h => by
    unfold insertNat
    have ⟨hxlt, hxs⟩ := List.pairwise_cons.mp h
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1
      · exact lt_trans h1 (hxlt y hy)
    · exact h
    · have hxk : x < k := lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
      refine List.pairwise_cons.mpr ⟨?_, pairwise_insertNat hxs⟩
      intro y hy
      rcases mem_insertNat.mp hy with rfl | hy
      · exact hxk
      · exact hxlt y hy

lemma pairwise_sortDedupNat : ∀ xs : List ℕ, (sortDedupNat xs).Pairwise (· < ·)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertNat (pairwise_sortDedupNat xs)

/-! ## Extending a model to satisfy finitely many high messages -/

lemma extend_messages_sorted {I A : Type} [LinearOrder I] {F : TargetFramework I A} (O : DiagOracle F)
    (bit : ℕ → Prop)
    (ks : List ℕ)
    (hsorted : ks.Pairwise (· < ·))
    (θ : Formula A) (hθc : IsSentence θ)
    (hθd : ∀ k ∈ ks, qDepth θ ≤ probeDepth O k)
    (M0 : Structure A) (hok0 : Admissible F.theory F.isSmall M0) (hθ0 : Eval M0 θ) :
    ∃ M : Structure A, Admissible F.theory F.isSmall M ∧ Eval M θ ∧
      ∀ k ∈ ks, Eval M (codingSentence O k) ↔ bit k := by
  induction ks generalizing θ M0 with
  | nil =>
    exact ⟨M0, hok0, hθ0, fun k hk => (List.not_mem_nil hk).elim⟩
  | cons k rest ih =>
    have ⟨hklt, hrest_sorted⟩ := List.pairwise_cons.mp hsorted
    have hθdk : qDepth θ ≤ probeDepth O k := hθd k (List.mem_cons_self ..)
    obtain ⟨M1, hok1, hθ1, hmsg1⟩ :=
      exists_model_deciding O (probeDepth O k) θ (bit k) hθc hθdk ⟨M0, hok0, hθ0⟩
    let θ' : Formula A := .and θ (signedMsg O k (bit k))
    have hθ'c : IsSentence θ' := by
      simp only [θ', IsSentence, freeVars]
      rw [hθc, closed_signedMsg O k (bit k)]
      simp
    have hθ'd : ∀ k' ∈ rest, qDepth θ' ≤ probeDepth O k' := by
      intro k' hk'
      simp only [θ', qDepth, max_le_iff]
      refine ⟨hθd k' (List.mem_cons_of_mem _ hk'), ?_⟩
      exact le_trans (depth_signedMsg_le O k (bit k))
        ((budget_strictMono O).monotone (hklt k' hk'))
    have hθ'1 : Eval M1 θ' :=
      ⟨hθ1, (holds_signedMsg_iff O M1 k (bit k)).mpr hmsg1⟩
    obtain ⟨M, hok, hθ'M, hrestM⟩ := ih hrest_sorted θ' hθ'c hθ'd M1 hok1 hθ'1
    refine ⟨M, hok, hθ'M.1, ?_⟩
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact (holds_signedMsg_iff O M k' (bit k')).mp hθ'M.2
    · exact hrestM k' hk'

/-! ## Preservation items, sorting, and collapsing -/

structure PresItem (I A : Type) where
  idx : I
  lvl : ℕ
  fm : Formula A

noncomputable def insertPres {I A : Type} [LinearOrder I] (a : PresItem I A) :
    List (PresItem I A) → List (PresItem I A)
  | [] => [a]
  | b :: bs => by
    classical
    exact if a.idx ≤ b.idx then a :: b :: bs else b :: insertPres a bs

noncomputable def sortPres {I A : Type} [LinearOrder I] :
    List (PresItem I A) → List (PresItem I A)
  | [] => []
  | a :: as => insertPres a (sortPres as)

lemma mem_insertPres {I A : Type} [LinearOrder I] {a x : PresItem I A} :
    ∀ {bs : List (PresItem I A)}, x ∈ insertPres a bs ↔ x = a ∨ x ∈ bs
  | [] => by simp [insertPres]
  | b :: bs => by
    unfold insertPres
    classical
    split_ifs <;> simp [mem_insertPres, or_left_comm]

lemma mem_sortPres {I A : Type} [LinearOrder I] {x : PresItem I A} :
    ∀ {as : List (PresItem I A)}, x ∈ sortPres as ↔ x ∈ as
  | [] => by simp [sortPres]
  | a :: as => by simp [sortPres, mem_insertPres, mem_sortPres]

lemma pairwise_insertPres {I A : Type} [LinearOrder I] {a : PresItem I A} :
    ∀ {bs : List (PresItem I A)},
      bs.Pairwise (fun x y => x.idx ≤ y.idx) →
      (insertPres a bs).Pairwise (fun x y => x.idx ≤ y.idx)
  | [], _ => List.pairwise_singleton _ _
  | b :: bs, h => by
    unfold insertPres
    classical
    have ⟨hb, hbs⟩ := List.pairwise_cons.mp h
    split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hle
      · exact le_trans hle (hb y hy)
    · have hba : b.idx ≤ a.idx := le_of_lt (lt_of_not_ge hle)
      refine List.pairwise_cons.mpr ⟨?_, pairwise_insertPres hbs⟩
      intro y hy
      rcases mem_insertPres.mp hy with rfl | hy
      · exact hba
      · exact hb y hy

lemma pairwise_sortPres {I A : Type} [LinearOrder I] :
    ∀ as : List (PresItem I A), (sortPres as).Pairwise (fun x y => x.idx ≤ y.idx)
  | [] => List.Pairwise.nil
  | a :: as => pairwise_insertPres (pairwise_sortPres as)

lemma collapse_pres_sorted {I A B : Type} [LinearOrder I]
    (m : I → Structure A) (S : SourceChain I B) (i : I)
    (hmono : ∀ j < i, ∀ l < j, (m l).carrier ⊆ (m j).carrier)
    (htrans : ∀ j < i, ∀ l < j, ∀ n, ElemAgree n (S.stage l) (S.stage j) → ElemAgree n (m l) (m j))
    (ps : List (PresItem I A))
    (hsorted : ps.Pairwise (fun x y => x.idx ≤ y.idx))
    (hps : ∀ it ∈ ps, it.idx < i ∧ ElemAgree it.lvl (S.stage it.idx) (S.stage i) ∧
      qDepth it.fm ≤ it.lvl ∧ freeVars it.fm ⊆ (m it.idx).carrier ∧ Eval (m it.idx) it.fm) :
    ps = [] ∨
      ∃ (j : I) (n : ℕ) (φ : Formula A),
        (∃ it ∈ ps, it.idx = j) ∧
        j < i ∧ ElemAgree n (S.stage j) (S.stage i) ∧ qDepth φ ≤ n ∧
        freeVars φ ⊆ (m j).carrier ∧ Eval (m j) φ ∧
        (∀ (M : Structure A) (v : A → A), InCarrier M (freeVars φ) v → Satisfies M φ v →
          ∃ w, (∀ x ∈ (m j).carrier, w x = v x) ∧
               ∀ it ∈ ps, InCarrier M (freeVars it.fm) w ∧ Satisfies M it.fm w) := by
  induction ps with
  | nil => left; rfl
  | cons a rest ih =>
    right
    have ⟨hale, hrest_sorted⟩ := List.pairwise_cons.mp hsorted
    have ha := hps a (List.mem_cons_self ..)
    have hrest : ∀ it ∈ rest, it.idx < i ∧ ElemAgree it.lvl (S.stage it.idx) (S.stage i) ∧
        qDepth it.fm ≤ it.lvl ∧ freeVars it.fm ⊆ (m it.idx).carrier ∧ Eval (m it.idx) it.fm :=
      fun it hit => hps it (List.mem_cons_of_mem _ hit)
    rcases ih hrest_sorted hrest with rfl | ⟨j, n, φ, ⟨it0, hit0, hit0eq⟩, hji, hagj, hdepφ, hvarφ, hholdsφ, hlift⟩
    · refine ⟨a.idx, a.lvl, a.fm, ⟨a, List.mem_cons_self .., rfl⟩,
        ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, ?_⟩
      intro M v hv hs
      exact ⟨v, fun _ _ => rfl, fun it hit => by
        have := List.mem_singleton.mp hit
        subst this
        exact ⟨hv, hs⟩⟩
    · have hle : a.idx ≤ j := hit0eq ▸ hale it0 hit0
      rcases eq_or_lt_of_le hle with heq | hlt
      · refine ⟨j, max a.lvl n, .and a.fm φ,
          ⟨a, List.mem_cons_self .., heq⟩,
          hji, agrees_max (heq ▸ ha.2.1) hagj,
          max_le_max ha.2.2.1 hdepφ, Set.union_subset (heq ▸ ha.2.2.2.1) hvarφ,
          ⟨heq ▸ ha.2.2.2.2, hholdsφ⟩, ?_⟩
        intro M v hv hs
        obtain ⟨w, hweq, hwr⟩ := hlift M v (valid_mono subset_rfl Set.subset_union_right hv) hs.2
        refine ⟨w, hweq, ?_⟩
        intro it hit
        rcases List.mem_cons.mp hit with rfl | hit
        · refine ⟨?_, ?_⟩
          · intro x hx
            rw [hweq x (heq ▸ ha.2.2.2.1 hx)]
            exact hv x (Or.inl hx)
          · exact (sat_congr M it.fm w v (fun x hx => hweq x (heq ▸ ha.2.2.2.1 hx))).mpr hs.1
        · exact hwr it hit
      · by_cases hln : a.lvl ≤ n
        · have hagaj : ElemAgree a.lvl (S.stage a.idx) (S.stage j) :=
            agrees_symm_of_sub (S.stage_mono _ _ (le_of_lt hlt)) ha.2.1 (agrees_mono_depth hln hagj)
          have htr : ElemAgree a.lvl (m a.idx) (m j) := htrans j hji a.idx hlt a.lvl hagaj
          have ha_in_j : Eval (m j) a.fm :=
            (htr a.fm ha.2.2.1 id ha.2.2.2.1).mp ha.2.2.2.2
          have hva_in_j : freeVars a.fm ⊆ (m j).carrier :=
            Set.Subset.trans ha.2.2.2.1 (hmono j hji a.idx hlt)
          refine ⟨j, n, .and a.fm φ,
            ⟨it0, List.mem_cons_of_mem _ hit0, hit0eq⟩,
            hji, hagj,
            max_le (le_trans ha.2.2.1 hln) hdepφ, Set.union_subset hva_in_j hvarφ,
            ⟨ha_in_j, hholdsφ⟩, ?_⟩
          intro M v hv hs
          obtain ⟨w, hweq, hwr⟩ := hlift M v (valid_mono subset_rfl Set.subset_union_right hv) hs.2
          refine ⟨w, hweq, ?_⟩
          intro it hit
          rcases List.mem_cons.mp hit with rfl | hit
          · refine ⟨?_, ?_⟩
            · intro x hx
              rw [hweq x (hva_in_j hx)]
              exact hv x (Or.inl hx)
            · exact (sat_congr M it.fm w v (fun x hx => hweq x (hva_in_j hx))).mpr hs.1
          · exact hwr it hit
        · have hns : n + 1 ≤ a.lvl := Nat.succ_le_of_lt (Nat.lt_of_not_ge hln)
          have hagaj : ElemAgree (n + 1) (S.stage a.idx) (S.stage j) :=
            agrees_succ_of_ex (S.stage_mono _ _ (le_of_lt hlt)) (S.stage_mono _ _ (le_of_lt hji))
              (agrees_mono_depth hns ha.2.1) hagj
          have htr : ElemAgree (n + 1) (m a.idx) (m j) := htrans j hji a.idx hlt (n + 1) hagaj
          let u : VarBlock A := ⟨freeVars φ \ (m a.idx).carrier, (vars_finite φ).sdiff⟩
          let exφ : Formula A := .existsBlock u φ
          have hd_exφ : qDepth exφ ≤ n + 1 := Nat.add_le_add_right hdepφ 1
          have hv_exφ : freeVars exφ ⊆ (m a.idx).carrier := by
            intro x hx; by_contra hxn; exact hx.2 ⟨hx.1, hxn⟩
          have hh_exφ_j : Eval (m j) exφ :=
            ⟨id, fun _ _ => rfl, Set.Subset.trans Set.sdiff_subset hvarφ, hholdsφ⟩
          have hh_exφ_a : Eval (m a.idx) exφ :=
            (htr exφ hd_exφ id hv_exφ).mpr hh_exφ_j
          refine ⟨a.idx, a.lvl, .and a.fm exφ,
            ⟨a, List.mem_cons_self .., rfl⟩,
            ha.1, ha.2.1,
            max_le ha.2.2.1 (le_trans hd_exφ hns), Set.union_subset ha.2.2.2.1 hv_exφ,
            ⟨ha.2.2.2.2, hh_exφ_a⟩, ?_⟩
          intro M v hv hs
          rcases hs.2 with ⟨v', hv', hvu, hsatφ⟩
          have hv'_eq_a : ∀ x ∈ (m a.idx).carrier, v' x = v x :=
            fun x hx => hv' x (fun h => h.2 hx)
          have hv'_φ : InCarrier M (freeVars φ) v' := by
            intro x hx
            by_cases hxa : x ∈ (m a.idx).carrier
            · rw [hv'_eq_a x hxa]
              exact hv x (Or.inr ⟨hx, fun h => h.2 hxa⟩)
            · exact hvu x ⟨hx, hxa⟩
          obtain ⟨w, hweq_j, hwr⟩ := hlift M v' hv'_φ hsatφ
          have hweq_a : ∀ x ∈ (m a.idx).carrier, w x = v x := fun x hx =>
            (hweq_j x (hmono j hji a.idx hlt hx)).trans (hv'_eq_a x hx)
          refine ⟨w, hweq_a, ?_⟩
          intro it hit
          rcases List.mem_cons.mp hit with rfl | hit
          · refine ⟨?_, ?_⟩
            · intro x hx
              rw [hweq_a x (ha.2.2.2.1 hx)]
              exact hv x (Or.inl hx)
            · exact (sat_congr M it.fm w v (fun x hx => hweq_a x (ha.2.2.2.1 hx))).mpr hs.1
          · exact hwr it hit

/-! ## Stage recursion definition -/

section StageDef
variable {I A B : Type} [LinearOrder I] [WellFoundedLT I]
variable (F : TargetFramework I A) (O : DiagOracle F) (S : SourceChain I B)

def stageU (i : I) (prev : ∀ j, j < i → Structure A) : Set A :=
  {x | ∃ (j : I) (hj : j < i), x ∈ (prev j hj).carrier}

def stageGamma (i : I) (prev : ∀ j, j < i → Structure A) : Set (Formula A) :=
  {p | (∃ x ∈ stageU i prev, ∃ y ∈ stageU i prev, x ≠ y ∧ p = .not (.equal x y))
    ∨ (∃ (j : I) (hj : j < i) (n : ℕ),
        ElemAgree n (S.stage j) (S.stage i) ∧ qDepth p ≤ n ∧
        freeVars p ⊆ (prev j hj).carrier ∧ Eval (prev j hj) p)
    ∨ (∃ k : ℕ, p = signedMsg O k (Eval (S.stage i) (S.code k)))}

noncomputable def stageStep (i : I) (prev : ∀ j, j < i → Structure A) : Structure A :=
  F.extend (stageU i prev) (stageGamma F O S i prev)

noncomputable def runModel : I → Structure A :=
  WellFounded.fix wellFounded_lt (stageStep F O S)

lemma runModel_eq (i : I) :
    runModel F O S i = stageStep F O S i (fun j _ => runModel F O S j) :=
  WellFounded.fix_eq wellFounded_lt (stageStep F O S) i

lemma stageGamma_congr (S' : SourceChain I B) (i : I)
    (hbit : S.code = S'.code) (hrank : ∀ j ≤ i, S.stage j = S'.stage j)
    (prev : ∀ j, j < i → Structure A) :
    stageGamma F O S i prev = stageGamma F O S' i prev := by
  ext p
  simp only [stageGamma, Set.mem_ofPred_eq, hbit, hrank i le_rfl]
  constructor
  · rintro (h | ⟨j, hj, n, h1, h2, h3, h4⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, n, by rwa [← hrank j (le_of_lt hj)], h2, h3, h4⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨j, hj, n, h1, h2, h3, h4⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, n, by rwa [hrank j (le_of_lt hj)], h2, h3, h4⟩)
    · exact Or.inr (Or.inr h)

lemma runModel_congr (S' : SourceChain I B) :
    ∀ i : I, S.code = S'.code → (∀ j ≤ i, S.stage j = S'.stage j) →
      runModel F O S i = runModel F O S' i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hbit hrank
    rw [runModel_eq F O S i, runModel_eq F O S' i]
    have hprev : (fun j (_ : j < i) => runModel F O S j) =
        (fun j (_ : j < i) => runModel F O S' j) := by
      funext j hj
      exact ih j hj hbit (fun l hl => hrank l (le_trans hl (le_of_lt hj)))
    unfold stageStep
    rw [hprev, stageGamma_congr F O S S' i hbit hrank]

/-! ## Finite conjunction of signed low messages -/

noncomputable def conjMsgs (bit : ℕ → Prop) : List ℕ → Formula A
  | [] => taut A
  | k :: ks => .and (signedMsg O k (bit k)) (conjMsgs bit ks)

lemma closed_conjMsgs (bit : ℕ → Prop) :
    ∀ ks : List ℕ, IsSentence (conjMsgs F O bit ks)
  | [] => taut_closed A
  | k :: ks => by
    simp only [conjMsgs, IsSentence, freeVars]
    rw [closed_signedMsg O k (bit k), closed_conjMsgs bit ks]
    simp

lemma depth_conjMsgs_le (bit : ℕ → Prop) (n : ℕ) :
    ∀ {ks : List ℕ}, (∀ k ∈ ks, probeDepth O (k + 1) ≤ n) → qDepth (conjMsgs F O bit ks) ≤ n
  | [], _ => Nat.zero_le n
  | k :: ks, h => by
    simp only [conjMsgs, qDepth, max_le_iff]
    exact ⟨le_trans (depth_signedMsg_le O k (bit k)) (h k (List.mem_cons_self ..)),
      depth_conjMsgs_le bit n (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))⟩

lemma holds_conjMsgs_iff (M : Structure A) (bit : ℕ → Prop) :
    ∀ ks : List ℕ, Eval M (conjMsgs F O bit ks) ↔ ∀ k ∈ ks, Eval M (codingSentence O k) ↔ bit k
  | [] => by simp [conjMsgs, taut_holds]
  | k :: ks => by
    change (Eval M (signedMsg O k (bit k)) ∧ Eval M (conjMsgs F O bit ks)) ↔
      ∀ k' ∈ k :: ks, Eval M (codingSentence O k') ↔ bit k'
    rw [holds_signedMsg_iff, holds_conjMsgs_iff M bit ks]
    simp

/-! ## Main stage invariant by well-founded induction -/

lemma stage_spec (i : I) :
    let m := runModel F O S
    Admissible F.theory F.isSmall (m i) ∧
    (∀ j < i, (m j).carrier ⊆ (m i).carrier ∧ (m j).carrier ≠ (m i).carrier) ∧
    (∀ j < i, ∀ n, ElemAgree n (S.stage j) (S.stage i) → ElemAgree n (m j) (m i)) ∧
    (∃ x ∈ (m i).carrier, ∀ j < i, x ∉ (m j).carrier) ∧
    (∀ k : ℕ, Eval (m i) (codingSentence O k) ↔ Eval (S.stage i) (S.code k)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let m := runModel F O S
    let prev : ∀ j, j < i → Structure A := fun j _ => m j
    let U := stageU i prev
    let Γ := stageGamma F O S i prev
    have hprev_ok : ∀ j (hj : j < i), Admissible F.theory F.isSmall (prev j hj) := fun j hj => (ih j hj).1
    have hprev_mono : ∀ j < i, ∀ l < j, (m l).carrier ⊆ (m j).carrier :=
      fun j hj l hl => ((ih j hj).2.1 l hl).1
    have hprev_trans : ∀ j < i, ∀ l < j, ∀ n, ElemAgree n (S.stage l) (S.stage j) → ElemAgree n (m l) (m j) :=
      fun j hj => (ih j hj).2.2.1
    have hprev_msg : ∀ j < i, ∀ k : ℕ, Eval (m j) (codingSentence O k) ↔ Eval (S.stage j) (S.code k) :=
      fun j hj => (ih j hj).2.2.2.2
    -- 1. Smallness of U
    have hU_small : F.isSmall U := by
      have : U = {x | ∃ j, j < i ∧ x ∈ (m j).carrier} := by
        ext x; simp [U, stageU, prev]
      rw [this]
      refine F.small_iUnion_lt i (fun j => (m j).carrier) ?_
      intro j hj
      exact (hprev_ok j hj).1
    -- 2. Variable containment in Γ
    have hΓ_vars : ∀ p ∈ Γ, freeVars p ⊆ U := by
      rintro p (⟨x, hx, y, hy, _, rfl⟩ | ⟨j, hj, _, _, _, hvp, _⟩ | ⟨k, rfl⟩)
      · intro z hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      · intro z hz
        exact ⟨j, hj, hvp hz⟩
      · intro z hz
        have hc := closed_signedMsg O k (Eval (S.stage i) (S.code k))
        simp [IsSentence] at hc
        rw [hc] at hz
        exact hz.elim
    -- 3. Distinctness theory in Γ
    have hΓ_neq : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Formula.not (.equal x y) ∈ Γ :=
      fun x hx y hy hne => Or.inl ⟨x, hx, y, hy, hne, rfl⟩
    -- 4. Possibility (finite satisfiability) of Γ
    have hΓ_poss : FinSat F.theory F.isSmall Γ := by
      intro Fs hF
      -- Extract preservation items and codingSentence indices from Fs.toList
      have hextract : ∀ (fs : List (Formula A)), (∀ p ∈ fs, p ∈ Γ) →
          ∃ (ps : List (PresItem I A)) (ks : List ℕ),
            (∀ it ∈ ps, it.idx < i ∧ ElemAgree it.lvl (S.stage it.idx) (S.stage i) ∧
              qDepth it.fm ≤ it.lvl ∧ freeVars it.fm ⊆ (m it.idx).carrier ∧ Eval (m it.idx) it.fm) ∧
            (∀ p ∈ fs, (∃ it ∈ ps, it.fm = p) ∨
              (∃ k ∈ ks, p = signedMsg O k (Eval (S.stage i) (S.code k)))) := by
        intro fs
        induction fs with
        | nil =>
          intro _
          exact ⟨[], [], by simp, by simp⟩
        | cons p rest ihr =>
          intro hfs
          have hp : p ∈ Γ := hfs p (List.mem_cons_self ..)
          have hrest : ∀ q ∈ rest, q ∈ Γ := fun q hq => hfs q (List.mem_cons_of_mem _ hq)
          obtain ⟨ps, ks, hps, hcover⟩ := ihr hrest
          rcases hp with ⟨x, hx, y, hy, hne, rfl⟩ | ⟨j, hj, n, hag, hdp, hvp, hhp⟩ | ⟨k, rfl⟩
          · rcases hx with ⟨jx, hjx, hxj⟩
            rcases hy with ⟨jy, hjy, hyj⟩
            let j := max jx jy
            have hji : j < i := max_lt hjx hjy
            have hxj' : x ∈ (m j).carrier := by
              by_cases h : jx ≤ jy
              · rcases eq_or_lt_of_le h with rfl | hlt
                · simpa [j] using hxj
                · simpa [j, max_eq_right (le_of_lt hlt)] using hprev_mono jy hjy jx hlt hxj
              · simpa [j, max_eq_left (le_of_not_ge h)] using hxj
            have hyj' : y ∈ (m j).carrier := by
              by_cases h : jx ≤ jy
              · simpa [j, max_eq_right h] using hyj
              · have hlt : jy < jx := lt_of_not_ge h
                simpa [j, max_eq_left (le_of_lt hlt)] using hprev_mono jx hjx jy hlt hyj
            let it : PresItem I A := ⟨j, 0, .not (.equal x y)⟩
            refine ⟨it :: ps, ks, ?_, ?_⟩
            · intro it' hit'
              rcases List.mem_cons.mp hit' with rfl | hit'
              · refine ⟨hji, S.stage_elem0 j i (le_of_lt hji), le_rfl, ?_, hne⟩
                intro z hz
                rcases hz with rfl | rfl
                · exact hxj'
                · exact hyj'
              · exact hps it' hit'
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · left; exact ⟨it, List.mem_cons_self .., rfl⟩
              · rcases hcover q hq with ⟨it', hit', rfl⟩ | hmsg
                · left; exact ⟨it', List.mem_cons_of_mem _ hit', rfl⟩
                · right; exact hmsg
          · let it : PresItem I A := ⟨j, n, p⟩
            refine ⟨it :: ps, ks, ?_, ?_⟩
            · intro it' hit'
              rcases List.mem_cons.mp hit' with rfl | hit'
              · exact ⟨hj, hag, hdp, hvp, hhp⟩
              · exact hps it' hit'
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · left; exact ⟨it, List.mem_cons_self .., rfl⟩
              · rcases hcover q hq with ⟨it', hit', rfl⟩ | hmsg
                · left; exact ⟨it', List.mem_cons_of_mem _ hit', rfl⟩
                · right; exact hmsg
          · refine ⟨ps, k :: ks, hps, ?_⟩
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · right; exact ⟨k, List.mem_cons_self .., rfl⟩
            · rcases hcover q hq with hpres | ⟨k', hk', rfl⟩
              · left; exact hpres
              · right; exact ⟨k', List.mem_cons_of_mem _ hk', rfl⟩
      obtain ⟨ps, ks, hps, hcover⟩ := hextract Fs.toList (fun p hp => hF (Finset.mem_toList.mp hp))
      let ps' := sortPres ps
      have hps' : ∀ it ∈ ps', it.idx < i ∧ ElemAgree it.lvl (S.stage it.idx) (S.stage i) ∧
          qDepth it.fm ≤ it.lvl ∧ freeVars it.fm ⊆ (m it.idx).carrier ∧ Eval (m it.idx) it.fm :=
        fun it hit => hps it (mem_sortPres.mp hit)
      let bit : ℕ → Prop := fun k => Eval (S.stage i) (S.code k)
      rcases collapse_pres_sorted m S i hprev_mono hprev_trans ps' (pairwise_sortPres ps) hps' with
        hnil | ⟨j, n, φ, _, hji, hagj, hdepφ, hvarφ, hholdsφ, hlift⟩
      · -- No preservation items: start from F.seed and taut A
        let ks_s := sortDedupNat ks
        obtain ⟨M, hokM, _, hmsgs⟩ := extend_messages_sorted O bit ks_s (pairwise_sortDedupNat ks)
          (taut A) (taut_closed A) (fun _ _ => Nat.zero_le _) F.seed F.seed_admissible (taut_holds F.seed)
        refine ⟨M, hokM, id, ?_⟩
        intro p hpFs
        rcases hcover p (Finset.mem_toList.mpr hpFs) with ⟨it, hit, _⟩ | ⟨k, hk, rfl⟩
        · have hit' : it ∈ ps' := mem_sortPres.mpr hit
          rw [hnil] at hit'
          exact (List.not_mem_nil hit').elim
        · have hks : k ∈ ks_s := mem_sortDedupNat.mpr hk
          refine ⟨valid_closed M _ (closed_signedMsg O k (bit k)) id, ?_⟩
          exact (holds_signedMsg_iff O M k (bit k)).mpr (hmsgs k hks)
      · -- Collapse gave (j, n, φ): split ks into low (probeDepth k ≤ n) and high (n < probeDepth k)
        let ks_lo := ks.filter (fun k => decide (probeDepth O k ≤ n))
        let ks_hi := sortDedupNat (ks.filter (fun k => decide (n < probeDepth O k)))
        let θ : Formula A := .and (exClose φ) (conjMsgs F O bit ks_lo)
        have hθc : IsSentence θ := by
          simp only [θ, IsSentence, freeVars]
          rw [closed_exClose φ, closed_conjMsgs F O bit ks_lo]
          simp
        have hθ_lo_holds : Eval (m j) (conjMsgs F O bit ks_lo) := by
          rw [holds_conjMsgs_iff]
          intro k hk
          have hkn : probeDepth O k ≤ n := by
            have := (List.mem_filter.mp hk).2
            simpa using this
          have hagk : ElemAgree (probeDepth O k) (S.stage j) (S.stage i) :=
            agrees_mono_depth hkn hagj
          have hbit_eq : Eval (S.stage j) (S.code k) ↔ bit k :=
            hagk (S.code k) (le_trans (S.code_depth k) (budget_ge_succ O k))
              id (valid_closed (S.stage j) (S.code k) (S.code_sentence k) id)
          exact (hprev_msg j hji k).trans hbit_eq
        have hθ_holds : Eval (m j) θ :=
          ⟨holds_exClose_of_holds (m j) φ hvarφ hholdsφ, hθ_lo_holds⟩
        have hθd : ∀ k ∈ ks_hi, qDepth θ ≤ probeDepth O k := by
          intro k hk
          have hk_filt := List.mem_filter.mp (mem_sortDedupNat.mp hk)
          have hnk : n < probeDepth O k := by simpa using hk_filt.2
          simp only [θ, qDepth, max_le_iff]
          refine ⟨le_trans (Nat.add_le_add_right hdepφ 1) (Nat.succ_le_of_lt hnk), ?_⟩
          refine depth_conjMsgs_le F O bit (probeDepth O k) ?_
          intro k' hk'
          have hk'_le : probeDepth O k' ≤ n := by
            have := (List.mem_filter.mp hk').2
            simpa using this
          have hlt : k' < k := (budget_strictMono O).lt_iff_lt.mp (lt_of_le_of_lt hk'_le hnk)
          exact (budget_strictMono O).monotone (Nat.succ_le_of_lt hlt)
        obtain ⟨M, hokM, hθM, hhi_msgs⟩ := extend_messages_sorted O bit ks_hi
          (pairwise_sortDedupNat _) θ hθc hθd (m j) (hprev_ok j hji) hθ_holds
        obtain ⟨v, hvφ, hsφ⟩ := exists_sat_of_holds_exClose M φ hθM.1
        obtain ⟨w, _, hw_ps⟩ := hlift M v hvφ hsφ
        have hlo_msgs : ∀ k ∈ ks_lo, Eval M (codingSentence O k) ↔ bit k :=
          (holds_conjMsgs_iff F O M bit ks_lo).mp hθM.2
        refine ⟨M, hokM, w, ?_⟩
        intro p hpFs
        rcases hcover p (Finset.mem_toList.mpr hpFs) with ⟨it, hit, rfl⟩ | ⟨k, hk, rfl⟩
        · exact hw_ps it (mem_sortPres.mpr hit)
        · refine ⟨valid_closed M _ (closed_signedMsg O k (bit k)) w, ?_⟩
          rw [sat_closed_iff M _ (closed_signedMsg O k (bit k)) w, holds_signedMsg_iff]
          by_cases hkn : probeDepth O k ≤ n
          · exact hlo_msgs k (List.mem_filter.mpr ⟨hk, by simpa using hkn⟩)
          · have hnk : n < probeDepth O k := lt_of_not_ge hkn
            exact hhi_msgs k (mem_sortDedupNat.mpr (List.mem_filter.mpr ⟨hk, by simpa using hnk⟩))
    -- 5. Apply F.extend_spec!
    have hcomp := F.extend_spec U Γ hU_small hΓ_vars hΓ_neq hΓ_poss
    have hmi : m i = F.extend U Γ := runModel_eq F O S i
    rw [← hmi] at hcomp
    rcases hcomp with ⟨hok_i, hU_sub, ⟨x, hx_in, hx_not⟩, hmod_i⟩
    refine ⟨hok_i, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hsub : (m j).carrier ⊆ (m i).carrier := fun z hz => hU_sub ⟨j, hj, hz⟩
      have hne : (m j).carrier ≠ (m i).carrier := fun heq => hx_not ⟨j, hj, heq ▸ hx_in⟩
      exact ⟨hsub, hne⟩
    · intro j hj n hag
      refine agrees_of_models ?_
      intro p hdp hvp hhp
      exact hmod_i p (Or.inr (Or.inl ⟨j, hj, n, hag, hdp, hvp, hhp⟩))
    · exact ⟨x, hx_in, fun j hj hxj => hx_not ⟨j, hj, hxj⟩⟩
    · intro k
      exact (holds_signedMsg_iff O (m i) k (Eval (S.stage i) (S.code k))).mp
        (hmod_i _ (Or.inr (Or.inr ⟨k, rfl⟩)))

/-! ## Truth preservation into `colimit` -/

lemma sat_joinModel_iff (p : Formula A) :
    ∀ (i : I) (v : A → A),
      InCarrier (runModel F O S i) (freeVars p) v →
      ElemAgree (qDepth p) (S.stage i) S.ambient →
      (Satisfies (runModel F O S i) p v ↔ Satisfies (colimit (runModel F O S)) p v) := by
  let m := runModel F O S
  have hspec := stage_spec F O S
  have hmono : ∀ a b, a ≤ b → (m a).carrier ⊆ (m b).carrier := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact subset_rfl
    · exact ((hspec b).2.1 a hlt).1
  have htrans : ∀ a b, a ≤ b → ∀ n, ElemAgree n (S.stage a) (S.stage b) → ElemAgree n (m a) (m b) := by
    intro a b hab n hag
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact fun _ _ _ _ => Iff.rfl
    · exact (hspec b).2.2.1 a hlt n hag
  induction p with
  | equal x y =>
    intro _ _ _ _
    rfl
  | rel r xs =>
    intro i v hv _
    constructor
    · intro hsat
      refine ⟨i, ?_, hsat⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hv x hx
    · rintro ⟨j, hjdom, hjsat⟩
      let k := max i j
      have hjk : j ≤ k := le_max_right i j
      have hik : i ≤ k := le_max_left i j
      have htrj : ElemAgree 0 (m j) (m k) := htrans j k hjk 0 (S.stage_elem0 j k hjk)
      have htri : ElemAgree 0 (m i) (m k) := htrans i k hik 0 (S.stage_elem0 i k hik)
      have hvj : InCarrier (m j) (freeVars (.rel r xs)) v :=
        fun x hx => hjdom (v x) (List.mem_map_of_mem hx)
      have hksat : Satisfies (m k) (.rel r xs) v := (htrj (.rel r xs) le_rfl v hvj).mp hjsat
      exact (htri (.rel r xs) le_rfl v hv).mpr hksat
  | not p ih =>
    intro i v hv hag
    exact not_congr (ih i v hv hag)
  | and p q ihp ihq =>
    intro i v hv hag
    simp only [qDepth] at *
    exact and_congr
      (ihp i v (valid_mono subset_rfl Set.subset_union_left hv) (agrees_mono_depth (le_max_left _ _) hag))
      (ihq i v (valid_mono subset_rfl Set.subset_union_right hv) (agrees_mono_depth (le_max_right _ _) hag))
  | subst f p ih =>
    intro i v hv hag
    refine ih i (v ∘ f.map) ?_ hag
    intro x hx
    exact hv (f.map x) ⟨x, hx, rfl⟩
  | existsBlock u p ih =>
    intro i v hv hag
    have hag_p : ElemAgree (qDepth p) (S.stage i) S.ambient := agrees_mono_depth (Nat.le_succ _) hag
    constructor
    · rintro ⟨w, hw, hwu, hsat⟩
      have hwp : InCarrier (m i) (freeVars p) w := by
        intro x hx
        by_cases hxu : x ∈ u.val
        · exact hwu x hxu
        · rw [hw x hxu]
          exact hv x ⟨hx, hxu⟩
      refine ⟨w, hw, fun a ha => ⟨i, hwu a ha⟩, (ih i w hwp hag_p).mp hsat⟩
    · rintro ⟨w, hw, hwu, hsat⟩
      -- Since u.val is finite, find a single stage j0 ≥ i containing all w x for x ∈ u.val
      have hex_bound : ∀ s : Set A, s.Finite → (∀ a ∈ s, ∃ j, w a ∈ (m j).carrier) →
          ∃ j0 : I, i ≤ j0 ∧ InCarrier (m j0) s w := by
        intro s hs
        induction s, hs using Set.Finite.induction_on with
        | empty =>
          intro _
          exact ⟨i, le_rfl, fun _ h => h.elim⟩
        | @insert a s ha hs ihs =>
          intro hmem
          obtain ⟨ja, hja⟩ := hmem a (Set.mem_insert a s)
          obtain ⟨js, hijs, hjs⟩ := ihs (fun b hb => hmem b (Set.mem_insert_of_mem a hb))
          refine ⟨max ja js, le_trans hijs (le_max_right ja js), ?_⟩
          intro b hb
          rcases hb with rfl | hb
          · exact hmono ja (max ja js) (le_max_left ja js) hja
          · exact hmono js (max ja js) (le_max_right ja js) (hjs b hb)
      obtain ⟨j0, hij0, hwu0⟩ := hex_bound u.val u.property hwu
      obtain ⟨j, hj0j, hagj⟩ := S.reflect (qDepth p + 1) j0
      have hij : i ≤ j := le_trans hij0 hj0j
      have hwu_j : InCarrier (m j) u.val w := valid_mono (hmono j0 j hj0j) subset_rfl hwu0
      have hwp_j : InCarrier (m j) (freeVars p) w := by
        intro x hx
        by_cases hxu : x ∈ u.val
        · exact hwu_j x hxu
        · rw [hw x hxu]
          exact hmono i j hij (hv x ⟨hx, hxu⟩)
      have hsat_j : Satisfies (m j) p w :=
        (ih j w hwp_j (agrees_mono_depth (Nat.le_succ _) hagj)).mpr hsat
      have hex_j : Satisfies (m j) (.existsBlock u p) v := ⟨w, hw, hwu_j, hsat_j⟩
      have hag_ij : ElemAgree (qDepth p + 1) (S.stage i) (S.stage j) :=
        agrees_symm_of_sub (S.stage_mono i j hij) hag hagj
      have htr_ij : ElemAgree (qDepth p + 1) (m i) (m j) := htrans i j hij (qDepth p + 1) hag_ij
      exact (htr_ij (.existsBlock u p) le_rfl v hv).mpr hex_j

end StageDef

end OMA.Mo365877

theorem OMA.solution : type_of% @OMA.S_mo_365877.main := by
  intro I A _ _ _ F O B
  refine ⟨OMA.Mo365877.message_closed O, ?_⟩
  refine ⟨OMA.Mo365877.runModel F O, ?_, ?_⟩
  · intro S S' i hbit hrank
    exact OMA.Mo365877.runModel_congr F O S S' i hbit hrank
  · intro S
    have hspec := OMA.Mo365877.stage_spec F O S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact (hspec i).1
    · intro i j hij
      exact (hspec j).2.1 i hij
    · intro i j hij n hag
      exact (hspec j).2.2.1 i hij n hag
    · intro hsmall
      have hpick : ∀ i : I, ∃ x ∈ (OMA.Mo365877.runModel F O S i).carrier,
          ∀ j < i, x ∉ (OMA.Mo365877.runModel F O S j).carrier :=
        fun i => (hspec i).2.2.2.1
      choose f hf_in hf_fresh using hpick
      have hmem : ∀ i : I, f i ∈ (colimit (OMA.Mo365877.runModel F O S)).carrier :=
        fun i => ⟨i, hf_in i⟩
      have hinj : Function.Injective f := by
        intro i j heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hf_fresh j i hlt (heq ▸ hf_in i)
        · exact hf_fresh i j hgt (heq.symm ▸ hf_in j)
      exact F.not_small_of_inj _ hsmall f hmem hinj
    · intro p hpT
      have hc : IsSentence p := F.theory_sentence p hpT
      obtain ⟨i, _, hag⟩ := S.reflect (qDepth p) (Classical.arbitrary I)
      have hiff := OMA.Mo365877.sat_joinModel_iff F O S p i id
        (OMA.Mo365877.valid_closed _ p hc id) hag
      exact hiff.mp ((hspec i).1.2 p hpT)
    · intro k
      let d := max (qDepth (codingSentence O k)) (k + 1)
      obtain ⟨i, _, hag⟩ := S.reflect d (Classical.arbitrary I)
      have hiff1 := OMA.Mo365877.sat_joinModel_iff F O S (codingSentence O k) i id
        (OMA.Mo365877.valid_closed _ _ (OMA.Mo365877.message_closed O k) id)
        (OMA.Mo365877.agrees_mono_depth (le_max_left _ _) hag)
      have hiff2 := (hspec i).2.2.2.2 k
      have hiff3 : Eval (S.stage i) (S.code k) ↔ Eval S.ambient (S.code k) :=
        hag (S.code k) (le_trans (S.code_depth k) (le_max_right _ _)) id
          (OMA.Mo365877.valid_closed _ _ (S.code_sentence k) id)
      exact hiff1.symm.trans (hiff2.trans hiff3)

