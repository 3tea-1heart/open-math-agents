import OMAReductions.R_two_head_two_way_nondeterminism_R1
import Mathlib

-- Step two-head-two-way-nondeterminism.R1.H1
-- Credit: @SultanovIlnur
-- Simulate the deterministic automaton by a branching program over the configurations:
-- for each configuration one node reads the letter under head 1, four nodes remember that
-- letter and read the letter under head 2, and one sink rejects. Two program steps make one
-- automaton step, so the program accepts exactly when the run reaches an accepting state.

namespace OMA.AuxTwoHead

open OMA.S_two_head_two_way_nondeterminism

abbrev Cfg (n' : ℕ) := Fin n' × ℕ × ℕ

abbrev V (n' N : ℕ) := Option (Fin n' × Fin (N + 2) × Fin (N + 2) × Option (Fin 4))

section

variable {n' : ℕ} (D : Automaton 4 n') (N : ℕ)

def R (c : Cfg n') (a b : Sym 4) (c' : Cfg n') : Prop :=
  ∃ d₁ d₂ : Fin 3, (c'.1, d₁, d₂) ∈ D.δ c.1 a b ∧
    (c'.2.1 : ℤ) = shift c.2.1 d₁ ∧ (c'.2.2 : ℤ) = shift c.2.2 d₂ ∧
    0 ≤ shift c.2.1 d₁ ∧ shift c.2.1 d₁ ≤ (N : ℤ) + 1 ∧
    0 ≤ shift c.2.2 d₂ ∧ shift c.2.2 d₂ ≤ (N : ℤ) + 1

open Classical in
noncomputable def nextR (c : Cfg n') (a b : Sym 4) : Option (Cfg n') :=
  if h : ∃ c', R D N c a b c' then some (Classical.choose h) else none

lemma R_unique (hD : D.IsDeterministic) {c : Cfg n'} {a b : Sym 4} {c₁ c₂ : Cfg n'}
    (h₁ : R D N c a b c₁) (h₂ : R D N c a b c₂) : c₁ = c₂ := by
  obtain ⟨d₁, d₂, m₁, e₁, e₂, -⟩ := h₁
  obtain ⟨d₁', d₂', m₂, e₁', e₂', -⟩ := h₂
  have h := Finset.card_le_one.mp (hD c.1 a b) _ m₁ _ m₂
  simp only [Prod.mk.injEq] at h
  obtain ⟨hq, rfl, rfl⟩ := h
  exact Prod.ext hq (Prod.ext (by exact_mod_cast e₁.trans e₁'.symm)
    (by exact_mod_cast e₂.trans e₂'.symm))

lemma nextR_eq (hD : D.IsDeterministic) {c : Cfg n'} {a b : Sym 4} {c' : Cfg n'} :
    nextR D N c a b = some c' ↔ R D N c a b c' := by
  unfold nextR
  split_ifs with h
  · constructor
    · intro e
      rw [← Option.some.inj e]
      exact Classical.choose_spec h
    · intro hc
      exact congrArg some (R_unique D N hD (Classical.choose_spec h) hc)
  · exact ⟨fun e => absurd e (by simp), fun hc => absurd ⟨c', hc⟩ h⟩

lemma R_bound {c : Cfg n'} {a b : Sym 4} {c' : Cfg n'} (h : R D N c a b c') :
    c'.2.1 ≤ N + 1 ∧ c'.2.2 ≤ N + 1 := by
  obtain ⟨d₁, d₂, -, e₁, e₂, -, b₁, -, b₂⟩ := h
  constructor <;> omega

def enc (c : Cfg n') : V n' N :=
  if h : c.2.1 < N + 2 ∧ c.2.2 < N + 2 then some (c.1, ⟨c.2.1, h.1⟩, ⟨c.2.2, h.2⟩, none)
  else none

def qpos (hN : 1 ≤ N) (h : ℕ) : Fin N := ⟨min (h - 1) (N - 1), by omega⟩

def sym (h : ℕ) (x : Fin 4) : Sym 4 :=
  if h = 0 then none else if h = N + 1 then some none else some (some x)

lemma tape_eq (hN : 1 ≤ N) (f : Fin N → Fin 4) (h : ℕ) (hh : h ≤ N + 1) :
    tapeAt (List.ofFn f) h = sym N h (f (qpos N hN h)) := by
  unfold tapeAt sym
  rw [List.length_ofFn]
  split_ifs with h0 h1
  · rfl
  · rfl
  · have hlt : h - 1 < N := by omega
    have hq : qpos N hN h = ⟨h - 1, hlt⟩ := Fin.ext (by show min (h - 1) (N - 1) = h - 1; omega)
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn, hq]

def qry (hN : 1 ≤ N) : V n' N → Fin N
  | none => ⟨0, hN⟩
  | some (_, h₁, _, none) => qpos N hN h₁
  | some (_, _, h₂, some _) => qpos N hN h₂

noncomputable def nxt : V n' N → Fin 4 → V n' N
  | none, _ => none
  | some (q, h₁, h₂, none), x => some (q, h₁, h₂, some x)
  | some (q, h₁, h₂, some x), y =>
      (nextR D N (q, h₁.val, h₂.val) (sym N h₁ x) (sym N h₂ y)).elim none (enc N)

def st : V n' N := some (D.start, ⟨0, by omega⟩, ⟨0, by omega⟩, none)

open Classical in
noncomputable def acc : Finset (V n' N) :=
  Finset.univ.filter fun v => ∃ q h₁ h₂, v = some (q, h₁, h₂, none) ∧ q ∈ D.accept

noncomputable def G (hN : 1 ≤ N) (f : Fin N → Fin 4) (u : V n' N) : V n' N :=
  nxt D N u (f (qry N hN u))

noncomputable def nextC (f : Fin N → Fin 4) (c : Cfg n') : Option (Cfg n') :=
  nextR D N c (tapeAt (List.ofFn f) c.2.1) (tapeAt (List.ofFn f) c.2.2)

noncomputable def P (f : Fin N → Fin 4) : ℕ → Option (Cfg n')
  | 0 => some (D.start, 0, 0)
  | k + 1 => (P f k).bind (nextC D N f)

lemma P_succ (f : Fin N → Fin 4) (k : ℕ) : P D N f (k + 1) = (P D N f k).bind (nextC D N f) :=
  rfl

lemma enc_eq (c : Cfg n') (h₁ : c.2.1 ≤ N + 1) (h₂ : c.2.2 ≤ N + 1) :
    enc N c = some (c.1, ⟨c.2.1, by omega⟩, ⟨c.2.2, by omega⟩, none) :=
  dif_pos ⟨by omega, by omega⟩

lemma two_step (hN : 1 ≤ N) (f : Fin N → Fin 4) (c : Cfg n') (h₁ : c.2.1 ≤ N + 1)
    (h₂ : c.2.2 ≤ N + 1) :
    G D N hN f (G D N hN f (enc N c)) = (nextC D N f c).elim none (enc N) := by
  rw [enc_eq N c h₁ h₂, nextC, tape_eq N hN f _ h₁, tape_eq N hN f _ h₂]
  rfl

lemma P_bound (hD : D.IsDeterministic) (f : Fin N → Fin 4) :
    ∀ k c, P D N f k = some c → c.2.1 ≤ N + 1 ∧ c.2.2 ≤ N + 1
  | 0, c, h => by
    have h' : some (D.start, 0, 0) = some c := h
    obtain rfl := Option.some.inj h'
    constructor <;> simp
  | k + 1, c, h => by
    rw [P_succ, Option.bind_eq_some_iff] at h
    obtain ⟨b, -, hb⟩ := h
    unfold nextC at hb
    exact R_bound D N ((nextR_eq D N hD).mp hb)

lemma iter_even (hD : D.IsDeterministic) (hN : 1 ≤ N) (f : Fin N → Fin 4) :
    ∀ k, (G D N hN f)^[2 * k] (st D N) = (P D N f k).elim none (enc N)
  | 0 => by
    show st D N = enc N (D.start, 0, 0)
    rw [enc_eq N _ (by simp) (by simp)]
    rfl
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply,
      iter_even hD hN f k, P_succ]
    cases hP : P D N f k with
    | none => rfl
    | some c =>
      obtain ⟨h₁, h₂⟩ := P_bound D N hD f k c hP
      exact two_step D N hN f c h₁ h₂

lemma none_not_mem : (none : V n' N) ∉ acc D N := by
  simp [acc]

lemma enc_mem (c : Cfg n') (h₁ : c.2.1 ≤ N + 1) (h₂ : c.2.2 ≤ N + 1) :
    enc N c ∈ acc D N ↔ c.1 ∈ D.accept := by
  rw [enc_eq N c h₁ h₂]
  simp [acc]

lemma G_enc_not_mem (hN : 1 ≤ N) (f : Fin N → Fin 4) (c : Cfg n') (h₁ : c.2.1 ≤ N + 1)
    (h₂ : c.2.2 ≤ N + 1) : G D N hN f (enc N c) ∉ acc D N := by
  rw [enc_eq N c h₁ h₂]
  simp [acc, G, nxt, qry]

lemma bp_iff (hD : D.IsDeterministic) (hN : 1 ≤ N) (f : Fin N → Fin 4) :
    (∃ k, (G D N hN f)^[k] (st D N) ∈ acc D N) ↔
      ∃ k c, P D N f k = some c ∧ c.1 ∈ D.accept := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [iter_even D N hD hN f j] at hk
      cases hP : P D N f j with
      | none =>
        rw [hP] at hk
        exact absurd hk (none_not_mem D N)
      | some c =>
        rw [hP] at hk
        obtain ⟨h₁, h₂⟩ := P_bound D N hD f j c hP
        exact ⟨j, c, hP, (enc_mem D N c h₁ h₂).mp hk⟩
    · rw [Function.iterate_succ_apply', iter_even D N hD hN f j] at hk
      cases hP : P D N f j with
      | none =>
        rw [hP] at hk
        exact absurd hk (none_not_mem D N)
      | some c =>
        rw [hP] at hk
        obtain ⟨h₁, h₂⟩ := P_bound D N hD f j c hP
        exact absurd hk (G_enc_not_mem D N hN f c h₁ h₂)
  · rintro ⟨k, c, hP, hc⟩
    refine ⟨2 * k, ?_⟩
    rw [iter_even D N hD hN f k, hP]
    obtain ⟨h₁, h₂⟩ := P_bound D N hD f k c hP
    exact (enc_mem D N c h₁ h₂).mpr hc

lemma step_iff (hD : D.IsDeterministic) (f : Fin N → Fin 4) (c c' : Cfg n') :
    D.Step (List.ofFn f) c c' ↔ nextC D N f c = some c' := by
  rw [nextC, nextR_eq D N hD]
  unfold Automaton.Step R
  rw [List.length_ofFn]

lemma reach_iff (hD : D.IsDeterministic) (f : Fin N → Fin 4) (c : Cfg n') :
    Relation.ReflTransGen (D.Step (List.ofFn f)) (D.start, 0, 0) c ↔
      ∃ k, P D N f k = some c := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [P_succ, hk]
      exact (step_iff D N hD f _ _).mp hs
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero =>
      have h' : some (D.start, 0, 0) = some c := hk
      obtain rfl := Option.some.inj h'
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [P_succ] at hk
      cases hb : P D N f k with
      | none =>
        rw [hb] at hk
        simp at hk
      | some b =>
        rw [hb] at hk
        exact Relation.ReflTransGen.tail (ih b hb) ((step_iff D N hD f b c).mpr hk)

lemma accepts_iff (hD : D.IsDeterministic) (f : Fin N → Fin 4) :
    D.Accepts (List.ofFn f) ↔ ∃ k c, P D N f k = some c ∧ c.1 ∈ D.accept := by
  unfold Automaton.Accepts
  constructor
  · rintro ⟨c, hc, ha⟩
    obtain ⟨k, hk⟩ := (reach_iff D N hD f c).mp hc
    exact ⟨k, c, hk, ha⟩
  · rintro ⟨k, c, hk, ha⟩
    exact ⟨c, (reach_iff D N hD f c).mpr ⟨k, hk⟩, ha⟩

end

end OMA.AuxTwoHead

open OMA.S_two_head_two_way_nondeterminism OMA.AuxTwoHead in
theorem OMA.solution : OMA.R_two_head_two_way_nondeterminism_R1.H1 := by
  intro n' D hD N hN
  let e := Fintype.equivFin (V n' N)
  refine ⟨Fintype.card (V n' N), ?_, e (st D N), (acc D N).map e.toEmbedding,
    fun u => qry N hN (e.symm u), fun u x => e (nxt D N (e.symm u) x), fun f => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    apply le_of_eq
    ring
  · have hit : ∀ k, (fun u => e (nxt D N (e.symm u) (f (qry N hN (e.symm u)))))^[k]
        (e (st D N)) = e ((G D N hN f)^[k] (st D N)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp only [Equiv.symm_apply_apply, G]
    beta_reduce
    simp only [hit, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    rw [accepts_iff D N hD f, bp_iff D N hD hN f]
