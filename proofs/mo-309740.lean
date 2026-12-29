import OMAStatements.S_mo_309740
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_309740

variable {K : Type} [Field K]

lemma eval_lin (q : P1 K) (x : Fin 2 → K) (hx : x ≠ 0) (h : eval x (lin q) = 0) :
    Projectivization.mk K x hx = q := by
  have h' : q.rep 0 * x 1 - q.rep 1 * x 0 = 0 := by simpa [lin] using h
  have hq := q.rep_nonzero
  conv_rhs => rw [← q.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : q.rep 0 = 0
  · have h1 : q.rep 1 ≠ 0 := by
      intro h1
      apply hq
      ext i
      fin_cases i <;> simp [h0, h1]
    have hx0 : x 0 = 0 := by
      rw [h0] at h'
      simpa [h1] using h'
    refine ⟨x 1 / q.rep 1, ?_⟩
    ext i
    fin_cases i
    · simp [h0, hx0]
    · simp [h1]
  · refine ⟨x 0 / q.rep 0, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
      field_simp
      linear_combination -h'

lemma eval_divForm (D : Multiset (P1 K)) (x : Fin 2 → K) (hx : x ≠ 0)
    (h : Projectivization.mk K x hx ∉ D) : eval x (divForm D) ≠ 0 := by
  induction D using Multiset.induction_on with
  | empty => simp [divForm]
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at h
    have e : divForm (a ::ₘ s) = lin a * divForm s := by simp [divForm]
    rw [e, map_mul]
    exact mul_ne_zero (fun h0 => h.1 (eval_lin a x hx h0)) (ih h.2)

lemma eval_rep (D : Multiset (P1 K)) (p : P1 K) (h : p ∉ D) :
    eval p.rep (divForm D) ≠ 0 :=
  eval_divForm D p.rep p.rep_nonzero (by rwa [p.mk_rep])

lemma lin_ne (q : P1 K) : lin q ≠ 0 := by
  intro h
  apply q.rep_nonzero
  have h1 := congrArg (eval ![0, 1]) h
  have h2 := congrArg (eval ![1, 0]) h
  simp [lin] at h1 h2
  ext i
  fin_cases i <;> simp [h1, h2]

lemma divForm_ne (D : Multiset (P1 K)) : divForm D ≠ 0 := by
  unfold divForm
  rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨q, -, h⟩
  exact lin_ne q h

lemma divForm_homog (D : Multiset (P1 K)) : (divForm D).IsHomogeneous D.card := by
  induction D using Multiset.induction_on with
  | empty => simpa [divForm] using isHomogeneous_one (Fin 2) K
  | cons a s ih =>
    have e : divForm (a ::ₘ s) = lin a * divForm s := by simp [divForm]
    rw [e, Multiset.card_cons, add_comm]
    refine IsHomogeneous.mul ?_ ih
    unfold lin
    refine IsHomogeneous.sub ?_ ?_
    · simpa using (isHomogeneous_C (Fin 2) (a.rep 0)).mul (isHomogeneous_X K 1)
    · simpa using (isHomogeneous_C (Fin 2) (a.rep 1)).mul (isHomogeneous_X K 0)

lemma assoc_C {f g : MvPolynomial (Fin 2) K} (h : Associated f g) :
    ∃ c : Kˣ, g = C (c : K) * f := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  obtain ⟨c, rfl⟩ := hr
  exact ⟨c, by rw [← hu, e, mul_comm]⟩

lemma C_assoc (c : Kˣ) (f : MvPolynomial (Fin 2) K) : Associated (C (c : K) * f) f :=
  associated_unit_mul_left f _ (c.isUnit.map C)

lemma C_homog (c : K) {f : MvPolynomial (Fin 2) K} {n : ℕ} (h : f.IsHomogeneous n) :
    (C c * f).IsHomogeneous n := by
  simpa using (isHomogeneous_C (Fin 2) c).mul h

def wp {V H : Type} [CommGroup H] {G : SimpleGraph V} (g : V → V → H) :
    ∀ {u v : V}, G.Walk u v → H
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => g u v * wp g p

lemma cobound {V H : Type} [CommGroup H] {G : SimpleGraph V} (hG : G.IsTree) (g : V → V → H)
    (hg : ∀ v w, g w v = (g v w)⁻¹) : ∃ c : V → H, ∀ v w, G.Adj v w → c v = g v w * c w := by
  classical
  obtain ⟨r⟩ := hG.isConnected.nonempty
  have hp : ∀ v, ∃ p : G.Walk v r, p.IsPath := fun v => (hG.existsUnique_path v r).exists
  choose P hP using hp
  have key : ∀ v w, G.Adj v w → v ∉ (P w).support → wp g (P v) = g v w * wp g (P w) := by
    intro v w h hn
    have : P v = .cons h (P w) :=
      (hG.existsUnique_path v r).unique (hP v) ((SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hP w, hn⟩)
    rw [this, wp]
  refine ⟨fun v => wp g (P v), fun v w h => ?_⟩
  by_cases hn : v ∈ (P w).support
  · have h1 : (P w).takeUntil v hn = .cons h.symm .nil :=
      (hG.existsUnique_path w v).unique ((hP w).takeUntil hn) (by simp [h.ne'])
    have h2 : (P w).dropUntil v hn = P v :=
      (hG.existsUnique_path v r).unique ((hP w).dropUntil hn) (hP v)
    have h3 := (P w).take_spec hn
    rw [h1, h2] at h3
    have h4 : wp g (P w) = g w v * wp g (P v) := by
      rw [← h3]; rfl
    show wp g (P v) = g v w * wp g (P w)
    rw [h4, hg v w]; simp
  · exact key v w h hn

end OMA_Helpers

open MvPolynomial OMA.S_mo_309740 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_309740.main := by
  intro K _ _ V _ r T D hnode hbpf
  have card_eq : ∀ (d : V → ℕ) (F : V → Fin (r + 1) → MvPolynomial (Fin 2) K),
      IsMap T d F → HasDivisors F D → ∀ v i, (D v i).card = d v := by
    intro d F hF hD v i
    obtain ⟨c, hc⟩ := assoc_C (hD v i)
    have h1 := C_homog (c : K) (hF.homog v i)
    rw [← hc] at h1
    exact (divForm_homog (D v i)).inj_right h1 (divForm_ne _)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨d, F, hF, hD⟩ v i j
    rw [card_eq d F hF hD, card_eq d F hF hD]
  · intro hb
    classical
    let a : V → V → Fin (r + 1) → Kˣ := fun v w i =>
      if h : eval (T.node v w).rep (divForm (D v i)) ≠ 0 then Units.mk0 _ h else 1
    have ha : ∀ v w, T.graph.Adj v w → ∀ i,
        ((a v w i : Kˣ) : K) = eval (T.node v w).rep (divForm (D v i)) := by
      intro v w h i
      have := eval_rep _ _ (hnode v w h i)
      simp only [a]
      rw [dif_pos this]; rfl
    obtain ⟨c, hc⟩ := cobound T.isTree (fun v w => a w v / a v w) (fun v w => by simp)
    refine ⟨fun v => (D v 0).card, fun v i => C ((c v i : Kˣ) : K) * divForm (D v i),
      ⟨?_, ?_, ?_⟩, fun v i => C_assoc _ _⟩
    · intro v i
      rw [hb v 0 i]
      exact C_homog _ (divForm_homog _)
    · intro v x hx
      obtain ⟨i, hi⟩ := hbpf v (Projectivization.mk K x hx)
      refine ⟨i, ?_⟩
      rw [map_mul, eval_C]
      exact mul_ne_zero (Units.ne_zero _) (eval_divForm _ x hx hi)
    · intro v w h
      refine ⟨1, fun i => ?_⟩
      rw [map_mul, map_mul, eval_C, eval_C, ← ha v w h i, ← ha w v h.symm i]
      have h1 : c v i = a w v i / a v w i * c w i := congrFun (hc v w h) i
      have h2 : c v i * a v w i = 1 * (c w i * a w v i) := by
        rw [h1, one_mul, mul_right_comm, div_mul_cancel, mul_comm]
      exact_mod_cast congrArg Units.val h2
  · intro d F hF hD
    have hne : ∀ v i, F v i ≠ 0 := fun v i h => by
      have := hD v i
      rw [h] at this
      exact divForm_ne _ ((associated_zero_iff_eq_zero _).1 this.symm)
    refine ⟨card_eq d F hF hD, ?_, ?_, ?_⟩
    · intro t
      refine ⟨⟨fun v i => C_homog _ (hF.homog v i), ?_, ?_⟩,
        fun v i => (C_assoc _ _).trans (hD v i)⟩
      · intro v x hx
        obtain ⟨i, hi⟩ := hF.basePointFree v x hx
        refine ⟨i, ?_⟩
        simp only [act]
        rw [map_mul, eval_C]
        exact mul_ne_zero (Units.ne_zero _) hi
      · intro v w h
        obtain ⟨μ, hμ⟩ := hF.glue v w h
        refine ⟨μ, fun i => ?_⟩
        simp only [act]
        rw [map_mul, map_mul, eval_C, eval_C, hμ i]
        ring
    · intro d' F' hF' hD'
      have he : ∀ v i, ∃ e : Kˣ, F' v i = C (e : K) * F v i := fun v i =>
        assoc_C ((hD v i).trans (hD' v i).symm)
      choose e he using he
      have step : ∀ v w, T.graph.Adj v w → ∃ s : Kˣ, ∀ i, e w i = s * e v i := by
        intro v w h
        obtain ⟨μ, hμ⟩ := hF.glue v w h
        obtain ⟨ν, hν⟩ := hF'.glue v w h
        refine ⟨μ / ν, fun i => ?_⟩
        have h1 := hν i
        rw [he, he, map_mul, map_mul, eval_C, eval_C, hμ i] at h1
        have h0 : eval (T.node w v).rep (F w i) ≠ 0 := by
          obtain ⟨c, hc⟩ := assoc_C (hD w i)
          have h2 := eval_rep _ _ (hnode w v h.symm i)
          rw [hc, map_mul] at h2
          exact right_ne_zero_of_mul h2
        have h3 : (e v i : K) * μ = ν * e w i := by
          apply mul_right_cancel₀ h0
          linear_combination h1
        have h4 : e v i * μ = ν * e w i := by
          apply Units.ext
          exact_mod_cast h3
        rw [div_mul_eq_mul_div, eq_div_iff_mul_eq', mul_comm μ, h4, mul_comm]
      obtain ⟨v0⟩ := T.isTree.isConnected.nonempty
      have conn : ∀ v (p : T.graph.Walk v v0), ∃ s : Kˣ, ∀ i, e v i = s * e v0 i := by
        intro v p
        induction p with
        | nil => exact ⟨1, fun i => by simp⟩
        | cons h p ih =>
          obtain ⟨s, hs⟩ := ih
          obtain ⟨s', hs'⟩ := step _ _ h.symm
          exact ⟨s' * s, fun i => by rw [hs', hs, mul_assoc]⟩
      refine ⟨e v0, fun v => ?_⟩
      obtain ⟨p⟩ := T.isTree.isConnected.preconnected v v0
      obtain ⟨s, hs⟩ := conn v p
      refine ⟨s, fun i => ?_⟩
      simp only [act]
      rw [he, hs, Units.val_mul, C_mul, mul_assoc]
    · intro t
      constructor
      · intro h
        obtain ⟨v0⟩ := T.isTree.isConnected.nonempty
        obtain ⟨c, hc⟩ := h v0
        refine ⟨c, fun i => Units.ext ?_⟩
        exact C_injective _ _ (mul_right_cancel₀ (hne v0 i) (hc i))
      · rintro ⟨s, hs⟩ v
        exact ⟨s, fun i => by simp only [act]; rw [hs i]⟩
