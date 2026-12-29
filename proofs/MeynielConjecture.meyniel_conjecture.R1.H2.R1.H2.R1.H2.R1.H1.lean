import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open MeynielConjecture

namespace MeynielH1Proof

private def combine {V : Type} {d m : ℕ} (x : Fin d → V) (u : Fin m → V) : Fin (d + m) → V :=
  fun k => if h : k.val < d then x ⟨k.val, h⟩ else u ⟨k.val - d, by omega⟩

private lemma combine_left {V : Type} {d m : ℕ} (x : Fin d → V) (u : Fin m → V) (i : Fin d) :
    combine x u ⟨i.val, Nat.lt_add_right m i.isLt⟩ = x i := by
  simp [combine, i.isLt]

private lemma combine_right {V : Type} {d m : ℕ} (x : Fin d → V) (u : Fin m → V) (j : Fin m) :
    combine x u ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩ = u j := by
  have h : ¬ d + j.val < d := by omega
  simp [combine, h]

private lemma step_refl {V : Type} (G : SimpleGraph V) (x : V) : Step G x x :=
  Or.inl rfl

private lemma step_symm {V : Type} (G : SimpleGraph V) {x y : V} (h : Step G x y) : Step G y x := by
  rcases h with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj.symm

private lemma combine_step {V : Type} (G : SimpleGraph V) {d m : ℕ}
    {x x' : Fin d → V} {u u' : Fin m → V}
    (hx : ∀ i, Step G (x i) (x' i)) (hu : ∀ j, Step G (u j) (u' j)) :
    ∀ k : Fin (d + m), Step G (combine x u k) (combine x' u' k) := by
  intro k
  unfold combine
  split_ifs with h
  · exact hx ⟨k.val, h⟩
  · exact hu ⟨k.val - d, by omega⟩

private lemma copsCatchWithin_mono {V : Type} (G : SimpleGraph V) {k : ℕ} :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ (c : Fin k → V) (r : V),
      CopsCatchWithin G k t₁ c r → CopsCatchWithin G k t₂ c r := by
  intro t₁
  induction t₁ with
  | zero =>
    intro t₂ _ c r h
    cases t₂ with
    | zero => exact h
    | succ t₂ => exact Or.inl h
  | succ t₁ ih =>
    intro t₂ hle c r h
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      rcases h with h0 | ⟨c', hstep, h0 | hall⟩
      · exact Or.inl h0
      · exact Or.inr ⟨c', hstep, Or.inl h0⟩
      · exact Or.inr ⟨c', hstep, Or.inr fun r' hr' => ih (Nat.le_of_succ_le_succ hle) c' r' (hall r' hr')⟩

private def Caught {V : Type} (G : SimpleGraph V) (k : ℕ) (c : Fin k → V) (r : V) : Prop :=
  ∃ t : ℕ, CopsCatchWithin G k t c r

private lemma caught_of_here {V : Type} (G : SimpleGraph V) {k : ℕ} {c : Fin k → V} {r : V}
    (h : ∃ i, c i = r) : Caught G k c r :=
  ⟨0, h⟩

private lemma caught_of_step {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    {c c' : Fin k → V} {r : V}
    (hstep : ∀ i, Step G (c i) (c' i))
    (hnext : (∃ i, c' i = r) ∨ ∀ r', Step G r r' → Caught G k c' r') :
    Caught G k c r := by
  classical
  rcases hnext with h0 | hall
  · exact ⟨1, Or.inr ⟨c', hstep, Or.inl h0⟩⟩
  · let tOf : V → ℕ := fun r' => if h : Step G r r' then Classical.choose (hall r' h) else 0
    let T : ℕ := Finset.univ.sup tOf
    refine ⟨T + 1, Or.inr ⟨c', hstep, Or.inr fun r' hr' => ?_⟩⟩
    have hle : tOf r' ≤ T := Finset.le_sup (f := tOf) (Finset.mem_univ r')
    have hspec : CopsCatchWithin G k (tOf r') c' r' := by
      simp only [tOf, dif_pos hr']
      exact Classical.choose_spec (hall r' hr')
    exact copsCatchWithin_mono G hle c' r' hspec

private lemma not_step_of_not_caught {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    {c : Fin k → V} {r : V} (hsafe : ¬ Caught G k c r) (i : Fin k) :
    ¬ Step G (c i) r := by
  classical
  intro hst
  apply hsafe
  let c' : Fin k → V := Function.update c i r
  refine caught_of_step G (c' := c') ?_ (Or.inl ⟨i, by simp [c']⟩)
  intro j
  by_cases hj : j = i
  · subst hj; simpa [c'] using hst
  · simp [c', hj, step_refl]

private lemma evade_of_not_caught {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    {c c' : Fin k → V} {r : V} (hsafe : ¬ Caught G k c r)
    (hstep : ∀ i, Step G (c i) (c' i)) :
    ∃ z, Step G r z ∧ ¬ Caught G k c' z := by
  by_contra h
  push Not at h
  exact hsafe (caught_of_step G hstep (Or.inr h))

private lemma walk_step_of_adj_index {V : Type} (G : SimpleGraph V) {p : ℕ → V}
    (hp : ∀ j, Step G (p j) (p (j + 1))) {a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    Step G (p a) (p b) := by
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · have heq : b = a + 1 := by omega
    subst heq; exact hp a
  · exact step_refl G _
  · have heq : a = b + 1 := by omega
    subst heq; exact step_symm G (hp b)

private lemma test_step {V : Type} (G : SimpleGraph V) {f : V → V}
    (hf : ∃ (p : ℕ → V) (h : V → ℕ),
      (∀ j, Step G (p j) (p (j + 1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
      ∀ x, f x = p (h x))
    {x y : V} (hxy : Step G x y) : Step G (f x) (f y) := by
  obtain ⟨p, h, hp, hh, hfeq⟩ := hf
  rw [hfeq x, hfeq y]
  exact walk_step_of_adj_index G hp (hh x y hxy) (hh y x (step_symm G hxy))

private lemma component_connected {V : Type} (G : SimpleGraph V) (A : Set V)
    {r₀ : V} (hr₀ : r₀ ∈ A) :
    let s : Set V := {w | ∃ hw : w ∈ A, (G.induce A).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}
    (G.induce s).Connected := by
  intro s
  have hr₀s : r₀ ∈ s := ⟨hr₀, SimpleGraph.Reachable.refl _⟩
  have : Nonempty s := ⟨⟨r₀, hr₀s⟩⟩
  refine ⟨fun a b => ?_⟩
  have lift : ∀ {x y : A}, (G.induce A).Walk x y →
      (hx : (G.induce A).Reachable ⟨r₀, hr₀⟩ x) →
      (hy : (G.induce A).Reachable ⟨r₀, hr₀⟩ y) →
      (G.induce s).Reachable ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩ := by
    intro x y w
    induction w with
    | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
    | @cons u v z huv w ih =>
      intro hu hz
      have hv : (G.induce A).Reachable ⟨r₀, hr₀⟩ v := hu.trans huv.reachable
      have hadj : (G.induce s).Adj ⟨u.val, u.property, hu⟩ ⟨v.val, v.property, hv⟩ := huv
      exact hadj.reachable.trans (ih hv hz)
  have hreach : (G.induce A).Reachable ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩ :=
    a.property.2.symm.trans b.property.2
  obtain ⟨w⟩ := hreach
  exact lift w a.property.2 b.property.2

private lemma component_closed {V : Type} (G : SimpleGraph V) (A : Set V)
    {r₀ : V} (hr₀ : r₀ ∈ A) :
    let s : Set V := {w | ∃ hw : w ∈ A, (G.induce A).Reachable ⟨r₀, hr₀⟩ ⟨w, hw⟩}
    ∀ {a b : V}, a ∈ s → b ∈ A → Step G a b → b ∈ s := by
  intro s a b ha hb hstep
  rcases hstep with rfl | hadj
  · exact ha
  · refine ⟨hb, ha.2.trans ?_⟩
    exact (show (G.induce A).Adj ⟨a, ha.1⟩ ⟨b, hb⟩ from hadj).reachable

private lemma exists_closer_step {V : Type} (G : SimpleGraph V) (hG : G.Connected)
    {a b : V} (hne : a ≠ b) :
    ∃ a', Step G a a' ∧ G.dist a' b < G.dist a b := by
  obtain ⟨w, hw⟩ := (hG a b).exists_walk_length_eq_dist
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ c _ hac w' =>
    refine ⟨c, Or.inr hac, ?_⟩
    have hle : G.dist c b ≤ w'.length := SimpleGraph.dist_le w'
    simp only [SimpleGraph.Walk.length_cons] at hw
    omega

private lemma catch_in_component {V : Type} [Fintype V] (G : SimpleGraph V) {d m : ℕ}
    {R : (Fin d → V) → Set V}
    (hR_def : ∀ x r, r ∉ R x → ∀ u : Fin m → V, Caught G (d + m) (combine x u) r)
    {f : Fin d → V → V}
    (hf : ∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
      (∀ j, Step G (p j) (p (j + 1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
      ∀ x, f i x = p (h x))
    (A : Set V)
    (hA_def : ∀ z r, Step G z r → r ∈ R (fun i => f i z) → r ∈ A)
    {s : Set V}
    (hs_closed : ∀ {a b : V}, a ∈ s → b ∈ A → Step G a b → b ∈ s) :
    ∀ (t : ℕ) (u : Fin m → s) (z : V) (r : s),
      Step G z r.val →
      CopsCatchWithin (G.induce s) m t u r →
      Caught G (d + m) (combine (fun i => f i z) (fun j => (u j).val)) r.val := by
  intro t
  induction t with
  | zero =>
    rintro u z r _ ⟨j, hj⟩
    refine caught_of_here G ⟨⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩, ?_⟩
    rw [combine_right, hj]
  | succ t ih =>
    intro u z r hzr hcatch
    rcases hcatch with ⟨j, hj⟩ | ⟨u', hstep_u, ⟨j, hj⟩ | hall⟩
    · refine caught_of_here G ⟨⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩, ?_⟩
      rw [combine_right, hj]
    · refine caught_of_step G
        (c' := combine (fun i => f i r.val) (fun j => (u' j).val))
        (combine_step G (fun i => test_step G (hf i) hzr) (fun j => ?_))
        (Or.inl ⟨⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩, by rw [combine_right, hj]⟩)
      rcases hstep_u j with heq | hadj
      · exact Or.inl (congrArg Subtype.val heq)
      · exact Or.inr hadj
    · refine caught_of_step G
        (c' := combine (fun i => f i r.val) (fun j => (u' j).val))
        (combine_step G (fun i => test_step G (hf i) hzr) (fun j => ?_))
        (Or.inr fun r' hr' => ?_)
      · rcases hstep_u j with heq | hadj
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr hadj
      · by_cases hr'A : r' ∈ A
        · have hr's : r' ∈ s := hs_closed r.property hr'A hr'
          have hstep_s : Step (G.induce s) r ⟨r', hr's⟩ := by
            rcases hr' with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr hadj
          exact ih u' r.val ⟨r', hr's⟩ hr' (hall ⟨r', hr's⟩ hstep_s)
        · have hnotR : r' ∉ R (fun i => f i r.val) := fun hR => hr'A (hA_def r.val r' hr' hR)
          exact hR_def (fun i => f i r.val) r' hnotR (fun j => (u' j).val)

private lemma move_hunters_and_catch {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    {d m : ℕ}
    {R : (Fin d → V) → Set V}
    (hR_def : ∀ x r, r ∉ R x → ∀ u : Fin m → V, Caught G (d + m) (combine x u) r)
    {f : Fin d → V → V}
    (hf : ∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
      (∀ j, Step G (p j) (p (j + 1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
      ∀ x, f i x = p (h x))
    (A : Set V)
    (hA_def : ∀ z r, Step G z r → r ∈ R (fun i => f i z) → r ∈ A)
    {s : Set V}
    (hs_closed : ∀ {a b : V}, a ∈ s → b ∈ A → Step G a b → b ∈ s)
    (hwin : CopsWin (G.induce s) m) :
    ∀ (D : ℕ) (u : Fin m → V) (z : V) (r : s),
      (∑ j : Fin m, G.dist (u j) (Classical.choose hwin j).val) = D →
      Step G z r.val →
      Caught G (d + m) (combine (fun i => f i z) u) r.val := by
  classical
  let u₀ : Fin m → s := Classical.choose hwin
  have hu₀ : ∀ r : s, ∃ t, CopsCatchWithin (G.induce s) m t u₀ r := Classical.choose_spec hwin
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro u z r hD hzr
    change (∑ j : Fin m, G.dist (u j) (u₀ j).val) = D at hD
    by_cases hD0 : D = 0
    · have hu_eq : u = fun j => (u₀ j).val := by
        funext j
        have hj0 : G.dist (u j) (u₀ j).val = 0 := by
          have hle : G.dist (u j) (u₀ j).val ≤ D := by
            rw [← hD]
            exact Finset.single_le_sum (f := fun j : Fin m => G.dist (u j) (u₀ j).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hj0).resolve_right
          (not_not.mpr (hG (u j) (u₀ j).val))
      rw [hu_eq]
      obtain ⟨t, ht⟩ := hu₀ r
      exact catch_in_component G hR_def hf A hA_def hs_closed t u₀ z r hzr ht
    · have hex : ∃ j : Fin m, u j ≠ (u₀ j).val := by
        by_contra hall
        push Not at hall
        have hsum : (∑ j : Fin m, G.dist (u j) (u₀ j).val) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [hall j, SimpleGraph.dist_self]
        omega
      let stepOne : ∀ j : Fin m, {v : V // Step G (u j) v ∧
          (u j ≠ (u₀ j).val → G.dist v (u₀ j).val < G.dist (u j) (u₀ j).val) ∧
          G.dist v (u₀ j).val ≤ G.dist (u j) (u₀ j).val} := fun j =>
        if hne : u j = (u₀ j).val then
          ⟨u j, step_refl G _, fun h => absurd hne h, le_rfl⟩
        else
          let hcl := exists_closer_step G hG hne
          ⟨Classical.choose hcl, (Classical.choose_spec hcl).1,
            fun _ => (Classical.choose_spec hcl).2, (Classical.choose_spec hcl).2.le⟩
      let u' : Fin m → V := fun j => (stepOne j).val
      have hlt : (∑ j : Fin m, G.dist (u' j) (u₀ j).val) < D := by
        rw [← hD]
        obtain ⟨j₀, hj₀⟩ := hex
        exact Finset.sum_lt_sum (fun j _ => (stepOne j).property.2.2)
          ⟨j₀, Finset.mem_univ j₀, (stepOne j₀).property.2.1 hj₀⟩
      refine caught_of_step G
        (c' := combine (fun i => f i r.val) u')
        (combine_step G (fun i => test_step G (hf i) hzr) (fun j => (stepOne j).property.1))
        (Or.inr fun r' hr' => ?_)
      by_cases hr'A : r' ∈ A
      · have hr's : r' ∈ s := hs_closed r.property hr'A hr'
        exact ih _ hlt u' r.val ⟨r', hr's⟩ rfl hr'
      · have hnotR : r' ∉ R (fun i => f i r.val) := fun hR => hr'A (hA_def r.val r' hr' hR)
        exact hR_def (fun i => f i r.val) r' hnotR u'

private lemma sync_trackers_and_catch {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    {d m : ℕ}
    {R : (Fin d → V) → Set V}
    (hR_def : ∀ x r, r ∉ R x → ∀ u : Fin m → V, Caught G (d + m) (combine x u) r)
    {f : Fin d → V → V}
    (p : Fin d → ℕ → V) (h : Fin d → V → ℕ)
    (hp : ∀ i j, Step G (p i j) (p i (j + 1)))
    (hh : ∀ i x y, Step G x y → h i x ≤ h i y + 1)
    (hfeq : ∀ i x, f i x = p i (h i x))
    (A : Set V)
    (hA_def : ∀ z r, Step G z r → r ∈ R (fun i => f i z) → r ∈ A)
    (hwin_all : ∀ s : Set V, s ⊆ A → (G.induce s).Connected → CopsWin (G.induce s) m) :
    let H : ℕ := Finset.univ.sup fun i : Fin d => Finset.univ.sup (h i)
    ∀ (Φ : ℕ) (synced : Fin d → Bool) (k : Fin d → ℕ) (u : Fin m → V) (r : V),
      (∀ i, if synced i then ∃ z, Step G z r ∧ k i = h i z else k i ≤ h i r) →
      (∑ i : Fin d, if synced i then 0 else H + 1 - k i) = Φ →
      Caught G (d + m) (combine (fun i => p i (k i)) u) r := by
  classical
  intro H
  have hleH : ∀ i x, h i x ≤ H := fun i x =>
    (Finset.le_sup (f := h i) (Finset.mem_univ x)).trans
      (Finset.le_sup (f := fun j : Fin d => Finset.univ.sup (h j)) (Finset.mem_univ i))
  have hf : ∀ i, ∃ (p' : ℕ → V) (h' : V → ℕ),
      (∀ j, Step G (p' j) (p' (j + 1))) ∧ (∀ x y, Step G x y → h' x ≤ h' y + 1) ∧
      ∀ x, f i x = p' (h' x) :=
    fun i => ⟨p i, h i, hp i, hh i, hfeq i⟩
  intro Φ
  induction Φ using Nat.strong_induction_on with
  | _ Φ ih =>
    intro synced k u r hinv hΦ
    by_cases hΦ0 : Φ = 0
    · have hall_sync : ∀ i, synced i = true := by
        intro i
        by_contra hns
        have hfalse : synced i = false := Bool.eq_false_iff.mpr hns
        have hki : k i ≤ h i r := by simpa [hfalse] using hinv i
        have hkiH : k i ≤ H := hki.trans (hleH i r)
        have hle : H + 1 - k i ≤ Φ := by
          rw [← hΦ]
          simpa [hfalse] using Finset.single_le_sum (s := Finset.univ)
            (f := fun j : Fin d => if synced j then 0 else H + 1 - k j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hstep_p : ∀ i, Step G (p i (k i)) (f i r) := by
        intro i
        obtain ⟨z, hzr, hki⟩ := by simpa [hall_sync i] using hinv i
        rw [hki, hfeq i r]
        exact walk_step_of_adj_index G (hp i) (hh i z r hzr) (hh i r z (step_symm G hzr))
      refine caught_of_step G
        (c' := combine (fun i => f i r) u)
        (combine_step G hstep_p (fun _ => step_refl G _))
        (Or.inr fun r' hr' => ?_)
      by_cases hr'A : r' ∈ A
      · let s : Set V := {w | ∃ hw : w ∈ A, (G.induce A).Reachable ⟨r', hr'A⟩ ⟨w, hw⟩}
        have hs_sub : s ⊆ A := fun _ hw => hw.1
        have hs_conn : (G.induce s).Connected := component_connected G A hr'A
        have hs_closed : ∀ {a b : V}, a ∈ s → b ∈ A → Step G a b → b ∈ s :=
          fun ha hb hst => component_closed G A hr'A ha hb hst
        have hwin := hwin_all s hs_sub hs_conn
        have hr's : r' ∈ s := ⟨hr'A, SimpleGraph.Reachable.refl _⟩
        exact move_hunters_and_catch G hG hR_def hf A hA_def hs_closed hwin
          _ u r ⟨r', hr's⟩ rfl hr'
      · have hnotR : r' ∉ R (fun i => f i r) := fun hR => hr'A (hA_def r r' hr' hR)
        exact hR_def (fun i => f i r) r' hnotR u
    · have hex_unsync : ∃ i₀ : Fin d, synced i₀ = false := by
        by_contra hall
        push Not at hall
        have hsum : (∑ i : Fin d, if synced i then 0 else H + 1 - k i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have ht : synced i = true := Bool.eq_true_of_not_eq_false (hall i)
          simp [ht]
        omega
      let k' : Fin d → ℕ := fun i =>
        if synced i then h i r else if k i = h i r then h i r else k i + 1
      have hstep_p : ∀ i, Step G (p i (k i)) (p i (k' i)) := by
        intro i
        by_cases hs : synced i = true
        · obtain ⟨z, hzr, hki⟩ := by simpa [hs] using hinv i
          simp only [k', hs, ite_true]
          rw [hki]
          exact walk_step_of_adj_index G (hp i) (hh i z r hzr) (hh i r z (step_symm G hzr))
        · have hfalse : synced i = false := Bool.eq_false_iff.mpr hs
          have hki : k i ≤ h i r := by simpa [hfalse] using hinv i
          simp only [k', hfalse, Bool.false_eq_true, ite_false]
          split_ifs with heq
          · rw [heq]; exact step_refl G _
          · exact hp i (k i)
      refine caught_of_step G
        (c' := combine (fun i => p i (k' i)) u)
        (combine_step G hstep_p (fun _ => step_refl G _))
        (Or.inr fun r' hr' => ?_)
      let synced' : Fin d → Bool := fun i =>
        synced i || decide (k' i = h i r)
      have hinv' : ∀ i, if synced' i then ∃ z, Step G z r' ∧ k' i = h i z else k' i ≤ h i r' := by
        intro i
        by_cases hs : synced i = true
        · have hs' : synced' i = true := by simp [synced', hs]
          simp only [hs', ite_true]
          exact ⟨r, hr', by simp [k', hs]⟩
        · have hfalse : synced i = false := Bool.eq_false_iff.mpr hs
          have hki : k i ≤ h i r := by simpa [hfalse] using hinv i
          by_cases heq : k' i = h i r
          · have hs' : synced' i = true := by simp [synced', heq]
            simp only [hs', ite_true]
            exact ⟨r, hr', heq⟩
          · have hs' : synced' i = false := by simp [synced', hfalse, heq]
            simp only [hs', Bool.false_eq_true, ite_false]
            have hne : k i ≠ h i r := by
              intro h1
              apply heq
              simp [k', hfalse, h1]
            have hk'eq : k' i = k i + 1 := by simp [k', hfalse, hne]
            have hlt : k i + 1 < h i r := by omega
            have hstep_h : h i r ≤ h i r' + 1 := hh i r r' hr'
            omega
      have hΦ_lt : (∑ i : Fin d, if synced' i then 0 else H + 1 - k' i) < Φ := by
        rw [← hΦ]
        have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin d)),
            (if synced' i then 0 else H + 1 - k' i) ≤ (if synced i then 0 else H + 1 - k i) := by
          intro i _
          by_cases hs : synced i = true
          · have hs' : synced' i = true := by simp [synced', hs]
            simp [hs, hs']
          · have hfalse : synced i = false := Bool.eq_false_iff.mpr hs
            have hki : k i ≤ h i r := by simpa [hfalse] using hinv i
            by_cases hs' : synced' i = true
            · simp [hs', hfalse]
            · have hf' : synced' i = false := Bool.eq_false_iff.mpr hs'
              have hne : k i ≠ h i r := by
                intro h1
                apply hs'
                simp [synced', k', hfalse, h1]
              have hk'eq : k' i = k i + 1 := by simp [k', hfalse, hne]
              simp only [hf', hfalse, Bool.false_eq_true, ite_false, hk'eq]
              omega
        obtain ⟨i₀, hi₀⟩ := hex_unsync
        refine Finset.sum_lt_sum hle_each ⟨i₀, Finset.mem_univ i₀, ?_⟩
        have hki₀ : k i₀ ≤ h i₀ r := by simpa [hi₀] using hinv i₀
        have hki₀H : k i₀ ≤ H := hki₀.trans (hleH i₀ r)
        by_cases hs' : synced' i₀ = true
        · simp only [hs', hi₀, ite_true, Bool.false_eq_true, ite_false]
          omega
        · have hf' : synced' i₀ = false := Bool.eq_false_iff.mpr hs'
          have hne : k i₀ ≠ h i₀ r := by
            intro h1
            apply hs'
            simp [synced', k', hi₀, h1]
          have hk'eq : k' i₀ = k i₀ + 1 := by simp [k', hi₀, hne]
          simp only [hf', hi₀, Bool.false_eq_true, ite_false, hk'eq]
          omega
      exact ih _ hΦ_lt synced' k' u r' hinv' rfl

end MeynielH1Proof

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G hG d m hfail
  let R : (Fin d → V) → Set V := fun x =>
    {r | ∃ u : Fin m → V, ¬ MeynielH1Proof.Caught G (d + m) (MeynielH1Proof.combine x u) r}
  refine ⟨R, ⟨?_, ?_⟩, ?_⟩
  · intro x r ⟨u, hsafe⟩ i
    have := MeynielH1Proof.not_step_of_not_caught G hsafe ⟨i.val, Nat.lt_add_right m i.isLt⟩
    rwa [MeynielH1Proof.combine_left] at this
  · intro x r ⟨u, hsafe⟩ y hxy
    obtain ⟨z, hrz, hsafe'⟩ := MeynielH1Proof.evade_of_not_caught G hsafe
      (MeynielH1Proof.combine_step G hxy (fun _ => MeynielH1Proof.step_refl G _))
    exact ⟨z, hrz, u, hsafe'⟩
  · intro f hf
    let A : Set V := {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)}
    by_contra hno
    push Not at hno
    apply hfail
    choose p hp_ex using hf
    choose h hh_all using hp_ex
    have hp : ∀ i j, Step G (p i j) (p i (j + 1)) := fun i => (hh_all i).1
    have hh : ∀ i x y, Step G x y → h i x ≤ h i y + 1 := fun i => (hh_all i).2.1
    have hfeq : ∀ i x, f i x = p i (h i x) := fun i => (hh_all i).2.2
    let v₀ : V := hG.nonempty.some
    refine ⟨MeynielH1Proof.combine (fun i => p i 0) (fun _ => v₀), fun r => ?_⟩
    exact MeynielH1Proof.sync_trackers_and_catch G hG
      (fun x w hnotR u => by
        by_contra hnc
        exact hnotR ⟨u, hnc⟩)
      p h hp hh hfeq A
      (fun z w hzw hwR => ⟨z, hzw, hwR⟩)
      hno
      _ (fun _ => false) (fun _ => 0) (fun _ => v₀) r
      (fun i => by simp)
      rfl
