import OMAReductions.R_arxiv_2008_00573_R1

-- Reduction arxiv-2008.00573.R1.H2.R2 of step arxiv-2008.00573.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_arxiv_2008_00573_R1_H2_R2

open OMA.S_arxiv_2008_00573 Finset

-- Only 25 degree profiles remain for e ≤ 9 up to reordering and duality.
def H1 : Prop :=
  ∀ (e n m : ℕ), 8 ≤ e → e ≤ 9 → 3 ≤ n → n ≤ m → n+m = e →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2*e → (∑ j, t j) = 2*e →
      (∀ I : Finset (Fin n), ∀ J : Finset (Fin m),
        e+8 ≤ I.card*J.card + (∑ i ∈ Iᶜ, d i) + (∑ j ∈ Jᶜ, t j)) →
      ∃ N : FlagMap e, HasDegrees N d t ∧ ¬ IsOrientable N

-- Remaining torus case. Repeated incidences must all admit cuts.
def H2 : Prop :=
  ∀ (e n m : ℕ), 10 ≤ e → 3 ≤ n → n ≤ m → 8 ≤ n+m → n+m = e →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2*e → (∑ j, t j) = 2*e →
      (∀ I : Finset (Fin n), ∀ J : Finset (Fin m),
        2*e+8 ≤ I.card*J.card + (∑ i ∈ Iᶜ, d i) + (∑ j ∈ Jᶜ, t j) + n + m) →
      ∀ (M : FlagMap e) (v : Flag e → Fin n) (w : Flag e → Fin m) (c : Flag e → Bool),
      (∀ a b, v a = v b ↔ SameOrbit M.move {1,2} a b) →
      (∀ a b, w a = w b ↔ SameOrbit M.move {0,1} a b) →
      (∀ i, {a | v a = i}.ncard = 2*d i) → (∀ j, {a | w a = j}.ncard = 2*t j) →
      (∀ i a, c (M.move i a) ≠ c a) →
      2*e+8 ≤ (univ.image (fun a => (v a,w a))).card + n + m →
      (∀ x y, c x = true → c y = true → x ≠ y → v x = v y → w x = w y →
      ∃ f : Flag e → Bool, (∀ a, f (M.move 0 a) = f a) ∧ (∀ a, f (M.move 2 a) = f a) ∧
        ∀ a, c a = true → (f (M.move 1 a) ≠ f a ↔ a = x ∨ a = y)) →
      ∃ N : FlagMap e, HasDegrees N d t ∧ ¬ IsOrientable N

-- Negative Euler characteristic case. Repeated incidences must all admit cuts.
def H3 : Prop :=
  ∀ (e n m : ℕ), 10 ≤ e → 3 ≤ n → n ≤ m → 8 ≤ n+m → n+m+2 ≤ e → (n+m)%2 = e%2 →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2*e → (∑ j, t j) = 2*e →
      (∀ I : Finset (Fin n), ∀ J : Finset (Fin m),
        2*e+8 ≤ I.card*J.card + (∑ i ∈ Iᶜ, d i) + (∑ j ∈ Jᶜ, t j) + n + m) →
      ∀ (M : FlagMap e) (v : Flag e → Fin n) (w : Flag e → Fin m) (c : Flag e → Bool),
      (∀ a b, v a = v b ↔ SameOrbit M.move {1,2} a b) →
      (∀ a b, w a = w b ↔ SameOrbit M.move {0,1} a b) →
      (∀ i, {a | v a = i}.ncard = 2*d i) → (∀ j, {a | w a = j}.ncard = 2*t j) →
      (∀ i a, c (M.move i a) ≠ c a) →
      2*e+8 ≤ (univ.image (fun a => (v a,w a))).card + n + m →
      (∀ x y, c x = true → c y = true → x ≠ y → v x = v y → w x = w y →
      ∃ f : Flag e → Bool, (∀ a, f (M.move 0 a) = f a) ∧ (∀ a, f (M.move 2 a) = f a) ∧
        ∀ a, c a = true → (f (M.move 1 a) ≠ f a ↔ a = x ∨ a = y)) →
      ∃ N : FlagMap e, HasDegrees N d t ∧ ¬ IsOrientable N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1b8bdbb15fb4e38384d004767c4551dd5c0ccb1/reductions/arxiv-2008.00573.R1.H2.R1.lean#L90-L324 (via LTS Wiki)
-- Credit: @adammcarter
-- Adapted from sameOrbit_symm, rtg_lift and the colour balance argument in twist.
-- The local corner swap also occurs in the following earlier reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1b8bdbb15fb4e38384d004767c4551dd5c0ccb1/reductions/arxiv-2008.00573.R1.H2.R1.H1.R1.lean#L154-L310 (via LTS Wiki)
lemma cornerSymm153 {e : ℕ} (mv : Fin 3 → Flag e → Flag e)
    (hinv : ∀ i, Function.Involutive (mv i)) (I : Finset (Fin 3)) {a b : Flag e}
    (h : SameOrbit mv I a b) : SameOrbit mv I b a := by
  unfold SameOrbit at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨i, hi, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨i, hi, hinv i _⟩ ih

lemma cornerTransfer153 {e : ℕ} (u v : Fin 3 → Flag e → Flag e)
    (hv : ∀ i, Function.Involutive (v i)) (I : Finset (Fin 3))
    (x : Flag e) (E : Flag e → Prop)
    (seen : ∀ a, E a → SameOrbit v I x a)
    (closed : ∀ a, E a → E (u 1 a))
    (agree : ∀ i a, ¬ (i = 1 ∧ E a) → u i a = v i a)
    {a b : Flag e} (h : SameOrbit u I a b) : SameOrbit v I a b := by
  unfold SameOrbit at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z _ _ hst ih =>
    obtain ⟨i, hi, rfl⟩ := hst
    by_cases hz : i = 1 ∧ E z
    · obtain ⟨rfl, mem⟩ := hz
      exact ih.trans ((cornerSymm153 v hv I (seen z mem)).trans (seen _ (closed z mem)))
    · exact ih.tail ⟨i, hi, (agree i z hz).symm⟩

lemma cornerBridge153 {e : ℕ} (M : FlagMap e) (c : Flag e → Bool)
    (hc : ∀ i a, c (M.move i a) ≠ c a) (x y : Flag e) (hx : c x = true)
    (hy : c y = true) (ne : x ≠ y) (E : Flag e → Prop)
    (hE : ∀ a, E a ↔ a = x ∨ a = y ∨ a = M.move 1 x ∨ a = M.move 1 y)
    (closed : ∀ a, E a → E (M.move 1 a))
    (mv : Fin 3 → Flag e → Flag e) (xy : mv 1 x = y) (back : mv 1 (M.move 1 y) = M.move 1 x)
    (agree : ∀ i a, ¬ (i = 1 ∧ E a) → mv i a = M.move i a)
    (I : Finset (Fin 3)) (j : Fin 3) (h1 : 1 ∈ I) (hj : j ∈ I) (jne : j ≠ 1) :
    SameOrbit mv I x (M.move 1 x) := by
  classical
  by_contra hk
  have hk' : ¬ SameOrbit mv I x (M.move 1 y) := fun h =>
    hk (Relation.ReflTransGen.tail h ⟨1, h1, back⟩)
  let A := univ.filter (fun a => SameOrbit mv I x a)
  have memA (a) : a ∈ A ↔ SameOrbit mv I x a := by simp [A]
  let σ : Flag e → ℤ := fun a => if c a then 1 else -1
  have flip (a b : Flag e) (hab : c b ≠ c a) : σ a + σ b = 0 := by
    cases ha : c a <;> cases hb : c b <;> simp [σ, ha, hb] at hab ⊢
  have hA : ∑ a ∈ A, σ a = 0 := by
    refine sum_involution (fun a _ => M.move j a) (fun a _ => flip _ _ (hc j a))
      (fun a _ _ => M.noFixedPoint j a) (fun a ha => ?_) (fun a _ => M.involutive j a)
    rw [memA] at ha ⊢
    exact Relation.ReflTransGen.tail ha ⟨j, hj, agree j a (fun h => jne h.1)⟩
  have hN : ∑ a ∈ A.filter (fun a => ¬ E a), σ a = 0 := by
    refine sum_involution (fun a _ => M.move 1 a) (fun a _ => flip _ _ (hc 1 a))
      (fun a _ _ => M.noFixedPoint 1 a) (fun a ha => ?_) (fun a _ => M.involutive 1 a)
    rw [mem_filter, memA] at ha ⊢
    refine ⟨Relation.ReflTransGen.tail ha.1 ⟨1, h1, agree 1 a (fun h => ha.2 h.2)⟩, ?_⟩
    intro he
    have := closed _ he
    rw [M.involutive 1 a] at this
    exact ha.2 this
  have hAE : A.filter E = {x, y} := by
    ext a
    rw [mem_filter, memA, mem_insert, mem_singleton, hE]
    constructor
    · rintro ⟨hxa, h | h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hxa) hk
      · exact absurd (h ▸ hxa) hk'
    · rintro (rfl | rfl)
      · exact ⟨Relation.ReflTransGen.refl, Or.inl rfl⟩
      · exact ⟨Relation.ReflTransGen.single ⟨1,h1,xy⟩, Or.inr (Or.inl rfl)⟩
  have hsplit := sum_filter_add_sum_filter_not A E σ
  rw [hA, hAE, sum_pair ne, hN] at hsplit
  norm_num [σ, hx, hy] at hsplit

theorem corner153 {e : ℕ} (M : FlagMap e) (c : Flag e → Bool)
    (hc : ∀ i a, c (M.move i a) ≠ c a) (x y : Flag e) (hx : c x = true)
    (hy : c y = true) (ne : x ≠ y) (hv : SameOrbit M.move {1,2} x y)
    (hf : SameOrbit M.move {0,1} x y) :
    ∃ N : FlagMap e,
      (∀ a b, SameOrbit N.move {1,2} a b ↔ SameOrbit M.move {1,2} a b) ∧
      (∀ a b, SameOrbit N.move {0,1} a b ↔ SameOrbit M.move {0,1} a b) ∧
      (∀ a, N.move 0 a = M.move 0 a) ∧ (∀ a, N.move 2 a = M.move 2 a) ∧
      N.move 1 x = y ∧
      (∀ a, c a = true → a ≠ x → a ≠ y → N.move 1 a = M.move 1 a) := by
  classical
  have inv : ∀ i a, M.move i (M.move i a) = a := fun i a => M.involutive i a
  have Xx := M.noFixedPoint 1 x
  have Yy := M.noFixedPoint 1 y
  have Xy : M.move 1 x ≠ y := fun eq => hc 1 x (by rw [eq, hy, hx])
  have Yx : M.move 1 y ≠ x := fun eq => hc 1 y (by rw [eq, hx, hy])
  have XY : M.move 1 x ≠ M.move 1 y := fun eq => ne ((M.involutive 1).injective eq)
  obtain ⟨E, hE⟩ : ∃ E : Flag e → Prop, ∀ a,
      E a ↔ a = x ∨ a = y ∨ a = M.move 1 x ∨ a = M.move 1 y := ⟨_, fun _ => Iff.rfl⟩
  have closed (a) (ha : E a) : E (M.move 1 a) := by
    rw [hE] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (inv 1 _)
    · exact Or.inr (Or.inl (inv 1 _))
  obtain ⟨mv, xy, yx, XY', YX', agree⟩ : ∃ mv : Fin 3 → Flag e → Flag e,
      mv 1 x = y ∧ mv 1 y = x ∧ mv 1 (M.move 1 x) = M.move 1 y ∧
      mv 1 (M.move 1 y) = M.move 1 x ∧
      ∀ i a, ¬ (i = 1 ∧ E a) → mv i a = M.move i a := by
    refine ⟨fun i a => if i = 1 then
      if a = x then y else if a = y then x else
      if a = M.move 1 x then M.move 1 y else if a = M.move 1 y then M.move 1 x else M.move 1 a
      else M.move i a, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [ne.symm]
    · simp [Xx, Xy]
    · simp [Yx, Yy, XY.symm]
    · intro i a ha
      by_cases hi : i = 1
      · subst i
        have h : ¬ E a := fun h => ha ⟨rfl, h⟩
        rw [hE] at h
        push Not at h
        simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
      · simp [hi]
  have closed' (a) (ha : E a) : E (mv 1 a) := by
    rw [hE] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl xy)
    · exact Or.inl yx
    · exact Or.inr (Or.inr (Or.inr XY'))
    · exact Or.inr (Or.inr (Or.inl YX'))
  have hinv : ∀ i, Function.Involutive (mv i) := by
    intro i a
    by_cases h : i = 1 ∧ E a
    · obtain ⟨rfl, ha⟩ := h
      rw [hE] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [xy, yx]
      · rw [yx, xy]
      · rw [XY', YX']
      · rw [YX', XY']
    · have h' : ¬ (i = 1 ∧ E (M.move i a)) := by
        rintro ⟨rfl, ha⟩
        have := closed _ ha
        rw [inv] at this
        exact h ⟨rfl, this⟩
      rw [agree i a h, agree i _ h', inv]
  have hnfp : ∀ i a, mv i a ≠ a := by
    intro i a
    by_cases h : i = 1 ∧ E a
    · obtain ⟨rfl, ha⟩ := h
      rw [hE] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [xy]; exact ne.symm
      · rw [yx]; exact ne
      · rw [XY']; exact XY.symm
      · rw [YX']; exact XY
    · rw [agree i a h]; exact M.noFixedPoint i a
  have orbit (I : Finset (Fin 3)) (j : Fin 3) (h1 : 1 ∈ I) (hj : j ∈ I)
      (jne : j ≠ 1) (reach : SameOrbit M.move I x y) (a b : Flag e) :
      SameOrbit mv I a b ↔ SameOrbit M.move I a b := by
    have oldE (u) (hu : E u) : SameOrbit M.move I x u := by
      rw [hE] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact reach
      · exact Relation.ReflTransGen.single ⟨1, h1, rfl⟩
      · exact Relation.ReflTransGen.tail reach ⟨1, h1, rfl⟩
    have bridge := cornerBridge153 M c hc x y hx hy ne E hE closed mv xy YX' agree I j h1 hj jne
    have newE (u) (hu : E u) : SameOrbit mv I x u := by
      rw [hE] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨1, h1, xy⟩
      · exact bridge
      · exact Relation.ReflTransGen.tail bridge ⟨1, h1, XY'⟩
    exact ⟨cornerTransfer153 mv M.move M.involutive I x E oldE closed' agree,
      cornerTransfer153 M.move mv hinv I x E newE closed (fun i a h => (agree i a h).symm)⟩
  have h0 (a) : mv 0 a = M.move 0 a := agree _ _ (by simp)
  have h2 (a) : mv 2 a = M.move 2 a := agree _ _ (by simp)
  have comm (a) : mv 0 (mv 2 a) = mv 2 (mv 0 a) := by
    simpa only [h0, h2] using M.commute a
  have four (a) : mv 0 (mv 2 a) ≠ a := by
    simpa only [h0, h2] using M.edgeOrbitSizeFour a
  have conn (a b) : SameOrbit mv univ a b :=
    (orbit univ 2 (mem_univ _) (mem_univ _) (by decide) (M.connected x y) a b).mpr (M.connected a b)
  refine ⟨⟨mv, hinv, hnfp, comm, four, conn⟩,
    orbit _ 2 (by decide) (by decide) (by decide) hv,
    orbit _ 0 (by decide) (by decide) (by decide) hf, h0, h2, xy, ?_⟩
  intro a ha nx ny
  apply agree
  rintro ⟨_, mem⟩
  rw [hE] at mem
  rcases mem with he | he | he | he
  · exact nx he
  · exact ny he
  · exact hc 1 x (by rw [← he, ha, hx])
  · exact hc 1 y (by rw [← he, ha, hy])


theorem diff153 {e : ℕ} (M N : FlagMap e) (c : Flag e → Bool)
    (hc : ∀ i a, c (M.move i a) ≠ c a) (x y : Flag e)
    (hx : c x = true) (hy : c y = true) (ne : x ≠ y)
    (m0 : ∀ a, N.move 0 a = M.move 0 a) (m2 : ∀ a, N.move 2 a = M.move 2 a)
    (m1 : N.move 1 x = y)
    (same : ∀ a, c a = true → a ≠ x → a ≠ y → N.move 1 a = M.move 1 a)
    (ho : IsOrientable N) :
    ∃ f : Flag e → Bool, (∀ a, f (M.move 0 a) = f a) ∧ (∀ a, f (M.move 2 a) = f a) ∧
      (∀ a, c a = true → (f (M.move 1 a) ≠ f a ↔ a = x ∨ a = y)) := by
  obtain ⟨d, hd⟩ := ho
  have flip {u v : Bool} (h : u ≠ v) : u = !v := by
    cases u <;> cases v <;> simp_all only [ne_eq, not_true_eq_false, Bool.not_false, Bool.not_true]
  let f (a : Flag e) := if c a = true then d a else !(d a)
  have different : f x ≠ f y := by
    have opp := hd 1 x
    rw [m1] at opp
    simpa only [f, hx, hy, if_true] using opp.symm
  have keep (i : Fin 3) (a : Flag e) (eq : N.move i a = M.move i a) : f (M.move i a) = f a := by
    have step := flip (hd i a)
    rw [eq] at step
    unfold f
    rw [step, flip (hc i a)]
    cases c a <;> simp
  have k0 (a) := keep 0 a (m0 a)
  have k2 (a) := keep 2 a (m2 a)
  have k1 (a : Flag e) (ca : c a = true) (ax : a ≠ x) (ay : a ≠ y) :
      f (M.move 1 a) = f a := keep 1 a (same a ca ax ay)
  let P : Equiv.Perm (Flag e) :=
    ⟨fun a => M.move 0 (M.move 1 a), fun a => M.move 1 (M.move 0 a),
      fun a => by dsimp only; rw [M.involutive 0, M.involutive 1],
      fun a => by dsimp only; rw [M.involutive 1, M.involutive 0]⟩
  let g (a : Flag e) : ℤ := if c a = true then (f a).toNat else 0
  let Δ (a : Flag e) := g (P a) - g a
  have cp (a : Flag e) : c (P a) = c a := by
    change c (M.move 0 (M.move 1 a)) = c a
    rw [flip (hc 0 _), flip (hc 1 _), Bool.not_not]
  have zero (a : Flag e) (ca : c a = true) : Δ a = 0 ↔ f (M.move 1 a) = f a := by
    unfold Δ g
    rw [cp, ca, if_pos rfl, if_pos rfl, sub_eq_zero]
    change ((f (M.move 0 (M.move 1 a))).toNat : ℤ) = (f a).toNat ↔ _
    rw [k0]
    cases f (M.move 1 a) <;> cases f a <;> decide
  have balance : Δ x + Δ y = 0 := by
    calc
      _ = ∑ a ∈ ({x,y} : Finset (Flag e)), Δ a := (sum_pair ne).symm
      _ = ∑ a, Δ a := by
        apply sum_subset (subset_univ _)
        intro a _ ha
        simp only [mem_insert, mem_singleton, not_or] at ha
        by_cases ca : c a = true
        · exact (zero a ca).mpr (k1 a ca ha.1 ha.2)
        · simp only [Δ, g, cp, if_neg ca, sub_self]
      _ = 0 := by
        unfold Δ
        rw [sum_sub_distrib, Equiv.sum_comp P g, sub_self]
  have no : ¬ (Δ x = 0 ∧ Δ y = 0) := by
    rintro ⟨zx, zy⟩
    have pos (a : Flag e) (ca : c a = true) : f (M.move 1 a) = f a := by
      by_cases ax : a = x
      · subst a
        exact (zero x hx).mp zx
      by_cases ay : a = y
      · subst a
        exact (zero y hy).mp zy
      exact k1 a ca ax ay
    have fixed (i : Fin 3) (a : Flag e) : f (M.move i a) = f a := by
      fin_cases i
      · exact k0 a
      · by_cases ca : c a = true
        · exact pos a ca
        have ca' : c (M.move 1 a) = true := by
          rw [flip (hc 1 a)]
          simp [ca]
        have eq := pos (M.move 1 a) ca'
        rw [M.involutive 1] at eq
        exact eq.symm
      · exact k2 a
    have through (a b : Flag e) (path : SameOrbit M.move univ a b) : f a = f b := by
      induction path with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨i, _, rfl⟩ := step
        exact ih.trans (fixed i _).symm
    exact different (through x y (M.connected x y))
  refine ⟨f, k0, k2, ?_⟩
  intro a ca
  constructor
  · intro hn
    by_contra! h
    exact hn (k1 a ca h.1 h.2)
  · rintro (rfl | rfl) same'
    · have := (zero a ca).mpr same'
      omega
    · have := (zero a ca).mpr same'
      omega

theorem cover153 {e n m : ℕ} (d : Fin n → ℕ) (t : Fin m → ℕ)
    (v : Flag e → Fin n) (w : Flag e → Fin m)
    (dv : ∀ i, {a | v a = i}.ncard = 2*d i) (dw : ∀ j, {a | w a = j}.ncard = 2*t j)
    (M : FlagMap e) (hv : ∀ a, v (M.move 1 a) = v a) (hw : ∀ a, w (M.move 1 a) = w a)
    (I : Finset (Fin n)) (J : Finset (Fin m)) :
    (univ.image (fun a => (v a,w a))).card ≤
      I.card * J.card + (∑ i ∈ Iᶜ, d i) + (∑ j ∈ Jᶜ, t j) := by
  let L := fun a => (v a, w a)
  have fixed (a : Flag e) : L (M.move 1 a) = L a := by simp [L, hv, hw]
  -- Each pair represented among the selected flags occurs there at least twice.
  have bound (r : ℕ) (u : Flag e → Fin r) (s : Fin r → ℕ) (K : Finset (Fin r))
      (du : ∀ i, {a | u a = i}.ncard = 2*s i) (hu : ∀ a, u (M.move 1 a) = u a) :
      ((univ.filter fun a => u a ∈ K).image L).card ≤ ∑ i ∈ K, s i := by
    let A := univ.filter fun a => u a ∈ K
    have fiber (b : Fin n × Fin m) (hb : b ∈ A.image L) :
        2 ≤ (A.filter fun a => L a = b).card := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have ha' : M.move 1 a ∈ A :=
        mem_filter.mpr ⟨mem_univ _, by rw [hu]; exact (mem_filter.mp ha).2⟩
      have sub : ({M.move 1 a, a} : Finset (Flag e)) ⊆ A.filter (fun z => L z = L a) := by
        simp [insert_subset_iff, ha, ha', fixed]
      exact (card_pair (M.noFixedPoint 1 a)).ge.trans (card_le_card sub)
    have size : A.card = 2 * ∑ i ∈ K, s i := by
      dsimp [A]
      rw [← sum_card_fiberwise_eq_card_filter, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← Set.ncard_coe_finset]
      simpa using du i
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = ∑ _b ∈ A.image L, 2 := by simp [A, mul_comm]
      _ ≤ ∑ b ∈ A.image L, (A.filter fun a => L a = b).card := sum_le_sum fiber
      _ = A.card := (card_eq_sum_card_image L A).symm
      _ = _ := size
  let U := (univ.filter fun a => v a ∈ Iᶜ).image L
  let W := (univ.filter fun a => w a ∈ Jᶜ).image L
  have sub : univ.image L ⊆ (I ×ˢ J) ∪ U ∪ W := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    by_cases iv : v a ∈ I
    · by_cases jw : w a ∈ J
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_product.mpr ⟨iv, jw⟩))))
      · exact mem_union.mpr (.inr (mem_image_of_mem L (mem_filter.mpr ⟨ha, mem_compl.mpr jw⟩)))
    · have hU : L a ∈ U := mem_image_of_mem L (mem_filter.mpr ⟨ha, mem_compl.mpr iv⟩)
      exact mem_union.mpr (.inl (mem_union.mpr (.inr hU)))
  calc
    _ ≤ ((I ×ˢ J) ∪ U ∪ W).card := card_le_card sub
    _ ≤ ((I ×ˢ J) ∪ U).card + W.card := card_union_le _ _
    _ ≤ ((I ×ˢ J).card + U.card) + W.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by
      rw [card_product]
      exact Nat.add_le_add (Nat.add_le_add_left (bound n v d Iᶜ dv hv) _)
        (bound m w t Jᶜ dw hw)

theorem separate153 {e n m : ℕ} (M : FlagMap e)
    (v : Flag e → Fin n) (w : Flag e → Fin m)
    (hv : ∀ a b, v a = v b ↔ SameOrbit M.move {1,2} a b)
    (hw : ∀ a b, w a = w b ↔ SameOrbit M.move {0,1} a b)
    (c : Flag e → Bool) (hc : ∀ i a, c (M.move i a) ≠ c a)
    (f : Flag e → Bool) (f0 : ∀ a, f (M.move 0 a) = f a) (f2 : ∀ a, f (M.move 2 a) = f a)
    (x : Flag e)
    (f1 : ∀ a, c a = true → (v a ≠ v x ∨ w a ≠ w x) → f (M.move 1 a) = f a) :
    (∀ a b, f a ≠ f b → v a = v b → v a = v x) ∧
    (∀ a b, f a ≠ f b → w a = w b → w a = w x) := by
  have v1 (a : Flag e) : v (M.move 1 a) = v a :=
    ((hv _ _).mpr (Relation.ReflTransGen.single ⟨1,by simp,rfl⟩)).symm
  have w1 (a : Flag e) : w (M.move 1 a) = w a :=
    ((hw _ _).mpr (Relation.ReflTransGen.single ⟨1,by simp,rfl⟩)).symm
  have all1 (a : Flag e) (out : v a ≠ v x ∨ w a ≠ w x) : f (M.move 1 a) = f a := by
    by_cases ca : c a = true
    · exact f1 a ca out
    have pos : c (M.move 1 a) = true := by
      have := hc 1 a
      cases h : c a <;> cases h' : c (M.move 1 a) <;> simp_all only [ne_eq, not_true_eq_false]
    have eq := f1 (M.move 1 a) pos (by rwa [v1, w1])
    rw [M.involutive 1] at eq
    exact eq.symm
  have sep {l : ℕ} (g : Flag e → Fin l) (I : Finset (Fin 3))
      (hg : ∀ a b, g a = g b ↔ SameOrbit M.move I a b)
      (out : ∀ a, g a ≠ g x → v a ≠ v x ∨ w a ≠ w x)
      (a b : Flag e) (diff : f a ≠ f b) (same : g a = g b) : g a = g x := by
    by_contra bad
    apply diff
    have path := (hg _ _).mp same
    clear same diff
    induction path with
    | refl => rfl
    | @tail z _ prev step ih =>
      have hz : g z ≠ g x := fun e => bad (((hg _ _).mpr prev).trans e)
      obtain ⟨i, _, rfl⟩ := step
      apply ih.trans
      symm
      fin_cases i
      · exact f0 z
      · exact all1 z (out z hz)
      · exact f2 z
  exact ⟨sep v _ hv (fun _ h => .inl h), sep w _ hw (fun _ h => .inr h)⟩

theorem edgeCount153 {e : ℕ} (M : FlagMap e) (U : Finset (Flag e))
    (h0 : ∀ a ∈ U, M.move 0 a ∈ U) (h2 : ∀ a ∈ U, M.move 2 a ∈ U) :
    4 ∣ U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases empty : U = ∅
    · simp [empty]
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr empty
    let T := ({a, M.move 0 a, M.move 2 a, M.move 0 (M.move 2 a)} : Finset (Flag e))
    have sub : T ⊆ U := by
      simp only [T, insert_subset_iff, singleton_subset_iff]
      exact ⟨ha, h0 _ ha, h2 _ ha, h0 _ (h2 _ ha)⟩
    have card : T.card = 4 := by
      have bc : M.move 0 a ≠ M.move 2 a := by
        intro he
        exact M.edgeOrbitSizeFour a (by rw [← he, M.involutive 0])
      have bd := (M.involutive 0).injective.ne (M.noFixedPoint 2 a).symm
      have cd := (M.noFixedPoint 0 (M.move 2 a)).symm
      simp [T, (M.noFixedPoint 0 a).symm, (M.noFixedPoint 2 a).symm,
        (M.edgeOrbitSizeFour a).symm, bc, bd, cd]
    have t0 (b : Flag e) (hb : b ∈ T) : M.move 0 b ∈ T := by
      simp only [T, mem_insert, mem_singleton] at hb ⊢
      rcases hb with rfl | rfl | rfl | rfl <;> simp [M.involutive 0 _]
    have t2 (b : Flag e) (hb : b ∈ T) : M.move 2 b ∈ T := by
      simp only [T, mem_insert, mem_singleton] at hb ⊢
      rcases hb with rfl | rfl | rfl | rfl <;> simp [← M.commute, M.involutive 2 _]
    have dec := card_sdiff_add_card_eq_card sub
    have cut : U \ T ⊂ U := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h ha)).2 (by simp [T])⟩
    have dig := ih (U \ T) cut (fun b hb => by
      obtain ⟨ub, nb⟩ := mem_sdiff.mp hb
      exact mem_sdiff.mpr ⟨h0 b ub, fun t => nb (by simpa only [M.involutive 0 _] using t0 _ t)⟩)
      (fun b hb => by
        obtain ⟨ub, nb⟩ := mem_sdiff.mp hb
        exact mem_sdiff.mpr ⟨h2 b ub, fun t => nb (by simpa only [M.involutive 2 _] using t2 _ t)⟩)
    omega

lemma splitEq153 {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (g : α → β) (f : α → Bool) (x y : α) (hx : x ∈ S) (hy : y ∈ S)
    (ne : f x ≠ f y) (eq : g x = g y)
    (one : ∀ a b, f a ≠ f b → g a = g b → g a = g x) :
    ((S.filter fun a => f a = true).image g).card +
      ((S.filter fun a => f a = false).image g).card = (S.image g).card + 1 := by
  let T (i : Bool) := (S.filter fun a => f a = i).image g
  have union : T true ∪ T false = S.image g := by
    ext b
    constructor
    · intro hb
      rcases mem_union.mp hb with ht | ht
      · exact image_subset_image (filter_subset _ _) ht
      · exact image_subset_image (filter_subset _ _) ht
    · intro hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      apply mem_union.mpr
      cases h : f a with
      | false => exact .inr (mem_image_of_mem _ (mem_filter.mpr ⟨ha, h⟩))
      | true => exact .inl (mem_image_of_mem _ (mem_filter.mpr ⟨ha, h⟩))
  have inter : T true ∩ T false = {g x} := by
    ext b
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨ht, hf⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      obtain ⟨v, hv, he⟩ := mem_image.mp hf
      exact one u v (by rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; decide) he.symm
    · rintro rfl
      have xt : g x ∈ T (f x) := mem_image_of_mem _ (mem_filter.mpr ⟨hx, rfl⟩)
      have yt : g x ∈ T (f y) := mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩, eq.symm⟩
      cases ex : f x <;> cases ey : f y <;> simp only [ex, ey] at ne xt yt <;> tauto
  exact (card_union_add_card_inter (T true) (T false)).symm.trans (by rw [union, inter, card_singleton])

lemma splitEven153 {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (g : α → β) (f : α → Bool) (x : α)
    (even : ∀ b, Even (S.filter fun a => g a = b).card)
    (one : ∀ a b, f a ≠ f b → g a = g b → g a = g x) (i : Bool)
    (tot : Even (S.filter fun a => f a = i).card) (b : β) :
    let T := S.filter fun a => f a = i
    Even (T.filter fun a => g a = b).card := by
  intro T
  have other (c : β) (ne : c ≠ g x) : Even (T.filter fun a => g a = c).card := by
    by_cases hn : (T.filter fun a => g a = c).Nonempty
    · obtain ⟨u, hu⟩ := hn
      obtain ⟨ut, gu⟩ := mem_filter.mp hu
      have eq : (T.filter fun a => g a = c) = (S.filter fun a => g a = c) := by
        ext v
        simp only [T, mem_filter]
        refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
        rintro ⟨vs, gv⟩
        refine ⟨⟨vs, ?_⟩, gv⟩
        have fe : f v = f u := by
          by_contra nf
          exact ne (gv.symm.trans (one v u nf (gv.trans gu.symm)))
        exact fe.trans (mem_filter.mp ut).2
      rw [eq]
      exact even c
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact ⟨0, rfl⟩
  by_cases ne : b ≠ g x
  · exact other b ne
  have eq := not_not.mp ne
  let J := insert b (T.image g)
  let size := fun c => (T.filter fun a => g a = c).card
  have total : T.card = ∑ c ∈ J, size c := card_eq_sum_card_fiberwise
    (fun _ ha => mem_insert_of_mem (mem_image_of_mem g ha))
  have rest : Even (∑ c ∈ J.erase b, size c) := by
    refine sum_induction size Even (fun _ _ hu hv => hu.add hv) ⟨0, rfl⟩ ?_
    intro c hc
    exact other c (eq ▸ (mem_erase.mp hc).1)
  change Even T.card at tot
  rw [total, ← sum_erase_add J size (mem_insert_self _ _)] at tot
  exact (Nat.even_add.mp tot).mp rest

theorem inherit153 {α β : Type} [DecidableEq α] [DecidableEq β]
    (step : α → α) (g : α → β) (S : Finset α)
    (inv : Function.Involutive step) (free : ∀ a, step a ≠ a) (fixed : ∀ a, g (step a) = g a)
    (bd : ∀ b, (S.filter fun a => g a = b ∧ step a ∉ S).card ≤ 2)
    (b : β) (x y : α) (gx : g x = b) (gy : g y = b)
    (sx : x ∈ S) (tx : step x ∈ S) (ne : x ≠ y) (ne' : step x ≠ y)
    (hy : (∀ a ∈ S, g a = b → step a ∈ S) ∨ (∃ z ∈ S, step z ∉ S ∧ (z=y ∨ z=step y)))
    (f : α → Bool)
    (cut : ∀ a, f (step a) ≠ f a → a = x ∨ a = step x ∨ a = y ∨ a = step y)
    (i : Bool) (b' : β) :
    let T := S.filter fun a => f a = i
    Even (T.filter fun a => g a = b').card →
    (T.filter fun a => g a = b' ∧ step a ∉ T).card ≤ 2 := by
  intro T parity
  let old := S.filter fun a => g a = b' ∧ step a ∉ S
  let fresh := T.filter fun a => g a = b' ∧ step a ∉ T
  change fresh.card ≤ 2
  have bound : old.card ≤ 2 := bd b'
  have move {a} (ha : a ∈ fresh) (na : a ∉ old) :
      b' = b ∧ step a ∈ S ∧ ((a = x ∨ a = step x) ∨ (a = y ∨ a = step y)) := by
    obtain ⟨ta,ga,out⟩ := mem_filter.mp ha
    obtain ⟨sa,fa⟩ := mem_filter.mp ta
    have inside : step a ∈ S := by
      by_contra neg
      exact na (mem_filter.mpr ⟨sa,ga,neg⟩)
    have diff : f (step a) ≠ f a := fun e => out (mem_filter.mpr ⟨inside,e.trans fa⟩)
    refine ⟨?_,inside,?_⟩
    · rw [← ga]
      rcases cut a diff with eq|eq|eq|eq <;> rw [eq] <;> simp only [fixed,gx,gy]
    · exact or_assoc.symm.mp (cut a diff)
  by_cases same : b' = b
  case neg =>
    exact (card_le_card (show fresh ⊆ old from fun _ ha =>
      by_contra fun na => same (move ha na).1)).trans bound
  let rep (a : α) := if a ∈ T then a else step a
  have hit {a z} (ha : a ∈ fresh) (pair : a = z ∨ a = step z) : a = rep z := by
    obtain ⟨ta,_,out⟩ := mem_filter.mp ha
    rcases pair with rfl | rfl
    · exact (if_pos ta).symm
    · rw [inv] at out
      exact (if_neg out).symm
  rcases hy with all | ⟨z,sz,out,pair⟩
  · have sub : fresh ⊆ {rep x,rep y} := by
      intro a ha
      have na : a ∉ old := by
        intro h
        obtain ⟨sa,ga,out⟩ := mem_filter.mp h
        exact out (all a sa (ga.trans same))
      rw [mem_insert, mem_singleton]
      exact (move ha na).2.2.imp (hit ha) (hit ha)
    have rn : rep x ≠ rep y := by
      unfold rep
      split_ifs
      · exact ne
      · exact fun eq => ne' ((congrArg step eq).trans (inv y))
      · exact ne'
      · exact fun eq => ne (inv.injective eq)
    exact (card_le_card sub).trans_eq (card_pair rn)
  have sub : fresh ⊆ insert (rep x) old := by
    intro a ha
    rw [mem_insert]
    by_cases na : a ∈ old
    · exact Or.inr na
    obtain ⟨_,inside,px|py⟩ := move ha na
    · exact Or.inl (hit ha px)
    have sa := (mem_filter.mp (mem_filter.mp ha).1).1
    exfalso
    apply out
    rcases pair with eq | eq <;> rw [eq]
    · rcases py with rfl|rfl
      · exact inside
      · exact sa
    · rw [inv]
      rcases py with rfl|rfl
      · exact sa
      · rwa [inv] at inside
  have notOld : rep x ∉ old := by
    intro hx
    apply (mem_filter.mp hx).2.2
    unfold rep
    split
    · exact tx
    · rwa [inv]
  have small := card_le_card sub
  rw [card_insert_of_notMem notOld] at small
  let U := T.filter fun a => g a = b'
  let V := U.filter fun a => step a ∈ T
  have ev : Even V.card := by
    have sum : ∑ _a ∈ V, (1 : ZMod 2) = 0 := by
      refine sum_involution (fun a _ => step a) (fun _ _ => by decide)
        (fun a _ _ => free a) (fun a ha => ?_) (fun a _ => inv a)
      obtain ⟨ua,st⟩ := mem_filter.mp ha
      obtain ⟨ta,ga⟩ := mem_filter.mp ua
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨st,(fixed a).trans ga⟩, by rwa [inv]⟩
    apply ZMod.natCast_eq_zero_iff_even.mp
    simpa only [sum_const, nsmul_eq_mul, mul_one] using sum
  have split : V.card + fresh.card = U.card := by
    have eq : U.filter (fun a => step a ∉ T) = fresh := by
      ext a
      simp only [U,fresh,mem_filter,and_assoc]
    rw [← eq]
    exact card_filter_add_card_filter_not _
  change Even U.card at parity
  rw [Nat.even_iff] at parity ev
  omega


lemma pick153 {α β : Type} [DecidableEq α] [DecidableEq β]
    (step : α → α) (g : α → β) (S : Finset α)
    (inv : Function.Involutive step) (fixed : ∀ a, g (step a) = g a)
    (c : α → Bool) (hc : ∀ a, c (step a) ≠ c a) (b : β)
    (bd : (S.filter fun a => g a = b ∧ step a ∉ S).card ≤ 2)
    (many : 2 < (S.filter fun a => g a = b).card) :
    ∃ x y : α, g x = b ∧ g y = b ∧ x ∈ S ∧ step x ∈ S ∧ c x = true ∧ c y = true ∧
      x ≠ y ∧ ((∀ a ∈ S, g a = b → step a ∈ S) ∨ (∃ z ∈ S, step z ∉ S ∧ (z=y ∨ z=step y))) := by
  have pos (z : α) : ∃ a : α, c a = true ∧ (z=a ∨ z=step a) := by
    by_cases he : c z = true
    · exact ⟨z,he,Or.inl rfl⟩
    have hh := hc z
    exact ⟨step z,by cases h : c z <;> simp_all,Or.inr (inv z).symm⟩
  have ex : ∃ a ∈ S, g a = b ∧ step a ∈ S := by
    by_contra! h
    exact many.not_ge ((card_le_card (fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2,
        h z (mem_filter.mp hz).1 (mem_filter.mp hz).2⟩)).trans bd)
  obtain ⟨x,gx,sx,tx,cx⟩ : ∃ x, g x = b ∧ x ∈ S ∧ step x ∈ S ∧ c x = true := by
    obtain ⟨a,sa,ga,ta⟩ := ex
    obtain ⟨x,cx,rfl|rfl⟩ := pos a
    · exact ⟨a,ga,sa,ta,cx⟩
    · rw [fixed] at ga
      rw [inv x] at ta
      exact ⟨x,ga,ta,sa,cx⟩
  have other : ∃ z ∈ S, g z = b ∧ z ≠ x ∧ z ≠ step x := by
    by_contra! h
    have sub : (S.filter fun a => g a = b) ⊆ {x,step x} := by
      intro z hz
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        mem_singleton.mpr (h z (mem_filter.mp hz).1 (mem_filter.mp hz).2 ne))
    exact many.not_ge ((card_le_card sub).trans card_le_two)
  by_cases all : ∀ a ∈ S, g a = b → step a ∈ S
  · obtain ⟨z,_,gz,ne,ne'⟩ := other
    obtain ⟨y,cy,rfl|rfl⟩ := pos z
    · exact ⟨x,z,gx,gz,sx,tx,cx,cy,Ne.symm ne,Or.inl all⟩
    · rw [fixed] at gz
      exact ⟨x,y,gx,gz,sx,tx,cx,cy,fun he => ne' (by rw [he]),Or.inl all⟩
  push Not at all
  obtain ⟨z,sz,gz,tz⟩ := all
  obtain ⟨y,cy,rfl|rfl⟩ := pos z
  · exact ⟨x,z,gx,gz,sx,tx,cx,cy,fun he => tz (he ▸ tx),Or.inr ⟨z,sz,tz,Or.inl rfl⟩⟩
  · rw [fixed] at gz
    refine ⟨x,y,gx,gz,sx,tx,cx,cy,?_,Or.inr ⟨step y,sz,tz,Or.inr rfl⟩⟩
    rw [inv y] at tz
    exact fun he => tz (he ▸ sx)

lemma leaf153 (e n m s : ℕ) (ep : 0 < e) (l : 2*e ≤ s) (u : s ≤ n*m) :
    e+1 ≤ s ∧ 2*e+3 ≤ s+n+m ∧
    (n+m ≤ e+1 → 3 ≤ n ∧ 3 ≤ m ∧ 2*e+7 ≤ s+n+m) ∧
    (n+m ≤ e → 2*e+8 ≤ s+n+m) := by
  have two : 2*e ≤ n*m := l.trans u
  have four : 8*e ≤ (n+m)^2 := by
    zify at two ⊢
    nlinarith [sq_nonneg ((n : ℤ)-m)]
  have sum : 3 ≤ n+m := by
    by_contra! h
    have := Nat.pow_le_pow_left (show n+m ≤ 2 by omega) 2
    omega
  have key (h : n+m ≤ e+1) : 3 ≤ n ∧ 3 ≤ m ∧ 7 ≤ n+m := by
    refine ⟨?_,?_,?_⟩
    · by_contra! d
      have := Nat.mul_le_mul_right m (show n ≤ 2 by omega)
      have := Nat.mul_le_mul_right m (show n ≤ 1 by omega)
      have := Nat.mul_le_mul_right m (show n ≤ 0 by omega)
      omega
    · by_contra! d
      have := Nat.mul_le_mul_left n (show m ≤ 2 by omega)
      have := Nat.mul_le_mul_left n (show m ≤ 1 by omega)
      have := Nat.mul_le_mul_left n (show m ≤ 0 by omega)
      omega
    · by_contra! d
      have tmp : 0 < (n+m-2) * (7-(n+m)) := Nat.mul_pos (by omega) (by omega)
      have : (n+m)^2 + 14 < 9*(n+m) := by
        have := Nat.sub_add_cancel (by omega : 2 ≤ n+m)
        have := Nat.sub_add_cancel (by omega : n+m ≤ 7)
        nlinarith
      omega
  refine ⟨by omega,by omega,fun h => ?_,fun h => ?_⟩
  · have := key h
    omega
  · have := key (by omega)
    by_contra! d
    have := Nat.pow_le_pow_left (show n+m ≤ 7 by omega) 2
    omega

lemma combine153 {e n m s e₁ n₁ m₁ s₁ e₂ n₂ m₂ s₂ : ℕ}
    (h₁ : e₁+1 ≤ s₁ ∧ 2*e₁+3 ≤ s₁+n₁+m₁ ∧
      (n₁+m₁ ≤ e₁+1 → 3 ≤ n₁ ∧ 3 ≤ m₁ ∧ 2*e₁+7 ≤ s₁+n₁+m₁) ∧
      (n₁+m₁ ≤ e₁ → 2*e₁+8 ≤ s₁+n₁+m₁))
    (h₂ : e₂+1 ≤ s₂ ∧ 2*e₂+3 ≤ s₂+n₂+m₂ ∧
      (n₂+m₂ ≤ e₂+1 → 3 ≤ n₂ ∧ 3 ≤ m₂ ∧ 2*e₂+7 ≤ s₂+n₂+m₂) ∧
      (n₂+m₂ ≤ e₂ → 2*e₂+8 ≤ s₂+n₂+m₂))
    (he : e₁+e₂=e) (hn : n₁+n₂=n+1) (hm : m₁+m₂=m+1) (hs : s₁+s₂=s+1)
    (pos : 0 < n₁ ∧ 0 < m₁ ∧ 0 < n₂ ∧ 0 < m₂) :
    e+1 ≤ s ∧ 2*e+3 ≤ s+n+m ∧
    (n+m ≤ e+1 → 3 ≤ n ∧ 3 ≤ m ∧ 2*e+7 ≤ s+n+m) ∧
    (n+m ≤ e → 2*e+8 ≤ s+n+m) := by
  refine ⟨by omega,by omega,fun h => ?_,fun h => ?_⟩
  · rcases le_or_gt (n₁+m₁) (e₁+1) with a|a
    · have := h₁.2.2.1 a
      omega
    · have := h₂.2.2.1 (by omega)
      omega
  · by_cases a : n₁+m₁ ≤ e₁
    · have := h₁.2.2.2 a
      omega
    by_cases b : n₂+m₂ ≤ e₂
    · have := h₂.2.2.2 b
      omega
    have := h₁.2.2.1 (by omega)
    have := h₂.2.2.1 (by omega)
    omega

lemma boolSplit153 {α : Type} (S : Finset α) (f : α → Bool) :
    (S.filter fun a => f a = true).card + (S.filter fun a => f a = false).card = S.card := by
  simpa only [Bool.not_eq_true] using S.card_filter_add_card_filter_not (fun a => f a=true)

lemma supportLeaf153 {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (v : α → β) (w : α → γ) (S : Finset α) (k : ℕ) (size : S.card = 4*k)
    (low : ∀ b, (S.filter fun a => (v a,w a)=b).card ≤ 2) :
    let s := (S.image (fun a => (v a,w a))).card
    2*k ≤ s ∧ s ≤ (S.image v).card*(S.image w).card := by
  let g (a) := (v a,w a)
  have lim : S.card ≤ (S.image g).card*2 := calc
    _ = ∑ b ∈ S.image g, (S.filter fun a => g a=b).card := card_eq_sum_card_image g S
    _ ≤ ∑ _ ∈ S.image g, 2 := sum_le_sum fun b _ => low b
    _ = _ := by simp
  change 2*k ≤ (S.image g).card ∧ _
  refine ⟨by omega,?_⟩
  rw [← card_product]
  apply card_le_card
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ ha⟩

set_option maxHeartbeats 1300000 in
theorem part153 {e n m : ℕ} (M : FlagMap e)
    (v : Flag e → Fin n) (w : Flag e → Fin m)
    (hv : ∀ a b, v a = v b ↔ SameOrbit M.move {1,2} a b)
    (hw : ∀ a b, w a = w b ↔ SameOrbit M.move {0,1} a b)
    (c : Flag e → Bool) (hc : ∀ i a, c (M.move i a) ≠ c a)
    (jump : ∀ x y, c x = true → c y = true → x ≠ y → v x = v y → w x = w y →
      ∃ f : Flag e → Bool, (∀ a, f (M.move 0 a) = f a) ∧ (∀ a, f (M.move 2 a) = f a) ∧
        ∀ a, c a = true → (f (M.move 1 a) ≠ f a ↔ a = x ∨ a = y))
    (k : ℕ) (S : Finset (Flag e)) (pos : 0 < k) (sz : S.card = 4*k)
    (s0 : ∀ a ∈ S, M.move 0 a ∈ S) (s2 : ∀ a ∈ S, M.move 2 a ∈ S)
    (ev : ∀ b, Even (S.filter fun a => (v a,w a)=b).card)
    (bd : ∀ b, (S.filter fun a => (v a,w a)=b ∧ M.move 1 a ∉ S).card ≤ 2) :
    let s := (S.image (fun a => (v a,w a))).card
    let r := (S.image v).card
    let t := (S.image w).card
    k+1 ≤ s ∧ 2*k+3 ≤ s+r+t ∧
      (r+t ≤ k+1 → 3 ≤ r ∧ 3 ≤ t ∧ 2*k+7 ≤ s+r+t) ∧
      (r+t ≤ k → 2*k+8 ≤ s+r+t) := by
  let g (a) := (v a,w a)
  have fixed (a) : g (M.move 1 a) = g a := Prod.ext
    (((hv _ _).mpr (Relation.ReflTransGen.single ⟨1,by decide,rfl⟩)).symm)
    (((hw _ _).mpr (Relation.ReflTransGen.single ⟨1,by decide,rfl⟩)).symm)
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases low : ∀ b, (S.filter fun a => g a=b).card ≤ 2
    · have leaf := supportLeaf153 v w S k sz low
      exact leaf153 _ _ _ _ pos leaf.1 leaf.2
    push Not at low
    obtain ⟨b,large⟩ := low
    obtain ⟨x,y,gx,gy,sx,tx,cx,cy,ne,hy⟩ :=
      pick153 (M.move 1) g S (M.involutive 1) fixed c (hc 1) b (bd b) large
    obtain ⟨vx,wx⟩ := Prod.mk.inj (gx.trans gy.symm)
    obtain ⟨f,h0,h2,h1⟩ := jump x y cx cy ne vx wx
    have neq : f x ≠ f (M.move 1 x) := ((h1 x cx).mpr (Or.inl rfl)).symm
    have xy : M.move 1 x ≠ y := by
      intro he
      exact hc 1 x (by rw [he,cy,cx])
    have cut (a) (ha : f (M.move 1 a) ≠ f a) : a=x ∨ a=M.move 1 x ∨ a=y ∨ a=M.move 1 y := by
      by_cases ca : c a = true
      · exact ((h1 a ca).mp ha).imp_right (fun a => Or.inr (Or.inl a))
      have c' : c (M.move 1 a) = true := by
        have := hc 1 a
        cases e : c a <;> simp [e] at this ca ⊢
        exact this
      have hh := h1 _ c'
      rw [M.involutive 1] at hh
      rcases hh.mp ha.symm with z|z
      · exact Or.inr (Or.inl (by rw [← z,M.involutive 1]))
      · exact Or.inr (Or.inr (Or.inr (by rw [← z,M.involutive 1])))
    have away (a) (ca : c a=true) (d : v a ≠ v x ∨ w a ≠ w x) : f (M.move 1 a) = f a := by
      by_contra he
      rcases (h1 a ca).mp he with z|z
      · rw [z] at d; simp at d
      · rw [z] at d; exact d.elim (fun h => h vx.symm) (fun h => h wx.symm)
    obtain ⟨oneV,oneW⟩ := separate153 M v w hv hw c hc f h0 h2 x away
    have one (a b) (ab : f a ≠ f b) (eg : g a=g b) : g a=g x :=
      Prod.ext (oneV _ _ ab (Prod.mk.inj eg).1) (oneW _ _ ab (Prod.mk.inj eg).2)
    let T (i : Bool) := S.filter fun a => f a=i
    have closed (i : Bool) (j : Fin 3) (z : ∀ a ∈ S, M.move j a ∈ S)
        (fi : ∀ a, f (M.move j a) = f a) (a) (ha : a ∈ T i) : M.move j a ∈ T i :=
      mem_filter.mpr ⟨z _ (mem_filter.mp ha).1,(fi a).trans (mem_filter.mp ha).2⟩
    have dv (i) := edgeCount153 M (T i) (closed i 0 s0 h0) (closed i 2 s2 h2)
    choose l hl using dv
    have pp (i) : 0 < l i := by
      have p : (T i).Nonempty := by
        by_cases eq : f x=i
        · exact ⟨x,mem_filter.mpr ⟨sx,eq⟩⟩
        · exact ⟨M.move 1 x,mem_filter.mpr ⟨tx,by revert eq neq;cases f x <;> cases f (M.move 1 x) <;> cases i <;> decide⟩⟩
      have := card_pos.mpr p
      rw [hl] at this
      omega
    have sum : l true + l false = k := by
      have h : (T true).card + (T false).card = S.card := boolSplit153 S f
      rw [hl,hl,sz] at h
      omega
    have child (i : Bool) := by
      have lt : l i < k := by have a := pp true;have a' := pp false;cases i <;> omega
      have tot : Even (T i).card := by rw [hl];exact ⟨2*l i,by omega⟩
      have es := splitEven153 S g f x ev one i tot
      exact ih (l i) lt (T i) (pp i) (hl i) (closed i 0 s0 h0) (closed i 2 s2 h2)
        es (fun b' => inherit153 _ g S (M.involutive 1) (M.noFixedPoint 1) fixed bd b x y
          gx gy sx tx ne xy hy f cut i b' (es b'))
    have nz {α : Type} [DecidableEq α] (u : Flag e → α) (i) : 0 < ((T i).image u).card := by
      apply card_pos.mpr
      exact (card_pos.mp (by rw [hl];exact Nat.mul_pos (by decide) (pp i))).image u
    exact combine153 (child true) (child false) sum
      (splitEq153 S v f x _ sx tx neq (Prod.mk.inj (fixed x).symm).1 oneV)
      (splitEq153 S w f x _ sx tx neq (Prod.mk.inj (fixed x).symm).2 oneW)
      (splitEq153 S g f x _ sx tx neq (fixed x).symm one)
      ⟨nz _ _,nz _ _,nz _ _,nz _ _⟩

theorem strong153 {e n m : ℕ} (M : FlagMap e) (ep : 0 < e) (low : n+m ≤ e)
    (v : Flag e → Fin n) (w : Flag e → Fin m)
    (hv : ∀ a b, v a = v b ↔ SameOrbit M.move {1,2} a b)
    (hw : ∀ a b, w a = w b ↔ SameOrbit M.move {0,1} a b)
    (c : Flag e → Bool) (hc : ∀ i a, c (M.move i a) ≠ c a)
    (jump : ∀ x y, c x = true → c y = true → x ≠ y → v x = v y → w x = w y →
      ∃ f : Flag e → Bool, (∀ a, f (M.move 0 a) = f a) ∧ (∀ a, f (M.move 2 a) = f a) ∧
        ∀ a, c a = true → (f (M.move 1 a) ≠ f a ↔ a = x ∨ a = y)) :
    3 ≤ n ∧ 3 ≤ m ∧ 2*e+8 ≤ (univ.image (fun a => (v a,w a))).card + n + m := by
  let g (a) := (v a,w a)
  have fixed (a) : g (M.move 1 a) = g a := Prod.ext
    (((hv _ _).mpr (Relation.ReflTransGen.single ⟨1,by decide,rfl⟩)).symm)
    (((hw _ _).mpr (Relation.ReflTransGen.single ⟨1,by decide,rfl⟩)).symm)
  have ev (b) : Even (univ.filter fun a => g a=b).card := by
    have sum : ∑ _a ∈ univ.filter (fun a => g a=b), (1 : ZMod 2) = 0 := by
      refine sum_involution (fun a _ => M.move 1 a) (fun _ _ => by decide)
        (fun a _ _ => M.noFixedPoint 1 a) (fun a ha => ?_) (fun a _ => M.involutive 1 a)
      exact mem_filter.mpr ⟨mem_univ _,(fixed a).trans (mem_filter.mp ha).2⟩
    apply ZMod.natCast_eq_zero_iff_even.mp
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum
  have P := part153 M v w hv hw c hc jump e univ ep (card_univ.trans (Fintype.card_fin _))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ev (by simp)
  have nv : (univ.image v).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have mw : (univ.image w).card ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have a := P.2.2.1 (by omega)
  have b := P.2.2.2 (by omega)
  omega

theorem limits153 {e n m : ℕ} (M : FlagMap e) (ep : 0 < e) (low : n+m ≤ e)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (st : (∑ j, t j) = 2*e)
    (hd : HasDegrees M d t) (ho : IsOrientable M)
    (no : ¬ ∃ N : FlagMap e, HasDegrees N d t ∧ ¬ IsOrientable N) :
    3 ≤ n ∧ 3 ≤ m ∧ 8 ≤ n+m ∧
    (∀ I : Finset (Fin n), ∀ J : Finset (Fin m),
      2*e+8 ≤ I.card*J.card + (∑ i ∈ Iᶜ, d i) + (∑ j ∈ Jᶜ, t j) + n + m) ∧
    ∃ (v : Flag e → Fin n) (w : Flag e → Fin m) (c : Flag e → Bool),
      (∀ a b, v a = v b ↔ SameOrbit M.move {1,2} a b) ∧
      (∀ a b, w a = w b ↔ SameOrbit M.move {0,1} a b) ∧
      (∀ i, {a | v a = i}.ncard = 2*d i) ∧ (∀ j, {a | w a = j}.ncard = 2*t j) ∧
      (∀ i a, c (M.move i a) ≠ c a) ∧
      2*e+8 ≤ (univ.image (fun a => (v a,w a))).card + n + m ∧
      ∀ x y, c x = true → c y = true → x ≠ y → v x = v y → w x = w y →
      ∃ f : Flag e → Bool, (∀ a, f (M.move 0 a) = f a) ∧ (∀ a, f (M.move 2 a) = f a) ∧
        ∀ a, c a = true → (f (M.move 1 a) ≠ f a ↔ a = x ∨ a = y) := by
  obtain ⟨v,w,hv,hw,dv,dw⟩ := hd
  obtain ⟨c,hc⟩ := ho
  have jump (x y) (cx : c x = true) (cy : c y = true) (ne : x ≠ y)
      (vx : v x = v y) (wx : w x = w y) :
      ∃ f : Flag e → Bool, (∀ a, f (M.move 0 a) = f a) ∧ (∀ a, f (M.move 2 a) = f a) ∧
        ∀ a, c a = true → (f (M.move 1 a) ≠ f a ↔ a = x ∨ a = y) := by
    obtain ⟨N,ov,ow,n0,n2,n1,same⟩ := corner153 M c hc x y cx cy ne ((hv _ _).mp vx) ((hw _ _).mp wx)
    have nd : HasDegrees N d t := ⟨v,w,fun a b => (hv a b).trans (ov a b).symm,
      fun a b => (hw a b).trans (ow a b).symm,dv,dw⟩
    exact diff153 M N c hc x y cx cy ne n0 n2 n1 same (Classical.byContradiction fun ng => no ⟨N,nd,ng⟩)
  obtain ⟨nv,mw,lo⟩ := strong153 M ep low v w hv hw c hc jump
  have va (a) : v (M.move 1 a) = v a :=
    ((hv _ _).mpr (Relation.ReflTransGen.single ⟨1,by decide,rfl⟩)).symm
  have wa (a) : w (M.move 1 a) = w a :=
    ((hw _ _).mpr (Relation.ReflTransGen.single ⟨1,by decide,rfl⟩)).symm
  have cap (I : Finset (Fin n)) (J : Finset (Fin m)) :=
    lo.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (cover153 d t v w dv dw M va wa I J) n) m)
  have short := cap univ ∅
  simp [st] at short
  exact ⟨nv,mw,by omega,cap,v,w,c,hv,hw,dv,dw,hc,lo,jump⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1b8bdbb15fb4e38384d004767c4551dd5c0ccb1/reductions/arxiv-2008.00573.R1.H2.R1.H1.R1.H1.R1.lean#L1003-L1007 (via LTS Wiki)
theorem swap_mono {α : Type*} {r p : α → α → Prop} (H : ∀ a b, r a b → p a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (H _ _ hbc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1b8bdbb15fb4e38384d004767c4551dd5c0ccb1/reductions/arxiv-2008.00573.R1.H2.R1.H1.R1.H1.R1.lean#L1010-L1026 (via LTS Wiki)
theorem swap_orbit {e : ℕ} (mv mw : Fin 3 → Flag e → Flag e)
    (h : ∀ i a, mw i a = mv (Fin.rev i) a) (I J : Finset (Fin 3))
    (hIJ : ∀ i, i ∈ I ↔ Fin.rev i ∈ J) (a b : Flag e) :
    SameOrbit mw I a b ↔ SameOrbit mv J a b := by
  unfold SameOrbit
  constructor
  · intro hab
    refine swap_mono (fun x y hxy => ?_) hab
    obtain ⟨i, hi, hxy⟩ := hxy
    refine ⟨Fin.rev i, (hIJ i).1 hi, ?_⟩
    rw [← h i x]; exact hxy
  · intro hab
    refine swap_mono (fun x y hxy => ?_) hab
    obtain ⟨j, hj, hxy⟩ := hxy
    refine ⟨Fin.rev j, (hIJ (Fin.rev j)).2 ?_, ?_⟩
    · rw [Fin.rev_rev]; exact hj
    · rw [h (Fin.rev j) x, Fin.rev_rev]; exact hxy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1b8bdbb15fb4e38384d004767c4551dd5c0ccb1/reductions/arxiv-2008.00573.R1.H2.R1.H1.R1.H1.R1.lean#L1029-L1040 (via LTS Wiki)
theorem swap_exists {e : ℕ} (M : FlagMap e) :
    ∃ D : FlagMap e, ∀ i a, D.move i a = M.move (Fin.rev i) a := by
  refine ⟨⟨fun i => M.move (Fin.rev i), fun i => M.involutive (Fin.rev i),
    fun i a => M.noFixedPoint (Fin.rev i) a, fun a => ?_, fun a => ?_, fun a b => ?_⟩,
    fun _ _ => rfl⟩
  · show M.move 2 (M.move 0 a) = M.move 0 (M.move 2 a)
    exact (M.commute a).symm
  · show M.move 2 (M.move 0 a) ≠ a
    rw [← M.commute a]
    exact M.edgeOrbitSizeFour a
  · exact (swap_orbit M.move (fun i => M.move (Fin.rev i)) (fun _ _ => rfl) Finset.univ Finset.univ
      (by decide) a b).2 (M.connected a b)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1b8bdbb15fb4e38384d004767c4551dd5c0ccb1/reductions/arxiv-2008.00573.R1.H2.R1.H1.R1.H1.R1.lean#L1042-L1051 (via LTS Wiki)
theorem swap_degrees {e n m : ℕ} (M D : FlagMap e) (h : ∀ i a, D.move i a = M.move (Fin.rev i) a)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (hM : HasDegrees M d t) : HasDegrees D t d := by
  obtain ⟨vertex, face, hv, hf, hvc, hfc⟩ := hM
  refine ⟨face, vertex, ?_, ?_, hfc, hvc⟩
  · intro a b
    rw [hf a b]
    exact (swap_orbit M.move D.move h {1, 2} {0, 1} (by decide) a b).symm
  · intro a b
    rw [hv a b]
    exact (swap_orbit M.move D.move h {0, 1} {1, 2} (by decide) a b).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1b8bdbb15fb4e38384d004767c4551dd5c0ccb1/reductions/arxiv-2008.00573.R1.H2.R1.H1.R1.H1.R1.lean#L1054-L1064 (via LTS Wiki)
theorem swap_twin {e n m : ℕ} (d : Fin n → ℕ) (t : Fin m → ℕ)
    (h : ∃ M' : FlagMap e, HasDegrees M' t d ∧ ¬ IsOrientable M') :
    ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' := by
  obtain ⟨M', hM', hno⟩ := h
  obtain ⟨D, hD⟩ := swap_exists M'
  refine ⟨D, swap_degrees M' D hD t d hM', fun ho => hno ?_⟩
  obtain ⟨side, hside⟩ := ho
  refine ⟨side, fun i a => ?_⟩
  have key := hside (Fin.rev i) a
  rw [hD, Fin.rev_rev] at key
  exact key


lemma colors153 {e : ℕ} (M : FlagMap e) (c : Flag e → Bool)
    (hc : ∀ i a, c (M.move i a) ≠ c a) :
    (univ.filter fun a => c a = true).card = 2*e := by
  let S := univ.filter (fun a => c a = true)
  let T := univ.filter (fun a => ¬ c a = true)
  have im : S.image (M.move 1) = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have h := hc 1 a
      rw [(mem_filter.mp ha).2] at h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    · intro hx
      have hh := (mem_filter.mp hx).2
      have h := hc 1 x
      exact mem_image.mpr ⟨M.move 1 x,mem_filter.mpr ⟨mem_univ _,by cases he : c x <;> simp_all⟩,
        M.involutive 1 x⟩
  have eq : S.card = T.card := by
    rw [← im,card_image_of_injective S (M.involutive 1).injective]
  have sum : S.card + T.card = (univ : Finset (Flag e)).card := card_filter_add_card_filter_not _
  rw [card_univ,show Fintype.card (Flag e) = 4*e from Fintype.card_fin _] at sum
  change S.card = _
  omega

lemma redundant153 {α β : Type} [DecidableEq α] [DecidableEq β] [Nonempty α]
    (S : Finset α) (g : α → β) :
    ∃ D : Finset α, D ⊆ S ∧ S.card ≤ D.card + (S.image g).card ∧
      ∀ x ∈ D, ∃ y ∈ S, y ∉ D ∧ g x = g y := by
  have ex (b : β) (hb : b ∈ S.image g) : ∃ a ∈ S, g a = b := mem_image.mp hb
  choose! f hf eq using ex
  let R := (S.image g).image f
  have sub : R ⊆ S := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact hf b hb
  refine ⟨S \ R, sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card sub
    have le : R.card ≤ (S.image g).card := card_image_le
    omega
  · intro x hx
    have inside : g x ∈ S.image g := mem_image_of_mem _ (mem_sdiff.mp hx).1
    exact ⟨f (g x), hf _ inside, fun h => (mem_sdiff.mp h).2 (mem_image_of_mem f inside),
      (eq _ inside).symm⟩

open Equiv.Perm in
lemma labelSign153 {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (σ : Equiv.Perm α) (even : Even (Fintype.card α)) (g : α → Fin n)
    (onto : Function.Surjective g) (eq : ∀ a b, g a = g b ↔ σ.SameCycle a b) :
    sign σ = (-1 : ℤˣ)^n := by
  classical
  let ρ (a : α) : (Function.fixedPoints σ) ⊕ ↥σ.cycleFactorsFinset :=
    if h : σ a = a then .inl ⟨a,h⟩
    else .inr ⟨σ.cycleOf a, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩
  have rho (a b : α) : ρ a = ρ b ↔ σ.SameCycle a b := by
    constructor
    · intro h
      unfold ρ at h
      split_ifs at h with ha hb hb
      · exact (congrArg Subtype.val (Sum.inl.inj h)).sameCycle σ
      · exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr ha)
          (mem_support.mpr hb)).mpr (congrArg Subtype.val (Sum.inr.inj h))
    · intro h
      by_cases ha : σ a = a
      · rw [h.eq_of_left ha]
      · have hb := mt h.apply_eq_self_iff.mpr ha
        simp only [ρ, dif_neg ha, dif_neg hb, Sum.inr.injEq, Subtype.mk.injEq]
        exact h.cycleOf_eq
  have sur : Function.Surjective ρ := by
    rintro (⟨a, ha⟩ | ⟨c, hc⟩)
    · exact ⟨a, by rw [show ρ a = _ from dif_pos (show σ a = a from ha)]⟩
    · obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have cyc := cycle_is_cycleOf ha hc
      have supp : a ∈ σ.support := cycleOf_mem_cycleFactorsFinset_iff.mp (cyc ▸ hc)
      refine ⟨a, ?_⟩
      simp only [ρ, dif_neg (mem_support.mp supp), cyc]
  choose f hf using onto
  have bij : Function.Bijective (fun i => ρ (f i)) := by
    constructor
    · intro i j h
      simpa only [hf] using (eq _ _).mpr ((rho _ _).mp h)
    · intro c
      obtain ⟨a, rfl⟩ := sur c
      exact ⟨g a, (rho _ _).mpr ((eq _ _).mp (hf (g a)))⟩
  have card := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, σ.card_fixedPoints] at card
  have sz : σ.cycleType.card = σ.cycleFactorsFinset.card := by
    simp [cycleType_def]
  have low := σ.sum_cycleType_le
  rw [sign_of_cycleType]
  apply neg_one_pow_congr
  rw [Nat.even_iff, Nat.even_iff]
  rw [Nat.even_iff] at even
  omega

lemma flagSign153 {e n : ℕ} (M : FlagMap e) (c : Flag e → Bool)
    (hc : ∀ i a, c (M.move i a) ≠ c a) (i j : Fin 3)
    (v : Flag e → Fin n) (hv : ∀ a b, v a = v b ↔ SameOrbit M.move {i,j} a b)
    (hv' : ∀ u, 0 < {a | v a = u}.ncard)
    (σ : Equiv.Perm {a // c a = true}) (act : ∀ a, (σ a).val = M.move i (M.move j a.val)) :
    Equiv.Perm.sign σ = (-1:ℤˣ)^n := by
  have positive (l : Fin 3) (a : Flag e) (ha : ¬ c a = true) : c (M.move l a) = true := by
    have := hc l a
    cases ea : c a <;> cases em : c (M.move l a) <;> simp_all only [ne_eq, not_true_eq_false]
  let π (a : Flag e) : {a // c a = true} :=
    if h : c a = true then ⟨a,h⟩ else ⟨M.move i a,positive i a h⟩
  have proj (a : {a // c a = true}) : π a.val = a := by
    simp only [π, dif_pos a.property]
  have keep (l : Fin 3) (hl : l ∈ ({i,j} : Finset _)) (a : Flag e) : v (M.move l a) = v a :=
    ((hv _ _).mpr (Relation.ReflTransGen.single ⟨l,hl,rfl⟩)).symm
  have ki := keep i (mem_insert_self _ _)
  have kj := keep j (mem_insert_of_mem (mem_singleton_self _))
  apply labelSign153 σ _ (fun a => v a.val)
  · intro u
    obtain ⟨a, ha⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hv' u)
    change v a = u at ha
    refine ⟨π a, ?_⟩
    unfold π
    split
    · exact ha
    · exact (ki a).trans ha
  · intro a b
    constructor
    · intro he
      have step (x : Flag e) (hx : c x = true) (l : Fin 3) (hl : l ∈ ({i,j} : Finset _)) :
          σ.SameCycle (π x) (π (M.move l x)) := by
        have hne : ¬ c (M.move l x) = true := fun h => hc l x (h.trans hx.symm)
        simp only [π, dif_pos hx, dif_neg hne]
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Eq.sameCycle (Subtype.ext (M.involutive _ x).symm) σ
        · exact (Equiv.Perm.SameCycle.rfl.apply_right :
            σ.SameCycle ⟨x,hx⟩ (σ ⟨x,hx⟩)).trans
            (Eq.sameCycle (Subtype.ext (act ⟨x,hx⟩)) σ)
      have path (x y : Flag e) (w : SameOrbit M.move {i,j} x y) :
          σ.SameCycle (π x) (π y) := by
        induction w with
        | refl => exact .rfl
        | @tail x y _ hop ih =>
          obtain ⟨l, hl, rfl⟩ := hop
          apply ih.trans
          by_cases hx : c x = true
          · exact step x hx l hl
          · have rev := (step _ (positive l x hx) l hl).symm
            rwa [M.involutive l] at rev
      simpa only [proj] using path a.val b.val ((hv _ _).mp he)
    · intro h
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, act, ki, kj, ih]
  · have card : Fintype.card {a // c a = true} = 2*e := by
      exact (Fintype.card_ofFinset _ (fun a => show a ∈
        univ.filter (fun x => c x = true) ↔ c a = true by simp)).trans (colors153 M c hc)
    rw [card]
    exact ⟨e, two_mul _⟩

theorem even153 {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (ht : ∀ j, 0 < t j) (hh : HasDegrees M d t)
    (ho : IsOrientable M) : (n+m)%2 = e%2 := by
  obtain ⟨c,hc⟩ := ho
  obtain ⟨v,f,hv,hf,dv,tf⟩ := hh
  have two (i j : Fin 3) (a : {x // c x = true}) : c (M.move i (M.move j a.val)) = true := by
    have h := hc i (M.move j a.val)
    have h' := hc j a.val
    rw [a.property] at h'
    cases h₁ : c (M.move j a.val) <;> cases h₂ : c (M.move i (M.move j a.val)) <;>
      simp_all only [ne_eq, not_true_eq_false]
  let R (i j : Fin 3) : Equiv.Perm {x // c x = true} :=
    ⟨fun a => ⟨_,two i j a⟩, fun a => ⟨_,two j i a⟩,
      fun a => Subtype.ext (by dsimp only; rw [M.involutive i, M.involutive j]),
      fun a => Subtype.ext (by dsimp only; rw [M.involutive j, M.involutive i])⟩
  have vertex := flagSign153 M c hc 1 2 v hv
    (fun u => by rw [dv]; exact Nat.mul_pos (by decide) (hd u)) (R 1 2) (fun _ => rfl)
  have face := flagSign153 M c hc 0 1 f hf
    (fun u => by rw [tf]; exact Nat.mul_pos (by decide) (ht u)) (R 0 1) (fun _ => rfl)
  have comp : R 0 1 * R 1 2 = R 0 2 := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change M.move 0 (M.move 1 (M.move 1 (M.move 2 a.val))) = M.move 0 (M.move 2 a.val)
    rw [M.involutive 1]
  have sq : (R 0 2)^2 = 1 := by
    rw [pow_two]
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change M.move 0 (M.move 2 (M.move 0 (M.move 2 a.val))) = a.val
    rw [← M.commute (M.move 2 a.val), M.involutive 0, M.involutive 2]
  have empty : Fintype.card (Function.fixedPoints (R 0 2)) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun a => M.edgeOrbitSizeFour a.val.val ?_⟩
    exact congrArg Subtype.val (show R 0 2 a.val = a.val from a.property)
  have card : Fintype.card {a // c a = true} = 2*e := by
    exact (Fintype.card_ofFinset _ (fun a => show a ∈
      univ.filter (fun x => c x = true) ↔ c a = true by simp)).trans (colors153 M c hc)
  have sign := Equiv.Perm.sign_of_pow_two_eq_one sq
  rw [card, empty, Nat.sub_zero, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    ← comp, map_mul, face, vertex, ← pow_add] at sign
  have even : Even (m+n+e) := by
    rw [← neg_one_pow_eq_one_iff_even (show (-1:ℤˣ) ≠ 1 by decide), pow_add, sign, ← pow_two]
    exact Int.units_pow_two _
  rw [Nat.even_iff] at even
  omega

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R1.H2 := by
  intro small flat higher
  have ordered (e n m : ℕ) (hn : 0 < n) (_hm : 0 < m) (nm : n ≤ m)
      (d : Fin n → ℕ) (t : Fin m → ℕ)
      (hd : ∀ i, 0 < d i) (ht : ∀ j, 0 < t j)
      (sd : (∑ i, d i) = 2*e) (st : (∑ j, t j) = 2*e) (low : n+m ≤ e)
      (M : FlagMap e) (deg : HasDegrees M d t) (ori : IsOrientable M) :
      ∃ N : FlagMap e, HasDegrees N d t ∧ ¬ IsOrientable N := by
    by_contra no
    have parity := even153 M d t hd ht deg ori
    obtain ⟨nv,_,eight,cap,v,w,c,hv,hw,dv,dw,hc,count,cuts⟩ :=
      limits153 M (by omega) low d t st deg ori no
    by_cases few : e ≤ 9
    · refine no (small e n m (by omega) few nv nm (by omega) d t hd ht sd st ?_)
      intro I J
      have := cap I J
      omega
    by_cases torus : n+m = e
    · exact no (flat e n m (by omega) nv nm eight torus d t hd ht sd st cap
        M v w c hv hw dv dw hc count cuts)
    exact no (higher e n m (by omega) nv nm eight (by omega) parity d t hd ht sd st cap
      M v w c hv hw dv dw hc count cuts)
  intro e n m hn hm d t hd ht sd st low M deg ori
  rcases le_total n m with nm|mn
  · exact ordered e n m hn hm nm d t hd ht sd st low M deg ori
  obtain ⟨D,f⟩ := swap_exists M
  refine swap_twin d t (ordered e m n hm hn mn t d ht hd st sd (by omega)
    D (swap_degrees M D f d t deg) ?_)
  obtain ⟨c,hc⟩ := ori
  exact ⟨c,fun i a => by rw [f];exact hc _ _⟩

end OMA.R_arxiv_2008_00573_R1_H2_R2
