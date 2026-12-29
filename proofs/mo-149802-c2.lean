import OMAStatements.S_mo_149802_c2

namespace OMA.P_mo_149802_c2

open OMA.S_mo_149802_c2

universe u

variable {α : Type u}

/-! ### Regular sets are closed under the operations -/

theorem reg_zero : IsRegularSet (0 : Language α) := ⟨0, rfl⟩
theorem reg_one : IsRegularSet (1 : Language α) := ⟨1, rfl⟩
theorem reg_char (a : α) : IsRegularSet ({[a]} : Language α) := ⟨.char a, rfl⟩
theorem reg_add {L K : Language α} : IsRegularSet L → IsRegularSet K → IsRegularSet (L + K) := by
  rintro ⟨P, rfl⟩ ⟨Q, rfl⟩
  exact ⟨P + Q, rfl⟩
theorem reg_mul {L K : Language α} : IsRegularSet L → IsRegularSet K → IsRegularSet (L * K) := by
  rintro ⟨P, rfl⟩ ⟨Q, rfl⟩
  exact ⟨P * Q, rfl⟩
theorem reg_star {L : Language α} : IsRegularSet L → IsRegularSet (KStar.kstar L) := by
  rintro ⟨P, rfl⟩
  exact ⟨P.star, rfl⟩
theorem reg_sum {ι : Type*} (s : Finset ι) (f : ι → Language α)
    (h : ∀ i ∈ s, IsRegularSet (f i)) : IsRegularSet (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reg_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact reg_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem mem_sum {ι : Type*} (s : Finset ι) (f : ι → Language α) (w : List α) :
    w ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, w ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Language.notMem_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Language.mem_add, ih]
    simp

/-! ### Linear systems of language equations, solved by elimination and Arden's rule -/

theorem solve : ∀ (n : ℕ) (X : Fin n → Language α) (A : Fin n → Fin n → Language α)
    (B : Fin n → Language α), (∀ i j, IsRegularSet (A i j)) → (∀ i j, [] ∉ A i j) →
    (∀ i, IsRegularSet (B i)) → (∀ i, X i = ∑ j, A i j * X j + B i) → ∀ i, IsRegularSet (X i) := by
  intro n
  induction n with
  | zero => intro X A B _ _ _ _ i; exact i.elim0
  | succ n ih =>
    intro X A B hA hε hB hX
    have h0 : X 0 = KStar.kstar (A 0 0) * (∑ j : Fin n, A 0 j.succ * X j.succ + B 0) := by
      rw [← Language.self_eq_mul_add_iff (hε 0 0), ← add_assoc, ← Fin.sum_univ_succ (fun j => A 0 j * X j)]
      exact hX 0
    have hs : ∀ i : Fin n, IsRegularSet (X i.succ) := by
      apply ih (fun i => X i.succ)
        (fun i j => A i.succ 0 * KStar.kstar (A 0 0) * A 0 j.succ + A i.succ j.succ)
        (fun i => A i.succ 0 * KStar.kstar (A 0 0) * B 0 + B i.succ)
      · intro i j
        exact reg_add (reg_mul (reg_mul (hA _ _) (reg_star (hA _ _))) (hA _ _)) (hA _ _)
      · intro i j h
        rw [Language.mem_add] at h
        rcases h with h | h
        · obtain ⟨a, _, b, hb, hab⟩ := Language.mem_mul.1 h
          rw [List.append_eq_nil_iff] at hab
          exact hε _ _ (hab.2 ▸ hb)
        · exact hε _ _ h
      · intro i
        exact reg_add (reg_mul (reg_mul (hA _ _) (reg_star (hA _ _))) (hB _)) (hB _)
      · intro i
        show X i.succ = _
        conv_lhs => rw [hX i.succ, Fin.sum_univ_succ, h0]
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
        abel
    intro i
    refine Fin.cases ?_ hs i
    rw [h0]
    exact reg_mul (reg_star (hA _ _))
      (reg_add (reg_sum _ _ fun j _ => reg_mul (hA _ _) (hs j)) (hB _))

theorem reg_of_classes [Finite α] {L : Language α} (h : ConsistsOfClasses L) : IsRegularSet L := by
  classical
  obtain ⟨c, hc, S, hS⟩ := h
  have := Fintype.ofFinite α
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin c.Quotient
  let X : Fin n → Language α := fun i => {w | e.symm i * (FreeMonoid.ofList w : c.Quotient) ∈ S}
  let A : Fin n → Fin n → Language α := fun i j =>
    ∑ a ∈ Finset.univ.filter (fun a : α => e.symm i * (FreeMonoid.ofList [a] : c.Quotient) = e.symm j),
      ({[a]} : Language α)
  let B : Fin n → Language α := fun i => if e.symm i ∈ S then 1 else 0
  have key : ∀ i, IsRegularSet (X i) := by
    apply solve n X A B
    · exact fun i j => reg_sum _ _ fun a _ => reg_char a
    · intro i j h
      obtain ⟨a, _, ha⟩ := (mem_sum _ _ _).1 h
      exact absurd (Set.mem_singleton_iff.1 ha) (by simp)
    · intro i
      show IsRegularSet (if e.symm i ∈ S then 1 else 0)
      split_ifs
      · exact reg_one
      · exact reg_zero
    · intro i
      ext w
      rw [Language.mem_add, mem_sum]
      have hX : ∀ i w, w ∈ X i ↔ e.symm i * (FreeMonoid.ofList w : c.Quotient) ∈ S :=
        fun _ _ => Iff.rfl
      have hcons : ∀ (a : α) (w : List α), (FreeMonoid.ofList (a :: w) : c.Quotient) =
          (FreeMonoid.ofList [a] : c.Quotient) * (FreeMonoid.ofList w : c.Quotient) :=
        fun _ _ => rfl
      have hAX : ∀ j, w ∈ A i j * X j ↔ ∃ a v, w = a :: v ∧
          e.symm i * (FreeMonoid.ofList [a] : c.Quotient) = e.symm j ∧ v ∈ X j := by
        intro j
        rw [Language.mem_mul]
        constructor
        · rintro ⟨x, hx, v, hv, rfl⟩
          obtain ⟨a, ha, hxa⟩ := (mem_sum _ _ _).1 hx
          obtain rfl := Set.mem_singleton_iff.1 hxa
          exact ⟨a, v, rfl, (Finset.mem_filter.1 ha).2, hv⟩
        · rintro ⟨a, v, rfl, ha, hv⟩
          exact ⟨[a], (mem_sum _ _ _).2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Set.mem_singleton _⟩, v, hv, rfl⟩
      simp only [hAX]
      cases w with
      | nil =>
        have h1 : (FreeMonoid.ofList ([] : List α) : c.Quotient) = 1 := rfl
        rw [hX, h1, mul_one]
        by_cases hi : e.symm i ∈ S <;> simp [B, hi, Language.mem_one, Language.notMem_zero]
      | cons a v =>
        have hB : (a :: v) ∉ B i := by
          by_cases hi : e.symm i ∈ S <;> simp [B, hi, Language.mem_one, Language.notMem_zero]
        rw [hX, hcons, ← mul_assoc]
        constructor
        · intro h
          refine Or.inl ⟨e (e.symm i * (FreeMonoid.ofList [a] : c.Quotient)), Finset.mem_univ _,
            a, v, rfl, by simp, ?_⟩
          rw [hX]
          simpa using h
        · rintro (⟨j, _, a', v', h, ha, hv⟩ | h)
          · obtain ⟨rfl, rfl⟩ := List.cons.inj h
            rw [ha]
            exact (hX _ _).1 hv
          · exact absurd h hB
  have h1 : X (e 1) = L := by
    ext w
    show e.symm (e 1) * (FreeMonoid.ofList w : c.Quotient) ∈ S ↔ _
    rw [hS, Equiv.symm_apply_apply, one_mul]
  exact h1 ▸ key (e 1)

/-! ### Left quotients of languages -/

/-- The left quotient of `L` by the word `u`. -/
def lq (L : Language α) (u : List α) : Language α := {y | u ++ y ∈ L}

theorem mem_lq {L : Language α} {u y : List α} : y ∈ lq L u ↔ u ++ y ∈ L := Iff.rfl

/-- The union of a set of languages. -/
def un (T : Set (Language α)) : Language α := {y | ∃ A ∈ T, y ∈ A}

theorem mem_un {T : Set (Language α)} {y : List α} : y ∈ un T ↔ ∃ A ∈ T, y ∈ A := Iff.rfl

theorem fin_add {L K : Language α} (hL : (Set.range (lq L)).Finite) (hK : (Set.range (lq K)).Finite) :
    (Set.range (lq (L + K))).Finite := by
  refine (hL.image2 (fun A B => A + B) hK).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨_, ⟨u, rfl⟩, _, ⟨u, rfl⟩, rfl⟩

theorem fin_mul {L K : Language α} (hL : (Set.range (lq L)).Finite) (hK : (Set.range (lq K)).Finite) :
    (Set.range (lq (L * K))).Finite := by
  refine (hL.image2 (fun A T => A * K + un T) hK.finite_subsets).subset ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨_, ⟨u, rfl⟩, {A | ∃ w v, u = w ++ v ∧ w ∈ L ∧ lq K v = A}, ?_, ?_⟩
  · rintro _ ⟨w, v, _, _, rfl⟩
    exact ⟨v, rfl⟩
  · ext y
    simp only [Language.mem_add, mem_lq, Language.mem_mul, mem_un]
    constructor
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨_, ⟨w, v, rfl, hw, rfl⟩, hy⟩)
      · exact ⟨u ++ a, ha, b, hb, by simp⟩
      · exact ⟨w, hw, v ++ y, hy, by simp⟩
    · rintro ⟨a, ha, b, hb, h⟩
      rcases List.append_eq_append_iff.1 h with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · exact Or.inr ⟨_, ⟨a, c, rfl, ha, rfl⟩, hb⟩
      · exact Or.inl ⟨c, ha, b, hb, rfl⟩

theorem star_split {L : Language α} : ∀ (l : List (List α)), (∀ x ∈ l, x ∈ L) →
    ∀ u y, u ≠ [] → u ++ y = l.flatten →
    ∃ w v y₁ y₂, u = w ++ v ∧ w ∈ KStar.kstar L ∧ v ++ y₁ ∈ L ∧ y₂ ∈ KStar.kstar L ∧ y = y₁ ++ y₂ := by
  intro l
  induction l with
  | nil => intro _ u y hu h; simp at h; exact absurd h.1 hu
  | cons f l ih =>
    intro hl u y hu h
    rw [List.flatten_cons] at h
    have hf : f ∈ L := hl f (by simp)
    have hl' : ∀ x ∈ l, x ∈ L := fun x hx => hl x (by simp [hx])
    have hnil : [] ∈ KStar.kstar L := Language.mem_kstar.2 ⟨[], rfl, by simp⟩
    rcases List.append_eq_append_iff.1 h with ⟨c, rfl, rfl⟩ | ⟨c, rfl, h2⟩
    · exact ⟨[], u, c, l.flatten, rfl, hnil, hf, Language.mem_kstar.2 ⟨l, rfl, hl'⟩, rfl⟩
    · by_cases hc : c = []
      · subst hc
        exact ⟨[], f, [], y, by simp, hnil, by simpa using hf,
          Language.mem_kstar.2 ⟨l, by simpa using h2.symm, hl'⟩, rfl⟩
      · obtain ⟨w, v, y₁, y₂, rfl, hw, hv, hy, rfl⟩ := ih hl' c y hc h2.symm
        refine ⟨f ++ w, v, y₁, y₂, by simp, ?_, hv, hy, rfl⟩
        obtain ⟨m, rfl, hm⟩ := Language.mem_kstar.1 hw
        exact Language.mem_kstar.2 ⟨f :: m, by simp, by simpa [hf] using hm⟩

theorem fin_star {L : Language α} (hL : (Set.range (lq L)).Finite) :
    (Set.range (lq (KStar.kstar L))).Finite := by
  refine ((hL.finite_subsets.image (fun T => un T * KStar.kstar L)).insert (KStar.kstar L)).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases hu : u = []
  · subst hu; exact Or.inl rfl
  refine Or.inr ⟨{A | ∃ w v, u = w ++ v ∧ w ∈ KStar.kstar L ∧ lq L v = A}, ?_, ?_⟩
  · rintro _ ⟨w, v, _, _, rfl⟩
    exact ⟨v, rfl⟩
  · ext y
    simp only [mem_lq, Language.mem_mul, mem_un]
    constructor
    · rintro ⟨a, ⟨_, ⟨w, v, rfl, hw, rfl⟩, ha⟩, b, hb, rfl⟩
      obtain ⟨m, rfl, hm⟩ := Language.mem_kstar.1 hw
      obtain ⟨k, rfl, hk⟩ := Language.mem_kstar.1 hb
      refine Language.mem_kstar.2 ⟨m ++ (v ++ a) :: k, by simp, ?_⟩
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact hm x h
      · rcases List.mem_cons.1 h with rfl | h
        · exact ha
        · exact hk x h
    · intro h
      obtain ⟨l, hl, hl'⟩ := Language.mem_kstar.1 h
      obtain ⟨w, v, y₁, y₂, h1, hw, hv, hy, rfl⟩ := star_split l hl' u y hu hl
      exact ⟨y₁, ⟨_, ⟨w, v, h1, hw, rfl⟩, hv⟩, y₂, hy, rfl⟩

theorem fin_reg (P : RegularExpression α) : (Set.range (lq P.matches')).Finite := by
  induction P with
  | zero =>
    refine (Set.finite_singleton (0 : Language α)).subset ?_
    rintro _ ⟨u, rfl⟩
    rfl
  | epsilon =>
    refine (Set.toFinite {(1 : Language α), 0}).subset ?_
    rintro _ ⟨u, rfl⟩
    cases u with
    | nil => exact Or.inl rfl
    | cons a u =>
      right
      ext y
      show (a :: u) ++ y ∈ (1 : Language α) ↔ _
      simp [Language.mem_one, Language.notMem_zero]
  | char a =>
    refine (Set.toFinite {({[a]} : Language α), 1, 0}).subset ?_
    rintro _ ⟨u, rfl⟩
    rcases u with _ | ⟨b, _ | ⟨d, u⟩⟩
    · exact Or.inl rfl
    · by_cases h : b = a
      · right; left
        ext y
        show [b] ++ y ∈ ({[a]} : Set (List α)) ↔ _
        simp [Language.mem_one, h]
      · right; right
        ext y
        show [b] ++ y ∈ ({[a]} : Set (List α)) ↔ _
        simp [Language.notMem_zero, h]
    · right; right
      ext y
      show (b :: d :: u) ++ y ∈ ({[a]} : Set (List α)) ↔ _
      simp [Language.notMem_zero]
  | plus P Q hP hQ => exact fin_add hP hQ
  | comp P Q hP hQ => exact fin_mul hP hQ
  | star P hP => exact fin_star hP

/-! ### From finitely many left quotients to a finite congruence -/

/-- Two words are congruent when they have the same contexts in `L`. -/
def ctx (L : Language α) : Con (FreeMonoid α) where
  r u v := ∀ x y : FreeMonoid α, (x * u * y).toList ∈ L ↔ (x * v * y).toList ∈ L
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x y => (h x y).symm, fun h k x y => (h x y).trans (k x y)⟩
  mul' := by
    intro a b c d h k x y
    have h1 := h x (c * y)
    have h2 := k (x * b) y
    simp only [mul_assoc] at h1 h2 ⊢
    exact h1.trans h2

theorem ctx_iff {L : Language α} {u v : FreeMonoid α} : ctx L u v ↔
    ∀ x y : FreeMonoid α, (x * u * y).toList ∈ L ↔ (x * v * y).toList ∈ L := Iff.rfl

theorem classes_of_fin {L : Language α} (h : (Set.range (lq L)).Finite) : ConsistsOfClasses L := by
  have := h.to_subtype
  refine ⟨ctx L, ?_, {q | ∃ w ∈ L, (FreeMonoid.ofList w : (ctx L).Quotient) = q}, ?_⟩
  · have hm : ∀ (A : Set.range (lq L)) (u : List α), lq A.1 u ∈ Set.range (lq L) := by
      rintro ⟨_, x, rfl⟩ u
      refine ⟨x ++ u, ?_⟩
      ext y
      simp [mem_lq]
    let f : (ctx L).Quotient → Set.range (lq L) → Set.range (lq L) :=
      fun q A => ⟨lq A.1 (FreeMonoid.toList (Quotient.out q)), hm A _⟩
    refine Finite.of_injective f ?_
    intro p q hpq
    have hr : ctx L (Quotient.out p) (Quotient.out q) := by
      rw [ctx_iff]
      intro x y
      have h1 := congrArg Subtype.val (congrFun hpq ⟨lq L x.toList, x.toList, rfl⟩)
      have h2 := Set.ext_iff.1 h1 y.toList
      change x.toList ++ ((Quotient.out p).toList ++ y.toList) ∈ L ↔
        x.toList ++ ((Quotient.out q).toList ++ y.toList) ∈ L at h2
      simpa only [FreeMonoid.toList_mul, List.append_assoc] using h2
    have h3 := (Con.eq (ctx L)).2 hr
    have hp : ((Quotient.out p : FreeMonoid α) : (ctx L).Quotient) = p := Quotient.out_eq p
    have hq : ((Quotient.out q : FreeMonoid α) : (ctx L).Quotient) = q := Quotient.out_eq q
    rw [← hp, ← hq, h3]
  · intro w
    constructor
    · exact fun hw => ⟨w, hw, rfl⟩
    · rintro ⟨v, hv, hvw⟩
      have := ctx_iff.1 ((Con.eq (ctx L)).1 hvw) 1 1
      simpa using this.1 (by simpa using hv)

end OMA.P_mo_149802_c2

open OMA.P_mo_149802_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_149802_c2.main := by
  intro α _ L
  constructor
  · exact reg_of_classes
  · rintro ⟨P, rfl⟩
    exact classes_of_fin (fin_reg P)
