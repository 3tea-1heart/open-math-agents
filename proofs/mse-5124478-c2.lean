import OMAStatements.S_mse_5124478_c2
import Mathlib

namespace OMA.P_mse_5124478_c2

open FirstOrder Cardinal OMA.S_mse_5124478_c2

inductive Op : ℕ → Type
  | mul : Op 2
  | swap : Op 1

def sqLang : FirstOrder.Language.{0, 0} := ⟨Op, fun _ => Empty⟩

instance sqAlg : sqLang.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty Empty)

instance sqCount : Countable (Σ n, sqLang.Functions n) := by
  have : Function.Injective (fun p : (Σ n, sqLang.Functions n) => p.1) := by
    rintro ⟨n, f⟩ ⟨m, g⟩ h
    change n = m at h
    subst h
    change Op n at f g
    cases f <;> cases g <;> rfl
  exact this.countable

abbrev Tm := sqLang.Term ℕ

def m (s t : Tm) : Tm := .func (show sqLang.Functions 2 from Op.mul) ![s, t]
def sw (s : Tm) : Tm := .func (show sqLang.Functions 1 from Op.swap) ![s]
def x : Tm := .var 0
def y : Tm := .var 1
def z : Tm := .var 2

def E : Set (Tm × Tm) :=
  {(m x x, x), (m (m x y) z, m x z), (m x (m y z), m x z), (sw (sw x), x),
    (sw (m x y), m (sw y) (sw x))}

def mu {A : Type} (S : sqLang.Structure A) (a b : A) : A :=
  S.funMap (show sqLang.Functions 2 from Op.mul) ![a, b]
def si {A : Type} (S : sqLang.Structure A) (a : A) : A :=
  S.funMap (show sqLang.Functions 1 from Op.swap) ![a]

lemma real_m {A : Type} (S : sqLang.Structure A) (v : ℕ → A) (s t : Tm) :
    (m s t).realize v = mu S (s.realize v) (t.realize v) := by
  unfold m mu
  rw [Language.Term.realize_func]
  congr 1
  funext i; fin_cases i <;> rfl

lemma real_sw {A : Type} (S : sqLang.Structure A) (v : ℕ → A) (s : Tm) :
    (sw s).realize v = si S (s.realize v) := by
  unfold sw si
  rw [Language.Term.realize_func]
  congr 1
  funext i; fin_cases i; rfl

structure Laws {A : Type} (S : sqLang.Structure A) : Prop where
  idem : ∀ a, mu S a a = a
  left : ∀ a b c, mu S (mu S a b) c = mu S a c
  right : ∀ a b c, mu S a (mu S b c) = mu S a c
  invol : ∀ a, si S (si S a) = a
  anti : ∀ a b, si S (mu S a b) = mu S (si S b) (si S a)

lemma variety_iff {A : Type} (S : sqLang.Structure A) :
    Variety E A S ↔ Nonempty A ∧ Laws S := by
  unfold Variety
  refine and_congr_right fun _ => ?_
  simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    real_m, real_sw, x, y, z, Language.Term.realize_var]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun a => h1 fun _ => a,
      fun a b c => h2 fun n => if n = 0 then a else if n = 1 then b else c,
      fun a b c => h3 fun n => if n = 0 then a else if n = 1 then b else c,
      fun a => h4 fun _ => a,
      fun a b => h5 fun n => if n = 0 then a else b⟩
  · intro h
    exact ⟨fun v => h.idem _, fun v => h.left _ _ _, fun v => h.right _ _ _,
      fun v => h.invol _, fun v => h.anti _ _⟩

/-- fixed points of the swap -/
def Fx {A : Type} (S : sqLang.Structure A) : Type := {a : A // si S a = a}

def split {A : Type} (S : sqLang.Structure A) (h : Laws S) : A ≃ Fx S × Fx S where
  toFun a := (⟨mu S a (si S a), by rw [h.anti, h.invol]⟩,
    ⟨mu S (si S a) a, by rw [h.anti, h.invol]⟩)
  invFun p := mu S p.1.1 p.2.1
  left_inv a := by simp only [h.left, h.right, h.idem]
  right_inv := by
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
      simp only [h.anti, hp, hq, h.left, h.right, h.idem]

/-- the square of a set -/
def sq (Y : Type) : sqLang.Structure (Y × Y) where
  funMap {n} f := match n, f with
    | _, Op.mul => fun v => ((v 0).1, (v 1).2)
    | _, Op.swap => fun v => ((v 0).2, (v 0).1)
  RelMap r := isEmptyElim r

lemma sq_variety (Y : Type) [Nonempty Y] : Variety E (Y × Y) (sq Y) := by
  rw [variety_iff]
  exact ⟨inferInstance, ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩⟩

lemma fx_card {A : Type} (S : sqLang.Structure A) (h : Laws S) (hA : #A = ℵ₀) :
    #(Fx S) = ℵ₀ := by
  have h1 : #A = #(Fx S) * #(Fx S) := by
    rw [Cardinal.mk_congr (split S h), Cardinal.mk_prod]; simp
  have h2 : #(Fx S) ≤ ℵ₀ := hA ▸ Cardinal.mk_subtype_le _
  refine le_antisymm h2 (not_lt.1 fun h3 => ?_)
  have := Cardinal.mul_lt_aleph0 h3 h3
  rw [← h1, hA] at this
  exact lt_irrefl _ this

lemma categorical : IsAleph0Categorical (Variety E) := by
  refine ⟨⟨ℕ × ℕ, sq ℕ, sq_variety ℕ, by simp⟩, ?_⟩
  intro A B S T hA hB cA cB
  have lA := ((variety_iff S).1 hA).2
  have lB := ((variety_iff T).1 hB).2
  obtain ⟨e⟩ := Cardinal.eq.1 ((fx_card S lA cA).trans (fx_card T lB cB).symm)
  let F : A ≃ B := (split S lA).trans ((e.prodCongr e).trans (split T lB).symm)
  have hF : ∀ a, F a = mu T (e (split S lA a).1).1 (e (split S lA a).2).1 := fun _ => rfl
  have h1 : ∀ a b, F (mu S a b) = mu T (F a) (F b) := by
    intro a b
    have k1 : (split S lA (mu S a b)).1 = (split S lA a).1 := by
      apply Subtype.ext
      change mu S (mu S a b) (si S (mu S a b)) = mu S a (si S a)
      simp only [lA.left, lA.right, lA.anti]
    have k2 : (split S lA (mu S a b)).2 = (split S lA b).2 := by
      apply Subtype.ext
      change mu S (si S (mu S a b)) (mu S a b) = mu S (si S b) b
      simp only [lA.left, lA.right, lA.anti]
    rw [hF, hF, hF, k1, k2, lB.left, lB.right]
  have h2 : ∀ a, F (si S a) = si T (F a) := by
    intro a
    have k1 : (split S lA (si S a)).1 = (split S lA a).2 := by
      apply Subtype.ext
      change mu S (si S a) (si S (si S a)) = mu S (si S a) a
      rw [lA.invol]
    have k2 : (split S lA (si S a)).2 = (split S lA a).1 := by
      apply Subtype.ext
      change mu S (si S (si S a)) (si S a) = mu S a (si S a)
      rw [lA.invol]
    rw [hF, hF, k1, k2, lB.anti, (e _).2, (e _).2]
  refine ⟨⟨F, ?_, fun r => isEmptyElim r⟩⟩
  intro n f v
  change Op n at f
  cases f with
  | mul =>
    have a1 : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have a2 : F ∘ v = ![F (v 0), F (v 1)] := by funext i; fin_cases i <;> rfl
    change F (S.funMap (show sqLang.Functions 2 from Op.mul) v) =
      T.funMap (show sqLang.Functions 2 from Op.mul) (F ∘ v)
    rw [a2, a1]; exact h1 _ _
  | swap =>
    have a1 : v = ![v 0] := by funext i; fin_cases i; rfl
    have a2 : F ∘ v = ![F (v 0)] := by funext i; fin_cases i; rfl
    change F (S.funMap (show sqLang.Functions 1 from Op.swap) v) =
      T.funMap (show sqLang.Functions 1 from Op.swap) (F ∘ v)
    rw [a2, a1]; exact h2 _

/-- no algebra with two elements -/
lemma no_two (S : sqLang.Structure Bool) : ¬ Variety E Bool S := by
  intro h
  have l := ((variety_iff S).1 h).2
  have h1 := Nat.card_congr (split S l)
  rw [Nat.card_prod] at h1
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool] at h1
  generalize Nat.card (Fx S) = k at h1
  have : k < 2 := by nlinarith
  interval_cases k <;> omega

lemma field_false (K : Type) [Field K] [Finite K]
    (h : ∀ n : ℕ, 0 < n → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V),
      Nat.card V = n * n) : False := by
  have key : ∀ n : ℕ, 1 < n → Nat.card K ∣ n * n := by
    intro n hn
    obtain ⟨V, _, _, hV⟩ := h n (by omega)
    have : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; positivity)
    have hc := Module.natCard_eq_pow_finrank (K := K) (V := V)
    rw [← hV, hc]
    refine dvd_pow_self _ fun h0 => ?_
    rw [h0, pow_zero, hV] at hc
    nlinarith
  have h1 := Nat.dvd_gcd (key 2 (by norm_num)) (key 3 (by norm_num))
  have h2 : 1 < Nat.card K := Finite.one_lt_card
  norm_num at h1
  omega

end OMA.P_mse_5124478_c2

open OMA.S_mse_5124478_c2 OMA.P_mse_5124478_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_5124478_c2.main := by
  refine ⟨sqLang, sqAlg, sqCount, E, categorical, ?_, ?_, ?_, ?_⟩
  · rintro ⟨I, J, -, h⟩
    obtain ⟨S, hS, -⟩ := h Bool ⟨fun f => isEmptyElim f, fun r => isEmptyElim r⟩
      ⟨inferInstance, by simp⟩
    exact no_two S hS
  · rintro ⟨I, J, -, h⟩
    obtain ⟨S, hS, -⟩ := h Bool ⟨fun _ _ => true, fun r => Empty.elim r⟩
      ⟨inferInstance, by simp⟩
    exact no_two S hS
  · rintro K _ _ ⟨I, J, h, -⟩
    refine field_false K fun n hn => ?_
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨T, ⟨V, i1, i2, i3, -⟩, -⟩ := h _ _ (sq_variety (Fin n))
    refine ⟨V, i1, i2, ?_⟩
    rw [Nat.card_congr (Equiv.vaddConst (Classical.arbitrary (Fin n × Fin n)))]
    simp
  · rintro K _ _ ⟨I, J, h, -⟩
    refine field_false K fun n hn => ?_
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨T, ⟨i1, i2, -⟩, -⟩ := h _ _ (sq_variety (Fin n))
    exact ⟨_, i1, i2, by simp⟩
