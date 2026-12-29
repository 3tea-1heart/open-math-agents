import OMAReductions.R_shuffle_square_two_cuts_R2_H1_R1

/-!
# From opposing tight prices to a shuffle problem

E doubles each zero and leaves ones unchanged. The two tight tests,
applied at the three signed levels of 2p+q, force a feasible midpoint.
Doubling clears the denominator, leaving one inserted zero at each join.

H1 is the fixed-word correspondence (Hall matching and two copies per
zero). H2 is the remaining word problem, with no prices or markings.
Its premise doubles zeros twice in x,y,z and once at the two joins.
The conclusion doubles them once after cutting and permuting the input.

Adapted from our supporting work in R2H1/Lean/{R2H1,Descent}.lean
at https://github.com/djinyus/two-cuts-eight-ones/pull/1.
-/
namespace OMA.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1

open Finset OMA.S_shuffle_square_two_cuts OMA.R_shuffle_square_two_cuts_R2_H1_R1

def H1 : Prop :=
  let E : List (Fin 2) → List (Fin 2) := fun w : List (Fin 2) => w.flatMap fun a => if a = 0 then [0,0] else [1]
  ∀ t : List (Fin 2),
    let O := (range t.length).filter fun i => t[i]? = some 1
    let Z := (range t.length).filter fun i => t[i]? = some 0
    (∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
      ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
        0 ≤ ∑ i ∈ Z, max (p (A.filter (· < i)).card) (-p ((O \ A).filter (· < i)).card)) ↔
      IsShuffleSquare (E t)

def H2 : Prop :=
  let E : List (Fin 2) → List (Fin 2) := fun w : List (Fin 2) => w.flatMap fun a => if a = 0 then [0,0] else [1]
  ∀ x y z : List (Fin 2), Odd ((x ++ y ++ z).count 0) →
    IsShuffleSquare (E (E x ++ [0] ++ E y ++ [0] ++ E z)) →
    ∀ w, (w = y ++ x ++ [0] ++ z ∨ w = x ++ [0] ++ z ++ y) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ σ : Equiv.Perm (Fin 3),
        IsShuffleSquare (E (List.ofFn fun i => ![a,b,c] (σ i)).flatten)

section
variable (W : List (Fin 2) → (ℕ → ℤ) → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)
include hn hs

lemma midpoint (R B : ℕ → ℕ) (U : (ℕ → ℤ) → ℕ → ℤ)
    (hu : ∀ p k, U p k = max (p (R k)) (-p (B k))) (w : List (Fin 2)) (i j : ℕ)
    (test : ∀ p, (∀ k, -1 ≤ p k ∧ p k ≤ 1) → 0 ≤ W w (U p) + max (U p i) (U p j))
    (left : ∃ p, (∀ k, -1 ≤ p k ∧ p k ≤ 1) ∧ W w (U p) = 0 ∧ U p i = -1 ∧ U p j = 1)
    (right : ∃ p, (∀ k, -1 ≤ p k ∧ p k ≤ 1) ∧ W w (U p) = 0 ∧ U p i = 1 ∧ U p j = -1)
    (p : ℕ → ℤ) (hp : (∀ k, -1 ≤ p k ∧ p k ≤ 1)) :
    0 ≤ 2*W w (U p) + U p i + U p j := by
  let U₀ := U
  obtain ⟨f,hm,ho,hf,ht⟩ := price_levels
  let M := fun X : (ℕ → ℤ) → ℤ =>
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q)
  let P := fun T : (ℕ → ℤ) → ℤ => ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q
  have mdef : ∀ X, M X ↔
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q) := fun _ => Iff.rfl
  have pdef : ∀ T, P T ↔ ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q := fun _ => Iff.rfl
  have hm₁ (i) : M (fun p => U₀ p i) := by
    unfold U₀
    simp only [hu]
    exact point_menu f hm ho M mdef _ _
  have pay : P (fun p => W w (U₀ p)) := weight_payments W hn hs P (payment_zero f P pdef)
    (fun hx hy => payment_add f P pdef hx hy) U₀
    (fun i => menu_payment f ht M P mdef pdef (hm₁ i)) w
  obtain ⟨q,hq,eq,xi,xj⟩ := left
  obtain ⟨r,hr,er,yi,yj⟩ := right
  have hh : ∀ s, (∀ k, -1 ≤ s k ∧ s k ≤ 1) → 0 ≤ 2*W w (U p)+W w (U s)+
      max (2*U p i+U s i) (2*U p j+U s j) := by
    intro s hs'
    simpa using average f hm hf ht M P mdef pdef (r:=1) pay (hm₁ i) (hm₁ j)
      (by simpa [U₀] using test) hp hs'
  have a := hh q hq
  have b := hh r hr
  rw [eq,xi,xj] at a
  rw [er,yi,yj] at b
  have hi : -1 ≤ U p i ∧ U p i ≤ 1 := (hm₁ i).1 p hp
  have hj : -1 ≤ U p j ∧ U p j ≤ 1 := (hm₁ j).1 p hp
  omega


lemma double_weight (E : List (Fin 2) → List (Fin 2))
    (he : E = fun w : List (Fin 2) => w.flatMap fun a => if a = 0 then [0,0] else [1])
    (w : List (Fin 2)) (p : ℕ → ℤ) :
    (E w).count 1 = w.count 1 ∧ W (E w) p = 2*W w p := by
  have ea (a b) : E (a ++ b) = E a ++ E b := by simp [he]
  induction w using List.reverseRecOn with
  | nil => simp [he,hn]
  | append_singleton w a ih =>
    rw [ea]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl|rfl
    · rw [show E [0] = [0] ++ [0] by rw [he]; rfl,← List.append_assoc,hs,hs,hs]
      simp [ih.1,ih.2]
      ring
    · rw [show E [1] = [1] by rw [he]; rfl,hs,hs]
      simp [ih.1,ih.2]

end

theorem main : H1 → H2 → OMA.R_shuffle_square_two_cuts_R2_H1_R1.H2 := by
  intro hall repair W hn hs x y z R B hr hb ht v l r u F unit he ho test left right w hw
  let E : List (Fin 2) → List (Fin 2) := fun w : List (Fin 2) => w.flatMap fun a => if a = 0 then [0,0] else [1]
  let t := E x ++ [0] ++ E y ++ [0] ++ E z
  have ea (a b) : E (a ++ b) = E a ++ E b := by simp [E]
  have marks (s) := (double_weight W hn hs E rfl s (fun _ => 0)).1
  have eq : t.count 1 = v.count 1 := by simp [t,v,List.count_append,marks]
  have good : IsShuffleSquare (E t) := by
    apply (hall t).mp
    obtain ⟨A,ha,hx,hy,hp⟩ := realize_marks W hn hs R B hr hb ht t
    refine ⟨A,ha,hx.trans (by rw [eq,he,← eq]; exact hy.symm),?_⟩
    intro p hu
    rw [← hp p]
    have e := weight_sites W hn hs (E x) (E y) (E z) 1 1 (u p)
    rw [← ea,← ea,marks,marks,(double_weight W hn hs E rfl _ _).2] at e
    change W t _ = _ at e
    change 0 ≤ W t (u p)
    rw [e,Nat.cast_one,one_mul,one_mul]
    exact midpoint W hn hs R B u (fun _ _ => rfl) v l r test left right p hu
  obtain ⟨a,b,c,hw',σ,good'⟩ := repair x y z ho good w hw
  exact ⟨a,b,c,hw',σ,(hall _).mpr good'⟩

end OMA.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1
