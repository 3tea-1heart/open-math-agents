import OMAStatements.S_oeis_a309221
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A309221: the normalized expected range of a knight's random walk is an integer

For `n ≥ 1`, `a n` is the total number of visited squares over all `8^n` move sequences, divided by
`8`. The eight symmetries of the square act simply transitively on the eight knight moves: `L m`
sends the move `(false, false, false)` to `m` and permutes the moves via `σ m`. Applying `L m` to a
whole walk maps its visited set injectively, so the size is unchanged (`card_map`). Hence all eight
fibres `{w | w 0 = m}` have the same total (`fiber`), and the sum is `8` times an integer.
-/

namespace OMA.A309221Proof
open OMA.S_oeis_a309221 Finset

/-- The symmetry of the square that sends the move `(false, false, false)` to `m`
(swap the coordinates if `m.1`, then negate x if `m.2.1` and y if `m.2.2`). -/
def L (m : Move) (p : ℤ × ℤ) : ℤ × ℤ :=
  let q := if m.1 then (p.2, p.1) else p
  (if m.2.1 then -q.1 else q.1, if m.2.2 then -q.2 else q.2)

/-- The induced permutation of the eight knight moves. -/
def σ (m m' : Move) : Move :=
  (xor m'.1 m.1, xor (if m.1 then m'.2.2 else m'.2.1) m.2.1,
    xor (if m.1 then m'.2.1 else m'.2.2) m.2.2)

lemma jump_σ : ∀ m m' : Move, jump (σ m m') = L m (jump m') := by decide

lemma σ_bij : ∀ m : Move, Function.Bijective (σ m) := by decide

lemma σ_zero : ∀ m : Move, σ m (false, false, false) = m := by decide

lemma L_add (m : Move) (p q : ℤ × ℤ) : L m (p + q) = L m p + L m q := by
  rcases m with ⟨_|_, _|_, _|_⟩ <;> simp [L, Prod.ext_iff, add_comm]

lemma L_zero : ∀ m : Move, L m 0 = 0 := by decide

lemma L_inj (m : Move) : Function.Injective (L m) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  rcases m with ⟨_|_, _|_, _|_⟩ <;> simp [L, Prod.ext_iff] at h ⊢ <;> omega

lemma visited_map (m : Move) : ∀ ws : List Move,
    visited (ws.map (σ m)) = (visited ws).image (L m)
  | [] => by simp [visited, L_zero]
  | m' :: ws => by
    simp only [List.map_cons, visited, visited_map m ws, image_insert, L_zero,
      image_image]
    congr 2
    funext p
    simp [jump_σ, L_add]

lemma card_map (m : Move) {n : ℕ} (w : Fin n → Move) :
    (visited (List.ofFn (σ m ∘ w))).card = (visited (List.ofFn w)).card := by
  rw [← List.map_ofFn, visited_map, card_image_of_injective _ (L_inj m)]

/-- Every fibre `{w | w 0 = m}` has the same total as the fibre of `(false, false, false)`. -/
lemma fiber (n : ℕ) (m : Move) :
    ∑ w ∈ univ.filter (fun w : Fin (n + 1) → Move => w 0 = m), (visited (List.ofFn w)).card =
    ∑ w ∈ univ.filter (fun w : Fin (n + 1) → Move => w 0 = (false, false, false)),
      (visited (List.ofFn w)).card := by
  let e : Move ≃ Move := Equiv.ofBijective (σ m) (σ_bij m)
  rw [sum_filter, sum_filter]
  symm
  apply Fintype.sum_equiv ((Equiv.refl (Fin (n+1))).arrowCongr e)
  intro w
  change _ = if e (w 0) = m then (visited (List.ofFn (σ m ∘ w))).card else 0
  have h : e (w 0) = m ↔ w 0 = (false,false,false) :=
    ⟨fun h => e.injective (h.trans (σ_zero m).symm), fun h => by rw [h]; exact σ_zero m⟩
  simp only [h,card_map]

lemma total (n : ℕ) :
    ∑ w : Fin (n + 1) → Move, (visited (List.ofFn w)).card =
    8 * ∑ w ∈ univ.filter (fun w : Fin (n + 1) → Move => w 0 = (false, false, false)),
      (visited (List.ofFn w)).card := by
  rw [← sum_fiberwise univ (fun w : Fin (n + 1) → Move => w 0)]
  rw [sum_congr rfl fun m _ => fiber n m, sum_const, card_univ]
  rfl

end OMA.A309221Proof
open OMA.A309221Proof OMA.S_oeis_a309221 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a309221.main := by
  intro n
  cases n with
  | zero => exact ⟨1, by simp [a]⟩
  | succ n =>
    refine ⟨(∑ w ∈ univ.filter (fun w : Fin (n + 1) → Move => w 0 = (false, false, false)),
      (visited (List.ofFn w)).card : ℕ), ?_⟩
    simp only [a, expectedRange]
    rw [total, show 3 * (n + 1) - 3 = 3 * n by omega]
    push_cast
    rw [pow_mul, pow_succ]
    norm_num
    field_simp
    ring

