import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R4
import Mathlib

/-! Count the Boolean assignments compatible with a prescribed agreement
pattern on a nonempty subset. A value at one anchor and all values outside
the subset determine the assignment. The union bound then gives an
assignment avoiding every pattern.
Credit: @mucoucah, @TheBeems. Source: https://erdosproblems.com/1029
-/

open Finset
open scoped Classical
noncomputable section
namespace OMAProof1029

private lemma bound (n : ℕ) (S : Finset (Fin n)) (hs : S.Nonempty)
    (code : Fin n → Fin n → Prop) :
    (univ.filter fun f : Fin n → Bool =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((f x = f y) ↔ code x y)).card ≤
        2 * 2 ^ (n - S.card) := by
  classical
  let T := univ.filter fun f : Fin n → Bool =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((f x = f y) ↔ code x y)
  obtain ⟨a, ha⟩ := hs
  let g : {f // f ∈ T} → Bool × ({x : Fin n // x ∉ S} → Bool) :=
    fun f => (f.val a, fun x => f.val x)
  have inj : Function.Injective g := by
    intro f h eq
    have ea : f.val a = h.val a := congrArg Prod.fst eq
    have out (x : Fin n) (hx : x ∉ S) : f.val x = h.val x :=
      congrFun (congrArg Prod.snd eq) ⟨x,hx⟩
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · by_cases e : x = a
      · simpa [e] using ea
      have hf := (mem_filter.mp f.property).2 x hx a ha e
      have hh := (mem_filter.mp h.property).2 x hx a ha e
      have iff' : (f.val x = f.val a) ↔ (h.val x = h.val a) := hf.trans hh.symm
      rw [ea] at iff'
      cases fa : h.val a <;> cases fx : f.val x <;> cases hx' : h.val x <;>
        simp_all
    · exact out x hx
  have b := Fintype.card_le_of_injective g inj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin] using b

theorem avoid (n k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset (Fin n) × Bool))
    (hs : ∀ p ∈ F, p.1.card = k) (hf : 2 * F.card < 2^k)
    (code : (Finset (Fin n) × Bool) → Fin n → Fin n → Prop) :
    ∃ f : Fin n → Prop, ∀ p ∈ F, ∃ x ∈ p.1, ∃ y ∈ p.1,
      x ≠ y ∧ ¬ ((f x ↔ f y) ↔ code p x y) := by
  classical
  let bad (p : Finset (Fin n) × Bool) := univ.filter fun f : Fin n → Bool =>
    ∀ x ∈ p.1, ∀ y ∈ p.1, x ≠ y → ((f x = f y) ↔ code p x y)
  have b (p) (hp : p ∈ F) : (bad p).card ≤ 2 * 2^(n-k) := by
    have ne : p.1.Nonempty := card_pos.mp (by rw [hs p hp]; omega)
    simpa only [bad, hs p hp] using bound n p.1 ne (code p)
  by_cases empty : F = ∅
  · exact ⟨fun _ => False, by simp [empty]⟩
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr empty
  have kn : k ≤ n := by
    have := card_le_card (subset_univ p.1)
    simpa [hs p hp] using this
  have small : (F.biUnion bad).card < (univ : Finset (Fin n → Bool)).card := by
    calc
      _ ≤ ∑ p ∈ F, (bad p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ F, 2 * 2^(n-k) := sum_le_sum b
      _ = (2 * F.card) * 2^(n-k) := by simp; ring
      _ < 2^k * 2^(n-k) := Nat.mul_lt_mul_of_pos_right hf (by positivity)
      _ = _ := by simp [← pow_add, Nat.add_sub_of_le kn]
  obtain ⟨f, _, hn⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨fun x => f x = true, ?_⟩
  intro q hq
  have h : ¬ ∀ x ∈ q.1, ∀ y ∈ q.1, x ≠ y → ((f x = f y) ↔ code q x y) := by
    intro h
    exact hn (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  push Not at h
  obtain ⟨x,hx,y,hy,ne,h⟩ := h
  refine ⟨x,hx,y,hy,ne,?_⟩
  have e : (f x = true ↔ f y = true) ↔ f x = f y := by
    cases h₁ : f x <;> cases h₂ : f y <;> simp
  intro v
  rcases h with ⟨eq,ne⟩ | ⟨ne,eq⟩
  · exact ne (v.mp (e.mpr eq))
  · exact ne (e.mp (v.mpr eq))

end OMAProof1029

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R4.H1 := by
  classical
  exact OMAProof1029.avoid

