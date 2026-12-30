import OMAReductions.R_oeis_a301743_R1_H2_R2
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Significant parts and exceptional trailing zeroes

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex (GPT-6).
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The queue specification and the guarded cut idea are from @bjquinn,
PR 385781, following @brennanmceachran and @qxy2003.

At the sample size Q squared, where Q = b^k and R = (b-1)^k, separate
a lower bound on the number of terms with small significant part from
an upper bound on the number with at least floor(Q/R) final zeroes.
Both sample estimates are open. The counting argument recovers the
required number of attained values, even from terms above the cutoff.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H1_R1
open OMA.S_oeis_a301743
open scoped Classical

theorem parent_lt {a : ℕ → ℕ} {n y t : ℕ} (h : a (n+1) = 10^t*y) (hy : 10 ≤ y) :
    y/10 < a (n+1) := by
  rw [h]
  exact lt_of_lt_of_le (by omega : y/10 < y) (Nat.le_mul_of_pos_left _ (by positivity))

/-- Recover an earlier actual term by removing the zeroes and the
last nonzero digit, using the finite rule directly. -/
theorem parent_hit {a : ℕ → ℕ} {n y t r : ℕ}
    (h : a (n+1) = 10^t*y) (hy : 10 ≤ y) (hz : y % 10 ≠ 0) :
    let D := fun x : ℕ => (Nat.digits 10 x).reverse
    let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
    C r (a (n+1)) →
    (∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∃ i ≤ n, a i = y/10 := by
  intro D C hc least
  obtain ⟨u,hu,_⟩ := hc
  have e : D (a (n+1)) = D (y/10) ++ y%10 :: List.replicate t 0 := by
    have hh := Nat.digits_append_zeroes_append_digits (b:=10) (k:=t)
      (n:=0) (by decide) (show 0 < y by omega)
    simp only [Nat.digits_zero,List.length_nil,Nat.zero_add,List.nil_append] at hh
    have hd := Nat.digits_add 10 (by decide) (y%10) (y/10) (by omega) (Or.inl hz)
    rw [Nat.mod_add_div] at hd
    unfold D
    rw [h,←hh,hd,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc]
    rfl
  have hh : C r (y/10) := by
    refine ⟨y%10 :: (List.replicate t 0 ++ u),?_,by simp [hz]⟩
    rw [hu,e,List.append_assoc,List.cons_append]
  by_contra hno
  exact (parent_lt h hy).not_ge (least _ (by omega) hh (fun i hi h' => hno ⟨i,hi,h'⟩))

/-- At arbitrarily large sample scales, sufficiently many post-seed
terms have a significant part between 10 and the sample cutoff. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∀ b : ℕ, 1 < b → ∀ K, ∃ k ≥ K,
      let Q := b^k
      let R := (b-1)^k
      let V := (Finset.Ico 12 (Q*Q)).image a
      10*Q*R < (V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q*Q ∧ y%10 ≠ 0 ∧
        ∃ t, x = 10^t*y).card

/-- Eventually, terms divisible by a high power of ten are rare
in each sample. No upper bound on the maximum term is required. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∀ b : ℕ, 1 < b → ∃ K, ∀ k ≥ K,
      let Q := b^k
      let R := (b-1)^k
      let V := (Finset.Ico 12 (Q*Q)).image a
      (V.filter fun x => 10^(Q/R) ∣ x).card ≤ Q*R

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2.H1 := by
  intro small rare a seed law b hb
  obtain ⟨K,hK⟩ := rare a seed law b hb
  obtain ⟨k,hk,hs⟩ := small a seed law b hb K
  let Q := b^k
  let R := (b-1)^k
  let M := Q/R
  let V := (Finset.Ico 12 (Q*Q)).image a
  let A := V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q*Q ∧ y%10 ≠ 0 ∧ ∃ t, x = 10^t*y
  let Z := V.filter fun x => 10^M ∣ x
  change 10*Q*R < A.card at hs
  have hz : Z.card ≤ Q*R := hK k hk
  refine ⟨k+k,?_⟩
  intro S hS
  rw [pow_add] at hS ⊢
  change ∀ i, a i < Q*Q → a i ∈ S at hS
  change R*R < S.card
  let E := (Finset.range M ×ˢ Finset.Ico 1 10) ×ˢ S
  let T := E.image (fun z => 10^z.1.1 * (z.1.2 + 10*z.2))
  have sub : A ⊆ Z ∪ T := by
    intro x hx
    obtain ⟨hV,y,hy,hq,hn,t,he⟩ := Finset.mem_filter.mp hx
    by_cases ht : M ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hV,he.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 ht) y⟩)
    apply Finset.mem_union_right
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hV
    have h12 := (Finset.mem_Ico.mp hj).1
    cases j with
    | zero => omega
    | succ n =>
      obtain ⟨r,_,_,⟨_,_,hc⟩,least⟩ := law n (by omega)
      obtain ⟨i,_,hi⟩ := parent_hit (r:=r) (hej.trans he) hy hn hc least
      have mem : y/10 ∈ S := by rw [←hi]; exact hS i (by omega)
      refine Finset.mem_image.mpr ⟨((t,y%10),y/10), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge ht),
          Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn,Nat.mod_lt _ (by decide)⟩⟩,mem⟩,?_⟩
      change 10^t * (y%10 + 10*(y/10)) = x
      rw [Nat.mod_add_div,he]
  have cap : T.card ≤ M*9*S.card := by
    refine Finset.card_image_le.trans ?_
    unfold E
    rw [Finset.card_product,Finset.card_product,Finset.card_range,Nat.card_Ico]
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hz cap))
  by_contra! weak
  have bound : M*9*S.card ≤ 9*(Q*R) := by
    calc
      _ ≤ M*9*(R*R) := Nat.mul_le_mul_left _ weak
      _ = 9*((M*R)*R) := by ring
      _ ≤ 9*(Q*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R (Nat.div_mul_le_self Q R))
  rw [Nat.mul_assoc] at hs
  omega

end OMA.R_oeis_a301743_R1_H2_R2_H1_R1
