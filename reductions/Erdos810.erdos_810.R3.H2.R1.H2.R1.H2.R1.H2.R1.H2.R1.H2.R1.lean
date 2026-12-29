import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.BigOperators

-- Credit: @surjray
/-
# Erdős 810 via a decomposition of repeated pairs

For each ordered pair of edges of one list member record the two cross
positions. Decompose this multiset into individual pairs of cells and
products of two sets in specified columns. The identity in H2 can be
checked on indicators of individual ordered pairs.

The theorem capacity proves H1. The proof of main tests the decomposition
on a product, averages over the family, then uses the parent interpolation
theorem. The existence of dense witnesses in H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph

/-- Lower bound for two partial pairings under a norm constraint. -/
def H1 : Prop :=
  ∀ (n k c L D : ℕ) (X : Fin n → Fin n → ℤ)
    (U : Fin c → Finset (Fin n))
    (A : Finset (Fin k × Fin n × Fin n))
    (f : Fin k × Fin n × Fin n → Fin k × Fin n × Fin n)
    (B : Finset (Fin c × Fin n)) (g : Fin c × Fin n → Fin c × Fin n),
    Set.InjOn f (↑A) → Set.InjOn g (↑B) → (∑ a, (U a).card) ≤ L →
    (∀ v : Fin n → ℤ,
      (∑ j, (∑ i, v i * X i j) ^ 2) ≤ (D : ℤ) * ∑ i, (v i) ^ 2) →
    0 ≤ (∑ a ∈ A, X a.2.1 a.2.2 * X (f a).2.1 (f a).2.2) +
      (∑ a ∈ B, (∑ i ∈ U a.1, X i a.2) * ∑ j ∈ U (g a).1, X j (g a).2) +
      (k : ℤ) * (∑ i, ∑ j, (X i j) ^ 2) + (L : ℤ) * D

/-- One list works before any subset or matrix is given. The two maps
encode partial injections between finite sets. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ N b m : ℕ, k ≤ b → k ≤ m → 2 * (b * m) ≤ N → N ≤ 4 * (b * m) →
    let n := b * m
    ∃ (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N)))
      (l r : Fin n → Fin N) (x y : Sym2 (Fin N) → Fin n),
      Function.Injective l ∧ Function.Injective r ∧ (∀ i j, l i ≠ r j) ∧
      (∀ e ∈ T, e = s(l (x e), r (y e))) ∧
      (↑T : Set (Sym2 (Fin N))) ⊆ G.edgeSet ∧ N ^ 2 ≤ K * T.card ∧
      ∃ (d c : ℕ) (P : Fin (n * d) → Finset (Sym2 (Fin N)))
        (U : Fin c → Finset (Fin n))
        (A : Finset (Fin (d * m) × Fin n × Fin n))
        (f : Fin (d * m) × Fin n × Fin n → Fin (d * m) × Fin n × Fin n)
        (B : Finset (Fin c × Fin n)) (g : Fin c × Fin n → Fin c × Fin n),
        0 < d ∧
        (∀ t, P t ⊆ T ∧
          (∀ i j w, s(i,j) ∈ P t → s(i,w) ∈ P t → j = w) ∧
          (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ P t → s(u,v) ∉ P t)) ∧
        (∀ e ∈ T, (∑ t, if e ∈ P t then 1 else 0 : ℕ) = d) ∧
        Set.InjOn f (↑A) ∧ Set.InjOn g (↑B) ∧ (∑ a, (U a).card) ≤ d * b * n ∧
        ∀ Z : Fin n → Fin n → Fin n → Fin n → ℤ,
          (∑ t, ∑ e ∈ P t, ∑ w ∈ P t, Z (x e) (y w) (x w) (y e)) =
          (∑ a ∈ A, Z a.2.1 a.2.2 (f a).2.1 (f a).2.2) +
          (∑ a ∈ B, ∑ i ∈ U a.1, ∑ j ∈ U (g a).1, Z i a.2 j (g a).2)

theorem one_pairing {α : Type} [Fintype α] (S : Finset α) (f : α → α)
    (hf : Set.InjOn f (↑S)) (z : α → ℤ) :
    -(∑ i, z i ^ 2) ≤ ∑ i ∈ S, z i * z (f i) := by
  classical
  have small (A : Finset α) : (∑ i ∈ A, z i ^ 2) ≤ ∑ i, z i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have right := small (S.image f)
  rw [sum_image hf] at right
  have both : 0 ≤ ∑ i ∈ S, (z i ^ 2 + z (f i) ^ 2 + 2 * (z i * z (f i))) := by
    refine sum_nonneg fun i _ => ?_
    linarith only [sq_nonneg (z i + z (f i))]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at both
  linarith only [both, right, small S]

theorem capacity : H1 := by
  intro n k c L D X U A f B g hf hg total cert
  let z := fun a : Fin k × Fin n × Fin n => X a.2.1 a.2.2
  let w := fun a : Fin c × Fin n => ∑ i ∈ U a.1, X i a.2
  have hA := one_pairing A f hf z
  have hB := one_pairing B g hg w
  have za : (∑ a, z a ^ 2) = (k : ℤ) * ∑ i, ∑ j, (X i j) ^ 2 := by
    simp [Fintype.sum_prod_type, z]
  have wb : (∑ a, w a ^ 2) ≤ (L : ℤ) * D := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ a, (D : ℤ) * (U a).card := by
        refine sum_le_sum fun a _ => ?_
        have cv := cert (fun i => if i ∈ U a then 1 else 0)
        simpa [w, ite_mul, ← sum_filter, ite_pow] using cv
      _ ≤ _ := by
        rw [← mul_sum, ← Nat.cast_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast total) (by positivity)
  rw [za] at hA
  change 0 ≤ (∑ a ∈ A, z a * z (f a)) + (∑ a ∈ B, w a * w (g a)) + _ + _
  linarith only [hA, hB, wb]

theorem hits_sum {α : Type} [DecidableEq α] {M d : ℕ} (P : Fin M → Finset α)
    (E : Finset α) (h : ∀ e ∈ E, (∑ t, if e ∈ P t then 1 else 0 : ℕ) = d) :
    (∑ t, ((P t ∩ E).card : ℤ)) = (d : ℤ) * E.card := by
  have per (t : Fin M) :
      (P t ∩ E).card = ∑ e ∈ E, if e ∈ P t then 1 else 0 := by
    rw [← sum_filter, inter_comm]
    simp [filter_mem_eq_inter]
  have nat : (∑ t, (P t ∩ E).card) = d * E.card := by
    simp_rw [per]
    rw [sum_comm, sum_congr rfl h]
    simp [mul_comm]
  exact_mod_cast nat

theorem pick {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h q : Fin (n * d) → ℤ) (a s L : ℤ)
    (hh : ∑ i, h i = (d : ℤ) * s)
    (hq : 0 ≤ (∑ i, q i) + (d : ℤ) * L) :
    ∃ i, a * s ≤ (n : ℤ) * a * h i + (n : ℤ) * q i + L := by
  by_contra! none
  have ne : (univ : Finset (Fin (n * d))).Nonempty :=
    ⟨⟨0, Nat.mul_pos hn hd⟩, mem_univ _⟩
  have bad := sum_lt_sum_of_nonempty ne (fun i _ => none i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hh] at bad
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at bad
  linarith only [bad, mul_nonneg (Nat.cast_nonneg (α := ℤ) n) hq]

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro bound ⟨K, k, hK, hk, boards⟩
  refine ⟨K, k, hK, hk, ?_⟩
  intro N b m hb hm lo up
  obtain ⟨G, T, l, r, x, y, hl, hr, dis, coord, sub, density, d, c, P, U,
    A, f, B, g, hd, safe, freq, hf, hg, total, counts⟩ := boards N b m hb hm lo up
  refine ⟨G, T, l, r, x, y, hl, hr, dis, coord, sub, density, ?_⟩
  have hn := Nat.mul_pos (hk.trans_le hb) (hk.trans_le hm)
  apply (OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.on_template
    OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.interpolate hn G T l r x y coord).mp
  intro E hE a D X cert
  let n := b * m
  let q := fun t => ∑ e ∈ P t, ∑ w ∈ P t, X (x e) (y w) * X (x w) (y e)
  let F := ∑ i, ∑ j, (X i j) ^ 2
  have score := bound n (d * m) c (d * b * n) D X U A f B g hf hg total cert
  have identity := counts (fun i j k l => X i j * X k l)
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at identity
  have hq : 0 ≤ (∑ t, q t) + (d : ℤ) * ((m : ℤ) * F + b * (n : ℤ) * D) := by
    unfold q F
    rw [identity]
    simp only [Nat.cast_mul] at score
    linarith only [score]
  have hh := hits_sum P E (d := d) (fun e he => freq e (hE he))
  obtain ⟨i, hi⟩ := pick hn hd _ q (a : ℤ) _ _ hh hq
  exact ⟨P i, (safe i).1, (safe i).2.1, (safe i).2.2, by simpa only [add_assoc] using hi⟩

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
