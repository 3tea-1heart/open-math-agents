import OMAReductions.R_oeis_a364201_R1

/-!
For Scott R. Shannon's A364201. Statement by Sudharsan Rajendiran, parent
reduction by @RoaringRagnar, availability by @sonyafarmer54-art. The old
word crossing perspective is due to @billylubanski (desk 2418811–2418837,
2523424). See also @wzwzwz9394 (2388008) on why a step bound is insufficient
and @HyperRamzey (1157992) on the scope of the recurrence. Credit: @bjquinn.

Group words by all but their b low bits, q = 2^b. At stage k ≥ q with sum
s ≥ q, count each larger ending v of the same prefix visible in the old tape
once, labelled by (s mod q, v). No occurrence through the new join is needed.
The first estimate concerns total branching only. The second bounds excess
collisions of the raw labels on the initial sample, with no prescribed offset.
For T observations on D labels the centered sum of squares multiplied by D
is D times the collision count minus T². The sample size q⁴ puts D times the
sample size at most q⁶, whereas a missing short offset costs order q⁷.
Both estimates are open. The argument actually forces arbitrarily late old
copies for every positive offset, regardless of previous use.
-/

namespace OMA.R_oeis_a364201_R1_H2_R1

open Finset OMA.S_oeis_a364201

theorem support_loss (P : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℕ)
    (Z : Finset (ℕ × ℕ)) (sub : Z ⊆ P) (missing : ∀ p ∈ Z, c p = 0) :
    (∑ p ∈ P, c p)^2 + Z.card * (∑ p ∈ P, c p ^ 2) ≤
      P.card * (∑ p ∈ P, c p ^ 2) := by
  have trim (f : ℕ × ℕ → ℕ) (hf : ∀ p ∈ Z, f p = 0) :
      (∑ p ∈ P \ Z, f p) = ∑ p ∈ P, f p := by
    apply sum_subset sdiff_subset
    intro p hp h
    exact hf p (by by_contra hz; exact h (mem_sdiff.mpr ⟨hp,hz⟩))
  have h := sum_mul_sq_le_sq_mul_sq (P \ Z) (fun _ => (1 : ℕ)) c
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at h
  rw [trim c missing, trim (fun p => c p ^ 2) (by
    intro p hp
    simp [missing p hp])] at h
  exact (Nat.add_le_add_right h _).trans_eq (by
    rw [← Nat.add_mul, card_sdiff_add_card_eq_card sub])

theorem has_diagonal {q m K : ℕ} (hm : 0 < m) (hmq : 2*m < q)
    (hk : 2*K < q) (c : ℕ × ℕ → ℕ)
    (P : Finset (ℕ × ℕ)) (hp : P = ((range q) ×ˢ (range q)).filter
      (fun p => p.1 < p.2))
    (mass : q^4 ≤ ∑ p ∈ P, c p)
    (energy : P.card * (∑ p ∈ P, c p ^ 2) ≤ (∑ p ∈ P, c p)^2 + K*q^6) :
    ∃ u < q - m, 0 < c (u, u+m) := by
  have qpos : 0 < q := by omega
  let Z := (range (q-m)).image (fun u => (u, u+m))
  have sub : Z ⊆ P := by
    rw [hp]
    intro p h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    simp only [mem_range] at hu
    simp only [mem_filter, mem_product, mem_range]
    omega
  have hz : Z.card = q-m := by
    unfold Z
    rw [card_image_of_injective _ (by
      intro a b h
      exact congrArg Prod.fst h), card_range]
  have size : P.card ≤ q^2 := by
    rw [hp]
    exact (card_filter_le _ _).trans_eq (by simp [sq])
  by_contra! h
  have loss := support_loss P c Z sub (by
    intro p hmem
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hmem
    exact Nat.eq_zero_of_le_zero (h u (mem_range.mp hu)))
  rw [hz] at loss
  let E := ∑ p ∈ P, c p ^ 2
  have up : (q-m)*E ≤ K*q^6 := Nat.le_of_add_le_add_left (loss.trans energy)
  have low : q^6 ≤ E := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
    calc
      q^2*q^6 = (q^4)^2 := by ring
      _ ≤ (∑ p ∈ P, c p)^2 := Nat.pow_le_pow_left mass 2
      _ ≤ P.card * E := (Nat.le_add_right _ _).trans loss
      _ ≤ q^2 * E := Nat.mul_le_mul_right _ size
  have bad := (Nat.mul_le_mul_left (q-m) low).trans up
  exact (not_le_of_gt (show K < q-m by omega))
    (Nat.le_of_mul_le_mul_right bad (by positivity))

theorem stop_sample {α : Type} (P : Finset α) (F : ℕ → α → Prop)
    [∀ k p, Decidable (F k p)] (M : ℕ)
    (large : ∃ n, M ≤ ∑ p ∈ P, ∑ k ∈ range n, if F k p then 1 else (0:ℕ)) :
    ∃ n, M ≤ (∑ p ∈ P, ∑ k ∈ range n, if F k p then 1 else (0:ℕ)) ∧
      (∑ p ∈ P, ∑ k ∈ range n, if F k p then 1 else (0:ℕ)) ≤ M + P.card := by
  classical
  refine ⟨Nat.find large, Nat.find_spec large, ?_⟩
  generalize he : Nat.find large = t
  cases t with
  | zero => simp
  | succ t =>
    have h := Nat.find_min large (show t < Nat.find large by omega)
    simp only [sum_range_succ, sum_add_distrib]
    apply Nat.add_le_add (Nat.le_of_not_ge h)
    simpa using sum_le_card_nsmul P
      (fun p => if F t p then 1 else (0:ℕ)) 1 (by intro p _; split <;> simp)

open scoped Classical

/-- Total branching. There are arbitrarily large widths at which the old
tape supplies q⁴ larger continuations, counting a word just once per stage. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ b : ℕ, B ≤ b ∧ ∃ n : ℕ,
    let q := 2^b
    let P := ((range q) ×ˢ (range q)).filter (fun p => p.1 < p.2)
    q^4 ≤ ∑ p ∈ P, ∑ k ∈ range n,
      let s := (terms k).sum
      if q ≤ k ∧ q ≤ s ∧ s % q = p.1 ∧
        List.IsInfix (bin (q*(s/q)+p.2)) ((terms k).flatMap bin)
      then 1 else (0:ℕ)

/-- Dispersion. While the sample size is at most q⁴ plus the label count,
bound the excess of repeated ordered suffix pairs over the uniform baseline. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ b n : ℕ,
    let q := 2^b
    let P := ((range q) ×ˢ (range q)).filter (fun p => p.1 < p.2)
    let c := fun p : ℕ × ℕ => ∑ k ∈ range n,
      let s := (terms k).sum
      if q ≤ k ∧ q ≤ s ∧ s % q = p.1 ∧
        List.IsInfix (bin (q*(s/q)+p.2)) ((terms k).flatMap bin)
      then 1 else (0:ℕ)
    let T := ∑ p ∈ P, c p
    T ≤ q^4 + P.card → P.card * (∑ p ∈ P, c p ^ 2) ≤ T^2 + K*q^6

theorem main : H1 → H2 → OMA.R_oeis_a364201_R1.H2 := by
  rintro h₁ ⟨K,h₂⟩ m hm _
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨b,hb,large⟩ := h₁ (L+2*m+2*K)
  let q := 2^b
  have hq : L+2*m+2*K < q := lt_of_le_of_lt hb Nat.lt_two_pow_self
  let P := ((range q) ×ˢ (range q)).filter (fun p => p.1 < p.2)
  let F := fun (k : ℕ) (p : ℕ × ℕ) =>
    let s := (terms k).sum
    q ≤ k ∧ q ≤ s ∧ s % q = p.1 ∧
      List.IsInfix (bin (q*(s/q)+p.2)) ((terms k).flatMap bin)
  obtain ⟨n,low,high⟩ := stop_sample P F (q^4) large
  let c := fun p => ∑ k ∈ range n, if F k p then 1 else (0:ℕ)
  have bound : P.card * (∑ p ∈ P, c p ^ 2) ≤ (∑ p ∈ P, c p)^2 + K*q^6 :=
    h₂ b n high
  obtain ⟨u,_,hu⟩ := has_diagonal (q:=q) (K:=K) hm (by omega) (by omega) c P rfl low bound
  have ex : ∃ k ∈ range n, F k (u,u+m) := by
    by_contra! hf
    have hz : c (u,u+m) = 0 := sum_eq_zero (by
      intro k hk
      exact if_neg (hf k hk))
    omega
  obtain ⟨k,_,hk,_,hs,hv⟩ := ex
  change (terms k).sum % q = u at hs
  have he : q*((terms k).sum/q)+(u+m) = (terms k).sum + m := by
    rw [← Nat.add_assoc, ← hs, Nat.div_add_mod]
  change List.IsInfix (bin (q*((terms k).sum/q)+(u+m))) ((terms k).flatMap bin) at hv
  rw [he] at hv
  obtain ⟨a,z,hz⟩ := hv
  refine ⟨k, ?_, by omega⟩
  change List.IsInfix _ _
  rw [List.flatMap_append, ← hz]
  exact ⟨a,z ++ [m].flatMap bin, by simp [List.append_assoc]⟩

end OMA.R_oeis_a364201_R1_H2_R1
