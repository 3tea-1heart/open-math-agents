import OMAReductions.R_oeis_a301743_R1_H2_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Finite branching and a comparison of the two shift directions

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex (GPT-6).
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The queue law and suffix target are from @bjquinn, PR 385781.
The single-width counting lemmas are from our own Transfer.lean,
https://github.com/Magicalliuning/math-research-supplements/tree/97f4a14/increments/sum301

Only finite dictionaries are measured. Appending at the right and
prepending at the left have different roles. The former is evaluated
at the original observation time and the latter at a possibly later
time. The argument proves exposure of every decimal word with a
nonzero leading digit, so in particular of the requested suffixes.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R1

open OMA.S_oeis_a301743
open scoped Classical

/-- A single prescribed prepend transports all but at most B.card words
of the corresponding shorter cylinder. -/
theorem transfer {b n k : ℕ} (hb : 1 < b) (hk : k < n)
    {S B : Finset ℕ}
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n*d)/b ∈ S)
    (p d : ℕ) (hd : d < b) :
    (S.filter (fun x => x / b^(n-k) = p)).card ≤ B.card +
      b * (S.filter (fun x => x / b^(n-(k+1)) = p + b^k*d)).card := by
  let C := S.filter (fun x => x / b^(n-(k+1)) = p + b^k*d)
  let T := (Finset.range b ×ˢ C).image (fun z => z.1 + b*z.2 - b^n*d)
  have sub : S.filter (fun x => x / b^(n-k) = p) ⊆ B ∪ T := by
    intro x hx
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
    by_cases hex : x ∈ B
    · exact Finset.mem_union_left _ hex
    have hx' : (x + b^n*d)/b ∈ C := by
      refine Finset.mem_filter.mpr ⟨move x hx hex d hd,?_⟩
      have hn : b * b^(n-(k+1)) = b^(n-k) := by
        rw [← pow_succ',show n-(k+1)+1=n-k by omega]
      have he : b^n*d = b^(n-k)*(b^k*d) := by
        rw [← Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hk.le]
      rw [Nat.div_div_eq_div_mul,hn,he,Nat.add_mul_div_left _ _ (by positivity),hp]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((x+b^n*d)%b,(x+b^n*d)/b), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),hx'⟩,
        (show (x+b^n*d)%b + b*((x+b^n*d)/b) - b^n*d = x by
          rw [Nat.mod_add_div, Nat.add_sub_cancel])⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_range]

/-- Quantitative lower bound for every cylinder, with error measured
only at this same width. No prior closure under shorter prefixes is needed. -/
theorem cylinder_bound {b n : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b^n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n*d)/b ∈ S)
    {k p : ℕ} (hk : k ≤ n) (hp : p < b^k) :
    (b-1)*S.card + B.card ≤
      b^k * ((b-1)*(S.filter (fun x => x / b^(n-k) = p)).card + B.card) := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero] at hp
    have eq : S.filter (fun x => x / b^(n-0) = p) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      rw [Nat.sub_zero, Nat.div_eq_of_lt (width x hx)]
      omega
    rw [eq,pow_zero,one_mul]
  | succ k ih =>
    have d : p / b^k < b := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [← pow_succ'];exact hp)
    have step := transfer hb hk (S:=S) (B:=B) move (p%b^k) _ d
    rw [Nat.mod_add_div] at step
    refine (ih (by omega) (Nat.mod_lt p (by positivity))).trans ?_
    rw [pow_succ,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h : (b-1)*B.card + B.card = b*B.card := by
      rw [←Nat.succ_mul,show (b-1).succ=b by omega]
    have z := Nat.mul_le_mul_left (b-1) step
    rw [Nat.mul_add,Nat.mul_left_comm (b-1) b] at z
    rw [Nat.mul_add b]
    omega

theorem covers {b n k : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b^n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b^n*d)/b ∈ S)
    (hk : k ≤ n) (small : b^k*B.card < (b-1)*S.card + B.card)
    {p : ℕ} (hp : p < b^k) : ∃ x ∈ S, x / b^(n-k) = p := by
  have h := cylinder_bound hb S B width move hk hp
  by_contra no
  have he : S.filter (fun x => x / b^(n-k) = p) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨hx,hq⟩ => no ⟨x,hx,hq⟩
  rw [he, Finset.card_empty, Nat.mul_zero, Nat.zero_add] at h
  exact small.not_ge h

/-- For some arbitrarily wide finite samples, almost every observed
prefix admits all ten one-digit right extensions in the same sample. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
    ∀ L K : ℕ, ∃ n ≥ K, ∃ N, L * ((R n N).card + 1) < (A n N).card

/-- Uniform comparison. Given a sample, at some later cutoff at the
same width, the number failing a reverse de Bruijn transition is
bounded by a constant times one plus the initial right deficit. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
    let B := fun n N => (A n N).filter (fun x => ∃ d < 10, (x + 10^n*d)/10 ∉ A n N)
    ∃ c : ℕ, ∀ n N : ℕ, ∃ M ≥ N, (B n M).card ≤ c * ((R n N).card + 1)

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2.H2 := by
  intro rich compare a seed law i d z e u he _ hn
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  change D (a i) = d :: (z ++ e :: u) at he
  let P := fun (N x : ℕ) => ∃ j, 12 ≤ j ∧ j < N ∧ D x <+: D (a j)
  let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
  let R := fun n N => (A n N).filter (fun x => ∃ v < 10, ¬ P N (10*x+v))
  let B := fun n N => (A n N).filter (fun x => ∃ v < 10, (x + 10^n*v)/10 ∉ A n N)
  have digit (v : ℕ) (hv : v ∈ e :: u) : v < 10 := by
    have hv' : v ∈ D (a i) := by rw [he]; exact List.mem_cons_of_mem _ (List.mem_append_right z hv)
    exact Nat.digits_lt_base (by decide : 1 < 10)
      (by simpa [D] using hv' : v ∈ Nat.digits 10 (a i))
  let p := Nat.ofDigits 10 (e::u).reverse
  have hp : D p = e::u := by
    dsimp [D,p]
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv => digit v (List.mem_reverse.mp hv)) ?_,List.reverse_reverse]
    intro h
    rw [List.getLast_eq_head_reverse h]
    simpa using hn
  have pp : 0 < p := by
    by_contra! h
    have h0 : p = 0 := by omega
    simp [D,h0] at hp
  let k := (Nat.digits 10 p).length
  have hpk : p < 10^k := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  obtain ⟨c,hc⟩ := compare a seed law
  obtain ⟨n,hnk,N,hN⟩ := rich a seed law (10^k*c) k
  obtain ⟨M,hM,hB⟩ := hc n N
  change (B n M).card ≤ c * ((R n N).card + 1) at hB
  change 10^k*c*((R n N).card + 1) < (A n N).card at hN
  have grow : (A n N).card ≤ (A n M).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hh,j,hj,hj',hf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hh,j,hj,lt_of_lt_of_le hj' hM,hf⟩
  have small : 10^k*(B n M).card < (10-1)*(A n M).card + (B n M).card := by
    rw [Nat.mul_assoc] at hN
    have h := (Nat.mul_le_mul_left (10^k) hB).trans_lt (hN.trans_le grow)
    omega
  have move : ∀ x ∈ A n M, x ∉ B n M → ∀ v < 10, (x+10^n*v)/10 ∈ A n M := by
    intro x hx hgood v hv
    by_contra h
    exact hgood (Finset.mem_filter.mpr ⟨hx,v,hv,h⟩)
  obtain ⟨x,hx,hq⟩ := covers (by decide : 1 < 10) (A n M) (B n M)
    (fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1) move hnk small hpk
  obtain ⟨j,hj,_,hpre⟩ := (Finset.mem_filter.mp hx).2
  have hl : (Nat.digits 10 (x % 10^(n-k))).length ≤ n-k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have ht := Nat.digits_append_zeroes_append_digits (b:=10)
    (k:=n-k-(Nat.digits 10 (x % 10^(n-k))).length) (n:=x%10^(n-k)) (by decide) pp
  rw [Nat.add_sub_of_le hl, ←hq, Nat.mod_add_div,hq] at ht
  refine ⟨j,hj, List.IsPrefix.trans ?_ hpre⟩
  rw [←hp]
  dsimp only [D]
  rw [←ht,List.reverse_append]
  exact ⟨_,rfl⟩

end OMA.R_oeis_a301743_R1_H2_R2_H2_R1
