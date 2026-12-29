import OMAReductions.R_oeis_a342965_R1
import Mathlib

/-!
# Odd cyclic power sums, a dyadic counting reduction

For Sun's conjecture (OEIS A342965), put n = k+2. In the odd branch we
prove an unconditional local result for every modulus 2^(t+3). For each
ordering of 6,...,n-1, a block starting at 2 and ending at 1 gives the
required residue modulo 8. Changing this block only changes four edges.
We lift to a bounded odd root at every precision, giving at least (k-4)!
distinct permutations at each precision.

Now choose t so that 2^(2t+4) exceeds the entire score range. Keep the
root range fixed at odd numbers below 2^(t+2). The set U j consists of
pairs agreeing in t+3+j bits. D j is the signed agreement of the next
bit, weighted by 2^j. Its sum telescopes. H1 asks for small absolute
discrepancy over the first half of the remaining bits. H2 asks only for
a one-sided aggregate estimate over the later bits. These are sufficient
estimates, still open. Together they give a quantitative lower bound for
exact solutions, since at the last level both numbers are below the modulus.

The eight admissible sizes below n = 29 in this branch are proved directly.
-/

namespace OMA.R_oeis_a342965_R1_H2_R2
open Finset


def H1 : Prop :=
  ∀ k : ℕ, 27 ≤ k → (k%4=0 ∨ k%4=3) →
    let t := ((k+2)^(k+3)).log2 / 2 - 1
    let S := fun σ : Equiv.Perm (Fin (k+1)) =>
      (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1)
    let X := Equiv.Perm (Fin (k+1)) × Fin (2^(t+1))
    let A := fun x : X => (2*x.2.val+1)*(2*x.2.val+1)
    let B := fun x : X => S x.1
    let M := fun j : ℕ => 2^(t+3+j)
    let U := fun j => univ.filter (fun x : X => A x ≡ B x [MOD M j])
    let D := fun j => (2:ℤ)^j * ∑ x ∈ U j,
      if A x/M j%2 = B x/M j%2 then (1:ℤ) else -1
    2 * (∑ j ∈ range ((t+1)/2), |D j|) ≤ ((U 0).card : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 27 ≤ k → (k%4=0 ∨ k%4=3) →
    let t := ((k+2)^(k+3)).log2 / 2 - 1
    let S := fun σ : Equiv.Perm (Fin (k+1)) =>
      (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1)
    let X := Equiv.Perm (Fin (k+1)) × Fin (2^(t+1))
    let A := fun x : X => (2*x.2.val+1)*(2*x.2.val+1)
    let B := fun x : X => S x.1
    let M := fun j : ℕ => 2^(t+3+j)
    let U := fun j => univ.filter (fun x : X => A x ≡ B x [MOD M j])
    let D := fun j => (2:ℤ)^j * ∑ x ∈ U j,
      if A x/M j%2 = B x/M j%2 then (1:ℤ) else -1
    0 ≤ ((U 0).card : ℤ) + 3 * ∑ j ∈ Ico ((t+1)/2) (t+1), D j

theorem joinPerm {n q : ℕ} (hn : n = 5 + q) (a : Equiv.Perm (Fin 5))
    (b : Equiv.Perm (Fin q)) :
    ∃ s : Equiv.Perm (Fin n),
      (∀ i : Fin 5, ∀ j : Fin n, j.val = i.val → (s j).val = (a i).val) ∧
      (∀ i : Fin q, ∀ j : Fin n, j.val = 5+i.val → (s j).val = 5+(b i).val) := by
  subst n
  let e : Fin 5 ⊕ Fin q ≃ Fin (5+q) := finSumFinEquiv
  refine ⟨(e.symm.trans (a.sumCongr b)).trans e, ?_, ?_⟩
  · intro i j h
    have hj : j = e (.inl i) := Fin.ext (by simpa [e] using h)
    rw [hj]
    simp [e]
  · intro i j h
    have hj : j = e (.inr i) := Fin.ext (by simpa [e] using h)
    rw [hj]
    simp [e]

theorem blocks (d : ℕ) (hd : d%2=0) :
    ∃ a : Equiv.Perm (Fin 5), (a 0).val = 1 ∧ (a 4).val = 0 ∧
    (((a 0).val+1)^((a 1).val+1) + ((a 1).val+1)^((a 2).val+1) +
      ((a 2).val+1)^((a 3).val+1) + ((a 3).val+1)^((a 4).val+1)) % 8 = d % 8 := by
  have he : d%8=0 ∨ d%8=2 ∨ d%8=4 ∨ d%8=6 := by omega
  rcases he with h|h|h|h <;> rw [h]
  · refine ⟨Equiv.ofBijective ![1,2,4,3,0] (by decide), ?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![1,4,2,3,0] (by decide), ?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![1,4,3,2,0] (by decide), ?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![1,2,3,4,0] (by decide), ?_⟩
    decide
-- The next two private lemmas are reproduced from @tarnhold's parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/reductions/oeis-a342965.R1.lean#L166-L184 (via LTS Wiki)
private lemma pow_succ_mod_two (a b : ℕ) : (a ^ (b + 1)) % 2 = a % 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h0 | h1
    · rw [h0]
    · rw [h1]

private lemma sum_fin_succ_mod_two :
    ∀ n : ℕ, (∑ i : Fin n, (((i : ℕ) + 1) % 2)) % 2 = ((n + 1) / 2) % 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.add_mod]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    omega


theorem parity {k : ℕ} (hk : k%4=0 ∨ k%4=3) (σ : Equiv.Perm (Fin (k+1))) :
    ((∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1))%2 = 1 := by
  have h : (∑ i : Fin (k+1), ((σ i).val+1)%2)%2 = ((k+1+1)/2)%2 := by
    rw [Equiv.sum_comp σ (fun x : Fin (k+1) => (x.val+1)%2)]
    exact sum_fin_succ_mod_two _
  rw [Fin.sum_univ_castSucc,Nat.add_mod] at h
  rw [Nat.add_mod, Nat.add_mod (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)), sum_nat_mod]
  simp only [pow_succ_mod_two, Nat.mod_mod] at h ⊢
  rw [h]
  omega

theorem splice {q : ℕ} (hk : (q+4)%4=0 ∨ (q+4)%4=3) (b : Equiv.Perm (Fin q))
    (S : Equiv.Perm (Fin (q+4+1)) → ℕ)
    (hs : ∀ σ, S σ = (∑ i : Fin (q+4), ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last (q+4)) : ℕ)+1)^((q+4)+2) + ((q+4)+2)^((σ 0 : ℕ)+1)) :
    ∃ σ, S σ % 8 = 1 ∧
      ∀ i : Fin q, ∀ j : Fin (q+4+1), j.val = 5+i.val → (σ j).val = 5+(b i).val := by
  let g (i : ℕ) := if i=0 then 0 else if h : i-1 < q then 5+(b ⟨i-1,h⟩).val else 0
  let c := (∑ i : Fin q, (g i.val + 1)^(g (i.val+1)+1)) +
      (g q + 1)^(q+4+2) + (q+4+2)^2
  have aux (d : ℕ) (hd : d%2=0) :
      ∃ σ, S σ % 8 = (d+c)%8 ∧
        ∀ i : Fin q, ∀ j : Fin (q+4+1), j.val = 5+i.val → (σ j).val = 5+(b i).val := by
    obtain ⟨a,h0,h4,ha⟩ := blocks d hd
    obtain ⟨σ,hL,hR⟩ := joinPerm (n:=q+4+1) (by omega) a b
    refine ⟨σ,?_,hR⟩
    have tail (i : ℕ) (j : Fin (q+4+1)) (hj : j.val=i+4) : (σ j).val = g i := by
      by_cases hi : i=0
      · subst i
        rw [hL 4 j (by simpa using hj), h4]
        simp [g]
      · have ht : i-1 < q := by omega
        simp only [g, if_neg hi, dif_pos ht]
        exact hR ⟨i-1,ht⟩ j (by simp only; omega)
    rw [hs,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    have ht : (∑ i : Fin q, ((σ i.succ.succ.succ.succ.castSucc).val+1)^
        ((σ i.succ.succ.succ.succ.succ).val+1)) =
        ∑ i : Fin q, (g i.val + 1)^(g (i.val+1)+1) := by
      apply sum_congr rfl
      intro i _
      rw [tail i.val _ rfl,tail (i.val+1) _ rfl]
    rw [ht,tail q (Fin.last _) rfl, hL 0 0 rfl]
    rw [hL 0 _ (by rfl),hL 1 _ (by rfl)]
    rw [hL 1 _ (by rfl),hL 2 _ (by rfl)]
    rw [hL 2 _ (by rfl),hL 3 _ (by rfl)]
    rw [hL 3 _ (by rfl),hL 4 _ (by rfl)]
    conv_rhs => rw [Nat.add_mod, ← ha, ← Nat.add_mod]
    unfold c
    rw [h0]
    congr 1
    ring
  obtain ⟨σ,h,_⟩ := aux 0 rfl
  have hc : c%2=1 := by
    rw [zero_add,hs] at h
    have hp := parity hk σ
    omega
  obtain ⟨s,he,hR⟩ := aux (9-c%8) (by omega)
  exact ⟨s,by omega,hR⟩

theorem liftOdd (s : ℕ) (hs : s%8=1) (t : ℕ) :
    ∃ r : Fin (2^(t+1)), (2*r.val+1)*(2*r.val+1) ≡ s [MOD 2^(t+3)] := by
  induction t with
  | zero =>
    refine ⟨⟨0,by decide⟩,?_⟩
    exact hs.symm
  | succ t ih =>
    obtain ⟨⟨r,hr⟩,h⟩ := ih
    change (2*r+1)*(2*r+1) ≡ s [MOD 2^(t+3)] at h
    rw [Nat.modEq_iff_dvd] at h
    obtain ⟨w,hw⟩ := h
    push_cast at hw
    rcases (show ∃ z : ℤ, w = 2*z ∨ w = 2*z+1 from ⟨w/2, by omega⟩) with ⟨z,hz|hz⟩
    · refine ⟨⟨r, by rw [pow_succ]; omega⟩,?_⟩
      rw [Nat.modEq_iff_dvd]
      refine ⟨z,?_⟩
      push_cast
      rw [hw,hz,show t+1+3=t+3+1 by omega,pow_succ _ (t+3)]
      ring
    · refine ⟨⟨r+2^(t+1),by rw [pow_succ _ (t+1)]; omega⟩,?_⟩
      rw [Nat.modEq_iff_dvd]
      refine ⟨z-r-2^t,?_⟩
      push_cast
      rw [hz] at hw
      simp only [pow_succ] at hw ⊢
      linear_combination hw

theorem seeds (k : ℕ) (hk : 4 ≤ k) (hc : k%4=0 ∨ k%4=3)
    (S : Equiv.Perm (Fin (k+1)) → ℕ)
    (hs : ∀ σ, S σ = (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1)) (t : ℕ) :
    (k-4).factorial ≤ (univ.filter (fun p : Equiv.Perm (Fin (k+1)) × Fin (2^(t+1)) =>
       (2*p.2.val+1)*(2*p.2.val+1) ≡ S p.1 [MOD 2^(t+3)])).card := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have good (b : Equiv.Perm (Fin q)) :
      ∃ p : Equiv.Perm (Fin (q+4+1)) × Fin (2^(t+1)),
      (2*p.2.val+1)*(2*p.2.val+1) ≡ S p.1 [MOD 2^(t+3)] ∧
        ∀ i : Fin q, ∀ j : Fin (q+4+1), j.val = 5+i.val → (p.1 j).val = 5+(b i).val := by
    obtain ⟨σ,hσ,hb⟩ := splice hc b S hs
    obtain ⟨r,hr⟩ := liftOdd _ hσ t
    exact ⟨(σ,r),hr,hb⟩
  choose f hf he using good
  have card : (q+4-4).factorial = (univ : Finset (Equiv.Perm (Fin q))).card := by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin,Nat.add_sub_cancel]
  rw [card]
  refine card_le_card_of_injOn f (fun b _ => mem_filter.mpr ⟨mem_univ _, hf b⟩) ?_
  intro b _ b' _ h
  ext i
  have eq := he b i ⟨5+i.val,by omega⟩ rfl
  rw [h, he b' i _ rfl] at eq
  omega

theorem score_bound {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) :
    (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1) ≤ (k+2)^(k+3) := by
  have aux {a b : ℕ} (ha : a ≤ k+2) (hb : b ≤ k+2) : a^b ≤ (k+2)^(k+2) :=
    (Nat.pow_le_pow_left ha b).trans (Nat.pow_le_pow_right (by omega) hb)
  have h : (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) ≤
      ∑ _i : Fin k, (k+2)^(k+2) :=
    sum_le_sum fun _ _ => aux (by omega) (by omega)
  refine (Nat.add_le_add (Nat.add_le_add h (aux (by omega) (by omega)))
    (aux (by omega) (by omega))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul, pow_succ _ (k+2)]
  exact le_of_eq (by ring)

theorem step_iff (a b d : ℕ) :
    a ≡ b [MOD d*2] ↔ (a ≡ b [MOD d] ∧ a/d%2 = b/d%2) := by
  unfold Nat.ModEq
  constructor
  · intro h
    exact ⟨by rw [← Nat.mod_mul_right_mod a d 2,h,Nat.mod_mul_right_mod],
      by rw [← Nat.mod_mul_right_div_self a d 2,h,Nat.mod_mul_right_div_self]⟩
  · rintro ⟨h,h'⟩
    rw [Nat.mod_mul,Nat.mod_mul (x:=b),h,h']

theorem bias_identity {X : Type} [Fintype X] (A B : X → ℕ) (t : ℕ) :
    let M := fun j : ℕ => 2^(t+3+j)
    let U := fun j => univ.filter (fun x => A x ≡ B x [MOD M j])
    let D := fun j => (2:ℤ)^j * ∑ x ∈ U j,
      if A x/M j%2 = B x/M j%2 then (1:ℤ) else -1
    ∀ n : ℕ, (2:ℤ)^n * (U n).card = (U 0).card + ∑ j ∈ range n, D j := by
  intro M U D n
  have diff (j : ℕ) : D j = (2:ℤ)^(j+1)*(U (j+1)).card - 2^j*(U j).card := by
    let E := fun x => A x/M j%2 = B x/M j%2
    have hh : U (j+1) = (U j).filter E := by
      ext x
      have hm : M (j+1) = M j*2 := by simp [M,← add_assoc, pow_succ]
      simp [U,E,hm,step_iff]
    have hs : (∑ x ∈ U j, if E x then (1:ℤ) else -1) =
        2 * ((U (j+1)).card : ℤ) - (U j).card := by
      rw [hh, ← sum_boole E, mul_sum]
      calc
        _ = ∑ x ∈ U j, (2 * (if E x then (1:ℤ) else 0) - 1) := by
          apply sum_congr rfl
          intro x _
          split <;> norm_num
        _ = _ := by rw [sum_sub_distrib]; simp
    change (2:ℤ)^j * (∑ x ∈ U j, if E x then (1:ℤ) else -1) = _
    rw [hs,pow_succ]
    ring
  simp_rw [diff]
  rw [sum_range_sub (fun j => (2:ℤ)^j*(U j).card)]
  simp

theorem budget (N : ℕ → ℕ) (D : ℕ → ℤ) (n m : ℕ) (h : m ≤ n)
    (hid : (2:ℤ)^n * N n = N 0 + ∑ j ∈ range n, D j)
    (lo : 2 * (∑ j ∈ range m, |D j|) ≤ N 0)
    (hi : -(N 0 : ℤ) ≤ 3 * ∑ j ∈ Ico m n, D j) :
    (N 0 : ℤ) ≤ 6 * ((2:ℤ)^n * N n) := by
  rw [hid,← sum_range_add_sum_Ico _ h]
  linarith [neg_le_abs (∑ j ∈ range m, D j),abs_sum_le_sum_abs D (range m)]

set_option maxHeartbeats 12000000 in
theorem first_cases (k : ℕ) (hl : 10 ≤ k) (hu : k < 27) (hc : k%4=0 ∨ k%4=3) :
    ∃ (σ : Equiv.Perm (Fin (k+1))) (r : ℕ),
    (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1) = (2*r+1)*(2*r+1) := by
  rcases (show k=11 ∨ k=12 ∨ k=15 ∨ k=16 ∨ k=19 ∨ k=20 ∨ k=23 ∨ k=24 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨Equiv.ofBijective ![0,1,4,2,7,5,6,3,11,10,8,9] (by decide), 1639273,?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![0,1,2,11,6,9,3,7,8,10,5,12,4] (by decide), 112916,?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![2,14,4,12,3,13,1,15,6,9,7,10,5,11,8,0] (by decide), 67237,?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![1,14,7,10,5,12,8,9,2,16,3,15,6,11,4,13,0] (by decide), 125443,?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![4,17,9,11,1,19,7,13,8,12,6,14,10,5,15,2,18,3,16,0] (by decide), 2811057,?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![4,18,9,12,11,2,19,1,20,6,15,7,14,8,13,3,17,10,5,16,0] (by decide), 7601127,?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![7,17,1,23,3,21,10,14,13,12,5,19,6,18,11,4,20,2,22,8,16,9,15,0] (by decide), 155889905,?_⟩
    decide
  · refine ⟨Equiv.ofBijective ![10,15,13,8,17,1,24,5,20,6,19,11,14,12,9,16,2,23,4,21,7,18,3,22,0] (by decide), 400475023,?_⟩
    decide

theorem terminal {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) :
    let t := ((k+2)^(k+3)).log2 / 2 - 1
    let S := (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1)
    ∀ r : Fin (2^(t+1)), (2*r.val+1)*(2*r.val+1) ≡ S [MOD 2^(t+3+(t+1))] ↔
      S = (2*r.val+1)*(2*r.val+1) := by
  intro t S r
  have hs : S < 2^(t+3+(t+1)) := by
    refine (score_bound σ).trans_lt (Nat.lt_log2_self.trans_le ?_)
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  have hr : 2*r.val+1 < 2^(t+2) := by
    rw [pow_succ _ (t+1)]
    omega
  have hh : (2*r.val+1)*(2*r.val+1) < 2^(t+3+(t+1)) := by
    rw [show t+3+(t+1) = (t+2)+(t+2) by omega,pow_add 2 (t+2) (t+2)]
    exact Nat.mul_lt_mul_of_lt_of_lt hr hr
  exact ⟨fun h => (h.eq_of_lt_of_lt hh hs).symm,fun h => h ▸ Nat.ModEq.refl _⟩

set_option maxHeartbeats 1700000 in
theorem abundance (lo : H1) (hi : H2) (k : ℕ) (hk : 27 ≤ k) (hc : k%4=0 ∨ k%4=3) :
    let t := ((k+2)^(k+3)).log2 / 2 - 1
    let S := fun σ : Equiv.Perm (Fin (k+1)) =>
      (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
      ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1)
    let X := Equiv.Perm (Fin (k+1)) × Fin (2^(t+1))
    let A := fun x : X => (2*x.2.val+1)*(2*x.2.val+1)
    let B := fun x : X => S x.1
    (↑(k-4).factorial : ℤ) ≤ 6 * ((2:ℤ)^(t+1) *
      ((univ.filter (fun x : X => B x = A x)).card : ℤ)) := by
  intro t S X A B
  let M := fun j : ℕ => 2^(t+3+j)
  let U := fun j => univ.filter (fun x : X => A x ≡ B x [MOD M j])
  let D := fun j => (2:ℤ)^j * ∑ x ∈ U j,
    if A x/M j%2 = B x/M j%2 then (1:ℤ) else -1
  have iden : (2:ℤ)^(t+1) * (U (t+1)).card =
      (U 0).card + ∑ j ∈ range (t+1), D j := bias_identity A B t (t+1)
  have start : (k-4).factorial ≤ (U 0).card :=
    seeds k (by omega) hc S (fun _ => rfl) t
  have stop : U (t+1) = univ.filter (fun x : X => B x = A x) := by
    ext x
    simp only [U,mem_filter,mem_univ,true_and]
    exact terminal x.1 x.2
  rw [← stop]
  apply (Int.ofNat_le.mpr start).trans
  exact budget (fun j => (U j).card) D (t+1) ((t+1)/2) (by omega) iden
    (lo k hk hc) (neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact hi k hk hc))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a342965_R1.H2 := by
  intro lo hi k hk hc
  by_cases hu : k < 27
  · exact first_cases k hk hu hc
  have h := abundance lo hi k (by omega) hc
  let t := ((k+2)^(k+3)).log2 / 2 - 1
  let S := fun σ : Equiv.Perm (Fin (k+1)) =>
    (∑ i : Fin k, ((σ i.castSucc : ℕ)+1)^((σ i.succ : ℕ)+1)) +
    ((σ (Fin.last k) : ℕ)+1)^(k+2) + (k+2)^((σ 0 : ℕ)+1)
  let X := Equiv.Perm (Fin (k+1)) × Fin (2^(t+1))
  let A := fun x : X => (2*x.2.val+1)*(2*x.2.val+1)
  let B := fun x : X => S x.1
  let W := univ.filter (fun x : X => B x = A x)
  change (↑(k-4).factorial : ℤ) ≤ 6 * ((2:ℤ)^(t+1) * W.card) at h
  have hn : W.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty] at h
    have hp := Nat.factorial_pos (k-4)
    simp at h
    omega
  obtain ⟨x,hx⟩ := hn
  exact ⟨x.1,x.2.val,(mem_filter.mp hx).2⟩

end OMA.R_oeis_a342965_R1_H2_R2

