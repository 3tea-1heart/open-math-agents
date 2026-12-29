import OMAReductions.R_oeis_a117149_R1_H2_R1
import Mathlib

/-!
# A parity test for the orbit of 4
Credit: @Zihanbubu.
Sources: https://oeis.org/A117149 and https://oeis.org/A094077.
The state and the trajectory are those of @max-otc.
Instead of assuming the Beatty formula suggested by the bisections,
count disjoint images of the two increasing subsequences.
At an even argument at least ten, the growth factor is at least
8/5 instead of 3/2. Eighth powers detect that extra gain.
-/

namespace OMA.R_oeis_a117149_R1_H2_R1_H2_R1
open OMA.S_oeis_a117149 Finset

def H1 : Prop :=
  ∀ k : ℕ, 4*k + 2 ≤ 3 * A094077 (2*k+1) ∧
    3*(k+1) ≤ A094077 (2*k+2)

def H2 : Prop :=
  let w := fun x : ℕ => if x % 2 = 0 then (if 10 ≤ x then 17 else 16 : ℕ) else 0
  ∀ B : ℕ, ∃ n : ℕ, 8*n + B ≤ ∑ j ∈ range n, w (traj j)

private lemma missing (s : Finset ℕ) :
    let m := sInf {x : ℕ | 0 < x ∧ x ∉ s}
    0 < m ∧ m ∉ s ∧ ∀ x, 0 < x → x < m → x ∈ s := by
  let V := {x : ℕ | 0 < x ∧ x ∉ s}
  have hn : V.Nonempty := by
    refine ⟨s.sup id + 1, Nat.succ_pos _, fun hm => ?_⟩
    have hu : s.sup id + 1 ≤ s.sup id := le_sup (f := id) hm
    omega
  have hm := Nat.sInf_mem hn
  exact ⟨hm.1, hm.2, fun x hx h => by
    by_contra hnot
    exact (not_le_of_gt h) (Nat.sInf_le (s := V) ⟨hx,hnot⟩)⟩

theorem greedy_bounds : H1 := by
  let g := fun k : ℕ => (st (2*k)).1
  let v := fun k : ℕ => g k + (2*k+2)
  let S := fun k : ℕ => (st (2*k)).2
  let T := fun k : ℕ => insert (v k) (S k)
  have hev (k : ℕ) : st (2*k+1) = (v k, T k) := by
    rw [st]
    simp only [show (2*k+2)%2 = 0 by omega, if_true]
    rfl
  have hsucc (k : ℕ) :
      g (k+1) = sInf {x : ℕ | 0 < x ∧ x ∉ T k} ∧
      S (k+1) = insert (g (k+1)) (T k) := by
    unfold g S
    rw [show 2*(k+1) = 2*k+1+1 by omega, st, hev]
    simp
  have hspec (k : ℕ) : 0 < g k ∧ ∀ x, 0 < x → x ≤ g k → x ∈ S k := by
    cases k with
    | zero =>
      change 0 < (1:ℕ) ∧ ∀ x, 0 < x → x ≤ 1 → x ∈ ({1} : Finset ℕ)
      refine ⟨by decide, ?_⟩
      intro x hx hu
      rw [mem_singleton]
      omega
    | succ k =>
      rw [(hsucc k).2, (hsucc k).1]
      obtain ⟨hp,_,hl⟩ := missing (T k)
      exact ⟨hp, fun x hx h => mem_insert.mpr
        (h.eq_or_lt.imp_right (hl x hx))⟩
  have hnew (k : ℕ) : g (k+1) ∉ T k := by
    rw [(hsucc k).1]
    exact (missing (T k)).2.1
  have hg : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro k
    by_contra! h
    exact hnew k (mem_insert_of_mem ((hspec k).2 _ (hspec (k+1)).1 h))
  have hv : StrictMono v := by
    intro i j h
    have := hg h
    unfold v
    omega
  have hs : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k x hx
    rw [(hsucc k).2]
    exact mem_insert_of_mem (mem_insert_of_mem hx)
  have sep (i j : ℕ) : g i ≠ v j := by
    by_cases h : i ≤ j
    · have := hg.monotone h
      unfold v
      omega
    obtain _ | i := i
    · omega
    intro eq
    apply hnew i
    rw [eq]
    rcases (show j ≤ i by omega).eq_or_lt with rfl|hlt
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply hs (show j+1 ≤ i by omega)
      rw [(hsucc j).2]
      exact mem_insert_of_mem (mem_insert_self _ _)
  have hcard (k : ℕ) : (S k).card ≤ 2*k+1 := by
    induction k with
    | zero => change ({1}:Finset ℕ).card ≤ 1; simp
    | succ k ih =>
      rw [(hsucc k).2]
      have h := card_insert_le (g (k+1)) (T k)
      have ht : (T k).card ≤ (S k).card + 1 := card_insert_le _ _
      omega
  have hup (k : ℕ) : g k ≤ 2*k+1 := by
    have h := card_le_card (show Icc 1 (g k) ⊆ S k from
      fun x hx => (hspec k).2 _ (mem_Icc.mp hx).1 (mem_Icc.mp hx).2)
    simpa using h.trans (hcard k)
  intro k
  change 4*k+2 ≤ 3*g k ∧ 3*(k+1) ≤ (st (2*k+1)).1
  rw [hev]
  let m := (g k+1)/4
  have dis : Disjoint ((range (k+1)).image g) ((range m).image v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,hb⟩ := mem_image.mp hy
    exact sep a b hb.symm
  have sub : (range (k+1)).image g ∪ (range m).image v ⊆ Icc 1 (g k) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨(hspec i).1, hg.monotone (Nat.le_of_lt_succ (mem_range.mp hi))⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have h := mem_range.mp hj
      have := hup j
      unfold m at h
      unfold v
      rw [mem_Icc]
      omega
  have h := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injective _ hg.injective,
    card_image_of_injective _ hv.injective, card_range, card_range, Nat.card_Icc] at h
  change 4*k+2 ≤ 3*g k ∧ 3*(k+1) ≤ v k
  unfold m at h
  unfold v
  omega

private lemma bounded (p : ℕ) (hp : 0 < p) (h : traj p = 4) :
    ∃ M : ℕ, ∀ i, traj i ≤ M := by
  have shift (n : ℕ) : traj (n+p) = traj n := by
    induction n with
    | zero => simpa [traj] using h
    | succ n ih =>
      rw [show n+1+p = n+p+1 by omega, traj, ih, traj]
  refine ⟨(range p).sup traj, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < p
    · exact le_sup (f := traj) (mem_range.mpr hi)
    · have ht := shift (i-p)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at ht
      rw [ht]
      exact ih (i-p) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a117149_R1_H2_R1.H2 := by
  intro h₁ h₂ p hp h
  obtain ⟨M,hM⟩ := bounded p (by omega) h
  let w := fun x : ℕ => if x % 2 = 0 then (if 10 ≤ x then 17 else 16 : ℕ) else 0
  have grow (i : ℕ) :
      (traj i : ℝ)^8 * (3/2)^(w (traj i)) ≤ (traj (i+1) : ℝ)^8*(3/2)^8 := by
    rw [traj]
    unfold w
    split
    next he =>
      have ht : 3*traj i ≤ 2*A094077 (traj i) := by
        by_cases hz : traj i = 0
        · omega
        obtain ⟨k,hk⟩ : ∃ k, traj i = 2*k+2 := ⟨traj i/2-1,by omega⟩
        rw [hk]
        have := (h₁ k).2
        omega
      have hu : 3*(traj i:ℝ) ≤ 2*(A094077 (traj i):ℝ) := by exact_mod_cast ht
      split
      next hbig =>
        have ht' : 8*traj i ≤ 5*A094077 (traj i) := by
          obtain ⟨k,hk⟩ : ∃ k, traj i = 2*k+2 := ⟨traj i/2-1,by omega⟩
          have ha : A094077 (2*k+2) = A094077 (2*k+1) + (2*k+2) := by
            change (st (2*k+1)).1 = (st (2*k)).1 + (2*k+2)
            rw [st]
            simp [show (2*k+2)%2 = 0 by omega]
          rw [hk, ha]
          have := (h₁ k).1
          omega
        have hu' : 8*(traj i:ℝ) ≤ 5*(A094077 (traj i):ℝ) := by exact_mod_cast ht'
        have z := pow_le_pow_left₀ (by positivity) hu' 8
        rw [mul_pow, mul_pow] at z
        norm_num at z ⊢
        linarith [show (0:ℝ) ≤ (traj i:ℝ)^8 by positivity]
      next =>
        have z := pow_le_pow_left₀ (by positivity) hu 8
        rw [mul_pow, mul_pow] at z
        norm_num at z ⊢
        linarith
    next he =>
      have ht : 2*traj i ≤ 3*A094077 (traj i) := by
        obtain ⟨k,hk⟩ : ∃ k, traj i = 2*k+1 := ⟨traj i/2,by omega⟩
        rw [hk]
        have := (h₁ k).1
        omega
      have hu : 2*(traj i:ℝ) ≤ 3*(A094077 (traj i):ℝ) := by exact_mod_cast ht
      have z := pow_le_pow_left₀ (by positivity) hu 8
      rw [mul_pow, mul_pow] at z
      norm_num at z ⊢
      linarith
  have total (n : ℕ) :
      4^8 * (3/2:ℝ)^(∑ j ∈ range n, w (traj j)) ≤ (traj n : ℝ)^8*(3/2:ℝ)^(8*n) := by
    induction n with
    | zero => simp [traj]
    | succ n ih =>
      rw [sum_range_succ, Nat.mul_succ, pow_add, pow_add]
      have h₃ := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (3/2:ℝ)^(w (traj n)))
      have h₄ := mul_le_mul_of_nonneg_right (grow n) (by positivity : 0 ≤ (3/2:ℝ)^(8*n))
      linarith
  obtain ⟨n,hn⟩ := h₂ (M^8)
  have hpow : (3/2:ℝ)^(8*n+M^8) ≤ (3/2:ℝ)^(∑ j ∈ range n, w (traj j)) :=
    pow_le_pow_right₀ (by norm_num) hn
  rw [pow_add] at hpow
  have small : 4^8*(3/2:ℝ)^(M^8) ≤ (traj n:ℝ)^8 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(3/2)^(8*n))
    linarith [total n]
  have big (m : ℕ) : (m:ℝ)+2 ≤ 2*(3/2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm : (traj n : ℝ) ≤ M := by exact_mod_cast hM n
  have hlarge := big (M^8)
  push_cast at hlarge
  linarith [pow_le_pow_left₀ (by positivity) hm 8, show (0:ℝ) ≤ (M:ℝ)^8 by positivity]

end OMA.R_oeis_a117149_R1_H2_R1_H2_R1
