import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H1_R2

-- Reduction Erdos1108.erdos_1108.parts.i.R1.H1.R2.H1.R1 of step Erdos1108.erdos_1108.parts.i.R1.H1.R2.H1
-- Credit: @dchaplinsky

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R2_H1_R1

-- Source: https://hexagonmath.org/pdf/2612.02765v1#page=21
-- Credit: Santiago Pineda Montoya, Lemma 9.2, for the high-digit interval method.
open Finset
theorem tail183 (r : ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i ∧ i ≤ r) :
    ∑ i ∈ s, i.factorial ≤ 2*r.factorial := by
  induction r generalizing s with
  | zero =>
    have : s = ∅ := by
      ext i
      simp only [notMem_empty, iff_false]
      exact fun hi => by have := h i hi; omega
    simp [this]
  | succ r ih =>
    have hc (i : ℕ) (hi : i ∈ s.erase (r+1)) : 0 < i ∧ i ≤ r := by
      obtain ⟨ne, mem⟩ := mem_erase.mp hi
      have := h i mem
      omega
    have old := ih _ hc
    by_cases hr : r+1 ∈ s
    · rw [← sum_erase_add _ _ hr]
      by_cases rz : r = 0
      · subst r
        have : s.erase (0+1) = ∅ := by
          ext i
          simp only [notMem_empty, iff_false]
          exact fun hi => by have := hc i hi; omega
        rw [this, sum_empty]
        omega
      · have : 2*r.factorial ≤ (r+1).factorial := by
          rw [Nat.factorial_succ]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
    · rw [erase_eq_of_notMem hr] at old
      exact old.trans (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega)))

theorem gap183 (a m d : ℕ) (ha : d*d ≤ a) (hm : a < m^2) (hu : m^2 ≤ a+2*d) :
    m = Nat.sqrt a + 1 := by
  have hd : d ≤ Nat.sqrt a := Nat.le_sqrt.mpr ha
  have hs := Nat.sqrt_le a
  have hs' := Nat.lt_succ_sqrt a
  have : Nat.sqrt a < m := by
    by_contra! h
    have hm' := Nat.mul_self_le_mul_self h
    rw [sq] at hm
    omega
  by_contra hn
  have bad := Nat.mul_self_le_mul_self (show Nat.sqrt a + 2 ≤ m by omega)
  nlinarith

theorem high183 (n r : ℕ) (s : Finset ℕ) (m : ℕ) (hi : n ∈ s) (one : 1 ∈ s)
    (bounds : ∀ i ∈ s, 0 < i ∧ i ≤ n) (hr : 1 ≤ r) (hrn : r < n)
    (small : r.factorial^2 ≤ n.factorial) (hm : m^2 = ∑ i ∈ s, i.factorial) :
    ∃ t ∈ (Ioc r n).powerset, n ∈ t ∧
      m = Nat.sqrt (∑ i ∈ t, i.factorial) + 1 ∧
      m^2 - (∑ i ∈ t, i.factorial) ≤ 2*r.factorial := by
  let t := s.filter (fun i => r < i)
  let u := s.filter (fun i => ¬r < i)
  have st : t ⊆ Ioc r n := by
    intro i hi
    obtain ⟨mem,gt⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ⟨gt,(bounds _ mem).2⟩
  have nt : n ∈ t := mem_filter.mpr ⟨hi,hrn⟩
  have ou : 1 ∈ u := mem_filter.mpr ⟨one,not_lt.mpr hr⟩
  have h₀ : n.factorial ≤ ∑ i ∈ t, i.factorial := single_le_sum (fun _ _ => Nat.zero_le _) nt
  have h₁ : 1 ≤ ∑ i ∈ u, i.factorial := by
    exact (Nat.factorial_pos 1).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) ou)
  have h₂ : (∑ i ∈ u, i.factorial) ≤ 2*r.factorial := by
    apply tail183
    intro i hi
    obtain ⟨mem,le⟩ := mem_filter.mp hi
    exact ⟨(bounds _ mem).1,not_lt.mp le⟩
  have eq : (∑ i ∈ t, i.factorial) + (∑ i ∈ u, i.factorial) = m^2 :=
    (sum_filter_add_sum_filter_not s (fun i => r < i) Nat.factorial).trans hm.symm
  rw [sq] at small
  exact ⟨t,mem_powerset.mpr st,nt,gap183 _ _ r.factorial (small.trans h₀)
    (by omega) (by omega),by omega⟩

theorem digits183 (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i) (j : ℕ) :
    (∑ i ∈ s, i.factorial) % (j+1).factorial ≤ 2*j.factorial := by
  rw [← sum_filter_add_sum_filter_not s (fun i => i ≤ j) Nat.factorial]
  have dvd : (j+1).factorial ∣ ∑ i ∈ s with ¬ i ≤ j, i.factorial := by
    apply dvd_sum
    intro i hi
    exact Nat.factorial_dvd_factorial (Nat.lt_of_not_ge (mem_filter.mp hi).2)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd,add_zero,Nat.mod_mod]
  refine (Nat.mod_le _ _).trans (tail183 _ _ ?_)
  intro i hi
  exact ⟨pos _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem range183 (n : ℕ) (hn : 2 ≤ n) :
    let r := Nat.findGreatest (fun j => j.factorial^2 ≤ n.factorial) n
    1 ≤ r ∧ r < n ∧ r.factorial^2 ≤ n.factorial := by
  let p := fun j : ℕ => j.factorial^2 ≤ n.factorial
  have good : p 1 := by simpa [p] using (show 1 ≤ n.factorial from Nat.factorial_pos n)
  have lo : 1 ≤ Nat.findGreatest p n := Nat.le_findGreatest (by omega) good
  have ok : p (Nat.findGreatest p n) := Nat.findGreatest_spec (by omega) good
  refine ⟨lo,?_,ok⟩
  apply lt_of_le_of_ne (Nat.findGreatest_le (P := p) n)
  intro h
  change Nat.findGreatest p n = n at h
  rw [h] at ok
  have two : 2 ≤ n.factorial := by simpa using Nat.factorial_le hn
  unfold p at ok
  nlinarith


/-- For sufficiently large leading index n, the first square strictly above any
upper sum misses by at least the factorial at half the cutoff. The size of the
gap alone is at issue here, with no restriction on its lower digits. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let r := Nat.findGreatest (fun j => j.factorial^2 ≤ n.factorial) n
    ∀ t ∈ (Ioc r n).powerset, n ∈ t →
      let A := ∑ i ∈ t, i.factorial
      (r/2).factorial ≤ (Nat.sqrt A + 1)^2 - A

/-- For gaps from (r/2)! to 2r!, exclude the first square by a forbidden
residue at a middle factorial. Indices below r/2 need no further tests. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let r := Nat.findGreatest (fun j => j.factorial^2 ≤ n.factorial) n
    ∀ t ∈ (Ioc r n).powerset, n ∈ t →
      let A := ∑ i ∈ t, i.factorial
      let x := (Nat.sqrt A + 1)^2
      (r/2).factorial ≤ x - A → x - A ≤ 2*r.factorial →
      ∃ j ∈ Icc (r/2) r, 2*j.factorial < x % (j+1).factorial


theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R2.H1 := by
  intro h₁ h₂
  obtain ⟨N, near⟩ := h₁
  obtain ⟨M, mid⟩ := h₂
  let K := N+M+2
  refine (Set.finite_Iic (2*K.factorial)).subset ?_
  rintro a ⟨s,pos,one,e,m,hm⟩
  let n := s.max' ⟨1,one⟩
  have bounds (i) (hi : i ∈ s) : 0 < i ∧ i ≤ n := ⟨pos i hi,le_max' s i hi⟩
  by_cases hn : n ≤ K
  · rw [e]
    exact tail183 K s fun i hi => ⟨pos i hi, (bounds i hi).2.trans hn⟩
  have nk : N+M+2 < n := Nat.lt_of_not_ge hn
  obtain ⟨hr,hrn,small⟩ := range183 n (by omega)
  obtain ⟨t,mem,nt,root,le⟩ := high183 n _ s m (max'_mem s _) one bounds hr hrn small (hm.trans e)
  rw [root] at le
  obtain ⟨j,_,bad⟩ := mid n (by omega) t mem nt (near n (by omega) t mem nt) le
  rw [← root,hm,e] at bad
  exact False.elim ((not_lt_of_ge (digits183 s pos j)) bad)

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R2_H1_R1
