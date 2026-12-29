import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R2_H2_R1

-- Credit: @ThatServerGuy
-- Source: https://erdosproblems.com/151
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro α _ _ σ hs
  have he : ∃ n ∈ σ.cycleType, Even n := by
    by_contra! hn
    have ho : ∀ n ∈ σ.cycleType, Odd n := fun n h => Nat.not_even_iff_odd.mp (hn n h)
    have hp : (σ.cycleType.map (fun n => -(-1 : ℤˣ)^n)).prod = 1 := by
      apply Multiset.prod_eq_one
      intro x hx
      obtain ⟨n,hn,rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨k,hk⟩ := ho n hn
      rw [hk, pow_add, pow_mul]
      simp
    rw [Equiv.Perm.sign_of_cycleType', hp] at hs
    exact (by decide : (1 : ℤˣ) ≠ -1) hs
  obtain ⟨n, hn, k, hk⟩ := he
  rw [Equiv.Perm.cycleType_def] at hn
  obtain ⟨c,hc',hc''⟩ := Multiset.mem_map.mp hn
  have hc'' : c.support.card = n := hc''
  have hc' : c ∈ σ.cycleFactorsFinset := hc'
  obtain ⟨hc,hfix⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc'
  have hn' : c.support.card = 2*k := by omega
  have hk' : 0 < k := by have := hc.two_le_card_support; omega
  obtain ⟨a,ha⟩ : c.support.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ → α := fun i => (c ^ i) a
  have hm (i : ℕ) : p i ∈ c.support := by
    induction i with
    | zero => simpa [p] using ha
    | succ i ih =>
      change (c ^ (i+1)) a ∈ c.support
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.apply_mem_support]
      exact ih
  have hcy : c.IsCycleOn (↑c.support : Set α) := by
    convert hc.isCycleOn using 1
    ext x
    simp [Equiv.Perm.mem_support]
  refine ⟨k,hk',p,?_,?_,?_⟩
  · intro i hi j hj hij
    have hh : i ≡ j [MOD c.support.card] :=
      (hcy.pow_apply_eq_pow_apply ha).mp hij
    rw [hn'] at hh
    exact hh.eq_of_lt_of_lt hi hj
  · change (c ^ (2*k)) a = (c ^ 0) a
    rw [← hn', ← hc.orderOf, pow_orderOf_eq_one, pow_zero]
  · intro i _
    change (c ^ (i+1)) a = σ ((c ^ i) a)
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hfix _ (hm i)

