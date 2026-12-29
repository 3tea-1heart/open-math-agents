import FormalConjectures.Wikipedia.FermatCatalanConjecture

/- 固定指数后取幂是单射。三个底数相等时，集合上的互素条件为空，
   这个情形单独处理。其余解可用带整数探测矩阵的有理数估计控制。 -/

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2

open FermatCatalanConjecture

def H1 : Prop := FermatCatalanSet.Finite

def H2 : Prop :=
  ∀ d m n k : ℕ, 0 < d → d^m + d^n = d^k → d = 2

private lemma primitive {a b c m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (eq : a^m + b^n = c^k) (pair : ({a,b,c} : Set ℕ).Pairwise Nat.Coprime)
    (off : ¬ (a = b ∧ a = c)) :
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  have ac : a.Coprime c ↔ a.Coprime b := by
    rw [← Nat.coprime_pow_right_iff hk, ← eq,
      Nat.coprime_add_iff_right (dvd_pow_self a hm.ne'), Nat.coprime_pow_right_iff hn]
  have bc : b.Coprime c ↔ b.Coprime a := by
    rw [← Nat.coprime_pow_right_iff hk, ← eq,
      Nat.coprime_add_iff_left (dvd_pow_self b hn.ne'), Nat.coprime_pow_right_iff hm]
  have ab : a.Coprime b := by
    by_cases e : a = b
    · exact ac.mp (pair (by simp) (by simp) (fun e' => off ⟨e, e'⟩))
    · exact pair (by simp) (by simp) e
  exact ⟨ab, ac.mpr ab, bc.mpr ab.symm⟩

theorem main : H1 → H2 →
    type_of% @FermatCatalanConjecture.fermat_catalan.variants.darmon_granville := by
  intro finite diagonal m n k hm hn hk H
  let power : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1^m, t.2.1^n, t.2.2^k)
  have inj : Function.Injective power := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ eq
    simp only [power, Prod.mk.injEq] at eq ⊢
    exact ⟨Nat.pow_left_injective hm.ne' eq.1, Nat.pow_left_injective hn.ne' eq.2.1,
      Nat.pow_left_injective hk.ne' eq.2.2⟩
  change FermatCatalanSet.Finite at finite
  refine ((finite.preimage inj.injOn).insert (2,2,2)).subset ?_
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc,eq,pair⟩
  by_cases same : a = b ∧ a = c
  · obtain ⟨rfl,rfl⟩ := same
    simp [diagonal a m n k ha eq]
  refine Set.mem_insert_of_mem _ ?_
  obtain ⟨ab,ac,bc⟩ := primitive hm hn hk eq pair same
  let f : Fin 6 → ℕ := ![a,b,c,m,n,k]
  refine ⟨f, ⟨?_, ?_, eq, ?_⟩, rfl⟩
  · intro i
    fin_cases i <;> simp [f, ha, hb, hc, hm, hn, hk]
  · intro i hi j hj ne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact ab | exact ac | exact bc |
              exact ab.symm | exact ac.symm | exact bc.symm
  · rw [show Finset.Icc (3 : Fin 6) 5 = {3,4,5} by decide]
    simpa [f, add_assoc] using H

end OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2
