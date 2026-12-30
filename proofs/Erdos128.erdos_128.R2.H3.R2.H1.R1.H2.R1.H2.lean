import OMAReductions.R_Erdos128_erdos_128_R2_H3_R2_H1_R1_H2_R1

-- Step Erdos128.erdos_128.R2.H3.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R2.H3.R2.H1.R1.H2.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → let n := Fintype.card V     let m := G.edgeSet.ncard     let d := fun v => (G.neighborSet v).ncard     12 ≤ n → 9351*n^2 < 100000*m → 500000*m < 99999*n^2 → 473*n^2 < 5000*m →     ¬ G.Colorable 3 →     (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →     (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →     (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧       c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →     (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧       ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →     (∃ k : ℕ, (∀ v, d v = k) ∧ 3*k ≤ n ∧ 473*n < 2500*k ∧       2315950*k^2 + 191929*n^2 < 2061450*m + 428650*n*k) →     (∀ S : Set V, 2*S.ncard+1 ≥ n → 50*(G.induce S).edgeSet.ncard > n^2) → ¬ G.CliqueFree 3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R2_H1_R1_H2_R1.H2 := by
  intro V _ G hn n m d h12
  have hc : 0 < Fintype.card V := lt_of_lt_of_le (by norm_num) h12
  exact absurd (Fintype.card_pos_iff.mp hc) hn

