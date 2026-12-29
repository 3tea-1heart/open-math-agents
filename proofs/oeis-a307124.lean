import OMAStatements.S_oeis_a307124
import Mathlib
-- Credit: @pankajarm

theorem OMA.a307_two :
    Nat.card {xy : ZMod 2 × ZMod 2 // xy.1 ≠ xy.2 ∧ xy.2 ≠ -xy.1} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem OMA.a307_local (p : ℕ) [hp : Fact p.Prime] :
    Fintype.card {xy : ZMod p × ZMod p // xy.1 ≠ xy.2 ∧ xy.2 ≠ -xy.1} =
      if p = 2 then 2 else (p - 1) ^ 2 := by
  split_ifs with h2
  · subst h2; rw [← Nat.card_eq_fintype_card]; exact OMA.a307_two
  classical
  have hodd : p ≠ 2 := h2
  have hneg : ∀ x : ZMod p, x = -x ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      have h2x : (2 : ZMod p) * x = 0 := by rw [two_mul]; nth_rewrite 1 [hx]; ring
      rcases mul_eq_zero.1 h2x with h | h
      · exfalso
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at this
        have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this
        exact hodd this
      · exact h
    · intro hx; rw [hx]; simp
  let e : {xy : ZMod p × ZMod p // xy.1 ≠ xy.2 ∧ xy.2 ≠ -xy.1} ≃
      Σ x : ZMod p, {y : ZMod p // y ≠ x ∧ y ≠ -x} :=
    { toFun := fun xy => ⟨xy.1.1, xy.1.2, fun h => xy.2.1 h.symm, xy.2.2⟩
      invFun := fun s => ⟨(s.1, s.2.1), fun h => s.2.2.1 h.symm, s.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ x : ZMod p, Fintype.card {y : ZMod p // y ≠ x ∧ y ≠ -x} =
      if x = 0 then p - 1 else p - 2 := by
    intro x
    have : Fintype.card {y : ZMod p // y ≠ x ∧ y ≠ -x} = Fintype.card {y : ZMod p // y ∉ ({x, -x} : Finset (ZMod p))} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro y; simp
    rw [this, Fintype.card_subtype_compl, Fintype.card_coe, ZMod.card]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [if_neg hx, Finset.card_pair]
      intro h; exact hx ((hneg x).1 h)
  simp_rw [hfib]
  rw [Fintype.sum_eq_add_sum_compl 0]
  simp only [if_true]
  rw [Finset.sum_congr rfl (g := fun _ => p - 2) (fun x hx => by
    rw [Finset.mem_compl, Finset.mem_singleton] at hx; rw [if_neg hx])]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Finset.card_singleton, ZMod.card]
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show k + 2 - 1 = k + 1 by omega]
  ring

noncomputable def OMA.a307q (j : ℕ) : ℕ := Nat.nth Nat.Prime j

instance OMA.a307q_fact (j : ℕ) : Fact (OMA.a307q j).Prime := ⟨Nat.prime_nth_prime j⟩

instance OMA.a307q_neZero (j : ℕ) : NeZero (OMA.a307q j) := ⟨(Nat.prime_nth_prime j).ne_zero⟩

theorem OMA.a307_good (n : ℕ) (hn : 1 ≤ n) (c d : ℕ) :
    OMA.S_oeis_a307124.GoodPair n c d ↔ ∀ j : Fin n,
      ((c : ZMod (OMA.a307q j)) ≠ d ∧ (d : ZMod (OMA.a307q j)) ≠ -(c : ZMod (OMA.a307q j))) := by
  have hinf := Nat.infinite_setOfPred_prime
  have hloc : ∀ p : ℕ, ((¬ (d:ℤ) ≡ c [ZMOD p] ∧ ¬ (d:ℤ) ≡ -(c:ℤ) [ZMOD p]) ↔
      ((c : ZMod p) ≠ d ∧ (d : ZMod p) ≠ -(c : ZMod p))) := by
    intro p
    rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun h => h1 h.symm, h2⟩
  constructor
  · intro h j
    unfold OMA.a307q
    rw [← hloc]
    exact h _ (Nat.prime_nth_prime j) ((Nat.nth_le_nth hinf).2 (by omega))
  · intro h p hp hle
    rw [hloc]
    have hc := Nat.nth_count hp
    rw [← hc] at hle ⊢
    have := (Nat.nth_le_nth hinf).1 hle
    exact h ⟨Nat.count Nat.Prime p, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a307124.main := by
  intro n hn
  classical
  have hcop : Pairwise (Function.onFun Nat.Coprime (fun j : Fin n => OMA.a307q j)) := by
    intro i j hij
    exact (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).2
      (fun h => hij (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)))
  have hP : OMA.S_oeis_a307124.primorialFirst n = ∏ j : Fin n, OMA.a307q j := by
    rw [OMA.S_oeis_a307124.primorialFirst, Fin.prod_univ_eq_prod_range (fun j => OMA.a307q j)]
    rfl
  have : NeZero (∏ j : Fin n, OMA.a307q j) :=
    ⟨Finset.prod_ne_zero_iff.2 fun j _ => (Nat.prime_nth_prime j).ne_zero⟩
  let E := ZMod.prodEquivPi (fun j : Fin n => OMA.a307q j) hcop
  let P := ∏ j : Fin n, OMA.a307q j
  let Q : ZMod P × ZMod P → Prop := fun xy =>
    ∀ j, E xy.1 j ≠ E xy.2 j ∧ E xy.2 j ≠ -E xy.1 j
  have hEcast : ∀ (c : ℕ) j, E (c : ZMod P) j = (c : ZMod (OMA.a307q j)) := by
    intro c j; simp [E]
  have hGQ : ∀ c d : ℕ, OMA.S_oeis_a307124.GoodPair n c d ↔ Q ((c : ZMod P), (d : ZMod P)) := by
    intro c d; rw [OMA.a307_good n hn]; simp only [Q, hEcast]
  rw [hP]
  let h : ZMod P → ℕ := fun x => if x = 0 then P else x.val
  have hPpos : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hh1 : ∀ x, h x ∈ Finset.Icc 1 P := by
    intro x
    simp only [h, Finset.mem_Icc]
    split_ifs with hx
    · exact ⟨hPpos, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero (fun hv => hx ((ZMod.val_eq_zero x).1 hv)), (ZMod.val_lt x).le⟩
  have hh2 : ∀ x, ((h x : ℕ) : ZMod P) = x := by
    intro x
    simp only [h]
    split_ifs with hx
    · rw [hx, ZMod.natCast_self]
    · exact ZMod.natCast_zmod_val x
  have hh3 : ∀ c ∈ Finset.Icc 1 P, h (c : ZMod P) = c := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    by_cases hcP : c = P
    · subst hcP; simp [h]
    · have hlt : c < P := lt_of_le_of_ne hc.2 hcP
      have hv : (c : ZMod P).val = c := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hne : (c : ZMod P) ≠ 0 := by
        intro h0; rw [h0, ZMod.val_zero] at hv; omega
      simp only [h, if_neg hne, hv]
  have step2 : ((Finset.Icc 1 P ×ˢ Finset.Icc 1 P).filter
      (fun cd : ℕ × ℕ => OMA.S_oeis_a307124.GoodPair n cd.1 cd.2)).card =
      (Finset.univ.filter Q).card := by
    apply Finset.card_nbij' (fun cd => ((cd.1 : ZMod P), (cd.2 : ZMod P)))
      (fun xy => (h xy.1, h xy.2))
    · intro cd hcd
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hcd
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact (hGQ _ _).1 hcd.2
    · intro xy hxy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hxy
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
      refine ⟨⟨hh1 _, hh1 _⟩, ?_⟩
      rw [hGQ, hh2, hh2]
      exact hxy
    · intro cd hcd
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hcd
      exact Prod.ext (hh3 _ hcd.1.1) (hh3 _ hcd.1.2)
    · intro xy _
      exact Prod.ext (hh2 _) (hh2 _)
  rw [step2]
  let F : ZMod P × ZMod P ≃ (Π j : Fin n, ZMod (OMA.a307q j) × ZMod (OMA.a307q j)) :=
    { toFun := fun xy j => (E xy.1 j, E xy.2 j)
      invFun := fun f => (E.symm (fun j => (f j).1), E.symm (fun j => (f j).2))
      left_inv := fun xy => by simp
      right_inv := fun f => by funext j; simp }
  have step3 : (Finset.univ.filter Q).card =
      Fintype.card {f : Π j : Fin n, ZMod (OMA.a307q j) × ZMod (OMA.a307q j) //
        ∀ j, (f j).1 ≠ (f j).2 ∧ (f j).2 ≠ -(f j).1} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (F.subtypeEquiv (fun xy => Iff.rfl))
  have step4 := Fintype.card_congr (Equiv.subtypePiEquivPi (α := Fin n)
    (β := fun j : Fin n => ZMod (OMA.a307q j) × ZMod (OMA.a307q j))
    (p := fun j (xy : ZMod (OMA.a307q j) × ZMod (OMA.a307q j)) => xy.1 ≠ xy.2 ∧ xy.2 ≠ -xy.1))
  rw [step3, step4, Fintype.card_pi]
  simp only [OMA.a307_local]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.prod_univ_succ, OMA.S_oeis_a307124.a, Finset.prod_range_succ']
  have h0 : OMA.a307q 0 = 2 := Nat.nth_prime_zero_eq_two
  have hne : ∀ i : Fin m, OMA.a307q (Fin.succ i : Fin (m+1)) ≠ 2 := by
    intro i hi
    have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i.val)
    rw [Fin.val_succ] at hi
    simp only [OMA.a307q] at hi
    rw [hi, Nat.nth_prime_zero_eq_two] at this
    exact lt_irrefl _ this
  simp only [Fin.val_zero, h0, if_true]
  rw [Finset.prod_congr rfl (fun i _ => if_neg (hne i))]
  simp only [Fin.val_succ]
  rw [Fin.prod_univ_eq_prod_range (fun i => (OMA.a307q (i + 1) - 1) ^ 2) m]
  rw [Nat.nth_prime_zero_eq_two, mul_pow, Finset.prod_pow]
  simp only [OMA.a307q]
  ring
