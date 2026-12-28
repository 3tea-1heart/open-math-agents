import OMAReductions.R_wpc_omega_equals_two_R2_H2_R1

-- Step wpc-omega-equals-two.R2.H2.R1.H2: Strassen recursive block-multiplication bridge
-- Credit: @csjune

namespace StrassenBridgeProof

open OMA.S_wpc_omega_equals_two MvPolynomial

private lemma sq_le_rank {N R : ℕ}
    (u v w : Fin R → Fin N → Fin N → ℚ)
    (hBrent : ∀ a b c d e f : Fin N,
      ∑ r : Fin R, u r a b * v r c d * w r e f =
        if b = c ∧ d = e ∧ f = a then 1 else 0) :
    N * N ≤ R := by
  let φ : (Fin N × Fin N → ℚ) →ₗ[ℚ] (Fin R → ℚ) :=
    { toFun := fun A r => ∑ p : Fin N × Fin N, u r p.1 p.2 * A p
      map_add' := fun A B => by
        funext r
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    funext ⟨f, e⟩
    have hzero : ∑ r : Fin R, (φ A r) * (∑ c : Fin N, v r c c) * w r e f = 0 := by
      simp [hA]
    have hcalc : ∑ r : Fin R, (φ A r) * (∑ c : Fin N, v r c c) * w r e f = A (f, e) := by
      have h1 : ∀ r : Fin R,
          (φ A r) * (∑ c : Fin N, v r c c) * w r e f =
            ∑ p : Fin N × Fin N, ∑ c : Fin N, (u r p.1 p.2 * v r c c * w r e f) * A p := by
        intro r
        change (∑ p : Fin N × Fin N, u r p.1 p.2 * A p) * (∑ c : Fin N, v r c c) * w r e f = _
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ p : Fin N × Fin N, ∑ r : Fin R, ∑ c : Fin N,
              (u r p.1 p.2 * v r c c * w r e f) * A p
          = ∑ p : Fin N × Fin N, ∑ c : Fin N,
              (∑ r : Fin R, u r p.1 p.2 * v r c c * w r e f) * A p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ p : Fin N × Fin N, ∑ c : Fin N,
              (if p.2 = c ∧ c = e ∧ f = p.1 then (1 : ℚ) else 0) * A p := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
            rw [hBrent p.1 p.2 c c e f]
        _ = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              (if b = c ∧ c = e ∧ f = a then (1 : ℚ) else 0) * A (a, b) := by
            rw [Fintype.sum_prod_type]
        _ = A (f, e) := by
            have hstep1 : ∀ a b : Fin N,
                (∑ c : Fin N, (if b = c ∧ c = e ∧ f = a then (1 : ℚ) else 0) * A (a, b)) =
                  if b = e ∧ f = a then A (a, b) else 0 := by
              intro a b
              by_cases hbe : b = e
              · by_cases hfa : f = a
                · subst hbe; subst hfa
                  rw [Finset.sum_eq_single b]
                  · simp
                  · intro c _ hcb
                    simp [Ne.symm hcb]
                  · intro hb; exact absurd (Finset.mem_univ b) hb
                · simp [hfa]
              · have h0 : ∀ c : Fin N, ¬ (b = c ∧ c = e ∧ f = a) := fun c h =>
                  hbe (h.1.trans h.2.1)
                simp [hbe, h0]
            simp_rw [hstep1]
            rw [Finset.sum_eq_single f]
            · rw [Finset.sum_eq_single e]
              · simp
              · intro b _ hbe; simp [hbe]
              · intro he; exact absurd (Finset.mem_univ e) he
            · intro a _ haf
              have hne : f ≠ a := Ne.symm haf
              simp [hne]
            · intro hf; exact absurd (Finset.mem_univ f) hf
    exact hcalc.symm.trans hzero
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_prod] using hle

section Programs

variable {n : ℕ}

private lemma available_cons {prior : List (Wire ℚ n)} {p z : Wire ℚ n}
    (hz : Available prior z) : Available (p :: prior) z := by
  rcases hz with hmem | hconst | hvar
  · exact Or.inl (List.mem_cons_of_mem p hmem)
  · exact Or.inr (Or.inl hconst)
  · exact Or.inr (Or.inr hvar)

private lemma available_const (prior : List (Wire ℚ n)) (c : ℚ) :
    Available prior (C c) :=
  Or.inr (Or.inl ⟨c, rfl⟩)

private lemma available_X (prior : List (Wire ℚ n)) (e : Entry n) :
    Available prior (X e) :=
  Or.inr (Or.inr ⟨e, rfl⟩)

private lemma mul_gate {prior : List (Wire ℚ n)} {x y : Wire ℚ n}
    (hv : ValidProgram prior) (hx : Available prior x) (hy : Available prior y) :
    ValidProgram ((x * y) :: prior) ∧
      (∀ z, Available prior z → Available ((x * y) :: prior) z) ∧
      Available ((x * y) :: prior) (x * y) :=
  ⟨⟨hv, x, y, hx, hy, Or.inr (Or.inr rfl)⟩,
   fun _ hz => available_cons hz,
   Or.inl List.mem_cons_self⟩

private lemma add_gate {prior : List (Wire ℚ n)} {x y : Wire ℚ n}
    (hv : ValidProgram prior) (hx : Available prior x) (hy : Available prior y) :
    ValidProgram ((x + y) :: prior) ∧
      (∀ z, Available prior z → Available ((x + y) :: prior) z) ∧
      Available ((x + y) :: prior) (x + y) :=
  ⟨⟨hv, x, y, hx, hy, Or.inl rfl⟩,
   fun _ hz => available_cons hz,
   Or.inl List.mem_cons_self⟩

private lemma linComb_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (coeff : ι → ℚ) (f : ι → Wire ℚ n)
    (prior : List (Wire ℚ n)) (hvalid : ValidProgram prior)
    (havail : ∀ i ∈ s, Available prior (f i)) :
    ∃ prog : List (Wire ℚ n), ValidProgram prog ∧
      (∀ z, Available prior z → Available prog z) ∧
      Available prog (∑ i ∈ s, C (coeff i) * f i) ∧
      prog.length ≤ prior.length + 2 * s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨prior, hvalid, fun _ h => h, ?_, by simp⟩
    simpa [Finset.sum_empty] using available_const prior 0
  | @insert a s' ha ih =>
    obtain ⟨p1, hv1, hm1, hsum1, hlen1⟩ := ih (fun i hi => havail i (Finset.mem_insert_of_mem hi))
    have hfa : Available p1 (f a) := hm1 _ (havail a (Finset.mem_insert_self a s'))
    have hca : Available p1 (C (coeff a)) := available_const p1 (coeff a)
    obtain ⟨hv2, hm2, ht⟩ := mul_gate hv1 hca hfa
    have hsum2 : Available ((C (coeff a) * f a) :: p1) (∑ i ∈ s', C (coeff i) * f i) :=
      hm2 _ hsum1
    obtain ⟨hv3, hm3, htot⟩ := add_gate hv2 ht hsum2
    refine ⟨_, hv3, fun z hz => hm3 _ (hm2 _ (hm1 _ hz)), ?_, ?_⟩
    · rwa [Finset.sum_insert ha]
    · simp only [List.length_cons, Finset.card_insert_of_notMem ha]
      omega

private lemma batch_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ℕ) (P : ι → List (Wire ℚ n) → Prop)
    (prior : List (Wire ℚ n)) (hvalid : ValidProgram prior)
    (hmono : ∀ i p₁ p₂, (∀ z, Available p₁ z → Available p₂ z) → P i p₁ → P i p₂)
    (hstep : ∀ i ∈ s, ∀ cur, ValidProgram cur → (∀ z, Available prior z → Available cur z) →
      ∃ prog, ValidProgram prog ∧ (∀ z, Available cur z → Available prog z) ∧
        P i prog ∧ prog.length ≤ cur.length + B) :
    ∃ prog : List (Wire ℚ n), ValidProgram prog ∧
      (∀ z, Available prior z → Available prog z) ∧
      (∀ i ∈ s, P i prog) ∧
      prog.length ≤ prior.length + s.card * B := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨prior, hvalid, fun _ h => h, fun _ hi => absurd hi (Finset.notMem_empty _), by simp⟩
  | @insert a s' ha ih =>
    obtain ⟨p1, hv1, hm1, hP1, hlen1⟩ :=
      ih (fun i hi => hstep i (Finset.mem_insert_of_mem hi))
    obtain ⟨p2, hv2, hm2, hPa, hlen2⟩ :=
      hstep a (Finset.mem_insert_self a s') p1 hv1 hm1
    refine ⟨p2, hv2, fun z hz => hm2 _ (hm1 _ hz), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hPa
      · exact hmono i p1 p2 hm2 (hP1 i hi')
    · rw [Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
      omega

private def costBound (N R C₀ : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => R * costBound N R C₀ k + C₀ * (N * N) ^ k

private lemma costBound_le {N R C₀ : ℕ} (hR1 : 1 ≤ R) (hN2R : N * N ≤ R) (k : ℕ) :
    costBound N R C₀ k ≤ (1 + C₀ * k) * R ^ k := by
  induction k with
  | zero => simp [costBound]
  | succ k ih =>
    have hpow : (N * N) ^ k ≤ R ^ k := Nat.pow_le_pow_left hN2R k
    have hRk : R ^ k ≤ R ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left _ (by omega)
    calc costBound N R C₀ (k + 1)
        = R * costBound N R C₀ k + C₀ * (N * N) ^ k := rfl
      _ ≤ R * ((1 + C₀ * k) * R ^ k) + C₀ * R ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left R ih) (Nat.mul_le_mul_left C₀ hpow)
      _ = (1 + C₀ * k) * R ^ (k + 1) + C₀ * R ^ k := by rw [pow_succ']; ring
      _ ≤ (1 + C₀ * k) * R ^ (k + 1) + C₀ * R ^ (k + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left C₀ hRk) _
      _ = (1 + C₀ * (k + 1)) * R ^ (k + 1) := by ring

private lemma brent_block_identity {N R M : ℕ}
    (u v w : Fin R → Fin N → Fin N → ℚ)
    (hBrent : ∀ a b c d e f : Fin N,
      ∑ r : Fin R, u r a b * v r c d * w r e f =
        if b = c ∧ d = e ∧ f = a then 1 else 0)
    (e : Fin N × Fin M ≃ Fin (N * M))
    (A B : Fin (N * M) → Fin (N * M) → Wire ℚ n)
    (f e0 : Fin N) (p s : Fin M) :
    ∑ r : Fin R, C (w r e0 f) *
      (∑ q : Fin M,
        (∑ ab : Fin N × Fin N, C (u r ab.1 ab.2) * A (e (ab.1, p)) (e (ab.2, q))) *
        (∑ cd : Fin N × Fin N, C (v r cd.1 cd.2) * B (e (cd.1, q)) (e (cd.2, s)))) =
    ∑ j : Fin (N * M), A (e (f, p)) j * B j (e (e0, s)) := by
  have hexpand : ∀ r : Fin R,
      C (w r e0 f) *
        (∑ q : Fin M,
          (∑ ab : Fin N × Fin N, C (u r ab.1 ab.2) * A (e (ab.1, p)) (e (ab.2, q))) *
          (∑ cd : Fin N × Fin N, C (v r cd.1 cd.2) * B (e (cd.1, q)) (e (cd.2, s)))) =
      ∑ q : Fin M, ∑ ab : Fin N × Fin N, ∑ cd : Fin N × Fin N,
        C (u r ab.1 ab.2 * v r cd.1 cd.2 * w r e0 f) *
          (A (e (ab.1, p)) (e (ab.2, q)) * B (e (cd.1, q)) (e (cd.2, s))) := by
    intro r
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cd _ => ?_
    rw [map_mul, map_mul]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ q : Fin M,
      ∑ r : Fin R, ∑ ab : Fin N × Fin N, ∑ cd : Fin N × Fin N,
        C (u r ab.1 ab.2 * v r cd.1 cd.2 * w r e0 f) *
          (A (e (ab.1, p)) (e (ab.2, q)) * B (e (cd.1, q)) (e (cd.2, s))) =
      ∑ b : Fin N, A (e (f, p)) (e (b, q)) * B (e (b, q)) (e (e0, s)) := by
    intro q
    rw [Finset.sum_comm]
    calc ∑ ab : Fin N × Fin N, ∑ r : Fin R, ∑ cd : Fin N × Fin N,
            C (u r ab.1 ab.2 * v r cd.1 cd.2 * w r e0 f) *
              (A (e (ab.1, p)) (e (ab.2, q)) * B (e (cd.1, q)) (e (cd.2, s)))
        = ∑ ab : Fin N × Fin N, ∑ cd : Fin N × Fin N,
            C (∑ r : Fin R, u r ab.1 ab.2 * v r cd.1 cd.2 * w r e0 f) *
              (A (e (ab.1, p)) (e (ab.2, q)) * B (e (cd.1, q)) (e (cd.2, s))) := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cd _ => ?_
          rw [map_sum, Finset.sum_mul]
      _ = ∑ ab : Fin N × Fin N, ∑ cd : Fin N × Fin N,
            (if ab.2 = cd.1 ∧ cd.2 = e0 ∧ f = ab.1 then (1 : Wire ℚ n) else 0) *
              (A (e (ab.1, p)) (e (ab.2, q)) * B (e (cd.1, q)) (e (cd.2, s))) := by
          refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun cd _ => ?_
          rw [hBrent ab.1 ab.2 cd.1 cd.2 e0 f]
          split_ifs <;> simp
      _ = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            (if b = c ∧ d = e0 ∧ f = a then (1 : Wire ℚ n) else 0) *
              (A (e (a, p)) (e (b, q)) * B (e (c, q)) (e (d, s))) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_prod_type]
      _ = ∑ b : Fin N, A (e (f, p)) (e (b, q)) * B (e (b, q)) (e (e0, s)) := by
          have hcd : ∀ a b : Fin N,
              (∑ c : Fin N, ∑ d : Fin N,
                (if b = c ∧ d = e0 ∧ f = a then (1 : Wire ℚ n) else 0) *
                  (A (e (a, p)) (e (b, q)) * B (e (c, q)) (e (d, s)))) =
              if f = a then A (e (a, p)) (e (b, q)) * B (e (b, q)) (e (e0, s)) else 0 := by
            intro a b
            by_cases hfa : f = a
            · rw [if_pos hfa, Finset.sum_eq_single b]
              · rw [Finset.sum_eq_single e0]
                · simp [hfa]
                · intro d _ hde; simp [hde]
                · intro he0; exact absurd (Finset.mem_univ e0) he0
              · intro c _ hcb
                have hbc : b ≠ c := Ne.symm hcb
                simp [hbc]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · simp [hfa]
          simp_rw [hcd]
          rw [Finset.sum_eq_single f]
          · simp
          · intro a _ haf
            have hfa : f ≠ a := Ne.symm haf
            simp [hfa]
          · intro hf; exact absurd (Finset.mem_univ f) hf
  simp_rw [hinner]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun j => A (e (f, p)) j * B j (e (e0, s)))

private lemma blockMul_prog {N R : ℕ}
    (u v w : Fin R → Fin N → Fin N → ℚ)
    (hBrent : ∀ a b c d e f : Fin N,
      ∑ r : Fin R, u r a b * v r c d * w r e f =
        if b = c ∧ d = e ∧ f = a then 1 else 0)
    (k : ℕ) :
    ∀ (prior : List (Wire ℚ n)) (_ : ValidProgram prior)
      (A B : Fin (N ^ k) → Fin (N ^ k) → Wire ℚ n),
      (∀ i j, Available prior (A i j)) →
      (∀ i j, Available prior (B i j)) →
      ∃ prog : List (Wire ℚ n), ValidProgram prog ∧
        (∀ z, Available prior z → Available prog z) ∧
        (∀ i j : Fin (N ^ k), Available prog (∑ l : Fin (N ^ k), A i l * B l j)) ∧
        prog.length ≤ prior.length + costBound N R (6 * R * (N * N)) k := by
  induction k with
  | zero =>
    intro prior hvalid A B hA hB
    obtain ⟨hv1, hm1, hmul⟩ :=
      mul_gate hvalid (hA ⟨0, by simp⟩ ⟨0, by simp⟩) (hB ⟨0, by simp⟩ ⟨0, by simp⟩)
    refine ⟨_, hv1, hm1, ?_, by simp [costBound]⟩
    intro i j
    have hfin0 : ∀ x : Fin (N ^ 0), x = ⟨0, by simp⟩ := fun x =>
      Fin.ext (Nat.lt_one_iff.mp (by simpa using x.isLt))
    have hi : i = ⟨0, by simp⟩ := hfin0 i
    have hj : j = ⟨0, by simp⟩ := hfin0 j
    subst hi; subst hj
    have hsum : (∑ l : Fin (N ^ 0), A ⟨0, by simp⟩ l * B l ⟨0, by simp⟩) =
        A ⟨0, by simp⟩ ⟨0, by simp⟩ * B ⟨0, by simp⟩ ⟨0, by simp⟩ := by
      rw [Finset.sum_eq_single ⟨0, by simp⟩]
      · intro l _ hl; exact absurd (hfin0 l) hl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact hmul
  | succ k ih =>
    intro prior hvalid A B hA hB
    let M := N ^ k
    let e0 : Fin N × Fin M ≃ Fin (N * M) := finProdFinEquiv
    let ec : Fin (N * M) ≃ Fin (N ^ (k + 1)) := finCongr (pow_succ' N k).symm
    let e : Fin N × Fin M ≃ Fin (N ^ (k + 1)) := e0.trans ec
    let A' : Fin (N * M) → Fin (N * M) → Wire ℚ n := fun i j => A (ec i) (ec j)
    let B' : Fin (N * M) → Fin (N * M) → Wire ℚ n := fun i j => B (ec i) (ec j)
    let P_mat : Fin R → Fin M → Fin M → Wire ℚ n := fun r p q =>
      ∑ ab : Fin N × Fin N, C (u r ab.1 ab.2) * A' (e0 (ab.1, p)) (e0 (ab.2, q))
    let Q_mat : Fin R → Fin M → Fin M → Wire ℚ n := fun r q s =>
      ∑ cd : Fin N × Fin N, C (v r cd.1 cd.2) * B' (e0 (cd.1, q)) (e0 (cd.2, s))
    let M_mat : Fin R → Fin M → Fin M → Wire ℚ n := fun r p s =>
      ∑ q : Fin M, P_mat r p q * Q_mat r q s
    -- Step 1: compute all P_mat r p q
    obtain ⟨p1, hv1, hm1, hP1, hlen1⟩ := batch_finset
      (Finset.univ : Finset (Fin R × Fin M × Fin M)) (2 * (N * N))
      (fun t prog => Available prog (P_mat t.1 t.2.1 t.2.2))
      prior hvalid (fun _ _ _ hm h => hm _ h)
      (fun t _ cur hcur hsub => by
        obtain ⟨prog, hvp, hmp, hav, hl⟩ := linComb_finset
          (Finset.univ : Finset (Fin N × Fin N))
          (fun ab => u t.1 ab.1 ab.2)
          (fun ab => A' (e0 (ab.1, t.2.1)) (e0 (ab.2, t.2.2)))
          cur hcur (fun ab _ => hsub _ (hA _ _))
        exact ⟨prog, hvp, hmp, hav, by simpa [Fintype.card_prod] using hl⟩)
    -- Step 2: compute all Q_mat r q s
    obtain ⟨p2, hv2, hm2, hQ2, hlen2⟩ := batch_finset
      (Finset.univ : Finset (Fin R × Fin M × Fin M)) (2 * (N * N))
      (fun t prog => Available prog (Q_mat t.1 t.2.1 t.2.2))
      p1 hv1 (fun _ _ _ hm h => hm _ h)
      (fun t _ cur hcur hsub => by
        obtain ⟨prog, hvp, hmp, hav, hl⟩ := linComb_finset
          (Finset.univ : Finset (Fin N × Fin N))
          (fun cd => v t.1 cd.1 cd.2)
          (fun cd => B' (e0 (cd.1, t.2.1)) (e0 (cd.2, t.2.2)))
          cur hcur (fun cd _ => hsub _ (hm1 _ (hB _ _)))
        exact ⟨prog, hvp, hmp, hav, by simpa [Fintype.card_prod] using hl⟩)
    -- Step 3: R recursive block multiplications of size M x M
    obtain ⟨p3, hv3, hm3, hM3, hlen3⟩ := batch_finset
      (Finset.univ : Finset (Fin R)) (costBound N R (6 * R * (N * N)) k)
      (fun r prog => ∀ p s : Fin M, Available prog (M_mat r p s))
      p2 hv2 (fun _ _ _ hm h p s => hm _ (h p s))
      (fun r _ cur hcur hsub =>
        ih cur hcur (P_mat r) (Q_mat r)
          (fun p q => hsub _ (hm2 _ (hP1 (r, p, q) (Finset.mem_univ _))))
          (fun q s => hsub _ (hQ2 (r, q, s) (Finset.mem_univ _))))
    -- Step 4: combine the R products into the N^2 output blocks
    obtain ⟨p4, hv4, hm4, hC4, hlen4⟩ := batch_finset
      (Finset.univ : Finset (Fin N × Fin N × Fin M × Fin M)) (2 * R)
      (fun t prog => Available prog (∑ r : Fin R, C (w r t.2.1 t.1) * M_mat r t.2.2.1 t.2.2.2))
      p3 hv3 (fun _ _ _ hm h => hm _ h)
      (fun t _ cur hcur hsub => by
        obtain ⟨prog, hvp, hmp, hav, hl⟩ := linComb_finset
          (Finset.univ : Finset (Fin R))
          (fun r => w r t.2.1 t.1)
          (fun r => M_mat r t.2.2.1 t.2.2.2)
          cur hcur (fun r _ => hsub _ (hM3 r (Finset.mem_univ _) t.2.2.1 t.2.2.2))
        exact ⟨prog, hvp, hmp, hav, by simpa using hl⟩)
    refine ⟨p4, hv4, fun z hz => hm4 _ (hm3 _ (hm2 _ (hm1 _ hz))), ?_, ?_⟩
    · intro i j
      let fp := e.symm i
      let es := e.symm j
      have hcomb := hC4 (fp.1, es.1, fp.2, es.2) (Finset.mem_univ _)
      have hid := brent_block_identity u v w hBrent e0 A' B' fp.1 es.1 fp.2 es.2
      have hcomp : (∑ l : Fin (N * M), A' (e0 fp) l * B' l (e0 es)) =
          ∑ l : Fin (N ^ (k + 1)), A i l * B l j := by
        have hi : ec (e0 fp) = i := by
          change e (e.symm i) = i
          exact e.apply_symm_apply i
        have hj : ec (e0 es) = j := by
          change e (e.symm j) = j
          exact e.apply_symm_apply j
        simp only [A', B', hi, hj]
        exact Equiv.sum_comp ec (fun l => A i l * B l j)
      rw [hid, hcomp] at hcomb
      exact hcomb
    · have hM2 : M * M = (N * N) ^ k := by
        change N ^ k * N ^ k = (N * N) ^ k
        rw [mul_pow]
      have hcard1 : (Finset.univ : Finset (Fin R × Fin M × Fin M)).card = R * (M * M) := by
        simp [Fintype.card_prod]
      have hcard3 : (Finset.univ : Finset (Fin R)).card = R := by simp
      have hcard4 : (Finset.univ : Finset (Fin N × Fin N × Fin M × Fin M)).card =
          N * (N * (M * M)) := by
        simp [Fintype.card_prod]
      rw [hcard1] at hlen1 hlen2
      rw [hcard3] at hlen3
      rw [hcard4] at hlen4
      have htot :
          R * (M * M) * (2 * (N * N)) + R * (M * M) * (2 * (N * N)) +
            R * costBound N R (6 * R * (N * N)) k + N * (N * (M * M)) * (2 * R) =
          costBound N R (6 * R * (N * N)) (k + 1) := by
        simp only [costBound, ← hM2]
        ring
      omega

private lemma bernoulli_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    1 + (k : ℝ) * a ≤ (1 + a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have hka : 0 ≤ (k : ℝ) * a * a := by positivity
    nlinarith

end Programs

theorem strassen_bridge : OMA.R_wpc_omega_equals_two_R2_H2_R1.H2 := by
  intro N R hN2 hR1 ⟨u, v, w, hBrent⟩ δ hδ
  have hN2R : N * N ≤ R := sq_le_rank u v w hBrent
  let C₀ : ℕ := 6 * R * (N * N)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
  let ω : ℝ := Real.log (R : ℝ) / Real.log (N : ℝ)
  have hω_nonneg : 0 ≤ ω := div_nonneg hlogR_nonneg (le_of_lt hlogN_pos)
  have hN_rpow_ω : (N : ℝ) ^ ω = (R : ℝ) := by
    rw [Real.rpow_def_of_pos hN_pos]
    have hmul : Real.log (N : ℝ) * ω = Real.log (R : ℝ) :=
      mul_div_cancel₀ _ (ne_of_gt hlogN_pos)
    rw [hmul, Real.exp_log hR_pos]
  let α : ℝ := (N : ℝ) ^ δ - 1
  have hNδ_gt1 : 1 < (N : ℝ) ^ δ := Real.one_lt_rpow hN_gt1 hδ
  have hα_pos : 0 < α := sub_pos.mpr hNδ_gt1
  let c : ℝ := (1 + (C₀ : ℝ) / α) * (R : ℝ) * (N : ℝ) ^ δ
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  intro n hn1
  have hex : ∃ k : ℕ, n ≤ N ^ k := ⟨n, le_of_lt (Nat.lt_pow_self (by omega : 1 < N))⟩
  let k : ℕ := Nat.find hex
  have hnk : n ≤ N ^ k := Nat.find_spec hex
  have hNk_le : (N ^ k : ℕ) ≤ N * n := by
    cases hk : k with
    | zero =>
      simp only [pow_zero]
      nlinarith
    | succ k' =>
      have hlt : N ^ k' < n := not_le.mp (Nat.find_min hex (by omega : k' < k))
      rw [pow_succ']
      exact Nat.mul_le_mul_left N (le_of_lt hlt)
  let A_pad : Fin (N ^ k) → Fin (N ^ k) → Wire ℚ n := fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then X (Sum.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩)) else C 0
    else C 0
  let B_pad : Fin (N ^ k) → Fin (N ^ k) → Wire ℚ n := fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then X (Sum.inr (⟨i.val, hi⟩, ⟨j.val, hj⟩)) else C 0
    else C 0
  have hA_avail : ∀ i j, Available ([] : List (Wire ℚ n)) (A_pad i j) := by
    intro i j
    dsimp only [A_pad]
    split_ifs
    · exact available_X [] _
    · exact available_const [] 0
    · exact available_const [] 0
  have hB_avail : ∀ i j, Available ([] : List (Wire ℚ n)) (B_pad i j) := by
    intro i j
    dsimp only [B_pad]
    split_ifs
    · exact available_X [] _
    · exact available_const [] 0
    · exact available_const [] 0
  obtain ⟨prog, hvalid, _, hmul_pad, hlen⟩ :=
    blockMul_prog u v w hBrent k [] trivial A_pad B_pad hA_avail hB_avail
  refine ⟨prog, ⟨hvalid, ?_⟩, ?_⟩
  · intro i j
    let i' : Fin (N ^ k) := Fin.castLE hnk i
    let j' : Fin (N ^ k) := Fin.castLE hnk j
    have hav := hmul_pad i' j'
    have hsum_eq : (∑ l : Fin (N ^ k), A_pad i' l * B_pad l j') =
        ∑ l : Fin n, X (Sum.inl (i, l)) * X (Sum.inr (l, j)) := by
      have hzero : ∀ l : Fin (N ^ k), l ∉ (Finset.univ.image (Fin.castLE hnk)) →
          A_pad i' l * B_pad l j' = 0 := by
        intro l hl
        have hge : ¬ l.val < n := by
          intro hlt
          apply hl
          refine Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, ?_⟩
          ext; rfl
        simp [A_pad, B_pad, hge]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => hzero l hl)]
      rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hnk h)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [A_pad, B_pad, i', j']
    rwa [hsum_eq] at hav
  · have hlen_nat : prog.length ≤ (1 + C₀ * k) * R ^ k := by
      have h1 : prog.length ≤ costBound N R C₀ k := by simpa using hlen
      exact h1.trans (costBound_le hR1 hN2R k)
    have hlen_real : (prog.length : ℝ) ≤ (1 + (C₀ : ℝ) * (k : ℝ)) * (R : ℝ) ^ k := by
      exact_mod_cast hlen_nat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hNk_real : ((N : ℝ) ^ k) ≤ (N : ℝ) * (n : ℝ) := by exact_mod_cast hNk_le
    have hRk_le : (R : ℝ) ^ k ≤ (R : ℝ) * (n : ℝ) ^ ω := by
      have h1 : (R : ℝ) ^ k = ((N : ℝ) ^ k) ^ ω := by
        rw [← hN_rpow_ω, ← Real.rpow_natCast ((N : ℝ) ^ ω) k, ← Real.rpow_mul (le_of_lt hN_pos),
          mul_comm, Real.rpow_mul (le_of_lt hN_pos), Real.rpow_natCast]
      rw [h1]
      calc ((N : ℝ) ^ k) ^ ω
          ≤ ((N : ℝ) * (n : ℝ)) ^ ω :=
            Real.rpow_le_rpow (by positivity) hNk_real hω_nonneg
        _ = (N : ℝ) ^ ω * (n : ℝ) ^ ω :=
            Real.mul_rpow (le_of_lt hN_pos) (le_of_lt hn_pos)
        _ = (R : ℝ) * (n : ℝ) ^ ω := by rw [hN_rpow_ω]
    have hlin_le : 1 + (C₀ : ℝ) * (k : ℝ) ≤ (1 + (C₀ : ℝ) / α) * (N : ℝ) ^ δ * (n : ℝ) ^ δ := by
      have hbern : 1 + (k : ℝ) * α ≤ ((N : ℝ) ^ δ) ^ k := by
        have h1 := bernoulli_nonneg (le_of_lt hα_pos) k
        simpa [α] using h1
      have hstep1 : 1 + (C₀ : ℝ) * (k : ℝ) ≤ (1 + (C₀ : ℝ) / α) * (1 + (k : ℝ) * α) := by
        have hmul : (C₀ : ℝ) / α * ((k : ℝ) * α) = (C₀ : ℝ) * (k : ℝ) := by
          field_simp [ne_of_gt hα_pos]
        have hpos1 : 0 ≤ (k : ℝ) * α := by positivity
        have hpos2 : 0 ≤ (C₀ : ℝ) / α := by positivity
        nlinarith
      have hpow_eq : ((N : ℝ) ^ δ) ^ k = ((N : ℝ) ^ k) ^ δ := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ δ) k, ← Real.rpow_mul (le_of_lt hN_pos),
          mul_comm, Real.rpow_mul (le_of_lt hN_pos), Real.rpow_natCast]
      have hpow_le : ((N : ℝ) ^ k) ^ δ ≤ (N : ℝ) ^ δ * (n : ℝ) ^ δ := by
        calc ((N : ℝ) ^ k) ^ δ
            ≤ ((N : ℝ) * (n : ℝ)) ^ δ :=
              Real.rpow_le_rpow (by positivity) hNk_real (le_of_lt hδ)
          _ = (N : ℝ) ^ δ * (n : ℝ) ^ δ :=
              Real.mul_rpow (le_of_lt hN_pos) (le_of_lt hn_pos)
      have hfac_nonneg : 0 ≤ 1 + (C₀ : ℝ) / α := by positivity
      calc 1 + (C₀ : ℝ) * (k : ℝ)
          ≤ (1 + (C₀ : ℝ) / α) * (1 + (k : ℝ) * α) := hstep1
        _ ≤ (1 + (C₀ : ℝ) / α) * (((N : ℝ) ^ δ) ^ k) :=
            mul_le_mul_of_nonneg_left hbern hfac_nonneg
        _ = (1 + (C₀ : ℝ) / α) * (((N : ℝ) ^ k) ^ δ) := by rw [hpow_eq]
        _ ≤ (1 + (C₀ : ℝ) / α) * ((N : ℝ) ^ δ * (n : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hpow_le hfac_nonneg
        _ = (1 + (C₀ : ℝ) / α) * (N : ℝ) ^ δ * (n : ℝ) ^ δ := by ring
    have hrpow_add : (n : ℝ) ^ (ω + δ) = (n : ℝ) ^ ω * (n : ℝ) ^ δ :=
      Real.rpow_add hn_pos ω δ
    calc (prog.length : ℝ)
        ≤ (1 + (C₀ : ℝ) * (k : ℝ)) * (R : ℝ) ^ k := hlen_real
      _ ≤ ((1 + (C₀ : ℝ) / α) * (N : ℝ) ^ δ * (n : ℝ) ^ δ) * ((R : ℝ) * (n : ℝ) ^ ω) :=
          mul_le_mul hlin_le hRk_le (by positivity) (by positivity)
      _ = c * ((n : ℝ) ^ ω * (n : ℝ) ^ δ) := by dsimp only [c]; ring
      _ = c * (n : ℝ) ^ (ω + δ) := by rw [hrpow_add]

end StrassenBridgeProof

theorem OMA.solution : OMA.R_wpc_omega_equals_two_R2_H2_R1.H2 :=
  StrassenBridgeProof.strassen_bridge
