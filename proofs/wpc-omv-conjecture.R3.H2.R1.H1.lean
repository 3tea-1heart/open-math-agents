import OMAReductions.R_wpc_omv_conjecture_R3_H2_R1

/-!
# Proof of `wpc-omv-conjecture.R3.H2.R1.H1`

Trace-based probe, output-write, and register-value accounting for online Word RAM
executions on the identity matrix and alternating streams with `n` flipped entries.
-/

namespace OMA.P_wpc_omv_conjecture_R3_H2_R1_H1

open OMA.S_wpc_omv_conjecture Finset

private def idMat (n : ℕ) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => decide (i = j)

private def altStream {n : ℕ} (A : Finset (Fin n × Fin n)) (i j : Fin n) : Bool :=
  let y := decide ((i.val + 1) % 2 = 1)
  if (i, j) ∈ A then !y else y

private lemma boolMatVec_idMat {n : ℕ} (v : Fin n → Bool) :
    boolMatVec (idMat n) v = v := by
  funext i
  unfold boolMatVec idMat
  cases hv : v i <;> simp [hv]

private def stepProbe (a : OnlineWordRAM) (n : ℕ) (st : State a.numRegs) : Finset (Fin n) :=
  if hpc : st.pc < a.progLen then
    match a.prog ⟨st.pc, hpc⟩ with
    | .readVec _ idx =>
      if hi : st.reg idx < n then {⟨st.reg idx, hi⟩} else ∅
    | _ => ∅
  else ∅

private def phaseProbed (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (rand : ℕ → Bool) :
    ℕ → State a.numRegs → Finset (Fin n)
  | 0, _ => ∅
  | budget + 1, st =>
    if st.halted then ∅
    else stepProbe a n st ∪ phaseProbed a w n M vOpt rand budget (step a w n M vOpt rand st)

private lemma step_noninterf (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (v v' : Fin n → Bool) (rand : ℕ → Bool) (st : State a.numRegs)
    (h : ∀ j ∈ stepProbe a n st, v j = v' j) :
    step a w n M (some v) rand st = step a w n M (some v') rand st := by
  unfold step
  by_cases hhalt : st.halted
  · simp [hhalt]
  · by_cases hpc : st.pc < a.progLen
    · simp only [hhalt, Bool.false_eq_true, ↓reduceIte, hpc, ↓reduceDIte]
      cases hinst : a.prog ⟨st.pc, hpc⟩
      all_goals try rfl
      case readVec dst idx =>
        by_cases hi : st.reg idx < n
        · have hj : ⟨st.reg idx, hi⟩ ∈ stepProbe a n st := by
            unfold stepProbe
            simp [hpc, hinst, hi]
          have hv := h ⟨st.reg idx, hi⟩ hj
          simp [hi, hv]
        · simp [hi]
    · simp [hhalt, hpc]

private lemma runPhase_noninterf (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (v v' : Fin n → Bool) (rand : ℕ → Bool) :
    ∀ (budget : ℕ) (st : State a.numRegs),
      (∀ j ∈ phaseProbed a w n M (some v) rand budget st, v j = v' j) →
      runPhase a w n M (some v) rand budget st = runPhase a w n M (some v') rand budget st
  | 0, _, _ => rfl
  | budget + 1, st, h => by
    unfold runPhase
    by_cases hhalt : st.halted
    · simp [hhalt]
    · simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
      have h1 : ∀ j ∈ stepProbe a n st, v j = v' j := by
        intro j hj
        apply h
        unfold phaseProbed
        simp [hhalt, hj]
      have hst : step a w n M (some v) rand st = step a w n M (some v') rand st :=
        step_noninterf a w n M v v' rand st h1
      rw [← hst]
      apply runPhase_noninterf a w n M v v' rand budget (step a w n M (some v) rand st)
      intro j hj
      apply h
      unfold phaseProbed
      simp [hhalt, hj]

private lemma reg_mem_insert {R : ℕ} {reg : Fin R → ℕ} {V : Finset ℕ}
    (hreg : ∀ r, reg r ∈ V) (dst : Fin R) (val : ℕ) :
    ∀ r, Function.update reg dst val r ∈ insert val V := by
  intro r
  by_cases hr : r = dst
  · subst hr
    simp
  · simp [Function.update_of_ne hr, hreg r]

private lemma reg_insert_exists {R : ℕ} {reg : Fin R → ℕ} {V : Finset ℕ}
    (hreg : ∀ r, reg r ∈ V) (dst : Fin R) (val : ℕ) :
    ∃ V' : Finset ℕ, V ⊆ V' ∧ #V' ≤ #V + 1 ∧ ∀ r, Function.update reg dst val r ∈ V' :=
  ⟨insert val V, subset_insert val V, card_insert_le val V, reg_mem_insert hreg dst val⟩

private lemma mod_bit_mem {V : Finset ℕ} (h0 : 0 ∈ V) (h1 : 1 ∈ V) (x m : ℕ) (hx : x ≤ 1) :
    x % m ∈ V := by
  have hle : x % m ≤ 1 := le_trans (Nat.mod_le x m) hx
  have h01 : x % m = 0 ∨ x % m = 1 := by omega
  rcases h01 with h | h <;> simp [h, h0, h1]

private lemma step_other_props (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (rand : ℕ → Bool) (st : State a.numRegs) (V : Finset ℕ)
    (hnh : st.halted = false) (hreg : ∀ r, st.reg r ∈ V)
    (hnotRV : ∀ (hpc : st.pc < a.progLen) dst idx, a.prog ⟨st.pc, hpc⟩ ≠ .readVec dst idx)
    (hnotWO : ∀ (hpc : st.pc < a.progLen) idx val, a.prog ⟨st.pc, hpc⟩ ≠ .writeOut idx val) :
    stepProbe a n st = ∅ ∧
    (step a w n M vOpt rand st).outBuf = st.outBuf ∧
    ∃ V' : Finset ℕ, V ⊆ V' ∧ #V' ≤ #V + 1 ∧ ∀ r, (step a w n M vOpt rand st).reg r ∈ V' := by
  by_cases hpc : st.pc < a.progLen
  · cases hinst : a.prog ⟨st.pc, hpc⟩
    case readVec dst idx => exact absurd hinst (hnotRV hpc dst idx)
    case writeOut idx val => exact absurd hinst (hnotWO hpc idx val)
    case store addr src =>
      refine ⟨by unfold stepProbe; simp [hpc, hinst], by unfold step; simp [hnh, hpc, hinst],
        V, Subset.rfl, by omega, by unfold step; simpa [hnh, hpc, hinst] using hreg⟩
    case jnz cond target =>
      refine ⟨by unfold stepProbe; simp [hpc, hinst], by unfold step; simp [hnh, hpc, hinst],
        V, Subset.rfl, by omega, by unfold step; simpa [hnh, hpc, hinst] using hreg⟩
    case halt =>
      refine ⟨by unfold stepProbe; simp [hpc, hinst], by unfold step; simp [hnh, hpc, hinst],
        V, Subset.rfl, by omega, by unfold step; simpa [hnh, hpc, hinst] using hreg⟩
    all_goals
      refine ⟨by unfold stepProbe; simp [hpc, hinst], by unfold step; simp [hnh, hpc, hinst], ?_⟩
      unfold step
      simp only [hnh, Bool.false_eq_true, ↓reduceIte, hpc, ↓reduceDIte, hinst]
      exact reg_insert_exists hreg _ _
  · refine ⟨by unfold stepProbe; simp [hpc], by unfold step; simp [hnh, hpc],
      V, Subset.rfl, by omega, by unfold step; simpa [hnh, hpc] using hreg⟩

private lemma runPhase_trace (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (rand : ℕ → Bool) :
    ∀ (budget : ℕ) (st : State a.numRegs) (V : Finset ℕ),
      0 ∈ V → 1 ∈ V → (∀ r : Fin a.numRegs, st.reg r ∈ V) →
      ∃ (W : Finset (Fin n)) (V_end : Finset ℕ) (other : ℕ),
        V ⊆ V_end ∧
        (∀ j : Fin n, (runPhase a w n M vOpt rand budget st).1.outBuf j.val ≠ st.outBuf j.val →
          j ∈ W) ∧
        (∀ j ∈ W, j.val ∈ V_end) ∧
        #V_end ≤ #V + other ∧
        #(phaseProbed a w n M vOpt rand budget st) + #W + other +
          (runPhase a w n M vOpt rand budget st).2 ≤ budget
  | 0, st, V, _, _, _ => by
    refine ⟨∅, V, 0, Subset.rfl, ?_, by simp, by omega, by simp [phaseProbed, runPhase]⟩
    intro j hj
    simp [runPhase] at hj
  | budget + 1, st, V, h0, h1, hreg => by
    by_cases hhalt : st.halted
    · refine ⟨∅, V, 0, Subset.rfl, ?_, by simp, by omega, by simp [phaseProbed, runPhase, hhalt]⟩
      intro j hj
      simp [runPhase, hhalt] at hj
    · have hnh : st.halted = false := by cases h : st.halted <;> simp_all
      set st' := step a w n M vOpt rand st with hst'_def
      have hrun : runPhase a w n M vOpt rand (budget + 1) st =
          runPhase a w n M vOpt rand budget st' := by
        simp [runPhase, hnh, hst'_def]
      have hprob : phaseProbed a w n M vOpt rand (budget + 1) st =
          stepProbe a n st ∪ phaseProbed a w n M vOpt rand budget st' := by
        simp [phaseProbed, hnh, hst'_def]
      by_cases hRV : ∃ (hpc : st.pc < a.progLen), ∃ dst idx, a.prog ⟨st.pc, hpc⟩ = .readVec dst idx
      · obtain ⟨hpc, dst, idx, hinst⟩ := hRV
        have hout' : st'.outBuf = st.outBuf := by
          simp [hst'_def, step, hnh, hpc, hinst]
        have hreg' : ∀ r : Fin a.numRegs, st'.reg r ∈ V := by
          intro r
          have hval : ∃ x : ℕ, x ≤ 1 ∧ st'.reg = Function.update st.reg dst (x % 2 ^ w) := by
            cases vOpt with
            | none => exact ⟨0, by omega, by simp [hst'_def, step, hnh, hpc, hinst]⟩
            | some v =>
              by_cases hi : st.reg idx < n
              · cases hv : v ⟨st.reg idx, hi⟩
                · exact ⟨0, by omega, by simp [hst'_def, step, hnh, hpc, hinst, hi, hv]⟩
                · exact ⟨1, by omega, by simp [hst'_def, step, hnh, hpc, hinst, hi, hv]⟩
              · exact ⟨0, by omega, by simp [hst'_def, step, hnh, hpc, hinst, hi]⟩
          obtain ⟨x, hx, hru⟩ := hval
          rw [hru]
          by_cases hr : r = dst
          · subst hr
            simp [mod_bit_mem h0 h1 x (2 ^ w) hx]
          · simp [Function.update_of_ne hr, hreg r]
        obtain ⟨W, V_end, other, hsub, hchg, hWV, hVcard, hstep⟩ :=
          runPhase_trace a w n M vOpt rand budget st' V h0 h1 hreg'
        have hsp : #(stepProbe a n st) ≤ 1 := by
          unfold stepProbe
          simp only [hpc, ↓reduceDIte, hinst]
          split_ifs <;> simp
        refine ⟨W, V_end, other, hsub, ?_, hWV, hVcard, ?_⟩
        · intro j hj
          rw [hrun, ← hout'] at hj
          exact hchg j hj
        · rw [hrun, hprob]
          have hu := card_union_le (stepProbe a n st) (phaseProbed a w n M vOpt rand budget st')
          omega
      · by_cases hWO : ∃ (hpc : st.pc < a.progLen), ∃ idx val,
            a.prog ⟨st.pc, hpc⟩ = .writeOut idx val
        · obtain ⟨hpc, idx, val, hinst⟩ := hWO
          have hreg' : ∀ r : Fin a.numRegs, st'.reg r ∈ V := by
            intro r
            have : st'.reg = st.reg := by simp [hst'_def, step, hnh, hpc, hinst]
            rw [this]
            exact hreg r
          have hsp : stepProbe a n st = ∅ := by
            unfold stepProbe
            simp [hpc, hinst]
          have hout' : st'.outBuf = Function.update st.outBuf (st.reg idx) (st.reg val ≠ 0) := by
            simp [hst'_def, step, hnh, hpc, hinst]
          obtain ⟨W', V_end, other, hsub, hchg, hWV, hVcard, hstep⟩ :=
            runPhase_trace a w n M vOpt rand budget st' V h0 h1 hreg'
          let W : Finset (Fin n) :=
            if hi : st.reg idx < n then insert ⟨st.reg idx, hi⟩ W' else W'
          refine ⟨W, V_end, other, hsub, ?_, ?_, hVcard, ?_⟩
          · intro j hj
            rw [hrun] at hj
            by_cases hjeq : (runPhase a w n M vOpt rand budget st').1.outBuf j.val =
                st'.outBuf j.val
            · have hdiff : st'.outBuf j.val ≠ st.outBuf j.val := by
                rw [← hjeq]
                exact hj
              have hjidx : j.val = st.reg idx := by
                by_contra hne
                rw [hout', Function.update_of_ne hne] at hdiff
                exact hdiff rfl
              have hi : st.reg idx < n := by rw [← hjidx]; exact j.isLt
              have hjeq' : j = ⟨st.reg idx, hi⟩ := Fin.ext hjidx
              simp [W, hi, hjeq']
            · have hjW' : j ∈ W' := hchg j hjeq
              by_cases hi : st.reg idx < n
              · simp [W, hi, hjW']
              · simp [W, hi, hjW']
          · intro j hj
            by_cases hi : st.reg idx < n
            · simp only [W, hi, ↓reduceDIte, mem_insert] at hj
              rcases hj with rfl | hjW'
              · exact hsub (hreg idx)
              · exact hWV j hjW'
            · simp only [W, hi, ↓reduceDIte] at hj
              exact hWV j hj
          · rw [hrun, hprob, hsp, empty_union]
            have hWcard : #W ≤ #W' + 1 := by
              by_cases hi : st.reg idx < n
              · simp only [W, hi, ↓reduceDIte]
                exact card_insert_le _ W'
              · simp only [W, hi, ↓reduceDIte]
                omega
            omega
        · have hnotRV : ∀ (hpc : st.pc < a.progLen) dst idx,
              a.prog ⟨st.pc, hpc⟩ ≠ .readVec dst idx := by
            intro hpc dst idx h
            exact hRV ⟨hpc, dst, idx, h⟩
          have hnotWO : ∀ (hpc : st.pc < a.progLen) idx val,
              a.prog ⟨st.pc, hpc⟩ ≠ .writeOut idx val := by
            intro hpc idx val h
            exact hWO ⟨hpc, idx, val, h⟩
          obtain ⟨hsp, hout', V', hVV', hV'card, hreg'⟩ :=
            step_other_props a w n M vOpt rand st V hnh hreg hnotRV hnotWO
          obtain ⟨W, V_end, other', hsub', hchg, hWV, hVcard, hstep⟩ :=
            runPhase_trace a w n M vOpt rand budget st' V' (hVV' h0) (hVV' h1) hreg'
          refine ⟨W, V_end, other' + 1, hVV'.trans hsub', ?_, hWV, by omega, ?_⟩
          · intro j hj
            rw [hrun, ← hout'] at hj
            exact hchg j hj
          · rw [hrun, hprob, hsp, empty_union]
            omega

private lemma runPhase_bound (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vOpt : Option (Fin n → Bool)) (rand : ℕ → Bool)
    (budget : ℕ) (st : State a.numRegs) (V : Finset ℕ)
    (h0 : 0 ∈ V) (h1 : 1 ∈ V) (hreg : ∀ r : Fin a.numRegs, st.reg r ∈ V) :
    ∃ W : Finset (Fin n),
      (∀ j : Fin n, (runPhase a w n M vOpt rand budget st).1.outBuf j.val ≠ st.outBuf j.val →
        j ∈ W) ∧
      #(phaseProbed a w n M vOpt rand budget st) + 2 * #W +
        (runPhase a w n M vOpt rand budget st).2 ≤ budget + #V := by
  obtain ⟨W, V_end, other, _, hchg, hWV, hVcard, hstep⟩ :=
    runPhase_trace a w n M vOpt rand budget st V h0 h1 hreg
  have himg_sub : W.image Fin.val ⊆ V_end := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hWV j hj
  have hWle : #W ≤ #V_end := by
    rw [← card_image_of_injective W Fin.val_injective]
    exact card_le_card himg_sub
  exact ⟨W, hchg, by omega⟩

private def decodeRounds (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vs : Fin n → Fin n → Bool) (rand : ℕ → Bool) :
    (k : ℕ) → k ≤ n → State a.numRegs → ℕ → Finset (Fin n × Fin n)
  | 0, _, _, _ => ∅
  | k + 1, hk, st, budget =>
    let r : Fin n := ⟨n - (k + 1), by omega⟩
    let stStart : State a.numRegs := { st with pc := a.roundEntry, halted := false }
    let (stEnd, rem) := runPhase a w n M (some (vs r)) rand budget stStart
    let roundSet : Finset (Fin n × Fin n) :=
      (Finset.univ.filter fun j : Fin n =>
        stEnd.outBuf j.val ≠ decide ((r.val + 1) % 2 = 1)).image (fun j => (r, j))
    roundSet ∪ decodeRounds a w n M vs rand k (by omega) stEnd rem

private def probedRounds (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vs : Fin n → Fin n → Bool) (rand : ℕ → Bool) :
    (k : ℕ) → k ≤ n → State a.numRegs → ℕ → Finset (Fin n × Fin n)
  | 0, _, _, _ => ∅
  | k + 1, hk, st, budget =>
    let r : Fin n := ⟨n - (k + 1), by omega⟩
    let stStart : State a.numRegs := { st with pc := a.roundEntry, halted := false }
    let (stEnd, rem) := runPhase a w n M (some (vs r)) rand budget stStart
    let qRound : Finset (Fin n × Fin n) :=
      (phaseProbed a w n M (some (vs r)) rand budget stStart).image (fun j => (r, j))
    qRound ∪ probedRounds a w n M vs rand k (by omega) stEnd rem

private lemma decodeRounds_noninterf (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (vs vs' : Fin n → Fin n → Bool) (rand : ℕ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (st : State a.numRegs) (budget : ℕ),
      (∀ p ∈ probedRounds a w n M vs rand k hk st budget, vs p.1 p.2 = vs' p.1 p.2) →
      decodeRounds a w n M vs' rand k hk st budget =
        decodeRounds a w n M vs rand k hk st budget
  | 0, _, _, _, _ => rfl
  | k + 1, hk, st, budget, h => by
    unfold decodeRounds
    dsimp only
    let r : Fin n := ⟨n - (k + 1), by omega⟩
    let stStart : State a.numRegs := { st with pc := a.roundEntry, halted := false }
    have hround : ∀ j ∈ phaseProbed a w n M (some (vs r)) rand budget stStart,
        vs r j = vs' r j := by
      intro j hj
      apply h (r, j)
      unfold probedRounds
      exact mem_union_left _ (mem_image.mpr ⟨j, hj, rfl⟩)
    have hphase : runPhase a w n M (some (vs r)) rand budget stStart =
        runPhase a w n M (some (vs' r)) rand budget stStart :=
      runPhase_noninterf a w n M (vs r) (vs' r) rand budget stStart hround
    rw [← hphase]
    congr 1
    apply decodeRounds_noninterf a w n M vs vs' rand k (by omega)
    intro p hp
    apply h p
    unfold probedRounds
    exact mem_union_right _ hp

private lemma decodeRounds_eq_filter (a : OnlineWordRAM) (w n : ℕ)
    (A : Finset (Fin n × Fin n)) (rand : ℕ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (st : State a.numRegs) (budget : ℕ),
      runRounds a w n (idMat n) (altStream A) rand k hk st budget = true →
      decodeRounds a w n (idMat n) (altStream A) rand k hk st budget =
        A.filter (fun p => n - k ≤ p.1.val)
  | 0, _, _, _, _ => by
    ext p
    simp [decodeRounds]
  | k + 1, hk, st, budget, hok => by
    unfold runRounds at hok
    dsimp only at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hok
    obtain ⟨⟨_, hout⟩, htail⟩ := hok
    rw [boolMatVec_idMat] at hout
    unfold decodeRounds
    dsimp only
    rw [decodeRounds_eq_filter a w n A rand k (by omega) _ _ htail]
    ext ⟨i, j⟩
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨j', hj', hpair⟩ | ⟨hA, hge⟩)
      · cases hpair
        have hval := congrFun hout j
        rw [hval] at hj'
        unfold altStream at hj'
        by_cases hmem : (⟨n - (k + 1), by omega⟩, j) ∈ A
        · exact ⟨hmem, le_rfl⟩
        · simp [hmem] at hj'
      · exact ⟨hA, by omega⟩
    · rintro ⟨hA, hge⟩
      by_cases heq : i.val = n - (k + 1)
      · left
        refine ⟨j, ?_, Prod.ext (Fin.ext heq.symm) rfl⟩
        have hval := congrFun hout j
        rw [hval]
        unfold altStream
        have hi_eq : (⟨n - (k + 1), by omega⟩ : Fin n) = i := Fin.ext heq.symm
        have hmem : (⟨n - (k + 1), by omega⟩, j) ∈ A := by rwa [hi_eq]
        simp [hmem]
      · right
        exact ⟨hA, by omega⟩

private lemma card_row_eq {n : ℕ} (A : Finset (Fin n × Fin n)) (r : Fin n) :
    #(Finset.univ.filter fun j : Fin n => (r, j) ∈ A) =
      #(A.filter fun p : Fin n × Fin n => p.1.val = r.val) := by
  refine Finset.card_bij (fun j _ => (r, j)) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨hj, trivial⟩
  · intro j1 _ j2 _ h
    exact (Prod.mk.inj h).2
  · intro ⟨i, j⟩ hp
    simp only [mem_filter] at hp
    have hir : i = r := Fin.ext hp.2
    subst hir
    exact ⟨j, by simp [hp.1], rfl⟩

private lemma card_filter_step_ge {n : ℕ} (A : Finset (Fin n × Fin n)) {k : ℕ} (hk : k + 1 ≤ n) :
    #(A.filter fun p : Fin n × Fin n => p.1.val = n - (k + 1)) +
      #(A.filter fun p : Fin n × Fin n => n - k ≤ p.1.val) =
      #(A.filter fun p : Fin n × Fin n => n - (k + 1) ≤ p.1.val) := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hA, h1⟩ | ⟨hA, h2⟩) <;> exact ⟨hA, by omega⟩
    · rintro ⟨hA, hle⟩
      by_cases h1 : p.1.val = n - (k + 1)
      · exact Or.inl ⟨hA, h1⟩
      · exact Or.inr ⟨hA, by omega⟩
  · rw [disjoint_left]
    intro p h1 h2
    simp only [mem_filter] at h1 h2
    omega

private lemma card_filter_step_lt {n : ℕ} (A : Finset (Fin n × Fin n)) {k : ℕ}
    (hkpos : 0 < k) (hk : k + 1 ≤ n) :
    #(A.filter fun p : Fin n × Fin n => p.1.val = n - (k + 1)) +
      #(A.filter fun p : Fin n × Fin n => n - k ≤ p.1.val ∧ p.1.val + 1 < n) =
      #(A.filter fun p : Fin n × Fin n => n - (k + 1) ≤ p.1.val ∧ p.1.val + 1 < n) := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hA, h1⟩ | ⟨hA, h2, h3⟩)
      · exact ⟨hA, by omega, by omega⟩
      · exact ⟨hA, by omega, h3⟩
    · rintro ⟨hA, hle, hlt⟩
      by_cases h1 : p.1.val = n - (k + 1)
      · exact Or.inl ⟨hA, h1⟩
      · exact Or.inr ⟨hA, by omega, hlt⟩
  · rw [disjoint_left]
    intro p h1 h2
    simp only [mem_filter] at h1 h2
    omega

private lemma probedRounds_bound (a : OnlineWordRAM) (w n : ℕ)
    (A : Finset (Fin n × Fin n)) (rand : ℕ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (st : State a.numRegs) (budget : ℕ) (prevBad : Finset (Fin n)),
      runRounds a w n (idMat n) (altStream A) rand k hk st budget = true →
      (∀ j : Fin n, j ∉ prevBad → st.outBuf j.val ≠ decide (((n - k) + 1) % 2 = 1)) →
      #(probedRounds a w n (idMat n) (altStream A) rand k hk st budget) + 2 * k * n ≤
        budget + k * (a.numRegs + 2) +
        (if k = 0 then 0 else 2 * #prevBad) +
        2 * #(A.filter fun p : Fin n × Fin n => n - k ≤ p.1.val) +
        2 * #(A.filter fun p : Fin n × Fin n => n - k ≤ p.1.val ∧ p.1.val + 1 < n)
  | 0, _, _, _, _, _, _ => by
    simp [probedRounds]
  | k + 1, hk, st, budget, prevBad, hok, hprev => by
    unfold runRounds at hok
    dsimp only at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hok
    obtain ⟨⟨_, hout⟩, htail⟩ := hok
    rw [boolMatVec_idMat] at hout
    let r : Fin n := ⟨n - (k + 1), by omega⟩
    let stStart : State a.numRegs := { st with pc := a.roundEntry, halted := false }
    let V : Finset ℕ := insert 0 (insert 1 (Finset.univ.image stStart.reg))
    have hVcard : #V ≤ a.numRegs + 2 := by
      have h1 : #V ≤ #(insert 1 (Finset.univ.image stStart.reg)) + 1 := card_insert_le _ _
      have h2 : #(insert 1 (Finset.univ.image stStart.reg)) ≤
          #(Finset.univ.image stStart.reg) + 1 := card_insert_le _ _
      have h3 : #(Finset.univ.image stStart.reg) ≤ a.numRegs := by
        simpa [card_univ, Fintype.card_fin] using card_image_le (f := stStart.reg) (s := Finset.univ)
      omega
    have h0V : 0 ∈ V := by simp [V]
    have h1V : 1 ∈ V := by simp [V]
    have hregV : ∀ regIdx : Fin a.numRegs, stStart.reg regIdx ∈ V := by
      intro regIdx
      simp [V]
    obtain ⟨W, hchg, hphase⟩ :=
      runPhase_bound a w n (idMat n) (some (altStream A r)) rand budget stStart V h0V h1V hregV
    let Ar : Finset (Fin n) := Finset.univ.filter fun j : Fin n => (r, j) ∈ A
    have hcover : (Finset.univ : Finset (Fin n)) ⊆ W ∪ prevBad ∪ Ar := by
      intro j _
      by_cases hpb : j ∈ prevBad
      · exact mem_union_left _ (mem_union_right _ hpb)
      · by_cases hAr : j ∈ Ar
        · exact mem_union_right _ hAr
        · apply mem_union_left
          apply mem_union_left
          apply hchg j
          have hval := congrFun hout j
          have hnotA : (⟨n - (k + 1), by omega⟩, j) ∉ A := by
            simpa [Ar, r] using hAr
          have hend : (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).1.outBuf
              j.val = decide ((r.val + 1) % 2 = 1) := by
            rw [hval]
            simp [altStream, r, hnotA]
          rw [hend]
          have hst : stStart.outBuf j.val ≠ decide ((r.val + 1) % 2 = 1) := hprev j hpb
          exact hst.symm
    have hnle : n ≤ #W + #prevBad + #Ar := by
      have hcu : #(Finset.univ : Finset (Fin n)) ≤ #(W ∪ prevBad ∪ Ar) := card_le_card hcover
      rw [card_univ, Fintype.card_fin] at hcu
      have hu1 := card_union_le (W ∪ prevBad) Ar
      have hu2 := card_union_le W prevBad
      omega
    have hAr_eq : #Ar = #(A.filter fun p : Fin n × Fin n => p.1.val = n - (k + 1)) :=
      card_row_eq A r
    have hQcard : #(probedRounds a w n (idMat n) (altStream A) rand (k + 1) hk st budget) ≤
        #(phaseProbed a w n (idMat n) (some (altStream A r)) rand budget stStart) +
        #(probedRounds a w n (idMat n) (altStream A) rand k (by omega)
          (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).1
          (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).2) := by
      rw [probedRounds]
      dsimp only
      refine (card_union_le _ _).trans ?_
      exact Nat.add_le_add card_image_le le_rfl
    have hnext_prev : ∀ j : Fin n, j ∉ Ar →
        (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).1.outBuf j.val ≠
          decide (((n - k) + 1) % 2 = 1) := by
      intro j hj
      have hval := congrFun hout j
      have hnotA : (⟨n - (k + 1), by omega⟩, j) ∉ A := by simpa [Ar, r] using hj
      rw [hval]
      simp only [altStream, hnotA, ↓reduceIte]
      have hparity : (n - (k + 1) + 1) % 2 ≠ ((n - k) + 1) % 2 := by omega
      intro hdec
      have hiff : ((n - (k + 1) + 1) % 2 = 1) ↔ (((n - k) + 1) % 2 = 1) := by
        simpa [decide_eq_decide] using hdec
      omega
    have hIH := probedRounds_bound a w n A rand k (by omega)
      (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).1
      (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).2
      Ar htail hnext_prev
    have hstep_ge := card_filter_step_ge A hk
    by_cases hk0 : k = 0
    · subst hk0
      have hQ0 : #(probedRounds a w n (idMat n) (altStream A) rand 0 (by omega)
          (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).1
          (runPhase a w n (idMat n) (some (altStream A r)) rand budget stStart).2) = 0 := by
        simp [probedRounds]
      have hlt0 : #(A.filter fun p : Fin n × Fin n => n - 1 ≤ p.1.val ∧ p.1.val + 1 < n) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p _
        omega
      have hge0 : #(A.filter fun p : Fin n × Fin n => n - 0 ≤ p.1.val) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p _
        omega
      simp only [Nat.zero_add, one_ne_zero, ↓reduceIte, Nat.mul_zero, zero_mul, Nat.add_zero] at hQcard hAr_eq hstep_ge hIH ⊢
      omega
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hstep_lt := card_filter_step_lt A hkpos hk
      simp only [hk0, ↓reduceIte] at hIH
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hmul1 : 2 * (k + 1) * n = 2 * k * n + 2 * n := by ring
      have hmul2 : (k + 1) * (a.numRegs + 2) = k * (a.numRegs + 2) + (a.numRegs + 2) := by ring
      omega

end OMA.P_wpc_omv_conjecture_R3_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R3_H2_R1.H1 := by
  intro a n b r
  open OMA.S_wpc_omv_conjecture OMA.P_wpc_omv_conjecture_R3_H2_R1_H1 Finset in
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => ∅, ?_⟩
    intro A _ _
    exact ⟨∅, by simp, fun x _ => Fin.elim0 x.1⟩
  · let w := a.wordMult * (Nat.log2 n + 1)
    let rand : ℕ → Bool := fun k => if hk : k < b then r ⟨k, hk⟩ else false
    let prep := runPhase a w n (idMat n) none rand b (initState a w n)
    let decode : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) :=
      fun B => decodeRounds a w n (idMat n) (altStream B) rand n le_rfl prep.1 prep.2
    refine ⟨decode, ?_⟩
    intro A hAcard hsuc
    unfold OMA.S_wpc_omv_conjecture.succeeds at hsuc
    dsimp only at hsuc
    rw [Bool.and_eq_true] at hsuc
    obtain ⟨_, hrounds⟩ := hsuc
    let V_prep : Finset ℕ := {0, 1, n % 2 ^ w}
    have hVprep_card : #V_prep ≤ 3 := by
      have h1 : #V_prep ≤ #({1, n % 2 ^ w} : Finset ℕ) + 1 := card_insert_le _ _
      have h2 : #({1, n % 2 ^ w} : Finset ℕ) ≤ #({n % 2 ^ w} : Finset ℕ) + 1 := card_insert_le _ _
      simp only [card_singleton] at h2
      omega
    have hreg_prep : ∀ regIdx : Fin a.numRegs, (initState a w n).reg regIdx ∈ V_prep := by
      intro regIdx
      unfold initState
      dsimp only
      by_cases hr : regIdx = ⟨0, a.numRegs_pos⟩
      · subst hr
        simp [V_prep]
      · simp [Function.update_of_ne hr, V_prep]
    obtain ⟨W_prep, hchg_prep, hbound_prep⟩ :=
      runPhase_bound a w n (idMat n) none rand b (initState a w n) V_prep
        (by simp [V_prep]) (by simp [V_prep]) hreg_prep
    let Q : Finset (Fin n × Fin n) :=
      probedRounds a w n (idMat n) (altStream A) rand n le_rfl prep.1 prep.2
    refine ⟨Q, ?_, ?_⟩
    · have hprev0 : ∀ j : Fin n, j ∉ W_prep →
          prep.1.outBuf j.val ≠ decide (((n - n) + 1) % 2 = 1) := by
        intro j hj
        have hfalse : prep.1.outBuf j.val = false := by
          by_contra hne
          exact hj (hchg_prep j hne)
        rw [hfalse]
        simp
      have hrb := probedRounds_bound a w n A rand n le_rfl prep.1 prep.2 W_prep hrounds hprev0
      have hge_all : #(A.filter fun p : Fin n × Fin n => n - n ≤ p.1.val) = n := by
        have : (A.filter fun p : Fin n × Fin n => n - n ≤ p.1.val) = A := by
          ext p
          simp
        rw [this, hAcard]
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn
      simp only [hn0, ↓reduceIte] at hrb
      have hprep2 : prep.2 = (runPhase a w n (idMat n) none rand b (initState a w n)).2 := rfl
      have hQdef : #Q = #(probedRounds a w n (idMat n) (altStream A) rand n le_rfl prep.1 prep.2) :=
        rfl
      have hsq : 2 * n ^ 2 = 2 * n * n := by ring
      by_cases hn1 : n = 1
      · subst hn1
        have hlt1 : #(A.filter fun p : Fin 1 × Fin 1 => 1 - 1 ≤ p.1.val ∧ p.1.val + 1 < 1) = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro p _
          omega
        omega
      · have hlt_le : #(A.filter fun p : Fin n × Fin n => n - n ≤ p.1.val ∧ p.1.val + 1 < n) ≤ n :=
          (card_filter_le _ _).trans_eq hAcard
        have hmul_rhs : n * (a.numRegs + 8) = n * (a.numRegs + 2) + 6 * n := by ring
        omega
    · intro x hxQ
      have hagree : ∀ p ∈ Q, altStream A p.1 p.2 = altStream (insert x A) p.1 p.2 := by
        intro p hpQ
        have hne : p ≠ x := fun h => hxQ (h ▸ hpQ)
        simp [altStream, mem_insert, hne]
      have hdec_eq : decode (insert x A) = decode A :=
        decodeRounds_noninterf a w n (idMat n) (altStream A) (altStream (insert x A))
          rand n le_rfl prep.1 prep.2 hagree
      rw [hdec_eq]
      have hdecA := decodeRounds_eq_filter a w n A rand n le_rfl prep.1 prep.2 hrounds
      have hfilt : (A.filter fun p : Fin n × Fin n => n - n ≤ p.1.val) = A := by
        ext p
        simp
      exact hdecA.trans hfilt
