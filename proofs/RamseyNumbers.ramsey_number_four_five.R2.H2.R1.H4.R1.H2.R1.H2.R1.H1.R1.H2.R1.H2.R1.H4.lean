import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4`.
Each cube in `bin4` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
each verified independently in the Lean kernel using an 8-ary `OTree` resolution checker.
-/

namespace R45Leaf

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

private def resStep (p1 n1 p2 n2 : Nat) : Nat × Nat :=
  let d1 := Nat.land p1 n2
  let d2 := Nat.land n1 p2
  match Nat.beq d2 0 with
  | true =>
    match Nat.beq d1 0 with
    | false =>
      match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
      | false => (p1, n1)
    | true => (p1, n1)
  | false =>
    match Nat.beq d1 0 with
    | true =>
      match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
      | false => (p1, n1)
    | false => (p1, n1)

private theorem resStep_sound {a : Nat → Bool} {p1 n1 p2 n2 : Nat}
    (h1 : validCl a (p1, n1)) (h2 : validCl a (p2, n2)) :
    validCl a (resStep p1 n1 p2 n2) := by
  unfold resStep
  dsimp only
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => exact h1
    | false =>
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => exact h1
      | true =>
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => exact h1
    | true =>
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => exact h1
      | true =>
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive OTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OTree α)

private def OTree.mkD {α : Type} (a : α) : Nat → OTree α
  | 0 => .leaf a
  | d + 1 => let s := OTree.mkD a d; .node s s s s s s s s

private def OTree.get {α : Type} : OTree α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => c0.get k'
    | 1 => c1.get k'
    | 2 => c2.get k'
    | 3 => c3.get k'
    | 4 => c4.get k'
    | 5 => c5.get k'
    | 6 => c6.get k'
    | _ => c7.get k'

private def OTree.set {α : Type} : OTree α → Nat → α → OTree α
  | .leaf _, _, x => .leaf x
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k, x =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => .node (c0.set k' x) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set k' x) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set k' x) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set k' x) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set k' x) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set k' x) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set k' x) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set k' x)

private def OTree.All {α : Type} (P : α → Prop) : OTree α → Prop
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧ c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

private lemma OTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (OTree.mkD a d).All P
  | 0 => ha
  | d + 1 =>
    let h := OTree.all_mkD ha d
    ⟨h, h, h, h, h, h, h, h⟩

private lemma OTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k => by
    unfold OTree.get
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact c0.get_all h0 _
    | 1 => exact c1.get_all h1 _
    | 2 => exact c2.get_all h2 _
    | 3 => exact c3.get_all h3 _
    | 4 => exact c4.get_all h4 _
    | 5 => exact c5.get_all h5 _
    | 6 => exact c6.get_all h6 _
    | _ + 7 => exact c7.get_all h7 _

private lemma OTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k, x, hx => by
    unfold OTree.set
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact ⟨c0.set_all h0 _ _ hx, h1, h2, h3, h4, h5, h6, h7⟩
    | 1 => exact ⟨h0, c1.set_all h1 _ _ hx, h2, h3, h4, h5, h6, h7⟩
    | 2 => exact ⟨h0, h1, c2.set_all h2 _ _ hx, h3, h4, h5, h6, h7⟩
    | 3 => exact ⟨h0, h1, h2, c3.set_all h3 _ _ hx, h4, h5, h6, h7⟩
    | 4 => exact ⟨h0, h1, h2, h3, c4.set_all h4 _ _ hx, h5, h6, h7⟩
    | 5 => exact ⟨h0, h1, h2, h3, h4, c5.set_all h5 _ _ hx, h6, h7⟩
    | 6 => exact ⟨h0, h1, h2, h3, h4, h5, c6.set_all h6 _ _ hx, h7⟩
    | _ + 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, c7.set_all h7 _ _ hx⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.mod m 2) 0 with
    | true => filterMaskAux (Nat.div m 2) cs acc
    | false => filterMaskAux (Nat.div m 2) cs (c :: acc)

private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.mod m 2) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def loadTreeAux {α : Type} : OTree α → Nat → List α → OTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : OTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (OTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (OTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : OTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (OTree.mkD c0 depth) 0
      (OTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private def runChain (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (p n : Nat) : Nat → ((Nat × Nat) × Nat × Nat × List Nat)
  | 0 => ((p, n), cur, rem, chunks)
  | f + 1 =>
    match rem with
    | 0 =>
      match chunks with
      | [] => ((p, n), 0, 0, [])
      | w :: ws =>
        match Nat.mod w radix with
        | 0 => ((p, n), Nat.div w radix, perChunkM1, ws)
        | sl + 1 =>
          let q := t.get sl
          let r := resStep p n q.1 q.2
          runChain radix perChunkM1 t (Nat.div w radix) perChunkM1 ws r.1 r.2 f
    | r' + 1 =>
      match Nat.mod cur radix with
      | 0 => ((p, n), Nat.div cur radix, r', chunks)
      | sl + 1 =>
        let q := t.get sl
        let r := resStep p n q.1 q.2
        runChain radix perChunkM1 t (Nat.div cur radix) r' chunks r.1 r.2 f

private lemma runChain_sound {a : Nat → Bool} {radix perChunkM1 : Nat}
    {t : OTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel cur rem chunks p n, validCl a (p, n) →
      validCl a (runChain radix perChunkM1 t cur rem chunks p n fuel).1
  | 0, _, _, _, _, _, hacc => hacc
  | f + 1, cur, rem, chunks, p, n, hacc => by
    unfold runChain
    cases rem with
    | zero =>
      cases chunks with
      | nil => exact hacc
      | cons w ws =>
        dsimp only
        cases htok : Nat.mod w radix with
        | zero => exact hacc
        | succ sl =>
          exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))
    | succ r' =>
      dsimp only
      cases htok : Nat.mod cur radix with
      | zero => exact hacc
      | succ sl =>
        exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))

private def runSteps (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (steps chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    let (dstTok, cur1, rem1, ch1) :=
      match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)
    match dstTok with
    | 0 => false
    | dst + 1 =>
      let (firstTok, cur2, rem2, ch2) :=
        match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)
      match firstTok with
      | 0 => false
      | h0 + 1 =>
        let q0 := t.get h0
        let res := runChain radix perChunkM1 t cur2 rem2 ch2 q0.1 q0.2 chainFuel
        let (p, n) := res.1
        match Nat.beq p 0, Nat.beq n 0 with
        | true, true => true
        | _, _ =>
          let (cur3, rem3, ch3) := res.2
          runSteps radix perChunkM1 (t.set dst (p, n)) cur3 rem3 ch3 s chainFuel

private theorem runSteps_sound {a : Nat → Bool} {radix perChunkM1 : Nat} :
    ∀ steps t cur rem chunks cf, t.All (validCl a) →
      runSteps radix perChunkM1 t cur rem chunks steps cf = true → False
  | 0, _, _, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, cur, rem, chunks, cf, ht, h => by
    unfold runSteps at h
    dsimp only at h
    generalize hst1 : (match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)) = p1 at h
    rcases p1 with ⟨dstTok, cur1, rem1, ch1⟩
    cases dstTok with
    | zero => cases h
    | succ dst =>
      dsimp only at h
      generalize hst2 : (match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)) = p2 at h
      rcases p2 with ⟨firstTok, cur2, rem2, ch2⟩
      cases firstTok with
      | zero => cases h
      | succ h0 =>
        dsimp only at h
        have hcl : validCl a (runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf).1 :=
          runChain_sound ht cf cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 (t.get_all ht h0)
        generalize hres : runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf = res at h hcl
        rcases res with ⟨⟨p, n⟩, cur3, rem3, ch3⟩
        dsimp only at h hcl
        cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
          have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
          obtain ⟨v, hv⟩ := hcl.2
          rw [hc1, hc2] at hv
          simp at hv

private def checkRef (depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps (Nat.add tokMask 1) perChunkM1 t 0 0 chunks steps chainFuel

private theorem checkRef_sound {depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth _tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t 0 0 chunks chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma testBit_bit_local (v : Nat) : (Nat.shiftLeft 1 v).testBit v = true := by
  change (1 <<< v).testBit v = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

private lemma validCl_pos_unit (a : Nat → Bool) (v : Nat) (hv : a v = true) :
    validCl a (Nat.shiftLeft 1 v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨testBit_bit_local v, hv⟩⟩

private lemma validCl_neg_unit (a : Nat → Bool) (v : Nat) (hv : a v = false) :
    validCl a (0, Nat.shiftLeft 1 v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨testBit_bit_local v, hv⟩⟩

private lemma split_var {F : List (Nat × Nat)} {a : Nat → Bool} (v : Nat)
    (hT : (∀ cl ∈ (Nat.shiftLeft 1 v, 0) :: F, validCl a cl) → False)
    (hF : (∀ cl ∈ (0, Nat.shiftLeft 1 v) :: F, validCl a cl) → False)
    (h : ∀ cl ∈ F, validCl a cl) : False := by
  cases hav : a v with
  | true =>
    exact hT (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_pos_unit a v hav
      · exact h cl hmem)
  | false =>
    exact hF (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_neg_unit a v hav
      · exact h cl hmem)

private theorem refute_via_eq {F1 F2 : List (Nat × Nat)} {a : Nat → Bool}
    (heq : F1 = F2) (href : (∀ cl ∈ F2, validCl a cl) → False)
    (h1 : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False :=
  href (heq ▸ h1)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def wAdjB7 (w i j : Nat) : Bool :=
  if i == j then false else let a := min i j; let b := max i j; w.testBit (b * (b - 1) / 2 + a)

private def xEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && wAdjB7 w a b then some (a, b) else none

private def xNonEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && !wAdjB7 w a b then some (a, b) else none

private def xInd3 (w : Nat) : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b =>
    if a < b && !wAdjB7 w a b then (List.range 7).filterMap fun c =>
      if b < c && !wAdjB7 w a c && !wAdjB7 w b c then some (a, b, c) else none
    else []

private def yEdges : List (Nat × Nat) :=
  [(0,1),(0,4),(1,7),(2,3),(2,5),(3,6),(4,5),(4,6),(5,7),(6,7)]
private def yNonEdges : List (Nat × Nat) :=
  [(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,6),(2,7),(3,4),(3,5),(3,7),(4,7),(5,6)]
private def yInd3 : List (Nat × Nat × Nat) :=
  [(0,2,6),(0,2,7),(0,3,5),(0,3,7),(0,5,6),(1,2,4),(1,2,6),(1,3,4),(1,3,5),(1,5,6),(2,4,7),(3,4,7)]
private def rPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def rTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
private def pPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def pTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

private def bMask : Nat → Nat
  | 0 => 22
  | 1 => 42
  | 2 => 137
  | _ => 69

private def aMask (a0 a1 a2 a3 : Nat) : Nat → Nat
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

private def vXY (x y : Nat) : Nat := x * 8 + y
private def vXR (x r : Nat) : Nat := 56 + x * 4 + r
private def vYR (y r : Nat) : Nat := 84 + y * 4 + r
private def vRR (r1 r2 : Nat) : Nat := 116 + r2 * (r2 - 1) / 2 + r1
private def vRP (r k : Nat) : Nat := 122 + r * 4 + k

private def mkMask : List Nat → Nat
  | [] => 0
  | v :: vs => bit v ||| mkMask vs

private def mkPos (vs : List Nat) : Nat × Nat := (mkMask vs, 0)
private def mkNeg (vs : List Nat) : Nat × Nat := (0, mkMask vs)

private def lexGeR (r base : Nat) : List (Nat × Nat) :=
  let us := (List.range 7).map (fun x => vXR x r) ++ (List.range 8).map (fun y => vYR y r) ++ (List.range 4).map (fun k => vRP r k)
  let vs := (List.range 7).map (fun x => vXR x (r + 1)) ++ (List.range 8).map (fun y => vYR y (r + 1)) ++ (List.range 4).map (fun k => vRP (r + 1) k)
  (List.range 19).flatMap fun i =>
    let u := us[i]!
    let v := vs[i]!
    let eq := base + i
    if i == 0 then
      [(bit u, bit v), (bit eq, bit u ||| bit v), (bit u ||| bit v ||| bit eq, 0)]
    else
      let eqp := base + (i - 1)
      let c1 := [(bit u, bit eqp ||| bit v)]
      if i + 1 < 19 then
        c1 ++ [(bit eq, bit eqp ||| bit u ||| bit v), (bit u ||| bit v ||| bit eq, bit eqp)]
      else c1

private def clausesOf (w a0 a1 a2 a3 : Nat) : List (Nat × Nat) :=
  let xe := xEdges w
  let xne := xNonEdges w
  let xi3 := xInd3 w
  let xIn := fun x k => (aMask a0 a1 a2 a3 k).testBit x
  let yIn := fun y k => (bMask k).testBit y
  let c1 := (List.range 4).map fun r => mkPos [vRP r 0, vRP r 1, vRP r 2, vRP r 3]
  let k4_1 := xe.flatMap fun (x1, x2) => yEdges.map fun (y1, y2) =>
    mkNeg [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]
  let k4_2 := xe.flatMap fun (x1, x2) => (List.range 8).flatMap fun y => (List.range 4).map fun r =>
    mkNeg [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r]
  let k4_3 := (List.range 7).flatMap fun x => yEdges.flatMap fun (y1, y2) => (List.range 4).map fun r =>
    mkNeg [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r]
  let k4_4 := xe.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkNeg [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let k4_5 := yEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkNeg [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let k4_6 := (List.range 7).flatMap fun x => (List.range 8).flatMap fun y => rPairs.map fun (r1, r2) =>
    mkNeg [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2]
  let k4_7 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkNeg [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_8 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkNeg [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_9 := [mkNeg (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cx_1 := yInd3.flatMap fun (y1, y2, y3) => (List.range 4).map fun r =>
    mkPos [vYR y1 r, vYR y2 r, vYR y3 r]
  let cx_2 := yNonEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkPos [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let cx_3 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkPos [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let cx_4 := [mkPos (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cy_1 := xi3.flatMap fun (x1, x2, x3) => (List.range 4).map fun r =>
    mkPos [vXR x1 r, vXR x2 r, vXR x3 r]
  let cy_2 := xne.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkPos [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let cy_3 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkPos [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let hn := (List.range 4).flatMap fun k =>
    let xsk := (List.range 7).filter (fun x => xIn x k)
    let ysk := (List.range 8).filter (fun y => yIn y k)
    (xsk.flatMap fun x => ysk.flatMap fun y => (List.range 4).map fun r =>
      mkNeg [vXY x y, vXR x r, vYR y r, vRP r k]) ++
    (xsk.flatMap fun x => rPairs.map fun (r1, r2) =>
      mkNeg [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (ysk.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkNeg [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkNeg [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k, vRP r2 k, vRP r3 k])
  let hc2 := pTris.flatMap fun (k1, k2, k3) =>
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 || xIn x k3 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 || yIn y k3 then none else some (mkPos [vXY x y])) ++
        ((List.range 4).map fun r => mkPos [vXR x r, vRP r k1, vRP r k2, vRP r k3])) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 || yIn y k3 then []
      else (List.range 4).map fun r => mkPos [vYR y r, vRP r k1, vRP r k2, vRP r k3]) ++
    (rPairs.map fun (r1, r2) =>
      mkPos [vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r1 k3, vRP r2 k1, vRP r2 k2, vRP r2 k3])
  let hc3 := pPairs.flatMap fun (k1, k2) =>
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k1 || xIn x1 k2 || xIn x2 k1 || xIn x2 k2 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 then none else some (mkPos [vXY x1 y, vXY x2 y])) ++
        ((List.range 4).map fun r => mkPos [vXR x1 r, vXR x2 r, vRP r k1, vRP r k2])) ++
    (yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k1 || yIn y1 k2 || yIn y2 k1 || yIn y2 k2 then []
      else
        ((List.range 7).filterMap fun x =>
          if xIn x k1 || xIn x k2 then none else some (mkPos [vXY x y1, vXY x y2])) ++
        ((List.range 4).map fun r => mkPos [vYR y1 r, vYR y2 r, vRP r k1, vRP r k2])) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else (List.range 8).flatMap fun y =>
        if yIn y k1 || yIn y k2 then []
        else (List.range 4).map fun r => mkPos [vXY x y, vXR x r, vYR y r, vRP r k1, vRP r k2]) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkPos [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2, vRP r3 k1, vRP r3 k2])
  let hc4 := (List.range 4).flatMap fun k =>
    let xsOut := (List.range 7).filter (fun x => !xIn x k)
    let ysOut := (List.range 8).filter (fun y => !yIn y k)
    (xi3.flatMap fun (x1, x2, x3) =>
      if xIn x1 k || xIn x2 k || xIn x3 k then []
      else ysOut.map fun y => mkPos [vXY x1 y, vXY x2 y, vXY x3 y]) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else yNonEdges.flatMap fun (y1, y2) =>
        if yIn y1 k || yIn y2 k then []
        else [mkPos [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]]) ++
    (xsOut.flatMap fun x => yInd3.filterMap fun (y1, y2, y3) =>
      if yIn y1 k || yIn y2 k || yIn y3 k then none
      else some (mkPos [vXY x y1, vXY x y2, vXY x y3])) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else ysOut.flatMap fun y => (List.range 4).map fun r =>
        mkPos [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r, vRP r k]) ++
    (xsOut.flatMap fun x => yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k || yIn y2 k then []
      else (List.range 4).map fun r =>
        mkPos [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r, vRP r k]) ++
    (xsOut.flatMap fun x => ysOut.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkPos [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k])
  let lex := lexGeR 0 138 ++ lexGeR 1 156 ++ lexGeR 2 174
  c1 ++ k4_1 ++ k4_2 ++ k4_3 ++ k4_4 ++ k4_5 ++ k4_6 ++ k4_7 ++ k4_8 ++ k4_9 ++
  cx_1 ++ cx_2 ++ cx_3 ++ cx_4 ++ cy_1 ++ cy_2 ++ cy_3 ++ hn ++ hc2 ++ hc3 ++ hc4 ++ lex

private def unitCl (u : Nat × Bool) : Nat × Nat :=
  if u.2 then (bit u.1, 0) else (0, bit u.1)

private def clausesOfCube (c : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) : List (Nat × Nat) :=
  clausesOf c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2.1 c.1.2.2.2.2 ++ c.2.map unitCl

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 13, 26, 36, 81), [(123, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x5ce6fb3c00719c986a620e99261e10aba800b6cf0022587814b38003d12864969869c68961e052cd,
0xf890b36d00020e7dd675b603816075a1c43e107701ab789e493dce0facd69c909ac319a6cfb3966,
0xfa1a309c6936ce7090a5a5798120d04acf001c172203816079a5c40c4f89adc06ade27908d93dce,
0x20793c91b40003b967816cd5a2cd000eb3dd957c1f2b420eb3db0450f4701ab789e4649ad7e5ce,
0x5e60483412b44007c1f272c850fa0e7decd69e0907d70812d059dc23e91d5958f9d0088369b1bacd,
0x812d30f83d7ba3559d683e96563e7570c098369b1bad40021bb39c6b4c000481f836081bad200169,
0x9898ab58000f83d17dee7e6098d5ae07e0459d68411693ea3b5958f045fb9a01561debb5400b46d2,
0x4dee0f2d4001698ce25878da055ee911cb59d68838fa691a7825655a98fa5c179a26da043006693,
0x2048141f821c259dc1429f71ba0d215ee04ed5000cdb41c242ad4b561b71ad68101f8206e8366a,
0x71a336b9f90e6690a86c84a6061ed70000902ea4a900059dc17fa447dcd4214c57b9f90543d866d6,
0x4288f81dc2b3400b5d67706d67ded3315f90f6d80020793e4d70dc423d07a91ee178850f9f786d6d,
0x98827b5400b3d956326bb3c003bcf870a07712d4001c06ade279246b35953c592b50eeb56d85a528,
0x54d437198c84a6b5cc6a61debb563f8b8098343e86c3a7e6990e46e9a50a1b2cf0016d5d66972660,
0x23ea4b65b4685638c1b75d5579dc71b6800782115d56561a6fb6400509506dd50002d03acf7242cf,
0x705ef7dda16c0f48c0c57e43db6c007c1f20fada59dc17bdf7685b08c2da002038160793ed0041c3,
0x7be3f6840bb3e41b5400b6adb8160793e4db41c323ed9a91ee6843e86e300e9f95d4399a6da00167,
0x711cc1ca6cb7000b6ad559dc17bdf7685b08ba300fadb0020581e4f935c441d2a632125cd877aed5,
0x594089fae00001f04e088346eb7c005a009852de0026c0bc2ba606e5e0348129b3e8085967eb7400,
0x6ca3b4f4d9b88007e6e15a0fa61965842681b87fa66e10020407ed2821f01b83b9aae1001683ea14,
0x821ee1b83c9aadf001695a0fa619655aa1084a681ba086319007e06491eb626902a1a6980f33d821,
0xb6edc41ee2709c9936691b2db0010a4811e336dfb89ef6d16355db7b8800b86e26bae20020407edf,
0x898112f00017e93698f33d8bc4e9451ec7b000fa40cb262698b8c00709c9936691b2e20015350dc6,
0x4aae4001c6b72e24811e335f770dcb74dee7ca6c6542f912e361a122f1896487b86d45001246b9f6,
0x7dde0685b03bae70002fb95f778074684eeb9800b903e72e25878eb055a17d2e5001f29b195711c3,
0x65644b8cbcb3986849891ed45000fd4a9868498cba4003b909480a3821c281c6e841c3618fdba000,
0x4aae6002cd6860e70dcb9d6e5001455a0fa6198f5966851400516e6b9ee51cae8ba4cd72dd37b9f2,
0x22587815ba0003ada183ae60fa854792ab89957c2ceb9800730728961ea1415a14007cae465472,
0x17c3d825f9a30a30ac153e9eb63d8784ae51ed657d47b002e817c3d7e68c6b8154923d64811876ea,
0x169516e6b35a115860839c372e077b9f2b91c26542f1c92041ccd1ee1b649032f18f596e51ec00,
0xbac0072c857dd675a2d0432e40010a435c2b8a076b9f9935c41b1079a4397c1f20face599739bd45,
0x4aaeb3306059d6893d002408a63e74180008fe3404460898600010c3d16828e08684607d0c689811,
0x7ddfa33592b62d8001c170e07bac004a8f77120768567705e1b90007c1f2b4ece0e9f67e592b72e4,
0x2d4701ab789e4919ce68edb516df5a47bb5df21803e1ec00656e4baed859d68b410cb5d92b5c00,
0x5a1c4b61c093ed0432a44a1ee6483e86dc68cdae7e47030cc7848fea646ab6c003bcf530df96bad8,
0x7d9f97f8110f415866e4002db7dccd215ee7c9fc90592315f67e4150443d866db001675b60581e47,
0x70a0723eed002dbbb1f7335fc64ae4b6c0059d6d816475a50a434c37e5aebb0007dccd214c57b9f2,
0xb68007dde0335fc7f8c5691897e47020df07ca929ac140fa24bb604090d78212831eed0008e42928,
0x6aadb002ebb69e46acefb61c291d6d7dde06c1aa452da002db54d43bb5675b647b61c06adc691ada,
0x63e72bbc005cd7646e69619c850eef002418fc0bbb8006a9ef7d1f31640b3326990576bb4007dde0,
0xbc400701bf44af0001ab3bcf5b61c281dae7e6477107084912b6dbf93eef796ee61d1b6188a50c59,
0x1c180e07741c4bc24f91aeebc490bc9f16d1b058d576ddd0001c8655f09a66b0c6f2000f77cda1,
0xbcdc2428ef31dc0a66461aaf13f88c710729c5d00020381dc48feee0564f700efb61d191e4518ef3,
0x5da059a5697250d54dae7e45930e4774000428ef5a5c0b7e46bd000741f7781b07f9fc6b5f91c212,
0x8f66298027bd80086e3371af5000c31b2e27e6696b8388763388c3e7b81188c00bbde2791d0bd1c2,
0x789e493dce88d0a3faf67e47031e12a646a740006baf67b83e0eaf5bd8000240b835fb2c61204587,
0x18763612be0007ae6298027bdc007e47031e12a646ab6800b69d059d6dbb20581e47712d8701ab,
0x698f6bec0028cb28d543656fb00168594fabe80070c8fb9cfa5a986a55438381963da78268106ef9,
0xf6e88cdee0eafb002f99c67e0bc2ba606e0d20881afa7defb3e98650d9572dee8a01508a8ca49a9,
0x1aaf97ddc3bf26c0bc2ba62f90003e0eaf5bf0005a2fa3ea7e61af950e7463ef9002129ac6abec83,
0x6ade279246739a3b7c8ebe5c41ca719b0707e6fc6baf9000fe478cdb69aebe1ebbdcdabec702c610,
0x108f9b4fa63efe0026b65ace8961eba22b0160f038049dafd001c06ade493623bec00428ef481c0,
0x83d960f6febfc000fafd0220fbf883725937c21b0427905c3c822ff001538c62587ae81580e8aceb,
0x5c9025d1526d20e70ef0bf800bf40883efe72593a061b05e080defe000fa3f48fc0000bfdee7c809,
0xa0ed755f8ab174549b483a8770ca33ad52002ff792fe0f5f008a92698f66c9a98253d190ed755f8,
0x23d09bf80068efe93d526583d8c4563aceeb4152001f09ac100880802a92698f66c9a98253da3064,
0xb6e0e5a1a4426ab24231002fa22aeebfc006583d65631ba1c58feab83afa5a9a49ca9706631002d0,
0x6c16355db7548003aef02260e425b46c16355db7bfc0091a4fbf8eb8c5f09ac22a4aff9c818869c5,
0x6df01002f970a0381607745c4becf5b61e56b98a7e64763612c018650d8f54a31bfdc323e0e425b4,
0x9356383a84714107c03d6541986df30616aa5eff001b46a96355db758c0070c8f839096d1b058d57,
0xbfe05708ef6ade2792f41ec005a50a435c25da0381dae7e669713001c0c3849c961a4754f013aeff,
0x928fe712ff000eb3f5f32f96aa51d0001b13bdc06ada2919520013f5054f6c550b12c3afc7b74152,
0x6b0f66bda67e4cc740cdbff01928ac09609c0800711c388a0e78413836145e30100171826962b16b,
0x48137c1ee0f41a865d0000cdc0e4a70f0183a135c60861a108482cc04002b02582703001b5561b2,
0x481c0689b091b02509b26b0f66bdf933301478eb3f5f3741c43016592a999f82508e092fc0709e87,
0x7d1d5c5e3c0a0da1c3401e719b033732385118dc0800048137ba3873144ae58d84986c0800428ef,
0x63c137b953733020000d8360f0d00c9b26d7318f54f0400302929bf2220e61a109c034c0800688a3,
0x3acfd751c4c09a16a9b078a5192909701bf221709f9fc01da4c12205c4fb5ae97091f00641ba0679,
0x68a4692c91424ee5c2db28c00920cd424ee28e4a700ecc11ee9b0138343428c007308554f040011e,
0xa4b040021a86c3dc08007b9f2044157983d865ceba1e389d9374000741a882425c08a3711c33b1c0,
0x82209a59a85ad0a74304718375126a1e42c849e361f0400302649438c1890f41d7c2918b6500cca5,
0xb5a105c46561de3b58006a2932b42e84b050010a5c46578d87be2120cd8c7c0f70f6d6ba222b5800,
0xd306000fe3b1c068a46b6f04b59c6c099250e306243d7c22d0918ca4b040014454eb964989c150a,
0x7314454eb9c1f08bc4f741adb63d8691a68223090008517a48c2000231956326bc1c007ba6c04e0d,
0x2db685e4918854198f618889a30a00204815c25495628d67705e06c1fe7f1a46b5f67e70471306,
0xa4e920b910002b95455100189c1f0a3df08710fe3b1c6512d682305a5a910b2124296b61c7978ed6,
0x44000691ad7e51044000559f7549675d5c99a70b00302718ec441c2726695d5f76c06b452476a0a6,
0xc30003c4f76498972d103b8bd86dc63b1c281f0063d869a2fa7dde06c1100030bc208f441e0b6567,
0xc3400731106558c7c2129ac126188d400fa64989c1e1a718ec448f8725cb9a614c2da41ae9291ca6,
0x70967549e0691ad6c1f9c0ad6b58006558cc1df084a039ac126188d40214625a46b5f9a48c208a47,
0xc1609a4c2e84a92618a945f10001c068a4f942a45ba22c3c00548fe3b3057012893d69a9222c3800,
0x290a562692c3400c34f13dd926245e2170823de4712d6b65a46b5b07e70ec41abc3f0d000f8451a8,
0x3e2d8c3400701a292712002ebbc112689ab91b110030d706eb722033de69632f28486b2358691d00,
0x548a3558a300207b41c4c01c061a10848ec3e0342be80c4c00c35566c55270a07713117dd6d91f12,
0x9430518d0a5a622055e6915cec14003b8eb6c1cbc21e0c02fa63d869a30c0030c5130d3b8ebc4dc2,
0x719ab5130fc3b0d001c254956c3167c1dc1780f13ddb0625a46b5f917885c21fe710fe3b11068944,
0x91f123e2d8c3400215b0790f464989691ad7e702c3514c41a8512934402e654c27c29291c22c3400,
0x7de68be8a30030d3dd126558c7c212c4a6b0898623500624a4a4b0d0005e72c8fb670d559f76c56d,
0x84a6863088beafe93d1e7cef122a499196e6aaee559b1bb80028e06c16077130d3af0cc01cb63d86,
0xbc23f93e3f00247c4ad83e30f0023f02dfb0470e6b8f56aefc7923f001f989b0264b0e0030063d86,
0xf83d5e56b9f9bb5e06c241bce41001c5bc30293e4d64eed512ed001566c552c3d6d5b8637ddc5,
0x7cd95bca1a234906490cbb4007830a6c18c295fc624a4a48a50006b9a5c87830a6c0c27e5fc6b6ed,
0x5a16d5d7129a4ec721c9746d9685b06a9e4946500f9a809e254a1698fc00bb647295c5bc24f935aa,
0x782e7919b022509bcc00c1dc17870a8fc0080e07712ee8fc5e72c8fb65a19416d7dca5294008feed,
0xc400028ca57095255b0a59d68be8fa63d869a0a30023fbcdcb6fcfd61a12631f3bc5aa91b0a002db,
0x6b5f67e5fe0443d05619c50005a31059d6d5d60791e69720397e6de6b5b043313002fa3e98f61a68,
0x2ae75018ec92da2c60002a8bf82317001b03b9bf685aa91b16002eb72106a098fc5400781fa6c192,
0xc57167cdc381e6c7087179248c60ee3c4742b1892a2931d0006ff17424fa474742b20963d868328c,
0xa37b9f265474559b1549c281dc4c3ca8c556d7dca300300bb98f618eb9a1c3be9f72a000c4f14,
0x61a120c5f0c2cf87959658c00701a26ae46c2c00c2d6d70ef0c45ef686466ad63509b26b1b745563,
0x6c313001b154b0b709c980cf83d6696b9f90c5f020f11001566c552709c980e079a5c4c3d6e58f00,
0xf83b1c280e6f0c5f06585c797185b82a91f18001efc4f16c4c005a16a4269530318002f37bcee,
0x1e87ba400c4718702e97091e3f91d335905a5eaba40080e079bf12bf8317c11eba5967456e78ee9,
0x46c0046d1723d170016d5d56781e69c49c4724ecc4c00c4d68be9093e9b061a129a2e9712079f808,
0x7c22d0898ca4b19000f83b1c99a46b91d6e299e5659f00c6129ad8646d0c624a4a4b180008d23d06,
0x7f1c0689c66b5f9919aa8c03d8b58c2326b2300080e07c61c0689c6c4a466a8f48c189291ad7e43d,
0x3bda8826930b82f84a9292028170aba50f23ed6b64de31ec00701a271a468c1aac6400c65c2704ec,
0xc255128d5358ee9c4def6c08c751c4732077b9f29b1c2705527f1fe625a46b5f67e4150443d86719,
0x6c1fc7f989691ad7d9f9056930443d0b82f84a19a4a480a05c2ae943c8fb5ad9378ca30007badab7,
0x80e079a7181adb091def7816ebade544aed7c99628c00751c4732077b9f29b1c2705523bde06a209,
0x7c87465474000a3ba563731ee7c874654a3000ec709c981f00bb98fc328258c00c4ca33b0f8709c9,
0xc65cc7c9ad7e43d230001d1cc4420381ca5c35100030ac1d1044000ba474c30a5c2968c4163001ee,
0x81da56b9f9b61c420df091f1184a6b08a926198946d002300028dc068a4658f13441ef6c1aa230f4,
0x8517846c006c1aa3b91000313705efb6db03d1fe691ad7d9f9c10a30008c559b154b0b3d6d470a03,
0x4291b04e22bfda57f9346c9ac3d9af7e701330cc001b5699a949dfe001314d06f6c9af439630020d,
0x8500059d1e440cc424ee5c2082fccc000a3479107bccc424ee5c2082fca3000cdc0e4a70c9192da8,
0x558a3711ccc188c000ec701a2918a333214782db6c1103d30764ad67b9f2c50a3001c1479c372f06,
0xc1a043d000c20a359f078fcf73d0003acfd6198f84a6863165222f17ce466a8a30008c8120570952,
0x70de03320423f103300059dc1c1edb7e9928fed681206c16d6001ee7cb148fc0081dc2549563d074,
0x3d70f2a1a56b9f9164a61c269a48ae1d00033203814742970cc3474001c2548ec701a291ad647910,
0xbc4ec42af4656f273860238a5001abbbcf823000adab75448c511533d1c41d1566c552c2dc2814f8,
0x1800051569b5c60180003b0febd1c073a49bdef8b5c602a0007deebbc1c89a48c789e4936460f86c,
0x91e9b9a4397e46e6b90d3d0002956d91ccc6ade2791ce0f8602a0a5000f8b60cc001c092460beeec,
0x81dc43d3006198f842129a18c595f770d2a2c4707e50d6b8f4000a57b9f20260d657157dd6d5a175,
0x842122c6ea2f1c662592c0a1b7e45f6ba93a30a04d1b26ddaf49d51001a668cf33d8a02800080e05,
0xbd15159dc17dcf40012055951bc4fd632126195100168c4156001f770dcb74dee7ca6c6542fb8d86,
0x7019593e49a91a1b40f7294007060381607710a57cb1565551000f47090a3bdc06ade27924673adf,
0x3ad1e6846ca10107c1950e5f94a9ae88d0d5a551001517de0e59d6d80e0581e475a1c4330a57b9f2,
0x83e0e8640e69c30a311200022065f0b5c0006302159123c5c36920eb5800701ab789e4bfa46935ce,
0x1413d2f4006b13dabdcfabc004c5341bdb26dd29ba4000c014a32e3002d6159957c9129d1cb2f408,
0xaad8a9d000655f07ca7404008238908368793da7692e379a192f43e792f0a6ee9699b4abcf63cdb2,
0x9d5120020381e72711513e0f5b61ae7e6471c2d7a5c1808702448bd9d1c3714eb2f400839a76925e,
0x5a5c06ade27924673a74b96f9239349f9b26ddc43fada6b9af49cbd0011eb99c423a7e9d00070dcb,
0x17c00b36442f0566841064a1ba105f0c612a3187055eb17c00be968424fa63d6a9a26d2f5c2428ef,
0x72dd381dee7ca6cc1a0670995428ef48169701ab789e4919ce1c82f3f85fbe6da4d1ae6c9b76bd27,
0x7c1f27d21a9d1ab3bcf5b51c280e076b9f9040091c2879ac8d9d000789e47343a7db0e04674001c3,
0x7963117c009a6d70629262a5e97027799cdc381103c329deaf001959ac8e234904a090002f168595,
0xb7cbd000bd7dc5f3acfd6fdc563e74919ab3bcf5b52d870a0381dae7d9f991dd171070c0aaf5d8ae,
0x6c15683a31001c1480fdc58cd21ca3479c41ca859b0fd000f417cfd002057090a3bdc06ade279246,
0x20e6c0ee426f35a0a5000f42945f17c008c567781b0685fc64ae43dd957c1f2b4c3e8c400482e7,
0x3f4900020381e4f9c9c4544f5b52d86b9f91c09091e94b5890002466acef3d5c26ba499ca94060f4,
0x3bd696ade2791ce3f4f4002fa5a1093e88763cc05a9123adbf7161b3d0907090a3bd1e5a5ab791d4,
0x6548d001c323de0425b02400029716240f480e0770df37d1957c00904287a108d0c66b234007090a,
0x701ab79246936e430af128c007090a3bd69701ab789e4919ce8c4900008d558a324207c21f23d23f,
0x3d0a818060000870f9eea90f4001e06c1fc649ad7e4a33bed4b611491edb79059b92699057628c00,
0xbd1aebf0a3002473306c6ade22a0a3001f2c55952400024207710a35a16d91ccc701ab789e493dce,
0x23460705c8bae079a5c4bc09028de46ac8cb52d85b64717c000f8a35b48c78a46936f13306c309f9,
0x1ac00b68c16baf64996d6c1ef230003bcf5b51c96b9f91c08384a699ad865d88e45de5be0600005f,
0x4f534140476d111140006c9b749d2e6f0710006b9a48cb56eb23c71b42a4b650c9ddad7e4107c039,
0x68450001f75a16d5d6d9bde69686f861d9083212b3e686310ca91ee0183e8621b0e1937e4397c071,
0xf5f21400080e0771060701ab719e27924f91a4db89ce428febd06b142ebb56da6baf6bf16d7be2e,
0xb84fa6b986842fc7b86eb7409a6c6b0005070967704ef7bdf7701ab719e46c2467f1a16b5f98c03e,
0x6bafc9b02f0ae982c8fa61a12630b1490717bda7692931c400be96a9fa9002007692871c4007dd68,
0xb8adcbd10a4811e3fad03346b70c717e6e17bda169e34625a4a4c2e0be129c46a0220da646e1c400,
0x7958a682ab17c001eec1afc744fd4153db12f45f54d43140713bdc281dc418050001c06ade279246,
0x9bcf71b0e63f874002b64f9404fce31c40017d444ff116ce1283986180001c212618a5839f76ed7b,
0x919ce631eb1adb83c589692901ac00b811b712de7b8080f8747090a3f86bb3a1e9d80e1ac00bfa4d,
0x710ca9fa9b0207b0019d1a9eba340e0c28c1d000668e37dd7b5a2fa79cfa701ab789e46196a83212,
0xbe9093e9a75a98f9a26d1ecef3d6d470a076b9f917dc417c00701ab6e1e2790eb73ad07090a1d0fe,
0x70a03659f09bc31180006c47117d3f54b0b70a073d6d4713006b9f91805f0006b50ca5839f75ed68,
0x6941a9406b708fe674e678ceb3849192da84345b196861800080e6f0843189e1c7386b000f83b1e5,
0x512ba66abb78de5386bdaf0cd3dce63f9c27460317c00181c0719a286c3a7e42c82299302ae62690,
0x7816859ed91ac0017d41adab76ce0e7811b5ed6855afab80097b9093e9c48883e5a9868421263060,
0x6ed92436f51b83e7ba9b0248d001756698c9be69bdcf7019c9b421ea91ee0f88c002b66cc7b0020e,
0x1d26d1d0003f90788c900019d1a8747ae8d69c0e0c29a1d000832108488c50c8d4016563e6823000,
0x61900ab5bb1ba0d025ee0fafc7e6ce7c03917c0050c74401bb6488d83633025ee0f8740016a5958f,
0x4fd416c4716d9f75ed6859d6d81e47710cc701b86ade27924f7388c241871aaf71b223b8a6951474,
0x839e046d6704dee732220f86b845095a98659610848600d2701c4005e1708226a0f06b0005f1ac7b,
0x3f9ea59c137b83e1ae114256a6196539a1084a683ac3463ccd9c2bc182bb180005113fad87b548e0,
0x7dc7b6d941140001c474506b6adeb966860180006c4bd1d000505e3adab71edd4386bdae9e046cec,
0x7b8ec0e9c068a1b91836180003f8fb711795c608c1a6a0f05f002b3ad4507585f81205708605ede0,
0x5cd6b832129c2805f5c40aa9d98d9a0a80017d665cd6b8321084a685f4340cdf041aa19c03d71043,
0x8203d731713b10a6e1c66fa1b8c1921c4001802a836109a8127c1730ee083ed710a8000d1793ed66,
0xc09928b43d8c1be1110a92d71822967f96350abfb048c001b26bdac3d87b0020d9a81204df07b83b,
0x785bb601f67edb36b6000a9441c48d3b08c701a21ee460a800711ccc188d000ec3f9c0689b87196b,
0x142561b528c0082209a59a8695fe58d42afec1230007bb0604e0f10d7d41871001d63717b7e941,
0x7e9806b5fb296b4ad9a4a5a8e5c495428a80008c28ec1afd344f5b5199646f0df4395f155e6738a5,
0xba1240c285f68d3ac00705c3478e3000b2822090b2126a12069e1684d86308005c570474b2001e1,
0x2a0a800167478b247491ad978a82b43ac7b3d17d84d0344180295fb294008328d0a0f4001f67e580,
0x5f4eba348c00171429a892ca529400ad2b62ca08825a8481fe30163508dd379643ac007e9807d87b,
0x6a1a5429205e48c7d9f9600c20b21240d24ad9865f60fad29f049f05105c230001ec8cad2b669e13,
0xad0de26eb659124291ad482133017da34a4000258269609c1d06823864a5000e32a1672960882696,
0x3d040a80b2785fa690b2001fba31803d1035f4a800208826960edf96a1a51ed0a7f9424d2bf376c1,
0x5ae462964a940e32320d8426a048137c0a45c41b42a976a24b2a0442ca1340ea66908c0017d61a7f,
0xfa480d75c04457e4b739a18dcc200213705c3851d33ea487c4c55c15a2c800691ad568a4001a2,
0xa38eb0010640d807d8b26b4a456a8ba5e8e091f05f89506e6242819308409e66e1342957e5918cc2,
0x1000747a7e38cfd785704251d110c01364b57c1f798da2a0003acf17e9a15c24b424443f400601a4,
0xa341204e7f01e7e9d8e3785704251d3004d57cda339e630800824a83097d8320fa3573618135667f,
0x3d90e6e8cf584b200142378de001a66a4f649dba4440057134378de0003e0ea193f40040cf15f60f,
0x785120011e309807d8b25f60fa368e04e7f01e7e38de15c109474c01355f369e607e461ecde699a9,
0x4b97d40cfa601f63247b7895f7393e0020f9fc134b800699a968cf6498007861474df146c0070567,
0xb03b9a94f001e2791ce57ccd3250932400601f61ede2791ce3155f5140070dd39fa4a92007498de,
0x3c4ee350da3f5530007b379a66a4f66e9612f95f590e254c002f8c03b8be001ce135e6428d154400,
0x686963c5a4558004491e2ca08a593e84d7d8320fa352e618127c00785a7653df954553789e4324ce,
0x5f57e2568b6b506962604802b57c4018c519de590a4eb001033c50c5f60f6a84c57d58001e29181f,
0x4292006c19134409e4eb0020f4b812544079d9510010640d80351fb8701457000561803ada47d9fb,
0x2a00041903601f66b4c584e4870d530015369d563adce799515f57e40e60601a47ee96a5c54051f0,
0x5651e9f96a38de17e9807d9ad57c4c35109871a72460907e4b3ac00294a83ad5a54d7d8317361959,
0xac4018e77964295840083d2e5444001cfa9f84c38d5f84dad544005f60c83d2e545736181210007,
0x962606d00a0f83a5916086dba761c60595d92e1469da9480f059d6f805610015f1a0d714658980fa,
0x5695f5c303822091353ea3d3e001ad2915aa2d89585ce13448789e68368f9b47b0515c5e42537a76,
0x2550a5851246e133e92070e1474e7e01d3e3155398c2582427799ce579c685c1a0e28b9b82923000,
0x9a9595e4eb0010640d807d9ad84dcb74d5e2a0003b0fe70166231412a0eb41903601f67ed515f892,
0x8320f4b9860484001e7e595663eceb785f37d5d33ac006c110789e4480ee222466841f822090f1a8,
0xad29e511795840074cda7ea00600d47d83d864fd64a48574251a179a7951001e17cdd34f8002a17d,
0x4267e229655993e544f72217556961ad971825cd79ab409d449205f17c00685a792d750015aad971,
0x18d510015aadab45106092025296085acfb5e6d17c26a0ec600017d8320f4b9860484c7c04001d1d,
0x598959c1445cc2a0015107d7192941700ef2549f4655100208a3e960f26a5e54426d195ad7e95e59,
0x730eb57c5f4190374cd7144d4601f67ee133e967102004b86069068a2e483f42b572770a551428fb,
0x20f4b84c1011d180004190374cd4601f684cfd0e9a45721da2d8a78dd4738ec17c000a88c751c4,
0x4b987101e3479d454400921c4889ea10ef84a8eb000605f50640c511a1807ec955105f922227108c,
0x7521d3b1a5739e6a2c141e21c3ac008320f4b9870480778dd41d4ec9d9c06888b92d61001065f60c,
0x40cf1595f57e9a170e4a2b4005f4957ed036016100141511a8824253ad615f50354d807d9fb57c3a,
0x850bb9cd657d5fa601f67edad57dce151e62ec00544ad61de3750753b276701ce798547ee8c60027,
0x2b4bb40d807eca875054798ec7388c0015f2a0a8001865758f2edd4711e39f984596442ec003b11e,
0x506226a1a2824430964a54400739e605454888bb0003e0ea1b2b400230eb5860c83d2e0484001d1d,
0x822730ed510010640d807d9fb2b5e42ed515849f83d2e180121015f9111d54d70824acc5cee2ec00,
0x1000747551739e2798d19d88b595f58dd1024da18a24b0f5a88614115060001e3641969122959570,
0x8243c6a0279a9209287969ce3512167194f7e4ad23000428fb2308d3b1c0718bb5f60f4b860049f0,
0x3daa31548c00141888658203c2b66a71879510930017d8320f4b98604813135f010141889a219608,
0x7988c4190357180515f67ec15050931504d83d7e121eaa28c5bf1a4a3c65379b4591606e9d86f466,
0x9c4e38591069d5f4244c2ec0040cfa601f61315f910c554de45c2092b3173b8ac001d43b0fe701ce,
0x910be5aa8d2f80013109368917981f92da7785655a8c22c9803528e8eda52c800822090ed4f9a834,
0x74d09859a72c800094c2131d3424b2369e69281f2c80057e4433570424c2001e42ec25920e32c95f,
0x418ac2b0005f57e464bb000ec3f92a7017e8320f4b8127c04001e292b1862f8b2822092ed4f3244c,
0x83d2e0484001e7e2b1659113e1310969c8a82425920be3dd75220ac001d3369fa600d47d8fd2f800,
0x441e46588557885000f74197d4b84001d1e7127e22165bc5f392825825a76a1202c800610b2710bb,
0x21703308cd57cda2f9e659676338f1600d47d8fd2140088a48710c200120425a88244c5c15f911f5,
0x825126a12017c001446830868000c52b55f17c8d718ec17c005105f17c005f60f4b81204df010007,
0x15f2a1536b48d0960944a226a0a14806000060231e32b1412c88540d807d85f1a15f54dad09703,
0x1a01383d7d4186018000888c2751cc096096a027076251a00040d807d9fb181d43b222739e605460,
0x822096b4277991284cfa459cb2fdf143dce78ca86117e8320f2363661c127c03b5666a5e08500141,
0x6b55aad868ad08500060ad2b6ae15a230a841885180005f586830a800159ae48c0010354d807d825,
0x3c580351f63f485001e4180855f4a883c13232b45046818000adab82308c0010640dd3145807da13,
0x220ac601fa735e614e1e6a28c92cb468a718e18d130007d83a875a562a8b2b000368be799659d8ce,
0x3dd1e751c457e7e594887cdb06a9e2482466a20907cb20004c424853dd1e751c4731e39f9445948a,
0xa81650c2760c00007cb47eaa0594289f9c43b0fe701ce3ae4657dc62fcada64be001c36fe4a2d000,
0x6969f4905c0c00009427824be0010c481a8824252f9e27983070cb49f9a2594ec7d5d456030001fa,
0xc0003c4303355f750ec3f9c0689ce798be928b4245fa92d656a276428611d46524e087e544a594f,
0x798eb0550a24c4c0017d2a20c83d2e048137c04001c4c2c830601f62b4c557dd43b0fe718933ad0a,
0x601f67ecad3144c350fd5706178c93235c63b030001442b093001d4738ec1840057dd43b0fe739c6,
0x601bb7d8ad0ea1d235c63b04c0005f1803e0c14156ab4230a841903600c57d830002b6ad03041903,
0x3c5fa5967e710ec3f8e6130007d8ad17dd4731e324c5f000ec3f9c6674e8511e39d87517c0040e13,
0x5044c1a01383d7d4190384c43601bb920258268f075a8068efbd42a0004c5f60c83d2e0480717d80,
0x6146474a02422515b17f6a1fea384c0006804c43920258268f6a1fe0c00081205708710a830758dc,
0x83e8e6218710408189383ed043e8582ae08635679f66b8003b18000888432845281cee9551f59d99,
0x7907b28ec1afd344f5b50c206180ec689b813030001d4711cc81de3921448746906a55615085fe0c,
0x3bcf26a196a814466860001c0689b8928ee08d678003d892196484c000302b43a875cc718ec0c000,
0x181e41eca3b06bf4d13d14a55665853e50811dcf5fe0f8a841130faa39675b2020c0000bc2ba2c4c,
0xb28b9c43213000710098884c0010640e13601f67edb36edad0c1ee7c85110c152860779a6c185e3,
0xa60b31880024dcc180001327e920e8594fe3ede17e9d42ae08825b36ed807da9e09da86b63d80023
]

private def ch_0_1 : List Nat := [
0x3999d3c5e3601fb739e617c140c0009f8e8594fe3ede17e9d46ed807d9e3410607ca6c6582f0ad44,
0xad0e9c65121d24da578e8b739e61e0148703a001d60c17d2a20c83c410204c189c4025ee3b0fe,
0x7d9fb1eca3b06bf4d13d6d43a7b8718185247c64945a810e6c0ae8b695fe1300010c0983d065f443,
0x61d44718ad86d9389d2403e06659f0048620020792a7e5948a7ea4b704277991e185cd3355f17c00,
0x82209246766a0201d696511a5492fc7e45c2342c8569e5d44c00216a7d75234000401281868001e3,
0x1318040cf15f4a88320f104084305f025ee9fc3e189ce798687c21c03e03818e3101fa4751e59465,
0x6b55f144f7220468a9a2928232ae3d3eda822e4b1180040dfa5f60f594089f85f000ec3f9c068a46,
0x17d807d9fb181ee9b0157982f0ae8ba61a50b608189065f44683e7e02046000513155f18800595e1,
0x1eca3b06bf4d13d6d4df59062001807d9fb181ee18815798f7419cd5f60f57c086b67e7cd6518000,
0x4267e5947557c627e5cd798532368c0bc2e9c446000276a24a3bda223400335b07cc750015f735e2,
0x879876a2093f8ab1300074dcd7991e09e092ac4c0004c751c481de3119c1181033c57d83dbf10408,
0x595cb7c4600018040cf15f60c83c41021094767e5944c57db07cdf172c87715ee86c112864364d44,
0x1e31304c001f67ec7b28ec1afd344f5b51a65566585591084ad105fe0f74c41020fa4267e285ee,
0x6b57f83de184c085967e1300070460601033c57d83dbf104084267e2284c75061798ec09da292c4c,
0xa3c1c118000c0467904c7104388830002079204c17d807d87b28ec1afd344f5b51a6556658559108,
0x3df09da1c3395f335b04aa166598d5104c001f67ec930e9c93e269659f00c4140426b3f40808e79,
0x7ec930e8463e1967c014040fd9fd7d4190354cd457c460018040cf17e97d2a20f595689fc0843068,
0x131033c5c36fd7d2a20f4aa4f9fc411a00f7c10c87196111cd5121e57d8d6a1b0a32890bc46001f6,
0x93d90012720c00040cf17e97d2a19d83d689fd07430687c1965118daae16629b86f8f51300011980,
0x70a0381dd1710437b9e38883e119d613180679f67ec930e8f2725967c22b9a4100c67f9ac8e02901,
0x9430023c595b6281183f018fe93dc2130009b6760d80802aad93c3b1027911800610bb0e80050430,
0x7d9fb0e9e37a9e5315c0689ce789e6570150500e151ee7c21ca28adbf1a471a8b62478575cb17a4a,
0x9fd2abc0981a18493cec3f90a78dce798d122e7622c00709c147462001063eaeb178005f50640d80,
0x9fc6823498744f84a9c0c4afe18d6d91063000ec4291d703125b64f7e8457ed802340018a0710dc3,
0x27d5f4a85118c00ad84c83c411080822c63708ec4291d701a26a16792dfa115fb6004c0020381c43,
0xfde37a861121e27982b054147b9f09de1c2b6fc118291e1c695d5d164460020f9fc42055e642861,
0x9d83f001c23b0fe70046474fa10a0f5f44600167448407e9807d9fb6b4a456a00a2d8918d7d0e895,
0x3f9c093c3f83e7f10868428457ed8003d2287181185e3120005f43a0fd0378d807ec61121e602814,
0x515c2aa37929a11180011a0381c43121d178d842ee0f3e12a109c0b424f43128601fb11446000ec,
0x515a3f9208ddf50fd750fc00119681060f7e9e15f43a601f67ed0678de56b4a423dce799c056a8f,
0x130460fe0f104420208b0fc005f43a41903179e37a9e570eeb74e07601f67ed68739e6315c070854,
0x81e7e709663ec3f00030372b40fdd47120778dc2610bb83c41108624750a17c40601fb9fca20c000,
0x43128115fb600450010a474ec102037024f124457ed8003d034321c8e8a81848c57d6a3028d11800,
0x368d43f66511ab65b9a7930460025856b031180083c410203f710439fc68119c2260f84a9c0b424f,
0x2b41157d0e90640d807d9fb118fb429611140070a0381dd17104323d1770dee845616b52857c44,
0x3c98a6968b12000701a291a4b1ec0a28c3fb048f70ebf845344f5ad6d56437d5f739e60500e9d846,
0x13144731909d44c002f83c98a6968b13000178fa845676b60057c517b9cc5117384a700b03496af8,
0x81e7e0220d1216813059705d357d53315e418046002136b55f800d7145ee969cc0b2125117316400,
0x12144726690a476a2da5690f5a869d6a028932a011046001735da6f120003ed0a599a8118ec751c4,
0x74444424c11255f164005f50640d807d9fb119c25ba0381f1291dd17108f45f0070e115996b3055f,
0x689c61020391a512b4491ec2128e1cb0461afd5f4d0c16d5a698d236589c49449001c25ba0393247,
0x5ad73510494312269697170f84a9c068891b424b709a842849001807d9fba39a5435a8164ec475c0,
0x5118d18c0093e4c6fda8081e685aa7aa01e17250510256366518c002288893c62000ce341e618000,
0x4a44e000f1430629d86057db0301f5a356a18c447ec0f8701e92651941bf6a02085aa7aa02517265,
0x78f7940d4076190740057d5e6c0c121df5596760821999432a20c57907b28ec1afd344f5b56a44e,
0x601f67ee8ea2c29166696a1c90e4384a1441118a93c4e14de607676594884f8f76b5c38001d00060,
0x2a0f4a802900045504468320f104080fdc410dee9fc687c0493f90745d017096e80ca86964774463,
0x1e63f5e41eca3b06bf4d13d6d5a6280df48e511997281a01191d573ced11800a829d0a0450017d,
0x9f84c510088365a5ce120b03f000491383f9db00038409fc3f0000801e791380080e079a7001d849,
0x131440220d5ce129c02c0d25a11800144d47b8460515c7c01b0fc3906647945c26881f184ec711cc,
0x19a06084227c03d892196484900015051ee119c06e1a23ba4b1000a9fe7603840000ec751c47327e,
0x124ec3c8467c9c4170719f84c510088365a5ce120b040001c068a469447b28ec1afd344f5b569923,
0xc4a46b5c227c2720f43686e306481d000ec3c96e1224c5100a7245c7c2699ac31118007084079861,
0x505fa6cdbb601f67ed0d405ad6a1be825665ae000a506a9aa111589a2c3f1020381dc4119c06e1a2,
0x7d9f9c3d805b9037957d83d849fc418ac687c10c014830f64f878440a4000a8305a41d758dc5ede1,
0x7a65978200a80085aaba7d8a69da197830001e587afd1124f0a80054b0b70a0581ed43d5c410dae,
0x104081a00f7c10c870830f4629d8608e82a5a5765ee69578190c1bf7164f86c4406218a4a970358a,
0x59a6f1b03f000fe241075a4c37e50d6b830000ecb50f5331d16b9f67e6476007040cf15f4a883e7f,
0x7924d919ce0c03f101f6601033c57d8320f9fc6a104081a28d4301e18a760a8006bafc100005cef4,
0x61c6a4a9eba34da3341e0c1652f2449fc680fc009da7e1a0439fc300020381dc410dee0a9c06ade2,
0x1f67e58040cf15f60c83c410210c0fdc4b70729f85f9b271595d67343e1c244b383f000feb68e6,
0x59e359143dba22467023001683a64512000178fa845676e245118006001140cf117ce8595cd90c45,
0x7c8439b0720acfe08d80115039f97d83c0808c007ee8b055eb8f587830235f50654c51284483e846,
0x1090a4352870a076b9f9936d0710c34a82a0013f1d02a7090a3bd69701ab789e4919ce0fdae101ee,
0x4b88c01da19c61670c2a002d479d840fc00701ab7902a83d7d0e9037ad807d9fb101ee0542a00041,
0xfc000fdc06ade2792467382a812051c41f821c2101f67e43c429809a8c7329033c4340b12a5f4a8,
0x4491b84cfa1ae145743f001b26bdb749c450014256cdd108005f4a863e0f4b95d048071fe76a341e,
0x428ef701ab789e49181f822090f0ca9a8fe59a730fd0640d807d9ae314ad71816a592658c4510956,
0xac2b114183075b10a423372b40a83f5a50a435c281dae7d8436009640e7f5f41d00204814bd1c5c2,
0x96e1964c2a001734c1a55ad71a58290010d4909b31e08b0571b0d50b1023000010080376ddc77ecc,
0x2c1542c3b103f00208824c741dd4329e44e5ab731ee7c871810110f441020434327e9208822827,
0x2288896dab68a46118004c03f5d8964ba6e819c974539108000a42a5c43f26d077509e7b9397302a,
0x9e489287505a26a51cd78836058006ada291848001f09ac310c400604969fd2e81041020434327e,
0xd8009fd2e9e26e8120604441020434327e17c8a221650c43d20c483e25b731939b302864150d68c,
0x7884c001c9058687c0830d9cc41d6ba5a94a5c7f06e81124007b87181011020438727e17dcd5963a,
0x8e9cd14c0007c2594050001e29381f82209a581e9d9657e9cd8e878a46e96a5b568d15078006adce,
0x2f8789429268c5d44cf3354230005016609180006c9b76b115178006a5b5455296b0cf4f459001fa,
0xa90a109a55b846b04494e544751d180e065cd2e049f041c0730c701301e179424f5b55546079a1c,
0x434f56ac4c79139718ad7b871810439b02f0ae980b579821305c462001f67e58040cf15f60c83c23,
0x2f8789429268c5d44cf33541e0004c399d94e46304e0417c431ac007ba7f730687c10720c63001ae,
0x3bcf51082a6956e11849b0539511d4746038197341ccc4b8127c07001c1e179344f5b5181e65561c,
0x61d078ac70035e279a92178be299344f6506d5a344d1536c23000627d9f908d8040cf15f60c83c6b,
0x6957d8320f0aa0674539724161a1f00d996730f8058001c413049f008d96730f80a8004e5447518a,
0x9fc63730687c0834a8cdabaa20ed6aa52971fe810e6d79382a000ef3d5e76b9f67e5816003f40cf1,
0x7ae3d9b1900ca82a2c380624e0c80040cf1490e60d8006b9a57d98040cf14317d6fc6b7e85f10dee,
0x22038003020a83220df07c8102b43e7da186001440e3d5f4119fc2a001040d9807d9fb101ee05443,
0x4103216d9085e7d0302a00041020050a9f96b8407b9f210e7e0e1807ee17054327ad960a80040cf1,
0x55eb659984103a831870b400688480aa0d83d7d40d807d9fb6b8407b9f20550d10deb9b1960b608,
0xa35659f8302442094c3a000432645f9f92a73565334bc0e8004349b410360c8007d9fb6b8407b9f2,
0xb58040cf15f60c83c410210c0c9ae605f97ac6b0e8831c26b0a8000e9ee9fc637306803c6a4a853,
0x911659f83070eae0f02d689a5942a25aa94a5c7f066810b4004c2531a820a342d002048182a4c03f,
0x9cc1600057082099cc1b08000aa2975a83a001300fc6a25a994283c1ba6a0c0001040843085110cd,
0x83d2e04c120346b7c063860830d92a64deb2f82d814070c1a2121a52d0387ea760e820a5a9406c7f,
0x2b5ee04e0f5f506314514ec1e0001e059ab131e2791397182a1c4ad7303e7d9f986d8040cf15f60c,
0x131875cde70a800381cc521871a9737968d6ac4c7896a535fa73420001807d9ae3d5ab131e44e5c6,
0x601033c57d2a20c4d92f63c20a08200004c744ef0b400079033c57d2a20c83d364bc137b8204e537,
0x80005f4a883d360159285c41001033c57d2a0e68312f5214d1a9cda35fa5a830000ef3d5c96b9f6,
0x719e4104ad7b906314514ec2a0002a812060b539081ab121c6789e40c1807d8ad7b841418c51453b,
0x9ac41001f29b0831c907108006b8ad7b9f24350404cba9f44100180079f6812066b82d3d5396ac48,
0xa0a78730687c10720c42001ab131e279139381c65214d338417e46304c5181008024427312a20c70,
0x751d180e0641ccc4b8131c09601e83684435b9e708c200024e9405e094be821e64d0c718043001c9,
0xb6063e0ef0789840d2e5f41e000200a9033c57d2a20c83d364bd8f104ef3d5ae695f67e4424e537,
0x40d807d8ad315ee4ec51104005f4a883d3626d8f42898726780a8003bde7261c95da6e08c007504c,
0x601927da176b894434440010640d807d9ae3d5ab719e42b5ee314514ec420018408dab719e40a906,
0xfc1e4e4411097d2a20f4d98f0c0ef3e1c973282058006adc6788440c03241dae7d9cc7b8990c000,
0x41903601f6a2c7b79189315364bd4b38020002b4610230aab640d80a2d894d9483801e0001608130,
0x83d364bc13049ee7c0e063d961714ba05e7a5d6e5a8236c1146a9e2790508203c078007d53e08c00,
0x1ede27900d2b62b714565b9fa9416a2942a001807da8e5a8236cdad52c20001c907ac128c205f4a8,
0x63ec128db2080f10a9f90c1ac789e40362b5b850822960f16aa04230e5a193820001153d9bd0c000,
0x810640d807da8b6252fae6b7ad2c128c7b790c54ed4b3841e0017d2a20f4b9364bc13049ee7c098,
0x6d5a391a4e6fc397e83aa045c528861611c0a8004c6cb4c93551ce408c00531346d420002b207937,
0xa58235adb55b11c104007d9f9601033c57d83d2e04c12035f02622bb056eb2450822caa583c5ac23,
0x16e14208a596b1093158e105d0ff4717c110006d56c470420020f4b813034988aec15bac9142ca,
0x789e41c42a6bcad438cf4e8862d9c77f4415f5036004479d8424e20725967c00d834339e66b01c1e,
0x7ba5025e1c5bac9b28236d56f0a8960c84100222900d52193a0a8003bcf53e1d180e0669430079ac,
0x242054147402a87048000be4b8130484d7ba5025e1cb26ca08db55bc2a11800746062f92e04c12,
0xc89b129814aa1c7a8689fc51274094327e3362652d6514400b06c9122ca5bc23120009425109c49,
0x83c41428fe398491196b5c429826960c911b0423b26ca0580011a0402051b0448b25b5b282311800,
0x1256e428fe5c56ba581e00183059334f1d4081b2079a2739e27987b6b1f67e4f63c18040cf15f60c,
0x39c29002c1b26ca079ab0fcef1796e4d13d125b568d1544cdb078004cca36c9ac08cf66d5a6455a2,
0x7800b26ca118003d4300c0006acef3d4f8179844d13d0a5a31256e97a5c09c410003036ced44cf9,
0x3c030688495b90a3f9718256b09e96695114c4231198225de89757726a6e9de7f1cc7c5fa634e880,
0x1044968946b10510016f519315b977428fe9b9715ac18a5841001e27981e10533081b21edac7d8f6,
0x3f9798417317c005b90a3f9718256ba59a544456001f67ecad7b81514c006ddaf7d9f960897c09e8,
0x53ac1696c2115277e45125d82c09cf105de144004c03f17dc95da6e2609641d0d5ce105e4600010a,
0x5dc419ba509381a7c839104007a1de73c5600053181a21256e1590a3f93408d715adb26dc46a5921,
0x99a1802c0b0010a3f85f4c1a25c56b82696695114d13108db26dc457d9f91192149d4ec089760856,
0x831cf5fdf802c005ad901fe9695a8d695114d0236c9b7115f67e44649f02b0582069ee7c8922683d,
0x41e655ac25a580b0017182081a040b41cc37e5ae2b4454d13d6d5fe6a469472961616c4e0568bd88,
0x71851105c902d30181f65d9ae2b67c4342f0ad79a600b001a25ba509464e02d0d6b9a57e70230d93,
0x97a4e09c258205a864cb990ff650188f2965b02500134519b7104005e49b8341a001ce4f1396ade4,
0x819f00f41a104254f4516a6099781f094000c0cf4a50e6f451001b26dc5e790305292968c8433e5c,
0x2601a26d37726792e83c7c81a001b26a534104004c1330fd76331ae7d9f9259811826e4e42d1284f,
0x6bd0e33ccb4e91c10858209fda05c7724ad7b93704e0d5e460001ae31df917c004d0236b1e411ac1,
0xa0462524634e9cf1a4cf8291c622108482c0680016084420cb2187342e7c1b463001765e67b18800,
0x5ac8247281160600017182209a596b10430069b568e5017d3c081d1819ac790d67c24e181f90ec39,
0x4e66520df060410b066eb0d76b1549b1863001b20c12968dac7924e3313c7460614051822964e8cb,
0x7d9f991c636a609944508120668c2d0a539994837c193043029b8170c44e0a4000c051819a30b449,
0x5111e04819d14f265331ae7e44991c837c1f20c4140f84e8603c8201705c006d4604f420331ae,
0x7b8864217f2d61818dbd75ea918c004a6671be10028065d2767b00e18c006b9b77e54e20df013c60,
0x4f1d113e067c0504ba08170637e5af58e0d43813271ee209052b6812d4170003d2103ba067903413,
0x7f5c72b5ee04e0da3d63045a38f8490a4000a5344c4236c8460c2c16b1e4261849b9764dc174e860,
0x72a61110006d5a34a449938cb200397c1f210a64048678343e0b2921e23e86594108006bd0e32c44,
0x1093108c46b049813df04b8841706032d085fd741100b0010e4a5bd18000842800d05c001ec778be,
0x5c000780b3bcf53e0255b9a506817725394ddd18197614208826961056b0c0514f53a6b1e40a5f9,
0xb18290013c539b7094003e1e76101e001e21edac7d8f612982871e804a0d5e81a0005073a9179d8a,
0x919a56d6c50a58a63692298677c24e140178205d332961e6201800d83ccb030044226d1601700149,
0x10a08092922ba6e1693108c1a1181a000c832cf910800738613e1e70c01e6b1e4b0446b0c2368ec4,
0x131bd4cda56884912181129ea8701213c148360f41c332481a4ddc68603e0f5f205c001e50a18096,
0xbd5c60f5f04dc128347911000650b87a16f4c4235dc469b8970680005de27987b6b1f67e4303d8f0,
0xbd50d7183d7c13704a0d1e4170013d4e82505d0d3d5ce131e2799331edac7d9f9688f63c04906b02,
0x41c928603d0f9f218c00134124361c1284d002c1120466d423120001e4e5834481345a0001a05f02,
0x7c21c0f44b8c8465bc2305c00050d641c925fa187a83d0f9f219c006f58112860529ea871c6050d6,
0x1198225d2e2497e861eb99c0e028069d84d001ce131e64cc174e0481360d83c7a18d0d1693771867,
0x5f90713400169f20fa3286177249073f8987266e18c000f483861072485a001f00f4838c9075bc23,
0x6ae4e1340005d3c4e5b76ade471b0206938136c1118235be320f43e7c8170004d04a0f18c147ad84,
0x19061e814c03968a4e0e40004a0f18d7e051eb18c00b06c311823b11a21265079869738f94f0c4,
0x2e20aa05d5640f97ac847c049b49a24c0630013818df00f6325dc5c0e5eb125a24c2f71b9c99ec63,
0x3c1af7d9f905c4d18d334f1a2739e612417001b7131ab789e44e4508204271929c08c72050718d94,
0x3564019c00822911b863000f53e1e7078516f6c3b12c50a58a636922a608a445f1e53c144000c0f6,
0x649541bc0040cf10e0e65894d3a83800210a606a0ba94a4857066811b4008f4147c23b20c6b00011,
0x50c71002c30fec50a4631405b5be4219c6b64deb051f01b46ea647f1aa129a0386558c50c6d0019f,
0xe1033c43663ce66fd939a1fa7ad860e849838a76e52d0e80050d5466c730007f1aa129a0386558c,
0x4e18b1bc730e90720cc77c20804a0d09033a48170006daceb20e9f004a0fa957e051eb0e80020d95,
0x8296f609f80e80005dac788cf73d0e42e0a6bdf67e58211823699a3918516e9ce4a53c4e5c6c0994,
0x834400f9f67e43330e6b0e8f63c0515bc5091e0801c3c9e407000568c9941440068ccf73e4e4390b,
0x7e5eb6b8ad7b90d04c15834ba9e498b06c30fec5689b50a4499086e8216f1990b01c007c1f286812,
0x3e5970e800045828f621054929083f6d46d000508228f1b8114c23d688490e80041cfe7240720d96,
0x4e0ae04dee2e6923e45d1b400842120b056001ae2b5ee434138360f0e96f1586d14e8b8f58b35538,
0x9ed772b938652541d143625860d900224c65a2340d8006558f649031d0000b06e434602587a9ba79,
0xb157e12ec30e8000e9f67e70220c3d1456f142080ec560e5eb125a24c03fbdeb3726b2a046da466a,
0x7ca1a04a0d83c400f9f61456f142080e9937ac49051a28603f248360010d1b930689b5124297ae3d,
0x94208a59eb1a4811b96c421305242963a12b16c35fa0f04c127b9f0101f90e43a000f63c1a60d9f0,
0x8416f04c127b9f014049820400f1f97ac3901c00b05827d8532b5ee7ac1383d7e1b4007e16f14049,
0x4a0d10ec56d5a50cca60a69262807001ab719e2790070d9a36e8cf73d0e42d29829a61b5f80ea0d,
0x68ec1b0c3f10ec56d5a5298296298da48070013901cef3d4f879c30078cc6b9f9659f068ec1b0c3f,
0x83c36001f08e4840cc0061d7e830170004405d3401d330800700007130ef3d4f879c30078cc6b9f9,
0x9dc330013a06b027193705dea0cd6f08c4660a5f09e5d268867b833001e80cd820522c0cc0024894,
0x4f0207450a3bc613f9e2799a21edac7d9f9124f63c0480d833190d24c423870771181034cf92687c,
0x125a2bddc925a6e10c0010972820420018225de882842821724c4775ea0d270f92687c9dc3a00133,
0x118231904d0c8421443d0f9f20e8004a60a651381bc771cc431aea525032861957c83e0c800605eb,
0x20d888492c63844001eb605848f5070440f5fa7f108000c0f63c1ab719e2791af349f67e5d2c083a,
0x6506b054147c1381bc9620c739fd0765474038389b438000ff111725b29611000779ff650147c138,
0x918491910b485c90e1277f4965ca089b8cb3212c20df20c43c022790e00069844354cb82172779ff,
0x3fc4800127439fd1113168ec45ca08125a5a58cb1916c3fc440017a8361027174414440004608da3,
0x271744209a7b83e8606b0518199c069fc9625d2103800038069d806001a35c9a682049a58cb1916c,
0x2188332d383e107a647371871c09920e000079c6c08420e2c211c446084b77a0a121315ea0d84008,
0x8229632cc85b108110001246442c3849dfd695728229632d6c3fc38001af121de7fc15051ee7c240,
0x64c380003d0f9f213400190d293a3d3319371b0212c005ca08a58cb3216c4204800127439fd69572,
0x11444001a39183849c446b9f60fc0e0e0006bda67d80eb06c30fec50a4387ac4b42c487fc671ae19,
0x4b04b001725b2960e800190d21263d0e0006dc3a6b1e2791cf111f67e40e13438b04231180e001ae,
0x8217219c0068e460e10b12cd51ae1811c05835f85e972821491b867000ff0e9de7e2c16157f83c9b,
0xecf99e4b97b8091b400434f549ef56adc6789a619cf0144d20e06b68a184c03fb1094836c2a946e,
0x3486d125eb865931b40068c30719a2c09300fd9310843bdc271dcae7249694938a442ca48267c05d,
0xff02866c57180f0a4f89b98a2bca6a486d000641b4f6415a334df0124830edeb3e1070e5ab0e400,
0x831c0a67c292040ae9b8100018164ec1b0c3fc0ac5718293e18a634a6a486f001eb10993b06c3,
0x100fe5225a6e2ba915e82c4e292099f00ec5d9e505025ee2e410000570410704000a06820f071,
0x8269615839484f03fdc968c699406d1bde76adc691b021c4104c14915d7a83507014837c21805010,
0x41c6a15e940e40082299a705b022811fd0720c709ac3900130524291dec5b0c1e10c26001720ea08,
0x410e42d298286434982098390fc1e71b020c81000039724ef719a2c084964deb0e4000e4561c45f,
0xc0864061211c4969b82641c837c8310f0089e4100006aab16c5d28d4e0926461899c140280609800,
0xa946e821720980019dae7d810779fd7e18204000041a5699300fd0e3d81e109815ca0868dc615849,
0x6acef3d5e7079ae7d83f6d5a51bc31000106d5300fec407ac2719ba7e0f63c1bd3490d1ae182520d,
0x40003bcf879c30331c91bc831c1f264da39424e91e6bc084e0dc1c8201c001d23c1a373de279849,
0x6ade413426040006b9f6041b56f43f3d81e6e81000010791ab07ac1b0c3fb15a50a41c0400013410,
0xb10f63c2c2698d27e23d0541c26c0941e6c05c2f0ae52a4c2709800836a51ba085c81c00031040f5,
0x9b01c0003fb12c27e0277ad8405d0709c000541c26c0941e6c05c2f0ae52a4c2709c006d5ba4c03f,
0x6981c4c1496883842c4b1487c7e26c5ea0d0241c000276883842c4b354528f5f805572070630242b,
0x1e04818330b5390393d094070000e4d0107e5ae434f56adc6789e42b5ee071d273cf00380009927,
0x98006d5da0fcfe2481c000ef44dda0400068dcf78a516acef3d5e7079ae7d9f90fdb56946f03800,
0x9b41c098274710215da6a5c04001914e18863a1209c004c03f249073f91c261c96466e4e0af84988,
0x44d8a6343f68da594692298040000e3b4f974a06198106ade21401f5bca7919e9616210360f03004,
0xfec37e1b5696c55c8296298dbe212a4e920a0a9a51185b00c001d5011394dc4c760ef3d4f879c1e,
0x6b8ad7b92c044d98ec19002d7066067c02404000298a94280e001073f8a6034003d4f879c1e6bac1,
0x640277ae0b365f01ba10175744e010002970340e04019a041b7c02209206038006407f7ae9436c53,
0x40006407f09deba560b365f0c08561b8745d143aa98662503400c6501575c0e26d1f10640004281,
0xbe2da7acad7c8db20d1fa55c91fe810400004019a05c90611fc0a1b36e950fa3d1aa109e82181834,
0x3f9c9a041b5d1386460b1b8c7835f99ee6aaa8082b5ee2bc090ae7102000842122c41b00010494a9,
0x20df05b0d9051f83e61811c1b0005b26e7906c00b06c37e2c55c96f0a4fc5b00e695a64345b04107,
0x1bc96134577ae7824a18155f85c96f5b0fc0700041cfe03498611c97acdb4701b435ae695f9a5c4d,
0xa64565d0100028c8607e2dd38088007b5f85fc21000ff4086481866078004290d725ae695f67e40e,
0x36da50623d86e17045ee0f80e000576407f039eba35a5698db078215c96f08815155ee040407e549,
0x775f861508414527b9827d84006000039dd7e185b097f83ec526c294b01736deb038005bd6c47c0e,
0xa481b0009826cba9e410000428f5f66b80e001a29440806c1c16c36042817240e061725bcfc02000,
0x6996f94450819a33480e36c533e51c365f005ef77241b4363b0400e001ae10df91dcae4e2931742e,
0x14cad7c9eb0401741c1c0004236cf9365f0041078ec170440f7ba539fc407e45a0280603c00408fc,
0x8483b1a84ea3406168100001c1080f36c433e4ed1dcd97c1380401b1759741da60660b1c410001f6,
0x944508120668c10435ae7d9f91098110cdb94c6c2b8f93b647365f01dc8306d3841da665eaa82c2c,
0x7c8d90512ca32182be120a2990f27904805810050008341d2c364068328d1a8060005a0280601800,
0x4b0d97c0067e5ae2b5ee8ec11018006101741c0a001ae7d9f9259811366e7ae5336ced68e46019f0,
0x1800021300fec4b09f85c80e5b00a7ae5336c53018124290d724100156f0140026e0da706e04800,
0x789e44e5c6015b56e9300fec402ac27adf836c535c8ed5bc50bde0672406409bd4340f010005b010,
0x55c9dd7e0185fc050029c82d855fd080140002c076c841825344f4044cc20010000100c131ab,
0x65c0a001f614dae7ad845f904020003d5e76b9817d807001ab719a278a5173ced3e56f7a62f65c06,
0x4363d278ca83e080540536c52a95f85c805001d573ced3e5d28181383c082650d32a081416f7a62f,
0x79008264114363d05405111f913483861040d8050013402805014007d80883dae2790d0200026411,
0x801407014004f425028006b8997d8080010d3d49e835ab7917932a084c17101c0001dab719e2,
0x9b008025f8909d50184101c005c96fa710b75406104090001302604020006c9b708e425c96f42c07,
0x689e432a085c4ab94007055eb8f596045f641045641346d6c50a47261e7a0240001d346d6c50a472,
0x689e4c09937ac151240732856019725bd293f0415b28ca5028018007e24275406104060010d3d5ab,
0x64d8aa0a19054070c24268d721250b5bc060004136e8c1f82e84938a4828176944205801c006adc6,
0x220d7257a0b2829f13815cae46a921740b0018a61c63a451a4602c5ea924e05d01c00018ef79dc9,
0x865c60543087dc702c0001a08826961584102e42055eb86593018005b00779dab7907232a6c42929,
0x16407000723290a725769f00c001f802c0c6adc6789cf3d85102c003bc305b9a373de61240c00302,
0x7e19995930180002d295c80b00208826961583b1040b5b007031e46acef0c1c95b9a31884979a65,
0x30005e50a725769f00b001ab17807001346d6c50a40601d71429c95b9769f0b002c41a4e510d5e6,
0x19b26dc23b142901de2790729b0088340b03015908481810ba946e8216f74a0614004001eb86593,
0xddb771dfb301dafac7b02c8058047513c4e5cc7b9f202805b043fb0c46025ae695f67e4110f483,
0x52884218f901c0073861794f874606636f814065035016958aa4806001e68707d0528c0140000402,
0x8db50a96f125a2794f86580600137019e2798056b07b7d9f91f4117ba8c050547c2c18884608db5
]

private def ch_0_2 : List Nat := [
0x689c6947025bc1a87c08001e53e19602000019e2798056b07b7d87d3c0f6045eea3014151f0b0446,
0x5dc359dc09001b50a6c5022c1b0808002c3150087c0d83e10768a515be2c24a0f9fc68020000f408,
0x3e18402c00b0446b0c236d6c50a40a001e2799ac1edf67e4f03d8110213108c46b0497608547a28c,
0x7e454870f03db023601a41d384eac60202397c4660806000085bc64b160604e0fb08928b008001e5,
0xddb771df076beb1ec0b20046c5334f0206a209751b201c060280b689ce719e279a51025ac1edf6,
0x13c987ec50789e6a321c6b035044f03da77609777a007001a2739e26b07b7d8f697d8201c0000402,
0x1a2739e279a516b07b7e4545b8f6a30fe6982e8496b0a294020004c423118073b0f87456e8189f,
0x751b20197101c083b0f87456e8189f13dfb9445078a8c871a31edf90ba12128f60a10169a945ac07,
0x9445c141e668d730147d3d90169878a4c08000010080376ddc77c1dafac7b20046c5334f0206a209,
0x4000040200ddb771df076beb1ec0b20046c5334f0206a2096c8065c407b040a118237456e5da06,
0x6a1d46c80601ec10284608c083b0613f9e2799a20156b6b07d944f03da8c5bda60529729cf98e4d5,
0x40200ddb771df076beb1ec0b20046c5334f020
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1019 63 0x8000000000006d000000000005fe00000000191ffc00000800000000000000000000000000040500050000014440140100000004444404014004000000000c602b90000486400000000000000000000000000000000000000000080000000008800000008000000000000080000000000008008000000000000800069404e08a0083e4883f0000000000000000000000082000002400000002000002606600000200002200202020000040042200001a00040014e05820020800000000000000004920000033803810000088103a8800021010019818010010033001010c004000480000000022002030e2c000000010011040000000000000004306000400400082802a32900000000004004050a3000400000c00048d124400004602240008004024100bbb9bb999802596496eeeeee0086082186eeeeeeeee0010000002eeceee62602000225820960965864924904d0ee6ecfde101000002c924924924124924004924300177777777777700000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000080002000000000400000080442182116ac24a8868222ee2e22222824808888406444440020642e20206c6cc4c46422260206222acc0840c88c4a402e4c0e400a4c0ac222c40ac2eacec24a62060241fdde9fe7ff7dfffeb87
      ((Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 129, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x5f9bc86030a580076cf95f9bc0c1e4862955c93651183a5800a51862190ca54003f4fb2218543294,
0x71206086626269871dcc646990019966d08a600055c876b9bb5f977862970013767e16a595721dae,
0x65a6205deba62690f0376d69a0019f5f97b6f216861eb58e9567172a01364c1835e27f87d3454c65,
0x61a9aa68009c0ea66e9c000b42d5c9a6c0021a55a691d400bc724502d206a68006458b2260b83821,
0x286a22894c93550cd44c8006f1be8600e01e955ca804d9309fd34a6e060845098a3905d897ae9c,
0x959560225584400624eaa71ec0f83d6d5c9635434992f6299316d1a52a115c51a00192639903b943,
0x58e16a6a1159dab6198572a41001475f6945c978a01309427f4d29b81818988174ca84469e1665bf,
0x3a0392098d83294001775f975791bd58e16845676ad86615ca84400a5a9776cf95dde45d6996f641,
0x95a4b021e00ce96001e16266299866725580eddc71c5264500a580059dab6c5c77299163dc936500,
0x9580079296a58004310f22299001725e2804c24e9fd34a6e0614018a59993bd9b7b03d7246698989,
0x726060629a7858963e6673d58a6800664ef6559b831ec0fa566258d999fd5629a001bf9595602255,
0x5c279700c7a83e6d5434992f64d8a1791745c005ea96a6a96001e38bc33a7400a01309fd34a6c6a,
0x7dc007251745c00786566669a00117729996559b8318d7f43e0e9ec45c0055958402669918b77420,
0x62963aa9a45c3d0ec6a77052401917dc17469ec1999b9d46a002629986671859561f703c0d0c624,
0x6ae946c5c75f4da6453640172220f51a80051e995f5785ca4e9423f8f2804c27f4d29b4ca06a1050,
0x7902984400a64fd3ec88364f2468005f5365d9e45ca99368f23d48845c00845ae58e1667e9d1a967,
0x2a0001a9374c59f5fa7e859ae5720645d1a845445c9e3924331a80059dab33db1729c74d98f72572,
0xa258e9c6b9bb7ad7b288005e9897ae669895828a1667c508f8a8645c76659b3be75001003a0a8,
0x86753a8a28599f1423e8fdf772956561009999105e697ac3c6d4372880066d957ae0c05d8d7ddf7,
0x4d9305e0a26ade17dd67729c736591400e8738820260e208006b9bb60df700144a6a809fd34a6e06,
0x420005e9897ae6698958199c92f11d6448971e0ea61962f0006acda7dde140167645c72880046972,
0x956809fd34a6e06084bc40d912260e6590871e6954d5887e6667c178f9eb0f1b50dca20019965508,
0x7057e6f008782180c86a000f91a9bc6f81078032792182088628a993c8da1a8005c9364c17828944,
0x55dd1041e00cc325964c20800661d3379573c9c036882000f63f998741d3759a69046a55c876b9bb,
0x25ce224002f010289d091c0e42000745d403a47920082f000041e091c3201a1828800209d7619c0,
0x1bc20908661d074c89860305da164d99f7dd375516187089000863c8f8364da3adc06596783889,
0x814890019874e41368f23d488904003c1c065967585b171d374c59167e7e5721681a08191873a241,
0x5c97679241000895f5365d9e4904e675d9661973701374c5676727e6c5c7645cc63dc90f5fb61d8d,
0x511789a5ae70173791779d4005516185669001ab225846b9d755198905365e21587d6167d3722400,
0x3e0f26257430a62086061914fa6d042109f82e96001e45d9365f5bc0c2168719f551bda500090536,
0x6f21804086954f86266699423954006b9bb701c15cd7967d7e6f0084c54485a1f9f9768608721a55,
0x931966703378208045b961df17cc3e079dd7ed8b2d400154b52d4003c8f522298000b51e6642d400,
0x74da6a529655157585374c54467e7e5655c5da1687e065e5db9557da61621c0646e94f71d992d4f0,
0x56c0081a0c0615b999ba6258d7e95b000388181805e66954000e43872438001ee7d00d7c400661d0,
0x4215b0017d4d9475d9e4671795ce1f4c67e566557b03d201c95255b190b38e8f8559ba7c591695cc,
0x6218c3b9fa0015565dba6458f731f1001bc42157744107803359432931a5001d074e9855d0156dbc,
0xf03b6d5c9525437c4f22bce81b6670c5ed68e946298c3b9052fcd754696001264d684a1a940018a,
0x934e8644380001a57a666e991625cc28000771dd994af15ce87b0a00e017834380015f771dd9947c,
0x2015e771dd7b2650f03b6d5c90666450e946298c7ea0f0624d62d8964d1c0e0001adb5281dc0e0af,
0x746200cde0040116e69640438555976e9c77c591725cc0eddc6241a99838001133c9990e14971cb2,
0x7015456da55f53651d767919c5e5734c64c9f9590e298555976e9c77c5917243d7ed87636050e000,
0x8617321dd174d31041e0018859f913950f26656471d9119ddc7309c625749891c0017d5f94728000,
0x470009f9422d4006ed375856578c89000899d4b5399d765838281bc4211c511735dde40e0005d9e4,
0x15f566659340056dd404032781a50000e0c23a56c0078de40c9d4038308e942001739a5e470177,
0xa603058a6271c21192069d400399d74219c5e5eb5ed1c4c5a598a4d701c1270607740f0949f80060,
0xa5800792965cd616ba96001375119f5d21698962085c781864a58004d9475d25b1819867dd074e16,
0x5d27e6265b18060000b5626755e9eba58e64219c2267500198741d3a62960c21667dbb4dd545861c,
0x5861c1800058ce37dd3638c004dd3167e7e33e163813658a0671c643800075d082257960d1c4d931,
0x611ae55ddb041e00c9e4585724dd314d93033df7000fd3ed99796751819874e98380e38599f6ed54,
0x198741d3699f79d6968599f6ed479a5787dc000c163791ae5ce96001375119f5c9e4858309d400,
0x7dc00421ab610fb79589420005111e5c9993ede562508001bc181f775d08610895e51c511425c860,
0x5e9fb635878143900255819ec0e5c92018f52439001ab610cf59cfb795c76458f7243d7ed8d61e05,
0x671799f9c05515985508936669950106a30880187dd4447972664fb796980e55571d9163dc90f5ec,
0x4218f71e740addc9c95e7ec005d260565342c90863dc79d1640ae727dc00726680ad08001374c57e,
0x225017edab61167604fb795c74c28063e7f421342c839000b547947665783ede5625f7a027f4d0b2,
0x57211818e0001fb58ce36ba98610e30021667dbb55161871fb000e675d960e51c5cde3791795ddbb,
0x61d95821e6000e3624ea7298755a1040d8b38c0079a56220e3001ab38d374c4e067e7ea6216611ae,
0x551575655c87e065e5db798e35ca985886471c64001e3790330a5c98ec280226038ce3001993be56,
0x1c390003818039661d074da6380b5191fb58dae6edc05f838001374c54467e16191ae7017e19000,
0x91d579355f771dd8803c81c1c065ec1900004407744600011c5cde35e5bb225548b61d0183374647,
0x8040f38c00271dd27d8b4549c000fb5d17a93d8996e6203c9c7749f09600380005522d8880692060,
0x18607824721dd131c8533d842093638038001445c8e0216543c913590c8270e35d1899888500203,
0x7383d5d18904e627d45f17c001a83875998399d70e5374c59c5e67e191c07057e6f1eb509a55ee18,
0x8657e605c34c5426967e5c85f38a071adc7554f229156781d10445f000fd3d5556c5c7645f1725cc,
0x45e00cc6a00165a02615d082000f3755548b40691c606e5a14dd81a006a001ad6ed83685b96f936,
0x2c9e3791081a80055d65745e078e17041bc0eddc9a05209e71214009fc6a55d5f744824dda16e619,
0x91c071a8006ac5f59db171d917318f7246a9f9304c53434c5f001891a9314d0d34d885404f375573,
0x562669941a214006458f72485214003f50b159a05560771c7f270003cdd55517378e2d874060cdd1,
0x728ea5618734ce006c19771dd2edb5070377b08500207824bd658e93800099a65068d300189215c7,
0x6fdf863485002078243c2f5dc61c1e6dd15951ed3000c72c0d961130001b065dd7b01c3880078485,
0x44106e5bc585a151d7d271785ca3f8f2809fd34215a065ce566d9544c1b389dc994bb0edb556059,
0x2f46b52513000854dda16e619271d155cf3755545e62221400044337809c0006a55d65745e078e17,
0x4049d2740065d551c1c76c591731ce63dc67241303c3d7a9f55e913001113d51381ca1275dd27400,
0x5c913950f5275e6525f1771dd2ed8b81d152849d0009e81ce02f4973a5f1001911adb53a18d79800,
0x63d744226098cb2261345080078d735c8fc4350b5d4c265d5599dc71b43529e041b4004c54450a3a,
0x3f4e52058782a098158b284266dd8d4d1c7200b2689087d59b7b17a1e8e31b40065d5571dca6c989,
0x1e1951973940054945608e30004c5b0ff130001b4a5404f329d795cde4889762114295111558a4,
0x2c26850e944bd931894a84c4c29c006458d3a0e800197555c77299163d7a719c97380f0f4137a944,
0x395443a0a7404f35ccb277de37910850e944bd931894a84c4c0e000295e35ccfc9157599c2729ce9,
0xe1a9669d66605f2d4856b5bb685b96fa195f89c745d470c0e2746d4da805f67f4d06c4c9b581e84,
0x291e01049d0016a5c9df2140063d6d7186d001b98649c17c003cdd51a97378dbb0cda18644c0027d,
0x6f03b09e722b0c8538a7001b98645f7444d24c132955753e0499c6e29c003c8dd42c896861917dd1,
0x6c86d73ca7604dd6b557595d1781e385e67041bc0ec279c8a7000a7685bb55d65745e078e1799c10,
0xa7404f37546a131815cde3791bb685b98644d290f2965975546d73d4f0acb29c84c0009d65d55,
0x88bd81c4c001013cdd55e57e8895470c0e91c413c997555b21b5cf0f5f55e9837a94f088bd81ca7,
0x6607130006a44c4dda16e5be17dd17504d24c1329c9d55d97555ad6c86d73c3d7d57a60dea53e04,
0x75d5422579472154c63b564339ae6709c9d001d66604c398f675c394dd3167179191c05f9be7ac3a,
0x5e5591da1a8566b2c82799ca40ccf22f1bc0fe1f955ec0f5cf59d4f68cc16dcb500157745d3660f6,
0xa112f1685e3e8b5001d074e0e8700ea60880247058a2373c0c6dc2b68e7253cb2374004dd318ed9c,
0x2d5815cddf78de43743f018f2a61d1321640c9cf88c2b7700c6dda30794f814b250e6ba515962932,
0x5655c85a1f9ae065897973ddb0a5e40cc2799c4c001637ed1a000f9468dd000e63d9d79210165954,
0x2d400214fb3f56d5d1c672e5b1319a66443795c11b589274b5661d074da6a60dd5511a4dd318ed9f,
0x40cbe2c54f7fd672c4003ecfd376985b5c666443551590a0b37963b87e5b625799addb0cde399c27,
0x2d400572062d56a77de201c081063b8ba46039545662387e5d5e47909ddb0ce670c428719ed5b4ea,
0x9c97a0d9ec46800661d074da62d5c155cb146a463756a2c4004dd3167cb1858b100043021e23f56a,
0x5a8fb3f6985b5cb6648822847025e588c6d031b768d1a59d4f2ca749c82b0240073c3d0a42b7d60c,
0x2291140c4753e5a1b409000fb3f698664477946d7e14f59d1a001a3305b7304004717377de37921c,
0xfd1a001d074e0e2d48470648039bc025374c59c5e57e5661a87e557b03d200c14696a611e247841,
0x41b96f1c19217e551590fd1e86a2097511304b23214f968e86cdb58143c7701e468002d44192111,
0x4dd315e55986a21880c134d899be6b069dc2c83b53dcf59d6c0016a611df789734dd315e51a74411,
0x799594d1322ca844bc5a178fa3d2129cd94575a46a90e7e5715c40099a6f625e60001a0625160800,
0x3216c4717377de3791790c9bc88cc1031b702d710ae7473cb259d4f024007702407a0583d43a5182,
0x3c810275cf3203159ded53da32740040409468fb3f56d719cb66443795c19206d5503f018f2a61d1,
0x415a335cbf5451a000fb3f59910de5706488ec6d55d5457e4d745d37703f0183378221881890ec7c,
0x240074411041b96f1c18ed5457e4d565dc774338825d0ec7c7243c6d42750e67a50316298c7b4ee,
0x2c40075dc07057e6f0117521856c9d0019a2c4e63d9d76580922579471312756a77de2468b555dc1,
0x40cb1001f1771dd2edb581cb0284e94680053e02134ef2c62c2f9b73001372d035b4b1000530eddc,
0x685be6b45f7517e5cdc39140e5b0004c49d6a5a16e5be6b45f7517e70c0e915845e5c5468b11b591,
0x81828950766a8b01a5b000134ef204be8b03b7701a9a8588260a28458000b15b1c0a5cb1001a9,
0x4c49d65da9685b96f9b27285f7517e5b46d72dc373c136dd5b1614f2ca5d261dd5b1066589682858,
0x55cf35522d0180791c840016a77de201c418b55316157550f3160006ecb1404f375484611795cd11,
0x29dc396c0e0c647104f265d556c86d73c3d7d5ea5e89d001c04717e6f0a2695d48600e01e4727400,
0x3794f95c6d2880065d556c86d73d4f0f5837d4a2000f375579275a9685b96fa1917dd41349304d7e,
0x6f1a586058001a9685b96f9ad8645f7504d24c135f9c3288a578d733f10d36ca20013156d1a28900,
0x7059c5f811789eb5a8fb5b5c60ea070901997c84000583ecfd5b5cb211bb274a23d9d7700395f887,
0x65d0b29c006c9cf1b4a20003d0eddc57c1b4d2073803a055ec2740059d5542c87001bb684e675dc0,
0x401ed3004e72e520344e0016d719cb274a26ad4e125a8400ef139b76889d000fb5b5c621c9d289ab,
0xe4644c409001371a965225e085cf6041bc6a4a75aa458f03f019788b553274ea729ab53849689b7,
0x8b8910e4003d9d75516b78a2d018608b838000385bc4c025d6660587445f2104e684e63d9d767179,
0x1a8002ecb06d46400024078e0160006cded2b8b07702f0925b381890526b13800681a85384c001e2,
0x7a826824149966e6248400064161dc160005394f5e9ec191dc090586cdb7381fe2b80c61e1a9ac14,
0x191dc85d5e5914b1a80073c3d1a849310f27b4840901e8246a001dc7743b882170ce241c14d5e9ec,
0xf83a079b77b0130480c1a9ed7821a3103353e241384e00161595e3274001a9553c8c85394f2b11a,
0x5a96b3ecfd7696d719cb234e96584c7946d2744e7706453c4d320c43c95573c3d2104e0002481e09,
0xcc6d0f4e9879960c82b7702481e090e81e6cdb77b1ed030c48fdfe0503661e6b1a8005522d01839,
0x85c330ae1e2100057c2481cb753d4c1658997884000fb3f50d21d6d719cb13042241e0789b228892,
0x878870016d71884130ef6fc6d1254e7e17a66c3d7b08400049689b7400c0124006c8a21b4847703b,
0x125bf7fd4e66ca70f487771ec092070e9c65b80d76849001c97e18d6d43e0e9ec29c000ee170cc2b,
0x320c4890f21c14d5e9ea0fa070901c774490004e1a96a78839240100fc063f2538b553210ea7284c,
0x7445f684496f010781e2594330c96a878fb3f4420196d72c4c434126dde52356b1b4e97685853c4d,
0x33040480400018c6285e4144c0002f0825b12400758386a4493cdd55516b78a2d180068b83800157,
0x144005d14b62d934595057451169fc4387223d38144006284c4152f5416037ccc7c84e001264d4cd,
0x160005397a2b1ec85e20944330524c8160a0addc50c1f091ea83c406305196d8a3b905581cd7f19d,
0x92829834724bd501a8df574e7160001685e3e8720012f540df331f21a80007d8c7d44e62e5b52d74,
0x90401615e52d745925b99c2e6dc1d8298c13851000588281e621b77f82e61d4b5d25b99d8a0ce4c,
0x3ede55b5c672c6d1120e0fc06a611188cc83054f2ca749743d56451671797b2205e83a6d43b77143,
0x8383f0191188c883065a53cb29755952d5e2883d2114e671ec0e9b550c4016087000ac5e22021000,
0x242c56d21dcb1b65a68c4f6dc87001ca4655e5b9cb444440fe0e2c40052e7e29c005b5c672c44,
0xfc06446233054f2e8af6d4840016d72c448383f0191188c88304849694e62579996205603b28884,
0x111cb40d6d11c00041bc1448529c84321110fc477404700087770843a9ca465585b9cb974442ca0e,
0x6cdb58143e0e83c075ec85e209799c0cd8953a4c29d780acf2289641440040447744414443f8388a,
0x37d68575141a80085e672b01a0b9b753a6c0799c0b20579e4c50c3a29840454448284e6304e000b0,
0x8141e2980022844454870018c07cee4156035db47d91f5fc84001b5835432b8409758a1c92f5406a,
0x9299c28e404e0a91380029d7496c4e628331ca4c9292f5402937c6a2103a829ec0541488029001b3,
0x9d03d0a5895799396d501685e43a773d1aa23da7139f21615d5e8ac83dec88014050000e82a7b24c,
0x97414214a7625935625b540a21685e0f4f49cda76a8ff23c4e7c8585757a5e20f7b22005414000f2,
0xa400968143ecea7288529d5861e5d814ad2b94f050005b46d719cb53c517702457c87299432b840,
0x6d43e0e9ea050006298c7e8ee41605638bf35cae5444e000a6079432ba0a1018a1318c544ee414d7,
0x55c8c745d30404a6f03f01a23050c83c900214c9229b729cbe164ea9756d311c6978297744e10143,
0x5b5ca050005a96b43438001d7701700a4000e19a398f675d96551705addf7891e58443665b98b847,
0x40d1d5b5cb11039000140a5a9669d66f5ad685b95c05f745d470c0e0e1e20e44140511251cb65d55,
0x71ea0884996e240c4160021a88c160401297dea080160007a5e94e10000700f047957658888388a,
0x3223074007758b9f94c9ba9b818161001d96c1786d631c0a7058005d06629c1d00016031b707614,
0x55d6a76cfb3f6983756d719cb664885508d795044759122a0e658160901d6dc1e83e145700900012,
0x7981400001008036b1af6c2939e2790267b9f16f32c14661d074dd66999a2d5b90e5701088e6ba2e,
0x3227a4b67c1b5c2579399f8420009057de04847410000760dd0e4000516158e9d058004a52115559,
0x11c005c0926b9d2764ed12dbc1004211129484555655c99a0f1701e7b440001635869d1100043039,
0x6f1be13411271e00c9e45ce3410d2a4b5a01b5e511c00111215720f079b704c128eded0cc350c667,
0x7b4517492b5f8580005c1c65b144004855c83c1e6dc1304a3b7b4330d43199c4e000476b9bb7057e,
0x3e45d14d408984375806160005d49996c580004e1655f160f91380049532164005720f079b7049bc,
0x10047139ae6edc167d7e6f1be1341127013781b70c81e8620f1623410d2a4b5a01b5e51000016458,
0x10780338ee34134435012d4ecc719d0c138006b9c15f9be1349c8d0434a92d6806d7944700024,
0x4bd3f3485d0013b161b98ec764a92d6806d7945a0004d0449c7812a4b46d19de5708f2681628a858,
0x7941605800139bc5f9d2765a67405a10c396663b2a83385e98554a22e45d50db50a82d99c4e00126,
0x8ec4d24d404a92d31d7a2d867474f215cb37aa0d08847000166f010780338ee3410c6a0017e76599,
0x240aa898470027a4ee7c5d0586e67e96d89795a06a12a1380011d5c139599946a4ec5a0401278033,
0x3212d1b4b66d5e52bda06e50a24c5700090595e015c004a52167c475c08e6b9d27644b6f04e05839,
0x4a92d5957a2d9b5430f950caf1ec511750a8f9ea2005800170238926b9d91116386d9f15c394313c,
0x62c6196e0f5d1874a2714297a09c6e9d12e0f4637a8580012a4b5a01b5e516800134930441378140,
0x3886a000586b9bb7057e6f84d168580004458d5ca74586e45a6a0c8311e54306d595e0490106f189,
0x104710003c6d5430dd26389fa83c700001127043781d697dd917d655de1e01a1b67e3e0f1b581c37,
0x21c00430f91c99f86e1601884764391c8005dd7e860840012b1c43c1c1b596d431985d1c8008fa36,
0x6d65b9d1435d0274992f1768a3498c1993d3b68d27c636de8c9b18b64e766a9a44248a0019f2aa29,
0x288b9175436d42a0b6670a800665e51b48a85e985543f28a242e45d50db50a82d99c8a0003c1c03b,
0x41bc21d2b699d0229d95dc2a85c3c1c1b581e6550d264bcd2189107c95a0b40001c41878f265d55,
0xa20580b5ae6edc167d7e211be044437580697e260f1b581c373882d0004458d5ca746a6e472595e0,
0x7643911047001d6764065ce263e43c6d57b0ddeb10c005bd6a3ecfd5b5c672c40771dd11c57a1859,
0x6f973040f95d57b7ac587702408e622660f056260180e7406a00043a55d301a260f0376d458001ae,
0x58d6521c720001031de04b8682300057c536b9c15f8846f01189806039d01c80011d775f884791bc,
0x83c5800043231733e4585edeb10c006b9d811299230005f9ae765d81111721c001c9dc231bc5f9ae,
0x1c86a21dbc6f810780327921810ddc09023161d92304300173430f9219d35d57b01a627ae2626415,
0x349935481f0002483c1e61db73a80c0b9899726607c1f001bc860751d4005c08e6ba1b58c5800059,
0x1ae749d976163571a67429d86d72019364c1788c6308ac751557da681f7703c0edb5725434992f,
0x1647210c1f5dd7e791bc6f9725cd363e5785d57b8c1eb0b9dc090230566283c9907c000f0376d42e,
0x4c0873492ca34d0a314523c005493d340870012648a9248d274e8d510c0043d0c2b0370019f16286,
0x7b06b000376823e8d8106f29901d562821e709c73ec331ad7a63dc999e070f435091ea984221ac00,
0xa22903e6915d443a288f5c90f430c81adb96f85f045e0281998f9643ede571d7a63dc9645440f4a8,
0x79ed17266254ea3bdfe31095001e291811280007917775da658dd4a748f001705dde4a185951d73,
0x165bba2290a4443a288f5c9613d9a6750a05a9364c0a24b13d348a30028d3428c514a20002406a0f,
0x29c000ce67984356dce27e9a3850950015c255dc0f03b6d5c950c5da6e0d158ef6fdfd6345600286,
0x79ec7b43a7184825400771dd0f03b0b9b57254319926a26872562429d97511e1198008e5933a14a,
0x4c1175e25093a3554c564969b198241489514239400836458b71d993bd872060a198008360f0f815,
0x7298d311fe20c0028d7012dbc6b9d7765d823da658c8e161d075172584f91996f5a8b58b86600136,
0x34ded5f45c47919680c471db17f98d19800110330c9bc75ded5ad8451d785f6158a11e54da071db1,
0x3c0fe68db36dd6177de37916a20dd4699d74056b610773045951d5918d78972158b01204dbc6e553,
0xfe0b06020998830013651d81220005f59e3f4fb7948863e729d02b20c0034c546291815000199c0,
0x6ee90564637769197043048136f1ed9200d7185150d2f174d22c93d152518f80791223a600520c88,
0xa75019201d18c3f7400582c490fc00745d4698e63d9d7405a36cdb75cddf78de41dcc15ad77a1859,
0x1442d68db77b4121c4008fa361c411040073c83f23d613d8f9430d90fc003c0fe68db75844477ded,
0xa44430fc713c0fe68db36dd5911143049bc4052f7b463774d21453d1503f0008f584f63e4a011d85,
0x7604411d171c4005bcfb5b5c672c3f1c57075c470fc00700f03f9a36dc4413d011c400a18596ee90,
0x69828fa3601c1d91005a620b555c77f98d074001c5c03f961111df75d6b1c4005c04b6f1ae75dd9,
0x1ac003c0fe68db36dd611115977de3791d7404326f0881dc63775ed5f65c3f4fb04db9680c4795e6,
0x13c4a8d60fc00198830fc71165bb0748f584f63e5a67406b765d823047a60da074001ad85618fb,
0x430376e4c8149dc045e04b46714800358d94b4f21487b770660017d6f1be0423e0dcda3c8f52b047,
0x28c8f584f63e4473f4fb14a3e045b9681e564c66358d94b4e86d47f11c0043087320d25046600066,
0x111e3791d7405760c9bc604875a4d24bd2c64943639c9340ee421b80f47e2c97c7b1075247811c00,
0x6d45d50c6b001b7048136e5ed168c4198009ee7da18596ee7ea427fa468010c3f11cf03f9a36cd61,
0x3c06b248ed1c457101dc100003392d2d8e46d525175431c400165bb110f92802d364f23212d2d8e4,
0x475bc405a9df788118b86b28c5710000700fe5846b00170239d715c003f4fb5b5c672c6668ce6,
0xa229018e919704304813a29ed9200d719434bcd24f4479f4889f8a221d81074005bd6a3f4fb19847,
0x31c116f1b90fd7d3f4fb68082795890fc000767a101d4698e63d9d7405a36cdb75cddf1dd6ba1859,
0x5b45a719a87946d4906164e0f4f988640ee100009ee7d165bb2267e57d65780f63fa7f699d428e80,
0x3d8292746100074129e018400a18596ec89a415f77565780f63fa916995c750a310c116e4fd3ed8c,
0x85c9f0f0706d66681d434bcd2189107c95a0a80068db32c143174400027a0fd6f1003f00061751a6,
0x4d930288660012c4f4d20f0007ea0f0981c088197a81c0016f3f4fb5b5c61002d229d95dd850a8ed,
0x781e33d8fea45a658d5c741d428cc76f043280116e68a0fc2a072610f0665d0fb3e17d3714707400,
0x75d9f1c82a00001008036b1af6c29302683a3a85a3d2b4a5a907461a18596ec89a229057ddc77565,
0x3b854461ec329385983a7c83c000611642a751a63d9d727573791c05dc2a00074781e3041bc1ad7e,
0x5cde3790631dcc1775779722c7001204dbc6e41a565ed92266034517198a081438412f1758834880,
0x478c47f9c2634814ce0a61c610017517263150009057d4d83f001d4698e63d9d74059c68db36dd79,
0x741f782c201b4000f4807245d50c72001367dd894cd8d3a1f35546d001d69100619800611530fd19,
0xc9bc75d017b57918c778565c0141392054184661c9ec1b5765f536184003f4fb664c45e9e54d86d,
0x6a618da765d8a6074001e423d776b86d00173585ae19800700f03f86b77de37919c68db36dc44,
0x5add769844750580017075d9f160580028616690a44430f0611b4663d8a067c1f1d1724d93033c1f,
0x1c03c0fe1ade379044671a36cdb70c9766f1d7404727b4631ddec1517a4645400058700fe1addf,
0x3ec528a43319d647722a091a01fdb583de56341e6dd917f812738120017e211bc6f8060403789837,
0x9ea919f4439f83c9fe80a068233c541b4665c8f63e50c43da667dd03212d0ddae58d5c86c061d57d,
0x719c9410da1211d7b4b87701e0920f05000a1a88a429110e8aa2d38518d107c000a858a185907e90,
0x150006298c3b905638bf4bc52001dd8401e118008ae25118370029865d556c5c7645ce730920518f,
0x991431e45d05000118547702b726641e45d649903b9052fc694b1221f41c6e626044590002407a0f,
0x5e00c001590de6605014000aa2422616400760145e1365c9e3790596cdb77b45c4106324a5c0b1c9,
0x78e490cc0c001364c1788c6301583b725581c2660c4006dded1704872e5b04c318ba49031728ad36,
0x719e750c7a174140017015c4b6f1ae75dd91555c6999f741d4165d8050f945c3903046151dc0c572,
0x780330ca4c0dc000505c1225e0500018c7213e5c7a08b77e5d09c310008b051041c88d7a01400048,
0x9105d0214371a2e0340e7b40c000376f1ed0c41457c4a771e0101c90cc2b93014000144101400010,
0x175437196d5b919048000492107e7b9e80c700f03f99c68db36dd59051d1751a675d6b78a5d01cae,
0x7b45c4104f72d6d03cfb8b96a0a400700f05659c68db705014000e675c2968db35c16b60159974ae,
0xa4000517015c4b6f1ae164555655c9982911854149dc49943719c95b43b3ee265a8118b814001b7,
0x4800049a667dd4051b36d5a33c17015c4b6f1ae0a56a0b4fb3f4ce5b5c60592d2d812001e28b811,
0x169b98a89c0500016121048f63f9a667dd45c05712dbc0a5d91656a3e4393ecfd5b5c61c442139dc,
0xe9124618a316637c8285760d030003d8fe280f967d6a3ecfd1a96d72c4768c2d365853c9ae32163,
0x7906da756a0c9bc700f03ec44671a36cdb75b5c672d017b54304db918c721dddd1452f7b0243485e,
0x48000040200dac6bdb0a4c09a0e8ea168f075a90316f04a86a2290a4443a241f0a83c0506677de3,
0x580005266994d315230060140018a149dd17918414fa36014001b77b413920067402f1266082c1c,
0x8a1c38e1a111159594f04059c200b27b1085ec3a6d5434bc147b41603e480180d74014001cb04805,
0x404807b00d038bc9224791060034006f2387b40791c06035cb9540504db989c1203400a74330c9bc,
0x35a16e6288c41372ca50d46c67e5c03c267b6070380891c0d001c03c1595959c0359f58e2703400,
0x5d260628178418839cec30c1c0017d5d936058003ecfd5e9366047629140964f25098f4cc12001b7,
0xa016070126101c0016f5a8fb3f57a134934a9f5105553c8280017526e60098003ad19671ec5e936
]

private def ch_1_1 : List Nat := [
0x3ad9c7b02805812048005d49b98c17000eb670967b2100481761263465745e93604800098eb671ec,
0x7e9053ba0f6901873664581dc0ac120025c0141382dea080170000e91c0875a07284629701307017,
0x6e5be8a2312946c6d59f404801b8b2421434bc1270e385640791c06955ec670eb5d4269818a05d8c,
0xa04209ea7d9fa7f0800054d9971dba63c20001053b9a4735665a53846cab0700067d6389c17001a1,
0x6400795e60a000058203ecfd5ea824da8109a7d9e999795e6080009fa7f09800611194797aa0936,
0x38068e01c002308c6270e9b50c1bc50cd34bd8a066070718c7741a0816f5a8fb3f57a0a1996a12a,
0x745d403412700f05656567017404802c9ec4217b064200724891c07022440340075a556f0bc08000,
0xc25b4a26203d6d54cea9c1f4689b704c350965c050003ecfd434db048005e57377de3792155dc14,
0x1b1b5635935154a548d405c005bc125a88578811181d17523890c0803a199146c67e078c61b26d78,
0x781651a1dc278538b019710e554e4205c0064d875155283cd4384184be661bd8a3e819001d6864e5,
0x600005cea418647709e25e0f0605099a5462417001e3790a50c22f064005ca804c0269f67a05c08,
0x5c00782670206e864e91b0647720727820001651a1dc7105364e2c514e3548d43852f7786f69cf4,
0x3cc1985a1b070170003058dc3064000656570c180019f3cc20595c3038195c9364c17860c1706158,
0x92ca60f5c964d8d50d4a0a40067e318a97858d3670d72790320a000745d405e315e1365c9e379018,
0x45e00a0f359468771c30c823792625c936a013009a7d9e829625e192d9905c003aa70a7199655ec,
0xf4277b1ea670133a65c2f5b56304c3b92f6382a001c48f5640a400625c48f55e0a0000481717c9c,
0xac00045e059468771c314c239898a0a42a0a0f8590737b9f403c2a0002863d330a000719c99a00f,
0x18a0a1c67266803c3d09dec7a99c04ce9970bd6d58c414ee5818e721f067427000f8591ee7d00f,
0x10b0a9d175020295651a1dc865c327853020c20a42b09e5b9880f0860f25ce92006e7aa6309420,
0x26c9e98425000a51a1dc864530841108c2998828265c69a0546cc0f7a43603c00745d40200e89821,
0x635f32f50a670200002067e31094a5594687721970c5303c213e02b1cc0f001e0045d1022191b207,
0x45e08a9641cd63195c40adc364c207713319c2000152520d108c000902398989265331520d6cd91,
0x9025a602144c1a81a622640f001d6865131b1b53a025001dc19cb8781c9984082dc9b81c240009c,
0x5d57b050170fd7d059e4a09366068109a7d9e80f3cd0c67c23081d175156219ba8e1930393386c65,
0x7ad7b0340003806740160001b14cf95d57b7ac1583c9926a620540086e1601814000fe3f1a16e5be,
0x31d24ba86a2290a4443a241f0340f5f977211bc6f9a13d99f05163704607801689815770680b8f9,
0x8e00700060045d191008050004050467d7b8c5ec0f80f00001008036b1af6c29302683a3a85a3c1d,
0x77de26706648559974ae2c9b503d5f7707c8c0146e62e0f9ec01c106f2389540601800745d401c0e,
0x829026300f0015f57101038007765f1480700001009ac6bdb00241d031d24b80d5c0fe700f05e56b,
0x79014038005bd800e015001365c974048f80acc60500060d7d5e10d040003a59c79c0b8de520105b,
0x1c540785e03d9f8c4100540e486895d68796d8a9b5aa690f139d5d7bdb65fc070000e265c396c32,
0x2683a141d031d24b80d5c006685b96f85f045e07896b3f17b5b9c672cb76d49404c0a6dd434992f,
0x96c0a5580e0380086e160700f00019589e43c972038006e9ee63d894cc0a00001008036b1af6c293,
0x19f8c5793f0105ed6e719362dcb403c0e4841196d747b9563e17254e32038002649b8341100175,
0xfc3ad6b7899c245ec404800500072e5b250136dd743a5017b99c245e2559e75acf802d538dc11,
0x580a60d7d040128b0534868906165a1d7271530511933a14a010004d8110280a00156555533c816,
0x569a4115c800c000516e719cb2ddb5250136dd433a5014999c2c1dc245e0789e75ac0b8dc040160e,
0x671732446002121406388cc802c8bd251b5976077a09825a5c8402c0d1c96dd434992f1885b3dce7,
0x8036b1af6c29302683a141d031d24b80d5c006685b96f807745d49ee7a038045ecfc3ad6b77de2,
0x58d2896c4105822475c57a99124c3d7f401000016c2930240c7480d5c0035bd805b56e4640400001,
0xd6f6001577de224460021d68e22d011c672c9404d014119f5ecb78c40f81d790403004a335c975,
0x4026b1af6c2930241d031d24b80d5c006685b96f807745d4
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 584 74 0x8000000000006d00000000002dfe00000000005bfc00000020800000000000000000000000045404040000000044000100000400404000004000000000000c602390000486400208200000000000200000200208000000000000101001109099010000111001100010100111000000018110018010010010111001069406e48a0083e4883f0000000000000000000000000000000000000000000000000200000000000000000000000044400000001a00400014e0582000080000080000000000000002001080080800000020080080002000008828008828002002810c00420048000000000000203062c000000010001040000000002222024b26000000000080802a3290001000040c0080d1270000000000000009228400004600040228000000000bbb99b999800100004aaaaaa0082082482ee6666e6e0000000412e64eee62600000205820820861964865120c2eeeee7fc0000010024108b283249243040041243000777377776737000000000000000000000000000000000020000000000000000000000000800000804000800000000000000001000800000000020820824100000d2416096a026aa06824466646666002c0800206060084000646444444664440c04442226020622428e40424246c280664e46004a6c48a2424e0a0062c6424842420a01fdff9be7ff7fffbea87
      ((0, Nat.shiftLeft 1 128) :: (Nat.shiftLeft 1 129, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0xb6800b5ad7b640066da486ad8001124a99e7f88c86988694047a1cfb5c00260947fa1d6799b44ad6,
0x77e2f95a5d7d4ad63171b7000b0ad8b66da4aadb7a59c6961ab64006358887adb001a22521b7a58d,
0x315858422129ddb8eedd001865f9815e60e826805f0a2708ff885e476dda8ed094cc9a7c83d0fc41,
0x419e1b7800449154a99e7e5feb71e97b5fd6721d7304581e091341104a681084342533131738e1cb,
0x1043f8be5d2b5ac5c6e0000ca2fdf0b7c0014de17c453001e97b5fd70d9f7fa78602058e1e414df1,
0x8340eb88002fedf7c13f0fee07eddb95ab50b6e300173b85db14d06b8800ad6b80f82d95ae10003d,
0x1d333fede61a0e8409da0277302e244e2270edd0017999ee35cee1b89fe76d9e41939785c367e30,
0x6197e825124557c679f97fadc9e523709da886dc002dd66ed88744581e0913411049f47ca6810843,
0x9a04201d09132dd885f876d8584267719797b6dd001c272e785cd8173dedb7400b75a22521d7a59b,
0x7b5fd73dc37a19f7fa78602058e04c7911841853b7800449154a99e7e5fe2321d116078244d04412,
0x522e563ae7001c1711c7416e60014852d8973511b940064d9a6459652d11736e40004c14d18b8800,
0x419d8ba1e1b89fe8c19e039398359fba0005ccbc7c2390fdbf959f80b5fbb92e6b9d7d64143ba000,
0xb85c2405fc721bf7c03f95a5d0b5fb6b2e0b91713f05d902e9b9d9261143b70005f59050ee9001db,
0xb759bb621a8744581e0913411049f47ca681084301ede61a0e841c688a2760579a027799cc1ba229,
0x709c546ee10001103e0ab8000258099c2de00193711c74f2dd002baaeebcaf5a137abfb02d9b72d6,
0x90183b92eb0014852ee56259a4b095b4ad3b51495315e39eea000581862dba00064dc761135b9000,
0x18d6567b4b06b326574450b1f9a85461978e37001fc8dde17840073152192ea64dc7585cd415c1,
0x6a008b79f2bbe998659abc000795e0546ef0021e8802dbb800b7cca751f0489cabb4007b1f777eec,
0x52d89742f0b9ee57361b45095b4ad3b51495315e39ef0001f97ed9f1ac2f0b61b821174528213607,
0x22debc000bbd0e612400902807a2dbcc008659c67e93bc800729f032c4143a2d61028902f100148,
0x45e822aaf3001c388981b6e1c89edc53858bc19371dc4b995f4758963a1b451ab256f2bcdf204a07,
0x82809962f46693c735fb326f345ea32aaf4002e54450ba65fbbcde3a8d512a87e45ef40006b0bc2d,
0x5f9c0141e382ac58c0cfb19e25499c92cbf0a23d9418353000b4ad3524005254c578e739c0004a07,
0x45dde5444b141f48c04078a4b0a01a8b55e001f27d81024ef486e1d45d0e6382d3107ea664289d51,
0x32df07290062c8f9854c00227a8dc0578c945caa24ccb7c1ca4018b23e615780042e9962c8fbbe59,
0xb46f040913b7581b6d4852d89740e7b51495311d4f19a53000735f97eda05315e1aef345eef24e99,
0xfad20011d4f19a4f00087aee7ed8e7351da8c00b0d91b12dc5fa09b197d5f135741c75655e002d0,
0x322d26390b84a4262c8f5fa59b155277ac65444f12de382a3033ed30021b252c6b157e81e56045f4,
0x322d26358e8710b84adc62c8f539529646113df477a302c5513fde3828cfb48004113c735f97eda0,
0x43a1c612db9012d28ed30014852dd039ed4526a353189b4dc3b491d4518e86c95b4800735f97eda0,
0x9aaf54d583900240a22dbd8006107a8f6f50010e4b58428e40bd0008715fb72f00018ea8e1b62494,
0x7ed8a0f264bdc001041abe40060ee4be0000a01a8b41a002f67c809960300b282bdc001043d8bcae,
0x5314c001ca7c23d32ef97daf74b6dbbc2a3b4d4cb4c00bdea3626f70014fbc07cb6d8d86d0d95af7,
0xb6d8d86e1e88af4321fb6098919ea50a67fbc01e0694c001f27d80916e6bbc000872f063a1b87894,
0xb200061a0e8415eb42d1b499371edd712e670d1d416f8900240a0a37c6d354cd07886581d7e5854c,
0x53ea46d0370017e81e09341f15f0284d640612d300158b22c55fa07824d07bd7c2fcffb4800b22c6,
0x636da86e1e88916731f97ec96b7d9f3fd8a23a611d0a9542821ec290dc2f7c65678808866a995d89,
0x92f97c8128766266c42449154cd9e7f89ab4c00b6d8d8891695aed5f94ab480054ed2b4d4752adb,
0xb6cca4b4370014f1f2d3636d295ada5fac8b16d20015f556ba5fabb81e09af17c684de4d584bd640,
0xa359ca340071ee6475054f19a61e0e0ddca7c0cbb498ea8e1b6250e61240092f97c81281d7e51d4a,
0x7c97c06c3f7c0ffa6cbfb6958b4c0051d55a42baaeda20a6bc9dda13799b6712ab480086a1e63555,
0x339f1bdc00a0aa1789ef7c5c90c66ebc00052ac5b21a244e2267df9732dd0017e81e0995811049f4,
0xbeafcbeda6691120dc0066d9e44afc00166569b8bec00685b2569686dafa00106455403a5400000d,
0x81e0995a45044127d1f25f01b6d1ae3fd0da6d03368b7b6958a2284236f069ef79b9d5725ef78ab2,
0x60a8db4adb6361ba6e56045f406c37000378421461d1d445d060953a358953ed2b6d8d86edd5fad3,
0x266c1516d92521b8756e6388d42ed3001c4b2437b0d91b117e81e09b217c5f53571e108518768911,
0x8758ebf1f9475cdbc000b0eba6457eaee09af2bd5f17d684de4d5d0564df50d7b769fc7b19e7f9c2,
0x2ba5fabb81ebc686f0049f2bdd8e1389587a56545892e117bc0004751a735f923efc9a2f70021b,
0x1b5f0a0aef7283492e300806d0004e2555145cb8bdc00b4ed05214bb45d039ed4526f051d5d656d3,
0x14852d956255d5917e81e0995811049f25f0ff43535b7e0e62c26bdd1db95f923e83682610a612,
0x45f406e7c6a82f7ee227314c0014c0ded355558b6d8d86e1ebf54b1b5d00dc00b0d91b1164b1afd,
0x7e2d117a780054e45360d445e0d6f9b468d696f8007414bb25c7842c88529eb15a75fa079f656,
0x434da2dedf839870981b4751aa058460a40058207be30726226f9cd7ec401aa2f9f29e5454f1c46d,
0xb650d95ac1b7e0e2741ba054c00155562db6361b8794c1b6c9b22c55fa0782656044127d1f25f0ff,
0xbf21a8751225011049f4691399a19f10a0f851335316d276809f826900207bdc92f6222f400b6d8d,
0x6f80083d9c9a007980217c41f9005e45cc917292a78004352cb7cc9172926f8004751a735f96119e,
0x21d9e6fca780025011049f47c9be5e65d05e9e2fdf032d17254c9171b47ee9d7343d416f28bddd,
0x524bd000bd6698783a104d68061182a7811049f47c9be0f83f7edf0735ca414bd002566f98e53dbe,
0x5807e7d25703c33986d3002079584d2dd506f800ae97eaee07826bcaf57c684de3fcbd520e7bc2d4,
0x22f27c07f58080b4d174207870640bd41c9a81c000c4b4ed3001ca72522bc8007bdf08f47f0820a,
0x705082f400740bd51d4ab6d8db6a1b8791388916751cc7ec96bb5f28395da0d870a51aa09842a5be,
0x5407f7c1c93fd226288e70661900a909a7b5740060989a02819f94f0a6a7bbde382811099f49005c,
0x984bd0011d469d6610bd4b15d828d678cd47d212101b453d6062cb32dc7f9922d0f0288f8bd0004d,
0x9d63d0a95d0014752adb636da86e1e44e2245add731f97ec967ca1471cbd61e0e9eedf2a4ff6288e,
0x53c5ca3e920b671002df2fdf04343f106db5e6569758e0d94f1729da3c2d7edcc0f60c9c62f67c15,
0xb4c005e59c9a00710a6798133085f107e4029d15b609d5b6d3001db29eb85b5ce6922129c006358e,
0x6698736e0e84135a0184609175760f9c61e95a7b0fad3b6da744d5d002d34a99bb62685b44227533,
0x7c420bfc0044e224a99f7f9d666e789d668608424b13311a4a6d1a853efe002db44d9f69e75b4c00,
0x1c4298133bff007fa789d446608217c64a07da89014f195b445efe0019f67939c00008429090431,
0xb6df2fdf0a3e4d0a065941173505c8b54f0f5f962d9e9851201ed899ee3b8c00b4efe5e59c86a68,
0x2fdf06090d9343f106db5e42895a500d8d4b8dfb8b43d574000982090301001ef8c1c93520dbfc00,
0x35f48c0d81c50853db49280a01a60028002504d044127d1f25751d46984bfa0f852ffc060ea02df,
0xc06407c5c1374774214f1724d0028fa482f574005761da7afc7f98709a754751a61301901f170413,
0x99a2b4f007fa90a358242d84c06407bdf170413374777d10853e4d6d15d914bf02800a36d2a3400,
0x71e1085187a350b6081c002d0b446d0714b54ec92f6ba5fabb81e09af17c684de3fc0a71e1085187,
0x83e14044127d19b532684cc42070000716e564df50d7b769fc679fe265452521b8758e2350b07000,
0xab0eba646c45fabb81e095f17d3fd357401cbf6c8b240a002bcaf5a13781cb6d8db6ad386d2a,
0x1f0bd0011d735535b1e368e121b40052d4839d89b5149b1ac55fa0795811049f47c83ebddfbb941c,
0x449460004666d12454f748d463bcef0025083428702404d40045eef84aae6a029a9d33002f75a56c,
0x368b72f51d7356c4cc6d68c9184a4a9a2ef91935be946b094cbf0ef7f86d002be552c053000699a4,
0x3ccc75a8ef00146bf15a6b1af448bd002ba5fabb81e0995811049f47c97c0f83f7edf03fd0d494bf,
0x81e40021c1700607c50588a23085cd7e5fb3bdf495c72530000f840998158bcbd685b2569a66910f,
0x475cd7e5fb0f840990b1582cd2c1deb32b1a9c29aa0d38b428086403bcd3000ff436df5855236864,
0x7c24032c644b4d30003e100c99911445c3c2c5cd7e4cb7c1608f9ca0a05e7c900040b08b55d0010b,
0x489c1900645405d7ca58024a900161548d38891619240705c0488d5000d57d0d3575fb73505705ca,
0x20782808354a9321fb19d044f0bfb7def7352d54c65901c018150821aa6ce573540044d16b7ca9,
0x2023e33c004450532df07293c000c87ec674113c2fedf7bdf07352d33c410f553195508be40158cf,
0x35411049f47c8cf44e2245aeb369fb5483e2a6561b40033d61548da4b53c735fb0fa640f0b15805e,
0xb22c6524cf52d48b50e73540064eca57ecb33c006361b87a7b071c760993be06db16c8b1aca5318a,
0x39ea3b51895261445117735f924df2680b790a5663a14001a39089563a1b85000741c752d4c002c5,
0x595a463c0063dd1389f338800685b26f6be5d6bf63dd17cee30018e59d4f244b62ca62a340052d48,
0x6a1a059dd10021294de37440044d2ca351d735fbbb8401fa2d545b0941e3865a3b8e9eafabf3892a,
0x6cd136c22d10017ab6630a5350018f16db3941d163c0063a8d59d1445c9386400475cd7ec2d9f1d1,
0x436df700da8518264ef8496400a05d7c9f604a1b9e436042588651d63d535b1a084a4a78c0b4d68a,
0x9898f0011388916731f9b7c927c922175c1900d50006d3546d002bab717eaee078246d5f15b870ff,
0x14b586f81ecd5250c8689fb7449063df49884f1e60873104700bf8f490000ff436df74400240b1,
0x86cd50009486d8e42d1d735fb0b4c85484f7d05b2d67c63da84361236851829f2bbde345d511f8bf,
0x2400070122729ef7c01f106668bc15410003fd257018b902e439ed4525a3246592c95178e1263895,
0x4592cbb552368641460a7c8b72cd0490183b9125355f439d8b03cd6b525954549779a38498e2561b,
0x19365548354005389064d9a52d4839d1da8ed4735f9625492fcf844c900015f242a3624bf44e22,
0x45aeb259fb7c9be020d53e14b586f82a40a002ed548da1920a3e148be240701c1488f8001898dcf8,
0x3686d002db6361b888940dc000dc0a61a0e8428057ad0606d1531351b490636dab4e1b87a7b44e22,
0x6711d8218e86c66122e82504d9990222cad8ac48002222609468a1b8218e13df446a9563de38290d,
0x1c4b991d4f18e86d0e612400901a7c81281c08b786d0014b54d6133c7bb1c6d604c1a02777108c,
0x1b4004751ab95f97ed8b23c6bbce6145c93240002551445dcd7e5fb24ccb7c2f37290062c8f9848b,
0x86e086386613df44751a2d5c463ce7a660cb50da8294978da09486d002271b4e7b51492418e22e1b,
0x688bf7fa1b8218e1984f7d11d468b57118f39d0db50da8294968212949e30dc00a006d26094689fe,
0x1b400b31a884848546ceb344f001e578e0a4b4da12000b72c50dd4e57c5f122a36246d6062226094,
0x81e0a0208b434a89001f3bdf495c7213c00628d322c0036811049f47c90d4b43e1798a202648f83c,
0x6c95a5a1a4698f343c72001f495c721b4004751a711cd7e5fb612809eccc60952b3c667c44f53c6d,
0x1cae81c8007ca580248b00072a088b686fc1c8006b1b26bd122a400569683ed943a23122c002f5a1,
0x62a4099024be5f27d8b10266b1c8002a0cd90152198da1d20a0886d22c418b4180f5f99a8782a6a8,
0x2a0da61240b99c1a027b4141f735f97ecef330ad001896094fa007c712e695905021ca7c07243583,
0x2f50d494a86124070505735fb33152198ad7c4ad001836295d7edcd4153c7052d900a82f40043525,
0x81e56044127d1f20f83f7edf0735ca4144f002c5b22c6b284f1c8ad7d01181c0895c6d6aa0813c00,
0x5f03e0fcb5435252a1849023bb99c12267b41472929336a1b453cad000db139175a4b61c80013d7e,
0x5e2d05c002d4b1990b1000da36d2d2fc004684884aa76a04800150821b32f4005fa0782656049f2,
0x33ca81d24022dc107d00350172d8b845cb10012d36065901c107d0005cb87ca6b024cf00264998b0,
0x2c50d494a832874610d49023e22c1f0a8175a45f2d62d9903b05c0005cb62e11705c0060d8a2c560,
0x5516638cb1001a1bf0ad0001a07848000adb1561b18c81c1fba086749dc4a00bd199f1120bf81e0a,
0xbe80d7fafc518b105c00b15612f6c6320707ec667c68219de2ac8ad2c5a4519a643d263ccbd0015a,
0x5c0005d896094fa01c4b991d414bd5fa0782656044d0139f15f0b58c16c198281c240a082283674,
0x23e2784a59689de821513841700037872db6361b87a2288c1c13d5305df4046075f80895c6d6aa08,
0x875feaecadaf01c0018683a10531c605d93668d552d4839d1d46a1ca8d8962ed4735f9b7149241a0,
0x1cd729051b400b22c6b254952d4839ed413c007d01181d7e022571b5aa820370015551eba25098,
0x35febf1462c4900012549c7271133a18902c9b49be1278c720014f5a58b6a08f9864a2a88991890,
0x24072669954751a4cea753cb278e6f1c8006258253e96712e647505138d07c6300a24008a0d9d2fa,
0x3dcbf0011142d84c05f18c00d352742f4001b54b61d1d929c46a29653d826d133240005306d52d53,
0xc063e7c5c105a300a8dd035080d2619b8b98bca92fda12c568691a63cd0f2fc005195a66c4245523,
0x52d5361cbd625822354fa58bf33cb16859b449153dddb48e9a27c37001a4519a643d263cccf00241,
0x330707ee23a08670dc4fb16ba5fa0782656044127c97c2d50d334da7c072842760981b8ec89241d0,
0x13d1d669453a4fe405063016f5cdc2649e47b04f001d7514e93b4fe13c00072db6361b87894561cf,
0xfcb67c292ab5511b439074298be8269d715b5af404bc5dd7339072001896094fa6e919e05c71103,
0x9e2d31c56d5d980748e47e04f000724764a711d69d52c6a1b453c720019a61e0e8412c9c6560f8b7,
0x7f8da5f1a14a89b11df266ed886a1d9a2ea045f41084f1c9d0531d7841534958761111c05c48c275,
0x6730087675045468c16d1c576649d2391f81c80088913459cf5295883eba5fabb81e09af1b567df9,
0xa75ad6c26a8bc162e4002b7008760d044d48c0bd000711ce302d400649d2390e37d490001cf75e0f,
0x874ad150002e4bd7d1fe04cb9001cf1ca1a83d9c1c80089cbd7fa7504cb58c14f3505c2c8b98366f,
0x11dfe833002e400232fc7f872001d05321052d5361d1142dc461241c05f1704dd420722e454135fe,
0x10b929846a14f6d117360658c24007cbf0030067a0f83512404c103ad89de307856d600bd00089,
0x63a2d9583d7c03e34daf5c47b2dd3f29ddb3f918ae0be29c0044901601e134c00240b65da56638c0,
0x69146426821a031001c4736759e153519825b4bf6698736e0e8410e45c217c58407e40078c053c71,
0x7bdf09740c32c3d8a8ae7751443a93244a7000db341f10a031086409dd843050e50d8953c905b56f,
0x349f153e78c04ce7118440d433f499241e5a256d518b9000a7475056698783a1070431545537287c,
0x349f153e78c04ce7118440d433f499241e5a256d51854000b92f5f97f8a77414c1521054cee62582,
0x7ca6801c4299e601514b520e7742f0b514905c002e5cf83f007e5fe11ca77414c151d78415362582,
0x76dfc678f2a4c37002d0b44170dc4fb6d5551eba5fabb5e607826bc5f1a13787286a1d13411049f4,
0x13c00bf41c5babc684de1ca1a87589134127c90b43a68638db01c4295a67ba5432e1dc37d722dd3f,
0x2f6776090ea4ddc1500083d74c01f9729ef7c03d030cb0fe2a43a5d624ae5700c00186b7210871c6,
0x7b01c0010b438db29c0073cc1150bd7e67773582a310e77054001747411a401878380c0300073cc1,
0x684de1ca1a876c713411049f29a00710a67ba5431520f033007e4a76255c2416d5bda44491572ddb,
0xb5a224aa9b73d9bb621a87589044127d1f25705c03145242c15b6d903000b6d7913d5507037af2c9,
0x3000032fdaf1a137ad68892a73d9b86a1d5c189741564689537d4503000b2582b22c7af2bd684de,
0x7c1fb5595c29a3b609c7a067f469001b6e60a4b62e16c9028219ccf2c5a166d40448f776d23a689f,
0xaee078257c5f41c435253697a03186b704f83a10b198d86e1e718a895811049f47c98988a230fc3e,
0x5d1d04691d735fb05d8a0ad5b95c5b05c009547a546c45eac69695c624170000a05ec3ae991b117e,
0x3c3340e593601c0dd891d6690700059d4f148b09a19d848dd2ee2d0dc00b117ab1a5a59d8907000,
0x7ca6867612860dd2edaa95c3c171fb40c3b3622d13c0086a20968ab01a760dc0056c5b7d1f695c63,
0x19d236189d9aa0a6579f85c0ed038b4d813c000718a954376244f53d5cb12c6070001e96c1484a,
0xcd039a2613619d1d61853db02ee2d05c00628379558953cbb13e1d9a278b800e7d22d0f1fb0ec37,
0xa673e41549c07057c81a0b8ea3c22488480177941c469d03748a5b0527c83756c5b7d25718c0f,
0x17454ec3731fb5f0c38e88a0006340d08360dd8b4bb0dd4f59ec3b12c61500062475882690cc37,
0x5b17c8260bb188d8ea55b129453c08025f295c5c420dd7944f2ec170015b16db07d1f609454828b7,
0x2280086a206aa1173d6c8619d13c0005e114f9d071e417048a2dd8a6a9a78827d624299de7e73152,
0x844ab0c00017103420d8375e5195f1c0607229f214ab45b00922dcf8ee110c1a79f430000b42ee2d,
0x1d8807ca76050300017c81a0b8ea3c78c882241c4801c001d071e417043053d696261a8808d6aa76,
0x1e91a2dc000c11a4753e299cf905c07041c58161171cd7ed089f840794653607884a6a6c47a8b63e,
0x1e1c19a9080f0b02e1f20422d1d8149d8170008017a3e2e000b0ec45f2c68ea555a43c7edcc5b1d0,
0xb61785343000182a028161c17189f416c1b56d8a2dc3054d517405c4691d4f9cd7e5fb29a7e10241,
0x24c5b076fa8b4b09566a966652a4070da078280f1da9e0c00999ca6000b15a1b61d80067912405e1,
0x43917170c97d1fb189cc7346d549055f1c1956f5298004f0cb7c1ca48900702400a05e7c5f27d810,
0x6a9a79d67c9ed8e53ca654c652e51729800701c1488bb0005c18df42e400b0d7f8257c2dc001f0a6,
0xaeabb3000086a770a4bd000174a58783a10719c7844b72ee402995b6cdf61752d1945e544a60018a,
0x87d1060dc3299a2845cf71898841fe85a7661d29608bd2b6bc302c3585d0475cd7ee7ebb82929800,
0xb0ec435400689ee845cf71898841fe85a7661cbd2b6bc302c3585d0475c4735fb9faee0a4cf0010a,
0x71a1085987bb9fb4691d611c473641a044f5b1c0706c635553585e37960a07120081f193cdc07000,
0x5c00841874691d611c4906817045b7d02518e0a421e30de1259da06767813c00622206a9ee845cf,
0x9f8e11e1ad544d585ac6bb967624170025e95008874296267659c13676523840071af84651c70c17,
0x4c04f002c8b1aca59ecb070000721c56c178404f61d3e475cf7128116df40946281d525d179735fb,
0x9d88d05c008715b070d554ce8a045b7d1f618c258290840c540dcb453c37001c3711383a00060d84,
0x2655345c55361e5149f222a1853da80dc0005dd071e1061c4f905c10dd8886a206a9ee845cf2ad6c,
0x81e0a5e51778cd403cdd2294f62c7598452ad009022670dc00622209e9aa7ba1173cab5b276b18d5,
0x53cb4154002bcba978fc2217c8f054001d071e1061d0b445c4a043756c1c3545b7d1f6b155318c25,
0x200b87c22e1e8160e26a2ac0018de3351178485568167ad18b1d4089866702455001fe9d4136a22d,
0x15553545cd7e5fb9f8ab420af59da0948139d82f0a6201500062c6b882590a5de9f6126a0af000b4,
0x70d5b15791518784280719c3470540004f42d114f8e871a10a064116df47d9c17002581e0a03c54,
0x53d8b6a26984836829e305c002e517149e57caae2d03a0e22f16c007c02e9a58a0aa4e154008715b,
0x1518887a206a9ee845cf71a1085987bb9fb13d0b444e873641a067a5b1c0b18d5b15535e6541545b,
0x16c00b0d7d5e63a9682b0a9fb1540053d5c356c61500062da89a6120da0a78c37000a6604cf05c37,
0x37150b945c65796407051f701ee69c5b735fb9f82d306af2980016cc1adeb9bb85b002aeaac2d,
0x735fba00c96052c2ac0013d0b4453e4a5c46058887a20a067a154a654dcd7ee7e0b4c185aaf69ca6,
0x549a75f27b9558ebd4542ac006058887a80a8c2e090549a4481f2f562a63465c67ba736b4b8001c4,
0x87d1073dc38467b69ccf000ab4f1054510e705ca7c0c97ed84900b842a1f4412dbd18a719cc19211,
0x2806050a87d1060cb771a4054e110a1f1788b969e9fa967c0a42d7eead730ed0021b878956216c,
0x9fc5c2e5f454c3581d7f3b400be119472402dc670a1f154e9f788f2001c670d1c3bc0087d1070cee,
0x43a7c0b5fb7316c23c507d2592c8a600105451c133d8e150ed3b98162220bb9fb3be242556c3c8c1,
0x925b42ac002998783a102aced712806050a87d104b183628b7718cf54e112ed8e69e4015275194b9,
0x823012c719d4cf00187841c63bef8464bba017c8260b901814592c175f27d80986e8da518e02c54,
0x6b880299f5a8848ed5445c2be5701caf000631c5e382a30080ed001535b0b918da31521278e0a,
0x60641a05c17011f33dcd7ee7e3123a2bc5459c5c2e5f4245a30960a84a5277813966760ce200a4a6,
0x7005b7b91c69c5b0021c070d57015347cb92ac0029a1c56c1c356c52ac4f42d114f9293a1c673e10,
0x85e76bb9fb266b45b169020674710273c607ba6c6b57995067000ab6221e8827a155532e51747de5,
0x8b5a42e9f297c092261b8f068426b3768ba0018887a209ea69155a80d8aa81e0a54d0878cac2d463,
0x1bd3d484be16c0073d6c265a37fa7612cac2f477881f12b70181e0aaf9e3afe17860e26b5b05956a,
0x845196b5b05f2068260b9aa3a78cd41e6b75b0997fa76a50bd1dc097c8ad8b4417c2beafce25956a,
0x8418713d0b44529905c4605c1a045b1518b19e1c56c1c355c0b16ba301534090747d7918df406cba,
0x6ac674691d0dc67001c72b2419d9c17008d4096c73dcc7ed19bb97c81a17795e33f467000a6741c7,
0x71dc64f8cf0021c070d53a2c554e8119c6f905c77193e2e800705c047c6f000b91518986a1e8827a,
0x6c6545b1791c28b3c8137c62d180815406000230c046081e6c020f200241900a8195413b4001be41,
0x1f222c520256c8ecc10b27e0b0004f91a475c4a027a155a754d020dc543b5c1420d8796126b99d,
0x9e9a7470aa1502c54ec31557a4c18a5f25a15400194d8375f122b0181c2c0b0002aa696298b4c0aa,
0x5f6068ea5a0ac337d27f1702b0018a5f25a1800033e227ba246221a87a20181c7842417050840dc4,
0x141f49b4b22280078dde82a6f080351863022800b0cd55eac65b1cf889ee620c1882546b56918130,
0xbb8910d4d68288a001f46d217915e3828080826c8c061244005e654181ad6b88a85eee9fcc15b091,
0x1d4915e46022800b1561b18c1a267f2b6ee2c6836d9a9309758f890335574fc6c24400229613067f,
0x6b481162548bd79058569a90728ccd8f8794c18b9a4361d2079b008158002e48a4c0fd6286579669,
0x511775f46811207914357d1b40d400b0d6120400621a786a1e8819c8902b228541ccac9d88d5b169,
0x5c4f7ba1f4e0568722589d9f671fe86a1d9dc99624c157081ae8c011ebcaf63c37abf5f0904c176,
0xaf19c875a1378dfc01fe51544264448251a5f48a000176895952cd5b1856001eb7b404688040000c,
0x110de1193d2a80030481ae8c0af1a137b009e1c44751171e10905c10d4910015952ec3356ba302c6,
0x9063c7057c40d302457d54c91001194713e67dfe71e7871111624aab0d5f2a800ae8c05f209af23c,
0x5a4aa001c4475c784241704350d4006721a87677620aa30481ae8c0af1a137b007fa7811dc4475c7,
0xd4000ad530d680a067a2e46369c544e1022d471c0607020aa5e4f2905c7468370ac00952606b449,
0x2c5b66a57524157186b085cc26d1b87da3e1d87f1b13f0d400bb82e7ee3e308610026c184743c907,
0x9a67a9043681e0a711c102060b0c3554c2b0017918060002c3b1481b18351ccd6150fd195e5a24ad,
0x2c3b42c5520e7b46c6b51490d4001588a13c918722416c556221a87a200ad194713e629a771e10,
0xabda79e9c40d6ba30179afa54afdad0eac0b09b66a56a5a1ac44915709af8a22f76c387c25b1b03a,
0x7ba1f6042b7413e475cd7e5fb0e9a26719f86a77620c189627abc2d0ac008718886a20bb8ada0cc1,
0x90da8154007009c6fd444d83a9a01224a073f00982d7c0e8002392e1099782dfc7dddb0e8000100c,
0xe8007a20167c6c0003a6064142983184009d89811d3970e7d1557d8263f111d8511fc6405600148,
0x1410815800081e293056002ba302dcaf2bd4f9a1bf0de67a1dafdc673e104046c0e861904bd61056,
0xc060a1062d2cd606c47e7d252358610014839d8bb51496808f84a597795178c4b7960a159ef8c1ca,
0xb42d11846c73dff7a59f0e8000313e719cf841521581713ccf904c4701074089235c64371f27c63e,
0x8f4283107383a7b1a473000a5c04615046a2927c1cc0019551948807c9f66c4101022d184000eac3,
0x2bdc0151074087e2e5f47d8d7190dc0963e948416c62d190007e9cfbc9ef7c13e7fde92eda790640,
0x1f8b97d25409607620e11d000b0ec50d41c611c41cc0c05ca64f8cf609c673e10312819fa4154a3a,
0x18400c04a581c6120d413fcc318400030172993e33d8271a10312819fa418e97d5f0af428545e478,
0x7a4bb906408f6390a0c41857d8260b20c8741cff30c610007356c61838c8bb47b41d1620c826b65d,
0x2e619a00697a5a62529bcdad8580b001cfbc8794f8ff700838e47300184710747e9cfbc9ef7c13e,
0x15873000d55f6068260bb1a3a5598b9543c1e9f45a40f1cdfa0313e71a418f1c022507222570be76,
0xbb414839ed162ed4525a023e12965de545e51cdc64f80a7eaf27bde242122311c08f40b00210,
0xb414839ed162ed41cd49719a023d3e84a59029de7e951bc9ef78de5829e2489c08e64b20c2690874,
0xafce25a975594e522000030877e9cfbc9ff7a5c31a9c020e391a80041cfc15ca156da71aa7c1a800,
0x9546a4f9cf7e983429799698856c88686fc67a1d44901024449a11bb800e3b230785446400b002be,
0x83a7c2903a0015952cd5b180e001d04691d735f97ec3a192ba3006102c743557d81a0982ec65598b,
0x41dc920e39190003557d8260bb181c5b1cf4f80a7fde92ec8769dcc7ec3a41dc920e3918400321aa,
0x1a95b1edb01d107175f27d8101022d19000726df8e516208836b65d1d00069c699ec6a0030129607,
0x7fde92edcc7e5fb902410a0657c4643220ec04a482a8178d828491768cd67d07d6d169208001920e,
0xc04a582916505e3359f469620849b46ac542080018553209fa0301716ccf60a8119c61001cf4f80a,
0x184004691d611c4186c3b148154c1c73d3e029ff7a4bb731a77ee409043a0a0657c4828386a02800
]

private def ch_2_1 : List Nat := [
0xb1553b181c69e7d0e82f8827c0a5a59f916608a542d114b1842e4637d24d828545a440350776c22d,
0x208207c63004c8e002078288778e3b85cca208009f42f8827c0a4637d28393607328878ec77002c3,
0x5f477001531dda759c823f50b79589882ee6ae171dc0062c8e4458987a209a5ab0d882208006a071,
0x4df10570107e661dc0069c3a0e8001bd07264a51dcd5071a79f42f88029a0e7e329828ed0b21e09,
0x18cb9375f47c4545a4400820a624756c22d9ea690c88200241701c11dca4a043a56c7d169b07d22e,
0x7c8100522d1840008c2582891001ef7c5c904e308d8d7208007046f3f4992086f0027d9e82923800,
0x73dff7a60070dcc7e5fb184776110b60a819f8a4239a756c5a6c0917d0400662f9a9ad0e1f04587f,
0x6104f42e0060a819f8a1245f42384006c1969e6a56dad6c1168bc387c07f7c8100522d0e000031fa,
0x6b62d9a8147c83c1fc5d8f81600220bb9ab85c770010b60a819f88e69cba070ab356005446f1bc00,
0x9f982260000715b355b054c1616cba608160020020899c060a59de3359f41022f05877625114a4d4,
0x82a570be7da982d1bde578cfd05800ac217681a859c6f000cf41c6f05816001a79f42f881a50a529,
0xa04670280073e1147119731f97ec38905c0704980715b356c554c1605cc31f5f48023a04df121301,
0x7dddb7920b7d5da77df2460927f89a058000380a71e10184e8059fa2056c05c5b13ec6354cf60953,
0x7a1fd6099f9e19c66d2a0580071dc64f861001c00581600017689e80e0004790241c9c6fd44649ec,
0x37d440e17d469305f1e868b007f9452644f0020982c4421a1d4559b0e0003a038058619058413d0b,
0x7fde967dcc7e40a0001673e114719f731f905800206ba302bcaf5a137abf13c6105a10058005654b,
0x69d5f63a1b87989450c92560e52587b50e70580073dff7a59f731f902c000ac0b02816032dc205cf,
0xac0055948356c613c000be200a5a5a0d163282b002dcb0ed0b440b205e868a037f5c367df99d5cd,
0xd0000ad5b186561687b8385a0017fb40e7b46d4524954511724df21fd07700838e461001a70ae82,
0xe74035bc9f013d8e86e1e6245a3203aa0d5b0a5b06cdf47da8204c11b820a1062d0c83404261,
0xd18783a10a00c81a9c76095b070d52ec7bb147441d22bb482329533420721e3b194284386461016,
0x569a46990f31c865ad0c665da3e60401800518d3595bb0d00003004059fa73dff7a60070dcc7e5fb,
0x569a4491423e4340018e86e7ba98082542f0a657aa68c100716a0ad8b6be08413afe6001a490d1b2,
0xd18e1d40686c8b8ec7f0180015167ad8b925450875f40bc292b43e9f2a9afa6a362bf6b434241b2,
0x15d8429d0e81c657940641d16725f06b66a0f83f7d806000820192c6b66a0f9f68b87f7c03901800,
0x180056c1c355b054c06900280d05d7c9f6040408b40600107459c97c1ad8f4799a83e0fdf60d000,
0x1800ae8c0019a76967b4b18e0b4549f0b9171f454cd55fe07b1811874adaf8b1afda46d9754a8fa,
0x20099c034001cf3bd1c464bba01cc7e5fb60aee29a0001ac3b1553071a76967b4b18e0b4549f0b9,
0x6d876514e30fc000a0247c4487c9e204a0754d7f0e800466f82dc609015328c28091f134207121f2,
0x72c06001f109c667d2300641d08a2f9bc5812000b0cd53017f5ea07b1abe950117d0b1afdad171a9,
0x712e6151050d070306a59fddd0ea402804878953b0eba5fd7a0fe076859b0d9124565b6eddb8a6ac,
0x7ee801b5f0b982e318cb9a58a4c9842e2400d0000180487e1c890a66218186a1e881a7bb9fba018e,
0x8ca2d2b462af876afdaf34c3f0003473cef731fbbc9f0a00c932d8245c340000487e1c6218187aee,
0x2858e9023a150287c43f54cb9195170fc00b0cd53017f5f607212c643a57179f21f41d04012876fa,
0x36c6581e0a9002303c57964339f2570c8088b662105f00e40600117438d9828d6120006a9a79f27b,
0x7824068060003401817011cf3bdcc7e5fb464bb8028030d820fd5b070d56c1b37d1f654e2e04c48,
0x18783a1071c064411c718c12780487224a00176961e712e64eeee63a7f1505c7d1f60460a08e40,
0x73dcc7ec29bc9f0a0cc932d1701800871cf731fbbcaa67c029a0cc932d17068004411c695cf8700f,
0x7050ebd41c000060699374c04018000384f750e68701a000060384f7418e8798903c1a695a787e82,
0xcc0045eae79432000b11d9a96d9ac58d12454905ac6872d098a1da76e0b08c007346d1f1054f273,
0x2e5e2795f19014109df4372300666f088340001c54c3225423686fc9d5c4b9905a7c3a7964043984,
0x7c273658cb336f54c81c001a70cd9660a809fdc4b9905a94341b47c7c27332cc6bd5320cc0054c3a,
0x886ac72c1c0010e121f42c8b69cc390013b254b908e7f686fc60ab20e9e59010e610340006d1f01c,
0xbb8607ed8e6a9ad46454304700ce9c712e64141c54c3465914254236859b449150e4db81c0899ddb,
0x4a1153d0340010570433789e57c50e0a18490033002a90a682a958e0cc000121f5e5a586a1e88254,
0xfc527c8b48b42708630982660c15a551ac2412b09c0067830449ac0c000ac4b12b43f001b669142,
0x9dd4bc8c97c11732c1c001530cdd67127b6382d1527c2e52c45cdb794d881c0895c7d1003ebe834,
0x45e8273dcc0a6f27c28332c06002c961e0e842c83568771ec5ae81c73d1c69dcc7e5fbbb9a5a6182,
0x7400a4753e555cd7edcf87da5306eea0c0f000065541c0384f069d063a1b8796403da56249569e1f,
0xd0007ee83bb830001d04691d735fb0721f871a5bba833053e471193c027001cf7513e070000381a,
0xd2ee0c8b9a75a76f27d9d5c72b61208dde23e6d0fc0083aab779e381a0a9b66fc04117c40734660,
0x5408c8f141f49b4b2120006599564d1142c54b25c461198b20d5466c5ae9531c0c15e6546b430,
0x2ee0c8481414c9f67669c99a75692e432000542e69d69e752b4481200062dab9a6120da0a78c50,
0x3700d0014c9d88d5a5ae91617021e382b01045f19800d03400445c40caab0d1e38294f0d98b9a432,
0x69c37a18542b5ae08e1223dde9b4230020e0351d7127aa0437151ae2e617795e377a0a5066fc05f1,
0x951194c1ad1c0c1610300c982036ee9fc2353210906767048d5a4b940d087127a0b00d0011d7127a,
0x35688a1153234ad2c5b658d75240230000487e1c891a586a1e881aa0fc0ab26c8356c5ae9535e460,
0x6d9a458d28241855ac6831e82448299f9c27ceec7c9f66bc14040408b42c0000a4f955b25c7696c8,
0x2ee0b1117580a4a5556942c001826245408dd674d1d556c971e1069da5b20d5a228454c8d2b4b1,
0x614343f5e27bdf104c147d1f2beaec405c80dc0078d8b82a690d834001635d4900c8006245408c23,
0x2b48d6a83753c343f5c1789ef7c6417241341e30208228197c08c000c9b66ed5a550b16dc905ad37,
0x2f1964a83f001950d0fd789d5209070dc000293e556c971ec835688262c554dc4ac1e508e1a87a20,
0x87a202b48d6a837150b16d9a958c905ac3f3f58478d9882b017bc82725070fc00789d57bd0747882,
0x69454120fd705e2755dd7c64104df48c04008a068bd7c6c23408c0061241705032e4f1a6c480021a,
0x83a8308d11711d60293e555c7260060018208dd674d1dac155b25c769ec83568823ac554de50fd89,
0x22b96b4543b660789dd08ae08b26d0600d000067ba1173c060000603c27035cf47119731f97ec2c,
0x61e0e842c63545b71d5360a803bdc43bae67ba1c891056957986a1e1809513a0782aee9504963919,
0x98e54105795406635e2d09c001e0ae9fe2e06423000ce342079988b2b83d1062f03c002040e5b017,
0x19a2d08a0a944117d1b4060000b273bd53228c2790027001ad17e545e97958866ba02c0027306023,
0x7eccb0b8549a47c6291903c274ec23bd532060a89000f002739a9ad08c000602398e541057a5e562,
0x1b88b09c007ba1f871a50600005d8729a0e84182a00ef710eeb99ee87224415a5879ca7bdf0bbaa3,
0x99e5e025f21f88045c3f001cd1b5ef4530181c955fed039ed1b51490b00043900729ef7c30181c80,
0x9c917d01b0666a09c0009d8b0b1fb9f88e0fdca415a8855de9aa5906df4b8027001ef7c30181c08,
0x7edcd450b62ca6a0fc000fc7eabd147343f001f49781181c08124001f0c99a914779a88543f00281,
0x9c0060d7c8ea551e83f001815e5ad1242770ea00fc270010e401ca7c0801b9f222e070484e0003f,
0x70e819f81b0a48e95aa65fc08b40e799ed1b50895245525514138001398b0fd19429c6841a509d5b,
0x429a51395b6b44e0017c2de06b423a39d5178ed1312d485514525a014000695815e55b125b340907,
0x151e27655115000aca85bf054000c945d1432df06a1ca930520001b0666a140009042c7e5fb70050,
0x8404e60d0a695815e55b6b4496cc50a05c3a8102700547eeaf1484e001cd1b5ef415148e495221a1,
0x60c2ca0c29a0aa669c520018b139c64657c2de068260bb40e754409b46d452495129179847513800,
0x6b449141b3a05c340aaf7005409c00c042c81df95fc8bb40e7bbed1b5215525a3681141540047119,
0x17f5f609140004390032df07284e000271390e401ca7bdf032c6e838527185560d0a695815e55b,
0x3c4f0d6ba3018e86e1e6241809e11859c613850b40e7b46d45249545d1425df2735f9bbda08540d,
0x18004691d661cd7e5191cdc60600063a1b25517450977c9d6735f9bbd1c681c68540f0000a035d0,
0x6719b4a8180018963a1e03400019587e80d64c0e13c3574195646d0870e7b46d4524186380f87989,
0x55ac3ae8c03817f14207826bc684de37c187ba1173de82dd0a50c72874429a01209c00689452561d,
0x2ba30179af2bd975a137abf0204450267b85db8a4520014f572c3ae8c0af1a1378df0603500148,
0x5e452af2bd974496d1a137b007fabf5fc0822c4499ef6b840911e299a249768434b852002c357c54,
0x5b45c749408a5db124003bcee011ee658176721a876776222589c2e0b5fb0d47c1e26abd454ae8c0,
0x15c005d96d38dd2649f57ddec790550000489d790b65d1240822c0599c3d8a9ddadaa530546a4976,
0xd47c1e04915546692a544915774c515d799748b0143d8a8490000b5be03708c988545790e3649f5,
0x2f6776968e51eba3002eaf1a137b007e4493a9964780402dd880e050b6b56918c44a21a5dc212400,
0x75a014419615c000121f658520000d09d8760a0e84280b99c4415ca7c23932c5284e986899c86a1d,
0x735f915c0a4f85873dee87cc16721a9dd89695825b8490020f52aba301a2af1a137b0016000149d4,
0x87d98655a267d19896270b6afa0cc115c000293e4a458305cf332830c1ee6962589c2d0c0001251d,
0x89e830b4570005615d4855ac3380560001c7586c1611c71a1015ac364456002d015ad115800011ee,
0xa385c6394f0c0004691d735f97ec3015857071d31601c000047ba1f661936899c86919161a530625,
0x41423706f50c000751d31620f7e5fe689cd41514754c941e03a49984650a2309b86a1d9a1a5b81f4,
0xa082915c000122565456001878384e14030011ee87d9864da26721a6968e89d8e0b5fb53dcd1b47c,
0x41514754954085a141915fe0713a0e80e56045f415c6b06e8f16c00b40e7b46d45245a001a569eaa,
0x4506d7bda7754953246b8385ab0eba3017f81ebc081a137a395191e762b51740083d4a161f9689cd,
0xa15d90c0000c02763a1b878567505b1745e1680f03c00b0d91178007a1a27f60370d9f759f99d505,
0x4719f16c00abe1667c56001cd1b5ef415142545ab0cc01417f2de07af04e83919428206847260639,
0x81a13799f8e5d9a4d9c66d2a0c0007e5fb16dc673c56138c9141174505a680937ca15bbc5600211,
0xb05aa3d7f245f49581b0b000159cd1b4307bd054500b255e816ac3ae8c0688505fe07af1fd13a0e,
0x5fcb781ebc13a0e4650a081a173c728e458a4dd91580002de8161f9689cd7f603450c91ae0e25457,
0x140009d8e86e1e0b00487e256202c000300b0567e45816dcf0b0007346d7bd054509516ac330050,
0x89d8e0b5fb53d5fae8c07346d7c07caf1054502e684de70495c0239bd69308ddd5f20922c050f62a,
0x213161a2a485c7d1f60f6f1092799d6e00aa590900073dcc47023000047ba1f6899c86a1d62225,
0xc00016dcf718580b8007346d7c105451c132640bd63d08c24718ef8451c4645b9d5a70a95f0fc24,
0x84e8e689a5442ad69c29a0805001c605cef8451c9d68069d81a9aad0a43f0014f09024001e880da2,
0x7c99b71293bbde34380f001d01241c03c2c61e0e8404e141840142e7e5cd08d14324300918ea8c3f,
0xafc384a89d4f4170021352a8eae8c0689a5656bc4410a4b1a1379a72dd7c81a0982c954aa7554c09,
0x81a0982e89025f2bbde34381c0018e86e1e03c0f00193718173bc81ae8c046680af2bd5f181684de,
0x4a075fc3f0019c66d2a0b000a727569d461542400114254b9a481ca3a8f0b41c001a54410a69d7c,
0x684de03c2c86a1d0fc5e54d4f071c475a9c03c000d424b99c441514256930ea406110e781e57c953,
0x451c12555ca4c1754c505fe07438127c9e007000789e57c50e0a184900170001784d4aae8c068abc,
0xd6ba30275af2bd69da137abf5197638dd2649f57ddec7901c0014aae8c0af1a13782c8743f75905,
0xa02bcaf5a7684de112bfa99464f42f276b54550976e0b7684e00207958117d03e12400071d33bc81,
0x63a1b1257f54c4e52a8eae8c069ebc9d5a137ae67102c4151405c95a4c0f001d3718ef206ba30275,
0x1084399ee976e05138002e5e27c54504c14242309a16f08a06108684241c0000f7a03068aee7f41c,
0x3ac4c8bd3a0f4a97c1712f98c5bdf87083d0003515546692a54543a9001c54d7f5ea07824129a007,
0x4c228c02200011342308d8d7158005fd7a382078255c044127d1f29a0400f85c108439752e2b9ad,
0x289400f40015d194f44614e4976843426682f0515cc510004726e499a1da10d2e15c000e9e27c640,
0x138000c1fd0b68f139d56e91e41c3d54d4f2e45681e0a11022a95465b6b5241d84ea391458490065,
0x15546692a50ea401381c54d7f2de0782411049f49a05c10945426e9130687e16f7480f00292a3c2d,
0x71c2e7e5fe08c0f6080da02e6710ef4161352a98ae8c06899c86a1daf2772f5a5684dea383d65835,
0x2901544751a890702e4c0fd5f20b7701c001845f63c0b800705d99063f6117c4c01c0018783a10,
0x8843d00055b081c000d5b1d5c071a569d0aa6e895f18a8260b95409771de9a0fdb81f47041990419,
0x6105590546705032668978e0a04412c05f19a0d201e601440082c3851090b056f071a44491572ddb,
0x14c006124170503264b9a244e78e0a044127d2686d042915091104e0001954d4f0f57c4293069579,
0x53c3d14c4e6969b4a8b9b6145b0890b044e00055519a4a084e425301120710c129a04e001da5ee05,
0x780433f63f7642e001a569d0aa6e8910e0b171e0515035019076e051740004a070200999c5700153,
0xb80437d0381713d40c467663f138004e051138d55eac7570577ca68b81f417690154475182ea2530,
0xa6d2ab62c2b044e54d4f2e490121034e9c170a412449f4bc44616077e04c0b8005e8e015d5ca2668,
0x754b915d089a065362e090230c041f81e600204800182626782f5c4475c78402e75d1c46690695a7,
0xb1e3a0255c0aa68956e07d1de2c83c0c2b91783c0015353c484a45569448001d6441fda7102a7579,
0x81e4ac061071c4e001d64411c7f69c5e5d717857849539a1e31c60ab8230c0448000483557d8260b,
0x15e075e4440260b14d44461927489a7dc09002e08c04e0e144649d2391f81380010c424652e11c44,
0x42dc4612759e1460f1a8121296956d026681397d82c3851192749f77b1db0240054c711384e00012,
0x25d302809002c902409001cf08df916c230020f52858ae8c07e5fe68abcaf5a13782c86a1d0b911,
0x52d59b0eba300e0af170684de37c0a1417f0602781e09845e863a1b0497c429431c8429a0090000f,
0x2de07825001092e50ee93ac4c3fa337e1ce08c0052d59b0eba3005eaf08a684de37c1803c0008c09,
0x8297c108074643198018002bf604909e0185d9c4b9946416890883a81a405f04261143060001417f,
0x9a822000540d6ba30179af2bd15da137a68c01feb802354c18154240fd46712e6609052f6a508a06,
0x3091908c006604a78d19a30c108c0041514704172569305c005f0424b84481cdb29d170e4b22d9ad,
0x684de9a3007fae07d02281a090226005dc49e29c085bc08e922e41d45cb43622d0600008e4991047,
0xaa309825507c210ee408b41e074006398783a100b5fb71c1864c5e14947ae8c054d4f5e6bc15df2,
0x7f847b81f49d6785196d0744201d2e9804481cbf131c78424161701272350740081a098ea3c35008,
0x2fdc78424161701272350780064c5e14947ae8c054d0b44579af184661c415df2684de46668c01f9,
0xf4c1084005f04201d194c12e980476104481c4c0791d445c7840d27c70107800712759e1466096d,
0xbc19064008a5f776c21001530783851021712755196d649d2391f8078004751171d82626d29dd4f,
0x7fae07d01e0657c5f5300140082c3851190085d25b5466927544915711cb76d1d44538809c760989,
0x7aad501805024047ba1f6899c86a1d6222589c0f0601d02ac951eba30179af2bd15da137a68c01f9,
0x7a1fe6882c8744581e09044121357d14e6842c0710d7a99ee98e20576ee2418060000100803799e7,
0x5d0bd53c0907055b05a52429b514b903c00519a4a09096304c8e009002c3356ba302c8af00b68458,
0x69d6d0618064912455095dd85839cb126210d82d76e5c03c008e205792e2418180011d445d060989,
0x640002c302514a161e8ae8c07e5fe7f44581e09af2bd04412134530b21a9a00703dcd712759e146,
0x8bc150001918c11b820a45e6878c93ac419001f46cc1912c8f8c1e19a17815c1900169ac4b979517,
0x321aa83a83a8a7c0a5da7627d71c1954d51bc9ef8e70181dc107c08112574604006c4699a48055b1,
0x81e0a02087358d499de15e01e00153545d0bcaed1f9f0839f47d87fc0413106528c9b135e2d07400,
0x46c46055164b01d054006a815a8a3f760150001e6a8199f019001164b08207b01078008386a07c00,
0x1f96845ce3201f25d4930640067afc86912405a5b62846090b445847101f06553742f27bf0181c44,
0x7b01099ef901c9705220640081e0a021e395e126cda05a4320780054d51bc9ef7c30181c0895db3,
0x4b12a21cd699d7808975265a084823001d2391f8088007bc827250708400321aa882830a67d71c19,
0x749b87cc24001e335023696200be7d71e12681750c992748e45a4227d6ec7d9b004c408b42300116,
0x74e3514270010b610190870181e0a0202354d517402494a1204c147d1f2bbc7e45c23001a05d592,
0x778276a82a54c3212c1e047018c01e002f21e1ef9ab0181c1b022570a800085164ab01829a478d5a,
0x85e553de20d0fd03c0069589a114f2343208c007101f08d82a067e9e88e6958971d4f4682461212,
0xfb21fa556c5ae9cf7fde9801cc69df97ec1558c1e475117418254c2386a1e882ee235aaac032,
0x780002ebc3014a09c007e95573dff7a600731fb08e1a87a20bb88d6aab00c8217954f788343f41e,
0x62d2c45da51d6690b80060a7a6242353d1a0c8246104b849e382811c06300a800475117418254c1e,
0x5040f0002a42d8406421c060a78c2e849d071e179f6ee0bda59f12c264fa5d419001a00917553dbd,
0x7fde9801cc69df97ec1e7101f06553545d0bc9ef7c02446a126130194813051f47cafa1faef1f47f,
0x545d0bc9ef0911a8498477b0194813051f47c87ebbd1760878a066a06c190000f684277e95558dcf,
0x749b0089f3bb1f604c408b42200182a067a6242353d1a090328488f779e382a62095f406c2300153,
0x97017d2306cc4b5a42a002078288578e57849b3681690a80008701829e335212680240b9755a592,
0x69df97ee832b41e58dc40642342d84089c79f4290be2006400089aa9f02a090b984917794220002a,
0xb09d4aae8de03c000180f86e1d0640b09de86842c68806002c87e955b15cf1a60e7fde9801cc,
0x78d0f849b96812c5a4d67d1b40780071e7d0be209f1a50a6833212c2e4995a419001a1bf21d05415,
0x2e5177946584a40682fb70475489c97bf0181cf62151b95e5c715b289a7276c1900021c0607828f6,
0x18406582a067e9e88e625c753cb16804b849e382825c0630064000641e321aa882839f0290aa7d,
0x9a9172c0807c8140422d0400060a819e9892c5a084a52778137d26a06c220011a42dc760a7e2381e,
0x1c407c1e6101954d51742f27bdf0c06073d90f6e5ac088104b11607410001aa2167c95c4006c7e,
0x38d37164f695869ac1e53f5e2775ef7c5c904df48d040064006124170503265692c589878341dc14,
0xb16ba73dff7a600731a76edf97edb60555a551b70411d445d071e1054c140654f5a5898688d01800,
0x6ce3404c00ac2a11a415001e5788fd050006261e882ee6aab0794370400002ac90180fb21fa554d5,
0x4751171e100414f055e504d8478e0a907017bdc1085c940cff3c410000143f5f1085dd754137d040,
0x7d1c775d8262668b4843694ffa6dd540c991715c01800b21fa554d573dd47fde980153731d669dfb,
0x68445875a20b0100000674ec90400b09c0f528587a1fe685a27f42c86a1d7584581e094751104811,
0x34207041fa555cf75069879ff7a5cc69dfb69433a08c8609890be9b53ea42e4130000b09c0f529e8,
0x86e1e7fde9801cc69dfb69433a08c8125826242f08408a6d4f95c14172a40500014184900287c5e2,
0x3a5314d1db716260500004c1402c2703c1081de8685a27f5070b21d15813002c87e955355cf75069,
0x11c141418454d4f900c972af50a1149aa476b8070010e608bd024145b6b5649db4c414002d9b5ec1,
0x8254a161e8ae8c07faee685a2af51e41c2c14e1d3d49636849045f49a0186382d0d83e01c43970ff,
0x79deab5405030047fdfd73dfa7a1a204c00415c17541301ec87e8d57515301c0002c3009c0f04207,
0x91f85c54e8f05da560a9b0240045145609922f6c10241c0240074dd6b240701c000040200de6,
0x9c0f0414a81e09ae8c06842c87453af44913412045f46382d062680d443ba40971275519a715409,
0x86a1d14c4d048117c8189a043ba6e7522560345abdc0f000815c2dc050000198783a10bb9c701c16,
0xb0ce0141564380d0400052d480358e16a1b45c9504000051d07351d0582703c1052a07826ba6842c,
0x7a1a267df97f80903dd6045d541c10475d052d59b0ce002400040f50400041503740995641100010,
0x77951789e37960a4206b881a56252dbb60e0982092c0a0000100803799e77aad50140c0101302c30,
0x381a13dd0bc9ef7c00a0598e879550ada732282a0c29028004740a469555918bb19a023cd584a59,
0x95e3b340333383e1940d99a4653dae004000040200de679deab54050300404c097e9cf731f97ede9,
0x198783a10bb8c871c0708416556c969c1f1a5a586ec8356827102b7c2dd458490bd05bc80821d53,
0x100803799e77aad50140c01013025fa73dcc7ede98000a
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 840 73 0x8000000000006d00000000016dfe00000000000fec0248000201000000000000000248200019d9991d80100888dc980000100800888808000118010080898c602b90000486400000000000000000000000000000000000000000001001000009000000000000100000000011000000001000000010001000000000029404e0820083a4881f2000000000000000000000000000004600002000000200204404400400000000000040000044404040001a0044000400580002000000000000000000000000000080180000000000100000000000008018000000000000010c00420048020000026400447164c080080019899240000000000200024326000200008191001271100000000004000050a3000000000000000102040200ca011400080000000002a2aa228a810410416eeeeee0512486082eeeee6eee0514412516eccececee0202020490092496496490410450eeeccfdc101101102c920b2cb28b20b2492c9209000777777776776000000000000000000000000000000000000000000000000000020000000000000040000800000000100000000800800000000140844145845000d4106416c0c8ccccc844ce6c4666c8cccc840c0c00c0000064446466206ccccccc40c4640400444ccc0c80ccc080006ec640004cc040044cc64404ecce88c060060601ffdf9fe7ffffffdeb17
      ((Nat.shiftLeft 1 130, 0) :: (0, Nat.shiftLeft 1 129) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x50d6a89c581f9d5a0800a01d66319144282000942491239cf835681001536066c75e482818443e80,
0x48136dd4b5723210281390fd621806c498136070fc84a09e3751d35500f7f95d6a5964999c7a8ae,
0x75e84a18003a5b457685001886020784995545bf5495042e840015f57111a0c0025d4d739d04444c,
0x76d37550ee3d15112a11849ff09e88001349e6870026699e699a95b578c9396836b9d8631d69b184,
0xa1d2433e8600190a1e886a5a14ddb6a25513f1841d8538fa880021184827a24005815d710f86855a,
0x6d9006718b6f9e7201b905288001239e687490cfa1c00a1a719ce759de78a21ae7815976d5448e79,
0x550f778cfa60590610992e5b7921270f43f31c62739d184405545101792620c578d0563ed60261a9,
0x81e86a226699e699a95b578c9394f6561db77a8258682002719ce759de7854dd575e87559dc77c97,
0x672866dc156d9ff580f8569de04dce744098882b8f42108e11a08000fc3b7aa8600285621806bdb1,
0xa19b7055b6580f85696376e8a0011d4986a1fa20a2000a09bb7098b3a5c4621806bdb16860765926,
0x62ce9401c4621af6c5a1a2a8b6dc3f0ee867e19ca2800055b6580f8569de04c4373a8b0011d4999c,
0xa2d4d25dd046d98260fda2c006b9d8631d69b18475c9e07dce8fc430a0fd8f99811a10a2c006edc2,
0x855121198b6f9e70f83f6ea8e001ce04db78c99fa1a813c8fd1968892e8d001a97115da300065a07,
0x561db77a8d02042105ae760fe631d676984a38fd40281576328540921e3121c002608f2e8fb58cd5,
0xa363ea3c00760ff5728e00184191ae49d5f2f238a34000b82f89a810026699e69578c956ce53da83,
0x34931001b78c83f67e9079c53241277818ca44000348d738fb0206c20221a4000054137380802681,
0x2293a50000fd9fa19be79e90a400004409a4a8fa35be8fa860be22a4c006d9ff576920011c47d31,
0x630bc201e03acfb3585300160575633e2950029426890780f43e98c49cc812a92a5000a41b704dce,
0x14e8f6dc1373808a4e8f0003fa19be79e8fa448f3f50024a8f0009a0501514db96dd274dd9fa19be,
0x571593d28f0006a3f5006758b249be8ac3d0f1baa500057d593ea93001ae78159a4400a51dba55b6,
0x605920f9be4518ba5c00611e324159a41b773c1119292a580077294a5000a3a8f771dea458ca51da,
0xa6c005595477e9a00160568fba640005411a4a98002906ddba04c99738eb3e8080248c53e3879e48,
0x200fba729d78cf73e95c2e61d49d93129fea58005669a8752335a9ba7400028068a69c000eb398ae,
0x1963f53de33dcfa610912e4e349d92129107f892a5c00a5a97a61b70fd9fa19be7aa996d814039b9,
0xfdb76e8137383e6f8098882f0b42b92a9d0000d239ce3ace6014b95721685800a60146e632200fb,
0x561db77a8b21c0047526670874c68f54dd575e9425e9676e956da16a75e7a61b767e866fa9721c00,
0x46d120f593881560b1e64c400a0a8aa15886bdb1a31a121e71998cb99e699a95e3255b328e53da83,
0xa68d62b8e350cbc205444c4004c5266599881cfd07dd51a83d881310019c20e866f8803ec653564b,
0x78dd354cd6758e32f144001a14c5304ad9c20d80a19ea6fa07200843ee29354bd4611b4499378dd3,
0x925830723c89d935a90950c791e40020d723ee16001304ac835c9803ee073556c2111b89d930f5d5,
0x96a26a0199759172e531001d592d5307c2875a0792995211566fe5a8a5425a4bd53952934fe60a45,
0xf6205582c0d5e696a26a0199759172e544001886bd316a5c462dbe51163598790f6205582c0d5e6,
0x6bc79035987d12668c79001e3751492cc0f8a5d943deb2f5838f1830018c61ce35a8006bc791e400,
0x52e320fc4001d31390e96d18b6f8794c0835c8ec1e40058d66859447564b54c2875a4a5594260d6a,
0x7363f0400f0a1eb8a63e2f4467f60d5413100095024fa8c5494c40053497739d0444130484c6ddb9,
0x4c400739d004d4b8c8ee1014f42e3f5489f0a1bf8f99511a0c27c00020414c632244ee42d4953c40,
0x269d85100056ce53da8358479a39ae631d69b18475c9f4c49a8f8288fc9e53e123b9511e40044531,
0x105e652c861184545486000fc3b90b1194921a31100098c9e6001d2840096dc86a1926670860015f,
0x26699e699a95e324796edc262ce9401c4621af685e66dc137384221879002860ed9c7b1e600008,
0x4c09746220bc2b2181570a3ea3a8d4711f5518c7823c001b67fd72044f88f56308c214ae1160086,
0x6b92763053000e63d113359210003f0f9ba478004ae7e479214c8d334c0062dc468526672866ddba,
0x15c245ae3b993551344840068526671e77a94414db65bdff045b78c80f744126e480859215704a,
0x53d848fe450a121000f45511c9665b53c2c8fe602ce7e00012041d14c80058d21398f4359544d121,
0x48400024110549da05e83ea385bd544911c5998491638001214c9b98592459a7e570916b8ee631d6,
0x9fa45571846ba3c001304d0cf8e000621806be078f1bb6f805a391e14da9711c6609448e1b78c921,
0x7b5d649d84139b98f880a04ec025b767d210023c3b8f43e891256328f000551234714f8fc288e166,
0x27e4711fa698c78e820015375e486114f78e7e001213a5b462d826edbea391e8f15f268bb6b9c6,
0x3f8fe002689a55e56ce53d8d558533a3c0041d61210e556d6d4ba8d001ea7a19ca265d15caa8d28b,
0x95c208a68f3f9f35b5644ba8f002965c12e585673ce2653085225f37cc003d8e5212960015b10445,
0x4c8916e4284953538d6a441af2024a12883239093b0651e98081e8b5bda98759d6859c8d1b679c1c,
0x38d105fe111792620c8015cfb8d056244004711f55a9a78cf73e991570952e46e6ddd57663292c82,
0x2b9fe4944aa3c0062d826f91ea0a8f54dd59214f78cf73e990254b96de3249c3d4c8916e44c189d1,
0x8e15353dd58fc6a2e8281964a3ecb86fa860adb788809244003dcfa255b78c83fa19be4c9b97a880,
0x3a5c4799b76e9886bda104c09055d149a227fc860cc91000913a500711886bda14999ca3d5448d1c,
0x6bcbe4999ca1a8f6f95420123470f88e14f1963f2f8006ed8b3a5c4799210000848497245bb7098b,
0xbe62d826f85313127494823e9544714f54e4814c00a3a3c6a5b4621af0345314c003a50071188,
0x1e6719ea7b9f27d34c9173813049b76e6320fd2114d5f25c936ba8e510ee631d653d848fe3e0a053,
0x81de70140d738790018b609be9188053cee3d15112a127ad8007dce3b00867db7a04091e40076dde,
0x6406a84934545543b89100097a3944a45c6631d649dda611d7139b9a763e7b4281e4e962180671af,
0x621af685262019d8d22e158833eca5000e9401802455648d1c8e1537546a24400a3a91631d676984,
0x3b8935462b8499d600e41e400559234723854dd5920b71a82d0b1273f44e6e4af16644598a56a5b4,
0x1da866ddff044a5000797709162d826f91e2968e512912edc67b5d649dda6104e6e63e0f0289194f,
0x54dd51a82c6f90062c790028e512917198c75927769846402c6fa3e62ce9401886bc6a685304d19c,
0x4405e4988315e34158fb201b90422b890080ca212ec0077de10b0a50015f1e5df784a55592347238,
0x2f80040df42388e001537564853cf73e9e364c952e5b749c3d188c7739d12ee116017f40cbb00151,
0x2ec006859c7a9e75be1d6da9c03a1d000108a9554428b5bda96899c6d9e70522e001b9884100ca2a,
0x92c820a1254d44a31dce744830208e621806be07014be200fb1947a8ba1d6a5c69756f161e88c00e,
0x20057fcbe79c14201fe8740062d826fa82478bb4711f55a9a771df3dcfa78d5c64c952e46e6ddd5,
0x78d235528b001134dc4a8b8004711f55a9a770f73e9e3629be254b91b9d56451e161378804a31dd1,
0x190faa4dd34514f606488b800478a52e28b44d374662e570c7739ff7f89177005051e724400640cf,
0x401c4621806bda181d266721d54dd575cba245bea19b7045ffa25518b8cfa2ddf48d56244004dc51,
0x241da8f8bb6dc3fa19be7a9e7294475529b48c4700011145ff3ac7611d3479c6a7729d2ec002ece9,
0x601356d16f11c00564bb768a52ec0053c9091a3e0a0bb000e9401c4621806bda1849265459c3b959,
0x9c67a9ee7c9f4d31e491a3a916312747d846404762d826f91e2ecf73e8ee12895321b7545e8848ae,
0x5654f241d853553739d07564804ddc52c231a90f4aca1602111e40011e6699e695795b560f611c00,
0x1075114d25dce741dc52c353c622110910026c1e5075114d54c97741d57714b0b4f1888441e400,
0x26699e699a95e325583e4f62707924559241d67614d739d004ddc52c3538e2236044451d362844,
0x4dc518740054dd5245dc5586a48e388740025c993e89100159241d8a691c48d53756381a96377c79,
0x6d9ff112719e9269ed729f0f89f4d31e61d4711f8b891559dc11000a44f462a2e0021da4544640fa,
0x426345b0530011c47d56770973dde3a099361d0311c0014c476edc2485b76e98b055b33a500711a1,
0x5fca284479001dc90c97598f73e9e3a093064d032393461d7f17127844c71d1ce74457020be2003c,
0x164b76e52713879001b714d560b1238e16359a441e4592ddb949c4e14c003dcfa78e8264c5b40d09,
0x5a84075a8011c009c67a9ee7c9f4d36084754dd529453245dc5582c48e3859a441e4f73e89511c00,
0x56e6c118f63949e8f9588fc2814c0011e6699d4d742699a94b578c956e833d95877897244f778e32,
0x1e4fa404622d60f11c005104e6e5c68f83e0f0287b6465bd9d7aa34058790026699d4b9a66a8355e,
0x76d548f123138596e479002912ed841e40011e8e780ee3d18c64d5c759da60584544a58497f14d27,
0x611d78fc9f0a1318f9441e4009c67a9ee7c9f4d3608794711f551db632911e40053e46924b349c79,
0x934f6560d30027a9ecd39f27d2ec00a387999a679a66a578c956e833d8e56b95876dde631d653e6c,
0x50a3203c07101eb8a5832f63f7f54e1100053d5375648295824ad632ee7199a67535d09a5985795b,
0x6edbe11c79a68d34726699d49535ce7426952d5e3255ba0cf6395d6561db7796a5849713013049d4,
0x60c0f8fdeb538bd7f4790018c5a9936bdd9035857b910685984a0470018d21c446c588390e96d18b,
0x7ac724d00021d664c0d30015b1e683758790016f5c99f7a8ec670870015ba0cf6395115854211dd4,
0x4c21d001db7789713013049b76e6320f807102291e5bb8f64034db068c5d6d4f26ca86661a167124,
0x5be3c670e47b9985a92874da231dd44d0007a9e90fa3c001b06d1a3685b36d415051b7a19eb67072,
0x661287a400391ee6616a4a1d3688c77527a0013456558758f656dbb70a3d240e37648c6161d59930,
0x6ddb934d9f0fd727ede90015956090758f638dd95f08c6167a671ea7a41d5ca494201835a234405d,
0x7ae861c99c4c0790015b3d95876dde25c4c04c128c807102291e479001c28f5664c16f7a5de04c12,
0x13013049d48c9eb03de9001bb709e66dc154d000609346f87970a3d7a5b068db56c9a16cc15051b7,
0x649854a110660bd001d460c0f8fdeb538bd7f4bd001b068db56c9a16bdb34d15ba0cf6759587796a,
0x68d285080056e833d8e57595876dde5849713013049424463201c408a4bd6298c5a9af7e8e3765a1,
0x9e90036110451986292874da231dd41e40077813049b76e63201e31509ef0ede67b0e75c9830019a,
0x685b3150156dc3fa183b7e19c9e800569603e08c001bd4b4797a4bd6edc260d59241d638dd923185,
0x660ca04d1a8c8402f4006edc29e9605cc8c778e73e09746cd632ce34a0de135009ec006c1a36d5b2,
0x6c84d685b3a1854670fd66094490fb1c27d00092574e26c1a112deb9f0009ed5b2f4f648158778cb,
0x25c13049b78c8078c62950a7c6edc29f5605ccec3ed1b5d0d632dd638d204a0b31763f9f4006c1b5,
0x56dc2240e3421b068db2685af6cd6a1501474deb31dd4304f2440d62f40058173569084200076dde,
0x481288a5821363d90166175243ecef5bcc5125e875020631d91e40056108420002f67d56558758f6,
0x4a1c139d6a6bda12f400a69491e4bd69d605cdc87055d421de25c4c04c126e51b8c83e5d0cb01dd6,
0x560f656dbb70a7a9f40025c4d3dde34016a151c27595c9f40058173421de25d1b3dde35d0cb64dd6,
0x1519c3f59848124608728f4bd000f641d5b7095f26854051d638deb5a9d4304fd440d8304009f5de,
0x51b77ae861c99c4c0c1000bd69db068db56c9a16bdb39f4c1561de04c12135b78c9eb9f1bb70a86,
0xa0cf675958778973dde311c47001b56c9a16bdb33055ba0cf6759587796a25de39f4006edc28f415,
0x5605f41d5f269d6765853f5a2871d4054146ddb95a9b10fcd38700004c126ddb97bc3f34e820015b,
0x608476edc28f61c4a1989f4f778d936294511c0057c9a38dd9614fd391103627d001a39f68277a41,
0x1286627d3dde341d8a561db7794504db7650e267cdb4c0ef58d9400192798e37bd9436cfd65000,
0x651a39f5a16cd34055ef650003a4e7615d717cf58715841d5f269d99f40076dde58c126e5305ca1c,
0x324793c4c72f5bd4b4477a59456e833d9d6561de25cf778d8a5a9af7e980686074a19611c006edc2,
0x3e9e36f58a6eda37bc821b92531c4a745a2389a16bdeb5a8105562a11c0099a67535ce7426952d5e,
0x50a1c3c87900151a25b3685289c54d52dd01280011e719cd1c47d204a29a559dc9dc97245b79d4f7,
0x269e35249060c79000e3440d82f40056e833d9587789713013049118c8071028078dd45240f8c5fe,
0x7a400a0d11751816500070934055ef360006c1289c66699d4d739d09a66a6615e324796edc22f584,
0x9c5238e0737704c73d27570b239a7d0026699e670015b3d9585e5de131cf998c95e4006119060514,
0x25dde74cc773e679a55b560f6130009f6679a55b5e4f6a0d11561de74c958c84c049947ac0f13000,
0x78d5f25dde73e679a55e56d583d9790029a53e487a44c57a6999e7148e7d8e09777073130001315f,
0x3984c0004c3c4c75e5846416a7a4bd4512799a67921a2736699a95e56cc99b0f6a014e65dbf13000,
0x3f580129a16ccbd19079000e9401801287968da16bdb33604c739d1535a22f5841912773cb257d5c,
0x78d7925ddc139b955879535ce740c752cf1138009c5234a0af68c79689d131cf12b4938ac79000e2,
0x49e6699da2736699a95e56cc99b0f6538a06fd0f65ca00016a2e5b12b400739d153671689281e400,
0xf73e8952e5ef2540025cb724dbe8ad8a1ece85fcb2838930014d52dd02bc003c5101e4c72b545,
0x6dd669f8f778d3064d9f239ef672861300013984640a0544af9c5364a1a3254977715648c7d24c4e,
0xa1e9a558f778d81642434d8686ee8ca144a6004e001bd4b585131829214f139bb70a418f61d25c91,
0x23a6699d4d742699a95e3250756280778402463224c009c5274d9283308e000af9c6734827561678,
0x74269578c94455b7089569d605cdc146d8232d20254009ed824819832cca4411b26c95000f73e8ad,
0x8c9fe03c99002719cd209d678a1c950018424e9a53e48604959c673482759e28724c0099a67535ce,
0x68d1a6d50e529972e5bf6b14756dbb6244e00185609007127b56e833d9d3561de31c990484d261d4,
0x6cd20150cb6611011c001389378e9a53e482566699d4d739d09a55e32499480cb3291b581a76c198,
0x11d53755d71304e25ddc7795625667534af7426957958420f669db056dbb709a39067a269b2609a1,
0x15ba0cf6395ae561db7798475c9f4c44e0015f511c26b95b630f67595876d8453e3f8f82813000,
0x25c006118175ce64457f848a142c41738138c893481286099017d134009b24c0032cca46d1a25093,
0x269a76c09968d826c920685966cccb32a101511b660fd260930017425c9a001a79e899001605cd1b,
0x7ae868f472671243300056e83280003291b2610c689987349f0026c53c4e6edc22404677a4024dae,
0x281de6edc227c99050156dd20609eba1a3d1c99c4909f002916b9de27d20281bb70899050156dd82,
0x50156ddeba18726712433000631d6268996d193648e63300025da76c1a36d5b2685b33318c75959,
0x27c003f0ee1309327ccb48128330a06b9d663093001bb708de331ae269a7265b468d82685b36d63d,
0x52408025a72663268da2609323ca408a45d32c006409f6edc2331d83fc9a64c9933000a38a0631d6,
0x76dde281bb70949020096de8605054672293f47010d241c00032d204a0cca45ae781de268a06edc2,
0x10c006edc226414054546ddeb3f686670726584377a1003a9c10c0048124608728f472002916b9e0,
0x511c2761ae56c9f3d9845455876e1214c43000cb25da76c1a3689b56c8f2685b31c043a389f9b04e,
0x14c005609041c4e0015ba38a03d9ae561db27e6c6104e130ee5461214c4c0009352dcd741d210d5f,
0x2400068c70685b336015609ef30470001b2388ec689cd7454b17e1c3b8f553d82900700018065a0c,
0x1198c75a6c611d7139de1c1b0240ee5254f90182604e64457f848a142c41739d060c460014b5460d,
0x4c9b97b17225c0068c706c8e939ce2615d7689d117e1c3d493001a1361b31c0005615941c4e001d8,
0x3300025c9f32c0004dce0200974a3152d493b8a0001b77bde627c0039ce2661d0748096de327bc3b,
0x6de324c9b9331427bc3f379828f4d36c1b2685b3304cc0009327db04a097378007494b01cee8c549,
0x3d18a13000a462e63159760460026699e699a95e324436f52d131bb70944332911384610c00778a0,
0x47d3664046001de24d828f4956c8e2a09d1688c1001a16cc15305ef254009d48e9dc95119db551e3,
0x4a046a384ca45e076d544714f8fcb349d36340430018c47d366404c001bb70944131bd68cc1a4446,
0x601a16bdb35aa8954444001b2388ec689d104c12871b76e5ef4297220935110001104710e719cd20,
0x6bdf4034cc00180685af6cd6aa255111c004b14164046002719cd289d9a39de78a1d54791904d844,
0x1a3330cc001dd7915437800118cc685af5a94b2bdcd282324c80f7accc000e2689cd7454b04d6a,
0x388ec661d07494d025b73f2327bdf4545326e405829725fd3e40882430006019681d6a52d51828f7,
0x1b23b160330006f52d11046630cc6c1289ca769dd903dd0c669d252cfc5a9af535ce7b80d11000,
0x9f10043000280fc3ba326114f4ca3f9f1eb0a00f7463e134544010f0014b2bdcd282324c80f7ad0c,
0x431a75756070444002719cd0f002724812868ccc685af6cd0c5a92c43d4d54dce75c130484d61632,
0x18212e497ac12089d14680053553739d70484d615eb4004b44c005748c4300076dde378449d10f,
0x2d947224003c0ed224890011c9ae6c448a15b52e584f93b48948c003d8e5448d5448005615b3d91c,
0xbc36786319262379cbe550286712f91d245ac77769f848d5e5c26b4ba6c58489540a16e0f363d8e,
0x3c04823629021ce135001523e79c7767124224003e0f5260f00001213c14739d13e23e020221208d,
0x4b1a2021556318785e1f3fd8a6f8b40e8eb2f86e224005a92c64113280fc3b9b76114953c3f46889,
0x8ae49069310012a4b1566316a9554b555cd0527a6e5be87da20ea1748c002254b2bd51735d02812a,
0x7e05f74422042498ac192ac006e5eb045b70fc3d4c5d117d003d4542363e79c77671244c40003c21,
0x2b9b77ac1113c0094cfc3b98475d4953d3113c143e23e1208d0d9e188d544bcab79d9c0e1241dd00,
0x48d9011d512ad4d54d56739d74bd84615e945100442481cda253c20490f16719d8bc56060f87a84f,
0x470f69ad649b13a4b8cd4c400561614a53a4b8cd48c00579709ad2e9b1643cc694fd57639b82ac00,
0x75d4f092490980054d56755d74bc26911234c55e9ae6c3353a4fd641a4f30980055d8e335b833400,
0x7704f6084b7ac1451d2a4b1566325513c0011d51099ce7454d088ee9254f51c000d1e1098fc3b984,
0x8804d0f618540002254d559ce7701251c00795e0280124c9d152554784328aa251b94b8e48900089,
0x2941a79e470dd58001477ac1112db7541e5780f0524488a4087414b01cfc8e4bc5400053556739dc,
0x5acf01208d56014049320d9d179e368f82267185925f806448001b98a408739d013407402188d854,
0x69da3331b5601a16bdb3a244f775504b1511215644ddc12000795e06b8a06dd495514f7843f8791a,
0x8dd245b113001a1035f43c00068d9f6c1284c13e6616336cef36c00771e55584f002749c9204a10c,
0x2c0c736def0f43f75553072779da724a05f860f06cd13608d321e444c1635a4fb44c00400f52fd63,
0x469b93c812745a2468004c13e5dd50000875c96c3e11a0014d2bd56a69ce741df880f1048136e5b7,
0x8cd553f0b350660365654024260973000fb3c8a2689cd7454b17cfc3d4b36092c9254f560005416c,
0x51730019ca19ea6f8a57564b560565cdd15d16590821065eb4c83289158000ff980b35d0000d45f,
0x398eb595794b15153d73744fc9087336582400d9000bc1b8fc8cd555e4005454f3f242364217b5eb,
0x6e59d661cd4c832890d9001a37bc3f469b2601a16ce89561304f8d93ecf2688a6746330d4d9000d6,
0x4f279398006747b4f8e6001dd13d13781ae281b75255477de1879685acd96c1285416c67cfb3c972,
0x1ba2a2d000785795a0fa56000054a09551a00149552253dc009ca769de78545903de08388e687d55,
0x85d634919c7a8195cc1008a2a9106e5a0fa398006e5eb0680f9122a5a06e3ad73000b40e9b93ac10,
0x760fc3fd4b735d2629be508e64a1a2388f2601a111daf6cd2a61e895556587cf7469b77bc3f560b4,
0x755d72e5853c54f921827a44800156a69dc77e203c413035b72c03d754db7b81f3c2074a19636c00,
0x1e582a0a4339800684e21e4f004cdb0026699c486f52d36446630e6534af739d05a9af6c4db4a953,
0x55a9a755d77718536db33982760173128b93c4e60014149cd0504007be0904dce02573001b2388e9,
0x1b2388ec29972490a60004c64047761b2388ec689d1048136e5b73c1af5c987541022098300153,
0x388f2600d6a250e544780001204c356e5b78cd553f0b329989a199c1e135494d01e0006fa4b29589,
0x18644130001cd63418a600183781ae551df785795a0eb1e1a1389a2744133c078001af6cc78745a2,
0x5427551e18f83611000771e51319011dd83f0ff6c8e23b15560565689d10d633550a6491726e434,
0x3fc47000441227143d204a2749d9bd9de7868e87504e6130787bd7304c11745a2389a111db37ade0,
0xa06dc4c6f4d9298009d0cca667269db5265a1a1947671eb1c84c0012d482719d272120006318a,
0x9ca746f4d9298001e1b04a271a64d96f478000a69c50f9d2766f6771e1ef04c15745b3689a138878,
0x938d69ae6c9b66e59d75591111e00057908358009ad3d9b26d5e26e46d6734000150b17a0b100271,
0x9ae6c9b66e59d75591114200011ddd795e06b95476de15a0782992868da76f6742310f99d828f565,
0xe9b961014835e8028060e62834000525547861e295da5a1755acd034000781ae551db78568594d6,
0x76dde8c9544c9b93b9555454b87e080e8d0000d656a6b9b26d9b8d03b8f4995555454b5961f821d8,
0xee5454b73611821805fc293910387c496103a8ca2a8355a0adb102806994378a02900108640d0,
0x53d499264035a6b9b0cd4fd3a59049584a5879da5ac29000f63cd672da6394c596e41273a2102049,
0x53cee949510a21261584990490005268c636dda7581c1721823163d599245be3c2c4d04bddd33c29,
0x544fc3b98475d4f14a40a65b5266861c99c12400608217450017c52001a75829976dc13ed6360a40,
0xa400685b305414a25b77ad513b95476e996d499a187267052001dd64049685b305414152896ddeb,
0x36528504290027443e6699e724a029331801245269d60a65db704de551823b8f48f5515961276184,
0x906482e54f3c44a391ee1e40d11800774a64a1a33984900046298d94a141118001e12c0a5bd118a6,
0x4b277559dc9d90f9c9132bd285a9af68cdb1180054dd575d851184964184629143a1822c97f6bdb1,
0x5684a0012a4b156a69dc04db7125a7581c160a3d938681240068ccc685af5a9e413049001bd1192a,
0x6756c8d04c001a771160609c88f641920a5598126e54f4903c3c6205592f774cf2b5849902894a65,
0x685b3054146ddb97ac52582997784d3f44c0f43c7ec29001b5266861c99c148005829976cfb58d24,
0x6da991180068ccc621a16bc44000446edc21202911a7443e72534af7392812553755d76144a68ccc,
0x201923ed10674928d1001ea888fc56128004315d76cde401841f8bd13049001bb70a866dc13055de,
0x99dc1a0008d6340f44d001007a47e2e2488d0fb1584c001db778de048136e5b761232a183d6f8e3,
0x62e866dd00451e904c117707e628268adfe2502600214a20720004c60a4853c563c4fb2b4806e412,
0x621b1400ba1180033188671b1118496d84a1c8267755613e2004db70f42600184641106744d1a1be,
0x1bb7098b0548c6d8490014d2bd53739d575c2667db704ddc559dd119bba2a4162de909800a1496,
0x3fd6e5454b7352fa26085557f87cb41a0002811a94d8c1280067db7281de79449a60469565363046,
0x6dc3fa19be7a86876a605b9814bd651c8ee53d54908780015152d55a261f6019d84c720018c760fc,
0x3ed00a54a06dd6c476320fe866f980161326e5ea8d1fe0e80f7360e52c1a064ee9254f1e4006d84a,
0x1e000754796d878775e5781ae1c8a06dd5452686879895ac7a3ecf22519d8d8720010c5815d76dde,
0x42cf3284b10015e470a6001294e8cd25800476151e078002328fd326e47a200fb23000a401403a9c,
0x231231e18081e8929a6b25a6c3353f2c414049ce79c051e0006e4803ec8d1e9e79180e8a40888069,
0x4fc6942cf3590a191a450a0300007888c4d89c30674088f8f28a00e8fc6547580a241a066490c000,
0x609001e0006dc3fa183d6f9ea295544bddd6318475c796d830771dea51232991d9ac966026ca24cd,
0x9030000390a21e0e4003ecf2674948ac8c0011e201e73ec8d1e4000fe866f9e72948d0a0fb918b8,
0xc0a0a6011779e5a5292611d74763e602891e1ba1e5be62d001f88c235e70e6470685a8adfe041d1,
0x8205a43160778fb281b75b232a19be134106e43a0c0006da896011d84c676761f168003f0ee53d49,
0x1606547449000a004dce5343000026118cc6219c6bdb10c1bba19b72804977826000720c15152dcd,
0x4758081c721e296a357b12400579704b878001615d56741c720014d2bd56440f1880922b5d54024b,
0x4c9b97a8803ec493b8f47614b555cd7416587c0f0203aa4a08068199102e5a245928200b22992c65,
0xea4a4761082058068198c2440d5687cc725b52e2300076dde3795463191930306de320fe866edbe,
0x92c8c3f0ee2cc8c0014b555d087cf70219d780f43c8fd6308d1e9d879d655600e051b90a0658a69c,
0x6f9ea2988c29554780ee3d18c6454b555d845a1f5948f79c146e43a8201a066440b82c9288c001d5,
0x38146e61f3de9c2003a562103ee0806819911680b07292c784b87a5b623a588c000306dc3fa19bb,
0x2e5d5a19be2007992cfb03a9c196194745812400231dc7958c11dbb6f9d83f0ff954a68f16552d55,
0x671b1124260019f119b753556739dc04c4600049a65b62314d2bd56a69ce771df3c62004c126ddb9,
0x1100077e2058caa0f65d92c28110009d10f99a679c8267128c6ed8b09800111260992a4b04633188,
0x771de558a64bddd4aa6b258cf9b13c335765184600030049b76e616111564bd2a33d537553c29563,
0x76ca69ac969b176335461e4003ee166e46c884127380812400535ce118126e4803b188111b111000,
0x3b9e03d15564e332312c1b86b3e86e0026c6126d7626e5a17659d7546c8c0012f7752a33d3c12563,
0x9514e2480023575585464e1045e18f531b823c004b93b5e08d0016658ddb7861e2982e5a5499ae45,
0x5d5d87698c2c80052554878b10018c644fc760ff52d55741653dd5823d5e56d1c394f693195585bf,
0x24951a2612839e86103a03dd8886325a0a61c88d2c8004b0922480076de1878a52988d59e965f146,
0x2c8fb3ca166e4b54c812739d18380815e21890321e4005b06e2c4ee780f452d55735d064e1f020b2
]

private def ch_3_1 : List Nat := [
0x1b22415e0852cfc3b8b24bd2a4f0cf1e400550a5625742cd2c7694f596422c800621806c60747879,
0x5198c5d5d8330004bd2a258cf9b13c33576518b4000306dc79390ec2d4806e532049ce7440888432,
0x52d553dcd658cfb29ca3910a7001e1561b11b1883b0d6001765d546340009b1909b6629b86a5da53,
0x98a6f331757618c610b294cee2e1513b212600d6001465e13d9c0cc001663312c93d8c644fc76116,
0x779e529a6b2d0a7234d64b18c644fc7614b555d05d4f723de151a2559d7c01a96840440026c6426d,
0x5561f29c57820d60011e20db7044157a0b40003a1f1ba390836c58829c003f0ee2c879000441e5dc,
0x6e4a50b14f201639110916446000d61e54d11956739df880126e43c7564b1602892a5d598d60014b,
0x4a8cf4f166118d952d518207c19e1f110003f0ee6114f9164690828364005344654dce7564890c12,
0x5266b258f49b17664ccd518de000fb3c8b536c00228a73f61f19cd600182110b46c588390d64bddd,
0x3ecdb201696e621398fc3658c6066096e591a8dd98808049ce3740052d51820e60016c58ddb878a6,
0x2d1b13a14b399d0748d6374003b8d95a94f6064d98259298a51aa6b259239b176335054fc693a000,
0x1b0376c4fb2d0d60014b39955741d2358f787cdb3d1e01f16c604e41b9b16206e0012f7752a378dd,
0x605099105937400771df8824a049b90a03c92cd6000dd358ee3d1e01b9934e46e001542c5e16256c,
0x1b94d2bdce359564bddd4a953755d72942c1a98458e569414f049b93c4802b4dd97a5c0a04400193,
0x11846001003e0b81b8006ecd61a8fd401982ed8233c46118006a5c47198b5bdbb6fa3c1112b2ed66,
0x6682c3ec806e5ba884100222b0e03d6c4de0014b660d92ed823a00053553739d0754a558c6e62d66,
0x36c4939a533f18c1240062d6f599bb8f0de670e4674e8735d074a1f19ce63f0d963182604bb98259,
0x981da5b84900046378e96219c6c63c1256c58de1879493b8f452ce62b21f0a846000f81b8806e99f,
0x86d9d19e1f280005b8ac7621f6106786ca00018ba19b7400a07706a12800128496de861240012868,
0x2861f82067124004c5642d8f341000194288f814055b96dc8067cfb3780052d5139a89600a03fd84,
0x492944a6eca03f0ee6318453cde91a3f604a648e6b25a6c3353f412591a8693f5003cd0b674e8,
0x2b9b76e813771de2002c48cdd4c4ab12800451829214f158f12b65e0a251050156e5b72019f3ec4a,
0x755d72958438d7f64a0744196674bb1344a62e866dd0004ddc1a846001bb129819214f158f11b8ad,
0x559ce755dc880126e43c124004bddd1192b4f0cf11800119b46219c6bdb18f1a16d849534af54dce,
0x2366c5d66d3326f28000129542c4a55add87698c128003b8f452d5587d9d2b0e48f19c1280053553,
0x5d6424f5075b696396072789e0018c611da915652ac004ad9060289849b66116f761ff0463229a6b,
0x6e5ba604e436c106219c6bdb18f2866eda192c7a2806576de1878a60ba6b9b26d9b9672add859568,
0x6cc328919d390f26856c6d834000fb3b07a6219c6c64ba18ac0014b55551399cd3de1f3d19d29c3a,
0x281636da896021b868270d000278fc3b98c611542c5df786530b8306de3e67cac201b94c834051d1,
0x1ea8692c340004a0d0a5550ee52d55544e67361f674a70e9b96e8e43c8106219c6bdb18f2866eda1,
0x622243919d11800118490d1e5780306dd542c5e167ca52b0806e532049d10ca24674e43c988671b1,
0x224008ca2a2983523e306d80e031e712800795e00c1b7550b17859f294ac201b94c812225d16c432,
0x1964a1281003db92003a7fa085bd82069b691649910201ae231c878a36965ec4a00011469ff6d96f,
0x225b767cf21288f27a088445a06c9258c460001991022069b9278000b82c9288f001d592c580a07a,
0x1198c644476ecfc459d83fd3952d55735d05967787cf79d99d9c8e46219c601af6c63c81da147958,
0x4016f609b69245a88c2076658594340004a59296579704f557370d17e45a00078a595b5b52e12800,
0x3c6200c0126ddb92c19f2003c754fb3b0ac07188671af6c63ca19bb6841f2f0d692e0738c654ac58,
0x9ba6f551e159c465b6704f557639b81180039595a11bf55c46000344a92c1194d2bd56a69ce771df,
0x7093402db65c8fb5b0b18b0ee3d14b241cd610867616516800044a6225ff9ad8475e899b1519b4ee,
0x94cba1a82d4ae226020716811119ff7a91aa2415611d75463e3b9495514f784390da477f8a30d800,
0x40188671af6c6866ddba68430771de0d9dd4a8391a9d554c4794c340012b4f1900e40013d5611d2c,
0x7b66c054cd7c9a16a5765199194d3f1a8a51a56158d050d80062c47402531a836000440d1be62ce9,
0x8fe4d0a190609169158411800299239ac969b176335054fc69110000c1dc778366edbe2991e9ac96,
0x5985a1a846631914585a002599299360428366463994f36d062e85a0006a1104653cf44199311800,
0x544ee5254f8a63f0385a0021b8682722c00661d2840893983a19e1f224003f0e122c89001a971163,
0x1680062c3b7e08b001be2945a685267ca72658146e67681e785fc893f46a2e9dc880f2021631948b,
0x228003b8d95d18124000685267c996051b981d7f07dce224083f4f2229d28c54b524ee224000f45a,
0x2418c94c896a5c45986f0014b544e6735d0748db1bc8a3f46787e2a0e9b90406f0008a2ed8029211,
0x25a6c59ccd2254b3982a8ce1f8947b0193f8406d3a8f921006000fc3b98c525da8796b224001bcfc,
0x980305f63229a6b25a6c5d8cd5182a001886bdb10d9b70fd217b48b6f85a7564b1bc6576de129a6b,
0x5d961335054fc690180052ce6735d019e1f1ec3a6e4100a8a523d6388408771de1a8440a80094dda,
0x3f0ee3658c6114f60582982592eca51a9631184477998741d28fc30668287d23e016103fa6b25a6c,
0x9226153c2a0023f9494f0d800660bb4998268e443ecf06cca2a242a000066d0e43a58b599bb6f82a,
0x1114f9224d6082a0019868526118006a66111036001b43916623cd61a844778300a8360a25c60593,
0x440460d8001b82a6447d2b510880f11a94f921822ee566602a0002a621926bd10119a9598d61a836,
0xa98b71046018006edbe0a82a000e9401886bcbd11846001df295be1a98b40044001a96d188649af,
0xd80052cee54c4975dbe6118b710460a8004bddd4aa790194d2bd53739d0755d7610e35fc3611163,
0x7c814168003a5007106e621af6c46a771636869d6d9ed050460018b3a500621b11a9dca74306dc8b,
0x5a7706a3f506689636d9b4051886c5ed4785a000088842e23d66595b4761886bdb1611a1a763e,
0x9148c16800111540a9cd7414d3b8f43995587c366f83a6e44664c5a6a5635990623c6a7722102046,
0xa8795d1810a8005989052ce6555cd740f787cf40e9b9605930413e1ee530c0088ca21299690ba6b,
0x3879a714b8405a0018b6edbe92c5a6a5b4621af6c5a1479266d9ed658140546f195db03a9c8414b,
0x711886bdb1685266585a6f84794c306dc3f22c2a0011e7b5f27e014055b70ec6892c6f9806576d81,
0x55b96dc7f208fa0a800534af55a9a772203c4306dcb0168003a5c4621a16bc4600046755530a8e9,
0x9c9261198b6f85a3f1d83fd4b555cd5b8f787c7b8205e391886bdb168558479a9719633c8c57a014,
0x111d55ad506a5b4621af6c5a10fd267c9ed6581403a078a41f73808038000a92c631914f9399de76,
0x685af6200e0026699c344c0060a84f0c1b70385a4f8d24b04954dbe7543601800781ae525542c5db,
0x671b10828981e9d544f12e52731dce015e7050156e5b70f08067e303ec560a8001198290d666a5b4,
0xac2a0006e2e06558db6a2414055b7545fea18f12e527978c40c00062d826fa43921666d1b662180,
0x6a5c45998290c0e0002a3a50062180671b11fa07a76207a80579c306f83b6ddba02413055d188886,
0x80568c036000126e61615a340ea0e544f12e4c749c340000f0c62a0c000054117a02a0000e4982a,
0x9742e0f000621806c69d2d02a6dc3d880080d1d10d82f0ce5d7a0b8080fb8c0560d8000c0be7a216,
0x7d125314cf4dc0d000571f20f1100009c5c079b37a1f4035d10cc300fc002d03d3b220200b802221,
0x554f1034146e5720c6522988d591613ccf62d93f36909a2c0d000b72b5e30c4006cde80c5d1034c7,
0x6018001a97196f8f0363900d04c2a73a9d0f9ba0241e8240d001b70f1b10e03f112348b45606037,
0x6869d0156f79db605418001b43916f6763c0629d1342a7a0167d4270160b060006c6090e0278d1e8,
0x81da1015b679e89080146e551200f13ec31159278c0c70c40004c1173809061886019c6bdb181e3c,
0x739d1890080ca2103400a743d880080c56f21db98f221049d1670323922d67436001b462180671af,
0x86430cc3006000884be23c330600062d826edbe90e48034186dd9f0d9b1620e43b19d201b94c812,
0x16c134189201906e110600002415a05ff928116ec3379a220c0006dd210d1d18c0207fc180ea0e,
0x6ddba04c09055d1888860ac0d0006e2e0306dc180c5b692289051e9545fe78cf1085d12dcc749c18,
0x380055a9a54ddc77dd575c0e4900d3a5007104662180671b11f8ba81e9d881ea0200579c186f83b,
0x610768f80e001b67fd72044fb5b22c550f41c5818f41800013a75ce74405025e7888150ac2d77c86,
0x3800a2415545e78f8fc3b81d1914f91d272cc1d0025313c47060002e80e7704f0b5904dc1805655,
0x6f98b3a50071046621806c52681d9ca19b76e80e06013739d1014098882b0bc1d7fc118f42308611,
0xb25d1d859430001a96d1b668423000e9710467fd886019c6c4116ee868882b8f4230861107400,
0x1b30758b609bb92c790455108d6f7a03e479ba6c621825880b81e84a450c1e03d1905fcab40c31,
0x1b4390e95bd9d62d828f24b1e551a24178d0160ddb1a063e0d1e05503090836001905fd8440c34,
0x8391e08c637a16636c659094f780f4641844f9d85b83100031055c60d9886019c6c6074780579c05,
0xd8ec18c75826118ce815524578034014001b1e19115458ca3781066403600188601af6c68984a11,
0xe440d7f61e11838a42d4ec0f00004dce74408024054c1261198b609bb92c7904555544316d166,
0x7fc18001d50165313c186ed91630113f1d83fe5545951055b308c3c621b1479e85b93e5bc467fc05,
0xa257f0d1038f98c1d9270f400621806bdb183a898491e08d8476116594ba8f4db045637a1245bc46,
0x424dd6e460124005bc3d0f91e6e41030a243e8441884900015a257f0d1038f98c1d9270fc007a02a,
0x1261284584458b83b0634996f171ba0f43e014005fc3475d0307dd163127125304f9635988f0da44,
0x5bc5c7a0ec2e1d50943c745273001800005295543b9e03d15554590604186d0e43a58b6ec110fdb3,
0xd82e1d9b34064407dd1308596e4360028984a116101e760ff4596506130498633b0b80d9d506000,
0x6cc1f744c07a03e6e41030a2a3e874040001d8c88f9022d1b1170448d0160de460dc004c13e59a45,
0x3a58b609bb1e555544107815453ca5626420c010001900617f0d1d740cb2630f449c365be3c05c37,
0x5514f295d505d00710586723ca19895d1655ba4206e11544198ec170018b609890c24205c006d0e4,
0x5460ea2612845ff30071735d1095d590c4c0b02d0ea218a80707c003fcf463154980a506000781ae,
0x75425744c049d251ec170008f8842c8a82f0b64a0b40003c077342c001c41199c4de86061811e555,
0x49c7b0140020c176401f62d82060795555183a8984a1136c236116c5bdd845a3c7a1652aa340e82d,
0x5d304988b119a1609a91e5665555183a1118cdb58ddf62633908357443153c0f780f4891903013e,
0x18000040200da4695aa9fc430a58d098069c50f2ee769de78a1c0d038056dc10621806bdb147921,
0x9b66b0380059d755193d41d6d354e503800194721e04a489335b4f6394d503400a398c6995c57dc0,
0x589db2981059d755193d3396d9b2969ae68038009b84a4a6689b66b04000035db2980e9b84a4a668,
0x1e85691810001d592cac1623406a499102e5a2450822303a66129675d69656d6d4f4100010f9d00e,
0x6ec066f18c6a0ff459cc71565685964999c8f16f5b9b6a2415051b76e59f200fb0407e23e4406a34,
0x7a15a46098008d04d7545807c003e818051fe814c406800819ff310180003a06a0e05c0062d82,
0x44c074601049de4300e000803e02607c179108f5a24b0696276e1e2980e9984a59d75a593d5b40e,
0x19bb70847511a6701815963d038006f047631bb6a0fc3fdc5605655b80e6e5ba0519f08e067fc18,
0x3259c139dea19b704dce744150241d01800781ae6ad59589db0400064010401c4119964999c8f00e,
0x3101a000237fc18045b73e99f589db8069906800019bb7098b11d44710466991f99a6765a694995e,
0x9d030000803e0290b55e56d120bc004b93d5d42d001705b5120a40006815051b76e59f201197fa05,
0x2982d5c16da5a6643e749d806001620340d0001a1ac2f6e5ba8841467dff81818044c0736012210f,
0x595a1659266723c5b8306096f6d815051b76e59f200fb0981f05e499108f0b96892e4508223035db,
0x3825f034005c16d3d8e53551b460d73819e97c0d0001003a77019bc11d91631bb6a0fc3fd16731c5,
0x34b71add5910170723403400466052e4c773a4b0342d5795b471db3d8e5195613553346d1821595,
0x6eda1659266723c5b9f70341a0bc306e46b78414588183c40d001825bdb6054146ddb967c803ec26,
0x62d8a605c41191f99a6765a694995e3259c139db77a866dd622440d001ab6f191631c3731c55958a,
0x7c9b70540e0023ca19b75b815274517c40e0000269405011a66a18c010000355f6b5c0571656ee3d,
0x6d9f5cc1c001307b177514516dc9f0ec1b66a0905c0026899040006358862db1710464780e6708b,
0x2609b054fd8c89405c00041bd4b4934a1b005d9c8f16e07c3b07017001b76e815274510f9f107c00,
0x571656edc28f58a605c747e6699e69578c9139db779623e80e05d8264d2d481cb268ca6c11b685b3,
0x9b9299b4260019c5be3c08000685a36bdb361c15051b97ac3e12e017bc824f9f76701c0015f6b5c0,
0x61d6a081304f8265791c76dde589630c4eb4286b5c59a74a21220340008216e0b5cd420c4003426b,
0xd8346ddba055b30f9a10a9b05b96f5753e0d0006f5a7574360001c4a1b09c6679c9965767681e77,
0x6e5f67bc141ac117fe216140a8300a001b76e8156cc3e6842a4a1b05b99654207671877dc3700193,
0x354bf666298e94861a03044006719f8f16e029a16bdb361c146e5f70f80a0012865a0761df70f91e,
0xb1cd7465a100114007317dd592a430e2810662d664df3c90d35419001851ddd79285f094353d60b,
0x67825000250b55e56c193d8e56556196819001705b4f63956166e5a094005795b470f6396325840f,
0x5ec8167938501e263c3a0015e5c02d0b000a595b5ec2d4e0a1094f93b59e549c90940052084724ea,
0x17cf52fe290b0250e95b3d8e55865a044110002d0e9615203c66d9e3a83a0025a7257b0f0003d8f9,
0x5414a25b97bdeb0f8111fc823ac110013e7dd90351257f2661ade1065f86147775e45085cd74488,
0x541779da079dd875a8265791c76dde589630c4f8428eb5a59a749712222102800685a36bdb361d6a,
0x7ac3e0456e7dd9c49202351777f1b51ade10640a0023c7e19c044000dc0a4c0114a1b09c6679c996,
0x588183c4180004860034029bd711c126c0a0000a9d10f99a724a1a168daf6cd875a81505289151b9,
0x89a31a0548929fd0d5d103c0f0015b5b42d03400602070180d018000456e808300682f6e46b78414,
0x195db5d4e02982d4a59e6fe5f5480d0012b476719d27206400785619699e6802d4891c665d28c807,
0x81c7f4e4553ac0600202670208f02303415051b76e4830b0803d8e53ecd54600f23d687564b4651b,
0x71565629bb6f80a63588645af6c5cc6851e060060640d5ba3c0a9b767082499f29c672658146e674,
0x8096f0a8b46de0121db9051f17a0c4028005b82a6dc828048368d266619a7480a000176adbc631c3,
0x5c006c1b268c0f001934f99f805b221db9051f17a0c40340063591731b4390e9a150361db14780a,
0x17412002719c9987367687e770c86660608910220600030dd1048c6778f50316c8bc120015d580e7,
0xa80d6dc0d001fa39d875a9726e5ba051b367ce2674184a06130c1274600319905f8f55e96c95e2f,
0x615d74c169785633d4a3911819de7643e724a1a317dd1389a2048006f5a705c180000f05d500496f,
0x615d79142e7864488428091ce7440877a4b918220303884a3005808001b76e82a0f819000e939c12,
0x99e726627639277614269155e4702e2a6328980701c007be012080c0003e479b96c4146cd8740e00,
0x28480600f05c1264d8201d6f8f0190219f0342a03007001504c16e8f0190202a031a3509d24a271,
0x4b40f608e724d2825d42035ba07d725b9ec0340067dec0ec1b8240d001ab6f18c70dc55958a6edbe,
0x5955c6edc28f58a605c747e6699e69578c9139db779623e8120349a69c0f018006358b3a412001bd,
0x57dad7015c6ed8a0488e99a679a55e3249a69c0f01c000040200da4695aa9fc050100601d5f6b5c0,
0xa30367049b034006701c685b3050546e5f80f80d000076adbc631c37158a6edbe05c0a69c0f01c00,
0x44006adbc9d12f4a90f6327270dc56296e6edbe8f0190358d621afa319c6852603400121286400d,
0x148ca46c98250fd01c006340e6228a62db1a4dde601c41191e81c116583b6dd2605413739d10241d,
0x355f6b5c0571bb7098a71c1123a6699e69578c91389a041de69db064da168db305414151b78c9eb,
0xcb3c80b7499802c0060a3d035b0598204c00d001a32540d0000100803691a56aa7f0140401807,
0x648160014267dd24c19858cef02d850401000173825420440009c1e7c810001d78300b508a482c0b,
0x580079811040cb360137384110809749983c9634c19c8f16e0589d145157c4450785304000810eb,
0x6e81504dce0f841025d2059307c963614f502c0b0019c5ca3c3e16e0a41f50d175849c140ed7c14a,
0x4dce7440921a220ac0b001bd4b5800340b1c1a302c004a1b09c66699d969a55e3244e76dde041b7,
0x6e6071fc553ac0d0015f6b5c0571bb7098a71c0b6340e6218b119b1a4ddb779c4479e64d1b76e9f2,
0x6f5ca6440b0019c0352d642789d90f9c926685a36cc0c0540d0018d621af6c5a147882499f265814,
0x72991034000040200da4695aa9fc050100601c0b6adbc4bd2a6303970dc59e58a5b9bb6fa3c0640d,
0x6f18c70dc50280a0015f571c0038000040200da56a8050100702dbd049bb0355f571c0034006adbc,
0x68c0c388ec0a9a2745697843e021b958d66318f5018000040200da4695aa0140402c126edbe039ab,
0x6a8050100601c0b0340a4b40f6adbc4bd2a63039641c3716796296e605bb6fa788f0199d90f9c928,
0x57c0e6edc26b5c0629a3304e2689cd6600847d366400c0026699e69578c9138080000100803691a5,
0xe225d98741d2608098f5ef8c91e4c9b934c100000100803691a56aa7f0140401c0b0340a4b406,
0x57c0e6edad7018a71c0c4a271021db778106699f7493066163390ef615d7290110edec609668f410,
0x6e81504dce0f809889828f5660cd307a16f048000040200da4695aa9fc050100702c0d0292d03c06,
0x100803691a56aa7f0140401c0b0340a4b40f0195f039bb709ad7018a71c0c4a271021de041b7,
0x31289c40876dde041b76e8137380974a22660e43898575c1239d724c1632a4ef290a80464a0ac01,
0x40200da46aa7f0140401c0b0340a4b40f0195f039bb
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 822 66 0x8000000000006d000000000005fe00000000005bfc000000820800000000000000020020000c00908c8000080090080000000000000040008088000001898c602b90000486400200000000000000000000000000000000000000000001000008000000100000100000000001000000001000000000000000000000069406e0820081a0883f0000000000000000000000080000000200000000000004400004000000000000000000000004424044001a00440004e0590010000010004010000000010000402280102000002820101000022800000038000020022002010c00400040000000004000447164c0000000088092400000000002000243260400010483030032f310000000000000001023000000000800080922840200ca03340008000000000222aa2aaa810410416ceeecc0416484594eeeeeeeee00000000024446666660200020480080096496490410550ececcfdc001001002c920b00928920b2c0008208000767777776766000000000000000000000000000000800000000000000000000000000004000000000000000100000000000000100000000800100800004125004524164164048ccc88244ce0c04408044444480808808800000880822226c4cccc4cc40a00402a20ecc0cc4cc08c0800eca4c804cc808800cc80884ceccc884640e0201fbbf9fe7fdbffffeb17
      ((0, Nat.shiftLeft 1 130) :: (0, Nat.shiftLeft 1 129) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0xd61028400382cd384dfb75724d49b11e196350a441907fca14c09d92c956e11b25400761f1652dd,
0x641fa0d429886bba8c37795ad082b5b7c007b6540cade00007266168658d4404a7d16d5fe5b9f19d,
0xa4317e9668a59034cfbb800040df16e1726116d5fd779124b4ca5b9089d6f04a6751345a7c8417d,
0xc5fa8a59071d16599b5b80006f04a9f03585a1a0465fb810aae9adb840063595a94890a2bbac1b5,
0x4421e6f0a10018d8561965412a867c0d6e1002e14051063615866a5044122242897e7c0d6e0ac029,
0x2840070e52285495fdd87c5978759b28400b7ca1b79a3181d85c9845b57f5d5778425babe42b82e1,
0x37d724d51f11e19634a1002df63510129f45c98447ee000219a2008b7c00254a17b14f5b57c5fe58,
0x269f4411724311f3badf000e0b74a35cae06351047c9ab84008666a022e000170286e0382cdb74e1,
0x9f1c35d57794a5b908290aa1d676a3841ad0d6b7ac028b88005fd7c962e100112b86df6350d4404a,
0x6742884035ac0290c5fa8a5903edfe8edc7b880043510641fa6f04a26a1b7d1b35c96d80ee153d49,
0x286dfb88951189a8651063495002e263615866e00200f7d1725b57c53d499f1c35d57794a5ba9642,
0x124484d9270020c63d94865f14c9365b4482966912a6a289274d17282044284006ee048220b72dbe,
0x8983108ea328400382cd384df285cd6f9279a4435b619761ee651c67a536048a8814a54d44610c00,
0x6b42b59ab6ac0d30b6129a01b4d40084e466aeb606e6807cd3a956631927000552ad668c4d267a43,
0x90cd30b6129a05eb7c0045526259b97f9907e9ff6cc1479603100a14049449cae2daa5a9a4331828,
0xa8e280c5a08f5270009649edf2baa549c003e9c08a1a08f42390e450b6122b6e20009649cc62d966,
0x2d0b684d27000fab7c2b0b4cc84aa38f4ad2d021932e2001e390cc4848b4b7c0080c4049cfab89c0,
0x49c00b8e430b4d284966179c779668356e4000b42da13b8c00641fa7fdb3051e549dc759ae234a43,
0x34e3f0002f0aeb0b94007e9fd640404b628682e400127459fe4b5b5682e43e9c08a0407f6388fccc,
0x7f6e40419010226459b58c8d59a03e05a1249c00702e4b95e390edf6c4b484a1359a3f0f82779668,
0x90cb4b8e123e8c48fd663edb38fc007e81064232459b5b98004049449e3f3e8fdb8da090e45b95fa,
0x848b4ba166348fa6e0ad91527001b36d516ba00078e432d2e384a133e8c409d66901b5b9c00b95e3,
0xc92743510411907e9ff155b9050ab782e880c408c5a7900a128400655a87e53549c55b9a3fb9c2d,
0x2840049dce69e038c44049c009016624cd28c64367a260cc23a8d270021586597048468254903e7b,
0x979a37dca1814350461628400285705ad6e410a1000a16350d441907e9ff154142ad276cde07e5ce,
0x284004d54f5f21a2ec358168a01d35001c67a65e6760a5ca050d41285935001d87b99d719e97be55,
0x501a0782389ae60017201e8a8fc007b14f5b57c96535001cd6fa0b2856d9a4064d655965c65f14f,
0x4a16a283401a54ba4005b669964065f28b525758fe05970128668a6357a84a13436ae0fd907fe43,
0x6350d641fa0f64306825a9d35002058249996ade66e91ba800ba6058240fa280796ade66e91ba400,
0x9500f66e7bba8000d41285ae9001f4a2d6d01a69b980095535675c0b99f17d1a37b627ba6ea04a19,
0xb9ae981609baa3f7b1f168ded03e8a01ede9527b66d350016d9a4068fe3f001727b1f168c997b6de,
0xa88c6ba166bb000724d6794d6002a2599b3bac00411266a1260004a4418d86412022051280082d35,
0x2761bba2ed31966611a780c400f2288c64203418a9818002b7af5ad0f2af90819bb400635a8a96e4,
0x31abcaf43ea080080c400f82a8c6bc9219e0e22892000675c09465b65d495d6ec43510641fa7fdbc,
0x26a194418dbb0004984413a4b0614fa097c8561d946586350d441907e9ff6f09d0361bba248612eb,
0x4984413a4bbb98d435907fc0997cd6a09a353d7c66e1da08008561965c0753e5f68cd6062ee00046,
0x5d584696b48ce488c42aa5e4216e48002bcaf42cbbc0068d4f5f19b876ee002058257203ded456ec,
0x611a5ad2336b42c84aaf0942006e4ca5c19bc0008120892eec2740949a5f138d6036ef3183a53166,
0x420f53b4003b559580591640073ced6163477dfc6d0ed002b4abdadbc80006c19a5ef10014c59975,
0x2f25d45937c45474a06384c4ad147a09d5e581919636bd2b000593b56f6e9df7f2016d0590011d,
0x3580d794dc02ef031abd0b21209420932f14ad98696a36b6b75d45937c454d11d73d852818e77059,
0x8a603725845991d0014f5f21586a1d9458d0d0356090d4426b455907e9ff6f21e6ce480184497d04,
0x1003e84a310801b27646ae9af47400af6b70fa126b41babd2b002a6a95ad30828aeab006e120cc3e,
0x7fdbcb95e3879b347504112048224bba84e454d6060180009a372533051d035e57252b3096661233,
0x7244e886a2370180004e3edb134d6613800642eba98dc6b6bbad49d5ea4b498441380043510641fa,
0xd25406000bb859675c095a5165d499f1750d61604418635a8656a54cae40a1bcb95e3ac0c20ce29,
0x7bc11859c60d1829514f3804948843000432860c3ddb84d44a7a5f4a2d6da08187b40f0460485806,
0x90c3906a2828400abeba6b4590003560a5553dc613800382cd3852237c4929a194ce6910849001ed,
0xfa120957a90d4c0f4cc34628400166e2454d400739b94791d0021e164590001b84a13ab83f78c1d,
0x94c127a51d879b34d5843ca0343c400fa120957a90d4c0f4d18a0fa059b891443001224796e80c40,
0x382cd384df115341e8001394f94c3e848255ea435307d3325a43c7a1240043510641fa10c4913a16,
0x7c113251c7795b58a4d5a600e7e8498e03d0fc4184a280941691443001e07f9907e9b31260338000,
0x43510488f2124005ca0510d8d86412045e97b66a71806112695ac7a13a7d94d9c381ce591cc14101,
0x10c00b2abeb2c9506106425cd6fa0b10dd87b9c67a5ef955a3ba60943df703c4963619a18a806000,
0x519a4651c67a50f7ddf92a1a0645fa7fc0f41ae8330142b1c390d3095cab0ca389c84066626a8c23,
0x9c97f10c007a66a1e9cd71943254004251228c7a002058240711a695ac43426dd72c43001cd81d43,
0x3e5738000254128160901c4344a0e65043001cd2a20750d06651c670def9e66d03d9c95d3e0c843,
0x8e22610134001fe641fa7fea3ba01408e03898403840042512a220e04a058240772d4370da37b6de,
0x41903ee3071c43001e07c1f975935000e16e5136d534041903ee3034cd5794d5001ffa8c142ac23,
0x1d0f9e6696800fa19c39b657670324fa721196b6647d5fe434d4e1355b9a65132edb5ac1340dde5,
0x8659510c087a495a21c67354310c0004808814080020b10ce07360750d46719e97be5504a05825a3,
0x5505000203af5760a24caec2084daf4d0004311f3b8e1001bc711cc504e0001cd719433540063615,
0x1846d8c53a001444e850361ad1b5048a6a3725984f99e38483869341022637abb0a087af100338ee,
0x8c1a899390013a551390013cb6d394f55a3aceb00213ad5af55000aec280debc3394c5e977ad64a,
0x848251aa4c430201a2294e800410e136c835ea1686a13140445ba6095e03b943c1024a09d39662a3,
0x4450e3c55a00198a8d3a609804327580c680fa120964c081e58a4134f40085a1a94eb004428af43e,
0x5697b65871515db589d2610004855a56800509603a179000f9450c31454559800294a92891459000,
0x8d00076de76f5db001eb8a9ac7b8005214b1c5cf0015a3b4f04cd20490f33cc00b3ed0b4579b485f,
0x288f310a82000a2515554ece8288009215a2a4a2414f930ca2000a01c53f22c8d45e48001fc8b9bd,
0xf83f78c1daf4398a01a9324a3268222ecc6108b000f35b2341c5cf5385f22cfc805ac6f5f322c00,
0x9306e4922e5ecf3000751c55a42cbf3cc000d5829826b4320d9d683111a96659ba8dadad81b84a13,
0x4320d6653a002a34e8fc00028ac0f3514e8588764317a84a130f83f78e033116e400b5ae1af3e1ab,
0x61000889bda81f361d840023452d8361d335a9741d8c4165002d56a002ccb3ed0b45793ced23cc00,
0x5a8005bdba771840015a3b5333c16a000f35a984568ed3c1244ccf53cc001c5cf5388d611b06d117,
0x366770876001454ece814553556141d8c47150046c70795c81d80037d6a2818e611143e45130d65,
0x5b98c3cd6a1d95a2956464ca94161495cf0709531d8002818e598761c6484fe238a08d031e50ea14,
0x6d0ff22c0050d4f72e048257f3ad774e4dc5109a4f48b85a1a94cfc4e97a84a130f83f78e03af439,
0x5de0d4e4dc269443f000846063c105420dd3cc005153b3a124554dd23d1780eb83c5864cc8d001b2,
0x42cf06d120844c068a65539eb5f8ff001932a4a5590f345e576d17f524602348d000359f17f3ac83,
0x3c0f1555204cc8f80d8b631043c4003fcf33fc00491083c124000dd509a2245e33cdb622cf300105,
0x9f2d2b4ed4b54ff001383ad2000060b44595d1fc716d453ad321a7c3fc005688d490ff514dd4150b,
0x7213d00011858350d27c9517f9800603e044e8001d86068cff166075d1cb3a2048262e554fcb96d6,
0x2cfb44ff7b4137953a825cb03d4370e575fc328767c5a8864f4ff0015d4fce55a8005ed967f1e4,
0x81d743a1dc79a11721ac7964c934273fc007b53a8160972c0f50d46a65c35ea1295c8eb7a6201d3d,
0x6d88b22c005fc509953930046834500005185117749b4845d2001454ecff2818e1313d1d86068c59,
0x181a370c5981dcb812093f216044509f2e578c8b4e4a0639d2819d2002cfb417477df37adc54e400,
0x5fc32874099f206b3ed05a97b65957219e47cdc86d9dc3fc0055d4239557000a06384c9420600076,
0x7b53a81609bb00f41257386de5ea1201c8e9893d002cc3fdd27b53d04d3a7960972c0f50dc395ede,
0x85a1a164111427cb95e37923477c8b7ac005d17b521e4001df7cdeb715df001ed4e9d200207519a3,
0x5bdb48d0500020d94cc07ac003febe7ad3a001431d9ed72e094e876001c34f5cb812097486068cfc,
0x68dedb300fb3e57b417f55e7c5a88614000749a381dcb810fc858f1045bd1427cb95eb26d0542e1c,
0x6f614234007b5d28241303dcb95d3dafade3fc095685364ca9940f10013a569241420972e074f6be,
0xa21f4b69205dc7670c503c5a381dcb812093f2167ac8d3fca06384745184140005688d491932a4a5,
0x6cc501e9947660772c54825ed234a685982501c33026214000834763709a5108d0010438476002d9,
0x3c400611143e571771e8720e10017a23a1214c0014c421215a120008195a64ca914e5014c003821e,
0x5fc0785a7398853431a089cff0b6120701693053001e390c398481c3fc007f2016d0fc0014e520e5,
0x8b86e189e25814e6996a00199a8c6806a264f4009825a0193a001c368ded74a058240f72e5751ade,
0x569246d16f4157194cbf5814e624bf002ccb3ed0189796d0005b17bb3137b4acfb45a6001df22d4b,
0x851d57215346dc51080056964295932a657416143c1c254d6a00042568a564ca941584108005a9a6,
0x15205dc5350d4f72e095fd9b875d24e83585ae578e430961284c27795c92fc425a8a06396694051,
0x1445048c14c0009420930510021284c3f90d3d07850001e9355094485082e0ea1194b66887d2da,
0x8241285a1920d0c1d850650548388d029b381a9a2fc00b66da7b0eba01771461214c4a83a7614050,
0x4e1d05dd50146121dd0447d7d36df554c004490f124490004a38144879b34f40050d4073509449cb,
0x968069883f90cff09627a9c1a598007bda381dcd4260e765c372e091280885ae951141999b35fe1e,
0x95ede02407866621205ea6448001668160972c0f51a57b780901e199884823a996100004ae985834,
0x83a8470da3651edb66da481848484804ae9146169cc34968069885e431992bea3120008160972c0f,
0x12143501cd425cb824128588343076141948384a02abe2fd5a491932a45694048001533553d82d09,
0x59a12b66da3ae5a144069885e431992bea31400050d40734834250c1d850652cd83accaf84a14000,
0x848a90010c1d9a06a4c189d563fd70106312a40004ae98585054cd54f60b4260e9cdc368d9466ded,
0x35407426de70e5710800735cb424bf001533553d4260e70dcb68d947b546b66da03d20988a91788e,
0x930480008e17a1210c0010d0d441907e9ff108552ac147944912050816092fe0750da37b5ef2a40f,
0x66d7f7c450001ed03e570ca1d65e7312212a9c3f90cff06a2712000072430f4410ae2789aa305821,
0xfca9002730d609121a37c5035d5c02848e8481c90c3d10628120000fc3e78ead3088e0019787663,
0x7c5035dd75702270f5e330ab76b6a3a9c1c146099280f0a65754c0068df140d751652b06e12309e3,
0x6cca97b5535991868227611f45dd938483f0e5e3120000701693193000554f584000c6346bd59800,
0x10c5012013051ed7d1a35d503700a9380a123a12072430f4418a0480021e2a5b32a400794483821e,
0x3f000af52b0f975af138bb0838352b0019d63c509f2731553d2380081d466758f9b66cb66da35520,
0x5a400afcdfb0ac4b1963b1d63002cdb30fc3b5cf54d7b61d835a4ed001df8d08b54c005bdba77cfc,
0x17d3f2e4731680051555388dd000b92818e92114789e7374b90015a414b92e40061d515ed815f905,
0x1641b84a13a9c3e09c701a1ad8ce4a462b95b98020d8cad27ca48ed58ecc28ace95ed05a4dd9215a,
0x17c5a0017c5fe6b288005d4601645f00103701c9785e50341399e29361444ac890e93c8a05a5dc3d,
0x6b633af64a6018cad0ed58ecc376ceb40784fd513945a000781c50542cc81e00015034a48b90005a,
0x4e27c5dd752e5ed17c5a40e92989c07249e785e58a6233603d51044412ec8346a84a13a9c2c31027,
0x28a1e4e1d05dd751815014612abc77410725f64a7d42336e264c0be1200023a0e764e06121e6cca2,
0x72e071680085a19121cd72e0482435169e97be559b666154ab0504a7959d51141725d96cccb67903,
0x9cc35374008160901dcb81d46674509b138239a32a685380be001edb780f95c8e001e99b4128259d,
0x40cd6195c97962903615a98301a11814a7c0d433ac0ed002075199d141a39b1389e4432a40738270,
0x4f000148584620d1a09aa8ea6ab904278251122395c3d0a64a278000dc33ac12b0019d141a399d38,
0x3b60e764e0879b3279385f0a286835120005dd7517d03701c979629361442793c0d52b278009f0a2,
0x143501cd72e0927a1a8743528a6b7c4b72dc0065d7c7649e001c31205a354be048117b4dd72e04,
0x8a4dd13d903ed2d3b0ec001ffa98581a1183740067667359181a191a98be0010d441907e9ff12048,
0x3a0e55095d0016354d7b5c56f4155a000ed58cf157551001374fd51394ed0005228df140d75725e5,
0x22c751c4a54390ba1cf31d4005153b554e83a00031918170c989a4a07963000751c50b438a529400,
0x92875000edaf844bb15144daf886a13818a7c0a500075af95a112ec44daf886a13818a7c075000e8,
0x52d87294001c4734150826c9b002e578c753026c9943a0e0298a24a06875000a51d4c658d1809cc9,
0x61ce57b87c0007c1c687421116c8f046c7c001e32943826e289281a26c0011cdf11525114008d162,
0x1f2cf92ad01cd05420c3218f9509b07161f1cc001149b1f09b00221550f0000388a01a9307c5894b,
0x1003e3ee6c9959c4f844bb1133c1b771e4fa04386be248a1510689bb30e81c4735910e444b81cc00,
0x1a081cc0072e043b1f44f1775d435a9428ac0338a40c145c984a13ab90368deb838757e9fd6408f,
0x1218d856196545a3549e4e0738160901dcb23a07675a39867903c4800012045ed9a87381da39e407,
0x1d400044358a52b1cc0003e294ac33039fa7fea322d640842343911928c8219057d981168002ddc3,
0x26c001c45a168001043d8a03d0001103e091f000309463a1c9794711ce0903c5a8a441039fa8a03d,
0x4d8e2595b331e1e44cc5168001d6be37eec1689b5ed9676c5a00111484866a1324b4d8594c531d13,
0x1e0009f291b36cc54d7b5c57e414750016416a7ca45a4374314c92d5ea12ac0e0360783a2be37eec,
0x796293080e7e9ffa98211a0230f64a168751e0e81c48b87e87714865085a001535ed71414fc5fa6f,
0x1ae19d9f83c670000701a081d400725e58a4739f1a4148dd6404f4b44f0020582407a1679725e1,
0x88e5b0ec9d0009b4361e362e8594b80018d6a2a54b4d8594c73151326c00441326a0860004411445,
0x26c040009d22cc315c4b7da4b5b00496e230ec040011445cc830c002e0574bd17274d992e390116c,
0x10009aa8b63c450007c116049e66f725e58a40e0c5ffa8d640846808e4a0a80442d0544521320d9,
0x42d175b06f96cb83f0f54a8470004f1cd8f9f04b002a56358f435049f0c74aeef11c00af8df11c04,
0x9e672a15c9794e011cc23a2be12e0582404039532954b1e17163cdd61d4ea997a27e131a2230ec67,
0x435049f190360c70cc3582544a8c0f7b44482ce01661e6b6b9add7a06cc245668518d611c001f075,
0x350d2a66815c0085a196358f4367c640d80cc35816a308e43382ec879446cc4f0004785a196358f,
0x92867000c2a958d0350d2a66819c0013c7c1d5eda1679381c97944b8160911abe039ff3a0c2a958d,
0x640330d609a8c2108e4a11c001f0757b672a1679381c97944b81609039ff19ce8010a563ea608423,
0x6358f4367c0d60903ded8a5c951a793080682ce0878a96ceed9b0570005711c6785a196358f4367c,
0x309159a14635821001a3651ed9f00f1f2098583519c007c4865d44715c7c1d6299e5c911c0085a19,
0xae44f00216864576358f13d0d4127c640350ce09a8c0f7b42108e43928e031e1e165adae6b75e81b,
0xafaec011538614e3c5bda1d2a5b16f70a5b010006358f0350d87a7c9a0d8165b30cc1b512a3bb1ad,
0x6a219b91ed1f0040003d78c4722c211f0757b672a1679381c97962912e058240e7fc4fa9428168ed,
0x24d668c5b95c1040c400020128160901e8568d947b6de03e7b11c00114677c4865d4047e9904358d,
0x726e981609518317c68501a8a3117a8484b001a37b62703da06781aa2a7b50695a8ea76cc315ea3d,
0x9cd4412857000d58309e3dd407019d010478658d63d0d441907e9ff1543d4f5e382c142ade590e73,
0x95406ba6099e40f168003ddf1701c951857a291524e286794112a0ba140615c005ea12311e30b4cb,
0x51e515dcd5187812a5516ae98268a22e43b7ee33e88b000d034a12b897a22c005055669c780020b,
0x201211e05825cd01c5a9e6720ca7b2a1a4454ac7fd906452d26c0085a196358f43510641fa7fc55,
0x6e5e0bbdb322c004e09b22e158740804a058258f168079ee790c88b00207831cd2740065d4068c8b,
0x734d57a5ef50d46675a322d978561a876646358f2ed0d44115641fa154c61e04a82c5aa28a74116e,
0x7be730f6e98160990c310c40027a1586a1d6358f66d107c4556087812a0ba1406a281201e0526c00,
0xd6058243d78c0f0867901c210009b4e04785a196358f43510641fa7fc55050ab7947815c4a82da3,
0xbb2058203401a790840082e85018550007c1d679128004e06701215869f12198d63d754367c641fa,
0x86a1d6358f66d0d442d9b68eb7d1907e9756083d78d15308938a19e154e0879b3bbeb76b6a36613e,
0x946689b03d01435094199ae47928440a43c49aa380dad602b40a40050d46675c00c5e91142127a15,
0x3ad15641fa7fdb35d4d61c21304ded1662906cd851029a02f19d47511a5f41005112470a400675c0,
0x4e19d700045d6158698d63d0d9f1907e9ff0d60504ded13e290100027a158698d63d824361eb66da,
0x65c4b4e031000147fd904358d8561965c47500290005501014021ff865906350d010007a4e00a540,
0x776dc64818b5ed8108482748b3dc21725e50a5e9114318558d63d0d441f4641ff010137b6ee01000,
0x8765465d40a49a31080065d95570310019d6715f0a400779fb6cc21001449e1b3060000040275dda,
0x6b515ab97a120003803d78e1e2a4c26ceed9b0460000e042099f0351100003c7c81209858060d035,
0x3812b0ce1e111b3a8d4a6b44600010051ff1200051a79018469b4486f1cc1e0460021e6ceed528c6,
0x359865584600021879b3529ad61aae5857831aef12c005019d701a37c4555d446725e58a4487a67c,
0x8a628725c050c4b0004627a1a8759b7c4555d5824544b6f1ccafac0512ccb05b3b3ec37d69ab42c4,
0x928577ed4a5858615c006c5b52423a3e1415b857001cc12c4b002ee68dec13c00381bc7a5410419e,
0x586acab8c65e91522c0050d40725e127a1a876296082c848d80400e7a604826f1ac41b094c2a5c3c,
0x27982875150b0c6ac49b0009b410f8602166c5e1129c926c005f56e948190f24226c007ed4a619ad,
0x8109f201041de12ac57a31915118009be6b2789f0014126e028de31051b1785e37247b5184a85a7c,
0x2d9b6920119fa7f44013df11557512e1e16457702286794d22db526cd8216297254612a7985806,
0x8a61e3604b7ed4a511adabaa65e00e811045b857001b56cdb17e9fd8e8f803a041016e8a1416784b,
0x1d53897d7a3591526c000c4299448b001101198f65215865f115597128087a5404e1c9784e070175,
0xab89b5aebeb02ccb06c3b36d9b6831b3d20aa2d0b4598b1550b1ed226c0022d8f65215865f165c4a,
0x2e0004552c5ea136bcab0009b6b4a90029c85c756022029c006504f2940021855731bc5109f00173,
0x27d617ed6b5106d29ca93edab931762acc62e21284c2c6bead458196026c9b54d3046d001785e926,
0xafac0b32c1b0ecfb42c427ca7730e07a556725e58a44827c006d4a9458fb5e2126c5e333c9f0014a,
0x85fd0b212ac57a454c6519c9786296c4d88e829001cc6f156725e18e9b12a4007d5de730a70016b,
0x3ecd812c4b000a77edfe12cd811800b66da481750a50d11829001a80c42922e1a8746d27ca72a5fe,
0x725e1381c05d6291186d12e1e85d950a40012d4a618574b44b001911a2a61b40015c9b6b457001b1,
0x796291204b001cc85d95216159ad8f5f69d11800109ed295f1218550a58f8561965c4a021e950138,
0x8146d002158659711c57000a711a1e732a21e1d06f20b5356e6210411e1660046001a811aa211800,
0xb66da481751b616a297a60a12ab8c478c2da482c7f43d9909b435a80c446001ad6cd4a26c0001c12,
0x9ec9f002168658f0c68a87434824329ed8266df127c007b4a57c48612dc950d469e59d7004615d8f,
0x60a1d7c59b2ac00044081b609a159413ede9527b66ca9001a827c110206d826856504f0c61db799b,
0x82e732e885411416e5fb6d47b78e436c41a8deaa07a132c8c8001805f504314000d032824c30009e,
0x504290004f7be276819e53695660c5320e0085fb7e9fd6d41080813795c9518d133a128f57a32000,
0xb66daa29202ad409ed9d700c3321f1a497a5d61284c2d78cc4519c97944809c26896431659e731bc,
0xab8d078cc43f5a9571193144687a9d7a9c1320006b5b152846000f70a4451189f435102a6168658f,
0x4db178e3d348e20000603e0437c009ee6f018dd0014d571a733c004d61e315d6570cb0017a5d612,
0x7e9fd6d4101020204e26680fd8f4c6349e3ac4c43b000758f269c217edfa7f4fd6d410101c080a37,
0x214bc410788c56e32c001b61963ccf374c537e8a320cb388ec731566f20b955b92e90432c00085fb,
0x3200032e720d0c3816099bc0f9ed8f866e02a255454c624cac7fea5290ae3f6a4700368a19e534ba,
0x32c004e0cb7de795d46d8658f33cdd314c816806389cc6f07832000084597f4190f242388003228a,
0xbbebd5e2120b0c8001cc1e1bc82e43388b684d0432cf1001fdac42c3b000731b91e0e2000ba2cd47,
0x128121b60965e729e4329ee8f2a0f1000c865e158766463cbb1f6d9b69153acc63b0f1878216cd4a,
0x7ecec1ede3308c63e8f20018f85619654081b4a85425e9c9155acc6084ec3c800434c83200085a1a,
0x454eb318ec0856bafac01e2ccb0485b0ecf51ed0b46c5b4ac73c8003c8cf0c48b87664214785ac21,
0x5ea128cc2c3cc0065c7d2ee1590d154998f32e13b66da2d8eb32c003c9978561d9466463cbbb66da,
0x5accb4e0f363e15865952a14745526318d2a96432ba132cccb00031a74cf9ee1d2e8c3499137ddb5,
0x1e2ccb0485b0ecf51d5cb42d1b16d2b1cc80018f646197fca82b11538800730786f20b16a55978e2,
0xb32c1b0ecfb42d1b1157b4ad339ad459ce532c00321a832cf27f92d38ad9b683122d209916bafac0,
0x6fe283c800aa2ab2b8f50012d682286fe2b8c0103cc007944b0500fa928a2d80890cf2002beb0078,
0x1fe3cdc73cc000c80f9ecf50007d2ede3454c624c7f3b0cb5adf06c5fb3c9c73cc9b3d5985359e,
0x5d4dd3e5f034093349e33cc46662a83c800454fa5ea12340c478cd00016b6017d1e12634c439a0f9,
0x3c98f38a15864fd4b5952a1c053515678938a029002d9b683122e1d482640d6093c8cf3d44b7de79,
0x84ea45e8367dc46001bf221fb32000644ac7fcac00029734d57a5ef50d462959d9b4f132101441a8,
0x875b10414a89a30051c78b04b6bc36a9036001a9464c8535ea65598875b111aa352810898148b1af,
0x1e612acd78220008744630e9b12df734d821e26e5ace20028c9acbb11800118fb7f8c8535ea8ad95,
0x6f1cc1e08800093349e38a1c02b2d9b6920b8e43022160d8883ed196a436000e26554d51ccf6fc88,
0x5e93811800535475e0884e0bb954083ca17acee8220006f1cc1e0f2000adb7cb4930085d92c24ab3,
0xb06cd3ac00b66da3ac88000fb405a911a16868082a195b7ed9b695c3ac46000886561d118c37dd82,
0x671735e17632e6d4b01924863ab6b30a1b7a924602846000a8646197fe23051e502e775aebeb02cc,
0xd0b7d35249fb8e0f2388006cdb13ec92000463aed9b69202b6df2d24c02216389955354733da7,
0x7bd43519a31250f680363e9c08a0407f4cc78cc48484638938220a8859822ed35954927ee383c829,
0x24c7f89aab09822001faa8e2b26c46001382219743da0665917eaa38ac9b0d8000a506425cd355e9,
0x331b378cfe6c422002268b01424800529fb6e60482dca022168c1821e6126b5f72d2aa08a4c2b4fa,
0x2c2aa290006d4e27e9fd04040248e2000cc6cde33f9b1388006959947846040a432c226d492101fd,
0x7e9fd040a4100dd8a226249c0051af84cfaa90b45e8d20c2437de983c80f41e622003c8c24a6b598,
0x20a093ac006a5ad662a3aa8102c22624a4c051af84daba917a8f8307de771ac031e09c25e4b3ac00,
0x2b5078da4c2c0f96b598aa8220022b04230895c73e4008a1c03e8acb8e433c9073ad0a8ac108c1ca,
0x3e89baa81907613934ad0740043da008a721b616864e2529fb290cc78ceb24cfa702df312123c8b4,
0x8248041dcc801fb6d4a4001981181007626249b5529ad6be13aaaab5e8307de68090a40004024dfd,
0x26205822e925e5541cf23f000209cc82507200eb0022c3fa00051e58c5c7330002910a8ac108c082,
0x8b237051e58c5c742c007ec217e9b50422c8dc146c5e3348d08f4d00010a3f2007edb5414003ac78,
0x10c22674f165e6d9c86d8658f374a4680fd701056601d3410b6d54a6bdad84eaa2d0ad0664c08800,
0xa290501a04660a4201043f1fb08477ac422000782922c8c414290006d49c529af6b647aa81929000,
0x2160937507200d0000d57a5ef685a3535ea66a1d65436089064559d3c59724cc69b6721b61963cdd,
0x7f5b504202050f1100937bd15105e3308c4ac517002288c5a0340d14563d3397a848f1002929c835,
0x9b006290a40017a2c9f14640024d1510e6c075ef105e3308c484ab15e89b7c6aa2c8c2001fb085fa,
0x29000679a189d170014d669988749e65447859173090b6d54a6bdad84eaa4668a109ed68c1b9c8d0,
0x950dd46dfb801b5484003ac7826205822e925e734a4e046c00a4a7234035814981e119001177a8a4,
0x7bc4227ca98590aa28ab33e7b66a5446dde7ee006d4a40014d7a99a8749e654478590a465aa13def,
0x3c4007ec217e9fd6d4443c6028dc0d6c5e39a02d10eb1454c60b40015d8fb66da480a4485a7685ed
]

private def ch_4_1 : List Nat := [
0x66a1d0d80663c9e6567c341190d478429983082d380f16d54a8b5af6b42faac220022c8dc096de4b,
0x6b6aaaac37a499413c6c7b42d0014351822424f7675c0291e9114427b5a168d4d7a8559e44a85a19,
0x42c4730a8a585b13e22f35e09340db3400074dd18bca4000421122913c007eaa326c36001b5529af,
0xb42d0018f65219a4a721ce0501cd7000d713c4505202290d03400085ab011c379f0d70004f1144b,
0x9f04f1092b8a50b0004b0504710aa4a28301786a9a0d0001e91167c13dfa2e83d8b44f001980d8d0,
0x4e0d70b50a42e003f8a46c56113ccc3e4936812e0b4001167c13c424ae2913c006d54a6be1334045,
0x4298fa2ad9b68ab480cf66a1d13c704b90b7e17a848c41dd610b40084cd013c00535ea66a1d27995,
0x8561a8758f2ad9a22115534871c1a17b6a404c220019d7002d69da145ded89c426804527c572a616,
0x109ed9c9a313c0065e1586a1d63cab6694d685ed10845a28a90b400089cd424f7725e17942d50197,
0x5004763d9486457114421d5ed9c9a16694d0b40033d9a8759513cc585847114671d67211c009ecdd,
0x88c360280b88277a600372a4b505b900c009c86d85980315049bcdd5babeb02ccb06cd11c004242d,
0x15c0013d3b4dce91c4ea4cc4f001571bc661a51413c002a0ac64616865ff3e9802ec14795c042a55,
0xb3ed1b4ad3b52d5396d65a0e900c001584c4204c0013b4dce91c4ea4cc67002c1b0ec45214b560e9,
0x75f72d0108a226700143e8d21fde3a9026aa89b6b5fdac54a0f03892857afecc13e6819d571984c,
0x5359a8759511d976950643d1e681995f403220cb10d6e8120882e525c00885a1942a7f6087984836,
0x900220001d858120220582d705b90407400600c5412525b81d000290882d734d57a5ef50d46685a3,
0x948801d230909ad2c2aa0880082e556e50441cba0a40085ab01280882c7f95e556e57f0dd07730bc,
0x3444178d1c6c42d001cd355ef518cb68d0f125a06659a6841d7a84638810529fb088293c9076e604,
0xb447529fb381cc3fe300fe126b593aa8b10b4006d4923e04178db111c006e4977ed0d6d5b37f492,
0x5042d0b400519612fc6c8248347d0c1de126819989eaa64caf11c0010d1f430c16819989c4670010,
0x37e1695e625fcc57e04710d1f430c16819989c46700100b5fb6d49224c4178d1c6c422000e07320b,
0x7be766850d678168487714dfb6f02200025145e59304805a250580070c224492368d9b7b5ef9506d,
0x47d3a3049a9d447001c368ded95e5437c2d0002250dec57dcd2fe095dd2304a166091fa018030482,
0x7f49078c408a04c6091f30477a52b10e04f002b00a2b10fa650f24a09613aa42708e261300060835,
0x304dc94c075c0187f5441009013022001041d96eaf86ab02a96b54a15c66001826011f158007ec21,
0x7dd7f13c00089e93551248df466e1d5dd7f0b54357cbf81209711d26850d879986784f15a1604466,
0x3e09ba4560021a8759b449cd355e950dc315a6b95ee98244f03e7913c005fcc37dc560000637e52,
0x5f616505070208595422001ea118460008808822001c395e520185666c2d19c00449cd355e99e666,
0x78c50000b770d9d9b450354460004f654226510f4484966591734d57a5ef50da170c67680463141d,
0x398485e64d0c2c5992beaa1a4000e43f78c39001a508822001a748cc14291f6785e84a270e43f,
0x1a5ef9b5a168d9c48867000d54499466da37b4887d2541b4df85a621a6276810c10d462fc8382469,
0x6859c20d10436806787605a1284c8c3703e7f4536f217086bd6bd6e0e8f88a0bd1a40070c6769d7f,
0x22705a120e471001a14410d305c486c766086a848f00f9fdaeee80a2bd1bc007a5ef9da9604a16,
0xaa63a1441800144061fd241e3102280e015ab0180001136e801d0001bdd21c59e4290d305aa48c6f,
0x3e0477ed865b961510ce370d84d229060002408a928470010ca0275a5076665a9048073701811d70,
0xa526c1aa13ab9af5ccf87ec471bc001bc747b5a14410d7106167a17931ad6ac186086a84a13995af,
0x6d5af84dfb145e55acde51079001a13ed9e6b46f1d5fd08573abeae06c6f000400fa128a1931d400,
0x849b10fc3e8e083002beb32c0b06c3b3ed0b46c5b4ac71fc007106185e4c6ac6f7b5d21d071678fe,
0xa7a209e9d4228000fe4a0edfd328872288ca24f66ac8700232584e721c00685f0405ab2524c90425,
0xb16d2b1c8a000837b6547486c044db37c714325767999aa86806a4c21e121748a6ad013d89721c00,
0x1b9421b8005ed8e28250799dc720a4001b45e4e34c528491a2709e44e5dc6d89f002c1b0ecfb42d1,
0x38c6e002cc3a06e4dd3f27c6238d644c4620006eb42cf590a44450e244d95086e0009f590a444491,
0x1bac7b154b27d606262a77db2060002449f491a25ece177db627c00409116c97b77c9f001485395b,
0x405ab2524c9041e09de5321b1032287ee2d8919e069b971c3d7f4058eeaeaa4ce0ce6018abfb06c3,
0x2fe04825126519b221ec5dd7f1a418672749f4791fd6b21c74a526c7b5821aa1684a1368653049f0,
0x850d60972ea21e1ab5acfb085fd67875118004345986dad06eae088001184f0894d51c6750dcd,
0x1198f866611084a72dc982629148be0880033c3122e1a8766330c464f273022206acfb6b598aa046,
0x880c3876af0c5ad4344f00103702276819e4b446001a168d127c5032199d5d577710619b24c30422,
0x9b2573044f5184319c314350486d7d7ec217f5b5345300c40086a1d30c67001cb1b20999c1185865,
0x3211c1a40060178aa46a0011f4104f0564c5d9fb085fd241e333838ac469002afab8b213c0067442,
0x19c310010d87850679ad6626c89dc01a54672c6c826aa0443485850000691a9fb085fd6d49078cd1,
0x37c4685a62314c1779fb4110a240726b59892aaa2c4500001101e05118001199433c311419c65663,
0x2007814000710610c45044903674427026c9865745cc163c67428cf654310019433d9a8742d95195,
0x3ac5325c98820690011240c86674427026195d1763c6733d956690a41e92950468583581609261cb,
0x19c220011048d076699d0b6549b17d11a161a50a45d980e61217993a78b16b6aa1d00017612231fb,
0x2f5bf78e9e5dee87e8416d5f404226808131e0006719598c670c400089ed0c450650cf1d19c65663,
0x1402d9526c6517d11897820782610a14000afac021c0077a006d47f0019e45dc00e6124685e64cc8,
0x86b11de169941111a09b781d0001d5c2057d1d2074004287f30570602531e0004412341da16699d,
0x2a40068e277011c3454672e09044db866b21d8516757799e3e02ca8000c19b19d4499468e270e01d,
0x4121b6d5b16cdfd2a59468e277011c3454672e045ba022a1e504c1d001127c503675777026c1d627,
0x4c9127c5c4675759b0c1141959456b1fc217f59e2a41d002b9ae81b140000c4507109078c786781d,
0x779fe7edb56cdfd3b0402a43e84a376805e6c5e1461c9319460880069c2251d4a15c87075ed685a3,
0x52a336b4a94b5a0140005f56baf88744d41b30edb06c3379e5b3dc9b42c4b1557b20e6b255e14000,
0x7c5032199d6a18f5d5c09b25198c67140ba60273088e008800140a7088e07320b28541abdb944db5,
0x85835814eb2614114000382859cc46858ba140006561586a1d668227b4670d20995c0f0880068d12,
0x111f04682657b78460011041d9a9502d11a163ad416e498820780011210a571411066a54a4846,
0x2c5ab9306b0004121d4115c6b6b6aa1040026a058208225e313e04178db11040014078380ba9cc50,
0x1781c1046b26a050905120859aa8af8c50c4603a3194672c6599c3a000875045720a096b480aa8f8,
0x4130e5437e620706b0e91041c98820970e8002e83a9cc3a0002d95c348240f1040030e5437e62,
0x80a3104c50001807a8507ec7f6d5b31ddfd8499880ab104de50e9127c5032a57a725a0519183183a,
0x89cc530da07aa54a4835825cb201465044346093141b982e423c4e01c9105289c6be47108007edb5,
0x24cb584e4d64dab8dc6b001af84c2482480505b982e473809c4406b001127c503674425ddc09b257,
0x218007506b6d5b37f478519cb1b204aa9b921dad15c7c00043345301e000529616b443aa8b11ad30,
0x21878519cb1b209164db1d99d196670e80010cd11e1186a478001aa1e14672c6c812aa25c876b457,
0x519cb35a6710800abeae06c41001ed11a160e90a4119810994104c530dea950df9887c7ec217f5b5,
0x6690d4409b3821e154004290426dea62d7d94a575b806a727266846001fd1d43e849a0ac57a460c6,
0x9e2608c006d54a7edaf84c1c90ce08b46dba616814eb26141070007aa935f4590025295c5501a72,
0x1083d78c461545926d0d66a72a48231e0fe6d41c5297884daf070006c5ab528780024c9341e08c1a,
0x47cb010e62018df909f7325fd5ea13101af2481d000d50754d0883a68d127c503675775d5c09b041,
0xe80066036aa01007e4c9342705e26088001259a9c86d858c5414e2660366a54a7ec106b4fcaa904,
0x3894a08a2b3ec1034e3b074006b422088001094a6d4e244d7d108000e9ad08842001163edaf6ae4d,
0x3d84ba6d6b34d4100c0094a57018561080069d9c68522088000759586a1d19d9a12df7a6d7710980,
0x61404e1c3071e97be6d68d9d4490f735a05182253442075ea5f67e1684a8598031620654f219e6e,
0x41d9506000411136561a874677b43566a8d6281828e7c04a7fa78c00600040d32725e53781800003,
0x37c2457625a71670e0153a6ad3a08f058006543186a1d60082669f5070007a97d9fa81061803721a,
0x878dc679c46f1d07a5efaf8879b54404a16b30edb047784980b36cf09416145e1794a7b424c98848,
0x7bdc06fdc44681c0001c059a1669ed7be54044da8580660262778c141db91a48751057058004410d,
0x751b9af887b32c1b0ecdb3ed0b115d59ce3508e6071107d4e07a41185ae9a7834a48db0740068517,
0x4e1c35dc180581d6559c0c615869ed9b2670d68d1367c0484b881c974103a78c0058004110a86d7d,
0x95dde705c441c420010442a1b751c1075c444123070b7088007a666ba41d0021a9ac35060005fd40,
0x6f1ccaf887711e9512ccb041d04a1615c7784acd70c5d5028060822001a1669ed7be540461601980,
0x41d8b5babe21e9fb32c1b344600141a056e11800500b76211248d5257c9a29a0d10800088424421e,
0x5babe21d4154accb05cc70ecd4412395e9f6697c018129ca549fe9e300160018085812109c3118dc,
0x12000af887b32c1b0ecdb3c6eb66dab1d20b16d0118006f1b941c220001606195089ea1190486d8b,
0x1404e1c33926c99d5c12048001707c1f2684987b41285a540d0490005285a190d4b97b44d30112,
0x7c06028d73abe611350c170688a22918e131441600290a3835154001218285812149f2a7c886184a,
0x128000594d51e17119bc6e4223d99c6fc4a8344944c555fd404e1c33917799d5ca84352e5ed68532,
0x6ad6b2524e20d77134005013870ce45dd5c2e5ed685104043a671ab67a6d9b24c934258481e0e628,
0xa52965ac837b5d20d0719519e0e91625daf3da4d6ac550007a151ed95e60685c312d019d294a59c9,
0x19c134885dc5570e5799a6c01856685010e9ab67a4c934258481e0e628154007b6540d05600274,
0x3a9324d08d9e0961207aae8a1736fc39320217f66c9243c154000d44a5fca2609121550a1d84a,
0x49ed7a5a144101671ab155774e17f5f0881e89595e6070c5b9d1135ac946bdb58b6460bc05a904a,
0xb1ec552c9f5818977e2a6c80c0020d5c0559b1c32de9416400176120fc3e232381540012a1686811,
0x796a9ab80c35173156539b1c39d094904c86c628891fb8b633678056e4ce8f03398062afec1b0c6e,
0x17000121821680085a1a044127b5e9685016ac59120525fd7c22288449775ea1284e4c08daf09c1e,
0x432942205d2f61284d771b227231af93023aa99e7ec277948171e3c1340068459164009b5c32de96,
0x30006700c0d45a83570170597b4560d006261016ac4d70e575fd382e55c3900c001402dd7f4484d,
0x70d7a392ae571751487a44a623004d0001136e160d43460a92128001280c44107685ed25c1185856,
0x5a6099c1350d6b45a0009a8344a7b5a11645a6099c1350d6b4620021694c127a4c11640050138,
0x5cc7c001404e1c35dc3a679ad18d9c1726c104757f57308468001041d96e17c217f503101c08a063,
0x168006705c1f1c39d2945adfb7f8217f5b5679131d45b16c0095e6c28c885dc3a679ad1d5fd10421,
0x7f5b5102bb8a028ac4391d44d1497f222655dc4711c001a0765f07500035168685fca24485b43476,
0x18447670481a17f5f11216c4700052120885fd7c5dd129307c6adc31bc480010d4119e6b56e7ec21,
0x1c59e4299c1200c001404e0b93915c134005fd7c95d1270c549d0881e577120006845a85a1a049e9,
0x8489814c46001471180c6f06211ded7bc1112a160d4560d21d0184d5fd7c95e60449c31528022177,
0x241e39284c0f0779b2b10e047001ed7bc11128841520d95088748065de5770e801c59e4290d174da,
0x5e88811c008348d26abe21db37f6ccb0440b36282217711de907412859c31de12a005d07400184c1,
0x8a2d07015d40d6723ce93a0460017f061955f112119a143510679ad660471d81d0740060a16aa452,
0x1ddfb511bc11800671958685c9b180154c11200043510678dc26abe21d44b30edb05b37f6cd102cf,
0x5c005ea13ab975448c09b0178a0159306109de98981005c001210d440466b5983720d1646a5ea12,
0x6719586a67aa0351968d05c00440171d975abaaf144600904b8a5e940cd8381c01a228510407f5b3,
0x5dc177b5ef0c41185835158b901a7c95e621c4c56790a434c11a50705c00684460e99e6b5980d817,
0x444a85a0d15834875950881d429041dab225d7c092ba4e1750c400268984401d0001d5013870ce4,
0x302b9aca6c05412149e908e7caa435120006719586a1d170180b2125fd404e1c35de6c64c46001ed,
0x7f59e661b910228119101217f0617c1d98285812149e9220905dc4c118005013870dc018d7740d7a,
0xc5a1118484410167195869b1786511de12080949040c0009a8345960877849385e84800116ba113,
0xac2b10a020001801de121fc21809fd145e1796b1101b1051e98dd930e26c05c0003017529b515c87,
0x5e1a1187f084207f598442b02682894eb10f8480016e5c0f87adb178503724460007f085fd660cd,
0x61a13836536bc5210c4658446000207ec200010d441986b4dcaa5415e89a8344c0014a6d45721c22,
0x1280085a1a1304611800af887506cc3b6c1b0ce7b36cfb42c5576c859ec93994213400088205c178,
0x1464c7860d70c78268b73da3a449233bc17001382217f2887a9804c001ed0444a85a0d208565041d,
0x5ea120f842001c311848118000d58020941089fb6d4771fe12808217f425100508c414131775e817,
0xb42c439d5f48c4d5f01700022109382205283570268204404200177118420810d440217f49a83653,
0x10a12094517864c8e87805c001dc2c8cc420004a05e1686842af887506ccb06c3372cdb3ed9b6920,
0xb2125f62c145e17940d6c6678dc38034000e9986b6a81180005d9586a1d061802099a30d7f4e177,
0xe000785e56c4138ea29360130021587418668c37b57f50138a35c35dd751194a6d6e87f5133b040,
0x896e7ec217f5b58081372451849030b0386b6aeaa97518076501820b000ae6b25d4121d85260a7c,
0x145e54c0141627c0c4004404a5285721c2c0c42c001ad1342c7b434a4aaa1b04a001825f07612000,
0x35035954110a66048501385dc2c66a923bc316b6aa1806c7b40d0014a6d45721c225b8388097a,
0x14ab99f0150bde38ddb1054001d9305d4aaae67c145e50dc31001ad136a90896e5e8211daac5d42c,
0x14070c2c5285721db5ba1fd0896e80ab11002e0fa6c94c079c860aa823054760c45f3bc150017a,
0x9282cb3ed0b4579b48911f831445240140069939659e66b031001645a8a4638a04de715d1ac7982c,
0x1002e33a6594db5afc228b0e870c3c01eccae55f3b8ef440137241f4025f1c0058c485362608981a,
0x662b00a0054e17c2207614803001770557f5f1121d8665e84714a1284dad26c237f6880f94a15c87,
0x40275dda776dc012d7b600381c9d735cb81209839d90580c534170361686811049ed7a5954110a,
0x3bc0c001ec765f170da3238070010a015ec765f166e1d68c2d65ede1d899014005c8765b6e101400,
0x965bc04c00535471bac7b155952cea034006ee048220b6f8052681d4410701c0c5b6e10140044923,
0x8309e86a1d2ad9b669157c50d440c65b4ec04d040560b961bc3142104c006e56e08415001802e821,
0x682373f5c005c00059066097285a1a816b094c117b4280fab105c005f16d8fe1a816590d41600109,
0x6691007c004110a6e56e660157e9fd779fb6d60205dec761c67a5ef954100508f1007d78e266c59e,
0x57c13001a10815f62020001ec761c67a5ef6965568ee98157007d974191d488bb0801f0021a874ba,
0x609068296d6948b05c0004dcd6fa0b05c1f05906475825ca1686a0594c11049ed7a5c6081103d0c1,
0x7e643405151e1b1250932594a7ee466bc27794f371e3149d9e0422608c00419096f8bb71a5507c00,
0x6948b2ed6b45423319263b1b9055fe04c00831f166c27001cd719e97bdd8954a56948b1f4ba2ede3,
0x6f8176097f062588416d66d1203400761f166c17000136561a8759a05dec07c27735be71a0b76255,
0x5b59b4480500001009d7769ddb700400ecaafacbafec1b0ecd5254c034136ec058120b6561a875cb,
0x6959b22e51669324359d6615faa1ad879bc7102904c006ec055fe048220b6561d0625872d726fa10,
0x86a0584a1394d95044127b5e90fc39475c690c1e8a01aaa5984290d0800500109831975b57586a1d,
0xb0ecdb3c0db42d1b12c522ad2b4ec8015ecb52c938ce53916801400014136fa0b05906609725ea16,
0x1003b2abeb2ebfb06c3b36cf036d0b12c55346eb1c1300001009d7769ddb700400ecaafacbafec1,
0x6800661adac2a90bcb390c18001de7ec7f6cdb57e9fd80810100148c62667817000802150705800,
0x6567b05818411b95b817058005c017738296e5f841c1806a43b9cb384d152d818002e51edfa8c810,
0x84c142ba3d04000816093d6ea03e54a286d05c00735be71a0b7a5ef7625568ee9816097dcf58740f,
0x6bcae09a4006000779fb1fc77849986b424aa81400104429b9055fa6621b7ec106b5b513eaa808b2,
0x408205022739b97e10771018068252b6450400084a131ddaf5852e3309306800661ad13eaa2ca13,
0x1d06b0500005909830f77d1f16e1c0295ed7be2768017046e985a910d056874df6568a3149936e08,
0x7d1f101c08859a37b5ef37e6219c32654c50750442998051ea7e0e401c006b6aa2c6421c9fb738e0,
0x40275dda776dc01003b2abeb2ebfb06c3b36cf036d0b100553c13041bb70e048220b949cb6f9d8,
0x81572058007a9de390106559c876516696d7c1bc29e0b19dbba3014001046e60b6f9bc0711004000,
0x3a7c9887305c0086a1daa175059bb70d7782252909720a9fd430c9ba021585ce05800425066f84e,
0xf1fda96e831961060006edc35de048220b72d726f8765b57596eaeabd9d84024145ed7962912c41,
0x1ce729bc041102c242911ab8bc180200a8668a02c0f7b6240f1fd30ae858410000458d40f7b40b,
0x6f9064560a3dd6d5d59d6e1c0abe5b95a4b025bc0411066810001fb085fd6d6020265d0643c90809,
0x6e1c0abaac5e828456ab1922867a376c5ab90410001be719e9956e9815728fd06060008120882d72,
0x6d5a1102376c5ab9041400205970247b41b05000051ad0d8166550405c106e4157edb5061093dd75,
0xf1fd6cc3b5862830809000147a9de45c224425e71014001adabaaf0523f0889a075fb085fd4425d,
0x82c09001093de0c5b5756e1c067651654148220b92e5b2681d441079759a45dea6b6af024b073a42,
0x441070300c0016d5d65babaafaa19d6561007510090517b5e597d9a18030a4ab00d414000096f818,
0x5de048220b949cb5c9be2680c5b41496dad675ea84049024004480c6561a19e8d7b43568e1003000,
0x1c9fb7396122414a4ae90422d0ac338c8100006023ead050000d6e9ac22d0bc1000198040096edc3,
0x410a6559c875ea6683a04000268106561a874670d4826684284a7c1444b040000751041ede66880,
0x18000040275ddd01003b2abeb2ebfb06cd0154f01dbe82dbb06015001fb1fc140016d5d65b67610,
0x4c070560b6ed098323fb9a055b59d972e904a169a651a44066568a3144317a1202414429ce1dd61,
0x3f9b16ae41058006edb94a41200001009d7769ddb700400ecaafacbafec1b0ecdb3c0db42c40154f,
0x95a5b705ea0596131893a940e0200a859ffa2a241100f02e29028007a4458b43d7ea320380e001b5,
0x9f0460229e0280002414739bc04a0482172029c35ddcb94a4204009000f783129455b87019d72a4b,
0x45e97b43e0fdfd78d5302800615835a00b001bb70d778120896dcb5c9706750a8419586a1d0d59a,
0x410b8849706020585a5c020117a5ed0f83f7f5e354c0e0000a8319d22d0a5c1805e20585a1297008,
0x9f29e02008000f7831c06748b0397d5b976812089ee529097203ded0f1fd31d150ed618a09303800,
0x154f04c07054065b5750258602c0a6600e6edc38120894a5b72d725c17d675048419586aa80d5ad,
0x8225272d7286867a35ed0d5a38400900001009d7769ddb700400ecaafacbafec1b0ecdb3c0db42c4,
0x949cb5c80c26809654764280100001009d701003b2abeb2ebfb06cd0154f01c1502112425bb70e04,
0x40275edc01003b2abeb2ebfb06cd0154f04c0705406021096edc381208
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 925 87 0x400000000000368000000000b6ff00000000002ffe0000000000000000000000000000000000220200000000002200000000020020220200200000000020063015c8000243200200000000000000008000a00208000200000000151001105051550010115801100101000104000000014510014014011010111911034a0372450041f2441f8000000000000000000000000000000000000000000000000000000000000000000010000000020000200d0022000a702c2000000000080000000000000000081440040c0000000004400000040800440400440c0004004886002100240000000003001218f360000000000048200000004030220229b3000000000040408518c8001000040e00e0a91780000000020002028922000027008a0224022822822955ddd5dd4000000003333330082082282775557757008208a28b77675773701010110c200004a2cba4a28a280777777fe000880880618410019659419400611410003bbbbbbbbbba800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000030032820002800292cb20b103531051144555475640016000410105224000044540544405656460644113501042153472141434541006747672063566240536541606367416021630360ffffcff3fbffffff5c3
      ((Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x6b576741d91be42001239086f6b400466914752c3352c001e87d5526a800004026a0046a9ad59404,
0x7b1ef5496d6bd1d001a06752246c004769c46d1e4b4ce338006a5bb6f99da78006e5bd045ce02627,
0x899225d69c0016d4b5ce7480867e2673d225d69c000c1041bc48d764b400a7956531fb3e51b47800,
0x535ee47a9c6a5bb46da47016c5d41173a260211e00156531fb46d073ca9c741db305ce7496c0219f,
0x6f9b968011739cf0217c9611e001565465796008a7c002616c74dae73c9667dd28e42ea70009091d,
0x448a7495e03c2b3c62966e9f0028e7aa90a6a9b6a8cea4692a4d1e7c94d7b1ef549afa729f6a69e,
0xa7ea07f657a7c0056156466a000258021ce95c47045b973d1b578f995c006b1be6811b6e5cf489c1,
0x489a0960007f658021ce744116e4078e11b57e57455d0306570014d79dec7bd526bd5fa69aaa6cce,
0x7a9f946a8fa46587f52e95de87ad5f6bdd076d4b77c43578f968124958640b65495000558ca6b1be,
0x941af66d4f1095f8d6465c235001e87ae56549aa6bd5fa7c007a91aa3d5fa45d076ccc95800a7d21,
0x4b5763cd2f53d9b8a654001f29516473e9f221ae74da02159f748118e256535ec7be9c0b95248230,
0x591cf125bc951217a97638ddb950004754d7b9527a088908896b9d346e9a2159f749a4a6ccea81db,
0x8f5d8021cf001217a91a5968f6bdd0a44897ac4a6f25828ddb579f13e51b6e44c7588627e3295800,
0x549e890889a69f3a6cce73dac7c6a05315e7e1db5b51e0011b6f8f9a814c579cf76dd567dd25b447,
0x1685c51f76c002a0736ce362d0381c6009e434760000601a08022801cf0011e8d6549591d535ee,
0x4a95d0f03a3c23d002359512a5743c3d256001665ed049500076e3547d665ed048f4005b9743da35,
0x7f8563498558d744d830000f63a50f348d200168581264a8c82385642c56000168fe528f6565a171,
0x9da1c0216a07948526264290d5d89248c6f1822c760094c0b22d1c46ce67880248c23d800318d830,
0x49800109468da688d5883a8d2615634d90b000f93b94c1087f481195198662a687898873c47739d2,
0x788c073808899764bca442cf7622639a16a951268d636075b506e1c5214940d0b0011f4a95d0f0f4,
0x540006e3605414808140001d06db506c004651c78c6e640b36ccc07498c39c4453a30950006285d,
0x1715d015109468da685b9883e0ea671867c21c61d48526714349206c003dd889a0148714852503,
0x2901b074f7054a00c000531469a1883aa76619688711f4a9490f15d58cf33c0f81bc8e8b26f65c1d,
0x521494290d30a0005a3d9184b000f73e4a015015054000c04b9518a1750b788c0738088997648d2f,
0x639c4150b30ce1a12c00621cf3aa1c6190b001d20554c51a68621cf3aa76618a86cd6a870750e01e,
0x709c4228b36cd8c39c8353a308d0971bc3398cf373d49868300004b304f35254f8d10b9a1463dcf9,
0x5a42348278290c00544b00030699a76403000030489244c59078873894088997612d19530f73e58e,
0x47ce740d865261c47c00538448c11f0016d0c0300015e3dcf9585c26392447130629882ca639edcb,
0x3e48a47c10304476f0f3489245254f29054638b371234868334bc007491f2901547c00489201746e,
0x5a1db4a95d58c3c3e0f065c8e9be560023534926598f4410db958000741b074002cca86ce3d000f7,
0x8d4d24996b06c0006d685812a06c002c8682d1c499e7784c630c65680256001bc8986d960009581b,
0x74000c1d0182564c0a8760716ce670e200284347081b076353492658d664d8f436c1b000299dc1b,
0x5c5604a9365995733cd981cf83781b002353492658d664d8f436dd80004267a3606c1b001d048d76,
0x33e0606c00760315a20076d714a95d0f03a3c0310001b490a86cc382d2000583470a3a1c679285d8,
0x6c350d873274a3291c499e138812408c0967a770c02475e300c65205a007f856349635d1364a957,
0xa16860d95d58e8884cd23e18765df006c00739d20203d5141e4801b89a585b5d006c00074601bdb5,
0xc68b4b81b00283a103100163580d20c000224807a9f3475525794c06c10305bc0768ba0d45a1225,
0x4b856002830c54473a850b95d58e273e0401580073d0b52149434f32481b7a152545ea235c70c285,
0x21e6122411739ea516421580051a68620ea3f01b6e45622411739ea5164206c007a1eb5495115a8b,
0x4bc92002830c6855756330d0633c007388046c4b7888a47c92002830c544a155d30c3c41480001b9,
0x3dcf962056249e87ae61548cfa2d614b91b7895106c00225ea7cd1d548cfa2d1b2484b041bc7881d,
0x4963d2cd2239c7320d4e8d2301c8971be633cdcf5261a158007a1eb548cfa2deaa368f158006281b,
0x65d9887df06353c4e85c170003dcf9158897a9f3548cfa2d19472426418e709c446d6121cb278e54,
0x3f142745d46383c65d127c18f6253a248000f5ce74625040476f1420d9b3074e7304a83ce4b78149,
0x581c271c812483d739d189411041b96f1420d85c0d5433cd0d24e1365ce17c1166354172893000fa,
0x365424348627e32158007364a1149f8c8d9000897a9f3475525794c466830c53fa155d58cc33d8f8,
0x8c8860001ba445624de87ad527a9f65968f531190c53fa3285485d057563129bc3d8a3581c723481,
0x549ea7d965a38d9a2e8d36400a31217404a6f0a3218f375cc173942510f13e94c62927364002189f,
0x300003dcf96211b152635a5e22901530131490c18f4b33cce75254f86a341c81500137a54de001e8,
0x3d5e26399d4910767dd2305060010330149300005389e8d106002269616d740f0000f239c5461a1c,
0x49065639c441800476425354c7b95252ddf7858a054c0419bc3c010738080540007575418a20d5c4,
0xfa3f14e622399882e749697899b67e334907163a6647c003d4f16214e9a6628e4973e4526f06c,
0x5254f876396186e398150014853a1d8e5860b86e1bdd23b90067d6c1b1bc165b17945229c2799c6c,
0x28ea41eaa6a9b33a91a4aa0a4e94378157c94d51dec7bd525450647d90629244e697a59231b109,
0x1a0290a9c43f58818e620a8005355279def6bd09438297115f53caca6a39a6c2a33a205245d8682a,
0x17677870685250d1b0006418a785244c14a0a9ea4692e52d4c79daf57c2a0014d549e77bd5e2065e,
0x8d9150a1701c48f8e64199e1c53c1794c6c0006c4548f87149078fb2a86899e7707d9e80c6c001a0,
0x16d8c6cc288e54f3ec601b9b989c11738090a8000e0348006e00047109ce748081b1301cd8c8f5b3,
0xa8000a8fa39d4a2215177de161a684b9206214d5491d79def445af09dc45a95fa6a9b3386c4c524,
0x9a01b62988220fc1b0000a9ee7c8897aa9aa6ccea814b77de106d8a220fa0a8005642a7b14d5312e,
0x851c471001224819f7494e0ba394000066c526f2290b42b74871001ee7c889a6a9b3394b77de1,
0x23e1c4bc003f1e244d889a2699896a4007141924639c4998272aa7c47c0067da0748ee0858687106,
0x3ecfd53d6a8e6620b9d2620443aa291249a6f09e480440011f528887866842db96208a3b51145586,
0x564ce7b9f22269aa6c440006c535e77b1ef4755e549af57e9aa6cce4bd9062881491308765e61868,
0x78668629883f044001460a948111ea469564b94c79dec7d95157daf52de19a18a620fc0a80011156,
0x45d24899f21c005444452daf57d6579e5f7e54c3d5889816220cfd8e0aa21d303e58e195c41b000,
0x5848369e318e19b045d24899f4bc003f113620aa981305898e7127c09c9a001642149669e298e19b,
0x6418a785244c25e2a88c3ecfd5256241a607198821c0021c9a4bcf7718614919f11dd221c0062260,
0xa351a4868e51c6c21d4b77de19a0441918a621247206b7499f1b0006bd5f5957079deb97df908c87,
0x52d1a515d1659a7591619815e33c87000ed3f1c861994659d1851450f5eb4695f525d721c00a2d2e,
0x46945311d1659a759118225eb578cf21c006bd5f595787ad185908869d17659d10f1570008762268,
0x8519f1f18c5241e6ca3c75e0a57d657adf9025b90adbc8143483c385d60c55c00a156330d5721d47,
0x8f0522592b718003b4fc72186650986592b8504f1463a5c4009a044620ed7218665196735d175211,
0x1c49f0275c4005c5889a6602416244caa495c6659c3639c49f02724000735d1750098e00f115bc,
0x67c099801e83e3803c9000188981623f4aa49571639c3659cd745d4025b96623845605038c21b9d8,
0xa099b76c0021e8ea311a4854755d4b6bd5f595707ae5f7e490760ed7211161994659cd745d458a14,
0x4692151c449a54b6bd1357d655c1eb97e607e4092a9628e1255c40f115bc718ab8f019538258e92b,
0x745d4849443f18876e8530e0a6bd5f5e1eb45c3c240005151a51d4b1120a001655e11881c00a3a8c,
0x468c4460897ad5e33ddb001a66c9967359f8cc005094a7460a6bd5f5e1eb45c3c76c0024148509cd,
0x745d467c09021988e00f6f2437616c5d52b76000761154460f2fdd80028558cc376e33592076bd4b,
0x529cd745d487617024086187d8e0ee03dbc90c4571a3c9a54e6212b3d49e4fe2d1b0008cdc3659cd,
0x55c00509d182944718001b2830c4906418a785dba3a8c4692151d4b6bd5f595707ae5f7e5d852142,
0x1205b74a3483c2b1b00067c47749d8002830c5c655c876418a785db21c00a3a8c4694752de155d8a,
0x7b1f7225f921e8ba612ea351aa668e51d4b77de19a04462988220f74442a59da7761b2489311cd9b,
0x21ccc3292276c004b887190fc639c25848378a3267d9b48887001244c19f2c9a772d6421c001b1e8,
0xe2020d1c220c0e83c0e002468a54f8c800225657a1d05484a6f11a484a352ddf78486628f3305d2,
0x6cc3695800721a76216170a636396949120330ca48e540011b67d22490ca66e322140f3b98c669b3,
0x83e76000f341d4f57a346d8366cd8c9c4009511b039d2041bc074cc30522490f366cd853cee8d18c,
0x305ce748083c27622074710fc63a76000f93b95e6198c6687f6cdb8870380d9ff8e81213a686201e,
0x9d9a712d649580046e7667dd2041bc074c13cd075255e6d986679b5870229d800489244c59b9c45e,
0x53d678d1b60d9b36dd8c9dc00721a76216998e76001db7a9aaa69f34755290a9b3394b77de162a56,
0x6698c6ce110e0362d005809ff8e834710121d0f91844e9e66816d8883c05000c14b5d09f0003cd07,
0x8d0ee0d9b3632840001003dd29dc003799b9de7c739d20219f3c1244c40559d753e44e001b66e186,
0x138054919f341d2075bc04005000cd494cc4899b32a329ddbca10f39f1ce015675d4f90140053cd8,
0xba033f239119882565d118007b9f295a8ea41ea6aa9a4755290a9b3394ba49df78693a518a9d91b,
0x442e6e63946d4f3e4ee3ed5e351b83bcc2138003312332920a557ca51a76da9267dd267a900406b,
0xe2020d1c45c4745aa626205b83c0e001b9045ce026276b44e00085139ce7480e6e40989dad03800,
0x11922490ca48c4e039c869d8863984998fd5c4aa0380066e329dc0e6f290a4a935f0cd6d99a631b3,
0x7a91a4868e51cca488c77415f5e5707ad2f69dd83f0460014d79dec7bd1d549af57daaa6a9b33947,
0x402e6f23953c957606ba4293a4895000443f18898a69254194819b8ea535c095001ea1b12f0000e,
0x6ce3a0e03677e02145723f1d8001b66e1866698c6cc3880834710654545e30a1c3ed496b40067dd2,
0x6f2290402b749d80005e30a1c3ed49a7000579643e6560023b139708ec0046dad5b0f93b96f6698c,
0x959156e29c8ec00255224913166e3b46dd8a4e92a42566d9b86199a631b30e2020d1c4a711521474,
0xa4c988ed1b0e1156b602a7172841112fc8a001b9045ce0200989e4c1be3b000888ed1b229b922800,
0x3ed0aa70b748db71dd5ea4205a4813a4e9481296228008721d089ad00122491316698c6cc8aa4292,
0x8a15a7c0067d96735d80028ba628da669aa6cce51dd83e8e76188a6819e6c5b53c98c4c2976b549,
0x6caa2001a0760fa39d866519e6c5b5631ad524fb42a9f11c3d73aa1001391a0b78141104dce97809,
0x6f2240aea30028558d5d3d96070aa2659d17503d660fc9598e8cea2000fa39c886199433e115798c,
0x2614a91b43baa3850006199463211a90006c93d816a33b915619942de143ed49850005b12b66d75,
0x41cea300848d733f4aaa950a931490261c814180d266060002dc5581613026a500196735d175198,
0x3f4eb4469f1c20880972060005a88f9888f000672de393ed4f998005b2934ae925d59a6f1bda4201,
0x845b24f41866215245e19a022620208401800018456668160d045ce020098de1550123155bd0dc8f,
0xa680050d4f8aa1400198675b98dc11738084f400a60cea669ba68ce00147a86a2850fa39d86652a4,
0x88e145c29aa6c004dd3da6aa4399b43b996736a3a6800a69968cdcd5bea33e69a000f24296f999b7,
0xa7cef4550a2614953d2b8721d6b5b58e56f73cb80ba688d8512e0009985e81613045ce0269f00140,
0x24f9815814e515998b8000fa39d86652a44e69b33947a84186ca3b2e198854917866873c18000f2,
0x1be6edc05b1756f01174a770ae44a84006181862a1d859491ea235c29aa680065a33735d1752a3,
0x88e925c2931adce74a49025b90783677c3880c5104a041ac004e69aa6800756a1a8400a6e9a33a9a,
0x2e0e63c994a8586a68d4604eb3bdb26dd6a679b5999ad4a54951ccc3ec8f9892535a15a31403ea90,
0x4e5159986b000e63c99e619b56b5492e1393790aa5e96a7d239240035181330ef6dd25998b800031,
0x6d0eea8c95001281ae8ba628d490cea669051d1ea4a93a524967c95748110ba058e54f258fb3e4d6,
0x195c43f18ea5c003b915631b399a96001be691bb7019b5d5bc045d29dc2b8a6490019022996a91cd,
0xa669003a91a7c00255274ce91a42973b915a598ca6a8ba349500196a3194861251886f8e69a00098,
0x735b43baa3a88004a69f659cda6aa46d0eea8e9a00127a4697a40ee3e58c3529a3be9a0028ba628d,
0x28b488cea3690a448a618d4604ca3bdb848e9ca6800925902569a33527a8a8ba7cce9240065aa4,
0x8e4eb53c2b2fcfb83cc26e208801721ac0035181334eb3bdb84a547a448fa421fa3149494fb30a9f,
0x924e63caa1631b16cd90678faa6aa46512784697191df071d2a7d15a5933a4690a31258ec6f16438,
0x642913e8e7a4064265df631946c5b3a323989e1153c381d41c739d23ee080202b9324330a490006b,
0xba4f8e54f06000999b384c9123c5e424fd438eb48d4f620701de3998a0225d724ac8f001274a133,
0x5024c3ee43308180017c4ad3d6757f5004e23c00924186418a785396ca9b3394723e4c0200773811,
0x4c4d1198000c5987501823db2640fa39db8652a46323d6c5b377d2784466071ce74a398ac0853c2b,
0x661d46581868dbb23d9d4f5b96f62750011749758edc1972770ac99910180028b4911b4884e8ed25,
0x16611864789c81905e3a1ac006218698a1151c7974529338aa50cfb1ac003f5712a8660006b68066,
0x631b16cc6b49d332609951e918e662a414f0968c3ecaa4963b16c381d5375c17388e00048c26f0ef,
0x264c924004f9355f971001d17507c43800609834f89700163575603d88f0001905e3a1e0003e8e7,
0x32d2a730f68259c2d5bf3b18b2d4005e97d4a992001375c57a4a97e4e1927ea5a6717e0001173808,
0x7126b09d9c000fb44d4f2663962c005c9734dd80000100add23b0009257e1d5b36493e4c97b55580,
0x8e6003b1bc0dcb500142539cd745d48e62a890091bd3f5fa721ca1207c176f17e000fc7215196800,
0x64147a4697a428c62e5a639c27119c23c662a96a496628ec5b2d5a7789512d40025d805f8b51bcc2,
0x906011c2170014e5a62a9894051cce62c006418a70d42521d485c7d1f40069de25457e001274a133,
0x62c004e4aa67217502238a96f094ec6f27b5d617000ce51e625a8243ae398a8266cd3f9e8279ed75,
0x670665aa6251d29338aa500fb8507d00142521d143a12021e23f1136218b4ad7285d8e1c9c489025,
0x3e8e75463d77d27528b5001c3640fa39dc87263d77d8e7126b1996a1ac6b000b51f58b70dc863988,
0x4dd515c0f188d3f9040062cf15114a739df0402e6f0278e5759ed4f2a8fb85c004fd6f88d8b00190,
0x138005f951628f14253f53e23852395c0ce48c2e26dce5246f97808874ef165b50480d8bc9b0012b,
0x7958a4fd4f09dc488e148e570339230b8287384e5246f02054874ef868596d4ac0bcfd978bc04a2f,
0x54d16a017b13800a1e8896953644c86ea720013e4d17b9680033a4051d7099e3a05e40000fa3c509,
0x6e4277118a8e454290e753d863ee1c2aa40502238ad7094c1799d469c963574f63e1977c18d72941,
0x751969059d4f5b94fc11738f15106b0007d1acb54a1399061726c4e43944529ce77de1040110b9bc,
0x651469a10b73e1565df06358772a6f5055b54d169f9491f4006bdee535e77b1ef4755f6a84e06198,
0x85819854f31066965c7e3850c9fc8e104005114a739d177de189410045bc6e435628a2674e73c986,
0x49d2b9c9635748f709c73d8f81f4fa3c58a785464fd4b4f4ce39945739d16199489410085bc50e1d,
0x914b50014274408514f05d93766e248fd4f26c001054c3c4f2511ce89410045bc6e4a36753710400,
0x6f1762d5ce7452d01e37431635743a3e1023855b0028796a883212a4d97b43000021458dc1d0246f,
0x28ca2674f993a5b5313f01d2d49e3750d0c58d5d0e8f8408e14b4003c54c4fd279453d53cf396677,
0x4b4006f226041ce0209b0009b1052d4ad37531766f0f1041ce510410015b511ce74625040116f1b9,
0x8c1e9dd3e4ca79554cb6149783897000331ca7b4a02362a6a7896956c003c4f2511ce894116e4a4,
0x745d48914451409278f53381d52ddf7855b84948524174a1e33cd8e709c45a46f23cb29aa648c192,
0x5a8410004406669622749f56a89800511450f0ce52de11118a519e23f10560a170014c4b542539cd,
0x519e19a1cf61e137c19725c00105377ec9749e7258d5d23cf685dd1895424b546898519a1889f66d,
0x221ce7462533c1111db95095e204e71fc970d03677dfe52c9d3393b50cc13cc97001b3631e0a214a,
0x17000675984ecc192cf350e26002172209733df8531f800217200f17454285c005788178a1700144,
0x5788139c7f899d5171433ccc14ec9d7f8346cd8c880328c8070ea37408e1170003394b77de106c5c,
0x230cf4ec003e942745d45143c65cce449f052de162492a209200144221ce7462533c1111db95093f,
0x71cf63e1f81713b3e8fc509d1751450f08065cce4493f7c14b7858f92989526888493a2ac4100081,
0x7503c201980251245d3f37e2a4554f2164f37c00535ee7c9f35496d26d761068530e8658d5d23dc2,
0x8ae23445975c1f0634e5661fd639e0529466226837c0075515638e14f123394e50021744cfa509d1,
0x23d469a1889f66d5a8e50028530d635748f709c73d8f84ecdf51088739d133d1811c2e5093f57983,
0x5094a77c27710e5674f29153f51a728ae6858d5d3d8f865df06358772a6e9bd50394007ec6b9c8f2,
0x11212a48190952999caa60c003e90939990851283398a619498751200151511ce745274ac110b9b9,
0x62d8374d42761d17522a768095382e91583001125099b8a94f538ec6f0fb94e3fa4d27a314652290,
0x6457b7e825001635743c3d8f84159764df04140066e2453825712720908f974250013f88d704dd3d,
0x751983e6a3095da0ba399414e0940041687095274a190a5c250014862288a26120952b4dd71a29a1,
0x9781c6d40d62400509d1021453c1d753e2466c9f4dd83001af7b84179dec7bd833d4f1509d8735d1,
0xa42924a467624578083263e6873c1686867000210661a9a41663c000cc3271032001e17907e27216,
0x515ce7442150e153cc7e0940074e515bd4f8a0f3966776f0b5739d1894119f1b901ca39168c8de52,
0x4f99119c00095527b14d105f27cd833e8f14fd4ca4d274ad464f4e66519a19c446298652de4858ce,
0x64f39aa692dc63622139f48fa1e8819c7e4f934599683e0f436c1900153644c86e87e00197385fa,
0x7b1f353419001af1ac41448210015252dec3394d1054c515ce745f27912b89410085bc50c682d9c4,
0x53d498921227c334dc9e1c928628443f14656e7b9e023084003e8f16413f4a1395198a7842154819,
0xa24724ad375c68a54d915adbf6ad971c8009c87ea293e5ec7200152515ec3394d1054b785f275cf0,
0x49d28539908aa974fcf906400522121c88f7089e4fd468a94e092629b588090003d50527800a1e88,
0x6152a730fe66421001ee1ad4d7b1ef3e69708400095fb06542745d402009085af1ac4179dec7bc24,
0x188338902400021549ec535f27cd6d9088f26c375d9371d0f9674a01d5b369e02631924f9325ed55,
0x671f21ad1325696198ee455a74958c6ccc22fd808ec38800210014d59df269db65b5946598c26e18,
0x8483318800659d475d98524f9848ad0940069db66518c6c61187859090000842479dec7bd1d54a97,
0x32d553901281a0e5d0210013714072809825e9265d2753a5991c8004f9324d4c91c80075d4f52624,
0x6bdd05494b7b1df535f27ccb223c245a5679aa630a42326e790dc3516e25095c91c9925c93e4ca00,
0x6c9691c80070d90639c49d9a752d694a66a2c8239ac25001274a133a4590a40fa3f28c639c271021,
0x766157405e27800659d1021453c1d753e2427d9b4dc95000257619674408514f0338627114b63a63,
0x7905f2780052ddf7858a3e8e765186a9139279676c9a0679b56ddad2d1494289e000f240d0e66143,
0x95907209e000952792933945739d189410045bc6e54328d033cd3759d9d6d2a4815b22dd9e6d50d,
0x721a762169095ee1ad4d7b1ef47662a5d47a592909400549ec534257c825001af549ec535f2279c3,
0x398f23cd9461aa459e056c8b71a50d6289497a161e80a8bc6b001ee535e77b1ef474180600070d90,
0x281673c9033010e909432b4006c9a0679b56ddad2d149428a00012933945739d1040116e59650d9d,
0x9e09418549ec535f25b49b5d9371ad4b77de1628ad6599b746245154f8fc25000fa39d86a9139,
0x61aa4669392c8a0710958160d045ce5d4083c09e000380d202254006589566d6d8909b53d768fc6b,
0x6f1b96594328d9d398f3a919a814952ddc24348f6290c7909e0014ba49df7869062a8c9099d1ace7,
0x23d9c1990c5a97098a2351d40338ad0009e6bc1827800549ec535f27cc9e4a4ce515ce7462504011,
0x1cca861a2584479320004a4ce2c9df5166b89423146782d8005b50c26d762d4006bdee535e77b1ef,
0x408540013e4d0cb5556881a3532c005f5914d9ba554e1000f93b96f6198c8e84f0ce19324003e8e7,
0xdc35324541d5b384d8c1f27808e791aa00034600490180c592ea1c8d94932d7d6452a6e96655541,
0x7b14d7c9f323e87a20b52d94ba49df78663a40b2a3125908c8151ce894106f03509400020f05d462,
0x4d1145a16636cf418800a4949a40f3a327c15000096934ac9e70d90721a772588639c2711722b552,
0x711f27ce939a18873d0b84c54339433cd0d1a26a18c6258d5d23cf834a7d1f46200287a207e19d3e,
0x19d52189ec89537534a37c862001af105e77b1ef39467001527b0c84b6255354c4e5460d835288a4,
0x8bc69000e02de051f4003e8e7374d5814e82dc750002506544529ce745df78410045bc6e542628e7,
0x3747e00129338cd515ce745c30401150d963cc756287d7917c6c9a03c8e6250696199497a161e80a,
0xfa1f8943c9676c8cc7401d5b49b1f800660dd681d96c97c25000515ce74625045b950c363ce05,
0x5990f3d10436c9e0019666e3f8914f250001a54b77de16287e65a33745d459d7c5159875cf93607e,
0x98cbf278540021c6b50b0685e98e02765728406a279635748f708f8254408146a00287a20e14d168,
0x5748f708f8256050444073a2c0201a00149151ce3cce89485e18215026050e09570a0223d7205a10,
0x329e167523628cc6c8943e8e73c8dc619943559a5bc54871ad42c6a06a635b56a809728409e0b163,
0x668751f4380d89562a029ae1d859e408c7a9aa5e5a80a9ce2f0580d6d6526796f6c81a000ce9094b,
0xa919639840001c31fa934ac1a5168c739d189690040116f1b96594328e92674f2398f34a60561994,
0x23cb2a1e88385345a1663d0f636cb04e040000ce515ce744116e45467440100007218e710b615000,
0x640401a54b9daa439db63b57c6207206800a4d2b1014ba48ca77e903228c251c869d88639c271263,
0x181493a054002830c41a6a5bb100117380851409750f090996a799d75575068006e5c0674400001a,
0xa628d33a42a669052de147a9262805a4e943e8e79d8dc3558646cf959c5448ccaa541a000cc6e1ad,
0x66c9474684021d73c1761a8003e8e73c8d559db80886087ce8524690001a558cea2d540680006a8b,
0x8f40600069659d10200659d7c3e5d736006001b66e18c651b386c3881006034128bc060019d1a596,
0x8d9ad1c9825ea354a80d001324d6355b8e4239021c8003687c3ccfa35c6a0006a01998751963e8e7,
0x8c9b9e4350dc5b89408035725d6003e42f1aa2c0180082060034120be038b06a1a4d73cce830459,
0x1a8ba34060028c90925340066ee9e68d755b09b0180064006721a77258e5a5c2711679aa6323c29,
0xbc00549e87b089535f206800a2e8d034007a9aa549ec535f27cc1a49d28560cd4a54ba45df78690,
0x710270a66a1a400674726d824631b16cd70678368e86966c69001675b0f91c8006a4401a80022e49,
0x6586a3e9901a4007c9f91a44c0bde87ac6457e6c765981c9a4640241a4006e46a64069721a763969,
0x6387d00089595e874064129bc3e8a36588675c75000d14946922565129e86f06428e6c219d675c4c,
0x6d98c651b16ce11678380d9b8812250480890c4816460748ef3a076114248e15f1f80019027710fc,
0x190279b1f922469001e89a8890a5f922c001d5f27e47d7a02f6e47e59d6c3dd8e5a5c49a8291f800,
0x6a5bb1004c76598691be5b0400007d3e8fc6a5962add784949238001a5bb6407e721a7639697108b,
0x39ccc3549882c4a0b5d23bc0f0ac4c37630814281a40049d281a5e77b1ef7d95f19027711d023990,
0x7e54755c2771268110e7620d5261863bceb3dcdd59db7150af4948e001e77bdf657c2751d5774044,
0x621a774169129bc990531a40070c6923889595d03304a6f1b228d67219d675d963e8f237469001f2,
0x7a1ec9d8890bdb91f9f251d579a04439d88354ef3acdd1420583038100001a47d191ef7e4fc1f965,
0xda000c00468ce0688e002336c8fa11dce0f46900006a381aa311a4854b77de1100ca6ed2b62869,
0x9a02217e7787e03079cd74807122432b4007a9aa549ec1a54d7cc8f4edc727800578cf25000691a3,
0x4e83f000c43143f4603f001eb1a4892edf22b545310c5501ce460100fa2f2b4002382f52d4778638,
0x6d4ad5748f10839709c73e0f604c124edb92ba038bc690e0950d0bd0f99a832550fc8e52e6162187,
0x108004620734dd0090ef2d024001c271d8e04db90e0950d19a830130009e69a336c9a0398f26dd9e,
0x53424000897c824514c4315ce4601110a38090002382f52ddf8e04243c2420ce23e82400088214fa,
0x2b400310c54609e001ea7cd4d0fc0000c3f641a76d98c6c5b3679b804c8f581e77acf63a4247a9f3,
0xfc892782f8e0b474048739d20f43c115d70ec3a420240017981cb4001ac705be680ae0018e585c2,
0x5e5e77ad4d2d2850c68b0352e95d1aa3d6751e913dd61622602d40058d772d0b4000245909479deb,
0xa3e9952e91478b67ad5e3dd61622612d800225f251e6811188388f74b95e79d672d8006bdee5955f,
0x68b6a0c31251eba148958d772d024279d00bc48739d28e1440f04575c3b0e9082d000a2c0da611a,
0x6d4ee8899e0ec0038956565e33e4f1661d45083b001d0121ce749440f04575c3b0e9080e800590b5,
0x4f197635f02d400225f22791a0bd4b0ee077403a121ce8e144020cf0e48f10dc78de2f4ee1766012,
0x510b5001f257d59209d0461e6318b6305ce510fa2d5d8768b500115765982d8003f0fa63942761d4,
0x5748f709c73e0f64ecb551554279d12354250d0d0ec00484b5595d0129bc28c8675dd6508c1738fa
]

private def ch_5_1 : List Nat := [
0x8bdd90e5983c83900145311547454250d16655417156071c8c3e90d221eb234827c89e0003b7accf,
0xe4007c9f957c8251dd010c7b0e5e27995c0e400510fa509d465c7b9bdf061c7b001ce7442d30542,
0x57dc73e0f67408c1edce1207b001e87ad5d23dc73e0f69848c0e48d594e37404a6f0a3219d743542,
0xa0c31a156330c240ec3e2791a4854b0e4890bdf251e681ee381083a231c75e160589100e4005748f,
0xec000e9e8224887c84451c3a001515f8443e94651c85539f28a56566dd0489a067dd241cc10e800,
0xfa0e8d51503a0012e191302803a001564b83a0ede85444451df206c1b000890a9f23dd4762268,
0x43458832026681b001e87ac3b7c95f7403a1b0460e800595d0129bc28c86758c17483a76c871183b,
0xa611a4868fa654b77de1a451e6281b69db66183a2242f6e5f251e681118873c8838a1c4bd1152450,
0xedb26e061a70f9925b946c3e001a0679b54569c0ec00495312a99e6d4fb6b5490e80006839a2c0d,
0x3b9861083b0e83e001a76d9861089a0f8880f8003292231d9e6c5b5494a76b4aa3a149108004b83a,
0x440420028b0369846921a3e9951e9147a5f08c3e5582a4b92f544f10f8000f98a6425e491a6231a0,
0x1274a15153065710f53c4962ad4284a3c524460028558cc35e207221170f1d1508fa231c758960,
0x675d51ec00151d33c5096294c4fd498752b6193d3987b0006c509d8745d4768096602e9364553054,
0x2d071bc6d603148bc9a4fd16c1c00151529e17a58a208001ed445454a739d17852b045b95098a,
0x494aa3f4ac848520b41190e3801c87001ce748088de430240f8e0520001c739d2020458de380241c,
0x52682874aa618fd3a962622601ec001187b209fc6412f62844794f1424277114c4fd494ae288741c,
0x5f8fa3e598751421180021c7b49d285454c640f13e5f1509d46607b0007b209fd6412f629e542427,
0x9a02d045b950a38675d539c07455886199a90d11a71b55cd62031fe21c003e8541500049c465454c,
0xa0544529ce77de14bcaa9a0116e427710e749588a0860444a86cc5b1b8870005451151529ce7452b,
0x5114a739e1160aa4be680b4116f1b9494e7289cf181b561a3a2e61c05a218001e2580021d7e789fd,
0x529ce745e14ae680b4116f1b95099d289cf754e78e98666a1c5241643602160460017e78a817a52b,
0xb4116f1b9509756763839d15914076199a622434469c6d5735880c7f80c0007b118872585451151,
0x16c6e030003e9fc240540000c3e942735d4a8d983e4724fd2b8b59b0300051151529ce7452b9a02e,
0x134000305451151529ce745df7852ba05e99a02d045bc6e54209dc45d4aa620e7a0925444a86cc60,
0x4bd8a3c5095313f5252b8a21d6184d5d41c6f0520b41c000ea3fd885c84d98201809620dcfda08aa,
0x148000b8119145b0018a61a1d150005b12b5d5bc0b67773a310214466e2e3c53f13400209fc11190,
0x30005086c745d402598934724fd2b8b59b16c003c5095313f5252b4f4ee4545416dd21484513238,
0x8923c02598526387f2129ddbc639c40cc0c0000c0704d16c5251151529ce7852b0b8116e58a9159d,
0x37ce50640c0016557de77ad4d7ddf94692151d7097c2310846031274a1671c9513d4f15094e745d4,
0x7000239af7b8330cc00468ce535e757c3300158544f15094e56a3c07000031ea6a94d79dec7bd1d,
0x750098e0853e598789e07b59014800200cf74488508f1134007b9f2548897a846001580714c565f6,
0x930da154eb3f51084ce0309b55806e884599801e8701e001e07c58e20000708665887b000f1509d1,
0x56547135e797c3f534b4484396bd655e1f914888511ce744f73e42d11c116e5428e00790c7b20198,
0x780056547535ea7dd4b570893c6700bd42569d475e3c6615f538f98e127214460001c49e8558c46,
0xe5af7b9f557c1c001527a8b40e4390001e7b0467b9f2570897cc06a144d23dc72053f3e94256a4a,
0x1e782336c8693c5a031cd66d1b7494fd350af3bc460018e640fc07800550335581e7a1eb07127,
0xc01e11a336c9a61a4f1680d66d0fb151490f4002203d738476c98e640ed3dc30721b8631b304c30,
0x7a9f5535e723dc271d3b118031a430078390009459046000c5594b457de77ac3300d4d51df997c7b,
0x3c4f56ed2b6387270d9875196154007a94d061ef70da96401e3f1e26706661052002850e5af7b83d,
0x1496557e8e79e8c53433485f951e5f1ec5500c1e4a2336c9c33c4fa680d66d0fb15149148006057f,
0xf73e58e681b22000049d2826061638f71b800a91866c9a03319e6d4f2495ad350aa524e815400,
0xa314d0cd217e54797c7b1b8ca4ac9815455001ea06018001c369d9020000200618cdb2155a039855,
0xcd217e5475fe5f4ac981c8f768198265848fa273f4aa380a6496083088100003200185955fa39e7,
0x7d55f2380070da9640807218e6106621c007bd4d7a9f9594820019c19866000185955fa39e7a314d,
0x1a066215245e19a022620208402000190a90e7148000e4406bdee20887238521548160439001eb,
0x8e0fd9244c2a92520400454553f5112a97249602131b92985500173806020de0d0e0af6e52513055,
0x84e49131252a8af3f455000e66518666a161540a1e9758b80a000e76518666820155756f2019dd73,
0x20460820550016c4ad9d5d5bd1e800622655a4264ae2767426001674ac81629e19780a67598245b9,
0x90d969dceca86446749989c550006e1b052154f2681981e8f7622689809158a133f4262a98a16125,
0x924266cc4c29d25024006ec6a046497384c025d497196682a102400155bb1a811925ce13008025d4,
0x1a0661d46c996078521b80a000550241e4a06c3e8f14258a59d499792b1500a6607a675b93a8ff,
0x485f751d700e65f08c7b02403029b4099281b81e024001b2a4619b2679b56b5493ed0a2a8c249426,
0x6ce8c494bf1be3b8e43853e003ecc20600057d6279c66535f7028000616557e8e79c0d0c68c53433,
0x5356d79dec21c666016a0628b03433a41474b26262009002830c462139274cd6ca44ee45696a418c,
0x7218e621c449d6922c27191ef9c167060005494d7b00a001af2088e025c36a590201c8639c2029ea,
0x219d675cc1739968d82649d28640750dc006220a628ed1e50d6188d082043c96f0980070da964080,
0x59c89129eb6f12b10ca35bc868d9d63044e001274a0640783900027209f974089129eb6f0430dc35,
0x6f54973e1c154003044c6e63681436154002244a7adbc10ca3219d6434c1738588d826098007bdf9,
0x1d0138261999a154437ac2f6e605254260012b2620d445151404c6e60c0e0660016f154b642975,
0x66a028e816080000ddc40e557620521118a3b586650203c8265955f79deb59c2f6e52b8159a25426,
0x73c20640371c87e67420001274ad57320370012855d881118a3b58665020870f21ca054ac380d96f,
0x7ad5f7404c765986f9756f04a7e42d5b1d203c2b8a64466c20000890bc26000267a1ec225f90bdb9,
0x6c5b349e111d5f91f5e87b02f6e47e6743866a02255c4140653ad15164764942b000206ec6a099e8,
0xadb69a2a451d277c8750ac004a1b28cd8a680e66199e6d4a06b5255246043437001906daa46518c,
0x16060235b56680b7fc4e001470826808000594891d5d049c4a6f05228d96219d70dc0000c800dd90,
0x154008d4f64a96614800081f27d965225eb7404a6f0a3219d675cc16590359d274ad8a5bd0d39e36,
0x622889a2645a52ba057208c149e61c2fc4f8e8558d4524a9663d0db2c15040a0916814001825a134,
0x9a018050007c9f659489234b27a1eb7402723c4a6f28728c53219d64345e305d2051279b06405000,
0x9a2020583286818000400ac146a5bb081f2595d0129bc2b97505000139c3641c87258e709c405147,
0x594897a1d0129bc28c86759d71784c305b973942511033ea4759d6f5d59d49e458e8ee518570a19a,
0x305b9674a53e6365bc2300165225eb74043129bc28c86759d7305ce50a36510f191d6f080007c9f6,
0xad5f10c280a0007ac2f6e638676776f0e65d59a808505c9110ac0008c7a3c96f4fe280a0002d84c,
0x544a59205f679b5138006594e751981c8f98a93f0ac0015c286599b735d4a8d983e56f4fe2d0a000,
0xa12b5b04e6819813dd99315f7ac48021ce0a000130c16e5ce295449204f000723b9157b04c305b9,
0x3e51579dec4fc4c305b9739d210d51938a503e478bc0803c006819813dd99315f7ac48021ce13800,
0xbe389de4301c08744070002849d6c0ac0f13998675b90984c7add957c28000723e58b1380013872,
0x1156f10e3108c0057d7079deb1c848739275105b3e82f00198675b90984c7add957c26001d057deb,
0x7e4070a0234ad6c0ac0f03c000982f08c48305e84542d6f17508c00739d2510fa6599ba8dd73e423,
0x8dce120c17a23e0b818001443ea0a6412808c001c9157b0c173827545c48283906000061479a020,
0x51c1849d2b7182608dce3c8487ad3f5bc438a01800018225e8544444a1900dc18001f95b02b06198,
0x22420129bc28c86759d7305ce508230600074007594070000f09818740075940f001f23648909800,
0x1127049d28531ec6407d098007a1eb09dc457c397198a08dce39cc1619d63bd492e9b56b42000165,
0x66028001ce511d3769d80ac006b9e951151739e8120280000f061f9099e97f56c060000804873944,
0x7e420121ce5102311142751274a1986407d079ec7114c194f9080000a02b120c17a1eb0b95f8f9de,
0xc68c070334854b51ddf784070602808df90802601c0059489129bc28c86759d7305ce5082308c00,
0x7c81c0cd215948952ddf785d03644a6f0a3219d675cc173942511dd7d00f01c002d01b06000a380d,
0x18e0302c0f7f88f05968598f63d10436c0b001344a97d05800058328680f0001a0628e01c0d0c68c,
0x2913f530ee49c9d18946529df7865b756459a0360d4736cdc473e7c5bd3950e282a6523a09c9a82c,
0x4c41d6f04903c000180ba2c0da62994781502c00a0c3106544739d189411041b96f14228d374b4a2,
0x478565908803c163c41b789e36280f0011b41cc1739d20219f961244881e7107406c000a89305800,
0x74c07000f3779987524b50c1600092511ce894106f0a31709704000a2c0da603390a9952ea077de1,
0x29ec7c9f302c0fa0c31070411184d4fe85a196330d5d23dc271cf83d93b041b00ac16305dc76047,
0xa3a8c0cd2152ddf78414040007a9aa045ce51408908f0a797503c00a156330c2402c0001dea549aa,
0x710f20e0341ae0c05000639697126a98cb10a5cf3e49b2cc3584e251f014000036ec6a03c0f0001a,
0x6c5b38459e0d9b889422020f007459180e853d498d21f66c9f4dc0b00167051c83b4f76323d6ccb1,
0x2830c40b100107a9526a80a7b1f203c2549d284ce910859052ddf78690a3242050806d98c6523d,
0x7c8059d8de908e73018659c0f051ad1814943406001b56e19e050006f09b1b410001d00756d26c0f,
0x83c83058006418a4701a00014088604354987e1c618160028ea41ea01a91a49526a80a7b18aa4e94,
0x28646014000580547119631b16cd9e0e0134899a66c95809c49c4b21d0f91fc617fe79048a12fe32,
0x3a14987e1c618050000547119631b3340cd0e0134899a66c95809c4a10743cce83e4d5184fc9e483,
0x549aa029ec7c9f39080f0401a015649595e46cf712cad9511c014006d9a746c1408860058053e8d5,
0x1a76999002c007a9f757cb479c3e028005956d7a8060000ba2c0da6033a654b77de147806061ea,
0x3ed4f0400003d900500e466973e4d43bc6f30a393ed4f038006180ea70f23bcd403800471243300f,
0x40008ed1b6d00e04190471246dd30618549983b5264942a4f2140e000142291c466974546f30a39,
0x6dcb8679866d6663e4f26b6492154993c1300131681b4679b16311c6dd869983a3be496e59c1c095,
0x94c130012390c7704a000400003d7f48c0f0000b039234941004d1c464cd0380032922481a0335b4,
0x72d695a827480fd3ad7203d302aa7a14447739d20201004e1c165b580c12020005241f6f07805d70,
0x79c3f03800a2c0da6033a65470294d79dec57c0e59256578f7584ad71d1c491886805d2fa689a662,
0x7dc3d5e207221170f1ce7441165a383e909231c721160440080008f709c70c13b0786903c002d046,
0x6a29d010056bdee0248e208060200303a8b0369847a9900c00022830c68558cc30380b03de75343f,
0x2214a3de6862008001649595e3dcad471244c188682689894a5a8fd2aa7b9e8270140000402689a5,
0x41808000096417e789190a80802400471300a808795e23d427069889896a3f4682aa5e9ec8c02400,
0x7b0050240847119641513f0fa079c24014e20d9b8a4050002a020443c4f55211f401886426949071,
0x535e77b0df0180000402689a56a29d0100301daf7b88e20806a2c0da6033a6547478150294da81e7,
0xa0c310700ca3006a39ea064670040000402689a56a29d0100301daf7b88e20806016830c41c109ea,
0x1009a2695a8a740400c076bdee23805
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 733 63 0x400000000000368000000000b6ff000000000005f60100000100000021000001000004000008448446400008006600000000000000000200000000400040063015c8000243200020000000000000000000a000200008200000000c8001000100088000180800100100100180000000009008008010001111010810034a0322450040b2441f8000000000000000000000000000001100000001000000100000000000000000000000000000020000000d0022000a702c00000000000000000000000000000008c0000800000008000000000000008c0c0040080008000086002000240820000a64406479b660400000048449204004104010212325b30000000040c080093888000000000400604813800000000200020289224300ed008a01140000000004888c8ccc800040041333332008b28b2cb777773777028820a289766666676000001024800100a2c1248208228363667ee0008808012480590590490082114410480033199b1b1bb10000000000000000008000000000000000000000000000000000000000000000000000200000000820000000008000000000a08828a2082082c82a828b28b406070066445675264644066660020622222220044224010000666266622603000022246220224066240204622422067004104766242240666266011630320ffaf0ff2bf9f7df759b
      ((0, Nat.shiftLeft 1 133) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 132 (fun hT_132_0 => (split_var 129 (fun hT_129_0 => (split_var 128 (fun hT_128_0 => checkRef_sound leaf_0_ok a hT_128_0) (fun hF_128_1 => checkRef_sound leaf_1_ok a hF_128_1) hT_129_0)) (fun hF_129_2 => (split_var 130 (fun hT_130_2 => checkRef_sound leaf_2_ok a hT_130_2) (fun hF_130_3 => checkRef_sound leaf_3_ok a hF_130_3) hF_129_2)) hT_132_0)) (fun hF_132_4 => (split_var 133 (fun hT_133_4 => checkRef_sound leaf_4_ok a hT_133_4) (fun hF_133_5 => checkRef_sound leaf_5_ok a hF_133_5) hF_132_4)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
