import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((746529, 5, 38, 26, 73), [(126, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x1f8851aa66e1c849fe0ca1fc4cf8761e78304e4f2810f83f5044e0016d5b93c4f000769ea8a313,
0xc5c000ec84831037a316000130460cb6c34c5400be8d8bd0d7139dd8c5da4f04e0024300dff6ab14,
0x8220c0f31b001705c52cc68000471707f19001cd7290171de18071800241b6c3a1d20845b1587c7a,
0xc74000781fa66a602f18888320e624b91a7441a529208a7878c7000c5a1c88b19a99cd7290171de8,
0xc6f1c5331b000fb3f47a891a7c7800c7241c5e1c0e71d781e581f1c00011c5f17002db9f41109a5b,
0x20597413974008725b0c8398927d69c26915106943900241c5e1cc7439c5c00781e581f1c00146,
0x106441a7890321ea222ca02822881aca667a7d42914149ab43a5d0a428a6d7984e75705e195f1d,
0xc7c0052688c745267907451796ae757a1e18131d00245a7878326028211609c7a87e7d04e0c0d078,
0x88a5d2ca02820291aca6a6e7dc6dee7994c0e400c6f1dc7dca735c74071b002376790a451796ae17,
0x851aac6c007d9aa85218776315b56e76b1a8a71ec73170781f9229902c391e1a54191069e240c87a,
0x851aa68a48849fe6771342581001815ff1d8b56f4f17f001705c5724f71d003141394e544397b5f8,
0x6a9ff139ed776310e5da54de5c72023ecfd0f20569e241a439000037d9ed00c00849fe7b71d001f8,
0x45cd1eedb54a1707a485d99d4a10e144aea031b0014c579f17d800bdef2be17ebcd7fc6d81c7403,
0xc72023f43c8160c69e1e891980c8690ce1c88b073ecb27894e7d9ee7a0f940df47ae2e349644783a,
0xc8000c2f1f531f1c3964c3f1f001f25912b471767a20c8683c821c7c7c00c74036a9ff7b61852de5,
0x8303c226028226071c1487ed60a40ea0a8509e4569b1f001f1471e18060782c6c0a6249d82528257,
0x906db0c31f00307c271f7b94c7c5e68096459479c7c0079de0813210031f51952c814c7c92b471e8,
0x6885b9222e675ea42723001ee7994cc88005154868a48675097a9e28bb21c7d9b872216610d16c48,
0xb6f22c8f25c91f378558c8c003e724c9000654a4b7f25001097a9f48b9564ac1faf57667a0ac9000,
0x892580a65dc98005254c560e5c900066e1c884322da1f66100461e7c8604830b40f01480a089588f,
0x1f2471e878604c9c0079f218120c0f08880b24c35e1c2d03519521ddab87222c622c2250120073,
0x710148461a00324c3727c2d4654a59964003e51c7d328001e180604965c70d00f8b2db6ac1fb2259,
0x2208980a0871c6cb5a760a40ea0a8509e4569a1a00327785f181e0b4ad650a61fc81465d99e86a7a,
0xc99f17d30d3f30b2e9467f8005951e315c43fa2c6af2600326ca25978a1a5254c7c9e88312b5943c,
0x851aa849fe85b1fc8f075470968a48675097aa2e869eec8a0281d4c0f0338160c891e179c2f888b6,
0x46dbc2c002e901478b3888b6868005230d849462e8fc405f42ce22478b685800c2b0b84800c6df8,
0x6ada83fb1f001011405b07d0da74ada00524a19e5da11c6c00b6ee30445095050000c018e9b9501f,
0x4347289033a6c1fb6ee30444f9504f0017c31e41c9800478b628058872220e31bc6c007106a8922c,
0xa6c1fb6ee30481d94b0b1e40086946c297813d759129d07f1b0031b1671f59476198c2872220e326,
0x54a6c5f59e4a00800307c2616789f1c6d4556f0f5e0bac38fc4051e848b3888a0161520ca241e4c0,
0x24400515485e1f156cba4051e2ce1b888a00ca1f890949489104adb16c1fa7575435988d808a2da8,
0x8809a5d9e2468078cfc7131f84cadbe6fabeefd611855d13b85800bc96e5f96dc68ad000ad2be22,
0x84d8685a160005b07e34a74ad5d6f9beafbbf5845d17b49b1a00241912db5d41203c484363403653,
0x708faca40055d545a4dcc6c005e31a90644b6d750480f1210d8d0910365308a8078cfc710bac7d46,
0xbe653be82202697ca5545a71b614dc6bde297d478ee80715cb2be223fdc83fc003698c3b54aaa1be,
0x6215d52908615f0510b83ea956fa49909a96bc00551696154700241b6c1203c4895a3412cad0340c,
0x2b57e5b6343451fae59e9229d68d79aaab302daf0016c5ad1f47c006219041697002f9be9473698c,
0x529c25d144b10b83fc00bc96e5f96d47d1f000b68709487cca0ceae328007131f8b2135f5afbc96e,
0x679af0021a55b0ac20ff07cca479c4c7daf8b213af57d6792841ed35e51fbe547be98c640da45505,
0x489b867e3b020006be44b6c1203c4895a3412cadbe6faca5545d18549929574d36bc0007d7daf507,
0x64a41912dbb8e340480f684ad036563faf994eae12ca13b2fa0881d4032995091552805d18508e1e,
0x200052df61e4007aa288b83a1e408c8e36858ff7d0fc710bac7e2c51a13acc5902cc26bd8a41d7d,
0x404e82cce7866717047c951000a21f250ff001c4c7e133b0005f58e62907284001e5e77b4f840808,
0x8b8ad1fa7c78cfc7131fad61a0018ca5e16000ec4051e2cc7c10e5f6bc002507a87d22000a13b0fc,
0x8b2b56841fba69b1ca240ce3b000ff6bd7d85947868cd07d1e401c4c7c72892cc0cd79a6cff00229,
0x1f21a001af5f57641d0e5e63b478cd86af951efa63190369054554a5d1c2512ac381c2001c4c7c59,
0x404ff0030a3ff07c24ff0004bc21223fe4b70a1a7131f3b17d63acc3fc003f101638e82cce79c500,
0x9b1a88ec00519562e8e23f1015498e2ce1b66611708006a876872228ca000e0c231e413fd462e8b3,
0x2b6f951efa369ad5754a8a9d26b400336168a62e51c7e2b67caf400845a38ec3288a712ce7100224,
0x2a47a8906f0c42fb90310029e1be7cca86f00307c270900043655ad0ea80b7c2204a53ca8008a6d2,
0x8b1a33fad5686e35f46f03245ad5a5336000c4008a6d43346f000fc78ebd8024c696409157d5d938,
0x845019c63b51832888b31bc0070b0ac24313b2714043100031638a162a4c41d920c4000c5c4c7c59,
0xcb4005d1855ed27cb00088ae40c32b0017d64a4c9c400519562e8e2405522ce1b6e9998b1c2000ec,
0x41d79b169f07f2d6b4310024c334742f229b6c0cae80d01a53cb80007e292b6f9beb2c551933695d,
0x2f9beafbbf584615693fc0051643218ff409139387c330318c9a5902451bdc2c2976c2443cb97d,
0xbf1bccc4003fef25fb2f8a5ad5c57078cfc712d35b16b493300003a122dbcbc008a62e2b47e9f1ad,
0xccd91a59a86ae24aa8320a222706540e33400115b01cbccc005a55a574e3cc80061591636fd456c0,
0x91d135e0c7cc30759709c7f11848fc4070dc39e3c43340e8cd13c4f002298b9ad030cfcc98563544,
0x4e4e36214aaf1d24e4007b2bc6522a128854e539001cb75dd2ba14a7b04a4e5ec00241911755d909,
0x8a438a580c6a1ab892d50c828871c195139bc8ad5c57e5c2985b16b49058002f9cc985636fd512fc,
0x68a5016195b68a946198682dc13c00c1d65c271fc46123f1014e30dc3979160a9c429dcaeda2601f,
0xc0ad8c6e19f00d2602ea6c4f0020091d985d640bb1a50c250160002184f5f57c802475d640921a5,
0x84e196ad940014856cdd4e4006184f5215bc3cbac38fc4061278d792ce1b88b093fc585f32f90629,
0x845018ec320a2220e0b34e486651ec17a485d647424d18b8cf13c00409131f1759206f7b000951c1,
0x20c001d883b39782be9b8ed7c8024768a485d483002410c2e1a001d09a548ec008463b8640013cec,
0xb3883001ba6662c8ec0018cc53029e20d135d6445f200696ce94178cac30a6ca907e2e4e07e19680,
0x55584c400063591415155d0a8513100018e37ece3aabc648d4a5ae8002ec94030af00021883638e2,
0x3fbd1360f936001845d13b4ec00184d48a69ba5978c42f22b5715f970ad96c5ad24c4400c4169,
0xa6c1d2a296334d147a54280a000065c42f29f5715faf35c136cc18d415155d0a8534a80013b57f30,
0x5654461159001d43cce1b34f3002f25c56c5f9705ad242a0005f2419132b0c1751bae192b1142578,
0xc400634f33cc0007c1e03c12a6e5395978088079f69a2a1595ad55634f35b0006117b5dd2d5ac00,
0x20d48ba0a080247161a55d644922506883046ee53316c8a62ea580c196800de9a2a1593cd6955584,
0x575552147d5d10813c000c44f518ba3f10178cb386e220ca1f892198ed5218da8314773022ca2e9e,
0x314c037d8e8b2b2b38f43aabc5f0eb90644a58305d6db03c1294c229f68013cad2a2b613c00564f3,
0xc0303c070218c008a43a9f4649311607cb9b1458000dd518ba3f10178cb386e228ec3289152865a8,
0x1600c2b6a9be6fabec636172c5d15d931271747419112a008534e2e0de22568b31600055144bfce0,
0x92a4ec270869640914583b2119b06f405b31a4fd4606229a62c948f020009c57641d0e78d8e5e69f,
0x37e4a93a13712116c9a345031001eec8a0281d4c0f205831e1020318ad4b5784f51643709aa37f0a,
0x1740079df43e05800213712119b19e0c828872224503868e796504b9390279c4f0022b52c7990daa,
0x3962b52db493aa37d00bacb1ec71e08051396b2503c620014c0c48613c5d679ab450310022c845c4,
0x8b8cd280000c5e83e503829eb8a22e68c3a1886f219f23364e3e0e820c008ad4b6d1f19386f00149,
0x2ca1b46c004712b78201c948f04a6e46c0090e4e6a8f4000862804f1759e6ad143cc007a0f9471eb,
0x1759e6ad1413c0020d1b218a03cd4c20c008ad4b579e83e503829eb8b9a36783a3d11b2e71c40198,
0xe8f3b6c5c4a195b7ee22a5984604f0001203e6e3cc002184f7a1038291c68de73d20013c005304f,
0x829a313c0020c4f0c5e83e503829eb8a22e68c3a1886f7c8f4800310004f8ad5e7a0f9829eb8b99e,
0x84e156ac830030ac27080c6409204f7a14c175e168d14855a67126c0c82888a570e1c19e43100103,
0xf205830315195646de83950382a2b6ad52c1dae0c4005305d20dc4c62220ca19405e171e0146c00,
0x188007a2047854971cf1855a36d24e409e575000519563962b5b1526ad03855c770800c1dae5b000,
0x7a1e181062000f940c4f938f43a2321bc008ad4b750f940c4f7ae288b9b49386f795027820418834,
0x9631612e1c844001fc4586dd40024393a001da22344c790658170804386f00062395f2526611346f,
0x855a39219e429eb8b86f8acf4795e04099b872212d9984006f00088844f41bc6f0032179502401d4,
0x20662b7c8c988007b4d43d200968008ad4b3d1e54ad1c782040d0f3c9611001e88120c78549561c7,
0x12081b7ebc0001f086e3084000521f88c3287010960d212d0eb1da107c21b8e71002433d2001ac48,
0x8b9ab67a119692b470a41f20c222629c6619926e2248c405a1086a5b1f23af1388d05c9040d18800,
0x12da1b1c212d400c61cd88ae4204b54e08c0020f7e60a71c6f001c2c2b09c20621bcf940c4f921eb,
0x13e48c219e2d661c61cd86e224043b6865808445b1d003c92b230a4114000521f88c328701096277,
0x6ac8c13e5a471023e0e82d4008120c7848840dab2304f1165a1140051952c61cd86d994048c0030a,
0xc8290a21caba57489c140279751c2000880521f88d000c8290a222042ae95c727066a708003e503,
0x9a828650b5000450d07c2d5e171e0b519c4c2b089844d04902b6c1f709ab451a667a401140070a6c,
0x9843287c142d400408f8470e865000785c78120b1f1023e0cf7aa431da1c88a73489ab401d41ca24,
0xc61c2000b53e5036ac8cc284fc21941f20c9a0881ae437aa3242516c8d95290a6a8ee4b7f180161c,
0xc294655952388b5000458a62e2d5ed13643709c751a61c2b081140040dab2330a13f0893a611da22,
0x640e3630e0456b472e11001465499c872212dd99405c20003180a081bc6253083114450030754709,
0x8012212cc79057dcb10ead6111f2580da7c2b5545119038ce05754aad1d238c00400fb39dad51d44,
0xa7d09a8c0c02e45ab5a59a0008c98e7a9ad51d2b80216988007b48696a088a62e90e4e3d07687222,
0x5e96a63c0010940422c475d346f0be87cbe002a3b1c1f9040ca84a6122db9a8008a62e988f47ab23,
0x914f7b10be7154d2f8001da1c8884b9607f4621631e4151ef25f72c5f96d63d0461d735a9d70018f,
0x4aca475cbe461d49603b12e1c9c400344a612216962e4b6d471fd7dcb01f2b56e43966aba7d10827,
0x9dc0090e4e3d2001da1c8c8cd4898e4add78a27c1fa73001e78303c222028226ac8e328d98e7aa28,
0x9cde79c60c0f0888226ac8e328d98e7aa284aca475ed99de3403641b617d38c0085abc51c4447ea7,
0x47eb92f8009c5e78303c222084626a7504b9cc003d2009c400832580ec4b8704b0014c78ce365268,
0x68e48678e37ae288ba5a65273204483360cb6c3c222028217d07e6aa96c56392b291d7858be51cad,
0x5b58f411875cd6a75c008120c12de17514953324400e5227214d643202221d8e3000f940dab70979,
0x9229d68d7945117699c4aaa5a90dea8a2b302e73000c730acc9680067b2c4292b78e169f147bc97e,
0x345d7220b632a05872024889487eae0a494000e3335e83e100530917860b9cd9e75d0a639d700240,
0x3293a68e4e79f2181324784ca0018a7cd14939a33280020448b6d7d07c9444ec768d144e98a25000,
0x891c40a11995dc125000830e3220e3001e81f201531e19a0009219e429797ae68531e375c0044d02,
0x5e517712aaacc0b9cc0090e006a9d7000948b9d77a9a390d141d8c787222906454897d69900ad472,
0x4ad8c620da415085754a79185278a2512803e9c52be1c934ed2500068d145da40911a65f41f07a9d,
0x845e332800328e37a268530f87860181e0b251d77ab238a22e8d0ad0d2f9bea739219e429e363947,
0x7a268350c7906454894c3ed7d7860b32a4892da32861645147699adad5e3711173280067b2c4290e,
0x3ec7a28e24a387278f2b45eb5710720021651dad2b4a878e9845c1c7129aad40c3b40038dd71da1c,
0x4517662a40911a51b5a65f600b68d48a62e110725254c7a1eb8311722444001e18120b7a2683f4ed,
0x69a45aaaae030279f472001027b643928e2629524510e672216646d000947b48680a4332a4a939a3,
0x3ecf82da1c7b52290c6d0018e7aa4338a5a250000d0d4120d13e2db6381f45d072aabc659526ace2,
0x90e0069d9887844001d77b7237c4588da34c350ac318ac2152389a6916c903472001921b4728b894,
0x86e221b503404776e9521c800785c78046d000be11146558e5531e18060481dc73c46d1c9023f5ed,
0x1f20c22094001136290a639798c916b169fb05952a41f8b97db69ebcb49400146558e55322c73718,
0x55dc44dd1d27087001886419349cca001a5c964523c0d94cbe000947b4868224380247930a1c7916,
0x15257784ca55185574873ec8881696710870007c2906b29a0cb9088c6288568be21d321f68027e90,
0x1824d0001f122db3b4007b486134d480a088a62e90e4a9398a429144398e5e5eba7d4c8b0ad78dc1,
0xf208ae8a429b25af2da8a48f01b2d9040994c0d21c0069640914743b6298b8ad7ad54615745752a,
0x8c98e3e5177860b710940009464887409136290a3298e5e632b169f6564d90ead79df27ce0c02e8a,
0xd9797ae9f530ad78ef9a02fa0629d5db2c550da64d5d28400638a142a4b5d8a1001ed7cb235322c,
0x8c97d9118e5d90a21c006489490c766a8c78722290522286323ec8635202822298b87c298e312cf9,
0x8304b221d4460e300244a741f284003e50a38d76911e85f54c45de182dc42500021ca175ded25323,
0x7aa288b8adbe547be8da6314a25179285764512b620e379d947a14c57585749f090a38925a98e000,
0x1a76621e7500079e0c0f08882116461ea8b9d49aa580ec2007a1cc5411b783b001d7c8e3d8c234,
0x5f5764390a75118220a91ea0c8932b1f0cc806080e02fa78c30b6ca7294978c547067c9532a17c3b,
0xae8be018540003b7b4868224375e00750fd4607c830880ec008e10244d3a0ee4380271931a590245,
0xa6238001d7122db5f50e72949a1de32b6289f07e75c008ba627ade3531d70019569725916bc8a40c,
0x5f641cb843002048303c820a62906bb90548f632859478e0f9785c7524540017975d76286292b4a8,
0x859d751c43002298b9ea7ae9f8b0adc6147cca9763454002431507c10ca0336085322c0f20571296,
0x63454002166b547150004091310de7c8604833240f208784a6290f9b9179150a1120ed5db25b163d,
0x822298ba4a150f942a3371d76911495f5e182d1771043001797ad4c78c54a7cadbe547be8daa5d5d,
0x7ac545324bc61e35d90ecb2111f04b0da7c2b6f951f32512fa369903814aad1d212c0010ded218d4,
0x8b854150008cc94250004252b7a97692c6b001ed218d4822298ba4331c766aa41872228f17d48894,
0x8b9762843b0005428481120ed5dadbb157d85b2c51ef25f98f381254118b1500061d735a8e000229,
0x92910796026621b2c844001aa66e1c886432d998c710010c00114441c8870ec4312c945e4544ac6b,
0x9854001aa66e1c886432d8b46610078201c941223e5612c00111096395e4adeb8b9762844500043,
0x906e30981695c16000548d57d904c809c64b646b00054525ca735011500071318406877057d90657,
0x90cf46964517c74aa67d03016002018120782ca40d1e8b7ee40488f95811aa4059f46b68ec707c19,
0x7e411ac3a29a081c800b6c1223e56046a902c0cab67d1906b0015e7ae2e285764504b408167809d,
0xc784b000166398a64a9fb14f83288712c72058008a62e2b5eb5515c1e585182434a9a59017421c00,
0x63992a7cca12c72c7243696451ac64cb27d550ad12c003ef1e2e60290de51c8000ea02821e529a43,
0xa0a9f438ca0ba1c889c42b5caa59540f02004e08cb288b78be01816001e5c72023f4b286d981ac00,
0x6541610c6b90cf4695d4902453f5762f074190c94527da79a3030c3aa6ca17d4c579e36399212e80,
0x8722190cb666079401e8811e010c000810244ce66955e90de8811e010c001106b69643080005e445,
0x4a56046a9016a19f57d07ec5b1d8e68ed4150540019b872212d9984604b000f942976900436a99b,
0x8d40b72a9e526870be0278c3087027a08077128d1c8001e5e08060482deb8b8a47a034b7ee440c0f,
0x752409157d46176438a91ea1f89114cb32b68c72aa45f07a295798ea7cadbe463beafb18c000322d,
0xc940f04a56046a902c05aca7d69645a782710c0010d79058456544b18c6b408540580090cf4931a5,
0x8b3181140007aa90322d02e9e0be02820273c67d405ca1ca2c208450007978201812077ae288b834,
0x1a0f1b2901728200010244d8a4298e458a93d84390cf4931a53887a9161f89152cadae1162e7ad4c,
0x9f40caa4448b04cc5a1c11400729ba86c44000451106b0824562a43750e2460fd2a4f62e6028232b,
0x2d8f26610040df305800081921146b409137ccf9638430800090e4a694e29158a548641d114439ae,
0x8ad4b0583180a081bc62578795b2433d1aa751b1441526c9a3450160001651956081aa66e1c88643,
0x6ac77b860a5197c5f5764a03b0002044e4a1ac31001955d644b697c2a518661a0b7020001452d43b,
0x5e0f92862e7ac43001134431c796026803c2e4b2832223ede80ca245e0f940da77d1eb8b9652843a,
0x790ed7590244921a510de0811e83e5eb8a22e2841e5e2a9ac80b0ec00409e58083c2e60c3ede8,
0x594310014c578dd51952115034506d6ca2c150001ddab88a2cc6045002288b8a107978aa6b202c43,
0x8cd4971c3b0022b52c31c1c3b9297590244921a510c547acf9429e88120c7843c8214971e33699b2,
0x40dab30c96b2d46cacc8152d48dc0db38a321a0218800735ca40454000f9429e88120c699e10f208,
0x3918d624e121a028214a422b1714a23e862000de3954618c005943b7ae2e28578458a922205831e8,
0xc35eb8a22e848a107d465e16b458888160c7a1036acc31de2282acbc60c8afad48dcad03544556ce,
0x218a383d385f494001a66ad1421c0054965848ddc34720004540d141b5a68b06b00063594620ef24,
0x78d79268a1a74614087c0f205a59c40800080a080607c83282221c44e07c002018120782c7c71102,
0x902449217c082008c1787aa2e284200002069707c2462530721ad4684b0d374878b094784f940c4f,
0x82c3c1746200247419edc85787aa2e4ad1c285e18060b5d85d1bc3c0c4000c42044e4a7b42000175,
0xc9a4191176429144ade35e486184d48a6880369b30c7c3fdad2b4a8ad894003075947c0020a83de1,
0x1ad2b4a8ad8b900247419ed7aa2e5e12b2859e2a4001889491d067b5ea8b9784aca15d89a0017c,
0x9a2a57cc9a446790a4512b78dab218d48a47c134b9be4ffccafa986fbc22fdbfa123730dc009a,
0x268be3249491d067b5ea8b9784aca15d8940020f8283c831e8324002a57c9119e4292b7ae2e350be,
0x1fc21962c8348e6001034047734a2220258394007a1e7470e20020a7e5e8831c78203c2680051949,
0x201351fc0091d06435ed7aa2e5e12b2857638a0c38c3c22089823074e152208e571ca58f2e4689a0,
0x8cde8831c78203c39800350d12052b2820c962db0f08822608123075947f88b2b1dca540ced0007f,
0x3e5038290178c452c0441f27c548ff5e4ad47e29ae0a1351764ace60009a3997cc9a413b62e7acf9,
0x3d0005f32635081906db123075946b116c940c6d78607b58270367d3c4003994c8b318889cd1b476,
0xb58a50d0f621d52c1d96c8edf8d31a9041203c0c95811672aa48800914f4034279f4f60029eb24c2,
0x3fe9920c0d7371886e64405992e4003c647418a97b5ea8a1784ad2240dab708f10006d7860181207,
0x186475f3269064493c0c21c7c134b91b48348aafa980d2e400678ffb4ca8488003e50378dc22e5a3,
0x1fca5cac7f0014c3c6298b8b94252b7aa475f3269064493d9e21d2a1b48c2e400b5ad90352a001ed,
0x823074e152208e521dc73dad638c005f326904ed3b4007adea33cf991de88317c906580f08822608,
0x398b92f8e37b6473b62e7acf9429e88307f220894cc7f001094ac7f8b8ed91ce2830e30f08822602,
0xd19eb181f06641b6ee30480f682348da830340994c94002449217c68a008c1ea8b9782848800094,
0xc24721ac453d1037846d81eaa09c0c9f481002474190d7b5f17d1783e50a7cde11b6018120782e2c,
0x1036adc22f8001b718889033c8b90022c20d8663992b0894000945f326350d120641b6d0912307,
0x1fc00206298b8b98b083618e391d067a8810017cc9a4138d097b46193ea61ac0dabce300178250e3,
0x93d461acb954a2cc1dae1e400221751fc63530815198637462c359e8490a45309c20e84248613661,
0x789787d091680f9429e88303c226028211771ca78ce80679b4b1aa4084188a641030810014c1e4dd,
0x3c8c38715266f07398005b1b42f9527a20c21c3c80a0893de571d09855787d192b08b9002474190d,
0x2e5866c09a204002e49a648e673517465eb6384472a22ac9520ca24300b9002338d5eb6380cacaa4,
0x4009f81c9d2e400ac8c31f19b3fe1c2b4b62d27d3ec9f81c9d204001e4815194937479000815f241,
0x46540e01db84a60029ba640d398000ea028209f29a82710a3478a60019b3fe1c884ad2d8b46627d,
0x786db03c1295a5302422a00af88838c2c508905902a8c1400070657784a6b6e870480c3985680a52,
0x680b25f43ab84500017c904812e707594c830c67438a68de35b4c0d030e6a785680a070f03a8160c,
0x1f04b66e1c8857c2d8b4662db4001223e561400032576429144adeb78d798a22e142474352879602,
0x24810019e429147ae2e6ac7c66e1c884b62d198b6d000488f9588100146524506790a451eb8b9ab,
0x8b8b9c1d653207730e22439ca1ce248de35b4ccb0340c39a9e15a020283c0ea0cb6de803c12a3253,
0x57105640b900174611695718d1810829800b4d0e1ce2432c0aa300a0008126976429144adeb5e628,
0xf0f1000c81dcc388a35ac8ad03578a7a9b15a020f03a832db7a00f04a530240a29944554e46258d,
0x2b4e629944554e46258d57105640b40019b872212d8b4662db4001223e5623c0040ec87a20c15a02,
0x8ce377ae282d103a92c87a20c0303c08608a881d29e58b6f16870112d0002e4c830d094ae355e00c,
0x2d9984d4b60009a61e2e7acf98ccb961c0023f07594b42e503152221dd87001e871e0c8203c2e400,
0x17c9048161cbe7a0b98303c22602820b66ac87a90f103109b5aa23d8a7204001f15266e1c88599,
0xae11f63d555a5846e800645896350563c003200d8d587000be6ac87915e82e60ca92c808629030b6,
0x805c5001e88303c2242180a08b21e51b0778892b6e8ad7098f46473202557480055569611c2002d4,
0x34dd230d03714002b51fae144001c2635c5391445d108414d334c005295c61144386b172cfa715be,
0x75dc52c99e5d89a080004512b1de22794b2808b2000b67149a714002e454889031ddd7002337ae2e,
0x28576451285f4c890450000201fe2b52da26aa485d47957850206474190d12de2245a0c1d659f144,
0x888c861e35a7a9b15a020f03a832db7a00f0480a94c09028006ac8790114855761e40026a337ae2e,
0x140000294c1ae40115034506d67a2c0280075c7926a338ddeb5e62e285755d8504512b5f2411dcc3,
0x3d80d20aa2204005315e1ae2c914452f9e18060481c50032298b43402e7da78271fc00a92d5aa85e,
0x8a62da888202e7da782720400a92d5688b2000818a40caeed50372693ec97b481000d444d09b58f4,
0x740091d0d795a044dd2688f4002409157520647419e544ed63d0f6034a7b50810017c2062b2c80c,
0x69644920a15f1a25e13a10d163581d000f45f2419100c8d4759f49d27c64409a2b20b4084d107658,
0x80a0763589390e14214aac4b86f8fa1d40040e157a2048303c80a08204870ee3c7ae288b8b207575,
0x7b4e2811be72cfa204005d64091248285a55f01f68978af84345acb321878d6ce2b4d681559708a3,
0x322352b559708d3634e4384d452ab1282046f9cb3e81d00247419445e159708a1634e4384d352ab1,
0x111011b4b95301d0000a075d7530451b503028001fc1d6ae3c26a338ddeb30e288b8752057c90644,
0x14196296da5d44491d067aa288b80b0d2b3b7dba0480503e56014005f2410322912034b6c44001cd,
0x1d400658a5b6850002474190d7a9ed8a22e5e19844d2bb59448d31a905c24a80d63cc2b3c4400114,
0x812070159c872212de3b464a71d5751117cb6c48242299584d01ad6014009105042abe78cb006280,
0xb6d1329f26a892a134003e6337a20c6721c224320c21f45edb05090958440014c57a2c20cbe78601,
0x1347fa88adbe55970afa392fb572fd6104d000a7126db1fc002b40dbe6afbe8a6beefd1d400120d4,
0xb56bb24c069584d001eb8a22e134be82a37206a21d4d444d2ac984d00082126db204007a20c0f208,
0x5d6474190d7a9e58ad1366d98884750017c906445d44d3e4447a20c0f089821171fca78a6db03090,
0x565c2b58a1be8e4bed4abf57461129498555ee41abc81036a2154007acf942a337a20c0f20282050,
0xbc43002d4b600d24c007a20c0f202820555d6442841f5e2be8c0a5656da1fc0091d06511e55e2f9,
0x90244922da6941f079a20b224afaaf10caa4049363c82125c2b88ad660469f4fd05f21952ec09602,
0x3e4be82a3c8dc4391d06435441560281de05e19886e1ebe7282842fbe9edabefb29afd014005d595,
0x8301203de89b8ff595aa69e24aa433032539f42213400679762684300152c1c1d0144d1d6288b87f,
0x4b97925a151340091d064357828443429144a12bb4deb8a05c2048234a417b5e580a0747edb8ac3c,
0x689aa032991f00d3fe171d4003e50a8cde8830439124868c89855175f4550004d5d644920a117178,
0xb84692b8fba01e2190002048234adb1d6020f20c7a0f33fd65c9864aa67d03075001e527c5692a7d,
0xb4cd447e2bbe5591d50e1907cbeafbbf5844ed5c3904d003261924a441e5c7202681a78903c0ea05,
0x4ead4b55ed03200941a5134005f2445d59e48a294acd41d400155eb8a22e1357c906445d4434512b,
0x848f940c4f2c30978d793fe7c286292b4750004d5315e8b083c3a12c24752a57590244920885f5a3,
0x3d9b9587f00247435287b45c20a2bb85a01fc0092075530b93e44f7ad798b8a11d400c3b181b622,
0x8a5a12b60a3fc48000b910cf9151018892b7ae2ec587f5f0d49062b0c064b6ee11f012169a096110
]

private def ch_0_1 : List Nat := [
0x2805135cd1d5751fd4c57b0ec606d88a123e503404b0c25e39f0480c4a9014005f2410c2dbb8448,
0x1200091d0d795f244e2b689a05b0b6548480001d75d520c400618dd5254c268de6c22b0280056f0f,
0x13647419f4120005d6442841f5e2be8c18a6c89a134003e50a8cde88303c80a08121759005021d52,
0x36c818aea25b00c8cdf98dd8e03509abc568083c0ea0cb6de803c1240e563b811aa44d000487ae2e,
0x63909b40647a20c0f0890d6084672b1b0801ce551900040cc3acb2619110405a78907b1900054b07,
0x120001347f64864351095e18eb084d0022b190640009a855ab1fc00648643e5177a20c22464001eb,
0x93c6b5481d84e2c6496ca8a2b38c4d000311217c906445d44d8b9eb3e5e88308945d928547f11152,
0x20000e7067f8080582052005029461214c7c44d91e005d6401ad520756c8b0050017c9117592b26,
0x5820001f800c03001aa851ddc7231c79da080005870d058001e9537946980a050f00a0019d69640,
0x8c5a789307c261876dda0c80a871333ef1c58416976121a95200c00c51ef13b07c254e5470ac3020,
0x2e9e13f00500001009f57e9fdc4805c12f7bcb05be17ebcd7f00c206071d6a8087fd107bc4e7b5dd,
0x54e207311e9ade7120006a9a74403900086335096b420002fa6f4d8bd03f35c3e5040a001e680a07,
0x1380080dfc7304d0014cc8a0281c3c2ea0c785012ce1b8883287e240e448661bd402259ade712000,
0x656da0b21f9adbd1a4006740892220689ed409e771a0c8203c190005b96d4f1da1359d9117b5e92c,
0x153730647f20d79dc6832080f0640020659d9d0224079a020f06954dcc9ac3288838726781a400,
0x5c5707793dc8a022283d0f20c1a99d6564091248b6ae22642c87d98409bd895e70f4001360979c6a,
0x1a400895b97521b886277259b0ca261a4007b7134244e00069192fa362fbbd2fdbd4d7bd84e8b631,
0xca249ac3922800724389e0880004d1a553881cc0e62489432889c91e8001a5bd7321f0ca1c8999b,
0xf47a13a0659de68083c8148a54c9987c936f43d000320a21c9959b264008926b0e493001cc22222,
0x362f435c9d6f40a28e31a05dd761134019b885b9274004f1da28c0087e230ca1c6619b4409d001ee,
0x891dd24c394ad1c0527698c0d914bb0a87c5a2e4c15e87ae0478549224a745c4e0003c2288a002fa,
0xf26b222220c8a9000fb409da8c5dd298001e84e275537308a821c6400fb7262276a288b6310ca1f,
0x4e6740890248688a9be869654d8bd2da35c2c87ca36f40a29a817604e0015319220730a671a08,
0x655a27b6da408a4821e78303c13800bdef2be17ebcc3d1383d0020680c4d7b6091aa0c71a080f04d,
0x8494f16c3c831e7191ee1203d0025947064002028232271a594705b0004b23c5b12c006746492069,
0x95c26138007bb2281d4c7851ec7c480004d0f704c194b52158c344e1e9ed44d09689ea8b84bc1f09,
0x702220ca7613a02823224ad1c1b1465259e5db271884e0003c0ea05832801212b3891c530bb78645,
0x3894c78720806741b05b002028206c71e749db200a47b8154c084432daa6a140e16c007310072491,
0x8160b0f0d580a60c881488d1c041e19614c3884e001006805bc884880a050f05b0012b4705b0f20c,
0x8821d6a8080e62444032889c916c007b7213e1027ab1378a2ec11a26aa48c199dc1c7c1396416dc3,
0x5247a003067d95b1f1e81b2671a8007249188a7c0ca1f76b049d89305306c1c7c9e86c5d94619000,
0x6a5254c76a288b631295c7225e87ac068cd171e8a7596df6586a0020b95c2823c00812677846c,
0xa5e823e745a1e11b14cc1164c1707190000521f23de11ab04c15d976a31c1c7ca05641b00e9d07a,
0x77565592744ad1c1ecbb915e89ecbd609804f87a00202821e544d2b471a26aa48192601ea0583093,
0xb6d76439282b851a004c001655a04c130007a1e15309100304bdef2c14a676a2d8c57ec1daa5c570,
0xa03223c33872220e2541e8913e503478cb131aa9c0a6c19f656f077ae2e15152044d20d21717e48,
0x701e2131ee17f0477a317684c00322531f680a07784a60f20547b1f6a96817c001903c22a0583093,
0x44d09981aa7881487c5fc8b284ade11a84c00304c15da8c7071f27f7796403b289d06c17c00400fb,
0x406782004c0003c226604041487c732008f9a5c019000769d89f85f0004c70dcc8160b0f202821e5,
0x9e05f0004cc71e08060481e0b44d09719c36a9e217f04c19f656f221f1e840c778886424c8f1edc0,
0xc19f62447c7b903478cb13000c71e08060b719c317c3c982720521f0c8640026b0c88f88a7270038,
0x85ee207a485d995439282b851a004e0005b1384c67408921a2191027960281c3c8160c70ca69af04,
0x7883223c287259b9c10229b04796027d95b244330e1ee150f940d1e951eb8b89532c1134b150d152,
0xd0a1a00151a8001383c809e54099b872210ca1f661bd4004e00205831c3400fb9adc06e61b88623,
0x95c1702b047db227a13a3e46a1a800bdef2be1d85faf3be80a362f4a04d728c0a001f656deb8b8b0,
0x1aa6b17c328719b138000f06a0ca1c9c99b1a80087e240525666e7244d9d6564091248b682a94c25,
0x1a46a139edc850266e1c8843287d986f500130006a808751101a80013b1c781b78060481e0b719c3,
0x7edcc0f4001386ac71e08060b719c383a100f04e00209835e5809c38143c1a8007b7218244e0004c,
0xca10a245c710e678cc22905b4062c8138001344e13400131fc7edcc130001a45b130000f44c139fc,
0x99e331543c226028206c54917138a5c1d9629e7dc1adf76a31240069b44e003047bc5b0032253149,
0x1543c8206c6b9521a80080a070f205831c3244fb3e5f41a800408f8ca1a26aa487d1e82e6048310a,
0x1905f0c5950f2beb6a721b82c890b0abe800941595c250006a795023e328139aa7d1e82e60c99e33,
0x531497b9f21a9f36ff1c8060481e0b3e503719c37adf48b909458346740890244920512841f68896,
0x14bbdef2be17ebcc5154dcc71a080f08a22222020329ac5f0000a2761f675959002cb6851001f1,
0x688a38c5027744b001ed408f87ab138b94812c4b0005f79e0c0f20871953522f7bcaf85faf314451,
0x7a03417d46a4db013800754a7ad45f0014c5244e1380012d4bbdef2be17ebcefa274d8bd19d920d7,
0x8494f1140540e590940052e6b299da8b6310f01480a082bddd98f22036453e50a0a8bbb904e78604,
0x1304d16c251444b54dcc400fb726227d03287e2469e76139f27b7137aa2e53102c1b0d68b07c2472,
0x32209cf940e9e30e750f484349495197643aca7043d0014c0f5c4705010f4008b2ca6c83d0003d,
0x54aaf0744c000525d90eb29c113800210d2525465d90eb29c11300016df30f43d001dd1e29c02c4b,
0x9f5da47c2696e669bf19c5c4b97027a780ba703d131db7793004000247223e50330e751314c13946,
0x53951731c6806086a9bf0f205831e752c8a222f786e2269640914328903069d189e0402f2298b410,
0x88d7ebcefa0ca1c88998362f466cd728e317743d0f0388160c79e7870dcc2640a002089c9c60f400,
0x2800731007261b889980ca24545a7040000400a515c6806086fc3c8314b79c0a002f7bcaf802a1f,
0x69e22890320f4001340a0414553af7bcaf85faf3be8d8bd0d728e317750266e1c8843287d986f500,
0xbf3129b0f4005bd728b42500001009f57e9fdc48030940a0f5fc7edcc028001a54e545cc895c9,
0x8209f0aa7d12c0d94c0f0128913000a223775c4b00205831e840d1e3207730e875269b7100d8dc40,
0x29e0ba80092570249183289050040b8003e50330c090000402653010000ec877ae2e048400f202,
0x828400015e1f1ee1302e0f20c7a0f940c406ac2e002028209f9f42e0344b6a1ab44503678a55182e,
0x27e7d0300da644000040131e8100005309474c4d00204831e10f2085247729514130003e503639ab,
0xc88eb80a07531190f20578472c7c2e0004d100725494910d863bdd54509a85da32dd017a20c0f202,
0x29514100007009f95e8019de3450a551a936784e00103024776ae9ba200d1000052dc00b8407b8ea,
0x45040000970f42e218d480a088a62ec887e100725487c530de0b8001004c7a0915304ec361251845,
0x650400004c7a0918054c1392b29546679761884e0004d2530d756125184e000725487c531493c843,
0x5e2419132b0c175b6ee10b902c98407bb2280a075303c815e11cb1f120fc404e7094001004e3e503,
0xbdef25fd7e10000649d5a583a3368752d720b800400fb7261b889b90ca1f89025c13062d707c257c,
0xa01091f84e001565e57d9069b0c00c19498a02e10dc7e1cd093329a2a147cca976344e00002c480a,
0xbb978680301969bb868007e2e1f848001bf70c481440073086120cd8a62ea584e5f2419103019575,
0x89219315a83022c1218e74d48730fb4582e1200057851521cc13848459184e1e77261b8f9b969cb5,
0x72500144006fd4852f0d73086725c61621246309c20cd6de5f6198e64a8fa59a8685b1b984e00032,
0x190006a1a1b985b000bc1d253b6c060180051f32a5d8d160005f0ff910205d420001454e452001cc,
0x67620da73ed119c001958d4fd9a128c18e9666e174430670012f4548b19400622974318d2b163,
0x4fd4226ce04110b62cab50d626b1ce366391a40087ae62629b19c641958d4fd63304ac5990c5d067,
0x4112562c060005ba2e965f6410300d3229a19cc0a6c98ba6e71a45b00188190da73ed1190001958d,
0xca5f003245909a401800a3d0966ccc162f22b4a85c6315f9709f2985d86416da59140d0197dcb0e0,
0x1394bc35e7334868a62e84b09c21b76bd79080066b6bdbe547cc913be990369cf6318533d4a8e905,
0x52a3a33cdc7c2426a5a4916a80301000025040100031f3f10178c48872222cd46149cc72451461bf,
0x9219e48ccc85aa7c6ca813800725b986c48000106fccd8a62e6b6f9c6efa85990630da73d134155d,
0x78eb73f1c416c0055945730862d448401186fdc679ccd8a62e0407e78c053f29271059ba5a13f9a3,
0x1232f8a5006fdc66df0d16c052e9e3404b386e228ec3254a19080200014684b0897d763fc202b4a8,
0x88b09c1c7c5487684902059bf058005f24191175080200014856dbf70cba4785b001cc2191331c7c,
0xbe8da0dc002b4a89f29a0dc370031bbc8ad2a17e5c27c0de9a032415f72c381044958b19c0072448,
0xca6c5e43719cad2a2981a400be71bbea973698d574670017619d9062297635275f64103037be55d,
0x4be8b3a5dc686ef1d800bd96a1d8006b1ce366391c8005f72c381044958b1a800014ba78d012ce22,
0x5d1854150c58cac160003814d4110bccd8b2ad8d589431c872002f4bd4721d97360d2450d7463465,
0xbe990620da73ed10800078c585e6f2a3cad2a1718c57ebcd709f2985d83788aa7191c44046a1d872,
0x6fdc679ccd8a62e08156c284e2d708425b73306997c583f1c41662cba5a13f9a392176a9ca8be71b,
0x551575ed8515d3713800014fc518ec7105964a2cba50768576920fe68c050015e16dcc2181640118,
0xc074872f1128289502e002f25c57e5c059381044958b16c006157449c5900244138ad2a29816000,
0x7542e705465e5a1ba45816ef95515713a41be9855d05915d5d569344c91d7a4ce2147d27112a00c6,
0x2d5cc12100461bf719b752c8679ccd8a62e015e30ba13755d097c0500192639093318ab490e329c4,
0x12986519522e9012ce3b86c050005d84cec231d33f26c6c14852de30ca22730867b28f8684a00145,
0x180073086820fb7180600001009f57e9fdc480302840c13067bb2280a075303c8160c7840608005,
0x350618a62e031eb531e30194874e2ca98be035e180607abc9f6ac6ba92aa4529e178a51c2eba0030,
0xd22e566eb14e57702ed1282064d84554200015c484201c420001746255512800482f07a420001ed,
0x78dd38b2a22f80c786018120782c5627dc3a98fb035c6abdab37c6ba9114a78a51c32b9f2802b430,
0x205a083c8089f164008060481c341589fa029babc7016000785e881057001936115513800531f6,
0x71856566af390095569b5d1774805b001e315cbe8dc0d165c33edbf8045871959391555d17748058,
0x4645627dc3a9a91035b3abcfd6ada2a9006000be8dc0d16cfb70e050f08980a9127c5b001bf80607,
0x5300600175425065f1929040652c200c5eb8a22ea88ad0304e5705816de88120c6fc3c226023ee94,
0xaaa9e0722e0b434a001508e5708000638069117c459067318a521c38160b0f2026fcf815abe74c31,
0x4197808000531d378601812078cca515aa6b19784197c6489f90517a8b2b0340cabdab21c7b892a4,
0x900500ed5208c008a686085a0160005644a570e44a55518023000200c5e88303c2260245c5664ac6,
0x6808fa92e3bb81f8a40c138000c5e883233b1aa00f089821172959229d0db91c9ba9f2160ad13823,
0x9143417da6018000810944d7808d4c74df17860782e33b19c30644e5f04d064004363e701a26d1aa,
0xc1d521146b915034532b7860129419000063e50a628195214bc91d518de1806048cca571851caee4,
0x402aa7000c95e7d09823002298b80c33eaa08000730199a1000640040cbe1162c5481d07400121c9,
0xa78a50705eb1aeb78c700c28008c004251331c23115521f19c872212ddb98ed3508c00080cd34434,
0x672216e44d00114b20a514eeabac30134005f24108de51589f352298baa60300dabc451ad14a92aa,
0x242b5064000984d44c531984e082a40d00c9f420000455487c672216e44e001e51583d134455487c,
0x75e11b6018120782e2c0654870c234190d5e1c023e57890209146b54b076e6219459c45196b880f,
0xa199b0800021d52c1d96121b986e2188ee26f4134e25829c498b836ba9eb78ac6a0018060005315e,
0x2b6915644a7098d391054214a27836000a763e86708ad08c006e61b88480464a763eea709e52b513,
0x8cdeb8a22e2843612423b21a008449001cc14538b90a7134000d8a708eea689e540849001388d5c3,
0x6655216c009064506018002e420258c5a1c046db07c1eb2053000a708eea681e508513b21a213800,
0xb1aa045c582b5c2625914152663018001eb8a22e138534644e000a70c02b87119202589541388c73,
0xa14778700701c006ad52c1d9c885b91240040d147a0578120c6fc3c22602820a5134490632b16c4e,
0x4983f0003fbd1310f83e001284acd279456ba835c40ad47e7da680ba6c271a2450b21fbb9bd70c7c,
0x3a850a61f0f9bc4c5bb1057a5cd0401c00b0eab10441002d7ab0420f8000383e87c0e001845d17b,
0xd807000072943608eea3498f681e5961c2bc82144c205b97ebcd6d6ab071f0c332241a6c3f57ef4,
0x2021b11821001cc7191e080007a0578120c6fc3c22602820071444813622c1c4c548070000729d28,
0x415085289e08c00811bf479c3085288d4362b5e3565c212a823918d415085289e08400348e596152,
0x2450b06e87e24549a7c1db96f62147aee66f1c44c36001384a23570c362b5e3565c212a823918d,
0x63dc22b67da18420dae4ba8807965444d1c199bf23e241cc7c6e59b88436000c809d52abc8107c42,
0x815bf70d1e08c000843408cd20d92b7963fbab102b67d10a450b21f891a7bb9bd1f0771ce2208400,
0x8feeac40ad9f4429142c892ee69c4e0010108c360802108400806086fc3c8151e70c360020281c3c,
0x63dbf70af223e1f2b56e5faf35b4959f55210a4130c1f0fe9b57c3ebd1bc4c5bb1057a5cd040f800,
0xf9288d4aa2b6ea565c2129e5388f53918d4211c570faa554a611d679242925a90f800139e54ad1c,
0x1288d4aa2b6ea565c2129ed3d4e463508570faa554a2c584745df43e426a441000340ea080fc00,
0x1c21224b78160c8722270dc90fc3e80a070e1bf4704134a540a21f890950bd5230cc89069b07c07,
0x80a070e1bf47100351c09502809a1f9f4952b55230cd3060004190d5e1c0060498ce377ae288b8a1,
0xb6c1106021104ad0f851719bf804180027da884210400565c23d4e463515571900f800280d408400,
0x5725664184744118bea86a59a5402100081321520f80022605831c37a0f940deb8a22e2de1c8883f,
0x2f8360803e8d4ad031c25658d3914a105bf8103fb6c12084200011e471c327c59a45e3104000840f,
0x8890068030b8425000e43c14a3e8f7084a2a4421001ab54999672210d80027c9e4ad051282100103,
0x5cc53001054b174b014d6daf44688d13800417335d042001c25658d63c214645b14c41001cc14425,
0x5faf35b6a22088163edb9f41227c2209d0994d7814c4213841001905009e582f42391a6d48dafd04,
0x84007ae28081e815e04831bf0f208094410faa2464ad0d9c25658d08420001142972b106f22b56e,
0x7945627cf1a9a7d034ad01170a06894da1f68832bac41002a0108ad5b67d1382794c410018964505,
0x9629a06c1ab8c410002170af25faf3105718b67d5b49f09d0994d7814c21001055d15f105784c0d4,
0x105c25644a644e43850c529c88aa46ac1e406912b8d9f5419766a21080005ba288b6a0030a8a901c,
0x20281c230f20c24421000203e50a45de815e04830822043e6fc3c822db54825294120ec6ccac21,
0x6aea407258a681b06ae301c0070959129913910c529c8b462a9181a792e34499f6a55065d9a88423,
0x9064406021082298b80c7acf942a3345de88120c6fc3c820252972b08cad2a231a800d5e13015aaf,
0x70d48060000643101d4852f2415cf940deb8b818435c912222c1c7754807000ed351130600001d7c,
0x75521b5e18060b8b018141184504906c0080a070f205830913e418459782862e7ad4c0741a001cc,
0x5faf35b40e04a530808e3dcfa22c080012d41588080003e50a8cc3b7a20c5483c82050070005306b,
0x888461dd52038007a05729658a52da021a2654fdc1c7c6806c69ae0a14804658f209c257ef2b956e,
0x4596b730188160b5203c226086fcf8794d6021034040e9603f8fda23f5c09501705682018002021b,
0x8314922407001eb5e62e2840700146018075d640912485f01a06c31071eb8a22e2841f07978a9abe,
0x200e002ea8fc350207c3fcad47e7da682702e9b02c0069c68892ca0b008002445f4073e5177a057,
0x8fae168017001485630d12212c2415001e815cb98120c561bf0f08980a087945602dcc1204d8f87c,
0x11c9252aa87440b001e515817baa3f682e11500b0220c1f00f3fdb92b6519f42209e5302c00731c9,
0x38157000b80a070843c815bf2de1c888510e2540982887e7d2b40cbe5593ff314ed69bf58cbf042,
0x60110e1003edc0950269f4ad5640e5a55c3900e0019063042038004190d4a17d34882906db32012,
0x2637a6c0d070001f068c9a53b28bc478fb2dc3d892eb0b01a0020281c210f03a815bf2de1c88adb,
0xa02e11a05aa6e540901e00205830187a03fb6e7d0480f2b4ff071cd75d1e1f0bc1a2530700006879,
0xe408892eb0c81a0025694c110aa54b908007c004781a6fe0403c1a001d71521b889b9c58b00c07c,
0x202589541388db91f03d69e9406800b6e7d048ad3fc7c1a326a6c04b281a0620ba09bf0901f03e89,
0xa501e00079320c312e35a6c0d068004041e06879024c812e35a6c0d02400068340c02b8121c889bf,
0xb6e7d048ad3fc7c1a326012890e408892eb0c804000a70c02b87222438809625504e236e47c0f5a7,
0x3fc7c30dd76ae9b8dd87010002b51f9f4820c222ae5ca020007001c0f089820097a0b9811bf0681e,
0x24005f0d40954b719bf804080000b5f0d49054b01025719bf804040000e7945627c0444123c9808,
0x429147ad798a22e01149148099057c5f528010000210643528724488897d320320c2241f2e10f497,
0x46116726225e03289007024a18b9ea8faee69c07001755d92b024007b461bb83d01c0001d755d92b,
0x9f0e60b40b002419157c5f4075215bc3c6b02c0e5d5764a00700075286b5038005e1794b80b001cc,
0x23e22c3dbf1440b000ff6e61b87a2188f186f62c8f9a3682dd02e2904654960260fe7d02c002b40c,
0x7a88f8907c8f9a7038007b461a75755d9064350a45128055c0341e31157d02f091f2120f624c3832,
0x82d026fc110000b02640920a18a62e1ac0c03948c3c758b1a34eaaa1780b001cc46116055c005848,
0x46116055c988830045ed18417a757d5d5764a00b0000990244920a18b97d039ea4e0878fa2c689c4,
0x78c115215bc3f0e84b093fcad8c67c034b088a9b2b82d879236e4090002521a08718110000b149cc,
0x6618045315e01c095e1793e50a7860b5da440617c458040000b5f2445d5760250a4506135229,
0x9207568e15024005d59e429287ae2e170070010645975921cc062055215bc3c3c820751be1568c06,
0x34881b6c129900b032869f5a009c2680ae19503802c000300da640c0005625e02b842f0ce2402c00,
0x5315ec386184a9dc2575435b986f1884df71e40b0009a02575678074350a45128701eb8b9a36ac82,
0xc3c0b0349a0259e5d52b024005330e84b09036401d46b84c0d001754352b6e61b67b188b00d0000b,
0x7860171c16002402862e0386b21c620380002e4813de81320405816001754ad9e10cc902c005215b,
0xb6deb8b9e5808f38303c07000184868229d0f46f1f19e6ad14068000594c5780e5d52b67a0a8b062,
0x890160695e05e48a744f15a027a20c0f0090001c2684301d1405cb77942105c00524c915c073e417,
0xc81700007268c901c009229d13c6152d5e15a027a20c0f0160000973118055c912222caf070c830,
0x67a0a7e4621b40b000165d50d054075315e05d5bc3c6bc3a1384b1886f096e407001c91222206a24,
0x9140702e482862e13c0d15de87ae0c524550f20871c060014c5780e5215bc3c0d034005d40b4ad4c,
0x7dc8301c000194601c195d64006c060003126a151fc4954918c1d9c871bd87c3201c000197802641,
0x7d22e43a3e209cc8fc060004f68cb98540d000dd5230d7321246309120090014601d4c075e1805c7,
0x204831bf0f202a505627ce70310e9f48201c00018070254c5249a6c00d9217510d064350a39deb,
0x6c00d429147ae2e6ac098120c6fc89a50e844cfd01ce785d012e407001e80fedb048f303d9c95809,
0x40430686e10380001d4c37548c3425849c680608c27087843c815b746e5f01c003794b3754926843,
0x1f2641a01100223979990440015de3478590600f0014c5781156c0e829f91b40e000831b5cdc6222,
0xf0898085627c0f044b985c0c9f4820c21c8890e670809601387e5e0a4090011e40418045bd05307,
0x8b9190f8080000702c0e02549148570222e3e5eb01c00268430350a451eb8b9ab350098120c52dbf,
0x10304c1805010065f2419117501d460214c0746d7dc83010000c49a8547f2f836549e883044225eb,
0x719b7806086fc3c8160c52e68337248b8f9c35eb1751b2fa5f84b0801800004027d5fa7f71200c0a,
0x2b4a8a12985d837872a766dc4405a3686e701c00005f57e9fd00c40c130601404514b57304840118,
0x2d5cc12100461c6806086fc3c8160c52e6879ccd21b248a62e3e5037ade30182e558105e50933067,
0x9f2985d83788aa7c606471007a2c65635405088b00400004027d5fa7f71200c0a10304c180501145,
0x806086fc3c8160c52e6879ccd21b248a62e3e70d7ade30182e558108497942708330672b5712a231,
0x4027d5fa7f71200c0a10304c1805011452d5cc12100461c6
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 942 70 0x8000000000b7ff00000000014ffe0000000000016c80000080000000000002000000000100000100011100190000000000000010000000000000100000000184009000a480a00000004004000080000004104004000001481d980019ff80058000198015c5800e01c0119998012801004820000000000000000000000000000410400008010001108800090001000000000000100018118010008804400400008406800000000000000000000000000000020000003000020001300300003000100000000300300330010000100030020300231103080601200020082000000000011191196d98000000880800000a00cb30316f98000000000200020000250695184000000660618000000000060006000025c6951808022404481990020820c20eececeecc0010230e2aeeeec67e70820820c2aecececeee8ebcebc7ffbddcc00004220800200834c10e38a384eeeeecc4180c0518d00014d14f007bc138410000e7777f7e767700000000000000000000000000000000000000030c20000000c00000000000000000020000000028000000000000000000000820030820000838e20830a802911b1108110313b3b0b23b033b3fb31b1800001800833200000301a0003d081000000039b3318133333b333133200101bb200039b33000113bb01100c100000c0100003feffffaff2f0f8ad6f093
      ((Nat.shiftLeft 1 137, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x8b63a0c62f8da3c729cc8e2147720d002128f1dc8f0008ae3a6fa3a0021389dfc9158661df953723,
0x3970cc8ce4624006799c6254e538006759b622426314f62000619876214d620006298b53d4f0020d,
0x19d66420982fe6462d0018a62d3a4e800962da03e3e0599d0025cac0cc66c00611854b18c00312,
0x1d4bb8be1a88028a2c300d22b888188b40066dc7465c98d8310b22b8b43a86a20805631d4ac41a2d,
0x899cb8e80089e13819fc915f9826268a58661d4e55d89632ae0393a8fa2d4811071e57972b06fd5f,
0x889fd219636f44e8ae2f0c44e001f98163dc900085e0a81b23001cb585bd8ae322e5ba4923c00209,
0xc12ee7732700255bb1c56ed09c9c00bcd1797dd9c9800711bf983250032372e1181b244810480a1c,
0x62f2aa404110945ca400619874eb2a0026dc9f29000300a28b03c10916ae6198763328001dfc9c30,
0x86963c49b76f62b8cb0c0c62f0667722f25ca25897199c99919832972067861df41595b2c218f98a,
0x6799c542426198753a0a0018a62d505400000e0a81803001cb84606c9228411137e202872227f43c,
0x6f62b8c831ca22f960199dc8b829576799c53a426355082800619875394e00199c9991b64aaca55a,
0x5415000199c9991b646c2c3048b4008362d8e84e00dcb84606c92284111380a22c943c86a20585b7,
0x1b2de2b50d424c8ca4007b1e642d0d3232600326671c8862527b19e003049b5ec670006799c53a42,
0xc943c86a20585b76f62b8c831ca22f8da58970199dc8b8b59eca65a589ec799d942c4e00073c9a62,
0x969627b19e42dd97a62a8b40079a19881df0f222574d5678008e84e00dcb84606c92284111380a22,
0x3869e67400960398ad9d0ea1a882010d22258c188bc751c1200e4000ec398899db681704e770e400,
0x97e18645cc9a729001998b59d9a5cc37a41674007b19e42de98aa33764310ec738be36b9d0d029ca,
0x485257a62a8cdd90c63658b0472595466ad6ff288695f1d074003297b125949e972a338d831cac00,
0x13a2784d897f2458198661df9ca94e8fa0989a29632ae03839084209819dcac7496a5f64439001ec,
0x730040020a0e44e1d214011cc0e4007b20f8e1e972a338d8311d00084a317b20f8e1bb8a9e913800,
0x6622a0a0283c00866207f43c88a1e80a0c0020c839eb82800465427419d001cf725426240085004,
0x8c9616f614001eb88e0c7960c0021b8903c8762278e23896028480072dc4585ba76dbd8dd0a75277,
0xcac00675191be2e6fdd06ed715c40072dc46f5618c400879cb6f630890008e6347a21e0020f72dc4,
0x6e43f001fa2224f489b82200091e4136a0c0020a8321b84a0186a060f21d895e382800619877e54d,
0xe282a24297827822000c48e5c30e4cae429158a62d4f7f03f4311c7e1b7a42e1221527ec8994123,
0x310bc50152001e80e2894880057d636fe5777a1c885c7809e3220318be820f0199f48800233a143c,
0xac016b69521394e57dfa6451797de1765f35cd520025a589ec765257e8006662d57c001ccef5094b,
0x79619881fd0f222809228aa330c636a09c971e5797124a24430c23e90815a2df99ec270a27a9fe83,
0x58e0186a1f0f21d7f5e341973001eb41920796200f1228cc318da827259b465c75cc004311c221eb,
0x9712410c308fa42a2d4e09d579ea7f64416b699995517bb1bb0fc007f2069158661df9632ae03973,
0x5380048a828cc3110c000fd734311c2215279619881eb835fd0f222809228aa330c636a09c971e57,
0x2699687386c007b1f34ae120020d549575418d5cc006459945e5f4d1f6548000f22210f2480904,
0x909e88aa336e8318bd61a0a8785260c94199fb289625c0aae32dd738961b5484e0114e001e684a25,
0x9fc0001329645999626232e7b001bd762329e8007b1e64ad0b7da4f001eb53a1a881e54110a7e724,
0xb6a7f880b84e5143d2830026996804ca5cc636499047ba14009ec4e6459997e8300258b68100ae86,
0xa08318cde94963842d8d755df574841ee934519158af973238002859ee839604e041919fa6297c09,
0x58f25779137e5ffa327c00104429f9c923d90a459e96158dc4c95c1981ffa2a837b24f866209f03c,
0x8bdec798318cd0b7a638001bd76e2b8bc31a30008e1f89f1bd7522b9dc318bc1988a8280a3800161,
0x8827d0267f13d165cd7300238a316158dc4c966078e1d885130f2207f5f97fe3d90a459f68aa0c19,
0x9f4520244d9fd7d6646745d117662e31195ab58d00150635500028c5856371325981e37fe1da443c,
0x7815055d5a644ea4e5766367b97d7d66658134109f9500018d0f21da09e40a52b9e1df6340086a20,
0x53a38835507e27c6f5d4a322b9dc318bc1988a828094e001047e72490a455cd0a9e96158dc4c9660,
0x541067ad63805e386a1d0f03f000e558deb796200f0435400077a0187ce5003123970ccace439000,
0x8d1d87262e540007ad0a761e88a94e002308b1cb8d1c97a2368cc31390000fdcb539fc81a457e4e4,
0x5ce378ee7a0c6395cc00a31db8be390c5730014e58e8c76e2f8e43158c0042a3b9e8318e563001cb,
0x5d800761e88a83f0000100a0882e10c8b0fc271066b0a620398283f391505cdeb8ddd87a22a0e400,
0xc49887b5a76c4e6b458d001675fd643a58800257b642c5f4006fd91c766297f1b66658ba8cb0b26b,
0x43df96b4d8546390018f2b95e8e00047d536b5fc0010f456d16b5e75d5f9001ed69ce6b45f800311,
0x32756370962d9acaa45a2975101f8525fc6f0499369f789750023969d0f455ad2c5755d4007f238,
0x715c2be1760020d55d5a5d991c75e477f1b42d07ba9e10b25c9dab0bb461318c4bbdc294a966cc63,
0xb0cbc7a5445d8005d91751142666587b00fadaac36976001856112f9f0007a4b398a8a27e7636a41,
0x5d683138041d1750027f5a5665d98d62e83001f36cda997e7f001695998dc25916698acaa7c5d914,
0x949c81d0006fe83bc166070559ef081d000791e95104e0004e01074010000c4320a62b8cc385f5bf,
0x15591c22621cf0f0025796d98bc16615599c225f949c8a0c000e04e1d25796d98bc16615599c225f,
0x77f085110772873764c49490d2e0c8b8eb01b31059ae46407400195666adb8098c4000a0dbfbc166,
0x728c494a966665896c0c32dbf4358dc24c866aad9d72a9145e02e9e9fc000127f5a4748aa33c3de4,
0xc4b246c59759329001f859d643a58f4cf240030962d9a62b2a9167c04009ab2750dc0ca3b0f00308,
0x5786a4cc0043d336b4420030c108415144100311c4b246c48f59d643a58f4d88f002330c2e0c3f11,
0x590e914d4751400c258566aaaca945003290bc8fc258b66b0a62b2a914099d40ca4041109a763d7b,
0x41d959fda46cda97bef094af3ba9c272af8bb7047140fbd13396d456c58b65d644cc00109a751567,
0x5d62f8d874835575693351dbf646f097e62155b366658c20cb1d00096e83665a997d47001e477d0b,
0x6b9e4c225272975001b7c96f0c7455c6ef44cd17949ca74f0851c006cd999630832d330011c6dcd2,
0x72807a7975002f0c7455c6d33c2262bd1ca3206377de101e8f41e76a78266545eab5d3001174465f,
0x5695d5a4f174c00c7d4744c7a5d5b3666584b939b680f026ae74dc4c7aabc6c5e262e215533c22f4,
0xb0f2b00312c4f13001a268d8f5332a00309ca99a9fc008be36c21ca959bd8ae329dcb7055755d400,
0xc4f11c258b9fe456698aa3a8a0427c03275026da0c2330e32b9d82909975ab455262e2cb0007849f,
0x9db2bc4588c49ed398faadf2d0030962e7f6698aa2b2b9f32b00190471134e52e328d91e994cab15,
0x361367e0008daf015544c21ca958746f54751c00471134b8d91eb2d5d6f015575000310a62b8cc38,
0x25670ae2bbef871662c01df0b107ac02da380c9d5f88e5fc101493389a5edf9001a77e10f7e5ad,
0x5d4d26370962e7f9159a628109f2ac51c310a62b8cc4a0e1761d2f0791447e57500262b0eb636af0,
0x728cb95a41711d9b9d76001999625b03d91cb31dc6d75328be1c11cb68d26367f91410026755d400,
0x968711bee37e400c21ca32c6f8aa33959bd7121bb9dd97e4004e52e2e0bc212da2422b8c8318db08,
0xc62b8cc9013ada968715d4008d9f97e400510bc7925a32c71426c7b68bf040099d6f0001f92c1e4,
0xae5f900166662677904e8aa33512527e8318d9ca5d8006cd7555d666625896c0f6411c32976bc1f9,
0x47113bd8d96b92179218721c27166d4240f40ab9bc00055d767cda93c65a8611c44dcc7225c3640f,
0x9b5424240f32a830c62b12ab934eaccb30962d856698a6112fa0c00c4588c49ed398faadf2c001a9,
0x662f0a0ef679055862fa709f9001219499570af63498dc258b9fd9a62aaa9f2f60014479218721c5,
0xe04e9db008e42c972b0a0cbe1c275bb0098e400bbd7b0b4cea3949030409d683001f96465796e60,
0x635c50718b9fe45109a763dfc8e62f8d94772b04040be1c275026f3bb08d7a638b8d47000310ca33,
0x6619096d470031dbeaf6c6d4751c00634310a62b8cc4a0e2768e4008d9cac13083298d0011cbe0d2,
0x5ad3650de7124c9af6ef00245a8a8e032750240bbd683000be1c275bb00923e459fc8f0023947147,
0x1d779e2abc0000c4328ae33c00380b25797276ac08fbbc740b6839ff11c4b246c567590e963c53,
0xb4375ed5eac3001a86a00311c4b246c567590e963c535ad3650ef070c598fd360022a8cf29c9ef6,
0xc3c6a000741a86a0025b515976c58b59143002f60e02f9d936c258b9fd9ac298a109f8a8a8363c41,
0x61186439360018b6144223c00128818ac74002f87141cbbe2f8d9cabd8380be764d86a1c08f8aeec,
0x3c6aab0741a80023f11c4b246c567590e95158a61131439ab3a400c2f0cc370e67da15f9450018a,
0x70947691ae7cdefbe913349433a46a9716b0c4290b22b8cf000e1c59daf81286a00236c11ca5ac00,
0x8aa337b1fa0c636949ca50c000060b8420d01004001757e5174465f791e19486a55d767cce900195,
0x471198183f9a97b00125485ae44c8381a2051e59984ca1c8ef8ce6d7a5760014e795470011797de9,
0x599a95d99f001ec496527a62a8cdfa0c6367297e00156598f16a5767b218969c8730ef9700fae474,
0x67c007620a465bf7e800559663bcfd685eb539478823780a220f1f80025900e066f6276840066156,
0x2edfd4199f0020d559663f4efa06260e22051e0d000997ea096e9bf4660d0019f7e0997ea2784e06,
0x465fa002098e9ba6fd19834007620a7ea8c491fa0019f5720d66156598fd3bda96bb0244e0186a1f,
0x902064709b252e83f400559663f5a9458fd001fa559667e0fd3bd24899eb7e0007ea0dc8dbd6e9bf,
0x73400471c492a4b042b0b34c567c004952172a2e8d9bb0c62b8cd9f7e0fd64110459ae6e9d89c548,
0x61d868f98c082ac630006898f65d327e0009799f8195c90201869c46e9c16243c88ae5af9cd34d6f,
0xd22221e0d0011c7e9ff8061a0f02f88ab00b68a03a7f6323e34c20ae58c002ffbf4307e80003a7f,
0xfddb8aa32565f8c5713c47096698c712517fe0d9fe45a28100b6b0734008faa3a64200283a882b9,
0xa8c004583f97a8347206572408061a6ea2a2daa20023c92a4003c743c6b9a0c006619044116735d8,
0xb347eb8e8b0be1a0a2ef0015c902318ae322e5ba428fc7f619bbc004651c8195c90201869ba8a8b6,
0x8061aa083c6740073556598ef6a6a2bbd4e51e19881de0f222570d48f97b5ec00966a3bbe065ee3e,
0x2e5ba74206b8d0ab34fc8802f3f40089e1381a09899896240076e0a8519d6243f8ed56565bf47206,
0x8199067d8900156585663bd7b000fd2c0768be36729095ed9d6263a00dc48c5cb8ae325596696430,
0xb8dca2c1258240089a2973c208fad603dcd00189675906fc03624009851c8199d000997124485c03,
0xafab12f0d3b30218f80f9feb9c4565557146d5a85b535200498ac80002d6b540fa88008cc310c236,
0x4d4f020ab9448d85c4006255c901c46fd7173661471988061a441f80f22265315a89d273dae49509,
0xc259a6317100165555a83b8f056ebd5b5f062400749ae496b12f2cc0863e90c0f9fd65555b56a16d,
0x5c5fa2c1257494878e1d8843c881de2ad275c400804e58683c8762278d715bd27520d32c0768d989,
0x736013961a49c3c8762278cd352189c24b01da366698c63000945fa78e1d8843c881de2ad2773400,
0x72571001d273d25a087663000661107e1945c58c6b9212c1fa8061a0f0bc876cc78c21aa1710016f,
0x9d9e3082a873400641bf8298c00119471e85c60a8b2013961a0f21d889e36316f49c78a10318da82,
0x8ac180016fb5525521ca1f63678c9b876760c62bba018bbc001d8878da2272878426d50003c0e21d,
0x781cd86a20bbdae486b11dad58bd5dbdab908018876a878d710000f03a3eac02119eccbd8000603b,
0xb562fae40f03a99ac0308ac288340a78e8d83400486d5576b9bd9cd0015c5c499710504411682896,
0x45a0a259e856450782760e0d686a208f5cd6ba0d495487287d8d9e3ae40f0440ea36b00a09600076,
0x972693f71a5ee092018c5c4964651c7a2065662c661107e8b0485ae521e338a1d20000265c416910,
0x5597100252861ec50c002591797dca8d9e98cc313f400645c895c960015750d7e99e18969c873257,
0x660dc21237a24e5060199f688751bd9de09001ba725797340078ddb88579779cb725085f800739f3,
0xa69e6431040410d3145eab60900156c771c53947865de834005c56f5f9487350a77a19795e65590d,
0xa690c410103160590ead086670015c8260a83598691485bdeb78ddb87621952995e43c86a2077a01,
0x5383f75147866200f08387622808d48fa437e46a99c0083598521eb78ddb87621952995e43c389de,
0x866207843c20e1d88a023523e90e377e46a1a80082a677cda455a6700267565d37ade152198c771c,
0x5f9484299877a1c8de021a8007ad4842998796208dc3c88a027e40055b1d835ebc71d35210a75147,
0x835c52d6606458c5c5346604f82a8f7357e8dd0a395ff44c6a001ce6920a5c40099d717346a7e559,
0x1e1085c4318ce844892200236a09c95c4007b125485c27a62a8cd956ec318be36c1030b806a57209,
0x4885d4314b1795d14a1a87c3c889de80959392340fd220015c5bc5e4354b1461a87c3c87622779e3,
0xc6979824007ad5978e1d884e27790c7e40048595abd22661487ad5978e1d8843c869de1450c48800,
0xa2555a35ac99da85a1f081cec9ba070017f5b4f0a3400689a35fe89002c8449f02095b99c0071db7,
0x7e91080606869945beaf0863e99f11a2715c4f1ac7179c7a07c82070030966a7f62d8aaaa7c99c00,
0xb66094651c706df7a159c86079ba068b173541220016f21e1d889e35c431878e549e841e26e00198,
0x652af0863e90c0f816b995087178308cd254347d1e2799b800945206520590eaf08607001c4488b0,
0x86aa78d48aa087b5400876210f21a7785106d04a45ffaa80081deb7e5e3876211683c38a2077904,
0x17ad5436517ade3876219503c21e1a881de0c233494511e10c1f4cf8be790626e001956513d4f400,
0x8de0d0031ac726e00122829984f6af0863e99f11a2715c4f1ac7179c7a6e5655c74f1f488009b96f,
0x51e208dc3c88a02b540055b1d7ae6e5383f51f1b86620751248343c87622571d33523e90e0220ce9,
0x4320590dc4c9660161524880050cfd1aa5f9b59195e5b981227146a00159571d37af1fc7a6e5383f,
0x738ea50d5abe0001a96cbd8007aeef5390a391e87063381922962e00c122001e577a19bbc0042906,
0xbd95a7aeef4894e42b1a391e88aa330c62f8d971065c97343c86a014327e71325980676453948800,
0x4331c7921d0f21a146af63152c2c0097e1825b1c001c4c966054b0b00258b8030c100082ad5be06a,
0x45dc2c90006614894552abc21aaaa87903c86b1c8057943072c8c006315254800705cdc11985230b,
0x808d48fa433a46a002ef5390a41b1a7a22a8cd940c636c2f2466152c8e07548009625bc103064655,
0x488000f21d792528e4e90020d489a41aaf6569eb5495cc7f1e9b94e0fd4775219881240f08387622,
0x25090792f5bd40042952880ac489437a5c2b82390003c3a62280952000772b279bb08b242329dc15,
0x1ba6f632c90006fd9000f23001437a63370b04c2c0054a201dd229e5e98a845bd8002e4868ae1d,
0xc9003cab15c4f11c9e3e90c0f9fc8f814d61eaac3a6209e676a2833286fec00308e40011c7eb6b27,
0x711ba676db6df290000381f2900191c8d34bd8009625b645174465f7870bc8d3467474bd639bd906,
0xcb400bda60ca48688b2c71003912174f60590eaf0872c0019d2bed96de1781a024332c00124ca5c1,
0x69003cb5cec91bdc962b50d162de55cb8008e72c6605890c03cb5cbc961181a0544f2c0021389e06,
0xcb16cc2d98162438460681513cb000cb0b95690a50dec636027f61ccb0005655c74f1fc7a6ec6f2c,
0x96d9145e5fc2d6c56a39766328d490772dc949c28e400be1c4c91bd72f259822b8c9910c51797dd9,
0xb2cd19c3286b30001981609990e6000f2372e1181a0544f2f0019dcb59096d98cb000cb00369198,
0x2cc01cc3425234000318c48db000b33200255bf9ca8d82ccc400819134e60590c7e956fe72a36,
0x97f0b568ea785795b3309ab310c2333422f8d9ca949e48743c21818880ac4190a1f27609ca0a4639,
0x87334001a4be003ccc00bda5b981c400e4485d3d81643abc21cc000cb239c6b2f9625b32991c8d17,
0xf08606220490771f279cd800cc4308ccd08be3672a527921d0f08606220490771f279cd400809fd,
0xc4689c5713c6b349c61771d799b33550cfd8e4005696ccd917cd735001c894a55790c28762f0c233,
0x825255226cb657d8d9e98aa332bdd90c1cdc067100239ccef6cc25796d9dcb53dabc211763e43267,
0x982af7142117a3e4354b476678061ac46890f222c54d3c4ed2c697971ef60026184e71642577b1c7,
0xbda2789a0186a1f0f21d7f508726361a1487b25f9b591982a2716710013dbd99164134bd80095e5b,
0x569434f40044534655c7abc2117a3eb051d03c5bae333001916fd34cc0007132598134646f600271,
0x1a16c5214330a714f4008993dabc2117a3eb066703f11a26b8c545bc4d0da894bc685187d7977c96,
0x46527726360c6332d96ca10789c400bdb3095e5b983334f5c747116979c98da01868318cc3c874b6,
0x790bb4ae71001437a62a8ccfd6ec318d9cd7340095e5b9819884e2789a298061a87dc716c3c889fd,
0x8703322eb59dc8f8f81723c00c6979a24009c5916fd1797d1c985198061a87c3c875fd7355a5b1df,
0x888540ce197f5df4ac8f001e48743c38e1a4e601a8800c91bdc4e2b8cb112e4b77650abfaec7f619,
0x3422f8d9ca949e48746038c18b891d15c659daf60008fa26a2949c2731ca8dae20c4d0c02be0d61d,
0x66258645174465fcab0bc555a5b1e123e6abda896f62b0c4b92df08955e4875c2182e223c00cc430,
0x6f62b964b92dd0abb1fd87c8b806774e4178f85e026b44f400cba39902f85bd3d9c5c472f258ea60,
0x22cbe880329d492026c6bd8008e508431ba8a8b68061a9c4007f4aa866390013d986a34f40072f24,
0x966f80013d6def3ba8afbd9cbc925942a394f4009c65971e5cbb4621c28b9540f72a2e8d9ba428aa,
0x734fd8cc3167030b8ef8465cb2e659429fd87e014e513179ff2d2bca3c284f4006dcafbb50a71e39,
0x6f62b2dcb9429fd87e0144ec97fcb406e8f4f4006ddc7b66592be718e724429cd0011797d3d50de9,
0x5ad3d001c795d91bb4fdba8af491ba7262ecb80050cfd3f400a8e5ec2c004f59195e5b73663a8f24,
0x219246ea2a8d47c062795ac00572405bd3d8f30b6df2e96671b659145e5fba9437b1e98cee30c430,
0xcc4006dd6bcc10cc91bd8ad0a2e730002028883c880ac2aae3b659145e5fba9e9cc0008f10c80a22,
0xcd4001092c6c5a563981ccc0065d8f10985003096698561d846192c61000c4555593123f9a73e518,
0xb8cb942981644b0abd216558100111656af61731c259a61d86ccda7cd50e6bd9660581001a563981,
0x97de960400982af714206554b484e37b2bfae40e6140032abc0428b0a21a0f03288a368082f8aa33,
0x56ca3a98a97914b97e187166064585000471fb27bb02150cfdbb981432028883c880aab8d8564517,
0x8ae333ea2e1b8fa001645fda3620003e8f9460fa0010ccd202889d30f08686988521ac69ce643d12,
0x4907523a2f3e800cc66d569e4c70008743c21a1a28ea6a45ff28c00c726d9b4003f5ec9b73100072,
0x97f31521ec7915a28c002e4862be33889e9bf83a0d220cc40095e5b086af65521c7010af06b3ead9,
0x1b8e98810a2b0d000206cc00391a4b8163d90d8192a7fc4712615886b1a73990f4495b28cfa64517,
0x72c728ae3385cca2425c9b6ee3f55abb2f53409694b1c30a1d8d83c8806e2b10a2580045cd08d9e1,
0x435c238efa08aac343116231269db139915b456e7d4e9003096698b62a7c340006b1a76c50f30800,
0x949c2656faabc2108e3e88a671de206208330a463e8007921d8843c881df2b2ec954478f9c502109,
0x77cac1dee3bb2551f04790dc59e50d07852abce900108228fa790e98762b9dc318bc192280049521,
0x99e7f656982280049521949c2656dfabc6e8b8218fa67c4588c49a76c4f9454f90021d8843c86a20,
0x71c6bb64f9111e48748a218f9002189c9c53a400228f9792213a5df4310649ce08fa431e8c271588,
0xbf94800077352208f883918c2623096698b6284263f35439316ad12000af1d62fba88e3e80095e5b,
0x431063823e30988c259a62d8a1098fcd50e4c5ab1080052112882220f185001ba7262e604002a8ac,
0x485e98cc318d99c1c2e32bc6b95d91309122aa228803c108004310666cc330800568f9645113e985,
0xc8099d4f9000fd7b125485e98cc3167070b8c6b2aa57881910f222bb5126dcc200181108fd7b125,
0x1108a1d48e8bc420019145d11522206143c20e1d889b771e5c790d48faf3bb4be9480f22dca8dac6,
0x9799196e0681643b24212280028e5925b2d9a0e910a176df2e10800109083095a3e65796dc71aed9,
0x4e5d30f21a14ab4af0100a28b28c0056922881e1bd55228c0096e6381913b260590c21238004d110,
0x7a6330c4b96352b819e6866204e5df2115d3080028d433f5ec7a6330c4b91c8b76718d81b3480a22,
0x428f3228004f442674742288e6451797ca33095abd5063a6438165925842000471faec3a40050dec,
0x8ec8a4760680a228a03c8682814a8bad0102580056af5229228803c20e2244e026b8f38dc9600106,
0x1c8b7966e380a222aa200f0a30019d23874645174465f258fd7b1e93c5768cd5d0c4b91c8b73fd9c,
0x6ddc794aed73cf9001cb1c8ca8ae5c00c901ada9bb8fd407003a40081b3000e466a5ae444c200233,
0x3d9e650d0d71496000f93f5e98cc3167070b8caa1ae20bb4836de463e400569488803c20e1d919e4,
0x143741174465f7488a7a633420b93a400258c2964e9cb6686a5174465f6b8f94310642083880fa,
0x7a63374831be19cb8c303a400ba8af8e6f6965cb3e4003a4f93a40095dcd3fc0045d11ba88a2bcf9,
0x44e014480096e63a8dfd8661f6f62b2b20144ec92d1ff06e8f3e4006dcff6451797ef33a4f950cfd,
0x239ae645113a4002595c900e9487246f62b2e50a3e5126451125800a8e614840072e3a965ae7f61f,
0x3e63c6df2e964c2572269c5a9ba91797cfd7a633b8c310c19c1080090217308f9001214423c90003,
0x23c007b1e942c8000233b8c301a800004028220b843220e718c64042006a23d56c766ec6c42258e9,
0xb048f0026232dccb0641385056b8c6b3c960019996266ac80f9c5fd866b8accfc1a880989c516e41,
0x23d916a55758a263bc8f0008f55eea666399988f0008f588ef966269c5fd8661c3f096202e31a834,
0x2bddfae06a575e92111a450da23c003a65a258ef258007b0808a90b764e90021389dfd87e0130800,
0x431816ea2a964b686a0123c0023f1bc7557309a9258fc866207f65971d813be5c4926b8b63e90c0f,
0x21a223a477865df3f4004210c60606964f90015c23c8f001bfb64af491ba706db258008f0ff23d08,
0xacebc314fd001b725a3c23f2d6a4f93fe599999955cf13f55d23c005ae063fc0071d813bd24bb66b,
0x26da0d03a8806b0033480a1c8883c21a1a880a5a98a941cfc77d5798a4166452960cb7140f042bf,
0x515170000d01e2f4480077de441d1100072314fa8ceb04907c1ac6e8da79ba844ab00da800503275,
0x5e8521721a87caf0d61d8891b0e911b6a6204c17118cb9dd469ac938bcc01ac006d4e65b922001a3,
0x9acc08bc9424d461180055d99c75a345e5896f1b5b9366298603c1063eac4790e1ac446958eaf2ea,
0x68d179625b5b98a6181063d1e43abc6958e1485c86a1f5e91b0f03a87622b691104c1711a629dccb,
0x119906525babc21118003f564430741acc024e5aafc4631446001ec679073000098a417309300199,
0x808a38882f880192aa77b788b1ac0023e4000e4a85e446a6066ba058f64392d149fce1c455dc4922,
0xc46b000466cc6b572408ea2630981420460032d00db7c91cb6f7258ae590c4b92de2f8da0642a28,
0xc7557588ef3f400c963c28c001af2d00dcbc956123c00572408ea2684e2730a0186908724b68da33,
0x45c0032c6a469e9494002bcaa8652077dae41d1e0010c4220620e207066c79af732d0d3d91700161,
0x47a202115d478008e5fd8661c495e6b04800d2e34c4003c55d45d1e4966c80a1c889df21907481ae,
0x3bd1790217911ae8164330046000a345d5c4790c421c1bdde93da334747345c004c66c32d25474aa,
0x808d54a51e002229e42307ee245c006419496eaf0848f00046c6a6e23da96ccfd641a499157589ec,
0xe4a85e4481a058f64392e7fc448f58566c49996225896da76b0e60419143ebc6c96e3851d37917,
0x689a76b155596c87c9360010c8185d20e209b2af651202bed9824cb9c9277993400161964ff4c400,
0x32d25474af0b0aa8be19880844803c8755d6508f8f91199d365fdb26b54643cae235585dced4f400,
0x202888864808f816435140032d3d1b06a201e68662077c835754b21143000966dc960031a5e6e4,
0x4d000c8e5771c0385e4423e0590d310011e28f2d4c59095e5b665574d096c69795166c32d439c91e,
0x9ff116231269dac3990f6c96e3851d450de6553480a229e486490451f22a1140043129314d5ab517,
0x6de71ae2b3ba86a16e62469e916c004793159999c765896e66aca6e646063fe4b00e44042058f643,
0x4340f8f8e13fc00b048f386cf52d053191e0006ab8ec10d0ff001666671d9625b99ab29bb1b03d91,
0x1b11e000ff9b0cb9c93d1b06a201e979a20508b62114b3fc008e5fd8661c87c78804ff2011e32ed6,
0x96f1a71d995e5573fd0c421c147a01868b621233b7c731b11d114009b0cb9c92779a202d8841a91d,
0x28f246f62b428b928c009c50c4206a8061a2d8a3001bf6625b16c001155c9006b5bca316dbf25a57,
0x1a8782b2012026232cff4c6d804028a2ca3000e117a3eaf0104c40005c098f91e002b4b5c5e3fc00,
0x50195b2d17178743694b4c400572401ad6f16d66586596671d9625b6df1b644a38e5fd8661c87eea,
0x80a1c889d30f086880aa2b2ea1aada22d314d262905c5acdbd1d2329de79054aa001df2013400087,
0xcb25bcbcaa000a32ab23cb25bcbca300166586596671d9625bc9e3e90e06c6d9103e05919046df34,
0x22e752a80057240189c7605b7a2eed4200f32cbe22d1d3367524809b1809000aa9006b16c5b00323,
0xc01a755140050dc5939ec7992b200afb8caf0026249de650c002f88b9d531002c643010478be,
0x81883248cc881313e4af568fa515487166246927785c277e21b8a78070090024e95aa97922177d48,
0xa1e821a6200f0460020d5984500046114a316d666671d9625b9bb1b32870646da027278f80faccaa,
0x6cd8c95e5b829997055758adf7cc6c99046000456325796e60665982655758a0a3910c1cdc781927,
0x70527b7c6c9911d50e19881df2115d1c0003f58c95e5b66557589f3991a91b20ab7dc116c00118fd,
0x6325796d9955d621cc7088e5181d9423d5c5bea8abdff21c3c86a204ac5106cad4328f2d04600325,
0x7a1c18cedf0c46cc0d3d99096002343903f1c00083a516605b0014e42906c6a6e7a2330c44616c45
]

private def ch_1_1 : List Nat := [
0x3c65a90493740700018cc965b1c1996a557991f31c0001158c95e5b6655716f2571c706609649289,
0x1c000779f48850b78df649046000097ac46bbde58815c0f222808961c20e945b3024001c20d55df3,
0xc9851388e18fa43ab47ba5e7f259a26d565228005b56a3c16565d934f0960003c2121d451e36b920,
0x595b26b50f264006a6647b1f1574461c21a881e63a50742c808cd626b88a0c6361cd0478e1d3111d,
0x9516a5fc716c9ad7c8eeb38a30016f3863e90c7b266af99c51411365aa8d28c00652979fc9669da2,
0x23c3caa0a3001e38743c86a20798e941d0b20233588318d8733110d28ce24119423e3e90e6781536,
0x6508f90eafaa0230f08786a204ac1b2b478b8e8f0da7906235ba1d8c6836001ec28e074912093e20,
0x689ac5950f6c8360016aa34f9000180527627e9444811ab0af002aa806af411942a80016d24481ff,
0x8d912044afab2e81131a0d8000d9e38743c21e1a880aa950ad1fe3e90d071ec99abe67145043e5a7,
0xda077e45a78e1d26c500f08738a1a881042a99423e43952af2b41b41d0ba44d79d81a27edfa506f,
0x11000829982283677a2178e074816f6508f8fa673e5a7689ac5950f6c836000a396a641b1c8b6641,
0x8fa439e2670a41c8d8445a97f6c946401eabc6fb1bedf0ccaeb450f976042280069da26b16543db2,
0x68b1555565c4f146c8f0456f07464d264006508f8fa67110f9110008661c885e349120781c16508f,
0x6b5a56810e609ab2a80069da243d2f6b5a56993b6099228c00798e92023349d621cc9f003113e5a7,
0x535a56810e609b02bc0061d939094f629a56810e609ab2bc008f899c259a9fd8b62a4928d3c53d93,
0x43d8b909864b1a56993b609963e8006c9ad43caf00096c259a2bdb26b53c258002bd3c62d9790986,
0x5bc44481e38743c86a20146af27e5a991c82a8e191c9669da22bd65c259a3e9879098b628a325800,
0x491e0762732a80025b34258008b17328c00432068b16325800229de43108259f917520abd9422800,
0x1d92b3e800228a32596f2a90c8061a0f21d889e3a08315f684824781d92b22800778e58848878dd4,
0xc44f9c4f15c58e8c5d040023ea2c7f400008f68a1ecfd0010c8061a0f21d889e3a08315f68482478,
0x8661c884881e1e36ddd4b657d8bc33a0819060879dd0742d004127f3423dab0d702288b85d822800,
0x64ef0abc2117243526046f216220009fcd08f6ac35c08a22e1760fa0008a6604f28c965bcfa778e5,
0x872212207878db7752d95f62f0ce820641821e7741d0b3eb11c4f12c571665f173a16d5a88547d23,
0x3e8004008843108804f8869e00f21d889e35c4310a633a10381e276435050824336888001de39619,
0x10c42201869e00f0848762278d710c4298ce840e0789d90d4142090cda49000575f196a64905c8,
0x6325796e60665570db2571c8a3e888661a91c220991ec7984642d087d836000a3259242a84f22088,
0xa265a6ea2a200aa000cb31acf258003e5a7688af5948a001a9992f77a4f68aa33475d91cd6222000,
0x212222a905450d58fa4334ec1266673400f07aac2a800228aa3563e90ec199c0f07ab82a80049c96,
0x3e8c08fa4399c0f07ab84c40096a7232cfa0010c421c1220442aa1a8820127e6c9be7232caa0003c,
0x26400415073863e7b2c103e5ab58cb4f4009b1313e904a24cb1c542c05e94f0008661c1e13b0026c,
0x11099229313855f2590d4ed9e7f672110008fa43b040f99eb8079310013d4edfd9b1314f0fa264c0,
0x42e33588311ce36434c4210c886acfb42010c0f6c048a0019e79a3e90e20b048403d1dae0da22800,
0x2640043108704882200041d1479a202108a000aa111a9991ec22907451e688084110006b88a200e9,
0x1a9991ec229ae223349b099200e942e33588310c23625b013110d3d8c8b4096001e640a208883c,
0x8d8733112743734384843223e86a6c1a899652674d97f5a9b22bdad2b91f26400482d02a0e287499,
0x5f454bc5020011d52c5dabd94480542a9e98a86a7646c588aa00142bedc12a800200e942e3358831,
0x81b34431080026c3e8fa001ec2653b79a200f084875022aa6c7f60643099000aa32caa0028982729,
0x799df86496002179124023e0590c8f0032571c44259089b0fa7b09941de68803c2121d2a90211000,
0xb928b3200f26520b405d38a22abe9e34912ab02007a4326400652674d97f5a9b22bdad2b91f26400,
0xc4301ce36c050d310f6322d0264003e9ec25907200e942e331a9620c4301ce361b06349d0d728c4,
0x6b9620c4738d90d310c8b42cf3d830c05fd8061f110004226c265a9991ec25907200e942e336b962,
0x240899bf95dc7220006425796e606659855c8fc95c71115d2656f6a488991ec25907200e942e33,
0x91ce1110007b19e3010b3cc360000100a0882e10c8839c631901042025565643611088cb403c9409,
0x3ad5d904ea0d959c7d16c9f1e9b8880022d111ec678c02010b8ccf40c636434c8220009a5cc3d241,
0x1ec6788042e330c63623e2d1ccc84348f0019964658c11390c1c1322da45a8911c8f00088665ce,
0x8ae3332dcc961bd9072fc68e137916704994a4d588a790f07d1f2e59f41526400cd202566791f099,
0xc9d16220005b13933689c93274588f0008823c996667b96289c91bd8ad160c047b68880022d86e69,
0x720e191c990025c67c8f00003711cb98211819138a20590c8855d5a665919608f3a959c7f1e9bb24,
0x1a46cd574425e815946ba4381a2d300447105a9288f26658086cc38493905c82a80032c0f98ab9,
0x8f93a4171260386694e64732e58349f8595020027f612c43e8006a0af34800732699888f7208f,
0x3e9027b0c06788042e330c4738d90d728c4384c8576ad08658c107118dc1b6a8b05d45a72a98090c,
0x374c06788042d0d8cce1334318d95d728c418eada2d17514d4aa520001164425e815948f64381a2d,
0x9d433aa6a122eacc140701c00258632010b8cf04784318d9ca31256ab4b907d599d8a6282914c400,
0xf07cad14f0005957f68936000964c5070a80021220798803a50b8cc6a370318be361b02a9e5ca,
0x51605366cd0a95d01d394346c721e68803c888d3ab0d04d9b26a0d243dac4e13cbf158801fea902a,
0x9227f4d9b26a13c5a95568942000d9ab0d04d9b26a13c43d6a6b13d0011392d94479208fa4303c10,
0xab55d1b407a390d79807001366c8d22bdad4958f47d552b94300107259e68815d0f0838888a34d3d,
0x6b63847d31001e62006a0d4338882a0002a8185d3823e90e6a03d4250e7f9164847810650d94c545,
0x62e4562ac24781036545ab2900aa19a387b574964d2333a46a0c62fb9c41241316017068942000af,
0x7f949000d98153dab26a20cd01b1c84d9b26a13c43efc561ac7f938a92005200050f0966b0a9fcd0,
0x79a20575690f21d88884228d352113502062a26a1b1c8a91499fcd0b08a8001366c9a84f10fbf158,
0x34e754e44c2a0001c4cbb6807710a83019e50d0d3855d18e8b03e7f8f54201c008fa4303d4241c96,
0x27f342c2ab0d9520001ed429fcd02a2c2364a8003114db132bf1563d420027f34245a3aac0400c,
0x1c007b0078b562a263e90ce97540f259e68815d0f222210a8228d3523114db126c8e77b9a8b4407,
0x431989625b328079687132e69989c4939c89aa0644ecd92e0590ccd0410da2c630a21a5743c888d5,
0x9ba89c78c572ccac7f2092d1692b347ff21040728cead1b8b28d85286a1f1d4b82f12ba3c9d2a000,
0x9ba89c7872c7f20c850c000cb3111dc40cd2f00098ad49c0cb819134e5948163d90ce16115dc4713,
0x8f64543548478102d42a5168e524008fa4211cfa52c0003e7f8f6455211e0402a51710a382e52400,
0x4e4cba244c516da0c2337a4384ba762794b0009641c8042e330c4308dada2f10cc4f1152c0f9fd49,
0x9794d0014b8fa42384fa4e4e052c0003e7f3423d914fdb09483647b041ff2802a8828e978843291d,
0x90d4f212207988042e330c4308d8bca24ca4425e814070011d4e4cb81a89978ca53c0038539818e0,
0xcd07592c10ab45286a1f0f21d77de44aca8000076665896d91cab152a1ec5255d5a48a52f11c4d4d,
0x4addf87e78148298daad31149000542e6e2cc898ab549001cb328728cd164425e9286e8d99431606,
0x1df2fe1c9d41352c00459109799481b347fe0590ecda45e4525118661c0d28f2c8b48ccb200149,
0x219ff283059d9520c62f8d81472aaca7112352a0429c11f2e01f0008cf001f02c8d90a728d4a7152,
0x428772b152b6952000310b300560008be36065ca5169c54800380dd1facdb68175154b41de487691,
0x1f0006c96b2b9b647d23941f58123f5cc0043d157d665b46045ac0041de4876910f086880a09d8d6,
0x1f2431ea05367059a9588d9ca549df8661c88678790a0a3cb7c0033ab112a79735fd6e6b1b12151f,
0x5480003c7c1f000534dc90c7a814d9c16769e4a0a468f446192df000cd735fdac6c50f47cae2dc00,
0xe13807e44ecdb69941f1588d817311ca5154bab69c14898868d4b883c8749c5247e0023ea2c7e,
0x52c00814d9c166a5622f8d9ca312ad1489845e1ab883c8749ca794944877ab2aea581202c0c9d549,
0x5480f1fa435252d2dc7c1f0006554b44ecd56236312ad1785287d4977d49002061766aab5588d8c4,
0x3e9522a0008f47a81698979ca8d8ca5626a1f800c4555c4f14c6a6ec7b1f2a28932c633351a784b2,
0x45e1a72ae20f09ca780b2cb1ec7ca09d8388cf041f8009bb1b2c9bd252562c800bd277048b20027f,
0x2522b2700032c633351a784a88f6429140f34148b09941f87a814d9a2861ac2ad5622f8d85e14898,
0x14826ab4b20025e3ea3d814a8000caa27278fa4303e7f1ea05522989a9c25622fb881d875e4c20b9,
0xd6ea4cc002e4948acb70012d650a832a89c9e3e90c0f9fe451e9480428aa61c2b881d8751187e78,
0x2de56218004cc310b22b8ceea24038882da2b02b42886252228d41205675218008bcb74cde487414,
0x34245522c20407a8168a9a8865622f2df08791dc874140d6ea218002867635886766328d5bd6f895,
0x40dac40c000501db74b7001e12c8862c8004689c7848627000440a82500032a89c9c748fa4303e7f,
0x42ddf8661f1dc2b148a5a4a75ab44c0962e40ee69944075d23455e26da9f398d14a077001fb7dd28,
0x4b8d6c92791de7628426ab45286a1f0f21d444770009ec7f1ec6d330c42c8aeea24012b68b7875e4,
0x30050ea75b6817014001f07e250caa27271d23e90c0f9fcd062e45522c2041941ea05a2a6a270b2,
0x652058f64361311c4f1a9ba89c79cb3287231633c7e4a92d161ba36cd0101d42c036adbaaa014a1a,
0x784860140036e769e49e096360cf1f0c62bc7890c6edaba82b04a75148001de62b527032e069ad13,
0x475394514f32e061748313220657131d25e9c311c9e3e90c0f9fcd091548b08101eaada28261492e,
0x8a0318d8c801c006671d9626e32b2790e5981a0544c07000882a80755d5a5b1999625b6472ac5405,
0x68d384c96e37c6e001668b4f10d8931480001d57599b33c4f700d5d9891d469cb258e93e1e98cd62,
0x1b80014999c76589b80f1d3121b988535ac3996e6c9a347d557aa3fadcfe6f22b148003c5225918f,
0x9bb1bc486e6b914385225918f68d384c96e37c0700188535ac3996e6c9a343d1f554ae7aaea8fdb6,
0xc004591097a0590e2d0d97b905cc7225ca0c52000074591097a3c2a20590e0600e4ac445255f1d,
0x1d9155d663c55d149b33dc0372d61965a1c922b818b944e2842a0590e0288a2d0f21a880673f10d,
0x882ef0f0838762274e023523e90e375d407001f36ccf79a60a8c62b8c8318be0f01400674055588e,
0x8d8b01b1072ae20212c7042b0094269d852002ef7962059c847f8ed91f07720520014e0fd4775219,
0xa3c529fe45ac41047861516b0ab68e7211779478aa452001366c8d26a10f6b052429e835a331a831,
0x4346a184cd1b2b014800bbd0a359e09d8272828f19c009a6b9710525a450bbd0a359e09d85200063,
0x4812b3555dae46303d5214800794d4882220f06e0023e90c0f366051e8527b06774c6325a8f20107,
0x66258c68ca5887132eda148520011341883881e51d00065052374171b90a7a233c106a704562c279,
0x712518163d90c75a2c63574e1434d52ae228803c1d40003e7fae536384d2436cc3542145c7500007,
0x1a8302c06c1d47790e0519e5174dc470496be507434c8312b019c003019e42d0d320c4ac07700269,
0x19c0065052459e80fe33c68311c8812d2365887319e5cc0dc81b20590ee30e87f882417964f14800,
0x1cd272acadb8c5200052829c419e0590c75429e88ce1b67a121480079602882220f075000e48dc3f,
0x8cc6a204b04710720e202ac7c0020a19e06470057123c1f000114524651c7a03f8cc838831a79562,
0xf222ae420b681704e751f8007ac74149f33c65a57641731c8972691c463a2c0fae47c6cdae459e8,
0xae4861f8006c9a86d532220005956e6898f16535218003855d905c89707118dfa334bfa2cab8800f,
0x32c73972ff1b0860025aac6cc3d87e32c73972ff1b07e002694247e8fa7f595f8961fa03cab88084,
0xb949e001655a1a263c534a9354fddd70cd88fc9c0027fc3e8e018940025c1b2ff0c636c0dc923800,
0x27b1a58886be41c9d89cc259a62d8a2a1a263d32218002a1306998e608a8001b4681822a000761ef,
0xa450c0e5132dc1be49c0011c7e508174db946af7047e7b0367c5f68fa4341efb119e6866200f21d,
0x35a437207f9049c002609a4448f8cb9627f7e165278007b0367da4341cd9359e6882760f21d190a6,
0x3850db30d545c860025897021722cc904e12a00096962c69ef27800272b12785a71050952761c65c,
0x63982264006cd16441e0651ae220862789c8163d90c361105a710a832c71a667f03c9995d65ae5f8,
0x374008fa8b384a48690d0f222354d10023faddc3581b96f2322c800780d69d8aa0028aa149c001a6,
0x2650e4c1aa3d8008fa991fced0018fc392c6383e0030c0f83d4983d000d1806fd398004ec7877a9b,
0x3f800711c1472e2b801c86a011447e1f8000f038876760701c000e1416cc3542145cfc0018a99df8,
0x3eda1f803ae2407107e001e02187e950fe0f08786a2041e012fcdda68060411e9d47e0021daa1e3,
0x9fd651fa57abdc891c8486851471c414103780863fa7621c2307cdcbec7e0000390103001f896071,
0x8f92296920480007b08a4880099262ac4cb1ce588ce7f7e155595b23b8f0b01e77a923480003f23e,
0x422018683c0e21d9d9e30a5714cc001d8878768278d2c000038ea294a00082903498006b994450e1,
0x52400279f124d48002621ce2b8ce244cdc4404f41124345205212204b1074ec691e1dea01470011c,
0x53c0032c0f9a6b87114f001568f17b4854d0015d5265a905cc7225cae47118c0fa2d4b001ec25907,
0x1f800c11f895edf1b161002609a5f8960cb5480000d0353594ac4fc8fa7f5954f962c17e2603bc7e,
0x3d94f0025a53c7e5597b0fc7e00194ac4fc8fa7f595521f87c7a233585c13f83c21e2041cab2b6e3,
0x55886aa194706fb53c38072609daf90a63632dcc961c9c0df87fd65a4e7f53c008cd61c1165c259a,
0x470e5490006b88852c7e7b0365263e41de68803c8762234d612794f1f80000ed258400781f37d9e3,
0x1c472e694b0cb7325c41e472f53b2122077878a014b0022c28d5028c008aa33c11d886ce471124,
0x10c00710f49a567000f128e0542243710445900052d1c4ccef7ac678061a0f04353c00490a34cd33,
0xbbd06429e07044353c0057641731c8972b91c46303e8b3bc005914f59d1c4ccef7ac678061a0f043,
0x869060f21d78d4f0014f28c4344e013961a4183c875e310c0010d1952d6710c00781c110c43001eb,
0xc567000de36a43368001f1ebbbd0a7a2330c43b5c5630011353d50000e4540a358eef39000804e5,
0x8150816a439a4de5cc00730da52e474708486a0152c009a5c4472013961a49c3c8762278c785c684,
0x3c0e21d9d9e30a5715cc0058d7352e6971119472013961a0f08487622435e31e171a103152c00,
0xc697386a208067d5d4198be35ba0150767619429a5011036ac034008762278c785c50b0a47d9d975,
0x45919711cb86e698cd2c32e5813e9178d441bc7da044f001e07052459d3332dcc971c472e7a9812c,
0xc6a790f1161587d9f6e5054150004313c0d7aeef7a2330c61b1ce365c5c449dc90f2201a68710c00,
0x13c005920581a434e4e110c0052c431f16481606cd10890dc43861b9a62b8cd2932e586f4d588858,
0x7323310c4f781e8034da91c8486a208051c72d2c41d3b1e06977a800340003547034004591913cf7,
0x2005ada058005655c1f0150000d5655c1f0f17ac67818744e60590ce103400391507fc1598873,
0x78e820c4328ae33ac06d05a4307ab19fc206c9a843d152c4f25a80d001655b98f165354611b3d420,
0x14050000d5764124dcc72257970ef9a47118dc4a2d19470153915058d087fe018696fa468f0f1cf,
0x57119471c98da0130a1a0c43c88a84034841e10d414da014009056f73c0d0000d558455ec3f45919,
0x97920651ae222b13e965689525b5c41651c4d6018698f95c847224710c004980500d281ae3a84e26,
0xb059810c00472618061a0f0848884f4dd0db58d534e3eb480f9619813c007320c37a4313c006cd10,
0x3f4c63eaad40a018682f0ca3619c006cd16441201f85800166535b313c0010c4f711cb9a4cb37a58,
0x441ff650fd3e9363e5b26b5a247d557a8eeae869001c472e1b9a63332e586611097ac17fd94084fc,
0x6466210c0013c43160674651c986d38061a0f084888694dd0d34c43000cb1cdcc9623391d982d8c6,
0x19d430a8d0ad46900258b059819c006665896ccb1c5914891a7a6332f2360c458000436665896ccb,
0x3b9f26cac03e800be5e98cf041aae3662c11fcf5000791b2be1f8004891d4dc84386208f9c472e60,
0x5a8f23f00032c7396233661e9201164425e7999e8823e705ff5843c888d348af73f5f89fd554d8f0,
0x472617060186a1f0f084876227f50d3563e34eb5b48d0662584dae21c5b26a054b813c43d15418b6,
0x1f8f570516662581c46a201e667a208fa430f22234eb5341366c9a84f10f556fc68a045b46900119,
0x4190542d2b3cc43000437b05813c696cd16440366b9205850734e2279a200f043000fa1a4fc711cb,
0x471c9036368061f0c6334d00d000431ae3a84e2630919471c98da01868311d83c2121d88a841a078,
0x35b3459106b949904933bdcc72257971912207118c4f9a68b6508f712b10827f034008ea1389919,
0x15d5bc431ae3a89956465813ab1a58843001b3441ae52641969ce55a3cc770b9b843000435756f,
0xc4c1704e899d5c98d8321a0004a06b8ea13898c24651c726368061a0c43c21222a1078435053684f,
0x341849086800119471c18061a87ee20f084876227f45445106369ffae0fd03e3e611001ff11092da,
0x9b9218f1cbc91bd8adb39bc302e6da4288b7f61f9de01478ff1a000692d49c32ac546872e89c4f11,
0x1f80055b1d9b9218f1cbc91bd8adb3964302e6da4288b7f61f9de0147939ad05e1a4009886855b1d,
0x9dc06474d1212203402aad406000da2d67904e3e03cd09fc06ab28e0a806001134e5ff3863e3f67f,
0x3e3e4ad9e0180072e89c4f246f62bc45164b8307a6dac105701939210e18823e0a8d0ad40600092,
0x6040f19c54001999625b644687b1221a5a4cab1501919472614ddc18061a87cdab883c875fdae054,
0x34c8a018005985434eb5343114db126c9a839deeb445400122474da153246f6324b9d915000466b8,
0x9860186a1f7f6a22eddf4ac0d0000d10c4f01a5a8b5628f9ecc68e979a200f084888546cd10585ae,
0x298a042a8f2b054000b40b63313c00c4f246f62bc45160c0b9b690a22e772491e916c5610430011c,
0x9e04f8d829150008762138ddf41c6700113b359456236ab4c413c548762138ddf41c570011186678,
0xb3601868b615c004585715195ab4c418636a45580a66a9e1fd8061a428bb150004b594ab46744454,
0xc0033b488f5fd6d6c96b2b91f48e047d665034006b1b143d1f2b88f00195312ad1a0000c5588ce6a,
0x10e8932c634691d784e1178cd8fa43150578d9ca1a12d19d118661c65278ab4a013e98a3e7f0c155,
0x5596c3a843000696932a5b315036629c0cb10d19471c18061a2da33c100d001cb10e8910c00035cb,
0x8220b843220e718c64041080900d035700655d5a6665896d9110c6b0356f691b3c763cc2e6e00c00,
0x8cd7b2d1c4a3e517fc4f0011c080200023dac41e10c00564157cc9303400834ea692d50180000402,
0x1702013d56219c4651a2952cc5a9327fccd20a1a37e91a3eb03f8a90ba33214b14fc0d001eb7a03f,
0x8000019572780d521f1904ef015c873257971b3222691c46345910a2dae10e7f5b9651658f4611b,
0x90cd935a059da51950a078cb886a912942e0007118e547ff34a452b78c2e0025a904933bdcc16a69,
0x865de13c000b9989625b1c46350e8bb6a7f9151e5169caa60277a21959e30b80044194ab42e96021,
0xc119844194ab4218fa43358d9816762804fc0de3876910f21a2942e0006350c0fa44d078eac4ac2a,
0x6625896c7118c6a50f09a2eda66b0a9fd8b9158a47945a40414c57063da25304f0002e72dc470660,
0xb9ebbbd2b0b80013c2e1b1161aa586602e001263921472e06cd2e74adbd78e1d9f819150000b916,
0x4ddca312b01b2561aa582399813c0008149259ec200e942e33589e10c4738be363110d728c8ac054,
0x2c5e7a3e5d7f857000d24da7f91410ac06d1868a15000524967b08042d2b8ceef77a190c4738db26,
0x10c0007acc336b016506501de87e212a459001ac5a9353b8d856c578cc310de36a3cc37fb0716400,
0x96962258e913c0013e4124cef721cc9707c9a47118e8b150439fd366c9a84550f16643381104c9ac,
0x72e899ea8c428540007132c93469497a6332f2360c443001570b919471f94205d13c43498e40b800,
0x34308b0c310a6339e0b3cac5c000967b0808aa330c50c8bdd876d164accacd30816400498e442334,
0xc8720c7a6e761db8d461001164b8ca70a89b8b13c445c78c5f8745c0010acd1de872213523e1567f,
0xd000b6ae12de220d03a880340025132890b70569d8271a221a45de281061a40029c29c2068001eb,
0xc831e9b9d8c4e7a8cb1112869819507ff348163d90d399fd84ad83411e990ea1a880a52b6914aca9,
0x9085c001e81d03f20e3386994a24318d86630ead0e800166419885c780610d1e80fe334303400321,
0xc42cbfc69000552eae2bfdc20cef2a3812032751a400945fa705c90b035876e2c20550d40034184,
0xc445c1a49620034002419aeb60d4e08fa7f916c304195ab42da28269e2767781887622418c31a708,
0xa24724705d0e83a000431532ac54344651c7e5084dde0174db0eb21c831e9bb1b763131322a8ba35,
0x7aeef1d14e429e07a2330c430c123670456829940e8cb18d374691d2d081260c8a3e76ab4260b800,
0x651c470660a7aadb9f0402912660218faacabb030480b50e759fc0ca38340002e6665896d910d16c,
0x8cf1a9b8312d0811ca2f8db1e55c2014949259ec1cd098491d321ca3107579620ac230c16560f222,
0x8771e6625896d57080521c5497b04e8cd2e4e6da50f060c636321ca9fe45a7a8e02d45080007a03f,
0x204651c0fc838826e7971e55c5227c93080000d116428071ba3e90c7579620c6a6e1ea370f083,
0x8220b843220e718c64041080900d5d034455bc2e5671f7ac74080340fc074580d0031a9b962c7834,
0x1f82e002620b8a71a1073947e0b8009e274242da1fe3e90e7fcaec31ec2e002ef01d5c0800000402,
0x6665896cca646894b9d4081595b1de8853b0bb114131315315ca8200005c0b9e4525e98cc31c20e5,
0x284b788a76a74120e22002c2b9d443000591285698ac39d8a13f43a00116428200800055c4f0b800,
0x9fc3a00110944ed7fe7f3f6c313800b6ae11fe3e03e7f9141010c43000962004a00262b0cda3f6ac,
0xd10c8cf1fc81e8c843a0003f7627a8aa328d559829e0cab15c4f111704a13890b6adc10c7f8f83a,
0x7feac0d435000551821d13c00a2434c8321bbde88cd060c7048d8c37049731e0aab59410c000803a,
0x2e8350023e400de09ca486a760e04f00110139c1b884f0d50009e787789d4ac350000f9fec33f4da,
0xd7114131315315ca8350005c0d44f03e7fb0cfd368a1ab2760e07d86a20bca01052221e03342eff,
0xc450703c5c36aac0d4000e919471370d559c7c3f0d035001e010c3f7622a8ba35c844ac826bc7b1b,
0x7ad59c85e31861dc81164643c21e200d1dba322f828318ae33ca89012b15b6add98b131fcad8f81d,
0x796205731f20c344703f080200014e42906a25e88cc311cb048d91c7049730cc782aad6503a00035,
0x805041f835001ec7a48a8cc31c2334805041f83400162968e90b8000b9999625b644355b1eb0eaef,
0x7191f942a781059000526b11fb28c17b5781540060dfc30452000af43d4c6b043000312eb0841f34,
0x136ad0962e8d8403045947c876b4551340058040c32bb75ded505836e1d66b64c8553a80c40000c1,
0x9fd8b9158ab0cfd041952ce75a5ca09e04313539146ad0962e8d8403045947c876b5ac148340005e,
0x4ec2e6665896cca646894b9d40d2629ac358ae336f49082adaca87f0ae3e90f15c4f11c259ac285c,
0x8f8ed1fc90b6840000a07fe7894656778904aedab70ad881c20e11a9d8da0d4004590abbdde8661f,
0x1727f8f6453f47b042970d4a07fdec21e2294662240dab6ae1ab0aa9d812a74388800b0ae750d400,
0x58a5a8b42e50a43755e68827f9147ba383c0bc383f697030a09d67602cd9a743500191cab15c4f11,
0xb0c350016296a2d0ba43755ec7988a86620501de0f02f88a9534c0c4f6754129d9fe4502c4300035,
0x8d60a0d5996615f16e439682e4420579a203f83c0d4009625b1000f0d4436472a48b15c4f111727f,
0x4753936a068061a9d83c888388ccfe2e8d54ac340005e2121aab6010429a10c000fe7a7622a8ba32,
0xc123625cc331ead0d4000d1e00d71aa2562191cb6665896e78828ca645de442510e994314ed10d14,
0xbfc3110c001feda05c3a872227783c86a9b199450e800354134adde3961f944662fa750e8008cc31,
0xab4c309a36a4429148003e5ac0e84d6c6513fa018683c0e80047eca7a84d0020114651ab48f30e36,
0x916ac3f4107fe51c1b050522204a9d02e752f80c4acdda543a001550e83a00206174db9467633062,
0x5a0298d8ec7c0c3ae8120005c9fe3d916ac3f47b7ff05bfc120b0338be8e02c0c9d4120003a1727f,
0x20617452ab4da30e36488319aeff0b0520006631e1a8d83210c00049553e5ac10e1a134386ca76,
0x3684f03c3a7b0872ea1d88a6ba7412048003b44f13c00489149ac5e2121aab60130e360c42cbfc55,
0x87d9540278146ad098fd9fd550d57f6c9ad13412001b1135ad5a0ec7c0fbaec35001940d5e814855,
0x368120021a8820193eff9ac2c154000f038876760a429002219e0290e80082b2a049104192d189de,
0x4c8f2180008285b661083f8590031aa25626665896d914dc43049c98d8318cde80e9de154840a514,
0x9fd8b651983f5223d9a84550f4c8f2184000c42c0a684bfc4b6519842137413096698b3d9a84550f,
0x6a11543d323c864002589719957e3e58a5a0b9ec4ede6881de0f106165c9183087fd0841171c259a,
0x651984ddf8c5713c47096698b3d9a84550f4c8f212c00c21ff421045c70966a7f62d94660fd488f6,
0x3058316400689ac5784d134006655f8f9629682e7b13b79a207783c41859724640c42918257a104b,
0x62e456291e51690a38410b6b013459181a84f135578d870c9aa9c590018354553338600010f47da8,
0x96a2d0b89f8fa43880917b1e9a103c0bc2988af934c59c4536c49b26a1ee39ed116400c259ac2a7f,
0x4f135578d870c9aa9c60000310e9de41855644599689f65284164004dc5521029450da1540064562,
0xc2a7f62e4562a8a3f51e0b545ac2901044d181835455326889578994f9ea4bcd871a4d078006a10f,
0x9fec3134006456296a2d0ba3e90c917b1e979a20be7080f0840be22071507fd0834c1e41171c259a,
0xc227521e2204c130000f9fe3d916acb0c104781d8887b3f5457fe8ec20332eaff18000378da8f922
]

private def ch_1_2 : List Nat := [
0xca8540005c1341303e7f1823d916ac4887b0411e0a945a38130023e4001709e789d8240e21a80428,
0xb701304c00779d49cc59001c1726e2b70590793724562150134410622dde9cc1e003114131315315,
0x1520658b08254130005c9fe4513410ab01325ead0b68a7fc26c227621cba88838882ff0cc13002e2,
0x10cc314aad410971461a1727f916dc0f0848884d47914ab1453f695375ff0cd2bbfcba0b40004d04,
0x4d9158a5a8b42e27e3e881d5a543c0bc0c9d44c4129d9fe4502c0b0013713c0f0b4130c45504c00,
0x79813001996465b04800761db8d40c000344651c780120fdd88aa2e8ca351844b96c1e8285941994,
0x3e620744dab01e000cf72cca8da0a459103b4c36501e14443ab41e00139a685e042ad078009682e,
0x1003b4620b8000c633bfc2c9ac807982d0001ea25db03054a322f4592e170318ae33240407a6dd,
0x32011471aa262cc1443ca82d8be36060145f82e03eac341553e433650c3ab40b001104b5950d433,
0x87621a443c869de090288068604c00114205696902deb78e1d0f21a88013664129625b07919471f9,
0xa3d1e05e43aac7b179140b8004590a3ddde9893b2002d0022fa0819080009fa7a6f50a9ddd407800,
0xaae010402409000475143d02b0001e080318cc2d7803a77a860902e0ae20210294751436824002da,
0x8cc840a51d450da0b80004de309119471e08061a0f0845c51d450318ccda0a424001c40ac5e2121a,
0xace18f80f0900b00119471e08061a0f0845c51d450318ccda0a433001cb4651c781c98da0186831,
0xa0882e10c8839c631901042024030340b279998340604a58690eb56926b54e4541ff0b81378c33,
0x4ccb1ccf797233459107a02b3d08486a20807031d82c41efd2b413002624691d7d8f84581300001,
0x8cd227a26455824090009891a7d82e001cc3dcf448a490167f7e165555b23c1b53bac0519ea09000,
0x3863e0b42e32e580919904c004590a0b6336ccf777a1c0c63649a3b468c88081e0802d0002e1ccf4,
0xc0c760b03abf5de2b52b0cc007fe052727f595556c8f03ba8d56ec07c02d001e6200240001344c2b,
0x44d39384848fa438802499005661f80ce050b5c40d05c1382d00165555b23c0eea355bb01f00d000,
0x210da45033001ff806068683c21038450c6368fd0a6768da7fa08509802f65198ab5f8084340d400,
0x1e07a02d0cd50806060d61a8f83c21021379140a63631a820bd94ab42d0005b39198c0c3388029,
0x7ff349e0fd142609fdf80d0350012628e01cd01e0801e000cb1ce58972336642d4592e661e90142d,
0x6a78280a2a3c1a001507fd94a3ead09c1a9e04b00116441e09e0a009e8f0e0009619845910c0de0,
0x6f70506913146ab47945a844c4db0966b0a62d8a10570601a204c006c8af6b53147c8d13000652ad,
0x384848fa4386a20764318be361ede6c99ca3112bbbdde078351c40f494386625bb82da12e56712e7,
0x4582a0012628e7d8042d001366c8af6b51f2b9555a9a20680004c450b6624691d161ec489e98aa33,
0x3c1b2b01e77a9230ac0032e624691d16122091250aa333863e0c43b8bc0fab1db064d00b41a7d9b3,
0x6c0049805a30248cc2d0c62f0643500198459100b9ae0adcc1ce3348a493863e9927f7e155594ee,
0x23e90cd60d05c9fcfd7feebc1408052ac0e0000c4730ee369891a474c8488dc31276ab4a006e91,
0x4434ab05f052e8028008be361bd0b1e0ad9e43838539806ebc16fd0501a172ac0200a4029427408,
0x2800368080b00a7fe013f5393863e90e7f8143402800c16fd1fcad8f90b1f676280653f6949fd12,
0x971990d5980ad16441e003194c681b8ae3309262991cc7e00a4524941ce18fa431e27f0d0d636679,
0x90e050d1a2a356a06c0048914ac6643863e90df89fe050d011001eb78e1d885560f08786a200aa58,
0x1ca7f0682a002586645b661507fd16650c5044fd0aa3e9fc1b7a0728cc2a000e108539ab4430a800,
0x48c130000a04dcb8282a405b30b916028001142a32cca9891a4751094458489257a6333863e7fcfd,
0x4c05878243968404c006cd101c21a881ae6505109114ac6af3863e7e27f555653b8f06cac079dea,
0x7fe010461a318fd368298d82fab4218f81b9fc110000587824396840a8000b8cb1ce588cd997a156,
0x8be3606de3031f987621c683c21c1886a2014424abdf802114ac4e18fa7f0d0080003316dc906c00,
0x4dd1d1c8e190f038140a0000a4651c780131153732dcc1ce589722b8cd997a02a6611065011bfc2c,
0x3c47474c45044cb1ce588cc0a6644a0140800262475ec258848812b7941100258661167a2330c473,
0xc7f1e9b83f01d1601800bbd0a419e88cf040c4b40c236709c1a3cbc7fc67959e40280002159571eb,
0x4028220b843220e718c64041080900c0d02c0855d5a6660d01a585b0cb18deb4de624691d0295c,
0x6a80a00170579a84f008002dab800717094ab03701c006253663da26c91543e8d5b5c08125301c00,
0x2ae200f2223563e90c0f01d265c41100007661f8627096698b6280a265a84550f4c8f201c0043930,
0x428ca77a1987f260781b001d8725710803c8682d04c007ac7cbbd0a419e88cc6a0c4791b0b095d2b,
0x511c15c6f90c5c4a101b0022a8cc6a0c62f8d86c1de438141b78ddb8743c0661a0b41b0001345919,
0x66a6762d8a7e00a265a84550f4c8f20800049805391ec5401b201e9092198819e90dde0f21d815e3,
0x6f0499357c78862a7c2c0002a4db0966a6762d8a0289963da24c82b001b26a11543d323c82a00309,
0x8bc2c0000863da24550f5d0b1020000b1a84550f75e5db46040b0000b1ac47d3e2242c00153544ce,
0x4f10f5a9ac0b400c259ac285c9fd8b9158aab010479459d690a568e231c11eee5be5d8710081042c,
0x201e909219880bf67a3e90dde0f0848762203cd30ad9896eda0b45c0b22bab0372502c001366c9a8,
0xa382e0c4760e9de4acab1e2ffa6dc40bc008be361bd094ec78889dea6c87061c1ab2fb0742e001ec,
0xbc2f0023e90c0f0ae676602fb6833001366c9a843daca356a0c0001727f916b10411e1ecfd515ff,
0x9d5c4a6c3d05a2b8c83b76117b30d25c970600e8058000584045ecc349725c1803a0160000f9fe3d,
0x4353b2fcd5889de0f21a880ab0582b3b4e67111c058006625bb68171202f90900345876182818d1c,
0x59164650a329de8653b09109436691be363863e710769fd073f5ff95b0272016001e00b2690cce1,
0x1e222bfc3b0cc001405a2a82f001164650a329c477b344ed091be36c0876722560b0000c30966b0a,
0x11c421fa380340023e90c2b9fe4581598ac4fd042da1ed1e5168e0bd1c176ad09a782a9de49cab,
0x170333850d356220f08786a202ac347105a0be3d9e67f1f456400edbec286625b07423ab2ad0380e,
0x5a8f079d5b15c279e1de07643b46050bcaa1e6ff49c3b888d303800384e0436cc470d51691707400,
0x62e456281047a755148ca428ea55c1b95d8c180810408002690b1e0039366c8d26a02a4550f661ac,
0x9fe970200065016039ec201e909219880bf67a3e90d447783c8882b814d36625b0b709b699ac2a7f,
0x66909ca0c4ac00e0000844113418d177a194ec244250d9a46f8d8e190c760e907780d21ed194d9c4,
0x882220f0160023e90c0f9fe45ab0100deb0a282509a787790a4ac072ac0700106501de87c1ac253b,
0x5c9fe45ab01036437ac119a28250ac2666278b69de2512b2ac1d0003001c5c01c003850d2acd5,
0x22331a8318d8791b0b095c0e650168fa4303c070742d06a6941d3b2ae207788442acc0bc5d47007,
0x8bee80c62bc68900200076c14ba40e001366c8d26a1074550f2ade66b06a9a56a79cee3c0b202000,
0x2650e6c1af551b147eca768140000f9fe3dab2050380e0023e90c0f814d90205cab079bf598b680e,
0x9e47dbec5607d16abecc660d2b6936c24471219ac285cba00e909876181460170688080030cc343e,
0x39987618284727526dc4ba29b76c180f517b30d2601706880e001f917c08384164346a1e1e69a45a,
0x45afd0ae013b51c7100e0025bb68171200e03e7f916b13f4107fd45a6dc4466ff0b8310380090900,
0x580026dc4140caa6c78426a91bcd78b9c86ef02ba1e00627605000384164346a2fc7879a6903998,
0xec188ccc51bcfd091ff9a7020880cba31a020001a8249a6b13f5ffbf598b691e51414466ff0b831,
0x41c3b8cc240526903800650080c30966b0a1700e8fa4303e7f99e45040161e46c2aeacac10941d27,
0x5c9fe3d91410479450391949cab1aaff0b831038000386a0926971014a6d071e00e000792aeac,
0x778084411353d9896cd1388a4b680f039366c8d26a1074550f2ac6a050f015d5b01c005556a68814,
0x61aaf7e099439b065982038000143527c0e001980c1100200032c710441b01de3876210f08786a20,
0x8586abdf82650e6c19660808001eb78e1d8843c86a207780e66008c25164419a6502a0823e90821,
0x3c311ce364650a72dde8661fc981e03c008aa330c63604c0f001980230945910669940a8208fa42,
0x7b1507fc0f0904a201e9866202f5447783c211e0705710c4320a68472dc4a1af9804daa900800233,
0x6080e0000e022ef4190a7a233b8c311fe3e045986502b02000498055c6258803c0440002126014e4,
0x498053915081606cd2433859e4a40700198459100a9944db090ae3e9099a08586abdf82650e6c196,
0x678f4434080000100a0882e10c8839c631901042024030340b0181255c15114079625c7206c0200e,
0xc4320a68472dc4be4cb730da972a42f601a1805001e38743c86a20804354700e0020542243384c0,
0x1080900c0d02c06049570540749805391f37c5507fd560200e03c24201e9881f40f08442971781c1,
0x30966a6762d8a028996898f4c80a00260be4cb960207e16503800004028220b843220e718c6404,
0x700f001ec7c5f65a2fb038530723351b0465c0e000cb730739623391d97129e97b1465a2fb14c0f,
0x44000f08487622414d58fa433f9c102965051a25b4824f80f528d803a479a5c895e5c7e071b8ae0,
0x107424768d86f058007e197abd46084512151c3f9c404c00960a87e197982af518512151c3f9c4,
0x32c719a41396eda63d3204107058b01a8100013b2ac7877afd8051c4e1c437e3ea6a9b0411e51410,
0x6896d040100010741487874e18f8a902968594143a16d04016000b02ad0704c007b1e641c1100011,
0xba0eda6c1902945596da7e00c0000f86a20046b104c162b6fd8051c0427f8f8ed111c403c0059414,
0x6500f78c0c87621c683c21e1a881de41c1104cad1e2fd7fe01a451c276a5721cc95e5c9a42826dc4,
0x3563e72257970fe0287170565b81f80300004c6ab8e582a23e2b42041d6521df83fadf7040f00156,
0x1042024030340b0181255c1501c056cc8845910781ae032ef539e87cd7b6500f8803c2122241647,
0x110e116acc08517040000f0848890591ecc356437305d9a51c0bc0f0000100a0882e10c8839c6319,
0x6b80c3c5566500f8801304107414871da1d8d8e190de3816fd944717270303c001e0adbf60542243,
0x63c6c4d4d8326bd00400004028220b843220e718c64041080900c0d02c060495705407015b345910,
0x7d836020118fa438662041c0a0f21d888d35956878da2945c103afb364535193f4a9979625b775fa,
0x82e10c8839c631901042024030340b0181255c1501c056cc8845910781ae030f15599403dec7c446,
0x100a08
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1265 75 0x800000000016fd000000000005fe0000000000017e00000080000000000000008000008300000100013380330003200022230010000000020200303220a20184009000a480a00000004000000000000004104004000008c008c80001848005800809800d0cc00401c018889001280100482000000000000000000000000000040c00000000000009100000880180000400000018001808999001080440040003040600000000000000000000000000000000000000110000000110010000100010000000000010011001000000001000010010110008060020002000600820830003333b31ef18400001de0000000800c113314f980000000006000600006547971800000002202080000000000200020000250695181e06640cc808900000002004746647460030830a38eececeefc0828820820cceee4ef6cfbefbf7fffffcc2000e2a8000280e38c30e38e384e6eeec0c181c071cd10038215d1c7f0434510000fff7777e666700000000000000000000000000800020000000010028020000800200000000000000000000000008008000000000000000000020828828000030c188386002b03b33b03383b3b332f23321133bb33339033020218131000003938001b10c000000003b9b33233133323a1333020033b930003b110000133b9010000100000c810000fffdfddafd1a0f9dd6f1f3
      ((0, Nat.shiftLeft 1 137) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x5c1ca69c2d7195069c006a5d2541cd535cb001c772e78009ad57dc7001816a5d25f95c739d10b678,
0x6adc7009ad69da97494d715c95f95c74dd40b402001815c1ca74c2d69c0072da7009ac57c0200181,
0x3914d5f9c56b0005edb70ddba656050b5ce5f834841a9001194719a3a97b655b76e83769c00005a6,
0xe1d68b023848610c06b6c91263d8c7b22f071cb001b38142d0920171c00384ea62ddc631ad001a9,
0x7a1ca3950a535cd04e3102dd90298b72cfb72c0048e699ae6c45d244a4cc748005894c4fa4a56de8,
0x72ce83fd7c2709f75d625313e4364856d607a14d735d01781384a31015cb0018275d624f95b58070,
0x3e11233e78001e18d95b7a00b750003d50a33d0a0011d72cf674d3e5898475dcb0005f1b60174c00,
0x1e667d9b4e9125558c7722f62c1d3ee4b242790018f245e6849d3198f64294d740147c8617518c,
0x9ec00431145a9892fda53e944450000681d95655001244a4cc9e8005315b7a2482d845759d4031d4,
0x5a93f9f000398f75d1547627a001805a9d85a80045e7a9b8009b26e45d299bcce47929001fd3e944,
0x7858c3e11233e7d0019b2d8c1795da7b655058329f2178ac1543c001f8763390f338004784f9e869,
0x46c4f9ed94189cc511483dcbf4fe356250f000ce43d0f0019a660f83ed4b0e2489f80080d0f43c00,
0x42972535c9735d09e013051297ddf29a9d49ba7d66cb6305e5759da7b6550ca7e80c1685c158ad0f,
0x654ea43c0071e055c82d825d4000371f5b06dcff1997c27c71271b29310f46572648ea43c006b56b,
0x4fd8962400188d54fe7f001ba826051c0e81c5af752780019a654ea82400394f643dba1c5af7519a,
0x511cc9ec007aa2b0581585e35001899e86013e2701e1a265003a5485d1c1624009fdfd9ed4818235,
0x265003a5485d1c1338005a8694fd6a0011b62680511483b8f42f189001c87f594a00009ecf765062,
0x631dc4a56b7858b9a99b11cc1768fb9ba557c8323450d535c974235624ce47a7c89c078696a9e860,
0x631a743c0043d601b5c6738469e0371f5b06de0a3a0ff1997c27d9a648716c8b4795a774e037ddad,
0x4a4000dc7d6c1b73a0ff5f0716c9e666d0f4a519649723a929001ad9e5290015121de19294b3e192,
0x434d14a40071e05841726d82d7383464a0a62400535cd741296cdba71e055d4247d9d41c4e53a08b,
0x4a400709c0668ce001ac33929668c6825ba3e13a1f54b54d0d53555914c600129390fe6247d3a0ff,
0x9a9d71986d589f2448619e000878e55466e0017c63de69a8005fc68799d763d93544eb9540031875,
0x8e1203038770fb62e820018f5ce5175d437a958a0400394f62714390e790011674929476559b97c,
0x394f642a78001169e1d27154d800217ca8431a6e4766a19a6e0014e5b84275e840018b661d5a0c00,
0x1d9003a4a0a20009e0ff3ccab50de47a91a90c4e09a067c821a1c00796440b28600038111d6a1400,
0x3a5485f49d3dc6e4e1cc5999c695cc0011746d2d3252d002884792f325249d9184952a336890007e,
0xb2341dcfd400bf34d381b8673b11800289732484600049276461254a8cd334009b6704787e1d900,
0x73000335254792f3252a0007e1dd113f50034d250012d9c4cd9b6704787e46200085767ca3c09a4c,
0x8fa764792f325180007e150764027600200085767ca3c09a4c0b12a8d12a0011746e803254452103,
0x938fc28d18000eb448f933d12001d7879734a800561607a943948ed64d182adcc3352aa257f92031,
0xa2c00478c94e06e1727aa28007923c50e350011d4a95d4611264c50252529420081e0650c2c26a35,
0x262713f2702edda47a76a2c000845b5d9f28d42690d433b4bb76a8a1f8543290040d385794419dbc,
0xa3000a2d1746e804b4c95206d1f4754e0fc800bb515da1701c3d22b5128b000cd9b68b8020781875,
0x7d6833ee6ea164a5368651e87a12699ae749d5182f912a2e8c3366d9bd1e4acca4600045d1b9b66f,
0x9ac004792b3292b0019a825b26e8ea3e1720ddb06dda75ed8a6f5268296b52c2d0d9ca745f75c014,
0x62cfba3800649723aa8d0014779e8650c4521dda7ad99a2c00499fc64a8700075a11c59b8009a66b,
0xa480077dae66d99755e1a42910028da3e8f001a76d18ca38f89294ba4000649753a9f05ae8f00038,
0x2926b9e953143791e77aa430a1ca746935c1c406c1976a94001bf84205572930019b15de98ad43,
0x7ad5c2d0f57b95aa5000719ce0d29451de750deb119c483d7e5b5c9741706fe935702471df35d695,
0x5b4e44290a0001b065daa5c0051de7a19437ac877d5f1210983a29600294a4d47795e75c143701a2,
0x1705b5bf814f556a940019b11c7a46a950b5ca746940d0be71696a49ae7a54379dea560e5a5dc4,
0x6395a790ad46543630f93cde1545cd53a9600034715cea102d729d13cd4379294701a25695c3d695,
0xa4d5c091c75d5727cdad119153e4eb5554365a456b94c5c800709c068a965355c72696000e43d610,
0x428b7d68b000c02f5daa4c00a56965c8e48418e5c1817282d092015c8005b5c5725cd7417e5c1bf,
0x79d433e4f0a4dc4a2d6d715cd7417e544875c1e192a466fd5552d153e18c428003920f5ac34715ce,
0x1ba82572701a25714d725720016d715c97428f5f9706d1c757172001b06d8376cdba8250a5c947,
0x759eb02d5121e869124a8280f6322889c0413a234689fa58003e50fa5400708ce669a25714d7268b,
0xa19caa15703ee98001720ddb7a2d6d715c9735d0a3d7e1257004db169d5c6b58a46203a559b15cc1,
0x735d01257004cfe83e992f8523e64621e9a000e8434d1a640066a096c9baa34376dda75ee838282d,
0x1387f86a47000fe1659b11cc37adf5a64462fa0f164003e4f0a4e0fa1010a65f522c5921e4716400,
0x376dd7ba68595c1ca0b5c68299269e016302491cf9785511640066c57304c3759eb02d5189e2a,
0x928c17583816400a10109e2997d48722dcaa1a44738250d1b77c827a68005c1815e1ca0b42480647,
0x7680b0f639514193c22715c59000c0304f9a54005ae98165b391e103f9bf52d5397e5d96e9a73695,
0x740f95ba92a6c00639926da9a00147795e750e96390f5165c23399a649c46891c54d8c7718ba55d6,
0x3cced97d459769a4718c96a9c3e4467356e539e1a74002fa928096e715765fd1aa70000d9c611813,
0x9e2a0001ae76d99769450722ba7c003cceda114583e9b6ce1091e9e001c23399a711a2569e450d53,
0x728550b42873a0f90c346c1b752d7b6d1bd64a9e002a050ced7a69e665d55069e001e77aa9f53958,
0x326a29ea32602a3000992a511a880096541755dc630bb44a0f11aa10029e5b8f39e0ff50de47a971,
0x768465444e7aa4a5ee1d88e8e6300786e0a0c1ba4951ea8ea41baa2490d8360008c9805d0e6a9000,
0x679bd4b14b0e24a77c005c4ff3f17fa8666469764b5f063973471b480a07818eb6294b0d0bb6ddd5,
0x3fc346c2a177cd8000f99e14379e9f53156916a2000465448b83de376ddf3fc349b9b7a451a5ed92,
0x6dda75edbd8294b0b436729f75c0493f8ffa1442929df0029e715cd741703f8d8a88465448b83ddb,
0x66d70a8d713fcbe83e1004cd8002927a5ae50de77a94c546979167883c52a8c0066a096c9ba63837,
0xa857b4691f49976639927d9126f44e7a953a780083c136ce106057849a9d0029d5addfa78d8735d0,
0x50ea27a59ba78005c4ff3f17f5169e708ce711a2a695a7904647143968f9a729c0029d2f8346c1b7,
0x4997ba7800a729ea74346c1b75ed1f49a87639926e4146f578625537915aa7000339c46895a79046,
0x6de875ee9b000f33b4425160fa6db3841815e126a6c00715cd7429ca880066a096c9ba7098e0ddb7,
0xa695a7911c50e5a630f33b56e5394578692a6c00a6d437aaa05ba783fc555c5ca83c2d73834041b0,
0x715c9735d07e0135d85b7b9d7544f964db00d0ad842a20016e539d7a80003625ca7aa2a6dc2339a2,
0x6c1b75ed1f49a87639926e4146f5786255a54de4a8c00708ce711a2a695a7912647143968f3476a0,
0x54de8929152bc3d7583004a827caa600013625bf5694b791e892953045d64543da9400972a2a7434,
0x1b46f592aa0003b5e9a9e59505d9770386324a6f54ba9c00475d764d513e6a7001ba625bf5694b,
0x878009162b0681a002783fc8baa80083e1004ea9000346c1b75eea750ea852e45069568addb516a7,
0x54c1497d159758a0e1d69691d5d9f06397380e1e5753e569e82bc227ca122d42c8281a0021b87830,
0x358002646049164221d840180590005c16b3faa90d2a76c1b75fd716117b3f2a5aa14552e4a06aa6,
0x89d64478d695e560b0d6000721d8e63a456232749d4cd590004bcc9590d6398f7274d60018035a30,
0x3b4117594199a720e28e0151d9cc3b359d790562068005fd715d92d87e02819510d1b06dcf964c50,
0xdd64001e78ac1c35800715c9735d0a8eaa069c2339c468a9a569e47a0136cdba52d1c50e4a631dc,
0x91ea86fc37878005b94ea8259789db5065a771459725d6325f708d654db4639af6d9b95ee47aa1bf,
0x76cd65141a0025ca8a30475d75e5b36e4376dd8e5ed2695c009665a8c00052da26d18e6bdb66e57b,
0x569e44f26254e6195c005ad707d4100521059000069643ce783fd43791ea5625787a430a1ca5c5e2,
0xe1e8568286d248639af6c8302e0007182d2adca45a598c0c40f18a97618505db5813e591c268a9a,
0x1af6e57b91e0a0dc3484257002783fe57aa951729ae75de276e592e19d505d96293e860413f83d,
0x5ec266f5f2568214fa5a63a137d815a88004f20317e5a0002d73a57639b44f26298553792430a257,
0xbea3626947a03da8c000dc13829bd8a153501391b53e8cd5aa8c00791e77aa4335a9406c376c1b7,
0x765dc8618d631c24496b95dca7456401c080ecfe0e2a2a8d8e6d13c98953984b8001af6c97b0c248,
0x964c40e1d676412505db5753e569e82bdf2a08b50b20aa88002e14ea82598c1ae789db3118a97541,
0x904b80016b5c0feaa4346c1b75eea5aa2a2475d745a5554562575f08c53e084057655a8b00aa8800,
0x715cd742aa5c57f3f11650641000b8715c9735d092aaaa89c2339c468a9a569e8045d6471e20f562,
0x2e0005c58272916966303118c975c295ea3001dc9056e3ce783fd71609ca4582d719400e62aa8800,
0x86368b00aa8c00608ff5b97f716410021e2e2a2a8cff5b9c57424a905d95fd169658a0e2183f83b,
0x79aa5a74346c1b764d7b44926a6a9d001c2339c468a9a631dc568137e126a8db00d0ad842a500193,
0x4e66199662990b80001a2e25c8c25b47516905d7a754e9e0ff545c62ac1a001c5725cd74151aa95d,
0x7096b638376c1b7a61a75edb18294b0b436729f7120143f9f5a16aa9296ea1230538c4975e214e5f,
0x66a096c9ba708ea3e18e0ddb7a79a75ed6d742836c44852cfb92a85a7400390f50699a8269e6c9ba,
0x72d62a9ea7002303125d4f26198aad0015355645ab000a3d8e6daab0015c4f8684e55355645a9c00,
0x9ec54129009ec00a216a47a7cab099181004908818000430e63dd7d28168782ac0021eab2ad459d7,
0x5d168529a3780001811746c4f9ed149fcec44cfa5d1687611400054450bf3b0fa5d168781140027a,
0x4fdc13554a3e93d0013d2fd133e968529be44c00781284f563614d56fa423e94a4f4009fcec44cfa,
0x13c8f56528a21b5521443b8f10013d0fc3a4904f23d28a21804fdc1355443c4d500113a21801a642,
0x555098a83c8541892c1c4523b354f1430e63dd68529cf4fe88671be060006d5a35d13f0003f0e924,
0x99a687483c001625313c4fa4a63d5b169e47a28e759ed7c822848610c1f70611672c18002ad50540,
0x67ded7b01c8ecf145d1b13cd50013c63ded7b253071143c63b450004f50c3dd68529be73d9c35400,
0x9ecbf3b0fa5d154511a5354009a66b4866c4500013e670fc3a9ad249b0f10011746c4f13c0035514,
0x3c400ab16a4f4004526745d1b9ea7f3b0fa5d154511a53c400a20d52693c67ded7b0f14526745d1b,
0x100f84493f0011413e674f40063d9f4f03f002670fc3a9ad249b03a000f14f6679a66b9b1244c4cc,
0x62c18001200f066501f24fddc8a94101c0b75a15848300b09f7de0a3fe53354f14f43a1803a0018c,
0x8654099a72476689cc9a9a6749d68913d214a113430c906000799ed56de47a0220eaa73e18c77018,
0x8483a0003f06143791e77a95b059474f8ff7bd67588f894d8c7728e75a123581c0c027056267ddf2,
0x7a18c7702209e8e8481800123480660fc0050de479dea56c1651d3e59d6267cf894def631dc09e8e,
0xa3d7269c3704c146b6035ac1806000575694f83a000f6394187c0217c83a0fd62532a74fa4a3e15b,
0x35ce83809824e193c4009651513d654803c354005895113dadaadc70ddb06dc18180009652e13c00,
0x9458b5061e3ecf03e0d744c00474f13e20a87a860b251a061264c38380fb6810c0018c7718b3ecd1,
0xdc136c1b780c185813e48d587a9433cd477942244d1d431b93c4983e0e88799f944180019d509d9,
0x62d413eddd344d73a0f8828ab87920180600013e968d5001ae9454779d43180000e860355adaadc7,
0x3d8e53c5230fdf24fddc62d413eddb774d11853c1800050de751de276cd6514f1000d5675ae509d9,
0x4fcd5675ae50947765e562d41088fb7761235c2c828f1000f97ad9d64d3c4fc0048d201a12e00060,
0x6de033c460312a74f93c968f84118c7714062d418a9db7750901d4225c9a85418000604b860000f1,
0x3c4000e8f6394ff56de85ccb07c1f2084b0001b46eeab180005701875e596b6ab5adc70dc13051b0,
0x4f03704c146c1b7354b03c57f16d167c173388eb505d964d4278cb0000e53fd7c459427658b50509,
0x79d7c51d273fd736e579528002c1204b9825f0e82c0006bdb7750373c4005c5844f84f6b6ab5adc7,
0x4758644c006b6ab71c3704db080cd561ce860927138987a9b950cf351c9644de54310c000f639543,
0x51c977942784a44a3968000b15162958c0043171610ff3554779cf650d0c0014a4310c002594644f,
0xe9884f8d54f05b7c1733ac61141f258ce25e41550ced5a1d9885420600079dea8ac160561905400,
0xc212958227a2580a10c000c151dd67968e7700c2c000060b044dad62aab5adc70dc13051b080d0c,
0x80df05cceb66cc3140be389f75162b50d0487a4a430c12c1d68a68e0a420844b0001e34415d0e1d6,
0x91a86910525560a7de5f6303075a5d8c21d02c5089d72002594b12c001adaad6b71d3b0dc136c176,
0x38172002669ca684b6739a66b9c6749d4cd9b6704787e329381a5003a46c19e447ca826140054487,
0x7054960000400e6281a30011e5aaa42a4ac401870007e1d07238c74001477957261542759d930541,
0x2749d002a4479a8001369a66745d1b134c940d54511a86f99465000485284d8c94d8001a5804e124,
0x92a4d93d0c099797ca19031e5650742746e2b0a63f4e32217d4e124705491d0006a2679a580398f7,
0x9b6704787e329381a4e9400727dcbb76854795851d000505d5765dc862112ed99630077dcf882a1e,
0x545e364d99755da506664b623888076329082a1b61d251d0001d2669ca684b6739a66b9c6749d4cd,
0x50d4c914880017f6212c6b58a2c2ab5adc74ec3704c146c17680df017c4e7a97350d723b4931d171,
0x220006b6ab71c37125b0222303125d97e609893b992652200099a729a273164fc51691a4951558f9,
0x7a4ed681997692c408110d4a391a17130a6001e77aa9fa5d585a6923ad2c1c4a6000889651942a8f,
0x64205091f32994779e4650d53045da2c169348c87751a2a0a60012c410712a0bd380b0000a650d53,
0x92a468a95601223010003e5eb66d040028c3366d4ae6f2c00046515a3d75aadb0554e10dc346cdba,
0x4006728054795f2912824300051de579c2250d042d1851d47d7dc71388a324e178443075a8e02e90,
0x89e5730cd4ad6a4784d400f460d54761690007e328544452b0012d9c4cd9b6704787e329381a4e9,
0x938be63ceb010001d47d7dcfc1c5453ae925a800411e93b45f139ea645997690c1d47d28df70c217,
0x7aa9f1395d55a4552cf8631dc62cfb5a92d9c50c758cd0e26d9c11e1f8ca4e0693a5001c9b2281f7,
0x89941071d68f40b03c0099a729a2739a66b9d275299ad62aab5adc70dc13051b080cb00116950de7,
0x509e7759d950cc1504f00100003de93b599505d503c0050d4079e9f575569154b03cf88a18c7700a,
0x71d60280b8f488000f84487400147509e7759d950cc1504f003c001d088012596b6ab71c1303d47,
0x8f59928000965adaadc704e0303cff3cc491f4c350d40791e77a9271394aa7d5b1d18c772268a941,
0x4b071280006b6ab5adc70dc141247d30db09a66b49c749d18c772758d98b431d67680a3ec3802e53,
0x3cd43791e77a8a05c582529271544e5e5b380c376c28f28000a7d5b560e5281194568f6c1650ddba,
0x5cc217c0ca001194568f5d5b0554370d1b391a0521c249a66b7ce74a4e753c0b01e9864b0a6000ff,
0x52cf832800299adaad6b71c37051b032a699ae749d4b06157c1f4e82980022c873a2445f027469f2,
0x1e804001adaad6b71c3704c146c203a58229a66b9d2752c1851f4e81c49f6ca129118fa39dc9458c,
0x9a27328147795e750cf62d0a6329194568f5d5b0428370d1b39a66b81674092757ccb0a4cc83c12c,
0x221c70dc136c1f71c4eb3815143e9122000a3d756c0376cdba81471090eb7cc46220000108899a72,
0xa0310493f110505d9770386324a3e14b280004b9203fc7d2800099a684583c4a4c65fc687999b,
0x5b5c5725cd7417e5c060570f106004222596b6ab71ca0509d6764c162d413ece0345091247d48004,
0x3899b609ed2200001060689b45b5d05d5706ed6b639f0010005355073460000ef37d0833c180028b,
0x280006fd5f701228157e55d55091265d5f6638e16418b756110c8737cc46221967b6545fc88000eb,
0x3d6781a1e6a95815e12642800329c06895c3c4005f978498ca001825fce85f1736bca6001c06895f,
0x6fdad43d5c339a9815c709175639f6428003d6a99e0346c1b71a1e6a95935ec7449a9a43c003c4e4,
0x2706592084045d67c80522a36440005f9265d58e7d910001d18155c43c00715c9735d0299d75450a,
0x1bf6b5103fa78a6551718ab4a40043c2d091c6544e53d94c441c2701c46329a498a76c1b70949f,
0xa695a7a22f499f9088a152a489114c071da3c0336461753400211f50401276a020cc2185e2c0814a,
0x18d2632800390f59e151581c67982d2add13a19f63daf6d93e27d935357b5e12653400709c46898c,
0x930ca000fea6560000f14a5bf43d4d001815e1264a400701a2570f1000a675d29534f1329d17006f,
0x7192604dca1bd65001b36ea0942aa0329ce0b5d1534e43d6782ad604a5c2701a2a695a7a1260b0a1,
0x718a604dd075ea0546785b40049a87a681472a0a0b56a001654a57b6e52663969001c2701c4a6836,
0x3edfa75c9e09551394f65309c92084045d67c80522a3622800390f5a79693f96a5ec9b279c493036,
0x229693a99249981700f17446f328006b56a5edc2701c43c5c97458ca69dc19436719cea818b04ca6,
0x6cdb9498376c28d5c800709c03c5d11bd26648636c1b30dc63001164743c9725b328376c1b75b69d,
0x4c000339a23153042470744f13d55a54de461c005c9c23399a315a218d303d55a54de46180060529,
0x6a5923a95c001bf6ec376dd7b6500069db4499ad6a57e7395c7442d620006d1266a4c5569e44c153,
0x972699ae5e9d2750f2602c263322654b12c0011d2c0b0001160f03c0017e7382d7459443d5c0ddb0,
0x569e454d6a000375a96a001885d55c47d2c6b58e6d9b97d8247454d0dd6a57000966669ca5b9a273,
0x3cceda10b19a66b9d2752c176621a00018c2d6278b00a67c0008c948f1880012647d8e6d96a625bf,
0x464406c1c67e0808e2c682309725e97d3048d30002669ca689cda00f2849e2aa118ca6800050d47,
0x390f53f96a651a95edaf6dd5a791e86383754c6a69e100f5d676434715ce8482d729d1089f980e06,
0x349052cd374f96ea49a00023050a5c9796a50e603cced988d24c96a0012048c3f1b4403ad6a0015c,
0x2adcf002416f8ff3cc7d2ad1d75e543955b63db28d0307040053aa06b9db665be0014351cf33b545,
0x290004718b755d97718c7f80c795e809a4c5a9a00f1167049f73d6e53aa077849349015a8003a0e5,
0x7a8e7385535557e715ce2902d729d18160d050376c1b75a992641fe8458b9665b9703c681e59242c,
0x902d739017d8a663deb7a4b479547198000ddb06de871841472a0c1c066404660019457d226a557,
0x1751998e6d9b97d824729d1534140de8719800385bb62ddc57d577a98c4dd5350d05199b343c64,
0x55dea4de0554d43190244150d7d894198000dea8a1d5f55dea051ca4dd5350c7009105435f62516a,
0x6fea80dda00015754dea650006418b84d6a0003c9a66b9d2752c0c84d46639e9a639b66e56a6fd5f,
0x6de87018147402751cf35b9be6f8007964403027830270016e538a3779c10018aa698e6d96a3bd94,
0x75c3a78000748a3018f07f0a8748003ccf651de5118b44753e321d4000a3704ed91947748000ddb0,
0x719ce7d8327cdd47491a32105781b00b9fe21847725d00e80823a1f218000949a7f9012184772573,
0xe8376c287051ca7402d739c10e8006cdba43c2d719ce7057f221c975c3a0e80050dbe6cd0f0902d,
0x3a15163e541cc001cc7d11ce23fcf05f09f271de9214c11c006e5f6091d20007d1c13e7999e23800,
0x6e90f0b5d2719ce2211d299d7546543958f0e8000ddb06de87018147282d719ce74847474a6239d7,
0x639b2655a04c1c20e80039ce16edad556836418b755d97715f55d947a8a08458c5d4864583a1cdb3,
0x2988800071118e521800474ca75cf33fd51530a226a3692011015d6014004c0a41cc004991f0ea9a,
0xa126e4291d23800222783d55a7a06a0f612089f9118ca2e0880010f0b5c6738a76c1b72788647405,
0x1b36e88823a103c50f7242d7394e5baa029db77847166de66b870305d688c3d7a00d0262a22000,
0x3fc9c3c5f4041f221082920820017f53aa0a11e11f59b78de6305d61a03d7a1f41c623034098a90a,
0x5327920800458880dc366c1b7719ce1949e04dca741fa0950a2091d014a6014001187d218e53da78,
0x29ca66ddd7441513ce7953086000370d9b06ddc67386527813729d07e8252091d5b4a6229d73cd51,
0x29dce0b482000461e1c622000474863d6782e15a7a1475806a0f5d6910ab718112180043c2d719ce,
0x79dea06d47758ff0f579191ef218003d67856a9b7a0c07583d21800209b36e886220e59e0716dd0f,
0x2788a51de59103d75811428003ccff50de77a9791901b75a340f48a0008643c2d71846394f665943,
0x9103d75811428006cdba2190a3d6782e160569e851c981a83d75a447e4112180043c2d719ce29db7,
0x5b9e16b99b218002091a218370d9b77189e04dca7e90a51cf33fc8a50de45e428a7e4353082001e5,
0x7e0346c15a0849416d768d4050008a51de51a83d75a441148a00086715c9735d03c69c3d48a0014e,
0x6919457d22014001cca0701c4689ad7098aa698c7718b3ec052088a476a0715c9735d03c413840f5,
0x20800605296e5266387c0019aa0cdf655b26e98e1f1260e8000e80566a833bce16569e6e8376dd7b,
0x605296cc37051b0a1d55000a03c4e4440001f0a03c5c0689c23d55aa69267e0ad6c0212505b5da35,
0x5b4005c8e418d75000a04a5b30ddb0aa19257d577a8df50d8b755d9771be5b400476a0725d020910,
0x3d69a631dca6d5a791e84998b51d4354c8aa55d676a3902d45064f089c57228005d4a06052647d6d,
0x238002219b8d9d40015d2c55576dd20017f5b9c56f8001a06b93155001555b47c281c068863709c4,
0x7c281c068863709c4595b33d69a631dc2395a7a1268086f2b4a1745b00862c029d2799d42e0ca,
0x474a68b5d7544470008a459be23975281814a5b3498376c28764814729d037c2d7399062e117048a,
0x5d56d28116605296cd2647c376c1b7aa28764957051ca37c2d719ce6418b755d9772148440603447,
0x11d2849822df9284003a0a1719cd7e6860b096528a10015187c071fe2a28400458882e0ca23800,
0x711656ccf59e29a6315a791e84986f2b5ca745b0239433cd4728488a4cc0155d6468f002c5089c05,
0x7a95a7a11c49943630ad6c0f3a55d6a4c0b3c227140470025c8c25b0143a228471f0a0701a218dc2,
0x3cd43791e77a95aa5e378ac902380051de579c3d75943a548a001725d5c068863709c43d678a6855,
0x3225f2380011d30701a2709c423a5b4725ea69926c25f391107452c0b5ce29c470018c7718b3ec8a,
0x7712662cfb241433ccf651de51a83d42a127e4961a800791e77a95aa5e378ac902400096d1c13e5e,
0x7b9938d4f02d5458e4a10012d9c4cd9b670479331c8cb37a0e4e149258004c1ad701a2709c4a698c,
0x6cdba701a2708f59e29a631dc569e47a12662d4354c6f2b5b06dcf3195472d096285795f0e811c00,
0x4991f0ddb0322a8a1d924d55f55dea051ca37d3e50d901c0f3864e82448e000472386a5c97559463,
0x4a47c239b36e52647c376c0c86493537c7d640e83fe192448e000a44991f19866001814a47c6cdb9,
0x385bb62dd955dea509433cc8e002669ca680f2739a66b9d2752c0472808e290664991f4b04700181,
0x688633d55a54de4328002808e605291f1b3498376c2a8649577a8df50d8b764f35088e000a4499a0,
0x7718b505872380097c8e3286a4c1ad701a2709c4a698c7713262d413ec9050cf33c0d71a8005c9c0,
0x1c18b764ff50847000a44991f680e139dbb62dd977142630ff1c1ca43c140ddfc29000619307098c,
0x7a93750cf33d947794b40e80011e598c25e1a92048c8e280a4605291f1b3498376c28764814728df,
0x982744de752c2623206a0003a966669ca5b9a03c9ce5e9a66b97e609d2752c2623212c605a457d57,
0x655b26e98e0ddb74997b2900057d22651577a8ef50e83966669c8f33da5b9a27351de597a699acb4,
0x7ca06084a40012048c6d1a80011d9a0ea9da78e40e8000e8a457c6a4883c96594a0cef0e800691bb,
0x3a8f8709b26ea785ad8e0ddb06de985edbd8294b0b5ca744141a9473ccff50de47a8ab90d270984e,
0xa2217939915940038018060006e0e71814a001955adba0ddb75edbd541c67d42d728144c800a7609,
0x90c9b0c4a28012726818514d68add676817200328a14099a729a12d9ce699ae719d2753366d9c11e,
0x9c9199a27327a699ae749d4b05e56d5615b3958f93a501f4238c61202ce5001d7a7d6d002833bd4b,
0x6e9a4638376c1b71815057dc63f9c30b436729d1085f7052077d483a19473ccff50de47a96596666,
0x5c800691b84c8aa00060541c60b4aa728486e99537e83661da455943c84414e8611000529954c9b2,
0x9d4b0618ef661da14c1c8e22e50d723b587414f9350d4001931865061c0052c9b921860002303212,
0x515936463a3e417071da0c99985d2aa25587a9cc618002798646400966669c9199a27327a699ae74,
0x2669ca689ce699ae749d4b0619437a9653f1458e8d6759da140802ed2a560eb8c573618003b652,
0x594ed94945505d5765dc6663a0c80c07211645275fc688d0d4001435016590cfc0c5417662820165,
0x5609a9763196c8075a833581851480002598c283974ef97d9439400394d4a0d8a3bd4b6511980186,
0x28a48214003ccff214a212648475d70b1e89a95b2140051cd4396843ccff50dea5c44955d6d4765f,
0x1024010000216598c0c4a0e5d3bd94466614e66598a6435000a111673d7c2169927c492add73d94c,
0xa18803503c481231aa59a0cef52d94466004b9cf3d97c33c9c436481f42c27de856ddb789417701c,
0x77141110002a8605415f111c67354a3f82d729d1655326c9ba70d8e0dc36051b06ddf77d42120e07,
0x478805d1835dce92a80076232564800007e151003f4bc18000111823f1e3505dc63444001ae76d8d,
0x23cac2a4fd23c002545c7fc9500144521463b8aa000aa45d1ba0144520f43b9772f0802000033460,
0x8a0fc01d418608f002749d48002a29334aa23c6046e80200004788f23c0045ccd334002aa802567a,
0x39400791ea90c260c5f208606800d449c4e4498764c2c938d40017f1d48f3b63e514d635000500a2
]

private def ch_2_1 : List Nat := [
0x3b8009e88c548e97617431c0010cc71290e12800646110a8328002116d768d5f28a426072488d02c,
0x9e8fd001445214940cf6000a92b0a90004a478ee31d172a5832323223000401a32a4a90014f5bdd8,
0x9bd284d0dd599b5161ff3b067518009ca73232749d4cd3d8fd161fd7fc6e19cec4c80047a80254a9,
0x204000841f7ca298b02605c1c922204ca679a66b519214906e19ce63b05c2053438cd3170003da6d,
0x2740034e6fa026da226b602672a67a34c004a134a20dd371b53dd5434c00485241b8693990b3dcd0,
0x2766912a67478ee31d176a0ac548e97617417000204f634e7e0c63e27528a009d002762746e37538,
0xd9ca745f75c0143f9f5a164a351433b65250545755d9771998618d01cf9395271b4a58445c8017f,
0x49c6d4f83d569e8274004f0e52740066a9d825b26e8a43a8f87098e0ddb06dd8a5ad7b6f60a52c2d,
0x6659d634f9275af6de16638370ccd5a51e80f4080017b27437626947a03d274006c1bd2768d84d91,
0x2b0006bdb7638376d15a702055c09d000f33b541515d5765dc8618c0ec08708fe5ac387d64a94aa9,
0x5040a3f0d46e6076380700179269db0615b6323d8980b7581c350002b15a689bf5c0d3001c081570,
0x28d4020000b5ca7440850143792432742634c370d8140c5b0712285ad707d5f201c8f0861849d8b,
0x8297b02000792430982826c31729d18281404e9a631dc7118b5056b5c0ed3f1f25008f0862849e07,
0xa698c771b4504ed50de490d5a0a1ca2b008001c25ee4782a100d08f000376c00850ced505dc631c2,
0x10f53918a87807719ce021af6dd8e0dc346cdb484247708ce631dc569e4505433b407000086cc8f,
0x3f141350007383484247708ce630ad7715a7a201504247442b1a22c9e00a2d22a3b5400200051c5c,
0x6d0080b46a729d19e09d2b1e84b95d3142c930d4509d68485e4f0c12e8eb37000110f91d0a2631dc,
0x509d6766125045e374f03053ca685d708fe91cd4000a2270e2374006bdb70ddb36ea09010f53918e,
0x5f13c7745e7a15b31400304974f0c535dc03fa47314000b46a729d19e0d32b1e84b95d3142c930d4,
0x390d47388fa698c771b4021b0504c53b4fc500707462a1a03e9e0080014275830848c5380f033cba,
0x9e15d110743ad8c7717c505db11000668a43a8f87097b8282d1a9d14495d1108f001b36ea09010f5,
0x8297b1d00023c043904473874631c28297b11000771413b4fc500707462a1a03e9e0740002d1a9d1,
0xfa2706c1680c16001403762a0fa784b9d11c0e233c9f42612920117120f91db91d4914f08f001c2,
0x380c135d3c0f800719ce1d29a6308f3c0c1058e2608707293f04dc49697035cfe058005f09f4fe12,
0x3990b3dcd03140010cee10c002a4e642cf7340a90013f8fd8e6c8310c24c23c00a6a0016c217c83f,
0x930306ca2563a038005b4f19d7b4d43143e002699ad149b1244c4cc330009c8439cc80350002a53d,
0x45d1b2aa80128c712800011c43d67883d6b5ed708792e575c53f83e448c12cdf20fce26088f37643,
0x23227200310014037643930438a40a8a88c634807b44a0004a10e749d4cd2a8fd254604a043000a9,
0x6c8f8709127dd2e575c56396b5ecc12ce007d5b17c94b0fce289582129eb8fd8d0c643930438a40a,
0x9ca73058df3919a01016000311d19aa68046d0f50594b058000b46a0d9ca744140f99aa7609120a4,
0x9665b471107443c979926c02d73a5f29d2c0c40001d2048cdc020376c044509d67641c62d4133267,
0x4a5b39d4376c0b0aa1923219455dea37d3550d905fd058659325de90f8003a8e466804015756b55c,
0x844ed28cd24d443001b0aa19255dea37d436418b3b611348a34d443002669ca680f2739a66b19a74,
0x8454210d2048d2e7447028cfc0f80037ce1649b04a5b30dc4a000430ddb35e1bb385577a99062d43,
0x74460199b35343e00037051b0a1c66001811cc6000259509d962c430017e4991f4b03e1299062dd9,
0x4991f6cc4a6412c0dc666c1ca8658b765dcaa287648b7650063c8271300600004014470f9ce0b5ca,
0x51c5340847000b3185d16c02e09c002803e39d81019707282d719506e1b1649b05e1b30dc0600129,
0x9c95f96e680f27348a5e9a66b651577aa609d1439d4b09892c321374142770dfe6041239d7e73a86,
0x3be83966669ca5b9a03c9ce5e9a66b9827498a752c04a000310199a100df6e0050ea836625976a66,
0x85d5805e278a40a1cc001f13019800128a01807c4991f4b1a012800669956c98e4997b6915f48994,
0x9c670479331c8cb36e0b1cc0004dfa094734da719c11e4cc7e368db3a47c000a628de964d913e5e1,
0x48c8e18c0050d473b47c002669ca680f2739a66b50d479d0ed9d5452c0cd9b4f61f1b36e8251cd36,
0x75a12089f94281c06d9f200000f12048c8e1cc0018cf1744fb0b5c673890278a76c10a1cd411f120,
0xa61a1e964e3c08602818101d5cc238721d88c264004792f3248e000e63a4de26533230002783d,
0x80a062f88e2312d554a628463000721d88c230003b5458e4992595d2c61d8b0b32580073a4c0b0a4,
0x1cd4397e5e8c2669ca689ce699ae749d4b0334803f9692b46f6cdba6c1d1208a4259478e5453c094,
0x20800298a11a0b49e080000050e84aa7866708ce689c4a691c4998c7706562c633d55a26de47a153,
0x2c1989c8c002782d0a15c4e85b1f504c465461f230009a66b9d2752c08064e4d200002d5197c883,
0x59906264002e0d82580051e39514f02008c4691d164885fe78200001408c25202a11cd92811759da,
0x17f1a0a37a593644f97863c56023086178082c7187504dba23830758721d80b3a62760c5869554,
0x875582a9ba0d81371880000722a85889c0a02dd68b03008e122a8002a9bc695832a80055166418aa,
0x194002b46f6c1ca7448d0ec82200f33b5458e4969a66b9d2752c0cd7326d3d8999c64d9c193478f9,
0x729fb090820003d7581c06d9f200005ec9b708ce71243631dc568657a15350d8b290803ed1920889,
0x26c003e49b806060b5d10857616e3526c001385f09098728aa93c3b88e1f6589b000361f9c680413,
0x5fde964cf974e3c2e5ca7448d2642b730990012d9c670478826cdba26c9464c9a81a4f78c247455d,
0x495ba0c077001e9285932c8f926c005fd764b67126e069c1445242247903848771dc003d8803f89b,
0x64499001c2339c4631dc569e47a18b54c998e43d2d5d68b09b5fd761dd2d9c60681e700897947a12,
0x2640083e031d42223a1786688091ca7301426c004b6719c11e20a0f80e889d9d676822a383293a17,
0xb1c6095caaa4141d68946e80325444e1061889b000f62657f28de96449b0d9c6804137282209219,
0x8664d644b20020f80e8808a44848382a8005fca37a593644f97855874d5692c1d89c0a8a42385e19,
0x8282d0d82c72a035c814089f2848260e2482dc007709926d2d9c670478aa0d9c6804137282209028,
0xa20108a19645e99357f2c8003f9c70dcb72c9ea90e2b0a026729d1140143e5f213821818b20018c,
0x17f7a593644f98644e17c1789c0a8a4b98120208417000101d5cc23a349d8b9000b291d707282d,
0x67003001064e19c585aa31c0091d706cdca740370b4281d20190d8c770f605d2d9c670479fb1f8c5,
0x52a97d4030008283c769da88759da3a50e0e0bb1c97d6c8d0922524a8f70a1d164d5d31d6669403,
0xaa5ca7418c0901705c001d48e8d27632c007a96d560c70012d9c6704787e00cf6522434002872876,
0x5c00568b2794c53f9c70dc035fca37a593644f9845d331c172e4cb741cc050030020f0d9c61d201,
0x4788283e039da88768220ca17644930824f3e62c184170017f28de964d913e61174c998f24708e19,
0x921981c92208003d81705c006cdba91cfe71e10a983d2bdd6040307ca1208c320003705d2d9c670,
0x12d9c4829c11e2080091d707282d804228659124c2093cf98b061264003f8aa0d9c68041372822,
0x2fdff19d5e6f003000775ac03791e80c83705c992097f28de964d913e61174c9b8f18c5ca0a0b003,
0x8002d729d15d89416c213e635568d3338370d8145ae0f80df2139ea09a4c291e53d9cc2a4954787e,
0x7457616c2f8cd0419dc480e47088fe8483d19c001e12da28791ec723b067000ce6264705c0000dce,
0xb82b7442b0012d9c6704787b1c8ec1e601091ca7448d0adff1a5613a5a560c77001ce800a40b42c,
0x91d767098c7718b0ac2e4b6711de703d94447a391ec3d758fa0c0797190a00c002a0f98d5d30b800,
0x20c897d467000f33b496516699ae749d4b03366d00db06d8376cdba05d5a791e854c670d21083e02,
0x91dc27118c7718b19e39514f02519326a02818be091ca7443b2361f2315d93c890003d7583042a44,
0x5d84b70a4b630677705162e39514e263dee7acb423000224fe0f4af7583084a4408c83049f222400,
0x93cbe1d8b4184e97ae2c1c9b25cc204a8e28655d74464184006cdba05d5a225b06d8348420f80a47,
0x4b4611f84100145265c2339c4631dc0d9c662e0104dca8e422090410f615104003c09464c9780a06,
0x139eb26c000340b8540d0016ea805926400735d004d7071095000413c09464e0293cbe2d08e7ad7f,
0x95266699d27533441568ce91d707282d0a0748058c08a190349b3e4f024c41001931424d89d7f,
0x729d184814086021d68946e80325444e1061880a0020712c9424a4b3e5e18641d5602389e290289b,
0x5fc9b0289464c9780a067ac7524dd34fa1735c2c8281d000f9785d35615692c1d89c0a02e2909423,
0x80a0693cbe091d11a08e4b4611f8250015a3396b2dddc62c1d3c09481c9a389093441d00145208a3,
0x2d2196200a000255148228d7f1859164e113e40a74d8c8f20a5c82c0280093deb2d061000f025193,
0x80cf93042264d68849eb7c82c610b61d13e2d40a002699ae749d4cd9b41d02a075d894184f93c191,
0x104000b40d1d227630250020180c3607400230376c0413f80a265cd7424a04c1421c3820dd6765c4,
0x3f9602621981c2024c213c22c568ce5adf22dddc5a0200002409619140933c025001707103604dc6,
0xc025002278a9581547f87c82000fe5803d7589a5e4308f244a0825000370742213825729d105041,
0x3e80a001795cce820800081b36e8175682591dc27118c7706762ca18e579514f0140972080b75a12,
0x7098c19ddc62e39514f0209ee63d9b3a0982ba014b42d729d1235f122e699ac819b48e1dc7b1e544,
0xddb36e88234c2f7ba3363d9b3a0f02629380c0a0000a9e0b4095b06d8370d1b36ea1083c1791d5a,
0x6ccf93c017a4dc483e0391c34738223f82c8483d09400029ce800a40b42c72a4912e782d0256c1b6,
0xaa5c60d832001b305c195ac3206400709c4631dc22a95759da62c0b8e545064f089c57064000dc7a,
0x88247283215cf019d1a47475738520b249148005094176467000be4753c508d784a0a0b0570020f,
0x9cc999a66b9d2752c0570005291c41728ce0b46f09201148003f8525ec9e339c4429c60d8520001d,
0x41255ca0b5ce1d18c15e3003d429753c49d9d5fc61568ce5ec1d0880d8562a02461002669ca68,
0x3c671dd3c3c02235e031d036148004691d15dc5735d01d6a915c0003d4219d3c848f00b0d71d077,
0x105ca1d02d1480099a729a273194032040005941765dc0e18ca18741840051de754e5f148613f857,
0x8cc8c0017c608e2228003b496186669ca689ce699ae749d4b020c006d0523b49620541185dc3f98c,
0x15c0f509e78c1d6a186784953a085d97df2975272288c1a13e674d17ace22ac52000a423c2f098b4,
0xb686728fea64122adf549c8b15c0014a9a639b26e5c21d1785ed6b0b42c0d9ca744fe6f41420d47,
0x6d13c3119d93d5a3397b074221de123f82c10647728748540d0258c8a8090029a639b9708745e16b,
0x6d0201940f000529e0f32d147026669ca684691d9cc7d3a17c166699ae749d4b00240003d4275857,
0x639b9708745e16b0b42ca19ca744fea668205038268ab5e5f57ca128d48b2bc263664c4f98503c00,
0xda86729d13fa8283c140e1d97d5f2848af5a022178d93e5f64f88712e4961475148009e0b403e9a,
0x8a87f034003fa0735c9a42452002669ca689cc0f149b454c650280f0029a639b9708745e16b0b42c,
0x3c19325e120b0306c8746398c6d15397e5d034949e0b40824f5ed5a3380d00206148417282403615,
0x5da497a59e4f87543052001b42042000061505dc3f98c105ca1d02d03c0051de703e3019d4210dd6,
0x8a421031f689c4e03000088237d9f258d768d426930754305700286a0838759f2848af089f612c5b,
0x175f64f976679e9030000e03d9493e678570005f16df60a8002edd57681c15e1202e8e9499185c2a,
0xa698e6e5c21d1785ac2d0b036729d13fa0f0505203193252527d83808a12024003e40c0a85784822,
0x54de790d470bcf33b545359da2ed138f8090018a0240d3cced2594503e669ca689ce699ae749d420,
0x639af7097b91d1505dbf54de45680c000376c1b718c043d61e0251ca698e6c9c21d17b0d9bd4560f,
0x6a4200000d08141765dc631c25ee4705cfe0f40f0029a7097b91c173f85d0f5d684830034004729a,
0x3fa100d1ce0b42c729d1814d30f61208a038184b16d76925882020814800765dc631c291cfe0f589,
0x1e054000541651b870c955103150001ec793e9546962460c59000800f5d60d6444280e049f515c00,
0x40d115517a6944d00104665da1541c89c59001d60d61208a06805760b5ca7443b16c5423a8a4112d,
0x720ae6704d160001ec5e17800562271605e4b51b2ac4d160001e4ec3e997551aa69583178003244d,
0x9c4330005e4b5c82a197672003b09215a1789c337681c0cc0008a065d9e91648e75c583e45e4b51b,
0x551a503c000b0580ccf91548e1792d295d385e4f64433000bd155da89c1c154000cd1e23a701e92d,
0x8e4f61500b0cdce804340ac22091ca746028b08d249760a5e90ba171652d2387b7fc6c1a5003d183,
0x318a03daf6dd8e6d0205058b99a729a2739a66b9d2752c0cd9b45291dc2339c4630ad569e454c57,
0x3c0f00063199af6ddc2339a27118e47126631dc2b58b3ec57568f529d0f7382d0b800010f525a1e,
0xae028b02907e1707c009260012c550007b17879510fa1500008891818e212c5192c33000f33b545,
0x21e699d2753348e15029000650280a0001f6c1b72241f0005291dc2710ad15c0a6be395143315434,
0x2d00a6bdb7209ee63ce873c984b603818293c23551421820573fa3991c1f0019366e0815cfe235f1,
0x729d12b0d307c1f0018e035af0a4006d15307d4275a1203812089f580c1107c0099a729a27307e78,
0x278208b4261ee3898f1480019d42758f00adb06dc970c2120cc000d4349120f0442b0002d0b286,
0x9ca689cc0a6bdb70d02b75a1080a47708ce2b55a0f6018e424745451484b5d85b92dee1458f3880a,
0x9cc1f6c1b719419064001e8253e4f0a4dc483e0391dac0d1ce088fb0b03d8481f0001f719ce0ce66,
0x62c0f51de70a5b454c0a065427580e0d4306dc09002448480e048227d6030440e002669ca684691d,
0xa0d470b42c7289612014172669c8fb9a2734603d2be127c82302800025b36e82e010f58780c62820,
0x1c0064cbe2682778d3e59c19002363ad7303c0066995a7a9d6c9ba3e1c2638376c1b769d6ba6074,
0x2dddc7ca75084b03360081c4e9b678064eb33c9c4b61d9c55d9c13e4790c75a8802e8e9380f6c996,
0x11c6d15a338665ae1e25a4301e669c828729d19a2732b09d051709a66b19437075b0098fe0ca74,
0x34c140c8377d5f26f47404c2108d5a0b1f68480b8a14099a729a2739a66b9d2752c04e9e11206407,
0x7a94701c0418db70ddba0b807000f501e9a639af6c9b66e5c218d7b91d6b8789690c280982f729d1,
0x2b0145c0325ac497d50d2f8fca840f000050f0739640a0029d010050f073964090000a02543791e7,
0x56828728ac07c001f4ff9ba0f0d9c61d0137418c218190023005a5d2e0c4985537924356828728ce,
0x72a0f050497d4fc3fea12f82e0003c458b80940c0dc7d1d0ff0da6e83c25000290dc190940079243,
0x708ce7118c7715a62d412010712c004ee650cc00a698e6bdb26e5c25ac25964160a4b80dc740b436,
0x220ab73a0f0d010000163100f2e2629903312d6b5ed816dc3784034715ce108100b5ca7d6aa03c00,
0x708eb6319b219c5725e61a0420007a0426e8420f91c88708eb4118c65a7d219c97995d040009e0ff,
0xf1162e24104037065b703c006cdba041b71c4429e0ff73dc62208b72a03090100026e8420f91c88,
0x34000f1162e2410411ca698e6bdb26e42504000065b36e8290401000037065b7064000b91c6d00f,
0x538180012048c4406000a698e6bdb26e5c25a80d91c373f874a1838765413b4fc060c30692048c44,
0x68004812337008020000ddb7060b83125d98662990335edc27118c7703671aa250413119d076e78,
0x975079866299033069b70942ca18387580e03400719ce0ac3475a100f647338250009e464387580e,
0x38006cdba0a4086d01f54ead304ba380080000f79c10966306280d6d153061b36e82062d41020c4,
0x106785741542579269dd0400030445420f09298c5022a03a780e4c0719c40b5ca5900f0014e5b9dd,
0x412048c161ae448482280c110d9c6044003100fab53c54de479dea90d5a0701b0a1ca744d54fa03,
0x5c48b9e0184e553131e7020001a15523ca206000481231a83f22a78448e24b95530c8f28815001b4,
0x20376c1b70469a639b26e5c21d03091d6b5ec2d0d9ca746123f9bd0505d08df57c8153100f4253e,
0x5400a698e6e5c21d2475ac2d728147d4119e1602ac11001bea81d77c151251120440019d4210dd6,
0x4cfe80c38758220c212054009e0b40603673c156e66a05400719ce544a675c18001c480e4726160,
0x539e13049466dd67980b1a22a8103d3f87f1be1a804240680047411056a0715c9735d092895955b2,
0x1d01500278580e82d0417297c7982d7199b1d151631e106c009b9be83e020d9c67387404dca7418c,
0x66dd67980b2da2a8b07f069552c4dd06800725d15387088c1a000376c1b70547d06e6e06a0fa6836,
0x728fea648b2adc602c009b9be8420f91c88708ce4118c5681a6dc7a3ae362e9d602c0b000713acc1,
0xb42c73cab7296034e470edc287c8d545f52116c921e663daf2702f8cc1a0000b9e0887120391c24,
0x6faa0715c9735d792868545627993a5681b3ad122118f6d98c7c2a3020002a1936c01b002782d018,
0xd9ca7464383c14099f57c8217c2849e29922c080018a0203c458156cdba0a4206d01f54c0b4741a,
0x7c80b0003c2140a0000a8780d022594703ca698e6bdb66e5c20316b91d7b0dcfe6f5151d1537902d,
0x638376c1b75ad7b69db11d29852c2d0b036729f7050483fa859280a0580b849422e1df01c0008c1e,
0x3f04930dd00380900141755dc2ed8c83c740d8090019a77dc20200001c093d40866995a79b26e9c2,
0x339a25680b0017b91c176fd5a028000ddb06dc099e0ff308491f5ca710285ee43aa13954c0900009,
0x91d8e6fead07d5302800a7404024003d4962e008878096cc0b91c0a6de106fc347395a0b60502000,
0x568104fa9a639b26e50895dca7443091c14848fe425f51308b4e6781a0b3931f20980a001b3029af,
0x669956c9ba7098e0ddb75ec740b5ca120fe14d399866598a64020008780b03d6b028376c1b75eea8,
0x5a9e19873979c2339a27125f631dc3298b504fb2407c02000014c4974093d40819d4251c437580a,
0x514eb8ac50030006ce476fd5a05da90280001063199af6ddc23c5d16382d7392629c09002598c008,
0xca698e6e4740b5d1035121b4ab9613e6780e00193269e39615d034000740350dea90c4e3749c,
0x63c0e0029a639b26e4741ca470b5ca744e938c32034762fcbc769123b0300a86e93138099498380f,
0x4b47e03c1d00d437aa4313828099ca744145c1f23f832086078000da26761d9d63ace90e0726ca4e,
0x3244d4e062034004b6719c11e1f80f03c002380e038009e0ff3cd437a8c7139796e41d638100000e,
0x6e47491c2d729d10c80d051120a80f1f4753f258514bb295da6443035a1793143730263d92b7c91e,
0x13a700a026729d1478145c07e7c8fe0c8212fa003ae889d876758e90e0726ca4e63c030029a639b2,
0x440c0003c9a66b51e749d4b03366d0400347115034c813c030018a0380d07403031437a92d9c643,
0xd9c67387404dd01a18c539e67859b03000a81d77255d5893e03400a698e6e47491c2d728329b91d,
0x9e00d474110611c72c2d72970030001f4c63a1707289f0b42871a4821c0d001be0311c0366e83e04,
0x24f502c665ae1e028376c1b75eea856803030b8259160647d470ffa6a6e1d20f0d803001474580c,
0xdc0700001685a66ae770083101de57a00899a729a27300d9a655ba3e1c20ddb74617b569bd00c00,
0x9819455dea9d1439d4b0988c84dd0509e0c70dfe1692904901910647441c1f16301400129956ddba,
0x6ae7700803668400143a01c4737db86bdb7a0d98965da99a7257c370d5b396e680f27348a5e9a66b,
0xb40700001685a66ae7700803014a00183e6dce70ddb3605295e1b154170719ca0b40600001685a6,
0x1808010075400400001685a66ac0200c05280066d18e6bdb66e57b5e2a86fc3702000719cd591ca,
0x1685a66ae7700803014a001804180636bd266380100001685a66ae7700803014a0
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 909 72 0x40000000000036800000000017ff00000000003ffe000000000000000000000000000000400000000004400440000000404400000000000040400404000000c2004000524050080400000000000400000000000000000220002200003110012000000006020000006000720000940080248000000000000000000000000000000000000200000000000000400022200200000002000202600200000220020001c203000000000000000000000000000000000000000220000000a2082000020222000000000002002000220002200a0000a000a02204030090001004100000000000444404964c000000020000000000404c4496cc00000000004000400006a35aac00000000440450000000000040014000168b5a2c02004602ac0558000820020b9bb999888001820021bbbbbb9b98001920125bb9b9abb9800010400ccc444000000018608209249649249143fbbbf800400000924b2c004104904900004000001dddddd9dddcc0000000000000000000000000000000000000001004005000040000020000000000000000000004000000000000000000000000805024800864540104860824444c4c04026644440606e086e46ee4c44c4404000200800006c6c4004648002000200ecc8cc0c60cec00e6cc6c0044cca400044ca4000e446c00024c2000060c20001dfefffd5e0e87ccea788b
      ((0, Nat.shiftLeft 1 122) :: F_0) chunks_2 = true := by
  decide +kernel

private def cube_1 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((1581345, 5, 38, 74, 25), [])
private def F_1 : List (Nat × Nat) := clausesOfCube cube_1

private def ch_3_0 : List Nat := [
0x16258d2c6f564761dd84ad0001655992db3c00b3c2881212636120020083da9b3c006f5c086ece,
0x6f2590b6000a24d95019794200b8000b42e4942d0018e8ae2d8ca9a21823800f46f2590b42e49486,
0x6a9ee965ae0b6000a204635f47d8209340079a127002e6360481c288018b6a42d3ca596f125000f4,
0x934f46f1aa7ba596b82d8020b0a208696540702093ad10024d7b18d812070a200695a93ca4d001bc,
0x59df8496d2702d1934e96f1aa7ba596b82d8020b0a208696540801d93925001d884ad2001c070e55,
0x705c7792d2002d2701ca3a5aa71de4b48004f949aeeb6af172adebeae0cb32ad084e1786d6559acf,
0x736d43a5bd72a13b4800705c7792d4001f9755938c98eb4c00af8cbae0cab421386ed2775c0728e9,
0xb49487a6be32eb832ad084e1759566b55dd84ad0001cd7282e3a58d811bc0a2009642db5400b4a01,
0x2c24d53b4c93c564cc59c00aeeb65d1735c96485ecf59d640016258d644b164002bbadabc5cab7,
0xb51ef521e9081996562e951f90a20068da9911092a2cf001bd72a135d000762056660962d977fd73,
0x7a6be664cbae0ca0b9bd4b02e0021b0b9c00b800589634b12c00217595660b82e001cd5d0e93f1c7,
0x7d820b54006558e8aed2001e87a820795c13b5ae13e0c74d97664f07a400af8cbae12c3294800148,
0x512be52217ae259595660b60082c2813e08935f974d9993400935a5950200764e93400b4daeb49f4,
0x7d199416d2512beae2d10b8007b1f6705ee081ae7d1f4001f974d99950007a5c53a4fc6f1c17bad5,
0x369f4002547d199b490559c0059d3c564d051000aeeb6b3ebc5cab70ba4d6f6ce84e1786d6559a54,
0x7f89f06d6b404da30918960301262cb38001d5f64e5533424d0005e148ea3cd10369f60010a43127,
0x1262c0c0006b9f03c999b49ac65e0c0a0190a6089481d91e4d4c93f178527d8ea3d5b626e180fe32,
0x3c1fb65e0c0a04f0a60894a4d4c93f178527d8ea3d5b626e180fe327f89f06d6b404da3091896030,
0x558cd0c0005cc2eb09354ed440c1cdb51ec3d1990b80059dc57a1ea7a420795ef705c3b39d3666d2,
0x7a0187a4005856044573001655991e478003a8f536d67000200a5ef8309709a083d472558004c93f,
0x1b6935673ccb0831b382028948006c5ab79e4d001f68b2840f1fb0006f12a567d800168a395956,
0x1d0334a38f19a36e1db3c00b39d0334a3559677adb18f19a36e1db38004e4cc73e5285a3c66ace,
0x1cdb51ec3a4f472a1864ece7f64fb45b84e4a359c97191ef7ac20b3800b3d39858cc73d9a8f2d1,
0x720f26b1ba2620e91d8806432892ae644b3aaad5000a359c976c5ef7ac20b5400b39d8815dd84a05,
0x3d8fe454d9364005ed6852ad700165580f63f915366d6002d5860e1268ee6c5e77adaa081e57bdae,
0xb5a7319eb0ac46f0a2aeb6000adad736585529764a9754554c001304d14c3592a001695dd2a45400,
0x6c4977adef082d900214860e13b9b179deb6a820179e57bcf43c0fd6b895720416ea798396a6214c,
0xb6a308f588659db380005f96a8addb65ada002d83d2351056a9e6d8000a3b64f33d5b382072b6400,
0xb54005b0e04e64d3b8f360db3821f10a20c660e0000cdb6618384ee6c5eb0805e7bcfd381c8b62d5,
0x3ccf56ce0838cb60a20ca54acb60006e24d3b8f36ce081c828830f5660ac2c1f1a5588372b38fc6f,
0x7ca3d658d80016a8b570426d86b9e57b8a56a8e9b60008fcb3b61b17ac20179ef419c8b6ad8000ee,
0x3e0fc621708b0e37e8b3380006d8e0b5539b60f83f1885c22c38cb33d5066c4d87aced081e524dae,
0x31ada000cd3816a8b570426d82ce3f6b9e57b8a56a8e938000b55ce782385fad8001067e97eb5400,
0x105a070905aa993b6c00381398599ab68f83f188379fa380005aad58ad96412366620c719e80a208,
0x7aadc001968b86f89ab06819164cba79eaa70adc000f5419fa65a2e621831bd00ac28e899912e9e7,
0x781835327c58ade58d7247adc0012a5a57745919550b1b78003c59836a0c3b875b7400b7236719c2,
0x139858cc66adbb7188379fc4149e8609ab6c00402ddb7105104dc9e50465a2e1bdf6ac0ba79dc2,
0xac1a0645932e9ebaa8207bdc8b7c00738a338e188f105260320fa47b7c00621708b0b37e9e073adc,
0x414e12609a928523b875185e5ab9ae3840075a1d60ee0002df3d5067e983a3a1d105968b9051be26,
0x36000222db66adab613922000859ce012385fadb002db336dc8c1006b2df668b3b805e28ce37ae18,
0x1962a6ce14a9695dd6f4591e001635c91e384008b679044e0000d83816c3856a8b679222d5b819a,
0x402e059d9a25def7ea4a185830e4e2a3aab048e200139858cc73d9a78236a098865a2e4006f7d94c,
0x3d16c72a13860e05a8e26dad94e64d3b8f360db3821f10a20c660d8002d10c83e90d1e336dc740a3,
0xb5400ad8e1588e1001712162ca786fb4400851f68b0114ac005a5774592b61d1e00205361cdb50e9,
0x2b01beae0a019ac64726ad80005e7adb13b8f36ce080a20c2b0b09c677384424a97755157570d6,
0x40230261ac6ba24b6c67b619965e0c41428176b1b60008ae73532d6b6c00b61b2822a00a06fabad8,
0x2c90341441174b59dcab83028ac4679cedcad9725996159560452df0012a5dd57570d23593db7000,
0x598e186d659c407b867319ea0b8a04ac40626a75b88000a025832570980591ae20016158114b8400,
0x1646b94000a0c78322a39593492aa646e4002b65c96638565b8671956750540690ee3002dcad972,
0x528d4454004551461115002e78a8372469f91c2fba00064d91aaae700165581623dae60021b95c07,
0xba42831ee483124662e400204820066cc1d9d524b98919c655b96470520c0a6e9002d7455754bd33,
0x4149ab8d2a5dd695715461cff456e4262e9ba1968f6736b2e691e55232df001b33960883028ba400,
0xac6e800208a8028830672ae7ab9000666156ba6d5c0b28b2e2002d85c22c8b46f2a69bb7ee217455,
0xba2db8906765e0c0a208ac4c5b7c005c22c1bca92d69bb90c5b72b65c96638565b8671b967309467,
0x124b5962e4306dcad97259965b86df00056954e14a9775717d61d823dee8002df4fae28d503415ae,
0x7ad50081e57bdc8256df829db6cd988220c0a2df002df70dca4fae240d05716e89a9968ba73b6c6f,
0x8c1ae6b22491d99066aeb7c004fae2ba800414c5b70e19c4ae3f467ac5c37166aba4003d506935b1,
0x3ccf56ce081cae9002d985218b7d9a2cc728b22e821706cd003ce4d6c5eb54020075e5ba6ea7289a,
0x382185c193402ec4eedc0c93954dad2689891eec000c71c6244f9cabb000935b17ad3917adfbac00,
0xbb80089ab0b9cba79dc2bb4006daeb3b8f36ce080a20c660ac7c6713852a5dd5c61d823dd698b632,
0x358cf4eaef00100bb9ca736133852a5dd695711646d87375fabb8008c2ed31db2892a0b9cba79dc2,
0x18e184e8226af000028831983c50465a2b8b86f12aee2caef3867c9c4461a658bb8004a97757154,
0x6606f8b90465aee001ca736183816946d1661cdd7e8dd0027c9c4461a655bc4005c22c1bcb2a6eef,
0x9f09a2605691e55232f00013954e1666aee81208bc100bc4e14aaef5dd99570dd8c2246c8b783226,
0xb72f03853e9c4adbc8006d5b2822240a07164eae8f06f73aa0419fa19c53b6ef20013bb71ac38613,
0x3812a5a5775bd16bd000bc9ca84ce14a977570ddbc8004f9992b6159c4e1b71b21c608bcc008c2f2,
0x820066ca7f8f59365a23bd40041a3673af300100bcef22cc728b208bd1ca8c2f06caf200213860e1,
0xbc3991ef80008c05e58230006c86c8f4f1659c888ee7bdc0084e71bc655261502301491ef600204,
0x2f5b72f0386138f67c659cb88e3c64ef0002f50a0c316e0cbd8e1bbd50232f8a7857bde4abd400,
0x1ca84e18384a3b72ef3d55025defb50603caf0002f072a13860e128c9eb70f525e4a0e457a7839,
0x1fa61d153dee660a75a38957bc1292a9f03e75000a3278f525def92820180617ad242e858a82f6,
0x5415c551132324301a753c4f53960c73875780ee61d823de7500275179eb149ef928601849d49275,
0x12a5dd695718261cf7be4003c4f5274ac8305e7ae4aab07514596442236d6f7000e14aaef5dd69,
0x490ba162a0bdc001be9bbda18268559d67c9c5cb7823c64ef7be6e314c957bea0928601845849275,
0xbcef69d4009d539bc6ef38675002f3bdef09d6750023aa31ce72e183d459279c87be4a08060185eb,
0x4358668a8b1f4005a17b57ef7001775a55d446b8ae568aeaf60017d61cf7bc0009d6149f4597d939,
0xb42d0021485e7d278a358d621bcf57ea9b958a925c17912431f481bc2f656eb8bdcf6611851e92e,
0x88e2a6b9e510e5ca842dbe8002a4957be441840d016a19642dbe80060af0574005755b5dd0d002b8,
0x38566596139f2f17289a72c567823c8e9930c86f90e9b206e3b1053a815d436fa3c46c832ac1d596,
0x709ea71afb0028201a0490c2505655be8005b2754eefa4e6f1bbce19f5f69d400bcedcad972adc7d,
0x1bc278223a091c2954150524905000411068d998831c67a028820c6bf000ab276660f1be80e8f290,
0x294f2bf4008e9cb7390a3a8617bdc8bec004e616bbeb65c8e159965bc6e1bf196ab276bed98a6cf1,
0x596e1a1afdbf8523c4f573a3c64e5f15a1f3b99883075bf40079deb6a820794f26bafe001e47bdaa,
0x8f59688d938f29073814002fd175ebbfe3d8799664e1f8f1cbbf4006d5b03b6ff0013bb72b65c966,
0x5996584e1fb84569d25f5b275001005c22c8b4b24fa753f0a2105cd85218052f3bf4e1b705d7aeff,
0xc00000516a8ae2d8c97064d0bbf53985afc65afd002f365a236d6dcad9729d6148866116afd000e1,
0xa7c12795ef0dc963cb020022d8c97064d0b88db5c040085221168b38b1704010b5aa3264e23985b5,
0x401708b0b32ca3abee1a84e184f9ce2b8e1289d64aaef3f1775a5505b15c44d5446d823dcb49dc83,
0x663000022d8ca745c1935b21997efe159b13bafd002fd66a16c03028cb0164edcada755ca750016a,
0x24cf21f10d608f7421692f543bf40024ca579493001b1bfa865b2ebc04004310a6ce0872c2883225,
0xc006fa6c07c04f1ba4ee6ce03820b6b545e7a1eba81a60a2008316c660ac3f1f19d821918059642d,
0x175eb6c6ff3c4eea0db3820ac83028c04004eedcad972adce159a1386d65b86fd5a9005c22c2c93e,
0x5a55c44d5439702000fcc045d7ace16c52a3c5775a5b38215c44d540a20c397010016cbb2ec000fc,
0x42cc76d60878a15865b372a1848ad9bf400401708b22d2c93ec06ec4330084db3820e10a20c4a977,
0x64de28561972afd0010c895b38219883028c0c0073ae96c5c87adef08302002fdc096a8b6325c193,
0xa752a5dd6f57157608f7420bdc1000c0b03b6614862fd1c8b38222c6cd703cd00935b15aa32542fe,
0xc18008b6325c1930f90b31d3b0ca4991f055b0e0c1214c1000865aa6b9e53a4a5c14009e67103ce1,
0x68d0d608f7421692f5432f4006b8a579708002259b9c67a020c1c00852562889e05cfc91d6c03e77,
0x5c22c2c827bbeb6a6ea0a7972adf06385665961b9c6e101d6ca18fcc053bbf821918059642dc20f2,
0x844c750c00592c39d5b6bf53954e4dba4f33b9b36b603821a61c8288020c660ac2c1f19eb045a900,
0x9698e04e2c4003c50c001c4c77f4f26c1eb71def08275000fc3a6d3b51c77bd3b081eb6c2110020d,
0x76212760004e553936e93cdb382028830b050dcd845ca862754ec2eb51c37f4f27b24f6b9ee64e32,
0x9d6099d4003f211b4e0d6d6fd001cd175eb835b131e083cdb39d4000b93e761cd72a1184800805dd,
0xb653950db935e527f54300302b6703b6400835b57740366704000f4825f971def6c1eb08301001cd,
0x1c60194800ba4f33b9b336a080a07131e0c4420f2c1c77bdcd7f4207adb083c009d6fdc070472a18,
0x9480383c00736117740077403664030020f935b17ad39176d9861ca949d57759983c006ca03821a5,
0x6c1e783c0050e0f805cd3d1f971db07bdeb08143001df6c9b580e08769a50a20c65e018040083ddd,
0x40cf0826d2705e7855b08240083dd3951976660c80428821c57a0c583c006c9b582028831977c1aa,
0xa20c2c1987f5b8441ae7965a081e8241c689543001434f93835e0f8247166608855b36d52450c00,
0x80652824005d2ff3b5eb71def081b8002c250d3b0b9d884a184fad9735ddb513970e4dba4f36ce08,
0x951b280da55254783e09001f874e0f65dff51d8b950008261177c03824005d1cd3f2d3844006d5b8,
0x328006d5b93ca0d491b06f1b3822fe0a20051ebeae0cb3292c85e59599650b4ca001bd4b12c00209,
0x93ccb001b650ebbadabc5cab73282eb412532800824ca9d701c12116d5b832800329f874d99b4903,
0x4b00028c3da4275000cd7423c50c004e616660f34308a4b0003c9006b9e57b83c8b25a081e806013,
0x28de3bf400a423c73a90001398599abf18fa423c71a75000720a20c4b2f39d50c66225739d6a416b,
0xb0006156e5682c3a2996842c002d7365855b94ab5c0058965365075a17b1d95a3a29968701001ce,
0x63d6b7cc760029066afd43d1d75a801486492a441610c22a5cb5d620b0d941d685ec76568e8a65a1,
0x7ba5a080a410de87ae9f0f0114b2048218db124cb1a75b3076815d050de3668760002c0f6c8462ca,
0xb124c0622c0f0110b29027c2c0010c429f43683c27910a7e3a721ef04a4aa405882072228006b9e5,
0x8324a91c527ac19794203a00022ace28c5a4411d25de47bc207a1eb2e864a825093c288101a6365a,
0x92464066501d8000b0cd440e828c3d8b11d2cd6b7e8e80010c7d03c27a2c3a208a78273a0001b058,
0x43d2c001398599abf19863cf1aa9c279dee191ae940e8000763a1398599abf18f8f1cf441c279dee,
0x1d60c3a0617bd2c50dd066998bccf163dc88f076002fd78d0f721d0001d050de366943002ce28c97,
0x66afc63d968ba3c32c297a01a0625a32c00831983c5c279dea7b86405a509249132c0032d916b076,
0x7591d5ae4f000e866872821d07bc610b10c29058929f30023ca41ce0450fa7dc87bc123a0004e616,
0xa0162c0565aac073650770a9c5a17b9715a06a001f82c0024f63e99001437ce4f6698fbcdf3002fd,
0x559e47bde87ad0f474612e864a8244a64e80b19a1c89f2ce048b04375a4a6343c046d7162c493284,
0x50d560012c8f2903a1ce03d0f929c803c00668722ce08741ef928611610c4b000645f3b38a31692c,
0xb42c2b0ddd4ee1284e1870ed47b0f464e32638767f4cb0b1000f09e8b1564b00fbce4f63c2c00205,
0x32e2b38196bf5d68756d5580063d6bbf5d632c007b0f464e3263a4fa659abcc760002e762cd495cd,
0x75a1d5b4e01d9cd175eb00db56c1b23c8760000377c0300076476d3639b56c1eb768207bdc71d800,
0x3c1b57e1d3665da00254825b2821b54f828831f065dda000036d60d8065200c0055af366872822fd,
0xadce1599650a2000b6597cc00735da70138705c57a9df002bb7021b385c0001f874d9974c00768f2,
0x4e1c1814007cdf96d5b07ac2017a4e4a41d820728040074db0bf93851de6aeeb6af1bcaf98d81172,
0x76a057ce0140df935db56c2fe4f949aeeb642de6af2be5cab73856659589ae08680400952096c1e7,
0x7d1dd000f58f1c28240042d241649e92858822a01c8ba3d5dd00214861df805ca776116d5b86e000,
0x74000b51c7791ef08060185e87adb0755f9b4e11b099964cfc541fd1391d776091ca0815e4a2789f,
0x3a5ec64e326388a4003c27a2c03c0f001913a19a1ca08bf45743dd07be4a1806127c8a2280025dd0,
0x1d9c1715ea03c00806171d9c179db07e5d3228004e147aeeb6af1bd5cab752076000d373476774f4,
0xaf9895cab759965ae0862180074df385db01dafe5200077e171d9c1715ea228006e00f7688a77e17,
0xb099964e324e6167f44e669068258f2280076a052294840df96d5b042efe4e14779876aee17adabc,
0x329f6f4000a42683026001003c83c164c76d604a6c067ee7d6e00071de47bc207a1eb6c1d57e611,
0x8c9ca5d218b098e4e61666afc63e7f8f1b8645bd825c2719e83c4c6662088302803c007a9ee9d411,
0x81e5708500a5107f5b56e0005653b330ca000030b9d80b0003282c00c0f219cd228f43a5ec66593,
0x81cc762cf274000b12c66f400b26ca6e0006e21693ecf50d430019a6758f41a36411c67a1ea6620c,
0x791e79241b2322ea8021084006ad0f3c510661af7965a081e804c908b1c60f1d94616b7600063604,
0x79420240006b1b28202830e0c940216add843d10669af7965a081e804c908b1c60f1d94616b08400,
0x2441a13a0c43c166ae49084003c8217f4906adea7b84e6bd1d63d6b7ddf5080210010f4404e7a1af,
0x5d218b0931b0c3064e3203ecd639364f0ca50dd06f6c8b25b870cccb302131db518208795fd099e8,
0x2e5892ee45a707c2400064c0fb4e118cac24d93c3f1ab138f559d1d6696b7dc90000f43a5ec665ca,
0x810fc4245b2e5892ee45a707c50c000bad04ecca001b0181d57e5997f4904c5415d18d810fc4245b,
0x7a1eb329b0181d57e5997f543b4e11b08fc0c1ca8609003c8a4d93c335561391d03c004c5415d18d,
0x5cab759965af82d8020b0a2086941c9381c001d3521b280e086947152421001cd086d471de47bc20,
0x841c7e42d705c57a821001381da177002d001b56c1e77adc10813851c76aee1385eb6af1bc96657,
0x6c1aa79d43002158d6d232800874fd63c90000f53a8ae228009059a2cde31d800705c57a82d0002c,
0x3558e001695e16f45d8d0023e7796b5d000134b57a02680e0862c2742ea02f956001fea4d6b52000,
0xf621634e152d304d0d57000095a9c019bc0002607a03a818b2f90b1265638406a6c3d6354b4c134,
0x65281759c08e46e12656a6ce101a430cd4b5a5784714f554ce2d15c45d887000052d304d0d552c00,
0x8127e6f1d50016d5e28d53d554704033951740008d4ca6562b8ba3b5d1ce2414872e13860cbbcc3f,
0x2493c030005555c338d54e9d800194a3e7e0440c6f204a7cc8648f30300073dd14f1d075a51650c8,
0x6562b8bac75d1bd739c862490520f572e138601806a0c32c1b05a56924e152d69755d85e1d69440c,
0x5d0006d9b33cccb001af3cdad9241905e51958e152dd85e016001c07042d791e77a9ee414632e6d2,
0x708207ad3c6c5da00202a8d6b754005d18f5ae027b5c8700003f6a372e13861c806ea032d3c73c16,
0x6bde60016b76a02739da001b550cf26c9a580ddf001996550362d977fddd0018f5ae027b5c8791ef,
0x712ca04a90817e400736d4728e97cc00428ea6bdee6adec001ce10a029e5715b50a6d8a67953c,
0x66050010e4403f0cdaf91e5a22e01000a71e451911fd000f44a4a71e59491225145eb6bde5081fb,
0x861cb7cc038dde21997ea69f97ec5d7a1eb02c937f4f03b498805ab7b9af8a90c649ada76491ae0c,
0x24db144207001718153c6d90a4316d6ce08382180a07172df3abe357886e19aa0814007b16d38279,
0x834007345d7ade228a1872cea6c5c87913c70a0b002d48dc6629e9a1e64492dc8824003d05d7a1eb,
0x8240076a2b8b6327761579a0580a0982e1c3d2117220d7bd3c081eb6c6050010f59e11001c8709e4,
0x7bc96251e28e5dd21e7363662b9ab652c87000512e5efa80602ec5a49e12001c8835ef4f0207adb1,
0x8ee350fd947b56d380877ac63144b97be4a910601e6457890b15d8b80c87000591f29c914000801e,
0xf43c1cd175e8270038ec930fced60d106d93c8043323e47788477fd8b804006660b8721193000,
0x1d2498a9ad65104948002acaf9de500022d79a4f0016a5c22d9380062d977fd8b000b27e62c5c5f9,
0xa74198306b95c0094a008306b2be0895ced2f880a9a52000ab9427a5b4663e6a05c62c09e5700019,
0x2ce2c9f800b4a4e78a5c001b2bfe03821a50a20c6f6c71056c942590022b8b4665c625431ad64a49,
0x3854b5e16f57121605210027e9496b8ae2d659718967f00106410353710e6adee94a520019489571,
0x91ea06b4278b1015c6930016b5fa2b8b50e659712e20c2ad215b6713854b5e15c561523468000260,
0x934d79f90e9fc009fdaf795ee181ab3b455a02933d50e3c4dc9fc000ccb88306b2bcab8227a07c66,
0x439506b4330fe4781c0080a066d9b135ddb43994a00004fd399fe066da4d35ddb439949fc009fdb6,
0x622528959494800a659443a526adee5ae5795c008aa252f874801718b4805aea6a64006c4d381cf3,
0x4b92e0017a5a15e640005e169470f73fdbf1dd81642291dc0052d7857158554d595c0081d3c95d7e,
0x4b800a4d015c62da7e57ad9723856686d651dd7f4b9824228b6ec770017c604f75fc00640f66017f,
0x299ab3b4ea3d5830e0330fc898064796dad1dd6b8b52e52d785bd5c5fc38002b65c8e1599659d2e1,
0x8b5711dc0052d7857158548d1224005f9883f50160ce6830ed1d0770027fa02526d93c6bde57b860,
0x82d944fd0665a2b63c03001b66c6074fd39ba5c66ec004f1c682d3f1dc893861e15655710fd7b16b,
0x8038000f43c1cd175e87ac9c00d64b0ac396635972c78edbdb158b788a2852180e1bb4f077719f7,
0x1ddaf795ee081e8709c6844f582cb84fc7700110825ab7a9ee4fdc606a7a0e19a659061dc007ddf5,
0x7c0006d474800826f6c75aa4e9721972a185b0e06ec000b00f03c006c86b830747c0ed592c22b53c,
0x59c7700207825ab4fce7804e7000f33b8da81c007a9ee7181a0e1069e996804005aa5c5b1ca860e0,
0x1c4278b28f04601000571ae4839c0000d991c604821bb3b4f22b46b1de0c39daf795ee081e8709c6,
0x7b820181e87adc2719b018c512e4f53a9ed9119a652324fd6a72e18b1dbd1e64542d8b82ce7822a0,
0x824f53a9ed72e18669948c96ab1dbd62e0b71c96891e26d629001ef081eb18ce7946080a20b001e5,
0x92c799164b0013f0e1c67a1ea081ef709f5144f366998832530a25200038669066598f8ac38001ce,
0x3d4f33b9f165232649cb8619a5aac76f6c592def71c96aa50b66471811bb1dc00080607ad0b18cb9,
0x839db6620c66828821e06ce010007781ac4b16c7b4ac893ac977e197c07700077805af949ce82629,
0x7599a9d0004e5d4669fa719e87a85d709053cc71820c696c00c0939934cb3cdf1821988302894c00,
0x5365b6da74325e8718047819a96c00739c64e5c60020194e74739397525b6696a8aefc65a5b001fa,
0x80c741acf282800806067659a82998631ff804006da0180400778047819a7800003d64b09324d8d7,
0x54e0173a746da5383c007820180400085d39520f6ca0351da551c003c8f06d5d374c0083a10631ff,
0x3b4f2368380013854cd096c0073a097c4f566a54001b694e530000f51d470025b51d64b09324d8d7,
0x2534f0386bde57b8207a1c2719ed3d59a0e00095038719e87a820709f53ccee6620c1d25b94910,
0x83074950000e274719ce7a1ea4e65b75020795c2668f16620c0a074142083b8c6949103b4f236838,
0x9520b71c51259eb098290785d8220ca807165d05890be9fc00952074410f1d20c2be54000e93b4af,
0x9441a968188b170046c7a3dbdb159992e1c47567a4c006d4607bdc7144967ae300981e2faa0a0000,
0x856930027fa4cf23c074801991c604209bb6f500b1cb28b03c0f000a010b288967bc207a1eb6c063,
0x7bc71821c8099e843c4da4c0050e150319903000835c40f138a4d438540c6643c002543c0f2665b5,
0x759948c98f241cb8603c4f0d354293951c87bc20181e8134f41c60815e4a27c9e49e54000f23c060,
0x42d032c9708b1a60025400c7182293931db80a0a8280073a099324c001b56c8f2a4c00779ce7e9fe,
0x7bc207ac6394428821b34f07740d1d3f16759c007820e842020a074822c4b15a67fdb3b1c6b4f077,
0x6523272e1863d6782e29258517acf817607475670016742d006d4607bd6a71de28ed9959c0028896,
0x259ef474207ad6a84a3b1609e9283c0027f721e47bc44081e87ace71361247444002097b4f53a8f3,
0x36ec7475bdb164b11000829a6739677e9fe759948c98f241cb8603ca013c34d5050ed41112442ca2,
0x18cb939e08a80274900042ca2259ef080617ad3c6c20d111035aac76f6c592c44001992ca2c87170,
0x144639212400124415cd175eb8d5b0490005aac76f5246c9a580d240023b71dcd7be8f081eb0462c,
0xb160672c448604400235415cd59c00779ce7e9fe759948c98f241cb86280111241c6080986b15deb,
0x1246d93c1ddaf795ee08060299eb6adf7144636c0f53a9948c98f59c71820e742cb28b170b1dbd,
0x99e82401a795cb860614f20d845cd28a24208003c8f01d20066471810826edbd402c72ca2c5c077,
0x4f12400082782026dac4b153cb1daf795eeb216c081e86aec9844341367720800931fa7f9d665232,
0xdcd175eb7e9d6965948ca358ed6a0f00066471821b21ae0c1d0ed2b48220800738a6795e06bdb6,
0x7b8207a1ab7ddc53d594135df6f6c7b2082000ca8ec4d0004d2bde883029110000f0441dd24208f4,
0x698006d5df3b6c480a09442074900049082208006647182215a4caf000f43c0447f9b64f1af6e1e5,
0x62da66f505b1ed2490002bcf43c044209a6491de7f9ce208008559762e0c6f428822c7315e8329c5,
0xb49958ae2eb1dbdb15895d2010e1740013f03202769ce825067b594135c1791e77b8632e5745d000,
0x2e65a6f01a800bb022399a18d3854b6380085a2172e183854b5a57845d1c284b44f5da0020f49103,
0x2ccae5b5018967a9c5da6398e0013996dde001cbc0a184f1c4131ad925c11343fa0643639e87ac18,
0x3b96da360f830299e86811a58840002b0b09ea0f002a66cf03a806f82c008da312ce0a001063f59a,
0x832580a2081a27b3854b5a5785615c618f73fcc01a000a3e7e4120b2e4be79deb42c5e1246e4f1ab,
0x7125a22800639ce10a0a8402d5584d9ea7e4120b2e4be79deb42c5e1246e4f256341ab3b96d2b046,
0xbce0a668b32e20c73a1d404ac72e139e9da1a0006d93c6bde57b820299e87adab3f48a2e67aa9818,
0xfc33a064392408706395c58d9a14b385580006e958e152e575a57862117471552d0c0001de1a08a,
0x300007a1eb060632e5c06ce08a8027700004f1c46b65a06a003018e13594561c0001c1701e463800,
0xa054b90d78019d8a6d8863556001567002607a08a80be42c4930256310e19614b711695e1d076183,
0x75e57004d705cf79c1618c160003f0ce477000082027096a02e4be79d0b70449136569603f38415,
0x4f1ad059eb18cb96384d0fd940ce8190dbc42d5880074058001246e6f1bc001c1639ee638000801e,
0xad97258d620cd7c3dcfb2848e995466700c001903d8fa5b8a02355e5166466c33000f33027a558cb,
0xb1d6b6f6c5624684fc0c75609739063f5cb84e18059b64f1c46bde57ba5a081e8704498e5716354b,
0x854ca65e0c715e80a2083141600143855995d00c4c93635d4d32ad20b5050300049103b49958ae2e,
0x7ca9d5ac160013635d4d059b56ca083b4281ca0c5b197940347a02017906b901e09e2c9b57005800,
0x381709b433001deb2c16699b56c9df820ed6f428830abb1e7ab216c6e2504f0840d0421c90665867,
0xb216c5e5b89413c21034109e8081ef0cd6b418c8441c813427a79700466d030008b2af5c44d0022d,
0xf47345d7ae598d65c058004e00c2bcf43c044059324fda6b2db56c9df820823b5bd0a20cb1d97,
0x71def7c0207ad0018ce7314005c0b28b0c0001705c5f42bc008b4e0861707ce2420800104449dc68,
0x42de2181ef71d56001b56c1eb0805d7bd0571ed293a24490006647130208315b56c90b3140078a19,
0x652237edec72d74001063f59460dcb88d507ed74001c7735ef870207adca860632e6441e64556000,
0x1e47ca7195001e57bdaf25a188a9cb638008ae2d29c665c69a7f4797ae44174968621c5d17e54129,
0xa9d71670001d0be802a62019b001745ad063f59460d5088dab6bcf36b499701740005118cb92ee44,
0x8c59462223698006adaf3b8f360dad26657ad9c05c8e159965b867329c66ac8281346ea8026b969b,
0x699ab6bc742f8cb136a01b98e0017e8152988d9473c007385e4f1a65f96b93e4188d946f000672f3,
0x155bc5d1cf418fd0fd945b58372e236393c6da2a894742fa005c62c2006ea72e352dd85e03f0018e
]

private def ch_3_1 : List Nat := [
0x7ace118cb952ce791208a807909e2ca69715ad8d200005623b655e77ac20175e57be1c2509685218,
0x63800418fd72e1828a1c474db5d0007895671def39c207ac63560000fe2078a19559c7729ef84c20,
0x6f0005c56b635013e54b5b5748c5b3a9c59850e187a712b5a6001ce5d174002377361ca21ca86011,
0xa9dbc0021c9eca2850e1740002b5839c4e1850a2259ef474207a1c673c00804380e0006983c80438,
0x225cf001676647181208560b22062c639bc4fc385c56b635013e54b5b5d02b5cf9c631386146cc59,
0x73c00721cb738ea75400895e36d9af4f1d00013f4e5cf65a169b9af73c00404f95b5839c51d384c6,
0x66471820ad890262c8968b22e8521873c3c000384fc3c0e0005c5cf755f97419a659063e4425b677,
0x6197f6f0001c4b27e6088b22e5c4667419a65906412b2319b0001bc6d5b07ac20175e57bd053f1c7,
0x76000411012ce2c5c5da0027273cf95c62c1b8a8a6e4601dd80016d60e7711a553854b5717873c00,
0x265ad91dfb0022ca6c6e7c80052d5c5e1de001da76106669d05c4b38b1d8000421793c760292c20c,
0x1999c001d0404f98c592265ad672a9909a567000418fd5b58326d5077ae338671954157c97140631,
0xb86469cc2619aa076000155bc761fb1793c671716222c7c9dead86e2a17238566596e5b84269cea0,
0x246e91aa0098090022c7c86e2a29e09a72918077ec005c5888b1f295eb61b8a85c8e159a1b59407,
0x761d0404f98c592265af6b64f909a5aa5c07ed8d52eb65c8e159a1b59666b867329c66ac8288004d,
0x77abe5e169619b74722fa45cc024007410164994aa605001dd626a37f4006c9a580dc0000421793c,
0x6485e79a9d95e40098e186c6e91aa701c090019c7f409418fd26d6d81571621d88b5f215ae3af54b,
0x9cd4bad9615817259965451140016b8ae2d659717411c000095ad7e8ae2d8c8a7199717419448d29,
0x471da451718b1f22a0b3418422da729180702400740f9815926620c5b5060a04217ab27ee7908d8d,
0x8316d418291085ea353c155bc73d14001718b1f22a0b31f106108b69ca4601d14001b550da370009,
0x7ac20175e57bdc72509685218755b0025145ad1c8ac3f77409001140fdfd4500076914740f966998,
0x406a0521b3200005608082071200006d5c042c660022b774a719a9a1e64471de2891b50fc00655e7,
0x1c7251e29e1dd21c002019962ddd7f50b738602f9ef418fd71c51721d57ae13862390f41e21e80,
0x78a12861ca18c00739063f4ae72e1321def080607ad0b18cb962ce782220a80e109e2c52d7163487,
0x21c637ac207bdc77898b775898b90b8288a2fa0b02400144632e5ef910601e50942ea662ce734c61,
0x7ad4b398b95e1dea81525fc278b03b0ec0062ddd6262e42e0a2f99b82db618c000243f5ac66201da,
0x7bd9871c5179e168e5c26bd713ba6e2b2809e83b001e28821955958821c7729ef84e183842883020,
0x619de67e169b9af1e4005c58d18c00ad97259965b843f0003f1996b7683b62ddd18d0b1d060831e5,
0x38506b94b61f0007762b8ba732a03f52d785a4637c87c1e5882cc89418c62dad19ca4601c7900117,
0x9e86e2a046a9e469a4070d672200006f0551f0f95b583778e1956711187c001716222c7c9de2a0b3,
0x384852269e31879000f9201c49a5c64199a85a6e6bc80001d08c59a6620c6bf03418280a6b208e2e,
0x860795ae2b8b5965c6169b9af02400768791f21c50da3201716222c7c86e2a0b3418b69180786e72,
0x971f0b49cd87009000094c936534d702400b1dbdb14380f0094fd390ed957ac20175e57bc9425a14,
0x734f41f00066597831670a208a4c79002d20edb5a4e0889071734f40f0007c2190ec00024c549167,
0xf0004c93635d4d0f1003e16c1e47c59e201c6081ae0c1d0757d110baef2bb880001b5a4e0889071,
0x1e4005e43c058f81e4712b6085b07c9c46b83230880e11d1ca860e05ad18479304d0733552657187,
0x460f936887001718b0b3418a32d9399e84a08c79719e87a820079e570a58140ee7107c00236ac9b3,
0x28d068449f25e4a2a0002296b21d3f250a3418fd474db29c00461013e4da250008b58e228007687c,
0x7687c7d0f92e07560d064f089299e51407c0013f554a83e56d60ce07796918e2c5fcdf2c5022a000,
0x88219735ca84e183d0e11c4ad822bd52c571acc17fe0caf9781d0a71f16b5fa2d7796f5fc3c000a8,
0x830ed6f0c17787c8512e5b50a484751f000164e05b50a1d6624847c000800e0770f2c76f46662de2,
0x4b9940390e9064a72080000712c9f98224c15e853852e84c0e7564a2000065a2300c71812086ec6b,
0x6f6c57018b6397e1f13f202bd52ddeaf9785bd7c554ff37ce47fc7c000803d0037349c28a1486223,
0x1f0001f1324d8d75364e301708b0f43c1671b8b5175eba4ee4bfc6e000381dd6b8ae2d8c9705c6c7,
0x3e4ed5b5832b6713861428811476770984e7a06b000c005816001324d8d75364e3016746a9382072,
0x9c5dead8e158a145c8e018d903d96e6115e18c00229671c4b2812088b0811ada6830635c5391d14b,
0x8d85d7a1c61ac003e56d18cf400c5d289e886231719cb41a1666871000712ca048b1bb3b4ad6f183,
0xc003d00328a188c5cb00c005c5888b0b23d00373623bce3b650710006b1c5718b0b22ccf400d06,
0x9b2b93f0240051d64b0ac3030090f06e1f0381dc16b1dbdb15c062c6b4fc713e56d00c635d1f9,
0x256b63cbf76df1708ba7ad39081ef754090000946906410dc02400024f93f4b34fdce8faad6cc09,
0x76c046d804001ce8249003000105677349c28a18c21ac3b56c9420c1a02882045ac65a08c1991e49,
0x825b6168f332d92a786b0020194dce9d0630016b63c040583c0013f4e65b0e000739ed75a0905800,
0x1b80018c04059ce1adfe405b364a08a78271ac00809e0011b6839b36320301000059ce3f5fe72e18,
0x3120ca7a5865d92211c4856509aced6b871001b6825b3821100a0273120ca7a5865d92712159adae,
0x3fd022c465001c50d2b19420c08c77000283220c9adae3b510941c87bc347a0201d0008202809cc8,
0x1d0e1ac47c19474001c57a020079e5961ae70ced2000008c6583065001785dd5c1f0004c1341946a,
0x6b9c8440740001207e7791c1529800ac42383197224e19581e7a1eb1dc1b9b08a0007c1948900221,
0x32a15715e865e0c0801e7944f960ed70c6e001ac909a56f6c86e0801d192a7c8a09cc8960a6795ef,
0x9ca4601c3a00208a7828320c4831912102f962509de6c055c891cf30e82f001011b9481c4c216074,
0x1a870408ef0e83a0020932c74000ed44250721ef0d1e808071001ae6a5e5b02a5081e87ac780d062,
0xa0c883071941ae794347a0201c4003b4f86b9e5124207a256714e122abd1f0890a200832c14c134,
0x1c4ad1dc9200020075e57be476b9c805d10958923847c4c134200ce4dd4f3488a0015c544d220000,
0x3b51e22ab65c963589730e8004c13420073604ce4214f61c8a001ac229e80d277248f80e8c00e800,
0x5b6138609f2cc5a5229b0ea968559962d9165e0c32a816f69f0a204715e801ac8081e5959b80dc49,
0x7a020795ef13dd5722183b4ea0796c70ce00f101460c25c22c96049228005c62c8b56a0f090419cb,
0x520ae24000795ef6b9d572213860ea440e00f101461701246e1b0b88309000215666d265e0c329c5,
0x7a170081ef461d58616b380900011a4396b721ef9e4207a034248001c490080617a10a0d0778ae77,
0x9e4e0860347a1d57bc2024000240c02b5189dd6b8b4110d2187a1d57bc2024000248712422c8b877,
0xe88a240ed6b9e5080617a10a0d1cb5b613862799dd6a0f0f8418c05c08f8b0ae1b83a0016c2416a,
0x228008b4e08617172d0a1b8000e8f03c99930215401ae7956a8b420185e85c50a0d16d9e43a00044,
0xbc1f00071940f50d1e8721ef080a6000f0400c0240001d03a0e8003a50f5b1c87bc611b96a0f11d,
0x7e0c07c003806e860617bdd50bc002404465e15298ed3e1ae794c05c22c8b41f2484909c3c3f5cb,
0xbd6a0f090418fd111cb8601f105cd288688c0f82b8ad1c6508220cac47408d4807c00b2c3a82028,
0x9396a8b6195c5ae7950a1843a001123e16b8b57007c007388a07d6d3a9c8031ef8b4615c50a03000,
0x94033108840f1061c8c8134af09e9e13400b496a9e4410d1e885420794336b86e0016d5b0ed07ed2,
0x2139c456116552280085256078800007c4c134200ce4dd4f3487400231405b31c4008202883197,
0x8508027c1791ca7000c01249207480908e1694746f5b8b20a6001e87ac3414a50830cb0a23e1dc92,
0x5c62c298a317ae2468922cc92001063f4b3228a629de8249c5666242980007642695bdb21b81d0e1,
0x2502b60c468282cc778faad6cc92001e57bdae3b44d2496b380338518b4b9bd1d2c86e04d00071,
0x2148609b15a47264f36c63e29ab10a200831a965dbd97ec8385b81d0a7000232260c3859797ca6,
0xa6e5691c583cc976c63e29a0c0a023ac4a6001970925d97ca6014e1ac6441f1304d0621a8703bca6,
0x65e50b225f3e1b85c08f8b07409ce19584d000715c62c248ed07cf86b8c01251a968b3054a71689f,
0x3f5718b08a38563588805cc49a1c80001ac13420185e87adc50d2799dc3c29a03821a50a025831bd,
0x2cb136156658b65e0c8d5bd0a208715e8b2020179e56e04f1d2b63b5722016b3812e8504d00071,
0x262c024001c5718b0093e230940ad24a0c7a1ac46820179e53f41991c9f26e181c4003004902409,
0x6e074002beafc7100214984e01683c4604d0006e24044134417349c1a2790f07182028832503e170,
0x1c5bdb207411c3c4751828e1872898269e291dac200008c8e020a180f8b78309811e4711c00b2c74,
0x5c4423850faf47cb04716f6c81d1f0208470f9ae796fe488611490a92899024002404d386bd1f2c1,
0xf5180e8008b06b0e8003d5fa8240c001790303a024f43a5993004b2b6712016a8b6329e4e085218,
0x7380c652325a83c240fd72e180e8cd676150f5fe110f43a4db024006da096e8f30f400474440e970,
0xf43a40d0030004000cd676156a9ee6b83d40d0b3003d0003d6b1fe9244412d050f4000246301016,
0x7ba490d019832500e800664c0462261683a00103400c00300018c04059ce031948c96a0f0fd72e18,
0xf1aa6b1e479dea7b9069241b0d0198327705658090c48203a0016c0bc3c3f5cb8603a8d5aa6b1ea,
0x1d2d4891e26b9ee6a83d001ce0e8fc4756c5ac2f0e8000b4440e81f3e1cb5b618301708b22d8d449,
0x312081d0005b2501ac00664c0891e26b9ee6a84d001053f199300ad5b04d9c4e1af47cb04716f6c8,
0x660c65e245c08f8b22d0f11a1ac1f5b677054ae1d25897c1b09e14820e1ac4cb1f0658f83a00024,
0x42d097d16c1843301000972246a9ee6b83d0000c0e83d0b444136356a9ac791e77a9ee924520d1ae,
0x427057b9ae0cc005b0821b9ae7b9aa3d04b11c0900009011790ead29396a8b5710f5c1b51ee855ae,
0x9396a0ee2b0cd6c026792086e38218bf8aa6ba0c795ee728207a1aa8983543dc22f228489980e800,
0x9e4288216b7691a6cd9a8584700105664c012cad11d6b47494769718b0b69dc35b45e831847002d2,
0x94dd466afc63d968ac04000473f01f3e0441056d301708b6775acae468470016c11c68104ad2ae0c,
0x1ca08859b311c00806537519abf18f65a2b0e80000c2e592c34ed35510044fd390e0d00e80c11e01,
0x5c22c8b56b768474184d719e831a080a20c2c0ac9dc650020a6d9b3c0e082d828832772b04d0019a,
0x4186e8d9b6c0e4d5c62c3b84d1d000719e87a8c931a0870828830ee2c0ac9dc6e000fc07cf81056d,
0x805ae2b8b63238218659705c59372a28200007691d11c357a236324c6c0ed1200009e56b76847,
0x414905adda474850d5e831a08b45185c22ca7827248008b632382185c03e64c327289878a476b090,
0x6449f001052416b7691d109ce179eb2662c5c1712509b0020a135b66c4ee264004e43a1956c1d041,
0x72e181b0c2830a221c870009f5c22c829b3820724185e265eb27c00252305c62cc220a1be246ce9e,
0x7cf81057028a2c8b6185adcb76a0a135b3821061c84d0009b734419e56b7689f739063f4722ba08,
0x86087739cb3f4870020a6ce081c906178997ac870016d5b01f07c00248631356d5b01f1340021cfc,
0x7c657687411c4120106719e8214c68229e09c4d000630f1da07c87474427385e265eb0f000104a2,
0x2000076847418357a020324c68226e0a20c66080000cd33139194001350040d708b22d0f1390e96b,
0x89461248003e50a659b686887001390e9712016d3e50a659b685880000743808065a166da4dc1ee9,
0x264003812e85092002bd1f071b044d0004d5aa2b8b48018d7121d6d0bc928c5b6c0c2f00196471e5,
0x175e88c04e5c0a28b21486277828e10fdada185526a5591c1526c00474fd419cd2ba309c4a2850e1,
0x16647a6c8c2060430c9f00214860e115671954462980028cb6852189dce11549a956470549f001cd,
0x3e56a8b571108002496a59c99109ce2749b3f09f8c100251ca860a3108005c22c829ad27cf92989e,
0x5b16d4250a86860795af05800818160580063d968ac9b00042818167399a41842001da134425b41f,
0x7d5af274005ad6d07e2d939714250a181e56bc42002cc6e2c86f6c577c4226c161356b8b4925c171,
0x175e53a6526bc50831d46619a410a7001e8719067dd9a27c0026e16109d9274207a1f771842001e5,
0x64c517aca83445c57128608b1480aa001524dccf2a0005b04229d6d07cf95aa2d5c4420020127c20,
0x978a817c54014ec910622bc009396a8b632424929e4e086171181b57bc7c4c134105f33e61c3a63f,
0x144bb791efa6caf2c90613a772b20c0a023ac8aa0019a2ce272c800711c670a58418996687c4c134,
0x2a0462b20c346581cd5c1b5824208f000aa448fc3e1cd1045d289e87ae14861708b09323eff3b63d,
0x89dd07946d17d082e0006699883028822b208e3dab1b22bc00174a27a2182988f138551f1304d277,
0x2e0a2164b289d98648af8329eb50281e69308e92138267a02600218299f31f1304d0a83455c608af,
0x215e87aa9f081e57bdab0ddaf25910310000a023ac8c2001982be0cb51cd0a208a4eb2a48231e400,
0x4d04db04a8b12c03445cad15c46d8261c7f420c8000462b20c968283081982292925aaa4cc500035,
0x2b20c0a08f001708b20a6b4262d84a2ccc81048f09800316779e835311e8860c2800a67cebd1f130,
0x5c62c828b6128b36b48f316770d4857a1eaa7c20795ab0ddaf442d450e3009800734418c2776ca08,
0x1ca70e1896a586bc1e7acee06de46acc5000c10960823c007a1ea081e56adaf3b8850002640094,
0x3fcef1e06291862001b550e93820f216c270948ca7af816c004008f316306d5b28222409d91a788f,
0x214958592300009c25a6e562326001ce1926bd1f1304d04d6aec12a070b126fb00d1ad15c61ce5,
0x2cdad1e51a214359ca7723c5b23062a4a3d73426000c283089094623146200208ac8242266038489,
0xa4e08ab82818800098fd4191d18900251712ce2c098005c0a28b0b82cc62000263e5718b20a2d84a,
0x1f1304d1f32a0d118879418c2830357a198081e5740260019a2c9d07946d1805f498790023f6d543,
0x805c794796620c1cc50421272c5b54a1e264c5c002169b9af1e40009a4e5aa2b8b4929e4e086171,
0x24a79382185c47c4c134105f3154f92a062710d157182171e80d40b41a5a9619a1b4794205f21400,
0x710b1001af1420c859981400022630b51ca86110078c7822583048f001b550d10224009396a8b632,
0x298551f1304d2582a0731b4d14215c608b200100251718b0b312906469c67a1ea081e5708503b88f,
0xaf47c4c13413658b04a809c6d822c03441d572476081980108a2da82e000661928329f0dd1025a18,
0x46a5a718b67a1ea140207bdc22ca166b4b8078c427896962774402582091076472c800860a61549a,
0x311e89dc292c20c0a4004191a719e87a820795ef708791409e2591031c918224707491000b312906,
0x925c20a618154b647441175e87ae770609396a58140bb44029001c6c1de86bde5080b6000a2475c6,
0x708500643744096852182989a1f1304d2472a0736b4d1a095c01982a6d081b429002166b4912b84c,
0xa4fd719e87a820795c2140ee09800710b20a59a661928310646a9f0a204821c67a1ea07420795ef,
0x274850024e5c22c475c67a9c20a504404b31cc00141f1949924429f0dc29001da2a826214b15c22c,
0x1cc8566906411c67a850708ee948890a5c43d0315aa323821864df378826001002508f0c43100216,
0x4c1347b0a8710d157182171e802e5a1e5af181270a400214207a1f70d429000268049f29c20175e5,
0x2d90c7b1af795c4968207a00b0a400214207a1f7718310022d8c8929e4e0860417cc620a5711f0b6,
0x24a79382185c1714250b1f0417ce27241304d0621b5052a05f5fd26058000c56b8b679381705c429,
0x24880108290002c03c864942600164b0d3e0c2cd1942f4f159058420989b858298051c7956b8b460,
0xd44a230e184e7115655980460d40089cf9164a60d400198f88c1ca84ce158d62a1d730bc008ae2d,
0x81208205b3a6caf166187285c00035935b36d874ba6d18945c000fc174a27ae14bfce10fe8610800,
0x3ba9b166182989a135fc91dad194008044dad9720a56a5ac1f7682f5c22c828421719a6620c46828,
0x85218298e115660154000e8310c4006698f41904469c67a1ea6620c081e57082881208140192041d,
0x5adda198a6154f93f5b31d2d115400288594151da6dc67a1ea20604081e57bdc231c502591019800,
0x57154538cf0a400ad9720a42f5a8290024e5c22d154fc1085d1343a27c3126c550016c196160c44d,
0x7a82806604820507081d948ee3d293745e25c081a6c598609a7f2476b41d0005c15429af471b0577,
0x1ce834ea3d5cb8619a289ed4756b0a4000a5798043a0c59a26d9d410a727d066620c0805d795c6,
0x3e4607951c0a400939708b22d0f0298044d07d6b109da0d5988319a2bc288111a72a1820459a6c1f,
0x6f41d3341f0a5ce834ea3d59a7b44d5b6b65c8920bd6a074008044dad9720bd6a8b4925c56c5b509,
0x405931505640b00f7e1256d5c0070f2010000996405ac34f93b0c01d4f139540d305800b26c8,
0x6aa490840042a1d6d81f001cbbed0a6d81d00213860e19f5b6b641c000034f949590217e1d370016,
0x7c0007d830860c399974050c854612fde57bdae720ed3d42d1cab107c001d66b0644f3b42d8d5ac,
0x1a48a960e18505a9f6d9084006201f8eb036d81f001ce0741f6699f3d615721e47bdaa1866c42983,
0x830750a4002a495791ef919aa03405a7e5d644260016c2ac45830750850a3b86fbae569f0e108400,
0xb4009ea73054269250e6a8260001c8e9b6c002c0006fa6e563843f86e869cc0714ea0098f13b86c,
0xa19ac0b4260a46765ab19c028831970980015ae897c2665e0c19c28ac426001c50b5e83b420795ae,
0x5c0c08b22d031051244407edc01c1c0b01d07c002cc6f46a9b958e10fe1386c070996c0867101c00,
0x97505664050019667e26986db255e4911c10165d08400072dc60d0aa31b6074000702c0741c0024e,
0x70dc59a821000611d5e57be0c399973c61525dae9b426000a317a147a1eb148ba79244ac1c1015c5,
0x852ec0a40060c263b8a9084fdbcc5e7adb10840008405b82d96c6147ac20795efba895416db19eb0,
0x8400015b61d60c9f19738661014003b8a9bac059f28e38614984977bd9104a9f0140041af3468a3,
0x2cc6fa6c21b72b65c8290148a588e158e145ce6128d9965d91830f54169f0a0977bc0d081e89cc77,
0x3861428c11a38300015d22962385638505a9858bb12f6bdcd95b98557c2c0022c8b56a400f85b01d,
0x9dc440c4000b22c1be9b01c21015f6228e101400300494140711007001700b0306daeb3b82c0027c,
0xc014f85c22c8b407014005b092014291c8b38222c0c4306daeb32c050008a2b8e1850a30451d,
0x2dcad972adc059396ab48928556c425ae795ee080617adaa3a42d8985a2f214860ee3845697c05,
0x14a4bd3335035000070e92d0d5766014a01c005b9855283a0012d3d97a0d400595624b4f65e807,
0x1096b9e57b820185eb6a8e90b626168bc852183b85697ce14a9775bc075d435595623d91f5e807,
0x2b4ab1160c3f44f255050a26db6c7767e6a0b4005a97eb4a1501d6c60e793f45e221eb6d9b13b807,
0x7ac20179e5ba9050d0849aa9d70db38d6ab6b83649835000306dad9850ee385b17ae710805e795ef,
0xba872179e84147702c003b835b805e7a1eb02c34148bc7bd05ac05f64dc349a15969ae02c00c09b1,
0x4a9775bd5754516349698ae3253ce09e40b3f5ce179eb8e1b66c4ee0140019d9602db618426796e0,
0x38ca3861057cc9a2604b8c2476b007000164942e592c2b0d354e063014d06202101c0c3e16c60c2d,
0x898e2861ca01c006dad96c614861eb7cc20795efb60950b4005dd6f5a51609800242794144102c00,
0xac2ae08c310002c0a4310b0000c1b6bacee0c00034d83360073f4ea0b67cb828e6599f8b8411bd05,
0x64ce80b400098300b031576f73656e6155f0b0000a4b32ba2e9c5623856385173a1ca31691d73708,
0x2cc6f0a42d85218b59f3ac06714e730b00028cf50b4977bc207a1eb2eab0715cab5213414e198591,
0xae42d365658521728d6258cf55cc977be87081eb6c8baa802f00168bdeba0b400b72b65cab70b22c,
0xa391b25def04883a7c12002b65cab7386141f4a241434001b63baeb0c400be55d5cab70bec4436b8,
0x5a55c61d153fd6204a14594f641d68a29b4509a7800288203540c14048000e5b259c35000a3288f5,
0xd4368507d6dad90d800bb0390d80041567175eb6c943a810e2e835001032f414000319f0344a977,
0x908a2696c4436b8ae42d3d8fe6918a889e17242d001b6b7ed9852d53848a0e80000c12be6b65cab7,
0x8b4b31bc29a6c140dadcad972adc2d0c67c0d02d0015d0e83484e17229f372c98596e80e47622d05,
0x5c830576f7365855b95f0d0008b0b31bc350bc31bca147a4a38768e658419ea9216c34001706222c,
0x8222c6c830264a628c290002d4000b01c2c00c340a4722ce088b0626c9caa12f401c00530340992a,
0x1c000b22c2cc6f7d82f38431bc42c000260c0a65745abdc2f364722ce08595b2a102c000291c8b3,
0x1843e3ba906c4120016c01d3b00cd354014bbeb65c8920a42c5c22c2cc6f7da9b3861304a71ba046,
0x791e77ba4914819830f11b198a79919c25f15807000031085d7a1ebbbef9bfd5059c933b4517be4a,
0x18c074c53500c07000073e0fc5c1888b22d2884185218050b31bc9c0493bb70e10fe866b3083b5aa,
0x9841e07c0000402749d77700f591314d4030480000402749d77700f059250b80f00164b0ac34d805,
0x58cf15cc959cc21000d007c213e16c60c8742a2b6d8611d5ef8302686a7c65d2a66add38614149eb,
0x830171d647430580b000078277ae0806def928611610c0a40021d0a6d8611d5ef8321a9f19a66162,
0x848a58963386145ce21a5c11669ac0b00c001b6c0b030b4008869065a2e0427314c29a826195997,
0x85217884115896365a2ea41739cc1014c29ac261735934141f001250301fb72b65c81c5c0f82516c,
0xad9720842c00014b72b65c81c5c0f82516c02c21098298841f6681f00166594d9bdd7d608f70a400,
0x736d48441f0006118127074004ec0c07c2c5c2fb860a23f16c0740c001003e0945b00b60c1d0992a,
0x65a2e6d5b28212709cbfa800b0012abbc265400b02c008b22d0723abbede739c8540f51ca086ca30,
0x8209615e4a02c003d6f5721c392a5815e0830c1d000f82516c075ef07c0bad972248210982988697,
0x8b22d0727d8eafb8612abbdce288595dd69540fc4151da6d545716c278d6a313a608f71201d1c92c,
0x739cb84e18380115b2895f996884e14a9775bd5c4818202c008e1e36580c0000c00c1634c1402d70,
0x3861428c1d001b6c09b332eab934375401c0021d738a3861f318876030000b40b9396a8ae2d21c0c,
0x181b57be1964c213d1cd175eb8fc522cd0e0840071c517ae3f1785d2cd29084007da8407c0087e1d,
0x3d129179eb6c4b932ea0030002f4900a400bcd9619d5da80292f4f00314303000241b20302900109,
0x6b9aa7b8210029d071e56cc43aac1c000030856c248e09e6184aaef105ca5dd50570622cc6f03029,
0x19e0c0b5063b85e7adb107000c20213a4210023fa0cb32b1040b4003c0218fcb31bd23acdb30b000,
0xb8008fe847ce133842d000b32ba940b00066996bcc23001b6c0ad985218385f38fc2c2cd9107023,
0x6c4ee014000313bb70925b10908619b4993070230742c0b42e860a33d52925def2940c001f372c76,
0x11324d81218c0b01c059396a8ae2d8c80c34d7e4ecd8b483b0cd6c60c099e4823f6fe6b9e522061,
0x6e4cb3b8f382028830ac661f160cf8426942f86fa8009000033413b01c0000402749d77700f592c2,
0x400f81bdf65b2f13852a5dc265a554458a802e3d6d5b28929e64409001cd72a1846ca102c006da4d,
0x4ac1c0021666afc65a2b8b96a7d8f83856cbc40c000074f8094ecd8024000261666afcb69968ae2e,
0x7c00bbc0c6da4d32ee93b8f382028830ac2c01c5b109075b50853b0740007e833841d002719dce1,
0x4a9968ae2e5dd695a86f7d95c45aee37587416b080674104bf719ea1b9c23cc0c000f842421b4a19,
0x6da4d32ee93b8f3820470a20c2b1982c1f19dc1c106f93802986105439f3b483d024008580c66afc,
0x8041c002f19c431118699541c00188806539d1fc378fc4149a27a180300002553074034ec1f5b00c,
0x3852abbd7700cc0571574ed0559d1a359ac288411a2184f46b830451d65a960191a454924eebc1c2,
0xc20ed6a9e77a9ee9241983197056166da4d8aae971815001966627a3c4152ea58ac425054005b01c,
0x660c076169d6f1bf19603a76be80c001b6934cbba4f3a79c6661918a81d00003300b54ed67469ac,
0x7700f592c201416494380580003014070fc734a210618056ef3843f10a864ec216b0ed6a9ea7ba49,
0x402749d77700f592c2011324d8120153905809939708b22d2cc6f7d84aa6c0c0240000402749d7,
0x2a7695425092080280000cc04ed676b308124ed6a9ee9244c0660c4681509e08ac46c2fd0c03000,
0x10614032ef3843f10a864ec216b0ed6a9ea7ba49130198300a9341d32e0809c0a002169d6f1bf196,
0x32f19f4e1030006da4dc0d0a430cbba6086b46e0a02783041a78ac2c105c1a713840c000fc734a2,
0x296c032ef00cc04ed0559dac124411a06b830450a0758225a4290c064ae6ce498e9c21b8f502800,
0xf832a0a4990c066b29b44eac09e081a8060016ca318374674719e87a8c970a07432ac6601400014,
0x30e10fc0e9da82bea9b09e04ac59399a5f022001a475428060012a5dd695515701919ac47001800,
0x180085a3a9f59abf196050fc734a2106188f406bfc5d7ac060013bc20ed6a9e77a9c69d4f52e806,
0x48054e4160264e5c22c8b40a01c066da4dc0e53ba50a430cb821c67a1830a20c081e53f19828879,
0x6b81fa5683a51cdacc9c37247bbc173865602800400f82500a00001009d275ddc03d64b08044c936,
0x93703ba50a430cb821c67a1ad0a20c081e583d982b0b01e41ea80670296a8b632380105b1092f93b,
0xac7b8d0ec6a00e0017d56c781fcec0300000402749d77700f592c2011324d8120153905809019b6,
0x82010a8ab57d0c67a1eba0b086b9e51390510e7a9c993a844689a5a06c229100c3dcfb239bf28546,
0xa85fc190baad6b006e44031115a17b5687e41ceb1e815000f53c46e661ff832018f1a5630281d604,
0x7f2246a6c4a8ab5031115a17b5687e41ceb1e815001ff831a51d6c4a89f46b9e57b82010ca47adc2,
0x6620c3b875038004170849cbfac2b109c19000156610cbb4758001e7a1eb9d46406de404193911c2,
0xd9444fa5b97d281be2355f516640a99e8cea869c1c001685ed5aa61a7684eb05400064153c40e,
0x7ae049d46406def041939100d7f28298c0899dae9681cbdd7d3dcfb6fca1239460ae34689a83b01c,
0x3ac1d000f73edbf2848e5182b8d1a26a0ec074008020c660f10725698417b9e497081c0001e09de8
]

private def ch_3_2 : List Nat := [
0x2900d7a1eb04dfca0a75061939ca6106e44076a1719c23d40d0001d5f55bbdeb83e82a6fa3369da1,
0x9cc0d6d5b28212709cbfa800d0013b6b00e735ca70d05070281d604431f4661ff6b9e57b98c96820,
0xb9eb0415cd050008e81404c006d5b2821f409cbfa800e002efad972adce158e1458a7da5d7304426,
0x9124a7f2822709860d05429931d6000700870e676a6c4a8815031110200095a6105da09250c708bf,
0x400f85b2f1036dd04c264aab65c8e158e14588115ce879cc0e4edac0501e09de87ae049d46406c10,
0x1ee343b1a80300000402749d77700f592c2b0c044c936048054e4160240602a1666afc65a2b8b96a,
0x2610564cad98e7a0604e3d4ba7080c70c1c9681a03000890b7801a9b12a5ad40c3dcfb6fcb45002b,
0x58e1458a7d984115cc269cc0c03000414197340d0001e09de87ae049d42206de404244929fca089c,
0x200301d3b6b00d12d992b6499e8680312a5dd690991646e3a2d1c24f4f53c4401b803002b65c8e1,
0x40000402749d77700f592c2b0c044c936048054e4160240602a1666afc65a2b8b96a400f85b2f1,
0x58090180a8599abf1968ae2e5a8f85b2f10200700e3059e97734ad3867a4a9775a51646c0b2d13d,
0x402749d77700f592c2011324d81201539
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1126 82 0x2dbf4000000000003f8000000000005b0000000000000000000000000200200004c40c00000c08c0000000000000000100000080c0080c800002201200100005000000000000000008000200001001002260000000010665e000000002200000000000062006000464602080140042010c8000000000000000000000000002000000002300000120300003100000000000000c0133000003300000088400020001800000000000000000000000000000000000000200006000062000200000000000000000000000000200000000200000004000000000000480200800080800406080000000333333dec18510001980000000800403331cf1800000000002260000063cb8f280000006006608000000000006060044063ca8d281a06640cc81990020020800edcccc7440420020808dccccc7d7002002480accccec4d40fbefbb2ff3ddcc0000e200000000000000538e38e3c44776eeeff800080c8514c1040000df14764430410000e7e77ffe677e8000000000000000000000000000002003800000080002080080000000000000000000000000000000800000000000000000003002082202003ce388202a300333bb3033bb33131313f333033133c011020022338000001010001fd8c00000000383bbb3bbb9333a33333930113b3b2001b3310000c4c000037feabfabd290f0b3
      ((Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 122, 0) :: F_1) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x89c5d78d58c3d800c58c2e9870fbc001ed1c5e44c43108db3238008c471751910b32371c,
0xa3071f53f09c7000d78dc01a6745d356251b000727e218bb5433438d802f0f68e35e3621,
0x7c306f4009053446b212a412000bc481b48d47120a4acbc80046b24220db425a6de0013e,
0x1d502d95c57a38219f86c38fd9e24162dabc5e51a8e2932c4a41572b294e108916572e,
0x95242a1d99df0012aa982ea600944ac16c1a9acd5565bd80023289581e5ac159aaaca07,
0x1bab2fb5660c909045a55f4005808048dd34a48b02b33be800ef2257deea6b3b2aa98356,
0x805f2fcafa9acefb28b2dec16aa55c92a237182b2fa003ccb8a4e1565f800af59d9554ab,
0xbd37246b16d1c9088e6432c4a41bf871fb7e20578471ebede800fa9f884273ebf80038fd,
0x8f4809eda572b1c245be88620cc471204b4abe80226bc9f0b91f2e64df4010f8b46578cc,
0x6e55825490a876677e000c09103a5116457c60cadb80d9b90a202189c71791c001dcf2b2,
0x2a44d7873a3321b97eab0c0a8003a322fc308e09620212a44eacbc6e51a380092235832b,
0x8808626bc39cf99013818b08933a485458002a32d931010c4d793e478b8a8008e3322021,
0x95d482cbb898844110661010d5c11aec00bc5da3d76005cb26445400481b45438a0d1ccc,
0x10c4c48bc39a3d90c9bf0b000bb8f0b058005920ca8bb9132e202189af27c8f172ec00c1,
0x14802caaa550009e5241c7000b35eaa97600162b15a3741aca3d2027b691a8e6e3322157,
0x1086e20cc2021ab43c0b5508000a9829b88d6d0a5791310c4198253a535b20a0023e7829,
0x7c2b958db172445200beabc58ae552ce552d5b20ca8521bab4151e2023c5251050017913,
0x9048d64dc14af2262188330e8c86cce69a0505000e7466c8843710a6d0a782542ae5924a,
0x6bb4e01430c8b0010a8dde9740a7d0a4421389cf9780a004427ecc1480038fd80029631d,
0x2a2ca921208d04a2008b86601466990000dc2cc8ead3758b695e8e3c9086e001084e2f3e,
0x249147b35ab4009b4f8bd04802b95c005141a3965206d1440025a6b691a429ccdc828f,
0x5a2f9e54f6f3780141bd51d68b04c5e8003b4c26d68be693b6f4002bab47a883c1f8d341,
0x490bc00b01dd1c760056d046c93005e8caad26140fc6500379603b49ba8cb1532801309d,
0x2b8f510783f1a4300026140fc4c00228f682358ec006d36378680032a4c683b4da7c722f,
0xb0145631d9048e9b4b590940a1e0c2166f559e2e5924a57be24aac6da445d58178d0764c,
0x2c63b2091d3520b212d790ab964929f0ac6db7d23482e87957505a8b800d37e4003312,
0xd5745800640b2211a6621a86531b900401817146255e0cbf520236d5251a8e0910a6e18,
0x57966ac34000682b000d00024447f8bc0086a1a38b356a8abc127759478164f56121fa19,
0x13802ad515782cf22c27ab08afd7f98c893e388862062212ae6a4320d7d1e2716000ee8c,
0xa00b0b2127ebfd086311442341f139b8924456060004f560bce262212ae6ab620d751e27,
0x1f57972c99209000ba61c3c4e00399fdb2b86149e56bd0c42db92358b6868b28f06a9211,
0x3c9b91aaf6e166ae842d441990c120689349560bc48008207036fd8044c2424a4a3c3b33,
0x120489e58a4ab02a1d7cb8666c885965085a8809a944838b3653305985400fa820603000,
0xbc52816005947a40b16d0540d516e42d1ad327d19582022d240c0005832be09034ec0c00,
0xdc4284cc17018007741abea41605b7246346d02c010b69d1842200dc42b93c66096f211,
0x4d28ac362b1d90c8f6053144e733fb6570c293cad7a180e3f6000605ac646dc85b4e8c21,
0x4294ebd5b252e972c992be054db4882954b5a807a900e07d0016001c15557505a82800fb,
0x78bcdae0b0042d02756434dfc9ca33d971626c884401b88469cee4b253674cc12ccd0890,
0x7b32a24f16a86000a30606000e8721d42a008c3de22d58bb5c431a79b0c180005ba1ecf7,
0x59096bc8405ca256856530894b964c95f02a6da4414aa5ad403d480703e800b00461ee18,
0xb4114914a07000ee8357b2c832247a4582b95dcc6bcdb11c7aa60e002c63b2091d3520e7,
0xa48340086070801b49595e1075e209511e0e004a256c2072c96d20b2d99b48d471484b69,
0x8f369088d471484acbb4836512b150796d66b4114914a05800ef7c9136d83310f000400d,
0x85a04ea1c7ec01a6fe4e28e8cb8b136590210dc423563b24da673a6602c1c27655792178,
0x2dd704800773fa02d380392081c0f0001aee7f32a24d50700178ba8b034001874055f304,
0x55599c9042787036fdb4cdad0c8184341c001a9850c7415181c9044a4d839006d0fcf4b8,
0x740783c0001bcdae0300039ec0378bcdae0e003a01c1e62af226244e589b563b21bd1b65,
0x1726058260019edca5b78b80095bba5932a8340b0009b4fdbedc98bba5932a8340980003,
0x7002eb76160b000c05ecb45c00518798b11503a1812d5e9e9b56ab9daee96cb6dd6ec26,
0xae0d000fe0f07800c57b2f01b137408620244e589b563b2235972260dee62db178016c0e,
0x7439cf424003d81abc89ba06a61431d0c0e4824d839001fd6c687a73c76422412001705b,
0x7c0427a17a437c1f68a85996a0f000903015823a03900859d5a615003144826504463a2e,
0x10552923c080023b2073ac8de7a72366082ea687036fd12cca753641a15904a64ae61b69,
0x3001187741abca4cbb4c880e1795568211e0b0f2a807002cd7766185a02e0093d685e16,
0x6af2271610c42340f6d2c4de7a46b9208b81707036fd994d9910d03aca3c0e940802349,
0x154a2641123d38160072375f2070000404eb783d40c1e0aa714761b13dac7647419016c5,
0x8800ce664d840009d539981e004c0b01c007b03578e8039d0dee77047642da4a0b8fa4d,
0x8a2dc631868563ed86a4990e4668d382200634bd00c46b46a2e210a80168be76b61a905,
0x4438fa0b3197c824017d89178d08422008fb620eb4458e61ad143b519efc0b001fb00,
0x6906a4d5d5b86000c65f20900c48d0862e167e8c61ad76a9d02e000e089f50d68b54e816,
0x43afd9eff0c38c30007ec01c6318ac3688d73a2fdaa1d152dd121d004a2ba1d0e801f504,
0x7906038fa83b4822007ec25c6180022c3a1c7d34a0e180b4683f0d6bb54e8160045cc274,
0x23a5df026a01000f40236008000e0da088b5a2f9df026c395e8160026c22a70bc7c2cb4,
0xba5b2da0eb70414d7208dc6e09d0b4002ec65f2082ae90580008b445ba4a12c933602e00,
0x8a0301600859d40ece7e3da28d3080018a0b50445802e96ba00e7a73b823b216d5aae76b,
0x108705217003da281600369b9230a801b0d44384401128bae8431a5230c200005841d0f6,
0x3f224b94c168a250110026d52660e8004eba8cc293ccc0a9c8300062c2948f65e44dc4fd,
0x78746c333b1c0090c9c34008001592e5b215e8689c11639a8087e5a0100011438ea1cb4,
0x2001c4fd7f871f5046e9cc20192f06148a161c6842320988a8a7270056d573b5dd2d80e,
0xa310039430780148c585a04eac293b75f8bd69a841c007b059480c628300017023d82c0c,
0x4bd850d6216d8cc80f1052446b2af5702952579dcf8b18ec8d92b97c36dcc91ac0282000,
0x20d991eb32b1deb32e5b021b75fa882422006289e16813ab09712795b75f2fc81af5a6d1,
0x211489139b3906ccb33bd665cb60436ebf5104820011d90b69628e46b2c851c244e55d67,
0x4682090129459d6d6604001632091d3520b212d790ab964929f0ae6d8292209002391acb,
0x65d3644da60a355c52050002209041dd06b35dd9957671c1212208002ca3d200d36a928e,
0x5cab9f0556da4410000449e5411588263a080002964b690599b567472349011001dd0625,
0x43417534040001e218846a7e1ba10217b6593ca96c0a58ad63b23a6a42a025af215924a,
0x5e44c4310661d190d99c815b4b14723484020048e9a050280102755c37590d97cbfe06d1,
0x7e40da6d1843c43807830100001013ade0f50302c080c07042149e8dd86c563b2190100d,
0x30080803713a1faec0e014020000bc004037880c00fa833440a0000bade00601405dcce,
0x5d6f0
]

private def chunks_4 : List Nat := List.flatten [ch_4_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 3 9 511 31 182 59 0x1b4000000000535680000000001b5b0000000000000000000000000000000000000000000000000000000000000000000000000000000000022110001000050000000000000000000000000000000000000000000800000000000000000000800000000000000000000020000242080c800000000000000000000000000000000000000000000000000000000000000000000000100000000000088400020201800000000000000004000000000000000000000100001000001000110000101000000000001000000110001100000000000000000000000440000800080a0840400000000004400154c580000000800000000004000051d18000000000010100000032acca800000030011040000000000030300000236a4ca802011406680cd0000000002636736322000000000066662733200000002006632263320000000014544540000000104104100020080820020022222666ee0800000012080080082094014000400000019b33bab111b8000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000800000000008a0000200002080cc80985000880c144048045591040404940000040400000000044000004c001080010011040000050800110954800040108000000484000c048000372efdfab9060801b
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 122, 0) :: F_1) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x734007099d735e76598e785db089e56cdc2001ca77d8e78de76c1dd64dd9089c200003709c56dc03,
0x745d35f9c2001c2011c3719b801000709d8771e0791cd729df6c19378deb6cc227a5c20019d659e7,
0x785b6651c4710007200272d9c008006c9aa769cd0019463643728006a5a685dc6001ab6c1e070c00,
0x771e0791b2705da651926bdea7a02200800799e26d9c1769926bdd97742272000735aa795da77822,
0x15a101309e63720000a8188063707d9093dc40017d9153f0a9fc5b1c100001701c7009c8711d8,
0xac0c430ab355ab576c005c1d3502a06c1b56ccde768005b96b441d3000491311b73400394f8355cb,
0x579633d0ee580937795b4ad33849a01204b469a0000270526377c0098677051de001244debbaf2be,
0x74c005ed7e3ddde00004681a0001db1a13a5412830c6800068194fa3b0b11a00076d244dcc376c00,
0x59a60a702c06a957223777e84a046868170779d360540a81b86d4f27100074dda4f2a04f8556d4f2,
0x7bdf169e78100fa3c89474c006bcf97bd9471206915775ea2189a4f3f96f1181f7ee01499380a5a3,
0x44cd61d4003ea921f19f62513798005bddb5c15e011e30002a76a0107cb993de20002a0624376800,
0x2428365a6f1e80013a5412830d5000170578045c0003d0ee289e7000fa3c8a41f8001f8753a0ff,
0x6be37499387bddf68c2ca1281a54685c1a0779e85ad40254933c868000f43dd637a0be3a24613de8,
0x50133aeebcac2beacebfad6c1680001144972d1150800509304b0ce338006a846771e0722602c01a,
0x390d4440003d0f72a5e8001db681a000092260e89008d548004f12b548c3510004d144494cb32c00,
0x126cbb2529144563edeb000048ed6b7a8007a170440a91957e3fd284e8040cd8c9921656de900110,
0xb1c10146804b02850849904b5914ab15929534c8344001a4d146c56002cc7ad3014456198fb14400,
0x3fa453449f5825214400628b57b577a10287ee415ad42b192cb1c51144000b295a696ba96c66d615,
0x915ed628d100284a04287ec1a771aa144049a95b144005aea069ac4b14511440024c1e938b500051,
0x129535303214d00237925aa2d4000588d981df386842142898cb584215144980fa4ea643b14400,
0x2d5918b1b837a926d6100a0157ede069ac46aac5935a79bd6bb194d198693b4fb355115f04599c51,
0x7ac00809b268cd15dc511a54da822c625917ee2e07c51001b8379b569a1053400b10cb1a400b3451,
0xa701f0a24f93a84628277bcc0499d369e159e098100eeab2926b99198cb505a42000d16ca0a73d8a,
0x6c93f4ed77885aa771e05bdaf4e1ef65242001667ad7a5de218096f6ca42145264a8b0771aa14400,
0x5e9eb7e13f6c851002467ac515de214bd3eaeeaf5bebcafab0acebfad6c114400909f88097a91800,
0x629a437e67001d28298a98400089d979451388ea5ea46345b674a0a62a490013f7e1b691800144f6,
0x7fd6eb4000b1069b39294c147322cf00066188f83957965c5084ece000e23a97a985b64c5ed69e17,
0x3f02c22660b4c00a5563882a35bad20001690dca7808922400388ea5a60569e17629a437ed100004,
0x192768200002006de106c0024c9493ad60017a5dcf6b54006518ab4d264a94531ad4001a785da4,
0xe23a97a6d9317b6d1b440078654652d9000ee3d2d6b600067254081d908ad7001294c14732147,
0x84c49130f8a41718f000012d07796e6cd4db113e8ee3c1a54717462394e95fc6c679f784deb1663b,
0x6bde02b400089dd785af226d490e63a5426042848f0e940197140ad2aa133ee905c4ad0019e1652c,
0xb65942b4ad000e94011435cd700169660adb642207dd93462e76990b500069e6f5d4ad764d1769aa,
0xb65af65243450e965c504b213125793e2d40019e1652c84c495e4f84500088626b50d71b1eb089e1,
0x536c43792f1a5476d610855ae189a406cfc2b6d4764d11b01835d69662436a9908c4ad00022775e1,
0x57211266dc002d44d059140e9b6c00764d1711da661947864f07eda001aa771e0711afb65c4001b8,
0x166134b17f5c4e58adac6c5bfa41115a63103191a5cf458c63002d3b4ad2001b32b4ad0015b3b8f2,
0xb6822775e1b659469daf85e43690fcb72c44bc690d9478a062b6e262b62cb481b18e11400f50b19e,
0x671e193c1f18c00768207102000022786d969e17b72c44bc6951c6c18900b6e262a91172cad0018a,
0x18c00764ad6299c649f7768ad002da71245815da5a5947864f07cad000637de055a4f62b5d908194,
0x6d6a009800629f7060af99684050f5001317b5a361a3b18cad089dd786d9651a76be1790edc1212f,
0x775e1b65946be434981669e17690f53f09f2ae34a12781e42605040a6a6598cf21f9da7dc1b855e6,
0x89cf4668a78192f0addd12cf5001aa239e0238007684d13400618260881f7664f6299c7dc2009800,
0x84215692afaed225d2285c16f3d5334ad9212ddd0a02b818f5000f23e90936192000c950d096e099,
0x919b2371b4841a4abebbac6bd4aeb2afac0ad2c1b0ab6b0cc7ae0c6315556fc007b5b66c9f3371b4,
0x3c166710f23e9e64f12b56cc30115477a45000480da286816f798001d5404f0486c2a6710004fd35,
0x4c63608821775a38be97915af69d44b48483e83812e786fc0055133500c3b480085e6402a97001a4,
0x184653deda000483e8750e04b6c278a99a7598f0914006fd6c7f2000a9f781969628fe399b2619eb,
0x982871bade000756e09c7e93eb72c413cceb14693a2cab199ab1e2cb26ce4a6dd001de012dc9152f,
0x13e1604f3a19ab795b6980470ade002c4b146933ac6126cab1ec94a462b3a2635e920a41767859,
0x5813ce86696b9c21a02ade002dd3cadeb7d2f1604f3a19a5ae708680ab740056da6831d1632df,
0x188660a41635e60678591ba87b84001d4f2b7ec41a6de51ecf8986219829058d79819e1646ea1ee0,
0x8a2e288a26b39294c2c9126cbb323a57d643ecf83bc4c0e4a3586803bc000a41698ee200147b3e26,
0x692dab76e03bedc7e9b3534ef002c4b1469b1acdb1ee11604f384e8668b73bcfa8a5b83bc000d885,
0x3bc003bdb66c8dc6d1a4840ef0013f5b1fc8002a7de065a58a344fe39822085dd7858668e2f8da97,
0x584006e09c87945001bf3beafaed31489b66c974326283716f6d215425b8264f489d9a51598670e6,
0x2c6b1d9c0003658578b3c5813ce13a0ec5ac406e1faa0d605900001163514ec6ce1e759937918e,
0x3a14d56c61832c7002beacebfad6c1afc00b12c55912f33aca1604f3a0611a6ce4a6c967075b7964,
0xaf2c7ac2bf4f83658578b74ec91c9c56d633f564001b3245fa9f559b74008466006eda0005813ce1,
0x4d12558059142839c4415d8ed3bc000e1b0a0e1e02d93996de0027da081a69e943c166b7400592bb,
0x8821775e1a5e2f6900db686e592d25e00458edd566c44ae120dade3b18e659e451e6d64ece028fd,
0x5b1fc0a9f78298a3d4003d4ef5c221896285d1354896c7f2000a9f781969628fe399b2619eb68e36,
0x4c4d15b20008569a18fe1b964000bc2113f7b58a210006d9b2371b4841a44b48c21265210007e1cf,
0xacabe5040049529504d2348005b18a8022f7b5696d9b2371b48421569097488f35be0a002516c93f,
0x7b5b6371f36d2100a1dd785a465922849748a17889a0a05c84944004fe466c8dc6d210692afac6bd,
0x5b1fc8002a195f781969184f7392516c9eb7b422085e162a2f1719659212b697889816590003998a,
0x1b95ca0a1669d78898f00a566a61f20001621e225100e0362aa3db094400b1124b152834ac867141,
0x691f24e8c3af8c23115855c4e15ce039d5a6656a1d1c513800194613dce4658b17c95b56651b682c,
0x8002a7de065a44e3998a7b5b6371b469210138006c9eb68dedb4822085dd78594629868bcfe8da97,
0x371b4841a4abebbb1124b152834941b219c1d000592bbabebc1393f919b2371b469210138005b1fc,
0x491281946113ce439c006d9b2370e66d210629a4abebb7cd244a028784651844f390e00013f919b2,
0x690e7b1d3a540c31d5748a16f3c1af54d4159048b7e24379b3138003b22a6cd64001896311350400,
0x858e00017d3d4ef138745b1fc8002a7de065a4e04c5ed3458a08821775e13f8e68bd9468d868da97,
0x5155b430e7001705bedcafdfa3bc00901530d98e8a1e45c08db720c39c00746dc56d5e8962820175,
0x579703bedc3dad08016939c0089628201750114556cde578006cce0684e76bcf03be258a0805d404,
0x69e7b04081846bf0b2a3714003c11a351c50018c4f98e64de4664003b14d2720c3855b5900039d4d,
0x7ea0c7098c59000692c73f0e7591b3714047ea0c7098c39c00b715b56570895633f49c6662d0a5c5,
0x7ca27685997161eaad165b8290b2a371400245599f5f2001a16651a3fd162542c93a9a5a5c500004,
0x7c89c0ccde4f96064de49ddaa09e4097c147c800384ff87893b596e5a53e8b9917c8006cc4f5915c,
0x7154d5915c830ec3909c25545939696129a4582c714007ca27759708a175830007c858668ff7c800,
0x3b0e4270e156c0470a0f66a0c0002a7de063458a08821775e1650e78421485e64a5da78d8f902566,
0x47035001f7814255a6943d96694400382d0686dc54d708a036380005360c57970b70047e96e83000,
0xb717056621896289ec409458a3f081afd3e0d6c0accc2ad6b7ae151ae6ba0d400b06c2b0cc70d437,
0xb715b5c221896515e16387a16675990dc00715fc2b422775e1b65946bda785e436920c6cc4f3820f,
0x5edf6669897fd1c000378421485e64571a73e4e01c0fd3fe1e24d7b7da445a51c000fa468d438000,
0x879d62b9f7346970889a8dad97c89a001b34717e010378515c879d62b99d665f70dc004700470a03,
0x2dc56d70884e1944a1270d1470005f80426adc56d70884e157a512b9eb268008421485e64571a7,
0xb5c2c45837001ed618350dd4d268ec39040255515eca701278472149915c1c21e0d4007da445a551,
0x7d916001665de215c16fa82bf26800852179915c69c707bcf9879665de215ed827da065c16b0aaa5,
0x111c0dc006cd4d578005f9e83e9b87fdc26691c002dc84214570f43bad86d4fa268370dc005e969,
0x80d085cd6b5996fa59820017e80d9a5edf67fd6b47000458e2808f66c9a35dc9a886265c16f0debf,
0x38a026c9a30d582000047091c7e8c3afdc580d825cd6b5c167a591c001755ba288016f5a4f671400,
0x13f7e2466c8ea608000dd825a5f6815cfb45b268c350dc0073e616602a839cf0015b5827a71400,
0x780222e5d96a84d37cdf0016f5de2131c004fdf891982760c93a9aa528c6002c331eb8314c6554c5,
0x3d6284fe465bcf0691b4840c6000c631cf93d97a8182a804df7f5d2660c6001a76da174eda46bddd,
0x91874761e5089e1528f03716f8a1aa5d13d7bd941d000691b48414a002c1ad6c2ad8c54f0c65f574,
0x1d17d524c73d9555ea067f5d20aa016607400138524d0524003e4f65ea060a8df805550013f4d5f8,
0x81a9c5e8e2908b0795e108949001fd74a02662015ea060a8c6002bbabebcac2b2ad2beb00c64dd3a,
0x33ccf0015531d7789938525f23a8e25e8df818df00242761e56a8227853b651b67bdf2002010a829,
0x1b0cc40d4b1404d001244a2c8348cf000cf31cf93d9b65ea064ec2a805af774b92e400ad52349d48,
0x670b94e13d31cf93d9b66bddd7817a81822765e56a82a1365333ec1b0ab63153e4f0ceb2ac949529,
0x3d14c89d9d66a018782a819de13400608ea3e5d87c9aa4f4b90017d318dfabeb1af6b2ad2beb02c6,
0x4fd357e2462e5748a16f3c14a6d2af856b1af6b2ad2beb019c33ec15c2c2ad9923153e4f099325b8,
0x61a978d874001314b5b4855ad25c3c88a2f05a65230e66c9aa7603c00001701c7738021d2c4b144d,
0x6bde43c166231b01d6a0230003e8f2235856d5138b2a06248c000744883c0f0006914a7b58a399a3,
0x386c097598f069daf9e241054b9002a217cfba9db16e52c25c008982905a9c721df07241a05aa,
0x994b9002c62e4fa3c9853156625db58541ba705f3eea76c5b94b0b9000f0415a76be4105591a2cc5,
0x6e0ec2e4005916331aa3a8429318005ad81506ae8b42931800230b91d56b604fa3c8f444c852208d,
0x59aa6a94b82156388ae2348008a1753b24710160a0ccc0012f51c662e570896285d40db682c319b3,
0x348ceb2849b252937d75a99663c1a76be789041534800a7db13b69065cdf00086904876beda3c02c,
0x6617cfb3e2a76e4454b0ea000ceb2849b2529a7cdf6c4113b69b65c10846851b8df000406e164,
0x615752e25937c8c214c5b8a2259963aadb58541ba726321e413a9294c049320341150772d5f96c87,
0x28b90015e592dc5c15989628b740d1bada23000b12c532cb91604f384e85ad73b199c33170348ec,
0x8567006c8d7929c995aa05a269045f3a8fb3e0761d8008962858d452e52f0d961314001604f9be70,
0x9b48569c0a3c1661d8d2880cc0a626b18971d8002216388ada0a42ca54d2000f475989330006cdb5,
0x5c08c002d2232c4b14cb21c0431570330b94bd471987621c005149958e118882c0a695330003e8f2,
0xfba9db96c52c3a800330c55c245b712f2e4df00225315635795b879d63799d664c5001de5e221,
0x6859951e6d504fd69c0ab19603c28359a94104662fd34494505da71104003a85f2c934494ed10441,
0x775e13fa368ce2f65297138872300437dbf5c2218962858c0db686eb7559b12c54ae120dade3b196,
0x5c17d3d4c3b49096d903000fa3b1705658e7161837c004ae124cc48638ec2fc007b4d16298608821,
0xfd8598c4d0002febbabd034f10537a1861d250015b5827709c1497d05000df798480da283d940,
0x98005014003b97089628036de4ec0041535858ee4d170896284f00db79380015c58e220a41698135,
0xa00a249400761e50862f8cd254e12b849336383812c489a0e40153b580a2a00050016322a220a695,
0x122784956322a22896da0a570a54f7021898daa6598f33d8725f4f5398844ec008793b67599580e4,
0xb68295c15ca56124cc4b2a5e89e189022a68d9663ccf61c97d3d4e68293d001384ae124cc386c04b,
0xac2bf4113471a1e7598c4100058d5c896145c16f56cf64117d3d474410000e1b023e1e58c8a88a25,
0xfa3c9054ad3312148000e681db22d5c14fc00631893fd3d0013b8bc217653d4f12baeeaf30ebc,
0x69e179b55b858fd64d550017d5d1221d14b52c00639ab7594c00084399a36c84152c008097d3d549,
0x89e168d868da973153c4ad3456cc5000363b0fa531d8771e452cf699ed5598e06c9eba5131088b1,
0xa0d2f04215161b5878c500134858de4f9965d80099ed5315e508633619f17bdb6314006c9eb4c5ed,
0x18a618e65d8007b68e6d955000110429b52c00886258a163035553154b79422775e10157658105,
0x69e11a12a68e709bc0a5e800796388cc3b52d764257d7bdf16d909001ed6d9bd425435bc7455509,
0x6297639a366c9eb4c422785a32e5810017d3da67b562631db2059f1939df6298614a813fa36a701c,
0x6b18f7515f8ad7448a8c69109001b2210e6424003d21e6d615425b306d7a605ed6d9b26f50140400,
0xb1b24992a651dc6a8bb001ef7c5b65e8004257660633424007b5b67bdf3425d8794227744c3b4fb,
0x194159e1404004bcce2f865150cb1250158cbb88a95059df982774257d3da6731d7a629763fa33,
0x854fe2608e8792a6cda30c67007800629763f89f2ae306c901499a33482c87ad8a61b3a066a06909,
0x7436143238005f4f699ed5898c75982905ae277e60994b8a108d51c66425ef5e9b62ac21079e5,
0x3c06272d111d80079633084d8001ed6d9ef238dc3c1b27956f085558e01103d4ba6e1558c933d08e,
0x58105b12c52ec48214cb0788e62976398fe8d8d86c9eb60531089dd785479b5a31d194199a710476,
0x2f1ed05a226d80d8a0dc1d03c488f35bc8e001b27aded4c4227758a4ecfe3308e000c55c0fa3c948,
0x12530014003a9792ed294c15f131ec2ec00188e58f0db454bb0012f51c6625c970008e99ce662884,
0x896c4854e87cec50a5706d0152b295370f032c721cdaa5996f3fa8db1aa02f241076e202c972ec66,
0x42400794d8085765e8db0008e761e536022085dd785768e0057b57a514406e09c255b658d3526622,
0x7a1105c0654e926000a7112844fddf0593b0009542570441374e865498007a0a7454006e095a81e8,
0x899e97a1a3abebb5c1104a0654ec0062976398fe8d9b27ac757064fb5621898f60a5664993c5013b,
0xabebb604005c1e3abebb491550017d7aded399b62f0dc1d03c488f35bd748a13f000f699debb5621,
0x51047111df2d58f00155605a06e040a822c9e18c624ab3a0fe61c7d8d985001aa6bde06080076d24,
0x33c616729c624b6848e1155e12c526001e72a592511b8a9a29625ad0004411cb577d9200170101e7,
0x1264fcf699def599b27aed531e21898296092a69d854ed7b29c04a12789fca263dad566c4b1528,
0x9c006018004f1c411166904f06bd3f000f65ea4eb55666297625531238fe8d82c1d5c4a613a1793b,
0x59df982844ed7d139ed4c48e1d084a7176651a33f81c8da971b8759f53a1945e4fdb8b709c13ea6,
0x7113a598613d93f5f43c238005e9ed5f53b001b85149958e11572c4b152833c65672296248e00029,
0x8455cb12c533d9c018004113c4e8446c06117a41a71aa7901b8448f8795cb12c533d9c1780023904,
0x23a9c018003d910410000a4b4899d65e08e000ff3a1133585e0017b29c0401a228988e1794526563,
0x210006c93b62976650fe8d8750185e2713c6c04823de43dce46a98e4a9a3a5da44117d138414e8b1,
0x1d5375009c178959397d0f131105a31d40099ce65f58a2f0847b416889b603628370740f1223cd6f,
0x5f5317b5a31d176106364dd24a5d895aedf860840012608821775e18bc846c8064ed8a5d9943fa36,
0x925dd64415a4913001895ac041da2f2d4217aed531e215562ca4815781aa4aa4d681a757a1a44000,
0xa70ce2ac1a071e112542b2868b26414a5011a0004bd47925e11981aa706272d11498008bcb51512f,
0x3aac917d2940400b54c788626a815e6cec4b14cb44d9c059dfa1281498542e13b93ae2628526b8fe,
0x40452a7101000368a113a72cf1491300066125304fc003a85f4a530b255fb2e3ab3113000ce126ca,
0x8be4e3f91340505699fa1a000b12c532d3fb199cb35014040089816b69df0b281a601c44c0044d3e,
0x3b04f1a000aeebc57ab0590e71d95b318de13ce7000fa3cad68421506c687ad317b422085dd7858a,
0x4c5ed08821775e168d8a5da2f650fe8d80da5eda0b0e7b12c532d3fb199c3a85f4a530b26ca0d947,
0x3b155896286cce013e96035a74becfb6a6d0b0c639c00800db1d5b2441401a155886258a294b55eb,
0x87c8b0012fb3c3651e28554f2b5a1506d4ba702317cfb3e0965f0a884e788d1976780a9c40a000fa,
0xa000a0008598c8b4a5303203450907462415e55f6a9e47b0902400017cfb3e0965f12c84db122d9e,
0x149fb37ad62e21506d4ba729908c3e7a960a0d55240ce50aca905aa9996b672c94a45f22cfb77c4c,
0x62895354fe3c9cdb58aba05eb0705f002d57ad317b422085e168d8a5da4e650fe2543b39c0a13cbe,
0x255b88baa0624c80001a499dc6cd8e8b0b800054938953c8b8216e2240004bcce1504c4ee4e3b4fb,
0x17cfa255b88ba2ca818902800b5a15a04904bc5f1529c9385217c00241262e1b324aac240003ca91,
0x3ecf82a00a0017157c3a9ae583543a000956e0558fe2c4bd9117c0002a21899550a41677dc8a10c8,
0x89aa7ad2ab5621899a355429059dfa1028a705f3e8f2b5a15a04900692f3385450a4119c564a43a,
0x268357ed35415eb7b4fd3b98a27058556258a0fe3780d666da7582c3180a002c4b14cb4fc0a775e0,
0x1753015800394ed5f0969a43a002bbaf1a6ac0ef0d4008869408c1a001b202abbabebc57ab068d64,
0x7857606a3019c00029d8795aa088217857a8e1945d8954b63068c1a554f224e100d6c432d3f0e843,
0x31800254f224c35840b8002219441a5de305d9ed7bdb6240004cebbabda031d6fb49b66c9e57bc22,
0x85da77bed9319f70a8c6000353bcf26e035001efb658a084fe8e0b8178f4270583c835852975723e,
0x6d8c60016f555810d61085217afda77bd868c8b83d2a41bdb53c8c800149389a32416f55581afc35,
0x39c00415fa6d5a6840c8000ee3c935200956e2032000031969459f67ee0573ed13201a8c1867b5ef,
0x5bd55606bf2e03585217320f41bcf20d400896285d181afcc8200e76e09c590fd4d480000de430d4,
0x5acf78216e7f18c7dc2a0b40079422784c65f56c7f2003d4d80a8217dd698be381d1767b5b637080,
0x24a1124800202677ac9c3f499572112e0005b0f57f2001d569200003b8f226611570047e9d10b69a,
0xa8eae1d1734310a6d9a70b2113467b52c0a0026798437469fb805b27ad825a421901040280a0015c,
0xb55588628a5177095f781964564b8378923f4b6665d68b62460d750296c139743d5fc802bf0a569,
0x984c36313d801a78796e468c60017d5b0f57f2000a9695907456e1769cdc68db2a5ded8d9860b400,
0x24c943a916322615e8c600149939b23a8005a5a27ee2e669986419154cc80015556621715774de24,
0x5b0376056f886513bc000b4c60aa010dd815be21a5025318008196499d5b8421485d5c318f489cfa,
0x255729390a002010dd8131e617adb269c227b6d941c000aa010dd815be21a5025404007dc2a7f201,
0x85217571074289a415600ddfb986775a4272d65f04c0a001814de2431d6f6313d985eb3fe966c821,
0xd400578374de2430ebe630c23110e4855b1ec0447d6e04c00598355780a3bc2d319018196499d5b,
0x5c1598967ba096320410844073f6bfa8458092a3090004de2430ebe630c23110e4855b1ec0447d6e,
0x73ed169db660a177b5a46198a660fc04dd879630089e1091a66ed4d6ad0e54c5804c000d51c56edc,
0x85dd784e68d8d88bd9468d5e1382d1d487590de21137890923fd8c028003d8f95a5167d9fb80205,
0x628e668c4104c00aeeafaf2b0028135f56c3d5fc8002a7de065a4743ccf069db685ded3458a5d822,
0x2c8623e03700283a396f0d400270584bd47234623e8d75c2214502d002412c0bca70fe2e824001ed,
0x5541da56631cc0bb19092ec9702c003c8e710400580350440f52e15a6c9358cf43fd70162944bd47,
0x6c9d8794d86a822085dd785868be387cd3f0e815090371049c254403fce80d56326622896150a416,
0x4be5e64cbc92c0b002592f25e149963a0810016402c0b001224c543324350007404db63c0dc599a3,
0x1d0136d8f03716668db2761e5361aa08821775e161a2f8e1f34fc3a0542402db86f4410ddf520458,
0xb42d001e57ac84000be675f0204004bd470dc001986272d1104c005f56c3d5fc8002a7de065a435,
0x3d03b0b400901aa6423721c003d81304c00591b86ccf23ea50949b56ba108ee0005da48bd69994fc,
0x6cacf142218992c84e875c0295c42d04d6980009991a43f08705ada7202c8ba31a56986b1635a29e,
0xa0e0457c39001b810280a0c145c2e288a2758c9700278a2c40248004bc37198623e0e52c85d65e30,
0x1b213c87384e84fd601499a2de2e0549269cf925c39b3a21a497025c004a530114f872d1b0e5b1,
0x1164965846f8e80480025dd88c232148e83fd9658cb488a9504a600b0fc6914a21ddf9de8858012,
0x6ac92958150b4000a9f781a6199da321022085dd7857a629860b458048fe178528e0ea048005a412,
0x7d0150a23fb65af26800794ad6c8970002d13cea3a0520b400761e58e1aa08852b64e8821a7659be,
0x241aa08970b65a76d89c3fe083dc98855b86d4f2240001499a8fc920549c001b213ce81499a709b8,
0x130ed240002603f8567c250403c83f000040b4900b400794976cad531e21898265c0260009a761e5,
0x124594b06c00058270e83fd9613dd82d0928c02d58e22a56d3629f7241301885d1b0e90b40010c49,
0x6e2ad140003d96609822775e1b65946d9824b64369c2d0dc621b05d8c0504b04972d110b400394e9,
0x760928c0904c0621b05d0b4001499a8b89205463000371886c17630b50508852c5c04918cf83e8b2,
0x8858784e813c5c8c0500000ab10cb0b569459980d497089dd786d96d98269e431405818ce86584f,
0x37dd8584b70012f54d3e30cad001043dc9a00097458f609966098001845025ed5886265c1e818c00,
0x110958fc2d001860b48c0106309822775e1b659460a434b5a72b4482dc4b10278098003ea6d5c225,
0xa1a6c40dc622dd7f2a90067a1b84dd76e4620011172cb70009521a3f18c00231e8012dc4be6d,
0xa80af7dd9d6596e02670024002719a774920a09c001e81846200062231e80b40407edc8fd2f1102d,
0x6d9827b52a45ad58862668da785cf65c1660b4620289c268f42603f8549474cf20a0ab785b83fa2c,
0xb4006e04026611aa6785dc25065d9791ed161ca618e813cb48c2982400733a7c0d826000265e9ef,
0x3c83f5ea4061818765e4160e813d968c0922402d33a652082600098252150fc00619ca8c085240ce,
0x761dc791ef652d908022080000982207dd993d517686a09800775e10982600221a50250b4003d026,
0x89ca4a102b7741905e659cdae24000269e83d2225f96301062001b66c9e57bc22b6426000266a982,
0x2bcab3f82b001efb64980009a3e99a6e229250001ac621499a54577898903ea296e0900017e2a4ee,
0x881f7664f545da1a8ba001ef262d70881f93caa0018269d2a270001499a5457789a2c6e2920ac98,
0x5a26618491b2db176301300066c534b213130495e4fb12400060192d4926442b000940802b08000,
0x9f04c644839941788a260f9770968a7b55101d8672a981241b1b23017425000b58fe4b214af995ed,
0xaa4176e2653c9ae064005dded619ca1246cb6c5d8c02b000633ea6d3c9755ced68542b765e452e78,
0x1a6c40812f0dc25268f40acf26e040aa6785dc19544190003f90018220859942b00019765e40ae26,
0x2e9dd7841918890095ed54594256432b4fa1200900177898209e2841007e094002bcab3f8200000a,
0xa086d0f800605500942b00050184250020274a0e66019000097da065a4f65982d5c0262a9822712a,
0x5611f569a515d6d7304c000090f80a49049000252b53a4a2bb122bc30ebe970c2312dc5655b4751f,
0x3a0f73fdab658b420a089802c572c4a6ac5848cf59d9c14c004e928aeebc30ebe970c23115b47557,
0x769e4690fc126d25104814c8c010573e83812e7814c005c221894a158d4c878ec6c0570004c1ac61,
0xe04b9e06c0004429e3f9e01f7743815c005a5167da054c5ed6298625d98089dd786546089c85e43,
0x11c6b002c4b152833d9a6721a5ac6d000095c1441886c3e8f25f848010b556d918486c000572e9dd,
0x7b40487994571508499a038003b06d1ae554e95b5ad898606b0006b669f056cfd8615c2d17889a60,
0x9a038fa6c229669894e80e0006b6c04b21a782d63f061d903c1152e9b8440e99414a11775e0a1,
0x3e8110017e120042d55b6461804400038ae5f848010b590d947b5771aa263f85e2a5913f61256c0e,
0x2a6265dded25d9478422044007d8ba775e103811268ae120ff90ca9899945dded0380018c6d0446b,
0x44005de2608016a1265050110000e04461111502d63f0601f7864b6506a7b40e0009a2b8483fe43,
0x768c006000046432c1947b5771a85a898fe080b3a60721e63404400061d9045ed619941255054452,
0x6040e04544268ae3fca9899777b58625d9414150038000246c6802000181038115101100022765e2,
0x3fc58675e5859d613d5b6e26f04400345ed0ad860440014cf62a9666089c85c2d4a9a45bc1878420,
0x90c1131cd17b43e61811001947bded5de262a4ff1f13a3419d43e162aca4a10180015004577898a9,
0x28180017e0102078418046435104804400088282117789a7fa11e82a559290ff4a2166742000018,
0x569a50a11f5b47b730110007c2a62643977629ed0a00026811044007bc986282207e4f0800049067,
0x2d63f3e81f5c2259b56356d03790fd8599306000060111857b4e928aec0430ebc56ebe4d0c23111d,
0x6089c85d2a691a3044095106723004061e62d643110625c221a51772c1e134422024002686111057
]

private def ch_5_1 : List Nat := [
0x22ada0800023004044ec3e97089563531e48c444054ff9e1930421c0600012c389e011000f659820,
0xb682ca69670a02d709f070c09001595727faa0156ae310b400b12c533d9c0a0000121256e188595c,
0x345317b422775e16198a660986089c85e43690493f144b48480604c184f739196172300817889889,
0x64005e2260a4169802ca682d59c18002036adbe761b26ce57038007f20106426039f7818095a516,
0x5e16789a9a0a4160b2600600056d590601927a3008196665a143818002269fc2905815982315714c,
0x61b2762301080e0013121da43f0180953a4a2bbaf15930ebea08c23102e47c18000184a02865a12,
0x39169459fb8008498422085dd7857a651866280e0612d2b45c09630511b2038006a9908c4180000e,
0x4a2bbabcc356d342a626b548498422085dd785a45e9866290e6307c802183622f0196903800268f7,
0xabcc3af1a369ebe7bcc23118a478fe1796a620331f00399236569a40bd0b0640085c0e5f8650113a,
0x80005bd72a582d0017e194044e92856c784d0260009a3f85e1947c4e825001695249a1953a4a2bb,
0x2126108821775e10612d69da43e4fc59a9a0b0263dce40b5500ad96172306cada21d4405a2608178,
0x4b5a369e973e566a682d0b1500acfc1954a391443805c12e3403800749ef6d89c0b8006282545998,
0x6961d06000459989855069cf95982d060000382e6198a065fb80025082144599821261089dd78418,
0x1fb800615b13a4a2bbabc2e30ebc62abe308c4061493d8fe59a9a0b2146902656d1f4756d1ec77,
0x990330c921080006915b4310e0c07c8d8200011a47c306a6367596d1ed5c85112691884340356819,
0xec38026001a91c21e0940030d89af8c231019064004e928aeeaf30d89af1a369ebe308c406420,
0x95a456c2b572112653c0c10e384d6064001c0c17748f22a620c00075a1e6742b002149915c09425,
0x25442aeeaf68c19064000a21262442001b62703e00025085e593db20c0003aa3809400aeebc6a419,
0x55b2761aa090614e8c3af833308c40c9210c400200a7361f3618200002e3d986628fe0803019426,
0x1704fa72308e029889863689385410a3e935d018002bbabebc68c743c04156e97992360c5867cded,
0xb41ce98064005ec04061695243e0657d5b08408821775e1080314a02810865185893b0fa860b1,
0x3fd2b16019000d81404e84a9c5e2260a43100186368717b5b2760193fd0f160722fe985e2260a420,
0x9fa1c5e00d001a98a88ea607243cac1be229800d034004a028194f7391962c43161871081f30644b,
0x7562358a25ad56f05000194f7391962c4d4a516f035f0432935655b8421403d4b0755c97cff05058,
0x7cded055b2762386a8240353a30ebeaccc23111e5a98800c1442d2056a149906f0ccff034006a0a6,
0x85dd7862f066bbabebcac1a31d0f05980d8d8d8a5c4e6c8757b4416295b698fe17a0d2040d00186,
0x1bd6384622624990a53c98047060005c159895c558cfd8599d050000600e5f56c3d6002103e5a422,
0x1fc1d08229849b8090006259d38596771e1638554f0200016028a8007400050fa3dda9185fb0ae29,
0x8c02b6cd2b849ab771960900029c2458c2b6e12b849b07759d08022076740402000222894295c299,
0xc80019418090203dce45c2218949e58e300adb370d2b06000184207ec20000ec3e9708862527963,
0x665d979022085457862f5b02eb5594636614b64068db29a033000f739170895c358dd68794c79193,
0x9b84c000c85243012c008a6126e04900032120492a56388832000f43fd708843375a126e04900193,
0xb98a1244b131933841d0e07f7769907c08001d979022775e1634386524b0752d4582c984fc68da4,
0x6c125878330e0003b9e7076840e1dd088845f6d507c0058e228942911ca95c295980088da345b0a0,
0xf9693e696598320003229c440201f5c22112c8408945776126c038878480cc080017db544b00038,
0x3644c0023d921f916c4c0010b374f134c38001ba695a842c3300221a0c4b210218d62f03d6c984b5,
0x1655895d41857002b330ab51384e001f9824a614c005394f2986416ce3138000e15a130c248119,
0xf5b726eaa168002984a4ba4a930bd1680048d272986416ce313800ac0331304e14c574da9d2984c,
0x7fa5d600620005a1705b5192e3345a0006416ceb16c0048d323283d51902a2595170001385716932,
0xcc002984a4ba4a1903300033130380bc5315d364e69d1802f000385686216e0b741f962c38001c9,
0x8c0fc9a29a0ec938542c52e6c074298882f169930cc5c16d464b8cd07400138570cd323283d26d17,
0x5f516524b50740021022085dd786358bd6c0ba612d58a635940f969688877ed2d3e5b2529a35996f,
0xa0c1004000074ec3e94c665708c637879695243e315be5b11a0740012237638de580a29dc325c01d,
0x8dc2f21022085e18bd6c0ba616298d6503e2d52d3e569691663f29a0b01d0017d459492d42f00225,
0x8dc325316037832000440741d0016388a252a5703e82f0001d75a12862196d61085560041703e848,
0x390de121608bc108556c9843e3e56606a306ca406a9e464dd6849b50200053199761d6849b30cc00,
0x414483f61637de464c1d000f43fd597161637999074004bc080bc1d3d0ff5c22112c840882178433,
0x56dc59dd5979c1d0001d515b04e1d687a2f64de45b02e9858d0fa403e5b259a300681d0001d11032,
0x3dc474f8c3afd898016f5b10802000075703b9e75815b9dc1d0022112c8408821775e10753e4d160,
0x6182e5f56c3d600211690862f1d8050200006008aeeafaf2b0075630bc6f88a256a4292a5708a660,
0x7eccc5a4fe07400aeeaf029a00600052569459fb3d5cf034007f0095b0090002a7de060348c01008,
0x11b3b4fb354330018c64de4a81aa6ba400781e001b80751612c137eea08b19f50432000840d412,
0xd4127ed690c0fe2dc960b12c98045058b50c8004584b0c0fe04cb727e992a2300ee926c85e07838,
0x8bc7601405000520ee990f40021035049fb162995a4303f83b178380012f0dc660c8f20983f0cc38,
0x1d88c04a1997f295309d84510cd79a49d10c000e43a1744a002220e0290e0005f56c800845a421,
0x1583b2d4150e1630acfd6d6155801052d709e2800f82710db22e44f06e408d29c6a82399a9264410,
0x5a4f60c0fe598104bc379b4660f8332dc265f0964b213115972d43a1583634a283d170040001605e,
0x4d54837a183f4146641a00010aeeaf02818b49b26da303e5665bc1a04000b11331a435074127eda3,
0x56eb0690fc06adc330140bcde860fd664140001a3e4410453c4d2bf58e255bc1a001b66094490011,
0x2d4110008408821775e15e98662810022170501a0452f4ac6514020040009b4650901a002bbabebc,
0x7a217046bbabebc56edcac2bf3c8ee4f11564a8404400044fa081154be8407d92044001952f11048,
0xec37a6413068006e2a08b18c87963a547a05068625fb1e0132503705000268e81e0738d81400008,
0x562d41d6452f3399a7ec45b29892dd9c19ac94a41d00292868157803e935aa0740058c3f0943d,
0x5bc2959811060671a6c4b14143c8fa074f458c3fa557a6198a3f89f17a302f9b24bc32078aba4805,
0x1152c9c859040008b2926d6152a0ed3ec332c9e16d982089d97955204000014104584b886263d970,
0x198132de9c5f01012c84488227742c22e600440004193631d9792a00881c785aa6d5aea04b0904a3,
0x68001988b0680058c1a8882905000269758a1705bcf23d1630fe225e8250a58aa54fe178be4bc37,
0x21122048220854b775e168d7a094156198a9e2803f83e09c4306e99a7263069294c0390d17f29675,
0xb2845b24b74a466050006448389db58541a89a920a415775e0089d9795aa6adb2146401501a0004b,
0x59811158685ccb5051558862812d7521026085b660a40044003c8fa581755ba286716f0501a4bcce,
0x6c00158952d4250c0217958a211b20b9ef12e219e1825c0157745f068005a5167ec3504814000f6,
0x45666e0400689a5d6285c0f458c9988a110a69506d6e01ea09f04b0b8356282c3f8070020036c75,
0x5d2283d1700600001ebbabc18028115a516b49b63e5660b407000f619d6604400b12c54cc69050f6,
0x360070000ab12c51a40b01c000148c01d7d5b200210218bc1802ac4b146902c0500133500184d56b,
0x133501ee046bbabdbb63116b4a596d98a7bc0b0017d5b20001d33501eeaeeaf5ad8cb48e86c987,
0x670157d1914bcceb2845b24b74a466048002685e5d6282f9704be5a3d0f26f5bc6ba402348899418,
0x8454795b39265077415054006a846781c8060002103508821775e1049fb5e98a650fe060565acb5,
0x5f01001400158682d56e054fe6297a7bc21151e51f5b38fa490540027c180557a901866ca3005400,
0x1c0b029b8b12c51a4143d9660484b886265c0293e8f2054f40fd7a628fe178be4bc37198132de9c,
0x659a16650e02c004584b898f69e67f29c41378ab245e53f8216297a028004900a01c000140423164,
0x13c4b89a840a4a2a70e12d80a002bbabedc56da45640a21022085e15e98a02c952e2380280037a18,
0x48004a0427ec610400001c0803a175ec04029280a065185fb5a5898689529c55125e10942179484,
0x8593a674130000f030258b969030004584b886263da7fa116f0a55979d924f0c3af8c2accc455ab5,
0x5721102de5211b2b684b04a2605de011daa5100b00022085dd7857a6280b29e7852c0c02c003f534,
0xa02d814dd24046bbabcc35a516551b63e5660b40a0000803a175ec04042bbabebc56eb069013,
0x4d5c8440b29c069e23852c0f02c0037a18625964e80b0018149007aeeaf5d228b48745bdb63c007,
0x456c13570034e93c194e4658b4862602280c000c3af8c23111d4795a5a98800c030017b0115b,
0x6180f002bbabebc1d00b0317e77978898e40a4169800e80e3969803030005655ca086e3cd0f3500e,
0x1281940f02c005ec0b0a189868062563801800031281940f5ec1003000064e43ddb6658b17b431,
0x117e77978898e40a4169800e80db8699f000d964e8030000456c0304d3a57211194993921865804,
0x701c773802134090a9f78180d0140a5f56c800845a422085dd7862f01c0885c0c0180baeeafaf074,
0x1701c773802134037da008156c036d101400524e23997d5b1fc0a9f7628747b4dc6d80400001,
0x1701c7738021340301569524e2398045f56c7f0bc489310a9f75d2286d96f370f30f001
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 780 68 0x14dda00000000000bfc0000000000dff80000000000000000000000000000000022203000002000000000026220000000000002020020204050110880008009280000000000000000200000000000000001001000000030440000000000000000000410190030000200010500a01212486400000000000000000000000000000001100008000000900000000018880000000000088180001810008044200000104c0003086002000000000180000000080000000014000040001500004400004cc000000009014004000540004401801000010030000000002600004000406042030000000000898008a6cc0000004e0000000000818808a78c0000000000151c000095ed76f40200001401545000000000003414000015ad56b40e035e03bc07780000c1041faaeaebb880010400416ffaaebb28041041001eeeeaebbe800000401d9c8c820202201041860c010810754404102aabbffeff844404400faa71820c30820a808210a0000357775f3ffddc00000000000000000000000004000000000000000000000000000000000000000000000000000000000000400000000000000000001400030f3c0655596be0a288aba29b9d988a9c88b888089abaa8a80800028800000acadc000a88082040001bbd1c19fd881811c3d8b8018188e81001cd00000ec4a0001bff7ffd5407878cf
      ((0, Nat.shiftLeft 1 122) :: F_1) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 122 (fun hT_122_0 => (split_var 137 (fun hT_137_0 => checkRef_sound leaf_0_ok a hT_137_0) (fun hF_137_1 => checkRef_sound leaf_1_ok a hF_137_1) hT_122_0)) (fun hF_122_2 => checkRef_sound leaf_2_ok a hF_122_2) hF)

private theorem refute_cube_1 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_1, validCl a cl) : False :=
  (split_var 122 (fun hT_122_3 => (split_var 126 (fun hT_126_3 => checkRef_sound leaf_3_ok a hT_126_3) (fun hF_126_4 => checkRef_sound leaf_4_ok a hF_126_4) hT_122_3)) (fun hF_122_5 => checkRef_sound leaf_5_ok a hF_122_5) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_1 a) hF
  cases hc
