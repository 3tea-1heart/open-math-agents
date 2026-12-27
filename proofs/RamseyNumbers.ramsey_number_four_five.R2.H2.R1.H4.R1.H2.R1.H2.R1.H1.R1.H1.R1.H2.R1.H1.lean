import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1`.
Each cube in `bin1` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((746529, 21, 38, 26, 73), [(123, false), (129, false), (127, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x5214f35cd7001353d99acb8003e0fe4698a619ad5d6240cec873e26a71794857780e457b9e850b2d,
0x2388c02251d42a55e6100f03d4ff36947001ee7c2109e293ad1b9120418f94700147c9726c9d3c,
0x8b63008d82089435c2436694773dcc7510a4a4f01e4ddad5470020e692c06a14751c0072dce3bd48,
0x53c004ed975370c63b2d61f2e62d79812070f5773dd236b62462833956779dac80bc377e0cd35d48,
0x1054d609485926257756a45939be7fde812a264bde1c6c005fb2e8797981dad5dcf78e000c671b,
0x974437aa6585dc9c9c009225e7272f00104bd9ea7a24799250120833368b922660c6020b0398ff27,
0x7a9fa91dc120ceb921c7cc000cbc4a20dff91e5d10dea3ae17705fb72730003276b32f128837fe47,
0x3a26470733003026f20c880da2d936cc800791e33a3310022d8c18208c2256ab3a9727cc1ac412f6,
0x209e486a3800333cbc4a7fc43868eb78e44965c3ccc006aaebbb6ca609ac412f67a9fa91f327920c,
0x8913f0cec8c6d8b5e60481e9c0f57771906cc1ce5233350d7c609923e6eb5bdaa6f6008072f02289,
0x991c19cc00335e486b02209bc92220840b80e68b8fc318082cc6c008e0f83f91acb581619ad5d61e,
0x62d7981033a703db21c6cc1ce521e23be54772736aaebbb6ca608226b15a412f67a9fa91f1b830e8,
0x51f1c53f18c318e8e1974fe7366cf76797781d793d92266a38000f83f981678f741921619ad5d624,
0x461896be02669749380e4d68312997678205fd2d4fe5a41e8656849221b512eba5ac5e7e4c412c00,
0xbb6ca6f1ac7d904bd9e47b5ea7e9e87c21170e455ac3d620b39910d796730017e87a276b4f73f6c9,
0x6b2ed12c009cf2f128837fe0210c318592e422457b5e2725e78b6a599423736119cc006d5b66a927,
0x5e44b3e0fe675814d51965d9e5d13f3dd06a0d866b6245f0330300d56ac8a2e7389a9d7ba066d9aa,
0x1292d20849786aa12c008da0aa39a4082c0a19a8a55f0311fc3d5ec8d800c714fc630c5da0381e0b,
0x65cd75370c5da0381e0b5e535674f841d2361d9a625189564e6b575890330300db21488c236701ff,
0xcc0005d97981e730013b535978e000511466c63812e36c631953f1c4ecd712c00c318e8d80012d3b,
0x3deb668f330019c8d8f74e986665a3656b68e17e3e19d466734e55560a1f62a2d0ce55b22c0521a7,
0xcd000c314bc393a64b0f5b5975558bccd9b3f625461ce69601616be6fc884b733000f84659e5f185,
0x19b3dcfd89518679a57fa015d1076bdbfa0d2d0817f594afbfae10305e7e6869201210eb650d85,
0x885864e964c35756230fa0e4e968206bb356fdffae80e179f9a18c430d6ccd0004252d6960110f35,
0x78a267a1ee50b360017e87a27cd187ad9a3462d9669974d7340013fcd1356759266907461a36b6b6,
0x9c12e179fb995e5ce000621859164e7a04480626b39bdcdc00629979164e4e8447fc4a885651252e,
0x695276f1f6791ed8443dce2489485e78d2e978f36ccbbb55657b9b55aed500083128e98856572c49,
0x112218b64e949b16b6240cc0d02ac8a2c317f9a549cef6f03f7da3e7b442846a508ed5001ff806ba,
0x911e679659991aa7aaed3d5acce00092252721e3506700ddcb7f0e934b370030dc3f3759186b55bf,
0x6fdff806ce695e849e456215f6f1f6791ed8443dcdc0fce1a7b00320ce1fa1c23b54003bdcb9c1e3,
0x82b340031cccd769ce0381e0bcd0f83f99d605354659e5d0f741a8368d7ccd93fb553ac628d61b1a,
0xce4004d59d659075917fa39c0805a56f529cd8008e197c3535c3d9d48d8993b351120169529699bd,
0xcd9b3ce73a6299e938f7418448059b694fe49dbd6f214cd0003e20a66dd58973a0019d3e19a66d18,
0x22da3dbf805bd69529ccc00c33334ea38cc000cc2d54ecd7cd30c4ea38b54005da73cd13ac370f,
0x65f0dc3d475e505825be805a56f12751c0081d7741b348020169dbf51e2151c0069529699bd83b34,
0xada218b48b5f982cb69cacd3fcbdd46a136cd000416096fb3a001a5cd179825276f3340013b8e0d7,
0x8862d8c13fcbdaf609ac4aab34d9decec00cd200805a7ce97981d773dd0648da35d5866fc44606c5,
0x608238c13fcbece0ceb3a9422719acb21bec9d043adc17e9eacf0007fa00806beb15a76fc4473c8b,
0x3af3e002218b5b16b44a890238c2480cea50882cb2327909c7704ebcf4006fc448862d6c5adcb624,
0x868eb79740001bccf73ecf80003a8920d247908286b3f00248cbc2c721aa90aeb60b13c0b15795c7,
0x72dfc335c83a4d25a56a1bf3b0013fcbdc66aa42bad82c4f3e832b372315d006f2922091de4d0400,
0x5e60481f160f5773dd0648da35d586606b65f8fea733b6973c7ff3f9202cd058acb6559de7688437,
0x736c80ce246b4af7fe216ff3c0033a805a56f127cec00c370fc4334cee09cea016f1a549f340018b,
0x3117e879432bdbeabb4100105824f6cb9354699268d86ced435173c695feaf9af73a21cf00042527,
0x7fa00805af69e216fdce4192fadd89956779d83772dfc334f405a43321595a865182e1bc0fe2ed82,
0x8d6c8625e473e474fece7a5e898b4300200806c569dbf22c148b6b5608567f2b30dd8995342001a5,
0x7ab45002559dc3772dfc3bc1e6c5a7b00330f21f89182594bb2beaed10008862dac5ad891820ceb3,
0xd15aabad8208f466c5ad892ed6b1047ab3291de4d1c00b7d652f6870c831b23460020ecbc8291e5d,
0x7fe01aeb446258a4fece7b959d2349d1d4357d92d2800868eb791e3933490003772dfc3a4d2d2000,
0x2bf4c0013fb39e8d1e51989c7d1c006097c87eeb3e4336aac8839cf4feced174b0020c33610d0dbf,
0x2ff47001cbce3026aa7f9c5dbd3c0071dc17ef4e0018a73e55ac5cbd34006c5a7596c02ec33890ff,
0x2ed656b6240cec0b204022ee4d353fd1de83e4e89d9746269c4934e9b1ead3e2d8c022a5286349fc,
0xd27510000b1028b4a8be7fdde02136cbdacd4400a5286349fc2ff500034b50dbe7fe016f34c3bd2a,
0x9324d03f51000efce1cbd2752002218b6b16c5ad890233be300cea508ac0d4694d40d27f1740dcf9,
0x86a773ade36258a4feced454357d92cd0006e7516fdff8075269ec0904330f03287c1308e43a1c37,
0xa1db99041390c379324d03f3c00334c631acf18b5e60481c3dd04fd4252968d86ad97e3e181d2b47,
0x349fc5d0373e749d1c0089ace6f741001bf7fe01cf1a7d4a26b39d5cf000b00330f03287d8208d43,
0x99b27000485d6479329c0a4377e32770727000bea2c0b0c5fed1f0d5d44ac429ccf9c6cf800a5350,
0x8cef8c03350ea508ac0b233e7fe020c68bc9f18d1f1a10008b392a935e86f0377e2c590dc113839,
0x78f27830cd79349842470ddf87a549d0b417b9ea79a5f411aa6ddacbb5b70033c8862d6c5ad89182,
0xacdbf7febad13466c5ad892ed0cc226b2c8411ea91de4c6f02881c6368b6a711c5d31b0021a9dceb,
0xd15aac0aed791ac91d047ab3c0020c3371bc6c0050f0fd2f0dc6b18c9c00d0b41d15aa6ceebd2c23,
0x8862d8c29c6b4be089c6a2f3d02f506dc005f34b3e5b3d17420033c3e4e85d34ea726cd3deacf800,
0x68d8666eb63e0fe6059e4858b5e60481f160f5b7c9f1b6f9ff807416f1e8d0b4ccf0ef3e524cf974,
0x5e4f64899a51c00812070dc227e17790f183231a506d0761e6828f06b31b001df6da0a6d8003f509,
0x6fd77419b700147c733465d3f6dda57fa00805af69e216fdce4199e624f89559b5fa2389d036db1b,
0x60a238b57c6fdff3e6bacfe48721681721ad01fa7a734000fe4a59b4a400695fe805afcea215e607,
0xddfc780ef078dc69eaeb003c0f000cc1474eb0dc3db73f5095d7345de075e609ced470012162d64,
0xf00037b4b78327d14e96a9bacf2ed6b1047aa47792208a0bbc9c00371a73fe4122b3c002559ddcb,
0x9df49628377e13fb3a43d01e80e666c9c006fdff806ba0f1896293fb3b27d2437d21f85074072265,
0x1798103d3343c8862d6c5ad890233be300cc22b232737aa56259ed353fb39e894650988a40f000,
0x170a4000fd425a34a599618f63e6b65f8f86043cc3939c3d8264a1f8b6eb5543374daab221373c3c,
0x321df3f97e88e8a6081f50e106fa13001aa18206565df77c00c39394f70fce9be60a0c816f0345f9,
0xadd899567772cf429213824f6ce974525c7d3a483a00820a890f0005e6040f4377f2763441690c21,
0x4bc2324dd220128849aa12c008544bb55478d93ac62386571cc683c695fe802016bda7885bf73906,
0x9521372cf429000824f6ce943c3d495f223c35c7d39f94eb188e0e873b1c64ab7c692257d8167a8a,
0x61d3b290003e11a67a12003188e14fc7147001a58020169dbf4184b5e60481c3d5dd3a8e1ce626b7,
0x84d3b4fd7e3e19e7a12fbd8962900065f2ecb613000a451146745ce6be0241834b203061a1e8497e,
0x742092900029221895b16bdfe809ad87a30694345114761877639066257781e455e4f65f143ceacd,
0x5fa2389e8a6065165c80564a40013fb431b799593a9f0944005114651daf809771dd0684c002918b,
0x84da57fa00805af69e216fd065dd3ac623873989c72b79531a72c377e1fc3d01690c21321df3f90a,
0x61e1e89d3f97030946e112c004160912dd012c006a9ac42ad03c05e7ede694400291055e60481c3d,
0x6397941609485d06267412c00695fe805af885bf4184b5e6075dd3ac623873b1cb1eb7c69868497e,
0x51da5c3dfe805afcea216fdce418a460a235fa12619a3af84b0013952d95290002904b5114784e07,
0x5af1b00105824f6ce9d05f143b5400c330e4e947291d1c3e218b4777fd82ce94b0004bc330e4ea38,
0x1fde8566627b9c184327001be3860c8d4cd8431b0f743c6c00b1e4673d3fbce5c7a1ee6c2627c468,
0x9431b00143c6cebc9ec7919cf0693fb39e871a6290899c6c000cc3db22549d9cf0ddf87f0cd4fece,
0xafeb3741cd3ad2a2d9452148b907270018967ab1c6d8bb1e4673c1a4fece971e8719ac8fd040edea,
0x65dcfac73e0013fb3a5c7a1ac6c1047a9f07e8262663e9b0b83696bcf4004a8ff6673c0018b656c7,
0x6b3e4fece971e86b1047a9fa9423d7988bcf3400e6430473d3a10d3690d00210999be704ebd0000,
0x412e07a9e491ee00020e6b1b0412955ac4036b3cd0400832962e33d001be386b338400b1ebf9184e,
0xa7350411c9021ac9aae0000cd2e2e0b80007e9ea0a5049085ad0400d01c17b8399b74171a3f1681c,
0xb033e4fece7a0e13aee0952620ddf8795c1ace20664b6bd10d00031a2f3dd05c19b6e03e66c5d1ea,
0xc71a38862dc6ab66c5ad1de247fe025f8ef8c0f8606d5609798102308b1ba94aa24b2750d0d0cec8,
0xcf2d00164bdd8bc9c0073f1b592f762f1b0018665ec7cb71b001bf74544b80004eb188e147619d1,
0x200b92a8b1202b91f42001e8cf848a2c31952620ddf870742002477a904975accf800c9d86b22c7,
0xd0a5cbcdac7a33e410487aa8b94031d08000cd8b50dbe3adb9d0af66b217725c07e6ce05c1290686,
0xc6d3b4fd8171ab3a972dd09445930f3849262dcd3ae464a9b906a419084009a898f84824800618aa,
0x7aa50acc00741cd3af026e5ca78e41931a77912a3e48b616bf38400b82218b5b16b62408d828c022,
0x4103b04f1bd0800b76b969edd001d11de211dc005116468f0f3860c336100e6b3bdad60c31b001e8,
0x5f1e26a8f985e6acf88303c413a5ba7723e0be71950940c687d080091a5cb6c1a6a9b06b18208a3f,
0x13b649aa5c5e285e6acf883104e9905bad0c0073d3b4fd8171b4262c3d5919260a1f88d718b6eb,
0xc9edabe2f760a2369d8b0f62d5f0f9d13454ff432480035dd26aa6ad140003a8910483904e96eb44,
0x1048203f088f8eb1648b0be42af671951c17c210a08390923fd0800249ff804346f4775130fb7742,
0xcf9e4384006099287e238b6dbbad7c6fd8b0f5aa3e57133743789d869e179a9683bef8cf9ba771e4,
0xd1276248004ed3f71b425932762e46972db069aa6b022b7d048fdb16b6240ec13c6ce16d60cc2732,
0xc3f3b2480081207a7177484927fa026f4341dd4468f0fb74e1629cfc9edabe2f760b4569d8b0f62d,
0xccd8259170659b5001815fa23a2823384003e0925e60949d216797780d3577a267b9427a24562544,
0x1de028862d6c5ad8902360b2d5c1cf1cd9a65a0e3e543699a4802c522f3c36a98ad2931204b00144,
0x273c30a48e18288d7e2480012cfd4252952d0dc358e5d49266f2e5e60481d7748ce14ecd76d5d1,
0x4d51866d4b0030c8e1475f99243555657305b59b3f625461ce616c74340061d97ad96d68d9c3dd0d,
0xc53156d4005fd0d5d9b5a4d3b65d3567507a39d2434005f992a0d4b5d2930023667106a35d16d400,
0x40b13c41466b6240300da2cb30a2aa6f1fe801af09da8b2a9207c208fe93002167d8e2805bca4c00,
0x1866b6b6519a3ad0004ee3835d97c35356759a6590748cfc4631650dd26260aa3a45a4de7791b5,
0x5fa1e89eb43dcfd89518625d1739749152da0c2006418adec2694307fd5ab2488a4c0007c188fc18,
0xa5e1108e930019c664f7434002490db26938d99c8e0f75fa1ead0920030c292c90017680e0782e93,
0x6b5af891270300da2cb12c945a4dbc6fa008592e7b56b7ba26701c97e6d604816a1ada001f6791ed,
0x5f21e4d6b4678f7434005da7380e0782d195d10d4d5976793b4fcf741981744777fe02a0e218b57c,
0x35eda000f84659d464005f174a0d0d000923e0fe676dac32c9435828b5d14199c6796d248004650d,
0x68d756593b5fa1e89e83ad9ad080190c1ff884186febb425a552c005fd0d46175a0d1966d7e4ef36,
0xc240089a067b9b60014b669854d59b3dcfd8959e695fe805bf6d9af4b528594881cabe52c004614b,
0x8c00ca9422349fca18bfc5400806c5b804401e21949ad890040340a8fae00013b35db36d9bd73ebe,
0xf0006b44a89252035e302a8b3ce3e2cc07a4e97ae2bd095fc0f4379531b002218b5b16b62408cef,
0x68f09606e0695276f1f6791ed79e11c5169c55bf7fc34b22c069cef6eb1b594761c92eb7de26aa14,
0x3c12c924e944c330d63b0fc41769ce0381e0bb6b13591889154b3e0fe4659d5d1854d59e3dd06,
0x1d10d16462185b22c01c9a7b7efd0344b2ce8708c21b6c3d950370be40248004c0f320de39484b,
0x52d86b22c069c4b520b32ee55a1d88095f99cb16075fa795b524800592dd622550ddfc07824a194b,
0x88c0c0cd4b61ac8b01a712d482ee5562272c59e36d6447954b0028324a15ae98d4ed8487c0c03433,
0xa1c23086db0f6540dc2f902df0002006418b68002498508019b20181cadf24800856ba6353b6121f,
0x68da5c4d276f1f6791ed8454b74434592dd62245249022cedf1cac80c224a2c0d24800b7efd036da,
0x6f1f6a4de412cb30fc007fe01129a5949273bc0a0fdbc8f9f6c6c410fc0088546595bf7fe01c3f10,
0x59186b20310e5fe809a512877855279483d6f00a7da40791e30de700fc000fdbf1122d93ae069527,
0x8b703521e4955880c6029c04a78e52b7c006be021de15634334eec8611ce8b54b0030f68c3f62032,
0x5115a6194b49edf7447780a2d2c584a4d3b6f20035d97b988c5c29d752df002150f58d0cd3bb2184,
0x5930f68dd0b81086f315001f6845edc24007447780a2d2c584516934ecd765d70675d4a6efd0003f,
0x12cb35171b511646fdff6204a93adf0018652ec849d486f1fe95431c6c00c558652efd49efd00144,
0x8054b6f127b7c00c3f3bbf4005da0381e0b249b16b6240300da2edfc26fd8558d0cd3b6122dc0de4,
0x8443dcde70ce1e3911e6794f2179f9994251269784400c330d63975b7e09bf5445195a619ad8933a,
0x7903d40a70ce1e340644799e53ca64179ea9951f376110030349d215d98880e0782d437b40d791bc,
0x68f1a8b5d16fe157fe01ae98d0cda54feceb22c069d489558984595665433d8fc6f17680e0b7db09,
0x2082f3a23e6e72d0023851d8468da58b6be73b270019c664f6b7c00b7d3ac623851ca461b1c6121f,
0x62727c357781e0bbf546569ad6be2480b3a036e701f2d740349d2c8635ce4ee2d6132d0021593a55,
0x611ce8b733001a5c3e016fb320013a5130cc35a5c3e016fb3000209cb53a5130cc36fdcb40061ac9,
0xcdc00cc186b27275db0d5d7325195a6b624ccec773a2d6113b35d975c19d7529bcd800634334eec8,
0x61ac95da0381e0b7933788546739a3696becdc006b5af8920203733a2ec773a2da4cb3124f3949e3,
0x6bdce886be0021141909b7d2dcb7367db374e944c330d5de0b6970fcd600805e49488f78cf384400,
0x854f63f1064b61381e0b6240d9168b19b366f1d056e1879f42001f679102aa8bbcd80068da57fabe,
0x805b76bd7f5da0b8850d6fd2dcc08f7d9027934300186c9f0c63abe519ad6be1e891fe8097cccd4b,
0x634334eeddb0184255a7af4ef0528630cbf7f346002008048fd1000d093a5130cc358e6970f7fa00,
0x4ed8d85434b76c0089a7102863bcc32fdfcd1c0003346856db0d2ddb002269e863bcc32fdfcd1c00,
0x2c736002216fdff2ed6ad1f48037360c215ae833256ddd1c0087e24610308553b637480034787d84,
0x2526094a09016b34a002aaa2cb3aa8007fe026fe216b6aaa2cb1d1c00d1dad8900dcdaaaa2e02,
0x5acb71aa9d405aa71b4b19e4594d880b1c817a425a1c379510d2c00969885c5e286ced7a9fa79b4b,
0x6a9ea7e9c3d3588ace5ad34005c664789e54434d00215ae98d0cd3b4fedd6498447eeb33f4aa1cb3,
0x4fd926111fbaccfd34b76b16b818b3a1c212505bd29faaf5c3050f2a1a43788bf5b34a0029d406f6,
0xcd8000300dd1eaa6b6216ff4b0d030b76c069cefd2adb08c22a1e862cd6a30cbf7f34a0018d0f53b,
0x80e0782d27437097b5e440b36d2a1f891846b53b8858d35e156fdffbdc340c2c0afc402329d405cf,
0x955889c1e3911e5992657a85eb3af686da8d2c007be055d9e482f4a0013a5130cc358e5d5a3c3d76,
0xc3205555477b608621a30f654b014869f4b0020381e0bc25ed0343d816aa6b54668dbfb02ba69d48,
0x8b5ad87a246117c8e30c4097681e0baa80dd3400746156353b4fd926121f88c335f2c84091fd2d76,
0x521a7cd80080e0782f097b40d0f4cf816aa6b54668f47b00bb69d6b520b795501bd988ce33800221,
0x61b4ad35d1d2e156353b4fd926121f88c335f2c83f10247f385db0c8155551ded8218868c3d952c0,
0x3738519476c5ad5228b95431c6e025244a71e48c6c006fe016f30f57f0dc6b18ce000825f65ff36,
0xb1c77741ff8080d861bea2d490c5e79171b001d17821549d8d4ef1c6498487c33b21cd5557681e0b,
0xc64579d496f200d1c8cb16e668f4b00101a75cfd1c00c6e218b5ad891844ee38c318d8557681e0b,
0x522559c831809e312a52c6c008862d6b6246113b8e30c634d7855755da0782ec71de020300d7368b,
0x3d97c87ab4c6c00c6e164234b746156353bc71926121f0cec8735555db3881e0b51947035b16b68b,
0xc54008474342736c6d3a5130cc358e68f0fbf5276f2015da0782dbfb82158b58d6113b8440061b1b,
0xa55cf0fc006c5ad8904b036aaa2d7c0fc3f002fd5da0782f15bf4005f98488f1b00315b83436f127,
0x591960fc00bf6097db4a5da0381e0bb8309694500fe21249bf7fd7f4343440addb0040089a72312b,
0xd36e0001064252dd0abecb55a5c146669966bdfe3f2186f33724800512db68f0fadabf0fd09d0d70,
0x8e97f08018c4ecac4028002c5b99a3b980001c8c8f92b21c7373cf5a3a3a675f05ae3a001f6d2a93,
0x6b5af87a248c127b557680e0782c0da2cb10c64509c2890ae073716861ed79d496d6636f20009ae6,
0x4262d7461562d8d5543f0021166f1b4ed4dc318d35d878570d63975b1c3f24877745ff80a218b5b1,
0x7aa854100b2de875acbd2c4003fd16255aa2480e20a85290009225e178920030c4e94729186af982,
0x842117b8b1790828a0922d9aa5ad012dca4002472c4b1002cebdb1a6a3182498e5d73f844007bb3e,
0x6097c87e2dbacf9745bf855ff336ba62d8d0cc3d4ed3fb22c0c731b69d1352181957496249729338,
0x3c934000cdd248292092179aa3c901799f82ddec5aee00020cd25e420a20248bb6aa2f405ac8e800,
0x5d12aa2440770008eb3874d2a2d9656b6e03a1242f9347a9fa991c14d0004127f2ddaaaad34789dc,
0x8453491dea974fb6a981770cdd263a840b1074257e4b10033874d2a458405d2898e800830f9ce1d3,
0x7462d6114d5c18e290004ed3fc7184c6e1f8b6eb745bf855ffae98b0cc3d50ec8b01a73bd4895589,
0xb333d101be8073c6f148000cf1b96b4d00063597855d18b584609702c40068ebead8a42c58d65e15,
0x2ddaa5ad161415f6f9bc804be0015a13948830e8491e32f9ff869be2f800d24b84d104974fb6b181,
0xf9d25e420af4c16482dae08c6ba71dbe52548002479328902e8b2f97c3e4cdd24b84d2a94125d,
0x1184600349790829344653610880392e28b8f83104640534006fa01ae9bc2492a6a88b406b96b14d,
0x3bcb14ed3f6131b8b6ebb2dd172e150565562c330f6c82f9485f15a1394d830e8491b9120838fa4d,
0x1696b908cf79a7129000bea8b0c448001861190642577c9c46000a4519476c5ad87a24639755dd4b,
0x2d34a1ca4001e82910433dea7e96b8186a762535a1c7704eb290002dca45ac373306090ca4000b7,
0xd1ab31602ca08390923f1600091e899745b02d34a1cb100338458ff6a8582d8a4871e491e899745b,
0xa240b160006a9ac404b1000b179228872317a1ee6b4305ae065aac8b00b71a9e222c404110194ebd,
0x6131b87e238b6dbbadbf7fd8b0cc3dcd1645c6dd5f0f944ccd604a4840b1160b82d8ff8a09379287,
0x614f92f86a59a9811d3400224d21ff6b5bf884be001cf748f2731c37ea542898a3eca40013b4ff1c,
0x614be3e4b7335661a3145a4280013473dd5748a43ca210f9fc30a601104a7fca40020633c50a7abf,
0x5130d639755dda3c3f10419b71618d856f791adb6118208cd75c164c4db366ca4508cf35050412bf,
0x33dd4c24be0017f434a4002c7bc9ce160004ea3811800416097403f000286803f9cd79812071193a,
0x7d2a86e0d8000d711b0c6397780e075e5185d1852f90582674cc1892f80029143591975c19d3ee9b,
0x6e4808f8d52e2763540054d6e58dd91af29a43281ac00360d5651b4391fd354004f14e36198399da,
0x9f0d50020c841eec2830c2c9674a2fa79e4360006b0d58322f7928902f3da1cd5001d36f96a43138,
0x6bda790a3f099c2084c81806b355323e516364e4001745f1431388b354d874d6a430682163e0acb8,
0x8008b3e628815ef390005e60481e4633c500557784c2a410fb48325549a57fa00804cc2dd81c99c5,
0x72d114f00069735d12523cde34d0006598565532398009d1a03930cc39395456d51d52c3d7c759a5,
0x5da0381e0bc0d2d915ed03407791e74d1466c5af8091d40c340c28b1995d5a48c1f2b99065425887,
0x390004fd4263615161872f98487e23b6eb874597625cebc2c3398e46713c5f1924c8be002c950e73,
0x82d2d86118914a47b40d791e750e634d06a519b16be0240c30a2c665a47c9526472ca2aadd273111,
0xcf3ecd86f9382005e7e54b0020c9d9be0f9f94e05e52000670e4c31395b5924f0009cd7680e07,
0x13a130a86a695fe802016bda722c145951d40c68989482e14b5b0c81f23f90e5409c11a2e3e0b94b,
0x50dd322c4e830d93fcee5d0852b16b33cfb3614d000b82b23e2b0004c97cb25435e5748120791815,
0x69d1d40cb75395374e0c234d93fd7cb2579536044f000c3d615270e1a17991953000b622d6153800,
0x16b880cf790fba258102e9652c006359785458ae0e6746f04f2746814b8db1851f1a695fe801af,
0x7b83d8725d79153001532d88b5ae2052eb833de45d03d45a5d6a953000ff3b97452cac21085b1553,
0xf8db001134c99e54c0074cd93821054ce0001044051d36d5d001535f1133fd162d88b6a96bae0cf,
0x9183d58c001f053951cb430ac21085b15610019e3ee7d36dacb43047a9fa791e691cf20f615179f9,
0x381535f1652d8db585415cdc533ccc3ed637b9e8843407edbe1793836c00b41aa77e1c8fde40aa5d,
0x8055faddaf69dbf40ef0574b736e0c9d9d30f47c85548919410f9f96782a7145e908ed26cdb000cd,
0x811430333a6e601a25a503547b2d8e5dc07c0e3e78c2f92ce0002735e60481d77c6147c69a57fa00,
0xcf330bec4901aa0dafca18af31d6b58400716427089b099318f9b9520009d0f6824e89d97c5d03d,
0x6c5af8080740d5d58d695219e7629b520003207c95264288fb9fde86b16185458b0c306aafc58c00,
0x949e3650007fa016bdbe5192d6fd6e0030999c2a1a9487fa016bdbe5192d6fd63001a56f146b2d08,
0x695bc519086c5af809be40d5d6516b33ccc3ee862794898f330f6540ddfc07838ae89e000bb124f3,
0xa5ccf140cc3ee86679e8bfc8852215161d10e1f9bc30117948000330f6549fdac586c4085480016e,
0x6c503574b72794827800696016fd2d4d1610014651ecb6c5af80903575484b5d120e4e520006516b,
0x1185f3037920b5d9778273b51d48000e06717680e0782d18914a40300d5d143c0ded79d6358546,
0x51f0f660006157c50d6e002c7ccd630015536c9e521435f1183d99c278005223667147cea0169548,
0x3b4387e5c96dc006d19c654f636da036c005b9986d19c654f636da066000461a09cd536d000c330e,
0x7ea6128a6399c3736c00c2414a19b72885b98ea7a5c332ccbbb12879b8180b1b7001fa991c30f615,
0x6760381e0bc0e45969613ee9b0300d7b5e751acb6c5af7fa0240d5d6b2cc6ddbc421e13b5db70df8,
0x7393c58d9836f0cb25475f19269600279a76551846d8b22eb82780036d855f174279a0520e067176,
0x9d348390280030f584db0031c6131b87e232793a512dbc318e696000cdb469ef56157c5909e00189,
0xf0283dcfd894be2793b11b0c63615c358e5de0782c585e58746185861e436d445198965dd16be02,
0xe8491b9d38b93383c8f969ae0137ac2290c3c0014651cb92b57a81207055768fa093a1b90f000,
0x416090ff3a86149d39c77e4e80f9e47a6472f8004e944c357a81da58070f5db3a2780013ccf56446,
0xc2e1391a1c6d321199d3ed3c001195f8e161e279d53f944e4001ba70a3b380007da18859d036c00,
0x466e15fa27392dac268a740259e9480000d4f1d05210f6e9cb8fa4b02948001ca78e4b52000aab09,
0x6e63f8f8270ba8b09c0087e2461030466e15fa27392da9ea8a094e4001886164546d4887e2461030,
0x7f1c50d8e092d0f78c2e0000d0a8277f27a0444f8f941099fa284270003e05a64950a172d4143cc8,
0x61e27a293f606519a20d9f9db58400915e7526636f827391740ba7a0e016a18270001413e8650438,
0x52427001c5380e00003e0e0169c28678d74911c198e645840d09a3e5840087e246101b0c119b857e,
0x915e7525630b97446d3c3900d09c0023c433ce5278d6300027624ec6e9cb585f93814133a7a6f9c7,
0x7b57a7931851e38695fe80201c71af69f1a885ce746c7b06b76180601d0352027c244f504e03b189,
0x6183087a248a5035b8692b5cb2e4cea2c0ba25e4cc4e8911b97063e5a4137ae40390005da0381e0b,
0x694ec519476c5af5ea0481e46392c773a298c1ad87a245f0692b5430f1e4a240ba2c2b0d64709c00,
0xa193c000c11e64027800a240ba2c2b0d6470f0002798c854db09cf6416090fcbe9d1ff8057462477,
0x26aa725c749b7001a1141736d0009a90a699980017e6498144d48001bc6f8413bacd8f4400901e,
0xd38a07e53c5697c60af4ae095b19b84ecd76d198a3dd24f000681b46d0005f9922c5b7685b45bdb8,
0x830cd791698d4685f231278007413c3e4e84917cd38b950d696e4c08fa4004d3c000cd790825a5c7,
0x6e13b9717e698fe7600061dd2a71b80020c881e44f000b1dce8a6305d5ad87a240a8692b43c2793c,
0x6f1f93a2de0e082104a0a1a3d052b8765d835d7e3f9b76a8e40013b35cd7001a1611a05c1d900198,
0x87a2440d125b82a1a4ad2e4ce5d17ca2c3c02ce45a4cd3a20c6e4c08fa4004c9e000684f1c7d38e4,
0x5dd3a505ce382b76aa5c74938445db390006954451947632156c5af80977918770d0ec4949e61830,
0x5dd3a73ab7b044f3917e61e1e89d3f97030946e139000a70f83f99e390e4001be7414376000494eb
]

private def ch_0_1 : List Nat := [
0x820a897680087a2389c3008ee1a2a84605e441e2b6e1854fe5c50d64221ceaee516e00076125,
0xb84e40029c3e0fe679aa5665c7b9d285dda001b85f8fe769b76aab77393a5930d61472c3cffd11b8,
0x61dda0013ac6238c6b1c6e00035ce4830cd841b8495774e9ceadec113dda5f98787a274fe5c0c251,
0x391b8c3577c3d256fb4410e0c769b36a13638926429b059daa386b7411ce369643fd85390006de5c,
0x1ac00c3577c3cec138e05a5da0018287e23ae17c13cf93356a2d86846d69618e04e8ec5dd6700165,
0x73986714e0add0346e428fcec430a16156e09821624852b23e832640d5d80f9f9b85381793f1acd5,
0x3540091967594e4685a07661f88d70ae02a2d8685f81513c144d88c2df255b32633cfb605da4e941,
0x265e43ba281c985b1ce40018c0f58b4e964c357760a1f88f0f3b1250cd7cd10e03e7085a1e47a647,
0x5a969280687ea1f265823b9dbb1c6b5d17546ddb001ce1c96476c003384f40ec568dda000a07ea47,
0x87e2450dd90c2e17717e61e274fe5c94427000fe54daa65a5c77000c3577c3cec4974438332830cd,
0x279fe802016be21519bf69cd585646769db4ea386e141738e0b1eb7b04ec1ad67619745951b2d88b,
0x80e0782dbf738ec792c7adec1381ba72c0601d4113f0974ddd585f95250871c27000279cd7981207,
0x3d9e7797097b6539c1c70fa7a1ac0009e3667d3a51e386e18c65615695fe80201861af2fa2167176,
0x400fa759a75064114c9e0021fae00c1ae0ba25765d0f61ac007900d01e3e9040a69e444002666663,
0x6650069e41356099d1d3625493e9d614d411ac005db09291d350cd5000f64659cc257e879d3ad149,
0x27800812081ae216c5003bd86665a36b6243dabf2b57682c8601c0d8f86b001d13c5ba72c6b6109e,
0x284e598c9e0018668ebfad97e465a1118fb47d9d354008868d6c5008c18668dad89020afc0ca504f,
0x709fa8f244285e398cf3394e5000f66717680e0782de44089e744f16e8d5400fa69cce505c27ea3c,
0x856181ac9e665006c5a7885d13c5ba72ce58267474d89524fa758ce5046b0019c5da0b3e9e433941,
0x2798668ebf13d41709fb911c778e6139400400fa69cce505c27ee3c0b09e0023667d3a51e3863195,
0xc59616d4eed39610021ead83059c00c5986adac05f040c4e896d5e4d38e8584004e877624f16e9cb,
0x919776f161400fa6c5a776e416e9b942ce50001510ab808e845f1652be240f1db001a359d7c59313,
0x9d034396216c50068dad8797c50d646f1865852aafec0c404f05040c3694394003970d5ea07c3f10,
0xb39e8770008f80a87c23612873e181770006c5ad890ef2b40d21a3e584003d9058243f2f9ff80574,
0x9064469de33ccb37700d0b61f7fe02b85840a4f83fa426746c07261bb472621aa422456d88f73d5c,
0x30474506b970a3c0b01cb841c001a335586292c7afeb60544f5f94158621595d13c48672dc27e9fb,
0x744f16e9cb904131d1415a9c2072448f1e33ce611b01c000c132e431d0006224b951e30f9f97f0f3,
0x13a744f16ea4104c74505c227e3c1b00036ce55da0381e0b7b57a7913a8e1b8771006c5a780221,
0x300995a474001bf495d82460c24400708a17e89f000ec42dbf7fc34ae42206a438f0c026569c5074,
0x3b10b745bf7fc840d167b017c615641d0009041504eb860b131d09f245ff0d1dbae4eb0881a90e3c,
0x5913a6170d5dd753e70f104917fc308903c24400401b169e008846cc3577c3f103e912339741d1ba,
0x770006157cb1ebfc4c4e22f3c7360c294e5c516976c00281fa91c994f0eb1d8e500015ae2bf60986,
0x5a9c81d92576c00280687e96a265ad3ac3c741e48a1dd00313770a07e8993add02a4e539400c5169,
0xa240b25e875213b35db4a3dcf7490a7740025c93bbc97001db3e4cd3958287eb822ddd5a5c21a5fb,
0x3e57c59313c59b56d40033569771c27e9fbc4c2d7217c60a1f496b81a48b5ab3c2b26172ef8c21e4,
0x792471bc005a93c6b6240f1fd000682be247d0006f9bc805df000f9830e85f34e59125745dd001dd,
0x281fa264eb1bd7c60a1fae06822d6acf1ad77c3c8a1e41bc0059186afc8bcf1df7f46f7d1f9bd03e,
0x2db51a0ac2e169a1dc25226b4ecd7061b4b0e8f73dd2428180016aaa5ad6d4000d16776db5774cd,
0x3fa9c6dd8a6a93fbb5c606a3f76c004ecd765d8a5c126389b50018225e1f88eb80a97c0522879289,
0x9bdb55f9813e0fb2e9a052c180006887e24765db2a4e439000591cb61ab49bec7afc396d4145f8f8,
0x7fe026fd2523c436fb3c830cd84018c4ddc281fa264e45a93c6b61e8928991c2602ca98fa96591cb,
0x6fdff0d030892f8b743c2b0224f286734403fc18001d01bc767fc1623eae1bc00596996b46f0006f,
0x6da5c73c35001ad1a6241bc00c35775d70fc401813cce305fcae2bf4918261838335646146f494eb,
0x1d0761c77fe610b4458f8e4001253ad89300459523e0f8350ae0287e790a5d9908f83f81abb5aa,
0x87dd93e0fe6058aa1d3f972f36ab41bb435001439848b78c452b21f892288be3e2be0206829909db,
0x3e42b334a08f96a114b63ae61cf0768087206000594353920c281db2a47680a54b84720c41d4a8b6,
0x831823356439418001ba905a70613a8e1d172d86b1ebfad84f5f941709f87e9fb9106f0d5825f21f,
0xaca0a2d6902ccea269f5d43500091060ef3c5a7801d16fdff9046cc3577c3ce942f10338856e6b8,
0x139698f8997e82b114000d54359186afc1513c8613a4122c14cf2b577c35001d083235334a979247,
0x2656913dda305fcae2bf0f83808986616474e8f911d75516866f0404a8910014359186afc1513c86,
0x24491000866e6bfc3d86c353a39400056b8b16bf08813616433e4c15a499281fa390009063e0adfa,
0x5a40b33a89a7d750d4007ea472643e7f169304e4000e5244cd3e585b1ebf7344e4a9452d891000e4,
0x544f218cd505699070d281fa0530f2648b3af3cad5df060000d4eb1149183235335e43902b2828b,
0xa2ea92e035002318a0b607000072735e6079187468c18885b16b46f87a243be302b4356097cae0f9,
0xa954807d3b35eca65c91a3d98748970008c6813624400a3cfe73c74001df22d2a11400071e4a240b,
0x6a897001a16d1a05bddb000e55f9926dd1c6b11c0013ba3dcf7490a39400338c11fe7825c39951cb,
0x685a05bc505096b1a897000e55f8fe6ddaa76c00bb6c62551c0033c7123f25ddb3951c5faed3f9b7,
0xd4970aca08f96956c117f07f6f9df116cd4aacc254970023d0504556c6871df90fa4720897471db,
0x950390c6407740022cb69063db30117f02b2828b5a40b1fe894f1d8b342407a8676c006097cae015,
0x6814b2e8a90028b8f80b045fca26430f9e40e639951cb7d0009063d045fc0ac3ea2c0ba25e48e5cb,
0x52c00055dbcf1df841dd051f40acb84f03ca26477fc0b0f8a97f296306b5745cb9bdb55f9813e0fb,
0x3f9b76a9b7000354f0887fc3c6d400cf1df84035221ff0f1e44f3048e4681d82272d699bcc10e643,
0xe83accd25d5a2a6b8afdd952cb6d11b5761df7fc3c79082c09b74ecd7661d2a720e690970017e,
0x37400d39d877f447fd690f077305fc7904120acd07b02905b71013b35e8665d9809170748dda48a9,
0x7e8a0001b922e4139000569b9106418f88b0adfaae099765692a4c17f1251fca9002893900b0ae8b,
0x772aa020c6549d9ca2a400334dd2816956cc17f1b91047f9052577c454aab82a5821140028099,
0x56d3c104ac21484afc45000453e5245f0ce2e55aa2db98f8a94974e6f9df805694a813300ca90c45,
0xfcbe9d1ff8057c0f15a790e84934e6e4ce2e63e5a68b04deb0c6400600025c4583035334a05f0dd,
0xc1a3b64450021506144519476c57a81d003be465d977619ad5d61e8906fb1c2a2b44536cf641609,
0xc0b6bd0a9001c27e1fb305c85a9252d9df3fc970004562d645f18288c450003fce9ff5917c87967,
0x800ce6f16a3fcb6300006b6212a4ef3c5a76fdffb00302a40025d687074e7e1fa494c17a5bf7fd6a,
0x724dd0003805a86328001287092848001c1165f87ea420dde971254beb07120290a4003bce96c5a7,
0x54e451800121ff80844929c99a9ac6c1b3412d65adf012000685a0635714f0003957e2c69c9aa57,
0xa56851ac51222125c48001b1be0e55f9923e0fea71cf6f53f5c6e4121e8cf92594c82470dd12000,
0x11000120ff77dbc80201496c569c446fc15c22f892a21790e5374ad91d48b1a3e074b9a9444000b6,
0x5a84f305fcaf41723e4112000300443adbe77cff256bd0548b21a41110006e4a9110a05a06f88497,
0x931e90ddf85a1c23bcf13a481720a1928810010b3adba12228792477a568709f8984371bc002d895,
0x110356b6211bc818a0b65a84f338e96e8c17f048495bf30dffaf430092c0a184011000791e3a2647,
0xa264110029000956faba12000884816ea1a12045000453d8f94498b3357568d6460a1f88c33b753c,
0xa201eb1893a95484ecd7a3d8a70107114002d8456b4350a5b95a0484961a997491c1ff790377f017,
0xd6286b48188429001b977dbc7fa00805259df49b15a7051bf0dc2f7f015be2438863e0c4396b4b9,
0x5d5a30d4293bce9301b133a215a8812da280a4003ac3577c483fc35000356b6211bc35000293fc45,
0x6592211400338e93e8c17f1a30934cadac04a81e102860d40062d644f18287e230cd7cb74f9448cd,
0xb01dc101efa27022086f1c00069f4c905a3148fa770ce1c00063445114004ed3f5f8b12486f0018a,
0xa25e420b029206f71c4577254345fc0dc350034e6e5ca954451c1004a9a32eeb6595ad89033b7435,
0x595b1400ef68dad890332b4b9b023e10042a2445000703b8bb595b1401a36b61e89033b7435b0040,
0x600059313614353a1246e5ca954454a9b169f4c5964168caf12442beef1922470c42da2c31000bb,
0xc357a81f0fc41765dc440a4f641609ce9ff5d1dfae8315f22389c23122844a8ee69db99044210524,
0x78e3e91026706630c4003d9058243f5f21e88ddf9d2b461128ba1226a98a9f829000186303d4e944,
0x291edc260b3f1e477dbc802019e9a705c3e400ef68d86afeb6b1c865857e73621465cb6121f9c00d,
0xb1c86584065f9cd885cb952700e5e390e44709c1506632fe865d1196121f034268f835001920a576,
0xc260b790356f9ff651656c50068d86afc07584350027a4203e6f200805a705c16400ef68d86afeb6,
0x885656e9cb2ee413b85378f4e5064498c9a0c40068d86b02bf69c064aa892ec0759561108005d9ed,
0x73654b1d86401b1885d172cf10d4000c4353d9058273a0fe747fd7477d890d0773c442400fa6c5a7,
0x11000415767b7095fde782e7a915e40f989a35d13c5cb9c1e370644108000fd887b7097427a4203e,
0xc43550d496495f65c42112746258a4cc1800176c257f79e0bd39c77e6457903e62670a35cb744f1,
0x40031002080d709555df65cfc5b59974d00885b109c0009c6b062048217a5e53a51e386e18c854db,
0x65de75b59c0c74a0d59935431001006c5a7802217446c3c6536e85c27ae10d40077dd33f221665b1,
0x3cf440d5006c5a7885d11b0f193dba90415ae2d208de8a28f85f827001a3618d5ad97c0d4005553d,
0x8f1c20c400400fa6c48e88641744863c4290002936d7f09c31655887416dd2a0565da11f9fc4fdeb,
0x708b6b64188486744f107000621ed8a01c22c2968d866b6c0bce210d1e8746e193cf11702a6e950,
0x88d1b5f0270002767d8287e235b6b85f97c65da13e13f5559e742051f84e7e6080c4f9449ef14a28,
0xa297e5f1190c400071a5cc9fe80201d12056bda7155fc885ceb1d8609cdb8274a7acf30700067d82,
0x1ed17e087681450643381eb3b10f67042001006c5a7802216f1d1814f17b6086ea41056b861023,
0x88503745ceb1ec1adc428154074de77116d55d976844f321559e985620164664f8fd7e88e270681a,
0x699f60a235b6b85f9a13e19e09e000a5a50680069c8b09c27000db415085fc31695fe802016bda7,
0x3e58893c2a09c27000ef3c4a70a40021a418f01505e087e5fc7989a7b941540bf266ad441c909c00,
0x2e4310019f60a1f5b5976853f556f33e1e809da722d2a409cd816287bc27002c00d1ff0a4869048d,
0x8174a7b6080d418001a73bc860c43513c14d2a9474c3100208c25ed74dbc8067a884172b5618fa9f,
0x8e1b8c3d8cb26156481c069a361abeadac7afd7e5f02736d05421196858487d6d6565b03031801bc,
0x70000040200f17c31906398f06a075e97b5e535068005d9785dd3306800c8f240a018c330e4e947,
0x44047e252708437fe340d2150cc310030fc431209d76291185d57d0702800209cec270017f5da83,
0x3ed794815012410c400528310c40058c407fe862ed6a30cbf7f035002d30c6d1b5c330c40005641,
0x9481f20ec20ec39951cb8d00da4eac2cc35001df7db09d29ed12c23a88350c586ad8887fcbba4c0d,
0x13480a8cf2730450019d6599a3ee63288cf508450013548d9d1100065d934ec42000159041101243,
0x6759a3ef47150b75b01000173130cf30aa3441d2120007f24330c130e645951e70663d11573130cf,
0x905bb0d40061ab60d6d70300da1a932cc42111844ecd763615b1dd1ab0832aa5278c452fc1090448,
0x6113b35d8d856d105450904110108797da63c0f22a0450019d66a9b3e1844ecd763615b45d2054ed,
0x1291133966d934ba8c35dbd702010d400801bcc2423a8810b4c35115354a59b64e8c35dbd04000,
0x20caa9a654628480004c69142819d273cf24adc37e0df2fd7312000b46f71408cd1e9566dcf4ac45,
0x85448117099e9bc8043804ab60400061842746b6b1e3403448a3347749cf37da82dcf25c9cc2ceac,
0x69142a55d273dd43c97370df830cbf980e920c31001273bc31859ed7904b04040a18356113b35d8d,
0x2ceac20caa0d68c8184c0d400749cf9a4f2629cc9503500031a3347406b76f4310019b61eb6b1c4c,
0xc40066d8766ab66904ca5573748c37f2602fc833a445000df231a8b5ed1034b76184274572adac7,
0x64e8c3f93b35dcf6f6b70d4006113b35d8d854db7b5e412c40a18350c70908ea21168cd1d01addbd,
0x7ee3c0b1ff05c09980090028c6f5d23cae96ee4104e437b14270dfa8f1ea064fb9158a064001119b,
0x131eea1a22032d78d0077464152ad321dc87ec75439c2024006f5d23c9bb90407b5c0ca184c509c3,
0x5d57d87a2389c1ca0dad6af1260020c4506041a90d5840c6004ecd7636150659b61eb66900983606,
0x200905bd21cf207000b46e37452db9c8805c005f98766858635351099e41e8e701e274ad404000,
0x69a067b8501362ac24c76f2434203610dffa180e1000023006a7435001d20708c01b47406b76f431,
0x4212636151601701c31a6d8a6759e0d6009040421e5292c40404f22a2b96aee5b4c8472d310c400,
0x6121587c58b0c0c035ced1d4a2dd626be020c28b19a45628fba6dd273cedbf1f0509c37a9fa0c400,
0x802bc230450016073989b0e450cec46ad1d6b096969e8bfe1b7452dc04880d4000c4d764d7e4698d,
0xae5d16aed313000232e3121d1529c87e41e19025a1a87058517fd6c1984a9244b0012db9c8812000,
0x14df97212d23dbe8bf4a58c540001e05a8614c002dc4b1300707096701ffae43414800ae2e30cc48,
0x15000231a8b8c48cbc8340db16aec47394a721f907864a196c1445100101475bd802016aeb77394a,
0x7b8404470672c40002150ceb96b09681a1b7b855000542dc4514a156f433146b9168963c9c36ee3c,
0x86c5e195f902400156b9130079040421e521004000058b0d8573971170006adac2590381a593c883,
0x6a4a45d180c4a83c44314ed3f64d7e4698487ec60300d0d454a6e9d674b71145c0cc406a04b819ee,
0x230406361505c400013b4fd8487ec60300d2de8612c1e7e61b178400017680e0782c093f625460f7,
0x6a0406f5d44a08c05d8d4ed3f64d8487ec60300d2dc3314851100008541705c0083606679ee31df7,
0x4812d3b63410848480017e6121212c0087eea0cde4cc6b93a2526adb940ee59048301c4812000,
0x36c170fc30891e401e74034e8625b9d394a8fa637142a09a4205c001221536c17790073a2416e448,
0x240035d935f84b87e12b198d4fc350d40010010405bd69a0d81a2a7b8100017e0413b0400085458,
0x30cc358e0a0093d905825215d1776020381e0b43683c497dc44fd8973a77dff805a905c3512010,
0xc7d8a508fb33e0403017a24170020381e0b0d615160dbb0d8573954559747903183105ce9ff05c10,
0x95fc9543604000a240c03a042483d7473ec042800058b0d85739545593e5d176c81058273a9d1ff,
0x40d1d5d1762dc966b1058273a7fd6277eea0a1e43a276d383d1f204989590300d19861a2e87a1830,
0x65833582c873810002124d59a05c005f17e12e1f84ac6040170cd8d4fd60c79ce626c8b11856ad39,
0x160be5b976a0c310019305d56612236356e160280014fc64d764f1d05d8487e235f0105b9435bc58,
0x4b41709dbe221f6d2abb5f312c430e4d17604000c3f0e5d0284ecd70c58d05d9e6cdd58281700215,
0x5f84b87e12b18336353f5831e739c5b11ab40d5d1689690b01709e64441700118041a5806b76fdce,
0x1e23305c0087a2389e8a611ab8492f0a187b09ceb52f50d0280013f581ceb0830ae825179f90a000,
0xc7c280033a74dff53f1935d93c74285f84b05e15162c30fc3073a744f960c818ac7cfb509f0c05d2,
0x780175154365585742154f9d60a1a57fa006bda7bd433892fe2bc100014fc64d764f1d55996c815c,
0x699b610000611356499650c35001c8709fb0c4006a5a5aec17000fd894f76a5800419c644f641609,
0xc260ba0dcd7917450d49409e7165c491642628fba85bd748f2ba5c37c142120000cd8dbe0fe3e1cf,
0x66d936793b35cfba8440855bd748f2ba5f0509ea70dfa12c00559870d4d71021536ef759dff2f976,
0x81c19030ca7f294a18bf144008230913000602dfa292708e0812c4809dbcc244b0030f1230e12000,
0x3f1bc7db4aa884c08c5100127485bc111f6d29846361535d677fc4c08c22a297fc4aa2c430e5d974,
0x808545fe8a1202311000515431c854001916654550cf63f11963615bdd67808721480014591664f6,
0x40823c25cd525e7165c49164262aa13b65670c480015661c51c3f0e14927484445da0363615bdd67,
0x3167065ffa5286329fc2fc190030f14b0e49d215da0382c40854dbbdd677fe027905438d7f2928a,
0x645993d8fc6f1f6d284ca88230640049d216f1f6d284c08c22a297fc4aa2c430e5d97480e0710215,
0xbdde4101bc802e623101411cf8b2b27c1b3818400004ca882310000aec4b1119b64d3b35db312019,
0x5fd27a282381208c240c6f1df80201859ed9e81615a94120004ed5664c4400187465846361535cdb,
0x203d8276642000048c4b10c397680e0782c0c07d743f04008000a0c2007e9490e862fc1f00191,
0x525c479c5991642629c13eea1748ed731c39c1421f419000f64160948585601435268ad38933a027,
0x644461c20c3c52c392709d7680e0782c0c07d74465846361536ef759e02790544097fa2823c25cd,
0x6b828c81e7c7e1d509ee080005bc35674f8969ae08000645925bc1f001a3ad9864f817424ef0c634,
0xa2a5549c2381208729a96d8e8b0b2f738828d2890301f001885da0391420b7d99655234653e1119d,
0x7a2620800007f1251543c470e080f6416090fd99615742be025bc35cb9214fd563f8f8601896c0e7,
0x1752f0a000d38270fdca95427002629d1e80ce26bd9e16b21709c0079082b79b06d9e1cbdd785c3f,
0x6d9ee6b142410a6acc270013f55b1e61989b09ce8d00c09ce80a2ba0fd395d020a2420000257e45e,
0x665df2bd35cb92149d923f8f8601a9a2823812080818a09ec2618304fad4ae85d7e4250800073e26,
0x7b816200c4c01f795406732863d4051d64eb217673539018003e119675994d435000f641609ce9ff,
0x949c978d429c863730ea0180067581628e1812084d68ac2591664fc77dbc802018592e7b6819e863,
0x75e16501ed1000061eb60192341e0a602df2c1ff74a8a4d4238219266996c2539b61e15da8301648,
0x6f2015da0b7b6837927aa040518dee9fdf70fb2f0140048d0782980b7d89a29359682382176c25e1,
0x654fc64d764d84c756207c200d5ae0193f55986ad84067581386084d68ac2591665953f139b61df,
0x3b1cb0184c33941709f89101102a3e0240074d4fc771e27dd698c0600009c60105f61e88e276b5ab,
0x7400a1e97a9cb3064006adac474100023667318558fa63195856b850d395d97481e0ba680d01dd1,
0x81e0b632155e80dae27e055aab1810064257e5fc075fa0463e09a6379e45624faa68ce745413b1c2,
0x21b1e53f1d0d4001301d074006158807c1f0030c5b420002079157a7a156bcd8c07c004e5715d974,
0xc7862c768753c3269eb9024007089f7ee63179c74b840001e879c9c89a630aa4270c268f9b94c49a,
0x5d20782d7a037185598c854dbae1e401c1f50e7e6a810b1ac307435915893ea9a745ce3b10010141,
0x402f9566863401d001aa042c407c00854dbae0070d41d0013b4fd935f8fe3e119675815f00908176,
0xb12b96a5a740035001e8899cf0758c0cd3ec831fc754f07e17875c9749f979e656fa01ae9a51941e,
0x6aa1712c006303307e1774840b10356a6f9b3dbc421beae865175f9120006ad00475a925ac610000,
0x12de807626671cf3ea9a74d4fc771ec7f2063215b0c06745a93c40600142549ee899cf12215b0dd2,
0xb50060031f7a31d9154f5db0cc605100215b1dd0735080740050d395d97480e0782e455e80c03718,
0x6141d63033c82f5b21ab735cfae508899a77414a955ca3b851509ee1ea03821760ddfc0824337016,
0x81e0b3140d90cc7475046ac6306452002f5b21b16adcf1eab985243901a76c016805626985200006,
0x7ea149409a6a83e7e4ecb185d15800899cf74ac385daa15400630330f6540bc377f052615395da03,
0xc393908195c813e14710c3c510014214a15155ee7c20348176c31390815154985671e7b1e4f73ca1,
0x130561462673c590cc3d1481fb2254614377313997d7680de37b6800180085455164007a2455db0c,
0x3318c64516da9d69a006a052001cf6f600adda76a500144005f8fe3e119675816297cc48067db4a,
0x14c081911700080e457b9e85085a0018c0cef56ada7ae456000fe3e1196757c531765d20381d7a,
0x29d2c1b0008a5007386b0030c5ea075d863001ab69e92ae4a8184008020169dbf400ec738e04f85f,
0x5f154a90fc63215ae25b0306f69c6c801a66f206130501b0004006b6a6c31bc006ada718600ae5a5,
0x69e00a4ab90cc75856b88886101e411c1a63c90a21c6100206835ee1c000c385cc3d9d659396457f,
0x740080e0782c0c034618a5006a5a57fab7af05f01d80a398a16a2e888451ccf021cae8f861001ab,
0x229401d56a5a5172b76586b55052000615db0e1b30f684426cf1014a0ac49876759115a145501d,
0x856b8748074281c18400c3b0fc43126457c3f0526ada7802b96f033855f6d2ab87491e2381c42852,
0x1d0a3c93e63445855cc21dc54763e8ed87028ae70ef592d420d0390eb0b90dec028006ada7ae433,
0x7c142799ea7e81d0013b35f19074511497680e0782c0d18629401d56a5a57fa01adebc6bdc06fc6b,
0x804b74fab76bdbf3805f4459c0e81d0e4fb5d99d080390030bc28340c2f50e800074fb6285a0e400,
0x4c5325d16e6169a6e6632744c8f4462852018400c3b0fc43126459208052002294011d1bda9695fe,
0x731802524ba1c320a4006758a6064592de7730616459ca69743f10247c4625309a1dbc2cd4518400,
0x396ada7802b9694347fd1773ec7b0c525da0381e0b035e401e41010860a4f14f9bf184ed450fb,
0x1000604b2a1c6c00202bec301ac00730ae8f80492e446218a70d145099c6247d33d5e9c3096e461,
0x2eac7b0da92506b1b0ed451cc2b99c0117608196649390100080e0782c078f861011e492d8862554,
0x4746f6a5af808b7c813eb0c34c7dcfbd5423c830732fc7c1ec7f0fb0f98a95004001622dd01411cf,
0x5f019064007e9fb9085b724a30b2021b1266249d93c29000066361536eb874829c654fc74046c500,
0x7e5fc174c14442c000ed451c97e5806718994de79ba631f9d050267d297633e5a565aa33ac647898,
0x65419002037b42c9165362189726633e9e5441c7130cf339590b00079c6799e8733c94566c626025,
0x5da0782eb96940729cf19048601000c654f58b1d2dc6ac7901411c62e82970c19675810b17655420,
0x5d15fc24fc6f029001a7802b9905a529c863c419000044fc095598c1be1536eb86c5ab0645269e00,
0x6ac295d955081950a40080e0782ded0300706719588b74062a4129d7c05a1c29556558621b07f8cb,
0x5885b0006f6c5ab0b17681e0b168078a8192df195884c00020645954e42c001566306f854dbae1b1,
0x396945f802012a19c6fef54c9745b8ca58e7a0b82e001b16ac5b69eb90d0a87ff0b6fc6100319,
0x940b71f5040a40080e0782c5a915ed032378a9e72dd408cde4185006a6c30b85b6be020d030bd42e,
0x808340c2f50b800674296358a854dbae04cc813e0b9761482053d9cc74fac7d42545e793c692845b,
0x3b5aa6c2021c5f9b183407ab9abcc60520813000113204f98d8571f509f08de2a2de3316c61401af,
0x8f9c109a630a4006306f856b8064071680053f1d0b98c1be15ae1b16ac5b2dd018a9f00754281959,
0x168444f98d65a1536eb850ded11807c25df6f2008067a69e2940039381bf6a48043ec6509b9179fb,
0xae40600063c600a64d7e0102902406010000a5143ed9c130525da0381e0b8369b034105d0fc4c992,
0x3687096c6ae82105a430240001a150cc565bb3a805a5401ab69eb901800b55ff80434695006ada7,
0xce84b121ff822ba7c03d0ddfc175209d864920d1378495a809002267c1ee821040ddfc2d1b283a0f,
0xb5160175cf922c8cfd8502400c6044c654f16f20628d7c76556071f5080973ec4b21a96156ebe539,
0x35c5cc6718c357ac468fce9df805bd4a009000f83f809c330d6397a81d74c469c5df3a7fe016f6ba,
0xb503d176769208203a890a400c330d5ea075d3115df3a7fcfaaead41764803883a240a000095f99a,
0x2b181131953d8dc80d7c75935fb1f3e0fe62829bd5b16aeb902409001855b939ce84b7fe085d2ba,
0x29cf122c87c0380c1204128802cb4a245b104b98f80a00226a71f0a780d1063e028008558c0cd4a,
0x9a80e20a8903800c6044c654f6372035f1d5fb1f3e0fe5098a12e038203d9da540bc377f0d19e1b9,
0x69a0633c4d410cc90c3730a710a4000397e668d7a3d286f40e000f83fa9c6f4d75818a73dd29d81f,
0x2842d038007c9ea9b03900233c18300e0000e16c34d6a124af92aab0b42d001b12e6f5aac300e000,
0xa6397a812070f5773e8ce0398d4ed3f581715f9d44502945d016a4b7ba8387a1f10e69e7926c,
0x5de071200055960639d45c438000f83f98a6f5600b400685934ecd7c67185e8e5a3ec86f5873f829,
0x7498a450fb3b5cc12318c654f35f1dc7d4233e04032897933101c0d3a244d39b998e3e0982d0017a,
0x1e47bc3c5a8af0f0001a9626f48c4044b0024698c0cd3a893a1e4124005280e36e74ae02d0e320,
0x328979007034e88f9b901c008120797015050ce6c81f8fd040ecc95658e0f0e8d39b99923e1b83c,
0x125893e8ec27c2d0002d6306f36e74ae1b16ad89ae4fa4518a4ed3f1242a12cfe6f5c658a420983c,
0x3ec48c604cc64d70f0003e29c5eb18ac31953cd7c742d62a746300a5280a0013f1131e631d136e74,
0x18c5280e03800ae2461a8491416c6c4691bd4a12c00581621bdb112400c62b053c2dc742d00114,
0x9d02d6284c01c0a0f0040017e668d7c6718638484cc4c0013b4fd7e01c0a0b57a122043e8ce12c2d,
0x7d72acaf2c06b23063240158387e235f4043d9058257cc48060243fb55ff8053950c346f1740a40e,
0x1a46f528070031850559c646933d62410b7018003e92040c4833db1c614216c6a014000040200df3,
0xb3dbd35d62d14556a8b520de896006001a0015323397c01b12c3711139736d0cf589042dc05001b1,
0xc3448448fa5f17433b12a731173c4eb1ec35a9856a4681ae625a4a17e8262690b3b0858f8ac9d8aa
]

private def ch_0_2 : List Nat := [
0x9aac7b0da9182430463e03dff020093e5154c9e411d9277a20024005f1745bb3d3284e6fa7902400,
0x1cfb1ec36a46b454b239ddea580a0014ac831f509ee7c120410a17e8b46ca3d09a0e96014749cf,
0xc7ca17e8b69609ab70f1790aa9d806000942d68703c004c9920280a001b26a904b0df029942acc0e,
0xc654f16cd7c7722604550246fc85ab03a0e73ec7b0ce66a46b2c80a5f16e1380f48104338755056a,
0x9200900215ae2460542a01c065f98735ec7c64e5c6050121423e86a3396c01800014f83f98a01b18,
0xadda90380035e8f1d1bdb3eb76a40a0017e61cd7a3ec8c65cf3971842848701ff44abab51741773f,
0x90011001cf7301f039bd589b11a6294011d95dc26a5af80b1fb1ac4c749653e6a4471812811002cf,
0x2c2d001cf1ce2683a406c87a41142acc2900011a720e5d01f44848c614f16f1d6c71f401426bc7a,
0x2e02d6a5006aeb9b71e4a264702de9a1e62250217a10490e17059ff2f00b002c6b102507824a1e86,
0x6acd0ae56a058142e2bd1b02505800c7f1d53f18121123e97c5d0ce02d6a6c4b94002d6a40b000b6,
0x7300b50a571a49a05ac6b10656ac2485d1140e437b8d204e109e16a6e4ac018006a460400f190e40,
0x7dbd8380b00006630336343d62d4ac815e024f83f98a9da543342f0ddf87f00a604110a41f03a0e,
0x2c80f700889766a4948303c001aa466318b4f0110000b6aa0e9718c5800e6f40b002c3add8c0cd60,
0x6f5fe802016c1c09a8430212514df917413001a96aa0e9718c0f58b55960578486f5fe805123eae2,
0xc4b11139735a8d65a49a2850b3b085744ac8ca6c0c1e8bcc160014a55960c34484497c5d312a7311,
0x5d0f94c8da649f23fede2d80b002428fc3b32416564ce1e4fa1ad89bceb305800c3448448fa5f0ce,
0x8fc0f000113e0fe02d8103ec604d8c1be15ae24601e5c6ac150a9b06ca0241034ae414059c6a7226,
0x548b6c4da3b96a214ac04400ae24601c499702a16da6801a8c601441048448fa5d0cea716c718c9,
0x62d565817157848448fa5d0cea71bd0e2008060c700cd0466a10c084968920c0f001aa6a2bc47504,
0x18005e60481c064ed3f5f80b03da00458cae24601c0501400559711218b3e84b33811000fe03d8c,
0x6c1b280959a56adb18343181e7e6b91748b49691740070004e50157814ce75dd0482263adea7e9c1,
0x410622d285a1c0d03c006a9b06c9fe809040d2b922e9175dbc3feec616f67a03902c00899b67b9aa,
0x3e989acc3e7e67b72405000621f285acc0d6246ca1e020cab922e9175dd09b5251c4d29ec0d00120,
0x35f1d5f9923e0fec49396071162d96856b84fc441271e1bdab01a048200c01c0b865e87b95903c0d,
0x659886ba750180060d9f87e235f4059cc63083186819dc64f835d7e014000170cc3820c61a0c654f,
0xb19c5295648f2038608c7d427b9f785dd201c00675969d407000f7670206819d64a124e57e8798b,
0x4e58b6221501cf83f9816768a0b0238214a55b2009f1fb1d420c2027b9b07de1774806001ae01c20,
0x1cfd894f76be026702068192849395fa1e62e1516030018005f5ad87807000065f61e88e2760984,
0x88e8a08c0d0030cc631916cd76be025fa1e88d824e58b854580c00b00273c3318c654f35f1d0185b,
0x35d7e87a2389e8a6b9826ac238213940d8b188585658711219625ee9d40b0020481d77c631935d7e,
0x93d9a8181ba80f9941d71ed400440041d23829d2112756240f000fd894f78498003579c300bc6319,
0x566061fdf99edc903c00659870802cb1d99b46a03e48d741cd3acff390130013f112197a02c625ee,
0xc300fc61ae16c0f000e108d23a298004400c330e4e71162e1503d8138608a28134fc44864117b906,
0xb619a021c0749ff9dcb02bd720200042a6a6f6008040804a8602000856c7749cf428110001181179,
0x8d00f0000f4ecd761f19adb18c31a4639755e60481e0e08c225de8448d8a0443d62e549d8377f1e4,
0x6f411039860480062d395e60408c3da29814ecd762b19953185d69c73dbdadc0e6a5863bec872c33,
0x724160018a658270802c666d103aa03e48d6f1d03fceb390130020408e8a6053b35f19c6175a71cf,
0x6b1aa6c202411ea7e81f369f2bbade1d808000e88326c7041f0003e1fd066264f9401b06c007e67b,
0xc330e4e718c471953c5b35f1d6068a08e0804d3f1131e0a02c61af37a1ee564623d01b7f0bfab416,
0x404f22ddcc6ed72950b62a930104ac294ee02c0002d7d01e1e88e27609abc48083e0fe03e1504979,
0xb46d76180bb1dcf404f22ddcc6ed729526f2d8aa4c0412b00b000150708b2441300186746c78d1cf,
0x3d4c2058002d8b84da982dc16001d204dcfb44f2732540f8aa7f124308cd98282208130028c74813,
0x1d7562a8402d87adac7690138185033ed1b5c163a20c4dcaa952767280b000cd059665a8b71fdfc,
0x35d84b0d8b0f67604c0088e27609846af124ecd71718d857195e60481f1808f0d63977c44f74cd06,
0x53cd7c758487ec30b82a3ee3f6283b9d81b0018d62c445c70c638160002c739895e60481d77c6319,
0x19a88078367f01e000e83e57c04d4a71416162d15b985215395e60481c0d918155de41c615605319,
0x55b1953f2035f1d6121fc7ec6b0c2e0a9423ed204118a2dccc16e3f6be020ec3095233aadee1b650,
0x5f98487d9153f204e71d6171f0b95148104758d92de053fc5b7bcb66bede0780081207036465df18,
0x4fe54b10377e01081a7d33e5d7921c7b9e884278999c106c0052816855c51601e5e70c17020c6156,
0x32111565d133e7797a5d2080d0001b0782c739895e60481c0d33577c631935d8487ec36358b0f433,
0x624135e60481c0d5df18c64d76121fb1ac36358b0f4334fe54b103772df87f1ab10010092433d1c3,
0x6121fc7ec3509cf404f22ddcc16daf80830bf01d7b1fc3ec3e62a5401400c317781d7904c000b1ce,
0x5d83bdc0600005018086800b5f4fd894f76a58006c0d528168545804f1855b1953f2061dd235f1d,
0x4298773c061451a35d8387c52166c3ae179811a99181513d000a95969df08f520284080017d68e23,
0x564f97c0cd4816a284b68f51b69c0d0030cc358e04e73c3f10c498288d7d5f11202c005593e74811,
0x11abc98706c00c3852c3c5cc4196c495464416002735e60491a8f0542a5f91aa722667c4f1a574,
0x3bc318d2b10cdcfbe00d002150200d5f5a388e2705d836ad093beb10c4080001b60e1f88eb80340d,
0x225c024222b150e0744ea9a9862a549da770ddfc2f4e215d6b06c005f40768e2389c1760dab4a509,
0x69ef50780060d8208cfd468f789543694e07fa0080587601af69dbfbd68a4bc338917ebf8d72c034,
0x73c356ad006a5a5adc080020ea3e9c6a8105d2b94c9a76490046d436948baf010000fd469a580187,
0x56045e70e0b30f6588d4e51e5f00d001564f8169cd798100862c3d0341b87c330799f159873f810,
0x60d8c88e15ae06f035ab4ec191481581179034003f6256a5a573ab70400067d8c856b81bdab0648e,
0x731662d868cf0541c810b15bc8308a2b0b89863e09819000150708c040000357d619a3ad80d00010,
0x60d82610236ad87424d76fe340662ca32a35d01d7c1135098aacca62acf20640073dc04acf22ddbb,
0x24206444cf26c1b06c00bfb48070002dd66a60680acb89f01b0017d01da301a2389eb605d677fe02,
0x9501e3341f5f16e61574534d85c90c2b1b90500054d163641f000e8832767281e001826102335da8,
0x35dc04443a0749b730fb5098a7b1fc9503e06c0088c45ae2c635c150514e8fc3b3215933c7a3ed8a,
0x4e0cd7b9d884005000fdbc8f7895a9694e0715fe8020161dbfaddaf69d034741c0a8b7908146101b,
0x5f932481043ed7c285fa2dccc62a3d269a73be296a5a5716016fec38fcec0503bbd6540d0a807b0b,
0x63240100502c0d5593e058089cd79811a0636159181906d8367e1f88eb80a8691181513d59140d7,
0x59ac52d868cf0541c9bc830b822a3e2b0269840800206a8ccf020000040200df37d72acaf2c06b23,
0x22d1c67185d68c74810405bd73c0e020006cda30181759dff808e36fe34021cf404f22dc10731bb,
0x695fe80201819af69dbf7c1035741c888b7020005f40766e2389d826ad4c9cd798124608e8a60106,
0x7cdf5cab2bcb01ac8c18c9004015931093b35da16818d854083f6f23de2561c1367b183ef196cdd5,
0x15957ae04e038003f8f81459e81a0e899b6820f7351797c18367e23531575f0cd47c0d0000100803,
0x856b90cc0d0000d61c0e045d58958315a1f0340081a0e7de0a351797ba0867b0e530f7c3d9160a1f,
0x88e8f029870458b0cc09024003f80a0280002db3035a2659545e60e754518a625429ab69d8387dd2,
0x1008037cdf5cab2bcb01ac8c18c9004015931093b35c080354ac6718c318e04e735e4f760e1f,
0x7cdf5cab2bcb01ac8c18c90040159335c080257d01d9b88e273f8f860d826af1903f18c30125e40a,
0x5f40766e2389cf860dab679060280b6cda34f8173bc318d206839b6820d403022a500c0000100803,
0x68d3e05cef0c634031cf01af80cc0100001008037cdf5cab2bcb01ac8c18c900401593108d702009,
0x40200df37d72acaf2c068180100564c424ec080257d01d9b88e273f8f860dab679060280b
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1047 81 0x3800000000002ed00000000016dfa00000000006dfc800000800900128004104020020020800801c0889d888ccc0188008988c00c00c88c008118999088888384019003e483e0020000000000004000020004100100000a80040a0032c8a00a400888c00002a00200c0008b8c81280500492100100100104100004000000000000a200002022aaa22220002880000800220222228000888a88088801c401c004f801f00000000000000000000000000000000000000000000000000000000000000000000000000000020c024024302482002409cd95d6dd800104aab00020000814511055d58000000000000001821400000000000000000000008000000c10a02800100000880400000402aaaaa8808165948365bbbbbbbab85040044043333303330965975d65bbbbbbbb9888808c960825835165825975f67e6efe1111111104b2092c904b2cb2cb2cb00b001777777776777000000000000000000000000000000000040000008000000000000020000000400000000000160840000000000000000000021800160000000410050005000193bb323391abaa2aab83b0028000009390320382a802800001a9a8802b899000000003b803000382828003b0f8300332028003a2820003ba3a02819800001998800015ffafff5fe7b1f3fa5e307
      ((Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x5039fc99400551553ca1b87883990006018574e6300162109ab2660a4f9b8601d30a02a75e62,
0x38c438066243d154f8d72660a5a59365437055fe98e268d567995d709c2870dd328c47728d359666,
0x98a6200159551b69a000509b95513e380dd3c8be99c0043d15498b4498005c173881a00b5b66e866,
0x49a68382320b5b66e9c659669680cd98843998001249c5aa0175c43178d59a400655c60a5c600201,
0x9a2673826a2f8bf33cdd4e07b7fe2d105801e9b826c9170a6b000f28f138601ff9a8009991045968,
0x811384f9ff6e1809b00068162202626ac0b2a9af9ac6638c637842c0d96d659c4054a373e6b00110,
0x9c8009c1075166f9c4004fe6f42d1f2d67000147524d69bc000841f87a6e001384f9ff8ad809b400,
0x9a16a64d95382320dd652720102e71785f40b0362a8c27126a0489a70a6c5796039e6d1723579e63,
0x9c90f5093e35d265c2739510744d192de720015599e1e86c839cc0044116499260026b5cd1045955,
0x9d40093a50946539510744d192de720003c5226693a50946539ca66001590b6208c9709d0006d9ba,
0x175948442304c149d8340f596708109d80098dd36fa3559dc39d565729cc2a276000d33344710e01,
0x8389f658379e0000d03d65a0102c43334e327c5e728138441f081428a5fb602770010f455424f888,
0x17a789e5387fd806e0c71753027d960dc157f0c7001bd601ff76071380f22fe79001424fa1104dca,
0x38c376596d1789f761301c4bf380c7000c76acd75893e43cc7000aa9d962202779880b10ccd38d6d,
0x38c9f179ca988002688044a77000dd3c8be9d80031d445c86835dbe828aa23d8098c0b10e047fccd,
0x4e14443c7b988340f46e65a017280b5a05e7fdc68b44108c1070a620026202dfc0dd960d5e118ccd,
0x9e0006acd75c9624f90f988005c173881a031e725566886a1b3814207e77989ab5c96243cc700276,
0x381c68902359413051c32a1cf041c20d060271d36826226d809e162201b899cc7001124993e5c9be,
0x1a8e09da66001104595599d6a8784020dd4210777ee66000339d1b66ea667482731d1045a685a05e,
0xd9d91c57f3a679000e09da78001424f8d72aa665c066882739ca21124131f9d4374295a96072a0e,
0x600138a62107e7a001bd6026374e7855272125d45a82a8040b7fe7934d6d1c5d99e400309302bd96,
0x4c0af6583678463355541a9fc04c1f88629000e02e9549c849750295a9cc2282a4c2011a80b7fdfc,
0x5166f9e4008a560376344e1809e9ff2700b80629002794e27a270c28040b7fc77601d48a5b85a861,
0x554369ca21786799ed0742d43158e6795569f00052a4f4aa51952539ec0041d0b50c56148e69e800,
0x4910dd43556a229302bc6a65a6c0d960766351c57f39c8a00077601d46e16a5a5604c22b2bd96,
0x399e57fd56601b88ad6022800270c28067c74dff4e08a9c9559a21b35463784365b5962be6e73c8a,
0x171383b08a0017019a208a49a200401fa13228d33816d551e19ca219e4499ed0742dd47654315871,
0x55a7d0011045a68382329a64e9c629000aa2291045a685a8e08ca69939d4270c29c40e1de01779ff,
0xa56a0a9cc2280002c63355549ca7b1250742dd4158295a9e59f5ca7f06a9f80004e2150c1f39a1b,
0x8944b54932378988a4006e8319ae66229ab35df45893884e295c066882799fa01270e055272125d4,
0x6027c8d07e9ac006acd77d1625a4929e6137a67b0690742dfd4fc56505e5358d953cac50db761a21,
0x7f4d65067c0013824a6b6bdb81ae634c26b001625816984d302bd960d9d99adff1023433d7f9ac00,
0x98d696e27c000d510e292a8c29f1e10d9962bd30186635a5b88a4009e67b41d3f9ae761fa2108143,
0x50a666de2900229198ab6ddca07e1b9f1ab7d1629e6139ed0742d43158e6795568a4002a8c24c061,
0x13f50d4135a66002290c43b6ddca081422acaf658d50d843785fd9e67b41d3f50d4135a2900229,
0x5ae3793d0e62e806acfa5f97e000aa309af9f969a00009ed079fc0051e6f390938356b5e57e4da7e,
0x125d40a56a8a6200c43b6ddca081422acaf658d50d843785fd1ae669fd475266f3909344e0d58651,
0xc42f6ddfd99a7e001074a94a4a80052679880310ec2f728ab3546ba01ab5f5699fa29001109c970,
0x1ab589697a52f6188b896519404993de55495837a800024e942500026607dfd728632acd59fc00,
0xd9969f0af9ac008a52a4fe7e8821b9fdb7198d518dfd504d63654f3b538a00aa30a6b038777fe6b,
0x84d0d1dc1b7d1fc0ee6e86d708ca71310000a56a45970870859ad424f8c46de640c4c40026b785f4,
0x141e79e52a4fe66505b7358d953cac4bd32318983d17e0009c5f95531193750af0280e10849939ff,
0x1acd59f0005a1c6596645fdd90d996055cf70ca89ac003a4cf2fa640011045a225a054719fd594cd,
0x2487b0a5af6e263601d37fc2a02d7e9ae7f2aca89f22d784130d9c7228004c1ca2fc138b67f000ab,
0x8c27c2bd96784365f800038491dda07fc0502a263100022959380c468162200426ae78750aa4e13e,
0x9ca2104cc475055a02305656a3817e22800120c431000185696fa8000278268c4750295a455729af,
0x7867c6bd625a5a084e294a943504e41590b4bd4a310002292643d155c1424f9b735c31198aa98e73,
0xaa5f9d40a4c45a9a0201629ae786e0928a40045970310c40000e1dc0a7fd7e00029728a871c36,
0x4428151d499bce424d4d28932a08004a90b47cb5a04005c272556199e52a42d43504b53912216e80,
0x84dfaa0a830a4c47289e658af2280064dd42bc78436830016a64d95750af5940e1e24e73dfc27a80,
0xaf9f1967d89e3100031db10f148229b66e5bc564205081f3820043e296acca35df458938249a0,
0x31000564c47290d0ec49881d90d82b64996711810541284dc208821579ab2a9809fdfb1e4409d8c4,
0x998c70009c311b66ea011980b18cd555272125d90d82c659c42bc12729c204d5e885ab0801f601fb,
0x27a79765d8741f64a80f601816ade94c17a3346331db719a215561c86c1a075fd8a4000801f6f1fd,
0x83e794a943504d639093534a24ca29001b906e1c8c155a0800659f627a7f001ca04c3b0559688036,
0x1ac639fc16055c371c36279d9761d06bc0e03d806055e804d77adc2028907f011a08207f4178701b,
0xa89974d806e22b58286000439d60174c2aa14001ac637fa84001b16d1f50f17f311a08a4ab2a0e3,
0xd96da164e9425a9ca5196d559a25c86a5da1d0744e5e4211448cb8a200050d3f358dc3c4bca1c00,
0xa84774e8a0006e1ade10d96d74a8593a50945132dcf14705fa24000f4150ddca2aca838dc7a11e1,
0x9fe892ad0da28cd3ed7a2fdab8a40038e8a436721b86b556687843686a874a945a26890004380434,
0x95d0b4391c2e5080010744e5e4211448cb82e00038cfb2fe880010f8a4335ce74881b66e9a0a2196,
0x11dd30a82864dd2055480c5c788036785d8a117f0ddb44500093a509690d9ca5196e539725d2e255,
0x7d57f1ae7f055c70d9d97400e029237f0298a68250914000339d25e001b1521b47a98148c006ea01,
0x6c43c521b45fd230a629729426e4156593e0d8d7761809d0006552348c002ac6e2a114979b1521b4,
0x8068a64d950d0470543774c28749d75200e7fd3835caa2666c591154c1605ea3573d7f0d9d845000,
0xa9cc9d000451736c5230f1480a6296d1f5509b95fcc44f91535e6345000681149d033979b66ea20,
0x9b02802e017200010d1434ce05b5596ea019d19348c3d5cda0059c80a1d70380f7fdd81c51400029,
0x72813844205081f6e1fb600b20019348c335ce5e6d9ba880cd38cfb0dc665e8b2749ab09caaa21cc,
0x34ce05b5596e9d91984938d7a000335ce5e6d9ba880cd38cfb1997a2c9ab2aa88382748040b9b06a,
0x54a873cc4001165c108451c80a4b26c43c521f56d17f5ea29509b76e4664f8e335cc498d152c800,
0x4a93fa1d149ee3042c1a159fd504d63f14f5e80055454871fd504d653d2f3f056450000d82c659c4,
0x1592f720000c46688279311d97600f600d77a57a6e420509fd4a94150cd63914d3e92f22d7a0013e,
0x601fc35de9721550727f0460f9e52a9ed435050b358e422d4d3ea290021c866794a943504d63914d,
0x24c3b44e0d70e515ad612a24f43a3773d8b0d9d8600d73e94d62c006f01f70ca873c36765d80380a,
0x8dc0074de960229002855657a6dc205098b835fd0a84774d7a0022999a0d0012a9bd499e54739220,
0x94e5c974b8951551521c8ddb94fe709bd1418e37001438de00865419e4e442c568dc0099a707f463,
0x151fd451428352a62e790c620450006ddb90c4c4881d89e58035d3e4a9144fd140024e9425a9465b,
0x1fd31c5070ca80e1cf7ac9e62c004aa6f5267951e228c8e41f0316e89344d7a00237a14435e910,
0x76279600d74f97a4fe0d10dfd504d653d2f3f0564500093a81834005097a62c2f10e4e8ca819e58b,
0x7adfe1717a001b148c3c520295a9f56d1a03357f606290a9145c110556681518b6ddb98783131232,
0x1109c9733367518e8a64e010f46074d8b00170442245566804cd58c9c3a1d440e21e35e7f2a81b,
0x556683568786a115c0138c9c3510a80e8d773de12aa780d56c25e0462c005e98b55668868d5a1d7a,
0x9d5938043d181d39d40093a5096a5196e5c974b88dc00442725cccd9d443a29938043d181d388800,
0x521e1311a02716a8045c79de0218c4001705cda09d637a083c311e1a100074a1a17a87a080010e8a,
0x311d209c8608c5e89013051c32a1cf041c20d09c182758dd8b499f48a47e266678f22b2f8c40003c,
0x5e97a002699d58b0017aa0a874561112c7e1e813051c270c34180388a5e96bc9999d608ad7a00284,
0x3e75590866add7266868293e310008a5e92662b4fa0a8d5609d4006e22b5822b001d209c8608c5e,
0x2a8bf9a8ec25e6c9b560228003118b93a508de514fd7a0f1489be7042c6618cb5804f11814f74d27,
0x5a1c6594d345033979b66ea2255668310cd3549c5cd6a9a5939385e806320f4377480b9c5487d126,
0x960a07f10e1bca7384a000049111d7310007d1e12b82c7b1c20d812710b20013c691a74e88a330b2,
0x4e13e3dce71985e591109a23251126578c493a508de0d9c2514fd49964b294cd60f1a46a2557b00c,
0x7c09a5ca045e800641b25c98b001e86cd835e8005cc666c514001105ce72750492c800389a93517d,
0x964d6372582910e828006c4338c8375e8e26a57d5c8e77a1645e8004e9a36a97a5118b6018860cdf,
0x9453f94e554517a0c4a04e9a3889499660a358dc961c3438a7624f46ed7c2800042d1f2d62200149,
0x348c4000e53fcbb5f0005a8497597a0024e9c4c4000cd2716a64e012ca683545e780c493a5009637,
0x8353f524d6370f12f0c4000435e97a0013a69daa03601171d1310445e9a05f0801096277d905fd80,
0x318c8c4510d44e94669daa7440d1720131000498c4389a9351624f9a02716a8045c7805e5ea37,
0x18ca7095e5b8004e9a369daa7440651947709266ccd6364ce621802b1b05815e369f14e16e81d6e,
0x93a5008c5e8de518913f88a53966559610e1c16e389a9351724e1266cdf351cd6364ac6900c7fd80,
0x5fcc4000e55f0bb178eb7a1817cc0058960395d6000e26a572589265e8002716a64e010f45c7817a,
0x69daa03601170637456e001109a0c46c56e6817a4e9a76a80d8045c74546499b3601f320042349df,
0x280c45c16e4e8e26a4d44f97a6c4318814443dd66809c5aa0117063778a0001735c9a043d625e800,
0x358dc1594e795035757a00006011c2010006a4f75f4f70006310dda5b8009d09c310005a1c6594d3,
0x77e79024048857a641806217f6c0d20809a82e034f8c40017d5a5247596084cda4f92a9ed3f50d0b,
0x28dc318c006018345480108d277d7f3dc005cd14125b175031880c48056e356683dd3a68da76a9da,
0x680636a4d45893e43c630013a68da76a844034e380463744253dd905891543d6964d3e054da72967,
0x1725e1b17683112448881a0511624916960d9389815994113dc006a4d45c9b151031880c4000c4,
0x5f114000df82c953dc0018cc45113a519a76a9d1034f764114600630021f880315e80037e0b26914,
0x355469e4d29a0958857c5810f4f9f341d1193e51010004fd4352cf07cc006c0f70813e80d7c000e3,
0x110006d9ba28116421705e8636c8e23953a68da76a9881100d6020145173125b177d6e768095fc04,
0x18c0043c446e54020a0011000519d1789835b1245a1c6594eb5a9f0178536dc630012643c666ddf3,
0x524c047ca0001605ecef3c8769423794653951551116f870632691220dbc86df36dc31110006c863,
0x36659cf9b9bc0ed3f86d708ca220ae0a711f0000d53bcbb3bc001da4e8dd4b4fdf36dcf03d866,
0x94dc695255595557c1e2519f16057f8a5df18054028a07e6095004400270280666de03998957f4a0,
0x7c5815fe2977c6080c487a829721c30e0a0000da11190621806c0df0f0ef1d8ab93a508dd0d94568,
0x1d6581a084ce55a9932485b8ad326205b001164210800190621806c03c2ad0d5a1c6595f078946,
0x178536dca0000e55817b18c63001b96f1f950c8250141074d6390a05349316d1243c92394635ec5b,
0x751e016a2b0398860dfc7b0217c03b78a1b9c17018c0051863745e2249128ad8860dec2adf018c00,
0x6dd0b5fe1c50cb577cd6370f44880e290a770dfc0a59306c5b0006343dd6581a084ce55a99306c92,
0x1da4e942379465395255555085a1c65945b4fd3e2806364188601b00f0ab7c1e251a709bdf15c066,
0x80c92451ea5a857001b78780d18c9280c22151968a436605f118c004516a64dea169817c1f218c00,
0x43c57181a045277108d277d7f15c001256a750600024e9425194e5518e87081f915df07c5818a460,
0x681149ddd61099077d805fcd24c8004f9407e4a4001d1769e21705003c36659f97f68708a1e18c00,
0x5c141fd1700051146744507e6876dc315ea325c06300190621806c03c18c57518570024218246,
0x215d41680e171d1781c86e5bc7e543060215068070cd6888385161915c0006e7e9c1fc5c02186dc8,
0x15d109c8604c9a04524924a4a92d1293442519da15c00556474ca4e8dc5718d0f759a084c9c5a993,
0x1ed908b58804db07c000125a0450424c800511465e9b776a871260f681141ec92448630016871965,
0x82a13159e59f62d5a5605f5306204d8d20a001906c1888b4007587b6422d620136c20a001a0451d6,
0x6417f600d24c80018d0f4c9da7516e1ac2972839882799ed0b7c20a6c8e5621606c01331e2118c00,
0x5c0474c849a0dda5b8295186b72839882794a8635561c86c85075fd11000681149dc9244932759df,
0x514d6370f12f0570027b42c56794e6558570013e20dbc11c004e9a369daa1113816cd52905745908,
0x40cfe3e0bc18c00358dc3c4bc16c008d8315ea3411e2b5563915d2a52545358dc3c4bc15c0050c57,
0xd9a46000c7fdc4001ca4c04d33d7f61dd97102b4c8000881a65a291b9ca4c04d61ccf3c40016d4d,
0x4f9324c80041d1193e517100015d2a50db70c57a3c5fd711ca4c81d0721b4c8002bc6b1b996789f4,
0x425821318c2250db9171c87785c00049181d4458295a5705b9247596084c63525c450db76e4c4,
0x159868960a0010b794567c00093a508dd089456a64d95750b20397e554ca5905c4494b4d1252d45c,
0x3113f15cf18a5fd504d92b20a42df01598633a25548de26205599920d9d07997f10c0052a4f4be51,
0x865ed204197b8570009c5f45c124604c9a36a1d4458430f0295a570491d65821318d49711436ddb9,
0x4554483c575ecfe2f10024c7c4a0570010315cbc494e61f0570011045a489285c0006340d245bcc5,
0x939c410c0016d4d3e057801418ddc490a461717840cbc2dce644c7c15c005a595751645f8ca18c00,
0x64587b1320001f0d8ab73cf10014950d07939c415c0035443681d6449154f9b95120f15d4950d07,
0x789240e56870c5c00237909c4530f851de25b0ca4c91617060919a07585c0008e5b4f16907674dfa,
0x15c5c52cf85060020820691a8441709c97823a1988076079d37fc19039ec750580a41a32a135b1d6,
0x3a580101ff49000506007f67e5b9e25b16d39d24000d63e14d3e0000801a691d31d8820013e6e5bc,
0x5a993750b20880e5f955800ca7216c7892400049181d4459701988e8823620924711477896c5b4ca,
0x836599610e29c6f384b2001441711275960682132717d491b70c4668c85c000573e12493a3742141,
0x1d9a486cf14900093a508dd08945415a99394dd42c8220397e556558013e4fdc806df47f03c239a8,
0x4c8009725d2e0b800141801fd4fcdc491806a9ff02d24000ca7d17f0bd47765df5b53b02df07fd56,
0x23a3620924711477d1da6293b9693096cab6a0b84c94d3f952585a6645891240037152585a66ed89,
0x10c5c455d6581a084c9c5f4496ddb91993e44116180b2834f852404000573e0b212460751165c066,
0x2b12211000389a9351624f90f10c006655b63d9b67d5a65c8a01159979b138044389a9350924e063,
0x43d9e5d5734a50a8885700107524e45d2024f0d43e049000d6365493011f5cd9e5459c10d3c690ab,
0x4fcd61114915d3c6905c5cc6c6790d5459a5a153718d3594440010642a22170006a4d410d9c4f951,
0x419548c95355e121100050d3f35860001b66f02d8820f5404941a3255c57001735c19e124006e449,
0x66a12544310edba679635a99384dd406c0e029fc22800350f8208000cc4415c6041d493594588049,
0x7187c508935961d43dcf1f810050362c8d79d8b20014d4b4926d1f260523242290a9c22c80054d57,
0x524d6391452093c6903c2c9bc83d571f19c66d512c8005508a66ce08c9515a19a670ab0c43b6ddba,
0x841c658d65335cf3c450789e00a5c30e0f81edb47c98161deb2c80035caa2fdeb8ea633e00041cb8,
0x3e0004190a2c85c524d62093f515b96f13c6920f14d420815707c3c5410f8019b3815155568670ab,
0x7191f001072e149358e4514f8465162299b54570556103e0006f20f55c7c6719b5451600179571ad,
0x2b10b3b5225dd38301a647d5366a1254558678de58d6a64d5684dd49b81b039fc4900066cd35a165,
0x5459e5a9d40380a7fc0f564cc48d590017e122034b175564007c923548001813f6dcd6364315254f,
0x6bc1c22c006d0cc549818a57f0a5d9761c30380a6001c7f0d79fca25350e3e88b22c0056d5355d9a,
0x3e1246d9b96f1420814307d0f800d63915966d1f545705a19c841c6594f122c42589d46ac292a9c3,
0x4f99c84d0f545605d59b54e1255e544b2521209a750cf0a456578ce895c0608440013c6903c1b10d,
0x9264590a501104400001636609858e63d5b22c00110b222ce26a4d42094941d0b50db76e43119843,
0x2489a6ea4233d0d5786c691a87140c0484e7fc0d106013e46b299e770c242c8002094941d436e53e,
0x94a008941a211847b8440014951de279d6d32ca670c87370fe534f80010b4391c2e4f1002494b245,
0x52e003f820068846a1e97b88e21cf970dc92991c0024e9425a4365b1b04e6a0443c4f841e5450456,
0x7342c490dc3f94d0c00019571819bf625240006c139a83e10e2e5365354b4c8b83e00041d0b50d41,
0x4c06b789e70d41785e2e540750025a96d1c525477896d3e131739870d9a46a2341d5ff1d8417d030,
0x1d4302094950d074454a93e524be5695c30000304ec30001a369daa7e4751d841074f970dc77f09d,
0x609941d400444b19493695a57110004b91593560930fd2361255cb24f8836d9b933c92579c504844,
0x6e53e4fd2c1209a7c0cf5616c379d95597f8e0b20024e52a4f11143951b99493f45cd9158ce89586,
0x248486e9df0240d1c9cd1c800209492c831235b73f5435810793a44908b200212881575bc7541d43,
0x5b16d3a0f80024e52a4f4eda76aa42911603f48d1da1255c724b13e20df933d415b044789471c800,
0x1209a765e533d7f5623837956210006d9b98ba0024a7a0801a079a84b1c3725c12104e298f921000,
0x2116f580c4881ba2349236d125413e83c72000fd2361285d57540f87894741d0b504562113e4fd2c,
0x74c0d69cf82c93b208750c00052547208f8001074fdf056156378b2001bc83d5754227210002c872,
0xa56a5a4305107242a4291245580844fa474b0921209a6e8cf0c57a5b212789d90b97f806380a832,
0xc48d435245963b739871c8006e5bc801570852c7f0594c5ec284188b9c305c17000dc3f94d0c800,
0x9388d41c5c1d400524f8209e27796c455f45815e0f1a83f5c50483205d3e4b24755c5a916124c642,
0x3e4a136e2e471074464e2c52b1b1a81ac1c7781705c00505432091c001124b16091d573f64584a42,
0x33e345fc30001a93517d4e03064d9575022038487fc77329641c8754f8596e5bc8013155c212bdfc,
0x40c8d1d4001209a751da37c61519804559058072001382912c24848269ba769df0c40d51a012502e,
0x5293d2c5034ac8d1d4001d48337c77601d464055581151d4006f2120c5b77cd074464e5293d2c537,
0x77c4803e034482264cb05a90d4186c1d4000c0da1c92c1d5467687737c836f2120c5b77cd074464e,
0x90876912452c2474f8da3d560601901d4009385c41c5c000755f4c18b590600df349382e97f290db,
0x5182f7f40f7516a1552e4ac00789da0d9960281b7f103000db3d4763d4001d5576f212550db2345c,
0x12b58244909064296a64c59169314ac008b590600df20dbc848310edb76e8204adda40c0e4ac00,
0x465315e4b9571a645800751da5a85551a7951e6f434f1454e415a57580b88b6521b25636d1655116,
0xbe297f42a458000380f40dfd0bd320024e9425a96d161dcdf20dbc84831235b736e407cd54620b8,
0x5508a908db4288d458005012b45a42911608b5900f18037c836f2120c43b6ddba08132751da15546,
0x3d1280cb0089935a90a4346c45800368724597d3059037d801c800459124b16055e476f22d84a45,
0x16965039607f1313a0320e5887896c8ed24194d61814d4b4170017d304ba8b59036d803497f77c48,
0x68da76a875524724e0a44583055e476f212550316ddba36c9223512916424296a22993655d48b41b,
0x7697a880846e80e0ed031c8004290655c8a6f032001604490f19146511e28816c19cd20c00005d3a,
0x1d4000387840dfc5188c06d9365a4d32c295a8369315f7c581700750003290a44916474a54651064,
0x75516001da77d465fdf1348366584506c217f08c000310edba1d5da77d465fdf1348366584506dfc,
0x9308c000758488c4ac0e1d4006583678946935164580006c217f12b001936596a0da4c7c5835fd81,
0x769df5fdf10d96d71cea070382be1972c2b2300003c782316d3a9cd2408c001f15fc90741cd60565,
0x7f503072192300090a449164792516088756d9b96f20007c8c51944191e286436071c71d4009348c,
0xe2198801b0edfc4dc0072caf3a9cd5fc0f77d160014651064789da5ea206ddba0d80e03c3b081c7,
0x95a52564002b4a17f152000365b596089160b1ba2402b348ea114af435ce5a9d47a80f60dfd7441c,
0x5a81a435fd1b0f136e57541416e5bc83c1f1a9fc1c800551599513f1594194a6f3662561941000b8,
0x55e476f2129155422a4236d0a23430000941c87593a5096a5b23137789f15fddf7400e03d817aa29,
0x1936596a0d8f17c6575fd59742544fc5652d8194a6f3da258a5861c8004e0a40c22d0f0724492c,
0x789da0d96d6580e458ad0b1ba40c75001461ac722bccb5b5f15fddf7400e03d81549150296082c72,
0x93d3d110f04fc750010742d3f1594b7e158558de2340093a5096a5b1c88c000365b59632caf22800,
0x500755186b229f15fddf7400e03d817aa294556a069607f60b0bc0a84a179e46a7f01f8bc8c2354a,
0x71e04049c557d163a82b5fe1777d32234007c57f77dd0038736055264d2e5a88c0006c36d505512c,
0x789467c9155fd817408c0003c1d432908f591150551604b140235e2231461d4000d996088af2b4a1,
0x4196d32cea1ad6c7451560c8d001311d62d7dd60168af912424188c5b4cb3a86b5b1d1455831d400,
0x19dda8480f4ae01029370022d7dd6008a449088d4356a7500f7f6015000a43d2b19e124c800168af,
0x1e02b77e200203b7f008000324356d5a916739d40b1ba0e00a0adfc88039584007a9305a93d00146,
0x7155f458ea0b1ba5fc0a77c080013d60d81745610215f7141271c210e61202000459ce3a82c6e838,
0x4b9fd9346c5024c36d549264590a4e9425a3c65b95d41020004c8366499606d37020af2b5fc71c12,
0x864641e0008b42080209500750007525045021e223146581f28b57f0f1df7400f605ea8a53d5a81a,
0x236004c50d500455a90f7506419c0a881fc0ac35458080002007c3665a0071d16235400702b4c50f,
0x7a9ec5e10655dbc849540c5b736c530c0000c0df021b66e5bc55c7558244232424196d1e1f708821,
0x380f582037f1cd241b606c450022d7dd609108c908304350a2bd6d5e0cb4546b60dd10c0005a976,
0x1a9fc06800551417f49480d3e1c86700192658222bcad71c127155f32cbd348df5fd814e1df454a4,
0x7888c7c5602c24e9425a5fc3296ddf7406c0380f604db7aa295416a068f195c676d9b96f20f0281f,
0xe467001b66e5bc0801f8014043cb04356a655ea59583605d17c43671dcb0e01c0ae191140011436,
0x4519c45002422c2441c8005a993655d47a81b5940e60d81745f10d9cb7382c6e8380282b7f220,
0x5a993655d40896503845519e20d9cb7382c6e80a0ac676f20083d57071508b845001034ac3b84867,
0x389b23953a68da76a988600080c03c1c8321141a1b14636de27683622996038bd548df4e0080010d,
0xc10c4696a64c5a165180c0005a5936545a5911833c470c0006a59069588068002cd756941700017,
0x801fd3941b4f89482c0a7f12b0ee1219c004624711c0058175368e50c10d4816a64c594624711400,
0x12867659c72b4080003661de27c54619c005a993750220380f19d0591d46925de929830880050059,
0x37ca920db419d9271d81128d005c000224190e44914456a5906941a6a18a0f0326b822434171b0fd,
0x4fa1205da5580dd20db4341236055e0a5c005c00089b4628d705d886a0170005915593088000f0aa,
0x6c2183875001ea3302a5fdd80d82c6582171c127155f735cb2bc45002414150990d426ddb991031,
0x375601f5af7155f1d5936596a0d9e27617f1e08d2c1304b86b114000c90d1ac8d000cb39cc21e000,
0x2cc00509b76e4314fa1235c456d083375bd5817d45463155d41223d89950114006026374d1511483,
0x3f40064dd4121b85f52c4c45a3a8002f5b85f5692cd934c45a2cc0018448750bd0017d5a52c75048,
0x9e642938b22c800168ad2852c8e24926848914dd90a4e249386d9ba7f03102e1285e012c89b9e5f4,
0x5f5304b86c934db931503f5960d9e22c92c55d546f0b20009a120dd249b66e9540c6389261285e45,
0x6bc9a1209b6f4924e1b66ea010c40b8492b7fd9610436715e27655f0f878234b04c12e1ac3e00160,
0x2bcad285cd0b1ba248dd839601e000789d95fcca33d601f5af7146b57ce71e0002ccea5a8b26e1ab,
0xd99628478000784b13155e476f2455524236c321b07800061268488a5304b82a1b0db1e0365b596,
0x1683e001ab5f9b606e6c284005a8785d472305ab6bc32434c21b0db2e8dd1f5c557ccb1aca678a0e,
0x76580038d75493816800659f60d88d760f96007800157551bc168000f87864dd4038482857d4b131,
0x6adaf602637612e4f48a1ac5a0015e715c0049644b93d9346c13a4c36c5a92645908782b5c70d9d8,
0x7141271c210ee12020001150f0f9b4331f548d7f0a56a169751c9ab6bc324348d6008a760320005a,
0x73dca594170015b6655366951679a158e130214805d3c691a70f13a0c8aa6acca27992659644555e,
0x4550f18d696d9934f8ae35c21000cc389484f12369029278aa649966ad640551571c4b87550380a8,
0x31216882106ddba5551c50c924b2544f94b94a004a020079a80e5c72766575029189c3398520c800,
0x5254c2083e8415507106565c35a1ca3c657114005c16f8c8fe0c5240f8005b1e23e10742c5c5c178,
0x4f8586e600471073e1e20d9a81142100277448cf248646e8c4168004f8586e5bc83e005401d47107
]

private def ch_1_1 : List Nat := [
0x1382902100017085a96ad3c690aa05c0058a4490a4e9425a96c21520d451032328ae64d960a45a,
0x1c70c9654350a2a0a35c0d8542268580a1a9fc168000f1f10d9c70c96d5950a1140034dcf2a032,
0xd5e2228005c210859551e11f3810d1a8780001199411002268580a7f035789f19e48e41e307cc78,
0xd5fc234004550f2f5690899365540750152b964038213697b168118980a7e5fc1e106429548ea71,
0x4187c6485a05c0023405995f90d57a6ddf341cb84654953179570f06d5a61f1893907c002268580a,
0x5d3a68da76a9884f1b2641629124293a5a96c8a519e27696c038481dcd2448a5500213696f84155,
0x5c16d95ce0841e254155859599e6549488a43d2752c8d00148518d422800230d4331486051516800,
0x9e61470d540a4ef8c9e00c5b714ca100210859559e5079514b9492727400649c70c9654350a3c4a8,
0x7188e604457c5b05b5695eceb284005c038429c35a038001937501129400275700e1064285c55568,
0x5900e1de26029f97f01b1e106171548ea790d5e21dc0060d80744a1540e03bca50a4388415514506,
0x418be9f1311dc008989d18d7e6bdd40e0291e000350da4e94068daa285b4640bd5a57b64d95750a5,
0x3c657564780011543c774f142691a70f0364e9e235e636d0bd1e150294e00a569155af8783855623,
0x3ae77269401f13160ca87b078858357f00a6ea0109c2470c77000a5016650a5f90d5c35e9b75a1f3,
0x8c8e50c5ba248780008d1dd48228d4369e24e9a36a836769d16c00e03d7b5bd6c841554196d34ce9,
0x370e64a093234004550f4f9b66e5421f0e26a46318c004e8a41f0005214485a0f5c13e4191255064,
0x4285c5a149530f8719c3209e2594320d9a80f88d00155419784c4a870d683c6575665452d4314a52,
0x6c93a5188c76811659f70d877001068c9550c5ba84092190e5284004f87c6d9b9389a92488d84170,
0x769e2045967dc36230009124293a5096a5b1dd3818d4851078540a53802923512285705e9ba248e2,
0x23562109a94e9467688c000e2450e54e94668da75bde20fe2d428361319273d65234001ece24e946,
0xd9e97b08929000908b09152991ca100162200426a5904e9aa601df3497f23400521442321d85970,
0x4b094804907095e6c0362adcf29400285064295547d68841c6594cd2eceb605ea0a43870de20e832,
0x8dba4b0902b4005b4cd2ec6b3adcf5fc3677df7038117f2160d4a6001e27696d01c0f34ccd2eceb,
0x7a8292c83f1da1d38150290002b4cd2ec6b4b10d2516870c1e071fd2c80057d657090d1b1b07b17b,
0x509b92980092a4c29400234e2451b23953a1f1a369daa600a45c210554a5299f25fddf7400703d81,
0x4b0be47cd37296d1b1e238c6b2e8002ce632c8ca2cc006d1622f5b82cc006057f649d00d8b20013e,
0x109ab7526b0a4c1000cc3296220042601af33dd47fc290a80b804922e8a14291f9acba0017084155,
0x4b1c2240916e854000a14190a5551f5a210151c6594cd305f548c2e0a42a7f438141eb1400058880,
0x1e891708ba002292e97f1417084155309d87645403c500016d0d9c70c8c2001d87658001dab5d55e,
0x8043102dfc2e8cf348a142a3c47cbe140005c0c2859e2798c47286c1a86b354d20011f5966431000,
0x1b46c948230004e08c2913c691a70f13a298b3141b4588801087b6adaf6e1d48749226dba0a414,
0x874e0540e7001482288d389147893a69c3630992659da71c110ca1d5943f428a40008c588806f49b,
0x7513c69e63540294e9af348ea47cc1348004292e2c0ea000cc7c93a69daa0d9924f180450450fc76,
0x3ace70fd0a5b5e27c88a1d8000fc76874e05403f00168595c639c000f0a439d62200422360e37e78,
0x148dc398a224d6b8182b0002b0b1ba0ac005208a291b07896c29000349a44f08d389146c13a6a975,
0x6dde914c8e418110010a434f15c25784216555590add0591ea7b02908db76e943029fc1a8e02a1c3,
0x70006913c234e2451b07dd3a6a83f93a509695e059df6025b0380f045c20ad1f5a1c6591ec08c89,
0x4e9a369daa0fc290a98037c1c4290d1b01c0011f5a0e72adc3335cf2ec364c5e2254388401e071fd,
0x771409b1d97f290110f0b28a41c4f1a74e8d7601d80d8c2649c73a9650c8110008d38914395ea,
0x70000707b299b4330b35fe290a85455647842455c24293a32a06790700026cd730580331d85fc1c,
0x6d05a0ac004e0630ac004f1a74e81c9111543e42299426dcd798e78230971561e555068c06c2fd31,
0x41d0b31db94fc50539023d8c61400081d6b598ce140003c0d653838001150acd4368ef2ecab4c4bd,
0x3bc3f2ae4e4356839dc63342b2ec8d26cf24c5f2600955fcb27a5d90a85001405002208c97015000,
0x72780ae444550f90a635085c4348c5c06c156738c0050009b201807c9d85fc2b0013a69daa4f0da,
0x450e50fcab1710d5c0e7840cd554bb4b0942420101400389f66ac1c5d4ea4c27c0700022805350d7,
0x3c0ec130da1d78950380549e4054e14418c7b6d1f25fcb21e5d87658001c0f7081c4e87c69d3c,
0x949254a02b7cd3f6dc3817c2b001b67e40a0ac0041cb84655c5e4b96981c0014b4fd023d8383000f,
0x52e5450dd3774fe9488260156495846d4500013a519da12112085403697b5bd31841554181c52e54,
0xe5b76e9e22496c448ca4f9bc07600064504185c55549532102083e014005c17884131554810706e,
0x6715a58c170441564d96015a46a13c6c1f723569911157b24293a5096a5b0acd451078540e015031,
0x911998dd08946539196895247921c64f94b6e64a471645da003293316121480b6044000115165d9a,
0x581998dd08946536811f9516a5f49c0c19321668480ae164ca4156c511e21502f0c5b77f51c04400,
0x6056233011001998dd089465352d3f9511e3b6682d149408ec370bc05c00389a9350115899c84d51,
0x18a61594695815d562475f23ad6d064000454841509299426e4d705d519119a6709b6158a651a5,
0x39c2b001054241937c1d135886a03c19d92604450640069575475205c2105541c52d1e485332e41d,
0x70c1e0009b06548228da7882b695755896f5b2103ad555b50606400629886a0df0d84d71cc20c90a,
0x83c206a07b6208c0bc006950c5d56211c8c299404f81d6e58339600519de5bd6708029841f707815,
0x4f9b9800206a1880688c5881900148519447882f91c47419755c01a6a2200ecc20c0005013e6e600,
0x2142f00105425404f9b92d200474206a1706221c2302207800546449159a671630641e0c10529940,
0xad900c00007946511e2150316e82f0c1886a0360edc70c82f0008c8ac920c0005013e0be0084da0,
0x341625a593680af0bc000bc30415092d11d3c9701361c0888c62988605a81142f00148518da78960,
0x8721e2dd42498da6416f08800629886a03c19d9673e6e2a5bc368ef03c300002f6950c5817659120,
0x2d517438b648022079442993e6d9b91520086431081a86201a2316f24a36014003c8302309a08928,
0x9064e9425a90e5b04419666374225194d9f5699747d6839e54719559a02f91a475014b9224a2d134,
0x119115083d5441a4190819001994426804400500a64f9b9800206a1886cd8b020006c40866c05,
0x915990455b8c8080013a68da76213c6cd8b0780043d4487c490663256d99911538495741a419081a,
0x73cbb61cd00bc001722496453961dc46d830bc0062e2b25c22000df9e011000084154487c4941a47,
0x621a80bc4b368ef12960281c36b1ae77025036010bc008446050d4e3702f5cda03348016cbc2ad33,
0x5556839d5a979976d9ba4fc1113422415092d11d5c21a509f3088005182f62c221f942844220018a,
0x6ea105688058c4942a4a5a0e72d1c6474eb6058b8f4970bc00666374225194d5b9525566d1f67e68,
0x12c80369141310d39ccd73cbb61ceb0c000552479202f54d578482f0019b044545555165d9a6702d,
0x5600d7ec08001461b5e10ec0047d6839e6471964425461b56c784390018b6cc310018a621a837c13,
0x12da4374df6f40c1fd75460810e50d4681c59d3f52dc63cd33590e957d6d0ed1e78d792e409699c2,
0x25e1a6fa355bc300011d9342200008088579142f419731259e881516699c0b5ba8421854c300c47e,
0x9a15a979b66e93e52e4a0453f2d24b4d0b543822518306298860da83d9dc2b05e3545b020000c542,
0x54d578481e00237946539541e0001e9064e9425a90e5b02244919998dd089465356e5466e4792155,
0x54d9b8c9515421d0780066a127141f049c70880093a504185c4294c965473f07043a580785755232,
0x66e3254550874390018a35cca6ad4461d965c96c87c3d38849784a60695e07a410113c6904b84422,
0x19673c150f80087c54125544183b00241012424f1a4910aa12cd7329ab845442795e87c2212553,
0x4fe5452cf3948ed4ccbc5dcc53722c7bc9862582698d1560567ee30034c08304a0014c51d453b445,
0x6a13c03243912450bd06126181f9bd045725d550330fb4616c508587846b4351f5a1c65904541d0b,
0x44970c1128ac1e000571295366a1254557679065cc4a0019b5459a671630ec2d511ba35caa1b5a4,
0x8447e375bd59d62718cc590300001e0c43993a50129998de5194d5b9519b5566856a5e65dba15144,
0x2990543d3c691d22a8ca6ad5e279926596408c3d059e9708280c00035d8a2a9a44f2434150991142,
0x66c30664048dd0894653979b6415099513e554b43511d5084986830000575459a6703b10c2d6e830,
0x54557679734a53e6d8840b439000d7350aa6913c0c4009403056d9954d9a8495155d9e419730c000,
0x80783090642012441c8310e59b5459a6704a3888d020004f0a6690a112c498604a0015366a12,
0x569630793a0c13c299d291d2c286491264d880a50b5ba1744a0008d38830001a76a93c0fc8d3fc1e,
0x1a8550012c1744d2e8e957d6d709e608c5000034264287a44d0024190872912450e59b545976699c,
0x126188407e04c14554505d5ab155b8601ff02e010d02898e2915400264ba804cf02cbe7f11f3810d,
0x161b8600567fc86100cf1640025c993120102dff105c22e87987458001807fc0b804340a22915800,
0x5dd5c69863000de385045c55d1bda6178004c4ab2a05b70d4f04e11a1d2d260653785a001756acbe,
0x25c4d160e9805ab9882e579f47083d0e81413a7f70e1114c5ba1d4f2e05e18cac29cd914c0043922,
0x5cd061540054d9b0ed5165d9c0b5ba5696309c554185c429555514547d6839e10718cd08c591685d,
0x7dd680941570c4a001752edb05f0cd844e71310d160004f1a469dd24e85314c0066a125459b67957,
0x65d9c0b5ba5696314db323443395144e9a76a80d60201250584b13155554840e01242e2aca8429d1,
0x15555210380490b8ab2a10a745f75a025055c314c0012a4e9685796d3e4150f4e05554d9b0ed51,
0x8d817a006000a803dc35416714a298b186164000a42509de00940047d6839ca8335c31ac2574458,
0x804943dd3114d064b049072188413f52e540184c3da527dc3d054583c425164d357d6d709f1025d0,
0x131f10f5937dd69018001613a019a76a975035803de01018004141d160004e88d68da76a91403580,
0xec2d6e8069111590d834e9a369daa7440d60201250f70b97b59e188413171955605061accd38d6d,
0x580f5542170b5ba036013dc060015165d9a6715a54d6301a41908724ea44078060024e9425a15e5b,
0x4e9426dcd7846281fc4c7155f0419272c2317800351b33680666d5366855906421c93a69daa91180,
0x4c45d25c4d4c01147ce7542648747f2e8630019b6795b54d738485590557908724f1a469d29911d2,
0x15f39c7170823651d02216d4b86d000d33a4a81e8ba70dc24b02408d94508888a1eb79c6b19c00,
0x1c4008040b19dfc19c002854299e281bc0084618508492846d0007f04c7e1301138c6d19e4799c67,
0x3723e260780010b439362e47700071090d370ca81c400775eb1ac76000e75b5cc784a81adc37ac24,
0x438772e54f402025d0770007b53cd6370871ec003b4f321d843723e2607b0013f52ced3cc7721d84,
0x14162508cc19c3426428651d3591801d8717f8a370d681dd4a93d3b3b5454fc4418c001e1075147b,
0x915d24e8d71b47f04c7e044636ddba5082d2861f124630002718c4c38c6f126208402d1a9b65560e,
0xa1c219c005a0243c6011483426426370de74d4f260ed4a1841623e6005800241908724f1a469e44,
0x19c0090d050764407400691d204c27221c3730a81b400425154f1a41fdd204c2708dc32a0d37315f,
0x47ce72a0cd70c1384618875420801f1255043c5c9e14525c40169fb5d5806e05a0010a1261819c6d,
0x4fe5414a523705853c5f19c8817594731282186e1f8cc33e63588516e058001eb79c6b19c0071867,
0x26065378650021805010708342642874d31600be6fa235d45a0005a5a10a3c449862101315538c1c,
0x5a0e7718cd0f823168494185c551459e0974c4bf16d4f1946f8447e4550f2d00600142a1d2d1bc00,
0x1800128061795165d9a6715a54d6318e4e9425a15c3b96c2d6e81d4f1a469dd24e82735c584351f,
0x5c91f5a0e7719643ad6a2bd9312800019990124193a5041509696374225194d4b5da54485204ccb6,
0x4f1a469dd24e886328cc31277509b78442704dc3160005d972590eb16000664049055b6950c42176,
0x551c38a8181000009dc304e11875420801f540540b54435c1125d12101fb601be8f57508000161a5,
0x2187a65195241c20a8580011f5a0e72a1c61610c4f1a469dd24e8206ddba0b61f150495421d83c13,
0x16c00510a61512c5415483c5a001b76e9420b61f150490655042a1d83c720507e5512c1a064330dd,
0x44131aa0e16c001605d16d441687215c3b1600035c88650863317223e636f9bd0b48087c5412419,
0x4d547570fc36574325a61780035c11265508741404dc257c100c9c70c8001c8574283b1257851218,
0x3e93530c5e0025a96c5e4fd072e13551d5c3f0fa5d0c96985e0005e1814351cdc42c871780041cb8,
0x83c1404c4c550ba8a0342642874dab7b9015b0a8785c31794a53d4d530dc3590b21c1a0005e4ec60,
0x1264442a4218c004492c5564784245126424285b000971a0cc2445b0c94429a1f1501a1255042a1d,
0x1e96c091c6080232a1c273028090001946b7843470a0108c2476c24001eb7f82419400556678407e,
0x90a4e9425a3c65b0713f52e549492817cdc149c6080232a0d37315f0a1c2090001f8111aa0e5c8cc,
0xb5446be040dc6a658e09f0351b9e106800168d716d426e61105013130e318e28126208402d09244,
0x90004d507444b11680051cfc1a5741c205148001814351e3142d840900009c1a0907215d0a0ed78,
0x41c1a000a828d019d1937adaf1196c7fde102c2411107530521100052a4f14844110004fc600913b,
0x50131307e5505b38e2a1a064060cc3747a4e09070834111c3099cc74c466adee5b1e1178245294c,
0x8c09731dc7915d8b184618d9068004f1a469dd24e858069b76e9420b61f150495410a0661d83c72,
0x1f959044df3753f52e545407f59d214ce527186d2e564330eb5195f5b5e10f46e0d193659c20a4c8,
0x65d9a6715a54d631001a9064e9425a90da543057428f196e44915725d43b1265711c2d511ba8602f,
0x540db13211508184b068190cc3b8861e5c0110000b5446e8d709c5d2212c70542052111000012951,
0x4ed35168fc2c46944c120025a41e5b2e14c51d353f0fa5717413da611c0008c906e8460004087e17,
0x844d85081f060744b068190cc3b9381e5ff715c0088121049f70dab5b04673434099e17b82411d4a,
0x6e8d707d2c50a118a04c048001a097264cc374911907d8cdc52ad5f7341f0021f85c84540db130ab,
0x7c00389a95c81a0001a66d9e56d73665a154d9a8485590557908724f1a469e447493a110120b544,
0x90009041e4e81e001721a1a54e88d69daa9111260242084570ec2d6ea0b034220015b66d5156997,
0x90269041e90a44110004190a1715447d45531020e0f630026000498604c6a22d7dc3d7856c5b4eb,
0x912450bc220013a601aa13c002ed7b335a56c0e71c84c42a18124470021f1516f541b08744c11800,
0xf536950582170b5ba036013dc24001516699c54d6308914394460b5446d8470904413e4190d06,
0x6644a56d9b0480007c2266da154d9a84855905571ca424e84f69daa910245102187d2c1a06439421,
0x10d15c5554d9b0ed5139d9c51163368cd2ec2200199012416950c421205d8210001262c1a51821,
0x341e002419093a13da76aa440795166da154c64092205101e0019a6715358c1e0780008a411c822,
0x4312043576110004e93c69c220018b089311a0e50792015c554e9a76a95366c3b545970b5ba25201,
0x74d806f9725e0cc1716c115e108000201751f8cc6fa048617f600350e9d80d4000782207800905a5,
0x1c90d15c5554d9b47c3b5456839d9c0b5446e9c60f8d7080232f8dd25c354494284414041c20d028,
0x7188609c0009c5d72a4a09c000b5446e897244320e80015c5554d9b0ed510b5446e897244320d400,
0x61c02193092818001976695366c3a87c54124645421d83c131f9543762a4fa4909db7061ca5a24a,
0x849570602d510406e8d74c0972664a376491f5422ea110180087c8485c64540ee4f879925c505211,
0x8dcd72caf02000020060482107c440781a4f1a4748204c4683303590a44914275459b679a154d73,
0x40005a99365437596043a1600400026497375601f5bd7166357d2e5a993654758547a040cc121d7,
0x548411cdd375c230a1cd040002c9be57964655c00a412000cc040ea98dbe580dd3a08357e1571414,
0x7fd2e57d6a64d9506e04029d708c28734080002d040124b96a64d952bc375960432d60578743b9c5,
0x69d9e910390f17358cd70c4a1509b76e4084c41085d5036cee3b23a130ab5807d1d18098e29855c5,
0x41a418f13c0c5a4601310f01398d2e47ce72a26471d7f0d9d80280054d9a8485590551908724f1a4,
0x95fe06c006017f760180019671c15048006fa046017f0dd967603604000880541255083e1d5507e,
0x6fa0498c6a4b81b0016847ce7718a8334120d9e106c18330c4200120023d5421d1f8138f1c31a86b,
0x780041d0b52c1e084004e53f41c20000f33b4966123e0780098c184b836658c2054180008058811,
0x6ccc3ec100623d5421d1f8133763c3086a786791adfe02dfc0801e5916771812000670854a4bc1e,
0x9064e969054251d96c4907610629be8f562540cc875641f9c637451028004f031691a74c43c0485b,
0x20036045e6550c44190d1a80a002201504955106060006f9bd0b47e1521d540120000a0b5b66e812,
0x88c49028009064306c004f2636903c04000029750498a6953c2c1a415c3c98c180b410810cc0dd96,
0x126429385c15c1851549372085c41e000d702a444550f509b906e42040180b5be899508f5765ed0a,
0x4493c4e1a469c3c0792c5d4726adb815c18041808a42d6e9ff1580b03a0175c2a028005564784245,
0x260e40a00009e3f48986624d909c003197783027000150ddfc0840026580805ff02c200000a29905,
0xa4145421d080001342a64dd70840e0380002c2164d969fc2a61e7c4c02718828384f43182900096,
0x1a820000a64e10f078206acca989f45d55e2c8919e529406294aa4d4fca59264590a4e42c0e805c2,
0x2452e3a4e7040000b5b66e897080d70c4110c899041500b09180515874cc7982504d623120e3a9ca,
0x418720800088054125508f20f1c8180640008220150495401983e1d0607e1c8a1299426dcd70c810,
0x90872912450a4a6142492942a330ba265ab59d647182c00042185d70a8000c9bd24562330290023c,
0xa5380c40e2ea01329e602c25311fc7286a0a4002640e7a40e0005d0a8cc2e8996ad67591c60c400,
0x500059d64718290003170a1d1e414001505521d0501308049934c28d1e10b24e9402943c9d04c00,
0x13841436627a67f09c620a0e13d0c609c002e9c2874790a8001742a330910a5ab266010500b105ff,
0x2940e926019140b90a4e7fc2164d960d9e19e52a42d3f09ccc329e6588aa311af4367c02c002442a,
0x69c3c0400b6ddba5082d43c54065501fa1d02c0025c190b5b604ce0044a64e10f078201264d8d014,
0x219b5459a671630280b9041b93a5a415099125b299426dc1d35c97628dd6f5620a4cc020004f1a4,
0x291e0d2797840a0018a0ad886a1f10f00b00012589753ae3d57d6d541e3874091f9c237c7f02800,
0x280e605876480a000125d4298f4dd5407e8740e0000b049625d4eb8f4e75b5504361d0704b6914b,
0x93a5a4150915c559124596ca6509b754c2f66c1841951075976702d5cc0a25cdd37c942660102000,
0x9415b415098dd089465366d426e53f52ce79511e2d14947533370d65ccbc334080001f020229041b,
0x6e93f950185500a5101a368383bd491985c02800415094f94b05c38479490280052008664049064e,
0x5c9750a4ff3ac6c5b5f77843d040000ad886a1e10f010000296059269587038006663794653979b6,
0x5459c06163041054241d10d3e3680b6c9905880b0000b0380b0014462c1a3688a0bd06041a51110c,
0x42c09519e15b16d3ac090005934d5f5b5c27c4090a5d07b023024009041b93a5096a5b0285715645,
0x741df1b15501d312b4bb33407000f75d53114d064b01c1246c4fe5452e107dc38948f60f41605549,
0xfe4e9425a6205796c180b5ba0300d80494094094e13e51021659f70f036785f19e42e5fcb217210,
0x1709d1ad5038ce003c0b0013e5110f0240002c0407d5165d9a6708d58c306c8e54513a68da76a84f,
0x1b13f52e527b0384a12517c040011502c0b001908997b5423d0300013d8860cf77457b9e42e4c507,
0x15e5b0602d6e809350da4e9a369daa03601251120304f620f75ed3102d465c9d14505360c2607254,
0x4e9a76a96009190600070019b01c049041b93a5002a44010000101f9115165d9a6724293a5096963,
0xcc060200456d9954d9a848559055155e421c9a1910074e0395101a8807c4b068190e500800350da,
0x674035699968963004000058d9826122c026619b6795b58d9900c000040200d8c6365f9826122c05,
0x6609848b00998
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 870 78 0x38000000000006d00000000002ffe00000000007ffc000100b001001040001040000000000014004004890080080080000090000400c8080000500848008003840390036083e0000000000000000000000000000000000200008a0020002000000008800882200000000000800128050049200000000400000000000000000000022000000222220222200000000000022022222000008000a000001c401c804d841f00000000000000000000000000000000000220000200200000000000000000200220000000200020c024024200000000010400054c580010022300000000004454051d58000000004044405925400000000000000000000000000000c10a02804500000080000000002a8aaa8808064824920bbbb9b9a9800400000411133113100410410412aaaaaaaa8008888860861961061c0596592faeefe001100100490000c30c30cb2c10c1041041577577735173000000000000000004000000004000000800000000000000000004000004000020000000000000000000000004000000000020920020920800114004120824993893b398988a828a88881101000028180020081890080000008888028898110101112381011028092900290381003880010029012900030988001989010008890000dffffff5fe591f37af4307
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x29d5f177271ef735795d4f6270006e9cf5e9965d643a74006097c5ddcd6e6455d49c795d26649c,
0xa84003e5f05e9965d643a8000585675ce42a7c003d9ed5e9965d643a78005f1777bdcd5e5753da9d,
0xc00661884b9359f9906f5c10e416629fe70088300eb71c7c041de57e7d4b0c85504279dac6a211,
0x6f1c1839ae64dc8059fe22184041de3ad2e1f12c32098551ff1098d405b5000016d29a00db56d9b2,
0x57dde9f814611fe6d4006d5be719ae6c9c271439059fe221843ad351f1934b21c265693cdb50018a,
0xa79825f177735655ade9796455d6440c5caa85b770db59ee7d9f9847f816709c86b89c001a66d67c,
0x9f52a9fa7f61281a0a84629bc705ae721b55dcf97c175639f86d8007f9f9059ca0a1b50009ca7ea0,
0x656010018a6f1bf705ff7e1ac1501922184041de39c0c58e2c036028b8420b4243fa0f69e9e0027b,
0xa78003e4fc7c17a5d58e725d06265390e482329e6fa01a7cfe1243b77a48001a76c1dda7c004d601,
0x3ad2e13898321547fc4263501260006f9ae6ca9f709c53f8160e5fe61135815932a6158082703610,
0x550f9601c95d648002486097c5ddcd915750bde59103172a9e629bc7060e6b993721b522184041de,
0x4aa7c57dde7827e69d5d610c33f8f32f2486f95112479910980018a6f1c1839ae0c9c8841b519177,
0x443a8b40c8402f9b6a049d2b500caa84005a16a5b0f1a80008722564e48001657a5eb5e5b669898,
0x7b4f03f17a5d5c9735d058e4360189056000da480d02d775e15768a4a8542522e804291267094827,
0x159f5485152a48f58d318c58407dde032a272a460b2a200016139fe8dc4ba88005e97591e47000f6,
0x714f23faa1585737a1eb7be425fa473a90234ea29f27e9fe8116c8f7791c0ed8694aa10012a62c99,
0xa8c00585737a1eb7be479082aa89864051c23ea3001c9741f8058257eea2001be719ae6ca9f6f1c2,
0x639f8a90009f27e9fd8430e816d6a33d9ed3c1757415d781890561a84d1f021aa0ecf2948110ea2d,
0x585737a24291d7e0a902644567d6a572a460b2a4000160544e7ee3709c0c77a100caa5000f67b575,
0xa98000bc309b648a82a6001274ad4032940001615cdeb7be47408994848f145017fd8d584006d6a4,
0x77a100caa10000c10a02035e38b1a706653a99e59ac395a2480b56a3c4f42b1668e197668ec460d6,
0x64dc8a8e8a4aaa46112e321613d9ed3c0fc5e975725d06458e58c5490d800591f7fc289c026502a6,
0x91d6100098a76a19edb69f52a9fa7fa0682a118a321bf705616b098001a6a858a6f1bf7060e6b9ac,
0x1be719ae0a20080cbaa8c0063a476298b6f9c66b9c20a0157f20a2eaa1001c17fc2891c005e573,
0xa9800709c86b9c800015a8d8a6f1bf705f86b9ac0a18d80cba82c8a0f2520462d0e8053ca1a69ea4,
0x6d52a6127c9faa7001ba73d75585c9735d06d8fc60189055a6766a14aaa39f18a9fa47612a463501,
0xc5e50bde9a9d8a6f9c66ba9f644fe4aa7c9fa7f6119ba05fe5445b7841264e00874352600070591,
0x9f070001354c470288fb1c0009fa7f6d8006ddc3261c8a99825f1777bdcd6e6455e5756d9d2625ca,
0x1847000031661ca4d588aa00062990706a6001be30060a05b61c184619fe76c126b9bc8258b4aa7b,
0x9f27eaa400a99beaa1e50bde97b1656e5d26918972a461c1bd709916b92a9eddb9f1869f87000070,
0x691897283184a46038211862c21a7b505b9001beaa1e5301b26f42f7a5656e5d26919176d2a9ed86,
0x7a42f796440e431661ca059887fa7e4b888041de3ad5f1392a9f4c85504279da86b2111c0006e5d2,
0xbd6ca80387866f3c4f7865977b9b16ad2d6e4006097c5de9d736455d470702a9641bd301c76e565,
0x191e7a8032872a9001d4198447ea37079e10723114c544ba3b6608684aa9001a86b211a74000e5e5,
0x9ee7d6e4009f28a4a94062d687d5b9a75cbaa5ca0b046849b90001613aa9056370200c77a1285198,
0x3a9795cde87adef9097e595026e588729d00b18684a463a40e028918c28121a7b6da7d6e4009f9b9,
0x4baa9595e97ae532a4212362e3bca6aa4009c0a979d6c0be6d5a0f13dd0d366a90027b9f67d000f9,
0x9f67ca292a5018b6399e418e758ea96a29d0e436849fc0206655131178518b1b9001cb74cad654a8,
0x418ad5513172cba179a8a75fc0e45184a2c021b9001b95e975585c9735d090cfc7c180055886267e,
0x9f12a58400642a66f5c1700c071db96e9cf5d561725cd740fc60015621899fa7d7667c4a98b6399e,
0x9f28a4a940a821d64dc0711b262dcb7d46b0bc6e9bcf5656010017a5d561742437c1888067e9f58e,
0x7402c61a464aa7b9f0c39fd1a4728123c700012a159bd706121842062c0e8dd2a001359fa7d661e5,
0xb61d8642b05c237edfc048980009c260706e5be585cf3e4ea5e5737a1eb7be425f96540a01621ca,
0x7f89c001ce2f8ad75c980c5980b25b0f22d2d4f597c8f26000796468482f0866f8c62b58c0f21e3e,
0x26056918316602c96c3c8b4b53d65f23c98001c162df526098001aea7cf235cb5470be8022d0483c,
0x261bd70856918316602c96e42585ae6c9c0260007384b0f22d120f597c8f58400301c06109c738be,
0x35e7f001bd709917d42f9bd95805ce72ca93d51a35e7f001ae6c9c080400a06826e400621ca74186,
0x135a027d661e59f28a5028c5b28d9fcc0701938756a3c5704514b58d7f8c5e207de168477560f2,
0x96e42aa5b2a7e01709c03c9840e89caa800739610e8f597c8faa4009192a4a8009ed29662464aa82,
0x8c22d21cbe4867f001cf3e4ea5e5e87adef5f96540a7f621ca74186a0aaa4a95c26098000316602c,
0x3049462c2c7b2aa7320a2c0be8ca070982486eab0015d3c15f25e14aa80091a1215a820000e38880,
0x5755c5951544899250548c4499781781cbe0f22d05c0005c2686c17000490edde124003f1f09b499,
0x8b47e86aaaaac007a1eb0b242aa6a90029f805a66f0f22d67f86a820c65baad7935de87adef5f9cc,
0x21e30028809e6ab00179572678b4b5ab0000c59896c3caad797bea9aac003f1f09b5a40b0339e67f,
0xc0701c505dce2f8ad75d80732ab644567c2465e5ef0c59896ea905c00aae4684860038e2ab0fc,
0x5baad000f09908a79d6c3c4f7434d9ab0007bea9aa4006f5c264456805f0919797bc316625baa6ab,
0xab8000c59896ea90f1797c26d6902c0cd689e62d0eaac59653182619a06d124f79116cab00052d33,
0x1ce2b4be75d80732adab246a08611800e8dda4abe2d02aae7a179ab00006cb599eaf0000a20279,
0x8ba070912800133a65284d13a33ccf000f13dd977ba406c6af001fd7ec127f4007b2320982486eae,
0x5a8f13d0bd599e19124f0d049802212f82681d28001e591a825b06203880402308b56a5900f2fa19,
0x7bd664d246a0820038808b417000391f6484016a4d0003f099250544a031660399b6480b1687b2a0,
0x8b5212f928002ab30017a2a95701c55028ca5a94a368fa5e98ab29f804f22d4cfa46934b5285e5eb,
0xa456e59a9394d2d189b39d93a001797a1ebaa42c5969f908ff998f20e9632d6311501f778ed018d3,
0x3ca484e95d781e38680c034808b4be81c28ab93a0028aa5540a3296a516a5a28d3c4f4a3e97a60cf,
0xa5eada60cf1ce915ba76a4d0f4b4aa3c4f7295b18bd280015d7815f998493d47e2021aa6400a7da6,
0xe5c0715283f1f09b4940b0337b24762ce74e9ce2b4be0f1d78b580a668aa5540a3296a5168a368f,
0x7008686804025fb05c002c6998b6ac0028aa5540a3296a3697ab69833c735ba76421436beab000c0,
0xa20173aa92b44b0f17975cfc7c26d6018e0b1ec91dfc62c122e8e7aad5d781e357c0d998493d6ac,
0x9f28aa5540a3296a528da3e97a60cfa46934b5463441700188729d06181775a5c0c59896d286f5c2,
0x5e498001bea11b92617a05e7ba2a954a540a3296a528da3e97a60cfa46934b53c34417000174d680,
0x304fc3b5797a18b5f9ba52aad5b8ce55c98001254f8c84a000796465b0610846250500691647c231,
0x188917bd009408d5a89b3be196a898001795f9e8aac007314aab56e33957aa40026188a028132141,
0xa60cfa46934b528661e55b09897188a028132141aa6ab3e4fc7c17a2e9807458b418ad72e0465651,
0x1b5683deb0001f062d9e4194721630200059c69d69c9d3be710027b9f68aa5540a3296a528da3e97,
0x219e39c579aade87adccab56e594ff4092058d7a18a319441f77ab08c00c03a70ac0000140a74642,
0x6225c7587d5ba766cdaf39908591b17858b7c1797ae3107eb0002b06612e51cc8ac000796129716c,
0x37d544a8001f4390c69d75eb13e4fc600c137d54ac8005e6ab7a1eb732ad0b166955031b6b1002b0,
0x246b200188729d0618e92b6b2796129196c2180e18421189008c22c5a80a7b12a8742b3a8ed82180,
0x5295833ab4001a437df58ec2f0225bad0000380a8c2b3000fc7c271728df62e4603846418214c62c,
0xa5e9833e91a4d2dac12aad1984b9473212a001e58488678eb25e6ab7a1eb732ad5956eacdcaad147,
0x219e3ac979aac817a1eb7314a8c22bacdca594905744402112751a720400a2a955028ca5a94a368f,
0x79de7848479cf55b2af5c124360e340ead1b6b200212918e211c61552b000280a04c851d9879612,
0x5b949000f93f180304df552b400179aade87adef7302c5955c956428c2b2320d797eb2001542da2d,
0xa2d274ad665b8b6320d797c8100154568c12d99c324ed8b65f62c1e784e37de403c5b12d8004c149,
0x8a8b600081621ca741863a4adac1980e431a765b75c3cad179aaeb27a1eb7bdcc0b165572425268d,
0x72a5c758312d9f09b58b0b1ec39d5d781e357c860f40d99a1a010097eeb000179571eb594ff58d5d,
0x13605d90a99bd705c0301c72612a9f081ac280a04c851d98796129708678e71aacb67301700188,
0x1cdca77c115feaf52000521274acc94a80087646205be4d4c064dc026000642a6849c0218058c081,
0x3386d48146560f7648d05fdf750de26c67100021261980e5354baa67029d241e74a96f5b1201f59a,
0x655e572e1d739932b5d17127149d2b5b966481927dda9ac1df6057f3dd48001b117ce6ac0005bd6c,
0x80448739d78b44b7e81a91aa89c4cfac473ac00049d2b5b9661a5209c400521bd709906f93580598,
0x2b8f13f45f155438605e6aced7dc746952434dc071cc0520005bccf1cd66482b1001bd709900a1be,
0xa5c1f779e165a987d40c52188729d0999860ecf52883a8c007ac02191839872b149d2b5b966480a3,
0x9858032ead8a4ae6ce76694005e6ab7a1eb731652d967a2a953fd02a3242a59635a57aa363193aad,
0x79dfb0ae180028aa31274ae8da3d6ea4562a490f6397d14a4781d8b2b4be39dfc5a4ba89543a7dd7,
0x219fb86804ac800301c0a998469618694005956b93eb0000ff9995d5a5dd781e30ee1c895b003407,
0x8702c7a1ec695bea99c03a5c7a76612465323de70ac3277ab25768a49d6e58966435a5001e303407,
0x49d2ba356e50c629d9086a6b5000c06f990a9a1271c860383277a300ec803d6b4001980c43995650,
0x98601a7dbc9207a0e1dead55d78e1701c0f7ec2b7a6b649d30a2e8d694005b9625990dad800a2a8c,
0xadc0049d30a2a8ba36b50021d9199306a618c48dad000695e587646650218c6b4702a6611936f860,
0xae15da2a8ca36ad9c5eb9a08d6940078e1721ab8001c0716b4ad00066031986559402c7a091ada53,
0xa315d782170ec463d4d82354fad000a2a8ca3000695bd709906f849804f5738ad75d80ad6b791ab4,
0x93eb64ce8d22e8c575e078c3b01de77f9a8611c022c00796465b10d481689564e0bdec588a34ce8d,
0x5a10dadc003a50636da500188619ca75ab03fe6658d696956fad1980c6550b1687a1ec43d0d2a96c,
0x11066729d1059809c0a979c2f956500cc9194eb7ad6b67a23114dfa0562d100f5430dbae4005bd6c,
0x4c52e1b9a04306b7a16243d0d2aabb002a664d35ae800661354b990a99bd700398729d651cb694ad,
0xaeeb533eb90016eaecad72d316a1b2244927bdc78b2b67a4327780caec00745809c2ad0be5594091,
0x28aa3295a3696a5e9833ebb002b03fd635a6b97961d94594ae9c0ae1a55768aa3295a3696a5e98,
0x4b99024a122180eacde88b08d244f8438db36c00681da6a1b278dbe69d90a7612276b37a0ef236bc,
0x702a6ae9be4d5c5681da515ae699c219e1605a02118db000db682bc769316c8466fa12640db00135,
0x520f93f1f05e99690c8bae5cc75980744db66135642a66f5c00e69d72dda2b5a33a48b001e5944db,
0x39e2d3640a7b06fae4005a162939ae000f13dd0d364d9002874a6854a92caee91a492d4f4d252000,
0x4ee84ae400249b26f9906f6120540eae6b54ae913269255ccaae400aed6c6b8f15a964876316501b,
0x694917be502349b431a5001ba73dcc755d66597aaad8074588a02816e548661a07965176ab9702a6,
0x656467d4e9030516fa844b13b340510019014c516f61205811015fa8b415144003f1f06599468251,
0x642716f96c5bdb24826728c48abda500280aea816e5c0521a55e6ab59deb7be3193a4207c9277996,
0x58aa643ce9378de00276421a99c400aed6c6b8d999c005e6ab59de87ae31ab64e9081f24821785bd,
0x729d091986379c0a99934a451001a57c19665267ad52ba456ea498e91e7115dbd084c018a316f942,
0x4fcc94fc003e5f05e996ac2559402c7a091ada5369400ad6bb378007956b3fd0258d695ea1d14588,
0xa5e98ae45166129496a63793f52188729d00c5863a5a55e6ab7aead596b114400a01486e5480012b,
0x4008b0013da49a5001984a525642a66f5c03a4c01f08f504f535c8b0008b9ee7da2a8ca568da3e96,
0x3296450c62974e86a6b1002b05a4f09c4005e6ab7adef731665b88b919a5159bd1842150e3118964,
0x715938767173067ac46f25de986d66ae5ae5a8f1aec004acca50c624025d6aeb9000f099c6c4ae2e,
0x7418622cf93f1f05e996665a479646aed90a99bd700613014122c006f9294ec566f5c130061085c0,
0x732ad5b9a5a10c8aa54a55d2b3308b000f97c17a659a4946bb6f5901593baec0018460506bb00188,
0x21ab3728052062b2141f7780c7d5a462d06520009ee7da2a8c37a8da3e9122e80a05b952198aeeab,
0x178743b6bd001691dd12af000701c5ae854875691dcf2454d7aec0059163452a900190a99c1849c0,
0x301b26f5c272d917d42f1b80c955953d4d7101588c0ce21abc876bd50e3717c5d3f57f36220aec00,
0x18c005e6ab7a1eb7bdccab5665b96b59da5909486faa98c41f779e1aed8891856085bd520004d6bb,
0x2b1976196a5ab3a2710016e5ae71694f0645bd58e190863158ab67a4d943caa52d8018dd18b8b0,
0x180974c61b61ab975daea7cf19216a6b8003c2674ae92329916f5c1304219c543188ca0018836cdb,
0x601d12c0db3289e1bde97b1ae598630012ca49a54ad2d34a67000c14b191a0846acc86702a66f9c5,
0x3f4ee4897f151bf2787d4ada9631f732800401e66c49e001e5520f93f1f05e996645bd90e5118dcc,
0x641beaa13580655621ca74186738ad75cdb3dd0328c63001811b52b1a627278db0007c8dd431745f,
0xa2a8c37a8da3e9199c63661996e9f05b979aad677a1eb7bead59965aa5f58c41f779e1030ca6f5c2,
0x5751450d4b520f740d746b99a6492b50c0077dbb6c5ae0017661ddf6edb15200036cf740ca350c00,
0x8cd7477de431c0c53d4b79800520f740d74669ae6ec001708f8b4f51214b0016e59aa98c62a07de1,
0x8a95d4549f8956a48ce36723327c002ccbb701e6001e640d7661c6d77de431c0c53d4b790001cd9a,
0x621ca74186738ad75d43ad56f27e97a60cf27c007916c79c8f97cd7121e6779e1032308b484070b8,
0x8b43c031de781fe5748204912801e67900097cf2a7d4300297a60cf33c006f5c2641beaa13580655,
0x8cc00301c0a9935621847418638cfb3d54323ce3000d7121e473a9f895695a92338d9c8cce3000be,
0x31de782145740b140228f9fb37c109ce6c000312b4a29b25f00188729d0618e92b55435cf597c8f,
0x8cd2e72e5f729d1058119b08f111e78b42f5b01e055e173655abdbb2250038c003a5d42a0158b408,
0xa99c1701c7a76334b9cb14e5f729d1058119b22d198157e866002b55bccf38dbe642a6705c071e9d,
0x4ae74155a93b8ae5f62227c002f94b8b5432d54b001bb5212b3dd031557428e29558c76ec006f990,
0x7dde7855d03114198c0702a64d5c5621ca741866eead52dce3ee01a7da66f0d71222544a7f5a83b,
0x3ee9f35e255a56a4491448ce8358e300166aa62a5755e450ae00295a589f0e47c38d6e59aa98c62a,
0x40d6c581de79de62cc000e4c07018438cbe52c3c031de781fe5755e049148016c804b379cb3001ce,
0x9b0448b466079e18c41c198002cd35642a66f5c0300b300188729d00c47361a552cdc28065f75c6d,
0x7a1eb7be42595f527d6da2e8dab4aead4b36f990a99bd705c071c391f29d8cdcb4ba5f729d105811,
0x578b35ac9f38c0073dcc11d80744b30016d574f0451797ad6c59ab527c00661996e9f057179aad67,
0x5a94b00135a02816e684515a07c179aad6735deb7bdf50be55654f53e08f48c00642a6849c0219e3,
0x485935e567571ef245438aa421201c8b6330015e27c9f001695a9146ec00300217023164d6387514,
0x27c005ad6d48d8872a4627ddd781e3582335a5bb3c2b55e55c7acae27c0087617ae0e203887700fc,
0x7086138c0038dbe27dba73dcc754b3691965e980725d184a511a028831452b44b619d780e0170861,
0x5a55d775e38ce33001ba73dcc754b3691965e980725d184a51640680a1be831452b44b619d780e01,
0x8c048210f59b000ad52b5b966aa5148c41f085e16f5c215e0140dce520adab65d75db16062789c00,
0x8c62b121fe0722d01c0c979610004c9b1fa06a318aea9210cf3d54835d033dd243626c0004b0f22d,
0x5ea008964e0d943001e420a5e448499b0006f5c26402880432779e1738919b1c07158464c1a50d61,
0x3c179aad67571eb7be4289d6f5b1bb4521d584c01802052dc050d8435c489fe2d85e6c7391c8069f,
0x7a1eb8ae30acdca2158802275a01a7a0512240170014348d90a99bd700c048c00621ca7424661a33,
0x18c006919951c51000171448b18e7c199e527e95a58e35ad236f990a9a12700e2219e3574f05e55c,
0x5b0ce93d47658510027b9f15d781e3a00866a084a0612661e71446365a500bc319c0510013651cc8,
0x6e6809f69d79c6410a10198007b4f63c17a1468aa30dea368f5b962adaada45a53659e529583312b,
0x7840c6c6727b9a165d58940c85ee8127a809f462260660012e18c630016b795980e52ea1cc8a154a,
0x91611020538b08b0028aa30dea368f5b962a45a519940a52934b463661e50bd6c3c4f75aa1d0c9de,
0x7a4669ee7c57ddea028122d6b7961066039a75cb79c64198004d863321987954a8482f0e086119ca,
0x37a8da3c8d5b9624feada4653694735e8c841557550c91f0742d1e14b676871b15a5092600014565,
0x5e99694031796120bde97b2b3ad8869ecde260005956b79644660390c645229e73d69d9ee8aa3125,
0x989386c9f0028aa30de5028d58ab67a6ad3646d2a8fa38c009ed3e3300091a5c1849f000987b4f6,
0x37ce4972110e4b7001ed3d8f06399e5e95427d980e431940cca75d738d5d775e078cb92dc847f27a,
0x678c8371f49a02c5ea5542c6d330009d9af3b1081b58b955f40b0b90027b57dde7815d3ccbc550e1,
0x2e6129180e218218b0b9000390c473a764575c3c2e4cc550c11851194c5f5ea2c42c866061e2e400,
0x5028da3d6e58a94ab691a4d2d2e528661e584a465b00e084f13de2c5a96403e1d8b82b2960819800,
0x501935896c874f15a898001be642a66f5c1701c719988729d0618e92b4984d89f595e92de8aa30de,
0x57c87780f3574980028aa30de5028d5896cab4f13dd6a5921d8b82b295d77f60127c009ee8a4a4de,
0x57ddea02816e684642a622dc022c00621ca742469718615a826f40e300217022ca998403c981189f,
0x2609f9ec8b22c00a2a8c37940a368f58a945b291a4cf14b56a876ba700c06f5904d5463449f0027c,
0x81e9f24e1986c267a65ead83bad56c5a8d94011336051002806e684642a6145c0144005956b7a536,
0x5896c434510027b9f15d781e314588729d091a5c61856a08e26f40e21c864401b70080a9a2d2f9ce,
0x21e6149201a7dc2350d88942106c613b1078ba2d1ec242fa076389554c510013663851a28de5016e,
0x7b19497ab6ad4de9ed6c5bd5d781e3ae0d983e17702a6ae993715886183b728f502ab40380f234e2,
0x178007b4f65e9969407b00190a99bd700c0184007948b7b4f63c17a58c5165969942439461d0bde9,
0x1ed655ade99104979e216ca01a7dbc70822701c50e58409e257ed69051de3cd5f01c0c25e2c4b05e,
0x75d811b49e786500c85a8005a00244125e788601a7dbc0889709d34445fb2f5de17c070322c22c00,
0x805ce2b5d71b56c911e71245a000f13dca51b6329542c1b4000e48b5b0f13dd345aa9f871ce2b44b,
0x301b2709ce2b5d722d6c3c4f71b56a60430279e18703216800911e71248b001c071584169bd70829,
0xb1f4644e762dc4838b11fa2d260000e8488b46d0028aa30de5028da3d6e58a94ab6911ce934b45a,
0x80432798e7738f50f04b2c46d8b6581f82c839f462c9f000c06c8bb6f5c27388b3d4320f04b1b658,
0x1f9bc8018b049f47ec2c0ae558702d1f8000c9e6870f50b4b19562d0b07e7d20e62c7e001bd70899,
0x738ad0f04b75e2c1f9c1aaa1b03c878b8e70902362dfc7d0120b1fb9542b0b61c1f8000a4998b8e7,
0x2fa072510b5d9877d9df6c47e002aa86c0e201ab8b22d03c872fa2e39c2462e077d89461d0b2dc00,
0x5596d2dc00526b5a356e58a8b4252b5907e8069f6f0f22d4b70a0292662e39c0b62df48fc2c9606d,
0x79a1c3d6a01b658330006f20062c127d1fb0b02b9561c0b4348e4b9001348956a3c5005887366a35,
0x61097152100e09f1f96c2de9f738ad0f04b75e2c330d4aa80f21cb939c5a00029264b939cd400032,
0x262002fa070a07e27c00048347ee1c0ac980009309a1b1f800595e91695f779e0574f32f098701c5,
0x805ce12dfc0a07e260007a5ec97ab60b04901ab5960f55b06d364be73a9f8956a40113360b90000d,
0x872587002c7b2b20ac98000c00e5c02618426000a28de5016e5896c4349f001dd781e32e40d2609f,
0x79ccc001bd709918066679c492e40027d5d775e0261bd70828646079983c12c497f0f50d8341b6ac,
0x331a46447e81cad0f04b7f0123529f3c86d9904988427089fb05c0079e791246d990d4002664e849,
0x14598186a84d52991588729d06185e4d85a7b4f63c17a63a5091c989ac2c7b0b9300390cdc071584,
0x7b4f6991916383a12266059fe0562d0383c86a0702d868ca4d0b1969ac3a000176097c7bdcc5e466,
0x58c6d031de7821007c0b09e2e0e800609803e451000280a43a595cc608683e4fc7c1d575aa10e800,
0x1b64259c338b55ca28de501665a16a3c45e00027089fb168000e9ca744167f815145cc594f09925e,
0x5e6ab7a1ef7317c5965e179ca998310b09992ced34d214556996c3c12c6d0e80005a9e0545a8400c,
0xa4d2d518d1198005e6ab7adef731665f1655baa98c41f151de3b58b34df55284217800610499103a,
0x60851744f93f1f01a17a65ab075aa175498001ed3d8f064569731d660980744fca85d51f80050294,
0x1ac13952000d066002846e43aa01359f28aa30dea368fa445e1987e261cc5a4f32651739cd50e800,
0x54b900135515a0341f07b52c6097c371ef9f1cc7d2805956957de977a81912100505809e028163f,
0x631925fe22350003dcfd63c5d900cc00066126442e5655a4f01980073182145d13e4fc75472a8dd6,
0x8897d39000175b13b9f7630e3000ed454d3388005a96f450dc3a118358e1000731f5563700090556,
0x729d1a782d056398003444000ad56e598aeaa5144ae311541f779e10306d8c08738e413518c648fd,
0xa0e1ad4e45b9662baa94d6804512b8c593656811541f7861523c3421e07800e3904d463cf70e800,
0x22866001a6a7cf2920fe0e93619979aade87adef7317c5956959cff952426647c7d52c9f15c38910,
0x344003cd091509925d6a590e78412b62c0c7c17c8b00d01e2e7f8a73f4fa254a5725d16182840607,
0x5e5e87adef665665f1f5aa63107dde7840c32866001657a5eb91179588661980050294a4d2d4f0d1,
0xa3e1ca4466aad10344ca2603a0013699d10000d11f8ca001ccab56e696846e680610d15a4661f8ff,
0x8762664d130015f105e0344009ee8aa312937a8d3468fa4466001e50e43a9ee7da2a8c4a4dea3593,
0x745f03e4fc0a46862c5439c66a7d13345d575aa13440058d657a62e0bcd1a2a6d502a03440092039,
0x345cc5ad657ac66a7cfe44d2357de0574f3264e745cd534400a28de501625b16a3c5230018214498,
0x4d0d14d96b730b960851745f03e4fc6597aa8e51082500dde16c03544cd100179aadeb731654d000,
0x4f0003c1ed3d9965e93aa7d135a5cc2e582145d1944fca8c201ec370d5e12e4009ed294eda04e800,
0x8001e055de7f842031848c202035430013c3a9a2651458584921e5e8c215031de0e13e0017a65a4e,
0x1080c4d531956306548f0d14321e000a0e381e413518f3dcd40016c5bdbb51800729d10582d8e434,
0x69a9f3c8fe44d693fce23052c57146ad56e598aeaa5144ae3107c55779e1351994f8d4001f53902f,
0x5f2a98c41f151e16c0f244ce25a4d4001362e579aade87adef7317c59e423527b4a53b4b0d02e400,
0xcaa7d131f946ad56e350ca0027ba2a8c4a4dea35935ba8fa44d432a1d87039328005e5eb7bd66,
0xa4548ba310b89f96e7c106808684903a649986d0549f001cc60aab145d13f1ba73dd51a2a1758d4,
0x58d9127ce348def8c57c150fc27c009f15d782806104997a649980c1b416055fe38c0060851744fc,
0x28aa30de5028d5b85e59aa05aaad126a9908f14025e8c4a37282f07dde96c0c0546d178003c1ed,
0x629c67143a344b9a11b9350ca199a6a7cf23f91327d79aade87adef5f05e570b6264e258d5d8a83a,
0x2d899159917d42f0ac0ca8a306180d405fb10812059ca812460b2550b63e58d5d8a856001b2805bc,
0x159de1580044da76aa0f1780015a8aa30de5028d5b9665aa94a3ea9a4631a4d2d17c75398560015c,
0x27cb969daa84c56000f2388b9001635762a27c00a2a8c37940a35665aaad3c5005fd9a7886600032,
0x2787d7961da816a954e60d1956bd0182e7423c8aa06801580069a0e64c636105e159e51995c2d899,
0x7adef5f0569ee7da2a8c4a0de5028d64d6e59a94a3eadaa6918c69307c547852d17d221c57d1765b,
0xa528f55e91a4d2d19a1d87039198005a85d7947d400e835866002a00bd237be6d5f05d00179aade8,
0x84c0d24c248b8fc150240028a379401756e9ae105a03b43644598710027ba2a8c4a0de5028d64d6e,
0x7be1c8c57caf456000563c1ed3d9636458e67a477fdd147c519c026199a617a0e64c631c55d781e3,
0x1f9636458e6797a6585e9ee477fdd1504de146701582f1ed7c064fc94c54ada31064007964f0e6b6,
0x1540c48a3b29c0d8f8630005e9ecde5b966aa63115a1d870391580064ebd4954132056000f07b4f6,
0x7adef5f0565a4ff265912e5f56a8639eda669e1306400a2a8c37a8d5b966ab6a96ed148c52b07dde,
0x1dca74247159483dd035d1926b856002ad9d0696c5039058f158007ee0261024000d4090195e6ab,
0x598aeaa5144ae318aabd69cf23f856158004f1943a8630002f0ac0c10a558c154034d33a99609016,
0x5b9662baa96ed144ae311541f7846667e295f4fd5d17fab469001f7905b11980051832779e1ad56e,
0x84027191541c4560000c10a30550710347e001aa69e131ec003c8e1728d30590409075285561c400,
0x5f05615800a2a8c37910a3691a3c630027b571a68399318df5159e50e47c1a6b55bdbb5a87b3f87e,
0x65056000194d8639eda617a0e159cc60aab145d16e82865206064005a4f03fd79aad677a1eb7be42,
0x4ac7e000b7ad5623c4f75784f4ac7100051281d139c721a400730d460851744639edba0a1a681a0e,
0x550d539d997d02a950348fe3906c2d746535e8715c87ead56a37104460d61c4005890942d6a5784f
]

private def ch_2_1 : List Nat := [
0x91c7e001a61ec7b0027b57dde781a6840142f01069e0e098276d5fb3f9937fc131918d8088a82c69,
0xa356e5885426097ab5098416a5900c4ac7e8b829035d18b0255f1ff43c520940029cfd3e895295d1,
0x910390945e8727ba2993378634956e3213f505571f0743252d1d47d42025001693cc71a2a8c37863,
0x145d17c0f991d8e158002a8ac43dfb5f0078b0540005e9ed2864e1d87039148001596b595e57a5eb,
0xa30de5005d7968d5b962a516a9128fab4f13d291a4d2d1f45f2f5de3a00c1d4a11520e0105400182,
0xe9be629bc6fdc16b0194d0254d8d4595e97ac52158549ed5f779e06995d838f30c897840170028a,
0x429c5aa88021c0e8c025001bf705b55dcf9251757e01900001009b46e29aa6e9c00c7005db770dc8,
0x5ddfe1480062198729d0919861814e118ad859ce6983a000196298b6f8e764589729d071975618c0,
0xa998a705b76d47b5dd173e58974175094006f95164c3a6dda669cfe45c7979589740395d6153e43e,
0x61a013e50a739772b5fe7e54e131c515a466615162c9939c2500091235ef158006ddc81500009452,
0x5d586804f676d5f779e0574f30946300182145c93e575174007a8256f5c2152a6621ca741be0a175,
0x3d9777f812095d276ea7806002fe0962d5164c3a1c00057dde7815d3cc250940070854a9988741be,
0x91471000f345d89741753e5777f8120f9e380215149e10d4399164608052002a6621d06f975618f9,
0x21c9424d5021c0059962abc94001338e19d24c001ccce46087001274c0c41d400796461e5e108035,
0x982559302d1222e21c75599623c4f724cda3f45f156404dd8712000549111549300075534750016a,
0x74189a91d9120005ddcd7f97504816729d8800291c4310e645854200fa498341e779e1109ec0702c,
0x7047b6d4fe5dcf93f17574189a91d9120006f9c6546016ca9f64dc53c8fe44c49148483e4fc5d5cd,
0x8b40500048064fc5ddcd5d5d2a9d91629c6120000658a62dc6644eb76575735d05dea1064001218a,
0x6f4b47783957e9d76c050018418c706dda6120253c0f6575e05d5cd7421a055890211f0ee5201411,
0x244858b0110005d7a805701c3621ca74175618f93d90a3a5055dcad615fe5384c159be71d5491990,
0x44000781392413001fe0f5e38c00e02e120c439932110b1ec8c80c09e14094006a29d0e64684892,
0x12000700e9414c02b5856f9c75514e640b2045db570255dc3c8c22d21a120c662244137795f2111a,
0x5740b209158c8970a61405000470ea2b4be53860919985458b6f1c1645b54083c57dde8b5e62c4f5,
0x3e99d2a950050001d562598f13dd71568cb9018763d3714800052490785b8022d46a010380c781ce,
0x31027911a8c22d645ce0ec3e0341caba9f9251581e25574525aaa05a26e3c494582958d29665ccf,
0x800bf04400570485ddfe048140500064c3a0e8000c5980e6459314c5442c0cde87b060051de7855f,
0x729d96241400188729d05d58604584a99be301c50e94c544609181476dd273e016f17762dfe04a09,
0x7b03e9260d079de108480018a6fdc191dac6d57773d75639d094aa42292112000a7dbe6287b0e800,
0x14121be719b28044971513948295d586475cf625915dd517f99304a001c4310e645932150802c,
0x5744257c1c5385c81c521d562598f13dd71548953301c0016aa81689b8f1251608d1976859a47852,
0x12e008b47692c7926de19bc34070007f812800710c4399164c854200b0337a1ec0fa494541e779e1,
0x8b4520008f7ae490801b8b41e001be719b2804490a1c53c913949756191d6259154593071774703c,
0x6b18d64d7744d4c1498945d1d575e05d43b9481c001d05d51c0f08a079ef98831796460c9e106c35,
0x1ea045b770da66103a3f8485701c7298945d5d7803b57e5240975044000718a6f1bf70647839b5,
0x629bc6fe0e64d4c121de0ca1009c507edf2280550003b57e527c98623d1c1200045d02575e057c1c,
0x15400729d1059807f8ea071890fdf38695d155be6c84944d15949864703c8c0458c82e0b66f16c00,
0x92c5f00016625fe7cc55055be719b2804491a11345600544b064e328582e02e6f8b434784331e64b,
0x64d1353052148006f9c66ca011246844d15544b064e328582e02e6f8c03e7f84b8022d0d1e10cc79,
0x6ddc36983a610fe16c52148005d58072455000ea070478695d155d06191c17d8a6f1bf7060e6d5ac,
0x1245f0f00c779fe798128005f0022d06e460c5989894c0785f0003a804f2800b504a2d7f83c16c00,
0x1f18e3c1c00058966590f118c00612a66f8c02f85f468f557de02d55d8b40b20a32454ab17c00,
0x5541300075588715792b3255a5c8f78e987632598a1835f5553f5b31c4003d0f12f5725495b32471,
0xc5989894c244132281e04c00468f579d5f779e08503204cb41961c8b4331c56a5b1003c4731f4d8,
0xa82321d4ab1c01100048079de04071002468481b0800e8b4330009123e49078000f2306a08684839,
0x700c06f9c7641c104c25615f30cc390c598a766f9314c75c911c51a79d5f221de780329255d8702d,
0x661e50bc380ca6f8702d094001605c8b413000116097e7a1ec154ea73d5c14988729d06191c2b45f,
0xccf15c95215ce8631a9975f1a3978a2e200cc005915e8f12b074577f22013d7d3e8330000b04d4c,
0x2ac297e83c12e3004c86532839dd9879684918380ca1c0cd6a5b0f1401625c0d85641300075a4162,
0x5f4fa04c003c572548573a18c6a65d7c68e5e28b880520016a5b0f1401625c0d856433001f309632,
0x1c07104c04d8b615517f9987943c9182f0e0328c05698a1c21a770cc75a41621495e4ac578817b,
0x615c47e4b10cc13001825f9e87b0ea04d842c4337f84c714298c825914310bde504c000f04b8b433,
0x85813001ea539915459864e46874561dcf209400468f557dde7815d04dea5385691998545913ad8b,
0x188641ca741be0a17561a01739db2b55c75c13799de7855f20d028c0847007f094471a15166193,
0x9182f9301b0cc1100001009b46e29aa6e9c00c174992f9ee7c9f9b630c055cc116f5c204dc315005,
0x3c17359d5c9081b04d770cd1c04c007fa4c04a000d4377841300182174727951c5cd675717e7a1ec,
0x839ac0a5b544cf25dd693e4ea470e2571940f1ea8c06a0f9fb04c00805b244d69045ea665e59196b,
0x44d6945c727956b0c9de784f059d7e7b2320bc429542d0d204094009f97561186070136f98a6fdc1,
0x45c2911c721a1e5859455ad843c1675f9ec8c82f0ae557f42d04c006f98a6f1bf7060e91dac0a58d,
0x8c83c11630130000a4471c9e57ee165ac2b7b0f05f833001ca740134c825805b26f11362969719c5,
0x715174549951584125fe0543374451601675717e7b05a1321092c0c1b44c0016b0be65955860b51c,
0x15f5ae1017c002a48f091f22ac58001847faa27ed861151c8c03c14800805b26f1133c98a5a5c6,
0x839ac5717e7b0ea64d941a9137cd69454524b8584718d7fc261b442030248c0450940077a100c86d,
0x745860bd1c9543c0b6308c84507000629bf839ac1a9151484c001326084c6f8257458a6f1bf14580,
0x625175a55d78d136a0130005d155675717e5cdec070ea0fe1a5744c6f9c66c84944d157165292c33,
0x1c17198a0fc006fdc562825001b26f98a6b1bf070009ee7c6983a3f813058259f9847f977071ea,
0xa647619274ae32588573251e63c953d23d1f84c00102474a061aa21300044d6945d15264c14b045,
0x6544c001024756b6565416000729d01a186474520018a6f201504741307c139e5729d0876465ad46,
0x148001745559d7e7a1ec3a84c6f93b4a6016c1bc7858b148167f85a0545813a37032100bc7995501,
0x16625fe47577618f959c584a58a635f8160006085573c450ea7d4e27e6104c1300037a8da428f,
0x629bc3d9b591e015cd675de423a9948754649d2ba416215cc9a391e50a5913c956be693f6245f458,
0x3fdb1784b41d80055d3d32475001274e56f1c4008761c0e46d00058729d06191d645997953b9196b,
0x4ed29805bc64d8b1b4e75a4450018a6f1f88058e504755bd2b4fcc913d9350a5a1b5b36bd69398e7,
0x1e59502c1d8006f93b805bca858b3b458000450ea7d4e27e610585d5967424362471a428e1d9be,
0x6c5af398090024a955730b8f38b8ba82c8f7bc6349ccf4e4d25a96c675df3c5741ec000c42c95477,
0x969b315daf3ba6a88d665f5ef3dd621ec00779e1025e97b0781d87ba81274ae903244fa3942969b3,
0xe07ba816a5b24a954f1401730bc2e7a4893f22e33cba18def82c8f1ec0049d2ba40c913e8e5091e,
0x735d090d7705989055fb1618a6f1f88058d6381850501819941b60e024b41ee4d2292182cba02400,
0x629be8047980135049847f858001bc83832060009f5389f984025cf74977645f94ed8a024005d596,
0x7b0760640080e0a62c7b00184126525ccfc066a40640073dd25ddcd645997952c2fcc14547878418,
0x5d596735d05dc166241545c1962a478398e65206024006fa016f200065358087b1e0ba785211e4a9,
0x5414659170a0290658a91e0e63994818190028aa3295a5852131ea114140a029025a60e8fe44c58,
0x652a33b419001177586c056328007b5f8ba3f04c002478398e65206114005d455735d07a97705989,
0x629be80600082450d43778409000194c982601d16e9d50a0291158a6fa0113191664b3831458584b,
0x3047839413000099ee7c04da60e8fe44c1973dd2609ea4c814665e59f9895ddd00a184919fe7e412,
0x6899b678eb3967e3067c4b018001cf749827a93268991665a07959b9f9359f67c6285e6992c061e1,
0x172008dc0b8ca2f19c1b1c23c94c1d074000e9133c969065ea6819b06135060006085d3a8d306400,
0x18c4c00068265ca0544e8dc0c778707c8651be10130006f929804c66c1dd785934b06da1169a0c8e,
0x6d4584084c5a46d1d06a4b2a57286806000354a0406a2618580004c4b04e3047c796465ac1a7ca3c,
0x3a8d33c83a9ee8c14813000189ee7da28719f9b66119b7a982174193a9f35f9e87b0fb3c81d629bc,
0x7c17e34d5c7a1ec8c8e71c8477961a8580b0ac2405a460801b8b40b0028c148180001306132608f9,
0x6447211de5a8e160adec0aa550d437784190016902da2658e71c9e55acf059d7e7b2550bc0b001f3,
0x725d10a0290627b315a60e9133c80b6e9d5689a0658453b58a6f935805847f41975815a86a302c00,
0x70250fc0904c0b5d455735d07a977689a066d899f9359f4e76285e67969052060a0090013260980,
0x4c9826e9a0691357598804c005d455741ea621a04d40b00001009b46e29aa6e9c00c17015b770c54,
0x6f5d7701a8a75e30e5e58483877ab37b0430c0ff8c84104c006e9ea6081d001cf74982691ea06400,
0x5ddc09f28aa329d4b0397947a3b4fc651731b64aa812a49e8ea401300055601d1060139ecc5a9990,
0x1e8ef3b49d6506da812a49e8ea401900019681a36919604d3202d7566dcda9990679bd74e7e4ba7d,
0x858082022d064006c9be6401906400771cb2b42a001a8a75e30e5e569e12020468c0815514e2024a,
0x65975735d05dd889fa7d9f28aa302a065bd70990805be0640005419702a6ae9a60e9be4d4f2660b5,
0x6c8607014e2b4fb289ec0be4508200049fe815840dc006f5c2642016f835001db619cb750ad0a800,
0x6367e9f446a75a8552b37b0bf0c2ae7e9fc0480a000ad5514e2fc917be4506c2f7b22d0280a00201,
0x7b0433fc3010632050004c814065cf7497773599625e59182a0d4376faa6641c0849ac0380a3a586,
0x80c140014551135ae98b181983b646858670584680819002a6641c06a29d78c39796120e1de2ceb3,
0x500a001da771862b5d706400051be805b26f1c0095a6065887599911e16849940a1913b60c3044b,
0x5000020868c01300001009b46e29aa6e9c00c1701409074130298273c55601c9744187567b06435,
0xac810001fe750442a63079c865ad1a9cca8041de8c80429a1a4495d01000661e55ac2f1ba5546995,
0x64061701c701013075e75ac1006404000421921407400469122a0a48c81900169575e01b4421aa73,
0x6f9454d4c0a7c147002580aba19c6d4556901000a99c06a29d8c0397940c778380640072c144d6a6,
0xac41000be16c3f00135ae9987946d8596b5a4473fc2a001ca7458805980144ea5717e59dec01019,
0x5717e59dec0fd1c48580105e50e5981ca1817cab089fd088005ac2f9549a921693fc7211cb0859fd,
0x5bcd94812436044000447956b3c169575e078c6d0342b7f42b0003966072922185a4ab1a5fd11000,
0x88f93f0517c1960ade97b0761dd6b918f05761a11c0e202668b449081ef112b559962364220016c,
0x1100008aa6641c06a29d78c397955d8496b3fc47088006f8c08069f6f1c03c9a62d42a6218474186,
0x80507ce696506d0b6322ac45ad56f5a959459193804c00166588f73c57b5796a87c450007211e12,
0x3a4ad75d80144ea4095c5f9677a1ec1bd5f17de57801b950260e598575e725a110f5fa0f08a8b644,
0x3fc4c000c06faa664044131cb2b44641a126602c7b01d79d6b3fc10040000b25f0b000621d095986,
0x17ca0779e709c247981280004001e59196b06de41480072eba515352b4461b598795215a6125ac99,
0x627b01022041c0096a66f84c6218474186738ad2f9d7600513a95c5f9e87b0520e5981ca181bd5f,
0x51a324ae590a4276b61b3d1ab08800660724086f79e4b1241100011571021486f661e792c4904000,
0x1c69058a8e045e55ac2f40a559303c0886d6506a8dcc11d1bc8ee00048241682903c0d8500f0002d,
0x8487108486a41628b28e080101b42d08a328443009c00650748dc10001c0096a6611be2f810a2a8c,
0x74186738ad75c0f301bea999071c277964b6603179e4c2280f0016b0bd029564c1c844a2a8c0f246,
0x10a1003c005ac2f5b1025191b954f1139891b5970c9e11984c000468481d1c9e74096b07400621ca,
0x45452002a6a75c00740003e7e72e7ca2a8c050714d52ea4162a99901868e71d2a5bc1d7284c79c64,
0x84a16048291a824150007964b0e598075be4d4c012601a7dbc621ca70025886481c984169694088c,
0x7000621d06191c2b4543001c6f9c76429d09c3681027001c0096a6611a60e9be270f2804be20200,
0x38804722d2f827000c0071a878dbe71da764019a76120e1e1118804c4ef2752a5bd6cabc4c06e46,
0x77838075be4d4796551a03c001c8279fa7ca2a8c1c69058a8e071c0a99a60eaba6f9353ca16654b5,
0x641c11b5464ae59325a9508623b2245ec150000f1496b0bd029564c09dca62015139899fa7c8dc0c,
0x2808a701c75060879dac1d04a77a111b40d0b632010005ac2f4091a9307222a46078607ce696f994,
0x7a1ec03e7b9f68aa31381c67ea4162621ca7428e6191c2b4157965492c39660720c52940a4ca9861,
0x8768e0b4228ca110c0150027b9f5290613b9f99879455621ca5ac684080f000041545d5ccea5f967,
0x88005ce4c12c152100d702320b61d65193041f3122879f2866da83054008c15ca2a8c1c410a4162,
0x31d9c904300016d579604502700295a5822ad56f33d6c46d141998708800598f13dd7b13dae4ad97,
0x7a7709e95a5830089fc2e0f22c436ad56cabc1500166250f74ad7b15e200d80058970ad55933d6c,
0x59de87b0721a049799de7842f9180c954150615c11e30211c00947f6121a8595d650740cdf37c812,
0x11998088551757e59dec0501500018514683fd695761708800621d0619ce2b5d7600513a9024697e,
0x28055e5660724d5e7621d0799de619ce2b5d7600514097e59dec10c1106173044005ac1572d35,
0x5a1625ce4204400108648400f00182011bd70835641be03c11729d162180145cb4d57e59dec05004,
0x3de97b16614210210115d5967364d95177019678c22c1009143806000eb65185871fe5a9773c4f9,
0x55988488604e2c200914314e1b8130012e4a815001e5661354baa6641bd4a9c0084390581d72de7,
0x70106301b2709cb0c9de1090c1586b7a2785896636406002a6640616f5c071c211b5940c9de4180c,
0x621899fa7d98e7ca2a8c1c690a38065ad023fe705d596735690be555dd67adc136f9356621dae994,
0x7dde786bc2748484413001cb4c43518022001cd74177624ff5a61dae994701066c8ad72c13001ca,
0x4d75408f6625675ce46908222b446051e97b21218ca23ecf86c8af655d4955773a9948742e8b81a,
0x2121188603ab378de87b1cb4c6305882f69c1d200ef2752a5bd6c435679559607014001be4d598,
0x795984d5906f439075cb79c2c03dec04c005ac13a99906f5c005198664314b92a4099695567adc13,
0x640616f5c03a5c70e4ad0754e551e72d1de2103b20e11078538b01c0027e9f67ca2a8c1c690a3813,
0xc0003e51c5cc3f2fa4b572004b0347844a0880079dce22c492b54e23e455dcf959d7392c1e002a6,
0x5bc7507000071be07835805b2a7dbc0e46d7018b5a5a6456150c1fe5dcf959e540881c0004d0f92c,
0x4fcc96a49b50a4c18977890ec9a57b078007959866431408eb651850727ba29384a471641c14fd8b,
0x27ba2a8c4e07123690588f8a3891079be4e8606f59107800a9990185bd7050562d941d56f4ae59,
0x7b9076a41a0002d0ba550b400248848b033001c0094f2068291662e0c8000d4600dd4e5dcad47022,
0xc984068b88b02d875943a977915fe7e42f7a4120c1fc3942383d5da2871589663c4f75c53d63c95,
0x700e9848212b4860394e8b09101000089ce2b54e75c8d180916f5c20a191799de784830cdc0094f2,
0xa6e9c00c1701409028047a93201813621d05d5860716b408f64699959d7391a420781a6faa6641bd,
0x5f9675cdec4082f1c8d7930f80f0066f8c612e3704c00a99907021237c868ec0600001009b46e29a,
0x40814001be02d35408f6680d035dea4b0cd1a1bd72cc0a7cf20680066d8830dca741ea7b57561982,
0x59eb701800408f6690df7a9f28d9825f9ec07dde0180c0180006aa6641bd702120500e7a98215406,
0x1be02d35408f6680d77a8cd72db2a7cf202000a9990702122180615575735ea021a0658810564a,
0xa2a8c1c690a3808641bd019980e41d02c555d5ea74da301800408f635d675ce5702c000500672806,
0x79c1503de97b166140900b1ca840162100802cdd8d9a404408000555d5ea74da3020005ac139fa7c,
0x31a214b06501800a99906f4e90e48a075e702c009f9354ba7ca2a8ca99906f47170039a401da39cb,
0x3c0034cd53d40800006795980219b620c3729d07a8315d5861747259d735f9ec40a4b9300b6f849,
0x3dcdb0452b63c958f4110016f65c66044002edde2100c8c00c001981c9021bd5f77808701b22ede7,
0x208240481106c208b40c001c279874779e109e952e2967f011ad56f33d6c46d145201100162598f1,
0x571e87b00f796465ac2f40a55690d7110477cdf23d4f80a00c700253c8290ea3275c2d876171a95d,
0x3a2d081ef04562598d903c00ad56f5b120364a33614f0440059d7e34dec3b44103c003a8f959d7e,
0x795e01c95d39da2021f00300003de51c8393fe485a40f0000f3f1f03c02b7a5ec6915d95a9986860,
0x464c2380735540b0001d6a1e30e5e55756b3fc0f0000c601d70d6016ca9f700f2611a62d40f5ad5f,
0x7a1ec5ad5f17de57801b099980e55d79cdd25a110f5fa0f00b8b644081f39a5941b445ad56f5a916,
0x3029f3c811001980e5350740c00188729d06180c6faa6641bd700e91125603dd7600513a9025f95c,
0x3140b72c35031e55ac11601d1049c0301be6400f11006002a66982a048003e5025f95c7b0d7065be,
0x2a6640617021271cdf038108f06d5a40b00001009b46e29aa6e9c00c1701409028040193206182,
0x6085d3a9f35f9e87b1f24086335c723d4f8918a923e8949683a200c641bd0842002c0200284a180c,
0x35fb01c00004026d1b8a6a9ba700305c050240a010069ee7da28181c67e6d99b621ca741ea5d586,
0x741ea5d5866085d3a9675f9737b0025aca0021e592dc03a5980c4884a64c641bd2283979dac84407,
0x66129185c701dde840b41952c00400005b46e29aa6e9c00c17014090280401a7b9f4189f99b621ca,
0x5b46e29aa6e9c00c17014090280401a7b9f4189f99b621d07a97561982174ea5f9ec0096b021e5,
0x0
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 774 74 0x1c0000000000036800000000016ff00000000017ffe0000800800000000000820100920124000000004464040420024004040400000402600400c408e400001c201c801f241f0002000000000000000000000000000000042020400002000002000040000200004002000204440940280249000000000080002000000000000000400000001104400000000000040000000001000000040400400000e200c0026820f8000000000200000000200000000000008011000000080080100800000000080010000800000081060120121800410000044440cb64c000000148000000000000800a68c000410012032312cd3a00000000000000000000000808888e28d010022802008c0000000001555550444030410c32ddcdddcd4c000002000099998999808208208219999999884040444b2092c924b0c12cb2e97f767f000080801248609259259249249041008243bbbbbbb31b3000000000000000000000000000000000000000000000000000000400000000000000000000000000000020010400000000030810412080c30cb8c208b0c125cdc08c8cccd59455558080cc80000088c188000044440404000094001080c444040c4598040c59814d0849884c0801d94504419d4500008c4c0040c84c08408c440042fe77ffafd330f9bd67187
      ((0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x44dfa8b22f721a487d70709ca8f98a699be4723d509476fddc7162413a5805409966e1798b2b4e59,
0x67ea90372a45d3c3ee59001be5c1c4722ab438c132628ca80045948699a08eda38aaa40932900108,
0x70325591715dceacac00b4ad30d72a0016a5d215c4f086c6597f22f685a27e90bca5aa8eda64653a,
0xc872ac89c0c8f24c95645c5773ab2b001da4292c77dfa803219fb221c32365b247210e4c9e67072a,
0x1fc7ea7042c402de33cb8004f2b97eb2d0007b1c66fcb000cae4071dc165a45721c44393c799fa,
0x5c5773a8ea0016d624e2cbc00cbb21c8b23c932b72970c95645c5773ab2b0032b87f2ccb6ae6fb2b,
0xc4f14c50005c0eac4f086c57785d1372324002027f22f685a2cba2aca5a45dc00c8722c8f24c9564,
0x6f9c751d1f6fdc589325459a28be6e138b1962d3055e697325001aa8e2d61c32a9f9e619110c9400,
0x987aa908e046bfcc8006a1a2a8f31001c74c9da8f5a670e37cc00085d0844e00721c28fa1f629a6,
0x235d141b340006319139ccc00699a08de3eb45c40c633706d44c9da9187b45e00cc52518e149c67c,
0x424ba98160f4189fee323b354d3077f68ba39e18162ecc8008d3072f707001fb23634cd4004922e,
0x45a3d68a298b22f769a34c9407063e67ed36f8378cd42b50358e23c2cc5fb9809cce149fa7107ca5,
0x4c00b10e57ce0007edf841911568f43f50bcdc0014139559e9122e3cd8007210e719c079a28cc332,
0x89228769a3501a5c3b0dcda7dce234491567edf877d1156a713d1e942f3200337849d4bb0c72f63c,
0x68a2c8bda35019fae80e042e69f4090180893f3600332629c7cc1c28f9a64591c8f5a28b22f6fdc5,
0xafc7acd800cca1f7210ecc22371a28cda378ee3e711c108e2a4c944769a091aba03b32001a66f916,
0xc1d42a9ae617c099fa002968f92df806134b8c8ecc0008f646699a08dc7bcc6a92f9174960023a7c,
0x7e28fcc00043b307998a32736769327063e69916471a28b22f6fda3b52d3cd54026c1f0d6388f19f,
0x47738001c5471a670e37cd800043303218a14125b8da28b22f68f355584861d987bcfd84a2e4460c,
0x68a2c68f39003314973823a2fca5a1ce000449da918351eee25241802a00a9a7c0507ab16bf1e4c1,
0x68b318b22f699a38f735501da6970ec34488d1245588e4d1f87f68fa32006b67cce80067da045940,
0x9c4409c08eb8d4d122590033283e1a781e9852339c73089628cd98ace73a459a68de3ece1c1cc000,
0xc6314c57086c709c960285b306a9a48e23b8aa2c699a1689194e8d867da5caf0e83e1ac35e07a633,
0x439c664c000b20285d13961c8cc0002394d23448895068c0117464cc94005ce59cbf1ec772438b1a,
0xc51fac61085dd6dc6b1c28ce24b1770016a5d255cbb32000a9cc16a5d193855fa7290b5c1c820228,
0x7a12ccae0f869e94b0005b4e26292c1c600a15be4772d775c0936d6b4b338503e07e7bb003c4b000,
0x15b3b0021fae471ce800c932b6fb2d87eb91c738001e9441c079ad2cb40083e1a7a72b0007028d0a,
0xcf0001c5c8475139a9dd701c68a12c04e4db4a4c0f8c99ee610f33b75924424a2159914b0008ba31,
0x9bc17361a10ad3a6970ec359385a4b09c16cc977ce16dcf071a15ca6f93ccea004b12c0025796c13,
0xa4c0042b33850dccf40083dbe722bace000caf2d6fa1fae9c864c0058f245dc00c21b1c25a48aa2c,
0x594e1adc00a4db74e94dcf9a52f56ecf80049293a4c004e94d6969368c95586af79f3e0022ea4dde,
0xcfc006f9c84f1134394480202859c071a2871dc19eed60dec8cf4a376a7e916b718f3e685ad5ed61,
0x87d8a781c74424047dc0796d2adc0083e1a78341002149f8dc8010a4f1be87683207400000602e4c,
0x64c004b3135ab15c6177c6b1c38980360888a80eaa40f02593cfeb785218d00dc28d0a4b000d06b7,
0x4280f024a3cff40d0000c21b16922c6859f4eb42001bf7013fadc001c0a98598a28dc8ccd0eb59c0,
0xa95c68a00f0240c0df3f9f6c8cf9a16b57b585653873e002189f8a3d0c0085f2bd06148620237270,
0xd01be4f2b7802d6b4b3dd0c6464c634427a2c33e769e58591f809c744d8a7212c0024071dc162a45,
0x9e9a4c4d6a5df41801ca6f90badc64b5993001194b342c4d6ac5577c631ac70e2600d81a4888a80e,
0x64f41cf5beb5ab764c00691a28b33e0006442e009b9a27e980c5718c6b1cccca384e792073d0026f,
0x9a9dd2064d43dbf20ed2d100034cd58b7400007028d8a4e50f1c5bfb589b45e009eca980947cf400,
0x8010842e029c00fd12d66fd1f43dc7d008162a1d9a9c84b00026c2645ea71b429628c343944d0223,
0xdd93001aa6c2388ee33b1da64b1a86bb3ec4d6ac5577c631ac70e2601938521822c429ff3d9be7a,
0x6f9c25133d0016a5d215c4f086c5a2ce62fa8dfc699be44d1c8f542addc8709e562ad3cda282ca33,
0x7f011a12a76886dc571cc631ad14008ced20ded3cf617caf418520210a7b9fe0078a9b4c89ed1000,
0xd14000df2b10ad89fe700c63c0ea2a7f00fa12ab6886dc571cc631ad180027c9eb4cb20de71042a5,
0xd180085e1a8774185202d1e00d1b45a013278b450027b9f042d1c0080346b509b28542b4f458e035,
0xad1f6569d195f4638d9962d7d3a4e9001cb38d0140e9738c001f4e91e1334cc00591711f4e91e133,
0x27de08527107c10032a5a99fc047210fe2aa9f221b723c731ac6315c21b1239a3cd540559a52f56e,
0x48b44d15becf542512d32c8350de388f280b505f788e99ba7e68b13ccf15c7318c68e9002004210b,
0x7868b72c00ccc76c710bc6a00c63149bb1568903001c7cda28d13456f9c8511010021f629c7cda28,
0x591717347d1e10539d14a5cfc1e000605995f4896d1f14122122400492967ff33000bdad1f6569d9,
0x7f011c843f21a2a8b6bac8980c2009c8db1c25a3cd54069707c3b0dcccbd72d942ce05cd24c224e3,
0x509134394480a1671a28706d30de33a02d40d6388f1e2b985f27d03852719f01f0400c802a5a990b,
0x8e23c8a9e226c2607c100305150aa5a985f21980c21b1689a3cd684500b36970772f331f4006f9c8,
0x8ced4438350ea2a0981f30703b9aa71a8296030892db1ce408062a622400324378ce80b52710d43a,
0x9bc0ea99036c9b66cd61a69a340c0039d973f140514fa40c00695ab584fc001a367d4039c00cac7c,
0x61050027fa0042410002268468980c5486c631ac70a42964d344d48b43a8ced2b5e9b7a03917f03,
0x40ed340c00c4dfc8bda245000321327047db4c7d002258a019415c140ed341400489323507292e4d,
0x60315417182931ac7078000a1b5ad4279e8cac42a6f03a12700ea2a6880f601051a428a9d64001c1,
0xce7311f4003a5011e20f85e1a877418521880b47801047887d896280651440d224c964b4c89a11a2,
0x860e9002d1b5ed86fc354a24677e18768890011c8f5bf794788faaa705221a47dc4d801e000c21b1,
0x24de777972414006fc224a0e99190185341721c0439030010422e332043087669939c640400769df,
0x685b665d5834a2b5a1ed66400a51068c1d960400834f62daf85c4006c9b358564001a168d154922e,
0x7c40059197835ed595e75c6346a5cd001a16d997831b47b56579d718d1a972c008ae48349b400181,
0x43ac30fa0227e16775c68a1170b6009366e665cb7c62e68da959197585715c400735a3491e777a89,
0xd061420504664005c504404810fa1d721c444e0227e7b45e005c40085219d0463205c87127fa0113,
0x8b7156018ac6069c6912c708940d99721c444e0227e1645dda8024603971b0d5778214d1c780021d,
0x85202450e2d1f1c8031ac63156887da11a67c23d1e00064c78699ac8de3b8faaa1f71370dc10922a,
0x40d137f22fca5a15c400721c25c103001a86b8785b570c90ea85514721131e0001e1ca83e1785741,
0x6043c35e9f8c68d779cb0003e10233934428502d66400c4f087f22f6c729685930016a85713c21b1,
0xa35d4766ec4250c31e21001e00b50b936009ed810f0d78c68d765de425f1002147802d42e4d8027b,
0x6a62ac3823c3623775997c6948027b88697001495705f3ea745288ea50006067e7ecd706e4d0f231,
0x9fde22064603aa604a4c02e7d23b35afd58302b4651d4816ecc90009ba7e0f01b9369b00148ca5a3,
0xa5da18a62c8bea368c2169e239ab0e7770dc926ea6c3c0b64da5c008001a42d49934c927c3e0543c,
0xb267104007a9b310002d9343e0f2298b424aab247c515521b5cc400685ad69d61c9000c21b1c2739,
0x834f6bb2f5be0bdbd400521156d745002149f88b1a81bb24190624bd100088e6a774cacc61422c6a,
0xd1063bd5adbe348686a367d4146cf3cc400591975856538748001a36a561be0006074568da959197,
0x2041506a6a92c18d28008a66e8010b524768509f412aa204219ab490033108e2a8b421aa89f52600,
0x36c37764d08e2a8b6f56856465e0c6d1cd7b5585a0d2404008010b524768509f22c6a41101aaac9,
0x62932b45c471a248a297c5580c631ac70e991b31d274a9ec3e22101852191d82d18c8142e800e2bf,
0x35d94678e53fa957340008f448aa2d60308085b1ce5a3522a3685b40010344d0e80a1664d77729c0,
0x9f81b6d24da5cca22c6ab267104007a99b400180c21b1ce5cd68629a8e9b082d1a5c006074568e2a,
0x68629082d17983ca11b40034568e94cc40008c218b6f5000ca22c6ab26710641001e4ba9818a5c00,
0x734008b2a303ae60224b06c1a9fb44000c843932775b48014927eaa06a97603086c739a92f593731,
0x533192c187348b9c40702aa66d00006e7e8001a526aa27f3100180c21b1ce6a6d11a1ca5cdcc600,
0x23509d100003a2a8b00d686bfd154a310d765297000ca22e97896a69c41902a4b73400629b489419,
0x934210010e4749ed2400d11a18b00f9302702e7ea3e00d1000d154a68e2a35d946444d1be4c9d0ba,
0x23bd62aa8da368745d28000662589ec905437b602168745529a911b0ec342100229a8c21a6c1a,
0x7774ad2da18b22f03821d12a63282100329d142168e2a092aad11cd06c1a9fb4b00297d12a604b44,
0xb15c3705714060f85e1a8774185218809935ddb47dcf23fd0238a4644b1cc6b18c57086c709ce749,
0x688678e315cab187971a5cd892171e8cf2db1f1d888171ce551e0009652c1e116495a66b2378ee3e,
0x721038f9fa5c1a66f9ca51eb7629c79011f1e1aa8e32a315e5962226241779ac7474850840045942,
0x721017991d972088111a946068b4d64080087e22821010016d5c0ea1e0000860885d0844e068a62d,
0x6a33e03a06a9ea51b409a06c74b171a4db66b57a5dc006ddaf5e971001a168e934b000729be62544,
0x77e746d000862500b5890020881213866517f9da1ac265d21b871e678cac0b5294110a98cd68aa2d,
0x71cc59011f6fdc589228b5b2a055e55cddc1c1897f9da6d3131e16a40a085de1040800cf9a442850,
0x7732a98de696400320c38712677c2e1e90aa9da888800729be62923721b400210881ca7218a5dc00,
0x7ca0b84b4d00115695ab5ac464194b3b74c0006b7a6c9d2c0088a598706b202c9d10000b5df43dbf,
0xb1f4c3f171455b66b57ad300068f4c685b66b681a4335a634e815ffa3b4c00212c19d934a8ed3800,
0x5d0159457778d046d21b1874462b4b871df9650ab8d0f21c427d129358f98aa2dbf00e81aa546809,
0x6c233b1e6f0240ea946185a707f8428656a8134c0034c5ab2fc771ed30008220484e197f9da06627,
0xd39fad3e15729be4f34f00208810858657749819d2f4f0016a820856d282d3800c4f151e318c6b4c,
0x80a6d7e47838977629e07747b4a74c00174d3d703a87b7e5fa49880146749dddf0ea13429dad4000,
0x8656a81351001736c2c79bc096900e5a6a51a7500034ccf9a48aa2c9bdb0d432f7fa1385a186243a,
0x86f4b8702d2b2e30c6d8799291ed8a3c0f943e6329b5200233b1e6f025a403b13a946185a707f842,
0x808ac29a6d7e47838977781dd5575300313c5478c631ad4b2fc771ed48005d16a82204865776d019,
0xd4800d434c90245d45b00d752cf9a48aa2cd4d74d3d703a87b7e917498bed30007fa1385a186243a,
0x7f8a3d48785aa0886db4d4800c4f086c709cf9a48aa2c6853a4a8407e9a59c30e7f30d468463b54b,
0x5ddb47821ed4c00d4a33b1c178a9a403809c4ea51a5692a6169c1fe10a195aa04d48006c1732a616,
0x8aa2c6853a1003a7e9a59b676c39fe7f30d5d34f854465c1c88c10652e207c902000785a9fe85a02,
0xb634f00017216cc4a4637990fb4dbfd300040b52d434c897510661486604d4f13c21f96c709cf9a4,
0xac80ca434fb27516d9ad6857ad3000d41714922e779e759751001a367d15d400009863a9ee30c831,
0x8a62f11a065151a4999f1947bac98a76a593e5450002728e4ed322a8b606469261947b628f996645,
0x5175151400d3ecc05e2a03809aa74f0002607c63ac9dad125943d8a7d0f94a74f001b66b57a61da1,
0x8aa2d0262f81b546d9ad6857ad5400d4351d49b75f8eb2294ed50004922e79f520017a585b2d4400,
0x4121c945ae0bb405cf4fd542618ea7b8c33d300e516a5b1c09514008a817b1f4cd3b4c002ccb2417,
0x62980d4d77d00198962778189055dd9ad2930d02001745aa0881213865776d0198962778e1bd2c15,
0x3881a966d03f3fd3000c7b2f5140040922465c76a33ec4f151e318c69457fb1c84e16860e281202,
0xa72009e82b1c6504a5ddd4c002a4612b0889eaa59fc0f206a743c2929250d3c00464612b0d88a90a,
0x84e168631d38a02601456c233b1f4c6a1aed4cd88a80ed3f4c0012251dc76fb536297710904781e3,
0x61e3945040f353001695e4e4d58008187aadb55000e43622d53e06d4c00882107234f0016a7fb1c,
0xd60002306bd2ed6061bf946ff0f35700119370d88b7538188c1ae3346ad6b25b00d5be6feffb2210,
0x8aa2d03a06a951a03dbe962a7841e3411ae0cec8d5f5894418d0225901dad13440003c346d355466,
0xd45add49b765def3ae317bc000b26f0380fa975a001e619b2ad64003443c5572a19b5800061370d8,
0x4f400d61558a62d6fed6ca826d6aa7034328a2a60b663291ef67da145518d40d79be9ea34a2d6000,
0x1a9dfb5a456fc221e75ab5ea79303c8a62d035efa999f68515463506dcd79bd3da7a312889079172,
0xcaa6bfed81e645b95df01e71bfc000b34e0380fa95ef00228c04be2f800871291ecc32f233b1f58,
0x6bb594f48c1af4b8ced60d5bf08ac82faffd5c3cb6079916e577e7102807a993d002298b5efa9c0d,
0x14079df4000245b95df01e71d00007bc0f8ab01000e4d4da8d112251dc7d01be1958a5de5178d04,
0x2321c499df1eb55a9da8d0000d10189475947465d03400034bb261c18f4400018a9b402e479932df,
0x1ef40d108c1af4bd5ed6061bf9450fd65da474652fac0bfda82f8004a5267987acaaa72734400340,
0x47dda71628966ff001b00d6c82f9c74891f315bf962d6cab4f1ec6b799292f8005ddb478d04c0658,
0x52ca40019f685154635035e6fa7a8d28b400010ad54f053f01001da9650a8a1a80caa79640071e40,
0x3c301001bfb5b2a18de6966b2c05a86baa71e8328a24e0b43c8a62d98ca4d03516b7526dd7e3acd7,
0x9383c8a62dd03516b7526dd7e3acd752ceb0019f68750455189bcd72a29e8c5f224185d000043d55,
0xd3de34134430cbc48e4c6f865872ff290eb769df43ca400245ac879b5de6c04ac465a86baa71e832,
0x9611a498652f9df916b203354a41ad687512f80043f01769e6916d81e4be002a52fa33b1f5a23258,
0x411ae2f835b20188974bb32560b8168b6588187b498be00233b1c8c1061cb201805a258aa2d0ba06,
0x71f4e7bca9a9d196a2b200129499e6ca9c027282a9c2c3ac001842648919b59c76fc225ddb4945e3,
0x2f8a403a2a8b00dacaffd69ef71cc5488a400258a9f4f6a0eb4647b2a66fbfc002306b8ced66fd1f,
0xd2e779d8482394d5dc00729be4f13d00078d38be00313c5478c631ad320881213865fe5d255d593d,
0x821fc32625856767203a8662306177001e37a6769dc8e04625534487bc004f6158220486577231e3,
0x896761208e536b2002087f215aa40daadc44f1173ed3c0002c3166f0d440b20be7e5fa5dd707bf4f,
0x7e5fa4f61582204866102323378f4b9dc40122765348ebfc005c0ea7e5fa4f34f78de98ce7710051,
0x2dc005de558216a7f270100b78ccb700177acaff5aa048646b23233b59b06fd7347ca971cbe5dc00,
0x3142c62a6f389b05cf400034f87eff001f97ea6d499e3cb21f5dc002ddfe84e1686204809e0d3e1f,
0xd10007fa1385a18812025dc78bff40cb129799ddca989942257002ba466f121b0535732b17700258,
0x2c79bca90b0275cd86931f03a355498f04a8907462ed30005aa157e9c849a621eec79bc160ae5a,
0x3ad70960c50b1b49bcbe854857e9263ac00d3de3d120484e194134c6c07b5cd26185fa1e8783aceb,
0xd02ff780eb6c26f0ac7194129774a400173cbceb000b75dceb8216a855fa4993d5c13c318b700255,
0x1b0796d22dc00408a4c21b1c273e693428aa2c6853a465a53630ec34b75b5747fa1385a1881202,
0x822048674f231e64a66430c1d98d3c0016a857137233e6910a9bddf8502b0965a4f0008625007502,
0xcf8a98426f78c0e03e2f412a60f22d5ddad687515dc00d53502c751bf3523f1b74617e35d770013c,
0x7bd3d00233b493c5c1778573d7293c002088121907c25232513508499253074630566342a5596103,
0x2a255dc005aa15c4f087e5036c73e693428aa2c6850a4e8407e9df851ab4f42561d7088c7b49ab2,
0xcf65588a282a5c52f9a403aa65f9ad687515dc00d41713f1155f8007a46b3ab137e73ed0a77a9851,
0x9632f0033d72ab200210881037bc001ef4f78d045dd264a6061ea298b5e67d2a87eac61e47805523,
0x1adef78d04aca1c18d0acfb2f4a6532162a0540e962a603e2f5f9a16b75129000799f4b198a054c5,
0x6aa388eda6291c148a4047dbfb58b75cddc409fe769744f035b8afc4f608812190981f096515dd70,
0x98c097d2766280b7164e4f4001cc2c4f62a2f8be0000f8bd3cd43513f1af4553d001ad687514f000,
0x5a03c7669e5f8000d4bebf0be0022aa0a6f215770001989627d2e560b41577e51b8ef41a04205e2a,
0xbe88c10b523f21c4a6764602e894063124f062515fa2d0f2d26a56e25543478f52f80019cd7b4a2b,
0x6262862b362f80081213865fe4121bd59ae2993d960730b18a7d1770380f8bea94f350d44be8cee1,
0x6bb4b95af45cddf2f8007fa13862047821e410196baf45cddf4f400c4f15c631a2f96a7fb1c771ee,
0x32a9cbc0077c2ec0d7e0000906625b9b4b95af41d53d000be68a2c8bc0f960094f6158121941019,
0x6433b8efc0c72f0018a5fb037d2580b6530566394468d0000871e9d2e71066581cd8a7df0304410,
0x862047821e411ae5cddc7b9898a18acdb400021586e04865046b97377061cbddfd007371628962a7,
0x6a116429c377d8a871f7d10005cd867c32f001a64591c8f5226a1bfd0215820becbe3c2f8007fa13,
0x944f27983c8b52919ce400061aa9a8494ac3ca1cd380048d1a8189d8b6aa0934c0032f76912186aa,
0xba58d100085608812138661b413448f5c3628e4d30ee435126ff4e5cd69c21ae6b1b1ce74a496d1,
0x629b1ce74a7c246d39e6d11293709e449233bb44002d7b6035d38007992927a6b0f2b60ca248a015,
0x7fa1385a189b604809e07e61e413443898a70d164723dd00be00173c71aec69164971870dacc5708,
0x81213864617fa55994190b74b958be001a6acab2001fe80a186242e7765897015390002fa378ece4,
0x7107d48d93d00008234c86dc4d00005c0be40dca62b368a2b28ddc3459226a07dc4eaa1a5805a608,
0x9c41901e620600aa9b530012327942475f4d1000859fed02b28561b82340002378ef405aa15c4d03,
0x888008712977df455f5400123d123830d42475f4d10001e465bf2fab7c331f035a9c735fa1c7a74b,
0x1af4bb52d6065e698a630601b9443caa0320a6289f82dd54001a0c388a28947547a46bb50320f2a8,
0x9bc19cd8678b40e13262b9606062a601e906893c4170ad44fcd49186a70ec349550d1e3d757001e9,
0x6c739d6000d61ad6db5139f5800350c2b513f352461a9c3b0d25543478f5d60000742b0b6258a2d6,
0x61e357ee983b5d152e32816e5003086c5a268d56a06905033513c6d695aba616eb948fa0400d6308,
0xc2b513f1ad463526a70ec34902550c50cf53d40068ee56da2ed4924779728d5d17ed06b9400501ab,
0xd561cd51df1ecbc8cee1be842d5e5498de6b48678aa2d0384c81b58a9aa9062250240f932a7a06e5,
0x98b03c57080632c1ee336c4e703afa0eea63d4008220484e197f904cbdae7706176b44197538f222,
0x4723d489a86fcf5855fe80a189b5e07e61e411ae5cf1e771ee77f1d626508962855f1a18019cdb18,
0xd31043b83c566511a2e5001ac1e573c7b1d5aa08d328100116489a81f6aa1a4615a622001a6ac916,
0x1a81f713aab150922dc631aa06e56bb1f412198116ac731da04005cf1e1871d4496a2260881219,
0x4a4243caaa5249d1a000d1353821935ab530034c48e1540f53001fe80a1848de01809e9412977744,
0x8e51d552979866b4755001e9d2ccf3c81961959988ac9c40a01ea6d54001f09e1a2d8945e60f22d,
0x81b57946f5aab5bc4f5618512530ee1a000c21a0d2b5b0010d54ceed60000f2d108820aab5700067,
0x22400c731dc7400c7b1fc7c00bd423d6e2daab15c631ab971cc7f1db9400856088121941068d562d,
0x686aaa924cd149c6a5af5716b3bc56419941349c0007c27ad84a5e6d5400388ac449592249e79929,
0xb45a179745919a3cb068001e6776d1b5f4e6262591ae6064147c262a99590200a8aa2c3729109013,
0x2e6c51a1fe80a138626d811e07e61e412e5c7f1dc6b18c57086c5a022573d549c4a7589adbfd5e29,
0x4348300112530ee224005cd8620cee4a8ef2894b644d720c00d00f58de3b889c3c82814975371079,
0x49593d6d237121586e0486651413578a62d685fad172968c8923a777a61c498ac215869bed73b883,
0x2b0c3cbe4620c0069916489a28b22f9d67d68dae23940bf1566970ec3448896e30dc9c002371f516,
0x3d400272371f4834592564d031f1c3d6e1586ed88121994504d5c3e8a6767e91a2248e9dde987126,
0x68dae23940559a56ad6b12225b8c11144318f2ab1307a498f5002371f47964d23469037ea2985606,
0x112564ee20c0078cbe1a0eac4f087e5b1c266d7f8f5270838ec68000f569916489a28b22f9d67d,
0x4aa63d4008a62c8bc8ea409c896006266e777579acea001ca7118a2f80087a87051e8a9a460389c,
0xc345f7a26f6bc3a410f50641498aa61155f3bd06426882ae810022589d890b9dd9af57056b69300d,
0x32c43a8994134ba9309c0018aa04b9a0400278604a650776e5000ea68745ca5a968e2a23b0ea4687,
0x1f6aa184695a71f001252b0dc271e88a969c2291919b1c25a117f459bda96bc3a5ae6da04ee4a8ef,
0x684eed17294a9a968e2a238cbc3a91a1d94c345f3bc427a26f919af0e8baa89043d4462709c001a8,
0x29ca74422f8008de3b88ac570f442fa1eb9483c7d252b0dcc7169c231a6c709ce75bc63143aa81,
0x591af500680009c69ab24591c8f522879ae7974e2fa009b9a27eb15c631ac70ac299898a303cd89c,
0x6b11647122889ae6feb2878be412009b9a27eb15c631ac70e22b0a655d02b585f9e83a8a92cd20fc,
0x7eb15c631ac70e277ddc55d898a33662b031c4359e89c001c11a16d5d1fe3ae1385a18812027809c,
0x8519e38b86d6b481709b5a9625930cea0016d5d1fe3ae1385a186b9e581202b4e1e2fa009b9a2,
0x1e60f251106c8062250b42e0c663aacc30ca589380902e763d400b5ad209b5aa9659024c3960eb,
0xb4ec60cc3710625a981955eab960793ac0003e2f9d93c01b5093cfc455186a4c45b895abd1e75157,
0xc658b8c19590008a303cd9570002e5fa28cd8f500233beae1108eb8f0318a303cd8eb0000e3acf5,
0xbe22e491dea397236dd1a6259003526bd8a000194f62fb8ef44f037b2008aa750d47526bd3d00079,
0x500939640010837b62fc0f1c793ae60c806a9e76072596d93c6b57a61e90be3355029823d7a0018a,
0x2388f0f555d64b7d3d960b99317ab8e596bef83d4009662e49115759a52f56e964006d9ad61d56,
0x8121377cea8aa2d8191a194eb3d4350387bb22d30f25106225b8ef40ba580262faa53cd418ad44ea,
0xcd4f50022e75ae3bd037026d3961e698cc38f0b993006cd27d3ac00c4f151e318c6b1d5ab548721b,
0x6b4f58cee3215d6172323ac0010837b22d37983c98e51062f40265830e3c0c4b9b7e4c23c06a627d,
0xa015700218871fe4f40055b031209303e7dbc73f3d400625fe857548721b8120677c2d0b91a558eb,
0x80a165e8003ab086c70968a298b22f68d406970ec34eb8a0f5cd8f50021987a045900077d736b9e8,
0x78d3d55d64411ae5cf1e7717a3ab086c70968a298b22f68d406970ec34eb894193d49c00208855fe,
0x121d624e7d84af1019fb7e24f444993ac00c4f151e3186d1be72b1a48d47c75c8956581ccea0009c,
0x66276f9ca8101548d1a50a5181a2d359450031e515743d400c21b1c25a28b22f68d40559a5c3b0d,
0x8a23c0de330d6af002259582e77c2d962e37203798ed379a810001902656bd1df96400c4cea1e16a,
0x86189895df064eb3a8ea00174515a28b22f96655a04eb77e6479ad3abd23468b1514006f970719c4,
0x6d1becda248a123391c8514005b5746d1be7fa1385b368922848e04391c83d4006b973770f5515fe,
0x6c70968a2c8bda39f54055a75695aec3b0d122f402655a04ea000ea410ea001fe84e169b6047e478,
0x2e3558483a800270ea27000821145a9fe80a16964003d5e35172f770ea8521955e045ab13c21f9,
0x7291a50a068b4853d400c4f087e5b1c25a28b22f68e6d9f54076b356970ec34ea7dc8e4d160d34ea,
0x1f57d998abc001205c75a2ba0400492346b68ca65fd514003d5e37a63351680cbdae3a8785a9be,
0x93c1802aa6abc007dddf9c5876a5afbe16b8b177a05a24f109a30a261c0051681abe2e6d9ad61d87,
0x7e1fba62b2002af491566daaf001a96bef858636a662a8b1f8214404f2769dd1d7ec654623067dd1,
0x615d941a9e36d85002308c4dbc6800abc5c75a31abc000f2510f418b22df002328ba12101a16b62f,
0x8618700174855e98ce0484e19a006bd2ed6b5019799873aedf8a53cabd85491a96bd6b61400c69f6,
0x2089656a64c9c000688f9a64591c8f5a86fe59270f561d74cbde37a6806b8ea1e1851a0007f9e0,
0xbfdef8f97040604699be6d1ca4694251f368918681a2d358739465505421001fe84e1681202bfcea,
0x469b973ac5525ac24ae2b86e60d49c001a6459a868a298191aab5be1a000084a41a0ea2734f84220,
0x21458b1ca4000688de3b8f87d705c245b5b70e510564f272068b424af5b9b15ac2b6e2410b127000,
0x162e1614004a5492be332c4400d67f9183a865df17a259c411614006a9a48ee2a2911dab9be3d400,
0x46abd81a2d0909c001b973ac56b0825cee2a99858aa2d03a069190877e148109c27000092b161485,
0xad8328901593e4c6f42c86cf50034f84220405bd899bb3d7391a2378ee3e1f5c1709164974a70c9c,
0x6fe17b81e3591ac412d82c4f50011d214588ce6fb86e67a5e86b110b5e0478dd384e19944274108b,
0x152a602808a45850012346a068a62d689a145925521a68de3b8f9a3d29c33d5e67562689ec66f5d8,
0x6fc6a9c6d1ad8637957315000214588cee17a08bad993001e67562689ec6761bfb82f36b058b15b9,
0xa99934a485162e16d0007a5d8896c9040639c593002c5d5e29152a6035934a4f27a5d889551b2410,
0x7de33514853c55e614004592569a378ee3ed29c3615b4b15b985e0478e199450415054001ac20973,
0x6fe0478e13865046b973771856d1267a5d8b8d8500085162e16d00055d85872646ede6b1985001e9,
0x89ef4754099924f0b49698ceb000eb064eb001e9762e36d0001507d68a298b1a6819a34723d50108,
0xc6d49c57318e630007d6b9a65cd1c8f5dc77e6487000495281f5a26ba2f699738f5dc6d1263ae25,
0x8df5770c82a980e022e6ab400896277561c4594869a378ee3e6862fd29c1a8e51227570803c239ac
]

private def ch_3_1 : List Nat := [
0x1168f54068a2f55df79c545cd48e3c56055c0098c1993c189443cab5164721c6fdd5b1a1c001a6,
0x3d400ce4f56162a8b5a381908811e374e13865043ae1c7a5d889d5769a3b8f87dd2a51ab41593ceb,
0x819e675627d3ac66fee0bc1b08cc93b41e849056b029f0ed57001e976233b25b05cd9318ea99c48e,
0x291a1d093a465a53630ec3557535857a5b48cdb03ac0049929819d589dd624f3bb5585000f549929,
0x8210885e06801bdc6b437add45cd2e6c1d1b1e4f05d57001675aa08270eb6ab3e692388ee2a8b1a6,
0x9d1850010a53557615b05cdb476963900e271d9655c008cec79bde905c2796c1393dbd25a8561400,
0x8ee2a8b1a6687424e919694d8c3b0d55cf558d858206b85ed6729beadcf5001856c1733899614070,
0x148529af7ec8d8d957002084221781a298b5a2459a68f9c258de91523347485150006ab3e69238,
0x7dd9664c0069a378f87daa9c3704a14946a239967debf55da169e2cc39a3c3735560c063ab47ad85,
0x1c7cd850bf2669f4318f00b6d0008cec99c426042a90458545a3d1f41fa98250fec805af41a850,
0x1bd70ac898c007dde85cddc6d196370d11a92297269b59c134c3a092d393504294329cea70461c,
0x7957364c00871e8b86fa05c130ec318f24f03816a9a1c00116495a68ee3e0909ed26aa3c89d526ad,
0x85e1d80a70ab5a81f5a28a62c699a34723d501bf87156bd01704e4f020960591da98f10ed5eb61ee,
0x473513d1dad0967add493d2e746ad001637a6c99c4260473513eb4639eb8700064de91083758e63,
0x55af40261cab5e90de6385e02ab896474f1579ee5cdae9ba848021c002c892c60ab800b26710989b,
0x1a850658a7000377a1736d1dc76996344dc488d3934a59fa7329c2b8f33557b074d1eb80e3229400,
0x1500027b49274f2524a70007d68a2f6991c8f5406970ec361c7dca77a4372956398e1d29400b2671,
0x8622589dd5438c83d739151938aa2d68ca545925d15a68ee3e6862fa8ca758de98cec99c42604585,
0x296082721758dca70a3e698686f9aaaded61906b850680021f83dc8294008209c2700061de076214,
0x2047fa13270003a910869bb89226719bd87d1382068000543a86844d0e8221f83dc66ee2415000,
0x4e64d77e7e0ac5f8e185001aacf9a48ee2a699be46544361c7658f5002082711086913756266f4a7,
0x5cd4a5203c8b5da6a4d791abfc3a313130d7ad9564c004591c8f47d68a29795be3457351142768d3,
0x3808b98f500181ca5487eda9c3b0d1155f7acf692152795df5cdb4002149cf47cc5cd371a10364d,
0x6bee75ae3624d85001ca702c63d739cd996615a68ee3e1f74ab29c14966a4c8caa980a64db46862c,
0xcd91c4a2f3699ac8ee3e1f74ad3ad7b15c19aa46435f07a19632aa60222a8b024686a4605487eda9,
0x858f558de6b19bfb81856ab3e691b08e23b8aa33b5e6f09da69a11947c31361c7915967c0f500339,
0x6140047e406fcb77b97364c007cdee43d736c1e88cd85001108690b755dd8922689e00719bd44e02,
0x755dd925b400233b1e6f05c2c0ae4c940b9775293c12a3b4b86545680f528d456001ee615736fcb7,
0xb21739fcac555bf29b2a626258a032062b69ac3c3e40064d853c1c73e64542923158ac6c17315800,
0x62625a4d02759afb2230264ab35eeaa499e82d850024071dc165a4530c7148e6f710356c0400e964,
0x8aa2c465a13613a6970ec34563e5855cdb08cde8555bf2dc56001df2a5555354f9bdbf29a000d6d6,
0x9b5cd000400ea7f64c009418940a280a72a0ca6e61400b1ed2025e5cfd739c9dc0a6503e400cf9a4,
0x68a2c8bed603c1ea9cf9615dc5cde56bac69ba000a11a7364c054099726cbc47b2f9b9158000c00b,
0x329f3659850034eb4ec66b1c10551648a6c689ae066f4239e89e0f9002388eda61591c45a3d6fda8,
0x87000614f95cddf772f4924190566c3e4003e5e53e400472f369a378f8151f74a70dc19aea6434c3,
0x644bd1b9279140084a347acbd63a4500112afd58328c0652058e6347add689d60055d43ba6c4f8cd,
0x66008791a6e61c0026c9ac1933a2589c9e30d8958e5c78d046b645b9d1b815d4aca450024581594,
0x23d69a378f87dd29c370525d16a668629a8da7c3b0d11a1c238ac9f5736b2d8b16450543c89e6e,
0x6b2d887227065d6a7e6c0f245000157526c550dc779918700068c0e736a903e4c0261c614f96fd85,
0x9242a930bca4e307ee418e4b830a884306eab4007add6424cb2e995a4c001194a41a302b0ef32d73,
0x916ad905eb75154759de896880b8cb930bc2e995614008c1fb906391364c2e288424ab9040089227,
0x705df258955cd2357de8738837c08ea1e45000356162a8b03a64da26851649729521a68dda96bd6b,
0x694bd699890b91c8f64c771736ba6e8011a52cb92358ea41be9140068e2c68916495a670e3e91ae6,
0x69540ab800ab645c370e6a5484547d69645001eb916450022fca5a2ab40091548491151f5a275a25,
0x77dd45cec6796af001d6896276242e2f5d47724c5cdae9ba00468b965605c1eeccdaaf001a7a8da6,
0x7aeaf699c38f87dd2aa391ae670525259df48e6b5cf58081e56b2d191400471168f5406feaf55954,
0x71f3670e248a30d47d40489d4625eb6fca6551d62f6f4bb21c816af0024f915a18a62c68eaec3b0d,
0x472e6c35bf71f36892287ac4675922751892f506bd0a6bb21c80e1c001a18a62c8bda3026aeb9b0e,
0xe9a211916905a690400916afab61c68e2a8b01768ae6459c387000521244547d68a2c695a60270e,
0x495e877d73904006163c87241686298b1a384a058c83a64e6dac985002ad8ba3068da96be2a8b16b,
0xcda280dc31b5efc796b6002e6258169acd191573645ae7fe6eabc0077ddcc0d8991400699c31f646,
0x6a2a7301112e1f89326d9c8173e5e3802f10ce84469b93e4009051c45a3dadae6abc0993eaf001c7,
0x6b7579b26b1089ea616378ec00011aa41b9b0000ad9254a07d6fda63e4f9001df7a173ad80045940,
0xabc0e03eb43e63d699c38f87dd29c1496d1238ac5cdacb16c03e400afd58302d10027d7e2c08026e,
0x5cde3345ae9b104abc00849fb81632090f98de3c6980f8f6b4aaeb630156445f89f44f122253e400,
0x816c044ad132994b0000238ac5cdacb16c0b0000ad9254a156779d679e25a2a356245f815dc58d91,
0x5cc00686298b22f68eaec3b0d3e6af8f5a68de3e1f74a871c3705250380fa9ac08d63479cf9001fb,
0x8e64830973001eba4e27639d4308ba4321c002304194a7accb2b18e52d731be006b1919e48bd5e6c,
0x8028d1bc00d4a35abc00ada3d69a378f87d905c1521a36a62a9bf0e0b05f1c70d58de35cc469321c,
0x8b26fc39a217f0d4592569a378fab65ce417042c1c46f8e6483086f001eb8718e9306f1190652ccb,
0x85a18809b44a4566ab39616333e6ad1bdfb41a0b7e14b9b60078e7258c5f9bd2c08400abda36a62a,
0x8f9c1d12e5d61bf6eaca158004723d6e9dc9245400021c5b14c57086c7093ac541a0a73d5d37fa13,
0x74dfe6d0f50021744dbd3ac00471168f4546fdba68ac6599e51bc008ee3e6a9c188868001a66e23b,
0x3e400725bd54d23565bf6e4a6b1acab55a6901e559b086c709c2f0cc39a545543254a6001d5898eb,
0x8b30968f0b4911524c6f001239acf95cda66e358b29bf5cc009011f489ec714d465973000bc2e63c,
0x1f70bc3148c39a929800892279242a29964064189317325ad56e24047ddc6fec6b2de56a966c206f,
0x8b024036aa6a345afda9c3b0cc2845a5db54011847909311d47e23940000896c90c573003086c709,
0x6156417418402b303a2a8b024036aa6a345afda90b16b9bdaf1bc00725bd54d850005d062b303a2a,
0x542d8966c0646f001bc1bdba47da66e0568de3bb15c36a9ac4a0a6c4d6658cac77c6378e469b573,
0x705aa8e2c80dc358cc6f001a66e2378eec570daa5cd964a06a4000074dfe61e16861291be2693e4a,
0x42b34000047d1c705aa8e2c80dc358cdb4000f51bd1085d133ae26781d885225725c86e90047d1c,
0x896276e9d54410e780c88510047db46f100001a66e1008de3b8fac57b1aa299c15cc314a0259c46a,
0x58dfa7f22f1bc00699b8b2a220011f699b88de3bb15c36a8a6c4dac4a17c75de691afebf43587000,
0x57d44265b9492d5255000006f80a167f900761108690b75626725bc6f61c6fec679a22511b9b29be,
0x85713c20de6c709c2f0c3770e401a68edaa2986f001006e91f471c18fb3e6953a4000089a276f1bd,
0x6b0a6c4d665a8783897c871bf6ea22904004a10d3a646401e654d5127a1c002febf435400001bd6a,
0x781e98525e85e71062024524d3503e603089c30968a2cc2da3cd114001a66e2378ee3eb15c36a9c1,
0x455a51a00094d144810e7f98778e169b4687e5be590184126b0f229351a260068001c2278604a587,
0x771027f90e440a11a000c230968a2cc2f0c68f0e455a5450001a1dc59b08c24a668a2cc2f0c68f0e,
0x3e7ea9c29ab4007f9e384c549b4138a806a5c001f5141f400c4d7c5f000798688eed6cf61545166,
0x5007a9a69000320a67cafc000ac0f9faa70a6b600238b2e97979109a5e0850138a81803a4da942b,
0x455d6779ab5cac0003513f1af456bf0025e44269781e9852710600a936a5afea70470303e2a04ed5,
0x8faad9a5fe61de385a18152459b26d41032a9f5a0d6fcafec06a5af5ac4341909a20ab1a0008b924,
0x3be49255302453000110869e67197c659a48a8571f400459a81f713599805f16a1e1dc1a4d479868,
0x8a97168d3000308453094eb0bc31a5c391400313599805f16a770578a9e67a5a344129c29977fb0b,
0xc4d665a9ee4c0001a1aa8e23bb2d308b924455d66956bd49ab8cefc0d468001b745313601308cc57,
0x8922689ec6715d71a0680011c8f5bf6ea2489a27b19c56f1d7488685c400c21b14523b6a8a645000,
0x65c087aad00068705bc89ac86e8358cdb4895e975d0f555d279a4fb48197021e1a00047d226fdba,
0x8e23b1a240705bc89ac86e8358cdb489628b1de9ab45d87a5d6f9c6721201a00043d55245e693ed2,
0x89ac66f1e5902bf001716ea2689dbc75e40ab40047d1c705bc6c233b20b45c400598e26017c5c5aa,
0x453135a8781a2adafd1f4710f6f2266a9b06d2258a2c72464f05419851e09b21e975c61a0006fdba,
0x3878b0dca1a0004511fc4dbc5a9b48a0ea7190e904006fdba8922271914c4d0e5a8ea1bc001be41,
0x6887e0f296231be41699b88de3b8fac570dc46a8238a9c16b12029928c4d0d599c6890e9c09bb,
0x902b0b216af64b09caf066199a204184000380fac6bc9c06118400214368a80e03eb1af2701846f,
0xc5e989510811d38664f0646f001efd3e10881c9405bd70a265f1bb5446f8cc31896280d0618aa6f,
0x1682593d730645a0022a08c6f85c9c811d384e195de1b944270b24c0541989caf001c96155121633,
0x1e163798af0385a85d081be2d8185a001e3811d38650416a2d08eb31746a5cc5a002060f11a94758,
0x70daa705ac29928c4d0d598e9919001845ad30af85d13708a60009c3b967870af0010e85dc21bc00,
0x9040085d0844dd081a2d05e4f244138652f43c416ed71944785f08419ad287000699b88de3b8fac5,
0x887874c92841296eca6002418421b4f75974c632a929952d630c229635a088006f9caadd3fca884,
0xa64511f47313705bc8fa266aa38b21b4894358cec78709c8121959c410648c9464f2450f5c566,
0xa9c3bb02a86a431c3b039061b0b1774170ac2f0c414006f5b948e41002cb2922d2583c8827f78caa,
0x84e19768181790a945a80f8844a6642a9aa4167f78e10881bdadc000c83c8a62d2145809233bead5,
0x8121386567768181790a945a80f8844a6642a9aa19e2d416069fd1a2b8adbe8ad0007858ceb27204,
0x212512b80085d0844dcf70a3e81a2d6f8675090500253272174206f8fa068b5be19d1d2b8003ac9c,
0x85d0872a068b417981d204e194e46b1a000272048656794c1821251414006a8ae4149c8121959c18,
0x8fd1e6f226750a600068820a66fdba8922689e22b19c56f114aff139016675ddcadcad2bad6b2d05,
0xaa8242980047d1c705aa8e2c80d6332d4ae001c28f9a66f93f2b4001e1038f9ca699a565e0c3d143,
0x6853cc20ad002174211381a298b5a17eb08c2b0bc330e6c9a7298eb726266e9bb440ad58cae69a3b,
0x6fdbab28b500128434e9919001845a2bcaf003086862c2b9a32b800c21b1ce709abb0bc3b0c2b800,
0x74c92841296ec22001a66e2378ee3eb15c36a9c16b0aec4d662d528434af3a74c919001845a16800,
0x705bc8fa266aa38b21b4894358cc19b1c4193e512450f5c422c21a48b1a108800c4d6659c8c08878,
0x8a97c019e39b4aa002082989c8110586567178189443e2a8844a492003082b9a18b1a41840047d1c,
0x85078060a1936a5ad87d000ebbfe1744d30721036025815c698a80f03aa52b8007f8ea84e494c013,
0x5a8aa2ba02859da429a82bd30600578a80e1f47d0021f83ca57190e2bc004c1801f5321a4d4761e0,
0x1665f0e22a800cade9cb5101e1bb248006fdbaafe2489a27b5ac6b2d66715bc9012275ddc26092,
0x1e0065c66d2a9e324800054199b25d591c62b8002bc9258caaab50f2464f06614783414425d71892,
0x705bc899b4b22258a0358cec724a088709c81219088220016a249fe3a98784cae93c9174c138a90f,
0x7725141484179291f6d59061078d042b43c8a45a000961622d8803c78d041f4006aa388eda61f51f,
0x78de6350129b66c01418412a62b62c03805002082989c8105a865674723d6fdbaafe2689ec659818,
0x1f4000605d602b33880e8b1634f1e3410540022489ed5cd9b84723d489bfafd30b19665f18091454,
0x210006f0056e91f4a10d699b88dec570dac598e918e465cd00151641f5bb798782a8050018515878,
0x899ba47128699b88de3eb15c3705ac435663a4639197340084798561e1d393c150666c1580058caa,
0x18d1cafc63001a66e1acb146300166a5da66e237b14b570d28434e918e465cd00151e65907d15000,
0x6f1d74887d2bd30799804410e35069761e0852691e0181824d1a4007f8ea61e9784e16860051f400,
0x296232be24438238a9bb03878b0ce2248000605d02ab31f400471168f5bf6e9dc8922689da8b1b36,
0x84e16860561500501400249e6441e9782149c4a6895730406a096b31a8007605d1e180388a60020f,
0xc9b27ca0211a061c4c221696a18d6621069699b88de3b8fac52d5c370528434e9919001a9fe3a987,
0x8aa2c092beac324d15a96bd6b58445085b5561527edd49202100121bedfb084000040200c0483a11,
0x84005925d720e65642200104175ae0c980aacf03b82a90923d111a1e0b174ecf9241825ab3b380e,
0x1fe85a18808752b2258a112714220645d600e63b9230856318319943170aa5808400799e308529,
0x8a2589e611d47f6ea71b250d040259aab314c220005d600e673d0d1b2681d47f8ce710d47db3c22,
0x89d0d6e821002408ea436e1ac70e3cd38214421a7996370b1944f1780a1608a141d628975c608400,
0x6b0ceb3c3521a3ca980c08800085c78e9e83a5df7ba14861807f8dc42d07801ae9f021000213a5d7,
0x930151680006c299f856000e975e27435ba1500071dbc89a3a6e9e875dee8ce259c5806c010471b8,
0x6eac99c5b043425042421b2b3372bc046ab1585a320a196c78205d5412660c85a0010e9a9dd14e4d,
0x9373017c3c45e00185133febec9345604d73128d8c5957b4610010327617af8ff18400896271fe33,
0xd674b3c7d18c00062cf0d4418cc41002b303a2a8b013036ceaadb00d59390acf6bb490907d77674,
0x175d860078398f2106b303a2a18c6040e17874ff1851295c6c0840044e6a3fd121b257cf061b382b,
0x26009af05a0000f316bc168006e9c5890220002161de085218088549023a90db86b1c38f34e16819,
0x601caf7975c0064429328603c610023a71e406e1ac70e3c08928435b01c0bbb3a6f2440e16a4c,
0x435b08cdac70e3c769d284e16862d72eccc8aa0278155775e662650926258a06144d592b8c593061,
0x6e9dc79627925fe76939429e0851ae061040becdb5ed8051b0c0c379c41001ea601c0071c224a11f,
0x155bdddd70249626258a2172b8630024f93007435da85a18809e096260554b9775239407201c00,
0x961b02a6ef1ca7a40a3e48e006fa9c1a00001c5b489126e1ac76a168620278159b94636e9e5b3407,
0x6b05fa986969db65d5a367d4356cfd8d3331a800d40fc455184ecfa1a4007fa5978e168624562650,
0xa46a1f6cdb60140de710400ca9807000310e6710400ca987d00303bbdb026c2607ed0b5d17a9c08,
0x1a00001dd243512429ba771e589a272205b351ae9fc684e5327821406251934601ca3e962029ee00,
0x3f484001a968d7521800a070bc299f50d5b3f48400234ccc6a002d7b36d86c014c0c379c410032a6,
0xbbdb026ed001808a988485d08702004767e17c92002029ee0045c5f1a5b62186a2127d684fc65d43,
0x852187f9da4e53243512429ba771e589a27220d46bac60627f9464d180728f8686b02f0e47d95f03,
0x585655ece12a80047d226e9e52a649b41d20190a4e66d6b9e39ea002f91a6f8a6001fe7693926000,
0x48c0700042299acb5de543555bdde2701e69fe6da18adbe2352a9fb7e298298006b5b3d48862b400,
0xc0cd83311229800775dc5549200007249e0262168097e0ba286c233bbc2a40a3e940a687a5d6f872,
0x8e23c01e2a299e0852187690d4490a6e9e589a27220d4361ae063039fe511a07d01c002621324989,
0xa50880a702980e03ea6aac7dbbc9b09917a9c6969db65d5a367c6a50d5b3f4b50022a9bc3a29800,
0x500720018778214861da43512429326e9dc7962689c88351aed38189fdac9464d0e4600ae3e9fa00,
0x428886ba7f388002050d4490a4e5e52205b6b9e3d3a586b07248dbea72009ea6e6c12c2a8fc6cdaf,
0x6265080aef0ad0207a3e18e2a9bdb064d256b8070000ea940f1ca6d02ce274a49931ba18c6300112,
0x5db19c5c6101dbc899ba43dda74a1892a4f7802d896280655587a5d71807000072d49824a1385a18,
0x775d5085fe86a5f985c870819b225d0dc6100216626258a2022b81986913975c8084000845a7b980,
0x4a10f6c233749e293c5b185e085019412256b837465b86b2cf18400185ec7ce1a97dd0184005d955,
0x1add489800235a29fb7f6981c80018e38cfc0f18c002b6f88d4aa7edf8a6063001c76f2268e9ba,
0xbe2352a9fba628b7f4b50000f09e4c414009fa001c9b768d752a978694e16b53b2d400260aa1c872,
0x321c280257a967e09e380701c0026080a702d5e28e87770e3c9300f4500041063a0dbe2d5058e0ad,
0x17d300012843d1f6c2336e1ac7a442b16ce58c572462ac671745019026259c03780acf44e1742008,
0xbbf0326db03622a45ed0803476b90a749e22d4b50020244e17421c870a3e6f9c0802584767e0b238,
0x935321823e26c845080097a57930c14fc003890418dd2a0e5e7013c00125c0dae1f67f4e4007a431,
0x362338aad07a4310ec08bbea64f0810bd0a6bb47801084fc065090e2863e2d49b3ec841a000775f4,
0x7fe32a2de1210005e17565ce12d40039f0a3f30b5014325484002388f0686b122220d49c2514e5b0,
0x39db0360fbb4132cfc841a4000a428934fc001171a5b6210fb2d5a367da150d5b9f4fdcd5378d203,
0x2983a09ed04fc131a4000380fa9aab1f6ef098a18faa71a46900132438f72100026d171a5b669d75,
0xd39ac4888835270944696b916429b0362338a9e2b41e94f01c0027fd1c810e600429083f0841a62a,
0x227963a1a40047e406e9e5b186800187782148601c6e8228922689e3a065d8061e51e2c64c068,
0x1f5e21de3a39c001c8278e0adbe2352a9fba628b7f47d0027e1c9b768c862a9785d6d66b46253472,
0x4163c9325770cc1bb4e700219944183dc00892c6b55e61a5286c0d8246338aa499813f80a709edae,
0x775c01a1b86b0e76e928bddb0362338aa2d40ed7b39137989180a169864f9c27b6b83c3dc811c87d,
0x4a73f8e05f2b6f88d6c0a2a0c816015fe987e137001b86b2d7b386918de64a70118c008690b44200,
0x6b063b16d71a53979a866f9c048ef7708e700129c05390011f901ba1a62489df3b4249b5d4f7742a,
0x70159bddc218c001e31bc5d3700319c5ce77fa1385a182045380a7f9b5ae495b0362338aa2d4ddb8,
0xaa5fb18c007f93984e16775e62060262649086289b64f0206310a1e975c60840039e7f18ebca19f3,
0x816d618a344e0a24fc000e0348a1420008617d414fc002a9a38d5f818e0c621314e0994f000d4181,
0x18c0068c63abc630013f68da19b9ad4f2359f60c81588a80484f0002a9b36b5785d67a694e15fd3f,
0x2047d1ca4c95d058f0c170eed0840010a145093c60463c28aac2db3d48b65348625e386ba4c09e7a,
0x6e1acb16d7b389115e2a8b4218690b442616f9c0801e6bdd0344e5f80a16020639c27b025ae0f0f7,
0x6ace150d405fc9915e2d816341f40068f0a2ab0b6cdab255431f40086910700720012843d1f6c233,
0x2d5785d5567d0e19b17f17086002d0b5dac4888816ce7428e26b9e39b87db01a16db0a2a9785d70b,
0x9b1030626b218001f5b0495ae9e66e64e2d78cd1219a3685248b9dea26927847d0030a2ab0b6cdaf,
0x8f89e21800246d76b1222205b350e72190aa71ae218006c1256b9938b4d121a1e2f891001c06fa3e,
0x4e497742a4a65817e381c41c000e29e4cc6b9252440046926219e37c14f6ba7f41088879596fa3b,
0x975c6084001841c085ba088698922689e3ab18727fa1385a18808868007d8a8912043a29912b405b,
0x8b43c936f5ab086d15afbe021001a16b4aa2180008d999343c8a461685ad2a87d001f1d146100228,
0x8e9c708a4090d0d6b1c38de3c40c816fb4e48d2080a16775e6701fe0847f0b633a01b06baf61f62a,
0x8e9c790d0d08c867fa16626e5d11ddd60910021a9850314e6a218007a07f8e87f0005d75e148661e,
0x2d85b35046a1aa52c845ba8e200160461b5350002adde8c0d100258930f92d80042688418ab25c00,
0x8082e0b5dd9b52925cef10df8929bc435f354c9e388e7752308e49412a4c388004f95d6d4e7001be,
0x584400909138a1a442611c9d24350771dbc3705b852ed0b5c692e020ba58244007fa1385a186243a,
0x392580c85ba9d4c3509d2ad655c9f8118948daa5574456d5f58fc91000ab806362ac006a6f88a96b,
0xa74d4003456bc918e2f690b4e0d472b3dfe85a186f1898082e0790d775e27cd29a026d25d5330cef,
0x8aaf84922e778e200202352009f289344ab491098d9187f6136d5a564e2a5d5a3388004211a78dbe,
0x38800245aea00e26cdaf541154922e751a57916ed3a3c2f491000e2859fe42c72802f69f2899ec40,
0xa00d48026e389a18d1788297f8162d64e137f9fd4e0e20010b351fe85a02350009f26e685755e062,
0x98a1e961c820400a00d48027c9b9a1c28aa58565c2de338462985385fe367f45284c52001b36bdad,
0xbdc25218860010d41dc76f0dc16e14bb42d71a4b8082e960d40021385a18206020b90d41dbc3705b,
0x779050016159462188008da9982e037e17f39c008f2abd3832350008691098472351d214e198e9c7,
0x6b2c5244e2149ae219fe84e182066d39c62686298b1a341612779727515046db5084007e205a22b2,
0x4355090da38b1e26868055dae20400b796e694620015046db5148000862589dba1fe33b25b0471b8,
0x18881245a384852750810022a8b0406851823670a960228513244006d5a567d8d8e6a9a99c775025,
0x14915686298be05234e28093c5ca8b750408c891001ff82a7e6554117e381c53c0010851a0c38800,
0xad09100081245b56959f5ad8daa6a671c8d04425436b490de275280541ae68e2c529a120400245a3,
0x20400791e1d3a3c4d1c378a3a4fc00ad63270c0c8eaa67883f436cf6f13e001a567d6eaa5d423411,
0x20400380db2d5757dda58e92171ca090c910004f205b36bc5224515685ad8a62fa008d4fe124fa05,
0x15400380b55d5f78ea42ac1c770da904643aac520974915855935dd154002070ac2c915fe2b5a1ed,
0x9f1116b94541de28eaac70da7aaeb430091001af68e2c8da8c685fd424560030ac2c555fe2b5a1ed,
0x695a74853ca9cc001c006cdad4fe802d4008c891a32966b67c64e0045c5f8e0271c65b244007fdfd,
0x896278cec99c5ba6c0260411c6e1ac33ac526c8115456149248d1a18a62f81411cd491750b55ad72,
0x84006b5657b57b214b1b3ed83ade61e11d6f81c00007c71694df19c5c1c08587782148605d22cdc,
0x64b500161595a57b546244006f9ce5d88100118529b5154006cdaf491486ba8064e197869e418db,
0x33625a980daa1c32f58d2440029e61981d606619490cb380007661385a18345e0490a7984cb9829f,
0x485463d0f4000918c1a1585a5485463d0910009168518419b56959f5add12d68d381e085295369d6,
0xd49e7b393732c13a34b53d00084e1976581412956b855534ac371694dc008cdb008421001a15d5a5,
0xd7a34b576613861d104de0b56ce29d106e9b06bc78702f65ada92d400245b33d230419e10858a,
0x6b9b0520e000021d48e0000b54911569537a34db851e03816b087522d400744e038000765de86137,
0x31c7840d8d702f771d3c001156d5a55add689dba750524b4ccd0d694b400a34d781d156d4e0a2635,
0x8cd3f001d6896276e9d44b90c754c71e103702f771dd06753e001b56956b75a2589dba7512e431d5,
0x7593e89dea7523a4b9c77564340c210030b4b70a4b400085e7084004b53cb78a87ee704b40010840,
0x75165149e78cdb0380008acd781e122d4000862e8c4d7084002d509381ed77a149f8dba793f0852d,
0x780a798017b381c64c1c00226b56cd6f0eb05c6943503981d290d2d000d781e3436dd685227779ba,
0xb14813d0216870ac2cb5381687b52d6e9d40712e7547840dc0bddc77423a65dea07000745d984e18,
0x6f9b08cd472d0d843d69749e276b4385a609e4a905cb19bec74b0ad2a8810023a901c7084006e1ac,
0x47c686ea2689ceb75c781c9c078214978197493042b476b807001bc742265d9bac65c28f91cc5ec8,
0x6b81c192efbe42e6c2339ec38070008527ed1c2c0700001e08272174211381a008a62d7201c08481,
0xb312875ca90027fa004050ad729c0047c686e82289a273add71e1038f872701be9791d748678e10a,
0x436f7749c095ca98611d9f8678e027070001e176724aa0031970b17bde601c9c005c64476ce19db0,
0x850a97490f7a1d78ce259c4358f0100440caa4a90026006625984371aec92a40090c1c6e1ac4b5ba,
0xb21ba205b86b0a92b5d298017b39b04a1e875ec9984640700043d3675ddf895690b42e16e4b2b400,
0x6eaed71dcc436f760023b5af6096193301c000a5721c28fa08405be4220680229071c76f1d089a3a,
0x9860075c1886528329b02ee33b06ce31871aae4c9e87a024639c0630001c8810e821c087e232be24,
0x1a1806e1ac70e378f1bed380eb0dda74a5f18c7685018096c9201e8109289c1b0b3914024630010b,
0x82007000aac67170722a8b463bfd088181c0020880a1687ca588caf89228439ba702ed71dcc436f7,
0x1a5dc94ec6700a9001c70890d204008ea4371c68001d276a5218c005a5793b01c000073a81c8420f,
0x8f00ca98870fe2d8803d78d040300085d132a9c2c67171a0632a50f7a1d777e14b26561ac63001ba,
0x89dd7429ae411e3842202a9bd2a40c0010d43dbc7a1d777e33896c99c5b00411c6e1acb16cf07c35,
0x78d0410625d2c75958410005d10419946b39543c8a40d03aa8aac650b1235ddc2104007680c6ea26,
0x323a0845a1a1c7205c38de3c6e1acd3841c5f195d8aa3ba10469e681a2d47458216ce01c001e1ef,
0xaa40c00001008030120e84726c9f280171358b1501f16c6078c6407000075a9678201c18e0484e19,
0x4a5863c05a0007f071863a25806415b26510945a001c26f923104001fc7514271070000b17703c0e,
0x8922839063002087bc4185c9c8121959e1b7980c78eab41032892286b85a429256c1a48cd7723070,
0xb1c1718c00689ae9ba84800a90022c689256c1399bdc51c4e421c00799e34a5046b92569139cb1c5,
0x343eaa27b0f03e0007117f3cb1caa002ff106177f98785a1e18ca9495b06922aa166f1c42c17e58
]

private def ch_3_2 : List Nat := [
0xf1fbabdcb35f1aa359e7b4ad000236667b9c1fbabda97c621608ad0025bcf257b3ac704823a9a4d,
0x8b26f6842b534aaa15c26f90e45f3a701dd801810f9c6732248a0adb1c1792c169366a664cc9ee70,
0xa98e0001d6172322d40060998610e12d00008e4d9aaa60564c04c12b38120010a495b02eda48ce2a,
0x39a303dc589349802ba55aab775cf42c6d0a53278214410772d0e0b74b508c129a83a3b0000941f,
0x45233cadc243a237992d001b064d256b9140021d9a9c23d0002b73e689ae2a62c8bd2890a6e709be,
0x4d9e643a663206300338405360032b7a5c26faba4c8004b423909b0692c79bc170582b92d2d000f4,
0x909c5d249e3c9513b00018e02859fe3b12d8a9a403928496a971628689ae03e6e8010b4ca33a0030,
0x6853200271b24508a01992c0aaa48e55da18b00f3527ca12004b4007990e441e07a6339c5b014228,
0xd0614808a14b47f10a289c1323504e03e2a8b024686bed149da51173c8600034764e2a801a3a1148,
0xd06832747f142712740089628714d44344e3044b156577ec4391d097589d001c21809e85e1a2a61d,
0x8c40689a13d270d15930e9a96089d700618a1c5352da138557ee47c11d4274001fc501867118400,
0x714d414a6e2fe000a50ba11e0851be718194111792c3017c1896cfc64cd0a3a32655ed4b4008aa2c,
0x46d5049da573dde609d698443430c734aeca3a0c17d5e348003cdd4620f3002128ca054c80089628,
0x7d9d6620600007f142783cc00521a18a52d1fc509c6789f5e0d042d351ad0f22442c721f64d4c8f3,
0x44d0e80a167749d039a3aa40faacd2689ae2a6299b9be8010b45de017c6a3ce258a12d7162e149e4,
0xf86f43a02859c209e852a83e001dd940272aa856f8417191780a000f83e00352a689d001b090860,
0x4210ba120278214709be41019439171de4b701c617c18b686a3f01234132655f6048008aa2c9bc2b,
0x8a9b008e42048003b0608cc7f896287150d0f9a4039a390852aa40faacd4275a12fe299ba000a029,
0x8aa6e4b06a0008e02aa91800089228391891fc50776874a47b0f80004a1f296232be28ce07f8cc0e,
0x3eab350299e829001b090b44b94830f9c5d61e6776506262506c1998860a1c42a184eaacd40a593,
0x862021061e1aa331fe258a0190a2500ac299bea903812001dd0a929aae58350710a27a0a0000ae6f,
0x2c3510427614864d13319135ccb41828000211a1ac70da08de3cd385a5a863049fe3a98784e16,
0x18c00410a7852190a56a59d86822043a2670a4007f829781101c9e6bdcad16829000af40608d3c29,
0x1bc0085c416faf7475c01a8008205a85d0844ef76fa06721c04763195c67b1c1704e55a7a004de8d,
0x18dfe59d86cbcf03bab90a00018d6a2bcaa1a86fbdcad7a5e644063000727a4fea15956f9c072120,
0x7150d47d28789ac70da08de3c6933e2ee2a8b34e9bda11c14d0a2160a4d40d0c59c0557ec4dabcd7,
0x866107bc8c4a5c0bded379463000295a967cbe0484e1978dda4110a6b863001fe61d894a5dd0a400,
0x76904429ae340003a96a8220484e107be3e6f91a81a2968925428f0769861bc0018cea5a96782204,
0x410630010d429e5cf9a26ba2cb5e6e68dac0c63c275401c5aba2a357fcec0016a59f2f81213865e3,
0x7810b1bc0018c6f341fe2718785989391dd3b1e27cd55796d76b0318de3c21cc369144459be6ba1e,
0x7fe8b2dc007886f495a48aa6f17e388eec71c4bb99b3c82217105c0bdcb721c00689ae9b90485200,
0x4421a1c9cfb4f3d3b0004350a7973e689ae8b22fb5e6e68dac8009d5010842dab809e085235109fb,
0x80a162b5e97991021c00a14ad6faf7475c02b400796d76b0318dcec7a6856f91d73dc0cf6d349c00,
0x700b7002b91a9be8220f2dc0044266438c82b4002dde221c6f495a449d1f6b1c3682378f34e1aa08,
0x68925d08c5406abd3c0d8233849c004351f4a1ac70da08de3c6922ad38bb9bcad2dcaa8205a85ef7,
0xd092c00238b1c2c05e552dc0021cb7796d76b0318de3c489278b22f6900e13b394d9018234f21c00,
0x44e068a5c28f9a24950a3b1ac70e3cd38bb794adbddc00a00047d22796d73b0318f1e949cec001a0,
0x6bdfb35e3618e00782ff81a31a35de21c005a96721463002337a028892280dc6321d6a59e0885d08,
0x9c2bb4c1e018800138557ec4d35c62a789018800142779c44b2b6670d02e9c04e03e2a8b1a1d1455,
0x8b6060d000188af781f7852189c4b4a054515862002068a62daa1a119f45b6daf05e6004e1905062,
0x6a461895828e5d60d800318fa6546200217421131046a6f9c8bdc727008789628350320d0625a863,
0x3487d8a9a3184000da701380f8aa2c6874555c556be717ec4d35f418d9be18ab9475c0776f7bd823,
0xd8000d2085aa0285836aacd48a0509de7112f410b4ad702f7bd9c2186234d8238a80e0d000799dd,
0x3502e8943e8b1a1d15af25ce77e1d68c0c48e644694360000e03ea90f800892280f8e40a5be30d23,
0xd0365a967cbd868205a8434f3baf7405c00fa2a474630d0007f89c3a98784e168626d7ce022d036,
0x2a50478c61001be71237168005aa08819083434f40436001ac70e378f34e7950d4a1e27a0e9a01ae,
0x1f5be70a3e21c002a68f7c1e9cdd5a57a78849e1764b3cd68b1f400965fe270ea61e16468e416a1e,
0x27cbda0410cd6b4b75f607d95a98d9445d195f4638d7d62d330bc00b62d3700ad0c02f8f02f000f1,
0x48007806f851e2210c821d170bca9a3c7d7c1f6cde120bc0070a3e695820bc370d4b28e23c9e05f,
0xd11f48916715e589228689ae8a62c8bcf39b9a313956500368006142d08822028582f406b883c5a,
0x7622589cc87550e0a0007210e6edc689028000121e17060cdf04800c6718c5321c8b23048286c339,
0x495148aaa9439c5689ae1bda32b66e558770c23c801c3a3c217c07dcddf68482f0002885e1a8220f,
0x381a26ba2c026aa9ba4b068340021786a085ab2b83e1d8ce02d06169c5d8896276c050041d5ce528,
0x1bb79a247151f6b1c38f34e0d80089adc75510781d87a61489633b26716c02614010ce525bd2a9,
0x6c061780349c6021410849600689ae9b8340016a8210881a298b5a218d16475ac70e3c6e435b3c61,
0x91a90ac2cac58292c4e118551f4006c0854591d6b1c38f1b90d6cf184000d910439d87a6258cdbd,
0x4884e184003142b0b1221564b6b017b5ec750a707ec46abd826a4840012545b457a1c38f1a390a6f,
0x71628b5c3121c000a02f0d10187e08420eb89a068a62d6eda2684618cc7d6926f212388f02470eb1,
0x5ab4f8209f001d37c24c668467ae3027c00b72f224edd382198116a7f8ea929d324c0070c2147de5,
0x502ab6ac6d8d6057fd912227f78d01d3c88001a4cf92c3162c42aab684bb0353aaa5a56089f3a901,
0x8834f6f5010fa2a8b26f689a11f4841f4000851f489e57a34e27f39495a26ba598a62c9b9a30f89d,
0x4124c352240564e2cc000fa2a9bc2b0b2167f96a822049961b6f4d689a4f94415210003a96a82210,
0x2ce045a9fe1c64a9b4b49304b4350a716281fcb400017b3a41879040662735015970b40021386427,
0x352284947f2d0005a9fe9b40b93009b38c60666c8781589a4134000896f41fcc60022a8b26f6882b,
0x5624bcdc5318008cc878de3c221ac680b4348008216a7fa02858d0000b46900eaa4d081219411ae,
0x6844bd152a128cb3bd953640031a2a8b11464da21fe28459ac70cd431800039cdaa64c024c60666c,
0x8f1c30851f459c5796286ba800c437b60df000351ecc6a01ae459ac70ed835224970150f2298b64c,
0x70da08de3c2107b0fa2a8b1b0689a1d15af25ccb3bd95310c246230549a57518237c00349b0ce4d9,
0x33cf2b2551525e581868aa0e0034e30016abfdfe61cf584e16861e374e6d4a4df0ba287142a47e49,
0x70d224584e8bda23a4000fa2a8b08568916495ac70e37d38e379a10881bb899bd390004a51d2305e,
0x404e30012538e293ca0652488000e98cc878de3c230886b1a0d387d74de6211291f4006c3393923c,
0x7d164940e819aca98e046b4e368683c953794da001294748c8cdb0459ac70e378f34e220880034f,
0x21c008de3c368d26c0858aa2d459256b34e352280f07f1424e9dc0b348002305e8cec96c0858aa2d,
0x1f4e378dd3411ae21e378f09f6b1a0d39e6220d218400085224589f6c2337a09f001c3459b08cc87,
0x865be812171f4002162a8b5a303a06522a94211a68604865be224daa408e1f40058c61340df81219,
0x3bd95310c246230549a575182348000bc340d00087cea0a09f002081f5e68422098c7d0007d47488,
0x6c0354947d5a89f7983461dfe78dd384e16861299b47b3643e0ba2a8b228685c50ab45925af25ccb,
0x340d9812192308884220105bdb7088001e678dd3220842d0880016abfd873d5e374d29210b436400,
0x138557ec4dabc6235c55001133ae1770adc3480034a33220280bc3487d016f83e8aab92906722000,
0x691251fe258a1d8714d49a25d435041dc550022a9bc5f09ec796c1704e4c188000f9428aa2c9c1a1,
0x86b41762251fc509c4d9002331546286a85762256907f49462001be475d570224b69c51880015462,
0xf9cd93060001be10523b71bd348000a0d28220285a1f189b00d52536663439d570224b69c518800,
0x7164c43477368006c125180c67a0421a242a1b44b944e20cc600287142250664f02860aa5576862c,
0x61dfe74e13858f54a4d2590c68cc842d0da1fd25429a44e4bb9bdc58924c1c65c05462002258a019,
0xda1fd28559e51a0e0b741993e4c0600ba9a7d0504fa0582611a57fee42200022167188d03a89c,
0x796281a242382dd2d27d01ace052a608cb54c98479dff8d4060004fa0582611a57ff0091235790b4,
0x4408b002253cd28b75e538068220008cc9d2200622cb48d6128d1e701800815ff644b400128559c5,
0x1a0304410e2840600164811875a830001d8869d359104018190c24c018008420f8209d001d5761d3,
0x8b26e68c3e03aab1b40634a089656a4da0042de076214220060009d01a2589c88864f375528b75e5,
0x1b42f78c88001672a46d00062481be6e6d9188006f5c2b7062001ac70da08de3cd3862cf9a26ba29,
0x8b34e9beab1fda10343b0ad0a5353aa98bb694ad609d324e4c05815b1e4e8116a0a45f24c006b904,
0x892281889d75493852190c0344416778006001bb18862001d51888821d16d0a378f1b0690c58ce2a,
0x17e3865871048000040200c0483a11c9b27ca00501f086c56c5bdc704b16c50610182147d22715e5,
0x489ec6e8221a6277621a4a5640d1166c1a48aad01616a04861001ae1b50478c34001b06922a9bcd8,
0x43553788c38e1049b462685ad8a62c39da3149057521204800d15af6a71239f0f34711188000851f,
0xc44c35770f675d4694c28fc6200148149a16b629750e7849051a400049257a0dc2b1d78ce27659ba,
0x789049b4626c233b5de87955504800495e877dd78ce276e86968daf8b31239da118897346383bdf8,
0x89f4b6e92918e2a8b5a3520524c9d4048008ced77a08c795551a4007f89c61e1385a184a41244959,
0x4106d0009c8116786de3031042ceab352285dc33691251f47f8cc690023a7b0125a9671a5b0495d7,
0x9b4d48904b9724c05460002332107f1b4a9001b0690bb8aace2124c05c93001254e47d00228368d4,
0x888121e3cd38695a9fe61e16861291f4932a4600ba2575c6890b4427b58048001b47f181e31ed04,
0x68d45cd44f5619d3f412001a43322a0d000220870bcd98f125d39b069233a14550bc00341d30d012,
0x85d1043a087622589d6ad061d861ba8090d0be3a7b1e2659041bc344947f372339c410aa5576862c,
0x89dd8868d03d56a59e04798f7b18660bc00185ac681b8b1412852190c217442087816a0480004828,
0x20808a980800067290610022a8b5a31545289a27b34f70f060001ba75052148008b9321540075626,
0x20614a5d8d2c600022a8b5a468e06ce455468080851f6ea272d5d755808001b814a2689c60b5418,
0xc83c9706d001c30c6338e9af77d902ac690005284a2e7e1a16b62fa61fb19800272048656778d04,
0x8c0d78c46d70c698eac57b1df54c96b39af2c98c641a56a63838601bef2c654c21a4008f2abcb100,
0x8c0d7678ef25dafb1e6f17c69001eb7515d1b4004a06668e2c684697add4575f33b86890b441a400,
0x35e3ab11c38f0c22672c655093bc6f0022589c2d0b9ba9290d47db81a5a4330f08b153684961b62e,
0x47db81bdeb75954752d525920d606f0006f8ba12685ad8bdf87ee981bc0068e2c689a11f63075c5d,
0x8ba126b5f87ee981a400689a14950a534cc3445c64482001eb7595476d906b54d491a28b1a31ec00,
0x9ba0021c00d360c44690264495587b001e34126d1a41993c181bdba08a498e9dc75c7b20a2c8bda3,
0x265ba3c248924922080075c5d8e821b124770e378f0c269644220006862c691a3849fb1eea26b69c,
0x8b1a26854d425d7174cb8e8216799170e3c39a932480021e2e8c1a38b0d77eda222125534821f50a,
0x29c9ba00248000664f060827add6551d4892490a9db930928d1247eda1a89ada726e80082001a3,
0x3b8f01a242d10b3000938b8521b4f02a4006862c6912814a127ec926b6a28320aa4190141df8e893,
0x20a2589c2d6ea4a4351f2a5a38b1a12cd53258b5b1c3a6bd9c25cef1a40017da99bd8c6bcb5001f3,
0x55234491db8168e024006e85247c82002388eee90f80e73435aa64cbac19024e0b30090013f1a686,
0x8ce8f0e99319860000d074c605a9877fa1385a184a5641a62a8b5a468f39155eb0245f20a27925d6,
0x4a22e686291553f1a4608e2e90d43a64eeb198a1a0ec9cac600011d544f21a40017c9e9faeb80037,
0x4b8c232d952a400181a48aa2c4fda18b9247add41b5524b9ec31dd91a195284dbb268b2286000082,
0x9d128140d200239911a5330008ea4891dc38de3c309a5910c60006d2a63c7b1c38e8a9001eb75152,
0x74a4f34a388f0b570d516583402400349960d1512d496b32c728435bacd2001c38dccc1364c09cbb,
0x48090a2174410e821d8896275aa1dd0614861ba8090d47c6068e2a8b13f686702a6307ec46319ec,
0x3be3f424bd180000496a86e048197784ca8530a3361910bc00395fe84f100d19104800c6717c502f,
0x2388f1a970d9ac3e3963cdd0a163340606ea2775d254282f180004342f4a1d78962775553544f8,
0x3500034a392a64470d940d0d884d4c7fa067e96a3480030a3f2a59ac3cdd0bd6334800695a98eca9,
0x425e39dc7f1f98c180003498f70cbb8dccc312ab9300d11aa9348000a17a348d20010d429ba89dd7,
0x180d4748d2495d7896276e9d554d5130d8f70c508dccc310c28fd522a49466a4c374fa12cba58e17,
0x35e311802147d224593a7b0d46e82289cd82a58f761d76519ac3c2853cdd04a065a812001a0319ec,
0x322251600089a27b55d802a91cb0585a858000dd7e95c1800066b0f0bc2f0021268e2a8b1a268630,
0x348005a99561cf57fa168620b4a497211af2100037860180008220d6547e000586e9d554cc34a5d8,
0x16e27651916e9d50547054d51944d63640063c2247da070e3caa40daacc41fa1774de32109c0321b,
0xd98e23c6a58d089c347cd9000d95a9873d72c4a4d90009c812065de138661b530272a02c93019,
0x75c54896272f4c76e9d554d511f0c84f5641d13f411919c276370ce532c2818235aaeb7fa131882f,
0x84e195702782e4c4301989c940bc0061cf5cb129188008e23c091a96682f82f3949516426a470e3a,
0x310623407e0a02f0021774de33b91a8196a21062188003482874d7a78cd90bcc4308625aa0481977,
0xe9049c545ac84fa3d9583062001a38aa2c689a18c0d77ee31181630bdec8e821681c38f2a9036ab,
0xa620b7e27d211ec3b8213200063d600888e4a084002085e9fc5a82886a1dd061486163761e989633,
0x36400321e358cdd379f92127d320003221561dfe5926d4fd047e1ada60c80020481a194693f411ad,
0xf84e8f07929dad36a7dac9f88ced7a614229c0023811c0cda000dd379f95827d239564a04889dba,
0x7b1fe0856a3ba064682f002190c030001adaca33a61e910964108006695e581a711ea3695463e64c,
0x1ede329c120002f8b9a18a62c8bc55815a47ef3918a1774cc83656378c304fd046b69882df829e6d,
0xcfed50bc000482f2050d8e9ba89a277b0d47618fcf9a28a62c8be1ace5a37edd35ea2e3645581563,
0x68524521d689dba7550d47c6d3b8f0474620022c8bda420a27758195584975e7d8e82170e3c6e00f,
0xb3f4e855e661dfe8611d0ba251bc6f0004713a4caacba1e98e29c0018a2c8bc2f690303647b001a2,
0x67ca94113f669ec8e8211a022205c38f1b83b9232c4a7aa6709d80daac2c3166f909af08d8c6b0e4,
0x3102c9bdaf1ec586549c5dc7b001ec909a96398c3a07b0007b68e2a8b1a268460529064614b58c30,
0x23a7b19a63da92a6384e8586e0a70033949516aa5b80347b8e9ec75e276e9d51b47b001c38f2ab,
0x1ed2caa40d29c222051f6e1c38f2ab0b26f0d5af6c2fe798583b8f047458000581b62634845c1858,
0x2c40c909a91ede6474c32598eb54c27515203000d3afe6b07b000f02ed1d930f55aa1b0300c00270,
0x7546d0300089ed5761d62554d57c4925a91258007546d29c007b23a08422205a06e1c38f0ee48d1a,
0x628b02f6916420a2776058001a38aa2c35da26846058c304113f1604693c0c668a94e9b8259ba,
0x851ba47ca7680de7b1638e868cadc38dec99c4e004009001d35e85868e2c689a11816378c6f0300c,
0xb24b2286c8160007883a8cee90dc9eb201200104a0c6603000024127ac0c85e1a821d88962785741,
0x8c25b3030002189282d1bc0085d2f821d2857418524f8093f11a70188008aa2d155a315400cae33,
0xb2062001a38b1a2684608c0d78c46274d7a0c24f4fc190541711a25a19e34106f7f96a812510f6c8,
0x8692f4398f821fc1621587741850124fc0c0240074d7a93c6f364157f96a59c638ce042903794423,
0xee3ca980e04800025c76f2268e9ba755ec1b4550c22e849a18b22f691fb4a151471d7894620a217,
0x40620026f2a827160000e8a6a145f8e0272a830001a4ce5284700c6e03a8cc7f0dee9b22cf08c31,
0xa2c4604800cd73452a4f11c9e002859bc5f258008e23b69462a1458188006c035632c8262c99c4e0,
0x1e812001a26849e1880004a2c689a18b948491157d92c758304106227a749c437d4ac8a841b7664b,
0x6909e00012cae339c5930eb35045451204fb242618a298b1a44705219a2e84ab4a3e0569e0c656a7,
0x29c0004a250664f278a16922c6862e491d6048004a11c149d78ba3a684819f44428400188498b128,
0x68e2c689a12aa4f29cc8cae339c4566bc8da2d068c137048000c2833200011847528aa000431112a,
0x8cdff2487f640983640085e1a82202859e08521d048120022a155a468dd4540d20013f9c1fc1e012,
0x85e0478e13865044fdada620b7f5607c1f76413d77cd9000125e9877fa13861649b67277d3f78c3a,
0x12625ba47f1480078c4241042002155d20885e0478c4286504368009f44923a251423a366155d208,
0x8ba12686298bdfb814d97e0da049877fa135e9f9590784fc42249ad19aa20ea338320aa2926a405f,
0x81187854dd000a77e64f1bc78054aa7fa86aa61504204d2e514f6910b4d6950d9001a468d2847052,
0x390002354d1248e89507141d28e8df002339dc626bcde746307ec8d8d862001064248d3780086564,
0x96090001d18bb1a2420646926214d6b1e5119c3c5c2d730e3c1e49000234424d77463181926538ef,
0x390009d8aa93e62189e9241068c1d1240007ece436c904aa9e74a068e8214692671dc38f08930c4e,
0xa793c19894d93640061e155d20478d04240a77e64f1e019d2ce60021704a08854120033968342,
0x4ec717c96499fa0480039c2904c5fb1ce8001e34126d7fa15810902400093c6f2a9fe9d97478ce7,
0x68d4804c00899ba348528b1a2684e40497a3753f398d92416d5d1fe272139b43a298e8896282ba4f,
0xb1c710b01796052001a268413240008aa2c2983a1485f8e2c71c42c05e581480049a857e852001a4,
0xb1c0e19416a9898001877fa1385a6d78d6d149a32402f9c8558ba12801ff0ea33498be2628a17e38,
0x1e1701444c0001802aa602800214981e1701323c1e6d77983c3de5189cd66eb5847c4c000678e23b,
0x1f2d8bf9ac1e8001e1707e91a499e933e7702a251440a001a424229ce67d8191a1312633c0a8974b,
0x9dde949a917e80a000491214d1f00089627d2dba4f5264a50d47c2e2c2581eaab70e3a74a4c2e523,
0x1e40019e388eec72dc2705a589325130d23196a6036ab1e6d70f33b74506a790936c650000a1e87c,
0x53e3a1d4dc1fd916408a02000061d6170998ba307ec889214f429f32c00049109538ef2b80075b1a,
0x213f9d84c8b1a2684e42a80a216339bde94f4651e1fa468ae344b0896270b9ba2d90d47cee74889,
0x16cacaa591114db54a307504c0009c8106721613b1c989be2c05c650280014a155d21b8121378d04,
0x2d8aa119a28b23068c2f1300078d0402a157fa16940d10b9dd2d9551333e68a2c199a313000224aa,
0xa6182d82e228002aaa911552750948c0850033e68a2c68e2e208520011a498ee13174a19fe8582e,
0x9c28678d040291a81a157f829802183442ea4a4c961f8128bc8e2396a40a0008a8540a1e80a001fe,
0x8100a0004d139942b000360dc4a09800206855fe0a60085a183442ea4a4c9604a2f2388e5a912800,
0x194000a6155d21b78c7a4104a0022ec6a3036c0a7ec4a46889260ac2da4c96029a08b98f21509e13,
0x4e2c2140a7504a195877fa16861892cc2d130d177600a495d7c80a002155d0638117784de319504,
0x2da8678c976be6f17c2c8e013001f83bc889210a495f30d19e04c00896276e8d24351f4fc4468052,
0x5d21ba0a06232332a11a6bccfb08a9c3d8cc4311c480a0006561dfe2721385a1834413a4a00468b0,
0xa45041247a128008ce366bc130000a0641875a81170991e4558ba304fda38b1a2390a704e9161e15,
0x1946319c17b1c4c0004c855741288c064aa89691aa4101280061c29896911244c002155d21b231e3,
0x85a1832c5c1962575c5d8e821678812cc0a0002e1fc8a960b58e12330c650001989dba2145c00215,
0x21e2589dad6ea9847d280ea3324c7f0200002924425a38aa2c10df8688e453413128ef131fe27213,
0x7fe84a2dad028005e8dd021f91e00a686298b22f691a30be12155fb815f84fcda109877fa1386092,
0x89d226e80c030000e9936b68ba61fd10800cac371fc0cbaefe0eae908c0a9fa9b17ddd1a40c00200,
0x6500c001a468c908a62f0be127f0558b9fb1e13f10a33cac0a9cc0c55928122276e80a0004923a25,
0x3ed1f45db826ec5128007ee30529067e203764c8a2de98cdaf9c5484907cc948e894d84284f6446c,
0x8e04c00230529064618176600a2dab1288e9c72b62896a14588e04a0014d495d67d9e789ec9571ba,
0x454db31c3469637651c3160002d4958eecc3805d0004975e748e85f8e08112c7195c5800096a1458,
0x8eecc3805d002345211536cc70d1a58dd9470c5d00058896271fc376e98cc1aeb4351f1145d8d148,
0x8de57930c913628330c175869491096c0a32899016000896271fc376e98cc1aeb4351f1145d6a495,
0xa867428d904dca28b808002339c48dcd45617400cacc829c4c628581744975e748e8210888170c4b,
0x82215d061d852188080a8aa2c4fda2686703905c7f0780304a1772b160301314d4950a4518a3f88d,
0x6e11f465c726194024000040200c0483a11c9b27ca00501f086c70901b0bc309d024126f00885e1a,
0x22e49115d49d68962736dba750d25433e025a5c3d8c6c312abdfb9c201c4311024008dcbd0c6c5,
0x779a58de3b64031092c5a91b81182147ddf6f10a93dd2024008b22f691fb84a3475a276e9d45400a,
0x439f9078006f9c27012004800aa6700342e07aaba90bd6958d71dc347c0c00352abc406c0098518c,
0x548c70c2378f9c32818d0c0006958dc11c38f0351eeeb0481e6ec785c16d7f34f798300018540c78,
0x129a56318d6adc38f035baecf38045128008de3e70ca06344a002148643a03046cd67729e4f6f11f,
0x36c26129c76f23a0318d651a5362a441c4674a4f0240013cc79c50c031d111a4f0300047d526e0c7,
0x549b870e3c11426631b06b233b3c3709800d49ab8cecf0d4260023ba90240300002633b24406c030,
0x896276e9d4025fb81ea9031a5c3c26634c75490c6f1d14de4fc4015644d835507944340240071d1f,
0x6ae7864e19b16cf124100fec9a981f0c0000dc7fb3d8c6ac0a0000a689a12422a391488b924455d6,
0x5d05c001354220c160007f1f982535130006edc65c04a00214865df0e993c46b2a626d7f446001ad,
0x8e9d7b244607ea60427d9c6787e0660b43a84e510564f92c2e1305c822025a830000e3161fe78dd3,
0x686298b22f691504a11c751b884a050c1a7696a30c000c3c0a8cc400c18cc49acb16cf0d43f8f1c3,
0x49106751d15424f6933e8b0aaaa40c0341069426634bd8f2ab11a70100388cc260002e0b27411800,
0x896280c1a18b22f691504a11c751d78ea4270e378f0246940fad2ab2fc260022e491d60c0000c22e,
0xad6ed0397c69002258a09e75ca18e86890a4f71dc38f0230540faacfc9b8330c87b1940067c26,
0x75ca19f63a1a24293c6f7e00b71c8170c23066148644caaea61d4ca2d26e0cc7b0c8697fa045a833,
0x652b532879000370d6331a40071c509f5f802c4c938712b4696eef71e1c002c007fa045a8710009e,
0x865df1e4397f5f89d5906b487001fc824e2581ce1e8004d0588216a808790c633100421e400aacc0,
0x7f5ad63190281df51487002ab302b521dc71400b1ec329ba783f03b8642364ee902c008e99433a14,
0xe0096a3a99a733b0f6471021c0093c6f054471e80b70c315ce338e887866510940b0007964c3a,
0x829954e0761d8001003aaca989c9fd220000ece021ea37fda79b98c6b43b002c95cc3baaeb53003b,
0x204229fc7e6099f546239ce5808a000d01c56a38d891bd87775d39b1030566222800162087f16a,
0x77d0d41d91640d36b6a69d4390e400160e24211310dce831c870a7d21084001fc1e858238439f48c,
0x1a6cfb21ac0ee148642d2280b230848216a80a1692c470e5341e4441427d02c0010dfd9f4508e9d2,
0x40d8f724430023eb20378cec9100428641f946a60541092e710b43900023b20370fe330cc0003833,
0x9b5fd23810a987977e1407c878f87900190645ae329071e4000dc31b3c4700040108420026a3d1c8,
0x132b20b45c92e088096a170008f83907ea60427d9e1f8132b2172088096a0e40064c3a6b6b2a627d,
0xb8e23c70e3a75c3311e33b24401e613866510564f748391708e0413421dfd02c009f6719e1f8,
0x4851b686298b22f751a484b394a11c815b81940b0f8118e23c0cc478ce710b42e8584292e510540b,
0x12dc38f24c03c39002272641455acd75e3a0842270dac8f100050000541989c26002266e8d209915,
0xf627b25ba0950d1a2eb78842002a69443c098146e90d47d28110398e9d778ac96301f69ea305000,
0x75c198e8391e40064c3aac865002272655675e3a084816e044b543905c5c002786b6b20ea1905018,
0x1508aa9a513383c2d26e1080005823096cc2280005c1594423096cc21c008ea420e4230565121000,
0x7582f0027d7e111114420bc8289c5c266a010800154420dc5c6e90d47d281107fbaefe196191e484,
0x3ea6936ab328c064476810d05a8e3105dd078490004912156120007e05c44455000550bc8289ea0,
0x7741e170001227d7e04c155116e8a1114994351f4a0798521975c2d8e868909c31d4398de3c08c15,
0x301912d26e6b43c6324d69c6ea9f020f83e001c31d4398de3c6441503e4daacc01da043416a38c41,
0x444371fc45baefeba42408ea63283e1d45c644741ba0881058130005aa0a6559e7306e0023a65054,
0x9b9ad0f4888cec71fc23bac3d001912d26e6b4888cc371feebbfae9090230f83e001f81304419633,
0x1e8e23adbe1e06e001fe7cf4d66c6e00208812064205c00233b1c7f08eeb160000dc3f8cc3f001ff,
0x8e8540f8caa98160f43f1604064c3a6b6989b590a2f126b311b170f6945c1b9fc8096a0f40038c6e
]

private def ch_3_3 : List Nat := [
0x1607f78842a00669b4116b68bc4a98c470f6946e821fc8096a16000852190b44c9f4100448e14158,
0x70c75072378f2189f4426940e03c6c111210ee4cb3817038006449833958116a60588a0fe3e1a2eb,
0xbfaeb0f08a944420023a1a0509f6731102d130840ec001523a140759cc1c00058c4054c3e3a1a050,
0xbf8140008a0feeb130001984c788142283fbac1400014944370f2fe050009f4429ce330b44c0dc7f,
0x7d94b24c00dea7bf8240f2e99443a038000b4149c9fda61e2631a7a8c4ca98ce07c3eb26510dc3c,
0x6e8824351f541286e03d4fc0e7fe6e6b41c0ec42040112385056014861fda61e26304c69ea6a8cce,
0x47d4a114c73601480c59866a63340e001916531070e37c3da505000686298b22f815a4ce42f12627,
0x8f80e001c313a3c930bb07000694a08dec55cc140000e8b924455060c2277519f4ddba20852548d2,
0xc80f0000e84a3475a276e8827510d47da4cf92c8b11b549b86844531d062154aaa5d10718d69414,
0x445f80500055a3475e058e8689082f0888170e3c08c551100f20839212ab19417056ce3f1ac9b900,
0xc21b1c2406c2f0c0200902dbc03a258a030686298b22f690489f414559d7085b803c09001d626612,
0x2540e0004b02e6d7646c09f119bdaf6331202c00784776300b00001008030120e84726c9f2801407,
0xc46497641c002339bece05e4c139420b270050006bdabb3b4e255e45480f001acc4b4e6bde4b3952,
0x70e3c6e00b03d8c6b312d38141001cb55d4215529304513aa903c0005c9593152139d4892701cc2a,
0x6a423afb04bbaa60481f8644aa7d851702040e6b050008c1064614a759d12a54dc3dd78e82108881,
0x781c69a0140004a6147840dfc4392020c1e002138583a0aa6d40ad60484a0781c0007f6c22890824,
0x6a704630126ac1ec0012001af0518c695a9c0242071d9640709d075078416f9c2821fc342ba4816a,
0x9241e003106441c001d4215521149530aa97ec1304812000bb909a9c3c0b050009304e052ceb1dac,
0x5c1c96f55908000909a9c3f10c440e4018c7900e001910730f6a6421c26f0d5af6c30607c00765db,
0x5350975dd11a01404a24b54172564c548c40780e3145707c2a1f8201040e001c8731c654c2a0007e,
0xbdd23469d7749c06f5fa81925aed6a2ee571f5870480008170314606f58558e200d9e640012001d6,
0xaae0d6ec4685913955fe03800330c6311d774925534bb26a4c05c007eea9036ab3107e048416f868,
0x7693f6bdb09c19080412000222051f6e1c38de3c03a3105dfb04aa9721cc0aa248a0450355f54c85,
0x7cdfa570200015f4c5f307c00721c448d203d9c68a1312f4d04edfa07800635946a4570d213866c7,
0x80120025848dbd0c0000b20d960eb0bc0007d2b6f5fa81a585aa020b00085a7009c409bc22000d0,
0x3d8fe4402f000d0081fa3e8fe49822001fbaa40c03412312ab930ba4301e404220bdf363dbe0c20d,
0x3c55953cd87ea060716a658e50480082032340227f21faa41e036ab078000bd310c8006f5030c000,
0x5658f361be6580c81206865fb2c23f3c41e000128fca9c3e39c14c4930ba4303007a2048d1307df3,
0x1e980eb07800079c86f4308fa585c04d6f91a7ea06aed6a7cdfe84d960d01e0022048df37115f,
0x806167f435001c86f43029570c15fb83432cc99280432002029c13f852197803444072679cfbdc32,
0x2f5c69a02f0001f57dc973d1f73835701701e1c68a1fa2f53b0d400bb6f77182310e570d0b80723f,
0x295fa711173e8f057c0e000324382f0d6232be2806214864740d01c060000bcfe5491e431ba890b8,
0x1c87315f03c006f00f35c0e8e9d735125535d27589926a3104a388f1a9c3d8d07a08060223421f,
0x8f1fbaa40daacc404a0d824411e08bd3e1faeeb181889090c5908120000f1f995106065c15c72412,
0x54d293e01e002048641993dd21a0415c1c96ec5e54d293e01800152750948c64f74a3a1a0c670e37,
0x880070e378f0c2062081fa1f05dd67c909060000621f079706f84148ef73e1c047418001c96edd8,
0x73153571bb7e8d01e0410bc00656088109c864415c18e181bb179a959d292902f001d77494d93c9a,
0xbc18721cc0aa2854c696ec7b0c8d0834fa3d9fa05f0045dd63b509048001074f5b5e60c8000bdc8,
0x75caa0645b852198e868030cb70e3c070c27642f1be4a82c1dbb812000d7048228e86870e378f0c2,
0x1be280a8af656570781c001d743d4d089d68c0180010d47c128c1064614a759d4744a95355293f0f,
0x75c80a25f0500087e570781d0023041918529d6751d1050a954a4fc3cc20645b864cba7c1c171d9,
0x1d75909050140023105e0d8244144d081e1c8819bb87d107601d001d47441454a4f06619a7c5c,
0x76280a9951fa064200e000469c0400e23307400759d442552744c293c198669f171957202897c19,
0x25a38aa2c689a13907c03a266e8188e8211a1c7205c38de3c0481c35c140663105dfbaa40daacc4,
0x8e8c670dfbaaea9034140020881908048000040200c0483a11c9b27ca00501f086c70901b0bc3008,
0x8dcc2114ccaa5fb03c006561f308c454894051d293e4c2e90907c2c8584f6f427987329d1e005c00,
0x439c603dd2318147eea90741003c0097e6103eed700785b72e144808ce029c5af648ab03c0070c0f,
0x8dda5c0012002c897dd27463a4adcc7e99e1e053865c09a823096d6048008c0d78c41205dc80a113,
0x65419001c96ed5d0600040c68b21d22166005c007202844d0e821c604845aa5fb7f078702edc11c3,
0x1e16a702028581c6541271981bb6007315c0480035c5941a6a32c1c002c840d1397e087450635c12,
0x751523081806445256a9049c840c175c068bdeeb821c01c9ac2955d7dece495b003c0044d0e821fc,
0xb6144fc1e000a96ad8c070005719e7e89816e145a82d80a4b06400721d07098f048004351f6e00f,
0x35c193fd0b7e8785a9c080aed71995308ba96c1e2a48f02a331003a9c06203c0047a3f251fb92e70,
0x7e42d0ae1495a744fc519c21f37ce70640003dc76f23ab201244d0e821bb97ca77490f4a90774630,
0x7aa9030100341daac1f8084148d707101900192950a80b67407c002aa62341fc07800859fe5aa54,
0x66088120686487571c940e6207c00065032941874c9493c190001918018340948824f74c1900019,
0x8819419d11bdfe9502d0ae740600035c190640048c417117009400822048666221c220023035e31,
0x7800341fc064008c1064614a751d12a552c3cc21158daa40b13a4c02c00b201f7501840c1eaa410,
0x88005495f750ee48cd0065faaa5170401d051d27ce4c87cbc07c0030845656a906523713588dc32,
0x38e58799c8d61200a8000444609c00bfc1e72195960c40780048c1fd601e8f9e66f96d07800615bb,
0x2cd70882aaa4101141d549d48c4140b01e07c202940f00208818e3571f30b0000641e2717495427,
0x941e000d0064607eaa9030100341daac1845dbe71170064003e8ef418180000f061bc2150d47c7b,
0x9400078aa961c848e62169bc5b51f1ef587981f002a90300daac1eb21bc21658721c448c1e00103,
0x1bc08822002a907410074008de3b70da963425000e307c6074c256f02207c00b224f1bc7186487,
0x8e8218c01471c140001d2a81109e4b0b42b9d01d0001907c1d2a81109e167fa5508a4b0b42b9d019,
0x2d0ae7407c002aa4f0510344e087f16a80a4b0b42b9d0df37a3074414001c96ec284bd017486d,
0xa10e63dc20a80071dc347c270010307a548081e002149c53f11e706e11f71c1244d0e809bb95021,
0xaa410036ab07c2109e3a0a90397c1e859d292e7043d2a41c404fe1977c5b9bccb2899103400725bb,
0x98660820fe8354d04c7fbac30438f6548c2114950958daa5a97f2cc1e16a3821419013002c807414,
0x44d0e8220d3d95211495aa5fc1e16a702f7c11a9386ccb1ef6280e0851af6c14d64075050008e9d2,
0x689a13900e896276e86903c19035bc214224351f02c1370e37051c840c175c2f73e9be7011d02c00,
0x85a6f9d1b013d251587f034000040200c0483a11c9b27ca00501f086c70901b0bc3008025a38aa2c,
0x8602e03c000602004c001ca600356a5d1fa7f1e98cea96bcb21158cba9f08255c03c00808b517de0,
0x78cb141013000637f85f84c6f298a79b413001bc2150dbddd27011d19ca503c139611a7e96a7fa16,
0x244d78c68d751d94250c31c170016a5d0b164e199446b09a56962550b81400013ae4295a97481219,
0x4c148001719c5f2967e7807221af7659d004c001a91dae5d07758905d96219e09c45613c1700206,
0x8cec9101af631b04592504e08052025a9747e8b245c0f002702aa4f92dd20b5079c48e05000469fa,
0x9c6567a417001be48117702ed71a1f79ae87c15c3ea098c30475013001c840e3e5c1be03ec80cc37,
0x4804ac081888c3f0cc1608dbc47eeb6e1ac6c2ce04c00798170b65a9503f08dbcbaed847dac06000,
0x961be2a80c04c005d01348e20711706f80c2aa58954110b817044008216a7e9fcaa40c040135c1c4,
0x92c1b06a7e030006e2c56b0310705d460170002d7824b985bc7490d0580044d237fa16861c40b970,
0x28000ce4f11e339a8a71883a0500047d3a6f0bd93d4d4248f0500a028008f80caa8aa0581747dbc,
0x2144fe702a80a6e0146f10dbddd208e61035178027b6067e35c5d7ec1b0dc31c124db61d40f231,
0x3c1104e0880a167f90e028785b72e02800702ed2bddd031be0282d780169841574a4d434336f00a,
0x83a11c9b27ca00501f086c70901b0b0200968e2a8b1a2684e403a2589dba02e388f0246a4278e98d,
0x6ec220ccd00306f93c710565103000749d34374f8821f3a8128f98f59dbe1851d030000040200c04,
0xc0483a11c9f2801407c21b1c2406c2c08025a38aa2c689a103a2589dba02e388f0278e80a181c9,
0x8e80a181c96ec22031100a02a4be3e63ec8749be0de3393d1d2a86718ea927de0042710040000402,
0x1008030120e84727ca00501f086c70901b0b0200968e2a8b1a2684e403a2589dba02e388f027
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2, ch_3_3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1705 78 0x7000000000000da0000000002dffc0000000000dbf800020000020000000800800000000100100181111901091000900111118018019108010191111911110708072007c907c0040000000000000000000008000000000508080000008100008011118000844000008009851802500a0092400000000020000800000000000000044000041114442444400510000100044044444000011111001100388039009f083e0000000000000000000000000000000880088000880888800008008888800880088008008888884180480486008000008119109a59b000000446000000000088000a38b0000000000000003042800000002206080000000008088809a294010002000089008208008255555554502c829a28b7777737570208228a08666664666004105104133333333311111912cb04b0682cb26bac9a5fdddfc022222224925124965925925965965b6596eeeeeefeceee000000000000000000000000000800000000000000400000000000000000000a00020000000040000000000000000000000282a8a2c208a28a2b8a88a8120a35362337324575411575564404444432342220300544044400113510017130000000007a64604270c4044a724712026244404072440000725710437304000333100003ffffffebfcf43e7f59c70f
      ((Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 122, 0) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x5c9715bd2c000c632d2c5156f5c575000015ce338d1745d5395d000626274e6288a5753822a52a35,
0x55cb754aa5e1cc544fe88a1c59d998752187cae2b4f45107f66a36001715e56b52d7a514004b145,
0x3ccfe5ad695e8f300222871676661d4856587cae2b4f43cd446619a489942a11f670a43cc0050dab,
0x3d1441fcf666842665218dc0072dd52a8515e1cc544fe88a1c8761f2b8ad3d0f61fe360016f8d986,
0x4896e8e4b52d96822cd4369da26d574a1a022c00308c526e390019a48596488db5d89b5a0c98e000,
0x50dab056365b1775f5ad52caa7214a3f5cf8721d87cad8dd592b8b13f117460618e041665216619c,
0x31d3041f9044d4001775f5ad52d076c1530adb355d9e811e808e030e43b65cb1001754b0d53cd84,
0x351cb754aa5e1cc0ad516c0d4000d45a54e5f1ac0acd4001076c1790ad386cd03469574c1a1145dc,
0x5e8f3001076c0fe889530ad6459db377d576783c24594770ef1e4787e4f30018432cd76fc152c56c,
0x695fa0701a79a38001db0f6047708368410031f98d80025498691fb0a427799d5000c6354f35a56b,
0x8721d87cad104e15044d0f99a4859679522045766756805ded81927089e309c1a7de390002420da3,
0x875c687c252b441798e15a9410f99a7c1218e80075503468aa145ca8d9678e2040cc3d5595780d0d,
0x7d80c02920794cc4863b000158e5aa2a91a4e095261a48e9db0f59e8103108e038e40059d0e87042,
0x34a131e5307d80a481f0331218d8000941c68a3c00027069fb7dc2f21a08838124a422650d248879,
0x8e5a875503469d28da382a967811ca0cd5655e034361c4ce3c7996a8ec117792203da40be0804929,
0x6a9b640c514c1a3694c00859729236001788d97e311385a903469e64c1a3694aa071a86a8158d800,
0x541516d97e1453830103291974c8a6866030cc3b678a40013308619864008d82b541516a17e05538,
0x10529384ec1f4a6002030cd9e811dc0ed9409010131f543a1c10a1d48a1f2b441385411359d29800,
0x83888001a8055aa291782a9d4469382617e2993308e040cc3d559db3e21c8e9a410a1d0be1f820ad,
0x28007dc248108855d01864002a82346a042615722101750000a41c688e10016a06827339f721888,
0x401176df90c9a40300a000330f55676cf8870117780f489a40be0804929348797d80a481e533121,
0x871228761f2b479675985d96d02800511413787900133385e65a81a09cc4751ca864987480a679dc,
0x16b5397a52dbc50a362982b5e00a696030cd9e811dc0c5a40901e0400c7d5f659caa0ed9465d0e,
0x260003cc0a41db03f97988a1c0ad7859d994e1b34856540d57811dc8e010339f9480cc33ce52ec0a,
0x5c5834e08b0008b3516f0297160d38318d54d9a4261b05ad695e80a0002b0a57c7996909db37ec9e,
0x589831306c770a4000986c1794ec980016b5e9a85a415319756f14222d4e56daa6d8a45e0aa26000,
0x291693188b588c45a9e60a4e1691a580c3367a04771e407810031f60ec3965c98000fe5e53b41db3,
0x1e4d405ce50ce0308c21818e50019e8103b08e033940065197489985d99d5b4d40016f2602b5e17c,
0x2898610cb56962579bf054b15b0e5291b00ac0a0016956d7c0adac69d4e72dcc2a8fd8721d87cad,
0x5119a1fdab5094337ca4001d32612c2b8f43d91e25c98001076cd0355d34811dc09010045f526000,
0x665e159c7c045d3290005e0ac2616766521594a441db340d5767934696034c090338980012c2b8f4,
0x871404ea1d4698387cad261502912c2b9cf3d11e474612600041d034d1a580d300cd9e240ce23d65,
0x456214bd23494cc34521659995107a5d8ec598a4002228721d87cad2b8f44791d18461000fe5e622,
0x5f5ab056376b5592acd4370a7184002c6032919e0cca4001334d1152c400696030c490688d33bd30,
0x5ecdc50d6c5f5ab055ad2a8a73f61c3521d87cad8dd5918400184fc4321c8761f880ad2917b50d6c,
0x25dab668f650921664df1f1647947c00061541785f14a37d435b1ab055ad720aa1840073c614e89c,
0xc5a425e1c8761f2b47c18400888fc43073541787701e0400c7d8970021d880a43f0ae3d11e8dd44,
0x600dc0b0906d603054236b4a4000b1696034c033678d32407c0012c185724e8b16958580c3367a04,
0x65dab485421e5986699c2a0a4001031f17f5ed6c5f4a40cc7580d8016c2c6b5b50547c0019e8105e,
0x83e088752987cd239cad291ad2a8a7651c83512250877511ab77cd13d0412d55c7ccb5000150e193,
0x5c97b600dc80d535b17d54099690b567a047a07165c235b9ad340381960f1f0000f5560bde73ee1c,
0x8dad055ab508d239c008890c394005607934800350713696e64d216619a670a82d4001f13a2706a,
0x3cc004e09c1a9725fd7b602035556c5f5500b20f3961c8761f39c2f691fb26496368ec0019e810b5,
0x6ad42348b50013416c8a5fd7b6016c0b1ad6d4153d8000ce034d05b5c97f5ed575b1806b42c055b5,
0x3d9a580c730c490690978721d87cb520c5e5f4d05b88f65de80d861000da2d56e23d977a0366b415,
0x720aa18400054a46d60f0bda47ec99258da20c00678e780c73240b51f000185071f0ec40cf367a04,
0x2c47c000985bc61500bc5c97f5ed805682c5b15e5f55041d5d54cfb8721d87cad1f0330f5e720dad,
0xb0fd76c422c4006d4987702b0b1a829000040117d498001986699c2a0970016c5a57720c005013a,
0x6fa0350833678e28103b0f031689a4088a4054512c585539b6541787701e0400c7d8b10009877150,
0x11a74c51388005e17c7701e5a4100317b7d9402a91a2d4005bc833217b3052c5013a1f1a55b997,
0x538dc240e73b1eb88a1c5921d7821f0d8d2350b500010031f63b0000ecaa3f61c874d487d581e4e7,
0x5e9693217e4b14e501be469422982b5e1dc078aa3b0a6000b50ad50389405ed825a55e5dc1e6b1a7,
0x6d4a60013a1a97e609695dd7c0782b541a7508e73b1eb88a1c5921d7821f0d8d23506a001832d56b,
0x2b2d56b074a4290005e9a85a415321aa538b5000a63212c538a46a815290005a57a69c2c50ca6,
0x1a8003217e4b1406f91a508723ee1c874d487d581e4720017c791695a8c42d400291787701e3b0a4,
0x3f61c8761f348d404c2181872001a580c3367a040c5a41a9832903b65c392d42b540725a4a65e96b,
0x7c4a60019a7cd27290005583d3ee1c8761f348ad350138083679dd80f8de1fd9a7cd271e40008caa,
0x330cf4a07b599a039c008721e31c00348a6871953f44d2c0a43787f298000f8a41047f664c74848d,
0x87cd2298267ecec7ad5d3ee1c2b43e378a41fca6000c7874fd3ecac575c67adea02d96041217d920,
0x2b1c63002e1b9e81e40035122480d2330d187d4c875053f5272b1e87182e348000f03679dd8590e7,
0x761648b62e8be308c4fa4110a2cc6a001036d487689a33887967a04078a665197039f634a1c3f4fb,
0x20d2c37c72000b11a87c5c57e609455a5775e97c0b02b541ac69d4e50943370721e4996888740553,
0x1597b5bd6b469836a0aa538156a8a60008a179a580d1a07833678aa77031690ec1e4005445760d03,
0x67a040f05778cf923ca6000a65447260e045bc335ca031f072001785f16937d2c40c798103380c7c,
0x175a580d1a07833678ab77031690ec174000ad5169d835a56f615723042c1f16a5b99365e0359433,
0x4557b87c565bcad46983604aa6a94e1e417282063bc8702800650d44894436cf4584790007945533,
0x6252d6292b6399151d88028611a8bc27072509ab054a65e17c5a54a176040cd5680cfb871331f21d,
0x6a8490a5fb79827184004d0565ed6f5ad8370ca56e9aa5385d0000100803011705ce328ce345d139,
0x5bd6b6e5db6c4a0651671ea24174004c4618a227184001b8667e06a0014e4c97b5addb6c56729624,
0x124610006a36493185575205d4045d001835bd8461482269ce1840055d4841d697146182c5d32e35,
0x6420f060190dc2f6905d6dcfd0a5e609dfb1847243d48209836116f174005a56a5acc11c80076db1,
0x60d6f1d5845c8ab4b9c940d1141d6c4d1543060b83d6a4c82f691e6714251e4005290654956551e7,
0x280005599030c18118667646009db7280005ecc14b96a40d11799345520b83d320bda4714251f000,
0x76d674384928079001350be0f86d5429800685fb28111401065212c4bd907144b095de7987a180cd,
0x95e61840055d4857d075a55b715b73f425798271c9fb184610005d1e4ca55d4841d693807c5bd6b,
0x1254a32861001575454841c79001785f03d060191e46160d6f1d5845c8824fd0341d305a4d07156a,
0x2a8001842b1e5835bd8461572208340b17a40ddb4d13003d9465a0b341654c5328a0d389ca7891b7,
0x799c5094bc001846196f2c4001849c1b0aa191785f0185a4c632d6f7598657c61001073f22289623,
0x6c54a3480032d7b3049c1f16a4fde671425300002c49c2098340d6f1d5722a9304d1693420b5a932,
0x2945d2709e319fb539aa0a4277985d001ba57d4e175aa38029159e682c27219fb2600f7785d000ca,
0x595318a22789049329c35285d0006c190aa2f0005e17c0f418064bc55d482a9015a4c05bd6b76cd2,
0x7696c1bc257146100156551901845d0ac792f1835bd8461572208340b17a40ddb4c13403d963420b,
0x2f0000acbc541ac6407960d6f611855c8820d02c2690376d304d13c03d943a60b444a71d4715f5aa,
0x3813d56d711740060d5b4450d52049640a02b0a0001571b1831b0002a969300c00016f1d4aa5a4c0,
0x12b6258f4dd8d0cca6685a4175004192f4c54d358615e17c0f54a2f06c2a8c05a56b76d672809c,
0x2795f538e07594a509a9095e618427755fb3ac2f4a60f801544be16068887dc24220006a9c329461,
0x778a00002f83d544361b8709f3b1de0392202df679520484cc28000270b15210141d6932cc65bd6b,
0x778c0001bb6d14e09461798277ec1103dde2f000728c657d4e381d6508616d02979827281fb0440f,
0x4809733ccc2a0bb7bce6530e60021c8752187c972b541518e337c00798c07ec2609c61378000440f,
0x6581303609835f60d8057a5304d0d38586e398c787ce76559b2a04d290e6001415614638ce700121,
0x87520488fb3306e64d210dc003bd20488d4330134860d774073cc0031d9587cb01484d38cef00194,
0x6619a2a048465fd2f47d38c37001541ba0979c3639800099e30c20183d310dce6039f63cce787cc7,
0x300277ec37000bc508ca30ca56b4de0a5aa538377ec0f6519604e0d051f8398fb8721d4861f39cad,
0xdc2f83d543ee1b8721d4a61f836004be16159346dd811854e6ed4204ce735037001a10ddb70a5e6,
0x4847d0016b76d670dd4d5295b328e0469d2294256a9e630056694277ec2f83d5486e164bc37000a0,
0x651966de1604d541ba0d83c140bdf8035f61f4e787cc74852033ccc2a0487bd12408b20dc003bc97,
0x4fe1a34c5a1f40060d48405075a43732d7b305b56f5345a942798c30a4250a9d26e5db78d5b4f00f,
0x52082610bd000cb6f48228000328a56b56c32d7b304825b997405072a45e4d1a55a930798257493c,
0x880dd6f2f50141c5e5a4cb5ecc16f5346956a509307987d0a4256ddd24f13f34c552fe1a0dc00,
0x220bf52942185bb538bf000ca295aa539bb04ce7350bf001b74695b220002f50141d6932d7b4d07d,
0x57d4e381d65289f184ec385de021220fdf63c12051881149ff020002708260d0141d345a56b15981,
0x64081d46c020000dda40be0f5521b4a60d8012f858f88721d87cad1f56f2fcb1521075a56b728c6,
0xdcca294512a5aa6f5b2534df15cfb552014c532868d3168370014a509c3280510dc005e17c0f418,
0x2e918120002fdbb34c1316871808bf0006f166012fc0041daf1bc598047d001695b17d6c8191d400,
0x836058080f049310da168695483c2f7e00d7d84831e1f39d9566c4d2a0a4120004852033ccc2a048,
0x64d97594750ddb75354a6a8ca7247d15d6a78cbf1213f166015510d37c4228048001bb34c13169a2,
0x2394a151e7749da0b8a0000426f54237c59000b12708260d035bd855c8340b17a4d1a576d303416e,
0x65d8540d65058a70d02c5e85b6960d76d304a4d33593f4c8e9806052a55485a1b0bda403c59434fd,
0x51d920cc080ac79120185f4a01b18322d7127064705075353b740080016f5b0bd32d723049c5b993,
0x5c9fb50da924cd9118a364c79000ca724a51b000006338d00a62d8a63d2b12000175876298c4dd89,
0x7d8761e4006dcfd0ac4b77093000796dc2b745805792e61079000a52d0f2358d2395d14b9356902c,
0x5bcbd320dc5b0835dd7d2a818065ad1b14a419521e55667871650932b0b4358e54d4a16904b039e0,
0x3595e4d5a461185264bf001cb6e9cc265a42b135358ba00015295a93c9434b9722840088a2328000,
0x2fd505e17c2b14a328bf00106559dc0acbf1915160cbf000c8371695e9c05ac2c549d8114ba294a1,
0x54893771e02b0b4114d22842c24c003197b4b8de000fe2fcc00ad506dcbf0017c77169174c830000,
0x65726a5432d0004d47627da47edf60340e658b40004b2fd6f3796c20d775f5ad2a8151b14a41956,
0x209695f02b6b14d419b72d093000c632082208005a5775e9c05ac2c548bd760452d0d6295cb7312e,
0x69099610f2578a1000a5284d657935691846149928400060bd731822853d579832d00024d901e4fe,
0x578a1000fe5a57a5f16b0b02b6b14d419c0549d8114b4640a11915160ca1000dc285ba730ac35935,
0x69065000390ed972fc00318c8208504b9903f97112cc0544b4000a15bc795b0505f590610ac328f2,
0x47c4f3bc007c4c253ce60019a1047f7d440315a658c7f000d87c94f38c00194f97ad30378001a465,
0x36d6047d6d13e153cc00330d838d2349960154ff471593cc0048928495963fd211fd59399632fa15,
0x378d5340996896a259f73bcf3351985d83c485274919958ca43fc41074003cd2149d2464cff56544,
0x730186404b5599e7a0bf0760f07400611724b8a40015150d5e371a9055ba730188101d08da582d31,
0x709065341d0002b541067415d3bc003f9695e97c5ac2c0adac5350670154549d8114a4545436a415,
0x40e2e8be308c4fa4110a2cc500012c894a08921c24cb42841d5bc7920c50291902a84b3bddc17556,
0x12ddc0cc7c82d5516c003f62452a2732a282752f71ce9095a21505e001076cc08811dc1784b88a2d,
0x381114e95540e0b4d0790016f1408332d7b304ab4e96a5b99365cc840de6594a74fd3216da54c05e,
0x6ccc85a45b0005b2b0d64d5a14bd098a05b0005b4385b001dc17433559b3419005a4c05295b4c57e,
0x649d2b1b57256c3817b4e8500015f588c85a5077095d535061f000061901e44b88a2489c5b57d62,
0x1354bda12a800426282900024d6f5ad0e348ac2840032d7b7393a275b524c0043cfe5296f140ca,
0x4d0a100222892271416928415290aa358ac438fd5bd4d32d7b305aa4e96a40de64d1a5231301785e,
0x358ac724a1141c26015582cab5b1d64e93440c50000c424d65665672ac005a4c05f8e05553a82d03,
0x13a40d344ca0b0cd9e7a09023cda178001f05e12ddc1e45d0cd56064a668506401114bd4d52931,
0x659991e8473c4a1002282a8eb4c1366847c001038a1322a8eb4c1a18282f77010031f9045676d479,
0x330790001159db52ac00709805545e1e4a14d5363ac79001a428565118da7ec6967834125df28400,
0x54d4d528ca30c793f96c6b46c1e400888a08716489c790219e77010130ab665df7e5210f19448122,
0x485200f194331223cc00305b55a849799f9031a40c82a76cef0010f3f96f6c9b5188b40016941d0f,
0x30ce0118f418193199e6400294c5aa0e20c82c8a3d8007a1d90b827181c56dc61538f4001997e5db,
0x46000019b4734450180007c207dc1f0002d0d5b93d800691fb0c4f641868364463d0663d0005354a,
0x765523d96a3820f801f0241303a51c0011883024079a57de1022858759180001f6e932219f07dc84,
0x330d83b8e92dcb7000e0759521b9e84b4000901e695f78408a161d64b00064d961ea1801918199e8,
0x2dcee4a13310c7b3fccf48c84001f4681ee5a133000cc3612310c94408ee000f60d99483d221e890,
0x11c484462119725c4a360c24a1497b88400043129614484a0012c8313107e106b5ba219f72112d,
0x229a533c00550842100041954210c3335521a07a68994658a9485b775856694ee4a1254ccff10cb7,
0x50b7528c3381cd21100849313d9e833e0c839556e8381b19365c1311822861f715053798530001e,
0x2285400053892278d6288a5318aa2b8b1548308a33e0b3b1a40c4530021c3bd6f5acf3044f44d4ec,
0x6a94e2280064d97484973b84a4a133210006903115224870ef5acf43cc491500089e358a1318320b,
0x1e8ee86121019183d0002dc1f65d520d86c2dc00199e4180276dc8a29460001e82106607cb7001ba,
0x4ccff10c06000602ddad6e9323d0367a406659213b9284cc7b1299a018001e806860060019465d22,
0x8a2278921c01806000cf318e03add65394a8e0613d0004c610018c3335521e868659a2484ee4a125,
0x1500068da57e885071d6228a514c000219e7701014d11550544d40c3b1f9050116d56f5acf483131,
0x7995414c3382ce16ddaa294060019e770b5830241501e694534d16f32c53000ec690680a4d96dc6a,
0x679dc040ab665f93cc46030627ec54000ca738d25296b43c53000b4018e4320c45f94a5396a4c906,
0x75861150954d4eb21400691fb0a427798540010301a222821c89e288a45443e2a01800528c339008,
0x85390c83117e5294e5a93a798cb5bd6b758610a5a44d5363ac850009c32cc63816f2796b5394a,
0x228004f4795a4c63209c2140041d795756f4197b5296c6b46c1e4001e4530188543d4a380e427006,
0x9c1e000ca30c8a5bd6b6e860294fd6de1c159a53cc11150b73b20c078600017b3be224f2248a227,
0x4d5a41c8257981e0008a5bd6b6e8a53f5b787045159a53cd67045e9151303b08434c1e2320c7981f,
0x141900640657c8540c1e41c795753c400060016956cc0318c8715060400867954574605481e358d2,
0x5a55e7001e00107575064014d541ac705900793a4f103078001e5790617d5bd6c5ec1e001785f05b,
0x4110a2cc5b001827313a354f24d9a1690a54c1d74055667869140006d5ba0541f0015f0795b544c8,
0x7b1f42354f18dfc180001e522181940f0600019838c7900128494ff0f9f1309f323460001018c4fa,
0x4852449d93659993fd2210463510db53d6045d6d13e1510400351760f1637cc6300060491273fc3e,
0x1144b378d534099259a26916a7dc554d4d62b0606a4411e528494ff1fce62f9632d91f8544f08c00,
0x7d1a058c700003329860000ba2b015738410001864156679e8810bf08c246960f82d318a2278921c,
0x64d961b8773341f002288a485000d83319825123519021fc004892849594658ff1c1213646e25d46,
0x8b62e8be3007c5016c236dc4164019738a51d1cb79c99689a421da54d4606788589e24870701fd21,
0x75c181040088a2d8922e89e2f2163040c5b08c005e9ac5ac2c5354e41a2a700c8371545488376164,
0x440ff414b2228004d5363ac70001034e8cb59e2d8ba2f8c05b14000640e4529068a8231dcd91b9b7,
0x4e8cb3816b549c312470685fb19c8a18d44344db48d4f582145b56645ded1d0670017618d6618c00,
0x415466f83e3149b226145b56645d197ccb91d0cb70d6b0f80048c8969489001442e11b448af23000,
0x12e2a08c3e00041541068a95455823830670f952328e04d20b0e5b76a8a50e40018c8c344db53d60,
0x3903e0012164d96665d95b927141320e5e50f990390095285341a2a08c7a3646e6ddd70603900150,
0x14c6300016104410010316c5b0013282d34085a268c684c2113acaa1040048439659220e4005414a,
0x481233a5021e941511f93144010000549e8780bf1059465cd4488771b8d83b56019c006ddaa054a5,
0x5814145cc513c40000332fde81dc00328e0735346960b4c0310eda2691943513548879360cc15494,
0x50665658b62e8be3016c4f00132101521de0f1059435122360cc53d2641544519906f84b55867,
0xcca6559a182d90391304d0185f5523accb5bd6b75dc31d09f79ddb1a8d91e8a96501f0003910039,
0x1795bd6c5ec400017d061aa1b0390015107d693217e3114e5a83e41a2a550238706313d320e59e,
0xb47f7a1df489286503825c637d1a058c380014f5190518c00125676d450000ce3a565659991e84f,
0x5bc904c5ba82d5519c00054b4888a0872278a1312a84f2420b551550ea1b71450665db484460b1fb,
0x3f9ba88867665554c8500260b784bf0e0005bc733056e65ca734d554ca0b1a8002816589cc133a28,
0x77c15000332419e1a8004c1a11813678010031f91400919c000f8e00209c679034d1a54c0386a86a,
0x54d6c3fa222816489c1540d3a1c0a10204c78006002284c4aa19ceb13d3a4d06a82d556e8150e850,
0x11c69651da05a02084227d40d7ec2a1addb054000182b0781f41d0f535506b190528ca30c3910038,
0x5bc380022d8ba2f8c05b07c008896766565054da0204c279dc7ec2b1904643d4d541ac30d4a07800,
0x89c1e60d035be28611852a934694d64c049664d05941e0013d4e8b16107c1c1a44041e078005c572,
0x9d268f13a408678aa0c50082d5413c004d460678d61c43c3a5db269a20b0227709811800888a0,
0xd1db0b02a5f1e65a90f1894a32846000710f0d376d320b17c13e0b3295452906140000cc3167831,
0x464fd3c34d0029c5a1c46a6899e5505d0d20b321db5b02a6b5da0800e7d42000046690311419e,
0x52823000536c8492748308ce48a94a08c004fd3c34d00168716899e5580f17590768c80a97a1d446,
0x82c200003103c231c4d34c84f82cd6550aa4004f0019e7685d0a42a5e82305e02168d34c84f329c3,
0x200444613da26905a4d460678d3358e97703c4c849274a90ac2c5e9903f54d528390d9e723c8e,
0x4c53234cc83005a15e118681724c23001a26905a4d46034cd63a5dc4c8492a42c5ea0c3f4570f839,
0x689a408860678980f1dc76c2c08c000c60b4c8c80219e0f1db0b02a7982a000110e43103c231a20b,
0x80fc20d6a08d3f4f0d3321c540228169a20219e0b95489c2a89011125e032845080004455408c2a,
0x640090617814c641e8c475cd95a874199e301800058410860208c0060d6f611854d1a54c0d05b997,
0x5be274c0313fa24870eb3556b5e8aa4c969400e05520b08d94039227f9201d8cc485997940f12dfb,
0x100803011705ce328ce345d00a62c484ad894dd8d074060e01e07c204f53a2c5841f070685a4,
0x518f00fc7a834d64a41d000c63553068536468093c8e2295b572cbd061cc0380059cfe5ad695e809,
0xc1e308c0022d32805545550d080004c1a1695364d18303932805545550d078008721d3512287d58,
0x3b2070502d001543e0fb4352f534d629451171b50256b5e8c8528085459e5e0c324418161aa7dc27,
0x34d3a4d12e6958308e014c4f80b409389b503800321bb0215167978509dc060c37486e7a02e6902d,
0x5dd7d43018529ad1b00e0010e3f8200381107969318c84e80860ddc5440e0017a5f02c078000780e,
0x5bd6e304835b1775f4e50614a6b46c0b8008721d351224861f3614608c00076220396f5b8c120d6c,
0x770107d424172175502d038005e97c0796b0adac5362a216260e53a35d304d9a110400389b50e400,
0x4e0d050077d8200019465c0e6642388a240b90e3f8201056931882321bb4e9340214260cca54578,
0x10ca52a4f06b5280d9331040088a24438201056931882321bb4e80850983329515e0a577018041ad,
0x138a9834d64a446000ca390a52a408679ad7703610d333c12811400321bb0215167978509dc060ca,
0x6f5325396b80461550490219e770433c1224a196459a04856830841000c43c56a79829155a212400,
0xe4490012e32d6b18416835294a8eb114005e01806445529421052e2094832d4e1256b1844100041,
0xad513203e4c94e805541144918416836054a4216944b886160cc3b6783b0012548ce812c005ac2c,
0x105843c8d753930685a3695360851a72ca5080004e92e12441001690ed3a4e0c60ec0060d1a11841,
0x7e1f50343b001ac535c0741424e92e60d076b953591d8084000821c8761f880ad0ed7a5f16b0adac,
0x55601104000b0390259977c3c678080cc3d5f43b5545e0ec006bdcc294a30e8ca35a0183c9f06c2f,
0xec004b9482b8f73d4810f40041d53105af535d04d03b70ca5145b2025db0f19e0203d7303b00132,
0x6ec086794239c3c329d2144450b03959d9948565669982ed1e474dd17c39001db6c967114005903b,
0x355304d9a10e4000ac210e53a4e1d07054d0840060d1a118d90f507105af535d04d1a54c0d30ecc8,
0x3943e0003c0d19e0d0000ec41611835bc3b001af3554d4c1a3695d00881c0adfa7981a0ec004e938,
0x783479c3e5e018065ad5b036679bd021423903e0002c1d5b276c170657d8343667929020d60f859,
0x115f50902206e0e06c005bc5a1c59e8080805dd16d5b20b049001321060160c6f5bcd06156e23993,
0x8761f2b43d0840041c3b4d1a54c03e6bcd3534e58721d87cad124fe08578744190219e7703c040ab,
0x5dd7d1d4190a1b5090000381b4b8215bd842f4d74c1a3168dc368415b9933f16506c0060cfe88a1c,
0x329e077c422ac3e00134696164c09034c3e0016f090cb320c14d1a50219e5b9974c07134c3b0016c,
0x6bc3b60cfe8895d0bc3e6501d08d9906c000ce164d0d54c13e686130bc2f0019e0f03e3195e54d64,
0x76c1108cec151fb184260d4000503581c230001d08d99074005a55e5f1c00ac2f0001b4ed3f4f107,
0x74f85503560d6f20d6e3043b0015b0bcfd321bb021515e17c509dc060ca30ca51d06e6b5e879072,
0x78dc90d8137820d014127d80d7e03e48527228e766d952a04d7cc05000971fce74a08a0f80065197,
0x20ccb30585321bb4d1a55b96a64c1e0d008679424c0df34cf81c4a7169a25502a0440f7702b0b037,
0x79825014004f03b0155b0bcc86ec0854578509dc0601001c6c6b40d000138341201df601c0060d6f,
0x340e0816f20ccb304c86ed346956e5a9930219e50930594df748d31c45a6890d552014c4055457c,
0xd14a78ce40b008790050021c8752187e2025d58518d8309416f4178152588513859286783303400,
0x4b93b038205bc8332c05000054fd32038208056f20d5432cc14d16e5a9935940d3ed0d1048e6141e,
0xf40e0016920d7c60c2b539ac03800318cb4e16f455834c548804c4554f959d656640d0003906c05,
0x20d7a0791a72d6b74ca5038000856c5ddad1b14a741d10ac0f0000e0856f611553e6228721d87cad,
0x72db82942b5f0ca7454a048005a4835e9d672d6b294f203c00455318040e3552a834162c54803d69,
0x5f5840615e6b46c048004b93b0340e4e0d54aa0d058b15200f0496c5ddad1b14a741d10ac0e001d6,
0x4c00611535761b04cdc19447768296e1c4060160a1cc825fb0e83079c1600008131e004c005bd6c,
0x11d9676829025695e9d85ad5361009001af535d04f812059b8024150240002013679530d97d2c418,
0x4b93b0342e424fe4c5695f2010ad546b0fb534050000e40d0107d3a4e0c6355644d9a40c41337069,
0x602f03c090000100803011705ce328ce345d00a62c48019876313762547648050259465c1d8881f,
0x38001fd274cd461499d03c00489213b80e0009e754543acec27c0d0016920d7c0ad516b1825354e,
0xa5a204c7f03d2787cc74ccd41280e001224a1254ccff51852654130000e31e1f03d284cd4614995,
0x150bc0c9db038000380b688131fc0f49e1f31d333504a02c0068da57e81c069e605400039f05a9e6,
0x49d3304c4a1ed767cded5a016000c787d461499504c0083a1a4c40f00194074fb549e802c0b001a4,
0x59cd63d00b68c150885c21994074f8805540240002c460d83c7a00f05928495333fc1310c0b0007f,
0x95f97b3180852151679785f16f5ad5f539dc06181758e00414252861035036d00e030ec7e49f,
0x143802579101775f56f060cb35d7f6b4121b14a7402b74408520a2770ec040547d8281e07d07c09,
0x101805bdad5209c5ed030907d02c000040200c045c1738ca338d1740298b1200661d8c4dd8951d92
]

private def ch_4_1 : List Nat := [
0x99bb7914201d9465cc30746e3ec0d0014d529aa328a503c0088a1c59cf3038000443276c0d00179,
0x4c4a4887b6599a484120008803c61539bb01d9465c1d3ed540b43503c006900d151fb2200f1854e,
0x6501d05400048fb85e1c875314be1f8820e2b62112c4e0fd94054005502381de81b4d61d0164a133,
0x468ca30c1285d3117201059f7161970d8072121c6ed0d55407000270c1e405800054fd4695f6ec07,
0x5e17c0600b5a57e5ec085209c6796f5addc40d810400e0340c3b1f9050cf0460d03c566941556d4a,
0x6501d02c005a5515f8080000100803011705ce328ce345d00a62c48019876313762547648050e009,
0x6b42c1b15e5094a6a4e56dca5359d34a49c8340b118d93c4a364c99201a26905a2481f3416502000,
0xc045c1738ca338d1740298b1200661d8c4dd8951d9201438024070ac085e4405f56f060195fd7b,
0x340065921594976619a07c584948d155147c5da110367600d000f73c1222d996309210300000402,
0x2c19503c00485221fc0e0021c8740b87c46088ad365f703043518810352266176485997956658cc9,
0x4000118d91b99304121038971fdda399254a0b63fc633dd580380031c1387c0f420f04941000158,
0x551521548769601761e24c40e6501031c1387c0f420f742cb203400351221e52718cdb67d4c58dec,
0x5dd7a079ac1016b5354e5457b700dc5b02f50982060196dda96d499689a4248d05a896036223ec1f,
0x550a480531038000040200c045c1738ca338d1740298b1200661d8c4dd8951d9201438024070ac08,
0x5c1738ce345d00a62c0661d8c4dd8951d920143801c2b021775e9ac1016b5357b0bc0d88a243ee26,
0x1016b5354e5457b3716c0bd82061b7034808352903a1c8740b87c462b40c2047e3a8010000100804,
0x100803011705ce328ce345d00a62c48019876313762547648050e00901c2b021775e9ac
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 538 80 0x7000000000000da00000000005bfc000000000002f800000000000000000000000000000000000000001001001000000001000000118090000000001001010508062006c807c0000000000000000000000000000000000400000000000000000001000000044000000000000002500a0090000000000000000000000000000000000000000000440000400400000100004044004000011001000000388031009b003e40041040040001040041000040001008800c40000c08c88004080088880008800c40080088c88841800804840000000000008002183000000406000000000088080a38b000000000808880b24a800000002202080000000008088809a29401008a000089000000000045444554502c820a20b6667777570208208208666666666000000000011111111111011102c1049042288008209a5f5d9b822202200412000400006092494112490484aecaeaeeaaec0000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000010880c000208208222000008304326362226226524540524004404400010040000100544444400050410010130220004224266422044460640520012016244420040460200125200017304020313120001bffcffebec9c3e7f5e470f
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 122, 0) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x4c12a3ba3b001003b934464e75a0a22b1e48ec004993336500000f08ecf13ed0028ca3002323fcff,
0xe736482482205c1d5489736fd16090637701c5f1593d50224d566e240000620542f6f63f0023b,
0x36c808ee3f66d9e01d2476d009013439cd920a205c1e45b55a3a640000f69013667dd553d7081e40,
0x2317a62d91589a457def4c4cf349ae83d294bd3f72d5b570c03508d1e947505af775f71c82c6a9ad,
0x1162908004d0e73652c7edfc0b05a6b57a589cb7e15b570723521951c6c860f920a410018663192,
0x6357a375417dc2d72d5b570d690800904f63ba424d8ce67d519040039cd9544391b19f865224f9c6,
0x579cb7e07236c596a92a3b92466c2f189814204f90c000117a5200400100906410017563d485193e,
0x741d45c6440013090e363ca355617c600f5708507bdfa4a8f63b9240e59d69dd0489712e2430012f,
0x7bdf857d8b5217f571cb916243ba274b8ce67d51914009112e3399f0e56d42d1a59a45000f60e5a5,
0x5cd4f68e480006c61882236205c1e45b55a3a647000f9468a2918008d8f28d5585f1803d5c226450,
0x6fd735c9a374062564f5924004d0d94b1fc16991300d41e947506068fd9b6780776e4691da5338d1,
0xe5ef914006b8c231d3f90d008a245579f84097c13c5042243001595610240800694ce345226694f,
0x5702f604995fcc05224b002455604a6c5ef50439545ee67d7b1c122681c85c16f2fa4a0017c70850,
0x53d908095f930000d24b72dd41816f30dc56f8831584b635717f20073c2b0187e7a1dc7889193000,
0x5702f605bd05e4f0017c601d005d725c5bf7515c0bcba6f46093800128505f24d0004a7e93f931a3,
0x4f8dd51d3c504fa94c00659994f252001314bcc29440094158548fc940006c5474f1ab3f04a94000,
0x5009019dc960004f9446a6570013a4f0ca958003dd0d4ce550014c5294d82a540002d7f1f70a9a9,
0x25190a420025056251431cb8d15c8ccba8fd9b8c40776c668b9236fdc614411776590017c70817,
0x31d0036e064a47796027966423f1566e9543595c72e5a4b9363d8e73646c90800304ce2086c3e65a,
0x1dddf970000b5fc0a9a949cf74e93c8525b00253958dd691f8865473e9416bdf70b1aa6b52b6b8c2,
0x50cfa8293a97c009725d4b5fb7f1310b1ad349434e8fa9780096cf78553a9740049dac4accf3a129,
0x338d14899a53e4e5cda3938003da55954004e93c8502c6a9ad50e0a85d2b980007edfc7d42c6b527,
0x97d2d96da47e2603f0f71297c49da9708170240c7724e4b0c14b9cb5702e6f5bb24e42002550e5a5,
0x28d448b0cd48da019a3a002378e2398e8a328c00129587e1b54fc2c8524e001409525295ccd90a5e,
0x5353f77ce80819b8ea5c1d8cd511884ed397c25c0023a4ee2f615ec5197857cf08b22d8e80062148,
0x4b242888c178d2e551cb3515c98000621954ed89631ec7c15f8742d692580b1586d65e000cf34929,
0x96df87d5a41297c601c205c4f0266095503908394919d69dd0489712e17a002223b9034cd0300130,
0x452146511856353b648f8645fd57e5b6925893a4200140529425ea5e519856353b6490f6455f,
0x53545615964ed7a001276a5ac6bd434ad419717a909786213b8be5b57cf08b22d5e8007b2024fe5b,
0x8755f9700090948519854ed3a6458a4f242001884ed496158965d454f18a908003f0f75e98751d8a,
0x9700050254829436b65e8521d57e0a0002d0b1a49780049da96b1eb50d444ac2a692177f42c52a14,
0x1124515f50d456b61497a5d00004521466158d4ed3a649914f25c828f857e149765e6b55250dab,
0x4f53c975276a5ac7c1434ad3f349526d65e8521d57d7a0025d501ec57e1d0b65e6b61e50d526ae5d,
0x78e5d0022348532896268a12a38d4f67d28489d9970005d58f5e93890a5c5e1886553b525856258c,
0x4594f5cd7b974004e13a7acbb3482a7be5c3ca5d129805525c002229725c000f21297c7084f08410,
0x4605f105eb974002ed546d65d88a5e4c86880de84f42b72d5c5fc9960c2f66d9e490e337d28210f9,
0x675d90381e772600022c8b62d00162691ef1297c601c20884f08410031df769dc4a4119753f840a6,
0x975ef1e65d000f03cd421d89f5657c602215557f265182426048923380df1d12466ddf082610019a,
0x5f1807bdc21e42213c21041da770682fd546d65e851fc4fe102985f4625d0012948dd99880098562,
0x65d7759663001475158a9840049da96b1af50d2b5065c3f22f8b62e889214ca6233e61975626924e,
0x6bdee0b5a47bdc20cc1c041dc998005fc9960d1823e6500162691ef1e5af820721fcc89900098587,
0x380877a68001a47bdc21e450070107b9187703366d9e4909138cdf53d7b68d7399c004959b99542,
0x691ef1e5af7b8721fcc899c005657c6015534d4e6e666396686bdee99c2d998001e4766a9f10599b,
0x7087907010821dc0ce6a0019b67925490e353d9f5eda35ce69001474f1ab595148ca308b6663cd62,
0x5954e45232992308b4f35657c601559adaf8226a0b66a001421e665394769a1f16e46f9ac00691ef,
0x7c5b904e68001ca7342b0d9e06e48a38437705de0981070e6d000e51da686c9f15386f6e66c001ab,
0x9a000705de0981070e700026e4c06e8726f000ce67cac581a89b8001d86f7c66d0026d0bda61da68,
0x60e6834a6c594a66c8c81da64001256752248e689b5a60bdca0ade0228e19c1709ba6f4c1f14452a,
0x3c2b7826d001492997d320629b000448f026e6800232991421e6308b4f37bd595f1800d5555fc99,
0x85e99bc003483f709599b0e5188f55f49a4f51c3ad269b522304c44a86d6c9b953a6e0019d681c6,
0x4994f304c44c0946886072dd60bd811e0217a670000f52691c3ad2653cc13109447d1723d8121c1c,
0x188c817e705919f685302511149a7125d810bdca0ade079c899c000771e90348779e710011c3acea,
0x4c0c167d265a11c9bc00445a7870789cc0007021265dc6080d0a1e09c8005f1c207021041dc9c400,
0xade02282838582704ac5c2734c19f3914f990009be707d13d9c9810bdca0ade022828385c15c273,
0x2ee699a9436a5ad97a14822649a162691ef0d26e4959d489239c5599bd499b17d9c981388620bdca,
0x6426a000d22f5256754e489233895167da14c0715c1b99cd3c1c4005e18854d86631504e98b64e67,
0x631504e8a38549d5b9ab9a80054ca3275ab5496b8566f0008c1698654ca32743d6adde548714e96b,
0x709fd0d033564276f06292cc372860669229bcc167cce4996d4711c001304a9119bc009a98b57e6f,
0x484d79480085614549476adfd0018b6455f4f252854ca851324e02c6a9ad50dab549866304020e69,
0x164e54959d48a70544ce4c11169d265c0c41c40067da14c1709ce70001521c471001a07792248d20,
0x48538990710000100d765e00401000620a30111c2305a0f5867f55f66132948716ad47329436a5ad,
0x4959d481214892335c71001473298a485389926a274f05e0004487154d866315062d982311451cca,
0x729c50ac367808a385700ddb95e13067cce54471001a7870705e0001c5786ad655b9883e18e34a6a,
0x620f828dab70947275593298a2ed1c50dad230885203d1698d5f6528515f9b5903952248e690d24b,
0x9491c4899d4952439c39544707217b5c16f2f91c00270544ce3892467523470001c5ef825535483a,
0x2717d445160b0cd4988f605fc17c217a45f0019d68125490e70e5511c1c85ed705bcbe7f4000f45a,
0x5195f8245f665942305f0011c7f52248cb933ce24959b0e5511c1c267da13b5594c26f251aa6b0ac,
0x1c19f684ed9bdac2b0723351c0018a5e5995ac71000714e9856258c5153c54dab620f828d905ad52,
0x50dad5642c3f61457d1c001fd8552248d5f388fd0e55970a6a0013a615456ad6b549fd4892338951,
0x4a1d17903e744003b0c329e72000c167cce5b4823b5131e270001536453c1c51c32a6a5483a6adc2,
0xb1aa6b66f0814320dab3356e236704899d6812585ce35194f5ed709c8625f55911dc29c5c977d72,
0x9c5a96b02208450555df50e6f6f42f72a703059f3388253d1339878470004a12e446700015f85614,
0x385c15c0376e5784c19f33951130001e58b471866313a541886453c95871486690d1d13f5595f180,
0xbb8515f62d903208c5218d9a4a65f66d0d0e592c4c12d2248d25729c57702b0d83d781cc22826,
0x641941c48c17c0017d1c7be0954d520e9886adc251d596c5793f52150da96b42c1644c4e9456144c,
0x95985630ca6c54551952535148794057dec744006253b621915211c001796293a6158c5155354988,
0x5f1c2070107727200152349256752267cce5467000189631527f52267cce546090017563d7a4713c,
0xb0336a9ad4853850e6f9908c20d8b54272564273f5bc18a4b30dca1819a488c133926209139cc00,
0x34e67001a4745ef130346be7351d3c6ae745955062c8c452671c921360d8001886448c9d000820ca,
0x581119cc006a5eb0aa68001474f1ab7ba74595509a18b8c88c50a308b6673cd215657c600c755665,
0x250211e01c399e953c780011144c5c9d4006a9fa7c5400584260db723c23459c30f9f1000c167d26,
0x2d481675a6489230342f949cd0d9b70e03738437001ab5396e349256752248ce29ce754992a311f1,
0x58a67820ca2ed214e2642318b875503e0fd5657c601553008d266681e1432d89d531ad780d260d25,
0x389c1ab0e000821ee4f07800147820ca0b1ad50c38001866313a9a4d80b4375d58f6493b0dc00,
0x58988640fd5196b5657c601555fc992b11f60c8f13000691d1130780b1aa9bc384e9898253c6cc38,
0x625454f1ab54a097f52466d2248cb9388cf54470684941317563d7a518dc6546c9d6684989d00153,
0x6bc780b60b1c81c805e94b12644478001474f1ab6e552538bd360005d58f5e91c3293c2b0004e985,
0x111c31e1d16360b3707962c780008c9d4c04a9aa234236ddd1001465fc866dc236aa6f11da637000,
0x48d263108979d51389522983a6c91d70c9e1ed15370006ad529c14e4919d6e52248c17389511c039,
0x2218d9a57f698c82642c60e140bdca0ade0371114899d6800f370009ccce44400491309bd9d44522,
0x2198378115701a6149150002c0be147282b45400675a04940f3483a7203602db70d80062d9023148,
0x48d114919b4558d9d08c0b4c082a1d234b6780d23880d2d5511c252699a14c17087037001465fc99,
0xef3de2288e250dc38274ac54d62620f83f5595f1800d418554d8328bb4e07850da96b4dc0d922,
0xca2ed276a5ac50d2b4a8389c1b50e0008b0f24149f1e00088a23484368966248a2637e284a838,
0x7b927979aa31d2b2740054cf83f5595f0181e22288e2589a280e1416bd27498c74959d4892335c38,
0x850c857d0500186630dc274ca49da96b1af4ae5c3c8006398a51d3c5de745b950660dc0013c505af,
0x6398a549475dc3800038589a44153c505917b85a0e0003293849da96b1eb50d2b158d2549b50b059,
0x1cddd15dcb92d9b67924928ce695d85cd98001b48156e40a58454006298751d11000ac3c95362038,
0x304c629d98001984910d4412c288da660003cc78744008d85957e35855f73d51520ccd30c9923475,
0x4b056368c1318c329ca70008c62d5f855fc7dd1520ccd30c8d1d4737745772e4b66d9840d304b0da,
0x3680040d3029d8b29119390ab2861541d5d67d7b4b973679cb92ca4001682919c2900057e157f115,
0x5c0da0380f0d24b7282b4b9e074c565be00715be01954795e27709168c0053d51345070017b68d73,
0x66dcc0d24b0947b5f9ca6e87d0982b068c5775290680068d074355d5a0e468c0067d7b4899a675a0,
0x1c06c684d7251a27a9e924425001a77516f715c46f80a5c17108cc473c6a099b7028002f61568d24,
0x468a20680041e4a67d7b345224b99a675a05cc0e03d709307b001244c19b675cc9543492d2202951,
0x67d22668da1824b72c250018b640c85207212dfa069152ac567f20096158095a334d5c72c7b43510,
0x95244c19b675cc9543492d227286012d5102a19834ab108cd75c9906800685a22504b000a795507,
0x1c571068094008b22e28e318cdd18d962692350b0593d5ee6618d2901a57d46855fc80915158c3,
0x1f5510e46c6844b70a05251591591630c82634605197d2500069cb85bc7d0015c92c2f93d835207b,
0xb1ee250940010f3e0fd27ca4000591edcb250c82886c3887d0949400205800562880057e6a7f025,
0x6b1af50d2b504d22ecb86d554561802e0000b0598515f394c8298b8000ca31cc535d475052b6a895,
0x8a0c4001114c8b8328c7505af4959b674344892335d268a2272519f33951250004c0942500049da9,
0xe46869570355717412c802581a9b9354000b0597b9f77f55f560c8960a234c0067cce3055149a27,
0x7f4e78386c4400051d416bcc44899d681256b8d94022889cd381808356187f67434c005618070954,
0x365009892034c00304c46b1204ae62308c4001154899f3395145400675a0494d9441581a1c245400,
0x9d8d514a2322195ad7e00187659479858d6c48c5ad8b454004c8d36c4cc456278a0c44899d494c2,
0x66147505ee7dd5f320a29606c128e234c006c6035587b5f958095c21f439660002e4e2551801b1ba,
0x3856f0957800158601c2550682fd15001154c8d34913066d9d9543448923314d73092b6a9fa0b059,
0x72dd45bc25715be7a24415e4e30c2b63483094004913066d9d0d020489da455b50b2035e07b5c0b7,
0x9800f80c25544391c17b721705bcbe09400695736607b095cb4b825000da76107051f0660000d07b,
0x51e61635792316b62cbe0013249d216a5ac6be6250d2b504cf5e0df4899a675a0765154a1b50b059,
0x33d6e6d5e3038940022288c944fcd32f93249d21095ac9890d89d2b4c22837d28489d90940061d96,
0x5724b3696842d7269494469364cd6633cf96d64d0f98d165f857c58390580014a2857f139df07929,
0x72c601ec0067cce544be001226699d16058001112f8a1001272e2556a5ac6bd3f4b9434adcb719bf,
0x40dcb4b90d0007b36929081df1ec0096d9057cd3000cf935f857d8b6405a1d90780cc8368a61ece0,
0x7b6c4cc32958550484fcb94d92939ddf4ac727e848001272e1ac6bd3f4ac7b1ec006699e48a4b,
0xe571741cf12147505af49c72288061ecc26b936560e70e4004adaa7e93f06936315e51f9542f47b,
0xf96e5ae180b0597dce457448000be41d0d5ecda5cc3418a4b671cb489a04b8605c1d330d6f715be,
0x4adaa0b0597b87b4fc1a29d36598c8794a201806001fa7dc7257cc81ec00308c7401ae4d93f3e646,
0x7ddf81e44800147505af49c06892278a133499003192b6a95d0b01a7dd3f01800489c66fd7269448,
0x3696842c0612127161a96b1af891434ae272522846933018006c4ca5993f4696b62c5a8492c3195d,
0x862435b8060002c165fc57d5d3907e001272e1ac6bd3f7d55f5758b39076160004352e72d5c92d9b,
0x18b3208c520a2861cc0280a000399540667cc15a12c42c581220051d416bd261f9aa6b52b969ae,
0x5c1c106800751a70298074171028004ad376a81a0b13f1ec1a000c76b93f5600a57d6b7e0db1c80a,
0x309ae4fd2902951915a112d58180c395c72289cc7e9f81b02057d8b2305a636187b82b1c1dd6c026,
0x546456844b5606030c72289fa7e06c0815f62c8c1698d862120ac56775e72240a00147505af068c7,
0x6b1fa0b0721ecc81e56b3740a000c24a40a6b1df0800a0000a5158d2318b57d6b7e0db1c80a0000a,
0x18a4b489cb029272e1ac6bd3f4ac2077d2933e4d7e15f62cc81d0a6380060001a6c4ca4fc0a4adaa,
0x7d5156f5dc6d5e80b85972ce015c0a001530962c34ca18b8a38c6338d4f50193040e554919b67434,
0x89e727dc330c9cb068da53cd10f91688173018003386791dd50680049cb8485ac6bd3f9892b50421,
0x556234ca520fcc004468028cc315416bd236699d1c92449619400d931cdb6ba284813f164806b554,
0x2315062c0a00236589a401986632047bc8c1297c6004f62dc20895057c10100a128e4d2c8f542222,
0x5ec2f5c1d37356f098004b12e8021b728ae0bce93695a09800811ef9344f4602500006291536198c,
0x7b93d5fc9946183244266986f7b6061dc0e03ddc774307ce1b2b91d4785c210d1098000991d590da,
0x5814509425001226699d6812531cc26b8d951529551200942d0d4268482a4b20587d1d2b82600141,
0x965589e280992267525308d940120988250019f338c1581266bdef1e4260002667cce53d64474eb,
0x27d7c6026355532974254919b67523308c54ac956aa5e099182657f5093d7b80a00147514ca09800,
0x4c82e001866313a370f23bc3788932094003f0f7028a454e2f6198c8b62e889503c0f388d8b64d59,
0x6c552825fd4a9ac48923498d71200017d474f1779d15265039000ef8882e17cd84f1894e83700037,
0x4fdf00dc000282554cf83f5595f0180dc7888a23896268a0394c8384e93f6253c121274e1f002800,
0xe4373bc2e88825000370e0ca31d3c5052b6a9ee0b0370013a4fd907b15f0e00049d386bd414153a,
0x5f18b64dc213e630403f9753294868330c5504ab6bd23675180712449497770d9480060002554d88,
0x1866313a3709d329274e12d7ac0a0000a589a4094fc3dc06621538bd866322d7be048ba225404a,
0x958ca6c53f579ec02800625914e94831d314adaa698880b80058838690c74c425001274e12d7ac1c,
0x72835094004c4956919b699fb02daa6b4470a9c982c241c9af77419094000295362039070250b93c,
0x825fd4919b48923388c22e55111131691a1130250022c420926e053374d45395b6ddcd094c24bdcb,
0x554254f0d86253a09400328cc6c53a5798562552641ec098175ad4655d7f264861d42588a234ca25,
0x6ad610b58b594bd7b88c539146e63250a308b5a68b8764959b7b4160940054d883e0fd5657c60018,
0xe0004f0d86253a0dc0017d474f1896ad3a3718e619520b800095866313a958ca31e7451d3169150,
0x7cda61ac8b6dc4c001ab5494e56cd282d31234836b5a66dc527000b0f1cd110004e9857c945579ab,
0x78036001a47eda61758d2208b1498b645e07008505c2b0383c739e38892248d32490df15c004c481,
0x15c2c7f0580e9c20d45d634360d8008b1081600088a230d83a895222f92466dc30bc47728e50ac86,
0x161175ab0dc0054d883e0fd806571c9595f180061550dd7f2ec9960c4450dad130d254845299b2,
0x115371b8fe399261b4cb11400114da4b963410ee4049e1140067cce5816d41045001244892030444,
0x6986b149c00383c494456ac4c2d408421e610c430015456cf4729cd23d9e02db7021a07784489225,
0x48625998450008c62d503e0fd806741c9595f1804f8836b53c7bd552ec350dd7f348992353160df3,
0x8ae2944d7b8a83e5c5d41700049130675223847d19c4c001474f1ab595148ca308b62e888f388d32,
0x4f66517000691ef9c9cb70931140220cd2f040d2461fc7d1db2602b4f411775cd130df38d2e4a14f,
0xa170782520340d001f36986f17c006ad655395b452328c22d3cd595f180555549ac5c0b4377d0d2,
0x89a69171436b65e7f1f44f45f4c4d21743f70a6d56523488f35f4df26c9a4c0e53ada82594f609a1,
0x4e80d5d58f6493b03400095384b5eb10d885418b64c452ec0d8b22e3c2308c80d0022288d3248625,
0x3b46e0a00069131349526ad436b65e84d3e3c22c88a234c83a8966d26923488ed37c6e0a0006198c,
0x615503e2014f82800188655505253d615f97c8280b43784cd24f8f08b22288d324959d89522268be,
0xa0254e12d7ac360e00d0017563d1c4f0284e94d61546515ab4515e501ec0a000329384b5eb0a146,
0x57dab5496b33d2f72d5c56cd42305a82e187f0594b4db159a91c8a38b22288d3248e257f4250000d,
0x37c4b1b94f398280015362025348c75492d6ad436b42c165fc57ce5320a6094004e985625905153c,
0x9c9595f496834c31819a488df12c6e53ce60d8008b222102234c9c2895599a57d18a0d30c6066922,
0x6ae173356956d4672d2f0a0320e102888360a00070a7203038000330c99e0c80088d32486259a433,
0xe8009b06256580709550417f60cad0bde672c110ade00d8002318b57d507f274979ad4f14320cbb,
0xd99b0384372c2b7800f681de110430015c5fc435f1811505e3d043000990858378c5e10c0067cda,
0x8ae295c22a74d71150006adb350dad1e42c9b9fc114008b22e8c0ff5a549299ab6ccc850dad1fdfc,
0xad3d5f5595f18070a7108954041db044687745449130675223857019da710c0038cdf53d2e4a17b,
0xe94f318e3499343b836001304a8ee1140010e234c921896269a4341156956ce572c7f1892f7f1f4,
0x5418b64c364f0ab7d0e51fc25000bb10e228b2248ba258c0ff5a549299ab6c8c850c7f7f03667845,
0x329384b5f27edfc4ed310b1ad648d250d526ac28001626913109586631ef4e8d231d384b5eb0a188,
0xa0ac4e94d615ec519454fd404502800028070ca9593f7b028000284e94d615ec51945501140a000,
0x1b8423b5162703b001f80d92567523488d7481264b2713d9585f843000c23a123681150d8009093c,
0xecc23a123675585f00e490170c0d9771200ec004952b66d9d7fc9548d220ecd7311e04992c228f6,
0x6f0930ec00331b13755695d446a5ad28e2c88a5e88d327f1f70ec3c1659d7d9234acc20ec0034043,
0xe0170ec005353f6583b505f70b65e691aa6b52b511ae3361955a5809d586e9543595c555cb0c9b8,
0x17a3f0f796d3b62192521466343b3291131d47505af4adaa85a5e7f1f70a9a450215166119417c,
0x5715b8fd9b960d68ea591dc54000c74c5a47ec4351988655500aa0c6d1395a61f15000636160a843,
0x51d416bd271514d4fdec7dd3b62192521466342d979a46a9ad7e13194544309ae819cb334db86529,
0x6c4dd95d446b4a38b0360d8004c52b7d856000c24bd23675a06fc3c03cd03a1e014561430360d800,
0x23814460960e95169dd85cc54001304a8f61b8af3b45f0014d4fdec4ed8852146158364b65f17000,
0x56d61519cb622214bc328bd504f5398b58c8ba22335324845f37d224b99a675d901c1d4a1dc6ecf6,
0x95cdd150004b5436b5fb7f02c170001505c328bb4b5276a5ac7edfc7adf550d2b0b2066d4d285d69,
0x940a094005d58f4715f0a03b1511161d4d515856593b0a000150fa51c5c328266154d4ed8842948,
0x2014605cb048296dc29001b1944c25a55e72df85715b351481697f7dc7928e2c48da0718690ec00,
0x28c201d1df0540094829488df491304a99b3d81592c42771cb0506012dd7544150019a676601800f,
0x28c29381294bddf72c4e5717f054001d1df0804e6797f1815c72c29002224c921988e0054070f59b,
0x506b001cb5717f1a5c2719594897d37e4b66d241500077dd90819b4892437c42002585657d0562c,
0x12429002224c921988e01087428c3d948541ad9b67808078316e5dc6ec12048000581f6e5dc04d81,
0x8b0a30a4e04a52f77dcb5717f1397d564531257c6d818048001d02977d7d564535f180061556d97f,
0x394881d9b528e2c8883d4ca524550c56580709551a57f054004fdf55795f6d58b1648c61a1a05412,
0x778a33355777cf4888734c86830c47724196e01d6692237ce13a8a90300056558430290005a7f15f,
0x4800048bb3481562d9157dfc7d42c6d55b72d2f0c8295f180961c2619547bc0c100830410c0884f,
0x33d294bddf72d5c5fc158b22e28e3113a335f49f8d00c00121988150014862d5f519fc7d42c4fe17,
0x50c5c6b55f1658b3208c63545348e52980c001276a5ac6bdeb50d410480c5a5b50b0597f15f320a6,
0x6e00c0022c8b8a38c47a1ca3336e438fd9b86240236418ed240a40051c26634d4230120012d030fa,
0x400698a0a389c7a1ca1936c808fe489241a0e9516194f2348281ddd5cc24458910e1593d50c24d56,
0x5715b048fa4fd290edec7e1416bdf70b05a6a9ad8198b644c00a62288d3248d9a675a0491bf718d9,
0x49f750671331591a0f539c3e479642943a320620a4000b07f8841200188031ae944c73096972d5e,
0x5fc990ec001057d461595f0900c8006ba5131cc20995e48d9a675a03e9c64913f36520989008a227,
0x488df491304a99b3d81f77010709593d4623803b72dc51807d12d4f5911e21c82324320015c0bd81,
0x1e4cf108127f0323943b188f5461595f04f0480066e694922737e284a03b0015e4fdb5841390ca60,
0x294b521048fa1714550dad348e50fdc29b55948d223d4df1899b49012001276a5ac6bdeb05543,
0x6692237ce14c0677580c000fa51c5c515436a5ad6ccd29c4a60fd593226d3d5234886266cdf49029,
0x49da96b1af0544250c7933db52982c322107f13f0ec2007c62768f5565c2044687a02b72c2f6ec1d,
0x547633cc82981200162095a44c40c54e2f6198c8b5ef8ba22542234c98b23193049696b92d48429,
0x5b620839b945c6a5ccb7080000362f3ea2d8b9453ccd2564370fdc207c00029276b1af8be2d8b8f0,
0xb4767dc12000200b4357ddca1e42f7e83a1d96d53ce4094007bdc21e472044670f9f7321e40b06f,
0x48d9a675a088d32529595f18083dce49155020a8364e75fccc480992c66260d008a227095a47d9a6,
0x54d866308c5418b09400621536198c5418b64c1f028128be2d6b8c7308268ba223c0f35b95e4fd2f,
0x231486198d098fa8613f8cc888c62d698c88ba220b13248d9d7f1f749141364e7440a54b10e0a400,
0x6be3450e338c62d8ba224c8154844233ca65b9b50b2131d07630c32001ae31cc25b9675796b8d18b,
0x84ca6348cf5158d4bd23235ce6fde0144320008c2218d514d2298c830c86215e00ec0027d276a5ac,
0x781c98c62d1462e0eccf5b8b61958615c3d0012f48dce0ec000c8fa8c943531ad8c62d5fc2c8b83b,
0x702318b5298ba2233d32485242996e37e136d5220b586980140f80051d43531a96b5a649c8b14a32,
0xa52d0c9a40f9485fda60f4886a8fa1d9af49c29000c00f4fa5289f49dac6bda68d1eb1dc478cddf,
0xf9a622c52781c91443b33d6119437618570dc0095d46636139783e00148221a60f4000280d0c800,
0x8b149e0724510eccf0d02b6345d0fdc20ac007392237cea4913066ca90d1d50d0006903d62cc0,
0x2142b0018b3003e0ac344bd230ed9d681bf03c517802b000cf3803463486215e00d0001743f70834,
0x4c92105442380740d0003ea3251c5c50dad8c62d8ba224c8370ac8c520886357f514e50d0860ede0,
0x6197f0609960c34160374bd2977c4d124bf6d85e961ca0d437000cf380651d25877db61243700222,
0x6513def960410012f0562c8b8588c6338d1546d42c0fa1360c836185e961ca0d43f0008c52053,
0x66c0701c0070a5871d86101ef20c1008613949bd6e02c1a0316699e6d5220bd5e37e171314673440,
0xfccf38041162224c92110873119f57241b101616d42c0f82384d8320d866341805017219b777013,
0x488df3a8e12a40700031075f5050000b21320d86050177700e025c3024008683762d91300d455c99,
0x7258b644c035157264770fddf33c4606441162224c921768096d56156dc2961cb1a1ef085b80519a,
0x109a611dc9700460643c490df4899a7381e051b8024004bc157285856c5e6d5830f8090000711c76,
0xad276a5ac6bdeb50d4101da40d4091d83701c0062d91300d455c99024cf10561162226d5324843e,
0x6400221aa860766bd6172df80bd9b6784f1622288d244003a8a10789c14001a40f561860090012d,
0x49045024000e90041cf64b1343641d000791c9af06c008893248d9d490ec365202966239c72585f8,
0x6357f098993e9834fd297b009050db0645806df87e835585ca8602f66d9e0b1fc7dd413304d77c1d,
0x8601d001610b61806c0036c198b22e8c6338d154351416bdf71c82c6b5f820d61860140008c52186,
0x61023000f13ec5b155e12f16a5b11b084008b22e162318ce34550d4505af7dc2c18dad06df80e04f,
0x203b53cd191d6d81d1f3a5731a81a6dc210bd0608c100014b280b02cdd20bc0046d094d56a2d064,
0x56c2d351f750410001c272df856c7a1c8d486541961867dc8d042720b1aa6b5dd24433818471443a,
0x364ee4b014000140762288d3248d9a675a0490d96fc668dd208e2628e5008a22704035585ca7f586
]

private def ch_5_1 : List Nat := [
0x11c77725c07743c03824145dc6e03b7385811092051344ccee03800464144a8a93b8de4b01400100,
0x554c001c996b8c73095e4fd2f4a5ec041a47edf60d4307295b351416bdf70b41b6198d05d46219a6,
0x9c776e9552e8d612a348ce318b62e48da06fdc614411774100000c094323e0fd644fa565575f180,
0x40fa038004b65f0f9b585d5e044006b8c730a560d8db5792f4a61950653691f772df89602c6a95b,
0x30836b62e3cd230ed9d681bf03c517800f0000e5d4285191c6158d540f83f59295d4055ccd04656,
0x3e0f08b62f03c000f975094fd5657c6002b55410000c7308dd099856353a4bd5042a578c9758c62d,
0x5d483565a95f1801c9557e0d40d55b7281400028030110014349da90400003d2d171436b55f03410,
0x8842717d5e37cbb4899a56c1e72db80c40e001ae31cc25793f4bdec541883e0fd039470998d37657,
0x6bdeb039416222f5422d6258c8ba223c0f354d3205521109575d5954e54084dec0b65e69258819b5,
0x4f18964550038000440e034fa51c0f6222f5422d6158c3c14554dfe5d540038000512d49c1c041ac,
0x61d9703d48029750280051e616158a4e9965418f64c250500061d970b9485d40f0018b0399951d87,
0x1fc7dc797e1fa0a87687c190240052175094323e0fd5657c6015501dae31cc25792f0240700014,
0x6b8c73095e4fd236699d6812436520989008a2270242d979a47be7281850088084606313c2039c08,
0x540070003254d866322f8b5508ba223c0f364e234c9595f01f0242602008001276b1af0d07602400,
0x52175094323e0fd5657c6002955408001880497563d3d62550020000380a04407620085d58f4f589,
0x3c140529fe02000025755194d5318531e175412d3e03e02400094323e0fd5657c600295540900008,
0x1485d42523186284390280062c7151d875dd3c59591024000440862c096201254175535498be2d,
0x8f8040200a62c091c41461d3c62591540080018898d8564d500200001c080240a622636159354007,
0x5793f1580e0014695d406342d84d2d0a8dd94d4710db45780a00025541855d54602400004035da3d,
0x39b16d00f61817060057345e2e4bd1f13f6e056184050000502db7014000b4830aa1303c00550bd,
0x70047149aa01400040ca6c53f5785602c003e92b6a9ac7b45222d27725c04943c8b8588c4658ce34,
0x5198543e560140001c114c5a43e0fd55c0a5d5a60c9595f1805557f265830154702e328c62d8b925,
0x2a9ad3314302c00521750180c0c88c634074c43d6a9ad4acfa099430280062c09644050197a5d428,
0x5d5465025402c000c959601553000b3e94a4ac9f6a9a68d0528cdc08c62d4962e02c0051d4c698b5,
0x24000040200d745da3c8f63e010080298b0140902c065d428518f8502540140001c114c4f83f40b,
0x8792b6b1fa1297c0e017028004e53e7c00b001123c22d4adaa8be5e4f21d02800524f78be2d528f0,
0x4f02a3f22f8b61e5617c8ba220613248d9d68124364d54b255038000294002cdd86e1f4f02a3f0f7,
0x1200a0017a09809029ae3080e02cf08b22d88a234c9236762f49225824090014002c0b000dd86e1f,
0xa195024074c5a40b40a3c00b84d2d0a82687d49528fa024008b22d88a234ca2f4f2258980d8a01c,
0x100d76015880257563d3d4700a00001008035d1768f23d8f804020056218b541856258c54d75,
0x4000040200d745da3c8f63e01008015880240a0180c0c953618074c5a48be2d0b4f04f5427b80b,
0x15880240a0180c0c8074c62f8b62e3c0f34959b5657c601c05540b6997f11c997b58304c161bdb9,
0x40200d745da3c8f63e01008
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 539 76 0x38000000000006d00000000002dfe000000000065fc00090082090002000000000002002080080080881801000001080009088008088040008088809801090384039001e083e0000000800000000000000000000000000200040000200000004000004000002000004004100001280100492000000000000000000000000000000220000002202212000000000000000000220000000000088008001c4010004d001f00000000000000000000000000000000000400000000000000000000000000000400000000000020c0040240000000000088880d2c980000428300000000004400051c5800410410c08888db2d400000000002000000000000040400d1480080cd0100008000000000008008880815400d125bbbb333a90004004504333332333002080882099999999988880c8960024920965114d64d2d6ecde001111010090012c10490492c8048048200377373772a710000000000000000000000000001000040000000002000000000000000000005040100000000000010000400000000000001441400040450000510045401453238310111223aa02a900022000000101001001022a22222000882880090b8200000001412122118620a241022020033200020130202001900802038220200198000015bea77a5ee0e1e3fade327
      ((0, Nat.shiftLeft 1 133) :: (Nat.shiftLeft 1 122, 0) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_5 = true := by
  decide +kernel

private def ch_6_0 : List Nat := [
0x1975e5865e8a7611955317a001886616a61d8f5197a0018477d4c5e00000577924035e17a5bc03,
0x5ad7a0014b5319677c00661895bd855a58764147640005e9706617b6256c60d8b51ca7659925197a,
0x8021910c573fd0d10a308fa328ce408d6418d97e0017a0117d5f99077d84628a865d865bd4762193,
0x44d2548000694d18b120930004a12a30cd13a8b42d0000c42f6f42f001c584c2007a0777c0040d53,
0x401364c8e4078004b0c9491210781e000260ae2d8b400866050701e83c1e0024c4d9a18ad204e4ce,
0x230e14e53a4001e001b54812c488e1384003f50049532385200022d6fe1906dc64813c6d5134941e,
0x5520010e449164691e483dd0241cb2078004bc1e551526fe1906dc6878290c42f709bd8256d5360b,
0x53924824e10013248dc588c29264006156f6216b62dee2941134db02654c5f9417a1df4ccb4078fe,
0x6fcdb8000b844071e1c53202a22e13166078141d185ea44941164008c23c42d0b001bf4949971cc9,
0x89e455043801200014a165855bd8f5a9ae0781e0014b6118a519883796f5a49642d646f9ff58834,
0x6118a519885a5646f9ff58834198db8003d02e1384407078005bd885ad8362dee518a543df74f943,
0x621053ed69591be7fc34199bf8008c02c43844d701c3d84d20000c44d59e079053ee3c8c1206154b,
0x60d8b5194743d053ee3c8c14353d605f82275d5410e030780076df72957e0018542d4b6118a51947,
0x5302208da07453e50da7528da7c09003dcd6d4006d1a66e14369d35259416c5200001e4816f6216b,
0x6d40052d46629ea0018f6d5053ed7e43c2250dd719c43801b50016a31cd566cf051d8a4cdc5258a5,
0x5ad830797e8b42207800935820794731c1e0016a598c793400414fb43d4375c6710e008b400481b5,
0x791f70018e598c43793567896681b1505b50016f5ad885ac0043ddb7ddd51217e000a7621ea63db5,
0x4e8e43bc004b0fd40063265364e8ef605b757863001284a8d16962e48e4e000914cce38b40050d3e,
0x6fc9626209691f35422d705c584c2918861182233fa0a4bd2d16a1e938633bd004e5303906300136,
0x5a8d566d33705c55292d368fe1686453dbf7f9fd54cf87007716800310c14d59e5a1f740da053553,
0x17800310de4d59e259a06c541168000798462d4b0897e1796b481b5168c718d6a63c1e0016661dd1,
0x5994760863001053ede92305e0f4d70f4004805a599053ec5e75d43680967cdfc0445a0006710e00,
0x1e6150b52dea6118a6205a5a5646f9ff0d1bf8000b844077142a77e130f463311356785907800,
0x8007c1e6110187b7cc5900154674110ce18755f3138590016661d8a5a94b66d03531536fcda1903d,
0x50d35698c434933705c54b4fe4343d3ed0f8f23052dea61188164da1903f7f82076dd50443f00059,
0x1e4ca1900052dea6118829d191654367da7259413085a00233902414e51c454ab164004dc1e67da8,
0x595be844781e4cb334d2589524be285346f6ec641dc77000d57e879032113bc00595be80a1158c8c,
0x29e4d63c79001053ee3c8c2318f45a6150f5f94367da70898475d4129d546fd88802191080b15cef,
0x8d4a769f11249f03daa6d40063d6a08cf07e896470005c0c751d6c60d0d0019a66d703bc006118a,
0x8ca408d6418d881001c171091065bb6f46a05cc88487a8c0818fa32902359063605c0031d4761dd1,
0x87e160be2387a4e05d2d38c7e205b7402419023e8c4ab8d50e8e23905c004e5304b0e46dc008c23e,
0x1f9284a8a98b22f20ce3000fd401364d0c3694e11f80045103259531c9bf691d47fe0427d50595ce,
0x478ad848004d8e44b132705fe000e34e50e455363912c4c9c138c004a12a2a4d14792c4c9c143800,
0x20db7884fd400804d934700d16949938400864e38487e4a12a30da58a53f385c3384004e50c7f915,
0x438e10010070d284a93f30ce3001364d0c3345327148f3a0d92d48f000e154c2b8a22387826939c1,
0x4d132344e1001394c0df3a1154d132344e80010e1110c3a000384308102e6f4a43348f38d3984915,
0x705c62b530455344c8d138400904e3901364d2348b0c320c448e0fa8e4e8000e14b5c1718e838d36,
0x50df7125a7790de73141258486c5f8738e1595636f817000e18c0f88ca3e54e193a1398491b4312d,
0x4c879001851e54c05d9f5e143048a763df45a81700022470a75bd8b6d56a61c63310c14bd4a5a017,
0x2331113f8c61443800401c34a93f37cc34f0fa001391e5154692a110df384004d9347f8d14b5c1,
0x16d9f6a143049f273011738e13e9364d0c3345a5438fd48d3f2662205c0054830449ff54c7c8013f,
0x259fa08dd7161548641700188648a7264004341752dea6118a62063934a7310de42d924654a25840,
0x45800401c3459553e8004d13234477001a2404ef05d051dd7031d6c62c997a98543ca750d9f63cf0,
0x3453b3b0004e1283b212001164012d4e118458004d9343b0d14edb5001c171a1509a1920cfa4d877,
0x99bf82525490c98b0000ac2688c260023c8f628001704356c62c997a9857d8a763dfa07e21000ec,
0x61d8a5a94b5311c088a7745f14ed39468f1280a0001173d94f8b13b4791a2c13b001c789d4941151,
0x89fd6385572c480de0d1e8cd26876838550007a271bb1e8004791a2c0b0002123b23f686283ed47,
0x310d23bd4049d563ac967e5b545a21464a04c1c64b5172c1388fe283ee3e3da3051d836294f52d1c,
0x5d1160012c4c2278612a3c4000ac296fcb00017a559825e57b5c0a0000555e956600ef154004a5a6,
0x4ed2c3c627848f10010070d384a1553cd3b0015666d702a8fb5996a61d1c0023c8c0aa2a800309a4,
0x839232762332c2e6e96215400525044755e569af3012430000826080d1c3001836296b52d854ec00,
0x6c63f8a23e8c0f64ec633ed705b18b66c995014f7a9857d8a529dd203dd00ddc33018171d2c47cfd,
0x8c043582033000031dd618ca00005528129698c4349274cdc17152d2c11c3ac963c5366d53a848ec,
0x481b04ed6f5ad8b2a18831cd53c1ea18c9e295055514f301085803780e0e1e0cb5b5626e8eb0023c,
0x62192308963b1a6481b04d5692a1dd2800f3c4005c16c31cec000378383532d6d589ba0d400609ae,
0x91a47920f7409072c8b2000cb3989d5b8618411d0016d589ba470008c23c421080018552dea6118a,
0x4f8f04152d63c962954f749c303d084751c6c5357d81f84dcd1849035d542c843586030780091245,
0x6c15f240005c0ec62cc766c9956c430017a05c1e3c4eb5c0ec60d8b31cd566c9929c634cdc1715ea,
0x3ac00620a76114b0898e18ddb754483ac0031d9b4595b620a7125847994b08848639db18cd700182,
0x57cf7001ea4f9f77895f674486916f63d6a3ee3c8c1713c400458eb4f95b674a512184089d572d66,
0x2590218cfb415d7178f7000c7311766c5355e58d57d02000d73acc43c588308a75bc966c5355e595,
0xdca985120001bf701534740088e2948d160016558dbe41c0052d5875d02000f76154b7a98a620c2,
0x714d1694b0458308102e09dbd840a426ccd1422f2d4d9475253f555482303e2328f8e854e1907800,
0x3c4c4635e4305883098e4bca75bc496118b259b1089073ee4d5296873048385ce38d364d0c31ddc1,
0x5d0c75c176140fb5a97263c550023c8c1711400050d9f69d411541e240433dcef4055f4098535ceb,
0x401a14b12e339227082573dcd03cc0000b535d003f53a538df384004b12e344d7001c77212c2d400,
0x7b9464d59e6a0111219163de434cb4214233ed058f23054959551bf472193020c06dc60be1e38536,
0x89a84d4c00018b748a8045b038c00385855bcc030000519586298679d356a022384005ad8362d93,
0x628a8665356a02279dd1528e800055609a65595b575e2688c7300a138d6b6159451958628a879d7d,
0x3a142679a369d45665356cceb519855ad8b748113a000629ca0894a79ceb001e2688e35ad8565146,
0x361ef1f62049cf18fe288fa303e56053dfd3c4004e12a498e43c40062dd2044eb000c73117028582,
0x3dd855bd6b60cf018c7d420d6470f10014661dca5a5483c0d81f4f7000eb5ad8565146045ca5214a,
0x3dc33b9d05149e5519f0de0308e0e01dc584c95185fa3c400609a6509a369d45664f1284d549e20,
0x5c0ec60d8b3559b6414618d27615914216f5811c3c18f358e65b9ba6f563288463e5d28814f50529,
0x1621f278002c9337052d3dc004052d705c414cda279540d60e80e200ec076a1417e9f607c9e000f1,
0x1b1ba6f5d2278614ccf784d6308da869935278004049e4b5c15492f85a1d03c6976a0e08c3b7ed54,
0x5bd6b60d8b63c634210565960470d632cf766d4f70c9e278005c1a638ca13dc00354f0398481f437,
0x48000902414e51b6e5107f92255dc945800355904cd2d704fd000fe2ca3c8c068581fd3e00061591,
0x7192045a4c4a03a001364a9a1401224852c3252000080481364a93040080001168d1288d8d18ad32,
0x4d52f679a8048115042208dcd361ef775d1255c27154a4cc8d414cb1a0937f60f0e43a8c2328f880,
0x740ec60d8b0499f51863645d50883a0009e5198361d8a3b16b5a582699a2650f83f4a828456665b0,
0x27800789d02014660d8a72d6b0899f6501220000615915ad8362c630499f5f822200003a0f10e9ae,
0x41d656f81167d6239c676fe190b0866ec1c06cca835337140907000311e70899f6a0114d5fc4645b,
0x6a141044ee7f13516d19278005206719c006099b5a8860014a530ee19c00414fb2794f6099b674ef,
0x1a6689353bc0018c867b94c045e43a0005198361d8a5ad9442d97581fd0708653067745ca0899f,
0x4e5151e435001282a4383b4f1000350383500133185c584c0a1840059507808e70d1bf80c0619064,
0x5fa3c8a1604702267da835811675ee53dc33bc64354f03987d58dbc6fa06185010d620504f190241,
0x65038001440e1c78192658a203587d0e0004a612184002009e615915bd6b60d8b63ce8415963ed08,
0x3b87d001837b8631e40062d945ac61001863ee3c8a2308fd604a8a94e0f4185a70e0f55159d04448,
0xe07d69d41201424a5790e000310ee18d876294c218800001167545664795ad855198a19dca50529,
0xd4000797c6313e3003a0d4610e1a35047d201863ee3c8a2308fca94e1283cc1e001424a5791f400,
0x1a6311703b18366d465014f61508741c35bd1c03cf0358e6748a26f46c0e0008f2288c2318fe33,
0x470f0358cb3986c6f46f6fc753b8da5404788a17148ff2545f71480001a30e1420e0006099b5c03a,
0x32ce770ca11b1bd3c06f88895765fb08c9e0009517dc525400698c45c0ec60d4f519c36150840d6f,
0xe0008c2328fa338fca2001602794660d8a7f4ec1a1b379c22278006159140d6f5ad1c5358f3acd6,
0x69d45665356cc8051863614c75aca13ac380018a74422200003e438201425499e69c125159927935,
0xe8381555b698c75099e68da72a0a15f4eb4d56b6cd8551958629e70883800038435a65094a679a3,
0xe0001f59e68da70459d1e54a5156b665857f135519197445b30000155826994a56142575d327800,
0x35289600e0fb278c0698c43486360d87629fd5ac865a94d53d8565cfc3d8675a52d719d13c04e,
0x14660d872019f6a16b5a41265df43bd6a30000698c418d8361d8a5ac865a94c615f55a4127d09e,
0x3a16b61546628806a14c3bd993000060cf718cc73a000301856456f5ad835318f1e5f5934116b8c0,
0x2189e1555b561ae31d85644855adb03dc111e49e0009e3009e001875198563d6f3c400528c0435ae,
0x8f2328fa3390081905394251b2bc6800055609a66895b564c740d463858a79ca8089a85f4ef30000,
0x861144d4c43494f4cdc5674296fc33070003b1a668868661992a068001356a02279cf81a1fd58230,
0x3f4b20cc005f18c184383c49e414c043d465a5836296b1a19742d607f54d070fc755f31382216da8,
0xfd882643a3b1693bda80cdb0048a01d1ff592308f2328f8b28cc81902414e50946caf0cc002a05e,
0xe8435655f69890689035f535575a87a94b610c262012258a75a4a0774a10e00043d7a05dea52d84,
0x61a3c8c0503bda860890689ae565037a94b61188048115a564281db7fc3419a0077c0601e110cc00,
0xe0006118b52d6b6145e00038621ea15585241ae5ac117b855000a75d985609580e000414330e0fb,
0x4e64346caf0cc003f9124bd535421e87e002c1c50540601e0e154000e05562043285ea6b8e36156b,
0x2a14a6b9b03a0115adce614227a98837969258ff7744e718551d1ff592308f2328f8b28ce4090642,
0x308960e0005e8176d03f0e90d3b18b43c997a8170013b0cc6331cc4178385e8174d5a80fc3a2850d,
0x8f2288c2312b2338d59a40640566413f2374e515440ab8e9118ec3f0003a3b15f699a25f535575a8,
0x3116a574ef6a1a425855001ea52d8a620990e03f18d5831cc4669794d4b96a0c225838001053ed86,
0x414b3564fb8f230668ac198000e18540ca76218f155052cd593ee3c8c19a2b0380008657d5b634c7,
0x5e135154001555b63cc7310b9690966a1784d4550019b668865e58763c63311352e5a8690961a000,
0x6114b61503198550e90d57da66897d575356a1a4258170006857d95155886386331cc42e5a4259a8,
0x4d59e0cc00560383115b18d8e0e0005295d509d30e0000e90d561a65295d509d30cc000cda005c38,
0x10d5957da65f5034a55d7a94b611e06a988264455a56431dff1d033000330e19a2197961c6331129,
0x679a369d3512db30e1a06e0960e0005a5647fc341d1bf801e901a1101dc577c2a0e0000ccfb3e43a,
0x156318fa3f4e12a418d77062417c66002338d47e8d855001b83c17010c007a94b61188264ec69929,
0x44cb6209d5356080c061e20e10c00681aa199b810cec62ca710c00258656ce233b1703acd514527,
0x514da1c1bd1a86c398380011c580cb80c9d1ec7883866001295499e68da7859355152f10c5e4716f,
0x8343a001a06e09610c003ecf90e8386150354dbf10da6310ec5c18b53c9929e093c0a5199a02599f,
0x68da74d5456cc8018cc7284eb10c5e5ac11615ce7a94b620de5a564259ff3fc341d04e800f61ec56,
0x52c40259886cdec5a5646f9687fe1158a070d1bf075c27143b3204c22cfc138000e90d699295299e,
0x6f43b8581805a0f248c81308b3f0160013b1786331129679a369d350459a1e5455acc1615197f1ea,
0x2164bc180c20e0ecc824e0f1fdc64807735d00461380c0000382d86c30001bf8007c7fe110c032,
0x8380e0b6154812d1ddb740138468df3909b05800719204b4b51de4c3815c4f03b3c91a3920e26c56,
0x515b37b1ce250c15a96881c1d709c5059530d0fc8104c0c15209c2e6f4f60692f1360f1587f3203b,
0x69b310c2d0016a934c772940068007a94b629882646331cc4379295299e68da72585b101aa4d411,
0x6863e8c635156378e5044952448cc9158005422393a3f8fa311545115e1f0c0004a54a679a74d545,
0x500f07f496100a51959f6a0397c0126d5cd7401f068301582e6f49c3349d1da0e0580088e4e8fc7e,
0x27d6a3c0300019a2198718cc44a5356781a000166150329d536fd8863d4d8242d698c43496a93583,
0x310d27c4635018703d8e535fd0e5cd08d784cdc17152d0f4f60e400679a850843258c47c5a418d87,
0x494560023e8fd384a90635c56001a6310d27c46361c9f5a8f0259784cdc17152d0f4f60f400509a6,
0x10c96088c1379ff739681ea040be23159c1711c617c196f4c81a816000568c6331f92c4b8ce6ae26,
0x5e8380e84e6801a0598462d4b5318540d536fc300e5a36a9508583d0b5355292f61d8f5e0631c89f,
0x7a95340c1700096109ac79600590a70d1857fd6905c00004025dd7f9264a92c030781c05c3528833,
0x7fc340c9bf068006150315d5386419000fb669de03dd0500c55154c57d8405da0464ff5ac5726619,
0x700006896109ac4ed473154c801540acf68613106800680ff4ed47314bf12d6e6f4197a98859169,
0x71a03fd3b598c52fc4b5b9bd065ea621645a5ff0d0326fc1a00096108986b1887a8f140c2354e00,
0x2642d0001c6141929d1c5cc4b398da5b9bd1c01e001ea62099591695b1ff2fc326f56e070000699c,
0x68f90b5bf0701e3fc96109d48002205c00681ac258300014b07200680420700054c7540cc57a96c,
0x738c25201a0018540ca754d885356080c1a7941267c19108ff0640029466068006a1b205d700c05e,
0x514c50680006c4b078001081a3fc1a001a93156c06c0002e1101dc52c02a861df7300f04a1906c83,
0x534706f6091a86c3981a00145500c50a8004ec197a94b62099591697fc346fe000699f078fb66947,
0x41930345a58b9230a8000683067c127402a6698012c1e60d70314da265667a8f9615030b5bf29cb3,
0x5b0bf5b9bd1c06f33ce949d50870690aa318cc551f8831513087e0e6b52e47cd10a8008fa3f4e128,
0x680005c1a6118b1794b681ac0c19f6150310153195bf861313d82a3ed9a5e0170001b2cd4560170,
0xb1bd1b20c59d628041e000fb6681a519586294c19cc52019f500127402a001856456b60d4c51cc5,
0x67dd20882303c2e751d91949588c2d0014660d8a7f41e06d9f534a80882372d9c1154c2fcf91d5bf,
0x8d4c67017001a93697311ca33ba177486d1480f888ff794950b8000b5a95cd6e5c0e60b40012ca6,
0x4dd2b68d2905d7c63061580f10a81e615036456b4716f534cb359c30b5bd1bdbf0b84b2a07567cf9,
0x5f18c184f10a82d3ed6a5f485629915182e001702a17d0b4006257b56d900a800625985ed5b07800,
0x5c000cd8462d4b615032ccf90e14c5ec045c0390017d6356c0e0000b5895ed5b57c995f56c0cc00,
0xfb4223c8a23f4e1282a4f30d4006181e5a81e00035288170b97a0e4fb5e55857d7d6356656d8e,
0x79ea52d8a620c2598a7258fb618aa4dd1907800614a76218f4f81e4dd2b669560d566629cb0881e,
0x664aa078004dd2b68d9a1f541558ee0d40050d9f69c7d505a93141e655f14dd2b03d9a7414007800,
0x540b01e0e050008f2288c23f4e1282a4f30e40061979531566297a65d475f16b64c350001e0d42e,
0x3713e519d06159103ca7779ed63d6b691b6258a55a9fa2fc1f5a1ce81c21709c5051c68602b86600,
0x6141003dd25ac9c474e91c0f6160538681e0001e0d5374ada36687d505565159f0e4fb5318462947,
0x615ef52c968011702c8371a18054b07160e01c3a0001e5b140749d003c35000dc2fd3e7a96e6f5d0,
0x5b0997493e03dd0078000d5b64ec3a3713e7a9d06140f5add20d40050147740f903c7574a195ac58,
0x2f185309ea078000e41e6118b1794b691b6614965c16c3713e7404963dfa08c1e000a8298356001e,
0x3b9740d40050d9f079a93681b62d702653e7a9d06140f124ae748a528dbd6916e5b4e607800078ae,
0x1842a0b42d001374ada3505290797c630614f9d003c1267c35299d25ad855198a72c22078006a4c5,
0xbc690c25cdea6141700001009775fe4992a4b00c1605c140782d5e833610ae52d85050005f18c,
0xf5362d64c4f15144c3900100455390f4004a12a9303a000cf370534fa1a78c100e4005b16660c1e,
0x124a4769e3334234f9cc371f84bc8f0e83d1140063dfa08c4300058864750ad058601e0e52f8783a,
0x4d24c11c0050d9f69c97505a24057005d7a4c5c64b4cc5b9bd0e58462c5e52c225b1a4614966c443,
0x4d9349304e0018540ca754df48641212c006105e52d0343d5313e1f541aa69096195a88603a0f536,
0x4a1954c754484700098251a8148002585b67da8049da171cc1383d8cc3a858287fc418c2320a000,
0x2682117e0a84060154001604b7a9882656c7c8dc03452869da04854000471604b7a9880a0c2149da,
0x17c411020284476100008c23e8ca330f6404da4135c5f0018f7d01f03dce15800149506218f39623,
0x33ca314dc21518462c5e52d6c6150343d536fd68530840c82c0a46f67208155a46a8dc334966a056,
0x4b56c148cc33d885b9bd14c9c89410035e3034005e93768901451704c5c64b4cc5b9ba6f56311d2f,
0x864040018540cbd2cd732c58462d53541056800d13e1f03400011804dc040017b4dd314bdc66899c,
0x451015f0117005d7b4dd01671317192d3316e6e963035ea52d8462058149a05a5723e5d61d412,
0x6721e1bc520a5c5321882448d7b017001ea52d84620990cc1b4dd5d6899c149a05a57275dd60480d,
0xf4170000d615032cd7354d506fd0568017034000cc3862c33001a2078c5634bf575314bd6e2d9bd,
0xa1a05a57275dd60480d0018540cb35cd536fd05681a46a86f07896194b76a0c8315ec8612f23c3a,
0x7a94b61188264c206c284bc17000334dda2405704c5c64b4cc5b9bd034177a94b61188264c206d2f,
0x8604e0e83d05c0029c9d621f45341267da782096245c503da4840294ed6b1821e82827075cf09c00,
0x245a87b04e2343d6203a5bdac09c0005d8540d0f54dbf079680c86f314cd4bc27179a46a896195a8,
0x14c913804c3f1536fc1c8c0818ca33034006150343d53541bf0786f3152f87a1619429709c514ce0,
0x68901451704c5c64b4cc5b9ba6f56305c277a94b6118a620991496c769eb0499f75d6881c1d709c5,
0x75c501e188783a0f5361dcb5931dd4f1511b91302c000adbf802190c40b01c15838070000d5e937,
0x8d2f7304e0e83d0540062043629f775d66054007a94b6118a620c275c9929c960796806df881d2f,
0x3c5f7245c5598b03e5d708dda6700f53dd270ca33692f21e1e02c00054a75bc496118b6c5da0881b,
0x18863df70795b75d9c08c150017a4dd014c5c64b4cc5b9ba6f56302d8505496690c23405e4ed6b,
0x5c9b14bc4e0f43a860b001dc50100061573690966c41529c496118b7682206c234bdcc1383a0f415,
0x4bc8787807000040354367da76c1415c00b0cd37405317192d3316e6f4157a94b610c2265d72581b,
0x5cd755d1855a5465c9833e4076fc341d4c54bc0b22087878070020882d4d02c000c82c1c20833c88,
0x1181733c531c21705c004bc6e13a160f43a05c005a54660d6c0353e78de404815001f57d01203400,
0x4f81767da7790235041e7699c0d4f903d524bdd28787105400049da78dd008da8078eb3e508588d6,
0x5adf47481269c0f06c004f81b049e35b183519856441705c0067da70e54106c00055856456f5ac0d,
0x405704c5c64b4cc5b9ba6f56301c152985805c1b615695198a7d01267e1908c7567105530040016f,
0x1c0060d8a5ad4c42cfb8f2288c45901c00004025dd7f9264a92c03058140117c630610b4f14dda2,
0x6144b43d0329c57531537d2000499f10a308f0818ca33054005f18c0a9374059a450075199143d4c,
0x4b4cc055ea52d8a620a742c178007c109be67d63048fb76966148dc3092f0a0070015454d1205c00,
0x7ae0081cc5075c554c26449520540076852170c2758285992f37015000075e93768901669144c5c6,
0x35c15000c57ad4a074800700062a075981d085eb06c007a94b6298829d0b0541267dd7260425a166,
0x7d14d0499f69dc3258917140f2c0628601b08e131820a071664ec806914a541de87a239383d1f936,
0x1c155f18c034f15bd69614070017a4dda24059a451317192d330156150f40ca75a1536fd8863ce5,
0x730110e9ce8593f070008f2288c231164150017c631993c537689014516a3ee3c8a2308c45903400,
0x814326f4426a04e0f6338c41c16cc20761e858884a24c4f50a430441ac732f81e001505491207400,
0x34007a94b620997c8a742c210d2001099f0481e078007fe041f20054d122215287821000346fe00,
0x8583a6b16236d680781c0000d5e93768901669144c5c6054fb5a987598c1315684bd4a0798563ca7,
0xa5c26b08201a0d0780013a1e8583d194297083a135ac81d625a0db074004bd4a1383d0705b3081d,
0x8444d70809070000f16284c1e8601101a0d061ce16c210f52a438c630cdd2e01e001361dc2100065,
0xa76150b7a8421f19f6a1be265f27fc120c9bb070cf3708c520944488b5401d078db321681e207,
0x65d865e56b60d9351c1c0017a4dda24059a450154c5c605dbf3ed2d5a94c61e005981c6218f7a817,
0x1c8c1315684bd4a8121e7382f054005f0610340001c0d05d7c630f10713768901450155a8fb01c00,
0x84c621820a13625041bb02405834050021e858297143a2443d4d9322d64c3895c05c0061d8f51c9f,
0x5e1536fd3171822258304b5a45401508d6a768cc5a0174bccf315f1598510609f638d35349171609,
0x35d1087949549f601c0051d6a7dccc5316806c07000076100d5e85e52d37681b46150f40d016694c,
0x5483d7e44e02400259a4308d04ecf17a891714b0860b40f5362d4073ed054223c8a0ab900ea90539,
0x540041d656f8ca042180252f7e5f607c13834080de13340b40843d020000ac8a6fc10002188783a,
0x24000310759408328c204218024374be0d7d81303000331636f81508c0c801d75500c001fa76849,
0xfb4163c8a2308c45a0318f29d6f12584691d608907595cc329ff0dc10231bf83409550184bdf1,
0x61d8f51ca75bc496100c6c4224bc4e7303d0e80c001ea52d84620a704000370c57a94c6118f29c0c,
0x78c0f04d28931364f51a478ad01c000f536085322d64c6c4d45ac5d7490454426879bf8142f04c00,
0x530437ec090014367da750407464090400c5a8cc0556808d846281b81dc2714a751c4d620cf4f92f,
0x6f1be07c0a715f6084510f4fa4a8d7028001383d0e8a94aa16478b5931525453933e2a2280c0016a,
0x200067da87ec12551bf740eb0312f0600a594648354f0ddd87842571541084b40f40a000cc05563,
0x60d46644093ed054223c5811c32c0a10d07594e7329546fc8a2320253dd8095c509223549e150408,
0x7da802800049a703dcf748211203d2d00a00107594e7551bf2320253dd80948d71409001195ad6f,
0x280033c09331636f2060d83e7148d0eddc53dc3222180294169e200440603a0e018007d80a73423,
0x180032ce5589be59409001856456b5bd1c32cd60192f54a1e02888330ca02406001c302d4d0d20c,
0x7299f6a141048357412f0e84e0f409000fb4163c8c160019465a5fd53dd80248d7148e3596259e01,
0x4dd31719a26692d01d7c6300d3c53e020065a809615915ad835314778de404806001466294c19c80,
0x5c96a645e3530127900600001009775fe4992a4b00c1605004014074dc06404050017a0717c01c00,
0x2ed6153d1d8088c0240051cc54bc4e0f43a730235a9da0200056df701c005f18c034f1141744f8fb,
0x194357d9f69d025058501d88638c229d6f12584259b1088083ed05025d6768230180041d65328c1,
0x96195a88604e0e83d024006218e5bca751da05e0c52595d69008000fb41450565a040c3f01c00,
0x15e1f0283d4d8b59313c54513020008cc3a066308c80a00009690d07a16b5d5dc235c51882082809,
0x7a089028008621e0e83d4d8b59313c545130240057d536fc0856cc1315684bd4a575d3024ff6805e,
0x5f00d6441a5bd2f5295d74cd80240a67da80484e0f43a4a1e59313d4684a3b4d92e806000220adbf,
0x15a24059a019865618501d5f6558d29d5b620060017c0b85001c004c5c64b40601d586150356408,
0x5dd7f9240305804014064dd865e5586155f6558d29d5b6200800001009775fe4992a4b00c1605004,
0x1009775fe4900c1601005019376197956008644075317d0040000402
]

private def chunks_6 : List Nat := List.flatten [ch_6_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_6_ok :
    checkRef 4 10 1023 31 495 80 0x1c0000000000036800000000002ef00000000002ffe000000000000000000002000000000000000000408000040000000000000040040600000400040002021c2018800b001f0000000000000000000000000000000000000000000000000000000000000000000002000000000940280240000000000000000000000000000000000000001100000001000000000000000000000000000000000000e200c0006020e80004000104004100004100104100102280220002200a0080202802222a002a00200028022228810601201218000000000404004864c000000108000000000000000860c002c200a4056734dd7a00000000880820010400412828a8aeaad00006484a02ac0208208209555551554030c30830d5dd5d5d5c082082082199999999800000000008888880080404044a0002c028b2c22882a87f765c080808009440658610400459400000058413abbbabb23b3000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000820430820400428000c10c30d5455c0144d54044445c4015411010110000000000544040400000400000044400014451d155d11105c14410c5010015454404100540001845400194454145480440043fe7bff2ff060e9bd46017
      ((0, Nat.shiftLeft 1 122) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_6 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 130 (fun hT_130_0 => (split_var 122 (fun hT_122_0 => (split_var 126 (fun hT_126_0 => checkRef_sound leaf_0_ok a hT_126_0) (fun hF_126_1 => checkRef_sound leaf_1_ok a hF_126_1) hT_122_0)) (fun hF_122_2 => checkRef_sound leaf_2_ok a hF_122_2) hT_130_0)) (fun hF_130_3 => (split_var 122 (fun hT_122_3 => (split_var 133 (fun hT_133_3 => (split_var 126 (fun hT_126_3 => checkRef_sound leaf_3_ok a hT_126_3) (fun hF_126_4 => checkRef_sound leaf_4_ok a hF_126_4) hT_133_3)) (fun hF_133_5 => checkRef_sound leaf_5_ok a hF_133_5) hT_122_3)) (fun hF_122_6 => checkRef_sound leaf_6_ok a hF_122_6) hF_130_3)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
