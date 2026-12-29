import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 28, 67, 37), [(126, true), (129, false), (127, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x18260d1f60000b32cb5f93c5c57932d176597f0000100803b46caafab45f57f6017c5f97b47d7d,
0x60983439639f9cd85deb7b5ff36c1e0a25c9c0875fc0062177456d4001175e5376013b62177456ca,
0x3e1e7b54007aded7fcdb0a1b79c2ca0017f61ac1afecbb36ca63cf45e56d4dd265dad0b3d29b513b,
0x7e03797a7d054138b8130011558243b29294e1e495ed57fc267eda6464f722089526d6000970a1fa,
0x7ec606994936c8b7e9e704c0090d603e55e8cdeb4e205b56d7002ca4e2d57fc267eda636cf72a5e7,
0xab42c7f5d82a2d664c134a5ebb2a3390d5e580f9b58007904d95ed7b28134e163b55ff398c933426,
0x69a4536d5d578a979dfa3e6322342f524ff22c2f001ebb2a3390d5d579603e6d7000f45e56d81926,
0xbd8f5c5530bc00b599662ccb33d265b606ab42c7f5d82a2d74a5e42c6574ac97111ff814267edba,
0x350f35c12e482b46d5af84d7f489245dad44ec2f25d7e5f1535418b0bc004cd2162c97002c160abf,
0x619375c57945d894ed6f5dd873c02f002bead17eafd7cb054e5fc0060d155dd6b552965c133000cc,
0xb06d80013748586b58005c5794cd33001544ed83550005bd7761cf04cc000bd72489664cd7fb2ecc,
0xb9fd4a617759eda902984c8c9c26021eda0017eafd7c5fec160d3c47d8bb640055133b597eafd3c,
0xb3186b36da4ed6f5dd883c6db0018360980664f44598f5c5655acf6354d9866d049a7e6c9feb3dcd,
0x761d6a902984c8c7ea6021e707b5e74a6de0016f5dd883c6dd0014f4ed88b7000b6172330d4b66cb,
0xa613231fa980879c1ed79d29b7c00b79535c5793d2df001993d18f594f6354d9866aa6c9fe0b9fd,
0xb72ddb7c975f97c54d5062c2f00182b7d9662d53664cb63d653d8d536619aa9b27f82e7f5d875aa4,
0x6f62736e54235fa79dbd000cb37914209fe5816b6d243b6c000bd784b920ad1b5b6d2249172330d4,
0x95000330d43cd76659af97d40079ff2d142b6d628d023091fd760a81adfe85c717ad094a605769b7,
0x65a5f32c1e7fd628d0237f6db501b1912547addc82edf001af34a196c9fe75829a92db001f6815eb,
0x7f6dbb6c0025d7e5f17f5418b4f12f5e1ab6f591b7cdf772016c5406bd0c63963456965adbd00176,
0x94cc922ee0001b119edf5da5f079ff951dc38dd87f68108c67000df805dcb7c006d5af349b27f82e,
0x8199349aada3423091fd7add82a06b7f92995029791ad95cdb468267ede77e8890dd499f4b36ed63,
0x1adfe4a6540a471791ad42657960f7099fb67c7c0de909f5da58e674399464ce6b800045d1f5e56d,
0x7bc0081aad08dfd7add84a654791bb9620767defaf1bb00182b818963d263d16d81aad08dfd7add8,
0x2cd9d6ed6d32cfa63d6044234578237f64c7625485dba7ad296ec00b814fae52d2cdbb5b5173d18f,
0x761fd08e065b56b452e10025485db47f9eb0b9fd4a4a82c5ba916e10015d57910b800053eb94b593,
0x3cd7697c1e7fdef62d96499bb60ae163ccb9a56d81aad08dfd7ac5a1ad299ddf07329a6ec00b82e1,
0x49132ad2b56f6c16eebf6ec006d5af356196c9fe0b8297f6a4759ef002d4b6d404b9abaf467330d4,
0x3d176b3d6d81a5f4a4237f41e7fdeb76217a6800afab45f97c5fd834551f5816b65a35b81bd00122,
0xaeabbab400350f3a69175e56d81ad6b412608dfd5dacf7625f4a617079ff7ae9a0018963ed6b4126,
0x7aebbae583455565ae8d221196b65482ddca6800aeabbaec0060117ae579b5ad049ad419ecfaf546,
0x8d5e376e17da2a6b5daacdf6001d1734e3b8400a6aad626d6b4126b517619ecfaf65f51929079ff,
0x32cd378dd7859f60011564d8e326e2001a56f8d63898f28e19a91d66f80060d155816b81a088d67e,
0x49976b3e5f078577fe347ac237f5f6ae6bb518616c6579520b746089056d72656320937edbe3498f,
0x7460b00166b89605debd7d98045eb94f56d65ebba363547ebc5758ea08cd22de57e9f600189b5ad0,
0xb32c161acdb02b4ad69a4b13a7d8f382d173d18f6f4005e56d822d65da5f078577fcdb7adad85e0b,
0x7d9175b6068228d1b9d155e016c5f600189650fe5b60682296091f863c9f9a4bf741f60016a6f6cb,
0x61acdb02b4ad5f64eaadb7d89651b1b5ad0498feb51adb3d6daf546a36bbae58345519558887d800,
0x5fabf5f17f57ac160d3f4551f5816b821919368d745b15588846119225ad32e642182f002cbb32c1,
0x2183e000a01bcc0559d122264460866ec000be0e861ef4b9786adbb6f4fd37ccc5d16697df6afab4,
0x745016f6026b9564c263228267ed1968dbb000721e2326f400738bd405c10f8478f62d7800836a57,
0x6459b32d14ab15f581778d63f551675c20e861117bdab5d28d4fe5f078247fdf8039bb4b03e9a274,
0x6c1d07d5f50016964a4f325ae7d8004651a221acaadee7d60a741c1002ccb2ebead17e5f17f60d1f,
0x7d40047d87af6bbaf1c1229577d5608056964a354455e704003f0cb579b093201002ab7b9f632cde,
0x7d570b61f50020e861ef4ba8d4f5ab7058e66295451f6325873f0cb37abd5d1d0aee00af1a078a58,
0x59a7ea59bbb05867d5afaf97e6bc00b5ac06252eb620e6bdaf001805fecbb5ac0ad2cd5e6b5b3ab9,
0x3a8fc37abd63574742bb32600af1a078a58704005f989b59f50012e482d883adb6ec00af97e5f800,
0x451f67d80032cde742006c1ac55d1a22a0b001af705c1001705c4f280400861ab70598452ab7d987,
0xaf1da288d834e6378e29741d782aa56b0d80025799c267ec7d98c005958d9f6a3360387f1e536000,
0xae60183a187bc236adfda353d7056a82d7597c1e7fdf6661605dc881b11f8d6bd4654157abb374ca,
0x809566b9f6000cb37ae06c23f801c56c0005a9968d6e070400b2ed6b32cd5e6c161980b3ac0ad2b5,
0x83970a590d58cd8001efa353f6c15f8d63f59d1139d7458e7ea597097e6a091d17350135dce6f48a,
0x5e92249d6e81a08361784b920b620e7bc2f001bb7d4d8afab45f17fafd83b051f66d14581c16bdf6,
0x5b5176bc0060d7b5b96b4557b002855c296599634357b002beb0132b2ec1b3132002b45ecd80002f,
0xa142c7f570854d23cda77586fa0140081b5a91bb0017b5fecbb31866be855c2965956643daf0016e,
0x4f16b5c1143cd9b6bc005b5f6b71825ad147d8005c215348f269d65a0020a3dd67f6810b1f600206,
0x10d3259380000a29b53561969db27fa800b9fd081d6a3df6001af489245c9bb7d95025d8b5f17f,
0x5800350cc65976b823f8016f58df67bd4082d678c4a81a5fd95c2c059fb8d0271a4003726b70e0b,
0xadfda7dd62d0007bdb05019657c8a1bcd03a4d78d239239fa5d027261fb4a5e71fe1b965d87f416,
0x58cc98015d59cd090a312d1b53561969db27fa800b9fd081d6a9016002245008a2d08e35d42981b4,
0x35619231b27fa600b9fd1a1d6504b4001825ad633c0690015025d8b5f17f4f12f5ad701a59b059f6,
0x5a4d03a57457a3f90a311a54f6618882d2d2d2245008a238b335e60505b40adfda7dd62cc006d4d9,
0x18b498b37bd402286f36cd78d08e7e827261fb4a4b179e47aa9a5594d6368b72cc007d96532d96,
0x791fc9640a2d0000b0708d0db0a1fa7b5e74a470000b343d65aa9f67bd40228db239ed7e92979cb3,
0x43d7159526aa8707f46b761fe0a67d2d0db6dc8795a57681e44a6667adff029fb09cb7001ed4a5e7,
0x7d96543ccb658b3001ef500b762d96498cb37a6c595dbaa92b1c1fd1686b9ddcca71f07c5292dc00,
0x7b5eb7fcf809c63035f98bc9925158680002dd5362d7143d0d0016f6210d2dc005c0b3350cc5d8b7,
0x718ba6828c228db35e1b239d87f6600b9fe210ba001a04a5e4964508d0270a1fb7e87d79cdb68000,
0x1b4507f61675d5a2be61765d5380af0028c2286f86e347701130240751f7035a0001933726b73a41,
0x6ea470b06d7f55a294ba0011f621535c4cb34c693d1695d4ba341a07b5294e1e77e8287fe347a82c,
0x575675cd658c4ba658de9b1d076e414adc82ec9a7e40d8d02c1b5fd568a50580034242681ed4a4b1,
0xac8af00176658de9b1d076d422bc0005ac15b6bf2cd2eb71ef6096b2bd8b54d265bd88344c93c0f1,
0x2cc0066c6f501b57bc6da40af340ad7e0a0301dc899ed4a5e77e9fc230d95c13cb06bf499f02c437,
0xafd262c5ba916e06758253cba0012f4f06e5c1421b5408906b75a9f2e80037a6c740975f1c5b823f,
0x5d996a0217080b32e9ef501b736ca97b5f84a44d791e77f259978148b80c01e7d01c00b29292eac1,
0x7f9766dd26a5e801c42936e8f2a5ed7e05d4a51e135e40f6598b8140f40062caf350cc90c5a760a8,
0x95e59099fb6980c36e2e2a5f80504d001707d90f59471001ef4b9405c06f43cd4332435c5651686b,
0x661695d4af8d55d01c005d9932bd983d04d134003726b738af000d490dd885eca4a538135e4b55ff,
0xe03746816001224917205a068202c7f407542c1afc3d1c52eb71b51b582a411f621535c44d330ea,
0x2b46f7e226281dc300ba001ed4a5e7059fc2cc005f17f47d830f400b0471afd2eb2db51b6cda42ce,
0x49acf2b952ae94f000d03316e8182c1b690504b32e92c4eab310dfb0e1274d18847cae54aba38000,
0x5c565036d68bc551027ba11b2540000b06da414153d8849c167ec2710dffacdeb5400047d87b5ad0,
0x44d43d2405c565036d6b41268becf4a4551027ba11b2548004b13a542068d16d5b827044d43d240,
0x350a87623185d5d2ccc9334aa7e23c274bd1728016927b5816b39fc5c43a3e016002068d16d5b827,
0xa41410596e1be35574c9335982a86c7e11f53c9d61cbdb5ad0499d9b3e23515ee795fcac83705800,
0x188001bcd42a05a1adfe8c6800a55d57a8f3945d205001c4001c52e4edb55bce05a9505482c1b5fd,
0x9025c035f98bc1f0728007000822359f95d57ae139617635ae7b5eb7fd1093cdb1b06221e4b95c4a,
0x6285c1c1880069e800828f174b3338be2adf8278e00015e29a312cc007b5eb7fcdb09c2804487,
0x2c189fd18800340cc7b56e22a7e35e1b734710016a5d8714e8e03b69373462228657fe1b7ac62,
0xb41262decfaf529aed461c56a5d86281a345b81c0a01135217901cd035f9a4da7a027707c8497016,
0x402469369e800801ba068f2cdd633a71258620003db2eccb3580ae4167bd2e4f57043d71596d6,
0x462f9000d148008d0270a0117edfa9000d7e62f1892c4a4a87f6811482036e8079da785e9373452,
0x514005a996706e05ad6e8c4d43c56f58c52b6554244005c0520b1fd380a8a4d2c7344085deb7fc27,
0x62dc4a191b56e8f16820a011b001d63109e709f88f4ab0b5fa780170691b8b47226d1d46c0057ee0,
0x5514f001707d91d001ef4b9565c17482c6c46cd73b5a7a00209f68f1dc5d476b12051b001cd84628,
0x301d11e63226211991e77e88b015fe94c2a0580017e80169a73b498001ed260717fd1b03871002d9,
0x3316e66e068202c7f5458fe3559d1139d6f58e7e53d705d11d82def1c52c4a46f2b5f8558a06b86c,
0x4458e46c0037e6d77112001745d51224400408cb33dd0225ec868710001661accb2d7c5fd83244d0,
0x93ebb1b197af207859ee53c00245125b86f8215746e355a4cb33c712246e7b0a4a94710015d578e5,
0x475ef4f4715a8e0a4cec7303f53d6d32e167a9ff09c118be4003471002355755e3958e5bdae47ebd,
0xa00583ada81652b92444160004b1381c52e6d46da4150368d67b2b2869d767400108377ed5000170,
0x20da855e566c45800027099ff098004b93b7bc6d5bd875051f64cc93346c2a9f8a249d77cbd8c85c,
0x5a4a78c45c0016a16170474e07be933b13d7314f5b96d32e165d5e395e59099fb02a7d080297fa80,
0x172355a4cb33ceb4e92b1c4710006e2b1f855c9f6c4bf9545ea01a76a0ec3ac005b96d448cb34d3a,
0x2312b42c3b8f14f32ee05b6350ec005d44a95d4f000370e11a3ac0009c0f7fc91001704749146def,
0x56c42002cbb5accb357161980b3ab9674581c52e4edb57bc6d61e903adfb7f0430989146a601082d,
0x7ece6324cd024385d56b82259464742f5017466d1415b2a89d7e042002358c56e5acc93457329512,
0x265f996c90138001a9d729dfe918296868f9944e1c400b12c5160004b93c551b51b56fa404224567,
0x26db84710004e1b8d31c44e0014213a59126339180e7a9a16c43e55a741b1ae7454b808c040495,
0x9f54b2843300156a4881240008ce46039ea6c43e55a741b1ae7454b809012648b7e9bd0f0178b417,
0xce747283e44c4005c00745cd30101419130f05d0ce2e1ede196490194b27fd47038927ee2d02446,
0xb11e395c26219fb3d5a40cc001395105c6a75ca77fa460c9a16c673559c42051c05c0050817298d5,
0x34c3305c501be59020099f4200a4a4a48c0784a07e22e0b5fa0680800091025fb024004b01705c00,
0x27808001129b4714b1cd90513725ca2f21f26df9035ff80de905c0059d115d20b5ae089f87166ccb,
0x4750caa5ef5bd3f022358c4e05b96ba4cec37e4d3edb1559ae05d74084ce3a28029d422ac5d7e0c4,
0xb1def1b56f162c65090c1b8ac7e19f9889f714bf0f00005d545bd7339833001705d0e805c0010970,
0x5b96b0cc3c5c11d432a93a1ef5bde04fe0b8d86e235fa5080b79a59125e4546ae788080012e4f154,
0x7f9189ec320c4857291c9b87202c000b1fd0ed7c5febf0f54560ec1b0d918fc085a9967063132ccf,
0xb32cb5f17f515835ae3f8e40b8d96a59cfb02c00782a95c12e551b57bd6f9828b398d10adfd2242a,
0xa01d206e199c5a47aac451c33001129b52c7249b2f03200169b32cb5fd835ad673ec31000cb33d6d,
0xb0e3f8e6364bd3c5c11d5d2a97bcce780961ccda2f88934c337f6810b8a4a392c11c33000a708542,
0x251a536842002a8335e50f80047d0c6383c0019264d1f0ec0037c319000d7ddf90c975b5abf57ec1,
0x551b518d6f61ceb324cd9fc950fd5802c000f187552bd4b51daeebc0f8ae6ba07941e50f0004ae47,
0x45fb7e80b645710f6d601c0002c335a9969003d036cbb5a2fb32cd6016db3ab934c3b1083c5c12e,
0x81a345b827044d49000d7e62f1544018a939dd2e6c808001af58407059665c927022068d16e09c28,
0x9828f10dfb6c8871dc200328002d3a16aa0319e87dca002c0028e9e389e3132598b8187e01402c00,
0x5188a195ff86deb02c0009dff7ac9386c3b00020a3cab175f82f89e058006d5ef2306d7ea98354f6,
0x356937343b85dfb7b5a436d4621c1c8225778e21a79d00f0005ba089f80b4b8e0354ed7343b7eda4,
0x2edeb7fc9a7e40d0f00065169328e933961665760202c7f40b3503c4b93b6d6da02c00474e0059ef,
0x10dfb6f93a0f0005a9760f16e822966666c379d00f0003ccd46666c379db742084e92b905d872217,
0x3cccc584085a8080002c7f43c340cc3a5ed5ba0857a965859937a4c7426c5d12e6d5efa60d53d8ba,
0xa00f3af6cf082bb4a6a46d5461bc8a195ffa99eb02c0063d71596d6499722ded0b3d2902c3c8196e,
0xa003d0008a195ff36c6115c8e9703c001995b606328d2a157ba582c7f4b3625f569eb9599262ded0,
0x798373683e0011d381ef355466903e002b94ed897d6bd49ad05dabbb3d290f1466d46d356a469c20,
0x5dacf0f9290f03d001b57bc8c356602d4da9bc8611c0049ad078ecf95c267ec3e4b9b51b48c7ea90,
0x5843d5c9f54b9b511cd5865dd02c003d16e81a350b1fd574e55bc3d58e7e7321611d2e625f549ad0,
0xf4005b998822359f95d730343361678e57964267ec500315b8b8aa7e0140d00002ccb34d94328ce,
0x751dc760c60f4000e00a965e488ab3771d838c3e002089fae173222859eb7fc270a1fb7e837798da,
0x540da7b216731d79faa50f9fb2902638e57761e48884e0003d0f9fb09c2610dff981eb0b5f888ab3,
0x362f1081a7f42b1463c368531840075c4c29e168f1e306a598b806068000b06d7f6900d03d4b138,
0x4dd54b39755bd873c0610b06da4034598f4439980d000138343d034002068d0270a0117edfa98240,
0x2710c3b7fcd77add8acc43002cfb404e7ec2695de3859cc7427a829a8188000e0373dc4e00127,
0x1321675dd018ea5a782010c0078de67b1fa9652b0b5f80504c8b84c001cc75dd09e92b6a1ec82863,
0x2a9388c9500e8da0d0005c8f45ba06822850b06d7f69010c43002ce4d04c000624a4437ec37030da,
0x10d274dd545bd873c1600d06137620a157b0b1fd769c45b941a423f3d06c0f9fc57566a24cd0f5df,
0x9b5d10f4005b85c5acdf3f5129b55d1b52c4e9d13354129e412aa3c724452f03d0000b5c12e6d5ef,
0x3a56e5c285586355751160d884ec34001f54dd544b96f61def3c1601842c7f43d8223557511660df,
0x898c072408000cb6656da15707d5723a96a02c0b001945a4346656d32a855c034000d30d03d5c8f4,
0x2d945a4345d6d6b41725dacf330e9341295ba0682170115ed0b12ea16406d5ef1b6902eab322877,
0xa023c08434002066ecad2e9f8585ed282354a4c0575e77e911231983fcdc2e00b002ccb35860204c,
0x6c9dd7f8b523cda9be602183d00161681ed4a53879dfa0a2340b0ad1b5fd7e29028150300da17c44,
0x79df02c5fa8592b0a1cc8d27f9ec2c2b5fd541b236a84110218f034000dd880f97115d8f9c2304c7,
0xa005a35da69095d444dc3fcb80f8005d8d0330e95c12eb71b57bc0b5b56b34c690f5610d1a07b529,
0x5c1b235443000d0330e95c12eb71b57bd6b1a43d585a0185ed0b0ad7f5f84a4a079dfa7f0c02305f,
0x7bc6da40432d0624a5eb7fc2804670901dc7600d7dcc628043000507925918800a32261a5d8b72a0,
0x7bd6b0f43e0016110e34184270a0117edfa7be405000d22a2f3dc42145fd068430002c1bdfd501b5,
0x194003c10e660630005018a59899e376216ac2a0741b3828430016d34c3e658f410cca5c12eb71b5,
0x7bc434a465899dc760c6a80a07e02d2b5fa980f820de6ac043001ed7adff0a270771d8318a07a1f7,
0x370ff2e00b000340fa06821bb0b1fd585998d4d357443330e94457062198b70af0d000658f41bd40,
0xf800340cc02d6d5acd31a43d585a079dfa7f028232340b0ad7f5f8280c017e80168d769a4257511,
0xf80b001995b6850fc0034c6358c3e8196b0f5618d027046400362f1503fa12776c83e000621be8c,
0x4a540195ef0f80002ccb02c006656d6ec34001945a4344992862d895d5344badc6d5ef6080b0fcf4,
0x772403180d7ddd40f000378fa9b15d59dd08de88710430008a0f0db4a48e7e9e70f0000b0621bdfd,
0x8183c501b57bcd9356988651d6c9fe2d2dc0b9fd6096b75a8f08280168436516932961232349c011,
0x6583e4b940a28707f46b168a8261fea0231428820a55da3ce51758d401492043e001b5b783e0003e,
0x10c2e7f42075a8f0f0007bd401c1fd1ac5a7fa770a5cc9f4b4540db3088772257904091500065169,
0xb7285909825ad673e807001760f0d43cd610f8de9b1d076e084ac54a291d6d6dc356196096b6c9fe,
0x489245c8970d00b63d71594b7aa9260f0d0330e97b55e6512979dfa7f08e501b57bcd93d91d231a6,
0x1f6909640902c0063cd5a61dd540c272241024917ee590280800132ad0d8ad42f83e1201d7eb2c08,
0x7b52979dfa7f005708c102dfd6c9fe0b8050023d8f9c4015fe385b201400304c76c8b6759fe35c2e,
0x8d02802c004518d648c90200037a6c741db4ac08abcfc7b15e2edc890405a308a6f21b835dc01400,
0x6616b7113b8fd6f574e702c005c565498055a40b63d9432805002af78e5902160681ed4a5e7141fa,
0x184dd3846c2cd4102c006096b4503c0016f61c630d0007f42e0b1fe6c8e1a9dda0bc006503d37560,
0x8c421014005bd885cce70f80032cd35a40b0f13b5bd8839d5d649739091418dbc5818b4fa3f499c4,
0x1846f1b13e02c00340cc66a20a156d0bc0b594050f93b6096b0f18f354ca7595e6528f3e82059e80,
0x34c3418d26abd9278cc995e59580267ec610282ca40340019e63ccb34d690f5606616b4ed410d126,
0x5800b0000b0f0fc4ed965bc345c526abde302c0095e59099fb0283e00287a402516e8035c5a0f400,
0x791297ac1c7fe700a01c00220a14ca3742f5b5da7103d0f80902cd4168a8a029b8c45f6fd5d938f9,
0x80c19824006680200840362ca322f018559652979006001d816a17a0020072879f4250d0000f8b4,
0x2e095fea75b2094007f42e0b278a0420064005a5963d1650d1fd0b82c7fa34a05b209c28045fb,
0x6b52936da2790a979df87f259030148b8250000632cde5c5659b1d00645a0d280080259f43e02406,
0x4b920ad1b57bcd8afc055d99502d9a584d40956d0180500206822430b06d7f5bf6a6907629d85eca,
0xa400b001615482c1b5fda40340f93a02de3885db75ce202c0037a6c76c0b002beafc06001224918a,
0x9c0870d0005b96d330d43d1955a971596d66292e6d5ef02e20328dd63dda3f008abd6078d520f82c,
0x7b0540004f1ba5978c4a895db75cc5721d38ec4300171596d69fad0b86cf85d297b5eb7fcdb0a260,
0x80550012ea15b57bc6d66961a40cc5aa35574343d19915043b818265d3b3256f150004ad5036ab2,
0x1000330d43d1955a8e810d3a4add885de4b55ff95e59950267eda61f0f7174003561969dd6a02a4,
0x505aeaee4faf0481a25710c001759a328f26555e340ea5a4438d53a2b4ba7e1e77e8a0010c08c879,
0x95e59099fb13c7c4acf7b55ff7025412000854ca34a966555e758ea5a6318d5603bd6f58d2daf6b9,
0xb81a080b1fd1518a5c1277d5375c45501043668cc350f4121d87353a9e9a7164ec0100085de4,
0x10006696ea1443001765a9375d4cb5b43fa15618d6e0609874ec3f0018a5c1747d5375c5753a00b,
0x66961330d45aa358c56b148f158c05002c10158601acbb02b4b34d8ad44c0100b10ccc5d83f4dd71,
0x84a8a02481b5422b05e7e0bf27c3f0018905c1700121afab45f17e3613c53945629705d12232983,
0x49ecc10d6ab2c063517c5f962516c38fe31162c66e4487f43f376207103f0002c0ae349802812000,
0x6696ea59633bce7581678d417000055c57532ccf05d2e482c7ad1ef3603f330ea66c050017665522,
0x314520018a5c122b31f5b2ebead17c3614e5158305d955a8ca8c59a584d48d56b148f158c3f000cc,
0x33ce81499f150008d24809c28045b99824049c2a035a99de2f100400006d5086e2b1f89889f76dd7,
0x6c8d5a119f164d31b8540b5960700085c1c0700014a623e1db2d0c585dd37e1cd0b67b9802a0b400,
0x60d71b1c58b181c376858816b711148fd620700058635121fd5aca83c52c58c401b542a401c7367b,
0xb4255ac408c5673260b5bc1c000a8121fd10000376207102d002cc5aacb0197c5f9455fec34f231,
0x719a10e850b52225d7c5f9455fe3f5ad624501c000d407122490975f17e5157f4f17162cf458a3f,
0x881224902f25d7c5f9455fd3c5ad7162d143a9628fdc4385d60f5420f8098c64229dbf3b80400195,
0x7b4d7845cd0140097665025c5a427d420a20140083e12010050fd2e482b46d5ef3601c3319a10e85,
0x362c35394560c175c12e4f1b55e571b1d14162c65819f8fe3559ce758e7e014501fdfa7f12c2387d,
0x3c92e4edb560863451635827e8d5cc57a16375e395c267ec4ea427d2881c002ccb2ebe01ab45f17e,
0x5c533130cb34d695d41c7d5944b93b328dd6d58218d639f9cc859e395c267ec4ea427d2880500201,
0x744c0724a04b13a7b4459016932d02594a39f6a6245fb0e02500005b058601acbb02d6ad2cd36179,
0x9f4a20fc00244387ec3d002c478d9f9765e1fc2f002c161806b5979095745d4fc0940097e6a091f8,
0x70dbd22a02529ae024005d175375440fc092443d7ecd7030367343587a2e79de1978e41e80900290,
0x5ddaa370f970d7480a5f6f42401400ab114581778d63f6c16739d639f82f0265f9a824745cd404d7,
0xb00583a187bd2e7d5ab096cc4fecbaf806ad17c362c35394560c170256266d79226358fd5546167,
0x742a5829ac09400450f964817002bead17c5f8d8516355816245009000d03317a6692249d6e81a08,
0x389cc0f40060ab94f6bbaf0881b141289da0bdee8a5d038825731659f835002a381dae0bc00859d7,
0x6b941928a229c254adea094009f83f0f5182213d529300d9fb1bc8a4b0d70edcd100006b1501da04,
0x5d605dd988d55d0952e7be0e5c41c34c1c00170af60e8625f7bdab079ff0d440594d318d634f46c,
0x5d4cb3f18f070000718f7d4cb34d2e6d5ef839334ed8218d639f83f7304e7ee16099e395c1c000fc,
0x60840001765d6d6094005e99a5ba0682127328dd0b1fd026cbb5acc5e6c161acdb02b4130d8ad41c,
0x1ac542564ae046fdd74103d002089f835b843d85d187908895d3d4c0267ec360d4004dd8a54d3b,
0x83a1897def0792e8d18aaf5ab49c3f0d56bae53daeebc2206c504a20bc3d46192634cd22de57e82f,
0x7a340b1fd0bc2f0012e7be0e5c537b753b609834596b820340d400328dd63cfc05d605dc2510171,
0x32c2f000093f0175ac35002c161806b02b43d2cb362b5596cd13035629787d6d63f0175c5755825f,
0x1b94228aa624c387ec3d0002fb32cbafab45f17e3614e515830d5615e2354b93c5adef839165c596,
0xe142974a2792a6088000b0228d25f07822001fd0fca84b03d09c1e7ee5f0d97351036001ff8d1eb,
0x51583629788c63549cca3756b5c2183c4f96ad63460227f43f0d8a8b112c6e59f0f64809dfb1b80a,
0x9f83f736170edfb7aded7fc373e0287e8d6799cc8681c001214bebe01ab45f17e58889362c35393c,
0xb05865b40681a08b02cb4dd260b0d8b358ab412eb3db57be0e4a434b74404ed9960983328dd43963,
0x36c87088005e56d819534982c7f59e665d82a0ca85d8fb5d2904d5d59e3104c005a81c3502f5e422,
0x4f17962d713d005002c16080604c2f54d8b5c4f404c006798f3d02f000d9356193288c2d9de98270,
0x7fa7804a3c2a02a4e94f04c0001595071224918a5d97a4b920ad0d46d5ef838d8b753b0881325d7e,
0xfc05d96581775ae3f5fd3d5055db2d37096ccb365f1301e8d23808c247f5f807c9d2f5d99a081,
0x16137bd2e6297848a27a35f55b8cc351955a8ca37570861da48eb4361c404d79b597c515628fc04,
0xb5abe01ab489e8d328d25997c588d8b056e6555e53a3f60d6b710fba85670b8297f4b3a3c0500004,
0xc013001ef6c4137f42e0ae8e991d104c0075a8f50829199fe3586a04c0083e135e5ef4b98a5e122,
0xb0e015693701cd30c1c000ca854d2a59747116e5ad0737e4d3ecef59e3104e0ea296f6c9bc7f94a,
0x3ed675ce315559136aa978236046340b0167f6800841f0026d746080656b3ed6790432725f903634,
0x13c4bd8a2241366978848df9341c5d0ce07e061b82c059fd50a802adf80849e8e8be1cc130016b,
0x5f162362c35394560e3f934135e6125c81f49c58b19b904c006696ea5822002c7b211d7bd3fb241f,
0x130254dd7262a83094005e6125c5721c57502ce84b95e6d6353d6980ddfb24425002ccb2ebe01ab4,
0x8d25808dfd129d64ea8f290080017262a0e4b9ef0ac005982204ec16196d01a08b027ea5acb586cd,
0x164327e55ea000d338168d02f00212862835e5ab5e0f23f8d5864ca021695d55e5823197e4d079a1,
0xf23f8d3585695d42f4b9b57be13366983d48c0ddfb980260bc005e20f9b512746084e8199045c,
0x98320016d5e6068227eb862279257964267ec4f1f12b358da731ec8682f000df021710bc0509408,
0x858596a1e44e92b95a597a9ec7fdc0368287e95079c187e27d3209c0d0006d5ef232983d6600ddfb,
0x4ae5673150686169f5e37a9ff0a5fe95e59978110a8188f018002068227e0b0167f6e173055a0222,
0x730429fc530fa3c1280d000188d0270a0117edfa901a591c51069fd060000b0167f680380596a293,
0xc92ea29780d0183680d0b0167f68038059a4d2b731ec8580d0023409c28045fb7ea407980d85a2f,
0x130086556a328ce58418069788497102ce8034080012ea0c325c41a0020f84d787bd2e060000bcd3,
0x5d56b45a0b224da3d5ec235a47ec27099ff9125c7ac56ab9587a40b002c161806b02b4b2ed6362cd,
0x758e88d68f659755ac2045a885e6e10fa227900b001784741f7bc58b193f6e64d6556a338e88d596,
0xaa50c5bc0b328f26541302c005863f02d2eb1db57bc58b18d5866986e5b27f9c49367b0b9fd6556a
]

private def ch_0_1 : List Nat := [
0x2ac1211a324007307c005bd733941a000caa59955ac254500d0000b84a835e578452965ac0b00171,
0x822350b0167f567a00fb0846c8cdea51c9607db66cdfe368297828f8e8ab07c00811d77154252e52,
0x935b96c41cb11743381a5554a646a934c1f0c6310442c059fda0021044008d027045fb0cc1100206,
0xb06e7f542294ab7e15c278a82f8e32e41c0010c3a16f65955058006c0115a9968d5165ac11000df,
0x4d955a8ce8c6355ac16645555bc1a324d1072340a096191fa07ec451c0b001b91fa489644b07c00,
0x1800022ccb2ebe01ab45f0d8b0d4e5158302c05062964516b0140002d3c4bc0d5857884a3f47411,
0x598220159e5f9f5b2ed64ba83b31716d5ef84cd9356190199932cd3774470100032a96655945b4fe,
0x444060000100ad15f4045f984b2ecc48897014000040200df27cdf4b46d2b4d7d01c046402b48927,
0x2917c7bd78361619f6104c54572e35354917eda401800616ccb2ebead0d8586b546eb78d5835a167,
0x200083a127bd788413172cd5a65a47ec5a244d438e7d29007000cc37c06489245c89783a12afab4,
0x5c96f352972a2337ad2979257099fb698db79dfa9688c0217143db96293101c0054d2f6285618159,
0x5aacbafab45f0d8585458d40600122490975dabead17c36161ad54590eb78d56859cce440e565807,
0x18000b0067f406002cbb312225c08002bead17c36161ad545ade3558d6859ce501c009f80601ecc,
0x84d787be104c5cf72cbe400d5709c3691fb8f472809ae5216f8629908c1d7f5ff1680f350e39f4a4,
0x1c0001ce59f806018006156a60d1102c00489240197a66a125c96f3a5965d91f2bd980180001a0f,
0x7bd786218e8415373d754026870c110017a66a125c007445886615382d75034006597647d88660af,
0x3129689a68b67206c130020e84a5f7bd7809210521cf401c36f668809ae04c00331905ca0e84911,
0x3129689a68b67206c0e000135c17254cd4a5d716a4f45e60fa002c7f4202a1d89f63303dfb039eb,
0x62990352976a40e83a1297def079ff4c5eb6e52901800b760fa002c7f4202a1d89f63303dfb039eb,
0x629ab45d1a5e4894bc0d0016c58606822358fd6859d1002d22490065927e03643045965d8136211f,
0x7f4a8034003740d024355ad623e63f64dc4456106280d001675a9103e5965816b8224373dad89e10,
0x451155898864e3f54e0b5e40e0020e84a1897def0780d655688c4095ad14456e2589833523449023,
0x5c00f034006540e3cd70038003282d5c013001605891404400b755362d715e4f403c00655680256b,
0x3400b511554ebd63974aeebc325466e1a1961e28520970c16000ca3f590038005d80d5c80e32813,
0x5e52f05985629904921054cef348a417ddc7118858dcb6fe9141cfb9f1030c1c3295d69daa25686e,
0xae94305800035226158347d155ac09705683f40d0000d330df9357283a127bdb1039688c4095ad14,
0x34a0baeebc58dc472d079fdc30fa1f78816001538810d5c5c4590ea385075d5cb70e0b9fe1f0f9e2,
0x598a881c4385cb6fcd7a501805800591633bc1a001ed4a5a679dfc0600047d88059705d2bd3be15,
0x256702c060021204c13001680256e5ad224517a83e1266d72068165d99547d8864e0b05800908d0,
0x20000040200df27cdf4b46d2b4d7d01005022bead17c362b5516b7ae0060463f0341604d7a4896e,
0x4a605791a295e5899c267ec148b8150327d034005c97003c0b0018561980adc08ad2b502400af94d,
0xb88675814690da16b6587922b761dc38c13000d4034130016d0f011002068229708c247f5f87add8,
0xadeb804606821cf04e128817004c005e80b83a187bc237f61089d8a6aed43f6bd5dabb97c1e7fc13,
0xb1d7173dda82008160194e56d4d12834cfc6e5d7165755a616a029b7b05f72cf89460d9fcb405000,
0x17665a5f0201e629908d135494d408dfdb1d9f76058962174d1e40540083e125c9704d6204958b,
0x7919f9600d0019019c08b52e262d96581533f1106ad6d8219390dcf559ad89d1922016000cc0380e,
0xad6beb02c20517a02e0e861ef0397697c1e7fc163500d5b5143f1600540d00208a5dcf7ae274a40d,
0x517a038163f1960218a641353d17186013034005e5974d4f96299345416000fc05c155801300013,
0xa04a228d3905c007ade44a416000ca375640340d002b4afab6532b7608130000d5f182adeb5b02c2,
0x5ee2645609a4cf32e345b608091f8740bf721d39012b11018000d4a5e175b5d8771fd378cb42423,
0x60005901806000ad55eade31046068d4237f5602a2e23501b002beb0008b098b65926b119f96016,
0x5f182adeb50213562c0b0021897c1e7fc1baf80862d356ac18854d23ccd9b88565812a8d1d67f423,
0x3583707400454c96381c0012a4e4562c50b4a45706c0032cd378dcc8581800176654185c8f35c00b,
0x7f5f89f63c0756d0627969c5a4141f002089f81d78e1d741cc358c5541d34ac1d0026933dcc0e9fc,
0x5b60697c237f41b75821001646400862d914d5266ad74b125f67c1e9601b126315741c5823408c24,
0x62990840d272c22002beb02c207e1534821629314d5b962ec74d05807c000218b64535498f26ad74,
0x7eb557ab760811ae23558114069799f822b51150715363abd5d0d1aeebc72946871a178a5802c00,
0x3cd70072be4d40862c1c002b557ab78c411818a87f42c070005e80b332df37d7283a186b4a47bdb1,
0xafac0022c262d9b49935b1170854d23c9cb69d659fe800827c7592aa882c155a4105fb07c00330d4,
0x9f9cf72ce1070000701f06800ad55eadc11822355801a9f8225c22073dcb3841100215349cb08800,
0x28005919f0716d34c2572e7f02a6575ddb0650873c0a0007f029fc02800a6ce1165cf0642500208,
0x84972046beb02c20698a656204d525330d062ec75c4584d0b04e40a088f25b6069e82c7f45a164ee,
0x500b000d2088f25b59b81a7a0202c7f58575922491395c85a164ee02c0002522490130356802e0f,
0x5c0d2089a79e96e4881f6280b002204d57102d646301c5b96d4892432d7207d8b67063648e7654dd,
0x458a65535328dd5c58b590143d17902c00020f362d704d4110000b5e80b00185618080340083c0b,
0x97e5805c1e7fc1604c006299c4d525b1d8b5e4584d1b9b7d95328fc63190054f1580110017202ccc,
0x9e5a76a505038005d99697e5832c1e7fc165b6060720c08c247f5f88a9ad761d430c14000cc5d996,
0x1646319f04d91050df03adf291685d1ad97e5806c1e12631574c95823408c247e27d8f01d5b418,
0xadec2ad80d4892402e128617a0440862d264d6c46ac0e32a15348f3365740865f16dfd159d64a80a,
0x161346e6df5da5f079ff951d8770e302c000040200df27cdf4b46d2b4d7d010050180a36181afac0,
0x5d99597cbe3382415df8749c73209ca91a47f0399016959d1003800afac003535b09224918bb1c08,
0x5400575678d414000cc36d7615e5f04c00038df3f85f5a6918d55d578e54018e204fb5217704400,
0x808ff6b8397f148691a36211902c005a15e8d411001b94a4136400e0555362d790440e001885dcfb,
0x48936024d802c0002eb4362b558409ade434892460ab86b6ba0500e044be4410071d6973a401e0cd,
0x24000040200df27cdf4b46d2b4d7d010050180a5b2068220e84a187bd7808dfd4c61073c0b5e99a,
0x71dc217a30569d2034005e99a01ce9445706219854caf5d4070000100803b457d0100501809034d8,
0x3570154e543dab58d719f4754011e73874740769d40d0010d54d645c67d135ef8414873c6c2f91e,
0x3a9d355ad590db9f4a97b63c4a412041a279dfc8b40c030006d5c04c4db6e5ed4a40e0011f620af,
0x5011609105a63557c07330d490d76659a90317803c030020f9ea800b1fd0805f760a885c0d629bf,
0x5c5793d00700001008037c9f37d2d1b4ad35f404014060296c81a0802c09489245cab4362b5586b7,
0x2058669284d0cc350f46e5d8832d57fe540300000402b457d0140a02c094897200ebe5e17a4d58b,
0x1009f27d2d1b4d7d010050180a5b20602c09489245c803afac0b080783c2c7f5354958bb1d71,
0x489245c803afac0b080783c2c7f40c629701540862d26b11a47ec27099ff330d45d9d895e170580d,
0x4880301c0c6280862c0d66d7665a6c379d000800004027cdf4b46d2b4d7d010050180a5b20602c09,
0x25224917201e0f0b1fd0318a5c09803402340c02b5f8280010000100ad15f404014060296c82009,
0x17cdf4b46d35f4040296c8180b
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 592 59 0x1c000000000016e800000000017ff000000000007fe0300000200000400006000000320320005e404000014804c00c000057540000040044041e44c46446002811320000000000040000020040000000080000802000d00000d000d00200c000090000000000400100093400803110000000000000000000000000104000028000200000004088004006000000080000802660004000044000f80226203832c0000000000000000000000000000000000000000000000000000000000000000000000000108020100830800001787ef3fd300000000088d4500000000d0164000000000000000420000000000000000821000000000000000084040c0002000400080000104c066c6ec280000c0000007ff7ffb81820c01a01a777ff07c777df7ff7ffffffffbb83cd39dc84390a064ba4d10710606fd9d5db1bf2bf043940072507f838ffafc0004000fffefffaeefd0000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000800007000000004900006c00000078407ffc6878254004107e86e29000000000000056000040cf8000000018000000004047e4e0000786007840680005006000026767804e7060006f686800390000003b8683b97276f5d3bd4007
      ((Nat.shiftLeft 1 134, 0) :: (Nat.shiftLeft 1 130, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x5e8e09ec00660d2655a46ec407042008ded9e8009b56258e6e996709c6689ce6a2e97e981152e279,
0x75041765917927b9f80055dd37523c105d67658f57e7b75d9d6458e41e7d00150544f39f0005d577,
0xac31772800023492d9192c005dd7a9edd93804174e3f55ceb958ab9fc0054d549f27d39cfc559d3,
0x4454f804370e01870dc18405e6a18c35283001645955844682001913ad8e5c235a040075e4b92c00,
0x55d4e9f603541515294b3ce83002837925264589752045594a52cfca0c00105d355a829c26f58963,
0x631956e5fd6a58747a8500279a0dc96627a72cd2655a46ec4370423081eda1000109cb9ea7e9fe83,
0x49df15c42270dc508e8647a6d68a6e7fa702b8d468dff041d455957a08ae001ab3506d15237a1800,
0x5294b3ce870028274dd4105d99ede494991a100055a82a080066a84a14ce3498f661c9109cb9f978,
0x5e1f1a280079252646890026d9ba6e001d3750417667b792526468800157539d464a7e9f60354151,
0x7716f36ce56a9d05f05137d8f5c63705c8870e11088126f5f11a28b00192a244180437145c33b422,
0xa3400106010603770e105b98c3528c0011ca2e8a5dd7a9edd5374eb5bd5a644e578573a28008d031,
0x55a6e4866f6ad6258d1153e8aa360fa3e8c7668e9ee8a00153550fca3c00792526268e0014a52cfc,
0x42a94001d77695aa4c006480f7c692001d989438a4400631a96f6108441aa4000109cba1e849c288,
0x9ee9367589429921a238a500072c3ea467ba383770d6e471737716f37d8f5c637a4a341a29367589,
0x9bdab589634454f83e90350cb5f1aa7401814610049bda503970d6e471737716f37d8f5c6330fa91,
0x52d4c43e950014d53d1153c006ae90350cb5f1aa740387dc320f1b97dc0055a82a368f9c26e7f921,
0x63cd23b6964851c6a5bd195d00e4147ba970026d9b96258e7043d55a58007dd219b56258d4f80d4a,
0x7b96e02c143961f5aa97002957919139ceb52d8e80e3c53550544f7a600054d5439e7c6463ca4dd8,
0x195276916e7f023081eda6400a615355296a5ce79f1216463c6ae937558f0f4d28eda96f4390cdc3,
0x95596a5c0054d54a58e735a7c485915d5d57663c6ad5a63ddf348ed6a5bd0e43a70dc17b81474075,
0x50260d5ea8600aa680070dee5b836705fc08e9900295a61d99ee98002975ea99a55d90f575768dd,
0xa691c5cce57f176101c17c423a50005ea7b755d95683c77de1a691c5cd6f3969b001a47a6990a1d0,
0x8ec2ba5c00a51d375192a5dcba61535529639cd69f1216463c6ad8f349a96e69ba4de4755d87703c,
0xa64190ddd08ec14075ea02a238ae22248920019d6458e41e980015f601d85696f3d8db395702223e,
0x81eda700075d5fa5dd67611c0f15a691e2368920e4330f5c37ba3b5b81402ce587d6aa680072de9,
0x786994716f5cce5a58006929c72de9a64190ddd08ec140d41d7aa1d02a99000390e9c37056e7f023,
0x8f18f3498ca42100581a7e8ae00153552969f1218f1ab63cd26a5b96f698a697a77575755d95683c,
0xa5800766899ee940015753a03a28005294b5310f530002ba8a7269455d4e74dd464a9680d4a52e7c,
0xa78007f29810225a7800772935697a7869d00191638eba6800395fc5d840705f108e980017c5cd27,
0x804268ee2403dc50c0107fea00017711ceba7c0072c3ea529e6ada37ce0d0dd87804d27ec3c5e1f8,
0x7c8d2a817a5d447755d93ad0856984621df795606b12345499671ad79ea0001e4a4dd5760377403d,
0xa85d576175581e475d235c8994519c6b5e7a80005696f77d24581234d8b7a84006ada37ce0d0e587,
0xa90005d69f8e6a3001da5469da82739d2a2581d877d5aa800048e75491362dea200296a7aa039583,
0x541598f52513ded5b0207e9fc28d6e70ce314aa70015156aa349aa6002605ac4f7b6a50018b61a02,
0xa7e558e43da7c005017098e339843e4fe255d97c396a80027369274a71bda89a9581d850aa5a98f7,
0x77235a582c7f2240baaa000f75429faa159755d8772350f6960b2537f2240c2a900125aa2a80017a,
0x29e5f1f14fc4f9829e00046019c1a9ea9546a38f6a8aa959a98e29804c70c4f0e5bd7c9a97c800,
0x3c587835a3209f272c3e5de9e9cda49d2a5a8926581d85695d5c23e3de180ad5007a3b7b5ec03df2,
0xe57f16f1012489576a80005f16e70d2405c527416f508db6aa9e002a066d91a68e73ad0865aa4,
0x6920d68ea572e3301a9c705bd5c01249a015aded7a0236ec3ca94000faa05b9ec0796b86126576a5,
0x3c4d361da48369c6f406705a904942804a37e96c7b5e808dbb0f0a30029366d89a90e73acf163987,
0x794009ce74a8960759d8a957aa9d9b626a43acf15ddcb61ca3835a328c00769df56aa70019ba9196,
0xfa7b5e1d9a5a917e1fb8043c7940039ceb420c3620f162dda796a75d5d96b16045523671ad265e7,
0x5802875de448e015c8991f93e671ad79de5001e5a4de50019b626a43c6a50017a7958911dcb76a9d,
0x541513dde7001da75de460d7226514671ad79d14001ab68e0d61cce34aa576a9da59f3795d576175,
0xaa400724a328c00755d87723558170a89265aea89ce74aa000a58e55d9245c5f47d422726aaaa000,
0x420fe8e106010de9170c227c5765f0e5aa8009ce74a8960758a3106010ddc35b80d07ce58896a,
0x125ec131123109952512000ee321a56e179501485fd79000525b5c3ab0003956f491768e6a00faab,
0x6b5de6940056a633dd595fc0031099524c4001d98e43e89691740066aa345082bab2555a55a87579,
0x4497f694f738969131c37b01774008125aa889425e6ac38800565475016056dd65d0c46e1ac4559c,
0x4200066d89a92a53ad08429876398880a0d8f5a320aa8aa6aa725f265aab5f1244fd6f982615acdb,
0x72e7b766911060142000389daa75e4a4dd858123420410b6018902938800725f2844a3a59e539514,
0x659cba7d790029d624eb6397772ea345000394d4aad6f61d248358142c833ad8e76aa1448001083f,
0x531fea294f80e0f55a82629119c9e73897a421c97ca1128de55e575451d5a591228c00768e063977,
0x9b56258d4c53e0355a82444e2388005f17349112002a160d8941d8e5ddcba8ce2001199b66e58963,
0x3814b639965ddcb83e555343d79e3969400388d65e54b79d4d55a035fc0054575451d5448e15bd17,
0x52e8d39d5674dd4646a71b1179b56258d4c5fc0083a0461d174796f9e8e18e573a6a9d6b000359da,
0x348ed655b96eda95fe8a5326d479a49e9cb10dc1080237b57f0016258d4c530005fda554575755ac,
0x461282f97f0017a5fc4272d779ee7f755d938198105d3544d255957655b9a34e26a5ac3880072598,
0x8ded6b00083e04535e753e6d45d7fa09d38f29a79293760417246c660ed694005896353d4f00116,
0xa969380800660d2655b96eda96b11e61e0d795c10184072df20002008df5794006927a72c4370420,
0x809175fd4f80437061c38401f049b9861951a8ce694009b54f80437061c38401f049b9861950b5dc,
0x6954b5328d9b4e7559d375117645e4a4dd8105c91b1983b5a5001fe695f2724420fdcba3a88a1041,
0x7586c57ced75d265e18e646603450113d8b7c6105b016069eb28c00660d2655b96eda96b11e80800,
0x7481c5a2229e800591655550f3880028d9a389a555e8a74dd45294b5326d9f1178f20272442105cb,
0x55d4e74dd48f20f105d61b15f3a4ed75d265e18e646603450113d8662d907c60d7f5a65b0827b4d9,
0x9fe9f55dd37523c105d657dd7639913458662dfd654ce349784927a531a25fe7a000fca2156a7c00,
0x8ac001084172dd67655f9edd7a8c006399166d07a84009e99880a6d349875320e7ca7a001c9109cb,
0x79420691ed1140075d5f7615a788f33695920e63335013059020903749744944f985688ada6029f5,
0x609474555b671ad2dde38ac00348ed61e0d68ea1a8e2b5e9dd5d5d5569e1448e17f18342c4570423,
0xd625268ff101ff2390111dcb7e178a94001004372c40001a33956f60d2442c8340590208d974959,
0x381865d5d58355a8ad7c4492494171a9400a8ddd5d5d57655a785128ae0d61dfb3503c6adf30ddd0,
0x49a6013ea850159755dc448e5609765214000174119d972c3c5e1e97e1f1692a80017aa958e644d1,
0x5695998ea99457860aa813e609884f0012598582608005d125985825d97c396a9001484fd7d60800,
0x7c43c6e5fb0c9d05b9c305574001825d1400018e6459b345016198b6420d7f5a3208d97494057dd8,
0x491716023e0ae3b23101641407488223a0d7fd87101c108d741192569de0131c30dc157408c001f8,
0x8f20f116a513ea375d5f759d8569dd788f35c95998c8c5d97c5e1cb3943d6ae3b7cc37055d011400,
0x2317a6044772d785dd062300079293754415d8e13957872dab0f5f38ec37055d02300055d4e74dd4,
0x7ce3b0ddd00548c001a320d0b608007edf80f1740017a5d447755d9568418ae0d61dfb7e03c50000,
0x9fc4f114003f0e73594f559d37519183e9d4488c49140791d7a4dd5105726018283587351746ac3d,
0x9f0e21159a4666d6294c83d4e53c450027a4666d589635308c55d4e115d3751c98f20f10aa372ea1,
0x144126f4a770dee5ba96471dc1a16f37d8f1923823000551553f44f0025b5865c9765e2b8a354d54,
0x429992b8007919d4c5993ae52659c9108a30019a465219c192751ab595575604fa421132cd46a9d0,
0x5c6335dcdd9415a2b8009ed7572dda374420f5c9955965000028df70ddd370c515ba967729367531,
0x5a41488a1f070337a4330007f72e88a6d740029032cd4349aa7418f2b97a501d57643770d6ea591c,
0x39cd6561d3751516463c63cd26a5b96f45747cab5d0a3a4dd5760410f1608ed1b065c39a9ee02c0f,
0x7043c7a4235d0002b91f4c4576f5856a4d42b8002c5fc5f18550cbb4766a2e8617c4ae000ae5504f,
0x63d518f174002a375dc957dd67615a775e2368ae33574615312a4b16ecae000d4a61fc6a5b969040,
0x6091f4c4a6741856a8d43a4c169c002a4b16ed82001cb2b8ae0019d64531334a96e5bb6a4b1348da,
0x69ccd780b11c1fc8f98550cbb4766a2e96d70d1c0e5bd5c5a9348ae0011f4c4576f5856a4d478000,
0x57e6a9ad2b9b174000ae551f77595f75d264ad9d9b1439acbb474ae00174a8dd757dd8569dd368ae,
0x465219c1ab596680cd5774dd42b97a5d19d775835d5d53955a469e15fa960cc0050d312ec7d7591d,
0x7416e70c352c0002b9175fd659a12b9b26b474bd50d2a5f8ae002706756550d2c4acbb2f9202b800,
0x468ae4797e4b12e1b16f3a5a62c1659c17f2c0004ad4356d602f8d74c15e170b0862225a4e33e4a6,
0x4b12c002709c5659cd432e974001175fc6c5bd653e1434c15a2f92b4b00055dd3106a37595f0bddc,
0x89a6384ce5b1a47b5e0000e536d6e70da60ddd08603569c002f8bc46cbc00041759e49482f77199,
0x4295d890662510b78000644e73ad0a575708f9e05bddca06245c951198e37800069da8251c58705e,
0x8d12c001956a5b97ec004792e5d1175fd6550d2c8fe808d24ba24bc4c1e0a4dda761dc2ad125c8e7,
0x781ab7eccb351aa7417c4b11c4fe967c5dc089c3a4d6f294ae3e15a4b0005d16e70d2c0de3fa5280,
0x9b6669bc8c0ce027244272e7f2c12c2b97e4698045e709c6689ce6a0cc004791c6011a75cae2b800,
0x9c5659a08c471804692b9b26b4752a2f4ae0017e9ce6a23000669cc661c9109cb739781140011664,
0x63dcc649d455e824b000109cba128746800601d75e9817857373c420c5ce8d1922c000992669be70,
0x805fe24e18079ed7ac36896219edd7a4dd8198306ecd306c9e8822b0011a73d855b9c3774545463d,
0x5f1855b9c3715dd1515160e3b8f58f730df7359229dd46f45112dd055d568a4a20d69d53e8f36c26,
0x1194859d2ba5b5865c974b04717e4b2709bd4c8ac4272e8776a9d0c634649cc739782b800725cf,
0x5f1cf2b8004b1cf61512771dd7855a4b000109cb4b157a8dd34b00076a9d53d1283dca629787392c,
0x9ba799c2962c28a76a9d3880055153388b0000ae9b66e9925b66d619714c9765e4b0b09e67049d1a,
0x86093079ed7ac080da258867b75e93761720c1bb06e2019a299804a2e0494306600066278d319800,
0x430007694f5469da596e70dc51523b8f58f731cd648a7751bd55a8f7fa110f98c049d0804a2098cb,
0xae605ad6d9504c3b8497bded0f1bb1002370449000e2199211980055e8a7515454d929f1cc8f18f,
0x39ceb5518ea920355a8279e709ba3d48454229c34296e6491ca59dc8456f630df3e171452389613f,
0x73c495f049001655906638957a08e2001d48f19263dcc38800545525410d198005310c53e0f19989,
0x55a8f7f83f4228e10601060510ddc38401f049bd8602d77293624e74295d2a24ba306847049001c9,
0x4295179cd65595480d0c002499103d4280072dce5e0e2000e29c26e9bd215310c53e0f1244272e88,
0x4314ea2a0f5515362a7c730e2109cf5f112771244296f1240053e0f629cc3884273d7c449dc4916f,
0x73e967715a768dd6591a0015757dd4649cc63d718d90c0012b9b10a0025b5865c9765e125199b54c,
0x50cbb4766a9ad0a4311a109cb389928d031a0070770eb56977768a3658418fc33001cc388e2001c9,
0x9725da3d5628c005955813c4f001b36d19a124000cc452b8499926d999319bd19486705d1659a11c,
0x10a7e72cae0019a6e9ab6f0a34666d9925b629875860e530a300290649d455c4f9c26e9be6496d61,
0x656856edfd6b1c961e83428006e9aba41c05528f54d569f23c63cae724407042379420691ed42800,
0x6ae907015413cd65463c63d0c72440795c14280010a8872d0c001749ccb99a8b90025b5865c9750a,
0x70154101c17958f8f151368b147d3115ca6740cd6a8c13a4b10010a9926d99a6f9c2719a0b9a151e,
0x6e9aba41c055153101c19f0230823c7b58f691e52e4009926d99a6f80a709c5ba9a1ab6a6906f4b9,
0x2ba5d2b800655fba15fd6fd8706a10550cd61a649bd742e4002c65b5865c974b9656856edac2c400,
0x18c4295774dd42c5c910aa372d9d6467d544b96e9a9a41b955103334da6a9d0650a647e5b5865c,
0x101c189423084209edf17b5d71cc1b57dd6880371cc0066d9140cb9001a49ce747aaa20295e860b1,
0x20cc93fcbf20910330c02c40055e8a74dd4551532c27c43e728f0147b8150e43572cb12e6a37263b,
0x9925b6ada96e5bd61d6258d61971c05325d8160e835aa3a4db1ccb185616068730015454e8f358e7,
0x72610a8d9162ccd2c400694b1809c99fdcb108b10026d61d4c53e0e82108725f22c4006e9199b66e,
0xa7d5774dd4a8cb92c4006b040661c17950a001913358b619fd2e4002c557a29d37514b5326d06a02,
0x69910bd5f0c06c771264ace95815b698d75555e8421c62c23345ed5ad100025b5865c974b155153,
0x88c210cc00a24571063f15c007b5ec08929001299a91f0019115dda47cab15c0055dd375041a8dd6,
0x6fd0a7244272e7f2c6649b66645d1e5fda4596684410c13d1f4a56b3acdd5a4578d216a01a68fe22,
0x70c371cc001042f7582f002649b6669be679c11646128465172f85700033124a36f8ae1cd957edbb,
0x770a3105d9a3a7b1cc00806090fd0848a8e5683770cd607d5d860a30002f806090fd080b618a381f,
0x9d0ba9d52d2b80045c6c3a4ed30cf84e56f6f9957ec966ed1e0c1a469a1c7a42328c005314f83c73,
0x35d2f556100604e740e4284a3002854791c34a8663cbe001fe8015535d5b46caea151e339aa2c400,
0x568d63755d52d7028ca3001b411445000a39c271560b10fe1807dc3714be69a732e8ae3395b7ed8c,
0x374e3576240a601534f7445644dc794ed991b9bb655946f8d23c5841b8001042f759d97727b48a46,
0x7dc37140c8d55235ce428516000d23398f69a35548d75555e7fa180fd10000eb958ab30c00359da,
0x6912f4a5165755e3f46e002240a5d04595535d528d40a63c148603570df917916001fe8403f15618,
0x9ccae1b96652e8d3f54d57a01890291b800a151e471ab1b4d4440009ccba2b9661b8c35c1107ed8c,
0x52d702c43f8601f70cbe9ccba2b9a656cce35dfb631554be1006055740e42846e001d5761dc5c910,
0x36e3d6a1c502cc30003f8601f699c536da82f8009c2715606e1b800374c32c4004886e568d63755d,
0x80510000fd35d673f4006f8d2601784e4c300195691bb4a4c38603570c5e395a81be1c178006980a,
0x3954d16a8d865a645a125540a35e355485a001805d93945800574d6569dc0b4fd555fe82e8d0494d,
0x5fd5830d957edb96ed1e691294405a56869358be52dfe80155178d75485a001d5772241b4291be01,
0x4f5961780066845169c9660d26550a6ec5a0004272c739b66f808a374e3fa00b15dd225c23e1b917,
0x4d93e201603b0f265da07988000139514b71b800701fc4486d001da3759b6593d1a400a4d5a66cdd,
0x39d5d890290c2011780044983394c3001be3511228c006ada36ea0d4488c60d8061ce149d782ddcb,
0x17800671ad78dde76c991b40048938179d8771721b99b2006d28d87834c36e9a9815aa36cbf34c83,
0x58e655314f99e0f9a672628691797a501d57655a4d15b1b5454f99b2daa74e9603787b72c4712109,
0x89423081ed691e54718f28c3e84e006a8f2001cb8cc39191ee28c009b66e9967099c80001199b66e,
0x3c8d260e9036ce5221100011135d567515e80d923c98369cdb3969622241424006f9c06a5bd101c1,
0x3ad776799672e4a4419275242459836f1c06a5bd101c11dc6808c2049ded69109000e537c8a45800,
0x3951c6a9d05b9c30a110001bc7029054cfc576240a430804fc0017a501d57655a4d15b4256077d89,
0x624b32fccf34caf9293c0647b1f9ee3b074121f10c00036ce56a8888024a0f8b38c0b300183600db,
0x48938569d877172441bc700fca41a96f4407055674dd408c2091830649ed891a45751c794e763ca3,
0x55423081ed6911c2ed1b4752a2f4bb00060164ca2ec004c9202ecb30016258e655314f99e0f51109,
0x74d1663d845c6400c0002fd6e70c377582877241568bf0011ca5980904bf001bc702906a5b9101c1,
0x9296f36ce5459d3222953b0000c26f9c0b32ed8336ce56a9d0614bf2205470d6e4718048940765f7,
0x88429000ec47109614fc928ec001fc35040705a4080237b509000545b9c33f000601225e940755d9,
0x3b1bc702906a5bd101c1080237b5a4471e56486867e34908391dd70575ee7c23e8e014742000a43e,
0x70e341dc5f5e96d4fcec0024a0c15a755754fc5817cd317c00768dd6583000030359da3754b6599e,
0x8d07f1d80063ca3939773b0003b1e563ca34417217c761d1ee1d800772375697037510001921a0a7,
0x4b0004887f63c6428e405dd27001e5648687523422877415f05dc7f000764897a928ec795921a242,
0x5a53159c004c9e5648681de344c80063c7428d3200030955310001c035d34b4005e9405ddd53755a,
0x15065d07501749c0002d2d8887f00076151c37b80b49d2d8881b4c9674fc7f4b18f28c760016d,
0x3b10b929062bcec0012770dee1fd3206d674fd7a501d54c55a4b5f0419774b40063c6428e405dd2d,
0x7042008ded6911c1d92d3b1221dd8f4417242e4a938af1d800795f4648688d0774fc5f5b4770017a,
0x63d718ce375e1737f0e535109101c15bdd56a5b9080239eded4885f5c877001bc702906a5b96f440,
0x7042008ded3b16f755dc5d9735c8d44245f6e5a917c0036ce537daa740a570c517516e649e53b000,
0x4897a90540755735bce517c0017dfc5f1737715a5bc3036cdf929aa740a570d7a5b96d4fc5f00040,
0x189042e8ec001225ea41501d90ddd06a835098cb89618a41a9691bd0e9cb7b17702a4e1dc001dc5f,
0x938136596b881e412dd30f1e93b16258e6599e695126a54d50518d536491244009be709c4b355673,
0x2940092830569d5761dc50028741aa0d42632cdb86224a41a9691b96f56a0a9eca70a78d00a3b63d,
0x751bd6a4cb6a9a67420086037145d90f9cb3e03d5aa3b87c5024400348eda41a4295d07b03502a18,
0x5b9c3714772458f5b1107b1726924a32c306a9d0569d80a05f000915c9dc4415a3594b574a5648a7,
0x74290244d2459d4648910018f5c633244f8569229017724400194518d891001093f0770005f47109,
0x1780017880485ab0a47617c77470917f0d4101c1a41a96e5bd080234b5ed0a400a59dc5bcdb6a888,
0x24400151c31798f5c63317d805692c468f895e59229d40f6921d80048a405dc5f001cc37d927508a,
0x8d11a0011ca59dc5bc76245cc7359242d805692c46a579642b0f6341d80048a415e90b0018f5c637,
0x1d088035085bb8601c029ec4c40091e346242b8120f8ed4f9be7055552560d74b40095e590ac3d,
0x441310f5d990e25140408800e7fc060160f4b4008ee5314131881fe8441e021ec4c4001443796140,
0x558d56740055552560d76740091e341c146000ab0f6474c40056a933583052d5d9291a4b6185c96a,
0x9a4a860304c63b676116301132c5601dec0801e830080000801e2001c00676709bd6258d4454d50,
0x569832fdd5771d00f426288358ee1836d9d15a11044077b02007a0c02000501d0288354b5d577172,
0x7664a3acdd0ddd02aca20d4268ee258619d102116301132c07159ec8301e020004b0086164a0c146,
0x370a1d60a00042d102fc0074007288116f4ce32ca82ac00731cd648a7751bd0212242d7a9ed77,
0x408080016a1422014000070216ec210019d4b611841920680e159bd338db27d6a8812d0018c2ad2d,
0x74dd4648e9339ce630390845036c56292107ac233b1ff589639954c53e6783d4454d50354d931482,
0x4646944a6da754c53d9b83d3d625963ac0800080484765b8fc70dc50218f5b23d7b0bf0a1d02892d,
0xa40cb4b4008463401c31770116f4241d8005f16e7c469001d3105d991a7b0a400724296cdcf5f008,
0x8614b16dfe16c005bc5e42d5a6012c469465000063d6c5e11c5bd7117d5a6012c469464c4006adaa,
0x4b2485187600152674d74b5b3389928d0760c5dc4a5317297c5011c5b8fc9cdc342cae0d55a578d6,
0x46d1c2b940001b338931002340c680770764897a9ed77765e13accf1058961a018394da352c0015a,
0x7d4234a800501d55d99e471f11891b4752a2f51d000ec6904b5a9ed8880a8f41902dc36780056d6f,
0x7a496764418fcb15dd2290d5a16400755dc9ec2f48a018fd4d2c68d5c2138d42d0fd8f8600a07dc5,
0x3a5556a5b96f4d73a11d700bb2d0ca166733b1a42b9e956dd57703b0be3f164004a95b46c62165f1,
0x3b58f8f63a49dc37b8220340b1d2227c41b9cde92b83b7555b16c007405b4b1924c5ab6a92d36ccb,
0x3f54d5568c844a86f4121c400125ab6f0bba41a96e5bd6755535ce816d928d0681c51c46cae16c00,
0x7c4d45b1a44a471001928d031a01dc1d9225ea7b5ddd9784eb374cf9419f625864160e5c54ba351c,
0x63d7835074471f1a5a8b089c3244191d0003f16e70cbf0a074000714c4ed6ad8f5e23d05dc308869,
0x485199c2712cc29560591441816c7167610630126f474648a88d0d41a0a770d1c5b808001313b5ab,
0x715ec288206eccb0f0937a45b001d67655f9ed22168002a0d429d6e70c590005a0204272c739b66f,
0x1d0007245b8ecfc73dab1dc5b001d57627b57d221c40067611630596f412045d0804074b5cf5b9c3,
0x6f4a80c4005e977420e08255a5310b9be709c4b3562732b84d56ce435c605560c180004894656a48,
0x20ccd60a4a614f45bc5093c4b0440072e34168710ac5b0c441804180dc3870dc11807467611a3012,
0x48117420101e074b5cf3f16e70dc57b0352896c080cb159ff8300607a258627b0b1225695f574da,
0x8f63b0f625100066edff1580c039fc7b0a206ccb36e2027c59000fc055cf4b4590019d8458c165bd,
0x63012740ab4b5ec5b1cd1c411044001663b7643d1640073dab4245b001c3714370e5d06f6070d459,
0x1596c36dec14021164000a0377590b57c310019a649d448431109c916d7c3f16e70c396f45967611,
0x389cc0e56c81dec0845036c56291eb08cec7fd6258e6599d4454153354d931482408600012d841cc,
0x181a9691b96f5ec0683972c20169ff0f1e93b16258e655326783d4454153354d9208cc408c016400,
0x36dec028267703972d6a8762242c5a0ec4b7515a575e9934da248ec6154c40e0f6243b00059675d4,
0x1c90ec458083b0005b3f16e70dc50c5d080435288e93398c1663d8ed8f731ab6a5a44b4a56e5bd,
0x70dc15b8226a0d4691956e5e90c8110003b109cb3885a6ac4174e011443770ced5b96c351296903b,
0x42089cb1a4713956f16400809fb724d4108221a43b000110ed21116027244272c5a106010dc38,
0x63d7117d5a57d808f82b1817a5b53f1a400954e077596180002450b569803d9774fd6d929dd6585b,
0x36ce52229642d5a600f65c16b8f93f0ad7a180650018f5c6331d8001c56f36ce55f29616c88a40d2,
0x7258f5c47617c715e15a57d808f82b1817a5b53f1d4006ac59724691d8d23b690195d6760755bdf0,
0x730d26a465000756ac657403b165c96a86972cce36c766a5bd5bddc0e9c15cde57f03b000e273042,
0x19ff150000edc31945a1c4377416f804411a445731cfa58542443b001ab6a8db1a40072c760e5bd,
0x4fc5600037742010d469105c973d7ca58a2150a736c9142e0715867569803d8f45dd5d46a2151840,
0x5f29637c5b63d7122238844686f4121580073d7ca585b1788a63d718e05f0ad5a60254964601f56d,
0x57d225e975180560005a1c56f151c315842106348042b146546ae8b15000724566ac69740db39451,
0x4c9f063ca30ec000451e4703b669927505472c76109c91596f37ce1145d05f06973411001d57603d,
0x8f6489300d02caf86cda5745b001cb0ec3b0019a808540011e471ab6f1fb6a5bd700390e9c17b820,
0x7b95962046745255a07f8f63b0503d802250f85f0026f9c0b32ec5e0018f1905f5695f8da3e6742b,
0x4895f16c3749dd08f5aa0d59d84e360b02e8843b001c37b85b16c006486875234675560e5c3354e6,
0x485ab6f1c0a41a96e5bd101c1080237b5a44703b168711796258e655326783d4454c5f794f263e7b,
0x80044490ec4272c5a105d38043770c221459a6fa85655b9690327a41100121850511440072454,
0x4799a165a80ec00125ba669be655b96ed0a7244272c5a105d3804120dc3270dfd089877a51e69032,
0x70dc1145190ed9a1143b0026d58e65532678243f4201f489388615a1b95d66ddd8a16d1440046517,
0x17c00115cf7317c449245c45b5e977382505685e001224e58016c00464546684515000106010dc38,
0x384375e20116c7d9ed3d4f1804d15b1b53a1f87b378640017c4485b5e9773815a786506259b5c507,
0x168710edc91526d58e655326783d8a179f2191245e17c349f361c377420d0d5a3a803b0016f17df3,
0xddd0804644e06e120b766d364f9e256c7e5d8d73e8a15ee17178006047d4f464001224d58117800,
0xf575180670017c605453e59c6b4b75d52378d5b19400489386006e190004917c7cc391795a57dd6,
0x6019b4d1e156d121b5f34e8fa0e437740482657b35e1728448001454f46d56d34568e0775961a000,
0x5c4645e8654f46d5695f1823e0ac3200250785961b4006018494065001f21796f1917a1946776468,
0x5e8e05c17772e3e109c90ac600ec000c83b72c427245415a6d58e655326783d8a1204573dcc17912,
0x194007547172c42724671780057dd85683b4e0641b92466d7c78976384e55e1cb6ac42115cf12000,
0x13d1b5ad6addb395607585f72c6819c5f001cf731125c46d1b40066ddd7858330d12385ab661cf,
0x9b5639954c99e0f62848489345e85e56c5f1090872e09168411200072465515356716f17c457c85f,
0x4272c5a1c4418045170c37120001211945c547259a115fb109cb6acce1685970daa7403711400,
0x1500005016854140017a1785119c39766257b8680d0b6490a30501685451001cb7c45a9ecb61a051,
0x145224e15f7606e568c11655d0ba210d5ee05034150080002a0ba3e0b800368cd20c590023391570,
0x4432114496adbc7eda96f5197026d61d639954c83a0d99e05629aa3a4487244070423081ed691e5,
0x4908c5f1c4719ab04400005af020046c1b16ac0400001008036bdb26d6769de780cc5796d610214e
]

private def ch_1_1 : List Nat := [
0x5166ba89ad9b15b5683b381dd58196379db4f197044006adc65f12471d6f0e1d01a414001381906e,
0xb8005683b3595f08c008280501a0f080009b66e58e6599e699c8115e867755d9051c49cc8c9aa74,
0x814b5282342c158302ea34e75344781c320014e26a073fc474058811a278b5595a1337448e75156,
0x42c158302ea34e75344781c32000d88b89b0cc00718db69d7c4496e70da61a9c70e437740400d61d,
0x92137540340017a19dd57656f0c9a8705c50e0400e9d05b9c8384350cda62b623860200994b52823,
0x57c3d0c0f894c6c0d0000dc9b740e93e035698ad5395f8602081e3e5754a0ae283cd893350165046,
0x721a8705c50e4406ec34755d8771760a1d00d4268622469894360320016f568e13e5715b434759d9,
0x6d408011b66dd7c0c8000451945c326adc65f1127705b051d95e86704400710324885b6017c205c6,
0x698cb691ec078208314c9be709c5409ccba1392f390530ec0008d5d08c0069e185bda68a83400001,
0x8314b528450b83b0002c2b650458df74d770f0aa7d847000e711c9c81cc953586a360e114005aa1d,
0x56d2f3905311c00108430e9c96ec67764110ddd0200350d02608de142cfc055210ecdb69a1d11c20,
0x8d072120005389a804ff2a8d21ca340660762501239334ed5931c6b3d448000fc9c2719ccae2e84e,
0x8fcb15383b000400b1bb7fa0c6514b5314a9b66f11d244656f5c4df1228d39d4d6260181caa064d2,
0x2c54e120007197c709c75b9c37143b72e7b5ddd9380cf0ddd0568350d0267850b94015121c910601,
0x7f94c9be709c6732b8ba1355b3e8540016f8b8e1699718625009851001812610612400724418063f,
0x5aa1d69a2a0990b940150b1fe8314c9be709c673500ba1352f39055120008b8e1698ad8602642c15,
0x2242c8cc490020181c3c019e87fda4224ce8cc63095eb124009ed773815a12040124514908048454,
0x1a0715000059fa18c8f751ed078205326f9c27156273500d72b95e144005b0495394d0168d7fc20,
0x8de142c1514449698ad8742052d4a1142e0b800384d05a9a4874518ce39094847ea1123c5100005,
0x72467114000ddd00d44872c4210c3a725bb19c1120121151ff0ba18698335be2a26c813a42e00026,
0x22dd38d86c1780026c813a451000016bdb5020040c9c1125ab6a1c412400719c75f0490027b72c42,
0x50830194001815a75d266197e3bc640017a1145f0005e484809765e9e45e000518a96f384d822571,
0x9b57f178002a86c33a3e1c867001219b54c835a13389d8a96f8b83d17c645b526569803d1542828a,
0x5bce13617119dd380557a094f9b57f19400861a617811974651462a5bce13617119dd380557a094f,
0x5326d9be709c5589cd4035cae578650001e0b1eb0d8168cc6b0008b74dd42a88f33868000114925d,
0x226709c6732b8ba56d5e3e8d7135587523d8dc09095eb13400144651a0e93606323dd45aa231ac20,
0x69a235a8e15b0ad0814b5314a68a6f1341145e5d5fe7c1ad57a084d001d48f0167ac1d03e3b1ac00,
0x8cc6d0015755a8253d119ca079ce74a89608faa70ad8662567344e76598e61142a98f92806500065,
0x39d5d194007500f1ae23698333603d26e3b49151540664367256e739d674198000246b1ac000d816,
0x97a79134000465d1956f5a92488c9b275a63a4650006655c6553e2381da60cc3d17c64a4d6d62526,
0x194001b42709c002025d97a791780017826135219b66e58963530208342c684d05b06d7ac652025d,
0xd63f9831980017921144688a8e918c8f751eb0782052d4c9be7019522159803f8510025d55e82,
0x16d5c9261d40048517250e9360637ad6c0782052d4c52a7c5fc658f06657dd74998e5f96d4186e,
0x9746e9b66e58963530208341e685eb3389d8a875181518ec1503dd4a286555a7244673582749d44d,
0x7621a0f49409e3b3a40d18e207ac9e5accf1440096d619704d755d87703d17c26862246982714411,
0x7ac6309c005b16b41867000e13617119c53001570c1515a4515bd5a0cd2b0f55b8ece414c51001d5,
0x45d7f5966847d7e5b5434b8bc481301546709da688d6a5a4f909c00145d314d6f5a9d88686c09ce9,
0x5de1133d8b144005f96d5a4f9134001083a6f4547fc4d990579b6669bd2109e705d2689c48c09c00,
0x8a14e81d893364765009920090005155d7a4995a574d6144007506b154001815156a3b499e10540f,
0xad968d24a03c6b0021888c267716a3856c7ac220744d1545115e5b584095e82e154004995a574d6,
0x5320d1ec00755d87705f09a241b9768a85b2505e3a52118c760022c360941b8001212656860381dd,
0x5394d0168d8287f000761ad7a1ec7e16d241ac001792118c683a47e0009b260e9340634866d68da1,
0x33cee6e19664e5a03c0015e5b5865c1fc221d87b1f86b4916d16c48120007ad6c078d0691e90f201,
0x1954f9b57f03c0003d26569803e40f0017e980f95695192dd70ae3b0540f131d4845135598b6b97d,
0x1994f55203195569c9119cd609d275198005bc3317c0f5b526569803d14b28154a28305085374e01,
0x1840096d619707f9765e0887b1f92403dd5761dc17c268906e250e918c954866d9ba4b589635315f,
0x9a11f1ac0018dfa338e95e0682a9d3491575fd659a11f5f9432f1300c0615a4eb65977a4dd886894,
0x384d07e96a691e91e06b5bd245d2709c66823048001d57721a17c261d62a2563492c8f6017f19d65,
0x9a04f47e115f96d19ded6904a3bc4a001749c2719a08c15400155a6120669926d99a6f484617ad6c,
0x9cc419d2a2582a762d89344e75dd8465864508a0184001c8ad33861002649b6669bd21155175fd65,
0x1dc890261ac0045d2468c98834d0684660016f3856c7b5a4185219b66e68d6258d4f9ca0d44601,
0x55a8d79e8f7fa048440f1988b8c56a88e2007c0d8ec0f0016f8c48b1842203da686223098511340f,
0x55c0f9926d9984a9bd210885545d6f5fd659a11f5f96d134f9881510363b03c0096d619725d97865,
0x676318456a2100788cd06996c1f9ed01c0045c669b54c128005bce18c57822c5b0b8005e82e08800,
0x6982a0016a2b22009234064868ec0f00048069d48d02a1ac2b0900f15e5b5865c088740b84a1788b,
0x4e313182e9c26f589635115054cf30b80099d525566535e6f9c6732e8ae3e966265490b8008622a,
0x1e96901c3416c5e1eb7e00f0a95d358da121a62b6238301b0563b6742e75051000d83d0c612000,
0x18c095aa23698e9338aa02400385787e02a2a95d360d6369a62b6238301d134158ec096742e75009,
0x574d6090008d24b0669a440510005796c0958409001d5770268602a6989b5d8d80b8000892256851,
0x8f67c0900036033174aa17cce18deb09048499415f8240015a574483684800293144248804d4995a,
0x1ecd07a5a41200049a4b5f96d9802b2e06044d511323b0cc003856c5e02a098242b60c5501521d53,
0x3e6499a6f154090025b5865c974245aa236984803c633a5f82a80f001e91fda4070ce03c0f00098,
0x910b16c23090005500f96d619725d54e7c0900006c1d7a41d002649997f5966847c0f001170b809,
0x1c8ac7a6346901c342205b1eb064138ec070016f384535e171698ad8622383026134158dc870763b,
0x5da2f0a894024000e1d00d42772c3601dff015a3805211043c02424761dc1b026861a614ce95a863,
0x358f81b14b94e0f53d4d9bcf79c271562732b966445644ed371e419001dc0a1d00d46b09a186986e,
0x8d02b1ca533395a545a4215264a6101363b88c0b0900015e5b16d2216a8e5865c1795a6003091921,
0x91219b66496d619705e0900088c4d4995a6015f358f8574948702700053361d31a157a4e52a2599,
0x96e8e5854d8128d144009b66496da35854c8344855d5fa29d475d54645863344c0014fa3a0f12000,
0x4845374d57a4e52a25998d02b1ca533395a545a4499295fa3b05c0b804519917f595434c0bc06400,
0x9b57f14400990579b6669bd211545374c0f5fd575f965a4d432f130659993ac24001cb5e0190904c,
0x53c51001219b5a353d4c8360f68589190eb1d5846598e8dd42148520005374c65559e78ec178054f,
0x9745155d5f74d2614d6d4866d68d4c835a1190510029314853145d317868195567fe70a34069be0f,
0xa8ad204ce090005bce15b17109da6360191083d0925b5865c145220455a57c5e0c12194c5306400,
0xf9cb7fc3a01a0614400385843e08b7fc2472d780a8350fa00090000e83d01a4894e06674aa0d60c,
0x344d03c584148004895a57cd6374309194b574510a9763849872c420445e09121090000d5d080018,
0x19a67fc688bcd85d80d001d46469a39e3c551e780d4d14c009b5a31794f5320d4920f619a127589,
0x2da6a290352c0b002931492145c0d52e8d39d56751910340014c65558519c1e79be3b53c0d83e1e,
0x5e0d002c00a25d4195569c28d9bc48034001083d0355757dd4499d76457e5b5411809d545698ee23,
0x241902e6415e6d99a6f45c5501c0096d61970249765e02dcb1304a0355f498335f96d19d29505a4,
0x5f96d19d654a543690bc3bd30161bb2d5e03395774da61042f759dc09d6f02c00101bb01dd67645f,
0x1042f759dc1315f485265f96d19d29690d0261411b16f3602769819002649b6669bd211551703d7f,
0x2b95b064009fc0b96d619725d0650c55a8da3dfe07c3f88e185a82d7704d4995a574d602c0055dd3,
0x3594b5741912a709c5589ccae56cd7555fe07c3f860190016f600e12f8987f9399c271555589ccd7,
0x5e845089d9014004881902400755d8770090a02f742010d46b09805536180b86fa341f828050015a,
0x1032125ab711a87156e720077244272c0b15e5b584051694e0e04180405000291ce6d9bd2101409,
0x21c0b0026f9c271562732b95b578d702400109cb168381060101c000040200daf6c9b59da779e008,
0x438dc570b863626064000559d8f63b21c1d37e2212c190016f16c6936d211a809531fe0559d8f697,
0x32da42a9e93a4630880012c1c3b5e918c1f000db698197f82c2b63e37d160ac4b8dc608ed85540f3,
0x484771a5aa5a8cb6a5a46f5ea29ce912c5088a3d0780a7f80a000195a82269a220701f7b16c06400,
0x4101c0005920cc140c1c0005b490190017a0ec0b0012257d5a5740b45c09589639954c99d4455819,
0x139ff110c8242609881f001216a8cb6a5a46f5e929c1a3a5ff0720f5326f9c2712ce732e8ae1895e,
0x1e8dc3a959620c7898f0240240014c52a6f3ce709c559541529ce6397d372e8ae5995e524d7264e4,
0x99d4454d503cc1f0026f9c271549559ccd72b966310e4139ff164a90916454d0f090004dd3b1107c,
0x7e22218c8d5a81d37e318ed6c04deb04c002a85d7e22218c8d075e91823b6141f83e030916258e65,
0xe1d0804350f0340980b4895f5695d368191780a7501c089a66a81f04dec7a56c18ced0280069021,
0x6140e000092294c8dc200b013000ed37d6a04c090394c888200780e001d48f08604c0072c3616871,
0x750cb7e8092b54c82807001aa6a4cb064001b42504c005b00c038aa174cb69a225a8138d970380f6,
0x1dc9101bb0283a158116f40b1792257d5a75838151d0805ff0d4340981306521039ec7ada418c10,
0x740350982a0380002d22568d652d5d02835742000dc3f726461005102c000aa185bda636c0a0014e,
0x39c11000170465d55c0d558420f5e78ec0d0000b0c411000016d40801032015c65f1c25b9c30a173,
0x7241c000420f41380e0f551531190104c0052d4c528cd9be7c62e708ecb011e1004c00a4c536454b,
0x1c070025d978115395f499d75fa60644b85201372c1c8014c9be709c56559273454ba04c000fc3e,
0x86225a40d8003f2b5c90340052d4c528cd4057f3cd8b2c090840c82380d0005e035d404c0b0000b,
0x1005102c0074dd40454e57d2675e606440d68a0080e0f071cb550063360d6180d001191b0df5b1ec,
0x5b1ec086225a4fb3e0a657d2e4acbd0340096d61970079765e02d245bcdb6980d55d56a36000fdc9,
0x99a6f155244656f03d7f36d7e595a650cbc48130035d30615713e9384199049bd9483902c001b0df,
0x40200daf6c9b59da779e00801032124057197c7096e70dc5039dc0d5d00ddd67645f02e6415e6d,
0x35d01a41108d2b56d5e35c0d00293664eb659c9108b27801100037a441817e0ca4c436665203400,
0x6eca9049dd75ca057ccd1c23e5c1713d80d00199658d104800431c90c151a763ca68110015713d58,
0x99a6f155244656f03d7f36d7e595a61a9432f130035d3750111721e88838050411f5d0725694b840,
0x986635655c3cc0f00001009af6c9b59da779e00801032124057197c7096e70c0e7700b02a6415e6d,
0x7197c7096e70dc5039dc02c0a0365b9716101e5d9780f5e8237840f001d75695d775858c9a68a260,
0x831ff550b054cff4057f2094c83c110001a031eb030000040200daf6c9b59da779e0080103212405,
0x8a1d698110014c5294b9bcff40670238b083014000207f81d0563b04c004916f5c4df2a8d218c0c,
0x63a500942c0466d1794c490135be1d36da60440004521465aa065bd050cba65fe044000441408013,
0x4657f0240053d4c8045383c417255679d7945013001575389a74dd438cd3105c96455125c406ee3c,
0x7140e7700b0280d96e5c584079740f5e84508dd9a45d0044139b409750536454b39c110000919524,
0x9c1184a124464bc03000040160300c00001008036bdb26d6769de78020040c849015c65f1c25b9c3,
0x40103308060026f02453a28b09c1184a124464bc024005314a52e6f025d49f1918f0cd62c0c840b0,
0x3350f9f1906195e8f20d63806208d97495951d5a57e63758e00e0410f1d061415aa63b0761d698db,
0x83ea47f989334d15758e49a3d5f817741415bcdb1a46a48409001d3750536454ea2a0f551532e501,
0xc849015c65f1c25b9c37140e7700b0280d96e5c584079765e03c110300958963019575594fa3de7,
0x759268f4385f96b805ec105c908440049bb88a9e5a41b1800100001008036bdb26d6769de7802004,
0x9b66e1796258d4c490065bd571955636d4f9ca8f79d1169a0f9cea47f9899d0cd3446aa895d63960,
0xdaf6c9b59da779e00801032124057197c7096e70dc5039dc02c0a0365b9716101e5d9780f04409,
0x402
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 763 87 0x1c000000000017f800000000002ff000000000007f600200080002002000000000000000000045404000004005000000404044000004014404544404044600281732000000000000400000000000000000000008002800090000008000000200080002000003000100093400c8b910000000000000000000000000000000000000200000004400000000000000000000000440000000004000f8022670a932c000000000000000000000000000002000020022000000022020220000002002000020022010c021120412000001319032d9300000000000041000000000010c000000000808088620000000002200020c310000000001010010c504010222044408880000000924444cc4460208000218575ddd585020828828a7d5d545558000104145b3bbbbbb800508cc20880801cf3cf18714417dd9d9900b10332419410435159430454470111000fffafbfaaabf00000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000029000020228800041041069874111445504414570005505240001440400000004018000000cd4444444418000000007003a80c4044404075440c404504400073450243167400400a2c0001b98000006ffff3f97e77ffffff4047
      ((0, Nat.shiftLeft 1 134) :: (Nat.shiftLeft 1 130, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0xbd80078d7776dde4c2f5001be8561b6ee16119ff001df85ddc8504685a196edfe000037f9ff77c03,
0xbe0008521bbd5b58b22b89d9fbdc0085e1974c468521bbd62b666af1960e6bd656d62c67e278c5bd,
0x1012d4c2a566ce60d206988dd1611bbdc0011aa50ce2c0b6f878ef55deb177844b22f90022b89d9f,
0x5c173702fa002f98521bbdef55c22b89e34be2248b1afb9e0e841990ea1c09db470065a0577ab4e3,
0xbd9d6bddbdbe9e3bd6145dc46859de6e930bd8008adb78919f8c564be9b58561b74db20cea9be800,
0x2f7749ba85aaa11a146dc4076ecbbec0066199502fa001154c1cf729cd962f7002e158969b8ee5,
0x194d90ea08872afab4d20e1d30b682862a510e066e93013a5e016530300e1663e4891006cce9f4ce,
0x8b2a46e924b119fbf40075a22672fabee2b6de248a59f8c4ce11833a96fc0021486db55c1af83a10,
0x491babf80058969bf217865d311aaf86c6583afd6bd70bf000666fa4799c6599b65659be8006d5b2,
0xabe1b670abbf570b9edd700f3572ff0016dbf9b08922c6ddb54921b6ea1611afe002bbad9b710216,
0x66d9596eff001bdbf2feb8ae5bfdce75a22673005199b6565bbf0006699496f0000217865d311aae,
0x9da810d2069883e07a3b8f408c0a8a1786145703002dd700513cc50567020019a66d46c0400c0146,
0xc0c006be0e8406536608abead04a1c34838440682eb03749cd73d18c0c0089ef88922c101b409ea5,
0x8b2f86c1e3735cf61530b75ab749dbabcab1960e496d2b55ae155b24daa41423f9043f818430920c,
0xb559f2ad8a5be15471381fadd6ada8350568423d8f8b81d008142d49fd0e7bc560021486f03595b5,
0x1d68899cbfdce5a70199dd0c0c46a94338b2f80b5e3735cf4b53054ec8655d211252abeac39ac9,
0x865d311aaeabe1b670abc0ef88b1b55c1af838655a6e2b96e7b75c03cd5c1580078d55755cdbff03,
0x655d267e64996af65953501d42b59e8c1e8469eb2be5ac140011a1b6d62c6c2bbad840c100015a17,
0x195686521081f9db07001e17552dafd956d264729cb4e3060022cbe1b0aec2da95d54b530afd9b,
0x8761f7d30a0012d51994991cb470bdb555c51ce3406bb48d2f3ff0900307519949482f1081f9db08,
0x89e34be1c2c220e0ea1c0e0279da81c259594a6472d1c2f6d55706f781858e30a705bfb82df15800,
0x804007f9ffbdad7692d8b6adbbeafc159625b704865cec15b58561b6c833ac2a50c62067301c1a2b,
0x475236699474652996380bc429da8207def8403b0161c969f403a89bd8005b17e70a0200201809be,
0x30d7d78103a4cc30000510e60c1800ac6cc38ecc000429d9ef1ba38601e0c1400b9ee8bf0006619c,
0x882eabf2e9b30c3785de604c3002318bdb58552b6cab2bd979b719e68add47523651a099705c1a82,
0x865ce30c008521b6d62c40e2b8c59fbd80078581779db4c10300046859ba491306de248a5b067c44,
0x49130455b767e298c44479dcd779cab5664189956525551996b54005896db8a02b99bdbfaf6118c3,
0x11a16865d688aa50ce2c0b6d55b2b9be19f215e7b4ebab25b0180445c2d2151a918a7db54006f5ba,
0x956d200229b484018854b4c606a67db4800ae6a57342d996d3658606a5404bcff570621527dbd800,
0x721b4aa1d385e1875a22b4abaad42d102a5b4800b499867140b48005fd7c25af62792f65ad20e897,
0x6be0e196bd779db4c2d20019f47924655b176ed25c1b070ad3b442d10219a95d6b48006be0e196bd,
0x1986719a477090025299c1e0463e01c089f705002a5ae485bf80038c40ae6f6002d28b1b56d170,
0x500a8623d8f875090ba81922181a99f41c1500e5722332de64269a424004bc966e66a88e727da23,
0x7c5ef43909001956515a51d113f5101a10494d5628a2300109c15956514642400aa6c16c5e6001d3,
0x51a7200198673094770565223002dc5f109659a231a5597ae0b3c3213623c141402a3e8f475b7ded,
0x48a3d2ea9a0012d4c153398cb30a60b3d297af0b000340802479a3d0529a00085425e64240065594,
0x4a47b6da6a9d40e7be8ab767500085425e671414029228f4bac30009cb05a6b0b21509799c50500a,
0x5f29a659a231a55b82cf25c329d5956512d425c570122b7d077c54842400c170c4b53039a607ad56,
0x88aa988c850d2dc5f12d654e6c2e6031acf7ad564687b7b68ab7434001d636622822f6ab6fe88edc,
0x654e69d553c2c9e32cc20cacf48d1d6e5f49accb0019631a55b3c32981eb5591a1ededa2add9d400,
0x99a3d0267d9d68a1d4cb6619a4f120475040d000b717c32ccb0007b3351b9d400181a99f66b0012d,
0x83a1019429872bd3483809e76a050985e194b91374dac0f208742afb063e6c4b4a90349ad221a0d4,
0x489009ad4f150cb0003c27c474b530654e69800501a5e1a0005b2d28aef88d2248a22c6d5b45c1af,
0x83a1019429872bd3483809e76a086885a196e839758d988a084c2c1339d388d7968a72c140a8f4ba,
0xbf50900216865ba75a224c1de79ebd2ac658394f6bdd35c2fd338008adb78922967e318bdb55c1af,
0x1af4ad1c6a5d09fe6702ed2002017f9ff5a61b1960e6bd706d62c6c10985d2575a222ae9a001d3,
0x7ded2838650f208471f3c3000036d2b480059d657ddb04aef62af0b001b7102cbbf4004ad25426f6,
0xc3c00771197b9d981847830200923fc380088b0bc316977ddc465ee7660611e0c7c820b4a3ec3400,
0x4890929d19741f382266069090030e5a5f7c3e0e1943c8211c7cf0f001af03d1c941ee11e0c8fc20,
0x340005e57f67923474e5c40007de11195af83b0f00167835f76fa11c3400c35d6c3d67595f76c12b,
0x167298253990107291546dba23cd0c46a4aa9b166310c48000580c8f71100123474e562df4342d6,
0x8403a0f21c7c8150e28211f12734064b53094d956e81094b11a902e9d9f0079108f9eec480097996,
0x7291546dba23cd0c52a4aa9b166310c4000058aa93b140025e965cd6552dc4c009cb1094b100020e,
0xc49af846137ca0c0e83c870470571097b13734064c2532c4ac5553171b10001960167294e63948b1,
0x68b15212b0ad1b1c58004451739715001533404d7319e8996b5b9e815536c4c0097a5b65a72c4800,
0x654ac94a63c5b1372a2b67e3109e767c11f4b9b02828cc4c0046f1323f130019c6597f954df25d6b,
0xc4c008ae3167f18001b509e76a31f0c5c007ca0c8403b0f447872066be1305438c484e0192d4c253,
0xe312138064b53094d9503a5298f1654c4d73317c61ca46c8f3419e5ad6e898577a30a439a77be7f,
0x57964b8cf4b9573ba2eac580083a136be13002bdbf6248a713845be6be0e842120e83c8704781815,
0xa2f1a002e158568b8ee523ee7ba12a7019f5ceeac640027d3076e2b6de248a59f0ea1c0e2821a2e1,
0xb8969c4c00b6afa672fbbfe72c07181380699e5209d3054e536e84d732aa8e0a946c5e342a2679f4,
0x21a3da31ac6f9c35471c0012e44ca4c6c001183c82316bf6248a43a87038a0847c66d7b631ab9313,
0x2e4b8969c72b38c4157365b65272671965fd799548437d11210000ac270ce76af5f005667c6c76,
0xb96e2bdc00c66d7b6084b6af7673189cb010ac278225299e760785e7c23dc6c765a58d3c900a4884,
0xa31ac7b9be45b1c00199ab41599c5ec6ef7b85645d5c0bdc00b5ed8b699c9ca5207a3d1d476b9d69,
0xe2820e4438188424ddec602b09c33822767c2f7b915eb8969c724e6ee8ca49b0210001d8868f63b,
0x4922b76f1d001b767e24bdc00ba97369000b5da457800c4e16a95ba49130455b7892290b59f0ea1c,
0xf208ab6750367dc7c004b53066dab6c667a985e144618f061001bec5f1e0020e84daf7de1184c00,
0x38ea511aad0570c99d69c6ddfc8000806130a61c09c38a071e845f77ca105d47b46c61214e3a9446,
0x77f0c0012d4c19b6c667a99d074d16c84000a61c09e777c3204b59b99f1b741df441697df2000085,
0xc7ddc6b1698fdf77b91cc8000459517b9ab8ff1f00222c7c56c820e6bf21214e3a9446ab70c5a70e,
0x68168224e7cf20001af83a100a61c09e777c1137b9d08f820819d95a4657ce08abc1a02a66c8800,
0x38606c90002c4f098b230012ec6cac99b220005675b22c805b4b53066da16c677a99f074d1374266,
0x7ca0c5a5751ed1bc90751ab1f6b23f8f46d8183985847c30004b53066ce676e34c8d2e44f2288045,
0x1b20002e1b8ee4b9599b9ee8701a86919fbde288b1b4c3320806130a61c09c38a0677c79f0845f7,
0x51d9bc9800328bda3325000b11732088255670059ca5ac90001144498a53ab41e014198f65e0e616,
0x6c326003010559c882ad113270019fbde288b2340a61c09c38a0676c79f0845f28332547d2e71724,
0x4b53066d9539a52c9800778e3c9a276f5b7892298c43a870270e276c7a827c211c9f244b8caa3292,
0x85a310ea1c09c389db1ea09f0844438192e44df7c8a205a4e1ca0004b530654e694b2700199b6b26,
0x29405c8255ca400ca19fbde288b2340a61c09c38a0676c79f08452e7ca0cc9728002276f5b7c5a29,
0x9563d0732001c139f7200019fbde288b2340a61c09c38a0676c79f0845f77c8b183169c94f047e53,
0x38f281732989dbd6df168a6168c43a871ba09c3845676c7a828443910e062c653988939980507a3b,
0x6f5b7c5a248a6160ea1c6e83805515a0ab310e0609f1e24e768edf07b9166ee8ca49b0ca000c9dde,
0x2c60c5a4f094f2a4c1db8d3250151f954a539044ab728001de38e34c940547e5529444ab72a0016c,
0xe027c7a76a06117c12e2f68ca3db8ca8001732867ef78a22c0a61c0e01509f1e9da81845f07ddf2,
0xb8b20ca32a67d6c6f5b78a43a8703805682acc27c7a76845f04b8caa32926c326002248a22c0a61c,
0xca0005b22766dd54b72b001bdc5a166e84381930455d924d698eee21d6e4b96e7ca00080613c9ae4,
0xb89ec72ee495d9906aafc532d0030e7661681843cb000cadbdc5a166e93077a3109e767c1137bb28,
0x6df1685ab3a08396e827ca2c19d9f5029137b9f38f328001f77ca0cca19f8b0279d9f044dd0cb169,
0x87dd736800669984811d7ac4b285a2af9860014a36ca2995949c95a3f50e444b836986368006f6f7,
0x5f04baf89731a6a4a5b661800b39537330a6e5b648ebe000da65665289865f04b559bc234c69aa6e,
0x4b58636800b86e3af800b5d5eb89955a6687ce080f02b06a160e443c1a3c94e559940aabe6b61854,
0x5a5f3812080f02b06a160e4438f25382c1e029c5b06af76dab9ae3415220014440fe508edaf840da,
0x669984811d7ada28b9d47894c788000500a8f32e000200923fb8c0025cc6b3deb9a9296d9860032c,
0x82df38203c06a1694f2eb06af76e6b8d054881e25f186b39eb9b9b96d923368009aa6ec29d79b800,
0x61800c39135a5f36180075b2dca32b67e248a22c6d02909e767c12e44d227b9d036a0cb8e0676569,
0xae08b067674df078969939df368007ddf3441e20016cbf99f8b03c820279d9f0619df5a5f77cd10,
0xb92beb5d5eb88da8703a896290a62c6dd9f5b0da00038054da619bdbddb7c5a16ace82a95ba09c39,
0x29137ba3e8fc2336800bddb78c68209c3310c059daa594df07581a821e293a6e002298d1b761800,
0x31d3699966d2d778e36183a87038056afab41474c46110ed85a559baf889e2c21427a9676759f0,
0x6a26e001d6cadd54b91367e288b1ee0a4279d80acba3f7885b93ae71aae5afa8ab8854881691c070,
0x44c547bace0f26ea943a0ae2c9ec2d02aad8fa3f08e6e00208939e2b38000f2a50ae2c67c255be7d,
0xaa32e9b80066d1e4b599abc1474c7088a6e77e7bb85685a5773d470002d757ad8b699cc067b0012e,
0xc6200a4549f72d001df44dee7672c81a0cb8f28001f778a084403c7baa50ae2c67d1e491a16c676,
0x67e288b0296d027af6760c620cb854abc1314a7d1c00047924685b19db2eaa2af6d02b04c52af6b0,
0x88a7b78ee1af9a4b96fc1c0006859f47b2d00070b91615b2e2ca1697dde29ba0844122759ee4bb2d,
0x5a5773d7300027609e2cc632dacd9b4792d665b77567abeda85932f000707c27609e2cbe32dcad6c,
0xb9161af6e211a165a5ba78ac1cbb3200222cc2e4586bdb88465a6a578a6e8202bacf310027bb8568,
0xcc5d644deecc99bcc220479996de29abe8211045051d3cb80ab39e28f81a5a6056be53941ec1c000,
0x13553c56d037de8946d00019b479b76199fcae2278e7bb86be692e5bf2ce00038054706f72f7c328,
0xb40006f5b7af52411a166eb31002f85b19fcb51e9d99595041858400f208aeac997412c25cd5f17f,
0xc3b2c85a7e107310022205f315b2d067f2d7c11eca1955a6547dde28201e4403c859ee1063c9f839,
0x586d757ae2b41d6cc5bd6dd246ea1611afd1c000caeb867f2d05d1e491956c654aa1d34c51918969,
0x7f9ff15ae4afad757ae2b6169b561b0d0656f4cbaf4cec5870000da1c21c0ea258a4290aa2cb3ae4,
0x952a810a767c00a07e108f9f27b910b380000dfe7fed55a561001ba491306de29b3044368001c003,
0xcc4003889a252244b2cf679efb82dfb54008fa3f08ed00021c0ea25ae0298b01767f2d47924655b1,
0x882b195454c2596b717c502d55fddeb2331765697dde28212204c529f6d500206944048ec2309210,
0x685b19d9f0b56a59b8335a6a877c0a44ed07ba6e001d64b9137b9d0b400a6aea8abdb40ceb00a431,
0x2aafc257cb55d90f9698ede28201d04e7d9b80094731b2234779ca5fc9ab3d367a2d50011e4922b,
0xafad757ae2b6161b38380566e67e248a22c0a431881b409c33ac6559daa57c1d64b913c6c547bad0,
0x9eee1af8338b2e567ef8b9ee878da4ccc0075b2b4659f8a22c7b82987027b40389d80acc800b916c,
0xcd00000c56cc8001c21411a1636a6e66d1e6673375b2b67e288b02987015abdd3cca171c00088aa5,
0x65b357b253068b097948738af4b94c41334001109420b7b9af8fb3500031b42207ba7bb8513589df,
0x5c4fa3e800cad9f8a22c0a61c09c3805676a06af029f0cd214ca162b86d757a7b882d80cada66b01,
0x9da2a080a7c29c11606ca1e0753355694c445f77b10737d8c94d481995f002ef5895fbc2f158163,
0x5ecf25800066f329eeda882224792dbe99ac05d5cd2ae619bdbddb78903a1121c853188bc380572f,
0x816ed3e2ee3e00077ddc465ee7672c81a0cb8d7100160bdd248adba858468510377f0e58800ba96d,
0xbb51f6e2057dde223a08442500f2167b843b8e0cbb800128c795432941f232a0cbb4005b57e80aeb,
0x77981bc40047d2e6e1ce816647ddcb442f0002145c5038ad86be2248a22c6a03a870279de817c0f8,
0x3e2f10e8449559612a72bc19fbe1407859e571f8780f189af0002248b2f009df09daf0002c88d1e1,
0x11ace0e015bc1dfc399f8b1b409e767c1137bad0029abb06f00011e491a16ae76b41f07b913c3800,
0xbc000815fc7de01000038055f000703eae1b5d5eb8ad857ee6b9ee8bc0037f8c37fc70001625b2ee,
0x16c3e2ec6faeb845f2841aebc214c75a867e248a22ca01b80a61c09df0a3e8f0004608e16c7dbb,
0x5f87633216c7dbbcb000845fcc7b2800160bddba4928f0020170181a3d60bdd24c76146ea1611a01,
0xc9a222133400124c75ba85abdbf6290561c0eb34002288b029871b40e3287ddf2832107edaf7032a,
0x7ddf2831fbc9b2abf8763303ca30867980a0523d798006f734bddb78a43a87038056b3af7287ddfb,
0x253360003c11e068f4764b913386c9100de8a69232b350019f8a22c0a61c6d0270e0159db28af5f0,
0x4b913386207bac9954542b23f0b41d65a7d94ea5500058a59ecd99a4b0e27518ba2c88220005f17f,
0x3886962f37000881da3f8f5ee459bba30866c2b0a951fa4880b265565940cd99a4b0e21a58b22000,
0x67b374b913386c90b736a959a4b1d48768b6d888000768fe3d7b9166ee8ca5086202a5b27366692c,
0x8b2a802814222117f1226f9b0a3338001f77ca0c841fbcd6166bc43818880ea258a6c87366565940,
0x3958bb51f4cf0003886962f3b0012e44f22880e1ce800845fcca1228b1be6c28cce400056bd6d0d1,
0x6653af5b4345ae8b1b047e9220220b273c671a2b717c5ff36b82df12c6e4833c00140cdb3b4b12f,
0x33016a325321806ac26501629a5040202c9ce0008583910e06ce8768fe3d7b9166ee8c21ab0a94b1,
0x4bdd13958bb51eb7be9160c8d1ac000e2767c3389481ece5f77ca0c841fb6bf3c11f3581839ceaa4,
0x105cd362769fa5b995f00783965b1b8f1401adee679fb441f2841af6b9166ee8ca5080b2736ced2c,
0x9e5f007a5d858d8104d80003c11e5d94c069740085ac80e5cd2225d360d800266968128203c85ac8,
0x9503a89629ae0290aa2c06017aa2bd1acd8845fc6f9af84a5d858419d9f0079108f9ee1ac007ca0c,
0x858393623d079ac94b2398a224a195ae4ac40147c6c000642ba94d80011e4922bc7595685b1ce21c,
0x3c338c6ebdbfb20798000f0cca31c22f547a51959481e8fe3d7b8390a116a90aa94c0601665ce000,
0x72938c6c00b92beb5d5eb8ad81ad9f79a288b1b40a61c0e027ca276a05f77ca0c841f07edafca876,
0xc80005b1e63eae1b8ae6b9f2c67ef847995c6e117f1be7017e798007ddf27b2107ee636bdae701e9,
0x892291971088b13c4c003eae1b8ae6b9ee85828f85af747a2bc75956871bbf6290ea1c0e276ce5f0,
0x455cd72a649c9969565e1121406622213130004685316c408488b10001248adba858468531daf6fd,
0x640f8f5ac4a24e54500ce0008888421000845fcc4ef76de248a43a87038ca318acc65c42166e930,
0xce8cca32926c326001ba0e530c9a1436b260004321326ce2bdacc4409e559d9960141f9ca60c9800,
0x8584685316bf6bd89229c4310002f76de248a43a87038c9a161184785206cd316af710c60279d9f0,
0xc40fab86e2b9ae7ba28f8584685320c4000b92beb5d5eb8ad8c4df77ca0c841697edafc99248adba,
0x845f5871be0ea12ae25d06313000fab86e2b9ae7ba201cb19fbe11e6571b845fc6fa025b601001bd,
0x6c320000389db397c326003200e1f5ce7200021c9503a35441a52767c320000460f208799697dde2,
0xb27340023d220db220006d0d18b2a82200acb000845bec81691af26872540ea25104e90a62c48a8c,
0x7f2c4a8880eb06112551ac0089629b21cd99596503348f48836f2acdc88001ac029164a2a837831,
0x166098cf02740492e3b7b8880031dc4e16c81f77ca0c8416910c39819af1af0708ece0e0159d9f0,
0xb43377b913c18004ab066b00acd1164a2af7bb0928d7cb57060023db40db7bb3744f060003a11255,
0x1ac007ddf2832105a4396bf0708ece0e0159d9f007c8889629ae2c8779cd99596503066d0d1aa00a,
0xd0008096d7ec007edfc7dca40006b8504685b0684726871beb3a540e842ae276061f099910a50a4,
0xb60c315800b92beb5d5eb89695861486e9a32cceaf716338007eee4afad757ae2b61695861486c34,
0x6de290e844955fc000fab86e265ee6b9ee870160605a38943a2625533800158346f4ce3eae1b5d5e,
0xa0838c800033ae4afae265d697f21486c65af6028a5b749e2d76f130003a262558080011a166e927,
0x6dd99adb13001278b5ba74aa4861b2cb00075a17865d311a14ab99949e2d4a9ba76eabbf43a3261c,
0x2288b1b50c61bcb0006c19faee270b5d5aff20001bdc4d9d88b203eae15b5977f21b6d62c6c32c,
0x995956513b662aeaec2dcd1c8cde27afdd5ce00068eb06c5b24ff37001278b5d2cd00066704c8320,
0x86c44895a389ebf756bb0033c9659b6693bcf400655944ef3c001d576d18381ca73e51ce400865ce,
0x4899b16666c8000b5d5e65ed8b6998cf704000fab86d75b55e65ed8b6b2c6c320cf598c12bbce02d,
0x865d36b0460f208aba1b665af8423ec12e1af969b96e7ba0f4691a38943a870d24b91317cb49ad3d,
0x25c964bf3e001db460e072a069444709022081d0a0a3d44040352ad4fe6bce0006762088abb75a17,
0xcf2c3002d1b4c40b0c0088b0988e529d9a10b93daa1b09add3152c388c00ad6ad1033f0017c5fc4d,
0x81a6b3800e44a5328b38001cd76f3849dc8b4400af5c86d2c39ac228181c8f9ac86217cf9d666223,
0x25a6a885eb6a8006a4609ae870880e81add072de8fae06b1ab67a184f8966a8b69a8b6001214f4ec,
0xaa1b1d02b72e80074c1402a178f4ba2e8004fdd36b0d48f42494daab352f4f9eb25db69ab40001b9,
0x4885999b056619a4753c48104164005f04dd030500222ce1a1345959da23c16dc5f04d2d922164ba,
0x3459588edc5f0b6158000f20897b3fb0ed18b633721b42e9d685d2e44dd36b05faa23e6c4b4ade6b,
0xe1691121486daf194d284059865d636622822feae6a597abd7342d721b4ab6d39ac2203a5328921,
0x8f521351a1656d297ea8108289f85900056c4f205b1fb68e258a2e4afad70ea1c67ee257997b6255,
0x9973c67998b82dc5f17f2589a450b4b7edd164007b46c81230049c9960b40022da1dae17c001f4d7,
0xafad7b899757ad85a459164006f5ba49cb4002b95b1a321625ae844956b10ec62b29a91805917dcd,
0x7f99d882227febb2d8002d0597ef326762088abb1640074dd688aa50ce2c0b459cc99d16400b9034,
0x995227aabb001f72e8ba001be6e1bb4a2230016d6c1227a9f57c2659727c739f30d64b2e80057f32,
0xc62c89d6f785d5749a8462235b5b0aedac6cad0b10b36ba109fdf27c122b0c004a1526be10739f2,
0x74b39afebb6342d6b1b2ab6d14ae467ca0c840190e40f8f6d1001af6d60eb1064b4400112258a5a3,
0x7c03273a504b8bdb4400b46288b1a36d56f4ae466a1f20a61ca00277c28147cbdb440067e27785d5,
0xea29728ba2e800472507b843832e3c1400b45b08a22c68db589e4675429872bf0e0270ae76a065e,
0xc152867df2841c589d6f6b9d2544ba0016db45f7c15af6d60e8b19f6c2275bd22755d26a1f587118,
0x88c298716d9782773a814b8bdb0c0067db089d6d755d26eccc54ac300216b0e145c4ba6f9bb88e24,
0x462bb9fdac2ce3eb44006a5c5b0f056f96d6c1b58b2c3001f77ca0c842800f5af7c246b0e248a22c,
0x6b1bb8f56d03db2ab4408919f0b627755d2b16c300305489be6bdf05b5b58b19f89d6f785d5749a8,
0x819af94d28059ac8f40fab44007629a003b0fdf097a3a739ee44ed1002c3b45f2832100e43d6bd28,
0xb4400b452b489be6bdf05b5b58b19f89d6f785d5749a8462bb9fdac2ce3eaec007c9ec8321011c3d,
0x4b8ca2e800892288b1b80a61c5b65e09dcea052e2f7200011c941ee11e0cb8f13001be5b5b56c22c,
0x8aa03712bb0019d65e2088aae2e84685171b0ebb6a6d1c4df77ca0c91a800f5f0c81b05b4cc6e229,
0xc80001183d8517191abb6c16d331b88a52e32ac3002248a22cc81b80a61c6596d09e812f55c781f8,
0x8a22caec3107e206727b9ca52aec008517110e4694ebb0ac1aa96bb001b86ee29458ca7a54798d95,
0x2887b6c553a99d4285d2a8a387d1f85273800227afdd5b0c007ddf27b20c842807c2c385b205b5b0,
0x8a22cce338002145c705c14000cc31b4220a95ac6727b9ca6394a640be819dc2a871f0b0db456151,
0xaed1c7b9e9d004685171c4f4000216c16d0ce19f6c2f85bd6d6adb88a53011220755cd672ffd0000,
0x6d62c67ef85bda89ff41755306add28faae0200e99b410022299e5b021cd8f9306af41001a9716d1,
0xbe16f785aed09d573622bfd9cd0c004b7276558d98c677291bd08004ad226f9af83a107a9f05b470,
0x94d7191870d0e288b0298703809e819d9f047cbd5b5bb332ed44ec78d1e974a63aba72672c70019f,
0x8c330c6208f6a56727b06a7296b450021491971d10000a61c0e027a06762f5f047eed0004611e14,
0x6a1aea01f0d1a14d117110c7094f43b1c00b40237ba3d4e113729cf73a579601ad18008a22cbb744,
0x1a754b08f62f16cbda1343000bad03417ddf27b20c841af4a1acb1e160e5bb5b74567ef85bde1,
0x88153670a900222c6b1a000396edba10d6d4c2536cac409e767c11fd0e2267272bfe63739e944f46,
0x8225305a3dc680fab41d0b6807c11f3296d6cb43ac1302f5c6748a96351ba1087336dd8ea7d1681c,
0x2a4006f4a949d44718a90019f6de290ee1c2a4382a4006a5c5aef46001286b34685aaa1a0470f606,
0x7a63f98c0f88a72670a9001d3b96afb9cf4b75ae3cc5557747000a9b1ef84931d785d263544abc64,
0xc1d445bdaed2000853445c569b89ecd1ca9892288b2ed0a61c5b43809dbb85a76100cc7c2ad44dee,
0xbe2c0b72da96c32a4003e96d7b1b2d17486f4b46e8da67ec410c3394ea506b45002c7be11e7859b,
0xb42616b07093745001286b0a911823858396ee3dd15d3d1eaeb899c9ed699c971948daab04207e76,
0x741e93d2dd958f36559456b450004608c1f85839d1569b8b47b96e73d1aec7f45001df44dee741d9,
0x510a9002d757ad8b6adbbe8a96a6807c3453eabbd19e18aca900345853445c4705a6e2d1ee545ae7,
0x4913067ecc8a22c0c6bb001af2a6e1af8fa5a6e577d71852e708cf46bb1f6b2d07b9137c2806a5a8,
0x8949d001d0945e9aeed757ad8b6afad14709ee4dab9d3d180099e6606b45002beb96e7ba0f46ada4,
0x77d7185209828461c6167b9d981839b409dd18fab86d75b5ec7a55eb6263b69ea9c92e6722011480,
0x73f465bd9f4799bc1f47001ae6ad15d18008a22c0cc31882a5b0d9c9ef082a4007ddf2832102a605,
0xcc29872a50e02706a769c1f0d2400be348031d29c1307a9cd99348002afab0190b6a5d20002a6f8,
0xd200083a101c348d2000892288b0a984031092b18ec3ed2800815df7660a9474783a101c3488a22c,
0x5c713d240011ad085b485c60b10ee383348000dad25f3812087660bd2af8d2347d159b9ee224b5d5,
0xd29b85b5b08a22c0c6206727b9ca520782f9df4b00229112206727b9ca521081e9eb4a00214c1616,
0xd21ac6a74b36b40479248ad9566dd278656992aeabf38d1e0e739cd6c0174c6c85b44a11255d0000,
0x1c34599e08755f3b21691103a76655cc747002e27a6e5b9cf46af3849130be1d5cce67ce0003e9e9,
0x83a106d0299ed589985819c0ea2b380034783b4b66e7b8892d7574b00267755304b5abc1d6fd2c00,
0xccf330022b61af88b044880339eea5d1608759f382b4c001a9ce34b8ad86be2278a22c71444880a9,
0x369b78a571d2844881a99ee05d16087cf3300338d334bb89e9b9651b9dd96ae05491307ce0875745,
0xb4216ccee1af8faaeee55c6f5b9e2b3d1ab5dd30c30ed82d583bced002d757ad8b6afad01d0cccb4,
0x171bd5778af0cd00006aebb49171c3177ce00081deeb42bb5c60b10ee3833330012b471eed2446,
0xa61c09f4a00124c39b10e21c0ea25b202975622aa017c38005a577be4d2871d63543a55634778d5,
0x8304311e163540011a16ccdaf83b38b41ee441f0d00da355df465d3d2a2bc38d5001a867e288b277,
0x88a0899c12c380081e0b7bae38304311e16ba000b86be3eae5b9ee83d1a4356145c74081e0b7bae3,
0xab99c2ad5cc08006adac56d4f14eafab8abd0000196af74f0e741f382345ce000441197d61c758d9,
0x74858aba66671cf14159781f86fe03d2c00ce169b8ae5b9cf4b74f3d023e7bb02d166799810c46af,
0xc9dd2bf6aad380010676cb42ed356fd05246ae3e7bb4bd2c006f5bab134d002275bf41786dd49145,
0xc08fa5b6d16d62c489f07aa52d2e16d3af8d052474aafabaa405e1c0b8389db41001bdc62fb75530,
0x266958587291bd480077ddc46751000962792fd400090aa46cb4f0009d5c4edba1af6fa0e84070,
0x565e071e1fd54006b855d51cfd4e3f03e5b739cd4eb550034599f528300f0e63dd500073c504db53,
0x8c19e40800d4755d5c00755cd96f56001d276eafab99cd560e8423e05e1c7d58d1935273f5314063,
0x489707a9b58b252be1e1616ddd5930749ababb4f6704154f577a663990067304d28592a55f840a2a,
0xd3dabd600088aae755d24c3590027294b5698e6410553019cc1368288d927e22a80dc4d6000b45be,
0x6d1b856185b76deb81a29ca63990a254dcc13638649f8408007875967272d63564c1d2aa9b85c185,
0xb7ae068a7298e64738a290d53169cc286a58e0be7e1572f8004092b471e9d622bbe227892288b1c5,
0x7a66473b5810e0ca082488e43d680081a5076758002f889e248a22c6d2235c1c26d58547158b75e9
]

private def ch_2_1 : List Nat := [
0x48970615b58b2dd6af577a664739cc90c74d6e06765937e22a80d9e71e304080010c248335b0011c,
0x8c2de6f9b84ad0200170615c2b7800b76de8c00040a162f9e1d659c9ca52d58414c32754f5ab45be,
0xa4c00d5d91d70006f9b55c35a001c56c19164400781f88d757001029ef0188b59caef88922868ae0,
0x408008adb7bde248be31d692b471c57a558d719e68a72c065298e64130a2a095310616135cc28693,
0x96930c9de974b51abd8dd09bd1920e919ae6f985a4c00409bda4f59bee7b75530c9dba74a16bf6aa,
0x4b5959481e8f410a10bd555ce9959654d5c751f88e2840022cbe3186f718001e1d659c9ee72d5a63,
0x88153670870004e16e5e8f5966ac5353b5d00182a104e979969ca5207a3d04343571e07e238a1000,
0xd453893e460f0298221c09c38a0a7611c6894d8dc681619c8733684b75a89f75d4c1ab8f63a1681c,
0x53a52969d12a01e058b08e1568f70a6f010841b35b9ad21c0021de998dea656726515a68b5721c00,
0x8400fabdd12a238a6d56c29ada100085aaa21dc54a1c6771309184e0f0298725ec48270e1969da72,
0x92dce41eff06a3d0421003eaf744a88e29b55b0a6b5560004e0f25ec49962c27253a5207a3d16c10,
0x79e91264b905ce146ffd145b8f5560019667222964b07a99547e902f69b0027253a5298c1e7a449,
0xbfc1a8f410d0d5c781f88e087001c570d285c1dc91829870270e2829d8430e653a129b9c95694a63,
0x45c0021dba4c115559516eddc5c2466c029870270e2829d8430e653a129b9ca5298c1e7a44992dce,
0x21d9b9ef0166a208892dab9a2d5d914a1dc91829870270e29ca09d1750458191794dd72c18c52066,
0x9c38a06960c8b094dd70030168ae08c2de6e22385928101dcab6460561c0a556001bd6def78922f,
0xc480005828a929b0001003e10a10006599c68a2088a59b81ea656304b6de6e12847ddc32a460a61c,
0x9f6450d6751d58d709c65c11588c518eb5d002de88e9b8f68488a67c4a8a19c5e46f430000d03a10,
0x17a08b783c85a231840006a3da12ad1021688edeb745b16953d7c0005828a9b5e0022299e5bc49ce,
0x99c61d83615c223858400f208ab7436a35d18400708bd57361001e07e238d80004c3277198d4e061,
0x7ddeca4e2b61b18d6917be227892286d15675e7294a63969e9d451691829870270e2819d81ed7b5f,
0x73a099c5e998dec55b62858068302408248772057d5f3973630004110e82d880081a0b7655600102,
0xd8b63001f77b20598f517a765002077a55699047831ce09020921dc815f38225c069f59c3640025b,
0xbde2fd8dea656726519c68a2088a6fd5d5a3c970202057dde28227006a6f00252d8f6581f6485956,
0x9921673843d6e0c08248772057ce089701a7d670d98007aa729c19c8801aab84583024c4766001b7,
0x8899c9caff73a71d9e0577368858478302408248bfc0010f5b8324808368001f37d65cd9c00d9b64,
0x8192eda0458309908242d98009bef88a2ff7df65815ea9c9df4b99c88099201702000081de955b66,
0x524eb3598bda800be22789228101a2ab6e002e30a376a001df77248da4007df65815ea77ddcd45d9,
0x921474036a0024361500db0006f6f76ea2f455a23f35756b6b0003c83a400521cdaaf727e2f68b57,
0x558458302408022da6057ce081ab6a7ab672000048b6a85b6bbe2278a1a2b8230a283a9036c2288c,
0x73b6a85ac86e8800036411e0c9c42408367da605da8008ad862019b9ef0166a208892dabb6681de9,
0x7b25706b14d9800d9956d98001160c0902092365000fa18480d659c9ee72d5b654c207bfde955a64,
0x656726536b672f8892da6e2e45fb6a0019b9ee208891eabb59759d361b18465e974365d9b5ad61f7,
0xb6adb18599db0001184485a20daa52958420bdd09d81f07a476ed706c2246ddfbb6adb2fb6a001ea,
0xd692b7176adb6e47426799a567a9955292d2c36a0036cdb5b7bde245edb0db400be17e891b8db400,
0x85bede67e2488c08002dd6a1abb40081427f4690e3a1efb500800368d6dbb90f6d0022b61b18,
0xbeb596727294b5698e6495930c9d53739d02846111a166eac81136d819d902140b24e264ed47e008,
0x6e985b75abd54e8002e440c61001e9da9e1022e440ddf771d981b6885847830200936902000b6adb,
0x2bce800008d451c441bed6a2c7a970c61e1186dab6f56be930748e885b4fa90466adb1d396f02000,
0x9580085ac611806831dbd602460420da656002da67622965d57a99565122535125694b3fdcf48266,
0x5b1be68e284ad9f6e2b5959ea65594cf15a660f15f2560025299663739cd959bbd8a06549d976d81,
0xd5400b46d42d127859db11981d62fd8a5df771d9813658825104a55d3c006def78917b6c2d40017e,
0x4ad226fb5a7a97099663739cdda9db6ea1660406833559580049d52bddb2b136a001dc7660690820,
0x8c75a4adc5b534f001e13a2e495b5147110605bed69ea779db5c17e995bd73b6a958007a6566f74f,
0x5c19e3c6329580089da38a19f6c2335c1b8db800b934f7ed6c6f9a38a12b67db88cf55001bd8b6f7,
0xda5f11cad664cc678232d70000219795b55676597a99565122db9bd8b5b7bddc58915a6c35c781f8,
0xcf6de67a30b835c001bd8b5b7bde248a63111098d691c4af58715b0d70458318267824082dd47520,
0x8935a6e12b40800b6adb66d9ad72fa479869ee2011102d99020019767620d7227db9a38a12b67dbe,
0x621c6f58d3460ec1dae5bc08001df7735176606da21611e0c09020da5dc00102b9355d3f18be1fb,
0x41a9300304ab9d2461cf72a5798c6765521a4c00186dabeb599ed9c022727ddecd5a5ad0a934b727,
0x98edd738a116a434804d67989d08007ddec63693666ae7491873dca95e6319dea655945694d52d48,
0x1184d01a46a5438d3c00616dd6a05a916430f03d832402dccd9f74f0011c441bed6a2c7a98567e65,
0x7e0ff477515c1b08a22e68a2e000f16e232d440099663738a15355252367634d787014d3dbe6ee16,
0x71191d4400d47556f9bb4aec66e2c600170616dd16a43135927e1c189b5500342d3f510015a53522,
0x6691252dca7522e7aa6598dce2852087998ab9d254ac66f5276def78919ed452b6fb5a5c36ab1800,
0x91a6573952915bb8583c020006f4988a5276df550022095412d4400b6adb6762088b39756939599b,
0x7840865ec6b9181779db461ca7620481a51d44ecd55fb5b1be68e258a0451120c67e4f091217cd95,
0x30800056ad66256cf1a134676621ae1be1098024d54005f18f3c6c60019a6613b958009590240800,
0x949e96711393ce04e885ac1b10b8c2d71c97a2378da036da37001594d501d70004752c678c27328b,
0x872450e355d54009665a67418872e4605fb955be88ec6858448de460e237001ea6553dd700098e59,
0xcf59b8819e48444b8230b79886fa23858d78724610015ab755002e4605fb6fa2385846102460e83c,
0x25f3c48d41474e532a0c98024d5400d726598dce7a5198df55b697cb91fb3c58f8dc00d56db67704,
0x745350012c309cc135a1a78c20001566aad6613e480a8dbc001142483369002da5f2e43c57a6019e,
0x551354f941405350019867b3faea843826744875a181e4d63a4d4003c44d551540016e7bc508d935,
0x9d9013c44d4e5c97a22a80db6308004053e4bd9e7316e899ef40400405d13958c8d9f44040048505,
0x404c20576fab6b7c2704308009659dadcc2308007a9954b9214150100263982597a59c44cc24d5a1,
0x89f6e68e258a19f8ce2d8ddc8709285c1c688e16118409183a0f21c97a550e1ce91755da60694c3f,
0x4f8006759b66620888449183a8703805682ab445326060b653522b02bc664b111688dfd5d8c4d400,
0x83a20a9655b14236703b832434b11d739077519e997578d595521f17d987504009183a80a1caf415,
0x2657a91f3f9549183a80a5eaf43c361f6001fc1122093255d4418999540019a4d53e119fc11033,
0x336843426767b578dc63611871345d4e45d0006e7bd8cb586318c004b1cc1368b8dc0047d133fa36,
0x2e4b9ae96a1f673a367aa6396a59949e90621c6724192d5493cb39186d9fe7d0e0270f208af645,
0x1c3715704a2ea6c9c6454c15045d67620964447a9959191f8d83a871057382797a900acbdac02b,
0x85a6694ee36eb51811151b45d00220964447a995652465683a871e07e3570e19ea0a32475203205d,
0xb8c6d811d467842d47578d65f95de87a9e94d0630005d676e4b9960606e926202956460ec1883046,
0x91253521b2068af60a3d52c5b0ac00118440ce16882a5955ba6703b0608b831154b11da0a5363588,
0x1e07e2328e62a3185d0002b1759a18e464f83a8719d6659b4d6208883809eaea0a76050453240a,
0x197309bd8b5b7bde248a631d682bb6979b919e1758f601c37157d50cc62691d48d3e650e59482b,
0x1241607a4193c6daf46e96c1aa123d308007384e92c6e002da5e6e4679a217672475236025239463,
0x6648721c00b92e6ac8c2ba4c2001ea655949c91f671a2888bdd5e9ca41d441d4c3340098e5a949e9,
0x118440ce16882a56727296a520682f10a76a081e07e100e4108f463002460ea1c0e0279d8cd30adb,
0x1b44900046112168827b672b29cb605391d7466367a38875e97a1b94dd0e5b9f16b61021c0018c87,
0x205b3395da91a039503ac28490019a21e460ea1c09c15336637a4499064f1ba6565b01b92e6af6e9,
0x1b800b6979b919e63c5d18c0070dc55c128ba9b27193045463126da5e6e4679a21754348e7247580,
0xb51815eee94a1b21ba4611887859ba1b8000ea1c0e015a0b2f1a2166e84381930456b21d46d02a3f,
0x882a56727296a520682f10a829d83907c1e8423d040810019a1badb6667b881171106e002e4b9960,
0xea1c0e28221ee4b9960606e9c9c751a2166e8438191524c6d8ec49002db6651721c00118440ce16,
0x439ef15c006599c96487001ea655949c91f568ca781043c6951b8006f5b7bde248bc4918c6e20646,
0x1ba6396a527a69b07a4f8f4756207b21f60571903284a832969541015ce60fe67add4e8e9d114238,
0x888ca8325e0c9ce94e450405700263968877a760539d12a238c29e84dd0e6cdbc7bd6e1b80060727,
0x5c116d7e23858aac843c822afd0da8d7457002e47edb888e164a03c15dc6adc6e7aa7247d9667220,
0x88d9c5c272d8252d842fa0457002460ea1c0e0279da8115edb665d720272d826396a52d85e9d781e,
0x882224811d0ca0668a53a38662bde06311137c660004611216882239eee47ec6e000571184485a20,
0x7a1bc4dc08000576686e9183a8703809c159da8119aafab40a0504085a4488dd3db1fb15c0066309,
0x89ef8892286d057b697cb91fbb19b888cf1859c24a17a60046719a29194e9c83a871da98e387a70a,
0x684a173281526380a87b7d2a212400b8230ba4f8bb0f1bad7a0ac00021027ddec0ae2b61b18d6849,
0x48e726017d25a169904d1395315c0089ef85f2286d02b68a72d8263993679718f488fc46ca244953,
0x831ba85a7daf43c838228800d19800b6adcb92e61862b61b18125bd6def7890638bd793c99e6885d,
0x27e0e08abd9fc0b1980099367739224b8666057b2f1581cc4c8304c000f23f17046d151dc793a84c,
0x6a04c1122067272d812c98e64d9d492844c0006698c4c130007a9959c9224b59cdae20858458303c,
0xc61b7bde248bc4cb6d9919880d99d0d144c0004611216883629ed9c94a7219800b92e65826fba59a,
0x742ff2023411b59b219cd5a72198006f44c186fabef597567b67130d16726ea1674364130008ad86,
0x43d154b8df3a8db3f58b5306924c006054a3bc80002dbbe8669ed9b883594798611080d986600345,
0x48880686810ca206712cd80a1524800012d200a23f10f200007a9959c9224b59c88222200fc40133,
0x2709c41a15c0015c4c19ae41856c8af18be2286d0806519a9936773a709c41a1300024e6399367,
0xac0048d2631893000470f20c83a40090206b814922e93e08aadea46c48000216d6c9690d803c466,
0xac0078581779db76118198005b17c68c2b8962867d9ecf264d9e5c7385724c662022d49de176d81,
0x5817967863ba45d3cadd6017d5c09325a1611c3c27a0c902e3080721b242483151e19494aa497014,
0x604981b655b8e0c0ec9e0011b454c9831ba3aa162debd0f20e9fc0b18c00b702b6f62d6def789229,
0x8b5b7bde29582e96a09e46d1518cead8c57605954011218c007ab672a000454636ea1611863000fc,
0xb00d705288308009c05706a22738cf670189970047655655981160c486e3038ec9f6ba06c9e001bd,
0x35e1c6d814a7a400e0cd000ecbfa551a5d40e8d7a8640050cd0003c1033f83a40ae80b6b8ec3aa55,
0x3345f0002d06eb06c6c03359c880229f43a35e0e17c5f000891dd701dc004b0cdae82da95d4cee1d,
0x9f41bab5984752028511530fd0ac006573c4865617c463085f0021610e0cb8c5fae8ec3aa20b019c,
0x18d6c68e258a19f8b6332799a1dc5f98e64971ce4b88085b5b10f688324322ae3232409541511022,
0x524018c0089da38a19f8cf0448477ab85f900148729835c630003a0667dab41b17c00b92e61982b,
0x689a83ad8962c4b830d708a7d18c0011045832e308863785d55694d52de0428cf3ff3da5d99ab85f,
0x20000d1670740770019a66c63895a389d6f785d5ce55a5354a4494b781f8428cf3fdcf8ab3d48257,
0xac00d5c5d6785d001e17555a5354b7810a33cff17e979001417c00c1334ab889002296dcb4cd2ab,
0x68776699b18dbd2004411498832e308889665b7bde24ab85f1755a524fc46d1236d00530693b98b,
0x286657ab5c5694d3fc5f001bd2004c001dc022057de0b81de97ce048204c65ca84882bb699d88222,
0x18e058bb4f7a863000632a06300207d089e001225694d3fc7e47570688f1624630033d679896da1e,
0x76063820c27ddf37889e7a85f98c5f0024577dcea4e059962e7a8c20001a95dec17d99ab9d2279d9,
0x8b04c89d6fb0de1756dd17e593a1ea6554d449df729cfa4e513805f0019a66d1252dca73dd416a51,
0xc1e0ea981767e555019eb82306144a5095c554ff278000cc2d8b0630019767620888448962968c31,
0x130b30cd000be81d567a5f309264915ce308007875967272d5ac854d2d4c04474ab1abc63afdb1,
0x9ca52335b1a98c206a5a7b0be81d561dde9d9c2499205738e990d2b2549e00208309ec96810c44c2,
0x2a400b6adb17efa3689e9ed9b88359478446189e0009ebe2278af18892282a6100c433882b1a959c,
0x685d47b1ce286818e21d559490aa1c6d9f5954a9828831ef3b2a40081e097dddf814be000057aea0,
0x19568663992817382a872550160c092431292e7d6052549b4acc20019c66a72d81464752c98e64,
0x7b20598dd98127294596d446e001563092d38d7fcd89a499293160c1caddb7ee06888251a8168072,
0x6fa462a40011844858722fa057a5d981263947519c9962080088dfb1c8001b8be7a4a9b717c1c9f7,
0x7a664738d07cf6782057340008160a5c61415c420bdf09d8d0001f77b0828502b5c6fcb9e05bb8f8,
0x1fb6f9b84acd7000be7a5f32a2081dc5706a227399c96e721dc00b7230b81a29cb609498f700be,
0x77dd98120a94412d461c15d96015eac220e9903828a9620800b9dee340778157185044b40cd6acd0,
0xae141183311216882a5ac46e1b8003402b8504611220ac4c24b4821ddf3812dc125d91240081482,
0x7a4491bafcb9dee1c20e20a055c614112d0335ab124007cca881122766e83e2143004608e3b20800,
0xbc349308002fa057b97185046b40231c5ab8ed2b490c08919f1b800be22bc6186892282a4d72f956,
0x98e6428549438fb20800bf2e71c20e6b8c22f86e7a5ee7ce0420a247659f40e14492d06ac6e001be,
0x112b8b219c736729908200220ac70925624ad59f254007cca881122766f160444881de671539c91d,
0x67d1ead59566087500820019a1b82b85046208d78922967c44882b5c246e000be7a4828149b4ac95,
0x1b88235cbe1dde9815df828577aa647352d5544a8502b5c44a00046c1e0eb203a128999544a00224,
0x15e1411a16186248a48267c44882b5c2449000a91cab8b20be671cd7a672990610002b1857115c00,
0x8922967c440ed1e955950140498c4a002e1b5ee257ad8b92e6124037f9ff30c49000497857eb184a,
0x19a673095191d4b2acabda118c0d9e6a50a9d41a61da25a715c001103b95596014049ca6301000,
0xae2c877abc718575f17f26861ac4318b19fcb5429e4ac0ca0694c9212d1a1280006f368192927061,
0xc708882b1670e35f17fcd89a49929314610026e935bb74dac8f63f7b91392df0a01a91280489634,
0x81a3b9440489634ae2c877869c26af02e8015c4a0017c5fc9c1209a46869003074b51e67e248a22c,
0xa95d4875b669d8315c007dd675a5717ca148321077c468583908c711866e12a4d2fa0a74dd07b9d9,
0x10857952057d457002b1ae8318b19f1840077dd91c6049b5f37c27610a540de4d74eafab00d18e7f,
0x9a2547d4690006118ea5759d49b61d6d85759df5872540a842a068b678570026e7b9f083ad09db46,
0x735de673099c91d5192c991a17285710e0cb8dee771677ce081a4429f82a0b21ca95f575a6d15c00,
0x91c7700043832e37b9dc59df31a60810a769f81f8382c0ea1ca941575aafda1d31b80089634ae2c8,
0x5a66e7ba0e7660408f318ee550d857001f3812087646910a76a2c1f8399e8b07006565abc7a029d3,
0x2aaf1dc00113310da551b8002f9567405711220673099c91d5192c6846eac463a95d4875b61dd67,
0xae2c80f9dec24611840059d699ba0e77c7108d1c4add07b9d9811a9b423b6b1311bab8c24549fc0b,
0x7056e26400892b567c950026e838236bd1c7b9f38123b18444882b1c243e892b567c61002258a634,
0x70899112250c62c67db0509221e61c7d46100220ac59cc24634752ca95d67521d256236da436485a,
0xae2c87359c9ca64728778b1b40cd1ba95d690c232e6102640067db0509221e61c7d4770007718565,
0x112206711d4b09b8b19f6c14248862871f526c000cdb5a952b759d490e1d169b67118426c0089634,
0xc2546684c267e819dc2802aa630800c76ba3080059d6526dc226c008a49511220c24a900223b7899,
0x8b02f0019a2a46126d711c20e5a4236bd1c4adf37ba046a640b423b3083e18400882b8110c50019c,
0x708990ea1c7d51078a0874345264007c122441a9741ee99b4599e080600e0427d8ec350d400cb42f,
0x128992f9d015f4599e08759f3828990019a2a45715c00186522084288c2f9d81f83a100d567596de,
0x20800afad7b8a7220b0d94a231082f9d81f7c210a31f2845226d62c6c09b000493eae4afad757a72,
0x7ddf2832107c00a5a4236bc1fa32d0222257ba34a51162f5b2a046b67c820009bb90fab86d71c882,
0x6708220800b86be3eae426c002099a2a7095187288da1b92beb5e0db8ad89ca13b3838057269daaf,
0x2656551e67e2c0c429954d0000440e88895672658880002f07e763340067f2d47924c19b130800,
0xca22ccb488001f77ca0c8416908ccd222258d2c8735de5fc9a341969c8c29922c729b44dacf7a088,
0xc7080a596954df000fa7ec72891bb6f99f45a11479e97b19598cc2002e4b8b0d84ece0e01522326,
0xb9088b8b0d84cdf841f23959fcb6f847924655b11ac82002288b02987027c98e5003074799f8a22c,
0xd4350019fcb51e657078425210a767c0358a52244095a080428dee99a678ec1022000290825f0c2,
0x3f5bf5a5d93de7330800222248a22c0c43594a7265a550602983a666bdd047088000420bccd84276,
0x759311527f7c01f02c0aabec16acc297ed57656918a6b30800655949c91e659a271655b815a18adf,
0x97eafaa1b4b55d95a4629ac8800044086259fc3102c0aaa021002b1b271d3c4008a22c6d0330c6a5,
0x881c06183adc5f1af4712b7b9d06a6d06b0c267d1e491956c4213c463a95d64c4549fc1f02c0a,
0xd141a08e0e840610a4b9092dc5f255b759654c742e26a6d9b96f1261840067db05092218a1c7d4c2,
0x3f0f70012a3c54020f362200022167595c230a248a22c88db40cc31d6ade562a5471d6741f382243,
0x1a4420bccd83a810a47a0661c9552b7d5969b66c220f720ca25fd53268eeb3d1a55df90bc0046d58,
0x252e08846fb7df17bded43888002559a46220c00892288b1b40cc31a95d60be7265a559a4620bc00,
0xbc0011225b20310c9cd77a7e342645fc9c6589a5011a679c9a4494000f10fa3b20d965019e6db36,
0x595f3812087674515edc5f02f67f2dbe11e65469108cd83a109d8242508322229a083a870057d66c,
0x9973665940010008a404010008220a7cc570020e08e3b0128210a5497c37cc640765f35a40400167,
0x2520e0100077c57d1470838211c4524ac21000f118ea575857d1470838238ec040fa041bac8735de,
0x26804001d90fae8ac4210019fcb6f847924655b1010448a6c8735de9959650336ae8215a469108cd,
0x119c264040017c012248a22c6d0330c6a575857d1470838238ec21812511b8488d2c8729de4d97f,
0x2783e001d0d33599ef4599c577582f0009bb5c493ead874004010002d2f7084003144a5582f7bad0,
0x67e288b168599b40c4e33beb146c438306db8c48002d7b62dabe82f3eae272c3e275eed202f0002b,
0x3e9d0121f727567010000102fb84fa740487dc9d59c0400333559677ce04821d9d16f966d2d4786a,
0x59d657ce04821c2767455caf966dd64b51e16d9f8924388c52001f72756712000290be0115eb849b,
0x75542496f9a959974ddc0b6ac1a80070852471b58b07730a25880441480074052148003b4d516c00,
0x7ce04823457672bbe4520011c441be6d62c7d61c90db01a8238383a1a80077dd6be46e00225b2079,
0xa08810ec059546a002e13e84816d6759452368b4771b7892f56c3184af5a1480014a2778c6e1a9d0,
0xafdab748338b2d0abdb04af38839aed5055d4c6e000da2d1ba6de294c0448827b6727294b5610b18,
0x471b58b31830b591b800741f3823452040066e7b8811ed644461871002275bf59b767b67272d5930,
0x741ee76606d1666d1e6109311be22789035ab83500110464e974e52aba7267088001675946e70881,
0xd4000d6e20fae5274ed6be0e842e7c08f4b75df220f37bb40b4035000481b8ed6be0e8430277c88,
0x1a8710d4fab883e274ed6bec7841beb462b479245b522655d26d62c7c252d5b4b10aac9d863cb6bf,
0x7b87083ad06bdac4ad513f06e000fab8ae6124daa3c2bbf0520016c1244900052b5d5eb62dab6efa,
0x85b789229454448806e59d65c2df76c2b34af5a1b8005c5697dc6e471106be0e7d61c0e86e00081,
0x7de0b20f62658699c8610016c0104a0003526ed757ad814ae4b886e5b0c5128610d4006f4da2d1ba,
0x2d757ad80bc6ab682f0009bb5d5eb6052b92e2128da2d1b78a444880615c605ba1f71280059ddc,
0x1215616d67205f38119b7651e14804be72b010006f4da6e8216de2910e0c4556411220b8f301b452,
0x5a69a32ebd76dde4c02f000468580400f327f9ff26ed757ad830d61b92e2010000d4be1282fb84fa,
0xd69f5872b30e86283a2203dd690c350010927ebd0d00000f327f9ff86c9bb5c3457ad86f4c3b92e2,
0xb46e8216de248a5300d0355c5697df056be0e1c03a870817d5100d40059d657ddb04ad22bd9be,
0x595f712a24424346c2bd4b53048995399f595034001b7bf71d128005c5697df496be0e19716af448,
0x1e2b214800488fc569473f4628810e3acd662c520003590a4824448001d31e2a40d4000d61612167,
0x7ce085583d0f20ca0a4008024120b46e821d8837871304546927c9065672652bd148a74acfc545d3,
0x1a8004acf73f0ef546bd74eb21e2400543a870610004a1485200171ba1697dc5b00167595dc7dc81,
0x595f7205f38215614a162d1ba0875b10e0c6de294c115a08201846a7587ea943400243920c431d2e,
0x61af71d184000641588a1c05c6a0019f3de2c362bdb04ea184007587ea9452001bd0d0be16d67,
0x107629f8400b0f1ac0320b00085b5b10e0c0805290e4874c8a9008e4ac6a185b48b2a867db149061,
0xa9a1a048e001d322aa6617097957f5f28ad40971e5969a4880031db2c6e0019fcb51e491956c469,
0x9fe81921a86848aa3585794320000d9fda823a48228886163479488000917587e616a9400148712d,
0x240004acf70c930454ef3f2bd5440b229856a27f0880d88088001b13a8d3af40b22220888220c9d6,
0x3f2bd1b48e61648228320013045490b05d3da12553d002500002ca74892e3f09175a226140d6a27f,
0xf43c8320e902e3080241202c892288b0406d06e220bc251b10c9227d4bb872810a82a0003246c90,
0x4712bd60f76a0817ce0811e0c0f20e1cebd02e7f0880d8802c000be16d5659d65770817ce0482061,
0xc8006d22c6c0778952b489be7d61c6143a839ae1cc00102241dc2dac0320019f8922c88db4d6985,
0xeab8060129982400165708730c99f0b22cd691cd61f3820478303c0802490048090004906e6c432,
0x19481c391074df58703a894298b2a867db149032001675a5710b000093496be0e0f070821e27d61c,
0xd1655b1c21cc61d6a2c67d241b9b1220610011cd60817ce0818461000770b6b022000d25af83870,
0x491e366db174881471be5c07730aa71dc008922c88f5a5c11cd61f38236d148730009bb5ee457ae2,
0x83243554b9238004792466dd22051c441be7d61c5c1b0508621e622a9dd66c919220000859fbe11e,
0x4712b205b09eee15cc8e001be5c1b0489f5870181892574eaf194a783a666b9cf04a0846e4014839,
0x4c1152435ac6359779d573f3099c610011c4af58204f7db4ef75a22cc090002f85bde322199d648e,
0xa8610019b479991ce43921d322aaf9006a1cc007585288965b867b1cc00184731dc8e6f4b46e999,
0x6c873665e32d18a184005b2b36f473001dc184be558817ce0810f5b830201cc9bb5ee457ae20d16c,
0x5b47ac6103b6adbd06fa1dc0018571ba3496bc32839be1c06520738c391074df58703a89429c62a8,
0x7d61c0ea258a429c62a81cdb278d99629bd2d04a85832000fab86d7b895eb602b5c6e8d25af839be,
0x76cd35a2d757ad8b699cc0dd61faa91c00085861184005c6e8d25af0ca0e6f87019481ce30e441d3,
0x2051c4435a6fa2c7d61cc617078db022199ce3598381818a66495cf04a0874db29034d5bdaeb111b,
0xc6358d688e0007066d2d479992389fcc222d66ae75b1874f5ada119d607000227cae2277b3023800,
0x78db022199ce359060629992504835900350019b4b51e239996dc9f8a6aacc220889d3d65d6d9519,
0x3dcefcc22088b59ab9d6619d3d94350022cc619f78c881c0001c08e2051c4435a6fa2c7d61cc6170,
0x38dde43ead1b40b0368d0d40088222d66ae7598674f651c0000d4706d35a4712bd608166d2d47999,
0x1843526ed7b915eb88345b0240a824000352f956205f38120811e0c66c3c83ae34b51e66470cc0ef,
0x80424000048502f0902cb86d7b895eb602b0aae4126e658afc01000b6adbd06fa0a8007dc770c9dc,
0xc8007de116fad15b5221e9f57aa1cc63599ec17d5aaf4c1d20bc0083e0d7ddbe8442a00213c416c,
0x1d35296d9373d084e832002166e96fafdc0b75ab0b63eab1ee76d8d34752d4dcf140ad4e95996d08,
0x67252d592d4c15374aaf05e1cc9b2d1fc321183c851db0baa46e8395bdc0b75ab6363e8f4d17b85a,
0x98e60a90387a5ca0e6764581e7c1c6cd58d4e0d10d000844e56f9afb46105b612489b57ab18d667b,
0x9da81709f02f75e51d9598e607a41e4e23d7280fa8e67178340022b47924c7759655a1749b10621c,
0x1d54c1d26eaaa1240089d6fd671b672720d4000d19f892288b32a101b40a61c332ad0543809d6d,
0x1183c11e14822530d0356f44a892290ea1c1a038c6849c60279d9f0184ca3312e0d0005b6926c061,
0xa992f74468001bd6e8b4455b7892290ea1c0e0617a9f098e7672827c606100061329c347f2018400,
0x9000c62f8892280a61ccaa230e0275b676a05c27c0bf2f69fa959b6548798d5c7a5f845a386c9d4,
0xd468d667b670df8527298e5ad59e9728188712d4c327459c66b1bb4e9385b4d1634861daa58f41a,
0x57ad8b96dab9efac6f599c99c0bc003eae1b5c2457ad8b6adbbe82f0c9ec7ca0c841af0d2160e461
]

private def ch_2_2 : List Nat := [
0x1052d4c1a1749b19daafa99f00799fce9401d99e8fe3db81eed1630b7c503cc554dc32002e1b5ee2,
0x1d827c7e816b07b8f51bd15cf0d4004a86e5106737a664e1cf0d000b5d5eb627bb6adb6727294b56,
0x701ae5d43566d2d479d567f4a892288b2a5ca9f088c29870860e027a30350003467e288b32a0a61c,
0x8ee7701ae5d71f6b23f8f5ee4e1cfd159b4b5d51f6a50d400b5d5eb62dabeb590c850002beb96e7,
0xa61ccaa230e0279da817c325a311f708bfa7ea566cb1172537b169ca4e40d4000bd69142be0d6e5,
0xc6186be228664290cc31caaa5954b1016533c169b86d75787137c5000043818358af1861af889228,
0x1559b4b51e7559f8b2a50cc3500055afabbb963f8f6e77bb45701ae1453815400b5d5e37c550022b,
0x10029872ad09c0da067d9d4340019b4799967e248a22c10029872ad05450002160e435850231402f,
0xd2d757ad8b6afad659c9cb564c1b174aa40e4320c800afae5b9dc06b9750d19967da8892288b359,
0x665b40a61cca8400e027332ad9da817c28cc95c2bb6a36a47b9d51b9f45e03622998b10c8000bd69,
0xd4006f5ae5bc34000326f6f708524cd1b1a9032000351183c11e1482206140328af1861af889228,
0x99c430016f702f06a31f62a806c9f007f3a98b23218aaaa450001242d16f701ab8f6d0d15ee14538,
0x6b23f7b93873e6699cb1124006de24126fbc670c12400118238583910e060d599141ba6dd15125cf,
0xb6afa10c005bdc0511a939280ca9f00b722cea2281ac311c5000199d64495bdc06a2807c3221db1f,
0x94cb1c5322ab8490033a33324a48e4124000bd6910c49c77344a86e140b423e165a2d71295eb62aa,
0x9e767c049859ba129c56c151a31bb10c004a2926ec4a0003c11f1681b19b5d5eb6084b68495a5ec,
0xd6275bd990bf59701a8bc169a018a7c01fc8b2321aa50bc0010e2bc618689e2f665b78902987038,
0x10e160f04e9782f001ba12950644c63cd6e10c00b86be592e5702fc69035000438504608e160e4da,
0xbd9b4b51e66435b5d5eb627b88adad66aecad9ac071861a2f6de24659a20a61c0e0279da9c7c1d1,
0xc982710d6f702dd570f30c8006ea1611b4e85043003188bc298732609c32001f77ca0c841af0c834,
0x102146b06e76e3d192845a25d6541700035b5d5eb62dab6efa0cb599ed9c9cb564c1d2abc172ae1c,
0xbe11395be8483267f2d8ad1e49326871d26c43a89629a90290e5baaa30f05e22754192bac893846,
0xb5ee4c415eb62e25b029395f75a42f118c58588201000851e60bc00be19fcb51e491956c46b0a400,
0x381de76d180900025c964bd23775b680f0a05c00004027e9fd802f2bcef40115f2902a84c2405c9b,
0x10c00128a544d2e38432002230a59866a564811d684c89d9837c0f3a31927082f0017c5fc170a400,
0x48ecd7759ec2a8369c3200222ae709736dc5f17f9949725994cf12c679ddb821db7dbc1d1148ec6c,
0x50aac51281d9a98f680028430002f10c327c2809d9a9025a14a23b958a60717c5fea825c966c52f,
0x5b1410d28458762c4a099da93923d28e8007aba7c2523802465521a7d1241c43002a4addb112400,
0x301088a3e039ee925107c0a69fe6706c07ae8e009112a18b903800845f77ca0c5a44501a0694caa,
0xae80638253448852e6b0c45b1b0049002160f25e124436f9af841f2c9a126844501a06486530ff11,
0xc4449001b16aeb08f82d7baad92cae14400b02af6acae8fa4b7b850002a5bf82dae84a0003c1025e,
0xb440a96b06c42eb026206810c44490022d7229f7c1f5a19692de7f6a449128501453f39e6206810,
0xac1ca0b663b2dc8141d1aa30f064ae2ad699392e39c500022a7af0a4a5b971d921400025449092ba,
0x142dc5f17f25c964bd237759eb8230b7c748ec6c451bc2361f140006633c96665948877342e48d12,
0x14000a7df0a18b72e67f8ec07144001422d7229f7c2862de7f6a4098ec07d163d6b1ab4fc5000024,
0x14400142b999ea5bf82db2dc8145cd97a6509594cf19e662e0b717c5fe3025edf4b0748ec1c01e7d,
0x1a531462d7229f7c2862de7f6a4558fa3d01c1099c50001ac6ad3f15400091cdcf912661cacf263,
0x1a06793b184000f25e01b3e144e08b51272085a7eb07c02ea1a608c33cb819e17800124500f25e,
0x3924b1a00095adc5f05e8c2df19c245fc972592f774748ec6c451bc2361f178008b686721f0a7c67,
0xac1b149dc81a1104f69f7b8de0923b5a429171f38219a534db4ed5acecfb44449001f5299694fcde,
0x4853d41468000de3924b170006f9af841fb7cae4c9a12b89a111606039210fc49056adabf3f0b44a,
0x9485c0004a172ad0640f8ee3d7b9ac4585c0002dac1b1b005c4a0aa6c868298e79885c0011fa31a1,
0xb8840b9abab9c246ba2d12400b92e20396988c391703ccfc4097843056bab00e06c6b021512654e6,
0x6ed311ac003e9fbb884f32ae64bae77a9aec6e2d1700025449845f77ca0c840458183f170fa1ca16,
0x1c0001b121a19f0a7f3a709072c468b0a6728dc64586e001a165676965f02b11fa31b01b000328cc,
0x460430022d8cdb46b86e0542faa0e06c51821470686767c28c709b0cdc6e00121a19f0a7d0541d2e,
0x1785003800845f77ca0c8404501a0694c5cb92e20396910c6b1b82473451cf9951b30998ea7729b1,
0xa7dc2414684b8a5140000f04397843001be6bf17841fb7cae4c9a12b89a1184458180e486e00fc39,
0x386804c5a9025aca66678f011070008edee071166b23dd14079f413096a5070008b5aea18707c2b9,
0x141a19d9f0a31c26c33747c85218e14e81c001211405000024af5b46b8320c80007076cea4b7c1ee,
0x70ca88dbb8cd164c4247ba3b1d969b8ae4b9981b9dc0038007eee4b8969070150ca2d8cdae0bce0,
0x459cd7b9cb54a636adecb43490700084c3a872550e0448504903a117ddf283210116060fc4385839,
0xfa7eee26fae6b9dc0b1998cf2657381c85846853495c5f28321011e066b8668b41c000726ee33,
0x471ee7423bb42660da046b3097657c5a4624c5d6bfaa55fc2d26892ac5142583200214d242c7dc2f,
0x10c00486565357c0a5aa28a8224e6512d94439493ec430002f1184485a209543a0ec1883a0c08df2,
0x654d1996876ad521d4296619a4752028511530fd12400092bd6d1c810da1656769940a736a8549b1,
0x812086a66b181ee2043f0f0d9858228fa3b4b9ac152220425310e2d8cdc812521534b936e8707000,
0x66d210700026ed75b15e65da389628072e4b88326be0e8403a871f295438112140b0657d52278910,
0x9fcb70c8000719dc1220b86be3e835b95a3896e7112140bc2c6be0e841f70ea1c7d5224426b204b7,
0x8f80c9999b029210c96f628556d62c6c032001a3896281103a87038056ad0b6b06c5524fdd56a686,
0x8942d1103a872ad054320016f89c552dedd755d28fa7f4614b2c9ca43a6328443001d674d197b9d0,
0x1be6bdc883a107c8323eae1b5d6db455eb61976d62cd7122516dab6e59995f066b3d66c4368f37,
0xb89f77c9ec8321065c3b115ae94ee706816b965e73a4e6b23d03ead0b41dac2806c9f05b52e32849,
0x6762088aaecd032125a35bc34841c07cb494ac461103185a298b1b088d8a0c800896281102fd26e1,
0x7bad08edac0da044c5d918969124003e8d71ca16b89f2832101184785206b997119ae78b5ae11c00,
0x72121534b736ca2a1a6577994cf02956b3b3ed11070000bc461122012a557583a0ee0e830237c91c,
0x7ca550e0448502c197387d6adabf3f859e2489108202d129a97b8d906ab0b8f2e6c6539da7f49da1,
0x3260ca09f2c4daf8383a0e21c070000703226ed75b0955799768e258a047b92e2125af83a100ea1c,
0x5c6e233ae411c00d251c4ac46859ee715bab41516b0320001c6f4b485a2d49d2a11a1476d71bf629,
0x93a3b0f00a0009b65c476be0e809fc852bd5c4ceb9065b882c0b0000c9f77ca0c0ee55112140bf44,
0x65db548a317a9e1755d29976a7380a001d674d194c5ee3f9d08f80c9981566c1402aad52a7a7d41d,
0x5b63a98db26e994656c5569d51740a001be6be0e8403a871f20e282324458191b0fc0a3eae15b6d1,
0x7b20c8415e65cc90ec458191b94c3f06816979ce93b146b23d03ead0b41da01f04b913329ee3f9cb,
0x67e280bc0006b14074003eae12e814001bdbddb7892290b19d6662088aae1100a0c82fb86d77ddf2,
0x6bc347c151574aa2d6665699b050000700a0bd6f5b2277019d66414889d5ab9d674d527480a001a3,
0x28548070000d6d757ad8b6adbb74f305211395be6bd8a6c1227c27f2ce3e6b05356c14001f284280,
0x7b31b84257651956bc340681652d51169ac8f414002113a1afb461066d9a4894b7c1ea9fe6598cb7,
0xd71ea52d4d568ff070000bd995be27ab9c06a1d57491873c143eae1b5d5eb619772adab6edd071f2,
0x233a19b87c11f12400070328cc1c0019566e5911c00a19f0a7d3d6e032001d57491872a6365195,
0xec458720667a530e03fb801a2c2df97912071c24156d125ca98d944054b13e16169bb8ed167b81a,
0x722105b61248b5c7c2659659a10da3cde250b4440ee1cab415068007c9ec832106bc346b9a389628,
0x5a5524fce410c0099b4504311070003eae1b5d5eb619722704b6adbabb3d11d2106a11395be6bed1,
0x4893f73ca607043001a3b82258c2df1103b872e73cc38b9467b89d57491273c1c6681556aad7d4a6,
0x5353d3904f001f029a7f4fda912800b5d5eb619722704b6adb11dc8abb3d6784389d8a755d26c112,
0x9a8936d850002aecd04fa7df07d67f5d5a919055ab63e06c4f001d574824449775a1cf1901cab44a,
0x1c098ec070003c01a5e14000141a569ada5aed905c4b6aa6a24db605c0018656b696bb641712daa,
0x1b14fdb205c5105c0058d6a5e0f614c00639745d8f9144004350b4313205c008ce9f05df099a7f,
0x75424449775a1cf9981514c095353d29405001f07d67f6a4091563b8f5ee04e4ba6417aa04a74809,
0x84726685210140500127cd1b1a9c07001be6bf17841f22dc58c9a121160694c3f13c05142160e407,
0x559aab55a52ce2299934fd5239009002e1afaef0d6e568e258a2e71103a8521c7003801dae841f2,
0x8521c67838b8230b7cf3026330c809001d5ce5d2449cf026599981c841946bd5a845f5074b102400,
0x19466a590700052dd4a75ad8761e318af89a537ac17001f2844e56fa1210c13001a3896281103a,
0xabb3db6d2104e0c841af0d1ae845a36d00989628709050e8458719e0e2e0b7cf307017754491c005,
0x2e13e83502400015bd200982d2164a8440ea1cbf4c90e2820140006805b5d5eb619722704b6847,
0xca31e9d9f005d5a4111f4b9b0a30cc859ba6ed510140070dc5a4817001d42be5312deb8ca2667813,
0x19d882220142f051b7892296f43a87038a08c911409b5d5eb6197b68470714804d4b4b1d58c427,
0x939ac040000e426a901a00253988508582ed341400010c4413001f0ce8b1c8e530785085a3d0e409,
0x5a410845f28400f026769e827051a92c528075ac06a3d024006f9afc5cae841f2c98140401306a3d,
0x9f5a94a2992b0ca98a9239c11000118203c096a50400006409024003e960b8afcb980f002e4c3ee2,
0xa65a906800845f28400d04410aa9ba0e6c204e5e7344e8c6a509e767c33ac70190003c096a504c00,
0x6559452d48730b81368503000065be6bf172ae108c5f2c9814c481a04013aaa5e6e9cdb08100027d,
0x9c146a4aa4a014001be6bf172ae108c5f2c9814c480c06a3e04dee97b11441cd1d9f04c64b39e52,
0x5f3a1d81694e6214216078398f409000162aa3d5441e6ea169484e6559452d4856906058009da7a,
0xb213809fc0ea14872bd954380570fa0969324458183f0262299c10032117ca100341104e5e051f0,
0x340003ee4b880957dfe7fc56839696be1b854461102385a206b1d3865bab05d6b48dc3523d03000,
0x9084685020d60130015f0a8110000d4a1256d4732ae222ba17464817dca748810001d36cab2a91ba,
0x3d41500199c12e18b57778c140009bb92e259d65041f7035b08922c465b76e35a7ce082d2160f60c,
0x8509877014ab9d3d9415b5d5eb600859d657de506d631755e374b6a04c00b880802000b85685dd67,
0x6dcb48b52785846bf61476c16001a3bdc218a2168b52711a146c5dbac2cb0b414000136762020044,
0xaa01a001d374952064006670405c006f41405a240419d889d604c130009bb92e259d65041b004000,
0x88c318b2436c0238392b488657d61caa0796c9250680077015091db81127549f30d20e6c91c1947a,
0x59d657ddc26c172489ae839f58703a0740089dd578c19ab99905ee159d657dc1a850461121689629,
0x7581a68c2f01e258a044851dc076d757ad865c08b6967596dbcf5f76c19e4aee06fa30b7807002e1,
0x7d61c0b6de0e83b839ae49e2d022081f81a852cb76c070004608e43068007cc36928080019d88222,
0xa9ea8194ab83aca6b8ec81a2d090080001301c9b5b2e468c2f89628b8967595f7709b04ad22cddbe,
0xbf9d6074004ad22515b5021d6bf846850136ba0e0e8d287008001278b5db04c0085e1974db211a14,
0x5006001850207c074468521b04dae8383a0f21c9565e0e0d24f5a1656769f86f114069800600219,
0x4c65839ae0180026ee465ee259c065b010036246dcb486006001a30bdc2896286c3370b6d3019bd,
0xcb0166c2b601c0001dfe7fd700199d889d685e1974db211a14abaa786d9905ee168db50556459ea8,
0xce20ac00d5e5986711d02000679a24740d0006678604605de26112d45ca944080019d05cb6881bd,
0x35796619c4740800008995ce85e196c84686db58c6c4785db6040800195650088c75a8561b6c844,
0x6f8f26ed51034007f9ff5b4077edbd05016892296c2b60221486846112206ca19ac5ce0b665ac194,
0x47df77b0108c45dd693c5699e3f97993134673514b257751e88d40d001e17298195c6d8101204000,
0x85ba83816892295811508c44882e930655ac4188ec3b0b682a944297d957a9940356d069b077d22,
0xb61970202b850468583eb980d5b1fb1ca290bc9511233955e10eec6a09982a442cf252018006f5fc,
0x5b1a30be258a00e020006f40f0500d0000a7f9ff15a0e5b5fb6baea0500800011018fab86d7b895e,
0x6bc4686c05000fab86d7b895eb619702005029fe7fd6d01c070015f84c0501400b9afcb9c0857c0d,
0x6be1b8544608e166b219b41d6166a50bc338b16c0d1b78a40c02000674058880a759fe7fc5683a19,
0x180857e130256c68c2f8962803808001bd05016892290243a8712a0e0c9a08090000a7f9ff15a0e,
0x6c5abac2d08502d04ecb030008962968d6c6f41602800112209543a838238ec36811d98148302400,
0x7c429fa82098c09f23b06c0d001ee036e75b1a30be28031ae83a100e9f29555611214b8c0c00127,
0x30005b1a30beb06c40d49ee96b80d002049475103800814f82a1f77cc8c8120848a404ba740a0cf,
0x3290be72c0c0ae141184485a55ac43a0ee0e18c23039d9814a87dd22035bd2d1ba454dd3f181,
0x3c0074c78ac80f0021614a43d948a0380088083034007b85b8500911809000fab8ae60300601c0c,
0x2601405abda086a83a4002e7f06ecb6a00e121bad8837871151a48b656887280fd95d61fa58ad1cd,
0x48ec485a16567e1a44104400aeb095fd7c25f5004800791e7460110012704db1b2eb00b410001bd,
0x6b84802f65244116140b001d31e2a8a9eb002c2d9e012684ec4840b001d61fa22ac1b10a0118cc40,
0x5b1a30be28041b402e161480ed964074c3a1aa1cabea80e030a0a7e68521958ec0a4080003c83a40,
0x57ad865c0a032e4b880800ca42f9d002567595f77cc8181208559d903444117698520cb8c200880f,
0x1121402571816e87dc0a001dc815f7558ecd941574c17ab80900001009fa7f600bcaf3bd00426ed7,
0x7ce04765d85dc09000448500b77009815217dd9955aaed95d3024005c605ba1f702c0068c2f89521,
0xca47580901400018050140000cbe15dd0d159b0280913227755e344819ab817b86be692e5bf167,
0x73c5a9463b765d8816937cca882122534c01f98a02400004027e9fd802f2bcef4010086762088805,
0xb6847072db00ca42f9cb0242b8504617c03001ee02e141184489629131a389d6fb0dd5786dd4494b,
0x802f2bcef40100500c0601c0100001009fa7f600bcaf3bd0040219d88222014fab86d7b895eb6197,
0x4027e9fd
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1244 72 0xe000000000000340000000006bff800000000003ff00124020000800800000000104104000022602002002022400002200023000002026202262202022300144b99000120800800120001000800820000000002181a08020900002801000000028001910001810080049a006458880000000000000000000000000000000050004400000011100401100000004000400001100000000000007c0113185f99600000000000000000000000000000080000800880080000880808800000080080080800880860108900410410408cc8493cd800000000800228000000008086000000000222022290000000000880008514800000000040400452420080890112022400002000095515555140a20800a29ddddd9c1c0a20a20a29dddd91ddc0000004104cccccccc04044460b24b2c82cb2d8a2822077e66ee00088880965904925964905164965005821fbbbbbbbbbbb8000000000000002000082000000200000000000000000000000000000000000200000000000000000000000200000000000a00a00208228a28002060260a29c8c095ddd9d8d19c101905d44144910510100001c080440185d511d11110c000000001d55c414d89590149cc50100199110101cd100c0dddd0811ddcd0410dcc10000ffffeffcff3fffffffa093
      ((0, Nat.shiftLeft 1 130) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x1cc73e0fb3800a02121fc2babacd001f3835d27321510e0ea52806a1d00be225a42b6399dabacc,
0x1f25a5d2676cdb3400b31ab7c969749a2889736399daaeceb3dd07369f4c5c3b3000b36ae0f6cf,
0x8c6d10020eb35f2849d271973b40006ada8836cd002cc8304383a94a01d00be2263acd6ada8836cc,
0xb48007c96974ace5cd78855c668a2283d9d67dc3aae830f6ae741cd45d0966dfd801ca7d81a17c23,
0x868bba242e7da290281d996d3001d07351fb4400b32d010e0cb49ab5a6d168a2263acc001f3856ce,
0xb5800aeebdafec0b5593752d47f20421ad5001745d8462248f482d500193751ffb50005391c47c9c,
0xb1ed759562b615bb215c57d6b392d9000dc130554eed8002d656d6018cdc1313bb5c00388761d153,
0xb1e5914ed759562b615bb215c57d6b392d70021aa4e9ca242e7d9a00767f995956580896453b56c6,
0x68229a4811b565912adab595b5804b15cdc4b2d300165588651ba5e4292c6deda0027fa06d5b1808,
0x88222644288582668e69b469817c165f875431bc2ded36fe50b649cab2af0b9f60766565596b5c27,
0xb6c0085a502f98743ed90011945ea8a603d8845f0de165f8353066a8a4440464501807942d70018e,
0xb78000841d7dadd0026599c1213659b7000b6e836811461d9187a500dedb0005f5fad90dcc306293,
0x56d5e1c0e220145b8000184631691ab7c0068283a2e8217c2b2717eaba9646cbe656dc4441130629,
0xde93b8c0061cc385a472f816b7543966dc022e200291a583db8400046290da6a9983d09696a2edf,
0x65665b7ee0b917664dd43f0fb808fb002e45a08523c8c482e40007038880516e40010f538be8589c,
0xb70fc00036096663f000b8d87644c3b8a1e85a47044352fadd8a511b7875a48369aa660f425aba8b,
0xb51ed6c2c0b7c005d97f64dd4b51af7b6de001a047e9261cc385a470d4beb751150c753f2290440a,
0x1550d2809d53c9d002e0b195b57ac7b215c57d6b392e4002bbafedeb7d742248f23120b800064dd4,
0x9fe8317ee33eee261d9130e1e85a8ba0a472f82b2700f40eae6f1959941290ee4af6bb5956237065,
0x6fee12757e17e836811f425876461e6f03785a470d4bdb75436165601e6a0f6ae654599949d000fc,
0xb4c9d741cdb4692425876461e729f60de161002391c358a4d744590998270c28b27400b5da388adb,
0x6f1ca0ddd290e505cdc16f9c3420fb002d010e0cb49ab669fd801f20e5f774ace5cdc683dc36622a,
0x682dda2c2baa2ae68d95a0e6505812968fc001d0a5043832d2736d16ad9a7f69f425876461e7c839,
0x59bb3fe98295a3b6c0b056293f00083d4e70c9ca0e9868d4f0018764620942476fa0f70d98a7e2a,
0xdc1887a986450f452ac615a03094f5f9be2fa4f3f000858353f10f45185641a09814f6fa4d95c4d,
0x6fd4f43d876461e940373f000615909365793c166ec35a626068edb1340b054ff40a292954f000fc,
0x154008e00691455b595b5804b18cdc4a855002e45884b370554a8550001d03e2a9541eb4000b84fc,
0x6f0b7b42656559644dc36622a022816802747e928a5bf942d5154a5b6ad656d6012c613710d4b0a7,
0x6ad9a801f274ace3f18e88222645a30a216a60350985f0589c982695fa5aab2af0b9f61d5c10f10c,
0x5d046225474b000b58a7aeebd5a0882191a54d0d39cfc0015b5804b18cdc4a8a7000430e60c7ded2,
0x6622a02281680278a4a58e006914fc4b165588651b90442a5e789ce225a187cfc002bbaf6bfb7adf,
0xaa0c859f785698940350999a17c16272609a57e96aacabc2e2b1f6706d04303c6f0b79959544dc3,
0x378592c61d91882470ac41aa12c0010f61590936690582ba62a71052c0018e882226442f68c28,
0x615901424d962579a5bc6ec2b49aa7abaa8271950b667a0c4d70cff8505324645102660f835918ac,
0x246450c12c0d4162fa66a0d7e0d80b32229b4c0085a4f174785f92c0011945cac6812c8799143eac,
0x854c52b00043ea72f8415fa1553cc553c008799143d14ab185641a01424d9625799dbb134ff29453,
0x66a0d8559808a291e17e3210b6edc192855000fc2b1a38882bab995b4c378594f61e5091c781057e,
0x15455001cfb3a0c83c43839a8848fc001f37c9ab2b0001560ea5280b35bf7ca12749cf2b1fa80036,
0xc830229300006edc1929f2001ac53d17639a68754f001a06a60e9fc4370e15845ab53c002761b,
0x6fc2f88a126382b7c90b3017e1e229320418799143d14ab1852ed2c15400a9d8796247614c4444c8,
0x845c39fd9f5a59a7f43717e165f83521e6a3200053ecc2745586dfd66a0d8559810c2283a94a02cd,
0x978eb225a15f65e0020e844397ddc3660b7a162a02009995f30011945da983843856a8a61ab0f621,
0x57d6b390e4002bdafec0b0ac35a172394e50025eaeebdafec0b7ec25cac397800595621946e4110a,
0x2dd870193d51a4570d9814c0fa362a8a66567d96978e5aeec629ec73905818463434a70015eb215c,
0x3715c5f4881e4001e4e41855c7a8632224584c066358f97d204d5b71e40046953434e7570007de50,
0xb0c7900165588654d4801f10a4d40056cdc5f5812248c6d10a865d14d400396bbb1ac71e55b58061,
0xac240aaa01e54644d876564798e65b40790019867e2a0266565596a98794d6bbaf6bfb02dfb0972,
0x856986ad9a17c9c800165fa5a21dc1431bc7cda90d8407d8796f9bf83e9f70c790024d614a70ea80,
0x601e5029c0086c7910c4183a8091da9b342f61c06aa612a3aaf101be272457c90b278790020c,
0x396bbb1ac75715b39146000631855c570004d6c658ac7b615b39146002bbaf6bfb02dfb0972b0d35,
0x10c39111f77da15a619a17e008a97e21d0c2dca79141114e290da8551a650740f8680f0019565946,
0x20d855c310e0e6a6cda361267dc6aaa800bc7900037858359a87971a0f70d9803e0e84acd03c00,
0x59dac321a6876211e5ab03d696899da394670d9fa827f6a40f0020f44dc686c9c5180003d9a7f40f,
0x1bc1564304c55001cd6a60c8384332000b451f831a9838431e40061c8b91c550015dac1d25d455,
0x90dc98f42008e2b57c002b0fc03d5e001d0320794188b869ca7d45515400aeac6af2c7af55b3915d,
0x73dcc421bb705c990db4001fd6695f7e8447d96b73dcc72508604008f6337a56b001e342dbb705df,
0x38089953500105521df89999394e4571655886837052524e5002bb4d4e539400b195bb1ce439000,
0x5015b0015f7ea00110a78f6457a57e21d19431a66f0b720656770e570d98a162677d026f9c686e4a,
0x46007cc00604370e6167dd350d59a17e009a97e78d5b4d4006983daa1b7000a721d0c6f256615dc,
0x2d51b7cc00415167059d96969718b246e5e001ab17d695f99d21d5b431bc959dc4389e86dc68c410,
0xaa25f0002103a1a978000dc398583505a6a110a7915f38f5e95f887431bc959dc979c39fd9f5a4b2,
0x70d9f9feaa0016b8cc447e9e90802342d188adc1795f57dd9d5de5e97e670325a9641ba98006581c,
0x749b44d5f37f6a66ad69676aa44c9c86dc6041086edc1ab110775e99263106d35001dc26a48ab000,
0x419bca98006d595466632cde143cff615db95aa60011044ddc2721a9583c76e377cc0056d7e56c00,
0xa995bb19f365663784ff76e56615402ccb6471f3001988a9df3fddc34244b1800a99107cddc6da56,
0x8e46d02278cc8688e0008e1b6718a425238006adfb669fd800370e45f859e30d4168184429df6,
0x239b36da7945db523800771e1912600b2a60008e5f8874650c2dc81899df408a186e5a038089948e,
0x5a17236ce0000e457165588e01a052524e00008743081394810011943cb3b1c006609b9fe8567ea6,
0x95985772c76d5482057e380b32d91c20400430e08983c2ba1a4f49e38000664e0aeebdafec0b0ac3,
0x2380083843832986de1d4d5f3805dd7a6087f8370e6167dde37ea000d416111f69148e4151676ddf,
0x104d88691b271350004007a4495585035402ce9c4f49c39400441137709c95a4b018e000148459b5,
0x859e377c163fec6831dc34a44348002399a7f6000de1678c3505a6a381956d663784ff77e2a3960c,
0x9951b2846d8a43a09280b2000a713d27ac60020c106a991d875c8006d1c3a5d490019a7f6008a837,
0x4d5986a0d252601775e978dfa80256820380da16770359e5955c840916c886c1a04229348000389e,
0x525d26d6089e435524005fac661e471056b4d61ba7c0e279bf43a50654ba995490001a042294d400,
0x23a01661c38aa2ba5c2257e3d7e840a5c00775e978dfa802560e0368599a6157223840661a89149b,
0x7f437859720d6a6982a009949001493fd1077d956d697669fd8022a0de165c83505a6a98ce539400,
0x5240023a0170d49002576fd1f61e47948380fe6a39400348e5771e1959dd5250ba5ddf348006689a,
0x77149775e37ea000e19a5c88e1009b914d2000ff77d49669fd8022a0de160357291c350826a91406,
0x239ab5a5a26768e4389c86dc6409c19241b8c41004600524006a1c35a68d67ce5000d2a7698104e5,
0x23a01394d2001ab7ed69395a26768e441137709a2721a910e01060c0fa6a38000775e9959fe770e5,
0x95a578f4477e9be080238d4e5001a645da93220e6dc43380001555e205a945d0669a1d6f0d2524e0,
0x70d05421ab6fa379600539400395ab7cd6970d9d441132721b7190876dc1ab0e50020142dbb6d1c3,
0x9a8810010b805db57dfa95a5701da6001dd78dfa802561119a76e454149b52400395dd7a6567f9db,
0x6da370143c91c7b000816818e9fd19aa02ba2d9143d8539549699f3669fd749b40dc3917e1656c35,
0x7d91e111fa2b4208987b001ab669fd598370e61667435059109a9dc7844429df6912609587b76d75,
0x46da6001669e59d56c004151676d9d95966770b52c91b394001ed0b8051877dd267575599cc73dc9,
0x4e47080458b5b70007b775e978dfa800388599a395b65d5cc82035059a6770d09107b0015b2d4b2,
0x725f6081fa1107b00201461d267577ae5f3001e97f9d25d5cc73d1e421db725f57da43110d67ea1a,
0x74910a81757719f73e5752dbf204006a60e10e0ca6081ad47badab86ddf36adfb74975731cf4222d,
0x5d62a08a0c73081001ab669fd598378599d689720d510a3aa0a98166dc00adab87cdab599fb675a2,
0x1e37ea000e21666972239b78203556da6839a856c00749cc5d5b7000816dd0b8048e77dd26622b,
0x205dd7a6567715b7f9d25d5cf46d02725f57da4335a1a04d726dc407e82308235154001104083840,
0x87a200ddbc729f691d8e958d76151120400675a58747b001ac3821d884555787b45d06639bc34ab5,
0x35800741ca40cd2002ccadab8775e9ae5fe6c5736ac7b459a883843831b7731d0736d18cd0961d91,
0x3358a8fa8e0017215c975891218e8d001933c20569800515043a972000bf7a070a3d5b0011d4f8f5,
0x72e3e890005896596c576bd209f9ce6bc00a368e5896515de228c8c336ad434f028c0018cbf4351a,
0x5d974230a30015b61ade7fdce72dd142986000e428daf18e244491d25ca3000bf7a0704351a8918a,
0x696b70e0b239616a464747a771043c09a271b5753c903a501006e5028ebbaf6bfb018635972701a6,
0x77d956961d95a68615dc28ca3001765d08c11a475cc00599736c4e50018e6751143d66ae5876461e,
0x78dfa800402c9f6914a36a20e0e8b546ddc78656981bc0999088903639bf43e5061ca300105459db,
0x415cf725f576d1e90c4522a1a04e47228000d43728dd26dd7541516725f6694409a8a300201775e9,
0x28c006198e43ea7614cc94d02341a60022209a69980aa786766180028c8a806087a4a3001d26dd75,
0x78cd00015e28e1e8859169518459dd7a5e37e9a86de0e101f6a92082d43d6d8355d5a646ddc34253,
0xa4c8a001b722a21459a522800741cd425ca7d8407e8230822b698fb275af001e377d0b698002b201,
0x725f547a4304c4591c81002b6ae081ae5181ec7b001af578a38588a804d07e9dd1003887a4564419,
0x90e5104d8591d0f61d5e0003891d870190f9598533800804d07e9e90d8b28c91e338a3001d25d5cf,
0x22a0c10e0e6a2cd4151676da5876216384186a8c28c8133a6a0fd5e3498595e526f8454787b001f5,
0x228000dc5d7f63a0881f89e460ec349a881001a84151e77cad1162791c227f43711400ad4e56ac7b,
0x2f29e2f000475c024a7285e7b69cad001883cc46609fc750a3000220322b89c0b0ee8a9a8590d232,
0x138bc15cdc5108a001625805a1d9122f00016c4e5884e000e4aeebfb00a32b4bcb7d7b2b4002fde8,
0x7748a0e00691ce50008185a479948a7f62a0d4166640b9aa66a0e8a0eda316627546321d4adaf6bb,
0x61c064725661575001bc76d2b57800415164794b76ddf70595141a090e67348cb785856425695e48,
0x4718e875bf0edf289c117fc008ae2a089b7001d0a51c6114e56615e5d5fa69a2b8a822394000e247,
0x10f4714063a1d889bf0edf289c22045fd964378580b9943509a81998591d57e8900095a496150f,
0x6f9c67c88a0005099de12298791c5d2057e614c450081002a9681ff8918564257921bf6f88aa508a,
0x6610576dc17fe003382263a1d89c3b204007e9e36990b461db7059590ccb6dd98228454788111400,
0x63a227702f40a80718cb00081699df072009a10542c22785987a629409cf7197ea02941e081001b7,
0x86a8c394450e03691d870188132ddb7064311400415a832dbc015268e5a3889c60ae8032c0033a56,
0xf01b89e5004187a610f68e2263881000416de475d598019bf915f206df78ede520400830431060e,
0x959bc499a3b6622638e5001857713d32c0076ddf228818f55f801dd91656615dc50d1b6fc9e86a1b,
0x9157e7fdc639680a516b1e0228a481001028e5dc0f25691c057fc006f9c686e80a509e1e25061ccb,
0x6fd8eb64e5001be71a1b9409e61ccb959bc499a3b6622638e50020e0d8814150b6a198775e978e00,
0x86dbf9418743d8e889a309a989a4108ad988ec3605c279fc81000e5409dc78656981bc5782688926,
0x45f789c310c400100387da16204430e8a76063d57e00914357a57e395db77c8a959857711b50c9e,
0xc4007dde55fa3b2ece50014050d0f6fd8e876227c9a3521a00c65902e81164145fa3b304310001b,
0x14050cc97fc0095e466fd4347cbb6040085a47995870c58595e486fc0ba511f39414a2816031fd,
0x10c418690b461b776dc1229956611e142677841e0c437175fd8e97e08a270c9f77fd859498161c31,
0x2040006e49965dd462977fd956817e99de51761699414a040b0562811400115af6d0817e95f78da6,
0x741bf7ca57615dc32d0f1418e889a3115f77957e205985223b0d8c17e95178c450022a8adb704298,
0x906f675604004750424081001db77dc190dc9114438315f7e8408f5dd91656278cb1140083aa5,
0x5fd621ac664e066002bbaf6bfb0168890906f67089000211745a0e25a000b7ede5e954234eb41e24,
0x32adeb50d95e9072c066002bdaec5258960190e24117a20927000dc149274e0a214800890e43d85b,
0x234fe241bd9c08d0015441ceb3f80020581404cab51545d8fe204005f86649ce4aec81afec060501,
0x17464dd47f0fe002bd1485baed6224000236bd1492716ebb5888d000e4aeebfb00815a2d45e976,
0x21081af452aed621911d4118d209e684c2e000e4206bbb02bf20400240e4aeebfb00fe212d45ec84,
0x43d144d1906805027a6098a7fa0e4593029858366a0441002e0c20c05a39a32806dc228b2291988d,
0xc1349149e114001150542d0270d98775e978dfa801dc786569a1bc57995499d06fda366e229618e,
0x78dfa8004568d266f25632c9e914441020ca002f0b8008898e43d14615906824da0e840326898995,
0xa529f10da00c49cab14e02191882e16385200298a0da30c4000c61e646930b9be7188a4150b70ddd,
0xe6392100019a60991900dc414724761c82002dd86850539876461e91c37204000d43f918660021b,
0xa249c062165383564620a998ea2e960ac520028a0c408029a090d1f61d9187a610de16096478a43c,
0x6fdbe4ad0870d988a88199d9520a0c149cab45f661d9187a200dd8e91d3a35c52000522109aab008,
0x83052000359819009a2243d8e24000a603168e226818e4508d001bf6f95e21000741cd4248100257,
0x4ea463043e83a3b0e527000ff771e114884961872421691a4f0de1e0e60e0a2226390f642601983e,
0x2c8d5500085a460de1e614288890f63938000908583730a1ea4d7e0a2221418e99e644510f65585,
0xab17e50dff6fe5049c00b45277841e4e15491255969850341b7dd40235e52717e8ee9c3041e00016,
0xaeebfb02c23fac5b11689b0866b4b18657a001d3701d456968001f7941e56fd7e8ed4b305540005f,
0x5e80050d4ba51dc2f5a0666579217ea0d7aaf6bb388dc15c4f53145001625805b190e2514e2000e4,
0xafec0b08feb16c45ed5b2197f9b0ca74d415fc00b517b5ec0056c86411449b1da5fc003705713d4c,
0xe627515bf324a695df25f9dc06e595febdaed8158965370571a14c49c0016cde1914460400392bb,
0x74dd47a15651400af581aed62514dc514007ca946fd7f0001b15e595104e51400640263491149d54,
0x9640ba281499450a09a052d17741bf319a395d7e6151129145392bbafec0b08fe5eec521ac49b28f,
0x83020079876461e880378598e91c350f127981e144195516506fd4352dcd3941e0003989d7f06c1a,
0x1403b994ad89ebdaec4e2f0dc15d440ec00741bf5fa576154030475998268898e43d17312d949c00,
0xec004419549d4352d85641a0664e52ee5695e48982667341602e8aa0c2fa2d910b42986aa5a3247,
0x994502b400771e195c906fd91878821061a14082001f77963b0da6a0eddc786ac922600542609683,
0x2e57a2985051ff9957e3083b0021a1061ea4d912f00052d43681909800ba2a830502fa2c2d0a21a,
0x10e0e5fcbc1409c0ee160de1e6442888aa5639bf43e576141e000350ec8206d10965952b667741bf,
0x46ddb2524995ddd6fe01a95ab01e060b8007482e6ad9a7f60078c5276ddf7048a8aa43661c94781e,
0x879910a02988938a4d8e0650f615900b9e19826219a0c341e30fa0e6ac3981a4f01c449142e00102,
0x7448972d0a148009b28f701d47ad5a20800af57aaece2148008582e0b8007f59a806087a43b00037,
0x47a3b330e80697e52da066683a2c2ba580a99c5092c52392bbafec0b08feb16c4208866b4b1b7a19,
0x87a206402696037639bf91d031060c6f256776016ad9a818071020e7da940d83c34a3977e2a89d98,
0x3382b106a83080050d1c40ce82b40061590959dd805106ae71675a288882001dc785e72426061d91,
0x5f8cc001b1308e2639b5881863940043d113bce200201441ab6e1b581a7145d0f09a226819187a8b,
0x49c007a5e37e8cc43d8e8762088986099a59c6692a8ef001876461e8803763a4794111109f6324cc,
0x24d65965815040058960190de1c14451000392bbafec03f97b1208656d414351a399410002668a71,
0x879e517df57dcce0f0397fc4110a0c89ca65061b928940b80006e45506bdaed44370575e94ca2868,
0x148000b8351490246ddb77c822b5d06fce53be01441406ad9a802068a99849e226399d43e71644cc,
0xf0d2308522b43929ee1914932580d96a9f059a0a0c5200227a50562b4006fe500e4c9316275f86d,
0x404cc0029fa0da030800805103fdab66a0076ddf8192788a2a2098e6750f445876461e0dcce109f6,
0x58c202e2b8986d394e4b815b330d63d57233000af6bb138cc3716218d12404e6394004f9563c0ea,
0x4452e915af0f195674a186e68a509e0e6e17de77940263310526cc20580e96a65048cc001df24e5a,
0x6461ea2c3791c4110a0c915af2861b5f89e1fe77394004710361d9187a206f0375d58e10442831f6,
0x80927000e4aeebfb02c23f97bb1486222c49e10d6f4ef0029410cb55260c9c6846bc7f5f8ea00187,
0x13927371224bde028a651bd6560cfd1e9d889450000641bc83a6c6f001621911d636368bdc52c086,
0x158a18ae4593040110da8320e05aa55f8bc104366a2830de8c8a6710ad9da2d349e4aa140efaf6bb,
0x6f18e88222209910993d9c6692a86f000cc6159020a606f1db42526415a068d9b2fa226618e394ea,
0x10f4f58e8762061a69694aa9c47a00056286451004436a0e5f8368c9986a22b8a5df324c649919,
0x61d91879950de47940427d8393243ca017e0906d9962707424000261e9876461e0de500e42aa002a,
0x6a02a00050741bf1be1b0918520a586f1db61d05499a32f8455f89b36a45090000aa226391143d2e,
0x5825c6785a00162594dc1b93e5c86f001b626e9f14000639b588186438450019020a7176cb583905,
0x3081502e298986d168e4b92bb56ebf35ac05c8fe12424002bdaec4e1bc6344901168e69953e144cd,
0x439876461e880f2656770dd039a02691c4110a0c7da456bc3c2861ba5039b86501410577c9396816,
0x1e0e0f824001dd78dfa802459881f83040114000d452775e978dfa8019a091ae6c42a114e243d11,
0x1e4511400092160de1e644280a6224e2936381943d8564045805103fdab675db81a7195a5719a0c,
0x15b21901a3de6140000de1e644288890f638490003519a16832460de1e1003e839910e69393c19,
0x3704f1313213c00589653704f1952514800392bbafec0b08feb1448b1050b7d735da70225c048050,
0x140007de296613168199a0c50af6bb1485b13c653e05a13c00475721940025dc84ed329b8b016800,
0x2df5d1765cc8948115746199c19716800af6bb14162594dc131554ee7d3c1ce454520005b19065,
0x77edd1589f99e986541c6e2960224813c14148e4aeebf1695b194ca700f531d3b406182899e9b04f,
0x818459819012616241e709a2261d918798e96247445bf10442831f640cd20f1bc95807838ada5036,
0x3ec9d03c000783b0b824771e113ddd78dfa958456f2606404940e166fc909618707800805ab66a00,
0x490d64794041830c9079e94419d5a5ab696019a9b410a3d090007f9d26d17e07800078ac3f00f,
0x10c335ac8d9965e0cc007edfe6ade98044f0010246ddb70643925c927a332f045000ce108418f42e,
0x8a2e0c4005014343dbf63a1d882227c9a506d785a659659a21c8150cc330003a0da0e1480029a2e,
0xc4000c6d10c40010c2283a2e0d1a59a833000336159095e486fc1547da09fc349aa606940c0c443,
0x3fddb229c1795f57dd1b8b1c9149fa0ce0c0c5918818e675696ada55ae6a08c200d235a8dc36827f,
0x675696ada58ce6a1043f94852001103fd9d76c8a7056990dab726330b843838336a23a0d00079d10,
0x772586f8841b5ab4610b706437242e148340017866d176828b0ac5a10c228b86d0020caa1cd16800,
0x8c266912aa0f852000338cdab5a5a2676220cc0010c220ce0e8b9a86ae3a0cc0061d9187a2063834,
0x1c6229be42cff6addc5e1699365766da2269bc419a066683260158c06f0020cb441ea60bb1d49a,
0x6399d43d144e93444185641991ea0c14ad1102982689c86e9392c1001a319141b1480010c228b87a,
0x638ce10433001fd0c4341bc524610b76dc190dc90ce331e9a5876216382e0c4006ad785a59b68a22,
0x541203b06f002bdaec4e0d162580641d874475523dc340005115d1d0d0006ad1842da58762176e6a,
0x620f311a41118002486e20e5d6b5b05d06e000a33f86f24883219ad8648d0010d46952398830011d,
0xa2846af6bb1386e15dc825d62582731d06e0006f410e96355a904b154a403e46e000e45a08d1b86f,
0x7057f7259168c280b42604490546479a659924a61d4164711f53aa55f985666d195e346de8c70c1c,
0x614e61d9187a471046e002ac9208352dc367e832340068199a0c980563020c004610b67620889db,
0x8e63829c93000432f0335e1691ea2e800237d86e68a226399d4e910299dc5788d7050870d9fa0c9c,
0x86e93068378c49308c1191452001876461e9606d800376fc8491e5624c3906a9426c008c4237d83c,
0x8c62e0e452001ab5e16968a226399d441dc149db70657235bf14800421c367e8326d3414a002721a,
0x149c6229be42cff6addc5e1699365868a220588361d8e450520006e831b4149188f4407ea6a08da5,
0x2e43d147e9856642329a578f4bc1e8418d24770c46a28341640a99483001ab5a5a2676221b800,
0x800a647d43a95996148395d960d0340020ca62d1118008023408dc38f68a2f04116647994460d034,
0x724395fc1a06e499646e0d0336960c8f66a10031001785a62e67620889911c9a309890546691187a,
0x615dc43d1b6445d2f20c8f4230823570da8a0aa368033000310d45279d103fddb229c1795f57dd1b,
0x1ea3379472938cb0cc006961d8858e0dc387f5fa9a8338cc220fe3191985770d27fd7e0cc007964e,
0x421c367e8317dfd1b5911c9341480076de5938340011842ddb229c190dc90cd6967620889910a1fd,
0x8b4830010870eaa67e83165fd0dc9b06293164001e86d831910a43e4d10f27190a4e660e05900034,
0x7065795aac921bf20dfd1e99b1b44664446000371261e641910a514a95a06644301e0ca0e662603e,
0x63a464e846719cf6fa1b9624d61c9a4d114175a066683262303057e742d18329410c3100052165db,
0x8c036055fa93c334319b7f439a02947412c0cc001b0c15f83300031858336ac6e5e169441a2889dc,
0x8c411042000cc00719cf86c330cc00615dc4b8460013443d142709e615a06664595a4ca0dbc70e2d,
0x58be9301e8309e2f01e0006e68a2263846959db2125861d34451a00cd08409c3a0c9a2721b9301b,
0x2a84985a690981e001bc76d2614800119374d10f959a366dfd2115ea0dd007a1693c1886c1a07800,
0x4de4d68d9b7f683060168585d00187646206384695a58210590001e63a20889a314a56615dc32c45,
0x4163370d9f0be8416400459c367c59079c673dbe86e842ac5d63a229a42f64233126160981e00046,
0x76d0570da89fc33001785a4330799d88222645a314a56770cb2aa691642809a1607800115c6229cf,
0x10c240004985a470d4418326a2c8407d91b349c66f8b5092940900095a58210590010f4518568256,
0xc5dd7a41e6ac246951670da8a4a7f6800f0021d8858e0cd87165857711109045229cf416336a20e,
0x6fa1ba018c0be226390f6158b9341e00001008037b1ef7c6c9b2acb576b0ac45559c7b03ecc13dd2,
0x136dc9800a0962911400965c2704314adbf71e4d0cc00719be93431002b65e0240004383acd849c6,
0x58457188a6fa1b95d8c6f0904844d0cc0084a0f0e5f770d98a2a2a6250f6458c86a1ba0add71d43,
0x4186d001c6229be86d8cb450f63a2209a6915521400bd1d57e174006f1c2928550003362c4985835,
0x114000cd85126160d45d83dc31b58c86dc740dc296416114330010f4718e626226fdc7a05a3155a0,
0x174006458c87a2086e820de16639c7045a00d6294242509dbc70a6690ca772a566151150c622f57e,
0x9105d9365a6fdc27052b1140071c1147e296827f0d83e9a83d1745a63989a045d001a3a0c6017d7e,
0x919a7f6000cc53115c6229be86cff15419858bd205295f8620780084a0f0e5c366045b446d6158b,
0x68a226b18e45da9681c49fc450019a801e33fddc784312421662c490cc002b0fc7494f07a0c855ab,
0x6158b921c27052b1b8001b98562c5d1b8001b51c70dbf421f21b80096a4d709c16fd2b174005a424,
0x1ed0952dc2662438a83c77d028e2397703a164a70e800681c4a087b002388e4071e8001b9c74715e,
0x631c31b58562c310e8006ac45669fd801e30e9c62283386d8c0cc001b9876458c87a1a86c3771d5e,
0x1148357d9877dfa8ac2e029dd9a0597858550c2e002b6ae0830010b409dd77059114007188a86d05,
0x8a9df0e800615dc50c33000330e86e61d916321e8821a86c7b63841831c752db4579c3a0a8967eb9,
0x4ae062500792ea50186e001876458c87a1a86c7b71d4b57909661c290c3c0ce58959dd805ab6687a,
0x4183a0006e6fdc795e4d76d8b421021b4981b8005791c47d4e95e5662da0711dd9227f805c26a5ab,
0x1dd286491b80043d1c1b58e889bf71dc468c554186d0003a1b9850cd0f1b5bf71d8e889c4155a3,
0x6321e8821a86c7b639c715846424966f1c2a26430f06e804ff6ad9a801df81a2a036279243929c46
]

private def ch_3_1 : List Nat := [
0x274003d8ed3ace4a79eb2740072dd17390a26c009f60a62893001c825cf89f48d00185770491b591,
0x28c009f60a64d8f60983120759f0ab001c02493b4aa0b2899363e6b60a6c2c4a30009d194f83d4e4,
0x6c1467c9d28c502349326dd7595825554d1218a6a9f923400390a31955b2add426d82534486aa5d,
0x709ac68e5690c6e0f2016ad9a802061080783a270d9dfb74ff785e7982676541c4c688660988a682,
0x3fddd2864c234001983e83093001876458c87a2086a581ee4b0dc4185a0c6390962c160d51145dbc,
0x3fddd78dfa8024c6689e4982a439a38899d0a80071c562351c47d9062da0712449fc93981e1209db,
0x4164d6d9bf47c2e0002e13c3b0e8462361b6306d6418b93644969bf7091f681c49fc93981e1209db,
0x6e03a0d46624e168320e0de1e886d10a2220f58eaa02e002609c5e10e800775e3802569319a76ca1,
0x95985770e246c460002e6458c8821b1ed8e71d17425b86f1c28046e0b8001b5856418b9102e805ab,
0xf58eaa01e001dd78e5676d0278662242160a61e0dc29001916322086c7b639c745d096e1bc805dd,
0xa4000782a749b113c3b0b8461b5856418b91029805ab6e03a0d46624e168320e0de1e886d10a222,
0xd66a0a42e615dc43e796d43a00257959bf01e0e47da90b800615dc43d106d42a001bc76d06421b6,
0x1dd78e009599a149ac66d6a198007703332d026fdc786ddb2524a118006b96a6b1b3382210de16,
0x66a061b6570b9bf5a91f4719962e2a921df7092b0e80076d5e409086fdc79358b2689843e8a6246d,
0x1e0e1188277e2a6614b6a5995a88d001081e9980f22a992dd208000d493918460003a11866805ab,
0x625b5a26797725892e56261dd1e91e3a0290003357a5892c669598b8054340dab66a00785c281a43,
0x750e4234006b0e00e8000e9876321a86dc7235ae5a9ac6cce00a6210de160d66a2cc427d90c4643c,
0x7519382dde2484884c92001825644824c00240e43d5eb194fa3b68f240003d8f8194900009b611d7,
0xe96a5f19968a226751078660990a4240923909360957564b0248003759475d627f20b2209300093,
0x1200060984554482312a82ca263e709b0861200039093609845548923097480930022a89d980f221,
0x1189277edd3fde19826499c3710616831950728809a226251111d6a5f29a1fc9023493120f464e0b,
0x11dc46a60e786609fc431120c0b2532400061d8c86a1b9624b71c5627d8b40dbc70a5690c07838d2,
0x6f1db4a4549324562c401111c43dc765a8099c2b0868c084006b02e0ea216f1db0de164a5063fc35,
0x7109849093001bf01d1f4729aa95991fc3701a168aa4779edd10442831f699ed197d7e2f89200256,
0x8899d441e10849295e586f1db01893935c727d1fa95c410c398328393ea60d4060018b2690f6268a,
0x9664902c4799d6a29006000cb471bf71e1b1552176c949282100066805ab66a00818482416a5f1a2,
0xa2007072271080001985770216321b71d036f1c21ba013fd10501ab6689f801df6549681a8a8a80d,
0x10c44832539802c0a800630b386a1b43119104427d8566f1c22b9896d46e9e601771e1ab25795a63,
0x78e006682c0b985772c79e5b5018006f1db419056d82c0002a0b9bc76d06430ff711a9838477867f,
0x1bc76d0b3fc6d24c310a400615dc08421000ac13c3b0a4066b96a6b1b30ea210de160d66a1082a,
0xa9bc76c840a65819ab65dd6a6b03a88452418056ada9aaa370140095dbf6f91c62e48709c14ac2a,
0x8319a8f55f7e8400b0006619952c2900108114986ac7a0f221a183a0919a785fd800462082100021,
0x5f8340014ba819f0ec0057d9a0c4000dc358582e00007b1e0e625a9a254b70c07002b677c298a9b7,
0x6c9b9894420008d0f15a5558433c3c0003c64cdb3d2070f000390df6516558a421a03c002160d0c4,
0x310c15503c108e4141d63d965588651a08f33e7a4c1153c005001687ac42011f43ba2588d8f10800,
0x6b03a876211060c01dfa9a82e7f43120d777cda2675ab0edc46a60ea26aa6262d47911aa03479d7e,
0x85517669a9ad977aa8070000561d8c86a1b71dc60cd5e9624b1658b7750350dc290cd2085c90b16a,
0x6540aaba2b0702c001ac0ea21464077f4b30ba6a01c004702a6142a001bc6ed2b0840086a8910589,
0xa258901d6a090296682c800070020e84acd0cc006158b92c310010350d117085429243964d213667,
0x6268a085ac0e906a15a901c005a8246619a7f6000e45f29a295f8c118106084000842a61d8c86c31,
0x6ae7f844b667e6a5a42e7f59a0840083dc30cc43855ab01dd06fdc786df21558c40893175854010f,
0x88a84a0d9d0ac9c17c18abaaf5f996b746099506430ba304a68a424001ac0ea214190c499c46a60e,
0x1c3660248552642c438399b7f60029680b34c00bd7c5f99f18283090006ad9a7f6005f22a6899f,
0x7188a6fa1b1558c085036158b93405001d00856aad824835246adc45f1a28899d51a8a626abb3c21,
0x1800830430be22a942b1068c01c00590759a42baa2a710c41a9406002b1aceb407806748053f007,
0x799f00a80001ed10a4006ad6668a2267695a402b0f69a0900063989a0421000df375620780043006,
0x7d9b710e0e3498b0b01b151fa8003608a290c400966550206799c2c0016e5c07018d3c4058a25d9e,
0x1b1fa800360e1359962c04842000aa246660da29044239143c0002b0f69a0d00045d19665cd830d7,
0x96442026830b1a21f9379a59d0b00006c547ea000d8228a44600161b01625b0df11400964090202c,
0x711a06640710e0ea2db7a94418682c68d9b889fd80283674370b81a4d2470f13a1184201c0046446,
0x86a1e8807b1060c6750945d31729f666dfd67c4035c2ea2d110c190998420011c47ed11e60c62d90,
0x134007f6000b86c9825519c480019b34e009546c11c004653a66dfd800370b81a91c3c0f00063191,
0xda294d62c14052595621ac4b4a007000641612d1480075d94376057f16222050001f69541c19e67,
0xa60c62d90711a0664436de0ea128ba94071061aa2a87a059d4d03c11a597080911c480884d1b1fa,
0x108641492d8b04b4d560a0c74561393984d001655886b12d28108006ad9a5a43c000424711fb4479,
0x711a0664c810db711e0e0fe551b2000883c4dd261361ba118c0a43c000670fe600fc007e83614229,
0xf03c0021ba118c0a447000548019b45dc4735a0664c88327f11a1ba118c0a44600259709092060c,
0x6ada86951611c00599691292b27dc63404a0018c3561a134001183c470d27d98c35e1a0f00062d90,
0xb8006ada86951612800965c242481831c46819910db734e0ea0c479541a08e290d84da942e9a84a,
0x1a654984670cc0010c4d8391fa95c4681991042e86a838aa290da6a129665a453819c60cd4e6989c,
0x1c3c4451962d906b1a366dfd800470ce0c1351f0a5c46828406c110b807002d12058c6461a709ca,
0x765198d68c11a59954091b1fa140360e0428a630149f52e41c9941c0018e8819147dc4680210b800,
0x8d1d97323c01c004711fb44298318b641c4681996da8410c3f839b78351641634a944f66c221061a,
0xb4a038d1db7323c070000b8076b9b15a5ab6cc1c6319186a1e1ec418310945ed2729f666e0013c20,
0x5e447001d7650dd7f204588861080006c178a43f0018b19e540f000b488e461db3523c0cc006e19b,
0x7a850001e98e0ff0ca1679c320003a0d034001fd1096eb0ec1588471c6298c0c511c005354a218f1,
0x22e9a0ca30056162e0505b970b0c71b054d528f12d1790700075d94375fc588858da3f2d1ba80804,
0x101fa0802307117625966d68999c336ad697eda2889d9756a067e2d8d43f96447032880ac3488690,
0x2e03275d94375fc58960214738d9152a0330016e5c0711cd4d454a80c800831cd205c2729f57da43,
0x420d809047140170ce5902c24002308c8207e840140007a472858ff79c47000170d9fa9642305616,
0x8842d8883a12a9a5a5fb675d5091c4a25890c41c0010945ea0709ca765f57d9896599fa266745913,
0x39e230cc0010c4183a1e8842d8883a0ce9a0c400711cd83289135890c424001ae070431344183a1e,
0x6899f238540002b0d22122e9a2d1fc9b58f14c0075d94375fc588850cdad7b8047a8500020241dea,
0x5b970b0c71b054d529c8282880f45387455000505b970b0c71b054d529c82828814e1d8883a1297c,
0xc420110007f442108000e88b8843300031830407e8231520e155d7650dd7f162170338d8b40c400,
0x2be9a0c80045d8965a8999c179640b056160c4b80c4000784266d17625961420ea269910c44831fa,
0x889152a015000271c54d7203166c4d7f60c10032858250d66609c0030c3787a211cc28889159bc32,
0x135fd83015a25894458b0f2599503e99a640de162f8260aa220a80005c5c9654d056160de1e1cc28,
0x6582f8328999c2005c5c055fd8ae595354a031c8a20538744a5f1a2b488e6984f76dcc8f0150019b,
0x11c27000407e8230803f8a6591914d1949905c001116eb0ec158827a86990c0367e8230a917a8189,
0x5d89a24170011762596a26670f017830431060e87a21a682d8884aa817c67c3b675131fe148c9db,
0x8c815000407e8230803f8a6591923619499080005bac3b056209d9b13600830230822906e5962d11,
0x650dd1096266d1762596a26670f020830431041f08a0e87a21a6a540b44a02ea05f22967c3b1fc77,
0x62410a2815001d001c15b44790a60ca684301c006321a86c6907024425c2729f57da4335c3305417,
0x64149f55412d334958681a000177de29160107f528184170005206a2c05c0006c628a51904600,
0x879891cc6f4d897070000565970817a2989069f71612d4a1c820097a8936649fc2c4b48869a0e81c,
0x70007de2c0e427001504b495080006b19b7f4be8583704df7a943907c000719b7f4be18216a2837,
0xb0ec15881c86e5a7081f081d1202a2a128010c8f831fc1f1924558f888271601385928692177d1e8,
0x680005c1a7de8aa0e291612d4a0577449758136691927b8047a8170021b96a8407dc2018270016e,
0x99e65788204042000221a943d0a8002c4387ea1f79020001504b4208684b335f68adb78304008dfa,
0x68577462b8a44b4a0d92805aa2a8333c14021360a8b10821a634517b665671fd0a0060007d1aa1f,
0x5b87d1bd3625c150001c0b9906827f6a42705c15965c2018060019b68dfda0c6005c0001a8b05d62,
0x6251966dfd1803787828a0da05b87d1bd3625c06001c24319b07dfd86a1ba24600de1e62428a0da0,
0x8d01c001825f5b1068005bac3064001953025c150011c47d8b71199018c12ee160565a9641986a89,
0x681331a0a98aa290e60e2241c0681f08169598dc068006759f4c420001ae6c56907c006aecd6a1a6,
0x25e8807c001954d2641c0028962511188a49641516c4e58a6799260b040a130418302688a8309419,
0xa684323e0c07c7c4cd15625961f620a226d0d0250002e6461e4444118a590701f4c13326420000cf,
0x2e1f706c1a001ac66dfd8006030e162f83540c1a710205b819b042507259034110fc11001d1202a1,
0x8787d4761c7a09985a592e1f706c20002a1a802f832880ae1d8803a0f60e1f489476ad7a09985a59,
0x692297b80d0340062c1c0700006c0d188637de7454cb88598f881a41f618871e8034001f1a183041,
0x2802507c3a885159b48c0340010c418869a0e8100014d171c5082a00681c9641b18863571fd54c10,
0x5b819b0562035c4a258946462312169658b16d030540d0010945d8965a89035d1202a10420c1f14a,
0x858150010c168c43062902a65291fa9d0872229a9b43d028006447b044000440d0b99145c7b03400,
0xb05620550c310c10292d161f57de280501d022650180074480190977dc10028120280066dfd30cbe,
0x131621642904714702fe734360463c769a40a000066321a86c0d70903425c466689624115b819,
0xa004323e8833c3d9b40a0000a9698b035234fde6636107c1c5685fca65aa028002645b859471780d,
0x19b181fd0440074480a004323e0c7f18d51d3f1f099a1010001066b19b7f460319f7a280a74480,
0x28007a9e67dd423241b001c572df5841e6068007f204218140000c7f41606216048000300e99c0c,
0x100d1954100011462596029c29698b04012a280d4fd046341a7f01b01210685aa6b69988c3a8759e,
0x7dc58024006250f62e5a041fd8a814020096358a9c8080019b46462324c17de29160a6089fa83104,
0x43d9604000969c243062324c17de29160a6089fa83104100d195410000610621605a5a7090c4a0c9,
0x8318b10e5aa002f88a830ada1a9c418787d475368718f7a2167e0137d5cb02000044097f41062c12,
0x324c17de2904ca67e84029e45020000210a4805e6349585a109685b62c1b020000428a6240843dce,
0xb0562029c46640874480a028410c8f831fc1f18d454cf62a8a04409169fd6580e0326f969c243062,
0x44a807a8800121f6b40a001c4665a008417a110f46478640c11d6299a4a68002b0885a024005b819,
0x581fc011a469e23010002dcba7dc0c001d102a02329ea7dc0488cb769e657f051028003668833c3d,
0x42a10101fa780238ac04000997153f634517b665125fd8259c028000353f1798d02a65410510681b,
0x6259663a1d889a3419c29698b04a8a030045880a51d4a6345199667125fd02d9c1ae0c7b5d126df6,
0x374dc6000500001008037b1ef7c6c9b2acb03c05ae8e4af2be114075901e5c40671e1b6300802514,
0x12b0ae8e4acabcacebead045ad9aeadd6dae40600002b2c0f012b0ae8e4acabcacebead045ad9ae,
0xa51c47e0c62dc4664436de0ea029aa942e641a01061a05c2c46681118486759a4dc0700002b2c0f,
0x79803796338d71740076321a86c6909109729f57d8b835c08658b799407001174441502000b4479,
0xa255170de92b00300001009ec7bdf1b26cab2c0f012b0ae8e4acabcacebead045ad9ae0156258006,
0xaf2b3afab4116b66b80558960018075916f740e16004266d9a6321a86c690910945d48729f6624d7,
0x664436de0ea029aa942e641a01061a0b137a059d004000040200dec7bdf1b26cb03c04ac2ba392b2,
0xae8e4acabcacebead045ad9ae015625800601d645bdd0385801099b66803b44790a51c47e0c62dc4,
0x1009ec7bdf1b26cab2c0f012b0
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 770 77 0x1c0000000000006800000000017ff000000000007fe00008009000200200200000000000000044604004004444000004c4000c004004046404460c0404460028973200008008000000008000000000000000000000404001401000100444400001000400004440440009340088b010000000000000000000000000000000000000000000000000002000200000000200002000002000000000f8022670bf32c000000000000200200000000008201400004004400000004404144000000440400414004010c0211200000000000220221a3000000000004410000000040424000000000115015460080080001541154aab00000000008000088404040046020404480000000012aaaaaa888000064165bbbbb9b838861824865bbbbbab9b80000001043133133300888800861905824924104924406eec9d8111011112cb2cb24b2cb2cb2cb2cb0cb0cb7773773777770000000000000000011000000000041000000000000000000000000000010000040000000000400010010000440010000000211210011401650044450451440a9909aaa8bb919bb1911a1a200218180800220038100200020a8a88aaa8a0080000202823a00003202223290220a03b22a22029232122233aa22a2ba2a2a2a30280007fffff98fe777fffff4127
      ((Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 123, 0) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x2f82def9449e9a28228da3a64ef8001b08bd936a16dbe4005c15e6c62f6a193a863a7a422a2af8,
0x3e4e549d2957cba2e8008da3a64e360020284df1862100d6267ae0d0cef8be0006e2316b9938dafa,
0x3e400198c28a0e70014d542f05395158ce737400b86e2b92e6b9cba771f33763f805992e8006117d,
0x199630014d3e550198c2a094d0015c561db75ca442150001b96f9a75894d000e78a5582d8ad2929a,
0xbf0005293049ce9bec00535638e9f83c21b906386714d002145191d6723a001df42d1b75ce957146,
0x78e4e9cc717317c498782eaedbbcddb92e3b52d8b6edc536fbbf0f95406630a82534006e5af69d62,
0x18cc219954ac91612aff002669b01c07c13912fe001db75d0ebf400836122dc422ee0744941999e9,
0x976fe02c159100f8b00da36ff571581cb00c060ba1992bfc006e5af8ca9a7ab01001d3bf70000076,
0x7620d5fc0c00a621163302002edbbcddb92e3b52d8b66db5f2dc1e1aa2b910aad122f9e39cdcc,
0xb62e4b9ad9b6ee75f2dc1e1aa2b910aad1278e73bf9cc02c152ea447380f8b26f037035f70277302,
0x37400b86d4b62d9b6d7cb70786a8ae4423a449e39cdcc2eafb2c0f87ccf0402ca2e800bfee1b52e2,
0x2e800b86e240000376e12ead4b89dcb62e6611754c2d9b9d99765db7117d82a1b7b8ba002edbbcdd,
0x402e3b52d8b66db5f2dc1e1aa2b910aad1278e73bf9cc02c15976fb9116303e2c8e80d1985326e98,
0xb657cb88004423a3c1f842d1b904e961000b84ddb8ee45340064e2f8ce916c43b65d4d7af022eae4,
0x6c62f6a2f9001c4671fac08008c56d6c62f6a2924691c7c584b8884bbc006edf47ea418e19cbb400,
0x350ce260cc0064c788be33a45b15c1b487041865d89402209226c140052930c0b04002f95c15e,
0xbbdb121234835aa0ce0fc18410b81e871b46d64ab26b8768cc5d0dc9981502e44bbc008665076306,
0x6d62f8d1aa76abb64c3f5d2c9346cb3d6144758e3e0003c0f53e1243d4007c5e5bb584b8b058c56d,
0xadc006c5c0aef050010b46d3f3a6ef002f94691cc12ef3e219889d83e0001042e871b45c15e881b1,
0x919087a30800219889d8c1c00718f07ea288e911474ee3a58e44a413d1233dd067db058c5936f6b7,
0x35e67ad98b346cdc2400c1c410ba1cab1b457a206f5aa8c6b8b2705134f7128938e9ec84a90079ea,
0x35e66c24008ea148a0b865123a68bc871b6c28000b83fb2709445e891a4507b09000977b20d99836,
0xa68726612125c0025cd799897001b17022f8d15e64daaae04dc2619c18350ce26a4822a29eac2897,
0xc21f1797098c5936f62f8cd5e65db48723eaf0418644dc18350ce2608a8a7a897851118a1e86ca46,
0xa94008c5936f62f8cd5e65c246d21c8fa420de092dc30a94f8000f87091a471c542aefadd30c0a41,
0x841ebbb60d3e2f9c1097001c24693068b02906a53e1e879d273e0006c5c08d0350ce26a84227a68a,
0x8621009033899eb83422a2a917a5122b8b757a34002308d1b18c63e65cf8001585709780a137c618,
0x7a99d84709001342e4afa6b09002038e19cc20009054a7e2d4002d3b52b7001b76b55e8f80084df1,
0x20284df18621009033899eb83422a2a917a7096c0b744b0900299aa0aeaa8788ead4c21f27e309,
0x61d7e619ed825a32c83748e432a70800241c2241003096ddad8020e6960f0903389822a2a997a709,
0x562e1b4df3c2000c21f27b158a7611b86d379b02732736258a523080023a85111475381e19c7c1ea,
0x1dc00539513987c5cd85404894648900128420682ce434a0007ade94510467de7917087d1f6445f2,
0x5816f37c54000891a955150e14c9802d05b405b3a245400077575593987c1a9361a8001dc7a16d1e,
0x482a42a5283a0eb45d14689d212e459de7c1a0197501742a8d881ab2ceadaac54bbaf0bc6f2bcef4,
0xb4eb779999a99a0b6a9db5ee45c9b28a4af630b999c2c22c2d866075da660e85195dd0732736258a,
0x158b8500b4eb778ad7b91726c8b28a62862a739d1ce24220504073ae5716c007c9ec56211b8500,
0x9be73738908814c2cc77000548ea144451d7b85b7a9bb8a05b002a616eda16c000dc26ab2207506a,
0x22c2d866077383a8821d95cb3761cc60a733018a4e87a0023a851118a1ee7aa29562e1b4d8c7898a,
0x6c87a8a4516326699c2d15000475eca9a9d6807c001b21ddf27b2118a558b86d3630b979a679bc2c,
0x6c98615000a9958b8500adedab5ee45c9b21de2916d8c1466722c2d9f45b001f27b05484558619e6,
0xa2a91c206a8245416d1d7c9ec84558b85991500067302711fb7c85b0007c15214445ee16dea8a1bb,
0xc1c410baac881d41e8005c2d6adee1376e3560e2b96e71dc006ddad8fadc585a583e120903389822,
0x2d0007e9bc71d794f6ed74a625fdf16a90faaded0d2472d0000cc22a2a917a9132bcb9a68890021a,
0x2d00068179bb59fc10df000af57cb4669925362a8b2d3b91000b02d81d5c34108282667950f979d6,
0x384b46c1304711a3c0b4000772d07a2d00056211b8599384007b20d0da26224dfa428b7a9132e4b4,
0x941e87cc240cc3789a09089eea2a91571ea1e2285f1b271a9a4fd9868d21918723980016d1b475f2,
0x5c2d6add6a1e06515e8b99a690740599c30001b04711a6d21c10619c1dd8b51f4611f18511147556,
0x404000b02d81e5e758e80023a85111475f67a1264250f921aa7c556931f3794dd0c03163a8dab5d2,
0x584307b2d48368b4710f0da267d90b3a22a99d01719c3690899243496e477b430002297e98c37592,
0x2263a444787a291a2d95480a99184d68d3f0c0007b212a2c1e1e1443c10b4fde868e46224007d0df,
0xab192ab6e319ee549143b9c4d15a46158000c21a1eb075c15e636d6adee1375aaab6e35aae5b9da0,
0x15800398307ca14445e87ba09159f47d9f5930300021a1eb075c15e1042e0fe2a636d6adee1375aa,
0x6495419d217c19689a9109456001f67d65a090330dc2689aac089f0a2a286c9626f961579e975106,
0x7ca144451d7ba09159b0469b4870410df07c19f51580015a1a1eb075c0410b83f8aad6adee1376ac,
0x788e971126819d075e6415000c2641150b45283015958b86d3addf386b071061c6d07a5c2d60c000,
0x8663ac02e2d000094af5884599c2c22e1998dd8224007120676e0a788e975d26991d0158004451d,
0x75c89001d2226912d226092623185f512b33c58db108900022989f143dd07b6058266991dd775817,
0x49dcc742739a664791d6421db73d829a9ed824171580078a73625e478d134cc894253d741c799206,
0x1e85686cb41061c31a067f9db158006fdb6588c60021988dd92d00081a0a76c89000547985646c89,
0xad0df0020682ddb398007a5eb411cc741e799252759d781982711ed8251b0de1c318df0014a1dd99,
0xee19749d9762ab609ab186bcac98d3a00037c6a399c446dc731a1c87c41865d2765d8af18263461,
0x37d863a1e97ad04731d079e64949d675e06609b27b60946c37871b637c001a8e66c91b6da1c87c41,
0xab11f05e699d809ad0596368db904e8aace0b5e69f519001b246db6870410de19825d97b5823a000,
0x731d079d9f99245758e8465db75efd44508766196283f9ce677998c8b4e8001827b4618243732026,
0x352654c8001042eab22075128002e474d8dad2b3261925251e001dba184522e67464007a5eb41114,
0x538004da7373106411ce1466f9998c0b67e50c00625e45213600220769d4622ac1fd2048ebd6258f,
0xb3936545439cdb27311b411b6146fe99aab0ad43001e64451d519e22ce747389053151001d876a1d,
0x6960f848240ce2608a91a28df665863a06a4a21953943465d96c91b158004c9820ecc0186b2636e4,
0x8a8a7a6a862673735e14450b49d093c056001ad6960f0903389822a2a997a4df001dc159ad8f961,
0xdc56002027c618840240ce267ae0d088b7a29127a4e8000568020e37e13795f17ae0d8603689833,
0x8291b3a50a68e569501e39000562e1402d3159b76c11c469b4870413a1dcc1d4a4c1f1665c4c18e6,
0x5540042e1b7b9510021a52b071042e872ac6d07a5c15e636d6adee1375aa551d5668e4ab5bf55dd3,
0x2cead491d264a2c875d45bc00479d98ad326c83bb31600019b552e16655d001512d159001f27b911,
0x76cb37562c4c84e55e8d680e4002e14016042d1b4fdb26ad6f76dd781d240bd98b29600022b4c98e,
0x391b76b63e58528865a583c241aa2682422a45555655d61960375541e5984451d519492fdb21e22d,
0x869dfc1d0b46c410ba1c77aac6d126755703a6ef492d6add98591a395a54078e4002e1b4ddc56400,
0x74ddfab53d6ad730010b5461b815de7c9f5bf5469696c830248987e08a915800039159375547763e,
0x4711a6d21c7c5df10551827060dd800014d6357342d5186d60825de7d5be4265a57837871b458000,
0x641356558fa4570096266d21c1043bc1ab20518000180636d6add735810b46ce97792658000be570,
0xad2b32618500159375547763e5815d6618077d734698dbe5600010b46d24745de639d543d099ddf1,
0x6da1c1043b866cc765850022b76dd98662d0fd8c99e23001f27c1386cc003755474d981e5494758e,
0x411d079e456cd8546d3f6ada3926ad6358e37500b9ab9ba6eb614000240b9da49001854011e88db2,
0x6960f848240ce267ac226ce8a7a67c0015d529b76b63e585866960f84aec09033899eb08a91a29e9,
0x42d1b5461b816097cafd9f14a514e97c52675a63568410b9cc796ac05e69741d15d551001b76b561,
0x870c67f9fd76cc6001f255605825114754575ce97c52675a63569751042e731e5746ac9a417a2400,
0x76ce40014a319f255689816094451d515d73a5f1499d674263568410b9cc796ac9a417ae4002d041,
0x4983e1021979eb60783990d60001b78020e37cdf000e458185546b96de7c2d0c61061c619b67f9fd,
0x2ba99158001e48558a2e0022b8b992614005756086cc6318007c955816094451d75c37870e97120c,
0x63699ab5aa6ad3d31800158e437e0284df18621009033899eb8361208a91a29e931a2e51878aa8b7,
0xa66a82b98faaa761e06651a23000dd8addbbf607490406326739000318dd88cc6000e074e34be1b0,
0x9992058cd42594d9c5892580084df18621009033899bb7ae0d08a91a29e93190b390e074634be1b0,
0x46d3f601de639ab661928aa2c4990f426ad0b219755f1c19d8b28248995a97422795d7a46d20b47f,
0x6c2d6adee1aa15c5a98f76efd81c789d9241022a5189b25800564dd7749677d734698dbe4960010b,
0x601928a82c8665d760c60009684e237c618840240ce266edeb83422a468a7a4c642ce4744e08d2f8,
0x7d0c639213841f125800565df3751a77573be58d3900042df67a10f425f18424c564dd5555c776fd,
0x798090c31258008665d76210000410fc1e99e430158000213841f15cc007d1bb7f5fe76cc600096,
0xe442d1b778e9498c60014a258c65cd59390dd42e1b7d9e87450f426517c64c5555cbf66484041,
0x42d1b4f8e97119c499105460639afd816077b6620903789a1c089b4a44771e07e7415bb4e64784e4,
0x7c9ec8495154400b85996640066ae44015c76dd9864410b83f07a2aab19275121929ea67e9054400,
0x1d0745278d0001042e0fe1c8aaac615d56dac28b80076dd9864410b83f8722ab09926da2d88c00,
0x536d3be55188d5c19a2eb303b8d2766411364a2a8b2c4755d43c53a511e37967378509842580e951,
0x6d95f9f0002d0410ba1cab22176dd57f5bf6d95f988007fa216da210019b6711d4c1b0664dd74d9a,
0x4f50971dd681606556b9000410ba1cab27c819f2a2555825114754505dcd3a5e549a69742b9001bf,
0x864410ba1cab27c829cd75e0599155150776c1b446854001d474054419e678e7315000ae61998dd8,
0x346ed001e875dd181607992eb90c1e07e12bb0000143199eeb001b06d11aae400376e1b4eb976dd9,
0x568410b9e1796ac9a41715000711bc476e77c95c402e4b96ee001db766191043fadaec829c748ecd,
0x871808643e3180081aee31800318e454662152edbba067ca895560582511475458d0e97c52675a63,
0x1061c736b99cea8625510010b46dcd71273399890e21caa2b939000319dbbb508bf6077a1d199042,
0x475137c9928a95c0b2197642c00160318ddb86d3794e454606711bf4751357cb93180076dd986508,
0x86e620b00066d9c664dd46d1d6694db4e237955c8ba1919acc9983b8703e318007a8c6671993751b,
0x74ee742d24389924fe1b68de8916460782c00096152135cdf17ae0d84a180da260cc22a29e90b0c6,
0x75e1981c4107e43150000b20286b071042e0fe1c8aaacae5285c15e636d6adee1375aab8dd5ab6e5,
0x871b6885fd76c54001ec4451d7a0b26ca451505400159380dd258001520c07c1c86643104540006b,
0x539556195cb8500b4d4331800151865fe626fdea7b0b21aa0939955150007a5eb4e0b2000542d041,
0x474792962e86645b303b4c9e97ade74111e002b3ad19226149390007a9ec2c91d4a06a86609671d9,
0x76dd9864410fe1c8aa676da2d64845374450011e8adb66ca1c1043bb311e001d347900b8d5c3918e,
0x3751d5fe232962e57245b30c50ee1c6d91e1aa20911d48b0aa64a2d114007a5eb79d04478006191e,
0x662ca130008add163aad74a499151e4a21d865d48b16f536776484c63d3513000150c61159c66d99,
0x6ac4c7a9ec7a1462ca451e1281aa19825a35381c81d5555ed375d5c4014313000131dbbf6078b42f,
0x6960f848240ce2608a91a28961150b46c4c86dea7b1e82ca454a2190720797dd70b000671864fdb2,
0x6ddad695611300042aef11400104428660d07c1c918300023164e2f8cd970c0560b1b76b63e37d61,
0x55606572e1b4dc4529597ce02158007a03081dd797dec7ca128195cb86d37104c529597ce0215000,
0x31800259b76b44c83e00838350ce2608a8aa65e92940080a135cdeb25800836121083881e09131d7,
0x7b4305f5e715800565de5610955609c1dd80ddf5940df0020f95037825a307207555d7819c46a578,
0x81555562e1378c60010b46e1b115b58704186454158a53184c37d4a4f8e9c1dd849a63bf60581d55,
0x51544914f16893d37c0076dd986441871b54f5df6d14a31a4b5e81e7ada243e4579cc6001b6829d7,
0x79d3d68a460781f8665e7613f0020f37c350ce26a282237c00565df561097c9de4453e002607ad1e,
0x7a1cab1b54f5b45ea4a6d9d481a893180086663769d84313d75a0571d5581943001eb5154443cf1,
0x9a8910013e528c686b071042e871b56d10a4a15e6a9a8b25303b4e97120a31800318df4fd431042e,
0x99851411147319f2f673a35890362c4ddd42f1394f800872200f9d473a66ab0510a104452b2245cc,
0x75dd658982819ac185c7ad2b86353e001281aa19825d95395560a06562e1b4cc0185c4475e624442,
0x6ce52562e1735369cde61194658000565dd375510013e7ade9479046ce52915d0562e173649990de,
0x4a06a866097654e55582562e1b4cc0185365be73245cc109049985131800798465196f001eb7a51e,
0x586450d433899a408a8a7a8b21aa09399554f800319b76b63e1320f584350ce26a4822a29514f960,
0x8a8a31800319ec4451d7a1604f8e9429b58704115054001df545de4263e58000529b76b63e1320f,
0x584c6000aa691bc91ae7b9ad6750c64c13d895a86d16179deb43caa001b71320f4a24a0d4338991e,
0x750350ce2699e92088060d28a479e994a45419cd689d09a4178265c7b4aa001304f62537da86d13f,
0x8f84c83d28585d40d43389822a291e7a6454191f74098926cead18d150002a8c66de3e1320f4a17a,
0x7a5e7418aa000a5150b41042e0fe1c8aaac6d62176dd5376e1402b77f5596d95f6a51d2a94a6ddad,
0xa41d47a506318002d2251042e07a1cab1b58853d76dd5376e16d1fd37971711d44c24a67da2a4246,
0x1aa6a2c94c0ed710e98293e0021950dd937c001042e07a1cab1b54293d6d1a2919e7beda867d5e,
0x37c002a95977d513753d469d36d6f9ac58d2a800528aa37c410ba1c6d50a4f5b44f961578c64a0aa,
0x130aa80a135cdf18603308a8a7a53e2dd1f2ee1c6d5b44f45400299a85a84f8007e111475f63a526,
0x634aa0009680a135ce0d7c43689a180cc22a29e94f8b747cbb871b56d13d1580015854836120da26,
0x841d87c6d85d1d7c18ce570350ce26aca92050429d963198849eee26ecaa001df74d3d469b5be6b1,
0xa49090cf064f80056551374aa42d1b115de7459c6518e6d61c4990f42567552d3adc4186707796d6,
0x561d9864538484131a1c585b44f8006499eb113f001b53c61c51041865f1795d95706699a69109e1,
0x2a94a671993751b475306694db4dd36a2f98d13e8687ac1db4870412a8004f93d4fd13642761995c,
0x216cc5fc281e53e6d4f18729f109899980601e754f800ae13f6b1138b59d7569fab2ba2f13e00056,
0xb158d4fc00671993751d669d35353e1042e0fe1c8aaac6d592755d4b15422613e002197655c7c866,
0xb85365be7158000476cc7c95cb853679a7150c000b83f4a22aab1eb7a51e751049151f74098926b4,
0x74d8e228e4228007ade947904915d07581a92588339436517f6d9608ad8eacce4614cf50c006cd5c,
0x4fe197643e81d431aa2053a097522c620ce2295557182b86d3300615bc9122800b31945fdb68ad85,
0x99d915358b390005555cb86d35be66144917a53641273730910014e87d8274861ad2c5634910021c,
0xa25cae9d4234008ad6e6b0910010a228411083786607825d9392d26209153943228002352333e2a,
0xb315c198ce9991011846001eb7a51e41245741d67b5a206a4962182582b1aac8d634916391db30c5,
0x81e097648d53a1f621d2ac6ab6354db4c465555c6096f302664d8519cd04730460009163ae44011d,
0x1191b1159c651b522ab174a1f7ade947904915d0924460018d6396e228004f88a6d61c104420de19,
0x61c8d002b174a1f7ade947904915d092454000542a9b76b63e1320f849610d433898a5a48225468a,
0x6d88d1a928826195543e2214e81d88608ce186b2234007ade9479046ce4574229924b9ad14618484,
0x7b0910014a6ddad8f84c83e125847c0d433898a5a4822a288d852157b08d001945fc8a151b542845,
0x2a8dd560e02a800b856f998aa9c673069e29111103e2c7b00d58a982e4aa00189792a72a80085215,
0x6b63e1320f849611f0350ce26a4822a28916508a150342a9f4552e1b4df3150001a928826195543e,
0x7ade85f2d9931554fdd2b62d650c00ac6b36d592116297193f001ec7c9582a800b86d37cc7c001b7,
0xc1c410fe1c8aa676d445719017c9f08a1430007c374aa8511147546639f66508443d0955167addf1,
0x919556d4314fc451353f0021ac1c41871b56d0451e95e6a11caecf08511d22994580000da2650e1a,
0x5844081da83411c444f050c0050caaa4a144451d0ce0f639f66510f425547c7067a25a1041e87243,
0x445467d9e82112643d09909f17608760563001b51153d719b450df27c22850c005615c8a5f464a2a,
0x7c9fa4fc0087041108388660782555561f466df1b514658c842e0bc5f12368d630010f979d666c00,
0x50c8d150540019c6651d2a943000a515a1213056000545807c3753f83436899636d5431153d851c6,
0x385ec834362361ac1dc60fe2a99d01234007d0df5111c3c4b86a13d48d612f21c6d08d0004c84891,
0x6d1613199f866900f9d87aa5e44df12e706a88333180086b071061c6d15e1e8df0013f16d1b475f2,
0x385ec836120da2637cc68704110a0766df14ff06941097582c0003308a8a7a913a88b94fc006d53d,
0xa95f186054001df8a1603b9f6449063d0f748c460002c6c62f64c46904561508d5285b475307c9a8,
0x5562891db60cc22a68c60015458ae15bde26da738a1e423400718f077d114758416c46118008020e,
0x235e831943692459181ec18330893fc29ea234008a1ea4ff060fe2a99d0150c000cc22a293f001f0,
0x7ad7d31800446148e9942360da49eb0ce0f587066a8410b81eb264a3dc8d000362e22648cbc87034,
0x99c3401901685a4a4246911ea7a01749d08999e70fa4aad9da34982348008457d651ba5e14a001ec,
0x8994a34a19c19d80cc224fd827a960a68882e61c4848e22000651a97e960000410b83f07a1c8aaac,
0x31a0d0d88d8643f8aa67ad94a48ecd345630018b6454d52800761d96088d0005b235f231a0d84836,
0x6a8410ba4ab24f75e0008643f8aab65bcb86454a3d14db4e924483d78e702e00048ecd3456f001f2,
0x22163444e9518b87608d56955825e55e038870340fa479982605eac11800836927ac3383d61c181e,
0xb61da3dc888e9f23c13016d605bae425d001180077dd3375305c575379d95bab61ec88001f111930,
0x8aa676d101584d26d9ba5ec97001b17022f64c5411b0737c7ac14410b83f6a98d536d3ade20b26b8,
0x2de1c448382ede37a64e9c57d1c8d5508b92be9a2bc005855e7a5d24489ab12b3634b8000410fe1c,
0x9cdea1c9e237521341928a8d2001f231a0d848368989786706760330893f56982a45e535e662e2b9,
0x867067613f568b8796660f84287097002b92de1c448411083886607c19d84fd5a609e9795e35f64e,
0x5857dae61c10619c19d80d4330de2660943938224fdb21c9eaa69216609700036898d2585eb84897,
0x6d161579ba7ae0d55ed30d834898faa5e474fcb87a666448408a84e16c0010437c18d200097835eb,
0xce997a497000df7c45b718f061228444f73b9f64185b0013016caf4463a850f725d55824cc34a1c,
0x209330d287157a5ed30d0fa91d3f7a4b844a6613a2a100af000a5809733a20d7c43689a180893f,
0x25cdf16df177d3058d113a5463a08d5560934a1c6d161579ba7ae0d0d8af89846002190feb65bce8,
0xe1a9963001e87b1112bc0077c8d234007ade94505b0011c469c54284511a3164dbd8be3365d23,
0xb4dce9bd4a23d23a5e663dce30fac5a4afe6c589a9178001c5749a2116452bd6323461b16b46356f,
0x610455e1637a9ec2be28915a411800545d9608c0450515e178001b58c5936aec661000115d9572e1,
0x63563000466ddad8f84c83e12584350ce26295ba4fc5b4a06a86609539555be1f45e1d7522c13898,
0x63578002b4b158d5bc00469176ddad8f84c83e12584358993f16d28876197522c76498b05d3ad2c5,
0xb319cb487f3e8795fed02ccfa00111519d1376e13e8dc998fa001d42a1ce3de6d912a408d89536ad,
0x3e9b18be9264c340f93e81e44b48a8392203e8008c5938be33a459748cfa2a178910343e8008803b,
0x2157f82800146763ea1c77631af1938cd8d15d97ace97020fa001b18be9264d3e10a07b48e477400,
0x261924bd2f002cc672110b6070e819a5c78518798297f95db27422b9d866828008aacb2621100079,
0x9bcce0214a01acca5e666508415d6e518662100064e2f8ce9165d238283b34620b49d48b19c664dd,
0x4fe4516d281aa19824b4539d95bc610515a234fa4be316c5dd8be1ca4a204f83e81dd473a2cb4a77,
0xdfc1e256f4418719c8c5b46c62f1e994c148a3e8006ddad8f84c83e12585d20d433899ba68822,
0xb83f8722aab2b54bce86454a536b899c880903683e0d7681e7ae4a09000765d85d5d5885948b92f,
0x99866445467449f9dc240015e6f5aa8c5b18bc24864b4765d8671945d5d3ae2d6adee159c2400041,
0x1e400091c06d21c8c441865938cf062d1d97608d65c358999c53d7548c22795d3a456faaebc0502b,
0x1c06d21c8c6bcaac41865938bf062d1d97608d0d6266715a089e5a442b998fd5187919a2b57db2,
0xac43e81e66390872691278e7373258751ce9b4870022f8cdb18c5bd65d612e1eb836660f84287088,
0x57c8800185651b68b95f22000867062d1d9760350ce266715a4fc14b49e52219365231229b1ace92,
0x849d80d03e0795a911e505e660900064c88765db3a2b6885911ed9c5ba231ec00221fd885a96d9d5,
0x4284558ddf2111c4c0fa7c4247496f1e4871042e0fe1c8aaac1ee2f8cdb18c5bd65d613a1a27ae0d,
0x296121311c809f15ce18a963164dbd8cc97090007151a6ddad1320f849610d6264fc5b6121f11400,
0x571d51daca1ec005c18db5ab7b86b2570631e400018079bc46001d974e2b0b0000b1c211a4111424,
0x76c7d232c2228006e5af57ec275488001857f487001d25456f60b0318c840015e5c1aab5ab7b84dd,
0x350ce26a48226c4978c59325c000f8428709f00233a44ad0bc2bb2897000410b83f8aaac22087,
0x834a50701f9189783c4c3ea1a425e77b655941da25c00c1b07841ed3e800709bd4711a37df1c18e4,
0xbe6d651800751d09a93e00170b592f001da75a0727e0d0701f91a5579cfa001d976efd816074909f,
0x359630020f1311a869097093d3ea507b5f191d44978d63109f8355bb4eb70701f7324679e557393e,
0x18c8330962ad2b2b9dd33896c59cd164dab8be33b1db16c1976192070dde63c6941687198ce9c910,
0x1d8835fcae489ce4f9850009f0b60d8a81c07c8791afc79e5361400be58db5ab7b84ddb8d5cb9476,
0x615936a2316c5b5872920de09109ed979821d8835fcb72ed2258c008be33a45b06165e7c55a609cc,
0x412453e9d060a497b461826b409837636acb90888addd0007620d7f6140046a1a425c23e93d58d51,
0x52a0a8adfdb91926658d8b6b474d3c461846d5c28c58664d328bcb34c8006e5af5fe0a001eb479e9,
0x58c00518350ce260893f58db76b63e13212585516155cb8500b4ddd1aa1f8754e739d48b1829bc61,
0x27e0d7b609a381c07c260dc2b91ab0479d4929dd001b76b63e545d26160a571824022b186e4ad18d,
0x6d631619938ce918525e79666199169edc48500027cd60b60d8a94421deb6f179850007bdf197904,
0x8241502cbf9128d03e2c0362100151749dd2115a609c5c0c7618c833098558ab46a98daaee4b0100,
0x20cc24151658a239eee1402b7b92d688c00bf1c468612619b18bd93885b55becf74e230021caac37,
0x3090545a7b589debf1c46861249a218b92f1e6b73396c77c006c5b58becf64e2e00175608661d863,
0x88e929989f88c00571825662e003031d863308665bd05459d33a6cf88c0088ddf770dd570661d883,
0x6c6b45c18d1e40081e5e7966677c7b0009fa4a8e6c42f1e47b0eeac1e400709bd7151c8c50a795b1,
0x53d5e6a8797bdf14725e411a88cded826910b62a0983721eac220790022ec0c6388c7b27c79a49d3,
0xac98d5d0ba2200027e0da4a8e0701f6c02b0be44472abad4157c42d56a6779444bf91278c7b00214,
0x885b6d6adee154d6738888002ab748ba9eee1402b7b92d62e800bf1a184a212e80064e2f6c03b,
0xbf2120362c7add403e4e13c00715c04296f8c4e974d938be330ed97ac93c6384a87a8d7562c13c4f,
0x1e5b4870378247b979f156a2e797031d86320cc29996219905458bf2e9aa13c8874ab46384a7f68d,
0x6715cb005055075460ad67a391d4005d2d666ab7b856c2200074859ac479000350ce260893f58e22,
0x79c75585a88bdb18c5791bc88545886695db005013c006d1b08bd936a1771bc88545d2622ab6659a,
0xc218c66ad11663875001327604f83c4cbf2229422b7f5f14725e43dc227e0d7b5440701f91e46,
0x2ecba001aa1d666796d3b854d5719a1d95459ce06f5831d4002547557100b918dab6b36a09a44875,
0xb5af94c8002ea996a875b594db4ef8b910088d5c1d400adee1b555c796669ec663a4006d0b78711f,
0xa65a88be33a2db12ba31aa197aa8784413cb854d5718d668635b2b2338ce002d3625e5786734f000,
0x8483627e2681c4cbf20284e2b7f5737c6180cc224fde93a475469097099f339b08bc5664e3113c00,
0x1ce4f897000c21d883a688a001b74693d6c22fa49932de31489b5870bb1d40022a1925c4f2960d,
0x8cd93652318f5b113c006e5af8c963001ad13212585eb4f80078497338004889a8b2b305c15970b7,
0x7ae4a5b400865465b0006dd1a709b08bc754f5930ce316d61c10619519630004f58c04810b68c998,
0x2de7326a2a0558d535890eaab4e64208cbc68e942f00083c4c869f196d6c1042e07a1cab034835d4,
0x7ae0d97034056ab338008be9264da88c5616d61c7ade77a4410dc4286607118fa9995a339e148a5c,
0x7413d2f1b18c5936ae33a44ce5595a7ade7848fa75a19991802f000794ce786694889a2ba2c58417
]

private def ch_4_1 : List Nat := [
0x29afe5beb46119f1668d1640063192375df0008a4059c0020a724ce0009773097001f14f91a425c2,
0x1ce9bd4a67151614e677e8676d5c60ae1664c0184597084545d6f23efe6258a4d459001494d88f,
0x769d48b161144ce166d3b854d376d556ae3b5ee538d65b72da55ee759158550e5164006e8e355ce3,
0x156ac9dc378245715400b9d6456154394bc001635b4350ce260893f2f06a4a07a87e1d865ad13212,
0x861e70cc224fc757a6996a22f8ce916c4ae8c6a8489974f2e1534dd2c2aab8d8fb9478440bc68e46,
0x65cae256a8aaa6663c782f09f866764401e1264616400164a5836120da261311a86909709f15cd3d,
0x3940027895ac0e3002e1534ddb8d8db94592f1e5b6ad5b5c59001b18bc561580064e2f8ce91ab5b1,
0x9989f108408662aab26760092672ad394ddc0df3789252259d77d4916400755d34910e2d8ad7a162,
0x2ea996a859708546f6311640015a31aa1938ce9165caeaa91f44ae02c2dfb7459b4d3c625e59cce3,
0x24a580dc479126d03c0e84847001d43ee6d248002960d848368984cbf2027c573861a20cc224fde9,
0x9ce71730479425a1042e0feeb960e30f8004fc1406847b84ddb8d53b9463560e2ba167ba84700043,
0x645233a1d8569e511c360fa260f800836927ac3383e501042e07ab0929d411c000d03e9989a449e3,
0x8b0ea751060f8001042e0fc1e8722aab2670d14a01a443a01727e66248006a9bdaae31ae1b1636b3,
0x9f9980611a6f881ce118004f83e585eb68a0d8483689892867067609f4fd5a7a5e544a66268b8,
0x81e669c819a5c57b10b818c993f2868a58276c3e000dd4030379ae69f685b9cd5bf629384b65ecb8,
0x33a0f849d8584350cc6a89a09569a26e851088149167611a92a39b18c5938cd9748d788803b8442d,
0x3a120f8002e2db55eb7b5cea002d91c6d7add5b2e0000f9f11e84c1860f0f8000f9281ea196b44c,
0x63707760350cc3789a0965eb37c55a0893f05123796911ec239989a449e978e7106a443a8579dc0f,
0x48e7108c1a910ea15e7703c0e84823001c21150a5bc3e6ddc06d21c8c6abaf041865936f4e4b7233,
0x2fa8d0662a0300d8482300231af1ab11400636b4ac6b3051b16c19126a3144993b71ab7a5e3a450a,
0x825e50d433898224fc7b81e6608d4d115b18be9264cba7a5e35de719cda0069cc4984390868b0181,
0x7cd99739369d4ea001516148d8bafd39000aaeb86d443001b76d21caac41865aac1dd87c55a940d2,
0x10492871b53a8007609f81ce422a297e8ea8aa2c0e9d4419e791a42039b55bcea0009a405923751f,
0xb83f8a9abab09a38c1747de99381e03e123ec006c62fa499310daa585a214612132fc1e9e93aa19,
0xb00be0328d0300045e2cac00d0b8b009e09a35410407f9dec005010001d405c0f93917002193a041,
0x3800585796a8ae682ad04212031d405d419381e1c40eb000c0022cac02e2c027825412c47f44181,
0x1321258451030003edd8030517a60d8489f81efc038e46a8ae47ce32c00c0008a8a4b62b69a589ea,
0x233a442d2b82f99eb07511f78e73730059603710a0d9381f04000190ea8c5938ce9165c0c1e9ad,
0x6c6922c1281aa19118b1001e57ae129989f10a19870926d4b0001616b5aa1e9e59981064e3110c10,
0xbe19ab01e75246419e7040004a07a1aa196b4ce7600e544e481d850b62a39a2e99ddf76e862f800,
0x388f5466f614e42d8ad5fc0c00278a19cf39000041a22c63164e33a44be795eb7a60d84a661089f,
0x350ce260893f030107c4c34a07a1aa196b44c338c08484658692689b1912312a01f64e3347e66,
0x4000536d30320f1307a7c5e5c18410b83f07a1cab1d4929a27ae0d9183479e4741a5878eeb9cc0c,
0x23c009d9d0419da7515a7966627c42866ac0b88f0020f1307a7c5eb8370610492871b58c5936aead,
0x849d81455a2c4468c68e64e332f851001eb7a60d8488f2691f4cdda7515a73a6d626e13746314158,
0x45c0d9deb09b426825ce938572e29714400688100cc224fc14145f11847a0400023d281e86a8644c,
0x7604727e079989a449e39c43c1460fc18410b81e38e4a040000893f0505184afc03884bf5d914400,
0x1e9f17af061042e07aac929d40300089810585ad6a87aaaead7c5936a1568c639795b16d50a48ce8,
0x2649d64d218c553251b59d90a3a0490724604000154597483e08c0c636b4acd91040350da0f8344c,
0x2b276550087aa8f02000469635b1c257841872f94f5a8635b5ab6316ac230018db5ab7b84ddad2ad,
0x8bd0a3a1930715391849396767ee28640470023164dbda457968008919a3070e80f800395fb8a190,
0x7c474696c6a22f8cc410b83f8a9b1096ac6443e0f800c19aa1042e0fe1c8aab5ab1910943e6c5b5,
0x374aa11e079c857154470003d0aa8e0a800c01d574d5c4906015c007ee28640550016cc185100266,
0x814e50c6432100037500b9ae7ba6ea57d6e3788f002e4400aa15c55210008c52f6f459002d6adee1,
0xa847536b7b62d9b6c596c6de8be92b748fb91002a8849d811814577ee282d69ba8d9411c0021055,
0x6c447000ac02154682e7020005584746a1a58dc27955e4caf9adee13743e2a83e001b4579aaad425,
0x609712303e000e5b91002a9fb8a18e2d6a315c00636d6adee1376e32a8e5b96280229164da88c6bb,
0xad6467682511d4dadc596c5b58be92429936a2c9aec573748f6e9741a0d1816cb0466478a847c8f5,
0x636d6646b7b84ddad010274999c921250100014dadc596c4438bd9310c000f9eb868df6d1aa68a20,
0x43636d6adee1376b4274992512108c00144410b83f07a1c8aaac0583e08db4579aaad4250a843,
0x91eac6d016ad43104620096439d8cb911a208c47536b7b6059b66db6c6de8bedda49a823ebb15c10,
0x81e920f0579c980155d5c0280571ee0f0000d43683e0dbf0107c61ac1cdf30c410b83f07a1c8a9aa,
0x919244381c81ddf7b9d78183e001f130f07aee471042e0fc1e87220ad6676d4cb7394a910e807046,
0xb83f07a1cad6676d54a3a03e11c1c918e5406287c03c002669c8060f69211c0004c5591dd5395d3,
0x872b5154096d4e524a450f0008670727de599847000410fe1c99db5528473a09f0f80083c3c14441,
0xf01502c1703e440f000bf1af83d540cc224fdeac0505745e8926450f8000f0334fe9211c410b83e,
0x64a78210007c8a026e86248001043f872676d54a018e827c575727b198840006e1f55415c002a83e,
0x210471043f872676d54a018e89989f0f00005c84867077609f81df1796500cc2224a7bc01fb6708a,
0x887b81e66212fc848aa0f83c000929ef007ed9c229929e0840015e165b18bda8469aa0f20d84afc,
0x2d400b657db9cb10000b03e44228006e5af57c84002e44003c58db48704186707761f17965034833,
0x410baac3780086707761f19413fc0cb52d40070af92e000c1dd87c5f3608b17a4ba5c5192da29,
0x219c1dd87c5f3943032c5eb834472d4172d40037a19c1dd87c5f3943032c5eb834b50e026ab038,
0x165b16d62f429233a1937608f682d96e9a25d0d11c6461a20727e0da49eb0cabbb2e44048a6a3438,
0x4203c000e77cb009ec710004799a8e0ac2f0b6b51a00037500212e60e0b51043f8722a99db45295e,
0x26ca60003c8a83f86707761f1796500cc224fc680541722a0d8489f81c715415c562297a943340a0,
0xab2b5b71bd3483b82459bfdb40f000054a627e0da380b07c2f912ac0dcb5002071c55c5630050e29,
0xf2fc848aa0f83c0003c8b0de86707761f1796500cc224fcb511e6683692a39eb6c42f0aed9b6e31,
0x99c2f0ad9cad4e5ab0d20eeb226463a195c76cd1002fc848aa0f83e0014db4eb7b60b846838b9100,
0x893f671d3754e5439d1926459181e38c008670711e0d761f179650998330881f07068a4a8e8aa46,
0x3a20d8480615d5c7c9f08a105395d1602690b8002a8e383c57571f08a105745ee9da4704ce800033,
0x340a0420a60003f37a2a05e092289284857571f07b90534400344410b83f37a1c8aa676d15e6aab5,
0xc1dd87c5e5940330893f2988a8b0b50b80005c8a228008361227e071c4a63a62a8b158541ea8a543,
0x870570d15c93df275a059fc58160007ad7968e4d0545e99a6956c1f1be4644049178000b81534619,
0x7c5e57315e4f5a88be336c45e83612160153461996c9f81c330893f1c40e5402e002669a49f10a19,
0x50c5e0011a58dc2be55e4f58d6a22fab5b16ae310f0000f18db5ab7b84ddb543e0b91a8690958dc2,
0x17800542291789b1780005e09299f2248a08a95c561508a5ea3410829800179f07b9052980056150,
0xfcde15e2a05e09570927b9f04145e00219c1c9f762077c54f941e54fca68b05e7c9f039e7b415d7,
0x1043f37a1c8a9aa6d043636b42649d486867c0430001737a19c1dd87c65034826ab0260020d8485e,
0x5e2a826824437c4a65715850ce676e8664a2aacc3f63b064593f7a843001f07b90529800c1cdf,
0x15e2a83e1299d014fcaabb1ea414b500219c1dd87c54f941e511e0d4fe662a9ea0701f416467a05e,
0x7c228415d19d82386707179d87c5549407610c001043f37a1c8a9b4579aa08c230015c5605e1043f,
0x745e89142309a097b95c75e07070308643fbb0230005e9d82308c00b8500adee4b58b5000432d5f2,
0x15023000108982e0f023376e1b4eb7b5ad82e038040002d443bf1af83e12550330893f2ab017a905,
0x141580e000c00713e6298cd582d993292e7ba29aba82e000413781e870170d24409800b5859be0b8,
0x376d5b8d8db95e50e2b4098b099a3127e1964e333781e03a4639423000268649f81ce90b82600063,
0x636d5b8c38b9631579e5ad1938ce9165caeaa8bc68e460981e8666627c0c001a22e95e08eb7b854d,
0x40000323e040a580a0d849f15cc3689afc860330893f7a4234690970af94cab7b84dd79d3d15875,
0x3e83308a5e27cd683692a381f071b16c2468c5e71e179956d956ed3adc97b62d608c00296138484c,
0xb56ad7843e098350d82583c2a15d5c7c060a2026002673a20d8480615c58571ef7d5b30980086546,
0x67de7139f229a09a3e46a340a02412ad009000350d82583c2abf057571f0182880b800be532add8d,
0x240038d9cab5516354db4de19a6640180a5715875dea4140a001f020d169858e02800078579295c,
0x8a9b58c5936ae2f8cdb0099d4741229d82e99c0983e120cc224fcaa029b96bd547ab014595171186,
0x2800bf1b96be0f849540cc224fcaa7ab0141516779c4829866a22f6c4120021a4f4231043f37a1c,
0x41554745e89a580028002a80abe55e635aa6a233ab4e8028001e9d074a760516f6d63164dab8cc0a,
0x83c57571f27c0a6826284164719dde0d1212d99298426000330893f6700a8361201857571f27c076,
0xcc224fe92a39b16c231584781f95b606b7165d27742e000410fcde8722a6d0120983599c0a02800,
0x1616a9a88be336c6315e5971bc384cab756ccc311230e000741d29daad1558d546c04e0940e000,
0x91c386d1b08722f219936a11f54977204446806f99c1da3479be532add8d56eb13101342a7612409,
0xbf5d902800be532adc6514957028000240a867077625e27e0d2a81c07e4679c2e83e50bf1ed7be09,
0xa480a0021a4f42308c00c1dd89789f834aa0701f919e70ba507b5ef8160905c0a74277155516cd5c,
0x64db58c40900012098920cc224fca667158754e67a921648120021908dd802a5ebf01283c9f6c033,
0x4a22a99de9671516cd38561ea028004710f709440240a1043f37a1c8a8178241699c126d2b98bd3d,
0x738a69bd5c671db765d1438120005512d516cd38561ea09800750178261d299587a8e02c8120003f,
0x982e915a20701a04a72024004786a824a6561ea7a1050b80004a2c9ddd04110c301e97695a1aa09,
0x9b80a00038585aa6a2ad6354db4dcc78e6e02800025b76b63e130ce83e12584350cc224fcaa02a19,
0x58178b00a0000a7494f7326e78c386d0818711f2180a0000a6d1b02061cac4866354db4d1f731e3,
0x91a435504d0c60949067098001e9d4929e768a46048008654614707761ed8265e91c1f0724679c0a,
0xbe532add8db8eadb9408b9e4668c08001b404af94c95eadd8d6a9a88cee3ab425b942aa4688020ac,
0x78578722a57016180264f5b58c5936ae2f8cdb00942aa46882b1547a8087524a4899f13a8f02000,
0x75591480909d1e44152175c6064a060240037409898350da0f8344cbf0aa4710f70944028410fcde,
0x2260d43683e0d132fc4710f709cc741449900905a2cacc8a05409002699d9e61558f0283f37a2a,
0xa5c25001468753f7cc1a4700a7081a001b76b44c8496179cb2915e40680b996b40501a000235100a,
0x1cc740979901a74ab3ad016644990944c3f09883d420509d9dc1a0011c66dc227e0d5100d19452,
0x4fde91a94e824a6095d20540b8764422a2c7381f81e6f6722ec001a002b3ad0993f2868a58276c25,
0x98000683f37a2a05e09058a699d01754e6a1992068008641a43d046ddad1320f848c0584350cc22,
0x709cc9cd894dc65148fe5f82a000c07a46a538250548a8b09ba1a2976e2e0a8000fcde8a81705892,
0x284c0aa0f0d40a0011c43dc27300a51273c1cfe7cde34d80a001b76b44c83e125853f14c2a45104,
0x27c1ca4a8e915b10ac2f47a31ad46a64d970382d8aaad39afe6499a629894d41a0001a7c9e609a19,
0x43dcc74269014006ddad1320f849610d4330893f07c1a864410fd2899d1e7a643410057426901400,
0xaceb4644992512044d35484ed068001043f8722a64520242747913878d28869b4068007c9e699805,
0x1400731d0992761541412d51ad1b34e30064206098004710f709cc741449da691558f5441a08dd2,
0xd4330893f099047a4c012d281aa19826761194e29a92095b174a31875938cdd47380e9b5d179105,
0x6be0f849620cc224fdeab9decc0505b64e2545d16e94b4e05212e760140002805069b76b44c83d61,
0x12cc01a94ea14467a8efa49826c63164edc8ceda038e6465995ec09000b5b92e5636d702405bf1b9,
0xa14460254e3be92b5d826c63164e33038e6465995c809001d025e76052b474a49876454780a001e9,
0x75e297e98c34267094001aa1d8244668a92a3a456c4a28c68d64e332f4be068007a44b301281aa19,
0xcc224ff03025144119f731d025e64a111f0967d8181a8643f8aa679f9df024000681c47a4506800,
0x680047c1a770eb8a41a00136622743714c73c0e8a6336319399e393601a001b76b44c83e1258435,
0x361938e42a000518b83f8aa2999ddf098000d4330893fc0c259f6066641a171828b9f603a3337da8,
0xa3c4e0a8000967d819990985c47c2a8a67e5443f86588358dc36123098002d8eb6315f6226766233,
0x6653662274371cf5302d001ee7c2478a1514e05c144410fcde07a1c8a8340ca926c24a0499f12d22,
0x1441c07c8117e2c9181279de82397a048009f5826205f8a8d80fe1948cd60b800545d78ba7d8185c,
0x8342d7ea28665e49d09008df30491f5045c31d87024001e8df6c22f6a0230014c0b8db8662208d9b,
0x70809001cc74269068008fad6470b8048000251c43dc2731d025d44992769a6847581a83c2a09836,
0x6b44c83d610d4330893f3004b7a66c4a06a865891194ea4a8e6c42f0ae31a92b564c7e1e0be606c6,
0x57e318e5946c6a2a55e46826b23d910b400764e676efd81d243658c99c260000979a660690f411b7,
0x98008b9d9465dbbf60757d2427cad8ce9264db18c42e001ec0b62e09826001fa8a40e8ccb663193,
0x231620b4007ea288a40e8cd997a8b63c95f619946c695038003004b7a5281aa19538260ba280b5ea,
0x384f25200e001510b536819990b400039514e1e47aa739d1cf0b6066654b5309003800bf5d98647d,
0xa8cd9088006ddad1320f849610cc224ff0309914411c267dcc740979911f039e67b273791890b629,
0x9422001e478d364e99976e06098007ea29664b66315f99cad8cc3f865936519b8c63927cd86c588,
0x43dc208dcc74097511f3991d608b037c9f06ce0f415e30aa6803800088269ce7473c905319922606,
0x146840fe2a05817001e478d38038000240e0d41683e2a8b04c0fc178251c43c5108ded024000391c,
0x70823731d025df3991d605c227b66e78c264d9fa66405001821447d1b88c58822001f203a6e7b5ee,
0x1008037e5fc7fef5bdaf7bea363e02413c0c04008b8500b4eb701484048098983583c4c4710f,
0x4910e974f32d9cd5ca64b59d0030009791c43c9f835b06a01c07d61919e702400539d8768fa43008,
0x8a5992d97257ed66462c581d40412c63d899ac0c001e465a6b9ce8a731ea4197d12c10001db766fd,
0x25f17965060833030b5b92e5b5cb17ae0d8484081da6b9c10766fd030008a4e12d97b04000031fa,
0x731d09901760a06301994e9366426b04800766fd05c004190c4a4c0235cd74582bf66404800889f3,
0x4d8b69d4e4739cf0dd0653220731f19cde62414b08c00b91918b1d47541204800695a65e42200012,
0xb680c0015f5c9606462c7511f3bd2c63d899ac240015108ddb765243ccb66182300182818c066586,
0x31b77212f08a0f848237ea29664b66187c3c824b91928b2d77511f874ef74a28ab9ec6a810b7161,
0x7b17b08c0086b071043f8722a6d191882e4739729d4b679227088006ddc8088100022699c3f86408,
0x79823001fa6642208de40961909008088000fe700f41ba5a8a6542500219940097c424002278a0b6,
0xb98c7b9d7e664f38192176c26001da022191043f078258722aae4168824a099e37adbd4180e5781a,
0x835eb0701f5f6462bc220000c0d43683e0d698100895908c2688824030000fc258a9e462591456e4,
0x8aa676443583ee4b99a6096e76251531d7e66606225cd75e059901108c0086622025f16081781c9f,
0x8a58222c2a9cdcc789270a8007918978d364b1156f4f4581125fdb00a8005642386422020260003f,
0x267e9990a83f8aa676443583ee4b99a6096e75f98931d150980086408889f3090090d5f179667,
0xb91929aeb36418f6392c0b4006188b608c04da75739067327379a2847560a4deaa2995455392402a,
0xb80068a452be935811b4769d3c0ee67d140c8008a1e67b273a4de2581084b0485c99163e6b0b800,
0x748370ec2d0b832585796a9a8b66b5abaafb46d71fc14260615ca6544a4e120ee07e07500cf35107,
0x950af0c800619363022e22ddb4842e001fa8a5990a87c0b9e4626284b1ec582930a8009d5ce87620,
0x2414b7c4648821d9f43730c1f072440f0004e9213008b8b838001e40b82e0020605dd981c1f07246,
0x8492f0d43389a670fe190202a564120c9996182e9d5ce73d4c0f1d922d2403000608c0419cc9cde6,
0xc80076c8b8b42a0021b2d02600275739cf8b5fe665860e08b8ad926426b04800030266ddc80420f,
0x73264741d1b5972048006ddc80420f0d62699c1262432048007f5fe76c3c001860a982818c062948,
0x30127ea046663f900b66523b0300056423864080f19904a22090090d5f199e2e05ddb7642a9750e,
0x22209032000127ca28791f08983583da604025864088882408c00012046663f900b66523b04800,
0x3d15e47dd43de2caf59106c0083da60c83f0962a99d8979191416e47ba055c9d720a880f41ba581b,
0x881a60941e03a4a7ac1b0001b0d62699df029a090fe19414378722278ab9025e59cd8978d154d9bd,
0x739cf8814c7949052c1b001894d90778c7f882ac7503d0001b76808864410fe1c99eb90d43683e0d,
0x88258929e70f40006db77201083d2f618358988399ca6816094443f865d70dde20218833c3d9d673,
0x3ccca48443001b77201083e124bc350dc1f99c3f0ea1990c080f5d43222cab191af4c91fd810f800,
0x94410fe1c8aa67ae59105ae45d40e880979690f32c0e0000e7c5e59681a038000d62699df00fe63,
0x5c88206c007c81b666087ba05825d78303e039da021d6864410fe1cadab90e6580380010e0f0c9a6,
0x4a4320018978d8a455484b1bd3d1944d11247db05797f7522c0a9928ac320022a99c87645dbb922d,
0x4b13a651e3b421d6a80c002750b66b7481363d0c22915068900f80088809794329d673739cf731cd,
0x383c6641b0fe19020326ddc80420f8492f618358982a8ad88b91918b1d47562d5307fad43e6258a,
0x8644081c178aee46462c7562d03a750b66b04d9063c8a4ed159989004c00625e3aa00e0000c08d59,
0xb92e56462cb9dd52797b8b4b62e51d63ab32dc95048006ddc80420f84a0e800350ce267ae678583f,
0x6c0f7579073f4cfb917604c000483c6641384c9680a0d849f17943669a670fc4086607998178acb5,
0x15e164230009e8b19126ae65d97244ae733cb667d7e4a8e4a78cc06c00625e3455366f4f44491f,
0xda2669a670fc40866079981704e759ce7173dcd785084252949df0608d32e8232781b8b2e464413,
0x7a587a5ae0b6adfb72dd0c800b91919ad9063d3b42115241e29cc1b0021325a02836127c5e55cdf3,
0x5d81b000cf0f83e0028a7a45ba65a810c00456a841de92407fa2a71ad4290f800b5d919ad8faa0c0,
0x1021981e7505dcf10d95456a8301e9a58a7a3d9f51c3e06c807c9f029a09aa53b32413002060c81b,
0x8a5601e0b62e6a00c8007c9f08a01b000136ddc80420f84a0e800230d433899eb7ce6703a166183f,
0x61972644fd9ad1563c2d001c80420f849860d433899eb10e1665515aa0c07a69629e8f67d4706d87,
0xce8aa59950b400838230ca1325a0d849e50da26698258667306c9f785e27ea299990949c952d82d,
0x835368a12c89dbd7c8b95817f04c00802026dc3e001f30b5b76c2132597383612469f12e9a6861e9,
0x791150b5c80420f038330b40084df186033038f447d343dcf641d053b02d000130b432625e379096,
0xda260c8177e81b04c0083e120d6267ae678583f1021981c3205dfa06c4600206831f20c800625e3,
0x6ddb084c965ce0d8491a7c4ba69a187a433a2a966540c0020e04d990b446698100961925a0d27e07,
0x7282d9cde17892704c006ddb084c965ce0d8491a7c4ba69a187a433a2a96654120000c0483e7cc13,
0x84c96849f1795a68603304c2d11a73625e40392c6f5a96c97f04c00785e249c46001b969d7b0b400,
0xaa0c07a69629e8f67c48665bc729bfa4d6205db297d1b7c9e63c5829c52d34c0e0018651db212000,
0x80e1b098410fe1c8aa7c646e404c007cc137201083e120d433899eb10e6703a166543f1021981d15,
0xa58a7a3d9f121c96ec4b85693124480002605c49589b2b311b0ee1c6d84b001a96592c12400665ca,
0xa2b5038006ca4046c176da1cb303b124007201083e120d4337ac4399e166543f1021981d15aa1e9,
0x46c480003e04a0e0381312096836120d9a699c2d0fc40866071263f5ec176ed866f57f6a51bb31ac,
0xb32b50a04b001b96c84981d1d46cd76da1cb303b124001043f8722a99d910d60fb91a65c82d6c9b6,
0x264c1a957cb5b918e74991acc4c001866f5c85857f889ba6a4095edeb8361269c9f81d1b05dac,
0x6ddb0ae6224711a1304d6a5477152e765acaadd374975124005895f69e122d6e47aed7b96d9b9c4d,
0x135a9139866f5616e9eb8482d134006c2b946947749c5aad2e6b04e000b5b5972130001263f5644b,
0x875d271ab346da96395f13400b9172134006e44c136226ddc872586130007cc4d6ddc86184d00009,
0x7382e8750c7cdcc9cd3678c2e001d271aab6b2930b88d9ccc0731060b800619dc1f091135918b1d4,
0x4552c4d8f46a5b26f5125fdb00b8006ddc80420f848230d62699c4d6c91d46dec7c9e66da1c0de6f,
0x87c4c001b76c1c14c0490016257dbcb9ee4b944800048864081244c0ba22025f3794469cd89791e3,
0x386737b20d790b944c0c0001083e120d4378989199e6f73dd973a2e0e0c0791069cdcc0e0001f1c6,
0x6ba308cee1402d3add8b0300e0b999729bf04c486c91d46df2799b687041864081244c0e02288846,
0x38002aa0d848b9041134c1ea6a2905859f038000040200df97f1ffbd6f6bdc058d6376e2318f197,
0x4711a6aac871dd3ab991b0d8e09a250fdeb836670d813001b24751b125b6870410ee1903a38b31d9,
0xd6670fe190999a11ab5b202876438b318e04c006adaa4b446001c774ec30e000a728a6542e00130,
0x999e6698e0e2b242d24745d59dc49049f1c18350522604c000fa22538490017f6a1bd5e4130420f,
0x730c6836732e9e3130007a03081c3a34242485a21ca4e0e0008ec136ddb0ae61c4c11c468410ee19,
0x8b09e134006c2b9871304711a1061968449049e57c70634a090d4339bd5599c2e7395c7a83849d11,
0x686b50a04d0fb071043f8aa20645da752bdb44da13000795eb836900d9e999d2b448404f2664189a,
0xfe196841c68a07ad42e0a05b0f94e876d1738cf1fe7541d8904c001317f08da86f5304711a5e446,
0x4c007dd550e15c0e00003848b8ed3add8b04c4c6ddc80420f8497f5e4350cdec2bda899d1d91446,
0x1061971ae3b4eb71250b62df104b063497c8243589a6f306677392b0e23b09ac85459a6aad8b72db,
0x51bb6adaa9dedc755402714daded8b6ed90e000729bf551bc04dcb6ed796ddb0ae5c18711c46848,
0x6f84646ac871848001b0ae5c104a1c4711a8fc410edf17195109b0642d1b63835899d16a6b2552c8,
0x10dbb65558551a91d12c130000e0485855e6ed546a51b8e1d36b151aac96849b66997b120006a1bd,
0x12000121c80420f8484d0d4338984c120008fe406c84e00151579706a1be11991b22ae74c4d0020e,
0x414bf03400528448b11278efe0548a12000121b76c2b987038468410fb070e0001203e5444d579bd,
0x4580f001a9551bb69da18480d939ce7826f8794a1218eacc4c0001f81e66bf40f14e2c5700d30a8d,
0x71b07021f153de51312e461ab03eab03c006982d0b4007ac489bdce9381f81e66bf40f8b15c26cc2,
0xa3070210e879e577a5dbf55c220c218c7fac93b63995458681980f001b0ae61c4711a1043786609,
0x26438000387242d83e120d433898965440f57823add4d6a1bd11ad56462a8b11c46ab50fe19755c6,
0x720082584f0003e1254e6dc4b134008aa675284c001eb4710f67de77402e915a49252e461ababaaf,
0xacdd563a1e03400235a418e45ac85aa34190760714c0051dc54b88d3092c4599519868144006184b,
0x1303f8644d13db76c2b904a1c4711a0203b0de097adf1569e5145a9551a114c0d939ce9bd4a1222c,
0x644260010bb21d16ae769ddd5491406489c536b362c159ac8a835e32e84d001b90b60f848350ce26,
0x5fd866f445001b76c2b9871304711a1043b865a909b070218e7c424ac95a0d6260504d74eab116b3,
0x12c00021d9570c512e0d7ad0f025e71043f1303583e470783190c4b000362144c12c3f12c006a5b2,
0xc1eae6483f44c4c640169d8260000e6d954aadac038004c1a85844b864410fe1cad9b60a17fad5ac,
0x6f5c85fc96835ac0dab5130280fe19b31d9034000984546d1d74c0e619bd7215e5fc4b8d1ac8921a,
0x131300fc40866076a0495859fa41ea44cd049d0879c729180e0004e03c0d0983e0484546dd303986,
0x618350ce262a9bd7204c45961578960fe197c1ba125580e00e0011b474aa7ca0d8495c56036041a4,
0x98001ae457a1057a8d5a29954569629e8f685473d11278e71994406421703c001140e6e42d83e12,
0x76e07438307a00f0000f09838939ce2ee6f85d4a1218eacc0f0001f1ca074392434038001474b9c5,
0xc2079983a34242491a21ca4e738bb8366f02d4a8b2b324c45001b90b6122a9eb2995c5600f23417,
0xd4338995a131e503d305555c560451ac307a0af835272e9cc78e73038000c24281c3a0c00042de8,
0x6a5c35511a6901084a452bc30001b76c11a03c00039b76c2b98711c4684186449049f1c180834a09,
0xc02d7260f8691a0d6266a1c3585167d1f0560300003047430000aa7ca12561a66ed79585bd12c00,
0xd4332584c0fe1902049025eb585a86f5be5504d415e87da51138007ddea4ae8a6544d001c603c4b,
0x839616f4465e6b569a0f848289143568c4c0fe190201c81c3a921f6b447f33d0d12c000b5c983e12,
0x6ec450b6120e24e73a6f1111278df79cd05731e89440d0011d114450004b1391d445a970d546ede8,
0x8cc0c374130340e0c04b6ddb0ae40f8711c10619124127e1f1348088265056835899e5130a657158
]

private def ch_4_2 : List Nat := [
0x38939ce9bd4a1222cacc9363a0b038000040200df97f1ffbd6f6bdc058d6376e2318f1976ba30,
0x6c2b903e1c4704186449049f87c4d2022505683579413448449bdce419f67327f0b40078df7a0813,
0x4ac33a399504c007d1616a1bd5e5a683e120d4332a84c1343f865057d9e8922450ea0707030001b7,
0x6f413002261301b299f081609459050e9d7651f60c840836577ad61559bd119e55e6b504da683c27,
0x2013002261301b299f081516415d7650730ca8d1020d07438000130d43683e0d69810471eb58579,
0x604cb044000c158551f27d4136a1615799f0e0350da0f834107ac9643dd0544559d8168a83f86650,
0x698102aa1ac1c410fe2a8819152816536d3addda09423625517509745455af50f31e76368f704609,
0x5d160dd5e5c194880466460c782ae07c1c959d3110006a161578e067d58550380c0000d43683e0d,
0x12c005792f5c2b711ae3ad6e50a2e7b46be1b04a63a8d7ec20168e6080005615406df029a0582551,
0x83e122a8301104b4bc20add1d458c23bc775a92b3041100151381fb06d618a44664a2cab9d474a1d,
0x15c04dfb8a59e22d860b4007641776e074381c7a24504c000b4130f8118984c0fe191240872010,
0xa38270aeb5060000b41b7c0a68160904d164143a0dc20745e8882437501fab2770c8280518eac820,
0x9643406000561540e020000205615406df029a05824384583a05c376520c1001f90c18b44d845595,
0x21c80420f84833061a85855e67c200b5f02983881609415660e837871e888243914c825ca868a57,
0x881915294db4eb7739da9d423624977511543ebd31cda3dd815e4cb30da291018002261303f86449,
0x4712b448f40c0006a16167deba71387a82b0021909008090000f8180d60f6981086b071043f07a2a,
0x7a2a6454a0594db4eb709423625e3454306a02b585587ac6043d454e27a740db2327692d900ac00,
0x4ae8378c20001eb79e5712c006f5c8584097ac44001a867d610d0000d43683e0d69810258241043f,
0x816094583a05d94830408341c07e460d04b83961021bd1196b5e6b569a0f2ac270cc37a383d655ce,
0x29a0582413459050e8375add17a24890dcc07e7b0c9e563914ac9e30526804c00561540801b7c0a6,
0x16d1c7201083c2d0cdf0a2905655e8a5a4568da24b4130020e584086f4465e6b569a0f0a02d06df0,
0x8a1fb8a5ea22c6d5fe8c6583d0002705dfb06e2922d9e618270027b0c9e5b4d4d60d9a09c0004deb,
0x83690101e99edb37941b0001383612102070411c09dbd0f41b7c01745a7b0c9947956604c0057017,
0x654a74541d0009666c32001c809c270020da404081dea0f5058a03875d6606c1b000961100809c00,
0x8984c0fe19080136a0345841b7ac270742d040960240804c007c0a6814b2a3c1d0c81083c33a282e,
0x81c4905e297e88b1b592678d08b1866f57f061f15a5e5998a0421ea65a8c04c0084d9b060000602b,
0x1429009ab21281b001f2570178a5fa648d08b1292801b000132a9f283612571580d8101303f10219,
0xa583078e6c9ac525358b07400836122e8bb1084781de39c6737301ba08a69ecd556017115ea8a4f3,
0x568350ce267944c06caa7aca657158075db76422a180e3cc51038008a5fa156281b5927aa8c65515,
0xbdaf7016358ddb88c63c65e308cc0c3740d044136ddb0ae40f8711c1043b86449049f10202434a09,
0x85ceaae6f120130001105ddb76610439e17466404c007ee0422d9e8fc1100001008037e5fc7fef5,
0x476bf63809001b76c2b903c128711c106197c5eb09008349560d433899e5130139ec1c07c7b9124e,
0x9e6c80a41b00096090080cd6b025e57c5eb9ed615e4406a046ad4280be8e655153618162102574e2,
0x6c008a0c24763b65022002d353583668200022da04a330a43444a1074006499eace6b6182c640b6,
0x6ac464b55e7481d0020e10deb65616456a827e077a5e39ec3aa580629e75a3c070d1316518e0741b,
0x1d8b5d58b1915294d09a81625e34ac290005d30a77445d1098006499e619472d99463ab30b2c8,
0x8b1866214b750b6362074758e202b3a35d2064a7432450b80a02c0a0022d7562c0994aa053878c2b,
0x2a55490ca1028000241083c330802202a0e10c1b551941d11602400020296a0345855e7ac2b6499e,
0x85915aa09f81de37a67b0ea96018a79d68f01c0a8b68175426028006499e8b26b75590459054ed94,
0x215157970221a81199166a2cad6ae7547f0b10e7440b9d99063d3b054000548a02c00838437ad95,
0x83c1025824064000560e2581083c3310c0ab4d4d656d5aa023b5def7a568a5ae0b6adfb72dd02800,
0x61822544e0838220015e4bd70adda81196aad6ae1882802eb29d98e64116088007ec110895c06c00,
0x5455e6a046ad6ae0a00b9d99005116ac98e0280083a167ac240015c561db7642a8b50e6499e8b1d1,
0x24000fe1909c190d62606c3c0880a025db0aa2d6199e024000281776dd981e2d4384064a2c74424,
0xd43605a0f08c19091a60404107825625e3454306a0345869c7ad1e43e4374031816760e455ad817,
0x404c0fc40866070600ab4de59ec1105c110014db8d57b94bc0280004c098a84c21d915294db4eb7,
0x20d84836698101300ab4c3f1021981d8b061e5998665727805c8b8063f6780a00009836120d9a6,
0x650a95524328413000017fef5bdaf7016358ddb88c5976ba308cc0d038048119e9023f650b68ec04,
0x536bd240060019267a2c04dd504c00b4d4db556808ed7b82dab7edcb74160026b9d45d01d084b13b,
0x240d881d0733c070020e0904310207656660e915aa0067bde9a58a7a3c1678e7501c138b5d58b191,
0x4127674016000136215d3fd156259da041300013454073626604c0065589a2a811a45d9941300115,
0x9d8160022d335d58b1915294d5c26f738135e5eb05915a59e9411390689004c0065589a2a817a45d,
0x9c350ce26018150202004d926781d8b1886a03475561579eb750167a42ea3c6c018004113a7405d,
0x3c12870350ce26470080ddf17ad5a796661a01c07e449382173aab9bc48018008a88704c000fc19,
0x30dd0340e0103c8a813649db8b4080000605ddb81e2d648d98a8060015c198130fc06065b76c2b9,
0x1d89a04c2676cc618b301c004540f01c906213940cc06040700266068d841988301036040f001fc,
0x990544dd163a77ac81401c000ec28ab00f00066018cd0f849539b77201083c155c0359bdce8803b,
0x6a0835791d7518e876b37480f0022d7562c03d915294d01c070020f064101241200007024490420f,
0x1d926781d8b1866a083579d4876207483bacecc63806000090f8496ddc80542001d926781d8b186,
0x8b1d10243e1254e6ddc861951579a811ab5ab82802ebe9d98e175160180003c060f8496ddc805420,
0x65dae8c233030dd0340e0203f86612040490440a01c00048358980676c2a05dd981e2d43992678d9,
0xfe1901c120195c5601781c70024496ddc80880100001008037e5fc7fef5bdaf7016358ddb88c63c,
0x40200df97f1ffbd6f6bdc058d6376e2318f1976ba308cc0c3740d038040f008
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1073 75 0x1c00000000001b7800000000017ff0000000001affe010000080000000100010000400000000482000000000c8000a0044004800000c00640042400c244600201732000040040000040000008000200000000001002040054200000000240240050006000002424000093400801810000000100000000000000000000000002002200000000200200222220002000202002220002000000000f8020620bf22c000200000008000008000000008001400004004400440004400154014000440400454004410c0201204004100013310325b3000000004004510000000040424000800020505015560000000000540114aa30000000000808008a484040156022404480410410412aaaaaaaa80410400412aaaaaa828965961965bbfbbabbb81041041043333333300888048863165925b7494596440bbfffb8111101102cb20b20b0db18208924a00b00277d5d75777750000000000000000000000000000041000000000000000004000010000000000040000000000048400000000208000000040601651410441650006040049d51330303b313b983b80039a3a020602182a020200381822020a3b2aba02809008000000302360010b22802011240020076022203323250123ba92eb1fa2a2a1310280017fffdff9fe7775fff54127
      ((0, Nat.shiftLeft 1 128) :: (Nat.shiftLeft 1 123, 0) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x149d57c9f2fd6c51131eddaf1795a304db000000404ff01c0202fd01801c0e17239e7180,
0x3c57cef7521b02000f85a91010040166ce923412e7a5f27cd30000361b4dc90c9510ce,
0x6e2ce52d06bc88531e9b16c422206c52a52da0851aa1f0553a9a07ab404355b080965700,
0x4d365e05e8131d0aa03b13000d1419fe22a56fe0c005b10d4a5b01c100057004623a50c8,
0x685be4443ad35835828ecda026709cb57d472e08ce610aa57c1e059be0d8abd5f92c989e,
0x36e0d2e7a2e27c980059de568c1369b400ce684930600349e97c5c002311d28643716729,
0x3d001089f3a9d000a754df150aa5b1d0da00b8dceeb008c0a2261508cb1ed6db75daf04c,
0x542c46ea353aa4003e1ca15500043a60ee7d47a9c0037282c51e3e4f802649a66328fa8f,
0x8a58eba5b11036272d0d5042a111ec06594f03d8952af1ba9d98519914400a353a9c002f,
0xa4060355a130023b522d97c00742e2192e756460d7cb35d99cbf1e6c369b92521cdab621,
0x9c0366c67148aa311308854272ca38400b5f5380158af200ce7f4107c801b36148aa3026,
0x108826d4d148aa3113b68442af6962d8011496b543f4d55002302b14d52b619548001f20,
0xad96c214eb10020118158a66d5b1144c4a1595d74002889854232c800011ea03b30400aa,
0x857ca4af130dd0e9860984fa9d619d994d988098002f4fa1d30c1291f53a52004605336,
0x474a190dc59ca5a1222fa9e82b6aebdadb6eb790eb5621406a278280cda5a670988e8f54,
0x963da5c41a9d68194105130e85c4325cead05f58cca26002311c5f26000997abd9b4a28c,
0x8c8a2301209002cf6870387013cb5319e76c4695f02268c88c482b24c4e312d590542243,
0x794400692eac09200c1b363d2055d60ce0f73b49605b8ebed1b412b82a8f2d09c4e2a23,
0x55d6da413a3970001224a5d9651725aad2e070cf1e73fa08d560ae690f4774a090027b3e,
0x469d0e80007b9ed5697038678f346d04e8cb3e8015d7657adce2610046057540ec9d9c19,
0xa39700c119601800973a2aed36ab5db5ecf7374b292ba0884cc55b37001c0e179cf15600,
0x21c9d53256736246ea72ac27ccb3a2aed2b8b51c00c000a9b99651725aad2ab46d04ae0d,
0x6c764c902cac1deec8c5903b275483400c909348fb206681a271512465ab5414461141d,
0x1ec4d20248cb68cb18aa5903b2754848008e4a32db8d58a14446e4b55a5574107c82a8cd,
0x2d2780c0025bb62e70002e6f26e001c46e33519700051725aa83695590c000f1ac8160cd,
0x58abcdf773734244291546226110a84c7d2ca38415039b2b31ab141182e3357382266650,
0x7d3f6110c135c2f572bd9b6e774308181a490910d9697433363d20302c0b71d7da34ae5c,
0x8f0345c675816e3afb84ab5d2e09a09801008c892261508cb0240050a58f00d003ba0909,
0x65945c96ab4b80511321bae12fa7ed05e6fb9c89800241446450000a84662430025d0ccd,
0x6696e3d208e8a644fb68425d308189406200379c55e57001baeeaf1b8c9365000049ec26,
0x14682e437801fa668499800140ac54c000964bdec22000a444049b010011d9c824b400,
0x8f480ce0f5809a3057188c4010c873e8b6006696c631e90474a2299132da05c372beee31,
0x8c098ca35580c4002b3009e322296369ed64988a4091ea6169f709323ad275b2517000cd,
0x9dbd4b918090a226f621bae12fa7dce46a00248c52e9965b50a2e4b55a5c0f39acedea5c,
0x90a226f621db5d7097d3ecb969b55acdc00703ce725c0025d32cb6a145c96ab4b81e735,
0x32ca2e472daad2f39a89c763b00361b8942800114d58a45427461dac0ae59281707600,
0x8f480532292b40a1231da390cd27295ed36ab5db5ef4aa484c6a00704d1d3097d3ecb857,
0x3c002b766311c400512bb2ed28eb534ad76d7b3de594aa4b50271eadb34c5661d8006acd,
0x8f480532292ba1a05091940008e423945d2c6a1e19b838f48c53256c1f4007114c965450,
0xb4b81e67d281664c786a36a59231733a4e8a6b8c400ef7439640b045169ab142c96400cd,
0x65c2684fd079bc5c003eb2e840f740d8df2658198c55b1a800626e8c0acc1191a8edc96a,
0x9a3815af67c44e2a128c0909a1438889a814003905d18300d46a00090a226f61710d08eb,
0x8f480cc0f37b2d1c741a800921466c7a4066079bd968e3a050003528b2d1c747e99a12e9,
0xd59a974cb2da851725a85d428c5a41e2b30464de226d3f4cd64848b1d3089b0245c00,
0x685000974cb2da851725aa856907898df187e99a3c2b3046612226d3a61164048b26c26,
0x91b61b928130012e86068340170bd5caf66db9dd0c2314b0505c2666c7a4066079bd9686,
0x978d8016d7b04a306014cb2ccd41a8024b2a6c0c400e8714e05c0066c7a402991495d0d0,
0x884ded31a83986958150023c34a84d8602c1b46051130a90e5ee611c52b208180005660,
0x61b14d83719a886200bd5ecda52578dc66a243a60f2300023192311a8c0522a8c44c2415,
0x6fa2d2a76258014b116f92401329812db66c880ec0174bb0c502d13d4c096db364406200,
0x8946db6520012d86c536140bc3b5131c760052a81bac78894000d13f8ec92fe3645de11f,
0x699858ea0543e63e5900442226a308013a9e2a16800501f3e63ed96da78b2005131de91a,
0x3f925fc6c8dc5de11f6fb4d2a2600165fc6c5a168ecd38faa18e402a4cca80029165685a,
0x7356193286e48e52d0b7c8a49551fb583441a754a5a23104665f4da41586171188eca8d1,
0x4b425f4fd468345c263a2384c003497454cd13482300f090a227377b054224eb6db8873c,
0xa40825a1f17028186f18002bd536b0b800180d56830003a2385400b55adc8519a15d96e9,
0x84be8633996d303e3b00422680904801f448844bebaf618800242889bd886eb84bea7218,
0x9c9525ef69589698200fcb4b200240b26c5400321a12218460566014812331e9b08412e9,
0xa9d58171496b548ec205802302b30466c8290247ab65984ba66809724d9782c2d001f508,
0x2a59254e23700128dc59b5d9e3b48499acf17116824287644dec4375c257cfa7239a7251,
0xf2cd9ece1849e90426b8723c8a3ab09a438a3d801074004bc8f2d10531b0b3678c2901c,
0x90a226f60a90dd7097d4227274979b88f8396acc40d8a61b8002315c525a1f23d316ad8,
0x9249c36d7ada2894755e1d80125a6010e8006460d66d8928a4091e9b56c125974c24b200,
0x389b800b36748649270db5eb68a129d6565a7b3886d2a2a1e000e99a4e9c8273a36166ce,
0x60151c8d21c04ca360a481c540005030de0a001ba302b30164ed097d420f0d86d4953229,
0x11890571489c602a1208bda62eb84bea11399682aa6160d10696b5672cdb0dc35c9514bb,
0xa98583441a5ad59cb36c370d7255db00a8e4690f42651b05240e16000a98d3b9e02cdd19,
0x93b9818d7b6604df60b6d3c0e0c00361b925b01216a41a9b98196cc09bedb4f03868000a,
0x34976c016098223c1a0051da4c2a83c42c008c88c57149685a3b3963034d25d0d2cd9c2e,
0x34bc5c5605f039c9380d000461e8a4b48eb521474340d4cb3cb065a585ac01c8f0202c00,
0x4c1e43c004f8dd5e1e00344fef230c59ba1a0005844479686890548e8702f4b0b002c92a,
0x8b2818e0e002f5a27f7945c7a00291b1fcbd8db447000bd5ecda1e198bd5e1e000794487,
0xaa4b6c92a07838d2f1711bd7d3c720d1cd1d9bd644017a187ae3731c0f4d81a5fbc0d06a,
0x8e06800683518d2a160004851137b054224375c25f4fd84234540c0b0ac6c1b0ec788e54,
0x1e06800a243a60f237000bc66af178002c37588780171b98e02cbf689fde47b8123dbcf4,
0xb24a84a7134bc5c52b5f4f020e41a4766e1abd5ecda1e1b8cc5eb157d2a88391f05e288b,
0x3e0e0001a7492a113404a35f4e49b136276c163e2db6495175e2c40d00212fa7e952106f,
0x6d908017abd9b43c37198bd62afa5510e43e0bc514a3c1e801eaf822cee8ac61d0352271,
0x8bb74b000271082cbf41b44fca088bd1bd1c290006e4221002773c2713800f463c6e0d1a,
0x9dcf0085816b44fe5d020017aa4168b4013016a6948db41c44ba000b38d7e83689fe22a5,
0x95896113404c75f4e49b426d8b25e111e32a1c234de3a3aa0910351edc6e775bb1481ac6,
0x12802e242b98597ed13d895fcf44e058004a3aaf054008fc71bc2500234541a0006a5ef6,
0x1a801bd40191dd62af1e0f92a2d004bc44b25e3e1a84578d469653562bc802200225344f,
0xb791696178a0b46a38530f9f2b1200cac3406d85c003c58bf08032b0d01ba38002b15e40,
0x6d05c2e00090a1d7137b10c440059b3a432493b5c1d18389803a2216136272a7c38adb6e,
0xed501e041280034fd333d63d099dba610c69a0263a0d47211c8259b5b190228c1c45719,
0x8f35c3b5baa03c0804003f4ccf58f42676e911318135b06cd8d2c8b3231b4b3674864ed7,
0x6333e764e1d96a4cf10200118c868488531e9b025d3091a0c703290780306ce90c924e1b,
0x6e36910926c494531e161c590559b4ac12f6748da1254020001a9963166762c002cc080f,
0x1648a4a0e07b71b49202001660f6831ac84e07801b0b3c1b3a4ed70703800292a0b00004,
0x44894009046498cac667bc57d3972080a3431789400dc6d2481e00300940812113da1236,
0x90c901c0e0003d66256848830542447426671053290461ad1c215f029459833588f87270,
0x400232048c048502289bda12159790df4fd8411d1b2d128399cb36c49698488e8804a00,
0x288bc5a007302ad939b731ade8cc08fcbe2c004a124f1765817d6572040a207a484c111e,
0x4371aab36bc9c582e23ad5843f789ce4d4e080b41ac667cec762d00138d2c6af9300aaa,
0x9089ed0921be9fb0896a345a0e063388eb35ab71b44144570eae6052fa7269630341400,
0x44530ea1796884411d060008e1f5ace482c6ae035cc695f05c00370b894462415c522718,
0xaa0643b2707000191815c64080c0004850220744ded096710df4fd842cd1a0c6e369b125,
0x551440e0700464471496821b8d5598b9af271605c002b0246408007e99a12228c56c561e,
0x8a4b410476ab5e4eb5610b07e41789cead26a70400e0d6333e763b038009c696357c9805,
0x809ff0301c2832e9774343200824261efd0c8001ac667cee72301d882c9482a0701000,
0xe8cd9835588e4e1330f000bc6a588780085608740001013fe060385c35dd0484bf43800,
0xb987cfc806887492a77a1b26f1725bc23ed36fa5408005eafcd8503507c017abd9b4141e,
0x5981c472f238209c696323190d09106042542b4742620a65208d4708596be052887ae242,
0x78c98080091591a007003e9f65c028012c048c048502289bda12150890df4fd842342e0f,
0x380008f32bcec9ce47a81612e911462742b8c89cc80f3a24d660714c7ab609254d978c8,
0x9dcf166f56781d2c0b020000b097488a313a1589cc874a1a4dee362556c532203b41c526,
0xb5eaf66d050380e0000809ff0383df6fd7f0186438068296c2967b43804c04472518cdc,
0x130112c0c0d3f5ea668f42676e9114618d3404d6c571906a11c93631322ccda59b3a422a,
0xc1b3a49274b86d9f5ba1929ee360080002027fc0e0f7dbf5fc06190e01a0a5b0a59ed0e0,
0xbf5fc06190e01a0a5b0a59ed0e0130100ef302cee12f57488a313a13990e8936c1d9664e,
0x2027fc0e0f7d
]

private def chunks_5 : List Nat := List.flatten [ch_5_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 3 9 511 31 233 71 0xe0000000000003400000000001ff8000000000037f00000000000000000000000000000000022002000000020000000200004000002002000202002022300100189000000000000000000000000000000000000100000000000000010000000000001110001000000049a004404880000000000000000000000000000000000000000000004400000001000000000004000000000000000006c000020431060000000000000000000000000000000000000000000800000000a000000000000000a00200840000800000000008800092c9800000000000288000000000002000000000022002210000000000080008410802080080010100146120000010146028c00000000085454445400800000005dccc4dc04082000000199888089800000000208889989800000000000924924904100922017676cc0000000014400000586000000414400000033b993932133000000000000000400000000010000000000000000000000000000000000000000000000000080000000000082000000000080080010002432c00200422492d90c08419898480888400000400008000000100000000010010000001110080000000000411004040044040044000004004504019000859880410180004100800140001f9f71e4863e1ee8532007
      ((0, Nat.shiftLeft 1 123) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 122 (fun hT_122_0 => (split_var 130 (fun hT_130_0 => (split_var 134 (fun hT_134_0 => checkRef_sound leaf_0_ok a hT_134_0) (fun hF_134_1 => checkRef_sound leaf_1_ok a hF_134_1) hT_130_0)) (fun hF_130_2 => checkRef_sound leaf_2_ok a hF_130_2) hT_122_0)) (fun hF_122_3 => (split_var 123 (fun hT_123_3 => (split_var 128 (fun hT_128_3 => checkRef_sound leaf_3_ok a hT_128_3) (fun hF_128_4 => checkRef_sound leaf_4_ok a hF_128_4) hT_123_3)) (fun hF_123_5 => checkRef_sound leaf_5_ok a hF_123_5) hF_122_3)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
