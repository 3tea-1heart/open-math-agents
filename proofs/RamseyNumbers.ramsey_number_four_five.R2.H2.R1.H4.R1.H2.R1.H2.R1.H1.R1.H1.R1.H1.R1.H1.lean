import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((1714691, 14, 49, 22, 73), [(122, true), (127, true), (126, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x12e0f6644145d9e61eb4c08003fd09431f385a197319d8298f1246caed874391762da1842ab0ff01,
0x941a86ae28a3d222521911b020019e61d8daaa826a04583e1210a50964481063ec0c006760a8ec6c,
0x6a2281ea178604a8218f7a8a14e7040015b5b5f6c05e17c205c091c6630345d996860e8463810848,
0xc240048b04c1841c1c488fa5e7c30800208941e6c1c00815f05ca5f353060004222a055c9f0c1400,
0x46d31c270900102431ea86dedc2800785c98f232c17086af07122387c1727d46e2062b9d9d462501,
0x669cc8ee3cc2d1767987a9eaaaeeba05e2062e7206e0f48475c2c006860e84211c259e61eb2c2c00,
0x1c205207080030a785c97a30b4f518665a183a10845988f30963705511e67b686c1400c1708c1400,
0x65d8da0f09001e1725e88ee646659a411174894065d9e61d8da9eaaa14192d6178c68435c5288d72,
0xc0aeac159d82a0c79b0840b0178dea861726470945d1b68610845e52284181629961d42052d96000,
0x6462385e18124d663eab102598f4d70f0ba8151f4890812e0f7cdcc752a4ae825c0800ba96dc0400,
0x68701c09721af034519135a179600067987ad3030030265d9e61eb41b10c471f081703c08004518b,
0xc200013c539ab050020ca359d66131c0c0062d8587f02002e455d6fb9ae7ba258671a482a0c841e6,
0x88850c340097e5e1070c001575d2e5baae9c2c00c0914439a18418960da446f05c0de28a5cb70aa8,
0x7970e002088319c67517c0d996860e8421178c48409e18e23c7c30c6ad5e732a870a2b7890e4e585,
0xe25096c349e2700ca0f2ac21aa7110012b4cc9c6628cc4000795e04af0f001a1842a8691c246e2b,
0x6663bc4800669ccc39174519c6920a616228ede14090c78dea85a1886dae11f0fb571027e8ca200f,
0xbf40082d7376d6c00154562fd555595b0e539400a328914a2305ed6096050f03baf313001184bd9d,
0x480f1c58004c110458f14c0006098664d30c54005b2fd19e41bf4006399064910c50005b08219e52,
0x9065220b1a003142d8f81ee63c64004c31655158682219e5eec600028c5b91717001302a8f652541,
0x2f0c56eec5d30c5b1ac6e095424574b1a00057a3c79481c782e1a24da09071b0014c5d5d882493,
0xbcb1d002fd6218a44cd95ce9676efd00158c71a06d1a64cb1d002219e5eec7000376f45c6f7be31b,
0x37696c680019c715050a3bb18002059bc3caf03bc6b18c7554572fd19cdd15541bf400c76fdbbb1b,
0x24f1f0018082dd8c78006eceb89e819f9eec7400c69545631c6d1a65e5486e31a00316c617376cf6,
0x1489f87e23b341f06ab9bf44209707c6af0c56eec5d30c5b1dc7b1f7060924e4148c8dbf40094a45,
0x45a8463b170004010ab19bd8503715ae7150031624e41948828148d506137fb1700179825d8c5800,
0xc5c0019f1a9065220a052354184dfec74006218a44d103671a0031764d795d493c57076a2282547a,
0x64f1560179c1ce66000082f1ec59c1760e64ba5071c420ca68bec00beefc394e50031dc5efbbf0e5,
0x7e4f66422c440ee6321f40d852fecd540c660000bed90621106198c87efb0020bc79dbbec00396fb,
0xbf580bbaf0bed585531c6d1a66c94860000375735c4675053e2fefb002f9beb1753180bed735b1db,
0xc3a0e842118ee3c8c9aa6919d46f0c13de5284d4120288ae769c5c26fc2685a194058f60f1304ed6,
0x725e8993126618045d145019c6920a8418587e222a6a90a4ad8665909c3e9da7797c2b60000665a1,
0x6843e45e59692fd0019a6ae0e8eda167117bf00097e5e12e0f10b0c966fb002e7b955bc4509489e1,
0x6b91c431a88a1e1702fc48afb16a22bf60e840486928f45d1b11a166644f63e3c9d0501613960000,
0x84211121a445f0ebf1ab7315ebf00042522785f08171210b076a228a3c9486446bf0006015757b0b,
0x12e05aa5f00a619409f3c4400bf1a10fafd45d146b99d829a46162257a501b04884aa9086fc0020e,
0x425407c2052a442aa6591b315001e14090c78df38646cc404aaa44f27e882a41d422741371300021,
0x965f081442c400057b1566a3b787134090cc1de37ce191b042817100aaa90904f9a4a913508c4000,
0x602fcc41996870e83b11425ab7315e60000785f08e311001174519c6920a6161f88b1183f106b90c,
0x48b024398960f058204832311bef0800117451adc095dbf0005f1aa83a120f84c9425000308c35e6,
0x431e379a0cc0d9cc20007863b8f19c46d31661a88a3088d8c147de3c0e8c2849f50b08001aa6ad5d,
0x4322b6760a7084bc352d6fe7460d0e61622ae01b8a0c73025bc3400284ca8e7070fb0d001aec2102,
0x10e8aa08400d6de9a042c540005c139df130018527e22a3021ab41704e77c4000409e3c0de613de5,
0xa304f794a127e2b439427098314a1f9d01a02e28ae419c5c0005f1388e8c057160000d8881a02e28,
0xab44485dcc0e25f9c428c800006b1d8a2b910c0da0a680d71e0004f1760817400068198a31d00303,
0x4e7118e2fb7098373274c42adc55800004c32a054e5f060de29d22b701c256de8c7a22ae02106628,
0x602fc667085797c6b5aa83a1246f0d785c98ee3c8d99d4c598c5b1778c5dc8208c1de6794a10fa2b,
0xb813978b20001e5286e0c5c00c22059a0430d682c340013208798a1471216a17cc1da184442c2000,
0x63671c8a597d9ed56f2000041a64310da78c8800816689bdf01d44756e990c43686ded0ca59c8400,
0x799bf56e2f7b61b78a86a898d0daa1c8400c360fc80545759e752a78bdf578aa2c842b09442a0833,
0x9c6862be1f6341aa862f0d9e2a8b230000d882226141a02e28a31a778c09409c055dc9c814442df6,
0x7968d78de24091ea89c01422055f0d849c907320c3400511f679a8d78d0247dc055d5b725e87b61b,
0x480f1c9c008163810848c1f26000431128ac9400a368c798524315770324001e578a8dc80008a22f,
0xbc2ee5306fa51c1741c442b2a00314ca15090459ca4001d87450d23480f1ca000561541d87450d23,
0x6c9f98872e001733a149520bfcb400375db3d8f8a6f2c0032a5706f1927b44d1d699af27550cac00,
0x74cc0e8209434a4bfcc4009329871330000821be53cbc003972c5c72dcb400bbaf0bcb1b5632d,
0x31464f2b5d73100081cb72b5d55464ef0bb94c3a15090459cb400c532ebe6facb731542411672d,
0x5cf2fcbc00bc2eecc732ccc74cc08222253949f771203cc400cad75531b420a7eccc005424116732,
0xcb400cad54cd000c6f335cdb27e621ccc00208884190d315f75e6216d333002f9be8e5caf2cc5171,
0xcb4001bc6419513cc400c9f315706f1906544f2700328cb171cc400cb699cc72fbbaf2cd31bccd58,
0x9f9a66d1065e459cd000820381221b9c68663caf4732d9ca77c9ef0bbb29533315d593cc8826d27e,
0xcd61b9c68e062729df27bc2eeca54ccd331c34000e030c1f350014ccd1501648f41a7e6bf3400082,
0x2972478d02785c0305575f1c91499e6860e84211abea78c987c99f0112178655ba28340bf2d7991c,
0x725e5c5ad8ca400a84bdc1e34079e599ad906329001c26fd04c8c00c8f0d06a1f888504792150999,
0xcd8007844d4a32d0013d411ab134565797cc35cc67985c099188aafac0502e82fca4308d1e643144,
0x9dce5cc72f002f0bbb2ac53321d33020a539489871209ca800cd32a53277cc72a0005227d1fa35e3,
0x2bd1ccab2f5532b573319df2a00314cbaf9cbefa5b0e5cbc00bbb2ebca99c6f335632e002f9cbefa,
0x3972ebe6facac00cc5735732ccac00820488e3110f2178655bc328a6442f0b5ab10e28cd61ba3a66,
0x1db3048d20208f14bb2e001a830628cb0000f1f085e19a295b6442f10e2830707cd66606277cad54,
0x4732cc9b070f32b85e191228abc02f0b4438a2eecd61ba3a66062729df2ecd14ccc72a00314cc874,
0x1996ab0d6170287e2257450679a184211abea78c8ba42d28404bd295c055dc9cda8c78d1fca9e6,
0x13db61ccca800ca93d4132985dab1595e5f30d7319e61702abcba102347990c511c979716b6329,
0x63300004acaf070fb2b0030261f0dab056c59287272f001c070d09cb800665a18e15d1122869f2b,
0x533315d593cc88821119948cdc9c005423f23f3200314ca1508fdc123e0bca000abede0ec2e8d272,
0x20b32cd000542eebc1585c4ddccc002208441b320008f260964372800234062cb9ca77c9ef0bbb28,
0x82f385407bce45f71123c9c005b0e5ce400749d394b38002eebc2f257173c6df96ca21cdc00ca333,
0x395dbcc00017dc448f30000d40fb07130388161ba3a667c18f2bd5ba651ccc327cd337be54cbeb14,
0x6487b827340014ccc333cd33a82e9864b30001d3705c742b3a00173394f876e98cd0001ee98cc173,
0x45a476333c0033bccf3a8269564d88334834a6af69b3586e7ea3b14cec0017c8f40d0a4b8f1cec00,
0x2f9beb30cece51933c23f3dcfa9b630c680e0d7df30001db74d71cf80045a526333d00333a55d3,
0x6c9483e000648f8ceda66c5483e000374645c73c6333b699b15233f001108a9e4cf000800047df3b,
0x1d3cf1192809d4293a77b3c0006420d54abc74cf000cfd58550f8cf083abf3586e8ec533b699b1,
0xa28340df27c463856f30bbb37bc0f83df3c74d1648ccd281063dc005c55876f3c0033c5c5583dcf7,
0xaa6acc80f731f368228fa31e678d1c47f2ccae178643764447246992940050b24148c178f2b85e19,
0x1413d732cc3de8d799e5510a5001e3789393dc0069c568a10442d2806a1f88999684a572450c5901,
0x8481ec3400a368c7994427c4f2851e9d1833e000c86b9c8f2dca60e84b2e55f2f2970d57585889a1,
0x132680e839a3a6c0d6280d04a85f240001e082128a04c814439a2820d721002749d40d03a08ae422,
0x60c094e6b9142208880805ea9c9e08798a1510a500321c920f84848c470c70d5756dc97a264c9c00,
0x2236c9e0812311ca5c397e5ec320f12f2b0015756dc97a264ca400798a151327000a53e1e340b0d,
0x1ac31600a7588cc000a9eac6781f8a15d69f2f0015c5506fcb8003e30d78d83025024e6b9aa5e1,
0x275e443604884ee64d48d0400cc1882751dcc0004090c78de6a37400023c8d8a5cfc006659a4f736,
0xc340012a170dc3886e8ec5341001ac3161c80330d06f9be8e516593ae2b96185c8110d521fecc000,
0x97d4337343001755e58d69e28a184a85c38d080062a769c06f643375332b0030dcad8305e204e450,
0xbe6fa39593d0f416422886da77b47d5e6fb61dccaef440014c26342c0987ab2bb03620889cc15186,
0xcdcddbc06f5c53a9c455282239c9486303a83db175a1ad1000caf44bb89d792f0885b26c548cac00,
0xaed88c6a174403863223aadd02f22cd1000d07454418863aa7a083bd18006319285eab0f345002ee,
0x7de216c9b14e948283470015464ef0d0eeed0c00d1346531f72606fcce769c48b209ed96503bedcc,
0xbe6fa39593d211063a82a183b1f6a75e587cac006498685e220f00dabeac6798757748002eecdef0,
0xabeabaf1850a9a1a053c70730cc00044d00639c1a0a1a0eda9a9d7961f430032bd1343d062869f47,
0x5f2bb679875e744a758e6a682cc09087890001c1434c4172b9c8c59429c7889858bea2c83440003c,
0x8a1a724090000e5562facdc824010d27730002f9beafa00193bc348bbb436421b7b544472fb6a1cc,
0xbed8d73175aed87240004367e6bf4300333d088261d0d9faa7ab1a6841a00362268d8645b4200341,
0xa50eb7b51233400bc1c1bba9da51887b6bbbedcc33400cc193bc2ee2414cd0b437069da50cd7b682,
0x73420013952596d0c00142229f226614312e1f4866999bc4a25d83a8b42000cd57082cf1713769d,
0x6229d741db42b4314342712b9aa05c74f3333400cf33e84211aa1a62232307a7b899ed7d1449bf42,
0x2f0bba537060d802096bccd0032b240cdd199062a7024000335004358a276779d94c0ae5f732bb,
0x245948c5d1000c6d6c263338264574b42000cdc6e535b0827c733cf00480dafcac00bbb1bbcb1b,
0xd0aeecdf47bc1f7276216c9b152342002fad10e57060982c98d0800caf42bc2eed11c18260b2632b,
0x9d2810394c003355cd0a53209f1ccf3c012036bccd000dd5c4824010d277420034233730cc000,
0xc5890cc32b33653bc2ee5334426082ccc900015c7dc98ccc82914dd94e0352106cfa116c5d681a53,
0xf8c35e3c34008260bcedaf7de0394c006198c87ccd00208a344878e38c451fc35c055d5b725e8,
0xcac007df1f28a016c9b15271f002fa395c194b1f71311beeb8ae5ab7318507e28aa12169da15f31f,
0x395c1916526b1c481ab8ae5c78818507e28061a799ae02e7089a308002ee28af0561d2819b26c549,
0x6b171819c7881d0c200028a06525b1cc00091652ce2116b1d681b2b001c174b3cc7c00c7f2bbe94c,
0x7f9ee7a61b5ce717ac1888d3a0aa197cf08001b26c549ce000cc2066cb300030876f1fcc24594b2b,
0x91400cce09915d274800cc1b2ce1452833000200c7e06434a0cc000c2253bb8a2bc330ce33b0115c,
0xc983dd6cf1c7880187428191400c233074a458031f43652caf3c7105cae5d2001ac6be528371f,
0x62a21551eb7ba1bcac00402456290aa065206223396fa0589da3245002779d818c2000171c4ae652,
0x619779991e4599e686bc9f8b963a68a08255dc009f9750b61863e7e001f77b94ccc000bb8a0bc103,
0x914006be45caefa5df3c3958a40cc975a0f5dc001719394aac42987325c783e2088b2a7581874185,
0xae18561943cac0028afa3959371dc488929ae5856fc1f8a22f69e520018a73503aedd088d8863110,
0x39554be99086f38c72210622379016a322100177435066b24594903cae21551ee6421b5dc0064dc4,
0x75a1174d06282fa914e564dc78898547921625aa5e577001d0882230373dab1889140042903cae45,
0x31a288bda82eb26407489fa210022088818615869991e485896a9796be818133088400c7d77cce21,
0x869886bea7ccda091400395938840dae6acc8d87ca9aa57579679a1844c96bebcb381899a81cc204,
0x88400282fa8862100106282fa8858a9158c87d8547921625aab355d3199e68610ccebc2f24500116,
0x88d850611e99989cc32f8b188948008850d28afa395934a5bf8c1f7cc14c9981888c160aa17a6192,
0x625aab355d3199e68610ccebc2f22100110869886b2a7ccda09f8009498c4421a6e9bb522520021f,
0x5c4003358c87d8547942485893b9aa5c55d2ed9e686bc2ec00916216290028a529f98c87d8547921,
0x11eb8245531757d21663e5200190d0618a3f356a24500110868eb6e9486bf33682a761f2a5e5aa,
0xca9aa57579684c9312bcb381899a522e9019f99063a16a09f4096058783c94800531757d21663e7e,
0x641928629b00123a6e213ad486be0494a520011e404bacac00c098947aac0032a575aa9f800a9d87,
0x64c9d0012044221621715c400629965d57964a52275e48c09d002fa948e5166520018f64618cbc00,
0x6a299a3c368c0006149f87e8ccbc9d85e180f03f36238c9a99121a80da8f27400275716319255175,
0x85a1bcd6451e84656f112ec005c592948bb885032ec005517564e52002178603c0fc4a63e38c98d4,
0xab32a9f9aa679a184211a9ebcabb23cac9d50a2f8c0bb63d8d86e82cd463c115b240002ed8a94990,
0x56da718d5da9d9e274006719dcdb407863ccfca58c49079b275111c7944fc35c055dc9c59d2c2177,
0x85e18a10498a18f69da857ae718ee556dea47d37149e527ecd2ec000ee0512c3d83ca5000372d628,
0xbb0de2869da85755eb9c63b955b5c49d47de37ab0927400d01e18ed9acdafb692100fa595c400,
0x7aae7a1ee569d5b7ce19124d74899a8ede1c3cbb27c9c3f89d0011ea8acd716220402a030069a4bb,
0x18da0a85276a7678bb8a1a75f1ae6a11c274001243785cbb0018727512471e36ba8cc255e63c36,
0x388654ea210014c572eebc15c001034e8ee74800d011c785a88ed7ccd971691f08165912e0f10977,
0x5180082e4ac7f04001f47ad5c9f80074a307d1eb572450020184da36b19b5423000120749d200071,
0x440d36591d5e4986c80066dd28c1f46c800234dcccc968350dc7d9b0015cc12eebc31c66db16c946,
0xbbaf0bcb1bbd2f65180078df3a26a600192639104598a65979a987d6b31fa0621002216ca526498e,
0x8663b12e0f84a8a11d99668421061014a1f88d40c1e3d6140c0ac8c752a29a676999b257221c1146,
0x429b26b17e5e5dbc10000e435a1621001b46eb336b1af465b200063a0aa64091f785c97c20535e17,
0xc3f3db362f04052059429a5c58880ccfc0027c9c4af3d0022fb81d4c6c0042a0674dacccf0d00207,
0xc6a1d1000751c583c4b88668d08007870f135028bd2d78dc588a8c0192d003294090978d9aa323b,
0x40d0ac35d362b336b0c5a0746001d6743335605c43506317460025f9a22183e12123070f832841a4,
0x15ccde9682d8ed1c0040d0ad1f3368e0662979a059327afa39681001ac31600a058ad1c00c7f46,
0x899e47d28979000a72526298874a9a78e9c0018ea734974a9a78e9c0019034e16d240048d413bb48,
0xd1de466f3ba07488c1b26b1fe5f99b001e4ccc962611d6218e949e40008da074868e9cbb89ebc21c,
0x78a8c14aabadc3f864267f8005e6095f8dd790008834412c250ae0f84a829d84210610c1eb08f746,
0x849fe12e769c25f0a1eaadd37149e2a31fe001b2790966b1a9465b20021212e210865f9e2b07a937,
0x4df490002b88c520aa19a304778aa2d10009de760ae9c00048c1c3e842bc6903f85cb50c2a1a0400,
0xcedb24b400d2b4bd329a44c9e3710ad229a0018aa6e52d30004422a7d34b0018863a52d280078de2,
0x48509489c97a3428bde566dfea065f12e0f1084184307ac23da7344d268c14a2309746a0a89d1e9a,
0x2f5fe0020e849a112c21816b06903f4104d2ea3b8c59a10d22a28526c800cde0b66c004b63b6659a,
0xa323bcf5e12e80014a8c78d027863b6659a503427fa5f12e0f10841ac23d2a4ba410ba00048a0707,
0x2e946449e37ce19a30d74899a8ede1c3f3d8bd42d08ba0015bcfd2d6161f88aaf6c8ba47d2278d9a,
0x78df366a8756d718edea86dae78438c1e5b0ce788843283cd70022869d776b95e5f19ea9d87b9ee5,
0x83db20021b9e0388860fc1c3251800669cc8ede1c3d0278dea86e8ccd452cf6bcb5da14b40047d22,
0x7f9e5b62d72b5fe0020f8484297e810fa10285e569237b601a87cada68000e335c1ebc0fa5f12c42,
0xac0a9a86d87969a001f3409127c20518c4b83e8a1045287eb007e810029a12e5f0fa0e842bca05a4,
0x97f35ae6b069323a85fe79707120cab30d70001f08622cd40083e12751fec1c4897e9c0ac4188027,
0x431e36ba875f1a74080067aa761ee7b94d7a055b5c47a4b5096c9e1727297a2718ec1466540a684b,
0x6b68fa1d040e1e35c5b2a85376fdc560e755c400284ca8ddb20003415a645c400739c58812d00102,
0x2400035d02785c98ed9966940489715757c61dae306a75de312942ca3e8a0e0529c6ba050a5001a7,
0x65d812420a831e6274ba124bb85e19a144729557579aed011c785c06a23ba1d9a4885aae00a02274,
0x725cf88264718507a15b8ddf08144b2e80055d5ec2dc688b021693b294008ee3c673272740096180,
0x815f056de82d2722e8002e9ae6760a579c973e20991c67a15b7c0da814ba0009d6659acd99c828a5,
0x719c088a6c080ba001c973e2088e719c9c6058b4a295b7c0d0814d7000ba70157725cf880508dc4c,
0x11c2756cbaaa5f08162183c412e800579ae27599668a529400a3e870e04a78e8e3fd122e83435d57,
0x35d5b7a0b49c97100112c491578d9714a8c408007c0da814d70011ccd998670a982a8512617864b4,
0x56cb47aa1b9e0380d25b2e800726775c7362e99c82a72126177a03456e377c20512cba0019d82a85,
0x56d987aa1ba1d460e03496d77000a573e2088dc61423c66902660ba414ff6b99d82a8512617865f3,
0x1ae6760a578bb73dc98817171980000ff431e36b99d8295e8ec4985e1973e2088d9a11df371902,
0x66736421ad575a4966a90860fb3842815ef7c17b7a0b49c97b001c67022088a7573d8560ca5478a5,
0x5ed9ccd9448f1e50372aaa5b2106057c15b7a2722d28e0e032a3f076a0ba00211b2da16c8008ee85,
0x7c2051304226b072e8007a2720c4b41fe8e0c83ac1dfe00212b39aa5ec00124bb85e192e84709eac,
0x73dc9882239dcba471026759a8eca500198600ba8299ccd9448f09d7940dc5aaccaaa96c97b7f95b,
0x18c64a525c400c7f0d71dd6cf102001c935d7156cb77a27235c00471026759a8ecba0017729557,
0x9d2a9ad1774099bced796a5ac2591960000ccde46d1790034a5c5104598a65979315ac4767917177,
0x60517bf1a4600007aa16862837ccb49c8338c65a96c2c0b6afaf18106e0f45d11bf2376b5836900e,
0xd1f3b5e5a96b09646502001f336a1981424368009dcab6015b7ccdaa9a198146310e310ec3cabeb4,
0xa0cb49ce782ac338c65a96c2c0b448abebc9718106e0f45d11bf2376b5836900e9d2a9ad17708d02,
0x6922183e590c980001e37aa835dc006760a8ed99668d73fde3a30520593b6170227d803695b7aa18,
0xaa42760000797496d00005a71659ad6015d65800cd9448ee3c275e50540dcaaa96c97b7f9960019c,
0x1e89c996a31b4603368ee3c2740dc4ea9ca9b25edfe600006b59c8295d88580692ce9c4a90aa19,
0x18056df0815966b59c8295d12e0f6904296580003365123b8f09dc45e5c5b2a6ca50c9a0e68596,
0x29628409cf579ae6a11c2940088223719572e9986a102431c99dd80c09894398169d875f2a767902,
0x8dc00c0989ab10e2758dcd99c82a852ede400157579c6702226a2289d585169834d1e31628740800,
0x79237673365123c275e5c580dcaaa96c97b7f95b7c2056589a6580082a3b124bb85d99a15914518d,
0xa097c18d9ea9ca50010c47198409cf7262088e77719968a1a8603026250e6058769ea75f19e60000,
0x601ae6760a57a3b73e2088d99669c62e9988dcd78a0ff78e8c1493b6449fcbe18445ea6058d69d5b,
0xce5b2e8008a0ba605a75f22fd0aac4857b70821ae4ba001148a50e709c56257b0841bae4ba000a5,
0x709c560e74016b8ae42107e12b81aa35c00a333d042772e8492ee178668511df3a1d5b7aa1b51838,
0x85a197a8290a95b368699a515015ccae146b6517bf0a9692a92a40070b0e8ad5d6b546001148a50e,
0x7ce8856c4985dea86c38c1e5b0d2780ca0f8444b0f8da665b28e450294004bd9a73239b645036800,
0xaa0c76857c2a400798a57870f3fd0c78dae6760a579cf88223718ba65d984cc4f35d85c0b3d2a447,
0x60c349d1bf4a1c97c27256cb42a400842a873105725f07f95b2e8007872d3fd059d0af32dcc60d34,
0x73e232a6ac9ddc8725282a4005edb20844c08a05ae41b8a04a85c38a1a662a4ba6855d31daa43a36,
0x35c004491832e126acba0030345d1b4c62b78d98708a9881cf579023fd0532e126aca9001c671557,
0x1aa5f1a167a10aa2b2af01e709879997b0aa171402f8e48c1069923000578ba408ff414cb849ab,
0xa8af36b024d12160c509d23ccb4da002d8b6413054509de8a8f239cb43d9d2a702423ac25d104da,
0x7263c9dc50c5aacca97b080003fd057d9ab7315b7b6866348c3681eae1850822869d7cc6c2000266,
0x42a0634cf16f5485780066f3b5e4962620d4080071dd6cf0da001a96b1af4648c0020f84848081e1,
0x57a3293f2d9b0330d228578000b72b2066ca655ed2b145c652571101bcd34755e00102c7cda40f04,
0x5f048839a15e40057a0e6857c69e280dea131d1e60e74cb4568d95e001aa5f1a167a10af2a70bd87,
0x578003fd28415f632dcc56ded86e869998d0aa178657957a116c9a161d7c69daaad95e0005017a39,
0x61d7ca9d9e08000b6521c0979001c2579e1725f08f277c595b142acaa5e86ca727f83a4490f998af,
0x8a0a9000a965d81a35e335dcf88223718200844c08a05ae55e4f5cc5e45017a3c8e5e1120ffb30cb,
0x5e55d67ab0abf2b8d0402f6170bd910c2a1a19bf2a66c2f40069cc08a1790002207a12578000cc34,
0xae585c095e2f6318d9ab5e57c69e28128c785d910dc38a86866fe6c0b02dabd7c0019ecaeaf5e400,
0x40585c09e0ae23c5780d2f6318d9796a95d2f40045d044f597605e0a363c78de235dcf8805003521,
0x8d84c8144315a820d4339ca6c724ff7d9ed56d96001812f4bd001976613160000785e04a1790011e,
0xaeded99a6c36b4ac51719495c4406f34d1d0b80040b1f3690a819c46f73c4a9a6368006a8c784a28,
0x6860e842118c848cae38ac6bc579c20ee82a96a40b82c9e2727242485cff4168a645f6731ab0555b,
0x8220c6719dcd8205f1798f180a35e3788d773e2088dc61411e40585c08bd46df50b85d658200015d,
0x7850c35c0085b099cc2704e0a34c0063d899ccbd001ad0b91769d9e61eaa29400685aa8382e000a5,
0x20aa14bba88470da1640800cd93d732bb35c15a31e304e77724513fe387d8cc5c8da0020c8ede6,
0x9c875578004851465d8d67987a0aa7aa81b83e121d5d42f5026719d4113d369cc6ac48acb070f8da,
0x6015e46d0e627209de2b725c84a15e0019e61eb2af2aa73118415a8785c9c9a329dc3c85d890b51e,
0x6760a8323b799e13fde35c51e439d465d8d408200018f624bd85a1886e7711c3204288c1c385c400,
0x6961068909785d18cc9000090082e4b99575bee773e2088d8bba301294da665a183a10845a4579ae,
0x1d524340785d18c4da814438a2aa8dd9f67118cd9a28c902000428f6341060a2759ccd8da0019d,
0x18da090283e11085a25799f46115675a52420ca16a9719e60e4d32b5127a95334c00a9eaa06d5e,
0x651710019d6949082a0c841d571a0f799a20855eaa59f0a6194551211c272b5e354e877aa219cd02,
0xbba0b8273b231960015c5baf071eeecee092317c0016e550e05b800c517161984609105e4005b954,
0x5e6455f3196597e5cce35c0f43bcf34757c0017e759585c0e05f800cef4b231bb6e97e5f800bc1c7,
0x7d10066c00bc196bba30951f1658005717ebc196bba4e5f8005cdf938e305c0b93bcf34757e001ea,
0x38e2a561cd3800061984609106580063992459103457e0017e6596e66e301d9585c0e0380007ddf1,
0xc32bb990480a024182178668a3f873099e5286c1af2d00326a9b17c9cce065971639925f9165cdf9,
0x6659acd91c4313b6b59f785d1a9eaa57a0f84a318cd81065a8754da81443692e45696d7c2821ade8,
0x67d5e36800845d5d01e1746325b40041518785d167c9d8215e83c48754da97f113680082a0c35de6,
0x2f616861f31cd1f2d0d0a08bd0004c25e055c9f0380004790e65d8734d023819ccd96d6891836a12,
0x70b059aa08ab42a1320505423a28e0002e454ce0a3cbd5c8913521997849380007c311814d45698f,
0x5c8d25f00035d054619c7259867d3d579a161d1bc822bb6dcb3801bafab9708e000228b3ce017583,
0xb08d26f40083a12688213819d6949082a0c8eea9719e6784510a619c3cff499f36855b7aa6560ec2,
0x6f5d583c216f40035d05671a26016d79000675a582a0c8423baa5e6c3da214429864ff499f368572,
0x78944a35e62f400b09fe7d9f0c454499c48820bdc5ec1068bd00172c304835208511e67f80079090,
0x3800079b05511bd002e46f5e1745c98c63c8ee3254c0d6719d689e8600e04613d83da16a9d52f720,
0x2f5833819d8323b79b05784514acbd000d77919c785d18f232035a23820f755bd8223412042c465f,
0x9dcbd6659a4851465d8734d02cd9054619c829e17459f8cd5ea9e0f10605604248655a348bd0017c,
0x81522116281cc1ab6eaf604e00019acd9056b59c785d157633690da002e4b996ab9cd30018b36989,
0x116440d15a8008228d8d04c815e20f9f0b2f0c75502001e6039449aa74c802a05a17b2e8a75423,
0xbc958bce300009223550bbaf0bc958bcdbd001d29f97c570d142b48344006407984e0168f385417c,
0x9fdbb6dd48380007588d2fd5c38d45520a23ca98914009f9bd571901e630758bf80dbd00150bbaf0,
0x7980e381449a98527f200aa178668ab2c23815d58e04c1162848a8f345bd916303249b17d5c1ed10,
0x6318862910408009de657258f5d1eabaae9b94e08f6b0aa43e06e28057118e25e1268a08ce000102
]

private def ch_0_1 : List Nat := [
0x1b69eb946dc28af2079608479018d04c81585159f0abd5b102177a0309b2450002203a086f400,
0x7ad7c001f0112178655bc307393e500011e404c03000060ce09d02606aaf60546b6ead27c13a324f,
0x942051328f346165f1d278deaa3153148520024f95073861ea344d10015b54c8614863a2a540017c,
0x9d1e360d3996000572458a0c060e741590bc82cb755225f03e14a3493c00c465e97c4b5f0000fa3d,
0xa0400210f18c1505d54937575000c42554548cd59e40021c8448e5c001454750d3ad45001c6700f8,
0x2349b37150514a03440093c52346168658fa04d55d503480951a8ee94a63148009e5755d40042b48,
0x94cc2729de9c9487a5b789452000a0514a2be95075a53a5588395934a5483ad75000a02fd5028000,
0x382741581a42f20b2dd54897ccb03e8f634942057984ca3c523455c5d4c917c80514a2be8e540a4a,
0x785d18cca2000da35de4671e1745808c63c8c80d141a24613d67da1575aa8495e6f6589162830183,
0x68821aa42985e1911c27288ff7cd5b7aa1b9967360c3aa3c1b88435ae5976610e4bd9170a9f14800,
0xb29ad2f40043985c089f88978a21aa178c0968bd0022088cbd34c52675a52420a83210755c683de6,
0xb1021aa6c21acbd0004f2f5ea54dc6889852990e8a58370a74ae4052f400858472f5839958909d78,
0x6e5baa6b00e0270b2ab8cc16042763440065d33c492f79599684bdb915654dea859f35c8d48e4a1,
0x240008a2871261911cd1001152f68c345537184e888bd001ea5de168621b11c73a1e219e2682a421,
0x906719d793362400082a0c7990c3fdae69490841e3755cf83da212cbd6619f346219a02106eb0,
0x10583c18bd0004b81443a08359a02106d5e6f4bd380d3b45875d40060e459a95d624e0002e4960bd,
0x479216857583e12755aa4895dc5d89126170d0bd8881a02c4e3e267aa5fe7c0bd0000d03aa92f66a,
0x2153f554002fdd61d94580d5c7dde4001452e55c23cd5419770019ccd9448f232275e527c1805da2,
0x49c62000fa5456439cfa000e4565697e8e73e97f855953e800224684fd5900155564e45e8e75a489,
0x879cdb1c62554682154d5a4e439d7a188002248541d1a4fcec214005456437c68000fa534e118868,
0x211a35721e81d921a000189455dcb98c15c5b9e465862000f32fd708c2f016c5723096bbaf94f15c,
0x452661263706a1761f019d6691cea7aeee8182bc18a811a2302309381d5c6499687b1c73462001d3,
0x8f25906434d5224004509f4472f568d235a1921400bf18161ea71a000b997234aa37949f14e2f,
0x278008c0895707b1e1164409e515af879cd562c765a7e81e78201c78486218800279eea5ac77349e,
0x7949fa8a354edd51cebcb040c9d26c0e06227884223324653e3ac140015c38d73bc196bba4e82dd6,
0x8d44985dd5c3014188001044b83c41000d21aebb050269d9c954de899df010c60a09083f8db73854,
0x288d76659acd8da6b5a41a2e421587a9c19106057c04356d72a25e83484799060420fe7385427ea2,
0x6a17abc7327800ae31e2f400b904e8884f9604e0030656d813e2db066281ce171109e000d16a0bd,
0xabeb8034e095073861c2a1de863f2237c0002c1a8a2b969d4637c00815f02795b2f5c28ada78a044,
0x60cf89a989576ca6aa125f0d4278df604198a22bb1b3570825ab689098df002a709689098df87e22,
0x385f0c46673501956abec258f1380097972350e1002aaa1c2561e89b6ecf2447385d72218e00004f,
0x8169c09587351c9a0aa6af95a54c1b63de83827847cb437c0075522138df34f066269c725537a0e0,
0xab5c251a99c258f390007c31181425a2682098b4ab6787098f0da9938000b90d3b10e16255e7c311,
0xa2699099c2ab49e001cf54de83825e3904481425a2682098b4ab6787098f0da993800085e190dc26,
0x3809e353119784e0001969e2b70ab9ae00b380008a2aaa1f3506a1f381225f2541cc9e8602563c36,
0xa328d7991c67c628299ccd9448f232275e527c1805da24851e6844e83ede37c4f60cf89a9c06255d,
0x35a1f85c1a1ceab37c0083e3515121422c462e1f1815e99187c76be27800661804719c831e618800,
0x1ccd2acd3708c9fa2814001148bd8712617866a7aa847053250500037e2f0684985ec11ccdf0018b,
0x288d710605799b469199668da7c11c67c68b915b5c9e8279d54894097f2c738df9901462cd685e19,
0x3609e61c23afadca284127e08c18977560fb3ec406cda002b4aa8415d60fc19d5278006b59c82a0c,
0x61edbb703f85e1910447c19d583ec45d6286f68f0e266278007db11510d437c00992671810b4046e,
0x3909e5111b42de661e34aa83e0663899060278003846e2798b36a1fc749e002a7af987390004789e,
0x7d54442de6821ef816341084c83cda002e434d5b151e8279f53dd4442dd583de6821ef8144c27800,
0x274006a88e25e128209d061015d628a3c4986447238005111b42de660634a9c3e61e385748e38400,
0x37c9e368e1352389788e57454c0aac1b91e60e6ac16088d09d83dd510a5f238000897588a289d41a,
0x277087249eb915a5c953cbd8f861f07a2e01ce6706ac13680060f05278008223412042c465f27400,
0x634b4b3e783018f37c00489396272f63e18c21c954de81ce67b071d37c0083e12755aa4893957589,
0x1e4c239c0048103308c200302ab11e278e1002e434ce4569727c20537dd573cd0b1153a081b8a1e8,
0x784c0f840d1328deeb14fa001907ae143e00084e0168cf7001384d9ee2f13e74e038b18e3b000,
0x4418860aa74ec0032545cc2538b18830eaa49c008264774d1a0025c2121748c741d000171af9f107,
0x228a3c3812a174e8007d9ed56cdd002ee156f0bcaf373cdd505494e8f115400a9ec66053f000cd,
0x6ddaf779485340082e09ca1490018746e2b2b1c2ab4ac0003812a170e000814bd2f4000e84c9a141,
0x1a869d315900085e190dc4724699564009d27503955001e81fe725440097b285264c741d381e3f,
0x396f2bcd7f001f3859eabd94c584e25e800c09858895d719a18455775577001ab6f20e685a258969,
0x660000ac189359500118471ab730dd86e717a90f2be23adc2b32208061e693580001504691a002f0,
0x749233133e51653790005420974dd0428f7c7df18ea3e0f99a0018862b1a44d1074968cc1d03ee2e,
0x399fe001064f8eb7e800ce59a255e4740c994e0d66800731a2ad998ce59a255e4740c994e0d7b800,
0x746596698a661d2ad9d07f950be2f75307119e0520900418d969a1a6600032545cc22c7e86753168,
0x7f800665a1539626d9ee0013d45db94f4008258a4098caa910869a066800656769c4dd7ba5e0fa3a,
0x40938aaab622d9f732597f93d68615575566d85e51162b2de58cc0062d8965135854006b59c6914e,
0x8bcc0dc8163a209d141a597b9a67f9178953d6e5cc512b619187a2d8d549854853c3d0f40018a,
0xb7ced7e108580f33cc0059ce82293c58137cbe4a00117411b961d8d511526fe99361f5486cc17a37,
0x8cd1a3d1453ce5e0fa3a745ee9653d7f8f3001cc68ab6be1ee192f7a2e376b59c7f94e9664a6e514,
0xcfa538cc000fa5e731a2ad902790c95148b94f3c668008ea59744f400150669db74d681a91648dd6,
0x26d45936532873c75aacb2de40014c5a0e69280066a3a3d1d17f93d732b68dd02a2de4190c945945,
0x1a99a8ce3a3d1a1745fe7925e7e8c9311d23cc00514d5459fa7e800731696f2b65116f409e5790c9,
0x79000471f652de86019a00118489a88a05a66000c229c934f40020e84998882239dc2a9c4dd3ce4a,
0x67164590005994f7724f002058f84b930004853c450ef4f00062d85645528cc003761b9c5ea2bd1f,
0x486ae3a461a88a28f1121911a7e001184f6730032f7e1e7492630019c65d1794000685696f15d,
0x7019887e6409198002e1786e26c0201486274631139e30511fcdb2c5b51868a89002f061a2271a83,
0x6c02008000bb561584006299061154a98007ce199b84a1628fa90005fef0bc8e5bd1dbbd961a6800,
0xc04001e8af8a26606c0aae6f9001d583e1168905461e8726722d039a3ac60014459cd4b0400b86e2,
0x62d7b001b3756c683e11539ed689ad4311c9cde8725b99c91b3514a1f9f8b2e2b76b030014a580e8,
0xc10007a1c95460f84a72121ab461b96a0b4a3c4685836a39ed0ca596927346cd4529f82e18f5ed0e,
0x58f3c6e253803060019e57987b31527bd81412b069305002059744b974007e18fb318b4399e61d5e,
0xb3152205f5614fe60df2864249df076318a40a7f4415ead9a96815020400ce706be301bdf0700150,
0xbc97f395cf88223bd30353db65397b431053761b6adcc6f20e8483e0870452a5dc1517451a462e3d,
0x75dcf6157b6f1c345181ae41f8a1a753a2f679f8a9eea61ee92040041518701b99d50e60d7b002f0,
0x755a28457b00181ae41f8a1a7595ab6a2124707f7b61b9a1ea0ad0f998a85ec00205c6b922088ae5,
0x2d10e607036a07f8a21207c48ae68f0717b0014f595d583dad0e673b068e7b703001c35ed145a54f,
0x5460f849d512162a3c4685836a39ed0ca5969273b0703001c6b9220889855ed05461e8702759b583,
0xc1c2a091029db0b0018167987636b0c15a417904b65efc14007255154400415187a1c99c8b4c0da8,
0x679a7a9eb061da4b31047bf0d002b6a3c36a3b0b61d8dc1552c14004511762dadb31f54458f7ca19,
0x7b4cb86f0506f0d4530b62d5eb54d37d5854458363df2867070918c9dd8a4827f440c3681509fc00,
0x2e3205675eef0bc97f395cf88223bd3037327f53dd568a11204006ad6983a1268821589514325d,
0x882237195e5fdc99c8b40e57b664d468646955aa6715d46d879fc004f5ad671a4a155d65d8b4517b,
0x5c590649204d8f9224002255093e09224002254c9388022400664d468646955aa6715d42c60b5400,
0x8ead54f57b6b59c6920a576851a04b1819742114151ce35a1786635644d203e9facea77a87322596,
0x73dc99c97b000b40e57ba15974519185c490feab3e4009fdcf5fdc67022299e649d66d2d039a383a,
0x1e52e0e1b127f0024e5fdc67026d9380073dc99ca4e0013d6b59c6920a5746812d5a3e6687197f,
0x8219c5764e2d039a39eda7de5b555a3927f06d5eb3d87224003852d8ad87606a7b540046d446e69f,
0xf6aab3d870f4000f6059f83b0f40053dd583e110f9a2415187a1d167e3d2257b665a191a55121aa,
0x7f83e12754486ae08461a82d228a3c4685a190d84982a8ea2d9c7b4329ce9f665aa796406855d,
0x69d184715d7b4cb86e08685ea796cc43c28732665fdc62a2220a000aaaa7579819a1521158da0a7e,
0xa2b0f000239dd02ce706468642111995cc9c34000a8168668a08e7740b31ce703001e893a4e001a8,
0x70ef05fce573dcc88223adb039980a03a3cc370f9dd02ce7064688495cc94188223e3ac480009010,
0xb302106e66ae6b00380a6923c42de00a00071a2088a682a02b99b1300228a3f350da8e63552606b9,
0x9fa729f80010c3b8eb120002c0ce3a9f800c49a869c2843d5d6859e9fb13bc17f395cf7322088f03,
0xcd436ae68e6058d568667bed30a00088223718215797f732b66a01b43eb92be660380a8f312a0b0f,
0x26c9595d20354843120d58ddfc640065c2861e7e73d7f719c3c4e6843c4b829a86e6286728fad928,
0x63ec49dab6ab50e05c13646178f28c01675c659639588c6994531685c1327e5a62fe26c640046a4a,
0x8eb1e001cf5fdc670e229a2b912c2b82a666700c45d1b665bc685e513cd44a176b0a2b569ce721cb,
0x11e0aae59c9411b6f1e514cd45c946c78008f30dc79029dc0fc3f0d0011ace70621257325062088f,
0x6f31e00228a3f35c662088dc6bc17f395ccadb1ec35ee45d9c8284911e19c640003a660ab0386407,
0x1e84709e7704288c7d17451ad6918b57428001bc6856f4c44f709ad4455d7898b8a71f0019c94131,
0x974cb82028c65a843f13bc17f395cf7322088c2106cafae6660380ac363caee7ec7a0a9082985e19,
0xc28fc483d0014f909806ada46a15db7d89795110f400204890f64e431057b61b6ae0e849ea0f9a2,
0x6720a830f40f5a283a10121a410605bf15d9348562d8988ebaad511060110fe17865e59c68a11eda,
0x6162217b0d0004909e199f8006b59c830f42155d685a4840890018943911c08d45c88500117451ad,
0x5085e286228f0060168cc4800cb07a85e18129eaa3cf30d8f30009f61622a30070163cc480043901,
0x689a153e43575a88a0c7328c850b19001e5c3946576a86aa126894f6a228cd6b9ab67e82813c48f3,
0x4c51b35172c48853d270821ea1220e47c3e6894f90da8322280f400c64f4c4b12002081220e8483e,
0x61d81576b970a996447e50889002081220e0f9a253e43601a88a1ed86cc87a91f214000f5996f089,
0x90ee359ee67d5bfb62cc04c91a45911f9212240079650b6013a309f056d790c005a5bc684d40f56f,
0x6a228adb352247a85c49828f32240047dea85a1886e780dded4ea5911e0a7fa9f22517411b961ee7,
0x8264fb5c000db226358fa2d39094b89ca9100117411b961ee790ee3596e6158f30020e8483e6894f,
0xce6d71a88c24f3b48e4175a910004406a0587d020ab399c46aa468fb5c8c24f3b48e4175a9100150,
0x1ad6914e5743d61f19001ed792239c595c48003cdbc351aa5c967c8c3d79599a46288bd8587d02,
0xc7e0a90cd45cb236162f06a3a1003085f22000410fe0585e19934730c0462863aa3d4210c9fa2b1f,
0x35172c8c7585e18101ea8ea911d4001cc2f47e997a9919e1421d475000400c2170c00087e2365671,
0x15ac88e88a1d40065de51d5a76aa28b624382a7e1d400577221d441c7e0593671c0c181d40082a43,
0x224486ad4f745a267e10846a8af2b2c669f1d43d45dbcb043d001b961ee71d6e3b0567596e6411f5,
0x1cca885e1f09085002e3596e46a91769d818a2b9ae01f1d400bc2f25fce5bd1cc72664214f4c491c,
0xc5e910008985c7347dea86e780c23a10f25a089f0d542920a19f800100448e889001ed86e6c7a91f,
0xa44005e187aaa7ea44408e843a098d56860351049f80085c7347dea86e780c23a10e82a283527e48,
0x83aa8121ab820752151c5119f796aea471965d8169e7e9f80045e2b6a9cb5e31900228a3c8986446,
0x1621b4e8580005a1ea1f85c24c88007a8589ac58001a8471ed86e6c7a91f2a222ae01bc7c00745a2,
0xaf03f829fe9f9bc6e517c9400a468faf2b111a1667dea4711f7b4a89b31f001ab84b1f8a32247dea,
0xc966c7b51c67ebc1ce170fe0a7fa7e6f1b945f250032585c73af2b167ca8473250002487ca84719f,
0x88c07c3f26001141a2da645e55691134ada001bc6e514b698b88dfd151087f4009f9bc6e5179f800,
0x8294e57441935fd19868b6997a098d56860349083f8a10f400199998cb2615142c09915686600220,
0x991c91614f745a283a10846a812208c7f2547dea85a1886e787b4324723a67c43ababc9f9ad7f9a4,
0x63d98001655e1e5666d58ca56568511518f4067e0021786446a3da853d9f1cebc198000f5c370267,
0x199980922353dd167ebc216911cc3f1021882a3a7f843a7e73351aa9f9b96cea5575dd75dce56901,
0x2850163f2f862db1cea50014a56999c0a4643848821892789e001ad7f94e955999f80083a1012208,
0xa7c43796db65d8da0b22003226a228c7c0053dd18f67e46cd4279f88addd75ee4b8d9995a4612208,
0x122088eb22c96a546d0e28591861397ab220019761d8daaa8210f250018fcbe168621b118737b68f,
0x5572656b0260d1e15050882a5000603510bc980053aa569d87aaaa5002a546d67352a50019995a46,
0x1b961d4057a20152a5001a1bb27ea955d559aa91999b8ee5ba6eabae7e002a56672295a4612208,
0x1a0419372656860420a1152233f824864d266000c8914c96a584a3a123260018b646170fc49aaf22,
0x3b6a500187a9612aaaa7120198ea7e001c95fdc06603ec7d4f7459f8f67e4f5ad7f9a482a0c5395d,
0x1a03e83a10af0480fc661a0001a2428f5d11a000690411a24da95b99f96f7446800114444a150108,
0x589b6908008403e8f5d153e596a22832312820c80019c82a0c3d1891a19f53da88a07a126171a000,
0x46cd43294a1f1f886e2b63ddd4047c00167b04977921f88d1b42c0669e28332aa12a8a0467e0014f,
0x1ea179f8008220c1220e849fe0f84c9ce4d6847c666466a2281287a85c7c0014e909d167e349f9b9,
0x1716ab6d6a9502ce51a19c6a7ea813243c0021fb2585a94006e5b68b55d769b600048919a88a04a,
0x85e18125ea0d83c8e8890fabc9019f0f0007443c901a16d96f4e4e163d5da65aa84b238db35ae581,
0xfa3a06819abe91000442263aaf03e7e8008a28f0f14f919d167c46a4619af0440fa3a0f000cb07a,
0x45a613d83c0015d392d5c9800aaebc6855db418bc7c0085c661cda1aaed05758bb24007ea1719873,
0x351e52867e0f1a853e467459f6aa91b271f1023a066a7c99a16ceae5c9c28bd8587d02ce6d71a893,
0xb05aa848d46e54a7e22b769dd55b0d63f2f862db1cc680003c4f4686b5a45743c00199956567fa9f,
0xc483c1a1a49ce9fb05a1844d46e5b35294f7e1a88a22b1ea18775d463d010f000539ad90a73a7d9f,
0x19d16984f666000b054a6e5b37e14f8ada88a1dd7507a8610163c7c00198991c0bc17f394c81f0f4,
0x63d9887c1a616cd1f000661c28ae9960431a9e7240b39b5c6a1c49348d98002a8ab819aa902ce46a,
0x660006842e83a111220810866c4a9f3507c665e595a40285d167db38ea32af172cb073860e113501,
0xce7061c65c9080040b394686a19c9b48dda000486aa085395dc49996269f958d4286ac4051e5c8ed,
0x1eb3585e180d972745ea3853963e99c8eb960405c5ad6ab5da88ea50964262988c69d2a59d00a000,
0x5fce5724c8a7041829fe9cc7c6620e8483e13208c4a9f1a0d4665e595a46285a8cb228a3db68ea36,
0x29c9ddcf97cf4821a212a2853da80f4007242488f0a73c3c00028c29e80f5184883c81667702f0,
0x515f7b48c36a601320001044b83e3d1087c002059320f104428f468001c90f10597612689ab53c3c,
0x979a88a0496600053da241518979d10f59f126281f25f73ec67562088e0f7b4215790206f39b5c96,
0x6c0eae639029da0004912e28adda80a829471ed9c6667a30a73ccb882080840eab639029b600118,
0x61d8d54a5d0030a66a5c0022088c1b0aab99980a03a39908008a2b70aa71999e8c29cf32e2082021,
0xaa8fada660d90203a8ece7068e6f87b80abdeb9ab4130568c9425d45d146b6df53a63c05da00181,
0x3af88e6f77b917451ad672df53a63c06420011c7b61b7a9dacd44a8225c73c7f882235467790a72,
0x8dd0461db9a2e4359ccc9700073d51544004330a7b61b73c7f882237a8369c82a40a8e99b39c1a5d,
0x51a420018161d52af5eca44008827201c39c5aa9ab5fea7e5c685bc5a56f794503858151a7e00117,
0x685bc5a56f795c28ae7e002427a3295464dc4a7e654179c6a9ab5fea7e9145da16f1695bde5284e1,
0xac1047fa7e0027e6b59c5a54e452df7e1f5445897cb2f85952c2e1f615f200167529f87e00045d1b,
0x7a00ac2a3973e2003ac90027e7959c5110b7b5e099a3602ac10002a88dcf656bd0016958967679ef,
0x5e209ca5c0e43d0009532523cac005150622c828eb0100150c1a4ac6adf001a374f3bb58009c666,
0x128448228f90ab97c9876e6bdb06c97b50c7a3295464db7ef8bdd4cc6ad6c072b469eeb31ada7f2a,
0x86e71999ea02ab9ab41b04c15a3e8c0da50a2ee3976e645efc6b707b3263768007683d6a228adb35,
0x88c6a459234f06462ee7769e8ca5519c99ac4839a2e376b59c576ccc1df8635918630b76800431ed,
0x57ae37c5a0b9a25615640011a7ba371c620085daad9a806d1cae5ed02a667680042a137c63700220,
0x58f3c1a9b886964002377689b7680062b1aaeebaad8130546aa321545923b9d641c4dc8813c94100,
0x5914c92af7542f80f0005933e76b06b59640018ac6aba1a9208689b68d50768007698ac6964ae950,
0x5a339bddf976d928122a6ed186894fbe24a5403d0003c32198689cc6ae12931b68283da704c822bd,
0x821a88a06fa50385900086a1c63223261f7821cfc29e872712602fb6a228730c6aea2c621640014c,
0x41518979a88a0bb11d3a1ea8e488b49398000163cf0e66e164629f48118c88dcfc29e8725809d8f4,
0x6e69190f2a9f9bb0018840a1f88d1044c1a6d9508b88bcf9d08e90a209b60016431b018b33e6d800,
0x6ec64a2dda7faa9964ae22d456ec0045e9f61db96364358b077680044d1922cae966ad7f9f2a7d87,
0x19447829b6c18f7b59bb327014188f544008251a742237b9bb4413c19191a2dda6b59c53b076ec00,
0x411876e65d520efb667e781bb001ad6714ec1f05c11676d8007a1c9ca55147dea86e707b4384ea08,
0x94162c1d2a000c93f09b4a91980c8223dd68c5bb685bc5a5ee5bd9c8e528141e0ab2cb4a8006d917,
0x430cb8212a9dc23185063260976e60c3c0f4a80040b063ded64a91a7b9b645db99758dae40a99b03,
0x431ed86dea4a92a0019885e19601620020e84ab60f2d685e19cd6376007a0dd9b47e8e545cf88223,
0x8200ebe6394689b2e8008a2b6cd47a0dd0f5452a8290cc284732e8f4a8004710f7b61b7a90f00151,
0x65d2a00306b5a134a9a84710f7b61b1e9eaadcaf9996f73cba880212e800c299a7256f001cf2ea20,
0x15059164002f8bdd2a48e2468d2a000dc4ab3e68e1d4a80045988aeea7055a0a2a258cd3c5a71e,
0x73e236322a45b3e0f0004710f5bded1ea2873ccb882238202106caf632f99980e8e44b1160a4a8af,
0x73dc6880af001e8725c09903d002f0bc8e5bd03c85e190f59b2e9642bda88a2b6cd47a0dd885470a,
0x22145220002bc3cb86e26c0201489073e890f000bb6fabbc28589cc6ae0e849a29303c0f0000f70a,
0x9a28e32c2299a6c062342215cc50ba8c07b399365ccf817c88000e35cef0ceaee82cba003288c08b,
0x2e92a17d58155d049d36000c29e4928652a0015c39ce617d732e8008e25e662178644712cbb4ea8f,
0x220004f951bbaf05516b38d5c002fa468e564e525f4e354400408554693e0012a324fc4f8fc00230,
0x35c17aa48e5c8880fa3479818c9db4a7c4fb56665753a6a8c060d8f5566a06a1f88936570ba3f084,
0x2e1b89b018852241e878689746317560f8444e8d47f689e39e118051a867f2c8a273cdaaacd5a1,
0xa66a1362178657966cf73f0006258fa7299180ba001e8702641624e1fc5800157222edbeaef5fc88,
0x66cf73380005ea9ab5fe4a0fc45d8d6055ab4def3f000685695d85472cba479853f18d79e2b3f000,
0xb4d0e6859185d762545148d20a72d6a98ce00183615814393600152568701829c6251e33a1786579,
0xb4da15d851a718904d34ab5cb8ad8d56aa1360cca28fc002759b4fc8f136b92e367128339e06358f,
0x45ed3635ef5695700185605143f0003381a8d805a30fc61581451696704d4a0ce002e4b8d9c4a1e0,
0x24a398ce58cce001bc6e4fc45ee4672e33f00055cce7b8ce000de399b89f0e6000fcb92e367128,
0x338e69289b338005411a235d653168639f98b8e6000ce5411a65aa639503621944c9a69f2267a4ce,
0x9758d65eb6569cb330baa868a4d0d82e80046de58aec2739cb722c4ab6b6a727105c138f28c01675,
0x889ea9a31312c2b8290f999a88a00ca3f350dab9a38fc55da15a5ee5d99c4a0ba6044f46c58000ce,
0x242897560f7a1c07187f9b43c002edbeaef0a1626adc383a1268a4c1610cc29ed32e1b821c61fe20,
0x26a4e83cb475442964410c68b0f0002507a85c7a00020a25d583c9a160000f088162e1b89b008052,
0x396f4bd961530e21e8000f1f64311c7a1f0815a88a26770058bb6fabbd7fbc2f2396f45e87a47cd0,
0xcd0ce0015058cde32c005854c388ba0020f84842964418f84811a8f2200073dc68807f00153bc2f2,
0x4689b39800530723390a418c96991a9f58264916388005416332db83ecea3961e76cde001a374e1e,
0x83ab60f8639663aa2dfe0b42cabe5d45dee378e2210e6584ba3a9fc3951a765828b8ba000725f90a,
0x47c943045a85e190dcba7447c8f8dea3e3a11a0e0f8ba0004c12212378002224c12c4c82826a3c46,
0x584ea7f1d991e2e60aaf0b083a2cfc0013d45dc3ae581b92d3b8de539800396f5bc4e2001c9a707f,
0x1c8e241af369af19f4ce000843f0e54a11a26c92748fc0018c5a988aa82c20e8b4a000bc6f3bd6f6,
0x250c116a178661f8e8377442d965fea7ce67b8ce5416332cea6e0fb5327d895e90b4003f14c33af6,
0x665a3900c10015058ccb3a9b85327d7a5de3ae048b0c61680083a1226a4c12c4ccd60a8211f0fa8f,
0x4912e19220880020a8f8dea3c468666e2501d0711fae49a71a0f888424da59b91fe69ae39cd06,
0x8666e0d8940741c47eb93409a71a0f88a8b109360b259b92aa7fae39769f9cde5665aa902cfbf488,
0x532f638af3bc4c17a4bf89ad468cc1001d62fcaa8b0bf000c19f4c1001d12220a8f8de8228f11a16,
0x9cde5664d46aa40569a16358f55a2d439cb7398bab501ae8177229c304842352395e83c68e50b400,
0x1f20a8f8de8228f11a168666e0d8940741c47eb93409a71a0f88222a2dd51093616a59b91feb8e9f,
0x71a22615a213a75461e360f2c4d02d001f64311c7c2056a228162edbeaef1e9c0a92672e82d6ac88,
0x889850f0000040200dff80afebff006b83c0b54b56ee1b89b0080621489078689702e4745d584631,
0xcd96d35e3c6883c822340fa5e1f25f719d588a0f9d7244d809c86b91600079b275554460c4f47a58,
0x241e1b91d170231168621385878df0814141f3368fa3c37a080f03c0019d694a2168001884e78c14,
0x5d05828488889854d90ea9d8d65c25a088d001c617a4822000479396162271858002e1b89b008052,
0x2362088dc67148847e488ad7857997724631a669a2816058000ac8d9a5c9234006e5d78ac9400178,
0x20e919a21a4009202139999959c368a11ae6bc1081b8a08685e3a0d0580004fb567460c94160a1,
0x5698fcbe168621b1a5aa1193a22210846bc1082f8e8342a717a2c45160000f9a18eb260d01bc5c88,
0x2a6280be8b11425aec26a71c9c659769ee027d91a315a024d439888001c647c582840d4e4e6664d4,
0x6846956ac46a9d54e58fcbe180d0a98a31fb802f1168b2200083a10846bc7544247e3a21a1786434,
0xa2c451600068a73664d46865656956754d0b11ce8ad97636822340028417221a20fa738f63a664d4,
0x8e88685ca10cc340bd91b828b1148800058882752208d84211af1d51091f9223a21a170d0a90be28,
0x6aacf2203e8e833268a173a20959c6058004058fcbe18b6c340bee0a2c4526800846bc7544247e56,
0x94595a71dd178adaa849c5c367560c580019ca7de5058586e5b345e2b55adc664d46f1dd27869,
0x8adcbae8119588d7188d002e35294eb905869c776aa124044563f2f8628bb6c2f160008423d0f888,
0x57587234000cc58059997ce161a5aa576d55698f2351e438a165e56a08d01600027d9162e23a1197,
0xfa738e8d4684588a2aaa3c3486036235aa84869666e352ae463c77c34c06345e8828b09458002cf,
0x70ca1ab9426049f3615aa1191118008a2aaa3c3485d87118869b9220741c39aa86a9cc5e046001a2,
0x2352221a197cc16539656cc16001c36f2a8c65cc234006e4460cda75941665df3866822184548a48,
0xb91e77b21b4118f119aa84b0d635a7a3a8f0d8160014e595b3118001620e846bc754428e84645daa,
0x1f0bb1261997c479393a2d28e160007d9f08151c99c7c8299f7a23e37a08221fea7c16795f5b8d4a,
0x1a78a05870da283a11754754710f7b4859b2b12a0580019f6e6aaab87508e5d65e821d4004625e,
0x2e80015101c818f01d5a9d536268006b45845daa838696899997ae31f2e497dc688a756158343858,
0x4c5d57819fab8ba3072001e222688d001014385488d8b304008827526a1b4d9ec5689a0024d9204c,
0xfc49aacc60032263e1886d427b473472bc67c9a0011746d9992c6970da2235bc84632795f582178,
0x9b11470da27b599aa232471cb0419f8a6ae78807a300e001086664b689bc842117549a568d286424,
0x830ce0025e97c7c32c004710f7b4859b2b12a0c60015d5e1b3040003058331854882237180e62e5f
]

private def ch_0_2 : List Nat := [
0xce6e597340e6670d2a155a634ce00104a7c602855a268e60020c8d19c14504340002359c692da,
0x5a0e67e4ea77dd9b00fb0020ba61923a8005316838ce6000982594534000670d20395a65d8da140e,
0xb5d50599965c4e3268000388da7d97285422698b27e1fa28438e8fb342d7541666597138c0e0014c,
0x1440e8220c0e19c2369f65f208bf2f62e1f2688c3414c5a0e67e4fb77dd9b000e0020b879923ec00,
0x4a570224c9c6cfb001df766c0338001f03f85e19934730bc4747dea86e6b0c13a60cce665bc72e32,
0x870d9010005a0e67e550230ce82e0464a9b85e188702487dea63d8647dd2568e5b00ee180d8650c5,
0x396c715cb90019289080920ce62d4251c548819471ce53f00088e27740ce001f93380481192a6e17,
0x2178618f568603610472e2f2244a420001cd1f7aa1686e7866cfc804b920262920a15098b88dd0,
0x2e4fc1da011d800531317656615d2875a016111340c9823e3a15c003967a18531002f115ef3b1d28,
0x8c541666d48c0007623150598e31d8000133b811921d800530fb15c0015cfb1d8e30100400166,
0x6708da7db965d871d581c81081cd1f7aa1686e789ac3015d9b1d88c01131cee04608cdb1e2c2f004,
0x60d1892e5e2d1994f59ca15974532f568d235a190100032dc368a0e84211aa0c667eaeaf08503a0a,
0x15c0015d96396267352715c00cee01b59d030ec715c0003c118d40e00004719d593a0f846750e5a2,
0xae8308f63a5ecf96903f85e192685753168398803a9f9766c50380023d9b25945418fd15da34a170,
0x7564e8822283e119d4396891892e5e67cb46668e4f5ed506086728565d144458562c9f03aaaacea7,
0x6455a1d40082a0c1f03f85e4d0bc5765d81a158d568603f901284570010e30702c886056857001c6,
0x86d1f7a804003256347685c730bd1fa39ea2e2780bc000904088e3a150ba1d80040539478607aa18,
0x842a83199fababc214576708da7db9604750bd5a180db7d504935cb150a188e0862c2485e2f1cc38,
0x24903038000110c415f668a1152dd5c2804001c07441652c287a0af99e641604604004038cb70da2,
0x594c5a2b62007b7e681891ac038005424fa54e620c2f0000e531683a88076681395cd0580026c8f,
0x3940484ed038001522088c50578216f42485e195699faa66c634157b682448438a1eaa3e780bc0e,
0x858fae54a06d81a3d1b246197d440b780e000991794a9b47e058006659c4125045c51181878c635,
0xc25127a857002e3b92e505ae9baaebbb1b3685400bc0003ae311ae46b4a5c0816479839d2759ac0a,
0x606b9ac00a67a749b0080c28c05623a941778235038006368208eaa67d9e55981ae40a9d26c021ed,
0x7c23e1a00e0014b92e5f0f5e81f04282a0f99e6413208038106b42f665049411769e28cd6a915d52,
0x741f0240ba200900228a3f35ae6b00719f1a65a02834862667a9ed4482f00109489c07463d2200e,
0x42cd40740045d1b685e5b08570025065da146ec27943d0019f0b115a2cb52de187a8ff7b71307400,
0x42c5800045076b04dae4b8d9c0f6820d43396e447b713999150328c04e9c15da76e58d0415a14526,
0xb92e36703d15c5841060782c267aaa0965da081d0024492434861f67a8ff18000665a18f2c2795e0,
0x742f182d945c0729f50668c75002b018060000450ce820cc00a3eaa0d8259768b18000076280bd36,
0x6703d15c338a060a3d9e558750f400b5d5059a4f3a5b5531901ca1a9f5861d800532f639ce2326f3,
0x532f63883d615834d90eae4758a28f1803d001a70cc4665c7500079070e71a5d00229718000b92e3,
0x7ce161d83d26c60586f638af3bc47240d0a3e084074001c9e9b1472000e97f2c5852833d52018000,
0x85df121e26aadb52556618000b5a370f400816679304b0ac4c82a08221d1026a905c1d52df63fe5b,
0x9ee8e2a0b44547200060b159b7c61640deb180000f46074da38999b7de16871901800048d0a6498c,
0x3fc7200150b159b7ddf18590d6be7c9e8391c9fc52de87a8ff7b67ba38a82d1151d800585e84b1ed,
0x6d48b5996123daf7a25a4748c68188aa83d0010a74da389a7c9e99b7de160e472874e952de87a9ed,
0x68daf465a0621a9aa861002263dda36d5666bd19681886a6aa18000180760f4727c482186268f664,
0x1134196c60001665a1f67c0ff7ce16865eb40de99926d7283982c6187330a38358a044d065b1c800,
0xd065b1d80052d687e472000601c9b5770e382d4b7d9f03fdf385a197ad03871e9cc26d0e68e0d628,
0xa0d200f4003943d53060b14727d9f03fdf385a197ad2040de9991ca0920b1db45aae3d1002400044,
0x7c5f78190d6bc83000721e6167c5eb40c79000f7850820007266c79001f67c0ff7cdea8586000184,
0x1da280f510868c3541666d4720018cd16ab8f4400f400092f1bcef50f6d720883532f61c86009000,
0x325ebb5d5059a4f610e96d54b9ea1d7a9e87b4ff1c800530727d9f0180ffbd9f385a19389eb7420b,
0x504b196e2c0d0f0aad151cc71001ed8768e2ccb4999152a085002644c484000727c59b7de1643500,
0x2109585de80d0ff96dea86c3a210005416693db58118639471632680e4847a0853fca47aa1886ea9,
0x61110338c38a335ae6b07119f449ea8621b8cd3a4f01c1a599b8ee460d934d484002048b18630e28,
0x1d039683659847651033ab9ac1250aa177102c23e332225a4f24b6a9991188700084740e5a0d96,
0x11ae46a9854f085000e5b0c6118400211ed86e8e7a8352d228457352a2669b1e821e042158639484,
0xa493a0201c1a42c001ed2a28e9b02c7a08892c081665a2a44485c2c0001c166872159994059002e3,
0x6dd8560d351840067199412504f28c27059002938b00930e281868365984ae6b067d150b1127aa1b,
0x67d0623c612148792c691201ca3c1c0000866459828d165d2f45dbe21c009123174485002e311ae4,
0x326c3a0d84440c38a04a1125b0700052c713249b9a0392102c740e5a0d966111030e28cd6b9ac1c4,
0x85ce50f735aa4b1b0c2c52ce638c955983d001f67c0760b0005301c7d9f0180ff584a47ce193a550,
0x7c02c864ff7cc2c0014b184c92026d9a24e0ac9b39ac3659840bd1030c2f00150598e31840061992,
0x242f070007d9f0180ffbd8a47ce1638aa9642f3740b14421abc4c3b0d666d47100335d06080bdf6,
0x6f83d0001767235b4d047802f00080bda681809b5a02c0001c0f42c8a07152c612026812c4c82a08,
0x745e09126023c2f000c30d51d465d3710d5b76b992d9f4dae4b8d990f597886820bc3b0ec004bd17,
0x164000220aa158d569521ad87412aa7bd9eb082f0019c4102f7111941a6123c0821459020000bed3,
0x711191640092c69984930bc00166e4b8c0882849864474ea8e2d03d0bd970200061536ae5c44653c,
0x7e28454c367d19b75d302000aa43b8a00816c08002e311ae4615834d90e479a78a07ecd560ae4ef,
0x9a14b0e4357b68e024009d41d09072072d732603740e5389d90b14c5849b182680e42f16599020a6,
0xa0ce63c34b0700030c808b11d531f707400705d943506599687ddd330edd0700029009828ff12df6,
0x69daa45c2f00069adc120b000615915c55209000070c929d5059a4f398f0d2c1c0001c076d754166,
0x7aa168631d996a7070e5740aa0b0c90741c002d71858a40a90a48240b02f1181065d894382c001ad,
0x165888365318400259af532261e45b0022c47730164007d9f33fc3b0004b1168b0740052ded3fe5b,
0x16c003942c1c45b1c91d4673074edd0b0006a58889a0720c720015093c710006116ed70b1880b000,
0x1c683399b58119b070001705b6a47223ca3532241e45b0010d81b30a0e241c8001651d4673074edd,
0x7c54cbd8791801d000390d68e5041d8166f0ed4b071ed3fe5b7aa18c7443996a7a2c2c16ed754166,
0xb02c001a765c461d8006b5a76dd321c8009419916c004510e6658fb8c465295fb91ad251fb0b000,
0x78ac41e4007d8ff96deac76a70b1a761c100b0000b19c45d1b685e513ebe0b000b8c46b902f61469,
0x210006711746da1796dc2000069db91d84604282a3187636b4a9c13065819d885568511c126491a1,
0x200466b51746da1b71f57b14a21c0086e660b14b7a879202e311ae46b58545d1b439a163edc529f5,
0x2981f8a11567c090726812c2b1304582a0802c8421da71d8790428c61eb404e6a9942c7a94b02400,
0x69c1f042681329c82051161040b0008a2aa9768ea10370b0000e435a381f0014196df67b54b07000,
0x301ac747552e8aae6712180aaae5162c51b410b7940c002b06071db9085b8c050199ca30130702c,
0xb08530002b1326696ca81e4009a3131325b1440069c7607c4604268c4d9c0ac4c1160844a6696dea,
0x7d8a852e66ba8536b5aa41084b8d4ab92e56fee9a846e14c007804db0884000460419c14d0b7804d,
0x14c4a122198e43b52eea1b99c664844100c002e31194ab92e56b5aa25d85ba6a14852d1b8008225b,
0x60d899a836002059a0430d68214c004110b161c2795858bc510021b0322806885968510e68e63479,
0x14c4b0ac75116820d58d9e036b095a1c1ef4864962c3b866ab2180a00185c8d218bc70796990daa3,
0x499be03000134cc5680c000170b19f67915031410720806b1d8a2b969c7611810670512125102999,
0x9681c0ec47a394ba3d8dba86e0280065e85886286341a126192165a0ec4701a8fa284892d9903104,
0xb91ad6151746d0e6aa5ac76b9c8e297d54a7b18f86c0c0000a8284b816680e40c119a78a01a12619,
0x12e6807e7f4cdf67b54b0b00046c2cb0857821ec1301f9a02c00185c8d0e8a58f86dec0b000b8c46,
0x15e086644c122390b00012c498a26807c360001ac7628ac2b967c3d685991a5aa0402c671be82a0c,
0x46d996a8101624b8e43b86417828360d8003509e160000b25a0721b63d0e6159185c368281767117,
0x9999c15c4f46c1f0026807e2806a5a0d9ad6720a0406b126195683b11d85a3d141219992c1f00117,
0xe435145be2c06b5684d3852b7d9ed52c0400057a83231440005d9c210510d80007c4b0ac4c82a08,
0x7562088a0f021c0026a90280c0b01f5041c8201ac7628ac2b967c3d685991a6510bc100da0a12e68,
0xbbd4f5fda273d09959c9c200800001008037fe02bfaffc002d0f2edbeaef53c04696106880e7187f,
0x726554243b2b5d583e4b4544867e8fac01b02000b89b00805202400022e26c020241e102000bb6fa,
0x30002b86d4416c53190028004510e685995763b62408882239dc2986447026edbeaef53c695fda2,
0x4243b1359f7560f9124957ab006e28a3d3a86c229980c0291dcb86fd056c028003d9885cd669808f,
0x744881f06897df00300088223026edbe98b0a619bbd4f5755211c275fef0689b368677724e54992f,
0x25a524062745e18c44e051e303800842a90200a032e26c020240a202800bb6fabbd4f5fda273d09,
0x67eac43911acabc62e1f794300fe173931d8e8106218a09113440b605000b5f3934010002e26c020,
0x7d9d556f0a05000745f07255b0a1e8052239dd8b6250e0500073ccbc4995934f4689cc4727115189,
0x881a20860f755097447c2220597df007000690418155d03aedbeaef53d7fbc1a5394144150c68a11,
0x3c08215910d00a9b008002e26c0200240e2889003800052100281cb89b008009288900280053c0c,
0x8822368aa9415090a6178646c2b5d583c4709d1512e059dd9f57ab006e28a3d3a2ec2299a8ec0e5d,
0xb1a4e83d3a88414002117570cc49cc472b267c0a0000869505431a2845f67555bc2808002100700c,
0x815f056de8990148401c03223aa6770a61909c08001a4694145742865d87029a23221997c47755cf,
0x1504e8c038000700c88ea99dc2986427030006b59c82a0c03aedbeaef53d7fbc0e5021d17247c,
0x88a2802da71168ca08120d6bb9e1877a95db62436cde24dc0b0022088e7703aa90840d83e4875414,
0x92e5e7a19916e6445c1473e5f488420ae9c83e71132083740bc58ad04e1f8d68c0180b002a908735,
0x8168a08c140005b03e5103c002ac0e3fc5b65df61a4808224b12012001d17263d2200c82a3e7c15b,
0x685e5b700b0001504a7703c14820806e58797581a0a845495608c63815916857233d2103c001304a,
0x2106880b41509755cf83e2088c21aa4ad4559f57ab006e2803e0a830292ee1911d3aa3a5d45d1b,
0x1910f26a29b327d420500065c1188d178adbcc8d426458b5481200105431a2845f67555bc280f,
0x67e9faf1e52843f85e191cc4747dea86e784e8300bc12884148e838042e06218a40a1f4402464810,
0x53391956e191132d910054006218a0911044cb60500082a0c106057c15b0a0f4935e8993120291c,
0x40c1f0021f88c1506ca19224d2e84b0963aa2c1a8a03507000485426f01b0019127d855495a3628a,
0x94d1309c0040d0074253090000ea4c8e99b23d03400c94a6d23c9ba8942200248934ba9309b8e88f,
0x6449f0558b88ad85480d665aa51a326044d08ace090274806aa28251920544c8f2623a05400740aa,
0x472bc67c1b0011f5e95b0a0f47a10f7aa168621b99312a7e78794310c81c03902b5f391941f2841b,
0x440a1226280bcc3b82ce62c1c000aa09cbf40b1a87d50afd4cc747d8e81c0017a56de87aa18c4873,
0x3d1e8993124719fa7ebc7947385ebd0fc409c63e0713844d003ac1c003300722340ad7ce4d907c98,
0x9213a742232842fb398b6251e088007481c070007d87a7c2054704167e3eaf0481988607c0056c28,
0x6b0150002251461cc0dc261d08824d8e8898a0a1034f30642fb49bc30d39b3989090006bcc93133b,
0x7d80e0001506c1f56c283d1e8993124719fa7ebc7947385ebd0fc409c63e0718ab5f39090838de01,
0x2cd8acd86158d56824001b3575fd07000b5f398048306c008f86805400056bbacaba67c0e470f4,
0xa84012a1f8a2340182f2328406d886432e9ed45a75db1c4c4073432c95d750247b1e254aa261424,
0xa5d209024001d02a8b3a742900024375e4ad47385c4a8a08c06d90cba7b090004719fa7ebc1ce17,
0x150502e1520500047dd20c4001bf2e5a192860ee7a91f0b000b5f3906e376b01b002779da707a91f,
0x700006d886290287e2344d1040eb50742c9c4dd0e2284702f2319fa7e26070317aa189e07305142,
0x21886cdd0e2282301d6281c07000b5f39cec9876e62074006210288d13441d02db308b14c28098,
0x75d088de40380009d1388de4471383d831001886290288d13ad4297407385e711671a2814c1f42c,
0x88140000e8228d07848055f056cba7a316992bb09014071ea47c2cb5f39260311961912a282333b,
0x325458369a7a1e40340003407b440700048055f056cbace5e8046239dde4196195142a6be71075e5,
0x7a241990c58200579726c3ad101c219200700014821e58adc20341174248834c9034008822301e48,
0x326009229a7a031991e47aa1898873794a10480700145834dd86e9a7a9e80c41400253a69d075a20,
0xafd72398e82f132014009de9c0464d04800b5c0706c070017a07d1f0340001c0d09d1388cf6051af,
0x8c9bc6a99facabc0355b0a1e80566401407620126290288d13440112ea4d8202b796718af26cc1c2,
0x55a1a70488215d2858940539478ed0380056c2832c07001a27320e846a8754100399716e5046f1e,
0x9cd186659f1a5aa039d573e0f8462088e776855e575876258b4380500122958077d9f05e81f8169f,
0xa18ac2d15e9a00b001f6c469f12208385e537c0b002edbeaef53d7fbc2f2396f402da503dd172405,
0x15302ab11e9d9e2c54ac04000a9eaa0640e001aa5745402d72c0aac47b089da9c815e28d2de0c315,
0x87c113941246949ca05fce94c308f80440094b14048000a4116218c4811650cf1044004694d04400,
0x174ca405e204ade0c21b9c58f044100018531e228a02191412002dec543010217a18b49a2458a01a,
0x17d2a39d4c070008655911dc297b100981b001410e228086450500082234132050fa5e041781590b,
0x87e22086458a28f06c491120597825a08b49e01d070e5079d049c1b0012a39d4c078005415c07400,
0x3c12e088000721807cc24a94c1ed2350cf10880017ce57412707c000781c324e5185d0070006172f,
0x1d0e35cc270015046951c698a5313b38d7309000cd41a87e229168f089504693e3973a64e955f4eb,
0x9e18f0902717145cc029d28c320827000594c9d80a400394277412709c0009d079f1a91c827000fa,
0x9c578174564041406ede09e5e5d43f8668f11c10000228a019381a78adc2ae6b82f42109682a28b4,
0x530ec38c270001b5411a5458a4ec1b0005c51429cc34a30c8206c005c810c21e6c9db4062aca7eca,
0xa82c741270880020b30515af41e807ac2c0031ad290262a96add13741cdcc2d40a8005411ac698a,
0x1590160d8f0898587e220742107e458a28f0780b002de08a28064e069e8a8ac8670ab90841b39427,
0x565e1121911c0e0026402c0e041f67c3118169f220de8229c0942b794a1a0a7137ce12d04f5e278,
0x9a97860e458a0c007800889419a2086142bc9c4f47a6a60c10000216f450ab178052458a28f07311,
0x5c95a34df0c46057b05437a0837c1e00010085bd1401e822340e0140c177c7d1e78810001b4062d5,
0x740e002226151e60e7406b1d8a0e069c538ac2570a82a2ab92d27863c1b3942a4682c7412706c00,
0x3276d2d513d784fdaa076822d2780401b086458a0c060c0e87e740681b0002508e05074000398f,
0x1e60629f9984f0740082286130b49a01b000dda7c1e06e080e9410e228040216f450916ac57410,
0xf95e085bd141f099a6c978125e0111590b0440061f022b10e78812001786a856049017898f04411,
0xbc2f2bcd585516b38c10002fa02c1002c005c8d37d9f0814541320837db404800076088d01b13205,
0x86458a2ad06946abd81040000864503a2887c1a03800755cf83d537a012042eebe80b86c1102c00,
0x3942a06d301a94c5ce0b778e38fc1e000c31e1a99f01b00216860261cc108898506a28b6da704400,
0xa29c20d486ae42407ce50a81b07930adf185317382dde38e3f03800171450a730d28c36a60107c00,
0xfa3479b276d0180769f4e6d513d835e13f9a9556a81163c0e8898506b1d8a0e069c531162bb6e82,
0x381e07d1ad29864c00e000e50a96c4689b07a81adc670780083e12275e6c9db4a7cda06c005f012,
0x8adc2ae6b82f421cd5850cc25b6e82a283521a7856d8f03aee156f056154c70e36c5a65200e002fa,
0x60a82ae425815c27e959014008581109a5404010002ee156f056154c71b16d5a65201900019381a7,
0x601da7d39b544f60d5d4fe6a555aa0500e8a28fcd41a87e22066fa0418f071504693e3973aa574a,
0x8009241d17845a8c462cd84e35d6d8f1e3688179cd186859f2380b4881b5f0122203e8d1e6c9db4,
0x8f6a92b4aba95122f80b001d573db2024007d5f8020000040200dff80afebff000b40402005b89b0,
0x87e10b7bc1200277a720573df001e5f694880440063d011587799010002b0b718103800461a5,
0x52810862781cd910e6dba2d8d024000323d220157c15b979e804809b292297cad88c2ba96710c014,
0x7d9f08169f0544c7d43e52a3a041ec86c10000094fd2201df61e9f018e05a7de80547c1303e3523a,
0x815e80544c058990f94a8e87e06a289e1a763d0e04000ab0146951867c090415b01c810481502400,
0x40000245e8822273d850415b01de86948897c4c2660852967c487e9e1ea63d12439b9024001e9f0,
0xbfaff0b404016e1bb6fabbd4f5fc46052e7ba0a5042ec0400001005b86edbeaef56c7a05000baaeb,
0x3fdd172415a70886941605e0e8440d7540d001a29cc090b8170020f849d56a80d9cda20580000602,
0x1008037fe02bfaffc002d01005b86edbeae3bbd4fbc2f25fc46396f46b414042e67d97a18205,
0x8a1d545d049cc566fdcc0283812a170de8e6354aa8497028008223ac480a4729f61db9b21672280a,
0xaa59f678134540b2b61f6270201a9e018000b809024000a0150480a68817044160020e842116a82f,
0x4806000076963d2204297c07000166961003088829a2054110480945d04605a78a0566ff35216b0,
0xbff000b404016e1bb6fab8eef53d7f119ad05010b980d745c97a26401a0f7540768a106942802815,
0x340603da5841a2425d573e0f88223086a92b51567eb06051746c2e0200e004000040200dff80afe,
0x40200dff80afebfc2d01005b86edbeae3bbd4f5fc466b414042e6
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1523 88 0xe000000000001b40000000000bff800000000017ff0000000000000000000000000000001000001100051101111010410500001011011011115551450100005b002478f2855800040000000000000000000000000000008080880000800080800a2220080000222000022202a0518406447840000000000000000000000000000000000000000000000001001010000000000001000011100101000026c027421c94560000000004000000000000004004100440044000040440004000c4880c04004c00cc400cc044c8446110891e1008000001552c0000000111134c000000000404004530600000000400200260850000000000000010a2900000002002400200810100408000124d203bbbb39b98004124125ba33bbbbb8024965965bbbbbb9b980010000c12aaaaaaaa8980080020a61864961d34934966ffffe101110002432590c924b04308100324b149777f77777f7700000000000000000100000000010000400000000000000000050000400000000000400010000000000400000000000000004104000004512c10551c1d41002929aaa18a9a1a220238021a00002829210001002a9309020000930900202a082200083aa322a2aae36022ba830220a80300022abb6a36a8a32120a881000088810000ffff3fafe3dfffffffffa7
      ((Nat.shiftLeft 1 123, 0) :: (Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 129, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x530638c656001501a9b449800665f455d245820280c2c45c006318443113001169591345d262e8ba,
0x4318666517101727010e114475421945c0063e5645d076192b55d5d7fe5b001525390e968004990e,
0x339f450da455c454456016a028b0290a400344d750da4699a85a59f685a26214560d13968db3a65b,
0xdb5490e535723c65b001866644a12dc00f4295404443a155a0646fc29001b4864368621560ca5,
0x6987850ceb3398962e0a0a400514e3504290a400439725a1206fd7e968ce3a5436994538d410a65c,
0x97000665db12d9a55d7e4924291a45970004318c96d866644a12d9a7003d971521ece9541b40a5a5,
0x1f9604c5521b4e971126534ee9740062d83971864892b5f99a6795712c84761e172d6008d317886d,
0x6214544c3838d41975866259976ce1129578552429844168eb88d265310e970004892b5f157835d8,
0x3c11700110451ab45d6b681a25a4d42802963e5c96d846a143608f00a4006065c33943691a66a1ee,
0x25b4618b338da4f58869ca07b4256644a671d454a5a482221425c001176a18344cf496c0050d82,
0x6ba5d96d1862cce3d1886918c608d25765c6816b5b1299700008a5c9700063d77460d262d9333a5d,
0x1299c14260001122ea5f001521b4d57cd5167d5d5a54d4a65e001a068d6c43952544d597400591aa,
0x6894d3565a9815d6b5f32283837a1823a5e0024d93a549565f93e47595aa6ba457b4229082566622,
0x9765a369f29815d6b5f32283837a18239f20025b3dd189258b621a469cda3d182611f29765e4396c,
0x969a14394d978009364e9524f955122e8ba0025c344d74f65e63d935d918924cf348d562d8869d84,
0x25e5de6063d18441915c1f22e98590dc89097a984006adb15c15d2ea60000d8349826a11336d52,
0x450d85c177981116459390d5d6b518344ea802426015f4fc885e9d87141b6d2240686f8a4e453260,
0x98c0050d803aa007613f2201b6d2240686f8a4e453262002614318c33cdb625a754a5a6850e5c94d,
0x18800998671890f18800995441a5ce66d215e666000d034c93994000d044856640014c29a2385434,
0x701ec0f53d6fcea800e04fc884ee22062633906f8901b76264866230b6181890d478cd331922f23e,
0x11047127575aa6b46280000344f450d8b460cd0015f5e9c57357e989187cd85664381284b0b19c,
0x801433a8622e9656a9ae0893f88a0522c6200243575aa6b642594625e931715cd261b45f89638062,
0xba4ad656b9857217a90a459195f4fded3a93d334004318c33cdb625a469d52969a14394d5b0cd,
0x6b6425957a72185461f650d8012c2c668ea769e75f9456948a57ce03791459db510db4259504c5cd,
0x575ad9097a721c5615187d9805144a7b8ed0e169991b44501b57dd833400608cf6318433643575aa,
0x33400189ab6bdb14fdae575652e86200062334297c862001cd691a66a11333cdb62552969a133643,
0x1405f671c8001a46a11333cdb3d18954a5a6852b43a225348c22d017a5692b03966a357288128120,
0x45e4991e45909c8439295496b688d53cd6958ce34ee301405f671c80016c6894d354f19696988a35,
0x3093e5c554654c20025a232222300033cdb22e5a889c8000cd7218c33d829450d478b8334004312b,
0x7049a8fc6a6942a670148587c90a4591e49506180d4c2435232ed718719d4f8bb0005e2dd023f534,
0x7218c44da84312b608fc235da08d9a0348c355638c0bb67da25456c438bb0014d439295456959e2c,
0x4312b60985664fc1288c750c2001ab591aa6b8225753f9364e2e9b09525597e503355f7b53d3753b,
0x838cd001646a9ae0895d4fe4d938ba9525597e5030a5c432514790d2e0c20015f7b53d7218c44da8,
0x1b0e67889a6d01b18800596466a9ae0895d916425e9c16e54d3565a232226dd0105884514e65047e,
0x969a14394d2ec00974622ecc2441140a56b59da260169334ba90d5d6b6425e9c16d54d355524c4a0,
0x48c5c1666534e1a598cd000c2435902e4c93223e3340017059994d386979308003625e4318c36d52,
0x1b0097e0cd1d4c4640b9324c88f875001124b8c45be1a3100048d211d474994d38692e5e075000cd,
0x3d18b4897e6684b284397f488001eb4dc883a8dd269b44d8378b9d2865590cc1d405d876de271863,
0x565d206db42681a8f62e5308939075001656a95c089c8815d94dcc4000ba4c55d6a9ad4e47555a5b,
0x86088001a4699a844ccf36d8954a5a6850e5b14d310ba4c488575aa6b5396bc7528156368d428569,
0xcc436942d001d17141d1f211334003c4f045cda924a166a48912422044e719da26c2c865dc0e034,
0x28088559eb4dcdd3f136269b42248a8a62e769e10b199770381b2189242d921bf9103d909ca024cd,
0x4e4ba0b50e4bd521b56b688d5771695682c38dda4d88a8b8de081b45402d0016c6894d3555296931,
0x67d4d221656b9b37ed4345cea55980515a5761db09488000ba4bd5d6b5694e4ed22000571aa6b565,
0x6a9ae6cc22230de3f5fb50d173a956335020003823a183f40051580695d876c25334005486d35551,
0x4dd43926489124245d99771e50e1888620b0d1b412443865d126c2d0004b0b19a769fa1391700165,
0xb00601de5859885f1221d4001d58233d8c44c2d2210e5b1a2534d5408ba4c55d6a9ad4e5af3a8ed,
0x640b931d0f1acdf3e63e510b75999d220000fc2e6fc2e000381b4fd860de0d1b42282006dda8b9c5,
0x1021a06b37cf9510bd2d99d48d165ccb60010f484b9408004088848d342dc880010d474b740800,
0x42d2062d8869cda270568662e11136069d171476019c0830250ba24220b6435124756f51cbd66c2e,
0x6719a769ec228de0b952541b4354f30814d8991f1402e0010e5b14d3565a0b97e36850136220b800,
0x4818869c9b126191d400594ba575ad4e5af3a8ed4dd434f559589eb885565a475772098204a12c2c,
0x1d50e47d52288f38645067046121a70b800534d55488c378fd53209822230cdd171410046165f10b,
0x6a02e6082e0015c591aa1d4000b9aa6b8225753f2e9af3a8ed50d3d565627b6218ba2657d69071b4,
0x1882d1d42e33d821d9652e95d6b5393a9374f5d90b4006a9ae0895d4fcba3a9c84ddd91d80063113,
0x558f40b8000b6615dd6e2e970595aa6b9b30898f7ec6d4396c6894d3548c390fd44ccf311820b400,
0x6d0201262e7495906cf1788661d8006a9ae57022575b32e9c8815ed64d3750c256651c7904b6697e,
0x52d1b3554d2d80036cf452d9e5f88800260188620002e594ba5b95d6b5314b53950cea3746c4d89a,
0x6a9ae5753f465af3a98c4f4887b55f2f4004455d6b5396bcea3b537565627ae21558885fd9a678a2,
0x6095f5a4cf4cd7f6699e274da13450898c400152544d52f4002f5652d9a068d6c46d52544d52d800,
0x7662e6081c6d0cf5fd9a12c4969e0b62102001a068d6c2f51b595ae4fcea3b5374f559589d97b621,
0x4fd396a523001374f5d9474005fd9a678a252d1b3556c6894d45c006a9ae0893f6bcea3b5374f559,
0x3f61085dfb5057c514dd310001d5236bcea639374f5343dc882d8c440917594b60015657ddd4d000,
0x5648882d56121b47adea8481c0362d3f4005fd8445d9a6a1656a9ae6095c08db37682b235a537949,
0x4a8f61c554001d90a2225391b595b37ed8e0e488865565e81c7a9bd8b40b408006bcea3b58e4dd88,
0x6b23253c59000711c0dc8c9872d400550b54b12a164713d859001544352c324c6320ec5500030859,
0x8f94f0010d2d4c94249323cec3bc874a8005bd47674c9000c8324ec3bc872d40016512458b54b190,
0x308b54b96f86a1b2ac2f0007153d0f1e87486cd656c71001093d96f51d871d1973d8001c49323d8d,
0x595b37ed8e5f97a0e039381bd74a1973136528340c42f8b60d524e413e120cdd81664d92d2a1c4f6,
0x5b14e688a0268dd38ce84dd695f9d98dc280bc003f539515a96b55d089024ddf83442855a225391b,
0x3f46c16400310cf36d7d609a4699a85494b6719e6244a119990bd77571aa6b5dc595390e51b4c619,
0x69d4b671bd1205d6d14a0d0e483d492ac005dd6e639116cd651c400624464655d911ad919394c52d,
0x36d5d6b57d5494b6719e4e5311286c165a43a94316400596466a9ae9115c465b36308833cdb5e989,
0x571197edb363088600cf559d876d8969c250bc0045d1136d5d52d9c7704a2ac000e0ab45d114b4cf,
0x7a059916464fd3d5c0dd4ee3058963404590015c2d9b37ee03600590002f1c4592ad65919aa6ba44,
0x93253088627215c0b9ed4fd7057c25665af3a8f412d9a50d7e4702e0024052d9c904b20a999095ed,
0x13f4f4ea2ac0092a52932539364e9525597e509450d478b81640033cdb625a469c5d1664a94a5d,
0x7a059902412d5775724549e464fd3d375412e0e92c94b6702e000a65260c2e0002adfb80db3600b5,
0xb83a4b252d9c2e0004dd4378cc2000b6591573a9eb4dcb5001656a9ae575196302e58186665ed,
0x681a35b15146cfd00149830268814c0f1a046c4b111b48645514cfc3d8005494b6711b129a05b0c4,
0x3f4009024190d6e4e4b54b4c2375414d8c43f5493da0c7ac2655e200bda00f0b5000e939d7f6684b,
0x102441ab0a580408005b9394b4ea375413f5a01284b1ee154c49a6d2190d9a60d5020016c5ad2f,
0xdb3a557299eb789024dd2a441ab0a580408005913d7fdec57d2a00102590ea345396c5f360102,
0x5b14d6804b66947188cf5b939625a469c76590ea4dcc24f5df47134138f40b80061968701bf0f547,
0x47157974cf3d1895f99a7944b1d8000b911575aa6b5dc0b0b592a524324c94d8c40952968b26851b,
0x664db618760013750da47ad8955ccf2d400590ea6bd37475434f4764d07600111164590015d5b9eb,
0x98da23a54796954001025912a345b16014f001ab0a580408005b9391d92d2d4ea3f5a01b1315487b,
0x53d18441644a8d16c57462cfe3818969d3b551a05b10e548533a5506d21912476000381287b46d6c,
0x33d4b6718969caf1823058963405540024a9490c9325363059575aa6b5651d86255d86665eb76c2c,
0x50d1d5bc0090d1146645596465c1ae631274fd54375434f5a47b589580cf550004ed412e199618db,
0x6d44a12d9a51c1b6d17e8901a6c633088948e179001a4624cf38586605997b8b823979001231d4ea,
0x699746090061c00551796094333ce16197b6059976cb8504dd3813f6a5ae595644556c5a14c681a2,
0x609a465c00445156056876db561d646b93f3753b6354c38589609a464c00882230698d000ea34545,
0x7001409e30704005a14c88223071a0105b86fc851019c6f81404e30704007a09279e10145ac00189,
0x529636f5be8c0161fa1671400384eb400fe525646a9ae7b53f1744f69cdd8593b705295ada01299c,
0x69dc53a93f6b9c88bc2684d49048e96f94b6714a2bce464c0058963415c8001646b93f174dd3b93b,
0x418b43fd09305cd0004a68041101bf728006a62406dc50016013dae7b02c7040064d70581c16257d,
0x31cc837ce52a5e30010d31cc83e5487259d5d5d4000b92f10d744009364e93d12459252e51600104,
0x751e3330e22f9c24f1124e0d03b0b433000388e5388002fccc709f55013a448cc000a92b4e238800,
0x635c57299c7014b45a4b33112435487259d58558494cc00148509463e548001cd2a4ad3fd12001d1,
0x6d5ca06db4636646813b5ae3c330006397c6218383616504e8705114558118d68531db79a316d54d,
0x5ed9964d434f5a4699a876589514e13ad49331af6c1647b5e957d60248da445152418118d68531db,
0x33cd852d9c62597691a74454312170181638c13b3753f6ba245903f0f9a1345bf535674a4cc00186,
0x9044820d7e332126ad39139a96b42a0ad5c34556779ea095990784a682221002a0016f90d79330db,
0x529bd1f07d8582a001540bda04e5566a5ad5b0cd5711b6cd655e4002ec760b9480024052d7d6719e,
0x6d01c68cbd4c5d315c66779db0942a0015246d4e535a15e400630cc36ccf5494b5f42a338e05e4d8,
0x8b40864c00522409042a466439116e48d396a5ad9182b5715d344d85595a8b5363817936d7f66849,
0x4017d7062d4d8e0745930214b5e59e6f905205930021685c83744005655a415c10014939d4a569be,
0x66646582454e5a96b42b1755c3b8d1529566f9bb7780f6684b11da374c0090e445b9234e5ad9195c,
0x12db4681501051b6e1687c8005816377a211399a535c312da0105d4002405ee4164d194458c33186,
0x7524490a09001793a60046d315356867da2199ca105c06f0478240014d51541a38644b8000066849,
0x8c5c70881c8e6232513b8ea0900152800e98000048d395b9a96b62d0ad5c4d900344e0625e482646,
0x825024fdae5902c3454f5d18057d0077989792004394d5a19f6862172a5a589c03a4476694c03e27,
0x6ba435902c908d153d7457d05779628bd3b3820e6684912da0890411bdc353c0003c8173e0e0015a,
0x570d1705058b53638078439315a06f199ca8a9c00f5bc12c9d68d4f001521e1b43a5501e0005bd3f,
0x551234e5a96b55c574d144556335656cd54001d343059631866655776e093b94f409395b9a96b45d,
0x60cfe868004fdae5916561d870012491a09001396a5ad570d1559db7602574c000a94f0b87690241,
0x431e76063e00145695a6551828f58161dd82e9578f400348628f400902418e4004fd646ba3200113,
0x32cbc648d98eca794000725c22f24f002415114637e652fa4e001c96757590400595c87200063113,
0x99544725c21dc72364670024f2f975904cb2f1928ecbc0010d9061e512410024f9410d9954493c00,
0x685a27022788c4111d9a6f0322f1b17cd7a0c1b68601319c670001c03dc72f0000c2152f12147867,
0x58a3e3f9c82e95790ddb77a426050c625a4790670b87619c00415798015a420e9438ae5a14c5359f,
0x3e1903153c3a40566155014004b1352dccb001003f96562cba6c55d29000290b0664e00b13b7b22f,
0x55c05001ec8f8a46250c605d855cba935c89522f9553b97ccb5c4c6014b74359d5193c37c0500128,
0x290007615f345f050da651467000bb188620017419da569c050b061664e06193b4322f605c8760ba,
0x55cba58170595c84ae2f4eca43440561cc50013d7b1e60b06150dcb3a2490641267a4785e4520242,
0x2b99c2085020216048106f9f202e260801e848ae000a82a9c0318003455f8f518014050010c60467,
0x5da163b812040786f9c708c2266a2602c050004a729a05a0411010e7415232c003a1fe3e8c669de4,
0x631866642c0153d7b16057cba35d5790d624a9f490a2f5753b32d9c700ac2a1a73a1fe2b88214080,
0x582240fdb85f8e03f89622931379502b800665db55d24581e70ac2c6b8ae0013f48e326a5ae188c5,
0x498c500062441146ac2951502695a65d16750d5460a1a2b986615224ad7a55db5760cd785a910db4,
0x109bc274e68e89447800098f81f410850f8001b5261b4071a071c41049b8850833e00054a0039cee,
0x71c4b0719a6d2232794c398e92057973d21001d18501402a3088827969d53a54d67da25322a10623,
0x921db7e1e044e4432cc567242439315a0f84840803818746308882704e5a7554d6d97a1f51e3e000,
0x668574c552498583a5280014550da648400400e03e1d3605544b51e001a569d456252d92581609a8,
0x4ddea4852d92581921db78244095a560a423ad283a1fa44ccb3859c49882201312709e849350004e,
0x5349a281b46e619080118b959074d47187c026164d400015396a5ad5715d7062d4d9353451e47800,
0x6687b439315349a281b40822e5650396947889220617e4d5b2554001ed0c6046d7887b0010e4c568,
0x68dc7104841f885669bf85c9d9680a40e2e569920017e5e99a6e04b680415c4003f5a06884a12d9c,
0x5681d67d0351e5a660006484b268a0669b4864855f8206ca2e5655a0759f40d35968416fd92001a0,
0x439315a1ca6719242d225058c661a071c416fe5a3a54c8802604a0c6480012c9a281b4864208b959,
0x6088a3ad92000b355592549f26d1503a4e763113545a3489da12d9a13955000201562e3b95a7c800,
0x5646c40e4996a4888a44062426e5355e9b27cc00549923f47b6807b001f26d1503a58c44da8431da,
0x11e3b001fa861418ec00660a04310860513789fa1b21a001a06884b26998281b45350c081818b9e2,
0x869a371e3b631863f9db7019711d2d6f066554004318176de20c23b44d082105648a2e1cd5a6f1d5,
0x22d8b88a0888932d9c6480e71d92000ea3755c6b5367ad553387b439315a1ca671f3104fd6fe5a,
0x66a19270e81398b42d4360da87cc0068dc703c0866a1711d7c7024261a4443122921886924950df3,
0x49a3d0018b8ed2d42d814a1a576c254a00050d836a23b0008a32ce97cc55541b4868004c5f312c1c,
0x8f543691a66a1e044d8132ce9431506d1860ddc08649c1159f469698f4004b5fa6051376ce9095a5,
0x4320760592001554ddeb7a95c575af704ed41d924d9f354a1a6a5288f4e84a000439f35a1ca7cc00,
0x4f562565eb4d1dd57507648cb3a59c541b4155a98691c1345089a3d00181499a576c258680063113,
0x6c24d0002e1d87600241624eb3f855621b09340069de41e0493ae1914e41000755bd363a8ed3a137,
0x781133a550499b40de1914ceb575aa4a82c8f4004318c618e976d506d0769064d625187d0eb60055,
0x339f050da66a1e044ce9315263acc5001aa7ac2c590ea4dd2a4a8008f64d605d857cce7c143699a8,
0x62cc5000eb3b95a545a312c228b81c6d21914e4d4318c619899064100181609e093400935817615f,
0x6a455470004318c6187832ce9701506d055314755bdc16bd1c8b63d5f99a12c4768cc5000c57d5b0,
0x3c580012a576413158176dd8470e939d135695168de10888a6a62e095a5071b41a8c500150869b4,
0x4dcc5001cb160eb3b907609a8545a31d5646a9ee0e59a7c09203dfe8f400470e944de1228586b59a,
0x595ae7b5e82ac6d680755ad6c4a63d000594305900157315996190c605d857e3d575aa7ad643a9ff,
0x7a00f0ae4276a4524a4792651001ec7b419940003acee609a854563799134f4e9375504ee2c93c00,
0x3a9af721438bc1285d7c4898b61607944003a550499b4695a61259a60a504f4ea3f875591aa6b885,
0x3a9ec4f4c5001ae7b4ab4f4753f92b2ce5c0023e0b08d6ba5b00199619cb945138f9a8235ae59019,
0x609a65365693c005902c3a9ec4f63d00152314ba580596063d93e5196ce9499a56987860a5c5902c,
0x72a3d6a9ae7b53d3753b93e5a231bf089a01064f000e9532238818d071a068c416f04770186971d5,
0x79c316f047759635362b23000699a895831535bc75847944009688c685bf089a05343d5b1d623000,
0x62d85564da89856230006a9ae7b5e84f4ab374754ed2b230e9532238818d071a068d6c945823f861,
0x5916541de80024f6658623164594ea6bced721cb4f5e69419e50c189263091c1285d7c9092248245,
0x4f4ab374fc1d53b609a8189133150e8acee3916c6814c88e20071e800163535a18ae5a530e98ac00,
0x62056536268d95947c006aa035725c000bb9742d93c00189ab0a5866152b8ac00015707a1aa6b9ed,
0x559f79716572ceb3b982691a66a1637b94541c92368ce808196699e0e5a068c182116b545224811f,
0x72ceb3b982699a85d9637b94544ced3509233a0230019668e90dc396d1a05416b43a365351f0022b,
0xc6026fc1966a5a11ce975a56536600010c521869780093d86605d855cba7a11f5d0297de5c63d65,
0x1e780892988005a1724686c681a39818250ce1374ce5313650492881e70481984261001a66a092,
0x682240c46370e63001740a5f763e61345af486610015c6b5dc4e5b29888d0ada59850e549263a661,
0x681a398260001523a550499b4694499980034543485a4699a87b9af44d836220282c196682b12439,
0x6a1b250cdd3394162e104887e980009990e5a26060943384dd3394c4d94124a2084012980006a039,
0x761572ea608ad569711f001106ae2b63e2b0016572e618ad567de63571ad771399881966a6044c8d,
0x439b85a268001375f1ea85c0f99c000a55c5b9c1345b34dd887a92282c0f5f13985e2d022610011f,
0x1b113385ee60a61001b36152282d7a334ae7edc14e62d0213699d00381826a17e669130e5a099831,
0x72e615d268570ae441146ae435ad67681a2909695e8e36d5411fa0c090426d2231a836439318614c,
0x689b95a4e35047e83024109b488c9910da5439310d94c1b2187b913608e19a0006a9ae57425695a7,
0x50d3778269000ae441146ac2990d6763e425e9b59a0ea3b543699a85a5a144e56968e99a0005ada0,
0x11c459a9a08641c7180068dc60e59a205c6000471165166a19108838526a002693a9d3515a574c00,
0x4dd13400e0609ee719c60000f6682311da39a80054858160005a0638a94d759050f5bf968e9161c6,
0x7ad5d72e6703d9e0200e8b9c6001396a5ad095a569d5d72dc18b4084d858438638a94d75a6a7a9e1,
0xc4966fe51968e9944006699e85c3968c0a11e2e7595a0280074e4992244909c66bcea3b537565ea,
0x2885338fe609a469a519ac316894d0f5d6028006fdbc96896422192119c11a6b000390dda068db4,
0x64fe4a1826900a5b1a0268a06d219420201199c9681888a6c001a878582228fe2145766a6b00113,
0x369fe2119e03e6b000755b95c6a9ad4c5eb78937375361fa6b44e6c0e5a03f40a0b1280280066885,
0x3747e506100280044c9260c376d1ee60943384dd532564ed4d5a6208d41c68e5a11dd6755ca9b000,
0x99d9e0200e8ba6d002687c15f9b00002a685915f6a9ae7c15d095a59ac856699e2100e3526c6a143,
0x3d9a6783968e170381f0222e028004dd597a9eb03e676780803a2e9b8006a1e150e6c4dd597ac0f,
0xe5a04f4310a5b85ea6c001602e95776c586190e5a00a6bcea3b57c9b66e9a26c57d8350dff7f9ee,
0x96a6f001af3b66c9413d4411450da65a5a195a5a3a66d0019a9990e5a26c50d105c08c9b0007b9e6,
0x9b00044e6d9be6c6ad3d591ed9b000940854f510451ab0a62b6658f59d6b689ca671c02103d421bf,
0x6b8ce235743fa6d0011844170185646b8fe2366d0026c6a1e750d184413d185ed81d648f5996bd85,
0x6ad839c000339743f9974ac8c4422b665412960c9bc003150e23168230006a1e760a6d5061021419,
0x755c1af3a8ed2313d5f1628f88d6ba508be1704a6d0026c3a8dd1fa6d44e6f9c1702326c00110,
0x2159a8321044c92386667710e0994c8826d001a87ba63988920659e368849bc006be6360c2c80a63,
0x9bc006666061a60000ea98da850e630000a761572ea6c55a6d7de5c9bd8250cea374ce5707e4d941,
0x971f798d5c6b66096c2c32d9c98818309ee375824d9413866f88225530206d10e542630001209a0c,
0x1ce180c1a16fd4d0f5d61cc0044c920c4ce3f873609a66f2511cc000b15555400761572ea4691556,
0x5a073160000b1284a0004e5ad571c64782c478009b64248a449224974e69570dd555e25046c6816c,
0x72cfd681a21b50e4c5681b0a0269b46e649082488ba44566423517a6c9350e421784210005843931,
0x1cc00549261a9b439d5168c3812a641b00071c228b9367cc580011e4a1c6571ad7ade24dcdd4d858,
0x728734e62d8a9365350547a6e380d15c421001c773c3812e64669b42049e3a11e000ea02937161ea,
0x1cc0093d81580ba55ddb61a685b8216a9ae9855c57425695d36cdc1925fb922449086c439315a063,
0x3b53750da4699a87a9d96266a09ce116221541b40f569264374bdbc5a058000ae5b92d5152169554,
0x1104085800021431481d859979996316055ccb76dc01cc5844102084005b92d4a1aa571c16bcea,
0x5750747800431481d85997999631603acee55c7362579569db790e98010e5314d89c584dd3637502,
0x4d9826a1134a0ee404fd681591b62e4c4206d09a4d4005e55a3a62e081b45410e5314d89d280015c,
0x5a14c5359f685a2886310c4136d8115ea1409223109bc274e68e89404c00479ad7ade24dcea374fc,
0x44ce9910e0345f8908534396804c0872cf85c5b304c007441304c0014d51541a38643914c0043931,
0x5a50114c005b16b41c530016e4d5396a5ad095a55715d515c13acee9262d935826a179921364ddee,
0x42013000ee404e45756967da1689506d1e23f443695a70c08e7da187283775619114f8000536894d,
0x6ae435d167616425e9b514d0e548f85459f5a4ed38d6b505b91fa0c109b410da50da1883d139c084,
0x3b928375361600093d8155dd80d8001885855dd8084000850293d81580ba55ddb618132b82944114,
0x210d91e431481da5e6658c55ceb3b9eb58d5a802214394d188002e821479ad0d90c1d92d630b5,
0x86445160003b4e35ad416e47e2120c420a56312b40800559f7971653ad0765d827ba620b19947cf8,
0x605d83e029441146ae2b9159959c53909ca6710e5e971701524096967da2544475ace43a95050da4,
0x82429441146ae2b6665b915679097a9b1b95ac413a8ed6fd436996996a563a46200058918621664f,
0x8f992235ae62d65489cb9b48c000627a08c631138f9a84ac8d6b98259564721008bca44ec6200058,
0x8542688d4c0f1c429000439c75304b66a2020426352152804d46a2919064001e81d56f231af6325b,
0x70256439c74803d5a04b269b46f01b188009b4a44386473d63535a28856b56636190009995086435,
0x7de5c5966096c2c32d9c79e0260daf6c8b3572626b4c27b8dd609414d8e11924248a636185d694a4,
0x6a8b50b08c7784e2300012c4768cf8000ce3f980625a76c85d230002e85993d81581d81895623058,
0x6262138569469028b62e1588942089001363a09c865502f1020008c570ea6bd808ee5c8082c23000,
0xb1377784e338fe625a71e05d439b27e5681bd7a6d6240cc6f000ea3b5af705375f9dd7ade47a827,
0xb066000ea374ce3f95c6b536625a77ac78439315a198199a06f0411980091a449088c2255c6a9eb,
0x505eb0b07b439315a198681c71066f6fe209694c3a458000b58ed5c6bc89000662d55c6bd8097202,
0x361573166e71c660001316036431481da5e6658c55ccb761c03e19a1bd2d198893a8dd571aa6b536,
0x1ec006658672dd69a86f0018b42d7e668666665e93d819b557619cb7ad5d1980012da0105c35356c,
0x22586790c642c4d1422622400431823847b6680f71c228ba264085048089000233e1a075441969bf,
0x8919866000bb5225d0b42d00107478767ae4f55c8c000da3d157315eb7a90e5754d5a06f32d9c,
0x160755bcc53a8ed6bd0e4dd3d47559589684d08c7adea8855d5346f72866631921ed9a62e0e42c58,
0x88cbc1bc00631136a10c60436609db7841357df050cea3f0ce591aa6b80a2295d095cb7d4b319800,
0x214844208c001a151c89001810d95f7c0ce1ed82384eb5300a8822371c1c028006a1ee2487b00220,
0x89fe1bd3b38d628995a02dcf1bc003a8dd4ec0a4325e665ca671c03e19a2265a3a54c88223071c7,
0x664cb671c03e19a2d55f7d1fe369919a850315c708a265680b73cbb0023d7b4b500164211ed71d5f,
0x630bb2ec00431810d95f7f8da7c18f3150743a6d5a1cb71dca6704b0899a142265680b73cc600186,
0x6d150224004386f2254c968e9224003150e5a0892325a4f4e94214c1406f318003a8ed6bd3d588c6,
0x1be5a530e91b0001b2411b00063186664cb671c03e19a31974338da7d13d141916c08954a413a455,
0xbb591ae2250c6043676d5f095a5338da9adf04f5cb50da87b91332d9c1406c439c712c2266a22,
0x605f063daf6c07b609433acdd4ec0a44c8a7840a000ba189700a40004c210a4625d021000052b86f,
0x5d089979810d9f063daf6c07b608eb02952470e944c8a7840a0010e0280a001997d18b2cdaf22400,
0x6bdff7d9850d8001b00a198c5439682313d2255f0d8b56665e028002265e605f08ed436bc7b22400,
0x5c94c12d1a8809a09a19854350d40055d6e160210006f0842955e43908365740a028006a92a66564,
0x971d87dd6563daf0d6020b19947d86084001ed8250ceb376605053696ce132d9c1924298ca4439c7,
0x139b37782c0d80080cd70b20277a0e75035001575585934581485f70a400084ba164620a56060574,
0x911c04da423e19a0d4363e8e04dddd791ea09d8940a213ad1a0f45d695676f0336d1502f0050017e
]

private def ch_1_1 : List Nat := [
0x65a579625992a52932530b40a084054e5a96b4135702976181430761665e1cd996316e7064632e2d,
0x3ace113d49858136f9bb9a8210014a1fd0504c005b95d9119391a48486494b40a000010080301194,
0x43c2d0014a535b60a400581d8605196318608500625a70ac5d778ee529be6ee6a084004dde47a989,
0x31d902e4c88763437d7557944738350002d4352c32509428930b4000b46e1dd0f0b400419042547a,
0x679b77280f05d4e7f5d67e8300b43578c5843c741e8773582d001731c21b160001d077364360010d,
0xb4003a09e6d01c109a068c305fc2d2a8a8671d552c2d0019a6e047105d60c0003e9498520c2099c,
0x414635662a8b5694d91a0b4d138100261b45f41c681a374430020816f82d001377a9e00b44e15d9a,
0xdcfa7484e0cdea76137041f88c08b160005ec214451560568459d874ddb6d42992d86095a569cee,
0x1807d8c216041491f1de3e84e0b400609a4699a85158436d525e54b6719e58dbd1187d85a125247c,
0x3dcd23617d528584b545485a50a80a0002d3dcd23617d52858465116318969d6336c2b52d9c679bd,
0x7551a1159f5a4590001c0c9ba1600067a1752d4939c2d0017b5e8f70a8004e5a96b42d9100a9197b,
0x8340d8b45884446271c04684567d69164005494b46d68539b71880039d4985a0d0362d162111189c,
0x500868d0360005991a44464216a586035e485989524e1084004b5d350da4600da188e71654961a16,
0xd52c325094288f218f902800449e30d86e1c8d93bcbf0d80043c741dc36359c22d0ca3412e3ed8a,
0x35a94562d05c25869a569d68531164d9fa4c463621b56e63192c9c82e117281c109a37560c0d90d,
0x6bd074dd595f26e7adea0a9be528d80b57f204216064d761d376de03856092586524629221642244,
0x9462454e75a14c525b58502410a230a8005d94a35dbd5d14b348db63119609846a0210000a3a8ed,
0x30d7435cd14ddea0a981445195805d69d8c61999624e10b14980a161399a1fcf86ec21001d876d60,
0x7781002800609a4699a85158436d523017952d9c7e08b58c468c21204037761d20cc35000213b8d8,
0x6cdaf4e5a90857b348d85f57635c7d8587c398354451958d8c625a736c2b3014b6719e3806013a30,
0x670468455046d687299982c250840013450898360004a0899c898500d40069de4094210000a5b98e,
0x29232d8ea3b5af5ed374f5595897c9b98e7a9dd6f960528620b4e75fc81525088580d6a42162036,
0x15054001445194237c650006543c68875665e13019000338fe5f6168444c541154c568259b516400,
0x1dcd63c8ca1b000759d57286800072255d61b904358bf2f8e219800434641959d739755852c41932,
0x6d5b98c62024831158a068d6b5b0246fe2e8301d84496818541a06c43c661b9063bcd92fc6f00074,
0x3a8dd6adb2570856a9ad4d84e05deb6f9da77881095a540503131114551660463499685324b78931,
0x1c8005ad144bd1a571ad5a1eb4e4dd4d8096683068ca11c000215be2040940e2e158090002d7457e,
0x4552f576436b5694e44c4044c000ee40070688725a11b455506d243155ad57070001b91a0850f5b8,
0x131686e4723a8836699e209035a51446939565ad27db48b41c130002159a678a12111a40d691c800,
0x7344524605396a42a0a800576436b5391cc001bd7d1c04c5b0fd454ea576436b5391bc00681a2,
0x3a8dd3f492681410e2180b8006186f8597d1c02a3a8fc3f5a0688726e56846d15541b4575ad1546f,
0x4c62e1587400243826451c0001bd9976d814452d90c2e64c0a3755c6a9ad505367acf60b8000b873,
0x6181546621605697dd1a50c56271ee8b9363e94983611068346e81500062454e75a1b506db45401a,
0xb26a09ddf1d80036a02234fa5261604c806f474001396bd7c0b57f5f8da1d16080e020642c665be,
0x6bc770016013e031d0760b616204086f874000135f1be6f5af0600e486267dd81465861759969dbb,
0x4cda2789c6be115f0130007704d7c6bd2127d9a7dc831e8250921404c007f1bb2b07a0002d7457e,
0x66886000d73687f201bd20c0008505360ee55959189815a0d1055a939db58b5495318d069b426531,
0x2182d5fd082255635d595a4158b5ad4681c27211218007adea03c890017c6bd396b483559ea03c23,
0x66823130003a8d1131560a82a000863a8d1381396b53608a2d8a229565032511a278966d08600137,
0x189815a0e76d5b95254c218770a9375f1af4e5216b44c5598d35e087dc7f2387a830240a8007a889,
0x7acea4dc73001114542a535a25b021558f75ed680a42a0002a5ecd80bda05b02a000135b1a06882f,
0x5f1602217f67a170b54b528f36f84d0222e1e8000a87355d563dc2f681a35b0bd46c2a0000a57473,
0x85e100508e898de07c8d7680800149020de8b48d07dda020004de677a80807e2e2180035cd197159,
0x2c9a766425218002448e83c1f0014a58dbe6f40e52cdb6317f66919611a8608863aa054e4cd7ec08,
0x335367ee2d02dea07486524e413e12121a569d89465826a0310ddcc218008584f05ce47781f46589,
0x60008001892c9a766613121b41088c000e43e84f4da2d8b82084846691a76085d4648a000ea38139,
0x8981f0002f681a35b0bd020d552d9c679bd5fd7e33d7d219377a88902dba22949231196081f781fb,
0x6814b70041101d0160001dc2d8584f05ce4778a603c0d84dbe02e2d4d8583a2111199c7004d05827,
0x1608607d493a54b2c99c0200085e1607c17529de6f80f07c005f57c3f8860017e5c59a679683e04b,
0x6a5ad8b5361d01f0014a58dbe6f41804a3004800595aa6b9b31e95602160761ed6051963186664b8,
0x5820307c15529636f9bd06226039ad4e40c6be165f008000ee055a96b44f1da16054005241239015,
0x669190b617611a858d4960943884de5a48d469fa27408000213dd560540002021558d7344f756537,
0x6882f5ec6239ce95357f6691b2881f0002a91a440217b055650bdae68db35e8d7344885657c6317f,
0x188b60bc580017b18862001793a57f6682a46d51289a3160005356c6882a00075571776a9653f5a0,
0x6a9ae570742d8ab581ed1600007c58595ae1d0b62ad607b41f000086cd8e1d000160e75491b5b1a0,
0x77d57065155b1686e4190000d6b55d03d155b1686e47a001aa6b95d05d1577d6c5a00f6e47600165,
0x5b168531a04e5216b6087dd376d5b92384c8318d0902666419001233a9af4dd7c4f617858761e9ea,
0x130a0369033a0966d1594d8208b8530011a4c453540996d04c00019020745b98e1c574455af604d1,
0x5ec6206475571773f5ad681a24e4534551b4bd506d1690805538d014d95a8b8190002a5a1b56e472,
0x4ac228885f0a1ed57cf1221698d428001106ad2463c2f0001f52458064b60bda068d6c2f51b07c00,
0x615af8d47d5a6163987c14c0035c885a635154006f5b714cd73688114c00615678d453001645ddaa,
0x33d7d60997691a60a053639726bdb151422462228d45f0a0004ac53089b12218514c008885f14c55,
0x9417e4f4e0154006bdb14fc676a422635c506db44ec1c8e2338a49414c003551752cc45399c67999,
0xfda5514380005f5fd7e154e02195f48616820820e03483c380019a679b812d992083f10a1417c00,
0x2549565f178002dc5b178f916c005d56156125154004fc676a58d7141b6d13b0e0e85f98b6e118,
0x178722c47943d325cd53656044e0740007129cec3bc871c800394df21c710005243d321b8be3945f,
0x6f80b000a61b4761d10d9392c1ac711e5324f1c966c551ac001a452994790014623c6b75c6b0005b,
0x12db46361106dad4ec267c4351ad074980b77c744340f9961e1540b001441a5c966c5503c0003c0b,
0x6d00b000177b15f02c0b001ae7b41757c0b1a4004612b3303500188691a784d43095997c20881c44,
0x8597f5f835621a469e1350d2760582924e191d15189165a14c4224b949b594c6902e2f0999910843,
0x19ce77154c0e1b95b0ee18da56983f609b86fd005fd7e0f99c5f108858820e0003a8ed4f57c58a17,
0x48587515a5550380000b4fdae0e16591c6948587515a553c0b001279246900115444625a1810a5b5,
0x2c4ff340bf1d0004361e994551c40010c426d06d0016091c690e0ea4f543690b5665886192b1ac00,
0x8a00d031df8b8741c90d511c9674551d80016c5e1c8874e0b1734bf370d9708951c8001c45b17872,
0x17852340d32d0710000f16c5e1485f2b4b43640f000dc3d4c117c001485f2fd32148004340f03c00,
0x6fc504ec266ba0881c171c5f10340c77e261d072435447259d154500006349a311d81a8440f1c45b,
0x6717c420828580b000ea4f57c85e161dd7f0d508621a469e13609431b59976dca2d4416718d7015f,
0x45511189165a16c6064b948296d65339cee4154c588504fc6771463695a60fd826e1bf4017f5f83e,
0x8b9be0182a001154442a5e54e684d807d6c6802f0a028000d536c2a611a8349820a8005ec0b6806b,
0x5b8d834815529795697d571ad36d395fd9e85c2a7ad37375361fa2e6f84d1f0f305400558f313484,
0x5662e07820848500000d0441100017045de0440063119609846a02a00243910b6918280002890c1f,
0x1b58246460625a78c02b041de04000691a66a04684837748331ee061b400638885e86b002161f0d4,
0x7944a6816b1011a888560440007a2e5641d68e3f280110000a571ad7ad394ddb2374118587c3384e,
0x1189b68de51281e000d13395c6b46d4e582375191818969c4884811141e5129a05ac408dc1100011,
0x142121201b695a7749890dda846582078001189c7951a129a05ac5000176566218b94d5a4204ce12,
0x58d7d0a8db5494b6719e6f46b041561415c6b4078580604537078060000835d7614000571ad078d4,
0x6317f0a99e464f052d84356105287c1f9be040003f02a36c8b8c16258d0101c0091a45160d83494a,
0x338921b5e913c0701c0057c7c7b5bd01c8b5284f362120ddd2864337601a894226816c5ad2904400,
0x4f5436a1ed7a55f248f46318446407000dd4ed41040db33ccc5494b6717d46582691a66a20d11811,
0x609a4699456bcea620060018c0a919349846a1656b9434fcea044004ac3563010001648c9aa6b807,
0x8903b0f9b701c000040200c046519695e58964059023905428018b65c24591c6901c10044cf33119,
0x46581761e660943384eb9254991e4548d566bced5f15985a1713c51368366700769e0b6201100048,
0x4ee1685c773a036671ca6640705dec095a782d8801c00714076946301c00581ed7b1657202c66586,
0x6813f19da95b1c56341b6d0ee18da54ec1a2c03f3a2336fc9401c0006523084ee415af635625657c,
0x3a5234fc676a5b55318d06db44ec1a8cc11000114551118968604e90a5b55254c01e450400b6bc53,
0x454625a0e96d5495300b634536813b5b0e0401d15f40b0013d01c070017063915444626bd685c981,
0x2a8110013b63623761db57c427c20c5040b0001101cea48e45055116046702c07002470e06905400,
0x6db406822001ca2a99969c2507800331436907b2a0da754aa0640076df06182569d432a07b754da,
0x77c1d0a035340d32d21e7255e179404f0df030001561c87c970d4001c90d511c9674550a0006c233,
0x1561e16c5e1480c000d034cb44361e72546578df1793c0a0000684468c0c7c62818c0c0000c0362e,
0x799c2008485a176e4175b16b3b822621a469e1360825665c0105bf031b48449906df118e3103c28,
0x45511189165a1813a64b948296d5495325302cdd38d3d7b55f0458d0640c62c225ad696880c000da,
0x118e43384f84837864116c185665ca5a1674a40c0001b081ba8941c04400831ac29599338a303c00,
0x1c000400c582477b4694f4cc375194ed41605d803d491f8e9385be52c8b6717d609a4699a85287b,
0x71d5648c9aa6ba45031706397745511189685c9813a4296d549530ee02e3c08863695d876c25,
0x57d155a0296d4e70b5495300f1d6327c00b50cdd02c00345435f1f06bd2303c0090d5707c750840c,
0x5a0610a5da08da068d6c0c011000dd4ec0f455605c1e73f08d044005a0296d4e76354c03c0076160,
0x680685b019002170b41745560049ed064005a02905c001d5648c9aa6b8114f5437b5185815f45607,
0x55e74546103ce04ec070013d50e49064805f1af48e45462474556803c176d53b39ce83994c2b053,
0x6519695e5896405902390197b030076317f0a99a6791952d81611a802c11064ea345235d15f91410,
0x105a004000665dc61834681a30c0100018c5fd9a1a1b811d9f0f40c000420999902c000040200c04,
0x2cc1900025695a718e310450d1959d155ce7096d054001b10f1b8663bcd9418bf04400669b80404b,
0x6d396d0dd0680b83141819f7040855f9be6e5b22056b3511a158a068e29065861a01507000665fc,
0x8c5dc0450d1946467455365c25a815000855f9be6c88138cd4269a3158158a41e000d13395c6a9ad,
0x1793e084006761d5081e00143078da158a068e298b959055c57e4630540009415695a72119c18dca,
0x7dc15691a66a1ee764630863105400368d4214816f822000568b9590450d1901e156653656a56dc2,
0x15c6a9ad06d396d01a02e0c04022055a06e4342119c771ca054005ad1a158a068e298b95938d41,
0x17cd92d0210001335d8e6bd2130dfc858ac20c13001861a01504d8e6bd39484c36a5f70942485015,
0x8cd337d664e85e04c004f85f511a61788f56ce508c00084351705e1482100021340d32d021000a9,
0x981b4e5b485a136e60c5401a0356b8b9df7691a56427270e3505f77f019622360850d0785572542,
0x1882f6051603ce707d5692e525254c3ba5307137055997299c700f866813570226a9ad2004d2102c,
0x8082c66586465817dd43698637144f0ac150540052d4e6dc190021685083109b4571ad06c1500111,
0x6d0dd02d418300b0001506815001814645a830326d01b0cda96945d070007dd2150e3b1edaf06800,
0x4c0009844682200f00f0016805db504d6091a4507d563ba5c0640f39d49071f7054d1571ad06d39,
0x8b015001f75060c04ddc0b02603db479e20081830f1a0895b21299c0501685814000928421808890,
0x374144d8140018c619990b0267b2230f1a06884b12a197003d7301569c783b9635462c0540011427,
0x4c4e7281a30b9a707449864160024691119618156656805c26064e788d4c05400068d18055c6b539,
0x5062e04d5a770e73d819001d87bd8107c0a571ad7ad3908137338dd4da2e564d4055111896e569f2,
0x4551b90e441cc6a07e483ae496087b0700005d4c39c1b0011190d6e1cd2d571ad7ad390813737536,
0x1c18e07000059601881c3381e90d110bc160001f4dc0a7ad5c078000658176c2488c3a6d4436941b,
0x565db924d461a48911155a0176d4e71a04369c6f5c91a281a3074478641600002010059023901dab,
0x818221397e2156b785b26f91a0c425695a7204566fc638ba3115011040006d016080198322e60541,
0x3ddc040009252d0440044515459815a01706e4b761db789b53b8e761842540688314104034681a3,
0xce04160919d891181465866642c7784e6685712da04696b0400018816042445ba480454183013,
0x68c1d8b80c00160919d8911814658c619990b1de04cfe5f6178580d034001399a15c4b6811a5ac13,
0x4be447c9b459d6b68248541b5044e95057f66a0c12d99108110016805db53b8e70304c1650828056,
0x2bda70240004174034620456805c1b031b539e200b9a7130966d043125996682602613024004551b,
0x1c1c07c1e0295c6a9ad7ad3937536025491f9be528ee39d4b1899c679609197f762443858146589,
0xc730310f5a20300011c3968c0c001892bda7028000040200c046519695e5896405902390197b,
0x255702d564556097149048ee39d5252d9c6797f3840a46581609a87ddee031d60b2029881a3440a,
0x6f9bd6185d665a70600e6ec2c899ec09c0800001008030119465a5796259016408e4065ec070701f,
0x8e4065ec070701f0255702d56455609700a02050344d7638ee565af4e52130da96b5f7859811fd19,
0x3e0806ecd41fc0e000855f9be6c88113c5d38e144d81503c0d00001008030119465a579625901640,
0x6180c529be6f484030003b9d603152498e903000465866642c8080e2140d6f8ee5280e0019a67a17,
0x902390197b01c1c07c0955c0b559155825c02808571ad4e40e604147de0236943309a66a02c66584,
0x6051963186664b3829893ac0d6699e12cf86814b70041101d0004000040200c046519695e5896405,
0x40200c046519695e5896405902390197b01c1c07c0955c0b559155825c02808571ad4e40c33814,
0x0
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 799 77 0x1c0000000000036800000000002ef000000000007fe0000000000000000000000000000000002000800022a0000000002020000000000000202002802080000b6000811e50ab0000000000000000000000000000000000000000000000000000000004000000004400040040400a3080c88f08000000000000000000000000000000800000880008880a00888080088080008888888080888808000084d804e853938ac00000000080000000000000000000008800800008808800000008108000800080098800888801888c201103c2000000000000800000008888eb8000000000000000860c000000000000000c10a00000000000000014520000000000080000112000081000100924177732333302c12492437537377770208000200222622222000000200255555555100000110402430c9243a492412ccffd9c22000000082492182486180100102582182ee66eeeeeeee00000000000000020000820000000008000000000000000000020000800020000000000820000000000800000000100000000000020300020808822828220052535557113111111135040100000053400002000022020000002202440011111111112046540544424000300604454012000401360464031242040112000001120000fffe7f5f83bfffffffff4f
      ((Nat.shiftLeft 1 124, 0) :: (0, Nat.shiftLeft 1 123) :: (Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 129, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x5a16a711ca3319628a343d67975964750147723a04cb79327a0015d13dd475ddf590154fa3f2de79,
0x13d584f8da368004d164750147723a04e365827b8a89f2810b9f0003308572a4c651a28a67b00166,
0x1a0699b881499108436edb97b1710d50c7ad725bcc5890af8567a7167c575d475d641261d88988,
0x9f90b4a4de9fc0027cc76ee7e001b810843089bb6e5ec5c411034c6432095bc1d92a560709f8aa7d,
0x13cc177e80001cd6767f9f43a772390bc1a8be1c244c177e7f001765c5e2788004316f8aa242be22,
0x8903a9fc005755b751d75904976e7fa05972827d8aa809f4006e5e325c894fa810003a8e41a80a1c,
0x136829fe0284c14198128e9cd78c279f4006e205108436edb9051dc9f03ca080017622858af051dc,
0xf01c8e67d0013459066751d8a084d9fe0283c147723a0e8278a9e32827f001a29f53459162751d8,
0x4fa2213e83001dc2513e8cc8556a3f9fc00711c75aa7d729a59fd5d751d759049a05db2822aa01b8,
0x134c20eddc8883a2be24a0800575d475d6408049a0cc206e1fa0c006e20510e7f04c3c8fe24214af,
0x6a4d5759647604d3d5da379de93015771df2f6820027d331caa09685a9c69f400a0d34591d476282,
0x6ddc808130ea3f902240dc3678e7a368006e205108436e5ff658a00d6267ad6677a799e40097d52,
0x80c1807a389e4006259964de0790da789095c96f9f5c55a9c47196872a82575d475c18124f59e43b,
0x589d49e97241c6b8e82f7f02b0520e8585d368008da3990c151ae0641c302bd6f89e7a0015d56dd7,
0x4e94b3594b0025c974da3e57c5d9716edbd109b865cf3669c3719c95a9c572da231dde9e5d659160,
0x6e20510868051dc8643c0c02c8ae160005d0523a1adc40cc377ae16002028585d174009a66b9b136,
0x6667a6e27d8e83b0adc4858001adc40cc377ae7d000431a1b976996729cd689c36759a3ce7a00216,
0x7618852d8497e5e85a82665818145d858009ea069f5c97359a198f3810a6a0800674317f27d00216,
0x85800665818145da10003e67a5f17681a169f43041e2e2be830016a711c63316872a8200134591d4,
0x5f17681a160c1075c8af8b99d3cd9a70dc672d6268a03768a48e2402b9de5823990c1309c5d7ac24,
0x77cc4a1400668ab72e0356e83000af8ba2b0c43e8be7a00134591d86214b6125f97a843e67aa0db8,
0x16ddf9e80041d092b1768e286001b8108437b0357ad76425722be2b0f285695ca9fdc768a85001db,
0xa143513de89e8003e5768e240a0d5a3cd9d735a576ddf16e870019961a1c840c267dc70c27a76cc1,
0x67ddb16d3e2ddde389454a444289e4388001083c8ae85002876259961a7a6e20287210108430c1ec,
0x8595d751d7590186114b622865ca7a5e0158fe405d8f96259961a02872100c0af8b99d0c5b9a15b8,
0x575d475d640818452d88858f36999d810192a1b976c486a5479e8006658683e10670b376e1600282,
0xa20004e1d6356876214b6125f979966e44386e061f47e56287001d5761840814b54a16698f3a1c00,
0x519491d48321d08a2c007723905d608e1de1328a000301f62e0b16677e890004110db88e8370cdeb,
0x524756ae5b8c96d639f04e8ec484002489a7c0fd448a35b950a2c00a2d2e20c874863064121000d6,
0x26df4790333a4007784c8e0178e8377acb60ce4c7b1f412a13076460f628022120162448532a2d2e,
0x484003e4f35f1766999da21b9658a0768e913514a2606108226ee04299075ca8a0f1215996089a43,
0x729ce9ea87591d47618852d8497e5e3a5996060c0c121770416e59676a892ccda0002c8ba852ce1b,
0x3a400250cc309df734fe5819d2ba398e1725d90c38800631bf7057336a669a0e27156a711c666968,
0x97a46001c08e173044fc7d9a048400729cd674318bc3e245bb77d608e572431045d97168e387d811,
0x9a2460019d0c5b98bc3e6ee465c4ff6259964c5d780149180099a68485763fe846814b7da6328a61,
0x689c3674312f99a412335c9608e646000e271ce919a467259a3d989666841760f051867814b64e66,
0x8e67a0024676a19695ca735a270dc76743166894412335c9608e646000686e206919a567dca734fe,
0xf8916ee33582395c90c5d971484e9000410ecc2889993fdfc5f222001c371d9a25041412335c960,
0x3880010843089bb8be1324633582395c90c5d971702665ce683f2846194b888006e0e9889c40be2f,
0x2f5210002f066043a400729cd5899d9e9a2889b83a4e27102f8bc3e245bb8cd608e572431765c521,
0x7266666a683d999a120f52d8638800431045d97170266669739a1cb3f162a121352d8688800779df,
0x24646001862b60f888004d164751d805e46388cc69466711c73a5b98bc3e6ed21582395ca2267597,
0x1e5ab3b58f7768a0010e4106b5ca3fa1c00675c97359a331c471cf6439991e0e78895825c5b8bd1e,
0x8a80f7d8cfa2d2c4b9493592c000db22d2c3597e4da171852c001324ea8a2688e184f7a2c004b949,
0x8ae8b9992c9a1db52ccf619f6870a2379454b0009716f654a08b28b002669a14b9a586870de514a0,
0x71d210b83e56a87669a372c9156d3e80e0a225817ade85d90c5ca398fc6b445736f9c10f57b7b280,
0x8e279829bba0d815c66652e684b0005ca7f71da2245214f95a9023f5d8b74a4fe37a8c000cc695c4,
0x7017638800625994b12c000417102f725cd669a5a1d2156a79001b98bd2c7295ba310c41176669c3,
0x8160206e4600176702387acac0d54b7b18106e024b000716653895d751d75901891a794b0fc3fd73,
0x9198152d8685a0f67121569668fe2b0dc1c6e1e80ee8e0025c5bca065a2648566a340099a689a000,
0x9a28e5916076121659a951d1e680956e145070be8d28e0028e7599697a5f9854b98a8e0015d75020,
0x5aa82711c6100416e59a5a22f3d90e7282d62599a39046999d65ce751e2e65966484e2001728e68d,
0x8e04ca3c006065f8165e6803b131e88e0375da4b5cc357fe8f001a6674e75498129a0ba3800770e2,
0x51e80de4b90c35581ec779a06a552a40002f68f52d86808147a03792d730d5ec681527fcd55d930,
0x97a5f9854b98a90001647515d05e8e41172a3e906065f8165e0ed967a1de0dd6090e8f0014b61a02,
0x12e525ab35a4d4e8eba5000489fa11693000d53813e3d45ba480051cd5381303d45ba440075996,
0x7b291a491e16c494f8b7a4d736f9c1a529521c8b4490f24861519363592c001324e89a2486444a95,
0x2669a28fa415d751d708246060156052c9214b9a58618e0f84d9d411725e23f902360dde80edb8,
0x439ca739896652c9719764ca065904781725bc3b89a0559813051d475dde8fd64060bd9013e2dd2c,
0x148143b7116a7145da48003f0f65cdc0669c95d99d3fe910016aa09c471840105bb6e59a5a0f6,
0x1854e9503b2950008722c8344a7c00282175b8814139f2360705d0003a1767c174005cd7078693,
0x47d255a58a6f297001321d632a56964625b66e950016d3ca0147d7d3999b76696001084291939919,
0x66e98002984c875a591896d9ba5800a5cd6a60002488e3f6950012ea54d655697615bc8c9678c800,
0x4c88e540e8400fa32550001501491896da4540004ba32832961c5321d6985b4f23a2013c8004625b,
0x9325704e050e8f2542014ca957082c0560c1740021c8344a01001506348720e304647559dba54000,
0x1adc4718372199a78deb0d9bb7fc5d715525a1a9354e0349ca738f552ca028a67899ea79166279de,
0x919c46696a72d5000035249c278cbea2d1e3d4e049400449253f4e13c800591d47615d97e927723a,
0x7116a714cf6e200681250024604e3f900860d9ffa2c00719cb5aa5b00195a2e2d8c8003d4e013d1e,
0x71525000574968b918138fe400d9bb27c9d8b057001c471d6a714969f9bb8b09da2c00729255428b,
0x15c005a86b7163f6955a77a8b00125711c75a86b7163f6895a779250024604c4f8fcfe1adc633168,
0x4880097e6152a62528004e13e575d475c57495ca540a8125eaa2dc4082463320413dc51edb93e09e,
0x792402e296000cca05c465ca0a1e2a04c3a816950016a355c4479225295d751d79184904dea91c45,
0x91a3f04e960016a7199a5a1caa5922488004d14a356990015d751d7a55c55a8d57111e9184929c13,
0x1adc40d8867fc5700299575d475d22716967106b8fc13055bf70a05249a0801ff0e4387ae9a00085,
0xa6400575d4190209190f6054b61a131869a7161ca584f4fa9b002825a1cea6800a68576f9c092c92,
0x8b12500232a56950012271696711c71ae3f568138143a8aa9c72a32a5522001a29f9dea70004e299,
0x635195dcfa48cdf5dc003a177455b768577001325026719061a6d022aa950029572925259bb27c9d,
0x141b74ea102a9b700100454e8804002a4504e9b7001776e27c4ca9599e1652d770001b8429520e01,
0x500001d51915555359ab935190012e4f6679a5150017715d193c9b76e08e454fa3a0570027c34201,
0xda2c899ff01d668265715d1546540359559a667a5d8d6f16d5a56746007001325026752e6934d55,
0x5a9c4718209199a5a29a6041313dca542368fe47124a816dbf70837218547aa0478deb3e19c2cca0,
0x70857100410ee2f7b03d70e9a7167f33007001c471d6a1adc58fd5a485a5689ca15c004893e495c5,
0x590205d9c54d1863320f9fd9d5c90c174009725d64de278293445095c96f17699575d475c07770e2,
0x19d0bd0c4122f5d9c068c3d7ad738003946400100410edb88bdec814390f5c360414751eba694b,
0x8a80f50000465c96690e410b939df3489400015d4d29249400751d75922252d58604976e60b03522,
0x6952156a47501728e45743911669c95ed8372c2f6e5f352e2f6183e0f491871ec37a80514a2281db,
0x328c50000175c471d6a71525751d759134501ca7359d0bd198bd720fa8c6ec57031117cd7b17400,
0x5cd9d92d045c950001ca501c55a96871940002824d1cd676798bde80f9bb0e4296e2156819a7d904,
0xa1c7839df348857000578fd0e669c90bc277a057001c4718410819a8bde80f4390ddb86801b8020f,
0x5905770dc766a9a105c54d0cc9fdcd5c99d41057001405416a71534331a54855a15d72465c96690e,
0x5ca0f46519001ca5a1c54d1cd6899d48504581728e540001c371e9a715343327a7359d48800751d7,
0xbc297a0570019a43940465c55a9c4100416edb9a428f46400a08cc695c44d121a10665814b8e586,
0x930058a81c17e003880071a5b5a9c54d2845894b8398617400770e26fdc21745757522465c672615,
0x58a13089b8681f6049b91042f710e2000cc694667120f1ad9d0bdb9411e8281722264b90d730d560,
0x389c55a968711ca100416edb9a428f38800a0a654d164a11d47614b4958698de080a61978e2729cd,
0x7cc0c04638465e80ec136e23f8f01c03e24599de2f4b74f922000370e64b5cc35801190005d6690e,
0x5e145a5844781250016a4b1c4719bf10041082466ed9a5a181439ca52d868586383d9d671045c978,
0x91894735814f99d52d86870c27b12566a154b1eb7a176a590c5c925000290d5c14b0004390438172,
0x8298104d4b61a1c13d3e5010c5ca3f09deb2dd2942cde540005d8ab7ae380a5bf0614000040104cc,
0x9d77669a3854294b1bf7042c5ce85801b700104a1d72055bf92c396e1730d5a0801770019a85603,
0x6186b8711113d7361d3e2ddde37945111e111656079bb72df31241176dcb0002ca162b6e28072c00,
0xa1c1504df381602034060e9868462a9914b56e6072a5e281b70021596d5b68a038298104d4b91e3f,
0x2f41504dc25cd3e7ce0582c896800d6e5eb0fd76221ff804006742f6e5b77ade85d90c5c97872d9a,
0xa2e4b805762f5737a13e0fc887b1ff680e2000e788a6452d586066025db982e5e122790028b8fe4b,
0x6058652d22000e2575d475d64489c599525711c70b9b7725cd6690e1e06b9e504a1d775c815709eb,
0x6dc00a2e3f92c156fdc25cc885dc390d5a680125001eb7a1760fc974f8887fdec680880002091a0f,
0x6dd725e28b8fd25054137ce0580a0b0183a6180d6f62a9914b27e60979b7001049e57c425735edbe,
0xa1d725e01504e8b7ce05808060e9868aa6452e60978a027dbd804007259a439227116a1adc5995cd,
0x2dcde77a010020166a1596d5b80e0a6041352d865021c4304f5c9784fa3f225eb72c2672c0043904,
0x96d5b80e0a6054b619408710c111725e2018fe4b568156fdc25cdde0a4882200009deb7a0974f945,
0x5cdeb7a1760fd25328c771dcb001ff7b1a049400331a5711c772de02210e4106b5c9252200066a15,
0x2dd3e95c549e4008fe4b568156fdc25cd0b0a4c77a1ff0fe010010e412871ad725681570a4b5dd0b,
0x80e0a689a36054b619408710c111725e2011ac27445eb5cd876fa379e4de4a5452dc54944270010b,
0x61a1c309b872e3f568156fdc242d19329e87b03f09c000ddeb7a03610dc27b03f72c0072d9a70e15,
0x91a0a845c471da06697731d047ad785d9f37fc0d6e43f5dc0078027711c69199a6050e4114b18d72,
0x9d50439045c9771adc491a966053e52c4f61a1c09c0066950719500023f92d5a054137097342e05,
0x5151e125f37d8435340004e36a50611929b408aa360004e9369d5374ed4d3608800282994887295b,
0x9199a5a29a6050e411ca52e695c9786186385a7384e74220d8535e80dd196fe3f054270007b4f8d5,
0x7523aa3837219047ad525e0b7604f880986560bf2f1c236000575d475d646dd9d09dc55a9c471820,
0x136574c0bc2f0006194b97e5e1344a3d5380013475a994e16aa0968711a9979ca47992672906e522,
0x2f0437d93880981548d5380f5134bf4c0bc001c27cc3f7fd734e2026054b549876a4d5382423d560,
0xa11cd52d9d61a634120284e615c8226e25e7d8c2048fe2762d03c058d8bc000cc7168e5a1045c978,
0x89b897a367d83a5800f9ecbf001e036164751d88e86b71037219eb7a1760d9bb2f1ca5a16271665,
0x3d51e381300018104d528d9a935560930d5001ca5a16271665a11cd52d9d61a634120284e615c813,
0xa3968411725e0d58098652e5f97930135f37d8436e5964e015832892ccbf00236581de930b74e000,
0x1759a438bc2fd34758d85a968711caa419c78d220de3a01c00591d47623a1adc40dc867acbf331c5,
0x18e628ea61105b99799615c00815814d58618dd883c2209c0036a916259901e669a2719c85738827,
0x68da06e05715c009725d2f00015e5e439966e58c6fc4315c0097e614d66217400218276621a60535,
0x7c1906286e48c6e00069184f743ccd414df519431d05d001347596aa09c471968a69ca6705d2f12d,
0x1549a1d0fd360004b8bf639bc5b569461d1600d5001461547a48cbf002739d0881752e54d6d3b1bc,
0x581df7782a1322e0b46e3563d020178a073000097c8d536143638dc8c1325789a7c0d5000bf37132,
0x621bf7053510843265bb6e5736118197dec02e128161a97835661eb7a1da5d873135e412a1307649,
0x5b569460d80018e369bc5b569461d1600e2000f16b4dc6d9dd4c979368004b9433c58e8c0d80018c,
0x9c004b9535b5bc7d59146000519431d07a3e900325fe54d6d3b000360e2518741e8523e900325fe,
0x86998381df5142a1362e7e86d0264c8f41d84d8612935362739d0883b1183c5ad370697653296179,
0x92c920d9ec1cc0081073439302182792e3a90d731004105c956e560071ec02e340d4ae2f5eb7a014,
0x619356065f86a5e1cc73001cb92e3a100417b1e80d5220005d1d2133dcfd129a45a5b27b5746f9c0,
0x3f5003254d00042101bf8e98c2190e4e0009ce7422088000691cc73001dc48639581230014617613,
0x9a65f9794d439302184d92e3a90df30d4416e560072857aca08d0d81b64c1cc00630c56fe2b2687a,
0x5350e218f190e5807180891d903cba7cd4d0014351a6e1ce05605359a66b9b4881cc000a8741cc88,
0x7c15e174001a45d84c4a54d0e218f1961d96005d0018c611e47684d54c004d6693513a540000a874,
0x3563d020178a008000736b4dc4c9506065f8161a9794d17536638da4398c611536fdda2709a13630,
0x241d8f46e0018c3158454dbf706248ae127684a2709b10db95cc350b44d822138d1eb074ae5d86e,
0x2226d1cc006065f8161a9782a0210e4c0861364b8ea435cc4105db95801c7ea34388ae4604a82213,
0x1ba0586a5e0a808439302184d92e3a90df30d4416e560072857aca08d0ec1b4d893008001359a66b,
0x3ec863824b4917309c005aa82711c65a29a729a34117209d9c489235e1386edec1752e9b8736065f,
0x5c940ad60071247ad0b8cc625d84c27c2a8f6268acbf7080e0c1f5865695785c43c5d001a33190e,
0x70c5d4457360dbe8fa370fc623ec4a7d56957902149dc8e4945823317400218f092e3a90d730d441,
0x8cc940018e6f1695790273d8026c00701eb0d46e001461d05d17400109bf0e4387ac6d001bb7b027,
0x559e5a6363dc0e03d61792359358d26c0026c5d17400630c5611bf8ae190c0ae001dc8e44125160,
0x4444a5cd837d64f5a5ac650f73d1292d09f8662c0189b0001c03e24354000f285890301ea19401fe,
0x3f569325b24017d26c004b85d2209b519325f9906f1cf5a45d0007426df33564990e3618886214fb,
0x4c8d8765b25b8e20017d5e50d428c93600026d461d0f73f59b5a4c96c9005f49b001ad371321d0f7,
0x14827001ad3718e4c8da361116d97360d5e3363e6d1d3148e69410b580d8000881a49b50d4f6b4dc,
0x84d864d58197e05978945e02a2b82770c5d38a6a9b0d850d4626c74268d06fcf47cc8b66cd58da50,
0x708390fde8174001d02b7723a5e02a0989ba162b6fc693401c2408b3d25066c52000cc489ca73562,
0x7723a96c2a0996231a858adc284cfb24092129081b16b7b44a0005d7a043388000e435704d8001bf,
0x541818142b7723a0a8262ba858adc24381c2409242250384693f44a0026e1cd8197e059782b1d052,
0xa150e7cd30688c6768fb030e04917360e5593cb70200012932518dc12800a482b14800129436b4dc,
0x681b808808714681b5bb7b06e5d90c5c827711c768cd8388527723a5e0261292e9b873606050a8ae,
0x620d25c96f0886d84d11539ec5896a710d87288678ca065a3a89923a482a0200099a689c52d9c9a6,
0x4c9465f9906f1cf5a44a002850b0270018915d64751d80225c2f19397de2782934f135425a06e186,
0x9ddc8bc94a497241c861485726932518dc1480026d43370f16b65915c004b84a1d07f1dcf714800,
0x1a63fcf35f176701a370dc75ce9a3f1c54d18c339bf6eccc591d4760435c666620684d58486430,
0x6fccc59288729fc148ae309b87b0ce020003f916394ae000521b9b80cc3b8e8520012d4f0bc97c57,
0x68dc371d73a68fc714ce331ec728c22b8520000815da63fcf35f176701a370dc75ce9a3f1c54d18c,
0x5ca0d9027f04ce5001a03cda370dc7a682006dc5330c287cb700052625a01b5ec148003fcf35d9c0,
0x87c4f4f8858fc137727f104ec000ff3cd76701a370dc75ce9a3f1c5631846fccc4d41810dcaa195b,
0x610f0438f0000634398c621bf76c1516e3f4f885488007727f105180029a714cc7295b835814d586,
0x3a10f7659b39800370902490a420f2398f122d43a610a00132518dc37000714cc729a2461224d556,
0x8159c0a9de2e0e69716f27e2639800999f3284068c50a4b9485b5bc3993251990398001d1fe5f4e6,
0x9c8881ce6e4b943350e80025c64d96791db288e80010e18c864c13592e3f2a1815cd5a055bf70a04,
0x5a1ca3a10e219308fca856a046710a5e0e6398007712142800631846fd3510db9620e899a689c669,
0x3ece0559245cd878dd831cd93a4cd4002669a2719a672220739b92e50cd41cc00080ec68cf05aa82,
0x7cc3f6e40d3b0004d4731cc009716f2749f8b09f0010b3f929378de000fb490e03a0003a0cf3210e,
0x68d6a3c0d4001c471d6a68dc5351ca56cde27c7361181816110addc5e02a3b015a163f098d4001c2,
0x478492a1e481119671e3282260a9667712139400698b76e052395891b86d6ed7643172350e670dc6,
0x5a9c4718205a1ca394fc5cdbe7017b5d9583fd976e47b166041640062593605e2a4e46425725be32,
0x5ed767f4ff699976e53c8b43f10d8379e47018e50018964de0350003512d4f25c2f0d16126098956,
0x624ff3f1767017301c00350e5631846fdc14f173698b76e0f9109bb5c4e5000fc3d9735c1be70195,
0x1ca7356814800330a8121c551ddb6a408000070215d751d7590593952d1cda62ddb861052360e2,
0x8fc240012ea2a6f4ca701780019c5e400f4164779bd329c05900142860db5f532164000800881008,
0x694cf2a05b6e2044fa532b489209017a178770808bddf0b95a8b85e0921c164a2279e719c0009023,
0x6e2044fa532b482405787722f0b82b8ba10178592889e79c08001d69859697877000087116a7161d,
0x8bd0a33c2d7162e59808001849a66b4e488621877626d592621dd5d021c419d6a7161d694cf2a05b,
0xff3e5a65edbe7092d675c9668f61f8c06e452021d575e0608988576044e65f29a5e405965e1da,
0x7bce70e50c7ed787703842923105660d22f8ac2d178002ce897097b425787710a105668be2e0b459,
0x9258707525164001799c659a96e552105dc6057882d041685e001d67684d1660c819814e5526210e,
0x134005aa82711c666a9a17a5e51e5f985a94e6627685962186592064382239e13431787710a10160,
0x621865e1dc84e0e0899a7d90e049b91e1c4104590005971534995a5a11da4e4cf622637da611365e,
0x19c004d05976164164005a9687185e001d575d5d135ca1656a5a1c61340071534736845899d4e50c,
0x9165303c457a867000771246719c004c9445fcad0026f9c132510d9288000a4b87ec77001bf7bc7e,
0x31da26ec786050a9a66b4e55a2218691e6d870a24b86185cad36d429f89d1122c19ddb621115ed87,
0x4e586870c22d5b87b0d8388b9439882be102e400711c71e1a2439db621844e4b3001c371a1580e0a,
0x5755b751644f867668b9710b31e10e61139619888407e1ddbf16400328419fe468be33205810b62b,
0x19c006107e709395ed864261c5e0af42a2e3042f8ae2f0f867001ca179c57359d43178379dc2f459,
0x8b8670002e1e067439f64459a1257b70a5b16d5b4fa1180d819a66b4e4889b4a24b942184db85cad,
0x184621392cc0076ca833db819e106193999184981f69784919c0019ddc5e10c4259d5edc20c02c,
0x1850c85d782b50a9162f0f8914fa5336c82509ec28044278c18a9ea03c9100078771784319d888b9,
0x5691191d832b4009a66b4e48861a6d80a1c2892e2e50e4459a7257b61dbe70a5b8560e674316e55b,
0x6ec692a95a7d8110323c19c00a08cc695c471e6519cb3244ad5e1095ed8370a4705467001dc42878,
0x19dc55a85e711ce08246606699ad392218685a6d83e132cca26759c4b90c190615e1dc43d0242840,
0x711c63319a71552a69a975964751d82cd0ea390c5e1dc428405824961d250741f84c910015d75164,
0x431781340071534a109100139618915a9c54d066591d883e132cd9d5890c96d787719a1e10e19800,
0x254411019a8bd0e0b588316108acaf164001345919c66611812456aa09c471a467519a43a8e159dc,
0x6e10c81578771814e586164780b8664399a68dc31340062099315bf840392bdfb8ac3819800711c6,
0x695db19800729cd3795b6882f6e4bd845db4f80d229ef1980068dc78344114e2f164006644d699a0,
0x8226097816729cd379a20bcbd31e2f7b03d3181d94c16001a5121b9428e97095a05a4705800198cf,
0x8816559ac3810a56a4760c6733d303ed5b2961105800729cd56c2f6e611034097e8670018698a13,
0x7ec387b03f8bc3d70dc7a682d715348accc25068096190200043856255d475dc471d645a93471466,
0x53a650580099a689c5319c97c0204d4b473699a06e181431787705905984264c5755d76fdc257439,
0x97e614e662590d298dd8620165aa82179c4549ce104406eda668d713fd0e681b8255ec7dcd809400,
0x3789f134005a85e711ca10440081b96ed962819712171432045be8d89978599f77786f2f53e0b400,
0x1a04f19987080781e32822a3043a42866001ca3789f31dbb1580010440331b96edca65d713fd0c,
0x4f8bd7788f8bc3e295a03053c871992cc006e1ec360a5000974f8897ec666e0436fdc20e03f7b094,
0x2e5b87b0cf3203d76d880710e3a24561cc1001a03053c871992e4004fe6261a60251b97dca02262a,
0x55a64994b3000ff431935bc56696322cd78428c1980d161262558ad2b4004e586251b98bca00fa2a,
0x25c804f8c6000cf76d88088c12b5716f5e95c09e444e830400699976e53c0bd9983cc10026034662,
0x8a96f41d042b19a726568560e0a5bf0745b801db620660002f25dc94f99a224664116f198006e681,
0x16ddb3a18816c00694c16e1a04f199870c665ca02b57c5c5bb7a43e5c09e19a2f7dc894f8bd7788f,
0x6693e95a1583880074291b5e480049621db074005be278a84b445882be102f40041d0466a150a5bf,
0xbdb965cad5f1716edf77a4c75c1de3f95a91c45075b8108396fc1d001a02e53c664bd41d0416cac,
0x91d2c0a5bf108180b1b88f22716de7114f8234444f9e42005b0004903ddb16c0064d86199ca735a2,
0x124cf79cc80fe53074003fcf35f1716eda30f93c66a837265b0bd5b688c77f1f78bdde0ad5a82a15,
0x575d475d640b5c5135c471c2e2cd390745b699976e5bd4f02f725717359a3e5a525cf661d70621db,
0x854240a9e009000699976e5bd4f171675c93e5cd669875c0973d98876c4933de73203f94c2500025,
0x33063445ca2b97056de98344409000669c371a5b0f8c78a1de12ca0568ae271e95c0fc41d6f894af,
0x2a1db0b4003fcf35c5bb6f5950f8a08a025002822cd39094ff3cd716edbd654244f0b768db871cce,
0x7156a179c4719ca73820095a665dbd5c4f90b5394fd835edc291c150900098a604f19a674f681188,
0x695c55a85e711140819864a0483c197081b0fde60bc004e53f60d7b70a470542d001d6575d475c24,
0x2ba6017992715e967da26e1c35c19a3f13c33824001a665db96f5713e5700b6629813c675c91499a,
0x4116f8a43423e3f4f8851340018cce4442f000246a14a575d475c2f3fcf35f1716edbd4fd96989ca,
0x1ca17994715a270dc70821f67db81350c4a49f329bb16c005c5bb7a4ca109bf5c10b5682f4f19a,
0x7b0fdc294c15116471ec00361f70fc4370866001a816da57156a1799c710208120f2a1983d45b,
0x85a0f6211112d308b226125667a9de040471bdff80042079bf8e0381ec001edb97dc9e1bc359446f,
0x8b226125667a9de5c01029c7b6ec6f07a008e0426fc381ec006e0667b0426fc390e1fb214004f199,
0x8021662048000420bdbf4f03885a38620a7438e8234004316f5e232215a04f19985a0f6210e12d30,
0x2006f001c55a85e711ce082131ed7c5c5bb6f5e90f81e28048279708a204654101be56235b86813c,
0x1bb6f5e90f8a0279708a1954116f8a86f6e0cf76d88438e81ec00680b90e93c779e0664968713e,
0x5e0948c9b9215f7280898b22a2e43a1bdde7809d0c880495707a84976d8843930120003203595c80,
0x438c42be2404000328c771c800010c158de71cca158005c50c3789f1ec0012282331c71ed714316f,
0x6e2131b4426fc1e0e2522d4b68fc2f001c371c20309b884c4d0bc106553c95904664212b16f76e10,
0x840100004b2c2282f59541089000426fc381358808511948e82284d0021476c1e22a5213400080c2,
0x16c487285e7147b6ede95c0562010b3f95a91c450403e0bdc4135b86806f4f19922507444bd620b2,
0x33ddb0bc004e53f97d78575d74242d0b4000413f5f1784301000262618109825f040009855d751d7,
0xbdc55a9c41225f984100015d981d44f0206659d83c48002824d2604f1996761c7360f319a56e022,
0x98c165aa82179c4549ca739a668c254110e681782157132dbb01c0009193041a665dbd5c42d98986,
0x7723a5e06b4c4080000100803011b16ce769de7801c08970bc075dc04164751d85765f4e66134988,
0x5c20007e4958106116370d410770410ec787dcd4020005e03a351e07dc331063a040007d8126e441,
0x61a1484d88089b86813c6660e5a19a7166573104439a271e6308008970bc64d6f652618b629049ea
]

private def ch_2_1 : List Nat := [
0x162131608e5720765f11d5a8f01d000084e41d00001008076d5c871dd0688160022f8ccbb04000,
0x3a96c7e42d0012e0908855cea5b0ef7e4250006019102421633249238dba4ad8f090005a1668941f,
0x91556f18f158004e9361c46c36d28134005a56b43d02474b43ad8037e2012000141826e82f000ef,
0x34d024212a38c2d002719c8251205616c2d179321c46c4a025000d91e52a178007d5bc6085b00088,
0x6659a1e110852100821c114826f9c192c2599e690b53d554d34e8711b12843d1238c250004d18064,
0x2cda270e292063909589352930edb8494c444045209e1074004e58617cb96e13c215ec834c4071d8,
0x525ab63ceb6f1dd5ac250025c2f1a864d7165196430de5bc102ec1d5293e56c4756a4807dc5731cd,
0x40480010c4117c669314b5895d9a01b9ec0b4000952d6805f1cd1c605608353456c250019a4105f,
0x6e1ec2945e438784c589a1ce205025001882be10178006ad8f3addd158004b5a01ce0d6044d0010b,
0x10c4117c2ad31625405d9d78e0171bc00695a270d680962b0b4485813456d5a1359966a028719f,
0x83a151bc5f000257156870dc96704859a2b1ed2d17da3410250019983a151bc5f5258f159bc5ac7b,
0x611887542500199809819ae6d1bd728e4256a5ae8716202025001312886f001040b5c3725a34b599,
0xf5c356c235a1348e5c5581a542c10040006185f0952d680736e1ec295818082b389894c4951650e,
0x4fd723586b96059001842be0c08c00681b87b0a58142b389894c57c254594310e610c5265c284a2b,
0x7a07814d0e6120c1f8296fc590019a14e0a14c003b4231650e669c3725a27159c59848164001e0ee,
0x665ab80a050ec594302d7257c8553f624d67a1320dc296fc799647f094001662b8b81a8e5720c931,
0x62576671eb2943b781923f8bb1658617c590014b561811320a8e0a4164004f4259b26b604104b549,
0x5da401bd68714916955a12079001c3725a27159c598481bc00431040b5c37257c6bda36893171547,
0xec171e5311e0534398408e0c8ae2e1f9bf068298e5e80c81a001895c9e88e43706a4b8ad730d525,
0x8560e68962715a9671292ed3e0c9c21f90e49da31dd477bca10c8005ec3d494320018180a46815d4,
0x7150e6945e621d8121cd37a2b85210080bb5887e6fdc287d3e2e4776b8817b1108e4240900070dc9,
0x516871118c705e4208494403d000780c9115ed736f83200188631bf8407e0c8004c57c1e0325a19a,
0xc83d70c6f838618ac60415023342400168669c569448581348715a6b99f6e1ec294e213c1475d3e,
0x73168068000b8106645906a6922025090100012d1cc1060410001991641a9ae6c61a02091895ca39,
0x4e3f09400588080200017988631d86fe856e2140819f58a1f094000422f09000004029d807721c6,
0x24646815d456da00ec17849e8611196fdc10557392067094008098152c254386b0221c67ca57a014,
0x4b0296fdc1648275ccfe801256117686e381f44c5601700168669c5695cd6742d5c8240958652d81,
0xc8001798c621bf7622ba15b80803a6821f781476482d0014b606468160a751a00ed5b05d477a1e0,
0xb4326e1ec294271b9e87cd760501337a878fda31ad4749ca105c006803b7a12c0a5bf704275ce00,
0x9b19d8076d5c8724525a1a571424001316242570dc9855a2675c5091a96701761a0217e0e5c962,
0x5a1a271425002669a27105e7205c005f1784301d001dc104406e5bb8bc1d99a689c4109c81000001,
0xb568856250b0296fc17001c58719f0b400624d4a4d720edb88141404e3f1ad11631bf09c3c85629,
0x61a02604080b568856250b0296fc25000411002e6ec17971935c5944316f094857dd3f61a0260408,
0x7b43200189352930ea2b8a5a271568854af4446b8e8209181b12e136056254a1f5604f0b8007dd3f,
0x88052000f74492838c4800088554ee15844000a33a82f46d670bc00154983ea205f43d0015e30c87,
0x2a902110000c887334887b4f458c32001151102f148fd120551b1320bc002d071400f44c9ed5f563,
0x1a123a549684e0c8009c6720bc3230da123a54968440bc000c848110880f654691a73d03200061,
0x9a43d0c8445555121c12000d33b936110000c8480c800139364e8710f4000c915555ab644df77432,
0x11d6807dc380e15895060b0af6fdc20fd2561d707a8a149c4b751d89263a048110ce1f8f5e00be67,
0x689c50bc006182512d116305e6fe850b8007623a6206b44425001a00b93f09586809810214a0b55b,
0x2135894a5621f13c44000f2629320c9791d5b28959b6691f0f4004164d6c032000270f2158a568,
0x4c83213908120924b832001612a5ed1380040a4d679ab6c12b1200019165455f52c4ee2a52b0c832,
0x15848594b16f12b6343d0c800584a97d4560008b20cf214c004090862883775156c19e6ad2b12000,
0x895685a5c588da21200014d1516cd65ac485856756625141795a169716236883d000880c853454d6,
0x5f4cc76939aa550651a89344c67000d71c9264817562c84391d217c004dd3b530d71640045567,
0x57d03144004bc653748423126194004cc517b95c57d038857a19400164674bc651a913210934cc59,
0x3d1a2691c56d96807d85756154185156c54825585881200152529a358a031646517d33144767b95c,
0x9c6720bdbf7098c4446b8ea4b8fc200280b920440c83d4c850155ed3e8fd5797d42048240d08ae29,
0x8ea2c0824606c4b1101f001bb5c50c5be2d8b196378126e1ec8148560589352935c8138d82e52e67,
0x7c0007d3f199f76e1860fdc28083160615021680b41f00189352937886e1b5e36e109444366596f,
0x824606c4b60539110d404400751d88e80a044368e0110001f0dcd84b1b88ea150801b5a2130b562,
0xd000070349102f0022c8a16f0f9c34119a0b8006e1a0801707a5ea5c50c5be2d8b196378a149c11,
0x435005e5823a9d3144004e9511a46143cf7384510026999d321f0584344800168669c5411a25be29,
0x4e95134d8f3b9ab4c9dd6d979120009a44899d3216c581f1795b10074582120001466999d3216098,
0xbc3470e15688481448722cf243d8a5d1a46d811001151b0713c90f629746d9d16c0510005145448,
0x7c111b4426fd890e4387013f7ddfb619716f6027a59660570021115284b7623a088210ce1387e38,
0x41d715c1e90bc005bc5e89422001893518c6fde21b5b80e90c0d16f856240b0210018812dd807c00,
0x841682c8306fc2d63085084000482e044214fd866201f851620bd6f1782289d685c42d214120010c,
0x445bb5c1717a8de28422000224fd860860260421000d4631bf0c2150d03a0f1b8088006198808808,
0x140557b4fa5787a4212e2400a000300a1bf0a0004fc4b8e837099fb0bc000bd6f8b62c6582104527,
0x5c86ba4e4b8e9250824612c6e6041352c448fe3699e7106db802a7292028854340f1bf708320f532,
0x8d96870e941846443d022e8eb518110025c2f1a864d94048222c10c5bc218b62c045bb6582f624d4,
0x1906143d022e8eb518120006b8e820919819a54b2218618c08621d584e10060150c28609db85c82d,
0x8323a0c0310ddeb7a0360ea2b0440061825621d58521061015588309a63609db8221a00b6945a1c3,
0x6edaf669c343127855a271547670de285f67cc2704800631bf70573045075c81252d816124681423,
0x669c392d760d9bb49e15689a371547670703793e284be7cc21002468163a680371adeb439760d826,
0x51d5287d5b649e004e36a50641850f408603ad465e6171d4528ac8e6e06d088004450e5cdc0705af,
0x6fdf3465eb5d8225a1c5871340b5b8695ae1b5bb379251744f5153e2848244022001c3689c56a59c,
0x7000088280c1bf7ad1908800088270c5b88002d0d56870de804e36a50641850f408eb2e94608800,
0x856105a1c5871340b5b8695a26b86d7b0a51b8e25d81313cde8d9454f81c6519220a294400f2e1e4,
0x20886181c431045d9c0669c37ac6e5ce1568c296fe0009c30028005c8211ae3a92c2018d7384c22,
0x824606e135881e8e018755885607d13e1b04400664100741702a669a2714c67262411049819a54b,
0x6fe7d109b8044338e8170013151e915d992630b26fdf17d03b7703a09c2c8ac118e8330ddeb04800,
0x669c3689a37159c4599885412971955c5bb649e91002e5c0fc05d3f07d072bd6f8940a001767898c,
0x68dc3339b865968459c567c120000100803011b16ce769de7801db572016068246740a3fcf35f1af,
0x6113c070000c02c09db88903a06c004fd88755844f1a6049a06e085339bb5c417000ff3cd716edbd,
0x661c30c63a7f0110440064d89351e24256f8b5970401b0703c892290a9a2855c55a01b001b8819a0,
0x65cc06e41200017631bf7057306cf95c5766edbd100426e197658124593c6499f611e2716060cd68,
0x15c5a6055b8441b0001007417000115f01205da60401d048004f0576058456e1205c003e4ff5edc2,
0x5a03a7160d6881d001a665dbd4f0578b5716055b5be124257060dea030069201c00017699976e53c,
0x251c56a4702e280f9c35a0b358a076193f625e2078008b62c0340b751ea9180991c157942a89624,
0x6065f119d756e110741d001716ede932d704441f0013c15d8156e128441d5bd0c5c5bb6f5e910196,
0x2c0064c1b07010079a007d0c2156f624d48b62ca4d112181d4d40812dd452a3a02d5b0521102000,
0x61e628f44c06400702410e0267b22b0e81d000ff5c5bd7a5966491607000698ff5c41f6f592658ae,
0x9b101db5091a5671c50740084a11124a8065bf708fe7f43f11de79215a468a6752460a81d5cd3f,
0xc4438181801a480780004e4811c0c754fe03c4f8ed874fd585cdbe5883f80de65a19f7140f00001,
0x6f66060d5b8b4417716f0199245cfe11e48016110645a014007a81e7097b7f40f8480c01a4801800,
0x5804742c0b0003009c0b002128155b0aa198ac3001800970bc6a194048fc3d97002c1c4f05765db9,
0x648fc7c5f86118c339d575dbf6edec621561a1101880b770140ae05014000f00604c0b864458ee48,
0x6ce769de7801db572016068240281d0152d698733fcf35f0ae6bda370d315a176701c55057367db8,
0x3c000040200c046c5b39da779e0076d5c80581a0280577010105b9699974b40b0000100803011b1,
0x1287a1d05c7f8f75a410000dc2689b50cda63810001d58495b03dc5019341a00600168661c3869a2,
0x689c35896084d0603810220123709a26cf253cef038004b8561287a1d10d7f8b15a502048000412e,
0x139080240010c3ca15b9890268ea4b081730198405418446369200e56e110240d7e8060000f71534,
0x7d56b5a62340979034000252e0484a1e874220fa15409000dc248533c8094e985369432fc0900064,
0x8ea4b355d55ce143b00c87a3d648098ac0d3709214c903c908340f1415435a4747b4090012e12874,
0x19bf7098c7cc0970da27140f56e12844ec018005a1c5689ac1354156ca14d11049d621306221a4a,
0x2f1a806d94044080200099a714b67269873681b805e054c5891b5bb7b0a51b8e25d82b0a90c37972,
0x581a0900a0740502c084b4061cd81004000040200c046c5b39da779e0076d5c80581a0900a0165c,
0x40200c046c5b39da779e0076d5c8
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 691 74 0x1c0000000000036800000000016ff000000000007fe00000000000000400000000000000080000008000082002000000200000000000820020280003a000000b6004871e54ab0000000000000000000000000000000000500000100000000000000000000000000500000004000a3080c807080000000000000000000000000000000000020000084000002800000080000008000880008a0208000004d800e043938ac00080000000000000000000000000008801000008800800000008000180800080018800898003088c221103c20000000002248000000080826380400030002a22228e2c000000000000000c10a00000000000000014520000000000080250102020001000304934177776333300002082086c2222626000020820062e6e22220080002002555555d9100000000002400cf283e4b2482ddbfff822020000086c92432010080184102080103ececedceeeec00000000000100000000908000000000000000000000000000000000800020008000000020000000000000200000000000004204200118124901b23920024152535113513101110420010100001152420002000122020404112012004011111100116513c155d117d011754604c5d1560000d50e14655352524d5012000111121001fffe7f5fc7eff67c37fd0f
      ((0, Nat.shiftLeft 1 124) :: (0, Nat.shiftLeft 1 123) :: (Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 129, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x74572755d76e5d100001009c7a86a273dce6a1d5759837380000402711c7a86a273dd260db9755cf,
0x7860e5fc303d22a145d200125975ad758008017c97e06529a71312593da57480000402712a1a89cf,
0x528bc1460e14400425ea3f16d74841799e90cc347ac3f925617588b11e2304e4f694ef979a3608bc,
0x11dca88e305b41393da53bda384570044844a90c22c516094a4f4995e6642401c7ddd70028c3d099,
0x58dd740a0169def9756f6b6113bda375c00555d77be566093d5cd7977a6c5d81c7dd0c241d7001a7,
0x73052086698f8966a90d8d09fa940052a5f132a4001eb7be5d5bdad844ef68ea300041798330d1eb,
0x14df179c251a963795eb992498897a4fa9a13298969b64eea51083673234085aa8faa5001dc7843c,
0x34800791c87759eaa0004c93ca7a9fa9c0068c7f456a600102805a76911f41d6e93c13a90b56087b,
0x6f9bf4c6a9001ba6dcf0405c035931aa40034aa71f07e4bcfb420d6348001b4d24c52f630e01523d,
0xa0ea7aa8cb31a93a0c00aa96a5ad01aa8004c52f390c94baaa001665a52e81e8367a83002a9a9db1,
0xa9a115c1031313e5ea6414cfa6a8b18d036771e1838402050c14a711140b4ec621961e3e0d2aa6a8,
0x795e87ae220fc23a0cef401a35ba11921a42081072a06a3182a0c00695b69224c5b96da91ca6d5f1,
0x51d3ba6a98748008194a97ea46929a9324fa603f795e95b8c44013b6b6a40017c1ede7aac0058d61,
0xa669a748007495775e00a9555a917c729a769283aade73e9b51e5e57a5a2936115b970401036b4c4,
0xa4e7e660d2000c6a9d665a4a64ba83000cb31a9331800a5d40a669a50000615bb729d7001d2a5d40,
0x9224c7c611826345b80b0e9700e1cc0d9dc7850040e64838406d8d22053b876a9aa283aaaa759a07,
0x630e07b5fd42d98a9000aa283198637190e6050e0021b87d8c380548f6830017c2c5ca691b5689aa,
0x2a4a9eaaaa07c4bcfb420d6a9000a94c13250142d6a39131aa8004bd085aaa50010e599694c52f,
0x2d700d9dc785007c4406d83a4ee0b990620e1cc876a9a92acaa0c6a9d6629a93348001b47ea9eac,
0x82c380a9cc8d042a92a7319baab4006c56629a93a90003e8d281a5f691b5689aa9224c846345b96d,
0x3edc966aaf001b73c1c076a1f66aaf002acab6a86e9b1a9ead00248925a41aa06ab8005b6a67c43a,
0x579987b6b0001bea9db73c1017016a4c6af001be6fd316f800abea7439be6fd3143800abea81f283,
0x7b63d63ab30016a5ad01ac8004c54b578d03c2534cd9aac4001f0fb420b25a97e83931204da4b9fd,
0xa9cc14c628c234109dc7854a1021dab50eabeb24c6b1ac2a759ab33815e421fd5f8d2000f04057e,
0x5f2645ddca23da440e485b8d2000d2302ae5b96da9900729f1845a56d83a5c24c4ee0b9910302c38,
0x5b5a5926480ca4b5f25910433798d20015758de57a1eb8883f0d20008e660b4d2a629a4f94a5e9de,
0x7f55e889577aa595f2ad0017e61108ab8004050b5f9ed7f598ab400a6947a729da7000584d27a925,
0x7b43a66a135d400ab6079f998a4d0b10964579e57ae220fc3655e2542659162ad002ad591e50feae,
0xac0005f2ab729ea79ea5692b26d4794c64d3816e402af0014a4f606341734cdef79dee5d42d6d5e9,
0x422b26d54879d5c5ce62ac000795e90e83b312134ec38731ad0a1004956e55eb26924f5200b57a28,
0xab9b3701cc3ec420a1dc8d43c15264150001041c798340cdef959824f5735e66cac400ac03f30659,
0x2af4f60697c54a9eb015000591e57a03f59a59ab557ac9b5692224c64c08d5e6fdc202d4b534ef,
0x5d400795e96b4c44eead000ef400d78d400a9d48572625cd7579c7a6d5e57a64d3116e4ed006b575,
0x8d5a55d57caadca79cfa6d47968aad936115b97040c540013d81a5f5d562ab5b56d9e74ed6d6b648,
0x1278d5270017caadca7a9e73e9a46d479688d6936114c56e5c23540ead5d400150f04056a4c526,
0x61d8e8f5ed002afac1484d93f61d8e7b5ed000d0255d04cd0b668da86ab00009e6fe340d9dcaa2af,
0x5d54a4f60697d27696ad0fdb69664c4ed576d40b6b5e87ade78c2b31882d5b573922627b53187dda,
0x1753593d818ee3e957704df77cdd4321f671ddab9c666139639928c6b4001de780ae87c003c101,
0x7a9e7691b51e64dad400ad0fb72d7e625ca7a9e7704df6d5e9774fa0e9de5e1b2731e2109dc6797e,
0x5f800612b6ad80049659ab43fadc00691c137ddd3e97b61e0b79ca76d46e7326293422ad8005f1ca,
0xdc67f598ad8004c5da5f9214216ead53d81a5fadd57691c137e4f3e80b68a30ad9cb7198e661f6,
0x779ad7a1eb9b19c0b4627768315000630e072cef401c05bab6ad65fae0003ed08726b4ad000630e4,
0x17175000547b57eae0fb422355d5a57093d81a5f725dfad2b7ab52f55c3f6d5b6931e74ec0b5cd79,
0xa159c76dde780b70e9e60f2a80b01e926250c57e00235ab5b56d9e74ed6d6b5eb88a48ab2af52ea7,
0x7a5b579d7c4f5755f9750003a0edde84d9c0e1cc77442784b77b4000fdb5931e702d6d5ce3063a77,
0x6cd75001baa9dae6c5ebad0005f2b579d6e6d500ab6af0025fad56ea990384570a0c00ad9c977ded,
0x639c67d9985d4007ae5d88dad0a011730ef402706cc941021eae0005d5531faac552236d828730ef,
0xe83b402135b8387324d109dc0883998ab90003f6d64c79c0b5ce3098805845705d6b8ab1dd72187,
0x2d738c262016115c2b8ab1dd722ba61d53ad98686575001c66619e771f61083664a25ae8007a6ad,
0x865ed5f9e6ac02d5f800ad1755d4005f2af7aaaf001ca8197c81800692af5293dae43f6d575931e7,
0x94d333f99a36a0b0e97a79a1a0b57e001755f975001ba6c6a762000775c8ae98754d4bad986621df,
0x3fa772a88861e0b94df60e97a799980b4a286a36369ed4012925219001b66b53b7b40054d4b3415c,
0x57a228a164182a715000864f38d95352cd066253864005a9673fa772218794df6662360017e5a967,
0xa62b1802661528381aaf5293dadd57692b90fdb5931e702d738c262016115c2b8ab1885d6195ad4b,
0x7c6660b43a84c2a0e1cc8d042a90c6a9d750007b14de77c5637944188a6608c3a990d20015534a9c,
0xab188aa236002a379dee0d1b51cde999a4d82c387304209c227726e0e619001e57a1eb6d434ab188,
0x4818a7d9fd5698a00236439276faa8ab9c572dc6ae98e66139438006ddbea9dbe000f04052749c00,
0xa838730628d0420a1dc7842b27e6e3e0928f90e5d58aaccf04057e3a56257136150005ad5e6f931,
0x2e30016115c16f3494a4f69aa621958de57a1eb88a480fdb50d20008df199a5f0b43a312139913b,
0x7a4330d1eb926235869ca61ed3bda3844840468b150008020634800150fc40a0147d0755da45ba4f,
0x77a1f5e5f94380011e30015f79c591061e1a48b63a40075dd27cdf85005469c4772a015b4d2105e6,
0xd1e66f8008ea400a1cc6adb34ed8a001093b991636315f8008c62c634c84550d68d70845750019b,
0x14ddc786721018f4a9d29909909dcc4f935895b31961e7f4005e83c7313e6cc934ee396add200041,
0x63451101557f67d144003f10255d8f5be1168cef695ed7a1eb0d200930e90d0006d8c151a06000bb,
0x838b13d1fd3a400105be799eb88c337b428732513bd00895b368d3b845ab27d70210118a90a87902,
0x969b32853babc008646c7713d6768b00211839702c51187c0068ce9845703a4001083689619000bc,
0x10835895910790c9c98fac40077292676b0001fc7e5917d28b7ae23944260a1e67a5cc0c8337b4ef,
0x6f9e694433ae00011eaf5b649ac5dc786b66753d5f2001043379ab600109431637a0b60ce92ad800,
0x9e80b0f1cc89c21aec004a97025a11a32a61aa49aec00ac619946b10016d5f2494f6b1ac2b900041,
0x2c63155d25695ed922a62060eaf000795e958c26095253b97e8fda5ab5ad63535aed8f9c81a14e4c,
0xac5dc6753daec3faf0ee454fa55d6368c531aa228464908d705ba6440d005e9a54fa4c132b60018d,
0x12720724c0fe2c109dc7859d2d13d2d000a2eaf7ad6158cfcabc0055561adab8802b97f1f9645f7,
0x731eb66e23099e97b4ef401a36ccdb845700461e9f440ae4003f10255d8f21231845a3014ef6964f,
0x968d53d1d214e6c991742653eaf4007ae237b428730ef402106ccdb5c21eaec004f59d771e010a19,
0xafc0503a27aec008460e5c0b13e0f439abf001a38460e5c0b13d0e614d0d879d209e64af8003bd00,
0x9825af43c732100857089d8d3d0e63e10d749d20027a99053af4000febb6fa00af5a56da4c04ebe,
0x1413eb000010425802bd5e83c7313e6cebe87850abc0011c8babcb4556b92f1dc7859d100b6aede9,
0x354267a5007b6be001dc7859d102af7a6c1732256cd3b87ac0afabb8001dabc0009c3caf6c100065,
0x1a384570af9dc786af6744063ec173272895b3070538013b878fa2c6c083aaf000bb865eb3ea3a,
0x920f8871702c42f8463903abb0001c14e003e8b16361c8c41a9300b04e27038217a60e6dac04eebe,
0x102c173225afa7263c1bb09e97b5eb6fa00aeebb000260863e89d8db08000fded6dabb9313b206c0,
0x9c98f06ec27a43f7b64c92013206bf0140e89ebb002af3bda5aee197ae3a7b5e909aaf001dc7859d,
0x896af002af586b8ac600771e167440b05cc896bb68db38453b5c21e39ac03ea0e2c6af000ef696be,
0x3f10241d0e398de4f4ef2eddc785a3b05cc102116ce1e5c1d200155abd3dae59d7701d80042ac431,
0x47d074556e438bb771e168ec173040846256cd704ee1e27ca4924b4001857d5fc7e5917d1f774aaf,
0x601e9c834000b47e5825fde141c420d1e98b0418001e062722d0000fc340d000645f47de312d18d,
0x878402d0007e50c5cd7663e6a2d0003f10255d8f2d13d4399b779e041c3c675f90d1e98b041802b0,
0x13d2d191675f7771e0865eb10ab17319b8943180041075e988ded3bd0068db38453b5c01127e7d,
0x6f81c7a58d88e720fe310564b840077d40010ab12ecbc865eb894fa0c600634417a6317b5574950e,
0x1a36ce114ed7087ac0838b13d1fd7f4007aded3bd2562957636319a8005fd6d5f182800f41041d,
0xb0a0055c1b7f5259c9a5af9fd0003f9a9be801fd3bd15695b6634b19313b8700b04ec089e0e03a1c,
0x145e9144007f58f9c81c14e003e98d2c63155d25696be68db38460e4ed70b021e7f400871e98b041,
0x439dc7859db05cc102257d5fc7f4472d88b84170146003a61f3bd111fda56364f04c0e89c5100041,
0x998b40016d5be4f8440b0163014400749400d155ad8b4145f94317c8018f9c67207034001917d1f7,
0x1440076dde780400f1cc2d1e98b03a99ac202c0d93e105b97040103ab4b40003f6d64c9140b0eac2,
0x3a4007f6c27a561af0e900109431576918f9c67207200144b466d3d14cfa6898d2c6318c01e0360e,
0x819fd000f04052635926000e0708fb7261b669d2001314bce044400732253a6660e1e96d93b87ac0,
0x55d256964f02ce90f43c4991186e4d0883998a1b001b67f5d27699f685a0519e26de1b002a5560e0,
0x9362c0883998975002ad6b52a4ed705d61155da23b9750018f9c8533e9a2634b18460e8c6095c081,
0x68d6e55e118c570634f414e1c732256cd3b878a427e4987c0009c3c9921c001e55d5004956e55da4,
0x81d0b9f99870800abd31458e0708da420b281e939f9982c800ac8df704fb422a82caaf000ef40125,
0x2c8003d1153b9a355e118c5704aa1eb00658393e130b23c2b370931acaa8761b4639462c800700da,
0x2c83d0f21c84c533e98d8c557499fd749117699f818fb420d62c800732252c9a22c6118260e5c0e9,
0x10ab1894312c8006753d439e1100b22c800105beae1e99a9613a4008021b5d43f87da56da4c4ec0b,
0x771e1674404f57c7d6008701c2c80010ab1865eb89431800417a43f7b64b495a43a4003a6002c9dc,
0x945c2000a427e49290000f21c7785366d3d5d400105be7a5eb9a9634380055451645f47dcb25b4e9,
0x5d5dc760007d1f78c58d01515845705bd0e801c2109757710e001cc895b34eca487840786190d431,
0x7b6453bd6f68e1181800078189c9fd0020092c417a43f7d400771e00799b9c93d060b592dda00042,
0x8453b5c1ab878a48d23c58e1b0019b778b41ce6d9143a2d0005fd3d66d7977a07000416f9e97adb5,
0x87c005acdf704dd77cdf001cc2d13d1ee4586d156898d8c00b035f3838210fa2191c2f2d00068db3,
0xb45d43c7e1de66d3d2d45399025799e908e227b4ef49e5a131352864937d31480d73a8fba9cc1,
0xd1bb69d402c8fc4090747d576918f5ba4f43991769f57f5e11020787dbe819eb5d5f858c138e8b2,
0x4aa511148f0ca6c9317469500238005f9256948e9c98f0652a93045238006fab87ad6158cfc43800,
0x55d63795eb8886c08e6414d073e97c636318a5916a9f923800424fc645f755561ac5e1238b61b1eb,
0x889638ea3bab1888daa4a9ccba4e80580b4001551445100297a60cca6a9c4f94a5e9de5dd0e8008e,
0x4f4510016e70975001917f5dc784401450747e075ba4f2d03c5d5de7e19b04d3d14e64095e67a423,
0x1d1d80016b579482d00063cb47d231635153e9a3762118b1705d50047ded7ad55146197727267453,
0x771e108ea867440a913d87aa714c65992684f84c8195e571d8760004da7e56a06000fe2215a4ce85,
0x634f4455a3845704a9d8109dc6761c4f453144007322c895756cc3f4013b931ed7a1eb88aac62219,
0x763088d8d04df8628285bd7543191144007cdf704d918e90c5bdd8002001450c409917d1f755631,
0x4f61e2c6c0839d8000416f9e97aded6280055da4144416f90e7a5eb7b4ef401a35ba1193df55c1d8,
0x1ed6d9eb4ee19771e1674404f61e2c6c083a060027263d2aab5ed6d9eb4ee19771e18719d10225,
0xa4cf3890881bd3387c007b5adab535434508180073225819e5ab5ad435034d56e140e99360e0f8e9,
0x5613f7d9365e0a2589040d00087e340aa669a9233f96a87c005995a581369a800a92c0a9cf832dab,
0x62a007601a9300b3a4420a1dc88d9d8d83c77aac6213d82d7c2c63f83881819e57a2486d93b87d5e,
0x3d05566d3d14400755835c9d41508e0d0b26eda750051424fc3b97e495917d1f75558d689a584570,
0x929a4585eaad5764f48e000516653d9e8556890755671076005f0b18ea0e58d614264a20454000fa,
0x6916e940a2000d223980289a458e505b63a79db823800425ea5f13d978760fe60288004192c5ba50,
0x5b5ef79db82c8001082809ddc786238703c0f5de06c4684c5475ca2556710760023854000fc8051d,
0x6d1bf519d963a1f000b71a468412060007e6eaa87600042cfe2815e001645aea7520603a40069250,
0x4fd5e1a6b5002318c01f075e19c41babc00430f41204384a7e001dd7219e719e262d7b61d3061c00,
0x4e13d88c7d276613c89a7cda305e0dae400100b78421777c8aad8006fe1f6e946764f36619267a25,
0x700c7debc001a310d13aec001a47e5790b3fa25ae5063a94676592ae4005c27ead9db785775d81f,
0x1ae87cf0b1000775c8afdcb3ed7bb0c006399a8299c789df6617b7dabf001702092caf80005264,
0x6240000dc9610030018eafd39b1c00a9c7c3edc977d8e1e13683598605c6b1800b12a76d1b73c2c5,
0x31929d9f64e57bb2400b16c3b186900d89662c772cfb612c8001c678984605088358905df74b848,
0x2d9184b93d29c639d6cb000031faa7ae469b25c678981834177de7e120dd4baca00198ada0d05df7,
0x5ed7876e0a619f79c41fb2d9088ea74d8605e0000741c05e239ca14641869d946181860027e120dd,
0x649f78941757a141a578002ca775c8afd786619e7819c77c8a5ee147d8177dd925e000719e2790f3,
0x792a76d1b73c186001645890179000ad1baa9d66588fe61800b2178ad1ba70ea7519d987e9f3ce9e,
0x3a400a9c605213659ecd0001d06df77841fb3000ac9e4a9d4857101420c1b2c000700c7deca00186,
0x55d632c9ca3496d5c441ae1e67a6500ce56abebbafa12052bc5e2ca9ca68b2ecc88ce9b3566588fe,
0x2cbb35645995eb3800792a7b2d01420c1b2c005716a522cb002003497c9643f0ca60959b85e000,
0x1017f4b17084014af2ca12268896c03c9a36ae2ab3ac8762a7ad6b4aa0b7ad9e23a400ad6b9aa2b5,
0x804a258d717bde76e0e9001553a5097a9225b571929615e0412e9e67a4330fe56978552f1dc78623,
0x611a065914b1ec800170209069416eae4005c44620cc09ca509156e0108941a125c2b5001d73a4fc,
0x451a0b3c001fac8b20001002476e23146ce001db7817f61d3d61c0068ebb3d4e1b240000ec9719e2,
0x7f431896c8000417a6b541ec984814af2ca9a6ceb21dd722bfb3d7b1d1c66788a78217672bf001df,
0x6ec3fad64c0ea660844c09a3e528b6afc0041ed05b906474e1b44009424a692c8784b64f6b0b4000,
0x771e1aa1d82deb678ab60018dafe00b4571118839ca500596e0120d418fd849800508901a647e62c,
0x7a62a0fdab3c89f2f658b4c001001b8422a5c1ab3d6d2002b10c6bf000fc4095763eb9afe318c01f,
0x878bbafcba100249f66f6ec92528bb00212841a3101e13cabf27cbd962d4002d2786b1afe001041d,
0xafddc786a8674032dde26619e685499f400106b84381d05de988c3fb51703d50668dab27e0e8e50a,
0xb51fdafe25b5400771e1aa0b600cb74f5e266d9e78ed40017111a7263d0c644897de25b4d8d2ee00,
0x526d80018f9ca710281cb5a316440c079e142440ae610b5c000201a932d6000f43e98f9ca7107200,
0x636d7431917de25b62bfac6001041d7a62a0fdab3c89f2f6589f400771e1aa19d00cb778998679a1,
0x8941757a141a55e002d7554fc55eb98c6306481f074577850b4cc4018e179b59cad800ad9559f6d5,
0x6619289614771e1678405253f674b742617ae54900035b225185000106b879ab687d103cda3649f7,
0xad80002ad65780063d5e801493ce1f6b2d78aa2155457650fcb454b55d711ee31551916edf952400,
0x7272641128a9ab6b110448006361f4491200200afde1102b6642721195e3d231636c80021788170,
0x22ab4dab3c8f5141385dc65781490027dad1ba70ea776546a7d9fa794943102645f755625b201d,
0x60210226c03d0f2635ab8c62a5781b9c8bb001068796e27e4a524000741c9c949634f45c4892ecbb,
0x5454834ec8001e278d9e78c001410a3c8936ae219f40043102645f7556252ee00afddc7844052570,
0x881bf740006d1b73c1b4002d371581741a66f4f0765b46f40068196545486fed3002a800de368196,
0xf93d8af229332bc001bc5a4fed6001e4a9ed5169484d967790003ecf0306d500112b21bd6d2a7,
0x68dab8322174186792d92bea7591663f9d00007eb58af52e052bc005895c55936b64006819652d4b,
0x500c01a6999250929a420e8a7e5855fd1d4f69266c41075e67a5f39b67d4e14a1897d6010a3d4b0,
0x41ae1e6589663fada002719c81c07a00896bfafc00b5d553f15758eb98c6306441f771e110210,
0x992b50e82199929001464a69f19a9e4cc6600191426b98400c9c95501ad194083b7000851fd896db,
0x60210b00143c9ab4a5559c8460295e3ea2c2d83f4f6b09319d691094a4003f2d155d635c4468b239,
0xa7d12b36238b4552494ab0000405b4b66c3a7c00b6912b0ec4a7800802db771e1102dc7de2552570,
0x42440ae610b4400052caaf2729a5553f2b9ad4fab3ac9524e144d1d6ad6e27e50429a42ea8aa7aa7,
0x6718e789982813628000526105c2bf00040091e1afe14b666f8500044adab36dd0001d7dd9107de1,
0xb75ba44d1db66236ac1f144557722d828af2497d52851002c0b4623b74f0406bf1021476ec5775c8,
0xb6ad9a9d011f8a0000a089591426b9ad4fab2612052caaf2729a69e55406a9e506928a7e69f61512,
0x528a000191426b9ad4fab2612052caaf27255406941a4a28a044ac53c101b18031a6c742c9525400,
0x77ec7658950005125451001f7894170741c88e72554fcae6b53eac984a0d050402da695249838580,
0x2bc00256d95916b47aa71f09500112b14032548a68196b1e9472d8425400789df85c8a228001f2d5,
0x64509ae6b53eac984814b2abc9a672b395501a506928a144952bd12b16c314400b65645ad1ea9cc1,
0x6719a828a000200b4095001344dd40a64d1a693815000151cc3a4bb63dd063529106b8439e67a4a0,
0x690fab2495105e9282a76b9c8774bb7899e7827b66c950019c76e632d94b2ec006dcc1721dd77ecf,
0x9fc5528000634955b8fd2809500200b6edc784403a400104ba7a43f962db772a8ad2c52800094083,
0x7759e2ede22ec007827b66d29002c56e9c3a9d467661f648f344800b5e30556d107c069408369107,
0x77ecf421a035d304dc00448bb00d341f07e77ecf421a035d302ec00a9c6942cfe648ea51934001c8,
0x61513475292ec95472c5ad095000034dea71a51c3759f411463a91c0011c4b8ea64946470001f07e,
0x7129001b76baa72ec006450943157ae58f3a441ae1e67a4a0636b53eac98480c9c95501a50691fe,
0x72dfb05e098359a2da774f573624003a86896068001ca7a8b252c003f201289b55c5e7500009c672,
0x3189610685198e649903e4d3000d31a06800104640b7a160d610177ed84001896494634c6842184,
0x172331a0001a4d31f07e77d08374684c068002308a9576ad09488f51209ab49db4e17761000aee12,
0x4c000106b8439e67a4330fcbb00d4055529b304488d4b5c656612bb8484842468a9c7eb558e4d994,
0x5b5f17a9b56b8003f14058dd0000d2584b252e595f1ae0007eb56ae639f66505c8cd890001b07de1,
0x6b9ae0002109a238b41f4c1e16ac403d5708400c122724255501a01941a4850007a43f740d26ba4a,
0x679e2001705bd2c34c0055ebe9f8684480334c7c1fad51e1df63a0d6063d1a000a9cd31a4d300200,
0x448bb1a000721dd789db779e01005261ea88793d3d506524bd5cdab8b94a9889261c006717678a7b,
0x25400255d7851e67a43f741556bab8438334a54b4c1715b62395a50612bb34e7e84848424b21a187,
0x88d84b36bb792cb84a33030239a1dd00164b6987000e975e146b8e9000e963ce900041ae1e67a586,
0x941a487e23b35e478a332d0a00001f1567f87c00791018ced908e8a7880075d4052d555c56f4a530,
0x6b9294393052e235c58434e7e1a0003a441ae10e7a5877759163d094a557ae4a0556b541ec984806,
0x5d93d2d000431026455575d4b4a5714c12c95a235dcca4e261268a0001cc1a0a0431026455575e14,
0x41439e67a433280b43a59166d097e53d690b69423a5b9063f577269382800075d4052ce90017f,
0x144002d18475dae729ea099638e9e76e1840019166d097e53d58da42da508e96e418fd5dc9a4e184,
0x5b561928680013b6c1eb6b454145f47e068109dc7843c778a08018443102645d76b82509a6423846,
0x9913d190a0001a26aa128d00c0d9dc9902e280005c4a25f13d5297676d7d60106238007ad637a8fc,
0x41d1b118457ce640983a6123e085cc1083c77184001a26aa128d0060d9dc9ac2b61000280fa1186a,
0x7a9af55d63ae5a4796229403f6d4235ba4c7c5847d1f78c405028458491b03d559a00a000a095561,
0x5fdae0019d4f6c16b9553f107ae489841ae00272b5c46634fa6b8001b28b6be92238001a1b0239ca,
0x78440239ae774469c9553f163691e59403f5ba4c46c452380041cfa5558d9ca31579dd001ae7e692,
0x8d846bd1b238007e6925fd84001a46d6509316e419804f94a5ddde5fc3c6124546c007d1f7865dc,
0x7ad63424fc645f7555619cab1771e11199d7753d2d80a001b0239917f5dc7850955d63ae5e58883f,
0x3b97e634b1689aa57a218920e050819a2470811b0024a9456e2046a418f45c07f8488e0000a63c8e,
0x46c003f9235a8a30008928e10955705b8f591da30fa0e2240046d57692319418d5b8f49546a1a800,
0x5611b48d2b7da765eca30015c412026592b001399dd5c48c006dda64c9695512b62df29199667939,
0x85d32641ac4e4fb72d7b48c006e9b170d324f15133523002a8b6003ab9e3ae9906593946c009a8a3,
0xb8201e6558857428d1b48d2b499ba6c5c34c93c550cd0b8006dda674e176592b00123499b4699d3,
0x239b0a2c6a7f2c173225224f44b1dd635706001b8c6104fac2799e955d5e050815dddea326894247,
0x281f784a310140a001ea3b97134d7c6892c52a12601e1122191a800645f47deb1771e1674404f57c,
0xa5e983329aa710e8000a43102555610b868349b06bc6a55d63691e588a500fc235b8819310695570,
0x700fb72d8c2240068c434546a001b96c13b14400a60cca70340016558de80b8000d1b96a1d45c851,
0x248228b88e0003e086098b8372526228000311034356e321cc9343e16e0998837238003bd2770531,
0x4e14a5e97caaebd82de73d0a71ca6b280002393b6b4ef401ab5ba4f9344c434a4281cc109dc0e662,
0x9213b27e340bc29824a3001e57a42509a282808e0428caacc34f5e75cd799ae6c82ca8240f728000,
0xaae0b79cf46d47929e7a0942388a287b4134024e5b91b000a72a26b29c009304c40d0d9696e7b5b6,
0x8251b0004c2664c69123a32ab3013d79d735e66b82e642a0903dd2b000110422848c004e14a5e97c,
0x6908e4d54a6b57c401e75b879934790003f46d2b40d0d9696e695ed6d9e828e484ee6b27e340bc2a,
0x4e1ad5e9de3bd005dda35d2111e60b9ad8535438731e73d0f731d5400191634f75440046de57a4a0,
0x56000795e909554560433d0f7aacc32413d79e645e554002115c079239856ed2379e8c30d5800135,
0x82ca79e823889ed3bd003551b0012b96903435a536ca37fa622512b001a310cef3d1a537a4c1a887,
0x930a7694f4968e34ac0055e300b834145d560d72751515503f562115c11b615bb79cc03d12b4e17a,
0x578007b1f03155c001544f54a29d854acf479c3f7a4c3560005f1ec79c7d55000615ec79c7d21d3d,
0x21e4f5f8000d86577036001651b1e6096c2af6246a97b001587b06c4f54a344cc4d558001855f14a,
0x57958645513de30664074f57b0d1355f9bbaf4257a43f08e4c21c138fd580012d0da426b5004956e,
0x3bd008c16e546490ca5a5f8ee494d85ec001b1a797a8c38d7e0008e0fded9325a1317b0013e5ea0b,
0x9325e6958c001857b1e721cc57a43f4ae4c82da51ccef400f43552b00165585e67a0255eda501d23,
0x8257a0e9e67a42d0b1b686a494ec9227c2f8b82c001a501e5e4943f69ca0280007b1e721cc57a43f,
0x89d0382e629ac925e83a79a1a0b4a0001544f52b6316d5ce629aca093c87130ee49503434a72520b,
0x9304c9690d4ac2c001e57a48e238000fded6da4c9093b131035b8a44ac005b57c93d3d04c4c29d73,
0x3b8f721d9193e4c5b43f7a55c0b0001fc8093c8e002115c158a6a985ec2c645513de3001ca02383f,
0x5b506955700ca4c218f41fe121200c9a00f7f9af6a9ec546c2890a0001835c9d46a02c68cef6948e,
0xb0005f50695170601e1834427303e5600068c4343d2b0023089c08085cc990420f1dc020009416e,
0x1b1ec2800046c2c755b96a1b0145d4a60cc0d29a59561799e809426281a5021514ad585295e1b1ec,
0x33034a69655842e799e8098a05f55841a5568d8078432108bd730f2085a589e4caec86280005295e,
0x12b7a43f3024c3e8875ec00314c33e92b000ee21e4f9316d0fde95711b001d56e5a86c05175298,
0x77a645d8903dca0001559c5300b18f110a05c9d4845a868cef6948e46c2e5ede76156d4564f21c2c,
0x7326e0dcb5001a33bca041cde4551f2016e93ca00004769c878c203930432d43f7a57b4f42579d79,
0x27a8f480d936400b65014816b63000621b4a9dbf6b11745c005b166581485b0007964d6b53b16cc8,
0x9b8a4252346ac2f8760e0840d89d1736636b656c4128f8099c2d400632a800eb3ab989719cba9d9e,
0x968ef0fe4d0e66e251892d4000dc39730390005b2493b291ab8b989000b50fdb67b5e828d3b9226b,
0x8dad95b104a3e02670a300025098c379d856091f4f54a5b97977a4f9920b1301e771e12a10d100b5,
0x5b979778a31320b4365a2a1b67b66b4ee2292018771e129023102349b9ab0bc94875178380d8c0d9,
0x5bd1f4f54a3dd6e5e49093e64130257a43f08e5a889ed28c002d5e67a43f3024c79d856091f4f54a
]

private def ch_3_1 : List Nat := [
0x11c878c24f5458f212718440428c00282115c0a321e4f9316e0fd0040ead2800041ca35ede761582,
0x7b53b889ab08e342921e4343c24e645285345c00795e9ab5ad085cc4353b320d9001a3201152d400,
0x2d6115c1176363007c0d8397b7b6488a42f2d4009362b0f97b000f74558f5bdfd769e18f840365b6,
0x7fa3b2912d45d27790bb37ea84c520ab8d772ce8002ac62236a916ca9e9332d17000de47d6e93c13,
0x3025a130e851d3e529ab5e974608539b264061dc7842508de6102288ca222840d9260e05a2486c27,
0x93e1104d703a1e9095175458d63d6f8f9da085cc0f1de9919b14d3d280008c17b07c0d839170003f,
0x15179d856093d529799901e2427f4b4502520e9d01648e714c0e8000a0644a341cb5400ef5b9a3,
0x664534f58c001824f54a5e49924e64898900428d4b6742517b001e9094c33a22b6cc214ee216ad47,
0x38d7b544e879c996094a280008c01f771e11017b79d913ddfe6983c09d8c5ec007321b6980082e64,
0xfe5a38e5e6087d79d47001570b834145d560d72750a0695a4400ef5b9a3845702090551c3f3025a,
0x845702112341551a257b0d14751c005946c7982530d7b0fd5c96d8552a6016d7b0025a5f97b00147,
0x930420fe44571915ec006954775451a60cc0d29a4646c5297d51c0060d72751a811da7400ef8c1a3,
0x77a645d890468f15c043844a3001d56a05175250a60cc0d16ea69651b1e64191d528c35c486601e1,
0x420f1dc0f00080d5c5e51a001475ed72750a311da721e038c24f9316e0fde90955c615824f579,
0x9316e0fc1a7a500094269917a4fa9aa62ad40d708443c7302189c43010f19c591065e1468584f419,
0x871cc8f1b32913b468001603f968e3979821b07d79c58001e90955c615829793d0691a990580024f,
0x6653db05cc1b1b30d21e468190020b8243c7303e93826086275f8006093d6657982d470006c1f453,
0x5f419001835c9d46a04769c87065a5400ef5b9a38457001c847f5dc7850510058645513c5477f97e,
0x1913c63b6661c7320c8f0be1d4ff0b0006fa000b0a03fca3065d55ec516969833034a69191b14a,
0x16e5f6009424a104ba799e96964e429650fcbd771e10d1804ecf527da30b1e795c73554709b02c,
0x9c6234c0a0001e77b0c57a4e50fe5e160000b106601db7857707e23099e67a5650d1387b49a3f42c,
0x39464000344edad3f458644f1281bb360e57f8f28e828269385ddde780731963c28c004654a5549a,
0x968e552928140a30010628d657982509a6488cac0f06473130944219b669586325dcff4f8963f519,
0x84cac00165585e63fc410942630e6488c3c7301f4c1dc784219a4ae1022d8c8103c644841aa0fdfe,
0x9903f978e73c5fe1b9cc09d19001913c5992b0ae27d283c90a361190023b8f042871dc2b8001cc75,
0x465ef8e8ee3fd91634265564e9c5308a9ab3c89f2ba3b2f9cc0a02c0011979c58314736e0ac7a50a,
0x3146466e037c1bb0fd1d5b97d9425e694a3001de9b43a19000219711182c1916e9424a694a30d13b,
0x2f905308e18414a9f57b00128428e5468002ba3c079dc0f03d84d190004109a0088d309c5553fd05,
0x39e033c55529e138303c730802fa4e16000644f16658d4689f8ed191d6138303c731a3200f593970,
0x1207684076001063f58076de15dc1f4e2232697b000583f4a0394580016e9297b79c58979b81d50a,
0x68c76414f44b0d5160001d9e76459b77a3c0f076001b81d60c1da03645993c4760015529e713c444,
0x269385dc657817e0016e27e4a27c002f58078476000585ed6e5f600928ba4289f2f5dc78440600f5,
0x7be3a3b8ff64599635559c5308a9ab3c8f55c17e8ed1927428731382f9778287f2024e1600027cfd,
0x9794a6458d63c9a4a22a4b25a250980c28d825a228c003f57b280a0000a3799e95943f0d13b7b458,
0x2d0003b8ff5556d5ce7129e4a98930586230d026799e90fca028d7d800ba0cd0a9587663d2c46400,
0x20009783f7a6603158c0017d800412e9e94283f2f476784f54b1a32d212828483c5992a2579d573,
0x4c0a388c080017663ddb77a0a98c400f1a368a103d4502621f88dae00025098084c2711915566d05,
0x200046408474a05b43492961020005ba502d14a631913c5286658d021e67a43f6b905555739c662,
0x3c8f55f8a3002cd61ca0002a8228b7160004c0559c4ff5542c0013d0b058614d3021a59416e5b51d,
0x526803e4a938808302a0a67503c001f5e76451a5fa3b8f0282d0005c4461ede7644f12b98d8a9ab,
0x3c003b9ef634b4000b43b8ff7bd8d555918aa716acf25fa3b27428731388f17776de02fad22c00c,
0x27498a3519000b98017c4151d2d9e15f4189689a4e17418a6b2d00003cf56ae2a2d07d79d91634f1,
0x62c00306d54209e27800a9cc1171c977d366405c0009d2628d6b8000a8299ad1a001db8357768938,
0x17000a9c9e6fdacad11044000228b762dc82780049acb2ec5c2788a62dc800c5c00190659f65198b,
0x2000b54c14212f358d6000a0441ba1807e7214c78ce244000a3633170a0441ba1807e7214c78ce2,
0x6ae584644046a09861a2201775d1de7824e9883c73020b49ae17014a311049acb2ecd62298b72003,
0x88c26799e95943f0d13b7b4a303d8534cb43b8ff5557c5b6009c64a0ccb3959916358f4a22a4b076,
0x9c6304c08a001ef03d715ee565f6000cc0f0018f5445c001ef5c507958338025a5789a03c000202c,
0x99e67a43f03d912288620d71118c09424c2b96e2e17e5ecfd3c89a6ad4a900d828c0041cfa5558d,
0x3854a4756e941a480d9166dde9fc3c84050050f2a29ab24a2d1400028e238e9305c67141d5528c00,
0x4c055771e19c53d101805545020d7111a5001a100f03d77a6484c257a4c079d9166d993dc0600105,
0x5dddb600860009a2750a274004e14a5dddb2d8860008620e509316e2e17b3f49a3954a1400088c1f,
0x8b8922600064486556714c05c8c086001053858f4756e941a421898276637f99b2d13d218004e086,
0x428fd1d97e5ba5a9424a2e5a44f603556af261fe120db84abb2b40061573aee629acad830a746913,
0xf1cc840482b9e76e04380e30555309c406001852d14a2b8001f53d528e13dc431ba0a10c002689d,
0x83043001559ac6242a5a27cb9528e73564110c005c0a301826799e90fc50218ad4e17776dde10180,
0xae448848860019166641140002b84341603ae59163e127f80c0a01473269091498f2411f53d1d46e,
0x404ad001559c6af28ecbb16c300ec61a5e3641fb604a3000a076058ad11228c0014203554a73d241,
0x84a0f5d9de1227f28e0363e7198cad281d8b51c3881d9b4c43000adb21b46f6a7881bf2b400b64af,
0x80d9163dfe614b49f27f7f4a0001385d0435f600994b92e93d4289f2f5dc784b01020c2198534d2c,
0x7a43f10c9a2750a27e2e248a0556714c230170754f4b91f60079d7c10c002608679e0c1d47500105,
0x1920a98de67a43c0514987a8a140946154a2b475b51d870e20766d310c005b2d92bcfe1d400099e6,
0x22a56554329c53088c2603de60180010e2307d30155dc786714f4405550580eb96459b77a1283e1f,
0x79c0f00256758338007902000755b96a1d4021570b8344edad018f5419a36ad6e9424a6908310d07,
0x93a115c00748c448c1513d0d5021a7a300f528b91f60079d7c020002650a9689b2e5894f6625cc70,
0x10c00021074144721223844267a5a37b4ef02000556714c22309813799e95943f7b5003bd6e68e4f,
0x6098c1b80079e391f53d978ac38c6e7310a0a189190004ed3516c50001915468d8a828731ab6cd3b,
0x810e808c998cd0a2505b001385ea0b1c1e71f4c04f54a38ceb428f139875001856094a1c00019185,
0x69c8788c26799e95943f7b5003bd6e68e4f93a115c0112128910c506ae2a1d45b2486e55cc079d82,
0xa9e06aa0bb6a5bfada534cd9c1e40009813045e993cc069204a2492884e808c998cd0a2506e00047,
0xb5953520f6341339499c2600042d243f8dc25000aa00321aae71992661f622800819d8a9c86001d8,
0x72d92651f6224006924b05a246cc981e489aa003ab9c672d92651f61e4005b1e461c94a9d6b3047e,
0x3f96841ae1e60cc7981016891b32608976086a9ea86fda9881d94cd9c1e40049cbbaa003ab9c6,
0x4f56e6b579778ef68dab8460b5c06e88e2d07d30035dc784939c60e1010a1e5e9104218022b0586e,
0x93cc0690823de8d10d470a1cc07de186c4010c0088e3a07de181d473dc70001ef615821c11fa8e5d,
0x5e57382e6c29c903dc5b0005b3fd570b86e644436958a800b510c00400ef5b9a38447009813045e9,
0x799e95943f7b5003bd6e68e4f93a1101c44046301705b7bde71d40f3027414092191ab01c006093d,
0x565f37dc197ac0660d72751a801e9833034a69650b9e65282c09a230180002043556714c22309813,
0xfd455718501c0038cc45140700001009c471ea0a86a273e95a59ce7440a01a97a6454a693501800,
0x7021ec571a7210c50fe033d25a354c451407001855bd055857c9265e0c808000c301d0a968c8,
0x6a1d5400ef60d6e68e1101d973c4a80210a968c80fc3206a49584ff315458e18501c002a4d850c08,
0x30d077b1615b64a01c00615ec570e50fcfd9697d03c0065cf12a1938b5ab3d5774e1433380a001d4,
0x6e4ce75572ab4c87510d5dd431c8a83c59d46e5b0e4229b807000075c9d56e5a81453b0280f514c5,
0x94572145d50280057d650b9f8799e8106009983a0edde84c38730420a0277726401da56b5ed4ed35,
0x6552a5c0968463203993085cc93cf431d6d90c19001b9145eb4edad03c007a96d5f2590fde50ca49,
0x9926e079dc2ae8269db23b81a00170846100384076e325dc964e01a001ad7b5e94d6ad0942633a74,
0xa01600b80049911aa969a9c2e00236aa12644403ab9a17182c0007b174c77327406903131385e862,
0x7a640b8003baa664e0b8c99908e64079dc7860e100b1a09b26a9cc87634aa42c0baaca92a732e93,
0x7a64064005141a0b9035c211a987f328f4840c20b800131385e862779770b9a71f4a5a0a2fac023,
0x75019795e87ae480fdb65b8819313b04c2e6ecce4e17a345de5dd0318a821b0ee64c7f2c63283823,
0x9d23204010001354e0a17997a5d0259b834000ce36d354e10a5e974285e69b8250b8006940f75572,
0x9296e205065c21268c7f3c90f3b8e7040005c9d46a1003bd6e68e498442e48925138341309924e4f,
0x431977e23324c2e001bb339354e0a1188d15d249a3961064003f1095855b029977e019041d56a051,
0x5813f530d40640049cdf4c520458d710c00ab188a92a732e93a01600d00058649920a1690824d4d2,
0x30145311b3731f11083c771de66e0b50ca95d266a384c04d358c9ab64e3410eac62236a92a732e93,
0x6d60341d95138848ca11039f89c1976101e062840b800400ef9696e68e110642e408845bc8241e4f,
0x295933e810001bb75cde7e5978be33295933e85b001020b945615bb75cde7e50765ca58bc54000c0,
0x1d0e8001058d5d795e87ac3f145d560d7275019695b693054586485b45b514c06d4d27e5978be33,
0x1b0004d541338640003f301b5930d2151933e8f421195846730385b002328cc1365e734319515000,
0x7e6795bc1e78611611a3628ef1b0007e23364c6c400ef5d1a39ba11174fa3d0841b0006958a3645b,
0x9590c3d04e329cc166321b8007e27309dcc0444b8c8f41646e0006c65d0c6559b9ce74174257a5b5,
0x5c97a751de6a1771b06e6958a6b5e516c5b001003bd7468e6e8445d1b825799e96d4d2729be0cd6f,
0x72d9466939649ff735b41d400aa0bb6d0f0250aa7013f765941c8009b6785d870001de9e5761b000,
0x3cc890018661ea71f8edb5a0850914648c13cc7f0007561eb2a9d42b5556b59081f07900072ab9c5,
0x18c007320f0f1de68d77874960005944da384a0c0306c0f0791fdd821aa7161bf2edd95194c64994,
0xacaa750ad555ad64207c18c00228722edb4ab934714720007f229d8218bb70ea7251535306333d33,
0x7a4339585f1f63288c1f4c01d771e19c68610070188fd429742c2655f4961648944da3830631c987,
0x188791caa761e06161c376553881a01e4003b47e542d61d1141c80075d4b2c9715b4d234e4a105e6,
0x4a6798d7766d063d56e5d1a392a4e996120f97d03014826790f21e1e65aa08621e400075fa9e185,
0x65cfa431f92f9955b6739d02504a4e1e40064cfa3d05f1f595ae4c288e739d09607d30771e1095e6,
0x77a6e5dd744185b001f89cd976550c218008ca33099979cd0c6547f0003f301b51e6328cc5f0a1cc,
0x61274690229347900100419a87517218c0056c5b755b96a05103dd47ac631e5e91fc86094217303c,
0x6ae115bc849010731d84905bb10eac6223631aa7590a642e8058089001d56e5a825ab91fc0065c27,
0x1e57a5ad10489086660e03a0ee1322400730420f1dc785de1017718d6e1e5f81fd72751a83bda3,
0x1caa761e06161c376553881a0160008009878584ac1977e282085e618a5a3f57d2600007818a1098,
0x5b974a06905f57a0f1d53d6106e5a82c1d468c0c8326904814938581d587a9ed5b587c1e90816000,
0xf1de5dd9b18e905d05800098105beae1e67ae2307d30075dc785f398dfa1c17766d855bc6218d0a,
0x1c80010e418d83416000655932243f301b53e85f1f4c2161a56280f8024c755727502e0b800161cc,
0x97da8312a32596f7b8a19247249cdf481318d4ea3eea7390c94b889002ac6223631aa759962590fe,
0x6d5b8795e941dad1047b22421998380e83b84c2e001cc1083c31ddc785de101771fc6360d727516e,
0x689cc83c427844016c005745b4082e8ca3317c2873107301e910426998380e83b84c2e0002e805d7,
0x6e07d26282188966964c0480e75211210840019d66de026000488fd428db258007a8d25bdb83b9b2,
0x64e3208e6e9917407903ac062a081a0005d06a6e5d01a0005b6548665e74095e67a43f08e3364cee,
0x765468598e0b000a956a381211f400a0a782c40b89c0582e0e206480ac298d005001b81f48b068f4,
0x5d01e771e140d9d10062015bb6c9a27321d82cc70f5ab892340b2360d00500126444d61f42c749bc,
0xf1de6a1d45dd724b01a001a503dad795e87add50fdb65c97a751de930135dc1a3b9938c8239ba64,
0x18cf54b0d50f400782916743d000620e9e60d00077a6e5dd7418c2c0002508de9078006edb273125,
0x140021997014960f45d1ecc77302c1cc34a09b86c8ee014003d1938cc1e0b17a0f1cc6c8340f577,
0x65c3d068004c01da1873001b83b9b2069cc31c1a0020021005349546e2593b83f795b2731ad31c1a,
0x75971751a81cc0065c98656789d01d08e238cc5f64cee0f4000687388c5f8dd85495a87517195886,
0x7ac96188330683d6e0ee6c9cc0f0c71842c9582364e33014000f5d77a87317e234c01d1c03d00256,
0xb800802665525e5f4fd41834779770b8006940f239d584572068000b8fc4255b014416f98a799e9,
0xfd9697d1c0006f81d88c3d000ff3b95b9cd9512dec6141a495a8145d47ad721cc320b8410cde6,
0x7a1eb755701882d5e90d84c360aa34068003145f799e90fc3d80266188706940f931d521dd45c87d,
0x9c2d000ff3b95b0682d188347982c2fdcc09c36000703f43f7a5742fc3a7326e09c2d0000f6b41a,
0x5c82d00200998360d08141d5b0682d0680030cc07a4810012b3e9e9300340002d188347982c2fdcc,
0x5102d00187b108a180000daa761c9e2ed120d8001f8604fd4c1d06f388f60d80077a795dca84b20b,
0x5d26299418771e15f42d5e9d534d2c6e5a82c1d484a0c0a8a888436182a76d2d53588a1bc94ac95a,
0x8497776de005275829809a1745cc299622106036182a76d2d53588a1bd01ac95651084000623f50a,
0x205b5165079595b5b4be9ce4e09195202880b48477a795dd994b20b5c82d0017a754d34b1b96a1d4,
0x76dde7801482a680a6659d4180aa210d86049aa735805001740a658884180d86049aa73582900034,
0x730330fd850b42e3fcee1cd2556d6d2f9b2165976e5a875273939285c9710908034d2ca22125dc76,
0x600057d597cc10002990413a1929da6d380155f7cdf81f41a105beae18a0741c0f5e67a5eb8dc28,
0x9d03704a4e0a4003f10956d55644964a6627a9d74c07388c4e271d47e172754ba26a5e4e17c5d258,
0x75dd00a80056d554a662abd305d05c88c6375c5f139d45c177779e75c9710f1cc5b67eaec9782a73,
0x45020001364fd5659c7447834002a761e06aa1c37654654d9f0b8001d587a9ed5b587c1e9080b400,
0x6900ca39f99a462614147e10a8cc1264e4e082655f5fd0f9dc786095fc2d0b9d81fad661c345a05e,
0x6a2500a9a466e900b4005e83c755b96a1d44eeb90a99163d954a6635dd9b18cf55b97468e5084883,
0x81cc080000a5020b9d45c82a63d9598d7718d6e5d25020c2d0f020730340004713a230b8005c9d5,
0x6a0ef68e0f2096f92e4f79c360a2238c80d64e0e900300c0007e23304d9388e400342f838360003c,
0xa8c20001d4940831d000754ef5c9a36ce114ed6f6ae401800064d8d89859001cc109e11007f5c9d4,
0x815b5552998aaf5d05c401ef959a8751710800040907300207797718d6e0c0746a1d518172165d7,
0x1d4005f5fd7854f2d8740004613669170000c1911650c3e98f65446136690d0007be565c43000034,
0x17914168001f878b5478001d86d2a800d3700c00a9d871d469250bb47069002a86fdd9881a067150,
0x8cc930489242a4e1d2659bc402da0f53c372f476772091a403254781693fa007167a0500c0016968,
0xabcd34c27e88c5f25e619cc9a00c00644594318fae5954a6635559b17113475a35ba1203269051f8,
0x12dcc98e4b93c427719b0d94f8705316800958fa1643400172755b96a13b0d003500e956d555c529,
0xdd46a02e755003bd835b9a3844343005a79ea36090253d5b5557398803001911650c63d6f18082,
0x9cc20000ee45557691a38a24c8441104e7306000105beae18a439e67a5eb0cc3f0615d55c204e0ce,
0x6a1a7061e9095f8998277303a0ec3884c180003f08c1868a11081ea965820600055da48a24c04413,
0xd00056d55349a28444b1126708c003f1ea3b8d25bda284420001024315b554d2242729a130135d4,
0x2907287838000238051f691a25ba1193d6f12de76d5b21ec5d7a5cc9365f9d2ad088507e08913138,
0x68e115c16f12c4479dca7b9fd771e16d47b175e91025f9d269ab4c456c904013b10d6e6aca190649,
0x1725c5d5729a8145b81a1e70ec000e1a8145d41a1ef5c438001d560d720815d55e2258ea30d115,
0x9ce7417425799e96983f7b4271c0994d5ab900581600056d5599c3b001d7060380edd469e0134838,
0x298663ce933685a001e9934506adad9024110eac622362910a3121e31aa7590a6198f3a4cda14000,
0x4cc5e1bcaa89016058003ccf9460dd17800998139aa289ac0d05a0e05800310c64eea76ad64904a4,
0x6983c82c604d5ab902ac62236169e6058160004c249f88c828180006aca190649a902ba9ccba4c88,
0x55dfd771e1171d488859610406a1636eda469dd5455a3845705bc3b47d6e93c581403f7b4c01c043,
0x7b4580003869d073e82363d950ec5000038804d20e0006458f7f5e161038000386450c4258f6555d,
0x75cd269da2845704a8117aab75f05a0015d55da4888584016e5d24f4e04c7ce7302c118a011002ad,
0xa21a0b252d78198004090c3d191121d73492c6897084860001d46a1d514102430f456d5564662,
0x5d6280a00500005040038001616972755b96a05103deb180386ec666458f655090eda4476505b803,
0x866db1a40078584168006eda401572171d5475a85ba5005800751a869dd547d151a96e8464f5c00b,
0x4ea9da6d380687d0680016a0165c3500042866250d431944310001063d090ed5d55c598c41616842,
0x5d471001a8145d41a17152c5a0015906a99068000d502430d265c350005a0d597348350015f01c64,
0xf4169d560d72751a73b915575a3845704a871795e87ac3f3013a514196d871001631613a40061,
0x585b9029d557563795e87ad835c9d40fdb60640a000616c9cc1d00058de57a1eb0fcc0065456d872,
0x169eb1980a001d46a1a775583045ea5f25fadc110015d55e228c5631aa8384811044001c4744e945,
0x8a21106c4b0ec11001d56e5a81440f169eb1985a001024315b65c4f02955988115c9d56e5a81440f,
0x750056a1a741c340140056d55046620440065d951a4150005a5c9d408c116a1a73b9150555d55da3,
0x145d4514a21a1716e1ef04400054113f15d6915788a3158c05755a8750a20a8468b21c0140060d72,
0x45835c9d46a1a747d075b8721913aa745d6d5e5a6e4d6b5383bd7a7782c5dc225d411001d56e5a8,
0x6a1a70815d05563795e87ac3f6d419515b6044001913aa0e9d6d5e51629b4e17a1b815000fc575a4,
0xa6c796b5383bd7a779c25dc190015b21a74094277a5b54ea45585635b648054000455b169835c9d4,
0x4ed4594163a75b85ba9b41c634e1715de3798c1b0140060d72751a869d1f41d6e1c8644ea9d6d5e5,
0x10639620d60004002000c5dc7841a0d5bb02805a641165d954255d69015065d56e5a81440f751eb,
0x5c9d4845a80b86a02800755a87505c052bb8480a001a46d53a9155763d6f166314a43b05c167d56e,
0x65d0c42595574047e5855bc0a4e8c017d073e95b2f96d64c869d24e151d4048040015763e319a40a,
0xc171051d52725c6e50cafc971026f044006a02e75500959835d18253c0f0005f959ef1ccc002800,
0x10e011d70293a7c411408126a02e0c2a3010007502a5c8120015b556629a02b5cddc0c40f75172,
0x2fa73939952012c5dde08282b195999d50a3c80800c0075500495725e9de5b8a4205b55dd2d1b011,
0x7a5eb0a1cc0cc3f8940457d5901e991913aa745fa6e374e18502997045a8751725c4d341cfa56d6d,
0x14006558f0ec0400001009c471ea0a86a273e95a59ce7440600df47dc05105beae18a0f41c075e6,
0xb2a000d43101c007d1f8030499ca69230257a63007c55159e153c405d1770b61e0f0070019165df4,
0x732258b1b3290c05340c0004e11e28020005c85c75507475136e5a85b9a3ae650849a401c149a40c,
0x54001b47e15d3c05c00a90154c94e4f0cd0580032ed617815001cc879b3044007dc0b1162843428,
0x1308d232328a13e0357a83a0b044278727414c2291c2f89240905b3085e65341705416aa0756a532,
0x4a6402302f8c20e0340c0001545c79230119c891054000fcc0055ad6d94d0540010c70115f39c413,
0x1acf6068006a485222a8a1d0455819001325393c33416001beae03605400031fd771e1100156fab8,
0x10c1a065330713232dba76293a016006800071d8aa2166b01c0016459a5342d9e070001f8b705867,
0x7016001ad6d94d074004cc7717a151bd9a3b22494dab5ad5207000900366ae479254d0f8c46d9e6,
0x36718388d2310d045171303c0fcc04fa0b0541a0744305c194cc166c6a8592536799a1780400016,
0x8885966d6301dd46a1d560c0841d1547da35ba115c16f209f97d64f031f47e1fd771e104c408a00b,
0x93c8c116710140000402711c7a82a1a89cfa5696739d101803a5ccc04005431096558f0115d55e63,
0x7d2331403869005454231291f84570110f8234919c807001a3844445bc4b0ede747cc01ed6e45e5f,
0x844445bc4b0ede741d1f174c05ba749362c08807000500151508da247e115c0443e08d2467201400,
0x9a00c00107049e9134469903c0e9cc9982109a3202c006a008755835caa36fa0001c35690058c46a,
0x53c070000b804d202c006925002db879d715b4a202c0002d5b5556d79c0c3e9a26ca0f02c0013446,
0x6e40b105be799e90cdd03a43056d555c57f98929abe5c5cc1baedad8a21225c0a9d261051f42e829,
0xc15b555714a6af972ccaee9d6b62884a9b25c0a9d261051f42e8294f80d001e11000775172756b9,
0x75172756b96e40d8000b0c44007c388a1a4092509c0267a5d06d56d79c0b000416f9e67a433740e9,
0x40cf8115f37dc91038139a232078070015d55e2201c0b6a008755835caa36fa19800386900501400,
0xfc30978bc149e1014008005b552609643f020006a1d560d72845a33bda57d64f5514f5d17a77977,
0x688625de9101c00014fc425ea56d555b56f9897301dd494172695d5489b9020416f9292e9e67a433,
0x1cd2181f46884f84807000416f929799e97ace9b30335ce230c25c0289c7d1f898448268ba8493e,
0x8a009001ea550ee4956d5ce5953da26943f5ea0b934390dddc730420200075172031d53d12c6e570,
0x200093e4c5b43f7a5e7029f48b06102800060f41d1f8098258a2684c08f9c40a000457ce7104c09,
0x60d72020416f9e67ac2e7be5d0cd736b40f01400800d269e830215d55da402845025f38441303a32,
0x58e2201c0000402711c7a82a1a89cfa5696739d101803a5e9833010010054090c56d55988076a1d5,
0x98a595cc3f79432926515c80c6bdd53e9b96c1a25625553d7400400a81cfa569601803a5c0557557,
0x402711c7a82a1a89cfa5696739d101803a5ccc040040150e800073f1ea56d55584d25b57c
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1003 89 0x7000000000000000000000000002800000000001fd800000000000000001000000000000280000000008a80088880800aa8000280a820888800008820200002d8012107952ac000104000004100104000000000000000000400c000c400080000000000000800000001001000008c00322342000000000000000000000000000000a200002020022000200200080000200002200200020020800800013601321064e2b00000800000000000800000000000002000020002000400020000000400000200044400040000002300844870800000102a8960000000aa0a3ae000000000288882a38b00000000100001134528100104000440004596800000010002800404480802040828800a2ddddd9ddcc02080000095555555540820a00a25dddddcccc0208208209555555554440440030cb0832430c100000077774400880000041020864965961860821161864bba9bbbabbbb800000000000000000800000000000000000000000000000002400000000080000000000000000000000000800000400000010412492c224b2c020a04000b0d5d4c540044c4c544405494440005c54d08001810c888c098880c08080808554544444415400151454401541550011180580000554010945d404004c4484004c4484006b1f1fd771ff7fffeeffd3
      ((0, Nat.shiftLeft 1 128) :: (Nat.shiftLeft 1 129, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x9e6bd6f679df07d5fa7a000009e6bd6f679de86b5e7002f76adf17e9cd7e8007cdf66b5cd7c6f7,
0xc9df9d8caa295472d5c00125561e457d9077e035600086ab072d580015756ef35615c5a8f23c800,
0x11b4855c869cb551ac32a129d8d3335255700057152789e4800439d8caa295472d5c001907fe03,
0x946e7f2000c48da1e760c9f0001f37daf77d1ad7c5f96995c6229768120ad9c683a11070ada596a,
0x7ead27e8000681c842f3001d07a9b16d55444d2a7c1fa001ff80e360c8179d9f500152251eb19a47,
0xbe00068da07bdf26ada6ad92470e95a9dbb7d590549fa789e48011810825782478b1c0382347e800,
0x6e234be8007e11049c370b1eb314358a2f9001e27920046042781eb8b0694a8702520e551be2edf8,
0x8326771cda001a16d164bf400b66dab68006058361519bf0000f6280eab40941f91efb001eb8e0da,
0x6418e7edff80e360c43277e7646040179dd9ca49be5be1ee0e8406146afa0d6fbbf2dcb695136afd,
0x3427623600108258b24707df0001ff80e360c983bf20d84276465be1799162d275d078be000be15f,
0x54869bfa0d841be7c06e24a479d88d8004207e2c368004614b7c1f0000616154d46597bf8007c148,
0x91dfa001a16b9547c0007e9f16adada8dc3569bba98dab05c47a9a16d554592d9b6adc604e9be190,
0x7112a34dce551fa001ea821e280031108439d8cc550c11f92a9c87f0a62c7826409efb1860d0941f,
0x6fa0e84061be1ea78a0010843bfefb0dab40941f91dfa001eb8b0701a52abfc00711c74aaf8001fa,
0x83a446faf97e8007aa0cbedeb0ddf824e346e23893dddbec000d6fb1860d0941f91efb001527e9f8,
0x1a9c007e34be4006adad7bea368dc37dd5a7e990639fb7fe038d8310ca7633040179549c87ebeef8,
0x8215e305e44aa093ecb6468da00043065fc0ca4d8dc6ebec007b27633154598c1162125224778a00,
0x18a369f07e9f168da07bdf27d2b6699cd70d24a56a7aa1bb7d5905486bbee76be4cc740ef551ea,
0xa11d0c04007ea47921ec7b86d048418c62767300001c01990e44d2e3fef9002479206d160138c5fa,
0xc0676c0ad2743037b44210200be4000400ea1303001e47810ec080010cd58010e089ed7801003ad2,
0x65177b55ca76d23a24cb32c007c5a3681ef7c9f4ad9a6734bb70d2455295a9ea834c947adbbbe700,
0x506d50021091afcc00006e12e35c899c6260104684130142d500042102005dc00834616154d4651f,
0x8edb811930c100084300615b801046466844b49bc10006f8a6c01176e301002d5c000a1424517983,
0x5530400202c0da1b19546d2fdb66da251eb6719ab7302604e9b046989f01b542507c3d89b0402850,
0x7b27632f040941f91ccb001f034e02551c7838c16f9f8c1400c11c77120e44ec16f9e07adf8250bb,
0xb699cb7227604e932dfc0c7047b2765ded57b40566a0eb1812b5400354329d68763b040004210ded,
0xb05541a5b5592d9b699cb7227604e9c05ec32dfcc10cb001f82ed54251ebc0ac171069809b2592d9,
0x30daa0e83694e28116d5002f96adad7bea368dc37dd5a6eea6c16d56fa0ebe0707ae028e70268433,
0x59307001a3735f4c18007c6b418705001aa94e150f9dd9a6720ce3e6e0038b8616a6c5be40086298,
0x672dc89b0000c049af09002e3545673cf08002b40ea280d8ba7ad5b24d888d2c56e0f6c02dcb6ae3,
0xc0536465b88a99a010469cd2d26f0a0012844592319fc10843c1d8cc26e3bbef0bc6f23cb0a002da,
0xce26a9a3e010069bf0a002f3186a66095f63b0a1f2391104524ded7b308b66da672dc61581c00e9,
0x6fa0e841c6c19f16af0a860c86a9284458630d5f94e159758e649ff110930f9ed777089c99cc2430,
0x8565d639927fc440f9ed776699c8300ce3e6e30ba9b0900e320480da6ec670f0c000060226fc2c00,
0x9d8317fc30c34004a11131992c26e3bbef0bc6f23c988632a7c3400860c86a9a94a111618c357e53,
0xb1676a5efd17a5dc24003207c8e4441167617a3f0c27208037a5f0e0030d3207ca8e390804411672,
0xc300083a10c32f3186a649d8257d8ec35c3c3928444c6649fcc26e3bbc4210ef0bc6f23c988632f9,
0x6149c5ec32d9b6adc614e960546465bd63e85c3400b8eefc22f0232f1942f26c8f25918868697,
0x692f000128444c6649fc7fc439db0d8358c3caefb8d9c898962626b26000bbef0bbc00bc6f23c8f2,
0xc10005dc309d5df52ef10783d7f235c11ec6e1306dc5c8768976ef20022c8e0e06e234bc400b060f,
0x51a732785c001bd1921da25dbc340017245179835045c001b84c1b71721da25db1700010dfc0c704,
0x4c05c0004e1352445d1c48d9a26e732789751b0f0005e60d41c38001704e1352445d1c48d9a3149b,
0x83697630bb949646cb0c0019c17310000437f0310ca75c3c007b2765ddedc345c89b0ec3e456e046,
0x49d194718ca5c8f40652492fdc4400b64e9c3800c3b0cb659c1705c002e3bbf08c30f249d881848f,
0xb8eefa261d54f08c30f278cc0179884e69044297359eb0dc5c0030eb8eefc230c3cafc1798383588,
0x7b2765dc5cb72dab8eefc230c3c85e62127a5c6123e0d2ed8c592526c85c00181c445c6f464c36d9,
0x3c988632f935800862f3a99823c988a5eb668098001ab7bda37ddf8c241ca998205a1857d8e2630f,
0x7f0c335953841863ca53630441143ba62bab562820634720d60001c05aa654c00bcc42a998205a10,
0x8f28915c57000c86a9538412861a5d94efc111eda981a0630b94800b8eef5498e260c86a92844592,
0x53d426318b63d5b5d0f1a24004651f3258f5e68570a8500210c0185bf1b84651f45cc913979625c2,
0x6dc1391ee14651c62ddb5e61b33af20018f62574b86e2b840083e05772d500128649ffa15856620d,
0x32400a5eb6682b60015b2edcea5ed56c5ac66d13b0669775dc76249bc94b8aa22bc5c80793090e35,
0xa99826055f63b0f7b2765dc57c36891f2b66215bbca0d73985b551947d4666cc9129799cdc276619,
0x7764e0bc339c9c2001178d0e035800c285c7c5a37bdf4a55c335ad9b699cb72dd3a65286098bbef3,
0xbc8c900090649fcbe400b6710bc80056ef0bc000321aa54c8a8412844586855e07ac448b0d66e238,
0x66a2a118044b67326f0c001be7e0bb552e3b6adc606f2c240034cc92507c8e5bebe4cbb8edab7181,
0x24cb88e4c900181c01854d9b805519c31542eda17e2023e592631fcc1eb44b8bec4400b8ed916d9c,
0x58c7bc440063b0f3270983a1071c61c46dcb6ae3550bb685f880a056498c7f1ffb14e60c0f959e75,
0xb046989ca528d23c4c00b8ccb6320d8446171c70b16fd8160639a00c45271dc8c54712001be3e639,
0xc3315000d3251ebc0ac171069c1227c420e16f14000cb5518c8361134c947ac61615c7c0946c11ec,
0x7e0bbc4f14c570910c45075fc7ac310cb028dc231ba27292c1a1dc4c240083a10c0061615b84d919,
0x6e313001777b4c957f12b66da672dc607096fa10c0061615b80553646626668460112d9cc9b32400,
0x8c6e43a4d35f14b8ed966d9c9c70989dee16e1104709000cb551f063211c11c7c50006f8d4c0117,
0xc3dfc7ad8e0c95fc26dcb6ae332d8c836111841b71ec58defd1ba0532400607137e0bb0a63907637,
0x64af97f30555082c480010f0f7f18e0c95f32d8c836111841b71ec58defd1ba05c24003267610c45,
0xc2a0e8415471c61686028158c649ffb14303e67559cb824e39c24007e05c2ed54c500032f126320d,
0x4651f66a7ba08d326d2248d3a3f93a00188a5ea370cc9c26dac3adc32400b8f099db1257d8ec51be,
0x7e1273045ea0922941a4c2400591546cb0842e0a2312742c002307754682002d9b6adc3a58161536,
0xc13a42f0971b050e8be48a91871a477e0a9d68246b0a7ae2cbe893359512c90b000360f628c2800,
0x3251b4798c83611185c74e9e457d0b649fc771ec10cc90021c878d34e80057d927f1ff108437b676,
0x672dc605853a5194d99a42f10c01b805626118044b67326d3a001be71b00c15b80eb0a8b0d642c00,
0x70efaa6ea30480e8ca3a0780b9fafa0003ac2b09001c31b69ba8c1203a3291c0307a7ebe800b66da,
0x546508eafa591546ca3a001cb69d22be8009fefa6e240c270570dc0a6e3a03a3a001173822cc2705,
0x5913a0015f649fc7fc4210ded9d93ab8e3a71b05c25eb8b09335967545b8426384240049c5e1de82,
0x6fa15b09a46d53ab66da672dc60585c03133a5194d9b80567666a265dded010469cd2d26d64002e3,
0xb699cb7181614e9465368e99a8e80006c328de5000276bc9777b7006e0158980411a734b49b8e800,
0x6496449e509da3aa0b0ac41cb7553a4240048acd33f10002fa4e9546c9b20021c87a066bb0a002d9,
0x712c13d4008b0d6358004e9543d8cf172f9240f580234a0b0281ac17105c0011e425e43986e7f200,
0x57e4d1b8f5002765dc5e170b92f8f57acd60edb88a2408e2827fc2e17000c25fc80192a095f819e0,
0x8e01517000781e47ae2c35a05098f67053a91c82800218d0007e1271705c00043c3c1b7f18e0ca50,
0x170009da3a5ddbe5910b7f300649b857cd67810b002e3bf4f59d977171be5923457d92775fcc2707,
0x4458c836111850962297a8dc3c16c5172da6719ab72fc42c431170f06deb63a4557c1535e269c404,
0x89e4d014503260d630da272481991837d9f7b49c00013be1ee9d2872709c00061615463240032528,
0x6e003118044652d9cc9b42400bca101863a4240010c45c3f137f2007adf80c4320a6390763708c6e,
0x4da454659a6e015898460112d9ccc0349d9582196f5c5838c9001ec9d9777b5096fb01843008a985,
0x57de23260d8418c076138dc6e2712586afa6b8df7b55467c9c00188a5ea32709c00061bf18506cc9,
0x632c542c008358c84cc962297368c90021a6c8c9002d9b699cb71813a50910f137f2007e03280d90,
0x39890a290b000437f2000ca036415f788c91841b9406e9350b495b26ba1e3240062297a8cdabf5c3,
0x8d2002415472d15704d97ae4709a340008d78954b35cb8d000641927fe130010b8008d78a1e6c800,
0x23600bf4008d1218ea1abc9e457d9077e038d0004968a332f2001cb7553a8e8006321184d5f6c9c7,
0x8d188a5ea3369c36321383611c155f186c5bf55420a007896449c5ea0a361700059070c456400090,
0x1bba985c55cf2bbee3b66da672dc604e942443c3dfc639920ca0346d90170001718a272e332676,
0x7ae4709a34001213261a27276bc9e457d9077e035900072dd55c0c9000437f2000ca037899057c9c,
0x7ae1e64b0257e340016484d5f55d8a632118d1b22721c878cf590009d9b26c800325c7c4115705e0,
0x1549eeee03682baae8b959c66a2a4900b16242775113053b488ffbb400bb2eda080010c45345fc,
0x878cf8d00057f01879dc77eef3c98c845c6bb5f8bb40033d22a470119d244ecffc04005cd5e3cf01,
0x7f0437b276772ef550f2be98c742115cdc671d1150dc17748c90a6609964002347b2765deed7921c,
0xb25a60bb4003252a739f87597319c93490e029a278d0005911e46e3432522c40cf7915f649df,
0xf48880110230880019080eedbb40083da76c2d2be80077dda9a99b66924afc58bb62a0340583aed,
0x209fc8d000222d58d1927f03d8e015836100940a92888001288d0999a634001a76c14b5cca63822c,
0xbbee36399cc3dec9d977be9dcbb50e761dd89a2a223027acd68e0c5056af8d12836c999a45c00192,
0xb49dcc090e359d8722235900056c87be9ebc0888001ad7cdab7bda37dc5c569c3a8d646215756cf2,
0x622e9a5dc33b1a0a56a84916410c45c3c197f1eb63832c0afb8ded2161ee67d64001ec9d9777b456,
0x7b2001604291c1f700d6c040055d5b641fbbe9e2bec005915756c88be92844634762a988cb922000,
0xa9d8c3692832ccb002e3b919cba088bed88ba58aa5dc33b1a0a9ea849301b48561aded22000271e2,
0x1cb71d1392066c1c002be0e8458c2b56a480166829ebec007cda37bdf27d088bbcf262297ad9c3,
0x622b6c1d92632119eaa772d1319a4703c1308e27c1c004a0c8c1e029e9a463913c3c7da362b21b07,
0xc44004791b399fc63211a61c655aba1c70a002f3109777f200a58311ac22ac2fbc1d22871cbc1c00,
0x8441c05a96a78ad68120c280055b114a0c8881c78381c05aaaa79a0c480063298ae8717f0e63650e,
0x7b70a111ebc0b0a001c683a1107296bee182b4164829e682fb001ed7b8447af078630a6231271a0e,
0xa58ad091fc51592c2800ba5c63b20e8441c632962b46b516b072da480b12002ef3cafbba6e8b959e,
0x6c5a45ec911f1134a0d97f192c4800c2ae3b919e7b6e8111ebc0b1255d5b83db16916971a0e8441c,
0x188adaa70be6c66e1571c5b8146e91c6644c7f14e27c500055d5b3caefb8d9e7b4447ae39c0a0f,
0x9b3140018cc5698ae8aaa586bac08280022c5122871cbc5000bcc42802960886bac31448a1c72f15,
0x7f27a0adcb8ad131f7070012871cc888315002e3679ed111eb8e7020cf1446d28621c7ada020bd9b,
0xc4698ae9512a8817f19258d0a402b0c44007b5ee113078e4330be75c558ca62ba2aa961aeb020a34,
0x219fc59a2b649057207d8cc2e0564bc44006a9b159b18001d271d66855aac5c00552b1ac0d3c5800,
0xc1c00068aaae81a00188adb0767b114a1c732202599546c7070018cc46f3c5b17c60f585605320e6,
0x7ac441c1ed8b2b18559e1fdb1599ae489886aab6c1c00c1d1e46d8c06a96c58868ac7d445c72c21c,
0xa5b11551aa30e05976338b9c191c0e086009c090ae8ab8ec03012a69bc17c1c00c61c98171100307,
0xc2800c29be83a1071b12c5307793027ad0e4784411470099ed6222c4a19ead8386303e8ac1aa9dc8,
0x481a0c481ab1e9e710039df140002507e47c4800622b6228c86aa4e0cc2f9cb1100044245eb461e0,
0xb96e86fa10c452534dae93833c5218570cfc44000be759c8340f9eb7803c4565c6e2338b8b7544e5,
0x40cfc6fa1054609938b70cf14434447adb87825cc50008615c270427b50b679d259b160030a7b59e,
0xc580049716c519e7b444108e31adeb48696c4a0d691cb06a98aea0855871c5000b9566ba0f46c5d2,
0x8395182719781eb1c03e938330be72c4400461033f24e970b76e10dc6400110427af12a60360ea2b,
0x598330bd8c3e672b147e42aa1c5000791e27ee006431155314622b6c59ed67ae559b18ba0f4749be,
0xc66471991844cbc8adc88cc2e0564bc640003c238c319001ed67ae5ba1be83a151c1c7322397a954,
0x5a9eaa9a0c680083a108563971cc80cc2f7a9549d613630347b27aa9d9e598f43e551b14b71c698,
0xc6000679ed7b844c59eb7f2008e4df0cc2fc666c6a99a552c36911319a4703c1308e27c6c00071be,
0x6c522599aec640071e1c40cd359b1900188adb1a83b1bc6314113167adfc8031937f14001aac6154,
0x3c98abeee9c4714c659e7b716800df48a1c72d54ac1ac0720e855c7c4400b96e86fa0ec66b1855a4,
0x1f49689053000dd14e2714c007ee006431655d8ac500048a1c494e1275cb89eb029c1cac4a7002ef,
0xba5c63b211630ad515a472dea14c0083a108e5c60cee9adae80be6c6699b482c3854aa266b014d13,
0xc1f11b8ee4679ed7b8447af14788df29c5355d5b83d8e66da49a51335c530018814c1c6fa96ac2e8,
0x8a62a89a381103e052f19a6bf5681c839c30480daa0a700218bcc5c170006b5f1699f268df6bddf9,
0x265900c2b0c1d53059bbaff070020e8f81203414a6b070001cbce109770bac00079118781d8775eb,
0x9d5f80d0b87b0a64622a7631b00153059bbaff11000441143e7b5ec9ca6977033461d87762a89a49,
0x57f1b115ec7712563b07c1c008e6530cc2f9d71b2e15b4605b7622ac6c0007311c700094e390cc75,
0x15793870c1c00c1de449518761e07ae2a1103e29d8e0bd579385b29c0029e729a4332664e29c00,
0x440f9edc6e720cf071c95b15b1d6211e641e27ef1e002c6aa1c3c74000bf076391e641e27ef1b,
0xc7c5696f1d1381e56a47163210003910a98c80007b6721583cc76260780491e731600356aa66ef1f,
0x2f2091f1f1625b5684ec7c007931e7ae39783020cc2f789da7ee009d5900d1ec55d8ac4b207b672,
0x1d5f8718a656a2a6ec4e762a696d0e00c0476a73c7c0016dc72c22a8171d761da6421362a6a83312,
0x110450f8267b5ec9ca697707256c56c75880351e8a98a02e47c7c007ae3994c339d4342e1ecc7d5b,
0xc8a73c8d5b92a6072c4e02e0cafd5a00dc393ea707f1f0005662b1d91c0bc8c000240496f220031f,
0x6ee39a98330bf009b003c840029f2157f1f0bd8e8e444114267b5ec7711e7699084e49485dd0b626,
0x7b5e462118c75d804a2ac7c009a43e7ae390f03389a75760347b11877324001a767ded5c229112dc,
0x6c13b66f240bd8e8e55f55c447b5e462118c75d804a2a29c00c7db0c853b66f240bd8e8e55f55c44,
0x7b5ee56e29111eb771d88e50e0cc2f7698a9b19bc92007884057e6f84ca14e32500320c4b24000a7,
0xc890e76a739bc1891a4100de2101ed94e722903c89c388a035ab2dc6e0e91184b4b726001b069d9f,
0x9a43e0f1ebc980076326110450f8267b5ec9a6727731e4395fc8c7256f26001eb8e4339d4347b1dc,
0x8431fbcca7c97260be39110457b5ec021dcc6d5f6391e769909be3f060a7003268a62a89812c740d,
0x679dc7cf1b68df457c3b6391e641ff9242d8a0270a2a9c7c006b45c7cda9671ab7bd2468df7c720e,
0xf8267b5ec9a672679dc669f3671a37cb1e57c7256c56c740d6222a47b23c78000be39110457b5ec,
0x8a9d843a6062b270003c8a0350daa9ca0007f200c9b0278b270015f94d923060c56dc7c980011045,
0x34d9a7d920719035eee92c2e8a58aac78007cd9c68df27d02cc9f289a67266b20c902507c24c740d,
0x62adc8d8e96158346526664c7805797171f0031fc79eb8e4339d4347b1dcc9c53679a67ca539b1a3,
0xbccdf57d9084e364e0b6bb327b71bbbf2a6c7800ba156bab27001f2c51a337df657dc62dd905ed56,
0x20e8431e6c1ae67ded7b8447addc8e4330be759b19a66d1e4f71f699a77cd5b6718ac97247f200,
0xc19bb6819a8a6e8aa694762e90e5fc8018843aea0a8df9b15f5cc2f64213bb067924b2a3d3271e8f,
0x68da07cdf6481be2b6e85a6e9a3c00a3df2a59a37cdf62bdbe5eee9ba0af001a669df3c715b671a3,
0x2931f001b06b99f7b5ee770af8468f699a77cf1c56d9c66a297610e7698a9ce48030af001f2a5a9e,
0x522493705b0b42889e2811729000440e60078a0c99dc7c94008458c46dda62a7392054031488a62a,
0x7698a9d2737709fca5e2802700f9eb783120da0d88f22ca40057d73642ec7edff80e6a1c42b0bd27,
0x7b5ee0e6007711ec94df84d5f29000ca51e46ddc791ec57c45105eb649fc89c3629223445d829000,
0x304be4a1da641ff80e749ce6a0addf0be497742d0a22888c19c8a0d9281129000ba5883b2eac7ca4,
0xba56956ca4001c62b6112b400559693c569001a67cf1c671a3c19bb7bdf46819aba2a9a50a455d5b,
0x928007b5ee5dddc9d89cc3d1e638af0031e07153058af291f2a5a9e68da07cdf6480536f95fba0ad,
0x8a9c076261c9400754fb8311007dc8986237632500127520fbc7c0044528761927f22310dec726d5,
0xa55bb7d5731a110721c03622399dd809a60ca40083a11c957b70c54a56736edf566973afc6801510,
0x9d9e277d773303f8b31fc9729754f13ee8a83110639c83626a88d5e669d86e12496c4e928005edc3,
0x4558127dd815e738a805c940055d5b2bd9e67df3671a3c19ef7c9f43064a7699084c9c7ee037b12a,
0xc8c00b71bb3a585a56a670d8115d19c359753ce9000ecadae9622e8496f2b71bb71dd53a695a9921,
0x8355f78afd803236ece9a55c770e8aad988c8c00ba088ba52570c9fa8aa79cf097ad9a03426c8e2a,
0xc7ea8caa2a88c0d7227345ca122000761327009791e731619a4932a001c3be2b6bc988ca40084d8c,
0x621d8aa2298a812c8c00862f3271ec9d9dc5ddedc9723ca6956edf5ba190ba55f22125bc921159c7,
0x761c38a62aba412ba2c6b71bb6819a54e9c842739d2fc024138f009001e457d9077e03c940049518,
0x7d7016415f02400adae9622e8bc9216edc4a5729000a405b1c495a06229422000220a449518c8d88,
0x4a0e6eee8592bf57c0563a690d4377ad64001da62b250260e84648630888609c9db2970dc0a5517,
0x70d28b198c6819aa870157f027acd6110880018e649fc9a4367ac3ec040086297adaf3681c3c7695,
0x63a6d0240063192845fc16c43446987603688d640011e43988762298aa23721642908883b2316c12,
0x5b1aa3cec26400860af22000671a3c19ef7c9f469809221dc791ec57c45105eb77e275912846c99,
0x14d9e699ed7b95f111dc220a4495886389971b1a8e4339b19b94dc78158a84f16830880020e8441c,
0x6218ec6a108e4339b19a482c3be20ca01aa128a15511d6c4de5cc99002e3b66dab90a77c4097cdf6,
0x5920e9101c059bec6a9e55988680b74951d4f4fc5900026525484af8326771d64001ae691542bc00,
0x8027d3884a5cd640018c649fc10a980d83a8ae8f0020e8471a6318846e6d0018ac959084f1480f16,
0x71e6d0019e7b5ee111eb5926da3d2846cc871d886395480b1a841b169239514339d5df0d28d5dc40,
0x5450d39f14000c871d5459a0c3e4f140f1648151460e5776490cc349c83e7acd80f233c50004a202,
0x774f1971516e0e74371a0018ec626d62b2564203c52531103e9c833925dd4625c1e5b8551663c4fc,
0x635875547300294a86fcc8f296355d555941bd47ca8004dd1965f290018b64555c8c000cc7992554,
0xfcc6a720be497742d971b84362e39f22544b61cd1a8ada00a32a02e73a0c067129eb1efcc8f29,
0x7fe03496362bc7334d035987300253110450f8267b5ec91c73599671e4e79c82f925dd9712f6e073,
0xc6800482ba68015a7a2e00f22001c72c2c7c68000cc2f9d714000440fa91b1c00c511b4858ac9590,
0x2d015546982072a0011e77f148e4450f8268df1a445dd8fa426e1c1b1e7ec88ab4023359c1520698,
0x7062e91c03a79a0cad0165942500c7411654ac952d00046533471014040060d8f62555cac0043633,
0xa61013ddb83624f2d0008cf2a0f63e93ddd404004465d7763e6e322ca8e7545673c4b440954814c3,
0xa5b1a63b182d23994f1471ddf8141a000441143e09a699c8332d1c73220555166414f13e55148081,
0x205907766d93d8cc26ba1cc007cdf6bddf46b45369afbba564b96e86fa0e840736319284dfc7fc1a,
0x36000304d3550b40018863b1832154598753c4bb8e6ec546a9a80441143ec9dc39c9b80a9fc7fe3e,
0x551661d4f12ee39546a9a80441143e70cd69c82a7f1ff2070964030aea8c63073002c74963977f14,
0x776a68f81400e2e4ac000c42aa61040018c4a12a628fb91f124c9c183101001c72d0d86218e32073,
0x55a5c6e12b002a7411ff70d90ba511ba1dd6e23e4cc00440d6406a770ee9ba1bb411ff64030446b0,
0x1e4001c879550720018863b1894c440f8267b6699c8334ad33631284a98a641ffc7e47924b3701dd,
0x59253110265002f1e5c8440d64071a001ae69d54590001103e9c94000239924441143e0ee728a02d,
0xa9c0b036321e400ba6e86ecabaeaf30f6a68b8031e4007fe491e42809ea909c0063128c959049472,
0x1e4008e4440f826500276411b4451e649fc775df8fa37909c19f879701b8ba6e81e40045cd61e5c3,
0x4a18c1e4001cd2bc68790cc72411ff8e4d849590099df445dd706421cc001e42fc514077e5349564,
0x83a101cde41e52b47b027ad8e5007900190789fb4ac000cc728e525460441c188775e0924d664133,
0x8df280772a000450f8267b237028078ab1a445c72d2c7c9c00776427040b9fb1a001e44ad1e4cc00,
0x61d55616556cda8582b9595a575c4944b2d0032819ccd5cd543c72c0001e70691cac0071cb42c691,
0x3b9854651f3e8ee0019563d34cbc00575553b8ee0032e5f19465555cb8006151f1245f5972e0018d,
0xa45d55996750dac335ec1b666c2413372273b98d61d55616556cda8582b9595a576d491b400cbb2f,
0x55585955b36a160ae5656954988dd7449166e9e3a05490032d126254a5db6f6865240048b2b90b2c,
0x5255057555651345bde120219715d15197c408f745d49001854651f6ea1981de1542816755000187,
0x894004791b77e0363192836117f275c803a7b7277ac36ca9117746d590be9995433d496372f52400,
0x89cee61cc055585955a86cd995946d0019563d4231d603c0c0538c000325642137fd25484712d31f,
0x8951e46d4977e0363192836117f072c9debc803aca9224472c776911b5d59a56659d43035ac998dc,
0x7ac36cae238d446449163f94e7429119f2c578c0002e51e55305b1c6eda0ba294aa6e9ba988bb133,
0xd8d630000449166e9e3a04dc001223011171cd8b1debca8c0001dd300d88e5c109a4230000c7327,
0x45cdc00185604c0a52a7681c3aa8c000187955af6a19d5e5c3a883a300722f95433eb9371d788dc8,
0xa51a03f8004893b711a036294058ee000f1550dc489c43fcd84901668294370002d0cf446ba408f7,
0x2c5490ab395025ccdc001bb3015d55587652a770d563717c6bcee2d1643fa399a06f3000005b1c,
0x845fcc53207b4c0a555370e390f8268dcee3627e2d19a444dcc680d8a8c0001c471d15775c1908ee,
0x8dd9a66524c744e04a2a255426044dafd1612c4d0015d5546f15614459e3508004cd1e46ddf63192,
0x94aa6550bb6865dac01850800a9e95630106ed28afdc7322f39f542003148e4441143e099ed7b269,
0x816537043e8d66900d4300181a51a0c75427b44450d54321aa94d42000bb6865350c00509c3aa9bb,
0x50c0071cc8550758e64911540a3430524004a18c649fca9f207b5c304aaa55ac58a8e55ccf1551aa,
0x7acd68e2f11143b722aa8a0141340050943b7142001a066aa99a43a0f9eb8e7280d16500124c7543,
0xab6c02f8c00004d46cc08358c134006218e3fa0e135df439dd52528631927f2a7c81c35952450b02,
0xb816bb893400072590be9995057555b79944d16f78480866be744555aeabb8ae0200001358d13400,
0x12351b000cbc80cae35908049cd42575554d06caad231546c001854651f765ba8654200155b78eb,
0x681ef7c9f4aa4c07915f649df1b5fc7fed9b6b277ad9c66b200e9edca836446237746c136699ac1e,
0x7ada6a3c800006c6b4537c55f699f2a79a3681f6069206fad0b01001b0007cf1c6eda97c4fe68f06,
0x30612300004791b6320d845861b2e3220807cf1c6a5f168da07caa93006c001ad14d9e7b5f157c44,
0xd1409c9ebca143001331b625669565788119e7199c5484445099ec91ca17011750c00b02ad301a7,
0x5f1413ec5a00185141264a5976e85f4c61f75d4900121c7d4357de2800390e88157871994330bf14,
0x498c77328b524004651c2f6be779db7b24d07541002d9b699c88e2704aab526de4d2df63d94168eb,
0x6cd555b1946cc0063d95465416616f6cc0061d8d565496616b754ef9de31035950016d5f0f05ac00,
0xbcb2991cc001314a5d7126237300031c5f4a5a800126524c7581490019465e62465496a16065c00,
0x5258f124005093c47e6f2a04996e230104900187525a8ae5d9730508c4ef19d6d4ca706665541272,
0xba4492a1856616f5b16b2f58f655d5af93c825de1240065d6263d19525872a0006cd8565c4961dcc,
0x765950019a0340bb9632ba1c0ba54100290506d9746e55c6e83bee9168007ade00d9152385ab96e8,
0x2a1976616c4f16f63ce45acbd16849001974656c63d9700185508a82a00061d8d555856a0a8526b9,
0x7c9f4aa4c022325494b459143632132fa0d8455f551e27ee00c2890331ed1243e09a47506699c195,
0x84dff80e9ea59a3485a07d958481be2b5562d91d3f2d02201a168007cf1c6eda97c4fe68f06681ef,
0x6e9144f0002a2087c9642a00063186834bd001216f21a821e42bd252a000125ad14df157da67c990,
0x1103e7b67e6799a7cf1c5b0006f9bb7d96b001bd6e929560006ed9cb9ae550c002bd647c941001bd,
0xb42f91158460b2ddf7764265c007cebf68da97c595001ad679ed7c42469a965bc004f1b74f000,
0x7c5a3681f6482aa2b4fe000fe655ad699f13f8007bdf4bddab7c5a63f8fe001226f0a98723777ca9
]

private def ch_4_1 : List Nat := [
0x7b5b349522791bc871b30006b2457b551b67490046e0837e001c56f10a986cc00a529a3f9f2655ad,
0x6f4003c86c6285a16800b8ee46d800b9ae8ba55b5a569001b3b8ee4b995f14db30015214ee6b959e,
0x480ad559b35a5b6bbee5679ed169cc46d8664a0d7f16f6cc00641847ee36089cc0006c6299061236,
0x46d8664a0d7f025398a92d0be65d115841f7ac605b2cb6e5dd8e197001f2a7a96655ad7c5a3681f6,
0x1a67cebf655ef7d306682a965e13641ff80d216f21a77d334956c590b499f1f204715796c0011e,
0xc95dc7b11b115eb649fc0e43688dd8445cea4467579733c45a002e66f5b6b956c5b0006b5a9afd97,
0x78a00494b42a31f204715786c001571b18a124490016c168c0bbee36dad9b6933024a46716956d25,
0x456cb781eb788d6900457205d8a0c0001216f21a791252d0a8c7c811c55e290001b0bd485bc869e4,
0x4798478a00300490016c6f5642d0be8496c00122871bc6f400586cb1816c000390e8a42096118065,
0x681242d8e55785a0001c54c165acfe6cd977c5a67cebf655ef7d306682a916849b99b65486c5b1e4,
0x6edf36b5a67c45a002e6b959e7cc5a7c55a6a5c6491f82d31f2d8e55785a001a3c19f4290b4aa71f,
0x6e1f37d9ad679c67c5f9181545987f3d0fc4222c8c15143696780072da608f01f03b229c06c0005a,
0x7e57b1806c00152791e280125905412a0441143e099ed7b209169f21b2e6b959e7cdf768c6c001bb,
0x905412a0447b6096785a7c9f37dda316800b9ae76eee97d9c6290001b2e36dae66ecea7cdf66b5c6,
0x6a5c6491f82d31f394b6578c0001ad699f12a0007c9a37c5f76b46c0006c291b6b9552791e280125,
0x55aec422eba5ae7731edb959e594006eee6b946c2a0c068f067d1652d124c7ce52d95e594007c55a,
0x596e36d9dab9ae79a9bb3a99a7d93d718b7baeec168005060c595f37d9ad2a1c67c5f9181545ecf1,
0x48165002e36dadab9adc3a9936170e537292a981a993d001bc8685a4cd907fe033623f8d9df0bd8a,
0x42000642ec80e3f2dc348cd0d050fca996618d6c002da679edb704461639ca4330bd819b2a6668aa,
0xf8269a6572d938ae9a0c26a169b2961591576dc554e4b6c5548d2f0018163587555a6000634217b,
0x5056c54908a9a960522e01003a0e7372db973d615d8d32448e7b6128b00e789e4803129052f95845,
0x77cb886a1272dac5852f001527921a72dcf586cc5d9ac335a084920250aa8e6a6c50142de335b000,
0xb959e7b4448e4330bf140d26c2dd9aaf01400e33889c84bc006e165b96e7ba6eb4bd255b19080e3f,
0x1ff64152995e20cc2f90540594001c4b6aa5246813d001f37daf77d1ad2a1c67c5f94f52fb9956,
0x80f1464239548e87921a849d5711ac5eda6001412d212c7d654f603c51908e552099e495e097116c,
0x699b3549907fe3f4f4b8c7d6c001e4869b9755c44b93b5edc8681ac3369c84814252288e42c6cc00,
0x6e6474c9c05b000801e254a67640725023f0bdb3001254ecff698007c5a3c19ef7d29570d565b125,
0x95dd1002e66d96c6a5ab7bd2468d5a719f8699412d212595b330203c51908e552099e495e09629d0,
0x128e700138468fb4e00080f146423954845099ec8dcab13ae5b9dd13a07095ce80031f849c6792e9,
0xca50460540a998d18ef35fa7d73d7e000b434df4551a372df17e21a821a978a4139d382d8615467d,
0x849b3595e478a4111026359e05f938c7da9c19f139c002acb63963c546da6284ab726064d85c381f,
0x2d0d37d15468dcbbb9f17e2826a5c6bad38b9c61b967d129d10021a848b434df4551cb5f800548e7,
0x4e31f6a7067c4e7000b639551b684ab71936170e51f2931d81a9863bcd549f5d572def5fdab85000,
0x5305a0012e5384712e293a00039d253fd2e6e61a79152360e7001413a0e7641ff8d98a5f9d16ce14,
0x39c006191b485849185a4bc6c2a16c6e11739ee3b66da3a99cb71936170eca581a98e81322911c46,
0x31c0039d8306126c2ded31c4437e8b94dc569d4956eb12212f0023f8d8330bd8a5015b69e1594d33,
0x83da329df14300060c1849b0b7b5ee31e291128b8e5c50cc2fb7d49581f49b179728956ad0cb39db,
0xbf329a992fbcd2f0015f55d8a2221a71e1567ded110df7ae00c91490019039e3f8d98a56c7569df4,
0x7cd90431fb4bdc756e0f69d0c0012f5b12f000a7c79f15e40086a15755a7b4d70c196c001bbb7185,
0x607294300071dce56d49001f21b1cbbdd5bac5c74bc005e61a431f21b1cbbdd5bac5c7430002a149,
0x68f06a56d36ed2f002e36dad9b690c497258692f2a1f37553b6a5f168f06681f4526d36eedca7185,
0x672dc6a5ab6170eb75244e3292ac61606a4a98c78f1b30956c00125c961a4bdc42a1f37553b6a5f1,
0x5002f09c270015f939e2800330bf140d02c501ebca3249c979001a3324c9001bba55a38ead9b69f1,
0x39d337fe0394e0c2d8447b4e5546da12adc9f6fc332a6c2ce7001c43256c5b0007d179640724ce53,
0x57e08825e2800c06cc006ec6139d5f93a0978a000cc2f0d1407af24c4a72a603c0e8368a0e700190,
0x50615c94e71b1f36b4537c55f068e7000a87cc2768df16a5244e16c39db3641337fe03830c039c00,
0x9f4a14bd5f8220978a002d8e5544e7001904cdff80e0c2d8e55452f001f36b4537c55f0681a0012f,
0x5690c0011b4850cbbcf2628e771e1ac9525504d30686c2a0b47d1a37c5f86a5c649138568d47b061,
0x6a43c4912f56933a630509c000e8368a133001c670dfaa9c1e4bc0034cb47d15468cbe7e29871b05,
0xa9c0d1780084f2557d574945378a006298c221f338c6c5910c09e4e68c330bf140d1ec7c672501eb,
0x54079001bb6e1173584e2aee5179a3c19ef7d0796ac5e001f16a51a17ab0a980305133ad1c670e32,
0xa9cd60f40d02e268c99c1340068f067bdf46ac6db66da6719a1372f1e4dc0340b8a84d001c34d295,
0x3c98c0686c2a04d71d0c3602700111776428f9c13627e590729760a9c85e135f1569ab719c3702a4,
0x7c5a3c1a95b4dbb1780071d0c8704d00027479e457d9277dfc7ff148e4441143e099ed7b237772ef,
0xc751e034e189c790021c4eda97c5a37be956b1c37117b1e400bbcf26304d8556448a1c6d5c44eda9,
0x36000855b01e5bbb4dc6c195a1e400b087969d9f7b55b1118c8e7207f2000cc2f64a6c57d9a1acdf,
0x4d71d4780b164a291c21361a37d295a882c6eee8b42e900c528d66f0a02e8a059001f1c85abbcea4,
0x525c77d15b69059001a767ded7b95b8a4446305b2c239c81fc802270cc2fc5034648409b15f668df,
0x60403465399cc9b4d400bcc61a9936604e3002a4a6ef337000569c63b1f85c0c1360006c05948a1c,
0x370e3525ed113207f2008e6274102f08c219b24702cd80009f4d6a612d3931e466e0464b54900300,
0xa7300605b8c311927c004d549a9af352400113207f227c9869370007c5a96af1d361bbb730eb7585,
0x669a0ab700370049cd50002deb7ceb6517c5240060542370006eedcc3addaba95614dc7b49f525a0,
0xb66da670791660f631c716e1c8a8b0361a37d0c127ee8ba5c33b29552550b43003700400e7316400,
0x7c479b8c8056e0f6c1a45ed226b827002ef3c880ba7191e4006daefb94f22005e0006c2a05eb8db6,
0x4820f94caac79dc321185ec9674a24830361096fa60590004983a10168e709c597cdf6bddf46b5c6,
0xce139b19b94ed5321d65ec590001c54c165ae96a7969680ad4809f0020e84239718335a66c6699b,
0x7262327c006a9b05ecd8001eb8e7021d65327c006b4532a19e7b5ee7c46c111eb7d89f83a39165c6,
0x76a6a3600084d927f09f66da19a6a90f9eb0ea39ca3140d0dc0020f27f1e1143e7b269772d546096,
0x370d883c9fc7b25641da4626a2599a8a62a03412c749f0019b6c0d89a5c30fa958e5bb1d6d34a190,
0x27df129dab7be0f6919b6a9a79a6b80f9c38e55a0cdbb9b2f0bcc08b3e6b6489f001a3c19ef7d1ab,
0x55d5b638597cc6c6709f071530596bc44fe65efa669f19a5690f9eb19d5e3c5734af021640083a10,
0x8e43c0cf140d26c679f368f067d2a91d5337f2d364adc4a2fc6418a8d8a70001c54c165acfe27c00,
0x69ea070ee9ba2dcc00146e12e360441143b35a281f4a7001eb8e47dc50340b2283600063a690f9eb,
0x6a9b06869429df16b5a97cdf7ac9ab7bda770da4a9d8cb3ef3b06d26eca7000a757c537cc6c68df4,
0xacac5a60b0128d8259184092e6e246c0183a991931cdc000d857d8e64a6b360001f8829c4d80019b,
0xba1bbb72dd6170e371a3c19f42ee94c018100db811804466734c1d9866c4714a7001f16a4e34931d,
0x639929ace700300605b811804465309cdd9866c4714dc000a78545b71dea2018c7cea7671c38aae9,
0x8652d6dd6c002a6a52f3682ba4931d128ab9ccfe110267b40e01a3c540008e6270cc2f04a6c3f800,
0x6aca3a9950bcc69ae95f128e728c00c0181371b8466298a9175b2739d0a1518a528d2328c007649b,
0x7b6a6049358a806001eb8e4fe0cc2f1a6699b0d71591337000110267b40603a3c0180068f067beae,
0x6e23c45c4e28c002018c7cea7671c3ba6e86eedc6170e28df16a524c76c5128ab9cce757cdc11006,
0xa9a99bcef87aa206a8fe000450f8267b2696382f57f071c1aa4a18a28ea6a66f3be22037000c02fc,
0xcd35001f36ecdc8e4330bf140d1ec9b0fec01816e11945d6c9cca1011368ab0c29ac24a31f37000,
0x7cd9c372e8ba5c670cecb4ea8321c72c220b4af301800b7185c38dc3700014d9e7b55f1118e8e66c,
0x7cd24a9d9cc75c38a8b0ba6c525ae8462dcb75bbc39026152e6e246c0183a9919bccc70180001935,
0x7b67a0e5fc6485b001aa3221516400b8db6b66da165882209f83a1029c066699b8545b71dea2018c,
0x63298c81fc6495f1ac5b71dc4456c2780c70030000ca7002298a812258004e4c7256464b5b825400,
0x6ef0e614a7a9a99a52f32544b7b4447ae390ccc73faf83726d62b248020c78895001aa6855437000,
0x2ba4770110358fb40532780fe001c7741482ba47701c14c8fe000440920078a53831c731c00b72dd,
0x9c9350015f831ddc4a384d4000630b4b400afeaaa52f3719c3372a79b58a31ded040fe9f4c84ab1f,
0xe4815cde0bfd350025c4d6a770d5656ac568df45e5907fe032d935000c74d52b781eb9383ec6c33,
0x68d5a7e1c654000780707ad390012a4a18ac95356a9b5590dc55149462b269156c1aa9a831f1c5fc,
0x4b9736918e1d5df80d5a720e0aa6399d4441142a0c1fc8b228a303d5f0004e55f774758f96c001f4,
0x29d7c4a9284d58abe0c9a80dc97179705dd8d4fe000c871cb0550bb5b11844f25790ff30a0257d49,
0xaa50a1c5fc394825cd9f00135639dd8e2358f8660ce535017c0015f939e07ac330bd404d4003f803,
0xa9dc3aa95656ac500da367d7c320b0550bb5b2a946071429fc790e55ccfe0025c5f17c001aa37154,
0x68d9f67c00855c72c0bb7aa9463003a9ea1919c35595ab150a1c5fcb4b207b6f30630b6cc003f98c,
0x6d5f1569ab7bdc34d2dfa9ceb6518b5b944689ca805e963dfb785725c4ef5c800632a770d5656ac5,
0x200007cd241b19cc7496255503f859551b3590dca50a7b799f5c949b495abcf06882d371c95001b1,
0x9e899001f1c6095002d9b699a255ad14ca8678807b5ee7c55f1b0447d81a71859b0ef88804280099,
0x2656c4e40357e821d6ea8e6e8111ed6e0128c899002cfbcec16eee8b4aeaa095f1c0ef8e6310cc12,
0x7187bb1551394a7001aa37154a50956b5a97cc6cc75ab7bd64691a344eb2bb9c670df8a9d8c4a9c7,
0x29da3c19ef7d1ab2d06d4615f4e4a7001f16a71d490b04613957e0c639dd642490cc75501eb7e312,
0x939180cc2f0d1ec3006b501eb9cb120f12fb1533186981ac0068f067bdf45e5ab1b4ef000c871d54,
0xc946c2a0a74a8ef7c5a96adefc75248e86b57e5363990500331ca49461dd1c8004ade2802084d609,
0x54563048223810289d1803c6691c660015f64a137f2053950259ca70026d62872855ea71c720001a,
0x209fc92c2e1f8007c5a9c7524b16b2184bba61f8351ec29e34208701f9fc801eb8e5040bc7b9ea72,
0xc19ef7d1ab2ed66aa50ab1527aeaf33d6c13ee05308ff45db8720f68a07e57e4f649fcc246600234,
0xa62a13d47e2e4f78ae330e03d8b066001132f22b722330543d93c7e0006c70ca8432e9ba1bb199a3,
0x1cdab1cc0016615551c7199f37daf77d1ad14ca8719f15995f40cf964a133c5fcb1605544a7428e2,
0x84dfcc81ed1cdf16a6c5ac924184a7395c759f085f111975d3550b94b62da98031cc0068f067bdf4,
0x2ee05629791b4002f0c0550be461394d4bc000c822b0a938330be72300008d12b551c22f00057d92,
0x3c988202e526472632a71981a1b1c32a2e9ba1bb1cde42f298a870568f067bdf46ac6d30154599d2,
0x8f2474a873ba4807c55a6a6e7492e513880003066831f492aa2ac80001c3702a735b121cc0001aef,
0x394b657899001bb6e2a635af3021e0460635527d72c99001889b694629e26120090444114261c1ec,
0x265a3c1b1f4f4e05595e70c6a206a2264006edb8a551070cfb5d8e0001f16a5ab7bd242655a71b1f,
0x5da56a60b60dac502c0d8b62a670ef00087305eb461e0388004a12a789848024690565110267b657,
0x71af3490ef80b02439eb6e4447b6464b4ef001e26120091a416e044099ed35a57021e09f66073c1f,
0x83610071beb99b6b959e5bded800447ade2c08f50006c2a080264c8550e27d15068dbb7c5f8a99a9,
0x54518495e03e62f480042da7d8cc153f800679ed111ebc09e261200904420716fa603a0da2b3dc00,
0x2d920ae9a0a79825705a16800180caa9a766082740c002387f55102000945516673db13d10382608,
0x8145a0012b789848024191844114266e0fe4a9028b1e046108506579801f95903551663d0fc5450d,
0xa79452a8f5002029b5cf5ecf5001e43d5863dee3b96e6b9dbe839c6ba45ac09287ac945516673db1,
0x465963f8006159360d3e3f00003c1389c0f002da67adc9e98564db94fa4660cf7001543d5a1691b1,
0xb5176918179d8410643410e037f2008dc71ad40f7b8fcb7323b6cfe63d5d555e161c55af9020013e,
0xa100e7d63c03ec826985c8c07000fe63c5564d625109a26800b715d556db78587156be1540073db9,
0x9d8382183410e037f20095f2303dee3f98f15407003049e9ec9d81205e419183f6e2278b80701279,
0x3209434e187ad6aad8988e6f3180331f296a791368089480f701dcf6e502b5246684b905cfc85a2b,
0x1545eda175a0226800320d38627a109777f1d69da50b504103c55001be83a107198646d28608f5,
0x684550001cbce0e861c6323155ee20758f700296a9a9e681202b6aa6209a1946083a390cc7c15455,
0x5d5040010063d020015d555e161ebd400005517b749009e8f70011b4a1823de9e156106fc657a954,
0x19162d754340080e754110264d0a6458b5d50c0011956219a39e142800c8d02465020019663587,
0x474de4bf233c187466bd786515c5af37800555595a0f03c00064d0d5610a4126c6660b805e97852f,
0x100de1251e9d89255288219cb6fe2b455c901c0060aa5a79a0480ad55aaa2d4f72446044cd7430b6,
0x8017737e764961c4889272d541240001ee6b96d9679ed7b8447ac55618bd83610072965bdfc80192,
0x5bded7f0ad110df731eb55aaa2d5889e8de6fdbc4a855000278615cbcd86836106fae6b959e5bded,
0x682e54819e7b4ad088df73156c59fc2d67a6fdbc4a8b50020d842a5071bea5a9eb99a0b96d94819e,
0x73dbc5ec986b0c8848f7001ed110df8e4339e9b944dcb6f154261ac3221237800071bea5aa6a7ae6,
0xb9ae76e2e93dd2a475b973d2c474007a895862f3a79a17c154c108d9d91d000f77a9a46b1543dc00,
0x919c64759e7b4de110df639cc8e6960cef38626c669202aabc4bdea881aa154006e5bc44d2f002e5,
0x5bee6b94df001ea2d6f3109eda799e686e5552e66b1be4aa41250de00218881aa2d400155862d60e,
0x475ed67ae5b9ae76f9cf83a46719b86e6e94b0f701c00110428624154dbf6f12a4740083610071be,
0xc58556e61a7a8d766e7101c004b14c4609d11a2915400610fc12400bbc076104960855800df618de,
0x6dad9b699e7b5eeb9ae7b70447adbe3ab0e83a1064d8571986536e95ecaa12891a584990646089b8,
0x3ab0e83a1064d85125c653641ba57b2a840a5822c5a0c6b1ae4852a6aa18c12761680014c5a01ee3,
0xadb0f082769c8310c1ff37800111cc8e4f51f09d00120514f924400b8db6b699e7b6e6b9edc111be,
0x2de3327400551663c49d0012a244aaa5aa6275ed67ae5b9ca4baeec37954598f1244001f0c886239,
0xbaee7b959e66a6c290007b59eb96e7ba6eb3deec274de18128a998464203422468fc3477d186e05d,
0x5ec083c66cbb19abaee5b9c91001ac1807c84a02832a677d84c58aa18e4662920461b8176332deec,
0x1807c4a891001545ecf1274002449d112390ce750d0a4550f56918473190832968d8422a98a9f520,
0x682e54819e7b4ad732aa4a1881949a2440083a1071891b9956b959e7b4448e4339b19aaf2aa6209d,
0x72dbc749f4a557bbddc32900086af277c9a0005abbd52244278615c168006098e2441c6fa96a7ae6,
0x154291522de1a789e48028a10ca4001cb6f1d27d295bddc470d7b2dc00641ff80e360c98a9d89a,
0x335255f8d33d667420007bdf968cfc0021a3d552641ff80c3226a763dc00789e48012510ccc9d8f5,
0x803b9c628720288ba3502d390019a6727189c20474002187d8a0860012146d5c7c9ac32a7611443,
0x3a474e4005042b8a1c80a22e8d40b504009d541720b288a3502d41002338b88502e289082850400,
0x5040068df37d8072a007001f27d295a7ca8bddcd70dd5ad9764eed6048104753903e31506719cc1e,
0x549e42408e7f22c0c4077c9f42a2f775541181862f60d841bf446176e4894e4890020fb49c46ee95,
0x5a5df775be90a53099450006061a106fd113188e7cdf637d390006c68ca8a7f090e8d68a1c823800,
0x649fc4e4f27118c845c7445c15146c68dd52a141a89df777097ae4209939001f37daf77d05e71879,
0x2a19eb9562618df420003c98cbee11ad969081be8e6531f1620006c68ca8aa5a06992452400226f9,
0x7f0df37c0009e18bcd0833d25488cd7b1ac9d977329ed4e61c7915282a91649fc0fe2cc25497cdf6,
0x4e52a6fc7c83a39718de110de001ac182a6072f318e18321288498464203919df6e5184e40064986,
0x1c7741c1b4a4377562001f37daf77d0a801d52638de3c988beeb6321aa0689f854de0018237c5a,
0x80e750c1410012a1f0c834e18ada9744ef3c3dc336a76a9ea8a55777b4106ed62c0e801cc2591c73,
0x83a101b6539a43e1cc0086276c3d620007c320d3862b6a5ef3c3dc336a76a56026edd058941461df,
0x27c6d94e690f87300141862b6bcccb70dbba55630009f22a0e8406d9a541000736b1414a0ca5889f,
0x620735496359e18adaf332dc36ee951cc000bcc86a89f939670018e58c736320d846a770eb6321aa,
0x4a915240cf619fc8020d8403158e76114327ad0c35d6300177bf43f7b62cc08d7b2a7104163000f2,
0xc26005dc3f7b627049680016334c94195eb841138e4d7781860cec8b2ab373a7ac1010c267158c00,
0x7b62c040d79c563000450c9eb430d75bc00250657ae0e842395a04106c3489e37049ee04d6c00276,
0x35a28721630020e8402061a394a87c5b0005496370eab5b12a45490619fc8020d840315be765dc3f,
0xe97200218bcea66ec6050ee6afee56819aa5ea96216363962c3e695dd6c1952a454c6649fcc243a,
0x83610aa6945c9522408a7f2009a4315bd040bd0c0ae280a249409934290d5c80063992c05fcc3e28,
0x8a1c85f8007f2000a90c0ae280a249409934290d5f800bcea66ec60b9abf4a915b95a0668c6618bd,
0xc8d02af519925e1401d90a25177a7488d2304c0c696475658904c0064d0a4350a0017e0e5330e8d6,
0x83610a956b27f1c18143b99a0456e5b66a930d9a9a5040be595f845105eb89cd97f2009c42a4310a,
0x7acc3397284cd519a672a619c09227b180d084005488a04d2a84860792a554e0e2009904c00618bd,
0x841864aa124a0604e5904ad84c7dfb7fe03a9a9ca563f8da0c0b13d77c63681c30cc340851849140,
0x6ec60682e64a915aa6e561a1364a0d7f0c30e99a09669c043e7ae2807c198ee376e47a814190020e,
0x68cda7d1282ec2400211a9dc670df608400420de1b30668df42a07360963321aa5c8136382154f1c,
0x77c4e8f44e002b60847a0012146d5c6418a7fe037d432a56767109a1cc006209f86297ad8216316a,
0x308854444e489a79983f03c8a0140a9ee37749dfb604e002278c59c22800710ff9ee1e5997300ddd,
0x8280a0fe2a8b19c0f632889c8308000980f08c0f0021eb61d221400081ebc243daa5a00d5248a222,
0x5aea9afda01380030922a45c4308007cdf62a05ebedbe5a45e001a7304be446a96808577cee8df1a,
0x7b0e69d87a1786cc19a37d0a813a95a88170eb098b0d60fdc890228054240000f30820139eba9b09,
0xc2628359c817800a56a205c3ac26463581572228138000702409e181ce136498c7f20d8451e10c42,
0x712910a4006808577e753b8299ee390343b0829169cc1829110ff1a8b22a0f59c8a22e720290003a,
0x2c7e515dd2c64202c00444b04147e1f80088a2e7204e0006c68df42a04e03c29aa7092f9eb48820,
0x631fc7fd1e1e843109ec7b4e69d8300a5f37daf77d0a867afb1e696599df749b19ee0a0fe2c0f44e,
0x4a8fb70d9062b1f59a6a8d871121560a400862f302d88a5eb61e9a17198c7da6d3680b0007384d92,
0xcf149b0340a5f30699ec5c951ca1584cb88140b0030668df41d42c8a3287f1c80d592442a9a8128,
0x21cbb7aea90f533090006308239aa1439a12ed358541a0002483a1002c271b58863a690f9eb8e43c,
0x35c7da519cb4a7188edc013000b000304878e42fc502c9a4d70f11844e28721174b8ff0a40006928,
0x6c4711296d06800bcc247f0310b1eb111400ecd6722280542d8e024003020a61544564370956c6da,
0xa82d303edc28c2400024069eb8e4290bd119a4d7068000f8879a5280bd8c069fc93821aea989c495,
0x1103e0ec8735a69091c85e6283702da52380501400029091e478179461640a400854dc255b1b6a94,
0x8d1591dc108c00620cbad9bb70e950680009d8827e0e8406d050458e7140d014001ec0698a0a5eb,
0x91e27820045712c25c4a8823002d8b49a069ea9848be090007ae2c3583b0fdc88a01590017a5469,
0xa55bb5b424789e480125c482569cd691e4c2cdc14f66308c006ca1aa29e40a40074966b66da3a423,
0x542e8d4230018a08c2300043075fc0ca371b925935a70b0007b2765dc29739d208e0d63121c7dc4,
0x10c2c7f2100ca5006c6e4964d69c0b002765dc2346d1e6320d844e6791fc8021e1343f4462c70486,
0x78b1f80209820e54f55e6eea6a941cbce0e86080050003c80b5480714df27d1f373414862f306823,
0x881e4781e24624169f1c54e09821a06ed3daa55e2041b000bd62294681a12ed248492a4a12b790b7,
0x42902b7b238dadf465890b00008d2a4a0b78812b78a0006c1b001ce881e4388230012a4a0b76131f,
0x88c675787149cfb4c8b20ec2d8da6a1484d00193118504c43b00102b7987b7c2d002719a410412ab,
0x18478a454bc5b0b0d707915135b15ed32722230eedec8c2db7e3661d894642c00217950120a2ab,
0xec000b6df9e187af5197643b0002c4447d35e239c6690310442902c8ebd465d99d2780452f8ec2c,
0x558f01380064c50435264a55860c5f5ea1f625d98f2739d01113400b7b230ed7b558f06c58781902,
0x6ed43682e689ea9b96d9b6a342f8827f2006682a0b1ce136dec8c3b6104e61d19409898d81b002df,
0x7891e14c006b4a87c8fc01c4d001f3afda37bd826ac850b000114417ac1b61a0d842a50709fc701d,
0xaf502625d98da739d1840443b91dbf03128446232e83b0002714c2c879a02dea9485222f869001e4,
0x42c2980879002bf6819aaa6940e5ed61d19af58f765349ceab040730006960abf6819aaa69461d19,
0x800251cd8205a180c443108795ed3463d1961d8da5e72680377ac2c4ede007de469e6005800749b1,
0x45dc825e2306c00bcc4310abf682a9c245e900150dc0009d1b48618610a40b00083610c8c1c0edfb,
0x644fe63e787649bb44370020006d2821cbb08debaa443c241b001840de1806c237b12ac7cb79f4a1,
0xc6bf6829461c37611e20ed345edd26c5ea0dc00645196258f8d83b00128305ce80a7a6c57b4d0eb,
0xa39e11cc00738b74a84e000238812a2dc37002de138166182c6081b0dc234a12a788b788016002f3,
0x190d283b0f7b16889e4644b09b24a56de0b811e11e4001c55e204679c6691520d411854651f6ea19,
0x1cc00611e27a9b15edc31cd4821deb1e479001854360d1e800534eb6bd755e85f47d444a58d6a0dd,
0xa4d47190790007308e204a1e21cc00bcebfa99a066aa9a5079808fe6c57b1cd27535073ae785d58f,
0xafd0b608730002c139821ce0006e10a941c562bf682a91e443c25eb21d284ab1f1c4815781b00023,
0xaa6942fa7a1f57a61c79465831a40017c644a47d001870ed19866927859d7f4790008210ea968311,
0xa8822fa0061e7a4647960c16000311a4690017b70e951f57a5fceb1cc001ce001a582a96bf561a0,
0xb6952135f31b30668d9c7bdf46ac195501664c7a06d868401c1cdd21a61827f1c54da05607daa57a,
0x1a40061a10071be5adf6a99531b1a37bd82a569f6ae1e70cbe5ed256c5e47f81b002e66daefb96d9,
0x7fa02790e23d1848252ac7d3d38151918eabbd530b09806c006b5f368dab7bc79001f4bddbb70e95,
0x7ab1f329da12a6f04c0009d1b86a183d47e0001c54c65862a64a1823d61a1f4005857b749b106dea,
0x87122495ac791fe04c0004dfe6b121609aa862a6bcc130007d8407e60aa6bce18708c86a92a04ee3,
0x33d274893b495ac345ec9d9035dded44489b8db92884f66a73914481200004d86842a554e18608cf,
0xb7193c387a53471a7ea9125a0915242ac7d001b86e52e4c8d313c0061a10a7ea507153196181c582,
0x6e4aa4b055a59ac34c2299f1604c007c9f41a4a8bddcd6ec1b04dcf5d84813c7db8eef06413002da,
0x3f01368c077cdf654ae3b66da2a19e7b5ee6fa0e840eab704471986614495ed93c3a4116a46535b8,
0x13c7d07065a992860981ca47e00210918491f4006f9c683848001214a98232218a9af306c0005879,
0xa9a18608f5849ae49492386765dc8d8022cc26d71e08f57881000ed6ec1b72e3ab6978b71931e848,
0x2580400c8634c94496412488d9d80300148848786b95e4ec8f19e7121800070654a92872dbc75553,
0x62474c49469c45400c0006dd500d82a9af3860c86aa127909900c0009d1b862a3612f33d646a9a9b,
0x841c6540036f1214a982320d3252187ad2f44e39bce461f5e035ebf612de4d2c866adf644eb3f96e,
0x63da272a787a5d91d00044de035ecab20109ce7103b1206c001f95ab99b670ee5b66da5499c2060e,
0x4f89b7654e44a217507e002de4d2df645873f89b766be1f8009187d612de4d2df644eb61cfe47d6e,
0x861eba8ef30c704afe7a9d99a06c74056260127320602c09b51f8740018423641204001f99311985,
0x68d637bc86001f16adefa8e26620049cc7e49d48148748d990218001e15e23c679c47e000c834c94,
0x6561819df11e15e18000219e2802412512ac7c607bda3656187c47823d5e218007a8b56a9b405486,
0xa606a578b64911752cf61a800a9abf668865498e642699aa368fc520cc7c49e6c4a80e181efaa1a3,
0x61246182f318e18321aa4ab1f8486a4ac80790991800054a0c6399080e3f0d1df0cd18501eb17533,
0x7c5aba8c6a5498e1f2698e420180002506a8e47c1a8001e5a358cfc1d0007c5ab7bea31d1881a800,
0xddf80d9000c0086074bcdf1a9abf6adef6f19aa8d8800d8e5b2691a8001812832218bcebf66874,
0x1e4193f060001c67d86c6715070ca81806a321aa4a928849bc612a6a669591863621a36e5f1461ab,
0x9db098008d1d0006399080f0f9a6369a8671495e1e127abc7b0ae490a02e8a06a0020e8400300c00,
0x826876b85d002761d1eb5dccc236008b0d6900930e8e17015e4607b176438a028174001f8541f800
]

private def ch_4_2 : List Nat := [
0x68912addd71d000b7934b7d870ec3b00032c3c9263a87825ae1d0008346a5487ec7eaf7185d0c892,
0x8a8745498ec3e697b30d19d5e1e0f3c7d4d3e003000747b276c3577235ed7ed87641755818f8059d,
0x181f1569ad7cd9c70dab7bc0307065a9abf656184a92866aa30c5bc611881743b64d855614719050,
0x57993175f1c19a349d3d174001e46a1e1426152761dc68397a56064499477648b3e5e9601af17400,
0x311af17a00962800fc207ac11282279681e0288b8ee044f05e00184641fb8da6a6285203aa819c3b,
0x3f1a3681f405ea9a50c1138756203b809936d05e83a390805e00073615918358b5e86417cce4514e,
0x578781906a718f94fc779aa441485d001f849cc17387780a4969113ae1dd1a8001d47b7e064001f1,
0x7a2872117441fa14a7c5dc5e17800589777b672679f3afc6c671c36685d4a05e1e5ab7bea362067,
0x4f5481d45e92590174002a06ca7a967d9a02b520190007cebf655f27d19cc199a682a973a690ac3c,
0x622aaa51a01740017597501eb7c4647cebf655f4c199a682a913a69a502bc260c0f0678a1b457828,
0x8a08a0ba35924158342d64c46140734518b17d7a058005589d178005498e9d70f7b05d569561e49d,
0x5294aa41663a75c3e699b02b179c319d5e3c471520c11d4877ae3906cd7c241e8012e461c838623,
0x1ecb290c5f0018e4ae694a3027acdb0b400ae1bc691ea0ac001e4fc134077c9f47cebf7359c669a0,
0x7c71000e2541f883a113e5581f94d3adaf5d60163c6a00128c09eb3884436d507e0d69a4937015e,
0x7bd9aa8d880ade40b45f611e27ee000ec4264c7a1a92a6907f8b1e01c5c6c7c7823d5e0580084661,
0x7c55a6b5977cc1c839ab70def71aa472f1f9f45417400bcc31a985d059f1569ad65df3afdf76adc3,
0x71a0e7cc1c1905f001f6c7c6c671a32a13d5786844097722231a8004ac4d01df404df37341417c00,
0x7cc072a152245bf75a0e719c75ec6a0012a4a184174793f0b79f62017d52641fb80e366285e1ab06,
0x924670799057a35a30f105d4b0ed934f0736159127a0d5394a0418b6bcfd7f6c978c2a00306735f4,
0x7d86c68df42a023305ce2ed529f620a529caa58e1d5880a85e502757adc38e5dfc7118669dd9a66c,
0x316260a8006387c9a6390801600003550168605f0a9f16b5976a5f30720eab1502ec03000793f06a,
0x6aa081a80061182b985fb959c0a82a001976a81c8496517c00862f310c8fa9a76579bc1de7944097,
0x1d185278a0abd4ac24e18b02a0014d51cf8c3474002de4d2df63d8762d191c400c7c2a0a800170c9,
0x1a98460ae66d85f862e5b66da54aa3bcc43109ec7b6a6afe766f0cc9e6086d02a71a0e844541c593,
0x6402a1a982b985f6dae5bce185505d0a800170c901a08551a41a80060ae66daa6551bc6920817c00,
0x6218ac7f1d084ae91dc0440fb5c2d36932531c6b359010a80060ae66daefb96d9b6803174007f1ff,
0xbde2b9e6c54a0ca09ccc931d6280dbae321200d0015a70c2a1745c325a901aef4931c83a103c9c6,
0x4644b002e54eb08b9eee3968246aeb1a05f00154bb9a472e129f408011ed8a4447ad9c8e641b9433,
0x549e420099034006412b7ee368318a17ed9b6adc64d85c394d538e51884b7b58073083c756061d89,
0xbce0e862466a5b84900db8ed9b699c3aadc64f0e3a04c8a4471194c03400035aa18ced8492e6e44b,
0x4ae6994c3e03400548c017c00551a472e125f072b699cb70966170e010e39f44b0018460aa6a941c,
0xb730e60509bfa10c4c1d13e450a8000a9bb0345c01aef6a55383a103c86d6231d12daa1672517d8e,
0x1e2df5d02a0002a551a472e1212d5278829800430a800641ff80c3226a7612c003dced8ead9b699c,
0x12d9a549244e0293404f001bba982ab8ed9b699c3aadcb770e64d81427134defe834437f31f6458b,
0x8b3090f6d78988f5787716517440a171a119cf1203859001c025e7303b1291eb51b8590015472e7b,
0x8d83b0c80e64d819d937331858353b0419a9cc0d000f5848af4953b248e17b19a9d977235ed7ee00,
0x4a928034278605cbcd840a95ab99b670ee5b66daa8d9c13cf772dbc756a6a6c5954990731ff80ded,
0x6f1d571e3a4953b91978670d5668156e5c39da264ba9b5dded011c09cc0e8da47640265488105400,
0x3a993c3aa660729bfa0d62edf5f6e9054000555472e1a12d520a5e280043054003dcd31960e841cb,
0x1322911c465304700218172f360ae6a99bb0a80009d1b48618172f361015b8db6b6ae6b9edcb75bb,
0xb9d5283075a0b247e18a122eb13000b8db6b66da6702a6a71c01982b99bb3aadca9993c387d6e0e8,
0x5114d464fa16400642828da3f62875badf87184f001a472dea9f408011ed8a4447ad9c90639b95e2,
0x2d83646ac58b504166dcb6c62645555746f144e443d2326c260013617c620011f464fa17c0064d85,
0xb9c4f549e478823802417e0441c0260f8937b44835951021e09f51873d643be57982739a41f95a98,
0xb3c26b66da672dc64d85c384f73e7d020048a4260014d12a7d739b97e14c351ec118a68a84f002e5,
0x27da30087b4181004490408002d9b699cb71931f585c39b813dcf9f4080122913000612466e04c,
0x542ac2ec18001bba9af30984cb96e7021cb71dceb3df8122eba0952793027ad0e111ed6e52d91818,
0x548757e150122b2684351ca286703889c18000700f9529a58e1000044d18692027ab250980060818,
0x2853f098006a4c8c720e84124552ee060f21b58871f1d2c026101eb8e433c502f0d2699b0d70f012,
0x7a8d31960e6901606d520bc0009952821e069da444c2f0018e642699ae758086777da76d15e52c77,
0x90c26000652520e548160d0007ac3d4ce260bd541960e8401654a7920404c087dad4710cc000bc2b,
0x6f1bf839502d1ce55034059eb5481b034000cc345502b0bc26359527008736df85426924d5e1ecb2,
0x341511eef062181702abcd82b96d9b6aa6671bb56abf00dfc7fdc36684210ded7b2a39d9880c026,
0x1520d05a237203635816000970111791a45285ec074160008708deb10f09054006b4797cdf76adef,
0x6c6a6aa566b66da6ec037f1ff055904a003000137f2089e5a16c69caa57b599430e4154a928c7d84,
0xbddf42a05a05400c19a36ec69a997b070fb919106e0070004d01df27d1f3734140582d0ddeabcda1,
0x861621530949cd68b1c00fe489fc5206c0083a39080180012a4a190611ff8d85d6280701c007cdf6,
0x8628cca01707441916270120d1c45464c46141271cd1443c9e3e94e00c0010f0908c00114200fa11,
0x2a007304bb1d694a72a9621bb50c5db985e7f1ff9aee5b66da0e8397b590809b10601b7ac3688c23,
0x1152050160100001cbba71bb176e67fee56419aafc1cbce1002004000035498e9a4151b30668df4,
0x5500b0b18200c4e2ddd27d12a68dbf839f671dc65ec0300003010a81346c05403001f31b30668df4,
0x100057c0709d1b861907fe030c9779d8080000663a185897701c00b9ae7120eaba57b01000bbc19,
0x7d0a81359e7b5ee11008b985a012dcc39be3aa1064c7d614496e5b853641154aa34daea5a6708b16,
0x2e6b9edcc38ea6ec69ba5935f57b022a6609814dd8562e0d02000070631f4e86e008001f37daf7,
0x90e356dc0f91ee14651c76e1b874ce03c004a928328150002746d21860ca6b276270cd8492534c14,
0x34c7c738166c00f03c0083ed57719046249774160019b6b26944ec1775dc7624952e23bc5c807930,
0x9a5c8060d64400a08e001a23c02400b72ddc39bb1a695a9ab66058855d5b01d8e58b0f7b057c3415,
0x5c097395b74088b480a000093b1b005809002d2770094614b56c16760582ece266e238aa97aa573,
0xaa2d2158140015f55c1a03c0005006862f303c0a57d570680a000076396958b0f7b1c30569534c7c,
0x4626a760058a80500169be9c37724aa551805dd888dc92e697bb5281d4090240062088ad9c31a4ec,
0x240001a18bcc0f01d8e7b562c3dec0515b026dcc39bb1a695a997b605d26c05783ed57724a641da,
0x48618bcc092221a755c4b6295681bbaec24738030015756d9012dff80dd20c9ec5ec69be9dc92925,
0x6800400001009e579af4bd6f679de8035f13f003b8db6b66da0106cc19a3671f42a0080280509d1b,
0x2218c011bba540533d22871c401000879c448aae214be682a901400ba2e970ceca8ad22f8cfaeed8,
0x1359e7b55f109fc64804001f31b1a30115756d9284dfc478437b1dc83efa69db01a5225edac01000,
0xa998115e85c35856620da258b1d4c17397d059b0020001359e7b55f01c05000278605cbcdf13f004,
0x68d9c03df464a1301d8e7fded58b0f7b01456c08be9dc92918762232e4baaa404002dcc39bb1a695,
0x1c0039cd85495450567018001e4fc1800b55005002e36dad9b680401a18172f37c4fc015f31b306,
0x7dc276a71c621241b421a9d5aacac56ecdc186980184ab946601d5f29d8e71e6994c3e01000790bc,
0x3c4528ec739d046278a04580500001009e579af4bd6f679de800c04bbcf26320d844057c5ad171f3,
0x155204dfc208050019263b0139c5e7f1ff9a623150390e8257b4710f8677ac0c49f2864d5ec481d,
0x4be4001c00134645485e0180027d977c4fc181540144d1915217805001f3c45957c943c199a682a9,
0xafc6cc19a3669a0a5ea92f807548137f0820180064a13638e717a347f2695883908deb05e2c06c3f,
0x269588675dd5e1de6a14a366100735c1e9791369008001eb358207024801c001e4fc18154019f3,
0x539e16760b02c00025eb35807115c02c8529da351dd2f9e00a000d70791372da497a06148779b809,
0x110090010c42832c8ebd9d85f465e1231710300019c0a5780a001847883bae1931e8fb5605f86519,
0x36cf97acd7079184ba542fcb20b828c3e28024000210403067578097880bae05b72c080000a025eb,
0x5dded77919785239459d0200019d5e1ec0969113ae1e02e96f7ac448b0d60e1c08a2431d80900259,
0x39a9dabd18364b98b0d60e0c58a009000be209fc800311f80849dc602669431040c90a9d934c8ebd,
0xbf5112e8c635e288b03802c009a50c4103242a764d323af5777b5de465e148e516740a0008210843,
0x316608a0b9020003641f98009000097f2000c47eabc081940a0327602d77020005bcd14600c00276,
0x1c200e1c08a0288d6434bc7b49c521de7801c00020be69c84a76af1f9fc09443398098b0d60e1c0,
0x63c0a001af6754e02000548085506533c907f2000c47e0300aabe7619d77bf55e444c635deb8b0d6,
0x2d542e8be461112b0f98ec081180a278a045805000cf3cc080289e62ca053a5f4180b0015880607,
0x64a13638e77f1ff9a562c3dec15011109ed1c467abd935783a08deb1dcd6081277007b90c7689a28,
0xc04618bd8361007182a996bb99b6bbee5b66da01618019f1569ad7cebf7dd436adc37bd9aa8c07,
0x427303a47c49c035807001df8dcac445dd9081f35a386e1c05680600001009e579af4bd6f679de8,
0x5248ea542370e2c0fc08584b75ee0a6c4080006531911020001e5ab7bc06871cb755784edc366a9b,
0xc38ea6fd936070d53c080019284dfc0944210ce67b4a99d8081e5ab01def01a3a87007001f13f1a3,
0x920124740a001526dae6b730e605093456172da47f80a00043399ec54ae36dad9b69dcb9a1c6fadc,
0x8e9528705302000b66da6700a14ce1871d572d3b585786689270e76a8e9b5dded0422c9c6730780e,
0x53df1454506ae2ab35d8020004952201c085adbdb99b67915201c00a94087f20004df16adef02ae3,
0xa4096fdcb901156e40b00310879cb02800549feb8db6b66da6fd9cb99bb6fadcc38eaa7d9368dcb,
0x6acc17c413681fc2142510ce614c099da8a05dbc901156e408001a37c5ab029e414e004782510d84,
0x6ac0a014007bdf4a7ea96acc15adf1446e66d9a017885775df9081f700d6024000200b7bdf4a7ea9,
0xbd6f679de800c04618bd836100700509e187cc6c01ccf584be69c0864a137f11e09442025a37c406,
0x402795e6bd2f5bd9e77a00301186840056b4a87c46c135f66fae66d95237c0100001009e579af4,
0x0
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1209 90 0x7000000000000da00000000005ffc00000000001ff80000010000400000402400412000400028020000202002b119022038900002001a900321221230100102d80122c7952ac00000000000800000800000000000000015401154011400004001001100400001110011101111028c203223c20000000000000000000000040000008800000800088000028a8080088020000a8a0880a888880808000136013214c4e2b00000000000000000000000000000000000200000200000000000020000000020022000020000222308800870800100002aa96000000088a89a60000000002a22a2abab000000000808880b24a80000000000000004108000000000020014022800000400000000015514115540824824821d59dd9ddc082092082599ddd9c9c02082082095555555544404440000b24b2cb2e920920a57ff5708088000965800145845145960165904900abba3bbbaabb8000000000000000000000000000800000000000000020000000000000000020000000000000000800000000000000004004920920b209248208208a492092581d999999995951555d11515001111808808008918880000010089400001d5d514519591191d19195d011191080809490800015d090891414948155d4908045d484817ffb9fd7b1effffff7bdc3
      ((Nat.shiftLeft 1 130, 0) :: (0, Nat.shiftLeft 1 129) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x8ed721d5da17e3c8f520571607863e0023e4250d480bc480002b5716f963380a36b601109a610242,
0x5801c1d52c4b629498d84c52b8b60d8b13d4ba1d8f8004410c5c8755716078643001626cd6d8e902,
0x4ed8a63226111855da4238ca36b442691a60c440804328023e6fa2f90d5456a316a5ab78dda8a15f,
0x6e43873c447681e17d598223c8cc648f6344823e00176201852000040a435c8755515a77a4200225,
0x378214f60d062091800c7f244000808f98d62cad621718f8005ae3e8ba3a4763040a428ec7558963,
0x8cc128d093255e5378214f60d062091800c7f093001857681e17d598210c8cd608d1ac24c95049e5,
0x8c0eb746442dc44731ce24d5a6a5ab0a1d8244d928dad0f417691de0b8930010c581a96b01e56608,
0x24077e9c7000d3619473ac002aa3e344d751ca6621785ed715ad63409be71c755d5a74ed615cd1d,
0x73000551c771c006298c11187525476f9d05c438729be0013b8ba306fe31565a96ade3052080681c,
0x5cdf67982f744000795982233051ac8d1e504895040de7f93d0160d254005d5a778173055ac39897,
0x5c9c74315c255a96ad5f052348223307090025ad3793d8400e7f8077454951d45381be001877c83e,
0x6fce87295c255a96aca76b55f0503e8d2088cc90024de87d3d18e107f00e240006f93b8ba30409bf,
0x564900023c8f52048000785e00a0de001856e844254006f9765e1851118a6e93b71e2e1f0388c10c,
0x3a0382557674044629cf4ee2e8e8a76b63040a3b0f9721cdfd1bc2f79973371753795c481548c5de,
0x4fc9300148649426513f6659e590933ac906e97862e2e5c58c4ec900018d5f1496e8002416258db9,
0x6c9be001ba5e17b62e2e5254b5c5884d9ff5bce62a1ad514e051d406419b001354d8f54d8006519b,
0x6b02861dc351dcc621d0105c70015475dd9774916a1ab085a407d881a80b839c61685a0022e5b538,
0x518eb64962591686fa3a40a3b5c97569d73399c748154169dd4e0916add207d8802c5a0015c78097,
0x61dc3515ad055882a23d0015475dd9774916a1ab085a40781f620726b40b061c6854088400064197,
0x3a0a28f80016963344e8381628f5715b5886c4a86b4a08f4008e9028ed725d6104815c780976b028,
0x73c386d8a0289ad9140061dd0515ad0e0a26da450004561d456b4431c9a4910005b5be6c563281ad,
0x649645a0fd91987759472c9d08f400110450edd56d8b2281ad73e01288a439a46001633a24491444,
0xbc6f79973398dc1697558cde8415c4805a001ad804a7294e6914008f4d738d628f9029159065d46,
0x23d5258661d6211045629889143e169be8f97158cdc3a0a55bca7225fa168008e9028ed721cdfd,
0x698b28297309dcd18d085a5547646e4050f4984b56ddb498006fa3e58ce0370e82956f29c897ea3d,
0x88d5d8f8004e04b7180b6a41403a1985d5d8f8004fd630e1923a1b6289ad28144380dc3889d5dda3,
0x3223051a90621588556030008c1d28c556854186a41403a2391c008fa3074a3102da95581403a07,
0x289ad2803e380dc2757768da682a185cc2718d3d420e25505c2c9d97342d7da3e76d5b91d386c9c6,
0x19b16978030d3618eb6414003000589766149511045629888f526641975187c0ed923a1b659168,
0x2a1ad514e03d4a6641444fd922980034d8633d50524d75e05a40a2e5c56f4d9ff3ac005cd7569c5a,
0x8550001443d46f5160061c333795c4315455c5677614245260022e5c588115875254b4d9ff5bce6,
0xbcde5710c55157171de85418378002a072621a45410c571cc781c325c286b0a80015416da8765d7,
0x571c7780976b2130a025740a60016a379266493f641c74315455ddd245ab85018378005247361e00,
0x584d6700b200dd559e348cd5681e158500f070097e8a8001782998b4097516972398a86b4de8410c,
0x4315c75de10a1e42a13f64944388b2755672f5014e1c60500e88ca80019065dbd5183b4e1926da30,
0x371732a000380a01be44515871103e629cf7f5f60cde60c0a8550567781e855568c6218c1352a000,
0x498005a567534d642c4b23df13385737800459692f4d6404b22f4002a1491cd871103e7f42f1bde6,
0x702304063355a07095e07906b03db60da1883835071fb854032a000648bd37938718bd000fd754b2,
0x5c8a86b4a728872691a510843541885cdcf8050c571d74996959cd68d0b2734bd4fd906f5460fd38,
0x6d1b110973519cf649260fd3f5854b59cd67b6342c81a06633736158a0364ad2c838d84b4bd00102,
0x371e65ccbd000e0910bd1bd4561c440f9cf7f5f6498334d44e59de188c142f4006b60128872691a5,
0x4b0d829c00380fe230493fe15565ab159ad16cde0011043172570bd524a71cdad61c440f9fd1bc2f,
0x4b0d82a0003a0a88ba258bd6d4e2266ddb82f5548c55659a282e0b9378a7171ad8552b061ab78d2d,
0x1491718785444116450f8186ade32a0bd409721cdde7f42f378008ba258be268c6282f4004ad2d,
0x172535ad66ce61c9506914d00173695a7770321620166c00514561bd87854440f81e7f5de0cd4d,
0x22c4e7f94d0015455cde38d4d40a2e8962f5b4bd4e2316ddb82e0b93f88c124ff855596ade32a0de,
0x53472910a269588805b45cd4651d924fe07065f17c80b53400399735bda569c326220123ca43ee12,
0x1cd87110459143e7f46f0bcdc799731cc0038cfd535451bd871103e7f5f60cc4e786170514d001ad,
0x781c6adf2010077e86f002158855666c000781c6ac1c0000e05217540008b96d4e1b85354d00149,
0x66c6200e19040127f945001451bd871103e629d57f5f62dc33799e15cc3053550749384d5b800d9b,
0x82cb8118ed3c09e144a94449e0014581d3f6492215c4b7c545001564893f642118601909d3d7b5e4,
0x2c9e001906d13f489568a15382cb8118146a4f013145001bf6e03b6d836515476413f489568a153,
0x28872621a4696011098a5cdd5498952798770d4723d45278002dcf627945519476493f81c197c5f2,
0x7b46227800895388989e3997368da569c3262201100a4641d54fd924887b54cce23cb770c9e00244,
0x709e8b96d535386dc6f0009e8c1164753f6419781d475915661e33116468d2015846629019339e4,
0x138006b6458481c288e313a0b398146b16f049fe1380029d6a37910431725715e75c7338cfd1bdad,
0x16f295fa1cc001f15e641b44fd9248956138a00f944370e25bd77698b212dfb735506b15309ddb,
0x7818854730022e5b5386e04e3a0a4289ad280e0370891cc4e001b46c5465859229000359cd2c89e,
0xcca700138719bd4fd924895654c736b6458047d698fd5dc8f12cf67885729400510e212ddb0a1a9,
0x360da2d1707b2204e8de0012e4bc53390da33487308f8514004b448130e737800765db0b40b7f5ea,
0x44cc05e4bb87806001314c8d8504008aa2b4b92f360da2d10e7b1748821a5050e000de515074c532,
0x6997318da86b028790a7059538ce345760785950021f67edd80bc067a81e66d3d37a274392d50500,
0xa1a96b05756427698f65dc06000e8296304593f585976f5640edd26d8a26b43e280e0371495dda3,
0x15c290021c43c71138005dc5877c080010c5704e0187c6413f649164895654c73916013f44b76de2,
0x370568521516c1e025e3068077e84e001ad916013f4b2020e62887d16da46adb60a44e12d59788f6,
0x42c6e5755b8adb482ddb7912f2e8510281048cf47f881334cb2d873002148541c024077e858000e6,
0x6413f0e1921ce2e45873002254e2260a544388b213977021df16056061a96ace30a0a8172288a90f,
0x21cda2140020c8e36883001325b88541e2214c850007c4c88541ce714ca5000d8390831f0001f157,
0x7e87c4c90714de94d1374e8e1889701f0001f083228cd368c2304ff1f0002948520ccd308ff3e0c1,
0x559bd5903b81dd26d95d289ad0f84e0b4a05dc0868dfd7d8e377c580cc056a5ab170a891e2889c85,
0x4fc38648290a40013977021df16056061a96ace3050a81720b8a15d864080022e8c1168c53f58597,
0x5755b3885276de402da96ade35405b02a137f80766ca88aa2b4bc534c0e4020006b6011f5a60fd90,
0x11045629882796901954764733a07c8953889829021c66e16d01800021568c62f6f53f6490b51944,
0x6b5e30700c40a2e2f62f2a231855560a4005c8757780c00178200d702000030eb299ba1bd7661495,
0x8a8108adfe2e92e145353d0510013f585976d83b16c000b83d69056002258984e001ba35ce3550a3,
0x2901000dfe0a40078c0c778d17396a55cee854a81585b649466416349d168944e5755b8a21282de4,
0x1d575169da11028629d82440a364a36b41c1455405cd15a9573ba1554c5b8c50b8c15d56d3882de4,
0x2b81309dfc17c0005c3d691f01c85f0013f58d2217000431201440017da96ac292b5885c58b40960,
0xb45b6d9b50e9a62c1fc394821c800034217f06f001ad804197b43f2545f16db66d47902ce276135,
0x2287d0012f4b9303607c0013817ca33d4d94d53d25e187607202c5f00185738441cc002b9f61bde0,
0x20c81360da3ccc62140089e2a4b083200d8368f331880000ea334cb31c83000553051820000360da,
0x268e217c0028c183d4d94f4ae26a18819f68002b690770e8e56d8627b47c8ac80215324b10720000,
0x579a96b05c6419781d4651d6564961591bc1cc5f8c2338d15b8d5e578637201ad804560c1b680079,
0x2b571620910023a62e428ed205815c78480000d135cad5d45a621a75c63a62e3b5a8ee54d2414560,
0x5f5c8808b96d4e1b8245ba38e4328dad5896565db14fc176ad92675595ad243f47e6208f17c00,
0x4b0577f0403c9d52b88000172030808b96d245386e1ba90d6565d3f6499d5656b490fd1f98823c0c,
0x2818a0484a4d4e212de24b0573c84a000807f84b128fc368861280010042698a0001d87881309da6,
0x6c947591567bd240660128cf5365354f497861d81c80b1280051990171568a0b882e150612b6b601,
0xe9b61c883214803049f4603a000f3360da31880001324b1071c8008944e4e04a6493f5859065e07,
0x6419781e34519475955b8d5927bde578637584196f20128c183d4d92b93d26a18819f68007c0ada4,
0x35c732b57516891621a78e98b8ed6a144ee5815e6a5ac0784a8c11d0e95681d3f58d160180017233,
0x2a97d018006099602148649426519c58c08001956896a020002419524c062a8080a5101d45f030d1,
0x1455c7304a0022e4683a0015161d7b1118a5a13b8b9050a4000097e902415fd815200c0000602149,
0x500517418e1045c001055b5b74e5d00e0417145c00162501b97403814400169718e8cf625c38ed72,
0xe93b6298c1118717171625024145a144cf0a400170d35010572539584ef23db50e0417145c0005c,
0x5d9854ed8a11073000d3619405450564dc98b93c4e58a63178584443bc8f6d438105c517c000a5a1,
0x330bc3480075001515ad805f17817c000a45f1cd515f5785d9855f095115680e1c50a4006843a,
0x68da65cc426b480195a95815f4a45f0001e56a0842065194006258e8bc757681e566088c46542080,
0x8d083001d323c6550105715390e1b5200003b1616e4790e1d41940017da10e8735e13b628cc11177,
0x695a7500960c9ad37c184fa0d20c00449295015f6a5d40786482085001606a41e5655a821248cc64,
0x8c524200006a5da260756b608070910001e566088c4648ce3424000580836a5ac8bc1e4090582173,
0x5ed8963a2f5b4416dc854e4917509020c0033184545a10e93b6298c110801048520d898bc9156490,
0x5f080001a10e93b6284420c646a56057d2920c000795956a08490644a560571ac794266982419000,
0x19208490ec1942669961090b16cde536cae4d46f098005815f4a485001515ad7b20c00200835456b,
0x856a46435cd15c563414290002917c8020da10e93b6298c111855c58941563215a96b01e5655a,
0x4162e4ed4b62987110640017b6262e52c5f000295ad7b6262e52c290003a4ed8a63029635895c429,
0xa57835d8d1cd765a09572838098000a4640e93b6298c1118717171625024145a144cf0a40017d68,
0x16a34d9a5d96961495278440a400004025e97e8fe409040c52192509944fd99679646440609808,
0x52c65001765a58525444278640000290241030266559166146649a05905c001806262e5e14b5f051,
0x41546641654fd9d14400144295ac73415938b86452c29001655a19d1cc005e06461064001434162e,
0x235b820000331845dda650d054493c629606a439109ad0795a0621566d564893f4f618190008b83a,
0x23db8244001453820d65415935e08535d76614450edc524000190805b5b72140065d9d4fc830016d,
0x25444115887349141565589974fc3858d926d946705384046e1d1d954d0b57d5b784960022e5b538,
0x4e064001055956265d3f0e163649b65187f705384046e1d1d954d0b57d5b78498000d73f576614b7,
0x518850000864d7d50c0800090191936856565d4658d9f190005e096191766149511045278988b885,
0x5d96261495110451fc38279016d86e1d1d954d0b57d5b784960019065d4659192240004fd63649c1,
0x3f4e258d446b4e8070a127498559598a1536ae1578ca827c0043e1c1b8177649800105215634e0d3,
0x5dda650d3c6298c110426b544388ac23dc56d438258005d96d614956e1b4110451fd880e08f279c5,
0x3ec827f9fa4d43027dda1d42f716000b0a20001e0619b27c002413f6494625a2e1393827cd733184,
0x7f96f13cf62940055a2854de32a2151601a28c0035ccc610f15dd6f68da650d3c629b7110b3109ad,
0x299e529dfe5bc4f3d8aa001350162129c0005550791fe5bc4f3d8a6001a96ac1528d0b56d5d79150,
0x84c172b40055953855e206057804aa000a50780b2a95654e15788186b60128457394a50010b56d5d,
0x51016884a20001e02caa8c50b43d5b5745276cad141082c54427caa001ad804981c1a51a8b1001a8,
0x110450ed88279c5291626f93f58d923a146294893f4b222ce52a9a96ac1528c090290b56ddb05dad,
0x360b30022a8ad2f4b8ba368d848cb42c4005293a3f8d053caa0022e13a2f4e0a25d96d614956ddb8,
0x6b43e0599b4d53d7f9fc7da188182f0b478798e63a173421ea571e4042192c52d119412a9ee4bd2e,
0x324b448c720012f1c8720012e205347cdaa5c081000da3c8c92dc0056d5d7920f2c4b60015405c04,
0x7f472000728041981d5d579291c8000f82d7d9fd4d42b691a5884a82d9295795c83de420472368d8,
0x81cba55d2a48d082ecc0000148655b575db7915085c0a2c5fc2f400860723a0786902e0adad0f82d,
0x69fa01c002cdd978d721c93d4f837884a88a8bd718c04a55e81c1955e017a82d0cdfd2cc005762b,
0x4b88141df64c481001324bd0737800368d8324b448cdb001f27a97768d7331c000cc2f7f41a00007,
0x124d534170554596c0490008137da41a42b87dfd1f02d41de64cd410ac001e0db398de68d7737c00,
0x1de355016068c74fa1881a0c124df56cb6691a6790690fce57e84f2cc004a55c7902b37c004b446,
0x68c701c09551572f5c6024007a92a480bb024000700901c07001e331d5431c0038cb3070096b43e,
0x5c047e8bd001ad8041c05e1978c14065c681d5e2ec005762b81cba48c096b60105c1978c090003e,
0x275d9798e6551737a8c70022a0240900129571e42ec3e068c701e19050107195e81c1955dea5c9d9,
0x854b3001a96ac282cd432f55d81c0931ce16b60105c1978c090003e068e1000c701ca866d3d86072,
0xb89c7809c001298655c049e47f8103a8004d403884c7002078395d1e1293a15e2f40005ddf064a8,
0x404f85c7c185f37f4c92d1ee26a214acb73d0860c000505322d1f52d000421203ac00398fb5cde8,
0x5dcb3001ad8043f68da60c0b36a0272f41977d54118c73a95b575e43ac633a0fb2708250caa7f8e3,
0x9c18c9d690fe0c4bf80c9c001432a8fe3a1c618cca6908e3e8692d0007b9f350533690782d0e6,
0x2a9ee4bd2e36030001a81f0b35293a354d05c155165ae445312d09c6c08a7f078398fb5cc697d059,
0x3841827e154d53d7da188182d765e6550463ad5c78428790594b404505fc1e0e63a0fb5cc697d143,
0xac2b000177642e1c9a477c785dce60b8006b43e3841827e064d4810acb18adfc4bc7d0ac000c03e,
0x4f43727dad804170fda3699df06607575298755c79081378db0ac008602e6b43e38418818df56de4,
0x56e2b7907c064002f4198049f4d53d3a8b6064000fc1968ddf550c73acea18ce63a173300190002b,
0x8a8190a0526b1298642704da65703f796010409f7f935024000ada8065a60fe010609f4d53d3aa06,
0xd761143064005d985254441145b6298874cb20255654c4b81d5d0952976d5c0240043c0907830,
0x27c300002e2388c3542e000cd3492f4dc877cc2e001721b9140ac008944e4e085641b25199202409,
0x7f5e6164551311116c483e0e7328690020b85012015fc16c0041d0a4c5331b0d8374fa3105900144,
0x1644c120d20b8007902e1a42e000e1059440c21b7a93e1b8006ac1e0c1ad8061228431260701847c,
0x4c4d8374c43e9151b048001ee44d002fd044554c1a4004cdee44cca41115530480002e0a1e51f069,
0x2fd1c40131360dd310090002804de57f07c0145966c4815519444c22fd1c304d8374c41a40012069,
0x69977370f62c1018e06e6b6018481c28431260176ac70185fd16de60b8697907c1644815519444c2,
0x254441143b62988279b6026300e9d2519904fd63216393a02b7655454ceb8cd0b57235574ad18da4,
0x115855d8cc5dda610c396b4757683027d924f53f8600900064021782588328a3a4163b0657658985,
0x3edf9141a80b40475c29000010097a5fa3f902410302665493170060a409601895e18d5f18e4f18a,
0x699fb10dad0f02b0018a631b7111855c56d61cd7330655bdd63c56172079389352b9fe7edf620840,
0x8c6331200010c396b6181d53d7689f0b800634d73f5be2c879585d0714ce57a07559578ce3413c62,
0x358fd5845a6f8cf0ac00095d02515e63450001e40ad717fd6f33cf613e3412232441725d5e00ac00,
0x5d5887601b0ac000ac290a4001143b621c55c45b0018561d4b4f1d64d82b1420755a31121108d066,
0x740f657847635757601f6adda78c176b475184008c4484423456d5d358f181c665b55c6dd3c63571,
0x631b75c56d330d35cda569d5e638340c9ad7681e0621518c004d8615c58d35d5c18400621ff1056f,
0x185715d5887601f6adda075ad1d42b0018d35d5c184000a42b55a07576348c91018d3c140610a400,
0x19171634fd578b274063001887fc415bdd033d5e5c98d78175190000ad5681d5d8d232440634f050,
0xa4003c5c4584640013635d6d6f8a43384f189a67ec360d6180d80055a07576348c91018d3c4d850,
0x44172781e15d4340b1c50d80061d4b758290ac638c448442341916d5c9b72913c35866791e00d975,
0x11a343b4f08c8a9441285cda34bc2332db5238690023149048442345cda3188640016d6e0546a44d,
0x1341f441d85d46c000d6338ee1a5716218c1048d6d469000cc6113c631b7191568a0b812e0776d5d,
0x8c52419079394e22bc824d4ae7f0640015375ddb159ad12c3c0b4e27d9351b8005c588105b5151a9,
0xd5e155a0b8303326c23578186b60073ca00ca0108c00790361a561711b21b0d7331847213c6306e,
0x7f8050d4005b5be6ddb858480151a96b0d6634e37941e1342704da469852211108d1fe7f17212010,
0x55a31121108d173695a7148d6389d3585350c8346b5c47dde60b43500207095b5151a96b01e04e15,
0x3b9617102d159ad0b4000d588630416d48d151a935ce3135105c9e10cc9b0d2000d40008ccc5bc35,
0xc88d800e03449b5c9e10d400190355c4996218c6a5ac104976d48d1351016975364847e09b78572,
0x59da96b2340795a1211055a07854186b4230d86c6102300027095a46d4310d57108d8408c006218c,
0x69c40035d37158e804791ad606a41843c1e55a1503400104326d5fa151ac0340d0002d52c5f5816a,
0x8253d060001840d5b4806dc0d000cc6116f5cd4b4f18a035b7034008c63255a3481d5d0b40068da5,
0x60d125207558488d15b3b85f5a80d0015c6f89217d613581855924120668d018002078555d0621d,
0x268230010564d128ba2513a2f4e05b6142908c2d4400d5c46c2645a6218c6a5ac1041e25db53648d,
0x78973646808c18344ee2516183db20806f06000795e109172344ee25207558484921919a3538a37,
0x658e570230018752c2b75823001651b58017d7b50d3663d8d111855c46c2645a5d5a96b027699f8,
0x8d15d81c1b0ac1933c5a020006f961588d6634665d5d80ac00621710658e6f9620a40008c4562171,
0x8c00130464b4cd348fa310230001933c5a060008ba2f4e02d44018020230a44561d4352dd618c48,
0x6218c50c141421781e11541561a9a47f8431ddad87c75199da08e2a8acba4b8533e8ff318fc36886,
0x6a5da050756b6190702d0001e29e197fc14041e50b40016975398f6780976a1ac0102861dd670c4a,
0x33973209e67f0341820127c2d000660b4156a5ac7941e29c2704da6865fe0402462827001886302d,
0x338b72bcae7f02d0022b8a84c118aa334d27b9f355532695704cd83100000e5a46986a18840398fb,
0x69839000ea051ac128006a5ab7680e0d1b605dad0bc3c7d8400001e29c2d628404bd2e1f5fe13ce5,
0x38c792c93e7421857a0783d5609de478040078a70e42d621ff0d04f798f65cc27002191298a0e424,
0x33a2a208464adfe2dc86354f4324390002d394ce2bc827f02d0004f189fb0b40061587759c350cfd,
0x7c92a4fa1883c81368d85c0ca86839000c70b43e0ddad8261805c3d6a1a4698601f06a18a218acfb,
0x4fa1883c6a690812d4da87cc91f11f0f8000e41e071ab6b44901c3c0581a8a9e68ad73378ba398dc,
0x78c7864ea6a010011fe068006a5ab2ec0405c3c069e65cce63703e31e197f8100680001c497c8de,
0x4cc7865fe04008001e40681a001568a0b854e07118ed578f07188c0e400490b2255c257a070e41a,
0x5a1656843a8944e4e0185c95c589d76c95408c27110450ed8a621d36d8394901a198286a5ac7941e,
0x22f0a6311141b4212461c1850c2b09c008e98940a3b061205c95475c230016817c1a0000862502,
0x56d205c9623595455db2765c23a1c6104b275844629d527611860216993d0dc3f1be01541a927c18,
0x9c0008e2a8acba4c121504230004c4b0cd390c85b0884c0fc890fe31423000278e989408238ec18,
0x200013046334d2218c43f0fe31427001d77889a08da809c4c4b12d390230022a8acba14d213e933,
0x69d8c1b42b761f87fdda344ee1996156ce26c8ae0b5fc79482050e508c046a0278aa2b2e8534c0fa,
0x69a10e9298944e4e15d81d56061656257b8bc2950e311144106d854d98f63508491b50b9a45d571,
0x115853587a0600058d405ec0d000010097a5fa3f90241030266549317006025924fd9065c9003408,
0x8d594fd20c9108c001147e614d61e81b0010548a2f8c41a0000d7062f5b631065cb491716207e,
0x255d01e844339cf50c8927427571e702da90515085c227f03d0860a09c00790a66a44f078a77f827,
0x5741a035c167e2f062316ddb86d12406d885c419638233a027358fd1e9852247f2941800091198b2,
0x9dd550c897f8a55bcce7c4470a4002c8950f47a698ce1ec27001d6740b208c001147e7581a0010b,
0x551ad440e15c9e65cdf150dcf4982d000572a0580ac00078305644c6b6153fc052e41a6220112ca0,
0x50c8961ca51142d0002e069885c4296aca30b429000ac23d880b80006823339886384412c2b78817,
0x158327742d001ab28c29000d33a16d6ddb86d0293581b565ab28c1b0002d6204506dd606c005c4fd,
0xdc00358e254d446b41c8542d6ade32a02d0015920d655ed43344fd63d6d5c58811042615a46d01f,
0xf80007830131ad854f02812b15552811af5b83a001530a5e20c1ad11ca1394390018c6dd715b419,
0x62171244190640020d655ed434d8d16358f5b571620446e1b47fc5d0e4ce11de20e9ab768176b475,
0x6d02d0c1ad80427068006a5da0542c7602d000ac62171244d76113c06c00035c167c1b0b4370f8ac,
0x184d7795105b4365c9b404dd77f9530e81049a0b73d5e0b4007581a61d882c93c5c44b6d4d77156d,
0x210306b5ff1583975c3a0dc005c4375b5b8151a907a150b42d000d76113c0dc0023454134056b18d,
0x441ff0e4d12520b84810049e57f020048005b5726d1dd0e43a0e4000dd6d201b86d0e3185d5151a9,
0x6912b0c9d8265ac049b8080d84b1e254c03119ff3b486048004c1338ae2c4962d080002344d015d5,
0x691e24b0a86a0d80801a0001b20c5b6141a0b5881f85d0dc126a5da26434760120001e0c1ad85443,
0x2812b7e60100c1a0a400048d6389530a5446b41e5661520d2b16c1a621710b4fd61d3c0480007c43,
0xb0e2714830e02e6d412001ad070a0855f9804a800c1d7882d0002f1d6007142c0b000078306b615,
0x631b75c56d610180001855a288a4b80650564d120498a631b7111715b4cc5bc296adda0cc2d51075,
0xad1078d7205dad5101b4496561c450a18879c4b06c0059d6088dd10381b0016b06d863596906400,
0x85d504497259587110450a022621e7029fe7f04f7902984c212549e0280005c3d76429001568a166,
0x1b472d6d06c006a5ab029716204561c7358112028006116d5a5b86d0d63381406d0b8c55d59d10,
0x812b3612c069845b569571b8358360143512c137c5fe5bc1a00171169756201f069d805c977c01a,
0x8544c7c5e20156f05da87f82022cfa014001cd5a4485b6151059d606b03d6910b0c5568a2292e215,
0x698761844115885b569805716e0d63382702dcd0f5a40150b8c567149e70140055a288a4b859857,
0x8fe409040c0999524c5c01809021466413f8944e4e01217d6a7059f8bd4b0601920c0a078306b41b,
0xf004812000461555280818000cd348c4048001305e5620202c0042e3159d2002800004025e97e,
0x17958815af8097002c0002c12061b610c7e691010c9a778070054117e5e582c1002c000e03b74019,
0x4043d690711c1e6044107dc2a166091f012001e5790280440003c1082c100012b02dc3115b606012,
0x7f9f9011a81c1a57987104c0b001e579015060007f9f704c597907c04c0011045805b605c276a1cd,
0x920b03c0002d887fc450418770de5791430505082c0b0000b04987741c350cb238d014fa0906010,
0x5c95c359bb339d700c1903c0b5d5e025dac0a1d070c250520b028006298c110a0109a670df90600f,
0x42c48480708d63702c0011443691a67403269cb05ccf602c0002956599598552020c7334ce85a562,
0x519904fc058b90540a398de3803c0020c5134c195897202e016d8273587a28495764e554d542c1a3,
0x519904fc058ba3a8c10540a3b03d0b122318d52004800004025e97e8fe409040c099951700602408,
0x1c05e156d8030e1fe7401004418000eb8da3204c00004025e97e8fe409040c099951700602408,
0x73c1a068004190d45d4e2f9eb40c6706c000691e46c763dcf92ac1a000bc40d091d867350e930c1a,
0x6281800dad00c00741da2c87440410000441fc113851d405e65cc1b068657c8078541000dfe00c00,
0x6250540a3b0348567c0f04956565a96ad5f04d608d0d33a232589725723c75d53359bb2b00404044,
0x1df250dcf068b206d0101000004025e97e8fe409040c0999524c5c01809021466413f0162e8ea30,
0xc1ad0291d02c07001a96ac0475dde570e16b4eb5991d02c0400153550176b4d68f0e1059e685573,
0x10097a5fa3f9024103026654931700602408519904fc058ba3a8c189415028ec0d2159f00c1e,
0xbc75389b608c3c599f64800e59e23010000720b5742504d5c75de005c346d80a00044114046d804,
0x8ba3a8c189415028ec0d67c0f0495600c835941934ce85897201da96ac04615d070dda0500a6b544,
0x6d8230f1667d9200395c819d705808000010097a5fa3f9024103026654931700602408519904fc05,
0x8ba3a6250540a3b0359f0480320d65064d35897201da90118a1118561dc3769433813e5102f1d4e2,
0x6304470dda054086b4a08041d0d1d800400004025e97e8fe409040c0999524c5c018090214664005
]

private def ch_5_1 : List Nat := [
0x10097a5fa3f90241030266545c018090162e6250500c83594076a5ab0118a
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 507 87 0x7000000000000da00000000005ffc00000000001bf8000000000000000000000000000000000000000000000081000080180000000018100000001018100002d8012346902ac00000000000000000000000000000000000000004004000000000000000400000000000040000028c2032224200000000000000000000000000000000000028000000000002008880080000000002000a1a080008000136003010e0a292002080002000000000000080000080440060000020440044400400000040044004000042404462230880083080000000088820000000000018e0000000000000002183000800800818981b65a80000000008800085148000000100128004066808022400000080011115115540820820821919999ddc0828064025999d99ddc000000000044444444400000400009209248061a6b64a57fddf08080000124c500040000048000649049056bba3babeaba800000000000000000000000000000000000000000000800000000000000000000000000000000000000000000400000000420020020010220420988020010cc0d0888089b5111111940410000000008000100911190800100108000000d4d444548588110808081a000181180909481801020990098149115905485009014c404807ffb9fd791afffffffbfc3
      ((0, Nat.shiftLeft 1 130) :: (0, Nat.shiftLeft 1 129) :: F_0) chunks_5 = true := by
  decide +kernel

private def cube_1 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 37, 67, 20), [(129, false), (123, true)])
private def F_1 : List (Nat × Nat) := clausesOfCube cube_1

private def ch_6_0 : List Nat := [
0x20de20a609002098300162de183dc075c00005d770001002b4afab6afeb75354fb014e541603e6c3,
0x78a740a82b9060900221a75c0b100085e8b6160c0011847924859bd7027fa742685e8b0ad8881641,
0x882885c0f000260b5f6885c06f52bb1400b102685e8b98e0c651184793b85a096220564d8f6f42e,
0x53950580f93e4004611e4913b85a9564d8f6f67403e1409a17a2c2b62205904837882920c0003e08,
0x666af6114f58000725cd78d4a0d8c68a150001eb8c5b607e3353c00a9df75e54d002be5354fafec0,
0x575cd54114b0000439206754d541c3582bf002baaf2bc0015c5a8ef5a80089a2707e3300171ac15d,
0x6cdcd93ebf002a4a9db35e5d9b200070dc7452c7001ea7b4370cc1f892c6002b0abdb37ad79612a7,
0x25e4692404022358fc337a80ab24003e6b55aab9af6bcb000065d998cebf682c6b22c7ac2c0abd23,
0x48088fecb1646244d2c262cc001585586b12cf150ecb001ee7c5c701203928327165db28005e44c,
0xb25476dacab300a71d4a245e20a6410925d5fa3f8f88c80c0479ecb1646244d2c262c9001ea7b64a,
0x71dee5289131a2d8d43701236919ae9c4258f2cb5615612c4d4b11f376cc00059189134b098b2c00,
0xb60b666c0adeb5b255a610782becc7aa4a0cc12022358fc04b2e465615612c4d4b11f376c90000a,
0x8aa3e246cd00083616cc002148840f675c06f5f37da619927ea554d49c2b8207970d5ba2e3322950,
0x8a9c3a91f75ee2f00233666cd8bdba78891104208aa2a002308bc1f8bc007a9ed928370481f06c08,
0x9cb999e4b0ac310ca418a0afa65c956a355ee30002c909a17a2ecc769c06f5f37da659d07949295,
0x8bc007d68eb24268c20c9ca9503e3000214a400f0b695832c90002685e8b8311849295622018140f,
0x9869553422820795815b5414d00083830260a2148222103d9d6f5f69854d582cc5415b20c0065a2f,
0x2da716b9e87b9cdb38001809551c73575c978e3a105e20a6ce00171666b0abd7b53ecd0021403d9d,
0x20dda701bd7d9279d14d09a17a2c2b82079a56cdb3aa47dd7b20c00b3aafac2b2acd841ccaf51e41,
0x6f5f3995a05c6b0abdb37ad4d4ed901e6748bc0063d7b9d2951e54d0010e4814263d939ea7b8c22f,
0xb22300022f09828b1614822219a00f6f5f37da7ea567f681905c6611e55b22abf8bc0085e8bb31da,
0x85e8bb31da6f5f37da658cec6b1ea4801b3536188bc008522103dbd7cdf69fa9568233b1990b1e7a,
0x4613ba55888060563c0f09e679ca4b0ada00c43279e4107c297884189198665718bc008bd988c026,
0x8c000479f88319e850268bc0020d928bd1e4adf883026885c0a3ac920c008bdf5a3ac909a17a2e0c,
0x241e7481396819c5e57166233b1ac7766a26cebf000838bd93686304ee9563c0f9c8830019067a72,
0x6919598e660982db1290b200020da465663998260b61488668a400f700829fa6b4ad5b63d906f5f3,
0x6cd7b7aecc00198b1e33b3800a91b35eddbb30008869da41af0b68b8311849188814bf2e671b2400,
0xac310ca418a0af57699726cf00174b3571822b00aeafa817b0b9e27adb9b3c00682ccb3971ac2af,
0x255ee8fdbf6e5e20212a0ba0b9244cb400099e4b0ac3279e4107c212be25a66c7a6400b3d9d99e4b,
0xa640070dc78cc0ab42d1788d66e6a07b8d86112a569c9249e3b40001042e78ea07247856ad10017b,
0x82400a39f5b242685e8b831184ee95491888060563cb909dea9decc43acf65a9967574b42a47dd7b,
0xa668e652630982da42090022f6862f00209a39f5a651e830260b690a640064e99a6400825da7f9c0,
0x78a1d0c81e70248515aea3968629d971dc546ac9000a22960ea3800771f8685fe7d5c08bc008be09,
0x4b09b3500052d16494fb52c00561561b049471254fd01b40001785617d25b3c009a2730b48f36603,
0xc9c03a01e51646a39975a2c062ab77d2b571d1ab405e52cd492c56a45227207254ac9000d035122,
0xb2571ac2af28a8e82d450b5c0876d00019b79ded101e3306c9098130d20b83a038769a9a8e4365e2,
0x484d97884178cc1b4d7165c6991ad40019b659edb46d30020b9a013b480023cd978a4607ad10011d,
0x92568715f48558ab6400aa13370ed8001cd72d1ab5c005765062ad60015d8a58ab540063e7a64d0f,
0x2eadd00178644b4109e5b70001785944122a49c41c152b6c0004e48715f4854a262968b680001ca5,
0xadeb5b6d585586f1910d8e180b68003e56ab72dd41d1f630802f4d28ba2e001072e93f41c0049522,
0xb70006623389018b61ae3a8ad468c3b6a0e034a5b663e5a2a22d60571641096488b64b62a5a0c22e,
0x9652c1d6df0019f1c202b7800b745e16522b740056156b704b4891f39add00233890481bd0d44c9d,
0x110a49b2721cf965f2619f20005e44292155b272ade91edf549ef61ade000abb7e25b7c0072053,
0x420005e191251ec791e56edca83692002b7ad6dd9645956156b704b96400b7958559f229ce64b259,
0x6b9c58f23e964f9b02b55aab9af6bb420721d52c47c9442000a490847d192dd080018c421ec5d9c1,
0x8f23e966c01a599b662442000296a8b61c78cd1a0289e8fadc00168a898ab5dc78b6364682704a05,
0x482d90015c829ce221ca45a0a001f47f5bf7d00004e0eb71684218a7d2d771e3646a2d6b9c509c12,
0x486de002154769c649bc6badc9ee73ab5d75b1904e57a8bda4769fe702dc001b66ce6eb7000681a3,
0xb84007da75371746e5e20803d07224754007540100400679a468521b8000486196b6df00190691a1,
0x875743aee100197b861d0b5f69d5d57a9ed3724a0cc0c5d009891b98f41ab8400671ed754eb39174,
0x6baa86bdda8858bb8800a38a282e0e7e911aa1799cdaf76a218898b6c15b11ae15c59b7b5d50b4e4,
0x22c8b000e45d1c03adda87585b9000b8ae1b840098e660982d9a2e3001d97d1f4001f45e58a9cd68,
0x22d6822c007d5da7f9c06e400a397b446a86c2e49d4dc5d1b9788410fce780dd57b51a66d7e5763d,
0x78202471ce4bc0047d2f3692f0007d200844b2e1002ad5a1fe001ed9359b75400b842604e179a985,
0xadc56ad556562e14bee500171ac1ab000682b4f55d92f5f44926e460c238894644bc004bdb56acff,
0x5b6e15a55c3b8ee0016d635a7705e6835d27396d002e53e6b564578252b9796ba3ba925a470b9400,
0x3b998316242b4003b9f6a78e43b8006f574362e53bab7ad56955958b852f3b8001785948969000f9,
0xa8ab362d1e46193622059f02e789af0aa9daa2410981309e0e7a84578c2b9c26c0e4b94f9abac4ad,
0x834000280d8912f000e4361f6788e70f51a5fa3f049ea0801c890ee0019264d3731400ab6af569fe,
0xaa1799b27c6be22866166c18b56c463b9743ac8f7da032360d79ded3112f4d63f5f8ee0019b67171,
0x834e579df662d7a56e7c23c8d80ed70c8c446d35245e23650c11a366295d70dc589a536669e001f4,
0x800d6c22d8f0bcb980066dc371de78991a4f83e80c0a2783c8f82e244e88155b460b6b940086616,
0x7da650b670b9571666e6735c9b5de38053e1004178a286e8c64315b6229e0015db558a2c4338adeb,
0x3ba9e7a9ed0cd9b5c599b55c9b5e038a0c73b800a78e4361f67883d1042007224a78005d29e701bd,
0x78d7b311fd46dc98d833a79c7b54e4361f67883d7f4005d22d246d5001718acaea780063d7731537,
0x5762b7257922c8b0002d85ee4b9000390d87d9e2072e5000c5b7d1e835e77b58b5e95b9a8c832a03,
0xa38a2839113ba7b64d457f6e47da75371741f8d8788410b8e70f5e322c1c0822422c007b5d566c0c,
0x726368d4407f4001043f0801e78e038adc970d968da25918330c43092dd5001796057b9a8ee00194,
0x6da0e04e73b117ab9c00755e20a8d87f5c7735eb8ad5d6c0bc8f0a40360eb98007ba398b5b00ce3a,
0xd20349d2b56cc422a1d919bd7d81d25c0083a4025eea002e6ba1bfb9d74ba4007b9eb71ee8001ae,
0x975d1bf361e27b8e725c00b9dee7adcd659f192809ba8a82663f9926125e6a5ea94b16c437185,
0x301a89eea000a40487c50945a58ca62d5bbb00064dbd9ee7a989955e87cb161d1f00078e36726eb,
0x7dee97a9ed0cc97bac417882a361fd5d1cd8d4407daecba9718a59c1994225c0070d9692809baa3e,
0x7f5cd726398a0407f4008d56b101f624d4564c7c9ee7a0480480d7a8f927231fd0008b4810e63cee,
0xb4c078e750eae9001fd5e58a9e95a7f993725e362c417891e3618585d74b15fd002eb105e236174,
0x362398b433bac408a235725fd001ea7b64a0cc097f5fd0017962a7a569fe64d8b5091e6558585e44,
0x44d433e8550015654870bb00012eea5605e15510154003746a4b2ea002288d5c98d4007f5c7755e2,
0x9c57a0945561588462ed002c0876b76f6b599674048388fa3c91808b7647bb04b156ea8955814c5e,
0x3967b47993bb40078a398b42a0b63385c338d4400f9e380dc90c83c5696b2ce0824241509936667a,
0x749091924454c1bb800ba1c76fdae5d2ed1043f0782078e4689e257241c7d8305ae672448a52995,
0x5f49b435e4440b766952bb80013c5e55af100122494e334158bc00064d996f67b9399561524bbc00,
0x5d00c24627bb9f606aef509953119c9d51b6148a372c0a6e4649d12adc0b5e8d7ad66a8f6f1bc096,
0xa598b366c044ab7700dcad61fbc6cf5595819eea48aef000410b83f78e0580e457255a5ac7e2ce08,
0x5696bbbc1f07625918300e267bbc007da392f2452ce080322706a3e0487c50995672750e24602e7d,
0x2635bb9e236174bbde3101f68e5cd5696b2f093914b38200c89c1a8f8121f12b448d97f40072439,
0x178563512524c005595819c6aba91fba8004ad12366e9001204398f65ae97ddc37f6ed7a9ed92833,
0x87edf8599662d7a7f95b86c93321e380cb3820380c8c49191b2b253b01c5ade5fad5ae9cc139aaea,
0x6601c789718ac661bae97c80096614922ec12df2179581a8ec4b06a000139660e964007da75370c5,
0x94cd94cc462ba2497c00965bd866168357a89a6c70db37ae590011e4857a8366c899b370deb96400,
0xf9b6eec145583c4644caee001bd86616835e762d7a56e7c9b0c8236036cc32311eb46dc53a1e2,
0x1224e11f40ef2000fe2de054fcba2e80047136465054d800bbab564578252b77916a2ac70a4aef,
0x62e9926487004678c2685e1f94e702ba240ee3ebbd36bc8fe2e93fbccf9548517c800ad56aadef3,
0xbccf954851964007ca5942c9e97d1e4858b5ea0d79d5b9f26c898c880db30c8c47ad1b71dc53a1e2,
0xb5cc45751b71d98714e878a26062e9926487004678c2685e1f94e702ba240ee3ebbef24d8fe2e93f,
0x79d8b56cc8236030cad73115d46d98714e878a5336533118ae8908d0011e4858b835e756cc880c32,
0xba659000410801c0f6240700086616835e762d5b32203b5d5d70d9889a590010b5fa596f61985a0d,
0x252b5bcde4adc702adec8d1be2de4290800bc9363f8ba4fef33e5521465f000d85d1f262a59701bd,
0x53000620c456e420018b56cc49093640cba3faf33e53f54851530004891f4050353103002ee64578,
0x576d723a035300071d9b715e74fa4905e8fa32a101a3b8e83980c329202685e70909185ea7c9b14c,
0x7882a9650b2788d5d14c1f998576d723a03234007c97962a7c9b08d234005d07e37a3e036270614c,
0xbd0007ad7962a7c576d780c3f31de279e0d865af6e93396400661995c5f20011e484e5530007d81c,
0x966f57889e71d9b715e70fe034f83cbd25900219858e5bd800701ba4cef5001e28f41e3a249a5006,
0x5d14c7ca33bd9bd702656ce5970deb6295db5dc97360180d3e0fcc778a286e8c64315b6208d0010b,
0x8381522d929ed8f5dc8d7a9ed0cd9b8340c5c62b4859962a245744178ad780cc70e62822c00234e4,
0x9941d6ce50234001ecde98a3e04af4000410ba058918707df67adbc964006f469996506cc8d000a2,
0x3e325e74920dbdc0080e50b5e59001ea7b43366e0d5c52186524664c980ed75748d5d259bd1f6,
0xbddbcbe124324ac966f80020d79cc880e59310ac46ef8001f6995b3bde039641d2b1e746d24312f7,
0x78db38925a081e20e23e0628c4be4901a40be400071bc379e296a3e060039222404e0e036f900171,
0x6457825042794420001c6f0de78a3e9681800de3926480981385e709b2ef97efa002f97da651003c,
0x78db39c25a0e1e28f6fb4d9032e8febcd523e53fb6d581b13f000423e6db562ec120f51b132bec00,
0x97eefbbc005d2f871d9b661c579d3e898c980dc3b5c32be43331a4b484c4be9f69969f0b4400f217,
0x715e74fa260c8e8789c3060d9bd6499213387e19bda1b7d82604c4678cc49c26c94cae890c60ee3e,
0xbb096145164c90a4044200227890c60ee938f80697e46108f9bb096145164c90a406f9001c766d98,
0x814138523b904b86c13ebd5338661b118ae835e70883231248be59906a938f80e97e2501a46108f9,
0x22d2a4999227a7b63d774e58b5e95b9f08d4fc8f80ed7bbd71576f71a41c78a590a8d96ce629b0b5,
0x8bdab5d2af6f1eb2b9398558bbe15b42800a388b5e6a89f1af2b800056088382885c138502205400,
0x2adab85d6ad3f00121865bd42aadab9b46ada1005334e60f28a0e6dd0a0017a60a6c4cc0075ede,
0x9f0c880cc446d352b0c3576f8941b36ba6c10813b72f80028e22d8a7d2f80013985a8e22cae7d2ef,
0xb5e59575b3988b52e205be800856dc6cc139b2f9001944293f75ede6e5716ae0d79eafbbd8b5e95b,
0x7d2185e5816ce6cbec006287e2f2057ad746cee79890b2d6fb001174e58b5e95b322033111b2b2f9,
0x88c8b00123871cdbf4006513b4fd9575efc002f848d3b4fdd7b79956e5716ad9c79eafbeafb575cd,
0xab93f6ad21162f7001d7b79b95c48b45d398558b56ef748dcd575872e20522c006295dbf68e22cae,
0x814b80005d486191613383daf6de6e16000bf27bbedf69942d9c2f7ab6af75dabb7af7001b37ac8b,
0x6bdb79bb00000a02723fbeefe47a166d2ff0018b60a0e77ca66d1b144afe00121865b4bec002e0b5,
0x9c08b22c004fefb4ed0a9950a001a675c01ab7006cefb7ad0648e18bfdcd45d5d62b010013385a0f,
0x859bd22c0062d7a3655b9b0c46051b4329ea78007ac8bbe1234ee18671e7736fa5758a22c007d82d,
0xc06fcbde7b429d7b79b95c5ababc8b6cdb09941cbe1bc789234ed740a99c79ee78eafa0e603a791e,
0xabd0a6cdeb3b97b99261a518404d5db1220951747341e788d64529e002659a47c5ed747adbc42800,
0x9ee7a6529eab6ae161a60057ac011e859b4a78004fdab485a1004581600075da6655218bda15e9ab,
0x71e25ec992542a7dd478e8737255dbe00069801c02fb4192063e7a5e91e859b4bdc00649a022d8f,
0x479455e8999aaf7002f7161a3b650e63d9d8527b9e81383af85e8016562f1600047a166d1b799669,
0x9a97b265f74aae6be8008526787c2604e17839b70ae0f8458bbe0004fed963d9d8521f04e0e6ddad,
0x5ec99839eb04dae9cef7002adab858b7c5d6e6f7699064810e63ef8676fa47a166b4580017a60a0e,
0x5756e725e3671e732b01001ab5c6af671e725cc880d2a3111b2b2f7992619a82b820136da54bf000,
0x62d5bbf1a36761443a6787c2604e1783a6ac05fe1e16c702e9531e27d81cbf0002657b7e92a51473,
0x56ec092cc6246b7048250d6038d6b58f08c1023eb749b2590d44c9dc0800b7d93315a44798f6e57a,
0xc0c731e1842bd2aa8d6c905bd7d9889955bc08c69c6356b80578de872703001feacf030024162023,
0x85e0e9ee7a0ad95486194922f5e918a53032657b255fa4a873575c978e3a105e20a703002afac2b2,
0x655218bda15e8974aae77ad7b9929436c135d2c4c10006fee75d2e7001a3b659d8510e63e6709813,
0xb5c2685ea62b4ad0029e161d769afcc0f04abdab691a1484580030447537685b925f040018f9ee7a,
0x26c9643513276a6000060624931c00b129d5b1af1fa7c5684380ed710c005e58a9f15a6bcc780e9d,
0x83a039c294b5d5a5ac7e31ad55d025815bd230917d9e2622651002a04a3c8f8c789999b02b7ad6dd,
0x78c2a365c5094128d9088f2488f9ae2b018b0226adeb5b746a1a800460ad7d1c7469c510c2604c34,
0x219492a65e98b9f15b7f9af318c980d8a1f8bb85c327d1749c1c7b5dbd245f67891ab56651003c,
0x1a8005e98b9f15b7f8c880d8a1f832311f45d11b4d491395e27d8c6714d96f50c94c461b99989108,
0x85c0e0a9848e95a72636001f4b1eed42000474c54dd206859466de76e67b1a908858ada99f44f9c7,
0x8d82685d84569fe725e362205114922e5749c5bd0ae748d800852c45b06d36e259d2a1a301c7882d,
0xb5f69d41c788380e9e3b74009ee7a6519543921865248bda15e9fd4612a42236a8ea704e36002c7,
0xceeb1a800bb574b5491395e2ba4d97012e24dc389893000db3aa75bb400439fd4212a4200085e44,
0x1a98f65a36b7d9369195479b962d5b7fadd611f471d0866de7322033111b24d2a445d55147e8b4cb,
0x8b40024d794baa3a9c134b80071ece7d914071bd7896ca84d64b8007d2e871ece7d9bc8e41c24c00,
0xb2a2424892001798b5c549a36b129d5b06d8909232d6b8d8000982785e05611887fa36002a3a9c13,
0x6eafc00126248130d60e03227891c3105e24c114061ba736465b03a6fea17c44024800b116c6fc6d,
0x71492bf2c45b07e569fe73588815140b9e2360920001309e0e8140c62227891fe70c417887e4c174,
0x6f48c9963e04a360027499dbd03aa18e81d0c2468d800b125d5b1bf4b8006612e7a9ed928338d9f4,
0x25c570e368a2357255a612459bc2524800012030c92e04c2783a05a500c6222556c218d8db5d091,
0x4b8007a9ed928097141a8fe3d4b8120aa628ec234b80048619491182486a439fd4a9ea7b64a8b433,
0x89a490320e02d2e00184615fe8d800852c45b06d36e27896749900e4b81c7882a8e9c90c15a91184,
0x12a498937164abf000b29ee736ca0023685e6f0992e7aa450952e001c7b1d144b92a4999871627,
0x5595819cf550ced0019889e2470c4178930061ba9196c0e8c19d2281ec059c705002c4b296c6ff04,
0x3009c150e509c389d99b02b7ad6f13b5746f5f69d01d22a463b4006fcdb7ba74992673b41a8facf,
0x7fa1d89f0570cb342d2e0022d4bafcc102604e178398556dfe874b33b50824ced001ea7b64a0cc35,
0x7f5f4660937a9ed928337152eb116c1f95a7f9cd616177b82d7d9bc24800098130d617839850315b,
0x9d440075e3918303b4009ee7a651955e892686e08511e4ae6709a17371855b1fe1e092000923b579,
0x7d81a4b91b245e28fae9329c078e1f0c2cf91aea3b4003708aba5e291a3dbc2ea258d44592e00267,
0x7a9ed928336700971635b00c880eb731032ad6f13b65d9cdae3b40004e0e9a80c89e253b4db5d0e5,
0x43942691957f5404a98b5e95b7f908611f43b5c33b40085e44b76450b42e78a750e83878d0800108,
0x3efc0027320d7a769f57e07f6f5f6a2c2db74007e5b98257a9cc0064993509fd002639982d4b800,
0x7f55b7fa1d1e16c7008a4aed3c10004b994655fd9eaddbf1f98262f5eadd000835e9f8686309ca95,
0x43cc1702d34ac92001f69d41c788dcba706002ed1f92ac1400691a1b82148bd2143e6709a1724985,
0xb5e1a2380063d96b74157e7046e492649933b59466de77b5081a98556dfec156cc182d2404078e1d,
0x238006e48e0b4e4b92175b12b449855e8e556ed03b4007db06071e25b0d81f911569fe6fc8e80d85,
0x9c1c746ad52d605094bb0027b649933151d3b5a4b82148bd0f09a17239853915b8756c7012b5eac9,
0x9c07b2d5f6814400b9e28901701e8c8bc000781878a1a001bd245f6788ea18ef56fc006287e2edf4,
0x9c26c2d6050b9e20a9bf5b1bd365f61003c78eda6fc006fe2f6fc00aa2156ba8c002499202604e0e,
0x1edb919565603014c644363844ce06023e14c0048619490c66bcc92ee0345c32a31c59202604e17,
0x4be828f8a797e385f62e001364349b8bc007189fa092f002241ba53b01c5adea2b72b504e0e9b12f,
0x40d0740c001c29297c00adeb5b6d5656049b85364bd2f00249918308bab7ad6db55958192e18bdc6,
0x906709b0b88b8068ed03add2fad653b6d58558643d8498bd3827507000f9b02b5bceb9af6bb97d36,
0x4e0e906709b103adeb5b6d5855864b84f65d9a973de0a09b84050d14c007d2a2b71878142604e0e,
0x8542671648404005b0e5245f67882a3650c7004678e1f86c530cc3b3190771dc5b564894d8781426,
0x8142e095e292c2a18d03906b70aeb5a7edb560c6558643d6244c86f1450d44e3e274530007b6f270,
0x2b53e7d1c714c005e98b9f15b7f9bf322030c8c446d352ec53405f69942d100900f21778e702e0b5,
0x9ee21900024dc75e6189f1ae6bea818c006519b79ded23990b786a315b966226868534793985aa6,
0x7d16c620436f5f656c130d6039963307e94230128904178a3e0a8098f0c719000569fe7358881618,
0xd60580db390a55238006287e2f2057d174621cd6f6c456e650d603311b37c46a000646287e2f205,
0x56c3978cca2ec00098270d60580e55908b50002d07e55890402b4006cdbc9949d001bdb12c599427,
0x5e5816ce6c190002397439de20a89d2d69d6be7c5e5f12ee01816413102556e702f88e0018890a03,
0x308e000c8312031a800862a8b9c640011e46139859f21908b18c63001ea7b4331906a239cd7d218,
0x2766c996625d013130a409605938230b0919223e024f5001f4861816ce6c2ec0096df100d8183a24,
0xc9c540574245ba7888e000e71a0de920139b0122723e404003d48e3206a80d350c9c594cf5001b3,
0x5759871dea7b433670f56bc8e6cc9d995746f6e9a61e2030418908e000ad239f63206a80d1b4d50c,
0x1bdba5e21042e3a2058911b0320e1a8b502e55920242d4009b26204c0b09605920232ec002edcd,
0xb88c8f901000e237a3e378006be8c7355d661c7715ea7b4332ec126cc9c2b5f62d574388de8f8b5,
0x855cd5759871dc57a9ed2ec3367012270ad7d8de5d08f80e5a00e240320e04c0b92032954248164c,
0x9c1010029e5c5ed670bb001717aed61a4b5001fe239172d5016ce65be5cd575c7715ea7b4bb23800,
0x158980006f41ce31651626128a19c6260004412c2610700158a205967d10261b272a0740c0009023,
0x4bc00714094d63e23103001af6f6e978841bc1e38900c83a9804c0b85012920098fd03262ec55a89,
0x3acf559581bd32369838e1a900128a19c64c80094c6a7c5ae4be0e0322489c46b60460001302e48,
0x7c4136b90b70e27032406a6931bc5f459256c87067e0611800559581bd3241cda425165d9021bc00,
0x7d0937a9ed5d1cd0cd9c3948f7da03b02b7ad6f14049887e1b93891788d9119c5025034d4121aa6c,
0x1bd2f9220e0322489c41788181180004024806053782e789748f8d92310c931c01bc006287e2f205,
0x9b2236cc630012048d3b18d7a62e7c56c8e2ed98119172e2629c0260b5f6b71c7715ea7b4330499c,
0x9640b1bc0014d9866de77b6ef89a1a5e98b56c6371c424f8a5838c980c130ca481bc007d2f9604ae,
0xf8007a9ed096054bd01238001be9e6acbb7b6af48619492ef6f57a62d7418d5b274423268e2960e,
0x9c03e0f800abc536ac53002ef6cca55e842aa27c889af1080004c8e22d9866de78cc3e80e1a0ca48,
0x474970f8000f86328a0e9b0420f80045c9e1bc63856656cc63001c52369e1bc001bdf69942d10a0e,
0x6700b5c6466586f000995ec95ba1ed9000918c0083a6a26442000c59eede6e44614eef5e98b56c3e,
0x62c8b75c6f7f5951bc006097c9a88b001d756c9764dfd4aae71081388063990db5d0e523c8ac19ed,
0x1bc8d5f2649842b82185261937f52b298ae001df845b7260008869d6dc8e001d725d935008d0017a,
0x5d08f80cbc65852715c3976250c43279e2802c30918c5000585c5ed670bc002ad75eaf249ab2ec00,
0x859df62cc50011e5e98283842299453240075c8d25d7a62d2a56ee7108138522018e649842b36e08,
0xb1db6889030011e859bd7d9b76d20f9f5992657b8cea853dc340400aaaab63cbb2badf314c964dad,
0x42400138e5299e77b5f6a1c1c78ae9365996f50c8986a40e315e5844a9736d84578e2272503002d8,
0x40c004244e299037b66a1097b4aaa8b99030014286524bed996ddbd7d8e878a7d8ccd92657bb614f,
0x19532002278980c42400a0103261df0adb7992872657b4a945aa1bd7dae67a82d39433a06eb8d405,
0x8c5796112a56845725e311400030094c9ea071e235d0c454651423e194000cc128923f104478f90c,
0x4c9426d04a875090b5f61944588aa86b8650004e395ed7d81c78ae96d04a4244588aa86b932001c3,
0x4927d6dce878856365224953d431a2414ff70a044140059556560f63d8005f08b992619f42b37283,
0x6105656922495c978da2144a98e805548069d6570adb29050d791891140088aa86b93200142bee19,
0x55d643d98f17a84a0105138e5299e77b5f6a1c1c7882aba4d9199bd431095fcdf8f93270c458c66a,
0x6114f001691651050cfa1940062d821a60e1157c19664986490ad9726045002aaaad05002b43e555,
0x68999425656059c4f4ff708f2811521d445001e753de310181001f4aa1846ba1c5940070dc98c55d,
0x40400ab505ad0f955557590f663c5e116c4b161704e0e1967d5f28447918858566ddbd7d92283e87,
0x614982382604e7d595424aca66040064db49ee1d65565002b43e55555cf6b105e04e0e195019f57c,
0x65981479188597f6b5b4996696f57b255747d24070c994252a1a0d89263d069010017c992610ae08,
0x4058b60a0e6a6b43e55555cf640c5e5f0659f501001055eafaaba7a6acc565a4a6a40040505ab9ab,
0xab2adab899ac2b14a873586b36a40040c451140082c1360ac4a41010004540445002aa591030018f,
0x1cdbf73dc38940c035ed60400ac96eacdcf002b0665c3425bf002b43e55555cf6178659f57ca118f,
0x4158fab6ae99c2b6058b5e8989e88bb7d93324450018187ef8479186d17f9f57b254997ea3f4a8cc,
0x4797c992610ad810008e4242604e1770df46117b8727d6ccc90012043845676140981385e0e6a6aa,
0x7f585261656552b875b7324008591e6d1fd0017b264937d10b929c56a4008220e04e21a75af9b9b4,
0x5104e395ed7d81c844008591e7f5bd99581001055eaadab9ab659986048e3242604e176a6649f42b,
0x44197845b48561d09a14bb0703c96285400138e579ded7d804015e3071e29183885400ba512788fb,
0x3d86917a15a12808896948a621c962548f288c00bb0703c962888005f2649867d0acdc5a459a0c98,
0x3d5bd3d400ad0f95544e3d9ed1781c78ae96f61b87e22489254f1024080063e7b9e8c9ad0f955557,
0x270de3d400395f6409055e933ab53f9ea7c6cc64661cd71dea7b4330304e8915e104037888f96ae9,
0x13b298f555d744157a4cead4fe7a9f0a06cc64661cd71dea7b4330304e8915e00e5b1006a7d935,
0x78c392d5ae8ad8a45d878edb2809d281d8c8bc008524b0d2030ca2e0027b9ea15854005e9779e902,
0x37ca18f8df000a6138e579ded7da874c81cb1de27355d0a8d94317f37e3e0480d8b99f88a4400c87,
0x3ccf3000e1565673e0e100081215294b4e138400735c374170930000b81c91638001e23650c4557f,
0x3cabb58abd58c0054a326018c811286e1530023f8f9b2809d2632044b189904843854e0014e54d63,
0x43d443ecf5001b4129df425979262f874260b6147d99f88a448e1e221c2a365152854e0255381000,
0x43d443ecfb0010364a2348cf55f27d40ab4af8f9556b655cf61a6b81796916510854f358e04844a6,
0x7b6e97881c6a8006a9df6f5b4995aa002ac552ad3c1540017c9f569165103edaa6d1df81000844a6,
0xab67a9b10263efb48efebfca08fd175fd0446cf5002b43e55555cf617a04551926a94c485f62984e,
0xae2baaf2bd57d6f3bd5f002eeb6ef24d9566d4fe1466084400ba4e878a04000f56aaaa4157a69992,
0xbc9362e9a2828ab00094bc8fe250005e094645e42ad727b1c1250004d8ba3f95c5d8ef3f800846b5,
0x322030ca4894c2685db46c6708fc128b89478a3d071f60f0940002a8e95f3e4942ad911c20a25000,
0x9f1026cca563efb29906aa13f6619b79ded4261a71dc3b611a4f89c716492505011e3f11c005786a
]

private def ch_6_1 : List Nat := [
0x1bd19a1b87d09bb2db48a621c8ab00121531f62984e7b41c78ae925000aa9055e992652ad9ea6c,
0x6e039944470021d0982d851f68899f91238788870a8d9454a15380954ca1000942adf6994e5becab,
0x2ad7c9f569165103edb4129df65e49284a6138e57b5f6a1e32071e26198c85e444b0268508700de3,
0x2ac00635a7704ef7484e0018b60a0e3d447ad2be3e555ad9576a8f3ae0693d90358c5e6499454a7b,
0x79c6a322034d43271653320006d1ad4ccef0029d239af9b8c4000262ac34312032e80079d9bbf655,
0x4398f108fc4a8fe0017722c8b002d94dc473d4003bddf6999340a7a9f21963ca6b653211dab4819b,
0x865a62984568ca5aa1116fd5e320c80012129912418f55158f108f5001063f906001a011c4700120,
0x814b909dea4f9c72ac00115a3295abaa17451d1170d9b7b6e5424f50018b6097a8388b11cf53bddf,
0x66ce47b5f4a85c7071e205d1a925c539000620b9814ba001959ed8f4e4ab2e9790d2037d2d75cd88,
0x6b665988c4c018109813839a69b1b73d5a07c9ab5d1091edbc2ace463e7b325942ac004e53b5e468,
0x5de649842b82185239b729826874ab000ab5f177992610ae08614982399309a69594ab00216461fd,
0x88565098c80011e4ad7c5de6b992610ae08614986dd958861d098c4000157e5b9404c82ad1e4ad7c,
0xbace4001a0428937a97465827815a90b0d88f493001b125530324005f177992619f82b821856d098,
0x3919d33073a3c1f895c35bab023800035ea7b43334c1fbac4178a393581f00174b99ea361e20cc41,
0x2905a051ea45174071e235814001f99c80f238002381603dea92c1c788230aa3b0580023893439f7,
0x310c8859187f5ad5fe7e9b66598b0060594699954ed2463d7b2e8c99023f6dc9951c8e05a0ba42a0,
0x9e945648a40013748d924cca08fd7f271352900077e196549300001769f5701fb64db46f66505800,
0x518b6097a83ae322d9424cef6dd126c4a43f9924ce7a63d232823f5fc9c46d1741014000a463c42,
0x811e26c51b0b81c815ea5fe3f8f4120b2622ac0086e1f1c093000591ca6205800aa905ab6ae2ac16,
0x435892e8006dd12ba604789b146c2e072057b57f6723d260e12107a201281e80005af224db744ae9,
0x4b549400ba0015959cf832400575848acb3904c47bdb86f8ba7fdce741703200063189464c4001e4,
0x38400675546490e321f4a5d7b38400321c93200003a2501a576e1be6c9e4434ba632413248121529,
0x6490e3be9732196b1e46894300c0005ec997d12ab98ef002d94dd03648e4001ac6a0e1b652055192,
0x7e4ab0c0300000f08a7e905b5311e97bc882e800165a21ca7e9dc0f1d9252ea3a0e4e13919d40d94,
0x992610acdc262e97899c7b41c2500025121531f64b87a77e1b87c93671e77b6f2071e20aae91b8ba,
0x3c2b02cc00592ac585a367614ab6ae1cd4209a17ac12a610b36d9f7261ee671ed71cab0019463d42,
0x3c0001c186850754b1b87a5f0224e40010e300c00005e5a5103ecc8000c03f12a941ae30000ab6ae,
0x85e1d43e9a1c2146c5ba788751042e8152c08cb492c980cc12391978fc2092408890f5001e974dce,
0x68003d5f69e4dc44ae97882e072057a8e485e380982465caa0664877e27069b10223d068000b4e5,
0x79de2670d943c36000593201a4891f69480631d63c1b844cb26ca3a729e5105e2366e943cdc3ae79,
0x632147f036bb1220d80085c2d0a279260dc65ee978a38320001d9a585cf0089b22623a729e50d841,
0x942ac94000b3ab1946492063e643702b44ae9a0de2260410fde365da8918c03000044d2c2c875,
0x250ab651924809400164585a33dd754f18e694f0008ab0009464964ab19d852adab875ac25665894,
0xa14151892e320366d4c0251867a489071e2366e943cdc3ae790c0007a9f022489001a3651032ac00,
0xe03a78cc00007061a147a4268759c79def22094002327499c6e0df8d06e0d8000c17c9f41a7cdf9,
0x4419f8e1e20d98c4b0626e2070e5e30e8039e687284a600c006d4597cdf90549485e448e1e20b679,
0x671e73c279221b83702b7968301436000c000c70252146e0754b00300217986440982d1da147d887,
0x2241c2859c79def22003000df874dc0b6792840079cba21c004891f17876696172018c4ba1d758e5,
0x7e5df87ef686d9c7b4159e487071e20a4360017c9f5b4129df65e4900c366d4597cdf995815631e9,
0x630c495919019808ec89000023c002001f37e5bd03e1f21c006d0597e61f03c4a0027d6d2fb165f3,
0xa1c6e384ab2859d40d924394f3be971b800b652040d9228400630c446641215494a52d4008500002,
0x6b2ac4818f11400115a340d322858f1140005c38918ab0013eb5e4c71d112d5ae284004ba7701476,
0x71e20a8d9225b86f8c920485791d6799b273a3a7943980c6e11ca6432875fc058fc502ae75114b3,
0x59a21c8477d9bd1161b058000b4e5bda771793d639c200847001bd199df8661fbd99c79ded03e26,
0x6948063002759b844db22ca3a729e5105e2798d92f63c17dea1400d45634395f6198160003612887,
0x6f5f37da7d0b4e526d7d15a14490753a1e24b12868872339e400a7792dbb178d479803000164891f,
0x33a1092c370d60390dcc00c001d47247d2c188b4820160018b60a0b838f358c695483000c1624db4,
0x6e5010c00000db976815701fb6d1bd7ce7e03e1409a179dc16549631fe0b9fc5c0ae081892c4a1a2,
0x7da7f0be170ac4a0017c269b91880f8514817047001fd0d9c06d12b1140076a21616170983600015,
0x9e1b90540f852772da050b8b909de28b9e76e99c454300020b0c04a8227e11c300011e859bd17c00,
0x4959c79c510f23e11c000540f85277348b68153d09d9c79e2e11c000d9c04ad2783c300b6171e585,
0x2e62e79d2467051001885fe050b9e20a9ba8ed34120510013a11db9b11885fe01814d20b8277a93d,
0x15a1404e772da0509cb98b9e74919c144009f67e05413b1066000471589b850516e4159dcb681427,
0x11c008529d03c850013a4651f3fc8100056850751b8b426e081fc00521284b0ff1b8003c8471460e,
0x7d9c019a0f666332142685c4782c4a8205c1b88126c47000471fd5258c5111c0020475549633c847,
0x6d52c2d1b8820300017c6e5da0540f851b46f5f37d82685e770595258cf20c0160011e859187f45f,
0x9e4155a5f90580005866115b458ddf8855265c2685c758759c79c340c11f6d6576948881c1600094,
0x9a176161d0c000052b43e555adab83d8470592b700dc769e1884365f02685d6319a1d548eb1d430,
0x115a467a147702685d850c000701bd7ce0f68447001e16919e8521d098450012b701e16919e851f8,
0x815b7820be2fd24144000545d7e5246840183d88815b72fe0811c000583047a1611c160003011de1,
0x7ce771f466003006b451000479f8517e40f850269dcb6814b9491a43560f11c00684710060f9dd88,
0x3e6b6546b858d52558f4598842012c4e8669f81504df9850721c276198005f45625a147902604da2,
0x6508e4ed8f214006de080aea01c2b458966b8481001936be6e1c0000060f8497f6de0883a40146b4,
0x199a4685f37e4159f80f8502685e7798c85ad0f9ad951ae163549561d4f44e8811fc47002aa69993,
0x6c4b015e3b15c00549561d4f45987d47d2c2d09b82081001938c07f002b4588660011e859187f447,
0x6919e686147cdf909a17056779f87fad0f9adab8206ba58c5749db71de0815c002da052e4274564b,
0x6887284e76bb02b4967838cd0739e27a9be382070a8020e5808ea3e6c45045487001851c6761c400,
0x9f81504c5d7e6141c488ad0f921c57001ad5de6922000ad2b6546b858d52558f417966200844a12c,
0x2fc88001a467a147e02685d851c400784456919e851dc09a1761445001b415c0183e125f1b78220e,
0x711c845888001416f8679798027ddd71a484bded86a26238003d05e59944b85a26fa02781ce52e06,
0x51009021ed6fa26775c472116238009fa760448855958ae8f223983134a392144025ed6f867899dd,
0x22270640055958ae8f223a7924caa06627022ea9208e002448e1e20e9e30e0930008e60c4d28e48,
0x85e610982d2f9f65deb43e50fad9b1ae24022010238f416566505442005e54a79ae84d24e482a819,
0x85c260a2147e59e006125f2615deb4ad951ae163549563d0595994120077000777e471006125f185,
0x7e29a5deb4598661f45c00022679f9006125f2645deb4ad951ae16354956bb0f41651f5988022000,
0x5de641dc001dc2b2221499c261708e5dd900045c002b4ad95155ab858c8e000f417141165f37e4d5,
0x8220e064885f077ad0f91727e05413175f98519e84887064005dc779842b1dc00005f8690880017c,
0x4a0b7064000899e2601400014556b4af8f9ad957ae0033d803000160641455c1600047114574adb7,
0x3745e3b27911400b84847cd2c1c81a00069069f37e4151846232146ba5e20ba0505214098d11d69a,
0x58c6606566200458519e260844b0597e4140a21705000098d1a6a1d6dc451647d7cc45001465111f,
0x1df6919e8521d098450008862d825f20b83a7d066b43e414050005e88b06400ad2b65448eae0f4,
0x1155158db49f57c0059e686147cdf909a176f415206771140016d82850016784700019005a11fc19,
0x9dc81114001d18b85001691a17e6fb0540f9f81900014066b43e6b6ae0471147462e140059e05000,
0x142771c91f63080009666e0e8789137982a6c8bd8f047001a4685f37e619bedbd0567e03e1409a17,
0x495be380e3341e27a8020a9803123e8ec0d03a2586889008006f4e57d850001244f4cf7a85e1d9a5,
0x4a0ce008002101a4b1289dc157e4cf33a4b0680003c567e44717450598800691f466776882f1d9f6,
0xad95123ab83d16319845005df60a0b839b49f49800a14098d11d6174901a599bd7cc4733cb492d2c,
0x1906801ad0f900801001b4beddf6901a00001691a164df90567e9b48500400005df14401002b4,
0xaf8f95448e158f33d2f21987268a770bc767d9251e8d07a966071e2200846f82a8423a7383981c02,
0xab4a43f9929e98f48ca08fd7f2711b45d04064009f40f7e402aa9055eb0065192ab4fe29002002b4,
0x3e6b65448eae0f33d1631981a165f90882885c010013851aec85c840bdf65987a06800aa9055e994,
0x800745d4761deb06c205803050012212162d8282e0e690d1176144b89877db7449b100819ad2be,
0x25c424a8160019d158bb2f097a26644aaec0ae083c4a550c14002d90f80300112008020012c518fd,
0x788ab06800bc8dd4b113368fa78943bc4e67b5f6070190005e165690521404c1668c6543814000bb,
0x1ed06a1a06800514db265fe5b1842be04ba48f78a037de4146c3d8d6420880079ded0d0ca78c1c,
0xa0000d433890410e9e205c1891822000287d8220681a001e77b62e0d04078e1a0ccab78a2408028,
0x5d0ea43ae818e4a0f400852670981385e0e0ae6a059a34381912d090680c089ea162c77dd845ed68,
0x559580a19d2ecbc25c166592a04d08b9e200f6640ae082950e70c194244b050002657b8202b9d54c,
0x80cc592a49071e21a40b79ee91a832702530f800769f57edc00a0005eae3b48157e40363e7b64814,
0x2ecbc25d7b6592a7d108b9c3d0f400a26649a82b820138519d2ecbc25d964a8db29574438e523df6,
0x11509459c4114007da8d530500015817872a0845459255f49b7984178e4372847001c8341ea11400,
0xbc81926d5844c5e3e943064001155819c7d4241a13c0ca08227a9c47211606800179a21c847a0867,
0x91e460e9e30e1e207020244508900a0223f255fe5b07805000adeb50528a14019069525587205000,
0x7e40363e7b6483e0f5a36761443a670981385e0e0ac14b019c79ded0d06a8ba031611b0cc32658ac,
0x109f7bac3d001fe5b0780e800482d9474ed25c1a00016674190011e485a46542862d7a56ee3b4815,
0x674bb25c994a819000130581968e2e438330f5f6c181c7883a35b015edf78e5c706400394400e97b,
0xf80062d7a56ec06719779ded4201a0667599ce5675742ec975ed2a7d2e7bb6e80f4000ae0806614,
0xc05f74a9c33322513c002ec972652a11c0085d0809a1465c3e10800482d9069ed8341a0019667571,
0x32f113c3a394dc7da9bba5e2bc04126e2411402440020005011472548450015656067140005ec99,
0x4acdc0e97b2644f7dc0c79e2e32833bac020017a0f6b7ad402065e70304f0e8e5c1802001ea7b433,
0xa7599d9d2ec975ec8d4a9f45e8e5b9ef75d196bb50eba06f928020002b8204768d9d8510e09802,
0x658259141a0014268d942ec979ec422352a6157abb55b5d08fb5019001a4654289ed92068426155b,
0x304c278c42002179bec50b5f65d1bc7aee87a996096450f4006143685e6f7002d7d9746f1ebba1ea,
0x9d198734331e0ad06400b15c08744f001bc7adeeba1ed66196734e2789f10124602c188390911400,
0x7b598030224241a00019649a09ea7b408bb6512b5edf40695b0f44213d74274457d9eb7bae87a9ed,
0x2545079ded8b9d5788270482a8f0510019b0322b14000649a09ed0265030a583a6cd7b7addbba1ea,
0x3514b15c005ec997d237141e77b4958b9d5788270aa3c036258adc3158000c2965003aa397b445fa,
0x64001240648919a463c668b7730a990c5800306b44201b0498951c52c06bc49f79e3d0f03c0005e,
0x78a03b02048b0410b9e3816b72bdc908eb592c338a457559580f1ed032f18954b3a4589181dba9f6,
0x19678718526756c2604e178382ba681a509a36505133456abdfe24a360eab01e1f4228dc35c8f,
0x14400228dc35de251604104a5abdfeac18a1fac08b2b715cb1ad556562f152ce916246076ea7d81a,
0x80d9b032250881a144a544545140426295d5bad765e1e92a466c0090601d7da3d0b01a001fe5b07e,
0xa80d8f0580019b030508958a8696e65e46926520fc35788096c24b0aa3b08c56001ea7b4270d605,
0x78ae5072a901c0091a4707a1a78a250a80d8f1b087a5c7141e0015d5b8c365e5c919b007a1a78a25,
0xf00d000512951151442159e78b83480c270c8071618a2c5eb8adb00363c01c0007807895c308817,
0xcc1227a288f8407d82c068003341a01c8a370d723ed178a03811970ba05b0023ade4bad45755958,
0xd4128160366c0c140238958a0895d5bad765e1e91db00223f01c000848678e418e84108db092e5c,
0x34005091d6500725c5301c00678718526756c2604e178382ba680d0c296144a54441a01dea7b427,
0x71dea7b40d034000c04f068001456c45cb8a2a9a048260b6147d99e388de789ab044096624842418,
0x42c1c002af034716143685e6f7002d7d96c6f07b8615a7340d001fe0685145cb8a68268519e8b5ab,
0x6143685e6f700260b5f65d0e26f07b78a180a9cd5759871dea42425815c30624508c069223c714a8,
0xc97939de27aee87a9ed0a8d866068426460181e9212f09e968f0a0084007140942e3f2a01e00071,
0x108215d19e8526704e966ce187365b0122e969797aee87b598031090881a0009d861cd96c0480e5a,
0x241c0025b01203968325e4e7789ebba1ed361981312f919c50250b8fc6d01a27070000341c56c1a,
0x6f07b8615a734210009d282187341c1095b616179bc2d7d8e21ed5d71dea7b4258140b08c2c9223e,
0x8519eb12215d1af9b81cabdab085850adfe1467445e2d389c571dea7b52fbd0100080085e6f0b5f6,
0x9a97a01c0064a7b6519548df84092b034070000243df8066d901d929ea7b409944ad2306a0883813,
0x9e050caeb10440789f60a82c8f23e6c09e97019001b92200d000074811d14d9e220718505104c30,
0x3109890417881805e4601c004811d25ca2295a467a149aa7d444265e69a7d05079e2e0d2030cc12,
0x70dc542c19002d901c1964a7a9ee6940994655b34ad2343e187344296c0496979ba1eb7a9ed66033,
0x788d60c0007a83009827a941a06800885af9c425069dba71790c0000655d935cd06800661964264a,
0x76e1c610300017436c780683076e1c5e426a9c1a002e85e5260c15d662c742430001cd72e034503f,
0x7b40c13d9842422068007ad5d6104f002e80d9845744c001cd4514a725e332c3c00198b1d090d800,
0x5e8db0597404e14397067b64a6703e0580064a7a9ee6940994655b34acdc0699e850260c03c131ea,
0x9827814120cc320aa9abae3c101f66c02c7ae3e659c391d090201600142439a4654979ed404a8ae,
0x70e250305279e2e32833bac1a0001a058a54452a3b897289f4141e77b5a467a149f4348ba03755e2,
0x8519e674bb00800059a36819d85142438139a97a4ad403b8cc1cdf70695d5b9c978d9c79cca05800,
0x3400056d204e140357a67ac4a4007002dd055f900a649842b8200d6155b01c160e8dc4ad7a9a813,
0x75da60519000a0b01c0d7e20c09a149a19e5e92b8869070002001a4654289ae63b8c268517a03ec8,
0x665c77a9edb024a04ab7022b58fecb559581344b1ad0747cdd01c00745d4761deb06c2006c3aa905,
0x701f69fe6501c0fb3614659c309a178aa8b4907901c00a56611e55b5404422960659c391a2a8cd4a,
0x340001df7a91795ed2a985b60c22009807001f37e483bf17a7d5dc6f408001a19cc835e9f5771bd,
0x6b9ee7a1cd01c0008cb692d0c0dde36e9e2724915ac1a0019670e2a058001805a4a814001f7a914d,
0xabd976ce4613cac7354a03400438076761409a17a2c794900d052af05ab073d842bc739052a06a71,
0x701bd7da7f12a6582007681f28cec6b32959847956e8b1108a0980d802a45e5b388007002c76ad71,
0x641b309a14a880f050004eea4409b37d5dc995bd0340063e7a9eedd82d94654086867320d7a7d5dc,
0x5e41600120860167e5a16e40d656c8b8d7a034000360903400afc146553b03630684160027b9b663,
0x6527b98e66b8d9009a140be080581a0500f476a25e5b67e80d001f97d1a15e5b9a9d7a06800881d9,
0x9ee6399ae34b99009a1405a9503df99cda1058006920d79c14a41f55e816000902095b05000035a3,
0x5e9f5768146f5e77cd9cb65717caceb1814001f9685b90a195b22e35e8280013ba65020a00068d94,
0xb76fc021f576ad96f5f67ca7f996c671dab5c6af65db393e522280f56e611e407001a46566399ae3,
0xd9ed02408001d1751d877ac1b0801b0eaa415d76980264c07034164812373428afc144ed9040a7a,
0x96059142401a480780f0025b012039183201a480780d0026999261280170ae499c6411ec2c5763e,
0x45e5461e05061e20b8140002d7d8e27882a0600803d5d9507e03c000d9c37a9ed4c00d1095b6166f,
0x3780d0010903e176155b0503670dea7b5300cc0c10a2496c41101e27d82a06008034080015d7ac7e,
0x340002208838702800f071300355d0507e89a5402c08002649842b03c0070e337d8e2788d845c9c,
0xa41740349d02008002af10d5a085ab45dc77a9ed714b898a710482b9d0e2379e2046484be0e06109,
0x5b4842014804400adeb5bc41155aec5a411000f1121310440045e5a714c131e3a03400a7621b11af,
0x92997b02b7b3eb555af13c4494f0120000e31e37024a88f80e000128f0c70263e0b271044f95a84e,
0x56e1d70e2408930105e2992679d02a6e8185d09d035797c4050480603a460b042988110140007a3c,
0x75c0201c157e5a16e60bb48135eac4a40060013b641029ea7b0202604c3509e1782e0e815854240c,
0x2821a8fad6924340e5e78a01b7d83b0440071dea7b433014050027b1199003800751d877ac1006c3,
0x6e974145bc03405000055c55d65c11275b35d2651f005001eb5e5172e1875fa018166209c2e7a9e2,
0x5d1c001400734080981385e0e6150956e1d016af6adc770dea7b5300cc35032240884178a649d02a,
0x4e176117ba5185a9408002d9481237c80e6553b641029e805069f48602604e175e6a36149d1921d,
0xc080d000082eda0676147dc135e6a302000021a0676147dc2604e17839790c1b64a8080001a7d026,
0xd41d245e2101e39183803400569fe725e36204178a410a80e001841ccaf1e12a5b1ae17df69c665,
0x9c8c15404001ea7b4350764603800492944600e610af1e00d9056c7b98817df6735c77a9ed56df1,
0x36366155b875680e8732bdc06f48a7d92a90527039c77b94a6b8c6245e29c63508c048b84080de3,
0xc4c680d150fde235c040000d12d2203400178a75606e3980e000655584b50d103e80d001c365909,
0x981385e0e0adbf013038d98556e1d0eac0701bd7dab749e65ad40e19556035098c40c08a2e92e35,
0x78e3a105e20a41200011735c97b94a610c69622809e2e04800575e861011002af2eda06761443a67,
0x4aa252a0548fc0c001b06d92a3b8cc8940c07de77b62e081e209c2a8f014000126c1b64a873575c9,
0x280070d9642414031ee5e5845ed2a96269148277aa2592c0a150108fc0a001c77a9ed928d303009,
0x42599b02b7ad40e1940d5580d001cd725e35284031a28030006761499c2604e178380ac0c126155b,
0xb9c0db117436e645edebb2996028000981385e0e11e699929436d855d15b875c06f5f649c0c13dc3,
0x97ad7b99261359e20444178dc902c0070d96426268220e03c0b2564990009024004380a25d2a,
0x4c1147340d7ac4f5ee6103400659c77aa4a0cdc542cdb1b6649d2245ec450f5f1102a16144256c0d,
0xa518556e1d031f66f404001147340e659c7064526a5ea08a6403c004284f6cc0e0029db11742740b,
0x1c157e5a16e4060158f9ea7b5e99502004029a07c80d0981385e0e4240f0250a039b302deb5d17b,
0xaa90575da60099301c157e406011949ed9063c0300400745d4761deb06c2006c3aa90575da600993,
0x745d4761deb06c2006c3
]

private def chunks_6 : List Nat := List.flatten [ch_6_0, ch_6_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_6_ok :
    checkRef 4 10 1023 31 948 73 0x18000000000000d000000000007fe00000000000ffc00000400400400400400000010400400000000000223300000002300000212222004040000202020220202204000204222600200000203e002910b058bf2ad610000200000000000000000000000000a00020000220a0000000000880020000024200a0260040806008821010000000000000000000000000000000000000000000000000000000000400000004000000000000130044003080000000000000000000000000000008000000002800008800002a90100280088000100080058010800000104003330334e0008000000880018b2d0000000000808000a4840004000004030074e32010000000000a20959500000000010100110802680e7009a022400002002555555000000020837777732000490000c97773733370000000208777777306010000104124224904ba0964081df9fb30000000204d2496480000196492492106181feeeeeeeeee8000000000000000000000200000000000000000000000000000000002080000000000000000000040000000000000000000000248082a8024a0008222886ca177750f7730256604030222333020322517075533020000006571535575500000004003223232004400042c22f74302047604074476205746762455665604630030040ffff973dfeffffddf5446
      (F_1) chunks_6 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 129 (fun hT_129_0 => (split_var 128 (fun hT_128_0 => (split_var 123 (fun hT_123_0 => checkRef_sound leaf_0_ok a hT_123_0) (fun hF_123_1 => (split_var 124 (fun hT_124_1 => checkRef_sound leaf_1_ok a hT_124_1) (fun hF_124_2 => checkRef_sound leaf_2_ok a hF_124_2) hF_123_1)) hT_128_0)) (fun hF_128_3 => checkRef_sound leaf_3_ok a hF_128_3) hT_129_0)) (fun hF_129_4 => (split_var 130 (fun hT_130_4 => checkRef_sound leaf_4_ok a hT_130_4) (fun hF_130_5 => checkRef_sound leaf_5_ok a hF_130_5) hF_129_4)) hF)

private theorem refute_cube_1 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_1, validCl a cl) : False :=
  checkRef_sound leaf_6_ok a hF

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_1 a) hF
  cases hc
