import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2`.
Each cube in `bin2` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 5, 26, 38, 81), [])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x896cf001d77fece001f480591804007c1ff6a1ff001715c93c4f0006f5be8256800168519533c0f0,
0x791bd5a1bc6c4139ba4e8dc3f7a412b4400761ec5a2d0001b51e5fc741ea7b195258d9771071a48a,
0xb4c006d5b3482d2002d165c727e1d06d5b3482d1002cf47520b41b37cdf86942f7c1fc654b3751e0,
0xb4dd06d5b3781b17723d79c2c0c1fcb5000110408f62a6fe3d001d4011b50100072dd1775b1719da,
0x5c92eb5c008dc1290ce1204e50da078b81f8417b09e61b58006ce3d79c2c0c1fcb540065c727e004,
0x6c1a984263b201f81ec4538ed18104b60004190a69ad6b214eb12d8001be35a0983d6d5b81f80d71,
0x4d5a6544732d13a9e8952b166895bfb6000b25abb61b66e506429a6b22d6b114b24c954ead6002d8,
0x2b0ae86ad800237049e990c430d9e7b59bd80a4e0d03f9bad6002d6b614654ec4b1ad6001b66e532,
0x151598734e8951d9e7b6c0051953b12c6b68006f4b393a6e0fed9002d668a28884120da43b5800,
0xb78006d9b94c90a5ede18f196b74009866309e63002da6d9b9b6da6b190ab11a350a211cc764eadc,
0x8dc127a443895bfb66dcb25ab98eddb79b06a610b201f81ec4538ed18104b58004190a5ede18f196,
0x90c1304a37b70000d8349ead9001e0791d06f1b1769dc922d7b55f37e1aa4642f7c1fcb6013b59a5,
0x168415bc6c5da77248b5edd0010b465bc6c5da7719286a48b55f80b60f0bdf07f01f81d95b6644,
0x80d715c92eb4400b750b466dc6f1b1769dc64ad8869a263e48b55f80b60f8828d07c150501e9e6dc,
0x4c128a2dc001cb7b10b6c5da71ad6002d1b5adc7a9ecb41c479dbe825051d5dc5b56e928cd83c25,
0x6f1b177248b55f86a82f7c150afcefae4ee11e516f6dd12000120474f8470016d5b93bb740091243,
0xc20f7f0a90b1f89329810ed776a2a3319b45ad7002bf3beb9b74eeb7c006d6d11210542d684f800,
0x5b56eb7ed1b3cd95424a2ae10096035c5724b93e002d147505541bc6fed77724a3360f2a6d1000d6,
0x7c5ff645f40bdd70013e760047e5b37cdf86402f7f1f16553e002d64f9d07a9ecb41be7120979deb,
0x5ad6c4a6d0001bd70a029b8357fc006d44841509781bd809b37cd905519d709e99b83512000011d7,
0x542d081adfb4400b4dd0b5c00675e97adc47b5ff47511666d080c389bc9015e0fb44005c57226273,
0x33df464550b82515b56e4ba030e010a3824a54a228e4d12000264979cee0001715c92e4b800b451d,
0x77c130e5f028800174a3a54290a225288004fad475c487a2d7675e97adff71103445ed6f199b44d8,
0x1c63a9df540008c65004ddf07e4d174a3896970c4179e0a3001f47e010101dca3a31090a29341f,
0x8a6e066e515b56eb7d2e80d520e21a9bca20bdf07f03654234102310468e0902515e860d42b28ca2,
0x72d686fa0976edf65d54675c47aca3000a276dd172ca2001977a19d7a5eb7fdc440d117b5bc6fd99,
0x4b93b819bd4ec0065ed1551a8645f07d02fb4400675e97fd03445bc666e0946df549af6aa4db4400,
0x77dbc542bb444de26651b7d526bdaa934990009925e75264006f5c980abb001af6aac294d79aed78,
0x2e5e98687c289715c8989d56b5b1292600080e6f18a0f104427e1e70c02c7f0a2000a2b45db775c6,
0x81c354ba4b9b817a5c5417ed09e4c8150005b56e4b92e001508b4300d9fcb440004c0f7ed5000084,
0x6f11147454afedf3beb9944ee11df07ec2f0e9f879da58f454001526a898551bfb462b898e619203,
0x15e0fa38420463115000afd917d1f73beb90bdf0694ee424476f2516f6df2600076ddd789c6aeddf,
0x666d080e060dedf9bd5215e0fa3842046312600015197261525519d7a5eb7fd1147599b42030de6f,
0x1f574e017e42f7f2ce654a3000987d5d3805970bece2640028c99151d165de8675e97adff4451d,
0x18c604793d002359d5c677cde11800114464f445000477c1fb0bdf8696408f43079c47001bdb7de8,
0x5a54e6ddcdb40450006089ad071dcc412260029f7d977b4000699b713d34898006d9b26d10a7fc00,
0xbdf47e1a59003079c4011223114460d43977e7a89dc60a40f76e2163c31a3e700524892dff3c226,
0x479776a5fba5da66b13411800afcefae6c03baba7a202825be7b10b465bc68a5111c971253b7c1fb,
0x7f1a94f50647a0368d7e4ba099c5be02d928c62d8a02c7cc4f049df699c77e847001f413e465f910,
0x931926f95415d305ec490bdf49184f11c007c1fc6a40b486318b5a67cc2c1240008835180460bdf0,
0x6c9ff7cd0a698ee002da539b811c47001195a1be43e4c2a4a90009711e0281dbd4b8370946386a6f,
0x8240b8c42c8b592656d990cf0001214297e18e0381dfe4ba0971dcc77dbe8ae47b46d9648ef001b6,
0x2099312e80c253c0003c20281d2e09463930496499586a430b4e52065b4e949678490013d80d2e,
0x79dc512400981516593b001b85ede165a00555cc24d3a3bc00b69b85a567b19a9b10ef698497cc49,
0x6561a8d03781ed94f4007a6350bdf07f0496d9b23b9064293b6e17b78596801655559524e434e836,
0x11c470013db69516d9b27fdf89810a0bdfc6593d001b859db66c9ff7e1064282f7f17b7859659592,
0x6dc0064954665c49d13d002da59db8494005ad6c49449001bc6aa4d922532a4f06f8494f6c63bac4,
0xbdf48d5b70903977eda4941f6e2535a44f11a465ec46001c479e740e1999bd0f15de8001f88fdff,
0x7c02f0e4889022bb4446000138dc1202a7511c0076c4741d0b5a1be8256d5b92e80c497a154655fc,
0x25613599cd25c00655928d120b6607b6025b7a5213c006be10119cb42d196f1aa719df934de25c47,
0x43169002bcadebd5feb815054001e98ac4310436b45e79bcac88625b78066fd511cd9643255b0cd7,
0x585b825c006d8ee7fdb27e10a0bc2d7c1fc86a8e04c9704a372122d152c35a542595b8150001cc76,
0xaf2b7aeeda4957f475b86c2c64cac45386080a074b8a20dc828aed11500028a6f7ac4228800b0d46,
0xaedbcb6925af57fae1b8b1899b10465391d18a0381d2e92c604c9313b5250020f8406809e5215097,
0xaf2b7aedbcaf57fae09911a374741218a0381e2b5c9714bad9b46511f0475ad6c4a44700097af2b7,
0x59812212376dc007a62b24c3679d0c25566000732d16979d0c9ea2d110952b14b894f96fd6618800,
0x56db87340076dd1775e2719da77daa151256d8ee7fdb27e1064282f7c1fc04c47b0c62509556e165,
0x4ee26001dc8f82c84c006e2ca596cb7e800719da77dff6c9f80e5f07f1064281304a318dc6265d42,
0x40d97191c981d540de1a665c29e05fa5dac425af379df07c318e5fa899fc0bc29a5626002136c90a,
0x56cf1188007a63e42dc676a2b7fdb27cdf803d064282f7f231598625563f00197675548f8007350b,
0x941f94a46002cab2d5556cf173400719cd769df7b1ff6c9f80e5f07f1974190a04d548c46250955,
0x54626919fc0bc29a545f001ed8b6260468e89800919ff6c9f8428732e10c91800769dc84c4283ca4,
0x7c1fc04e311504711c00b0ec5b1ac88fc6242d0365e3e191eb72607550378699970a789ec5fa5dcd,
0x1511cd96431e1954b85c2098b65102c5f0005faf2b7aeebd5feb840c98719da77dec7fdf86a82f,
0x17d926561a8d02d83c3613e7a544b411c0017dfa6e2c8596c41cd96431e12e1e75ee5219c5c52c5f,
0xaf2b7af57fae09913c006d847536bcadebd5feb8261ec42c466a9bc920ee7fdb27e1064282f7c1fc,
0x66e2a26000719df494131523115000b0ec51880054d676e1ec65d543c555b2ecab204fb0ec517c00,
0x12583c2da381180d2e02609494003c00b945bd5b92e5b51d124579c9250003621d3a215e990c43,
0x8f5e70b15300154665bf495f89002c79c441022a494000bdf0151258c62d0b0368d19b8aa2910d25,
0x3c135699f3595e78f63104c0b91251b64e581dbd91c254c97b9480b000360b2448c413594007e240,
0xb114e02dfc0bdf47e2400c1e7110408a9bf8bc548d6330480b0012564995869530bc2d7c20f6a454,
0x2a4000bdf48d43704039869dfa393d07de82a5ea6f04641454001196ddec42c5f119aa6e1bcb1a48,
0x9be8e105e90441003628118007b9ea0ddc47a1eb83e6f10525001f48d4370421aa393d7a11655195,
0x465b711eda02c0b001cb5a1be825db5b92e5b603124547f0a949446415bc6aa4c3c20f8402777c2d,
0x468ad26400044108c62d8a169035da6c854001197b1b725c4711800af2b7af57fae048264a311446,
0x49400264a9772776c906428b42a4003a9af89c44771b24293b3c000265dc7fc3c0a2982a4001d969,
0x77c1f3c1dc1122703df36d10a45cad3c0007fdb27cd064280f3fcf0490f0000362a63b3a8f077c1f,
0x2fcb6448470002f1cdf07f054a38f07b4362a63b3a9df89c1f1105d771b24293b15000496398b413,
0x81d51398378691466e296fc547d1f8041ff6d1da7728e4850a07c253765252ca4700c1256a89ee77,
0xbdf07f013150848ad665554b20446001fa8b5515a4540005f65e3e7a5eb6d84755064445cd725c2,
0x645f76945f001da8adb23b90a5995552c8111c00b1ac811847745dd78897719da77db67fdb27e10a,
0x6c90a430b81380076a1371897001425255b3c45f001a817dc6689df04e286444e788471380078109,
0x8a120049e98ac430d9e7886d85205f6fc732062a4314b31c4e0004e74597645f7521ed6405f1cc97,
0x25c006d84e7d1f87fdda719dd42d91138000bdf07f04e465ec42da8689c6769df7fdb27cc13429a5,
0x719da0d5c96c5b2a1d0a430b813800534971184e74ca3805970bece118007d4461180058546538f2,
0xbcf00004e7b2d66d5fd6cda57cc4e002d475d48b4d9d17de9645f47dc730bcd87f1904810939a07,
0x40d248edc981db2769dc1ec328694b2b4954693b001c66c5da494007b2d66d5f1751fd655fc6cdf8,
0x2a4000bcd81cdfc4eded2a5c6769b24290c2e0a9001034263b725c281d9b0e21a8a4a92a4006e525,
0x7e5b3655f87f02f2a4003c2d475d48b4d9d17de97aca97e1ff769dc719037260739ad27b4300b1fc,
0xb382f118002a44e72c043c02f7d1f8645ff771f934c4e001fcb3995b51f93c0002a5cb7c404b51d8,
0x64a1a2ec4e00004139d87e5b37cdf86402f7f1f1654040019775c4e0004e119cb7d4a374d97645f4,
0x468f066e2a6fd058edc21ee7c52cbf3f40041d166fcfd895641ecf00010a430b82a4002decf45920,
0x591bf6c5da772251d45f1cca91ecfd001ff770300b1fc4ec000bc437f04e17c732a5b2769dc36476,
0x689a588120b61510005f1cd3a1da2d689a5b71352053d001c479deb4edf80bc433f5fc741b56e5e0,
0x64a1a482442b83679e2511154000134f5518dc127a443896d82b21a475200b5c22ce989d88b54c00,
0xfd465ec42db56e5bf6c5dcb55f37e1640bdf07f1537915417d3d261e703c449122a66c9800195,
0xb2044152251ec540013b6cded4f400360738ecfd6e4fc7b54b2a5b21edda3f400591246c87b768fd,
0x9104404c12896281eda25a62d4f4004f5f37e0d8248fd7adbf8a59b741e46e5a56c5da77013592c6,
0x675e97ac872150c6c9da7707b112254f40052d643f153001b56e5b1769dc59135b55f8204927a5eb,
0x6d5ed150000bc397e1df6d13b42a391ed54001bf4f42f7e1ff4eddc7b6d56d53d001f01513d745ed,
0x7e09211800151fc0bdf87fdb44edda7710a7b47b6d639b54540013d7759d7a5547c0543f5f84253b,
0xcc63e8f26000674927e1d06d5b3426d56c5dc150006d8465354a01098b505f54c54711e77ad3b,
0xb5dee2150c46a411edc736d77881a3b2098459907bcfd484dd5fa0fa2ccd4f400659ad84a965f8fd,
0x771b1b5dee2141277d0c46a411edc736d773f620485a33757e83ec833498a2d3d000300e9dc77db1,
0x56c00af2b7af57fae13e4f80018941b2ac8261543349ba81540011da2ca409297550004f5f07f02c,
0x8687b71cdb0de078802268e953311666d548a896550007c1a9049dfb207b71cdb262208951625954,
0x8aa256a59b1edda77ec845813048988e177550007d1f8550300b1fc55000772415f97756c3a2c9df,
0x55075b3c4e771fc1a42f7e22423d1648192868bb138005045f21487b2d0c46aca6ae535502f10df0,
0x459205f97b2045744104421773b4857a5e46667b05c18a5c570004410deb550007b2d77b9c479deb,
0x5ed194c4ac2ce7a594001ed044317b661de5840045920b615b0014117daa7347b94ec8689a58c2dc,
0x8945756d95695e4b20133b6c96e1aa94d6159475466d82b21a4742d708b3a627622c4e001e78b894,
0x12048002c35294117c570013eb0c6252946539bf6c210139b56c5da772d57cdf80bdf07f1a95522a,
0x29c006d5b1689dc8f5f88882f7c012645e45940023d9b7cdd069561002c6b213e002bcadebd5feb8,
0x645f421e220bcd87c1fc4311a480366acd483e4429c138e17e5de97a41ad0398f486826c00501e4d,
0x21d0c468f07d1f84f4f00002f10df03c1da77c9804c125de383c000151e97ae29215c458565b5ded,
0x6cdec711e721d3d29c00458f06d5b16e1a277135b55f80bdf07f2dc204f0001ecb5dee711e77ac85,
0x4311a89dab71c43259f64157770a7c0f6950721094c2481c223c0006fca7138f0586298a8437d1f8,
0x775917d1f736190424540010b41dc479deb584873c1b3695f33c000b5dee641ef7ddfb2141277c36,
0xb4ed672d917d1f7675e93619048109350e681dc66fdda726224449a26ccca4454000a73c0547adc4,
0x1ecb5dc479d92868bb2ec000be2510d547addc711b17b0a7001485045f11acb5194eb293eb1c54,
0x466e558b253d0014613ac96e106429aa659e65ee5294c273c0004815b458a77e0bb6c6d5770bb,
0x4f5465384eb25b83c14958519b60ac8691d4e42d83dc2162989ec8b13800710b779d61000f01ecf0,
0x581ca548b001bf2ec4e7b2d77116179d9b1d5dc89069138006cdb17cdf8769a50bca77f13e655e4,
0x440bb001ab71cbf94df65ed7e440ac0003d22e1029cc232d2c29c00491ab71e537d97b5f91e29c00,
0x3cc6e4d8b00016d5c50d46c9c5d0b053c9c002102b1221959ea5414156532edde7d9cc2b0005f97b,
0xa2e52aa80c8d89c2c0771b978609261b8004fd431b86e0010d5e13f50c773cd361dc005d13f50cb0,
0x3c4a78aa270ecac6c1246adc72fdf6aca9f1959ea56123757e3060381e0f0d4e39ba774486f19ce5,
0x4f9997fdb35194e7bac91b88521d0c46a416adc75dc77a5a925f8b264e1201000290a69487700149,
0x4122c318854b52d652acf139094150b781c27116179deb7bdfc66d909f0757702f0e9f877ec6,
0x130807bc0b000010080373dd27580411abcadc0b13ebd5feb8548a311404002c31894d5144625c46,
0x7fdf8149f00bc480000200c04af2b75fd8160046819734f0460016fb7446001df8ac39049f011400,
0x5e8e094a5389c1d1b800485172e8540017f5c84e1380086d146a1fb6944f0016c5ad2913800769df,
0x2b00072dc640ca7000ec04e218a076049e94ea3e29000a368f1aca30006e9f4350d1e989c4327000,
0x19000164647a459001c929cc20013b101e72c800708a72c000429176c9dc64cad55215895c77014b,
0x27e95ad01e03e798840d3c0004a1125d8c5239e9a5a990864f14d072a8e2a542933df09900766673,
0x33d0d8847b52e5d1911b0000c034069e65a6650d000ad1acf0a54143c0009fe58198f30005341caa,
0x3ce77190092800071dc052d1b001fe6391b920068847b2b54b974641900014d072a8f04a176a6695,
0x1982ea1a282073754b9a0c12da772c0c57a61f0417da38a0000c20d21f5f60fa38d7108a2020a0,
0x622954d0594d8003754b304bf9ecb0499147661f620377a534675290018e370e84d103399e931126,
0x35c4286a6fa38064f6212b528449765ee96948234fc00024509fd3d001174d1771acaaa553c00176,
0x7a6526757a85ca754800308357a6176754f0012981cc20d5e97659d50c005faca615ab83d3e92070,
0x89ea827c23b1a58026210340681e48308f04d80086a7a1c20f5f514481884d93433d4f81c3707c25,
0x9ed9789cb008dd99492681c2149800549932b46b4d9144597d63a0f840594d47035c421a13c9be8e,
0x4d6966bc6865e2708e525e82181e0a820e84f0004d9425245f5f9856ad77840c12fd344d6966bc68,
0x9e8702d42a822656d566001931ae15a54aa594005f48286a8e2b40d04621548005f9856ad7784134,
0x83e1081d344d55e10870868682a8bf59627aa27908c2107a5249800451205d9884d1972f1fc5961a,
0x1f2ad2ca2708c21962520245e8865a01966001f47e13b2c9e71122a46dfe499484f1425997d63952,
0x4b966000fb6318362557439875a00057d6a570fb3ec005d87c28e799c0dd01e5d59c0054a079e4c2,
0x21a580262101a489685e5b000310b59dd6b0014857997211e9304bf9ec3f598868297a92568add7f,
0x9f63e7a4e25c0005bd8355d40510f55bc0057d6a564f55bc00add7f4b92e00197211e93216b82866,
0x5c2218a02c28408ab57282d7a389e99243f0ae6e598008f9999cd72001a301a9b9224e2845e0ae5a,
0x9dc2b5c800522cb4a607b28c24f89d286ad8a13b4f570002a85996c4a6073096fadd2e825710244e,
0x6ad77920a3a58065c1972113c7a4b210572578bf9ec3f05e4f4f0005aca782aad19967948be05e64,
0x5c000b2accb354b578f2598005f60f840d71c21aa38a264cad1ae2546dfe639344d4d82a9af1a166,
0x6be108557e5c0005995e2b0bf1a1675cc0083e1729cc281d7a07c2594972001016221a7f8af46e25,
0x46dfe4a54380e074ba7d9b8e2311e94a4005c13436197211e95c8701061a64cad8951b7f9735ae08,
0x4a5887f91b894af2b61a4a4004d0d85beb74a61a0b5728f9997a66d0de03139714a4002b4ac895af,
0x5d0005c1f84ecb279e2a111730002f552255c0003c4f252d430013c451205d8a3276c64f970521cd,
0x5e0000bc73551f07f1291586189c5209e525e97b4c978000702be0f5f97346dfe755b47e1967f02f,
0x5d21a64cad1ad7346dd55dd7e83e1028e96a38d76b5787e2954ede7164429bc0688409141199b18f,
0x1ad77a5178001b26addc92178479216d1f80bdfc658b4849c746d4b5c1c32b61a9d82d232985e000,
0x87eab6bd82001b13361f60400731c552d80002ca4f9435e106429b46b5f80bc737f0a9658b49e9e1,
0x6dc00492196059b5beb7ab5716644e9c1bd0022a8a4436f000175af8aa1c9f5765ea94948196dc00,
0x388c47a5be001bc31d4b3a47d80e07309bd6bdb73616f4ba6e9f4c47a4e26dc004885e605b75bd2e,
0x21bd9e67566412ab49c1b9ac446943901689c9c001af6f922870da2f8dc9e5c5000d85bd2e80a7d,
0x6398b43c9c001b70f26f9dcb06097da39c54921917981372079556fadc064ba095c40913a218a031,
0x63aab2c0c281cdd52cbf3067b6dc004190a2a50c79db4658b49e9e11ae980b58084a1535ddc27188,
0x60d7c57d2a4dcce7440055d40510f555c0064c6b7558886eaf6e5d00001f09652714008699375612,
0x6221d6e6af4aab74b9719244e0ae7157c0055d835f15f4a9373392a001d56218b876576e52eabd57,
0x21a0b60f5c9c581d9b308e089e1d1a1ac6eea96dc006dc2d83d7d4757a7160381cc2741d1659fe,
0x48612659b7000d83651974000755fe659bb0011443d7a6dd93756128558b6bc6886cc281e68375b7,
0x5c6491382b9c5d1001bc894b22b47b8694b0b4afa611e4848c2d0c39d88c0011b57dbb621d06dd8e,
0x5e8e27a6491043f0ae777500043d7a74593855af86cc28092e5b96da104974c008682d83dc580d2e,
0x926570ae6e6f88e0feb552c082067389cbe159077540074d7d83e100b5af2892e5c602138c2a0e1c,
0x4e9d8002b74ba025c44e75e497542b4a67d3805689dd50017a0867d82e270d5e9664171067b75c00,
0x718a72c0c281d0b2d677399e9105db001482705d6c8ad77173288d77616f4b9d5808c275400350d9,
0x89c19001b22b5dc35d6c4e866219e794a581085e0250d8850d000dc3a10b40ce67a4415addd001cb,
0x989b2770d7434005e9e0789b2435dc760d7434002a52279c5e0665278800211e91056b7800008c19,
0x5e82181e0a3a1e4001b259ddc2fd54231670005d776034360b8292e1995760d6a635874397962906,
0x6490d578919bd674190a2a50c79cb435cc79dc8e79043075e9940845ea8129c08ad50d0001989e50,
0x64a12854916bc689bdd959dc630a024892e361573ed83754005f60f842960b61a6bc68a3993849d5,
0x212854c11a25d20cdb9e5e80019384a153046859de600106428a92d1b49ea981ade40002d86993,
0x855926bdd9821c67812279000579d5791b277154230bf79a1a9b4077a19648529655721c8d9b6dd5,
0x33dec0017a1fa07715ea000762193a7a00064d9279a128554b6bcdd81dd9309e60010a791960b61a,
0x231e68682d83ded7b1af6d6155c996655214a5d5000d865d727b4007a27a7a8a7821954d1b4a62b3,
0x1acad84a15a60684edb42c92989c61392a8a685903d0b8845e368be92270015e4001d5791b277154,
0x42dee00212855af1a1ec5c9d9365c642dec001999b407974dd81cc2b66272c99ba62b333dec00193,
0x6d4a40019966e6d290ec39227290004e90b1d9e7178959214b014dd81ca4b6627290005c9d9365c6,
0x8093a4b8d85bca4001e4868a4361725beb76663e7a66d0de0313971290007b196485292bca45c9ee,
0x201e879c6831a272bc0028d88276c6435d55209c6c9dc5508c2902d8699384a1535daf60a7e72cc2,
0x485968491b71dbc8948c52c9979d1a31caf000d7468a32309d46ec64f9bb291883f5cd5fa104e929,
0x1cb7190b608005f9ab842966bc68066089497a4d80045d366213a3b0e489d0d0002f1cd547c0af,
0x2c9e78a84246dbb43598791af1a1d589d7da586141cda2f8dc9e4af002108557e790007661f649d5,
0xa58687b1f81cd1a64d015789159d010013b2c9e789c1920107178dc81e52085ec000af7d1f84edb4,
0x1c0d72bd482c5f0405d56bda84f96659df82ca2a46e156619346901000734688c7991b59c005f610,
0x755af7b80045ca364cad49a156bc687ba276498f184e4522c6a690b2f80f178da9c2219200579800,
0x469b4658b879e988549533c6852d72acce564a275219b7c4007e13b6d0b28a91b6ed7e799982ea15,
0x4351735d78799e60010183d7d7b82f1cdf07c51b71dbc8948c52c9979d17468c7404006ed7e29117,
0x79d48b2db42ca2a46dfe7997d83e10a58421a22718507368be3727940400799982e9e4755af79800,
0x79d3b79800405216d1f80bc737f1968491b71dbc8948c52c9979d1a31c99001017f02f0c0b17d1f8,
0x314a0000b0ad00f28192211e93120a3a207190216ae5228000b2ca04fca0001824050100154111f8,
0x63a0f842961c0d7109af1a0aa064a2a3a27a540827c610a46b7f2c645d12660b69dca05215e211e9,
0x64c6b792952a8a0001982e9e46bc68754a730a075e8dd7160f52e68a38422d8107a6773153f0017d,
0x3a9e97b9482213f7f0ea00059676955c8cf7b8006546d5c93f000682aa27a5c6140400404a04fd17,
0x7f292186273b0de220397a53a42d48254be52e70376039e41aa54cf5beb71397140400406a918627,
0x499885f4ea4053f5210d2554b374db80e070d0357a6273b10b2fa709e41aa54cf5beb71397128000,
0x9e87083dea71607520c253e1b6d50100182871166bdac842a95f8ea001762821a9e8ba150705d20f,
0x81e77374b69a14f0011764c6b792951a17789ea81853f0020f71607308e27a61b675b55c90d0021a,
0x2c9e74050a8a91b7f94f520bc7f08089c687919864d17404001650d1c0424fd98791af1a21b308b0,
0x1c0d71050c46a6f9ddb264c3f7924993daf1a12e6ae1b55cc281d833754b9a0fb62d4f001f84edb4,
0x79dee0010c4691b231ee001bb53d0d1c0d77810c46acb231786dd6fadd7f7514f001487b4842d5e9,
0x52c70328c79dcb023948940800762740400799010bc73361fc7b94f86870435ed52101001ee60076,
0x55d0d0011443d7a405dc7fdb27e1064282f1cdfc2d1962a50c79de1601e46bc6886cc281ce97160f,
0x65cca31ecc9be7789c8e2000f436ad0a22101a6b1784a9553eb290d000a730a025e92e940fb17183,
0xa880c7c40065c84781db775e980e0aab441198289de4a0fc09942215ec069566b1794f0014857acd,
0x80d3d8a00612a6b4f400308b081e77399e9320b00006b0a2250f03b9be776faca4f93d134a188679,
0x53c8082a27318b0002cb7c6ad4f53e7356f6f93d002039bce67a4c87d4006f92e9b9be0004d28590,
0x1994f001dc7fdb27cd06428a9431e72d1967850d6390d0005d10de9520844f400434b07d53d65de0,
0x93d2e6ad680300054a079e4c2031ab5de4fa5c17086270300053c09885a30329ba78a1030009620d,
0x4a627318c60014865c847a4419bd0d7b8d76ed0c4698e6c8ad231931ad5e2fe7b0fc0c219115ea49,
0x771ee35dbb4698e2b59331acb5e16fadd7f750c600197781dd5b207829ab5dc66219e7a5cfd94821,
0x4fd262c0000bc73361f07f13d031f531906428a9431e76d0b4659f335ddc601e16998e2c00c001b2,
0x1916f365114b4ad8840603607920c2380f019000add2e809713084ea0d7a38257190b69b86400117,
0x2b5522fd65886790181e9200c0006465cbc211fc7a4805ad28828ad1acd9a556c5dc64001cd3cc09,
0x4edff6d1e7772c64f90a798d7288422c8088aa2746dfe638b0660645215e599972f1fc53c8002528,
0x7c98e192975d9774a0b0000199497a08607828e8190004057d83e101c21a6bc682aa8e031f47e09f,
0x9dc3f3c0000646494a275e8179de7b0acbf992251e8c6001f47e09f4edb42c9e7b19218aa2746c80,
0x828b0001b26addc798b024cd8104f0828863a1e72551a31a975dc558027946c31894550017a2d64f,
0x4f441430b0802ac5ecd73cde7172502382b9dc550003621a27828c32d6773cc00601c379e77218b5,
0xfcb06c9ab3c0b0001064290c3cde72545c940b00017d2e60f8421aa39af1a0aa15506429b47e093,
0x30a075e8b57160f840682a8b07e1ff6d1dc429e62c9ab89e5220023452975d8b0000934f4410b677,
0x435f81042d4991b8947a9902b0fe7743400802ac5f9260013b6d0b279d218a93646e004340076608,
0x5c90d4190a6d1f824c410b50c4998079dc321a772d5031787a94ede2f0006c9ab772537997a43d76,
0x5f91b8013d0021a4999246d728950d7a47a41daca5c2408a074f40065cbc211fc7a4552c1af6d610,
0x4fc006bdb5842535f57a43d764f5f86d0b24862a5f91b7f93d0002f7f13d0b572656b36d0b24862a,
0x7e02f0b5fca619533eb353c004edb42c9e74857e842961a01989e521857b086074d0dd0dde99a19e,
0x79c866f8002082d0ba077e1e72c81989e520842e001d964a1aa358fb194f2ca2a46df26153f4fc00,
0x4fd7d83e10a58686b52135c910ba1a2c5927f1ec7e0d5469be615023ca45319e70d82e001d84e8c6,
0x716079dd9c728919a9d800192655146f800871d54fc00842966bd76870c6001b26addc7993d87176,
0x48907348937ae64108b39ddd80005e1ea53b79ec000288943c0ee7b774004510f464805e8b33b227,
0x43e975d82e002987c5b533e1c7d4005cab3655f10021a499c34fdaf6d5b86f97276176a51dd771ec,
0x2f1820b906429b46b5f80bdfc3197d7d42d869267613f550437adaf6e1807b10c48cd219a505e8a5,
0x81dc50e17b9ea3a2d8bc00106429b45194eb26de6b53eb1ea6275c581e8d72ad02f0005205f17c00,
0xa36d07e4006d9a95194eb25c74f89da36d0760002f1b66a54653ac96c2104f89da36d07310c411ca,
0x7e2112c8d371a2797a5f09dfd0006d655f884472609fa00146509583d9580014653ac971d3eb1c9d,
0x7a6130017b23a4f84c008046d7ce06001207f6017bdf31b5fd00190696058040002dfa7bdfc6402f,
0x86a8d85d748492165a22001f2a717785c00815ba4d6196b596a9d497ca134c91e234dd81e4f06022,
0x7bdfc8042f7e1096d1214d4fe84c0081909b61736fcbe3027b88a0584dba1c9f84d5b484c006498f,
0x7e1e76d0b24862a46dfe6397e83d351086f359906966fa3a0d0180927e2142c7a898005295371e13,
0x5ed9c94a2709e310017e63a0f35cd63553a8bc003d87386596485175d21a64e2d001ef7f02f0c1f4
]

private def ch_0_1 : List Nat := [
0x6d22d0006d02d957e02f1c9828523146e251e90b414d61d4b3a627a1aa330022d525f28bd1e84921,
0x89a33426d87184a5cd1b88a148c5b47e0728b613001217f93563a310022d8c5f20da2f8852103df3,
0x44c51002b774634001566117c5a92b61a3300140511563d156001f26ee2d001ab6c9dc921e67f613,
0x62d38001e68be1265949ab19c1be0fa61c581c6ab66278d2be55abf6117c5693869c518114c650ce,
0x8063600107415243fe35000cd6c6983321c4591972e01810008b57b145dc4e0cc3369869c0041524,
0x80e07729634b8f762e0a2dc9e8849e002569b87e58c00559845696a58cf73dc001cdee8dc001e95b,
0x4ac00620fc6e58b82a806498f8692ea346f83d565d57c6112b4ac001d4508847500201655a53704a,
0x811dc79a36b79738dd498f1c38bc9e4592b528be3027b278003704a80e07728754acf74ba3458d92,
0x7d236002c94fac7279b284d1b771e68a8b27cdf81c916805a560a1c278004190a6d1f37e02f1ca35,
0x424fe278008e5dc3591942ed85d973a591b6b50a8ec006c8cd4190a8d639001b41b5358dc001c89f,
0x7cdf852a01815534f9b971dccb25244190c5e9aa6c4d293c9e0009e5f60f8ec727e1b41b6374850a,
0x1207e86d655f37e14a8060584472b193e6e5618b6c94e5195f9ac5da963f80027920475fa1b595,
0x56e0477213146de8f8005f60f8ee3b001b41b6318f4008e5dc359195da966b5217fa318bdf81b63b,
0x226804fe0009e3fa3d7cdf80bc727c23bb253eb1e2d8fa0169582872134190a69c9e001098c516,
0xb25fd4f89e002311bcd6869b3a3a6f018fe4fac969d978297a3424f3f8004650b64ad883621025a7,
0x285f43f800279ef7f02f7e13b7fdb479ddc4850a798b26ae2a9211b7f97e83c423f920474d093d7a,
0x84d9286a267fdb47710a798b288a2a46e3b001f8a602d89800815d960a1300195819d9609fd00072,
0x6d1e77718f9e921429e6364b2b182a6ad748aa4f5251b5e8958b5855ed318f8004fac73f9fd450cf,
0x6f93e814489040046516870ec5854a9000033d76a523f002138ed956fa1ab251433d7689a8f4edff,
0x6c9f89010a1cccf6590c2a5e789a1a601be856051a2430023e769df7fdb2429ad900cf8fe2686ac9,
0x7160719cab4e85a38de938c006da41509583da4384d956fa1a450cf899b4485342ea41001da77dff,
0x90d4a25a2a89c5394a5309e43001ec1786894a270741c7ae43001ab71e2d6157e3f51e5257b94a53,
0x2ea95524657a45a38c006b696a5ce341a43731ca81d0c714a538c008b57e3f57b8494971607670e1,
0x7e53eb1d062768fb41ca81c322f182528966fe252f0005da8f63ec638d21429c78b5855fa0f4d02d,
0x731ca81d0c091e916a2b554814d0001494a8189641c6922a2538c0084d956fa1a4510733e2638ec9,
0x1a25390df40b5bcac01566a799ec247a4c58ad0c3964300045049e93945a432430009622a257e400,
0x7d9cc4e9312963f0017e5ed1e910004190a6b63fa5a971b5071a6de4d22d5f8fd84949ab19c7e54a,
0x655071a5f9918001a0f23b21094c6381d7a729314c4008fe96a5c6d41c697e54a1a0f23b2535ea44,
0x4cdad4c4002f1da77e4033ce3b193eb2576a3c0e90dab8fdad486461a2105f9f6731312f00052a05,
0xa5c636b5337e400769df38e4604e403b53e3c8ec5d93a42ceb7a4698adf90d8805995e8b85a5fa97,
0x5e8054c1f68c1c7014005f9855ed304c0003c85e94d7a7e5f65f97b4c1f9001cc71d04430a518207,
0xe17b9ea3a2d8320013184d956fa1a4510733d7689a8f7e54a919dc259990b1e79b4408a85394e48,
0x5194e2f1a96c210016c94f832769df38c05002137f5be8691433dd82768fb41cc4110c72a070c9c5,
0x69252839ab6510642947878ff705399dc631614b160006d94eb41ce3aced4e832001b51e5f07f241,
0x7393a4e4e70c8004190a3fd3939ce9430e30014e6c90642a5c3fd968f0f72f0000957c4391362579,
0x6942f7c1c980a074650b1162b83013330690dd2e8a2be5589aafe8f5d4321628e018bc38db2b41cc,
0x428ff2f00071cdd7d9394798b16000769df0c9ef7f2010e40b8ac320006d654b3819f37e21172c0b,
0x624f44710e6b986a161c2e4e7001058287a1285021a2138c004811db4a01641d9309c681c5849106,
0x2e61aa38295fa12a7593662b23dc004190a3fd24718dc80e07851ca1807e7da494b9566116a5818c,
0x3d1470024994a4f09d3083c6f3369342c8679c1907531001c580d2e559845f16a625864393000236,
0xa38291f0081f81751d9864eb205c00add2e5c66e138179d6700e42289e9505817001566116a5815a,
0x805a56400b38cd039dab71df63dd828721405d8b6391e05c00865315ee4483d1e1be1a3760381e93,
0x1009489e635d400128f95259c4c4e36c5dc0c07579e6311227568006498fa71310020fa4c6f39c00,
0x6895a0018e4792162d7b6b4e771607728e13de124595b6215a5297567d3156800815b17703079c44,
0x772a78c27725197688b58298c0015a7d9cc71d0c4190a7799872a07524dc6719e52a296848a81630,
0xa4ad085ccc7707f0c27a68400731c74310672a077157b295de66149671c3679e97ae290ddbf228c0,
0x1100989ea304da90014a631f63dd7e91116479c581ce1686055d5514c0c02fa499ec8d544006498f,
0x51e330c07f64e7a1fc004c209925630f88d579a9770cd6c4cca82b00219aa0679069300003079e21,
0x6b4e75447a7184a3720381c7f71dca41817001f63dd7e91116a9d1e848da385a14c25638d2e6c5dc,
0x4b47f8ba3264c4078624229c05787f002445de52a55ab0690c5ac5a5787f0009e538bc05d0956935,
0xbc72a073a0821fe1a829116487f001064797e8c8408908a7015e2f000094e820a1a0a69126916,
0x65c9b458cc26a9113000131096c4693360f8849b1fcf98b97e9111e7298b81ce820a1a98d116484c,
0x3d4e1fd20424693360f8849b131f6a817e05c007304c130008040b1fc0013201425b11a4cd81621,
0x449771fc008da016407f114e35e8773410b93ccd1300051541b253eb1c17769df115ff0e83979de9,
0x1067738c005d9774452d5e867948bc0002f1e4307e1e7ada211004404e2703def1b6316b4e538696,
0x89c7f00154741928297a1fa5293c197ac3f106774c0006b06d655f8829545e87e94a4f09c197ac3f,
0x54400335da770dc1787a71a0381cd6920061fdfc2f2966b4e38c6b46d4684c1f80b1e7884441000f,
0x5d9774a12d3955a000d642d971c9f80b1e71104089c646ad0a48ce5190002f064a586400106428e1,
0x4a00020128a59ad08d214282181cdd08c005d977569283a207394e144928001ad08d0a949ab08c00,
0x6a400659493299c9e6270596b00212ab19658c003a1286b6965d9774b4e984aac6595a00121428dd,
0x596b0017a5ed2749c0094a506ac1e0a9065ae6b01a210a2b26a55e2589089e770f96b000ca31677,
0x92a52940096ac1e4196b79c862e1496a6273cc3e325ddac8f30001625a886a4005acb8524ca9e4f3,
0x319765dd971c8847e1e958d273cd2d4686694a500782a322779e43e05a270f800320c9578c800067,
0x7a69533c28064c42583da20c4001dd894c40ee883100007419064005d9772f12719a52320006b696,
0x41cf30021c49d971c9f882d2e32540510f41b16a6358744c6c0018460d6a324001990b40c72210aa,
0x5e86c6486a82d2eaf8c9b0940512c13d16a634f31c9071b5f3ab98744da46520e08c007e2951b4aa,
0xb04783d16a5718d6811f839a408c006d4791a1fc77c647702356a0381cc20f921429ab3229631252,
0x3206609ddfa590b6b5ac65c727e1214a20381c6d341ef7f0c2924298652ea56be32459b09405115e,
0x4586c001fc39c2f1e5f86b50a8c5ab6b20565d92464d31dddc414cd0f8001fc23415094917a6ae52,
0xa59765dd1949cd62dddc79ccd16d24949ab08c001b2056d5098c4cd6a9dc6b4d6a58bc1fc0065d92,
0x4d4c400119458d62dddc79ccd16d054917a6ae521fc00539f6614235283e1fc6d655f8814726d5ac,
0x39ca80007f4811d4e5955ea115850b465aa5da52a5a9719ca84e87f0017d83e961fd761fc006b5ac,
0xb4a374257d2e60f8421a6c5aa769dca5a8e2424835a369bcbcb1823019c78c07f001fc0bdf8b497d,
0x120014a8001b51fdb08417d4811db49f85e82f1c9fc94d956aa1142d611fc00310a81fc727e1b3,
0x524672985b7ad04168cb316978aa7c050a6000538922a1a5dc111e70c11f0006c868a85f46f83cf3,
0x6acd377253949ff09ddf161c780df64b8c9501441e0f45a93763458001b094dab47d0b488d32f650,
0x1be1a6c1ad6483e42919871c777dc479c3a0f8004757a34249299391611f93c6922a24160004910b,
0x1850a115ab2784c53ac671c2313000529641fe0565cf36559b7bdfc6402f1e5f8b18585f60f840e7,
0x7687800058335da770dc81cd6464e35da961e0004150b5e86694858001ef7f0e70bc797d1f86b5ac,
0x871ad5d86a42a8f6ac9db187f42cd6771b25382371c78000cd371dc81ce33647f000786ad243345e,
0x5d85e3720381cd6a5a486b4064d5b51e4687f1a74c1f80b0780004c1b5f80bdf01e1b51a1df608c6,
0x869761aa946b47f6ad0a421b63ad4e2980094e5209c7f0017d83e101be1a6c28e1e107458cd769dc,
0x21a7a32c0077c450e4893b5e9184e45253a4645a5da9732c00655fa1b48077e118adc972e0746437,
0x1ab32d39429246b5b41794e114e039207464635da9632c006d9b08414e32d82179ea84e1b42d92,
0x6ccd032e53162521fe4f77db0199ff84d394654e649908697633067b1a92a553a065eb168ba55478,
0xa4d7620d2d8b97732c0094c7f93ddf6c1ff7193953924374a600078014a84757a299ef7f02f7d1f8,
0x5250c41123100619e85a3146989033a5e78050a600139429246b5a66d1c677d4e1143a18ce954296,
0x8421aa39b01304c0011d8457a2d4d0725cb81ca66accb6d9b08414e095c5769df224ed940450e9e7,
0x83621024cb001094d4cd769ad6d05e37203a594e08cc8921c78c006298001b5ef7f0792997d2e60f,
0x52dff4eddc79c5593c425988d9dc550006748dc78b423191dc6c864000cd1e8dc77203920d60b006,
0x6d14e08dcc72a0748ce808c0032c55198e836607772527fd4e08c6071d06154008297a2d6521914e,
0x769ab168457fd0c4214e394230017d2e60f8421aa39b08dac64f8a66d4791a1fc77c556ac5e42906,
0x1c9f87fc4c0003e1e1971c8847d1f87a44c08ed248114821d95d8cf5e9c981e952a85984253579c5,
0x8adc972e07211195da96a5c241540008cf25394b6d8f6131202791d769b2429063fc4c000050b9da,
0x5d92d180000bdfc656115c9827182d211e9490416adb23c060001da7fdb27e10a0bdfc6b59520211,
0x7fa2a46c6400139181f87fdb44eddc79d0a2c9e66ae2a94e521fc6e81d1b198250660f7fa9635d77,
0x4757a15460614f252c786adb27707f799e5191f80bdfc202279159c15400429063fc78001b42c90a,
0xbc737c1fc450525d89d794a365917180007fddc79864190007cdf86402f7f2132c1e92106000120,
0x4f4e300197211ed7a42d104f0821af84253436441cdee6eca6001856e1433c94b0b9664f8647e060,
0xa5ce565c84165e95782e2c1666a13e2c000609077c5ec0b61a6bd3f394006aca6609f10b61a4fc99,
0x5242e0b8006adb2771e62998284daf4f61094c737ba446eca6001145d8b06c9dc798e32c000429ad,
0x6f8804d9145d8b0001f80bc737c1fc2c1955c8a60b50a2a50c79d96601e158cfd5dd764052c29800,
0x829d9724a6000600b8a67fdb44ec64771e742921798b25d21a5fa101a2272c1fca4cb11851418000,
0x10c362c1aa1fe44294ef908b00020a7657a72607096500ac3f9ea780a03b894b00002481c2294daa,
0x348e30022d7853452dc3671bc0543b9ecb1002442962d43134601e79083881c2229400299e98ac47,
0x543b9e4f4001c338ce5664e3000250e2509e82b3bc009ee789d81a7a43539400a2a896001b43250,
0x30ce59b9994b8fb32586501441c47446024000ef81dc93d1bc3fd3438d4b38c00848fd671493fc00,
0x170c7499bc2943b9427b0fc24001072c1be8694f296536a8b15f8e311c2480e073d0356f27a5a549,
0x1145d8dea5e940918550cb15987f8f0a5868280900009084165e98ac4757966068930d9e743180,
0x130976d855181da77c487fdb23b9f8220683b1fc8413e429066b424654808ac844650b5d8a6a5c24,
0x130000914d5283e615b83c6055254b65cf33d99f015957bd1d8057ab19f6731de6adc777c7f09000,
0x474d05ea4993d2e14d5742d83675e958959214f845d6a36d88a2c550007965cf34750b3417a47e4f,
0x5d99933dbf14e9587c541c20f36e7906c1a7a652088710019d7a4850d5179e8db5968b5d86000120,
0x2cad234c4c8144c0006d655f8844726fd6142ca5001b50160565c8800141560740004c154604650b,
0xa6c2600215aa596294007f02f0c1f879cb2b49b4190d3815214a20381c711c40022120295fc0bdf8,
0x8042f1cdf0376c69a47f294267a49242dc479e7c21c1446a941ae3455d83589595a8f82940004826,
0x139298dd80d2e2c4009242b0fe6e2c00055d83589595a8f829800816116e6d26b1f37e1bf70939,
0xa2cde0010b465bf2f853aae5293c2d83c1b2367b06c0079deb21d1a36cb02c5b962d8847a8b37487,
0x154550002f1cdf021c9406cd1249e9924b16e58b478dd379176d196205f3856276982621c0036d88,
0x80e071810b465bf2fa1f150db6227029ab713971180004811d5e8716eca566c877e2d26d0d34a203,
0x814600bc73740d87f19933d0b6edbf87e266d12845e0336d889c0a6adc4e5c44c001f86d13b19128,
0x5beb75fdd35d8a418000740d85d8cf291822661a45e266d0550014d5295371c7b5cc74130556d4d9,
0x79e128549535c6852d723748181e273099bacc600008c6dd6fadd7f74d7629071000b26d22a45db7,
0x92471000607d1f82c9b44ec6479e2a4851b281013a8600002f1cdf07f1ee6ec551807145d1a65876,
0x3760f52c4235c709beab309c280a7b4b8bf5bd1262c710020381cc2aac701520fabc6b4aa7a4b82a,
0x1c20f0a92a9252e0a800714dd83d4b108d71c21aa38100440d7a6212b517448c52da7721c001c5c5,
0xa8005d9991c454a921f6b0540018828d6fadd8f5c6c6ad84e03a701c4001c4397a59dac42986a7a,
0x3821189c7f1782a34d0b3899d7a42a0005486c2a7f1ac0e5e9aa59dac42986a921c20f0801405679,
0x79c1b249e938a07714dd0de0f52eab108bf70a7b06c007d1f82c9b44ec6479e2a4851b21e0381cc2,
0x55d835f1595a8f561d4c43913721948581b000c2609c281c927adc53760f52c422fe7b1c4004ecd3,
0x2c10b4b89479d571d9835f2624698b5a9876290e1c400485172315f06c71aae261c20f1adc581e34,
0x855a61c4c260a07164927a5c5a6c370428e06c00846ab66c7083dc580e07382271fc2609de917892,
0x1cdfc7185e2a5e7846ab1fd9b1c20f1ba0771437001b2771e60a82f1cdf07f1ee6ec1b6d1967ce12,
0xadc6b74454001b4659f389a15698267a4b04b96f4a95f5d999a6679038710010a1e1b47e1394902f,
0x9be7b4b96f62d1e374d752d122fc8c03400846ab66c2d83e2a7160381ce089c7f0547145c54abd2a,
0x8ad4b20410000376c81b771e60a82f1cdf07f1ee6ec54309c280a077160f0b68e0440d8a0107a441,
0x4ba499b88d06c00769df7fdb23b9f81fd0a1e02f1cdf07f1964e524430a979de114d80791bc098c7,
0x7ac3f040004811d5e8100354d54c1b6c9dc7984c03400429061e1b47e1392982f1cdfc430b43a603,
0xdc000bc730b4d47f21a42d196ecbe06d8864cdb4ea129e4e90a80045d1a58cd706c001fe5293c19,
0x84854001b271c7b771733582a7e1b44ed214a23180d021c1b329a8e9fd2e0262101a489385334103,
0x370da06e79230be1c40053553240546c837768370010a6d1f80bc73351fc43239770a9659e7600d7,
0x42d9d389e91c40021cdc5e903248006619345c7800105444be36a791d8000bc730b4d47f10b465ee,
0x9d439049f026400240d61c5f47e0b26d13b79e2a4851b4087086a311e09281c763097a3421993c5e,
0x17a382271fca57c0390ce752940004a750c41e03a2128da3a64a5001051d85e3924889c0688431,
0x1f47e0b26d13b191e78a9211091b6387086a315beb7a3a6f4ba028257102009138a54149937099,
0x926572c1e97ac2b388429dd3a2385b52e521f45e9e50966414872966b0b1000e83710b674e67a4a5,
0x244e864a52c505178c092006886284ec36020a389d9bab4da666792300004a750800e28ca30017a,
0xa0006c9da771e61c4990bc730b5f07f21aa38a27b81b230ad1ad9357e125beb735d2e80a095c4c2,
0x71a0381e558652e5c6090184e026218a0310a0089d6706f412665bcab52c0f06e16476a94e405a27,
0x639dc4e16fadc2877c13099e98ac412066f9712e5c602018b0138218a296020209d40d0009c3705e,
0x5e828001480357d83e100dc8c42906151b47cdf86982f1cc2d7c1fc8690ca38a9659e760212784d7,
0x849e18567a099e909c478ac8152cca0a14d529530a000201201b17d63a0f864540b5cb9dc3f94266,
0x73431002059a5aa1fc370017d1520f0c400769df7fdb23b9f8429060bc737c1fc430a9658b479d80,
0xa190f898cf150005e98b2992e9ba4923454000fd615765dd2c0dc004e0314811d8057a4f8376540d,
0x3a60379031504741c89e5fa0f6d646770d7150000c5af360371517d63a0f488d7770cd0c40022054,
0x27ac96d4797c1fc4fac7816063fa22458800010a419b47cdf86982f1cdfc430a9658b479d80849e1,
0x42d19485bf5d21a754990017d83c900a9f86d13b191214a203615740fa8e9fc0901a212300050474,
0x1a489385340d0b2359d7a66e0d4a3001ab9208c222cbb293e265d05d8cf63e8f264007d1f8645b4,
0x6d4d9814991317d83c900a9f86d13b191214a20381d8e1c21aa38a365d9246499000a69fd2e02621,
0x83c903582a7e08c6d1b38c42a0000d1317d83c901bcd68682a7e23d6d0e78c5ac815976491913000,
0xa892226826000546c87b71ddc79973200991309e6aecb922ca4f82a4811d805f35e8d093c2a0017d,
0x429060bc737c1fc658b42050c04ca979de11162b60228848e979203098313f541b25773d8724f92c,
0x601e19ea123f57e83d7735ddc4b2046c59290520476130c82a0014d529530a9da77dff6c8ee7cdf8,
0x83e8e32c2a001e84e9e72544c000c02fa790c400429066d1f37e02f1cc727c1fc431222a5962d1e7,
0xa9b26adda7709e799b5364797c1fc3fa3e42d193707a36a2546dbb888315784c1cd987e2125f974,
0x5dc4d81e12a3cc22761c03054001f47e0b26d13b191e78a921280ea0304c0014550474b24f64fac7,
0x3f6963093c6b195152191500046e2a2c9f80bc737b9fc1ac001302f1cc2d7c1fc8681ba39bb1ad93,
0x1ac547e04c2c9b4192316140b89c7f5e97b4c8540002f1cc2d7c1fc8681ba39bb64d771360761612,
0x7e02f1cc2d7f10c2a5962d1e7601e1849855ec3735d5e211e93285c9de500fc3f001b26adda771e6,
0x1162b8a084389cd4753e26c370000c179241d0003225252c5c15000521660913e5f60f1510a419b4,
0x1cdf07f10c2a59679d80786123f57b0dde45fa0f5d82da38541d1df1a013490536f0c752c813a607,
0xb2d7e5d20f5e01b14c005f60f0b61a06d935dd78848fdb2d3c76d95864530010a419b47cdf86982f,
0x8a9214d57e83c421511d4c9055ecdc94876198530017a1fc8781c6e150000bc737c1fc6ec5309139,
0x1b97e48612658370020f8402d8686806d935de123f6964a456186271b80014df47e0b26d13b191e7,
0x1b8000b4d7869676f80c84c5300121849960fc000fd430ddb26adda771e61ac531302f1cdf07f1bb,
0x1b97d63a0f0b4d78681b28a8e2b4745beb75fdd45d8a41b80076d6c870af5d8740006014ded7c582,
0x5c82d14e1a6bcac14c006d196791af1b94803176292a5468aa35e0f6097d7d46e0000c60a1c03000,
0x154006546c14c001302f1cdf07f1bb1543f1b9174a4535f6106bc0c5d8a41300014d481805300195,
0x1054b9bd2e55d833ed8b98a6809c550017d63a0f0b61a06ca264c53864c276ca760a02578d44b968,
0x21e07308600002f1cdfc6ec554811d7e9955ea115c8c260a0281c2d35e1a211e07a5c53761006d93,
0x448b6316771b800548bf9e46e000605f58e8c60f6547086878864c272e072486000120475955ea11,
0x83c7035c4286a8e28a931e0296b06189c390cde91b94b578dd1ee071c56c30a19ac5921b8001b917,
0x7e0b26d13b191e78a8607f06e4811d5e85421e07178c21fa119e9976482942eb134c540017d63a31,
0x92a5501809884550013871a118658e150006c9da771e61ac4c034544843f7f1b47e02f13000155f4,
0x3718180e0775d6f4b86000053151af1a00c5d8a4a94aa84d7d63a0fa59221c0d70645e1e8dc80e8e,
0x3176a94aa6086087dd90b62683ccfacd9b89ce4a1d7a382077140c0017d63a0fa59221c0d7771e2,
0x429066d1f80bc737c1fc431962d0a979d80786127927a031df1a00d0a00c000555200d2705d6bc68,
0x5e911219e78b9800a00035491430d7036505e97b4462d219e7600260002b23a77034000982a0dc4c,
0x11c84459192dde73a207108359dc28000289417b0a0003480d430417ad800a8007859c6f03c03650,
0x7c1fc6b4130a145506c91c93e1223581120474320a00017c245f60f842960b4275d82658dc30a828,
0x81d807290c9a8937a59c8a4350f2770a8003650b1ea3cb792b0a800769df7fdb23b9f37e10a4182f,
0x4f982015b514a1c33e26a602b58c2a70c2a000d54090c488d7772040ac000a9dc3350742cb779ce8,
0x999c09c5c79e270d826001c3601e79dc862d5110d4008d5191e85e19ade9482b00145506c91c89e,
0x419b46b5f37e1a60bdf07f02a17c240b97d83e10a582d8697614c2b211e910c4124d0c0d5f2ab054,
0x16105211e9104f003400802ac614d52441b5de966b631035322cd7a9dc10034005ec0d93c0d0010a,
0x83e10035f84ec6479d85254101fe5219819a59765dd2d034005e97b4c8100002f0b5fc035c05cc7a,
0x3f91942ccf2747a12a8f8951b8017703df889a2fab00d000b26d13b89ea18840f03c0017c240b97d,
0x301c39ec0c001b2769dc201c703c000a0266c9ab771e603545506c9278d94fac76d4797c1fc14a3b,
0x354d5295315cfc0fac94f80f429066d1f37e2010bc727c1fc41ca845ad8811da772de8f173144be,
0x769b122a055c192868ef03c00334907727b5c0be034000040200dcf749d601046b0c626d80c50949,
0x80a0703e0f1bccd2400d869dc9be8e70c533592e26e0555a306d584575603e96a62e6399c0d001c5,
0x86a6f58c53639474ba569248d0980033c9da3ed006c006583f6397e83c6f86853816196d40f001ca,
0x5f89ba800d001545c0be6fc8a301da9ec0f524c30982d83dc581c31546271fc0e07a8fa346a03800,
0xa0002e46f83d075fad822aa08809b038000bc727c1fc819072a116b62de035f6039dc228cd83e20,
0x980081c315443389c2b001ef7f0171e41700028815971b21a4580e0a000806067bc2a001b56c538,
0x7c0098241e1e42b4ba8d51d8f62d750780086853815b54e2d8689bf300be8840f9ec260adc50468e,
0x110408a81e464f78d8b9a39635f81e000262e46f83d075f9c580e07b62a00fc315449b89e211fc13,
0x2340f00018089e9088008d8b91ca8e3ddfc5f9260fc260010a4180d7d1f85ec28769dc05c2c79c94,
0x672271115479df80b00e0021a14e056d5b16e9a28c6206b5bf300be03ea79be7b51d2e8082293e56,
0x7907459abb600e038007f02f7d1f805c0f0000f1bc0e83dda7717e911c581d214783f8487f38549,
0x821be0783d7e911214783f84a531fe5277dad385496718289c1d7ac43071f8a9c6d05c005282a,
0x486126b4e1672a789c1c7ac1d070006397e83d47a38cd7712e8242c026210880047912304bf9e41e,
0x32db58c6196581c00149072445ee8e4784d26e030881c002531fe5277c67608dc12a0381e2007822,
0x3e57ea384d81c1d864c2725cb76905829b10780065878074001b507b601c0fcf95fa0fa38cd76982,
0xaba756b59c04a9689c1602000b620426dda771708a221609542fc080da19aba756701289c280003f,
0x7e02f7c01b0794949aac8428e6384d80d47add2e825710244e9c02842d09951cb390068662866808,
0x5527089c141fc220007906df0070006ac178685302008001164646d7cdcb6961c024001a87c071f3,
0xa5a790541e0005a195e90a0006397e83d47ade8ea58cd769dc1349b80e0715220089717e1516704e,
0x1f8220021a14c6a1f01e5242284a9d58c4d26e070bdf47e220544451b582a9c28432b219d7766a52,
0xac204769dc5506a1d6278d26351d8b020001f04b85e8d0ac0066931ac03d0ec6a772271d42c98e7a,
0x2408429066b57b07138b601e2086f05e0783d515f83f84aa05259c26e200542b9e59a089f37e131,
0x3361a09cada38539784d80e542185001a2105400429064308172a07214e88ad233700e001f60980e,
0x7008a578220006d02df81162b0bdf0214138e01e00107424727d079285f005c009117b83e104486f,
0x1c7701da880cd3309b26a91054003e40e6adc7769df1fc1507817b60cd330228809b26a9103800,
0x1800b601542906431ad729c381c282084d3721a769dfa5e8e1a87c336919e09a8b220910141fc14,
0x880e0000e5241405d951b40b7e07242ce82185080e078b9ca4191e6adc75fa0f950451be28a3806,
0x3a0dc76911115341a5000d881a5d2d8e977018006adc7769df1fc4591036541e78ca2e100443e62a,
0x6c46933436542058859726d16268cca440e00006026362e4727d1f8a386d05c0e42906431ad72a07,
0x4e320180042906035f47e1ad72a070398c83c6f335dca382c35a360449b46621b600d001da77c45,
0x1e4fe7c00d0002a2212002000021cc0194a0a817035ab71dda77c0e7d0693348a83c7f0bd707c244,
0x97805001951b5f37e1a51ca08015fd0c8050000f0180d6546d7cdf869472820057f43201800480a8,
0x4100d0001702d901161497cc281c1f020000200d02c057bdfc695900bdf476445309cb81dc60941f,
0x86a5b1b12e851477380f001c63720785197641161b18fa340d7d9775f915441ad6840e001cc71dca,
0xa800f6ac1594d162ed972e61a5de140a5cb73a9544547069c98092e9bc0800104431ca80a0767882,
0x1a4cd22a058819726d1663ccca440b00008039da77c451a4cd224ed0e8397a40b541498ba215f89b,
0x65c6c4598f6668d9ec0e7da175f977224bb4551089dc581ce102000731c74110c70cbd5240e001b1,
0x4586f63e18a36175dd964540e001ef7f02f1e5f47e0085282a05c0b769dc0c1e7110408a9bf30214,
0x714385ee7a8e8b602c007d97e0380e002056d5a2851bf8815b1c9f80b1e7110408a811001971b21a,
0x72ad977e8d448458ad770e4eb7c23804c110014a0a81702dda770111b21a2b80e731c70360743104,
0x8815000cc04e200510c77a2c6601500015089493e4140009b26a9104c0065c6c8691620a0763c0d,
0x4ba028520b7241d001845f1794bc1e00015024722e4847e21a8ac36541e78ba32100f90744477a2a,
0x5dcdf07956add7f07549062024b96e5b65b1259a9c0180003408697068189dc1800089075f096cfe,
0x6a5903c89075f05580a6117c9d5605a8076268f4391c338070014903c0f000793f9f0068005ecbb,
0x88014430eb8ac365422101c00024722e4847d21a7a62b062536ad0c411ca81c253a2614012d5dcdf,
0x335c981ea013407002146d41c06a1c024007301101cdc0360701c00769df6c469334155f80733013,
0x2a140245277c0d81c25370e807e5e0140072d827690b8100a0001701df60397e02525719cb76a0a,
0x40200dcf749d601046b0c620314653945506c94fac7019b0840050200b01d951b5f37e02f1c9f0,
0xa5807424cd6a9a2769dc71cd68c0bc02000805b37cc070002408d7d83cf26e06f8682a8146c01800,
0x465ad5da9602c000250771dda3340900191351f4028004310a215e96b59da59165d809001b56e0c4,
0x5e83679d057121c5d98f33e8f020004310442a35215ad20496a5a275d820a300e001da771c73590a
]

private def ch_0_2 : List Nat := [
0x77c450d88179d0a711ab8707f06c1002400730088140a0260166def7dc0b3350b039ab71ddf1fc45,
0x711e70d80f2ac9694a2749c1236e8c03c0041410708771fe7ba5a270580f0017606e964147702c00,
0xb1e7464445d98f8a8fda36a14a07d0c40f0010b0240f429068d40e6b4b879cc671009001ab02e1c,
0x6a9dca58d62f00800176a59ad4d5b533e05a3d8f04400804077bdf37ddfb8148f64409335da770d6,
0x8a84f6fc0f00120451b533d768168f63c0a0017d83e10241b0021f66140f0451602a056d509310cd,
0x5a7c0240003c10474d0045763f49842a4f6ac0f0021b465bf709c47adbc8aa7c0f48b044002581b,
0x485c4474c687c2181c8302c007d98503d0b024d37703c8a85d0411d490d06ae5002c7716e1ba59c2,
0x4576a5898769ad71d0a0240025a2a6fc8a768c671dad4280e0010b039ab71ddf1147f0d88179d7a,
0x9515941771f4d3a310b2600b0011d43ccf5d98fa3c0e0000d7160702c0083e106c0097300b0391d,
0x34d7642c9801c00af8c9afec2b000f001cc02dda77c450487f0d8816ad0841198728b681dde9e863,
0x200a804077bdf37ddfb8148f644090397a3424902df66140fadd7f4b96e80d6d095c57684994284,
0x6c1390fdef1a1df6421302800b49a57cc09000088200e020005ea53179da261d9831c98092e02000,
0x5b96da104902c005d80a166976b533484096c00802800029206d4cf0228f1a1df63e130280002408,
0x33d09640117cd0b3406634e5004c007660c821c98092e04800645907dc110011443c0986dc98092e,
0x664135e8989487f93c192367c02c006d4c4050005f57e02d7602813049b502509028000398f5ea8f,
0x7e0dd80cd04ba49050002586889c14000cd7684a368dd1ec318800e0000b5da966b50a6ac140480e,
0x87429a56b25dc1500176a59ad4850a6ac0e051074d459350cfa540e0006115814414101607f77cd4,
0x2800425246acc8a59ad05121050006d46877c1560a1c05400164d47d09f285f0a3aa32e88381cc2,
0x7d80fadd7f02a0f841b002c0e05410050cd769dc178d6322521fe4f44519a581979cd17e0307f02c,
0x17d83e106c00b0386877dc70360748ce802c00415245e9ab71ddf1fc0e000cd768dc0360702c00,
0x6add948dcb038006d4105d8cf04e8f7649d7c1cb0bd0ba54590500043e1b5e9cb48dab71ddf1fc10,
0x431de660080000d71a0787c83034000225303dab7790c660080001448105038095e9b0042535d813,
0x4811d0257a0221b72dc677d191fc116ac124300f661de020005d8086c139035da77c981fc126ac0f,
0x1cf2029cc02c0e021b5258095d8cfa3d8f2749a766236fc060011486dcb6fd198a8d87e08f02400,
0x8d7d83d853c9b81be1a7d94a815cc3c597649494659f359e30040017ecb01c000194817ecbb2ac7,
0x46b0c0c0140153497004000040200dcf749d601046b0c62031465380501ac64faca01c24
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1091 61 0x16ff000000000000fe0000000000016c000000000000000000000082002000001333300000202312022000202000000000000203002020202208602890400204a0000000000000000000000000000000000880088800008c0000000008800000000000000808080808801a00c8841c0427000000000000000000000000800020cc00000004400404c0c40000000000000000008000800804480cc01a00440010e058000000004100000000000000000000000000018801018000088080000000198018008000008808000000000180108000018010431002112005040800000003221210000001d9188200000004000222229b30000000000040c00000c7971e50000000001001011229040000001800181962840401120624044800001001067667622200104104106667667760000018400666676222071c71e17dfefe60000011000040041040071c71c7199bd9dfe1011010083a820820831820660960820000efececfccccc00000000000000000000000000000001000000000000000000000000000040000000000000000000000000000000000000000000001040041071c7504005599999999988998988c8811199911981899999b9888989088080818800a8808080008009998998999999998fddac1889998908899988188c9888088e0600001ffffffeffffffcfe3a7
      ((Nat.shiftLeft 1 136, 0) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x5c302001bb70135c04005162f7c63f08821b40a97be6d4b5edc000086e1f7761f0018f66d9842eff,
0xc1c0084a1fc0c87c1306001b65e97d42d0e60f0500194439836030221b040021a87a02c0c002248a,
0x8bf0a001adc1dc14e8e9860db4ad1f5b5f1c21559307b81abdc24007387c856bd81b08001359e1cd,
0x8986a2d624b46ad0af0b001b18fa3f25b0ac25bc761aa4eedaace087d22450470c24004d945739f1,
0x512c647c768856f280a1bbf0c00309c2d3770535511cd7da2ec24006f1354ed557054647cde5b4b4,
0xc31b18f896c353aa9ce980a18868db0d62d4ac7e47d44c300070600512b77db0d0013755dc16a535,
0xc354647f0e92e407d224742260b709002088162d504352e28ec38006c63e2582b892b37d30d00252,
0x20cbc939bc55ec06a443b1b0c0013e50608939f47a22293800bb6efbbc00c264ac31bc761354edc1,
0xac28fa41f6061299b5f2860131043d984180013755dae7047cb00fc20c464e2c7734229e70d0024a,
0x1c0a488ca4003097170cc35bc7624e1c0bc88e24954a4b1c18582ad2e07f8b5383f018001ae70600,
0xc34004ddbc6aa4e4d6da2e2058b6ad2130c001ae70707c1c007146d92ac7118a4939bc1eec0ac000,
0x860db4ad1f511474764e7347b902bd8151d000861c21b891dd47540474006f1d89393bacc70891f4,
0x29800948a66b9c19e1d3c0a1aaa60229800a9d3a1fa0286944c087629a2129800c1f0c25b0d4e8e9,
0x1b91d9291d0017ec159443983603066def0bbc186c23eac11d928bd2102b8b623299bc6a935b6b0e,
0x1805e903c1800b698642c86c0ada0010e4218321b02b68006dd7a5f50e4218362ef0bbf096c23e,
0x6f137298008ad88666ff29b06c25b74757d4390860d8bbc2ef061b08fab00600084a1fc0c87b6b09,
0x1c181e2d4e0fcac0004de4d6b9c181e2d3f08308a4a4e2797351d0023e1b655b1c462922d93a07,
0x82a0cac1464a20486462492442980042d8bbc2ef299b0475bc938bc956b0ab5602e07f8b5383f2ff,
0x4f9f47a222490001c0bc892557d20a4bd287ca178111d002ff61d0862ef0bbca6475bc939d32f255,
0x2f229b1e557da078b529089f285e6d07129002448a5d072a20728007d1e888a4400230786297d91d,
0x8b6b08f86d3649492a17b1e8f2bc0c30e594a4006c02255e6d6a41c85df235e29b21c7ac00074ca4,
0x8107998d24001b77157d29983439964218bbc2ef729294dd246f0a6001ae705294f92c6f24d80207,
0x36437886ca0441027a5f2780060d0e40de165a29421f662d97bc08a21eef4caee72af54bdf279a17,
0x21a0c225414c51181e2d3bc9e866d40de210409e0012844604865463fd11000353bc4692a1786464,
0x902147d911002edbbef5bdef0be0a6000a684b0382a1d83ddd86c5d2789e001865f5053bc0049105,
0x8b9cd92a5282a078b6a90d52900212c0e0a830898760f7761b21941445cd78e4a4e8348b60749000,
0x3c6190ded40013a4dcfeac0006f13a4de0a489b13fa2d949cd90a05512327d9e3001c14d5446f1f6,
0xb52adc3affc330b1dd6d6c06e8f9050018765884c2f0b0010b42187c30005f98b422ff000fe4a2af,
0x4461283e0a278004a5bc8d2528291100105299244a5e34d64e4ecb874c70891111aa268162d1dab0,
0x1d8dc88629281cd92ad8825424e4b981a2da383528000c18ef2790560d03299ca4ed477da29735e1,
0x8288a83e1d7761b17487509a96ed3e74c702f22492a29b39f609e264bc2a861f2174004ed476edf6,
0x28fa40943463e9e4223440074ca42f229b1df66c52f9551d7ca176ba078b41c08a6d3bc0084b03,
0xa38222e66d5081c3e2622bc00734af8a5f279a178625930cd124a6a0705512e3e39e791785f538af,
0x734648a6e37d9f2860e79ee797c45e90542750640024aa386d22a48509d430c002be4a1b4350d23e,
0x8b4afac1aa265f235e29b21c71740085e1830d463ad621cc9986899000fe3c52830c008187f930c3,
0x7a5f588899002f5bdc6400108c31876597e60db629af072aee281c4174ef4b13e6ed364f1ad70064,
0x88225741ea900d7001c46be3e4f1486edf73762a73a4a2f02b506e4820d1000998a9d172e202bc00,
0x7e22eb1d306b0227ce179b41c39c0035dbb4f13f750bd92a2a735f88ba14814d70013b4d60592de8,
0x52130a027c7ce17860249b67a0723e3a105001d47393f3bc006ed3c4fdd42f47192a238a9cd295f7,
0x175865f50b6d987be064bb4af344d78b4e74ed35701ac415de3be4ac3a4b901e8895ea060008a9f7,
0x4ed3568cb82d62c8c620899416942d891fb5524b681f47a282a498a131eeb2c5d002ec0609e63d9b,
0x85a666f05b8fa3f0a6240a226279876597e1fc8424136516ce6ec512b977344001a0771b94527800,
0x240d71fe276895c6963816cfe8f82bb38514ccf136e1739c00579366ecd7001a32e2278da0716212,
0x421f65dd1d490007c22e74dd6475715de096d9de90d24000cc342b74740062a7871d110018765884,
0x476165d7036f11d000fe4761e5ddbc474001fe276895c6963816cfe8fe34879bc6b9249e11174dd6,
0x5d7036f11d0005b3fa3f879f06b9114bc008b9d37591d474008d2303f92c001b66eedb50a014a400,
0x4bc5b3fa3e8786e6b8d7474b942124445844a4d100238859a581e27571a24bc0035cb9475f64be16,
0x474004f0af1add126624854718254244400928350d21a86e8e175a1a0a92131d8b1a2b3454439d2c,
0x5faf861064474af738654b62ab20b227df7966457f12900255a560789da56895c490004fd422bcfd,
0xbdd290005b490350d1295ddae6de6e5d41c6edb69893c5faf8204af1912400212c0d77001b0210bd,
0x87e0008434a2ed02d9ee59929001b64a57e4a4005d5b787c34a55a5571736f9c7001bb6d911be2f5,
0xa1c321fc31762624e527a78ed4900013db1a121287da58015ca2da289c3271c0035d2971c4f6c612,
0x87d7721c8a5087ca169e76124001464dd5f44d13001248ad994a4843f5c7a565569600571a289e83,
0xc2260c55f0007f1f1364e4fd4a4004d544685cd2ce2189a2e7a9f6629a87c23f4911316db18ad99,
0x144f14cdd3000320a61b88e24774080a2264ce890c2193c5c7002938daa20c9d8a1529664c386662,
0x865d808e85b240d08c007743c891331acf185cef36a354a9f7778000b47709e234aace03e1b36a17,
0x4cc6b3c6173bcda8d52a7ddc7001c7a2c9108daa50ccc3ee1b08c0074e21899de86cf703d3350cf1,
0x4aa58b9deb77800882260b4b374e2451e406a0df7ed8a8f5e87780071e8b0a428891c70003c33224,
0x7c1de0018461c6e256c712023778682468b08c00779c786e1c3dc0f88d331c42d884f185d7136a01,
0x89a1b246c7444f703d84122e7825e600136c29ce9c1e3000233f423001786edc04e5e10021490a40,
0x8fa3f84a66705de7ede108de3701736f9346e53c799876587f24a8308c001a0e0892831c42d0ac3c,
0xa152900283a1d297629e7980057c238ad886644da0e874a5d8a78230004d24a661340016cfe81c58,
0x8daa25183286dd8776853ce193b9284ba0a768f99565e0d61a359e60022b621997984da4ea24a5d8,
0x11d78671fb92dde7a22074178001565d1ba7c800685cd08d2979a0784a4d6f1746fdba4d02300293,
0x74e26369c786e1c49d2a03e23805f71c6585e000330fb86e14000fd49cda3c2176700070091610fd,
0x5e5556e5780006eb1c485e178000b819c292d626504277eee471c005e19c61095851434cdaa3c617,
0x8c5a508d3b551a04a57857de608c0081c5884a66705f216cfe8fa3f71e8313614659436e97878dc0,
0x504b5899fb0b4278924bb91f4490005807f61c68999adbe0642bd483bdf78a8d1000d1491a389e2c,
0x7342889a852cc30a0529001355111344c002e07e6b124685cda163a3ce812cdf68858a7a9290013b,
0x20784a4d57d74705bc4d574001bf6e93457c008c1464ddd844da38c6934a4b81fa6649029891a1,
0x84a1f8760a6e80068da25715c00236a4c5d68682a49d85e0005d2304dd134a5d868e82a4da117529,
0xa8a3a7628574e21898b551df67c1ea629e6000b30c28174c004d544734b38862e7a9f67c18a6fc00,
0x2e07e6c0de1fd245faf8b22c3685cd191f7a15d3884994a80d864ef80e45490006fcb81f924685cd,
0x86dd8775439429e80a1a1f08a4e57800236a4d780ca1b775ba79a3f6c5295193744cd162199761aa,
0x62800330f786cb8000b80a467891310a220899fa2ce6851dec7a18a19c008ad886644da0e870c87f,
0x1c6237b4a5be2f5bddf2000997bef5bdef87b0000905f865333b9e8001d13bde6002708d5ed7dd2a,
0x702f85e4646f9e74d25f6e4a54fde10028574e26799e89b58a245841f206a59f79046eb1dec4fd30,
0x7c9d8785d43bdce79a267b14274e58a760919c008edf77b1484c06e7ce18b1ce8025e117e6d629ed,
0x1ba3baa9f974c00685cd5e12981c5884a666c63e8fdbf779c17ee058e867a0c92658b8941aa57ecf,
0x2d1de2437d9f74de34a86e36a18b1ce80b8094e5ce2c18a96a6801cdf001c038179520ef6f907,
0x77a3b7edf77b1484c06e36a18b1ce874dc05e5596e4df0018a4e66d9a0b017de801d33a1659315d3,
0x5658a3bdce7b2a119c00700915e5b9556961b9f77b2c74c13f7b47188ef8294645640037e26741e6,
0x6805d000674ed35551a05e12981c5884a666c5c18fa3f71e83248b865a506a95fb3cdf762857a26d,
0x4a60716212999b18fa3f0a6240a2262799638490b38510652e36cc5862610b21a0f4230005d55286,
0xb38510652e36cc5862610b21a0f45d000238a22d6955c8c52419e4a175a1a0a92a19d81303286e2b,
0x6945d685a05505d00282a4a867604c0ca1b8ae3681c585d212999b18fa3f0a6240a2262799638490,
0x35c6819dbb5e50737ece144194ccc53c619984240f66b174003709067cdf0013ca8dec19c0089e2c,
0x57135511a58a1a10d43486a1ba0a92a39777604c6f22b8e12c39c5b3fa3e8fdc36b86eb3c2b8919e,
0x37c004ccf1864249b66b12cdf868740ba265c42a8907112c001043f986840f6240acdf0024a175a3,
0xba260fa240a83f001dd86c343ee9539c008e05b3fa3e83daab3c4b3ee1b34051a106e0ac67b3865,
0xd5ae5dd07000df76288a14e77a26d9ac3f8f85b04c1c866951883586949105da984df0003f86a1c,
0x3c6196f1ae0919a8d16299dd87ee8594c30885ea4a4000d46e5dcd76a9adb3e7119dce49000a5513,
0x5de88a141c865aa05e623ced01694941c0037d0716cfe8f924a12c70fc484a4d03ee1b37c004ce1d,
0x221899eaaac290a224490001b82b890d7381483bdf78dd130005b08a9544d2f41c350d21b7626d,
0x8fcdf44e84a56c73f848108d03ee1b10800875336f1c33c61966aea4902d0c03688e8928c425d842,
0x94143808df00042a905b3fa3e50ce73ee1b342841b82b890a37ddf5520420023ba8dce28c0041e3e,
0x428ad88664e7a12952584f8f842000350d08486a1b5dddd37daa76288a147c19ed0b3c1739c00,
0xb41a86a6786255b75a09ade417aa2175027b94a3001aa762cf28df17bd4841c00a12952584f8f8e7,
0xb11aa6f1d85d6886ed3c7bed0b3c17108006c63e8fc2b25a8841cdf774518ad2c28cfe851f1521ef,
0x44c0009c658993c1aca3001a357135511a58a1a1109876597e39c350d08486a1b5dcd76b4a38e2a4,
0x8aa064bc008d858999e3381483bdf78ed2900285a1c57b3913999e3380914f1841f1240001f05a1b,
0xac6e890a34bd248ad995e293a887f76136a147c490004a458a8924761240026678ce0520ef7de15,
0x509ce1f22a7ce180b82a89959002124a60782a36a4e1d0ca1b775290022b5e21fa4c324a4008fa3f,
0xb45f51f13f490005d236a4ea2518d10ca1b760bd776853ce193b9284b94d3e5da9784035a24868c0,
0x1fdd86aac3a147c4d8bd6c13fb3def56400491b15662b621995e293a89463447f760de1b8bdb0e85,
0x825760016281c4da0e870ca1b761dd9417500293a887f761aab0e85b3c7c7bd3f588008ad78a4ea2,
0xbd6c23e0ae245d6361604d99a830a0e1898321fe1b09d76739a98d6cfb39ef1456b5d4004e6e5,
0xc2959001a168154550004a52461d965f9595d579a4c7f3470a8fdb1490005d04d6c63fa0f0a1fd79,
0x3559000d16c63f56575611891a1ff999ad90edb738d100145b0df7624001fc7c4d975001875f87f,
0x3b9284ba0a3e5da9565e6c63f14d59000682e47f9998444dad7fed0b701507865b22ce0b4408865e,
0x3455961d965f87f6c23fb0d627a1f17512a596727b4de0a66db391334400566c37dd2a595f385cf3,
0x1fe23890080a226a24270c2191f02f4e57622a092965ab600b564008da93a883286dd86a9dda1687,
0x6aacf5e5ce9c2357c52a7cdd3860e8624004e6a13a2187b1f77cd305e40061d965f84d5e6830c829,
0x9665a3142e8992e0cc4e97989001e3624b83de1ba0c510a6240a226b30275e6ce739a99c17900250,
0xa51c62329400195ce1f2c8a15d88edec7dd30924da2c21814c626240727e68bd6f77b6f814c00,
0x53625d421c7129623892f5bdc08382f8a25e89b59aa5a3b76189001f77b530668004fe587b189,
0x3460716174999b18fa3fb1c09565791a2832e091941846aa06b3d894be241c42d89a58799f790458,
0x3457e6c2c75880888dd40a67208c007dd654a8de7ce17862c80bce826e3e02d336c659955fd34400,
0x231744289e2c8c5a555129490588ad8866578a4ea20c87f86daa762c377685a807c5d53922a1a,
0x905d479a26b9427260001f1a9a1458a91b18fecf7c5ef5205d001d88e1b18fd07160008ae9e76042,
0xa8dce26000685a05405d0005d4f1ef261aa162d0b3e8805c58002a437db18fddd261f18acfe56e09,
0x79a4141d42824d161058001a9196cd41c00804bb868d1001876597e39c340d61b869771605800237,
0x3185b0006ea103f25618611f33f5304c9f58907126000260587dd487b1f526624bd6f71c42d89af8,
0x862f80d65b6c23ea1039260007dc988f9b0be064265307cde785cf06658416e958e2a42c9d896688,
0x3c6196b4241866b4c0e0120006122a750ef739e6766262bd4293e9d0b43089219bd6f78061a0bce3,
0x121876588439c480005b260843f684a54e713e3e8fd88b1c3f672183f84811cdabdd3253af81c624,
0x2604b34051b38dd23d48a69ec060000a09e8989800090b38514ccf136e1716c002106e61c5800058,
0x69a288b1a36885d1224aa0a920d03586c4c76177a3a2b8e12c6c63e8fcfe6bacf0ae241605b65867,
0x403012ebba1b46c9b31222c69c2308c0068da46897212000699a55cc2300190bd018ba1b2ba423,
0xd61b86a8e12e2b4b23b214ba7521637e0a13171b1a097224f16c00775d837c4b001d12da2f12000,
0x16c0050d3a754be81e16444008be1581907001d172e20278007604c8eec67213c4462072c9800034,
0x2c275e3b41e2d75435868df2600016e2d262c241dd4279484b4778844a864eda791182a4d940be,
0x2622f855078b60d4b00570924001c82793c260000605b192f8be6fbbf0987623b751d7931428245b,
0x8061a1902d0ba24be0e0411adb0a6b130aab2c4c0005b492924290d6205b001d81322bb1906be064,
0x89a01868640b42e8903522e2dbe0e0445ad15e6bb2caa15c0016d848a9d77513c931365089e74626,
0xd485a38b94c97180e19989013e54913000751d750a4c8245b001848a9d77513c93136a7542279d1,
0xb42b89ad1744b69068e0d4bb8b5428188f610570004c6158215d0d64c5b8be3b855078b5d582434,
0x1848a999751d74f24cb0942a75d189a01868770dc788648b5bcee2f93323c007dd48515f589071,
0xa39682dd2f00031a388b0cd718d2623dd29000320c6620c40074626b2c3616662164009314282524,
0x958be588008d230828be96159000352152ca39682dd50002094ca038645952077899298b4352152c,
0x86a0a74a2622a9e0de194c8ed164008ad2f5656281e0a8b435a38ba5c53381219165005205900258,
0x824340d61b86a8e12cb9615325c48580e19989013e549130007505b64d246a459761d550e50500df,
0x89848749684bc001dc785bc8f00085404f9524590028215c4c5f17f4298d23c598be3b855078b5d5,
0x8ee1541e2d756090d035869325c68e80e191a262165856221f26d2f1be3e089b19ad8d6b4680008f,
0x9ad72000c180a1a5d000826068b5710d03508a1a87c9b6c66b635ad5c8005216b1de267492f0022f,
0x5e00022c8a5c5750022b615887552f746260b47723e245146f8f8e05c9625d171874e36c58d6b45e,
0x81e2d0d035a38ba5c53381219989003e148624002f8858b575a387f201451de26120314b52f80d59,
0x60001a1725e1897552f746261dd6f2361958a0a9620980d321a0005c5338260458962002168c20a,
0x5157f382f86b57250d71874e36aa6bb2caa5c8008288b17e1a9626b268414ca617f172001825f018,
0x7f25c27000098638f97f6c572001725212f1de2685a305422d81d500009e745d9898640b47723e24,
0x7fe90ae9d86780081c809628e8047486172271d1898770de19514ee7febfa41d75e0005212d1dc9c,
0x50d71875335e2344bc9e746261902d1de24514e038d9e93d9fbe18d5e0006b5a99aecb2a99f00201,
0x6797f6c63e0ac268927d0a09c0006f1b2d167800745d989a5b984418617209a3e4adb11e17f5c800,
0x81cba8b68e0d468001502162d5e20a22e1a96213a3a0120132509fc5c9485ad2f27077376264a47a,
0x82a078b60f0d5c2a39362e9bd50d29001d48be2a41e2d2e435a389c000686122a6649c754be85a30,
0x2152f4f24c50abf746268061a22c37865434ccee1a0004be0a942136f52f0020f50dbd4bc0085a30,
0x528d67c0094a136f57800143875bd5c8004f1242bd8419104be1500006842988435848a9e04a4be,
0x1902a386b89aef86b44a002647f51c8625c0aa24101a1001b86c63e8fef8258642604a866c6978ed,
0x501e5769481dcdd482218983312ac03b4f28644a0019f6e832a9e006847985e1909a3e12ad113cac,
0x8ae168299f001dd86e1c0d22d80907949e45e0005c97882a0286a1c8ad880d62d43d84229074c9e4,
0x8b432a39a441c8a791324f64d4dde581d48b00ed3ca1969c006122a789a40019f5e1848a9e268400,
0x252849bd6cc0083e346f652aa6078b43569c00685a78ae168c20f81e2d6f435aa5a1001dd86c34,
0x2184a0018fc198f001bbc05b6c155a5e8bf6e800695a26813468000ba1a66955c570008ada7829b4,
0x270686097c06150129b36d1dd6921b5e0348a22d41c327928e4e8f780188a0da0ba18fb699842f02,
0x8a9047def8520642644c0024a1304a7dc57521457d6240b6262d9d1a3a8a904358b5ff8198412800,
0x5a8c33800738651307c15c6841e2f8b4355ddbd70abdac178001f77d5481a000892d10ac5700184,
0xad12e9adaa23ac8b381705a3ea302602e5911400ac12cb51aa761dd51ace404d6978ce0f52e9acee,
0x8904c41e2d28ce01ae208988786c35869776e1c2be2af190521166233a2b621dd12d0f4789b860df,
0x89865509e63464128c006097c5e13c4d8457d499890641c42d89af8509b82ed7711400541d41c4b9,
0x45429885fd0d610a38a9d4739e03bd42930af8061a1908bbe20f6e045001f71a224520571c42d,
0x36e3e30c0083612955c230cc30010a6217f435848a9d4739e03bd42930af8061a1908bbe20f6e0ce,
0x8b46b8988786cc35ddc2ab5b1b52c78ac08776a030c000dc2e8661830e2b6221f7751e7092eab5b1,
0xa2e00c21d8a15a0ba18fb699842f02218d6001c26f708358004f13693150750712e6238904c8dd07,
0x35a0d849c26f6b0130008ad8835a125de1f21d322c20385e194703789a644809d5225c2d86bb4439,
0xa2d424c8657ce18b443f11400825327ce0385cc3000ce6097c30dce1944c8be378550789e2d8247c,
0x2d9e6905ff3468b50932195f3862d10fc4c00045131f71a224521451c42d898b679a4130d847fcd1,
0x4d5bf6a17a23c0066d8c6d8ce002f86b66b2aacc089b1afd571f4a3001f71a0a389148514710b626,
0x28c0028d7f6347823dad9ae662aacc08a288b6bf1f6c25613a682e8754ba81e46a2c17b40ce715c1,
0x8a9d4738ef7989e89936931421902d891ff38e0186a1c3808b28c8f0d62dafd111f44c0020f875d5,
0x8ed078b5d573c3494143b060a23c004da4c492068b5d40d61a8edd573d5737c856148f001846644c,
0x866030bd4f96c8e0c0007387c8ee15755cf825409414374a2682ac121c368653280caa0008f7387c,
0x898c379a410c0002a93c931247507121e248ec6b899d573c775025050e0a61588b05da1e0e486030,
0x30a190b427892c1b302f96dfd4ae003868b9ac9608a2db8e0611400128450604c0c1f71a2241c42d,
0x6f1351ac003f99f1300055d5b3f84a0022b615d573d4037d5886a5050d57749da898b921c371d4c1,
0x98a03538f1812163080089acc1e0229b5ed072178654e2316f6c4db9cc6b33ae8571b230800715c1,
0x6f135555c034400ba1a66c9a55515ca2666a0e690f223028c30020981a278b44a73d2c130a330881,
0x8666223226204e0002288b607859b11ae4633878884c3358008299f13228015b191878884c3339c5,
0x1438d0e68920791878886261b2d906cc3339c570535511a847d7d5400073c7d344a38d0d634400,
0x1b15420a9424639a241e2218986cb641b30cce7157870155651a84257a398004d5446a11f5f578,
0x8b4e634400750b921e1b30a41921f18fe6e3801c8a22d34557399d594143828c2000e683c05828e6,
0x858db8603f1068ba365c978c9315933080055d58754881ca1b98ae509e26798b6906487c63f07228,
0x818d1000c250a09228f817a1a9b5ed345cf1f466b96e30b4728994d798b62c6417c5008fe1907204,
0x542261e16f7c4e08fe6e07178001e620662810e6905f18fe6e071500020980d4e398002146f8b6e3,
0x6c46c36dedb654b7bcc20013c4d9ef6b4453097855cbe9414382845001cf198d167e168c2078b434,
0x9665c0183aa15b3000962768b978156800049d4b824db92178001ad81a41921f12d23f898e98626e,
0x571c364cc431e5c30800275b4970c470c00ba15c6c95c000cec15946450e6d0006cc380e68d6cc00,
0x8fcb4886266c5eb1b2d991af57bceb40618866d25e0b080c559226e36e6f6cece05c16a368b2ea36,
0x400c449dc3001c57053535cd70001705a8b6cc0082a50935d52207286e242f8fe8a22d014c25170a,
0x85e625e01e89ded572779ccdb70c003c41c9ddc7002288b5a6571a507954a0e85330150e99397a61,
0x5170a35e3f9b9b17b4ce49cc38a1008641c72c006b5ae5170a8fdb3b42ce7bcd733ae86c9c3089c7,
0x8fecf7c5ef521e1001b108a6d71e177b6622054852df136e7330cce715c151301651097daab74c00,
0x501e800148905ef8260689ed04c85c86e62140818822664efc7a478bec6453ef936db49cd5c78c00,
0x644c8000229b5ed07217865e32d100886264c8872e61b989e88ad2c13085208a374dd3001d573dd2,
0x707015119447cc8000e9828c28600536db152cce918f91b2246f1c54043e1013b4d701a2e5e320cb,
0x220874cd75b9e1a36e18040410f65e3580050ed91ca241b1e30012d21cc3320a38d1b181cce919c5,
0x86005198db6c6cd1b12e220c3339c56f3014ed35651f442653afa0530c0028e346c60778c6635acd,
0x30e1b8708821d2d4c94d7bc814021929cdb862043a44178e5e1983db34a7000c87bc81358e9828c2,
0xed2d978813200086c8821e9cb9c0a30c0074e288b6061fe41921f12d2218986f9b9eb7a1edbd62b,
0xf2242206c4b8a7000a38d1b12020735cceba1a6571b26968399a6955092a159331cc372c3c89087,
0x7ade87b6f58ad278245e402199201c8a22d320e982a189ac0536db15288035cce572839a49230dcb,
0x81e2d08a6d7b41c35a62540825a0d6000870852db41ef3580051527400c8000a75170a2d22189a6e,
0x21d7135800382625a08238000072049dcd6000a752a267a0d68aca7000782d16f528007a19f85a30,
0x864ce921c78a22d570db8608007e83106d00541e978e00016067e1681e2d28c226b8d68650038088,
0x715bc4d5ac5e97d424e0002e86995c6c9a5a0d5405685978c75280028e3450d335c5ae1ae0917900,
0x8821d75868e01320a30a288b4051983207db1b42d5919ef078108656b4b60367a4868193528ce,
0x2081e5e2d080db39206f2080020236570ce715bc4ed352d5ac5e8b5001b3b42ce0f840a2e5e0554a,
0x8260349cc20004c828c28a22d014666c646404eb866182d48252a488260349c820006f5294a00081,
0x1bcdb529335280030a481bdb3529434cc6636cf186228b383f5728b9c83c540001c9c38906c52800,
0x86c8228e346c4d73394a200ba1a62d4ce7e3c61736c450015085e6252a7357227a0c1e05ad052800,
0x64ca70023482805941b12d6269187820800115ce1f1a9784a76b545c28b4886267ade8bd62b358e0,
0x2080089acb0b478232248641e4acc281248941d43b975868a7a3417b38d8860410f65e2d40075c4b,
0x8a22d20a8e2288b28d636c4d733ae86995c6c9a5a1954208002003286c822d431748c2921d47456b,
0x180e96806001d235a7e0a428890e0001d47456b35800a388a3057150d63751d89fa8a248b500085,
0x2a613940d7760ceba2826c80e8b1a6695540180068da21740e0008e7f618996500ba1a76041a0a5e,
0x1ad4d9456a5f1b18828ad852d4e088226b2c78232197bcc2921d45ad2d769ed1e65b019334ad74,
0x209d42e648514c28648c20800175efb2da94d9421fe2d178f80d26d9881c208005212d7c5ed9b85d,
0x30a48751d1174060008a304358b571750879220630a19988378983335c00208e02e4b6174b500226,
0x4f568525ed7bc8137927322cd2285e86a6b0f44197881000be1be3e018d7a38822d62b2162d1fc31,
0x81d500012e2d58564e0415850b754a0008e2765c2d400204b92d85d204004d945581a97c4692de6e,
0x755d24b93d5a1497bc78378570aa1818cb5615935d48786e62528508126eb42dd2a0810022b85a30,
0x2ae5e6d0d40800006c12a34a80008b28d4353856339bc705354e1af2fd7a158002068e0d4338b550,
0xb1a6b0fe8fa3600112e6080002282e861274ca6b819d421e1b920261598576a5b04c8e538a8b2c20,
0x385f12323f866669b81c8a22d571ed541d57302086a8e208321fc8086d3649cc2616a06a45e12c08,
0x65109439802a00080a00a4081002e8572286c8358680e12e8215800206208982d1e223891495196f,
0x360384ce598280cb5ae67ac0c002288b55c699a5202865514a000340d61ba385689c802fc0033b05,
0x6b1b66bd5e678005e97d42578002e86c94a0d03586e8e202275700ea6e82a901775ece9f83f86026,
0xa6e7e0f8170fed0b3a7f7bcde8250086568030a9030005e9783399b6b90b28d9867e0a7561368000,
0xd03586e1a15a2c12da669682550bf0014a0d03586e1aa38802e86989d5c03a38a0aa4724bf29d93,
0x4d945581a97c63fb199e682e86c80c8ad85754bf8a1a669554a09d8108df868f28648a3b52701800,
0x5707fb0c450022b615d52fe288b55c699a541d54a0a867605b1fe50a8a98800200004592806081ad,
0x805b624be215751168e080007557586a8e114850d21bb115c699a589d5441e8229c5b002288b54a,
0x7a22655c4a0b6236161fa80082a2c76c445002e86c8202a9364924c7520689e37570200024a27124,
0xb2c2d891622ace49ac5b0007837a2615c6c121681200023caa4d924931d421e0981a2d8de3b755cf,
0x16dd288226232197302d88e2458808828e4b4e6b0885b0007812226500b723c005256f74a2623219,
0x21435b1189a39d5b14a723c5b5256f6b5d28988c864c258a588285b002b05184829c001a48f5256f,
0x1bd75a38801fd4529e2638031564c216c001e08c8652b30a04960a70018975575a38801fd6023c00,
0x2fcbf4a7001375187812226a39d20d62d35907120001be3e35e1a6c4a384e0223c0016e2d23cbe,
0x9289c491a9b185b8ad85754a823c4829efbbe4642621541e2f8b6096b43586971a389b148699ac06,
0x6f448000340d61fa39bd4f1362d845001078b4340d61a87cdf6f5cf4909c0800006196bf80608045,
0x9fc92a29d8b00f23b61916c004dd461e0de898577492e1162d1228e0aa1818cb5148000c87f87d36
]

private def ch_1_1 : List Nat := [
0x14800500df868e422a7f23c00a388a0d62d16dad819c29061f7c4879b9327b45b00136515275c875,
0x8b4341161f209bd6b536114000d4c18b5728193616c001485b460694da7e5c82b8908f761bd20613,
0x115cf7a22650e50500df8682d1e2245d03551ac03847c23d3c45020000521be3e9205b86a8e37c48,
0x73de889943500df8682d1e2241d618768451212b18c8e96c20000e14508f120005213c2d04500020,
0x8642a8620336e482080097a61042237f43c4ae7f3ac52000400eace120004362b61588755e00824a,
0x378eba3021b3a7f0f09b0004f20a5c7f52e991da3ae5e9fc1088c290f28b260001009d88e2499010,
0x9926e088eb04e6ba2c2926c005170a8fcb4886260cc9826c8176140b030026000ab537518328b5d8,
0x406188e3f0f0229ac4500081801d8502c076914520451762189a150ce0385e199748e0406188e3f,
0x8fc9b0009bab5375187f8b5d84409d3ae904b84576845000372d21990603270000ccb69794811621,
0x8b507819ed9066e7c4450004520a5c7f52e991da3ae5e0422326e6b0a43ca2c3e13e3e11400090ac,
0x114002084f9728d7f52e991da2a4eb8625ea4c38042235705763d7d1c06a4f9696ec82001ad11435,
0x7387c2c09c886260cc458bf0a2623f7b4358a22d9b8326781fb41ef20ac076110206909901527452,
0x76052000f23b61926000204a97614020800148812a5d84f452001464dceb379d89fecea403c14800,
0x149e4502c0a9de58009b176b813c968f8520001f2a6d026c0041ded785f19b81fb40522084fa9e8d,
0x45148262c026cac9b45585e190de260ce5d0e0570a8e19ac9b0023fb3c61864ab1566d26c0051498,
0x13c004e928440520021d80a1c1164a0d62d0c8526b60626ea779107905ed7c66e11400205d8501da,
0x6510b1cc001c0735c1416ec70001e47609b8b68c0d24a1f0a90020641e417b5f19b89b0009613e3e,
0x928e7272218995c63c731c0b64528b4f44f1c0005205d85603864610423f88c22388709ac7000186,
0x13da1270007b5f19b89b001ad2a47073a4a0d6288b432a0d5c63dbac1198c08861c00026e278b434,
0x2aae86c8ab03a851080600227a0c322ac0063d7d2a50b218895c0aa0019860d0e2a4008beb873a4a,
0x61d7e018206097c411066e22b6217787e1222887509326a4457761c808528007051498271e126d9e,
0x8f81f0862d148006b8a384c8211400b42cf07c218b4420022b22ca38d1ae0c0005f1904102000030,
0xa38348b432114000c1d511560148a350db18f9cf9286f0c0001d4c18624a7a2260b47809d2bb38db,
0x1c0006b545108308684514a2b220df19ac8720a18862f0b5e1b381f0862d0c000755cf37c520024a,
0x2856f260008684537c66b21c88ede11c0a34cdb12c6168121786436884b52856f2080067e026c613,
0x2208222ca350d332624ab18348b5c841d50785b120800198b1b21c88ede16c6168121786437884b5,
0x904a1002e8699b2695542d00028d4376282272e8699b2695542b000bb2edbbaf06d9b766c9c0022b,
0x340840fb1cb60024ab18348a22d720440c8ac22cc1b01d8a2a822d09c84e00519601e221818a1,
0x87ec1271d82d282208000c082754b7114a10c0007a2208982d09e23b3ac8125c82da2d41de9174b7,
0x9c8bb22c11104b0024ab18561128520a1a12c4b0021f28e13828a1000b415a2c158000d6282b08b,
0x19ac87223b7847028c9c6c5508e227570560008b28d434cc9815800754a12704b7a1cf14a2686943,
0x198278986c4f44f2fa841c20a0149c2d15ca884d2ea8313c0028d3a270ba3315ca0c7000056868df,
0xc21b12e2b13e4ab19c88ede1144be6c4a384e0a0c0005419f8e22728d5c27051000561c851892ce,
0x705af4d4700019f22e0a132288b68e9400520236570ce5e1c56f1b64d58e1f9096184f00104be464,
0x9284f28d438d082338701ade1541898b63b0d21b77098002e86c94a215508e22757082000ce5e1bc,
0x5700e214f185e94a14db75e73b44682fc005423889d5c2dc00338701ade1542168ee0075e8c2b000,
0x358b457285a0dd724a3b999ad516727dcac002288b0853c61703a9436e85b45d71a2733580089e2d,
0xce5e1b66390c4258635c008d880a0c92999ad516727dcbf001438d1331987d2b2e86c8b72fc80,
0x82898000882fa1b34284572278d880332832fc002b08b8284c86a288b65034d5c1f68d75e3b2fcac,
0x86545989017c49b3e41eb78e2000803328b3800028c0582805000b72fcd3000d72dcbf260ac28e13,
0x41e5475e0680e19a35453c8e0001e17b5109da6e9b52186424460006b59e440005e18c39c0081a03,
0x2e8cc342164f60d1b2261e0765b9af8f9e11b654260002f8d0a2cd0001502f8d03812c8d1234c918,
0x73dd8a08e00017282a13941bd340008ac9843d2f2207286e2446cd3015bd39db663994424e08b52c,
0xa092f000d035ee86c8f22d00e8b11b000f250dcf762823c80022e0a86a50149d8a08f20015c03aa4,
0x96d4d7f562000e089e2c2d12f50e50501378008174a26a0dd70b6241a5071a2669c9ad5500073dd8,
0x5021a870c1929d276a260de1909c2d88ece141693b5624c92d45569002c1a78b68a0b45a4000bced,
0x91d896f21f28c45304c100135c3989001726f57484d69002e86c9545a52f2d00e8b15400143940df,
0x860571b12e18cb52d40080881869461d6181e0de898571b12e18cb55a4001be3e6bd693390977d86,
0x2089a80452d4005a6132d5495196f74a261c23f7dcdd0b623b4ec4b38082bac52b8001e0eb37a26,
0xeb1c0b5786c42d40051960378571a256826068b5710d21b25c50b38eb000707063eb4d380ae23,
0x4cdbc2d5fd1c1462747837a26984571b0935a07000070706008f9354e28f0ac3f860bc820d8b9070,
0x4dc8175d07784686bd94424765b893001cf7624ab19c9304705c9bd5a6131c00033909619942b8a3,
0xb38502b9e282e15b8241785154413226c30000ce58909466c161994218685c254824ae001740d62d,
0x50cdf8688b1c0000c0987551b550e76d98e1c143940df5021a871d276a260de190b4788909392827,
0x2609cba1b2038f2145b17863b75e85a087d0c0002d00e8b00e000a384e0a26000754d30149c24c00,
0x932a381a27570ae0017f659aa6c6cf784674923b57227770f686c67001a90c1885fd04be46424c70,
0x572283c617238d836ed11a273b8dd9826605c5dc3040089e6620092a0cb500284a2d5c89c802d000,
0x8fda86bd5530400ba1b2038f22dcae19dc24b2368a15c19c0019cc13fa28572362d467001338d0b5,
0x8b64881907001461e0de898577486a59d6a2f0eb0012c8d22d48e0650a4c3da1b7bddc14241b41f1,
0x2606741d7f412f92706419c0041cd7be49c19107001047090f39db663994424c173de2928eb2146f,
0x2f23e425410ae24619943f22d1a2069311b0006f8f9076c4ce39dbc715b655515000a384d7441c00,
0x6a1ef142d016c0028e1341d6928c004551b28e135a5150011bbe49c1911b000ce39dbc6d955639af,
0x7612f928a316ee86c80e16c004550443de2708e76d98e651093ac6f8fa486be0916d5550aa81161b,
0x19d5855c5032d74b4290b301b9ba6d050228b65e3d01b001e282d14921374acdb19c0019e2b621cf,
0x1900fbe6c739daf6d9a85551400114be49c19114000e7339b66a1c555514002e86c80ea78ae7bc68,
0x8722b621d276a261d6180b4780de238921906d1443c6706c00561571417492827b3914284493da2d,
0x8ac0534c5b5fd04be4931901b0005b35ef924c6416c00411c239db63045b0005b1c143940df5021a,
0x190931c0986a89cba1b2038f2145b17863b0c1d7a0a851f45100291a747d0c0000c13c4d9ad06dd5,
0xba1b20384f754f213c00014b734c562b24a13c828d04f002f96c63e1906f92856158006217f412f9,
0x7de240b45b15ed1b84967fe842d15c8d85b0009019a8216c006a44f13c0035ef9190932709815800,
0x57051001871a2c20c04f00020be81b61c5143d9915ae86c80e13d3616dd534c1b000703c8302dc68,
0x509dc9cc3f860db3994e865ed9ba6d090670015c02227b5e0616c008a22d02206b5c560012c8da28,
0x8a2849d44c77067b945b000561305ba1067b96e37703f8624136c9b7c63f53a6e402190705600209,
0x89e833d206324cb50ae509c3ab865e400560007d19a89159e9895eb0285b57227a0e0632ee502800,
0x890b72fa4a13cae1a0512e80aa5c5657228a104c12867178f89b6627b4f10723f7c6e153c7802800,
0x5729999a86324910a4328921b3442832c3ab2d429845e04a6d16c0050e508284a001d52207286e23,
0x98a6e070900007837a26b946c142ddb41aa2400089e66a18800a62451828898781c000216288b54a,
0x9b6610fe3e04c90001dc906737c4d48fc3f8602218c399ae5c1a478518930020a241495bcf97c63f,
0x240005196f1a5f18fe6b08893000900b43e89ae3748de52490002242413324d42b945e3343a36218,
0x86e8e240687dc575bcde2400024209509dc14273b402b0fe2486039098931e226970280523f9ac22,
0x20a4ab84667fe068b6d12d04c0fe184ccdb24c002085719882001cf92a8216c7057228a6c350d21a,
0x4025e19c002144c92933198f185cdb8fae3089ff81a279b4b4570139cc67981d904c001a1f78902d,
0x240b71449304e288b54a570f4818801f46699a83a14d1324670f05604c0086e1c3d942b942db84d5,
0x92ae173c667fc51b44b40fc3e8621b36cab4cd5c8a0fe0a400214578a06657286998290a4002b9ef,
0x971e1050130023eb8c17836dd04c00028981281361c4f0c2247dc2d0a4b75bdcf928de15c0a00029,
0x6e1c273e4a51a82a44701e0de899ef5722815dd2a6c350d21b1a28e61c2804c3f8626b0e42608a3f,
0x380a04c2975498129c273e4aa0a91216287bd5c16e66a65872440a00005145c20a4002ddd52604a,
0x7bdf7b42de5b5f02b6575aa08815d08c80d0006847a4cafd2e3ba19036210de1aaa20103400ba1b2,
0xaa00d0022415c663784586d2b25cd88614226813001cfb180d890570b626379d24acd885e043babf,
0xb84db8052b9d942406191509786d4c2180d0006f2163e8b5af555a80363422e1a04c68932bf8047d,
0x1a07d70abf4b00d000986e1c239db665d8e4300d929cf1f4664b234afc8b868687de24b442d3a618,
0x305c204c0061c0d129d52207286e240146870a2a932347708b869428040d0000d754722fa2492805,
0x36217372045b6de7c40d000687de2415d6d904de36217860dc7660461ade1825e100418702900005,
0x1498754050000d418e76d8137544a73e4a1bc858fa2d6be063d155931a87becb7492e0a6e3650de,
0x9303e10035afcee3ce190280086aa880440002068262daa0350f800424eb0a40035ef92706404c00,
0x282a147d034004f1366b40a04c0d6e1c28c14639d37755cf9287837a266d8577498e4b82965068,
0xec4f002090854549c9b0840010a1b05c162d042001ff81a2d2d02186c17084001a1f7b35487bc3e,
0x4ce5c2c467002283584c4cc5b001a6697015cdbe6e5341580049cc8864f89781c8a22d5708099a83,
0x6d55d13c0026c5d9d00797c08a269c1703cb384f001efb42cd1089b9b84f10800824c286527404c4,
0x159f131c420840016d5c6945689e319c95f5148081df131e8391878885eb19ed70244213d9e675ab,
0x1bc858a22d9215c1588082672a0d4549c3b31cc4984210004f220722ea1bb39b3140170845da1241,
0xa192758c32828e203000528850880c9b49b072193200c001cf1f4662dc518ec6b785b10f98708482,
0x5e6db401c85e197be62668599cd330acd8b383e001458bdf77c63f031601bc856c6288b64857209,
0x38006f413ba1b20380d75c2192ac60f9458bc0c7dd87030006b4568a2372143486de12de9b089d5,
0x65d8e43021a52ac020bab1d2c8b5af1f95e084002f93d541298b46c898835596e2cc21002e86c80e,
0x45e26175e37bc1c000c283619494619183e001871a0dd8aac875dc8772971929fbe40e04ce7481b6,
0xb390017a1905e3e0fe189ac260e4169668c02c0b001e17c5109b89b49cc8865230722d8d20791878,
0x311b39dece18c2797016000136e0e70f81c8be5475cbe4dd3d542b54a62d2e86c386260d427abac8,
0x88626b66617adef311273212d9d2198265e45ed70cd4b024071ea5a02c001302271e17864c826ded,
0x97016001450840b2dc51038be928baa5eac75cc7784687c5b105a288b55c8c6079ca83918e10ec78,
0x6d9af48d8e65132142d0b39ef09e265986a07000ba00e6ca97159d7a127305c3f86048b383909427,
0x8b41c61c689522a7fdd7ac81c00206951e11a01c070002dd3704dc2084009281604db8708e74e918,
0x2c00029a90304a754881ca1b88e2402c212fa4a071c204ee8039b2a5c5675e37784680580a0012c,
0x6a4dd722c8018000301615a28b1085030002bac20c01600254a51ff57227a0e992000c001f726548,
0x8030120e8421108ef3bd0066057b06d8560afa0140a5fef96e0646589cba00e6c80b031365162f,
0x6c80a02dd761181435ce928848a14a572c3028000344aa5dd534c0b002358ce2a572283f40a00001,
0x12ef9190160023b541ce2f975a38805663430a190c6264048c5940d0004a445d52f99f03000ba00e,
0x86c800597e6346e8faf86a9b1192c6519c88ce099620a4a204864318988d058006c1a98f86e659b4,
0x192c6519c88ce099620a4a204864318988d06c00611812122d434bd64efcbec0c035d573d751168e,
0x31d573d75a388006db08f82b1ba246586f518788986c0c52e30a049600d0017e6346e8faf86a9b1,
0x4de0006c000357bbe81b04d7fbe49c1900d000d06f5c60322d4dc353f4baab81b0010d2f4848b40d,
0xbe064722c66a84a031378b4ba0d68e070005eefa6c23e2568f06c135fef92706406c006f5c6936b5,
0x1429f3f527ab8f086437058007390d8a81600016035878a9d706c6e73a3e6c01c5fd8d4280d001b1,
0xbe46404c00341bd719d52221b4f537542388b4ba059815edb06a5b8b1d7f1ca23890081b22609ece,
0x38e184a8da8f9b0636f805800755cf1280d0000a0364a0581373a3b755cf1280a0017bbe8135fc9c,
0xb095c8a0303f41600016928bd3021a93e0182584058000363b3bde67522627a4f0b6241920961c77,
0x8400034b75419f8b4e7af1b61f58e65c7b43156568fc094003f6098b6515400d084000581303aa1,
0x429d45fd3f6e09ebe064028006057b6c1b88f97f085873a2183692a481460964a946a6100808b435,
0x65976594de030005f98dbe099190210018461df74a9f38609a1d21a0580002939059c60850d61e2a,
0x1906c21e1bbe52ebec7229ece64c50098001bc6e658250024aa38bd030804fc216c23e8fc6e0adf1,
0x100002207288e890203e000e7339b66b1bc54430001aa6bacf8d051595ef3a618270788993fb88db,
0xa259321c924fee59c82d899d10980097ed579ef5108000228921d3fb94f87bccd0b621b3c100525e,
0x9783a0013fb94f87bccd0eacf9781d0c0001f466098300380b570518c48081c09a0d130f84202040,
0x6b83a39cce6d9ac715946fd64aadf6098000380b570bf0fa8364c30752723843b54cf87becf0501d,
0x6c63e4a8e836a18030006c05e8fa3f7c52a7b66d096c7098e87ce180980065afe0984a548ba1ca24,
0xe10ed533e1efb3c140765e0e8003a0da8602600016434fd8248a8a22d8680c035500997e635f7,
0x862653a4079dcb19682a0ba260e800128881c83e86e240ea72772e50c21a09e2622c2a8627736c30,
0xc0004cd2e22cf98686cb89ef336cf9781410000892ce0503a36d334b8f91b226b30360565e0ec00,
0xa0d130c07d1983e10808a243b0b62189810100b136e650e807b8a593e1ef316cfa70140f25e9c9d9,
0x6c830541d50364a12a865282b8903286d651e0de899760a1dc9c8300006f92ac703409145ae20207,
0x929330ae23486190c626b7c363e26203000748315268e1e2210cc10988310001365ae80380b57231,
0x1da6d591ac0c0004e40c6057b6c23e8fdf14a9ed099873f60917a288b66d0c1c648d065417f7540d,
0x6c006c1b88fa3f39df16d92a7b430611873690a06e1775e04a02770901b0019c3c10d8659463824,
0x67e168b5ae811054cdce928baa38350c000718d06f5d51ca249353d540b767e2d1b22606d7b5f90a,
0x5ace4891d28982d058000c1b18f8250fce992ac7a12392c0092965a5c42e898728902a0c40054230,
0x5c593a2c8886ccc058007540d9286e2f63e5ad756c5d289a8e1e08051831000160c5d50364a2f571,
0x890b8395710c4005ed8d086f8191e7058f03b4798b6590c5506c63e094260fce9b1e8d8d0a531080,
0xf441312610c4005406f3a6c78d23901c800268b0c4791e8134cc0e0f83100259968c40ba2664c2a,
0xf9330e8001b82b0b224868130f4410380b984c40b0003c0ed8a22da34310364a1b82b0b22486981,
0xb1e84034070e8132c03b3a59f058008e4099682e8982a89072395710ec000380b2dcc43a6590bc7a,
0x591617d86047ceaaed499fdbc38624128720e8007dd2a7ce17860166c1ed8fa650983f0c5840b24a,
0x339b6705945911f10000090629dc3b001508c0b78b4f0160fd8664a0907c73a6d6b9a0339b66b194,
0x864f08a03e03840271ae1926dbe6fb29d93068c4970191201a0028d0e65c06819adace1981a000e7,
0x64c3ba34405e17a5f4a66499b1a89442ca0108006d9b766c40000c4970191203b002343856c1e03b,
0x2189fcdb0684c8a03e03aec108a89bd9301e590e4c4a341a0009c17c649b6f96bafb594a71e226,
0x8901a0fce9a12340f80ebb042270405e17a5f4a666dc442ca07281a000e7339b670594591613a842,
0x8a22d21e1b36d5c202899aa83022230f04b002ec270405e17a5f4a666dc442ca072842000881ca1b,
0x24079684f002395c53321cdb85e89994f08a00801c0997c4f00042038516ba6d17c24865714ccf0,
0x1444b0001a1284b13ce7339c51adbc58d353a6186b0db9d81a0000e13c8b3a44c8622836d5c8c66f,
0x68000380b1455c8c43e202079ca830244a92492968661e22164c0779ec82883b9b0c30ec00109ae,
0xb1c7c2c1ce068fd8245e22a288b61a9b44b0ece7338a86d9ac71593651646fd35349f66028d8b9d6,
0x229c0ec002203e3b6199882407a6d0e8003f45e8a22d9b55c202830551398261120150003a1be4a,
0x85e1936c249dc3c0015c89e319c880026832483a1283b2c4db9666501c3c0026f4b8073862497c3c,
0x4c0e02cb7145d73106f92ac70f1aebe66d1905f0921979c478a22d9643a1e933068000f228130f0,
0x2cf264dd70e95c89e72a18800a226594780a0008a29b3c0fd0d21986ccf988595c43a0001a606fa,
0x6c1a98fa3fb3df17bd2a7b41a7540d9286f0ae240a0132f4848b5755ae8e74a2620078594160000e,
0x68002f46e8f975869b00728e10421914805ad6574a2618acb0b6241683d9781a0001b059875fafe,
0x97a595acc41399307000271ed19265be407bee5931193bf01b001d50364a129aa069815ec2c8f9b0,
0x4228b4d53b6017a7f9ee92c1e000515963404c6222c5f868791ba4a106c77381bbe27a1901e79ca5,
0xb0c47b6c79966d01c5f965331e81c000791b9ceb1d7962993994c401e590a00004d9b6546e711bb,
0x17b04ded0395c8c665a240901c0897c1e0004a6aacf7b01c6b88081c6b0780e57266a18286057b,
0x2fa4ab1c1e1e428bb01bbe064bb43c62d9b6dc1a001c46ed027e2be0f0000395c145ae81e660a028,
0xc0642bc1c0001a435065ec1a001967dd2a7ce17860f0308ed8a22d069506c63e8fc260fe8d07088,
0x2c2593128f0f00e02c30002ecbb428711bb7e135ace4b7f83c0018b66db70a000718d06e1d55eef8,
0x1ba4aa12c72c007964c402c405e97d4219b65d0c12c000380b02c00be0211903079db18f83f1ba4a,
0x1442f1e9ae07a6d2205f4cc0a0004bbe0301900d929e72ca59310c6a3c0b0f030001b07b63e9943f,
0x280c0597f0698461df74a9f385e18070305eefa04db07b63ebe40b0fc2c9286431284b1c0d79e59,
0x1913079cc4964b02ca4a058006c1a96b63eb3c957b130669f38626d9a82c9285f2440d8d0b403000,
0x9287cb1c0d73a3b7ddec4c1f32c217860f08a03f06e8d06c00713010680002dd78a9f70317bbe021,
0x669937ccb085e659b4d33c22801c5f12933964c50700004d9b0a1b76c1a98f97a5e2cf4319665c6e,
0x34f29281e57228a6c850300089e869988024699078007dc0c030001ba4ab1c0d73a3b7ddec03130,
0x5c6833da1b32c150024a1bcb71c1d53c95c8a193a6c3a3f43486ccf4c81c0001c6049575c0c8edd5,
0x34b71446fb1c1564cb52595ca1015001d78edf17bd30311ed0566d17c24864ed3c2288b43e57080,
0x5707fa182f0000d8ec997dd30310b079e590b0006c1a96b63eb3c0c0300061187058160000c6581c,
0x8ed936c63e8fdae265f734c6e4c04ab1cda85daa11e288b603b3d5c8c60714c0903000928848a22d,
0x2d49657284054000681b0380b0580c5f9b06a5ad8fa3fb3c15030000317bbe0640bc0d7382c2dc51,
0x89e062028306d424fe4f179ef3266db3c1404a6106c003d8cb86c1b00228a10fd508fa33e1b05800,
0x20266a0c910b000928160355c146662d0910580061d7e659b06b63e8fc1c034b71446f055930595c,
0x2dc516c63e6b89509416058006c1ad8f8950582c7540d3c81e57228a6c850c0002dc51216288b55c,
0x128256aac7b3c3abe46411ca58b53f819ef93c16002f8190472962d4fe060864f0e8000c17b0bc0d,
0x510b1ae0b0009280d2dc516c63e6b895a10b4570919982500016605930befc036fb2dcd36c63e,
0x6c01e0000e02c1b059840942c7540d3c82f6c1ad8f81e2555c8a29b214160017bbe0bd1913f2bc2f,
0xbe028191c4700afbb5354fcef294b98eec77e1b1aae3c7341e0017a5f50866d97430250006e0be3e,
0x56d3e6f02c002f80a03a191c4702c7bb5446c5025422d6191d421f62e6ab0940007a4a03425101b7,
0x24a034256c040b1d7a5f4a64219b431ca0b1c5c1d3b51d2c735f68e825001508c19f8b7073f4a4,
0x509501fc8a0368e0580003016bb013079875f9961080c0001e094bd1b8848fa2d4fdb08182193c1e,
0x8248a8b61a93c7f540d27bdc5a2ecf6a1354edfe9124b058002e48786ccb33e8b078002f4841be2d,
0xec072c65901c000580e02c1b05800bb01339cce2a1b664d94426f2602f1bbc169280d079424fcfd,
0x2c1c034b71446fb1c1564dd78edf17bd307b4c49b424864f03b6288b43e572312004a99a839a009,
0x24a035ce8edf17bd307b66d092193c22d5407f71409706768d0db860e902400512ab7d8090000e,
0x668267ce17862650fc3101c0061c16069a9b3c0704cce65109024bd2106f8b5501fdd503575a3809,
0x1508c19f8b5c13f55b509bc079354e193644fc4398602c006a6cf01c131ba4a035ce8edf17bd30,
0x25986a2c1b8d0e948a1836d2b9d9018645449931328f586c1b0006b2e04a06c003f44c4b15b1ac16,
0x340b038b7144150c19302c0004ce7339b602c168b47f06c9507a8b50891178e89ac0b001936450e,
0x580057051998b4244150006e1bc13038b77540d3c870a6d5c02c0001c0b1b98104c30038070024a,
0x1c00714164b2348b4e948a1836d2b9d9018645449931814f586dde76c16001c11ad44129f02eaab,
0x24076109502e4ab1e8403415bb01339cce6d997432f2602f1bbc165423085a2d7060c1194494df0,
0x6e02f02c004290f379205ec576c1ad8f895ae5ff246517d530669f39a8090000c5fd8d6c1ad8fa3f,
0x435815edb86b57f0240c0392f1c15c8a29b0d0fd86d4233c05000e76d98e6502903000611870257f,
0xd22d81c09001508c19f8b5c26b884474af69d053bc070000502807719c28c1464ddd50364a6f40b,
0x87528519dd86e04864ff01c006e17b5faf82f46401c090bd424fe092664f01c00341bd7761b93537,
0x8b60a81e1d83d287751686e1c44a047f6194c92d98036898bb3358101c0001d77848358b60a81d50,
0x5de1282a1d83ddd45a1b870fb8b6074a112811fd865324b6600da262eccd60409000077197784835,
0x79e17862040ba2698c2a890b01c51d04c00419046100d001815ec2002c004a146812193fc0a001c6,
0x8760f7761b028f78b413228fa11d32474f085e19194da0da21b28100449f97c0a000af691f74c1f3,
0x2781500184691e282df79141300207709ae8b410610af415e2044003f59c8f939089ce9e81000177,
0x2c0d5faf8192f602815045508c22d709ae040af41405000114a14681219188138352591411000ef,
0x9986901c00bb028bb502618a901c000040200c0483a1084423bcef4018056097c06007928099560a,
0x73c527a21a89a50500780b877861da3694f7f46396c090018dbe06401ee8039b24bce04dc4d6ba83,
0x8640d4dce089e00a0c7f4e5273b4070006f25ac7a100803400108a8028006c18d01db101c001ba4a,
0x2e8039b24bce04dcab8000a000078f8095f80aba00e6c92fa7aa59414037e1a74a262282d0de23,
0x66f06b6811001b08f809bf8a7bec110380a4be9e1be4a1f009002ec2a2f9192edbbaf06d99bc1011,
0x861424c8095f98d7cc119283541c13760a301c00502c074a263b6190dc13001cf1f1cea7a330381a,
0x6a00992ac60d443a36c076011001cf7a07b89ac00b42788cb6b3809000078761f84c8780a1a22875,
0x4c5a80264a0d415502c074a263b2190dc09001d828c15002f9192edbbaf06d99b639034658321941,
0x519d288200732d3020004e141814bc7780a0021d87e1302a0286aec044e7339b6639094658621941,
0xbe49c19008000e7339b66f18e425df6180820dde62408002288b40a22608115dea80bc022e437949,
0x53c507dece6a6c20380a39cce6d9a87058e4e11904400be49c1900a001d873d2f92a8f0382b88c08,
0x42411000950240850e50500df4de1a8707586081749da898da0b478046610501912008000382394d,
0x1921f024490e558985a90644802400ba1b238016002669c9ad05400771d756014000e7339b663994,
0x73d2f928a30380a04408001439414037d3786a1c1d618205d276a260b623890e10501505811be40a,
0x8fa3f0206f25a4ab1dcf149e886a269402e8602d1e22336c0d4aea08000f8b68b0c80700008025d8,
0x36c0f8b52b0ca00a2c0800001008030120e8421108ef3bd0060162b6158806199754076057bbe9b0,
0x1d8895b8d9499316b0869aca1179c29fc09001c61bc9692a1d87e13b1c527a21a898758602d1e223,
0xde24864e10250a7811a61c8f70a1f21d424c8133c009001814110f789870541639db6639942a509,
0x4fcc08245e3e045a3a4f9887f7c5ef4aacf155a89b5516b00a00143500df4de1a1d61874a260b478,
0x6500c1b5c24e4fd8245e8b6517c52a7b66d6b135511a8372ceb941f86c5002000428bd1622d61d42,
0x8ad8562007754085ed7e42808001b08fa3f02009761cf4be4a28c0e0adb86f4e76d80a6058e43d87,
0xac4177dece4a82736217860791065c028005093f8249993c0900001008030120e8421108ef301805,
0x89255b1c0a86a9022a004e6ad2e40a002024cdfd02aad518b9275209852a0f6184700a001c28028f,
0x324a212c03b444866c60743789a6e0cc129740a000101f2c003000761aa6f4092f4a521c7192a1b,
0xa16821f00d0029ea487c03c0063f096610bc088603400029439414037d37869da709ae2048a49d39,
0x7761b87087025bd9353703e02709ae0380c63ea9b699842f02218060021f5dc87229420340e03dd8,
0x2a7022180900001008030120e8421108ef3bd0060162b6158801c085f00b5faf843c646100d7180a,
0x1f00100001008030120e84423bcc058ad85620070217c02c066e10487d77610872280d63caa1cdb6,
0x40200c0483a1108ef30162b614070217c02c066e10487d7761087229420240e03dd8a1682
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1041 56 0x16dfa00000000000bf400000000000058000000000000000000000004100000000322200200204402340000000000000000000002002004540410c05120800409400000000000000000000000208208000023b823a03b833f003000023300000000000300302333003230340191080c084e000000000000000000000000000000480000000880100cc4110800000800000000000000000880008900340088000840b00000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000208620042240000810c200000ece7420000001b99904104000200208cce7be600000000000000000000c2030a0000000004004042042000000000000000204081c044400081010000030800eeccec20200000020086666666660020c30e00eceeee0ee0f3efba2fbf9dcc0808a200000000000400e38e38e008bbbbba11560201471071c51c77c41cc14c1061041ddddddfcdddc000000000000000c30000000020c00000c00020000800000000030000020000000000000000000000000000000000000000020020800810c20c38eb0c080323b33933ba83b323bbab13b339913a03b93b99381a03022200081c00381800000000033b3933233bbb3bb3bbbbbba3b323223a232222210139018000800003ffff7fffffdfd9dc38f
      ((Nat.shiftLeft 1 130, 0) :: (0, Nat.shiftLeft 1 136) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x93ca610de954b9e7090042212f48400121136f644012496bba5a00c4ab968af5ab04fec1,
0x688c866a5190025f5a108a6c7250042e02779da3546875180150914da1e160085c965a1d,
0x9c1d2455001b2da692ad4a006cb699eaa19803107dc29f064cd673d95232004cabad0,
0x50a840139b109260cb68249b200954ba1af369001211e55b3c001e0dcb036008954de4ab,
0x4e9be6e1397000480cb25f0255809c504c0e924b4001b12c4aaef20bd36f80c6d001a2d0,
0x8347dc90e004380ce403002191990bee3200924b1dce15f54c00f596d35e4f479c422556,
0x381c89bca00243925dae0ad9300134f33b87b8324007dc0571210001a1cfb80c723800,
0x120327364be04aae1ba989a286919c6638690064ee9735a9a4d200c9e526336269c92393,
0x19cc9a2d0528cc00cd670cc6600803ea36b7c360def346c3359cf650cc25c8b463d2234d,
0x86802130d02b8c0a0089c59e5160042610e397001a46967b8000e0724ed4a00c4e1b06d8,
0x703e87477654c00cb66281400066b3942a100401f4b79d8020b168b001c6b47d3e5ca96,
0x88bd081278b83a4826c9802e8269254c1c0f93d0dd94e26101757400451f8ba8bbd2e800,
0x4f8024f296d460d2d2000060f0a848165d2a84386581d94b480a008a3f223177a654004c,
0x4fb31be9870c8e58ed0ec9e52d234bce308b5e86de338ab85d98009cd984acc0032d989f,
0x7a5013a606d00200cc9daea3042893c918e179cb2521d690030d837bcd1b0cd673d94330,
0x5503e874e764a801296786e12000e8b6492c7088db4fc8a519540fa1d39d908002dd74f8,
0x19286695d0453a5cfc8a51955080055255557a532921b97002111a95451f8baaabd21000,
0x9b0e8ccaf1d001c8ea5aba800793b9ed3c770009661090ec9258e111c230d83c3bd5b184,
0x46a8c21998e42e9daf3ba932e519ddd5069ab58c6afcb00262bb5c3a8ad0b9700146ea,
0x7c66400c957999090f643edff357d80100c96415a0d356b32400af5910730001208a6797,
0xbd880015eaf8633800c360dead868b4142a0aeda40f9b0009c472ccd002331c8c8028b52,
0xcc0f91b9d0061b07877ab63083219002492b0eca416cf1551c5d4528521f148000e0400a,
0x9cdb8bcf94b2640120a9b0634f2cecc576b8753a07c8dcf000959d4030c7c4146e7400b2,
0xe4e7385e6b25aee627400262bb5c3a1d4994c8001c4ca1c79d99f002651ae635e04382c,
0xce3594577312a000f8a05145529cf0f73f1a4ce755eb53fb0cac555426d22e335c1702ef,
0x2aad4aa005930d01a100101e51ed00015084253091a511f501840057ad500565438e0aef,
0xa05147c2a57e05a81c164e6fa5e052612c97b638cc4399c416ee1877b5abc55006858441,
0x82a5c012c742d0939f8d1564f2915665dd058f378c400d015662bb5c3a8ac9b489adcc51,
0x77876596d0e4dc9396a90005c973118801058f379d0000eca455457c2d0a15224c8ddadd,
0x46ddc01439e039bd1aa333f341d16cb28b9e678033f46cd46232628b38d351e67b7e72f2,
0x1b4dd486c7143c68005930da86abeb0c01772793536912f8faf6b26a65801315db91c43e,
0x99bf92cdc72e5a803498aed70e27596148340013c9a9b48a1d44ff619aefad41c60ad834,
0xc615c778d4ee3cf133c13f9fe965121cd8008b33dd9208f3a25027963a634dd3d0ed3a78,
0x1a525ceeb2ba90b000cf9329c4c002d183907c1049f414da447d4016c745d161a39e934e,
0x3ea747a30d0c4340009f3524a303c1d27262d1826c7c4c57177a0b8a802d2c4745d16,
0x764f4c1392f261c7161725cc4005a30640f81a492561d1311653461f82d1f471f3b27a34,
0xb5becc6000e9425399151b00124958744c5093ca68c0b24a74c54871c585c2acc98800e8,
0x31abd6ad62b1451463000fcc7315c390a28d31801848475321925628d8114120bcccc668,
0x2bd6ad62b22a6a517551680a8154a532554c8001c4c510020b1e719a000f277bc6719c,
0x7d4b1868793be939c1728a3546249b132557c516802a94ddf3a3400156522aa2e64c655,
0x903e1d31a1393e4944071e89b2773a753678374ce6efe1b259cac3b602868002c4606862,
0x2d182f8034721d188ec044f9a925de8d400749c5a06000d164bbd0a01e5058f1a168c1,
0xc05e7018004c570ea2b145226c002c55cf23418c00062ac6232620009f3524a303d4455,
0x7038cac001725f181857aa192ea0c00177a1228008a6c42320ac5148a3d14ea3accdad60,
0x4b9140068793bd74fc8a670ab188c8d2581d1349e531aa3114ac2e15515f06c0c0600116,
0x2b001f91422c604f2c1a1888a008e0d2472c0e89c4d2794c6a8c0ba39162ce074914002e,
0xb5d90452f2b1d40025cbcc2c656360017e62310009c4b5392c00b3569f8c400683359692,
0x201cb0dba9b0ad6440002d9651295ac880004bc4563b83e4fc004421d3c963a3e6ea6c,
0x87e507e00b2dd5ca6b0009d55249649ce09d374dc6c8005120e97b6a2c8d7811f9d5483f,
0x5b2e50a7400094e53987e50e40098ae18aeb370009e4d48a6c7f147e9c4d65698094e539,
0x214487a759c99d009d2215e803d0039cc93f400015c6231000d0e36fa61ce649f9d400c4,
0x4dbf5a8e687cd5aed6bfd70ba750013c9a464898800f81e8f400c13113c9a832592c0068,
0x69a5486003aac086815310c00d569a48ea003abaa6b063b35a675c1285cbb7e2e8023e91,
0x3f976023c86571ac5c21a521ee621801af7fbf19c86c056b6cea430013886db6520560d5,
0x7cdbdca43279361c914dbf4e27299de444679cdaf28539bc3c6cd7593190443002bd6b8e,
0x2110c00e321c7934906fce610430034a76428e8f5186491cb1ba1d139125314c622cdb8d,
0x4842272df29800851225b8da5222700208f47945496002590e08f4c9c5e2a27923ca252a,
0x343d0a64b89c5e24f813e6a581b949505a9aaa500bd390e183029c293e4c36a27001c69a,
0x79c9a52ed0ecb3195011e368d8f236612252003e1e5120d87a532c1688e8b5473948004e,
0x60e409f0e294109710893d0361e94c562e2d7c3be819c2324515986b13800e9913d0a48c,
0x25c4224f40d87a53248ac5c1cf807d0dd852a01898242c9d38ce00168ba3a52004689cae,
0x3117e21149ce584b3005158d674001d08643003ca21120d87a5252a01898253211080104,
0x87135229b1fc9d55147e9c4e530359587a000ec925874a00b4a51d8951276e78f0fc7e00,
0x13c9a914dbf4e272984ccd6222b1fac66871be5188b324b0883f003e0843d3f2b9824f,
0x96374898c45e35f26dc75bcba7f72c04790cae170853abd35cd97e1e001a8e6bfc3dae42,
0xaf84001301285a6f641405800e370a30840093ca555140d8fd5eb5609a1c73b8ea30c923,
0x9b8d8200012e5e61332b3fcd778243e5b3767285400162b1ac900a9cb66f625998502015,
0x884519a914daaa5074a815ce1408f232771d6ee331b8f5914421820ace4906b2b592e42b,
0xecb31842c6ab98390a863c9e4d3144164911f040003c0ec92584257307207e27c389a3f,
0x82c4df9958809cab2c03160c615002e820bb5c3150c1000138ce431e841e88e79c9a52dd,
0x298f001315d85478682985400ae60859208974c75fd3312ce728a5908f000fc22c402c00,
0x1a018003c573042c4f48225d31a7f4cc9a259ca45365f1ec504e7aa805800fd390f40068,
0x2528d1eeacc1ee6ad60a801f910318608ac10800021000a85a0b13cabf220272acb00c63,
0x890ba8a2a934a43a54924b2809a9703c2a5e9cdb4c0da30a702a00573068eef233b73954,
0x9b848006871a6920df9cbe1e5121751454e794b683a16004162795ba469f0105d12de910,
0x954c9b5551848011aaa28dd59820849ac8ab0c84530fb735e6e2b09002bd5b14db85612,
0xe0a2d612003e1e4ef884485d451539e521d924b28046093a6355326d551a4a0900134e5,
0x74c69f2f373c9a524da23b43b249651c160f8a5088c52892451b217143cf333115b43381,
0x124e43331ca2964206001342c914d97c320090e482c005d1b82cae60c81e812a7a41128e,
0x32dd69000844d20e303001f91031860200003462333b0a848209044b8dd31a7f4cd834f,
0x2cd759ccd4f854003207d1c24001303a480e003d9fd2f08000020201812070785017138b,
0x76e14fa7c0ab805c2acc9cc315d2cda4602f5605400ce66aa430006f0c62c2e15664e769,
0x11282c61982bbf3811c00d4716508801cae9b38640146cd4624012924ac3b279482e8f88,
0x138004c0e921301e15000544c0e920c81e125e2fa9d9a1dbe0f5414e1e2613368b41425a,
0x18100d86c1b605f3268b41402f003399a9f178004e9c3296a61641ccdc5628003c4b759,
0x18af5de289489c549ccc994b53078124737e1400064319249c3a310011ce7394e1946000,
0x174bb324991cb1dabda43bde020cdcc338393bdfa16ea9acd9ac665788000e38b0b86169,
0x4e08040000ec925832079257b49a73be5c07ce28ebaeacc28660d63bcd4600093ca5c02a,
0x8d4628d19198803a30925a46447052f6f6380a8024e20281ce49691901d7aef78d644000,
0x15d90420088d25bee19ccbada1c9b8865f331d284400080040d09a483f1eb108a3c82a55,
0x15d903400ad06853630d002602509cdec82b1800335188c8cc40f28855a4aa19804e6e1c,
0x84c601c2a17535e8f3cc868001d924b0640fa703a3421a3551c3117955834a19804e6e1c,
0x6a370472b7ec41a0006998f79a445eca1983d1e51089272ac6f9b84c34000d49e52ab,
0x88bd026007a869309a7bcd1eca19824c38cc88bca2112ab1be6e13098024504134b1c21c,
0x193857b5477bc441590407000f47944a962e0e0022f117a068001348231ef340e3d9988b,
0xf49eae0c0bdf026000d34934901e461bf397ac66db66b10cf2f1a728729a1d16c92594b,
0x11870012794830377cab85c2a000a84c391b3448a08f77d4d2316850cc04ae54c386581d,
0x1000178be1b4ddf51d15878011b8f48a08f77d4d2311db4286602572a61ce150e8b65942,
0x40027159044d2b0a19805c10007bcd1eca1980817cfa8c5a04ae5b224c3c21000c9dc8b,
0x77b95f156b2d89e41fa04f05a528d512cf4973821e3554e82e5007aea866009125f2c836,
0x7cc69ed2fb1888100048225ed2f0baf9dcde94239ba1f003a5f31ab18882e007a8c978be,
0xab3bc10000fbd464125e2f846ef7c559e5490d94a99457384801140d07c64085f2692ce9,
0x8d3d5f9100815631464b0a010000404112967abf221140882000080784a27117a8c9e4bc,
0x508801e215f445f5188ebd0971018456acf504000264071c441e000404c80e389c472b93,
0x8004112967ae55f9100884801117a12de7128a86e302e156641e000ec925808803de68f6,
0x15575394950cc01a24be5906c070046a9ae96f2f834008004112967abf2211408844000f,
0x5f3bdf01f748640f1d95d104ee715556920b0380212ab8c0b855450f801d2198ed100e27,
0x2580e32c437a57853ec25561f8c3b4f919153e0312f19d4694229728c9a76b881c00bc,
0x1566416000d0380ef69788ac6f95f0c9bd2b84aad351876c645433a8d2a5ca3269dae207,
0x7a06848158c1a5f4de5f06000f5058680ef79a286602496c602a07003d1e6f28906e302e,
0x89a59ea0bcabf220558c51850070004822070c22521917b4bc2ebe03801ef347b286608b,
0xae968b69c040000202018120707850140d86c1e1db184178224f290384dc60fc9c6a0010,
0x4bc2e96040641000980941964b9df06e0c00628678c8e4318f020780328a59082c0132,
0x482e6216269213608002bd6b730649c6f379c4f83b24be0b2240906c529214051aafa09,
0x49a602a0e94079ba09001a23d0508c8236f874c6a3a087b286609612ce432e5b20c6ca0f,
0x100c090383c280a06c360db02f03c01ef348dc11eca1983ea311d12da1d3647284e441c,
0x82846360844bda5e17008000202018120707850140d86c1e1db1841781c12f5040200001,
0x202018120707850140d86c1e1db18403824d11e
]

private def chunks_2 : List Nat := List.flatten [ch_2_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 3 9 511 31 289 49 0x5de0000000000002c00000000000058000000000000000000000000000000000000000000000000000000000000000000000000000000400010c001000000094000000000000000000000000000080000010020000002000010000000000000000000001000002033003401110830404e00000000000000000000000000000000000000000010000010000000000000000000000000000000000034008800218090000000000000000000000000000000000000011000010000000110000000110010000000011010010000000100010000010000862004224002081000000000084400000000000104000000000000808438600000000000808000000d2834a0000000002006062c620000000010001012450810066404481890000000020cccc4444400000000004444444440000020000cccccc444010000056266ecc000001000000008208208a082601113777740024060120704000100200008008000000189988bb998980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008208a48a08802a1212223220111001023002002000000131310130000101000000000000001010001003231001212743032353020030213001000030010200000000c1c00003f2ff771b5889f9b00cf
      ((0, Nat.shiftLeft 1 130) :: (0, Nat.shiftLeft 1 136) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0xb241870529cc0077a280b1d20b67200194635cd86c2d9c4003a594635cd7521b63c2e6d8f25c670,
0xa43b6fdc87a5ed5c0ff426075b82f6d1967c0106be720ae1d54673550f5549d4844089d0007380e,
0x9061c14a77001543d551876200240592676002729cc2b5521d3d5519cc007521102275001b65c5fd,
0x6d1967c0106be755498d3e5065ba77550f55461a8742b791e90edec5c208031c59da78001ce03830,
0x2509376e4a04e7a000296fdc89e02f9e570426087f010099f763e0b0849476e78001ec7b43b9e400,
0x7383002a419ec009ee083fc1d5ba468843073951550f5074005c0937a24608e7b000260a9c809800,
0x1f77c0269f0006598f6d1b8751e75c552099ad82c94769db085af0742f821707b67a885513d554,
0x750266b5715498d82d06251da76e7708554074f50bd51822215c27a7b41d0027c63e7b751066367d,
0x5b9529da7379273001ec7b5710f2069fc000982f81a085c5707b27e000100c9bf9e8006598f6d1b8,
0x6be765c109822779cdbe03273001ec9fdb45c42681a760027e6d27f5c038822069c40c71d713e675,
0x7342e86d94398f96316e8462020e7800152634f53e5515ba209d0009c191632749e1c271a7d0767a,
0x7e80000260e1b40e0003d505448da9fc00736110b98c86ce66527e0008321e209f4009dc8455274,
0x551ce0c00e9055a07e5782e56108e53e11436280002066e4296fd7d605db9d60e548089fe0b551ce,
0x9de78552066e4296fdc85f5819d60e54a743d505218da10d19459492b0624e277002809f61154a7f,
0x81c29722719dc00398f96316e9dd71819b90a43b6fd7d605e9041af8388386a1d0ae77001b66e280,
0xba76002779e5c69da76001709ddc1719fc0a5c80302f7c2770027c0e2776518d7361b0b9b65c606,
0x37c3d7bdf60890b000e842cdf37c00255db2501f738f65527f254009d991398f26518d735716da1b,
0x2c8a8ea560ba57601d38d164080000e452769ef000f53e1547383177a1c0e5da9315a04a5783656,
0x33a624e9f60014b4d94a390e4000e537cdf001da76c2777981872416f55401420415fe0120d04643,
0x661d52f4300049d2033d46438ab8f90c5d8ab0010e5d9932a5e1438003387f4450d2a27700261,
0x5715d44cd3000d31a51c34c009aa6b9b1334dd4434d33000ab4310e4bcd31a51c51800354774710e,
0x2a11c96e5d97cd398468002674a946470004c8651a1339a0ab430d34bd241dcf4410a98b57680559,
0x5655c575131a400988683925d96d2e48c571d076134f340d072a16656dd7811791a000194683cd03,
0x2ad0c1444d3a8446ac694bd241dcf4410a98b576805595715d44c69000693d1041e9678b6155da01,
0x2e431a4008901590c0b8e8681a47796e5d97cd3515f61a00047d269dc77000e49765b99d1f4992e,
0x2ca335258a675d39416801000591d361d7c5260d8498a674690b86809c3073a4d01004001d28e81e,
0x5916877a5009c3d0000f7f80412c8a5e83d8c60d0781190c04002564e25755404778270c1d29302e,
0x115473a1c0c40400105011bd5fc3d12d7a8c5d30c5de8bd64010009593895d5591cb25258a675d3,
0x6d1b8751715498d2560b0982a705c66fdc80ec2f7f1709e5ea6441042d51886275b8f67bc2037ca7,
0xe9398bc0f40096a67972699765f08262985234cc200013c47df6080006b12d946529ce766598f,
0x63c5839906661af041f00bdee03cc880077000686343d6320d2417d418ba2f1b91a40069dca62068,
0x6e5a15c4c86d869000771a18d63ce66307a418522421c82431609bb1dc00620ba6e47a001c30118d,
0x383a1dc681f58d659061e869001c37dd961dc0007c7782c6970c046359b160e64198c661af8357d,
0x6eca9001882cdb96eda15c5b60c56e0367d9041e9209123e0e1dc000a5bf7206976827872410e5b8,
0xc4268720b2541f769061f477000e63e58c1dd062a5da2c5ad824265f5bb1dc0014890872090c582,
0x54869709c61ddc30118d66ce69f1986bc109e9c77b80c1a4001dda762185724770018d1dd9663db4,
0x84a265f56e684d30004f156262cc000e9ef6e0ab0018d669cd2a4006bc109e9c77b80c1dc00739d1,
0x930b25258a332380a00084a13084df0021b34c52240b38324b050d3001da76c212acb392a430500b,
0x800c816906315d20b8d3548f541428148ab76804000b392e4302c8a89a565ba576857d37c1489028,
0x6e5bb684336fd716d80f0a00070c0466ca9398f96458c661af1de7c7c1f7718336fdc89e42f7b80f,
0x5498d3d505449063d8da3d0001f452768e4001825f60934c00709c60a1886097d616097258c2ac00,
0xb89086cdf650f95ba20544f53ecaa55e3795d77958ab000e63c9ae635945c5b686c2e4100063dd4,
0x634e90f49582c3d001a71a1880a5c6725851a00041191630ab34e796e5a10a1c52107e2ddb676a74,
0xbdbe720aa0a5c68dc365dd848293455cab0018d651cd86c2e410000f504399cd6343d0018f75152,
0x685716d9ec5c1043e56e2ad529d08441a7f2ac007367e0ba7d86d09390842adaf88198546083d4fb,
0x1a03d6458c34cab3d19b6598f6e1d4681525c4f56f5518856e3fd707b679718820767b010006e5bb,
0xf40058d71709e62ddda226442bdab8241a7395421274080000767b074004c539082519486955004,
0x9e5bf721700e1c15e86979deb03c3d8202f2ac000400c820690008d03d16820ac9c8450ae1d8c151,
0x719610a6792adbf722075e8690be726d1eb0ac8d87516544ac1163008000098386d1ed0f10b00029,
0x6fc105e9eb2340f6d87e4596074d547382c069da8707d080005b95f081b9609756adad7919842dc1,
0x7080d2ac003e5140807a621c26e5a158c200010645420685825d5ab6b6097919842dc1719b35e029,
0x546215b8ff585c79248a43000620822f1a07b60b5c5706f4ff5ba21544f5551ce0c41f76a1c90439,
0x1a06cd750cdbf79c1044c00431ce0c61c1f5da07e0b8350b7041a6ae4c584af3fc7d001540fcf5,
0x7ad054200f01caa5de088802f9c8c05442b8c07d001526342066d9663db46e0ab4191544d711f420,
0x6ad998241a7647d001b940988609756adad5ba0f7919842dc171825584299e5bf7221b1a4430ddb6,
0x40376d9eb03c7d0007d58d71709c56d8292e9bf5850410d093e5154203f2ddda57d605de44770af,
0x6c1ae6219b680ab0019163020735d1752115518f1f5a1621825d5ab6b60f6610b718256cc296fe1b,
0x5817774cba0007d2ae70620822ddb93b19b659b45c1616f9c571dbd0bdea03c7d001632e9c22dc00,
0x4c578615c11f4003bd826b524718260e1b480c3c4c4000a5f90ec3c6e124001c27ac296fc6947000,
0xc9449240b0fa2210007845524557a12c8a8f5390003f11dce510006b1fb58c327f5390007d6d588,
0x43c8a5180066ca9398f9419986bd4403e497b95f0bdb46c43c514007e53966ca9398f94198c661af,
0x3c98d10d8c844f400139515ac58dfd51a49035ce5503f3d2060983c6d1390015f4098f7515263515,
0x5190492506035ce0fd39001b55e1be705c571d390a5f95143b6d9ac58d469240d739540fcf441918,
0x3d13966ca9398f941991511456c5a142dc15e0f40016157e49514006b1619c170715c7645639e5fd,
0x752110b4438a21b420220dcaa581779120a6a4270e95763a2f95d195346356400454ba235164e400,
0x87027768585694d570005655474552455142357a32516581d80b62808a4409c3a8715900139549cd,
0x63a2f95d4d170633c4ae0008d10d7a84552450bb570f52e9513ae2763a5009dde7889657000551ce,
0x30d7754a3d4548a0f800564ae1055c45552735d17502d5522886d08088372a9605de44829a909d57,
0x491c6098386d2030f0ae0019142de479dc60a6796fdc803db67b82f2b83e02e221044001d1945a11,
0x87e4214955530c3000270e61c564006b19b2a598511ab6bdb1684f91dd757acae6443e7050b3c400,
0x7440d6d952636077f43b4542f6d0292357a7e5166456e6590b464c354062565da07e0b639df544b2,
0xfdce7440d6d952565da455394508d568c645a575414c1895c001be705c571d63518ff925440fdce,
0x7455442177581a9665d90c03181e280b55d0008d10d7a45919845df58152639d382d547381f57400,
0x420aa1154e5d80076a44575f90edb603daf8202f794229c967001915b9e4089de8695157515549cd,
0x5700003daf8203d0bc3d001f90edb66e20203e085d88d45919114ac5397600115549cd7442e5521b,
0x6d94c03daf55c1a8483d002298bcaa57400234435e9198443d6d952565395503d001da59d5d5724c,
0x1a5766456e791e79e55c09c3d45552735d1751540fd0890577581a963999465507646307d5d14839,
0x883d00115549cd745d40b5548a21b420222a8375dd609120a6a4270e55763a2f95d195346346400,
0x6e5750f598511af1dc0f6d9ee0ec2f7e5e5646794648d10d7a12d168456054939761540b5598a244,
0x698c8255c001b8659b77cd755100058d463fc3d63dd482d524e5547381f76827565b69040d0f400,
0x16525dac681e9608606b591932030e15d00175225b76f5a0644307796557de987244148226ad1e,
0x2b00081e0803d670011c5103b565da07d5c0115d778a20c1b46f5964a58c63e0d2401a6ad356095c,
0x63178011696b1826adad824b97681a57000724ff66d5c23516581d5319670bdb46594e2b2038083b,
0x279700111361000551ce2b17666d5c2b000729a55a5760015c645966d2792797001113570004a5b7,
0x5e0045a49e6d1ac6ce1e609856adad12cb90f14e9316d2ca1d9402b655e93959062800645966d279,
0xadab8d02209e44510002889777993001b77edf912d4e5b61a5955d6b0b96b58264000611296dd8f,
0x511c95d8ac0019b628ff4e51c5103b64191659b47a42f81e0812d9301175225138fd6e0ba1a87564,
0x8349476e46289b4658197ec19001ac68185628006a1c972d85510000a5bf7217a2b0ba74cf55448a,
0x3641074006296101169720196ddbd6457042dad7a05d4b53507419001854b5357f58c63d7d5fc32,
0x6b41d2bcb1641e764c04594a27781d0015f2264464c009e80c821900012d63c1d82d35431ce0c41f,
0x165778a26d1964a58c63e1e544f5551ce0c1fd609ab6b6092e5da069d5001b76f5a0645966d10b,
0x641d82ba0b78554738300341f90590000ba3d5165444089de100191659e776000609316b59142d31,
0x76190001152b1c27194466c193fc1d641d56b1826b50b19c386d19180c3c07400011754c52d7f58f,
0xc1f6001de8cc307482e7c0002bd4564c0d739d8019ec001cd8ac2e79c00609ad19c2a6fc041a575,
0x228097902b77a1a7c030748356501c921554d18774e385b5f0002526318f75254080cb0800073a1c,
0x92489019d8018000811e250e42420b849f67b1547c152735e70b99486c20001053d5518ca2e01649,
0x4c1892018001053d48a55642080002c5da0825194d1e95094390909560b849f695d57569053d48a,
0x4cdf0001cd86c2e7b0004f11f498ce4f0007612e1b49076000178904a942359d8000741d8f324000,
0x7f923159568f1b20c1de598060013360d566e9fe0001e071d2508004a92e508d6358002405411123,
0x6d1b803daf011ed019066510496a678a91e9a56e0d41876d3c761e4358741d8907c1031121350a48,
0x25194a543d0cb3d0006292d9456994804950f432cb5001856e59b2d5ad629b76f569645965c184,
0x4a199304db2295e770db000fb404db36c00018b566d986bc0f7b86f010f44959142e066c6795c006,
0x615b76f596411b496a67478d64f0741d92b1d5274813d33c0600075438750012b4bd4335d2b000cc,
0x4959142cb50010e614b512473010490010e0116b1cda04380058c496810e000063a5b03c96966cb5,
0x715c7018492d58a5a563010060019b3d0042d563615a12d4005ac6f6c1ee660f40000458cf46c1b1,
0x7c4e7560f4000b53512a4ba644ce63984b50014b4f9339926198cb5001615e1a06859b124006f9c1,
0x4a8801e4f33c16c619d04bc001c4589190e0025a99e5c9a65d97cb547d263d12e52cd03d00020079,
0x302578ee565dd7800204619ba6896c5780048d3696e5d50c009986c4be5b9765f98663992654f800,
0x12e5695e585565991499438001017a228ba12ceb910a70ea3112c001b855915ba00222544f53ed57,
0x720290cdc2719b442c3c645f53d2519498c2a5063e50e739d2551ba5e00701611549053d55187434,
0x1dc324d6065f57f37d0e438006c1a1661ab6bd821ddb14d57d5fcdf438730c9bf8000f6e8007b86f,
0x6d1695adc80f0296e991658f26e8006ddfb614327f5ba0019b6e9695adc86e4f20a5c6661ab6bd85,
0x97261de740002698d86e0f0dc9a00191611e940897778272624c4187b6509a88d840018a42c26,
0x7b40077a238a0270443173a4c9015402d053d5512c88a888059359d45147655ed0020f0943786ddc,
0x5643955229414f504642229f051e384e0d861d64861f50016d29dd3861877c0007b4609303909e24,
0x7d4007b4257d5de09dda9301a049ce8a554045053d6407c1512c80b229478899d0164d7b4001824c,
0x9088a51d38360d1592187c0007782776a4c069ce551053d5512ca1a045f09000b22a2251c056764d,
0x9d54414f5545f08740b90955811d3805647899d655140e40061d7a4d204001d38bd6480400045f0,
0x9419d348009765f2680034865185111840040a007d00f6d89a419d07a5dc549ed0ddf51824c56439,
0x8596a499723cced371622b51152a795bccd04a294e037591d38617c048005996c5a9005a8002e8ac,
0x49431853247e5d96c12002600489a96c12001b67cc0f2b40004861498801fe2c3cd7e048004b854,
0x6e012001844a651630d3824392798f6d1d4635524195c2e5ce76a4c551053d5512ca1e180d24d0ad,
0x3a419064006e5b765861001b0681ac60839001ba718296fdc85a5b0681b36b010608646ac120f03b,
0x34c0077a450c0a215a3c24c0024893840920012347d3334800175917a09e0012d81a5163dd463506,
0x301183ec8a4cc004d15a4195294d2c958c0960fb4225926499001053d58074e385b506001567f9b2,
0x5511d284d13e0e5504be4cc00414f51a88a4c133000994cd2154954414f5228990015a419524b0db,
0x56906548cc504c0304fe3acbe05c00330db34538330004cd52474d11a941300c13f8ee2f93300133,
0x1d81d076241e840c540d093598d39224a9094205c1e739d284e100b818252247aa3c025ff26533,
0x25093140249085314c0040cfa308940003007e462400092e459285307894435118f0a80242b79053,
0x3077a460914216648141113dcfd5c9587019c689b26189000157554f83d5103745b0005b241d2,
0x39493001053d4931a8a54d0e529e395e9747fc930011d4c1512ea3293c40638eb29e395e9747fc93,
0x2519c16dc056dda76e4608c13289e87a8935491d4846a34541460c02c0ee0180024d5447521284b0,
0x278e99c25a99cb4650d6972697b22a9749a5b8d29809205d263385382e10241ce7481c15e4b140f7,
0x299ea0102f6f96104800018490110e049ad0e5695adc80a5c271819615bd6e5b7185b46e0326bd70,
0xa5c2718174081266d886058a4d56171d7b04800290041248e71c170010266d8a6dc616f5b45c032,
0x4d453001a06859b070004099b05c045a5a06b188064001257b715bd6dc61681b403d700bdea05c00,
0x14d357206b04800125be715c75ec8e6e41766c17000126fdc8064531248e71412000045a41c62181,
0x16c00408f2065981e1af14c00629fd595de8a0307482e064002982681813001db928130489105c04,
0x250001408050c930006d1d0c43b4920025b54e5d7c56c1b1a23c1862440031c573dc900017d6320d,
0x5bca1000804b8c7310fd27800619893c099000942492a96e5d52173678e3379dd248004993a96e5d,
0x38d0a24c002019750d2e310a192c93400fd128de52c9300142079d28484e3b44a3094b3818b3ddaa,
0xf340ca8294002512a1d0f31b5e5110d25218b5cdd72840024c942492a1d1e5310ed110d2520e0,
0x13800138e729c74128c2749f10695884c4e0012e4f8998b0a7000a81e44e3e92e84d581d04a7c44e,
0x381dd29c0050d321b0935215e5cd5339dd660ca5000a51e4e724493002679a493284a51391f8516c,
0x3818b371aa3f56f294002966129e6424e6352df1678e062d538d9e30b9d20c093000945217338d9e,
0x6058d548f62560b0f10b0e1ea0305b8144e96e5d26893294945217338d9e379dd138002019750d4b,
0x1ddee1e1bf3200f8004e001be720291aca4709c64d4136d05366d966292d7f4610665163dd40c9af,
0x6d0825b8264b6519498f411d49520b3d95207dce5510c414120000413969071886b19b1bdae661af,
0x63dd495221548cb544f543d54739450344e000121384905dbe705c571c8e5ec1c6e56966db56f461,
0x1d0c4110ed11000370de38d0a24c00124176f9c571c8e5ec1c6e56966db56f46120a2a4b65165252,
0x24491000941109296e5d520a75cce350d5e54dd639d831100099e692849200092794935225d96d2a,
0x5594292c9200079264920025b9749a2454352e613818b67a6378dbc0c1d254c2e8d8910007939cf3,
0x4bc741b00050d2e1d0f340d92151cc84d5650a4b2640047e2c62c9252d2e5e44a400ed6485473213,
0x5084a000741294b710e062cfd78d560c1ce91554090f5909518742b025e51280024492264791b0f3,
0x52dc424ce062cdc3f5e35583073a45550243d6425461d0ac0979419000c4129cc400ed5585492e13,
0x66d8f750617f41963552605db0c9af3d89582c5b0f10b0e2057a80c112641b08065d431292e96e5d,
0x110004d419071ac6059b2a5ae3e57d6618c6bcbf83a1d20c190016b5a5be72029709c604db414d96,
0x3cc88001200029291c604c5304c0094419064000716b5a5c86e59b299b41844a0006b621c807169,
0x7395443105018001104a5fd351257b71c130001213804110194b59b04dbf721691bdae661af1ddee,
0x139c1715c70d57b2381c6e5b566d962096e6d1b86f52d944260ee5263d047520b061db950f65481f,
0x6f5525ba21544f5551ce0c01207e0b0982a721fc0bc12001da905597080d048000181204c0412417,
0x6000551129d08405c0056a575314d274633acfe220b017e4404c0066d966d1b84b6515c58f750ff,
0x9040a224886be353a04c0b97a8fc0a000136ae0906813001053d5125e88974e415901e1494c90d55,
0x5b95f896431540a0025194904950f939a5532d6e57d916327d79a115491405dce7d8307781831813,
0x6400819b158c130001c6d4126e5bb58d71709b60a5bf7200a4b51e131af169983999a651d2314fc,
0x551ce0c00d9041f06a0d078000a81366dac4b65158e5263dd47f65482d5232de1551ce0c40d07e41,
0xa80095d4c534622e11622c9f77a440902a0019b6b12d945639498f750ec7f6545498c0c9af32de1,
0x3d4ba55516530a30d40090a400902400154739d163552450c60a95a7683a2e21c541986ac7708de5,
0xd5527361120c4455d55830fb045605de1d6a599764307f5982fdaf124005314d1886a4204400105,
0x3ec83045605de1d6a5997644c7f432035af9041a04400660bf6bc4c0018195c8f556133d55712800,
0x58177301d90900058cec3fd756455f495f89465263254954cb0a824128351104954957735558460c,
0xa8000a82495c44090003d4ba54622104404582a0015255dcd8460c20d7d88a1710440085db4581f,
0x495f8945e57ba52630a9950f9954cb13024551d1549140a95a7683a08e1c0280095d4c5345c2ece8,
0x340071a0642cae644110000a5edbf71c29709c6065b40781342c38045ac6b9986adaf5d5911dc32,
0x7181342c19002519498c551ce74655634f130c0d708279040e225eb0340058c1d0455909db69040d,
0x4952d6459b661af1dc190a4277224122447739d27ad546688b2313b45514459803256873c1e001c2,
0x11c58768199042709000569da76c1e9502355252739254b59166c470664109c1e0025194c230000d,
0x74320006309d596e21c0e9ad82c3d2c18f394eb1089d7adbb5d42a001da0340d001254b51e6459b,
0x18c2a0d5143e4bb6b60b0f58e109df7acb264c0d0019b63cac1a60b58deb4917504835001c258c11,
0x780d9442347a5495e5503400551ce744249498c636544565595cf15314d30c6a61dbf7200d07c32,
0x7b9ef7902f0b4b38a2420881e001eb5d41c6e5715b9b616a1d90c550800008d2c954b295c2007800,
0xa5bf2342a001254b51e091d26459b661ab6bd9a065143e4770a5bf720c92281e544200a00f6d975,
0xa5bf228438458d3e4405d5b56e5bb5b9716da1a05dce87c3106017001eb47077660400016304516,
0x7a519498c546553c4c32e81763dd489d8d0c8ac0a5bf58c84738351001f768899042705c000a9c2,
0x720180a00f6d9755f5ee7bde437c2f0b4b306e2808a4291d5f42db103400714400817557c1c06000,
0x6c2d2ce4b86c1505c00035053d41795023949514952d478247499166d986adaf668193e4770a5bf,
0x6be570a1575f4df0600008e52549cd4952d4782466991661af3e4190a0296fdc85f40f6d8df7b9ef,
0x59c2f9c42d8a21b2a8200ae1d8c151078006adaf465b603c2000198669ab6bc3e0f41e0012d47998,
0x6be116604359d08300aa5381e001919e5e40618c0fcf18467530d63518433fd085b977581a96641e,
0x630f158c116e4296fdc85d41e044004941806000549cd74554078ae7e5256c43b6d98c58e0203dec,
0x6a637665d90c0c5905fc5405207c26188365321055c180019b4b65163dd454817000179525506251,
0x5482390e549548f95cdf55c0d002519498c41152735d1952113e5ec5508410d6e422205dd602a951,
0x3417045c2714400a5bf721752241c6d5b96ed915c5b60be790612d4782474998669af168f979d5f,
0x149da904270600003c286d9ee5d57d7bc2f0b5e437cb38a02206e4291d5f42db1060009525504400,
0x32e54064004952d47824749916619a6adaf064f90a5bf72018714405d489071b957d716d85a90cb3,
0x800044d716f5904c5c1078001d0750600049d204f4cf03400028ef4240d0652d0619b0280094652,
0x4b02a00154545523d424001cd828570880066d966d1b83592b1d818081883bd910781e0001c6f571,
0x8b404b83192c0c4000aa120501592d553d4f83195a768b84b02a0001f059da929553d4f8318b8,
0x7360a0881b054e792d9c241c455816000239501195c2a55e1207c1676a41929550c4fb2a8454a016,
0x9b53735c811991b0c4005916d4e02c0023874d6d0a8008113074d64088008a626874370b21c05824,
0x8e54228e8360964ec230015255c2395c11044004142a22a0461c2c52a18334964e02a0013f9be6e,
0x9aa6b0596e13c7b6ce4291e4c37c1b735d209d590522409431044233d4f8550b83192c044000a954,
0x3bd09645755f5824c5ab6b5c1718e4471e41b4291fa796fdc859cff0bc706d2723b42b195239865e,
0x60811001c2718166adad660263bdbb62020000163b0ab58c1600198609af0a016000d64ac2035588,
0x60000807a3bd09661ab1dc16608b1769eb070587499a3e4af64c16001b6044201e87e3bdb9661ab,
0x341e044163592b1d0186ed883bd91609754c5ab705c6471e40a5bf7200f1b6083b4700340006076,
0x19142dc61e864424ff6e5d05d5e4034000100a03651948199507d0280096a674951e972694f262,
0x9518d5483c80c38705c607464060006206b0716b6e59b2f1ad6dc5d644827a416000ef3b0ab2dc11,
0x7800071b95ac1d0019b06191659b46e113289de5c5653fc18001b74a651609ad9481963dd419db4,
0x44164241807575609ab6b5980341e705c647029191bf720ff1a5677402f7940d00038099b480c3c,
0x8003c7ede92b40f7718d549ed0ddf55746056554090f5415f08740b90955088ba4e48d360eb04400,
0x76a090a4640f01a738ff0915d878110001d609ab6b598079c17192994429191bf630ff1a609741f4,
0x6e0110019b659b419ca26b5de0e56b594ff060000459b6dd29945826adad6318f7501e19cb9719b4,
0x741d23e59a044000341162016070ec5ac0d000ef4241164418075826b50b71829190ff741e90ec3c,
0x7b82f6d03c045913d18c2a60e3e48321c4c888110010b7a5c6044fc25dde8a027270258641100058,
0x1c0d45011719418000fe77d77058005aca46fdc8071ac5ed9b1cd356c5ae5f58176d986adaf37c77,
0x42d913d018001264a8b5061c66450b060004b94b340230011a3cd03364200018c8388301e2207000,
0x6adaf1dc786fdc85ed35801f75f58103db637dee0bdb40725a99e5c9a65d268d208c18200201fdc6,
0x201972792e52d6f1658b6a828000201fd7252d8b689d656026001c67f4260c1d28a02e094006604c,
0x8a02d748723f5aa3659c39da2560280000c6f9c70bc088780c000250a5c80bdb48a02d748306d826,
0xa8005edbf0a5c204c2504c004d57d605db83a1320e1a5b80c7dc250a029721264a9480bd731c18b,
0x2f42c178d97a5000d0b69302b000ed3a89b0b0000a18b96d9e269aa9855b98dc4996660ac0081825,
0x9c809794090002b0b93652c2862d9e7115b561aa3dd6f0a0001fc800802e0013a521730ad4319420,
0x9025b0c4944a8721c10a3f45650c652f420024000b9434b850164463f431001c17c8380ac0002daf,
0x3d5053684321947525161f0080002b025fa7f038024000302f6d2008a03c0b5d20c1b6070280265d,
0x63165778134d57d605db8260e84c838696e0a82909dbf720097dc0c0227581dfa7f2275483073954,
0x4d408000126dc0c000954d419025ce0c01f6d9da7f559024005502444a1e288090001d0612d6b251,
0x7e0d16c1a4d4775d5e502400044ec3fc0866c174b5ac9458f751657798d0260b094296fc0c16d7b,
0x59c2f030001a6490383f7380c0019b05d2d6b00c9458c63dd45acff74165755de09dda28a1e091ce,
0x365e0038006a9dd939890440099d2a9a4721c10a3f44d328d25215662d736880e0015f5d40c7ade5,
0x465d96d2e1644d1190a0440052c2638197938110009403a5b975485cd9e044e050c65080bd0b183,
0x6d991836120782b80dfb93034869513e0f56395a95e560588b0440e9000b894140564b02c000b943,
0x4d57d8240b042080be280b5d20c1b60ede97ed9102c007de0059c2f6d2280f02d735d27a5520c01f,
0x1f78000c0a5c60790b6440e001bf7200f7b82f0b628030004b5ac0aa519498c0a4276fdc87680c,
0x6bc1e705c61dc400a5bf721e503c2f7b80c001de280983fc0b660716bdd21dc0e5d5eb7940c0cc0b,
0x50512024b3e9f15580e00175030ff3e56b281ac2a59a7492211c589040c001d0595e46b1b164598,
0x669af6da5a74a671ddee970df161da9a65d268d208c0e0cc2f7200e001b40f03a89194054b580d26,
0x1cd7485876a415640509222044000cdbf7202f7b87303e00040003fcf95aca0271ac6c5981cca9,
0x1434b84d15c4841c130001250d4b08d9e71158558fa3dc85048000b89452065384d44014f38812,
0x9064a0e959084058915416e22544f53ed57300aa95e565de2f04a5d96c130b8944a8653504645c12,
0x5e21d01c2484405000110b41b049ce5517801c0584552090f54161d0d24712d550880500058769db,
0x80005014000790b64407001bf721e903db6645ee0782b3d20371a519498c0147109dce74a4c55034,
0x40013000801fc793cc120025d96c130452a2007f1e4f304400134461210a04400739542117803c00,
0x35005001d203c0f0014352cd00500004d434b94b679c4561563e8f721413000122514f52065388e1,
0x769db9043a564215508416e2209151734f53ec2d06c1155cc08924a95caa959778bc130501225148,
0x741656b1b16606e6adaf1dcdf041b40f007705c60a5bf721e9644f480e5194805280736d9ee03c58,
0x6a1446200700029191c86a18872576018000040267da3698060280d020ef424090740b031355f40e,
0x19c65ac0701000005a301403691a562003000010099f68da60140470c06718075ac036958800800,
0x5ec010000168da601402010296fdca69d7b018000040500803011c272d6301000005a36980500c68,
0x168da60140200c040a5bf720065ad696a1c9
]

private def chunks_3 : List Nat := List.flatten [ch_3_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 548 85 0xa778000000000d6ff000000000005fe0000000000000000000000000000000002000000000000020000000000000000000000a00000000000043214482001025000001000000000000010000000000000013201100100430002000020000101001000000280000400200d4064420e10138000000000000000000000000000000000000000100080100000000000000000000000000000020600000d00200008702c00000000000000000000000000000000000000220000200002006200000000000a00202000220200202002002002222200600221880100900182040000000143410000000000054100000000004500151d58000000000030100000130acd28000000000400c0c89280000000020006028922028045008a031400000000258c9cbcc880000000901dd8c9cdec000000080189d9fc9cc00004000dd5151000000004300104b2588192286407ffffeff0000000072080480082280400006000c008bbfbbbbfbbbb8000000000000400000000000000000000000000000000000000800000200800000020000000000000000000000000000000100a009000040258a2921b00152525512017232602332000258100d33333261232020202222030300013003420002002c62102c2ce660247ef0107704260464004204647066500411320021ff7fbfdffadffe7f08b
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x5759d63e91a4dce0c9d05e6c700103619ce5e5d0751a63ed9d68df79b432b180034d1a58cce81ec5,
0x7244c049194a61f61c4560e5c7395d67579742910c8de7f2c80015a349194a4cd81d871149d97253,
0x4a55f7e18637dd073979b2400b1cd34111a4a55f7ed865759d73979685d086584a46930cac7001a9,
0x8515b0d1f87f08d0ca73a457660d58865a1b2c0057cdf7e2cc001795e958b2c006bdaa3f2ca0011a,
0x750ae699d8b3800619834961f26acd001735a956b22c7b25871144d7265c5759db2acb742cc43d27,
0x23605739d85e5a30d50ca597514273a2d5bb3c0055ab3ad156001fd8020457dfb0c99db35cea4579,
0x1857f600b39d057dfb5e59d73acdb3800574ad7edff9726d57d9f02844115a446a1f4658560c92,
0x57df87ec320d19da466ea26b424a9614163aceb30018660d2987d8726a00b44000fd7973a2f61ad0,
0x87d19469a4b3c926155881434a5a85142cf002b155ad1002ceb45ce68619acd87610feb38007f604,
0x43c9458699b1c00b3eccb49177f587b3c00574db7ded2002ce575f77edff9703257c0a110459b60a,
0x7f032a458660e4587c0eb24005c96b799e90b1e17bd69b199bb41d0b46cf5cd6ab2ec8b1eccb245e,
0x9ed860ce45b24006a5c91304d4a6cf001da9118303a1fb2c00b311a61c45389c9971a9b299d85034,
0x61ecc001735b1e67a42c785ef5a56a4011066ecfb2eccb491a43ec91355b5b60f9b0347f1750c9d1,
0x7edac57e0ab300045d5f7e1fb3819d4352456d9f9ead3001e95a6cb6a6cf88847b3c00b32d245dfd,
0x63a0994c9db3c00575f77edac57dc38298565527822b11658e8249d97859002ccb3c43262d3575f7,
0xb4ecf57df87ece06750d4915b67e7a164007f50a6159556d279d67a369c967da9b29d58d60863eb1,
0x56c954829f59ec9002c916500419697a5ee67dff10c98576d31640066ecc785ee0b1e65a44312859,
0xc973a46b3001e97b84325586a7dd559d9f4827a56ecc00100419697a5ee67dff10c989e95d67517,
0x726965b4270756308ad1a5e5727d9f82d24682cf00186755ae265da7443483da16996d86984a4eb3,
0x59eb37842c798435b095b3ed3755da6bab3001948d5a97247c366d19d5886348b962d3000340da0f,
0x62217a5ab1558a9b50006b9da8d6d363dc571d1994cd081c1db300045cfe57df87ed9d496cc5a510,
0x57c957e2cc75583b4d19b51a9715c963c37736410f0408f61b686cc002448d40e63dc571e530b41d,
0x75583b4c306a6448d40e63dc794c2d07217a542e0c000715c963c370c1cd9066c0f0405d63d0c000,
0x492cb00030260457a65c5a59db2dae75524b3430001e17b82c799ea5a44344167b310a56e759e99f,
0x651199155603acb00241568d665600b300071e530b58885eb15596d2a60f558002604587e5c2699d,
0x916cb0002c0d9e6724439e95b4295f255f80d2960881d95ecd002cb785ee0b036799c95b1a9b318f,
0x61de69d29356c324295f7e03483e6e5b43d81ed1a2450b2c0060ecb6b99fb35e1261867a61f03812,
0x1eea7c980440f9aeb3002b30c2cb5a5e97b8980c000442cb755ae67dff746cd7859d6997575098,
0x26044045c946a6b829196a5850d00f83da0692965b5590881db45a15d45097616a168b588a899ecb,
0x5898f99d5a905900b5cd70c3e69285b54009ae0a0d00f692965641d6865386d8f9042d101cdb3400,
0xb2de10b036725a9b34902ced581585655275698f651569140eacc000d00f83e9609c220769a97653,
0xce6d9ee172e83b9658f0955aa686a0f42ba168500032ace6dacc0079a1f0b1e102acb0016cacd69,
0x7162263c33736411003c8f621686cd002856a5c5888310ce7b85d6d096d1a685b0ae96a140091031,
0x55ad47a98f6a5c9904377343c1023d885a1a1400a15eab35a9912350c43363e7b94d6d622d1a1400,
0x8d40e63d560c000715c963c37736411003c86e3d686d4000981100a4692a1069f5a585816857bc2c,
0xb1c59b259b0c15d7ddfb7fe5c57d9f7551360d67b2c435b2b374285785ee0b2d37a969466d46a644,
0x142725580083e6e5b43d81ed18bc50164007edff9715f67c4544d2b4692a59da01060aa7d6a11400,
0x26800429fd56d56acc005a5708bda15de18a14004a16aa7c417e0489103385c590aca981ed18bd75,
0x26a00491145a95ba7d562589a0009aacd5f7e0590ac3581e17088a9b462f62175142579c9a056e11,
0x885a1558006ba448d4337358f71da61003c8f5560002c0fde17bd861155d6752545987a15104a167,
0x73672102c9001c79058fb1c000b43c736b30023d885a19c80055acd6a6448d4337358f71c400f23d,
0x2d35a5927ba35115ae6751345967a7c41121f8b500055ac97bed3001c7b1d8f6ba35b34000b6b3,
0x8d5696b9a9725284ae221f0cc3756a616d16218d82658b542295c906820882963268007e20557ed5,
0x5d67456d0a57df803c3483e6ea596d142d1b50007409a755da6b89a00183269eab36d465186785ee,
0xcad6001697802a5c255b44a682422291f84895fb5c0045925b5110481695ddee25218a7c92b5800,
0x95c1d26dc5a5c25b5800799eab5ad74412859d75b52744895b57df84340f3803483e9f5b585a2693,
0x6b99f7fdd15759d685a6735d4b582c0fe1d88577441675d67456d0a57df80d20f9b96d0f607b4422,
0x5b6d162257292962580f87c96001e97b9861155d6752545ad8a7d6725120114001040f7e2d8001d5,
0x496d16225363c97a585016d5956acc2fdd42242c164590009703e1f25c0067dff575fd57df80d20f,
0xacdcd568403761e25800464964ac59575fb7fe5c57da02420a164007f55f7e1fb3803483d9d9b96d,
0x651867842c0d9ea725a92599f7fd5d676007f55f7e0e00d097b3d5aa58d608a55114004ae413302d,
0x480e726456a497001ae67da67458861a574662f2920906c590009ab5983115694412859d6a61459,
0xb580057c8d9cd5b429112e585a32cf000de7f1ab431675d6999e458b300081e960ac9a0018361a1f,
0x5a901445845ba93b20450009226850b5acf9f1754319d7de6d0cacf001a3b3d0c5d6cf001f89b834,
0x799e9b442c785ef5a6d0741d416497739a186620b3d191125c5759d4912257df80d0e083e89b3832,
0x41969781e57b99f7fd705759d3f6d7619cd739a60c0005c96b799e90b1e15a6c61640066c455c96b,
0x5096163989a7a5e07ec6000fc470f64700059d75a7e7403df856d5f42845002ae396af0c04516500,
0xaa1e9543f11509b62c87e1fc57d174291c56e742e039516c6114000d022a5ac800032a216e7f595,
0x1e8ae992a730db156ac60010041969781e57a5ee6b99f7fd705759d3f586739da69977735d404433,
0x5c4677f60863989962cf0017768618b380073a8869977685cd9d2210a9c72e0395156eb19fd3f195,
0x2d77f6d922559562ca5c6a7b64005095a15ad90019562542b5c00736742e159562ca1e878a9d07,
0xb180060d8664ace8cacf6c6a73d19a60600b3c00b3c409541b962d93f0c056558b285fa9d4219ecf,
0xd00fa5ac807657b18007e1fc57c3245d0a56e7a02407a7d67425105c2cf73ac669977685d40fe21,
0x675ff45d0a8ca5c56c909c0fc3becf5095a584d7a5e6f0e6c600195225fd5616eb3c0067dff676c6,
0x9761ad8466d9001e0795e97b811725a9b19d544d8361967a7c0fb61f87f1194595f0c97064ace,
0xb6496001d1b65e10b036799ea03ed87e1fc464070c9943ca7a49d2267d9d25a702cc274fe9758496,
0xb3e0f9ec347f032b3c00096cfa5d42586cf001ae6a5c97543678497046da000966b9a9725d50d9e1,
0x7f59550aa55842b83e97096db0002cb25eab240085ecf5b4a983edb0002cb26c7b240073617101c7,
0x83e7b0d1fc0cadb000272ae974fd61b700025d86045199163203ac97bc3373617b6c4071db1602c7,
0x101c7600257f6976556150acf002959c5614fd421c1e17bc976183304645b7400b6de10b2c70b6dc,
0xa5ec73f0d3680908465856c149becf0010a56edb67edd5b6dc785ef25d86046458c80e0cdcdb3e17,
0xb3d5f7e034b220fa59634fd4265470785ef25d86045c9916320740e0cdcd94e5785c400959f0b863,
0xb740074583b3d173f95f7e1fb0d20f6769658d42b6cc4a682778586465253c6cf001c594c1db6c00,
0xb22969556335942b780045cfe57df80d2c8a5963b6d3f508c418e9a858c260d0d7559f699cd9546d,
0x7e0e0b583483e9658edb4fd420947078595a689721011726860b8840019f69a7456d0a4355f7e034,
0x79a6c03df85d55f25896002cf68575b76de755838588456e6f9b02e726dc7841125c840010a4355f,
0x60c92739d546689699d43d8320f607a4d63655422580056c96786d9755d167da65d674258000b2dc,
0x699cd752740f60756d630890d4fd429546d210002590a4355f7e1fb382d60d00f0420f7999d87d6d,
0x22de19be700d9c90b896002c65a51059eda2109645d5f7e2d60d00f0420f79a1f5b583739d55d59f,
0x9c02c0d8277a9c95b6c7a5c2dacdcd85e2e1002e86e6f04e565893f508673d8006857568e1645986,
0x383309de185c117242eb3c006c5ac69159b180010408258f65a5ee111164a8f3a4c004658622de1,
0xb7c007861b0b2c70b440736dd00036045e104400b1a0aa995b9c16d5b9454fcb95d9618c62e9be97,
0x681ac69145a1971b7e6b0d2c8a581db6e5663d6256a6718c96001955095a63a0963dc7b6e799903e,
0x41ecf0011aa4e9f5a6cfa4c006857525a16b629f5a6dd1100a916c97be1a0ce7b0ba6f56d0fa99b1,
0xb3c00b3d0fa9841020f63d80056e70b71e17bc4402a458c8337344071e17b1c25a5d614fd422a0d3,
0xb3d5b9c2d24fd425b99570c840016258654a5c399be730b83b85ec70aad20010f841143cd95b495a,
0x7edff9703257d9f9b5d544d8359ecb045c96a496b1a93240f65a5e0795eea7d921100a024418c916,
0x3f102c7a4c0061994786350b0f600169781e57ba9f64844105166ae350b03fa149600084575f7,
0xb2c00910f6b25e17bc0a0cc3185e6db183b966545893f508631a90141d716809082ac6001ea55ac6,
0xa5c13959624fd421c067468960002c785ef028330c6179b43b951624fd4218c6a405075c5a02420a,
0x575f77edff9715f67d1359c96b19a9715c988acb7aac7b4d8622cd9786dd9beb31f1a18b8319c027,
0x45cfe57dfb676c661916494f1b2c00785eeb743703a17b194258e07098389bac6000631f945b1800,
0xb720f491229c426680d6122a512000b4d165a69f106cfb3c00675ab7ded2001f87ec4867516b3c00,
0x1f169039a185e2eb195f428487f2dc0c67b120007e048b18fc3594258e07098389bac60010a56cf2,
0xb2c00a5e95096c6001eab34483da35b4d92120006b9a9715c944e2259ecbb4acf619e17badd0deb3,
0xa89a031a11b88000983d9bae10010ab2ee00021685da104a32b7c00b19614fd4218d951a9fd40571,
0xbe079b83db900045cfe57dfb3c59d496e3002e057df8b860758c224fd4218d951a8fc404d619e55,
0x85c4800244b7c33b9000b89c56a6440cee457c414289a56edb7f0319ed6d0ba2f9bd75b88007e2db,
0x120001159b211d0121d5769ae1140060c961202c0fde17bd86a151046567b8ee2b91a97262204833,
0x21000b8d0a5853f5087021000785ef04a38046220ce245b57083e7b0c5fc1d9193658d9600922e75,
0x685445b47c83e7bb25168a97062c767e1fca6d5f160845765c9580958a754fd4256cad1d10fa4193,
0x9ee90001eab3635b4d92258006b9a9b49c5725d544d8f505881202c0d837799ea741cdb343ca4e21,
0x8e011a4c3391570511a15de208743fb24008927b5b693001d02582c0fdef875a15116d5c2440cc31,
0x7fe5c67dd544e900cac9799eab1c110a9cda4c3c1000a7ba1e03a930002d0a9ef0a8000b1e17bc0a,
0xb9800799ea046c971ee267da6955d18c81b8258f29141b9400756c7b88001003c8ca21686c9001f7,
0x2c509bed656d5f42ae90020f9ec347f032ba0008ca1d686e70019f69a55510a481d700ae0f4416d,
0x7551363d6d5062c51012725a15d6e78583f881779140e7a6e9041f857c0801d0a9e95bba400a7c9a,
0x10a31a6955180ba400b942c785efba2e61021d685445c16d442e6001c7ba5a6b99d15058fb9800,
0xb9da1049445c1108f56da420f7f27b0ae07b6c290898f5058895d9f8b03ca8ae958d42358c64363d,
0x752206984071d777558f9162c04ae7001d09103f5c21d511a1b9800736e6741da2583f0b1e17be1d,
0x2c60f5056d291105c18ba72ea0002c785ef0cee6b9d445c1109156d83c12044b18e2e9001a18743f,
0xbaede768968f4005d5105de1c885704f8a428609a8014bac00b7a7403df856d5f42ade001d15118f,
0x434f5b51203d40076acdbb0000b03f87693002935759d45ae38f6e9799ea0a9c7b899f956ea685a6,
0x19f699ff735d45759da4de67a82a956ec045c93d5095d6de45d5f7e00cb20f5002eb9d2de56d17,
0x29c97fe3495c0b574227e1fc57c1f45d0aa648f584f24fd424a0673d4007aac70a9cd1003c88520,
0x686163d5d544d945d5416218d826589788b9bd200b293785ef741d4876209cc405dc097a62c03812,
0x124434fc3bed4002e80d1f87f03357c328d2319c02a5762c45d0a028f29e9545488f2092823c00,
0x676ea089f857d17429223cae60008fb98339ee710c5f75759db50906811758d3f82cb05c57d4a2e6,
0x3d40067dff95d5d674a4089f84255f45d0a488f2bac000b1e17bd704416d22e0fb999f7fe579c55d,
0x651705b5ef0b0b48d6e88f40066c848f4f574544651416218d82653962e67aa35bad13b1d6d0aae8,
0x735d49d15b4290d57df80d60f9b96d4fae69542a7a83d81d634fd421b6ed0002229a09b980074544,
0x5b945bb800140a4b5a5557c2a45d0a4715b9d0b6516b4ac942654c67f6a25ba0f0aeee0023d5d5a6,
0x56e742d945ad16eac9fd50995bbc00bba078249a0f42b83c24b595f0151742a574715bb5e747f4b6,
0x82450292550aaf057d1742aef83d1c56e6c0acb6a894531ab450ab2bb8007e26e0d6f0001174291c,
0x69977735d4bb9ea0aa55bc53e5c0b47beee000a629209bc4000b2930fdef5c0334fa2387aee7698d,
0x3a17b715f58df8b593f5081d1c2573f99c2de0b5497d3d40045d0a470abb715b5140b2da6fb7000,
0x67dff5759d3f6ed426ee7454465170781ef5042c2d1e67a9cdbc58d82635956e8045c9acc4087a1c,
0x90255ba011726b31002e886dc58d174291c56cab9bd452d8ab0013f508631c0feb70003d500419ae,
0x56e6c0acb6a894531ab450ab2bbc001403d81eee001d1511945c1ef5042c2d1e67a9cdbc58d82635,
0xbc6550a9eabbaf057d17472ef2ac005c0b47bef2002f19542a0b5ea7bc3f5c221bbaf057d0abbe0f,
0x470000b03f7be210cd77441759d15b4295f7e2e69542a3563447000402ed424ab69977735d4bc93e,
0x62209baeeb001a6685d44711c0013e504d5189c7b7800471e67a82a956ecbc6e67e10957d7545ede,
0x56eeb001d16225395eeaba800699d162257292090901b8c91c000ab66edebadd16991c734ab0018d,
0x886345dd1c000a481e09092eb0b03f7be210cd77916eb001e67a82a71eec09a9603df857c0742a7a,
0x3f51666d1c2ac004f941ac53f5094e3b0ec0011c735d4ba9a1bae5595c2a0b5ea7bc9d81c3f0ccd0,
0x886241a8635dd01914677940e47000140227e27957d0ab2d5b035c99c42e470006b99f7fd5d674ab,
0x6e1e91577ba8007351c470002a56d83d4e001a15d5200b1e17bd1c81e0909a0f090a706d6d4fd42,
0x4802c785ef47033b2e09092ea752450fd778851c00050089f89e55f42acb56c0d7266c0bacb00024,
0xbc1000008041f8020000ce458d0120aa2cbac00886200fecb001ff95d5d676d445ae35394468575,
0x1a15d5200b1e17becb5dd1953aeb89012029c99715d0209a1401057d0a56e6f9b02e040007e26e,
0x241173f9632a93f23c007aac78d42aba11c0011c04144539195c1ef0b1e67aac78d411b242a73410,
0x785ef5dd6d0b9c904a248e03304644040005116d83d1c0b1e17bd7023e440ce7b9c4317dd5d676d4,
0x1886365811400116b03d4ec2ad067551366d882125363c10636099608b23da15d520b2e6c9bc2c,
0x21053ac945ad08f0000a0225c2695d6750cb508458eb245d0aad0f253c8f0013f508ae1a86340484,
0x9545090ae955116806aa908f0008f1125c6750c59ec627c9b9608f002b08b08f7fe555759d432d4,
0x2100034a340f1c723d3e1116b972195759d432d459c84b19614295f58df8826f02683583cbf031c9,
0x575f77edff0c95f2366d9cd5ba99b1681ac691145146a568cd3069a2ac00b8ee058d3f5088418cfc,
0x9f2f057c8d9cd5b4290f574b99594558867508ab00092268ab2ac00675a37de6d0c8f50017559c84,
0xc89259e7356d0a43ea6575ff681ac9666d450c92e6645157323c002aeb03b2eb334c181ea21409d,
0x5a48f001a15e5d0752cb5dc8f466450481187cf5431752adc794c2a8d0cd81c9db6df87f13e57c8d,
0x9cecb56d0a43d5d9b4b9516b42bab2451421aa59000593ed443d5d05e4ab0019b23dd15116b7a497,
0x6953a3e40042d1865a8a7f96f350003e555350ca33d1832800595b23e5e43e400ac0ec5117968575,
0x498dc001182053aa05371ed9142118000d4460c5591c23fd9646000350c53fd08659a8a0518001ad,
0xd4314bd00102420bd2bd3751ab6ae0af000dc3293a4f481350cf32800ad8caae0ca000e3370fa,
0x2709e6290b84a8d69484000644613037000adab833d91314642f546855a53500055543599b27c8cf,
0xb189a68575212cb9cd5d7fd5b9b50fa98b9681ac515145c46a50a645882683e54958ca2bcd437133,
0x5ade925d6923c000cc8f6a6d2715c98890c384120451687cde7e1fc57c8d0ca59b418359c92751ce,
0x63d77431759bd5b270d44fc6a444677963403884002b2ad14553ce73500050954ac8e7ad14527000,
0x64d95410dc0011184593270000b1e17bc847608fac0ec5122462179685d0049c994ecbba0f56a42e,
0x74e33e8e300111a3082460001e173a1ad569c2299cfa0009c840785cd5f7e286b58222fe6738c00,
0x50a203d4117243c71d0c18d75370e30ba0f9b03456d181e173b54840026f56d181e173b543403e96,
0x38c006810d574ad7ee5c9b55f6928b1411922c8e9cce300084799ea5aeb03b14435179685d07513f,
0x57cc47eed699d5d142043f9190c890a24452400038e1057dfbb595d142d4811190ca896344582c90,
0x4317538d90370e3002d50d00f83e96b201d954e356c659ce6f02e9a241fd575fb9708d2391938c00,
0x2b41a9e65aeb03b2b23e8004fc6a5cde67a96bac0ec51179685d075220858f504478725770f1c7,
0xb515d588c995118001ce5116b23de67842c59000684e73d62053d0c5ade6b14bcb515d588c995118,
0x1008971d656c9174695d2e5f79b4325940058cc481db20010441cbc594003e9454613e5ade6b14bc,
0x460d45ad8359de67602c7be1d1016571d457c90141cae460006428c30961a5df2002b03b0d435000,
0x8d259001e67a42c785ef874672b84071dd88918f0480e726346a5f20016b60de67602c7bcae59400,
0x99def8765971c4099c000b0707a8fe3715d7edffa315f6815b70e6c5ba67000672b9e57622463c0e,
0x5b87202c2c1c1eab543c03ec8a6a55311a0829f2001c794c6d621d89b800405072f1657c811725a9,
0x7f5a07fd5d9c4000440f72696b200b07657a69a0241c3240002f1f2a30117255b309a99b26f965ef,
0x24000ac0ec9b9907c91156cc29b26f5b872b5434241e60b21d102713120708821956a368090001c3,
0x9708d23919240002418359d65761111b47a71d5b309909b16eb56710d15f311fba695d24a04a2432,
0xad8cfae0bd001912f481a3681571c274dad20400334c1a88cd001184fce399c90452d456d5d7ee73,
0x691455c4cd8d1a9379c99902b83cca2bc812f5336289e33cf942e8a7f96f2040084a157116f33c00,
0x89f84890f2355b9cc9e002d4575627ddfb972549583257c449b5160e8922349a9cd5ba990f451ac,
0x7241e08e992bc0043d1a5856ea660d9c42b63a09085f87f08d0ca892bc006c5a07fe555741b82563,
0x1651e89e2bd5b43d1157d632c9fb5cc9a57492a24290ca63278009ce6c9bcaf57d637e2092680c,
0x75220858f55dd0c5d490508d45ad8359de67602c785ef0ce1d101c72049e514bc3011a57cbfb5881,
0x789be5ade60b1e17cd860c0000c0105c881165a65e5d4040005116416459000ab66c8459179685d0,
0x4000004026e9bd0c1c07ac815c1e07bd690b1ea79d920c00078969795ee649867d5f30b08100172,
0x5c1927be55675411003c0b4fd87ae8636093742758d0f5869e178217f10107c5697481002abab010,
0x620ea1225d1f16249490002352599427800441136499f5065762090002e29559f210004190067dff,
0x24106401ae67d70649ef956350b5cd04481724810019b2102a2416dba09e6b9a9b49c57258f39141,
0x8d4fd62c11726f263609ba16d426f12425d074567f1073f0db2bc005890d586a10841f7f0900005f,
0x4417062e9c32800bc8b4115e14408b0267a02400736e85b509b96f12f400419006b99f7fd9267541,
0x11725a93299463dc70aac9734ca00141620ca44d1c5b4ca0019f7fe57674bd025162c4a483d6d,
0x4acef33c00585635890a2bc004f132204af66cca279ae6a6d2715c944d8fb5141589889765e09081,
0x4bce3000cc218d6469044e5363c4744947400209978af4bc7033ccc21aa94e5af38c00b50ad45107,
0xb349e0a9cd6b9a9b49c57251363d6d83d419ed881207cb4d165c18b1d9fca6ce30925d1d2d433d62,
0xbc6554610b330863591a4113958daaaa4810027f80d0b42c0037190460005b9735f52142c0066cca,
0x2929c47000400fdbc8e30008138d06401ae67dff6499d50635900fd62c11726f2635cd826e85b509,
0xa512858e09208a6885412215d0012f4c8b21e8ae4610fa511a3c95b00110425705dcb187062504a1,
0x5900046203a097a5f907451286c8c258482a5122a7a211596206a5e57c0056c5f4e53c461f95e97e,
0x22def5758a29a586b52f4c867462035cd7d4a0810015f4f164159ad00141b78888758a001073f0db,
0x3b400205d56b99f7fdda7459d045c9699cd7502a71e5538d9b6851c5b57583e6c0d0b17f116bc8b4,
0x20e0720c006846247131441195b60f2c462001705de1c4c4002d0888751c001334c2c44c53451ced,
0x139534e74c40043d0a450f336d4d3cc00240a0470002c4839dc327f00fb229696c902808300050,
0x68cc79f57520d313cd1c0d00fa5883001fca3d6435d14434db4700058d1c96c227f28f3cd6435cf3,
0x62d3b6b90644d886a5c95b69b5850d58a5d978243cc00755ae769d14ec11725a67342a71c62400e3,
0x4713b2798f71ee80a883001ae6a5c5726e24818f045a1b4c60979623f10d3bd5252c7e470005c192,
0x18209979635890a45cf23594b180004e13b3cee87689e470000a9c7b88623cc0020cf3401106216d,
0x7158f4802a735a14d0864e54a3a9470013c52cea4d000401105b51c6b9a9715c9756e20458863ed3,
0xae2b0b0aba3b2c33b6bbaf083181474e13b4c592755a67347a4dabd4dd513a460001ae419d5b89a9,
0xa51a458db2824fe29d4a0008363c9e71ee80a8f3001d5745a6734f320c005c1697808100081ab6ae,
0x7527d52d2f4c95b19d18a0a035e97e4a14b001615290d4515f36d3c52c0017d394f1187e57a5fa11,
0x46d31f04c784600011c3ce35046e80d1c97f02a71ee22119f2c5ff4659d2d1e17bd86745a15d5a6,
0x19d1852c8635a3e548006e5d65cd4b00010ad6c0adec118081401105b56783e9552dae6a5c9756e2,
0xab534ab9188954b628001f1e17bd860494162152122ad51d34ab9188954b5480066c48120004bd32,
0x7c0740012f4c870218cc8f9c0001beb498a4bd3252d1862800458cf2a5d9896176158461d046f800,
0x1f04c78552002ae551e86c54700152b4d70205e07bd418a80e629c051ed2458767f0744f1af390dd,
0xa9cd684119ec400f2221d2abab2d25494151d881207cb4e2a5c1e0049be218d63323e1d00059ecf,
0x71c84460ca4fc7a6dddd5f4f8000f817ddd32800278ca1f0006b90675513b89206a5c57258f5b60f,
0x55c006293f6fce56bddd6f8001e9b77757d6280026c9f96152002aeac0ec1f1d574483699cd51c2a,
0xb88842c5192d1e1618447455255c5fac6af6f9186ddd27757e11000569e86c5be001be46157508e5,
0x38cfd734ec1bda651e3d426f195486358ccacc408f8440019b3e0814416d59e0f3ce958d6e80a9c7,
0x67dff675093e2552f6f13f4bd00086358ccacc408f8f8002abab0444190067dff5c0817bd9dabab0,
0x67dff5c1ef674e33f5cd1bcbd1bc004f1af6edf67a16c3e00066c7c1f0008d541ba16d441135c1ef,
0x7bd867455b6285f73db77757e1bc001bc7c755d120d9f699cd5042a71e55460ca6292f1bc0041900,
0x6292f6fd316bc44001004411c5b4bd0006f205004416d83cf38d6e80d02a71ee2211182c5192d1e1,
0x72e421e17a514bd0014b6e5d673d7a1bc00110f81bead4ed382f48164aae756b032da671dcd3b118,
0x38c83002abad6c0ab53b4e0bdadec120592ab9d576ab8ac0cb699c7752c2ae8ecb0cedaed311bd18,
0x38ee832d6d32c00ab1473b0004c93c42d9893954128cb000831f192400ca001d5769d120da6734f5,
0x4662d2d1e1264cb000ca8d5413b13c32dd5745a6735d40a9cb9096c1e17a514cb0007c4199f7fd9d,
0x83ee80a9c7b89182c46f75119698b4785d161881000cb205004416d83cf38d6e80aae272e422c56c,
0x736e85b513699d11f2404614b7647c0002a71e414619f7fc6f7519d698e37447c2d000205004416d,
0x60d8f71d190a9cd2a6e8102e418000799ea18074110bd32c7c20cca64994205002584400235204b4,
0xac45fabdbe204004c93c17c7c0006f461cb8b57c6115a5907400060755da746e80a86271c6000186,
0x7459fba0347f1a6685757502a2c5c79b2554648b265528687420518629bf6bdb5774740007cab157,
0x1886c71c74000604ed9b1d0740018660d192a4810cee8b7dd00fc83002459101104a1f20400755da,
0xba1d0a41fca4edb6859b4e0bd001d5769d1ba0338d0621b1c72d00059e9520dd5769d1ba0331d234,
0xca3b1324f05c6bcddaa8cb0008635a30329af1d5f032800749596417d728ca0018f651192a6e9,
0x94c317ddfc0fd9d08a5767e2c38ccb68575a4e6c539191148b32c001bccf895876150464199934e3,
0x5b0ca0001202a32114e3002cba4c3c0bdc98b0120bc00794b42f53b8d14166c33039cd622e89edd0,
0x95d9f0bda138e388b03c898ca1bccf462253b1324f1876145c4685c000ca3b13c6bce03760d7a1ec,
0x464097a6285a83f1bd2861d735ea30024003bdb45f59884cca001cdba27b742440c5f77f03f67422,
0x6bc7a6fcca000094606f52dd68a1bf73cd3045c920904919aa024003b1324f1cb590ca5524f2c59f,
0x78d873cc008c4093ccec4f1af1e8ca7d1e361c0900118329d26dc829417d601bf445a7750853cc00,
0x4f1895900900188170330d42a7f244025759b0f8466e72a4090004522cf8000f33b13c6bc7a329f4,
0x622e87680900009755da745a667dcd750347f1a15d4330a8b1b2e6c955193cca622c6f961183b132,
0x4e46a1d5af7b074001e925e38170001d0cb024bd755da746e80a86271c090013b5059b025c794c2a,
0x9ec317f076465868b14162048aaeb5b02adadec1abab8b0abab0cedaed341d06f921980240021936,
0xb0aba4665db0cedaed3458d62429173c8d634d2b12000025ae6a5c5725d50498f17011742220cdcd,
0x46876002d433d624bc74001ae6a5c5725d50498f1722c504116222212033ab67bab8317f2b81d822,
0x9765767c741dc768b00e38de56842f0a4004c8af58d62a566942968601541dc00218d64d9391d477,
0x429fd5d8770006a19c7a2c9288157d1d800736e89edd076a440c4297ddfc0fcbd089414ed8866d9d,
0x460764d92f58ccb1ddd5744b167da1699d49555d1d800620771dc00466eb2c4cb0018d3e25e9b162,
0x58d64626825f97849cbd0011880e825e97e209281b0002f5d57446c71c62188005053b8d19b0a9c7,
0x4f1632bd6259295429173bc94550e3001d5744b167da15d5a675255b2e6c2995d22e581b1324f262
]

private def ch_4_1 : List Nat := [
0x42a0d4d9760a40038d181dd2f1a8674a111404ef1dc0058d621dd0ab50fc4d8ef2c46749c7700132,
0x480a4330d5fc91032189414ee3432d9b0a9c72f588634f897a6c9c19d1dc764c93c58d626bc7a,
0x67e551886c4c93c58d614291436c090015b5854a1880020d8660da972519048a987e170443388848,
0xae0702410ad6c0adec10a567a5448755ae745da2d1a15d5a6735d40d1fc0a86071ecb9f4b14ed19,
0x3049d94c44002ae3504800255988a45a12753d71110004351436c29000440b1e17bd70401105b60f,
0xa5613be9559d3e122ad66d9f112078242b799ea0442a9165529844001631102a7aa340acd5a8919,
0x2a1b1c71b000799ea045c90a9c79555f29062002078242b799ea0442a9165529860001324f164,
0xa891441cc1714c62a871469174e4b918800122ad66d9f180620aecb1b234a88c171e533549d46460,
0x46077abaad67e8280d7e5e92818000ae2c2aeac3aeced1dc00a4c6a18d071d8007aa340aecba4c6a,
0x46060001364bd61435142e8b10006720d732c078814a90011441d283bc830013e1812f1882a19dc7,
0x2a5362157ab8a0367c62001d5739ae68575699cd751da9f4330d5fc68c4418167a54b1188a90a9c7,
0x9a0704c22974620006a215362d0000cc350a9c74618f189ae6a5c988836045e117012188009113b,
0x1d00018ae89ecb4279566b9a9715c936520889a10c5fc5113559d83131eeb4a95038cf1d0b185e78,
0x7996c32c00ae2c2aeac33b6bcaf537544e92f4004510720cef19d934ad484bd9f58603a55675a14f,
0x1d062741d4ba0340cc2a71d1863ca94d92f2f4cbb8ac520a208f1a1188006b9a64ee3167c8280ec5,
0x69276200004d92f520bd67d855aa032a4001a8d32d1d04d92f0d1fc2f563b15855a9177e4db1d000,
0xa88744510720cc63bcc27152b2a571201632a877616037e59f11935859a11880045e0a2b1aa4e480,
0xa4c4400244889a91d0004510720d613bc75a552b59dae51244699cd0d1fc1104400062795ea0ae07,
0x740740cc759ed0f468ad0c5fc584b3784fc80295250ef63a0959d5449d444f98f651c56845b25871,
0x72440885a15116760c4c7ba950396185d0f09a0758c800002c0ade181d8758d1a16c00111732c078,
0x740745e8337367b0c5fc2002c0ac5b78607801630896246a5d135c907480001ea27acd5583c6a5c5,
0x7243c4fa723d84c074000d04a7f1e936d855aa002000020034129fc7982936c5b58600a556816c00,
0x11c5a735e57ba7ba84280c5fc5850d5881d279566b9a97258604a24074000ac3f81c229765b26c1d,
0x4c93c111362f41d4510720d613be955212b59d6867ca9795449882a735a60740016c807407414833,
0x121a15d5a6735d4ab66c9f4350a8377f1c77259b67da3bb084082453e08b29af1961ad0a00018062,
0x9d8315850d0a4ba4e4310029ba558c59c48ab59fa0a035e8310011441d613be9ba552b59dae5113e,
0xddcd6843c8b852001da27844002e80d1fc0a832b88315122e59e95584294e53c2083100175699d4,
0x2105a5869ba542059e455113e5d4f89b05a0010f0a4b04e53c2f5185b203168006b9a9725d5482e2,
0x9b27668c20584b143cb008000a6e9559d3e122ad66d9f21020916f122ca66b6580800063d3b66d9f,
0x812f4c8774602841c8318d6a7e6031199f859356841d001731e1f90a0000a031169ce68575699d4,
0xc400781ef5a42d71d4418da15de1c080004401d781ef0b1e67a852112e80d0117f1c90a9c70cae2,
0x3bc5a00203a1d6801e9f01c0068577886cb799ea045c90a86771c6330a16244464e4894686924e9a,
0x1d68462622580019d7198869001362f4620011a252a76a9394f089180004c8774600716c0044d2b,
0x725869559d8c916b629f16d61258621a4606c8aa58e078253c8589a0e01b750d706a79a78390e400,
0xa20c1180004b93e3d58359e8818000a86a02401a9785b001ce5113560d69795e97b99f7fc2a71c11,
0x67e6280d18258001dc6258695181394f0676c889468600007115a1616c602858b9748407ca04ee9e,
0x4c8630e4000e5a15dda675221b2de67a8117242a71c602592f4c8310c400586955a091b3969122ad,
0x78128621800045107169ae0c5e07bd690b02d71d444f9a15de1c0e5611229bab4a1210310012f,
0x68577b2cb30009651169795e91813c460287e4625b0ad001a15de20b2de67a8604e53c5e9187e496,
0x278000b03f8bcbd001a15decb258446b9d548096002e80d1f87f02a71c322583125800795ea5a544,
0xc4280c400259ce511355a5ee6189eba0347e1fc0a9c70c8ad0c496001d02f49eb35aeb4acf44d67,
0x2cc964bd320c4cb68577b2c446b9d54801d001ce511355a49e7b98632c00ba0347e1fc0a9c70c918,
0x6cd4825a240bdfc049c96b2ca0bc00619674669a104960011441c5a16800111ae755200c40083c1d,
0x9f03d2faee9852e2582f00224120120380a021c97a6ada589866d6382a666a8d40002b81d639860d,
0x882f0018659d19a5d6143d6381c9ab84412f8004ed2e4d096001361897a9882f3518659d19a5cb1,
0x94be2f8000f1c763c250bc755ce622599b2f93e891880480a021c91149a0b871464fcbb9629e65d,
0x622ee63dc59f0710ecfc969620bc0066cd4350002604746929410f1364001d5732f9c59807135000,
0x1a10c42cb2e93785ef5dd101d1750cdcd699d5168b44c93c0bde50385c89186464d9188d44b896,
0x1373b1551fc874217b2ee013fd9621c00598eb3dde44f5a56a0ff421965edfa3b000278bd7a8e3,
0x21c001d4cf1f50f411632c207826960f82425677976b8a91a4b0abab0cedaf087afabf4e9533ac24,
0x1f504090005896109024001394f17a461f933c0021c621d47d0910418c240004743d6325607a5826,
0x618f6785ee6b9a9b49c57242c09de67a96944c5ab7622b5037736e21496703a9785ccf0912f0e475,
0x4a0117a5691f40064c2a7352885ec95a5ee2647d00216a4de6119c90442f001d00bdce5113560ce3,
0x451071696e2a1ae1f5a1699d40bcec001ce5113560d9f80d9065dc71f5e52cd85440831f40064c7d,
0x51135619ee66d6903adb7f23c85c322a277434ba1f400451071696e2a1ae7e47d611a18587d00078,
0x4c8773b1391f4281a9e67a8dc61195045c94619371da94682a734952c0400f2c9a5a21879a12ddce,
0x5a8f3000281a9ea370f2002204806ab146220978795f9614f10023286d863b0001f84e94c950012f,
0xa1f9188f342c0062590716536a59b4d52e4c4ff000f2188f37e4dc655e5411853dc005b1e67a6c5,
0x6999f4d4ad001d54350d000b35a4ad71c8251040885a12b40025c5c4f808622c89750d0013c3dcff,
0x470004351a43c9458699434005a9852a60370db367d35434002d2c53cdd4616038016236dfc2b50d,
0x58cdf7f09a5902924d6187e990480e021689891c685a6736cb0a9778d24535429001ce511355a6d9,
0xa5d544d0d5116925c29001a1b2d77170970480e7253e121a9622ad914f5636d497962434006b90d,
0x1ce511835a51020cef59ca9a5c27195e17bd3c61875204ad0010b1e05e181e67a5361882c784ad,
0x2742158d39a50e72b400440833bca95b8a8a4dea0a9c74359f80e6264d1c002ad4ec4830567a5d0d,
0x7df997856068002b5a1699cd7511c2cd695dc2a4f848886cb79aad045c9210a116ea1a818815989,
0x158466a85b1896e9899f4b93b434a1974a0424c381e0d58c1a000c264297a789106a09188217f16e,
0x7502a71c1a440834359f1a5361891c3086ca5e182441a0013c988465e218470005dece886cb0693c,
0x511356199b67dff67516b629f1b2031a6620aac97341a001685b8621b0006259094c69001a1699cd,
0xa40058db281dc7344240005f15a5707400074241f42945107169616b8ad781e57a5ee045c9069ce,
0x5113560d8666c9e1a411725a98c829159aa076538419f3096144e9759c29001397e4952261846978,
0x4a11a5dc89884ad001af1e9c3189682b40075513482cb5dc7db1528444ef20c00208674d87d001ce,
0x68483699cd7502a71d902b50a841af6d13933d21691759f4290016130a972b53933df95f968188ae,
0x6857e435a669c8671dd5844cf3c4f1001cd7502a71ccf4049c4847d5d6219f489690fe4340009029,
0x6b8ce001397e4f1739444d5862790b4049c3306769dd4188bd5f2c74859f7fd676769f45ad83c400,
0xa5d0d001623225b3c400181d02d0446b9a9726e2390cc410d1000f16be108456381c60338d1112e2,
0x47101330f10a4003dd7a7411c0006718968a6297288c63c4fe3c40017cd1404cc19c623c4fe250c6,
0x1ad123380033937524e9338003393a4f4e91fc6b478ce000eb15c79478ce00029370ce5850d4e5f9,
0x4b94839cf1001d5b898fb2e2c259a16199b278bd8bdd4046d8724c0458fe67562958ce4cd3019868,
0xb8acb6854460d67a7ec602217434001884b3c48467c2c7551363e2c59e98a7e97a544f338ce00135,
0x29c9115a9914ce0018359e9fb180885d1e0019f69935470003387a734bc4359f699353380075513,
0x2a734400f221879a10447432d0d001c7954ce4d87a7351c755134358f2599b479444fa2c5dc12,
0x4a96258cbf8265d0501c9e41c0007a5c6e885e650b82558aa49765b61c3a4aa1858e0704c389e438,
0x5113560d8666c8467c9e0b0bd75113045c98bd676a69f2040803ed87f19a458326766d0e136300fe,
0xb2c965dd9b1d011725a9915864fa2c5480a070004d8623c5872119f3facb44cbc2e5759f438001ce,
0x47a240e80058ce02c20783c3d0ba790e000404dd435c7954ce58611071a10e07a7351c75513b898f,
0x7000739444d49e6189e001a10c693b2d77440745d4dd0cdcd4111c39098725d51883843ea758408,
0x1817374074a4cdd1c5c9048e48920a2fa0f2c03a0001c181d0279a10c6cb5dc740cdcd0f1c79543a,
0x7a735a675513b898fb2c965dd9b0e8b037474045c96a6456193e8b045028ce001114a0ef2c000,
0x1240071e5533936188f112c8467ecb755135dd8f8b1836196785a1a4669fb18bc105f85844943c49,
0xb19115851e002e847a170b9612be091c50a051362fe792bc000aac97352a001a11242a7343c10221,
0x1383ad334c0661a06b448660014c524661a06b44938000eb3a53a3ac002d8d79e53400218858bc,
0xae0f479344458ca80149e5383ad4c524681ad024487f1cd3a020004cd301a06b409121fc734e938,
0x75a91599f8ca5d94d1358967a7c08b600f7f1160c99d4aae22f5d42bc7a4da7e3011758cbf81e09,
0x5a49761811181102c2da914dd07000781e57a5ee0a53c1f1af07049739444d49e60d8666c11181c9,
0x6191936429001cd868330a846724749541167c5c75449000bc5e185869c358c9326829001ce5109e,
0x63cce2585c25d9b0480e029c94f9a9116450a4004d8623c44b0a4b0125a60f1c77545c63c608b074,
0x4d8f1170006991c4d41d66c1d001d5480490002c785ef071a1b2d77440291e9cd6983c71dd520e55,
0x38b085c60111a9715c9b18e45851a21d636ca07a902683c27070000c449045c90741d0002a1e884,
0x956e24701d0010141060391c9111a9074000a5e6171cd075a1739444d41c785835a4844410d59cdd,
0x258117259b6a6456193e8b0450285c001ce5109e60d6961860b6901204dd0a4007985c7341d3750d,
0xf1c75d65563c5c40504180d1740e4261c91d096a4c620e033039738362409a0f2f829000dd1f474,
0x726cb66da95de579140a114290016925c83001d5739a61fc00512386985c00029685a6b2dd544d77,
0x7502a1e9c795536188f167c4b7558f8b18361a1a2f5a1070000a47f20d444f848171a1622ad0480e,
0x835610ac3d83ec69f0d40ed2e9a18858a5d0a4001d011725a9916346501d0001c0742c785ef0a5cd,
0x6998f0e8960a40040504b1460365d0391c9189730a42900144891a60e00060d8659e172f5750e10f,
0x769363c6340459f91655354290001d37433039cd0e18361a17464292c2c5180d9740622f471715a1,
0x1d51fdcd6b87a0cd36188f18d19f954d54664534207391638291a5a83a000297547f735ae1e833,
0x188290005f6bc1c7a8b30b1e17bd100a43a20d444f848622ad66e5794d9f63e380480e726346a41c,
0x3e27421c000b1e1619446857eb2d282083a001e60b1e17bc835113e684e7b2d282f178735f92b985,
0x21d836196725e31209012c029001a15d57e86e169f528226c65a9611889c18da43f897001444f975,
0x7521a0cc2d71ccf2562e404820e8001d10b0a411075c9435c76a58f462454edf966c3a212e214d9f,
0x66c3a785ef618337362f85c53219c7b18845843f7423c42cbc4443a0002c7a83a14c862103a001cd,
0xb88cf39ead67d2866c8421c8228919870a481e9c09829001a6482cb2f2c5404b014c005113560d67,
0x978a6458a481e9c0982000101468240e800440290383a68453735d4868337bd830b02d7a9c74f848,
0x5a5444f848685776218bab6cb8859b12431226536999f7350b3d51895df90e96a188ae0821c3f962,
0x5dc2a71d3eb2e21460e74c4897e4840e8a15a8622ba1c09963088a4a502900207a7026098000a4b3,
0x7e46261453001ea0a88264dc7885f92257e5a94d188842b8a2870633f9a4271615ba9b14c002cd69,
0x440b0070000201c4e53c081d57387f735ae685da42c29441759f453404b00200014c2cb2def5e0ae,
0x124317e5a6734f2641c71b420001114041c2cd77b2e2112489699cd4686d71cb283d185b9f908000,
0x7347f69838481830b2cb7be1f5dc7d0741d000201e9cd1fda6482cb1a9774041c080004e4201a973,
0x98ec97c1904e7904c0068420075390a5ea64c67781f95a81d0002cb2def2f1cd2b8290007a12cdd,
0x19dc7781efb8acd2116a5a4361c1ae0a1f94422e6bc7a12dcd59c9c70e0bba21705ec63801b1c839,
0x101c70e6161f9391e84b85c1c000130b1e17bd8619d71794bd740b3616da205f91d413001ea64ccc,
0xa4001e84b85c20b3444359a9715040e4200004aba111404a8080000b06a785ef4041c61a852f5d4,
0x5113560d9b04c1c799ea081390a46d71ecd46028404391fa16020007348671ecd462e80a1f94456e,
0x675697b8fd6181a0006d71d187e573445015ba0f18c7e2c91a22470874130001a0212f4c877075ce,
0x2c215e14443a584c6252970700004c6d795ea71d691a944405771facb04c001fda6471ff51135,
0x87429000c424e9a080004bc622c568a5c1d000134bc62071ea0a9c733d18445017e56130968a5c1c,
0xe8004212c454f00c4000a9c733d1841d117e47e309769f41d18e160a51a6c8775a0200740022470,
0xa54350ad61a88c6468b79e41eaa58b768314dd303a2bb542b90e8000e8311ac794f4310007b1b93d,
0x67e740e92f188b11389196816a869962c11768160003a1dd6125404a5e951943a00091611f95ba0f,
0x70004e53c0701d795ea5a42c2143f7bd444f907444335decb8787e688b671e7d0eda33f4d54ee2b,
0xa4004d92f188f15859f7fd9d3f41c71cc26429780d68074000a8d5795ea5a5445decb1f9c58ac46,
0x879aa35c883f63a68cc71c27d46975310d881dfca3ca496ca007ea80e8001fa160a51a6c87708091,
0x5dc3a1ddb21211a5a5e0795e91c03364a3a768880461e0e800abaaf5a5e0795e9ac833649da045c9,
0x2556e8ae74a540401400641951a5c58ad1a361637e09a01405001c73099018c29a099f4d6ad4b93b,
0x51177b2c051deaeab59f7fd9d3f4d507282641848ac0500161122ad67dff674fd35405a0a031f8b6,
0x2dd874681d000052d1e67a82a71d18070600a12f0140076a356481c001074441dad03a0a9e57a969,
0x19a937944e5a53e88ca129ae67f046a865e90c1f07400799ea070110bdc911a235a69f03df84d007,
0x5a43f0cd444f9778784d469638249a6349376a360442f002629557a445615a297a56c609de17bc1d,
0xa206e002ad4baafac853001ce2f5860e8004d8623c59f7fd9d3f42f71c1d074000a82d795ea785ef,
0x6199f7fcfd67474001778785b1b8fd3d52e284a09746e001862213b67cf59896e83e950d5fc59c32,
0x35dc9060005a5e0795e97b8331d07d76a43070f61c42c8e81c00060045c9444565846e1f40073935,
0x4dd503a0180001c5113e122ad67dff98a5567573284fd444a6bc6e68256142563a8575468189e4da,
0x5ce0307000074180a9e57a9695113e122ad67dff674fd3542f552b839ec2a0ac3660ed7687844431,
0x4f8485dead67dff9899d070fd070005cd7a4d81d0002a0b4d57a9e17bc3f0ce1e3884d7686255198,
0x3f5690fc330bd44411773921e0140001532061014101d07169795e90a860989da67d924ec0500144,
0x2682b0f58d768110ca1f9de9124cba47416000160147a4d92f188f117d9f7fe556742a0b5e57a9ef,
0x232425e0bc002d078551da6601c001362a4e7060001e9af3d0e44d8625a9858296338207825fc,
0x9d18c0129da546506000058185c6036158c07107451895869da86a058c2f76a43669aa5520a31816,
0x122ad67dff674fd354164e53c39c85475a21f8958ac182b824358628296a05800061145c5612d9f9,
0x7941c0016a5c5e0060000a82d795ea785ef0fecb0ce1e048164bd321dc6d5c585aba03ab59f05800,
0x1f1ef489390b0b50ddea690ba9ac9c5b961a6c240012f4c877abaad67c18072037e47a0700061518,
0x451615ba9b090000c682641187a9072d031000e7489622ea5e4744e18c767aa1c19c31000ae3d07a,
0x29af1b9a09425635d67d09136188e7489622e9a49791d625c38416a5a161a6016000240c6625cd71,
0x13c9884a6051d450565856816e9f6300f7e007070005113e5dc1671c1c122ad67dff9559d284fd,
0x7261e091f801cf41f05f64ccf475b21fa942b6d84869f59c070001c64e035e91401c07002c803c24,
0x719d712b93c9899f4ed92768111e1c941d14159611b80700136188f167dff9559d3f58676811,
0x7940700010ad6c0adec102106401ae069cd7500505969781e57a5ee0cc2a71c745dc074bd3219c05,
0x6dd775e9c1475a218e1c07000781e519c16002b5b012f4cab7b04770600752c036ddaf0200064d85,
0xb719e0c4003d1695113e69977685cd2861c32826776522908742426001064001a734f45a4ca511d2,
0x1c2119bb89ae67dff1119d044260c62e209d26bc787041c001a6685cd329d26dd785e818871c1,
0xe18607000705b76bc26000cc19d9371def0b0707981c741d4099d26dda75cdc1070006bc7870426,
0x6a92b731ae04a518e41107000071ea0b06a785ef5c4ae7347f099956f1af6c5a07fdcc6759e04925,
0xcd860461e49489070006e5d65a9e95b031000160714b65593615ea0b06a785ef41d71641c56f1b1,
0xa9c76a58f5683d0001c4fc07ab9cf6fce57703169daf681cd751ff6dd7a6759e5a978781e97b9db,
0x3d1116a5b1e911000821b76bc44001c1778266bda07fd6a795e97b9d276d9d619a773411724fd,
0x110000616c139af681ff6759e494fe61984755ce1fdae2665156a1a0448868a3316c007d1f60b04e,
0x7680800208729c672daa7242a734111003c88a211d5a2929586986500044615e97b98716e08719af,
0xab01c50aae394440c585781e57a5ee61c650616c139144ad686b99f7fe9f6759e45d25109f86180f,
0x1627519400781e57b833735871003c8863e688440012b4a169795e90a9cd045a6068cb07000022ab,
0xb1e10481c0001110e22111690390044167195cd0cc2d7bc430007f1018f9342a0f2179cac63d8f8,
0x7561f264440014b759dc5b1e67a42c7856920d0010c00821b9719cb721aa715c9671840704379a1f,
0x7b1285a1ae67dff5a5ee6759ea7d8745d25109f86180f7680f001e67a42c7856961d004112920d84,
0x4a5a961a501fdcd0cc650002a7343c102218f9a2070004c942aaeacabaaf396d1070431116c4512b,
0x510701baae53c6a4ae476b9a6736510cc11918760012f4e46a68928b2d771c000aaeac1b8005a500,
0x1f00052db973d7e1d8001d94b6e52f4fc6e10eae10c00655047c190715c76a81c795ea0b1e17bc65,
0x739444d47d52db94fd7c03c0065d957c1b1ad6c0adec11dc7d00076655047c190715b36a939aadb1,
0x6d5066d10465532aadb12040010db56bd066ddd26d1a7751015e87d001bf7b0035cc430000f10c7c,
0x109f861a55756e6254007c1ec65532509bb1b96cab844240001f4817c1954c942aac6e396ae20400,
0x4a1a62cd061b4004c94271aab1b9a07feae6759e112af5b2d1405114a1685a5e57ba9f61d1a4941c,
0x4fe215ba0f224b246870000906bc9565504641c571c1c795ea0b1e17bc65510701baae4fc6d1a9cd,
0x704bc131c000aac6e681ff674705a5e07a5ee0cc1172586918fd225a960e32b387000144ab977,
0x10daf6ddd269dcd7517a405114a1de76da21c13250aab1b9a07feae5a19d5a5e97ba9f61ad845808,
0x1d269dd45e928779db03c70001441206d00169795e97b992045c96195a3f5a903c000200f2046d,
0x9541191a1e639878248889ca53f5165e90a66ed840576a7d899d006960900000f618fd32d83b3881,
0x7ba9f61ad845897001d51fdcd6b8339409500169781e57a5ee205d57387f735d46b9770cc2a569da,
0x1b470241004412859d739249560c987417a514445b07000097b6a50038337361f69d6c51498001e9,
0x3899001e67a4837842c260007c1ec10dbb7a1877856c7982c240006bd3c71aab1b9a07fdb16759e,
0xaac995a5e57b9922055ab4881001004a173924985b1455e9d0045c96a55a9419463dc70cd2a79625,
0x6a9ae0b03f90e8560c9e001735b17a5149c00011725aab2907591f767ab5b02b7b0460264004f1c6,
0x6864c204005a5e0795e97b992618997406f2789c72dc80702a735870f04089e216889e001014ae4e,
0x68d7ab29c99a8e20a9258d0d50ec002049e40128260997409c72dc86a9c563e4d0a9cd0f040885a2,
0x7a4330a81190a1e0fc3b0009c5cd7a1114511000265e67a4440b1ef5a433441285d4789f5456903b,
0x4001a73569795ee0a87472db35dd7c89c1a00081755ce1fdcd751ae1bdda0edc6111285a577781e5,
0x4042c785b46a9c98d812612390ec000ec1a6d1c841d7c5cd455f97a741ce4d4986c4994f01a00106,
0xa585011000759014adaa725a673437785ef048338889991e1f6103f000766ccea66136768991e1e6,
0x1106f075c86a9847261f04844001d46985c41913b5012725a15d5ac691fcb2e199f0df0d00c5dd27,
0xe012039ee068000cc2d7bc74001e60b1e17bc447401d721aa726220483373438110003d47853d36,
0x74b47a995461c77201c0740024070069444f86d1baad4f03b0fc44265d0075cb721aa726221d1cd,
0x124005106d1b83b1c0007c0436543f0001d741d42641169906684490b0d31a9ef91a4a0cc3b0006f,
0x1bc9c720696703b000f5045c9125d41bc9c655cc124001fda6419136858359c49b74970b0d37bc65,
0x24000782495a48100195410696899b8ec76001b973195194001bc9c075c81a59c124000eeab125d0,
0x195735b1581d9d92043391889241a23f1a42799e7de6d0c83b002b5b02b7b0462278008eda960cec,
0x4f86d1baad074447505c0480e9183b0016961895771aa71590124001c049741d4264117247f0ed35,
0x75d0adec1110607a4985a500074004e4766dd4b5f09e110000ede67a42c34c6a785ef92d0412544,
0x1d75901655901a5c571d9c6a81c795ea3fd39401a25a6cb51177074000ec7c739444d5b1ad6c0,
0x4e5a76cdcd7503b2d1ea0a8cf71c44001014a1a25decb885ea2242a71d1a31207294849550667c3b,
0xe8001245c6ddd269d7a75065001954119c1a45c0013969dcd750b47a82a33dc7124005106d1baad,
0x226d28c813002ab171b1749de76d2869dcd75169781e57a5ee0ec330a992045860ea41919ae22632,
0x69dcd04d95640ff71d00071e55a4130007d6ddde76d285a413781e97b89e52033045865a03b91897,
0x689a14743a001e57a969b2d006841d0000764dea2782c7bcae068000683f075af11065405110e939,
0x742a71c3ab2e2179889045c90ed06401ae5a5ee949860ec0060da985a189496a6189e8dc630ec00,
0x781e9058330449e8797c2243f058005a96927a2e5c444001e97b81172586949ae6a5060fc006cdde,
0x7242a0ed063f59f15209954a529117425a45d67d05800b89a966c8467e52bc4874243b0003b73844,
0x619e10b5c7954c481ca5068004e5a77341a6dddb5e0165113e1b5b30eaad77acb885e67a8f522411,
0x69956ddd276dde5e1a7225cd885a20e91d26011878337822e5a416000fe45d2567069749de69dcd,
0x7fd9e068fe670696ddd269d7a750160019534de66ddd2271d469c1a00016aac6e681b17fc6d6759e,
0x64dea0b06a7864b51586215d41fc1a001b77486f52dd05e1dc8803f5a5008f1a1068006bc16125a0,
0x1a59c4e4ff68900b2d695dd440fc000683b0c54b2781a0000764dea2786a0ec00aac6e6c46d06807,
0x699534de67a8317486f52dd974011208892786e87a201b433781698b9006841a001d641d93795ea,
0x6c5451b64b215d46187f110000c46f7594b741d427aab1b8997987f6c46d0b0d37864b6183f0003f,
0x7655937a9e36f02c7bd71068000581a0fc07655937a82c7844441d906a9c5058000ec6aaac6e,
0x741d4881a7688fc6919e7de6d0c8440014b5cdaf7183f001bb705bf5cc160001606803705bf5cc03,
0x6a5be6518f71e451d03d0003f73c446bc311bdd07509e1b8997a47f1b4985a5000fc004f1b75e978,
0x6a5be6518f71e451d03f000160fdd66bd3c749dbaac6e6c5a07fda77346d7799d0f40f40098045c9,
0x3a457001374e8571e47b42049001673069a11000945ae419a9726220ddef0cc370000f40098045c9,
0x500681945c4495c5bdc275db86c05c000795d05c170006459641465001d38196017000af2bd51951,
0x6955e2eded170004cd301a0ee229263e4bb831125bc6f0005c4dd334e8681ec65a0c5c002b6ae143,
0x2e7917051126b6ae2ba15c0b000e914523694bb4b57f3ba0e144001706fadab850d401a0ee22926,
0xa9c72201172655948fd458a7092097e1fc66cc3104a50c90a2e27d9d08c96044442885a5e08629f,
0x6518f71d2a124000b4b5955172c8a5a7049001857a5ee16d870e8000fdd5739ae0e81d6facb885e6,
0x90837001a07fd9d6783a1254569d78735d40dc0b02c005c5e07bd690b1ea4024e14a510d8497347f,
0x4000b00037785ef5c41d6156861de9a7d17091f81081d0003f515ce5e1a2076cb0aa42074000b02d,
0x7858504a39074004f1c6aac6e6c46d02d074512b6259c6b99f7fe5794e515699d6781d7347f03d8f,
0x41daa7241d74222125ae76842734370cdef02c004185a124006b9a690d444d4e33d842000990d9e9,
0x716221d1cd1fc42419b463e4a1d5e07bd850b1ea552355a4520dc005cd7a271e9515850740002daf,
0x929456991c7fd786763c03c0f000991e1e67a49e1b82c7846d20d6940042001d0075c66bdc872daa,
0x7506d5147f5e00f0fed23d55a8f169649e503c00615e92656c71849000424f1c6aac6e6c5730746d,
0x7547f735d40b1ef6c46d6b99f7fc1d0cd69679cbb29c90a8e28d24b3540f0013c71aab1b9b15cc1d,
0x61c4e00c0002c3703daf4f1c6aac6e6c573075d41b5a70e94502c001240f26478109e67a49eaac6e,
0x1d857b9bb7d9870602c7d00500001009b66e9bd0c0090140804c030f58c02dbb7a018615e97b96c,
0xc0035c8594d40b000056bc0801c267496a7a5a77516b5e544024004f1c61b96a7a6ae5ac08001c1,
0x71daa071e504e195ac11918740383806000689a14e6ab2ac13001d669daf7480f00001009b66e9bd,
0x2011725aa01400405ec03d840601c6a9c9044367861f04818000134f06e866ae5ac1c00195641c5,
0x5ad87abaad2ada1880094504b2f0384d87a0600058698a816858e0a02400060050240f41c07615e9,
0x3d4ab431a18803c71c1c41ed41584658a16976c605c94024090004b2f0384d87a070006158c7a5ee,
0xabab496ab96b5a5e640cd20980088017974567241108e19a649107400795e97b96b045c9abaad,
0x18845610256a70d63826a0099a18804f4d82a5ac1c41e00075620240079a192689341c1c5942a,
0x431a194d753be16b18714d818589240751a250c086c18000d82fe790740097a5d07424a827906418
]

private def ch_4_2 : List Nat := [
0x44561061e67a42c78426686191189172699134238251a58c090016b045c9ab846158d7ab4f52ad9b,
0x4ece66adfc360de49c2a0016106219684abab6ae14eb44d8f1074001189171697308180013202501,
0x245c530820080004441d4bc2a11891715c93084d0811a0a8008661f68412724fb2ac7188e3a5a4d2,
0x761695958640c3a0002a6156a845c30752f0821987da1049c93ecab1c4d87f23a6acd24ec3700046,
0x5869770d680240041d010701c001e67a42c7843741d0112e1f0e92f4d8f12f0abb2da10dc001e838,
0x762340cc27000075e1f907000024375ac11726aeab4ab66da18801c11a161c52f1586994e11309b2,
0x4bc3971ca883e530f1ea2a82b81d272742700069585f95a297b1a9571cc609def94c3c7a929620d2,
0x1f9c7038121021e5dc3c40e3f348270016b045c94faaeab4f52ad9b431a16a62085977071113bc27,
0x8d2a2348c64a437000c218c290a4003ecab5214d5ba0f6adfcba0350d40009de67a61987c2c785a1,
0xf1c730829a5d2f5843d0002c7bc374bd61a5cc64696324c9a0e8005ba0fba02b0cc29715c76a43c,
0x4e43d000094f1390f507404072f2117e6205f8356840900027612117e4915f835686205dc1c0e9ea,
0x4310e3d4504b8140013c4e4136cc278818424577071f90d43a7a83c71cc20a6974bd6104c006bda7,
0xa8872050ab8e8d23853b05000684b38741468c27458d23863405000378c38d027002789dd7505209,
0x484d87c91051325869908e09085637f1176b0050002a080c20741811d174bc392b1ac7f0670d20f,
0x59cf54301300189632a1a802f0240001410ad6c0adec10243d41d1404daa715c904436799e9785ef,
0x26006b1627f01404e9908c2182409000d2464c381c2158c22a86029744f276804b88d0500055096,
0x588187e279075630660a70e5db5c18002072682b10689074000d021a249a24818001af6a9b4265c9,
0x64180002c7bd71024183491930e078356302400258f5431753bd5404d6b26295a66191c965b50ac,
0xab6a13d417432d497562074005ac117246d35c56ab4f5431753bd5463dd81ead458a5d05c24a8279,
0x4647a30e0758d1a07492a94446a9c943061368f54b89d28c50b3299a100401a58010004f86d274a3,
0xb1a997616e1ca1d1ead4588068242306dc9974560100058c217f2796b01970e5d624060018f349d8,
0x445af6321102400715c71c4400f1ea8742c01800061e68642c025e1010963d50c5d4ef5501326295,
0xa8017024042a16e641b2875c37f4406a9ac725fc588121865b468c81d41409e348b1191301300114,
0xa781f024005849f45111914dd050000b02b785ef83c1358514445af2ba117619063c8f6655404c00,
0x17d628465d6241300207824137996b045c94f86d6a456ab4f543175052a005c099740435c1530a78,
0x5434a5e8b056724120540079a9e5ac11724217f13e158d707ca39750e065759e41400114429af,
0xa867c05e5d58a00a3976010004f86dab4f5430ef05562491fd1e86cba015000154641d2745f97415,
0x72639048090000958c1358404640c218e970502c7861d1001523d677610c4387a3d5a34b8a31409d,
0x798097842c01800ad6c0adec11dc620180404daf6a9c92643678409010007a1c164013001f16bdaa,
0x131ab725fc450de35d0e9e17501000686205dc04010001b8100196b045c91b5aa509ec7041a01800,
0x5ad86799e10b00600006ad6c0adec11dc9e010fb2ada3ab4485ade67a42c7856940d86349d84ec7a,
0xab58d3d59b9610c22c8e5d6730180023d3e1b438622ad049c966da995e4502845024002ad03ab448,
0xadec11dc9e17c7a760065de20684abab4485ad697a40600006025e10b036799c95ada94f86d91588,
0x34a3402400799f18a42c785a7b5239679ff02a5c0180001107405af37406041e87041a01000ad6c0,
0x25074066e964bc7bdd20b1ea37006000099b8136400f02400451d63bd90655c7922520f1e57a80e,
0x3d219c77b0290280041d012f009002ab1b8103d4ab66d0c686205dc065ac117253e1b5a95093f,
0x7a4de5a50e5d5679e29916004001a188177024ff7e5785f9115bae8029d60a5c70f02d7a9ef0dc09,
0x6f43000d7202d79741d46980501006ad6c0add3c4e6c11dc9e024fb2ada3ab52e4c448175ab7f16b,
0x6d16c79a4a924d30cd299424638406002ad016ae5ade61a92f3c40500077278fa01400004026d9ba,
0xa8825024004f139014ab686205dc094bc9e0181c018001a8287a99071c3c0240042cff10db70a1a7,
0x2800025af2f1bfb1409002d4324db7f0df0d20f468b92084f0c67c9e2a15881e8242296c400fa1d,
0x46c110000f3ad334c0681ac644080f0014c524681ac644080f000cd8d00e001af2f1bf4689358c9a,
0x262922488d3780e19a9a03e1d048114c1493ac06000111ac110014c4cceb048001a06540a813148a,
0x8657761046715c93880902ad436dfc37c3483d1a851782e44f11c316d2029e2a15881e0365e26d3e,
0x679f7028003958477009002b5b02b7b04061e12f4d8f12785e181e67a4f52ac2c785ef431a15d620,
0xa1b6ae5080a0016b26219029c65cc0978d4569ed46919e7de6d0c80a00078025e3515a7b50db,
0x431a18800a03c0dab96b26219024060006a5cc787a9b70f1c76400f0013f78c481a5b45ac987700d,
0xab96b260e5799dc34c074100700001009b66e9bd0c0035c80b5e5d0751a601006aac6e040f52ad9b,
0x9b43201c0001eb5b02b74dac1014ab686200259534de66fd6c69dc801c00729045e009002ab1b8ab,
0x253e26c589765eba89f0140026292248de2680eb6c09000074fde35149eaada76ccf5491a4679f7,
0x3ccf52ad9b1784a799e9431a1864d3b1575880fe2f0b913c3b11c8020977588db7f2a19e0df829b3,
0xc0035c80b5e5d0751a6010060146a5cc783c9ea040dc6dc0500007042b5b02b74d92fb0462014f7,
0x1544d726798742e02800004026d9ba6f43000c0b5e5d0010055cc784f1c60400700001009b66e9bd,
0x97aea27c0e0010449c4d724500309a030007f50a58568a640d000df58dfc81e0936d640ae0f3f8bf,
0x6cda49f2780393e261d80cc090f06871c65448735bdfa024004c1493ac0f0000c13c47a849b1625d,
0x1784a799e9098f566c2c785ef6850c882195d5770280f1ac0961587410090000d588db7f03483e14,
0x61d0402800004026d9ba6f43000d7202d79741d4698040180501c10ad6c0add364bd3c04ac1188f1,
0x129e67a42c7840a73c1669db347cfc721640c5df7f1a16908f37e208653e43d77031769f00a00185,
0x3000004026d9ba6f43000d7202d79741d4698040180501c090293f78d45279a73f1647dd9e02800,
0xab9e6410980b1e161ddc00400005bd00c0b5e5d075006014070240a4f1e3515a73f1a4679f79b432,
0x1009b66e9bd0c0035c80b5e5d4698040180501c090293c71aab1b9822ac0c0216c
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1158 74 0x36800000000016ff000000000007fe0000000000000000000000000000000004000000000004400000004040000000000000404000000400043214482001425000041000000000000041000000000000021000206200050001200000000002002000000166000200200d4064420e12138000000000000000000000000000001000000001100100000100000101001100000000000011010000100d00220008702c100104000104100000004004100100004100003100103000011031001000010003002010001103001030010030011033003001218801009003c2040000000189850000000066024900000000018888196d98000000000018180030137a6de802082002060060e9d3800000000200020289220300e7008a01340100100125dcddccccc0004100105cdccdcc8c010410c105ccdcdcccc00000208622666000000004104104924b041241260777777ef00080000120820821824800800020024800bbbb99bbbbb98000000000000000000200000000000000000000000000000000000800000000004000000020000000000000000000000000100100100104124202124b041272326032237373632732022662222323262223230313011553232000232230100030076232426366322623762606732332216322520023223200230230000ffbffdfff7ff7e7f1cb
      ((Nat.shiftLeft 1 123, 0) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x50558551284895b8000036ce77c5247c9f45200059567435515a53c518000040251403519484ec03,
0x4025280352d4d489490014c011475253c010008054c556005300048d27571544a13b55e010013c,
0x5bd095c41d5b97a4614d0017552d0c5bd075c177485185ed7a0754c0016d5e107075745c92152c00,
0x44c0a0259656c00425715cc1d5b907460ba55c00004025154a00d4955d5b4ed2255155000045310d,
0x57d225680008c095b8090001d5b95b4891e54d3757c0a0259644ce2125a2671345ec00550e44dd5a,
0x430e743da5661305200043510521480012006d640b028695984c15f000010094a00d495555a4dd54,
0x3f0ee270970009a448af25db725c00370df3cc9c268d9268004b0726c1c809e0000128520b94a507,
0x3543d401af4adf37d1f67dd1c785e240c0f329d110c0d6d80d00200704157012e12d64180e025cea,
0x340d0015f5e0245902c0a19803c000745d0ad786559857d7043cb9310cf4e08913d0e45575728fd,
0x5ec9a001f13bc890000d5996865c095ec2c17d0f65919655136bda24adf1124e94344f2e40d00110,
0x5d4fd03400591d212c7a314c71b58c1bc7a0005f180d22bc001b98c0706f1c1e3344802700059968,
0x2e4c4314a034400034894adaf4649a4405d0ad986550f310cf439153887a17caf314d23806d4d5c7,
0x43cd12e44b280e230c96471ea034000b05f6610f345665ec0925996360e57c5137c9f43a8004405d,
0x884b675134559669809344004c00f5c1740756e5e00a0354027cea5916864d101742b521136618f,
0x314ea41d0c43ce3661a57dc37454bc7d8604d43b7c972380912e101295c00ec002e4c4280ea00164,
0x5c1a0124d10ed2e6092c31c8478ca52e4c4508a2329f02003b001074310f38d98694372a0bc29400,
0xc0ddcf3c007041f4761f2428d5040004815f5e0245902c0a1a5210000749a5b9784402b0295f,
0x2a00041d0c43ce3661a57dc37454bc7d8604d5f27e9727ece07f09125cb840497000f0355f47c8a5,
0x7c81c618d80449c04195034007dd1a0dc3d654ee7c8e02a09c0dc007d1f63b800380603484b4b9d3,
0xd3752b6bd19211705d01d2683b0ad6e5e1a04400a124d125cb9310cf439150dcf0295f44298c,
0x7d8f07dc3b0010c5b57841c1d5d0f203d300c80013c3d3c032645302119e5d00a1259212c5634810,
0x567c4dd224db4c10d0c80f5d0b90744f654320012b6bd193883b7c8db3790d0c8102e456001f4,
0x102e4bc6e0b81d9164f07363d8974085119e31180003c844c00f0002c59168079780ad7457c56,
0x1185e180bc318d2040372704b5f8f064914040006e0e03603d118000c8f93c8361184a6e0d80f432,
0x13c894adaf464e20ec9a125f2378e01789c2bd643184c0c800374e64ac496bcd14643b269f20c80d,
0x6018b4f13a2d81f000b92f0765909117cb866873125d03146d1d800378e0128b92f0761f1640dc00,
0x6bd190ec000dc764344a155666e0d81752b7cdf47d83b7e1f907d8c1b4c54d04b590550001c1dc1f,
0x16c724c9cd12c005902212da2314091b58c6981c1e9e316c4b000104c19865455154007c5f24ac3b,
0x6e1191809a2f05e154004c1986544b12c00388e94652b6bc5b0004912c5f3146d6301c1bde331cc9,
0xec550413012d9516c3204000374104acd536daf0f40d4697e04000154db0345b1244b374d14adaf,
0x9c320003213c522e4d04344a2441f631b83615d2d86d4ac43404d46d91907c00378e0128af0c800,
0x71ce1540061903045bc10c003f8756cdc809c3b000522e4d04344a0d8913955d2d8fe1d5016c1c8,
0x68271c9860457d6f0ff16c001701c73872001b370cfe16c004344a5843b2e1c31a81a09ce510c5c,
0x4b076000fe1cdc81d40009d326ccce3f85500032154b92f1ae4305b21cb83f8736cdc809c320005b,
0x1e81a085bb1e8004350c33c84001d01c9861b8115f4be3fc7a0004a348cf6b88715475320ce3fd7f,
0x7c52b6bc3213c76211610ec276ccfe6ec217406e2f8ff1c17d7241161829044001e83b1d4cf0ec00,
0x9d32155b33f8cc21c9107c0d39c6a41ccf0c80016dbb085d01b4f610d1a1701c605c93fc1f0001f,
0x3304321c1f07c005f1c808455000ce3309110c0007c1a740721b4433d81f0000d39d0941ccf0ec00,
0x170724adaf4641f36c462bc5e044007c4e91c8001bc6d6305c001635896124432000321552c3f8ce,
0x756e5e00a041134559632409598116804930da61702264810001301759564cc36985f088110ec32,
0xa17007c11598091519c0c8003d0e00d8333401f000591805e2f0110012247953559371580f5c174,
0xa519101881805e738152f1b547c39758320000965913399a21503b00022591920b11368195145a5,
0x44f4380360fcc82e1034513154032000326805c1bd8c144c32fc16694744e57c600284b1e335ced,
0x475883c8e33d1b61018018139331a740439000d536c320d4e439919475886d840601392fc5c65592,
0xed666642b089640c9f17c8396806f2fc5c6559244df43c8f404432001394b17c1bc000d4e47d119,
0x6c01641c8b4590178d853d81c101d91d4001805e331a82f0c63f97f3fd1f1fc5578d33071900e400,
0x5c00959839454e71d8750e400330ce21c7a001a9595231d8003f97c5fdb4154210b8ff0c427740d0,
0x6545c314541d166738290c80031cbf0c85c4c1951d4000b02b5a02b000225919a0b1136619565828,
0x218875a476001b66d4151d4001d5391bd8035c32324516640915173689150c8000c853101864c132,
0x354db0a0604045e2f0c61d47f40119779c00380e0000956d96465131d4f1405f4355f2224006a523,
0x1cd96740090599978c5221437624fe6092f0c8000c9a01c9304ac6f660c71e87622566664220e564,
0x34039001f17c86f2fc5c655924c01144cf27d037001a04c198654442f0b913087430836695c2e113,
0x68913038005999908851590c90dc39110bc2e460148de0dc00655924c01144cf2694de0a1700cc36,
0x20cbc43562405be6f4150e40006c515902c0a198695300dc000742b5b9780280e128320dc0915196,
0x2dcbd409115645a000e13d4991d8001ccb0274dc358612dda440873000d938495264f51cc002e8b8,
0x1f17c85a0004d0e459110f26adf4169f17c839001fa7ecde3ac6f1e9011cce83b1ff7f47616861,
0x4c1a5454e4464750e4737d0f238c60164b669d010e400168db7ccd5180591bccc31cbf4045c68c73,
0x164bc6a07b40455354fe1340013447110ba11c001d519705c005473000375b578020245902c0a198,
0x25666643913564078225e00e0002c0a1984c1a0399a53682444d155b5771bc0a1e9921cc473e060,
0x25839000d83945a7d072000db39c5a7d04d000f11c9f41686f354e031c430fd80238390000e5c574,
0x551376640956c3b6591944c7568890150720e5f97e0ee169f33806f260c710c8e6003f0e4000e44d,
0x12c3f3884d2583f001134559664c094c1a6680491d8006747212df9389f8464ee169af7cd2b0fc00,
0x6bc46169193b9f71e800680e225876001640796e5e00a06c225c1740ac394891e041534dc7667472,
0x1e84d0f52b7c4dd7cc4b3b8e27e5f80f4006bd197dcee168e01183d4350c2e43d0000d1d84b3752b,
0x1f1380ed2604b000e64c1980a1740756e5e00a0e59a08846001544891e0400f54d740756e5e00a,
0x10d430ea1e800475886c9032a4c81b400660285d01d5b9786540a1706d6303907022711d00681c,
0x4046d32437695740a44d14d0f440ea0a400549833fd7d1f853724530007a548ff2acad619c90a429,
0x28390ed66144293d1f4168630dc1f5c01f0008a475b2189cc018636886300098494e01693e7d172,
0x4358f4010a7703b000534418f400fd439dc728500e400260f410c360cd012e9ab5e5310a4005b978,
0x7c1d08c575d166664c7678370a16d6951c0a4e0169f43d1254f972404391343b548ab2b5dd07000,
0x15d6e0a4005b5784541d5d028661306959f15c1f000720f53754d1e391191d44612d2b1bcbf07130,
0x6d0210b806741e00802d73006000ce330314bdb26c4150e4005b9776501d5d1154c0286943500035,
0xec005c8fe40cce2f9e805d8c798710ec00619d905c34000670c11875c2e000340b97d080005f17f,
0x181102f0460000e3943b3804340572581ad4f10d6a03b0003b4b4ce3312f4d5cb3e0711e0be6b503,
0x4a41763071640500004612ce5381722d1037ac4b0004736ce35bc60165012d84b00142504e0379b9,
0x44050000932a924251d412c000ec4b4f85011ce738d6f18059404b60ec003957240d017ade8320be,
0x454bf31c7301820780070b5cc0bc340ec4b038500c1ad3f8433382e01800360e00d843405606b5ab,
0x63cbe0e503464f70e0003f4670b9003dc380f9ca0e000761da0582e0001d5d02866130369a54ac6f,
0x80bf1cc340c431001606b1070e0000e1013f97f3ddb43fc400c4d041c33459850c400339181a838,
0x3817e3785e41d6c0c8b9310d51fd06401da0c4007c4930cc00038380c4e00d83334031001f14ac6f,
0x2f8c8280912d83800032354db0d838000321283200060178962f0c6350a01bcbf0d8000c52425033,
0x405e82f8c805d8c400a0798162d87a77891714120e4000e0e036098504d45c86f080bf1cc3440503,
0x5c07000847181a740161b9de71412048000e1f14f86f080bf1cc340e43239ce30d836000e55c903,
0x1cc344040710ce001c00581ac4310f39c120010140c43330be400fd0b8077302f048e71f1357c1e6,
0x1c00029960256666422591920b00668130660285c174454c90c436038e5048077c4ed018001bc20,
0x259901978091640b01f0180001822145923245c314bf1a1391bd800d0d7100060016e091640b035,
0x63d83214b178c12000556cc27068007c4dd27c5d39cde3144a148ea048004ed3754d1e5780702996,
0x175a00c400171a027cdb3784a148ea09c000492b0692c2fc5c6809f39c7a128043a8523793e3f952,
0x2d8b82441a00128289520d8001e82716d28289520d4001484f2e8b6244270012709c120cc1200049,
0x13c04405b81d52b464d4018000354025836351b84ac35001f10cd3e4ad726bc1a3f83539c0d0d85b,
0x54d5601c0f159705d00a4541d5e196324095983130da6089646485c6805f0481a380d80d4db1e827,
0xa817724120003401c334f8e55c9037b12a28d8d01c00380d8118942d5727b10301c000195447810,
0x22d806fdc005031000334f8e55c8123f81a3201a0017f6d005189cc09c004a8a36341a000ff40d86,
0x1c2009c1a380d811894260b55c83140d866fc2a05d8c405c9060b8014a0731e70b407000c832901,
0x55c350011707d6e11d7407431000044f94d5415143420000d536d036206016415108b67010106800,
0xe40021d235896943438000350e08748d625450d0d4005e54e4310d52d510e0005416f48d1f5714c,
0x518865c510598090e4000e0395895c4f11f51c380010d0e51f2e0bc4b5824bc39001695184c59060,
0x43da7660604c19d10c005317242442001354f0f86850d0f80051910685515a53c0ec0021d2358969,
0x11c000796e5e00a45c2266409241a21180048d1f2e9215c17441c1d0ad6e5e00a45d0c3904d35525,
0x59d1f0800011d2347c437c4ba2e020485705d0350e1070756e4b5820292f66c2000146181695ad0d,
0x4553066428368084ac6f648bf228075803b1083e6a10d430bc6a9310800008004588350e4604f15c,
0xf84350c210bc3182f4298c730703f4ca378580d4000801c44d170a41f5b9776501d08d715d166,
0x4002e058007bcc40941643107729e50b4160010e3f5ca0e0000d5102f0c61e5ca3f42d3602e40035,
0x350590d440f805800058f8430842e4c40bc6e631cc1c0fd328e024416001350590e0e1ca3602d,
0x1c0123fd8c395c906069099db09800380d84f08c624ba23d031c17d630340606e1a40579dcc0b435,
0x6301877d00308be458fe798270d4001e035099cc0c0e5049893212f608fe098000b4626d0fe320b8,
0x9800098f84d5870e8353808c244ba625031f48f5f43473c69014251e5e77302d094000495262c17,
0x3e13561c125498b0a817631c9061ef3f5ca73079014b97991601400380d8230c433d000bc2e7302d,
0xb42d000123fd7d3dd874651d6212f6c4140b8000a92f609cb3f8713202d0018962c71630170a800,
0x629ee79108098002488d4f5ee09400094260142e0b4c42f88c3f98275db409d2f458657b005000fd,
0x298a75d826000c0334a40b800099444fcc0708d642c26000250b4264d93f37c2d00088198d90b400,
0x285436382d00126410ac5a82d000250f06c105d53e92609400098253ecfa184250002d0982e51105,
0x4053a1d5b04640b031c077c13050156151a0942d098cb34ca150ded301e92080b0002d32cd346c6b,
0xa91a05cf82e5ce1ec05000fe5f17f609b409c55084ff18834741ca730180bcd20c0641ece57b0ca,
0x664da0212b1bd922fc8a01c16014cc02ce0361011d519701ba0558806503030146008b4e8c25498b,
0x1d08c5713974664086691307d92120452ec070001c44d170a41f5b9776501d08d715d16645530,
0x1c005b97701c070011739119475881d503404be3210021d23218805c5df60c091a9660e90d39c0b,
0xcc0c00060164b61ecfe154140000a45c0b391f4464e318c4a5c409030007e8d63640702cd53a09d,
0x6e813205e23090004c007c45a4ac0c5b9770742315d74599990a0086619a4c11307d920c4143e0e7,
0x399130c5920500002d6e5dc1d15d74020286699844d30648da0c46f36c1a180590e8b640475465c0,
0x1c005999904cd57fc4a5d028661300500a45ce4464167cdf47f1fe05c004ac63058005b97715c08,
0x6019935c134758835440129743042866130368571457801c00031fa7ec0705c0908d715b84a02cd5,
0x4e580664d747588100c102cda4c1980a170021156680b000571457802c0001cc52fc905986f4e5f1,
0x349d61d0130000c40d012f8c828c8748ccc349811d10a74013001ff3a0d63649d03000314bf2406f,
0x4651d6207504d6e074575d0da0a130660130000a45d9a7d1fc7f813354db40d01180be320a348ccc,
0x15d6e3900a0591904c0005c286613039917050db180592f018001705d0080756e6691705c007ccd7,
0x7302f048e30ccd23e06004800049013206d21ccc048000a4575b8e40281646416001fa7ec1306029,
0x661303991345d6e5dc140757102192048187ddf539c60164bc0480038cf60cc1800119474756c862,
0x2c8a02199024232416e02917688050001202423241735b80845da20200004df11692b1bc1605c28,
0x2e0ff5fcfe02000024546880700001009455294f00d495555a489544ed3754d5e119640b02001407,
0x28011001f14f86f31c5c0200b075744848363cbc2800b00178654371e9741341102c000d8bc21d89,
0x4adf1130db0480002d540409b0444d1800b0013754d1e038ea01d666640b04460230de02c002f0c6,
0x75744c028660120000b668e23981e5e11906d74049544dd530c80e134111800b0011e041af0449f,
0x5e8c902096354080001302c0b00010551370395303800010ea0446020d741341d5e07a04c005b99e,
0x591680797806d741285e1340b000ea0448720d740742b5b80a02d646744c4c04d6609f500ae43ce4,
0x664090004d0447604d715d00903d544dc37664130005e5980901da2550b204c00354e3169f404400,
0x4f86f624c71dcff5f5dd1001300060164b6405bd6f81504c005e013129715d00903c1b5519a4dc37,
0x3c28550e46613754d194c1991d5a50dd1c04c4d0446016510560b6404090010d1e09e01013379f1,
0x550e44dc07465991d422405d601c0003c28551984dd531640b0000b0b0120280907423091745999a,
0x5504454d3704400044075901e5b80a6749f258e401c000b060048bc029285a40b5d01d5e0761d049,
0x2f00b5d01d049534dd5427c49680070005911195048005901e1316e5e0bc0281b5d19d0ad3027d95,
0x7cdfb379f47f0987f80c030004789b54d9a388e6131194c0bc6bd954adf113cde02c0001c110b060,
0x44c060180001c3f0702c01c0003809020c52fc071340c03c565d01d5b80b02807001543906f7c5fa,
0x20000040251403525555591e5515e4ec09000074ed540f45602000004025154a53c035255556805,
0x20b31349b128e2398bc465306bd954adf113cde02800004025154a53c035255556805018091c808,
0x34dd011834b982610fe00400004025154a53c0352555568050180901d3b5511e0400f159535d01d,
0x1009455294f00d495555a01406024074ed544781054c0849cb30289f
]

private def chunks_5 : List Nat := List.flatten [ch_5_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 353 56 0x7d000000000005fe0000000000000000000000000000000004400000000008000084004000000480000000404004048000043214482000025000000000000000000000000000000000020000000000200000000000000400000000000200000200000d0044420010138000000000000200000000000000000000001000080102889100000000001100000800001000010200000d00000008600c000100000004100100004004100000004000000100000000000010000000006001000000002000000010010000001110003000218800008003020400000000808d0000000024024900000000008080092c98000000000010100000136a4ca800000000040040c89280104004110001239d3201004500ce019c0020304125ccdccccc40104104904ccc45cccc00000200018888989880020020026222200000102090410430c1041249248333677770080000002082080086000000000010000019999a933113000000000000000010000010000000410000012002000010000000000400000000080400000000000000010010000000000000000012090c10c104b2c9241612160210262302062020022221002020223323300400000400203000200630000010007310016323130126330602634010212062002123001200220310010fcf2edfeab1cf24500f
      ((0, Nat.shiftLeft 1 123) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 122 (fun hT_122_0 => (split_var 126 (fun hT_126_0 => (split_var 136 (fun hT_136_0 => checkRef_sound leaf_0_ok a hT_136_0) (fun hF_136_1 => (split_var 130 (fun hT_130_1 => checkRef_sound leaf_1_ok a hT_130_1) (fun hF_130_2 => checkRef_sound leaf_2_ok a hF_130_2) hF_136_1)) hT_126_0)) (fun hF_126_3 => checkRef_sound leaf_3_ok a hF_126_3) hT_122_0)) (fun hF_122_4 => (split_var 123 (fun hT_123_4 => checkRef_sound leaf_4_ok a hT_123_4) (fun hF_123_5 => checkRef_sound leaf_5_ok a hF_123_5) hF_122_4)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
