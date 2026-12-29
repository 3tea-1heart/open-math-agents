import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3`.
Each cube in `bin3` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((1581345, 25, 37, 50, 70), [(129, false), (123, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x5b1e777d563bdb66b5c6755aa63199422a80011875d0b64199721dd559666aa45954dd2201f966a7,
0x6d9ad7194e755aa5b1df38199aa4003f1e8566a758d0b5595d78ea70014eaa10ba9de355aa70015a,
0x3e6aa001de4d289aa55678de77a55d5695b5ecfb75ea73e590711c8321aa540dd6daa7000ec3bd63,
0x6c5f60cdd27de59682ac6655138d9fab400a328ea38006c49c736ac0017a5ee5a3e4a4aac002b0a9,
0x5595d78eaf0028f7568e6c6ad7d8880cc2274a457de7755aac3b0e35b19f546ac001a068dd2ab800,
0x6a8dd6b488ab6aba3a8a4e9a074a5f07eab002ae4ea896468a711c86a8dd381b66b6acac00058d0b,
0x7426061c217910e216b1000fb75d0b559e37a645aae894cd3a59999775a074a5507eab00190711c8,
0x3b4f356561766afa3eb07817aaad5a79e68558ef6d936755ad719aa38190712b14eaaca2aa7001a0,
0x1af904107340f265e44397b26400642b183d3a5468a689d2a39f767c12734f5270f5002a7591e8,
0x3411aac000a669aa6800594a7174a182a0a001354e0741a4fd388b7ab000711c80c9aa7f4e663aab,
0x468a23b8f4434d8ac000468fd400d846800a5296a62ac82ab0a643b3303a4151a21eac001304c87f,
0x4d5381b2b30011aac8803b8f4434d8ac80049d2a1a4c9934df661b39b2b2002ac49d2a1d2b10020a,
0x2b20e6b177eac49d2a1a4b738839002b3a5a9449d2a1b2b1002b177eb36483979a4b4a9b50e400,
0x79f302a3e9043982ab07751aab2b148d4866c4c934390012d341a4521557b9b8520001d07f4b6b1,
0x1051f4c294a5a0a000300b5fdac18e838e66a9480011a288ee3d10d3610d000327f606638e66aa0e,
0xe5c98a60a5e5274a86992d989b1b36dcdf0e400a52964d5381a61b6257c5e50f5e4004345d5223e,
0xe40074a5f07cf50015a79e68558f52668ea293a681d074a6095987085e47a822098f9438a40d6ab,
0x398337499f0e4007817a0e50b4615678de9641c85ee0f6a8f56813a5468a631a2a39047dc12271cd,
0x585d47668f6d136755ac831690e6ae4e951a2991711c8a3a0f6a98c2b2aa790f9418866b5b1ab5f6,
0x711c884daa6302c849ad418c80d950915b4759568f50b6bd5a5b28c532571e49c001647a0ed3ceaf,
0x5e4004e990666134e8004615a5b1df9713a65a10399aa4e80066593399186595a5b25c4e800ab991,
0x5696c79e11558f8232026a98c4209c001790de685690b5596690e7d2e1c90902a85cb8001c484c72,
0x5313a001b2420b8844240aa174e8002388a718b8001e83ceaf5e98f539692713a755b66d1d62e118,
0x75a3d6be8c4e95030cf95ecc1791cc0353a001b6440f84e9c36a908631eb5ede4035cc1b65861c7c,
0x20100464d720000430f435eac000ee3f480aac003c0f92f260000c33e57b305e47300d03e4182800,
0x1274a86faaeb0000ee3f4a2ab4005b8af141cf3951f686ab000caa5d4fa669fa6e9ea7800aaeac,
0x5edeb3d90e63c35809aa63108ac8000601a972b1001ee935b57b800ac0a628565105cf3951f686b0,
0x601bc6f000655a14b6b6002178401a6aa11420b8ad4005b01a3ca3585e126a1936b50941cc9ad000,
0x7b800649954d52d2819e7c5f3632b6001bc685a8ad91f41c986f000741d20cab70024d7b92a48d62,
0x2992a7b8006f0f4401ee394c74a8aa7742b9626a180b04b5bc002b67b92a282737c4ae6312d7cc59,
0x73e97685307c4006f2b09625d5ea747c4a6284413951f171bc001274a850aac7d47df1000e8394c7,
0x284afa7935010007c69e4d5381416e4c0043a0e531c04002b4618046f5b701000a70a6594413969b,
0xad593420e62e196856115b01a0523584a036b62eaddbca5004202685ea810ae58084329840400004,
0x724f8314800000f7341006a126b5db441902e215200004e9b47555082a3eac9e403dcc736600409b,
0x9a03784d79665d5010003d8e75ede4202112e08a719106b480000808fa418282a035cc542176d824,
0x791ad5ed109d43605e42228008fa416be8c534c33e6607317b79017086582000083160538042017a,
0x4e9082da06098ba9d004000ab83e7c0dd7a9a13a000107340f065e49d57b26c0008880041cd7d80f,
0x9843883df70453a000045a54e58d60751d93c9b422a5726e3e905afa314d30cf0442606b4a3719aa,
0x53963581d4764f26d080534c33e510981cc5ede428c179613a08e0f0e08f9a17a0d2747f42620000,
0xa308083160829506d9104ea120a9df95c2c711c90c42d646057ac217917b200002448e8553a00169,
0x7900f735f1069bc001ad4e9104e80095e110848d7d5f1000f97ad3a645c484a130b1bc0023e905af,
0xe400a9d580e5de4d289a29ac2715b79d56010804e9bc5a54e581d4765b42289b95c04001bc8497b,
0x6e157dc060cdf6228003eea975d125759072159539aa91599599dd374889665507c80001695814e,
0x9dcc8560f63017014ea3923f3217a63d7d02d4d7f5fa0983e9509b0001026dcd77c0f7ca75645c4,
0x3f5f1002adab0a24011935dbc0028c5353a001c48560f01406045f70cc237f09c001f29d591711c8,
0x9cc00985274a8691d24b389986ce6c98400a50832115ca78eb739354e1b3661d19840049d2a1a474,
0xa78fa3adce4d4d5661179cc00a81274aaa11a47492ce263598a8a6ca8db73c44b47ea4481244f4d4,
0x356b4001274a869ab000424e835eab000eb71d7caa4003f4df326a7000eeab28100273a50832115c,
0x3f50035d1d62cd572ab8000d62891d458a536a5aad8005e98597e5f000d62c14fad40020c843e91c,
0xa323f6bebd0012aab0b738abc001dc8d590aec00ae527ab24b66eba000a629cfa3aca228216ae400,
0x206be984266620645c27ade75615519e19f085dc9dc6c9e000711c9aecb7afc0028c81952be0017d,
0x575893c91c0d9c66aabf9e1dd77e31accab770f8214a8965f226c1f6898c39e5f545890002c8c0a3,
0x3adce4d538656bf6261885c2c570000e5897506962400726bf2ddd66d2bf001690e5d47654e86db4,
0x214a8965f226c1f6898c39e5f546c0001890b1df860af6240085e122bc06845890029420c845729e,
0x309dc6399f7e151059836163f954e49ce61001dd77c6c7718eb01c6809ad0d4f8b00006aa312acf8,
0xb002c984f88c0356a9c380abc639dc984006b4a3206be71a61099986a98d81a6c86eb76dcf162e78,
0x1b0c477e11019c66a907aadb6665d59cc000e6ac7526c002bf625690e5d47654e6d0695764b3c995,
0x9565b60d98799b575a3d1b1b09dd1f1ee61000d79cdd66d1d59e2ab6659084e73001aa64e109e000,
0x6659084ebc001d68f4c40f4ebaa51f62186742730015c49d2a984e23a26c8316053a73454f25e966,
0x6d1d59e2bcaae730023d9cc3d4c923a6e97a5273000fe3c96695583af1d56d23d90daf1dd4cb0400,
0xb14006b4068ba1529d913e9f229ac4000240aa17b0c009fe7799d85b08003aab4ad000388e872a73,
0x2bf6cd8974dbe4b45d619d29ac1fb1800624c80b12d3aa13630387ca5e964a65e823740f79d05c,
0x8a118b20c8ad2c6b1d23b180071235646c37ca11b080501831085fcb20002e63c0f2c471a12b16c7,
0x8b8e929cf10f05a9566b598259421365abc67d1853191615f2a000d7306db1c007555065a78af22f,
0x1a9663925b5e86a0005a9542577c2a848363a8d56311c7c8a6b28001043db1ec7001aa6c9c3b2400,
0x1dd4cb2c009fe695e96695a506159f532c7001894b45db1d232ddc3b28f13e8a6308d97ca064458c,
0x3e9ce0d9c6636ca4ee73001c9afec3b1d23a6d32a5297b1c001043d3c43cb1e5065ac70016695583,
0x9dd5167ccf771551b2c60020c5814eb0673286c66d9b475a3d90dafb262e3a4a7b2ec76246a20eb4,
0xad0fa73836635cb62ec61043c8fe3c6bd3a940b93fd7a3d59f61551b18004c9301745a9ada145e5f,
0x5446c33d559dc003558b3a9be0d9ab72ecc000410f23f8f1af4ea502e4ff5e8f567d85546ca00083,
0x63118410ab365119dc00b292347c5d16a6bb32cd97d519dd9f7705a000ff26ca673917686cd00277,
0x1043c8fe3c6bd3a940b53917a3d59f615511680048e9b4ca94a5e9b002c61685a000f13e8a67c89b,
0x574f2168e23a1caaa4eb35ca69d49b09dcc3fcfc608d848d551a45a000a185a0e6aa77169c9afe9b,
0x1c7aa4eb6092347c5d621d061551a105b1fc657125a0dc6500261a71659cd690e5d47654e6d0a7,
0x322c471ab484ac5554005a439751d9539b429eb95767526c27730ff4617a194a185a0e289aa9dc65,
0x206129782c9dc005ea54958406159f7e14c2e9af9467300191711c83218c3a988000a18a22fb20a2,
0x210a79cdc9b2155000b9326438f29b1043c9ce74101f41712d9dc0b159dd9cc007ea040e0098bac4,
0x29ec741ceb37cd99dc0065abcb09180c5917f1f208673001d5541969e18eaf118555887c8a63ace5,
0x1830b9d25319f20c00ad0a11a8833e8a27762f1c86a000eb37d07366b4001c4726c3844069cddb,
0x5814e555b66d2c9758e98f6430d5afb2e771a8a776ebc460839542584d910e1f29640d730327d465,
0xaad55000c9289dda6c720943c4625520ddb9408a20c001696519465000f25754eb05691a8001960c,
0x1d5541969e18eaf1182e63c0f0f4a05669565b9a9835e8819da743a59f10035531f914451000e2,
0x466bc755b66d2c91c9d677ce98f6c33143d81a9b2fc83000c9a6c516d9b48f6436bc3db2cee20c83,
0xb24e98f643ad1afb2e812815f9d8a27762f1ca77000fd402b835cea4743671acc9d80020cfd400d7,
0xee3d2813e8bd2ed667f65b0d4813a6b9000d6289dd4751c8bc2c2821237dad364e9aac006d9b4,
0x6d9b4b25078f6439d9afa06cb20c0020e7775550145969e18eaf29b460b9322433aab957eabae051,
0x620120c0075629af2c4001669ddd5aed96b0e69aac006d23d90dafb2e77000fd4016235d19af1d5,
0x6dd8b6fa2f00083289ddb11b66d2c9758e98f6c30d6b4844a001a2f848b39d40d735f507021b0828,
0x9cddb8bcada6cff4617a0dcb396a750300d735f90418f94e2f0019122a53a6c003f5000f4d7a6d1d,
0x530830020c5814e145c4726aba055f20e2f756c4af1bc144006d9b4b25d63a63db0ddf0d5af84406,
0x4c25f33d4c33c00088207426b17983546ab00116ad8d76a2499cc0020e74458a58bc005ea566159f,
0x968cf0003533daf108cb735f99cc0e5ea5a33c008bc267e0168fc3c026735ea5a03aab7d9ff2481d,
0x382117a5a5457a60d16ada6b35d1f925a197c00204a396a2f0018e641180e0d626d1d33cf8204a3,
0x63cea8218c820006be3f0f00997cff4617a0de5a2943e8265f000383589b4762f3e035109cd7d603,
0x96a2f294f80d673820101180e94209024cf001cd82208001f29d58f09dfd9cc00aac0f7da530d892,
0x35ca53a8e4475190d9c65e8d80ddaa968fc410a826ccf000ad858a033e5fa6d3a3fcfc460ba5e837,
0x3f5009d8d77291d62d3a001c883daaab5bc288ab3a500ae0a835ce426d1d360fc3600033cfd402b8,
0x29c194515a439751d9539b45768157cd833d3a28a16280eb37dc762d1d364f88bc370e1180e400,
0x7d4422729b280003e1ad719aa4118c144ab3d5186148a5459f186537d9b11940083e2f0dc3846051,
0x1bd7397c3664b33c0026eb50e25596983076ab546051785e000f56155167c5b950269cca817918,
0x5e8650d4a07760f361516f14f4756b5c24b5440062d7176a6c6f0006f4cf62d1d5440066d924d4d8,
0x179bc33d9b661a877e80772530a5cc1085e001685c25592c1f66e596f0007761666c5e92cda17800,
0x3589b53d1d458d7178f8af99876a4b5f1707385e00035179c483c9c731cd7d432049f7178000e191,
0x1b0c98d45e0005e1695c49d2a9b24b37d9b656c016800a045e3f5004ea6c35d714745e001513fc8a,
0x2acf5194269ed183594f1791d458d7661d892d86a529e4e1303258080411049cd19400572ba77d2a,
0x6a2016467494c3e33c00a50daa78f54e21b324bf61a014c18033c00044127349c000f8206be28c51,
0x6dd84745302fd8015a0122800368ff228d626d4f270cf228005e8a036800458cf4aa4b324bf71198,
0x1a4a00008a4758b359d886cff6497a2820f22800229dd83cd87624b62d7ca517053e9e2c138954c9,
0xaec51000650d4da228ff5709b49ca81785e001dd83c51360f892c3521281228510026ca529e4d538,
0x5e5db8f5afa6cff3f11a168005815d751d9831b45a45a28051984fd144001445e3b95c4a8c9311c4,
0x6d065000c4b0ddf3ba11360067621262c7153c650012a4e294a785e00261400fd35d19af1d56d9b4,
0x21000799b3724b93223c4717e31dcc9240d26c0066d958608a001d87397c21000325c47246575abb,
0x626bf1940049d4f4d4ca28000228d17691d62c9b001d5542bc460d66214f551f2229da26d5c5c084,
0x17735dba745e63659b3a613204389789b001b66d2c99ddd63e2b42ddc9624840006537cf12109b,
0x570847555065a78af118621f226d54358fa329ec6d5d68f4c27300d2100066c8a84d070e081978ca,
0x6cdc98487477c2a33c0075550639969e2bc460cf2e4c890db5ae5e6708d65f11c33c00726c833c00,
0x755969e2bc460ca5dc9baa484001b6b24d141cd8000cf6d9b4b2677345d641d11550d562cea70836,
0x6b245af46a0e451539698305a178a01948432471711c984a1701a11091d6aedb401000210cf228d8,
0x1680044abb58136144006d9b46c8dd0e400a196fa1c0455de379de95795a56dde4d17ba268a20158,
0x711c979a1285d9b77c2475839179635b05a4da3e6b40f736270405e002bb145365c85e0016356928,
0x5092d3408000296a62a2a8c65a669a3329d50a9f1a80048d1fa91204913d35065001274a8c96dc71,
0x2800058d5aa3e88a268ab268e3a4dd6be8d6d1d6944c07300f26c0068d91711f784cc91592321000,
0x31985a00ca000c8245c432800a2125a2a8e6be8d336515480f105cd358db774103d0568b89802a04,
0x65a6aa00b0775857486428000559583ca4c8f40d731cd15046849db89d961b4ca93806846c3726b7,
0x194c91c5c484892a8aa333c0032a88494a0a2975a38f26be8d336514880f105cc7350c1b4dc119db,
0x458d8001b626cd45828f280a0000ec44975350006d1d628289a2156328f828000b24a03a4a000123,
0x8ba4681ca1035cd7b9f9260d9001229207e7480d731859fe800a4d9001135883d7164603df96017f,
0x9fd8536400324d917ca9774da03443920d9001cc7d42b0d658368007bc353657d330d829d65104a6,
0x16064122003d00048a481f8c87480d731cd9398531854a02120ae139640836c00365c9b12c3191d2,
0x278af1963663536d7d3d00d03e4636400731cdadc466162e3d05f2a5dd368f4002803902b7743a,
0x4a13675556560f2638f573454849ad3e0f43645e0000d36e485f4f50005411a273d0000340f918db,
0x67c7c740a0001b66b53621000831613b4fc579e37a85e1a880a7e9d211c17b4cfa6a972805a35160,
0x621f72a5dd158cf001cc7345411a17834843d1db64ce9375aca2536a21b4759565623d300f26bd2e,
0x44d9b2c16273e661f4cf000dd351b2168cf000cf280a000163580d4364000340f36d7d48a5168d91,
0x6453c7b57d36dcc33db64d85a6b0d42800033daca25364ce886d1b226dd6345563a4c4b0ddf4306d,
0x7d9aa6b033381f764107001c4724394d9d58a59033c00584ed3f15e60de3364a048d1f325c4724d0,
0x15907481b40e5c33bcdd899aa64e8975e88569e75592000136755ac3762664d20001b6211c64d9d5,
0x3bcf86bc427341011a4647d7d3413c4d0006d039724ef3ed5d78c72559414900033cc90b12385c46,
0x474cb280003b0fb75d5d78d99559414d000491346b0dd3edd76a9c864124002894c688abd5e78d56,
0x751d929cad7752058d72491b64d1aca2531a21b16beaf562479095e78d7d558f2a062f221183593c,
0x20124281ea578ed585d4764ad7752058d725750b28000705e068d91711f7325231584877524000a0,
0x64ce92a1ea5795d42c51002af579e37a9562a0f8490003b0dd575e364d565052000161144510006a,
0x66ddd77c2475839145284d9d56b2bb6415a79ce0559aa718ef21051001635ca3577051764ab49141,
0x6dc71195e685e0da6595254e836dcd2601080e3e0eac38a0a00005e281274a8c96dc71711c979a17,
0x849610a8ed8f95e7a80f069cd2800038226641613b4fc579ea68da97dd0163296a606aa89274aaa3,
0x579ea4906a2007148c54734f5645c484c2c1c400704f53d40049d2a1c5240015a9b9ed5b0a06b20c,
0x4a136755aa28071380ec559e3579e83b4f3585a074a26665667765507ca0001ac5620c849613b4fc,
0x15678de79555e569e83ccfb681d21c9dd07c72001284d9d5559e76a9c8169903ed3a001b6211c6,
0x6856e4c1be60142001d48313d6b1b44d93d000ef376265993a0e6c972472a22891a9274a93f3453d,
0x3d5cc36ab70ad8761680538007220264035464c4aed423d5ef17ca9774da5080068eae645d29fe96,
0x6de1779995388e82fd9835df8509aa425907121584d4e68dd26851f260967364203c0690509001c1,
0x48d1f3f5001f562661cf5380068eae69591711c87de136a98c3910617cc83692227542001274a924,
0x7b4f5731cd53d4e711c9aec91b0e4e844064240077613190919664e0214f0002c538da65a273d0a7,
0x492a36de1789c6579a996557d3a0db73410260458fa0337ac370c3a6aa28508003c98e4246a20142,
0x5440049c80200004a9e66dd4e001284d9d5559581c5ac3e10956a6e7b56c50a96a606a87ea249d2a,
0x378c84889f275cd548006dac9374e9561b47523d584ed3f15e7aaae645c47200d630e417ca9774da,
0x749615d9d4084239accf60eaf5c40068d917de0f2717000069324fd570003f1a3ab991721f7630e4,
0xaddcc17c2108d7f03e6b83d2260cbaabdfd755904615a9067905c079bd77001c4645e03fcfc681d0,
0x172abd7c001d5640e06a93a718ef6b579001ac56171549615d9d47660c5c1e03fda063dd0749f4,
0x41084664357a5f6899563b15a9e488610a71195c48d5c00184468a6284eb610001d19b48e4f11184,
0x57000780ff6818f741d27d2b77305f084230cddd5fe6b8592260cba7f57c75579721a56a98c374e0,
0x571a3ab9915c1d2720f37ddaa6315e78cdd391566b45f22cec7d5fc58c9d0bdd5489a5319037f58e,
0x4626b5685d9ba7947c07141488f85d00177571c464579780ff5f183681d09ac215700054961751d9,
0x781876957f3e522188ba176b77f4354395679d5a46190721aa6310417400711c933d796401f435ac,
0xa66a3195480018f631a57f5040d50d0006a5455c791ea578ed3cd7c585d4765a0ab98f741d2755f4,
0x37551001485fc457d1f6639ad398e3374856b1585da798555a0190b9155654400488ba43696a62a2,
0x9090f05e639f9985a1d1395b343c003998e7d2025fd485c0006dac96d0dd57000721aa545d56d9b4,
0x5455c75579641ac561764620c56aac9e64b01d706a9c371a020218fa5a98a8a1ba8c65a65821158a,
0x17964176461840026e8f86c5c000791ea578ed3cd7c585d4765a0ab9d074ab7731e061c333e4a4,
0x74ab7731e03f1870843308ddd03d61751d99ac74571834697c3e5d55c15a6115183de96b1563b151,
0x1c6839ad3e1c73905f2a443774da778006743a7cdc7001793b1636f00003c10735ba001a0ab9d0,
0x9524e0081c0017ca910ddd731cd0b1f13682b114e96b62160d7d99a46096441b27f058267e1ec,
0x19164296a62a2a8c65a65bc6b20c779aa3998e7b0e46760791a08a002705dcc77800098167e208,
0x788ee1b17700250919af8bc007de0f271f1001de721f76a89c7760f6b0e03b19958d5a899707c5de,
0x734c01162f3799d81dde001d47655c6e9de7556375ddc6b17783296a62aca8a1ba8c65a662f5f57e,
0x9feb40b1966563097c0093cc4452b43c4d596800a04fd44cd693c00755b66d1d63e1db8f5ba035cc,
0x77de23e9ce369835a021995e2001b0131e69861865555ad05e178000b07485d55656610006c311df,
0x3682b17e6fa00e40d5967e6278c04f114e8969956c1e6968006dac93e0c0314f217a4f1b0c430a5f,
0x1301637a4f38a032dc3a8a05e0006c0aa4f8484c968003e25a775df11c6c7de4f6405e178000b074,
0x93db0131e685e12655ad3e2b432542178003f4ee44cd693c003c98e179ad969df9fc2c1d20d84845,
0x7885e6a9c3719ad3e25f77e6e0acda5685f3ca6f638358085e0006cb0e4f1325f0005e56a6e1b02a,
0x83674001c6809ad0d4f89cc0010cdb392076766f002589bc5f9b000310b737de2001d68f40d731cd,
0xd5f97d45f392806741881e27919ba17c009d0a97742c835ba7b274000e4a019d09a077e24606010,
0x860af9d400388df146740005f87d7d91850041df9fc2c65a27849ad17c005a4279b2736aa746b4f8,
0x9cc502a5dd6a9ec0b227835ad17c0087d839d2750b07484a176b4af3e109368f1084ae994ae001df,
0x508a0178000b07484a176b595508eb2b80093c5f56a6e5c05017c003c98e17cae5a4278226c9fe80,
0x27c957742c1d20d8861d6e98a5c246a164f6c05e001ac561de1795c17c696d4bd798ae861953acc9,
0x17c0043d513ccff579e368d565dd6136552a5a98a8aa3196999bdcc7345e3b0ef569b66b5bc7dc47,
0x7999b42555afd9556a259b96c424006d5b08f50f0019b555006559835e259fd195b109000ef6f1b6,
0x6a8a911ce63919d8003a5450f425df79a18b0dd6654bd3ac710024f9d2bf19d5a8966e5b1510010f,
0x56abb554003a1989fec37595c2f5423ad51001df862c375995570bd3ad4214509001b66b5c68a471,
0x731cd779901c55519e7443de65450966c7100217841aa3998e5567f060287e155002c3069d68f95c,
0x2bb8f95a5dc0077e6e5695178a4f3f56166e4b5540075abb57151000691323d42400831619bd60,
0x5864f788507597757071001d47661b92d5c6e9771b0fd3b99b7757e358a9919166628009c177318a,
0x29fe62800579837aa6b08555001a3ab9913ce96a615e78deaa8956a8c65a645f6b1581c5095558a,
0x7311a3b817649a49fa6386d1f5a198609d1395b317400041cd7d8190226390a080598e399aa8381e,
0x585d476587571555f0f9754cf5e46229190610237a9ac5615a07e0c9ba799aeac92d8a5dd7090430,
0x34c62310b7308eb1c400459a1619c26f5b71880074155178001752a179c472471780ff3f1a0741d2,
0x5f98091a0109a6a09c1773177001df994b05c0000c4210b605554001a56b425d48f51f5840d7324c,
0x5ddd847d861c400774a91909c7bce49643701e316aa028398e1622f8017d6ba531600066cb0159d8,
0x76e4c6ea2f5f44b47d3c34d86001e293cee001691c5e293cfd3b9615d9d4764d66e9165c0241619b,
0x5843d922465f58600071832c358560994f5730ee618c42dcc23ac71002815c10035d19641d56d9b4,
0x8f57e62e4691d160400f765cc2c56009ccfa00a96f00029841595c5619d9830a7130fa9197e62800,
0x7657035a0c6e824459695dc585c00062a816f20cb0d600f5708f500570d775519641bc0016b131c5,
0x738eb2859582e256a9c2002469217d6f400764a73e8eb62ca1858a92b11c5dc00a064f3f5615d9d4,
0x1056571577585603d5cd15169b0e7f995967562f6d9b412cf83c4ca1c400708a73d054835ad15000,
0x5842c938f573617848c82bdad48a7f1162776d9632800711c9545551c52a48c6aa769aa5dbc5c0a6,
0x635e65dc0075a4c310c834d145c000a8aa33d000299657085448d1f73db7685d115000832749d589,
0x6f6089aa802a4c6775220957d911890011f195703d15c09d777566c9cd8e5c00037ce2324e2001ab,
0x9fd891b0f16358900010141df0b227835ad6f0006f6089a84b1a2446340053924311958c1ad835ba,
0x74d70001613d5cc734544a8e25c1bc6f58975a4c310c83c4de450d515000570277566c63a73821aa,
0x600bf7e1890011f194f4a597059577722738088f7bd7000170299c229d700024b5ddc372192685b3,
0x1a0006dcc93dcf7002965ddc89ce027bc8f62400625d35ba7f09a087e2465f8f79e9827340e3dc00,
0x571ba7558e3dd2a388685c054000a6595c229cf70018986cf73c57e91a089fc6c910689a82705dcc,
0x470d5150004a8e2328f486c651a18e7722f3117e3c46800177625c3638b7770ca000ca5a454751d9,
0x9d5613d42c73e17654f700109105868306800054581d47660c571ba1a0a629ceb3c4a1858a92b0e4,
0x299651a12362a9aa5c680006847d70830f7584f5731ee73da11a0005a469751d6580c4709700020c,
0x4250f831e6585603d5cc3ddee9d5950b2173dc006627f1b050759bd570bb259d57e18e3dc001aa9d,
0x3d0ca309cc5c1d48306915000584f55c0007b9a1539e63adb5758c2308005dcca70db4758b732800,
0x931a16d5e630800189165a1a1538eb1f46f998c20016bab1d41896134e4c1a000150684a8f747c65,
0x28000144a0400f8508d73151914400570bd754eb3958e2fc987e0bf00068831615c1cc308d634d00,
0x400680010f6cdc3195ab3d0c2000c247d0943e0c7996158170731cd2fe4c318513acc71bd00a0198,
0x3f5615d9d91d1dd8324b6e89c19169654587dc58000a0309e66546847d0985e180b068000686848a,
0x2ba1814400188d0188005ad0947c62340680024f3f56176474324d6774ac2a4aa470640006838a4f,
0x3dd980e7f5800a0522582daa16000160641a20c585605c162731cd1446247c3d8f55c2f4bf73995,
0x571167558063a033606477e110ac059b0580001a05217190005a56b131c562d7e45a4691d802c410,
0x280002b4a57759b2c1d89897e600268bdf863868000588316158170589860f5cc736487163d5f4cc,
0x5e465f89476a0466ddd120480019813c26761f85f98e8bcae001c55f9808bda8738442aa038583b,
0x1c454a04514a9231aa9da6a971624f3f5615d9d4764d68311d6e9161a0df281682ba629a84009dcc,
0x58d725056975cfb4d1dd640ab720dd6a8510005d7a1c17b55e60de37a95a558ec3c9ac5605e614ff,
0x7045e61458001d4764515720c4a1ac58d7275cfb4d1dd2ae1848051000ed3f24f15000751d957128,
0x7b49b945ba03c5d731db1b6bc3f84d9fe80b0dc93187100191549c41a0006e80f8ba030285d002ae,
0x145613b4fc3655e7aa8f4a1256dac9571d6374e96b169160711a92a4fcd112000a2a8ea35af48868,
0x4d1dd75cfb860ab48094001364f5b61c400584ed364d44d9335b0d19b95aa213fa246a1440012288,
0x4a9231a83da263da21582800025161144ed3f0d94a8d44d9331a96c6d8689b89b250007647158d72,
0xa5a983d29919462001c1931835f66612d1f4f0d32b8001a962a2468a21c15605e8f4620f51f18800,
0x5785878db66d1d6280d11893f559583e23d6bc0d7312e1b4c01f1d0430f267ddb6ea502b9a31a1de,
0x2f1cc2c0003f06868eaea5a983d065a64b0390de10dcd114b10019d81cb000161580ed3f0544d933,
0x179853600068eae454b0a2591712887dd562549c77681a64745fa97874ca00296a614aa64b039043,
0x4691808ddd9f5991d1c9772c31d000579e32c4d868cca47c653d296645f7255224f0d332800780ff,
0x400d64240035d98686625245b3dc00a5a9834c0047d3c34cca000ca3b4f35f10bab9a0741d250566,
0x578d81797d78c584891532a9934e89a5e8855958a044b424f73f67492c8a1d0006d4f7798f700116,
0x361e31615645681424c247cd0474d73f6749248a1d00032d7e47573359ca3f5be308c2000747a1c1,
0x1d00025062751d91c5b46e9635c9316be461d12a48c6aa74cba694ba5c62000741aa89a217c5615e,
0xab9a0741d21c5b408ddd58d7c42d18a214159999a267d772961aab322800578ed5847158d725750b,
0x705a3645f7430002996529dce3ad9528614358004a9231aa9d32e9a52e97308007a0ed3cd615d9d4,
0x2de357719967d3943c002c5a364571621d27dcb92a4bc775cc0544206e529a99f6593906c005f495,
0x2c8a9a00b7001df9fd9b660e8480009d59585c2c724b78d5dc6659f4e4b70027492e75656170b1c9,
0x2c0b700289a21585590c48a99a5c1b7045e43db5798b74806c5b9dc67d3933596525a174dd166ddd,
0x2c4ae001635c960751d9455b46e9316be46308d62dc653d29643122328b7000b734e995f5c12c5a3
]

private def ch_0_1 : List Nat := [
0x18800344c41b26e9fcaea213fa246a2b8005615656a3d3c8f8445af035cc6592e1b5db1f1ba940ae,
0x2b92a48ca01a841a2468a21c17b49b5615660c5e8f570730f23e1af1b52e1f19f999db8bc4b29cf1,
0x1d0004d93130874001b63bd696d1d44cd601c4001d1e37a8941888a360582dd364cc716d9b475961,
0x5a566344dd6c9c91ca884fe891a86a0012a1aa89a20741c55678d5e574ed4cd61751695983972472,
0x5a69634e8b144dd4d0fb765dd3d0a827065a668c6ba04228d82a4ac46c6a000f3aa97f7808a00133,
0xa657d704b168cb01c400145343edd9774a82aca92b11b144006d8711a9635c95d78dea55a8850689,
0x1799f16ddc22a8112d7e426627619812c003106c788f19fc4b09a658182109e6622800a58d33d065,
0x7a823775694d0040015e361e37a858454515a5606bdd4765414e4696e95691871431223281b70583,
0x6edbfa96a601293a81264b295a85642029f120621d06a4d93158d7212de83cd7c42da0741d25055d,
0xa1a87a268b120ed5f1617528f4d933a39b60e5b47268d3bd2f5987212c005795778c480000100803,
0x374ef146924cd39a41635f1d73ee88689d2a268b6828e47a8d1880059a695b1d73ed936661814400,
0x189364c5635c97c42e885155d7aa89a2e9634cf419699a3690a4966988a43e6607304310c006d9b4,
0x32ccc54c3e000d213c6954d135111432db91b16e539dc74d9f749a4188007a0ed3cd615a9d476597,
0x5a969a4939a428d18a960f92a48d4b32c3e0018c645c818800a594aa2cf4a2065558f20fa6218927,
0x3adce285a1859172a46a0012a48ccba654ba5c690011e5f5c17819a255dd77ca92b0ea24d9481218,
0x772621d2b3a05165f9983ddd816c0077e651cdc955474000cb3591d1c80049d2d32cd047565298a7,
0x1a8d21c85b4e4cd475491b1dc65a699aa622c8a33e042730bc45cf76864b06c001d06c1b00067c5b,
0x2ad933a41b001606bdd4765ba9183e3605845471a250ca21225595806dc16f5831796a1a4caa6697,
0x6d1d40f8004d93158d7206cec449d73ed565856a76688a269634e8b3d065a668da4292665dd860a8,
0x64e181780058d720f8ec449d73ecdd5596aa2289a2e9634cf419699a328da4292665938605b00160,
0x35cc7347c7419f76dba1162f3797d7059a652181a4006be8d8f68b562881a400449d73ecdd5a999,
0x4b87c7419f76dba8bc6a47a531a06a000455f4de704621a80034e991a68e4ba8ba2156560f23e23d,
0xa2cf4a3865a36991a800179b45a5d4584fc1aa961a4f41946900289a2156560f23e23d6bc0d731cd,
0xa3d335d0695b1df1a961751b43bd56a2289a2e9634e8e3d28d1969906c003f19a7b55a26e88a58d3,
0xa56a1a58d33d065a669aa714049cce12c004cd465d0430004ba4ea0a56a110d5e59de37a81b6d85b,
0x60d2f16c00705e08dd9a775df0181f74a59218893a994861694e59f7702a881b1185f616c00a4ea0,
0x9906a00286a1c690004358c4ba196fabd6755de379de99555d3b0f20f960561d94c6456be3f16d7d,
0x3f17f2e98f7e0710006c3f176abd671a86c0019a645a3775f7270127aa4702c6c001e03fd8365da0,
0x7dd6a5d833862af59e6a65d1518c4d811ae05106905b12ae427da2d01863001398886318c00780ff,
0x3b03e18d3118c005755678c6c00160561af751d91b11e1c59a18988645dd77dc4319cc3209d148de,
0x1a80055966956431dc770019a18988645df710c6732c3322063789747aae68dd2454781c80058c6c,
0x5a5d68f5af4b8773e06a5b15a1e6571a8001c8f242de03fd671a99763e699a91eb0c6d5fe067d078,
0xff9e58f216734218c16c0006c5ba246979529a20634d9336d9741a8ef1795679d5a06c00561b4,
0x5580d791ea179763b4fc57862645c44a4de3205e0005b66862645dd77dc44196c0a8c889d292b05e,
0x455969a863000c07305e7a1ed7955e7a96126c5e0005e495745b1df4f99a584fc178005615a79e3d,
0x7de12020770006d65a6a1c80076dba942535f46a002884968a5d28e6be8d9451e6e80f7305876c6d,
0x37a4e1dc73724668c2250a83a9a60306078001dd77ca911c2a0a5ef8c26a0d424725f97d43205a59,
0x1d02a0a63089e6a99824725870c8c81cddd7be599389c0d5f77e40805a121e0001e070116271e000,
0x221205a03131233284c0004c49d2d1183d34114130009684c1292a150df29c4c0018e1c87847983,
0x731cd3c9af1e1db1a9ba5d0dc941ef5f435479f560c740a8298c26a091c90c8c81cddd9664e271f7,
0x18991775df712130a96a5a627378c82b12918c007a1c179567579e37aa8f584fc18d5855a3d5c24c,
0x5d9294f9185606ab0e698456742d5679e45019c68498c1c1061300070dc9630c541a062f86a0019a,
0x7e17f479a0742b761e06435e4b0d5599c5e001b6b255c751d6374e9581ac1784c18cff3f1975856a,
0x9cdaa16c00179905e5846b05a79d563e06370e02b0c8c8445e001aa6310818c00711c86a98c418be,
0x61c5b791e90842355a6b33d83addcc42c0f16a3e16c0016c5a611c4722b76a94816c0079d563e05b,
0x6b0ef374518985100163178dd75cfb6a9c86406a001ac5820c178004a1d56945e75871479a0741d2,
0x74a5968085479041b9817307800129489617657f899f47e1fa665dd0bc127d85b0006a16d295860c,
0x84c2c228003b15678de916c788c8801c51e681d0add8752078001d68cec320000665667766a9541f,
0x758317e2332f82d3aa05605cc0c030001a0742b773187410ea215e42f82103e0699e3eb0c8c00212,
0x7a9a5485b1735f61083374904681814783000128755a518d907108a6b05b1e05a9e48c47a715fc71,
0x575ea485b1735f6044337dc42001e03fcfc65d8f5a8516b5c66a98c0c163178fb3b1d7641c41b15d,
0x400fd2ec71001d27dc2f7d8128342a06a3e0bc0078e558f01f02df716c0063cba7f451001633b06c,
0x9a828834108fa461c52a48c46a703ca68f13ea975898272c2f000781ec7f1c4710012d510d21e000,
0x9542f0018822cc6730513cd0359cb9639fd16d563b05a5b2265842f68c3347a717d9fc25c52085ea,
0x989fa0fc2f002136b0dd201ad10928755a54042f4a522585d911e262b1f75b0ea3b0a97a9565981f,
0xf00011c55774300003066862645dd77dc4721aa0bd6a3b46837967478c84a55e11dea2a4e465d8f,
0xf0330f000495455c8420003c08ca97bc057d5fc3d5d9018ac9383c001dd83d70730320adf596005,
0x930476e80f765cc734d909dd59a98e099f80620d89dad1a0006f62f63a089a82705dcc11c00855f7,
0x118cc619141ec0023def0d4073e1ad8482c14e1837a4e1248180e5e060710016a3516910956560f2,
0x23d6273dd1684940012779a6123c001fc3d258bd49d173388c00054388af49c46331141fc004a923,
0x37a4e6e849018086f600846591ec941fc3d6c08f2500047c651f4f4250543899e625cf59494001b5,
0x3cadd901c6027d5f96a8322526a98a690ac0c965bd06a1224408938320019606217849ad24627,
0xc1ac17a0c4a1d536dcc73556560f29318e0c9c4724cf544a9b0def9a611015f9062122440693891,
0x641c4485281a9ad6c4ab775f61cc33088d8a1094001225f46824561831ac3b1565d545244003f0d4,
0x1f94f9661201df90600c98832000301c432759f50a82384a59020320016a585d9831ac3b0fb75d56,
0x9207e964717e40701615258000580c988710005e832134a1d564156560fe5c24e731cd6383247a48,
0x3c84726c003652875556560f25c1cd63a736a8960c03c64231126031c5bd6e81a89e0d6b4960011e,
0x765ba26d7d47a511f9af965f1484373f89c63a089a82705dcc0c800756535c89c002466bd2155958,
0x26c00751d96e89b5f6516bd21271563c98e8226a09c1773096000c81cddd77cde2a5ef0c969259d4,
0x2b0de0900047a48161831c4e41d2031982a8c2256b60d26d2a48c460ec3d37c74000ca97cee0f527,
0x6f63d199ba09e6a0620d8c1ad090007e2037e4353e1ad092691ace41983a89424000240aa258343a,
0x15f95fc18392171982f00169258d94a1d555958640f25c1cc73629638a97be736a8740917f1c4e4,
0x7a891250fc351ac0c9c4725515542417a0cb0d28756698466555958641833c970736294798e2a5ef,
0x7c899644c0028caf5af7063f66991774957dc1f0c800a4ea0a56a11302f7a1c17b5e559c5a579e3,
0x9aa2706203175ae18800751d96ea516be8e94d4ca455d3c98e67dd08202120e831880066862774de,
0x7761307c389643800196a4a91a39b189c5d0605d00169a486236691a39af8f6516e80f731cd09db1,
0x28ea4692b0596756536d9ba76c740023d9455c6e9d5541901cdc93f951176c36a9c68440617400,
0x1885e830381766a9a4837300f036510c8000a42b7115120c001d1af8f6515700f73550175c41cc5d,
0x5400d5723d17400711c9546c3130003b4fc59d57121e379de99555a351ac562450c84c7057b60df2,
0x641c86a8dd6d9501ccb97745b188009aa6996d7a454811305d6b0ec376c94e85d0020c0e0831cdcc,
0x33c287555007c0b805901c0fe3a84d19a25074098004d000626b0740e1af1ce3d5415c0e0003edd7,
0x189c4640380005e574ec1340017438711c91304d3edd764038001ac1d2116bc0671a3d8fe126a95c,
0x6a8dd6b488245dd9641f254006642ca4a0da468e6c5f60cc22a1091001df8c999174000e2bd3edd7,
0x7a57b95645569f260c4d0e0ff4617a96c956b2bd1d1af8f55c7558471215228060e00075d90711c8,
0xa38859789575cdd641c424436001ac6be128f470571502540055d5642c74001e87056755c4878de7,
0x202596201f22cbc9545159cf30d800780ff4617b5e99796e5659da042cf95983671a926a98ca4504,
0x42e0c571ac754fb4e8dd8988866566776599541f0d8000d99a645dd77dc884daa6b0fb375b622150,
0x7e242030950019a621df22cc62005125400831ac8996caa1df668910007478de99144d0d848585d4,
0x791ad03dcd89eb1258003bc5f711c86d9ad6a950228e0255e0aa17aa4a549a25ca44882028e2e9b1,
0x84c2f001e05ea689716ca4a91a39af2663d9055c540ba7e0960ddc484c8a0b1ad89c9600063ac9c6,
0x7da630cdd2080320002fa18695be8a0c96a564380d963569e755d563cd8f65c91584956b09666991,
0x6b5c6849aa1c01a734e63a89703de490886206680d800320ea440c6731ad6049714a1287241069ba,
0xa59354e14734895000500f6ad1400049d2a3495451da66e1e6254000741ea08910000820a680e000,
0x5025aa047d23a8465170673d0e882492289623c45000294a59304c85c19ce53a0872580025694,
0xa845c26523194763d0e882492289623c432000410f6ad26400a529634d3ba685c4c876394e821c87,
0x640364407084a276e810791ea7341998c389080c7e18e399aa7cc918657a95a682569c14087a812d,
0x13712e865bd58569e755d567a0ed3cd9aab9dd77d97862134bd6c65032726c375a3e570ba051d5,
0x5b1943912565d5856a6a9883f810149063e035cc0a432001c17b57d168db731b6b255c758e930036,
0x758e9442c3300be8183800032584ed59c4857a937aaa0a56a1a58d33d065a64300d99a775df860a9,
0x934562792d1719e39441001cc736031923eb0c2a0a5c384a17975aa6b5943a50821450001b6b255c,
0x7a885421aa70dc8b0e3e04014811ff105231951f1d8f4170e88249257d623c4410003d264417751a,
0x40147fc41a508734c96a6819002a0106a1104009040f04014065ea91e049a80b055dd06400035e4,
0x65e5495a5c6816c4bd7f0e1d52569c141813e50e1c21285dad6522708019035e4215086a9c3b0e3e,
0x84a056a9ad07a2e050005d96112e861d03200032780ff3f1765853712e865e959569e79a157559e8,
0x12deda869634d5e7a99a774f4860a919594392993785865c302b271988210fe040523eb0c2a0c5c3,
0x35441001c166a18650de8a8c86a838571d68d2c30e0008ea3bb0c38001e70c8ed3f16755e93a8295,
0xf0006e86406a0484a175fdad454e976e2e89c72659289a95620eb077454a04a9424e4260d7ad11d,
0x3303d11914140004a9274fcd114000561560f2506418e65a271164e1ec7f0f5b023ddd1ddd62a48c,
0x399af14072379db11456002178602c15000125948117f0311598818849ad3a43c485251c9db11450,
0x89d969aa6220ddd030a9810584a9273386f12905104003303d0ed02160004a1256dac93a44131646,
0x7742c89dba11986450410004514e27140004a92719cbf3884a0004191a2f6bc503784514e126b62e,
0x3d065a64305f4db731cdadc56561563c841b25aa70dc6756c3759ad639939cc4a33050379947bca9,
0x218ea3e59459dc195583104003b43859c414dc4b2e5578f2555f5834bc3800048579e37aa95a58d3,
0x14a3d8fe6a57013755903f881419aa865f324438001672e6558f01f5f65970486650ea158001fa59,
0x76db6160000e1610c9e37a53712e861ccc87755984e451052f159e83ccf9651973197b219cc97897,
0x30000681891a620300c00053142126b464000de160f573453142126b45c0019a774a92b0e469dd5,
0xa643017194125c13d5cc736045f57f1900c849ad3e2276e80e1ee469887f6bc3c0f5aa70ec3129d6,
0x6a9f38649103000584483b438002a0a84385d9743b52559d755616f3ca9512e9634d5e78dea3d065,
0xe1371ccc8776131052f159e83b4f33e59465cc65ec867325e25c528f63f9a95c04dd5640fe20506,
0x856c9641d5030007a0f965c7096e1201a150dd90979d50955c90c380000ca4e865616f1d1e37a645,
0x584327a5184dc4ba197b5e9599143859e5596d8365d2f7c97f5f63c36c2e80e84124217d43501504,
0x7a5589165501814848700f000705e0668380017b60cea4bcb55f63c05000130141500c780ff3f176,
0x56128496c95d0e950c6d1f2587d4051040014c45192126b5dbaf1963f83d0013712e861cdc955de7,
0x154db731cd0f4280b02b8484160e65998210a000711c95455599583106120a01880428001ad01a4e,
0x60df29152f0197d5fe1236dcd0b01c804280019a0f1611215ea4deaa82957b6a1a58d33d065a657d,
0x3b5610c9e77a53712d7b564f99147001a120300059e690a0ff3f1975843279de94dc4b9557b1ad59,
0x978258f01305604080008fa6897085b0e5d818290a000374efb253a064006b20c0640c77e110e028,
0x954238fe6304c0e81013000702f8c8835e05ea56951850812f7d97f041f8638e30a15a1d1e996c85,
0x2764141c100a0001747478de9202455ee60730887821c0e239776ae964914bc3307e0525c52275f6,
0x9165516c880ba5904c004dc203a813568285e97b95a5d6146e7312f60413001e0872ae319cc4bc97,
0x7c9f88f18e0b8e3a12590d421665f5898db04c007a0ed3cd945659704d6189999775df5b0ec1d166,
0x2224002c005bc1359d57121e77a6554dd5a3505d18959201e03fe452e97a5ed832225b4bd971397d,
0x3d065a640b584ed3f0d4579ea0d9946a50102c0076626665dd77d6c3b156599e39541f7de5902c12,
0x77e71404235b194816250780c0000c065b66b5c6755285e5c46a854228e004e93a829512ea1a58d3,
0x68c239c60507820000ac7660d36dcd14c13000196d9ad719d55e45a711aa7dded3803368d9a6a5dd,
0x652318943a81029571d50819071028001d48f4710a4002b20d14c2a7363e03c2800231895907dc33,
0x141cd89c0f0aa3e0d8006502e6aa308c42a75990571d50c80082dc70ea717cc1e0b800719aa0a0ea,
0x7595c08000031694955a561ed669dd77ca90a1ad0d8ea6502e0c9c46a8208c1d50a9d65700c000ac,
0xc800058179a816002c9571d68c02a0a0007b59a775df2a4286b4363a9940b832711aa082307542a,
0x2308c42a759907de157e9a308c069c8357d416908189883f0c927492ac339140d4003304410117,
0x8d91760832000cc1184447032000360626a988277303f0c818001cd908160580049d24ab0ce45036,
0x581889c3c4aaac0d8ee54418000cc11944470600f0004a927ab0e233876510360003249eac3384f,
0x2b050765cd36c0d5f6428ac06034003a9940a1d5638356a9c37220b71e730ea72811f308c2996408,
0x75590711f7855a308c339c9fc0140d000ac04e0d5f42a1c1d6571d58ec586a5948c413001ad3e018,
0x1243a82e256a8180000f6e9cd06a0d89dad04c00669dd77ca9035c66a8133a9948c6250ea040a55c,
0x800d7057d04dd49302936dcd81018378451c050835ad03000570471a01377c73711c95442404c00,
0x7c110009f155cd7741103400a4ea0a544ba869634d5e78dea3d065a6430030d46b16949556560f2,
0x1c4724080522c050000e0737241404c00224c87240d044385f57b8f0b53917f2fa010340077659,
0x352f60c388ac11018898b00b000132240d044386697b7c80d0001377411050b98f05b5f4088b013,
0x78d67120ec9544d6b16060d6a8680c0000b5a8ed3f167032861215778de77a5379555a351ac56245,
0x4551014009c9f5014050012aab0ee044004bc0ca4ea0a56a1a58d33d2991940c002865beaf1b074,
0x351d4765ac5a62c8adad46ca88c5aa70dc882c2e71c3a01a047cc5750d580580e989970c8050f036,
0x1786a3ecab04c00364d4751d91783e6ea466bd211b0f29418e8226a09c1773011001c1652185a8d9,
0x7a8115a9617505e570ec3edd7251566644201400774133b4de59d5e7a8112a4055f4050016a585d9,
0x5a96104dd4765dd1786a135e3570ec75dad559994ad21185b17d8140003001438669e859d5e5f5e3,
0x579ea2b1dd044385f4050016a58413765dd1786a135e3114ec3edd76b5f6559991852b04c003f118,
0xabc6c13567578ec5aa554ddac560fc9140d01400a4ea0a544ba86965c8f419414014133b4d976567,
0xa280c0019a7adc02d17b792580840b00001008036edbfa96a60101b0bc0b58c0c016865bc7478de9,
0x3c8ec3c1ac581587640b3840c6e810791cd269f23d9979717a0d21a9cd8c030008fa4130daf4de8c,
0x9a4160017d2d64405000298a129ceb04c004a927500d20440067c577ec0d002861a55b79c6c95d57,
0xa9ceb2f41b0003b7cd9d1d878068002f97f7e0180012347c651f4f4929926850005c0091a4482025,
0x1003f51935c1f0029a5f844a5e2406aa73ace5324d74641a001cc734daadc17a697e11a978901a,
0x355e1470aa05c00080230683b239f33c19d164d55102300123195b33d1f06482300044240653d020,
0x3ace52b4a57867c050183c00c000aa081e106c14238f00900008dcc734da06eb72388d05cf01197d,
0x2d9d66b5515706a0b1dc640fb3f969581d963a308080d4ac6c3e273791ba0469c04e810581f05c24,
0x9cc71b065962815f8460ec60714df4ed6b01c0003293a829512de54a6a1668e16319470dc67220b,
0x70dc682c547ccb6759ad0295c771903ecfe5a56007dd963a302aa02034169b490081cc7352b01cf4,
0x38407002865bd5b79c6c55cec3c1600f958765ba8fa4130daf5340d0004b79529479913858c6519d,
0x7adc05ec180004b795294799a3858c6519d70e0b7ccb60240a77016638140000d12de501dc86698c,
0x55c183b00b0b4f00f958384c3651375358c6be0b7ce4102828001dc8f98e042737d9aa6b63009400,
0xeceb394ad2967c01c00329230a800711c95442812de54a5912d8e10a400a196f56c0d79de41b257,
0x4a51ea859a044e16518c675c37205482df32d9d6571dc640fb3f96076414639ea04dfb01c1f6802a,
0x35e7791ea1b25755c18134f23b00b3c1695803e764e1089940942830dc34dd8c01c00a4ea012de5,
0x840f7325809c2b726171980d001375428a2e15c8463d5a5afa4a8ea440c00163030290b007a195b,
0x385ac5600c30c7075a3e03418652175a414088107d9ad8c1aa82c1e029ff09400836276b414001e4,
0xa1f3028090582800075076700a00095e3e07822028107fc27002861a56f56de755a5755c0b428f0,
0x741d002578f81e029f3028009ce08559e38fe550241d7cc1d000f01c01409d5a544fe63a73559e3,
0x7cc754797d05c24784eb2b417000934782a0ec1a01a42038469f0eb2a8280001a06c1a0002859e69,
0x638148081d791e96e8135581607e813e0173c0b806c1a0802348ceb32407001679a42665e087e028,
0xa544b79529046a166a9c3858c651c3719c882cb6759ad57019755286b158642105a40a569513f82c,
0x6319470dc682cb67580a0e55a4d93188ddc1b08e3c8f059e69659398799c6b9f30440001c25a4ea0,
0x9099485d694e59f749a2022306b99c7fc07002be205979a0f60217b8e0080004b79529a259aa20e1,
0x1a56f56de7a2657559574dc4302d0a3c1630f8e156160751d930c70770f24c4228f9af03410061f6,
0x20e765e5caf882440080019485054724272d80800001008036edbfa96a6010055916d77c0704686,
0x7541100010048ab905d525d90531f768811002894dc4358cf23b1600f9d94c5af905ba041e490818,
0x4c0075590665c40502c0480030c311e8ea440c1731b66b5c67d9aa6c508045d98342c7105f64160,
0x64199710140b014000160460a78416001d6571d5049086a9c6029ad82d1064c700501600163178ec,
0x711c9af0b30dd55791ea9a0185e99763e3998c0e7d20468009532501e409001d9059506dac976d08,
0x792160841e81411001375428a6dac9571d6418193e1088f5ac6be11a3a8c23a917da12a48100b01c,
0x39c14088090463e09c106e9e47d8186b59706510971ac5ea118e48e6aa190240030c113a9e15ee0a,
0x88118f8c32d9c3725106a8546d9948a0187901e0860504400041ba791f6061ad6511085c7004400,
0x75a3e03418652171c1103e5ad7197b8718c034007900d03dcc1c260034002da0a725c01519405000,
0x10055916d77c075aa861a56f56d5979e575595702c0804c09035506d819441ac030080001176414,
0x631c37205482cb67580a0e45a545dc8d6894d999a206c4e4f2689d267c0900001008036edbfa96a6,
0x2c006c6be9080b000ea9808b1440a00001008036edbfa96a6010055916d77c075a80812de54a594,
0x3c8ec5617602d366d9b47591030c0b0003e581d476531831af028c31c223772172380b8819964d08,
0x1d6a0204b795296680939d979a567a26880300b58d784d9b63bd106d1d630c0b0006c5993303000,
0x1e8315551e7d89a1489791a630540e7e80c000ef44176030000040200dbb6fea5a9804015645b5df,
0xea02a60844512340a000c33a8c17300c6d9ad719d54a1aa69508049907108a6b00a3b23356a57,
0x71106641b6754060000c7595c4a00a1c00d23884844ef6b00a0020d849ac3b15a95e3e088107d80d,
0x5a80812de54a59a024e765d8f9a56702c0a59925559e756a32561766b2458440671a126a8630b070,
0x40200dbfa98040156d01d6a02c0658c5e3edd71740100001008036edbfa96a6010055916d77c07,
0x0
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 951 78 0x18000000000006d00000000003ffe00000000007ffc00000000000000000000000002000080080800888880088001080000000888008088088080880080100b1079192e507c4000000000000000000080000000000000020000000000040020848000000000000000004000080080c00340010100e407000040040000000000000041001200100000300011100000110102200210001010110050013021420620d4000403942058000000000000000000000000000000000000000020000000020000002000000000000200000000000018ca01a420b017c000000002026642c96a000000004405140000000000808022b0900000000004a400000000011104000000000000404d14a03140001004480010000412aa8a888a8021800001bbbbbbb9b00001001043333333120021820925bbbbbbb998008808820920821844120024925d0eeeaeeeffc0001000024b0082402090c92c00430c904977777777777700000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000004000000000000114400450514514433b3b331b1000000000001820022223ba23802221391a1210333118100101ba2180200302b880b3b3a1a2339ba2823b31a3a23333a3a23390808007cdff3cffffffe027
      ((Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 125, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x7126bd78003c75bd7400011ed7da36989e831e738d1c432a5c4f1c6d70007626c9c8c26fdd45735b,
0x9e9847f254725d1575697167330b60000fc5d9841445a4c54141360001ed8c2363bde84c35f001bf,
0xd854078362988c72ee73d8c00358cfc3f62000ef2423029ca9a23610013050245d81941456685c5a,
0xd5ddbd61775ed9540f66001dab9616bd1ead931333e6231cbb9cf650002a06281d90005d57979078,
0x43d4c444004d946d9f66d9800675fc56f66d9d314d1ee3c230da0007c5f97a67caac0bd9c00d5abb,
0x17e60479bad114440028ca7ad767001073455c580c23030dd98009394330a73da0f95d9fcd9911,
0xda61d87ee850444da8009d22b717690011f3d97623f6878dfc8bae8877680014e5113648cb8adb68,
0x166e5d994330a73d9e7e7924e4476b5e99f3db6c003686748fda9fc4d9462e1c5112aea55e9dac00,
0x12347b6367a36d001c8d735dd2354d575e4f142841c171a57972acd8dde902420ac121436550078,
0x3a370002ad84a60b15ec7c94ddbc000b01aa3b6e0036d3bc818c1ed2a670ab4c4db400500e3901de,
0xa1772000048d1ed8d9e8dc400db659dc1ed8c2363b4ef901e877a34db400d0742d08000127077a40,
0x188504bead84b760005319262dd40027f67dd0000b83099373001f698853a00379f89fd9d43771eb,
0x11295de0005813f51d09ddc00188502a6addd8008c236a020e0de7edd93d9c372dc800dd36750210,
0x166acda000b96dcde11f3d9765eb6823f6a4713e531c57b8f0a811c0019f6748fda9fc4d9467a5c5,
0x87a128ce58839ec4c937841c17aa847724eda2e5b711cde2c747cf648d765e94e23f6a7f11c00045,
0x84a584fdec6fe6f529c2de4004bd32879ec961230036ddc8a77b67e9c275790c212a736ff7650377,
0x7b779841c1da2e5b701212a5c872762fe73961c22ee627b0d633ec7c4c30dbf7a0012383a2f8ce1a,
0xd60c302ab43c84939dec00dea30a00379fb7427f68ad6e504a5c2fe6c9cc072ee629d9f6de800,
0xdec330f05004adb4d539b95bf84a18bd5eaa1418aca100153c4caf07089c25b11dec0031cbb9cf7c,
0xb3055a362e3d85111966df4005d97a19c6f4d93b7f1e387cc58ba2e002308da800c20e0de7ed8b02,
0xdf8b92de76df5c2b976f04b7d002cc83a83aac55df8009ae736fcc29d9c250b6f7aa8fd920eadeac,
0x86a1c87a59bb13939cdcbd2db6ff7f002c7dfa1c106eca4075062b7dfc003b4300de4bbb21c961ec,
0x76b7adf262359f633f13deca7ddb799f930841c1df637dbb7f0484adbe767091c002e585b7f7b258,
0x1cf7c9cc21c7dbfdf53d50deb7ccbda170d2c6421811c000d4ab6122913fad610df40077a409091c,
0x96478ace104c92f26a1e84935962887a834a278000342cff3cdd51c013717b5f698a6432a5ca00c7,
0xe052f842b3349ccb14d450df32f70de000084a189ff81001755e5fe92ced3bf037ef7150de4dd07c,
0x9147c964736fc78a0377acc1484a10ab53c071c2b7780001f699380cf1d826f3fdc703d0cca97038,
0xdf3809b13d500ef32b7d5e5bf9bc98e00007d88490782000c7df26ce00049c241760843be645d675,
0x839ec0d1377aa8938ce8967800037c98b835d5e478362e1000761d49cb83002308da0ee0a62990c7,
0xdc8007b7769080477b760038029ded01241e127030a6c761759d5e4921bfd8540dde1e84a3396288,
0x877860013b5553142d55001404f4c430a73dda80dc8047d9fe98a640877dc7dbfe140077a4090b72,
0xab6b204079c342aa9c760a1314d2d33c0cd0001a20b13e1b86002b8b41cce1c00335557c4cc9b941,
0x96ddb96c000dc850c2adac81073079c354c4d02a490ce676c32e40ba9e8d21f880026434f8733786,
0x161cb7a695e24009e8df86d4c9b9f7e20004c53487df74967a9e800e22d30b87dac8795313e7dee8,
0x979dba9c007c5e9b0eca2e40b76ea7a357621ea700237b4f8839079876b2ac66edb88227b1255549,
0x7aa84770cd35a5be243721430ab6b2041cc1e70d9e94c0aaa787e6e7d32b23d0f674cd00141a9ee8,
0xa77b779dd8049d670841c177a40909bf3084a9cf689fb77b72e5b7de487a128cdc29620e509ec,
0xac50f0036de14cda0372013717d9fe98a6432a5c31e730871f6ff7d50deb7ccbda170d2c642180cd,
0xdbc1296c009e90f966ece22373b50f0021c961ec5377eb1cb79ac850c1bf5336f04b65acab7020ce,
0x4c2f043e76128b9b777e3a1ecbb258870cd001c243e5b210850c2ec1e61dacb170290f00237dbb7f,
0x43c00db344e0342dd73fcf3484717e604cddf262359f633c04c4dde76a4090b7adeca7de776841c1,
0xbe0ec083c4d53984aad14140781dac3c29b6dbf43e10015324f2f0708962731147000d9eb59d807,
0x4f21e849c2ab676048b9b8ec637a5b0011c7b5fe8da807a0b64c11c00004779e49027e29e308d830,
0x9020ea001dc0b0f05edb6fe5b841c1ad50fbc2e727a169d9c202142ab68804834bd2897a90f0012f,
0xd1eca4acc19aa7002c7b321c95cb79cc0f9e8003b4e1a26db6fd42bd1ea96c008c2360c0ed248e1,
0xa9c008721eb72a785aa7002762e46bb330b0fb650022fa1c86cac00a9c1104a73b2cb7a9c0096ef4,
0xd7771a9c0024a4ba9de41ba73dc4b78eacc849ec4e65844083b62a7002a7961ea7b289b303419a92,
0xa4b837e365d94007906e9cf712de3ab32127b1399611020ed8db40060d9275371db00050aa760d92,
0xbda16a9c00b31372dc669ce9204434b968903e577aa1c96372001ec0fa58c2d2d8721e20e590dad8,
0xd2f4dd34005d97a65102650000d022a27040eb6c002db6ff6c24a4bdb7727b365961c28721ea9edc,
0x5f9812171787e17889414d1724136500051110465077a001024b9296114e1ef760001d05f0fdc800,
0x95edc03f65001ec0fb65961c24b61c8788395edcb8660b600f9cdbfe0dded2142db2927e2456537a,
0x37c3b4ef3866290030212a7d958364b83dc6a700092db64bd96cc4dcb719a73a4834a25ea9621c,
0x1ec35e584e6608725904adc39ef485b6c002a789e4ce0f659457577a409f837a9c00791e292365,
0x779da7724090a7ea42dba107f105bfb0dccab2b7ae01edbb6cdf937095eac36582f61c9654b3a36d,
0x77b7590b6eaddccb3a1e962c77b36d0018364b837b404df80033cd6c4f7a0022793251e0d835d475,
0x37a670b828adec373385002409f88edfc007d804e11e477a7edf800db77c98b7e334757db7a61804,
0x99c2ee2000b1e7a872dc9e8007b110962d887259730deade670a388001e41ba732decc7b25887259,
0xe16922427a7b2588721e966dc4e66037a1644388e0dded234a6534ed35ed91676049c2bf27a00388,
0xe20007a1eba1b85001d475b09df8007a1eba3f6d002a78dcdcdb486dfe7a89e4cd967a0037c98b7e,
0xa4d353709ab6f296fdc250b8a001375360e8bdc2aaeae1d445c6ee505b8a00257b7045e24006534e,
0xe2a57e2445706e5b9ae25ff3d048dc8be1ed020eb2f8a0021c38a585fd8e841eae29ec8c2360de0e,
0x4fdbf72affe2800e2e585fdeade63683ac64d5373709ab6f296fdc250b8c0021e4be0e86a2fe2c00,
0x5f1963f78e001bf0e9424ddc20fb29e340062d8e684fde3000d106b2df4252f8ae318b63b4087b3d,
0x2693783a36aaf7903210b96b01678a0008b2b2dde3c00e2e1087259b888b52c59adeb0dce3083b8d,
0x70845c6ee505b8e00388769dca2a7de297d7c1f3c030e1dedbe338e9617f7a9bf5094570b8f52f29,
0x86a2fe3800e3a58e2e1c70789e38007ab8e839354dc3c7b230a6c37e38008daabde5ec7c210536ae,
0xd094be398b63b4087b3de3d3f6fdcabff8a0021c70789e3c00e397f87b8b87257116e5b9812b2e0e,
0x12f4fe5d851bf9bd85709fd52b8e001e0c537ed20239b273d2b4de297963dda773441acb7a2a7d,
0x535c2c06dd0a3920021eb2e1a83a2fe440062d8e87b8e7321ce3e5952cc4982cb869ef8deb7dcf90,
0x28a72509bfe50001acac31314e46587ab9283937b2dec8c212ab4309882508673e4c008be36aadec,
0xe5c009bee4023960027f1425cab4450c262992b309673071cc086e5b7ec3055c2bfd426ff950003c,
0xc25bfe540070610ad79584acb143966fd4270b9775806ca6e026a6c11425adb950030ac44239b09a,
0xc01edbb98001354ddec8c038e552f84a7f142addcc3018a62990259b2730709a086ddc75c275942,
0xe2f8fe64007ab9583a338daab84b797b1ef7c1c18414dab9c2116df05a64c6f2d75815c02e6142c5,
0xd3987629a0409a0001765e902681bb806209de6e1b2770036e07b9a001dca2a7d10790e4d3de6258,
0x12eef531f77fd84e78005f9811db9c87e6ec55f4e74004c53b2c39c0004612d3e530bce6c00d2f4d,
0x8daabab95e849f0059ef990bdc071b08e6c75b490f300c4677a500ae7ae004ac50c39ae7c00e7446,
0x4dd077c95cc01ce75b1be84007c0169931bcb5d605700b9812b2e12ab430e6ba00021483a078be33,
0x9b1d6d2700e89077a95e9de810f018a5289ab0378dcbde7ba0001454df97e8800b0dccae2b77d481,
0xbbfa500134530561b184e90002f0cb507a3001077a95ea243ce8400e7fa17c016e8264c071b85823,
0x285a62840036617118b0ab369169ff610d9003a5610567df9cbbcd9316c536400d234ad28001b1ff,
0x963647a8d90020e8be338da869f21a84b790265870610a51ef367a4118b0ab2ae168426139c4d8fc,
0x350de598dedd364bde78d90021e84a589fdeaa041806ab2e98004bd324339757ba400210872ac,
0xf294e98d9a4fa19626087257964460a32dbb7a5611f7342ef504c5284004d14c1b0df612ed7c6ed,
0x28662992edb779b05a5ca3012284000d428a4eed0018ed021ed0d3f858d9000a1e8ba47061041d5e,
0x972af32ba6001fb7fa4be94007b771a00b52da42e9000d2979d37717b6303bf9e001d826e27bb400,
0xea4002d8b1a17a8000cad125c7235e7193ce9c0098d8364b3bcf33e7b771cff42d11c8d793c71a10,
0xcf33c0033e83b3f84b414be16ea800a030314c139b2736033b0373cb9b3e838f1cfd51d049a85932,
0x3aacf180cf775328bb97285c7c45039bf4f70ddf4a4174d4066b70a259b75c24f2c2873aa0033b,
0x841c1ad6dfb8008eac00eac28ae3ac4fd3c879c863bab001c67318beb000966dd7093c71a1c63bab,
0x84b3f4bf4271b44ea800eaf3c0f73eb820e849c14bfab00180328bb1225cc7f0d6fc1beae0e8492f,
0x4e8efeac007adeddc6308d8ef7a23cea242ea4250e2739fc21eaae603685eaf3b6033d32a5ccfa0e,
0x843ab71a57972ac8707873178ae9823d0ca5023a2ee738486d5b7ab0017c5fdcc87259ae1f00a237,
0x206304caadde4c9eb8004bd3f83a36d7b79eb400eaf8b5fd787213c52a5a71273149ec09680eac00,
0x86738ec8006117e144671bd3bec4008b97a5f8ff1f479593b0002e0b9412ebc00eb6128ce3a838ef,
0x46e3ec3b36117e19c6faf93678faf000f9169645987d31581ecc0004ae3ec3b13e45a676d4599e5,
0x964b51e80c0cc602894d234ab434b83a2faacdc104b99f291b2321122fec303a15e8f01fafeca42,
0xec3b36117e19c6faf93678fb0001c8d79c695e5c50aac1e1ccaeb753293a5223a7c0bb9ae7384823,
0x17eec751a3441ec4000440f0641395ebac4e802ee6b15c770f894d234ab8ed0d2c7c83aab1067c,
0xd2f55aaf56d5fb25d97ad61775ed9540fb00034fec4f91699db516678de514536605a321c41a37b2,
0x2ae45ec00d5b575dc005dd7b6550340c000964bc0fb090814a000a0fae4b4094d234ad520e8bf4d,
0x8fdcdd5c001d19523e400670dc4c571dee31f07d5914e2fb560016e87cc59554c71d9500303a0094,
0x657b387d494ed04d5800da73282fb3002d19a21b83e2fec8003ff56d5de5ce56e87f560026987d66,
0x7963f87cc59963f001668fdcd8fc005f874ecb1e7961f655494ed04ec800050125ef565f874ec9e5,
0xec800d51765eb5540f585df4bd2b5690819c4c571dedb25303ec8ff8ff57797395ba1fd58001d195,
0x75d36519048fc00b46688221f97a2671fb5001957663eb51c7ed0003fe3f68e3f00094b939602ab5,
0xd597e63748d274bed00011ba34d14c410c55075600356d2349d2d8762bb2c0f088fd8d1d3b4ed5e5,
0xed35711ba35994c3163f001a3d2f4ad257e6045ad5d6687c82ce6ce7960e8da532a9cf53357000f9,
0x538bebfbb08ca2984e29001d75e851776e62b8aba47b000166314cb5335700059ec26c9ccbbaea3f,
0x229aeb752ee73097035ee80d200a5eae014629001c78a6290016e5c90aedc0083207b43b6000c5,
0x9cfb3795d96122900357edcc532d4e8a47987668cda732eeba71d9594de56540008c2592f3678f36,
0x5df588a400314cb5394c82e299a2feec225995c784eba628f684c002f91eaea680007987668cda6c,
0x794c39b18476668003b59360b9a243bf9e575d849a000dd4bb3da730957bd234ad517a5db4bd5503,
0xd2fb00020d90e26794c89b1d95e9843e5d9000ff9a268001414c5049c40071e1d9a20d41a4389a71,
0x656138a6bad467171e68767b0d3cf9d374ad2584411e5896d182195001494ed04410005e98ad2349,
0x73e6800348d27b2d2f0368c259ccbb8a400605b4640f26d0003fcf9ec2250017e63748d274b84c00,
0x5b59584e256d07959a1f20ace83a36aae299ba682aa01531bc294b9b2195001a968ed42e5e559255,
0x22690de58980095eacae8788fc007c1264eecf796290013a5223a7c212ae1cc8fedc87078963b6,
0xb4ed10034bd2b49612298e668899c77254197af1532ef419e12f2732673308de10020b835e94e268,
0x82f324e21b784004c54c86dc9cca2682ed40020d1d226c0dc77243e507a39af8770028966ef871c2,
0x966dd871c2962d37b229001c711a3d899e582d49539db12ee582c004b1e164e298e60eb46d471e26,
0x314cb5390d00208835d91d1c7c0ef1275d90020b4c54c2e9c912e268223983a290a2b8b0dcc82000,
0x71efe767b087e6594e55795d90034f14446d374ab80977640089613d45e1ec34fd374ad25847650d,
0x82c0071de1821e594da98774bd2adcd24465da0b002288e21b820004ee5586de1000c532d4e530be,
0x2c414a38b1002e6b94128a0004c54c2e84b8a428ae2ab7320eb0e0d0020b4c54c86dc98a253955e5,
0x83b878e000d3f4dd2897b804603e73e8e0d0009d25f0825c0082fb0835c711a3d8a1df76d4982c00,
0x7c07684a395520eb50009ba1f86ef1e721d965760a226ae1cdb44000940f04703b82290f80a8cc28,
0x2c21f9a73977de55d8b0000b04c54c86dcf9a73994de52c000b51e1820b0795762c000735d3ae2b2,
0xd45d982e0de8cbc71d4978626795ee8f8b0001a95db48d2f497840084da3d2f4ad2497606e0b45ee,
0x84a60b15ec731ceae028966d38719500230a003743400654ef3948132a308de3f434b190a389ccb0,
0xae260732c5ed82eb5b752ee7309703a003ee1e0eaac41a4448c3057b8c1107242764003bc818c2ad,
0x707af2c1d98be37838ef4e9488e9f084b87981ec832d6dd4bb9ce80094b0001954e9488e9f037212,
0x6760d83400cef48cf60bd0342d15a3d5cfb1e5ab8340084d84694fb82c00b06801c9d9003abeba10,
0x2ab1e44800599642963e0021173479957b018638001a968f573eda56ac7989800cef48d2b4b82e25,
0x1c8743eed95ade5315045ec0089b4bd2b495ed12086ffc38947ea611f2d5022e013d478fa11ede38,
0x2acaec4e910ae4006dd9835c1d7adf50847bfb0c2ee3f44a2584d7bd2d93694fb44800d2b495ed84,
0x6134b5b4fb1be0b879ab411ca87f0c1ab325190641000eb1cc95e5c6458bd1e1c1e1c8622168a057,
0x84d0441000e318bd10bb9adced093cd033c6ff3d5ec007213c52b5e415c4cee73d234a66c251b64b,
0xd29a7cf42531a4bd2f405b5fad04c98625c9093514a1403e91b9857c3048411a96e5983ec4800225,
0x6e74bd57403ee055df416066e88503d60520013a5223a7c2b84497b7213c52a5a415c4d7a73cef48,
0x14800cec97706e041400d234ad534dd574f5dfb040f58410004f14a96b5ecef48d2b548333d66d9d,
0xd234ad5184d2f5541177d44f6ec103d61120005271a579721c328b16221641748d299d6634bd4504,
0x62d8e87a1a4bdcc87259ae02812000720528961344b3bcf097d7b404f341719c197216b80b114800,
0x6be1641618b142e072dab75c22c00087a1c966c50b852003a67cdf698a64eaa312c0483bce58dc52,
0x2c263b5ccae9c2814b4385905862c5072df7083bb6852003472c0ca6cf4687343b72162c000df452,
0x730527ce63b5ccae9c2896743d902aa04b0c0c9db821806ac514800094379b2890f0b000097b91bf,
0xb5c28b69c2b74122ca4282c00739ccb6ab70a205002ad848a4b1667739ccb6ab70a17b00262992b3,
0xa2ce120004bd32e2dafe0618908382d2808340070610ad4527d83098f44d0e16b721c5ecc499e05,
0x83b3f3c63c5460d7061082eb5721c695e5cabeac870ca731af98e167cdf69910586012b7c3bb682e,
0xa9b62c06d9ce800362600105bf8140428582c0089fa593c485d586cef3c7adeddc6308db3e3bde8,
0x5703c31289c942b9a4008c2367a20e546262c24b78a260024893dfb8f800c02fe7ec696da38001f3,
0xbbc006da51b06c10014784a337a20e546d40006d36a6c0f36da3d5683ac10024b0966c9cc21df95e,
0x61ddb91800819871084e1453b918001be0640af991aee70206003857e33900047041afb80900f67f,
0x918001084e1453b81800918f380aee819761084e1453b80800606eb49eee002466412c49d02506bb,
0xaee02001bb956ee6288521d5895400806203ca6ebb8005d9873ca55002066edd14865554a2019d87,
0xa183d0f26c9c820b81d4c501f0c72305ea5851af3aad39843790202919b29545c161465c10a77eee,
0x394c45716a7831408e6c0f2890dc358c2617b2460033b66599001d6bbf040f96a558c483a2f8ce8f,
0x148570c4954007837e918007aed4ce67d4e9337724675a380ab649a6628a2afada02808005e57d,
0x8080078ba592e026325578246d2b1408c249cda010ddc8a27d859eabd0129fef684a0200189681a0,
0x7b5f68c236989e84ea0b3be166bf4182c00665c1d794280983649d67aed48e2c1d902a7b628abe26,
0x9b2730f00ddb68fa460e5589a7b31198499b8062b3815c4f120ac28aa238002afa14259cc0d89800,
0x85a2876948570e589a38ada6913240a102b0f3078e0009b2730f00bdb68fa1291838b455a6900025,
0xadb6d8380d4e956a44e5269eca7308984370c2a8b38280571289800902840ac3cc1ec1001dcd0681,
0xbbc001e4829c5669a400522553958f8e0007af3f82e518e1ad858478a28189ac11326c9ce690f2ae,
0xc8d1f46d1e5111b00357ede1d390e6cc723003b03db576fa234290816b31be40084e6964181d2f49,
0x491e002c1a0638751da9ae72b6f058a03c1dc590668f63e9b838c14e8b77c2b6b38bb52eefbe669,
0x601da3a95c89800cf1d6c02fe3006951e26619dc46dea9851e76948572553a98f46c008a216bd2f6,
0xb040098ab67d8b952e3800226a04e560255140c476ae61654b7d8ca98a26001ea0ea61bf8c03051e,
0x52c259b0b90f2aea129b83819b3a69be5819a4009a613c8d129a4007db752ee73a44c610787aba0e,
0xc8c0037b738def90036dd7c3c9b251096ef001808e269b536db043c9b251096690029884947b0651,
0x3b06074fd477e000e137237df4009454b0966c0f28fa120e066cec4c77be6e3176640c230b4dec,
0x677514132300147b5212a62ef002efd374ba621247b23b077ee147989598d5ec1002136135141385,
0x9a5ea0e91ebf8c046c00a067d0d269bbec198a387d94bc8de88be82370de2b2e39a400d2f8589598,
0x5e19e5d6161e1dc8a1da5213d394c4a07237ad1b001c1d794246f48d2975772264e9487c1da8a059,
0x1e13346c0089a619a59ed783a50ac10007852c8b1f3109a4007a9425375e7f5828980046f3bd234a,
0x1e2e964bc02694cdd6d2a61ce6266827d77202002027cd1b78ba592f0075b4ab067d771a05e739,
0x5213d3aba7000f45e35e5091d0eafebbc009f6810d0e5521da8a2165e35e50a0947af4848129fec1,
0xb04007cc7880ac15d586cecf180800772c17aeefe9f3bd234ac8ec10035e50a090ea61bf8c0479da,
0xb05e2e97aad7942825079854b3a88b523147808b0033b6097d3ebaa00237a4c37e9c0060d92cecf1,
0x30075979601dcbbe7db0400b05e2e97aad7942825074cd4bce589630f4128c4bd14876a0200202,
0xbbc003d2efa04348e1f6dd662a14ca7b548a61da8491e8e0009453352e38128c409673bd14810e38,
0xab1cc46c8b809f3b05fb4773b5e175600f422c00d794282507bbd1dbf9d65d5dc8e11d0018063cf1,
0x61b3ccf91d000f47694846f5e50a0941e614f4ea6018fcf33e47400cef48d2b3d60323cf91b00210,
0x78ba5c01d6d234a80b4dd2da03d180e1625663514134f5d91d0033ece73d4cf5e41d428080047575,
0x8098364b3ccf91d001e2e9602cef3c91b5ecf9485098c3110752e020034a5f6023d1a0808007cd1d,
0x808006ab23954c17135ec333d72b40d1f42d16380033bcf1d6d7b3e5099269df3c02fe1a6020011d,
0x9cc4f0030ec501508e73a940d05e628e00080b48d29835d5f3771da522387af3ea073d3975e60255,
0x410007af3ece67dcf53a4cddcd7979204901e2b78e1e0570eab0a612927f13ec07bd567d66209421,
0x6ab4b681dc7694820504954c4305c49cd3dc30259887805eb7a441513c00e1625661bad44f541187,
0x51c3202e18a32c0001a0691dc7694895450909c472a73cb84c09662076b6a461410551410007cc4f,
0xd78c4304715e5429556a395e0e9f1408e73b01917305b8e30dae2b7354d751c4f001fd1c8da986b6,
0x85a284760278ba592c4fcef3c75a46d7b3ec02557cd8c13c00d234a13d7d411ebcfb399f73d4e9dc,
0x66cc67e935411ec83a3613c00cfb4046f41dd614a4504001fd09662609f522c0071a579721c22d88,
0xc482d0bab77c0284eaa8a4ce5410007204f4f14a969c4d7a73cef3d22e4b7ed835d651771f683262,
0x80800c027d0e91d0017f5f19666e1ee2e1c965cc411ca5091b7e9ea9f51b002609551e7691b00313,
0x812ea81000989f6b0030b15cc7d6b77c1ef55ac100230b1decb00000966c9cc3c0368fa460e02ecb,
0x4511967ebc00ec35840fac0015c52d6a76b687b2308a2e5972850de402f70d0741b993ab000f9,
0x2096e5b8007694857a0284a7fab462ecc0084d8444874eb3afb95da111485795f3943c67e9b23faf,
0x83bb80027fab462ee400aae9e7c3b80027fab450edc003e4f684cf9003b061f5840fb50019d67c8f,
0xb2dec849379fd1d7a834a07bc000b74cc452f6e5c340ca429106e64077bb0013d4ccb9ee800ee2cb,
0x18aad84bad982c5e3e03732c1adc259cdefeeecbef4004cd4b7c0b9ad2abe44d418a6483a580c230,
0x83a12a60388c1ec4dd1d7a834a07c0000b72e4419cd4ba4045046e5efc00b2eab83bbe003bc116e6,
0x73203b7ab76fdf07bd5c559ce991f5f0000f01e292fbd4e9f8e2bc000251ef53a7c3bfe46abefa58,
0x148ee845b96e6b884a1895caddce990278dc29f0400f0148ef045b96e612862ab612eb660b15c1,
0xac5f528956a7a0eefc00f017f5f21ee2f9187259981cc4120372bc1efd33116e50329004673eefbb,
0x5fd7c87b8be461c96660841cc4120372947f05ceefe6410417a47bf0011b509e27aa7df040073a64,
0x3b8a7a1283bb9558388c1ecf140092e517efc400290a47c29880d04e73f0c0005c1dc4fc20033b,
0xbfdeb6fe81ecc34ecc00ad3be1882e90a129fc1b0e2308a779f1800f143c5455e839bfaaeff057c5,
0x9094b9ff0d06e12eb6107078fda2dfb8258708085aab57b3b30025ce47bc960bdc37c67c015f170e,
0x6c005fd7ce2e1c965ccae104057c5003b35fd7ce2f9187259739cc9550472bb3003b3098c4140c1,
0xf2ddee02e84aad06c00098c4140c19094b9ff0d06e12eb61041dc1e3f68b7ee0961c20214dad5ec,
0xc2308a779ecc0098a640966c9cc2102fb3f141b97391ef2582f6098030df181505aff6fd42515c2,
0xe3fc70025880e09803c50c230b01ec0966c5353770a6f81e0e6fe9e5143cf1800ab6c584bc50002e,
0x8c2120c2adf2400707c802e73096c0b043884bb9f2000ad3beaac620c23083ae07b0964dfc80038b,
0x7b00a5ab2970bc80025cef0452f6fef1e58f1bc9f2015c4b0c0580beceadf16127becbf1800de7ad,
0x52efef0bc775a58f2a7f84bad841c1da2e001bc8a16097b00a5372970bc6000260e2c0f280001a85,
0x87259cfdcc843bf410c4055ca52eb751c810bab1f22555090706c0039ca2a6fc8003c63105030642,
0x7088ac048a001daf0d4806d8e87b40cf33de438eeeb8f06c00d033ed000006fc6ced7fcf57c87b8b,
0xe3e1c732169653352d04615f0128b972ab7aac2ebe5e8d2d77ed4f967c8abd2036e8fe40584e4000,
0x3e56eee8006398bd033cd234ad521ecf755eea1c70790b73900012f4fe1a8ddbf72adbbfc33ee800,
0xdcc2ebe630ac7c850af47a91d80deca05fb0d2cca60259b273e583c75348d2b54a6f4bd5577ed7af,
0xebcf95b96e0021ee2fc7871c1842579653352edc7c04a2e616efaab3120e7a1484e6c373104addca,
0xadeb80c3b37d6308a6c7c4ab14dcde0966c9cdca7a91d0f2817ee9ba7f9675348d2b54d2f555dfb5,
0x990d5db68f55a0e5b8004e96ddb43ca7c008a3684cd4b7c04a2e4c4aad48839e84e6c3b19cc80eac,
0x16e973c07af3f8033c9f6c17ec259b2730869fef3bd2f445c7f0db96e66fc4a18947eafc50f1ce,
0xf2a98789f8e296e0025cf02c7002c1b1e5cf02c1003ca1427fb1c007ade89f6814cc34da3b98a2c1,
0x5bbadde6308da120e27fb07b71896e0013a521e8a61e27e38ab0400706105ba128cec14e9487a2c7,
0x5f21ee2e1c95e59cfdcc843bb4122872a16115474cd4b7c04aadc2ebe6b1f22f4f060306c00eea58,
0xb1c0083a1a8bec100037236374e61a66c0066d743dd6e0022a8f9f313f44d0bc406f905bb3b5ff3d,
0xc4dda7291e509eae4000ced7f5f21ee2e1c9656e66e48b053939c7ec4dca509fa9811e141da50377,
0x4e6c30f1cca12b87a9f54dfab0021ee2e1cb07c7965394cd4b39df0104c29b391b0c3c1407ea1140,
0xf02fd56c5a3e7e1881e7ae8ed2e975dfb53e59d6b08f21d36554e6eac004cd4b7c04130a6caae0e,
0xe3400eb610707abe276838e28b96de9700c6fcbf2f66cefacb51f0d76348d2b547c0169920e7be2f,
0x4d41c9902f8c2097b156e34007c041b0faf003682fcbd9b2e5b7afec35d80f04a072640be30a138d,
0xda1e84cf8d0025cab462e35f07a3afa61cc0e230ae1ec07937a391d0d38d00133da0bf2f78db970d,
0xee9337a298edc62e3400eea5cf26ad99045072e5ee80014228a636827fba002107078d143ca8a298,
0xef40080d567b1f5acfbc002adf16b7849efb2fbb00140143bceac00eae128ce0ee37798c0370e27e,
0xdc389fa9827fbc001f0ebde8ae29835c3007937a391d0d0d7003bcb0c15c481ceceb37b1564dd07,
0xece62084d7002cb84a3335fbcb0c15c482e072ddece6270821c7dbf4f210ef4d700203ef1567b230,
0xaaf1f0542198b13b002fef000970bf2f66c9cf0d7600b34bbb188d783a33aae1205777c49bf0731f,
0x52620bc17c4cd700212eb7774e610705bf9c83ce5a84ad5ea7b137ef4008ce12dddbf9ae7202dd8,
0xeac00852c15e3900021e86178e3400b1f909638d76bab35c50f2bbc83bbda61eb801e8559ec8c285,
0x500c29b1dac34c051d1e0f226a12260033be37904be1071a57972ac870505e2163d228679da1e140,
0xbd22600368d9a2876b66001f335dc8eaf5e4f142841c695e5cab0500adcc89b68d9a28768d70014b,
0x475ea0d284a603c84939d98007235e4f142841c695e5cab0500482b73366502267682ab9681859ea,
0x98a64084d373b0f4f1cadb000841c1732b7ae01e0c3b38c28e8a76ec4ab13a1ca27aecdb21c4de58,
0x7b2b5b78004cd4b154413084a9b273aadd883ac3db1ccadc625036676b660038bde5328c2580ddf5,
0x83a8401eb57b156156c3e1dccadeb1ecf6c002e58a2de9704a6fcbf9b1d89d9c2509ea41e845a807,
0x9fa98ee89f76ab59c0a3db000841c1da2de76a703084a9b273b7dd802dc29d5bfddd4284a337a907
]

private def ch_1_1 : List Nat := [
0xb780089b66f1e58db05018a5cab7c5114bf9ce12eb610705ccb7bbb02e260036ceb7798c2120dc38,
0x66dccd08e79fb3fd2d77ed4f9676ded99094cc55e1eb70c39a35c006e56a404e867f66000a63b230,
0x71a5797228870507699e500e35b80035e26cef48d2b54cf78de43ab5fd7c5bb554bd39d12c787259,
0x7294206c007235e4f1c695e5c87050622183d216582287699e0033bcf78dd0342d0744850f44be16,
0x6398bd0a1ed033ce39c18738f73259b713352e16154e8616b7ae2ec66e48078300b9f3a3b1222888,
0x26b035b80050130df2627db7abb0ed8df6e1d6b735c0089e4c7701bd95de902429469035d6e67b44,
0x778047da62992b8df0288ddf05023c3bd6e00240908d714062982b77bd391f88d923027e9377f5f5,
0x1f25959400888fecde13112260016558cc4352b45940002c1fa359b001c18738f73259b72166156e,
0x9ae6f7beff7094a20ce098a64ae2dbdf0219d68080dedd2d77ed4f96e99b594d2c4df350e2667c78,
0x9ae727bce0c0e80bff132eeb8b6c097b59b520ca3beb4a6f739642b5b8005b92f4fe5d86a376fdca,
0x73a915b9c1871cc966dcae1040a237859f0729854e9473bc8daa1650012f4fe5d52b8e86a376fdca,
0x9cc435b8008aa498f84813c4f003446398bd0a1ed033cd234ad53555962a9263e7da6299048771f3,
0x85a2813d6e66d4058218909de01234d71f67c1aaae07859400df1da988047d99b00050312425704d,
0xd2b54cf755d033ed0b41d2f44d14f45df47ed4f96e8f53e21359400595c8d793c71a579721c620f4,
0x83a367b2c7001409c37730a73712b40037c31e73501c4dde260038d84a4277b5c8e99b00165cef48,
0x14262909f677804cdc0066e26989f6011de90baba42b476b7ab1dc68425cab2280619b0012f9754a,
0xd98008580e5d27d7eb5c0037c989f5de9377cb45001c866f37971c64f2c771273e36421359b000ca,
0x6b07e4a1377b0ec8c128001f27ab0dd72e502e907729ad99743ddb93e2214ad28cc528001fa23648,
0x31e737382e0a237dbdec3bd378c5ac77a40888fe1f92bcc613da60a4a00001270dc1de900c212a73,
0x54dca82a40778047d9f0ae20a0007ec4df24ddec3b23082800cde60e47454a1f680e62992b8acdb9,
0x8a1b972a223f92b84f2f1112b001f698ab8df1f05015342731000048d1f67c2b888400d154042777,
0x85974ba48d9fb02c3c07782b16742eadc288dced6b10165c46145664040050370da0bf427779cdac,
0x87b8bb05cccfe108725796539d2d77ed4f94a20a9822177a409087e39c12cc52bdf1da98ae533f68,
0x721c6d7a5c479280038fb061c4c2ec35c848ddccdb875b38d70033bd234ad533dd559bd117f5f342,
0xba4009224e7920a0012b71ac00c3c5b3a28da0184c2911559b00257972af8a1ecd91377a92b00258,
0xbc37b155eca4137b31dc7a8b92de73a6a76022b182ae979037677b12248553aa973d9b0027ec083c,
0xa69cfc3ee90c547b6dbf73c007919d2248f21d3673c004e59bab1c6b00303b7c5b3ab26b228da130,
0x8d9cf971c6b03c50c19b00228da130bc00a73eb0aac181069173c001d4556b2909f1dc0420ac1006,
0xab5cc8a36806130a4441156b6b0dc633c000c39a4a00035d2866dccd160e7beb035c0066e0e8be33,
0x589110027e79111dacd70037c76b8398b48d2b54358cfdeb4dd2f555dfb5d3cf935e128ce0e4a2b2,
0xb0dcf00128acaad3442aa69ea961c666e131e6bbbaddb7d15b66c00144445899b0019da611124444,
0xa6a7e0d1e4a619b001cc73e5cab4bd82b2f84d841106a56f2f00079160825072f000c00429102c15,
0x2464b588341128184f86d7000790739fb0302731000d666f13c372fab2b2718bdece5882ab17a807,
0x961c635d1101f31ad4cf00313c372fcbc003442aa6b66002acacab8acdc60ba588a5eacc59da6038,
0x9b273b7ee526348d2b5470a75d2f556fd77ddd42ed6128ccf9839ac66e62990d3d732f34766829ea,
0x838d771a587a9374d5ecba50d35c0035d1101f31ad4d70000477a40908cf50270f1f68e24e33084a,
0xa019b00212dddbfb9396ad73102b1fc0c21444003476650e0a12adf35e12dddbfb9327018d700233,
0xc9c00348788c5de76240d234ad534bd5577ed4f96b0d7c4d1166d9da6091588441621335c001cf31,
0x446ad33c00886acacdde76240909c6cc5118cce396298aca0e7b01c0b9378a5ea0e24b0d29aa05dc,
0x44400098c9a012335c00841c133df698a64df0c79b273503c7da389c9c7835e31b9a28b95de7601c,
0x31e6c762756fd3c72123f268035c73a60d700262990c79b19ba60d7ab41c0badd70a5a7b230a0038,
0xb7680434ed0e2e96b2984d7651adeac069aa1410c372784c51aa962715620007d2147b53b270037c,
0x8c28043438d8a98782aa002703084a9b27376348d2b549d74bd55bf5dd3ced5c8708f996123f26c0,
0xde08f2261351aa972cd7000cfe2fad84a338ea0e77a4090932445f6358d758aaade5ec7225a33c00,
0x3084a9b273c4f0d7603cd234ad5284a3f4bd55dc0397782ae5b73b53e59d35cefdc229444006b29a,
0x35cef6563735c007d8d636004ab5de90212eb5c171a60f15cc7d6b77bd39d1537ba6707a9f27910d,
0xeb4f9841c17199d983c5731ceadeb3dbdef7b1394dc3c7aa7ea128f771438284a34f13c340eb96dc,
0x9711198a64df0c79b27335e313bfae8ddc6654cf001de7624090b48d2b5466c62d2f55ab57784bb5,
0x34944f4b61c895114e2550100348d2b54d2f555dfb53e59d6b08923d36ce21535c00404cd33f37,
0xd274b6a48923d464d895538ce2ea13444003e7b0407545db55eb08923d7781136bab1a9a22f86d01,
0x111d5355589a96f58480620201d28ad620008923d3658a1515b1a58800eb2ea5ddf97a69758800,
0xa11fa3943c9b272095bfc0d5c35dd6bfb072f47e0b6dd40562ec1ac6f9b43ca01880429e14f42901,
0x84dac001a96f576bba018804e9e162002409090d189ecf15cc73a03adfbb535ef7c0167a91d4e681,
0xa05cc394d7adfbb75a045d9623e4d70008923d366b3ac5de019e31a7c6040021b83e2f8040015842,
0xee14735041f169e7320383ab7159525bd4f429620026c0941103f03b7c0a70ae0534627aa097ebc5,
0x81387efa0e8bc41a5d5221d62001f0549acb2e0e8be9721e040019d611d625efec22e42f4096fd3d,
0x75afec20bd0253dee0d4107c5a79ce535eaa048951936805e992a6e715c79cee803cd7000f95888f,
0xf15cc73ab7acd427c1eaa04e52269baa0a81da1bc68a8001364e0a82a00035d625dbac23d77d2f4a,
0xc0c2580a7351c216ff1f71400f15ccadfbb6b162003b05dbac5df4bd29d625f00bfae42f5bf4f4d4,
0x8d5d2548003e5625496f53d0a53c00da0bdb941502f0c80800188d44f7682f6e6b8105bf806a140a,
0xa6c7686c3c9b213cc8c8588005d987d2349d2d54000894e13623de5aa29b0a03c9b229320f084d54,
0xd21d625f08b90954454e47d2484ca80035435f5535c00aa29b86c3c9ca4a703542a3552a00023ea8,
0x2a00070501717c573203adeb3eedf0059ef7b1394ddea47681396024f54fec15422552589462a0d7,
0xb9b48d2b54d2f555dfb53e59f6749135ddb7955f2a000af2ca8edc735c0084a602a33b5f1ce80d1b,
0x7be025454f2a00090ae603cf90038b5ffadde63084a80ee43835c00840a8ee6ad188813513dda105,
0x730d7000ca970d7840a8768bb9ae7375348d2b54d2f555dfb53e462ab7c5849cc982b8eee037c016,
0x8aa498f84f7da6299048771f3e969135ca87adeda141b0013a52055104bb9ceb8aac2583a80ebd23,
0x9617f7a9c1e560e8daab7b016536df708d70000c02ee533c007af3fcf27d60de22a00006f75594cf,
0x1079340400b721c961ea7b14d4ddc283a33b7e120580cef8f900262990259cc21c506b52c4533f91,
0x4ddf546c005f17fe421e981ea7d5374440070501117c73e6308da580c20e7abc54ddf53e4004cd4b,
0xf1e587a91b7b14d4ddc29be0e8cedfc05bf8484a030239b147c6c3c91a9ee60d7002308d83083bc5,
0x96737300df16e6b941c404005353770a6f83a33b7dbfa7a120466c51c3c3e40035d11705013e445,
0x35e90a468a7e133115015fe1eb0791980207ab144dc1f9cc8b22c00707c7961ea3e5ec46e62992b3,
0x7abc9de7ad98a648c236848259b2730e20eede7f085354c82e0709ab771d709d64f3096fc8b00210,
0x83b964d5bf509c2e5dd601b29b809a9b045096af404009708b22c004e9487e38a35c0022f8b9617f,
0xe64f900045ab2ae0651108c209b28c0f041a791100314c29e075b29c7009a79f8e6511001ec8dab5,
0xa45ca05542ae0e720e9ba38e540400f1fad96210705ea4054d4ddc29be0e8d9bf51d118a0f9769f8,
0x5eb739773a3901000da2997417cb4cba9172815956b839c83a6e8e3951100137368a65d05f2d32e,
0x8a1da40630acc83dcd37add075596a7e1cea332d0548b0010141d115596a7e1ce9928cac72d057c8,
0x13c4877344d08a864ba57ee4b9f4d722c503107190a7f52e123e57c5ff8bb061c95e59841cc4e445,
0x3bca88dca8001c87113c841c6ab1cc667aa3e4005f17fe2e1c965cc3aa670b828adca80022a9263e,
0x7e28d107918a04350d6037a3772a93cb1014459a3fb53607522a000dd8f660511001b965cf640400,
0x1ba7301227e94dbe934dd2e315dc8e903b52d74f3e57c5fe1ee2ec187259841cc4e6bf424af2a153,
0xb7540ddc982bdbfb971872815b0caf002c18738f96539500de8dc3ca9d010033bd234ad5183d55e4,
0xaac2805ae3404001286b406587b0af83a078beabe48de7bdea8a6d8a3c30027032bc00b1acc378bb,
0x9b27392c04dc6348e9fb8c5f88488e903ad2d61070680a34412bd4399c43df6db6fd470f27a83a2f,
0x8a5010014399f7c4761eb061ce3e59afc280b9ccb391f00258b011d0018364b3ccfd1b001e41b8db,
0x3be378491e8e5ec83ad30a02eb391e00344d091b7900489fa5404dbe92313be308df798411f128ea,
0x92c048d23a7ee1250e262deb648c00140c432a42abeb67784d9cc0499fa6e95ed1c5438c67f10cb7,
0x48e277918364b5d2a0004792464923792348e8b984ab68992300371d75e460d24001927906e36e73,
0x4e44584a28ab52300227931e260d9246f3bd774272344404002a1017235e4f21071a57972ac871cc,
0x48c00779e2902429f8a78c2368392350cc2dd26c5011c988b666d1c0037c76a624702f0c09fba6af,
0x53ced900b5a028d2bcaf002308de293794f000ef8c237de61047c4a3aa2949000cff3c47004e91fe,
0x841c12bd43df552900ed8dd1f2bc00134b59b273a0043b6dbf51c3ca1e7a83952000c2128b99b273,
0x1f819a76b30077b2b547c0087ac1e3d394c2deb304119a8b1040001231e95fe492348e9f884bad,
0x8cdeaab6b283a9a04a280d2e3a491f4c38911764cc1243d9e784ebb168410019a67c851687d53124,
0x1fb30f1528104000c02ff16adba70f72a1251d1f000419611d3b4300bee9c0b0f0a6db6fd4751612,
0x7aa9aa74347e29247c0050f7ce0dda78262d234ad534bd5577ed4411411f4761eb061c96539ba42d,
0x6699fd4c5ad4aeb7dd4c4d0df114003d9e784ebb169240013951e0eb05bf9be58475c27b0bb53675,
0x67c824907916adc548004c6f15061b21df772e5249000ab6b2eddcc503890a82bcb30d73ee511524,
0x4760e14cbb1cf314d70b7a807a6834a48450bb9aac712c6496548f679e13640824923b734450019a,
0x4e14dac5ea0a259a68e43993b47c001e45ab70f60026266c5314c008c2378a4093a11f87a128ce58,
0x8be369607637decaaedd2e5c2a754d7a924002b7aca124e54783ac18be366fe6f960767b39670934,
0xa42ac3410a400b856e39b8e97e650cd5cb47c001d8df966c30ab13c3429042e3f0c0b5480083ac1,
0x84da64484100353d49902151f730f6f154c4d050491394d61e961eaa6834a4952b18b907d30c3f89,
0x44800d219a4484500210704413084a1ae6c9cc3c76348d2b54d374bd5577ed74f114ed14c300bd1f,
0x3d94c4d11f7093c6fee425b190aa59b48df3d800b747dc071b1ad1f0021311445001d8e0e6c50cc2,
0x4e15539924000760c8284e3011edc2c653c259bfb907b000f6016b501d1f5394c39889736993d800,
0x1d9f170ac69b93c87dbf9ad4107cccc3c7b001241d87b96538390e64ec7b002c6b4866875309b9f1,
0x11753d49901ee6214e6c31c41000300bfc9216e9c0850049357aa9a0d2923dab7ac8051ed4c4d11f,
0x641973f841001232bdde78a4090a7e1078bde7ad8c236962123b60e44b48d2b54d374bd5577ed74f,
0x90b8db1e1071aac73199ea87b00344d091b1073bd234ad533d5f17fd573f1174dd2f535dfb5d3f52,
0x7784d9cc048d3a52e4b750cf900240ba42b3d8007dd4c4d1f1b38308dcdfb4e617b0af000f99cc4d,
0x14c00986f43a4eb76d493a40037e1b987177b1ea31ed3c34ed0aa9a48c00dc63a46c0089947ad8f6,
0x86177c0bb514f4fd4aebaedf75313447c07ad40948e373b4e97aa9a0ab13c342930943cc1da1f6e3,
0xd2b5460f551ef5e5093c841c670657972ac871cc1e51e3e6123011b779e24724090a7ed374b0ac12,
0xd3f5210400cef5e5093c841c695e5cab21c7311e3a78344b5b501073e4000111be9a123e4e900348,
0x780530008b2a24840441720f9d234a60c7bd793c841c695e5cab21c7311e3a51c1174dd4c53ec181,
0x879ccd033c4fd836fdca9aeffc60681ec008aa4913c48d118e62f42879ccd033c4fd836fdcabff18,
0x1ec0014c7b7235e4f1c6732579721c622163d2285b9a422dde67a4214c0089f7122c00d118e62f42,
0x862dfb809802348d2b5425845b0b4bd571937a375de93ed4f8445ba128002b8aba34a8001de67a42,
0x5093c719c195e5c87188858f48a16e1ec0489e3446c8be99fe7e1a46aba52a1405716038cc212a6c,
0x8738fbb1fe7a2804c0b63a400012277fba42ac001174dd2f535dfb5d3f52641a23f87b001c813f5e,
0x2ae2a92448771e27ae7d128002added95e4902429fa4c29e308d8ed3a52f975efadeb80c0ab001c1,
0x2ac00871c695c7b0012f9754a86a377bc83ae0530005312b446398bd0a1ed033cd234ad5183d547b,
0x3e4004f1c49cc4d30a4058ce32fe573a4008787b4bd3f52a1a852377127320e62134c7a4227931dc,
0x5095c5b9fa8d140985274a4de8dd4c4b81b00240908e314234501f82a050001de76a40908e314140,
0x3d3535ddc813d99ed74f3e3526e9902adaa409a83a61671a57972283e40489dfe92c501367371043,
0x1ae6c26c98c2c430033bd2b3d6833e1040006c4112b3bd234ad533d60f55d033ed0b411174dd2f44,
0x2ea11400011c5bbf84a51c5f1330d1340086096b804a0026b9cc941314730218c12e025845000c2,
0x33e7b610abcab002308dded8e5a483ad70a261b4dec2a000d2179e7b882600010d43df2b6114b7,
0x2de731ba922411b84947b61203e4000c02e986d37b0f4002342a0ef2a0009b273450b78d0a83bce9,
0x2ad893a58885a28114502dc4d2a1913e84500210ab2af730f43e6348e4a8839224e4e9480e9001f8,
0x4526c3d000691913e8a80017561b3c22cab32850001fee9498cef3c10f5e7054350b7c98ab67da67,
0x10f5e7041250f7c98ab62adf662667dfc8e3b4e962216862df51ca83d2d501f023542db4c4500120,
0x141ed22cf18d8ef7a23c8145000189afcef2fe738d0b714000721c6970507fba526045cef3c90242,
0x4d8610033f7b48b3c636d0cef1c5e883b818f2d74e428b69c2b74122ca422a000731f5ab2b77becc,
0x641da070b8a2dca3408056e0c3061ec1544089159a1d1e6139a9e35a65472424001ac81a131845c,
0x143c52a1893b4ef9023446df884bb2b620783139b3937b31144266c7a8b7afec81ba92c083409022,
0x312670a2da70a6fb75bf04a42b80b2275474d71125850001fee949892f3c10d43df262475f60c267,
0x8f052732b30c17badc50090006dad71417b0c26231e6c26f030e1fde05374e5fa7aa489385214800,
0x988636d8707ea5811400117446397f96210704245d586cf33f7b48b3c7808c236d0eb53be0e7a216,
0x3bd79cef3ccfbad3c60e849af4ca0de05350e24ba00500c2ad1c4451140098b0331e6cbb450000ca,
0x3373e09000619896834acedfee944350f7c1498eeb51d848ef46c61001c8d793c148007b48b8c236,
0x4be1c9642e0a2ceaddcc18400cfb3fe2c7b7061cd12dcd0e1611400090617b48b116303bd79cef3c,
0xa486e9b2732dc63e2e5d1498b7d5ce528430007b7061cd12e1b71bf51cd94520eb62cc20c630021a,
0xd21755e79ee20240033bcf045619897fba510e4b141437db7c99c618be373bced384308d2937e034,
0xbf01214000e2e5d4fc5262dca6fe6b9beff708685285350f187d664d8e591f0430000489c2487843,
0x7b5e88d8500024514050002373b69322142535bf382e118c007388a14c008686154c8a379687ea60,
0x1c4003b483902cc03e732dc6e001609d5bf1a0007b75f8d9097a15318c0062d854005318e1a54c50,
0x70acc96c9a0d288020916071787e2285e715c86e00046146f14d1f1244005f99a610fc2280029e7a,
0x2decc10c0054c681c6308d9e0df262ad50f3b492dcc6e9009e2fe6c9ce80b16ce9d83c2df7219412,
0x2e673bdc111b80010c7b7061c95e59b7216140cdb06104e4639148a1b9094412a901404c00f9cf7c,
0x1c4d57d70f981ca160515847100137b31fa2dcb99ce602fc12bdc71001094412a901404c37cb30b7,
0x8ddcaaca9317c9e24b13ad6b11e9ce534837b303be80a10c007837ce137d9888ab88f865db93f19c,
0x9224cd8443cf441cff8bb06101ee1c95e594e463d117c91743732161b9531c543580e8be4de9022f,
0x24400622fc841ecabc71002b49c0c41b80087843cef3c44845d958610c00d234a5d579651a0d95e4,
0xb72e4669ce924803424588bf2107aaafab0a77328938ee7d805a606eb2bc960021613240b9ce3,
0x30a7302ea10405c2a05111155510ba2bc00607151e61f86d312a0004251a4c098000964c15342496,
0x3e400ab2bb1e4f8001df76ddd518e900051110f5584d9001888420e8be36ab0a7a3dea0eaf4bf319,
0x9cc916220e8da8729c6e0013038e402be16132149ce28a84d9604e93e61d9ba667dcaf002ebb35f7,
0xd785251d42719c195e5c1bb83d234a5d59468365792489337ce136198ab622a4504896260af2dc66,
0xf44274a5d579683651ba4cd7c960033bd2b3d5d5a0cfb65b1e4c71a1095eac73363667aa24400,
0x51dc697096d6f4a5d579683657906e931fe7b6308db61a00ed9022658063989e083b72622288586e,
0x2b4980021686228a90969ccc231e6250f72780960000b036b6258008398885218a909100091d7852,
0x22aacabcc7df0143267350ea49fc0ddd0348a293a2419169ea0eb0dbd098197a3e1f9d2b4004d14c,
0x111413d000baca87d0b700264e1c282bc007f9edd7e36a00e3901e824550300965e188d78cd84212,
0x524f9000c7df27350d40dd0e3902880d293a25ea0eaf4bf8f41e5cd606321444477d493d0002dc51,
0x3b637b4cdf1c400146ca5053177cb89ccbaa80c2531d150d065c4fe00079169cd606288c85177ddb,
0x22aac3d262adaaf29f7fa20343e4fe606eb7dd34530712e53038e93a24df7aa611c400bf0717aa89,
0x71cef5b1c400d234a5d579653886834cd95e49224cd84ad9178d86012d79c16214233610848c0,
0xd31e43d262abdf745ca74d14ca20343f8df8de933b501002d3984ed7aa893f800d95075d540e0cad,
0x9cc3403693bd0af261f724400e361804b5e7058850a10848c0ab0ad82912d234a5d5795f981bada0,
0x82912d234a5d5795f9a0791fed7ded8d8e3a01e825891a91786235e7061084a00baeaf9fe6131cc9,
0x7b636a01e825aa462210802af31c549cc98036f415000406429149124400d94ad5d73b50b5e2b400,
0x244548601214588505318421233633ab2ca22a0e76cf498af4ad92b2e0bac314c3405400242915fe,
0x8da807a09662210336acabc8a168c79ce2803454002180498884212336ac228f43e6afdfca724400,
0x2b64c82912d234a5d579653886834c790fa1504160a10732ac15000d79c1508c01509190a457f9ed,
0x52b3bd2b3d5e38d712735d5796833ee04c2d949050e4c9177ce1262831f566454001c695e5c1c522,
0x50d404d7747a86e244001c71805c29b6c71001e038772b6c7100288a24341b8007206e150524f25a,
0x258004f14aeb7798c2366fe7284a0e7634a5d579683657924893361248ede0240a007198b03df09a,
0x31f7c1ce6c50d40d9e880d096a01ec4ddea3f86e3a07300014ab41e993030ba5938c6e7a94d4d49a,
0xad680074651c7026fd427a86e01ca3b76dfc6c5a4d14c3387db0d812e871000a77b06e4ddea25800,
0x540ed7aa89a04a350de0df262dc830076e6ac80e0630d1cc001ce62474923b430902adac81273096,
0xd9e308d943248ed9020edf262a01390743cc0898002338387190a7f914347fb5f7b5e88c0bfad680,
0xa3c66838ed8c1534e4639e8681a0005094d6fdece5ab52b400a3e898383454e9221866b1866000a7,
0x29c988da12838711cc001a2331ce57838719175f7b5e838eaf5437c7a9431bb671a000848982b5ea,
0xd234a5d5946838022868802451cc7183a33a3cad7a8680007184939425404c1e0df2629e90f1c400,
0x1447300134530ba1f5811c4002461070471d95e49224c44b4a5e5a01a3611a0005d586d747100112,
0xcae8f849ed4c1ea91676ddc6bdf262c051d0c1ce24ac5c2c1202addb7f920a2b7168717dc85bc581,
0x18e763086b9b091df11d24b0b26937199ea198005037724400476cc3b4b919930424660022f8ce36,
0x19800de49619a12258003b630475eddf276500e8964e32e4004dd457b110ad5507a09e9d89800147,
0x9881d2580025a308d89219bad4ca121b9ea51510541e89d8c21ae6cc2c9a1980084066262127a86e,
0x272f02600050e76c6de0df262d7dcedc830197c927e28ac85a4d14c178ceb76c31c4980026cc08c7,
0x8436750f1b7837c989cedc830197c5aca28169345305e33addb0c71178004c8981af67dd30b0175f,
0x9224c44b48d2979651a0d8780228b99005e83a36de4a77047317800198a78c092a00960f14784898,
0x85adf04811908240003f31e3698aaf2ae0e0e7ad4ca18e049c7d7ca92ee0b1022d92fe0e400d95e4,
0x5fe586386870a6f6fc5e5d586cf1d844b8375a6ccff1130b439c13d7acbf95e5c0e7c4f2b81eb5c1,
0x9c825989bf7511d0c03790011b7dc250a55f15f217f0710c00db689558378c1ec0e4000904315344,
0xb7c9a9b011178007083b570660026be58cf9fecb306fe0a81aac85e001514e5e88ce12150000f26c,
0x8ce8f848435b6d40f5bfb905e0005410f6d0e53a559ec8c2b50e037903812d2a5a145e6fdd419b11,
0xb4c2107e62aac307bfc51a000cef3c758f11173f9634317badde630e043817800841c185adc17a0e,
0xc50300de40780111cec5955c2b7c0f95eac1e019c7096001cc7beb71cc009ae6f7096a1acc43ab14,
0xaf4852280003c18066579a71c2600083ac18ce36a3e8684b797b210704686fed40f26c094239891d,
0x783c5955c2c06dd0a2ceb0eb784a7f262e53a48a7cfc2a96065f981af4850e40022b1c076a581981,
0x9feb24a09600240a240f9b03c2280080096151560e43c9b2727b23009423989bf0de40c50307d411,
0x399621eb078b1866099139841c187257966dc228e70d714c41e0062b125b966fe55509070e400,
0x87259ac4ea16e40a245f2e4fd558a620e300e400c6f1c01cb9000e70d714c41e07cc5bcb5427285b,
0x1eb17b48d29755e594e234c78b399f53a4cc90397a70e73d5fd7ccfe1eb078b73343186644e610,
0x45622ca05e0005badd28bd8585f984110461b13e16000170585114643961208c560458000a1e745b,
0x41d42e89c216000571c2c2b11e88327aa601785b162b7dcd28a3af605c58003b0553ac231025ddbb,
0x2a7f07800209c2c2b11e88327a907a285e16eceb0d2802ef6178005714241c82002b125b966fc58,
0x99210871c195e59b70ea8580f22a6c9cd3dcb4bd161cc0605e6fee4b87090cc278c021a3acec101e,
0x2407272b5b9005014004dd352685e003ad4e6107043ca25ea4dcad26aadc10c11600087b8b18539,
0xc283070bc59540500142e89c2160009ae6f9cb09708219891d0c05884aad310c1c105e7aa09a256a,
0x1a1336ffa19b02508e624770a0c1c2f16550780007a58015bf161ea7ca09a255e0f26c094239891d,
0x1a042e70c520d843f1a65b0aa1a000169344f8d020c005f981168854d14c37c68001ea7ca09a1886,
0xa391d1b05a19534530ba37d81194005f9841d0fc1b16c1b000b7ccfe7c830005badeab0640ccbadd,
0xb76ab0306800068970bd16eb0aadcc0600cf16dddcc65194003045bac2ab0600cb74650c0681a000,
0x9dc83196629906c738683045bae2ab1680cb7471e8d81b45ff7d32087e1be70050025cf14bd0b85b,
0x78009000583ac18ce36963797b2107041e535c29bf0ac45bf08c6b9b2730293d0269e7e2079f214,
0x1680c07a8a04a5c0600e0685badc5a003a0a328a0481806bbb16800a7a0e1615682420000200328c,
0x1861c95f2db84bd72827c12ce029289fc5b0008270b0ac44230d66c9ce590fadd0261ca5258081f8,
0x13d16c82169c2c2b1108c359b2590f809872589dc2041e074dc5a001bf9af09b90219891d87ac1,
0x6bbbf15cc0140033c1e9f28a04a0e06858f15f2078008585a168001acea9670a871c2962d37b065,
0xe9c050de30de610704654f45b209c2c2b1108c359b2739643e0262987258081f81681ee828ca2812,
0x4e8e53aba75aa1a36939080007061cb701e00039619896834acede2d275475a4635f55c0090395f3,
0xd00200013f975bf72a6b9beff708219894a7d4390021c07a5985985d0c53d033cd29755e5a040339,
0x7d4304deb27cb96292fe750bd4f420003c40158e62e1e0833b10575014000e41e0821678b435d73c,
0x10400e09f382e64bfbc5104d4104007f5fa4dc58000c1973c52f4309893d096732ec41001ccab2b3,
0x3062832a62057040bc9a9cb2e7501a0003710e89105b6163000b02af16b2e583d6fdd4b806604adf,
0x92e8006afe307c50c26425d05072e4b7dbf75066014007cdb67e937e50b490242a12a28601af16ce,
0x12344017a55d586cef3c759eb7b6308db3e1173f7a20e3c658d0d3a544ef835c184216ad6dc08041,
0x6c005d586cf1ed3c630cfdb13bf476cf4607b438581a00001008038922cd675a06c248aa498f84f,
0x961ea4de0ea7875ac0590813d75348d2b23090001754f0800063eef7aded8d9b1ea2427a1f698ba9,
0x7701b3bce58c237a068e7b4b6909927d9f398a64c0d95bf8139b2730f8090880d9fe288480a186e4,
0x85841001fb7b59263df67ce62990e5c0d95bf8222c6429fdde2d40a8fe8eb800e104008a8487ec1a,
0x413bd8063eef6cf3ccfc1ed0616104008c237104049b73c771de908b6a38e563eef6cf3f07b41,
0x1040009041068049b641789d8e0e6c3be3061a700fcf13ab036c6293601190bc504824001fb0681a,
0x6498f205f67ce62397c5c0cb19084575a3f1204310c00d234ac8c450010526e6c03c43000049b5d6,
0x9000bbdb306c0006b8bde6303beef6cc1a001c184024105fb068433bd8063c1b75ba4068008c1ed,
0xd1f8298b46d0e1890a4504cb49b05476043000248a9484ea0cdf4ae7a1b1b6c4575043001de3b640,
0x3c5ed22db1a01d89b3829881316800e2fadde6308da5884a808391b4c9e206c435d586cf0f1cfdb1,
0x16a40168005d66de945b0033c16804915e2763839c986501bf3c73fdddb186347d0f46168007ed86,
0x5bcf05a0122a915e2763839c986501bf3c73fdddb186347d0f46168007ed867b6308d9e84e8ed,
0x84b0326fb29c8916fc6b001d677824762408c1ed6487f7cf071a0000122a77b8390140dc25938c65,
0x1af48d2a6d5f5fbc8c8b7b6308d8247a13a16800195fb1ac485213adf5da752db1ac001a26346df6,
0x90a10abc131680089e51788430001a10dc18405a6018fbbc1bcf1b107b3fd1e16d1b41d0c1a0005a,
0x95d398580f901ad1f88dba46c0005271a5c842af0524204c6b0008b4e9537626c8781b6bc5271a18,
0x681be2e1c07a597061073216dceb5acdadac9f614ca4e5a636fdd4570710006b0681b87b8b8701e
]

private def ch_1_2 : List Nat := [
0x7b404e0d5c3aad3985ec1b00063eef905fb7b6308da80839e81686c9b07113dd826e63c0df616800,
0x835e97621d553ac863eccb5ac830017e2dc79218001397e2a05c20c001385111149138003be30,
0x53a65cd896000963c98d1e4d04f896001bbbf4f37dd8d25800d444ed434c6298721cfb5555732c8c,
0xa3883d248c25b4e3a74caed8d6407920c002598a6c0f2258002595586cdf37487cd096000eb87c96,
0xa4db6046fe839eb7a8709167998781a20debec6d08ea6be031c98830fe801ac8300303c10170a4c9,
0x5087b70610ab1cc20f65e940420c00618f11b08b759d8e0e6c571405836738ce21e240848c08ce89,
0xdde1e84a339620e231c273a64c19f57c937258005093c571ea84367a248c001c813f5e149c695e5c,
0x7b4049c38327000258ef8c3797b43f870041071176272709bf1b0960008b759d8e0e72501bf38ce2,
0x9b272501bfdde1e84a339620e285c273a64c19f57c937258005713c3a2407040fb70a1000ef3aa30,
0x4e948df5da752db2b40078ba5010aa000f125a2a7b6308d8ef7a13a2a00025a579649c22dd676383,
0x6b03738ad3bce525c818c281a3b790f8b6909c1841cc536e004e73b92b27aa16035bf84af62d000,
0x13c482d1ed8c2367a13a3bd80cef3c3c47106f3fe2c1ed06161c4006198c63c45ceddc7d9f398a64,
0x3ccb4000b7634f23cdbd5bd7023e017a5c08acb7000561e4854d0b70017e604561e4854d0b40022a,
0xb9634f81e5e67555a2ec003c8f36f56f5c08f805e97022b2e4005e98a6d4f32dc002d0b7641b5,
0x61c8fa55c0741c9574b9003545db5540c8fd636a5dde97f1362dc002d0b72ed7e1e485bad347c4b4,
0x7adc2cdc206ee57186d972ac7302b6db07360d10aacea38552d0d92e57a628f23cdbe2d0002dcb9,
0x2d00076383759dc77a6c9ca4090a906fcb686214a03ad4e5ed0fca929e337061085a709e703c467e,
0xd2f4f643512d0003c73f2d0ef27230965ed0fc041071176272709bf4f06c8709c0005ad04b4013a4,
0x396372ec047d9f398a64c0c97eb89b9b1c18423f719952c642b800f27000771de90a8e2d8bb0034d,
0x6820c1a2a01a000651a068001866318f194687da62887ae7321006a3f718bd0009c6198c63cef,
0x1c41a9b5805f45b115ede92300901a0033bcf09c2f73f22dd8e0e72501bfddc1a16b4177a428601a,
0x4f1078596a7b0a6bd468001f07a2b0168005013052cdc768ac37ae3114007b4248c0430024b10caa,
0x708311c600969c120ae16fc310016a5703e6fe6bc58211c40076877b8adb165bf16aa60cb2170942,
0x1f16ad40901c008c237114e227e593a0680c6a67c1e816a33aac59848cf9ac916fc3100032c8733,
0xdcc59ac807001403889f9677301dbf24612acaad166dc8a1c114b79a14170526201c009ae6fc7c21,
0xe352f4e5166595371a577a22f3884501c000c437c0ae901dda1dedb6fd4784a337a1303889f966e2,
0x521f07a22f8ce3676aaba0a127b40c116e51645a8438beb57f01c0077a4090a90a107fc4c4301f90,
0xa3e89838359661c962007b15616800b514541c45001965fd7c3f431001757727da04343940713d3a,
0x78314c38239b0771a2308d83783a890f1395453543071003797045a0f0456fedbb86381e2b71a000,
0x26000eb53c849c29fedd0a2b7b0c988a0e9f0aa58197e606bd214980021ee2e1c07a574e48a20c00,
0xde4083a8920e58801515583c2c26c9ca627d423045bff171026210706b5abca222882b70a41e2b2,
0x9b02508e6247716c43140de40028280cc8a046e0b8c103a7c2a9415c301f1397eae4560cc008c236,
0x158001e21cab2b7aca5884a007b15683873a3e86f143351dbf9ae720271608714c386809c330003c,
0x4761e01c00159bf114820f08a9b03739c25474450026b9cae10271608425c530ec343590027066b7,
0x3949065388e9f4c0c47126379841c10ce57966dc3a80e1168fa245a83837c40280b6b7c35cc096ce,
0x5dfb5d3b4f2d385d44ff66007001eb01e2722ded3be3001c0001de2e9739d96489f53313d3a77081,
0x1de76240c1c7f11400a6212eb610706b5e59bf751482443300348d2b549b5805f7557cc07d374b,
0x9621e87259184eac193d708821c4005085e70b111a0009b272094116feaf03c1eb7e58709ea50856,
0x6fe6b7d7050a6dbf0c0b056c30a400841c1ad4561c66fb9396266b252c78166dc228006fdd41a1ea,
0x68cff26000242065f9812146824000ec15424c685f86f1a936538ba240003fc7d5b0680009a1a308,
0x8e626fc1d35542a45c2b77013a828b0c90d274b263b0550931a296635c07246a51029002062d18d,
0x7cf00bf9fb619dc0cc81396811163e13c37e9e4022b8beb532962127aa7fee535048299b272c1c25,
0x872594e4ea39d4b2086800248c09e21fe4f0cc008c2360e20e0a62ad95d8619de900371ff020a400,
0xcc3709468d947f61b07771f39c065dc2592cce5b76817093c50a1c7aa612280013d48de51d87ac1,
0x87ac172827b389a001d476b05b6c77260009662987012961ecb4dc2c19ce073c5240009b2726fdd4,
0xde37de70078986770900d49852081394eaa3b33269bf1a025086730d4009af050866205d1d1a2db,
0x61868000ea52c59add040a02799017c1adb709bf20817000591e2dc1640090242229d88aa3e13df3,
0xc1adb709bf2081700259872587b1ea5353770a0ec4706b745d0466c52c091669eadc7522800d95de,
0x6318f0a4351a22a8f84f7cf79c01c178986770985208139681e9c8a3a81752e91166b74102809c15,
0x28badad6100d400de5c10a61c1e258addec0a16ac19c20d40095edc03829001dc26281520e509c00,
0x4e83c396892280052081394eaa07a752c358c2360e037839e820e89151569603c9c9fd6fdad57381,
0xa7e121dc000d5d49be72c15c21dc8ade5c1b861c961ec5a8ea4e9e837a2f0d4008c2360de0e7a054,
0x2c89c0014b5a87870aacacb06b740e0f5ceb83c50489a0026fb91c22656a240005213a752727a233,
0x2689cb4d4d0de407ea896b43c9b216c1c1117eddf1499042e02680070b06b75ced1fc5d181090b43,
0xd65926a308d88a9b2720de40838116fdd4152dd270664f2b58403500379841c1872587b0906fed4,
0x27000536d37e837901ada245f0f307268008d88a9b20e7a307096621515635454001f320700bf9e2,
0x870834e4291fb04c94250a400c02fe78854de5c10a61c961ec241bfb509c5a89a3a854001c273b06,
0x2308d88a9b037839e80966220d567d658228005a82922a726fdd45707e003797b03e7065887ac1,
0xa05dc0d5b11508ade429841c1730906fed41f9c273b01ac4a216b6d0a4001f94d3aa597ca1c9607e,
0xb38751500070b01739b17cf479c3461f342d0edd04640908378de18474610d4008aa3e13deb1dce5,
0x1f8001687e6357e3c8f36f07e0035113a2ed4349d318721c6f4dabe78c7e000ff2147959c5a00156,
0x24c871bd3b5612c240006d35113b505e98ad334922800adeab3441fc507e6d35113a2ed418ad274c,
0x83a149f07e1d48a240ac6357e2887e000ff21476560ac000f23cdbc28800138905d9876b8f324000,
0xab21c964a11f8006c5f3d1e79d1b42d0e1607adc474380dc3090381f141124628b7ce5267a7b8054,
0x39ca1268002716a4f210732b2ab21203c9151c1e394ea9609a240000d56a5353c841c11f9f273258,
0xf0ee00403d003adde7c984a859fc1028800e2e1c07a5703c9c002304777987a1c07a579654703e40,
0xc02fec1c1d28a107043d03c19ab03d002e5b7dc219942ad5fa7b1ad243816c7c51509183a148cc3d,
0x901de0449c96035c003d8bfa7838e5161606b7810d4000d47e5713c7b210706afad40f0eedf0d400,
0x11c7e1e3040e1400fad33a8900004ce05471f800c02fe11c696b469000e5389400f400268380dc30,
0x26800d444ed406fd274c64c933ed6b6ed131bc00d5184d550324c6f3ef58da9575dde91bc006b5b6,
0x634851e4f84d1e686f3a2b0003c8403cd731000026b5113b505e98ad334928800642ee604403cd73,
0x46df2406d51e12300708ce7fc107e8383e558de7a2d398679288ac1bc851e534530ba1bc0021840,
0x98835720527187b95e5c5095c841c1ab2afad9cc0f681e9ddc1a7648a06f900373a2d3985ec0d400,
0xc461c95e59708a11bc007205271a579714257210ab03d0ae8928eb50f8a651cc0327041a40009423,
0x70616ad6df198a60025796490901de2700f962dc161c16b7ade04a20002f0b66424000de5ec0fa58,
0xad49e278001a46f8c2360e20e2883da05dc29a400bce30ad59ace101a4000449c960586b781eb610,
0x4e157420a6000a21a97661c401a80024c671a9381a800110495194430ca200236839564c9e884270,
0x7f261a89a2897a6284007c001a8805f98d1006a000802b13b298f0200007c4cc9d14987cac00134,
0x5e984c884986536bc9f110000100956294612440000a62e96b5314e4206a0007419ca619c009e6f3,
0x3b817becb07de88be3302840124a621d261d9b807c0024cee3c13b498766e0490009a19c6a32040,
0xc04320da9207c000f61c38e819614052d33770ea28eb173942b4df27e8380be62bfb086b692ae010,
0x78d2cb3c2f0012686d7359e5674c2f0000f066ac06400902429f8336c5ccab01f964a12402d8ddc2,
0x1fc81a4c540c80083a148be338489151cea17e296c4d320664ac41d34aa5168750bd384d1086dd73,
0x17e29b81b134c81992b1f14d2042fe7ce792282f168936dd93610f2040005594f0e3812454717db1,
0x6b5fa07c00de6107041f7781127258066dcb7ee50f5c219a815095c7e9ad0ca0e8ce12245473a899,
0x149c61ee575095c842ac0f42b902937781f84a338395637ad3984387eb816b4100009151cea13261,
0x559377aa5807c1f0021c27259900e80bc00721c61ee579843d3a0dea4c1f00035923021a49e041c8,
0xd46f8c2b50e0a3a203715a4007c00721c6971427aa613a960324c0abf040f83500212280910c800,
0xa765763839b2726fc107ae700ca338381fe2c52eb532de6588c1fd0e381d05ad04000841c10bc1f,
0x6c43218664ac4d519b2e7282900237aa0ec0c800d95d89b1ad2724036ade9f8290038b1481b07c00,
0xde300a83ea0704770476bc32001b387ac10793985b41905eb0a63e369ad7ee46ce7009f797061f3,
0xac32c09eb09679906b677341a421633c32001de6bc7e1303809a3051c3e303040d4000af02c1c25,
0xa402b86214c0b074e556096624a06db39b615435000297204f7187bd7a57971d8e0e6cab1420d640,
0x77416bc1d00035904360ae401f83809a62a701d07400c0b077cdb61b5471c3810d800771de90242,
0xdb62f8cc3c9b2721849c901bf750e757160292b1731b1d1c100001b13dc6d7a57973657626cab1cc,
0x7400900900dee905c0089dd605cf1cfc1007e100c81d87ac18701e1ee594e55685b41d0e41d19e8,
0x85b41905ebe95ed8c2366b5e805c9c9b01d759d88f83720ea8220afc01f61e9b10d40098e3c7d8af,
0x8dc09de5c1b907183a9e1d420add3d16440000777b6303bc3e0018f07db3cfe1eb061c07a594e537,
0x785726a79c10aee150007b48b8c0ef12400759d88aba50f98c619f37da64260272b497c20ef20630,
0x7085a150564e1342fa133fdbc68eee15000ec1b4ed046d5c5a0021b37f2a53a6575c56000933c12e,
0x8851b180b57c1cc16612c3713b4140b5ac183a2f38457962abb6e286fc0e51e910f00ca3ee30e942,
0xb8c5f19fa31d04655069002133fdbc68eee19c00159384d0be39a134ecff429bc17c003bced90234,
0x90242a0c7f0501233c0bc36e30385aa385f19fa31d0465500b000602d70dc4c578a00e16a91a380c,
0x2d70da380e02c008d22146df0081cc16612b413db22d61860e37396962ab6fd470f28f0e94270869,
0x4140f150009b2731000498c48e95f37da62992edc204961bae841c18fc548dc0b395952c64241460,
0x237152348851b080598493db22d6e59bf51c5a902e91fc200006003f138a05716800395952c642,
0x26f0216800105d6e95f37da6299048eb986096107063f080ef3b6408846003c1116713b954015c54,
0xc205a0009c16a304777909648841c12aa4f778048fdf37da6408020000ef21262194257ce3ec2060,
0x2a8db9202000020900ed168200022a7da3e9882517c001fc5a7cc04194bb3945a00045c1c04bb5f6,
0x245bf1a4008c1edde43f011c185b11103839c81eb71c20f6706fe58b4c8c3a0540018c1505f08186,
0x6c22d40e0c350003502c20cfca86c74717f46d0b431a630151ed1040b000383bf8122c40e0e72,
0x1b03575b65763839b091209b6848c0dd070a2025abf040fc54000780d6ba75b651a240618ed16841,
0x98dd6d95d8e0e6c6d95cd9c6a6be412ac360982b9007e1bc00d05de90a7e8606d51c6a0004163263,
0x2c0075b65763839b15cd9c36d05de902429f82b86037c1d600a8bb0d8006be410d9f6990d30d800,
0x13c527187bd7a579714d842ac7305463f3f1bc360108b7b4ab8dab509a0e7a01db68a40ee7fb7412,
0x730360108b7b4ab7da308da64ad4263260e7a23c1beda2903b9fedd04836003730a2ce1bc0002dc8,
0x63c1fcfe100da63758320c8000d81b07a16d0743907467b5f6d1eb373036001c87187bd7a57972ac,
0x1a630de5ec85a58078540018c98dd89c9bf0d9c8149c61ee5797142842ac151cc0d8006c4960d800,
0xdf6d6b3ac38a37303ae3a440c03000cfc5415000720527187bd7a57842ac1044100096d1f46d0b43,
0x186598dc2e3be218d1cc7c2ce038008c236acc383b4ef9020e73059a6234180b5502127c313c3457,
0x2c000f8409b020080000c836104540826c10004e95f37da6299186eba107063f031ec9621eb061c,
0x61b0809cad274ef8c237de409706e41c6c183a58a7a070240002c0e8a84f121d60818f07f3f0a610,
0x87861080007b2094de0e81e390800075b6576068901860cc371680e0022a13c4817e6ce95f37d9d6,
0x400bbbcf163009038047da62993ae8423f718203be218d1cc7c3b6962c14b6d001c008c23708258,
0x6542604a429fc119b21245139040008786102c003be218d1cc7c3b6962c14b6d00240006807cef3c,
0x8c23702e587b20306ad02bc101d629c0e3426e6c65411908120240083a078e41a002d02bc758a634,
0x47da6299009eb9c68423f02400d234ad534dd2f555dfb5d3b85dfb4f3ff51660100033beb809,
0x70b70b4c200007c34f02791860905d8c22908000720527187b95e10ab078500ef3aa30b4e617b01a,
0x9c9436fc1a083794f230708843b6649007c046dd080000be58082647d8d621230c09ec08de4c0586,
0x26c070af1f20e8cd43ecb037f82561b020b46090027002d38a5ce0464207012f141c001d8e0e6c,
0x19c32550740b4564e134a38be0630d0d80014442119310c8001d089159380b4000967e0440fb7c29,
0x3a3531342e836003b0550740b4564e134a38be0630d0b40090242a0c7f050cf0dbb06d0320c800,
0xe59bf51c3ca3dea535c2c44299cc060c8360f8602d42d0b4006d06710000b82df0483e0002d1182d,
0x550740c94c4d1c986e08935e30c80071e1d8224d78c32000af1f02e0a20e8cc73f16b7aae12166c8,
0x18212c4d4451c3ca3e0eb413705908a4561171dd32ed9058006551bb5a12108005313e2f041003b0,
0x7f986938400b659b4e2907273709ce9bc5dc45bf50c32e6c4b10442098128a03e90a7f2b85711006,
0x4547c0add0f1c2a25427a81c0030fbfdbf51cb07a94270b110f806018008c23702e587b027bb703,
0xb722815f130a8060867309411c0adf0f1c2a25427a827002590c8468a057c4c2a018219ae736fc25,
0x581bf0f0007f9869386016540ec81c1f06fb220ee5aab6fd4709c46ec1541d20878d4e4e0ba0b400,
0xb42ce7b02c0300c002c187259b382e09c0007adc8a25815f130a8060866b6fd4709c060009beca72,
0x7f98693860165400180f9cc27960400301c1be0eaac3671c2d018009641c0cb57d581c0022fa4e0e,
0x12443024006318f0433b08004025f698a64eba107063f718163b4ef9011b88634849cc7c2d60f303,
0x5aef6bc0b000ef2487822d7550383058007181b3b4ef24a4022d7503e6c7600c00341cff3c9b580,
0x839e87306f54c0cb68a40ee7fb741203000763839b143094a3292880300085809e0a6402c0c95eac,
0xb7c1c000ef0908b05800e0a64030ef2488b5d5d8e0e72245bf03000602ef06e41721c67b636ab2b5,
0x7adc03016602ef06dc871b5eab1477301c761de9b0f60940b000047d9ed99236ad60e1beda1743b,
0x8000010498f1e8070000241685980bbc1eb71b371aac030048f1e803000761de9b0f60940c0000b,
0x8be0e4e40c070203bc925d4f1763839c9606fc0b00180bbe41763839b1ed7a143096b554ca329288,
0x8000763839b14309702358d39900c0002602e307b4a70126d763839b272095bfa20912a40b0000b,
0x4419b7dc21986cad6417b40b0000b971c608004125f67b6648d81b0706102c000326d601fe10d75,
0x7d8190000bcee6d6017d1242002c00eb6107040b5f6633c5d8e0e6c9c943095bfd9e7ec08917789c,
0x3cdbe0b000641816d4f30b000364b95e98a3c8f36f82700261b4dec090000bc1a3bd1d070009b57d,
0xb82d799133cd5db24b8700e4a8c2d000f274521a542e001706f4b87008fa8c2d0002c3657a628f2,
0x3e03e001d77555b0f0005f8791d934badf70ec000c97e1e476495340d800798f33e18d0c800364b7,
0x721c61b65caca0e19942ad9cc33ecea4447c102c0b4360ec3c0f8f25c1c0821ee97e2d8741c0018d,
0x5e30905ed05c00359f6363029e5e407241025de1924090a160dd0d8dcb307adc4743f2a633b7ee5,
0x51c910701787040721c61b2ac2adcc905de1aa7e6d9e405c0006d1d3bc4000257966dc3aa1603c09,
0x904c0027048584a05c0002e620673bcf0f1eb73f841c105c0498df602c00829d8e0e6c9c9436ff67,
0x50dbf05db17214230324c102a0ea89d902b12b0202437904243a01c0001706d1d21017001c806942,
0x705cc0701c00026e04096bc24763839b14309767a202b0000412424002622aeaf0103f29dd8e0e72,
0xb708c38c0f000524f1326c65873a647d4370026d6017d066621242008000cf02babc1c14b7907000,
0x6e1071a5c0ac0f00024829d8e0c0c9b27250c256fc37841c10af67970299fa88719c203c3496035,
0x833b3c40f0585271a100700b0025806d1d090382481682b816b4580580095e5cab01c0700003c1f,
0x97142841c1ab0ababcc00103f29f04e0c3a50c17c902ad9289128096bc3538c0f0000b87a128ce0e,
0x91d8e0e72245bf0580084a338380f06d1d090840c1d89c9b16fc37841ccac80f001c8149c6d7a57,
0x1e485bad347c40f000320f03e0721d9ee667b81c002cd97dee070005f879216eb299f105c0006c40,
0x9e46c2a6339060e025de1aa4090a169f8122da2833edf7902ca44666d8470b462c12ce0717e0ee37,
0x580098819cf33f03fad841c1059c871b5e95e5c50aac2aeafad947730040fca7763839b27250c91,
0x4d1ee7dd8d05c0097e7b7561f5041c000170c81c05a5f9edd587d4105c004c5343c01c001f17a58d,
0x911e90580087479391b7da5f97f13605c0005e1d1e57e634329ec167b8a60580005e370ec3607016,
0x9e6ce7906d025de1924090a16a00128a2df2a6330b016364272dc2e1568d05c41e8cc570cc34d2a0,
0xe0e6c9c943244c6d9c177b43f2a63390703839de1a8169f9b6790160006ba0017000d67d8d8c0a41,
0x50cea3be308a41104a42048007235e5094707f83058911b0160000498ded7d8179b303bb41f001d8,
0x1cc6c7471e346503423a8ef8c3438a6189081105800eb610706ac7301606db109078763839b140,
0x7442900041e8cc5724c34d2a090de909c009601b05aac8413c4cac47d5ce9901600016564371e016,
0xd38290004e09c290ad0b49f696c22309c006ee477442b000297b9e9298290018a61d27875fc6ee54,
0xc9065914e39002a86293a248c3fafb0e8270a4860c9b21e41c7dd4c298df0680064181d24f2d31b0,
0x763839b27250dbf059c81481732542841c17b43f29cc0ab279c0c1a9040977a42860160001a1b035,
0x7a9ad7906e38ce8964110006c3a8ef70a29c2c1108e7e044008c2803b64004c130002407c1b05c00,
0x6fc11149c695e5c04a128ce0e058110025806c137b43f29f797b011195609154084a338620e4ddfa,
0x1e0d2964e1dcee2ab4149fc3408a81c341803c00149c695e10ab07804800cf33f05dd8e0e6c9c943,
0x6017d065ed12443d7e308db03a00139b2735d4ef3b60e7a00d179e454e1204a587a86e27f74acd43,
0x7d80900240240ecba41d7908d6b416000240466d763839b1430bc14001ed18e303bc110000f0466d,
0x83a5887b8b4e4110240003e1eb078b8701e965398580905180905ed8c2367a0162726c762ed98f03,
0x273b9b5805f419989edd7c3104e73721c44f21071a57acc7801800026ef3c66d5f5ed8035f8d812,
0x24009b01309492c0986180090033bcf57dcf81001c000040200e248b359d680501e499300602e4b,
0x380c030003bced9022146078be1403840b002303bced90009762ed887031e1cc24940645862b9d9,
0x5901100213895a3d2f49604791f56403c0032cbc1d149585544640a0021812a7fb800802b1102000,
0x504120001105b4bd25841d012c7a1d04400695933ec160026bbfc21050005313437c12002251e47d,
0x1d1ee05d41979db04800845cd94c170016b315c98f4e976e42586180580061074c796bb6611315db,
0x2bb03d4446ad6b584a5020008ded32bc7c8513d2b857a440f05094047b02d0f5d25ab04a25058cb,
0x1e1cc64472048ef3b640a623450060df457c4c147cc2a2524ea4dfa9840bbe07cb544c9cc0f02011,
0x80df269d5c34f13c081523a40f0c4d02800099fe6180c8fc08886b83be370a261b4e0c7f5a702000,
0x2464586009001f698a640240892f0326e722500b1f2617e80a646b8730080013d50c8202c007e991,
0x20047638302c099840a7ea4b8280e010006440a990d3c09e4619a73dc0a000847d6d302800dc0ea,
0x340887a1c0787b96616140040018e621c6972168a0080018ce30107235e7187b95e5c5098885a28,
0x7d4e0989a1b6f3ecf00d9b6807b409001c10133e0933c9b419989ed10e3016d753be0a0828004e73,
0x122a13c0a6338c010007b6308d8ef7a13a028001498e62e1e0e53f4be5d6fe6b9be1a8ddc25292d,
0x200063010e31d613c527187b1a365763839026c62251618338582577045ada907cccf9e40900009,
0x4e9e837a2f00400d9575779dc902819f47f22313509ca0280013c527187b95f6502175769dc0f681,
0x122793009cfb3c9b57df11f37ac086398b878fd0e61c079cc966166145302a3e411ca51cda5a8ea,
0x5018016018fcf33e004000040200e248b359d680501807
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1477 72 0x18000000000006d00000000002ffe00000000007ffc00000000000000082000000080002100011801109888010000180100080000808088109098898980100b1069192e507c40000000000000000001800820000000000a00000000000422248c800000000000000080c000080082c00340018100c407000040002040001001000000001200100000100005500400110004600010001010110010011024440640d4000803942058000000000000000000000001001000000011000010000011313000011100000000000110030012030018ca01e421b317c000002080024624d96a00004108480914000000000080822ab0902082086626b400000201091124002000084020624d96a02240621804480010010412aaaaaaaa8125925125bbb3bbb9b000000010433333333300010010412aaaaaa8a8880888965921925965964125925d0eeeeeeeffe1101001124b0002482492c90c824b2c9048577577775577000000000000000124064044004000000000000100004000000100864124100800060000000020020040000000024020000004805125864804565965965b3b3b311b3018000000039910113323bb3193333119093013133b1b100101991180300333ba8033b3b2b1339bb2813393b2b333bbb3b33390909007cffffcfffffff817
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 125, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x87a2489521402263f901460b8880008822140d212cd21000fd4251e2cd1e000de3d97e4e1577b229,
0xb22a0022956147549ec6a0a3354e15594f5c9764e1a96c9c160d820181965dd20109a7ea210021c,
0x6a9a46a02628c7609e2a6d4e03742405172289107314e1d800615d2278ca38c761d80009ca477910,
0x6353b58d8a645195692f665dd4ae215217915c76348e55594f5c89a705d20500668e2b00147549b3,
0x28cd73693972c3e554ca3a870289c6441538b800395804f22d001356213b5658a8b00062d355b988,
0x5740d44dab54e30001594dcd74e533611cb2843e32a2f0018858d5962a2d56147549ed6cdaa6a137,
0x28513329535d94f8cc004c52b65a320010783d608421154d7684da753d4e1f8ea8c40035cda4cd86,
0x5ec578be2f0018a639598c40056147549ed6cda46a0a38be338ca0f8c61058a2f000d7369336115d,
0x521798b85726000354e15594f5c946261c16a406759d51542038dca108980016b6313c8cc0052179,
0x348e55594f57172269c168dd201876000010096d8a16e5c1355b8008b2318b5528cd476a0a32622f,
0x575a90014d52d7d5c000395804d876001056605758d194bd997752b1da1c8821e3f52115c008ac76,
0x74827695de8a804380dd6aca5545108b80020c8279e2e0013621837671837481509d7d6962a37603,
0x83e0684a2f374d11954e5d9a5778048d000575516922f00213852140012f775a938dfa8b98602c0d,
0x195412c4fb8bcd15395b555c16dc2f19400476068bcdd3446553976695de01065001635622e4111d,
0x6a15184a106a400195a983e10844650012f8b9dd561a967da9002341952f7759f6a4650010483e12,
0x11aa8d110158e0165ca0f9553b065001513454e555c18d0000a027091b58b8004120f158e0374a2,
0x1940084a108d4004bd2b665a900065085735dda94bddd8b9857481f0dc0602d8638d9f7e88365d63,
0x219438459a4515819400420654ddec55d58345556a50483e35539727049726406754055199c66886,
0x61c16d4141940085065194006556b631428d800521475c1795edb31960d511458399766d2f78a35,
0x51a36d4060a1d220c00858765c0653f10b835445160e65e104bde2219dd55ce305cd120d865554e,
0x6d42825985748d902979694a107d111c071716380020c824158dc005c14442de28415734555539c1,
0x401172ddc5000701c5c51c400835458399766d2f6a543774175f5de20cd23958050a073d95d8dc94,
0x348e5600f646556571574bda96d5ec774260a096615383c8d914ca172859441516b4718721e87cfd,
0x3da0757637251b5258d92847144494002198890286e2315c5700238864fc409056621b535705f563,
0x50ddd05d7d695de085778b9857481f2514451de26cd57018d137555159c14414e07c00348e560142,
0x5157965c17695de1c973084650015a2496f515977781715c008d865715485e4578354565d9b4bda9,
0x538cb7312e2758474c0915c00085735dc728b9a57480a2580040998568940020d4bddd15d8943948,
0x4ed8a2520d838654bda9665dd15d894394550d97840172adde20cee25979029d20a1b5090145c9b6,
0x4ad4369cd7368ef81c19055604e52e5460980dc6584671bd7a49dad4c09d611d3024650018b4d588,
0x1940042d0e20c83001915bd67258005154d5c19b77943240db20c00841532ad736454565d9b0280c,
0x4f15a5e9c50008a220e03d8006215961c965159b4ac83841532ad73194a849ca929ce0194005e465,
0x1717a20c005815d5fe390014d5f5de5741269c2a585b56841404e028e0002a0217794d0a57f57528,
0x5394f6acea1ddd302da67502e068005148365d9b840f661d4354cab5cdc9564ef715798e1284f15a,
0x194001963235cda4b93361a3920d6f62567569876508a3d9971ac6d77d610690b48e10551760ed51,
0x35cda4f0434b93361a39228f665d9c3806b1b5d274ddf1541544602841545da1153e135e0785e62e,
0x381a6001333d9863d8005651354d732a021445de2ad4d0a52869c4720c005bd8925967569878c994,
0x5154865d9b5e52b35cda8e48361cf6621a64450e2a17354d20428b106800840ab54d732a1272a4a7,
0x4186117cb73a1a60004b0e03d399a60021c87917000fd401172dc830015355120194008360e06865,
0x79db504dcc06dd503dba6f1a6424eb418513a0c5320cd698000e03d0d8e63ac003a0eb1e8e8001a6,
0x440db53890339ed55c65000d7368e04e63955ca972dc680d10554705255136dad1553c24185099ed,
0x25919195735d8a82a979520fc535705857d77da7031976706c01c8387d1753cca699374add026c9c,
0x521945d53c698003f16120ddf87d175517369ca85e43b03197671161b13135ce04cd86228ca00188,
0x578b23106a1988902415982518786e2359c65329a687117881213f41a001545cd762a0aa5e54f,
0x825535cd76270aa538d5559cb4e5cf7d820101d07554310d94080008662286e2387117881213f465,
0x4f56c328008c8d73693361a39081875645c5cd1354c20000f622997671a2381675686c77d6105522,
0x5449d6b521000aa3849c50d467409c001114386583420258ca481535ccaa3849c50d467402000167,
0x51ccf698006209656587271272a4d4324a75e52e4e4781f5c6745a71bd21369374ad9676c1527000,
0x33d5e698005b19d4b146525d07d81d07400568475b19d69d2c4e1467d9d0095c5000f60eda26ad4f,
0x33ce93d83b6715869dab055611dc3582582759e70a579100447d843001a661d59715280754f5857f,
0x5cd762a94f354430020d838ca8421154d735da135389c8c8d736a39545a65bd896514f569874f043,
0x3c04500045104df3887a1040086505660fc86d6120d7f87d5e45ccf5517653da60002010d0566154,
0x3349f3c000431242b4450010d498ad1040087c411161a8751543c4d2bc323c0320010940c4d2bc32,
0xa5790edad1e1ab7503502de77584473df6039b90c8f03f50017c6834ccd27c32000411145f1a0d3,
0x61e324f0cf354e935cda549582a891221976712e4cd8461a395e02c1b08a77de4584151a98248e02,
0x601405db527c0053ccf3a5441a9da0d5ab0ec7d711aa1bc9600157561281a8005bd892599453d5a,
0x27cf053d615fccf578f00019d689493da0272418050176d4f0001232596c675a24b1993d9307260a,
0x5f60352c2c1b1ff695df11067494a748584744094340053d615fccf5790c0023235cda4cd868e551,
0x8292305e0b0b06c695df110157a9f84e1240010c5b19d6892c66d4976d374e0d73692e8e55780817,
0x48523744780c8004dd2b6599b76c6c055df740005b19d6892c6599966d30491608e5df3386c49800,
0x525db3c000841535cd76538323c188565874352653cd53a4aa49ca929d793252e4e5c61bdd036a39,
0x10d8b6335115e561dc43400329615fd5e3797e4b13c4e19476d49434005b19d4b1964c90e5bd38,
0x59926002324ad96621e50558756527000d7369576213361926524e13bc8749800809e5131433bd26,
0xd40042cf04350e7e1615fd5e3797e4b1964ca1e000765797f581265ad8c4d9f8001447712736926,
0x45ad485eb7d9e5078a350d253bc7d1e130759bd0140e71c35001c41bdad484a3494350e5977806c,
0x4354f7e0cf354e96255e5497d5fd44690295e5607712735cda55d884cd840d41965d9c7d42c1b015,
0x20a48c1782c2c694396215949187490000d56c6752c659994c9300c96f3954b51149794350010c,
0x60df94f127002326215961dd0494005b19d4b1966659b4c9306892458239368ce8c86c621df56524,
0x3e4002b0ad648f95a168000325be33624320014449d332596f00188565877906c66d43824ef81c15,
0x54224896263f901460b83e40010445198f937d2d1a5c0398bf3e40012d4c5a10f144d62ecf97013e,
0x34c360016f4183012c3d34d6f000665bcd03587a5bc001443040d6f000f9888fd40223199d857cd0,
0x448300d83d0016f1443043dd00003643c58340d61e96f0016f4243f0d906160d03587a0f4000d83d,
0x67015206090f4005fda777c7d5e57b1b19b6a9bb1e47703dce74dd60140e799ed3e61f0f61a875d0,
0x74828740000c0360d8004191286a1d3e4006513621d865ad824ccaa621785653961dcb7186f0f419,
0x5e478780001ed7b6a9bb1e406739e00014450de23c59d55d5234555539c16c8140b19768c171d5b5,
0x780003797e4b1eb0015a549545cd7663d4e53d3632cd1354e96092e22caa05d975e02c781d274e2e,
0x4b14300de0780003c59d78144741e248d57254d15554e56dc168db501828749f500195645e085a15,
0x7d5d045158569e28d9447400058d14840ab7d4005b19d4b1e000210845e085213859d0645d0001f5,
0x4e5cb8e0004ad4335cda3c5395446c65dc66ac6f031aa8800062d354bda9665886353b629dd7ade0,
0x8e000562388e000645948cd360f1825d1a72a819670e12063a0014451de48819b7846c4dce935d56,
0x7ad96080818e0004821285a148480054d735d94e8e9448e16c675e06599b4e1db7841555ddf3386c,
0x769e46a159089cf558d528c854463c0016c675a24ca3b000de8b4810823a001885658784a3837a2d,
0x38d1127a3d001948cd3c568038e8003d88a65d9c3506c8ea3b5623c652330808121ce10800051147,
0x5382061dc45663a7162d511476ada88f558768843523c1bc6c6a9e3048200016c675e0659994c132,
0x51c9685da86916c78199688264c20a05c146d5c50010b452388c8d736933611868e52254d515cd76,
0x652782de1001db7841555ddf3386c784008c8f635e3800187565888c8d7369338e551725288ea18,
0x14451dab0ee1627127270005b19d781966659b4c1328ed9410d448e188565e14dd38369f98e557,
0x665324c04339527001c57855253cd53a52535cda8e46a2719449d3361887624438cc9c0021664527,
0x3e92d1600087c363e4580fd0343e1a874360016f8761a40c58340d61e8580021484c9c3797e7ad96,
0x16000114661607a530697012d4f8fa160002fcbb734e21a469000df4b469700e62fc7a000ac2b5c0,
0x694794d819739bb69c0674c2b0d858400410ac00162223f623199d857cd054224896263f901460b8,
0x8e46a48c320f544769dc215864cc82620cc565392a9e472dc61b19766c6f78d43880445e57b3bc77,
0x794150d8003797e7ad96665324c043394320021e841535cd76538354914f33cd53a552494d73692e,
0x54d735da1484d4e2703d7810c43552579f86918951c3d00196664366513000d6b4303d0014452d7f,
0x4355e64da451c3d000203c10d5797f43993498200002b0c83d080f04355e5fd0e585f80ac0084211,
0xc9966647f4c21e0d49f6501d000208441d0d5234912825a3a0740049c3d5b1e0075994c19407400,
0x50de23c55725601074008b2310ad87565888c8d73693361a397251354d515cd765381d33cde5f9eb,
0x1302b0014e53cec080008360e0758b741354bda966588635eb7813b5797d5fddd0659c584158d944,
0x354ec28d556d9ca2658514c35001b253cd53b0a3169556b5ca09d8514c35000205d9b20b004821fa,
0x549616902b440351306361608748958050a1ed795eca01e4d80ac007e8e37c035011735d8220a54f,
0x5fda4585478d83d001985b19f4d835000ff3f08387d170ad5e6619f1302b0017d5fc1965d9c8ec15,
0x81b20b0f1101d618c7f559c11a400354cc21d860cc6300110188a58dd0a380d810078758580015e,
0x7b7485816000380dd28896001766c8042080065df305c7a000374d9d26098309d790659767058,
0x44155258584d13a619c77283a050225ddaf26406748580018260c192559c428585e5aa0a57301058,
0x6095d4d1863441856db51a4005483d42158569ec8da2151d056a1a4098697e8e31e88253c20354ec,
0x189d20dce31a495380f1374591015d02ccb3b139559ca1a4005555b729ae1080675dc802c0b0017d,
0x402263f901460b819800270611989f3e05b40c3813ce616c002ccb040c9f0011f418b02700044122,
0x8973010464e134618e171c3a0502f6bc460018205d9c8dc7f101c70cdd174dd7278466e05b11800,
0x53976209c101151051ac375a305c956702f8dd326dc46000cb344ec4b9398bd5155a0c6a1a472826,
0x5587f8d1c16a1a4538cb4e5ca089772689c18464370e613c8f43c460022f254dd16c007e8e311955,
0x5ec5b0015116e0113c004211e1e958568657b23651c69198460dd367498260c176705b8dc4075863,
0x5545b380f1164a5101ca748421f1d716c0016cd84e5ca0897726585748a05e47b16c00295d21ec7c,
0x3c4591000b32cec4e5567280b0005b32cec4b9395595c729ae1642f381c70cdd174ca05e47b16c00,
0x7742b0d45887224894465783d5f57f05d9c584158d94713d104804c38df0561ec16d0a18895748e0,
0x518467580f6d1b31f458000331e1865ec3a118004090566043194980ac004d62c4bda96218d4ed8a,
0x19000579615fc5b0023351d4b5f57f6915144d0a5653961dcb0659c5563b05556808d53a4cc130ef,
0x701b754690006c83e120edb403dd61e1790a4275ddd506c690016c675364c99c6514b5257d80817,
0x8084c650ef38d47519a45455244d0a5653955df172de855469380e9571ae03dd60cd86229102a577,
0xf1a76c15303d0a441d61e1792805800076578585f57f1a5875651364d5151da4160000659767015,
0x11179158690005816d6133cde5f95c4d93267194519498081780db50a018615864cd885653961dcb,
0x4e15754ded42910111791585800187565884cd8672418051b51e8003d83c1398869d5754dff42910,
0x4d0f3190002288b3dc64000d736a391616c674644d93267076651498081780c7a3d83c13869621a7,
0x6719452d495f5ee05c64000de5f9364c996670f44ae3983d07565870f04e69d53842122206461933,
0x324441e07d4e5fd6d1cb0c40f7587f0016c675364c99c6514b5257d7b8171ec001905b5b19d4d932,
0x160000659c055317b9888584c565378519476de851d2b5615783cfb4123554d735d8292a579538ce,
0x8c9316711d581834d8e38153461817724186d41406000160641d87b5797d5fd601fd875658841e32,
0x8941c199b627c9e47d292d87f00188862324c59c85e0f47488852358e4ce54d76538640018756588,
0x307f00158559ed354e90e8855ed25798111120f4753184e355810454e115cc9b29da787007891d5,
0x4ac7f0013638d3a4d184619cb5547f675326599c4ae0f47639580ce22216412148d5535cda729d79,
0x76c60129d9180004752b659db20415675a7551534888800018191594dc7f609830659c58015475db,
0x6752b6593222000872248946627d2a594606592b83e3584a132c8af40c6000131442122da0f4192b,
0x1fc7f0008861d5911d888623285e0f476145823569d53220001903c4dc88581a754c608415483d6c,
0x9e109b872d4f355bf2141c06de77541106c000881273de7558853548f001364c8ef2200022076,
0x5da3b229a8692305edab53958380070b1d72218260c150a5f68248f06ccc38d4f0ddb8148557541b,
0x221df608150a6026fc424009c148001846834ce61444d40c420018844e384cd97671846195154d73,
0x4292211952745a8275108e133618850e97b79c4411800545535cda8691ab718a31bdaa031976706c,
0x8cd4706d594e55772d551196c675362219c4e0e379934618853543e6d1b30301b00156354e933052,
0x824400016c675362219c4e194828f67b547518176d20b03c3e758d51488b61910025791580900076,
0x4f1820659c05481824090010a48910551525cda76aca75e5471dc44651ed4f037609d60659c10015,
0x1090027042002384cd9c6188122ce1100005653955dcb55409558d53a48b6193310153149a751d94,
0x6942a029b57581402184108a0730501186817cd33354c12cba5a592108004009c118006b52173050,
0x379552303e5588d2059c7b5b468194829e6518175f60b1b1df1090a440445e45602400545530b173,
0x1088f79c840240005c0a829d620063108004d8886720a05c7a06c0006c3c101885653955c0972ccf,
0x36a394752e025875663a621134cd86545535cd767254e06d6c5f9825615a51d836ac295e4127b410,
0x430ae0d838324f56c5ad6636a324ad96621f5565870d8100001d8662286c2b88c584211e1fcd7,
0x4e47d1e04472db47f40f0c5d60c4008c92b659885653776c155fd4b642330c8008353d3296c7e02b,
0x4d9710d80041cfb565372b8b1412166421451d4b5f57f8d5a40659c54d735d9512a4295e54e324ce,
0x4ad5961e1483c4e0f23569d530ac001d8360c5875658841e320c4000c83183c31001645817f5b14b,
0x8402b001884fe3260d07580360016c6753f4c996621e0505080c4000ac3159d6c6753f4c99662216,
0x4c99c5c5885255950587808175f60352c761a4090016759876108000ac3159c3658d084520d83962,
0x509b07f82f55cd15554e7042b0003577563131f00400062e31024100acd736a391096c674314d93f,
0x8360e10c000420f4bc430002b5b1425058f52ccf7f95734555539c11242f6c02b0005b58ccf5f95c,
0x69019671518d0158ecd17b84f5914e5c8146a4fb6b9041d47425c997542b0003c1397f0ac2b00043,
0xbc66354cc6dc9f4e929728b61691f0c4000ac3158d088360e7402b000438d42b1da3651d4b5f57f,
0x1994724c9f72929078b66c51f17031000768d94702e0f475048d62f844d1871555395b891c168e25,
0xc43c5696c674354d88e4bd717b20f4750455e35346115554e56d72871c168c99616240be2533cd5,
0x5f8464d8d17f957118005b19d4d97152ccf118d155dec7f938124005554e704490bda3118004211e,
0x345ee539720504f68c9925c06015d50ac001397f11a3583c0b4bd7e0d536569f0118001255a16ccf,
0x196290f5520c40085a140ac1d8662286e230c4461da3651c0b52d7d5fe0f411a40659c8d5518d015,
0xf4948353d5b17e16c31002360f57e395420f40051d4b5f57f69019689635490e0f4000749440998,
0x3f10b8341d2ae0e8402b000094d62c6218d4ed8a0ac310f502415981962b024008360e7403d00031,
0x804150f4004099858c460022c8c4314099869a2d58d665918841cda8c83d0020d87a0e2ae100c400,
0x13c0062d35621194ec0b8a4490003d62d356218d4ec468353d4bda95b17e77566579645f57f05d9c,
0x3a4d528c50039164284f038001dc0e6f5bb1f40e0013c4e0ef1400003c0e7580e001530b1736b429,
0x5cd7635c295394f4cd843a4d5330a314dad7086f0f4005658706597670157a13735cda4e5cb55556,
0x3d0761988a1b40905661a620e2387d171262c8c62d8cd4b561525f57f691600398841d138c953,
0x33cde5f87653c884d99c101715260205c7a100001ed4f5797d5fcd53a42928c4f6b5971bc1971049,
0x6204083d074591b841605fd535cda70ed871723a1d94b100008c8d7369338e51354d515cd7653849,
0x579525f57f354e90a419670a36b449410a93246f4e5c6124004c4d74cc6f4e5c2124005600e03800,
0x53d545d84f0020f45a1054d735d94e124de5f8764c99c19da70ec0c5e57b4107e29cd4124001ed4f,
0x35c0e4e5f172c821b15553ce90380033cde5f8764d9326599c139943d12b77d498e60205e031b1a0,
0x6560652d7d5fc1965d9c8ed5208082080008b2311015961c4913c7b16d525797d5fc326916006597,
0x309be0c0002dcb54184900129470b210000431545d8200000b83e100805b1397f5b14b4d97102c00,
0x45904840304e1ec7a55705cf57a8561117902c007f95734555539727045e68c40125092c91a0c140,
0x38000761988a1b3fc8388e1f45c0e62d356218d4ec0b33cde5f8764c99c4d84e080355c52f5260f,
0x836194121b3fc8387d17841625b19d505364c99c63d490394b5f5ee05c0e000cf7f9573454e30d72,
0x4fcb45b113588100018b4d5886353b10c0e4bda9665dd041eb7815e599645f57f804176701503800,
0x2a54e03179350a7030000745b5996236a100ca0f074005b19d4d9326717152d495f5ee05c1d00188,
0x74de5f8764c9966713f4d96713971681df5240c1b12b36a3980a0305c090020f4121054d735d9a7,
0xf0c05e88345e1f02c00004025a96d89e285b8090ac3d02c0e8b2310c61986cff20e1f45c1056587,
0x8423545e1487d7a20c0c000d7381392f9cb3640b440a95cd770101c615a5311483fc0b0015369dc6,
0x15961c893044e65d9c859df2046d864db86d9e4d8035340b4ae0f4100c54d735d8a9538d402c00,
0x6304c02c005c4034d80e0007659cbd02d884fcb43058700d13535535cdf708579520125e9a719c0b,
0x14d521a505c008b23102c1a0410243a0d83a102ac0b002338b5700400002d700395e16d6659204,
0x69c0405d7431985075377b1e955cd15554e5c9c125c13755b00141d000dd38096544c76b4d92841d,
0x36cbc131367752f1ae1983d047d21b076108d517850ff20e1f0740058917074ff20e1f074000f037,
0x20e1f45e11854204ddec7a55734555539767047204dac08000374e02595131da85f0790800016d64,
0x2f04c4da1b7752f83d04030200f03705da7011f4574dd345555395b5c9c16c09925c057540b000ff,
0x671a7204150a5f280d2b0300002d8b4d5886353b6281f15e162244e65d9c5fc810740e6694d51619,
0x5800c0014565d9b219436681d000fc421485e40c620c161c2111df769c2903000564b161cfb2243c,
0x6700c2055367a3542a0f8e52b3680c001882b8c161e1311c0c54d138d63983cda8c82000173031a7,
0x368d7081391bdc6080004dd2b659db0542b000d780cb90559c38c86080002f420564b161e132243c,
0x51c2062036368d78e4b94cd13330e354480692307240c00159504b161d83580fb429535cc296942b,
0x50dde66890452102ac030000c59c42368365656361d087e60d0ac0c0000e074fc421485e57b03076,
0x60cda35d4566d602e54344cd9544ab42d1151ca36a01900159119878360e4f5f500d835159766c19,
0x12f6a5dd748dd09d7d57603030008b2310301a00d88064fc4090566065260030020d4f6326016b,
0x775d2380270a22e5c8a56d54e04dcc0300083cfb84419339555395b705b7200200015d8bd8151c19,
0x7d41d03803000fc420b1851635040e669485e4bc0dc0c8d50a4420f4bddd74862030000812f6a40c,
0x1445d34c300004d12c4a37020000791ddd40300000d8b4d5886353b6281f15c89672162040c8360e,
0x91d21f03875ce40d031000203e50318451174d30c8003f5000806140c51174d30c400080f943c61,
0x4587e1d454b2120ed0fc516e512091d21f03875ce40d0240003187c32424b2120ed0fc516e506,
0x6a1aa8bc0704a0979c31868240803087c411843243cac2b5683e94a048001445d34c320021d0c030,
0x85215344cb5d5575452e4e48b2a986729c35e02e048d4738146e406749d38b9791e0120000c6ada4,
0x824200018b4d53b4bda96298d8581f7748965d9c514810395a4518f841540b5735d936844225394f,
0x50c2000020089362218c4ad9b51420001835ac155802b5159b82543088002248165c6d77c155802b,
0x19966c6b5158c0b8003be094f0157e42d001966712b8e19181d4309000081966712b224863bd8c,
0x380051e5af028000818b049354ed8a0698d07c120022c8c55961c20068240882e4ad2c3682d8e420,
0x2e8ce2d5154365d443be098e13c241c960dde78c130a8250a579561480297a48c5515039755a8,
0x6599c8e1878e94550cef21890069a18b46a511e3028000281a075872288b204f2028008e95a0741d,
0x480043989841435c1535d9a13494f0480000c12621358c98b638da35e394cd8644d2854d515cc0a,
0x65c1d5846d77c1d0014565d9b219433bc20001966712b0481a219943bd4304800040122187663170,
0x4db5048005655780022000880816b080000681d565872244e65ddf1b41d001888c8206519303886,
0x63d9a5680a0022c8c4120742e0412b368d78e420625455357065d7d089888e133619c91e9fc80816,
0x5d412000010096a5b6278a16e0260d8380a02c1262d354bd886353b6281f7741a225976704c20545,
0x40cb208800280a461420000a2275853c8a6074002a0aa6b4f228816000ff20e1f45d545cd762a94f,
0x850378d6118722489424088fb574ee345555395b5c9c168c9925c0575422000fd19824000402c11a,
0x2358421445cff87c83090005c9c12649704da301406754060000e5685b63c4c4d9dd4be0f41012,
0x6a11705973011546b420380591e57c22c7370c16000aa058d91c416001377b1e955cd15554e01806,
0x204225c0db131367752f83d04090063b95d544fb7d082538cb4e4160f01769c04018003fc830761f,
0x20f3ee1054d7369caa0ecf2410a9058000f01769c04010004d62c6218d8593b62889139976717f,
0x718a82a8a95e407364706b4266d4137301c17823615d503c116e9bc79ceb41903144e8314c833407,
0x592e1b0e01b8074cc8a61807000074410a2a41d16573031546c47e5f08b1cdc301c0054d515cda7,
0x84933045863c88b01c004b86c3806e03011440a9075b1030004cc8a618110014d5c0043fc8387d17,
0x3c88103000565574e58772c89139976717f555df204883bc4c80807038120f1a754d54429740320f,
0x20197808d95d4135357d6d426058ff20ca887dad45c7005800520175e42c085f7058002241122d9c,
0x4cd8654d515cc0c61dc97101c05cef219366701601c0064e3a07000535491ea0205c003bc8613087,
0x91535cd7669ca82a5795387d35016001888c9316711b2248661d5a6680c000da35e3901d8844d07,
0x170010db3fc8387d170592b679ef551735d890155852a94f7b4d955c5339dcb554040020f41116,
0x550245d20f4ad257bddb24055615ed55cce7ed5572c1e14cd922caa245866c5c802013759b001404,
0x6710721a393d004000892059c01400031594dd872244e65d9c77d31858046500e4d8120f03769d53,
0x6218d4ed8a07c040022c8c410408765c1945ad36018000680662e3101c04015875641c621708c931,
0x6c63528a0f33925030005802b474080010566065260070018b4d5886353b6281f018000100662d35,
0x6c412000ef8253c2199c0558304000021834d8e34d13a619cb0343a5543e69cea54c8a442162a614,
0x30005640c368d78e53972d550f80f33010519d60cd846180d0e8ea2281244153545ab030002a49d,
0x368d7622394cc1b44d8354d515cdc46a8290846f7dc060000c62064368d78e5336191303553545ab,
0x1c00368d78e53344d535cda771029695f71bc07000068b2318ce2d521795ed476cc070318706159,
0x859a7851538d60f4ad9e5512218008001875641c24847622185217985e1401e3283d1d8d56054da7,
0x20da35e3947609055a754d13429225655477c0e1b1485ece004479440962a5b101c001913102137,
0x6cdc16dc2f020004bddd7482809e2e5c9a56d62a050e0295107314e020008b23101c052243c65d9c,
0x4d8370212b4de0f475ec8d61155cd15554e56dc16dc80010000220f47635844193b8d151d555395b,
0x89e285b80902a1988a1b88c043f108478060680762d356218d8593b628058515a2480e6699e52179,
0x10096a5b6278a16e0240402c0300400004025a96d
]

private def chunks_2 : List Nat := List.flatten [ch_2_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 486 65 0xc0000000000036800000000002ff00000000002ffe082080080000000002000082000000400222204444000420000400000046002040002400440404000005881c8817283e200000000000000000000000000000000000000000000000000000000000000000000000040000004000018000800060038000000000000000000000000000000000000000000800000082000000000008000000000000000000006800060142002c00000000000000000080000000000000000800010000000888800000000000000008008000000800000c6500d200988be00000000101111164950041043231038e0000000000000001080800000011114a00000000040092000000000010000641500ce0100400040000000000110000000010400c104dccccccdc0000000000998888888010000490cccccccc5c000004410402490010090082490e977647776ef00000008920020820000820860801920920333bb98bbbb98000000000000000804004024004000000000000000000000000900000000000000000000000000000004000000020000000104004800300002a0092cb2cccc4cdcccc00840000808888001888cc88c8888844454440c488080c00004c08801001815d00599dc888998019010989480999c859599808c80003e7e7fe751fdf400b
      ((0, Nat.shiftLeft 1 125) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x6aa32af4c2898cfc9800749cb89abe30a3224726000047dd9dc94006d9aa6c23283abd30a260ab24,
0x5dcfa5dc0093a4f0bf28002b58ec112b95b224904a5cf8727877e87066ac0882cb2f2700326c95b6,
0x330728906ea4a8c1a9fe6db2777535701cf5df15c5095ca1df870902b157c9c00c4b14c50005655d,
0x596440d61c9a9e4ca8001305c89b290015c3a479218e689a298620eafa4630a328e00a2d52549d9d,
0x91b2a001c27fdbe7f4e881f2a5732721a186d1d0c97270032991868745d289b2533dca6d9b0842bd,
0x918c28e1c32d60a49d9dcac00570e91e4864517789abec54c28e3142d7035070236c898eea570c0a,
0x644f97b167b707acb8005655d604f9604006e5af6b53ccb40089abe30a3201f2c00325749dd72e26,
0x6d9b08520e910e539b2e0cdd19eb2e0024626b12cb0cf72abd5d57001dcc73cf394615781816e57f,
0x2208559d8d945666382f32b00325cadd2861d0ca800c9dfa3a1fdcab29cbb25cadd2861d0c9c00,
0x24215871cfc9800ca72a6d9b0852446d32f89b2c1a32a001ca72d755c1cf3cf2bcbc007a5e67f72e,
0x8561c73f2700326c3f11c9df9801c27eb2eca95c5df15c530370f02c95b6851b4cbe261a0c28cabe,
0x89868cc400cae205c19d72a268d8c28e199cc0005a575165caaf6be2432f001cf20d359647bca800,
0x8819d49d4566638308bc8997072a20002597332f9eb32001f9801c326b2e913274133073d75cbdca,
0x220199b68e325775c37e4e83a60d6759949f2f00214cc4e8398864520e7f7320be5acbb27cbdcf,
0x24300c3e44c0b116c303573145df15cc0001a1d18997572b3400214861b674b25ccc006d1d0c9731,
0x7a2b100226cb04c91b350015c5df15c5303cbf02cbc007e600cbb274133073d7572a26afb2c30a32,
0xc3f11cbdb083a10910e639727cd5ca0a9755c2bd3cd8626a462beb1a3c9801a3cac4002540550eb1,
0x966890bd9b9ee2000300c0703619ca89abe30a3224730003256db303a2b16aa328dcbd69927ac400,
0x7282b2bea3a8c006d9b083a1091335729756197a26a207e5ff918e8395bf130af7f727459cc79895,
0x7eb34ac5ddcc30fc472f8833670df9918e8a8e2000186829ca8999d30a3849cb5cd800130ad89a10,
0xac5b6c95dda8ea300244af4354666a73eb10022f82ddf6769549dbf66638458662e644a2495a8c00,
0x4d516831c066d9d49d998e06630a26a25ca2562fca1dfcbc00130ad89a0e841ca0ace60a8af2b95b,
0x65631cbc005b6953a73600226af8c28c891cc0007282b8be9577e950030f57311398e95df15c51bf,
0x9953168f3800309c2b0a0002f07a47b2015cdc00cc1aaaf42a06a0ecd800cbf30cd9bf8319d49d99,
0x2e49801927b4db2b2c14ce00f916afcdf38002a7abb386d5ba51d1b5eda31cdce84f380016717454,
0x68e70002aeabc0fa38099c9af46d2b2c5601605d4d33a0022cb4c8ece400a1f280d4959e289a2e8f,
0x78f27b709078c00674632f6389caf6785e347dea79564abd9c02808a41e5001675edbacec009c134,
0x308b58e2f600327ce5e5002706d5af9964768c2f4c5e549db2b2c146812e385646722512645abddf,
0x2b09056f3d001ca0ac1a1757aaf5e3bd863af33cca1dfc9e2c23b3c0009501a8fcf00049de577f38,
0x5df11398e983b156c714c4dbf4d51673dc0cef3c89abe30a328e0b549f3dc9ddfca0952628fcbc00,
0x73dc09e1e31ef3e00226af8c28ca38cf4b5c9d1949d2577dc0ca0952628fcf0007772f6db36c3d5c,
0x9fec86bd2b6b6ae0569ea2dded0000cf9040d728701359fcd96bd1b4ad346b5a3ab2673633f00119,
0x23a4f8b02f78e591ee12001dfa1c1103f3faf340465cf70278ce07b45b38001040d48eca24e7001e,
0x73d6578c004117a23835515c093de30bc7b965e30019d18cbd848ae56f38c9e27410900d72bb19c0,
0xac1a176bd84a3c78ef64117a7948e0d5df51728701e30011973dc059678bd87b45af6001e34673e,
0xc9de30020f5719d6aa3749da67940091aa3cbf256db36c3d5c5df3bc44e63a60ec55b1c5313cf1ca,
0x6fa1200326881c27e5ff6f9fd3a20778c68745d221a26c95ca6d965795b083a109102aaf6b10d5e4,
0x6e4f0646a3001be7e1fc799df8243321a59795ccc91b083a7a9102aaf43556d7e588ed880007fe06,
0x21e41475ce79400cef19bd8f0c60ed6172600159577215695e5e0fb5e000a8d59575ba3d991bd800,
0xcc86965e5733246c30fc71695d644c471e7809a95f12c531fc81786e7166bd89c98efa8d9159dec,
0x6d72f000efc1a6cc15cfc09324048e8f32b001ec76e41a8c0046d1d39e200006874a26881facba00,
0xcad755c1cf730f394d91782a39da206bf2f0032f644efcae6c73e766bd4c524e7cac003daa359e20,
0x2682ac4b14af71fc81786e7166272fcef19c63363db26645855a4f3c90005d570618f3cd80072f29,
0x494728906e1c8003c1886d5ba46d2b739b3906cb68267845ea84400c91b0c3e0ec7244c44e6c7b35,
0xc3d5cc44e63a57783a5ac55b10bf14c4e5970c9a731695d67a165c48473b1e6268a69230a382d527,
0x6bd1d4d14c3fb2400242961af475e71f2dcc90007e9e9cba001cb241c8006aa328dcbd6992784400,
0x8e19e2f547ce000ca44ccef191eb18b4b38002577815b0d66a9d5cfcbc00c91e056e6c0d5cf4ca75,
0xbf3c001b083a4439b352682ac4b14af71f01f205e1b9c5989cbdaf881e7ce32439c7a4ae175819a,
0x4d2726bda300291a141c2c96223a3caf19d2f63806ecb0533a151184c4fe68d4c98db568c009ea7d,
0x46d2b3f54c54c4d4556498c009ca7f782630002b1e41acec5d68dc45948e8f19d18ebc08ea716013,
0x3690151c720016499d9a99c003080c1129c98c0098e26069a3af5a3000c28e0b549d9d4054198daf,
0xc531370c9a936567307b70132cf1a39b1e02a6586bd1b4adadab9e2490fd532638e26736115ab153,
0x655998c5e50020d7f9da68c006d9e58470fc7311c78726f9f87f1e677e09ce15c398e95de0ec55b1,
0xce0005b663797115df14c56720020d7e9e9cba0068ce998c006f9f87f1e677e0968ce98340067527,
0x7803b5a69073cb94c9431c6247a1430029601aa7b180fa381c02653ce80098ce68399d1163849d99,
0x89a0e8424472c2b0aa2dcdabd7100750c482be25a3b3a2e4714bde8a85cd0ee5150c00a75da73651,
0xb499e2fa171980039c7a85d605eda45ec005917f3baa1001fa7a72e803387ed9d49d998e06630845,
0x7e1e6827387ed9d79527c45998e312198c21162683b1f911cb0ab20af57801f2f6bea1881e75ed34,
0x8653367466001f28a99d1c800ccf3178df1806121cb25749c319b0f795fb98c660031cc7a7250dbe,
0x825c00ae47a45af6851b4ad250f1bb5e5570020e912511d5e0af5699a9570d543000661c9b685331,
0xc57166e7175e5570021947133769cd715a28a54b965cf0bc8450db05df156c7146fdf890a85799fa,
0x77dcc702094c8e621b3caf8bc0698d9b05978c00330cf8a57b0015f58e33c455770f12c531fc8178,
0x83abc03880a9ed20007b36624966a72100e8392537a720017b5c43926b03911be3adf87f24d959e6,
0x1ad67ce8006c00e632a7780449092c734d08febc2c023a1733001e38651c65e727e1bec0d7133075,
0x89a290a224a9c260669104e42921cd8ff3e5655d6d47c8833e001afce96410d344a0b6cf8008807c,
0x8258fcf89a70e44936566c00e731c06320f11197cf2a70aa290a157002194714b65dc0cce0e8402a,
0xb48006c0106324679033916d2001f18061255f00c05aa8ca37af5a649ed25cf033adbe7e1fc799df,
0xb4b27306260aa0e6c044632d2001dfb4a260aa0e6c01a6324679033916d2000c1465cfb4a109a9e4,
0xa9c0ed00000cc869651c1ef3f0001a04226cf80058d73c03016aa32c0cebaf5c27e5ff6f9fd3a18f,
0xd07421e41a57ebd6ab4300226af8108cb3dd08008651c4ccd9d0233c45776ff15c5341001aa65e32,
0x3a1fa81dc27ff3f91b4383a10910e62b91c4cd5bac47b366240d6371d6593795f2112569b43001b0,
0x5a459af5aa8cf115ddc3c5714ca80083a4444b2a5d5ca1d229af5aa01d5f8cebe74a194cda2d1000,
0x8e31402895a3e8c2606e32a2449c2937287aac11cde45cdc00d0df9801c27ea02d11b0d0504ca975,
0x81e78709df701f91ef3f47246398e983b28459b0cddaa8cabdcfb280015f8cf115ddcb89a29c5410,
0xd0400c03016aa37c0ebd6997149ccc5ee1965f40af080cdc00709be7ff2a001fdcab27465e973dfa,
0x749c3899f9afa463a0e604232cc8900bf27969e6cc8008651c4cda28a5bf715f872a85cb9702ca2c,
0x495b267ecbd1000399f9269711d6bd6a8078cdd272ebed0c006c33757e33c4577c5714c0f02d05cb,
0xc7957b4b28ca9facca0e913438651c4cce2890ded1300c05aac0ebd5c47555c0057e331d5cd96484,
0x20e91343cdc008651c65e729c8007e2006fa07cc800c0f37839711d728001fd806073a2070031c,
0x5acec0e95655c002683970e44b35b065e0f9c800ca3329cb37cfb43709f1805e378c007e646cff43,
0x78d73b4b033adf180612cc9e66f9fc8258f77e728651c65ecdcce0e0aa290a224a9c26a481395daf,
0x65da2735bf716bc96642a1431026a76d8006da146d157c3f006e3016aa328debd699a749d3c6d5a9,
0x6fdd02463783195689279c800851d06d9c3749cb7fe29af9be6fc918de0c655a249de30021947133,
0x805c2729fa5d48320c0058d73c0301c0ceb78e727ca2a68997352bc78c0070dd272dff86229af9be,
0x9642f35525684de83a91968aa0adf920dda9c9c27c60979880001fa61180cb8417c62c72a72001fd,
0x20dfa828f87597520000709f18060d20c007ca2a689978a635af1953508085224a9dd0471b6735c5,
0x799e9801a33a5b6001f198c8300080749cb862268a6be740918ca37229276897baf48283810919c3,
0x5e315c5b17581793ca63001f9918e8370102b6328e17702b15a9714c0f02224904b20d00083775f3,
0x7f6014d6ac3a1cf70018d0a4fb3c2f09dc759489bb1dfa1e450460d001fa81a0d83400c5312c7f20,
0x70e1889a297e5ffafa46740e63a60e6fc108e1fe4580a689a149e92a319f37095a960dcc9be74c23,
0x20943cfc109b082000820860e9b01020800ab2ae092ce0941591e72001d072214b30d435000749cb,
0x6fdf87fe42a14d989009209fa80b2ed05f11980074dc27c60152de6781c08264c0adcfa467202238,
0x86328e2c822c0d4b29b2c0800006655df68a1e32030fc7311c7a63835f28aa2b68a293511c735c5,
0x803026fc2b47117721a1b3a9171175a7d70731e8890e23920e168aa29aaea9812052539603396652,
0xbc1a050c00084878e0089081c1f2cc475b550c006c5ad6bd2b3500068495a2882001fac0f2e7a5f8,
0x6d47c46d57001c172256b38980919f20917495c5364e0a16ac91cd45655d6dd43861b546d2b79e17,
0x55c218e01d022429201c352d05655d6ddb51f11b50c00862db73c078c8109b1e090a4835159575b7,
0x6b57d6ddb54ade3001675f4f25f4005655d6d47c881570005a2a9434714b714d9891c0a468595a72,
0x958078c81f8357d78db76d6724acab6cd25b299f834005655d6ddb58812b79db385ed5b29a083400,
0x835c5a47370019d4c0de66e23ccc001d45a83b2800007b6c33965cc5f27a0d717001c07054bb5400,
0xcbb417c60d001d3cddc2cdc0038830bd73f0020184ad56fa5601e3207ef5688e226229890820ad17,
0x854c124232cdc0083a100ca1887adbcce3398f3f890de45d30715bf7fda28a42ba460d707377ea02,
0x47117721a129acfa46ae78d59575b76d51b4acc579ef0d0c007eb03cbb027c5ca5d57074618b6dcf,
0x7f601705c890dd10cc218e2cfb201d67f4477e2ebf8b450c00a1e4503744001ff709f18054350c00,
0x8ae3398da28a4807c5ca7457583400835b01c9f28aa2b8ce63688aa8a42bcddd350dbf6f91cd0e18,
0x52915d4127325350c00cfcde893450022a8ada28a480200001cb33839b0d0c000ca0e6c0727ca2a,
0x8a7378340050df8cca078361ed0e3398dbf47117721a1b3f45839b029a2a201a22aa297c6ae0adca,
0x799e6001facb9f1835b083b465d5ca8a5a24c1a137a24a4823d1c00744818621573f460022a8ada2,
0x32e7c7277451287d12001437e600799c27eb2ed1e1e7457587cf550c00d0f4798f47001f180609,
0xce59731755a4f57821f448007eb487c601cbf2f001d1ca9fdd1de4c9e1f0d4ef597480015bac747,
0x7462a5d5a28a5ca20000201b06ba5778169971cf200007ca19879b083a106ba4495f2f44a00cca07,
0x835f1c9db083890b47378a5a24c1a137a24a4823200007e20081dbf471c1201f1c9ce52420eb6db0,
0x8aa2b8b9a22aa2930638ab8b4052467441dbfad100210913472b8359197c746d1001fac0f022032e,
0x29a2a688aa8a6ae0ac14a2e462543393b2f001f1c9dc2ca9f97fdfd6fce847117722cf67ed16c0a6,
0xcbb2f80612826d56f9fc959dfc5c80001c2ca9f97fdfd6fddf47117721a1b3f2f843477932f001b0,
0xb6594480083a1038a24a9cde2ad2538800c3f1c59b115631eca143852bd44b438ce632033274ed1,
0xa9c2db44006a8361c9f695ad58240083a441d436af54300328af5aa8a9a265e35af195388aaa9c31,
0x65a56256862e40cabaa93532f6e1a762d3e6d5084ad932fb3700159575b51f0874772f001a265ebc,
0xc80006e1a762d3e6d5081912b558cd26d72d0c000ce597318a9e9e011258b45338a9308d94d705a1,
0x3748291cd4d0f1c5655dc79786d720d247c79e53b99e06f49b6494e3fb4a0011d46c9bd2400c7f20,
0x3b3e65737d29a265ed1af2a796431cdc004ce2a4c236536f5705a86859695895a180cabaa9a9834,
0x9183374645629e4d2800689978a6bc0ae8708259916d103f4a001f180612799be7f1df826328debd,
0x8e2bc729952d22c1898abf8ac07646448008cabdcfa467458a1105989f4b001dfd2a2a6aa32af73e,
0xc9ddf79245cdc001ca2850c004496a3ad43cddc2ca9f97f74ac9f4b6a8728aa2b8b9a265e298d4c1,
0x197d00e40c525af19608ea9a4416d3000965cc629909e859d280070b2a7e6467f4337458a64059,
0x62d3ebad08191526499314062642e60031c5655dc79786d720d247c79e53b99e06f49b6494e3f9bd,
0x849e66f9fc77f4a0bc33b942bd31334c236536f56a2d50c4208965691ea72e40cab8d46f5b869f43,
0x96089140a7b36b46a00bbeeb4002017982a8a6e50a2240cc2696692731c4642eb0000ecfb377c601,
0x7f42a89a29b9428891d1378266299045d30a4a8c2b9e46fd97c9e3fa9cc132c940740f04e25486e1,
0x50daa8ca37af595ad1b083aeb709f90aa290a2243793065ce244800b9a0e84244cceeb70b2a7e5ff,
0x87c3377de4916b400112c0d6a5db28af5aa8a9978d595388aaa9ce44959629aa944800cc9125d8eb,
0x7291328164c2ae2f4cc352bccbdb869d8b6d52b4a1982f9933b16e9b87cb980070b2a745f97f58a,
0xbec00ca0758396a03b3ec0f323aeb47c60179a806f9e07f03390a589d1df7306a9ea81a14441e096,
0x8debdb9976c0f04cc8ebbef066c20e842ebca9d17f61f79112002b47c60179aeb839be7f033d29df,
0xd3400ca9ca6418d73c654674c001b08383287af565ce2bec007e5e670ae600214449f28661e6aa32,
0x4c9c7b3ec26a13c55daf17d67161344a0c731c006dd1b1f05f5905f001b869da94f13c0001302685,
0x9b4b2789e0a72580434e0020e0cb338633fb96f50a997a9ebcd32016fb4d90a577318a641c415e85,
0x4ca6d2c9e2a734f002e5bd42bd0197390d9af12547023659a8a1691aa40c05a23b08dd0564770132,
0x56ae3532f6e1a762db56dd2bd4000d0197390d9af12547023659a8a1691aa6c2032230941591dc0,
0xa4415abaa935352565b56ddb34af53001b869d924f908d480088ea6033510018a641e07124292291,
0x2756e7ac00c71595771e5e1b717db321f206f156751eb8e9d40035073dcc9f6422f1e0c2309635c4,
0x4c236536f26a196706c2d44dd91f53b164c7319071285a4415ab8d4751b869d8b4f9b74212e55887,
0x7327d908bc32de063708c27540018a641e071242a169105aae351d46e1a762db76d52bd3c00d3d33,
0x4942365a91aa4167ac004cd308d94dbcae36a1967075137647d52bb931cc640cb71e7dd5400d3dcf,
0xd3a18b96f5d30bdd5800085d18999072b4e001f180612cb9be7f34e0c8218982b7af55d0197392bc,
0x52ddd6000a075025b570033ea01e090a589d1cc36590d3c59b852c09050ab1eb000c7039eb31c00,
0xd5dcf73132909e0a03587118d2f27d381259e4dd890d97ac00a1691d62ae0301588e6d0975800008,
0x1f4fb4e87d0031fc83215b16f60cfb5b0007324c909c0b54967823f5068018758635c4d64007aec2,
0x1f1ea41efa88aaa672255b31d1f44a5a1611804611800158513c53b1280012846480460015a57888,
0x64281781c471c383909690a85a4532ab24806cd4056dd750506e1a74915262cec421b75b9234b887,
0x90e4c7319071285a4415ab8d4751b869d8b4f9b74212e558872756e128002f5ebaeec5b402ed658a,
0xa001ab085671023890dd9f4bc6370911800a17582cb091580062a81d5de0382c29235414400aeec5,
0x7c60184b2e6f9fc77cc78661e6a0320843383a260382b119308d94dbcae37044a145cc73e4278308,
0x7206f8da7d9b4bd2f30b8ff0c71285a4408056ae144005d943c0f046aa328df323ac1f69ae6bef56,
0x25a4292056352ae031e2a429c4bcb214400cbdb869d8b6ddb54ac56001cc73e424c9e0c228006ac2,
0x7127dc30bcc2f0a1f4007824215ad14cd308d9a170691921c43529fab9e218000865a81458aa05e0,
0x18ac21cc931c04c94b1f49649488000511818ac21cf4c94b1f5174c0d9d00510019668751a44dd,
0x6cd2b4b9bc3c55d5b89d2740021c7c4e4f1000ec2755627400222d178242220004ce366a1c8aecc7,
0x865a8aedc88fcfb93096496793206aa4451001cc06e81a14963906a90eac3509d5658b6e0fb001b7,
0x390d990a934940829aae144005ab04826328dc1f038218982b144728ac51001a6146d00b8c72f488,
0x29996aa488001f18061279b2e0c8337e9be7f1df145b01c9f28aa2b65e352a8218ca38a9d95b4609,
0x470009168704507000337441d628c877de4914fb00227bf8b4320006c1f28a9978d4aaa9d9539125,
0x8a9f68ad9768a358a5bfaf1957282b4711707e328e1c10d8fb86246d164f0bd0777e278b04b1898a,
0xb0ab9d441a3764b93f44255dfa3e89bfc34032a94700065da2af1230021ebd59768abc480001c9f2,
0x8263207c51001c2ca9ff7f51c6aa328dc1f039a6482b40c833744218982b48d334c236721c16a196,
0x21e4833fd162407e324c14465e357a1957e8e26f96a82488000885ab03cc8ebb991c804516f920,
0x7e3245d306a9978d5f6654e25ab036fdff708880003274600b9b0361d1c001f1804880ca0079888,
0x3ad6a38832802e6799fa744f55d4460021ed153065ce28d59538800c0ceb3ac002211c87920d1733,
0x388006559fae888001d177451ccae639a0e6c3257d880001fa5d4f51440020300c05121185183888,
0x8511649e59685dc732a0cf1003880068c0401000689f7759da45996684a6a82a64008849cdd7727d,
0x7488bc927189dc4c80400332b99be7f32e1e433398e989a2977c04688e27dc1d8c638759da65421,
0x80404838e6801e6010006c0e27eb051472e3d5e980306731701e4333a6268a6593b404086387d9a2,
0xafb306c0918ca377dabd07c8a20dd648d2549d96685dcd46a0375e84027d3d400801e638800201f1,
0x3ad6a5db28010f5775126a9b083abd39a00b99fa1472ed1804003257d912001f1804e21e4e63a60e,
0x919cb70dc2af9876108973c654a539000e61d600b9abd7eb03cb987d1875001aa24512af9cb3d400,
0x7069293c23890dd4e400860f58ca371d60e4e56ac0f32b99c21e626918101d400ca1b02b445af512,
0x685c1d468c3749593d3b001126fd166868c2564e77e2e870c14e8008ca386a836075122212549da1,
0x4e4c24e9520016ac0f32b99c2caab47fc79398e90ce268a5fd68939308214e9aa8dd958d92549d96,
0x654888c41d5780049527684a672292abacfb0c12960d4cbf106ada9c491b5ad6e1f15a001bf7f9a2,
0xaf491549617ce0577d52001a25792549d5a685c803a38a4ac80746a04ef29601c102a2a6cc358400,
0x2d22e1025804813ab939001df915e45a26d91dc05a0001000da51680020c7cdbf77e055840085259,
0x332b99c2ca9ff398e90cdfd3a15208638075616895e4e52549d96684a672292a9acfb20dd5a2fe,
0x852bd2455a4e400d3412ab9390007574552ccae61e4e689a298393bca1b02b5124e4750030361d52,
0x5a92549f282b596684a672292a9acf715c4376a0969e87e9de6fa8666e934e642072f20763803821,
0x4ed595af10c4875001b76cdb54ad3b001396a9b08ca375a821699c3af6365ed390011220dc36895e,
0x8a60e4e6183d6be8ca3722839038104956a29b286c2aeaf51207c83689a149ef2a49c8b3c12960d4,
0x4e4008a11270dff919bf7f9167959b88dc13764f0d8958ca89040f5000757c601848e21e4e63a626,
0x9b190cf0595a00065f40b183107c2d9655a001c291b3e04226af74c844bd2e6238da89375c12564f,
0x71291a1408ab80c05625b781e5bc0062990781c490a852c01bb8450ab80c78a9c5b800af64d069cc,
0x22ae670009fd6f9e4d960ee1ba861635c4a468505408ab96f00024ab00804a8560c000be7d1958d,
0x732427816f6a09379a91a159c022c2ab8165bc007118d2c861a22e103012ab9e600358a46859d815,
0x8fd32569685bd8a642815b9e07102f0424296291a167d06c59b8450ab80c05625b081e6a2de3d400,
0xaede667139002183d5aa6c2328dc0e699254e5f18072e6fa127f1c30e49a77e36afa56504bd0adc0,
0xb7ab503676151b76d52b46cfd2c55353164454540015959c54175184c43c36964150005be1b6a093,
0x2f63f152bdd28390002107e265b82b732427813965997d02cdaa6bc6a13c0322508e90a459c022e2,
0x42148a1aa6c2bdcdc54001f18072e6fa127f1c30e49a77d12959aa6c2328ddc0039a64c9258d941,
0x838f50cc3970b2a745ff7f59072a26152328e1aa0da2844961794b57052593d9b88cdd01000d38c2,
0x965167f9a26859f49ef2a4a8c7049593cdd8902dcca075d5c40e400c0301010755db03ccae6398e9,
0x2d720ccae670b2a7fd783a5fd6c57d495616d4a666e254adadabaaf03c39001c37e5ff398e90cdbf,
0x61cb5ccae670b2a7fce97f525584a6689a149e92722cfb20409601304aae1d400852cb0e663c4987,
0x29ba88c34e4004ad1b1ade75821766931001c13764f46000ca9c45d5150033281d75710f500263,
0x7e9184d5277019f6664f92ecf4e53c6c5af4ad1b4c4b15903900159575b74c470385604b91f2c53c,
0xa48de3752b99e5a4c439001d1074391d5c37e5ff398e96fd167f9a268692a30953d423891157f4e8,
0xa49157f4e84e9fa0e4008ca380e618afa4601dc370a63c4a0a2d720689275e1226c57d66da188db5,
0xce238720b5b3ec849440299a19629204c12ab8750003930a6370df97fe463a4336fdd1085167f9a1,
0x1cb70ddd98d8774746cd6441d4006c0ad449cb89a291d5dd0e439001f1804e220e123a5c398cc2,
0x26a44d197587dca89a29688c28e2362d4de0031261f20747465e2445f5b9cb191728f95c1643d0de,
0x460130fc7166c4558c7b280e60e399f9802e6389facb8758cd12379041448086327d1804000de,
0x11800898c2442328e0b58d99d5ec39ccae670b2a919fd0ca143a244d2039001703bd69975d1cd439,
0xcba003fcdb6b9818d97da85afcb4423e6ac524e339d340e400ccae670b2a919fd744328526ac9de4,
0x4cdae9d4813950e7e632910072000077504ca439728467e9705d4ed746189764673c9a855299d712,
0x398008621eb6e46674aebd533d1d5b07e328e090665198d9dc398007e9705d4ed7461887adb73d9d,
0xcc3285259cbd7da85b58807c4100072880ccae670b2a0a9fd3a0e67443285165af644d1c352b846,
0xb6dcf676f54ce366b9998e27507ce51d1f9912bd01c3900332b99c24121e9199d046254c19b43800,
0xccae6ca82a899fd464c3402980e400c1b0720000c3d63c455c0e4e68990e7e8803bdd65a5d18621e,
0xc03013ac3900039c03016aa328dceb6996a5ce112f5a88d922721d6770b988e25b0b0c09b0a20305,
0xc1332b99c2ca9fd3a18f398ae6330640000918460ca440da32af4c18982a398000e5127747258d73,
0x1aa846328debd6a0bd6982a89a298d922720b932a25b0e86044c3224464f49432e98458005cf03,
0x2252646000ccae670b2a7f5180ca46ca472481aa8c81f460009111644872ca5cb8984630a320d518,
0x3983289e4472a26458368c8723091600118c0d52c15d18608073f09c2b0c72b30af872481aa8dc62,
0x8941f0c23895e9003d9902236ab1c8092cf43800c0301401185ab03ccae670b2a7f4e8631e42ba46,
0xab008a428d2d1c45c11800332b99c2ca904861fd918e82bb291ca1e43a266742a4cef54c3476b99b,
0x3a1fd4b0db461d10cc329e9180021e67533bd5306b99b6862595c0f081189667a731180001f0c238,
0x4d5d187adb674078c930bd6bd2e6251d0205c2593041ca41390021f61d9d4c19b68495a1935000e5,
0xa84f96453500075378de001187e600cb939d1a1f61d35675334c1ae66da192a8624d180021491327,
0x918decb9e9802073952c4d5755f18772a2670ebe30a38224b58ed39001cc94de09749ac49815f5b9,
0x94c39001d161dc37e4e53a0320ce7a46000463294e5d1378e53a0320ce7a378007e60037b2e37800,
0xa80750003945b0fc7163c455cc790e7e8de4487272f2946246cd5c31d64461f2e8008181e5d731e0,
0x8ddcb2f5a68d90e000320ce449649a7318737800449cb70e267ecc28e19d6652266da188e927a1c4,
0xa06ae0bde39ed5d5b0854295531800319bbb3d7fa8dc754cc6001595f5350013520516003306aa32,
0x8e0b58d9414959d108fd14e81ab82f78e7b5756c2150a554850002a0ae9131a3650525674423f453,
0x4d5b52164426987c4b205e2a16e4f964485001166dd755a5873d52b46de070c9c95dae31a26a48c2,
0x378008621e675334c2f56b99b89657081e05a5cc73e599d481318001d4de8610ec3f1cc455cc7b29,
0x5cf00c0703458001c8de318c6001585ab00c070342800319ae0c83395e59781cc5a4c6002194cd9d,
0xcacf95c14c188e7b19492393a000320ce594e4005d5693bd0e0010e6aa320cabd30a2633ccf00163,
0x73139862536d5cf78132c193a6dc814ad1b4b1493f4750024426b35c4b050a9cb60702af6a16e407,
0x36253180072e4176d4c5247a4056051d9e214007eb2e7a5f88110a458c61d485ca4cfc3f114d50e,
0x4052c524fd2140030a382d59a49e34405db5253a002a16e5e378617216268a4c28e34d66aaeba00b,
0x524fd4e8006e5e154e4176501001571f2a131800731cf90932782766b8c6575e785d3a898856ed27,
0x6768597cb3214004055d5b1e7c489c4f1276ed53905d9404002f59d8e2824c42fa16792cd3c0012c,
0x5415b0d485001b74ad1b31a427826c56dcf215329d9ae4e8d3405cb70e268a4c28cb4d23aa7b6423,
0xbc92b46d329b0d34e885000859109acd7120a9cbc82bd5e007a85b9881e7c90c6904ea39e4276de0,
0xd67a21400c3f1cc455c4d71e41329861b52151272dc389b357ecc28e24495a49675996dd3b701e0,
0x8ca372f5a648a362e5c8b08ca0aa86a49de712a033c002170033d1272e26cc0c28c8320cd39911cc,
0x89420a180f779244bcc6965b70c01f8c92b46ea701cfd23a56525c02140055cc6a8620318006a9a8,
0x6b927866d1261a22ac8249498000851c8de33f0f57135412186b9b587adb95d9d78130bd55b6859b,
0x8a5af0a0cc891334c14d8d8266a095105c8a4a86ae73a02d64ab9ad4ad282f8cf003067825790a49,
0x106c392242a9ccf731a76e27a4f8334219848194559b53443a9b8980003207d2040400852bd55c2a,
0x63c9826a497818cc1839002098ca3740614912bd0aa290a0cc4cd4d8a9a82f1a626236631c8b55e0,
0x852d21d4008da0f5ed23af41f1d40083a100e5f1804e284875cc9be7f32e77c8558d73c03013af04
]

private def ch_3_1 : List Nat := [
0x86383ecb4074cebfa8777c750024e77e1cd2c8e214006aa328dda61d5c372dff899be0420191821,
0x1d51270dcb7fe268a5be6fdfd8060c3a1a263d8c30c4b918337455e489a1a4a8c08c95a9041a9c85,
0x8a6466f9bf7f601830e86895e63d27489c16859629a4ba4823a9041a9c8faa8a7464c123a321d400,
0x19d79522721a129acfb22921025804813ab89800173458ebc1332b9875c19b02b51270dcb7fe26,
0x3440069dab6a52b33c0077de4914cc001b0168ad11638449cb89a292d4987ecebc0df382f32cb898,
0x75da51ae134dc0029eaa28e9a070d1949af02159ab1b508ac94f0006c5b7565250012b46d312c564,
0xa48c308ea415ea723c8e216ad4643233d254f24b90d376d531575641904d4d0850015959cf065137,
0x89a297ff3030a328e1be6fc33244362d41d7f601830e8744fb675e563122bc9c8705a16599b896c3,
0x2107e26bfdca2fe27214001d4985a90a3af32b98856aa328dcbd30a2669a3672c750011272dc3,
0x8dda82f5a68d92231dc8704b9896c2ae73e3281ea1895959be7f6013a1c263246331d121727d2c91,
0x962427327a0ce1e482d10802d8963649d22536a7031c16a034aba56350826f743208001c8de6aa32,
0x127488c7535a872095158b2ae4d4a200bab89800214af6d2cf9f18072e6fa127f18c63ddf78044,
0x7c72e6318f78242260980023683d2331c00b56489589848e196a1c8b0ab9cf83f9d132714b2a1498,
0x39a62081f4803331c987f6013a1c2ad18c63d233304449e156a1c8706c2ae73e0fe4b20800ca9be,
0x2600e07ed1a9e590c482002328e098ca9be82498001fd804e8709ca6318f3ec4b91898001aa8ca37,
0x7298f8b0b412c62bfa46074750032a6fa09244005a90a3af32b989120a2a7ca2b65da28d62948d95,
0x6c0728a9f28ad7345997688aa8d62948cebc1332b9ad1a9d95c18319641f8ca38245fd804e8331c2,
0x8209174ddd81839001f382f2e2440067527489c8684a6b3ec8a48409601304aae20800c03011d482,
0x894472fe104f44529a38abc3d114000e47558d5c116386c05a4487272cad89a292d4827edc37fdbf,
0x6a9a68dc5a000456c1aa846326b8bd30a36489c3704b9a264a2544500112245c37fd9d6f9227f59b,
0x7314b6403f71ede1d400116286c20e841007c6016fa127809a92445003091145a245996563111400,
0x6c1aa16a0e842321d709844bd6b92295cb9894477f72a781f111400401f18072e6f9e063e57909ae,
0x919ca472bd910262568c1d400ca9be7c656cb89563286a21e009a42af41c0caf51d4002030611543,
0x86260ac4ad434fb084a0008207f5620800852bdcdf3e2080083a101d5fd804e87098c11de42ba27,
0x704b988e251d40e209f18054dcb9be849fc6325677de025642922887301cbd6f20cc4aaf74a12800,
0x38827c601cb9be7f18c63ddf780449092c73190712852c8b04bedd78850ab875002112f5a88d922,
0x50daa16a328dc4a1d60e841007c601cb9be6318f7824295dcc641c4a14b24c9c70feb9b79a812800,
0x1d72a709007f4e8631e42ba463991c89e4472a260da3230836001f18072e6fa126309a782491d400,
0x2d41d3319d44a3048ae1bf9bf15cce66e25140c4a742208eac2080074618919cf2b1191d40083a10,
0xa14b001000ca9c27fdfd3a18c1d59072a268a4828a18f6aa3212c54918540033030a328e033ad1aa,
0xc0f04ccae61144a0d8547c601cb9be849fc631c3271df78112909aa16a3273236505902f5c463e3f,
0xa94080d800cc61679439001c3271128e54f69a358dc8e0d532959c00d800198040e5665db00c04eb,
0x8f5e06755b8f03523a564c9c00d800c00365a96d21a183a51e4b47b372420e5711a879a16be22a31,
0x128000964735015ab845001f18072e6fa127f1df0db0fc455c561773a7154794fc507b70e428cdf4,
0x13e682bab09488c2481eafc5a0011d47daf91c2f1c164126b0914371680052145238540019b032b6,
0xa602591daf05670abaca05066001b103b3e042260adca1e57aceeef1744a88e25151c073c45a445a,
0xa300609a4abbc150a4000adca0a85da1eb1bbc1107c6666eb6509dea3e8b018159288200223a25de,
0x1c1ad99564add9e26000ad94277a8fa2c060564a2540089a29af81189489a1d9b48429892b677a8f,
0xadca0a85d20a87bbcc32e89566e23a42897789891daf475e10f2e90a40009691a78239c2ac725b5,
0x2c29001c70f2260468709c1791c660002b17687044bf1999badab30164a6bc154769113c3c00029,
0xa1c2b066290a4000a48e0d08f9e28f07c66bbc2a89a29046250a22466eac09ab6ace920141292ac7,
0xa4007282a176fd9c0356be4a260000240f20882002297282ace6fd2540004c19a3882001df0a40f,
0x9a2409800cec292549889abe04625224902499b9e2b307ef10d28f0164a6be701356439e204454a,
0x840ae56c54701cf9a0291a87967e268a692af811209a1226b609acf71c15b824777c27a1c2900028,
0x16800c3f11571585dce921a18c551e4b646c53136fc7b37233449f48f7316c99d666318e23c16a0e,
0x222260740a9189a0016a5c4861e6269180a26000664b5899f41e5bf5d8860e61825400655a67d161,
0x4792d3705a8c6a5254986fd127d240268a68624602a260a814ac6bad31b226000219d1628a600079,
0x11832852440d6328debd0aa26304a60e6b46559d4b5223122566c980022e63da63a52d29800630e9,
0xad1bf674a62980044a3969a312d4aa0011e4d8c48945966ee448b4e8e0b52980083a10260ae79246,
0x7d23969a31664aa000e94792d16a3125495002262a8a6862460e7425a9366fca6001d11a16a62990,
0x330ad000955b58c1d4aa6fd1e4d8ac919d2ad19d299cb898c457a254899b2980029990728a600112,
0x788bd0008c24abf2300057810918b9001bf72e26479363a58c63c752b0448e246074b40ceb457afe,
0xa1c0c0deb6ab5962b40086246068ae2f6ec8703d07ea8bfc8f2f40077ccca1c1e2fc8cab596ad942,
0x6c8882e4005a8ad449f48e64069a318d59f039972e6260adca1e58c63c75111192f4333321c21625,
0x91adf74859640bd000ad2e5cb74a2686246740108e2164692a029bf65488a956d1f8ad001127d239,
0x65ab631c00042460cdd108614308866318f33044870c2002e4cdcc2001bf479363a58c63c752b044,
0x641d186246d333eb9029001b2ae824a94149183374486630cc1103dbc61c07cca0008f2fe25ab40c,
0xd800ccae60db2a709ff7f4e80a700260a62b5718a0bd7d239901958c6350399730a267298d31cca,
0x72e268a5d2862be12dd08591a4a9a2735c5654888c6358de531f8b424054a952c73c0830d75a3877,
0x31010224904b0e837c92956b029c98001c36fdff1f800c0301c0d6d60036cd0398607700171610b9,
0x262337487e8611a7409800334863318591a4a99d666318e00e1fa3d8f04a8945473d755a5ca89abe,
0xc551e4b54fc507ec0e337d23dc09998e19d0384a88e3c7a08e4bca600077c3f1157177c5714c0f02,
0xc0d6d600e921a187811e4b54f0e4dc5c5841e4b9898448e2be7348a94ea5028980030fc455c5dce9,
0xc0d6d600e921a187811e4b439371711e4b989abe7348a8c653a940a29800261f1804e27a4a6c0301,
0xc3f11571773a4868631553f14c0dc3c0a337d23dcc59d8f08e1512f73de822d69a99e229800c0301,
0xcc6164692a6747e666318f23d151cf5d56972abe240894b0e837cae29e552b4007c60138a067a4a6,
0xd051a809bf1dc000a5fa42898840a61df0fc455c5df15c5303c08ad8cdd21fa18469d00a400cd218,
0xcb82d8864c2b0596fe7478617bc1a02b40083a100c22429c6e7f692454a60013045cd06fe4c26000,
0x8638076d0b2498299b14ad1b2b69231567580b6191342f4001b9a1890302b5f8969bf3811e2b400,
0x622926e8ad552d6240ad00167580b6191342d80057e331ddc1741c88521890dd16bd755a66072a26,
0x299f48e59929800705c890e60b25af298ad29800ceed63c090621b76e954308006c52b46cb63c0c5,
0x449f48e4de6d214665b28e2d007cad000bd1c8de6d214861d15d56972a26086328e01db40634c0c2,
0x6c9a6b10bd0030fc455c5df15c5313c0f02299f138b2e7e0ad6fd1a479d08521838032968a600233,
0xca5a2f57131df28ad5e4a92d380ca000c2859334a9978d5a631c006a1c8aecc200072379a83812d,
0x50da8aedc786b2e800ca3280031e2a7c9a2398007c4e2cb8ca34000859334a9978d5953380085218,
0x3308fbfd00001b46cac439c007e90a29b00c07035b4ce328aa2e5712980074218341d15d5ca8a4e6,
0x89a456282b729e4a1e2711c47002148601f0cd00400008054d6f9fc2388f0e14f470007472a629fd,
0xbd6e59181fb933e0aa0e49c0068447bd6be9181f0ae87a44209164e2b835631361a847000337455e,
0x2a9a8656358de4065d3065aad39d6a4732a709fd3a0920dd0011d270cdd1d3a4e628353332711c00,
0x5c91c0033a590434d1461a4f059d1c000320860eb7c59400008dead0d43793e4e0c892001127d239,
0xb76ff4f428098a714292ab11c55da76e14062d3e3346463828003156bd1cc41a76e3135012810ccd,
0x320863293c354dc00b9259164cb83a44bfc260728ca689447000402f3b92590742e164cb83a10,
0x166440d6323058f6759b4709200247249a64def3b901d8e05932e10304a749889b35970a11c66c28,
0x83a386759b88e251641d664c32eec8bb6febc82709450a442308aac03c13abe522941ca6828002e4,
0x241994f59bc26252d0bbafd00000752ba10248000cdd1ad1906299672a268a4cc0a0e02483208500,
0xa0000a2e591a1e7299024b08472e4400280002a06a0e470004019db7f4c40000bd5278ca3834edf,
0x5193c0015e3ecfb0021431ce68a4728adca578218e0fb4000050da80a218aec3374590629c73321a,
0x4ad64a410d02d46ab8433440069db86ad405240049559575b54c541001af6c52b46da73156010d0d,
0x2b72a9189c448ca38240fb344728acd1001a8ae6cdd103f2383749aad0f5a652525505af4c4d1,
0x613cb3cfb0001d8e0c103a27b45ca8aac36a0fb00032838ac92cd189a2908632688908aac36a0d1,
0x92c900d64e0dead656f33ee260adcaa46271123806e9066e2b6a149ae6cdcbc3f02c8e352ee49aae,
0x684cc400d1964fb83a10910ae0d6328de4baf4a70aa268a4c168a278a8cb6a126b0c89344002b34b,
0x9641a0020e842442b8358ca3762b08ac5cf0aa268a6be30489c270b49b0c32cfb00033746b462996,
0x2d2ac8ad3c525413ec003ef422b01a7298ac22cfc31cf67c240530abcf0b189261863803aac0c42d,
0x17534068004c52b5910d10d4610c005655d6ddb54c500000ac6318ac20e073cd3c2a4793d26c2c30,
0x67c24052a53ee0e8424a0c0ae03625ab18ac228766dcf34ddfc2d26bb8b48ad49401af10db759c58,
0x32a709ff7f5bf3a11e45d360a1c83461891a1e481a10681f8ca3824035af82b7291ca470cb3ec8,
0xa1e095e420341ca39c4a643f0f532ab0410a0006318a381cf732474ca420346260c09a3a9971028,
0x655e277aaa10e2a68899a2843001a8526b940125035af4ad1ba653a0fc430020e840300aacfb2024,
0xc20e073dcc4ca7d908620c02ac270bb3f0c60dc4026850a000782489081ca15c471517659a1ab69f,
0xa4685024082caaec2415b7ecf07d83bd4e40c0007212007e328e03501d4f4b2be0e02b0a0436318a,
0x8def50399565ea74b4e43ec0053ce091e7d0a8307105818af567597392dfa9c0e34400c258d16000,
0xa9c82434008c6386541f4b6f565ce4af2a7208fb000fb53cd18e01f03af565ce4a9cd10003534e32,
0x73132908d183a100a8fb434358ca372f1951612d710e00c2470c00053e750c1c416062bd597392bc,
0x8d6c6af19501e324b4d14c9c7ae6c20fc2a8398f038e4a9c28000572caa763ce4344006318ac21cf,
0xc00073190712850701bbd6f365e35654300002850ee56a02b0c1e0922427319071285072f567597,
0xc71595e31e6d5b3c812b26d0b530c900030909e062b0873d329f4358c80e2f05871291a1416022ae,
0x163080c00071291a1416ab8d4325e0166424b01c142f5b759d32400629cf4ca7d3254465aa965f52,
0x62b0873f0a4cb0b188c900143b96e4bac2bd282f91c308c6386540ebccc9641cf731329f6422f1e0,
0x6a2b93ecd10fcbccf157526bd0ab438a50b000d163c783440066cbb894fb0029fa65e2036aa34400,
0xbcc2c42e328e03501d2c9eabe0802ba7e99789de0f6ae1054d265a2a290b0000eb46a7ab22a534d4,
0xa141c90a5902431a9d974c1a1a46920ac300030c325e0922427301c0b6857151e45c38659a1ab595,
0x28542c310c400b92eb43400481a10713090a5965c090c6a70c400a46920ad0b000307212042dc4,
0x6bdad4ad28ce8be5914c0014d4bda2265dea2946000d1ae5a81ca2a63ed11e00fa653c000fb344d1,
0x106a7b46ac8a83a8ca380d43d4b0280014c69db85253e502bd2f9080aa2955abe3343a5c83a00157,
0x8a5a20c000878280c20e8410d721200c5c47170c4791732438659a1782ad922426542dbcc2c4f146,
0x8de48af5954b4380c0314c22a659a16a10bae5c434430002d168a2903a0e0a831000442f20e5342a,
0x1308a94d659a16a10bae5c547838ab4d165456104d4182ae0ade2a8031002597318a9e9e00d632,
0x9f47d8c8350e800782489083a4c031685c442c310019748da28d62907e328e1950ac354b4430e03a,
0x9f4e00c4000c032838316318ac21cf731329083a4c11765c6a366a7a14090c0006850b7151e38078,
0x3532f6e1ab62d546d52b46cfd180008dec215816352ae10c006318aa01cf0c4358cac2cf83a0014f,
0x6c52b46cb13f5936e111590600032f6e1ab62d546d52b46cfd1f40010c35a0d2c392241b94478aae,
0x392240fe991b80da7de2abcd41587d8dc560028542c6003a328e035a0d2c392242c06e45cb31f5af,
0x9d10b1a8c9000352a632b0843cf90b9d1c518000181c4715179d0560d632b0b3e15800a0d2c0c478,
0xc4e00fcc91f4d46bdb14ad1b3f554541b844d649f99a8e02103aae28c0ba703000232b080ecf843,
0x59060000a302c168969c2ec21b7c56001c80c1f2875a80ca0eae43a78248909cca045653460a0d2c,
0xd5c2b28c00a0d2c0c5c7ae43f1586003843ab87d350a3002328e07d6bdb14ad1b2c4fd551506e113,
0x8ca370840e2f22669b091602bd61c40e80078248909cc642817128542ca30d4598ca37b082103a26,
0x2c75528ec228c0039197a9cb100130bc996d4ca30021d0ca0e28d8c62b08a003a73dcc4c83190835,
0x6c54dab92b46cb24e85610c008dc43d40430018c629cf4c8310d4d38ca370840e899a60ad2d38247,
0x10e328e03501c1b53d2cb34602c19763ef2664430002103a260ac430d40753d2cb36bf1f597351af,
0x501b70c0000a0330c1436a03a10e0e0c90d0a00010f4ab90430003228de092242731907128542c1c,
0xa1499711c545da1a7e8a7781a00143641a8712bba150b0541cb401b8c6386980eab8d4751b869d8b,
0xc11c1069f18072e849be7f25677c288521890e4c0ca0e73030720c739a298a9f2b32ce0ad9f0712d,
0x32a6f9fc7c5df0a24c909c15b4b102685a4dc50a0007341ca4d17a1499685c4a7e8a778280016a,
0x260a9686a742c3a6bd2b46cb63143a001595753121ce147de736ae70e800331df63245a1cb103c30,
0x8aeccb382b65d9f8d4218ca384b4cf494287f6013a1ca7443089e2c868b47013f90c904dce05b58c,
0x56ae35352495596e9b350056002c5aa4d30566b42e8605dc477a9f10c00720c739a29aec728a9f2,
0x5c5320c4e06766d4c19666e251580e03e329ac8e34ec51580010c8e8ca3707c212f1a6b429c77a86,
0x52431b352571d976354d2ca85181af6f159575381f07d0012b4c5649f99a1800093242705c07816d,
0x94159f6af700d495807afc1db11495655d6e8f128c006326b3800f8959b5c5c10e256ab43501da6,
0x104a928c7d0014d4c997702cd95807324000701bb40b60018d3ed9b666238940f28e86a61de28c00,
0xb74c5001b86ad38550fd76ded8e8cd00159575ba3c4c9002c5a9c2d28c0003a328e07d2da85710c9,
0x5ae56500ec26d5633c002392c33525324d46beae4ad1b054fd42d546e9bbb616779cc5592846919a,
0x705569589b1f40042dc4a7ccf77a86032ae350c9d48cf0029f779e2a1aae66cd45c4c9275c16e1a7,
0xbb5e2052ae1f4001f4a365d4d316328dc1f0862669ad00accf056ae350c9277106e1a75ad40c48ec,
0x654e726c00159cc735176587d90dc17016d5c5329a43166de02a65828c8e8ca37084bccfa2669a9c,
0x6cd40344006e1a7649403b1b75accf00243941c17016d3809d7c61a744c50032e9b4cc781fd27400,
0x8ca3707c21b42c565d303453f4d8896febf5c4fb3b000110bc4f489afcba8940cab8d433d25565ba,
0x93ecd381972398c4f43f11238afcb43b0004fd366fd6d5c4b14c1963ed9b894c3232bfab48942000,
0x42136bf5bf061718b19d2fe254c19b060000d49093ecd381972398c4f43f2d2bf420003b1080d490,
0xafd130028ba3c1501aa943400a6a9802015ab908001f1ca9c2745ff7f61a3a1c7702273b00e8ca38,
0x658ec6359b88d0d77a98422318e04507ccf566d0495ba6cd403b000a250d8c821434008c63822421,
0xc50632e3b2016f9fc159df15800ca9c2745ff7f67777ccc71dc09158c9a01738030a1e4f4c00f,
0xab818002328dc2189abf728894f4bf0d18da3d9b77a98056ae350cf324ec00201849be7f1df1f47d,
0x332456301738030a1f4403ca33b0352389093d3dafdc144c1d2d1712dac466e9a525de3268b35015,
0x26d2d159cd45c1890dc17016d0c1f13407d06000ca9d17f669868cc0c0000632e1f72a709fd4d9df,
0xd53fa0ccd0c4c971cd4ab81578a9fa802b1f40090dc17016d5c4302f5f18049d6fa4296dcd15800,
0x5c9b4ca7d2387d001c7702560d53f33525324d46beae0550ba7c608e1de0328626c007825b70656,
0x78274cfaed052ae055e242e9f710d00018ca0031cf8bcbb414ab81503286a71de26c001f58c9ace0,
0x39cd00007d8c81f08626b402b0b8d063280cfaed052aeab015030e442e86a414d711de2ca981f400,
0xa150b02015ab87d001af6f1595756c6488725d4e47cfe25c000862626c9b001cd730a31f47d001a6,
0xc706349460c789725c001f64c909c1701e05b5714c8313809b8ca3823a35b1549c70634971e25c60,
0xd53fa0ccd38125180c96bc7d002569bdc126c0093242705c0780095b5714c831a14e023a35b1549,
0x51deab815032983340024035afe4f045c197897001f18072e6f9fc77c7d03a328e097734b6a149b,
0x7798da24b83b0000d0bfa3c5877b08c125ecfaed052ae0540ca6058001c17025e49b3e0d0bfbb68f,
0x8dead01805a3c580013f4f521301de636892e0fe001cd28d3625e328dc2189abf728891613d484c0,
0x3b27771dc093c588c8354fd366fe5e41ebf230898d6ad01805a3c580001f08626b16bf230583f889,
0x18c3813793c358ca3707ed00b8d1392ac350cf565256e9b3500cf001df332456301738287d100f,
0x71dc089c38630cf3800e8ca4f0d4180003f2b0a7112328e25e914900e2cdafc8e2d1212948baa838,
0xb501a00300c04ce11c1a7421486032838330e9436a2bb060563412d1f72a709d17fdfd3a05886a21,
0x1661a71c3fb201a001370d6268c9ca07c0eb42ae0b80c88eaca24940690ba60232f29e068001b816,
0x15b58965712852c8b68e12f039e2ab8380032a709d13a1ff6fd1e45d363824f0695b5896533044,
0xea3807c2103223896d0a402e6ceac59e61391a0534b2a71e277a6ba180d116c703400180b6a143a,
0x478e0034003791a57dcd71642a140911c00ab80d4cd1a4a8d935eac034007421493032735cc478e0,
0x680d001f1806d56f9fc77c0d861d04cd1a4a847364d7ab00d000330340e8e04774214930327343a,
0x8e12b4a0be5e5745c8f702000852180c81a000d46c52b0372a709ff7f5bf4691e741c18521821032,
0x6899f715c2b390bb542591c0d001af0360e069d0379334692a57dbf734d935dc511e42a16ac6b408,
0x2929b32b9818c3f11571585dcadc5714c4c08035d07064302000858de4cd1a4a95f6fcd97fe24,
0x2b71574f140e800378cec3f1c8cd5fc471e74e630a40006300c04eb5a9b47411206000560ad74018,
0x380c596e589f4a92c62a6a0c7340a35c48e8c99b08444cfa26a72ed78814ab8470030fc455c56177,
0x1ca287ca2b5786e001a8698e7160000c2014c9be11c47001128e5a8698e715800761da9a51e45de0,
0xa71dea1815ab8d41f7106e312608a600125565ba6cd401f40031ce6720781ca2a7cacc0a02800058,
0x10c9b0d63207ca6b400cab8d41f7106e312608430019666ca68c88e28c43909e010c0007c212f2d0,
0xfa1c2b0662906400805326f9da7f11777c2850d716a2bb10c0e2a6329ac3503e2526d9b0a000,
0xab44307c2189ad0a25ca77a98056ae3507dc41b8c498210c008ca38524b63269a351deaba8605443,
0x5c417a1f4443c4325e5e8ca370473e89abfbb5ca22414498cdab83493c150328f2529810c006599b,
0x761dc86b2e11c6e4b4e09f428ca9c27f67777d097364545c1910c728a22a7cad1060006a0c7aeca3,
0x300c04eb5a96d21a183a439479712e5dd76a010a0000a4188521806a0e0cc3ac03013ad6a5b456,
0x484bf58a98238454a5c010c007c601cb9be3f1fc909df7812c56c8e0d532959c00e8004ad4a6ec29,
0x49a4a7004700244c9c351140003b3e0422612a238947972a89bbc4377a273ccbfbc41f0825910c00,
0x129df7792123eb366e25046261e5ca4733bbbc3c0f000bc48facd9b894112fe2689dca1280023835,
0xd1299ce8f7006611eefb3d9f134004707689a2959270134470025711d29701cf92a6a0181fa3c05,
0x4a67873c4d0001f6dd6713526485c07784719817a1e8b04415a26b666c17002efb3d9f1980023c8e,
0x199c789eec442260505d4d11d2804fab90b0541700126bc5cf0f00077c190f1af0a41705c0091035,
0x8f03aca9c2450ff7f64610e0e840ae56c4d07c170f08e0d1299ce8f701cf12805929af0a5b759c47,
0x51cbe06000ccae606028c3f11571585dce921a18c551e4b714c4c7b74d127d2338f5b46c99d66638,
0x4a99d1f9998e1128f73b3c1886e8187c6017a4fc4912c7a1e222ea60600072b3489a18441b561429,
0x7d239665b28e2d007c08001c1772600e800c03013ad6d3e0515c4392aa18748ce32828002163791a,
0x8cd996ca38b401f05c00020177e90a0a30fc455c5dcf8c55755a451c531357f03c0818cc6140e912,
0xb42c90615f98d9f705f290dae0a0001c8636ba4370712c82f65e167581b91906953818001127d239,
0xc616410c00745755a5ca062260f00057d1698ce06fd1e0e8007c5d15d569869ca899dc71c218e01d,
0x5a4f57801889a509602b471cd0728eb211e2ec180007f18a245c0dd624f93d96711c00cdb3bc64f6,
0x9683a1c9ae6ca43b41c107c63c53124c3205e3166e4187610e5d569c9828001910f14d10dc811d75,
0x899241e9e8892f81cc0753a666744a0001f18c184c018001d8439755a72611c000a32e7e20081c1a,
0x625ad7b2f7062d0b302e6cd673d9755c1d18184a8e02103a26abaac1e80c894733014e0600007461,
0xc4b205e3166e44764443720187c5d10f175b41ca898210763806000cb9e98020706a0e9692538140,
0x2a2108a9f2495a2b3acc261a129291abdc5350125655d948fa4e07c8025a06818000726ba4370714,
0x1461f8347e70df9478e90a0007e2000e81a9682800017748284b41857d1698dc838078211c190dae,
0x90e06068333a20e100a8745dd7f6c89ad754545942d3f05850abc3c0011698dc190dae0a32e7c5d1,
0xf312c817810c477710e759dd4c9701883c00187645d13e4e2a84e911c003c8ee58043001c170df9,
0x439d6745707c60138932cb9da068629691eb40e06cea14ad2e38447001cb898218e01d2d6d0b252d,
0x11d87645d13e5d97c4e2a8564cb81a96a133812d12ad0b241f8e06c66ab80a0006cc2eae04a001dc,
0x7c601389e97a02b42e9f7103c00187645d13e5d93884a0683c001c80a03c1c9ae90dc1c4b205e043,
0xb41b34ad2e6f03c4c047745ca5d418001f138b2e068799697f38447001a166e23a1893c483c439d1,
0x7c6017803c001d173df180676780280021486018599356dc28449f48e6336b99d6663890c1f08626,
0x83a101d082b2eac0b0280000e166acb2c2c128000cce87f67a4548e3960e42c0e686ae508a511c00,
0x745ca5d42d000100461004400960285d5694397c0f1ca89a290844780255cb82fc9e5923aff0b44a,
0x449f48e63d6b99d67d998e1ac8f028ca5306859b88e25046260b5f1804e27a5e842c2ba7dc404400,
0x10de3644f9764fd592134919a8e1e888c0e032ae12800705bf9711e45c3c382529f0488959b0a000,
0x839b74ee5a4ad1b4e8d30a04a759da5c11e196383827c67599bc828001c31c8286b82800312c8178,
0x38a06cb9e97e0330a169438f561c3c42dc36fc7245d1e6b9a19521d380329f028001cf7313296539,
0x781f86fd1e12b293a5189627c1019d685226659fb1c4a0007245dae68654874e00ca7c128007c601,
0x840592b2cfb22580482203aac044003a1fd4550b12a1f675a14c122ca5c36659f92ec71004a0032e,
0x45c80a1d10b6295d569439877044a7e60070f2e1ca1f6b99d4c1a166e25a491508dc54d91e3ec48,
0x85564240f4c0b09c148013400c0dc1c0a47243278553b07e3837d994b2d72244a00232b681f0a000,
0xd1ab2128001ca1eb6dae676f50a04ac4b205e043135dc75a155c0903b702c1b051280061d9173cf9,
0xc270520050001876444d3e6be591ca3d17013400129cb775c3af987c4b205e0436444d3e5d9b69b7,
0x8549023adb498ff14400c4b205e0431350e73e15141263fedb24302c1480c1b093b44d0008e2f302,
0x2252c128002408eb6ebeca5ca962555c02f304612e19b5086100225a403b478482724518400439cf,
0x134007e600cb84a449f48e63d6b99d666318e23c13703c0851187278541f73ef55d72972a55af8df,
0xa965c0f451003299189c70d1e4b54f449f48f5996b238240e5839aeaf80e961caab83b5c00c30690,
0x8e63d674ff8f12c4988e134001ca1eb6dae676f54c0286859b2428642d2c24d157108936e3173d70,
0x201b1c16b2c089014000439dd73df48e63d675993fe388f12c4985014000c0f021444d439dd73df4,
0x42c20455c473dcc5c2591881f8e1262d0b0a404a0005061d913e5d9a85641e4e93d2be53f093960e,
0x676f54c1a166e2342de8710f54bd701884d0004a3a1fd8104dc4b205e0431421e676f54c1a166e25,
0x898507691e310e92a225841fb66cd467522abcb58e00c140006460a3e6a13a52d2d59fb1c500021e,
0x13729141c3449ae9603c5a67673c1100312c817810c50439871400073dcc94c3c9d9ae15440449cb,
0x7a5f870c3a6fd1791d1e6b8788a9f239224685e842e9f7104a00331599356d411129f1804e281b2e,
0x112f55c1a28a5ca134007e03a6fe5a91d17395ae6852c8ad0b22631710b45c04d001f1804e281b2e,
0x1340073c4d8032e854908cada0a065bd57068a297284d000e87f44dcba0d855ae240e58ca0e97028,
0xcba1f68a0d4c1ae68647a48dd890231400087adb1357572a2968a2a4c1ae68647a483a375f889023,
0x45a63741c1c0f021282d70c7e7e51e3a4110004d7442d8a50e141f88003a3a033968e50ca7a0b400,
0x4792d37018449b67699557a31862a5029d094d877302d001a66b2a506000c3f1cc471e060118cd5f,
0x4b14f3f04a000bc8ca4023a35655a668c500010e5484d001cf1893212800611703bc3a000793a626,
0x1284a00056328500004d7304a8601a9425a6b8e07ca2b4b55e1280073c4a4c9204e65a3811e4b450,
0x3960e68a5a2b0448e13094c3d6850b08c13ab0610004b2d23894cc178215144007c6013883ccb9e9,
0x955a12b0a18429195c8208eac144003a0db7f5cc146268adca6b8184b4e01872e78254184008562c,
0x30638128006ba553811e4b4d706065000ac2ba1019000730d6146268adca6b8188b12d688e01e130,
0x171121946100226af8c18c890144001404d129d18621e481cf1892618600cba15145fd190658acb4
]

private def ch_3_2 : List Nat := [
0xb400184e81e4e94514f0d851135d1184008032e1862612c65449dd0d84d74618145cf85461001cb,
0x2c8614b54f69a358dc8e1840016cbba38610019d68522665958c44a001714583a12861804e20f02d,
0x140726b9a8942bb7342588d179f19b140007230c7110b12a0a6b9a830a54ae5d00bc4d731cf94932,
0x8e1d22d01d1c86e4fed06a09018ecd4f48e184007c6013883ccb9e9185865d9c4cc61842c1a74a5a,
0x8605173e151a4003a1fd7110b12a0a6b8c2961d07804d885d114465001865d9ca89b318521808632,
0x1a44d0b40004700c0703c1480c182dc24aac28ed14061c330d72a2612c658032e1a552c3811001d1,
0x62a55791228a53769cc735520b4000b60045079898361515e8604d73c2d0032e35c18449dd72c36,
0x4c8fc2392c0e80098e336fc3600300c05e5339958d637c0f055c51665f060e82d804e20f07937226,
0x18400c0dbf273028f63c0e84d73d755a50e3d5c753d0b19ace09859838500021405c1fbd04d00054,
0x21894dcf0f132522766bd4a51d021a4008f63c1343a73c65001694383c646583c1af5814a51cbe,
0x10c617306ec0b05c183c962536bd398394a6c4500017518461001cc195da72e2664469084339646e,
0x6bce89546d00080c1b093b548514bc184007c60138a06cb9e97e2040d8de67599ca63814312c8178,
0x3fe3d8f1294988e1b400521452f17072a29af87132e2422490b3e3daf5c52060ea49b11b42552924,
0x1f8771b4003799d1fa3d8f0543fd294988e1b80098f123799d667298c638c817810c61c17021b5dd,
0xafa462249001d2c988e837e5529e10494296d5af56476002638cc7e1cc007461873c6dc0f021ba33,
0x644f059d606d54a51cbe11c00c0c7ec09128f63c1346e6b1c719876084478032ec9c591d20e11c00,
0x29e104952b46cd81400067c501b5755a50e72a268a5a24cc73667298c63811f1261f201a2185e043,
0x141485149032ed41400071c66140e84b0591d20e140008032e8c0571c4cbab12c870d737ea1955af,
0x1986d3a1e937cc3896309545729e10ab80c140007f54f711e031225a4a3009a0e15c0cab86d00089,
0x8a6be13050c0c7ec09128f46e1d85000314c4b205e316c9912735dd94c9e14302c14801870971cc1,
0xa9c8e1b400cd218141cf1846dc086ecd9ca8a6be225294989032ed414000c0f051b4005d56972a26,
0x4c9481c454b50cb1d20e8b40e059acab871002d31c6a703a0e8408120a511c400c9a2d1c4cb15ed4,
0x1c7031fb021947100314c4b36c81c45e10bc5871c0b05c1861c99cf861127487100065749d8861cf,
0x735da94c4c8991c199c74c9481b46d0007e2723d8f03a71c661d8591d20e1d0004b14f3f076001cc,
0x1b702c0f05c53121872071d7819b16c99128b5d27342683a53cf81100074c5312c8178c5b26449d2,
0x7e8118591a4a82dc3f1cc471e11d5f598de675998c638141f1804e281b2e7a6041c5755a4f50f10b,
0x32ae14000909cd1ec5e44a3d8f2a1a143a702486bc29cea0e6c4470015b5883c3b6425f87b0b400,
0x140000d43a959c01b400b4f4d08ea7184001d8509b04c2be10a42af03050000680ce909e8328380e,
0x472261c40090847735595763d8f16c1b7121d89c11c000f09e0ee85140611b63db51d29b04c47226,
0x195d81847e74a18c49cfc81320e9780d2d41c6766bc696e62dd3423a5aac35c34001531a4690004c,
0x7003a0e80010d4a6c5b7926da0d4610003b13a851400057d663799d666380b4470f09e0ec50a15cc,
0x4d4616d43a1d8e9270c683b12c817810db15283a00214bd01f184001855d5b07cc4b491fa568f63c,
0x6b2721a400731cf930650015b5943c7324211c003799d66638142427303a56d620b4ed5f03a00047,
0x8393703a2b9c9ac0340027809ab8740001cb281b8e069862db4ec07b6869000339e8320860e8ac0e,
0x7693352ed5a150b035a23662989256b39c70542511c651d2421ec1c4d6ca1a41b8e035b693b8601a,
0x42cdd890230e8007c9ae90e477402f382810d00067da2b381b002164692a0d19f0e96398e331cc6a,
0x90e470f1d03815b8791e1d939838d71a8358c80e42eacab8d914d300e80067c1bb3a2a4c1ae68647,
0x48690009fab1838e0d45756cd251179c69c5c07086db1a400b6af76dc690003a7c8346b1ae73248,
0x685171a87ba1535072cc6d45fb6b171a40042e8a711dea7c7300242931d04d5b51a517684a442eaf,
0x2ce851d00058e3357dc898dc170dd39583a4b4e01e2476b8a88422a7ca2b688e426629b38241a473,
0x45c9b0faae1dd5d5b312705d39224391c3c6d4e056d1ba0de70d63ebddd51dc0010dad50077001c5,
0x6a43b420e495c10b87d6e5406b6acab8e40303e8ca6645dda0b6830d42d001664d61d879b70c874,
0x108001099d7d02d6b2ae18d661d11e45cc08943e0b400cc4636cad018c004b4c089477cc46385218,
0x1ddc07703aa0d7f0d5e7bdc3a0026d4e8e00d57fbdde71dc0090dc07066997dcc18c003ed9967ec7,
0xf0ed9097c730630003a0f242921c070712c81786e5383c5cea86b2380359f43a000636d52b46dbb,
0x2da380383a0011e0e83a0019b6868642dde712a0a7c2b1dc00720428761e26db70c83a0e80056d62,
0x79ef83a9504b8fd1f400141cd9087b001664d4631ddf48761e0ca0e0e9c51428542e4217c536d6ae,
0x667205e1b90e1da736420f26934c31a0c310011e26d3801c7d0d4d356c380f2420e0004b27d3817f,
0x90b3bc643b27718a15741ad1b47ce10e0006b03acc4ad6ca1406a4383ad0495c07041f8ca384cb12,
0x42cb25883a26d9b3ee25122af05aed68217726c80382189aac1e8da5387b000070d47d0e8007347b,
0x588472c9c4a143800232bdc0e07de7abad0ac8536cd0b59dc61f400cef19c617479cd81aef78d285,
0x5e1b90e9380e800cc6148601a90e0e49433701c14cb14c4b205e3166e5406b4384e07b1dc9b1f43a,
0xd1c5142859081c0b40026c340d0005012b6f03a000350e9c077065a0c340d0009f4e0a0dd3c4b20,
0xa14406bc5f875a14899967ec70c4001c9ae0b5300c52d8e4385993518c778761e6dc320e9b3bc828,
0x59b29142580c400cc61405c170007ec4b205e031cc5d286031001664d5c8ca5cb1d0507169290a58,
0x6b1998e16618f299603c9d9c095a4391c650d42f9b27a9ac32838488940e032ae0d0000c5126b817,
0x195b50be6c21c21476591f038001ae6b2580f34d9daae7000c838654126c0e000449f48e63d05dae,
0x72e268a4c4894380ea1d97db71f1380e000674774883a000b58e03880d9fb1c409603c9d9c090e47,
0x5c007c60184b2e6f9fc77c0d1a42d0c51e3a49cc4b205e2a10d038cc5d28600d001664d72910dc8,
0x895048382d77e1f6759b488b567e38b3cc10380c89eae32dac8c031002879145b0b400cc41774a18,
0x992d3102d77e1f675a148826000b58e0218759fb3ec709a0e1000e05a58ab89e09800479363a4c4,
0x5a2389690b3cc309697a6a6d14834000e94120e03aae03225a40c40c400775c872e268a4317150b,
0xc4485fa45239dfbfc850725905c001383b42c340d000839040c87989a4430435588380000eab80c,
0x1759b29919d10cc26449f48e63d6b9ac6759967e389624b8f1c04643803aae032250d11e3a505,
0x915df0c614965b5cbc266c6584af3e6cecb09800214218990f72a270c400cbc436c538739e190426,
0xa33d0a0004653677031001f48e59d66e256659f8e04884026bd64607c2004259a401c0980074433,
0xc24370030001b5400604c4e0a844000214966f3cbdb310db150034002db87a466759b896f512210,
0x759d359627c48edc82719b5783804378666bdc35100009142d1202d0019d686f242c1f8e04010000,
0x74d6589ced43e259b43e382ae9980e8c835098001021d0d21066e2512034001b70c93b46c4087ddc,
0x89ced9c66d784e0bde660d4340011e45c26720310a1d10cc306d42d77c346b0428761f0ca0e771d6,
0xcbea16c47c46c34001c56fd0bc4b205e0431021d6dc3246c340d000675a14c0400021f771d646565,
0x81c54642d8e5cf77d998e21c07c28001d10cc300b5b577c347d19d1013042d9b8944e1a84884252,
0x1085f94a682b83400259b2f2f6cdb14ac420002007c1c96434000348621e674404c2f542d9b0a225,
0xbdc90be0ea41964bf318c68260019d1019967e384c10b66e2513a5895f3e042900d2f5744330c1b5,
0xa12d0d1f48761e721bf6ddd10cf14c4a640c32077db55e21f46c43c59dc759514656589ced9c5e1,
0x68629352ce42dca05012919d10cd65949378532f0480005c726b826cc6180c03305c0059935c6c26,
0xab80c0980057c3605c0005d638cd5f0da637211e0c5c174ce03a64745dae2a0a48422a8ae0cabda2,
0xa259b2c5e0aa0ea400e032ae0d0000ca0e03925ab829031b5a41590edaf96028002591145e03a90,
0xd135185b50d8216de260a5cb44834002da9672f10d4a6c60e840460e036001d23486889912135ac,
0x985e331dfa4245938190d6ae9a80c064000c8288380eab80ca403b17a529a0ae0a00067f2991833,
0xd80091dc04666d1902800210d1cae098000380cab80c001d10cdd21a22644a3d135ca6b1650a259,
0x380c896aea405e9642f19c280550b0d9126fddda540e0033b0d959575b51e86b47436001b16bc29,
0xa403b17826cec296d5596e5af0a02f1c252590af1255109800449bf7762fa55df120679142600026,
0xa1cba89dde509213fc0500314c4b205e1b917716c61741c02951d1d38e241ac2542c360000c49625,
0xa54060002895c3ba419b0140644a95774050033bc6436018006fc6e8f1c092806a3c05acc3723c8c,
0x1b3b054296d5af56405001b7565af6e45d51d1d2f9641ade742edc05490aba7328015001126fddd,
0x7f4e804a164692a05d9d664de8e03459819862462884c1c62619ad47282b0382683a102b8af56c05,
0x830448e1ca899992d01dbf80e0003986033748301c9ae03400859e501800c3f1cc471e0372a709ff,
0x89a2983246312256895e66d22048005d8eb705bfc111e0c480c1b091924692dd10cdae2a210640cc,
0x242830540047831049a8ae4bb894b745dcbca626b0e46242328dc2122a1d4899d048001c9cb77729,
0x4b4bb0b62577cb787d22771d640cb389d26a382b898212d23805c0072dddca626b0c95918218c832,
0x715bf42c4a874151c9fb77495034006a2b90561e744330c817698188dec01b2660d519a0ddc05400,
0x129cc03872879306a033ae6812de252ec0e003291fa586b9fb20c0e0032a709ff7f4e80340e72012,
0xb0e580f276701cf95a6c01e328dc2122a1d0e8150007245da8ae4b72ee2504800715da1407442e42,
0x547231dd00391e0480e001cbca5c3898193081574015001fb20c190003a6663165417001a86b8c2,
0x908a928c8e8c8211133e89a9cbb4a5052ae054000942742e86711dea7c15002589d83c0480072017,
0xa64170002b472ed05024abeae03232aac480d67d2f425a0d0b761c49a69910417002230549d9b67d,
0x21cf80c89aed050250011766c3e26c1789a29086328e03502a7dabeae2f427122837626915c41,
0x162148601a90ebb8392d0cdc0705320481505dda73642274bd096320999d66d300540099a830d426,
0x2a806035f180612cb9be7f1df0381570d760e5d286006000726a1ae0557670704923060f01500039,
0x7f1df036164692a339958d637271971d86d034006ba48701c1259327d23947876656358dc8e03400,
0x6caba0922630c4b8964b0321029c0c00061641cf05400729c789ade12c3f92c0e001f1806120f1be,
0x92c337474e851c033190b911911459038008591a4a8ce1f995061ac8d637900d765c5463dc003815,
0x19017000156fdc14793692caf840ac054007d23990056654188dcdc63c0e12c92899907281500246,
0xc180dca9c27fdfd3a00c6b81505df48e640159958d63765c0e49cae8434ecfae4030006fdc14da4b,
0x159a86b99f22195062c00b82c862460a06f0bd73964ebc101f63f064804b8985c038005c6283af04,
0x8e0910cdd2074b4578ccbf81a000e94792d16a3135c18a9561268170030405f0605400449f48e640,
0x915df89c258e0c10861c09400074c80940072ddd898175cd8fc11bf05706479366b8a88407530451,
0x3817326196292aa02c00916870801e000258624647014042c8abc0b8941e30e458b9df02c000cdd1,
0x2c4282ae4609420001d0356180c01f000a88401e77e278b06240c0b742148621a07e38700b44fd37,
0x78008aa2b7c9236881b65e29b392db042b7288d02c1f081d340d738b0b177cab0780b000155cce0,
0xaa1490790b14c1645d30b3ce427c24ab0160004e08c13ab0220bacfbcc2a50525181b96d53859c4f,
0xaa0e07813001dc74d09759195cce00a26d91a58432100cccc89c448ca38242c3b348e49a2c0f6af,
0x89c44839010a845b081e002328e090b0ecd7288e65e2749a2c4c03d6850b08c13ab0220babab3d49,
0x12d058155cce00a24791a5870033745199b4cc87c1307a26b0cc1084908def32241dbe413001ca,
0x3af041722663f0612c0b001bf7757305c0e0000e7201a02da86b8c27401369818b006c5cceb0540b,
0x4692a339958d63765c6d1d89c3a57303800ca9c27fdfd3a00b8591a4a8ce2200e448183702e5ce46,
0x13449c372e265cc19578e9656358debe4787601c8e95932700070001837173c100dc181300216,
0xc18730f1a190917b4413024005ccb104e930700990809001c527e859081c04c0001d2d270e95cc07,
0xb3c14002afab80f1069903c0042e856841c4c12304c00c100dc180d0022a7c9a248e290ac09c1099,
0xa9ce408d2242c53024008cac2cf81000013711c503d17789a1a7c0f000148980a042380280047014,
0x12d8e5c8025a86b8c27400d5cce01e247700129b5320f24295c0a03e1d878329f4a9ab81023ac1,
0x29c8155127d00d060885cc2c1be4291c3c7026d0040002a2a7c81b028006a00d061a65cc6cb000a,
0x7bdf07a40100001009ee7d722c8c0402011ccae601700c04060300b7c60184b2e6f9fc77c0e01c09,
0x27bb2300403
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1221 77 0xc00000000000378000000000b6ff00000000017ffe000080080080100000002490400000c00446000c2644088000080800004444604044c44844c400c00005883c8c97283e20000000000000000000000000000000000440000000000220020200000000000000004020000002000001a000c00070038000200000200000000000200000000000001008881000800108000000000000080880100010000100106a000601c2102c00030400010000010000400000000001400884000844044804c10000900004044444018010954880448c6508f210d98be00000004101311364b50001041032028e0000000000000001080810082091995e00000000840892000208208818998e69d008a01026008c0000208009455554440010430c92ccdcddcccc0820820821999999998000002080189999988804044401049049203043ac9249228367eff7eff088808081648659608208249260140058203bbbb9bf33b1000000000000000092010000002000000000000000000000000010410000020000400000000000020000002000400800800030410c00400420eb2c33c90ddc99c88d9c008c000980085c0c9810ccdccc9cd4cc8ccccd8998898c80004c44c40c039ccc00b98ddd8c9988dc007988d69e59fedcc8598cc40003e7ffde77ffff540f
      ((Nat.shiftLeft 1 131, 0) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x4499392472c3f10c4712c4d4b53d7039072001ae4050a66d958b4a633e4fa20991f1126c4c198316,
0x759d862b18001fc94da394c001706e715607f0d3604a78c595431939265368f170015a71a24b19c3,
0xb38230fa6805015ae31c00317c631a3e98a5e4d3c6c007f3192651729a4a951a5c680092653c6400,
0x71f20001f68e996c7c00c74047f996c7800695a39431d0024f2650c4491766dba33e1da344f092d5,
0xc7b1b001c26fd07c8800c83218ddf68e99cc8400695a38a2e16719a467210031ec7da58a19f62979,
0x9424d28721000d2c587211e590c05d7131bc70a608a21429179a5b77959964e49a358db7b21c8b1a,
0x6eb24895a46aac3c94006499667d27c9000c8499431958c4a945ca6929a57ea5064b230024993da3,
0x634a95390a11dae9645d7118a5e5c7c9c00c964993da3c99aa4462565b250022189022c980026512,
0x694a1b15192762d8c4a945d0a635b753adea344777caf09e1d58da86b676c9c006599f4652765231,
0x43112c91958c5ba896292a5a47545d71117b298a29a4a1ddd3413250024993da329b278a45d08a28,
0xca10470728001a4756ca6287774d04ca00089629691d5175c4b298a1ddd3413270031fc8f25c9c99,
0x93190ca0004499964e4993da329ae14199c6dd19a359aca8008ddf68e99cca400692c3b06ca15077,
0x6698da354e6ddb611c3e50a5c71db15e72800163ba0d37118acb000472f26732b001a5ca1144718c,
0xca800730af62a8d71c248bd59581a8874c230800ca9baca24a93b2668dc3cada4756c1cb19c46527,
0x89a34090b8a1ad2c55ec9c00697278a11208a4f64f270024a93ac9089a38a0c2cb1d54499964ee1,
0x6a9a4b0f2693dba26512ca000ca2258a5a4175c4c9db96e91266593926e168f270032792a4eb272a,
0x6b89187c1223e4a488795f800c9729c9f1ac64a98c4996550cc9400c9f2841d1c895ad6715ec9c00,
0xc957e715d67605d7118ac6c00c6b23011fe65b1a0031ac64a98c4996550cc6800966c611d5c5397e,
0x6f184c9400c6b1b7fe3066d958b631a09e729e34c8dbb8da9976b1b00239a3424c8c006f5d78e71b,
0x6f6348c19b65631a0a8c0932a76a368f8a2c6c00a66a528b2a0015e610d3ca000c7e3cc9c00715d6,
0x8c19b6562dc8de78d32d0002b6f63066d95a0a8c769b5a9b2b001b2825ac818d084f1b8d42b1a5bb,
0xa0730002e858c30088d39a5846fb2f0011c895966718cb858c0028d6d5b7a9ddaa0a9b6572e001ff,
0x57072ccc00631c2cbdb9b57314659a2be298a022cc800670b18a62808b310031f26da34090b258ab,
0x74a769d8006cdd85e5c570ac61c511450a557960344638bd0e18335001c3419b77028195439cd000,
0x5e58ab56fb6fb31955197799abf67e9d800906e858da30c02234ee19a5be62b2067dd5362de419df,
0x80205825dccae358e71acb5b4cb99b4319964e4993d8dc98a6ccc47cd33563332709cb9d9cc6e5ca,
0x8745d2641e5290c4484766d958c5baa34a9b3d1713c8cb383e9a014056ba9f800bdef8c6df582dac,
0x3c4f10032b015f27d1e9cb40065f2dcac00801ac81a0b84cd084c004722565b20002218932693c2f,
0x744f1001b434a048480086e08746100020682db2824f16ba04849e5349d7841f9770f10020883219,
0x472256721c00156905506ab2086c008ed1a66d95cba8276e12000f16b205825b27d5dc842128321c,
0x569c6cd80054d6638335003339db2ec0d9b9f90c86d9393e1c299aacd1495acdacc800c7f2990400,
0x66c4fa36ce6d89b8c50927b3800149cda295adc6cd8006591966994a36826d5daa9f37001a036a29,
0x6aa21b0dab6e5face400c0f35cdf366aa218932693c2f6ae1d7181e7e94ab59b915acf4659943117,
0x30800ce9cc6e579b2ac134db09980992a4e08b308c669279be9fe7f001fa6964a938a168e4dce800,
0x9382268ec59373130800731b95e6ca6c2660264ab2422cc6698a1196f8af30a7b72dd1a9d01428eb,
0x62181a08eb3005e9f523751af0d86644a5aae69a636d70340fad8c2003398a43071a7f309fa6964a,
0x4bec52ba7f0021cce2f7690c2671a0cdd195cd9a638d3a37238bd3c6ddb54050aa3aa730de7255da,
0x6672f0024a951a5ad8009fe4a93c0907aca6e912666c2b95a39fc0008b2f9a5b572dbea367b66c33,
0x569b0b584f9741d42a816df30002e80c27f999af6c11bc641ead822cbe696d5bea367b66cb0432d1,
0xba99933e1dbb84fcdc00892e86ab310010aba9e5ba80057b2f6aa218932693c2f6ae1d71ab607ae3,
0x6523127aee6e9d5b3d276673700112ba99913eeebb800bdda4cc1a565992465166523127ac16e912,
0xc9a1b6aaf76933058e7f65a666c32193592cdc0092a4f07b375595086e21659920bdab8751993516,
0x68d3a451af6964a9987da719ba37236deb542810874cfcdc004069c745da4be9c003310c1c656b37,
0xbb9166649e8c6e526c5642eee0021b6aaf7691639ff2f99b3a6c27f00337473205415ebdd90930d3,
0x3080066e8d6dd0aa388c076550540aaeb30001e54059b79e2fc8f2f002f7691a5cc2c3b2dba68d12,
0xb5aee5595015919cc10c405996ddd1b3e8da052f6e81d76a559768f7780b029af26ebaba81724277,
0xa9d6155303bddeec130634cd5520c2001b4cc961348c2cde25cc4307195a9fe21c9a4a93c2f8741e,
0xc781eb2e7f0011c896f26424c6e98d44a12001ac816096c9f5771e430a3b46a1266e8dc8e2f6d5e7,
0x64aee002c3b2dba44adc636dc00154c0ef7c130634cd562d42179ad84b31691c6cb1aac9a4a93eb6,
0x6b410adb1e0033169030719c4bb82297ddc91a4389ca0bb80092a4f6941eb71aacb163726b67ea50,
0xce9cc6e5b6b050248c9b27a31cc8006719246650459948c5b927ac1cc800bb90747225c819057ab5,
0xb2aca00012964307102297ddc91a4389ca097c0092a4f69732ad9cc6e5b6b29421ddd3412ca00332,
0x47f3b0021cb2b03c1735c1b37ce1fa6a1496a9ab887370019c64a4dce000731b671d42cdc00bdda4,
0xbbb20542f7c6f1e8767f33eee0033171b3cbdf1bbbaee00303c161b52b06c1e56c25a7cf0006bdb1,
0x8731ec0f379fb165f9aa539c65256b3687c0027f33e1d97e4fcdf37002f7c6eca9fe5f874cfc7800,
0xaec4193c3003259c5800cce7e11daa96736719a05aeee001ae721014299ba3723a21db1f23bceeee,
0x224b19aa1df3652504ce1a874db64871e001958c4a754aee8ee9ecbeb25387f0c9e1ad41187e58,
0xcddaa886d66ac564673b7e9cc6e5b6b392326e3127b3b001a0ce1926e527b5599cec00cd96b68337,
0xc8e2fc5954cbcc3cd61d8ef1ec98126aa59cddc6c580092a4fcee59c794c54845c78007181e5284f,
0x4311a666ee55335c7a246ab366719a466ee001c6cddaac9a4f07ad6b3c562b519c78004050a66e8d,
0xcf328a104c85a074d8a97c00892596aa2967119669948c68d04e1f6dc12b2b1600303c59b7a359b,
0xc59c67114a97e8dc7b3ace5cc6297971f160019c66919c78006dd0ab28cf8772697c2213daab15a5,
0xcdda0c7973a34d36dd8ab29aac9b3700339cc822ad9cc6297971f3700228696deb14cf8744fcc800,
0xcf0006831ea35b797eca5cf2634daa62a5f00224965aa8a71ea35b742aca33e1d04b3b001c67114a,
0xcf28d66d0c6673d08a4f07ac263716cde5f003328a18d939a5cf4006dd0ab28cf8742213e28b15a5,
0x97e3b46a9ecbd9b5855ca3723656316deb242aca0c84187eb50465f0031b5872fcedc67115a97f39,
0x962bb1064f0c00c966ee001cb75e3b4691dcbd9b75161a3504656316dca742a993aeca002eebdda4,
0x9db0386e7ec58008725f97c008ed1aa7b2f66d615728dc8d958c5e16deb229d0a1fd520cab50461f,
0x13f1b8c6a0a409b075dcb3a7890dba6e09744ae466737000a790eaa7701d9601178aba9b80ac6c00,
0x4de24b33b412781d42cad69d001af6e25ca6017076ba9b80acec0090e2625db8b92e4001014288c,
0x88624c832692a4f0be1d0c1c67101e5696ab5856467376de8d66d0c666cfb91dca429d960a776811,
0x7a4993da36372608ae16ab326591965231a3ca790eab76a43002dcb09aa68ee5b9000c0d565421b,
0x93c1e23000cb2ab08a4a93da507ae3b919944af33ab1b40919a8096b9000b16e7696ab0010c666e4,
0x2d0b4001014299b33e1dc8c10ad6430033169030719c456a4366e8d6dd0a33e1d2304fb91aac9adc,
0x68dad44914ada53c759990db7a34b4ba2e50787c001abb14b4964128742809e2f2d0000c1c69a6dd,
0xc5956ba163bdd61551c63572c230001f2cabba5fc5961cbe9dbdc8c41d1c89720bca126424c579ba,
0x5527e2d000230b49d97ec0d497194e3696b23000585546ba7fa359bc790c8a59963649b081e2d000,
0x6b5996364eb09a56a6505f8008edd73488c2d3208731654154848b4001aa8932693dc607adc69303,
0x1f00006410b3819001d72317e9db16c0e1c9f9aa2300058554c0ef76bb049ff06a34d33559b5090c,
0x82cd06ca091f0b47a48c4691d66dbac8e8876d61572976563178e1f29c9f54819ad432ac9cb7be36,
0x308007844fae814b544d1865c9c9af2d0003c4057c9f47a48c0019d1f32b7fe2e7a72f1f00030a06,
0x4413788206ac2e92a1d965c49b8b4af3033cda3c7504451af74e5c485a76b5b656d5e9acbb65119,
0x309f582dee6b1b5816a6770c2001b26ee096b206340a754a36771ee7aaa5a7832932c40842c96269,
0xb11a30842c9a6556ac2e77914941aa692c3974616e5af6c27d9c95e2d5a71345656d7c4f8e33c400,
0x6c9f54f5e4770f1a9a86768f100303cd5505f000c81aa8932693c1eb58564653e3a8f3002f70ca4c,
0x76ddaa7aa50ca4cb11a30842c9626904c206ae5995114711aa69278b21d36e57f308006b1b581609,
0x9626904413788200ba4f876597126e2d00aaf2be634f1000c23cd7cbdcf181a0b29db26ee3677287,
0xc7514692d3b2009185b9981636c17e0020682cd029db26ee36aa9dca1ddb76a9ea9432932c40842c,
0x64a5300102490ea84800bdcf16b1b5816096c9f54f5dca99daa1832932c468c210b2690802e929a5,
0x849b66b563308006b1b5816096c9f5771eea9a54001565f149c81a7849b6122679a1a804a4f7ea50,
0x2d2bc97c0030a53bdd7e9520682ca76c9bb826367b9eaa969e0ca4cb11a30842c9a420929a5c7514,
0x82cd029db26ed528d9dc7b9eaa969e0ca4cb10210b2589a41104de20802e92a1d965c4c966ec7703,
0x451c5891aa308005f0a8261166a1ab5269d0014c555de6fa559fc0081a0b3c4d029d523c40095206,
0x30a5f3c5ac6d605825b27d53d791dca99daa1a7f0ca4cb10210b2690802e92a4f8769d5f9a36971d,
0x6f2378fca865a072ee036cdad825fc001fc011fe65804001bc6ce378fd631597e001c570a243c400,
0x29dbb8da99769fe001e9795e78b62f42b2f6542b1a633a311d090c2011fcc7df68ddb66812430800,
0x8ea37689b64923a002307fd9b30a2ecb5958c42ba0a8c7f9ac6d605825b27d5dc76aa63080081a0b,
0x952a6521daa1abc68880895b03aa66439a39324e01ebe00119470eaaf00041e1297c00011fcc7df6,
0x825b27d548772bca99a22ec9676a8ea187e999b056e6d6a2dc0017c579c76b605825b27d60b771b5,
0x6ee098d9ad77163a1dc26fe2476f2693c30079c4962d6044137886b9b95a2d06b001ac6d65474205,
0xb90000842c08269b7000c80b465196466be001facea536a9ab884b4001b6afb20b720682cd029db2,
0x68cd19350e2ecec48ee50025f1aebe92eb603ab4b72c4b91fa695a893a1e68cbb9346b0018e64119,
0x6590e2624f03810aeabf69ae70024bad80e042dcad2bab12e56399042ebf69ae5001fa695a893a1e,
0x68ef20024a93c98459a83b1a5535232eee8002e52a2e77e9a82964f878989350e2ecec48ee500194,
0x57af734db3825ac81a0b29dbb5fef2000a8bca4fba09843ae80000e040a1ae909459a62ec989254d,
0xbc8a8ba3160381004adc296bab99094585c6fda9992d0050c20024a93c9845911694f155b160017c,
0xcb000058149931b000c265d9d8e5fd8b82b7a5e51a50142a334219b79e2d8be8c3261d8e86bb95bc,
0xcdc0081a0b6ef2a76a3e8d8a2ca800aeabb047350022f79e2e8d197cc800058149a32d001ff7f597,
0x92a4f0cc944573d0020682db26ee9176e87a19dc1fe3ecf0008c682ca9ac6d605825b27d5da772a6,
0x9987ecf6dc03ac4ad191c3c73c42c1c4461c4a5a1355ac4d4b53d703904d002308c9977a62ecf800,
0x6562e7946979de942908a873c8cdac6d654816096c9f5ab5e47727f256a646d3d769af268c987686,
0xa873c6b1b595205826556c9be7d6ad555dc256a646c7326ac11840030a350af2ccf99bcca8c09337,
0x421f18400b72c4b499170d54529e77a5e145eb4adcc9874141863a1aee56f2f2ba2e6bbdaa18400,
0xba3161ac0055161c0ef7351b176e87775170d2666b20682f3c340a760834000618bde755191ad411,
0x6192a4f0d1e77a62f45cc98746ba873c6b254816096c9f5ab5dc251290d0008e86bb95bcbc8a8,
0x581a5201164fda393074022b930800ba17cad9bcbc87e002be5f2b61ac006d9d04f032b22d969061,
0x2617cad8c2001bcbcb162a33f0025f1ad1c186d90007e97c6b2edd030896c828e755c8520c20017c,
0xb48b6b39a4c0c4f528b60033f934985f2b6b64006b1b5816096c9f5791dc9fea676a8630ad9cfe4d,
0x874c282db2824b61fa5f1adb66b56357856c82d27087e002d997c6b4651c6d9ad58d5e70a2126ec3,
0x68e4c1d008ae74000096c81d53095658ef734dad8268e6c9c85223a0005670ad2308008e8cc45cc9,
0x6cc09c1b0895f096a3410025f1adb68e97c57af7694d36b605825b27d60b771b5a99daa18804593f,
0xbc8a32611669703c1556171ab891c352ae0d0609965ac04e1f81a0b06ca76eece8d81f77258d0800,
0x6c9bb825ac818d029d528db436a0468761f9642f789c495e700cf440014d526201b81396743001bc,
0x19628f3a7eb03a76216a1c38814a046b8cb48e03d17b384fa74008761f0a811b3ab803f2dd1400,
0x171bfc6f352288b96b096c68ec21ad22c005f856825636b73f0033fd0a9d000041aed9a757cad86b,
0x7d60b521e47527db8c00c7e37a74006f2f2260a8439166529d81e3f25b3fb12d26447670f055594a,
0x340a7711529e0773b5221ac00976556c414a3ab802f420017c57af7694d36b5b0826e3999b20a833,
0x24a93c7e8bcc1d146b22e5f6da9dd0119472bcb8c9bb05a4c0d56bd5c26fe24d09ac2da0682d17,
0x771b5a997f7689ca18612013f1f6666bdb04e87e0011c184610023ac8119af1c227594bda280887e,
0x6c9f582ddc6d6a65fdda27286454802513fa387d6c66622c006d87e5f15ebdcd36b605825b27d60b,
0xa99da272864547d25266a39b13b40081a0b340a7604b60015e34c8b6b20682ca76ed7f22c0081609,
0x694d39a72d7e80fb9258ae435819b56f9841f80022c5e2a960940d32d9ac6d605825b27d5e477181,
0x6f2f23b40097c7e0129d6d87e0007eaf97cbdf193b51caf24d6a9a4bd8aa68e4c93963b043008ab3,
0x34eef935aa691a393ae6b06b3694210832d699fa9a40f0361f96010afd8eae435819b56f9840d400,
0x55aef6a88b0017cbdced013190d4682b160940d3694b32dac56b209080220dec4b81910d4005788b,
0x1ac001af2670c7e0d4a829516424982b24922ced709636cdad82435002ef88d963b400011fa68d96,
0xb8dbc6da5fb8c001f99628c8bc7e07cfee3001a3458a16964a22c008feef6907e00004ce9a365a4d,
0x55161c0d91c124cc1ac4b20d5b8d83b923768da4451a592adcad4110421f0d0001a05e97ee40006b,
0x6c9f54f5dc256a6a39da6c68699832932c868da41f9141f4350020682f3c6eca75fc35000348f435,
0x827bbc800a873c6b254825b24f6ad256e3001bc6da5f1f4008dd5057af734c356b1b5952058257f,
0x196661a049f3f0016054ef734eb62d9ac6d654816096c9f54f5e477181a989c76a860cac408455,
0xbbced0a9e128735b3b2d03ee5002e41f404bcb3fce9fa87b036a21f55043af9e92b1174392a3b2f2,
0x49c9868e49cfc00012e5ceb21659946490bb9400c0d56550f379de98bc5c8911770daab961d87d4a,
0xc7dfc8fe2f2a19679e0755161c13066b5b38248b0033f28c8b9264e69516424988e88b002ef7553e,
0x5595479de98bd17cfcf33c45c892ef3b5c3ba21d87ca55282ab39e103f35cb40f0031f7f33f0008b,
0xc25b3c23060d4008ede77a5e1a82b705a596c9f582ddc952ac4f4950d0000d23bb8ef20d6e522f03,
0x52ac40d035b8341825ac81a0b771bb75a3e8ad671d5c189c34001e77a5e18bd17adcc9874166a259,
0x9fea6185daa1834002096b1ad81a0b9addc711a789a5c6bc35000f117224bbced70d96159ab2964a,
0x466c126c3500303c15565503497f208e9c288624467260be1d6509bb381b0d5b27d60b791dc6b1b5,
0x6b1ad81a0b509dc6edd48fa36410752824a22c00bbc7e42ec126c7e0009868e491840097f208e9a4,
0x691d3559483c434002ef3b4a10d4000d2f70d4611f88b3b4a56964a0d000754c269163b20d36ce09,
0x771ac3461a839d01f8000d23da873c6b1b5952096c9f5ab5e47727f256a646daf26a66b073d0d5d5,
0x771bb8fa363d9678ac757062722c000d31f8fd961fa096b20682ddc6edd691034001b26cdf582e03,
0x65b3a7e956285ab92a21159aab108b6b1b5825b27d5e47727fa99daa183201d1b999af01c0081a0b,
0x2d096a84aa000ac2aa5f0d0000d00401eef9361a55b3ac859201c006aa21b49ab0824f7e99286800,
0x7d5dca9a9a7689aa191b256a0a39e92063b01c0081a0b771b26ee590bdc495d5589c332d00097f20,
0xa828e774818ec8100007b907d0103493650658a192b3a87b036a21d5502ab38aa140b46b1b5825b2,
0x34d906ae2a0d000ca1aa6aeef7e9908680088627704aa001ac6d6096c9f5772a6a69da2728645494,
0x415a56ae4a89ca02040092eb6bdf192060682ddc6ee3e8d8a0888aa082c4b49c186ae40d16093650,
0xb893a26a3a001f56c9bb8257f8f9ac6b65f86a247132586800205c115504b10a09287586800ca1aa,
0x12371f407000341f55057af734e1a772066b1b58257fa99b26cddaa1a3a692c1b209a0c91b0d000,
0xa0e1a001ac74609521b20d000011cc6f1f64cd9a03c0066e8c6df37421956ead46642303e8301c34,
0xce5f58a5b2712098a9ae71d738a800c0d6659800bdda4b2191551e52f22f8f460580d30d2062d9dc,
0x81961a46222a8a22f09708a899640c11412876750a80bbb6b80963a001cc6f13366a256e5666921a,
0x2b61a001a0895fa691a5939a3934e7408ad2bec9b8c005817338173001f56c9bb8263e8d9ac6b8a0,
0x1ac7920582681605dc21094255284551068e4e6bc3399ae5002062d9dca0ee3002e34cd9a8961a,
0x772056c9bba0dae5fe9129e2a0000f8aa4badb19bde3a86868580d3b960682ee3772056ca916ba1a,
0x208ce87666041afad53b645c352ae008ac5b784fb94002549446d28455af68e4e99833b8c0081a0b,
0x1257bba000088208a6f468aed0002a2ba7dba0006cc37212b6c66e5b8d82ab588794bcc98fc425a5,
0xb52c3665aa7050f5ecef77ae69541dab400c99aabb6ab0a8aeba21d455af6e1c10401896ad4ae9a7,
0x70629bb7280c2ab9ecaebbc0060aad5fd812f0fc8bd07409a4302e892ab6695b0755099693b69db8,
0x8a9ac791d181609a05dc6c932b9548ab49546d3c6bce768a6641f3dbbe3d79554584d539c00c99aa,
0x8257f8f9ac6ba918a8a4206222040092ab6695ad41521690771d6d38a8008eb26c65c1205ad20400,
0xb05916ead78a8007ea5064a1a0023e8d87593097b4da3499a439c0086a375415ebdcd339df56c9bb,
0xb5813045e2cee3a001041dce77728329e988a9ad25963b651c6a9bf89278710e700105425a427ad3,
0xb5a6068c560cd0b8ea3e8da2c28a316523a001dca0ca78ea3a001c16a984ab400892c30c1c407a58,
0x4ce700320184a54523a0024a93da5868e76be3a88d14648e7001a4ab621892c30bdc407826612cb,
0x68800bf6ffb2c006b1ae81a0b585b26ede52f22fa44e7c9a3aab5aa41184291c48da597701287e83,
0x451a5688004ed1b6e895c01a20d4ed929a50d400692c370daa58efbb2dde955be0758ab99d568b3a,
0x9ec0028482466e6522ed276310841d9a6d900320689a2001e5551616464c7758d43e3a0023a1864a,
0x74ad78a9028c49b0d4006ccf158ead003266a9c1ab563b667b1848445a7b00148bb6e8aac2d2ba7b,
0x9b4e7000e781609a05b27d60b771e4745320d5af99a3a8f5a26927b92a4f6940986ad3646ad521d5,
0x4667b0024a93da5869cc6e4344cec3b060682c9b66a2d8c5aa341b2826288a4602782f426806b433,
0x8ea05585ae8e80039c616f24dce99639c0039f266aa7bcea29731b9089338a1a52bec939c006599a,
0x1aa17224b6400bdef8186d792a4f6961a6f0f10d56334ed700326295aa941bc0d56334ed7001e5,
0xa5940acb51ba09a5a6bee581a0b410d06c9bb292729663678830772582b0006b1d18253b6cae5,
0x142682b24a93c9886a4d6a21d658b46b28102c0aae2ba2e44b43d25438ef2b00082cb4a0ca8d10b4,
0xef559499eda8876290c02f9a5c05296b36925001aa6ae213bc00b5f03550bc8bed9559496f1a7,
0xb980074d041dd4c548d6548006b03481609a05c774dca741b20251b425f59b4957702aa6ace27ad7,
0xc99aa8a628089520024ab5e0682cd06ed52b99aa886240bdc4a01551dd52002298a1c40bd55a0077,
0x4e2c000e37494a487090cf08981b098000959af89a6f771e2961550027b7e9cc6e533bd46053552,
0x6b034a05d5076e5975af0d00081a0b6c9bb7120959dae555a7534c0982f51dd218b1ad7726ba0e58,
0x95e2001c774dcdc1b088b2069e155701a752b09980006b2e5a05ba076d4954250280bae22c0022c,
0xd1948c5e26b22ca05af0765d0d00081a0b6c9bb710a78da987701d962787881104e6ecec0ab52b8,
0xb049b27a3126c000d4e70d400c0f05550bc8bd25549566aa218932692a4f0bc308681eb585646660,
0x882f928600ce6d27800694ef939635646b6e5a8876c90a86b0009b86b2126c0074dd0b9502425ba,
0x6b9612f22f27a1ac8434001d34109e58daa737269e226929bf77077a0e2a278009ef39732298a133,
0x516756bc0b96abf05c9b000301702255a69681c05ac35000ac0d2f7be1a40d4d31ac9b81a0b6ca09,
0x81a0b341b26ee59048468761f5342a244138c468344fcbc14ca0e89651ba099dc4c23e8d8ee1d4f9,
0x532660cc9b001a01a14d0e255700515acac001563b4516ea55b95de0e1af5314d998d10cd3f27800,
0xe1f5c1b0877b0961c9e002529449b6b205826816c9f5771e42b1563b49e145ba39655b9515779af,
0x75a09965ae6b41211a1fc214d244138c70934683651874c1dc3ba3e0d4006b1d174209a06556c9b3,
0x4f3506e5807c2db3817969af4127223c8b00223415146589893c3526dbc749566fc9e81a0b6c9bb,
0x70ee526c0081a0b341b222dbc1a14d119a8874b422c005585c6ac5689259b10460308b5368333a1d,
0xcc001a14d6a09b2b1c09566c02c0a212ba4384b2d0005ad4a368ac0005c6ae2495c8202673b81af,
0x77a55701be5a833000337001cb82d0025999990f6bee546cc61d67d0cc009a65e0b4820ce739f5af,
0x2f22f0d4a592a4f261116588b6b1d181609a05b2259f5790b45585c6ac5626e24b11a8534ce0cd4c,
0x100fa763f658346b20682dbb75a44772832a0a781e9825807002058247e0d0000d32068b03c1554,
0x9120358ddc1b8ce1aa2487683a1e5970ddb06d5ab55e1c6f3503c0001d03469b765e8c2063a8f433,
0xc6cce876d506c35001ad716590cda5b142a06e1d0d400c0f055514ec1b0dc230ac243300004759ad,
0x3c3555963ce9ad03c006ac35ceb030cd54539958c5e1a0b3576dfea7a8b1ec51446696983053659,
0x30355954539958c5e1cd46a9646e5356d3607e00016b542a06e1d1a8006964a938a168d110d400,
0x121e0d7035514e5b4d803c00c380f1f8350120775a4477283a1ca376dda58595a64a24d2b27500f,
0x75563611ad71142965c81a961571958c5e1cd48b003031f954539bc1a21e5b4d82040088c0f6f068,
0xa99daa099555161c0f046c706999b3209fa2040081a0b341b26ee0903c8122c04ce80f0007d758f1,
0xbc8b00154584d476eb2a1e8a1fc9b001a43bec90a8b38772806dc49648b001ac6d605825b27d5dc,
0x3c00bdc9b65631a09db7f95ca2de1cd46a965c4c9404c65fa029a522e680fae21a0b387ac56a21d,
0x64881003035514e65631787351aa597132592c7e67c685b47e0008181a0b03cd06c9bb22e4b5407d,
0xa2de1cd46a965c4c94042071902a680fac1692e21a1a067160934d36998162d7d35c7e00196c864d,
0x772a676a826555458703c119ec19dd34c8451c0f002096b20682cd06ec7ebdc9b65631a09db7f95c,
0x1f582dac951b5815dca99daa099555161c130634cd55207e0000f1f9b27d60b791ac951b58167f,
0xa09db7f95ca2de1cd46a2cec122da4c807e0003e27f2d9a10ab540a93c418742a2cc00baec16908b,
0x8bde703e4197c7ec0d546548b2ad50558963ce8b01c004fabc22c00bdc7e6ca096b2063409b65631,
0x524da6996d458ce875a81f8007d60bcb9ac1f0009047c03c000adbd01d9d8ed1a4759b6ea8c6dc24,
0x70dd47be262d0002a4fa428a693d932612a26c00785dbcd47c6c87e1725904c0c87e4f0487e00156,
0x26e3b475e176c7ecd47c011b2825d66b2062d25904c0c87e4f0487e0005c71156525b6730ac50923,
0x2d0005514e65631a087e92d535405e345cc48ca98eddb1f1b275a096b206508a77bdcb8d87e000a8,
0x7196b3b4006d956c585c04a593b400011d848e47258e7001958c4a826cc60024b54d507605e34523,
0x3b8fc39ced3b400a82aa29cfc001d83fcf0535fa119a096556170ee00123258ed9349893c129645c,
0x3b9d83c2e77e8e700123258ee6d9d0c5947294eb4fcee002e7935fa2624f294ee001b275e096b206,
0x5ae68719de9c677704ee0021a9424f6981003aba3b4003b5f582dac6d605826a7771b476a8ea08e7,
0x71a596c9f582cee4940026114b65a75ae6871a2402c0a70eb8448bf49400c981003aba69914b65a7,
0x2a231536a011925011d891d9625a030d1c76b20b509d71f8006a0ed7612593c1003aba69914b656b,
0x8bddca3690180a7bb2986e0e70005c7196b2d00066e8dc8e2f6dc7e79e3b3490a30e1d2d0c639cd1,
0x81a0b6c9d775a09965851181292a4f5254d1dc98265c23450455111438d26590181df86ddae2ec96,
0x344ce24d3088d9439c00824346cd9691d2d652312a1256dde5a343366b0e494004049b7a55449400,
0x96d5602c0a12eba02c00011d82d224b19256b20682ce78761f6c9d775a5911813246315254d61dc2,
0x51dd0424a56a24a52709025ab52a5e7004b0021d33d41338a592a4f53446965b20260b95dac6ae81,
0x3104459c16acaa9e5dc7029052813cd4909601807ed5ba9ba12c006b1d1816096c9b46cdf5c21dc,
0xc20336b09ec270ecd1bf2b033000d24c00b12e0682db275dd682659615ae1181292a4f5247726099,
0x6d1b36e9f582c7cc22d5c24ee874270a22f0cc006de8d12d545399393c47294a6965096c9b46ce0b,
0x6509b001013495426d938c64f295fa659944b44b00033404d25514e26d938c64f11ca529a59419b2,
0xc925001fa86a4f65012965b26d1f582e8f6b1d1815da7712f2780064e4f294a67e941658a98c52d,
0x6ca09967436b891a414c77077410aa02c006b1d1816096c9b4025f597a66771c06f9afa72dd5a91b,
0xab1af2551b0cc000cc4b6de8d26d5434b2f4c00b278a56a24a93d49261ab9359615a204960682cd0,
0x6ddf582dac74605a05dc4bc33294ee874cf5009cab333cd0395ae55b64514140b0024a93c0926666,
0x2c4336bc0a77ad5cd67705c0b0005c719562b04b000b4892c602cd12a2315356d118d2965016c9b4,
0x3a1549424d348ff2964a93d01535b7119a8a344bb1a59025b295df582dab6b1d181556a066696ddc,
0x524ac02c006d1b3c209b00309c2899001014c1416de8d2bc608bed518dba2b5361440039c0b760fa,
0xb087907ac614400c0f051f91a4319902e4b54d50760d159993c324f298513494e11c9926e591b9c6
]

private def ch_4_1 : List Nat := [
0x355ac6b98860e0b509ad012b6c67262909741122704514494370da39398a1e46eb1851001996364e,
0x45c719387927800634bfacc9e00004adb1904a1d030cf45d8d2feb31f80055161353046d306824d3,
0xb08b40010cbcd9b0768d3f1b72bc00717182b400b1a593d18827a491c58d1c1432780025c0c27943,
0xb08b40015e5cc9e002096b20682dd72d2592787e7607e00030719c42b404adb190881e9a4af6658d,
0xc1c607a69bcc1d2d0001f9b26d20b6b09e6cc37c66c67181e568b443117bcccf877301f8006658d,
0x2be24965c32414a2bc000c1c6710ad012b6c642207a692bcaf002096d09ea39b30dc04adb19b1822,
0x4a1d87c0c33c91acd0a68dae9409e33afb5f6fd2d0004311245d9b33e1da35b72d1ac81a0b6c9d7,
0x3071accb4000122921d33d0a6b89ebedadbf5215f4ce3b8001dc7845921345ad580e700004adb19,
0xb78cf13e1d39c00b18b482dac825b40dc9e2d0006c9d73d209965ac818d02d1d8620453ba4a93ce7,
0x2bd992fcb47194a39dd8714ee825ac82dd7711d662851001b46cc9e3b800012b6c642207ad1b0b1d,
0x92a4f1dc7826121451ad709592b400294128761f33c915057d344ad001c6710ad1f800144d2cbc7e,
0x2bc33255d172d0aa68cf2ca6d42d940cc00a06a06dcaf001b275dd6825ac818d01fa24b1a59118ad,
0x3ca472c8004fcd156e806593691da72c80092a4f1e00926266459146bcd12a23170aad46d7970d12,
0x1d172d0142a4366ccf2caa73acb2000981c6492d00070dce9c5de9a0b274123414d174d5b46da7,
0x224b1833294b445914344a88c5c2ab55b2bd796e44670d12664b2ab0954611b2709a456cd25033,
0x6b8d36b5420cc0034b2f0cc33000042073a20400760ad7d60b791ac81609771b46cc33171c65e433,
0xac9cb7be3606400b2aee2b40055161c11dbc1a886cc5100276144817603355161c11c86d209c19ac,
0x60e0bb19c31b8300898a9a5be01c0065631a09db572971f1b2825ac818d029cad1109f87c19ad432,
0x8e59d03c0bbdef80ce3b4691d66dbac8e2f79c195516114704721db01081c1a88ad8d3355b20df26,
0x2114703c0057d5472304ac582c19b534c84a06e303c008060a6c9f582e157900b002132304d01e35,
0xa06e303c008ed1d70d5759304721ddc18d33548451c190024203d97475c355d64c11c87770634cd5,
0xc30990dc00545575383914a550cc00012b6c672603c2b0659757e38551c87770460ab0c19b534c84,
0x6cd5e581bc346420df0454597469958b44d6d5b6ac5007b860a9c5100281a903313400c1b085855c,
0x8e151c0ef7721ddc130634cd5211472b40065e3b469e78b5951f00014703c164b0ddb314400bdc0f,
0xc9a4a93c982a19345b246943403c0001081adb1903c200428bb581c976556c40a572ba7840f0015f,
0xc23093617a5a468346351372693c5e64d09c91a883819002f7066218902f8740f6cdc558dbc8d451,
0x6cc0f000196cc040d235136507e9a667d4d5a468064002dda85244d003261724f5261a6a03400306,
0x64007d60b791ac81609770ad65c7c8ed1a475958c40fc0f0555d4e70e21891e10be1dcd4190de4b,
0xcd419134d85b569344688d696c9a4f76c3ba210e180190014d5246e13400c303792d50265bcc1e96,
0x164a59c3891bbc95c414400721ae725420ec00c0f055455765c7c8ed1a4754e6562d8c5c3891e1,
0x475958b631145c876e85a08a80ef06c1157539c38932693f17261635650e3606062cad001ad0ec3b,
0xc195e583046f0d154642a91958b5db17a82400602bc00205d62b55f5443bc13062b40065c7c8ed1a,
0x571958c5c38862478726080590c335a2ed645c0a0704498caf001d62bd5f1459747451001ae0ed03,
0x3c0065d958eddba168ac99c355f04c18d3355421ee4d519a3930322c8005915f65c7c64e3b4691d,
0x6b20634019bdcad14404adb192bdc86b903420b28e15176f04a2b0634cd55087b935a3931910c946,
0x431014798d938d20c6b9695831ea507e8688d6c66601eb08310007b9354668e4c0c8190000f6ca09,
0xc130634cd50ed4201081c6588600316464c68d8d935431ec978d68a1a1db60d017a43100019a29db,
0x44aae65631a15db9007a55f04c18d3354511440070dc68907a001426245e2ad81518a2144008e151,
0x2f70c597145d67607e8903bc1b0455dc34191264e4f29a356edbc6243100081c671a8d5936ed0c,
0xc703c155155f0665dc61ea594191264e4f29a351f8ab5a4681414d0c4003c0e8940ab001d60ec7e,
0x284e700081c64b70024b1f969558dd2b4008d73311cab000681414d1f800721b4825ac6ba0682cd0,
0x106a8d0133e1d6562d041e7ae240090ee002b06d4d9a4a71795c1901359dcfb69d36364009424d,
0x99a776bcd90002b2b4689656d535b2348bf699f582e956b1dc3b9d1700d9955de9c5c15167769cd9,
0xc8b9a5cee000042de4b39ce85a4d98d6c62aca62965941939949b2701aa025f582e64525ac779a7,
0x75dbb6240f002358e7332aca6965066c9c07d60b991e46b1d1778860e54c9c6817042405535ae2b5,
0x23c005d98971c310000f0c56457dc61ea2465d1264e4993d8d365d83b9bc5a576bdcd36ce096b20b,
0xad6c50421d0a8640008f895114521c641a86961db1064082c51900074db9691a7412d877e7499c8f,
0x1911fab9d36d90719000190d279695915dc190005e94e11f2768c64565c241e2544514640bb695ab,
0x6bc919d01f0032041e254da1c581902ee40abe94ad5e51fc1087d4ea549336400ab9426d88f000d3,
0x6e41f5641f000d279695915dc3c8005e94e11f27691a7b62c177e67041a8ae91603a313141f96a63,
0x77e8c3661f98a6724c9169e955ee75770588d81f0001006ebab540e8c425a172aae02436400365c2,
0xb4c53022f3661d9a5090b8c8bd0640006423dc03c94e11c88c9da307dad41d02709b969229b619a,
0x5396d11c88c9c640df2070a2965919bd1948c42008669300006b507409c26e5b05262969d9a96a8c,
0x9d662770588d8910015e541c7ca17f70535410a0300000c41fc14c047eae23db674d0707c00700f2,
0x6859a1a9013661f34893538c8001c03c9d25390740847221b966b27a31a43661fb6093245dfa566e,
0x7fa69a2c1d07c0007dcf8a59f300c8700f22454ec155311c880df271901f00106ab8a66d907409b9,
0x1c61e9d789259448ab64e4993c2b6ed8d5a01f010b792f206aa29559969ed19bd1948c420a0821,
0x5d8dd07c005817a56cd836400701df9e2639b88d30000b92aea8def3e236244002de4b658a17e864,
0x374910020682db28241f4691d1f23ba7a966563170c8b8915c0adbb0c1c4554c097c7b3649157963,
0x6c25d47800c80967568b0c4f37398442c003c881303035a4fc0024bad8f200081375563000057963,
0x429d02589f5415ebad1e7558927c00928fc7410b5415e6951e626b07549fba522001ce753284e9bf,
0x77ac59c67006cf70007a70e2146a5f6548b8c49f3f1227402b42eb15415e4789f000afc98591928b,
0x34d9f61031738f700150578d368d7f3dd89ac1cf34aab5702a874413dc00738f7ca1c2c8914955a5,
0x30000a49b59fc9f42112419c6891939264f29a351642b3dc642dd1c559aa27c003df206a95658e29,
0xe71352d4f5c0e43f00057033219dfa064009015ae0fc000fc300b72bd931e9123dc00c0d69540c0,
0x5ef00154fc0007c8ed5c77d0b001c61ea24448ee64e490ad8d68f0fb871009711c48fc34ab06d681,
0x7794c3dd0b7187a8911264e4993d8d3f169559cf27c00be0fcc81aa58e2971efb67d96bf6cb51af4,
0x6d907409aa8a59aa99daa6e82654fc003206aa2965a7b4668c651b5a0aa6768f70029d27dc074655,
0x746557794c478d2796b0901b58728c6ab1e8a4fc0015c0cddfa064005424ad697ac83247800a49b5,
0x478007010b9550b001c61ea244499393cee0acfc9071f8f24029906701d1796555b11e3f0003f1c0,
0x449060ae3564e4f299220011a4765f22dc388624179960be1d535fa6a122000fc4691d42e9297db6,
0x1e91264e492dd8d3f0f7003034780492d2242dc61ea243dd120ad9393cee3b800a49227187a890f7,
0xb585993c1c070005915f07dac816096c9f5791dc27cee3dd1a4750b97e926d8042dc81ad8af07c00,
0x82e5f6ca85a2b261ef0627caf6daaea91bb3b800010f2204af00303c149f0020597684775c00750a,
0x6aa29bd1948c421a2e690741d001b641dc274e2923cc823c004691d8ed9522dc36c62176c1c6b1ae,
0x3488f000ee7187a6d22482659449ac6b9939264f82d0647d8d164a68d7276eeae23cb71924b47119,
0x4691d97d4876db28268a0648f001c61e9b482512419ac6364e1e60b50ac6065bba2aae76c5e40583,
0xab9196ed9aa348f0001d8e151c0ef7c1306354d3322096b1ae0ec042048f074006c9b4520c80008f,
0x81a0b0ed42340042dc810668a23d931450c8eddb064008e1db4690c4058d9324e349a560dfa17990,
0x2055e34c1d6c8c882cd56b15770e210707b00209a287b0740007557c0ef7c1306354d3322096b1ae,
0x6c9b43220b8ec7c22cd56b1dba107b0ce5f14400825ac6ba0682cb23405114400c0cc055c8f002f7,
0xa107b41e5f754333230471f061ec00740963215e7247b0008fbdcb72bc8164d5e4311234d956c451,
0xc81c289157718c00011a4763b22e5f655db07685579633ccb2002096c9b482d1a4763b1f08b655db,
0x60209205ac0ec19000511ef0327d69c19c914400bdc7b6b1ae82db22c8c034c3b1ec00c195e58f04,
0x205a36018850e4d25e35075bb76eae43d03178d260c0f0001f72019a745154703bdf04c18d3354c8,
0x22e5f5201d6c8190000f0659757e3854703bddc8c119193306634d3354c8825ac6ba0b0ed42010b7,
0x2512907c0018119408bb074005462ec0ef7c118f795e979e2d2bcd4c190aad0d33540e874c933d1d,
0x538d806400bdcb720593580d30edb27d41f7a81f00209a15ac2d83b001f582de46b20560684771dd,
0xec00c0c9f92d4ec1b0778709cd4d86996d940ce875a80ec00065958b631a09e70741fc0e4b5b54d,
0xac07b00239a9024144006562d8c68279c3b2dc8107d93c30603450e68cbeaf6b3c11a6c1b07c270b,
0x8b4af2070642a33ad2dc34cd503a1d620c933c510aea3092c41edb26ee8aabc320640082d3d6d4a2,
0xadbca8db641d24509b06b2099988320c0009029a8c3b000040643b5462ec0ef7c118f351e57a5e7,
0xa8eb06d4c0000b66c8d0826066b0be001f582de42d8005462ec0ef7c10d4795e9c190a34cd50ee39,
0x1ac81609a11dd6c9f57a9dc30033c118fc18d33558b51c1d32c36a76b9635a349c360003b8e42b,
0xb21f6690b20029d2c8a94283b8e4a6929bb696af1fc32932c468c214525869013b4e591e45d55c79,
0x1e5ea8d9bb8e4510eca91e4001e4b22a51d1447d6eeae1e4000ee390adbba8eaf6d83241d026e59a,
0x318d8145696f07900079c0c9f53b06c1f092670c3616d5a41d07400bdc3681a0b6ca09a2a85764a7,
0x8d8a87a989ab8247f0616890e3a8c6002358e4510eca92c800c0c9f53b06c1db382709266857670c,
0x209a15ac7f20682ca7759bb5fd892a0616890e3a861001dd815ac81a0b6c9d66ee852a4a74757f,
0xec617a9f56c9bb826858d9ac29e0618400301b2a14614211229a4f64c61001f582dac30205770c0,
0xc183b3023971cd56ed890740065d958b631a09e707479185d9826840cdb3c1306074002c9bc3190a,
0x7a9ac814c077483001b26ee09a157f6b0a78187900151600d518400075518b883c0ef7c10d4795e9,
0x7d60b350d57703651cd10640020c791e400c0c8f5448f002f72055e34c61656312c8791e4007d60b,
0x9881f00235a5b1a0740076c1d0648fbdc81578d3185976562d8c68279c1f1e5d981609a11dd6c833,
0xb1dc4890541040016c4498c36000b72bc8164d5e34c1d6ed7f29e8b1481f45c5b112630740016441,
0x30712639b842104001041f45d93925a3b8416965c4c94160024a93da564d21415121dcf169328,
0x360f56105a98e7a108d15f4420015e8dcd36b57f29e8b148360590740841891c28a728684dc62416,
0x6ec160c6367729516c4496016000a7a2c52104540c4913759f34e2910831000dc35e6e150003759f,
0x8dcd36cda369531459143a88049c3100118abdee074006ca096b206074168d69617447964160002b,
0x91b5a501d0ca4cb12dc0b24a93caf9559302912a2e8476831cfda3695a245aad28ebc49c310015e,
0xab824a52af0c87fb12950844496059000428d8f82883b8f842001dc7be95108007d60b6b20582692,
0xabc52106591a8612dcaf64c1f45c79001bc6e61c1840016c440da58149dca2e3629c5a000b20ac42,
0xbdc1605800c0d505596937479000611e7030124b2b67bc82296a8610002b0a6391fc0029ca28d68b,
0xa04a90913da52c40c816001b2825ac8185aa55dc8d8a728a35a2e3e14824150418928c9646a18479,
0x704b59f4540007db900492e1a535a8104000c4790c40077c167d60b6b27f7b605955dc0b052ac28b,
0xca4cb1021b702c92a4f9566964c14029de0ba1d44ad4a2c26030311505d1f4410131d0280089271,
0x6c9bb8d696174479640c000162c80a6ca096b20616442bdf035a00a001f582dac9fe920929407737,
0x84c8c01c0fcb33ecc8be0656457d976562d8c5e7571e1cd47f0280c82dac6d681a48520e65501c00,
0x1f10c2a4e64bc0b001762440c000d956de71f2fd7fc5d11dde7026402c00180de4b9313440a0000b,
0x7007a99112219de64e4fcd558299c1502772c017bc4160010c468e62a52f03c00beafc0300a3640b,
0x740002c19c0d4d54cd85b47c79c167fdd105800bdef8064002a45d11e24059dfcca6470016001ff,
0x18a304691b700ab17624991c177a7108400799184346203c1d02c160640a1e4210015c1f1e7ccdff,
0x95de78264adc6a08400902f1189b846c3100218745ed0142c00021861d17b5ff084000862d8bd95,
0x86390c91b31e1d04a6477dde5bc21001b8706d556025779e0992b71a832000211891b6e1c1b5558,
0x5700b067031e40a5b54d54cd80c400432304699393dc07447a2a45d890a64bd4079a2f1fe8c2b831,
0x5707c79c5d891ff70dc0745125bd9393dde9901304a1f04c0002c160640a1e40b002399002b79e8c,
0x3495c1103687c8603b3508400a2ea225413000216562d798134610d0c40b1880b0028ca342b05800,
0x875de06e6406c0018a4077e6407c3622140cd4c78740e0c4004610d04d95432304699339a4f7012f,
0x8bd9543230469939264f701d171a246370fc4311c481b46c315731352d4f5c0e402c00704325602a,
0x2200e8761f24d2f501e68bc1b31d1b07c0003810ae80e0015cc4d4b53d70390210000b8d42179a2d,
0x841f8d6392aca6991df219de0e40e8761f56289069c10a62faea7709c17bc40b0002ba24399901f,
0xb1d96b80507c0002dd96b9ff02c000b00b8c59543230469939264f701d11e9c68918dc3f10c4712,
0x5b54d54cd80c8005895d5d4dc0c40007d970b00b5895d5d4dc02c006d41602c0b001d96bb2c0b000,
0x7980a1f0d2406a3429e70ae3529a4fcb1931e9120280002afa067030c80a0000c3640a028001e40a,
0x349b44072c79c3600208832143481d000320295c1f0d2406a30742b028008b59546901aa0d20c800,
0xac7ba8c44001b50580a0d8428eea47742ba8c0a001b421634a8c7f10800c0c19c12fac18410007c,
0x280a001575904102c0002c1d65c32029625743137036111b421634ac07f0280046a3bac5958c5dd,
0x1fc3600036ac1dd2172c9647a24e1f418900d8000ac7f8d63411db496436001f582cb6846007a20f,
0x110005895d71224371680d87c3490aac02b8d6c629a4a93c7725d150d800538364763b70ddd8d2b0,
0x791f27e5d70d80065c366d5bb8d6a4174445384211e590d80034901429958b4a693de764f2c4487a,
0x80033955e4a05df915b50cc007c9970b32c8c03376d95a1044001ae6d209108000da088301d349dd,
0x10805cb0360000a3420683c360cc52150420172c0cc001f1f715000765e5800520014e111ae745c0,
0x145bb07000859f26d05900036015b41f20c15000150057d1e90140065f2c8c19579e2d1500014854,
0x5895d3702c0eeaf2e8ca8181c001dd78c5b9602c001b44751a8eea970db188624655db071c40b162,
0xcc00bdc9fbe6fabf3080df09c02fe0b000104338060a2d8545385965c1c1132c8c234656312c9bb,
0xec002d80a8280a00063180de4ac440000c36463180de4ac3b0030306704beafcc2037c2700bf6fe,
0x4699393c5d11c7a75e24299354b106705c0562641283921a89cd4440005f0ec44be8195b54d54cd8,
0x342066d68d0ee2d0c9958c11a701d1174471ea249913577dc1919587783b003230903b8b59543230,
0x291883b0ec001e40c066fa030000ef03067040cefabf0d9c203737b09362fd618d70ec001120a,
0x89a6a79049001ce75d584763b7adc37522611000c0c19c1033beafc367080dcdec24d8bf58635c33,
0x81958778510011d46a3baa5c388624655e18c4d0c9a4f0bdc4cd606079586d68d17d0d126cf6e026,
0xb01d6db09c0017c5434018bc42605e6505c0009c188741800206434b8828bd15000919357a1c1,
0x13abaad6b805e8d6d6063420a08c27410c4036652240d000a409c2c09c006e0c4b36650343da7c0d,
0x11c7a892c64499393ca6419c0991df0e4861440d561c14e0b0b6c77bdc9fbe6fabf308bf70903400,
0x9264f634a641938700b0991dfb6c77bdc9fbe6fabf308bf70905c008115c65c3b8be340cc441245d,
0x1744775e1865d1264e4f299067026421ab82e4bf8282300158711ce892c6861c3705971f11211d93,
0x7960a744d081833001c31ea24c9a4f1f01e862d6110570b00008c7c42242861e5829d13420609c00,
0x86197ccc270002c0cc5d11dd78921865d1264e4f299067026477c511881709c4e05c001f24242218,
0x6f40c001ce72d6202c0002c1c0c40a6ee358e40c0340505c271f2420ce1870dd47b1ce8980a001d7,
0x419b77026477c391440d188230421f0441aa241100162575c129138034005715a0140b861971f072,
0x70008746cb16570241a002064340f4bdbe19e64a243903c00340d24bc170002c71a244499393ca6,
0x9da790404921d609c004d9454e464759a890427000da13136514fb08c00bdc9fbe6fabf308bf709,
0x5103100027730e06821e0b00009f1a762416333109c0086d503e8270002309cd85415e066fa08c00,
0x7a01a042b508c2c0cc310e6fa066f986d501d4a5b680f00163618e10e4005355b066fa0cc0037860,
0x295469451394875040004493564d999264f29906035386dc628bcb0a345fb559b0981782a657940f,
0xc209bbea52be4771c11308c00431958b631304a945ca630e1d9a84fc72ce9943e05c009264f19070,
0xb070bdc9fbe41cbeafcc2099c270cbf8d8c01853580f00113440a42c15d0b00027e1b540a5c3499,
0xc270dc38de5880d385c32b0110007c6f6358e4ab0457871224b1a597040f6e81764d999264fb558d,
0x6ce1a08c0005cdec3a1b54156170a53f9d6806c686a4908c1700162034e170d6b05c00c21860dc99,
0x17d44034000c5c28705c6ce590e400010e76aa1c17098b18100c400c3a1b54156170a5b1a5908e49,
0x1bd11ca68e411beaf905c23035c35e16b710399664b709b38700d001354180d18a2f6de8d66c60,
0x1bb574a429d04889e67920aa982b048008e68d0464b0c411001c26da1c415b38065933a1d04811,
0x60100000d4751a70d9566e2d8c5785adc43858561812b181186d50294a842516260106b5b38240d,
0x27d6d0340d001c1561625e1bb6e23970d1d44847299c666506b55b77028d991df218511884e8beba,
0x3419beafc36586044de5895d710e12915941222bf5be778459900d0016357881709d6c801100303,
0x66f905dbb5749744113154771d6cc04400b1a8d1dd13410976d55d05c00365865e4e104400c9810,
0xd92a4f64d124319566e2d04624711625e1bb1ea8d125b5c8e0a818d00340070d78711c1046fa,
0xbdc9fbe6fac2037c24d8060008932693dc464d625e112431bb1e99566e2da34496d72382a0634011,
0x1bd4699566e2d8c4120c40092a4f64d12431c366d78711c105dbb5749744113154771d6cc08c00,
0x28d6ddb58191f410d0829ba1de4ec8c70aa42c29ad5429992a631431950ec002911325c7092439,
0x7117870c5d4740d002c60e55d0ed9b4690c64d99924271c0da731a044c2c0131a7e877b15ab52427,
0xd00586a819b76f8b3c6ecd08c0082aa90a424a30110011044ca0040000341106023040318e427,
0x6e99566e2d8c5c489335a2dc10b11009c230440d0009528a060b000340238189408c00a963e79827,
0x831b77960a05811002046562d8c68b0b33508c270440f0021865c0f036356f5bb8ed1d46962575e1,
0x92a4f25d1044c551dc75b300f001f781011044008ed1d469e16e8118100f656314428b0b00f0007c,
0x7041c03c117de0c811d17960a818d00340065d9b468110001165c0f8d6c60e64a93c1703c0003c31,
0xbdf0327ef907018be8d7617080df0935818001bbcae8d829b53420603c00035d772d62575c4890d7,
0x6f89493de6888cd1626a9a42d0340004a4a93c9744113154771d6cc048008d6c60e64a93c1705c00,
0xc03405811978c23466d958b63103d62575c4891c10601704a8b0b02744029a3024828d081aa6,
0xa34d09fa066d562575c47065905c47115650600046a3b655dba0812000057c997cb230655dba080f,
0x60236dc366ba090585906000832086d1d7806193401d83de4775f908c0065c126d1d76f6018d639,
0x404a634906539ba6c447b365c0f80d0002c015f20b00008c36109ae816167de0d341dd8402c0000f,
0x5e0d704800049b403e3066c0f00011048120000d104180b19766c118c10c6d1bd10a018d5936664f,
0x46e64281de9dc2c4193874412001ba0facd0b000560d7779789907a70106060000c02271a696f958,
0x7787a9910670018001c16f91b990628bdde79a774bc2c2a63141938218b00381a0600004818705be,
0xa98050019b04630431bd8d63964d9993cabc98a60495d72c180c02271a695e1be04400b181856178,
0x2da118020a7a0050741f0140065c0f03011059b5015b70c9e6a9ea60ac05000058c2346562d1fde6,
0xbf2fd0cd595b8e103400bdc9fbe41c5f2fabf308c26fe35b0159f02030000741f028000280d7d60b,
0x1adaa886244242f9a8263162d9f19406000749d0618120009e5f019be811001bc715b358c0f002fa,
0x7d41a002067461066d1a43d9d666d4048186f2ad414355fa3fb10a11da4a06000c9f20409b969163,
0x88624b0c2f0726a2d9c46ed6207000098c58b62f650bc9f01c002356f6918f5e97941806000341e8,
0x2964a8fc7815876b301c000f13bf1f07c00415093c5c2c7d026901c0700058d59732fd618d607400,
0x8932693c1e71ad65e056711cd1553c0480007f20170a592ac61e026001bd4699d0701fc81a26f05c,
0x5d1b90700004818349038319b048004060866c18001d1861720499b0601d072396751a099053c5c2,
0x59b55895d075cd5d1b607320415bc8d426048003c41cc7da40700058c1d7300b5e41d001c2736c3,
0x575cd70574731b66f23561905b18a592a4f02c98569114999625e17845abd042c00019206fabf012,
0x676396edf54c93b79a2f6e8ccb510f6642c000db5617835821c243200018349038319b0c4006d562,
0x260974983600235b18a592a4f1dc9745435003080b0160c5d18617266c32619cc73dd85d178469c1,
0xc0c9fc3f10c47120b03b002fa6cc19806f98441a0d83b0015d5c9cb0dc000d5bd6ee91588a593dc1,
0x415b3825ad0ec007d60b2da11829e804b0327f0f6cf10c47120b02c0003b5d1bb7d60b2da0a7a012,
0x7109825d565891143528498b12a2316e09ab383d001bc0ed6355819be83b001c58902c759bb0ed74,
0x72a0b589d0414a593c98444f646d3d7062412c3e002fa6cc1980609be611069ad759052943593dc5,
0x46a3b66de9cbe0a0581a6d60611c00589cb5e18673c440016307559732fc067035e40b86186675d6,
0xee358e43d0f9c5892c60b1d6111c111d747318602d5a0303992a4f1dc9744c2c001cb86186675d8,
0x759ca359d382cb646e0a58a77741be254f669e477a43b6dddf05a6466c4b4683d00123a80a80ec00,
0x861c412d9d5891a6d59b0582c0016307559731bc8d639bf019c0f0f11979c400bc461861b120859d,
0x4763b70e217a72f828348742f0f4000b0f10f6fa6cc1980703845565241a2b1bc8d63911a0602e59,
0x704440003e82a652d8447a0c40e622928771100083c35212524fc7711000068d283d472103e0004b,
0xd0843b509a2c380e00070dc14227777cf98f447002358e4466743d892c6965c3474443e4d656277,
0x7a1de83d589dc8470621891470be1d7a4348f449000d65604788624711f52da11829e80be1d83da8,
0x7a20a88a3e2f0a492ab51d4380020f2104b2964f260974a04c0021a4fe4f2904b001f582cb68460a,
0x70d457048d56049001a83b444000446f4509a038125bb589c48925970dc1475086748777e3d130d0,
0x7122470dc15143d000461244c965c4589bb8e43d6743d001e829e311121f12624711588988d12400,
0x67536124000f5f582cb68460a7a03e83c8451de919e3b3322f7993266c16a99b50f4000f6356ed62,
0x701df99038001f582cb6829e8126218902f875a81122d41650798e543449001c37053b46dbd8e4f6,
0x4c81b7981b000f96ee350f400559492b00b086183683869c3d35958124f971235891bd141c38f508,
0xf5f582cb6829e8779b51ba24059c366c317026406e396751a448d2220bf4bde612ab706c006f53b,
0x66ed44c99979a2f43ccc0f400475120f8e33a033941a86ac8295c3d000db56162359cb0ce185e021,
0x1704d0c28b9a4448742f0f800885ab86a5093da9082d60800070c3d676396f53b421c16dd62059b8,
0xa2d5050000aea679a2d1121d87c2a23ad5a831bcd44e00132469e68b62f1121d330c931d4012800,
0x500a01b24a95c09054004edba1299b059b56dea111a6477a772284e8e6a7055e68b62fae84487414,
0x83c841396272c3d5e03d001be7051b129ab20a6995c2d6a26a0ccce138008693f93ca012800874cf,
0x7962ba85962553412c007e84a65934128008d43512c4b000d23fd4713c007d60b2da118020a7a00a,
0x10158100006ada895c82a44361704d00033134d113c4b6ed626f9c1129ab338369a44c0b63d9a9e4,
0x4b13c40210518d6916f44b0005c11a59144006a04d874d233ccd5004f0021a4fc4a93ccd875c1,
0x58170aea63f62d8bc4d0ccd1101ab0d8ce9a44c0b63da866a7b0950923e0d80013444875373344d,
0x20683c368060a13235791bd6ee3d589e5706a18ac95659340d80012dcb75dd15883140dbe705c4,
0x130006aca592a4f26097499c12a9621ddbbb184b002358f5bb7a5e558901705e78be2b329964d040,
0xb1a1a941fa93c39659c15e1c3449363a036000401704b86a4f291377056272dbb8e6185e19d70d1d,
0x86a5093ce8291124dc7a705780e000beaf90e01b081aa0f436341e88284c6f5d78d6398605c6744b,
0x675c34744b001bd75e358e6186185c676c60e1ab2944b92a4f0249825e57499a8704335a8e30f400,
0x12c4b00156524ac02c21618da130000f4401304b706228aca493d962624d12c00589cb6ee398616a,
0x1a07e0ce64369de5bc540004f2964f260974984f0021a4de4f2904f0004577a64134007a01a8060a,
0x6ee3986178675c347454001c1711be13e358f5bb5d05488a2b65a4d4d19293ca015000791ec82986,
0x9903d0004b818546f5d78d639861861704f675c10e1585e0f0115c3965060f5c01343800054589cb,
0x67415475c356b0905015000ff34833055a811231128a80540056162779cb6d578058210c70970046,
0x7457456831c2416118da991de12277415200eda887c8e05400618156f53b70d5ac2414054008e6c6,
0x6e1c30591d66d9d43ed4664140011b4ec9570d5a5e3096f83e050140005c0f5c16f91b2541572c0b,
0x40d0a1b61d79e2d110150004c081aa0e1f582cb684600829e8028158d5bd8f5e97b014705625e1b5,
0x141088f5c077e64050002d849829a7054469ddc1886240d21d0bc15002356f4508f6687a5df11e21
]

private def ch_4_2 : List Nat := [
0x4ec150002c01081c0c9fc3f10c47120db080501b559492b0d602c215621836815710f98923570dbd,
0xb00082cb68282c055c1cd9c646d96156f40540056162359b552016cda7b0b000081aa06c0070dc1,
0x71a29b7d96ce24993c7046546281948c4a245434001c17122965a7bbd119155948b5356763909dbb,
0x6ed620d8008d639c9a4f6761a07a3b469a8876d679e2f0b82e001c30542c56162359bb8e5856751d,
0x6d56524ac02c21860da0d221891c60b8367d60b2da0a0be1d6a0448b61a93de6c991804c13001c4,
0x731d55d11d4ed9d6e2d2308554f03200156131cc6e5d346cf61553eb499d0d00020703c3f10c4712,
0x158554f0320003272dd15d03140d0805a126d832001b06b65669c33524c507d090e000c20340c986,
0xc958589de72db55e01608431c25c069e610c8000c956524ac0d1c60c80036c326f635c9a4f07ad6,
0x54007d60b2da00829e804b0327f0f02b10c47120c9c2559492b1cc02c1504800886240be6a0e308,
0xbf01d05400c0d56524ac7300b70e180b158588d66ee396751d71a2965a7b46546a35948c4a26d606,
0xc7f2004c1205624710368d639589cb86178675c64751a6e99b3cec3a35a46de530480070815066fa,
0x8241a6ba060c5b5a34140009fc19b0c1dc9959a7527091594a7193e6760c7dc5204c00584110dc14,
0x525a88742e0be0a831f77941300015c7f2004da404c0047508674527dc1d001c5759b35dc1500201,
0x6cdc96b5240c80001081080445242e001c40da358e562c9a4f07ad6051b4075bab0c13010810821a,
0x9a8166e8c18b62f6d6c31fd62576a60b832c189fbdc190343cad07346c95156a1b5b2693c1e04c00,
0x36d746d87d414260c80058d59c0afec041e00221890137d60b2da118020a7a1b46b82f8743140d08,
0x9ac6450b40dc006f1bb5d0340020b2da118020a6d1ae0c503420166d562575c10351b256a1079c2,
0xbdc19beafc0c837566fdbfb00078d66ee355ddc4706c60e64a93c7725d130c80070b20759c50d235,
0x9c5509c008e68d075b76d023051625742c0b0000d9c68e41d0f8006cdbc8d6391181d965c60f400,
0x8d5bd1a9038f5dd78523aec9211c00559495ac0b70c3d0fa2965a7b466f46522d0b1bd6ec1d5895d,
0x559495ac2770cb6846000f5b46b9ad49027001c2c81b37160182659069ae6b60f481ba70d4ac2451,
0x70db552962577097051b256a10c8840f5562b032000db1383d0032094c1b0c8000c89fc1b0772447,
0x1184900108076396ddae801bb836817915d2563e11c007d60b2da118020a7a1b46ba0f40c3142016,
0x455b51c2495749712c006f5b410a35804140c45c5895d05dc110800559492b1c30f8476f5b48d659,
0xaddbec6c4c002358e45cb184b149f78ed9d12c0008d036759b8ee8d7a5e7cbe2d828448741a33606,
0x196d51304d8284e819e810040000957923e138000681609606addbec6c4d00029a30248281a09606,
0xb00b0004906c4211dba70d4ac244b0d9bb5895d704db13e3d149e940ea14281879de18b62f1121d,
0x149656257445034130001309c042049fc1b07beaf90c840c801b559492b00b70c3e11e296f67b,
0x9cf45c4a425c39455c17a17789daa6ad1488c71661a9b082c0021c6aaf68a4526702340c8b67427,
0x5895da9dec7040d0f13d0403f0eaba088000b1c408962379712909789d157a022002c604db411dc3,
0x599d6da3b491e93452302800010f22df26089f582cb6846008280a6d1ae0c416675036d63b79e2d,
0x6d9233442c0032909c27001c458814378155df29871c2692c3054007d60b2da118020a029b46b831,
0x880a055b405013589c402800075ba0562470c270b0527de3b674150002340d9d66e3ba35e9cbe0a,
0x19c664a81500229895c205000010f22dc1025e3d149e940ea1061e776e2d252934109c04c008d639,
0x28000d9bb11e245895d6e9c3704136f027b5014660156ddae8020da044e04c0008d036659b1f68c,
0x8020a7a1ae0c42b1a108490166e9b56d962576a6010f22dc0d799e08b49c4543aadc0e874250aad5,
0x64b72700d4543c0eb350380057d511040b000121055402d7cbdc19be95e580e0029bd04df582cb6,
0x874c94f495a8413122649882f04c000ed00424ec04c0097ebec82a12549646d3c464e9048005f0f2,
0x21009001080488405556524ac04e391121d1b4289a657b1430026c6024000f420054001a07e0cc44,
0x341e070db5d1b66f23541426038000100e2049fc180933e1d9a82e1102d705499a41b36dabc804a,
0x4099404d088480e0006933e6a0e1c20521b524ac1bc1300019beafc0341c07812001b3c189f066fc,
0x1fe0f6d562576a66f8090397c066fa579606d8e048cd141d24314cf9a8090000ec831f0489fc19ad,
0x29db581813001c4036247041405c696ee0aa4c3cad18e409192ec0e001f582cb684600829e87b016,
0xe6f00e0015d5c4de0540004d62a4dc40340e8903c49014ad1b663816829192ec0e001bb8d68d,
0x9440883de828a3e020005f2f7066fa579603801504d62a4dc4036240f1c1cd417038af2dc100e80d,
0x9c1b24f95e1a2081000104889e403800380688060a02287a308417923020000a466a1923b00bb,
0x1a606a8495441342524f19010000080cc441421d87e5910c104100e829be05a6412123401093b008,
0x4640800008558db6a84f042018280e270eb92a4f1d21aad0826ac3c78657528440cd8738c080001a,
0x600048d003b01500024790ba8f814000146519646410000042049fc1afabe4170232006e2965196,
0x70408041d6062f706417be8340200027f066ce0182688068696b5bc8195670905054a828ea14d095,
0x829b50580d0015d5c8df024001045276d0a0240d0215d6ef2fa360a6d41a818080001358a9371224,
0xbe6a9f0c5070008a5492b06f42253060005d15673417001ad741b65d01500109054130001382cb6,
0x161a5081f41d00235cbe8d8020a06a06054132a320c7d0204b036501c55818060007081f88624,
0xa46a12100f8909505d637051b0dc0f00201828b671224041d66cc34040006f01d828b6712240401d,
0x704351a6912964f25c98498130017458dcd040004281807410068161a60683d08052000541397ca8,
0x10e630480007c1c4241300010be819be55636c13c831f70a21890380be6a040006ccf17162484505,
0xd054a0840f001492b27a118210c1df990130032040812c0f0f65310c471204e29524ac0c0219e9df,
0x5a066f815040126f2352a100425942764a93e07261a5c0c9fc3f10c471204cdb6adc54a2c625e11,
0xcc441226204800415ab9a42d9a8ce0cda887e6210d006522b7b1de51d6f368100000f796008281a,
0x6ae690b66a338331125704174208518d6911a41000010048100013786a4f27013001ab9a42d9a8ce,
0x1121d87ce208443030da786b4cd5a639d2a92a4f664744554014c6d196d10400036c1b0832070413,
0xa40c00156524ac1121d0846d1940c78657b16b401874a4c060001a0587f81aa6051be04156524ac,
0x20703c3f10c47120420a2d9e571224429c10380636c1b032067a0a28ad346580100014790baa323e,
0x7cde800400004027c1fbc531501e020140b02a2e7f5e98ca337d19bcc9e78b408044090356203c04,
0x9f0c540100df1
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1212 67 0xc0000000000036800000000017ff00000000002ffe400000000000000000000010000000400008004c460404c000000000004440604044c88800c480000805883c8c17083e20000000000000000000000080000000000000000000000200400000000000000000000004000000040001a000c000400380004000104100104100104000000020000020088a200080220a0220020000000808802002220a2202206a000401c2102c00010000010000010000000000000000400804000844040804400000080004040444008000000880000c6500f210d10be0000000010111016495100a0c2676069e0000000001010011490800082091894e0000000004009201061001a82aa9aeebd019a0106e02ac02082082095555555500b2cb2cb2dddddddddc00000000008888888880820020821999999998444444412c90c320b2cb8ca28b20276767776fe088088889658659659659601009041019413bb9bbb333b30000000000000000900000008020000000000000000004000000908204000020000000000000000000000000100204000000220a0022892080eb2cb24b2dddddd99dd40814000080088c0c8889dccd8cdcc5d40159511199d81000805c0c045c0181500009998d0c09955d005881058c49dd4544d88d44040362f7de777fff741f
      ((0, Nat.shiftLeft 1 131) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_4 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 122 (fun hT_122_0 => (split_var 125 (fun hT_125_0 => (split_var 126 (fun hT_126_0 => checkRef_sound leaf_0_ok a hT_126_0) (fun hF_126_1 => checkRef_sound leaf_1_ok a hF_126_1) hT_125_0)) (fun hF_125_2 => checkRef_sound leaf_2_ok a hF_125_2) hT_122_0)) (fun hF_122_3 => (split_var 131 (fun hT_131_3 => checkRef_sound leaf_3_ok a hT_131_3) (fun hF_131_4 => checkRef_sound leaf_4_ok a hF_131_4) hF_122_3)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
