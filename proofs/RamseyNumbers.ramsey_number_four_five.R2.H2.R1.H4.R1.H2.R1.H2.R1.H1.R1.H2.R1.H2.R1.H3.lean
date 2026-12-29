import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 37, 66, 20), [])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x52d404d1707a16583c2c82df16f21974d827c4007c50a609bf865f100214aac1aab5817fdfd692d2,
0x8c535001d36098b86e1d0b134002cf4d136b42d14d537510f03c0007c5755e93441d737c40047973,
0x52d405c0554d1bc454f86e9d812c9730dd653d354d9a1852786ed37001e5a3c4a01e244d8000c830,
0x2e544760c03dd03144ad775370000a30a8e4b0bf510004190c585f157e0a83a1285a5b5bd65025eb,
0xb12c84dd5e82a128596e5954b4fd6fb3107436155c5627a1ee6f24e96db402454b2df59e5825fd13,
0x8c416a203007dd687c227c400585bb96e4e7e809151b4605f59e53b40d8e79cc07603a510003c175,
0x3257e9c25b2e40677687291f1619b777e1f1ec257953d204e58bacf0013b97d8e1ede479ddf0a1f9,
0xb44001ec2d4f686205d6692d076224105e70f6d000043a9dbe6e4f7b40007d679309d8300f73f454,
0x7dd687c2297c001e468a82d4001be6e4f7b4c0012cce308f79e8791a2a0a45b929066792248b845,
0x6058ab3c08026702e6d077db74ee5fb45d8b4ed49e8c03dcfd3257ea1c66791e70a1f98c416a2030,
0x150ce9c1bf6dddf785ea93c2d369e761a1cac4287e5a43241ba961f096b1001717a1ee6f14445233,
0x24547acf76f0c09e6d0002b13dcc0b3d139c191025eb7a9bcac4006fdb7785ea9e5890227ab3c00,
0xb3ddf785ea93cc230039619890b4f73f519870c95f9b26921f882a7095e50ac36396878b8a4ac400,
0x44e70625dd025eb0f006942d7001bc6fdeb9c009b5800b3e70025eb9e5bcb5400ac53db42706fdb7,
0x785895125b58514309d8b4dfa6058aac544000097aed0585449403c0aa6e51000452d0760c2b4000,
0x4418697e7a020067ae53000c276042a2016035e787c3d97c0041d0d8556997d396d2d5b59eab5db7,
0x1bc6fd0ab5c007aa7a626b1000060f26f941b497c009c25b6fdb777de1585ea94e4f625140d9d6,
0x5cd6c7f1fe4e60d94c09151eb97dddb5deaac5899bad85866f6d24e9402a94c00450f7309d8302d8,
0x7b87b8ccb94f473205e53962e292870157e8929fb4ecf002d8b40c2761be9c0c07e8f4604fdac400,
0x9e408025dd9ea7096ecf7a1714e6d551000b3d434ed717ba332e581b45d8b52d3b3c00b3db777d71,
0xac40002009125d610dd88925377db7999ef62e70000410f5e794c0094d074361551169b597a452b1,
0x37dd6098247f2235b18646024002cf62d3d38d155b1fc9c2b19c0007a9ef6fecf0018b6113d96471,
0xdc9729bd00c00a82a70b2d1001044b9ba760ce37c0062d844f65d94a58970e36dc0677589411b2,
0x649804b4b778dd06f4b7001c93f1972dd4a2dc0000dc975dd9769a36f5ccb50006a19d6514e72400,
0x17ed1b6c0012c49762d36e9fa411816285fb46da00003601e278dd06f6d90017458d6048ed5002d4,
0x75adb7622b338563de4d6058a60cdf17cd8a5a6a2ded47268e600fc5f424002d310dba7e9046058a,
0x93db737c007f2d1a9c1a2dc009c1696d0247a9bc6fdeb961f3020097746d96d3d5851438ad5b66da,
0x5bd674e60da203209044239d8108c0758df605fab4d616edeb96c090900040dbe151fa628b70da63,
0x4682a6e9ea9b9893ac006dddf0fe0f026556d1157b5073ad8b4f4df0015e82a0e84a165b93f51179,
0x6d1157b67e2a1f96242a20e6e510003ae719c8099a800125fc5b0df3ae719c809510006d17a5c650,
0x9b98b93497249185b0947f2d100087249e424800511d68e0437f16c9a9bf6dddf0fc6a83d3d02655,
0x37dfc5b0df001ddb45b951144001d88904b94c4e77db7b440902a94b440095a729982a5e97136122,
0x9625c30c127f918a541416e2316c0025c9246092001441443e82e0f0a809942566d2729906a8e049,
0x12443758df001d88900a13a942480099a726d17a5c4d848a6e411676e889761b28904b8e09293584,
0x79d8b63910b680044def62d44001fa6f9bb7a1eb37e130b03f0f9df7765e6dc5b024926e66a5b1fc,
0x93836759b40c6628c573455ed41c8362d3db6c00941b4991446feda7d50762edb001735b1feb3c1b,
0xa9edb1244375adb002509382ab74009911541c2a7a16738dbba8adc001eb6eea70d68a17edb0a9ee,
0x83e13b75b4b6de87ac2a02656992726dde193c7bb3d8962d075b2da7f28a0d4df000c46ecc677624,
0x4e53b5cedb41eda84d6f85c2cb78005e9717a11e6ed675be9eb6c007b50762eda000df6059082c2c,
0x7766e7a989b6c004550759edf84eda4f61138cdfa89126fae00002c82e17b496f6fa0d448dfb7c00,
0x47a0d59edf37db444a50b76176f854ab6a2954327e5b706de798cd5a9eb20d9d6339d810deb0f1bc,
0x6dde162520440f437c005e9b448250b765582cd8a81b79985f776630b60f0203c7aedf002e05eadb,
0x6d2db000f45e91e5cd39835b43d000989075ccf40013fb7adb5cd6c834df449be152ab59edfb3e72,
0xc631b8c0006c2e7e6e2000367583110e318902e79c3bb84006edb354ee0001d58758b754004e60d,
0x6f13b62c797d409b81fdb8d81642609d2a76207b54e5631ae154c0044aadb89e7636a7ac836758be,
0x5759a00d160013e530ba5d11600da3771cc716e4000360c5d69d0005eadb5cd6f85c2c83e13755b4,
0x56c00545743d6264597c61d0b504ba4580056d4c544ee54400458f556d4c544ee45800b90a542d16,
0x1021a3a935fa384584c56d7d3d51c58c0365da0538f50010e42d63294baafec2a76c16f5b861dd7,
0x6f55b001cd765b856c0032111420f12b11c485632e87ab0954b058fafdca65d160003b05e1f8922e,
0x3cd083c4004390b2e95b0004c4590e42d632eac256d8f61de0896c166abf4580000d5b669a3a75dc,
0x459515d1b800ddb669a34f9dc730bb715c38e1055f898a38f50017c64a383c50e56d87505b8000f1,
0x4f9160015d5f04c00ddb544986b68e9117e260007587d3e0fe6fdb72a1df618b9a40f579c417621f,
0x668a23fca2001ab65da0539ab001515d1166e1ab779e361d160015b8994161db80000376dab6695b,
0xa40c10247d0800ea122d2611614d11420ac289b85d16347081001e000d8f6e0006ad0b56ec2b06bf,
0xb21362dd54f53b992dc38c837e4636103c776a28c651625b39d1fca5cf512c8111c34762723e21f,
0x98adb37c00afd4ab06c2288000641077c98000df5c1e87ba4e3d16754e625cd6f5e20a85e71455ed,
0xa79a4685e47947f7fc377e6ad6341bac9530024e37d16001bb6f9eb484cb44400b6d713d4003d16f,
0x686867d0d7026859c9bf9c4006d1bcb81e000262b6ddb001d57297a6d1bcb81cd002da991ca00214,
0x851ff6929d001e87b8f445a6285dbb5cc2c83e134fdcd455edb69780f1dd4f53b38c83626319d297,
0xaca4f0b6dc0002c0a83584dfc7296cb08005757c00ec1002db3d5e85ccf445a177802c84dd5afc00,
0x84eb206c287e6c2002c282d8144aa015272b710759ed284eb206c287e6c2001735b1fe8341b6dddf,
0x59c2c54ec2001704fedeb0a17a782c0de137e416acac2002c25c4f5836dd82d8144aa0152df59ed2,
0x38c83626518c674a5da11fa86a38d7011d8a14c16fcf8010008529d691a1791e5636c2938f445a17,
0x105e7639cd001e87ba4e3d11676e0a85dbb5cc2c84d3f755cd5e03c776bfb69157b6714f53b6117e,
0x955b79c4009c9075cccd836cf9b9899c400b742a3d664959ca5cd6c7f20db3c497598b6444376110,
0x886df001fca5449758437622424653791e5998d6094e6360fe8b9b226223b70009c57a5c4f548a0d,
0x5e8f59425535db7b716cb7cd84f6861cde5686df0026e411ba761b289096246537952c99825350d1,
0x8ac96245e51912c09621230640020f84c097360b85c087767159d6f836df9cacf6fd899badf00169,
0x10006dc64024926e66a5b1fc12443758640027195a72999675bd695e8d8b726e4116c6e9d86ca24,
0x90004dec6b10244190c58481b08045c13fb79bb6f9eb44adf0b03e0fe17775df1920d5cd715bd07,
0x11df120400584064519b7c1819b61ab4c92001b497e4e5851466df06066d86ad320400835735be15,
0x248005cd1e435075796e59a0e849717a1eea22d64d432759f912dd82053b24a5b025f56458e79113,
0x7c400775376fed77ad13428ae940d84f5db5791e5b0947f1f000212b59db001ea9b9894dc0076e4e,
0x76ecf20400019f17ac06000927c1f17aed70f25f7aa50578f541a645c19155d20145f0000080fa0f,
0x17ed3b3e965a5bc65e2b3fd9465000205397c161419145796e59a880c9f966dec60683019dd4dd89,
0x25f00005f3613d1ce9323c6d961db00161419145796e84a88b54327e6d966d9a7b181a0e1a9b589,
0x295a5a8906a13246d124400509e917998a5a5f002834b9983269650ac03b8ed175319600084a5b,
0x7b091002db6f1eb941db411ba7622494ddf7c15e4190c5c258604d797c4e324916627b852d119064,
0xa356c06a1306de772829308001512e604c23109141a8b578910010c45d5e30a0ea22703080031198,
0x2a2401e94025eb244c29aa584315e83a881127019000662587d181960005c16e41a6a00295a5a87,
0x3d6cf9919162e0e84e5e5782d9ddbf6dd5793c541451219000775376fd94248647bcf89c9896e9d8,
0x4316124add0a8f57296ca5598851bb7ac09734810020b85c24205675bd39191f1019eb2483c9aa50,
0x7593520400b3c910a9ee98a31586747f1245b091000915851466dec9f58a244009be6462c9100106,
0x7e5d666c4b761ecb4d8a870c20020d2055e82a880c9f9246dbb75614519b7b18a8727db4dd80a84b,
0x2380057a0a85a8896df00916f4d5d6151bc12c36762793008e40e056048e001064515e82a880c935,
0x5c5e87b8c2585bbb748e430df8511e661d5a5a906f1b4b89e74ec2b62df5026560f086b86a7ac9a4,
0x852b56848e000815cc8e49107456da5be0a4f67e578e320c2a7a1ee432316ee74852b5a5da120400,
0x6123194674a5c7d66286354d779e850e9d86fdba3e07d00296a42e279c347582b77c7d6dcf81f400,
0x1f4001f42a5c1ca5096c6ce95851981f4007a1ee37cf424973729157b6da7543c7753d4ed8938c83,
0x586dd1f6bf3d6db7a1ee850df3d173661d5a5a906f1b4b89e74ec2b62df5026560f2e1356a7ac9a4,
0x7a1ee4d631759bc9d1fc12d575b0c27a6846058a02285a18793080066d178f1985fa8b308004190c,
0x44064000811f55e82a16a20240c96e7e4c2245735bd071f4003082a3d6dd5851466de99f58a30800,
0x79c160b9f91f4003c1771902c83e131f56659d06479615cd6c7fadd3d20d059e7b6c2ab3e646458e,
0x6fe243e1ba24400058287e4810002c83e13596da41e7e8756757e0a0a9e85bc3c501bf3e1ba8903b,
0x6868da45595f8768e9429d1b3238c20003c0ee240ec0083d65b69079fa1d59d5f5bdf07ad400f03b,
0x634c266dff6cd421da87a449b19d12308007e5fe8c032068c2308003105489112318df0027866195,
0x6fd44428f89dd5f849ba7625b7c1eb5940a454c325c3b940df9e198309e5a244a01e2425c0068559,
0x6fd7f50e946dddf0282d93d94000811020e9b95f6fd0a5100074ecf3d0005cd6f41cc2002cf50182,
0x9ba947c45127e441f40059d5f8388179c9125c910014479d9459d5f8389125d440011e429105960f,
0x6551b25c0044dbf50e6e6d1f17ae500f0910007d82e17308f460a1b510914790a48110595bf6057f,
0x650299589ba500a281d88b0976e9ca00287a457e069fe7fd9b650006d0b195144001b6182148bd9b,
0x7c1eb6f1cd0011e5960f0b20b24582371ea6fdbc149e87addd489700fddf9f08179d44541b685198,
0x729d37355f83a1285934595ca0011e8656583d8282c2c734007351e72a175960f0b1ca0016757d40,
0x85198a5696069cd001627c1eb6f1ea50db4612527280059906431615a07d729734795f5be0a1f400,
0x6fdba411ef001d837c4b111d69e1350c1985c228a2d955fa3a7b400501439bac76103cb26529f9b3,
0x4c04b111d69645c079fc18c00431ed7bd4050dcdb1c2cb76c99fac00f1dd3b4ee2b5304c49d73400,
0x7b4002ae2388a1e095e52b653115df4ba2e180ab0014050d57b1c63610c4b2652b00ab3b4ee88e1f,
0x12c44758308a1ed50a1b2ae509483b79c1f06e23a585a18c00076590301e7f21b000543112e89051,
0xc9f94d1ca3d115492da608e35856896df07adcd5b86345ce266d59629e9751bb18c0018dbf7bdd8,
0x786c92455e479205960f2b42c9426e0f091002128596541db4246dd2440057e0a83a1285a885bd65,
0x41d5e82a165c5eea225b7c24e4d5d62e49c9e5e012dd8a1d987528460454301032440050143b1db7,
0x270002449c5cd6583c2c82d8274deab5c910011e8555e85ad77c1827d49c0021944d10b5c915cd1e,
0x5960f0b03e0fe0b775df27198850e3865139b9bf24400609d37aacf6fd44489506d8e300295a581a,
0x1064515e82a12a21650c9f98550766d6296df07aed7a1279b40e300161245e87ad707c15e47973,
0x5d6c41f46338d612450c45d5e82a1285a887c1eb594327e61566ed7a12796ec44761d4301813f404,
0x4b19b34e1024400249465c07d000bf1adf919000111d8109d611c2209a1f18c00aeabb012bdaf864,
0x6607c79c9cac98d4d00066d174b1ff6606b79c9cac98d38c0085c2c1e61344cb9a406679c640b9f9,
0x6913c72a1327066661e73f4dd4d0006282879e05638669d1f5a5843760678e8ce40dca001174b1ff,
0x8319b691f98c13c0a213654dd270fd661cd0007d5c5ee939b47813b2456e830e37e6300e1d665534,
0x1ed5b9cd79d46830665c5ee66da47e49c84e304f038759ca655ed00217b76db3d5ee245ed0016e,
0x622851a40066da47e6305253c0e1953ddb677de11a62e084e579469001b4b76509383c775714de05,
0x5b93400134452054e53b515717b9ed938697b26160d6e85e670b07984d136287b77e7d6d83c776d8,
0x5187d9aa17419140b02a84d9b9f5ec628690011e85507435665a5347a2d71a469001713d546b7617,
0xaa134d19b691f97f93c2f02e79d6c41d698c1953f5981da907b4007b27d62934000695cd6c7f892,
0x84d890b9e74418e6194862878195173f59b189d488db1874007b5465cd7141ded001709aa174502c,
0x78195173f59b188d0752216c65800107429735b1fc7f9464e60d3d2959d16e85ec96dde18c42c,
0x6c5191b0005cd6c7f1fe51939836dba56745ba17b26d795e310b2137a9830b9e7961486399144262,
0x2679a103a761bbb4c6c00139b6dea61a576399179d831b113b886b6dde1a4d2c0947266e23751b2,
0x1484f13a1b1f90b837209e7795171987ea40910006c1e49144c7b2e5dfa41b6199e71ad2c66e65,
0x18a23990007e6300b9e7465173f4be655d47b1f86ed8ea113b02673019dda15894e80019476a4119,
0x45d2c7fe966ec6b661f74f53b1d6c961a236c5031e9b677c750011945cfd66dd47e18e4eec9619b1,
0xb07983e1344cb9a406679c2e191f94b0d34f06c190005ba170b20f84c91628784ea6479cd3b8914,
0x291038b99511685891b91b0001ad2c34d9b734dd84c2c0b60b77e5e019b6362859e9bbb606c00217,
0x2fdd66552c40da46d9ca24400791e71b1f98c02e0a02f0e07c82e1377e5e4b006270d8734dd44db6,
0x776607c46b0006c63866a589c84c671a18a44df81eddf2459b38d2c6d8a840e2f6546c001f98c038,
0x18e199f8a569660c6829e75a041177406244004512c1ade73598e199f5a569627068ac9e096811,
0x66ce2a0210245e706e933742d1ed131e4d882e7d019dd6ec729b46b001df6da6502679a11bbb60dd,
0x199e71f12c691cda00dd19000a589c83c6844cbf4b1a4840dd728001ec2f79d1319868a58910006b,
0x44d106dddf639e70bc6b001667b5e87ba1d5a6628550db5c7551938b32ca4ec641b13c1adf9245ca,
0x1c46c79cd56347577de10b47a969122b464001b7488be6d9ff1d4000bc2e77e176dc289f06c00191,
0x146b306b0016f5b9461a4001a4644190c479735b1fc51939835707a1eeb26d79d1ea8c46b5213d,
0x7a40cd01b02b4669049c19991f90e03720de5455693962e1d40079cd3b89177fe96169b18806c,
0x5cc7577db7998097ac7c79cd3b891445dffa59986edf41d40046527991f920d155a5b46f2dd4e87c,
0xb76475c1e86f13a354007fa9596091000d30bae2451177fe965c1986ce578c5849d1fc7e16c1f000,
0x79d1945c915b127991f90e037208be794d5490f49f9685c07d7a03c0eddd4e9897bc75001696d0e5,
0x851376edbf7d282026805b0947f0d50007a77db6851ff66df92f87c0006985c2c1e20f84d8a1d47c,
0x3558d641e74487a2e1df6da14662962729084c1b7e4281d4001f11219c7882e17a596f45998019dd,
0x77cdd6d9988511600145b24e5002962729084c1b7e428374005213d8453bb26ca1ac754190c5c1e8,
0x19045a170b21362906431125c1ee635e71e8b877cdd6d998850dd0016e9a9ee43112635e71e8b8,
0x1f11640cd01b11945cd32456c49df8b6a64655698c06c0007a77db6751ff2f99b7e516001121f07c,
0x758f812dd86e86c002170b07884c6c7b970419147b0d379d9b7f9195b0fd491955a6301b0001d58b,
0xa75f920d491d4003746c5bd6e0926a7a1ee4e4924190c1f0d519c7882d49019dd1c937a4dbf6f135,
0x6d9034b9952fdf98bca8244007fce37e5a420d492440043198a5a9019ee279c2b77d121ddb6460e3,
0x852816ec08a146c001f81d4a8a589119c750019845d2734de7198a800296a42e279c2b77c7746091,
0x6c5186b5cd6f85eca0b20f84d3b7558bb68795a5717a1ee6f1f51d590629064318d79ee2a5998,
0x449b66f9df0b6137558bb68a85bd7185e4e1d4d3001467a9707a1bc2a0001e5717a2816f006a1475,
0x431b3614d3621dd786226d9b135539835b26dd1a34c005be170b2dd1e61375406981b26dd1a35400,
0x419340a916000d31a58385e510b213215d562eda7a9717a07995de04d03c77588a15beb60d300106,
0x519398351682e175ba6a7a106249b3019dd4dd886f1123d1b66125d248000b21362cf47a8a86f1e8,
0x3516faca906cc2b77e576d98307d1288d88775b13549200210249735be1734dee0b2135c6da24800,
0x795bba58910dc7f179dd8f04a1fc00249a44511761598685e4a549c84e925b1d562eda4b0a85c5ee,
0x6911445d98a549c84d6c62eda2a091001735be170b07984d8bb69f85a5717a1ee6911445dff661a1,
0x4f0921fd464e60d24610459ec82e176cc7d5c1e87b8067756e4ddbc3d18b612139742d6da7b01000,
0xa4c6c002130b2175ba6a7b9068502d77e5e6d9129ecd719000012c33c2c5b1977b1c6459ce51b148,
0x371fc185109d03675a2f6384365a3b1b000271991b1184056c7f1969d2291b000671a57e5490c872,
0x365d6d8b34887d0002c0b60b85ddf5ba146cdbb6da4e448067745e621f41b167205e7479225b089,
0x1fc7fa959d19c66629405961fc0059c8179d1e5b1fc7fa740d9d667229658153ed0135a5a07a21,
0x369df6d8af4485e776220f00c968920002806df924400658d18c19c462004b1996c862a5a2106c89,
0x1a1490e032a5a931683782c06774722d11288ca30322e968e436297906741c800666961a104245e7,
0x432146ce4e1f47f5b11e62c891ca308bd9c46199a5868245e7410da77c611c800249013f99c695f9,
0xa4db395caa076231f4001a2e279cfe410da639df665b7a4200671a57e5490dde52087e45c7d0016e,
0x6711866696a4068b89e70addf63861225131f4001f6966650d40527670d47e5e74645a0e03775a10,
0x5a1707a1ee1b07285c7d599678511e6cd6c7f1fe95e740580d8a41502e211b0001fd6c1f5968c22f,
0x1c8001906c419147b1665b98a85d3c0b0827e5346702a7ba319d1fc5b124460d679d99b8a961b000,
0x85d6e0c90ca49981c8001f5a55248268517208004612c689a45247d0019c66d144b1685c1ee5b07f,
0x51ac6b1ce51b072599674191e5a1707b96c7f1fe9d19c66e296599546c6c000727e5fe5b08279437,
0x10ccd8eca8001e4a258e5f9fd6ee367c4438923b21c920019b451685c1ee9d2296599546c82002c5,
0xad8a86058e79e360bddf7c5dd184218b89200068370ae83ddda44082e236449812cc004811360636,
0x5b8322482c0de0f795a2ae6b66ec682b9dda28088d97e60687448b82480082c9268ab96ecb348113,
0x82a175782e0dde77958e688b334dfd6eca88d8ae775f12a0005f981a1d122e0d30029ca28682cc00,
0x714bd000fc75dd9140bd6693e2f4005444c1411f45800806366ecd500229658fb4051b6d19967892,
0x154560e01d12b458002f5514585096d1f14c8440954560e01d12b2f4005d19200dab2f59d731dc,
0x4ac9d130004711f275450014e5615c3bd3a001165d192b659d731dc7151600151458844711f27516,
0x2c6b203425795b36ee59684bd4584c5d192b65d7765c568dcc130005453a5144c2125b550531d102,
0x6599f8a0433557e1304c0016e57a0a1d00034d1248199038b83720f84e98059e76fdb76c9e163623,
0x5a5b4664a8690bc85c921300082c2e0dde77968a1a11044cda689df6dcb321000448be2a169428fb,
0x658614063b8e18e791a124800208744190c585707a1ee93a740d9d68c48413181354438a1963ed01,
0x2a0004fc92449206f868a8035796a56849200181146016edbe7ad22125d63343110dd88922894ddf,
0x480dc84c1679ca8a1cbd459ffac98d4ac006f9b3509160024e940292f4005f89b7fdbe509b36da55,
0x4190c5849266d686612b605ff5162f1a90a44d2236116940920006a185df1a8006599546d4500112,
0xa9468440da639a277db7a6a040c954002a01a110adcda77db7550000b0dcadd1044db777cda4ac00,
0x2016055444c68a82a50d554001617c1eb6ecd56058a4aeb26915444c68a82a50d5ca001540d5e5,
0x83a124fc1679dca451a4552d37604b758318a1963ed0163a3b908870ca240204a7ade56f1a2a6892,
0x5500082e8a0d492001671309282c840b03584e8a059e71a11044d8e369df811b7130002496657a0a,
0x4d44207e517b40066d9845dd7002d36edcd0004910dd610c007622812dd60c5ca002358fa746e628,
0x13f8d8744190c585707b97e9387f0d9d60399f7b5b2a60b84498182cb30d5f70022288c0f09693,
0x346046ca2104ddd786220f006052508bc0e840000d6a01a01b442b762cd16e9b28f621129dd04df8,
0x66501659ca10deb75df7736ab8055e1d20a83a16a21810c9f879610a95a468517130001a01b4418b,
0x94298071e70a61a0016657a0aa4c328440062d9144210001d48518157a0e8698a0b21c7e00013295,
0x59cb1440b1001f87353f55d427d1ba6061a57a1183a048421c0010643112585686cd7e6d9df8be4e,
0xa6268039b208e2287000870744190c851616ed707b9f49e24e9d036758d36ce2910a6803a9307a22,
0x599baa22040c8b10010643214585bb7d1815f9128713f55d426ea1a868009a9ee93a7434cb86ce29,
0x37213059e72f5165c0d37b8b100074599f84fdcd87000405962c43585e1a57874839f8841cd4fd57,
0x39ed7dc00604d34819959d017dc7f5a1f7000922c599a55678710643214585bb7d1815f91248287,
0x4190c851616edf47dd426cedd9420b0f1819b5f7001707ba4e9d036759b38c668079f721167a547f,
0x204a7ade56f1a2ad9f7000437acb11a1f75787482a0e859f8871cda568855d990c9ef842042c400,
0xcc2ca463c001eb7d1bb88000644d88ee5022ddd2ba1d0020a83a128581679d8e90a3b0c8878908b,
0x5790685161875044806a8ba3c210929081b79d8e1300060620335f18ee24639e479c457a01606e13,
0xa71b26d21e91820874000a83b7a0b10016c7f1fe6704c2c5d87284b759960c4fb405696669559df7,
0x2c68a2ce561a1b40f4fe659b272a1e9182087400666961a2e279cb1958da0f5048919667c4a795ca,
0x954004619c695f90dde5a28b31a1b43f9966c9ca8c24603c2088a3c0021d4619c351a57e5e70dde5,
0xa5868b89e795504369df6de00671a57e4b30de1d0019667dca819b445646671f9a34377957e3924c,
0x19dd030b4884b4000da33ddf8edb70c6068f00082e160b213579064311e5856762edd8740a8f199,
0x9455e07c1d41a2358498b742003a2e954006663c410f81a169a5a3059c154795e82832a69b4b765a,
0x41934b641194c8777c74845a455db7158cea351ab51c96017d3f0b10010d3f9671a293a58321120a,
0x72580648fc4e9a02c4007e5fe0b83779de52c655665a22d1154b2005a5b48c2dd96806586d577624,
0x89106b665377d5e1d20a6dd041a0d8a5a5a4d167599a47dd3f0c4307f0cea5c128e11a68a2f62ad4,
0x27499765236b499000fc409a03213a769922d0000b20f84cb1671184552c801995a5b4b7406586d5,
0x8493f205e7258ce358bd01961b56243ded994c878ec310c29768a4c62a7f2659d6a13a21c002d180,
0x21c001a01a84d04245e78f0b4001154b20021c68411b777c41369e726400a5a9159d1e5787459a0e,
0x2d00047907579b48029a671f90c89900099671a57e5fe2d296a45674790757a0e21c2879d142f561,
0x84f8918cf0c63b2d000664872d1a5456006d0870009959c9ca5a9584c682d09179d04801b7369df,
0x21d0d460fe59d9c695f91a032a4e88129dd57a2441a5377d612d250360f86dccf81a3b0c487000ae,
0x2c481246962d00021d913f999639e72c58b4795e828812469621c0083a135789c479672c4002c617,
0x47255001a9675a85723c001165c0b87ba110011235d819ee386851a001162f9ee5c10200199639e7,
0x6fa570000e88db2a6eb08451235e7b686556ada34e8f63f1296a655001a3674ff68c00b06d95d163,
0x83a1359d84670b15782c06a938c1062384a77568586240965377e5e05de72325593a5c5c01255d1a,
0x91a5e040457a01779d1a5c08c6f957230006465782a175782c84d1e62e5700030a5cb44351884127,
0x1e8939b4918201161e9600084cb10b01a85d990c118a5c8ea4d9c129dd8c224095695a25377e23,
0x946dd07db488515350890029723a585c262605126f93f50968224890024c391a1919e95a5bb8ae62,
0x6c88957a0a8383009e8859c8141c99885698be300500d97414001064311e58567230d1224440c217,
0x7e6880c88c001bf6e9bc3e089001f866da47e981628b721c007604b75a1d21d9667dca8a1fc95e06,
0x7e9a46058a2dc99002880c9f9671184b19921ce2a2e96930686057e7bcfd55db92640041d1559d9c,
0x671968c25700199359e7a5891874005787482a0e8588c6d09959c81599e74353f35a5058514b4df8,
0x8199085966ca307b421000f83f9b77846808693084006fdba3e258001696d250b76173621d460fe,
0x3924c6058d44aa7459707b838758429441f0762397400a5ce423a4c605126f9575c1ee9383834dd6,
0xc8215a5b48c250658d83f82100246960210840095d159199c351f979e580843285c2cb743779420,
0x351f979c377968a08068974fe410da77db708400659b28c22203e5d0025d84cb10b21766518671f9,
0xa8aada7581990000b5ee5c15773614b499826400818994190c4796159c2182c2cb76136d1159199c,
0xf8905b777d70379e755cda734fe7e068a5a6466032a78de0020a2308c001ee906749040085198,
0x84de5a4cd19740f78621081b709a489bc000ca170b02e84cd1884aa94442758367b97055e9e73667,
0x7365055c0e5c1ee7b5d60e2700001a06213940d19740f78621039b709a92920209c0000b2dd0d42e,
0xde659b28c16899e70352132c41a266d2a4e5e7343c775570957088e4e038de001e79c29699017,
0x41d1549167671f97f9612315e430de82c920b9e71a2673e0fe6dddf368de001966ca305a26f99e67,
0x79cd696811049e19080095d614195e82a880c9f9672459084b758319080094257360b13f99995c00,
0x734d67ea5060561451a495c6844db7369df37800a96a00d6570024265a308bd9c46199a589ca541b,
0x740082a880ca670011e57a0aa683290800224de5a5b4909674790d5787459a0a83a1655c8179e1c,
0x18e5107c2275a1b88c200422e07c0012c4708a1f088003f904369df2d4632be5188c1d7584b11e1f,
0x358da77c6a2d6562bc228b84587ccf02a8d5fa08929cd11c000ca17b74350b9e579c1d1a0ae78696,
0x84cfe4102879d99358da1aa9295a2e1161f33c0aa357e8224a7366f000350b9e579e931a0fe41199
]

private def ch_0_1 : List Nat := [
0xa1e7664da77cb5a48af08a6f07c00a5a64665cd3f8d8940ae7748b929815f912a62119c0001a01a,
0x9585403ddd448c611c001143387e8733d7e55e0873447001698c19607c4782e179c06806a133f904,
0x66435734fe55d3f22d987a66d604470006806a133f8d479d99369dfa48af2d42211e2e5a0184fe50,
0x24a647353f5c1ee938387580e7b4a907a593064a6057e44a988448b000f89046a5c04724a96a4e64,
0x79c0e03e222a4af73614a8a086918dac88b0013f5c1ee0e1d607a593064a5fa98aa4b8605122bc00,
0x305a12d502910cf92020888a907a592d400936381a8b500214a89a12bc006648b1a01a06213940d4,
0x1a198a58af0013f736ada78680cab72bde50d4af001707b8d32e199a62700020b2cc359bc0092a20,
0xa5996351e71a0470ca17075e50d41d0017e605129c0af5a230658470ca17b74350b9e579d1607614,
0x7ba4e90438759963063011cb503e9622c0e0c9ed944a9074007943585c32a488b11c005a1988c0b1,
0x8f1a33f13a3d81f0002110deb37a00671f97fa4259e67579064316107e6f2be08881cd9281d4fd70,
0x7da38fd3a5d0f66b5e63f2256c01f002c1b65744e951471212556a2ece06f4f928aac2b021001ab,
0x5c3c35de47758107a7b68425964c107ec1b64215d21f4e951471213216a2ece043a326001f001ab,
0x84007353f5c1ee9382d9783c7765509421000437adcd4fd707ba4e9d0380b4b8759b303a5e449ed,
0xe1ee5c13f735eb7c43f775df0942207c00085e87ad707c4090fddd77d3f958256f8229551a97012,
0x1064796159d8b6120e84cb10b20b85d99ac1183f99c7e5fe6583206a30a4e645a01fa5e9b085d6,
0x7c43f775df55e5e095be88d1a0408b000387b97055dcd7adf10fddd77c25088470020a838b484021,
0x659b20c81a8c2939916811de4a5c1710deb978990740011dd622dcd4fd70939ed03847001e87ad70,
0x7e66705000a8dfa5f81f0001d64421579064311e07d6159d8b84def2c42c82e17665183f99c7e5fe,
0x501d695184552c665a2791e535a8963a006d250585065787485806774737bd57b4df86901f5999b,
0x11c000761457874859f8074000751e59d6f85ce37e437074005796699ce37e41d001391b2baaec4c,
0x7801d0015e59a0a8388c086677e6885bd717a19c4d5d64352c8004b761993599b22645271f04d161,
0x1b00059d6f85c377e59c461991de9013000074474191e5856f85c2cb743784df962d9c456005c5e8,
0xa446844cbf4b08b871cd6901f074007604a4da2496c0522c007e631672744b29721d35759cd7604b,
0x1e5b254007ea9f5f86c001e47941d1311e435075787482a0e859991dd717a1ee4fe891b2670c837,
0x6017d4a0af00174648032b0002a53a6a0a22880068da02a4005d1ad649d92880002c1e9649900005,
0x1dcd6a1c6c6edbe735d8452333dc966058a5f8b428a7d9fc2d230002b0af00d634c12648cf22d000,
0x2d000459c55c1ee77038288005787482a0e84a16232675bc2879d695c5e87b966434387593f665a2,
0x7a1ee0e0bf0ae4895820029d897658b80de002b2a78bc3200044a11a79535c2e37b8b5001991de90,
0x92ce0001700cd3f919bb7adca10cde00296a428d060b5604b3320de5c0334fe466edeb728432d400,
0x7724b6d4b6504b6001e87b838758a9730a2771126f581a28b303e5d786e06d5ba505ca8a1da2d9a9,
0x2cc0f975e12da583d826088b6001d62a5cc771c36d5526b9a93e4f6001d872a287684b7599d6a5cc,
0x2a4e4730a2934a2001fd54cb60017e634b5038b6a7953321707bae32d400381704593f448ec6068a,
0x7ac09958198f9546e6622d4002d4b6289ee5c02a379164fe35a41bb7ac1902656288000e0bf75a48,
0x288006497c2d8b57a1ee6ec382fe483924c935ca3c44343a4a601ba2ccb6001700a8de4593fa41bb,
0x88f9000382fdd6920b6390f9001635751c3c400b040347163380002a54e571a72d8005d0b600ca2,
0x4fd166ed117ad21778096d64f4e800741cf63d1a000f97b9704fe9e6f9bb7ae76025a193cb675826,
0x42151001124864d605bda29de03de16d541001702d53f4591144921779816d5e1a280f2d4007b970,
0x531517845803d874228aa4de347cbb7c5819b24411058001bd789086e0901614e240007794c6d458,
0x4711a160e454d3a0e0bf92058000587f69e635707b8c8b8c580013a0e0bf920b57a1bb50502241de,
0x231064311e585675be0a85c2c1e6dd0dc2e83e1379d8b2d1183f99c695968c1695a0a23c4f9b0403,
0x529bb5b52342cf22400000ed9469800f00678a5096de0279234c1c42400059d6fa58b479c1b23000,
0x8cdbe734ec761923dc4b759da2a5c1730a2000905d0acb664c7c5a4881ec24000241634c176af53f,
0x2311e5787482a128582121e00240474fdbb735d812c96758b65d0a20740011d6679e96244470013f,
0x245e7875134d0da77d9b6da303dd9508400aeabb074587e59c461154b199689695c5e87b8b18c674,
0x665a40c949a49a20840085c7911d183f99c65a3016000664b479e96b88470016f43599a589c84c68,
0x7990b56c9e2953e4204d2d400830e37e4322fe921f4900010645124599691616f5b8214360c38df9,
0x58d5d581052d400af6be3b6c02ec002d5c32d9dc6f49e71a492d4005f57c42d08278b6001cc5f57c,
0x2dabc51d5aaf4ef2d40032163279dc5f57c2d95b135562d800499305f49a3c9a7900c8000bbaf0b5,
0x994092d4b6b044d42d1d414f21340058c9e789082e8a51353e13400af2bd2ed47568ef2d8002a4b5,
0x44127762f01a0b8580c8884d7e631670274b2211880c000382fc37759e5801a21f5bc525e91bd8a,
0x16f3091e435717a1ee5996e6647fa589c83e131a09179e1d44d8e1dcda77e87241b36d9bb9425a,
0x10c1f18d0740069d763b803779b8469bd78814000145cc1db16c6b1ce5085680305859d664780c,
0x1e067a444d001665ba17a589c1c8dd84d190dc787e6e2750fd189b13422113400419661c8dd7b021,
0x7ac3c1600059e9627295a485c1b65c6d2b3b889185c58002c5522c7396ca1ac215c1ee1350c07476,
0xf5df4b9b7170002eec04c0584796657a0a84a16a589ca56677e4912745c29eb34c5b417ddd969f1,
0x852dd9720b88011774081bc005995e1d20a8589c99df95089166ca7acdf86f9036e5d8129dd89073,
0xa59675991e13400171064311e5857e59c9ca569283c6d1be17b76e26d2b317000244327e6b366db4,
0xb4d3407da4160000dc35b75f95840677487b4e241cc3d77d136dc580004dae8b1aeebdaf8141605c,
0x7747344db777c3f0f5eb891cd8701f6905c002b36d058a44bd584067747344db777c3d0adee89029,
0x7361c07da417000a59674795e1d20a8593f204580b291172991589f762a06f9b940c58001b42f406,
0x585f01cc007604b129d67762467c730f5df411b71c80010dcd7ac6f002b3a649c069fc159d810deb,
0x85c7d002dd9720b045dd02008001fda747c0015e1d20a8593f2445c1c8737e01f6905c002d3735eb,
0x791e5a244db1ac52c458171064796159c9ca569283c6d1f6b36d250970087ac117743c02000b8891,
0x1f10f1eb240003ed9667dd6728ea1bd0aaad67160007ba4e0d9d66d19f3ec4d001184552c665a2,
0x4fcb50004d5c13f161696d2dd9420b241dd17c9e6ec6f1ca2b79596688fe2c4007eaab605674809e,
0x689e53a44a2d4b5000431bd3f8d97e60670448b6001d872a24029960f4fe959996883b7a2895c04e,
0x5f3a5e1795a24059f75822098c8000ba2d981aad2059cba0020baa435795a22e800761ca65901,
0x8593f579cdaac6d0010657874a213f1b659b60631524f1b400584d55c1814fd2e6ec54aae5b578d0,
0x664bda246c2c400430b1a64b52da015f8ba2c40068910405676599f759ca124ea0d9eb7b86d5c0d0,
0x3a9d667cfb405b4664bda246c1b000584b1578747c25b7ad3f150d56ed81add2e3a9d667cfb405b4,
0x692b71c9ef10c6c019dd04c1f665104056767db275a678844b8f439ac46c0028907c1f0025b1512e,
0x4045666517a244e2c400b1ac51b5e50d60b2c5064515e1d20e4fc6cb4dd81c856a646c002017e181,
0x86a5960cb500167599064bdb315e5c15c00761ca12996890fb404c52d4001bdd87287212996a6624,
0x67e4e3ed041b9b38ba68185df120430f6241200055d42251eb2eec02d457a559975d10405f430596,
0x2d55e1d183a21579648f23c0041a785c0c155cb5001e50d60b85cb12d4749a8827b9060d9d658568,
0x665a2796950d60b59d664818129dff2e800121a24410159d9667dd6a55ca124367adee75dcd7d268,
0x52146b1c67394215a1707b87f0756607400aeabbaf6be0508f2e91059e9575e1457874859f823c00,
0x99dcd7a66855d836ea59810c144d0a625dd31c6c002c552146b1d70394210840006de73206c23ec5,
0x68901659ca1bdf880581a95a46851723c0059a96665d74059667dd6728493a8367adee08474579f8,
0x1b4001b2c6b147457a0a8393f23ce90d46d790ba1bcb17288165a96405991b000806a0604ba001e5,
0x1b999689e47962e3a43541291185df0ac6d0013f23ce91b49e7906f2c5d87284065a244044e66689,
0x759bb6cd9f9a10110df1665a27903b892890f4079588f002c6b15611b5707ba4e0d9d667cfb40569,
0xa24e90d5675f913482913a9d62f59f3ec6e6d22e185df072991209f7fc1c00170209e87ba4e85036,
0x3a8367adee121bb508bbb0057a59d728cb54881c0021466dd77fd7ea26870cc4800199689e479695,
0x2087f9d0e5852296cc64970160540b0362102000aeabb586bdaf81423c1c4059667dd672a2f8b449,
0x7f96c4796757e6702c003c00c4f53b694085cd6c7f1fe1c41d2486c4190c1b568072c5518217bac7,
0x68559ad8dc0340010df1125d672a240c59613e3b034004612c4799966d6757e8b7c17e8800c001f9,
0x9519f35c23795596840d0017f035eb881bb2099b509572a1b3b5d12942548109035ddd08de50c9a2,
0x72a2f10ca3881126040c0017e0350144196371ca10c6f8808266d5750a442a052775b312dd644a50,
0xb5dbf7a1eb489700fddf6f9b65080d0000b6700c5cd6c595fc83e120b20b85d5f0368c665d740596,
0x7400509b3b76502401575e8ba1c1679cbd070007a66d60415001735960f849400b20b57d10609fb,
0x44890775d717a5fa441679cbd190009355962c570007619c78a4421001d76868734e111da4d5658b,
0x1b1d7032141e00082e160b20f57d654786d0011e48173609407eed71b0005081c6cd7e26edd94220,
0x2c1a502d77eea16088f000781fc0c03540b5dfb6097f44e87335d788082002147fd9b1fc00604d3,
0x5fea1a301a208005c1e87ba4e23c781fc820300d8454048ad7335fb881825fdd7a868c06878001fe,
0x7f0300d5009e7ec826099844e203340d002d76fdeb44d0a489f10fddd77d446d950278007ed82,
0x20a1475e8c5b1401b1fb7a1eb149dd6fc480fddf4294454097181ba7622e12c0d0000c501fb27882,
0x7c43f335dd77d1342922608827ee1451198651501822e8e433794e7034000357e606944492028182,
0x1f98c0322653623878002488d0480cdf94d83212000479735960f0b0780340b23e2c7a1eb5004b,
0x8e831120001fd9b5fa8b205e7ac98d1e0000b1942708179cbd1218262cab1e07f5f98da255968448,
0x7b8780000b6719b4b00b00140154896f1d837d1512c0a75942694c3120787e630a34326557e4d88e,
0x17e6068d4480a285d84b089282a11fc001fd9b1e17e4b09ca25a5205e76858d5658b7ec485c0d3,
0x120000b01a1fe9d7fc82a349b4488e120896f1d80851512c576947f001fba8582238002849f44882,
0x7feb26340b0017e26d7fa7512abd5919c8f00048225bc761704d91502a34685a5a358b26d5944821,
0x88112462af69467a915968448002146600b500551e1f97f8320a1e71fc487ed8262eb36948fa3482,
0xa3d9f1962e564e40e80012289a2e87205e72f5b384542449700847e7b9590d1d667c480017e26d7f,
0xa268ba1e8d205e72f4645c01d7b81d001fb6098b41048662209e17e604c17611212c440e9d679ca3,
0x500550e8896f1d84544b029a530e786601d5f89b25512890400f04a79de5941a16cc575082102c00,
0x1752d14c9a55a264396d03400881ec030004190c585681b40d57e0a83a1296df07ad6f5940b031bb,
0x1ee4d5d60ade40d01d001616ec1c07000a5a8b5f89b2540c66d14585bb508bbb01b3940907745e,
0x6c4f7284a36d9dfa381d5c557085e70f42b87c4b111d60c21b8a81d0004187cc54610d694d456421,
0xad40671994601c001bc3148e4619c0ac000a4bd9fc1994e248784a7940e0ce2e084005085a18a23,
0x35980317e6281c4512438962075cd6fad87604b029d6a39350c1718a21b085e706c411027f8902a,
0x6c65988439034006ed4260db39482b00162585240840096df07ac0d034007e19866e8b7fd7e07400,
0x7400a5a952709179c0d034007e01d66d17044000351766ca7030fd0ad342403b776d30441350983,
0x6042b3f5240359907542735be7604b759355c540155bc4b9fb6080b000bbb00626c623165284989d,
0x451352593653da203400af6be02c745796682a0e84a1699e887e5650865b7c1eb0441c45d2766c0c,
0xb18223913068cd8d8110013f52d730840d5795f4780d0020a1ce5b7c1d87ad6f3084b759bb43571,
0x2141c001f4911a1791e512dd64d536a3e97224357ed825fe10ac1551d81c0011e1b2d75960f605fb,
0x554321da8e034005f981448b840a8e074004b1a553c1c5f9814488075935a228f205e76858d9e155,
0x939bb6cd4db3ac9b2ecd0455f82a0e84a5b7c16507082075f46914f69518455a2791e07ed7f62e8f,
0x1b0b857e0a84a5b594114b1a553c80685d6a3d3504400208bea38110000d1d1064306d585707a1ee,
0x6859e795d612e1f098257842b002c9b2c1d0015f5be0a070001d1064307c851615c1e87b97e60512,
0x75830ada453cb7695a27943675935a3c8b5fcc0802596f02377645128110011445d2c311856954f,
0xb200d046161b55e020000453f52dfa7e173b31810841c479074355e82a0e5c5e87ba5b7c18a15103,
0x7ba748c5022f11203400851af6b1155cd6c7f139aac9259d10320684f40b00008b0ebab12bb02ec6,
0x2a558538ef65d2963ca592c21000ec649742b0f6074003f8f836811001fc7f99c3ed967286f4fd70,
0x22a6b04a3e5fa876640e9762250cc29d8382fdd69201e3901d3c421b04e047121468cb6d5de02c00,
0x671a56bdf94f5020dc2e795e72cd8b44a8a2f0684fdbb701e87ac2a026560459670a303780f775e1,
0x45df6fdb750c473081100196976304e40f785783093fa79be44521779b50340002db30356c45507,
0x39020a401d084f10340d0025d6dc209202b00026088220006f7281e002c13811c4680d034003f8f8,
0x795e72cd8ba2868045968c00f775e1089d60ad395e0c24fe9e2d1be6edc0079e870912918338fc8a,
0x636b21bd3f5c1ee9d03675a318a59f4f4b3211b259deda540e02c0045507671a57e5fe59d3d0dc2e,
0x8a40d0020b8582c83e1357906431615eadd02c0d5cd6c7f1fe4e4352481b671e73ed96728437acd5,
0x362288c1303400429106dddf3681100106430d55f9814480d852ab6b1674400d0021145a875c00e,
0x35fe8c16c06a1303ddd7850762df17adb70ae48794460340006d9c79d155b1fc7283110deb04579,
0x4553d6941d001fcaac367b86f5c13f080005b01a84d151f4d1672218c0267840f074007599f4f468,
0xd5e595cfd684110000d12dd8075074296c7f1fe6dcea7841b79d3d17c11034005e567418205b01d,
0x34c4d9d036759126653d8c6292f80e7b567429106ddc777cdc1e82fac81d0013f736017e0ba605aa,
0x1106376042758387ba4f5c0097ad3fa79cd034007f1fe728437ad9c454111d10643161355707b981,
0x4fdcd7eaad6041d001b20341d5b11541d9c7e57959e3041a9603a2288caa095e5a4c3285e510b20f,
0x6bdaa8fc34000be2e23f6a80c10df1776066258b84eb00b02b001815f9129c0210007cab58108000,
0x84210007c0d00c03000a5999075785c1ee080210ad120d00c10e9b8180962e130b6569ecd707400,
0x84c2d95a7b35c390018108512458370000f069dd84df1351e7031816351208516852b26bc2b00178,
0x5c1e87b81d7622472a53a6e060258962e139582cac0b844a7b35c0c0013f4581e449f2a6e060258b,
0xac0035636806d3074005b11541d9c695f95e5678c13d4190c5842ba5820664370d00c7c5dd0e578,
0x584111d15e4fdf896daa151030440043214aac216b1674fc11440581a13d044001bd3f1d106430b6,
0xaa05f785b7034000340c7f1fe7299c10deb45573075810ac11419791d15e7e1aa3f57e6b2a803000,
0x605f96e304415e67167456ab5b00d00106451791d15e41d0a7e1fa5b1fc6a9a4604fd95d7e6b110,
0x8c18135c180d2967c81779c280be7b0440003561b764e94170241dd4fdf87e9aa604fd40ea06b054,
0x45065e47441d3f5b1fc0780c00161b764e942175c13f079bb6f9fc7ad6c7c11541d5e671f959d12,
0x83e13694d479d6762c4c79506a7961079bb6f9e87ae064482a3780970981a42568f819030000300d,
0x19dd4e45f030006f873760f78a04b759c267c30a680d0000c4e53b5cd7830a0a85d1541d3f5782c,
0x6dc0d001960317a5a506452305e47457a0a8393f035f87e8876a9a4604fd3de576b0544351096d73,
0x5e47457a0a839f87e9af69181629012dd996b25707e9fab89179da25b13d1a18e1dd1380139369df,
0x1a1399e5060007624333c110000d5e8fb671a57f93d5b1075e56743214081ac1a0fe0340041914,
0x6258b84cfe2719908400390e679420001ac3f99104443918180746a4e4c21e61707c008d6380e01d,
0x84cfe271990a80091a41084004fdbb6f9eb449f17758107df20e0bf4e46a8e020084119184307c00,
0x3e0fb671a57e5fe4f56c41d7959d0c07d785c1ee4e4381a82a90421819c7449810823807c006458b,
0xa58810ac005cd6c7f1fe4e4316710166695205f779d3da65a279472084003ed07671fe5b0200017a,
0xb516349923268f24b64914037001a2796891287289139255e85c4340013d4eda2791e5a247217299,
0x58d2648c9a3c92d924500dc0000ca9539cc771a7299bd9243a0027f9f42d0e4005d0ac28838000af,
0x2983800180631280e0001dd717a1eea1e33255815f98a890067c44a7965b0e0af0e43772a2f7f03a,
0x539a70cc33001ec9fd8a0e0006b038115e88ac33b51c9a1d805f4fc0cc0091e2e6058a560387724b,
0x3598e801c00d0374e63b6d03109c307f250a5c06b5624b66532a4380ccec6b5a8768ff89d8c09c00,
0x9cd6671a56bdf94d0380c82d94deea6a245c4064e6506d00b0013d0ada50ac0024481a5830001e7,
0xae9753c00b0300d07d06451791d15e82a0e8493f1cdd86f84b25856758f7081690850d6643079c2b,
0x5c5e80ec0b001eb8ded70200000402721cb739d10100802d773c2c35d4040000bb0cf0b16c602c00,
0x501d25c5e86ec1f0019866d954000d0000a01e9403000a303079d7f808087c43f10e2413c0750256,
0x6f9717a1096ec200001f6097f48113a518132856749403e9bb7a17107c0080808331223dd126fd81,
0x253032562401507ce1080d860a02020cc22122564ca689e45003b7a17107c0048113604ca74940,
0x7a5d273420001d87284b7580d07e247c4900805248181145e907c00502375c5ee5fc2da525602820,
0xa86545c5ee2b42d77d096d82b001dd784906da50425b309c0080c320a1e763ab8696b6ae4e808400,
0x4d5980342879d008a58e3856855559425a26dab408000809825fd20a518136c9f0846f50827178b0,
0x6fc21001074356202c1f10deb0ac08b5d825fd40482945c5ee604db27e4e0da740b5d677c206d231,
0x18143e185f998a302b001d266c2181ed76fdeb48843125d6331ca0c63a65421001824811336c21,
0x1be5085e6d9e10d000279bf5890a0cc000ac214418281ed76fdeb4883f12494331df8e54218021,
0x32821508511be2408400178270840008173500210cdfb2398248113335eb0d109585bb5085e09c20,
0x509b677c2d7ba4f15513429825c5fb084004890944961084c25c5e8939bb6cd42084007ec8e60910,
0x939e00b5df425b60cc00085405ccc243602589717b97f9382d77e8c07c6f509b66cd0907c00085be,
0xcc0007c33509be489096fdbb7a1403097107c000cd40b5dbf7ad220fddf6d833000c2589717a1ee,
0x7a1ee0da740b5d697833330086097f4828c36d98a990067833001094496821a29a99953a1e5401a1,
0x2398206de7481134418e36c51774ca61ab804ccf87c3700033502d76fdeb488cc0d0005ccc243571,
0xa9ab83a1a5ad838001420d0375ccc2436025c5ee5fd820d9d6a3120660db402a6384370014054207,
0x67839000385ccc2436025c5ee5fd820d9d6a3120660db402a638438002072398206de748110638db,
0x8e81f00173309625c5e87ba4eb5c369d02d75a5e241dd0e52060a3710dca8e9950e40036cada98fa,
0xb24142ed2f4cac166820000f05d55f0801f0add266e030c8370e0340e540b5deb10c49759ca0c595,
0xe8004bd32b059a0e000b1034b1e090808950c20000c25c5697ba299d03700182441995fe8c0d000,
0x10deb0dc3a08167a55996612a08000080384e414080002ed7469942b0403b6580145e24391243cf3,
0x6d9df5f82da524f2843a0012a661e9055815f80624112a625028e118bd255a43a0002b7499b515ca,
0x6051243dbe5f942a51b677ca10b64f0f40057d675be9566501659ca0794255dba0e99b7a5814490f,
0xc00066c3d7a46f079be76196425127c901585bb7a0db144a70b599892919ec0c0c1e79582910000,
0x489097ca2412d013ed615a1bb7a2740b5df329995c67b50e3b0c1e71843463a2e4f46e689e595023,
0x1427a4bb514380dc1469d7655d39b0403b65801490e4417d6668c00c001bc1e6f851761dd65945,
0x670200e84000d814490f481be5f942a30bb665980e118054145cd3950c5200c0000dbe448db0c003,
0x5840e00006242509582d0664f8aa2f0c5d60384b09a1f054004812b3213d050005aebd7f1fe07d77,
0x52d205cd828080803800672c6666c4461015cd7b65939055dd04c5faddb288c988bd690381749650,
0x3e011044003c14b5d41f000c25c419001814490f6f8cc1517e326a0069fc7fa8c06de7038f05d55f,
0x88e560401779e380a19e9ec170017b5e90745567671a54f411a6db73e19670a3f044001bc1e6582a,
0x7e53da6c326de974882275967272936642505d963f8f82b8d894017002308fd696e5d83e2246c80c,
0x38007f16c06817455185a5992729159d226dc61a6eaa8bda2791960a51b959b97600a05c00671a5,
0x145dd0fddf0641fb1ac44e41105c6f0784924dd875a2465a380c40c18656489043e167624ae76e3b,
0x12493761d6891968e03103061959043e1892b97a8ed2276d6704400039fa6f909449616ede87acdb,
0x40005e9696d122951670489c8bd996581705c00a6eaa6941e001183f9a52b93d940d805c001bc1e,
0xfddf4e4117f16c0681e6dc1741d153e167671f9659b227032a5e93089d6096230401d8f896235d8,
0x17d6787eb7a8898225b20ca2f8863d03cd26113d9707103c006f83d42512585bb7a1eb1449f77419,
0x7e9814490fa8218338cc151d87ad7e3241a7f1fe6928c6701b79d99461015cd7b65939055dd05013,
0x7d7557d73065e8045fa0418106912480cc6080880803001be6ed09044007eaa060410002c6b1010,
0x79e911dc0f001494f1a2791906350f0380066d4502000aeabb5920f8482c82e17578034fc0e03cf0,
0xa548c9d036759668c62965808830117a40e3851b03d8829ddd2480609c0300112481b677c681e42f,
0x402721cb739d10117200ec33c2c54cd38b1d6b5ddfc7f9461ad9c5ceca461154ed995c5697a1ee,
0x5186bb1d88775e11c173b29b6425b30216f85c79b76600180800107855717a1bc0f2699683e02000,
0xb69715a5e87b8119d1e98a40d03c006400eb0d33021fc5ac08001646060f82c2c03800b15385213c,
0x7a1ee045bc9d1e98c62966d953ea3a6cc43939f59a58e79cb07742e82c0603c0059d6f85e950b213,
0x7a1ee0442d77d426d9096cd6193813002c3b15334e1461aec75adfc7f973b293b03d078550d5c569,
0x4e6956dc0d999f67a58b6fa7b05c00045e955c1457d67092952240d72815002d7835d38658205000,
0x89828666e6fc15001399c4220019b6540d4028c13820001e98e995078006f9b65081d0015f59c24,
0x7bdd899a24030170016b7f1fe055eb7c43f10c49775df761d672a240c40c05c1d425225841e081f6,
0x12dd69585b9c99e24c967f1693d5009501804a2e020006e6583ac22001d88900c030007da7b6258b,
0x3d6483e120b0db82e1704c190553fb18116f8517adddb11090fddf09139585376dd2205c227600c,
0x490d48107639895c5ee4eec30b60f590120016f072170b20f84d6462d48048007622494c0f00008,
0x624170008905567a55989b42c83e13755645957351815002155cc148360b5960f0b015001575cdf5,
0x3c437ac1555d737d41748107645895c5ee4eec30b60f5900f001675bc1c85e950b2136618ba153b,
0x20d51ad77ad6483c3e054005cd075c5e87b8c70b67483e31592c30bde736412521f182c7904800,
0x5be17b282c84d3b756da5c475986dd45818002c357e12590170012004957056c314a0b5920f0b012,
0x7f00f04967a55987a417061645fa0fa502c0b43f85deb93d6f0900a7615722408002c55186bb1d73,
0x7480d72843225eb03c004fd575adfc7f82b7480d72843225eb028000211243dbe075df7853f5096b,
0x98db7048006fc0f7e8100381a7f91206de7330547ae636f0890b4f40ee669798b03c005adfc7f82b,
0x280f7a8185ac2b7499843c5177537028007e81003912150120b5df6de6662c6897a6e240180024f,
0x1ae0cb1d6b7f1fe5cd6f85ecaa542c84d3b036da5c5697ba299d00a0016483c2c2720b85d6f09139,
0x82e917c5dd1a05e48005000351e5e5481136847b4f2566400507a24228050016705c0ab15334e146,
0xb02d0252036d3c684e87940500068362919787779c160240083e13059e71dcd663a877d44302405,
0x2e69106de73598e959f501c3e10e2401c00b15334e20cb1d6b7f1fe66eca9d13b8a40d6569540005,
0x151894fdf55adfc10c05000077e81003868480070016b7f1fe0ac377480d6559ba568c3e80958513,
0x77537018005cecc8550d41d715a5e87b9bc0156483c2c0b60b85ddf01d3b815b7019dd9992244c0c,
0x331894fd427cd6b7f0609d02b10e2f07805001ea55d911526601c000b43f7ac120515715109448c6,
0x3e10c49759ca8903107820018000160d519395920f0b20b019df6dd2244d0a5a407b5c157addd,
0xb182c82e175adfc7f82b748067ac075ccc20de15435bc035f5a317f01400051ea55d824826e14407,
0x74a314d59b018337d6690a1e76098e480db2c155024001449044a56150080000802805b0ec45920f,
0x4d40666e690e4b202d09035688a40800008774097e80e44920331827d4080016b7f1fe0ae740d9d6,
0x14000382b4481d024005cc19309e87ba1543413589bc0b5df814084fd425adfc7f82b9d036759d2,
0x14f0b0c175920f0b20b85c0807c07501eb5adfc7f83f10c4977dd67283102406079d233021489bf,
0x7e811701eb7a83e775899b8060000e4490f6f8545f8100481a0b5dfa31b79986844c0f061ea01800,
0x14005917583cf00b20b85d770913f018193096f7a0135e9bc435fa4240e3310f7d593018004e406,
0xa29397890361dd44c23292698b843116240180000402721cb739d10117200c055ec06b0cf04cd77,
0x7741ea1588018000b82885c070002c85c6909019309e87b90db5d690b4369d1d6199e479e314d41b,
0x36290040001a13b69695c5e87ba748c6290340779c66435188416f7561720dbc1e5497d4937c443,
0x16c33c2c54cd38b1d6b5dd667f1fe5186ba5573b293b01a0b2482c1e613982da179695c5eea0674,
0x804014015915e8480100001009c872dce744045c803
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 991 70 0x340000000000bff8000000000037f000000208000000008000000000000000000000001089800800001000000108c81010001000808081881808c1101100000001000000080e000a4408040a40b10001000001040000040000000000001041000004cc00000008c080040000000080c8880080c0020044000c0800000c0080800c00800880680100605000721148020a0000002800000000000000000001900018000010000101000408818001818000018000818404c011420c20000000000000000000000000000000000000000200000200000200000000000000000000016004a1000000000006060000066d59b5020800800198019892d0004004100c0c0c8b4c40000000000000004602000000000000800918500000000004040451806680230046008c0b0c920076776702c92c00ddddddc0020000005dd9d99dc40820820a2599dd99ddc404000492492c824924824822077666ce080880081249019240049249600041040003b3bbbbbbbbb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010000000000090030000000200000830501181998d1081999991981c1d99819c845c0004111991c901108458000409845c40401c0198589019909419880801119818001419891811981801199c5c4409dc18443ffff7efff7ffdf7ffbf07
      ((Nat.shiftLeft 1 130, 0) :: (Nat.shiftLeft 1 126, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x90523c3b12c4f14c59bb93e53ad8423a9ffb69840031b6171cc75846199348d230000485e1982804,
0x9631380a3d0641f7f8d5bf583002218f1847fd4c60c0060d2348c00adab80bd850020a80a3d63dcd,
0x7f27a1e8008863c7fecb0be4f10a377363f9060a6100048dc0c3b1260dd688e3f54a0a74e4a8e433,
0x9b4319a26b6cd486c58560f10c3984741d654a238fdd392a0a0ce588e41f1e9ff72a028f6e14f429,
0x9ac09945d010952ae1d3929ff0d258b241907dbb6385681afd6180094eb76ed8e160565518300265,
0x85c008eab70c993001d688e3f82a39906028e9865214b6f5b39a18e0c858add86001b160c3224e68,
0x429444402668b2400ae2cb7fe190014852dbd6ce68638fa1625164e028fdcd8dc4201eb8b2dff,
0x90602c4e3ab2714c59bd521b160eb80c8933a9ffb687a001868863c85db1866c98ddcd8fe4182986,
0x85c0061a0666e127d94956140384dea6e170025d97dec618000107a619c6c3a238ff10c4a0a63e39,
0x91de67a99db2c003c2c22999dbe9ea91c27b2c007a4a691e280a4519d8a600264b140a85e6c95e06,
0x9fa8111f1b000f37267db2c319caf50765e0541f9da81146287b5e6676cb00274b2e2b9ec518a050,
0x8b1e001595cdec675ea7b6475631dbfc310eefabfc00388e694f1d002729d031c70007a9ed91c29,
0x1a371dc9b2e378f67d9e71e675e68a0510aa76c7c007a9ed91ee75e8508ad129f8f0be82a8a2c2,
0x71dc90c6cb8de3d9f6f59e41d973208a1e60899db09ea91cf08ac503c0001442a9db2000313c5314,
0x9e4090aa2812022b0acb001b1b140a1625181a5a715d873d7c51599164bac5b1cbfcf370b1468f1f,
0x9f0518a1f379d9dc7c00969c5761c7725c2bd59d0765c979ed2681f56a817aa470a6378f6e71422b,
0x4ea047ee2b9f0512c228675e79c8007b31f96acb715d873ef5676ff0765c26acb002094ea047ee2b,
0x8de3d9e4093771e4ea72002094ea047ee2b9f0512c228c7de79499d7627c00031b2e52715d89ca09,
0x18fc5b14c56729f25a715d873dc7c71ec676fa7b49a56aff70dea91dc9b9c3b0de58bd41fa0429,
0x5f31c3f62b7b2056764925dc37aae7b2c009ca0a47646925997b5c37aa4db9c2d9609707c19bfa72,
0x761cf71d7cc70583f5ecaed9d375ed9f8f00011d666cb8253a8122b144b08a19d79ecb0025a715cf,
0xb99c5761cf2fb1c6757a7b0f0001579f1129699d76272000f055e7255546b2d8fc5b14c567c969c5,
0xc3b123c1d05495570dd39124a7a82d9601f066dfbfa0a63f16c53159c9b1b140a2ea5152606c765a,
0x8deb89e44c04297b2c00785eab81c2566f77b27c001d67415274de19282d9601f066ee9c80048dc6,
0x6c6c50285894606969c573f1c5167c50e4c779f37f1e78a0518ae05a344d3cc08912475dae0105cd,
0x3daf7002f7708f6b816f5f01231299bdc005daf73225e0481fa52780aef70025cbe831076f5bfc00,
0x715cfc727c7b14356a4c779fc79e281462b8168d1364491c438ea020aa7abfc3b0f2f5bddf34e93f,
0x8721e7b61e002726298c7b6cb55ef78253a8122b1462879d437aa47142379edcd51a893decb0025a,
0x5040385a087ac00795e87ad4150400862297972200031076e9c840011d0992b1f0022a8cde7c7800,
0x620e0526b5c75c5b79c2c93236f9b25fd6d5c926c940075dc470574c90007ae1b8ca3584f2300322,
0xb2409946c4b0807040d003ec5b95c2c93236f9b25b572348b4679a25ec8923ae9224007871f8ea02,
0x83e926302b0d436972dfbbc6ec954f548ca380731d6a4a6592715cf809fc18e3a11e4a9e0439ee75,
0x5d9ec1d6f8bfef50ec8e00209225b181a51b140a2240055d3a8122b1445a2c0f28a31e82a2e779e7,
0x96230790f2002ff2d0d20007554940a2c8777ac964ab880a3a8f4111e29934000bd6f80ecb400159,
0xbe000c7d0992a304416d001f37e62d3c8003c959239f37e543238003ccd0bd4d2799e98a2471443d,
0x7b6308b4518a1e723800239e15b63a80988bd08b9282dbe258bb81923800b7af470af40002d07e58,
0x23a2a7cd7cbfd8c8cc751462bbd4d2814317b230c050f238007b5e78a0518ae30816ff0020a2398c,
0x7f2028f43796278057240022abfd8c8cc751462b556051ba30b7de496037c78006c6c50285894545,
0x55dec34af892b1e82b256298c7b6f7224001d724785098eaf48088b6232500140548873fc6e64adf,
0x298007b0f2676f7001577b19d7e4f28c13a3f6cb001edbfe2d23800c430eb2e1e2265a715cfc708e,
0x946c502acb0025a715cf71f1cb2db1b16ba0285894545bdd593ccd39f5f6675e68a051c822b8f4a6,
0xc3a1ec488e29a0a8aa338162b144890018fc5b14c54a6826cb55d3a8122b8b8b083d9d298006c606,
0x81a5166716c53157f985995c6299c0599553ecf00026ab2ca6001af992679aa6d6e5b36388948cf0,
0xbfc007b4ae8a24c79dc37aa444f6e074d27935a3599d240cfb95ebe07047422a4ac1ecbdc006391d,
0xb15c0bde46291d6afa4e9249f74e44524fbc799d5a6ff9949bbdc00761f695f1e0019d5a5e971657,
0x8a051c980091a075313b7026d8162b71851a42831404792a7b10f25001d6555c074267bfc0082859,
0x3c0005195579e287026499e6a1443eb16f802af6c79a37488a23eb0b99542f727002074ee0579e2b,
0xc9dc69966d0c43b0f6689ae58702efa6c19532f349c358a1a35b166145d240c8a24854ac2e6af8bd,
0xc53157f8d8af0f000148539b13c1bb93e53ada067fb18c4f15c5ef7bff257b7269364c70dea91247,
0x1bd6ce689a98e96831995c0475c571969664003c1bd6ce68638319951d8259952d54c59b115a37,
0x70304bde650c66bc6246675d67a644925d3c9c007b64c7aa4491dd30f65893419c6000719c55a6f7,
0xc15c099267be3050024f945bb63b28716f7551c0162c5ca0009966d0c6687005459b280020a166c5,
0x2aa47664003c1995214e9b1b1619d8c9effca3257b726937059966d0c66b70318c10f0001c6716f7,
0x9966d0c668701b359948538e86c5555a5853aa536ef16c5315355fe8de6c28999676fa26b04001e9,
0x94c568ddc37aa4491eef6ec29b81d3c5a5ac520981b159fb1b8ea9d3545112a2804ac19e821b0400,
0x96b148271595ac1675e920647b04007b6c1b0400b14a61626c551867170500166bdd555a552268ea,
0xc59c0c52f75a715968568dcd88254b6c4d5af2c100148539b1c15c059af7555693aa5315a376ef16,
0x5248dc9c00c39d847710c4a5a63e09c594b553146c4568df15360d5af3040019bc11c6b05bd6ce6a,
0xda89a49deca4005572793b2864869a76f045c3ca93270025cbc073bc00023488527280020284988,
0x412447ab2b0018c9c9d6b22d8c9f29972f01ce12561f97925838592809467cddeaa32a0004f8a049,
0x136449ea78bbc120de58c86ee0642eb232d001e1729ea91321c82e00b808afb2c002721cec85615a,
0x7c6eebbed80de58065f1001d67358acb800ca546971e777a28074510aa2b9fa04102a7cb24ca35fc,
0x7c4008254b551b181a4f945c51590a8dc458eb2a7b72eca72d9701dcad8a8086921249936a4785ea,
0x551513d9db70a49502ec8162b9ec0bca8007c65a71554546f53d9db7081d97aec7928d02e37a2f2e,
0xcbc0013f2c9732c0018c75b2a96a098314b55249bc2069445613e280d8499ee923ddde51b2a001c5,
0x2098314b5524c6c60693e5115a377aa441163acb9d362b2c8a1e74f54649cfb3defb9ecbb81142,
0x931438162b79e2814704001bd6ce68638319bb0448df1ca9edcbe5a71554544fa945db9320ac99f1,
0x9633100155524fbcc000721d09aed2114448ea3709e5cc84142603a396a4cbc00c82768f429ca800,
0xda5c620508dc737f02956278297320024e925e176df649dd39124a95f307432f9ad882355879095,
0xccc00639bb93e53adb32927317d9fe9b3310020a81d46531de8162b7426ba48518a0319b8de0b290,
0x714f655331001b37c668994317c4005214e76df649e6c8260693e51551bbcc2567426b0cac8b6105,
0x26ccce0c9273300310c3f07225f15214e6c731cce495015283332946057426b9b0311126561a7b,
0x562c838a530cb33003336e25e831e174e4abb4199ae738254bb6206944458300092552831d09ce0c,
0x6f5b897a50645e476588ccd52569d09ac8dccc00785d376e4abb55107c199adcc8dc3123665b26e9,
0x6db34785d376d2792a5095dbb94f307426b0c445b60e5c86e99781f8300092540cc9de81695cd000,
0x7412499e6b6d9af1163a4e9899a60149000785d392aedbb81d07e6b962729b833cc000833335214e,
0x2260c0024950152815de742679ae926bc319b8de6e59583000cc5217c20c6d7309254054b34cca51,
0xad336001be6c9ae5973500321ba65e07f3300257cbf2f0008d561e425658cc400833306d710c3f07,
0xbc335cdd317ea229023e82286001f47dd3e922867e9fa003362dc539019a505ef6b737001656fdeb,
0x728699e946531de33e86a807305158b08a58acf1a1800a19581ce5c12436a4a86000a57922ba8849,
0x778bbaa2a20018e6f548539bb93e5339498cc8320ea3a8a15493ac8415c5b249f8ded8a93310a588,
0x12735cdf362dc5390141671ad7bf3800131471fa90337000a57922b962042558872a763dc5251ae5,
0x1a720a9339003388ae92a54518a0700da5c56073ce000ce0739704f12628ce0005617a1c0bba5efb,
0xb22d841739001867a60981a4f945540e0451123a8dec80a6a2ce58822331a880072a7ace1de518f7,
0x81a51116c8a8a0a519de8162ba4a95144a58a0700da5c56073a880093aa2a88009b20981a5155045,
0x6ec37962f507ea20033b93e5327ce5cc706cec006ef0622331cec0082b3294546112059ef3a00186,
0x778f751b3c001c555151825e9708b4b8c1d2d0005214ece5e9a89c5552093db3aceec80c8a394ef9,
0x94546115de8162bb229529470562860033c969c52d26f2d0008254b552069445613e280d849a4a7b,
0x28f31b209fcf4005470042b3e00332cea51148a1c033d00310c3f07a1aa26f5b32d25cbc07382b32,
0x28ca4be5460de5877820a673b001bd6cdb89725eb8f3ccf73e70a2578de998037be50a2865155306,
0xd00a579296d04005617a221e36229aa59de14546a6069d000097d0e78e58be437cfc0055209ceec8,
0x97dec78e5897a9a0dc1d1cddebb9665186e2933fbe64ab2103d0800cf2069724f944730e0458eac8,
0xce80071742d0c008788e829468ce058ac51d04009cb41cd1edc13340033c74e5c9124ac8741d0400,
0xbfef7599693ee51d0a06cd000cd343550f6cea4974e44929e9ccf3bcd00082b3a519e78a2058ac51,
0x3427558962dcc8dd99d10008260693e51551bb114448dd87656c819488ba7319282ed0c00cd1c0,
0xcea49785d39f24492adea1a7c0030dc3f0f001b678334c3743d11543db3a925d39124a7a733cef34,
0xa48518a0de0b1e70da5c622901cdfc0a55a9e0a59f000785d39124a7aaa2ccea200186715c2550f6,
0x97188a40737f02956278294a50014853b39cd310c3f07c3a7c81a5111237a8a4950152829de8162b,
0x52d5481a5115a37116c82964974f3c912f07aaa20020a5195577a058ae92a54518a0de0b07079c36,
0x544f67833a925d39124a7ab3dcd000c4182c39b3a8a5a71554546f53d9c20773ab8e497858200209,
0x785d392b3338a4f94c9f0cac8cd0006cea2cd1c542a2578e600def945e477a578c01d3a88005526f,
0x911820030d4751d0027c6f5826e25c979e4cd2a2c35c06cd52785c3b8d82002a2656a20008d5615a,
0x111c5ca65c1cd58791f9aa2a2001217c2738254bb6206944459f000d067299d82475247b70474dea,
0x779f3a8986715543da8bb26c80ca536eef50765e7928d56851142284369079f3a0020981a1294554,
0x7cea2619c5550f6a2ec9b203294dbbbd41d979e4a355a1450d8cea2002729f1f15214ece5f692540,
0x622028cc4d09b20a8800969c55526f546f53d9f67081d97a8bbb1e402e8dcec005214ece5f6501de,
0x78633a2c4dc9c00a89bd6cf3b8254b5520684a4f945c5158458eb29972c81cf27561e496037386ef,
0xaaa2001bd6cf3bcec008254b5520684a51158458eb299701d1cd58525e4960871b837622eebbe02,
0x9bdbd71625a8800a8b27ced4853a6c619b17d9c550152550ff21c6e3d858622fd341937f2f88ce78,
0x6fd50cec00a8b0fc41217c27c626699c9208261e6214b8488d21d49c9c00cea1e23aa27c27cc9e6c,
0x54578509c57871f8e9e6982edb8e020dc6e6230223558cef236f9ae5897e4a9267d654cf400711c1,
0x6c699af858d0f444d8c26061d8b20e838004c51c7ba40d10005f96a4d936001be6b97e5a936d0c00,
0x80988235584120e52c58afb436fb4483800d0d7e581ef845b000f43001ae309818757084743001b6,
0x6f5b86ce5e9a9e48b630778518a23383a259bdc58380078f3d782edb8c6e0664aced525a5098e856,
0xdc5277af9a2d4640d6db23450020e53a6c7833d97aed78c6e97d697160e0001d1ceee5986ecf400,
0x5505864f46a69e478e305e8512363362202d1400775de57346001c515a5f7b0bb78e58cfe4ab969a,
0xdef94451791d427a745001545445878193809882355a5616dc76c8cce4a4134700148539b678345,
0x2739b26f42a730021e23a0ed16739b26f42a0e003456f5b89725e791e38c0518a233d1dc542a60,
0x717005225f6d9ec78f3f92a9a74dde50300001bd6e10a9725e791e398037be51791de95e30074f00,
0x6da9aa65e478c1697d7a7088db79881a546403457f3066ece594f45002789e82072ac8a2ec9d1400,
0xd2146d2400179ffb185e000e237a93d20009270674e4acc73338a530c83c8a2c80d870a4f4700148,
0x78dc298037d1f49a2e8d14247c0de98380074e44929e9ccef9c0ca3b22c927a375c4271c05e6231d,
0x385de1458851a981a7400020e9ca73c015454569d18f6161e064f456f5b86ccfa9725e946edb8de4,
0x944561163aca65c6e07353966d033d78540569de7929a83800b2339783210ba440e34079258a6a96,
0x95873cf55a5623078451c8633c760262340001e49603e8ce023bd88cf400c260e8254b551b681a4f,
0x792338c051d140061a5a6f586003409b26f6f5c596b400020952d5481a4f945c5159bb1163aca65c,
0xd1400622b280b4a0023056958145e18cf2180b1d6234900186715545a4581b88764efd6201d97a02,
0x2728788ed03458254b5520693e51714566ec458eb2997073d25e4cf658d28e1555525271d78721,
0x97a53076f56f5bb5234b0020952d5481a4f945c5159bb1163aca65cb2073d25e4cf658d28e1ca34a,
0xa340bd00008788ed034a619c55505864f4b8c0513f633809882355a5617a7871d6f6f4bd0007933d,
0x741f97b4d001bb39653d30005015aa2e8d2345014628621e780a90d28006f5b3bd6ec076e37868b,
0x74e4ab781fd32f5d0000076f56f5486ef4c94f210c9e1b228bb274e003405234a785d392aded32f5,
0x38988728699e946ce1dece000a76a40eb4d00273619c5551513d85870993d3a5e79340d3548925e1,
0x47240a45efd3c002dc53902917bf4f000bbcdee5cdb3b2dc537ae40a459c7bf370004dc834e00158,
0xcd546cdddeaa204d3f504c51ca2291cdc00cd99c2dc5350640d40004c51c902887ca880034fcd931,
0x8340088a408fa08900004fa488360d000568273981a3793e51ca5e90a5bb1163abc34d9e869d3a28,
0x6f1b763608966717120d0020d92240711eb8ca1b85a08834005059c6b5ef920004c6407e9f4aa20d,
0xd40005214ecdd8e6ef4c262530c83a8ea28b22a41a6c94163751ad80a5de7da7a835be6ba485956a,
0x81a4f945bb0e045ca63a9734db2073ce166792583858872b37cdc006f5b363af015a09ca65152e06,
0x7e873972a0ca5fa001585e8702ee93bec36cd7364c5fa901fa00248cda402df360025e8360d00209,
0x63a57d3045b22d84160d001e97db37639bbd3253ad8320ea3a8a1feb22a4685ca1a67a519de835e4,
0xa420d00249785d39124a7ab3393b505214e6c60d7eac915ac86383294dbb7e8008ddfa0a5fa00339,
0x1ff2393d779fc79e280aa7a099ca91247a2c2510697af810022e0bec00972a0ca6a00027ad3829,
0x76b60ca3abee1e9264d785ca7aa4491eee09736b2041c822879d464f46918298cdc000b41996336,
0x8260693e51117298ea5c0772d9264d785ea912eeccf360bac8cdc008088ecb72d0018ea81bb93e53,
0x1edce08ed42518198ea81bb94f2b0cb2b00045ca65ccaf500021e925d3911eace0006298c7b737,
0x7ac038ca168217500131901f44f9757c975001d392895621ca80946835fcd48005695849dff68751,
0xa420d04333cbf4c261757cdf9aa259001756f9ae921655a9bc6dd8d822599c5c45d4005d648901c4,
0xad8328e9fed45e4cf6589ca670fa28b2259911d31068b96400d494054a8b778e11064aa6988809fc,
0x178e26205e001e4d4a58a80005028b136285d57500244bbdd30de58569e49c40063aa06ee4f94c73,
0x7e85e002598260629b2793e51d16f46ec45ca63a973391cd669c5e95d5e1cc1d392b33d3414a8158,
0x79d464f4691829896400631824927299d8e6ee4fcca49785d39124acce865d400cdf2b17a1e9ca67,
0x9ee7611440077210de5814628bb82e79ec8a38191000093e53ad8328e8259672010408afa8600228,
0x639548268e001869b1860005ed05757b7047aa4491de1b81d30a58a72a866ed8e81b3c14a51972ef,
0xcf25c52f216c60693e510b8458eab8cb0259668e001545460970a5aa80005214e6c5c2a19866ec40,
0x18e96a0952db181a4f94445ca63a9732d07721936ee0bb36b232b0034172a8e6f58ea81c596a09,
0x551513d9c263ae06f412522996c5bb042b6cb000786e0a3b2b715c25468e0032b6f54861b376c72b,
0x1372d0024491c29a3a495015256b04239de7f1c8a2e7a10e3acb32b04a99042c609c639732b001c5,
0x239d374152cdc000c6659bb2bce08e9cb5074e51a2c4110ec8cbc0062b2bcac007a940c11e78a28b,
0x8a0438ea7a1462bd35bb638f681052a9ee004b4d0024fadafbd3400616fb93e510bc0aafb3c00338,
0x106bed4c0010c479db520008e72a7a7f1464f6027febdad80a945bb8198ed400092540a2dde79dfc,
0x6c73762b4d786e0d421e935cad4a3ad4dbb63a069440aaf82f0ba6eba6f8d340093eb609659c8008,
0x9966ea3b54002689adb3521866c7536ed8e81a5102abe0bc2e9bae9be3530032f9a26b6cd4853986,
0x779fc10e3a9eb3c9972ccb000d3741c11e174ee0629cad52686cd48619b1d424dd4a3ad4f4d00031,
0x91c29d372b9a26bcb33762b2b00031cbe659bb41c132b74f2b001b35214e6c5c2b81e192540c128b,
0x9e829cbc00ce1d323b2d0018a6233823b2c9ac8d569ea74e44cb000cddd0911527ab2c00237cb644,
0x3111265946c901c4cae32f87a4d72b3c0a63d0aa59d34009db52022becf000239ff7293d7f279,
0x996c9cf00087a4d72b50996c99663dcf029964000f718962ee07f50002c902651ae33c1302a96659,
0xd540004810a6754002c902651ae2be13008a5ee004353001e1b832dd36689adb3521b19672f616b8,
0x10e3a0aa7ad56680c44499651b2407ae2bed5008b833c001b3521b1d4e6561754b8008af8420be4f,
0x22e0d4c00d4c0994407d4c007a940c11e78a0511368dd5800912471433c92540c128d779e77f228,
0xc43116d9b8c4d4855d2078d96949cfcdc00cf1afcf0001082f93f57002c9d4e681125101eb8afb54,
0xa34438e82a9f9fc7227ad4e659b4310f43b9ae58971c0cdc63b1b54b8008d5ebe01a4f0e697cf30f,
0xd624dd433c0032fb10635e86b9da7a10e3a7f20251b580021e2388e002495015256b04239de79e28,
0xcb6e070f2cd35ca9a26bcf2c90265101e59ae32f964009966d0f43bd5e589733cc3f10c45b8c4d20,
0xcf089caf4d001b55214e6ed277096932c6557e5f64604cf000c43116d713480655a73700050cdde1,
0x160b5645511973c00310c3f07a3889a38009a2c4d3653a4c3006ee9d60000bae906e9acdf0fc1db3,
0xcdc00c1f08c270acf2b86c54852dbd6ce6a160cdced914830cd0d1ecf0000bb4dba6bccf1b16f54b,
0x86efba8270d83b9966e0375864c3294e9407a5ea39b5cf30fc4737c4ee9480e25a5966550a6ed48,
0xa1806c822879d46399956f48a53b4300336be2eecf000cbdfc5193d82a028ea89b1c437227614628,
0x45ef9a180080609647580030fc471348196657436e74300031d426bd34009bb3c9aec8ccc2e93e53,
0xcf2679aec8cce8e0ba4f94e8601b208a1e7518e6d0db16bd4852dbd6e25c0da9b0df589cdf0c190a,
0xcae86001b66d5b85232c00006beefb0002718e5ca38007872db81c3cb1ca9eb37937528eb4d9966e,
0x5495ac128b779e78a0438e8519f9fc7227aa3ac6d5025b8297046eebee51ca65ccb310c3f07c3889,
0x3123c313c518fc5ac16f5d9521866c5bb7fab6764005495ac11c09918f26897bbefb0028692540,
0xd0c0042917356f964606cdc005214e40de09b2d831b58a61bb1f6b61f400cdaf8bdafe70097b9f2b,
0xbb0271265107c41bfa76016c20840da674342917be75852db1cdebc014009ee893de8900154544c6,
0x5214e599271f4009372b99e6bd4a3ab21c0069552122879d3da24055207d6c405001bd6e1b39725e,
0xa64050026e01405001fccbd464f60282a3ab1d8f10dc89d8518a021bbc9a1f5b39a2ec64c0ccdc00,
0x8a2971462b038f1b0a97001d9cde4dd4a3a014310ee68971b35214e6c5b6780726166c7facd0500e,
0x972fe7209763e9755de31e67494ad9d61d87142f5f29b212280d697001b16d985b142502859519e7,
0x2266499e6a9b6e76d5b96cc37962977f32f51a028eac710c218a276144050024dcaf52be23a0c43b,
0xee5cbf9c825d8f1654679cf18a2c2ca8438e82a0527a03a996d95778c79b6697002370a67a015af,
0x645bbd6400ae185996c9cdc006bc89992679aa6db9db56cec9026510de5801ec5ae32f9372bbe031,
0xf43b9a26b962ef0641fbf9c09926db2ec525c0963ed6164f151b59002659bac9cae6bb23390ca53,
0xcaa280a40f8f6989e5b60894bb090cd6048b5ef9781175440500148539b17826ccdf2f7fa4dd6431,
0x14508ae97767596f5b86ce5c97a689a83b13a659ba51702c901c4cae32f9372b07ec8bf843d481c,
0x10c1c0c84ea5e73432067f9911380052ed74310c001e078ddd50a9700299a50100da28ca84e001ca,
0x9f8298f42a05b58a614b6d84e00273781e3545c545e60c0837b5c008966f716730024dcad0c002c8,
0x52f588e993c6c59138006c606af1917fa890004f8a1e7126894300014044b265101c4ccdc4e4320a,
0xaf04e001ed23b56911c0bed55cb5c3b800513b123c1f163ec1138006e25c97ad713a3709d0c94689,
0x16154430006f5b39a26a0c6659b84e0107a88e3f701b89720a63e399049a80a3d112515242701dff,
0xadf2b001c021ec5b68bad640064c3294dbb431917f8d39b2769e9e010c08911fcb79402672b00056,
0x8ea3d143370a5ffcac31d5e689af59526da7432b000ea2eab7d64009966eb272b9a26bd65493a8ba,
0x7f9a376d275613d79e28d69557026d2980995ddb000ae63e7ed642ad6800012238fe0a63e3990602,
0x68dbb7320195897001c0b16e71649763c9700146555e78a1c01462bb14a69f80ab58f1b580014337,
0x7f81907da3bf9278293d9f9e78a05176c00be33625efe8298f9fb1b8e8518a1e74f47d848ea94d69,
0xa0497ce6e7d484518b1e68c970023ab612b805a3b9c009a26b76e370a681b58979926e7003d61658,
0xbee4470f2db81e01c8059b1db0c66eb9e370a497556d69a9c001400cdc44945fe819a3c7ae700029,
0x1380013948539b1017121e9ed23b56becf07658fb05274f5e78a0519f8290aa3d01400caded23b56,
0x1c3266de7826c7f8975255870264386c5b98be76c003ab5994e68addbb0c6654319125c007b756,
0x7fc0500148539b1cddff76d40549fc7026499e6a9b6c521f59b250c562da2183294e7a6ecd364486,
0xc3707c380591c4e0107a88e3f8298f8e64180a3a219b36e2689aa5c0c444996517009ab2407526b8,
0x8f70c4811e47c86521b1cdcd55a5807026d156c56ad0c218006f5b39a3160c593995a54308600123,
0x30dc1f0e1eb08c4709c2886218007b48e13a4491e598dc29a19db0000488e3f82a3990602c4f14,
0x7f06c9de590021961265b25840003164c3299653432c96ed918670c480d54351e47d80b457f2de59,
0x2680c44499651b2407866b8435ffb4686001486c5b6cddff9666b6107874299549ca74e4a4413d,
0x722e159a8e9640055169249d065ae700316656d6000311126594407b4400c1c7a6cf08c270a96659,
0xa669a9ea7707015bb8fe00259c3f10c4713c5120b59bd521bb93e53108329aee7194d5ae2c7b1007,
0x549ca3f99662c7824dd3c7e4a8ac7ba66ce0d2580fc1f9deeb03a5c09cfe0008f24adc515dd3f8ce,
0x659d024d52b39ca0fcfe001cf24a5f515e37769ab700074f1f92a2b4403f4f6777f03f002c7b11c8,
0x1e5101c00774c1570c1001d042552bec000cd01962d978ee7001b66ee4f94c073f9ff7f8d59c2dc,
0x9dc933806ca503f000fe55ee792afb6588f73e5278e589783d01ee104ec47fc115ba9a304fe00009,
0xfc00c3f10c45b5c4f14482d66f5b99b831d5e6b3fb37611ff1e1d0bee4a52552441ca4f43f7f2ce,
0x8043dbc4fe0026a9b6c901e191b00088e3f82a39906028ea3da1a590fdaf99e6d01f37611ff742d0,
0x94ebf249c85154f339ca9e4ce0008018e5c200007fcfe6d9bb7fa539c2dc3f80055e525bde37b258,
0x6f5b99b88f0c7579a26b865cf01cfeb1080b68ce6ed57949e37b2580f6e1bc4c48069a515dd31000,
0xc4311c4f14482d6659bd521bb93e531083224a688655401e6523cce001afc3f10c4713c5120b5996,
0x9a1486cc6c000040fdd6cba378f58c8f22180a431b0c4338fe6c6d19a1486cc3f00337610fe0030f,
0x91c4610c4ccaa2879d3b182980801e978ce003267fd3b7f1e78a279145ca09a44a3443310006c6d1,
0x7fda55609a268009324d7873c3f8008086921228931e77aa474f44c18298210003124c935ea72a44,
0x729d39dd00000439124a1362808036a5184001d6cba3d631ed210ceb22be4318e645b8971203fb26,
0xcc9fc865934318e645b897920791a55608d86400401b863856d0154d62190025c979e4561006134a,
0x77a1993a49bc050729d39124a90f4e8a036a502007a5e864008f5930a50c9d98e6125e6e243001ff,
0x946c9269db63272b203294e19519401e10d4271f9124a729e144333560387fc6093a98ca84d26800,
0x86583d3a986d98e5d740819830023d60c296da76a604d60c000801e97a19001bd6ce680c4449966e,
0x1d6ce249939ca785d3cc2449285060e6b9c8199ba580cd830003111032cce659ba5194c389c9bb,
0xd020690c0076dedcba3d808c43100060d8c76dedcba3d9324d785ea91f4d9bb3c9ac449448433983,
0x75a72cca43c270a6da598f593431914830c3551e47d806ac553100080946779fca650007a590018e,
0x9a4481443a34c4001db632727426e55552bee4acc03396019964000c4440ca659ba5194dbb3118c,
0x79e289e4518adca09a4781755a3583001837fcc49ae5975b2e8f58c809ed4edfc79e289e4518adca,
0xc993d779fc79e289e4517282691e8dd4d83002689ad833fa4c9366e785ea91f5060c007fd3d779fc,
0x9b95274f309281996033268009aec80c665b2659001d6cb98c7b5830c4449966e946c9212c83f9ff,
0x34c262a4551c560c009c9d09b95274f309281996033310001b337269483123a60ddb632599c9d0,
0xd6273cf9f6c1b007165a180006d9759c1bd6ce43946f0ca6700014e60d8ed0339d61e9a915471670,
0x1780063b40d6154715fa7e8005214b6f5b3d62f09cf3e7db47c01c596a7000298183319c14852dbd,
0x562d249de35e86000182a8a0e8380035468552ce002a283a86001757e9bd6ee53538e5551c56185e,
0x5a8816b9bf6b72233c00094601a546555de33e706c45e6da9a792ce839916f5bb53a930da5c1cc14,
0x63af02d0b400309c2a0e33d489c1b89700d09ec633c006c5b6ad9bb0e191a6120c30684791f19d54,
0xa9ed809a2879aa4180009264e729e174f309124a0a74e8a3339e86033cb4521b11785e001bd6cdfa
]

private def ch_1_1 : List Nat := [
0x19c5f951fa001ec7994233c00a92a7798b4002c6ad9bb63a4394740ca65cd6073051549c5c54160d,
0x51c94001be4c51c902917ddf28b0940006f6f93147240a45ef1bc00921fa679a22306f251561bc00,
0x6e9bc51d47001be4c51ca22917dc00671987adae6e9bc51def000bbb973b1bc94671987adae6e9bc,
0x79258cc6d8a68b46e86f7a4cf1bc00252a8811f7922407106f7bc6f001be6b9476a9986791f6e800,
0x93e535384192b3339498551c51025d1000063a4393e51a8b40ca65cd61fe1cf21551580ba4a71505,
0x100006c575181ff1024491dd30a68b9e84193e51d502eca65cc84400020d72826d5228a2c6f6f5bb,
0x569e43865818000911d318060003322946f001a5a2c8d106519c729180001014852dbdd618e60b40,
0x1020e1bc606f548539b16d9bb94e99a6ab6a4de4b3b511ce5c0d83c8a04000191481a523460835ca,
0x17a02cc946555a5779fc720de18294b0c1e7fd00178006f5bb5206f0023ab205e80946555de7f1c8,
0x2349429552569e43865829400785d338a4accca500158525e4386582500022328561e43865818000,
0x8ae7aa66763c72c9704d8a2c2088f1001922d27ca1858702f752d5495a06c010000191695202d000,
0x6e25e7915a8c16d1463340000312672950029146556ff77988cc9c89264e74f3072a449282986447,
0x6c4d5ae1ba001002d2861630e52d54c45b671713482b21e16da6540779000008d180947feb86c548,
0x6f051436333c4003c61ed05006488d251bc79258978e16e1521f4f10015a8c16d146336f00052d54,
0x8a2330d602a6d9223494569e138aedc85000023a64c3211653944f16bdb599edf9c8379634179230,
0x97aed7bde41b9bcb21fa00191c5686c470e7dc006e865d61699bdf07bc006bdb5b7c37961e48c051,
0x9124accce60ea3318000b2087cf24a7bc8bba5ef000607e86000152569e43865883400784e2c86e9,
0x1a40087b414006080a335185177a307925ea69b86d9481800064b16234947de0d7846094c327bd04,
0xbfdc0c4602c4e4ec31204791f5a57e205ae6fdad7ac69000a50e0b4a1aff70c69a61b6cb148b8db3,
0x7873074e4492b331a592c588d250a594df7c74327bd465547077b481a40072b4e8a06994c321030e,
0xc84529251bfc5e17800925527bdc06233294440115fa00069549c0839ef648b41a4002360d7bc00,
0x4d936001491f47d001b36e2e36b4004811f72b4e8a05e102ff702025a57e938816b9bf6b5eb17800,
0xbfdc37020a2924eb21ad5214e6d87d1ccfb9725e9471e09de427d69bdd3d35650d09deb1b58a645d,
0xd9e4a4d3d77869000f1180c499daf1a5826470c479fa7873074e449285e4d988cd1e42565817800,
0x819a110313c3b1127c00d04c499ec87e89f785d39124acc7330ea281a473525c0620401cc009725e,
0x809e48ce30145fa000c499ec827ce54d9527bdc06484027c00785d392b334d800550d5416d87c300,
0x1cc9f879fa7860e8ce026488d3987d2533392887412c8178001443e962307920e001407bdde64a9a,
0x5805f001bd1be530ca0e8ea598ce026488d21c7d1cc008dc5e6f5b95214e1be4f94db16dab60ca3a,
0x790e19609f001551f5b36e1ad9aa5ecede48c22d144508a24777b236b85fa64671a16a17c006d85f,
0x8c2797925897826a6837cb2ea17c008f4f127c006488dc59f7c311e27d5517e3a5b45f00087965bc,
0x520328e9b67e85f0009f2d060a18569e70e55151c44d7c4c60001e11cc5f27c6080a3351851779fc,
0x292ff6209a178006489a2d1c015b3a5a4600021ed045f6e50027c5f0005f501ef649fc181bd1be53,
0x521b16dabaa66ce1800082b2594546116058ae831445f0005eb473717cc499e596bc3294c6f29460,
0x64c459445852d546ea06714d541673b1da8721ec5555297cb6785ad1cc0080946555de701c89a9b3,
0x27c000ca530e2988641e92a5e749e397c9f00313c5120c59a51ce37b445643169b15c01cc001823a,
0x1e170edeb81ad5214e6d9fe34e73d39f07a5a827e59a0f3c928e6c7653748940e25fa61e3978ca,
0x9a9de6cd486da99a69e405a81a1f3c048f1002d1cdc9f549407026a779b35214e6d8d3a6685b389f,
0x39b1d94c940e2981a0ca9725e551ba0d9e471505ab13d959f3799a84000009b4e098005494070267,
0xc731e7a5a87dc0027e373c5e170edeb81ad521b609a284014655690779c099c29a6b3c7928127c00,
0x70edeb81ad38948538946c5b67de4acf21999e99701de5553d2e8bebb2540002eae1ba355fe16108,
0xc5b1527e3a8f5930c84594e54549407026a778de6ce945214e07a5c979b16128b9f73734c73001e1,
0x6f46f94d48538328e9b1ad89f785c3b7ae00ea83808e664873001403c713181fc34e7927c001cd92,
0x2a05a83a50ea9c000b4737b17542ea7da028710c2aa0e5d002eebb41d95000785c3b889f00073,
0x9c4009124a09a2886435a52710019237a5da2e700c84392a948665d002709fa8714412a0e943aa70,
0x5f16f3556f0025d809fc72271a0c260aa479eb54aeac6b4637a3a5d000329c4430728da50518a035,
0x961e427d525015a77a549763a8f5930c8ba5bd9237a948641c9287300313c512072316b1cb47fc58,
0x929847901ca2e8da06edb24516d6334306fd6591b8c6b6e8b54d5786100017c736bdb56e66ab7c37,
0xde5879230568512ea33610001bf162d10c1628b52c43929b6866998340064a0d37a9407a199725e,
0xc591e47cb46a85852d546e9c535505acac76b0b61748c6b565230005494077984c520d6bdb59aadf,
0x1bc8c649aa519558cdde37851a523007a5e7908c000b6b78e2250babb0be032306a800c4f144830c,
0x5a5e07a0d001e4386586b000519558cdde37851a523007a5e791840023a8f5930ca53611e1951b5,
0xd908ab0c10025d79230144478a28105a99a532c970369c40097a9acb25d001ac8c22d11cdea0694,
0x94c6fc5b159c5de8b631791ac979b8061485387d9fc5c0340eb19fe9cdf0305c597dec6a26143a4a,
0xcb25c0da7c001468b63179258978ef94db8cb3211bdaa523166c715afac90ba379110009a7200032,
0xb7b33ba4b6a04158ded1b26be9f00094daa9f0680594ba05b16d846cce37af9009102e40000a6694,
0x951b53060251a337785197630790c1001923067277a5d79230146288ce7c39a531bf164031530400,
0x99db5a2ec81bc4191316c570c1a11e19d6a6d1bfc8c5e0025897a5da68376e1b6b7d486be72001e1,
0x1cf41230c15494077a7279230568518a23380992378ea94e92a520d058ca97270a06ed1265111b3c,
0xc512080ad68cc6f94e0e230007bdfa649b6c4f14482d66f5b95207300307c2309c285e63246c3b11,
0x92904b20871f5bd61cc132c741963762ed1cdc5091d114f1427f9e99a5fa00169551514acc100313,
0x1cde1951b523192234948365e791fa6f07300321d24e294f3d83400793498c25c146288cf1dccee9,
0x1f9840021ed04738e83294d847bd92c4f14482d66e46f1cc007856d951846d5921bf134819561000,
0x7e800925407bdde64b13c51207f2d665dbd6e5485386f93e536d8328ea9aa6659b2016a2e7a10644,
0x7e8006133074d369124a6d5fa648a5cc653c743251955b21de1c34861000c4f14482d665dbd2614e,
0x6f4730005ec370f633111ccc461124831fa925efcca4f6546f1780074d369124a7e988cd1e425658,
0x620a5235ef94c944d8e61c146557487784000032116539446f90d8e52f4082524003416097563948,
0x8ea286b2c88365c0da2d1c1dea4ca500327bd124000871f5bd63b45c9ca5000c499d24966c88dc40,
0x1be534d9887bde1294400032749345490000ca0e8ea33809360008d250a54918e6f46f94c7d0ca0e,
0x8cdde1465d8c1e41cc002508b910e2c76530ea331780076c5ec430fc1f0e22708630731021e4918e,
0x946069b1f077524c35955d400161547165fab1ec0da614900078654ba45e648738096d8e8a50022a,
0x791ac9625e648376e13694d756d5b9b7dafc358765520294005206f6d8b4a69de8aa3180a3a64c45,
0x6c606714d527a736a1ec97db3362bc608006d5af9aa54b7cb8784379615a791750010b1d4a553d5a,
0x1bdef001924db1380a538e9201bc45945a5609820022a8cdde146728c1e4610008f5931614b551ba,
0xbb01d6e1de0614853a7f6c40eaf1fe34e739f68078008ba6be0ba0c0014f569ac7e8004db1494f16,
0x380479ca94a0416834008322d8c1de380518a2729c2949506819d6a6d1bf8cb2283000790bc97a72,
0x53a7f9f5b1038d3af20d0020c835e497a726e1de0614853a7f6c40eaf0d39f68010e0c0022d8c1de,
0x8b630778e011c0c92a72a5281bb01c0546bba42e6e9352d57883000790bc97a72bb1b87781802148,
0x2f25eb95b80614e9fd2f1705b5f5325113e4a92a001fa2e0ea9aa531bf16c570c47a0c8ea3d64e0d,
0xc865e7927c29400c5b15c311e4aa7279230146284003239a7c4000094daa64e7140100001de8b5e4,
0x9e45109a4772a8dd4c840021e238a56330dc1f0ec2311c270a5d584609ef831e1951001be530c8e6,
0xaa9a9e0ffb201a0bae933800759c6cba378f58c62844b4737945ed210ce964fe7fd3d779e77f228,
0x1bd8e3381e4a85882593d2e5a714ce00154a75c54a80080a2a8cdfc0aa78400008ea028aa33779fc,
0xb25aa7204078005b5bc8a9e443e5e7781ea512a0b05840193078007e94f569927910f97a4a4da53,
0xc430fc1f0e2258c42c75339e1ba45e6493694c6f6381e8ea028aa337785109a2b8c2e043ea0401c5,
0xc6659b8400785e759c6cba37631edc11ea2ae47078008788e82a2a8ce058ac51178002121e238a5,
0x6d5af992df27c379615a790a5001486c6c57007d53c84001db7b7047aa47786e02ae3770f2e10000,
0x6a25273cce0005109a44a344329400100a510000758c42ac009198cc360ac39b3c9651c400a15084,
0x7c1da7fa254d8009fa8111d0b00313c51c848316694ce6c6c5ae8582e97c158d58dd0000157449e3,
0x7183796152501e47795a4019238316c570c47936a050b8eb3c9c09f0006a1ac235e5574c1b1606ba,
0x648f1718e8994f10015270264b14f18ea3d2e90b0824a0a443a428d144f1001b56be649b6df27db9,
0x5694377a9aa64f1c4dfc4830c4791f40152701c8ae8d39e86a1ad813c400719cd99679614d340000,
0x71a659b5857007d3a192735ff8f54c80900000f17925897a9a7794071a659b43d702e153cc83c400,
0x23d5d4ba555c07216faeb4c3557c5bc00b16bd700d55a575002659b585701555a6028f4d54d800,
0x2b167df154d800c4d2072b0c4791f4d8608f56f5997f701c82deba600d5180008086051a797f060,
0x42e9905975000e694c38a601632a81bb4195bc008ea3d4da4acf264701551f7594d8000c253adc6f,
0x9625ea6ae5779463bcbe94c840e0caa60600016fa69de4f546c756f00175c756f5616f00146a0dde,
0x5687d27c009198cc3707c39b3c2310c4709c289f5214e6d9b13c5e170ee0b7900181924d8265bde4,
0x805fb7f15e4d8009625ea683d9b80e3fac4cbcf100307c209a2680062992c35c69966d3a1b36bdc0,
0xc4f14482d6659bd1be4f5214e109b6748f1578794da4d808790017a97c807fac45780078c7989e4d,
0x29647a3755d4f0f99710c47570ee5cc4ec46e148538d31e400785ea72a4491ee09e5c326b0fc4311,
0x98a591e8dd4e659b7570ee5c6bf0fb10c8c4354bb9b5200001e64c50d5a779e77f2282027914426,
0x6d713c52eebb520321b8b59965e9b99b9cf4043d9624d4da022680093143569de79dfc8a0809e451,
0x7a689ac40181db7b5cd8de3d1e480785ea72a47b827970c9a6be649b4fe01f2fcdc790030fc4311,
0x8f6659b46c80985701ff53079001af9926a9b5b96cdc6c5a3f82a412d00715ac5600ba2dd7f20000,
0x905d001f37b15ff2e949200001e43f8870dc1f0ec2310c4709c2b13c530c4811e47c80219cd71a37,
0x11e4aa67246daee55c1a78ed9949cf200001e5d62001e3126b1e4000fe238fc86c360a6be679aa6d,
0x80a3a5b47811d52a64ff6da7855c8526800c1c896cdaf991b5612df80a3a0de585b478791438c1de,
0x6f5b99b89a792580f49d0ce479295955c9844db66ee53ba20ecf63a07298200008b630779fc14633,
0x1ec007910f9624a0f49d91eeb565571ede91c9bbafe747f87b00080c370fc43116d713c5120b5997,
0xc52ee481e1b59976f5b99b87b8b630569de7f0518ce028ea3d1e047928d9a65b606957b10850427a,
0x991b5b7d840de58bba028e9e41e22d8c1de11e4aa65b60695778e52b65cf1ec00c370fc43116d713,
0x29400add2a1609a00265ba43094eb71bd8e4a85826000b12b66142eba480000801d47bc1c896cdaf,
0x3555424b4c3c6333a9395614966cef162e6b14b23c4002703cbe8f10007948f0e764b400335cef23,
0x12363f0ec4b13c53166f46f94d48539b1ad9ff7f8d3619c23c6024ee337f02a9e8f10023a8f432,
0x80a2a8cdfc144268382a91e538c06f792586383d9966e0dc2dbbe7813e513fe06555861d5c5bd42a,
0xb480d086eb4d8009b1867a5d2714d24040009010a60fe000980f647b870526a0e0c228296de26000,
0x54154505df41dc5916a4820b0634ed3a579559255780091cfe9e9fc8b90182604551c5a92a77a40e,
0x6189a001360943d9ba980dc109ea767f0508b95ebbc499460661af57153600323405c46fe0990153,
0x552067158626000355fe406f591c3d40400996e10f5360030526b3583a284dabd0285894554819c5,
0x42ef9e8367f2ab57800619d271701550ee40400355fe551083bb01268006389826901af40a16251,
0x9223e8885784dab15c006f9b25e5656d19a670af2bc00cd723711bf75d675bc0091c250f66ea6037,
0xc8dc46fd53541674a575002c5b7c0a95de92bf23710574d23e51153505f473a8f9145080e8a4d000,
0x264b140a95de9a92142d534b797d3f93400258ab9e4604000dcee4d2b04d0008ba757f17d00335,
0x9d8dc15c00c8dc475c5715c00cd723711bf54d5041d7d82213690ed3a556595253b40088a455057d,
0x24dff604349289a40443818ed992c54d037709d2716dfb79541b8fe850ee5494f366cd7a4572be30,
0x81a09946a4024a8a2e7b1d6041265ca9dde8b5e4440dc9624a26057001c55bcaf0006f60e4f94eb6,
0x57a980f411ba501002068264f9446f0268b9ec758104997098962a7791de8b4980005763b052bd86,
0x63898709c574ae0552091626caf425a6011040d2d49ecc0457001862609800253ad8930c1ff09581,
0x2566e94f013406f7b0d2260008b55a778ea382b7a50122600080a3a8f56d1e0579124710c294046f,
0x7fb3dd44d0001c2715d2b8154784986386f94c933aa3a56b3d26000824f61626c9f498792580f4ef,
0x496be1e0934a9070002f2226e25125000ea32a9d41c000d8498ba92779010018e1be53ad8933aa3a,
0x715544d0af993056386fd3253b78ea785fa15c009124726134001863420981a4f9446f0290197107,
0x61a0981a514a80a1e0ca8eabe8092564857001c555058ade0209a4491d92260980022815d9241dc2,
0x7a59d7d9335015237a0fab0af0002e06ae926000c401e9a26bc398c15c5183a538c06f7925e63898,
0x19ce93e590494002229e06c989124a2bc933a958524ef43d02b61e9675f67e54037a0fab50700256,
0x97067126a49eca84a800c8dc46fe4054d5050525b633ccdaf877efcc2e00c3125001e97d2a467165,
0x1a75f6134a8008e92ac8d25929c46fe4054d50505d169d7d84d25001be6b96551d6a3e598641b7,
0x8eabd116680292500228494459a26bcd723711bf90153541414a9d12464acf336be1dfbf18d82091,
0x81a4f945541bc568df16c54d56e9859b90541d252464491c816a212a781b26091000af0989124400,
0x3a958524efa6cafac44c91c4b0927d3992fb98be2cac541c000f0368a0af0004c0963713000c1609,
0x12b5598ec58f6c567d7255e0006f4e653558006759b7a6099b134001862459b63a121be4f94eb6,
0x6011c60000541674a5290026bc057d9baf20f6580657d00336be2fd5f40011668c04098df520a56f,
0x2f16906800cd4b83055c155808f94454df2795bf8d455001c42dc55abe16a7de2154004a5bf4ba34,
0x23653a042e156ecb98b8384c1068002c8bc5a4550001c5be51a84a7a601aae0118dc508c055bb0b2,
0x1bf4c94cea5997a2c8efb981a003165f7150c66e726f59f41d9725e07c1aafac98de7b0a449a84ea,
0xaf81cd4a98040c10005748d8f3c70ec4907709c574ae05515e6759b2b628c16093d8589b1ec7981a,
0x7fc4a0018f66d5641c00824589b186709d2b82fa2b5ec8a30107c19bf4aa26d148def20a435a6c2f,
0xc430e630d0649817fcc1000c16386f94e9b41e0e792288c0351404a8deb90a4219e8d3d44ea64981,
0x7f8d58dcaa28afa600001bc9b23e4fbea065f4006386f26c8f93e53be84c3058f66cea84ab15bc00,
0x709fcb827a0401a0026c619c274ae0be9e17b30111e3a80b54a1d830012363cf1c3b16c4b1560800,
0x60182c41e4c3a2d8c18c77851142370a42560e0693e510bc0aaf8431e16d6f27ba2e98810e8a9d92,
0x3af015bc00912470681a0030dc3d23c404a003076c70806a650c5850f43b9a26b962ef129545bd7d,
0x619e97096f5534cb79e1600ea24e3a56b3d60c0064a027fe3a6043428ceec05800008fbe836a6c33,
0x39d98636be24ca3648d2809ff8f41131c69634001089e8dda672d418ed8d0006f93e5381a0e8a26c,
0x18d0bebe1e16d28cd21d540549de1ba99bc8118f487809926340093e5383a28c8dbf75d67595d4,
0xce58634003d858635d5be83bb8475406513d28b7856d8eadeafa020be53648e6634004044f8a101,
0x8e20088a20751960026c619e97098d551d5be83b40651b84f33d075a2de15b63ab7a026488b9281f,
0x3a4002409350152ade9d77887808268a294b5323381e96fdd76f16a59502928f910e7d092b184a48,
0xade0e8a3236fce975ea42a113a60114dae1960aa7927b8b60477aa72a8005956a3e4e96619e6911f,
0x2449100310078579a26b9966dc3985cd58c60d8d826067fa4f945540bc0a406be1e16d6599280a3d,
0x731c9716378f665674f4d5e5109a280c6687dafa02a7d1262baf84392846244007fb3761637995cc,
0xc48e9550916086f93e063ccf49b1867a5c59959d4e1f6a2c91002094d186578e9000919b1867a5d5,
0x64ac1761868260629a4f7006fc5b157f985995c6549f61f6563a8aa0021e2385e068aa48d8f3c70e,
0x80a3a8f475044785b699501de304002d0ab628aa000912d0aac401e9af0e2ad8a2440048f0ec48f0,
0x619e9709d75bd5459f4c752de784d080b3d6215a3a8570023a8f49272da68ed4134000340c164936,
0x715d59955a0c4efbea9b2bcc10031007a689af0e2aa1e2385e06a0e8a0579966d63335c8dbf3066c,
0x1781a3c59b41d8f550ea305fe84b51524efa6cafac42412e7d4bce6b98b22fac5068009b1867a5f6,
0x3a9d8551867fb15c5f19304d0918054e1339941a00122c68d000212525c09aa6d85dc6304008788e,
0x10c298de8d14057000057b5c69949f9a03115c002458e1be4f94eb615d23c3b12068b43c19266d07,
0x3c192b05d86185791a125313b7026499e6a9b6c5b2cde029c663b1e1be53a6c3e0b4e192a90a0e81,
0x6c98244006399b1be4f94e12ad83c0f94ca6ce037a64ac4b2132471343a092e69f52f244002d2ff,
0x732658dc313d199946fa13c980009181a0993e515506f609fecdeb8615258dc26912472059d84a9e,
0x756650c6fa5f6477a498000ad1634c676c5b99f62c94f3040072498550ad3d99d9f5f626000715d5,
0xf03ea6ce053cde9926e2c831b98e50ea4491d547489bbe898000986086f94c3c0fa9b380c1551c5,
0x9a26a63831994bcbb1c296a0952db124491000b22f1552f000521b12466c619c22618e66c6f94df6,
0x15a376c5fe362bc30400539516f5b39a18e60831994568ddc53625a8254b6c5feaf098000986f5b3,
0x30673969c2725c5bb154bd4f63e81d97a7da841f7d88d67455a05e991e300563714055002095514b,
0x8788e178f163c982441a6f45563855001486c41a068008aa33144918c091001bd6ce689a9820c665,
0x3846ebc8910010102ab709a47bbc3d9b83715c0048f0ec48552d0f064ac17c5485381a6c45715400,
0x9460696a6c245920aa3dadc58551c59953661411044002564a74b017b091554901d665349c524400,
0xc1c7ac2055c401e9a26bc39b32a9485381a8788e179b18aa33631de1460e94e301bde49618ea6857,
0xab03ca602a91c4c1e8006f9b26d16515400c8dc4706404f9dc0a8008aa3377851a6a307901a0004a,
0xbb86e59863200551e858422c5adf010f8fda60ed91e9613063001547145697dec2ee61b94490da51,
0xc38a3c4554c4d056e880001e97b2e097dc21e8005b478a65de775408b62e8c50f1d64a7925897936,
0x1d0800019280a3a8f4805b47818e991be5377ab6839808a1408b55443c759296f0c2e918c00631a8,
0xa62e91302eae0910006f94cea83a28598805534cb79c297de33ba58200005be6e251fa21f1d6a2e9,
0x9781f78e4ac05d22440097e6178cfd9625e8ac499469a8c3463be533b2659b975912476b166328c8,
0x2dd651b4bf69a2c8a51a24400471ee858980016756cbf250008a09170ae05d723b91d76fd67594c7,
0x911460e94e30adde49625e09a4491e9ab803d9966e77746cedac0dd66ba8c8ba42eaf8a326094,
0x9a470f66e6b03759aea2d0aa3000028c9eaf89e001655f8c02dd2c510b40006d2fda68b229468aa,
0x9469a8c2e5778efcee31adc9e6a0953002a91c3d0a4279b9ac0dd66ba8ca05e989e04c036c60a800,
0xc041f0a80079258a69363b0ef94dde1d1400bda85b6be30000714568de5f9874478cfd2ee5897901,
0x502ac22dc2b78d0001e397dc2756e4c041f24400162c5cd4910aa65302308b4fd77a5fa69c2756e4,
0x7165f985e39629a779dd8b6313bc36ab02a0026524658a69360ce4a779dd1d22d8c5a8be8ec3bc36,
0xb96b3779dd3aa2d8c436ab0b5b16b7cd73b35cdd9e85b8b2368a5f84b2138985b000632002a550d0,
0x97a9a779ddd18ec9b9ac598b4322ee154942fdc42de2c8da297e21389863001c597e6178cbb4069a,
0x8e9e311c77c0477001e49629a3b34625000244d09629a4d833778748b701300bd2d6e52440079258,
0x405c2ad494000ea32a539706f4065164606244009b1e07c07a0a88064491550948c22d77a99a6868,
0x8a1e91a413b34c000094790c09600a944ef94e061bd91250008b5dea64915615ad45e1c7606946de,
0x5ea9932894001e49629a4d8ec3bdde1d2b7502025b5a332000645a11bc8f26e5391e027fe3db860e,
0x77874adecd8081303a84320008b558778caa64c0000943020693e510bd0102a5caf8c88c22d2c1de,
0xc4493c398c1dc00251f0848c8946066446f94cea561e43be58250004040a970c079258a69363b0ef,
0x6470c47863002096470c7f91ecdd85b3de018c9400265614777f89455209851916846f94e02c4e3a,
0x5e8ea32a53bb46f0664a253588eb591e18c18c0097f0174894001e4960ef94c6f2526c780631e82a,
0xb64aba42e200009b25f781f07b02a20191c305b16c00550637c2149b063000638b5dea669ad0ccd,
0xcd50115f442d26e0f4ec91f4f7a457001ac0dd66bbcb4c8dbf2d000646507f9e0cdeb8616379b865,
0x32ab67fb513200081a514065c3297aad4b02d0007925897a9a3be537786f8c48082606158a694656,
0x8c22d77a99a68b4321e078d7a3a8ca24653bb5fe0664acdeb8616370b865ba45700257941019706f,
0x9465781863000fe0964716c001dc637145b15df085212244ea561e43be5815c0094e561bc9100057,
0x48154c4f11c398c484785b6cda65de8b540790dc9625e198d9039365267a7146e246ee83a9816d25,
0x155e0c8ede711c15413e2fc770020629a51a59010285111e4aadced91eef0f66e0dc77001f085212,
0x7f8b400258a69de8c4776946f94eb683834929fe0c313c470e63078a602591ced992c50dc0ab7e57,
0xc4f11c398c1e16da65de8b54079258199361980071477792308b5dea64782d18c6970e1bf11adb13,
0x838928a1fe7ff131a7113030e7918ca68771e16d779c2a6140b78dc7805bb367a0385b00265615fe,
0x1be53ada0e8a1ff1a58130034929e40c29ab79de70aab984af0a80018c662d154825a51bf4c94eb6,
0x75a3c15c0007a689ac2a1e4ab1006076ded27c2a0021e2385e15d9280a3a8f45b9b1e07c07a0a9a5,
0x2505b0005707a689adb35214e6c5b60a8402385e0682a000792ac40181db7b49f100000103f21879,
0x1a4005956a2e46600166554b818c00180aa5956a2e460001c16fd65540c71800078e5f70ae407e4a,
0xb3de0b7ae00ba4a1341f9daee03c0f002168bde227c001dd655a8c9218001752e6a47700250a99e3,
0x684ab0004c91ee10984d0923d056762ac00962960fa538186f644aa00358645fe72737ae2b6616c7,
0x340000e830910c80005270550535d439c536428c72e3d78a20801fd528b4001911be4f2aea3849ff,
0x6b8c227e638b2033a4006f898394005f9674c8d9002068254b348000f8c8b98c8002b795826782e0,
0x435645258fc750992ae944020a502c9ddca1867e5dc6a0b0000105ea858f234ed000d80a23d0a000,
0xa251a254b463588ea3dadc650b1334d5468fdf30b0000b1a80b000015c60108e3c0003b6ff700a4,
0x425c04354f0b0004ccf63c4f6001b1a25fecde37360d8003584d5933d8008cd55700f10005113c3c,
0xc270a7142a48f0c9411e78d427eddd3c02c8a03633e92126513614bd623a0ca940824a3d9a83b6ff,
0x8a0d862d974842c0011145ccf50a5032dcc75637b840710b37b29fe36000c1db39a26ac203142a65,
0x9e4c09702240651b104236000539516f5b8971910b30d48c3f7901e9a26b1008e17a306310194451,
0x1e093a50f90011773247941e93e4008de3d10a01b114b7f8f6001f0852505514b731c98ddb67fa12,
0x91de91fa509e9cc756cc02a513d8220525c1f800204508dcfe001b8971010d87f944f63e554d623a,
0x1e23a2be5c230c0329928495a599e1398871bae81f800644d8655973e5486da991e23a80416550fe,
0x6a1d523000c370f48c3fc45e407a689ac408788e17a308b58c1462877a331f9bd1be53521b6a6693,
0x3a98f82a467595274e4a07c19bf8c0000048785e63da13aa027fe3ad46a324cef13247a6d132beb5,
0x230c0701d09926db1646715c6028ba16657d458f685e03be028eb3c92a9b0c0deb794070cd800166,
0xc270a0a9233018f3a966702679a8d8360008285991ac5211d6700ea548c09add39283107ef630000,
0x211d6700ea54a4e74e4a0f66e0b66bbd81d3e40063cea3bd66d45c099e46740f60007ec1db1c22b6,
0x7f88c2300041d23c35b1ad9fe36258978f93600015c1e9a26b1010700123c35b1ad8f68285991ac5,
0x1f9979618cc469a77a2d3bf3d8ea3d64878c4e982064744c8c00307c2309c282a0a80048f0d6c6b6,
0x7166516c313600015c1e0aa6bc35977b1e9912472509b9bb3c26c00348d80121e1788c8382ac370f,
0x759c054a4e74e4a0f66ebd82d9ac1d074003a8ef5995a5e8e63ae6ec866bba4871d1a84340078e5f,
0x978f926c009b1e0b79c297cee78e58230002326c7809b48f0d6c47a362589790d63e0a1665b91ac5,
0x686027fe3aa8c932484c91da844c8c0009b3018f3d8ea598847026499cb521ee6918bed449b00258,
0x9eabb1106268001f9e49b22d78dde5ea99a4cca970af248006c42a48eb6230d27f89b0121c1798f,
0xa62935e8af970ca074009629a77a2d3bf3d8ea3d6496d1e11092b13502982691391c3d9b837bbcaf,
0x2388c0005741c8e15c0007554d308cc370f48d970fd8c07907c449c17a1e269e424a2d8c0a7778fd,
0x14f09966d0c66b231c0759663a98f828ae8a221c61e77b6f350e4d7aa470b43ba6eef0d41d00004,
0x7f8570001d828ae8a22179ded50d3d935ea91cf545637d369820b4367cd515c001be4f94c1d15d23,
0x63c54946078864c7b482001663a18f1525115d4c81cf58de21735ed9324d7aa4491f4d780729b1a3,
0x7d857000053c2659b5d60c5859a1c015dd82094c524e863c544760a95e217d9edc10050012753ce8,
0x37aada6c6f26c005695849c92001d6209521f48e001c074267208004760a16646211d63ee4988e57
]

private def ch_1_2 : List Nat := [
0x8eb37108327feda2b80026cd23cc569b28b7d89c0007d53c7d001c09926a9b40a71a57c79f9501f3,
0x4d641553373559125c569b47d70097000ea211355508e918923bc7d7026a9b40a945c62723990602,
0x270e115c001f552718e8994ee001d620952300007d92b958af0023925e0291a23758970023daddcd,
0x430f3a2c9b000e126c9c1615425c0015d8f2ba531bc972bcee702649aa6db15c64d4ba02a5155092,
0x26e6c7d8ae002531bc9c1609b245f62700095d91781f3cf24aab0b5b782eae1fe97de32f6e527000,
0x140970025f2bde3550b52f6e52bc00cdeb8a2c413d40097cd8960bb0fae5a4008a2e8d140af000a6,
0x7026499e6a9b6c57180a94546c94de25c9c2ba57c79e0cf24a3d4af7f9911be9b0fa90a0c43a2e8d,
0x9b4ee7005700325944547195517e687000ab1454002659b4319a1c01507d1500025cee5312725c00,
0x2bdfe6446fa6c3ea428310e8ba34502700071a659b4e87016625c0076057bfe461518f25e3f71900,
0x645fe61737b3caf001e0cf2e0929e9749a82b80095de0cf24a3d49c38658a6de31be5f645fe27000,
0xab0b52f6e527000709c52ba6c2bcee0009c709c5550ae9b0af1bf4cada9bb783e31a90a604c27000,
0x929e96a08a40d91ae1fe97de3b94bd2ed542280026c9c94c6f644ee95de0cf24a3d5fe97de3a69dd,
0x160af1bf4c94eb6a6ede0f8c6a42981309c0008a160a65526c97cbb781e3b948a002577833cb82de,
0x162ec2ec0c2fa2b97e0457eac380ae002ff555467026499e6a9b6c53780a9449c70c8a714ae5526c,
0xba23668400002d808a2cf9000310f66891c265d6283d80013c498a049000532dd30a44c6000ba,
0x8a32343400acc4f12628a9436430003a88d9aeb721e6e3d8f6002b6616b89b888384879ad5823507,
0x9a104910a546800384ef9ba530bd15001545a4f6430fd8c0e12c8ef9bae5adc310f66891f3bcd426,
0xbe6ea8ee90dc1347647ba84c0a417b1a780351a000268a0a5474008c0513f6280daac3a8e656321,
0x21d525b48bafae9b26371950d0005614a379ee8b126515b63aaf91a254ef4564a94f289a26b0b904,
0xba42e0e244468009b25f781ec78e5897a61a69dd434bbb951a6450c3a88d9a26badd1d912470f66e,
0x4685634a4f9469e222be5b4459ad52a2c439290211e3047400646507f9e0ad985cdeb88dc88196a3,
0x548518a08d9a26b2964721e6e0f4f600154d626c97d0d78e587e5f6569523d8f60023aadc9347c00,
0x780d89625e7b3213873f9295a22d0d000b8236682e0003d91d9b25f435e0362582edf97dae58c15a,
0x4750d553589b25f781e39625e3872156958c74f60010d468d24340093e51a7845222be474009b25f,
0x24abe4ccb23be58b263736212a8c2591c4ba2ce64bee6434009b1e0360d8000f62426e2e07d21e6b,
0xd626c782e009a28483236fb356bae3595b7434006fdc475d67480001bc1d93e53ad9393a8935507d,
0x960e63bd5a31c0085358075220026c782e0b905b978268a3236fdd75956731cc70010d3d9c271554,
0x3740042103af908000b52f6e54b000708c7b94bd31c00852097f81d645270026c31de0adf5916ede,
0x1e34b12b002650c5859a1279b1e01e85b96033928944b1086a1564adf98c15a3f7596460237681,
0x1eae0b95a874a4a07eee0645599d204d0511362b9d89f1aa1d8b203154008a3234d000030be8c12c,
0x4b2ec2e80aacdc9155fe804af8eab6616b89b9e03ba67b7ae0b9520cd42e9293411c0f03c009b1e0,
0x4f80070920b7ae04ed340983aadd20001becd5aeb8d656dd3b0012249ebd154002d4584d41d6470c,
0x8de810a546000264d144001be6b9b759543002e04ed3409941001bf711534a5290023aadc300d24a,
0x97de39625e4a54351a3aadcea3bc3492892421a803c0080944912474203d9b9a80ddf9be630cf050,
0x3787d56c008ea3d64ebdade683a8ef0f8348a0a591d580a5ffa0520001543740fb14559b1e01e920,
0xced2051146912470f66e56d037d9f9568ea94eac1bd030001d6a2ac1d103ba6be0c103000368c4e0,
0x9f55e003373d644a2c4b5780094eb63a84c91ea951143518009b0d81ea5f9865897a9a2ed43776e5,
0x504386fdc4a6153540673930c6419e470e40013384aa3a795e7d92f246de3995f0015e1324712c24,
0xb7941d10386fdc45aa98542401d9e84a92a002502445634a4f944e4cec525127b50e5c124e4002de,
0x96ee1260497298bbeac218480d6b95980009a28391e96a105ae2be7f991158d293e511166829735,
0x59800144aa78c9f14d655e4c25d400cdeb88dd056a1a32056f001fe645a3158d2280988de511d27b,
0x4c400395758a298121663a8ef9607d78c86ab6b90d566002ac598359b87d0f4e8960c678d655e4c2,
0x9607dad6e9464e3ab68b4c57d1449f14d655e4c2280008a2981203521ab95f4004713185a34a29f5,
0xced6f7f99168c56348a08de4f944744169e9ec29096eeaf8498125c1150b9a2ef50d66244ea0c0ef,
0x93e51bbae99ec3b38e5c812efad68b599194c6d3ab57d1dc515949f14d200020257c1d4aa4491ee0,
0x1443e9609f4c400470531dd654a80091247b80430c0290973b48258a8e127fc1d68d0b68474158d2,
0x78eb0598000759134a51a79ff68c74bb819b7b3b4d1314712a5d6d34f8004f8309624a0641900134,
0x4f9338495f24aa3a78ef2ca58090d212d668a0a5b78300664abb81f06400144c89d92f3468bb4c09,
0x39ade054008ea3d0c015b7a7a4bd5e501fc0540071503154a08ea3d64ebdade689adfe3ab351f520,
0x75ede5956a0e0c9a60a0001fe84aa3a78d213247646e10906f4e2533a8923be5807e4a056025792f,
0x3b0e026d0c26c000566c36258979f6a683d0ce47929dd251f93ae2d8c15a144ea382534d2ac6fdc2,
0x480003607a9869a0ee6e7755bab10300019adcf6324004d1441444f946b78c0b52daac0d95b9ba31,
0x3e67ba7849810e39baefab0358c4e03787d4e00046900158d29447d3e69e02a682426e2204521ec8,
0xae0e40005634a5102aeccec084d27b50e5c1253e00247b80b52d8082467d40d205bcd36445634a51,
0xced0391c9b26c008093809a283926c3607a97e61a692b0d9ddab0e400358391e94f91a645a87f905,
0x46991941fe19585ae2e94142e911a87a49b0000a116684e0009b0d81ea5f9865897a9ab952b50ddd,
0x434c9001c526e6499e6ab14ba0287dacc87b2c8a362582d8e15689b000c94b0e48ea3d26d38944d2,
0x3cc94b0b516100bb2deb819102838acea372488c76b8569ff9f44da60688e8434424a26c00b16b7,
0x24e3a808e42d6deb803a398c932400b150d390004b058bb19102a5135c689f69812cc90025326d54,
0x46591812ad0d4de8c44400251accd24f800468d293e514800abb12000258b94ef2d95a434005500f,
0x47cf6110004b10d3613e029389a26a8eaec0c4449ba372d808ced5a9ecef1265cad54351247bbc81,
0x99047928a50c2de0c0009b25f7e4c9002c526c0f06419000e447c9b0001d26cea1f4c971444b1419,
0x93e53ad8ea4347d248d83be1257cd27fa9ba8e028e84c91d380ca680904b95d668a1f67e540ac0de,
0x5183000044065354b154715330c06f2966c97cc93ca2d248ea382ac064008495fa7a0b3499129400,
0x29388eaec808b60233b9f67b18849971a350c72911440c000a8e9e34a5095c6f029389aa3abb33b,
0xad513a60c8ced3114d1c5957f4b8440012c0c15485058074af0c000714308481d941202985634a51,
0x5a9446fca80024491c725bda37f8a50023a495939a1fe7ff3568c729124a11c348ae588c049080b2,
0x294262a1a31c90592abe11c348ae5812420ad69844c340030c6e91e415a82a1139ee981265c19d43,
0xa8cb23bc4c91c4b111939a009a2d2f39ae6064008094657b3b39ae611000158d28de51a7a1211202,
0x3aaa904e3d9e41403a990c000065e09b030b149b1540f714913a87d0d25095c6f0764fada124cc92,
0x375560ce4a47c90252027e6303f591354d3a14150026c7fa12a8e9e1324734ae1091911d06f94ecd,
0x8083494c2faf8435b67da2cd3684f43f296110003a8ef24d5856abe4103400030781f6054a036258,
0x77455001c2756deb81410e0266fdd7a616a19c766884b0026c36258780334da4a1e874251a847c90,
0x24d6d5494021ed47804b1daac381bc4424a10e8b666b513c368a04b00204776951d80012436a56ac,
0x867f05e9926ce5218a8174c267a2c5e4df174005957e4c0a8001bf70550535cb14d306809b0011f,
0x8414a21800246ac78c5d2187d174006fdc15414d72ce714d9026c00395755f486000e08c4480d6b9,
0xd65311f6b54a9e9b4c5d0005d3a87dad519ab4865f45127c53595793085d0011c85a347892e87613,
0x175e01c8a592891080eaa607d0e8b2b989b4c48614d655fd2e05400b92ee14a7b8109b176ef512b7,
0x568ec094000541d111277f99134a4f9469e0bdff38ebe12da37547428a374dae1960290943b9710b,
0x4b00a2ea51094440c135780a005400076b3645c27fa6c361e0b9444000d23d26c36258782e52d8f9,
0x47c3494e61808268a06f0bebe5b443549409f4ff34c24646983f62b05049122c2084239e00f00015,
0x48705e63c199966d0c5859a26bcd4155500f49c909b1e01e85b9625e0cc3d92a47c0c944acc7,
0x809a308c002ea680c665714ae08400992679aa6db15c51580a2e8f92288e0640055169161c0b1415,
0x4424a74c240026c3625f961e07b2e5984bb16a650eee4a58316142f0ce6b92a4e1d0f48dcd5afafb,
0x15b44095a8416be11668318a86fdebad023001d32364a9ad10cf26eaf82f09400996e40bc74af9a8,
0x5400919a8809a3355fe8de6c664240002334b58944d024628780761553bb7ae0ab31d7a4e04f424,
0x8001900015065c01f5523aa5370c21adc23715d5995850bebe091d39124a098339602007e98b8439,
0xa606819d6a6fdeb8c819001c5756656a1857fa6c1e9e00800074c8d9126809a28cd4a86fdeb8ca1b,
0x70eec0c665b80bb7a65f6a1fe416b808400b1484700ea94d52addc306420941e04eedeb803809a28,
0x239000800008250780217026499e6a9b73c928ba02a51229c33d55a7f8e1960d8080001f5522ea68,
0x3546547985066f60640063c9705591c311e081545a5c020a6499e6a9b6c5028ee228b50540006420,
0x91884208c074dd629244928fb94569af8428dc1934a6c36258781e90ce659bb3cbdf3f03c006470c,
0x8b0bf080009b0d81ea586a1361d01900057bfe461518f2709705400230050140003c570741582859,
0x8260493e512aa9eab02f1265c7fc3eaf9a3ab4c81d0a28dde326eee27d2a14d1cb4ed25941430a99,
0x557352c8200800094e9b0f821000207826c7f8d282604a78917fc3e68ead4387292820000197f8d2,
0x1265c50c236fdc45424077c240009f470232b20886c230015d86203789df92c23002650c5853a268,
0xab4cbbb830ceee6b803a0cc0027d1c094c27896a00e080c0008762c80c25001e09b0d28260494696,
0xe00846f080562f0240ce6c3607a9869aa59a80f1dd27aac0800034a0981251a5aac1265c0f943,
0x9b9850bcd57febe68c74bb830cecd0320200026c3607a98658a59a80f0e19b88f27ab740e4709821,
0xa7a967fda31d0a28deeeb903026c2000056714bc8dc201f42134a094fa4fa7a961265c1bd430ccde,
0x944b21bc0a9a0330c66e3782100265064319a0d29440a06400b1420994190c5859a0d2826517fb35,
0x2eda80f0e19926e50dddb948f1d1240c6689af44ceeee198172fd2e1b682576342b017000a634a4f,
0x68cc87549105c0015824080009a2ec0c665cec19000201616c06456714219b0d897c7a9865897a9a,
0x6fcb40800005de09b0a634a098124f9469ea596c1265c2c94308dbf0640a082656142f7f9ff2d2be,
0x6fcb408c007826c298d28260493e5108265a596c1bc49970316142f9a26b21cb250c0ab5023af8c8,
0x8cd2362580f83d91eb7098240024f946960bebe00c23322e0adc2608c0027c2578a1800e0800c00,
0x3ce37a2e6c3607a9625e22e9ab943e4d83d91ee81d026182c0470987b80d7063890278a30db0c000,
0x3fc261988bb02e8034779e0d1034009966d0c585242689ad55cd502928872c8ff0905802a513d0d2,
0x23421000585b0219b0d81ea619625ea6a960f0e141c959926e929433ccd50c4900ee689ae47d128b,
0x2f021090d834a4fa791d9a26b2233521e6eae023034009625e385079b9430c4249a0240007d18e68,
0xadc2608c004a42105e580f8e19bab70f64709820001e300e5f4edc205c0005c200c05671637036c5,
0xa2c0d000d284a9e05c0003554162092b6c59b1e008d29080176a2962780d002650c45b9603e0f647,
0x9000709cc8f6e0098200000d05e6c325e07d9c2b82de0984d0ea3a94c38adea316138945543d128,
0x9b91a2026b414e1c85a85b02e91116080009b07a36258a683e94ddd1bd910825f984c94ad0cab0e0,
0x995857f8ab0d0002f1c50c04902a5c0654300c3300257ac1e30c0009625e2a83e94dfe0806f616b8,
0x4ac20002769f4dc7fe8bcdc24000240ce582a8207fa126166e530e1080000d1c50ce6a0c00a0cc00,
0x8d080f66e708e1324216a02100020550b5b82de0984d0ea3a8f653d31380e191a8ce2091c9942b0,
0xc000550219602400d290d26c08c230013b50e5c7084f0c0240003e94eb71bc26d624491ee09b07a,
0x9258a683e08653adc911bc2691ddd0f66eab0e13807d08000090d800c34cec24002e0b78260eab7,
0x1265c50c036fdc406550025df9000900258a58aa0f9fe18ab7ae32009a441042100020b14230c1c2,
0x27432beaa1be12ad9fe7fda10140002433960aa0fa537f86f61665941c502400b14210d1c52f257,
0x1b00b8acafcdc036b967580d4024005214e6d9b10140f054048722a8cc5e1462b63e30034207826c,
0x1c0719523dd8fca0ea919a852612034003c633a0dd602c0064650c311e709c5bb1544a6cfd623d,
0x93e515514b2a4f81244f284458ae3a715b66c67b24452bb00caf80b034048705e8098f05d1d68c09,
0x1a29805400428569ec0b124ed6a1e945e4702c00701c670d5203c004bd33a2c0b00273024c134a09,
0x167580d4679a951d32c8e44a2d690ba7c38420001ae30a1d095708d211064006d9b1279a868ca7,
0x4f1dd79a94a49a8c0c6828c508dc2708419080b3a2d69388e19f015002beaf020080005857138421,
0x385670652f4b5528cd320f32094d635acd7359476780b0016936419000518a2330d92d808ea94c15,
0x130150004f09b20946440184110ebe01800148e502d54162093ea5164e603b6a10dc158ae3000ce9,
0x64cdad60d71a2600dc068a2330d8154f1dda52923a849a8406001b66c699a62bc7747ca970312651,
0x8a2330d820124eda85a83a81505400a969277420001e945e47064004bd2d4ceac501f305400550b5,
0x2400025e078dadbb5c2cec0f0121c1798f02d910190a064151444f8c0693b4e16a12f4cd5201800,
0x6a18fa8630024e1024004611791d4b09a3d6c4d5af00b001337cd558c52d33d4bc09b109a3daf0d5,
0xa1e30dd427740bbe7020b64a09a3a64c09701c603d55549ad4241c6a2994d5b652c09000043b45e,
0x4cdf3554f98c59333c26c08200000b09a3a64c5852db6a66190724a0540091ed702c00646500b069,
0x34a7378d42981dd0dc156b73b03c0339404870ed6b94717a6263e30384206a17e2b56c5aa1300c00,
0x52ca91262b6d9b16a27b4740c022ec0200078ccf509a8774eda4849024001444f0f22b9465302456,
0x4d0e56b9625a8c5080003e4bebb0170002c81015002739420952db605c09000099ce508245634a51,
0x2d808001ae6ff23080001581764c206b73b4d0e56b9475a867c319e05c00081bf7115054cc508000,
0x2133025e333d42775f3a49408b449a84ea4b653a501598037c08176470c478205896a19cc564dad,
0x52db6a6417025bf05c006fb4408000394096b8b17ad778c8c505c005896a3140900004872331798f,
0x8abc070006d9b1a6468058129e822af021588c51c54a54da235023001ae6fcb17ad778c8c508400,
0x4d54964c23071ae6fcb109577859df05c005896077c7130d26a65681a01c05812315a290a7a351b0,
0x5d91c311e0714b6da9908409024004d59380868a52993bdb6a046a5dd7030c1c000568dc2005d2d,
0x942090562b158d293e5152c919ec0c115b1036be00c00a5e920566002c37be42d929d3919a817d8f,
0x15bd6e1b39725e9a26a0c6659b8f001951429c500e280d808701c603d52555adbb0bb5091102673,
0x8f2231e60a63c08001d3c7e4ab6c460be7bb54f739a4163cc40180089e52b2c05000110ab09c2923,
0xbc88b55493a8090000848c3f10008001c67617670ee6019a80224491c2e142db9ec430200013899,
0x3c00762ff3380d0008c8cc0c000080108c8705e8b9de83d8f3388702408002d9b6c310cad502c00,
0x3a2d9b3ec9044009400501400015c573d45c72048aecba485a02c080300f761c65f008001230fc40,
0x322a611231460f63e303388753155418b843ed9a8678950180429904000851a5338875b5735488d,
0x827588e991c311e71c6b7eec7aee7a7f80a0400f719d85d9c3b88615c9742dc10000042321c17811,
0xb2411044008122b146280d69b0200800191b3f0c4786b7ec2f9ea9b0ae78cf0615c9742dc11000cd,
0x8fe23c43128298f8e716c501000309c29b5b7c3744a5878c05715cf4ff1c040080440b6c4af02000,
0x3a8e63394f21c060000f719d85f0066a04e906238280600006300060015902008000890100f71b0e,
0x1800b2e048ad5702c512c05a8a2c9b9835a6c2f0ba4492ad511e3a018042321c0305e80a2e64a0f,
0x519d84d10e4404400850ce694875b54f5488d242d9b3ec902c0051406645fb7267a1ad576c4af,
0x7ec118a00403dc67615c02c0d8fde701000164ba6956eb771d79cc03380b000042321c0305e02c04,
0x19065ab57b774b9a65793300300005715cf70b1c01a09d623a645c7726c7aedfe029571acbd9eae6,
0xc29b5b7c3796008011e378157952eecf2e2929b66c49470ac5298b564469c311e7f8518a3378dc35,
0xf66e010005174679a28a68517923001000004028561a87e24c1f0800daf992679aa6d6e5b304309,
0x1141963d1a083a60060025ebb5e4781e15e00500157565b6781e991eeeba875010fe8c1e496037,
0x251fe827588f6c41fa5809c37bbc05000056e157564046d9e07a64706aee1d406d1a991e0688e804,
0x91247240759bae9cf08b53cea94c2e015b89725e1fd188a1e4b11e68c13c1423734c29a1c0500157,
0x9a3a5b4060000501957565b67a647450818f46820e98014006e25c460198a0cf0180054569781e9,
0x1b8055514b019597a64491cfe206378c1e49603d25665250077fb37014006e25c45c1991ccf59228,
0x7b119a26b03c8c8705e631f065dec015bd55d596d81a075b51ec046500400187b5995c50046d473,
0x500ea6405000933aa3acf62d2495a7797a7869a32eee01400004028561a87e2400f0dc3c4a48c3f,
0x1e23ab3014416c4018006d47b6480594dbb61e66959fe71dc9732378f737b1a7901e6524285786ed,
0x8b4083bd9564a0b0180094c91725cc8de79cdc0e01e65b102f020007907e8b606945de4040a97299,
0xb65cc8dec9d5e65018006d81a0166c019bb0764f94d2181a0e62c7e26805001877f8069625ea69de,
0x1400790cb1ae2dbb9de78699a1c788e812028006e66e23ceb9618b32d12466eb020005225273d89,
0x66d8050694e565b51ed9202187999fe02a5897a9a77a2d3be5671dcc8dec6cdc0e01e65a1090,
0xbb650051c7b18080025897a9a77a2d3be536ed8799a56b545c7f9cf71c900f58bb1a8444813bac07,
0x20006d81a01de48c22d1462877a991e23a058086ee932593765c0700187999fe7ee0f9e997048b0,
0x300aa64705b8ea38294028001e23a04aedbb8ca07e4a5615a4100a001b92766e0be53a6e0e8a096,
0x83a53b542f01c000262d77a0fa687006d6ebacea0f6d502c003bd1594c0902400792308b45177a0f,
0x2650b56c473dc70f64762ec744c26052980200001e5273d8b62674b6512215fb9e80802a5802c0c,
0x5e8920140061e667edfe021e48b5de83e995e8788e8ea05a569e9c9020009625ea69de8ba2d810ef,
0x1bb94c934e63a6533d1a22da65de01c0001554515b51ed9201d57565b6068086ee533a8938eb3d,
0x8e87e9601d6556da6987c5a5077b147262d9f49592843020001ed9201d8799b587fa09b1e5071c07,
0x9487b73d9262d899d2d946e0171e3a8240c24e53b002f995b9b3ec9020006d81a01e6f5392282614,
0xfc1ec46689ac0f2321c1798c01005020066d81a01e6c53922826148f41d61e50730050000852157,
0x940788ea0101954515cf4458b01800731d58dd8b1087fb10060000100a1586a1f89003c370f12923,
0xc344a48c3f07a689ac0f2305e63004015bd6e25c9798799901945e48c22d146287780c6d9fe81a99,
0x48c3f07a689ac0f17804015b89725e79230146280194b9553a73d1162c060000100a1586a1f89003,
0x6f5b89725e999e48c22d146287780c0d806d62148e9951e093a50010000100a1586a1f89003c344a,
0x100a1586a1f89003c344a48c3f07a689ac0f2321c1798c01005
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1417 74 0x340000000006bff8000000000007b000000000000000008000000200008000000000000808800000800800000001c0100000000080808080180980900000000000000000080e000a4408040e40b10000000000040000000000000000000040000004c4004000004040040000004040008000804008004000000000000400c00008000000806801106250007211480009000000200000200000000000000010000c00000010008900110880800080810081d000800804c011420c2000000000000000000100000000000a00000000080000aa00a00a80080080028008880088016004a100000000000223002002654995004000100088000892f000000000040400694440000000004040055652000000002802802959500000820815141155803280ab015602ac0a2cb20876777702cb2882ddddddc0020800825dddd99dd40000000004cc8c8cccc4444400b28928924924820822077666ce0808800892492592490496592592412480033bbbbbbbbb30000000000000000000000000000000000000000000000000000020800000020000000000000008000000000024b08800200000a00b20b00020002020020b24c8889888811999d9991889c9988819d955d111509498ccd818c954d045459955d01400dd88880918889800889181095dd5d101999898819d90d550ddd0d54c9cd48003fffefffffffffffffff17
      ((0, Nat.shiftLeft 1 130) :: (Nat.shiftLeft 1 126, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0xcf0008fe4844511001fbc1afa07472779605be34851f83e28eac81394414cf0002f1757ecb9beb3b,
0x650543364bcf40090aab13a3f0cf3d0011113a429161d44400cf15d5d6602e96f7b11113a429161d,
0xcf33d7ef06be81d77a6290d115996f85c6092ece101110015d5d6607e0ba5bd11792d0cf61d70455,
0x7e2b37fa34cf04e90a458773d0023f92201cf000721cd9e67c9fe83b66f70d5d39bc099a3237fb3b,
0x85de19eaccb382dd0000cf9545822085e667867ab382dcfc008521d90a8fa404e09de9a9f3e00240,
0xbe20496b3fd01f8852b2ace8fa40277a414a9d6f0e26a76de4b35d5b4323704cd1556ecfc0055160,
0x524e7756e80c1e97ef61d02e9a83670ab080740002ccb382d9e9e15bddb792d0d04007edde79ef6,
0x33dcff4185b409825a81f3f0034085df885166acab376e7f72d68a04cb7f5faa3e909d0273365c,
0xac179bf43002163356ea156b6060376e799f1c2be90497c2b05e6fd080096a07981fb77a04be340,
0xd0accb3adbb4dd50b42c9ea8497de4c8d81705e017d011570670b43a00430c2689b21f80f12c4800,
0x8fdc244d130034088e1a93a517a7125696c7e1db7927faced9b40bc7fa175cb44001fb77af6be204,
0xd16fdbf0be44c00774b89d2cd8183297dc241345001f8852b2ace901d1fe09e5c5ca4580cc69c44e,
0x346d2d18008f26c87e680c27d027450021685ccd5ba855adfa32d1355e077fa6f9ceb3745f75dc60,
0x93a5144eccb3ad37542d9eb23704555b9e017d01d17465a1fac042c9665f80c4570a4581d13001cb,
0xb32ceb4dd50b42c9eb2370701155fa5bb4578234002348ca078c800cff4444e348ca07d100088e1a,
0x7f9109be7397dd1105055a15a1c8d68d216334cba068ca41fa13b06ac40b1e823c5c3511acf8d000,
0xa329013a3f852be7dec20d2719e1d1d1c00c771e73f20c873d48d1188e1a93a511d6b27e24391246,
0x9f74a0016e5acb87eaf6d2400d221633685d20006a2e415748001fabd9dd2e16e335a887ceea80d6,
0x86a4e945a6ad823970909a84808acd75436d2349335a82b74a5cabf4425f745055a347d1c002f10a,
0x774dab2f4c001a887f4b0c0380f27d9bef672dfd77674d30009aad50d8dc9bef67f5dd9db4b00223,
0x72f4b001d575e6a0c03ac3b4e000231264bd3400944239702245e9032b4c755d79a8380f03abdab4,
0x7566a0e03c0eaf6ad1dd36acb3100072dd19f6bf22b4c001fa45f4c858cd5b874d3b4b0c03a9f70e,
0x85ebad1d5459a48b021413a42875a6ada45d365c08a8fa402832a4ed316845f4ba061687eec6a0c4,
0x401bc074f0027da034b86a409204e90a1d6988520d66d3000946d3026681021f6a267b99e8d2c00,
0x7834c0034cd3e4e10e681021f99ee67834c0021a902488504e0a242a421d092596982c2148ab02bf,
0x33d8bf3d0001d0c66fd4c00799e8a7752000ed3baa0d4400c8321c84000b036967500034ca163c,
0x37e93d4aa0091a83ba68b3409d500081e43916018fc4ecf00088e408bf3c8764213a2f0023200c03,
0x1e09ea830b42f9f5c872d625a1ca755cf7e9ddb3af6be03612838d51f87fab3d540069aba85cde,
0x5c5fdd5c007e9ddbe96272dd1bef57001c8736fabe8007e1fe9be73acdd173d62721cd9e6f70d756,
0x35adb5b0cad540009028a30240016b565c89fdf772eb35d1fdd6000d5d6b721cd9e67fbddcb0d66f,
0xb4f570004e91755d59a6d5dd573f587e9ddbdaf8be836128385baba37824946cd155a879a93a3217,
0x679ab4a92a00059191675c103692e380a058215ed6c00100429a35a0026fbf4dc2f96cd640085e1a,
0x2188b1e173674004ab2bcbf30cc99bcd335cd9b6cdd526fd9c001a76e92166c00ce19b67739ce99c,
0x7313ce0009c6fb11cbaae1ba001a267864678001c0785d9925cd336ac00692e380a057fd5e67800,
0x822028155ece8009fae88633a00170585ce80a5394c008c2537ce30001675c1085a9804cf39001d1,
0x636a69e3966a32dd5c8b23d7c00725d85935e0015559e0d7264dd74004a737d7000689a41933a,
0x4d535001446d9bd18d440004e12824d8c007867aa0ce376d69d8800a82a7137610020880a0557b60,
0x3107809a9e3660021d8be4276e7c13a3f7b201a9e9ad904597c41d940090a9113764001665bd84,
0xb66a154bf6a2fe8664e0bb6b0021f859a8da8007e9fd5d369001f4482c59b5fdda000695b448367,
0xdb76800281bc21fbc000db28a8f1ebdb40087f6a6a267b41e3db0005c5629a5153f5d3782f3c3994,
0x9a368c7f6774f665896887dcabc1d583acc85b206f8877b88cbfac5650bfd9800da369dadcabc1d3,
0xd4ac2566f05c1dc302f0e766b65ca5c562454fd74f0ed9f699a5e07d194889a878e19b44ac00009,
0x8c80000e2f8bc009496f583658ca5d76e799f27fa0dde7b1cbd025a8060481e3f9665cbe2ff9884e,
0xa0616d95a875666880ef92e37969e981e604ca049657f6f8527ba6dd98004822261365002ccb382d,
0x756669aa203be4b8de5a7a6079826277932812590c5845fdbe23ce1148ff7bad4bf8bf02ac53bc00,
0x8cb663bd8488268149695fd322b0008de5ad02079826277932810319bef805f69c618400216d95a8,
0x972a71384aa89840013283966949dba0de13bc002b22f7c9e19ea830be7da01c876dcb5a166589ca,
0x9c222d54007566a0f0e1bfb18002f6be04a090389aacd75755155a5090001040793a9abe363a9c00,
0xdb8007e60a5eb6b001a0162e0829ff5eb68002e09ee1bb80005315052573d98001043fb5365001a5,
0x48f20dc000caf2dcbd9bcc19b0008b265a4dbc00682e0829ffdad7aacab083602191a41a9675f8cc,
0x3696936679a11db2d42fa02bac234d9721e1224aaa1ed815a4dc800c771e48f20dc400699a9c771e,
0xdccda5a4d92d6798340056173b7f6bacb7336a0d5a4d99e5dbafdd231f7259e0d002be56b62dcc00,
0xdc9585ce1e730bba1e6199605a1c0088677a1de25b533815f064a5b733720012a6820d863089ef6b,
0xdd0000f0ea27966920dc9e5db278004a9a019f72002874a9a083708baa1817973a1c00caf2d69c4f,
0x8861e89155de0008f5dca0a867cde29ea380be7d7337700208849b8dd80059969397750036276d6c,
0xbe42f9f41dc5263732650016d77e05c11b8995cb549cc64a6500279a0ed936554569435055fde400,
0x328130783097e7dafecfbe5cba1e8185a0d002654aa7bc21ff99400caf77cb7769dddc995f378a7a,
0xdd779723742d62d81ebad365c08a65de1aa69e18cb72bb7dff835587e615acb73a428f0524e368d9,
0x2b04dd400c7da56df211524bc887cdcc002d4be5b2df0003c3aa48a1c005b1692ea650009e9beb4,
0x75dd558b7d001cf74562df0005a15c4b92e00270d56c289b7b0016ec2e22de800586c37cf79000bc,
0x88a196a382002679b222e0400a1f7e5d7800015d914da13a48dd4b89b2c27df7f0003c39648df800,
0x72e7d0be7aa10dc5b17d5057d002248af84e1000dff757777f002cdd5e1b6f784000b8e0acde0c00,
0x595ca85b46e1800a078185b6a9a1ee6a2e5abc098880c13acd5b812782b1be4220468fe14005ad68,
0xc860e4824ce24005855b41b880017255cdae1c005ad6872dd19f71f6942f9eb211524b783229c355,
0xe939d6e39c00921db7856fe30007816ee28e9a1f7e921914df8b001db785f46078a0031f695b7,
0xe40004c9f427972394ef59a8176e7fb64099a26d87f8f00287df97264532e38007793ea1f7e6478d,
0xe400076f8c9e96f38f91002799f27fa0ed90d42b97cba02668bfdef94a1fa6a6d0ba03bd9fa7edb7,
0xc75b7e4000a06037ea72e4c003882ea6b92000e5e46799f3900d42b97e81bfdef80e9a9c82e7eaf6,
0x5b9c23a606e0b6ab3a32d2f94003905fddb9e67c9fed90d4830ae5f02668bff92bdb9387e6d80dfa,
0x7bdee94a1fe4a9a70af6069177eeb16d5cf6d4005fddb9e67c9fe83b64dc20c2b97de002668645ee,
0x397916d4009e67c0d42b97eff7bdee80dc2e5000e50e5e46799f27fa0cacb64350ae5f2e8099a2ff,
0xe2c007b9c241500b72ceb5083a102f39e7ddaa6802790002067e9b7e3c0077b8fe41b5a079476d7f,
0xe4031e2e849f02be2c0097f90274b46a21679880b32cea408585298e40000c4329ea4e7838b5bb82,
0xa4451104a2c11c202500b539600206274b499f950027fb6409e44009a2ca87f90001ddbd9fbe3e81,
0x3961465fa4444e5800e5cf6e5a5f0c4322a684bc82b2a40099f7db3217859bce5c0015cf65b8f5,
0xdf4e73a67ab33015b8cd92c1b9f408e5800e4047aadf86dca97e9f7bd8b9d5f96af1bcdf616b30a9,
0x74b140003a0d23fe6800c267e69208c240041500b539900284c041b1c68070883e6000b29bc11ebc,
0x7f57238b95a06cb2a79a2a40007878ac97a648c1648009f9ffc501e05eb2c19f97f15ee6c00c5263,
0xe74003fd04b539c0003a11e3fe3400a06749e20698c0096e3898e088e0000f287e377e8fe4890e45,
0xaeb4d970221239d9383023e805b871e7a5f1b487c079e00045d0e8cc1b03085fabb39e0036386a48,
0x915fee8800a06729d206e8400cc1ac689276b00011510917a0001c874e79e7c0085a1f6f217c831e,
0xe94001b42ec07a4001a59c355c7e1f9a321e4722722165bace407a300331497336bb310004e0f26f,
0x68f2c2424ecba1a6b3a90023c9d1fdea000adabad3422973a700280b7030e9800691a2e6f60862e2,
0x8e623eb000077539be840af4300017d0e6fa103105c00973070ee840d7ab0002345e5cea800ca92a,
0x37cbaf97e5d8e7ad7efb0001f27b1ef5b3af000860b68421167590e6eb800d0c17c1bad00252,
0x925d875973591559ac849e75e7212a7fdf99ceb3df3b3001ed7cd70ec8007c9ecebe5f5b3ad7efb1,
0x7b5f37c16ded4008ce4a893b4001d65918721279a135e7212a0be7d769cb6616282628a0587003b2,
0x8d608ee0008922b92bb7002489004ed5a45ed8008cfb449e2b4ab2ac6a489031b13b1d91756ed000,
0x823ba001274a52acab1a6a71bc77b65461a93bb9003b4ee224ede4a49d2acab1ac6fb6c77b400004,
0xef3bb923a247e6a5cdd6ef0009389141acd5a976212848202f9f66e027bc0021a86dbdeec008fa75,
0x758849e684d782f9f5b3c6b1b2f31d61fbe00248e8a6a7596421279d79b3c6b1bedb1def400eea24,
0x9f4849e68472f5e7202d5a1b3df562c6cbcc8dcac7b22b3ad432c414169361c009389141a6ab356a,
0x21279725b3c6b1b61f1d61c00397a9efd725d5fb38af62d8b9e67c0001fe3aa6fefc00759875908a,
0x31ac6dcbc7634589c873679bdc330d6b4ee40072a348d000ed1d8ee7bcef7be869a9f026a75964,
0x13a4212a1ea8fbe003bcef7b48adf38ea5ed82597c3be0023080961905f3ef4008fe4613b56917bc,
0x4a816a39855e87aa3001274ab2ac6b1bc77be7c9f6ec67cee1db8ad6c8c3bd9063f7be1096608,
0xa680f08007cbb17be7ca015a5b1f876f2a4ab2ccb9ac86a1493a511d4410c027a8aad4402aa3bc1,
0xee84f09a9373c3a03b2ee24a9061ef100006c6f5a5fb22301f0c0086a1493a51e807509e8eab42a,
0x8ea24eefb4001f097a24eee4e10505aa3c500230ef63f8204e90aa39665cf0646e8a457e1fe9be73,
0x9a2a95c99301840822ce9361720a94f1800d8e3fd823a893bbf1800ed1f3f165997fa093b638ff60,
0xcb32e6b21a938a810506aa3b40025997fc67cd0e423b85da248162ef1800f1a4e2a04342d1042845,
0xa42db08c0eac7c4001f2ec6806344342df39bbbe003bef13b47cbb19f2800be7af19ef5b1dbca92a,
0x7fbc60002f10d0b42a849b9765a9757cfb59f11f751c94592a7fa73e2289681ce06e15209e5c0f06,
0xc0fc4001cc74a719cc347f95d7e2adf01a96ba149968e3e3c8003885b6153e68ef1c005d99074a73,
0x41905f12085dbc6761a7f1c00efba0f127da03b561da76aa3df191f20a3ff1c731f6f9f216a73916,
0x1fc00f21d869dd29c5145795b821f38f514001765abba823b59f2807242fa127b753c80024e94475,
0xa11da53ab9bdfe45000f1e1aeeda96f7c01fe3f451f0ee9d869c6474a719cc347faad7e15d90def,
0x7267ff2800a02dc2288558d72373c9003c8761148ffc78f67bed67cddfc8002088095ef1c0013b63,
0xa1034f27b120fca9f5cc4a9a074a73191feab6437e07f0010822bc35a5fb22305c047260dce4a9cc,
0xe8280ec50b0027bdddcc9ffc80007f2a22493a1a6a7c09abc87c3ba761148fe3d82360972770efab,
0x751d659082001a76a8789cc8206e94c1a1773adb60de4208007610b93b638ff60f2224eed0b0010b,
0x7b67ca01dc0be849edd420800893bb93ba0440457cbb1a002f0c04342a849aa6e64d755c9f37ec82,
0x20c7f001f37dbbc20a86dde7c7b48200360f1e597c0820007f9665f42c82822055d87f00082eea82,
0x49e2b5452a93b2ac6a1ac6da9c752920bba8f53b731149f63f82360f1e590be849de10f026af2569,
0xf02c30d387eae6f7f9140002f10e8493a1a6a48a5d5697fa6f3710b001cc9f67f421c95c0820007f,
0xec7bcee514001a78866842e7da01cbec7bc80961295146a77086a349396261841722832eaa045000,
0x585fc1cc8ec05ed001274ab2ac6b1bc74825cd7684205965f0eea29451d64a66a6a61a938309f680,
0x7f9a964e342ea83589c829400761735d9d69aa05967c0225a986a4e0c27da03b1e8a3f80bb9ca92a,
0xb0c34eae6f7fa4364cda2940093a51105051f764681aacab1a884a59a31b72ea002447b37ab9bfc0,
0x92ca5001735dbba81659970a58fe46139f8915fe9beb3eadd01326869e2129400809612961a6a7c0,
0x209084a970749cec15fc7efc69dc009f680ec7b2295cc4a9a074a737fa4513a3fd8202971611f44d,
0xb0e02ee7790d033c1ca5003c00c24e6a61aee4008fc4ef0646e8a457e3c27fa6f9cda9f0cdcb0c00,
0x869a920c8a22163c06f61cd2aca8b62e7997b4009a26e8851400208451ed2942fa12775da059665c,
0x7ece2c062197fb97bf3c9dc000741b9ce21001ed759d4591ed002ef7ce3d9ad034510b10e4e7eedc,
0xb0c009de6a7b65fb0dd6751647b400bbdf38f66b40d1442c437eedceb6c30003093a1a6a4e5efd75,
0x7be5f88706de7a6ee5645c103f0400739c94abb90026ab0eef7ce3d9ad03452dc10f79001d675164,
0xca92a40d2765bca00277f09f2ec67c5bfa676f2a4a90349d96f2000cf248f080000fb09f1f2975fb,
0x277659f2cf3a2923ca003caf23a20f03ad8e6f9c6597f86f7bd75f20008be237cbb19f16fe99db,
0x9aded921141384c10e4e917637fa6feaded0003093bc85926b7cfb29f1c94a927f2a2f88df265bc8,
0x76e94e4614dc5caa39625c5153f5c2f0400cf1a3c6b1bedb1d92000f07c89ab79b0fb1eca2fcf23d,
0x851e4a3a90eb5e704175ac85d03adaf200068e9ac6b1b7844e13028d8e429c71d5816fc1c3ed59d1,
0x81e01575fb811debe3c800248f0607f223f805607a5e1687c10004e1302890a71a503e7a6a55bdf8,
0x5d4daaaead11e7131bcd001fb778debdbcc003875caabab4479c4c6f2c00575577edde37af6f2800,
0x7fbce0023ff35fed5a6f9cd5aa7c353701b7eddef3047c1d63c06fa0d8c6df2b1f3400f29f8f2fcc,
0x7772372a63c8ace85bd0001fbc07063783673563df0c6ac7cf001e1f37cd0004e13028d8e94eae6f,
0x9cfcb000daaaead11e7131bd1001fed5a6f9ce440d4dc06dd111f07f3d6c9967f2f9c8c137d58968,
0x98a60eb5fbf3400f061a6a5a1c6b1bc771ef3a3ff37d090df8f2e29f457564dfb3790ec069806c13,
0xbbe3d9ad034504310a4e92fcdf2e2f88fce13a428743ea963d0023fa6bc8805a1581e9f380096a07,
0xa41e7a883fb73b28fa6b45042f064ba9400d03cd981a1e99fb79f01a302c9983fde4009ab79b0fb2,
0xfedceca3e9ad14f400010a4bf05e99f16c76f2a4ab2c68da0cb895cc7cb00266ad02aa961da5214,
0x9be71c1dfe06f79a96c3f41fbbe30177b2a4ab2c68da16832ecc49537966a94005761da52a2f2e68,
0xa962f922a5002a58fe9af3a4bf220181c42d6a6868557b7006f36ce85ea50004e0a3630f03a90a59,
0x7ece277af6f400000e2fcf21a68da9efce55d5727ece2bdb012e4b606e219ced4a601392f5af3800,
0x7b63d0c24ea97cef425ad03cdca92a81fa698a60885fbc19ce5917040ded00223869a9687bf39575,
0x4060980dc2f440096b40ca92a81e62982217ee04967018f67b6821ba9400225761e0939be3d00230,
0xf44007eddef32fabe3875cb7d812adc8cc69cf22bec14189cba62945956e5a3ad0784492de8b726c,
0xc771ef45fed5a6f9cd5a3701b7eddebe363f3fcf003ca7e3d15d7749f0daab4c69cc14a629eeb410,
0x7e0bcab6fb31bd2002077f9a3c6b1b784c0c7756569fb77afdf4000a962386bd09a9a96871ac6de1,
0x95dcec1b0506f120031ac6de1159dec771ebeb7df49a9dc321c81c11556572b12c4800f33cae1d72,
0x805a3784bc9fd6c76f120004ea884112a59f4c007ef12ca92a68da181259971e74184109d6aa304d,
0x24e6f24c009817588c8a42a4e6a61af3c00f3e4e944a80c0439aa6eb35f3f43129815d5d623f4e3f,
0x2776a66418c23ac7d6001cb746fbf5400728cdb33d40032a4a9276cc939eda086c97000975d878,
0x8eb78f5c0069f77de37700127674646efd7002669aacce98e2d6a4bf58a155d727e06f9c6ac0d3d6,
0xf5836ac4631d6dcd6bd8229a9f5cf1a47d7001725fd32f60001bcf39ce68f5d2addc86d797343a57,
0xb385a85eb19904a09e8c43800ee6c360ddbca9aef6400d8e3f25f1ac6ddb779c8c77d558968729cf,
0x7edef9665f81221c0706f5e4e945511d4a80c043428a71166a9a1935c836438de6a5e7f66a9d6806,
0xc6b1b76dde7231d58fd52857fdc3d7002239dfc9003c93aa6aef800544a84425f419efef951003cf,
0xdf0a1abcf70006386a5d7edef9665fc07630d897ac5db1ad63f640099a6af265d7edef9665fc0497,
0x8923a011f343800c4bb17ca7c43a077fa6f9cc1b1bd5193adcefbd7f659f6a71ac6ddb3ddc8c7563,
0x4388a545755c9fb7be5f37a21c059f001fe3726f544007edef9665f8122125f0125c00cc5aeb0e4d,
0x6bbbe9c46f5d6077fa6f6ceb327c6c5cc970039a0ea3fad2ac8046c6cd7327fbe0008a54575c4800,
0x9c6b406c2aa3a3d1e3015d86e67c00ec5f29f1605bdf876f2a4ab2c49f2e6b19f9a830e9a4e25f12,
0xf064bef800ca92acb1a36872e81f316819f581577a64b85c06b319f002018523fd8c3c0e8289666f,
0xf5c0099a6a0c24ea959fc6b1b784ac5816f76e7cefbc1ed659d8e3fa6a0167c008fa6e893c100042,
0x7e214d59db9f3d78fe01a683010fc1ed65f0ac179bef707833ab7d9003630a259a43b579fc1f4fbe,
0x7eef707bd38fc33ab59f0032a4ab2c6872ecc5a0b0e4d8923a011f3f6800c6b1b784acc75605bda9,
0xed65f0701e9cfd90019ff6b1ac6de1d03d9938acc75605bc3010df8d59db9f3c1ed65feb42b05e6f,
0x1f8366adf700093a510c043f07d9ca92a684767a5605bdf8366adf6c00785605bdf876cd99f2ad,
0x92f077a4955bfd70003010c769a3ddf716f599e992e17d6806b3bde0016055de992e17d6806b3bdd,
0xf6400ca92a68da181fdef5d60f76687a64b10bd7002018523f13b630a242a421d79fd75d6dc2635a,
0x24892000f725d9ff6ea5f5f1ac6de12b1605bddb9f3d9efbc1ed659d8e3fa6a0125c000c043f67c1,
0x5459f0008537b018865f4164eb73b58fa248afbb67c00c49693dc00f0a4813a457f9519be73f0e5f,
0x97fdced5f09f0764a96a773bb0023ea09f38ea897523a002248afbba940022a779a8f77ed9f5c963,
0xe219f001fb2e6fdf6400916431165f7e3b57c27c5a9c87712a1dab2ab77c9c434f5c005464590c45,
0xf17d968fbb0019f68f1ac6f1dc7bbceefd77fb5630273f66659fdc8df77cc8eb3c84166f696a9215,
0x44c00916431384502a3f97df8853b57c0419f1765a9dc4a876ab42a0cc349c68e06c27c0fb930aa8,
0x5abc4725b3c6b1b8d1c8c756274513001a3c6b1bc771edc1d1c872044dc8736f744c00df16244dca,
0xc6b1bedb1d67c008aea593a510c0439aacdf05f367da9eedfe9be730d41c44fa097fb57c3c54167c,
0xca92a6a72c68b2ecc492001ed25c038bf3c8ea2444fc292092e8a6a6a59fca92acb127cb90e25c00,
0x68b2ecc331495b0ec5f22296f580f7544d97e1fb7be5f5ca21c04de9aaace986b1ac008bf3c2499f,
0xc16cd5c427971cd03584b6dded2342825ed0024ea682813a9444c00e7f7d58aac73d0e0032a4ab2c,
0xd943b23c87227b7c88fc4ea502893a51f4c27972047b40044c30f701c9cc1e97e980681419651,
0x736f70d66f445717f4659a690799e079d8b24800729cf4451100162729cfcff3f001fb77a04be23a,
0x1c87367fceded000921af1ac6de12b31dc796f581db9f27f7e356ec5cbd01ed6a770c87208533f,
0x1be4e9cdca73c63d8e3f7fab1f583618c00d022386a4e0c26ab37d07b77dc8dc115565729cfd133b,
0x7f5ed9a6d178e34001cb7467d9cfcf7fb3b001e1cefb19f1db7216c7edef77a3a966f6f557f5890a,
0x1c8735117b6799fef7b45cb0d66f78d717f669eec008d3a097d05ced625c5c873679bdc359bdfe,
0xcf21a93a34d11c8737bb9e6f77fa6f0d634003445896575dcb9f72370430156cdd1000729cfd1344,
0xeef44ec6800be7a18c630034088e1a93b44d1000721cd9e67cbdfb10d66fd01fe86bbbeec0000e2f,
0xa85c783e0f001e2771836ec007d922502b948800cc332ccdaa6ed226a8004a99e8d000dc721c8234,
0xde0aa9d635730aa00234cadaacb9226ee0fde333ee5cc7658076400ee25bccc0069eb9760992ee57,
0x4064bf5a64a44cddf4361f025b6ba8ac61987ef27f6c5764aa4ab5b6819d14800cadaacb9226ee0f,
0x7bdde8ea5997ef6f5621589685ff06729cf2290a1be4e9c6736a6dcbef638fdfe1585288cf19a35a,
0x825db5b1fb77bd558968a05ca4c937859635bace42901bc852003b17ca7ca01db0be7a6056c781fb,
0x2d885b50aa00162a05ca8a2198596eb3a32b327aa11e04077dbcb8120ce558caa003b17c8529f280,
0x2aba02425f9a8414177dcee935a28179b812a800938aa72dd1cee7d9cdfb0be7722a6a7fbd55c8b9,
0xe07bf39572488001d7a02425f9a8414173ba4d625a0cb171ca73ece8cab20b1f8c055a1c85c00209,
0xb702fa1085545726ec0020c69eb68497f002348856975d59aa0028185a19b3a32b327a5b885df5e0,
0x6aa800be77488006ec8a9f6802f3ad97ed40b02d9ea84c04ba20d8117e4b100089a1bb0017f6aa80,
0x2a85c9392272dd1cee7d9cdfb0bc8a7fbd5f266a5c8b9214b6b5052001625a1ca489fa6ee6a3957f,
0x148006a1b9480aa0032375f7d9a9625a3bf395757ece2f62f66aa807782f00fc917000148038bda9,
0x88ca793bb17ca7ca025db71db0bdfb7bdde8ea59bdbd5d8e3f589ca73caadf666f58a17fa7358c6f,
0xbf4c6302b1b37632a800f47d2b34aa0027fb64bc29c0000f40284008be23d005c00052c885c6a62f,
0x5c9db9e551488003966a2a962595cb9fd3a76f745efcc2a800729cf29f747eddebdaf80d8aa7fa73,
0x4c9ddab2b3644347f6cb98f972d122000aa489aa7eddef326abd8e22a800dd1755a679545aa00163,
0xacd91195d90002f0c24ef39bb0026aefce25ca4590ef67e0b6489cb9f42f0c24ef3922001625a1cf,
0x764005ca43379f8bd8b97642f6ef01b341b886719ce980d014ab5bb0027da01cbeb5625a29873d32,
0x29922000de4caf65fcb977551a102f8c8310ec2d9f65f97216e16d49d263819f70d04770ac2b28a6,
0xacdca7656354679a10b50be320c43b0b67d97e5cf66fd85b85b513e7767498e067dc3411dc2b0aca,
0x9a0475f400489755a5fed5a6f54684568e8488007ed22df723c89bb7fb56efe6f9ce447477c58968,
0x6ec007fb569be7356a445f5d1df0e89e962accbe2ea7d72b04059dda5aa4032d232e16a4e6301f65,
0x83c0058968729ddea216e0f81b396eb0a0940600709d90027da01cb2f168b35dd188149b2987ebad,
0x7f58e638009dd6572a0f83c00188b8b36770020f946cd2e16e3374683c00188145ba98d7c4492f46,
0x63a0fdd6cd188145956ed7dca782ce9b2c240609801c2638007660f83c005ade063a3ce058e00209,
0x92ed47a1019b20980dc2638005f64590df836aad31a719cd8e9e82f0e67dbe4bcd4ecda60145f400,
0xb0a09801c263800639bb765dd9dd3e9b2c25ba0041dc263800dd6f8f56cd58862051ca5ba981101e,
0xb0834eae6380e1670ace405bb0024590df836aad31a73639685adcbf567d41cb90be7ab35e018a6c,
0x302b1b3763148002e5dd4facd6ee19a0674819c2e725997f63eb431a02b106c36c05bb0016e9b1f7,
0x52171a9284aacf3bc488e59ab7dc8f225f5fb639fe9be737477c319625a2b3729bbbdaf8bf436,
0x20e657eefac17ad97cb6f0163ab4c614800171a9c8f22195e3a62d1eb5fb9969e5d55d040e5f705c,
0x1700018c52721cde7e799f27fa0ef772c359bdfe7b6d9729717f669173b1ec22fcf3bc90da90cdf8,
0x18ead18c00dc721cfcaa001136a41e97fcca602c59814946ce76e7fa0ecdd20ba8274218c00cf19f,
0x488007ee3a77bccbdaf8f5554589f8d59ca73c63acc6300320c89a9c8cc6000aa6a7ccf2972e1df8,
0xd8b746aa799fd5a5b3dc545cb7e16273eb348bc8254988ff07f4f63938630018444c1ea601409e51,
0xd8b746aa795696c545f8acab348bc8254988ff07f4f63939220027d9fc2f9e9db7856f5f4006a463,
0x44c007eddebe8aa001622a9cf6a5227ee3a77af6be0630e29ae4a5f0c280eb4630026a18f7d18c00,
0x784359bd6f581fe2a913dc721851115c5fd19669a41e07998b18c006a522255cf44d7119694a6045,
0xa118f20319a9e7f7d9a96273d227ee3a77af6be038a6b9297c30a03ad18c0018dc873679a0ef7,
0xac81e18c00d8e3fd809722d086828965a1b17000c6b1bc771e148ac1717d72c63ec5f29f16f76c52,
0x92e2413442b18aa001ef9665f811b31724eb6c309aacddf46373c5a595721548a6a1c148ca1002b3,
0x9c6736b88b25dff641737f0aa8063ff4c3a9aadc218a1001b361205965f022675c06211ce8e65827,
0x71126491a022c97829116b7234440075dd3df66aa043093a19bc911001c8d58a197575c4a141bcfb,
0x1724e9466410c4518e42df2713b025b5ca10025d5d61d9086f9c6ab13a3f0d1130031cc7b71c8720,
0x74571275adc8c9d003b17ca7ca016f5802f9ea84791f824927445c8d58a144def79e5997e046cf3e,
0x1c1b325e085d9fc81659c04896bbc354492000a18bf3ccf7c2ed9cf13b1c9171edc5fe9be73c85b1,
0x28400689a049c84ed5b361d67743b892a41878ec001512216f5988d30f01284000bc1b9ea8424927,
0xdf79d945ca696cdb38550266803d6edaaf9783a1284000ae5f3b3315456f5990285ed8175697eca1,
0x24d22003c29144e4440081dfe9be7324a7da01cbec7b0cf7c213ba290a6a28679a11c80b43b97162,
0x170aa0025dc4975851ae3ec8b25e085d8aa7f0aa001fb7be5997c5c886dbc045a5c88a1be716bb6f,
0x49caa8063f138fb5d7d3a886f9c6dc12a59132680fc6f001ef812593ec006ccaa7bd229665f18e4e,
0x172077f8929cc5c001137bcfb9665f6cc5c9392218c5c000a1447b17ca805bd600be7aa11e47e06b,
0xa30270a2511bc0093adc0a02c9ab791ac006b09dc771c1be2fec5f2a016f5802f9ea84791f81ad27,
0x1bc007a64b944b197204d8e3f5760124800582018fc4e90a1df365d989fb79e049665c887011ac41,
0x1fb79e049706b09c289446b00290a321410662887011ac6b00092582018fc4e90a1df36800bc6f,
0x579904bc9200204d8e4ef4c6b0006b983d3a8a4e852dc128280fe669a04c0fbabc1e6fa3bcb6743f,
0x890040020b284fb00026176712a8004bdd891fb88c24d890a100290a3c2727400eb42b9bc6e1e176,
0x494fb003b524a8e0f6d71300892fabc1e6f08c95ac3310380f68301210895a9d83ed907fe3093404,
0xa002f22e7aa109728400ed4a18fa2744c841aa842395b2246ec00a1002eb591e48a56644c00689b0,
0xc06f801d1399a6821bbe9f6d80224b03c23ac12200005d9513002800be7aa103f0fc004960b680a1,
0x27db60089a040314002112222e7d0116f5f91b9c4891b8c5c0404001e4b6804010005a9642246e
]

private def ch_2_1 : List Nat := [
0x3b88cd22003dab0dffaa6358911b0027aa10046b898c1c955bd667a64b85cc5efb5a9a2ce01804,
0xe631ead46c0092de95bde4b6823ac00ebe3ad01e8e44e660f6cf254296b88e6591b398c7ab513,
0x1026601000eb4781b9904900024a8e0a6b40b6d885d66257316b88e2117046fdab0dff48a9589092,
0x876481afd3a8a599724e274282a8a10ffb50102f0e43b9c66fc1d1324924a383db3de459a17b602d,
0xac41e072730fc007e2018fc4e90804812599709200fcd1bc3f010008521d2764879c92002605d614,
0x2480010006b385a0003beae7a12e6810006b384b002800bc42d6a7a9a2dcf740610662b3a8c16828,
0xb3c292111b5c004002669a2d60b41f8fed82a80c64eb0748c3aab063d06a5c0a10005a9a03e0227d,
0x9083ff37ad85ea60f44b9bc929e82f0e49b8ca71c1f316808eb760b7fca110005b628c0305d08593,
0x86a4e9444d10427a30050005c68da181cfb012405815d55c6f79de992e517ee049665c276f813519,
0x12c001c8119cd6c568133e214a383f001fbeb65f014038bf3c86a4e68d050140079fb168fcd8125c,
0x12c000144bec5a3f360788e1a9395df4e3f80405000038bf3c86a4e945a3e803fbe44d0ee6f915fe,
0xf4e458fdf8850d21767113434ac96caaead1a4f839703a3b31118213b2cf170009e80501400685ac,
0x35846cc6cf689a007c6e23a8e5b55b3e46f001f8850f8aca8e03821a2ecfb54468ffa21bc0057575,
0x175691a7061be8420f31689a049c6e211b35abb4748050002f0ee7dc0c089a0351686f56a449188d,
0x1b9b3ed3c77487f8f9149ac5c0006920f06cc5a2681271b8846cd6aed1d20fc000fc05171fe9be73,
0x419d2297ba4503f001a26905d80a0856314860690005c689a4175fcf1c5c0027eb8a181740049fb5,
0xed5b3ed07f740a59ac5c0015a918600fd6942a7d314089a21710006173061a527ed46a6cd7e5f3b4,
0x9ad140fc00689a41a63f4945d13a4282205a8fc61bc000fdf8ac85c68b31546875a6ad3683f00127,
0x10006171a26905dd803f001fe9be730fe840bc3b9f65c314089a0400186f49fb56cfb47487fee8a5,
0x2366a5b15a0b4833e1f8852d8b568eab61732b871bc000fd5df4e45f3e3f9f5f81365c314089a2b2,
0x94c8e0fc000143f9e82f9f46fcc5a268127ed45c61c8e6ceb2e23b47e5d88fae99ac0945005003a9,
0x1700049fb5171b3acbb47e07f2964391a6b7fa6f9cdd2ee91442e7d026cd2402e6b89ff186ec1b01,
0x95dea1c800749ce7526e5cf067a916bbf03bdd1f08eb1062e21731cc7771769c41bc00721cb72962,
0x7f8d69bc3524af7721625a1804cc6f0001502e8e24800c731ddc5da7107f002178617c1bc6f0024a,
0x7f03486306ab6db2486f0027e1bf781bc007e0daab49b001d21be6eb6ed8795025f97c742b27e243,
0x90e467f8d69be730d46f8e378aa0727f20880b015602c862d8014001fdd272c6fd8208f1f075cf14,
0x8bf3c86a4e94475e825f10505016a0a44600fda269331497a92366aa12cd20d69428d29f4099a09b,
0x7bd05938038686f0008a3ddfb0fc60c062197d05402dc0fc00388de9a8600017258d510fc00ec7b0,
0x6812722c9724fcf81dfe9be736cc9f06d767f2059670122405001fb1be5997e04885b3c049324c00,
0x27c000c26aab476ef6531f508682c324c009815d88e1a93a018ffd30fc00016800be7aa103fcc5a2,
0x85edb07f02c1c0b0e434a1093a006a1e5a02649f5abbd41879001251f4795e07900099b0d64ab1d0,
0x180e29a97255c2c2609b9c6dc070930023d22c930022386a4e9473c104277a5e7a329013a3f85157,
0x22e6aab497b0c76072737fe495d9f022c00cc5251646060f011cc99003cd98a808842fc049368331,
0x7f02c1c0b0e4250d27aa10996808ba02d8ed46a25dd89247639aad010005916a4d10360c9700030,
0xcb80412c0568cfb81c3f7ee049665c24e238687993a51cf04109de979e8ca404e8fe1455e17b6de4,
0xc81813343f000089a0401680685ee1c6af4c6ca772dc8c771edc5db58b20604cd0140014b2a4ab2c,
0x24c00cd73622c008c22e2a089000891bb001e4005b570418520031ac6ddb72dc81731dc7b7158a32,
0x41a05972412761526c00f1d5e8fe1513a422765ca8c9b000260823f080008cae185c990002d10266,
0x1ae12a8007a43fca89f6c0932645cc731ddc5af71126294008be2d28400eb25627c00488898209b,
0x14007bfaf9f16c76cd20024b944089a0c37c9e18dcaa85cc50023994a1a30c00108089f40800040,
0x9f6f42f0e5b34ec0000572c2f0c26ab34bc619d573e1633723a21c1d60557e96e57efa7ddddacfa8,
0x73dd5daba878288d61fa7b9ddbeaf85ba03155c26a095205e6c5e8c13481000e52f2cd3dc000bc93,
0x6a10b001cb3def45c9630c26a3726fb3508c8f21c7c8150df49b3a87f76a5c481001d3df50800186,
0x93a51698413b27aa10089a0402067d9fc309a9db722cd4210b50c556057b6a0cd204005b965150cd,
0x1f2348d20023785cec3b000ca92acb32d44c00c6b1b205e978651a0e1a76d663b00094bac27cc3,
0x450f71bc90e817258d5a20cf8852d5a38ca46400581115be1420cfe3e28e09ccabe6d504e6f27914,
0x712400271ae04c47c003f8f8a391b0027a0be7da011986960447c25be140a0fe3e28e4640093a51,
0xb0321df31f4d00086960447c25be140a11b9f2807202f22a84364dcad37dc8f21c7d1fdf34fb02dc,
0x9be7158968bf9dd98e16c831fdf0c4ad93e87ea0022c59b5fd450009f2807208a0c26a47f7d07323,
0x8346ed53293400160447c28504e4d0833f91b45279a125f329c82d42f9f441b6ed572c2e2783a,
0x45090e826a97ecd464411bf4a56aa05ca1402268ae05a4d27c7237dc8d0bc8543c7dd1df0c4588c4,
0xa817585134a002f10e7a9a05a464005bd6c86a4e1be5fe81140012493a513116658d0a3de7d31000,
0x58111f0a143291b9f2807208a0c26adf51f21723b3b2172b1f589d146400243a097ecd1046fd295a,
0x96560447c28502846e7ca00b50be7aa10d9372b4216dcb384110e6817006a83042d8c40024eb6d19,
0x4640086911f0a40434dc0a11f850d9a3ab405b7dc8f21c7f7cacb4f072dc450003121745119e761a,
0x5919e825f1bd75370d69be8e492bad1edbb380bd3306da514000ce40ace4900044640434d68528e,
0x243a097ecd1bf4a5a46f000839f2807208a4524e944430c26aae37d06c1cc8f21c7dd1df162ac9ca,
0x8a2ea7d49000da8cda2119001625a17f4c8c4000c42367aa11141bd6685cb740ace1bc0086a4e,
0x3977e902b43695d0032a44d2acb004cb8a112e1731639338ce0025f34a5a98a075440058d6931134,
0xc7b2061c003395d7856f395788e7ac85e4c5f800011a688151c3343a02215e00000e2f28617cf1a9,
0x638004d17e598e561c0444da68be2378551c3221d0e805f800286de7871beb370931a6604c5c77d4,
0x6417227ab436554568e2301debf990000a7550daad02b0f0dc97e3f805b5a6841d86a2640002b056,
0xe68d9b1d5456b4d970e245d9fbf9dd4facb68c002d4c0b659f0034305f0364c0076e7cb65ec639a6,
0xe79147089e001418a96e6b000551113649ead1aa001908bf3c699a33977e552b4369a30017227ab4,
0x281c5a034500068de100e2fcf1a66a8e55c89ead39a366c791b4d9703345f1685a1f6b1b76f1cf,
0x3738090e4518132e3a06e3ce9e2e72bd96e2a673e60a90039a366460cf07451b00021687e286f1ae,
0xbfdb1000e9ad39a3642998e9977433bfd143a4000f0dc6d5753a40000e2fcf217699aea05b0ad03c,
0xae3f97e016d69a106a2d85b3000a976de19f2d929d7820d8e6c65a3a6176b8a9002072557577a04,
0x29e1786a4ebd0302a40001113c6c9e2a4ac699b344640370d9ad09e001db7867c58083366b40f0dc,
0x5f89e284a9ca9134ab2c33b2eb784b315e927e5230e4e2a8902780076de19f09f8e7ac949ec1024c,
0x7b1a1c6ddb784a99e6d901190639a66cce56c4e9969ae85ca900113339a1010aa92c9f7a5a100284,
0xa94d19044cce0116661ce561c007856f394e961e39eb24c85d900000469a235475305f113a400,
0xc60d60034d97038d8c4a08917946fea31dd9e2cb87d3ea4cd6a80089b6c5844d600134574e55995d,
0x28767eb4e6a63781dd5bafe3859000111f0a40a1c4e0eab4368d99e4b535ac785dae98de07756e,
0x3865feb445da68cbb0ca6d4006f2934f94abf9b3002176b9ae002816417583991818e79bdb77f590,
0x4a89413d4f5497913c006d9b8de04fd8282a18bb13c00251476e0940032dcafa52386a149bb0002e,
0x73db5bf9ddb2d3e6b22a68ea056a791000889a149b690a2dfd7e81332ac5837adc1a5fb3c4e8fdbb,
0x2873c0111369b1b574d63959085a1f6b972a1d9f9beb4e6a71b1f4d9702245c486cf9dc824e9471f,
0xc5686687a40827c9e001ec7ca8030e4e0c0940039fdf5625a2669a9cab309e0be7da018700e2f,
0xe98900c3af97edeeb4329bdd5da571bcc7761c0092c9f7a547001e42509eb6cc37a64b168089a0d6,
0x51c089a05a10006338c5685e930e52939879a908df5d5a12d55c42fa01e3ebe5f9a4319bdfd13c00,
0x97d6c441e755e1427690a359308468b56ad0a468001d713f1aca9134ab1ccb004c771ecb8a112f20,
0x4425fbdaf8704410d8dc9beb11984ea30660031c66b71c79adc8723640005c5626193061c007b3af,
0x9ea830bc2d9f6e1171230027ca01c80bc439ea6858968d210b684b815475429a56a17273dfa48ccb,
0x20aa9a0aa000c38e7ac94a4e946dbb36d585d08641237b2801982f10d0a9ea6872c06b9c660009e,
0x9f680bd2e138c5ccc71c641a0c7771c79d74237d7548e6bf207357162126230fd97ccf630792a800,
0x6408ec777175f7d756dd6bd71499eb9a5fd81a6f6c83b973608ff635500055214a3caa9ea830bc2d,
0x550000205a9a05a001f27a6518dcfb868aa85d540205a9a0aa0027aa0c2f37e329f680cc45c6831c,
0x21c6dc0087002db16a7aa0c2f0b6329f6d81731c6431dc79d7df5d5c817178e697f66f9cc3b046f9,
0xa0c2f9f68021c751a087000fb295234971c641a0c777175d08df5d5239af73571230fd4a25f1e58c,
0x909272458aec9d648aaade0320026a2a8c38e65293a515521721c9e1d468a010a58de4198660027a,
0x276141a0000205a35a68314ce2796658c40019e9397a630fac93adecc7af97c329bda26811011478,
0x6bc8c499c4495a02387593a58868680008f245951d4007c894ec3af97cc394a4e5b343441e7be557,
0xc8008dcfb2645cc7190c77716bc8c499c4495a02387593a5886875000688dcfbb845cc7190c7771,
0x7c894ec3af9665f30e5293a515b217d0c45241e78caf9cc45c09da26828c49c9112a3f1ffb2927bd,
0x706170185458ca7605c81a0009ea830fc660032a44d2acb004cb947198329ea830bc939f6801a075,
0x1f234a5f30e39eb25293a5144068b374a5ca1716a7a19a7d0bc6600094240309f46613c0816a68,
0x168c57872385cc3eb252939c10167f151db72181014009ea830be7d76c5c8ca1759a1a945e90fc3f,
0x5ed81334660014716b5a42c8197ef1155432fc2baf5817803f00004c7771c7947c832119a370fc4f,
0x1a8b14d11d4009b2c27dc68000665b965780bd73f6ad2274b0bd57dead18e5f068660005550da8,
0x1987f6056e50c3f001e02f47f4b94383a6c1fc005edca73eceb490170875157452b6c21a2b08007f,
0x9715709e018fc4e1fa4ea30410fc0088e1a939a60c0439a323b3721dd4c0c7d57e1e142765c0fe04,
0x79ddec10660fe5130e1a9687e81e3f55e010fc003490a22a5f93a2186b0c198000fe3996a0781259,
0x80dc2204000781a97c7f001815b9431f80030e1a9687e81e3f55e01198009f67f0be8476dc85b163,
0x32ceda30990028aa202f25000ea2fa7af69a2a880bc8700168a056e2e05550da5da7a8be3ad97dee,
0x318a485a8a8389d6df0e2609e002032c25c27400c7e70694c67adf4155c257c9481a008fd7413828,
0x2a800ae2c70e684c2cdc9bc1d06f130740021fa877487001fa83af6be2fc25a031c5c229400c7da5,
0x5d8c2338004ab2bcbf30315b66e1c54acc50013d502eb5aa10314001cc6a148b000280c4c17d0f10,
0xb3ad4370d99bcad06e7106830ae81dc3c20ab40d3172dcacce16c671615807400689a01cc6edbc52,
0x154f0775e6b6693a3f8983a03818b29665c8fd81be1ee136009168c5dd9fc10aa0bf5a10a849a30b,
0x1382409000d8e3ff08e529cbc9a8360b2b1b533a1d873ce56194fb94b649635f031400c7da59c0c6,
0x2b223544c5001a622898969c27d0a18395a093c2394f79ab9d0d82cac6ce189a86732d3172b31400,
0x70d6002078046b8fc6b0022f2b1db29cce0001b886719ce5fc17a8775eebdaf8bee032e8c58bfac,
0x1acefa68d6413137f4bfbf46b0036393904709f43bfa8f4f593bc00a69040c26a708367d2b1ea273,
0x902400280c3bad0eb13b35fd2fcb8bf4d6001db9e67c9fe83b64a720fad97cbad24b894960be203,
0xf0824972f8777a898e6f0e684370d600203d8e4e0928035bad97d04090000bc30a12cd3726f2e3a8,
0x3bc2fa10dc9bfa8776f8c13633dcef0027da00bc3dfad97f9cd8e5cc4dfd9bc3b372843bc0090111,
0x1d25f70a0c6732dcaf3a1db39ee4c28c3bd82a495e9f07cd2d634740024e3dc1cbecfb0004e9159f,
0xb7c12a62d23f52acad9bcbf30ccb34cd5b64f549531643ec00cb5abcaf3a3f400a815ad685ab501e,
0xb51a8a60f0eb764c34479a0a042800ea1fd776f880c36ac6ba378fb86814189a8154f01d0bac12fb,
0x9ceb337035916c137b7fb375742a599702c1364bb5027116983140080c3645317ac44d92c1c18827,
0x1ac00914f66a0cf35e93a610548c000ee8420cdc916981364b09cfb0002f22a7aa10c5c1b013ee6f,
0xacf0e7dcfb973170d6840b63238ed410523845c25dd05a4c2233eb16a0123da4211c46b5c2107d1b,
0x5a16ea05ca73dfa339a61ac032873c358a73966a3be3f3167da00bc3dfad97e1ae73137f6069be73,
0x2873ce77c2011a929c6b229c283a65b7f043bc00721cd9e67cbdc359bc87ea1747adfd250c500162,
0x6a4e59a88a0da98ac4143bc00785f4e298129c6b94804494003bcd2785f4e29c229e07948ef00003,
0x9e927002c1914f66a0cf35e98a7b9949400ea1fd775eebdaf8c4e03d8c2f9e8ef494032873ce77c2,
0x2f0b8303044b4004a274776f8d6603839c24ac0081a11709280027d2f39cc4e0649611605c24908d,
0xc112b2e39c49000869270bc1b22a7aa13010d52db0645a60de13a3fdfd0a9704d09e4b49c004af9c,
0x106b699275b18183947001e138e7a49c0000ca1cf0041ada6dfa6a49d6f5991137e7aa10be490ba,
0xd8e59be1dd2e3a8e712b550002864c784c34900097cef9be73acd24349478de4f86b41014ec3bc00,
0x1163fdfedc42a590b1140012d4ae5980f630d9148ff17ac462071a8b70f028268d904745000e3111,
0x3f52acad9bcbf30ccb34cd48b6db5c5254cd775e591738ae5b458ef0026f9ceb30d514b06451804e,
0x1ada600f3c229543961a9a914ea1fd776f8d8c368feb1ae862181a899455c12fbb7c1290e45b490a,
0x2b223338fdeb2377c8fd00151eb6800be7a7856c6060e3f4003bfad9f2800be219ea84c052401147,
0xc10302e2cd1ac003dce59f6cd0be7a1f8b8dd704914be450002864c015e91ad6c6056f4dd0a0022f,
0x340bb1690798ef000c5589685ba81729cf7e8fd3be4e9450a011471ada64516f444e39e8be2ea7d,
0xb6ed3b32ce8ca7aa10b816ae67eb49be02cd425f80ebaeb44518e808a08537a4510e2170b59c190f,
0x428005be406512c428007e9fdbe97172ad929cb85be406515f4b0fd001625b9ca73f8288a4e6a216,
0x3f50ae0a223dda899d6f445e37ac83b6e165c5154c1c23f40057d0a29ce59a9cabbb810bc2d7aef3,
0x1044ed850a001eb7d1e370adb456165c50a000038bca1cf004698ef721cd9e67c9fe83bdcba0d66f,
0x38288a4e6a10a29cbc72ad15c5e37f667428005bcac949ec011a62550a99dfa7f6faeb65faf5de,
0x6e5be3948abbaf30b51600005868c335311546e5885140024eb46cd78da8872421145797efe0b90f,
0x7d10f35213195e6a4114001a88724213a3f0ceb445805868c335114546e57b3430bdc2c309535000,
0x5bc7e3f400721cd9e67c9fe83bdcba0d66f4295f4516f581944b10a000a72f1ca5c5fd45669775eb,
0x78ef799c359bdfd450003f50a5896e72b82889a885ad3b32ce8ca7a7845ab99fad242c97fad9f1db,
0xa7cf151c0097cd293d5188e92832016dd2d0036769924001cd7f66fbdc3545800e0a22b45a56a1cd,
0x4800081916c771f6961c9084e8fd24c8f21c8a134b44405c9fa46f751db783120a7c44000958056c,
0x7790f352131969079da988fac54404d0f117b1c22ce078fe9c804d40031d6d12d0026abb82f0b6f3,
0x6dc989c70e0bc1bc2cd400269781eb2510f0011454c449a5e07adf4480e54b5cd3f6f762c354566f,
0x7a27a92e540be323ba68278f34b400722799f27fa0ca72e8bc729713510f81916c7670491e07adf4,
0x839476df739720351c002620481e719665cbe30709c1a93a940481013a3fb6a9007d47001f4605e0,
0xbf0a5d4e5f348a50031dc7da54932349ce5dd321c89de4b670d561687e685bab58ca7a3cc5492e4c,
0xac61a70871c1957cad9bcb72fcc332cd3356d9f652eb7758e0a84e00012ace8764986a615570027a,
0x22db6d714c52ec35da508494b0002f0b6329f68085b6a9a0bc3dfad97da8022d4d8f828fd5134841,
0xc1a1cb08dae1c29a654b562cdd8d57ac54b000bc3030456000b515755c00cad9bcb72fcc332cd335,
0x4042c97dc2eb6802297a001a81522287e6852e802284370adc4054b003ad97cd20b1c2b38a21c691,
0x20e295e05eace62216daa683cce0a114b0fcbc3ded419843a00d297fad198009d3a82f6fd62000,
0x9a8a577af6be06080c3625866198001acfd3800001005eb24c2940019bac930c33de7d0fe7a0bc66,
0x10052964f7c805001a688c9696a3781e6077a04be096000d27ca5feb6800be21c30960012739774,
0x81cb38fef905d625a134980392c70a3ce683c604a47070cc46ad2f0df547da45c002398ddf229400,
0xbcc50001c876cc42cc003ce685e0500be80338e92c400785f29ea839682f0c7539f6809bdc8171db,
0xa00b30017258d8776dcab64b1000b12ce799f283b642bd0e6f13dca14266c31245c5620b42f45877,
0x15800698ac15a23258a55445c974502c4c4c30b376ccea0dca13d623505000221d0e80310000bce9,
0xddf47c6b16fb63964d22c400c7d47c8a81858b1001fa382817838125800544c405f1117000e7cd4,
0x9f4bc3de1a2c4b10027a259a551f7aa05e0e04b30002d8c8319bed4078b173dfa38096a06f9e0616,
0x7d1e07c67a0be329f680858f71721a2c65f6f8d22c400c7da551f21c8a814b7812cc00313ad2cc2f,
0x87ece8c85a92da80b05fc04b1000e59a85658968df5cac8ca776f742cdcf380b17e86619800a0781,
0x622a777aa0a898413498001a587c559c16e780ce001cf381fa783ad97cb1ea188accb81a0b30036a,
0x17cd4001625a1cab67919a0ce381e02636a87ecc99dfaeb4b197c980028198fa89bdfa2602b3725f,
0x351717f5159a5f47adc225400728d49a39135000ea06b780e90036cdaa1f45b6916a4b6a174c190a,
0x35db7a520719800888d472a1f9a391350005c5538712c9084e2d23f6de0135000736f70d4959bce9,
0x1996f2b16076e799f28320c4fc8c982571f69721c88d49c1f4781eb78d9425055b66d1729713da06,
0x5bc5c77a049706088eff0d6fe15e42a502792e51020288fe0111a9bb5c209c70e0bc1bc2c9500127,
0x8271c382f06f0b260005c5627239f9e67ca0f236967043de1c87227d1e07ade3819866de076c575,
0x58dde180986de065d191e50c0bf898002078125c646ff81835bf85790a943ac27946d70a23f8069b,
0x63855c87227d1e07ade36515f252d0261b120db72665181a008fd74139e63b6039728c09c980016c,
0xb67919a04f3389800095728984d1dba0ed9e466813cce254007239f9e67ca0ed9e4668c8da59c1e1,
0x2b16f1704488e69a49f4805b7110006c4833525a5829288cac001ca87e68e4499001624d1ca76e83,
0x254008885790953870570031f254987239f9e67ca0f23695e1c8722888995c553872139084e2d23f,
0x2424e868ac002d1453638fd200cc90ad2f5214ac00207301c2b451434a5997f638fd100cef5ad085,
0x254ac708d4b451486953482132723fa720115c002fc0a54e9484de7a40d4000d2964ac2fc0a48294,
0xda6fa77807a805700171459159a5f47ade0618576c483708570016f5b05c181de88efe15da8195e3,
0xdaaccb3a321689599ee678057001faeb65f2c42cd2495001cdbdc359bc5772ad9e466863b6adb05a,
0x9aacc2a4a9001e0623a89bdde3717527000721db4d095002799f28313de115d625a1ca266d9e4668,
0x4d281729b120dfab67919a3ad97c9c5bb492e2f880ca92b0dc9bfa87d1ee7089c001725d4de2b000,
0xc7d7258d873726fdaba8315e01580019844256799f28315c4f271cd316f7780359bfa81100058968,
0x4d0989e67ca0c837e9e193fad97c9f3b05a15c007239f9e683c8de1eb25227e4c1585a02268c8617,
0x9a2ceda8660028115d27eb252930e529e6a30ecd76f74754f79f47e779470be7a781887e85700095,
0x72857198954d2799f283e46682a5087876a27c5a1100049fac9489f930e59a8c3939d53de7d10f5a,
0x2f5faaad5c7dc50000a5eb09f9305a85c4b0032a44d2acb03212f2e0c800c6c05140442945658968,
0x9720496a2886b5793981028439a1e02f47587c500021785b6a9a05c6a0f21304328e3f5baf20d047,
0x8a056002ccb385ab4a4b214259720496a2860507345be15800c871f74671142ccb385ab4a4b21425,
0xc7da5deb221524b337461400015a16daa669a1a81084c10ca38fc4790a91028f1b529f216016fa5a,
0xd5f7ab6b20a8348fd1c15a94a41e71400009e5cc0e04035c2b6cd203a8d158007285015a717441b,
0x472008fc570005059622e0a4e945a56a030425d19c673b347f6387e028c050cbf7805f55abd99e13,
0x1fc41b36adac80a301430a8348fe8ca991c04c568502a001815ad3719800781072f63c9d9560d70d,
0xcb72b8d06e1d47edbc845a895001a0b807e001ff8298f1d4000e91cb3715d8c56001e786a4e94430,
0x7f0750180016c981bae39faa516c006827b16e1bb8fb29ac5b0036f5a97637498002ad1881a6a19c,
0x7f07516c0093acd0c03d000950c0eaa62a60503dac818b500692c2704f03036d7345a86732dcac5b,
0x92e98a982704f03036da345a86732dcac5b1d46eb8e7ea9406000986827bdca1b5d95eb8cfc1d400,
0x97e233482a01856472008fc060031570a041580050e0c15a3f44834c56ab11e680f495018303a85a,
0xcac7ece8981b8560020046a3f973630a80059466781072f6708f276559d19c6737e9f70d4571702b,
0x4014a4020b482ac37151702b97f638fe23868d20d29815aab300ea11e68b504092ccd6a19ccb45b,
0x19ca15f8615a71018004c981782708f1fa15c005af869cde041cbd9c23c9d95c73df70d6b21fe4e,
0x20c8558c57001cadb268e44500026999c9912c00004028b2318da3b44c32010a10c800182f612c50,
0x5a8e11694171c2a5a2603800e80834356f17000bb830bd75ab9a1c90a4413a3f89bc20cdc2396b4,
0x2e563b64b6058000bc1b03b060380012de07ad591405788b823264e6a2e61961316a9003ba7aca17,
0x59902254001d563215009aa59ad09093b638fc3325400394bc481141d40089a4090e2a4c120994e5,
0xbcc2f0388a15eb8450090380089816902431d54558efe180160008370a264c2432700020e652556f,
0x7ad59252066de0c846431d40073516bdc354566f03a3c315e00380012c50781eb5649c9941670895,
0x39f722799f27fa0dcb5d04400e2f2873c011a6039a51d6222655387242910b4899b7038009c1e0,
0x15222595ca87dcf99a68ad8472be28a45c201c85b5094001a5c7f551524bc8722594d1728cdb4875,
0x2509f8bca1698042500076dde7856c27c00c8c9477b742500000e2f2873c010757f78199c300ea3f,
0xab8a50038199c300ea3f88a1c87e4299af2f0912912b6396267088321569b50b902b0428c002f704,
0x2a5c28011c8fca30013a50626580a90003436a4629c00729cf28df7295a88585ad1a4b28c008721f,
0x2947f939a80501084e902d8005957b4e8a9000038bca1cf00469b231d4a359622e0a4e99c43ae08a,
0x1a688fac5470c310c900323018b658ce52d8005b86630c00780bd1d781747d573e737e95c7deb2,
0x99b047080a216d42bc00394a7e06c27eb83f54d10017d76de10149f5b30430cc9c8c062d9632a4b6,
0x2bca7346c4f0b7e13268b0a1fdab82945a8d1875002b847ebf8fc4210c4790a280d2bca461f144af,
0x2873c011a6c8c755b96be083d2e30402a45300b52f96f1d40041de01d5d19c67328c945595c729cf,
0xaf5fd2bc0088b829383d10cb8b17042f4a30016e3be2269494001d772e7d9fc2f9ea84720b600e2f,
0x28c0073dfdada28b2c8a7086d40477c1aceb728e858232daea07c92ac0d100012032b22d80069667,
0x28d35370d92d66fc10af1521c87c5192e68b10431303e93a71d8c289665c06f07478d16dd414faa0,
0x97203e04e54d1912d4d2000bd35704144af6df73970b41ee8c344005053ea80af003c29011113a42,
0x66f2dcbf30ccb34cd5b69354cb0ceb0012a375a2174ea0006a1c126600dd001345c8b5350006df73,
0x97ca2a461cb08da29e7190e460cf073af603b32d3772b690eb0012add9b866d4c525733b0003ab2b,
0x1f25cd8cae45e3fa46b111e71048eb0008a39496e04eb709be1f20397096001011c6ceb730685bad,
0x5c00cb4ddcacdd00303c181f08410a40ea000dd3a9a4d80dd0008520edc3b00085ad2b3901215c2,
0xc10512e69304022ac4170001797ca21b70137836a82b13752acad9bcbf30ccb34cd5446d94252170,
0xb2fab872c447817000179665c2886dd93ad870473eecbc1d1e0cec405c00d8c17c186d97d0c644c0,
0x914dc5fca7b08b3e70960022287c998a2669a04393ad4b700928c964d0178fe461384cd8e42970d9,
0xc05f7288af28cc01383a916c2370a75fc170023ff083418068e00c0000b8e70a30004e1303a9a26a,
0x1323fb504790809a440a01f0402800154a6b50dd001f11524b3341798e3cea2749bdfaacd0c97d88,
0x5b9f11c45492c0a05eb6aea1f08e5cea26fe4ec1c06879a8360280085c1705c009c673ea21f9a043,
0x3726fac4cf7f417cb5abcad9e028004ab2b66f2fcc332cd3356d942525485b75d6093805c00b38dd,
0x97e669a16e3bce0a22b631085e4443938553c1347e954e77638fe91c046011c3e9c4ac0da93a82a4,
0x2c00181753726fea1e602e972166aad1b002c0085e1a93adb18c0d02e9002c0002901d68ff28259,
0x26a5f9b06aab4394dc5c817001013fe5f5b8ef38288311347e8d6c1b0102eba5cb509a8dcad1b0,
0xdc91575f3c4e1ace9a5df1622b328e63300dd002b6ae817d365c0d817002f6c05dd06e73ea03e,
0x2286ba5df16204101ed401c00377c24444a964dc9bdeeea0dd000dd9bfa83a5ee97caca5d103b0dd,
0xa104f029a802ece32e16a05fa0f81785c0799a6a5fba66c3ad20e5fad3800f39201c0037a9337534,
0x5a96d2ec0a0012a1a7b51a92614980238c1b240b00380994dc4464391575dfcd9e7068028000be7a,
0x25a3ff0834182f62e4a3b516eb087139796c1b014d05492ccd02f2b66f2dcbf30ccb34cd5b64fd48,
0x2817ebad97dee3fe639d2ce819fd9be7385eb30d5f71ac4f0280a0027a0e6f9c5c711ac0002a0e,
0x600c14ed973bc00cad9bcb72fd9b30cc9b6cd335374003711190e453644e8fec211ce5b2d912d06b,
0xcb5bbcad57da2b23c4001ad3499535df8f737ac2c04a736a710ee5c90e463752a1a5571a926ac985,
0xbdb017f4a70a4da9c64391a960cf073c52acad9bcbf30ccb34cd48b6db5c4fd4c5dac384a503cc00,
0x80ecb2eaa037af6c04f14ab2b66f2fcc332cd3356d93f531485a8f100134995353dce537b99e06c2,
0x52548590fd0012acad9bcbf30ccb34cd5b64fd4c5216a3f000e06c2b35fd3642991a960d0339c707
]

private def ch_2_2 : List Nat := [
0x17aea0345924ab231d96665674d908000fd409c0e6c5d861ff5cce6391963f4001a88e149020014c,
0x3f5a0435d217908ba92f0345924ab231d70905ea3f0004286a30b9b5ce18434005a9646013342800,
0xa110001fd80ec4c1cd90ce46420000349203400acab031c69615263f40039640366c47f4fccb72b,
0x4ab2b66f2fcc332cd3356d93f4f56a5b4bb28800cb72b1a46a428fd3f4000540dbaaec2d812a3ab1,
0xadddc42967398bb0006d28badc1a91870ef9bcf320cf10bba4e3671bd8dfa80fcb2faa42110ac0fd,
0x4d8fc000d9369343cc00902a44e62b4f2613c4005c167615363bc004ab2b66f2fcc332cd3356d949,
0xf1da41c8003f1f9162e8682557592400113521318af0844c00661da499c0e6de5edd130016155579,
0x2ef2dcacf390246a58e503134b2eea2d7aaac763490724291317000748c13d0e63c5976807249946,
0x3c4006905dd80e6003adc18691a8720025997fad0ad0c114639be427e87f9161ce045cb138d9c429,
0x9beb344645a61c24cb805d77f3df84362753600085b6aada178a1be44c00bca6c0c10c0026abb5d5,
0x4b0c0d8c4a946a042cc0000d62e384b523ee21f94b0004d2652e96fe64b949c0044e81c4cc84a206,
0xdb0020d345b0bce64c0000641da4e4b4001336393bc1e21f94b0007818849c833ee849730023488,
0x9bf0e30380df8884d30020cc00026a214c0300004ab2fcad2c000731a8c09e83b2365c4b3c24b6b1,
0x36000360c06ba669a085026d441b885d9f9160f98fa8e86c679becd0f090f08c000281c4dfa32206,
0x41acd0528e8563e9d5ff4b4002402e4d70020d060012d302b23000013f7d9ea669a9aec4cc839e6f,
0x217cc12c1cc6a360c0584f94b5f98fa6b860c0002b3ac8c8c4e1644dae99a686a08502622b507f,
0xdaa81c4f0e7e8c89beb3b05f74a2879a86f0da93c02f621083775664d1052e64e29ee07e60ab252d,
0x5282e0e24ea4fc28692f0006f20e93c00884bc007e86ea057656e163e458b968ea3c679cc1119c00,
0x43800cb4731ab2b4b44fdf67a9a95d4bdfa19e8143ab285b9a9c41a93ae5048670012f7094d68f00,
0xaeba7d365c1211719d2a4b3301bf9d939c243b6aa071332211b04670004fdf6839a95d7253d26db8,
0x9ceb3748c148b885864e86cc00012a4b1cccc12285e25adabae9db8d365c26e4ee749b0010a302b6,
0x361ae99a6844c09216d44b400adabae9f6a87f4d9704fdf6839a848e7763a4fc2e38e56ccd443800,
0x971360004c0a271a39d2855224cc0024106f09fa13271b945e4c400a4f99f084e0a28c4c0009390e,
0x85cd86ba669a1136a00988931b35304ce3ff0936c15d248bb7ef649360007e81a9b2b17827a08837,
0x323138592d148412c3883e4d8adabae9d0e9476ad365cea81313f7d9ea6aa395d4bc5806ab219c00,
0x1faeb7137f4e79bcd8002bae9f4deaaf926fc21383c9be8c04cc000090539c226c0019c9b1ccc0,
0x689bd3a0326a5c26c00f0ab12434deaa5c708224ca9326c005b88f301aea04d82aa0626f4ef088f,
0xa429356a1430000c7f2026ebae9f4deaa93be5b78393eb96f60441aafec03949b001aea07a1776f6,
0x26cc06ba813608f002bae9f4deaaf9303c21383c9be8c04cc0000903ddc25c8d4536879befe04d3e,
0x870330000a05faeb713819fd9bf80a1e0e445c22409b0004fdf67aa0e669a82f9f6800b88f3348c,
0x91e08dac5e002e5bb0111790dc181aac80ca382708703044007f4c8b96ec1790dc181aac80ca3827,
0x1a45dac208dac110010d7485eacab031c723bc5e0000d16124b3cf41185e7aaa195ea98405e0022e,
0xe83c90a719bcf82d4833fa84bfa1c235dd302c436acbea8117ea032765c41b07a802746c5e2c1a4,
0x2528126f1f2a8c6818cbe269304400335a831b1f26dae8a1138889999a6821490027c2901114d44e,
0x7de0e80c0bb2f9a32000adb6aea26fb068730000046b6aeba7dabaaa049be271fa4f210440085c11,
0xe3ac43d134b2faa80d089730709c5ea38153f6b005400394da900f40026f9ceb3e037e0f03b8fe5c,
0x9a05937f8d9c50a3bea031eb20366fabf7ee3acbe5411000c8ea1fd6ba28872669a0df0278d9c6a0,
0x30647693b5054000b8309f680045ee3fd04e8d6e1b471337adc1b016a0a4a44c005681bb1ae8a266,
0x30647693b5164007b8074127da016e026681c76ac1a63ea273acc680d23f918f3b5459428ef475d2,
0xa805e38cba9e8c7001345d4e83728417800839c241488f09114d6f6371ddb546816434428ef475d2,
0x9a36ac4dfd81a6f9ceb3c38595b8b82fefd16400335a8154ee31e0e165c24148844535c00dc16400,
0xeb459054000bc439ea849a36a0f81785cdea4ccb6a0555b9e0d4663ea26facc5e1a0a705c009f409,
0x2a8590026ab35d5694c6154cd5b8150008fc8c119aacdd2015c7da5318553356e044007e81505e80,
0x9ea66be4390ec23ad0f4b1daea07a17bb0e8189a2a81100323694c6c84cb33616a4d6ea078929a06,
0x5b90b41caf70a0346a5c298008f2887805e001a53385559423001627281173c0fc7c150c05913f7d,
0x1bd052212944535e61bd3a08e2a1963200075dcb1d67d0bc3d10e7a9a02374671ae08a179faf54b8,
0x9a3adda8ee321ee1c663ea26fc1ab331d029ea847dc68838968fc3425800c4dfd81a6f9ccc7839c2,
0x258007e89625800412221543db368026cc8000960b830246803bc6a21300258009aacd05e7da0009,
0xc4cb82fdfdbf4ce000cd6a0c825a81b921f9982e0c091a02b63bc6a21284c008e37c6d44c904a596,
0x5d9ff9566b7401100096c7c59054300540073c965b894a15047e8ce0c03d9a81725800a009beb6cd,
0x13a8c0540029962045ca681a20544fdf48f9ea6a03c2f23a80246f914b88ed5020ee6f212b41e4db,
0x1666943de684e1ca2c79002066de118324316400728cb336d9e4668a4c55db55fe26038025c8fc27,
0x264cb33415e4668a4d5f0bd19c2f8906e738023f04c4ea3015001711e5531e400d545578ed124400,
0x440054d202703058d6905af3709002440072b6a9a39121c0021fa8780790031f694c6c84911e5ca,
0x72c15736f70d66f1e4875c5fd45669775ee780e024622451a82fc6579afea304ef09437086f22293,
0x448adac0110012e50640a80b924400055c24e92e90079001124723f054000479f722799f27fa0f23,
0x1d67dc8f869c6730bc300f44341e7a9a2b808c5e29c8a7f55c7dead06bd51e56542dcf335a8245c2,
0xd565ab70dc55c2729cf06b638fd2e50705f57c2af95a2e460ceb012c023002510440e5ad6875dcb,
0x839412596ce015a366c236c0083a0c5055a258005af869c67341de0ae27029c8a7f55c9d8797dc2a,
0x3e48a7091a80e5c10800ae11f8fc473e400b083cdfa3fae04211e91af0511080029c348fd1f3e000,
0x9d90670a0e5053a5b111371060011a80e5c418005b90778270745fa9c673f55fd9d8db3e0427deab,
0xa30cb6a19c3776e2636fd9ac3464d0331675ccc209800689bded778489190010778270746719cdfd,
0x9a26a83211b7d56c11ca774b89c2c40f5d17e9cf9cc35373630a0269665cc1566b48a3d974d85f0d,
0xc66ba8a46c001ca73f9cb525997f63313010dab1189a83c8a09a0a00020e4ebc2901111384c0ea42,
0xc06dc0d86c4a92c66f30ccb34cd5b6532b9771e277d6d1b000cb72b6799d498781f989d81031b1c7,
0x86a14900cc000c4eb701b702c30800a387886a149007800298370dd5ec780025997f9dd8e3f313ad,
0x604b7b52d2d682c92f4dc0419ac0d019061586535c215691ce48a5e7c026001a068b66499c634000,
0x4264ec17d57f5dd2e2760d77e9ab17281567dcfaab462051a83ca681b0c2a38784a820332983717b,
0xc104d2d4be6047800245a604d92c27134007e9cff54a36f8d318ad2ac47a1b000099b7709d17ea73,
0x8181580d1c9665c55bc27293a1b21a93a511042529ad2054001e1fa1b3d50f4b81b0009c30b774c4,
0x3c9e0ae30b06c15001d17ea713e2b8f54f93c9ddaaebc7dc260008a418159c5d106f0b0540029c26,
0xd6a4b082d2335a8670dd16f3a1f86e26020001582e442001be7082a944cdd1826000420542669670,
0xb385b689a41906194c5b0006a1ccef25d834ec5b00023cead41a8733bc9760d3b08c0006810b5290,
0xed48bcd1a7ddf782a37648a7520820001c0d9952dddc3d80610032d08f2b08c001524b17d9c37423,
0x91abe568dc448479a060c37150ae5f1083d05020c170116da817e4b16b5ab50234a92ccc33218737,
0x982a708911690b05400802b02b4366a30117c2a0025cc551a098000ab9dc5423000268314190243,
0x9cd07780f89c1fd572767dc35aacf922879dfa6a596ad729cf0802393a510f4431fc1e9a25ff5441,
0x3256cc1323018c358c3f2a5e022a4f72a70747d59c5fa15805000038bca1cf00469b230556be1a71,
0xcd5b65013f541760540001c8ac352b0ae5f49406001d772c759f67f0be7aa105e0557d76de10149f,
0x6a015cb72b083b508c86211295f0060007e7e60ab2423001a4c2760a96e3080004a92c66f30ccb34,
0xacd882f435dfa6a7dc682e2cdd8e3ff08069f6800ae5f28d254a0dc9952741488adad4c044092c5f,
0x98fa829eb31a02600293a80cb6a35129268c3b1311e423d4150027aa11e0e8663ea3939d26f73ca7,
0xbf46877424001ee1c663be4390e8000e89b9e1ee0a8008ffc2394bc9a82db50410560e415c2411ee,
0x9c38931b520180073dfaeb65f0984ed8e4e914f79016f368240aa6ab34099a0b3a0cb50eb137f6b3,
0x2e0060027da00f7eb65ff0a404442a9a8dab34099a0b39e83ac4d28090000182f8c8e39f6800931f,
0x9492b68240012b5504d86824002030186fc879d93b1f73dfa0902f01c3d9ea84709e03a5889bcdb,
0x77663ea2749bc3929e7aa12b347b7e0d468c08a32e30db66cdeb424228839f527adabad344992c27,
0x845110940080c7c97024000069665c0931f9c0c6c85e09e9e67a24b0be3238e9d27806001cf7eaf8,
0xb32ce2c6b68a085708260031f694c688a168ca7aa11e01524b091b7e24db504965b15a3677bb10e5,
0xdaa1621e669a2b66a0080264b85e2888ad42880800026daa1644e68ad9a820c0988a654d7990a800,
0xf2c40fc009ea847800801c8a44dc2168269654183a28a82b6ae8480a8009f680eb65f0a8ff1c6ce,
0x1cbb5428ef74aa5488420032b66f2dcbf30ccb34cd5b65014942ab777040003c29004e36aafb09fd,
0x19ee968360ecc3f0003f39505b095a3683f001f729449001ee1c4a4a461c0fce5b08a736a7191869,
0x99a68eb65fad9a80b40985e22b50411012a0444244d301243f775e0be2fcd8c228feb1cebb51cc76,
0x80c40109a88582492c5a0180088849b0ac4df842000a736b0791833100000be3238e7da036a85887,
0xd365ca1e6fbe4487f52d43a5123c2500006df66adf8f4ad006003230182573dfa0fe7aa102a78206,
0xc9726c9c250009a80e5c0fc0083975e0211ad313e68c4c3af92682a001cf7e8d8eb65f6ba16ae972,
0x56a11366c40a80013f7d9ea669aacc0bc8c9f6800971f0fdb78394d0a95ad461683320ca722ca324,
0x81a03646f83726f14508a44471323f0fc00c7da531a2285a329ea847805492c246df8936d4125975,
0xb32ce16a4b4042417c26967010daba8a085708080021f1245499a68ada280fc0801c43708ec02000,
0xcbf30ccb34cd5b64a5496feb77d426002cb1323ff08470d291b08a424113090009ea84780086a216,
0xb3c42001dd781f1be2f6bf1130d82eb37548feb10992acebb51cc7619ee968360ecc400032b66f2d,
0x8cc52001a068902184004a92c66f30ccb34cd5b64f53f4296d3905b001a26905d8236b158001181f,
0x9724bbe03fa81180e43b9c66f37b0016f2dcac11184521a456ac008003b52c06a1490d3bc7d74a1b,
0x2a73dfa0202f8ca7da036a21e1699a68027ad97eb66a02d37e2885e22126d4104400920680c9d,
0x98fa89cc39970698ff630fc004042d9a89b0ec009ea84783a89d26f9ce06371115c97583860e602a,
0x401be0fc00775f1be2f6c4f638fdfd9bfc23982d9ab8038849000410443b0fdddbe36339a3f10000,
0xee6a92e4e30380f539d839006f83b000409384998fa80fe6f0e65c4042d24e6a92f9d30380f520e,
0x8c9b1c40bc180b002c208f9c40867c182300040b08b82fefd1000030380180b9bd840001010b493,
0x2ddd781f1bf06702c0098fa89d26f9cc39972b30edf702c0b0024e0444104400d8e3ff0834102d4,
0x92c2f9f4933b89d9a30ee244c0263fa4ed411e421065f11423001cf7e82a0be7da03ad97c3fed411,
0xa95d6ba00b001dd781f1a0ef8bdb13d8dfdf0afd2d4d45d4600fc00c7da5e84c6c85e07c67a334cb,
0xeb65f23811ed43f98fa89d26f9cc39972b3d8c3b8fdf7f0834102d418788c19f9304718f88926e6a,
0x334150009bb09234a0e841415054004a80b02c009e9e0e85fa0a82a0002373dfa0a80b0be80681a2,
0x3280a0021702a7916c0a00363e763ff0834102d9b50410543a41188b082ea1f809160ee58f516e4b,
0x26680d23f3ba46138c736679914b54a2fd1bc5b028001c43a29306620c702972300dc9e6d516c92,
0xbd89bc4e6a2b1fd2d6fd0180098fa89d26f9cc39972b38183b7dc1593a51104cd6a0c80289bb36c2,
0x97c904456f3f808000064d025c8c080a82f8ca7da002373dfaeb65f02f2bcb40a775e07c43fa0e4e,
0x55355b3990200020cf12402ef09110f0b5bf815003a04456f3f80b0025997f63e83c202800046e4,
0xc1a91a821ce3671093aa055109beafe3b9508c003f6b0054004d1353940a001dd7c5130992a0200a,
0xa2719726f0dc241b415eb41100113b951b2d8240006d1c70644015054003949044c6d1c4a492fad,
0x18c0b9be4244e1ce36711dc15689a4175fc821f95780800126648150004104423f0a404444cd8c3c,
0x200020d1301d011c67d026d4e905c02c000bc2d37e7da0009b50089b0bbcb72b0281197fad0c445,
0x908f3872c404400a010c02c0085b6a21e669a1a8ada2285e280227aa11e01524b9b00a02e8001d0c,
0x4a8236d9a74f54f3bc15000534850a6613d08c00cb72b080701a90a05400e761a973c29011e1383c,
0x6f85f1f0eb970092b917d8c7b8fe91f0ab111cab9c46b9bce505012a3290b68b407cea645932d415,
0xb6b012d01f3a87f645932d423cb72b083ae1a9a03bc64020004a8236d9a74f54f3bc230004393811,
0x215c202c159f74b024116f85f1f25c2b917d8c7b8fe91f0ab1a4c472ae711ae6f39414048dea3290,
0x5df17d8e3f11842b3d1b0840900094018088caccb3a7aa11017805a92e6712f8188a1f9a00aada28,
0x4a2d49d043776b8be338d8c36ac411003137f6063da6f90ab3c3a457de11a1d2837284b348d0e65c,
0x44110002e389b093b809beb420411048001579c0242f0f83da10830466a389b0e02b4024002b02c,
0x868cf188d73ee5ca4317d8e3f0d6b10d0420dabcbd9dd048000bc070fa7aa108304a6a2b12b2043d,
0x49eee70a3ea2742fefd02400c4dfd81a6facf0e7dc14868129aa87e012538b4904800938ce05000,
0xb2dc10c1cae012001dd2e3a89d26f494dc04800d8e038feb1c34360d433ad011003ad97c096a011,
0xf7a02e14370af880c140025f04a4e0f4301066a05c2cb38120021a04af8d8e030463fc34350ceb4,
0xcadab8d0070026a389b0e02b4070002b0c23726fea01e77411be017000552e1a8be062044150024e,
0x521a0541c2b017964dc9bf6380c110da3fea1fd1881eae9dd6a2d4180ec3c35a1d1c267291cb5ba,
0x281360067e96eeb65f3879cd240800008a04067e8e05b934358099f2800bc070fa7aa101231306,
0x99a6ab302fa000887e166babae9f4d972f9120c497c0943b9dd8ce76cfc2350e501c0093a5123c09,
0xe3d910440087e166bb205c8d4a1eb4e6ac7d365c120226cc090037e3d2b40200073c0713f7d9ea83,
0x394e24d191bf8b50240013f7da0e669aacc5740802681e84067756e386f6044b5a1efe020004454e,
0xac4230341acb4eacae34eb86e1cda056c5803000a07a1019dd7996e3c055a4ed983b89818b2e3bc2,
0xa45b7dce5c8738d9c47b45e932e6d3d8e3f032c42d080a300c000d90cc29a5ac864e5f03018b4ada,
0x3f012003c29011113a423ccb5872feb1051344afd2f739736304400032fe2f4d434a2803400144af,
0x2be916df739721ce36711ed1706e7da3290d2c23138b4cb6b1b132b366c8049a068bae0340019058,
0x44389642c030000342c2b25997cb50e3adf080c38b04a5f4b1ec10aec0c00011036f6c045106413,
0x87c9985a22252669a232b3a7aa100a018547824b4040b20c0c0acdce0298e38d5024009bc0c397c2,
0x3e4479a08a2b478134ba198b5372fe0b060b3aba03e4b074060016e01a819b2167827a8c80a00009,
0x9a80ad56223c055775e6a06d9b369301a0ee24b280e068fe59973c27bb642a82f9ea84c2cc406e71,
0x94409001163167478009000552e1a5be9fa02000db4500bc5e01c00589ca01f1f02323319a5c8409,
0x78f0617d5f381f7e4228832be01c000271f6967031b213b5e67829357f898023f80e5c13a8c0a027,
0x899b70240045a06695b71661154e453d808001cab67919a0070200987f6a695a816ad092dcf735fa,
0x96406001c26188325569bccde9a83002c0054c9c5a41670895bcc2f15c0a001a58895387242910b4,
0x1d710226943ddd7ade0025cd382f70d5159bc0a88914e0a4e6a0bf79865bf80b50fc213a8c1044a,
0x8b2318da3b0cb1ac6dcb0167f720040004400ca1cf004698060396800c0001b9f722799f27fa0f23,
0x100a2c8c6368ec32c6b1b0104400e2f0040000402
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1418 87 0x340000000006bff8000000032c7ff000000000000000002000000000001000000000000445400000400000000000c40000000000404000000c0080000100001000000000080e000a4408040e40b10000000000000000000000000000000000000002620040000020a00200000020a0884000002000002000000020000800c0800c0080008068010062100072114800010000000400000000020000000400080014000000000054008880084000404080019800400004c011420c2000000000000000400410000000000400000000044040cc004004440400400440044c0044016004a1000000000001050400056b51a500000000005400148a30000000000a020088c240000000006060065a62000000001003213169900000002019880896804580cd019a033409249008777777024b2402ddddddc000000002ddddcdddd800000002095555554544000444304b24b24904b24922077666cd008080009659658050248658649210448003bbbbbbbbbbb8000000000000004000000000000020000000000000000000000824120920820000000000000000000200000124920900800800900b0cb24924202028028b2d054c0c55c8ddd5dccdd8c5c0cc400ccd98d899894ccd4d48004588481100cc98c888004cc444855d444c01c8d980919dd9d981d94044115dd95989ddd859104c584903fbfefffffffffffffbe1b
      ((Nat.shiftLeft 1 122, 0) :: (0, Nat.shiftLeft 1 126) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x2582d0459879459a66ad03f0a0021b88a1e7cb090021a7ca297b62612a288ae0786c0086a1b83e1a,
0x8e989a00fc2c007c9f87b6265a66f12a280f207a9a850a44790644b103e8d0380ea580a2d0a6e68,
0x812378ef0c909ef7c644124272b26d78c0084e169eb0c0003110a56a141e0601d0fa41b3ec511c27,
0x38126d07be42755d991d60299039b70a001db78d908d64657545729cc96dcf7f42f9830a8e60f,
0x97660c3e5bc2908c2e8591c3ec2800022530f406ad70f000400be5396c3d01ab5c38009124d7bf0d,
0xfa4191e7806213b3e23799efb6a427570b0023774d5d5163973dfd83eb0c323b80623c344909f0e,
0x540b739e54acce2c4800022530f406a971100223c371000049440380e89e9625652569a159832dfd,
0x9e3130021580711985c758150838b766ce7952b338ab30027899e130913ea26158060e66f11985c7,
0x8c53e7bdfdc4ab3003148070ec3e5dc5400c465d102530f406a97140002f97660c2f10acd3e7f613,
0x8c31596c2f0c6609581db14adc2eb3001dec2a048e5d38c31596e610bf13975c72b6445831083ab3,
0xa640fabc2516658628006298cc058b6359e48120002b38d23d812b3002b3b7990c29d991e048e5d3,
0x7b62612a2881e8511e41911d90fa34642350a1ca77aeebf9f89a2c4bc3009e01174d5d73d20bc5e5,
0x89c4a0a2287f66881c249062b766357e1fb9ed8c00309789e078d8a88a497c98a002b37c9495a5fd,
0x766479ed0393400c320e8b59b12837950df8ad407ee7800241b11d979a3578c00b86e3678008122d,
0x799ef9367ab09db9e2429340083e078a22d12a7b002238c63883a31001f8799ef532c29e24d90827,
0x6300090a73858425326d81a78001db7325b9cec73aa560764d001fd9ee4d8d4008d63176e31001f8,
0x2e4632348dd9eb89e38c5f9799ef8d54552627359fb83d988aa4d9e1d991c429b4a6581c77565c,
0x26899c27acc005262783e044c234a90a60c08f9819745de6660ec9581d062cf9e80071dd597235,
0x7f6276280088f0d7e6b37f54989dfb812348dc279ea4292def904420fa649e8007663591d609ea7a,
0x96ec4631e69e80080dfc5cd730009d2b1976300062a43652deb7dca77a1a631d08467a74a3799e04,
0x525f08f71596c2f0ea609581d062cf5cc0076dd28c23799e045ce21909ef9127ab79a3c2800729cc,
0x7c30b001e65ce348ddd35154d7c20f8ef1596c2f0c6609581d062cf5cc008114d74e3099d73c3510,
0x73e5fac2a7800b75430c002debbafeb819468ef0c03097664191d20bc6e15ce238e2038ddd390145,
0x97eb0a9e002dd64c4c0074e405156f7c1fc65268ace941f70c71dce97eb0a9e002dd64c48005e1c8,
0x5156f7f268ace941f7135e0d3ac200593162c6ce2dea439db93b0e4b27170025fa9cb7c580071dce,
0x9469b0f433962ad16319001505b0b7a90e765db93b0e29469b0f433962ad1616c002008056cc6000,
0x9a1fcc62b0c525b7382f9756cc6b1bab43d0b6515b000082580480db1cc830e99c6c00b85aac6800,
0x982560601db3f12002238e20383a348de3a5b1d3c4a445beb37f16c0021b89e298b19483edfc5cd6,
0x359d91c24710a64c4a5b2e6ceb20b6076cf03018982991003094c67a5845a9433a88b4c5c000bc31,
0xb3f17000400c0ff94c45a6055ac01fb7433a580cb3c1b07659c7000801fcac16f74e1b8a62c651bb,
0x74dcf5e31d0002b9581d062cfc7000c5e42c35d98d47091c2710b1298a6411e26c72600ae5607418,
0x6edd93fe4798312c7262c7c00c247ec7541ac201c7800c5e68acf10802b073b1d86e29a50d6c5c00,
0x764ff91e60c4b1c98b21001ce8d6b090b187f32000268acf10c7dc773b13a9c5f2eec8c7c005431e,
0xb11efc5e0480e275364276647c4a5b735945cd73002348df17c7f2054321909bb7f3095bdd3c5c00,
0xbc319825671c1d062dac5c00909d990647c5d946badfb8717001102b5497c23d29903a4317001e6,
0x74d1089d9483edfc6b1f0020480e275370d74e30127177bc7b7c641899d97b24b5d110651cd96e61,
0x5356f83dfcc6a8e9a2b3912dfc79f0c566171f1f001ef7c6419103e09e641084a89a4ba4dec8396f,
0x991455356f5e2b03cdf07f201c6a8ea42df42315c3a5b982d80c656060f30031f909bb83b0974d45,
0x74e895154d4350800173c5e348df1f7663529a4191def109033cd946badfb84f300309c79d3c7668,
0xb859e69ee5b9cf3003095cd3e53692805d38c3145cc0081113ac14180573002426edfcc2667ace44,
0x6e6ab3b25610c18b35080030ac2dca5b0f35814c71dce8d65a985087bdec89ac4b29e625573652df,
0xa90e70b9b9b24ec5b00010a288acd3ac20054105c5a582c4bf160ccb3a992dc10a92c50c0e798008,
0x35a7b8ae931096c0028a5e30c83f1a5b0424222b500d3802b05b00091e9334eb080150c58b1b38b7,
0x8d647109038a207c6a9035a94a3978c310c898d38b508ac14080108001bb7bc7d432268eb135b1d3,
0xa16075cc008e1877be0fa244a11d0da156c00194b7adf729088e1607be356ed080020383a345b1d9,
0x480149671dbc6b0804105969a302d8002dfc331a739c7c4de617ea72eec8b60007c1ed8984a11e28,
0x5b20383a345ce399020fa3ad8b7ae068f1596f1a7664779b123cc0072ad8bbafec5661bc300b15c7,
0xbbafebc300bc52068c00b79a35b0008d2371083e09e64420003cdfd9a267ace4474b10423091f9d3,
0x90644766b393dfc42203531d28c16c729cc96e61b102f0c660959e70741868dc8b6c9e2b5983cc00,
0x9ccc2c2c005ee61731cd61f0a001c77217b5ec0088a437c9f0926d8001d03ce2290df2c2649931f0,
0x7670c0030a8120f8dd9874c99575cf7225a9725f986b0a9f1c25a47732012e2c3765605947e37a56,
0x5cc990020483d982655d5a5cf7225f2e2a7264001f9f28e60f6609928256575e97225a9731c91e73,
0x540f094c4d565d17c267aedfd3670c9604808226264003300da5b0c000d90a69136400c309953639,
0x36400c270b265d3736308de5b986040bf129766091dc7721d9556428060e66ce3950e20b0df662ad,
0x540df264003c2048d23710903298279b4f0002278b5fd12ab3092348dd03298279b4f0001cd72178,
0x2deb7dca67ae2799e3b09efb60996edd976e3591d60c4a5b98b1c97260364f0c420e66c8838e54,
0x302ada640fc38000f42d9470c00149505d142cc4a60470a264c2c007c9737c149aec00536395ccf0,
0x4c0da670b002640a2260825804f0ba62c731f0b00042c48319581d07ac5c2c38961fd99dd15a459,
0x99c24746265a5069605932cc0ab6c703c1aa670b00149505d142e0199eadc2c4a12626b1420960c7,
0xbdef56488d18d46538fd31c00639a2465a2002f7bd592234821a55ec3800c3a477643e5b1cac2dfd,
0x7296c32c008e63d74e308df1596c2fc330b1f910b14cf95a590c4a091ccbb020131eada680d999a2,
0x3af1e0002e0d654c5c00048209630b001fd9a1d1575cfac20108ac041a583369803c10c4a47b1dd9,
0x581543d59b3a4e1a6ce90020e66f1ec7ec93a4ebc76a93ac002ec05a92a639f1d540e1c7c009529b,
0x4748e2454f69000691934751d002589643334698c5ec23a4ebc38a03a2c9a90bb3440068b0ec3800,
0x952a42dcbb542c9384a0c770eaa4a0000e868b0ebdcebbd59269302c118f64da047ceb0018b63494,
0x42c0344cda6317b08a0581543a4f566ce1950e8691a2c0af7bd592c118f64da047ca00020e66ceb,
0x34704c098b6351d1e8762454f3a40063d936811f3440091dd90f96c90a73991ca71c49b170bab601,
0x42d9b542c937ca000160550e112d97474002ecf29b50b000e93a0e90010b312983ac0068af7bd592,
0x1f913898cb515d19a0a010b120c656991e63241db86c5b81ca71cebb02b53a654a900994d1d3c8b7,
0x324eb42c00418c0960c0002c05a4eb324e90004a11d0da14cd000cd30299300000400fb16b332c00,
0x42dfd418c0960cb166ad3a400c4a477656c909ca71ec2581540ba54a90e10265366e0a47c0052541,
0x8ef1596e610bf0c97660280cd898e9c491f91dd95b242729c783ac266c2e952a437cb7540a0000e9,
0x9cc751683575fd125cf9a285ac00f44c23a60c7001d179e648ec4931c007bebb31e0483e348ddd3,
0xa16d0c39d110e67a981f4400079ded5251000239535ed3a4007c9108e4cd0020483e348dc3e069d3,
0x9a5847c008e63d74e308dc3e2b428a166474513000e974e30124ad8a1108f71596c3e0bc3827a60,
0x12a2844de7525697f5e581eb3a143e8d011a641903d1fab6af0be5b73d6174d0e8c2cbc44a000059,
0x68efe652f0c0309482f228222b62417c9d99256c79dcab1099000a0906447656c72ac431ccd44226,
0x4380031e4952573906447f6c4766b3729d0640f3001f076a4131c0086e1e28000628f3b9231266ee,
0xaac18086cd440003ce248e60483e348ed0e76a47c4a5b98b14c726080500594f30016957500981d6,
0x99668594f997660301069603c16510c303195aad0501832ecd02021aacc00025b98b140202b95810,
0x6483e8d06946c28612661c8c9001e7745da90647892394350b89a0483cc98d2377f63b3ac428a2b3,
0x3024952569575fd75a5c981c8bbafe3e4891b258966f0c01068992012a28bc9a281ef7a16f511e41,
0x325f21f8cb86c0432400772248e6048d0714124776945575fd75a60998301882aa58cb000a0770f3,
0x8050b0025c981c70be5b365cc418007c804772248e6048d10491dda575d67225c3ac0086c0401000,
0x8ed9824254a910b974092e2535943d806a5c525b985c75e177748b78c51d798c90002f4025b59714,
0x806a5c526171d785ddd22de31475e63ac00325a3b78eb281dc778f3419d65855d31e248120f8d237,
0x31000b7adf732e1901e63cc00acc38961fd50601312ada640d3100068ede66090952a4024b894d65,
0x7f668994211883ca66a60a696240f3bbafebc300482f268af7bd5922088d5895e29cc57a233549c5,
0xa58903aee0695a1b849c254c354059001cc71d783ac00c33120c6560741e060eb312cdb171480541,
0xc7256804060741e06141595fd9a2b3996cd0f029086ab165a3660b8242a4164003cc6216658ae299,
0x86689901f89847188008e60483e348de3b4390b97660789d176a47758428a0c496e62c500894c2b,
0xc74c4001a3b79de419d65855d3ae5a97e0483e34745da906470ae566604206090b0ea42e165806b0,
0x434009a2b30a28a3cc008110e8ddda79e4191f1298b1c9726040165806b073cebb79a57be31749ce,
0xa6513002c2b109a09226610331ca969981544c00b86e243800ac314abe303cdd15a46c47e58a2825,
0x680005ce99a580f0ce26ace44128478a28581d8a0001a07a475cc003cdd0746e443ae0729130440f,
0x745da994c40018a681d0b910eb81ca731c7b0ac661c502dd9b540df62800ace65a283e12a28a1607,
0x7f5e573dd697260722eebf830952f0c0120bc90d805652246c3e658965a2bdef56491b69913a918a,
0xabcf900033a5607112530f683a38f262800781e2786315155d5a5fd7e1d6980f99bd0d000c453561,
0xbe5bbc1e51b2589670031234482b1810f3bc9a2742f7b92f543992b811b731a661d8a8983947d13,
0x18a5bb14319581d44c0079cc496f1231000810f33cc005155d5a5fd73dd697260224f9722ee68efe,
0x76a4744dfd53541812348de01311a3b7ab018a5b986df71f1dc49d2b9231b8de616400accf38d0c4,
0x1b51b698a12696a1b000b79064340068ede419d6312560c42b988f90001d062db310001650d3e5d1,
0x1b01db3113224e05946c001a2bdef56491b228726996a26913002569646c06d65b30e068af7bd592,
0x942388ea0e16400076cc44d1fb81a5439efb92e574ae78e0e344c00731c75825080ce38399b47c00,
0xc4a5b98b1c97260436eebfaf0c0120bc86c946540c234ac43d8c1139641bb311fb81a5439efb91d2,
0x79dda906470ea622482b981a206ef7b32f56491b229a62849a5a9130005989249789da906473e5e7,
0xbdef56491b229a62856a5989ab30c5a691f412048d18a00239535e547c00268879049a0022491a4e,
0x576048d1da91d0444c000bc1b9898a91dda574de68af7bd59246c8a698a15a89a1a6cc68000249a2,
0x779067595d76a470c42b98860002eebfaf0c0120bc91332c00181ea32c6000256965136826075961,
0xa0d3aa5130020f9ed4d32c0077059181a3b79de419d65855d76a473e5048d204164001825632ede,
0x9291d13810ec8d0fc5155d7f4de98aa90be6034cf7999130014d5862d7f4de9883b0be603de66,
0xa79a09726071c2f0725b989ccc44d8582962dc5005d50998df09d9bc4200690003dc8199aa934da0,
0x7160a0cb7143115420137ea166d97155cf002048d2370f8903f254a9145576832f1fdb3ac9024b8,
0xb91e3b8da0002340f9cf205a09682e2c6c9680009726071cb10bc891003096e54b3ac9a7aa473086,
0x5d5037d9b742650f9cf078008114d8b5fd3cdd0092e478ee36900091da4535618b5fd680f374024,
0x780044da04125653561079fd3ea5c981c72c42f224400c25b98a54b3ac9a7aa4730d8582962dc50,
0x12a2d812341089091ea43f00b5a6ce2d9a0000cb661a48d01e8ac4212a478b4903f2a45a4892e25d,
0x9a26412a2669317912c4125e68e82c00298154c3ac2a5b3c0c2d296a8833690008a67b6622b2325b,
0x6608c2425b98a54a91cc2e6ce2e0095669e204de9726006c1cb25c70b1602dc504c1506a8df66dd0,
0x74024b91e3b8c1e002348dc3e3582c89dfd9ee68661d02325bb92319ccb9b8de67a6c80b00083cfc,
0xee626403472ad0b102603c11066ada582a0b00068edeb7dca079a0406477642c812278b5fd0a268,
0x96a063759b0a8000a81ca581c0020489e2d7f67b7944a0a2688add009241911017aa5676666a683a,
0x7f5e51283b8a26899aa47423164273729f19081c980f7554fb806ad3555979ec7b21cc2ed60531c7,
0x529c57b8a98cdcf001e5a681ca5a600a65a988f771c2d0e959b14d5732ad5800f2eec86800089e2d,
0x5aa5e6f4a185ebc6800046c635ba1b000571a5927880068af7bd59246da6285cf26869b089a0016a,
0x6822c8a89a2325b989cc0d0de5648998029a5816b3ec3b35c75820e78a1b655921e519518c17b8a9,
0x5b875638a173e1e00195649191d56e86c009a266742e48c5909cd0e7edf1b7eeebfa42bc300482f2,
0x21b46d6e698a91d63d6756e002deb7e50000a173e3d001d0b919043adfbbafec012078a1b46da6,
0xb0ac80b80ba92b80022192eb500211849bda8400830b050a6f0024292df192c008e14c7b1fc90a1b,
0xa8400b7a5072ae1ae1e6b7c00912cd7bc0ca6ac0ae1cab79a5b0000798c5b8650bbafe48300b0000,
0x4656e69aa1b8acfae00c729a57be44b403a0cecca582ea84001a5e897ae200212a85702c07950ac0,
0x1a6e2649fea86a1002cfae00c729a57be44b403a0cecca582eb9400c5049b16e3002dfbbafec0120,
0xb01190020e8194cb7c00741d284668991fd7f04a89a2a5331883ab007ee38eadfbbafec01205bae5,
0xb8a68655927f9fd4662a2688c3b25b98aa47303402ece026539bedf66dbd375604a94e4fcd41e6b0,
0x6816e0004aae2264656e9a26f268ec952a4681190022a9a5e5b8e9a03e6f001fd5ba2a5b80078869,
0x482f246628991a0a916e7f62c8789ab22c7232622edcc582df3759b0a8000ecec8989a68000952a4,
0x9036a9626800405ea35a4795a597643e0aa0f3f071ad6a1b92316427343a50bbafe729fbbc300,
0xbc9a2bdef56491b69893465f32c233705c04fd523f482989462349300142528c521cfdb314e23519,
0x701c554865426cfb3419acead03d6e002502d90eb16e4acdd046400a92962e2eebf833962f0c0120,
0x97660268930b919bbafebc300481a2bcaf7bd59246da65b9841a4fdb3ecc1948d5882a001f32c233,
0xbd000c254b32960d433a882c0006e0b2348dc2a8a5fd9ede58ac4a10a2691e2d3f0715a699400d5,
0xa589398aa90be6008464b349300032362cd68864982f742ef57aa566491b1a5a68f493002cf19260,
0x8042c03e6898c930c090981a2192f7b36f50844364aa646c6920834959a673d5a7acb07163324c00,
0x588653540079c1a1a54573d4a5aa26794db0ee962680012a268b6043f07157545a0de5126e391299,
0x44da2bdef56491b698a126acf355cf5296a8988a36cc19803ba58641c5611900021cfdb302f23660,
0x7bc7dc5238c4e0180178541807a8d395b1644cb16e6ce39cb7a9064002eebc2f224e288adea95a59,
0x8b4b72f2ce26800535453f09300064b7a5072ae143ae4741179a0f399eb398e4474b10b16dfa528e,
0x2fec012028400b7a5072ae1439e630ee4741179a0f399eb3912a474ac5a5238c507d4320159180,
0xace63911d2c42c5b7e94a39ef1f7148e31380600432265e1506022d7aa561c69a44c2c269b939c2c,
0x8add0091ea6429a72ac4066b13dcfa9982c0003e24dfd79464286eeb7a50b850eb91d045e683ce67,
0x995d0b910e942ee286f0bc98a0b000812278b5fd090f3190007642c8d20489e2d5851f7f44a0a0f3,
0x1d95a590c66206e600ac1d0002c906471923410a2b7a90495a5989e2d5851f0ec317f4fa9801c,
0xa6410c525b0bf0c982ad3dc1296666050710022d5844a8adea9669a06e603de660a0d38deb004064,
0x99324598761a0782a32c2c076471c6348122747c647f41e0003e24dfd79464810fc1c63757683,
0x6e2bb912038dc270b0008e54d3a6267c84a8a0a00a8288dc27912bb7c2460a8009ba7481dda9182a,
0x1dc0b236645f27365b932bb83e446709e0b000280047c804001dc8d991b79f27366177a4c9d17b,
0x9e308ddde126280a22641a936e1ed80e797f21ba453d7325b0f2000e83895ad017c21c6aaa82859,
0xb02a166248ca0f0a8007c8599324976859002bb83e44670597695d5a5d6980891640064674b7a50,
0xa20389a1b19000165919d2de77a936e1bb1f459001da5756975a6022459002248e63283c2c00004,
0xab4209600d04e9931b1a6324482a5194def3844c5dce8a5aba0a471001c896a6137a56730148de67,
0x7d1907109dd2911787be3880f131c4008c23799c2880e267f21b4f6877325b986000bf0c975c7,
0x825831813a609a00178531c773a5f9860e80e8ec6ab0c4f1602253801077c43dafec306e5930899,
0x12a260825803413a64c6c6a0a946533844c5dce8aea960a4a0001f143e448f10a0fa64128f589b1a,
0xb24d00d6981c400265cc74a5b986308dc2fc325d71e0355200ab49aa1ca07be7a910990023c0fa64,
0x740719a1fc265c896a5f984de959cc5316f83a038d2373628ec683ea6f11992000404a1240a91140,
0x981c868c1b965ea2640083d9c164717695d75a5c981c868c1b965ea1c400646de941ca779066e1bb,
0x961e50ce951640067059265d6646de72261779cc6e30a7406483a038d28e0fa6412849a28590025c,
0x274a4c7d1c4000b05991a43768640007153561166078a04a89a8a126690fa7775a5c981c868c1b,
0x83d7b5560e80e348de0b946530f9d20b409136a45dc2e39ec265de68e8f6990149669704810ab42d,
0x150004605416d711500062d8f4605416d71268005194a351d47ccb04fe5297a178fdc56fd5a26400,
0x257a720d1dc00c1af8c1ef9c21b66b1ad4f05b0009a151932389120d63150001518d470772516d,
0x15fc12a268eab7c660004299a6054bfaffbbef1bcf01bd303bdb04c145b66877725df5d97a3c454,
0x15160551d2396308020a65f0cab4ca960780b40083a0339e348df1a0f82e74814b0ac99a264069e6,
0x7723690d91b7a507365b985ca779c70be5d981c86e1bb740710b59c3a8e695977545ea38a519529b,
0x219e7b08c9003119743f94c3d01aa5280000bf0cab49a0007796026082261dc0004c0da647700064,
0x3b0e8392c9544b1354008a565368e8a58d3001f97bdae340008f2767bccb001a3646e11bae09fdca,
0x368e8390db596156b87136800354ec856c9c68b182a535dc4c36c009529638597ae8f50a68736800,
0xd07e6446b98c44c003a0db36c008f27632e449e90a0003e0ba6b36cdb00049910cb0fa6b3f0d0,
0xbf53b6a2f8be6fabeefc5b8004ed146ad3b001af6c13b4f000bfaffbbf01bc5200018b669a945519,
0xb65fe5ec001a4fdb214e1847559a2e701840015a588fd5ec00c118e648d134400286efbcef4bd93c,
0xa1c7d6b9315baf1bbd7b639922086f579623f46f0005a5ed951fc7559a887017b0006f5edd761146,
0x44dae9fe1539aa20d8469446f002268b42096013034da8ad0a0fa6b990fc36e54a58e165d13ae829,
0x822146d8da0002411e640900083e7b89cc90019c326de941ca71ee11bc4a0a0269903e11e448f18c,
0x3f400742039a23c7f1e65313d749cc8c25b986002682f976601dc6f5ec008c67378df17edae3f400,
0x859b5628005ed849da0e859b55ec0080d7b32ec45ec008c6737c5840004a0a22b092c45ede33f6e1,
0xb7a503f6268b57b682038f0cb9da447b0278c14c428fd00231628cb9da447b0278c14c429a00020e,
0x6307730d91002340a20389a3c32e76911ec09e305310a5ec00bb9a328591bc2f2bd19267d1b46c00,
0x7f154802ad1dcc3632c5076471bc2d3180030cc6b1cc300244b1027ace308ddfc86d3d7325b8009a,
0x315910018e6488221c8d578870001d1be471bc00646bb7be38749cc8c23796e6199c2fc325d981c7,
0x36c00168615996a31461002470f8db9526ba58e1340fc65eba5b829bc687bbd31b2487168615996a,
0xbc461bbd8e648822355e588a74adb6184000f8db9526b384d065eba5baf1bbc61639922088d1a55e,
0x7f154802ad1dc20960c304c0db85ae77a158b4d31bec5b1c3a95991410db9c8d03565438597ae96e,
0xea2807c43a9aaa0c91da6c20002bb184610021ba26b334c00749cc8c23796e6199c2fc325d981c7,
0x3f26b3180077a168b461000c634dd2732308de5b986670bf0c71d54802a5ab477080c318644b4049,
0x2fe990725d980080f110aac319582103acd4400007030070006ee947722d31a47109048acdb0003e,
0xa919f000b702253a90060b8ecabac92e4b13ad91002471081d8a2c5c5200501507f105960cc99458,
0x681911c4002825bb149a05259049a20025db38302f2a4680001081da42c5c520054191976ce0c0bc,
0x74827912bb1871a36c7d7bf138e91068a005015041658330bfa6410b14718b68a73420000c667c71,
0xb58da368002fd991484e588cc002f8be5b67e9288cd52714bf002f11a6ef64871002260820e80e37,
0x8499f000697a0c5b8a125fa3f7051000071286efbcef6330dabe1c3be6336d9fa41400664521394e,
0x440656547f5a94a7064a84a14821bd1fc001b46556865000a1bceef680006547f5a94a705ee8fe4a,
0x7047f0006567d9f00105440a1680dabdaf8be66c6adc34bd5e69800bc465bbd9244000bd1a0bc6ef,
0x3783b0d29e0f551a90b7542bf71e5c06ec369af41fda0a66f105cbdbbe7567c697a2e284a025fa3f,
0x554e0b08697a2e284a025fa3f705a80031a6ee9476886232628ae27b08b9069e679eceb24082da53,
0x554b6382c2b25e70d29eb0c1b69af4682f1bbda867e75070171fc000b83bb25a900254a90b754126,
0x52565403b2dea41fc001fdde7e62b89e1350131b380894c3d6a654a90b7542bf71d2696a5c0bd61,
0xf021001f9c69bba51e623262c719f0007f8e9f9c69bb79886b087f001a28007f96e61b142f975c7,
0x8e9a20f600af9a60025d9819f8e9a2022538003dafcb7a903b39e5665c5f06058502cd7f021996ab,
0x6a400501a877a1389da8001bba5290405a80025c981c710253699a6001f967dbba510d4062b67c00,
0x9882b0840077a2b4c6ce022530f5a9086bf960b70e6a4084000bc3098a54a902b2dec9540e049955,
0x8ac20001ef7e59f91f1a6ec8679ac21fc004307f91c1db159f8e9a2801a66a021c69bba505f9588c,
0x2f0fe5b94c06084005ec20128288a23774827912dfaec479ac7f8e10c086166ee9431a4777104,
0x4c400c69977ddde7e62d9ae7f4c13a9503e26135a7c19aa0219740696ce60e2a2430000200694c06,
0x2e4b13ada20002b0625667c009766001aae71eda062560e82b9897b0025b9842f0c660959c7062da,
0x1426b7e5315ec2f0fc2198a53b52ae0f5c7366a88ac30950df68aceb243437ad03ac9c2d97708000,
0x6a00029850aa1a60002088642ad47d7be419101db1027acd088c1e60a2269e841b861b7b140430f2,
0x976600200694c3d69b1a79b1cc4a626a0000bc3f0866294c3d119a6c69e61731ca62b11572140d64,
0x77a161862711e139ad407e6008e8a06a40009e308dc412802880e236a1de7e62b9fe72405a8001a8,
0x8000e000a080140591fcc84ff97660995e6018b70f2aea90d96888fadc2bb24378b504392726b400,
0x958278dc1880eda88de6038006a31080e0e8d04240e286a71aa41ad8ea8e798b9b3f21b200e592b0,
0x7712b15e609e308de034c5db63242080008c99c081d976e3590647582bb0740e96ec5b1c2f0c660,
0x10c96a400c29de6a0006a01d082c509e3780e23885db0800091dd9ad6030aa37324270b6c56a000,
0x81e2809e4412a8aaec20001d003a0f6a5a8081cd536078a04a898e9a2827126300380096c2008000,
0x555af37ce3951af002c279ae16b6832800f08a9f6bc002e6c93a8de989ad0020f6a5de7342c5368b,
0x3ec2c726037c3f0865366c3d6982100244c42bb8398a66db5778617e62712847a16139adfb50215,
0x440f67a42a62e611a51b9c98084007bc22909d991c1d086620bf125ede608400378d895a9b05698,
0x909d969a4766c1d4ea5437d64c84ff7997b08400906c40680fa603f0015d515f850021906c478dd9,
0x140b9b380801a530f446aa1a60fe427bc21001f94c1fb084b9b38b60200694d590f4466b6a80fdef,
0x430f29adf9a2db840421001d991cff7e5b5a2cb9b380801a536983d3fc009fe72404ff000216d68b,
0x8c99c6bc278c237280490a226085de7368b080000122d8ad8a084ff92e427bdf17b241b11e3502e1,
0x11def186423fc000842791310b16bb7bc1d91e9476459185f9324479ac210027fa2df90840073020,
0x6d60f81d4d08400838ac9097b00244b16bb7bc1d91e421660e325b54c000779f9010c99fe6b09e44,
0x1862b9ae7290a4b7edea3c9ef7b3125010c78cff0008c2919c290000b02176cff4c0278c0498a17b,
0x8d8ff6a4ad779b87664191e72c49e679cd0290006709e3fdd9906479cb12799e7340ff001b8779f9,
0x29000084a4912c57bc1d91dd990a0e0a82d3261a6d5f91866b11c21000270ea308de5612428898a4,
0x7647766428382d629b58b6277e44a0a0478ddf88ac1495a597ecea04940a0c9a8541008a9aa7d1f,
0xff765db91c1dc4931799300020e629b53a4614300090a4b7bc1d061e39eada3fc00912c57bebb,
0x8d9b8135d990647565efaef1279de66b82000232670a409c3a8c23795828899308390c6d49e184a4,
0x30d9e5ec0076e35580a40020f6a5a8084000825b9842f9766071c212920f6a5de72161555dc82e53,
0x6798cb9aecb9ee8bacdf946e98298a001b5a2dcc2b25b986420ea5671c155520a944e10dae7a62e6,
0xbb540531cc42a5b9842f0ea60959c72c4ff056c962a470ba5438436b9e98b98c3678ff00312411e6,
0xc5e343f4fd002e7ba0e1946e98298a002eabad7b000278c237124285edde7e4048ad5d5162d7edf8,
0x3d5e4a1c15000280dea45ec00779f9515f8bb54c4f6ec73215b141d91d7b62ae64399e30de6a7ec2,
0xb15c7076475506462a0a94653b98094399e30de6a76c238035575453dd7ba28cba6090a9015a5e9a,
0xb990e678c379a9da5ec23804aa0ccb0f8140014ca51f97e145240000be5d980fd6d5b8a52ea73261,
0xb99eaa759e30c15000ff911efaee42241cc96e61b14fd0563071c1d052476d5b855064ba98a82a51,
0x12a282da0666db51fd3356415001cc96e61b148c399c7076476e1540b5f9855395a59bb9cea95a0a,
0xd80e00160531c796a5f985ec2da428199b6d5337e5591fc00911efaee42055605328971e5a97e61,
0x501509e308dc498a0288987f7325b9842f230e60e83827a60959c76e130551de4e61566ea282a51,
0xb127a0e1e6909978560a946a20d815001b87e5395a6e77eee69359e798140000e8c42008632670a4
]

private def ch_3_1 : List Nat := [
0x909ef9127a05000802ad1dcc3c6a0a944e2595f26edef2b24408000779f94e4049ae720f90a11e44,
0x799e9c4a730800090a4b7be44c4a7a2763079ae77499eb98150008c39814741d28c23799f0c05420,
0x7a69db0a973804a3d4cba0c3e080000ea560819eb9ae76289dbaaeb6e1de7e404516ec7e2ed08000,
0x1dcc3b85137cabb9126e1241400020912c57bebb3f41d91c646e1b59ceea82a5162ae64399e30de6,
0x5895e4aca76d8200005a0816a598c5080001c9eb97ac1848200001405420741d2802308de679fc9a,
0x63256962649b83e906477c824c49ae77a158b4d5951043851d94d97ae84c5baf1bbc20639922088d,
0x2305912420992720f81400244b16bb076471bc2d164009fc20912c5aec1d91c6f164360003a0e049,
0x5687242595080007325b9842f9766071d54052318863c741d2802308de6726b0c7f077a94c3b8436,
0x1905925c836586f0009f239961900058d5f1a99664c7c1640062d8d27c97b7163862106b0360016a,
0xbfd20bbd19bc6f3c0ef4bdb0416f051f0001647f6587c47188164007606a1cd6b51dc27fe1f1fc00,
0x1648e6587a8c00894eab3bcd259059001dd1a8735ad4b709ff87c8e001a889df861e922308d002fe,
0x89a4292f0d12a287bdf19041d0af1c67e56422649baca7983e7a895b51970e2583b47c234361bd8f,
0x6102a6b9de7edf88a4900019fb0c959086f128429d88d002289ba066d66d7ec6f001d073a6886dfc,
0x67ae605000241e3799efc72429cc6f7a65612ac8376760299b0fadf9a46f002e167ae6b9c8dad673,
0x12a6e9b5fb1bc00909db8d6da16400084a48c99c051605323871e5a9725f984591be47c708d79ae7,
0x8d1fb29a6d240001be62c4831959e6062e16b8598386112a6e9b5fb2340067f1c79ae16b85983861,
0x679aeb99deb9c9090a0e1844a9ba6d7ec9700088540908b53a95084ac4a6109039b4900004a9b824,
0xf4002c4b9574a700256b20de2e55d290007a5fbb21a227c00128379b824a90506d66d7ec37002e1,
0x1b58632c00ad9957b879538c5000a16813bbd9b2be2f96ad2c4bd7930c00659931e8ac0003d02253,
0xa18a40006728e5194c35130449629832cc3bc6ef63992228724698630c00bd1a0bc45dbbcc51c91a,
0x32d8e6488a1c91a618c30004c1ae9e29c00779f97d490290a7b383d8c283404b6564c3501647e0f8,
0x1d8aa9c1236268f7d9c4ad0d50018b6349b1e94757caa71134a3cd20015019ca3946530d44496298,
0x64c8b2155359dc44d1026268f48468000d217868658ac58d4f3545e000731a18159df622eb41a000,
0x4d1026268f4845e002fe284c31306b29e53960893a0b6950a30ce833ac35500e0790f8a7e961798f,
0x19d40591e43e0881aca7960890ce9617aff48303c130516db366915178001798f64c8b2155359dc4,
0x5417719ca39469d37c88be2f96d92c4d92f5595e5e52a290006c99d45088002833ace4950353829f,
0x4a8a6002289b89f9b6df3c850908a68d2b12910d68a2db3ac80f6307a868bbef1682f4bd85e2d8a7,
0x2c6ce1780029d5028e510d4a6298003d06ba7ac62d8a70006737e9f222f8be5b64b1364bd5657979,
0x2ef1785e002837e50da30eb8b4b1b3868bbc5e1a0007a9f5a30a6002f1682f4bd8a6a0df9a305e,
0x37c44960e0a60cb30eef2205ebc559680b6bdacebe0b9be68c6d93b4e136619522c85e000a130cc3,
0x94ca3220007a45e1780066db577861242421a0003ca0e1426990868734a78b55019ca394653a7435,
0x989cc6bc9779ac20de2629042106348c2b11a0f283a69908887a45e2983700256964341aedd54044,
0x1e6172c2c72b1434888b5e9392540d69819d40591e41ae58a5833178008c5ef2365c981c70be5b,
0x234003ca0e9926b12842106268d2309a5d288def7e6428d48879b12b3e6267e601785e002e16b888,
0x43490240001282425c008b48d3a0e45a67268901b3a8e0f490002540d69819d40591e41ae58a5833,
0x8d0420c0709908d11c8d0005c25c8d241de7e62da06723a0ec40559514d87e29b5003519e9824000,
0x4368e68aa46922db38b80cc00235e927d0396634a046b170977e550434678b698392540d43500090,
0xd4007bde6b0acfc725c0d6b1108400c070c86539ba645404511e98154a0ab01f032960cedd18603,
0x51418ac5f8211400cc0079b12b3ec79899f980330cc001284799045002238ea037f2342810380140,
0x80dfc186348df1a40d408031b26833001ef0cee1c6997341de186819ca2d165fb40492959044ea54,
0x170f14a55f19c005d95777e1095c5c001043927216400800a096f1b26855001db8d43388e3a0d65b,
0x2514f2100063d20668672a884725df1717a3c45c002578365550df4210006c46772657a821019c00,
0x9120d632400062d8d1909426d4723400170844806464c9120d632100016f05c0eff1919363491,
0xbc5a0c0ef4bdb042108d001202418f159186e9765b476658a8762a32440019090659932511c5c490,
0xbd2f6c1084170001718b668671e87647171170001662d721615550138a516ee72a6c91236febfeef,
0x482efbc5a0c0ef4bdb0416f0516c00236c92c5755e0e294501a6dbb9c89117090bfaffbbef168303,
0x95a5871cc8afdea160b7ab6a408ce7a605cae467720b13ea2db26723905c001755e0e219c00bfaff,
0xab8d968a2db2459164000bc31974062dea4ab8d968a2db24591e80096e61b16c70bc310e30c97660,
0x22bf322c30c0430c907aae9636c259600d034005407a98859a90bb2dece164000c25d980062dc2b,
0x9890467e2d4340d0022180dfc186348df1a10a2874a6e8e8555005c165c773a5a9725fc5b1c67c3d,
0xc719f79ac367895b9ae70c800906bb0ddd09a05e116260cc0d7be4280c618d31a6ec4279a6ec4acf,
0x18437001ef7c5ecb11409b41a12c98a603f066a50dc001bf1c67df179a6db6a0e0cc0071e5a9706f,
0xdc370006f0cdf17325b9b41583833002601003094e540dde37bc6890a0e0dc0067ae6b9c3790888,
0xcc001083e9ba647c9d08c4321020e909ef2b9e30dc339883105656b68180dc009b5b57ec4000226,
0x3ca0e992427bdf12ba26b11e37b01167940b9ae70ceb1066982ac9894433000339883105656b6818,
0x4ea5426135a7c5c000f21666ba6011178007e5b8a3086249a2b245c000ab26251164009b9f210032,
0x626295831060007301596c150020e185b5178007bdf17b2c478d40066e167ae6b9c5c179b577a2d,
0x5d033002310cc4a89832011f27b5de525b831c320003217a427bde305531b6818972b1170320019f,
0x23864000686586a1fd5f1bc001d91c5c468000641719664c76471711900020c6a57c5c001f27b5f7,
0x1cd6b12c00062da71e5ab0eae0ae562544b94ed41f04496036190360022d9ddda1bc001918f1bcac,
0x4b92c569524a0730004b1cd962b06812c001a8735ad4b22dffb4473000df38e541900063d9322c6a,
0x3784b000b61cceb1cc0028700c08d1174c51a46d568be5393f3506d002efbc4736c1bc6ad221cc00,
0x270f4b42ab07c760003437ad06149c1b4004804b95a59a6834032d0abc9c112ab016ce1b47361577,
0x6c1bc6ad221d8006358b2887664cac1a0680008b215671d8001dac90d06db41772706d0000568985,
0xb4c0c001923145d17400bbef1682f4bd8764bc7a665364e152598b21f000be514be170b5a141e800,
0x1c8695a94a2298e1d5feb4c5d000b6b3acb015a211174aac0ca687c2845d1c8695a94a2298e1d5fe,
0x3ac5d285a01d873bd2f64b2ce1a15256928030004e1256747a2e94a509281a000bc6efbf85d1a256,
0x31a3c8509ae64106309a46f0da5c982b1419c70be62066dab507716698a7c6412c6d3a2540316f,
0x7c47b91226b11ec79940b85310cc0c779f98b66b3c9974ea544d498a7c19ac418b69c796ac32540c,
0xb0ab80baa402ece2dd5071cc241ec302c007bde6b100d0001d035d90de340c9d080e6890a21055ef,
0x138b0be2d659a0c0c8000656a569275f9366744e832d6064004a0cc5997e49c19000b82da8a05400,
0x8ce6c7e8150019d13852b594e852085be2a73437001b06aef913852be14eaf1ee0d800065b06aef9,
0x8b5913f2740280097e610f40801a53ab8b7542bf41c2f0c254b0cc29641b0557d0c8360def8716f9,
0x540a001c75400a96ec50be5d9802d2de2da90fc0ba743b256b24052c6bd19c54a6c050000a366ce,
0xbbc150b9e81a6e280a125fa3f7040500065654752642e000c676a2d0b4004407105400285a0bd2f6,
0x9a03e9ae6412a261871a0363a124555000b79c059725f9843d28006ab8b7542bf41ec330a5902af1,
0x742038d2379a03e749fc9ac050b5bb014009b80a8c44002c00742038d2640f80a00184742038d237,
0xa280b001ef7c6445004980269ac20707d6fb41cd96c3802c008c99c03247766b58382a02c4a1845e,
0x1da8d9b87426802eb590a21108747c46f0cc0c0020e80dfc8d2370f84274a740a9bb02e3a124f6,
0x5741f002b590a2107442106307bdf103644055b8a31013e95d05400741d2a0531335cd9dd5d3e815,
0x71dc81340a5deb590a211301d061ef03644b69972740a0004a8980c0541f6e1d002e6802c00771d6,
0xa908f0300002ddb8d6da88de602c0090a217bc0b001d902e2881d4d4f9cd7725b9860b94db80be5d,
0x54008e6367700d002318e9d080e348dc418a2681162640e077f03596d3e5002f9760b94c5502597,
0x314d4f9cd7725b9860b946539ca910be5d71dc838809135e70f2a45debd39c5569c05001ef79888,
0x38140160f6a5de4340a9064707418b3c0b8380daec158c5d080e348de681162610a28749fc81e3a,
0x9264c7f1e742203531cc74a5b986300c656720c42b49e6700c000048740b001de435dc7596102800,
0x7790d036d8905d993db87400c014007701f0b1da91c1d060f9b3de7034008da43b6241911f2b12b3,
0xbbc877885a08014000af14626ab9ed01a309f027038000040200e19872208941e46ede941ca0140b,
0xb55fc738389600e6a14d3a62680f1312a28a9cee2ec09b26ab050a1682f4bdaf76d1994580e002f1,
0x76e355700e0000c039cd96e61279c76715c2b6307480c002db7225a97e61b282b959cc259445719c,
0x731d296e618c09a0e25871dc8562db39458279a70500046ede72ddeb110d79c1803a4f6e00c03000,
0xb9231678157315c9f9c7968270ae56a01e90500096e61722db74c9e8c1982b415002037f13d51200,
0xc4a5b0625c056e043ae47816c76e45511fc03000731c757015002de941cb7780eb110d93de706014,
0x8d23bc541e002308dca081203806005fc140022290ed8906447ca499301d031d1422b3051a379ecf,
0x83e348ef150b400b810eb91e05b1db91544571fc756600be5b051d3609d1ace689107e7c0f08120f,
0xa64310002e74e302830f8042e002398120f8d23bc542e001e07f01474d82746b39a2441f9f03c204,
0x9a6df054007f5f8acd8274432000a0018498a201ab9417f5f879607acdd160a8574e3701ec40440f,
0x83a535520a0b80090a4843c2d001cc0565f915440b6310babb7ca41910318c1d30c94d812340fa82,
0xb99b65de074a3732a59810ce8e69333c15000389602d0b99b65dd28c23716203269548002d0004c,
0x962036a154812000a89a6ec780780068d1b6501e0381596e610be5d71d58570e50b644b16bb076b5,
0x11e28a12df0c40080e387b2260a0970a8007325b986c50be5d71c1d91d580b8e566d9774a308dcca,
0xaa34ac2a7800318e20ec4cb78e9071f5120f6c3a2abf0620f99b1a058c29641c0c8007b1f18984a,
0xd4007f1ce9a2b0a9e010cc316eebb1fa39594b80cc008fa38aef136ec7d0cc008d9b8aedfc739bb,
0x1e5115c71e5f985cd608327443581239536bb7f4f30c8008d0338c6710c43e9aa0e81a28a244a,
0x74604535fd3ceb3912bb0dc008da3981036001cc07a5b9842f975c7560e50b41e00242886487c435,
0x8e03890644b12b30444181a281284989a697b03e9d8210028ec68a07900fa6441002bb0a9bb0e000,
0xb92319cd9e7a437001b87f1ceaceb008c3f12a28b7e8441dbb7ca6e9f2070d8000d8376e1fc80c21,
0x41c3d12628b0ebf062660583c07258aac250940090644b283e09c34958378d8360d80074668421fc,
0xce688c6717f4310f94d6ee6483ebb1263b030008d9b8aedfc739bbac2a70c6000263883b132de3a,
0x9831cc4a620540003015b7a507780e4343507944571c796a5f985cd609cb086348dc360c827095d1,
0x7f1ceb7eb39a2b0b160080415aee940c47d8e180c4ede68c6007800902390c60f41294a38623010b,
0x4131c0ae2895a6e79edf6a9b5a405f02800079e084d4524dd19c41e00182769d1906479c41d10a28,
0x439da7464191ef2b90428a1fcb7eb3055e731c6c180150011bb782c029c777a5a9720f609da91c42,
0x9700d03400acdfc8c6710c40e786de6941e0000a0780e755e1b7a60bb9a3286e060af00bc3096e54,
0x8dc0d76dd2641cc96e610be5d71d580b8e566c0d00144570158924631dda9064e079d146ede71dde,
0x204585d69802f96dcc641d20501e00224919da91cf979f1296dccb791b641d17f1d299c1500234,
0x91815768c779e475224ec4a5b43dcc69415002de435cc96e6107c2f975c776a475601d396c50b421,
0x9c41e001db0541e731de96e6146c2f975c7781580b99b39415002de46d907801e0002168d1b07a24,
0x9231430319d80a002030aa7609000128280902100224b6de707c007841e779c746e5c7801f769d1,
0x439d1b92037f02aa26b30280002ade46d90746030a8d30280071e5a971d60631c5841f8120f46c0a,
0x29dc028000040287220016450d5db03400034155115c0798276a4191c1d086260280eb79a346ee0,
0x30005f5651ae597a81500203812388b5f1129688ac6b965ea030000040200e1987220894050340c,
0x68d1b5115cb819443ae175660b902f98917739a503234ac03080201054893f9006851f61cd7a5870,
0xf8fc126848b512054008e17f0c6413f00e00001008038661c882250140d0280402cc9869db03ade,
0x78150029409c2471e5c3dcfa99825002de69424000fc91c424122b07c001291211e840780090644,
0xa101f039128b40e0010110a2b094001291207a41a103e078006081f61e2d89d558384aa3a2b09415,
0x9981f89d553dc0e0004a8b41fa360e81a899a4490a8000384a89a2d7b01f8e28d8380e00228b7e8d,
0x1ba9e05c0079c1aa7a9605c170001f2e15905400846010542591c3e0382471e5c0aa288aedf35a8d,
0x64001a4825681b0016750cdc05c009a2660f029aac17afde979259a681203ecc048000c017b301b,
0x775c68bc17000174dc246ddac158170020db48832a17c09000285a0bd2f6414dabe2f99b1b671419,
0xbc6efbf81762d8f159186e8246588050ed282412000662a1570900005ca2635961a8661711e56ca5,
0x824190001762d8f158246588050ed2824190001217e560d0dd0ee54b0cbda6810b31e70680fa5819,
0x95058042c3aaecc0f1e706a66a58190901763d8b6e918038004805b66824000194805b13c53b5d4f,
0x8b6275556112a2884cfb094b6232478aedfc69590f8b9a128221812c5a387a5e495a59a68343743b,
0x5441f2d95d0480007c15576ae2d010002348deb08000e46ede9419c71e5a9725f98481a9c0994c15,
0x98481048108b6275844a084288a24184c252d266b7c3ec6aae0f284026ab7a65609834b401500155,
0x7962bb7c3e61d017aa56966829983a0ee5b9881c974080f029a5aab04c17001a3b7a50661c796a5f,
0x7c44a8a03ea12df05400054178111bb799c71e5a97e6120410048150022d89c4a084288a24191213,
0x25cac5c7b79a33eee0695ea9657fb85f180168abc5805c000565c71ede46e11811876962d09647,
0x55419b7a5071e5f9871a2d2ae026ab09a58b40580d2565a1e905c0068d1b7aa5680434abed009819,
0x89a767b0240004a086418aeca218b90d2c9064008b627128210a22884e2bb7d874066605c3c3dea6,
0x578320016a569090c0002d4bcb242c0031aa39e902168aac2616258094002d0b6ab9592d41906400,
0xbd2f60c8350ccba4c9720c8007b8a98cd9970cbf0d40050a7d6f833000300c94a60d240c8002e909,
0x16a055681b75e52821464fcd4832aa0d80063ab220835000301698e649cf2091157833000a16813c,
0x654630c000639920d41b7acc15281b00026960580caf1bbde20cd95b4c367ad6a529834903600035,
0x84c115a22c7b0430daafaac0f11258a65e40caf1bbde206c30518d41e53fb4e0506c00304200c266,
0x95fb4b5680d80012026aac260002b0d266b403c12026aac30002560b2ae018b38c28eb12cab25fb,
0x904a084288a2419122b9a2df0c2567a8192d8b8ab806a39fb4b56803800565512181906c19000b6,
0x546a24cc2365eaf16017002669c31c84c11104150000e80e38054178111bb799c71e5a9725f98481,
0x160e065d594cc190001589d8784c1500204054290f29b09836096587ee135a1459e41706ce005400,
0xaac238c00806c00845fb84d68a12700a43ca6c2696019a88178c00811a53064002d2ae02407aaec9,
0x2407a7ac416011abe9903c07001513601b0f266c7011a5a990e65803c58abc1b00026962a2162af,
0xb0e005400128210a228906448ae68b7c30959ea660152d8b90671a6ede47a5ec5a2848b01b2d2ae,
0x64200cd951c94a60d240640015de86483506400026ab1601365d33564150d0ecb0e96058130029b,
0x4eae018b48c282514270fa472cf1c0602b959e7046c3a6ce0b2419abc0f08e980180016032bc6ef,
0x34d9c84e708a62a0a43c7eedf5a12d044065453365c58aac440223005c0600258964447aa9e04400,
0xc69bb7a5ec0c6269044a0fa8402000846134ce7065c3c162ab01c0080e3801e268b4247b2046ee89,
0x12a2884edf6ed7f078130015137a56021685f52602000c5a38022288a84a89a137b1bb02000b7c07,
0x1283ea1013000132e16502198671ea95a110ae476ed7d0fb168e1f17b22612a28a12df020008b627,
0x5e0e81a288e04a899ec05c00c68138e23ac5b130f47d41ebfb0c182f66607017001f17b03189a41,
0x6701784e279c2298a8b885829b7e387ed6801d592d4150ac343b247952c338016b0a9606807001bb,
0x22136ec1583a068a23812a267b0060031a04e38c4d0730ac30540089e2c8a62a2e0110200002201,
0x81a2812a26091ec10a476ec2a0f807001fc7380e652de941c796a5c97e6101a34ac2a78000901e59,
0x8ac099582b37647a103e020007a9a3661aa205e904a840403e9062d11c09000420aa470f8080020e,
0xa600900234092041282810008000076d59b022348122d128288ae6d376567a9e96a807000136ec08,
0x8b2298aa167b1fbb7c089e009a0a8412849a24060003e906479c447c702b95a895cc278c0a003c22,
0x96ce501c000040200e1987220894050340a0100b3261a03144570068c59071e5a9725f9840784e27,
0xb79cc71e610200001dfc845d246ede9e59c7325b9842f39939975c70442d65ec5328080019066dcc,
0x76478b4780f9bba341f0380068d1b7aa568103a9122d08409002138b2298a8085a1587ee318451b,
0xb791b0380096e610be5d0391b026048ae2d1280e002de941c7c6958550e58002d9109ab142116258,
0x642048ddd2020007325b9842f975c70b80f000080399001dcc9855871c08001d28c23780c0e73014,
0x400074a008c2372825b984f58ac09b780f71d5804000022068a04a10a478b43e9a4f55a00fb791b,
0x96e610be5d71d583942d65ec532a59338080019001dcc9855871c070020e4f410641cc03e61561c7,
0x268ca962761e00e00001008038661c882250140d0280402cc98680c018085201001c0e8451bb79cc,
0x39ccb791b844140080096e610be5d03ade46c098122b8b44a0380071d58550e50b64480197b1421,
0x12809001ccb791b8441401c000040200e1987220894050340a0100b3261a030060223401dd280e30,
0x100e1987220894050340a0100b3261a018088d00296e61026de71c0f560020011b026048ae2d,
0x4038661c8800d0280b03006009cc641d201c01
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 898 71 0xbbf8000000006d7ff00000000658ffe00000000000000000000000000000000000000000008000000000000000000580002000000000000008780000020400000004000000101400108090081c01620000800000000000000000000000000000000000c00040000005000c004000000000000080000400000000000000100082800000001100d00220c4200020228000000000000000000000000000000004100000000000000000001000000000040100011000040009802080104000100004100004101104004004000c00000000140080cc00000cdc4c00c004c00ccc01c002c0094200000000000000000000c2a30a00000000000000010620000000000000201090800080002060600e9c64000430003003003273a00000008031101125000100ce05140228260920077feefe00920822f9bbb98020800822d9fb9999d8000000000606622020000800802282c9cdf2392893440ffdf9980020000014328100504344704014104f205fffffffffff700000000000400080000000000000000000000000000000000000082400ca200000000000000000000000001209048001000000001403019480424182851a71b81181b981d1931011901881d080199999999f98101020108199999b8ba9b191113002198008606d000807058f0de15f7b4f07ce08406e1b3e4f33ec3a48407e18080777f8ffeffffff7ffffa17
      ((Nat.shiftLeft 1 123, 0) :: (0, Nat.shiftLeft 1 122) :: (0, Nat.shiftLeft 1 126) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x87a22658067b599018006a5eb8a196692278903165800015e97a9a777c00004027780477de175404,
0x789f0749f1131ee7e9b869000015e579dbe014000040278c04791e66f5990020180dd669e0565800,
0x1009de78d996a5d57bdf9745f1131b700001009de78c04665bd7c9b77b84c7c5f5745a9001d6,
0x71db87d9fa131e200133921a578400015a47f1d50003735a1674400130260a8498a426002b56a9bd,
0x839e1690000040200dde78c04665a96dc05691d5781e27c1f3775c77e5f513005001d97bdf27e1dd,
0xcccf89de4001c976233788006d9b3619b60021b89ca60ce9678000348d7858d7001d867a2f75400,
0x5e82a80a0466cd7108200a696a422f99e93298af88c1006a429b80a850087980073dd58084279400,
0x8bdc97a80079c0f066249e431042997a400a7a9b040239e5e7001a578979792186cc1f5b1e58c572,
0x5b6a466de07a61833d795d8c46b279980105b4006cc207a6677a400a7a990c43389218065eb0022a,
0x76240b5e9001a479a096ec4909a02811d58c57a0a4d77a96d056188683389c1d8902d798007adb0,
0x5452f4d5153f0001fd043f28a1fc006c9ba6fdbc4d5b2001866d990189b24d5b20001f8621a0ce27,
0x3f1c8495134867c41000445c476d0f89511001b23e98664073188fc410001fcfc3dcfa2828c3e800,
0x640623a49a96e83a303b8645a188001fd11619901cc730012544d219f1110003296c188666441111,
0x81462001a7671a05c85a000733f05a76d0f89628018ac01800188fa3dca086583a0e8c1685a00186,
0xc43389218064a00022f6259e268008829c0c8b19b47f00131831d291462609b4179961cc00461c7,
0x131ee6b035964f7001ef7e5ac0983d81216980130bc119d8e9002188683c37e935e413811ce2b000,
0x5e62f445f24c0dd444006b26004295a403043cc03325b444005253d2990f0021ba44363e8007c5f4,
0x6bcd6a412500141510ff48400870310f0e9a4d15000df36d4944c00445ce8101116e604c1ac44400,
0x8a5eb4e943344ca8bd51001b36b2604d4006b12f96ccc525466bcd1a412f0006e05a364bc0036d49,
0x169ba0019a66d416d8000b41986190000d636d496180080a04108298a5830020983826126047a5e4,
0x615f00014151154459ed002049b4ad2c5ba76c002a4ad525bf0001604a2d6f00088223a7031871b6,
0x6cdac7ca1e002209d9f67f00004c22865fa0004184e140be1c029f6000110a69b7cc0080e376f9c7,
0x3bd4990885880882aa1c9640007012808120022d88a28001a569da250625001f27262f8d8ef88800,
0x39d40a3000679cf80a2d10a22a280077e11829bea0c00872930f27c002206e8320326d6e8005e636,
0x8b58f8e19e3bd49574aab18005ca375e99c870d937939984d5b1400759d44eec4001ce726028acef,
0x73a8c808aa3bd49b1800676c6775d6a29cf80a799c0422b628941463bcc68d8c600136815ca6e1d9,
0x54c0066a1f88e268959ca0cc680e376fac64da3892dd91084b63e593be8c524aa31800775d663d89,
0xef525535e659330e6b1553001ce7268c8123b8ac88321d939d7654dac1b85b66e5fa501a04276,
0x8926da303036cc8a4176071ac97c1a0427632000512386721c108318922854e3663dce725c28ed53,
0x505a08ec00695a7504ea0028380e376f953775d663d89739c980a046ea2b8b4423be505259b2b4ea,
0x802040c62012e0b73a36964423be285259e4f91a57e50398c600238821b86edbe4ce590028a73e04,
0x21ca4c88500e78adca4cd2c399cd355779e0bb30a1a9800e46800a90c63aa833223b5119c6821c,
0x5d11a4da056e11a001a08020412dce5e63622a163bd4921620891f64680a850089b9cda012c6e11a,
0x574006e1be7b84c7c64574a280017463ea466a1f88e263bce74f55d2a95d001f27d628131ee678c6,
0x19a672268ec004da0572a2b8b59e8a15d7d1d290e3618a451304b92d5d0018f940ef8d8007655d,
0x6fa284ce280021ca4cc22ee1886a603740e8e639001f602a140226ea01cd96400078320602c96c18,
0x864145ac008a19e6ee0b8a44b5a8005a96eb0d7c5ad6f4350d002598804485008106809b9cda0000,
0xa556e5c57e41d6f002beaf17322468201425b80067a298b44c12dee82dcaa4d2c734bb3f67897822,
0x4c97e001715f9075f0004ccc28e61886a602b135378dd0396c9fe2b02cb1851d49003e9bccf500a9,
0x219868f83094a8e4001601452a5f30a39861ac2b1d93796c9427f2a4b1a557cafabc5cc891a061,
0x9e0c20014a4ccf82fa198e40012ca2406455f80082e93099ee2ed6f72a2b8e4585f94a748e67c56f,
0x811ce5e63bad6c1add74b090dae2b95aa8087031882247d96b5fa0ba4c267ba3930a1a2fa8d7356f,
0x9f2180c4d98917c0fabe9bebc0ad73984892027e515426d5c1698e5569f765d1a000424695d68200,
0x729b87ba2b130497c60b402192f8589e1cd4695d10e149d0410fa7a40000882240283e9d15d0021c,
0x9e96b000581e2191e00057443852741043e9e91a001a08ee00ad6c1add745aac2435beae2b952933,
0x965d042920256b0fc4a88224a7c3e9bc2b0da18985b35b0aa9a8a835271a642e35000852741003e,
0x7c60b46a0009411974d4002a4a9640002a6a9d6f001b87b9f8130497c60b765f5748789e11a80252,
0x9004c1244aaa1f5a7db386036128006e095245eea7c49468006b56f901748a1b81e0d47ba7813049,
0xa09b57055a7dd97350005dd8246a276ce180f27f001ee8e1b85ac007496b5dc3f8903e9bd1a5d238,
0x5bcd41e240872b5b0678adc310f224862c2435cd0fab99bc2b46a615f2beaf1732248051542698e5,
0x130267c60b7d5d2351749019a86d6f5dea86ce183403652a45a7c4a0a04a001be8a1b8529f87667f,
0xadd745aac2435bb82eb812df16c292024d4852730fe240f83f0004001e71350004013672a2b8b56b,
0x2028e1ce131f17d5d271d8940000674c280a0873979aa44a67a2d72a474b136735a08ee00ad6c1,
0x861977c9f5131ee3183f001f06cd97001f18b84c12e4b568006d2a6861c03e98f3bc635013d2a91a,
0x23737a1865df27d553131000003f5ca038dea49019a8ee1b87e23899be4d9001091a569d25e8d0,
0x54e381302682df50f2186ce820004254d53000d95dec413a1465c0067a2f3bdc563d53001f23191a,
0x5cd0c2246857ac5000591593f56d4b44ac3002028e04c09a0b7d43c861f06cea5001a0811ceaa6a8,
0x501114c28c29a766b1798be952b25bb14cc5ec00adab8aeabbaf6be5ed8841505002c1b090db0d71,
0xa2e480acc8002828dd005eac484c2fa94424157b7c9f5130c8320007c1b371e188698f9f0ef1b86c,
0x7359e8020410a2d8a6227f04b82dce099ee72a2faa422864efaa00e0518f6cdaf2b216a565b3551f,
0x80e376d21886a7c378be2ed7a4fac466db09729514852001a0aa60473900001974f99b32196821a0,
0xa78891927e515426d5c1698e57dd6366007002038ddbe320005d2a49019c872260c620890c85bd00,
0x31882247f1f61e26e4f9b0679bb82e2da484b0e83c25a19860078517c0500e02abe97ebc2ed73,
0x1695dd9728a0b4f9bb5ec005be40ad6c1adec2436b901c07000e58504302a2039400104089b8e5,
0x35613859d42b0db6ce6a609dc5a8005a640aa1b32b25ba2c2b5a8006f96a01d7b3649682d3e6ec07,
0x354de85a1836db39a982770a4000d965d695a40067a2d88a297284c12dee82e4808a193f40e0516a,
0x1e13e67a2d8a44c12deea4c22864bb0381497c07001694f99e5aa2d88a294060b130a47b8fd5dc22,
0x902295d25967a935f852002830fd444ec52321a07350080204739793961c0c620891fc01e08108a4,
0x10a02130267c60b765ce7483a86589161ca8b5bc97c1a042762900077d968160868100800461096f,
0x6c1af57ca4000310cca088218a78526c1b483d33529ad29174902a66cdaf7015f148006e2287b9f8,
0x396788019d6814457c007ae9ea49900267a352130b8d400240672a6511c066a1f6402d8629e6d1b3,
0x10a2957c00808d49e9ce0ba165e62f3596a0020f8a133529ca10a026b5b87b8788b4263501297c10,
0x19ca015f000528722757ddf65a05821a067200a0052000a45c9746f95f679b06edeba79905a846,
0xdb76df7001c770a317e1d26e20a65c009ba6c0bd880017b82a0f6f97b002285d19a5113e65d7b,
0x832437485a000563ed951667606a5f2d9329247aa940052d3f1c8fb5d4fb001715cc8c2008951659,
0x5dd4467096872c90020a83dbeb2000ad6c1adec2436b8b1c004da0c8a1d263e4571ec60020016936,
0x4c11a38b28006723b8713e0c56988169001be8a13352842809b87b9f8130267c60b765f574a7f,
0x1b11a0ba88573a39d0a38003ed952d9324d24940a490001403a5bb30008a6420481096dfc03acb,
0xe105b066ab090d36cd84c0ccb32760423da38fb654f4440e1579fd935a1408004c9343d1025d4f4,
0x5ce561f0da000da5c5fd741da959ff6a0da0021d841b57f40073a82aae318f2aeb1213852ad98c2f,
0x761a8002c1b090d369b11a1755cc7c15a818b62902e14724e3aa631368003ecf4654da508e843975,
0x892188669f6cd76a9969aa18566dc7715dca49a88dd978c50291ec484def4e8d53b505368da002a9,
0x95d6463daf1b0aa18e994e0830b8a75e66e7303f002a6aa1856a197408006723b8713b0c43c0ea20,
0x2028e04c0a8267c60982df5369444d99a86e1f88e26409b38603c0f4fa0b4368583fa5def66dd9,
0x714da001ef7e42a09a0b0f21c89d9c0d9444d99a749d940a975918f66c6c95e456bcd0a658e20ca7,
0x225424c8e87f4002e8566c468a19da0021c89d9c33d4492d9a88c298000a850089dcad4f4ef63ec6,
0x715538bd404c17a298cf766c4a5648970b90f810416c19be76b090d769fd1654b4fcc5314005c573,
0x7fd9b54c9aa56c4071b097185414106b27696ec5330a7001694f8be7fc0071cc55a6a6700c50019b,
0x1b1fc908c5000a701dce0a97937e16368310f0dd0be2492d9c8ee26a4d3b354c563cef8bd404c0a6,
0x3683d7e407314df715795d8ca446427f21d002169b4d502e145eac43680063cef316a6614c500111,
0x4f61d0000776cb1a55b08e18f614ef18d3d8f400715c24f53033cca5e638001444ed9c68226a4c13,
0x7317993400749d44b23d0019b8763b66a1b8993692cfa0f66d8f5ef7658f960aa2bcdda55766bc63,
0x74a3d8513613a3b4f84e0024d45650671d24da4d002a661656001af3a515a799c16863960e54e8dd,
0x8f400b1a4571cd095a3694164639af1b083a661d000310f2208920b8744e915c763e56936364f800,
0x66a1f88dd23ea1d66e4d715d565dc28e1302a8a70018f958638f65850c2901e4d000aa2bd3da55af,
0x5e62fb090d332c3769fd8e00037579738ca8121d0002912e004f8007c5f529e044fa1c89d9c51136,
0x752c243663041fc769fd1654b4fc7e449755786d44800445ac4d5fc2b01385a0496cd57397a416c1,
0x96cbb33105b14ac001c7771c57554090930299f6766959201c6c2385d913858da355ce5e905b062f,
0x3027615d7944ccc96c570021d4498f958c53bc6e2b01385a0450130355ce299ac4d57926a2f54e95,
0x1745567c779ace8001fd174554f12d438e8581751f8c5001ac9805706c57000ef7158f3000052511,
0x52d34440550006d18532438002105567cc71de6b3a0005c57321084000149d8c53a1715cc8431400,
0x154000dcc596c557f07e2119f31c777ee6b65055001fd438595d54b1f87e000e87f455439751f959,
0xa998544cd833216a09dc764da502420bcd59a1ce5dd05b062f39ac2435e1156900701076a5b7f07e,
0xb61f5119a154008384229c4c7e4074fa0b92d9c8ee1c89a934ec31882247fd9b2b1f23014915d76,
0x314006cd76a99855ddd9499ef29cef7145ab184b1324b314004c13d2a8a700218868550ce1c89d9c,
0x499a8764a77beb4714f5acec6ac449abe4bab429812ab7391000042569d2315f5130467e64b01d3e,
0x66a260a4388025e394101380087227671444d99a88cc58260e7a6ca7c4a47d5d25ddb35daa861502,
0x5de6a752130e1110019c5113666a1b749d95dca7498cd0004e9154a8d5335a5778c4493354492e61,
0xa600810267e4db73a5b8d0107f2cc8cd122e8566c684a1a7e2709c000f47f4b617d4b448004a4d8,
0x80261120cc9a839001d484e630bc383566a416c1332c24349c8f1c98d0109d80e96c3936df90e400,
0x6cd76a9aa8615a871c4e66dc533626a4d9a0ea195113b77111501303b4a670a960e5778c4d584c29,
0x6507e000109d9da7f45917d4b270007a694042767680e44a33138008260e7a6ca0cc20065f17d69e,
0x5dd05b04ccb090d96c4e6901727292a787e9d8e87f45f52d342d84e0007e2119f31c5917c777ed48,
0x86600811f57d82a059b37e576a99857397ba09c77719b715118bd404c0a670a960c2160e0d59aa5e,
0x225424ca7e68db56e5ae52d95339fb96c8c1f80017d4b4d0bf656a27424c819b91f8000f13e0e829,
0x2ee1e97cbf0007e2705f67cc71dc567ee9065430859480dd949787e0017321068a409c0007e5c573,
0x39985766487f50e17d7552d343e44e0003044cdba590f31c00270c71dc565d69d1b46451477002a6,
0x8102a059ee7e5ce5e4bf5ee8266cc08bcc7858d55e9d441614b06c24347e864770d4477c65b7d0f7,
0x3a82e9307c077e4260ee04369a01f800671444d99a3161b1dc008999a5113b13a0ba4c1f05600,
0x71d9b8f1118c694501307521329a630e2969a830332cb0e00007dff01df9131f58a5b367aa67c01f,
0xe4421de261399a5113b1fa1907e939f038130467e40707c007c5f56cd76a9aa8615025eda8771c5,
0x47c1f001b37c9f5130467e5ce40179a9d6966d258592f0e400a9aa8615a80e0000fc554403188224,
0x83814455ff099ee109ce66d9e5e62c8bdca0880e6bcefa429563d280c1d17728b96e6a0accc691f2,
0x13800681cf8103f0001f65a05821a0802046723b8713b0c620891cd7da760e0398621a0f0339f20b,
0x9f0310ce20891ff66c3f80d7a364de4e63735cd585a900f5f97758f959891b1af73a024c0422b057,
0x9d8110bc0063e561b135948117f057001dd63e566246c73a02812583bc294c28c154006723b87226,
0x39c2f002028126d04c0b15dd971d2e4ce488dcd77719b0f82982e904ea74070c45e4cf89ce90be67,
0x96ce59da520b0f38ac28001e907620890557bdf91303d7c6167d42f0aa3171d8f959891b1c950e2b,
0xb4f387e526d8e5a541015c000a4ca96055000260aa0b8c62d0f2270d8d0a7d410a19ba481a04810,
0x1303d981f50a2028126d156318b4b215e241dd3a50cee730a89b828000e73b62b1dc000c41889e2b,
0x2c95b648ab9460d74cab0011946d422c8004c94d46cac002c1b090d1f8007247715c007bdf96b1c9,
0x3c2c098abf314006f5a6634c0001194751b514bf0014d56cb62c80027056158006e5c661cac000ac,
0x1d4c5685ab4dd9175cc5001fe655688551431400ad8abae2baaeebd300c57191e45217300006358b,
0x15df47e1303007e314c75355b2c99596e51339d3a8057001064217331c001589c1a1b18b5065d621,
0x2b93da55b015e1f8919a061398adc97d1f84c0c01f8c73154d56c6b5d5731d457000633e99a4e4d7,
0x959890a1ce80a04108ef1ba3666c577d549130466e9ee2a91a9613e0a000154f51fe373826d76cb1,
0x15ce59e6423117933cdd89c28000575da6733c109ca2f31057001ac4d65b0402b8be72310570018f,
0x7642f002035e82f9f028775ef7e5d91303d4c5f566dc571e314b82a808d777042a413a071e606224,
0x1562d679416699d87e791ddcc4e86b0002f679e58bdc98b4550a5f5526586e8bd2aa7c15c0094131,
0x6bc6b5e6a9a9d771dd9ba40834a18f15c005059a6761b88e70340ae52877001d87258f3bdf9131f5,
0x6a91785c510005127d87999aa14400ae0c5ad877000ab1f8c72c95b5365b654ce946a074c6b00057,
0x4511785c6b002169b4ae4e4d7734e581db01ac771f8bf145676a9c64511785c51000ac1457861127,
0xab1cdaa8e5a9e0720eb81deb631d5b535959449927d75144001f8ab1ad8461c9f2955020c006a9c6,
0x1fc551b22d8a67c7284c2bca72aa9518c51638dd33e270a00087cfa18c630019a144dc3808a4e648,
0x7c9dd63cf5236025e5ce13800138280e1cf80a04108577bdf27d1f87758f8d8ef1b8f566d9e26930,
0x8a857001dd765e27e4188082615c00958696b1af98295144f329954144007d546118659e851001ef,
0x2bd39a70ae0a00063c512348552451001c915d8f958511a5ac5250f980f3a7295949f63967a04018,
0x79c3d00218868288260e0ce1c89d9c0b61f8919a6d84e15d79145dd7e44c0f4267d66d7913a50ddc,
0x14b4d1928c21074c570005f6d5715ce7b200510002404265138000f5e433e0e9c81c3100f99e2f,
0x18457001635211417c005c5739ec8015c00adab8aeabb15c6b6118713c9f53c4f00057480b057857,
0x4d0595c573660998c03d000593266457924164006c45717c59326199903b1e5245d5651c11796d50,
0xa413aa4c497999c9283da58a62be1b87e23908cb0f8e502a14022772b84e8bcc49d04f1f85115d4b,
0x13c00838c613800775d97e44c7c5f56cd76a98385de0371e314b9330aa02810d77719b714150a60b,
0x6ce5607c000f58f959b37d44c7b9f913e02811ba11a0e138ef4f815526932a99c9603d001cf73989,
0xaa6abab6a10c4a0892a36883d00177abd2aab66d73aabaa4280020a5d2a49001f758280f5ef7c9dd,
0x669a287c570019b6da1f505a2144005daa6aa1857751c77e0c695c5839307a4f3ac028ab89d809ce,
0x4719e15631164000f5b38621a165306bdeda54a60f4003ccafa569c6be3d919e4062025e5ce16400,
0x298596cd76a9985791dd4629677ea1708d74b85900218869e45e5c973a0281046274f60d0189b62a,
0xa8ddd0f4000cc2d89c2d0021f890318703d164617b5162be56a71b38f43d001404f4af2aa9c18400,
0x1df7599681dcd39463001404f461870d816400a9240144573a9445060e7a43d0b6186cc19a9985,
0xa6e5808caa9d26416058000313ca1c51c631ac00218d751c69001418314a68a24759dd3ca0213c65,
0x3d87180a187382d23a245e67a5c17c37e16afabc5cc8723c825206c000630292e4e5ca8b62a0a43e,
0x73ebe77ebc6c1737ac87424726054b2506e0014718db07ac695f2beaf17321d0958c7223e181b800,
0xa4c3a864298b5ca4b8b97365f7f00e194000c46e8706e002bb5f573424770006e3c86a21a028697c,
0x57062000656959e8260e7a46e882246882d861b30656ca78bc6c1df759dd73e0281207119f11621c,
0x8319d0c627759cf80a79108f20ca16736509b4b12a69c2b55573179346963417cafabc5cc9c21d09,
0x86a603401d5f2beaf17321d09604985214b19cba9ea990ca1634c65000651886c83980696253aa24,
0x6960c529ca1a8eb86a2b6cc5a10a029e82a1021492c438002916800568731684c12e4b168006d218,
0x21a198697cafabc5cc871c94852c3b9e8320821697cd32ea990ec0019c8285a5a0edee0d43b0020e,
0x9e82692c6c5d57341c5d5987a8004110e140f4004247258c873c5715985d1b000198549d4670006a,
0x3dad6c71fab7ae477189444da056899d891ad0c61c89c65169e90ed4a51da5824679825f08202,
0x6b6b7ae46516a0e6960c529ca748eb9162b10a020a85d001e90ed4a51da58246709a029825f0805a,
0x8582951db0849cda7a7903e1886951061798a9c903c008314a73e023c862001444da0568857676b5,
0xaf8cf0a6bc4ea9b5ccd12cd0921e9997d5c558ba19c00189a567a098384909a02811e98a4f20c86b,
0x10931832430bc57ad5ca765cf810e5addcdae46717a2b1802c96c2f00218868363401d0617c63a2b,
0x3a9448380f19e023d80f0005d03c67808f20bc2f001cf09a09831a519c000c89d3d86f85a0e694ea,
0x3a94450609839b34d61a09a027a46a274f64e57a2e469a640f002b51fab71deb90bc000bc7ead457,
0xb618274f66cc195b2a69029e0bdb0679df81e290a693160637652e03c000c61c89c0f0be4015ea6,
0x67a290a6120e1b38621a0cc2d890181a5eaa65af0cc0003e208922568a09839445044909a02811e9,
0x5b64a29a1f05c3e8be913110405c008621a0e0180e000715af61455000617a9e45b579770550e000,
0xad5d01a5b6c9c8710fc018000c4443c86989d39a6455184386cc205da5642de432ddc7669696de6,
0x5e208900b2b82d861396cc20064d75da56a7a9ba590b771d9714232bd3a7996d92a72908a60fa2f,
0xf5ef7e44c7c40fb1ea49005115cea511418260e1242680a047a49d3d97722e6d0ce018c42984a93,
0x9009ea9a4f48833002c715d4403ddfa8ea1640869e93935c8185a9936c5552417001d67744f03c00,
0x560718608e5f2beaf1732088723d480cc000be4015ea64e5c01aa1a93c710e00035c669785c0bd7a,
0x9806caf973af0170000f77e126c029a7a996418685a7a0dc330e19eaa63e5be40ad47e458d1adeb9,
0x318722705c3351136814a4ad47e689c26b5b0adc2fae67a0ee991956261a1651ccc3486696d7c,
0xae6056b5b80ec6552833001a58260e7a44611602801ce5e417891a20b6185101903e9ea8ddf6c017,
0xdc1750433b1c5705c0069417825bb05c0077e0503c37001315060c68857892b51f80fadc2f0c627,
0xcda56ee090cc004c5416e1ee68857892b5b1c7eadc2f0c5adae59d16833001f27d44c119ee809f9,
0xa79dd60823a4c298b4744b8fd2e65e05c0018ce551d2e3e078865ca2d62a8b65f575f308c23001be,
0x8c007a4170183377e05659d673e0281207118f61adf1892256882d82618485417b9b3080197e59e,
0x3ca149b408a20238ac5e1f618018d07c9f55f1d9132be601f9af1bf5cc9c21d0957023000600b25b,
0x8a1ee52842808eb0aa2b01800018657d4625284c3ae4b8ad3e01800814637586273e0281c440c86f,
0x7a1ec011996a5b7015a705e0e696253aa244c60c15eb5b1c7e0c61c89eb70beb9728236b4066e1be,
0x809d97d5d20aa316747873e787341701d5773179aa44a05c007a452592553cc170000100803779e3,
0x150769782f0022d8b0290b000809cf4d96b7282a8b423001315060c529b87ba287e04c125f182442,
0xa78a089d900ce025a87b7e4380004211a290cc000a6008102a7b9b84d92e73c5c845e9a78a0870e5,
0x21c701b67d4dd457049964e530c0000c0d78597c0babe9dabc0621a5cc8421d4b4fcb80b8007a5eb,
0x96db30ed6c990952b4300c0005d5735fd0a0f4001c06d4dd453b09964cb817e440ec005f2beaf173,
0x8b9364ba4803e8a759cd9e421a7e9a0d43a088470342ea646d0c22419142514f0034000743286a6d,
0x1fab75cab96782c0bc3d03423845e90e29e4d8a089d6b3504c8a40d000420ce29a0c4c12dee729f9,
0x1edee7e5b873aa9aa1af8bce41021410e009042911e3ea7db38603605c0005db06ee0982e9266eb5,
0x5dc2e4d9b85adf8131c97d6a96cea805c001ece47e5ceaa62faa1af0b800282276421f8927a66944,
0x7a61105c004c60c8a1b87b9cf12609b242e001bb66d9e8260ba48230b21105ea366a1ba44fa86091,
0x5082f0002c7258c3ce4e08d755cc7a1f1455992b0bc001c8684d14b656108fdcb08c000b99e05c23,
0xa9f1a5df87d5978de310d891861e9749051faa10c43a8642f048569265f040e5802a55c57320089,
0x1895ddc535e3e165e033d26a5aa329a1f640360004c0a8a38c430001444d96b66a1b87e266e04c,
0x36ab8e48a62f11600459af6324faa08d862abab6a14147e0ea1908d755cc751e8f453d3745c36,
0x864563d2a3a7d9a284213ee772d84d97e730403e001af6ce18165e40ec00ae2b65d573158753d038,
0x978850401a9d80e08a1911c00ab83eab444001af0edf2495496b0cc96c40002a14147e0f0a00ea18,
0xd800625777151c35c590a1e033eb1a58ed87ca60a0007ca4f7151c524db3321696c445dc2824ab1,
0x7d43baa2ab0a2ae142ada843128220a8df666a269c40a8504d0bc008f03604840aa2ab11c2814044,
0x110008a5830a9ee7e5b8738f54da2f631160ec008082f0c1ee7e5b803dce4ba115e5e90d8294fa00,
0x110298f03e0d9ce9b4320d22486019a8d9a86e9724419001790d836002048e9ce0f979ab440aaea8,
0x33819000197b8a30c2048c429064006e12e066310a6040c1f97397910028aa019002ae7585028df9,
0x65444d99a86e1f899b8a5c2d860915dd051f9d215aa13d0fb0c43a864b697c1039600a96595c65b,
0x91c8913614108467c644384190002f1081c06683320298102a7b9f96e00f4d80f001e9119f17d43b,
0x224190003308e025d5731d47a3d1376c5d08842800012158383d0fb1c8b66561097dcb041fd5c588,
0x9259597c10622a5136145cce11ca32048006e12e8f02815838064f43ec72391958422e72dd35c644,
0xa637065ee130a37c53b0482c0cc238a5835d57338e141e87c02d37a05cb6c6a203c00048563d0fb,
0x125f182dc27d5d29fc0f001bb66e0982e9203d9c8ee1c0c4960f03a88224862195dd051fa9f28a00,
0x1240f000960f2185e9b328a007d4291323793df911a02738120000f83d3352a285a5b87b9417e04c,
0xdde78de87b004665a96dc050181fac97280ea4901be03c0da99c06721c04a0ba4dbb83e288e5ee,
0x4c12426811a004823814ff28e4508c006ee0f8a0230020518cae51c19001be40e050480000402,
0x872939783106e7604dfa86a2d0541b0012e51c903726d96cae6b07f7c8280019d66a2389a7006419,
0x18dcd872930c5fc04dfa86a2d0542d001825dc93a401b0720e082188682d8901e06c000a063734fd,
0x1e2198b4c10a18e056180bdcc395fc870310540056152310df33e720bc006cc1556293730e505400,
0x67878528150012e51cf81e2197f0c12d41197c1b002a4900195059b6781b5bea6aa42d4b9471d0f8,
0xa2c2b06c008e4bb678fd8b25e08a190501b002050de02811d677607056c7a021ca4c3106dcd0b5fc,
0x4b9478eec72f8f886415001cd7f01bb1e405a59a66ea86783986a2f8b014039af72a90920d624e5b,
0x7a60e3081b000156edb84cc15001df0543f6810080204821ce57e1c89979a4c31891e98384206d3b,
0x2716e4c9429c9ae2d99da154ba1ce202c0030e1a3041d8828d7d822002008103773e084ed5f67693,
0x5c4842029802c004c9ae2da8f52d2303000860976397c37cddafa6d53abc02c0c6b1c95b09a2a695,
0x90b58b6298893102e405bea6aa45b4d54e02c00ad47eade800f61cae46d02c0c1a0f04dd4514cb4,
0x4c9aea3d2352e3f66024001cc7254c07400902a66cdf27d4c60300004c1d882247f1f60468d97a5f,
0xad47eade800f61cae46d0c6207da8d1e0953e1fc5f2be4c411af19e97c241a0f0a7537514b402c00,
0x5ddb386097088007c9f51144e030007a60e1080bb1d825dc97861b37c9f53180b0002202e198680c,
0x759dd81c0ba4ce5a02a49000c0896fa9aa96ce1873097639f737d554e26d33e272ba200c40b00182,
0x1f5df02dcd0303f68200396937a60e01c0b002050de0475a7981d9d0b5416780c0001b682050de02,
0xa7814000a01920e509453c00c0000100803779e37a1ec011996a5b70140607c0f82c237b9f9055be,
0xad47e0f57c2240c0528d4b0be1e1ca2d69e7f02c041bc97c15001cd7f0780514a67a2c03a5f2ecb9,
0x4b9b87b8260a87b8253b01e3bb1de91481b001df0fe0857e1c0c4960f03a88224862195ddf65be40,
0xc4960ea24865fc5f0141e089af8a01900c8394aaf14201e7e0a9b57196b17d5091d982665403000,
0x3000032c8845bb679b0825eba78522821c89c2a39590890545aa5e0801e8680c001cd3961c9f218,
0xf6b90303f1ec5cb2211979b07a454a78e5870a003000031e92ee0ea0c077342a3961c9783c86016,
0x82442aa2928bdaf050006810040600810a212df10541b3f80cb1d776721c2580c0016f902b51fab7,
0x1c0083d417359d9e41b0004b0560f505cd66a2639416001bb67a0960c15001ce0b817aa5bb6799b,
0x469cd759dd922795de52608216cdaf8621aa7e2f0f21c89c180d4277263d9d8cf06a5e24a6c9a4a8,
0x97d82a78b901c00036c7a924005202810290581b6ed9e66c15826920b033131ba7b8420728301db8
]

private def ch_4_1 : List Nat := [
0x1c0001ddf8143718e028121c735d67741b0c43c0ea18866076784b7f02c7d58383813039b328020,
0x8143718e04871cd759dd0c43c0ea188667981d9d12dfc505f504d9e0882c60e0e30c0e2825fa78b9,
0x4dd45a25b968db17ed4b66016000933726d2c4a9a5813002793961c674314e5fc1e00e000076f9df,
0xa7810044006782c60e09839ca074f5280728d29e04d7c224162c4ad2a6969a8d6858d104c009b48c,
0x639f733d3803800870310f03a88224861f66ccc3a35765b2a6902b51fa5e0f41104d31505ca2dc2c,
0x67a8050419044006f8127b9df815d67760712df50880e09411a02a49016fa9aa96ce187303c25e27,
0x67419b1c4283a792d4c17a4a097e9e0400e001b87b84c08e090544283e2804c0077e05729d60b207,
0x2c0c01c0e0ddbe036c79001401c0080a040392e51c1377e050461c729d60ea190b2076784b50645,
0xb1d776721c2580d0000db1e400b817678428a40c0000100803779e37a1ec011996a5b70140607c0f,
0x44000b22972442045c272a55844883b543044005424770c9962811002406721ca983c861b303800,
0x9742ca481004000870312583c892185f1b3226be5dabc9f9b57041167933915617084226e556450c,
0x120419c410679b08a69202408001f602a14020489c410679b08a6920240a0020f4ce456e1ad72809,
0x800425fa29678090000c682002880d03ab51fab70f6b9044e5020425fa29678080000a8804385008,
0xdde78de87b004665a96dc050181f03c0b01def7e44c08df1825f50a87b025be0200800205821a0,
0x7b004665a96dc050181f03c0b01df9130237c6090220281183109a0678124c60f915d20040000402,
0x40200dde78de8
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 560 74 0x6800000000017ff000000006daff600000000000000000000000000000000000000000000000000000000000000100002000000000000000100000000000000002000000101c001488100818016200000000000000000000000000000000800000108000000002000008000002000100800000000800100011300000100080800001103100d00220c420002022900000000000000000000000000000000208000000000000000080880000000002008000880200000980228018400010400030000080090c0040042018000090000880409c008814488c008000c00c98014002c0094000000000000000000010e2e3ca00000000000000010420000000000000011480800000000040400cb444000000002002006251200041001838b809a70101028a019c03380208e002e4ee6e02923804dd7ffb8004000004737331111000000000062422220000080000a09259069a012410440eeccdfc000100012c92c328b04900100105800908177777736e7a60000000000000000000000001000000000000000000000000000008200240200800010000001008000000000e58408000400200001203030c300040190514453011116741a922880be8100301220199b99b9b88082a00a80111b9133331a9e8888803110001611202006301131113babab207323210373aba3af330fa30213210100765fdffdffffffffff7c5f
      ((0, Nat.shiftLeft 1 123) :: (0, Nat.shiftLeft 1 122) :: (0, Nat.shiftLeft 1 126) :: F_0) chunks_4 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 126 (fun hT_126_0 => (split_var 130 (fun hT_130_0 => checkRef_sound leaf_0_ok a hT_130_0) (fun hF_130_1 => checkRef_sound leaf_1_ok a hF_130_1) hT_126_0)) (fun hF_126_2 => (split_var 122 (fun hT_122_2 => checkRef_sound leaf_2_ok a hT_122_2) (fun hF_122_3 => (split_var 123 (fun hT_123_3 => checkRef_sound leaf_3_ok a hT_123_3) (fun hF_123_4 => checkRef_sound leaf_4_ok a hF_123_4) hF_122_3)) hF_126_2)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
