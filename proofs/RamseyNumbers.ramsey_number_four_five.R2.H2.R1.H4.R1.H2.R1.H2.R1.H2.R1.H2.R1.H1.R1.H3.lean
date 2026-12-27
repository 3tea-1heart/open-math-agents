import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 67, 37, 28), [(127, true), (123, false), (129, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x881deb9800b96e66e601705f76497d5eeae67db54e6e70022f00d80b9800785cf7fae5002d46bee4,
0x85a1a3cc93822e70ca02815c180d926018b502cf591d6b4ed2b9c00b99e479e167d5926018b50164,
0x7e5925f525ab97cb9c007ddf9721f9002e6b9ee87ddf9722e7001925f57bab99f6d539ba000791e7,
0xb3d64b42d2b4eea001be7fe07289b93cee9001d72de02ba0000c02a8142a000dcb9d03419e78b1b5,
0x19f6d4ee411372957e2a2a8bb8006c9a94114c6cda761e11bb4003f508366ec0014a53c42bac00,
0xb814b5355c340d0001c683a106ad4cad9a56a2b15c80e051cdaa2700a8e48207043dcd0012abb2ef,
0x829d582800842b22d6e0001073e1e855dde6321c570007ee137294c001a3896288aeed528005294c,
0x7078a08bc0006a1b1ada0a0020382a0300226a8449bb4007de0a0c9ff6fa0979ee581a0a00202,
0x86032821cf63ddd85e19788380e43062d5759a88aa189616280a40e99659ac42407e101ec0f98a59,
0x53e629081a6f4418d0ec6eaf20022fbc5e7b96e639ae6002189bd8f85c38bc40041a2c79dd580a04,
0x856f28616663e1778a080e09f0ca058e9c3b98001d47285e1a0958f5918999663238260e8360b5ff,
0x5bde8795c2a3ef40017b5f125bcc006016913ee669d054222d695ca71a0e841ab052b6ac44961c7c,
0x8618f85e190e03962e88886f40ae08788298056c742f5002a0aa0300aa057fa088d5d00d2120d56c,
0x43ef07266d0e1cd9c22d69ce4001056b9a75319d43ef0726709b438bdc00615808a2f6001068b1e7,
0x1f780df57d1e77dc004115c6cd9d4154c6b9cd002ae67cee4120a5a57261628bdda5ac40eaa0e4,
0x7cdf6b89f700df9721f4802090ca02815d57060600c0079e06785c1822050c9f4000037d5f479c03,
0x559e863e1962cea706050ca0895de2794e77dc004162d6ae0e719f5002deb7cd034000b52d67d000,
0x7a040820f478a03001e41d0768598bba9bb1463380000b2acb7e400b91b0341b0001ae7d5f500166,
0xb52ca7e6cd6014472d938b5fb6ba09002e46c8d04115cb5d4a7d1b367d7eaf94a0021a961e481800,
0xac4ae632198704208642b7c00bac5089ad60018664219ac58c134fc3add6811d0b2c0057edd96000,
0xb7c0061c7c832600e9ff0901b98ae4001d7b6a02812db0c9ff741d196055460ecb2c4d7510048cf8,
0x6ada583a127a6df53d5177e1c718b3809db3e51c60ee489ab13146285c389768909266988347fc0d,
0x60c620da739c400b29f9686cda9180b92f8001a469520bdc0067db5476e4001f454d62b61ae41508,
0x7a5589b1df870360925dbe40049d0869a2b7a580be158511a477e1c72d0076e7161a264703885e1a,
0xbe144b91a472d93475006197e89ab06daf9371063747b8343985c2509a60be40042a23609ef3f673,
0x3ecda421ae8343986a6e79a71002716b9a2be50467da4abd7bbcd44371216197ea8e71001a68ad80,
0x2288ad86615a64012149d9f5eda2abef90027148cf9405865fa268a1a0a8d8069144475cb64cd6,
0x87cc718958bf000719c3816aa2defb001ae7ee0f531a071a10aa8b5be8005f57e486710027182609,
0x83848bf0c35c8b93c6fd5698c64219be800759d0812fd001fdbf18b85a197902588a5d0e2fc00218,
0x63e1e002fa49d054222d6b5a6685a0a92b0691b84750036986898fb4a506359e8470ecbee0f851ab,
0xa8da447504359a686e1d464da1ed084adae7a20f71aaa8798c569d68083085c2508660be8008661e,
0x7b221561e6bf00048cf940586682a36911d35a1b879db561e631e21bec00be9238a8f940586899a0,
0xbf2fe7f4f7bb1e97c55877dec88209000dc421e9375583eddf8718b882fe001068b1f179cfd861ef,
0x7e592b36f960271beaa361985486f90019f68120be800342d4b29f964acdbe5805119382671beafb,
0x9c52161a26a8c380959f9750469afe0021987d8b87c0086a22792fc001c670e05ac8b7bec00b52ca,
0xca139723b04dbecf1832fd0e21756990c00007f61bbf21fbfafe001805ee28a898667d00bfc00,
0x631db4ad4f7a0c856ad0c00003f5e936929419e830cdcc0154545ab849d780a040c9ff744553b300,
0x4a4d67a11cbed51322d05698c64219c000013afb3b2fb001ae551fbb81c6c0400c00d687519878dd,
0x67d1d41100481adc00f935a1d4661e3698c4ade8569d6bf6023c4327fc46bf800c03014222d368fb,
0x6b6dab6d53b2e58b2c00589546b5c6839046aaff002ca7e6cdb3aff51271656fe616268a2b1a8c0e,
0xe25dc0c0057d4f64217b6830809d6c08002ce02759d757700001ad69adfb7c008aaff6b9f549d51,
0x62d8c8815f23b070017879de48598b632205dc8ec18007bf04859db6315fc1400799e45e30400025,
0x75a022304b983090008e7795fc20007f61b87efcc0e26618f8c14fd7a7067c7078708e7795fc1c00,
0xf848580b36cc6d50e723098658b6314e57dd6809df0c8b77fe246f9f191f0a003088718c5395f,
0x57ddbc080085e190e18b97427092557230b6311c7bddb89302c08005395f75a0276c4b4726260f0b,
0x75a0277c322ddff891be79e47c2800c2309870f84719076d5fc2000c2986898c4c0b08c25908711c,
0x7fc46c08007a700c09745e1b5439c8c221962f0a630f84718676eb153c4e75e043c9d15d0005395f,
0x57dd6bf60276e1987032085ff150ebc1623891c85d00077a1c76d8c53cf8b698675afd80ab13ac32,
0x898240e70b5d000c094e57dd6bf60276e1987032085ff890546f8eb74e4f915dd914005d0fdc094e,
0x542598a5d0db05003075d10a722453f51c7a700c22178658c5395f75a0277c320b8bb12e3c98187,
0x8c5457a445f489bb518099ca8355e001233e50161a26c0affc02b13114e57e0d75a0276e1686584,
0x5395f75a0277c320b84b2ee608f02461e26c2c39c1c003f7025395f75afd809db8661c0c9ff6458f,
0x57574002f7b7d0441d277a1ae69e2b589546aa0e84a9ec1574579e9c030885e19c1f026311c57800,
0xda1a0e15e00217a00386f233a0000485476630a001855f6cdb3308001de6321cc000012e02759d7,
0x5d3005395f961d680adb0c82e04dff068548e1876293f979ca76f0ac22a1a002599682099bca4233,
0xa86a8a017b63e793ed566d5e7b09740015e68e258a22b6a586699a758954400f841daa83a1260e64,
0x68e258a22b728ac6a58669e0b589003e18a6aa0e849a460d99a782e06a6404d743dd2e6617400308,
0x41da38ada69e40075a020c9ff5d1db87023911da3d5ae69e2b589a36b6f741305839aa5d0003e50c,
0x461997284e836b109aa1c221b429c891574001a3896288ada96198769d62402386aa1206a380012b,
0x838b3c1d990027975afd5d2020c9ff8e2f7b7d273f5046b9db8661c58991164236aa1291054768eb,
0x68e2b2ee02699d641d4e0019968e286187c3e26460d99002df49d1c411076b9a7c261775a02589aa,
0x5d1a3bdedf41f00c091c538008a22b619a63e107c01740014e57e58b6d515d1e977e1c76d993e50c,
0x741ba9111817846003003e04661ab111800576da5740075afd808eb0c9ff118460015e652cdb314e,
0x41cfc6b5d36321987153589906b9f5401234162d5448e6ae0e849bdb58ae90e42069c0086058d01d,
0x532ff5780012cb317309872175326061e260903998918001ad69a2b589a37d4ae0017468ef71192b,
0x8ce900e21a0d846001f549d6269daa83a12150eb60d5e46123406cb4600046191864fd63518001fb,
0xc9ff461a3896286a5865895e3e1aa83a126298760c2e068549793f635ca2ee30a0025a0a656f026,
0x2c8007d62d545bdb6e586265c0d1ff06a34741ba450ae0014e1195f962db544ae41107691d6bf602,
0x2c8f4741fe8060481de2709d706d4f545df871c676e973e47c99183a528f0d81b001d6bf6023b8b2,
0x86d829907c3e54735846001f4b5ed86c15d11981896288ada8699a754d626a508415ab83a122b9e9,
0x321e253ddf871db4312f72983832643854010e34026a267d0f6fe9ba54382b800415a5a899f4ddb5,
0x9904b38602501d753d6e77e1c795e2821db9850c0d09613a9f43d3d1e99fabcb2002d0741fe81207,
0x3d1e91187c6a4ae550ae001836092d2c80051d952b8b24bd2d60a6412e0275d4f77ddb870ae00183,
0x1e8bf5de5695d0021c62e20861e754c0067da4a894e001e912e02759d75b918001081191400141,
0xb39856a186699a72ca64451a95514e4dd3a3b9a5a89b586dfd54d5d504ae1f147654d67ed0c728ae,
0x18a97034a7d5f5217a578c357800655965915f001484b87a62d0e6d43c8615e002cd606258a22b,
0x8d4a36853a5794f9e0459916265196655824b999001695906465800614c35a594001485013936962,
0x3c419789fe8cdba26e3a8e00012c45809f4001fb8e9c36f000431ca138bb2b2027f2a80482a822a9,
0x531ca71a1085412aa057970341a1ff8dc1a664007d2649d58411c417ed4c729c66f610b00126de42,
0x18d7ed4c729c68421504aa815e5c0d2080a60512c5c97e450018c55de5868380e5998e14f635fb,
0x189642179725f0e0390d2088e029814239e5855a5661d6800025862e1f955b69e40086d0a6da58,
0x1c9b53fe82001453dd98514009154f7d264611fb531ca71a10b021504aa8a015778a080c43b8e280,
0x1140b53d7617d8a972946415778a080d15ea7e35019450021f906556fa940016959156625909721f,
0xaa64417e780e806a7d5e0019939e80431ca138bb2b2027f2a804aa96853a589945158ba098265664,
0xa554fb2d8462a5e514007ee1570c3a8ea3526ecb001f48e2640e98485695001ca138ac28ea80481d,
0x86ed8001849925e7d18a53ecc0017eadeae67d4585a19871900942655de539de2820328155e43110,
0x729c6841a54fc12a8ab267ed86157d63eb7b0164099b7626759704b8142b82029b7c0051d376d4d6,
0x6953f04aa267ed86157d5a6b7b02456dd4f7d2649d4471043985e4263c4fbaaff00219872cc7ed4c,
0x3dde488dfd37db641a9f318df0018c6657d51d95661643dd8bc0800ab99967d99001fb531ca71a10,
0x53c877fca30c678b1c00842c7711980017e64157794fc39d7c78a085795e0012f51de5655985a566,
0x68412aa4df002aeaf97c5ed2940de736a2c6ed9804ac76285f97a44041d915a4250c086e634b1c00,
0x80a058c0255792f7955737cdf001ad6a107b1c0037d855f59463d6959aea13ec767d004e17c58aa8,
0xb319055de53f0e75f1e27f945740df0015e5f2dfb30004019fa8aaa5ee7157800b310c7284e2ecac,
0x1b6333c6b21aa500017caa145664e7741fe7882a85d576414500216864df7ed4c729c6841a543012,
0x6159427acf5910362e216d6beac1b695cea7dc04102619718a53df421c8281e7c6e6d09416f021c2,
0x514005f9453f18c665575ede5869290e2503dcff62d6460a641115979c9a88dfd8d5c80aa2451400,
0x86900c29299c59f6149eac2cf5918b885b695cea7dc049718a53df421e079f1b9b416f71610ac812,
0x664e7a0000bfd5e5f2df0018d6114f991f4b3000431ca2ecac80a057f2305152f6330255d7c5ede5,
0x6961504ab2b7d7eadec0aa99fa00fc6319955de5868380e63853c57970041a1ff8dc1a37c005f280,
0x840125157e5f55e5f2a267ed851400aeeaa5f17b67d444a51d36945001a937d45b31fb531ca71a10,
0x9e62317d4f7d2646096959a0079d06b7c00842aa04a800015387e2e61599002c737d053e62d695c6,
0x64217add99b92beac1a56da9ea01c67f2cc432df6b5aa412df002ff3fedfb7c006156959875bfc00,
0x687052b10cb02cc9e6150782799707002a8aa412c14006b5a8571045f99fabb020017c5ecf89c519,
0xc217e4becc7ed4c71a10ac812c2000ade45aa02585d0c0aa081c708000f85f99085eb7abaff67d04,
0xb3586614b29904b809d6569745f0ae5d00055ddec021cb7f02c1d899726597c4b7d20253dd65b868,
0x7a15777b00c1e450027c3f1b7630f155de578a1a82039a557400174b1cdf699075f0ae37c007a308,
0x794fcc1c006cd9fafa95002af67d005fab7c14ac432c0916168659055de8794fc914009154f7d174,
0x90e356fde23c6380019b8e1fb5314f729c68421504ab215e5c1a0347fe3706a38002168659055de8,
0x3f129631577961a0e0398e10c728bb2b202815fc940f762d6460a647d04402d4f5ad59629d326a68,
0x29a01815ba0c9ff8dc1a8e00037db06c94a6b5a19157b9c6b7a5500477078e1e855ddec02df37c00,
0xaf557685e23d3090025c97c348205c81429c200053eeb6f6428d0416e8ec940000680a0224391400,
0x815ba0c86f1720887237c29e855d8c6251c578dec2800c255e3f17e632ed55c38869e5c28005f189,
0x816450015e3f1077961a27c9d8df0d001895797e64217bb49f0e237c30001084190b0b000ec70e01,
0xc2d4f76ddf87250001fc845ca71a0e841a5ac9ab0421591650c2057c2b0bc31577a30dc26080cacb,
0xa64a16dd62a7d94c2188591821f90ac20003fcf76d49888b080020c8ddc68400a020109080800047,
0xc20000e217868620d9e539de2820310ea1071b0813a9f9618563d64c200062d8259309000ec7b936,
0x6853a03c00696a267f08c200075e02810bb744ecc280053ddf8725f62408c2708a857e5f53786db5,
0x4d400abd7b9c4f73eeb03749e4d6216d9350017cc210515db2acaa85f50a86dc89680f042a2aa59f,
0x6870883008729054d457ac80f00038276a14027167d7babf08000ec4d59f4009d830088edc38142e,
0x8091c3e0575f99085eb2bb42e2cc388ec0f002c74d557c240f03c006258c3f1350000f3f1077961a,
0x741feaa02ac30007a1f27596e9140061c491f264915e99430a53ddf8725f03de87c9575b989631d6,
0xc3800631354be5c9957e64034092aea7e8e67e794e9626530d00157631ed3f12f39d6e5f17e64217,
0xc3e0c6295f97e655217a5d80b09196c3864a3985a50255d8000183aa7f0f0025c9943465a9f61658,
0x279850116d5908662e57c34005f1b25db05abd7e5f59f4ddb57f61b54d76001a13d1e27fa087430d,
0x5ed296652e6509ea596db9086ac257011990018b66564b9185ac279664004019fabd7b9c529486b0,
0x57d6f8306d0e83884900a39c51a817a6e366cc17003088318a57e5c97e6502c24a38259070d5faa8,
0x631e5869a1664120aa107fa08aa57b4a417c266101034a7c17000f76149eb3e21959b97056d922d0,
0xadd7b4a51d36926489941b4003e50c6a5ca138bb2b202814df75de953ddf17e1c916c7c31763f107,
0x37edfaec6d002c741da11b61cc1ddf4014567db3afc6d001dbb31fc8454571a0e6cdab400df5fabd,
0x60a555a6ea14d76001fc845c6839ab37edfaed5f0006d7a157c01de870f876ecc5f9fc845c6839ab,
0x57dd780a040c8bb0c1ff821d1442a10ccb383a80ac9ab67c1e8fd046b6ff5d90a86e5a7215f0018b,
0xc110909a52cd5e5faa1665855a47513e485780042a1b969c8664007a157c01de870f897d7e64217,
0x49740006db314f7d26411c41c255e809d77f211515ca71a0e841b36ac124017ea86c05d15e000bb,
0x7fea106a336f60c9e025a057762d88704f7578005917765577001855a5641d588886e470400ad2b5,
0x6a5f048d770018c55de58695e551516a505695ab83a12a799f4017e275747a5db75df0808320c02e,
0x6a5544fc0057b074019fabd7b9c6b05dc6d53df49f1b74fe955153f001d77c2024fcbb4fc0055174,
0x51400b1cfc41da14fcd06bd6a6a50548efa6ad7eabeac5ed29510da3fd036513f002d7b553f3e417,
0x5dc00341af5796a515a93e545001adc09276795e0016a6a50549efa6ada1abeac5eeff465443fcd6,
0x9e28109dc13dd0a86d886f9c891d59891e75d00062d9a87e555e1be72247891e7704003e4176a554,
0x57c6d00151551a9415ab6960e84a9e67d04685747a5d776df2808320b8307fea106aff0e2336f60c,
0x4653f0013f7a157c01de870f85f99085d45b5ed55dc6d551746a5b16b5271b4001b6cc53df499047,
0x62dcb8615f001ae69cd05a9af514001b5ae69cd06bd6a6b6c7c095cbcde86797bc1d573e544630d9,
0x74034b6a5cb7135b75655d00055d68631e931d2d8b58b72e185d0007a1575a30077a1c7a4c74b62d,
0x789575a1897a4c7979f58516604012609995d0007fa0874034b6a5cb7189b7565704005d1e27fa08,
0x5a1e931e2d599cb6021b3fcd6704008962b6a16a6a5016ada084aafab9a15f97d51d9357cf45d1c1,
0x83a12abeae6857e5f54764d5f3d1c1789fe821d00c8340ea05b6a3526e3aa25c35c2f01a90f8d800,
0x96800405a0abeaeaada15f97d6ad475a95f705aa3d1e28210f1e603a7d5f001a85a9a9404f96ada0,
0x6b58c0e56a596661867c001e27fa0874032816da29570298ac3c9a0abeaec3d7e5f63551c9b64e3a,
0x6158086cff35a96001756158051cf73fd7e642ae87db5a5400681abaae8e001e8968e73d1e585a1a,
0x6d5fd8603c79e35455e1b300055d68a55e964e0f8468eafc0057e7c55d687a69564cc7845fc599cb,
0x968e73d1e585a1a6b5a1630385aaaf594d4615755a5643392e002cc62cf74292e350d400164600ff,
0x6316533985600f74a6e462dfd861e75d0005d569590ce338005f1748da29a800ea58f9430acafde8,
0x3f1e8706ff7040067aa05d1575a2bfa54c72b1664418068271aba96001e841cfc6b5a1796165aaaf,
0x3fdc100229a59013e52349efa5fb076b6ae5a97b511c155d657a0613f2667961a0e6960019063217,
0xa58004b9c18962b1b5c1002965796a6a5013e523be9ab5fb07abaac5ed4470557595e833929614da,
0x5204a892bf97a64630118092d02efc81a4b6facc0001060999afc0031dcb88a22001e83f1e563216,
0x56670024438cedf002258ae5c6a16a6a5058b5f5681ab83a12abeaea88347fda15f57f8501288975,
0x9102808c5e80a054f4a570ac99d6fc7900b925d26fa43924006318b42cab726c99ca7d7903604602,
0x681ab26e0e84a22abe9e5d5a1601483dcff608485e649c01de8710b995c909272924003d1d9b7e1c,
0x8a6a00966509a660da630ae080a6051bec9414ef24ac9001a0a3aae83d7fb24006a16a6a5058b5f5,
0x1855f575ab99f6813a415ad5a9696a629396cc001687a49f85e1a642ccb264961575598c792400,
0x789fe821d00ca05b68a55c0ac298f2682cbabde9c3e3ac2000a38c5846667a558189df86665092df,
0x6a90f1e603a7edf0017f64eae5d59f681804e9463ddad6d56a7f61fbf06227d58c3000b7d6a6b4f4,
0xeada98e3509c9b91289631c642d70bc249002258a6a003b0cb7f085a9056b5a03d2aeaade28217e,
0x3fc485e5c97150f71400706497a2ccb7da85a9a9415a06ae0e84aafab9a15f8f4789d97fa0874034,
0x5f57f715e83d1e27fa08740340eada8d66326c270963706819905c5001687a49f7f1f59b6225d580,
0x39c2478a0898c2b714007a49f85e1ab26c9001e8b7e22001a85a9a9415a06ae0e84aafaba9e6857e,
0x926598dde0ae0839c9296968b2400716a003ac9561687a2225f6ae68105c219185e190e03963266,
0x57dc5001687a4c7845fc59a8e72d8083e1b3fdca3590cb7c0067da04e1053bd9085e190e03963266,
0x7a4928466362a49000f957d5f00189926268a1c58daa003ac9abeae6857e5f54764edf7a0f4968f9,
0x6b5a10e0395aaaf35266a38ce67d7dbd8243bcf1a98406de086e2759260c9b193c25463ec7b4b800,
0x821e20a6053c45c6dd799d4488407b1290619c004ba268a236a800eac55f9f25a430e73d1e585a1a,
0x925d19d93374e58328b72c67001466d46762a3b8303c6e2184f18b6dcfb9d47b19c00996630ac67,
0x16a3386285d800e0f78321f72d5f0017db32aea9ab167da04e9ad5a8c53386285e19999800e09f,
0x77e1c8d96a57cce189803dcff87d8b6d655abdc8685793d0a5815e28203257c006b53a67daaaae36,
0xa800e9250519e22c301e15d5f19c006828eabeaeaad6a6857e6a8f443de2820401e69f92400845e9,
0x57c00368dd3fd2e0017c71557596dd7a12e19da85a9a9415a0abda13d1e27f9d0b6adc19c0089629,
0xa318c55d65b7574a99b73c5e27f9d0b6adc714006797b415444b929714007a1575a30027e173e190,
0xa828c03aa66dcf1789fe742dab72220015f41cfc6b5a15a9c5abefa67da989629402a03157ec1c0e,
0x41cfc6b5a16316aabf07a399f4e25a001e8a59073f165b75ad685e58696aabc3933afa67d806a671,
0x3a5ac01de870f85f99085eaea983967da099a1109193995755181e601b59e51962e208609e9f000,
0x8861862c67001575a18c7a4c74662d62dcb8628c0022255d687a67c5796a6a527be9a1abe7c002a0,
0x8a5748897400067715c189a289f19e5ed0548cf951307a31e8a58fc4a5657961a369db3fe2d279cb,
0x5f99085eae0e5a099a3644024995c16e2a6a56ff72e1f86dc50020ba158a704007a1076b56a6a625,
0xb91cb601758880087e1b87c00c09a95a9c50017455dc5579a95a95e002258a6a09680ec01de870f8,
0x99a350ca02815048d824758a6996da5c1c188a1fbfea66e13c2e63d64d75519800f1198618b88800,
0x6dd7400174579575a22241cfc6858cabf0767d0057800c01de870f85f99085eae0e0392520867da0,
0xe094822630ae5a00217864380e494822660ac2498e3d0010f6de6d9d439888008661c6402643e75,
0x966596a1a099e5998e70d9e2822630ae3d001575a1898f4259942699a5a8683698c2b24a089f000,
0x6fc859d63764d46525b51ee1fac6cca3000b6adca14006263d5606285e190e58c999321863d0023d,
0x7fa08740f1102a6b321f3fdb518800a302b98c1e62a0b8dc199041a2169f4f1b84f0007fe08788f1,
0x2b24a084f0009f1e8925418d9a15aaaf67e3d596dd3386285e19600380e66609285b6d3c2503d,
0xe666184d4616b1a99b86de0b9d593519491ec61001e2741fea30003dcff62db5861fd31de75263d,
0xabd9f4e17e1858964217864380e58c998e7091e2822630ac6100165b74cea168c39cf17961686838,
0x185575a1894f0ce0966598c260e21a998361840085e190e03998e66090ce001e8925418d9106856a,
0x4c8338f9935d546a5549601b5a9a3d6e09e89e187998b8846200067420f5679c589629a800e57862,
0x67da041138624c49966609067001075f189abea067da003901441385f99085e19338396302b4f208,
0x3100018b026a2c76797bbcf0051119bb062002258a462c01de87067abd9e5f17bbcd44466ec18800,
0x83ea664e9518800c01de87067abd9e5f17bbccf95111936467003026a2c76797bbcf003e544464d9,
0xabea0295a05c101440ac1880055d68189e989cc48962919d075f2afa819f6800e405104e0ac6e17e,
0x43e9f2ac545c0a3001e2a3208b6832814a55c0ac298f219c00189e8b1cf441de2a32085f2da0ca05,
0x885e63500085e1a640257989943e2798cab6e02b7fe9f700545c0c4001e927ca385dff89d90701b8,
0x8661c9102508e0598c298202b19c00092630ae080ce3e64d7551949601b58f58527aa6861b862e27,
0x3100085a19872442642508e0598c298202b28c0019d575a27c765893c8ac28ce8310380e43d998d4,
0x2650f98cab0ae0878829805d0b69705317f64d756023d616a69b5b728c000e0390f6660925a3c8d4,
0x82029806057406fb69701e4003f4a328c0078a080acce6410f1e603a7c79000a33121786990095e6,
0xabea067da0038671e5575968cb768519c00765891e56828c9f85e1a6402543e652ac269983698c2b,
0x8a4677a157c01de87079995894119fabd9e5eef347144464d919c000942485e660e479000f441d7c,
0x36462002d4b29f9b5592b5ed9185ae6896a6b46219f026a2c76797bbcd5f510fd370d93dc6100225,
0x685b5439b62fa9f03aa8aa4b528c0046544668d983503728d63c9ba70e0119c006b7025eef346544,
0x188a34654419d8b668d97d1069892e375825321f59aea7c6e988c620017b602ae5a56667c754121f,
0x61e1f8fdb52f90e3100046544474d628c00a92a3a018771a0c19c006b9a78ad54975a30911c2294f,
0x28c005506767ca35eebd76d4f75ee880a04aa0322ee0874433312288ac0f310006000e5a566ac475,
0x4709f695ad684c46ae0e84a9e67ca35eebd76d4f75dd4b5a0290c300b81aaa2336f60c61e28ac40e,
0x3e0d3d5c3806056e8327fe082516e8defd0680c3ae9f6dc859e9040219f8eeaa0b80c0010841527,
0x2516e8defd068eba7db79e67208a100202e8ec62000f85f99085c380e46228da36a6288ad5461c49,
0x28c00ac6a561e7983022841c62140068da98a22b97d5461c4903eff834f570e01815ba0c8157fe08,
0xac449bfc7c6661f9e66262db5a7d82954ff5a4be31000abaa2a9d7d03885214002cdc680a2d75e45,
0x9897e5f5764b4d4000a38401f088853104e0522b03ab20c02a80a05758a95b8ec8e8456126231000,
0x84a9e09e414f0d4ac6ff87db53fd0e600be5a462000d4038d40022897c7c4f000acdd780830056a8,
0xae57e5f4274b6415d8d4002b1bfe1f6d4ff439806d969a7cbe31000189084149f694c4551516ac50,
0x87db5578000c0a981536001a53104e03ae02cdc680a057596e211f475e62c05843b136a64a96dea8,
0x418dc30d7a5d4003749e5e17500169598755a00087db56d90e594001380e3caa84d95f0017e5f537,
0x69427aea55461c898972609767fd661e1760019f3515e595b557e9f3fd0e600be5a4d40016860175,
0x1380ea9d182ce027596e75c84ae646a502735000ae8f24626260acfbaad15b9d77460446000a969f,
0x6dd18ae8f27460170d75001a571aa5b800e4600027d7587cd4abaaf5f9a142d2d9c1c962db7b4d76,
0x6b9a78ad5468cd43f48a53e84729755d8f2695c6312e003862001ba70e015d800abaaf5f9a142e70,
0x552a728dc67a5fc5d4000c02a27e027fa0875c3a8b63a6e8d40000c5f1a8626650942485c380e462,
0x5d5ae2315453dc5ae9d780a042edd13c93c001a5462a57ec0e75e02a9cb371400415a5a7aa56ac0e,
0x75d75808f22ee270016e916026fdff0c9f1001d7746045d4006410b3e17c6a1899953c091a3a35b7,
0x6a9bfa968d9e425758006b9a78ad54981a3bb4245f90b3e17c6a28d6de27461c57edf17c400ae9f1,
0xad8ec76e3d0007c036b18d800238259962700300778a375afd872108090b996a73b8220c9ff0900e,
0x9958c0910ba35bf2140085e190160c71aa72142998c850022785e19014396310b6fe75a5f02729c3,
0x4b9a1a8d29a90a3a0085002aeabd7e5f5a149d89758f4741fe8060481e368f6268a587c088523a1c,
0x7a6178b5901648e871c6632b242cf80397c626a5ada27995b7c0824a34850016e2157c5ed2751271,
0xa8d29a9187a00a3719e97ee3d002258a22ba880f6997c49dd600085606fe49da6be085001572149f,
0x61c7c8553c925b64f6236de069d43b968007f6fc92400c01de8713c1893c0017c5ed27512714b9a1,
0xa9c0ea96586dd0b4f58c859b61ea447f540241e48627c0009f7a6178b6b6719ca6a2a703aa5ac658,
0x809d78b5c672aa78540e0a2a59d6586dd3d6d87a7f540791dd86285002270954f996837d02671a75,
0x2856310b4b68e6dea503aa72cdc6809fb75e9500275a367d609665a47730540a380085a1c91023,
0x5e11788de1a5400a56859f2176303942e756de85000b371a028b5d7a5c0089a9561e950014f21485,
0xa96b196187a55de8726508a790953c8a485000f476685c09aaad937589d7c2975808d61e8322ee08,
0x85b52ca1863dbe6a2604850001bb29f975a3dabaaf5f97d68527605576265a215f4a5e10a9c0e,
0x39caac6cb61e95001b08f6afa89a1605279680068e258a22ba887c67a6406eca03d7c619833e1d6,
0x4b8c25eac9003095916b989806e4ff949c430972b1c00729c33b2ab0022db2dcaa6400a5dd7a9e2d,
0xd9e53b12d2258b926c91de6260956289e488c77001409483e6e559b2400b2580559691dc77000ff,
0x85e1a89c367958942d2dbc18b926c95916bb1c442240061c7ca65e977e1c76eab83005c3e178684e,
0x13aa771a2d7a5df871db3b0a91588983235a259125a1f43d3d1a9c88916f6e5d539a5262c7700005,
0x53e891ddb343c40a940e13aa771a2d7b9df870ec76c77003026aaa043c0e102a5a24001de26ac40e,
0x53c8e9f00071a978b54f7b68e002a5ac5b71f28e9d67c85c399f0007a0f478a8c7fa080ca0281695
]

private def ch_0_1 : List Nat := [
0x1267c829ed7c94fc2a507c27d1dc009f300778e07ca1c9961509027a36790967c0027ca158c8661c,
0x8b5e5869e90e06719c00abaafa897e5f5a157077215576cd893b90f7668ea9c0ea96b1961b761c7c,
0x214007586719c00b501b1dc0096ad7b54778f57b5f1b39c500412eda8f07379a1124fcaa98c71957,
0x1f1f14f21727c62002291e5d60017b5f2f39c5074115cbb6a37a1b36ab0765157510f73fd8c3591c,
0xe2706ddc9a9518ae40e7ec27a9d97955c49d96f0d1ff6f8e000226a35876ddfb4613c0006289987,
0x8880085e460e294974277c400c01de8712d42e6562c2475b02189b3381f23b937bf53c0961787c9f,
0x53c0e139f4a9e7e888b3809c9ae4847c7030961a92665975c40983a0d9ff989bf6096f559be79223,
0x8727f094266125d98836888006312d62e22888007b54f7d1d780a7e2cdb7a9ea503a3d0018765eb1,
0x165d9f0006cd0f4de3d9680ec06228998788800a96b16dc7c9fa5a002a7c05c665d4f7d22285a19,
0x6310b6ddc55b9bf742079f0008661c9108e08e0253dd7a140071918842586dd0b4f58c6da4492422,
0x9c1d081dbfa54007a68575d8c53d6e42ddf89e1774207994396fc24a3e8e001871f27e9f1fb7a685,
0x988840018c4b58b7c7030961a92665974260e8367fe6260956ba9e46fa237c40053e2785c9f0156e,
0x85a19872270942653e7f975f46103698884002957d0849f9b7ae5f185a1987227094269fe5d61036,
0x720e000157624e03d1d9213026aaa043c0e96884002229f226ac40e13aa72cdc680a8e7ec8442d8c,
0xa1a552a5c83816f791b993222001e9a16766322776d2d87ceca198b2a4e07924c565b97c40088e24,
0x62c8c0921787c05382357903755a6260a22001f17eeb90ea5d8d42509e1926e1f632764b58d62cec,
0x625d98890b631e585a220020396896bc1180384e88a2661c7c12701715e9a154f631df76d2d99686,
0x62f09592559887f721405c8c69fc0085a19871e52390b53e03969d77144eae5878983a0965d9f000,
0x4b65d8d58bc2424094375916b98a1f6e444948890003a0ee5d0902509e1f9fcf7429802f9699fc00,
0x76cec2a456381d550252190890020396896bc1180384ea82a79feb97a5d753ddf76ceca185679489,
0x5bdd55027f0008942d0f4f5e586805c0e5d8d61f759b6722a50384ea9c6a9fd725beb96e5d753ddf,
0x77ddb980eca1824230567961f4b58bb1c560010b4f5e586805976350903798b093de1b601c838196,
0x211e83d1e2a31fe82032a2602816229f089899871f0499f9c29fe0396896461c50384e7ed4fa9de9,
0x48467001a5a79ab19da78aea468da1688566c2cd6058049671512a3371864845600085ab97e5f55c,
0x1b0b34892117d61628a8da3606f7460006197e8a2a368d81bdc89000b219e289907c2100060580,
0x6a622001ad889a3896288ada95155403d45001c541622001a515a9e551ab158006d144370dd419c5,
0x17dab97b5f1455710737b077a157631de6421788a258a47968c384165d69d450000c18aed41554,
0x7961a384380e65d98824378007a157631de6406285c790e25d47000bcd077a0de55d44630d9470de,
0x768e075540948641a8005ed7c484e10017eabab0bb57b5f258c1d8b379b45111c3f1296315759309,
0x1385fa7e55318970021aa1b030e02b25a1f97635a82a743d3dc08341a9c86d9725be9f6e44e3c8a9,
0x98249c3c446e44e948f27686a0021787c380e5b9976357582416e1025f02989c493172111da500f2,
0xc24f742980721965bd407546a000370ee120dc001a9e54b50b62f0980ef05916b600ff25c25c0e5d,
0x55de2a31fe8203280a0575d4f77e1c76eab1aa268a47c127029fa60708242321787c05382350de62,
0x908c85f0287c058d43725e267c44e17e9f955c85bd726e478930970007c12662381827915625c00,
0x808f22ed21001ed7b94f3c9d7808bb4700078a8c80ef07fa080c89680a0575d4f77ddb996aba19d6,
0x3d06a18800625ed632654b50b7588c85d8b0149739de818862001d925d6e9c1d06fe0725c0075d75,
0x51462896288ada74140f6a5541580068d056b9a7550de386aeabeba685e95712153ddf8706255de8,
0x81e340686a0017383cabbc1e9a9c11809d70256e915d0b41628d043188001deca7e592462d7b5456,
0xb48978b61404a24749cf90a523795823a1fa51cb179791780027c9b86a330b4de001e975d6e25c00,
0x6a5ab83a12044488080b0246a7405ebc1705e5725bccc17800569897665c978347fd8c0692d62ed3,
0x17e61a28ab98167a0937800384b219e258a22babaafa894e991a65fda2400ee43d374e9a81ec62,
0x9ed6eaae0174170002080ca05515e9561df871db9eeab51400a65f5514005f5858a2ae6059e82518,
0x7415a625d99725e0a6056306f4b55862c5c882d394ad26e46f002041a80972c007a55877e1c76f0a,
0x569897665c978341a208631580a6054b45c62e52882d36e6d217000515e25c22d7d5c672a15a9dcb,
0x9ccc15c0001715a7a5895616e97b0a76c5c002fd742d08116210c098d145001fc719caa9e1572dd0,
0x1bda95145c7a1e2bc2085883225a05972617952d5c1fcb2dca158007a55877c57872a776c4871972,
0x342d4b29f96bd92186cdb38de460e12c86717a258aeaeabea253a646997f689003b90f4dd3a6a07b,
0x2c8678962b64eafa894e991a6689003b90f4dd381ed451bda9171e282096985e54b52f3585c00056,
0x4855b77ddb8715b001b05393a1bc005f13fb3586614e117800342d4b29f96bc61b36ce3791851ce1,
0x7c400488f73fcd65c000896288aea217962001a3896288ada969c5eabea2685a51bed7b54df05de9,
0x7ac005ed7c9c6a35c185b36d7b5527686a4a01c6a5e2d53ddf76e1c7f00049d046cd270019063d64,
0xa5dd7842028123d050322edffa953e6f87a7f51373e220021c77d4f75deb8083208e08911e27655a,
0x3aa7a5d4f77ddb8722200258359ef439fd6da45001b37c1f23b90f4dd2d7b8d67addb62d4f592ea,
0x6a2a75a40ea9658931474f9b32f90f4de156dcc06119b9c9fc000d66690e854be9300088947916a5,
0xa9d6903aa59624c4f9b62fa1f926c8c0e22001fcabaaf5f97d6857049d80606d7b56228aab6719ca,
0x8a947916a503aa72ce0275d4f77ddb8722a001b37c1f23b90f4b63d7ad6462e2a0022aad9c6729a8,
0x685a28a97dabaa35ed7cbcd8541d04b35e86cd5c55d44c1d8c36519170005c17b602aeb357e57222,
0x4027cdf67eae1b8ae300ed43401b06c00b29921dc0017077b29f956d013e5a5a79ab589fc69ea4,
0x7a24839de556c0077ddb87192001f475dd480a640c8b382210041e204a42a844f5a217ba98f56c00,
0x69ecdb5ed503cdf17817c09696494f7d1d77515b80a642ce100401290aa113eea63e17866ff1d58b,
0x3100003814ac83085c20086608f4006c2cd616f68a181b92fe8a8001585c7f00068e258a22b6a585,
0x825a001e8788e79300085c30a8438975d607f02908c45a5947a1e213c753d0f1b42f12e56f721f7,
0x96b028a479c0e1a9825d0983699a7b0016996a5a0022f7a9e144dea0022fb11b58bc0065076a865d,
0x5d04fa7e4214c47952621cd740027b8661c63c23592ea55a447aa5a765ad3b9ea000c463eea559ea,
0x95e486fa7c0018f7c425591006258c994e777a7b002168661c63c2309964ba956911de764ee6b569,
0x7c425592ea43d006244fa0e65909bd099de11c2d9d6626dc35a7e3306a7f00075bfd569318b79621,
0x43e66a24358687524c9e94e746fa89000350da330d40006819a7e426dc479f689001699f2178698f,
0x410797895759989631d9a0e656f42377a8985c750e49327a744c5b562cf0ba9be7a80063df109aea,
0x63eeaa266008025a842000021a8642c0c2509a1a13e5d5a436c0a66a24007a812a85749fdadc08ee,
0xc8b37fe0883a108f6b1616cf0817c411006b7077c6175a4309f2a1080007a9a72c420864c408000,
0x61e0c02237aae05988180c9ff8227c060005ed7c411ad5a4c3419264b8c40019253df475d7575202,
0xac47c61e0c72aab806053b032820186b4ee741e27b96e060005a418060000384eaa0ec4d92e00049,
0x55af17b1b55b4ed6e5fe8064c0a6ab79686a240069cc4060180018f7c62759100625ea000380e52e,
0x3f0a30019c67544310007aa170e018975d6a257b5f0c4411c5060004bb02ac5695a194124758bea8,
0xbb54f77e1c06185bdab103afb28d7c4baa885c590600041100714c48303885e1a16590ac95728de5,
0x62258a22b615a703d3f3e5a86494f7d1d77529780a0e840327fe0805012a85749fc18000203e70a,
0x3827d6878a086f2050c93f0017b5f104402e46b7077c6175a5681d5e8558fc62de5884a3001e9,
0x11c00ba95679ee53cd74001a78b6bd71a10684143b9044e6b16d58703d3f85d8fbaae6419263693f,
0x686bd11d2eac5877edc672aab842013b05b6e94f11c002294f7d262610477ef0171a10038b5ac70b,
0xaa2a92d45b001fb8f97616c0056c187d6b6c096930d3f8ae2f5d18f85e190e0391d65dbc4246d539,
0x5b85b001ae69e2b68cfdadb025a4c38bd7463e170e0391d65dbc48a6d54f4e4ed684bd16d87ac40e,
0x16d083d5a3896286a44961ea87ecac29a0181576854328214f15e5c1a2380e2177c67b401e2741b2,
0x8060571976840328201478d3f9ee170e1681d63893156a7de562e2195db667400789d07b96e4fc00,
0x6d5393b5a12f63861eb103aa8aa4b59fc008fa0d5da38001083d5a3896288af02125875a6a882ca6,
0x76d4f9fe178698f7c42559100975890da6509a66c096930e2f5d05b000380e65d75b025a4c31d66f,
0x421a38962897302651695d0728bac26d4470025d0da66c096930e2f5d19d0005b675ae69e2b68cfd,
0xaa9c682da78aea468da1214470019f28c5b002ae67c4716e168661c63df1094265915640189675a7,
0x28c0041d25571e8371f185d664a89e28c00a8e9ea91a1411256a994214006944716c56a8e9e12587,
0x896288ada961da7a014c3d60b70e05728320ba088f1e39fc00420a36b5b44ade855d6885f007c4f8,
0x3c2652f4268e28e002198718f09426ba9569a6e96d4f04e4bd6d146670d38fa890017b5f05b28da3,
0x6d2385199c2f40061d4c76d4fbadd490e8e85c39835ca5d8f2a540063df109564ba9009a5be625b5,
0xb44996d4f04e5b97fa076d1e25196e6728e2f4000e0391d55f97556bc6a62298b6d5b653cea4e4bd,
0x6b702410799743885e1a63c3659266624269968e000c3a54bd85e1a63c259ed64ba956b4e5d9a6e9,
0x8661c63c2509a5d6743699b025a4c3a25a5680d02f400a39692f4d05a9af2f400b5ed511cbd2f400,
0x96a10975c609ead6de9b6d27080d6a001748bcbd001af18461000fd2f57b5f0a328c00ab99f2f616,
0x19542425e023ebc23c002fcf67808fb0542001423d8d23d8008661c63df1086055590f076442f476,
0x76ad23c27319a194ea9b940eb143c8d4930a61aa1de623c0052d50580c9324005355558ccb32c00,
0x2be105080029dcf928930018f7c564ba9562f50043d896307696a10975c609284a342177a056dce7,
0x45ae52f0808fa4361262036c50fcc6ab437001e855d667789e1b25b62eea2f6206e4d94594b000b1,
0x9803f0008321a431b00029e4a20db990e21219e54d03f002ea558bd2786c2725b8d6ef304d90dc3c,
0x1840a06a9620600acfb46d8e772bc0fcea959b679a931b24a38d1f6b0d87e12c71ca08c9677747d,
0x3b49e1b1b595a4a9bde60bc3a842ad718e301a81aa5880ae930bc001925d0bc3a2721084aad599c6,
0xc1fe52d4f7442f002aec09695a9db53dd43248f85c2a0c1fe82202815d10dd8b33c3f8bc933ccea,
0x6ceaea917b5f1a1511234ad25365f185de83ed662782f0002f5f104401a16d3077c617a912b76c2a,
0x989840fc00406bb694180dc0089a29a86ed404f96942f7f19f061f5adc2f001086bab732d420bd9f,
0x63df17a825c0e1a5910053e5d0d989485f49954c099849887d00217864380e65d0908a53d217d14c,
0x4c4f2449e5728ba78a08a1aa90ac7d0018f7a82553d21532b6673025a4c39a5b54e5466d0800003f,
0x200007f19f16c3711d056b87d202178643827e8e5a56830c757a26f559b562ced4e5a16d146374d3,
0x994830021786438a39db5a54f30c757526f8bcbd6d58b3b4809084f929f7720830002a0c1fe81493,
0x1f5083f5ae28d01695422159f20c2f002ae5ed7c214850005baec8363df109703869644019d62426,
0x40d6f620ab72668214007fa010a8a6aa0830018f7c56455974401899707240e2c6d47d0022b68c2f,
0x85e19bfc757a15662c85c15a1411416c87d000a6814327fe089f1e2931d33c58c7962195db5721be,
0x1d5e8558fc62de5885b6710ea95c32102053c5c3a31e27f9b95bce270a9d2140067c5bc09696507d,
0x599e5885b695c32012059726170e0b611876290ca4071092782180047504401adc1df185d690e6ff,
0xa598c5a0fc6aa1277a9e6967f442be72a0b23c24a41846366253dcb74486002657048f000fb4649e,
0x7c1e66620b5b812611d497a426282d9e02d000380e4868670763cf859156c009e4a4860008662d64,
0xa40361ce359502317e059e0660b4000b5c682d849798a53cc9180633e902490d70b400442be2b1ca,
0x7c425592ea55ad33e15ca598c872d1c01ad099295a59479c4f40e2e269b60b4479fc2d0002d431ca,
0x15b68e258a1a903cdf05d216494f05c00420f568e258a1a932c7dabab0a017b5f08521a178698f,
0x70d4f82d8a97034012ad178007f01767d053e437695c6178208b4200002d7f19f16c174143711c2d,
0x70d4fc160b629a1971043b8346c9d0ab53a504067a2355b86b180005f1007c6170a8307fa08815d1,
0x17b025a46085e1a63df159156401896ca5c4e072696676d6c2791e73ec600002a0c08382205744a6,
0x8712908602815e72981d8b9b618d03b08f0145b98d2400240799007001981d1bb144768cc630019f,
0xabab0ab17b5f05e6a96901e170a8307fa08815d1011c353e5c82d8a01c0063df1592ea558f8c018c,
0xb4004a109334db5490216820001a36a625024000bda70b6268a6a1bb41284020420f568da9adc60,
0x1558c090eca35926dcc90815516ab8770fa435303542000065080bf0b45ab050d7702000152584cd,
0x75eb5851a161d04aed7c0bc0063df15910043d895f1a8082bb85187080005d5d780832085ff87265,
0xaedd4649e975e020c8300b9ff822a80680e8ceb16f67875b025a67c1680089a29a8412082170c202,
0x558be62c5e17800acea875e020c0600020c6f46a6ea3a931e2794f1886571c1b97ded05bc5e000f9,
0x9041a8cc2e809d7af5a1410ee625e255c1e0002b0a5ff8141a0ba330a400c09695a1941d4e549913,
0x98c2b0a60818c000e09f98e3a0a45a00217864381685027c6003ab161e0c6f46a6ea3a178293381e,
0x7646939d797c0650027b63058160005542d0b400174583f9333a4d216000a826603ab161c5a86836,
0x194008a2b103873002b3aa1d7808211ac0061c7c9d6627246585012bc865001d780821c2c58a161e,
0x4010f3258999683779bd1a9ba1ac731962518c63003025a5943952644c726e6630d83a7fc553b065,
0x1cd87831bd1a9ba16a1907a251785a0018f7c42559100169891680085e1a63df1095ea67564ba956,
0x6504f33113909b91621e910697657939df00780085e1907a258a3025a67c07800140c518c381809f,
0xc82e7fe080681e63df109564ba9564010f62665a0dde0986b084236f4732ae330e21a0da66c0969,
0x8d5ba0909b98a3a61d843e41e0018f7c420558bd4025a6a0200005b168f9aed7575dd464a02810c9,
0x75c4526eb58e8146125d9882408000b3c1e89a29a842f08217864300aa027fa0875c521143a8b65d,
0x3e42f8b6b40a8207f9ba080007a5d764a020c82e055ff06a336f60c9e184092620bc000c02a80a35,
0x6f46a6e841851d70be023b0327fdc0080000525d0902707e4190855068ec8cc410ba029884510400,
0x5f1d7acc4f001904017c6246b994410024c7942f00217864380e4605f127401a10805027cc4830d4,
0x83a12a799f07985bda26ac4730818f0944155de813e1a1817cb91298609e078007942f820fc0ca02,
0x9f982708fb3752630cb45c841001007c59061557ac5e8050fcc0e1a7942000154544090b505695ab,
0x6f26261052000250817c0deb6af4476a1a1616f68a0eeac4738f414816b2c0e5d9821a0d95d09a62,
0xaec5b61628ac4738f414816b29742a82024a6662610410004727d858a2b11ce3d05205aca5d0a824,
0x2edadc58001a305e2b05c00415a5a5e0e840186ae2d5d9ca3b041bb6b71480010617864380e452,
0x8d9ff0a98da6417000f9aec415f05b12e028142085e196158dac473035ffaca990a820001f414852,
0x61b78d0079fc67c17415a50622d7d5c6840581494f08047616b11cefbac8412dc5980a0585e19,
0x81803dcff6d61f7f48e54c41002258a22b03c20001b0b362a06228618463841e00181602e4bf818,
0x5a4be16c0023a27870525918b620f716800641894005200208a66050c847000f95c1925eebb11800,
0x1045a85e1f5943827db53fd0e5ec5b6492eac69f61e0c8deab8141a7fc32178008b5f5ad9cac0ab9,
0x10a86e4e6f8650021f595b53fd0e5ec5b722e875f0a80aa8648327fc73badbe92c630014f11820,
0x1cd8710a501946986a490bce0599e41a4000e0390ce7898a3f6f41a0d6168cd8b559640f1904dc69,
0x1493798c3c0adff8cc1a214008682f55d904ddb586e491f4007a6e85d5d7c2a02ac9d40c8bb7fe08,
0xc0e5d1f6080c4470018712447856b21f4382142f78a4c858ee631a1592bd62d7b3dc470015759990,
0x9e014729766f6b13b049108d64984a92c438cc358583c62e181040018c25168698b5ca6f447ac414,
0x86dc814d6f14c00602288ae6404abf11c0008047105803dcff609b587dfd54e49094260e09fc0e62,
0x18d8b8582f7916614c005597479cc19d063000857a02f78a4c858ee3c58c6b4b9591699d58b6fd0a,
0xba98b6219993c1f7766507c000947d0e039c0c300ce78052b26f453a7e3f962456113e988aa6da24,
0x5e7d29783a106ac413e4465c17baede95d5d7752020c8bb7fe0811c5385e1987c306d4e0439be,
0x821e26dd3eac957598be14872a7e5c038410001fa86ed3e4465c14f5eebb75e020c830822171f41f,
0x1054f64a2d7d5ca4fac82f84100297839ab300418b5ca4fac82f841001d77c1f2808e7a34322ec30,
0x829ca6853e3b85b575b79d45b001928b5f5adabd829ca685694f85b2fa038555765c5e002296a169,
0x251a453000f95c2d8358410985e53df4a5e0e841ab16de95d5d7808322edff82053104008b6bd,
0x14e296a169302623085b6ddbfa7c5e3cd1731853001e173e185b18b8582f17800a468d7a1f2c185b,
0x6122698826104008ea157896679de1501173185b0017575f0a7bee880a04ac8322ee3d7fe081ce50,
0x301c95c853000410808e27d4f7d29783a106ac538b6b6af5ca5d9a8684053b1693b8d63015d16d87,
0x5d9bd6a1a1014ec3b8d65752614e2661c498ea15ac86a2add017917318b85c853003030984a98a75,
0x45c5b93157778e79f5d96de85a7d8b31a185c9e7c0a29a2c2614c007c30650de216c008b6b6af5ca,
0x808e27d8053df4a5e0e841ab14d7575f0a751efba20281126ac8322ee3d820732aeeb908b092dcf,
0x8ae646a1f412e0253c0b64a2daf5c672a106853e048143bab2574ab2aa4b5c8442f940a7c7a07c00,
0xafc41001056941e07d7d05c1f0001f5f95e4010f385376d61b7f55392441608533e5703598089628,
0x6a19253df475d2180a640c8b38221004012104535f41704000b6199a098b85a190bd9055c5300185,
0x1040069e2b68d803e5015c0200001f68c09896288ac106c2cd61985400e12b812000201b57737db2,
0x5f1a0abc63000566d61f86dfd9255327c8e561a7213038998616c003fd376022861853001a768e2b,
0x58820340673785b0005316c20341a218d9eabdb56821f86e494e18689a28c0d816990416c0082501,
0x5cd0f2ac6900020341a218d9eabd9f680534e1b561a268a21f86e49c0d816990418c0016d9f69056,
0x9dc381da9a1a4005257879c84001db7be16c107a0022bc0e2619d861b40069904606258a1a861b05,
0x5243d001e40f26c72aab8163c0c87a000695cd7f0f6f07260f5608c1e932211ec861e479e165018c,
0x64cd9530e80f439836ab5da0181432821e34fc3d001e7776181e8003a136a857f0f5581ea18775ec,
0xf43d0017c67a091a400abda06d61f86dfd9258254c6d699043b98189628575a86190f1a47a52540,
0x698e11bd4e69504a88ae6805b001ae16c630f5a71062b60467bdc89be4180f400341a21a6af67c53,
0x5ca2dbc0970440067da014d3a6d5a687e1b9246d18c0016da360467422f7be4890785b002288ad86,
0xb4e52b49bb6e63410d06520d1044001585c5154764c626ada983a123e411122025c0d642a1b2f9ce,
0x18cdeabc672ca258ada153aa29906f410ee14d0f1eda8045083d5417a15dbf61c56b007652d62e20,
0xf6178643862e5d861d60f0756a57a64cc78ec430002563f0386a5d860987922c0f4000f45b34069,
0x10c006e1caa99730384daa0f12a1d08044d000390e09e97621091e59895a1eed0ac4448081514c00,
0x879836305385e1a0958f7965d8615a0d83c79e2c30e8a6a57a64cc78455876e73135108f0d3288ea,
0x341a3bdc18a8c180004368ef7422f9a8c1e07800340698251867da0b911d401043bdad6984387519,
0x4404d0440087519879836305385e1a63de58615a79e2c30d7a370c74426e13453001a3bdef910c00,
0x1a51867da0b911d401046b5a614d820f6178643862e5d8602427875419298817a365e8778dc9cd5a,
0x5111d3581800001009f37d9fab86e2b8c0306eca7e4776c2cdb38115f585bda268a181079ae06043,
0xc33717a134003e501694730617ca81a80790330cd95e843001b53583d85e195e98b1d61807800,
0xe18b976187589e6a1061341e001a5ac47307904061c53f4180017ca81a8135036d41e0f6174b81e,
0x3f5e776e1853d8f85c39835ca5d8f210c00479033701e0004306120079b547903370180003d85e19,
0x79e2c30c4da2b0210c0085c3f0e43857e5dac4242287b53e626120d729763c853000dc654dd8b14c,
0x8622163e170e4380c13680a05a21d5bd0ca29c4c45c430001e6d61e10d1a14c2563f0386a5d86036,
0x1340010d44b91193761e6312b55de810c005f043696b11cc4eaa2a02d5a8aa44d685033b9b58b1e7,
0x1597a30e2c79e1863e170c080808ea7544c9285b000ca3224a15800512e44751936a1e6312b55de8,
0x53ddb8661c0958f0982180a059760d075c684251b1831821e175559060007505615800879db53dd4,
0x8707b032601e40c0019f060fb10cf940542696b11cc4d5f2bb0dea8a81a816db540cc35e99532856,
0x41d5cbbde8c1c7b55dde64217980390926206000062aea8dfc5f1a55112b4041e7a0dc55d0677b00,
0x85e190e43862e5d860240f09eb9e628d52a7884b0fdf481557aad4f65d1c7ec18002aea8dfc5f2f3,
0x229710914f27a627d12a10c006d43d85e190e12e0a86e62e5d22a355c43c0fc000781867db53b83d,
0x40c180003f10d030958fc0c5986a5d260995c43f000fd3b0b3814a912c0085e190e4384b86e62e5d,
0x26171565db87026086029884410c0035aec40c3f00018695b3a8eb11cd0413ae05f2a812c3f358dc,
0xdc3f4a84b0f4436d5030600085e190e4380c09e8098b97559110249884b0002563f0386a5d79836,
0x53d717503eaa4312d1ff82172929be7893b55dc96426d0dc00608183e501695b3a8c734117caa2bb,
0xde18a603eaa4312d2085c9e27255742d900dc000dddb7b61c55c218142fa31fe0756b6e6510dc00,
0xde17864380c202815db53dd40f572929c21127e9c1e80dc0029c4c3c03d0002563f0386a5d79836,
0x5c9e27255742d9010c000e03080a05974240fe4a9646c30d34a617272443000a7131170fc0040cc3,
0x3b84e5f2a8a82bb6a1ee7c0376d61e76d4f7504385e1a0958f976180d9e78b0c30fa98aa4312d208,
0x611b75310f7b9908e55778848000b5842a91cc481ed72980a58142112000405a56cd42a8eb11cd04,
0x8b0c312048001cd465f012c00ab99f6d5043ba18a283c0f9a8122a81cc0e6947ba9a600995d98a75,
0x13ae0aa1a8718304d86e80a05a4c3fbd259754c38c5727c1c2a603f0002563f0386a5d86036265e7,
0x50ab11cea8a81a80dce42d83d8141e001f00dc37001b58784885c530e438279a597621ac47375824,
0x3b97caeea8a80566a14f5c9db7b61987025086059a9c20dc004684312d7cab99f3b83f40c1e30da5,
0x3283740ef3496ae67db53ba1e8b25979ef55670263e171e4389740c000c3370f9405a56cd421cd04,
0x186de3417d032cf01d546b8094201701c00616f689a2868c0c42017030006b9a75500c6d0183ec1e,
0xba4f4502ea764909101700108415fc69554a79ab03000004027cdf67eae1b8ae300c1bb29f91dc11,
0x795a853cf45a596789fe820be5029f2884e95ab96e5d49201800025c0e1a975e555d66633008703e,
0xb0d8402e6202c003e4ec2a41e002aeabd7e6855c4b40c6b9547f0fd05e17864386325d55dd6229e8,
0x80a057a1e56229f4c4e79940e13a8c099dd242a8ae41d2a2445bddb6f94f751d7746433c81669638,
0xc02a809fe821d4744f26954296e4a289d555a2f1900b00025c0d9086a5d1f5fe82157590360c83a,
0xae44e02c0085e190e12e9769f758bec09690580002e1786438975d622b0253d692fa9f0384eaa2b9,
0xe25d75b022f96902c00097039747d8203a058006b95402cf93f4160970316a5d1f60853c3ac2a9f,
0x830d46f4e092c6a6f9b97fce60ca02754180022b68c1867db54dd7e02d084141f551ab8481685e19,
0x25084140c695ab83a1267d5e18073062bb119d7808320b9ff6f81abaa33621bda04370005027d87,
0x8223c78c0f0003d7f2a23d5a55d91082d870fc0067d5e040f5744830f4004200c07d9f07c0055151,
0x217864390e03707da3026258a3025a4bea7c1413a10ae43f53ddb430ec61c0f835c6aae050c82e,
0x695ab83a1267db54dd7e64164622651ac730607d8203a0ae63060000e01898c460ae08a0c296f418,
0x686af0a400ac19f6d4101f6084dcf50ca05640a655f057a1e5685413f1b20a40055151025084140c,
0xabdfc68541571b210c0067db54dc3f001e8c01570dc00868295f92d7955759b001ca5c6245241d9f,
0x41883d65c20dd153c4671a0b61d0c76d849780f0011061c49836a870e051a02e8ec460012d0dc3f,
0x2443550100000b69c0f0941807da3026258a3025a4bea7c1413a10ae4290e43810d7e642b05919f,
0x4408c53eeb751d181c650600071942664300a849815fe8225ba6dc2740a25bd666e5e5958140000c,
0x8707291023814299743e502e9242ea060000a5c69da8723029000f2441c3232760a4000165d050f2,
0xdeaf7f1a13f55c3d1f0062178641476cf24414fbadd4746071940b00018869e5799575998c625d9,
0x90e945d1be09e1243a00050003de1b9610a5ed807200b89a29c09692faada7d7e0384e4b43fa9eb9,
0xabdfc624053f65d2282453e8d6dc1469542a940ea9dc6a04494f2eb7524205000ae90175049bace0,
0xba814630140017b5f271bb4f94057006000c0969052aea85b55942a8210eab478050005f83f3e10b,
0x91a94321d209d2a90a4379dd5809426f9710c823822ba4f5e33c84e72a9fa1203625570500055964,
0x4a9e71ed59ac444808150a40089a2906014600203feed125b55fa71381fcabcfd684059748a53eeb,
0x11829694d6ac52a056021fc4488d5979c29002ba3c8294d8e00a400139caac60d1ed954a846001ef,
0x49108e0909d20a40060020608ff989b57f0fd2294f0a587bae0d91a947297608a103c9c608800,
0x53d5e22aa80781e000fd1188a53c4b0010e88e555d02784a00120006fae97fe07bb0a26e5d145846,
0x5ed7c9c6e47f2b06da235d1e7bbc1e003025a4486d9beba4c67fe9f0ca028140e13ab912dfc75d9f,
0x524f27b8530018b76d56ba94f7904688c4d0017c387076418b5904c002178643862e5d55aea7581e,
0x7268f9b5e814c007fe070cb0f8144e3c9d170d4f835911580088de4819ef55966c3ddd7a1e5138e7
]

private def ch_0_2 : List Nat := [
0x74456119b955916241d5910e00740d002d05bc5600101ae84d8702699b0214dc805d0b159beb416f,
0x2582f8200d002b97ec3a7fd846fa72159c9134001361c09a0d669916114f98a7205602815c903607,
0x79206598320183a1c2027a1e50bdfeae456754e76e549459ee03400721b605d0b1340d5c2871c966,
0x4e456912ec6e490459497b80d002aeabd7e6855c14da5ac47313aa0a9f02719690350e88d3d359c4,
0x359f6d43f1f5fe820164397e640320c605721b6a99575900e139e87958b872a9aa2b939da12a01d,
0x961a974361300d7f19f6d43f1f6080590e5f9900ca026daa65904e62e1cae5d777d4f034003f499,
0xc0c2586a5d0d8171eeb10547f80a23111e45658b7761c05c0041aef1340098a6009817002cf07b03,
0x229ca7194f3c976050008980d601823fdb57f04d05e17864390e18b9742408a625f07b9c6a303400,
0x3c84e72a9fa12036255705c0085e1962c14078390e1800825d3fd8712424089b55f1fc9c4fd836aa,
0x62edabd7e9c5a10153d9748c53c1705c0062ddd8701e00159754c80a6025c5420ca089349409c23,
0xbb200849162286aa794f695d1ae82200180080ff125b5381fc3f44d79c1e565d5808327fdbe81b03,
0x38244074290010e88db5abaaf684059742262c1e19216501e47a1660880055aea5d1e479ee5859bb,
0xab57e0feaf6840597464501e8779570d80007890382440c20507436001be7fe070ca056e4f307890,
0x5a4226d83655aea591beba5ff1daec318a29769f13ab912c468714f779ed524220018b87036134be,
0x7919088ce00fdbeba5ff81c49abeec0c8a2815b9405706851669495571c388a8779836003038a702,
0x296f9ff81eec6e51611a5d2603a59a9f7a04e45549ae5ee0a400094648a569c084600156ba964,
0x67c7d820320e8318169fbb80e686a914c00abaaf5f9a112d57599de0f94014c007942f8210b1c04b,
0x789038244086050741d0004d0a45614e5d094468a7025a4beab57e0fc4babd57685de5002900053,
0xabd665f9a17a02f7f84b4f4f450203bb0465265d0e831c3e10139c4ae4567b9b945c1d001c86d829,
0xca02086bb161870594cc069f0380d001d777d4f084003f4228683662e1c0750e88db5079e481aae,
0x11816000050e831aa69f038140000d05017b3c4c075fc67db50fd0e5f9906d9575918b85a1c0be08,
0x94c160029f0384eacab977c218094f2cd210380062e16791660be080ca02084585f90f100149766f,
0x8c18705c007f19f05a18ba9645d1e4b9616641de1d8c14558c43d379768d7643c6de350a80e31827,
0x80c14000a12750b084009766f1181d00218ba9645d1e4b961677876bb11545a5d5248a7b94f5d9fb,
0x82c060001f135ae69e2bc0c1d0e83108540bb149052ad160067baa9458a5291cf158060017e0510b,
0x5a4170018b859e4599e87942f7fa0839cfc0ca0501806001ae0250805000018416c8f54c94970d9a,
0xc096905816000145500686164792167793505da389667973021c9690180007cfd69f0389a2905f02,
0x5c005a7026c629a80261ce741f0f9b601d0005131a3394c828082305c007f19f049ae69e2bc0e29,
0xae3575c9baf62d685ba5023a1198798cf95c18805800862ea59174b9590779154ddd90f01d1d817,
0x3e57005c00b3c4c01816551516b8094140c695ab8499f05d8b859e4599e80bdfe8204f0c83a80873,
0x725bf5c96c2b5d23224248842074000c83b80a0575c45af6b39926268580305043b8a55c84a85187,
0x74c10856c6fe8d74c22108f95c0210024292cad08800748c84898727c42832426f42c8cc210029a,
0x9890e116020c8157feb11547c3e53e35815002268a70205dff8201a0a82fa85575f85243d3797980,
0x991ba1cd808e92261c220002a0bd57641de1490f4de5e6028b48b021429c909c92b57208800304c6,
0x43c546fe9c05c000ca0275c45ace641cd8005e8bc0817001d2320227fa088d4328089b75c458b6b3,
0x61d9548817001ff8202a0bea15f90f0741d001806225e08400084260542205dff8202f55d6c641de,
0xea268a41dc081700017c0e5d89a2909f029101d0ca0275c82af62d1a9a16e8ee765570be3526e3a,
0x8cdbd8b5e95d60c45d950740062e16085e43fd0605c150ec28822440bdd855dde7651505c0005c38,
0x410ee98cff6243c55e357881d0001d0c83b808151150699180054007fe081541a784f3318764383c,
0xff0f2336f62d7a5df5d60c9e0ec096265c187084000c83a0ee0275c45af6b3992626842b60024,
0x3267845c5d096a15f90f4029a451c97c99b5c915128aaaa5a10888b235303e90d35421001093d822,
0x751175c8ad2e242aa4422a9700540008580896288ae64c08451f2023e42e8cdbd8b5e977d757be0c,
0x83a1267c17861e485815075ff820550682a784f3084380fa268a6a1af7025f97543d37a68ec359c9,
0x3297a6d0ee05e088d43a05c00785e255c52a4976728f245dc6840b805c00551516b82d4140c695ab,
0x6dd57039de318284565376417000376311555de2084000c83b809d77ee157281d0029a725b75c80e,
0x731c66f60e840ec1a8b12e24245c8117a080d43b9880e001e40f21662c173047698a35784219ca4c,
0xbd57778229128508c2880a1521c0e001d87651508800a69c96dd72038ca5e9b43b9eb7ed4c5d9ca,
0x7d9f6b9a70822bc0e268a4492387c61eebbb580c094f5f8ff4190f05e1862e16038c19881d7fe08,
0x7dae69c0d8ac0d0021f7f64954c7a0397b5f0e14a5907a1570540010409551fc0499f04800055fc,
0xa85be069ef05e178643862e335c5bd79de1a042191d119315d55d35054001f4250e2788cdbd05c00,
0x3554545ae4140c6ae0e8499f6d43f3fd0e5f97b602289907c116023e6bb0c8130b9ff821e9648e0,
0x1004117e641a155f057a0ac3f10c66c200010869e2b02c0d87dfd925531e84d059800740004815,
0x7896e0a0005ed7c4a4270019561d496c8204a57b098007a1de55c22001b20819fabaaf5f9a157020,
0x882682d7670e018154f0c8238202962e1878428085b23f0210025e910880a400791e198515249d0,
0x42d8997265092726dc280c8348169f70c4e82d1061c2c001ff821bf2496e0a00087e1b7f5536087a,
0x994249c9b70a0320d205a7dc313a0b441870b4003fdb5abaafa897e9c5a1695b2505e80dc2287157,
0x78a614549273c913456d0d4006418c0fcf8abdb2685410c4007a03755d900fcf842ea26c9896965c,
0x70e018143208e080a43155c2f78a614549273c913456d0a4008702d09a0b70e01814328203155c2f,
0x51de8641570a40053c2938013815c382c260882d87029000e109d907a1570b000c082c0d42209a0b,
0x6f90e6d47ba881e0019561c205e9475faae6d4ff439b62f87fa7c2d0002cc08295da0b6558709820,
0x80804820130ba4d24aa108c2523e655d9ca7194f8f18a04c00c082d82dc38143204dff3801e79d59,
0x5642a622a1994250780060a640a41e5ed7c386e49c70764280ac18b55db67a2233f1e77955998444,
0x685410800079c1e775596f9d57fe020c81e0001e0ca02815d570d5982d880b65f078007fe086f87d,
0x80605098e60ca0882dcf345e15d9595b58824a5c04c0012420814320c2081f420001c329a0bc1420,
0x721be0e0ac15e4b9701924a3761d8d43019000133dd0a5ef0210d7e642ae55d9f7a020382a8078a6,
0xc15c82b0a6814320c1ff821be92c190f442b00190014f0641900107505b20780067db55790ea86a8,
0x5da0b6558708eae5f95c51db208c0067db55943d4e4ff4394a1f97aa7cbe08c00abd9f6d5655790e,
0x24a080d023002aea897e694105710b609b26265c994249c9b70a0320d205a7dc313a0b4418709800,
0x1205971c362a0b09800c08196841e7a0370895708c2667db5594ee4e50443afd6c9891f96e9729f,
0x1e1565716e6011982d0005f09a080aaa10e02982dc371a054402e2523b09800655874f82900032,
0xbc929840a001e80dc2255e7a23db7090eba41d9949e756571111bb74a0278c2eafa332bc0a9080a,
0x991b69e6230994f5da0b655870a40a8207101171985e4028000aaa10e4380b40a3f027631e755d71,
0x53d6e17dda65e1302004001768e08f61024a40130002104e17864235ed7c3dcffb92716098ba02b0,
0x55aea5921fa598cb4ee43f2d1ac0226da7988de7b9652764eb6de7a9ac048202a24aa10e4380cc13,
0x2ae5f8050415c62d89baa5c99472120ffba5bb3185184a331d0050017b5f0e13de71c1d8b13217,
0xab5e86200f0825c62e16aa02f8202b0200085e19065a1079e8089575980567db5410ff6247297005,
0x4d7682d8751d2f668050016e0a0710ca05441c361e0b04c0067db50fcff4397e640be6d9c855d64,
0x187a0100001408abaafa897e685a50415c079b27a03708a1c55d0b62d89baad397265b44250928d,
0xb86e2b8c0306eca7e4770446134007105a302412896288acf55500ab3c04c09690161f86dfd92553,
0x7e47704461b78d001c0407dae69e2b0740b0361f7f64954f031e8180580e6080500001009f37d9fa,
0x5c09002bb1f18711e140200087e1b7f64954c7a0580e6080600001009f37d9fab86e2b8c0306eca,
0x684733d139021e2821640ac3a6204698c09001d75d5e9808320b9ff820550687d0a82f858eca85db,
0x3d8b55aea591be7fe070c82b28a056e663071114d6525740a003022f96902800641577a009af6b3,
0xb8307fce0a85be1541a0e24b3b233109db751bd8328165584620155c64f79c060000a8a479a8038,
0x1554545ae05105031a56ae0e8499f019b50fcff4397e6d9c8026178640a60228021d75d5e980832,
0x30065ed7c3dee487dfd54c2c1e80100001009f37d9fab86e2b8c0306eca7e47704461b78d001c04,
0x4027cdf67eae1b8ae300c1bb2877044613400701005551ae
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1128 78 0x1c0000000000006800000000003ff000000000007fe000000000000004000000000000000800000000002020222003808898800000000008180808808000000ce000491fe4b224024900028820200000008100000006630010000544400466422020070600430060076420300342208800c9480000000000000000000000000000000088008880000888008880888000800080088000880088800a00100208000000000000000000000000000000000110010000000110011100000000000000000011000240002000003000020080aa9a3000000044000000000088888a38b0000000010001012450800000020022000000000000202000000c68b1a0080890066008c0a28800a29ddff1dddc0008020809fdddd5c400820820821b999919900a2c22830dfdddcdc0c444444490892c124d26882922077ececc00888888b25924925b2dd75b679e50651203ffbffffbbbf8000000000000000000008000000000020200020000000000000000000000000000000000000008000000000000000000000a00a0a20b24824800260228a20805844464451d5595dddd4b4d544d544330300111494110004047004000000400000000c4444441901d859002701201b1302111d0540001d050500094501000c0504003fefffd0f5f5aff3f85107
      ((Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 131, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x1a8c2ba3029cac44ecb001f4895a8b2800aad788421362d0643dcb802046543c7d1b080a0b5f2c9,
0x5f20b72cf4419c87b5850d1eab2eca6461497c3b1fa1e44c387f484b30000f83c7f684a403a87831,
0xaf6cd000f4419c8791ed614340f9ea7f691b2e010e99d5fa1e548ac681133e0e3b2c008097e80603,
0x1dd4b8817bb240066dac9fe7f0012a4299b4a800649946590db380061997ae12a4c2ba2a8e6af165,
0xf9fd6803a05eae878332b0a77ed1661e915cd854166bb36ce5214e13a994a98c855909fcfa45db7,
0x8817b9ac00336c9b31b07c1957d2cb72e00811c10f210852845e0327a1ea53ead0b1e47b57e5f250,
0x7d03c84214a128f0b071791ed0e817b3a6bb361e5214e0cdfb13a994aa7f6321545d901dcfa6dd4b,
0x7a1ea69d679ada86adf97ee8d2f0310b2cd8783a8c8c68421404615b3a875214e6398c1390a0c400,
0xb36c3b12cb51948b154752554354310018c6392a434bd6594eb2c000d0327b6840d9c80f2329fc00,
0x8c9200d9e46814600146522c551d49550d5354005497e5f0f50c5a75816c5e2139ae866adfba34bc,
0x9fde87a946548315f1b990c31001540f1467d2256b94600210a11780b1e453da05f250550000f2ca,
0x152ab97e806ad9fdea5e2100f2ca7d2253f1ae9ac0061e91a4d736159e4b90643dcb80204625c1,
0x2b1a58a1460026b550f472e049fdea51a6b001c86d9e45500080204551460f1a5796ca894763f146,
0xa32cd000349fded811c872cf4b14007a1ea519cb3d106722ca791ed6143e7f5a0a443a05d9d878fb,
0x29d16518003d0fc72ecd426cf0f2840b0719416769e50001f4895aeb3c00616916751a69d67300b4,
0xc4003fdf0722ca7b5a80f9fd8c03a0ce1eb4000625465497e806035f250722ca7b43e7f43a878ac,
0x1c5a759e6b001c8b29ed0f9fd0ea1e0ccac458a7811cb41985a468c674ae4ed676b546000319ad46,
0x811a572cfb4199d616919ac003d1cb810a9479a027de4b3400518f43f1cb812cdb3ca90f10947a84,
0x26b550f43f2cd72e04b3eae0f210ab5789ac009aecd722ca791ed6803e7f43a05e1e2b1168a0a7,
0xb3dc12a43c842075e17c572cd00173615064b9cb810a99ac000c66b61e915cd854192e72e042a431,
0x584005214e631901390d4429f6b1cf9bad2001cd2b4814d2112897884e165d6d1000f43f1cb80204,
0x852845e2ce865615214eb499013a55a66d32bc5e4014b6f4310010d441ac73e6eb4c0065eb8586ba,
0x62431b326ba4587b35c8b29ed0f9fd0ea1e0ccac7ee8c4582d29e018117e72ed181e0a289ca0a210,
0xb36cd0019f2128221000806045f8387f4844593b1acad572725d6cd0003e0e9fd9ac00b15e87aad0,
0x2b9870b6300ce1e9ae5f211161fa015f8271ae5c5895c06d78a26cdb3247680310003f4e13b32d9e,
0x72e046567f0f1eab3eca3f187636860c4000c5953fd0f7c1c8551e47b5856460f850347aa91a0c0d,
0x7d2cf6acfc0c4000f81a7941a000a927d1e9fc00556bd55400aa174aa6c90c6ab5e21084d8b4190f,
0xb10d5aeabb66155550f43fdcb8019563e157054d56d8b6315665930436c0651f97f6be530ba7a01a,
0x7f43e069e80c22d14a945e04d53eab5fa01aa83c5d284b30006b8fc6a1b679ec9001ce0c6b7b0eb9,
0x67e250d0328b68d0c2cd002b7b0d4dae6c4356baaed985555bb25f07d18f8558b6310949d94639f9,
0x80e065f8270a2567d03967e5b3f1763d64e681e708acab3400abaafb36015f969ac6cd0003c7d2c9,
0x68a8d88861b44007aacab2800aaeac5e21084d8b5d50643d2e4958f67693a199e21acd54d6470600,
0x25906b44007a2cf069fd0e81787ed2000fc45ad17a2ca069fd0e81787ed1000347962d694304ed9d,
0xf1c17d0f441aca614340c9e5a468b6959d0353ba259fb44005f827b46d20d1e56964808a06979c1,
0x9213b08a06675c1a4506616d4001a67d03c8057e09c2881952979c16950692096b4c00592d180603,
0x81952705a54193b6159da46d400034796d38b430b517e806030c9c15f2954d00d67a89b4c00549a5,
0x84213b46d37a2d4b3c3c06a017f42881817704f46d9ec875a6249f0b34003f2ca6d9ec0f2015f828,
0x2c9894340c9e57b5a63f22d6d9e70c1fba542b9bccb5b06413e56b4c0057aabb4400b355057978,
0x3d106b298b614340ca8b03694a259f45a2d0c1f97ec3897ece585485398c6390d428c14f4fd36acd,
0x55555002a861d855d291b4c00b32a85d2a9b36025fa0180d7c82ed15e21084c3c0ed757d2d354dc1,
0x6828d8e4bcb2ece97c390e0160561cb540058548b2ecb0003408a48b5000adec3ae6c4356ba662bb,
0x61ed35d2a9a4d0643ed17060080e065e21084d7e0a286809f46359e67ed4b2a258c9206adf97ec24,
0xa4d06b45b95e210a198d541c180e065f82854a027d19e67ed4b2a324802468239b580054d64556a8,
0x48852a517853eab5fa01aa8320f174a12d5001b768617b6000b399483d0d632d7002a861ed35d2a9,
0xadec3536b9b10d5ae9986355b65ad77e5fd6adf07d18f8541a0f9e87a5e5631b6435102e94c16ed8,
0x4351041a7f804ba5305bafad848852a5178aaeaa5d2c0706060a020a12d600156b02c0002cdb56d6,
0xa1ed9002b7b0d4dae6c4356ba6618daed5b65ad77e5fd6adf07d18f8541a0f9e87a5e57b58c62db6,
0xb2edd00196652d743586b0ec4356dc000810a21058178b6c00088208f6846fc2809232b68006358f,
0x5d2914190f5cd894b8a9806d9541c181adab6df4895ab7e5fba34bcb72dd04615a1ecbb2c0084e86,
0xf9e87a5ed2e8306d94c8b67f806be14ac0a51c181978b6aab5d2aa9fc00b2d55b5ad6002a861ed3,
0x5086a52dd002b7b0d4dae555b12c9355f07d2ba63d98aee1556d8b63196419274c2d77e5fd6381a,
0x7a41a7f43a05e2d875a6249f0b7c0080e06b6ade002ab5e21084c3c8058b5d42809d0f4b92563e59,
0x300b4a32e1001f067daeb813e204745b2e0000cb5816c5e2131d2895d505050a29662102ee0001b6,
0x905a0b88000f2018117e0a027b8189b86e29320a905a0b8000069fd0e81787ee3000811d16cb8800,
0xb8800b7550b79c13d1066fd85b7ee37a6e2b822d0c03a7e6e000210a11780ca015817e080819320a,
0x736e700161522e60018c639264350a392e50010d4429f294c4142e296ed83de345dee40014b599d2,
0xba400a7d0d441cfb888dba40032d605e2135d40db9ee8000320820108000a269467ae5b9ace86a72,
0x976ea669392e9ac7c5335deeb0010d440baba8004e4fa35d39001e77a6e9668b5178af4f54b4008d,
0xabc0042cf85d5c7a8eef001cd72932bb8004390b4b0e24b0003e139bb40065990b9aec0001404dfb,
0x27dc780585a12a407c0da32f00010a49d85a499d4212639126002cb61e0da49cd6152eb2c00abeae,
0x2604ea31370358ea92f00003172112834f472a00706f1002216259cb2d2663a87675083ed2532d74,
0x35af100160202561b15cac6afac1a515ef1886f06259c5ce9261d9d454fb32d748409f71e01a101f,
0x528ba302007e59498005ce9261d9d8b6f13a115bc4000c03a7e6f2000e35d116426de3a1c13ecf4,
0x672f2bc52661e9261506704dfb79015d1260022d498e863a87675083ece35d09f71e01426a46140d,
0x1604795c201bfac64dabccc7f6b01507c15e1cbcc005d2d3b7906706f0002f0335b0541f07d189,
0x616af936b06e091bd2920fe2d3a1f0886296b83b20210b8e239900a1423b41cb8bd40062441886f4,
0x8a6f7000a620204845ca73505bd80078d08405cd71dca802045f03282822bcccd755503d106ac5bf,
0x45a2d0c2f27eef72025688498be0009905041cb83823ba011f6a5e76854b1997d95a370ee106700a,
0xa45025cce538d057c8a2810a6be80078e057357c82af9000cd755503d106ac5bfabeb0935b836c91,
0xbfc005e17584efe0017ebee012a6fb0002609e73bf400430f935afc0017e5f2013cc9fbec0061ed3,
0x2abab550ac6afb8eb07a5a0c040038d16424e86158ba46626749f3ef000010d44188a7dcf6f6e2,
0x81b07001cd71cf3c18007ca1c68f050018b6460fc10005355b65ad77e5ab2e5f0c0c004250c38f02,
0x6804c3ef09002b7b0eb9536c42e5f9356ba6615b65ad7c200061ed3626d940950bc307bc000715c1,
0xc30004350a6599c39172c2c0066d40490dec28006f1e96d8f667cc398e615b0262887495a4113dfb,
0x5e160200cba128f0ca01b7098586e653a56642ea7ec11c34008428632f0b6399b57d4033ac3b10d5,
0x21a0196427c3c004352d66d2d002ad582afac08015e21c3800656d6c2187b4d89bc291b65735430c,
0xb9b0fc3c00c41de77dadc4400735c77af1000174bee91ac573c39788428663ae5428e4500e74bca9,
0x71606bef0fac586b0f0eb117884cd56330f0018daae865e31100310c4403c4000b4d024b596bb215,
0x428e4500e74bca921a0196427c4c006198cb0cd5b1312000347b710b5b08aa2a961d74a471154307,
0x2d66f153556a8c1dc581aa961ed35d102c46915cd235f2b1c397884213a1b124b596bb2e663ae5,
0xded0d1ea7adcd2b5df00c00c3de87ab13c41ed00deb734ad77def001eb7bda77ac0000ddc73403,
0xd1e86f155aa2a961d89b4d74a4a935cd9e48f0c5f178ac6ad582b0200cb6821ea3cfb1f30f00310,
0x5d29240973c31785808032e84a3c2c80604b7098586e653a5613aec40e99441cc6f6e2c4000791ed,
0x87898a128f95adcbb0117ed615390d441ac29670c3000c22a85d30dc34007a1ea6f155aa187626d3,
0x7a1bc54d55aa30771606aa587626d35d311a4902a4f107b573c3c0448f0c5f17882960bd8a9804cb,
0x63a1d45cfa020176bdc996e747cd77c3c001507c87310001e4879a01f0fbc3c008620a7370d0030d,
0x84e1548ec464978bb17c3554eab560ac6b02005732cc9a128f13a99c359ec3c2c811cac40fba89a0,
0xa898e45daf312749b1c2c30007a1ea6f153556a8c1dc581aa961d89b4d74c4692a4d7361b12b0e0f,
0x84e15c1dc581923b11925e2ecbecd553aad582b1abeb02005732cc9a128f1383280604c4299261ca,
0x356ba6321563f0f002a8bc2f0002d6c330f0d3087b6a8aa587626d35d2f0c46925417361b12b0e0f,
0xc4a13704df80f075e1055faad736b1822af679b0ac0f57d269681ec068810329cc4c00adec3ae6c4,
0x5f8a9821b07d262068287f684b7161b994e13af00030faa2a961d89b4ef07a174b669240a9354173,
0x706033a0685fa4ebc0006f01a7d314002a861d89b4ef07a174b66924092a54173704df80e06c1d05,
0xae555536c4356ba6618faee1556d8b65902b5df97f4df6af147a1e90d2ea795b6532be16ed8b0122,
0x829055f1ef002b7b0eb95554db10d5ae99856f037a1966f2d77e5f06af0300195c30e3c4ef0adec3,
0x6fe4c27de47b5b6680347a96769efa001efc0ea8aa587b4d7443e91c45735430771606be9026c0e5,
0x14e35c3000aa2a961ed35d10fa4693c468f5cd50c1dc5819021ae012a4a6415f25f19f6ae0a3d9b0,
0x84d05a5027630740512d6430c964cf19e3f91507181ef002aba6e11aa99dc4c00bf978502943c980,
0x66304a050f6f1e87a4340c0b9795ed6d9590645ac14f629880806046e7075f8a255b06c4efe5e210,
0x3b82f9612aa305ec3000c19d5be80078e05756f000031bc1ef64df97f6faadec3ae555b10d5ae98d,
0x48119628c17b15002f0bea0dc4da56b6ae83aac0803280604aa862288414064992e455cd7584c44,
0xc55586b5aa45715000416750845573695adc560e919cdc184428a005f24119e2a5e58250b1500020,
0x7fa7e0018c83e13855926431578e05734a280204be43b19e2a5e57d451af9f980609289a0879a000,
0x28a008117c0ec328424191867111074a97d708a8786356bf150020528a00be46741d7d709e16b1af,
0x5641916b053d8806e70755ac0afb0c9a12d659908567ec559d6a9589a000421155d5a56b69b73706,
0x3070c0005a6f1e93d9b69f800adec3ae555b10d5ae98d662bbc128143dbc7a1e90d0302e5e57b5b6,
0x10f4b7072e5969fa2188ef4a497348d0828b0a8110a0ee102a30c5215f65f15002ba5e6b88b94e,
0x5218e642983e9b7726e2c5c00c556761b1264a15689488758e642983e9b7726e2c540061591a3b16,
0x84214c55b098576ab6b068a1dc5d2d65b185219757cf21cd6dc54006390ac30a8c600061b1264a15,
0x14857d97c64003c8a84a4f2000340c0b9795ed0667e88623bd0801ca925cd08404a25f204ac43b,
0x105eda4973421016a8a25f204986b10ec2c8417603a0eab6b06e23b3cb19ae98eae29842ae21171a,
0x8f01811610c6c00749c24931c0003d105e5a48195ce23420721ccc159ee23f5a26de1dc6c007c83d,
0xc68004b596c69ab6c31b523196299733a9250173c6400ae98eae2984294ec6e210671c52dbd41dba,
0x68808ac6b0976ad5da98001e57b0376de5552ee25edcf7c71a00196c69486418c855480018a61a92,
0x2a5bb1000b0ec4354d5002ba6398c83eb83e992539a9a631a06621bd03d7b6925cf17421018757c,
0xafc41bd2c17c819795ab6c0375bec45d615954465e9639a000421016a97659c8b11a3c9581884026,
0x9a2a8aa587a058d5431643f0771606be7157a1ea6f01ac6548a60d565eb86195faf292a3ac233abd,
0xaf5a1a86b8ff3db07b4000738ff721ed0d1eab4298001937e5fd9a1ce43cff5515561f169a000,
0xb08ceaf6bf106f46500db05f23ead07a83479419a08858351272a008117c0f15d58e5f1182695963,
0x640ba099f67a0d449cd71dca801205f1bf9324d08ad0000d5b9997ae18664a0f8515faf292a3a83,
0x13dfbc6400795ed0640ba099f678f6835126fda8735c75f24cac5c5c3a301184f59f1500034795ed,
0x37b1e001abc6d6c59c57c74006b5aa4571b0001902e82c680067d9e3d915449a85f2b1c384659daa,
0x7ee236af1f0031dc55fb0cf15001f2886d07ab1d7ec13046952d4af3e8f76399ba219f6794545512,
0xc7c725b20e6b9cd71cf6931bfc54007a1ea02b15c7c3304472795ed5b246839c76b9a869520c5400,
0x11d279a99e9f75de7a0031e20041582926157343d01c1dc58197c2897681267977150d2d00c9ed,
0x52f1e0019b748fa52db7c84009e99b3eaa127ae26df200003430ded0d6249e99b3eaa127ae26df1e,
0x6fe7a66cfaa85a9171d87c66c5e4269d274001a0931bf3db1e7ab207b4040f68214e9ac851d171b7,
0x106926157399e60421013857c28976812b1ab43bac1a2c79e479dec8742c6940922e0d8edc712e4c,
0x87a6bc78000d0227964dc6885c54007a1eab29a91bc3c7cd665e5bd86e7a003156c1f07cb0771606,
0x53a7478e0572a008117cbe5c543cff6159a6fe92a153f106f4638fac7834c55ed71d63002ca9e9ed,
0x3da0d96dbf7343a9321e71d6300213a15855cd0f407075d902974879d00058eba6320f84e15ae192,
0xab27462f125d50fa4901c1dc581841bd17c5d902be5f2ac5b0ac31d11a8a9580d09a88a519f67887,
0x95a3909b22003076f1e93d9b6c8000636ab9d2ac62d75abd0f406b1716065f31e0015358d8daae81,
0xb99976199257e92105f268db0c89e86f0ff4feca20b2200034795a6c80ff4fdbf6d8828765fb4016,
0x8017cc6e3e5b057c8800c1dc56f320819e80d1e5699f2106926157399d015d97cab6b1abf23000d5,
0x632ba83e15ae19253b237c10f3fda36c1856fdb6791e77b285875a863b1a3e99e2be0d44a8a729c7,
0x5f2f9ac5c5abdf043cffab5a3615bf6d9e479deca4a1d71da81063e2444693656088218c32200322,
0x1c9fb5ccb64a23b1132400049a2294216925cf124a25d21f240018562e85c8c00c7b2278e0572a00,
0x4552030da67c8805b0726a9fb58c0078e05729b86d6045d832c9115480c36984a7ca94200415b292,
0x4552030da67c8805b0726a9fbc880052163c8950636abab2ae33f2343dbc7a1e90d1e56db24695a0,
0x21687a49903557365d403397f3a635c880010687a49903557365d403c8e05450341c9ac9000695a0,
0xc9000636abab323ab90f4b4cf6f1e87a434795b6c89e3815ca6d6008117cbe609c91f26992012688,
0x694578356c71daa7ee4d08725001bcc1dc5c81e881834795a67c841a49734057c28ab1986af5daad,
0xab5264980081a3d08b27002b1c3975423258f9c769e0d8399e0ca01a08278405313929450e0c9800,
0x1e3815c75f23e93491c98000d327499e3816f971d7c08a3e93491498006c1265d501c997c49800,
0x854d59594e49a300863d07b26ca329ca97c19253498008fa4d2472a001c769e0eca4000b01f80728,
0xc94002459e8fb1aca656ca32d002008f5ca0860d9599ec6b2c0010144975246adabb2b00196bb18a,
0x86af15dd095aad5b04fc88006c325c94007ee30bab2c0032c5f2b1c39754232d835c78fb2511a56,
0x68d856d9bf791e77b292875a8104197f5264359b6516eb998ea172bcb32578dca71e005f326ac63e,
0x9e8000ac1d9732d0028214cf7a69c26f54bc9400082ea08a959340d21688c9000c8950c91f043cff,
0x759260010d4419b652e65858e53a85c91e87aaca6a03c8432c9eb252164d0872da29ac85dc66f54b,
0xc92e252c75749c24cd26001b7114f74a5d6c90007a1ea6a1268c0c1084669354b2169a6ddbd3dd1f,
0x878349aecac980071e7a65aec62a1535656538278412608022c9a4d24485ac282ab45314575a6a46,
0x6a01a0f1fd852309eacebb18a9594e084c119a4d52c85a69bd6dd1f41ce047c00065fd49926001ed,
0x735ca802047057cbe6b1825c57c10f3fd856fe92106f4c99c747d8dc8d1f00126795ec0d1e87aaca,
0xc71a0491668497d381a17e9af7fd210f5e569526001f2885b011a87628d566124500e04980078e05,
0x39c00636abab3239d17543d2d42101c1dc5819965f2b1ac1a24984128a04a1cf2640463555187597,
0x8760d681b8931bf3d8e70d0c388e24c602b0c2959e8007a1ea0ae9503a3b028459656652c9739d07,
0xab4e7836b06e27a001b0c7c720cf188396c291c76ba4c3d9bfcb0009b6610d576582ad386b0689a5,
0x930f66ff2e000340ccab7ee0dcb1b0c772c0026d9857639ead6e2b0cb000cb26d9867a795760d0ab,
0x386b0689a522e0d39dc7931bf3d8c38902ba543003a208ec4539c006c31d7ec72c620e5b0a471dae,
0x39de47b4330f5fb88053a08049b5b0c7f1d39c003f5fe6dee2880009eb2c7972e9b6610d576582ad,
0x80106926157343d2d42101c1dc581996bb0a2811025f2e6586870ecf284214ac54e6390a5e44e,
0x854b9ea068f5c56fcff9e8000981e9e9122fcad9527a0017cac70e5d5764225b2904841d2f3827a,
0xb6d81218e53a708ad1da15afc980d3df0771606a2177c665b958268ac0065aec856e65865653866,
0x72a004817c6fe4d93021089eacb67a001e47b61e0d1e87a83a9e92d435106159b650a5a2966b9961,
0x8364d71f19001e87aacaca01aca6829359ec64004b50d61594a2ae663a85036886799f83512735c7,
0xa0b2e000bf679a5a0967035aea55132fb2e0020d935c7cb00043cff615bfa280dc643479419a099e,
0x6b8f6cb8008372c735bf3d99fa081a0665b908483412fcbc000d1e50672e93f2c07dbfa54f60359f,
0xcb8005830e1b2b1cbc005f2b1c39755db197172e7a1eaca295ca40dcbcbf67a0ea09cd3324c5b1bf,
0x6c31d7e5fb8ae7a65aec856e658656538660854bcbd754072e3ff196fd7c8f4e70030771606cb826,
0x704dd802038192e4a2cb729ad838201856c8948147c009a303aa2a961e9858f2254d1f498e77ca21,
0xc81e8ab43430de55d9a698663728c9835ad3a16c58c00adcd5ae6ba4980061d89a49855cd0642101,
0x6a5a179e7a0019e696b0ab576986632882695aec2250da218e9a000c290d67124500e08ac00abdbc,
0x4918e5dce0429f74bcaa6be20599e97f9bd9e8004351066d8e492815dcdeb71f74a54e6bcaa48566,
0x3d8342adea6fe4c68329ac02c806ad26256bb0894368863a7a0020d71dca812619e996bb19c53a87,
0x9e8d5b9997ae1964915faf110b08ceaf6bf4a6c12aa045747b5da639e800aeab89e99e3a268795ec,
0x5cd08406cb9e9e372a00706f9419c59e80073906705cb802cb0011fc1dc5819025f2b158e2b6c0e1,
0x6af147a0b9419c1802060820ec19cac6400835e3839ad8380061d89b66d900126aa2a961d89a4985,
0x1a5795ec2b4ab0ddfd6824c6fcf63a16015f10c880063e1562ed9adcd55554d6615b65ad77e5fd,
0x26e4fcc00001037a0853a6b21cb9ac7dd795dd14cb80045cfa5e5a97df2e0008015f1087681c5f17,
0x466661bd190021d873326b2669b0a5ccc003eaa16df320019bc86a1c84001717b3ea3666f3100098,
0x4643bccd9b6b1f79b1796f61b464003eaa16a5bd9b333003330263b12d193e86f6a6664640066dac,
0x8124c6fcf6cc25e464c30ca240af31a554bcd332ccde9464006b0ba9b334001e87a82b0b295cc54b,
0x7c735262010b2956af1bc7567875a2cd80097b335ef350026099c355daadac1a2c8a0d735c7729b8,
0x67dcd71cf6931bfce0006b0bacd1f15ef340002c83b297364ccdc003eaa1726e2cc9e77a4af6a5bd,
0x706f9419c54640047f07716064097cac563465b0cd98ece1fb6af1b59d6c68b174640004c11a220e,
0x835e3a4d9e9e800c6526aa27aaa58762548a49855cd86c48d583e13856cb421016494e465e372a00,
0xbab170027aadd263570f635984368156d94c5c00aa189b6692541855cdce335064a12e72e0473440,
0x6599c56d879ea7a002b756d5b0031761eb7498d5ae5555370f662bb56ec0b5df97f6be6af147a14c,
0x3852fce09809a0198caa5ddf7881af8800095a5928a04222100ef380010647dc1801e372b1700317,
0x6599c56ea861d89b66ecb996152292a1d4e6157363acb4210142b17c1dc56f206409248aef9381b0,
0xb71fd57c3d2961ece0003558ea06876514ece1fb6b21773dbdb8b38000130ce88878042866dce000,
0x71606ce2f9ce000add263555b636d7a0739002a8626d9a49855cecb41908405bcc29b0ce2b8586ba,
0xa221e0107c2865a58176ce80099e60cb9fb0b411a572e0010d4419bce6a86269261573b2d01c5f07,
0x81af9cb9b0ce98e3eaa1cc9a9b89cf1ddf145d79c5c00a073a7edabc6f1d5b16720310ce80004c33,
0x4355b651f97f5abc50e700338c3ea8626d9a49855cf1261a0f84e15356cb4210164b1753b07715bc,
0x37d70379085d54f6f9c447919000037bce76567a465e47b4347a1ea8831761eb7498d55554dc3d98,
0x81a948f4207b9195e17e53c820020e46519001db7b9e6695ee0011940512815756954f92dc446400,
0x62d96b5df97f50d441abc51e87a434bab08795b6531067d2d816ebe6e4823dd22b004a1a2cb70603,
0x795ee48800b557e37ce38214f6c178841f49883c46400add26356b9557035370f6358f662bb8555b,
0x66d8e355404915f381b14421773d19003077060346519001db799220d1e87a9eb6eddf779ad48800,
0x77c007ca6198c397780053d5e5f0e5415db00119419027160638ed148d78842135f28632f1280b0b,
0x32f124b596b99615398eb950a391df48d0539519001765f202779b067d723d8da3f4c17edaa6ad6c,
0x8f23a010160a65c97c2577c0020aa8aa587b4d74c4691a4d505cd1943f0771606409db5e21084e86,
0x43d87555bc9f9e87943477c0049aa854187b4d7443d02a4693a3c6b8043c0edf267f2088418065e5,
0xc1e5067057ae015f95253d6933dee0003b0ca10a11785d2abaa9eb001a0694f57980077d8dc1281,
0x54187c1f1643def000314659564df97f5df7b926542d3c1d0f4640063704a050f61f07555bc7a034,
0x8b80040512815756b4cc6954f9171392d7a712069786040d07266012e8753103b8422e5e62000126,
0x632205f20081a2e08103838e028dd55c2200015253d6933f170020080e061886783907754e028d70,
0x815e65ea5527965608dc8d49e0017c80206c9c2019c5c83a2a8bdd55e5810bd428ec446040064215,
0x35707ae555662bb55ac06f1b97a1e9af8340c0b9795ed6d94c0645ac17178812d4758c84d8140512,
0x1841f88e20001bc9f9e8794347bc0063704a050f61d556f27e7a1e50d181001ef63704a050f61eb7,
0x5494f695e55d6150f4468862f0017a97a207943d0ddf2955b05d55e88000065a588564016017460e,
0x946480ee140a4259789e001f2885ab6c019119e5854340f9e85d6c49f8004051281573a4692a3a20,
0x7e5fd279ce43f0449987c589e0009e60526aa15061f1643d02716067be2f5f15253e029f83d795a5,
0x6ee2f001cea6189a49855cd064210172e00810dd5f12e4a15280840b16937a19e6ee0d6040065593,
0x54a7eb10007120d8389c081ea8f41c2700080a2f695ad794347a1bb838618956c1627e002d4835e8,
0x67daecba0dcc1b897a3c08c0ccc68852f3363b31001ad2256ca08cccb800c1dc1376038192e4a09c,
0x1190d4421c66ca50e15fa058eccc008ad48c498683e13854d599e5d6484611c0a53a1d6824c6fcf6,
0x67f20cd9ac7c5796021b5c1c98ac007ee950841d97b38001e87ab31cc40098e6199c260e71295aec,
0x6c22b5231261a0f84e153565d6484653a1dc87310d01214014795ed401a594648ce0300421ca203b,
0xc6318002eacd3323eaa1b89c9cc400626d9a49506157342101b1106409c58197c5494f8097668b33,
0xcb386a8306ad6c15e1d8703b84214a1005c632069b180031f0865e095fdb3ae65854ecc59052287,
0x6882cce1abc762387621085a00ee1497a4c095bf3d99fa081303259cc4000d1e57b5a545651921a2,
0x34b3300196522e65854e1994b341292f63b0604584066001fbc7f1dc7c00795ed6960d45651921bb,
0x4419b5c8d0601b4599e173c66001a50664f09c1f85295b380db996153a826319f434f666da85c96c,
0x198005d9dec61e87a9bccc71f0ce2115f1d22c467e615959750841e42066cce3c06214b3ae66310d,
0x7a1eacc5a80ce2115c465b2566b5a70864dc600019901449758559e6948979446a08347a03d6f221,
0xa4b316d9a379de97b21d6a1a515e0d5b1bb69e4c19800c7f180d1e569648944210165688446cc400,
0xcb4050ce51ccc0081866198007c9de5d901449758559e69489796820f73100066418f47c1856fe91,
0x93466001e569648944210162195846cd8006d9a3791e77b21d6a1a515ed44556c8c1a76ab2aa2821,
0x7318001bfc6318003316c066715063d1856fe91a4b33c7f360d0337aa216a0571196c959ad69c21,
0x7e0004b58c355975c97f6c5f87e000885f215c46c75fb95821c60f667daea216c035ad69e9593e4d,
0x5b28701a93a200580604148393da716fece931a07b00c96427841f85218a3570a53998428535e638,
0xd033019e888e93a200580452184f6839bf6ee4cccc00a4a87c492d640d565d40490e0c740015c46,
0x7a1fba4f1b01601ccc577e16c6ec61839f80021dccda0ccc00795ed696510143ba10320b1eacd800,
0x94680031d7e31fcea2111a56087180d1e5921a57e0007ab18c6000cd833ce8007cb360d0330f406,
0xa4a8792251b73121183b8512d87590355a065e4c491bf380f64a4682a2235b96a084c1c717d979ff,
0x4b4f6640d514997a22944919e0104d3820d9b5294bdb828d6a59b1c5f4907ea3b181fa001e5cd9a5,
0x475a9172129f5517331800148628d55399814d24a68a3b8b24c60008773388da0a4a87932dcc49bf,
0x65e126c56d6a5ac3e9b1002129f5cc759c25aa12001ec8f1a006210931bf3d852c612d630d565d6e,
0x810399c6ce62a0d839a57b01c6824c19800c600c965b15218a35598490e028c975a98a0012d630d5,
0xa07235d50f40908405c5819a27e1b0385f21a0340cc3d7a1ea7ef1b7e8571188ba1c06a4e8801601,
0x7a434795e66d9763d9a6129f2a533621e9297573c74680015253e021995054f17198001998d9d31e,
0x7a6060d1e57997c62800418f47c1856d9e7a49a8cdb3a0d23022c0054153636ab33f2343d026f1e8,
0x6ba3d3d9bf6c400628f47c08b6d9e77b1b068e1d6a1a5b4457119155b2566a9fb1908b001bc715e8,
0x6c31f7e800ce83379692695854490f5f206715f8001f2885b0c7c57b4446856565d464085015b17c,
0x812823cc27842146eece83a12636ab9d1751a00077ae65854e14c4ea6917451cc66dac5ddf684800,
0x84ace22c001a08b6c5f87edfa7c1c58197c405125cd7a679a5795eca4692978340f5e87f5a001601
]

private def ch_1_1 : List Nat := [
0x7ca0d839c58199e5f293405735ea929780580604bf64409c1f842147ec6188c0985575aae207f682,
0x7ee53079f8001f0779c56f3207a17630d014497a5d6138559e9632e049d1839b100153591b0745f0,
0x4d5ba730de595650010d42873c31fa002065f101449315cd7a5d615679ada469297b2e016016ac61,
0x7f6440e4188421402809856ce5d72bb9961421765f18c53a5b8e7270ea300ce5167a8214e9a7e99b,
0x8f727896300a2100865613c09046467e0007e1c5418f4615bf6d9e77a5eca4692875a86980581019,
0x9572ea09ab6b8377b68a3d82b79db659400714f46fdb679dec875a87e17c44b2b8559ecba4400203,
0xaaeaeab08b0006822eae59550aaeac1a000c7aad6c5b068d65912065f101449735e97583e1567889,
0x6d9a88863011821959b10008b745c5b4564418f47c1856fdb679da3a4692875a8015f85940054153,
0x81e56d8f66984a7ca940ec87a125d01575c7466001d1716d1418f47c1856fe91a4a3d8e7277a805,
0x5b940381032a22e5ac68000661a20578e0c5f206595b86c55054d8daaccfc8d7643d026f1e87a434,
0xbc8382165ba48875cd282a0000ee1085284b3805a4a875cd2821c449763bc482f7ed2d2e59035597,
0x695a079a514817c5da000c9a61a1f21a000815e38317c5da006d4321a1f268da6480911261ca5288,
0x1a0006c33ab461c95846594006e5b68e4a80015054d8daaf1733db9a072343dbc7a1e90d1e56d8a8,
0x198001a3077050f7c0ff615bfa46928f7277a1eab281a7f5a80e8178c0215960cbc005b461c95846,
0x97c6b0e5168b06e7f4381a00039d224649e20aa8aa5876062b1986822f07705f03fdbf2a1646c2f0,
0x83e1449950615ce72dc8811eda0df01f80d458841b800c1dc16fe0080e3dc9ca87a1cbb8eca64614,
0xa5519001ca0fe04969084542c0aca0a56df0c2ca39c00695a24549e0022d8b0340ce302080064704,
0x53482aa116aa44422eab118cf8749e815e36edb87717697408c8ce75a60c5f2000b2578e63b06c2e,
0x776c700d2200c005d57a5715c0020578e0c729650015054d8bc1213855b6791e77a5ec6f1f0b25a6,
0x1956470483e147c2836a1b00342d8c0840cd138787e806049ac2797e5c0e15ca390867522001da,
0x61522a62cac9989069fd2b0337ee9205e8cc6d87676282b82d42115679a5a0967034cd955525e922,
0xb15ea94146770006c1f40f15c102c5a41e8069b100116424db57000418f4721547b555aa0347a1ea,
0x42440b16937a19e6ee0d7e00045536695ec29da0469c8c99f8001525f1014497367a92675b14d840,
0xc19ed3f0761c4008ad9d42115679b16c400a49855cd0940440756938359e8ac007e19da49855cd2e,
0x61d811d800556a86247161e7a60471001b17e1dc5897c405125cdada49676753610071b15ea83946,
0x300009e876add26356b95370f63e15662bb62d3056ec065ad77e5fdaf90d6ad4c2e9e8c5130002a8,
0x67840b15e8b3c3c06a9051800add26356b95370f662bbb24c07ed5bb01f465ad77f6be069e8532ea,
0xc5840002981c5544c0fc302a8625b17e1466769261573425014b8405f2935499e7360d1000045536,
0x488001c6984c27a554761d8006559343f0449987c58710012272e00810406550f3ff044986e61d93,
0x594f4723267b4a74c000802045f202735227b43429f26878fc9aecf4880029cac458a7001c871d1e,
0x3fd91c120f851267206e7b585a0c0d211131fa0459440002984c20448af03d1c8c99ed29ca7001cb,
0x6d9e97b1bc7c2c9536a8aa48baaccf4f9bb2520d1d800657044306e001ce1020578c7629d9543df0,
0xaaccf5d5014b919489697360d694ad795300017c80e0627122001e3736025f1c4819190010c3e519,
0x96c2121e1093c27084004c146adcd5534c0662c93f15b7d1b67a596b5dfd06930002a8aa5460008b,
0x5fcde7d90341caa084006618e49d62001cd72a004397c084805b1aa1c9fb0840095a1c09af20c1fb,
0x292a1f12588d565d27500de40d072a89a5ac9a001a26959d83692a1f1208651588d565d27501b4,
0x604000ee10850440d63b892310bdfb0aecea33125acd553998ba927500e02e907604006219749d6b,
0x79fb2d96c151fd8c45908f2c6c4005a60c9e57c802038183226981958271b2105b044191fb8ecb6,
0x4398172a008117cbe432826770889a0fdb10ec808416c110727ee3b2d8210025687027842141123b,
0x1d98f8558b425306f1e87a434795ed6d8fc698c32494daa1466248baaccf5d50840576085e3465b8,
0xc9d30003035355bc3d96b5df97f6ea7a1abc509a002a851ad961f2322eab33d2b5cd75a14760006e,
0x839b183e1331c12c4e5d5d9dc0018cbbd2d641b10017c81b27081be839810020578db571d525f1be,
0x803281a019786018827841030498c9612a001c76c6138560e138446412a5091d35c44001815a5c7,
0x92c44c5d7a4aa0e7120697860475908558c40d07266011d4c40ee108d579110004b51d50cd747400,
0x5ecba8a82100060604dd3e0600010179a4592d7a75d2a838600012b471306831b5619d455dc91649,
0x7a6817bc340c0b9795ed6d9b916819c1444bc31b18317bea0d6954a675083e1b18549d642554b539,
0x1c5937f7077bc4000040541530846663476adcd5ae598aed56b02be5309a65471c11937e5fd6f1e8,
0x103035355b63f0f85596b5df97f51062d0d6af147a12c0d3087b57541b197060653c207460e11000,
0x1deab5764a800abeb026400809526c3367c860001855cd084050e374e14185a002b7498d555598,
0x2b5ec3f9a056000636ab9d175508004210e38530001e5182f96c1f20160472a0d694994aaabab12d,
0xa1682b380e84a53560005f2b14b4347a1bc5620253db05d9de4b400be5b07c92a01604ac1ca835a5,
0x8381f09dfb841c4881bc62aae7a2ad0497596158001fda0a12b39c40014f548605d613ce9fb0f5fd,
0x905a57e0005e9d197a0e07c277ee10185c40f5e56941988dbcab9e8ab4125d658770005617a7465e,
0x3fa605d6adac1a5681ec56000795ed697062660eab4615d61385411c6a23848006f3207a0ea0d1e5,
0x30684a0eac4615ea239781f770004b512815ad679b07c9de01601810399c558772b17e2122b4a0,
0xf601811e57b46b840198817cac46072a0d839a51849988ead046155d46000112679a57722054a20,
0x7450e3fa0a359c53fd58002cb43f0771606409305095864c407f68e182054657c82860001b07c805,
0x16a92a4589181586c1f073b0771530819428ad2d448db3d8d63ccf83844400193c5a2b0020578d19,
0xcdfb6ac5a00061046017ec056adf218000c19cd7b434282549545da29ab039de16800112a851987,
0x88c070263c16800169a5795ec2b5a03f85a0009959ead5d613856851820e91b06169ed024a088660,
0x4f9bfc9de87aaca6a1675b058168004c45a53d525d613855a5795ec0d1e8680f311dbb9760e04460,
0xc81e8698b90ca047116c31dc4000342b5e84f9bc4c000795ec0d1e86d9bc3fd2d0005ac1dc17c0ff,
0x6da1d68c00ac45aabead5d60f84e154b5a5c69524c1edc1a0e045fb711f03fda36da1d16800c1dbc,
0x682583cc478b8004b5a5abaad5d61385685c69a3715bc819e897a58048107ee53079c4001f03fda3,
0x8d5676adf2778058044b184278410341e46115cfb8a44001a5681ec8d400592d1695e57b1750d1e8,
0xc1967838be185ea8042c910000d0a02b6553fa545d41e7ed6020dfda080da0eceb99616314e14e9a,
0x6a0585b05a000ad735e5839a559da86adea7ec200ca019781f92400c1dc58193197a2e911e57b5a5,
0x696357957584e153ccf80f4868865d01c098f1c40005a5e9c4911f03fd3e92564695e50d1e87aaca,
0x1022b7e5fdc1dc5a068e409c4911676adf20143d805e57b6200645a001a58d5e53ccad91000592d1,
0x1a58d5e53f8ad9400059c996aead5d97599e20001015cd42a485a1680073a981c5c40005a1c593,
0x83805811ca9d0000d0ad7a13ec1dc58197cac499ab5765d6138565d02a46044607ed026ae2b4a860,
0x7e57c882b11800043df03fd3e6ae49a285d9dc00c1dc58197cac499ab52a5d613855ab7ef1a04621,
0x6009842200017350a9218164b46355d9753e0fe97685218600025059c6079677c1dc59d20664e2b,
0x7a9bf11dbb91e5d8382c8118b881f0b29a81616c16000c1dc5819de6a16c1625b0e4268865605a3c,
0x6162bac4589416726677c1e494a98dc8c58001ab6ba8a3d85d9264900164b45a58d5e55d91c0d1e8,
0x72a008110e3f9c15cdc7791eda4a91680347a80569df259dae6a0f6180006b59ea4c5a1810e4ad22,
0xc6993b39debb2e65859f6394e3d913434fa35da91bd435a8da751177f21b1a57b93e5e09d42001cd,
0x9589752cd024d214a54536858001735097583e15a165d218fe4f9a0791e77b30771606874197f57c,
0x92251471f288432065fdce31b6ad6c320ca97e5bb388605285c8e88b996167d8c53913ba850bb107,
0x716068297c24c00161128351518164b45a25d9424392b48a2f6ee067a1e96162b70434795a0a4b36,
0x142549420017c48a064f9c550c0068942439bb7a5a06d91c50800556a85198716058002054653e,
0x49e8c69bc68dd40010e3f93e5d61371dbc7a25d04a0e5a80083515509cd3f93e71ded6f1e80d142,
0x75175420ffc1f20779a63fc007c0ff68db679de9065fd0b1a8812825b07a030ca96cff002138565d,
0x1012dc0ea851987c78ff405125cdad67a911685800143ac6afab576509ad679a5549307b56a7360e,
0x7e5fdaaf396aeaa677147a0f8a8c34c21ed71d0653dc16fb273fc00aa18762573a485a001c424c58,
0x8555b5d596b5df97f54f6ad22c51e83f9814c0004060516ab7498d55358d6618f8555b62d7565ad7,
0xc26198e1c0e542001e57b0347a1b66f0473d25db118b4998762585a49420005aadd263554d6618f,
0x50c004c1084392253d525d9a2509a58362f819bb7a1e9704346d8f6922513d1a62483273b08ce2d9,
0x83ab16b6502b5e57b6af52b1949946676ad62576a4985b2d2847f076f3207a1a60c8be812635b07a,
0x7058b6f1063fc005094316ab7498d553598c65ed56c347a196b5df97f5abc514200108439cd48a0d,
0x47e0d839ad940ad7b567184be805ea0b11f000ff509e34650e3f85a4c12671dca7b60063e150d1e8,
0x490863425952c97508006ec4783a5dc4b0a4350a65aecb996153a5913a10260268043c96d30001cd,
0xa85ac7d6755e4b786e3b0ec188704400170598d050c000a425978290030a43596bb19cb9961a1d40,
0x795ed6960d922516e032ce31b2e4305b142c494861a0f84cd5977216488653a81140c83290050dc9,
0x11058654ff556a861ed96245aa49084050e6151948acb4a11f53d52b117668906716064c1e87a434,
0x81858695e50d26b7a0479765bc4826966ec4410d4b0ca0020d6ede80d0307ee4888b382f05800066,
0x2958e3555f65cff0010e488ff81858329a57958f0d26b7a04796e59098ca001c59fa03419c13fc00,
0xbb110434a5638d557d9747c00488ff81858679a5794349ade811e5d96f1209a5963eec2251043688,
0x696284c31285667cb9ae4c00047daecb96ca1ccc7f6dcb998e49d0d6713000263984260e039a0656,
0x5b0c997e5b08c0a84e31c4adcb996153943bb19ca1d276396a00110434a5121acb8a1750c006b59e,
0x5aa318f2dc032e658688a098e0f656bb332a84fa52dc05a8006b9a83f1a30026747f1247c0088b1b,
0x8765f96da00a40c932826fd9f3d9a8000347a9a388b1b5b0573261d97e5b6824c6fcf6cc19f97823,
0x4c20d6e11f71222700307a2e35a9e5921a84c0006b9a379cfc681bf931c4002225b31b7000015cc9,
0x19da4985b2d28b45645d9a287cca3fd2ec1dc58197c4c18f85687c49623559749d40490de32800,
0xca67573a48ca001e3466025f206714a74c0fc47ad26056a001bfc9de8b2ae34c00063d8b854ff,
0x722cac983e7f4ac05e282b000b45645d97584e158d5a57965d3e11a0d1e87ab2e2c40a83a3c6e1a8,
0x421154d9736b59e6a1ceb2cac549675f2e13f1bf721edc9deac98ae0ce8c328008d5a57951a0d1e8,
0x9865d7280a83a401856a001ceb2d85a499d454ac6b567b84fc721edc98347a8332ba8c2b0005a8ca,
0x985ca0e60e5a908674a1a4a1e6142c805281856a001735aa924d99d5a800aaeac6a000ab5765d613,
0x8383218601750004b9c530cbe3f20e6fdc7931c4001e87aae368df4c1dc58197cac4996a2ad5da63,
0x70641985c56b9068b430bc9f9a56ceb9961538504419a2d5724d63760e2b001086769261528711cd,
0xaaeac8ac00802067282083a49002b1266ad5d9d45d60f84e15976ec05012a0a0e918c7735ca8000a,
0x958fccc16a000347b5c77124c59dbfc6dfb3f07213f30959c4001ad679675a8347b6495f2b18ac99,
0x22b83515735ca8019d7057ca4ab161573265284190e6a2ad715c47a96a59da7c6dfb9307213dbf,
0x6fe4c08c004219d68a9287dc0614a41f1fd4a10e330573260d8765f6d4299324f6fc988c65e08c23,
0x5da6b000cc1f1fd7100045635695e5468ad6fe4c4a000895c58197c08d73a499d45635695e5468ad,
0x18f85687c49623559749d24500de71000679a5796282adc49ad8f14a56a08260de5f1480098560,
0x716065f128675a2a4a1f61573290a143a6d14a0d7126b15cc91f1fd8765f6d4377b64c0d5bf8c423,
0x7a2cab8c52000ac5a8230d249795ed5f1a52791587d9d0c2928897375023001e87aae308da37d307,
0xc1f94229517528581765d60f8565db3aecb9961538504419a8dd446016a000c92025f970794a000,
0x25f96c79b3a5ab99615398c141109ac005d97583e5a1e5d4000b32fe8c2cc00b85138b4980fef2,
0x2ea750029f43510718759994b69274002619aef20a2148b479b399f96ae65854ea098c04dfbbaa6b,
0x8b479b3a5cb996153a7466a7567e76141444cd83371d67fcdc0028204c537ee8ca685e52db73e900,
0x4e742d6826699f8e1355dcdc0021f8b67467e829d5e77a413a30af4032560c00b8ef20a1e98521f,
0x75800ab6f360c002cd6c32480331fdc413626256bb1d49acdc7d25f4a2ceb9961539830c1fb88a95,
0x672e65b97234849002149c8289d800bfeea435e9620d5a7d4e5305bc926b0019266ae65854e5c8d2,
0x6599c5b972348dc001b8244dc4203f87e2d60d76124439869467e823316c2fdfb2da3b9d9d69ad96,
0x146948b66167e823327675983356e66219643423002baae0dc9aeeaa7e3b5394c6dc5b6e8f760c00,
0x825c529d063d1853fdbfa48520d032089e57b5c7cb0fe5a84959c998f8bf2cdfbab508130302d976,
0x3e469740a32800ca42c1860129c000d1edc1a0e0c86180449000ca08de3465ca802047057cbe6b1,
0x365ea306520c0084e15328ca001cd2b5ed8382c186015a800950f329ded28260956e1174fca30b1,
0x24459c497a1eab8da35a9f43cdc529ded20c830018faae155d4ca000ca5d6ad582b020eb1a097a,
0x6242340512815732b1ad67a926753632883b45645d61569635794f33e11a0d1e87ab2e2c5bb83823,
0x6ac9894a700126aa15e625736797585692a099d224133e28c8d5525ea550ac2d7b48300155aa146,
0x801830015e5d483816025f1765ea5720c0020d9d45483000ff32946adcd5c3d9849d5b650ac00314,
0x816025f1765ea5772c00739543d1c172e00550007a1ea6f0a77f4ac49aa862573a4883550f4705cb,
0x6e60381a4b2703500083a09e7051b6960fc716e19a4830016c31c8379e246da6b0017c5da5775800,
0xd40049aa8579895cd7583e9272d9d455ad679a55497a9543575a6bb2483c51e96d8fcb84c3419c1,
0x2b215519f97f6b7355095d58c5343053d62b262dc51e930c4a6d8f4a51c180e06137272720e479be,
0xa059434000aa2b7356aac3d98b45a849d5b502ae659947e4d0ba94c20c0060c34795ed0d58f3fcca,
0x29dfd65083001198092e5f206715cb0019d341466a2afabab1629224b983002b73570f6616249d5b,
0x2489e98d1f9861c0e522001064b9c180e06489529f922000ff72d83aa2b7354837a30f661bc49d5b,
0x6fdb68e639001b56fa399ac0060727479bf60400676926150948b07715bcc82067a17c0d1e5549a6,
0x6d9e47b0a88742cb7c9244c8e918d25c1442a87773ea71dc006719a4429f719bd52e6b001b89ad1e,
0x7598c2a9447dda667de5a080da303304e561dc006a5af46cf77fcde73170510005e5804a4aa001bf,
0x80206615c5605e87a8a77f6391decab3cfc0d4000f01784214b3ae65854e9ac773f11e6fa3d26c96,
0x5b08120c0072a007057c3d1bf6d9e48f9c71dc000d5084048349aa8579895d92278d1980a0c72d7c,
0x7f4178748e15c468ed6c958b67ec3320c00835e38399d6b692615094b9062b4a4706038b649186cf,
0x802044392e6e1c15f1853d2b1a49b6791e77a5ecabd9d0fc2cab6095da61b25a644e2d2603429eca,
0x5198920f07715bcc82067a2f95f03430de5ac5a6abd63ab50e5d874986635b07a20c0020dcd72877,
0x20cff4248e4192e70519736497a983aa20d5a94d20c00715bcc82067a2f930d83aa14d2380049aa8,
0x696357b11a6d922001755da1595c130768c478003fcca2b1467f506535c1b26497a3142380042101,
0x511e34647771c463f96a0019d679155100080203925e87a9ca29e0d78e0e6799d072828f51eab6ae,
0x3d2b16d9e479de97b2afab5755da138565d0316a0d012b7e0e7d0e769a2d39c00b28a77f417a0a1d,
0x7a17c0d0c3796b15354669aaf32aad5d57684e5d9841272a0e39c0023926aa14662573a49227057c,
0x624785cd9e32a0e27631ab57583e138565531ecebb0117eee65854ebaa754600039f07715bcc8206,
0xc18c77f4f883a82b382081ae65854e70506bad22003076f3207a1e90d0c37b5b65356caa146c1918,
0x489e87a8a7a0813a316a705b98fd7a954a00aded488003d1326daca7b0adb7d6a00034125ed5b32e,
0x911adab918488ff328ac519fd4254db24497a31408c0049aa851aad625736797583e15a4aec67536,
0x67975855f4a4a820e99d224f80d4a0980db358fc0d4007962d030db9a435000235503520ce744a05,
0x154ab8350d049795ed536a8c19b0839f408206b7dc13d083001e829dfd2b126aa146ab5896c173,
0x854117ec308b4db3a2603e09d39c0020d55aa0cd6c1f4b8de80d2f27b62dc18db839060820670483,
0x53a60138b52bc5e669174510052dac121f797577460000d1edc1a0e0ca012625e5eab1266ad5d613,
0xa083d0b80036cd63f122003068382c804989797aac499ab57583e13856ec045fbbfe8c6482bb9961,
0x519896c173678caa499d39de87a9187b4ad280f3951229826d5d6adac2b15ea5e079fba302e0361e,
0x625736769220c004051281644571ad20dcec1dc58182e6f1f87a17a7465e83898804320b800556a8,
0x39c000d249795c15f1063d0d66fdb6b7e3e7d1d06c1e328000715bcc82067a2f95f0c37e14daa115,
0x7d0f8bcaf120c0014ad23f0520015420c8e49aa8280e7835e30d6ae941a57b0df6d8f40d40074077,
0xa00a0000998faad5d5767520f8565d96acebb2e65854e141104019a1c2375998268680238006c19d,
0x44100668708dd66609a1a0118001755d9d483e159765ab3aecb99615385044100668708dd66609a1,
0x4600f8ed36140c419c759914b4a0801145d99917889a4114004419a2d5358dd774d8009765a14079,
0xaf2c233abdafd5db0528002ba632d7ae11053850991282005d9d2224600083e13856cebb2e65854e,
0xb3aec53ae9460006311865aec53af846000282ad11528ae98c462b865aec53af81140035597ae15f,
0x8a4d570db2622dbc8307e5fba548e245b8115e78742b461755da5a11400ab528aeab84620f85655,
0xab5755da139865d7281283883000520d249795ed7057c418f4ac4d66fc8378d19be60972a043f820,
0x806042649828aad97a565d57683e13bb011976ffa3192b9961538af1790052c48460000d1e569499,
0x4daadac235941a5794e82b4fc931bf0d4005d57699d36000db488fc3e1bf931cd2b5e57b60e69737,
0x93083002683a228114000d555aa146624cd5cccaa4845c1dc581af95f1b0676b14555c20de87a918,
0x20e266d5184410d2958ea06d75397085da96bdb448445001bdb8970002ec6728749d8e460006fdd3,
0xa55ac789795dd7b4526c52c950100001037a6a8814c0400170401b71714b1700073d705c0001160d,
0xae21f290a147e0443a6d117125220f84f2264a0d538833f226cc1b597a4c06c5ca858e011e57b42c,
0x99e6347dcac48260e61f8365667aec4410d2352c22688638d5b9997491661ec04002ad4a2b0ae9a2,
0x49d24438de4bd2929566544905f5f60de0d6e0838f226255b56852101000694e88a037000045da61,
0x888fc30c45001e87a852c1dc581af95f1b0676b1a49854240463da885687ac312689623561f65ca4,
0x3a22d010006c19da4985419c5114996a2ad5da6147dca8b60d3a8e843845001a26961f834a40c083,
0x744e7829c511400556a851989334040d249795ed7057cac445466f9439c5089063d1856fe92cb03f,
0x7f4ad796aea0adcab40cb99769758c461104352c17000c1dc58197cac5f858e0d439d71700078d19,
0xaa9a8aaeae33c04002a851989676926145c6a2abab8cf170001710639dc137e0d925e843a50678a7,
0x14d1845d104b05c000ff0b946aa8d067435001a8aaeae33c2e0002e0d508011541145c498ff3419d,
0x1ec00419f4705d537e03818288420d8390e678207a09c29dfd5494fa0adc11d76b996153a5d6304e,
0x5e9d65d490001c1754df80e06838f8081e87aa3529c1caba828f6ad47890001c58197c549f87420d,
0x756031860e1700049aa8519896c0904219da485c6145c00173a499d51115240f46d9ec696ae54aad,
0xb8352b215519fdadcd55d70f53d627469ba8ccc0d40078e027447b0007b170ff0b94642506535c1,
0x27000705b980e06241bf3f0e83e2358fdd183820071ea240002a23d3f0e83c4f854a352400063cff,
0xa499d2409c419f43d1226d9e97b0f8c51fd05e1dc6b2b85435001c56f1f87a17a7465e8389880432,
0x5e9d13c20e978207a052069c87b682c9833a302d0365506800171014495c0d526aa146625b05cd9e,
0x1f406acb41852706060d1e5081a5839527445c0012236cf83f1bf0695291da5795c80d05206800,
0xc9e87a9220b1ed9c4905d49c356e65ad9224000632ffbb19ca8d276389c00213856600442da3090,
0xbb03775c47bfe0e96192046e65854ea304e2bc5e2d5174014b234a10017a7465e83898098f0804f8,
0x6fe4c17000405125ccca5719ea499d171cec1dc5818905494f696357957583e13854f83cc347a1ea,
0x6897687d1f240005cccaa499d511155705cc1dc5818905494f69635795365d5760d1e836e5d3f047,
0x90390f5fd8da71b3824001a58d4378a0fe3a83700052419c175606838202a000c1dc58197c5494f,
0x588d56899787d27490de0de0d160834bcfc898a5cc1a059951966569317d21e107d83b8060468651,
0x6c0a1091ceb2df4616926754442115068040005c4219da4985424a8c1dc52420663e155f287c4952,
0x1365d88f1a024078f0230017c5494f5d9de62e5d3b8839320d8d41a0019508c041ec35556a851989,
0x213856580471a049ea88cb10dc000f433a0a8c0b40d954350015253f3109000aad8b84e153b811,
0xa9cb7732e29144216000a499d3e0245ea5e0d5e51b1a50deb55d6b4ab6b3266b20d4002f8b17a84d,
0x3f45800099acab3ad2b51b0f867691016018102707e10851fb31dfda0aceb99615398c1385345d03,
0xdc005d6ad161a5cd9ec8a0340f5e87f682b8e5fb3ae65854e63053a69704410725d7752df56dda4,
0xad8f375e0e08dde134350dd52091a53e228688240017a9782616213856580dc11049e888c0a01e3c,
0x290f81042c80612772b10671a8557aa0a5e0341fa3035000320b1ea0b00006901449226b55c678db,
0x1700044a0d5f1d720c580019e0d57c4aab1ac250695e52ac37001014895c36cf375cad795ed83a2d,
0x4043557024646141ac3b80424001a8aad8b171014895c3cc2375e0e08c005f176ac65dac0ee8d64c,
0x1619e08c245f01a0dd918503b806041aca24595c438ea06800069526460f695e5a0c3d0368206800,
0x19dfe52c8d0dc0041d2f380350018c64ae609000646140a06b97d5c3267608c006c1f0739c5819f2,
0x8b03b84214090378a4197f682b380db996153a95a32ea7e8352e837002ff65ae65854e2a8355c0c4,
0xdc00162920dead4a2b0ae98c246b88a6ff65af55383700041bd22c06430a0a9503458002920fe1f,
0x235662400042037214eba4a2d0fc5c0003783e15c6aec89e29bd292bfd92669615393f4e87523566,
0xc1f97ee95239b8246278a6f4886922003b852ceb996153890bb21509175bdc5c002ff6693f4e875,
0x1cc0036cb38b4307e5fbb388ebfc906694e4e98828400640d565d884f4c13a56d23800170db8b6f2,
0xa48808eca14203f8b5ae88c73bfc35659903c8d55459719d6e08c006499a5b8902e0736413354467,
0xec270772d7b65c0b41a00023148340c9e57b45c6a2ab62e0f84e15ac176119b8976278a6f48840a,
0x959168f19fc68230001a815e3465581edd1729d38020420ccdac609715f008e4d089ea1499185283,
0xd4004649308dca596025915e0ed7c80e065d6219d85708c00802045f03b0f2098865f09c6b06016,
0x95b1ab41ea67d131ae4f0772d7b65c0b45c00164579a287e270ea5f0e2008117c0983b8be564f846,
0x6897c87e270e81897e3c0981997a820759f93d131ac350006072841bd200810185f03c97c1609a3c,
0x180008a621b8c3b8125f0e45c001e50f83d97e21058188f03e0020d4542367692c585c59035819b8,
0x3046460f852830345c180350fa82679e308c230003e0643e0010144a054c97567ad1a08ad79419,
0x30e0d575752150dd6c2cef4c5435001a36b9e78b430bc9f9a54a00dc004203767c858b6920fc35,
0x6e2278a621bd00a202928ec372ccbf7ed082d8350016c6ba2d0c1f97eece23890bfd4e669884e837,
0x919cd4faf416213854090dc0078d1924e02be5ca811c708022934356a2ab62e0f84e15ac17697491,
0x92336b52518b0320c3380d400cb1cd71c2293058001ad679a5591678adae44c3718432804370020e,
0x41d700d4007c0234c0520d1e57b43544a054c5ad6956459c4908c005f2b10d437835156769216164,
0xa2cab0cc3d7f591b3938a328267405810390d5de96d8b21e130d40003b23a16e6584245385312e9a,
0x1a8aad8bac1769763511e4c0dc0044931911ad679671244d7a1ea83a53b8da32bb067b5f2a5683,
0x1ad17167265a84a8497a9ae0d1ed44c4d839cd71e4c12400696357964c2b45c00167265a34a849,
0x345da0a5e0f827806210ec050020d455cd72a046764ca4a9171de47b405680347a9f269da359c05,
0x11ee30de0e96c2c810398822c88591850387f43e0d400be4355f2b1015ad6785c125676460f85283,
0xc1191c5a0f852830f83a0365fa08260e25e9841d67e4f44c6b074006b635695e5932470d1e87a9bb,
0x1e87aae36eda3931c0889a07b057065fd438c85d60f8565ba16cebb2e65858e539434e99a0dc00,
0x125e86ee4c681ec0dd8b84e1597487c691667df201b3601800778370dc000d0307b648947380b049,
0x85635695e55ea4c0d1e811dbb9760e0444d88c0901e3c018005f176ac43583515675a2a4a1f89c1d,
0x7c19183e14a0c0d211131f86b80405000237160601564b4406816025f00500006405124c5758ba13,
0x30464526851851586b80603a0c3b0f17c97e40099a5cb64f01800556a8519850680573a98721ed,
0x6956c5487c421385d615cb8060020d1601a06800b28a77f43a074005489e874197f43a89449b501a,
0x6c0307ed9e6a16cab57583e1531c13a081a00006536a8519b0077270c1f95f2b1abda8ab41a6b59e,
0x10006446b85023002038257c0680001901449ad696ae06b046452683d46ab575018005341daa146,
0x7546c9c307e5fb5f2b182a02abc200884516077729c76a29524f2aab42b2fe1d5da5a5b0545d508,
0x782c6b1ec800c2111004430f96fc68015546d92d791e77a5bc7c1a36991320806815e34641a08d4d,
0xc18d842ea5ba0060017cac602abc3f6a2ad5e2fe8421342cbf32d6cb9ce7036a50140000402769dd
]

private def ch_1_2 : List Nat := [
0x5e2fe8421301afb5fa0182c2c0e29597c0db3824a52e65858e5390d428c14f4fd36806002028f83f,
0x542de018210fecd808d85f0f5018003ed3b36021002ab62e135e01a001bfb780581cc2252ae6a2ad,
0xb1a6a11f40f01d0010c3e52d6d9e479de96f1f068da6536a851916209855d01da4430bc9f97ec1a,
0x8583538d34698927d3147f61d05c1d00116989a60d400806032a5c1b36ccaa0f45d1b6361e47b116,
0x69837001e811e590a2257d2c90dc000757eac602822af734a9705063d0ff499466d9e97b2ad5e2fe,
0x75503fd8f4243751acc9fcc0360fc0740022c2eaaccab5578841252a60109ca40dc34b75e58b5f4,
0x7257f7f0450015022cff63c4a0baab329b55e21049616a50cb5b074131fb5a4645fa019583b11000,
0x63849002d15e2fe84d233fd85a4a8b0ac0d9be9432d6c9f02695aec13dfb132e5355976211b57d41,
0xb3824b99614429f53875760c49c1a93de365dc4500178bfa138580d32cf0a521a95ace092ecb990d,
0x74008097e8042ca103c0ec368c624115d10b8e542585a2c2b1261132e6f8657abb25e9542697e63,
0x795ed6d8fc698c3536a8519895d044c1dc581845734a91d2fbac6af6a2ad5e2fe84035858e532d6c,
0x1bcc1dc5c81e8818c30d1e55f1a6ac60aabca91d204ab56c1e97698c35002073d41d6f1e87a434,
0x858813d0a2869b67b256872ce092ec02ee6436946384900034b79e5b81c17d0f4699160862d0fc44,
0x84c4912400b78447069241985110007a0a77f4497d225b24490003c05c3a8060409c28819ca829c1,
0x625746a2ad126fe0d2de111e5704e73d216b7ce37d116698580017c5fa0315800ac6afab578bfa10,
0xc81e8828c30d1e52a54d519a66a035ab4e55e2620d400161269fcff63ce7c0a16866fe16000aa146,
0x3297884125a50431620a4382032d6c131fba34720fe1c18000734748596c32c58002b1abc586f1c5,
0x191d5c0a16866fe074009fd460dcca4b864001bc7a1e90d1e56d8fc30c4a2494daa1465d08b0baab,
0x81ca9190001902e51ab73554d30198b24fc56db67a596b5dfdc50350001d15a020d5503fd8f18106,
0x161f4b2472001bc717207a20a30cea535466a2ad5e2fe8405819c00540ff63c35180600017e15a01,
0x3a116124001c8490d2de795c1b81067d185b25a6a4a2d0c1f97ec050140081e082b5e5704f45aadf,
0x661c180e065d2c956eda7a3147f596b5c0500126aa146ab5895d178bfa10014498590e73405000e3,
0xb56cc418f451849744ff6d9e97b216252feabaad1800019060ac6af19c053fda851ab735506aa94d,
0xedb9152568723b0c1fb07860001c1181bc717207a1e930c34795ed6d94daa146699895d04511400,
0x42460b303751805001bc395e87a4340c8c2795b63f0c32494d5b2a85197422ccaa1059155fd48d25,
0x49b033fc1d0015063476adcd5ae598aec9ab014caf80600006074058097e15a0180e07115503fd8f,
0x6f1c57a20ac2146735a885aadbf845002025f85680e0770506409bc395e848f0851afeb4437002d3,
0x17a2aa2cba3106245c37000051980607437192b1abc454190f70600821ca85afe169268658f01400,
0x662bb55ac0566be0dd1c4adc7bf91d865900dc000bafaaaa165d173bfa1186590ba98c83c799557b,
0xabefeab445000661c44064df97f5ef6f1e87a5502e430065ee0d1ed6db04637051dab7355eb806b9,
0xe1f932c3086a30746d14d17813e94168d565d884e996238050018c6418e4345a000642a47dac672,
0x6d9e479de954174a46836f0682b80d0adf06988245823806030ec3c97c2695a5c116021597a82e6f,
0x6d9e95d291a0dbc6740d7c1a66c2d14ed7867a890dc00015954b437430f91b926aa1466159183e14,
0x11c4adc7682fe4754a6419da8c4500037101937e5fd541df7b8370010c3e46e49aa8519856460f,
0xc1476a06b7355eb806b9662bb5f956b0159af8450baaa675b13e10b8549d64255ba9395ecba8a840,
0x7c1a66c1164ec23806036949fbee3e08c0019871101937e5fd6f1e87a5502e4190d0307b5b6c118d,
0xb25a66c2914599d0850b6b4cb5b021001954b4371010c3e46e49aa8615b6791e954174a45bc6fd9d,
0x42ccb0dc444ecfb7aae169d6c0dc006b59e5b289b26e1035f445a8b0f201184370012d430f97c185,
0x6c1f40f20198828818e37050b4199d61691084000dd064b9c180e06b7adb7d225b243700185a459d,
0x5b2411d04000300438a9396620dc00086adabeb15fa03706fb790f46d82100178bfa1084c2162437,
0xbecf9ac6afab578bfa1084c371019da4693a1985679235da639847a5b3091d10e0840042d1a32da0,
0xc81e8818c30d1ed53546beda8ac6af0dc0049aa851974085bc71720c1de87a60630c34795ed6d9a6,
0xadcd5aa94d66174b255b7c196b5dfd3ff147a106b79c108400069a841aaf70603ac57e100006f1c5,
0x67691c49623559749d403397f6d1f6084000d50c7c01a51ac953435000ff63c350d4000843710146,
0x5d87a98c3500021540356f1e87a434795b63f0f930c4a698ff63e15536a851974aac2e3297849694,
0x1bc0ddc5c83077a12681aa8518c340834795ed61efb5d1a6a46b15ceaf43aad2a4e51d20448d6c,
0xac6af0ded96a2b73554daa9985d15bb79e865ad77e5fd6af140840049aa851aad6c178841f40a037,
0x7f59d05e1d2491638cd83e040002038197e0a21053d780d400084660181d0d506b590f706038197e,
0x6215f4dc7f11000549f8680fb11000b56ccaa1466c1740b9f47c1500d5c1418f4615b67a5eca4714,
0x4461573427023950e11000a459d1117e62a01ab832ab684a2d78bfa130350ba50e3b94d5b9997,
0x11585a459d42d1a32da05b15269d7e806240d84400123494565d99d54a6198e91a18430e51f87045,
0x795ed6d8fc3e4c3249a6536a851974111a80baafab9e615969ac42e001507170781844b4578bfa10,
0xc1de881902c22a8519875d291c457342d0e76ce55e2134ad23c49891594254840000406f1e87a434,
0x402769dd782c6b1ec800c040c40508c210b8660181d102d5419c180c355f9f4549b2014006f1c5,
0xa47115cd0b4380671707386064aed148d646257884d42c481d002d5419c180c355f9f4809b001800,
0x431256259d68a91a1a1fc482343510638d52959757c2e00196462e608c004352c440210006607587,
0x626e112800458fc2c4aea2c45001ad69cfb1100079dea68034794fb69440001a35b1ad69cfb0d400,
0xece59884d002d159178bfa1084c2e616916750b32c400d4445b0452d28b128f97c84d0ee620b800,
0x54001354f76d7e15a01459050eceaa12733ec2c791ed0e5a00f5fd90c1605627054005e17684105,
0xbb40c620d5a918e02800079fba300ea900d96255031e50b40e001f277815bfafc53cfb1595c3cce5,
0x6391b6a67d7dd770280002824bfd96bb19cb996153aa36391b4dda95e5f70280085658bb00abfe3a,
0x900da918e4359c46da99f5f75dc16001e87aae31125f03a543940a84c24bfd96bb19cb996153aa3,
0x5f8567457a8065e098f098cf8359223f04a26c0a0d0327b684a2c360f2248c65f0aece956e65854e,
0xae06083ea26390d3e99a64937538d92d53c18800036e5a9060000d5b99976215f4dc7f13c00bf94f,
0x13e14621966490d1c80083e13856a2bb011bfe8c64ae65854e638af3e86700284a2c3b95aec13eba,
0x7901368256548f00540053d7e744f0804620c82c7a1ea7b4671c860b968ca903304e5618800356e6,
0x900da918e49d0d6700a00185a459d055890590b38c493ec625e21084e620ec4fb96940368ba302c,
0x598ea8eec4429f1d6e27604249042001274359c058000283430c327b684a2c36892310aece956e6,
0x9501ea302d0aded1cc000d0c30c9eda2c360ae24188000916b3549c7a24b0d0327b6840da31b394e,
0x394fe438d8bf9733f14fa457e159d15ea016765e0989b98e71029ad8d442980730c862a100a001ea,
0x281aaad0c426fe62415676910b9237100a003023950e0b8004950bc08150002e6c01543109c0989,
0x6ede87a4340c9ed6d68b3d40d0acc2a525210e1f0c1fb8881e1765e0780006aab426fe395230b800,
0x369418800109e823c942323a8a09626e5e108000d03230a8b5b04a1762d978307ec65108009be16,
0x7968b06491036824d19f19400109343d44a5b0620ca8b0369410c4c88842001e87a88c2c222a2c4c,
0x14494a523ab94297f6e6b38420001e32c427ca21195e87a88c68d6c88862130f5a5051078000d032,
0xb99976219657cfa505c95fdfc130007ca21195e87a8186eda38696c109343d59f2c289a2c0d10800,
0x42ccb10989131e87a9bb86824c2eff620d56599c539723496c12845078000d0327b68b03694b94d5,
0x515c29d784b25dcf71880041df55dc51001893c2ff95aec10800b456448d78842136143ba441e,
0xa10320b1e87b4420f439a427367c3d0003d95a210242902400064298e8290014e14c626a5ac3f465,
0x6e8fd8f00c96c6518a2269029000f00f578842130ed8c10a567a05a0ca94a2c0d0f4008461832d8c,
0x84c3b0f0cb631f28b2218699f6b818a24297f40db3838a2d4e0c82c7a1ea79053a697041dccb89b7,
0x7800078e57450945a16616911cabaae03d0a578844cb1b214a102c7b409a419f7ca730e40900210,
0x36ff43510a7de8a90e273cba9eee2889a4024000ac2d7b429000320b1e87b6ff63213954110b68c,
0x74472099094595c846ba3d46cae2fc35a196244abb01ea128b0ec3c31a5f89231b394e0a6556305a,
0x922d4978960780042d9d80a167440a001c5c1e0602a025f8568060782c2e026fe5cd7ab4691978e5,
0x780038c494581e07800842845e0328054f5f82c0001e8043c13df46c202159d10f60b078005f827,
0x8097e746018461a0c83b5e213a2e2c0900d0c1f97ee94a26ce67ee65854e4598e4350a304fd4f4da,
0x1800b92ff7a43d002210600796c504413f6680f0000f01e3b01c0084e941682e0000a32c1e7c1b0,
0x8443832e5f866ce31eecb99615380f6243d6698c2d6384d6556097d5dc2b1c1e79ed4b96da114100,
0xd2de7b41a615c1a44f40b01ebf8d653d7e159d15ea013d4320d83b0f0dba2df48b5b00c1f97ee0b,
0xe01d000095e2fea500ab94cb67602869d103c0053d7e744d4806110edb07c8090001d026d514806,
0x504e445d0a3a4b54ed682d01d0000fb45645e2fea501d42ee503c006744380a1f15af20c1f982e5f,
0x740a000095e2fea240a32c1e675b0679f23ec3b362620240080a1a7441e002d159178bfa940750b,
0xec39810090020203d7e804cb0ee6f03c0045d0a2d41d0021a9c9bb03c0003cd565eb8622bc4eabd,
0xc1ddf01800a45871b90c3e59183e14a0c0d026d159178bfa89029e87aae30a65f03d9d6793b67df2,
0x198714390b3840900001009da775e0b1ac7b2003010310155554ea85197401995025854310f64dfd,
0x8117e1ac392891698a5f414ea5e0fbc04090021a191cd82a769ca010f00f0010e42dcd6761602800,
0xa928ba95961942b000d5b9997621964e81e001950246e4318564614a440a32c0f675b07c9f029a01,
0xe4a2ab6b1416b07345c100fb111a0c05e997c1eaeab80ae15a8aec63aff4e99a0ac00092e5182ff,
0xbb00c964360021519ea2bb28b63aff3e99a648af5b82c001f27c0f91a1de2984180604715bf1357e,
0x95aec0d8002a49f7910568056266b10f4005f827ac701ac1f4101a0791e97b1c571c2c092e5bfea4,
0x8117eac701ac1f4101a0791e971707819c70dafd0d800356e6621966490d108000d82c9cc240e6ff,
0xb9997ae1886595faf0fa1bebd5a02b000420d83600178842620f0a97d105c1d769a84d002ad0f601,
0x7043600066c081a616916742b624e3125163ec4a136ad0f6015fab1ac040681e471c3683e83180d5,
0xa0378402a7f684ac178a72dc05da07b00cb996153a1d9a58c1380b42a87638170010939452b7906,
0x7342a001b00ad0e42c0a2a5cd80691a4d7e6159eac4363871143df441989205c137606b7a4e7a0f5,
0x5305bb61a43ddf35f57799a5b09837001c50805208000735c7bea0a714523d0226fe4d0ac0043a16,
0x9284082068288c205e87a434049e50dd96bb14e9584e0990a96cba6b05113c0043510a7eea73d4e,
0x32c5784284886f408049828602a601a301107e5614c000fe1f8b21e624490ae11860cb152107e5fd,
0x90847000ad225e596414031e814c00ab6f6ac04f14dcd829c514834795ed0ac911262113c0084618,
0x804279785311834051e59640b04ef4a3046001e8148e54589611e59bb2ffbd00b11a421180003047,
0x11e0a714520d22d67df40f02880446000a921a0109e5971428149f40d19f8b4470000da2c20828a9,
0x5c0002417192b10a866c081a6169111a1403ccb0240010abaae04f5e21084c2411a94a242eb943f,
0xc36bade7c1c11290611800829c50812e14a8b0d00da5289b958e0fd0d87e2d10d9f2d1677c0dc,
0x5c00624418b041002e5a500d14e8b3ecb05b1a31844d134000d058119168b4610fe8bb940da5047,
0x1144a0781e0006403c42090172a60109c477a1ea149c51343f106ffbb25696486a500d031e5a3033,
0x2c00355976215f504ce11c002a60109c1e1d16c119164ec6167a8ba240d078007a852111c55b04d,
0x79055d847b96940368b082067040b7a8440d56c7784a1140b00034130147960109e5904c0ba32f4,
0x50005e21084ccb02da80690c424156259d0fc6487eb1ac043a500da2e8c2ecbc5b00b0001767525,
0x1920ac361f106b120424ac054231f97f5e87a434049e50dd96bb14e9584e0990a40e5b2e9ac5ddf5,
0x481705c000441f9581a002a4331fda0ace53815966ec045fbba81700026261169cd9f054006743f,
0x6968c118fb681c77a4600b01e0006482b0dac4a973601092e5ac057bd22106a8c034602b5e5251e8,
0x17e072b1ac057172f43ec670f5a0811e472b0607c000d032795ed806fb069fbac430ac0418b440,
0x49417079e87a82c8057e0681c07eb1ac057172f43ee8c681e4181c702c002a43d4151a159bf9302c,
0xae01a2601604a59bb110ba8e2a5940760140029102eab582ad200cb84214a104208206ae9c1ae014,
0x160ab48032e1085284082067050648c56ac6b015f107e68f6743f10a0ac361fae8a980424231e8,
0x80604260a295aec04dfb4408d5c14c85dac070000d22d05dc5b79067041700206829c11610630c17,
0xc48160798ea199d1900f07014000d565d4057cce078000fc425ae1f63a9405de8149c5c1e0a48ca9,
0x900048d243781f00064ac6b0070172912e829c505c007a0527160a2908c87c1c000145e21084ccb,
0xac41f0510e2921f68899ab57884f1208c2107c0063e15a1f12588d50599707d4007c00c1dc114ade,
0x240512542d8502c0b0001f0a80b6150c42589051a8aac178417805000676916150c4252362456,
0x7ecbda341f002de419c105c005e21084e8609f122181e0858e169966710a9654071428610e68dc14,
0x8c0007821c2aba65aecae14ea1e56965fa7ec100400084e86c481e0870aae85a6590aae25953810,
0x409232607a97a5f07c10c4948619928554e08f347ee8d04410000faa85c9b89b779de9cd5a95c1f5,
0x9341f4d5453781f0006952e6c2541f001fb6a9aca9829178b59826c67ce251417000347b41771707,
0x6b0235c1e25ed4b1225b01c1f797100cc07001f59b17b08c0001e1d6801f67e7d7dd7707c003d9bf,
0x95a595012428c88599f56cc07003125218664a153554e01cfaa85a95c02301c006399ba04170468d,
0x97c0784e86c481e0870a4285a6599c95940490a3610e6599f56cc070000707821c290a65aec67179,
0x6259e5fab105160ab481ac1a2041e87a88f01dc5b2acf8c9206807879007002067050248c981ea5e,
0x4ec14000a6806040a03997c1000066b4d2b02c0002c66b4d87c450e4ad0b0aa91a4ca9734a480604,
0xa5178ab4140b2018117e1ac27ac51697ab02585c93460681e472b0601c00715f0042210fa826799f,
0xb2003010310155554ea8519740180901d9502c6e3e50c6fd856460f85291a0c0a034cb03d9d11ee5,
0x8065e0f02697c0a002b1ac05c3eda0c05e497dc727e040e426a92561680900001009da775e0b1ac7,
0x18c036a46390d429961394e02c00654f9431386fd9183e1432e830340a02611829cd024005f97a,
0x138b517937a651452d8e6b1cc6eaa47cd77974127a08f0323c05c00bfde87a434048307961f0dc0f,
0x7a1fd2eace53817001925384e2d45ea6517451ac732660780005498a40c702e15956ec03d926694e,
0x791e927e04bfc1e06c001920aac4a97348180604ac01a7ec57bd221a301797a56bb01ebfd0d4400f,
0x8554ebb0117ec4ea3299074af401702e9e807c0097a565eaec045fbac6b015c40bd28c06c5c3eda0,
0x1001f086ff6421508ccc67a9006c003eda07932871e8c02c23001e87a434795a0694fb084006498c,
0x2a4818060443109069fb62498a325e95aec07816bfd1003de87f4bab394e03c0006f2f1b189ac6b0,
0x538ba1404b7ee5b0bc3899a1f6901a00011185fb2e94e5c4d30580032c8084214a107906c6482817,
0x780042506c71d8491ba05a3b06df97ec1a0be5f998386921f058002e83053a2d34c465c41b002ce,
0x9e1c2748f706df9312d7538160021f0c1fb888111768b07c0083e8397c0d0e6a49c0597f5a40e21f,
0x400f78d0505de5d0a80035d828d023002ff43510a7de87a5cf0d0747b48ab889db601607da49b8e6,
0x178af52d003dd701208d976225ddac7882c00034cd1e57ec1104e8ba90b517859251e952c239e1a1,
0x538b50c82a09e8404412139fb975142e9ac5ddf10a8007a1ea0b05d68e600c800a328b0442f000b5,
0x17c63a790470c0b00033345993b4ec92833001475246d1a911a81d90cc00632ed83d8e1e4c564a55,
0xb600b9781602c000982705684a4011049fb31e5b2e83006c0b53a1f74a5516da43de6e6e83355d5a,
0x20601812b0866ec02e130b80d04e8c02c000bc2abfd0d4429f7a1e9639cf0d074795ed22ae22741e,
0x85a0941e47b2ff4edc7659906714e966a30318ea250a5059f610d97dcfd6bc150006482ab12a5cd,
0x9e0106c0097a595eab1c06b0681e41e2ef6390a50488610d98cc160021084c7d8058c5f827ac6b0,
0x981b852843144ea650a40d8e25ea3bbde47b54b6d4347a1ea6dee35c1a78cd675dda398c160007d,
0x53aed5e832ac6b0102500b13b1180900016bfc16001e8084347b499beeb10b800659906721553816,
0x54000b8400b00f001956450c02c00819c10256003d383e18902c150b8166320f8547964aec0be55,
0xd2de7b65532c7d06e04178b5bec5d07cf8bb6ee52eb1690c563ab003e78608237c4c72e9fba9013,
0x34df99e0306921f05800ba8c47e4f7069ba8ec160018c83e15649905380b091600805241879a128b,
0x245802014a840d1e57b4cb1f41b15601811383e028bb989276ffa7de973dc6b881eb601653994,
0x83e14a0c140340d00064ac6b00599502e144e01032e2c886110f9fd7343ab5e6453a97141e85c016,
0x9a5f05800435100358e0580d0017e15a0180ca9705320500008440bfc44625387c2f468c575b00b,
0x32c7d805383e2ef0a19c3198e42941365843f6333100d0019502e144e0108b2219583e7f42780c3a,
0x79e786840d00047aeab8b0c0971414ac6b00358c05613024000359664215538165802014a840d1ed,
0xcd1f14001b5e57b86d4b6dc14001c5080f4a128b6fccb06c5e9354b035ac3be7803400074fa2bcd9,
0x95419094c78b4460360a231e9050fa0568b1781d52d796ddfc034000444e88c1d6268c054002e9ac,
0x465b88d890bc3355d5a17c63a790470c110018c83e138540b64990091600714e150797e5fd0d1e5,
0x7f62dba8191654e5305bb61a43dd2185dc2731ba2748a9ba70994800e6199e25f06e1002e8422046,
0x151f9a12ea32c1b5394c34da485e787181600206828a97348c38a01811e87a6110d1e57b454205f9,
0x2e143e50c8b0101a03b81219bb81a0010d440110599502e148b03b806040a03997c160016007020,
0x150817e4cb20210a1256138120990a96cba6b051034007141a091600828432c7d81219bb81a00195,
0x61c096743f1921fac6b0034d565d5f5bcce02400aeab8b0c0d059966414e06a06829cd231e884619,
0xb08ceaf6bf576c10340000402769dd782c6b1ec800c040c40555553aa1465d00601efe5ceabab691,
0x205f90490d44011044006599053a1932c80842849584e0482642a5b2e9ac14412000d565eb857ebc,
0x2e2c97c39058000901c418f40d022795bf358599341600214a100b0801200206829cd231e884454,
0x6dc11001c504816845cd81dca75604418f40ecd68b21e3f9951242b058001507d7f6018102805995,
0x7348c7a1e96320f84e15844347940b1e592640547e5fd8b4199554e118143e815a2c1d1797952dfc,
0xb2003010310155554ea85197401807bf973aaeada45870259d0fc6487eb1ac00daeab8b0c1682811,
0x50140018c83e138540b1e5900d8143e2fc0a9890bc15000cb2028405c1400001009da775e0b1ac7,
0x4c000d8143e219bf0d6489906250d442ff7a18e0d1eda907804dfb8c4bab5d4e04c0032e1085079,
0x7b6550b4150019502e14bf0cb3e0140006482ab1034a973601ac2ba846b8054136540b852fc32cf8,
0x46d0a898b20228496427058006320f84e15649900bd4ebb415ac6b010029956601740f054005eafb,
0x266b15f8565eafb746017b65e270a90d1ea099221126303a5403800101a0791c727eef8049c638d6,
0x3008a9008000f9bf1bf3ec5c058005f97a8065e298f07c815000f8bf189056ff659906721553816,
0x624e3125163eee1359a0791ec899c727e0198afd97808965900beff6319a83d925380f2bd1b02000,
0x6c2e303008034428500a02000ae808ae0080019502e147ca5f0ee040e40c0000ec0815ac6b010016,
0x1009da775e0b1ac7b2003010310155554ea85197401807bf973aaeada458702411819c104c2e,
0x7140a031f40280000402769dd782c6b1ec800c040c40555553aa17401d73a4587020120f0288040a,
0x244cb12621844a6811cac180c00001009da775e0b1ac7b2003010310155554ea85d0075ce9161c08,
0x5197401807bf973aaeada458702411021c50480a6c064ac6b009052418f40d022795ed6fcd6934f8,
0x6540b052fc844fb3e1cd04207885b8060918f00100001009da775e0b1ac7b2003010310155554ea8,
0x775e0b1ac7b2003010310155554ea85197401807bf973aaeada45870241102012029b0192b1ac00c,
0x1009da
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1278 78 0x1c0000000000006800000000017ff00000000648ffe000000000000000000000000000000800000000002020220002008198000000200208088808000000000ce000491fe4b208028900008020100200004100000004610020000542400002000230020400410020002220000042208800c94800000000000000000000000000000000880088000008880088000c8000800080088000880888880a00100208082000080000000080000000000000000118088000080188010188800080800800880009800240002000000000020880aa1ab000000044000000000088888a38b0000000010000012450800410430033000000000000202000000c6831a0080890046008c290c900905dddf9dddc000800030dddcdd4c40082080282199999999802082082085555444044440040b2c92c32490c8a6822037645cc08888808120165924920965965925864924bbfbbbfbbbb9800000000000000000000000000000000000000000020000000010010000000000000020000000408008000010000000000010cb0c30c30cb0c00210020a30c0404444445dc9d915dd84d5d54445449181008015d4944004005804000000400000000d45c5445954801108248020191f81391c44c4001d0585000d458500000484003fffffd7f5f78ff3f05107
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 131, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x5a1113593a77d3f9d4006b5ba599ba00192699b7631636b274001146cd92699b76316b6e5b50a273,
0x68c0000da86a56e00c0068dba0a1b16d5bc601a86a56e68c006d9bc5a5bc001ce2e0ca58dac6e18c,
0x163381625e9ab6e8006b1b07d4156a18d628b66a400769ab76d6e6a00068c03641a56d962629ac,
0xe56c708178ce780018b644b79dc00679864b932639c9674226a276001c4721a976c00351ca599bc,
0x55cd39909443a6198a7900166768d73de2b6358a725644fddd77c1a3802279c2e4e96b040d38c5f8,
0x5a1bc76d438aa769de786ad8a308e05ae7a9e4c96058844ddb000d93dd65199e79e8004fddd77d3a,
0x641da6ac7d6b5669d80076d826c5b40a1ad58d686f20c069cc50dd25996238ddb001ba6b1b06d1b8,
0x724e01c67b002769e19263dc96e9ac6c18c088e06a18a9e0005f1ba381d9589ba001c7445db9e000,
0x8ac1a9f400310e0304501c5c55954579e2a8ac3906a315b5c221c198cc2787c64221f89f00063d8c,
0x8cc38635c908a54084168e16c000751ddc99fc00020389543800181621139f80014071716315162a,
0x94032555e9a040059a7c5ae7d308bf9fd6479c1210d6c5b00050d45722800022a8ac1a8c56c70819,
0x635c4726816798667532a04009de7e2dcc9672793fcd964d6599e819866399265a040095d5452033,
0x3656579c1210dde0e1e14e53a3ae810019ea0a7e4b8ff618a77d4c3612830018b644c337ca7a0800,
0x345e44e466002798c61f0a285000c2380665ade79e565366840027c5ae7d308bfa06839de7e32679,
0x6121f384285ae311980030a83a14009dcc99fa8400284628501c6855acc4305655b5c279c3f78466,
0x71d115a0662d9cd59a7c9f56b19800a022a5b28119a8467a85140717258e9f92e3b1864e9df7d53f,
0xa0566d4158c5f85b5c221d6c0001a6d4508c56d7083f21c197e2332202787d6c001ac6c1b46e27b,
0x6192e4c9913857b41e5725e7d0016d7083f21c277e233220150661a9f0009ec71715115b20c8662b,
0xa0451711c99f6869f4006467e9f800324b76117b41e5755033936860007e058233ae324ea810019e,
0x5ed0b95d1325e88000c92dd7b99e869866399265a1c0095d540ce4da18004460a9f231158808adf8,
0x4f9df0ce504e5363ac33002888c56d9f1c28643f09c198ce88000562022b7e281a1d9e618ff384b4,
0x3d96b15a31a20005f0b86dcc43817f58861765cd7e568a00c18aa7e9f58f711c9a21024726195d5e,
0x1501e7468900162765cda011c4f9dd77c2e4e5e83ad369415e0ca885c1618c64c2000a93689000c1,
0x77d394e8eba2800a24b6308e0a027f471e84f9dd77d393ad36940322fc560da319316b0285f93633,
0xa24006b1b90a1b16d433421149ce6195e6296137a2a897258f738b83bd6b8c62214433002649693e,
0x199b758db06e16b5a1bd6ec280cc009d57f1997c310e018471715f9515688a96c304660027b630b8,
0x726501495e92e4d0b85a08de88c832028bfa21625e96177a4c4f96c0014463dc4198000ce8971d14,
0x5ad0c8c66195c564dd6c511c472147a2061202085b0002d8c22fe7f1d1e8a2000328ef8893650851,
0x95256035dd77d39169dea2c0008e38050167ea8d00080950231fa383ad42a30008c6082028b0017c,
0x324b728d573fd1b65e8c0019e638ff3852028d5934a8e00205a2d703656d70827129e88cc74a328d,
0x51e7e7368b5fdf95a0d9a3231200517e16c0016d7088709c4a7e1e88ce8ca340d77c740fe564e68e,
0x6392055d5934a8c000c99dd574811065e8b001b90a1b16d56c2e0c438144199c4721cc5897a18545,
0x1c450715c95154774a0558cb83117f7e5683661f0a1b18c67e5b5c221c27129f88cc0d77c3fa2d9e,
0x5f913a44005128f7128f000b79dd7b67128a40006798e3fd204a25a2628f001354d8eba380058861,
0x2e93e261df59d574e648a3000a4282619134417b968df26292001b18c67ea4282a3e22145c481186,
0x382806157c5ae164326195e629628aa4428069ad7ea185116632942a49916227e44d108497b9697e,
0x59cb12324877a5a24de09610d5695c115c333d5b7800095e58960004f9df55d39922480028c2d8c2,
0xa01858581a7ea18511663294278290a4a58619075ecc337ca778000645889f913442125ed7d5f8ba,
0x6fd6c0016ca268c6d4286b64858d682e0e0511c81c54787d63001e0184717160551e48000b6308e0,
0xff4a0a75ecc39200068d63739d9511cc588b6308e09fd857e81a6c67ea4282678ff4a15029d73,
0xa30b79dd7b4a11365e910018e679283857ba30002d8c2381b6a018585a7ea42829219c30cdf29e89,
0x14607a5277a41814a11365d6c0018e6197e44e94001cc7e81aa4c006d4505ae31a48002e1447327e,
0x277a45812dcf0672950012844d97a44005b226a2471715c951dd6a4585a482887d704aa93510ef,
0xa5c0062871141c57240351dd6a496ba4d0c4aa6196144a558e61a91441819693e261df55d393aa96,
0xa292096898a6400a097ea4698001cea556ba08a7432619629130e62a299c4825a26295000ff37d9c,
0x616962d8c26da80859fb9fa97a55447d46279e989dcb7a459ca650c5add9599642fe960026196262,
0x3fd207e8a428d3d354eb1ad3a8d29b0015777d3e01e5a962619b6399b93d4126f40d05454a1a6800,
0x364f95b5c2229280012a429fd5c137540d987cf992d6d7082807c8a7ba9c002772dcc9a691065d84,
0x51e7e00dd681545a6d9e638ff4a0e12917e7d58405510a68ec3495c565e14ea9ca668f9610c43570,
0x96a589866d46a6e9bd03415152856c00163589d958c005b1b06d1b8a58b838144711c87318a1c450,
0x720ff515fd29cd15b28f992639625c4f93977e960026198e6300159785574e8eca3c004815978539,
0x2915ecc32dd5ca6d7ea6c0058963735c6a01630012797696738b83be045ad2a81c51a6c005119e,
0x48c97a70003fc9798516a74002e0f0670f00018e71144619ce2e0ef8116ba017e4326195d2325e9c,
0x29e9f00291a6d7b58cc32dcb6308df29e9b0019160691a7800a6e9c2dd7b3c1447214541a9d65d07,
0xa765798516a8000639c451186738b83be049a96b5fa694326196262a2a669693e77d3955cd13a8d2,
0x6c14458cef30a82a70006b1b90a1b16d69ea6e9f2dd7b3c14472145a816349e9ca6c003818567209,
0x3ae89000b83be126168043d3e77d393468958df56192c44098a2400a26976c295a24009dd8ea7dc4,
0x29ca46892dcf0511c85150f4f9dfa2d394e8eba24005fa895119e720ff5150f4f89877d204e53a,
0x6d58a6e428694006bde068da56d9b249d696d5286e4284a000a6d2849e89a79b16d0286b563781e0,
0x65e60610ff97dfa28ca43acd55084c42e586c92096a5ba24004f53a8d1b20000368da56d9b26b969,
0x6b1b87d585610c43811044c7155ddc77d957595a4f96896a58984d946965111e7a24005f17b38113,
0x2955f17b38695001b87d568614d938565291e73e46759dbea54002dcc93c1445fdc851d4544a89,
0xa4a9329800310e129184a4dfa6d4508c44d3661f3e5655b5c2131eb09c4a42ca65568d942564d4a6,
0x44e6097e959610b5a9be57296a5400959209713e77d394e8eba540096a5b958001c5d6a551329985,
0x35947a54005117f679c83fd4751506449fd4dd9d54295298e06157c7d4a6001ac6e57c0a1b53857b,
0x5f0e0a24ff48d972980025ca442cd515e8900289298a6001ce2e0ef6157c6b1b8a01fb5a1121c5c5,
0x878288c6821c56971a9b000c2a0a82001635f0e0a5800a5544711c851506448a6638b79ddac6e57b,
0x3858444d102629f001ce2e0ef5a16ba01c65a5668c62f0a29c00277639c472544738b83bd685ae80,
0x51dd65a0d63661f5117f0a1f58c6920556d708c49502712a8da3400a71445fd9e721f53fd456150f,
0x968a6000b73c0f0001445fdf5a8000a369ca7d445fdc82ddf55158443d134412c2629f00071141c5,
0xa59ac6c1b8a6e9f2d8c238297616a0739685acd651dc83c15029d8630dbe44d106716aa649846258,
0xa1ad6e5634487175a1f5a0a6000b8a557c6b1b06e29ca368d000b6382806157c6d2169fa96000a6,
0x66a9600018089b5a54006c5b40a293061b96e9a86298344a8d000a6a5a8d511c8731475167e6c5b4,
0x629561231759fa134d987d6d7082712a330fc0d77d2055d5934a9b0019e65d959dd13a6400384ff,
0x2055c42dc05583170c2d03de87a42770955216518853529cd1a7000a64e1a598b5edda6ada844d6e,
0xa597b769ab6a1135b97505631429fa134d9a71fd541be570a73456c28cec509b2a70002c94d3e5be,
0x1d4747a29f0029c2dcc95ed1365cff28cc5344eb32d426c92055e344ed1f1d4747a29c0019e384ff,
0x354738e0270164ea8c0015c7f354810d24da8800a7ca33b98d769a81592920457356a1000c5344cb,
0x388b30180027c4e124f812400275052654c2bcb07c0990009d285092740009c2e93a4f0180600034,
0x4ed398d03b0013d6ca64336629b565438921109670c067a2330b4608dc0794c994644940d090ed00,
0x5a1f9018eb509b247d3b8d15799a629b50e9ba6f40d05454a1018005007ea8e4d0ed1f9680601800,
0x355a8204060025796154a8806668a3521ab32d5d5c6516f956018003b9295a446765fa12cf71346e,
0x1ac6c2a0a6585056966a03b0017c3129b6e4286d69c638b73257b99ea144a2e0190742d9715e96,
0x6e16b5a0d651dc57202250da87418a5a5128c5660a22f018005117f711c873147a367e0edba01806,
0x2d8e06157c6b1b06d1b8a81ce5a0d651dc57202250da885a7e3c2976740600006738b83bd7c6b1b0,
0xa79b189a120a1ad5f5da6ad660ec003c29729e82674c3a45da6ad7b6c1b85b9665ad2a0ec0029806,
0x679f59203b00277a41b8a44491800049d8d769ab6a16e0892a7596b1380064dda6ad66124007383b,
0x3543107c3493c3400261458990019e63a481b800631af0ed44711c8a4db16d547a7a9713860a0a98,
0x27400511c4721cc7e9471b8b73259c5ee912665755148a762ea892b5ac4d764f75c55f6f95c2adc0,
0x9865727cb0001cc859432bc00a5cf0520a7675be6ad7127c006be9ea5c34738f05ad9d8c5da6ad6e,
0x199b9699b30a1b55ac9d000b6308e06143b6b1b90a1b16d49d2be7e2c066699bd5ac3b001ce5ad0c,
0x28cd10d0006798e1b8ffa44d16757b6acc35895c8965d5b13da3e6498e589713977e3901c6e0018c,
0x1c8006b1b90d0c8734d45b9624aa2149c4d1c8d9215c221c27064d38e1420d0001b8b73259c3fc34,
0x6c5b551c341c84e2c2901b834001b87d57d769ab598b0001cd3516e8c56b758226a18a49d626f1b8,
0x6397ea44720028c2dcc95ee919ddb90a1b513927a846e001625e9ab138006149d6bd44711c8a4dfa,
0x63696679972de776692c0d00049da9628506a12a054227e9d61361f3656d7081909e330343f77e8b,
0x675c4811436197e48c72001b48984e1b8000d1b731066511c4721471b9ac6c1b81c9bc2c0156a183,
0x618e2769ab598340018a6757d4b204638e2001271c9da6ada85b92a5ad706d4d6099c551cb30018d,
0x731d250cb3000f03fd9d2cc0065d994411395a5d2c0006be9e0d1ce2e0ef3c1852cc4e6b1b82c143,
0x275b70ec000ec6e0d0b31989d6dc34001ce2e0ef631ac6e44e0a1b55ad0c4aa61961696acb02ce7e,
0x7161e740265d9a82bd8d06912861663e0000edce2e16b6d58c6e428388006cd0c98657524b300066,
0x34ccd216210a0186b5b96a1bc629120d00021c8570885001ce2e0ca5ad706d58553cd60a1ad31547,
0x40000699b75d99b6ad000014e511517f4f8000342cce26bd4e3e144545c8730b6321cd3514753d6e,
0x17f40274199000010901951400b640000699b75f1b06e16b5a1bd6ec2842400401513e04e6f1b8,
0x6798e3859a5ed26400009d1090d0000d100738b86157c6b1b863168424d60194e51dd05d1767ec06,
0x5eca39e52e4a586611c8121fa3e44c458002dcc93b8a33b8006291280d8385e7e400b73b99a40000,
0x9726097d16001006a1169fa17465b50a02687d000013f251dd530000881571519000ee678e13b18b,
0x9f9817311399d86610ba45a1a055a860e6097d6c962639926566c0096a5c5b0001310b4a6582ca5a,
0x524854384479d4c401b9828286d59b3b99e384ec5eca3611294b92363857725833e5a814c5300191,
0x6a4003b99e384ff3b0a36980077e3901d000015152cb6321cd3514f5d1765e16e34e113050a81965,
0x321cd3521183d6e819004e939699919f9817311385d86610ba459a98c4286b60c5a116000855c0c1,
0x8c4225c0c18656d708192203f87e3309df000018099c56f400645884b913655b2001cc8a94369800,
0x6a16e055c5722a250d2944897894006698348e480018b44d847c19a6292689400769ab6a16e6f5b5,
0x3b03f7853a458002dcc98957b655ac6c2966a1f0465f0002256e60a0a1b56111341e5755248769ab,
0x6ada85b9bd8c5f0000c4459a66c9f067a96384ff769ab6a1755416e6f5be8c4a75c0d1304a35b5c2,
0x8c55f0a20c069cc8a9408e81d0824902637045dd4fe1f8c02204400699f06291260d437d625001da,
0x4400045ba76dac6c1b84b5bc50df5465836a011001165f1ac6c1b46e16b5a225321cd3520f5a50a,
0x14c00445c74f453044b6308e06997c6b1b06d1b86ca855ad68a5cb7326777c19c9e52e9e984659fb,
0x3b99e618e13b17b28d5744d291fc8115e4a3615a211c2484872890e21c002d8e0545160017c631ac,
0x6e087002038460f42a0666135525a8408266d53d52c226b1b9400879f9d385d786a59b4394c21c00,
0x6c1b8089bc69943719665a4d7591e71a0c13de2b1901a7e2312159800151321cd3514f5b887139bc,
0xc0200702a8e1db000ff4a5992696a8f1db0018a6a026089b56e8006b1b0628226a19b0004e9e1ac,
0x25e25000b73257b99ddb40a619626299a5697e6044d2325ddb0013d76ca33ad3a77239401f902649,
0x12976d6a13036354f72a1536fa5c001da6ada85b95f151db8a619056480019e618e13fd7b44d07,
0x9e5e8408324e28e9425c0005830648a599a48d848665c5a456764f75b5c21e45406654058238e248,
0x764d79825f970f75a1f99e93d4013a55ceb99263961395b2480011c40a619613b5ca568f27a00079,
0x818288c458214c104400699434490666dba6e4286c5b59fa252dcc95ee487c231a599a5a45666523,
0x885a809983000ee67986385255ec87000349d57f0458f711c914cc44588766248734d480d6e6e9b9,
0x74e7e3b99e618ff4957e976039589744183000c460e7e3b8876b1b067822a59a860c0074e176a583,
0x4a96b74e7e3b99e619254765d95998000111b9084926195e5850cc8734d45b92a60d8c6e4286d56b,
0x4c49e21c003b8876b19e61a7b496035f8870018c14db99cd0849226986580a1b598943a28c873569,
0x214c1920004212489a6195e8e50d3732250554876467e605d385d1357986610c12e8bd5c0ad4a92b,
0x409db0028929113355849821997c4c76d0b961605b2564ee3c76c00736031c5b90a1b55a63181858,
0x58305db5a456149d98ae4b5b5c20ba540641608e3876c0076d234a5841fe19130d520687a1a61,
0x8c569158527660248d13a2452001849825f9ea5c866025a202001029865898a5699a7a00281a1e5c,
0x639261480063dc472583661b7310875fe48a01a6449061c5ac6e5370a1b16d67e894b73257b99ddb,
0xa599e664b7669844b06e00052738b83bd8c14db969924898286d543a01c49f96b7f9f0634f05f99d,
0x1608530583000b7326776115744087000111b84e6b1b06e18c6f0b87f1a663dc4725199f94366da8,
0x931982dcc99dd578f175580f560c0067986384ff4758b2611366000735626c1b85a566874288c621,
0x1b73118369a807190f589ac6c1b46e13b4f9df08a7e599393ad3a40a6195e8e4de4d9400a5555d,
0xa01626c1b85a5665a22f0a231885a91b8001486e0cd98589ac630b863dc47258314800735c6a0198,
0x76c008190a6a417709374d631092500a08c6b50b5a155305e9595db0019e6198e4b983000334b598,
0x6d56981a316a5f00012d80d45501c860cee6467e6052685e3a44d4d610ba76d695b9b584c285a22f,
0x55ceb99263960a34e4ff5b11b6565f980eb000c87361176df00a1ad6e5681c5c58314506a2a76c00,
0x1fa4d1f800785007c1f98c568141ac6e4c19f60200028069ad831687f8005c03f708c15b5f00013a,
0x69a807f92da48eb000c41b9db69a806c92d7f9b16d6024ea25678e13b0eb1b8002dcc93ae2500080,
0x5ad683acc8735698c4287f9cc8322a515407163a1c426074208bd664293757e4b9242f0263714800,
0x8c2e3c0ff8e15029cb405df31f8000d0a614c6e000524451471c34046755fd3d1b97c6b1b06d1b8,
0x6b1b96cd0c98657960ca3bd630a1b16d542a3937a012a2c222449692007e145c4725d29364b3467e,
0x825b34326195c289fe8e4de317a250158322fc6e000520187e2e1b7199e0298520006e4a18c3889d,
0x6610f0a1b16d6505753e7767e2fe975b9485c6316f96b571ce7018f7242f1f8006146e4a18c389b9,
0x6987e0d2755fc535f1ac6d12d6ca839dc332ddfb671844b83300124452734226195c33631b9a3937,
0xd77699d64cb73259c0c92b5ac58764f757435940320016a1fdbe55a519383209de80c800a006e,
0x5c5be29cb76717b611250c8000c8568c56b76571599be5715629cab702512dc3170d555ec0f7c432,
0x148b6308e00cc0669811452734226195d8c6b1b9a38286c5b59f89fa5d8f711c9521434903271a09,
0x736936d54f5a62134ccd21433001ce359700cc009cd08986575241100006046734226195d4901800,
0xcc3414d7c6e1520d5512d9cd5d9c7616a00cc00738d65a035000b304585389af54833545442d8c8,
0x274005e16884c7e000287f9b973071725831b800538f81990f589746b071758520013e4e5df0d000,
0x5565a2f55c8fd715bd29298009926527c001c5c5725457f5833ba776051399e6097d6c9626399265,
0x9410e248a63b99e3b0e128d845ed2944c7f15e4d3e4812d0006467e605cc44e67619842e89f98e58,
0x49a178ea676114d065c227e632e96d9884c1b50e7b0441f8006b1b9828286d56942a06525374d5a9,
0x928b4001625d1ac744715150f27400445c74f5748447e2d09d44a03515407221a60cee9de7e60513,
0x42a06525374d48540a504393d248a22d27e29a17148003b99e618ec38517960a35ee5a4a5211fd5a,
0x2154e43c7e0a1b588569018006e47175a1f5c07e0017f1487e63dc47249d846031c5ac6e4286d569,
0x1c5c9a46949dc3b000b3549cb359700cc000c8060ccb86dcc445951548c87354f33434148b30443b,
0x5ee91a253148d9727400321cd890340ec8d5c1b17569ea50ee148004a90c986585a5b55b0286e65d,
0x962619b4c39b95c434a14fc9a101dd46a53251582f8c00f9c2228a2001049bd0341515284a1000b7,
0x72547144c781d420ee3a4f9dd078a2001cb75547714716b1b90a1b55a52a27586639134417b97656,
0x4f80796a359928b6198e44007001cd74a802980049c52a01d241a00a78a25c12a5a5b50a1b91c5c5,
0x4b0982f80094a4c5755502a4d550d2398a72d000715c951cc772cd6815425c23a432619601e77662,
0x34400a010f4f83477cd12d0c9a2d57990b4001862d1618bcbe62c3730d5c29df44054a2d000a4510,
0x55e58986443490c5cd5c4cd0d268e00016b4326195e589893792c2f0a4b43222d3b8346398696910,
0x4eddf3acb732677671574cd7529242344006198e2f8eb000c83b8346198e43d1f442915013f77e5a,
0x2d0b4000b732677380c83b8ef0028043d3e4ecbe77d9755d335d4a4908e0000d172dd53828043d3e,
0x1c7134400589ac6c1b46e29e598071c422344bb838ef61a945f9d58b50795d704dd0c92e620bc29,
0x4363355d3f4e89a0751a5308f341f45413c3aa374d45e936530288f000bb288a2001705acbb3bc00,
0x4dcd16b1b90a1b55a52a3bdcb75547209c563a4ba45100bc2e5ee5d30e56962619b55c565e19b8a1,
0x14a8041a00345ac6e49d0ec00320ee148006188f3205289034a503b7561e5adb50a03b0028041a00,
0x1e8557152a51dd687d7027400018b6626808008f000b449ca20ee9e6c6000a1b9515c51c43b0003b,
0x97e602d00031cd6509704a90c144556d561889897323a01db90787d92e4f05420860a2001b10a08f,
0xa45105ed847ecd1001ac6e57b0a07d6d6912fc747a02c1d5e20d1de1723b56a465a90b960975b123,
0x5acee00261962625b25b991203a8002dcc9a68d19ddb92d07d2fd5d94154986639b6649b8a12d000,
0x3b92a430a22e56e159b973d4401e24626943c007000a22d18e67a913aa5d288005c21f0a07d6d4e3,
0x30989a00af4198588ca22dcc337ca701c005ed84a452341c97288006407a715c95154741a0575937,
0x5f89d62612a314461693274007323a6181e775104fa5a2740049c0700db6640070009da7807018b6,
0x230b48e81e7753e9696c4425e9809d000186224b44041968984bcb40009d2de775ee912740063a91,
0x715c951547815d6195b16d0ee0a0556e50c986579621f585379495e554cd5089d646915ecbd3015c,
0x3dc005f97b838f7000c337ca737c006469e685b16d2912357b4326195cdc3ed485c4a76fcb40007a,
0x716a240d1b4f9dd77e4c1680a4be4a568360025a55ddf4f903000ef5790c3fc0037cf7a468263a1c,
0x6e20e598622fde75905a002776b1b9871e8a217b0a1b51d16e41e57960de5513725c36940ff72d47,
0x188008b2096145a000062d8c2625cca00a62bd44614333dcb7325841697ba46778722c1d4360d800,
0x575be2f0ab264006d1b81a504001c643d3e77d5716a8b62e6498e57a45544dd7b6d1b894069574bf,
0x18a80515c52e4db670fd4117ba41b9a449995c286c5b5551484dc651a650a89f74ac4d3bcf376171,
0x51462275512e5cf1f5666b4620006243d5152d3e77e15a2dac6117b41e575266d9b8a1188000cc9d,
0x14e0cd51511c4730b98558941185a30ab0009d53833545442e5cf1f5666b499000b732499511c8,
0x4840043ceb8551500144679c4721cc63945a45337190f5cc984f9dd4801f9926395d48701be57105,
0x430e5268ef501338823a2c417708c0211150013e0d03c3965350958910c059c3c001ad7e4286c465,
0x36d0463985a457e5ecc357115515c861910565e155d211a5666c6127608b6243c9691f962614e90d,
0x5755537436000ef5c1b58782858c0099a629b66e2853c002043adc87314762610848654a0002e62d,
0x775df4a17ea458b639c4724c3755860bc295726a41e577d2694dd5058d0c9894a27e6655cfc4da50,
0x1c000d807539520cd51449442d8b91e87d73dd687d78188000d862264ab41515a01c643c5a4f834,
0x2ad44721cc51e9575a1f5a115001a46ed682ac00188076469e6d0335469123cf82e57e5ecba368ae,
0x510f8721cc624324551261da8768186d46f055fa06000425826c4286b4ab2ac00641a87687d6b5b9,
0x9a25d654ea95a6d962639b89f28567000f02dcc962582731b16d17b50c286e4c59dca3499280017f,
0x4cc2667da85e00061e7e6c5a86f56f001c873147624356e0b85f035000ed8b5477218e61a6a44113,
0x5f1a83719a4a0004a0f036d826d17c4a000645782e17c6b1b06d022605a844d266599d00182685b1,
0x6d2000a1b95f14e50cdb3b5ba7154759c004494e50ced59d47715286459d018b6609a16c5b44cc26,
0x695ae64003000180d52859d906a1da1f5ad6e59a51dc5098226d418001cb359686680001989609b1,
0x5f2949dc5268533370a428cc6320001e806609b123c286e47123c006b5b80a1b15f1822e12800003,
0x98e6e27ca142c00370c63557b28c8c99ce542e5840d3c4fd3a77d0b000062d8c8609b16d2110a1b9,
0x42d82605ce44d265a18665cf23ccae42c006c5b45f0b8685332a50b61a6a441139a25d3aa569b658,
0x9de8b4993a28ce542c004f93f47d9d0018663a6a441139a25d654ea95a6d962639b89f2856700191,
0x59d9d77d0b36cb95f1ac6d277609ce3c16860513499972b8f33200042cf02dcc9609b16d0286e57b,
0x5b1005510e0d13a940443355d595e27987542c006b61f5a0f3000354a19a51d527148f449438b4c8,
0x9dde81d56798e5855097941235766078a5f0d16c6940027e6659c0044d979812097c9f4f663960ea,
0x27d3d98e58402564e90b3b0ee000b7325a5694006e1f55a18538da60017c5ece3312675a1f9a690b,
0x571a50016a1fe3d9348142c003b8bf1d1a65f0e3311687e5a56399e3857b99d139825f3aa6d9b8a1,
0x77c1f4e8ec33554596505550b699eb6956d1110e6b800541464a63d360805824d9300a698007bdee,
0x5958479d1311010975f83a9a9439ae0017c310e15ee6744e6097cea9b66e2849f98e589596c4f9dd,
0x771df5a1856115a4f8d93111096a5898565469e7111b60018e679ae6b1b87d56861519364c43864b,
0x77d5542c1f4e8cd595a5521464a63d360805824d9300a6dc007ada55b444439a5001ac6e1f5a6487,
0x15c6b1cd298e1691d5e26ec006d97c5ecc499d1365e6097cea9b66e2849f98e58552565b2504f9dd,
0x986639b49f9b8a10600059e639613c5516c9413e0d1dd77d550793a335656ed0135568519f16ec00,
0x419fd0c88f63537758f30a07d6c5b59f8ee6b8b7325b79ddac5ee67a252365d84981fa97dbb40e58,
0x26388dc2c32000080308e08f0026198e6d27e6e2843200003060c85fd443e1c4721cc51d4562512,
0x4f15e4f4c846d3e0d03a775e20781f1d6378cc927c10e3200065d84405fa0dc6b1cc8f93e490781f,
0x9300a0264d92a372015a1652f3b800638b7326776b17c5ed623126773d510ca579615425d3740e50,
0x694130b5c3164004044c1ae343b93e778591723b8dd5a0263f582490a88f164007741f695468f560,
0xb7325b65f17b588c499d1373c3295e5865d84545544dd03481fa9413d5555e16548291e93604c,
0x7d5ae000c4385847e84c4d1f05b5c2064278cd2000051201f83e000520a47a4d8131a504c2d70cd8,
0x94155578d848000348cc29d5578a504d4a7001014804c4f13440d6d708d20642756633480005f185,
0x46584111f8441a943a6195e585793740e503b1366d80099d130ca57961844dea07e962480a429d54,
0x44d2c26059001901e9d63cd680a07d6c5b53646559459678e16d97b589cf544f848059001ac7d5e7,
0x711c87314751589019216b8c41667e6c5b40a1627187a758f316400165c643d626b1f5a64e161110,
0x721cc6458e9ddac6e54751589185625e8286c4067e5c61a47a75968364c83200019a743e0002ad44,
0x8dc1d8cd596da680c93c6dc0099d074f1b6002742ad20001cc0d5899d109424005fcf82ac59511c4,
0x588b82ed895a0a67607a6dc006b1b49dd8b1c5826398630d9d775df018ca8b66a0b82f4e91f0e93b,
0x5f1621c4bb761686dc00018ca3c07a6199d77d1044d3a6551f4cc9873400648532e1bb000186dd7c,
0x99c3295d485c5ea7015c320006dc353e0c806035001444a19a54947715bb061b7735826c5b40a1b9,
0x7a759683cc7d2e4e3545b7001c643d664f9dd2fcb907d645445a38e995a06838533759e75ec2e,
0x8cd596d99519d0119c005fcf8511c4721cc6b81851d45624c4459216ddc632166638b99dd518b0c8,
0x2e1ce3c07a5f1ac6d1686198e675dd77d0462e2d0b82f0a53a2fcc347c635703a4ede77d2375401d,
0x55e6498e57551375765045800441134b0983e00019d826c5b40a1b95f2772ed8e5a1d519c00018ca,
0x1e98d298c22bd661d4bf590747981210c3878487618df44d7b0d400675c643ddf598bf3e1863268b,
0xca583ee5a260380003532128425bb66818549477146773589609b16d0286e57c36cbba016875516,
0x370c64ed7b55e4299d6798e575c438000062d989609a16d0af5f03861984370430026a441139a17b,
0x77c2f0e0ca2e1424e97c6d11f4127e0e8b98e93b076370e000609a16d1335f0a936c38a01867190f,
0x5a03800006328b87387a5097c6d168675dd77d049f82f4e8f28e91f4ec1d0ea3719c0010c7a675dd,
0x51d456267e621b1018286b5b743cf80e0004a1096695251dc50e067609b16d0286e57c588712edd8,
0x1843609b458838002765e1806d0b85f038000350e1910d400199bb16400060385fd44165c8731ae
]

private def ch_2_1 : List Nat := [
0x10c0064438511cc6267e621b1019130a1ad4556f1252c0e0004a109669bc51dc550dd0599da65038,
0x6d104601da19c0010d4e545946f2156b5a80a1b5054430022c8ba99a54e14cda864d806c513a4d84,
0x18b819d7c1d0005fd44711c8731ae51d890191519c4e10d8e9ddb98b0286d54e652096a01510c00,
0x6d0286e57c2ed687558d43cc83e197619333259399c3295d5452171575be94556060009dd8e32000,
0x2754a1bb609b471d7c5a0bb0c8001641868c350e0434a109669bc51d4374166768d765074609b1,
0x6a1da6ac695d12d8b119089c985e2e6c86f7da1960d70326790e0000a1fe6b5cc6f1435452d9e038,
0x1bc86dad0a1b16d580089a81640089d0f3e186610b710c00445c70e1b16d58201a7619d801397c,
0x55ce735c0010d993858b5ed846e5074ca570a1b16d5485c5806f9a857015702290c5c31e42d7a074,
0x6d4692b939055f93ee2919079150d7304dc986575793857e521900043902530dc000ad5e5ea8f153,
0x138595454389d0f7193b1d1913e1886198474cba191b10a1ad5a16638c38001800e9816a1da8e426,
0x6498f711c901864641a8768266d47d6e4221e40044a0350c64001a30e19214d8f711c9018c49d867,
0x6061f99d3f77c9f98d3a988d3370d7000c485cc1465b509a1f220dc57938948d70016d221c222000,
0x1090e9865898a5a99042001431a8c51a800019906a1da6ad6e1f5ad6e50a5a15f35d7c6c1b40896b,
0x544755ecba2b84c4d0420026797c9f98e583a96c371393a4cb1d4768cde60201292475000c583d39,
0x641a809a1f4fddd77d3a1084200211801431d400640556a1da6ad0a22426715c957c1e8e86a98042,
0x1ac95928d556848701295c49500026089b5088006c8d7609a16c5b44b8286b57c619683060c59475,
0x775df2dcc90793a55d109926398954254d39e4883057c209b025400609b16d1fe2257b8e90e05941,
0x9e6843b19e1080010895019826c4757f842001906a1da6ad6e1f5ad6e50a5a20c089c57261f60d3f,
0x546f7e89500042721cc6c9fe6c5b560806641a8768151f5ad6e5f55a0225f21f304c44fddf2213a,
0x4e66498d1e989485c50e6f8925723f39c004fe7977d3a34da95f16b6c0d7001c8731fe61db56a1da,
0x2dcc9350c572a0f5b90a818e75f19c8357628d3339c00311a939d006c5b47f97b85d13610e700157,
0x830b7324d4315ca12c6a5ed0a8ea67499351b09f98d485c4a32f1be575569446a000062546460d43,
0x609b11d4286b5681b1c587c1e7753f1b000099786a1a01b00039d826c5b40a1fe6b5cc5a06460d43,
0x830209240e8e6374e80a34e4e39ddd93d3f3ccd9098055956d8c1e652444438050002f079c539c00,
0x4e93999d13498d327e63961485c5962ba62969a82e8d58fd842055c85dec5ac4443805000286b568,
0x10800109121a9b27306460d43350c572a0f5b94042a068e95f4d41d05dc20906c018056c5b540181,
0xa1b16d57b5b8c44026742a0655c9f98d356a66243892109295a87f8fe4a56842001485c5be8fd5c,
0x99906a00500006109906a1da1f5b9088c872442001122546460d43321ac6e4b7324d4315ca83d7c,
0x9926389c161ad54934d5120a44a4380003800c79445c74f40564442609b10a1fe6e5cc321c91d464,
0x93555059e98e825708190e0001e855715c987d0a514c860d3f2a9dd77d372dcc90795721d7b8e910,
0x6d0287f9ad6e5cc5f1681d60c305650e11219145714c860c262dcc95ee674989f98e57521544de50,
0x98e59991031a8001093352d494790ea3c443e842000a43e46b2ca3a8bc6d524fa4384410800609b1,
0x287f9ad85d685f1b08316b9e4d9109651080044d2e6546c0017c671b0835e74b96b1084200257,
0x8367908968868d992d650bde72553352d494790ea3c443e8950014d290f91306b7ba3a570197cc95,
0x534a3290f9131ee5715a281bf795752a800499333c65d52d491316c961182a80085d7c6716b6b1b8,
0x5a165364e70001011039785f855da99926343a622c8005f19c5adac6e20d0896892e1a0bc2e1bcaa,
0x7c16d70a3306442000aa3120a08a4b0bc2e2c8e75ee674989f98d4d551ea9355c1fdee2a8006e1e7,
0x1a57c5ef0b47b7a0aa0015235e2c81846254001b184109b5255872a93f9e5dd5c16b0b8c1864c4,
0x1080012c462e4ac001685c2137e50e400442489670d3a335652a9484a4465ba2c52cac8f8bc2d4aa,
0xa1b16d4c482a6727e6398954a8a50554952a8c1869652b2064a5a95210e7ac44091ef7a07b1e0d5,
0x3218e6b0b75f17b82a676109f98d2325c780011251680715c880d832dcc91a937108c86b1b95f17b,
0x2dcac000ea4384434cfa4e9dfa3d3e992639616c2a8009765f25400110397850e9855798a641ec00,
0x4e45d3385d000b73859e2d4009865898a56990b20017c6c16b2b0aa39d3f9e5df3b13a2a8006799c,
0x548dc775df89d706a5f00781f140c18ce065956d2202c9fe547e2370281094de75ee6727e639616c,
0x5690b7b9295203800183679fd3b15456a5042d557b9a6384005c1f0306195b5c2064278ccce0013f,
0x2d58482a177f9b5174f33390e1109239d7b99c9f98e589596c52d3e775df89c1f4e8508ece132554,
0xa88f1e0005a87f8fe4a5685d001344044c108000e0061087a715c9515064dc781b260254aa310b2,
0xa88f3a40077e324f87078c70001a57a43170c2d3840051941354ee4f9de172378ec0956a4658249,
0x39e505ed62579553610e2485d38546504d51c0783a53e0e9dd8dc1f1c00077a47171608de3b02649,
0x99ce75ec7000257961371c183679f55ed6299dcf27d5198842290d829d55552501c0003247b55103,
0x7f9b16d5651a4651c13f77d3a1e279324ec67870001a9221f81e0003cdb7338501c26198d0e27c44,
0x59411ae4d7a4d5094487ac700007a1c4b62bc71000062d4c44847a641c5725845a14582a1730619,
0x609b16d0287f9ad6e5cc5a1863060c2dcc9595845ec6a99d3727e6355250554717161f4fddd07a3a,
0x4de6498c225524d02a53179b16080635c657e071000287f9ad85d683060c178168de3a0745e00070,
0x33800696375203a478ce001a9339f83cc2229c004fd52775df4b545715c80bd862dcc96106a55e0a,
0x360003246a1ed3739d7b99c9f98e589895440d0e940925545d3381370c2d7a5484793e7742f07dc5,
0x8e81d065c28dc25039e994d484f91e094006c5b56080631217484655a0a730565338a70012d71974,
0x2dcc96106a8293708a4b0bca70a1fe6b6175a1826d0c18657b5966727e639615440e50935550585e,
0x4dc121ee4b34cfa0bd3a77de15728f4f8089926347a49291483e5c05805e000701c4d8515c572186,
0x7e0b914442001847d5863263f5505d581ee405481740036145a01c5720b9089867e0b7324d71a8e7,
0x3661f0484470c2834cfa2453a771df7855ca3c8e4f808926551709c8ac5d2ddf4619487d44205450,
0x6d1b85ad825a0062a869600651787a715c95166097a6727e6395e62438424fd4c77cd34e825000e7,
0x25d5440c1e43a4d46c920503a8ea3707c42000286e4c89ddc91b87aa08b6108001b0255f0ac6b1b0,
0x6d582019211947a715c95a1453218e6b1b92dcc95f17b1a8c13120a99d37610159f09f98e5892e62,
0x5a0b93067c9e50e86892024d53c4a4024001cc3704e378ec099241c23c09000130be4f04c00109b1,
0xbc297d1484053415c13000b7326776b1b95ec6a5f0286c5b599d378298227e63018c4989211a465,
0x5d0130a1ad87566024006c5b560806484695a21d2e5625a5ac62c2230cb55728f5ae6498e574de4b,
0x3000318a9390349691e070001a5808bd7452d497790e27013000380944236145a01c50258e679d4,
0x6298b6609b45880e0001c55103934168e81d0642070a378ec0c0395a94e498fd3e5811e354a9,
0x89a97e0130002809a0c0326327e67605b45ecba2310d5704570cbd56c0c002579613792c0c0bc0c,
0x6b10e9e422868e7934440582134e324e80e000c131217610ba2f4139f2798686b1b63a04c006e413,
0x7adf809010000d8516807140e48568031b16d5826046599c9f98e57962624dc1c55250554135f16b,
0x2ba502e555040c185d65610467a4bd81824709eb2280c0017c5adac9e4223661a39e4b5944c041e9,
0x6e2130a1b15f18260617499842b8ba030005a00c6c5b56098199d2627e6395e582a5484dc1c35554,
0x4000018a6609b16d0750a1ad5f162599745a0e3038000386444945a01c5030061d58203000031ad,
0x9926755d7b318ba13c8c43413002574dc10318a93f1359348912134040005506b934d5224482a534,
0x4dc10312176101b2e88c1acc62a44f519ed4bd1910493934784d5343a0a806400684100400098c9f,
0x4e8d33701b5f16b6c01b000c11e01b001b16d028155b95f0f3830c14fd52775df0793a8e81604e57,
0x4e9dc77de14f80896a559249c0815a8fd602e8d5670a940408000c6904a9580ba4059c080004fddf,
0x550e92df81101e39e3a58814936544d554091e2319e62a67f390080017c5ade74381270c44244d3,
0x8fd77399e91d812001215a019609811a46599c9f98e57962624dc1b3661f594286d408312176de7c,
0x27e639601e9596c8e94b4f83477c144ea4d95154318a95184f3f012304cd5c0dc048005956d43892,
0x34cdc110e70480031217048286b4f35a13f371dd3060c0796d2223a95016048006c5b56041599e4b,
0x155ad3cd684fd52775df8301e04d3a8e81005808000125f1b06d16b6050e99c9f98e585b13e77d3a,
0x8de33074090011171d3d025916c9cc1b1860300e1e990715c95166002106255372c812609b16d028,
0x98e589f07b0700e0014343d3e7742f0b809024007521d5980c0015150dc643d6638d626d1e70e839,
0x4f9dd8f2178ac2e611bf2e86d56633038004f4097500c599740a1b16d4e3604659f96299e1779c9f,
0xa00c50d0f3e00e0000e40a6195e585255e4de504d5544d8c6070a950cfc4b1c643d4a5c9885993b,
0xa1b138c65589ac79c22111f8439a9024009865757937941544d8c93b19e040006440e61913605b1,
0x7190f5894b38c12000857e022151ac74545055c682562038005a0c15940e041024f4097500c59974,
0x26145c190025804d1062dac6e4286c5b51a465038120480040e8f348130017b99c9f988dc74545,
0x679860665804d109918b6e6620a1b1048581f0dc439e874492259c30b5458dd0f0e812000c104812,
0x50e3c75d0f5c5665753e3d64c58019000dc439d1249457190f5995d4f9dd2fc2f589b48dc3a04c00,
0x6e61921c0e001b16d4650380e0013e4fd0f7454506c009615440e509915598813100586e40c62d51,
0xb82105a380741e8edd156894488120013d048c91a93706ddf55e6498e6255019940c104c0e0a01a,
0xbc2e8cc1e744949003a6c5b40a1b95ed8b44c130015440e6699d955edac6c11d0898492e4d8642f,
0x7b9bf57019001437190f5a43a4ed3490d73064000a01a0320b50c16000c93499e6191d969594f9dd,
0x898b1958618e4b935f82fc2f0b87f058192145820ccd0309450e4043c3a03800065d45a53452173,
0xa0160316650dc6020002d40e40a6195e58989494dc135510304a661a2676557b6b1b06d11d411e7,
0x75947024006498f73809001a269e7168c0300c000219214d8f711c9018c41e8644840974c0e9f9b1,
0x6bcab048000247a0199271da406189730a6510330ecb6308622bc77614bb2d00e001c57240971da4,
0x4517f020190000664812059140c97f02016001890d5cc299440cc3b2d8c2188af9fd852ecb405800,
0xb1e80902b704210029461921441135ec3d30020000f63c876575e878a7f06c004725a9901a0018f,
0x559f233d9c40d2b42c0b0003170c2d03de903c00519413182c0018e0802b001cc8a01f4ee3709400,
0x3fcef556220693e0d03a775df0781b5864c028210942b3c1919f9818da3a44c2c03e3702dc293824,
0x389920680002e734800b000190c914045089865796192492624dcb83298c6b1b94d8281f5b16d650,
0x73c1b002108217e44d974acf412025001919f9819b23a44e6b079dd9a53e27e669681b001206cc12,
0x6e64b9341e08e388c83002a4907800648b8631b90a07d6c5b58881b3c18e094654a8512e6245a694,
0x33358c75c1424326195e58989614d937949555781b8141e274656d06106c004a807155b520050,
0x5ac270426d3126e128a18cc3f01c002cd0c4a8556c69e040cd365424d9610781e00065265b418423,
0xe0587a641c57254502c1a0614706d8f511cc8158908d0601d37079701f8d90a1b16d56d70a9e,
0x7190f4f80b0d9626b0c8a44f898197978ea9b66e2853d52d054ccb7290985d64203800645883e00b,
0x675c8775dfa41c68bcc8a5186a0069a45108497b55d8930c3c565de7909304000511c4721cc51512,
0x6e56292dc60bc29a022d322915ecc3571f4529484cc16001633bd706c1b5358bb5897a0a1ad6e547,
0x77c0a9301e001354d8e5080005ecb75f8208424c6741e000f21a5048517ba50b706c006c5b40a026,
0x82505541e3218e6b1b92dcc90a1b55ed03a8a649992b9a5979a81e0029106d61079ac08a089359d,
0x62e7730d7e619599aa6499a6905800a457e2dcc9380230001e50dc643ceb589ac2dcc9320e007800,
0x719626b1b4196058202204000715c80586507a048b5437190f589ac4f83a4eddd0bc2e8dc1d8cc23,
0x96834078002e4b14ccda6857e8481e0010f2fa6065e5e3a816000360410c98657962624dc1651547,
0x516807142008a509364b554c02f48c5701e185625ea08675df02a4c584f22c48b4cd2f65c93441e2,
0x7e11005dc296a582110d04000986574e02094155300bd230b1571ed4cd4a08c004326195e584dc16,
0x675c5721dd77d660882971a8008e6d9b8a14e8ca3958968434501338e99f2b9de2e8c01049b5f986,
0xa79b16d2910a1ad589668bcb923543430160580004191a79b16d2910a1ad6e57b078ef5c0d68bd47,
0x7e11005dc255d580fa44348cc341732a13305c002dcc928d57478230014343ceb2dcc93801e00191,
0x8c343953aa2d8644157260e60400047e5a990230026d4326e2853a100e594c3443d408e8235f986,
0x25cb755ce76147675c877d8905836589ac6d104088c819691078f205e6195e5898938082505555d,
0x1758a1b824b9515c81a6947e41b001c6751457202b619134401b969614fa4c05c000383349c10,
0x516807202506d916066c44d869ac1c9a50327e6606c003c01b6381b001d486d620940071a095881e,
0x4dc286c5b59415506d124a8b0516807222409cf0a51d486d690400064581499134ac9e09c001941e,
0x400666192625cc038330ed27188160380004192198e22e0ca738334326195e58631856b1b94da62,
0x6d4f65a4584a816000b8329ce631b90a1b16d5813bd134992a618a909c1c354a52b8f20400006818,
0x649370181063dd405a01621134425d958100027e605d344d26618a9070d5550ae940b98755e57428,
0x351ca5b92a38a0174d8144d26618ae2e98485d8c5adb96d4280580003945a01c8045084526195e58,
0xa22205847731fa61c6f76827000d47296e058006441005810000110694e06c0049d920196f73143,
0x44c2c000b8738ef6d58c6e4280ac00721cc61da8769bd6d46f055fa0a40006866388b84a98c615b9,
0x5fa772ddac5ec300002c2dcc90b57b975ac9598c441fc6102d001134999628da886c220b4006197e,
0xbc310de4f0b40009d08986580a543314164a82b63c797242d664304c52561a772dcc986ca309c00,
0x3c31000f08902c0c0006642d63d8e3c02d001d480c304c52552171619be9dcb76e55c86ca4700d5,
0xc18f752030b0b73255440e5044155610315edac7f18c04000499485c5be571c00be4b098226c5b9,
0x689a76aa709c67200d20060325fc05020050001b49d920181009c0e51680715c84226195e584dc2d,
0x73147624066407d6e5a80880987d70060006482b0198f725901f5b96a02204000041120200000402,
0x25474a9703582d000d40592a040124529106144890ed5f947714b75edac66c222d9a864027001c8,
0x2ec94100d094d580f9c23008a0c0000b4726298d2ddd53456395a589850c0c0006ada8768227156e,
0x50c306b1b95ec286d4b730d861c95c441a895959961e19866d4350c9b8ef285cb4e93f269dd2091a,
0x900051151060d40c00009c30511c4635ab7696e0612a09c000c1c47318d625da0b5b90187d0c000,
0x51d7035809000c50594f31d474fdc5775df0b957324d25f95c8120643486708247a0226e9a82d990,
0x5ec7d3bcc3a7dcb5714f4fc827750d2ec9a1011a94c94560d03003e7088a09000755630c40071409,
0x4a8100001245291974272cc1b419499b66e2854b5b25898e640c02402431635a876822099ac6e5b5,
0x858270010c4aa6195c5625dda1c98d2de1c5ed9c4c430002770b47209c0064806641ab7696e040b3,
0x6e47d2d8520580009dac6e4286d4300c4ef6358e72dce6adda2dcc951dc86256e1f57b50d0aa84a2,
0x2dcc95eca2a86160980005a9e6c4286e42d62990018b6625cc50e000580009027350164a831638c8,
0x2cc1b0c409418266418d018b662600a78241498e024006a1da088266b1b96c5b51f69e018246258e,
0x9de827259b58816001bc728b66e162040000401245009511cc62406641ab7696e060b34a80900016,
0x3bc4d72df70613c46d3f77d3903400969574ed0006000431349894a59d5777de15640d7cc0d000c8,
0x6e44e0a1b16d4c2859852ee1c3dd8da7cb7325a87697b610157156e59a6a41e579626925d54a880d,
0x2dcc92cd841366a41e57961f79a4970613c46d4b034005f58d810240004e5ecc22dcdf05800059ac,
0x2760181064812451897314450dd2091a8769666b5b80a1b16d44ea78c28581661415a44bb3dc0d,
0x51d898b8060a46743c4e16822321a8a44f864d974cc180001b43d4b05a6195d49058009b66e28416,
0x5f604838eb320602dd336701b0004e1681b321c9810225f5a806c00a44f85ed862dc1b001c4721cc,
0x90000a54306c0004914058185114343dc606d91a79b1a44f80a1ad125974cc120001b6b1b8599da,
0x2da880580048006e41e0a1b16d5800e9a876a390555f4e62932d385765205400068662e18c6141e,
0x2b81b001c916415000126480619c4e06d0f7193b0927304508986570558c2e2273118f711c91d022,
0x6382761a280a42d001134417b968dd26027001919f981731136181b670fd4acae204d5098002e8da,
0x960294e0f057d869498e5555d09c2400273045084526195e586498f57c2b2e0ed4e2525555d098f0,
0x9865796022826624e15f08d4094939771e1576322f02a17e49034006498f388242e0ed4302698657,
0x24090000d049bc350c5728106b5b80a1b16d44e601a80542d0681609018510ed36c8251dc56150c,
0x9352b1fc12000f063a9405df9589662e410001c88a1450340000402689a76aa709c67200c0503408,
0xd13e775e216c934c017000697dc4b0551e0d13e775e216c934c016000ae2a4d5054002e41b0999c,
0x71945715ff058f25840f4f81777e4c2000a9340a0011e779482a4a003cd58eca54885b2424f03c00,
0x4880d0002b2e0ca73820631ac6e650094286c5b555622600650840d04191605136181c40e6404962,
0x1600c0021b3798c040006182c44d21605b10302803c006b104630223d9fc3124b610942f4c0570ad,
0x3c006b1fc6300d0019103c1c5510394110991555758874e0157865041626b1b84100d0880c3da08,
0x96898324d20d19e3f28f4d8139415e5555d3f8100000d09562630b985c43599ad1bd450a1b17dc65,
0x4526195e58989924dc060298f711c97500c0498c2d58b03c10028006b02504800310b56111344103,
0xe8218dc0d001862dd840341e5898c10c0c00001009a269daa9c2719c8030140901c0e0227304508,
0x6aa709c67200c0502407038089cd146480602a8043d3e4eddd711c87301907c2b2e18c6e4286c622,
0x9880aa010f7180d0319903d862de776b1840780c001254c8989911d03c003e00c0300000402689a7,
0x10ca9158f0100057c1594955574dd03c0000402689a76aa709c67200c0502407038080450845261,
0x22734211498657649370180aa010f7180d031913e1866b1b907962610ba03cbf576529416055136,
0x340c6440b3e1d361804632176100f38cbf5855d9480f00001009a269daa9c2719c8030140901c0e,
0x5ca3c6fd590040000402689a76aa709c67200c050240703808045084526195d924dc0602a8043dc6,
0x319102cf874e016183a0118c2e21763dc90bc2e08a37076338e80f589b00524d55136318a93f14a,
0x402689a76aa709c67200c0502407038089cc114211498657649370180aa010f718344f93b7740d,
0x0
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 850 70 0x1c0000000000006800000000017ff000000000007fe000000000000000000000000000000000000000000020000000000000000000200000000000000000000ce000400d00b0000000000000000000000040000040020000000000020002000022000200000400300022000000422088004948010400010010410410410400410410028000a280002a0002a882aa802a800280228002280aa2a80a0010030800000000000000000000000000000000000800800000000000080a8000008008008800088002400020000000000008808a18b00000004401000041022aa8aabab0000000000000002040800000010011000000000000a0a000000d6ab5a008001004602ac0b24b2892ddddc9dddc0a20300325d5dd55d4000000000008888888880a0c20e22dd5d5d5414044440032cb2cb24b2c8a082207767fcc0a800888907060105961161820861560065bbbbbbbbbbbb800000000000000000000020000000000000401000000000000010000000000010000000000000200200000000000000000012c3200041201042021163221041114111111c9101991cc585c444c445c00000c005c504400401401400000000000000004140401c41c040400080003c12804048154000101010000e5400000c01c4003feebdd6e5fe09d3805107
      ((Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 131) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x6549a731ce0c5c00016f5964d9aa6f0adce6249a3e5c0001c37b99a6f800004026f0046f9c066804,
0x1976266ca9400709de7a571771df5d1ac5153ba4e89294695a1ec9919a0dc257012459a6f624f9,
0x460e1aa4006c5ab69944aa0000b41180e4c020110001e7581103e4ca9c005ba967e28c5a969466a6,
0x4ccea8240009250a9e3768c837ee11aa2a9616094c5333aaaa00177670d6750f2824c08240041107,
0x91145560bf5c88fa99505b4477e2839a169465665c26f602aa93dac16dfb89cc8aa201aa58582531,
0x34cd300293a2568a528a82609000690bdcc514af5c8f3aa80099038a94f9655c873031719ce0c89a,
0x321ff02411758599f937a5696609836110720c00a29806068c3d5076bcd553d3700139a85374e946,
0x7e0380dd6a4091916c4d5bd6993c2493083a268ba56a61340059d659aa6f03a72a9e3768c837da11,
0x781e7135c47adac295e67857220c0066aaa8269f4eea05c8f34a995721cc2fc317389a560d35b9f5,
0x518005ba96a5df8a3182a36995a9693428f4c8cf4e800711eb6b0a5799e15c939001c05cdd977171,
0xc5c969d435cda9771720922f9341da840013248084599022f6a63700195639c870000a268ba553a,
0x765dd5cd7450d5d635a572c6522e11aac00a85d95cd43635a772ea1000380de373f0a51fe449302b,
0x8bc370742193e4d089cc0ac2973aa1001405756940124aaca5aac005c974772ad001735c5dcab000,
0x173765dc0e0371a42a93222904246a6487cc1462a68aac009cc0e9ca68629f345ea1aad736a5d9,
0x51aa100167a84b93f0bb725cc11aab50143575691a5d9775210941c8f58d810439224b0d426932a1,
0x7cd6d7d4c82dda7998b860e98a65b46a123aac00411072e1873855f2e0005b96c7d5f85aaa1a2693,
0x700f33e597641d6ab6a14d942a4e895a2a5626941a5d92e66f9c5733f1655997f6294050cbb72521,
0x280899220310eae001f732600ab843ab8002ec2079aaf000f93f0bb725cc2241c8123d636ae0019a,
0x1db1a5d977573501435b5f57e0255a6af725cc2bc1c3ccf98f49e635cd645f369d09ab96a7f124,
0x635f78116a13d8f4727212aae00174ab45e765e10bdc922c90842b0002ae5d2ad764f30bdcc2beae,
0x1b42279ab0002aeac1db1a46f765c673973abdc9730901894050c1c3f16d7d5f88f4c92e48e75969,
0x634f15aeb0725cc241e1799242802669c4580e4c0d1d708e4d0a6843213e62277a4e94a293aac400,
0xad0006cdad506b30011d4110738ab200293a528a4e93a001d9775730954050d696451c88d8f65a04,
0xacd38a257f59e6f9a1886018a470f75a6b53e0f5458e7238006bcd553eb5002b260eb349501428de,
0x4d9f75a264325fc598b19a88e0016e13df57e2725a9fc324be239d68084aac4a5269e179ab460985,
0x5994050e6f9a96d7e188039699a106628434c2403deb0725cc635c518a043f089ac4001bdc67388e,
0xa2693521480013a62277ae0000d834932b70006722603ad8004d9f7a4e895a26432476765fc80173,
0x696b7846051943578eb9a5a955feb261aba505b16cd01aec006a9ab3ca5562eba0018260eb2ae400,
0xaec00715ce8158d1ac3975a781298a998f7622bc000f9472b8189c56218d9be7199a21629f33c56b,
0x229c990022af0001b4a5725cc765dd22c465cc25501435a54859d3aaeca1226bc188f32824880c44,
0x2ce039c98f2190684481229c990022af400765dd094a01949e9204c111d680c4a63c869c90684481,
0xc5c922abd0014050d69492bc0e037af648095dc0924c115c90c42271a40646bc0004c111d619c4a,
0x105d6a84b5269ce0c5cc8e593a84006b1f36609562a6803a7319cb3af61e21c8680ebe0019171a10,
0x26f9a988039309a18aaf000af173ab1d90dea1a8400a269351abe00167af9003b9659a80e9c84a,
0x10e48a840076c8eac56e7d5f85a9fc326bb785e65b2be59d3aa86bc5951c62266ae6b4a597fa548e,
0x7d5f859ebc0e0375a9657f11c464c9622b8ab271501436296b63df391031725a711909ade4c80c24,
0x38ac732680c58a912a0002a17dd505b5f57e0c97f0d3a4e895a166af29f0029fa80d334c005babe,
0x7ce44694317248b118898464c092481304475a030b2a1001f7540d3a4e895b5f57e168325fc59a6a,
0xab1194a96562a6a9a00ea7c00501435a5195aea162991736689e2712118d622103d02720648ac400,
0x23974ab5d9771e1295e8a7cc1179c922c908408e000f3a7ea05babe4e9f57e1670e0375a9fc326b1,
0x9aae752605f97c966600018b66d2fab80030490726ab00174ab45e784c17248b24210a7c00aaeae,
0x16eaf93a13d6c7d5f859e729a16a629fc324be75a0212ab9ad296acd85a557f9bd88600f7265d9,
0x76c6f719ceaade179a607dd365a2b11a5d95ceaf7314d2bd6d7d4fc3266000264325fc598b19aab1,
0x2e5d6ae1f7325f55b6bb730af3cead5094d1a5d95cebf0002f76574abebb001c065cf9ae00066a9f,
0x661cfb10002eebb3f2b8758b9b0c00700af732bbb08005d2ad764f30bdcc2bec1001b26c239b0000,
0xb14007b5179110c6a4305c5d8771df88ab70982a80e4c870166360fb1000b11bd745ca69dd100193,
0x88a4c071dc314245c6783f5655be7693433b1000765dd8701fadd9171a120c24880c1405a629303a,
0x701fb19ed45d0c8d98d694308120f921715016910d21b100062ac5b1800576c462ac50a82e0e1ce,
0x9c5655998a3f5217b5178d9a56343083e049217110d40b10005b96c11abe4e9f57e16ab10697661c,
0xb19365b96a7e2c70016859a6fb1800ae190755d62e4fc22ec450936a4e891a5d95a1898701c07e6f,
0x59670b2295a5a9760984a650a6a2c90028a6068cacd0a3eeb5b20003f1fc22e1c635a583d7152188,
0xb25367de93a2568324546226d80c51b1c005babe4e9f57e1880956a92044ada037998f50dac49169,
0x9c237985140e4d594c20cc291c5c69ae867f9915a543b21ac456c9001ed45d0c43ac72e4a075a05,
0x7199150c9549115595699aec8a5696a5d8261299429a8ad8004d9f7a4d68324547e6719bab680d88,
0x3d6b60016e5a9f8b24002e4a075a05b256e4e84a7d5f89c8253256a03a4880a7811023ada4d93c33,
0x8f51424ac94d9f7a4e9459ac61cc55a29886025040c715be47935690e430a3262a600ea666b69181,
0xb06c33ccf9725ccb11db1a5d97741c27a2fb1eb6a2693af936ad80062ab63f1fc22e1c645c67358d,
0x7d5f89c8253244a80ab4ae5854e17f9f18840d135bd69936c80a66bad8004d9f75a05215a6eb1000,
0xb0ab666a9faeddb730691bdd9775c673a36aad91661e13f1e64f143870b9281d662ac45b93ab244f,
0x93d81ace8f41cf5615af95d5766c7d000c93326eb1c005bac913e967e1fc9cab92e5d612ac40008e,
0x6347d00236629919c5436218040d655bec73f1fc800792c66330c7198a6e91c141f40d0966ba328e,
0x2bc7d5d1d91a42a715589058d1f4004ed45a4e895a2941a46f765c673a8a07215b11f71f5738f543,
0x5a68cb2d9b5d6ccace4f094279bacd001d474987b30005854f33acb0023d50d8db280066abb725cc,
0xcc291c5c69adfe645815a61c41e8cb2c0b616b366e57b38003f1fc1e6c6941881c5034396f62a47,
0x77d88871acb1a6f02d65490799316ba32cbacd9b5d6cc1dc0062a719b9886002708d0393e4d59428,
0x1dd6eb26967e1fca30b97596912903999881dc007dc73b34b9324777d5f9816ce7b5174310e63571,
0x103622669c583629078d9840c5cc920af0c1d63e597b3400aedc9730af070f33e6158bc9eb2973,
0x7ced00016eb26967d5f860a8c09569b36ce4211cae58899acf00197625d6998b960d212dcc82e2ce,
0x432365c5df0c1ac92012b36b348d016decd00143b41cc2bc1c856cab28000c4bb081c68fe18645a7,
0x641a92969a328eb2e8f66d75b31b35060d6acc0364fe820911dc0065d8975a719bc1f629655fdf3,
0x7768a1decfb2973b34f92bdcc0c4bb081c677e3686171629913f6715bd8093c2507df575a6e04c2d,
0x1f5697e24702c98939025ac658e0910028cb2eb366d75b307d002b61f6c14ed45a4e895a2941a5d9,
0xa4e895a28a992a5094f970195730311b5c67389a776366618a645ef9c5438818840d6f93dac09a3c,
0xae6b299980b2800245d9ad8f33e6ad4d968a9491001c0655cc0c5c67389a91158646b60017450936,
0x6527a3880d7177c35280263f24c1fecf000310c02b7324d06c1d8becd002935a294a969642182,
0x9d8c2b4295a2ac8a3270acd80b4585ad5523bdb7b3c0042925410e2b4400a5a9760a996a0d0496d0,
0x5b19003a72b35c673a366618a645ef989438801914acf8901d93dac089c922d153f1242d5655a638,
0x8e000922cd7184c3f0a591224661910762093c8b72422b4800765dd5d0254edc0ae2be758f33e673,
0xad8370e0f33e6ad5b1977593b9cc0e9cad2095dc0901e9307f8e1715016940d241f8910010c8e198,
0x71973501435b5f8646bc5a5f388d664902269e18ad8005d2ad764f3adacf000915bac97d5f8b2acf,
0xb194050e6a6216d7e00e2b1c89a18d628f7b48002448eb3d3b51693a2568a94f9656b6731d90c46d,
0xb4c006218046d07410e1b48007ded25d2ada81d9784a5a80004ed45a4e895a26432476765fc5cd66,
0x6a15956400b497fb54001644c9205900293a2568a528aa5982a3169b4d88b4906b50009b266ae44a,
0x505ab404fe468e4b5c006c5b3406d6001884704a9c80e0366a93024922d5a56966098441d0a381b3,
0x609598a6a8404fe468e4564009aabc0384a9cad90011c4184ab56729a80eb60009bed3a5a955fed6,
0x726290c59191159000b6129c99c9a703a84b680059ed7622d95951947106b62ac2d9c9a5540a596b,
0x5d2ad765dc784370e0a5561e8165d656689a2d4aa54c8a5aa6a31694190965adaae67203a84695a7,
0x50e6a6216d7e00e5a6729a106628437ccf769d93636398116b02a4c564005bac97d5f87f0c9b513b,
0x34cd30008e565f7a80f3ab53b51693a2568990c91d9d9774fc7f2005cc651ccca1b5c973166b1940,
0x18c001d863766475d16f50d91719cd0c5cc634ac06e3d18c00541401d9d95bc2593c261f47d00136,
0x7dcd3a4e895a28a990c97f166b1a6a6210e40d981f56918ddbab5703ce472b1c80adc66462056084,
0x468e49dc00506bab6800785e6ad2d300174ab5d9784a5a8000a4d68a528aa5a8cb4d69621034d800,
0xa0277189c55fd8a636d6ac9f3619a58446578d71502215aeb7814359302692eda6110a6a1446acfe,
0x8158d502210d4390c1d65ae781280799e705fed636d87612da36c0041d0a38132468db36c003e67c,
0x63def50dac9dc002946d765dd725cc0944622e1c63e77284db2824880c4436c003cde3189c573971,
0x50e4c1f84572672056db00277761dd5c43750e4863c4c111d680c679dc002809e9204c111d680d96,
0x1033f524b6e779f17fb4e720384f9ce806598a7bdac50e4069dc9ac27700025765dc0e17109140,
0x80c67ac0009dd655a67c9c140a3181accfba02385c5d82809e815af53d9b5d5d39dc002ccb575a80,
0x9204cac04121a728440e9ad3745462211c81040071dd10c5c67419171c00725cc745d10004c111d6,
0x765dd7242528089922b024400668912180079a776210e40d98595697bd406b171761dc2809e09605,
0x6a14b429874dc005b2808e09179841a5696a5d82a669a341256cdada7a9d10400a2841104002946d,
0x22e1c4ddd04310e8d9716206f500db5a4db00198645cd7be12635a7694ee74000a5696a5d82a64d0,
0xad4f53e11639ede00084715c818add000a51b5dd7246522e388461c695d07b6dc001e3784a51b5c9,
0x495b36b69ea74410028a9dd886010e40eb26616960ab3b7add881d072591718319dc003e5131bdce,
0x6904f120f93cadd269dd69865844db001c7af8867f1db324db5b041b71e69de95a5a9760a99a68d0,
0x9f165a7400725cb0c5c67398d645ed431b26c1dd4549a9dc00a5537725cba5a970c5c673ab9a6672,
0xa75987bdb2491659f1889de20b74f944c6f739aea74009dd91719d01bedd3e677001ed439b262124,
0xa269d7443173a777b5cf6ba77001989ddca9dc002946d775c922e9e661d0882de001ed431b0a7800,
0x19dd69004c0864819c006b89a456910028aa328ea3e91a4941530cd53000745cf0c5ce6b9cf000db,
0x761dd49291715ce0c5c974537a25715a54c7418db751519c007b69e761dd6c83773d71a45ce8146f,
0x1ef6c924455ae715ce8898d0c5c96a53c729375a54c9dc00b790242cc99de808e067661ef6c9b0,
0x890210881d93edf001ed4329e73d17761716b9ce902cd0869d0010b32677661eda79178dddd0de77,
0x6218a3ddf36b9ce88acd6a421900670004119ddb669c0ae1d69ce77a7598b7dc922e207404100031,
0x9aab8595fcb60c94de9d001f36c9b04a8f1195938e677001db669c0ae1d69cc0eb7dd1af9679b268,
0xa5a97094a0a6648341a46108152cf59e5869e4002946d775c9731d1af9679827762a689c40e62273,
0x745ca0c5c664679002be59e6062a689c678039889ce6a596d849106472954ddcb6c8a4765dd32c4a,
0x6c9245966faf2d975988a006b130f7921ae73825085dc0c5cc901935c63973c0073dbf6fc0066279,
0xa64d39c2497db16ad4173c00b3d5973c004ec4173c8e71c4100067a750242cc99e5bfaf967981f3,
0x7a2723245975a0212ab9a5a95a2567b5e6862180628f7472b2ab98d7156959585502b59a96f3d4f8,
0x364cadc2480e4810e61002d697db76ad23511a89e400404fe468e497c002395873d9a13cc1731fc,
0xa7400439ed43171501438c5695ad8f6945e91031725a742679609854e2895fd889f04aa867298629,
0x8b881d0a840056191719cd0c5c9635a73b971695408a56913d039e6726098512938a257f6227c,
0x1ce8d5ae6c0ee73c0071dcf219fc7a0c9165d680a61661efa769f3cea1725cb0c5c62119188086,
0x6ca61668c17f1e8165d6b01b00b0ee815aea74003cdcf0c5cc655fc7a05975ac06c02c3ba056ba61,
0x5302c5c639528007ccf373d2a0c5cc6c1957a2d90029d661eda79b27a19a3cdcf655cc0c6cf001ef,
0x74567b5c006fed96684f305cc7f1e89c8c9165d65284a59eb9b5e96622953dd1c64c99715698158d,
0x59e689c40e622739a965b611c40109a55972d9c9a59e860ad697dab511a842923374860004f30668,
0x3b9bd001d16fc3171998645ca5280010574ab5d9771020dc3829486b3ca41d54a6613e62ad7985bd,
0x669bd3cc31731956f400661ef6c9bf4eddba85c9668316f5bf00174ab69d764376fc00739cf6b97b,
0xa018d1bcf988084210006f5986fdef4090b6c97bab4ee8e1db67e80668f967c007b50ca79b25ede8,
0x8719d741e343171350005297d67cd47bdb2210a5b79d94ed74210004090b5eead3ba384edae715ce,
0x62180ac99f3e59a3986f739e63d2b3ad4ef3d516378d40009ab75c58ca206359f000a51b6dc7248b,
0xae1d6880f39cd7bb7dc98e08b2d50b350003510242d7b3250c3f63866280195dd36e89a2965a327c,
0x399e001455096e7e06719c0071d4a4d8004dad436c002188471d7d5e1405e53b351db6699e675c0,
0x3e8ee5c54c5b5f89a16903ad59a99f001669a8b13ced92b1cc62831719ce644993b9715316d7e268,
0xb28db7f067000d3a4e895a264679bf668f3b65957318a0c67167d9e001fc7dcc96fc00719ce64499,
0x716054f82cb5e3962971274f74718d5a54ca4e954f80019d74ab5d9770a46796eb25f57e086a4e89,
0x6158195cf56cdaa5059e001022edcc2bcf366ac413dfc76de89c8b975974765dc1282a1a0a40dc75,
0x4010967a6f5fcb8619837290148db7678006cce050522591ab384fe7280062180b4ad5ab9829da7e,
0xe024931d0001177cd936b9c5739b28898d0c01c6a5d9772400e0750864c920c5051379ca6853169,
0xaf9c0ae2c3755d6725cc3e5674e8b942c466798a9a0147424892c2e765dd098359302e00025765dc,
0x5be9b93e9cacdab404ef354ab5682e002ac5318d3e8f72889d8153e0016e7d5f84faad5b14576e60,
0x7710266a60305cc0a868291c57f1e86fdf77d4b9182c75b58a1f28ca3a984f9193b9656366b5328f,
0x5d577584c1001d69ac2c8143701e6e1f0002e6c79ac7c180000b8d3a4e8950968a2a945d2adb05d9,
0x81509b4ab70d1826140d9a2ae955ab6c541304008e5001f01e048147d5f893e680e169aba8cacecc,
0x41d856792c2068c5482e0019b5d4cd74d9e000815a5064f8003dd8d306ac4fa195b56b7d5f80dd69,
0x17970765dc62180668b10bc68291c9731e87de630a9c5738c375c60800c162a6e988371d4149ad81,
0xa328ea628fa6467001b07a2336395b86da5180006f97d19c2eb24d3a4e895096859ac6a2974ab6c1,
0x9c582a3169426d27440034e93a2542a2a945d2ad7642f7302a71460400ee6355b19d6d5a5f830400,
0x3280e9d28559414401096c1d8774a20bdc9732481182a71424930605b0a200293a2568a2a9462a96,
0xe500426d56c1d8a5424a5a9792182a65846a10a304003056eb25f57e1d14f53f524c959d8a42e68,
0x98639400ee26dae91e335c02c88a05071d90de9d001b0181dd0aa610016c93a4c5a9059f4c575d65,
0x4156d7e16aa74004f53f52592719cd59d8a0c5c97318e9c64611855304ff5a9f47e1fa30c1275a6e,
0xb5c006c1dd0bdcc9842a71661001003b9696b9c56355b19ecf0029da4e896328aa51679c6966268c,
0x7c5b2289c37ba9d34e93a25426328aa51679c58941570b5db0985d85c8a2001003bacf6b9ce91c9b,
0x3eedc0017bab0ff5316a7ea95a5a97612996a1a43eed800293a25765d800660a25f5c37b9a2a7400,
0x9f565400a47657353295a5a97a65a8691a63bed80017a5a9fa400a47657353295a5a97612996a1a4,
0x5228fa7290a4a8b0017d70dee5d8d34f5786499d719cd0c5c9b6289a2e95a3296b700059ed88a2dc,
0x458ef611fa154465a9823fe7d5b1659313231cdd486dd002895268ba546876696a5d73a328da669a,
0x1b2291d9775f1070ad8f62e3dd7277c9d659d6258300850b80e481104400296a5e996a0d0690fb,
0x7424d80ede7c5b0761dd5c82a8881ba14b8b80e04c920488e1014004290148cddb80002b4663dede,
0x1824e5b005000ff4167d5b1905957f11109492d2154462a6719300531c50314c6755d784a6d0e418,
0x14005cd6f766471f02b11000ab2dda54055a9f87e96d049d65318d3dd967c5b26c1dd4542a118a9,
0x635f16c9ae402468e565154462a67d9bd6a7d1f87e8c130d6d04a331114ca5696a5d84a65a8690fb,
0x9a1b26c00e4027459444001c37b9f0649c673431725cc63a8b59c056629d2a0a991805000053c593,
0x772e15b172742229341bb88004aa336482c75a100841d936e10017407222304006629d629f1295dd,
0x64df16c900596749f80eb8a68b8800719ce649ae7cee3001f16b9c57398e0c42b01dcc8e605284c1,
0x60d07b98000ac1b936e500068765dd5d1b07cd92719cd0c5cc639930723db90003c6e30c5c973046,
0xa9c57396c5c98e74222922e59d2855941442672b9a96a557f2e2e0381b34c9b766e511100061182,
0xb8d9273d175b18e72e041181975e4c316e200044b8aacb91f16c9b0761dd0bc371d875725cc98446,
0x92212065928118e45dae88ae59d28559414426689cae6a5a955fee06cd416a9ab944f262e51001c6,
0x6b9c5182e7000f73e9889bd65b917f60a95a5ae7002e097db36a1ab512e40016c5ca4c74050315d7,
0xb9c0059c44b9ee83dee364dcc0c444001966226cba0007c5b26c1d8774371dae20c5c973046946e7,
0xbac008c6405d2ea0001d93421741d603ee90019664dd69ccfa0acb4845a585e2a5d02564a409341d,
0x84592baaeb9d2855941e426480401493272b9a96a557fb90c575c198118e63517040000382b9cae9,
0x6404443a9e7b5d8775710dc76b8831725cc118100a9c5638c185da56361245d9204000b9e2069612,
0x761dd5c4371a42f725cc0a9c58ccc15c9db66917ae1d66363785d0b22c440013f148c97f10b420ca,
0xb9c000b869765dd5d1b04ee937ce9466ac411000af93a040d4b08449802e7cc69775b004000a79ed,
0x1a4afab633b9c00b9d3d3504411000a4e895a28aa5296a31825a509492d2b826660d07410e139132,
0x412e0740e41fd1dbac000bdc97302ab9e93a2568a5188a5a6f6096542524296e451572b9c004f53b,
0x101110ea79d877437b9eeb4f48604000a4e895a28aa5188a5a6f99a8c60965b99835ad0949248,
0xb6673b8e375b172b7dc9b350b119d0b9c00711f3668860013d4eead5d1d9408a5b659a7a1c46c044,
0x866c1d877437b9ca5a45c5739ec42d8e1beb875a3745637002e776de8ab6e70019a702b875917,
0x2aaef00248b96859d165424c812df6bb80088a3d186ed0016c1424cbb0001d9dd6c1f3648a971ae7,
0x7318e11aee0deef776ee002f0766101d4967daed5aeee742ee00174096edbbaf00003027e857ecfa,
0x5ad6974109b925b609854e17f9d02bb964d0762e6b9c58cd8e94400709f37c6ac649c6735e50c5c9,
0x75a370004314e56bc0003cd175b2ec6b9c59321168cc5754b2882ef0022a849a58a80059c7594656,
0xb89d877431725cc5c43711a51439e4096488a992bbd8e716046b80c3ea72b9a96a56f08814c12c49,
0x3e12f6da510013f148c91d9fc42d0863846640c1945e4944008dd3f148c97f10b420ca642e7bb9b0,
0x66ab8755d63e64045c212e64842c1411a729a24c95ae631569acd374265bb81855fe579bd8b6003b,
0x63974070ad8f444001b0761dd5c4370e02f725cc7942a715ce816511a4af306337916c5c9671d5db,
0x97e1b69810001c47cd8c9c58062508aca3700044afa37945c4709f3219f1ab192719cd1a1d90c5cc,
0x16eb25f57e01011293a25684ea8aa5296a31825a509492e06ce376c1d877571295e5515adab544,
0xa311f8a9697e00b93a510013d51555a4ca968e8aa510b492463de9629e8c815697e1fa199d604844,
0xa55095fee0110006cda86b544b9c007911f071658f6229d0aa2a646b8800a4d8c6268aa5271a5967,
0x944f09196c1a24e8a80bb88002a4468ce4e5b251000ff4156c5c9481119263a514fee259e7db7565,
0x1116a7d1f8b893da4e896328aa5296a316b5b64e7900b0723b8a9a30362e988230ce47110006498e,
0x1c0ad072473ea2e5c023321488f5679b98c4f592639cdb88006c1d8775710bdc9731e50a9c573ae7,
0x957093eee001f47e1fa0496d75ae2658f72b5c87318d0c42004ee3929555c2e2001e57f5f6081cc,
0x83e4d63870262e08758502e575519c874005b449a0a82001883dcad721cc634310814cb8d6d7d555,
0x732e72b41c3dcfa8b89d2dc9f75a05a094d5328c7d97025853321f57e63a456039b9722142809cc3,
0x604fb359544bac7b880070dbe7c1f11a1d977573b896a34e93a258ca29679c589bb9e079464081c9,
0x1f89a00ebb8001a1d95d2e2081c97314db9cad071695b5f53ea3db8268098c82dd8203a5b9ad85,
0x234da9ae03bb851ab934384dd96451001e071086ab18c625f1796e29926abb96d535f65d1d91d6e2,
0x265d9775735d14c5556d7d5f8649697dd00426d2158c975c9f5ad828029812dd6a642d690f53e181,
0xb89883dc517c59a2c42e982a09a86f73abb1a5cc7646207173855556345600193721cc63431719ce,
0x5b468765735d14dbc0006682ea81f76fdf5ac56d1a5d953573bbc00876c934e93a25665a2c6a5180,
0x7f0c9bc40034e93a2568bbdf1bc1bf63271620f764dc87318d0c5ceb8c99765735d155b8c007d664,
0xbc59a0ba607f2a04ee93a24dba52c4bc4007c593721cc63431719ce265d95cd7452155532936493f,
0x8f51525af3002f170dbe416f234d3d4fc05bc400a4e896318959e71bc800b8d6e041f57e0f140169,
0x75056001f65347576574bd4001a0ad765740723dbd0007c1051a1d9bc8207313d070ad649cd8b98e,
0x71086ab1f1796f3040d3a4d8cbc9688dd08b1ef05fef55b5f8bb98298e6aacd851a1d9550265dd9c,
0x4717f64dc87318d0c5ce50d737642f9aaee5b68cad4f53e18739d54ad400781daab2f100056bc5e0,
0xa4e895a28aad5bf7d6645b477501f1ab173764f10bdcc64eb50019a632f27c67142180622c7ac8f7,
0xa297fa31865499b955abbcd41429b3bcc0011855932f6000ed37952480e1bcc0061d8641d86000d3,
0x6b2228b4a9bdc003fd059f56c141a159506bd8fc3b4cc75ef3a5696a5ed07e984a65a46a0fbbcc00,
0x5fd859bd80aba0b95d756cd4fbe400208ed9ea7a001a16227f9fc00a5a9761299691a83eef8001a9,
0x9e8f69d4fc64181118559464eaa00981e719b980b48c882d85549750240001ef9b591881d7581c00,
0x5b2f73c0f13a607001a2676283c5934f167bcd6a5e9f47e1fa400c304af7be295a2a8ca3a8f9fd06,
0x14167bda7d3f1653b5fb024003a4fc330c7399d7950ec344f4418ad4f1675967d330005a97a961fd,
0x7c1784f53f50192719cdab1795cdd977031725cc6382a025e081cff4156c330f12b6f77d8d18a13c,
0x3b400780f16c8ad7d8d14f2d8330004d97d70dee6f9a2b7050000096e9c7024005d97d34dc37b9be,
0x5f4d370dee6f9f05e13d4fd92719cd0c5c97318e3b5e0330a8330005ecff3c16a5e9fd6c1dd9442a,
0x694ed001c37b9be7c13d0bdc973192719cd3b58e330006e9bb6c85000009140cc6ec036c80900176,
0x7353f0a84622cc99590834590882041b81975d0e3b0cc00192669c67353f0c5c9be052a56898494c,
0x75d0e3b0d1001b26c1d877571790ccb256e5d1f54093b0dc38094a5921db3b4f373dc0639c5721cb,
0x849a9072e5694faa16202f0d1000f38c1c0639c5721cb7353f0a84622cc995908345908820417019,
0x7b9be7c1927342f7318e0722b33000b256e7d5020dc38094d16499a719cd4fc317318e324528ae2a,
0xa568934543530ec001795c5dc8ac1c34400779c2141765ecd35e0cc769e95e571771df4ede36b0d1,
0x408a57a1bd6853f420c93b40070dee6f9f06893d4390c67592719cd6857b0c5c97318e4156a7eaf8,
0x344fd309659f180622b23d185548d9354f82f8005ed02344e9530fa6458d734d10010e4329e7757b,
0x8e6c08be48ac28125488530d1001a27f0c93993f8088413ebb2f9cc75ac49c8af12a95a26b962a62,
0xcabb0e9001fc3253f212bb2e5c9731d6b04af4eddb3ccf94de891a5d977491a004a070252822d,
0x724f34f0b95b18a594fc9f84622dd0894e99d9379e28a5318130a8c5be4fb9d0a6155266d757497a,
0x4f53f674c91493c4210b8958a595909d00e9ca621fce93cd8e736040657d002c14eec2ae19db0dd6,
0x325fc4219d639cd685904f20440d8a594199d26203884000842ecaf73084000fd3457d2117a34400,
0x936769e033344005ed71408f378d9d639c5721cba848b0aa1c2f8003b5982f8d15ed023cc844f53f,
0x8bc952cc006757d4f0d4b0ac3ae1c9731d57598a594f33e4b95b19042c4622dd0b16250dc2a738e9,
0x78dc06853f420c92cc00660be3f56f345fc76cc94fcd4b0ac32e469731d6764f33e4b30941c8e64f,
0x5eca05fcfd9f16f6224d3d029b226b024004390c5ed7178da1669084fcc92f8002cd0e4317b5c4f3,
0x2ccbe689fc76cc93993f352c22e46913ec41bdd6765dd719ceaedcc9ca95a2425aac1c129e18b6d3,
0x9e102cc003507721000004026e5bc706a2a8ea401009331365d8d35e0ecb256e7d5f8211405e53b,
0x7d5f85a5405bcb3a4e89a2a94a32962cc002113d4fd4932452629657f274649c60382b9883993425,
0x7e9fe91d89649c6734330ad8e98913204149ad814b0f56d8cc00191719cd0c5c9635a73b8be0016e,
0x6fe64344003f4b334e93a2568a2a94629659bd80620cc668776fe64330007c4be50d5b5bc675a5f4,
0x54169205fa34400649cd6391368d4319d6f5c5695ae493b4007e66e308ec001fc7dec73980066877,
0xd3a4e895a28aa518a9c58840cd17c4e662508b1d603b55b645c6734317258d69cf4918cb2a662,
0x5253d4fd92719cd324520c5c97318e42e12a84a969543871717702a3057600293a2568631889c549,
0x76ca3774a033000660cc3456e2cdf57e1035d9fc32578a4e895a18a622712cc002113f5e000669f1,
0x4f578324527f22a648cc00293a256852694621fca5a669bd8260d6541d04389326dd01469b8ab6eb
]

private def ch_3_1 : List Nat := [
0x7257669d435c5ac77cb300109492e0b9ddfb917276ca9296365d8000c42f8d8d10016e7d5f833084,
0x3d00d7358d50d715be495d8007e66e30ccc000b3439ed430cc34e93a2568525889bdbf5957f990d1,
0x501505cdd91d97a0016d206685e4005d90341aac5016d206685d8001f5695adf4938c398881055c9,
0x91c7176d585d2ad76452a7e420de209142f7302c0aa055d8006458d7357d0017a5b5f89a13e5ec00,
0x369b3544da000906a1cd3bda4674006618ab1e00331765ed031f5697d0c398814205d63d17d50d6f,
0x1deb168800765dc1d9dbab5e136958635c5721cb0a99369eb17c5a100299a6a9c6ad9d72da43e0ef,
0x7664d0ddbd000762a5dd88c350764d6f4000c6230881d93dbb001a15cd43635c872d9369df168400,
0x4bd5f66599002576cd41949ab3925e78c000340a9c80a0000e0a672029d06ee4632a4c6f5db5d170,
0x5ad4363443715c872dcd811937c5a56f6639a8c3615d70a9d9774175d01c76e0f02a4c1cde178d9b,
0x7d6645b54054173766a02942f731e664df1919ac5d8003257a8016d7e16941ad232182a61a1402ac,
0x634c856d0619d697e16d684007d6645b5405cdd90bdcc64c2a7158d56c67664007dd76438f768999,
0xdc386866abb96d5428cb2d5366d75322cc4b5b3505d36ad87550e239d0d684000bdcc64c2a71560,
0x5ac359320b000f54b8d681c008fe46081bd001a15cd435018d7216d7e1935a560418c868400765dc,
0x82eac5cdd94002f725cc69c2a7155b639a100143635c5721cb7342a765dd69c0d5d0256f500920ca,
0x5cdd92f82f7315b0a9c563a0b0010e3dd99686c75e8f64b56d7e268bb9699aad281d819acb7051f1,
0x5ed7a7e96d5a6eeb4a6a81d819ae0b50d912f9c6735a50c18e92025765dc1d81e50a1fab628002ac,
0x90a450a87c3b40050d405f5697d1fa3d0c2206628ac00b1cf64b62840c7d5a5f47e8c3206623d800,
0x6d5416ccce7495461ced001697d1fa91cc298881050f45f55b648ed718312702b731429a974ab5d9,
0x5d99a63189685987c4f63326e580ed32d063b4003d9603b503418c83d8008ad6f3b550a32cb66d75,
0x5d1d90bc2a7320b00143501912f9c65a56b694317264e8480b684005b60b50176000ec32d063d800,
0x8ac00624f95d9036856f91d695428cb2d9b5d5b5505b333acc5383a739747649a5d8000cc7173942,
0x5d8007d5f99926e3d96082d768ad035b540ab0be56c673d8006856f91d695428cb2ea06d54e504ce,
0x7dcc98017b40c7d5a5f47e1a18ac7176d74ab5d9771e80dd712fa4556c52880120bdd67302c0aa05,
0x204f45f55b639c5720980a5429a9747642a4b400324714b54220574772625c60b2fa2056c524b400,
0x685f85a47d0016f4b550a32cb1f59b5d5b5505b3339d2551871f4005a5f47e1fa91d6d4b56030a62,
0x4bd5f174f6001986287d1f4001deb618d5918c007c4f65d9893e47d40d0632160326281f4001f540,
0x9020f32889932150d4732624d78c1d616634b4009a2ee052639aa6b6142a765815d0f5901af6d941,
0xab92d9a8296ee4632a4c5d9745c1d9934370280050a401d9dd07435935760002a765dd5d01c6f542,
0x3d9430298d7219302800ab1737652a1daad508f60014363443715c872dcd811a7029005ada5740f6,
0x63431731937c6cf56df819d6d1f4003b4631f50e3dd307cd99625f73257a8016d7e16941ad232182,
0x145ae7cc51001f16c9ae715ce63431532465b5f8b3db0774a550860ab4ed002ac5cdd9264a4715ce,
0x6346207215188004c1f3625ae739f7a80317314d9dddd5b5f51d8ed0007d3b47d00193730311b1ce,
0x5cdd9264a41a4a573a6a49c311bdcc2b2394c0fca0051000ed6686f2c66073aa09a89976555abdcc,
0x5356d7d5f89a0c94fa003b400624f97019573031719ce6449a765555d0620010e3dc511f42e18aac,
0x3cdcf9a831730ac3d800765dd5d1b0508be3b9556b9ce14831732208e4af194f33d8000b8627dea0,
0x5094d2bc76765697d1f80707104a3d8be4708c1d98a6b205814b0f541cd53d8006c8f61d942ab6c1,
0x6c9cf3d8007dcf67e6649babbb05cc82d42534af1a5d95a41c91e2f08cf6000c9800f67bebbb05cc,
0x204ae6094c5496114d77820ae002a01bdc6644905552d000ed40cf6624623e542655ccab6c10c5ef,
0xb1cc3aedc973200988af050fc9ad813d5076152d5082e5d170765030dc2a715ce679a426d2c4ae47,
0x5cc2540d6f9343d3d12c354b1001425d2ad765dc7a02a739712a07c8e4f6000f6668b17de639a8cc,
0x330009a9ef2b1b03ce38194c30019a2c5f798e6a332c730ebb73200988149ad813d5073d8691c5d9,
0xc9094fc93ccab9c95942391c6479356927e8ca38f45f68f3312b56961160ce504580019b5d6cc,
0x6c2381600030ebb2bc1c724f38bc73196c0161f99b8eca187109e4793d69b9c28a30cc5498561858,
0x9a9ef2b1cc6c83173cac002a030dd95cd035bc58160001d869990c3001d9774587306daede17bc65,
0xb41a932a7878084b5525d4cd81808001856192d001b26b9b03b8f6001f716058001420baadb04f3,
0x6449a261d9775735d1035be475a68ca3a8f3d9efa1c2077e4f861710941f091f57e5d69b8eca1813,
0xc4ac001d9775743d9b0714be63955160006c1717602d000ae2c4ac161893e5c0655cc0c46d719ce,
0x725551f6c091aa122c1275a250b205298ae61298a65a8691a63bca6000f54b1b62b8002969173a46,
0x8a52c0002a985c52f98e56cb1001e86c2cfb5dfe5c0ae001d9775743d9b0715ceb3cbe3b9f87e831,
0x695b086cf4001cf3cc31725cc918b14b2a1639cd1f5913d14c5e5fa5b569af2d52c40056d912f9a5,
0x5a28aa518a9c580620a62b1425d2ad2b9892c4f4649c6734317258e9191322d7d1f6172980056cbe,
0x7318e118e92c567bba68a141492025086102c400a842a984c12fa172c4003d145ab4ae000d3a4e89,
0x62274a156505106402d5921b07629507a96a5e1160a99b81a6121a872cf269048001c6736120c5c9,
0xc5c97301c596a19d167bb848000372c5911222085c2f731740702a716226384800167a7671bba68,
0x5955b532939d29503af898a480e448000aeaf98a4e93f324527f10b121d9774585d0f66c1ce88900,
0x4e9f59d02503a4d988391600029ac95b9f57e0482b1d977574094f66c1c573948400be0c5c962969,
0x91a3991ca6b256e4e846161f5765dc9d03703a4d9c9d0079d603c0f000d3a4e8aa52cf29800b256e,
0x865924aa40ab448001736a6e188aad12000661f16c8480b5002f8ee5bd3c56dae7398a5943126dc9,
0x3b9ae715ce634317253c56e468e446595674e88b4fe74326ee0ac0e421fc9fa7263807ba60528448,
0x180006b87d7150c18060000f73c4fa5258845ec69bd8e72d025957fb909b002c95b8107d5f843100,
0xa50602b1dda79b01f4ee1200050974ab5dc180f73c4fa621b0b1a719bde84098c5957f73ee472431,
0xa2568622e8b1a6f0bdc95957f492e4296ad5087d001ae64dce73031180007c5b2120d3a4e895a28a,
0x4fe93a2a94a5a8cb996b1fa4892c3509a4c03c0034ee3b18a6001b2180f73c4fa6c010761dd34e93,
0x1f5f37b4562906c765dd731745cd93520f73c567622e8659d69bcb707d6529ac95b9f57e121998c9,
0x1f37b59a9802ea813ba4e895a28aa5048b8ca6599886005112000b256eb11f87f2d41200003c48,
0x299d9775745cdb0535005b5697e0ae000692969130dce7dc31732a5654f92980059ac66218014451,
0x104db42c41000d3a4e895a28aa50512b9420baada7ad97a19a144002ba9e774c3299f7668ae002ef,
0xa31885a50312000121b21f451b256e041f57e10c3b82e6b9c57398d0c46f7313c4aa77776ad1a4a5,
0xdc30775ce3d87d00069765dd5d0f66c1ce4ec311bec28e4f31945100293a25687468aa518aa5a71,
0x848ae000ee2f9a985cb1001d9774c13d8ae0004fb053b76ec2b0dc9ae1d63ccb90516c42c4674248,
0x764b9759e80dc2ab02050b048002c14eddbb0ac3725ccae1d62e50b22cae0aa22304b10b617645a5,
0x2051b04f373e640c5cc6fd952b800668e614400b256e7d5f8120d41442e2b99a76dfcaedcc5d2ad,
0xa298a9c588600ae2c5660204800051299dd3d9ce0c5ccb00653ccaf656646fcb10002e50903ab565,
0x731699b8eca18af0714da312d8bd6f5482793d9b5d6e70a1d42b80059808020006c84834e93a2568,
0x730310806d719df93e18409915c425091f52806587a6e04c1a0664a04569a1c11001fe6febb7e5c9,
0x3b573765dc2906930d9f7dc3173189654f90440040defb0469765dd2b989189083e56f2e5d62bec2,
0x14400a4e895a13a62a685144fb0411000d3a4e895a28a62a7162180020510442e509efb040800011,
0x13ddb7f2c4aedcc9c974ab5d9770b975a95a24af7a0370a9ce12a052a02c8e5712750344d695f54c,
0xb34143167298ae6189033f4c45c68885c336464d84023188005956998e7e4b4c260552678620019a,
0x2b72b8300d5c6bda4c9e01a2b8009220305262065c68483a05a4c2b8000dc380a9ce9224c305dc,
0x146c176d45afac2b0eb8725cc755d6628f33e4b95b19042c8b119d02b9dd0dc2a189c592295be011,
0x5309720684144004911525c62002b8641d5758b942c8b118ae14400a5537b4073bd82e0002e7bc11,
0x3ccf9725cc5b09e0722f0b8517f0c92e491281d69e2028b6488144a08e729340e0cdc6644622563d,
0xb12bb725cc9ca622401a324b975a95071028b65c12ae7ae6b43317f6167c621035a4c25484a002c3,
0x5a28aa518a9c6966228c6096940d06b4808000d41a5d9775740953bafac2628516684f1be60719fc,
0x6c1dd29441001c2712ceb281100108ae6b29998003c004d80f1059812008b256e7d5f80444aa4e89,
0xa2a94a5a8c6096903c11105b2515e0491095d2ad7702db91c97945b0440000c5012000045b278124,
0xab53b7aa24ae1d608821075cc93429128009ce6a5957f49109b82e7acdc903cb610400a4e895a13a,
0x9cedfb35cc73a240a41d934410002f7302a3044f0004a1047d0bdcc9a02a7383e10400bb83e739cf,
0x16dcc65462001740953b922b875ae605272144007a9e8ab4500004159de45d0254edea702b87584f,
0x51d48696ad86c4100041a5696145e459c4a1887d0bdcc9a02a7383e104009ce6aae1975953b3e524,
0xb410775e50dc41294767b10249291715ceab5690c5c97313b521376554c455a3104001419a106be,
0x1c9f65a5091eee09f97f1ac001d4a57d9245a46200174ab5d9408a5144001ac4c9204a001b2781b0,
0x77c9000073bd87d00101428dd371321bc00782ac79462765dd094261290b1b5c9b9c8b1182e2ba4c,
0x2f0c89fa015fd2db587d24107410e14c95f5f8bd8342e0018099983504904046f6ade2240006b5ca,
0xaf9c0ae1d5759673ccf95b1901aca8291c6765dd095732784a42c6d7248b1182e23cae531694847b,
0x2b94c5a5fb1ecbc322014b44a9ccb99f97fb58b8240c5bd86b000290764d93c3509a4c128001453b,
0x27e1e78887aa2043bcab6915a829751ac00241c91ad37316f61ac002eedf9cc90001c97308b1188f,
0x59cf33e56c6406b42cc92d44c2e6489ce6c0d6df075c97324f23d3709ae75318094169b452d7ecbc,
0x254004090b492ad5a53b7dab8758c8131ff244002a0a4719ce765dd5d0255cd3b89148702b8755d6,
0x73a241c9d90dc2a9cc1d0a64d1c8000984a932731c8b97d9697ec7bb827e5fc7200195701cc4ec5b,
0x7308922c4659ee7740724dcc5bd81100072774371d6487d84c051699a1fb1eee09f97f1c8002b83e,
0x184fa322e07d9690b80004441709c42199a0b86b782ac79491254f33e6ad5b197755d64ed48241c9,
0x1d468639cb191f6812115ac16bd86b00296a5d82a669a0b82289174ab69c7725f6ac41001c9732e7,
0x9d441001e0042ac1b9c6739e564841a546b890227302e1857f3ea7e9d07bbb82e00174ab5d93ce35,
0x5a5657da74320aa4507200296a5d82a665f6986b000417d8c8485652c274104005a44e7ee682f07b,
0xb8a41b1d9775c97317409573118417cd92719cd8498e3a6ed1c9fb464c827df6922e512e850b800,
0x959d05a64896ee05e5826147b4e27e5fc72000310f9c99a2ee11a85958145ae4874072001c27c567,
0x244003ce35639c57346e811ae0aa203e88c2240059c751c9c6739926b9cf3eaad5b224089c911ae7,
0x755d70660463af813e95844915a509b81035fcb29d22068e3db941b73a4d0a48900256530c668cfa,
0x791740964822592719cd8486e639a513e20040002243108a2422400725cc11ae72256c3a6f6848c5,
0x42d9032810295dd0b9c27c567105f3648a971810001b26c1e00b8000b9b2780106c02d775e50dc72,
0x6b6ad5125f86da604000709c47c6377ed892f1d69984960d074111b3844f0013d4febe32452421fc,
0x44005b9f57e01104293a25684ea94a2a966080fa316913db20b9d8775e0491095c4a5b81e5515b3,
0x726e7b91825fd859bd89420c955177672cc22400bc98c42271bb9809aab25fc720006e13a359a18c,
0x6097f616989aa6fa669a6269c421ab324ef550ab5de0a2440086da55315b5b5691a10996c728d431,
0x6489671a100c5c922c89000f38d58e715c872c310aae72449100169595539bcc9625082540096ee0,
0xa45247386e5b6055950e9bc3b24400225e45d142534a55a524224001d49549109295425d2ad22491,
0x986f0254006fc370e0897e09150974ab5e45b54ca328e6969886e99a6a90a729222400144a52b14d,
0xa94a63e542655ccab45b40889000691414266ac124400225f5990952949142ca32240050974ab5e4,
0x139d69c849471899bd7f13ee0acc910019a16dcc3cd9516c006c82e761dd7817179489246646fd9a,
0x18800126e6472b3626e09bd7f25c005d2ad76502291e0ab1e516df1bc068bd56d7e0725a5f3424bc,
0x471799a2de6480c556032200c001e0ab1e55356d7e169189d9775090949f9204b758979c84e7cc56,
0x139c69c88f126e65551ca608ba65896a26f5fd01b59a6506116aef40720f6380c002f2630a91c9c6,
0x8dd825fd859ad5460577670ce74c0c001f31b84e71a729ec8f124195551c6409e80c970000c7cc6e,
0x5fc4fb5a98506996ada8404620018c1ca682b44e3c4970006427e4812dd60310242cc925d8c5e6ee,
0x188a41b1d9775c9730255cd4d5b5f85a5fb32201031e225df31b8bc139c675a7223c495551c6266f,
0x324a0920819cae62b95523dc98602009ab3a951cad07e616575519c2b800afdc0a94f92b8007c6f0,
0x9bd7f2e06f0300078919194ae1b5c97308f655553e6b8759892f26f8797faa101460fe38caf0010b,
0x95697ecc8804af27e4820672b9a980306d408ae03000725cc23c0c655553e4f3ae29975aa5625a8,
0x31e0ab14d7956d7e1697ed241b5c9732e7656e03e57f6266f03000290a8765dd719735356d7d5f8,
0x982527e48b9ab3041314d4ea188005dd9cb30100001034e93a2568a528a225c271091508622199a,
0x9a272269d9774490982527e48b9ab3041314d0ea18800655c0731550c46d719ce11c9a765dd9a272,
0xdd308143b188007cc625d1d9269ce0c46e731f1654620014d5b5f57e1697ec627c46e2f04e739d6,
0x535551b9a34c2ea3e83b814300f5d69ac490742ba0e470383d002ac794620b9dd268a6738acbc06e,
0x1bc007082e774a52b2917386e4383b814370e66e188003e4627082e0b5dd7909a299c5739742b18e,
0x40ef545af188000f59a63062ab06fb89f1bc2f55b44e9a03d0002e774acbc0681d8759a953bb96d,
0x9a96d7e2ee5a40e631fb9c9f32f1d60f811738491bd82acc62041b154411001074111b3846f002b3,
0xfd825443e0028c58551334620003e1b960984c99a92ebb9875b68c549513343e001f1bc068bd438,
0x73c31725ccb9c3e0f800990951d4000dc381d4104c43e4c03b814990a8fa9a82b91c625b569bbae0,
0x2306f0ec8580c11000104c5353a83e000111d4380f98c2066abb96da3062acc10044001a26120400,
0x795e40459ab66c116cf99926a655c0730370e031719ce73c99bd4fa5b5f8bb9690fae7ace3c89d82,
0x41313a98b589abaa65d6143e00248b9ab3041313a9340ec4080c3d001e00f5425d2ad5c1d977171,
0x701c8731551b4bf23c4723218a0e680983d27c357883e6cdadacd44609a433d073e1873015f0f400,
0xa0e6823c61260491ed551be6b639828529806e999364f6a09f0d4267883e06c00668863e4a871995,
0x8043d7c46c725cc06d8cbba6abd0b79ad8141e073d582614c935954044003e5f32a04e2f1c6739d6,
0x60011711b20b9d8775e07b1712945002000624116c9c2291d9775745cd425356d7d5f8095697ecc8,
0x40d71621439c66f6297f7b5a79e40c00166b19886000a0280002048032c934e93a2568a5166b1a8a,
0x56182a3169b5a5f6ad4433d320458060e660300041d043881100150029fe6fdf55a6645b5190bdc9,
0x620cc998387647e0942692c3d0018060e6606c0076deb5d2ad765dc4d9e17a00cb256e4ea967e1fc,
0x766d12943e000fd40db7469016e124295dd7a4a0bac40001c40f5037b58862a710f80038509418e3,
0x1142ca53907f764100942692c5b001fc0f8110f8006e9c7140005a5320f8403843d425da38d73,
0x9998c16d320f5da20c4f6d556a3ccf03c006283d7ccfd1016b6dd0b404a51fe36740317264bb9c3d,
0x53928ab43e00010b8135609b55383d002c95ba964e9f57e05106d8203e8ca356941d046103e62671,
0x630f926995715a46395c16c006e1a855c4f000310bdce9a89abb8f9630400028cb2db56e141041b1,
0x5b68cb2d416d46c0005b5b68cb2db55054e6c6ad4a062001f57e04073076609546158798cf5bb8ab,
0x6ad5462544a34407268f69c620017f9bd806246218800a32cb6d541539b1ab5281b400338100e1f5,
0x5cd415110ca328da3cbe1b400769ac77d71779e75cdd92946c1b56d7d47618ad6429254058759ac6,
0x4c9016dc75001ac77d711b57f9bd88601894d1756d59b539d2609847e87500125404a5765dd6c5ab,
0x9bc9a5fe364056d7d5f86aedb99941b987e92c810007550da7725cb0c5c6635913c4f76226f5957f,
0x5128ca368f2240069cbe72cf16348500143501a7725cb0c5c67398d644f188cf75ac2277d4962117,
0x3399c041d2205ac77d71214896adb5404ef55d7f691cb7366f069d762417422043888d4341a00141,
0x4211c2244f55dc972d6f6ac31739a493d103e0f524da939ce28bd2b269d95cc6200062028511d577,
0x6458d3dc62001ac77d71189de5cc757654f1016d1880069c4f13c0060a8c7e16d1d4000288562051,
0x50d40029916345188cf708949621172698e8da185b4e49990494983204005fe6f60189189da50d88,
0x231de5cdd92942f26a643c0fc0ddd3388de3f8620000a214896ad183f9653926f42d800448c001da,
0x77d71779e75cdd92942f26a643c038ab43e8616d7e1925a4f94c989b183e0017767062205ac77d71,
0x5fe6f601894d188769ac77d71779731d5d953c405b41a0003e029325966f60189621340f800769ac,
0x225b418800769e05c440002b3b9dad72d827e944611a43d43e0001a6cdb813dc972c31719ce1883e,
0x609847e891001405a5f86856d4388d001b30f9df1000a62134470626d5405a5f86856d4388c00144,
0x782f1101dc7a574295356d5b7188ef6bdb6715156918e5588c0000a620514d11c5d59b7488d6d54e,
0xbc440761df7a6d629491b9dad725cb22431739a32691524400405356dc910017f9bd806248c245da,
0x1cc006040774c98001a345e2c639aa570f21745d00107474e12790e8198f254006018947493001e0,
0x502406d16b2545d734735b4e17d41b488c917d541740043a3663e040644375d862626760e5555073,
0x3f85f0008c2440a144939c66f6318a594634c900425245d5b766ee02965f765dd3f9b3189ad6d543,
0x6d47300180624114208c00100492ac3911e2040017d446a1c972c31719ce20473001ad77e3f6ace4,
0x602f1101e977c11410a53f0d8269ce83031726e7b303a0d9d71cc001448c9bd6540109b807320462,
0x1737a40a621083892b189b50e8000e2640bdc97302a715ce0e9d705c3681a0c6901700073b180a,
0x1d54f5a56d7e01a000b34acf9360e23d498000626d495001d2b30177643a0e8007680a6211c23493,
0x6fdfe7d58253d695b5030e8000685d5dcce670735fe6f6018924c3a0f9df10171029884010825498,
0x76940029886fdf52356d40c3a000950e83e5cef1765dc4e43a001e9778a55c5df7b1ac0f80002988,
0x1da50d40029bf7f1fe7d664045695b5803f671628d1725a742524b80e417d1e1885d0017f9bc3a,
0x765dc4e43a0000a6fdfc990111dd809c66f6296517eac664f117c003f4d1479c95c5df38ae74285f,
0x5a68c53c62002ac5cd99764ee295ac7985f000910f9ac77d7376539174003383a1749517c3ebc573,
0x40d9b6dd6b621013f91a9b5b831d86492551e4809305d0005d029fe189b3b59d85c46d1740025532,
0x1dd4e17db540ecb5a45f001da5000a621bf7d48d5b5031b400175da5000a6fdfc7f9f55a56d4c8fd,
0x6d641639a4a729b0e80003c1aa81f70e85d5fe6f1b45f0faf15cdd97713906800029886fdfe99182,
0x5a5f85b4b3439313645f0016ea59f86085d001425d2ad77171779e71d698545b36c4ef4cdaf6d9c5,
0xa26945a17f0680a9bc0c54180625884211c5a5f85b4b3438983e4d943cf83606d0003a0298846534,
0x77dd0accfb6aa130884a73022001b36bcfb244007158e3ce41ab5a98888000095331b31cc0034e93,
0x390842e7e9c87f329811cc22715ce2018e0c5c9295dd3cd6c1f44a0009153d415a4fd5ad71761dc,
0x6bc3f7386d0014f505d35a5ab5f9199656c260002cc4a12800a4e951f400a257fa50844f53f9d0c9,
0x7e1821f6895fe942113f9d0c97f10b9f8ca6047312967ab173765dc9beee0dd806218aab8f54bc98,
0x5cd67764739beee1d96360188628917392f0fc4a002931f4d3174a400289a28990006db256e175f5,
0x5a01a9bc0c50950601895d2ad7705f5c44a002c95b85d7d5f8a5182211789d0c97f10b9f84a32981,
0xf83d4d9605f39f8e71b4006240c6fdfc28c3c992050bdcc0a83c0016d5a5f817c001b44a34e94,
0x2e44c9aa48bb82424aba8bc92001f6322537ec6d354f13650f36111452ad3253b4fd9aae04c7586d,
0x14124a7e604f574daa682220aa6abb87b62cf143cd728c000bc2a7302a000c94fd9a219c0ae1d6,
0x248005d46d5a5197eead5b0c84ee01614a6504a3248a542c6d001b36c6cc3bdaf738317320a650a6,
0x65df128c0053d415a5ab465fbab56c3213b805852490b9f8a5604f5261aa682220aa6abb87b62d29,
0x4210b28d1921841669953cc86001f110441000863c5f19d0aa21800ab56c4ed8e11a4188ab775457,
0x725cc2b10842c862846d000c94fe766684d65585ae1d5758f3298342e56c5fa559a90d62eee2b000,
0x19400144a51d93b4090b4fdc0668651a4f96409e80c8706211060001b4926cdb13bdaf715ce81431,
0x730a321c003253f9d99a13585ae1d6700592e44c3ce6a9216cbb8240862fb68a65d564322537ed69,
0x9a9d3bb98b43cd73c4411ec4d451c019400715ce81431725cc21886001636c491715ce4ce050c5c9,
0x489819f965465fbab4e1578fe6ac6d0017f175829be946006d060654210b9f9813d4875d4860a9af,
0xa314121c00324114fd806684dae1d69b0b92180058c6d3253f6684dae1d61655e6ad013f8e31b400,
0x816039202a058149ce119cacd0a624ba4160013f104527cd9271a120c5c93a446248004665f5a5ab,
0xa64d00a400a249959c65b586d2190842c87ab56c4ed902499a70197755d6241c97304622eb7931d0,
0x489876114b920520906d104927cc6b64a1210400669c065dd63cead5b090726f61b4004f48319400,
0x711c2ab173bc5d9771e70e037060161f4a4a5a97196be0a567104c94fd4b66986756b8058004210b,
0x10e481ac00058845e1f14f4c9662be7f1f37b567649c6734317318e64cf7452e8659d62dc41001da,
0x605659f86d0017f1284a001435015d5a574ab5d9465210dda55ae1264592910f30c5c963846811d0,
0x59492000f18d03172446bdaec315d784a1a0658d81090001b3b58916bd01909878397c2180048932,
0x800c82a218875b09262a442403172446bdaec315d575e12844190b203064009c6ee601889a91b,
0x2180080e4810c4300085400320006bab1731cdd9770371286d0659271a120c5c911aec90887b5819,
0x90a5fb59ab57a9c21c002641906400294a1765dd5cc2550d405a5210c96b10c35bda4c7247f05672,
0x2180059c861aeac5cdd9770370647d29296a5e990a69a489849202421d6c742f67247f0567206400,
0x1286d240e0391041ac0042923605659f8900007d29296a5ed60a563579b521c00431982fa1c8802a,
0xc5c969c6d501695ad21bd8430d443000735c5df242e71b4001ac8021971761dc77d746b08726473,
0x9fa74500070ad6f160070009910d7f12a74502400ac1d5ae4dbd83510c00430be1b4006961264636,
0x328192cc6b144a5285d97761c0946d69612646360c5c910c7d29296a5e990a5b448932611655a648,
0xdd39b581821d63a71b506400779e95c5d8770375d0870f81806400211784f4c914abe421fc42d90,
0x461ab51141340520028c53c4f001a713c89405ab10c001f4a4a5a97a6429a6819ab173bc5d9771e7,
0xbb03f569194a4b01ac005044f261ab6a96968121466ad8882a9aaee62c7b4a458002d61889513d69,
0x6c4ef1640042e7e604f51ad6316058000916c5c57388069031725cc669921188b69d3f9d212bb8ab,
0x254f5245c56d98e90452000c94fe76669c0ae1d6614803ccb9130595b26a922ee090218beda6cdaf,
0x16400255b73bdaf6d9c59058e1600059eac5cef1765dc79c380dd39060525fd829bd801667e16181,
0xae04c7584c001089f87f6042208800b58622544f5a5232044f002749cd9aae06b001c563a41889a9,
0x6499149de7a571761dc77c375d0256b0599202a13d7f6086bacc0e162721310b08822000c94fd9a,
0x91031725a7b904f001191b45f130005c5195945f9bdde6018912ab24204a0016eaf93a7d5f801dda,
0x325936218f5826f8116514d0914c005b45f7d5320e0110401b6cd4104400421899be715958a63121,
0x77102129da50c4c14d7f9bd8924c220025f6adb713c112cc633cd8e715c872dcd0a9a76466426d0e,
0x231919be4459431725a79e4110017f1766f541891289314c00088d3a4e8926542542945a174ab5d9,
0x7e0847686504400a4e89266945a05397dab04550a329604400129da131a513db786c11b58b358e29,
0x117ac07a4e89266945a00c0440034d6e7d5f801c0700022515585d2ad765dc4081134d3d5b9f5,
0x440004451068d301d3b5b9f57e1da5181926452779e90f971760370600700293a2499a51680681a,
0x91819000181017110de7b5819001d877ed66b2e72556324101428de060002a47a75d0b1d0a715203,
0x2a943165a95c9df84dac25a4608800768195fe749f567779e947d71771df0a81c6b05990613258aa,
0x5957f47c1850d5d68da70c97277cfab9ee00600006173765720a859060009d27d59d1f90c2a905a3,
0x7318e044181f696a5ef87e982a6429b419d482f6119a6315d784839109f5921d006000a249906422,
0x5bdac936460ac5c98d0c0ce62209505a56b924220015d514590640034d3d4fd6c64990719cd0c5c9,
0x1f849918a973a360a813002430a82f019c5739cc06572771df072132590b2524808943885a308800,
0x659d69a41f0ae4d0f800719ce0aa361719156c29001da50d402346d5a56b7e1fa93a656841275813,
0xf9717786d4315b6603e001d8771df278206b1cc072130f9e90a8068143e000292a50b918a71710e,
0x129acb9d15428fb68cd56913555cce01c0077d725c62d071a97642a816322784a002464559310800,
0x1dc37b9be7c1053fc18a4e89bc98c6251f9c5659c181088135bc3e649c6734312a5c97318e42ca7,
0x884fa659d60a81f12e36920300680006ac934c18001c37b9be649c6734312a5c97318e69c4204c00,
0x23f6f4207319864c1c43a213e9967582a07c4b8da480c022001dc77c20725cc69c1c9199864d0e,
0x6442a8d81a0001a08a465c99864e1f438fa2d0b27581a00031345c66443e0023e089a77261808022
]

private def ch_3_2 : List Nat := [
0x72c1c64c0d580791c64c0d648934145c26b855813d4d66d934088001b5a50f9c9731a7068a9719ce,
0x3dc1a000350bc15765d00824f8fd700540073246661933dc35000a9719ce6442a765dd3dc2568dc8,
0x4d3da4e895998c0696717ef25b5f59c6ee9a0326018898d6b4186f32022055a7725cb0c5c668d91,
0xac1d0c24d088001b50c56d980c80059eac5cdd99c42f725cc6203569d5b661933c422001da50d40,
0x5a56a34e9326467a50130013da4e895998c088325c5dc77c206b1cc0d64607188659d684e6907c29,
0x2204d92719cd0c49c7318e3f0f0108a76b1df129715ca2d6a5133c5984f18862a7159cfd5be47,
0x5b44e9a03e0028eb2e8f6e1b55586c0d400765e95cc29000132a5c6739920a9d95ce366619156c13,
0x4586c13000a3067a584a0013d56e93a2499a518c2b5673c43ea328ea5a98a3c35b2e9b6d69c0d400,
0x79c35638f0130d35a96c7e2475b56f9603500293266941296d7e16a13299a6182b584313000691a8,
0x4f02df57e0385a65a0f4520024eaddd75a4289683d13c005a96c7e24e02c4c002f1ab173771a7,
0x2059342509df575c0badc590019263a2a3f0f0454a768e05130d3a4c99a504a5ac525c09493453,
0x538590016b165700766308c0681452148000dc309ba6b0180600247164370c03998a6e038069ac59,
0x8d6b98a4e0340b8a8590023b1656a131f87ea3a049d62c84c00052a328eb2e98a3c956d69b33a9c,
0x91c1d0020508d709342775e62adc0d0340013c0d9882809e4d5bc237d03d08c005aa967d1f891e8c,
0x5998c131a3694fa1641d0368cb2e98255b56d0ce53a9ca6c130016b1480d8480d0003901a620740e,
0x7b9be7c01a04c290a82f715ce725cc2a49c0d5de5c5d8771df071acb9e139185c438534f69326694,
0x7244669d5806800771df0601800142066c90a9be7c019001747b9be7c0960bdcc84c1c06000061c3,
0xb58430d4006083aa6010a65a80a0000a82f715cc8158e444ad9142c079d608c00b256a6f9f09282f,
0x9bc386003a725cb0be6abb80e632727b8f34aaa7638bf20e450e80069d580d5820a2987b8da0e800,
0x7d6689c838632a77ba099143d000185c4405c9de79dac93c24068d3a4e8926550a516659d6d7d5f8,
0xa50355b5f57e0280e024001c972c310bdc66395868cf12fc3db25be7c03d000d3a4e89541675b447,
0xa64f03f135690ef3ecde0a0006b1df93d715c824779e73c03d69d58639c07142a7c2c934e9326550,
0x5a509b8182a6028561a50343901a620380d002050342b98d850cdd70d8104d5515d4a60340063858,
0x715ce725cc91ae7072131710e0356a7e1fa924127596c2ca3a0340034e93a2499542945998c5ae49,
0x88007b9be7c02a0bc22715cc63842088007ac29065700e824782f1101d8771df5d1ee6f9f00a82f,
0x595671f022000d3a4e8926550a505f4996802828001d95ce43b2574508240001908974ab5dc49d71,
0x1908970061715c9003ba420a2c95a9f47e1fa6f9f049a470a82f049c5739cc2b42b8e5a30cd3c,
0xa2943f56d59df5028376f9f008c0d002c9069ee3c1927358e0680070ec934e93a2499a516803035,
0xbdc668d913de44669927c13d524190000d09019089706b1df93d715ca4221558068d3a4e8926550,
0x87c068142c755d60d03607a50936480cc149881a0003901a620ac0e91c06001680280a001c972c31,
0x5c80b63a260640034e93a2499a5166029ee6f98c7c02a0bdc5739cc68cee886416941c7718e5ca1b,
0xbc967080267266fb9d80620cc0413401c00065a706ac95a9f86f96d7c06d0a9c55ada568e4993a41,
0x3dcad635c80340001c130d40d769435015d5c019765747b9be90df05b5f57e0255a8d3a4e8993d66,
0x10a4c114130000db256a7e1f25b5735000d000d3a4e89266945980a6f9f27c1f15cd67661439bd88,
0x414ff7c1f15b5f5bc96c6613d4fd92641c6734110c5c97318d6395d070f75c9df8b99675426258c5,
0xad81a001f27b5987c5ef1dc1900143500135d16e7d5f857548106932669403d6804c0070dee6f9f2,
0x1d9035da0a4130000d065735001334d6d7d41e70dee416f2034006fc1a7c5987ceb50780066877,
0xa4c99a528ca582600145649c6734317318e072ed0900023c8a8402300105bc93d4fd906381190422,
0xa483300299a6a90a72920a4005a9f47e16d7d9fd1c2475c0264f592719cd0c5cc638ad0723d0a000,
0x70348b83325a4f094279b825000a823dc60d0003c4f7190880ee3a5c9dfb9c10585753360650690,
0x2e9cca08ad3dc200014d7d94ca3170a3825875e51b9ce081cc184fa320cb9b820000ba1e1c9730ad,
0x5957277cf13de2e7ec9f2749680d0b150110002834e93a2499632f259e716002017c3e7ec562ddd6,
0xa258c59d889c4240013d4fc0508000081053fef234d3d4fd92a2d9071967044311b9cc9f4242b41c,
0x6c0250018d1b63d6c1d85c811001f27c468765dd5cc11660562e9cc2b4f7090d34f53f0140500293,
0x108a915446044ff4996a6c1dd9442a04400bb011071dc8f97204400044255ca3d889ae0440076216,
0x8eda584a266457243a3e515962a5bd02c00649c673431726f8094004f53f08192719cd0c5c97318e,
0x17d675b4241d50906c6f02c0002d6a5a51f02c007e1fa049d6094326c16b761dd9382a0bdce7240b,
0x2d5cdd9400ee0a8687145f6355b044d3a4c9919e9404400080260440004693a2499a5026a580b,
0x761dd608150a86873a982a55b508da04400048ee3ddb077598289917182f2a646048006b98d71412,
0x617249a336c0120001102cd3a4e89a518cbc82459e71415800494c17d6d7d5f842500b4a686c16b,
0x438fa659d61a84b9201f0863105400649c6734317318e10812765dd071b04997277e13258120002a,
0xa61f02c000601b774f6738312a646060000a82f73a462a41b00142048326c261761720600066060,
0x730422a4128880b0000b34e93a2499a5018660600550ca790e760fa5314da328e659d669572a60b4,
0x5c006814660edd69a41f0ae4d0180006e615c9458898e044004d81102c2d3b8326b9a9715ce63831,
0x29e05048660ed09594aa9a406000fa8b81229d0b5989c0741500205199d607c4b92012001723fd66,
0x5a905bc93f9f6dd1f5655fd09b8006001e4070111b844438d3a4e8963006535422a41568d55638fc,
0xc006c80b1202e781d87742d0a82f715ce725cc796e70186806e469857252142515671196c63a4e,
0x1f891d6d5bdfd01800905586380500001009b96f1c1a8aa3a90040240870dee6f9f00180552803,
0xa39f6b2e8f5d4087edff3b0b00e03798cc275e624b41429a6b50581349d35719c02c00320cb9b808,
0x50a65526b6718174c08001ee6f9f12b4223c45c08c05270065a8d3a4e89266946316659c3ea304a,
0x106930996825c11000d3a4e892658c5a03ea31f6b2c085d5fb7fd653b0b00e0371da63309d79892d,
0x599801bc5b67177338d674cf8448e504800b256e7d5f810693a2499a516803c0f00008b256e7d5f8,
0x50e83ad5c3381005c15001313e10f360140005f5b44e7d5fb9c8372ddd68142c1263a2791c3e6c6,
0xb2e8f5d415b1a6f4090b5957f281fbb5a05320cb7e5d7504362792d3491caca0a37c0500180624f9,
0x1a6c150ac95babe7d5f84e841014007c4ad3c45c08c052941103cd3a4e89266945a012a304aa39f6,
0x3e845adc0b03c7634df70900b0015d905727a1496393d02c00769c470aac5cddcbc5e702c0566aaa,
0x660223c4f7ab02434d405a9f85b405000777c4ad661f33c4f7ab196755d650d400c0b75b56b7d605,
0x2c00004026e5bc706a2a8ea40100900c5001c130a82f715ce725cc0140d065dc02dc37b9be7c4ad,
0x7cc0ab256e03df57e041a4e89266945a00c1c80a000d3a4e89266b5a500a02800004026f0056f9f0,
0x7c41a239590300f34df75a1a20280076c355605e7f17daf4eeab1405b5f57e01e10693a24db03000,
0x539546a9873d40d00072bb9669a80c00001009b96f1c1a8aa3a900402403140070140b0341902998,
0x6000c5b68c7dacb321757ed659a8aa73031169ce268f03f2ad8b40d670ce041d338cde39d0d02000,
0x30d305ac902000a4d686300c030005b96d5400d000a503c0834e93a24993c568632649c4380dc76,
0x580c00001009b96f1c1a8aa3a9004024031400704c0502c0a769c470af1ab1e7669f10200d7d5f8,
0x3293a2499a500f4eaa6516ad03c00004026e5bc706a2a8ea40100900c5001c0b028d3b256e7d5f8,
0x725d608c495606f4d182042986a29904400004026e5bc706a2a8ea40100900c5001c0b029da70aac,
0x5a2640e00f03542541f85c85f3cdfb466c6599806266a052ee038ea9c8117c44d7000d000bf170bc,
0x1009b96f1c1a8aa3a9004024031400704c0502c0a769c470af1ab173771e7021f303293a2694,
0x9b96f1c1a8aa3a9004024031400704c0502c0a769c470af1ab173771e70200c5a04da95c03e411,
0x8ec6599806266a3e4b026814739fb0acc82f1d6019f60396d0fa723a83f125574d1a80400600001,
0x706a2a8ea40100900c5001c130140b029da711c2bc573021f303293a256899038034117c4bf171c9,
0x1445f5b43e139fb9c8bc758494703c27a6f8157f26ad68bc8915daa6acf2440ea01800004026e5bc,
0x140b029da70af1ab173771e7021f303293a2499a51689903703c0d294117c4bf171c97302301902,
0x171c908c06a328e7dacb12a8f321757ec155966f00400004026e5bc706a2a8ea40100900c5001c13,
0x706a2a8ea40100900c5001c130140b029da711c2bc573021f303293a2499a51689900f034117c4bf,
0x4026e5bc
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1093 74 0x1c000000000000680000000001bff000000000007fe00000010000000000000400000000000020000000a00080a000080888800000a00208008808008000000ce000481f64b22000080000000000000000000002000205000000010000000000020001000003003001220000004220880049480100100100104104104004004100000288008a800028a002aa0aa280028002800a8002a80a08a80a00100208000000000000000000000000000000000008000000000080000800800000800800800008800240002000000000002a82aa1ab0082081540100004100aa8aaa3ab0000000000000002040800000010011000000000000202000002c28b1a1280010156008c0104100104cccc8cccc0208a08225d5d555d4000000000008888888880a2820822d5555554144044040328b2ca2cb2ca0820a077554ec0080088800016582194116516596114106199bbbbbbbbbb800000000000000000020020000010000000000000000000000000000000000000000000000000000000000010000000000032c92492492492400a0042009241514155401dd5d1555dd55551555555c080000015d4151414014814004001400000001151515415555551401080001d50800051151100151414000d5494000c0414003fefbfd4f5f70ff3b85117
      ((0, Nat.shiftLeft 1 133) :: (0, Nat.shiftLeft 1 131) :: F_0) chunks_3 = true := by
  decide +kernel

private def cube_1 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 5, 81, 34, 26), [])
private def F_1 : List (Nat × Nat) := clausesOfCube cube_1

private def ch_4_0 : List Nat := [
0x1685a52c4dc004d939ad9374e9473a4e9001db77c036d9c678db066de57842672c0000dcb68403,
0xa75a24e80014c154c4557bc5e0ac0c8ee320942a7ee701e1bc4062367147001b41a61546e9d6293a,
0x5962a6841c8953f361fe4e9db002b153d47001e5099dd7853a4f1477b1f20a85505a704c5bc17223,
0x68ab600055059319c05c6f223a75a2ad800429184b1a21b20aa198777c006d9b34191445d2c825b0,
0x1d632a45011e2b900223a75a2ae0004f93c6d21b61d8a442b7002b67bdf214c154c670179bc88e9d,
0x78426092628e1811a800ae82609262a057ea0400775e1030208ca11606ba0007d355dd7863903030,
0x8946a358d87f9df4eab7ad8290a9ec14c154c4557bc1b17ab86ddbc9cab946e8167dfba44388e430,
0xa74d843d25161665fa919bc1f16000090399898162a380a46e9c10f6f0d8a746e00106451658a81c,
0x72d98259c64e8006d0af86d818e0380e5ec78465671071b8001b9e10819c98907629847b02a9c1bc,
0x1866250faf00045d1a3c2bb0021e8b57aae8006859850eb9002816859850eb6001d3825b3a0400,
0x632c0001f1739f45f5be6ee73afc004250f45177a349d27e0baf8007c5a1661fa515b66cdb03eabd,
0x402c1b08e9ad2ab259a7782b5002b4ad6b40016c5996942ac2001d979026775a70323eb0400741ce,
0xb10004d93919d0d3ecabb0c006198c882257d175aa2b20722a6daaaacd3b6f9ef074e282dfe6242b,
0xab1ad074f8c4b180058ec5394e44cec5001425106795d7b6411d454abb14005a882211057cd91,
0xa7d005d446882248a6a05de659aaa1a388538ea227e0ba92c2b12c54d939b0c67b1915310724fac3,
0xb1907761936a21fb180019db77769425ec8002c6456c6000c41c93eb1c00259dd78026351e569d3f,
0x20482c2a2901da16c9001364e4e9ad2abaa975882659a889b22c6434fb2add864da887ec6002c7,
0x41cab2ac0003dfe0ac0c8fa32602cb000260942e1a5dd7edfe46c630323e8c980b2800acac6acec6,
0x3e26499000638ec208f8990ec002cd3b0ff414803b00044513202cd0003f0f0ff4452d3b2cc00115,
0xb2ddd350672ac655edfb9125708c0e019fe06e8e5dd008facc3b14e992cd4b4a920105b0c005e482,
0x8a6c6001f4afdf66f9ef7ca73b24138762a272c3b0ac6aa29faa575892ab9966a58d4251089b29e5,
0x1bb27a0b9c816b3c006e1a78d6350013c5213639ace0007217136b28005014b4f8ebb24005d57a,
0x1c87445507b3e2a599393a6b4b41d864da887ec30005f6c5dc87d93b4000070a2b3e850682a812cf,
0x4fecf2f22a796c96c0fa6cdbb8126eb09361c8742acbc002c360dec7c9be7e2c6aa2b24feb3b26ce,
0xae328f980b4c0060ec67b1f24fdbeb25f81c87441ed2001936a21fb44006d9f87d183b19ec7caa8,
0x60ec67b1f2aa2b24feceb3e2a6fab3b26d27e0721d115598e9b46b42f0007d1f66f9ad7bc2e7f80c,
0x781e4039feb4107405b71d09787cfe67cdba46880520b5a2c3002c0ad5f15f4bcb0dd979026776d3,
0x812850aad4000686c1e5b4c00b0d6c5c1374c60482c740a816a22726eec3001393a6b4aada78d5d8,
0xad2ab69dd8792d03ecfe25eca0016c5c12cb2800b2ad47c9be419b8b4e3db3ac3b0c00056726ec13,
0x3f897b50005956b8722a5701c056aa4fe72b25bb04e0482d17a14c91f06d8f414a4435776ca4e4e9,
0xb64006ddb43eed8002d0b45d8b44006dcbb19ddd87c8e6891bb5c000a4217e6d6002abab6d5000fb,
0x2bd9f659fb1e6d941c67775eb5a2526aaabaa95f9a02a02e33b680072deb6b5eb000b21ea334f84a,
0x79db6661c4710007adad099d9795e34e9b07a53a001f97ec7a4f86f1223312000b621f688fe41062,
0x4d000188673edc6001364e46219c5f3edc4001cb711ad4e9c678d9b771a74e800775e0099d969de3,
0x9b16305a6b7100078c5f67142391346ba2e7517b78c0071942391343548e411e3001294d15d10a71,
0x949e7002238a1d761e2559a2a071e3001dc712a8a7d6f57c40a823aa84e378d4439134238971111b,
0xcc347edeb001e74360a461871f6868f41a82e5202e3a029fe03c1e7be78050090168e7a4005a5ab,
0x1835e98c4f6dc00015059f2b6c00605105f9877adec7c82a089fba18335a60b9c01688c0005672,
0xb880057162892e10013ea58c211a6845d5fb80002c4643ea126c2df0018a6053eb7800088cc7eedd,
0x41965572e1ad94181992662a145d1a38d5f656718e8420fd30ad800ad917851b3ad8004d538518e8,
0x59a2a8c85360507855aeb94000a80b8cee400141819981011746a145cd958e9a747d2125ee300114,
0x9c8205fa11b94008ca33b95813080e7fa159a0db6a1dc5002067211b94005955c872e60010f494ae,
0xb990f494ae59a2a8ec1cb6c5316e25b95dd09824989875fa9e9c9bcb9400b948e6590778da86f1dc,
0x661cbaaee6aa2aab9c006ccb17b1d6661a172eab8616882ee5aa2a9b94004d93caa96c5c15f4611b,
0x4e6d119cfe411c6b610794a1f2299f7eed9718005b118495b459a2a8541c16e2561e9eba00042609,
0x2083f86aa3a92a55909ba9de66bea5001134a0f7ba80010884202a343919a909bba4005c2e8ba000,
0x416eb5856d592a4a8eec65e796be1aa6576a9400465165d9a984eec001f3669ea91d85bac005e4f7,
0x18a1f9499667df97eee48ca33b64369a2de41e6730a174f8a529e1d8a8747be749b414a36e9baaa5,
0x4dae8bb4005b17059925bb0004e6d187ed8ba0000e4148e2e5002e5ba139b45c6775e13f904b6020,
0x14eef25d0713da877020845875007d7a63d88de9001dd780246a21141d8735540bbc00b61b1bb800,
0xaae185a20b7a6a8aa5cb002aaa7d5fb9aa043cae8eea5666ed5b17078eec8a925070a589656bb93c,
0x7a4008c62e071c90016c7a53a0013a7240300c005bee6bb1258715d7a400b9db32c5ec75998685cb,
0x46e155e0af67df9a368f06def18014994328f6380c1e109aa5001d45ed877262e001b4bb9e546069,
0x512a558e218901c0761d7bd5d05a672ed294351529db45edd485da2bc0004955d882297a62e68918,
0xbc9e27149965d19bc40028c95466f2001e2715ea669ea0009b05d024663828c26715ea66af100142,
0x7bdec574164ca6b56d740d1fb084338c83cbc6f3bc9dd098398e2f1001e271591bcc00771e0bc656,
0xa86a2118e3758e4a91b36aa1094af158d254cd5d8a671b11e0259341104400221892920701d0b22a,
0xbc4007a97941513bad340000c03dfe258000983908c358e0350016bb990957d688120b4eaf0aad98,
0xa4c35bd800bcd915e5f3bd400775e17a9345e496415f34c1911023abd000aad4d534005856d5b933,
0x7a1af7a0005761c882248a6695996358af1536a138ef409824795b04191e102f5771e08e81f259ef,
0x44d7487220b094d38ef4bdc00099e85e5135d21c9a6c207d4da4c400d5ef8e896bdc007159a65dc8,
0xbd80087629072215716358925be400b554dab94d0010578979be000bd5d8771e06c02041af77a979,
0xafc001e08eaf2232fb001795d132444e43c942440bbbe8005b2c25a61c4295dbdc00bdaf9be2f7,
0x57125bfc00bf57924d91699cfbf800761e06c1ac419fc24c8c8e893002fc781ac255cabf400645a6,
0x9c36d701001793fd76a496358aff9c442211dd4cc26794e463d425106747db175e1568b000015d,
0x4215b5921c1100024d6e568a359d0856d648709300229be55dbe400bfb015e70024da724c0079997,
0xae60624c00aa29f5bea9a8044ae60674db68320d57db381207536a1118e3bdef924ef65b95a5a967,
0x786b7001a246d9f7e458160007a5e386da24611b67df97eeb762ab8a78e27bc54155451b8bd1b800,
0x7be3825a23b9252c080022481a3afe0005d77def1545878e116f2709c82a7b17e14d151600009020,
0xb990943d2557c9f2bafec09a2462625f9879ca9e6f058001e38457e61e726f118a1a7e1f4d5155dd,
0xc10006f11868aef9f9aec0c0049515b98747bd3b1506e001d6661a1546181b93c53cbd796b71613f,
0x855932f907c1800aad45aa8547bee60747489525bb22a61c5c41f0478e1564de466705001a8bb9d8,
0x5470b0020e82969c2800b2dd90bdfe0ac0c8cb09002277e9a1c2000882255d41c8a92559b07001e3,
0xc280061d8a636204055d6c61fc3800bdf074f987c3400546abaa539501e35a4746c4fbc300068999,
0x75db4811b15a5073a44aad30a0021c8a4110228e0440082c9dc3067c2b0dc393e5761c8a4110228e,
0xa481c87408c3400ac8e94e6b3ad04ab4107c30004bd253030bc289f076250455dac93eacc7461e0a,
0xba20e8120707424950068741a0567022800aa563aad4450867c299095c9f0455d429103c30e00221,
0x1b41d59a2a9c015c3800829d7706d00030eac8e94e536acc67ad30cb413e41cfb1f5844119f228cc,
0x4bd253030f0030a3993e1d30e4610a3ed668a9b107015895e39c1876640b97b0e001693c20482d10,
0x8e2320e244039fec348a5b30fc2b1059a1c5770e4f08a0010a440f0c4000c294f4f2abaa70a000e6,
0xc3800640e5b414468ad00011846cf0c280050545601be6edef7ca7360d7dafb097742633823765e5,
0xac8e94e536b46b3ad2d10030e58ce588624a49440721d5748835515c4400ac8e94e6b368ab487dbf,
0x12f4856cb4563886240721d5d55d5e9275ef126a1937531300144508672b65799c1d7bc16c4800,
0x454cc7ecd2ad000ac8e9aceb43a4009163860314002a45695a00221892920721d5d55d2217a49c88,
0x2849cdbca10007864e66f1800035091ef0b630a619ec5c00b01fa67b160015d59a1cc540042910,
0x1cb6c5c9f4536f1ec9a02ac6c00291145e8a28771a002e65894dbc6a110ce310af8bd1e4bd719,
0x5001b2819c9e32000219855a2c7c0069991bf1cf5e71e0015b5b932c7400be2f5bd400b020167b1c,
0x6fb23001393a536b4521348697650725f220000f0bdd903c008120b06e6d0a6e4c8400b44595a60b,
0xc98004bd6c3a536b4507410657b048c9400c8ec07e9a119a0303def0e47b91724001b66b545b2def,
0xca18960246ca400401fd931b0ca0008941c8aac259a0b42910074db9d327000e1454d959a258a81c,
0x99c2ccb4005d6e19c51757f2c001ad6d945cac008f639308277953c094af8ef2a001ef7c82b0e238,
0x74909c25b0db310032fb856288529075ef2e81699f3000117851b3cbc00601778e28d08f2e00221,
0x4972f595358b4005aeae4d54dab3313f59b8b60c6da0c000ae6ce2d6559b8c906304c57bdf2199dd,
0x9a0b201233cd400190498cf3400026199e541adf12633ccc00cc61e66d9277332001b069dd8cc400,
0x41e63001ec8ec5307d079bc762fd408e4d7cdc004291030b360021d8aac259a5242910456de30a59,
0xc400a1a0a61e86000550501605f350701e9c33659a91cdc257941f9bd7e1d8309654098e392c8d7,
0x78734418ba1cc907be7498e0b5a6c28a9184281c07856a19a25005c61d1d9665b35c6b8e4bf0c66f,
0x4628668a63001394dae2158005194d5256cabaaccc9033f4ae185b31b21e85995679f97ee32ccddd,
0x8e106b7dec0e2df001dd7840f7bd9c1550714dec191064008dcd4006f1e94f333001e3855a2b8800,
0x9c33378ee268987a751b4f98167dfbb7f352d10040cd1a7400418fa344ae40f3500232cd426199e5,
0x1a81335879a1b7df940cfd0a595186e494b37001b36d8facd4006859e40edf002635a60482edb,
0x242590c4c1315f29c0153a8004f4313a831000b1cd1ec4f479cd000812072e9062ddec04c159c338,
0x500a80c5158305c0c40059a2a07225cde9d50187ce335879a1b7dfb40cfd654ae8cb34418ba199dd,
0x441698120bcd61e686df7e5fb40cfd859952bb1018632cd252b7906b90ba199dd78490965b4b8a15,
0xd267121a7400839d46b9b750a0c001393a6edc89a43a800aa2aa4e1351596cabad5ccaac3a90a,
0x7bf3400043a85959b4e30760bb08ea5756f49f1d5ee0ca7544104e48ce3a4c8257671ebd574c0441,
0xce400654408ccea001062e866775e199f3482ec23aaa95bd4d654901042ab91ec950361040007416,
0xb0a0b4431007730cd1ef2a055486774f93c5430462b1f104004e4e9b46ed691a24873a002a95bd4d,
0x3ed0441d9667caf7eed918400cd5d3686df7e5fb40cfd858ae1855f104b1341ec1e4eace73a5b166,
0x66ddc7859218739104006cdb64333000026199e5431142b0b17b267cd20bb09393a536b46ed68867,
0xcec002b1d87963b187394e536b4469410b518df97ed071bc7a4f86100331649d318400cc1d384841,
0xb46d73ed1f5cf3c002d76dcbb8ce1f2d5a246ed700143ce5394dad13a11f6de1f68921410d17ed9f,
0x111d979292099ddc79786b9e685c9bcf8006dcbb19de18a110671a24861521d78a4b3d001393a536,
0x24426766f6c06fd24400775e17a8916b2557289524400111d90986877612245aa9573f0012141087,
0x6b002729c868216000240d4d5a433e5e2156b9a8782160033f40c9174e166549b8e920c789b001aa,
0x865ae782f3c7b0110400775e17a9ac72000009ca721a000800cf5423915a4c97426d10859dd785ea,
0x7bd0c4515f1873ba86a2100e3cf2a95756fc7529859443915a4c97426d10009c8098240d5d9a4178,
0x6b1e8be0c3000fd6a8c3849061ecc3001535106726c00ab953ac2b1184001060481ec22e82c0b5ec,
0x794449709b5b2c282d0a4401dcd0a02a1ef5832d9adec0d4557ee8d0d17894a156dd5630d92771e0,
0x5d113499324444063d763ca92440875b1535109b775e16dc8c7523a671a26492126c00009c8099d9,
0xb92523c80054d44195ec34a9d1e8384860e17dd8075efc7af59b520368dd255588dcc530c0030d79,
0x771e066dad84978001dd785ad10e126859bb7df97ecfd40d9530ec28120b077349b72d9adec0a434,
0x6b443848ce7e5fb85a0bb08c37731ebd520254c30001dcd1ef9b72d9adec1ecda374c45621600192,
0x5756fc7461ab09b4a5154357b580f2099d9111783f503654c37831ebd520c04455e6923fd7626c00,
0x7bc2d30c005b166b0a0482d0a44115077347be67cb66b7b0357e4243113c4fa77bb98ac7cc3002a9,
0xcd1ef99c35155f90913c4fa776dd8ac7cc3001534e4673c80030d393a6d148507688d27eeed81c35,
0x7be67cb4554f13e9ddb72be3b0831fa558a7e59f08000099d9794933f55f30cf25b166b0a0b4401d,
0x4e4e9b45b787da24850424da1764b567c8e7ee12096336b440452160016c59ac28120b4291007734,
0x10f2d7b212686df7e5fb3f50357d959ae6d0d029b925230c00b451f6b612686df7ef22a540008153,
0x6593ebb6071c18d9de0ccd216001fb194d27b04841048000c3775e185a9559ac28120b4a41dcd1ad,
0x4a56654d393a6d13ed079dda265904ac000bb61f81e666f13e1c18d9de0ccd27700065349ec4107a,
0x87db76fcfb849736850c3f57830c0030d925e1dc781e44311457c408eab0080e9b448e25d0425c00,
0xa801c8762a1054181aa138c9b25cc35b16642973431783f493685d984826775ad0c4003a536b45a3,
0x25c0066593790930011042973aee09ae5a1765e484943099dd649ad3e8410016b0c69fb856288624,
0xa7ea0a84e30f52356d74009c88480081b306da044520d06adb9c1bb04dec9f07130c00851d3849a1,
0xbf5a3ac2b0001435059e7ef2f810257b01a054139c2fd001a76a9ad9765a452124e2df335fbac000,
0x968cd451b66b5dd4d65e099e557cf397261add012a20bc7db106a589a0227b013bf400765e4099dd,
0x7e6524f82188e3288c00aa16fcfc003a53e59a2a06a049482988e32cf80068944c55668a94017187,
0x7971f6c5b73ef40001b34d69fa82a138c3d4b9233b59756d744add570db270c00a1a0a06a0461f3e,
0x67ab000173cfce95b310c297159a1c8aa236894061eb0975c381e58d02124e19ebf5fb5c40009824,
0x9634070c004e135cc99e7edb6418cdbf400775adac15c4e135cc99e7ed06336b00021245138335fb,
0x5ec697a5b7796692aeb0002a84e33e7e59e9680068944c55668714061e5d96ab0099d9bf55c70e07,
0x16661e2a5013eb6d7e1de728c400429c3a1a0a61e319695fac0e988d668a9c30015dc56f951142,
0xbf4008c5104955c8725a78da25018d629fe45418179ef970552f93c968006d13c605bc8ca68b5a5a,
0x3ab3e0033e4f06d2be688c8337ec220d1eccf800bf51537668310c27b232089fb0873e0005e155ef,
0x451265e1ad7815b5d11cbf0ea001104955c87229cf9404fab4332dd7e4d52a055775ef94dad0aeb6,
0x8c8217ec220d1ec7ac007ac337b1fb089eb000c02fe392fc00b89a218b33c6e680aad69da333a83f,
0x572db3a9403645c7f9ebc6e68d05fb088347b25a000210ce32d040036c6d4053c35cbfc6c009c9eb,
0x7812e4cef565ca63e1cf549b5d080077719c64005114218b42000e95a60482e526ce5acf9668722a,
0x1b3d0a52b0944509a26d2288bb4300342c556982d25c6426765e5972612a2b7ad1155ee5b0f407,
0x7bc237742b7f80f0cc000f407775e04b8d564af5c78452acd3c057b349fbc020e679b65525c29a5c,
0x8120799a69b0944509a21a5d9796b7972541dc338a2b46dc33000ca1ae2ea4e7dac1b70ce0e8c816,
0x1710cd6c58ce90cc004bdc30cea84d546cbe045a4330029f57ea0a84e396aa9bc6f9bfe1c9c743,
0x4decc30252ee61518008762ab8eb65c40081e662ecfb41cb87b0c44f84a8e8488cd9208ddda5546,
0x64a33a55dd08d4600146ba1b3b61a2485043f9925e1d8781e467caf7ec628ea329480e5c41a9a2e0,
0x564d939b469f57ea0519a36fe1f518005192f1a5a2766ed87e666dcfb41dbc250d27ed3e8e872,
0x829875fa7d2a00024d993ee532a0a8002c25a61c8a90a5701aa19997665509a125e00068dbf78d71,
0x8120b948a8cfa3159a1c8a95cb6deb3a940170d97fb1b9a3417ec34089ec2a000429668aadb7aca8,
0x9c6a1a8aae184e33932f6da0481d3356884b11e4bd833001465b2aeab2aaa7d5fa82a138d714bd78,
0x8915d571294cb1d5d09118400bfd3389271b10a800221894332a2a8a7ea95bd63be6ff57ea0ab2f1,
0x6db3181d064a73d2440051aa8a7ea95bd5fa82aca86a2184e33932f6db3181207569061023a2a163,
0x7949bd0de942a2e1840081e669a42c0b6b77b1ef972540d1fb0d5dd784424d09b002245755c26f2f,
0x9c6a1cf8e3aa6f1ab3420cc00184e951142aa29faa56f57ea0a84e324563bc6ff4be209c5a21a5d9,
0xd0299a0410000325daa0cc1c8762a1856cab966b0a0482c4142925949b38b69f4bd5c8822457ea0,
0x7823a10c420fd303a800bd71e247015e49b00192c791c24400d04347ec61000357e5fba34227b2e5,
0xbd4916b179009460009b7823a0ff0d58eff9c44310930518005b307c56ff891259c6f1c64267649b,
0x58d614cd5a001755771d518005bef957d7a3a9465b95a5a93358e245d55dc74ea00146765e4099dd,
0x21992481a6645d25e0008722458f10c2966b4144509a232869795d7a3db16df1c41cd25c40051a24,
0xe5643105c55d5c40064891c7886481c30016e568e5641715d55d56f104992358d790fd6aa4a3a,
0x5e0002449b765790980272091001eb26ef576442774268b4007823a10c420fd307ac005d55d495d7,
0x3a97887629072215d55d58f10495780017a5e091781e48e80e0fdfe626036b530255ac729ff80988,
0x7ca5c002f3bf301968004991c5d2fc8c400781e48e9ad039fea718972800aa29faa577a82a1a88e3,
0x549b22da072d800ac1dd03c4c80eb0000260d4397e645624667eab00019165d20a5400735f0609bd,
0xc59f9b90292d8000bc4c80eb40025a5d18b48ca1a55cd7c25c699827b1f27dd0b480928d980ac1b6,
0x7e68dc859a00002721c80018b609597c19a68120668002d9d9099dd848436b6550eeb49b41a11e04,
0x971827b10b6ea689982ab100076426775e184843955c8668471326dad800a702e03dec9b59a0699e,
0x48c3d954b64a25ca55977823a6b00e80ae0001ca2dac457cb60015b58523b400096a955d18b735f0,
0x775e14192863084668b6000b6b11068e88b2d800009c8099d97965a2d9dc781ac479e8478005d18b,
0x38927f92e624a1a73315491e009e66bc920017462d28809ac4780047974b81236a83b2d9d9ad826,
0x761dc781e48e80e7f8b65d128445ac255888099a00002721ac099e27a0b6000b6649d8781e48e9ca,
0xb80f8ce6d2cc1a8120b2b8a354ab60025aa55748adf3445ac6d5dd7b57f6f5ef8c82b08df97a000,
0xb80f8ce6d2ccb406a0b548a3248004518c669927a1d9099dd849c8955746a83b22d234a111a7084,
0x190797b07900177a8175a86d024ab6729928c5e87658c099dd849c86b44395574a703b22d2344d11,
0x8e8b6255ffcb00e7f988946b60017ab1a1d8a41cada21ad8004e135cc99e7e5fb6253d602322d106,
0x728008a57a8b491781e49c63a6b55f039fe80d898b400ad914419305d620649d8771e0791ac10986,
0xada2d5d5ca791928c57a8741c8849272800b81e0729ca001927a2e0001d8771ca2d81c875745e926,
0x5a83f5e4868e992481a6645d2b8c0072ab67280087629248920017a0fc918eab60001c8849224800,
0x6ca0457a69b0a71999364e6d13a443774673ec26794ab1203508df28cec7b1c005d55bb412349a92,
0x2c7a55a076554099dd7859e7ec43a3c257b2718cc3857cb48de496001f936650c030001d281608,
0x55ef30003f5e63a649060c1644215e59e0482e7110ddd099d9a55d56a652105f2186680aad68cc30,
0x1f97f8357bc180760bb09364e4e9bb6ee68a94a50002d0237e552a3d890adef2a4c8995545f07b,
0xbf0007be6a1317c55ef300026765e5114a9bce658c97c60157625f9a52070d5ef0b69400152a9ea7,
0x8c980bceb0bf1897fb008cc2c0ba077642a25687bcc00038069570000157c5a035f28f9941f79428,
0x8dc95a1c290660432000625867e59ec71543229ac0607adc2c924c80002194ac23a6edc89a3c0400,
0x6999175626615648bea6a9e94775e16b4439c55f0ed5ebccb43231680efc7e5fba340fc01808d838,
0xa86a238c925e9cab8e1c882245852e0c0c8781e48e9eb2540e7fa714c18957dad80c33001924191c,
0x7e5fe094060623394ec2249635c56e568c8001364e6d118c694109200117469950cd781e69f5dea0,
0x72800395715b1445085f18c69411ca0021c882248a57a418916b443586715792a57c3b7ea0195589,
0x2f443728925b047956128841c8a96649710728000ec479b447002a93aa497294675c91875638841c,
0x12c1a9b6f30018b566877365c699a93e6e3001916819d40a8700125c412500189631f97f90603c2e,
0x9a15f7ea486b6fc000925b12559a2a0722184ad0955c80ed7448ee344d116b0428ad9d5515928e0b,
0x7280072afcbcea93a95d7e9256b563885140721d5e8ea001f97ee8d0adef095ec0e2370520b06412,
0x2e095fe7eee3445885fd57b8c008757a2469756c2549a330fef3001aa6b655452128857a8741c,
0x424ea8c98072af30722184ad0955c85d2e36258c7f90603c4311cc8002e37b23322e3162d8255ee3,
0x8841c875ca56d234a08f0cc00722f55d08f48dca002249c4073a8003210043ec6320006557732175,
0x8480000c31320000ceb9685d979138a7c26775e164aa0a86a238cc800c976b4fa57daa954ea57212,
0xa5520699d57496ac00008de127e6fc626fc0016f51ae3000925b2c259a0482d1042b342be6b4f336,
0x624e07e447489a984d6a551d2a1ccf002fc4895e6a6127e613a418937ccf564cf002fc0eefc002b9,
0x490df002210721d8a97a40106245955ddad10c9056e92bce97498257b17921838c02558dccfb8dfa,
0x3bcef0021d8a97a40106245956b55b586f37e90e421897e4df2496c59910429243be120015d5b963,
0x118365404f9a21567ebcc004910a5c972001fa921adb8c006242b7ea486b6970016c5991042924,
0xae6370528e5caf321afc46caf4f0531558141e1597da821800365401a4d268a76bf0005e48684c86,
0x7f886001955de977e5fe2480f0b81e7bdec5b2e363106499ad10e019b43806a0482c21949a911cfd,
0x41a01655897f843130259b6330380b95486001ad3e9286a9ac95626ae6955c80021900632e30ac0f,
0xe1827c19d91d818ccb32d15560237ae6952cc0003a5502c3a9b5810015b58508578865c9fa63100,
0x2b940e95656e062e5c7dd286b6b455400439085c9fa631004192680595625f97f8431318b095ec,
0x5848637c86001c85d0b35565591dfa6310049a01625f92858b095ec55182a1df02cc006b5aa3ea47,
0x5566d2cc192432194906334b30004310928554006066d8cc19810292cc0033d620fa12072252cd5b,
0xb385482c6fb0939b44e9121016040048d08578b31e53d601838c9062920b14268998292cc005de8d,
0x95ec6558980c0f7bcb3586210721d8aadc419260fe332d24960577a4036ade672cc00aa0794f6c9,
0x9a181002a0556a233d234215e9c486a931a82d6733c005856a892a40cccf33c00686df7e5fb3f503,
0x586210721d8a83f8ccb42493bb0a0b150b300123439082920b579818762a0fcef8cc928480006813,
0x1a135b38a28a8721d11541d66b4612002c02cdfa631004192680595625f9131ef095ec33ea84e212,
0xb41610f8a289a555c9977e00f12e9b2cc00aa13f4f6c960dec0b8257f9fbb7df80ac0c8c98043d03,
0x955f8cc2b9b4190a60433c00876290722158ad05c80000cb36b64741928631ac8497a8762907221,
0xc5235aaa4a983325ea7819ada06074a0b92e4005e900419265dc8d6b43f8b0cf679a17e5fba34fd,
0x22e5223c0089e47954cf5a2ec812524d939b44e918ad4848004d456a0604b08cf002a0556a25c8cf,
0x23dad850972f56882d3b075ef1508f001064a08f848335a2ec8120b4d939b47341a72d99cfecf062,
0x82d61887340721d8ab2d7b2ecb71364e6d1419261a48d0fcfe412332bc8d0003142523586210722a,
0x1e48d002210722ab09660820bc4129cd0ba99c200012349561885668a81c848005ad0943d235a204,
0x7f9897ea036848f000b32e6a823c8d4d538158685b0fd40e1208161439083be2a07337ce33087995,
0x812074501a2ddec054139c0b70022c23e120032b6d9be7bd80c24b90016c5a51842a63365402cc00,
0x13d14c91e10390766e41348eb486410003814e3d41c4fa5c001651b440d991c00068b32cc006db30,
0x8e80ead00050d412dec023d9e685f97ec0f079efa35892ce0b9581491d404f855a5dec8f0640b9d9,
0x716fc000a3284994149900231b12c4001410cee00002f06c2ba35774f535151807ca380e2d4001e4,
0xb42319698b609597c287c04006396d96802769af6d5b23e700002d0b12a3a909948d2e5d1de680d3,
0x6c8f93e4005e526471856bd5973dfc677240025ac7979473190013b151ef1753f679f97eed4b5000,
0x5816e4ad2b0018e5b4027a8260d5d9795efc01e003f19001e1721ea769b57a800c654ec90026bdb5,
0x4a32c0022773962738006b095231ff7fc0065592ad32400224a426756eb7091e5775e12369000163,
0x781e4ad0b603dff6b5ef5e6f84a035bae205d2eb0021d8a41c885ce69dd8771e0792b42d9ff6b574,
0x8a72ccf1a7761dc781e4ad0b67fdad5d128bac0089e2c3218ccf000bae278b0c85eaeb001a7761dc,
0x69dd8771e0790b66b50c4511e882291fc409c63a108967bef40d59a001744a0957fd1e6691e002eb,
0x876295c81c8855b00d614a18c6b0957e29b12eeb002eb6699a002278b33c321ce8857a8741c73800,
0xa82a1a88e373b3169de0791ad4519acf57a63172badf803d9a000030c606a916a48d5b5921ccf400,
0x8a9f81d115c31666680000c315a20443e5232d3f1245b8aa35bb139b44e9b6ada00222cf33c0029f,
0xae350019aaa33ccc5a7761e04d53bb39ad6e10c451aa6eeda631837b13fb26358f0726010f2896b,
0x5a204948cd089ec4fc528a849bb139b44e918ad73ee350018c60dec4fe3c094d133580949687e24c,
0x9f1c40021d8a840bb2fb71128bd2205d1c4002a8cf33169de04d53bb39ad6e10c451aa8d4030c610,
0x5caeb7e00f8d4002db2c47ad7000030c606cf56857e0482d0fa90b6948227b0349a0da7101c14815,
0x84eb47f988a6c8c0019a7e5fb8d69fa81cea86a2cc5a7761dc781e438dad431146a9c46317a8a6d7
]

private def ch_4_1 : List Nat := [
0x771e42317a100030c63a43d95230008762907221230b647974ad1287fc8c0016156d28439ac2548c,
0x56e1c47800876290722156d614a2266b2130025a47a297a17462d289711e002f5c78954811e001d8,
0x5a20b5d0a348e130008d56e1c8922959083a9033234006629540d9547a135e8030c433a916a48d64,
0xb7da17e5fb0ed03095ec655776068dc84860003348ea427a0b28ed70017a1fef500c31108339c6a4,
0x9a08c001747a12862e5c2300023192479d9099e1235c884e1d8a41c8857455528b5cc82883e21a55,
0x5848348c33592a420c009688c892295e87fbd57920c0373c3385168811b56a9f57b6520a9bd7c861,
0x114d347aa6a9c83001678120b948a6105efa381b7e5fe32c4d5651e0003348ea45a88d0021c89229,
0x38c86775e0099d964998a55036548c20d5b4a08d3218c5e9778741c28a21585088995e6a5a66d520,
0x2dda1420df801678120b5dd9e7e5fb2b8b17b28d0e01b7bc148e026775e166f3a5b24121800a86a2,
0x23000a8c8c5a88656d64870860008648c86002a45308c000c85ea1d8a572070a2886255054353161,
0x5d88c0014125c8c6d88c001635bef15300074a08815b2478005054325f30812c2ced9b6c1e179426,
0x94a32b92de9a217304c25153e2c730cbdec8ce3b72ca5791c67743fc3042414747bda60521aa3699,
0x50d55001055950f2308c0014125db341400232ec5a20b4d939b44e9b62ed688fe41062658af67df9,
0xaa53a5beabbc14450a14cbea551563885bb9af345c80072026765e5969dc780b62d80042517b99a1,
0x94a32b92de9a215304c25153e2c5b3cbdec8ee33685c67870c860bb1d0369b67499c844d1610d800,
0x67d967e632b79c60021ba79876f40056d742d9a900139b44e94dad8bb5a23f904189962bd9f7e5fb,
0x98ceb6f29e3ac0078eee4f27614de8001a267d1b72c0062d8255dc800139b44e94daedbb9a285d04,
0x7b01386800691a24be130016357525814005b1253aceb001f9a341b7d4007eb1623df9a36475013e,
0x6cc628cae06013b515776aa8d9489d968002ed072e0487b04a1e93e90400bb61f811b7069079c065,
0x36269996b087e88f4859b7842619dd9c940ea6400812079052f6853f5de8d275430ce99000af,
0xbd000a36d9bac000cd05b8000625804f57757e8db660b048199a2da001f5051efb6400196d97b2d7,
0x450835172f2961d8a836ba6ea4d16d21964232fb001a1ce99bc20004f94b3095f9a2fb0001406def,
0x588199d1420c5b8762a0dae9ba9345b4865908c0d800bed3fa7c747bea057e7405a689b66730481,
0x94ae4baf08bec369a15faaaab6aa1429d9876514094498cc36000c1309494fa9fa815f1d1ef9b674,
0x4250f3c2990da0481d689043350d2f68436002d82bc628cade85617906d741c67775e1b6ae05a20b,
0x4fc1c8958621800b82e65a1658aaaa4fe5216eab475aa649e48519812400120657b04a1e93e12000,
0x2304900cc146a432722a661e4295924003600189969fa304005cc86124490003350c8c002e65962a,
0xa8175b195f88229a8671402bc38deb69e30ae81c3040000ec06cdee6010f46ab5b4abf124000db08,
0x82e91bd0c100056a7ea05d55f882299c6bc309b3506a169ce37ae5a00230ae81c308002185650e9f,
0x270868a8c907225a46bcbd20ba141a124000d84930610759b30d800b690f468c1344c94025a27168,
0x62bc308c150dad3e9a779046a587436e88304003268f5dd00b4d416b5a779046a587436e8830400,
0x70a5894c100ee7792e6aaaab68d924743600175af13f30400824c12f0491240015975b1a1c88229,
0x12400688fe4119f659f97ec4841cb56dc67775e18cade85617906071883642517127082309c8722a,
0x1176848c596e6b9e2a765e4aa93f9541c88625099ddaacd816dfe01d929d4fa400de2f5ef4ec54,
0x5cd6815a0657db69991f6f1b07953e248728ec49000de2316842449124006859e468de001fb120d8,
0x175b1a20afd86a64005cd5f999bc4f8727b181876ba5ea7a6d91f6c1e58ec929680000c49825d6,
0x7d8b81c9254fa8c301897f92f138c0001f4a297a6321d7c41c06adb6ee70a28006d8ce775416b6b5,
0x4953ea317e1760e9680015a5ab01c1a650fa29b6505ee6b5dd601bb6f9ef7c82608dd98e2730b583,
0x5f65a300006309e8754bb71ec1cad20029943e5a5e89e8768a001f46d9ee7d9bb6f9ef2e02c1ca73,
0x2e0002f165968000701a89685619c1000c05a2c07068aaaaabb49f46d9ad775e07b83569dbb9cd00,
0x3010945dc18762a96856ae97a5d620618b8701bf504b8000b89e9b647f31b4d432e0002e02c1ca8c,
0x301be9ce846f06b4f8c000106260c019472c613e0d5bc9ccc0001ec9004a0193e955842526030000,
0x5d61c882248a49c700c06d9066c1e50989293a3b194c000198765e4099dd69dad3e9c0001455f665,
0x1ea744f8dda280042517218c06198c882255d42c0b5ecaaa74aacdd7013e7f71c1e8c00013f7eac6,
0x5d42c0b5ec7bcdd4ec356f93e9387ab5c006db3141ad2002259d02da30007e9fdc7186894657b02d,
0x872248a6a1a88e3a92da2456159167422d7001d8792b76611a6563a0189495104332da002208968c,
0x4fa3312ad7001bfb49ad775e0098237659266121c50941f6334f872b6800a2ad2b5d864fe9fa8175,
0x3d1ea5851642045592a3a90f4000027a9ea0016159123b8000b5d0f45195b6b1c348657b1041e863,
0x85a16001347a9ff63979941ea0021c890f4b9d347a9ff5e6503d0005855eb8116a9045a8ee70018e,
0x7861601e6d908f4941ea8741c868f40015e5855b422500021c8a4f40628e3d000766422f64200221,
0x7f48fc728a27577348657b1144107a0e0633313e8ed8d3744aade0ea323390254175ef0d416151dd,
0x330940010f4509d2e5b67754509835091ef7c850cb82d0e244251043325401a1d068159c1ea001fa,
0x7772393a48195ec03c967f87a0ad3e8cc4a7a800098247949491065901b66c106250002500641254,
0x901b66c106868008842c036448ce16858007aa218902d7bd750d5dd453237a8007a9758822961894,
0x3400b5eabaaa9fa80f47a9d995426249dd858079d61a128060361d4f81ab6dbc9c00d002441963b,
0x43cf02c54f0d8004e6d13a5360daed87e0481db741cfb6acd8124b83788c301680358c27a1d4fd7a,
0xb72c6876294250f07221814c000003ce6e6425722e0003a56c5a6046d0b27b2e2635844f84900109,
0x2c65ea1d424537b0b15c8005154153ce630000aa160c54c07b0b844036b18360019075cf4000b8,
0x45cde2f036001707aa2a1705b52e16002ec595ea0017200dd72c5057b2e614e2abb17200209555d7,
0x45436000b2ac5152c4647ec5ea20de300000d93c30172aaaadaba1600d8c4fd3d60dec2c4647ed09,
0x37a22b3d7d427308109e0d800b3ab15c8002c4647ee85378c0002c259a0482d0a0a8543013c0d855,
0x14a2a00dea300007b1f20d8035c1ea8a93751e040705b0a93f300360018c4fd3db24368a972191fb,
0x1a8bd29dd91605800209759b3858004fda11a1e5889b0cd468000363013d6305b8a8037a83600183,
0x501a298f3378c6a0015177dcbccde31a80000d707aa2a4dd478120b07225cbedb1a2166855176e18,
0x39c6a001cb1e1e34f1e976c004250f495250001c896bc619f97f90943cb382c6c496db9c06a39f0a,
0x1aa2ab09667aa0b4412561a25076740a86c7b1172725626106403352f4b4625f9804388e1db5014a,
0x2f9068e19b784392f8001aa42684de7e51a6246a001df7aa2a0722561b308b242001d07d1b677c00,
0x60222379f9c9e42a2a2ab09ea82e032f8680001ca70b32fa0ba2800c292f90800c9afd179ef4f054,
0xaf13f4f46a685dfa15681a00045d1aa7050601b69c106055b88f06a0006a4fd3d1a2c945d1a6ccae,
0x7bc5c1d1311a0006b4d477458002abab6aeabc3616068516ceac43600068812c28a81c06a252cdfe,
0x8e1ad774261a000069689c1f4055f26f86a0007c16114419f4b9a5a5f4c96e170aaaceb26c37b2ca,
0x7f80b028298ccbe002aa0d8360006845d1a6a9bb6006a8120b94adb32dfb9c272089ecb597d0e114,
0x58be002301a0362f90945ee62f068001bb1aa0482edb9c2720a97d43d14af9be7bcce32ddd9480f,
0x27d061a0000dad4c9106350006ecbe0d9958c82b7bdbe4199266ddc2f800af9755f61c9ce72b0a0b,
0xc1d770628d9589f261062f800072251a1a1379f945d1a600bea70b307a0b958d4af9775d61ca3498,
0x10945c862f0be000688aac2599ea82d10429252fabf2f1171a000684de7e51746abb600be80cd4,
0x3e40003c2f07b19775e076656bf28c0019a10ea1775e038c26766c4b419a000a7bfa8a00086afd31,
0x7da825c15f9b28a9099a3e5b88f70f4f13e1ac6a0028c7f82b8ca3b031dd7802676700c2ed07a0f9,
0xc160a545a24c4002f93143d148b125af9806f9ef7c9bb59a1c8a8159cc1c1aa218960482e7027c2a,
0x9c19506a042282a5c15f3e531228003640f0bddd5013ecb87d668006edb89ce708f70f4f13e1b587,
0x142129c1be7c815140009088a82c1a2cc50a72706f9f20548a0009f152db7bdf2669fea702b6ee32,
0xbdd96600e900f90002b8ca3b6540c029e090253021e872d401705e41d935470a694f90001a2cd68,
0x4c4004611b4c4cc501310000f0bd9a77518c5d315029eccd93001871b6624c4007e9bb9c02a3e5fe,
0x99d97970b78e86bb9bc4f1930002a64dfe0ae328ec0c029ddade5294c264c70b78eee4f14f14eef,
0x21598aee988007f82b8c80c77426c5de5a098785662bba8c00140ae333a0800669fe0ae32031dd,
0x7bdf2a38f95c15f9b1bba628c669fe0ae326553164c5000118a300f0bddd79717989875029ecce8c,
0x27e8a9a850002739c816228004250f45125af9805dd668722a072218948a1420482c9f152db29e8a,
0x21c8a9756a523498a11a0001a13fa7ea01a8502197d5d61c7eac282c8a6ed172725626106401be,
0xb09667aa0b495f15d6248a46a2d891781e45e59845d1a6562d4c09528d2e29c00585644210e3bc6a,
0x7e5fe450b382d314e03387ab564c001505d7bd31001865d6203e400141454f69fa82a1a88e3a9068,
0x5006cb6e6368a7078f33a3000660bd7662d0019300d9a16d6882d144c5930003374cc36680063189,
0x529cba30004252559a2a0722564d3ba305b6303374cc364c00452d289e2d85242625fe364b38120b,
0xb481a1c5ec054139c281000575c1688aa0482e5216db3b6d3bb39316ed069c1a7760da7e6ee32de3,
0x419a7761dc792ee66d9878d4a45e4268a8100209759aaa041c8a9ea33ccf00225a313533e818aa04,
0xc906c419178b4d40000333c337a9708a9378120b16e81851987919241a2d4c53b33c00b493bb3931,
0x9c0d40019333d8c625867fa250722ab0a0482c1d9d02a351350ce1eb48cf001ea351df7d8d4000d4,
0xa9ec1f0387edcb5287c0005b6322a00dea16c004e1350ce1eccad2cd6041c5ecb0a2a0541ccdc13,
0x96a258a81c1f00000dd6825ea5a1708aa0482ed269dd87901cb6e254eece138d66edb8bba708e5e3,
0x1b66161de3d006e000a7600b48c8a70019266ddc33c0033d0f468d416d001f198649e41f0001f186,
0x1a1379f945d1ac9d9533d0629c03851ea5c1688aa0482ed26edad7741cb6c5cb3a70099e51baee,
0x6e88ad2b385084003825ea5a22a8120b6a9bb9481cb6e259c02ab586d8ed0aadeee61ee286450,
0x581d45e706eca7002cf5f50943daa27a52334cb7eca700003825ea5a22a8120b6ec1cb6c2a9c06e,
0x5ea1d8a5096a49e82d23284a344cd40013f4f622301ec7c9be1b8a78aac2599ea8120b495f82f02a,
0x6a6a448ca128d1329c0029e9fa82a1a88e3a90d400e09759ea5a22a82c1cb6e7c3006e7b06e002c6,
0x6558094a3622d37000037a9708722a4de0b29d3f684de7ed17850cd6aa5235800a7ea0b9aa1a88e3,
0x301ec5991a1911065580b386f8c86e0029fa82a1a88e3a90d4350004fd3d684de7ecc045d1a3349e,
0xade62c2de3846ee4dc0090a9c364d600140a7a63ccc6f0006e358d4aa13f4f6c94de2a684de7e5fb,
0x61cd6684a5a62564dd934f14a78ee285551c2de4c18eb0005513d0764c007a6d85470452800765e5,
0x7f8dba3000a785c61d37b8a155470b79093c19074f2fda0400301807b1f28f02a9c1bb3ad701bc5c,
0x14e8c501a272dfb46d2fa36d9294a095a97a780061efd4dd07099e16715124da84611b6f1969c2b4,
0xb6cb18c27c6ecc07b2700a8b1000eb515b32b8b17b23b7a29e68613359402c4007ea985c2815293c,
0x1bdbc17187a320a1bc00cc145301bb7b2700a8eb002c65ea1d8a50943d25072218960527a0482d77,
0x5d0a900af86d6ad002d04cd236a5743b402769e66be9e001fe8e41b7bd9364c0061e8c8461300270,
0xa1d98e302038147bc0f7810e58484266f5a92a305000a78f75b4ee6a6ad8fd0e00108438ee3b800,
0x21d7e22a6f6f0274607d0528e0a29e3dd6d3b8f5ab64a0500058482266a4a8da92d9115d82800193,
0x6f54a4f06f0a9ec30053514ae8eeb784d40051a272df97ed1846f3322876a46f428297050007a211,
0x8708fc5818a365627c98418280005b2c63000e1475dea5c2e657e1c8a9a12949e82d0f4969895adb,
0x364e746215529bc4f0a5001404f9cb98de36f087002e65d4031bc00429255a6e600ec07f4f95dd75,
0x13c4f94a61de3b8a15864d97fa81624e7001a137a14af8c00000323ebe37b164c5451b27021d87,
0x854f79cf70005c61efd365fe41d8935e982fe8c22a0a6f0bf001e372d405445c61efd8550724cf5,
0x2640007b199590ea788226526a91a9a8c99001e58ec2f7bcae15145438008460aaddbc9c02a8ecae,
0x4dc6c000bf501cb32a9a3dd7e228876f02a7b0539d8997f9890a69ca2a7ec0c55355ef7740cb9223,
0x24c5341cbf0008a9b17e15137514bd26400af8e73d54a265184bdbca288a9c26c5f8545146c2f698,
0x78e916f0879f855355ef7740f7f9ae0a40cb922321c0086d37529bc098bd775188294553c547c9ae,
0x57d683006c85218a28874f13e5298786c6c000992fd8750087461bc6f4f57e45d36a6d21c00688ca,
0xa706c000141b20bb0a1c8a86f2cd0943e2c5a00323c140002859a1c8aadb1bd0943d148b09f29570,
0x44125454f928230a34de21c0059a1c5d50989da1379f93598921c00b0a1c8a9752cdfe43e27625a1,
0x909f5badef3487d156388f507099e11d47500110494f98c1a1379fb45e42a34d2281152640017087,
0xae966379f944099a3540164140010f468f96863021c005dc875013e2656687175426272b9a1379fb,
0x5011545e4234887001a1379f97ed1790a8d164a050115348750001450d4125c6c82c875dc758762a,
0x32e41d400441255d4f9b1a1c1d49945e5a50735b4c75002bf6cdea50499001f97ee8da3c59280c9,
0x452be2e5dd338750007559a1c8a975b6d09cc141514eb6ed14afa706f8ce7bddd32c1a03dfe94829,
0x24c00171873645e7fb1b3ec29828938c80a0325e24c001d60bb0a1c8a9752cdfe42730625412c568,
0x4611bc292fa2a6c57cb9901dd02c2676652039fe330db5000b000935013e1f453398f58f5b96e11d,
0xd57d9a857001b3515bb5f48a2640042525cc1668a945b6d806ee723ae70452be0a9ec27dbe7bc93,
0x4f2fd2b80072f3378ca50003650c6f872e615c032c49945c9c9589840106cd57727cb977545a368a,
0x4fe7c5e9770ce4bb98b1001177020961a7ca157d228ae5013e1dca57e6520a6e40280a0005c1b515,
0x23062001f97ec227b0349c08a2bad65013e18853454a0a34b100d73522e68188c0d000618c15f629,
0x15c0a6cdaa9483433140170ae45670179ef6ec357753b6b46261975872489f1ea0cc3400003b9a06,
0xa227b6f8c1001aaa665257edd9a1406ecb105a7c9ec2c2fc007bdf217915310724f0b10001cb6e25,
0x1a8b6245e0791796b5984c0a32552e3240045cbe700be0008c4e0f9b1ad29e82a2fe850742ccd1ef,
0x81a160d0003043615e205d457000c1594be35699324c10013f1f0d50029fa82c65d624a86a238ea4,
0x3040000c8c0dae675d052300015ee65c07c52d3d1b850230000ce0685857000348762a15c037a88c,
0x228d60002a2fcbf001171600a9e82aa1688074d60001cb6c0a028000d8995d61c45da196941cd6d3,
0x2f1170d0001f13db246e140500003335935ccb35358003e6c65d620b48d62fdec9e8150727c5f5bb,
0xb71ec5f48a6ecfacc4cfb39f81d0b2454bc001f4418cf2300049434230c1358505d6e68722932699,
0x61fe38ea41a8b65e5306b2f225588808bc0018616a2535800b198c4fcc10008cb198c28a1d4f6c9,
0x5e259158d072cd93c368005aca42f0c17d106649e07909a958d64fe9fa81758722089229a86a2,
0x8d0da002fd3111539c005013e295fbcda3c8f43836c002c4dab8c260d439a3e3d5df369313c2bcda,
0x17ae309839914f5001ec92d957ae3a18671948043d4005f5b822a6507cdb369ec39d3c2be4b65580,
0x9a4c0440005a70076e309839914f7000f54f1bcbf5e34558d8571f666b7964f5000af3d4b12c915,
0x7b1151e9fbc60351b4003d48a044f71b4dd4f115bf411001ef7c80f259fe91a3a1642b0e011c6177,
0x1546d454c4295ec7ec25914399201d03e823d4007bdf203c967fa460ac387ee321e0dd000f71542a,
0x6162fa5011001ad419a7761dc368115013e374771b411001c03f5a7761dc781e46b4da045404f8dd,
0x5f5be9a811000f56aa52956b9045dd7819226d0041a955846a5dd952151e54a715e55e47108459a6,
0x7802669d005dcce7d5ef1ec399146d000c14e29fb4aa03e575b861c882248a6a10f8e3045f47b885,
0x69c9b60dec7c82a1ee703e9bb304007c6bd916df7ec380e5f226c00cd7311dc004d6c6231ad161dd,
0x178cd7edf833edf30400a7ea0b197a8741cb6cc16b50c20dee60dbb7b2700a8c1001dd78026765e5,
0x4d46d099d9795a744977339f97d5ef6247b26c6d0018c3053b4d6c960dec290bcb390c2c9aa45652,
0x94927075f588625184cc2148a5026c1721d8a8915846a5791e4217c6155726c003048c291ad775e0,
0x26d1469de06b49b000bc044110010041977654a46b5dd78011099d9796bda54fd915aac40397bdf2,
0xb6c836b5dd78026765e569ebd40cfd91577655aa0e5ef7ca527d46133270500ae26c004308320c00,
0x699911a9d2a2579304002c4a5500bc0017a60e1d7b1f2072db0a9be9c10c6ecae001f126d7a8741c,
0x775e07bc26765a7075f58842321632655f60a8bc9c26cb6e1d8a8c1471792087e45a0865c9b0031e,
0xf9aac425249ccc5018d17b2685662486b76a25b1b4004fe9fa831aa84e326cae449145dd806b5be,
0x5ddad775e00d5a7a406d0006d0449b63112451897e5fe291ad775e00d5ef0bde54d5a7380e2884fd,
0xcc114504a426c001dc6d5ad35a7ea0b856288624a841c07734875ef6a4e3cb57a49a7a44914656b6,
0x3bcdd1a8b694585374009e51e6d585a6cdd00197651193680005f2a7ef180d417000a46d9412f000,
0xa0f715b5374000fcd33d98e368b64786a34c004c084368dd34ca656679479b56162634c0046516,
0x769af681e605c00639794c0842991994588380003754e3817973df36d4dd00002715b5380003d98e,
0x745e0ace792e404563b4f1805dc061285c127098c9dda365b099d967ab734ea3a906a374e0009de,
0x2697d6e1f49588a36c17aa972b56af05c00a7ea05d61c882248a665270187f98a164177bdf22c66a,
0x6c1e5099e1126e13e5dfc619b096488ec2f7f82b05c00aaad5ab96b359df4fd9b12400505455acd6,
0xcc3356c064795fb5f5b80982e785fe22a3c31d8a297368653c6d017002c6cc31a504490009b41817,
0x8da5222c4a002aeabd6b5ca00191fb67834000343206d2f01763049aa93f4f6d5b25837b2aeabd72,
0x4f7167e656b27270601e8a84a0018c4fd3d889837b1a112836b54340d00033d033f6df7ed80654cd,
0x12800aa8341e44a0d85035434002ae4e21eb55a133d031e5951e4005aca4741fd4510623cd62693f,
0x701dcd21d7bda96572d7b1260fe332bd3c155153126b57c7e4889b001253e575882290a0c250c33,
0x42b1076d27500e163615485b46e53c138008ca3708c217744e9484c10cfd11c21002e158a2189112,
0x8965613ddb29540460d91380046cd95013e3484f4044f000f076d4036587855216d1b94f0a500110,
0x58a210722a599104289b13c008044e0e1ec7c8220d5dd9484c10c4713800085809344e59a2a0701e,
0x156780e800365878565f6acc700110429db500a53858d8565f6acb100127454f3294003f44e13800,
0x8104f8044e660e2765ef0982e775ec10c900e255084472c5668722a6a41c895220eaf331d404f9cb,
0xe04e0019838a2d766539b42e7b2e40e0532bc219f580559906965f084000eac28a81c894b30e800,
0x6a526084fdc41462d98b11c0f139dd600238c8210026d11c2a7b25560a957c0470002fac0737ca45,
0xc7524cfd715a922a9954a9e876c9d208400170210840089271214470001cb6c1e8843e5888580671,
0xe8003e514c6912ab9955dd897e5fec92b40eaa9c56f7812ac4410a2956011da949821874915e4f8,
0xc41aa51a522d8417c98b609f013800b8562886244481c8762a6a595b0966811264410a26eb65bf1d,
0x5804e451065d62969e717ac4e000476b5e05d5a9649261384e000217e821001ad7742676598a54fd,
0x7dd827c9f50d44f000417ca6c18441001104296905c1700175872c2599104281104400c56f78110a,
0x99d964998a54fd6a81759a1c8a9a9072214988513e505844142226949b259d52104002d98b971f0,
0x5a6c28722a4610a5d41c06a2189514a183e98dad77540098247658796d991040004514c69ad775e0,
0x8922969de0792c259a046b50a045609c4427ad305e4822d8da1a91e044006557713ab2acc4181207,
0x89514448b3a183e58a6323d406b5dd78187099d964998664fd975aa044000e821b4841449005d61c,
0xb0a1c8a9750701a8851473962b49ee6f9f204c159c0210001182ef75a6c28722a4610a5d41c06a21,
0x6f9ef9b1f56ec2348a322c1521a8b613d79874da2844e0022a9fc1cb6e21589ee7d9bb0aa7010400,
0x1040045112c69ad77577099d9105664410a1b56011da94984e8841ccd27acb44100162215ee7d980,
0x971f71380088692a401c875c3104000860482c4173ac0b8421002d210575b86247d1ee215be5f66a,
0x1a800bdec28722a5d5a907221498b30f88523e6d6b5e01384e000190a6040a4000ee50954b6a558b,
0x13a041a8479b5752144378041058000ee52089ec0e0618f6729c01c8a9660411042a565806d06203,
0x6568d05a0bbdd69b08198a90a07221894b398d6293d4035c5c16501044000e9f5badef8c8160a674,
0x975990580000dd3824c357021002a41bc68424035a016000c808411684cfb7df97ed03418fd62577,
0x7bebc55dbe08400bdd69b0a1c8a918429a90701a8862598e865018705833085757390948daa0f655,
0x6b5dd781771a1a90722189426766a4a9aa749ad013cb6a55976458b160fc409542c1ec675f9609f5,
0x5e441781e46b5ff4c022001a73051c10400072db9f03a0017d6ec8a0a40049514739128d5668722a,
0xa0c90a400084f95d6bf872248a6e657d663091042ad26a973948290ea7a0a8222fdfb9a2f1d04b6,
0x781e47adad7fd300280069f1e4704e0002aa141dcd02c7be889edbe104000cea41a1664957588229,
0x15dea8722a29c0a00029084223e575872208922945d669690a30ad21067a7d80a5814c9c4b65e44e,
0x745d887018a6e0138b65e416000038196fb9af94533d6b5e02d84e5e4110016c044168120b02803,
0x84002092a368dca2c21002a41a0163e6e696abf45c160011444a35af9ad775e00d4ce7bdf2099d9,
0x7b9f6afdad775e05f5be7bc4181026765a79a81d7050020685601f508e320844e471616452aa2567,
0x6a6245696353171088003e575892290854c2d979139e0791ad4c0957fdacad1fe7f20262021001f4,
0xa44158e058a422209794ccb65b8160029222046c4c410033f7b9716f9ef58e21074290004e4996e,
0x8400419006b49f775776568d099d9339982f978084000441608514449098d5ad775e05dc26765e5,
0xcd68b99090440005833084035bee6be5146b5e02448d532246a4160002169ccf790be6611a65578,
0x5e4822d9335b822000210a59808400765e4099dd69dad4185c0011a5e1950a40045dc00840000c11,
0x419006b5dd5dc2679422104e5641425125719c22001630896fbe54c2d84e5e422002995c6058a422,
0x1ad7d16f5312c2d9605e6714c04210400089e06b5147d1758922957d4c9c4b6109794c022001a7,
0xb481682c1117021089097061d5d62458c41775e0099e569c4e531617bac55f665044002d84e5e44e,
0x222461d8a41c88605088005908d08800425173e6e6685fa08400759ceb00f95d629b98c205800,
0x44160cea4088038516fbe6e6661e42454c236246a4110006808429661a179192400223e6e67e822,
0x584855c5469c52b57829002218915d518e564310c47123f9043c029001625bef989091518220000d,
0x609f00a400088292d89187629072216a55d8c5634284f62e0b581f0971cd0690b6ea68088000a563,
0x3f695089393a536b446741cd80d5ef106e887e07b682d885620880067da241041000b6246298c58b,
0x7ac3f9c530578954585d00106401ad7759519d07362da1061f13c00451126b5dd781955dc2679592,
0x4e4e94dad113da733de06b4682580f8e83f4c0956b04b809611744f001ef9203519cd841c680023a,
0x418474ad5e01400761dc781ad1748c654967be480e43509a455f66507e8f0f0054b6711f92b01400,
0x8800b485c660223e575b86248a44f014b6245e05e5ad4c0957fdacad1fe7f202620050016101592,
0xf26d9a02f76422735f0971ba42c3c0001a8120b0a9ec2902908a55b90b42bd4254ce50f00066295,
0xc4163886920721d11579481a6755d25a84f000b62461d8a41c885a95d55d8c43e58c854410a62d60,
0x411602be0418df99b419a342f00198088fd13c6d0016137c6a0022411d614ad5e174006a55d51926,
0x23f24ad1060f05d6a57551926395425106a8841c8743f1b5d90982f0b869775e18cc432d24917cfe,
0x4742900198038220a65c7ca367deb0314290002f5896fbe6e1891126a54665526ad82f001fd65577,
0x23d95ad029001a95d526451125e58b87595072210f96284b24ad029766551a4fe411ab87d9f68cd8,
0x134fd0c2c7b211c41da63622fc5b1c106947744c34ae881f229e30a1c030000b60a6248a562245fd,
0x5df24062b4418472155e45908592a4a9aa70c1d99542e1a4048cd04248b536107010006600e08845,
0x4750141cf30c000764261a5dd3f904242556ae1f67da33611d0b80087220892290f962585fd23d95,
0xb9983f43036041ba21f81db73ec3c23f1c0386534a3341063130005895f886777742d7bc350f000,
0x8d6e1741f46b5a778005000050bd393a536b442901175451126557713192c91e48e88fc356201000,
0xa562b843ca49ce3f45c11829001d07b9f66b5dd600720b221098230913e0fa389507d331040a400,
0x138fda544f0f00058ae15be2473af9519ad7804e0bc004e4e94dad10c0d8106e887e076dcba3edab,
0x10005845d37da913400876295750a44160295818120b2c8a4509533944c00221892920721d5d446,
0x1be60df201400028113200401506401770a42f741df7b9f6171ad781be7c83c58c4d13a2913175,
0x9508bc841a606688d812028006d9ad775e0099d969c057c595660fd915aa0e5f29b181810619480a,
0x6b405775e07c426765a7661030a400739fa801a1044005dc0a739fac59f97ed95684cfa34d03f4cd,
0x480ff114a65da8e0f0004690f162c61882f000c86317ab1a1d8a41c8855d0f962215634296002811,
0x116210b3347b26b1842c0014c58ef5c79252a12f28d203b5231140081b3da916882cb6bd71e27d79,
0x5eac6876294241c886050b00000d6f112f93f6611fdaa0b2e60ce060b0000f033656a45a20482e52,
0x8516f4eae6661d9be509099dd1fd688120b10ef09c4e46a55d4c829001b66b5dd78026765a70bc2c,
0x1a95771d4a129be8b60f00081e108582f001d979255099dd3a9ca5771d0b0000a42c0583335003
]

private def ch_4_2 : List Nat := [
0xbfc3c5b03c0029510e0482c57a913a116240f043002f75a20d0f224530452daf5a9aa75e5b573c43,
0x5bd5fbe4400b0440bc43761dc7823aadc967bc3c882249c54c109340d5f97ee937101fcbe6907c00,
0xbd82c0010c20dce8d5aa07d7a87629072215756342925581622ddee60dbb7b2669a02a07c0000c31,
0x82606bdcb657f319c42cbd442211dd4cc26765e53918f111425112f19da247dd46c41f001e079042,
0xb000b18030c6e65721c03457812c20a400aa42907ec600c315bee6572248a43325c578120758d4c,
0xa003ab6dbb2ba049c01a0b0006b4057743a9f20b055f25a41a0dd1898e865019961e5b0bc0016c6e,
0x82cae0dc00b081aa0270b6c2f0000d4256c495668722a6a41c8862548c3d0b033669ce631aa9542f,
0x41dc611874062960f4000f1bfc3a1f8551b67df9b79960ae320f00047cf21d1b7776b803c3c00204,
0xb4650b6e800f03d47cf2775ac2540f12e020dc006ff0e87cfe4119f7e5fb3c241362070ac2579503,
0x33d9e7ec0a3f4d00eccd9503b0010c20d287e1ce8d5f16a8b760dbb7b2550dc1a0be689c1393a536,
0x781f1099d964998089039140a654397ca500e1fb2d8237223244e2b445b55fded01000739fa045a1,
0x1a04e7002800a86a238c0407c290b0c86317a87629070a2886256a5620f8372143b2ddad015dd,
0xb09668120b05c22000225d15b00af8769af0080044c8248cee088006a4420fd1307c005dc0b1d40b,
0x7ea300aa4210a6a79193c402001dd78026339d979493c2de3bb94f4f1a814d0141c78179400a400,
0x2909f4240b6ec039ce7057d700aa6c2068a7d52f0a40703dfe0ac0c8eee48ce559480932e8ec2de8,
0x2f16b015122e5dd19d0736041ba27581c858842d008005b0228722a0701514a218940a8120b44817,
0x82ec60a005001b6505456f9ef7c802b986f8722400d7d9a8850356c0880200002035393a536b44c8,
0x785159e19ba75a4024000580550c97684de5d61c46ac259a0b5dd1021c07002e61be1c88003b0966,
0x7322e1b19753e61c88224b01fd7eac259a0b21577c588f7e5fb68510291f5a3647504a050066,
0x7bc0b59a2a072252ce0b91d3e500559e1a26919c4840b0010a443105a60b28059c8121455403480b,
0x5ae0bb0a2a070a2894b37f61202c0050d4168466775e166edf3f5037e5fb5dc206268d5888580c0f,
0x82cb307c024509e50d41a00de7ec647b01502815001ce05d6850c971b01f0000323c17000c802f1a,
0xb6c140091406a04cc0eb504140001a0289e7b27050d411c4647edbb6783a06800052042cc1f05000,
0x7c9be054004250f495668a81c88625050361f0d54f4500cd35889b6cc2046ec2f05000a7ea001015,
0x8a81c2dc15a7ea001141008a245015001350560b288a4450150029fa8004010004d53b288514500a,
0x8741c28a2189543505626841180d77c59f97ecb307a0b7d6eba35ef191ec95a474f855a5c0b00022,
0x540baa8795ac1ab0a2a072250440b0020b0d01a000a27f514848a482cb304400011ce02d146317a,
0x40aa99407002aa044363547c142220cc11000c806879b0a2a5ac1c28a25b00b37f48f04400050c8,
0x1007b8409322c0b19753e61c881fd419fab0a0b05f165dd9b784187d6eb7bc26796560e4988f541,
0x7c80a028004188c7d19b786d5099e5abdb05c811002ae4d6d5cc477cdf38040005d55c00c0900011,
0xb26ac6d877812855a5bb6a90a9c187b6e588346b5f66e01c00321864f53f0416b28851044a46fa0b,
0x45c9c958984190027e8a02800acab302c0708a1c8a81c89409aa80a0d8d51f0504f6ae0cd35ccb37,
0x99e56c1455f5b8994278e4397bf297ec2b67b280400077648b2c2bb040b001252e009b189987271,
0x5f4516e0e664283994117764802f096001100026794278e439ca5fb9119f01a5b964240440066de1,
0x2916bc69751261c882248a5f4418f926a560609c7f810045b079426c62480942b8ec0a0014551eb1,
0x5009b1805872204181826a56014004971a05000041fa040005ad3a04400630f912b1a04000028c8,
0x709c7731d15b007aa2a9c56f78120b0110a442d5aad60abaaf0281100ec0041a1800175dd9ea349f,
0x580af9a4070010a4400701c00aaea94e536b446712107028005114219caf81d152b0659000700001,
0x17b34a60855b1040007d49f7bd062619b78656099d97949db940e0840a3a54450807180ca4611b,
0x1c0001e0b274213f49a66de10980a794e95114219c10455072acca6c6658ba175f4766918756007,
0x1c005ea1d8a41c28a21035178141100009b1a1c882248a68f0600758d393a536b464102a0778708,
0x4400b01a1800175dd9e7e5fba358901c11450c02920b274fd66de109866515801edef7c82b0e238,
0x151272ed50434c405400b198c5ea1d8a5ce7e81c28a215540d43e050500001d6bb98163010f68411,
0x99dec2d0bb8ed0d454ad3487a41150aec160016f57d688120ba956388624077347bd5d9af2d99dec,
0x8defc507305800775e1830416701e000a5455016dc677859c7501a001905ed2705c004c7345172d,
0x8755d05c1a348657b0381e816389ef0d41e4c7345155099cbd794bb2b50d410f0058000581e09835,
0x495cb5761c882290622e7a5b78109da381a34869795076c4160024246089582710680058e218901c,
0x4422818ca56c4658ec1a0022911d604610a1a5e58b9b10680003509afaa9aad44508157ea0184816,
0xaadcb5081a04d5d8a4478b9606dcfb04c00429108a160295e96de66195ec838138757b04c000695d,
0x50d41534e8080006417b8754d6060bc681f00139512a9aac1e000134dad11067587db706800aa563,
0x801105013058f9219fa04c004511205977058005adfd805fa3e589169f9886254531a82c1304c00,
0x29dd7872266c1600009b18f9b86c07f5fa5df167ec076868f029dd78541318e8c8807002a9aad42,
0xc6a0b80514449fa6245a7e6218941a2140700143505a13a016b7c4166de1ba207099e52b016001fb,
0x3591444a1280595625f9c90300b8d21940e4123318c110000407813034e94dad101dce058110516b,
0x1ea8aa856035393a536b456baaec0045a133e00b7df97ed951218941d014f4b56023201c004fd8c,
0x4c000459e1061f6ddbf41c657b07a52583b49f6044007e448625074053d19cb57758023a3204400,
0x4c4841c67775ad2318c3453d40ec933c747e0110004187db76fd07348657b1041e86352583b4a4b,
0x4f811000117ec4187db76fd0704c8c6b4587742608cce7972804400630a28754bb71ec1c81300011,
0xaa2aa1580d4e4e94dad15aeab0453f630d6b485c449144ef23775897e4a46f9f219c418390763584,
0x5800450093e6e1892297d19e1a0137764e03dfe195ec0302b8ee331eb0c4f81400026251d904c00,
0x6ac140686804ddd9380f7f8650ae3b92cac04c006859b7842608de5ca01a002c65ea1d070a22dd41,
0xb86248a5f404dfb1200a775e141d0166cb523a3290d80515b07963b0940200041ba21f81db741cfb,
0x2e514920098900c1d1f582d638c8197241268a683f96002800acab3034e94dad10081645106024f9,
0xc8ca1d91b46215581909a5502bd808e00a001dd784b917de5920250ae3b0480041d016dc672d5dd,
0x6f945050006c1b85141300180bae0b5149d6d9b03e8120000a0482619de5454ab6c55d89265a3d63,
0xe239040005dd89a340a195ec0e014099dd2e6480302b8ee320480a001e504a388f42b7bc13419b6,
0x58c0b794267740c7be48cadbe028006c0135157d99427040ab19ddd02c0c7bdbe02c00194107b018,
0x19ddd7872366df404000098257859b7d9df048005aee6af80b0000a4490090c093e61c882248a498,
0xe1f202800775e12e5067d19b04800449000261c882248a49858c12765e56c0135157d99427040ab,
0x24f987224069f47c65a6f97d46a6a2140b00012678ce7d00b001f97ec0b028105de8d0482605039,
0x8f97d9966a2ad7b86a0e03806021fe06e8eb32a33b264a914e4b6cd590a95d880788060000b44900,
0x7f80c0ae3e6c1e58ec25018006db2b6fb237bc0f7f82bb04100002619c3508dd9795efca1b027145,
0xc60f99200f7f80c0ae32601456c1e58ec250300044900024f9872248a56372c06774107d3189200f,
0x24000257d872208a6659cc082adbb5ee0a7520ea10c40741b1ae7da38512711702000774b9451f4,
0x7f96372c080240f574f44291507d6003000882295ec1741e2e6c40f0020a7520e581b4c6a66425bb,
0x39fe58dcb0200903d5d3d10a4541f580060000c098670d423765e57bdf26c145602380e244c340e,
0xa0196bb9909450150180002c065dc0c419b62e5dd5142619c3508dd9795ef7c9808e0389130d,
0x2e00100001709c7731d1014070469fa800407802aa6ab5082001ac65e8168762943d090722181402,
0x5c271dcc74405008030c40daa2a95bc0475d4d5a15f8120b
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1299 59 0x36800000000003ff000000000007f6000400000000000000000000000000e000000000004000200000000000004000400080000008008000008800080128002000240000000000000000008040000000000000d80000001010000009000008008100000001800008000c0010000001000100010000130110060103802004700000000000000000000000000010000020000300000000002002022000000001000000220002200200000a00002002010010000000000000000000000000000000010000002000200000000020000230020000000003000200002000000220202000032001920042000cc80800000000001c1800000dbd66d400240001981c200000000007060025e32000000001800101c691000000000c0000cd1c680000000000181800001b3a6ce80ef00ce019c03380040001041bb3bbbbb810000410eeeeee0000000016eeeeeeee600144105bbbbbb80000800249209241049241041141333337700404004092400400002c924b00124924001ddcddddddddc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001820820000000005805840024114104005921092b3033b019133910000133202313bbbb033b919b111993bb83920001399998000313022220332333033302322033130102331010219b021001bb989807fffef76fe5fbbc7e07
      ((Nat.shiftLeft 1 130, 0) :: F_1) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x5098a910003159950d860002616d895a986519555c1700016b61d4750d80615714f0266257f55a43,
0x244519806293b5a8004ad4574974575670000359d6a568030017e609706164400d6a5697000146,
0x50980914004e53241644000f93c932340c44b9c14ed8813940351304f5a47400e60800569603d57e,
0x9157e6893d2c0f969d306909f0957d039cc4a92b3d5ea22e4600144679303dd052c0b0001823113b,
0x698b05159e3e530920009199961980615474ec265f540308b03e53067945089ea91c004b59165e44,
0x5d9985fa48002479212d9119165e451697e689a72c247000c5665866018551d3b0997d62540558c2,
0x4d64b00153569e53d40e4d5aa40956928005d9734c9730019866d329240016c6a3d46a0012d91197,
0x4c1f02fd4a9300092173660c56658660185569474f0265f5893d64a4d5f04200e559aa928003dd05,
0x51c265f589931569364e569a24c08b679ea5164c000f542135938003a4c452a4d001a66a9456780e,
0x69d30690255f40f039e4940005f9a22c130679a469c2e27c5a9386422d9c7a94593c003159961985,
0x91c00518b05098568826089577a653000f093a3613a51518b0352520025055589094267b651001a2,
0x2478ce359312d6459793cc43412e7042c6c02a83e521688a684bb324b24a4e182a5394251578f5,
0x6a930139a23524f570f55546662466001d274c3693c004b59165c2c6c06b6142a50a0f7b65216a4c,
0x5f5d503a520017468d459440062426615ed0959a79d439400056c5c6157468d4251d2b5159e684f2,
0x5853067a5119800310d04b9c1930663c24e8d84e94930688d4555469404e0019e69251585949482f,
0x5d1a251d30679a65144e000663d64e4d55b1718168dad9459e4ac8c5f9947240c930001915a651a2,
0x91646198f54d50256c5c605ad54c4e0012d9199165c5a5f9a7688b0918008ce3513a4c4b5975857e,
0x198f54d5021718154e339304e002439195b5fd685518151c2663646001745c5479180092d3291c4e,
0x9402661542918004c8f73e52c64597518596846b61544508c2198003e0fa91a4b13932921736624a,
0x31246555a291cf94d930691f06b40e5f5616502f19800509446159e284261ad944c42b7aa4700189,
0x5685b605a90bc0f5f64a0006691466001324b0f791c008cc66198005dda35153167a46000f693866,
0x4bdc151c26625563c04f355454c59e9300056cf65859465e4719a4a4d86440866000f73e53551902,
0x17f5a1475c58d551810997f0013391a4c56c663d9735859791d985696440866000c53459961985,
0x48140681c82c12001c485d1c5fc00190f76fd35569025c4004d86440864002435fd5b5c40451c04,
0x1310ac0c75250000fb3f64390c0047d1c474c69380016d8161554508bf5108b67931031d490c00,
0xdddd954009498128426951ea2713167a55000220ad9e950007a9c94ae5300154941a40bc0f5f652,
0x98375f5d34ac34355da5064c000044ce46954d19312f489bd9180056e556516164d0051d5460426,
0x4c196ca570024c7ba4f4acd51edf99557d620254f1d50340b7e256001417880e021a48801995400,
0x39f8968007553c4f9d0968000983795d5d68d314ad9e73822964000b02a6c2580003774c3467a1f,
0x5f40f0013c5058896c006520f96191965ee0da5a68de85748b959d34f52a3fe56001316925a0340b,
0x9581d6ca4e94181610269517d4f1e5039a44c5d44f4fb3f45b9580003da44c6503565b9400003c2f,
0x9625a355e81edf9938f23bd461a98522d4230a560001d940646c9813e64e16cef970004612633923,
0x7e00e021a4066209765c93dd37b837970004852648cce974005fa476892a4c0f79700095a5c6520f,
0x881304f41193da15119f7c95a4d4ff020001924a928006520f9625a645a33555d1ee5b7e5d50340b,
0x2569702d076506c1b26058409a545f53c7940e021a44c5a3355e87515d1ec2a82a4a48526974ce,
0x6c847578e195800310d03a4b2928000224d4c9263de47645350b2586c10283e0a2241d6c84738408,
0x96560604ff54e5c001716520f9717e961916f247471c65c4009293249a47644f76fe584d60f8281d,
0x22565c52149a5d339c656a5c94181610269517d4f1e5039a44c5307a2149620a8695e020006520f,
0x4a5bd70561299a496121838ce719308521a57971000c5345994bdbd70522071bb710f63c1291e44f,
0x282520000f949a468d318680009a545f5714c52b691ce7240e0dd974f9db0da14000cf68dea7a12f,
0x80e5e46571000ce3793897c004a1186f6154ba5e002580a9be6ba0146c12135c4464f0938d24d10d,
0x51958591b5c4005c6144c52b69177669ce2980e585970d9db53cbd57e0e4a65f4a1216f52e65652,
0x383765c36050126b9a876d3e53d9a2f42a57e0b850005c532499bb071be7052f33d2b7383765d2c,
0x57e0e4a65f4a1216f52e94a433fd1c16d5a67e5e0013b4f4bf94800071c14bccf4c52b691ce724a6,
0x6c9d433a524c24393a60420ff4d4a60005b5699f980004c52b691ce724a60383765c366a1db53cbd,
0x500da29800851bb710a68c0643e4f716d35408640017149a5e33cc068dea4bdbd7054f299a44841d,
0x65ca65c4d753976719216e9bd7011c4b91b71dc807064001324992c6ed95070146f91b859710013b,
0x4b91b71dc8071c7000260dd7d7754190c0086981610269517d191933d9008c1348c5414f23377437,
0x721934024372000585a34c52b679ce089c80017371d32499bb071be7211b71c00719216e9bd7011c,
0x485223ad17480029880071d5353a49310ba499716ed91466080a81a6ba61001887400e9780009837,
0x4b0126b8ff21e63001933d9004d231102335522b68ca72a1311d1a49793c9853b35cea499c34e94d,
0xd8126c9cd12c743f2640000e9907498e5e4f263000fc42c836c93d049cc990001d078725cc978a6,
0x70c1c991be705214be66318cb4e0dc98e630008146cfd67ddf54e66001465114230a650017d09591,
0x5013d35267001df4d9ab998d04852e6f5ab00153569603fe660019f77d53569603fddf00132499bb,
0x9a40097cce4bdc14e13d83e5e9625a4ecd79a4004bd2e97e68000c4341216e9c04711b3f53b6225e,
0x97cc64bdbd475b24884b3c25f00121471ba9a8000fe69485c08311b464d25017d62025646520d9cd,
0x6c97f0701a85a1e2591931e0311e63000fd3fc5462425175d13505898c00996636ae679a4fd47e6a,
0x319cc4e1191d0dc3f09620db28581a57a0397c00310d0571219a9bd7012f4b91b98d4e978743f04b,
0x72181616625857768da84c52b679a493e5f71e66926634c9265c5bb70c1c991be705210391b4bccb,
0x6614e5566a3ee5f0013b7911b99d46510d498c00499716ee1464cf6401348c5414f23329a6200194,
0x7219704a62002298aa5f8686460584099c89517d62597988c4341216f5c04bccf4c59e6900e98dc7,
0x263999bf6f1c69a1c1471c407263000c43417f071c14b8f76fd5c98c0086864149816c8d06617f,
0x3d5024d663001bc7191c7112e7041c718009193302262651c812d61605a36a12b93e635da495fa62,
0x744259a400314d192a4a000f63c26213a4b71a63568c4341555f12e7054e071c48ce354723698800,
0x6200e72c12051ae6ca0d20d5e31e1e18014002338d635002368dd1c71238071c15552e6fe6b00189,
0x71800310d09295b195a36a131231a49a66b8d4147111c3bdbc554140001c7052f4b8f76fd5c4a14e,
0x5699465cef145b204a4e7126b002464ccf30517e569943bc653452f7041c075c46ca4e050006fdc6,
0x691564c5a319800718143e0fa92e6b310d04b9c1071c4470f23bcad5557c53a338d5078d8140017e,
0x66162569028e176002620504e19976661333cd7e569943be38196373163554e34605e50997d6240e,
0x8c2321980460cf35ba338d2368dd76719625ad02568c4539555f1760015b5ad874f1565f16b00176,
0x8d98b0024697d3361c00011835a16e6354f61d8b551815057d099680018462154505906342663400,
0x348d42611955dae6c1238860c80458579d10b21662cf63c0fa1204734e1051c58001348c4408d507,
0x6516112db25d21751d436a8bd0387e7858b0000f6902b031c97512b174003f4fb555890985d60585,
0x88c230c6131e00061c5853980611881e10062c5d651a058458001541e1aa69a5e1d078001003f05d,
0x3a400671471e14e3ed55624260958568543514c31e0005f1805554330def5152b6842793e0057030,
0x489c30f0d63b4b14e94d71590001276edc3070826f9214891b3718d002334218b000d03a52170d27,
0x4d2313a55a62e2b54d8429d4e6414f2a0c53a92770d3a53521488eb45d2000990000fc634c5345e5,
0x997d5393c2f4c32fcc55152b4f99e685234b61f731302680e6a95f545f40660385519718003e9a0,
0x19390d4765dea7754568436988004b5970ddce4ac34685ea27dd10019467266581816124351cff,
0x5152b6855d93e6c001c69ad5303da43ecff0ac0c9a9c93392a718006058409a54989d1315994f26b,
0x314d179529039aa575d34ac343561f120136ca0d0466d0005d604269517d744c5665e551c0e7a9aa,
0x7c269f79c000324d34a4488611b6fa020b26f000c36995d9b80095dd304db2046038551985400,
0x679a187d308566e9c47c269b27d015540bc1062246e1684c2c7180034e6f121217011b85a130b271,
0x57ce158800099d184c00569c6400fc9b1946726658181611473fc260dd7d538bf48e6d7452d64422,
0x589475d2155394f3ede6554780018874076854006a8c33554f5f082121555fcfb07562859288355e,
0x54cfa8ce3158800641c6310d0929219a9bd701c34b91b49cf63c12d644789b26b03da40ac0c7252b,
0x12d4d4c5345994a60e579629b05d79508605840997d5380e690bf2f13028111640004f18061186,
0x38266640001e198569925819465d903e193402318cd536058409a545f54e4f1412fcc34a93e72478,
0x3da40ac0c725e600195580c83819d5792948a0d3c0fa120156c94734c7e718003e1934d12290d81,
0x5696020a16430156c91d874004a5223c0829c41a1f8bb34e1d96e1d001ae6c82a056038615e9c400,
0x11b319199c41a80d5e11e6f874006421d314d1665224f1803e986640004e5c646cc64661d380dc,
0x6f921641003f1954e5c62098d46cdc3e9299b21d671471e000345994a5223ea6c51e1d6564958195,
0x640006615a42192538bf35d2a5764f685f226d8d000789193302078000784c9265c5bb70d9165c1c,
0x340ce3795a48d29489ba7010883a065395f1c0d734d5d1e47b1ca207e41193da176c9b039a444530,
0x997d635904866a6f6364ba354454e310bf35ca026d9e68523574bc87c1b6ca4f464190460328000,
0x46d263105816000651971758109a54285ea4ac9c685ce0d98d000fa681348c561651971758161171,
0x585b2605855d25168c5d9994351e492f47c87d23160d032d266ed1b6f81c280004866a6f5c070d2e,
0x5500f6a9950006b585815d25168da1999474ad3e161aa341265c5bb7326403990000fc2818d12c6b,
0x1ad90606666564964000651972709c00147285815d154718006558109a547a92b271a17383627000,
0x3858730d01d1266ecfc12c7e6c858000a0640fa681348c56155197612335c54f538d7280007189c,
0x154101956a9a69853e978a0000a04b59165d615d1a051c6b605856a9a69994303c2e5f52b2f649,
0x551816102690d7d651974f14e506545c4c32fcc44f95a7250e4a858001c62818109a4365262950a0,
0x8c1763d93291d9165e633e64b166464cda8021611e0008a5c78a87861c583e193401348c633281a0,
0x57db3001b36c51f5e5af56990002038042a5d8008c2323c2338d23647db1475b21484b650a000058,
0x17d73425644367340086981610269517d6cc45505a45dd3153cc0818007aa534f9776694f5d8bd,
0x5ed1f5ec0099a1d3c04b6c9b44767100231102338322b538a94612229ca83a8eb4e94d45d2000a1d,
0x1ad81615a66a87450e5e9c67100133282294662a81994721616057768c744c5a49793c9c4a000179,
0x1300047412711af6d11318c1d7044c4584c0023620db2476730015465574681479c80058574681c6,
0x70e0c4711b1c23644cec4786f5d462002194a4c73ae73131ae6c957075be4507014e0c4411718975,
0x57d5e8d22b538a94aca72a0d73a9ce4e94d0d9a17b0621315a451af14d1f454cb26c4c001186e9c0,
0x2723612db24744c002294662a9c59465d2d9c981610269517d625b3285413e9a066a3153d768ccc0,
0x1705a96d280265f5895018c62955280006058f54ca00007800d905eca0132308c8f03ea3371a34,
0x1d26650d2b515a1979cd039cc284ec12cf08c63329948440006c9fd049c4938ec0014251949368a1,
0x682315855465197605848ce544b4265f54f53940300c24ad3d72510001c6271611ad8161574699aa,
0x3ea3371a34272365846b12d81615b2939c45d1a66a8740499150d48515a1978255f4a644c00440fa,
0x1ad8161574699aa1d1434ad45684a1735b60391f731b7502338c4f012db29381271116002308c8f0,
0xa044d10458fa682315855465197605848ce544b4265f54f4ed40300c24ad3d72510001c627161,
0x1dd13002314d2332991e000fa682315855465197605848ce544b4265f54f4ed40300c24ad3d72516,
0x5d1a66a87450d2b515a1978a12f5cd039cc478f012db21f0126edc487e5d499c09392399d1b3f4d4,
0x1167189c5846b605855d1a6655435159e285df4c930339214b9bd2700044d167189c5846b60585,
0x1878c2328cd1065197192479151300161721855dda35213167904995100011044c9c8c2321389c,
0x8ce313c0526ca4e3ecfd7e85b478004ed402f116002308c8f08ce344419465e36149b2049c493910,
0x1153c730ec12cf08c633520a6130006c8ec049c499a4e6d8ec00206869816111909a545f61471116,
0x4661d6da2d8b8740004c272464cd132811047994585c8605855dda36a0744ad31679a4979cd9940e,
0x9953c4ed153a8741157d095e714d148bc9c8d90d1d0008b62e27000368a65f42579c534522f244ba,
0x5f53c504a6270009193361ca01d02690d7d65141869842993c1d00060585551a36a1314f99e6925e,
0x615c650ca1699aa4f924515a197a1f4eca65f5cd0959104db2049bb49cd7498a03b0740018161026,
0x14c00719106042690d9498a544400055272651a66aa436153e50e5e8751000074271549c99468243,
0x4e94d0d86214d2770d223ad174800214c0035dec14c6c4390f18c4372853001154445310d1472863,
0x7d1576c012045c40b5c18801810400441a0551816102690d7d6259465d3c53941950c33a8da7753e,
0x6925e4f21d104006058409a435f59465d3c53941950c33693e49131679a4105c9039ca5d95e0c90e,
0x4661d10000131933da308a6318aa338d22b2a4a78b0a81d07800d905ed19540534cc41551a34f931,
0x47432001917283d039bb0481e7d45300176578327d11d6d1af055576c08d0b21613000102616417b,
0x985c70fc3e538d83113a5352670d1837d1748002130006417b465509994e310535d84c0c8637d1af,
0x46ccb18800310d05566a3ec74001bb70c1c6f9c14611b4bcc832cdc4a88f6c0ff55c620022b29c32,
0x3089e4500047ccb4611c6e91300176578ff55c596b8fd47510001c799874499bb70c62071be46138,
0x13000441917280e5f4672f4b54551d6b957180ff80c94478003f5af1509e36915001133f5af150c4,
0x1808383cdc4bd1e000921157d114004611c6e8620004c189905ed1999914478c434155461ba3ed1c,
0x479484eca65f4d709453728730f5bb70c1c6f91846cc6130008ccfd8c51f44c623cd4b3191d6b9b2,
0x3ce338d2368de3814c73052474c9913e459130006417b475ae55c73002655210414c008a62a13265,
0x679a49a5c997834605854f0452f44c14e65281df4c9366ae3041045000035ce49998530004c8c232,
0x2997d09591728126ed270f4d71000014ca12813b77d302fd321300091933195946a17768c8c4f931,
0x681c617181615a66aa72651432313e5159e685c99792b3e2308a6314922a8ce1f2a4136c84c1013b,
0x4a90f1040099c416225e1dd3d350ce46dc0460410013b948bf7254b255304ad0f104001055b11574,
0x3845001746814717181615a66a943231456780f650a110532499bb70c1c6f91846ccb52d3d7252b,
0x95910d84c000260dc3473834001bb70c1c6f9c14611b4bccb52d3d371c920db24ac12645d60957d,
0x700d446c410025e7253b4acbf52cd75f44c19cd70000e459ca4660c82118961c13792f35c005f5d9,
0x350450015b106464cc65651a83f97768c8c4c59e690454983460585996670fcd79493d620ce1dd18,
0x751c94ac450016112db25d1a051c6b60585699aa50d452f4a11f26787d23338bf461c04ed8846c77,
0x12db25d1a0069471ad8580d4311cbd1040065d8d049b23e8834d122370d7000456505d6058495252,
0x284473b1915d82e5f519500d247db67f6661140010587400fc115266edc3071be4611b3191935d61,
0x6ec8f1c6268892455000621e10391e0005a4b59137800400fc5844b6c974681471ad81615aa50cbd,
0x308b55b4004adc94f5136da667f4153791e4ecc22e940465507e15446c0732e0c4616a001be8081c,
0x231a12f4a16292b3796a7251e94845000f8131400396d979e14f5276ecd4071be46d8a0013b458a6,
0x5f53b500c24f5c97512b1140056d7468147171816a80f5a8001155b5d1a051c5c60585699aa50d45,
0x7313d44dfd6da666300086981610269517d4ed403093d725d44ad8a000456516a4005d6058409a54,
0x135950004b4adc94f5137f5b69998f00100629945844b72181615a34ad31679a4994ec6442e5f40e,
0x188979400393d75913350ec6d91b7001520e6680918080c8891195412448a07888c70cc097d208,
0x765fb061c183e5810400225b00802c235be705f601d2f830dc461d9001b66dd1f718005f44c19db3,
0x692690d1816166563d954edb35000e458c2759194f54b3b1ca20c2e5d83371a66540c47d012475c4,
0x56c656517768d312319e0d1859950b3f54b44c4500041116464ccfe6315b195945dda868d312319e,
0x61d003b19465e1a149816c8127124e3f4fb7e85b11400585c86157768d3167a6542cfd52d133b000,
0x9cdae6c8ec354cf301226e8791edf93b0004908087d4442d4b2acb9668ff340893b000919333f845,
0x400fc3b16112db26817451c6b61543284fd47c62474c63b00065d8d4b4fa8c6358d91347c623191d,
0x14ae3c4dc23c70808700012948a008841f3c4008fa3f90241908f13d1012b8ae0015e55cff5dc00,
0x31919475ae6c857055f41c10a3e04c12924038d087c137240a80c94645d6228410012b12dc902a08,
0x71c128c4500041114ec56d6a651a05d14717181615a66a9435148c679a1284bd9a4fd44d1f1894b,
0x8dc34616658e0f942caf114003e0fa5a9746506b615472b9436a84b8d9b22851f4764e710f9348c6,
0x12dc86c98568d1d939c44c59e690d23181c7066528cf923c0056c4591933195943f9a38d88c4c59e,
0x6156112db25d11d939c451d43348c6071c16a8a128cf9114004cc8f65197149b2049c49388f00161,
0x6156112db25d14750da62852b515a13c91f4764e710d29914023c008d445400fc8d91f23cfa6346b,
0x616653e4f2410ac25000400fc23e464cd8a651617218568d3167a653e4f2410ac23c003e98d1ad81,
0x6144b6c9a66a9432312b515a1285c9378f93c91e939c4948501040091933195943f9a34c48c67834,
0x311054c88f0011f4764e711b13181c7064b4b845000418c2321148f56c943e0fa5d16a650ae1ad47,
0x554c41a5033dcaf2bc003e0fa5d16a650ae1ad476044b6c9a62314568669115bc3c8ef999552b5b4,
0x812f89c4a000b92b1bf3dc69050c434073538986d51e080b289cb200012939c43b0006f0f23be66,
0x3b1b220c9812a358de381cc6691c4a000f9410ac260002c9031a44a050c4340732611c711b5071c1,
0x605851284b6c8ac6f0f23be66151b431247165911280047c98475b134866278ac001b3039d62bd1f,
0x2915e3dcac0011f9391c6c9c23181d6517e83e4a86ca4150001944056d946a1a323131679a49a434,
0x3c8ef56a4a2bc59646471a5906d0f7074a483c4a001a87b956624262bc004a656641b40741583e0d,
0x12c5265052000c53452f7041c6edc4150ef55d5a6c24a0b5942b0540004a314d14bdc1071c4151bc,
0x8dda38d5316923403c0e7944a001835a16e5ac5400133128783d9905ec54149b2474ef6d15a12800,
0x4c1316a4d568c676255619800128035cc661e2474c99165cf95f99b194c52bc590957d624ef8e156,
0x68e69558b20024764425165898e1568dda38d53167a6551180694c2538ac0024a5f86a615a29959e,
0x9619191c2f00265511803093b2b000261462b24a199942c99e69265511850be5416de90bc004c42b,
0x1617218568e6567931250002515b19800314d1020af4bdc113c2f3ca3651a352b19e2c99483c66,
0x100412806498c64000f226094001462519465c648698a60647311e40997d6240e69155689a94c064,
0x4bdc12801c13dc41e4988da352b19e4c4d51edfe4ed42600640024e47df93507b5119e3553126000,
0x4bdc10704f710790bc988da358d0ac6793168dda5597c4f53b3082f000a00bc2f000f6190c534408,
0x938997dc94002363be351853b30864000a01384a002463cc544cc4a251461902f100660bc00314d1,
0x8d6378e2398ee3c250004ed40458c2475b24f5f7055cc0ce0d26000519491a9059346447c50710d2,
0x618c534599601854a5474f0265f5892b95668daa9459e6852b03a4f7944603d940ddce250f28f498,
0x1780c110ba78cd53111d6c940120a418c1d350f582c933c400088340d0008e2392e4008ee3c26000,
0x514c33d0008de358d0f42ec553c5896902e3c400229ae9387e710f400167155431a17c6259c7493b,
0x5d14f250006b9b09391d7108e348505017d6205e4ecd52e8bf514a5670a50002e03d7d6259c50455,
0x50155718a5000943792d6859165c3460585994f93ca3d47c982e4f12ba333d1a42948a2ec5550d7c,
0x294f16700f2e5a42940051d4530cf10000c798444acc430d3b854b900143671741114f5f188608c4,
0x500d23511d2d5ae4c10255dc62e4008d2378e8632959e6849f0957d500d41853d94ca50003460585,
0x2966c671472e54360185098345f59e68540458d4475ae4c021719f4540a5000bb3c4c3679a10957d,
0xbf32ca27051c7101c3d00050d85098370d1d167861350bf32d1c7101c704a228dcf6a95d2e400,
0xa23117e6e420274316c20d0a92982cdc071c4470a2001556e420274316c20d0a92983cdc288a2,
0x3d1301854b745ce614a211d5f6b9b26a82a0541683df909c177108239ca3318dc55d296e60908098,
0x55db729400408f52aca2000f98f498296358ce379b23a6706351cb92ecf130def679a14ac256264f,
0x28dcf6a95d140007a9ce4acb9000d23511d6b93055db72c0004b59165c9826000518d23511d6b8b0,
0xdcb91900047ca2294f926186315996018551d3c09a6c650370d19e2c0b9184cb471c407050704f4,
0x12804140401044a000943c0503ca3651a358d0ac67a6c6519c51d494146450ca1140006018519026,
0x45d20599695e959260006fa020b09400048055b234c471900050ca11400010041104008c2323e0fa,
0x6de1f48c17000fc3c13c8c4bb30d6d8cca200265679a127c251419c9b02b9ae5303050000e636d3f,
0x16cc434118211c046cd23511921e0428c002ecc37bd6d368fb5545916cd0461ba6f5c005d1b9c0d4,
0x4e94d5d46f000990f5267ddcc6ddfe7fc474ad500b1c13266e7d8184a5cf0e82780118260a500059,
0x2087a275bb710a53106f36cb087c6e83118260170024f7315d039aa36c0004c116c8b00011a1bcd6,
0x65c506018509837744345f589679a10ac9f671492881728cfb8ad3b458a7309194f5761909446ce7,
0x6ddff01d5008df629400310a5830a2460a20003f1ba6d294008220c0a9ae2601a6ec6f288004b591,
0x8c00250a2265f7295182603a08d2648dbb87c122c0db08c006ddff540237d823001c38303d499e5,
0x5d894190230003d0f0dd358ed2c43a000e71207a83423645d50cdf7049bb0f43c358ed4e94d2c5c5,
0x2a86d000ee360df2c4be000e42f8cd2c4a5000fb8ad3b458a7309194f42346dbe7001c6ed180e9d5,
0x464876c1230f428091be7051b018276ddf68015502d188206d2e0b729406000be1b4a50f10642512,
0x9b1940dc34684b908c5b28d91929d51a40e6a95d93dcf4acd5394481ea0d0cd5f2c1f73861f049bb,
0x6eca2498230012b354481ea0d7f0b048e1f05c0051817618c534599601854f12951d490997d624fc,
0x4a5474ec265f4fc9b194501160dc34684c24653d05e4f36d5d119aa7f00e7557619033251f746c12,
0x671749b15f8d231842120a81700185098345f5a136d2b05da64a55f3241700186314d1665806153c,
0x3da44ac2b355ea120826ec252503d0f22546e66348d03a1194603e83017000c22f13d4657605d43,
0x615aa50d4f6726c2880051c9f6859c5d0346066c03da453c0c8546d000174ed80611431a19c749cb,
0x49ca96edc34301c6f9184891b318cb324e04653d22d767255f4ada605c008d81705c005f5880982e,
0x57d3b6200e6a8aa000fc3c1272a5bb70d0c071be4612246ccb3813d22dc928c001b4a2500173f0f0,
0x6ed1812015191b249e115d87c515a14661f0957d321166125d999b62dc00348d4464b54f576369cc,
0x70d26894821f8cc7d47b2dc0030d2b28cb746caa5017d09825605a1798f1670aa001be700940702c,
0x4ae154653b2f1162e97d998916d8b73c10c2a406002368d2312dd183191b6f8940b048844b7001ba,
0x820136c81a05c00018fd8aca708d2d6459705cbb2a94727da1671740d1819b00f6915f7995103176,
0x70c1c6f9184891b370e03183b0fd1905c17001434f18008c003c4c3685242689d87df6545aa03d94,
0x2201b650c632c132d5c93713e4f48241c910000664d003e1478c6335209c8d23608cc52ed2728dbb,
0x49ae6c8c92201b651ce04c9d000c52ecf130d9e685276edc34905a6441c6f91848a1f049ae6c91b,
0x46caa8d4a38d8910014045919832040fe4a499b77ed572a8003f507524a300127169bb70d9148836,
0x28c00658f88c49150c23601850997d62556699aa51524679a103a1f274d179522215ba6f5c070c18,
0x6b8a3000fd3ed465245b928c8464997dca346caa34c86122022640022047804aa000cb39c876c086,
0x62556215a66aa51686004ac0e4612293de52b84603d940ddce26516464a334c861220926400220aa,
0x5f189671743554f0b9a403082239bb6c1e349d580a916849192a800618c5345996018508d290997d,
0x616653f4b750d67154aa5f1743554f239b02b95849dc332522244003c4c36712b798b70014359c55,
0x4b4de64597685560d1852ee652295f6c0fd5d82c6f9404651b34891000912652d3799165da10d181,
0x5f52b52c0e7313e4f66c4220822487341ce84d811fc6e058098801600017245471797d6259965974,
0x61487099d124c004ad676864f08468119f71b800314bb4b59165c8a5d82a57d7451cf1684c36a825,
0x97523800ce2fc844dd082c00047d13188c64651d6b9760a86e698d59b95f209bb7492724e123fd43,
0x4a0b86f4ff5252e16df325400340ce22c953fc95001214a1bd3fd2e9819f311552e0004a60d2c21f,
0x2559c9b26b53d8003da41402b84dea095ed69e662540050c236166c099d10d1892c0c957e0d25521,
0x1214ddbd4212e981f32e00026a707de1f1f9bb48d262fda27ad5c2c000698d59b882121bb74926,
0x24c005c0782552b59d9e6864f0955d1a04661574744230acb0324d3209bb498b8340ce52c8b42095,
0x748824acd5254002549305cfb1e1905ed1955dae6c17611c2c6f9c11915e3251b85a6f4a45f46200,
0xd1a1084b8000786417b4657657d5e3266f4a462461bd6be0055db017c2c858b0001a03e95d49dbb,
0x1b86e000914f5132e800698d52087a121bb7109449d1b2c0915024e6b8d20a91980d5f84943615f7,
0x4ecc21a0001e0032e0002e12b59da193cdb1a046600ba1e1905ed4e1b91d6bdfc568593106e001ae
]

private def ch_5_1 : List Nat := [
0x1b8007a8ba50d9c9b26b0ada403cba001806153b0dcc23112a22ddc2e8004ad676864f36c686013d,
0x9ad4f600449985067c9300095288931b8b8500a01a0d59b8826edd2498ba0982560585141ed69e66,
0x319195d95f5d1a008c6e000b828121380936815d53d84621cb1de66039a4695a94c0930002367174,
0x646030cc06000461e9d33552b118004cd2d645971b8fc3c23149dbb70e33071be488a93249346d18,
0x92806001917540e6a95d74d2b35448834337dcec049bb6bc3d56a4a0a40001916475ae465f70a421,
0x50d80614fc9b194098370d17d679a12e446018786417b4654e0a5761915e2511b860626bdfc56859,
0x466058315e57cd30a4fc4f0a92a162610ee0f82900048860b018a366be34569d59283d0a40091823,
0x2c000685ee0d0a20024f74dee0dc950013c2a49c62140350d24f5197420c0f43f9287a000786417b,
0x788d44f4b00003d928b0605840997d6265294c0e09e54651cf0dcb00005d0fde0830265f519500d2,
0x3493d465e276a0c0f4346043f9283f00006680fa575226f5c070e0046c7a2c1db7564f0957d4ad40,
0x680fa57522701c346cba0997d500d44f43f65254751c94ac3f000950fd2b0fc00605e0174ba000d4,
0x54cb00003f4b46e645971b5a03e9276edc3071be4891846cc93195f4657625400345994a4b051e5b,
0x939f9350004ad31691cd038d4001a32c15d2c000755e59605d83ccd0013d931e2769810f544929b6,
0x1e44f351482725b940d583e5896895000cd0f4ce4f4d46525060654751c94acd4000a2350d52c07b,
0xa4d40012f6f5c14881c6ecf00f44f740d54f8d40009591933020d16652f6f5c148918071bb710f0,
0x7e64e6bd57569b0929b40f5e57545d6502c18c15858290013c96d8454e4a351a03ea31489c070d1b,
0x13dbb7103d03479929f85680e691af4c64e355f91ec29001a03ea31489ba701c38147946d5e0a47b,
0xa4004b46e65c6d1b4000a5334b591680fa5d92770d5f488c90a400345994a4d43f0294bdc13341c,
0x848aa46590499c754d4e310aa001bb70c82488ae1b800254786417b465500a6461b4d16652951c06,
0x12671e4a54ccd0012d3799165da10d16760585155435f1895d14f178d5239b00a9583246e49cae,
0x5f58955885699aa8012b03922461e52b80f650377388634ca3465163219054dc7350002184882486,
0x6c84737400134606b84d001a0559899a426605e003c2b690db002462a8d166586601854a54708c26,
0x391263393d7413b0c51b1bc980c40089031082020c4006e1fe7ed55390008c82f0bc001360f8281d,
0x1d57a388ca4e8b33040d0025d49a5278a550340b7e00b0012b4c59e6924f0d18519d7d6255d03940,
0x5597c626694ec2619d816902b83c1902dfe2c1405194c339b60e87154de2880be0e00a548a57e125,
0x339534f40b4ad3893dad5740d0000b9558802c00939180340d000b26906703d7d7940e0c4000c5a3,
0x2965d335819640d00179641af56a4a86ca42940000d739265d56a5c0e800034a097526486596064a,
0x6e15550989614262c800965859959e87c192c0000ea4e460fb295c79595a0e8008aca70343a93918,
0x13cdd34c7b96df90be298a8316520f0343a2ca4e5c25d964b0605df42d36034003f4fb518b0975fe,
0x501411d99c731e66113d4ecc22c000314af36c3a00133314d1664af4a52f6f5c14881c6edc43cc79,
0x305e6780260d17d679402998039cda46d422810d4452120530338b000181610265f4a6304002417d,
0x6f922325586b9b01f88e3f8cc8cd2b2a5d2574b036d1846cdc0340000d73484e056960648db000b0,
0x661392c00046d19319b1349184b9c31de1c4997f068770000d680fa8c2310e92d49d9165dbb70c1c,
0x3119d4e4aa000bb3c4b7229ae6c19c5d05e5f48e0b1be705e657d2b5d8cc4a60d0547700d739999d,
0x49e122b848250b046d19319b14ddc7386662500000d7349a66660b0000b02a85550d7c00d7353a66,
0x675984e4940011b464c66c51870dc749874998b000167155435f1895d14f240d5239b05602a3246e,
0x2ecb7229ae17989114f23bcad554d92a8002a8942ecf12dc8a6c174179890b1be57d762c0035ce66,
0x60585252308c81400e48050002a81491014001905ee662a96715589240d5239b055cef6d51f2a800,
0x1f20d87c15114d4464b06f990071bb97414000453c8ef2b46a4164a6d132114004b4de6459768434,
0x34599619854a54708c265f58955885945a66aa004ac0e489e52b80f6508614c3734dce28c886b847,
0x28c886b9b01f21f114a04865d48dbb338cb049912048d3ec6850045000994651847cc611400050c5,
0x69e661a000314d1665866152951c230997d6255621651699aa8012b03922794ae03d942183734dce,
0x30c8488552ecb73648a6b85e625551f87d3ecae4ee1517800155435f1895d14f2406e35455001ed,
0x31919475ae6c88a0a8163256750c558492703400280684c9264e5bb70ddf67d217980f692663812b,
0x5159e77d304c8ce4852e6f4140000d9181412a298a8454b4de6459768434605859945e2451f44c62,
0x1286615400052464cc65651a34c59e0d181616656addf4c8450016a5d1a06514717181615a650ca1,
0x37d1748169198001d171499916edc3071be484b032110178008c2320bc8f00c4e13800104a011630,
0x360df25d174818e07c006b9f415c570004b1f1b21a80071e6617a618ad4e0f8a7310d8499c34e921,
0x4551f475b215c151c0300022b5395029c57475af6d1576c04b080ae88d2407c3087e00065188203e,
0x60585699aa14d434ac8c5159e684bd93e693791e199905ed199981f450b50c0626d10712c1f000d0,
0x484626f5c070d2e46d26312175701c0687785a031906e001905ed1d999b40c0005a9746819417147,
0x4661b071be5d92f46d5e11e1631c961b8001b8d0321325c526645bb46576071be5786446e1619000,
0x249ce0d9911b921189bd701c34bd2e46d26312175701c06a161de032584731c1a000d032132499bb,
0x1015b1544e8a62a07e464cc65651a83f9a312db24ac8c4c59e93e690d18114c3071c666226617864,
0x5d86400133345294bdbd7060d4601d57a1883d1f2945e0004012cfc0c0006c91d6d1af5681f0000d,
0x53d5d3f06e345e54a5226f40e801cf09c6e0012d49d916edc35d8824895f31c6e000c52ed2d6455f,
0x51cfc7960d018462e40e578ff5ddb06a8735555a575fc929cf278286f8c246c6185870001a03e864,
0x6846e1c12d1b49f644bb190c35d89a5d1aa4ac0e7313e3f0476b9f45dd501b80031586345994f129,
0x1b4bb1917451cf1684c36a8252697d4ac0e7313e3f0476b9f45dd501900060584098340dd7d6259e,
0x6bd5717db08582d0b191780330d02488df6159503f42c0012d64576191a03e95f49dc33252219000,
0x441b02e44655473755fc0389e6a8c25746173c286fa1646c06000fa289226f5c08320046c0786062,
0x488e00a0000685e1ba66190c534599929298355e0b14308d47614fc018260d0375f589679a13fd77,
0x685de55885061a3802044915787daf04d1d93df90402c0010090d818cca999a2b29ca83b83e83118,
0x32456569606bcff475ae5415815da00a000380d02d856000c50e8d150d47615226e9bd098340dd89,
0x314d14bdbd705184881c075c43d8f383c4d1e44f294d34747b7e406001963e2310a02c49dc346122,
0x314d16652f0e94761823615d80998903d566a8280001501806000015956c01054010000182891933,
0x445dd3686c0ec000a133658f849dbb70c126b9184895732cc96bc565607f68147699454921f0b000,
0x6112254e0c3b83e0b0004cd276edc3049ae4612255cdc381af4383b14553605847e26b0993c53941,
0x335847613c0a0006417b4641f0199465c1d6f9c146c2c3d993402318cca98ad5029ca80ecc53453c,
0x12f7041c6ed2692a66604260d189679564c5a30ec00651970a1c15c41c075bb711b292a4e568fb,
0x999606050f0d19e4c03e000c5345990a03b3e03a489c351c2361985498260dd7d929de9980e79428,
0x4cd963e13449dbb70c1c6f9184891b32cc9381230f99465c126b9b2561a051da65159e87c1b0a000,
0x314d1665294be0e5782c3ea310a4ff8ce351ccfe8d8060022b29c290a40008e6c0b0000b07871c28,
0x18c737563610e350a400651979b12d3159908c28002298a828068586417b07d190199465c1d7052d,
0x5f14e018002d905408630f8003dcf51cc638d8c48d5555f14e0b000314d16664a4a4238355e3dcf5,
0x3e81a1e0f06417b07c280557e0a52d6442c57a0d4a4c91583e3115c7492b330827111c8d9af8d555,
0x325220f8000b0173e9276edc3071be4611b318170011f188c60b0008c02f12829000068c2320bcf8,
0xdda105446835f708433644210012d64417465760f8911b5131891d6b9b205816001a03e95f49dc3,
0x475ae09df94647b0620573d770dd946de54519ea42d4b0fc000a0916194708d850b11d6b9b23f034,
0x3edfa16c4300016314d16643f4a421680fa57631489ba6f5c08ce358011b2e8fc8d8266247944c2c,
0x1180010c2c321b63ed4616d852f14210c0010d9483e58968d51edf92c91d10c00076506c981475b6,
0x10c464642d475ae6c97707594834150b4003ed576b9b0804470b59434e0f1ecb20b4000b0c83ed5a,
0x8cd0b62d262ea4a16c16002464cc08020000fd33314d1664954a52f6f5c146122071bb710f01e44f,
0x6225e691404c2280b400314d1489c070d1b1e8210001a0b408058c53459925529084fa8c5224d1c3,
0x5d276edc3071be4612246ccb3acc91593d45d2054c3f6202d501b705c004f13b3a93a534020fc00,
0x6c07e049913f88e8cd48370210011d6b9b25607f68147699245161f08400402335222b270a72a021,
0x945aa679a14901887df906d940401393c10001276edc3071be4612246cc632cc915821245a0561ae,
0x7e5406207b4f04c05c003e1968c417084c53443a50d85489ba6f49151c266242c475b221556801a3,
0x3544d4c5a483c0f0b0006b9b27e41d1ee0f34c600840005db6518ac679b84c47b354170011f475b7,
0x4ec67691fe4c41950071531e27e2202f8750e152328e245d202cd6f0b40055a240802461424000d3,
0xb1814c59e7603410c005225b2702c0e0007942c1ec3183c2d559a34c5a46cc67500e40b4005f189,
0x4ed560b424892020d4170011b1bc980b40005d500b553604265f5893914005c003402d0f42d000d5,
0x3394422d9e9a531559a3090008aca70e0431ec3183e586441749a5d3393d02d31691b319e5e62540,
0xd400605840997d4582d000fd3ed46091261a42d0900096d3c6102c0b00010d0a1ed4a7f82d0024a,
0x1e44f0864e0b0431ec3183e586442405cc80b5530d526974ce4f40b4c5a46ce5e45806001b86d946,
0x1314e1a46b4676255602c00018298a62a0581091933314d16652f6f5c146122071bb710f63ccaf,
0x2e0a002000034af0b0430c59402c035cc3b02c00281260ed213380b68d56624676913067da95180b,
0x14796cfa2ea314893470d8b42d2616e4a02c0091933314d16652f6f5c14881c6ecf30bc4f02c08,
0x5c003ec0d03400569a222c10059e87a82505c004ad3893dad57416001a169d4404000420ff2ac0d,
0x8cc238c4fa02c003f00d05d264c9bb70d22484fa61a6c61660321f3524fd67c7d6b95705c0092817,
0x5800694104f416769d408816000234f148620fa501222a1c349a4a3b5620f1a57413d05c0002c17,
0x354876ba5774c480460b084003e8ba4893470c265f5265024a05953611e54ec3c358ed4e94d2c5c5,
0xa180614370d19e4ec265f4b950116309234c21f0848b7c5dc4d40b0024a7cd266ed354e01c7726e,
0x500e054da54f65e691a94c016000d16640b3d9008c6338aca705c0b0000b8aca705cfc0598651e6c,
0x65da03e95d8c53449dbb70dd24892b330823f8938cc0b000f6401968c53449dc34f1846223348921,
0x87d2648deb688bf570170026b03de66912b0acc3332136149f209bb141261a0160000b0592d1b591,
0x834c384d85055b227c501f9bb1a126058003c547684c3268255f52b4fa4f7300e6a9517d07e1f1bb,
0x569304e1ac08800234893182200127489c3084008ce313e8f005d9c5d26b0595f03de6691294ac2b,
0x5695531022001a24c13867df32845b61424001bb70c1c1f9c16b9b2484270a8158260b57c22340ce,
0x26c670f151d9e684c3095890915a554c4090004a4213ea6c671ef3c547679a130c256242249824,
0x58fc0342209d264c9396edc30707e6b9b24842a054e082d5a57dac05800090fa2e9343a45b42c27,
0x914568547095cd7c54007000499324e5bb0707e6b9b20a81582d5f0f9746b26c51df33055308800,
0x51da130c255f52b501f14d5387ac24001bb70c1c2087e6b9b2484cc0a8153392b82d384f55f0f974,
0x80030cc14ade6090002703f62266979a4501a94c022000fc088243e9270841c070009b024670f1,
0x6912b0acc384d8527c501a0020013449c213a4a870d21338eb4f51748022670248553b3a93a53402,
0x4581b6c87e1f50c030009ac9f6840f690346140c1421567d3b54cd903000008fa3c0176726b7980f,
0x7cc9c9999f518ac6a5a10b97d165f1504020002403111518ac679a10ac251657d7a47648d3d7421f,
0x3ad174803f6018850141694da4f422651421119f008004b59165c168aca707002499324e5bb0319c,
0x89945084467c0c000b80a4a08a62a02cc52ec023d90065a314d127085c38cd218ac9c380a72a153,
0x43dac67d2c645586b9462b1a11687e3f80f002338ac9c29ca854ceb45d200fd8062140505a53693d,
0x33826605854c1df2840c001a03f9586b87e040003055303cce0413d1314029a5e691a94c00f00132,
0x6861f2740f000c52ed27085bb70d213800c040f151d9e684c303c5a64524428126ca1f4b09d06d94,
0x51d43615260997d624e9559aa6b40e795f054c0f00127085bb3241051d436142662556699245159e,
0x65d21049716b9b23395848da03c59e87c1b03000281340300f08d3c5f1a0558100000f3443a489c3,
0x3392e05800068f865a308a6314d22a0316a56d94680451718114c0c000c52ec0c49c216edc336d94,
0x339214b9bd05c004b597584306c9746806b51cf160585678bd30c5d2846a1f9bb77e1f49930975bd,
0x680fa5859465d341758109a5473836685ec995117c93206c006346b51cf1605856785d285df4c132,
0x30005a95b65053605a01700c000a000c030000c2e0020a440400fc058c04ac1b634175857400800,
0x5000585746806b50d8504000068f865a310415b0500f000b8068f865a304d00c03c234f17c68156,
0x16cc4341d7484844a20000800725d44ac16001264c9bb70d114852235d4633c814ae3693da18d4ac,
0xc02030298a62a03c0b101003f010651976345d605844b5a03e82695189576314d01405a5242c0d,
0x31df438d226e8110e60c1ec728800d000bf31039569646bc7f1461f4449b03000036351ce3602c00,
0x7a8d30d8b576ccb0f5c3460100000f70c3d76c0d0d8b903400489183700f001d576d7693d5f0cd2b,
0x59163040116e9c30f5d576d7657c3331df44a4791ecec864e42d00d00122460cf31ccb2d411000b9,
0x605846f92d680fa8c0269518946e314641602d4e5400c034c04adce0d9db0f5c303c1102c005740d,
0x451af5395055dae6c0c430a010642055033821f601c0700078400fc6417b07c4b20d9465d8d1741d,
0x55cd0540fb3fc4901c00479d601cb50310a41d5e3b20315c0a01c005404215d0f0655e80c0c00113,
0x71c669991e49c5a70d914617134002001905ec1f4666604c15201c901d27169bb70d91049ae46057,
0x18411000b0696a56c4e652293e1966822a17147605856a9a650d2423145679a12f66987c4c03807,
0x1e1e0151983007001b285c12028001361e465508320302433881f41f007000015956c5c97801002,
0x3000979c90c80b000c434155189af0280071c665c666978d01d118189ba6f52f062680288331c4d,
0x7280b440050000c4600d83e08024058801e061c401400134a431e1b4bc0d001ba6f60c0600901620,
0x18411006556c4e652293f9a868e2a23131679a49a434605b3039d601d905ec1f466662008302805,
0x20032e25f0a403000015956c5c978010029193306805020401955b6505568c53605316783401400,
0x5655b1725e00400a460140301841100783f9006417b07c5200400005655b1725e00400a464cc05,
0x0
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 787 73 0x368000000000beff000000000005b6000000000000000000000000000000400000000000800000000800000000000040000000000800000000880000002800200000000000000000000000000000000000000098800800080800000000800000000000000088800800000000010000000011000000130111040101902004700000000000000000000000000000000000000100000000001000000000010011000000000000000100000a01002002010002000000002000000000002000000000080000000400600004000200000640044644004006000400006000000440464000044001920042000c88080000000000080800000d952654000000008808200000000002020024a220010010430003034cb1020000001800011934c8000000000038300000336acda806501da03b407781000040043333b33b3810410410cccece0410410410ccccccece00000000191191888088814410410412412410411033333377004440044924808a00800924900020924001999dd999dd980000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000800800000000000104140144114105005a000110101330233000180201110003223333023002333222232082100002120980000131000023318121033301213831302080312020221101000139a98006f7fdfe6fedf3bc7c0f
      ((0, Nat.shiftLeft 1 130) :: F_1) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 131 (fun hT_131_0 => (split_var 126 (fun hT_126_0 => checkRef_sound leaf_0_ok a hT_126_0) (fun hF_126_1 => checkRef_sound leaf_1_ok a hF_126_1) hT_131_0)) (fun hF_131_2 => (split_var 133 (fun hT_133_2 => checkRef_sound leaf_2_ok a hT_133_2) (fun hF_133_3 => checkRef_sound leaf_3_ok a hF_133_3) hF_131_2)) hF)

private theorem refute_cube_1 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_1, validCl a cl) : False :=
  (split_var 130 (fun hT_130_4 => checkRef_sound leaf_4_ok a hT_130_4) (fun hF_130_5 => checkRef_sound leaf_5_ok a hF_130_5) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_1 a) hF
  cases hc
