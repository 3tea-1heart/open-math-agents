import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H3`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 13, 26, 37, 81), [(123, false), (126, true), (128, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x3e6900028243e82001579601d77d3d064d496535a3c00211a2705c45813b3e55aa09df4f53e3528e,
0x8ad4a645b4675a07e691001f786d9154a139f4759fccda068255e58075df95d3d10070704d40e072,
0x2f81b8c86698e630019d681f9a48005f17373d014513a5ed83308c5735375bd7870dc58016da4168,
0x9f6639fe82a06630003d4ddcb294116e08da4c00645fc64e926d14a294b4235a56e1474f5dd77c11,
0x1d8b23348698d741d1b38281172d549f67fa0682565df4f4b42e54a20d8a7b294001056d14a86554,
0xa5400a52000f5374e1cb294b46e88d4d25b1bc15704b2334250dc867851157a94002938ad91a49ef,
0x64663334761bdef98c007ba005d1374e0a52d1ba234424d15e7d25b64c6f850b2161bf70806095e1,
0xa52d08d109b84d19d045cb96db451e638acb64e0141bdc164dba2c8257c15e161bf7840698c00,
0x2fa63001378ad91529fc7f5ef6f0762c8cd161bf7095f00cf894850a580098d378ad9152a926d263,
0x5ed7273d7074d004513a5e5c3716943f69598d746cdb58299d04696294b4235bc8c9474c5f21dc7b,
0x7fdf3061b86459d84db41d4b1108fc0e9bf70806095e15761b5a0c4534e58cc808cc00344a92bd8d,
0x2dc4288df464e63002217cd9198c0061d65a46635b5ee5d176735014517b2a0ae4dd8a5e1c371600,
0xa58002b4d062e950017a60e2545173610d0a50007357a6e4a77414a534c2a440098d373093a96934,
0x29870a4e0941f78e9900026091e39341fa6000628636fe6c0982478e4d07e97001a862dc92a86a,
0x4fdde7807a288004991826098001862889a940a200289a28fa4409324c0054a7fa06825115795a9a,
0x3f9c093da34fdde7807a1e8006fdc2190569fcb2a0682511dd9595824cf33dc986189a288fe701a3,
0xd553a1a87a5caa1a9e8a666c28858090b2159c1016461727fa0682511dd9595824cf33dc986189a,
0x1e937802217fd4a644186d1fa6807a000c24e9cc969342dc426948872e237fc3d64d383f5f06e95e,
0x644185a1b47e9a026000a51058447a5d4a8345375ce001e800401145f0d12a4af5c17970dc5a5568,
0x5c25a391a04d07d1e6329b0c0061ff0f4fd0d45514a4d1e80060e115d4a82b93762a00885ff2b54a,
0x3e4700007a261004517c5d9b36d6115e9846e4a72b6255298a5ddc52a0c2374e26793a1fd4d731cb,
0x70dc5415f71a991948a484c1d77c75064b1336596a934745529f67fa068255e5710070704d40e072,
0x6357b5c9148957c5b4afa5470002911e96c5b4a82b8d14dd8a5bd7c5cdcf2a8ad405144e97a5a178,
0x1a5cc6fc1115e173f08f260006e4a72b54a628c2511db774674f4bc1e8009f67f1c800601828cc70,
0x9119e14cfc268005114d76ddd19d3d2fc7c732170449a000c22a14476ddd5d5b36d49d19d3d2fc7c,
0x7c193268005b4985049a2b8d15e1c35cd528209a001756cdb56ed4a2922d6909a3157870d52181d1,
0x4f51800178549c3440007350526a115d4a82b9416297870caa5486027e082c4649144b13a0f06223,
0x27d752a0b1504601924512c4e83c1888df064c4e000c5511db774674f4bc4980055110314bc511dd,
0x275d169d983f1a523da12c6161d53f00144275db274001398759601138001e8aa5a2085c5cd41611,
0x1c9184998a5e1c37144e5b53f1e968821715cc9a2bd8c1380061d655aca886dcd4154118168910c4,
0x18171910c46609d744980016d2616b3414118171911d4660700017d9ea839f2851c0f13d6805ed83,
0x70dc53fcf423d80604fc44d7c1c09861c7a2a9711a89f75252075df4f4bf1919b6fc70000a889941,
0x17c627b04e000a8345375b6007fc18260009d2751e8f13d57b4998a1c070001809dc7a0018346178,
0x674fb459bc654985c88d141cf294b1949414dc8a029bf8022b0996d045cb65de32a4af20a44089c3,
0x1400013a719ea739f0709f472a0281601821ea823c0f49d9465e9836c1b94011e61d746cdb55f184,
0x54e3426800a1a87228003ccf7438961e8009c57d1c0009ea833c8f69f2859f686a1e883ccf743896,
0x628ad61d65269c35e4af3858843800430f4610d00009a70e515e5572be0a5d89d00152829762bd8c,
0x279563557d0001d085df91246118c31a07d278d581d56618001ed77714b01dd7d001875b22551800,
0x6e01172da08c9317c97d5d8afa557d001b58b8245f50527c5f2c193619c55e4c61207d76ddd81c68,
0x438b9518ab5502f1adc171e525f565829762bd538d23c64146000ad6e62529d47528a50c042235bf,
0xc0856fd766cdb5175da7702692c687842b72cbd024804f9ed274006357b400f56017273dd34e8d0,
0x23db45289d594aa1a89f71cb1549a57454d4ea282740026a1b275c371d543e1791a8b1574af318bb,
0x370f884c4614e44274002b4aa5a09f8d4b154d55190bd92d5127c00400f5601375bcd04397a5a105,
0x27c002a0ae6289d60d105e18570dc5434d1181804dd766ccd07350527d656219d86dee6d1684fd4a,
0x680e48c87d0623a81d93528002be954fc005e968845762bd538d637640f80018361575435805b211,
0x315b42a4af51d4d54cb38ddba52c8f0010e895b929cc55353a7313f5d9896cdb5844e21fdcb61153,
0x5189d61c9f400f56016c3429123dc35e4af5d989844e25e90e138005297a3e105845545488f5d8bc,
0x19c683a08f001542fd34542541c000004026b1ad6ca8ba328d138709ea83140f23da855f07aa208a,
0x23c005ed783889d0027d9f88fa010d23c005b2115b936801ff5c8e25e100678421c1d14e9cc9547d,
0x895363e000611818449f000f2a207a1e80070d795dcc623c8a274f55b2114da005c8ee604f2a207a,
0x109d14e9cc968784d0bf51800401126792e761d14e87f72df6681318c90e0016d27cee5ecf55ca00,
0x610ee23c005b936801ff5c8183b98b610c638952439787154645e4267c8072dc86814e7410e0019e,
0x13e10061f088d9313c0073e004e9373090e000ad6e4a74fd76625b36d48f3e0504356c43a2584572,
0x1088872c767c03d8f8fda68355815e70a6ca6146000f21e88a185538ddba62d422a8a02c8659144c,
0x62caa1a94652e966e953518006d1b66914700221291374e193309ba4e9cc54e5a725346acb72c9a5,
0x600006e9387fdef06076840b210d7d00154548c52f13a4d25a534009f67e54e818d6825492652800,
0x4e944731dd9593d560f9579804dc352dda510a6c88e9964df0600007fdef10876150b73314118a44,
0x70806095e15f40053472a06826018330937505ff7bc762c8cc10c623f644151800013aa6983000c5,
0x221cb7c03d3f55e0d6999b0a260c588f8b21d84f001915f580879377fdef060762c8433f55e0edbf,
0x5a1755d9002a4af5e5c37144f6097051d4652a862297d884a44dd3864cc26e93a7325a4d0b769442,
0x51a529615843d3d7685e5298b604aa4146a43c00331271a94a00019075df51800439713d21173505,
0x2bd7970d0f1ea092295313c006090f43c006ee114d93935d4a000a92bd385e570715ba9665b54c6f,
0x661800017160608495685f4008449f5c5258216843c005b04f5ed7273d128013a5a1372d13452976,
0x1f064731bf045cb098577c8fc445312155e16217785e7691a0061388a44f000c2745411819e910fc,
0x5ed855d5b36d50d6ee801ca7e499105e1c343d6d2a4af5f4f473568822356014476ddd19c5c4f4bf,
0x4397143c0023d82345765b6114397123c003d6806157870c72345525d96d43c8f0008f5e84f3c4f5,
0x70d795e1008f5120ac705a0308264b555512f57d00152745a145d9f75553554bd559517697d00211,
0x6cd0f5f5713d1055a18654a3554d552f556545da5f40070dc75e06a8f4cb55186001cf0453a72d7d,
0x2b97a23cf21407a2297d3d50d6148f0016f5f58c614af449765a23d5356161a09415715f40034576,
0x550ab2c55270c306fc26089e3634005e9684498a001555f4bd55951769870017954dc35f40033ca8,
0x29d3f5d9b36d59f3f5966363d6123c4e53674200045cb682324588d4b8a57be040ac5411a440ac00,
0x1d8b26ad8d5f5c94ed3535190001ba7493b634006e4a74fcf85d8f8000f21407a22987825d5629b9,
0x449905d96d801375282b000a92bce95e5707158b604aa7350551c6a94946965342d1377dd2e29213,
0x3015624cf33dd1a2547900212419549d0ab6195213c009f04f23d7b400f55c9cf4e82b608f85e98a,
0x1e553555872f5c63e551571960da5393546086587880e1e400a188a49c6a949c95199f974fd1f479,
0x408b132d4155c4b9307987db11d99f3f5bd0d999232499352d671a5214c098052026597b57013c00,
0x6d5bb845ee27d7173d66801394d8b3290c78b5334dd2f7f93213d7b614ae396261cdc37153b44075,
0x7715016a2c7a1381cc002a8ec62c790006a19a522cd464f25947d331cc005113d77452001765b5b3,
0x1cc7c8113e00047e7927c004f0b350c6676c8f001cf045f21f0782dc5240a741e46a9481d77c73,
0x5ecd15d5666cdb56edee7f61c4bd2e5f4c28b5321d8735c5053e07c1e0b71e45247c8f775df06c73,
0x4b8a41e4b39654694a581a86d175dc560cc92cf9581c101c0572c73001ae51d27001394ccb31e400,
0x175dc3324b1d86f7bd2f31d66871583e43870407015cb51c001cd2041971605cf9d0e94e5667f61c,
0x4e9905996c7d547000736152041971605cf9d13951d2e4d9f71cc00290792ce5996d4694a581a86d,
0x4906e0017a5a04f2a4af5e570715271cd8251d715c9cd345665b1fd846634b975490a46904f001cf,
0x5a5fe4c5d01ba257dd3613c005c906849542c4ab549c371d771b9bf84426089367fc187e9e168085,
0x50644085c17881403a579601d1cc004e536742046a0730004f2b5b929d3f4b9765b5b57b96633d7b,
0x625664b9766ccee7e1ee67d8b6116c045cb3f4e265873735054823b6a17870dc5440dd8105f40957,
0x121dd3013e6c59f3f4541564815400481286154a0014b6a1b151c0073e09755695a0cf2b5b929d3f,
0x5d9b36d61154448155db1a186000eb3a5766cdb5845511205576c68618007301172e17681510007d,
0x6313167cc68a2100441885e071f5900012e7f5fe87d664c93151d4a5c8ae2a1377bc466198c2bcc6,
0x5e1c51d85573217045a3001724dce58a01185c48155db1a1a3001856252031d724dd2f530ae7f9b1,
0x6d6118b446641a35996c7f5204bd7b30932880f81205576c686400031d2f7f9324c5a34817b2b8e5,
0x8718c598ae618006418987cc74bd90001a7640dd87d2f69c00870d1599a70017b5c92068c005d9b3,
0x275c52c075280e83e1514c49d0007d121db3a0661f0e33a0005e9685c5cd618a46919368da7640af,
0x13065914650019f664fd3a0004a0ee5c8a0001a373505844cf625665b1287f1f84814762d9330cdd,
0x9d6117770ca06158933d695c9fe87d064c6749d4e417e7827d40910e86c54576ddd1a13e2f4c0,
0x9d1d01b9473909d54448155db1a0a00017770dc517c761d244155cc2c0cb085c1045a45502f9049d,
0x1394c5f669c005ed697f5fe599317406e51d5139048155db1a19000185624cf5a5727f9064c931,
0x618ad29d3f4b9766cdb5195367be04118a069dd051ce43b97b5a572641067f5fe9d1664c86e27465,
0x18e786509f8554012a4512800896004d8650002b9c67213cf21e88a61c651cc4f001b949d7a1b800,
0x27400599697f0ee64d4e74073001b36e175061147fe72599697f0ee3758b4dce241952182749d5ce,
0x33d7b5c8f541a715a52e7f9314c9d027636739814d8e47fe22061b87e880681a1904a000154548ab,
0x1cc00599fd7cd694d8ee62cc61cdb87e4180f6231284a0019f201cb7207353a2374018682321cc00,
0x4b84a001145ed756cdb53b99f62dc83194b4ed4e7308072cdd740e31f1a01e0bf8c852060f17fd37,
0x74dd069ca000073689ca6bdc454c73000a6869a6729c454c730013f13d013d96d194a0624739c44a,
0x5a4a04d9d38ed932c0747c5f80f5a05d4a64188e6e27454954044bc8c95077066280007bc742c193,
0xa00a09f0f53c4725ed756cdb549918601d45105276d9e19cfc2fc576fc64280009c6725992e7f5fc,
0x5ed8f450e99c56962d814b9fe7ddd34c4dd045b8238a64e1a87284a001cb0f5a029a32238dd0016c,
0x2b12074d057de774de753251e4e1a8555af280005e8ad29d7770dc51297c404f65cdcf1956d280cf,
0x711f46144309419124565c5300d219819e6180072df904527000cf5ed8f4b1149c58b606725a52e,
0x4e5d064da033a32239900012074d058ed756d593680b0189868c88e2c8ce26d90000664c5db3e143,
0x7bc8e640a66a8004e5204163b5d5b5189f861986001b36e1752392060539339d064cce0001164181,
0x5ed756cd2e4c63b045cb7f9b6599fc6a9b90027c3c472461b6001cd741396ac0064da02c18637632,
0x455172cdd680ff8c92e239f77bca6641fc59a7c3d4f11c9756d544149db1f0bf19d9000139480f4,
0x6e4ce045cb375a03fd2e7ddaa3d57b38d9028000599697f1aa6a8006cd753d6715992e339fc33800,
0x736115105276d5119c7c2fcdd0017c3d973a02086d8ce000ad29d3f5f1013d97373c652816ca01ab,
0x5457c0acdd000f645182544005ed7543d0f000f53c57b5d5b53384f3da801c9b649a085e1c35c580,
0x19cbf1f1cc3e0114c6176a8009c4f444d7c0ad90000f644d8144c004b9687f5fe599319f0dd5b10f,
0x631b90027c3c5b61ca08499715e1c3735aa8d96d2bcd1631aa001756cdb5844dd600a45105276da4,
0x77800729bb0754677e6d4f53e4d4f99aa65581c1709a10159a48644661c00025c9ad456ec002bcd1,
0x5dc18bccb7fc0f18a447b400394c6631e00003d30e1f7017054e56a188a711453e4933ccf746895,
0x7bdde03cb091062840001d42132e4418a08001b806017705ff7900f0124405c0072df17e8801d418,
0x5d9f840a4885de77800841c101440052447bdff14d971d443484cb301a11a9359c1af54e1000208,
0x6e5c84000691a0291ed001cc73e5a5c5058d89d4094155e5606e57779a429223680187e9de001ed,
0x7793b0fdcb7b617849a269a1f2e21e3e556561df841de0015e659e278c2587800711af54e120001d,
0x8e800732170fe37001df95d56038f9789968d400801ff0623300025085e37bc0e03e57880005c18c,
0x2007be336e1711d59f41636884cb7289d1893b4094155e44841bb77c5365d464f5219b5a14d665,
0x8823505c00729bb4edcf519719b6364d53e274f99a902581c15053d0164470265291a166197485c0,
0x21077dc067da62e1563e55c6581773c36936207063505017001718d89d4094105e5704de401644,
0xfc8c85e1077d563e55c65836936207063505017001de7b4178dc17002268d9718d8002755740a3d,
0x4edcc73e1077d71735de7b63a7003d87c17001ca848360019f689a66e21f2e23305dcd5c53673ca4,
0x5041772df17e8800fdcf1d4185c4b188dcd41593231f08be08705c201d9a15e5f485a505c0005c36,
0x7681994e624d5de001cf9597147d3c50cb3700002a0ae4bd7870dc57f9314c9b95b5e08d89d8f502,
0x1fdc076a40541c00003d68a38849507693c2cd439701994e624d63a001cf9601172c3d68a2c84950,
0x7063a001cb0447f73d717351f69240541da7708f01dc12a96062ccc77800779717351f6923a72c11,
0x54c17001de0f63a2c8438a950769dc904661a88f2cd1f5c53394a53065de000aa3318b9040021160,
0x17b6aa7205d75599b36d5fd7b8dd4bd6d290c22a4af82d325c0f81f0b7149029d1de3e558945c0,
0x849a167db84908c6a8002bcc65b5890fd3b72e007213667db8290c723124685ce2755471ccb1a8dd,
0x79df2f22a0655094c1e0016d6260031d36778004bdfd7dd660f5362b8ab2a4c3291541adc74edce,
0x78117ec8c49091679c473a69550332f2525255076a620641e001b87908c10009490b29482f10ca3,
0x5c004b9367dc40000a431d667d4116e22f2302f001aa778a90f482689f78012e2907931cd796d32,
0x3d506482729d171605cf4b139375706301e72c16100a40bd2f7f5fa5988c2b8ab8bd242355404624,
0x6053669ce48cdb8740807b63205c0033d893b981482115d4a30017b68cf54d9698cdfa078005a017,
0x378d317e4465c1e9806a174b092c6328c00685984841e0004f404f6a001729d3f4b96d194a368c1e,
0x3765d8dd4637a5217c631764b37800840dd9364408dc1014dd0022070635050dd0013b3acb563149,
0x558f92c0001a86298244079975900064e1d378eb8de1077d563e596570dd378005916334cf96595c,
0x705c288cb132c09669a418a609119869521194000f5ed28c36698a62e1642c0cb64cde565df8761e,
0x196005a18e4d9fe481cd416114c57b5d626338ae2a1324417870dc540a3d504b072df17e8161d608,
0x7158c2b0ca17cb09119722c3d7b4a6079a675036440a3194007c5fa821c122c8b001405051f2c000,
0x28c00558f96595c3748b0012e1956d28168638407f5fe7dd20735054c57b339664c8ae2a0e95e1c3,
0x22e0c874752c59498009705e408404910dd000f541a7259a742ba36549c75506a32cca0017b63d2c,
0x1fd7f9f74c43d360c84ed6d328ce598ae2a2365e11070dc50d9028f5a667db8504b823237841df,
0x82c113e1fb1f08e2dcb2149558e902710f9541da4ed3e144ba5c15896164001f5328ce5992f2a0de,
0x3324b5b884012697919e045247ec8c0640071c6a174aa9516e63c003392f31cc28b1665d5b36d532,
0x374de5b4c80f5a2590f5419209c92f9d1391e4c730a2c2cd325518f548bc541da94c199486a1b4aa,
0x8bd7870d4c044368d9a967d52981b72c902025c1581633e417000f50bd2f7f5fa3288c0462f32000,
0x640005d7c404f65cdcf194a729168638a3065cb0fcc83382f4bdfd7f9fa599314c88e230ae360eb,
0x281686382f2a57273e937dd2e4bcc7194005f04f13c005457c0ac2b0016c5b4ae6e42f0017c5ccf6,
0x1725a5cf896007d58e4dd6631ca54b88d6e1fa0f4a930e1f67d3b7218b54dc72a86a230005b16d,
0x67d68885ff7f9fa10c424c532684b1744837055f42557565df9453d34ca052d482e0c3001c8848a0,
0xad2c9c981735059de7547890490652310e064c359a635bd703882b000a82b8d1260cf6e1374bd6f,
0x96935300b8211c126e08501411352a134003f20f5743a6fdc2018257848c0017543e113b98119400,
0x194a82b8d1260cf6e1375bd7870dc567d685c6217fc364152e10dfe7bdfa1d4b132c42231323953b,
0x5a17870dc57f52f9f2900ac001b84a6401713d013d9820ad7b135734396c5b4cf3a58e05c000bd0e,
0x2c4cd129d18d1a1554fc9099b6fc8e190a61ca8ea044a0014da3c72a0a81128005e98e3d1cd4b165,
0x45597684817454d1ca76a068250557912581885f0141d77cbb7b13c128005959149defa48731d53b,
0x78d4602e5913c006d60b15dbf70955018030951c949e11444d0027c128f49ccf05d1b30459d72cfb,
0x595fd49dfc7bc7364c754ecb1335947454da3d0914d5d1357413c3a15e140e8006fdc29380309652,
0x1297482c4d002749d465001056d12c9d51e12a1a52da26bc4d0015554cac128005e1c37144a9c52f,
0x4bd657f5277f29264c654784d70dc700c6c6fcac2c84323886205b5851740ac0008826784810004d,
0x6452f2c8db555688703a0017c065cf404f64393a6096c5b56b308c59dd375bc2b8add30e9149c672,
0xe800452719c9667b9744b1819ddcd41465478904903a4dc3d72cc22213a2de5a4d03a001ff7cc43,
0x5d53a73cee7b97a5c5653d04d000a92bd79404f66082f5c0d10e9785d5ee595664958162cf43817a,
0x6746a7f5b46452f1420a550ec1a1db77048174f82cd311a000439ee5c5653d08c001782b8c55b189,
0x244703f4420c1bf1622981d930c0003b97a4b1765e5b33188c5b16d5aca83c87a431cd4148a59568,
0x5ad2f341cd40030088005e97738470001fd7f20400dbf53022099c878d9f658fd088006452f1420a,
0xc00070dc70e98813468609893c8f61e8a82b9765e5b36d48a4dd6f61c70089659c512088007b822,
0x6148a4490061d7a5d1846cc913f516675d97407e72c30624a92bdba6646150a440c0002a09d685d8,
0xa0682135378cc686f1b06744d0014376ddd1993c2ec68000c24e852730b71f04d001823c8f61e850,
0x44d815c5756cc7a140e06748a9d152241d845d9e0c0005e974611b36d4c43d914606773c0659d872,
0x6759167c806d0a07ed3b4c6280bc005b1757b84d002719ce7c0c125620af3458b5b10e134f43fd12,
0x2b9b94dd6f6202f609853d84d000ee5e9687f52f9f21b5367d1402f261836e10e7b8e55c57673501,
0x7f1ef812765a0465323c385be7219f3a1bd9101817e29305934c5cd3e07b0bc002685023000134a8,
0x1e97622a0261c8c000a82b9b94dd6f6202f6098c3c8f61e9766cdb5229ee61d6b9dc8c9c92f195fd,
0x174597a0c0001ff8cdb81099d4909b001ba871385a1f33b8db605917349a001374bdf3260003c8f6,
0x72c8801dc1490250c9e530c000d55ea64c80019d4919e1fc4272e617d03d64cfd8503557a9930c00,
0x215cb8503d098fd57858784b2025c1158ca001687f591348c0770c36e0187d19464e61850c83f43d,
0x9ddcd4146526cc34e0980018162e77735051949b4e0c336ce0645a87f5fca49c964d2400dbf22042,
0x70456214005a1717f614644c89b18328a3e160762c8c800272260c24e9cc969342dc9a5f4ca3b971,
0x6948872c3d3f4355788526000605713b8a200193320ee36d8162da8850e0724a221426161e12c809,
0x72df40f4fd0d55e21442000ee36d88645a82bc3a269c57f292281705f4984925aa188a9f1342dc42,
0x2604210800621764b085000af0e89a7157012a5aa188a4d0b710a7230c65108009f1514004269488,
0x3f43b6fdc2018257855e6ea1c5a0ee30531538e58387f08800308b74e93496898001374e0c24e9cc,
0x439ee5d08c608a29ddcd414852a4af0e9c55c0427cdff8cc9b6e191676136d1242612f544762c843,
0xde5895c1d0ac005784f0ec588502f001ba51d8d4eda23920d4c4118382b0002b088305944d0bd6c,
0x949e35180b964300022b645fd7f2927bd275a5936d12454579714762c8cd20dc10842b0bcf944558,
0x9601d95c377041520dcb108001515e0c03b70a4e095e302c1f9643a0022964df0161bf70a4e1b425,
0x73505594425f1144bd697f442000a92bd700ad687f61c6452f84d5140179714762c8cd0e8f944558,
0x646130e8762c83a001014512c9c969195fd47991240d76d1244c48d6e1fb0444d001378016c5acf4,
0x8718d5a1698ad00645a82369249e436882f001583e43a8ad917f5fc7bd931d8540bcb20bc005a1fd,
0xbd381bdba3344a5606b3e51c578354f5df5643a6463e06a4707de378825068007f6195a43a0002f,
0x70415051cb0540078de20942f0016c5aca5326773d1cd415651357c2bd705e5c37165b9654694a58,
0x2d13406a00055149c569595f5054005f0a92bd385c179715ba96e5951a58560f9578350bc1f93410,
0x405149c6725a5657f5f54bd6c5ac1172ca5326770f4659d81a5e9d38ad9106800135cd068005d042,
0x9f100828b23349d1ca81a095977d3d2d0b920d41705570855f962574454604058976489241c07000,
0x611d3675918ad370f5382d0a53f52d6e9342355e96c6f051c12c825161bf784060e8007f5f85a476,
0x1c55c35006000b4294d74d08d4c65b7ed688ac3d4e06f051c13f5ba2c825578586fde1018060017a,
0x67591491b4019374bc2b84e7c829681d89d870b23347220dc1a042157e824455977d5e1613d0c24e,
0x5c17970dc5019ee596714942b604060016c5ac1172c2b5941c01806002713d1256102b0003a73505,
0x3f41c001885da3c7b96b06800608066216d055657b974214060027149415000156cdb50697c2a4af,
0x7165341125ad74611b389d9f4599d6c1d04e4060001a89ca92bdba5b17970d421849d9123466491,
0x188055655a01a068009c4153d585054000897b5c9cf4e8063c8f61e97c22987756095a58a40050,
0x70007560906a272a4af6e96b5e5c371542340615a2448f1d3665846a0fd415a269890858b21d81a,
0x815d2045cb839a2088006118b73505481a331185345756cdb5675b41a1315391f3e0e51487c1e0bf,
0x6a5b10c0004c86776cf81202b000a92bdba80a1c5e5c55ad680712852985531746ccf55a4c24c94f,
0x3187070dc5275ce650b1284bd0ace30c0dc1d03a6f9454f9dd0ac004c543774f84f07b2f83a0014c,
0x154273e046000c61c1c37149d73a2e694461d8557321804442001914b9b00c0002a0ae4bd8c7f1f8,
0x29430370c1118c61c0427153253cf86f8770e82200179631c32ac9d184a18b846910e86c5d2515db,
0x68229c4f5435850680059422621766cdb57b96b4a14a615895e8f541a72196749e09f0ad697f52f,
0x7cc300882b5ed7534422000f5481692882b00185530f536d69088009c50b05581054003c87a22987,
0x580ec1340073a6454848001327ec7e1fd2411800288ee7d568108005ed753442b001ba871385a200,
0xb27ad9c025c913c00679246742a1f9cb6c1ab4c65a7ed338ccd24e03d7a0fd1ac5e025dc70466,
0x6e233061387d1942dcd90a1bf015cb21d240cde81685b7704d0003d3f44f158767063e0155092c05,
0x9c9819d0425a5fd7d52f5c430304481349d296228f994695381d9f4490cd061b81ac2a7a0420004d,
0x7ed33048bc8cc097045e7703d08c663f64a5815c3544f000a52ada51ad247a02a134000acf548106,
0x5c5f51540036dd04d92e69c50001697f5f54bd710c0c11359e4919d0a87e72db06adcc7a1319686b,
0x7f1f37a19400dbf0f5e73f435578580ec2f854205524d2f15c03550771e119809704d55800d00168,
0x34004bda97e5c90f409704fd7ad600a800679246742a0b5ae741ab141cc73c7e72e5a4bd4c4cdfd,
0x4e1f4650a52dcd90a1bf015cb21d240cde81685b77005000ae3800d6e2334e02a36d360c1b06d292,
0x9c9819d055035697f5f54bc303040513d388cc2a4919e694a5014006747e6b9fb4c42a001b88cc18,
0x12e52dfd3b968088006da038e191034007b9745d8a92bd795c1c3714225f4426158c3d52041a64,
0x504609105414d11070003ba2b0701c000c2036384c8f81f0782dc524091f541da23d3c3b0bb62c3b,
0x391fc1dc7b11ddb650673983b001cd415206757b615b40adb508a131d83b071687f52f9f0f11c926,
0x549542f1507706609c3a3e1b01ed9d8a5bc0601c000ee6158c530f5418483152636d3253d1f0c0f8,
0xe8f86c07b676296f0180ec004e01c5e974611b50ed7b3d5069c9699d0657f6784bc3027cc18ae38,
0x4c9dc8615013c001ec4776cd916de8029bf79c261619b7a521654420022b8e152550bc541dc19827,
0x679a529461001541ade816ddb77047730593e0113493216a18295a5150002acbc67842730f804427,
0x195fd9e12f0c09f304541843a6c19d109bc108000e94376c660e80013c42731523e0118613210800,
0x41848499fc7e13247d941d8743e0b21f4e41ec4776ce619c4f0017b3d520418489c9695e9746d674,
0x3b1e7160763f6138583d18c003b98b311311a0f847c7c148b7150005e974611b53b8db6158c0c0f5,
0x7f59118cb3301da4f11f148b71f1cc85c1113c004c4f81f0782dcd91491f1a14376d8b18dbf16c66,
0x769dc7f53c4bd1f9f1b64f472498606024b19c642fc63000a83084f735054819d615756d5b415168,
0x39191615f83d4764c8b23e07d18c00735054819d615b434463645fd5a0ee3118b18c00304b35a0c0,
0x195fd7f1f83ba781d98c6a49f2c8e07244517c036fe451604c3e445000635e974611b5305d038cee,
0x5a0761d4f83b8b21f58b394681f11f2fc52114005e9843b84c000f548106122724bd7a5d1846d674,
0x4bcfd9f0351ca441806f000761d4b21f4e51f0522fc6f000456142b6d44c73505675916d1fd7e131,
0xacd16d5313e06f5a1fd4be7c3c5b61c9266007c1e0522fc6f000ee62ce01a11f5046f84e167e03d,
0x1146f5d04c6d585630f541848315264bd3247dfc3e1941dc471eddb3986707000735054819d615b4,
0x165dc054005f01aa0015594055b56b2a4af5e57070dc5071b35d1206142b01400071ba5f44213c63,
0x3b98b3806847c1a4be7c6d8726007c1e0522fc1a001fc7e1931d4b6055e6538e51f0522fc1a0005b
]

private def ch_0_1 : List Nat := [
0x1c4bdfd5a0ee3818b114009f0f11c92607000069687f52f9f0f16d872499801f078148bf06800,
0x5a0c14c41a3e01a0027c3c5b61c941600601494476c672fc4b192451300008991711fd6a1683b822,
0x408450002b345b36d41a068009c50b44c22001657ba0b5adcd4159d6d0455e1c37144a0884c4bdfd,
0x4bdee7f1f85acf87347c64c45711e6698b2270bc149021705a7701a001552c9ea10c758e4bc58452,
0x381ba4bd665ddc3715f812875798bc149021705a77045000225941a6314c314ae071ba4c9756cdb5,
0x132148f82fc7c18c004091f9d1100ea3b6c19d64dbc06239651d14c87c3e04f0018c530c52b81c,
0x18ce51bd942fd3d775df06dcc49d3b1cc1a001d1549191bc737992716e5f1bc004e13b7da5f09c6f,
0x311b413c450001a5e9746cdb5114d13b98162cc43817870dc5132719c92f599fc7e1ee82c751284f,
0x72dc101c540018c4404513d7a7359d646380f5cb9007f1140036c3013c007f5fc5a0543b9b062d9d,
0x700710013c7685a5405d71e3812938798700006850ddb62c67198ec554543e558945c01bc008e960,
0x4f5e9cd675916d0d91c0b31a1431bddb62c5b19871584918e2400f46f001e6524d5150f956251,
0x3919353c70798700014311db06d19d1f4001685c7707a0014376c67198e61c400555612ca3910c70,
0x34009c9323e07c2dc524091f9d0451bdfd7f1683818b3b87a1c07d76c67198e61ed9373445001d0,
0x631813b80d001657ba0b5ac459f0f16d81c1c852511db5e1c39f8b7171e6191bf4e057034fc7599e,
0x6512f761f964c3d372926d1368507c731f20fc1a000a92bd70068a8309756cdb5036710881c42d7a,
0x7f5752b8a84412f8041a000ee624ae2a18c5e11031a2653dca67db36e1748cc1808a24595f480532,
0x2e03f1e0b11f0450f1366d01a001cd64e3f8508b0615789845001cc7c83f0fc000697a089655a1ee,
0x1c9029f271511dd4c9657b9745d4ae2a1787152f505fd7f1f35a0ee630c653dca67da66e1f90f4dc,
0x502625e573e40e659e303800721bb4ed469966d4d464001cb7e480170000f4dc4d83c6d03c0001a,
0x1703d0f0dc73505a485f6d2444c5970fc1e74557841df4f46467da66e0b81148b83053085c170921,
0x7452f7f5fc7cc5c5a1940f43c68624371cd062929080e0007240a7c5052f7f5fc7cd683b8e3630e1,
0x7817870dc503a7108a7c3c5b65d1b31c9417448072c60911a1660fc03400595ee5d1750391089a01,
0x8c02e77150068008ce226e1507708009dfb06800308c57812f7cc5c0f00e0017b035885b41a308c5,
0x62455039697f4304bcc12d0a5068c6630ab551ce889a50f1cb492301f80e0001a0f1cb201b823524,
0x8cc3c078006d1244e59e9a01e000a52ad541adc773a22129a50f1388c04d068006216d7b9744b120,
0x79b88cc180f13872df40883f490870f8d99a19407800244337a03f0005a16ddc088000787e0a9cb,
0x5783578e4d02c080003d20a380edc371d5077177024667b03b001ee7d57468d71604304b0c16301a,
0x5ae784809f5e9746cdb50c0c10e9b0675bc0edcb045cc73e5a1ec4776c18958086fe2956026090f9,
0x10c748a4080005b09c9e7d9e64ec1e001cb49dcc2244776cb295854560f902c00308b45a5fd8701e,
0x6058b9e12027d746cc687ba0b7e1b0675936f00b6883d2081e76c477313b710a071d55024b27a9ec,
0x7f5fc7e0481d16964d942f8ee1c0e6165dc19c0b0000e2a4af5c0084bdfd7f1685a4c5780e3630ee,
0x2298ac18078007f5fc5a5947380e5ddc31200e000e07b15271c0903800740c13103062d7770dc5,
0x1ec4776db016c6619d9d399bc0383d4e1cb798071295570cb25dc867b0070001e0c1f6039272080e,
0x61337d0b60a1e702d2f2dca50880b001fd7e5691fcae02c005e9746cdb57ba0b5acf89e09f02c3a,
0x12f0c0c10b8870f9cf954d92d818128a0055f4699e70a40e001b44913624488305c44e5cf69a5a,
0x30569870460681a0019d6c1d01f82a72d690f45069d2f038008cc3c4e1cb6e80b039f91f99d7400b,
0x7f45c5a4c62b98c02c002a4af5c0074816b604554b18c02db8039b4069f30f1368c4070012f0c04f,
0x294dc5a40e7ed2422007001cb02d2f0c0a5304884907e0f82e7723054154274bc9558c5b8e102c00,
0xf48e298080000d3d5069c6729d065594084c8076216d7b974480851558902c3c7ce336e12f0c04f,
0x7693b558ba5c06f020000c04f3057b5a5067d6741956d5ae78481d38ac9f5d1b36d59d0e81172dbc,
0x7d4a83096d5ad32415205d5b36d60b044f872dfb1f08e2dca62c8526883d5563a4091f8b1c43e550,
0x541da7ba0b044f8675cb1f1b43987123c628ca4b23803298b294a3a144f902c004bc085e98e5a0a3,
0x8c83a02c00238a62c9a25563a710f94ed5a145df558ba5c1589600d00120440c52b8bc4c9756cdb5,
0x6c1b4675b87e48e0f4a6068004e5363040e0023b74e785519327c0b5d1b36d5ee82c11675cb035bc,
0x5e11070dc58fced408211d44b652449264c0b00415d3d475e40e063998d44d40d0016b7ba005d00e,
0x784d457535476660e01e0008e034a62ca0b6dc3d211c15d13b7ce2b7bd20681756d0a82b94b2c14c,
0x8e8f9088002a0ae2c17855dc3714731d61077d3b530b14f4cd65084706600942108c6c9124801144,
0x57d2117d9791025000845563a7051d57c24000c23157855dc3714731d61077d3b52d4c4f4d43b13e,
0x8adef07975619b582c2218c7c14878714b75e0b0380252b09c0901e0017020a69205bf709a100dc7,
0x901e00063511dd1e1c5091550c5bf2b0812182500286229c44ecb54f8f924cf33dd1a254240003d,
0x70c436984a8502477e4c5644b2c41e000118c9313e01e868a610da6850253157855dc37144a841df,
0x70dc512a1077c24094009d06502c0b001054801e1940b078004081e7ba005d43d2a0ae868a650578,
0x79746d5ee82df8046324c4f80943d8ac22715785dce0034001dc2218c7808800299a6094c55e157,
0x868a6129a60900b00036698b26dde7554220001e304b60541e0006217cbe3101507800035b8675bc,
0x64c0b419024640d72d277c4167ba005d175850a82b9415e1c3714752c59412e60930039141e08938,
0x9ba585c00d001f91719f2d436035dd77c1b0766e96170068000913e54d559ba6a8400d0001a8edd3,
0x9101a0001a0359f699b82e01e0754677e5d22c0d002529600904de4078000d93b2d40d775df06c1d,
0x7a6e9aa10040005c18ca3c1e0008e025c136a3f0844b9124c1882439c6c074006e009705e408404,
0x6326e9aa1000c000699f0d93b2d535041dd77d4406c1e9b8100013d4f8249986c051c10841092144,
0x360c1d4b16526000c1072df91701667cb50d9d764d9d6d00e416140744b8c64c914624f8241b0ec,
0x48175440ae00c006c1b464d9da49b83688e040005d5188980d00106409752a0ae899415e15770dc5,
0x6216d7ba005d0030f5387e59f6bdc4555c654dc303885631892b803001755e0ae0380000c1003a3b,
0x5ac0d899b36d59e6004c3f052511db2dc6966dbf00c0042e3b5a008002719c965021fd7f1685a40b,
0x9ac6b5b2a2e8ca344ea0e8505c06015013da8001c1973c039f0f13d4725edb6070ce7517870c08,
0x239327ec05000a83a52f595fd020005a9683b80700005045cb0f62c7dd2f018007d6265980500001,
0x70dc50286a92cec37c7617e2d84d6b014002a4a623806000055b4085d5666cdfd018114bca9298c2,
0x440060000555110314ae2f1325d5666cd501e9fe7b81172d2f13d6d7ed7a019300f5e65f0af7a179,
0x4c0067997c018005b5677d40b000082bc2b6cd665c1ee7f4114bd30648c2725327ec324b4619a5d4,
0x90406002801ca7e9d00502c085d5666cdb57b9fd4bc4f3097a4c8f81f0b71e8063a9914b9ae01400,
0x4e4794c8ea8b4b33e1306487c2dc5240a741e98f0197c799af1280b000af6c4a054d79715c91d86a,
0x7217d5e5c5724781d86a3b005001076be12555c60340002175599b36d5ee7f56b4bc4f1b8c25e92e,
0x59dfd7d52f13d6b2a0c25e86e5d5b36d5324b9391e4f83aa2d2cc7c4c1922dc5240a7463c0d5f1b1,
0x7146a1b5bf1e0ec79d9a1d85885a134883d0140059dfd4bc4f2a1715d5287b96d02c0073c054a00b,
0x599b36d5ee7f52f13cc25e9714c928735053e2805cd911f0729f8a92bcb73647a4c192691e672579,
0x6497970dc51e5b1019538f9c9551521a85d7692637e534f16e5192a9615802c005ec070140b02175,
0x1adda8f9584f1524a8bc1480600007021667f52f13d7a4812c5c4555adcf5f06e4e4a92bd2e2cd30,
0x17a4812c5e5c3714065956b7d4060006e3a4404e5661e4b37f6594bd306494635db1724069605d,
0x5b8aa01800595663a41400130649c4040002bd700193f595fd7d5306496b711205e5c35d1b31080e,
0x6d19d691b836418651f4064004a1205c1746cdee108170017a5c5200380073df5039285ad3f0186a,
0x3b0bb1da3e068614904121c2a72dff024127043d08c569292356c1a001b802433791240b41a001b0,
0xd0923581e00044250ef074003ccf72584946d2981962070005c048065397325a4ccb63485e77066,
0x7724b0b9cb01004000b72f194549ce07800a188aa21044211b2581d0001c078fe3e8990741c00039,
0x9295b4ad2307004001ce8f8611d9243b02a199dc0605e7d01e078006e018028090cdf4791240785e,
0xa1004079522f05e769dc5582719a5e3b0df5696e12257064614e533731249582a1f809049c108c56,
0x5d1ee010005f0af6c57d018000417c2bdb17257970dc51ac06038304fcc105d6b7b974069035601d,
0x5b5280180002d69051fd4bc042a4ea5f0a30c17a010004c1920127ea01280192c035c35e9772b56b,
0x63d5340dc9175da97956010005e8060c0a70180000402a344e00e7a9c57e5fd6901c07001747b96b,
0x9ed7f9c807015069d00459dfd4bc064812c5f1767b96b5b46e4b8a73a97173d30649d54e479720b3,
0x6e07f7ec06000057d4555c84f014005ad6c1b8c74b80500001009ac6b5b2a2e8ca344e00e7a9c57e,
0x9bd564295e0d55c0be4d080060010355a5e9bd3403400651a57d124061b86740b00193691f449018,
0x1b449131235b83e008001f57b9725d8083b8c20ad3a4c9cc018a4364b626cc07680b0357096934,
0x551d161e70280096e5951a585610a4715e4f5dd77c2f06c0c0219d6cdb807c090c9c19362b03c08,
0x8ad240c8060019d045b449131235fb02c006cdb85d80a0248d6fdc17912404dcb69230058b657e14,
0x644653aa7d4c1920417c725b172179714065b0a8294c75ed7273d3a2d0d74d0085bcab02db80288d,
0x5180b0013d559090dd5f99e2e1d80a0000100a8d138039ea715f97f59c14020007f52f0150573677,
0x5f16c2d1c96c5c8295345e5c50248d7052d0f5035600b5bcab029dd77c1b8615f565090240096658,
0x5fe7201c04021fd0192f0157a9dc3013ca7194ea5ed7273d746ce7d4c192479f574e2b4e99d045cb,
0xc04f29cc15c9cf5d1b37d5d367411025fb6f13100400004026b1ad6ca8ba328d138039ea715fa7b,
0x4026b1ad6ca8ba328d138039ea715fa7b5fe7201c04021fd0192f0157a
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 650 76 0xe00000000000bbc000000000017f8000000000037f0000000000000000000000080000080004006044000002026200000000000200000000206000002020431802e0000121900000000000000000000000000000000000000400000000000000000000000000000000400000006902624100830010400020010430c004320000020c40000c000000c0cc5ccd190181800c400c04d81010001199319807c000c205799600000000000000000000000000000000a0080000008000080000008800000000000000008800004300100000000000000000004518300c0081007074d00000000000040000000000440045242000000000000000206200800000140000565448000004055800100cb0000007f777535012cb2eb2cb777777707000020021866666466602cb2c100077f777370111191904b001048208c6b2c8a2b6fe7feff28888080965960845861803120025845845bbbbb3bbbbbb8000000000000000020000000000080000000000000000000000000000000000000000000000000b0c0000000000000000000000000280000020e301242c07670666070007f072000000000000000000004000044040000372771733300000000000644064066000400070d05008745050006e404803621160103010000fcd00753de17ff88003
      ((Nat.shiftLeft 1 124, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x7e80b801932e4fe530757c80083210799f1002dc501445054556cd156c00005f0bd0037c5f27a403,
0xbdd0ca19adba2eabe0002b59a2c22741d93bdc004fd0b36210001a5670f1425415159a89227719f8,
0x4d0ae2c4fbbe80075e53755bcbe2f8000f7465d3be40050545b9dd04655c719f87eaeb840b49a017,
0x2a8fb2c5342b4b0bdd3654d71b7d950f082a54321c6015340a7aeca85daebec0050545741c67eaf7,
0x31ef1536f213ef35094351d5d34ef8002278a024b9000b91715c400432866b6fc001d0719fa8424b,
0x2f8be9bcb7654bed565cedfb82e35c595b9192401063607f2cca8a553f4c933905aa2b9fd3edae,
0x6f2dd94dd7bedc67e24005efd001565cedfb82e35c595a7192418b32a13293186bec0089e9c0b69c,
0xc76454d8f4711400a02297bf80056d82be211076fd515d0719f87ea1005e40756689d8b4be000,
0x4a8007985e93f020013944da67b88d7f6096bb01002110764975d1476213b59adc000001c088ceff,
0x361182ccf9449d72d0aa935180018b92a412ab0174cf44a9af36213461122cf025e1ea451d725a49,
0x2c4ba4214d1cddf13ea9509b7651f5c080021064a592a000f23e1ca812064a973b8d716569c64900,
0x4007fa55dd4a8f92a0b3907028441d05e76c0800c090a9c8ae2c4ba4214d1cdb7aa702000d84ccae,
0x75c848007f924357801f24a4fae1e7620165daac7780aa5f00001ad6bcf4c0c005cee35c595a7192,
0x29988ade72000ae0c905a61b1182729c80072a0481b0262e4a90700c0e13a36692a0173e4f39f1e9,
0x7a9d85e2497981f93f020028d9a4177061185686508621ce2489d8b02a0190672818a73ccf640095,
0xc0e0481cfa4448c2408242e9b1f91dc12e35c59564a9c4600062d8892a4129f02b2c1d05e56c1000,
0x3c0176662489e4021d92756299c8007de0d7c58295255755bc6191871dbd7e1fac010d2e94d9c9af,
0x535ba1d908b14003b9ea32e136bf0381300c10003b8f412a00308370ce30c00005cee32bcb484571,
0x5e304749bc790b9902133f1c16acb688e2664c0a02c8780600b1572ab0626210aabc5fb31e875a73,
0x6ba5c2c4622ba24974873953d6be13a29d8bc800bc6f25740050d47574d334c003160f9c98f844af,
0x224e54213d6c5af97613a29d8c180072a0481af243b04c0d789a456c1400749bc901c1508d3bcd5d,
0x3040042307c1c00529427718d82308001b1652218f9e8c1c00749bc901c1508d318a2489ef321d5d,
0x5e1e932856126004c12895a690dcc1c0e0481c3303232c20628922721e2964a2cc1db5885e87714d,
0x821e87bd4d84ddc6bcfa886000dc338cb050004912978884006fa559418307f05434b1c190ec10d6,
0x434b1c15d2c18963c13f35b05000f160e55c170384e69a35e715978c1400812070f1173593f4a1a7,
0xc15ca81206bc8f1c0e139a68d79c565e306001d26f2f290096704f04fd4234cd6bce5c575aebc800,
0x846152bd78c1f0572a0481af29c8006fa5560ec5c1c00bc8f1c0de784ef20020c910af5cd8f854c1,
0xa00a93e9112160021e24784625d94233b05000b02b4fabc80051556b72ddb7d85b83063167283d8f,
0xc1c003c280178a93e9112160021e2478599094625da9652942658ce5fb06000c52ea0f535e7604d6,
0xbc934858b12b908c160c79e8107f063593f178780f1817970750a5d6c707001c3162b89c58a6ba09,
0x901c1508d3bcd5d6ba5c2c4ae18a2421ce54f53f6bcad25a8a85a5d76308000f13df0360c8095648,
0x5c5998922721d928a503c25c1901bc75703a0f080017d508d3392f3577090018f846152bee4c1dbc,
0xf13df0365880a0e95756122bcb4846444fe20074d677a564296113f0a002dcb7585b7ee0c22e3,
0x56d85c2b0b2be129a1d5c280084644074c595a0fc2cba5a1e42e50c859adc2c0042934160b95a30b,
0xba2ebbab0a003085055c70640c298f844afbdd09431966b48085a5ba55de6154c539e7830c5c2000,
0x2a680c3400314ba83d4d1cc4ea770b85abd6c80a806b304424ad30c001de79d815d8cec2c00b9d5c,
0x562b4022011445100087892bd0906279d4a1cc4ea769a15c18c2e8111e016c811ad30e0022947dd5,
0x70e40ae18862b0c8330dc38516ca1679e810630f5354a795b17d70c0007313a9ac3c00acd990929e,
0x890e5c380063e11856482bee4bdd934d0b12b908c31426c5947d5e57fc1f974783c13f35b0c001c1,
0x754d63a90a4d0aa66a2442087356293a80084a687570f000afbde124d1d794dd59a1c15096a5f462,
0x4250c659839570c5a70e3a8008464405f10000f13dd9660e55c3169c3a119124c05e40c3cb43c13f,
0xaf5570870640c3f0c0014234d7d18a24bcce557708001ca81206c2153c2adc614ea6f240c42f7,
0x7a8370d43ca0706178d60e1818b9e52de08a69942754ac140056d85c33109030fc44003c13f35b0e,
0x329a933ef7a063f10b0500185c1addc16dfc14005065bbdf06001bc3c6f29dd83202162160095705,
0x6514a1cdb7a6b1200142975b1974006b705571426c65da29d82c216c140070640c16dc5397b504c5,
0x9c5b7c500085a777a865a045ec2d81a64ce1d576c2c00189946c6988227177f13001e52dc5882271,
0xc50000d83780b16002d1b4826c5400a00a93e91121c95892bd091eaad181064ca11e018fc326369d,
0x8057611f1400314314ba83d8179f14002bdb2c876230dc5c008331253473c4f0b6cb14c54387722e,
0x821e553473339585b1991c298560000f317c50d66a680820a9794fa4454d7a887890ce6669f0c870,
0x41e7a6181665e9894510018813b0da745104051000c583d8179cbdaf6cb0298a8f96c000d66a680,
0x4218365a559207894dbc975c1c5b14560512ea0cc48510014d1cf135b20cc2db2c55dc8c851ae2cb,
0x9596c0018560a485600054d56c2adc614516098b92051000ea43531c38b17260625ae4bdcae64d09,
0x21d9241a3e000af5b27272c513a90d4c70e2c5c98120625ae42bb054216c0018b562dc5395c16dc1,
0xbea80001c77e1fa5b20e62d58b72de5ed5cc2adf706518f9483394d33d4e3a4e84296c0019989227,
0x7f01faf4003c8f8be4d870dc67eab86210321cd9890fb6659a52134338b1536057aebd0014572d19,
0x4360ab91a969da258cff57cac62992ae1034189257c005ed5cc299fbaedfba6bd5b1c154205959e5,
0x2bd7415051aeb57cf874d0c66a2489d9341088ba2ea57c00705d2958f13dc1f175fc74dc9819e5,
0x78232a8c0ec2c00bdd9a89d93410fe369a78f2bd0018b562dcb7941516e772d5f57c00731c551963,
0x815aac4c0084ec76ae26c2f0b0020c83cc5c48009218349d1b259ab9f70d0008722a008a4370cde9,
0x5e1e9c5c006a9f5814e66bab1c5000be50c49dbc9824005b0b79178329e9316508a43c81c876baca,
0x3d1bc90016c2f1300226ac47e6bacac6400220873d229791e95e318002cf9f1ab6be263d08779229,
0xc69782bca5908f025b19000459401f2ec4c90a56a8c3703a2ec68007e1fa2bf13c5f1485f1922318,
0x9f1ab8988722a29a6de9022ac8cc16c5e56294963c31a0031485f192208722a003d2291ede975de0,
0x7f12832cca5e31b002139d5ea1617833cc54a25032a75000f23e0587a1c374eb86211bc4f19c6400,
0x9405817928c70002bca57eb1b00319705d2438eec6caf295fac64009d5af3d1d3435aa35a08795e8,
0x161e870dd3ae188c4f1a9d400705d2438eec6e756bcf474d0d35b1c5e0cb7f2502ea750005b31656,
0x600c02207c2c847aa9bc370b000b67930bc640021c8c81eca6bb13001be95583c64fc9d4f23e0be,
0xc50003c8f8be4be161e870dd3922b8431836231449d1b85c9695b1340e297a5d7908af5e3197f233,
0xc69e52ea0867daa4a03c81f0384de75e28132b1a001fcc517879cbd84e33c0e070331a000cf32928,
0x1618d541d6b9a05ba70b001ce541469d70b748f13dd8374e559210d1631a2bf1b3c0961e2429d400,
0x3c096909d71e25560e6c6bf1a620a6abdab1f607411adc700046e296ae2621f1a002139b1d89b000,
0x815d67b10a370d63fd263c22132dea800968da13958370d71a8dd886dddcae29d8c810884002bf1b,
0x7a256822057d41f175c36c0416ba50422b102daca6e210010a3712632dfc940bac74005417a7e4cd,
0x3c8f87f5c3ae18846f1d540cd75a05884007a2056c0416ba073ec7e12e9bc74007062133d78c770b,
0x704f87f5c3ae188c79507a2056c1ae81cfb230db40e21000cd75a05c7800956531e31d001be95621,
0x161c36f17aae253c75e71018875c3a88229a6daf21dabac5046b71f002213c52949dbc25b1dc2e56,
0x884005417a335bd79c4081653c76137b03ac39afa6d0d6adc3412b86b588ac62921f20000f23e2f9,
0x8b834a76b803a75002755d6ebc718067e2160e55921bec7f2033c585e10a79f0e84f1d0f2076f303,
0xa1674059abab29b0231f001839571d0f1bc3df034448084e832229679c29a05768c00502a0127812,
0x11b439bc94f1f749c19d30b4293b371a939636c7c003c8f8c7f1f001465d5ce5d400badc3c2eb8,
0x5c4f06646789227ae88722a00649038a46126604819e975de09081f055fc5d6ebc7d839d6556fa21,
0x18c9d720002e55914673f1f002dc60d8592275002e55916400145b72dd616dfb82215cee32bf1b,
0x611d60e6087d69b6c1ae81dac2307d48120001cf4a58d161507e5d6822050e5ae81e9b2307d8a721,
0xb7ee0c840084615885c4c7edc616ddb7ee0b8b2049cf1259bc70246c765675c3ac854655dce33529,
0x6b5ab4c69b70c08bfc81806c7791765e9e16d85d7a29d8d938281916114a85db3c8800c7ee2b72dd,
0x1060564617c8c20abec215ec2002bab4db3c8c00425273c529220b419dbc90abac741418604c2e85,
0x371a9358e58d8f02d3220030ba15aba6c08ab324541e8106c28150d646c2001847583981724001e8,
0x46de975de0c89ce54325b0a5594dbe6f0f1c88003c90a7485943a44c6f25003226fa55b08f24293b,
0x4a800615998fa2489e5521d926fa293c5d76f253c94008360e6159989227c488722a006492040e29,
0x541ee33605ca00089a9b02f27001d794dbc3c5be955864aa429341d29e04a1b03c98002ae041fd2a,
0x3c9c1ca9be95654619bc754fca0dabc88003c52974b2a0018d13f28ca00029ca881b29001e616177,
0xc9c4f1e635ba5aeb9aad529b3c98005cf2260995c95f77c69c64900c990620a9577727ca64390728,
0x22b0b8488764a857a5abb0a9bae00805aacb080060995c96537ddd77c69c05d9292106634827f695,
0x672ddb7ee0b8d71c89cb424f1619bc719f87ea40c41c12c0f23e0fe70f268360ec4999c94af89227,
0x41c75b080056ec25154172d093c59a89227719fa2219341cb022e001d54c11644615f7835f122c00,
0x94e496f1d507648618fc9f1af6ad11c9c82c88005154172d093c59a89227719fa2204502e0064d4c,
0x6fa55951866f1d53f0ee3e5d820a13c9dabcac0092186424fc9f1be6bdab953276f1d520911c9800,
0x3c586719bc9564ecb1afac1ab411ad74e078403cc8800c9c82bfd06ac188ac0009f6137632c001cb,
0xb72e5bbd45bc1cb57d096a322001f77c6c2b719cb7582b7f2275f2607656704177e0f23e1c3cad09,
0x588a21e29a6de9022ac22c005154172d093c59a89227719fa221932c107c980062f2263d5884615,
0x84615c9adc672dd61621b7dcb424f149dc66f1f87e896c76402c1c13f8f23e30b70e7dae1ab89988,
0xc4322c760e62e4863c177ddf122c00611d67d6086b9b081e0b230ad4f722002eb22f228360ec498f,
0x61934430776b53e861d88600022d4655ee5b71ce672dd5d6df72ccd424f14a57d4fd86719bc7e240,
0x17981cae227ade89fa18001ae6c1ac4172b001c66f1f890253950780f2078618f05df77c72200248,
0x4fd8b90722464f76f5c9812069165395303200a91e0fa8603b7618fa6e16869f77c417074c67f24e,
0x75e53cbc007ddf17c4000282d8932e0018b63df77c41d959c105df83e1c6be72d0014655dce3357d,
0x7c5858fa4475caf84b30000f772604818802a6953e83280485a5b2e7c63e6662489c87649118a5d5,
0xb6247b21611581cc8008f999892272288764a968a50375c99936ba09f31001c66f1f87ea4094c17,
0x7260490e41c0c80a57317ddf1775e607727ca0f2429c164459a0e77541f97548573b2b91a96815d8,
0xcaf3381550684c7528ff6df340013f604b32e9fc9ac1fcd000675ec817330032db8d71657303df2f,
0x3ea4da56434188531a00761dd79a965db280b624288f242aa970683cd0e66a8dd8d8dd003347b622,
0xcd335465346f4ba54336001d37bda782335000f2429bd2e950cd000b8e865c5862b6f26572f64a48,
0x3ddc981206c0c80b9327cd98bb8e8637571bc9d76564dcbcdd00241920a9618fa859d894e4907dfc,
0x418d820b27a55dd1c17f92186bf10c811c95fc006344f7f57f73950529b16cd23ab5ebcae055fc00,
0x70eb85fd8b6224840106618d82090c4c91dc9dd36af224d216540c77613e37400b8d716569c64900,
0xb8d716563e6662489c8764a2975e536f1d5cbd11cc483374007ddf1375c66f25392e4075dc13c8f8,
0x94dbc754f745c3c81dad5fdc16f6ef9ea83bc18f8455f860003e2f95fc0072e18cca11854dd5618b,
0x62c9692618001af6b6074448ccc8006165586322b8d716662489c8764a298600062d8f92322001d7,
0x95a450741f7f1d56f648cd11754186cc8ba85934cd736002187ddd794dbc754f75fd17707329ea83,
0xb28004313274c3c81d346b45984d7a79f3800248ae1866210c4010674f2936180cdc003dd7f70657,
0x5e83c81ecab28006bdab411d36b6078403cce800319e784daf6ad07ce400165e82fa178cf2b02aca,
0xcd9bc95245704f23e1c3cdc177f24eac338ce73a84eca739a77bd507f6052fb2b81e33031ef00210,
0x77a136bdab411ad81207186ad0657a2e9fc8cc0c7bc005417a7397a001e7ce613475abb280062e41,
0x7bd858fb225c6e37bc007ddf17bee35cd716569c6490041882ca727a5643905dd79b283c90ab2976,
0x70f0381207ab421032968cc2b0ac00b8d735c595a71924011dca5ab90e83a19e6b2817a461800218,
0xca4a84010b620a6256b70ac006af0381d1d2318842ecbca702b280007656925c105dfc0edd83e213,
0x1a2a10d2a9a5c0a016ac8b857059089a4da0bd7eb54d8adc00450f920b278618b9064a0aeca84f02,
0xaddaf6ad11c9c82adc0084de75e978175e8ca4a7812064447f21200b908d055e064d7677a9508995,
0x42d2a0ac0084615ade866bf0381cfa4449020a18a6e180018b9064907c967f24f42f3424ab86211d,
0x37400b72dd60edfb80dd5d5ef6fa5595185619bc7ddf17542b75de98601d9264262ee35cd712d195,
0x32d0745956d0a375c67e1fa05e569018d7570f816767b8b44cdef000f75fdc9811c1c0e58a0dd5,
0x7ea184311d7260462080b2e95791de532ca0015b375c67ea18432fc811c9adc00668b08910722218,
0x7be11856b762eca3dd7f72604705ad95a5807dfccd0ba7950d815c374da6ae1886293a7bc00719f8,
0x4325b726046b6ca000f75fcdd72604819c1849adc19fa29683adc00cb6118555f57c007ddf1a7193,
0x8106521480a5b37001afadd0c4119a89d93c0800725ad812b700211addc67eaca66a1889d9386000,
0x7794c79dea832770773b001c67e1facdd0c859c9811e42014ca55dece00066a2489c8864d0441dc9,
0x61618c0b383dd7f375c9812067061220283a573b85a2066b37892277e8b3221932951faeca67bc00,
0x84b1b66b37892277e8b3aec8864d1f29218001a50aee5bbd45b9d4154146bc1cb65aebba5ef57d5b,
0x1ac9a532b3ae9de1c9c30802e7f10d794ba816d56a8b765222a694a6df3c0018fced5b3768385a20,
0xc0aebce2e93dd7f72604819c120295cf6166a19a89e188473c86000779e75333d0019a2b4fa21696,
0x75e53cfc00cf0f0cfa20755d794f3e001e77624207c5ba4b3e000961e242cf000b96e75055051996,
0x9dc85801e01d576d0400a0ee35c63ec6e12755d794f40002f22b5fa3e9c77be0ec4b3ea0f1b849d5,
0xa5d9b0414ab063208028b569a2774400026b05946d505d0c0065865a5b42001d77a6537551725b3c,
0xd1800a045ea45e5d167187cdcd1800cae056a744470b76529a529b7d140064988ae1c3d0e2c21e24,
0x468b5000b53acb24d4b200203a958e6380045f1d2583c1e1bd9dd50216001629b0d50ad18c52ea91,
0x529dcb0427a58b550d472c8d0721cd7451a3ac0080ea5660d0000b554565340b5000b2639c8735d1,
0x762536f5501610a4a0d63ac00c74960f0786f438bbe775422ebc0851610acd1f831cff9c5ac6c6f1,
0x2c800817444680079745340009c61f7acb5000b550d472c8d0721cd7451a2c800c9cc53ae9207e77,
0x8029b94c356f438bbd50bc058428d64a03c8b8b5caef1341f82ca960962421e29469eb770ff529b1,
0xcf27707c5ba48b2003162bcb2741c77e134c3a402c4ae259bd42307c14b2003463ae8107e77215d8,
0x3ac0051957b96dc739bdb7583c802b94e54b7e0e1e0cd4fcd0001c1cfe16d032283b1279f412cb3e,
0xae1f5625887956879dea830fa488c52a4afc494e90d8234000b718361655c8a0ec3b1d258786f65d,
0x46a183add034000b719c46800b955c3ac00341d071df87eaf2859342c4ae420ebb955c509c2651b1,
0xb9aef146f014400b96efb9d46508d3bc2e8bcd5d50c006791ab970a519d04d400adcd06959e83b12,
0x55ee6ba1350018f84615b90d04d543b7183c8185c8a0e1454655ee6ba0d0001d071df87e96a2bee8,
0x5340a805b11cc3296a98181470001d05e5654400b99bdba2455a817845c22c2b8625884754700146,
0x2b8ba7a9d842253925bd07d42a51b1570004d5d071df87e94750951846e42c1342c4ae2e86289108,
0x3400060e412a4fa51eb7571467bdbd94dd88599061a4851c00741c77e1fa54611856e42c134858b1,
0x2ea165a1e451c003c4f75fdc9818d0835f16958b51ee5519d071df87e8eb5461170ab8bc9896211d,
0x62e51570f23e06072a04818812a8fb19886a5965001472e568794ba4361772a046b95c0010c4d2b7,
0x614b197198003272e5ab5a0436398b0420e8cb1276de888843002569441f0ca028c01263800835f1,
0x2c4ae3ec43000b02b6f741d49626b810e0c662566381b10c006318b06410839278c0b43289653a78,
0x3a4e84299c0020e16caf2594ec39854365c72a046b998000f23e1ca812066b881c59fd65e9510d34,
0x7d4350de1e7954d771df8ca9d0ce046b50464db65259c0010d971ca811ae7200095a51661585897b,
0xb69d766000701e47499c6318b42529839982bd62615c82c4628922722089421386525d6c44a801d7,
0x198562de5897bb7caf34906578878919a7340083998c48af79d62615c82c462892272250817e5d,
0x892271f089421946c6087954d7fddc07e7ecd616c0e0481e2d036000cdd1001cd74d0d188e6891cd,
0x73400432166b59c001c77e1fa670f13dd8c70ab862588735d166134561625ece96600074d0d2c462,
0x6a9c885d8577d5e53599891e8830456a800735c8616de58adf2be0e8f9a65797b689d1000b12b8fb,
0x8029ba589b1b2b3ae94d708200b9fc789e488ad46ac2e002de5897bb7cac294e43cce4001d36890c,
0x7f1e42e59c3900063e11855983c8f85fdca812066b881b91fd65e95745fa6a8e4615c8188ae3ec86,
0x625886ba104890085de92d0d879567a35d559c00431c2ae1896211d660003e17f72a04702579581f,
0xa1dee6a8006782e7de0d7c58b391c77e1fa5461166045318b9890f73e862709af4290dae2b197dd3,
0x188ba2c62489d4d225921cd08a81406c5dd60a989065a181d1000452e6243dc627090a436b16ba17,
0x116246999ba1e03001c77e1fa6a99054509631aa002116a9094318c70ab86251d7450d4d1d36a800,
0x812adac4230848aa5a03001f7835f180dc76a9f8695093c4b96a8003c8f8391ca8118c6b9097f590,
0x398003a4e55567e000af75e12970004250c631c25620380c00b7ee087c0083b122bde7101559a99c,
0x390fb830987289b810861029626c006a0e62213f4f487554ac819ca3e10571dfa6c4b12d13ea245c,
0x795dc5349b000f83920c72a0479d9c39800845c818a2489c899f8e64250c80dfa631c271eb33c8f8,
0x26d904250c631c2399c77e1518324479d9c85a04ab5b272949435b818a2489c891f1058b5946c5f5,
0x705f87ea569005cc3d6784644545aa000b13a4af4fa0e6956700143508d3bcd5d59ee26aa1fb7985,
0x64a2c09026c8e7e000b13a53e12a000de2d818ae2b1379f80072833822327722d001094d18c399c7,
0x1c7705f87ea40c3caf83958630f1ca8b98318d1614d9f90d99dca819b9c5ae42b2323e506771d5,
0x9a840220bf804340ca97a1c006318d3f9fd128c68020c6b8351614d13c763ee386ea011ec08a5e87,
0x9026893231ede28e2d40015895a0e9d05cc6d07849af75e64a9400a1d58958e48320e170af3f907,
0x92d4890e92b8884f5aa002129add7bc4002b0a53e4f31e0d84fee00020e46dd764a128b0acb6800,
0x729c381206702b8b9189a1dfaa958c634fe7f44a170c68020c6ba421614dbc4ac294f975e2964a2c,
0x892012599a0913f5814967c527f6b46ce870018c62d1b9f800b8a1fb79856a9906a2119f8f23e17f,
0x25ad4001cf70eb862588a1ea553edc9d55846e87000b02b507a94003905c830fe41d22c82e5220bf,
0x7195d10e8700185562d4c82e5bbd4234dc8bc2f357707002dcb796653edf16ef78f95ec140083927,
0x72000b72e5bbd62508d3bc1d0719f8bcc43574430025607dfca1f07b72e5bbf05508d3bc09bbcdd0,
0x6227e10c0010d85722e5b75bcb7e46c75d775a17c4dae8a554621b1b3043002ef508d3722f0bcd5d,
0xc163a8dc0e062a3c1c0013db9a763203b05002b3ad024a1c00702876318b49e0eb50b410dc3ae189,
0x8013f8a435388873ec91a1db35684f6ea01a5c08c1c0049ed4c75d6c4e098a48f801e975de00d646,
0x94e4660ed4c1c000d03580b44001d70ea008a4351d887a5cfb022016eb41001cec1d8394f1d75c3a,
0x719f8a8c16d180062d8d83b127f4586bb45beadc61707c1c006267ed1400b75bcb7f075344fd0705,
0x6cc687a2b3c4c258a5037a4845e296719f802016ab347001b98c80ea75dfc4e2940de9212005e1e0,
0x6b6139f5eac6400c66c7bfdea9f5ab89a9b22b190034785dfd7a19f99cc55e18174347003465294d,
0x21c478068e178323c29715aff9f000c131907dfcd23179f1ad9f00095b19c64007f2502e74800319,
0x8de3413317001e931629c6a5021c4789a8e1787e2a8f08e63d0f43d0027c5e05b7a4c595a29c6a50,
0x616df9558260e0ec4b1c46e7c634587f5ae0f578c11bcc5f056e44fd064607dfc8c1e410ac70f400,
0x9d585562df46d09c4ad4c64b0719f89f70d898b6c688a21de9a6eac0227c001cb71145b7156b75be,
0x85e09c4f4623e008a63a7a5e003978a8dc67e0163980010dcf4d27c0027c10d09398e6002fab72dd,
0xbe953b727564d5846e7c003079f2fabaedcb767561558b7e4883b1249ed42bce695b47b99d6612e9,
0x701cf626564d01f2585b7f2a54fd4e5e19f39d58170b9831fd3ed2449d076b9b12fe01568749f000,
0x737440f57f39afa73d89d1534a967c83906562dc2b1629f0002be7c9f00055953742f74d2fa0027c,
0x22d856f98395717002157114522e75c4c0062f4583b12bac58542e5b9ae8bab07001ca81206b9316,
0x91903ab0177f0ab81028bfe33aea960a719001c471575c5c00c5d8fc4d8b83b12483130032156d45,
0x6f985b7e1f9558283b12c5e1563f215cee32bcb45c644864f066464892273141d0280b75dd521d92,
0x3c1991922489c1d0280b21d928a50375dd52ae0491abb05c20bfe33aea960a4640031375164b72dd,
0x611d67f5aeafa0921c8a1fa29a6de9022ff5e2acc10b60f40070eb80f43d00173b8caf2d2115c644,
0x5e1e484dab8988722aaca6c08d1c001585e3c3460004c0fa2ed04003c8f872a0481b16d11cd0f5c8,
0x771d6537490011b0f5c77e2c5943496f347900bbd19780f400c110e5e1e915b1a9a749001bc90346,
0x84cfe6bdad6ae2389aaf64c8a80172a6c3717f414b93b429263712600349af2cc204894b92e001e8,
0xf23e1ca70e0481ae4735c8611d67f6cc6b9b15512e001c7749f8902c570650d1978790cb13207,
0x9558260e0ec486463e11854af0f588ae12e71df8b1526c110e5e056901bdbbcc1bc03d001bc49926,
0x6bf03812073d0fa2404c800c20dc338c0900025fa35d5498000f04c940c100145b72dd6f985b7e1f,
0x4185f0f0b381952a91ca3480b43523910b14b80086679755260014484add53c9070240c3c9000126,
0x9bccb6bf00a3400749c095e40631bc6f4fcb7989615262d20e60a559bdab88e26abd93080a6582ae,
0xa90002b2067290d2c4e948e8d63257905c1ca5424c0628922721db154a8919c5cab8fa23523000ee,
0xc0ee42b25f648f9549d58662c0f026aba5f0010648d230026fa3604c0e8d0024498951c0e046328d,
0x20e60a55a928d63257905c1508d3bcd5d48e5f728a7434e918a2489c896492d5488748c0081206,
0xb1400912626bf0381207131fcc0151632a4002dcb7a5f00185b76e5bbd4fbc1232bcb4c424049923,
0x3b1133b000a56971808a8014a1dade00182926539041d1720c754aa3e840c04bf805cf0c942a5460,
0x5354a7a0ed1806685d13a59ae23408806c0149c3ae44a0018cb17129a8402a8fbb78710ca01534bf,
0x198002be5c55612241c73c8f872a0481b03b9344734ec3f0ee9bd8964c4a8018252712a38aa3ec76,
0x2a8fb199c373e8244c8dab820ad989479016c442529606e46d8c0660014234c6019af35748121a96,
0x42302180071d2e24066002a412a0e60a8d63241199c77e09048c4a000f23e1ca81206c0ee4c59cd,
0xbcdae574900026f6b5ab88e26abd9308149ab9b6131fc790b6b5b44a769ac9c0a8043204643ae407,
0x81206c588660a0ec48901618d70d4d7f6b96e5ae068918f4fb0f87680239034098c03d0014234e7b,
0x6418c4244a001cbc65cc0f5c48558f642e287e5f616ddb96ef53ef0129c095d8c3f189198f23e1ca,
0x7213470ea5ae1893b000199c67e2407930f671906a2112bcac2c0ad4d8860009b73daa1980085657,
0x63d9e846e4734434d10c74ced002e287e5f6148653dc6741f83b19042534631cd546443b400845cd,
0x4c5c2ae2b1621892234541e56172230010943216631c26be56ae05c625076a8003c8f872a04818ed,
0x1727b5620e2bc963c13fc39d539d0a4361e72a066bcaa4e27b001625ecaf59e0e428e89ec00811ca,
0x7909b9ef2aa92b862189a374546d625ee513a2b1001c270d31a900062189d151b5628d0018c95a51,
0x81af3c5b442b6f75769a524816b9b6272228ca2e7954d27e9565dff0300d806001d0764e09f0014f,
0x4e2b82ba06709ca4c43e0033765a220016057a3e3485b5395e0032a3f9892dab870aa44c54234dca,
0x27c0097d7bb7d5e27c007903e6aa232e4b08309f6304094622525601c870a569718088429072c589,
0x6ba172c4ae4e03e0018c95a5107c7027d0c51eb7a049f000b01ca22a749f5620e2585ba49af6d907,
0x818b12b8ad4e09f0018f67a11ac43e531687949f424b03f989ae1c2a9131508d372a0481af32b55d,
0x43147726b781206998860f800844af839586310927c9f0014f1995e000b03f989ae1c2a9131721ca,
0x2ccf951c004d10c51dc9819cd3b400641514258c218003b5c7749f89003eb8a1f97d85c3d5e27d90,
0xa9131508d3728d8812f35755c6ba845700051cba4290d841ca818b42ccf951c003c8f8841ca818b4,
0xa92b8624fe41c7022083a5ced0014234d65bcd5d59400b8a1f97f0f75547695293f98968eb8401c2,
0x3f9c7630e4594006798b9581f075fc660b957000719d07e24021a113b4b02e54c5a0725718b94565,
0xf9f7835f13b54f26dcfa91656401d426566303e002b862565425aa631e47e0e471d65000b9319f8,
0xb711a6f2dd9021f71ee23c8f872a04818ed8358fc8211425cdb90430f8006098b914ed002e5bbef0,
0x821f5941ca811ae0f20917800bbef010dd25b1aa000f23e1ca819cd721c3ae27c62043001c01283e,
0x6207daf27c0005e7934884daf6b5042d9abd1ebc6205e0018b562230020e49f1cc7578611d63145e
]

private def ch_1_1 : List Nat := [
0x2b90817800ab2a30201a0309ca1e508c80a04297270009f70d6dabca8c169f400d20b6032aca1000,
0x8ceac0585e001c3ae188398e6001c77e240705546c5b317aa52c27c8a5e9782845da7d27016b30b1,
0x6bb16b93448248c0f08f8005e734e6552be6c4881eecc9f2388a5031d8db7a5d77813d5de46300be,
0x8e0fb72a048187b898aeb9079399546c524762206bdad410e600129b5127c758475a087d5ca81206,
0x399c7c39f89024b4290d159c172a06550aa181083562921e2409696100835e1382c05e000f23e1fd,
0xf2844e1762b8aab326a0589c270006a9ce88e0ec48af1798394f1d75c3a800f04fc370d59d334e2,
0xae016ab2a30280e8b83c03250178005c97d6849cbbdc8bc308270007b0cd821f5825ca36e066c5b3,
0x2be5c2207b22887801925ce1294d1f40c370d5c6740b07e1e97818260d93903124a527271c13e1c3,
0x87e5cb8e3e5c49c00145b289c001a817945c99418885e002dc6f186b76df87c5eb8d718f99989227,
0x506b765b386a800b71bc60d8588daa839cec7534c38f873606728e60015b6149c469bc60edd94edf,
0x431aa6f183b7653b7e1fb8d718f9998922775c8764a292700084615179094309c6a91a3985e00145,
0x6daa8aa832880003ab11435380018475a087d5ca812066ba090f250032ac0a3232c4ae4e0e600109,
0x4a71005cb039aefbc1383e1ca81206c267c9a8aa4f4fb36ce60018d161fd535ae1da389f000a166a,
0x1bcb76df87ee35c63e6662489c8a21c881ee00649038a5e975e5360983c4927190b4719d07e240,
0x952df75c3c81d9c6b5d8a20e60005e63d5b614e6469a84250c6a85e0009c3994550622b0b26910e6,
0xb7e1f75ee35c595cc29c5cd9240106ca48292f2771cf23e33a84e887613800109431326a9bcb7653,
0x729c94c684002fc4ca070f27d00145506c26aa22431aa0001d3993851541b0a22398006f2dd94e54,
0x734b34cd33002845cf2990e4b79b3971d763c8f877b3a84e84001c6741f892cb91c17611e010ca06,
0x43531704ba726065c97dc59a18dda1001ca362065f53ec598d17637a4800ca64b71cf23e0d872a06,
0x855716569c6490041882c9e957767d61a48a11335cdc6740b07e24092d294887164daba201fa48f8,
0x798f23e1ca81206bff27cea13cb1d8ce5782a1063e53629088892bb094248a2a764a37000e6b8e11,
0x1a67b9f5825aea10007e24e71dc6799e73c978cd4e8605344f8c79f40061a48074177e24e71dc6,
0x28aa501fa2800cadb1552aa001ca74e064d0aeb90b173508704baa4a8aa501faa0006b9b155292,
0xc9e7d545e484615aa0f8435d2704ba2c53ea2b2b55062892270280b80600aa837414ff6e9a68d03e,
0x1cc0f85e7de0d7c5aab711a6f2dd60a53952df87dd76858b3b6418dd09431320f207670806b5d8,
0x2dc6f2239020ec49c6482370018cc82e5c7d4671a222c1cf94549a90701cab86250720c88a5da1,
0x631cf946a41c2b86250720c88a5e8a001a19f6dcb763787ee268400b971f518b073cfea9189ae27d,
0x9f54c519c62c07273e51a9070ae18941c832229720c00c86e2718b07e21f97cb9b76e55327d51872,
0x73e40a9334ae189622a581922724964c610a5000b71bc3b68a0028a62d5c20edc6f0ed20c00b971f,
0xb99501624eaa2aa3e10d2eaaa002106ba070f2aa001fd7d1e5aa0006798b9581f7f28ac7d43718b0,
0x1c8706269d4904e6295aaa2ee6c62766883002dc469bcb753560a40952e173e457198c5c129ba18d,
0xc7e8ab8b21aa88300083a52e2aaae5b9f1f9f543542e8718b07e18c73eea944b995aa4bb14c176b8,
0x1618d8325490e4eaa2943e10d2ea94001ae81207ab43c085b34fd4a38c4fa56940020d7c4837e9c6,
0xc8135901cf71aa44a570ae2e86268db98feb8950b869483b12162569d05c29578849e9aa80056182,
0x719f87e9cfbaa7d2c2a4bb18cae2566245d4918a815e53ca357a20c0162466960bba7d002dc6f2dd,
0xba89ebb1a16599aa607200160bb9a1001c020da89f5a17e9c6c7f218dc83002aab96e7c7d43542e8,
0xae1891c98660e481c800b96e7c7d4672604819cf704ad9590707c5c53072152008088502436ba230,
0x63d91956e2aa205822e16c1ae81d080f1ac8993f395f10020d7c483001908461520cf15fcf7631c2,
0xf207ac19ccadd88513e765f10032063e7d0013573dc14d25795a4507dfc6f5502e85d79483c8185,
0x46add60df1701bc915f10017f7c61fb7ee29f5f783532660832181dcda495195775dce6f4cd9524e,
0x832a8646b86258aa0681002a8816086baa8000ff491083020117036a054c6e0548023002681002dc,
0x3eeaa41d89ae2b924c720005c530541c200216e8baaec6859619699aa800706579581f175fc2e9e5,
0xc49f1002e8ba919000724250c631c27c6e5b9f1f5414672604819cf4d281465c0719fa95a51174a9,
0xb7e0eb8d716662489c8764a2975e536f5d5518f0cc9c1a0e18002e5b9d4551aeb4648b7be0d83a18,
0x21ea709824ae857001b1529b777050a6857ae4190422f15c0006811806b0002579581fa04007be1f,
0x434596460c91208b91eb795e87f2ff3fe95a06b015e619c5fe2a4328065c3e80c8f9d819616b25b2,
0xa0e7a2941f84a77755d894c57002b409824aeab1001e5aa2a8000af2284984ac9775e77797612400,
0x861564d5535a5c981206badc165919b995015dd370d341659183244aa1f87f2ffa0695ac2b16ca16,
0x32a95d09dd1c00b5dac97aac500287ae2b307a011a41152a9d14c4e4201e0010d4d1d3b00006158f,
0x310198cc1e0034407ac579aff06695c9e337747d02ac979dde5d81e00243938a9754fa446762088c,
0x3edc32468707800079c66f240078005fcba7f01f07a4275ef19d8b37564e162ff3fe95356b04de87,
0x5a6866c81eb28ba705fca041e000f8be4fb70dc66f0c480687ace6014c696b95ab2800079c13c8f8,
0x4c82b5593554dc981206bad964669cb99935411d164c7846150798b622b870cf82e9c17f28107800,
0x8ce2f028c40332e892c9a59991a5e777a9e52976211dc3392d4c3152cdb2b6e9176869001f783483,
0x1a687ae1b262a169df3e79dd8d0b16a46539c40d02e247572b66625816340e1dc8b869001c306410,
0x6ca169df3e79dd8d10afa4653a69d5358b5471b11394a06000314c72e9f87f0ffbfdc607e95c9eb0,
0xd0e2cb04878919b4b4002dd94a694a274ce002b862018aa1a96291c060007f2ff07f1406295ac287,
0x472d562020b2de777976782002284b892c166d1c000b54b4b76529a529b79dc004151cb55b064820,
0x414486c20198432b2800a61990969fa65e09dc000f2777a51ca61990969fa65e04700004232338ff,
0x8ef16b28004a16f1e32b2d625002a8795a94a078cf316d10af4716fb2a989dd998951c000108c8ce,
0x6c696a6c276b2c12d4007addc3fd4a6c63b002088eddc8a800a7a2564a2a894006a4d6821177733c,
0x3fd05b5448082c166c6c892962286c0018a652cb529e727691a69b20a2d2274002d6258eedb4b484,
0xbfe33c5295030108bc30b2928c7478cf3162be2a2d5d54b49d1b1055bc48060007ae3b9c52d0009d,
0x27400aead266c690015f63e118560e9d6e4c4993160f270469061c66f24006000061c30651c7e1fc,
0x68001a420b558a652b8b2d4ac55e7276429345d2a67141dba809e17817627400c5b449dcce04232,
0x6a528c74786f01a848b32bf1b4464d2a41a001e9756836c89d70eb8a1d8a06ab0804ff0d05d9de42,
0x70c190422f8a89d001a94a31d1e03c32a42d10af849d5a0db2a1dc3064108ce2f1b12d1b000aa1e5,
0xaa06c002159d458069f87f2ff7181fa56b01b09d848afc6e4245c780680075e53909d5c5a836ca87,
0x4458a20acba55e7779dd5d91c002122b0afc6dfa8a5c6649118b063414008381a2d40015d91719f8,
0x57dc3a1eb0a547f208f3470001a42009ed5628ceae2cb8c9e7041b8a65767815f002429345d2a4ff,
0x62a8770c69b54201a40079dde5d96f00295a608209025a9d5f0010575de994dbc756836c91cc5b44,
0x68800798691a400a540820a013e434a629d57dfa66ca552a6b174ffa41b766c00ac1dd5be16b2db2,
0x3e62c295fa18c2609224c5b44ae87a6883c29a2e33ad574d3d226c16cc6a806610c8630013fb65a2,
0xd115f79869775eb5bcffb2d8a2d40084905296761a8002eaa87960c635a92d51c8f99b1a6122b106,
0x68002d5d794e427571645e836c869832c51a400bfe95ac069a1d2d042321a4008fa76295d59ae4e,
0x274690018d6a46983928c481a75f1dbfcc7909d5a54ffc5a83ac1946ca8770c19042338c8c44b715,
0x9d91775ec59081a002ff79a95ac1dd2756f9da16295b29ae87c59c3042328a89d0020ec4affa56b0,
0xd120e8f95f1c16d13ddf9220564418001c11b21185675b919318df87f1c607c6a068692760c939d5,
0x1564d5537260481aeb65919b9aef542f006169068f23e2f974dc66f1f87ea4b9025398310971ae,
0x18d91846e40681a00175519ce4fd7dc74d06f06300191856754818d726b7810f24a080c74b26f01a,
0x726b781216200693e2f97f5c66f1ae92e53c76352a5d83c07a899071e469001c12c89c8dc69001a9,
0x7985954187be1fb7e0ec4857845207260606ae41a54655c63334180018f2717f15c57002159d520,
0x3c11938adfba5200e9c67ea38a947a89879078005193555c8b7bedf3358383863068004250c60ec0,
0x15c00885561a4003c12835863002e66f5199012071ab7cfc57000f23e2f9161bc54253c75ceb993f,
0xcf21854d694159a891d521d1115c006f1c69006a0005772604542a87e1fc161c607d0abc86390878,
0x6350a3fda92ea0c6299bb36b015c008360ec48692b4573c81e6341e001c11a8f7bc8576350a18f1d,
0xd2980c81190e4d161d842acd31c463fe366281e000874451f29592849d594dd7762f107c5d7f2a8,
0x21185648b901e0ad8b55953465692b59664ef7669fa892e641d0471950726045fc5720c0a02e01,
0x2a0142846932fd0c97f3de95705c98107f20a563cc58635d593aa811800bdc34a603290e5216046,
0x8117f445c12961275653915d7762f115c5d0760cafc580110a644d67fa364ddb015c007dc831641d,
0xa5698726041fc8128813aecf35b6b90807a6e5bac8e32485eb7718a8e02b000adbddfa41d04719c9,
0x559534672d6599a89227b996964d501188715e44930590280b806002a50a436630d83241d0470dd3,
0x466e6540581650a18c006f25375c4655a1fb7ee35c5998922721d928a457001c61a9f8c40460002b,
0xc6cf0c75bc3de181b0002b46a3de1854d6966905891d721e53445d51b0009101d15d7f3ddc186256,
0x7eaf70780060e550782b8360ec498f18ee41b0f8be5bc94f1d75e5c7e8f0848a5078007046c55973,
0x8a4562c1ce6c2df21e24899798d43a801991e4e20d4378ad24c15b15682b0001e22cf155953119c6,
0xa518d8d4690008b7bc630020ec4b1d75cf0c6e1263e15922b81a458635881a9c67e1fa541f98f307,
0x2c25c21d5098136af63e3e47a1a417831e81b19169b234f827176a7a21b40ac008f2356c06c00248,
0x21c886f1110ac001a9c93dc69000f23e2f970dbc94c2bc886355953465691a9c6725f87e99a892e6,
0x705bc719f83ca60014171b2486342b0002b7046955a1fb7c6383b124818f5cee3c6d713c1998931d,
0x558461e4000ad8322cf155953719fa66a272c1933f82b0002b8348318d5654d197246966a24b98f7,
0x618606aeb07a060ae111e58322d7f3ddc9558638358f8601800046558638360e63c5722c0022cf1,
0x8a4a64fcd63a10a0780055a6987edf6b60481ee37283c5c50d45e3e358ab4c01a000727c6dc46add,
0x9d9172d01a0018563e55933109030f6f6efbc01a725d081abb2a41e838b43ab0e4341a000a8445d5,
0x8118b9b151cea4ebff270ac007e24005c1e000f15fcf771df87e81a7de0d20c1d05d519018b7570f,
0xb741a6f2539502b6158f1185755a1fb7ee38f971068007de0d20c1d079c671d563c8f8b7d380f9ca,
0x6800b9545505d0c28ebc082b3c57f3dd9671dc17e9c98133720216a573b15c007183e7e82b002dc,
0x52c7200057b72dd0698260e0d838f149d8563e4411973075562d21fb7e429b2e375d71c699964a27,
0x630722181d7e25671dc03e2f90680020e4463d8597ee25021fb85998fa2489c8722a0064a297a5e0,
0x819c195a512a6aa3e8790014f5889b2bdc148a561708b002e25114087ee12be3e1e4008441a64109,
0x4914d138d41cea952cd57a5141e40072606b92f2475986494022c001e58fae1886248b741c934204,
0x258b49a08b002dc97ee5bbee7bc0797de0d20c86ae18922d4f5889b73dc15ee569445c3a10a2c4ba,
0x34d5dbccab001d72d253c3dbdbbdc1bc142744d3576f327400b96ef53ef026dc195a40171d545117,
0x23f026000de2d310002aee661dbdba2545503c18a248240b016000de348b9dc2d400bbd42bc1d1,
0x87ee1274b573dc1a0640c3dbd7554d3e4732a08c20a0681dca3118a420ff1c695a5d96180895ac9d,
0x922b86249db96e722dd07260481af22a6c0475983e8ab706aa9588b002dd61ac04c91d660b12eae2,
0x6b5e7998b50015827e6a2a4fa2754380d9c21600531e12ac00706aa9589d001f7834836088685641,
0x5091118a2421cea00240c3ce2000e92b13d33800b96e72ad51830b550dc190251c3c9d59cab0019c,
0x3aa539720e47142189946c6247d65a21dee4dcea002e6ba154189946c6247d4877b137470006f5d5,
0x801f59683579460536981c435001d07260481ae4bcac02c4ae420abb758387ee1904a933a12389c1,
0xb10216ca955646f152a20d40008c27ae91c002ef508d3bc06289227bcc8757489395084dd946c48a,
0x6f6e894d54970628920e8f8873e4d64dd3f4f8ae8183c762d8859e5472a76d689171817983f848a7,
0xb00b10d5cf70591a0640389bd3a4af4fc3c81c3f818ae2b1370d40072a087954d3103f0003573ae6,
0x2e23a835b96ef53ef026dcf706563885c2bd6783934561900d400b7583c821fb8641955905460c,
0x26c35001cf70656a064025917c39d5435348a5ca81b16bc94f2f5e78c27b879b85b94921e24668ea,
0x8916e21c79000f15fcf7631c77e1fa7087922d850d67d63ee5856ef562b8bc20ec49882bcea3414f,
0xb00e959d7c4fc5c0f20753c9d22c0063eb888d896220e9f8af958963c30e7550d4d22972a06bdd9a,
0x6e744c58ac8ca9877195b4e2c0980f000e91cd7c4fe9d0e03c03e2e825dc03c0095a51561904250c,
0x2be0e60a5522d8c425296419a89d8dae09facd9353cfe2e60c170589d94d7544f03d0d99dca819b3,
0x6960e2bce2701c150d5e741c9812062ac7900035701d20f84a901bc6f6e750d19ba2a4bb1a11e4e2,
0x2247c395084dd946c5e922a007d68c0dde0794c18b9777707c0000f6791a6a2e5bbd09432c0bc18c,
0x22c0050d4287cd3bcd5d22ce28495505c7c435ca811ae85e677947c001234b88b000b118a2489c87,
0xfc6d0fc0046ae5bbee753ef01f1cf706573898c2bcfc68c8b466ec685a064e27a98251f00087c8b,
0x1cf70657900e24998c6f4af3f20e60a556fae753d19bb1a164e27b9206665ca5490d0f207646ae,
0x5143d4687c0007972dc48559063ee21f03d0fd436fa5560983838af38a12700177a4ee9417832c3f,
0x22c0046add60e1fb7ee35c63e972536f6efc32f0274005151ab757387edf2bee38f97122c0072d56,
0xbc27227c00724d0ade0481b06202e446add60e7587edf954b22740022dd0726b781af2b009d15e5b,
0x3dc8b63e1588e0ec48af275454698327dce6f64094f1d75cf0c38564357872a0479f0387856002ef,
0x2b2fa3e4b12b8d64dc9d0018f856231460e14400b970a22c0046851706406f6ef5b2f014400178f1,
0x6143f1f056559d022d1a14569275c15f56a336efbc308436fa819ca144003889d2bc9d000e21a606,
0x7e8511f2dcb96ef56c5751541856f07408b5b05ec0b266a1a53de1665a0ec49c98133d2029515800,
0xa6d076ac9f00318792265e05b90a6c761af6ad0727c001f1cdbe6fa0f89d00280515d01780071df8,
0x4ff1d17c00ae09f6209f002132ac5bb517879cb2002429b0ab0010cb1c9f7f2ff07e429b03a761af,
0x4b29b020818043427dc324954909d78a58864aaf8b02017c24aeabc261b37a2987f5df535ce675d6,
0x6cdb9528ce000ae338b2001ce759847d7232b8ce27c0063e238560ec4b1c2c9af6b5046ae2621c8a,
0x5601ab80c0f250480002b8e9448ea0030970cb2338e5b1e136b4b2001e476d76394008ca2e0f273,
0x55208541d17c00338b2395d3484b2001fcbfc1fa6eae0180cab006002c7b181b0481f8c12100036,
0x270ac295713e4f36499989084802292207b7a5d77811f90a5364d82c48f019eba27eefbc0ea018b2,
0x9080627dd6611f5c8c84002736cf23529e26e4fb6ea018c4083969b84dab27c00be42b6f05f5cee3,
0x909716663e8922775c8764a2927c005cee32b0a55c4ea3ccf04399266484800678a51bae9e975de0,
0x3f2136ae266b487b3d2c24892002422add76b71a411886aeb870e92af0b20021106a4463c7c076e3,
0x24800c0cee84cab7a85b5e121001ce759847d5ae8248d2c85b07dfc5e09244f032aa8e33800d21e4,
0x2c81f249fc17c00908ab0ea006bdad2c9047a1ab5369b78808804fb6e8b20005b07d787909284daf,
0xb711ab758587edf27c563c8f872a0481ae4275fa17dbe9558260e0ec488463e15c70ce485bc9b9ae,
0xbae0ec491967080cf69517c007305f72c568441a15d1a15800158f8be5ca819c67e89d1580055945,
0x6a9963de7a72604707107f080332953edde3254c8cc4221000469a8b96e75050943146659a572604,
0x541468570286884c9a226590c271c98127a201c1a573d77a0c530177f042332333ecc921000912c2,
0x3c4f760dc9ade0481a5594f40201bf755505191145dc12a643cc6416545843cef38492002e550563,
0x22ac058b6abd76082aeb183c396508c8cc0ce063be20c2c9f0028586858394ef8b8cc0f25027400,
0x5197455ccd2480027dce2c9d6611f48d71e6c13d27c003bd3b384b20016354146856eb0789d6ae9b,
0x248463c4f760dc981a53931d52a511210002bc927186a271bc7e0881ee5347d8260d93c492727dc1,
0x89e8b21d921e31d8a64d754a94449200084b761fb7ee35c5998fa2489c8722a00648378a5e975de0,
0x51a1565a7a869c1a573d77a0c530177f042332333ecc921000b758387edf956e36fd7158d998fa24,
0x3c5094edc67e9d6611f46c20bbdd72bb8920015b614847e9c63c4f7726b78120620092b954158d50,
0x89cfe64c9f001c558ee54d49c0008463e11855c558ee5b715773ae66fedd61623ba655b7eed60ccd,
0x76342afc0411800819c9430b066a2447087a9cf94d9b41ea881b05d3ecef369a64f86c001092c19a,
0xab8261b0007186a6f0467e9c107a608309f60d969564b94e5c83a3e1b2e4d10a957d930ca0141c08,
0x368008324307417544a91c0328067a9d8fa071b278eb15d9c3040c23d630324ce00212864ac0f22c,
0xafe1a0f1b245dd594c043686541ca990458ac0efac4cc040198c0e500065d0aa7208650002409aba,
0x778495da437a8a941c490007f208f34700083a3e57c6c774e590cce7f032804cc324fb394007996f,
0xb934464ce54165c7a653755170f2aeafc271267783d6f782020ca41160ef43ce13940047295a59dd,
0x9329c164202a663ab8fa0f117a2e19755b294ebaad40475d9970e0e194f50b2016d5ba5282c002f2,
0x829a46c53eb45bb43c00912bba7059082aeaeab50f02d70d26b5e537940493a96bfce5000e5912bb,
0x9d8fa7546594dd8012bf1940079b28ac16fad2bf70c10066303300c036013fe33194327950748a61,
0x9de0f162b05beb47820270c10064328ca309852d1b94ab45ba0b00083a3e57c6c7750f83243074a9,
0x7f028000340520212400c582c7067a95db2396f2b93443699319505971e994dd54983cababf09c49,
0x831d52a66545d110f08789aaecac490a0fb3bcdf7a139815a70a00070657160ff25d4a6de9a2dc28,
0x645a769a98a419a6e91e569b1238007f2ff332953ecef3260116032904650010575e4294e4d0745d,
0x162412a48e3e88e001174703ca56bf7756f25c00754a594e6b7605d126bf3ecef238c07a20181432,
0x955bf540280a00083a3e60a556fc6c54146bad19b9c8e8301d9acac294f923800798972966b174ef,
0x41992a9c2dcba010c834a6128002e5b9d210018523828238004d54339400bad190a183b96e70a000,
0x754ef9b4fd36a54331b1529b74b1ddac16fad2bf04019012008c0a328c00a569d022010d12c000a8,
0x239f7834836081d90af175d21b9950164a390ca94a0fa369d86ca1a238007986505d519ea76161b2,
0x28c0071563b9557738cd5f52d002158681d90a88760857aa00531e128c0054c9c8559664ce5bad19,
0x130616550a2440764275c7886428002e40a028001f720dd7076424c000212b77dc83074a3909d7,
0x892d0029e58cd28002bb29185618834ca9c0759390af1474a64d8009124c07642bc4a8418f9290a4,
0x29538001f720c1d16642bc6764a1d590e54798583f6616c54a6dd2c776b05beb4afdc30643c4c99a,
0x23800706574e01d1245d830583fcb7a693d7fa70644ff001b16dd4a4f4002dcbc7f0b700242bc676,
0x288fdaa53d5780015985062556fd6354146854ff238845ccac294f93fc0055969718f13dc8e811c9,
0x2aedd6be1fb8d7164995418b32a0824ca4390727a5586799ab7765541f286fcc60ee00542615d859,
0xbadc13c4f7465219ea5765ae66c950369282380028d455d55eb76df57800718f728dc9810a300145,
0x40106360b34fdcebbef0be08e001cc239632712db96dfb748e0021507642bc55e5595339569239c6,
0xb96dfb75280001871dca3e0ff002e43fdf720c8e061c75fcf23e05e719ca812dd5597387ee35c592,
0x90e41c9e95799ab775044891dca1ad3183b80186ab5765ea5570ca2165bf40aa99c13d0ec004b563,
0x559c6724f7238004a21528d455cd75b76df87ee35c63e655f720e9c07592908ab401066bca718482,
0x2181d7f242bc4cc294ef3ecf9454d94b40020c86165fc4f0cc3bcfb699b07eca20008e818ff7303b,
0x3e5620031f5c2ddb84a25785d3bcfb6c1fe699804e4a55780090af1294f94511721dd80f2c957800,
0xbeb65b800659936ca95ad6b11042024e05ad91e628930008221e975b0003e5174e4df59c00294a8,
0x6152d58a0c9ae1217449171d53be53301e8804360ca9d5ba3224e16999d84b40024db8564930000e,
0x4318c70a41929bf5415e7260481ae42a5133e9674b5f720ca2754867f24e194cc658ef5ac684b400,
0xb76e571963854f13dd90631c981206672412a4fa215ea8014c7852d0009c39615129cf641c170109,
0xa555e00190075099598c3900087eddb96ef53ef01989b20dcfa90e45958c64109198007312d87f21,
0x3e51c668478056b0c860a55650018c90645958aa6f1d5b95213ecf94645d2a2ec535556847147196,
0x579093f8c653edd6f2e1952450f18da11fd6ba098e565605e87ae433ecaa5780079a439380578e24,
0x76243b61e85c8007acc785ed8a49d8b30fe62572002ef9654234ef06baf357565001cfa9210ae189,
0x11e01a54325c800799812e4c6bfd3e3f9d962593b6209ae15965c1976e958bc105d0005c8fb4f8aa,
0x1f720ce457943b75bcb86539524563109595ceb9a10ba03c552845c97490e4e180b9605e33e51c,
0x79978170fea3d8964cb6ae1596da9a0d03080a31048b6000b95e1e62e2433e51c18047806950c847,
0x1714fb75bcb8653b82125e1e683047112245ad9a2d80050edd6f2e194d6573ae6b82e88495411e0c,
0x5c9854e25507dfc2d9904250c632c0914ae6f0fb50c942d8005618c424b673ea4636b87f5896b8fe,
0x818f23e17fb91c62d91a696e5bbd4553d09bc1a86409b20dcfa90c6ae0fe624b60008eb89c012866,
0x3fdc7810f8579380011a696e5485434251973ea46a2ecae0836858927cfe53cc62e0007e8ff71e04,
0x668475ac44001f720d3863241915d53e4a8388ff71dc6810f23e15e4e000425293faa53194f6f240,
0x1ea7c8e4041ac0036ab3a9c25578003194fb75bcb8653900ff71e043e1fdb81ae84978798448924e,
0xbb0046696bbb80400224acc7a6ce3956804802381d8040014d13db95b2327695e6cd6b6686b892a2,
0x9d9a166a24ace986542954a301ea39036009f004002dd6f2e194e408fae0849e65e05c9d86bb9919,
0x56255631094a4fea958d1120c1600471c0f7e004000f87f5ca811ae012e54854f535191704f6e6ec,
0x87112be7a0440002509eba0940021d6caf9dd77dee5dc440027885dd903c0073ea4ae1894e185,
0x5963e73ae6b82e88495403e0c9384701000799781106b6cdfd85c0f699d91713e03c0036825a9c6b,
0x79189859246c98aab4c401000b9316d100450edd6f06ab865390254914ff71e04630f23e1cd5c909,
0x70004818ff729f8900f8434516f1bd485d22c5f720d4346531754baa92ec9d968536b86841f170b9,
0x69404001904250cb01a563035700e4a05fc20d8503e06735c71e40f000ff728513e00f002152e035,
0x5f56a474cd6494257c62776a011000badc1900e2754f92cd170f9bc4851903c00b880f0103e0d4f1,
0x401064ccb37551703c00a1ac04cab72c4ae5cd082cd063e537354470015654d69be9d027d9664ef7,
0x81c8509400741c94c444002e4d100f5fdcd0fafa03c0071c0f1103e3dc47bc973516dd87ee35c592,
0x78177567611c0072844559735143eb74f787edfb8d716569c6490041933184827542545117a588c,
0x3c00060048441a469a515d0964004000b6010567dc837c8258180f0744771d7f734e6be804001f8,
0xc861faddc981206b76162a4fa215ea8014c1d4250009c3964a705cf6fd50164cc2893c3bda67ba05,
0x51957b95ce6fedd952df754cd4e47a001c573e4a6fd50164cc2893c3bd9f7ba051e800b88251e400,
0x7f1c01e6dcb955051859331c173d3c3bca2699ee81479001829040f1e47a705466fdbd950790007a,
0xc41fc164cc98cfb459b0326015c2336e9c9810098016d1d4750025f5021fb863e2d8007dc83218e4,
0x35400cf43280616169b2ac4c4001f87f162331553ee3e59cc9805d58cc329395f5b0291acb800072,
0x5280e14eb914c003be6d7adb0815913f5b16295aae5ba8045a1680048519bb1a1658c4a61995495f,
0x12e002f9ae812300cc93001c92a4fa44d6775653356dd762e185a3e168c07a2010ca9d57c931a232,
0x45c8c21dd8b24530026d168f530dae812300cc5a001e824df4699804e4a57566024c006c0fb3d4cc,
0xce3030cf559db07566d16800c5ae4d10b821a0c14d645c2ddb84933bccc1744b80249169d53e514,
0x4e5ee69a0b14c0024e0c9388624c007a0930de0012cfb59db07d260698a560093000ef3304b80037,
0x2e812d21802dd0dee18f83c81c6c81aae29c3309ec48c02101e961680014e06725701689375567,
0x8c14a1b848002e42b106649521b093000ef331eb7f0868305a5c20572606644ac3f506628a6ad85a,
0x59170b76e18f83c81ec4ab82108c4847041830a57e08608400a5a9512c091bc313eea2122010dca0,
0xad5b16cd0208c001e58fb88b660985906556fd6354146129c173dc00947514e128645a24e06724a7,
0xaeca82990603c0063ee22d9826152d954726fc867f16354146330593ee63326016c1ba5686e6d628,
0x4c81d218e47f2527000fb72e554146164cc73d3c3bca27b9a68140f0018203c7ab8a6bc852d72606,
0x61586b899803c0064109431a5631c2085fa03c2358d46129c103c00b95bf6f58395023000237dc83,
0x82c23001c558c9cb95575d5ce6fedd71a54b7dd5335390840003e1558c9cb96dc6fd1ab75829561f,
0x726064d9960940028c3b811452adad09400b95ce6fe559524a619bc7558b4c8f959d399ad9d7b0b3,
0x36453001e82fa1d409ba529b56c62812c0023825719565143b81addbec48000f13dc254655654d21,
0x6597e1b800514abb75afb7c5a812071343cb213242c4529d78168006b40901d04a6dab168003e515,
0x9064a545fc330fb3bcc98cc537564e7a0be7986e5585a08400718f13ddc9812068286567da765468,
0x7551949fc3c4f7464cc659c9812063ec8032601a543208400609f2086150742354146166eb1218b
]

private def ch_1_2 : List Nat := [
0x719560ee06aeca409400b72e556d638558f08c007dc83086dcb952156d4550563541468558b71aeb,
0x122eb0ec004a04828eeb515750ec0008d8261655c89bf58d46856eb0951a17d450940023a4407425,
0xb72e556d635198b95dc108400609f20ed8b1216351a577043b001bf6f6541200023a110743b270e5,
0x20e57bad517e1fc70519718ccb0b023dcfb65a1a72604324808ce95109de53025001fa094830843b,
0xb7654929d56f1c52713955edf334420004858d4695dc10ec00b72e54855b08d4550563541468558b,
0xcb0fe116266ac750005a29e061680042d004acd71ac002a0320d2e4419921ad5f0a45a002e5739bf,
0x804538cdd5939e82f9e612c6e40956516ddb7c6b169781d50c3184589b39cb0fe6ac42000bd30909,
0xb7ee38f9711140062e410ec4263e23108007dc837c84258d5051a151641d545f87f249330fb3bcc9,
0x6fd6354146856eb1151a17d45114001155654d6946521118f13dd96726048182c1140024945b761f,
0x7996f09c0090cce7f032804cc324fb1ac00ab85a0f08c950f97545a00132a2d9a6caba1680061655,
0x7565314c00559535a5c63c4f7659c981a9cc59931682708026aeea5d113247592a9d5f231ddafc6b,
0x6b13d816ab62837ae4190423004000718f13ddc9ade049ea1aa208005dfc214ccd08fb3bd4114dd8,
0x4f6a309c0009c5351573b76df87ee35c595a71924010620b29c9e9590e4177458ac0ef3f6617accc,
0x90c1000027718f79eab714c0051573b76df87ee35c595a71924010620b29a5643775e6160fd984b7,
0x54d694652171869818f13de7ac5996169b2a702009993aeea5d11324743c64abf57dd8774fa43ca9,
0x3c00b95ce6fee6122dd951d56f139ccccdba2df0ec0058d5051859bac100edc19d9d594e5414d56,
0x3dd17b8f3272604819719e995cbc1790c65040008380f0842560842115f720df20ed638541d11c10,
0x5cdbc2d1170840004141b09aa65b023de7a869c98120605c65a46437a8a93e810002dd6f21fb7cf1,
0xa711c64f27a55dd10a435bc97afe551f58647442000a90c870804fa445760288c319eab244200145,
0x54146855d5bad3008442041c19e4b4554e2718f7a0f320400054d69465216f0f13dd17659c981206,
0x755bc45c3c19eae04000211535a519484463c4f7659c9812060b0280a0007de0d20dd77a43b94d63,
0x4094a995b30180004185955bf58d5051a15bac28559455ceddb7e1fb8d716662489c8764a2975e53,
0x75de97806181206706c69081d05006482507900c8057a5daac1345d275b62f2363ecefa759128184,
0x515755cedd60edf87cf142527192e36f1716646789227ababa228871ec88801920f11f8a50391d93,
0xb9575248100001060a0dc498501928270060021501884395535a6eb46521b9983540f11180600156,
0x6c410000064694517e0d20df201800018107de0d20dd76098b0ee4958e15074060018f855c558c9c,
0x5000041d70e87884a502cccc8a63629991ad91e6281400242174fb3be65301e8806056e9915291e,
0x16551a71fcbfd9333295478fb3bcc9805e828205529940a0001cae464c142bf4484a6a9dca931113,
0x631c970a0481a0dc4a7f614282019c2d73d545fca54cc658ef580680a000466e8bb1a16819654814,
0x83532288e1814ef7b8250000608c25834230011a67ae54871f58d5051a15129cf641c070509431a5,
0xb894087ee1466ec685960b1998922722887801928a5e97814b0940020e9c64d924742c0018f67df7,
0x948af10800b725fb9521c7d63541468544a73d90705090959eb89445021f34519686ec094005ec25,
0x466e8bb1a1658421c814b91055559375cb40401000059075517f2ff332953ecef326018cc3212e6a,
0x9064ac74a91e03c44e49ab81d174268a0723bc20124c0806b60d832a740e8b8384e51137c1000121,
0x3bc6804000041645c183928789241d174723ed166c05c994af849787a410001c981206042dd60ee1,
0x69a057edb0040007571b84838001d71e21905000c4a7f0421fc86dd72604818b5544427f19633160,
0x109635184a73dc07041004000b95bf60e55108005401060a4a0524994c1d1760c1c8fb3bde80e139,
0x58c46002e211615641094318c0420d4c07904000614100400058c9cb961fb7445001904250c631c2,
0x3c527b52df6f1c0336464edd70e9d60e69b8532b81c8c1f62903c007de0d20dd762d829243b07615,
0xb31b32b8dab38958a62c64810001cc03c23094280404663d858562371563272e555dce6fc42b7655,
0x3fdc7810f559423002e573b206f129a3527b5240c764675984ae0ff8120675df5822a4b91aea4954,
0xc4e0d0a0007131f855be63e0d62d82928250014234dc818a24bcd5d224236f1430ac2e53c2300240,
0x151072330e4007de0d20d821664a4290d4f1ee634e3361f5c9d0b401ae81c7d0b8005155618d1a,
0x624397065791c586f10a4ed0e35818000f23e05870cbe95e7fae5c03b90e0e4729431b32cca5e039,
0x2d0250001872c287131f856dc46add6f990096e2c86e1395cf5c2e8b99500b9859558260e0ec48fc,
0x44c52565938a2e4a71b4870227aa8e605763502e000729431b32e125e1e90a00071dc17e8e290126,
0x6c9b40a6d63d23379046002dd6fa1f955833f189ae4395342e701bc91c42000ee438283141c80474,
0xc6cb34e4f336c53001d7908b49de6a0c84b001fc8cccb2fcfa12000625938a2b9b92b2912620729c,
0x99db98c06d036ae17c00170cb94014908b4d12129a84b804aa2fd13168003e9162fe011743412e12,
0x4058c658bd95e7f7004805f10168fa458532fe01534360d05f12e12c6cb34e4f336c530009415600,
0x6327f18e12169d70764216800c6cb33a911a08bf805b314ab118c0084a6a75c609905a16800118fc,
0x68549582ec4643d169c095d8c634fc7f5896ceb6ad6b208042003039885a3b90e1731b90af116800,
0xb75be87e55ba11960d84bb0fc7f589ae43914c2e56aee6cd93ac82e001c06f24714c001092153c53,
0x5b039000fc9bcee6245c7aa420f543465cf096ec3e1a170dca81993b92b2b59b209400c4842b96e6,
0x1720c1c8fa0e0bf8043971df87e83f094003c8f872a062a83212439448ac5b1550e400360e83cd55,
0x34e5ebcdae57449001c77e1fa14644c401e498e22d03900182955be052e54854f94c25632419241d,
0x5e2422d27f864197564705dfc8cc0c06400ad6b208063001c30b85a002efbc04973dc31084200142,
0x87e550a01d3144273ae675984ba2097f45a551b306438c6e475e0177f0cb06400aec6370ad67a9d8,
0x14d833f0ee4398906414002ef10af06f8142414f50dc00f70390a6417014001cf70c2e0b800b75be,
0xb96ef95d4fbc18c240fc73dc363589ad9fd18db35819311a288329c90c2205000c482e052e56fa55,
0x73dc3ad86306560bb9b3bb1fd4658dc0e57700250019311a288329c90c22064000518209655701be,
0x635b37f45a0014234ef3575ae205fd86d977a295535df10800695823f26f6242524143703030b800,
0x6803c548680018911ab95245219400314177f2332f50168cbbab064000fc3b989118e0ad9609fc63,
0x3a3212d60bb949bb05227919ac4402629512c00681965486c12c5d5345f12c00ae6b614820526ae,
0xabab52348f802e82854d56a3a7a1b36461703800582ee526ec1489e466b110098a54400006805a9a,
0x3280eae6b61482052561ab99603600284551d9fa8ca525b8324b00d00016a6aac039928c9521006d,
0x634fc7f58911ab6580636cc0d0005a632579fce0458fa2fcde8043619072b9034195012f44812e50,
0x22a0064a297a5e052c0e001850e4f23e1ca812060511ab9521bbd4fbc02ec484273dc3035c095d8c,
0x718dc2506650d1a6f1834ff1d050000e4f80344abe5c00340072c0d0340097d4087ee16662489c87,
0x35c44250cb018c058f8052067280d001c77e1fa0fc8691016000f85fdd37025639072734ae7e8fb,
0x825fd0f08c23e00a49b3368147a5e075e4607f485e176c6c543a8feb3189050008a62c6481400190,
0x60a5594dd7b821205800595ceb9ae8550144fd2767582361fd94f254bdb375dc2b10140031d75984,
0x9b1bc8cea014000165007cca91978b6b1b090263ab2301400314055e238c6e743cc5836d8101400,
0x2b0eac8de23ec74804080aa9509000b99d6612e8825fd0f08c23c7d89a9bbfc051724675eda84824,
0x240005455152328c0fb564302459aa62870a415002569198d161d70eada801fd536120902613f1b,
0xae1893f816c492746f1d0142407c5c02674c6e125e1e901400634587f54d13db905600808090da30,
0xa842a050000f0788264278b442bcfba62121d2010a9e0a8409002dd1a9bcc821fb86404241473dc3,
0xe19a891fd5348722a0013c1484a2c3a826c8de23ec74804080aa9502000781d7a7e421d8fb1d201,
0x3708a89a934eac91f407001093f91b6495202008000ec719fa050001994f4645cbb256091a163458,
0x65a8195a741731b41e125566a2fe017a4aa0c8360d0fba552ca605d01d9a53630432c01544e801b9,
0x66a241704f021d7971fa84ae001c0091a420e3442be98555955b08a800f3024d84fc0800008631e7,
0x1c00016e5484141994fba119bb1a101e0cc4958631093f8c601c0001d82562556318d161093f94d,
0x631a52b86653e8195a74c48fb79cbd1731b174dc41e125554d2fe017a4558003622a30b25b923e93,
0x3611855ca812e47117f700070214346805014000ac660200073dc3ae18901d1a6a2e54250cb0014,
0xba25514ee6609833b90e44150c4828105e8160c5544597f327134cb81d78caf1b87407000183c8f8,
0xc90fb816656e991569026cc05002e201c183e005819ca014007300f75045855cbc7f215c11a6f935,
0xc49998922721c8a6491b8a5e975e42076449431b3c0b219ebaab8c10307e8057aab29b7a05d134bc,
0x494070000e56ee2018006140515818019d472c7c591565d51ab75bec5e155ce1fb7e55b8d8260d71,
0x7e83f01c00060458540f7519072d64c851a6f8534d570955c1ba18260e57b9b123b90e5402816059,
0x5d51ab75bec5edf7061f95647b8d8260dbc5c50e6662489dd521d928a405002e201dcc035c7845f8,
0x490bf805b11d14a0240071c517e8070001803d63b95cbc5c06000066140501c560600f751cb59156,
0xbbf12bc02373ea4ae189a35889fb20a06567f0964fce767c073e0433edfd7e9ca819c6b914f17107,
0xbbef0031cfa917bae1896227e9589616d4ec6ce93d8f04290d36009001430ad4f26c0c0018588c10,
0x710357000c959cfa917bae1896212217168598cf034000158f84615019cc159c46783570009b72e5,
0x52aa4352b352c61812067a47f48a963189a53d042b40e0000915a0e036e22d80d0018f62d9e84615,
0x5ed68598cf04000b89445021fb859550d19a71cfbb1926850064da04757b6419a84615890d27100b,
0x514234d43bcc4c576846b97b7f5a70380073d7b4599f30dfd5363d6e8140001a0d5c00304a73d5c,
0xbc8800b295521dd034000398b6781072dc48554f95d517e1fc701c732cf23e0ee3e9ca810c880633,
0x7a80e002dc97ee5486efbc00d7de0d20c0e5054572dd015e1122f260ada56597f3ddc77e9c981206,
0x891530b596a64100018813a9daa5dd04000b9541515d027c8b3ae220af027053485a582e9d55a114,
0xa6010001c1a06563b68a75514041c955a69b7f320400081206c58ae42010ae01b8c18e04a0002c85,
0xb7c3c81d9c761144f8cd7b60904800bbd4dbc0730414234c6289227bcd5d225086c5947d65a77c60,
0x71df87e9518564803add619324250cb00b12e81073ae66f5873b653951c10483eba16a0380034156,
0x2003ca5684659951817e038005441d07a4e71aff55b270f8ab6bdad6ad040480061877432c004000,
0x680e3c8f85fdca81206178aab75bc3ee539501292186041324250cb01d3734c77e94d7187155adf,
0x62e41039d79265307615756482593245d86515d00ac8b0380072d455591ab75be87edf46010001f2,
0x819c105e15472e4bc94234f27b02f32c4ae2e95d4225dcad9407dff03800515d03ac8b0acdd04800,
0x4000159f783483608107c81a0380475e53754126f17f3dd1771dbd7e1fabbcb4086f03895572604,
0x5539739cf05014000d8a10f63cc8c05400bbc49bc014001f805ce2498b404800068040d5d76f253,
0x258583982012556f810001f783483608106f9c48565414c1d7541471dfa11c12040003c8f872a04,
0x58a6ba3c5c0540050c3d7e9c73c8f872a048189010a0c70243077039ae62588140011ab761fb8410,
0x554340c95f8f8150020c2f4bf804340d832a61995495f7e9629ac5d5345f058000f7037ea6f63241,
0x6d228404206cab505400b9015466ec685933f10163196904aa44cfb0581d545f87f249588c8806f1,
0x64e2802e00a71b40dc22818f40ccc28c015000f23e1ca70e048181598abb933032a91944eec68419,
0x8a29c08a0672833436326462a05800055c7705f87ea5701c3d6324498a4c464ee3f2ec7a8cb686c3,
0x55c095d8c3f26f624163c8f872a04818250500071df87e8077903d9124cb0d1902e00bb03768593,
0x8f53c698130018c634fc7f589adab918c1c805b30d81104d4aa75b90be32044000258583982051cf,
0x8181324042700177f24e32dd545015001cf70c1190657545fc2a9c032cfb44d14321d58ce4e30efe,
0x55d74c25392412631c73c8f872a0481816241c304414001c005dfc3b8cb0580011dc73c8f872a04,
0x20004250cb011d631962b992906563ed521751c536951c415001cb7121553d90051f7834836081d,
0x20003c8f8021ca81206466e8b92ec6841566a24acc0b02a00805e00d2a065592400d82657ca591c,
0x7000c73ea4020098380460808001f783483608e4012b875d8994dd5021c77e1fa389472d1684c8b9,
0x14000100583483694f14240c6421173ea4ae1893f8c653dc62c1fa0100083804608040001406835,
0xf23e1ca812060b80a001f7834836941d05a56015fa9004704805001c73c8f872a0481890045c3,
0x5340b50e1f48d2e0100064450821dc0446f0c6320de0002e246642da880b0029d5b1b65494968011,
0x72dc48554f6400502585839826966f3f1a34180a71df87e8079124cc401d11ce2864b3819ca434ba,
0xb96ef925c753ef075cf23e0cb72a048191404dd510a4e01c006172201400b8810b9521bbef002004,
0x392e5bbd5c662f053c0c741c67eaa4ae189a9606728440140072dc485657929905441d7e1fc701be,
0x340e0119e0140400001009f07cdf6bd2f5bd8038360e024070018262c057dc8301c1a0d5c012a8a,
0x518594f321632e25c125b84e3634587bb277d24fcae071340500001009f07cdf6bd2f5bd80301c18,
0x4027c1f37daf4bd6f600c07011cc03dd401a1572d64b711ab75be60a55929856198b7dc830ed50,
0x7300f75006855cb592dc46add6f9829564a6158b20c055597387edfb8d716569c649004c12a02000,
0x5ce1fb8d716569c64900020f99d827ca4177f243330583bc0100001009f07cdf6bd2f5bd80301c04,
0xbd6f600c07011cc03dd401a1572d64b711ab75be60a559524a6158b7dc830edd5075505185901556,
0x4027c1f37daf4
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1205 71 0xe000000000001b400000000001ff8000000000037f000002042000000000000008000000000600644440000002660600400000020202100020440000606043180ae40001219000000000000000000000000000000000008000008888800800040080000000888880000000008029026041008b0000010030010432c304300020000800000000000040589dcd1119010000000c04c01800199191191807c011c265f9960000000000000000000000000000000880080000008008080000008800000008000008008800004300108012000000000808008c18b02c00c0067265d000000001110c00000000044400442420000000000004002042000000001000101245080200040448023000a0800027777777410208218208e6e666606020000000046666466602cb0cb0c37f77f777011111112c300b24b24824bac82e9777f77ff0888808896d96586590416592006d965805bb3bbb33bbbb000000000000000002000002000004800800800000000000000000000000000000800000000000002820800000800000000030ca002282082082023882002767476667691f71711114020446006000070440011441400003737737372104000000006460700664404001724144017440441067404406757670313000401feefcff3ffbf7fe8007
      ((0, Nat.shiftLeft 1 124) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x766840017ca18cb1f08870a860020e87557a1c005e17c8b4ea1e28600188665b9a14003ed115da84,
0x9b4005d95c52688000d438cfd4019746d289998b99e68a114e7d5f66259a54685a1a875711857d65,
0x7647e57d5d370df8ea3b23a520a4306edbc271a748e8a0015a9b2889b56058dd98e95fa24009b53c,
0x9d27239995701c11da318e55f7687c6045a43a8b0026653e67546689a689739ea55e6c9b56058dd7,
0x7a9579b26d5256058dd7766741f95f57672370df8c59b1d9c073ddb6528b0028a45d1b4b27058597,
0x26ca76ee8e0019966df4a34009c5359ce74a3000a2e6e9996766a6f53e67545f47d6689a58ba24e6,
0xa411f67e8f89413781e10e68f0015f595d9a40001e07532a8e43585299be48cb5029c3a3c00a35cf,
0x57d1855a50a3e913928f001d976826a48008ea3b47c2f70d8367c53784138be250ddbe02a9100176,
0x1ba95000781f9d88c579a5000a46315e57d761131fa9300078029be44d85a4400739d17a9574d292,
0xbdbb70d93a52955c2961d40a6f8ca6168e43695002315e57d7622d43481a58003dcdf2868e7bcef,
0xa2c009c26653d517da8f56a884d29579e9657dd98b82fa5c008ee3a0be960029257d5e8ed1f8e827,
0x53e6f99df47d68c62e68399090f46e709145e99c74e970028b495285859739995701c1a32979ba6f,
0x664d132ceaa197a708783d0888e55d75979a6400399095e9c20f4847d589664eaa60009ba6659d9a,
0x11b9c1979c8e68c59570076a6c00875d45f29946d973997a655c0a680099e699b26da618b7d589,
0x626853a8d01e4878c62d5e69d000765ea3174d797622d0347c70da98921a6a0b96e5146596a73e9c,
0x569f0029a9b15c9b5055747c364ec1ee9f00085344ea220788b6395e69e000e64269c7083d211f5,
0x8c5795edd6762478b42201646a7d575a9e47ad12085bc571ce69e5048c9c6ec2794825704356fde0,
0x5c1f47d5121b95c73914a499c57a5fa7c00a6e679a69d62df57d989a169e70a9f1e0793aa9d00225,
0x91e2d5780d70cf495170275a16a512571d17259073da06a141274006e5c96a1c9000781d4ca36685,
0x96195705966a292812540011847e3b55a7467e9d49528a31979c0e642595701c1a7e258c579759d8,
0x6a292705d26513e55d907b205000e6425d31f18a685a97d520626853b29d001284d5975596a39909,
0x5b5c9364f4951788150974d8a6a5f58921aa14b9104d089639211c2a76050019746dd062da989205,
0x4614a5aaa00015fa41d6449795aa7e4727fa01194752d2f29f0009d57e90759d98b9125e42f70d70,
0xa700099a6781668a840045d1b4b270655c0706749c876a723957dda1f1811690ea7000581614f29f,
0x8eca15596a44948571d15e57d7599091d0e0888f9482f70dc981400a714fa869c0011b65ce64269c,
0x70de56a4216f14d69e8b0028ba5e7c9f6a0a71254a28c65e70998e64254f815957053455e9f79118,
0x469d48753e66dab65ce6655c07057aa4925579615fa5f8ee8b948290c1bb6f09c69d23a2c000bc27,
0xa8400a5e6e9be9c0011848e709995c7394f628a96edf5272853a697000c6a5cff46156571ce74590,
0x9ce719cc0044a90a8518571d16420d8753e56597a2ce66b5957029c5ea8ca2c009ba6654d4f629f6,
0x495615fa739c14f7d685310e966e978ee9c0a42794a8b001bb7949c085bc48da7a70006b697a5c00,
0x29057118a5c007460d6420d0028b5c574368fca42a146274571ce74590469d48753e629957017a,
0x57159836a4001184716575c809fa7fa01194752d2f2a300170a2d58836a2a8697a2c00448fc5d2a2,
0x53d8a7d5eca1590311cf6d2a6002a44611ca8d6575ce16b521691bd20e7e9fe804651d4b4bca9400,
0x1ddc070868280898510b6d08765dcf4e9541ce470c4337851d0027e9fd19001194752d2f0bc00266,
0x464bc5656a836a673e009c1336d0a0706020e420229c3728426128c785550c64e474002f2802f000,
0x691bd6fe30475185656aa99278012f281c15855e759d98ae920be048fc3f4740058a258ac5c6ed1d,
0x7d6853119b7ac2070daa48ca2281c14b4005855e766258b82f70daa029be729854b4006b523485a2,
0x65d7f605da3990b578571913c9358f6c000288a07053a0011847d595a9a28351a73e006292d4bd4f,
0x6301b6f0c4858b9474005656a8351a73e004e9236c1aa70c2083df766c1b6f1eb8594fa15b24ca07,
0x5f92d00174a951236cf6474e14b5625b5b0470bc4e9191ea25689216a9c37994f4b15883600081f7,
0x469cf3248d809e566d1d0016575dd920d5d464bc571ce7460d2a5bb641582713c874c95785e36a52,
0x5411d000fba2d1d9ba6659ea1a88fb0027c9f51d354d86b523485a46f52d4615c739d12a5bb6409c,
0x46e8c1fcdd6547670216002665494f629f66c0009c1334be8c109618952d0026e999675498a3f1f6,
0x374e0655c01f07689a2516c624813319daa70df30827e0011847d2f565a25856475dd9836255795b,
0xa00005f4e157d7975a7f001746c270859629fa0d561594b2160015b4b11746e8c5656475dd91fd5e,
0x6b5aa70e7f8797036ce14e848a2d93488452bdd87887270843a2c0084de3a168b000b7488a864dbb,
0xa2d214cda2896a272a7f691bd8c04a60cfe36c8770877a9800115d77602f1c9c28b87757cdba8800,
0x46e8c5656475dd965c7f578dd655c05ea1c84990a98007460d6415946927470bc4b119646713218d,
0x645194692773cc89c58da2d21688be89522a89ca9fd86691bd8ac4a170fe7f99ba8800a995b4b117,
0x75dd965e731fd5e32272374d764dbb655c016c7c6f632692a200162a996e45d1e5ad5b7451c2f190,
0x2b659a980065cc864dbb2a0a3704d7a495d5782a4f246642a600270a891847d598355b45d1b9d164,
0x27aa7001a46f63003dc260c0b36e3fa993e641547e246630300a9d6765da3a22b0fd640b144789a6,
0x13e641547e18c310b9512a75c4e18fd856f8407580e0aa46a9c0035cba6b2129717c3758736ce7,
0x5e2a90019764cc8aa00070df179daa48dcaa9aa765cc8625936ede32a0d75c4db3853a80213632a7,
0x5755e52aab000e18fd856f8407580e0aa46aa800081f706dba6f2a84f98c310b9510452ddd835e10,
0xaa8d72ea125f0dd5e9c22100e6f913616aa002aa60e308bc3805de50eeab758725e6468c830aa800,
0x6e9bb320a835cfe2e6ac60cdb3863f4e8ad8014d5aaa6002308bc38ab0004f9905a9f8630c42e544,
0xa99254a16476597aa1ba6ed5e320d7624a878de706ea600268aa5c37c5e7a9daa48dcaa9aaa65ea8,
0xab4009fe0817a461c886758e157eaa00197aa1ba6ecc82a1ce625e778c1ba9c004611f565a28355b,
0x56e0d5651c2f1fb4667faa4004f928641d19a2a95651c2f2aa466a9001ad485a2691bd8ac0d75c2f,
0x48d21729a28940a6f985aa8e1691bd8ac0f170309199008527796020eeae0015f60e28aa800ab6a9,
0x4740085aa299a675498aa9962abaadaa597aa1ba3218978c1b83559470bc7ed199fea2001c37c5aa,
0xeea4002a4a8918a42a20026e99967a8553629117d950a84009f27da96a20011d9f27da88d53f170,
0x3248d796020eea500290595d7361ad48d21691bd20d192f15c739d12a5bb6409c469273248d79602,
0x49dcfa94d831970444ff6c15866e7045d1ba329c591d77647f2a2ab380fb001ad691bd48ca96ec9c,
0x86a1000a80a4e0948a57042547400389c434d963ed1d5dea19f27da8aa44611f571ce7460d6411a,
0x6458f39aa9001775492f591617663b5791d46d326458f270ce7fd8da98006ee9c2719b48e0269dbc,
0x2a13e4c991270c87fd8d7fc00aa4d4a1171abc00a9aa94fa9a87597494e65857e8ec270a652a9800,
0x6fc35a980065aa44611f571ce745904692773d8aa954e361c7319f57d956a1650a86a6abd7754900,
0x6f521692b300177591524beb2001c3725c90009caa132ac4009991a51d6aac00004de47dc3470415,
0x5e0e0ad800350e3aa1914a2875e2b500290595d73600d6f5ad69121ad00057297460d8595d76b40d,
0x298a1332b8adc0046927a96a5000d13acbfae0005aea9ac25066d55808f4552b70011b4a03c80d7c,
0x9a269ae400ad92564c3c33a1f5eab9002a555df3add77acab07a94eadc00ad6b7ad99764ce6655c1,
0x7841067a298d55d678005dd64ac92f99a675399b7a9f655d8b019c2ae5589acc862606614cc1f537,
0x9995e5859b3d22b575a08d59e0016b562a97de506355543cf467a6651d9e0014e66e858198533184,
0x2a5bb0bc9c32453235e5adcc3ae6b567a74ad99764ce6655c1a48a6332b8285f355e1d5f27349670,
0xa652ae8006ee9c2712369db16f120670d15f1255857e8ec2f0c252adc006b5a46f5bf48c0d75dd8,
0x76634576340023b909606c40069db16f141158560021dadeba45d2599e685f299a64005857e8ec27,
0xa6456682ac8be9c1a99b48db169dbc0bc3075e520302d788560005648c6a8d02f8ed615814015800,
0x766728c47f578dd65476701af002afaa6059d171368f497d706cdaf15a664ba7058273a6c560014e,
0x75c0d031bda65231a89c6ee2f0e813786b7001a7119bc78a320c02d94a99002704bd1b9cd64585d7,
0xae9915618f3398d7dc216f1a72bd234cc9c625e3ae8009d1af5494f7a957adc2f5923b4f160ae800,
0x164ac917999ea53abd00157adc2f5923b4f160af000645033218da018978c9c48da715dbcaec00,
0xacdce746b44611f678d871cc660d5667e5015977ae9002debbaf2bd75c0d032994ce665494e7a856,
0x1a89c6eca88a8d75815e5299e0000d0329948c6a8a9605292e5794e35dea2dd524cd9e001ff6e5c9,
0x5debd75dd9679b00340ca65231aa2a581615299e001c3725aa4b5b06c000679c3725aa6599048d3e,
0x2681e4783aabd0009c6ec3a78436704a609a3dacc0075e2a0340c1aa9948e99001605854a7fc00,
0x4be739c95e8c8da03dc21da3d0026699d4f791f0a1589af52865ce6655c1098a18f4ea1e8785223d,
0x725aa4b666659906294f49d3e7d47865e85328e61d5c06552d002990be2e8aeb348daa69dbc8f670,
0x76455578d7678009d19e4b4e33528765d1b4a26699d8b53a687d685626863152d001747fe258f5c3,
0x6a99648eb0a84278aeb3a64008aa9970c6a6a9238f40038cc8635f7085bc69d23271e36252f4cd64,
0x592b24bdea53d2d002a994155558f4385541e9d4a642f8ae32acc0d48e4969cb502de2a640070dc9,
0x340ca21dc21d69900164ac92f999ea53a3d0019f4b5ad48ca9271bb4b4004b5915ad9e7fe258f699,
0xad5d8035c9659904fab30023da65607fd4a352b57595eac800ab62572596642b049d4e628787d685,
0x6eeb3a66b275dd9581ff0354a4baa87255e53996640d435dea4f952015337ac55ac8005d1775aea8,
0xac1cf1a94e629a88a9ea7d54d58152a154a9c0ed5799b35deb188558ca8c12ab3001ad691bd48ca9,
0x6f80c029c38f400acc0c6f8978a9605292e5794e35dea2dd5248aa82a1bbacc0070dc96a99664123,
0x6250fad40075dd925d607fd4a3515eacc008962a25dbe0300a70c970023d75dd9202b37fe258a897,
0xac127299c15398a1e041655f55353ea14426a58f3293774c755fa45af80065d9146e6662d4e7d685,
0x18f94249555561d8f43e948574721e0754ba5e3294e68daca15207d19cafc0070dc96a99664123,
0x99e5557aab494769a1c21e08737e55000f4575361e072708761d528954ca655c1a14a17d0e067255,
0x23daceb538ce67fe251eabe0be2e8ae32035d8afec09994f792558f4009c11ba319570076b0000,
0x11847d5c565ce745a24b6b234a3d5d1775ace33528765d1b4a26699d8b9a14e7d685626863152d,
0x11ca8cbc385196b4836f521692550012545e6699d8b53a687d685624c5a1a877415c6d6a33863d,
0x539eaacc0038cd46455e49517a1e6699d8b53a687d68562686316b2001745b9775ace33523d65e3d,
0x85bc578af9de189d5789cebf001234846a68a2aaf80045d1b7e68c57aa86ed7c380a8ad40099952,
0x3e95e45ec1b04002dd204889919e2ab08009dd1e9d6731152219c698aac1002b5644c8636807dcd7,
0x555103e95d551241c9c2b0d7e74dac68d20b0c009dd1e9d5a39cdd35eac3002b39c147539e4afec2,
0x709a34f07650190895b9682c40027051d4e792c345d1b578dab0195706250d6c300191aa4e69424b,
0x97ec40025b49668b1178875906e6c566d9c4525b001eb7d021231bca14ed69ec5001103e8da57472,
0x8999c1e0757d0caa16c40025b579103e8dab115d655249b5289b26996c000dc358aac6002c55519c,
0x646a939a5092d95555103e95d551249ac7270a694ed3ab112a68e61178cf69c9c6e8560017e23dd3,
0xa4165589d77665557159739d18f6be6b5aa70ce11180d031bd6fa37b06b2b0e6699d4f792c67065b,
0x75dd9360e13e40d0315d5898178a3d0b43094a5b002268f0788f4009a2985f12d0027c9f4565cd2d,
0x96c0038e5b55d58a31494b55c8752d001ea570207ddeb06dbc6759b73514671d34b67149948a4165,
0x3e40d031cd6055d78a3d0b43094a3d001575253c56674360c69ca9066a3b8c5f40bdd91e19b574df,
0x118005e44672dcd6ac46000d8441a28d14b2665b0025b7a95c0813d7ddeba416575dd906dbc66ce1,
0xa158943e3d000467fe90588d8118008f56475dd90347f6f55e380dd1da258b5a096e9011a394ada2,
0x4e4998aa34682340028c9a03c0f5c211aa77417a5f0dd5e1d67622d1e10d37c80aae37a40460019a,
0x9c53b4989c564c6a6000360e15657d49a5b002905967f75dd9360e13e40d031bd6f9626155d49269,
0x99d4e7d98b629b97252d8f5f46759b451cd6704656dceacd575626b322a7635e38d2989a26911800,
0x15a68158009b9184bd56591d7766501fd5e63cdd4b40099eb39a5579ac56000569ba6659e6f5a153,
0x655c0aa0767fdaf895a2b0c0056c569b92d4bce1591d7764801fd5e380dd2098f8ca4b23eb200267,
0x67d60942bc785c904e25ab075702a1652a10026e4b11746d1f572747396475dd91fd5e380dd2a1bb,
0x8e5604ad5660d9f1e053941e137c1357628af0004611f571ce746b314d575666c361c731a6d55983,
0x1fd5e384753762d5e979741cda9d8c7fcef899936ec5ba8400746b355d499b2745666d9c8d871cc6,
0xac800acac399d529a2697d98b456a19be3d7d19b4519c0f2bc571494f52655d6475dd92003e709e8,
0x456b29ba70ac8009bd1847d5c739d114eb3564d871cc65598367e50addc3785a804e198bc571a923,
0x636c47dc21079df055bd035c3865a8b1c005615971cc660d9fac5bb786ac04ec40028c4a12565d64,
0x26e4bd1847d6475dd914d5eb1cd8384fa565a225d613218da01c37dda808619b1c0055a5063cce,
0x51eb20014ea86a1002b256dce74591456c7acd583218d625e364e989bd18564c62712369c576f298,
0x6f637b06c10028c4b117b0d5c7396475dd9a415e360fa56562209bd792b5afac270daab0c0099a6e,
0x25c009f2559f6c30026e9f2709f6c356dce74591456c7a416575dd9360e19555958880af9aa70c0d,
0x70dc9865aa6502150a02680258aa2b0e2340000d2ddbd5105264a0c8d234001a8695f0b200068897,
0xace9855d58a416575e6b320d83858d62559588807d1e34a59b64c9c178a6705143b65225d39b2234,
0x8f6687a9f47a19b452c906cb77c1a86a94d4d40070dc96a1aa63142341a01e225b240056c56739d1,
0xac94eb0667549f662d158d135a62a14d400a416575cd838562200974d55c566b34d400526c34d557,
0x5823400128495936ed64764a857900475618ee980007f9a2691e26c9b5608c57d5e50e8b43c8d000,
0xa5d18739d162d6a3bd897d19b37e34635e38289c085bc48da78d000a62689a634760789b1799b631,
0x942989d11b6bea86ed002a1350018f644ceb1d8d40d58ae9c37dda808619a600099a675494e59df6,
0x314d4a1e868d000361c731a84276a0274004d573361c731a905c1b28d26ea5d1847dce7455660d9f,
0x54d8b539f654c0046d2899a6762d4e9a1f57da85625539f11847e7d5709d5cda28d2bd7fe2527400,
0x7d4d895685625735656243de4af9aa69dc36e80c6f89cb19c15309f2740057297a8ce1a10009ba66,
0x725355e6391f07b3b09d001d88b40d4d4004d50965d539f27da11ce7459146c9d9998ba416575d4e,
0x65d539f27da11d16451b4a26699d8b53a687d685626345d2bd361c7a6a9e70a905c518369569418e,
0x221c25e8da54c0046290595d7b0e870015c739d18d0a96ed74270c93048d3b1e566e550009d5dd09,
0x4259754d23485a46f687571ce744a96ed912711b4a26699d8b53a687d6856265543db45a8ec87686,
0x9c11b4ce8c64c4a1fcd18740099ab353957565f6a94c962d92651c1178ef29a52624cc5fe0687400,
0xa5c005961d75e1d0026e999676754e8f5f49540048d212a5bb691bd2700d70dc96a219085e50161d,
0x75eb9a5c00876970f2689a61f1d66c5f26d381605e1d88c483a5c004a134496a81d561591d78c483,
0xa600099a6754ab353957565f6a94c962c8d7959b019c2a5c565626b9a8c81d58d82992726b44d40d,
0xa6800035c3725a8864217940551d4ea61ea56698001477e96a51c005399b7a957562a5321926360a,
0x2a5bb27297a69d7035c36a219085e501547539ea566989d21d46dafaa04600191a6298001655912f,
0x35c3539c9a75470016475dd91fd5e3809d00046748e5275ad54d779552348687691bd6fd5c739d1,
0xbdc39a5c995153002704cd1b45e8c9c9971289d424e33991242d61656c0700c05ccc3896385eab0,
0x5a8d5391c53f49e55970a82475e5538c5341e0df6d0c074953001349a1340016d57dd94926d8ba6c,
0xbd259a03d70a545cead5296095000355c560d798a6381d4d95c15d52a54001b97498a8740044973,
0x79d8560cf836c7f281c14a0a5a5c004954a9a160896ad70c757084103e19a5c00629c9035d776164,
0x3dc22347588a3155d6a7fe12888004dd28592a88e961a60005cd59689e48c297591d77640d579ca,
0x391c5279562b1bb91d79a626888a381d5c2019f4a15893be220000d2087f70ce0345a85e19386603,
0x79da89a18aa49c13961993d9403dc2052461ec7523638796027dc82ad98c3b19395000950e5a5cd5,
0x60ce5864db03dc21f4755226851c00354e47149e5595f759d92b05e6ed838a579592300bdc3495c9,
0x62983864db03dc21f5530027451e6699d4e54d527d98b8762295173689628c225ab5c3725ca6a18a,
0x147460bc4b2664654e88973449527da1d54d47000d57155f5e5d688800689628c2ad70dc9729a8,
0x642997d5272f2851e1193407d7088754c00748e56a14d8640f7080b1d47d789481084a320d72b553,
0x6448d63e4f33814635f7950005cda258912aca30896ad70d5b7454e029c97299160cdb8fd5362996,
0x7265456d123f69f5c16d560d945a58539a86d1e40d5c165202235ec9198a03e1954c00739d194292,
0x1e47b0357058b27d2f49d611e231a5c0054cd5391c58889e57dd92b05e60d198a6302f02f70d56,
0x8094e235d17b020629c94c00074909681b4644df7e18da5d4e53d164c1334bd6024d5e8b8d118930,
0x66e02829927240d75d644bd3715930002667e92f015d7591b4001123f56a5c158364f44c0c030eb0,
0x1551535e997fd30000d5391c5279562b1bb60e478c1794c15b746506448d63de53398d7dd57751b4,
0x45e73591d72748251c0051d53461305cda256512ac95b7454eacdea645334bd6475dd90155e7ac8d,
0x1d5259a29700285624ef6d000629c9035d78e1640bd258a6681e03d70875364ca5768d8d55300270,
0x99a675494e7da1d62da054ce56d1f4019c2a5e984a125aa1645863a54c000f07f38298001d78e164,
0x8c40d581617253c62957641eca5c003950965cc146d283826762e68215c27d47ba15893b0c100147,
0x7915d55d361c8750ee5e411b561c8a87e1f0000d7258a7d5f6a1589016bd7bd280d5c16569900238,
0x53cc1a5e1f54c009c1179cd61a6e9900267a661f9a0767087287c004a197655c07065393835a49ef,
0x538d7381a91e57c8e07f3d0c189072659a8919cf640c1001185ad569d2475e553350f436970a6666,
0xd5391c55c49e2b1bb60e3054e2257c5e5b9d6765198a4bc0bdc35ad567265945d25999b599e68,
0x7d1605913c495570f2b335c205e21087c00350e365d1b4a26699d8b9a14e7d685624c5a19b574153,
0x4d420ad953001c97298e6124e78431a740045d475ba744629b001527d98b628c872589036ad75dd8,
0x539f687d8b3950a6d0ac1b5bb7d2a8019c24a2680f07535c9d89571580db3d53c55157792b32829d,
0x65a1f55d90791f853a6663670488c59c44a1700049d1a0f4727614eab9ef0161f00153a6e6699d52,
0x9f5a46f5bf4c0c15cd7468a3054d6b460bc58919ab62b725ca171bb60ea836cf51f5c0708a02250a,
0x70589015913b1eb338556554454c002108737d30001675a112304006b45c9b9689545c0027c48d21,
0x6b8005114119c948c21f0027f5b55fa7e58491b24c1c21ec758e00d70dc96a18a65a047d5f67b292,
0x1ec756b80d4d6385e5ae001c37258a659f57d9ec73e856259114dae6a0ec339e187da91565e7ac05,
0x391c5318fd5c158364f47915554d096458b7b153001534611f5a98367e6b6ba689a5530026a4c1c2,
0x2f27f465ae000c19f27d54d6b4611c2f1199fe225d0d438d716458b385fc2185e91953001125ccd5,
0x60d9f14de104e308beac0549982a024a992591d77240d954008895f7653b5905e95a1f00118471fb,
0x786500355e1381363dc9989048c2ac6501580a1f0027c9f5ae5ad59354e4714c6401566725087d1f,
0x4e9e66a1aa5355300256591d99495f5fcdba7400354e4714c627a1f4ad264dd8367c535596475dd9,
0x625e37d2a80199b955679bd68452716713b87d5949a1e58a9d178e74298a7240d2ddd70be2e57ce1,
0x7640d015c357d5e7adaa3e8554ce550011c2f0bc0026754d5b549ce74456acdf6645575621d3218d,
0x642c56e40666df53b6856e40070876338dd64c926ec6f0e9dd1bc009c673464bc566757aa77591d7,
0x9ca3319e2f8962b1e46f03dbc69db94545324a50925551d8dd1bc0063c4e338dd78492248001c924,
0x57dd98b82f70daa485ca68aaa24800384db3d53a48d326a9c3035d7761640be7747a2e9d469576bf,
0x1bc004004a48aa82a1bb6e4005cd6295492384db1bd1c2f13a465e49fd578786f001597906f1bc00,
0xa4964604bc9dd1e55a759427363cce635b9561f70841e6f1a748d214cc9e14c4a93ddf4384f6fc15,
0x1d4ca954001bd6b470bc4667f8897358a1e24957384db7913a1bc001bcd5391c531a2257dd976919,
0x7d99b01a1f829b21bc005cd59689aa7a933015f47ae85084552751435e7152049586198948770878,
0x391c531a3a4b55660c5367d619c650784c835d8da9a2f8c2ac6ec99056a8481f7795326b157015d4,
0xd5c10d194785271b4757092303dbc69e1f0015b739d16446f4611f5ad2f591d77640d70d5e954d5,
0x4c1c263e041ee4aa48277048f5f99588e230011847d2f5a98367d61579d6a59c38a17972631029be,
0xb13000197644734ca4617a55001618b82f70dc96a22365d914c9ec1798a91a1903e230010939996,
0x759d97691996124604bc88e7747a759cd7895509399d34c1c263c7c1d9a19450e8e22513dbe035c3,
0x2ec7a486256886f000d5391c5319305ad182f27f46530001123f570560d93d1e45561f57e7fa7d6d,
0x385221e8bb89521689300014e54e6e9f2709f46f4c1734496b5d1182f0e335162465975c671488e1,
0xac16157a9672596651c14269265e534c89e4c000a7d6d459530016b460bc466229c574588e324997,
0x5cd535b622459195a8bc87c004612f5a96445a3a5815300130ac973354e4714fd5c0d93d1534612f,
0x6461f5ad18470bc4667f88a715cd7458a1e3209255d8d384db1e93a895f268aa8485222ecbb002b2,
0x4c26e5a2230027c4611c9f4bc4667f8897358a1e24957384db7913a4c00099a6e9f2709f53056dd1,
0x7662e5902f09d2a7245280a0a64aae000d58e55f768786050da84009d5599dcd5591d957ea00016b,
0x1e10d22caa93ea0002a087aa158aae57ce136e374e9e66a9a8534b77263f629158645e0229da8000,
0x26e59e6f8f55215ab37d5f49c67355d588759b520c84518d672a778d3ba8126564d53923927956,
0x5585367e507858f054ce636a67deac6ed57561e57510066e0a80a85b21b2649c92dd4d69c576f2a1,
0x558e136cfa4e9234c9aa70ca86eea87fec2ac00063cce635f7084150641e77eae000d5391c531983,
0x6a9c32a1bba00b7aa0ce480941489919df78bc10049e1ae40047ea15cd59acde44bd647655eaba50,
0x56dce7459188ea04c2b0ae4e431aa14845769dbca80005656224ab3792ae384db9413a555234c8fa,
0xa480893e2c13d834e69f001093983d63d957b25092944084196f02070c232c9a777d210d2aaa8400,
0x79155492581d478701c237c9f66dab7aea165d911cdd1511ec4ec2005dc31543d27a04029be43a19,
0x8895f759da8e4bc6056ba7d190026e304c10027c9f4bc464bc001123f5675b5709f158364f49f69f,
0x579e18a03470653a4a9f001195cd6224912384db5ad1c2f13a1e9e6895aa6892146400354e4714c6,
0x1d60400228a49c10d2b00012f5855ea59c38a24a5f9d3685a9482a100197645ec62d324bc9e1b561,
0x99e0458161492694dd798b6481d46f0029670dc9629967b12773c539a5a878604ac15e4dd798b648,
0x2ed4e1bdbda80c14651847d6b449735a8d5391c5318fd9ad565c18367d58364f47929f424e663ea1,
0x46d479cea86ee7216e324640099d52a9e694a112001617fd3c5a8d9001125ccd5714c63f6052ec00,
0x4a18b1fcc8375897d19c971d00897e948d90027046d479cea86ee7216e32810009b53c4926c44a70,
0x402a80f19c7417c816318b579920001e29137d7081400580d9401195a94a591d77655e81152a9df6,
0x4bd2599d529a1f679e1d62d8a09dbb6d1f466e48a7e311e605364005f5797607f43a050f22da7c00,
0x45e735909d75dd98107f5796137625b0153000d57155636666ac95336400538d98ea968edc3591c9,
0x8ca6c9b55d7642f70dca6aa9f00285626bda4400a458570dbe0800c75deb0bd9b8c9140f24800270,
0x64d143399c655c1980a1a800070dca6a9ca002681e6691e1131ea48a45f47a19b450df341cd0f18c,
0xa7d284956475dd98a95ea81c36c1e76a80a6f9150dd2305a4f279b000020031be7ddeb0581b6e99b,
0x4519ca9d28742680f17ca81aa6a123534b7725ca62a054562d27978971b0001c37c01ba80007fe25,
0x62db0384db4e9236a9c3081f77aea066e85625b443d8a67dcd61584780d9001566c0c8625f47a19b,
0x4f157acc207ddeba819ba1589a44ec4d43c5e63954c002ecd95cd5968ab2539e454e6754ab37da1d,
0xae400a59605853c55d6aacc207ad9b6c078029be43585a84004d5798e638035b0001c3a596058525,
0x591618e95300268a85c9629b47d19bae6baa61d88e179a84008b6395e6ba00078029be37d855c10d,
0x972680f1865f0dd61ce7279238e5596aab37a2a06180031a3969eb97c23900174355c55c553a8525,
0x278d79719c54c00384db4eaa100186360e136e5bacde47a2a04e9aa48d86001565c4d7672a74a1d0,
0x42586001527da1d62d53321897d19b619c572973565cdacde47a18aa801b6e90a6a99348ea155971,
0x725867d685624ecafd798c69758509494887087cb040075a470889e48da76f00f15e46afc0062d8a,
0x75d856f80c6c400a1691329281d5c0656c5001349a1574a12565d614269672586641ecb0c006c2ba,
0xb0db1aeac1afc3b5e5f48c697a1589584e5425251edc2a790900078b15f57d21d6199b725b14342f,
0x38cd4a859762d234a1f56a9c39a2856263431420a19eb7419c4240055971350f4369745c0e4714c6,
0x4611f9d0d94267045d1b9cd9754d74586998e9643640038e04275530026699d4e54d09361595d1e4,
0x89909001264ad5968ab3a7e25a5c005f5794362d1e1b1000d57169670ebaae4781e52b44d7d42400,
0x4ae32565a2791e88949fa81606a14a51062428007fd09a5e729d13d52557acde8a81a86a94d10862,
0x10a1e0d044ec81e9264ad59acde8922a0729aa2dd4d428008b5783757a701c20f4e542abc0f926
]

private def ch_2_1 : List Nat := [
0x5494ea323d7da689a5f48759b4503c67109a9dd05f10a355c5ae9b11e12b34239815c3b214d2dcd9,
0x3810e5c50d000c8625f466d091e2ba8e03ca61005c50a000df43570424003666e999679bcc199d68,
0x5110400078a46bd425f5a361d81400549647d9258758b9a10a43478a45097d19b42800aea382087f,
0x369256cd709a205ae9b070dc96a5867d685411a8125d2424ec211c21f0840022461d7a7010465594,
0x1e9592f0c1001c379820a85eb471593b000355c531a2257dd976981428c12ecbc5c56e558d4964f4,
0x48daa3d000304bb249745b8e138cd44959762e687d685624c58d2867419c3b1aa4852368aa1895e4,
0xa9c3c672377417c5e0dd5e9c07087239504791575654942800a849f53104000bc566b3791e8a86a0,
0x1e90a5d2917d19b342c861959acde8a81aa1094d748005252955ea179186000c8625f466cf45a114,
0x701c227c72395860010a619a119d59742b35f178080dd7dd7a70aa01c9b4428006a9a8509f500078,
0x14b42a7f618c8625f47c19b2bd14736a762946394486f9047043539400684677414c5f1783757a,
0x66d8142478895a2681f539400384f574a25689a07d5c379935a84e55a174470c856589acde8a80e5,
0x42a251e8f4521891e0ceb1484001a26814b7d4677990a002683955f249d976a2e5a23d0bdc37d1ca,
0x7e6a1b09c348daa1180099a67538845cd62305527da1d62ce54a1255b9647668c57d5e9bce13eaa7,
0x1bcd92126e9f27045d1b9f56e2ee8c87d2c591d77649d2087f6f54e57d5e374d8655c0589595e9e4,
0x56dce7453064559321e4a01c3a85aa48c6f0012c45d1b5656475df91fcdd6557a7005c000fb1185c,
0x8c9ca5e46f0006f2ed2f591d95785c56d2d1bc00588922ec003d56f3e86f1bc0099966210009b85c,
0x725a862a19304001bce3351975bd1b488f5645d12ed184bd59579d67e07363646314636f04a1881b,
0x3055b591d175e50646ae6f63003583728c1000e335197645d15bd5e489f87b258634c52e9bc06dc3,
0x1be8c5a4c13d56f350d756dce7453064559321e4a01c3a85aa48c6f000bb4611f4bd59559a25b12e,
0x1bc00a69d7766b5644c8635f7364d75555e9412fab9bd5880d70ebe6a8e500280155c34cdaa36400,
0x9d0d78106f0015b88cfb000e3351975c56f46ce13d56ba8cf40006fa1d5c739d1564e538d976451b,
0x606807290a001773ed175ad6956d18878bc9fcfb0016c5b92e3ec001bcf45dcfb45d6e591d94615e,
0x9dd0aa1d65afa9075d599d5aa70ce1201f79cc0d116808dc2135e185e10a00092384f55bd5d768d7,
0x2755357ca81b1ce16d62385314815c898b770c0a6f9ca614fb0016956dce74516645605b0c84bd8d,
0x3ece3350f465d6f46d69645d145a845b0f54bcbb1bc003ed0a45d1ba312c9d1476f56476597aa1bb,
0x35cf5000e3351975bd1b5a591744f43d4c15c4fb00287570f4000f52ecc14bd4e5b116304001bd4e,
0x51cc10016956dce744c16456f320d7634d9129f79c559498bc30400a6d6b460bc588929c4f53096f,
0xa846c001725cc6f6b521691bd3ecc1a1d77a68f4739d1566be395605894e4b86f000f54ccc14b274,
0x5edc0794a31b00045d1ba312c9d16475d97aa1bb209bd3206c6613148213690b770e046a96224923,
0xab6307298330400858d71b16956dce745d446a0d6455932118470bc6628036562248c4728db66e7f,
0x83c500581b66cd28a9e27959f0be2b0e9e10d9c002c768ca711b00070dca029be60c168bce5001a4,
0x309bd308001b0d43d8da2ed704611f4bd59559a25b161836254bac05a58f73e51304e50801f6f9f7,
0xa6dbd5b9974611f9d1a49cd531b0005a55b5adce7451a49d18470bc646713218da028b729219fda4,
0x2f2223080045d1ba6dbd5b9974611f9d1a49cd531bc001bce2710d3a89965bc6c5d0d435cc245d1b,
0x6f5647659757d1f54da43ec0034cfc5c0d3001715ad179d16e3d699350f50006f591618e8f500118,
0x538d7a01c9660fc3199f786a68c2ac055e58299b428006b48d48e0a2b19b794fc0011746e74a3147,
0x400c6435b96f680265c3029beab81c789a748d212798393e2f0510d0011f4bd8314d6c591d94595e,
0x56dce745d4941913218d4295f889d976a925918147a779d673435ad48d2127983691bf8c25434c00,
0xaa09c0351b325696448da95d4321e5634057e8fc649c472405000d5391c5309563d4d35c8fd3ed69,
0x562a49d1af01400014d831a90558fbac5ba47e50645a740d9e48c6db1005001ad48d212a5bb691bd,
0x388e3014005dc050140065d9146cfc00172389c483596562a49d29938800a69d701572389c483596,
0x70dd3895a16a520118000040200c046d9b76e281a0a83118849ba7c9c27d1b0d3a1cf4739d13f005,
0x6ec9c3248d7dd8d1b11043d5426ea5118005c9693a6a526c6c0011746e745859570273a657a1dab4,
0x324e92349b795f7a958d631c67303b615483ac7f1b00038ce61196b562a994155558d86b523484a9,
0x6b4a648c6c001587a94e1b0d83fe905592d94271522ae6f4811b0006b523484a96eda46f5bf27083,
0x2089d4bc5e94858704a62911320c0045cfb578f334c001b11746e74a315e6bc7f57cdd3e0d8655c1,
0x55cd363483362905591f94053b1046001ad23523484a96eda4a95bd7949b20e0a2046e521243347f,
0x7952018a32018817760a1c46c002873d176739d13f0465d577a69d7766b25446c321034454e7d9ea,
0x4bd2d14d8367d6475dd99c5e18e95e1b1113c5701b00087d605454e7d9eaa99578c22fab12405499,
0x581574908182a0226c6c001113c5701c400319001b15f889d976a925918147a77436759cc6c0011f,
0x4389347964585d98e95f1b0001b1ad23523485f72b09e6ed83691bd6fe309515f4bd64579d78e871,
0x9d0fb591d96bd5f1b00056dce746503f18f3398d1b1587deae6fc8d085bc319a74853360d8515630,
0x2d1c04899534c0045d1b9d16165e993995f765da655c18b963099ce0bde75695145883001751b117,
0x1ce56916545e70802f0b9f78b98d06d6178a779d67334e386c00d6f5ad69121388001e4cb34476,
0x188f37e24663408345f16000674dfe65ce9000fcaa4e674e4a5f8f30011e9dc4f9d67312840380e9,
0x13e734c6799d6782cc006b523485332785e2b183691bd6fe4f8c229950160bdc356a2c6a516544e9,
0x1618b82f70cf3644b32cc003998f6564a4897e6a5d33cc0065d224c8622785e43a4f918b36f885,
0x4c89e429a96b1c3439b01e4b3001d35f17898d0a0019764655489327e09e1798d91885346636b0fb,
0x626a4d174d7c3a4003ce92704e20015f889d6765da58d8138a92704e92ce779d6733ece665522,
0x788345f8077924d7754e0aa117c43d3ec0069cb16f10a000e94cd2269dbc655c00c07691a31130fb,
0x7cddd53821801f126c3d31d0d001f8634fb9c631029be05a2f8b10a48d332786d6a4b291e4e785d3,
0x70d9f79c276ece23ec537850d02a31ae979afce2001be05a2f8b10a48d33278b291e4e7883401de4,
0xa9df7c5840d0cc7919f539dd8443d38800795f30ee0f80878198d026d9279e350bcfb000c6a5a3b,
0x389ad691bd6fd234ce30059852786d2b1bb91e4e5e6313ec8d081c38b1a92c8f3029d37897e01e4d,
0x8be2c01cf367ccc611df18c0891807001e177434021e47c54e0f6113cc003998f942515692445951,
0x579da6122e601e10bc6267c1179e2c318272c1a46f5fe77df102dc2018110018f2ca51939e20581b,
0x2786d6352445a47545798c41101dc30829606dba690ac6f6303ec070000a6f98501c07000cb36905,
0x58d293c9a04400118d5391c5308f55586c3f483560b347d2f60d618e96338997645d1489327e15a,
0x31462154ba6f22e06dc35882c6f9e77291f61692705a2044e136ca3281f30440060e298beac6eda4,
0x11800579d6765da58d16544465656b0453204400460bc2ed629c4db8b8737082f5edca118007e18d,
0x8fe4512c856f0ad63ccb20c00634c52e84a6f1bd06dc3729aa4863f690409fe371b0009ce719d4bc,
0x58a771186c7e1592f083082ad3867f1ea0c89535688737092110da7121e21b00070dca6a97f5edc2,
0x899a203dc248443121e21200065cfc7451b4895a3d15b35155044732ec6c36c11001184bd6b1cc00,
0x8fda28940a6f985385a46f44a35cad6f1e203dc202c6c002ad114af75dbc3842f085f7564bc1ea25,
0x8483001595adf7ab9bd4cc21035d86aa185e0830006c596be75daa70c451b00036c4870dca6a921,
0x489936e9bb2a0d75565020dc36a923485332f883002ad384832f27f1ea254d5a25e1216a9a78620c,
0x118bc9dd595ad64765f7578d935c6c001204888364dbb118a89dcd7579647648300092a40850006c,
0x568f4655c05ea1c87d4e0440056d8d739d11b1181cd595ad64765f7578d935c6c00162214831b271,
0x275472ddc318a261085c0001138cc85d46c45d1b1bd6475dd964dbba312c5789d1fc5c564a8738dd,
0x6a9c3376c2031be656c0251c17cc398982123ddf92c1e1700039995b01c08957a689d34c5a11b000,
0x1f1bd8945219df31b00045d1ba312c58597566741b27e5909d51c5c739d175dd96f5204cca81fd5e,
0x12000481224cdad6a9c31b0fa5565063eae6f4ce035d764d8d0bdf28ac671b0002a2803399570076,
0x8946c2ddc310848001622146c121c36a8424862568848002ad2dc4575cfa5955536e5063cce63448,
0x894791da455f9d36b0d1635a66f1f70846f001aa10921895a21b00056dce7444847c734b5a25849d,
0x942612995508a631bc003e955942513d02007dbe42df722d8d2f0d11e84f89531688830011f1cda2,
0x489957017a1d9d3895a120c001b1c3ab46f214e120dac74d7c5e9c0915955f932164db3d165739d9,
0x831b06f70dd17e0f406d8d25251554f6249564606f0001f6f9e234cb4894d16884f4c49400120,
0x3f1d1489f81b1c36341b6f0ba12cd19187911dbe18e254789311c00120e61bd8f12000589611cc83,
0x17c0006dbc1204b1cd5e18cda9198f03a4d7885f12c00214463da775784b001d98b82f1200012197,
0x76a2b58c624592434551601e7a4827705bb7f8a00ede453a003109b18c00558e560e518a18f578da,
0x568f456d8d12dc3729aa485a28940a6f98518c469de789ea7912c004607317ce136cf6691bd579d9,
0x69f71b000214469de789e67a9ed957046b385a48c1823d8f4596be73863001973f1d1489329edf8,
0x55189f78ac1a041a4901e18c86b704367943b3e60f55010000e03e9802a5bb9309c140f09008d,
0x40e03e86c600a96ed8d931f714021234de77df16101a8249b73da572d8a661151b0005a5544401a,
0x78863460735f86c3d1ca17cf65555e9285f001ce7465092d55559633d9761a92e4da2f544127a94e,
0x45924545ea53a0f0ec4921de585c3aab1aa029be48c100400070daa48d214cda26a4b2895d3029be,
0x89410481224cd95704b56f8371422a0bc268ae4c68d7e74c10001ac154628ae32035d79796303dbc,
0x7882f8c80b03dc2068003d8e13ea873d17673a5006810595d792c0d25dbd5f93168dd30400047da2,
0x3998f17ead12010040001ce77118630015e040100015f4611f559a2942510801f6f9f70581b6f22a,
0x56d64739d77655e1b1c36a923485a29e67a8aa7b1a446002ad035bd3e8b7b0920488522a1f31b000,
0x5786c70daa029be48ebe0ddc136dca1a0a0614e1690a36ee307cc32229e19401204000214469e010,
0x591ce745d7942ae6f630035c360daa72abe01c003998f17ead1201a0c8000415b591ce745d77662a,
0x6a98a5dabe719cb58c8c12524040009c007045741715820c479c44b18c464611f68a25041560c95b,
0x1c1dd0c80056dce746b3941ea6458fab9bd53cce8ae304058d60df7084100342f75c11001c37c5ca,
0x7dbe1e90b7ddeb058d26362a8bd9f58d83490327f44683d091e01a0006ea38ef118001946d91c74,
0x83e112e8b6510ab649f3721aa02923535e230c09700e72801a000e33994f63df67aa510695a3d020,
0x63e308beac414170ddc17cca011c00ab448069976458b745f87d95a3d0206341b6e9bc53d4e314e8,
0x8c1e10c41a000854611f5656b559a289411069c379daa029be48c4774650aa411000f4395ca94583,
0x3d1ca614e1691bd8ac0f0c24611c0038ce653d8f7a9e43d0f6728dba850b55584281a42b1bb1b64e,
0x8460f2e8b6510ab649f3722a16a92312c0070daa48d2168a25029be11ce306974068006458b745f1,
0x5541b6f0b815dbe945e21411f180649341a001976458b745f87d95a3d0206341b6e9bc53d4e314e8,
0x6fc47068003867f7f05e21a461700006aad3844b38ce65d14f63dea790f4082a136d0b3d9f748d1c,
0x6f5845fd7b70a309140f071df0cc120e41893c180001a565584611c38cbc6458b171adab521689a4,
0x85bcaa1f1629c62320926dcf69544154d7554ad94240ab9bd614100400056687461ae36dfb2f1a4,
0x2305c0009b2b94411c006f62b035d70bc33001c36a92168a25029be062b37a94f32101635897dde3,
0x44000441a56dce74591042ad17159a1dae04000acdea53cc84058d625f778c216f2a82bc47824c4,
0x7adf7691bd06c06709e202c1a000d5362873d176ad1d15ad1f645a46f40d75d635296438d4f561ea,
0x4de69180006458b745f63d15b53cfd17c000695b739d11701a000e33994f63df67aa513d02007e96,
0x9adf49a86331900aec1a001a4236a56f49b0ee0a18c007163aa5963591a46f54a035d85a9799ad24,
0x2712315da76f060000480455f4611f5ad5617c1a560e33210356dce7458d625e3181764455753856,
0x78413896308beaa029be2663a61563591402609542463002875d9774450355d4e15a6b7d26a18cc6,
0x714c214d835ad56940636b5a46fd238c09e91e545e55f8e9635914a4dd6a9a26b9a463000c64019f,
0xaa1f1629c62320926dcf69544154d7191775c4d51900040d11400c019000560c86358978c60354e4,
0x918680015b745911906347d216b4d831a9069dbc390c215c63002b37a94f32101635897dde3085bc,
0x8962f029be0586c0022e92ab00b5e17786d69d231a40047d2157dad8ba4a3182d69dbc788570c00e,
0x9182a0c22e1cc003199f1a55f8ec6f48da7429bc8b0570c0166fa46038690006d279e1938341bc00,
0x8b03467c74235f77ad8d11a0226d0f3bcc31a0007e18d3ac931cddf2c80b86a455f17e4a8740000f,
0x53d5863df6791ea568f4354e4714c25ad569446860c6c1a5ad691bd6fd23614160d5c12b06d1bdbb,
0x8c0160d5c11b62c0d02392a459340b0a9df068000401a70de718c686445f7456b3d0c20400038ce6,
0x26d605e4d0492381f80e0006f48da7429bc8b0166f9e00b00e7683491a4e0880e001ad691bd6fd23,
0x9355f02dbd08830692478c9790380070de7068c667c0e8c22fab1bb05c166f9eb02846aea0283ebf,
0x53d5863df6791f89458d0391f57dda92824704230380060c0e07c1b6f9bc788168bc357042392a45,
0x2dbd319a40900047d216b4d831a9069dbc390c215c1a001d1568f456cd5391c53096b5585f3f4e6,
0x7ac6f2b18d1199f80a0f3ac6658093500340002007dbe7dc1606dbc8bde215c357052308c6f9159f,
0x7d9e4091e70d0c617d2327a479397908e4a57d379a2690900015da76f05f001ad6908d6fd238c1f7,
0xaea382a83c4a95e1c557581240ec7e424340015a3d15b9ace4714c2aa4e360d6b55a5153d585848b,
0x9a2691a0005915e189d71c47f9aab910498504660003c4aa6a591d70ec7e424630001d0282c76a4f,
0x1915804d008c22fab015265e50d1be6150618e6b55d6a4443400063ae8684a9647655f19a3218c00,
0x272475e4341715804d008c22f2dc9918e6b1a12a9a96475c445114d504bd0d00055d6a44463001c3,
0x625e364c346b5a4235bd48df77a4ac560639ac689a83b80a0a26c34000c671d9f17d83785236109e,
0x635891800e001ea1914f38c34000247383440d4f561ea09000a1cc2198005ad5614e5063ea93398d,
0x2b6508feae6f576205d758d64528110000e6441a1996b090d5360113d1ce6b5232a5bb0d15838cc8,
0xe33215b7398d626b3171c37dde3405aa085bcaa1f1629c62326b8246826e6a73da55105535d55,
0x225c2090006441153d617d9ea568f456e6b42cdb3daa91a1559453722ce16908d6f5eb0187d70811,
0x70dca6157d6f9370b1da5784b0014f585f64dd8b42ce663e51090e11417d6f9ca07c34001a46f47d,
0x8fc0f9182a182926edc128c110002006dbc83cba0ec49795442ac640009ba49c1800a01800012ce1,
0xd000045d17e15a3d15b6366b36cf61a1559a83438cc565d8b7d94e844e812dad691bd48c6479df1,
0x7dc8d229080d000568f456e6b728680342075df706dbc03dc202de207c2e76a5163cda4155e1f537,
0xab9013205c8c18d625837ddca0859e7c6076286e7184b001a46f63060c34745ea9419153d8f3218d,
0x8bcd167d836703248dfd13046979091f832000e5729795f62dafcd217000739d17aa506454f53aa9,
0x66daa95d4d1f97076c4f0010b38ce653d6163df64a9379445c0801f6f9f77ac500584f6341b6f0d2,
0x844e813de7729838c22fab1bb05de526e0f66dcf038000801b6e9bc83cba2e54426cab659e57219c,
0x575db040000400e5891847d6b565a2045560d04b568f456e6b1a26a0c9976458b7e1f66354f538c5,
0x370df66e8e1b9cf31c9f701601da250440065d8b4a13e7da6926d4e9b0c73126d6599b58dd77647e,
0x76cc7651c15cca244c34000e33994f7d8114a12564d6111a2583eb90c8009a66c9b56375dd91f95d,
0x14f7d8344a12564d6111a2583eb912c009a4119b0ce9b59358dd77653e1f87f5749b370df66c6e,
0xab1bb05de57cc100c84baa1284fa6926e6c9b56375dd91f95d340ca66ddb65994701011d56089432,
0x9b26d58dd77647e031be574d0328a7795f366ddb6599470501b196012c0070de7729aa60d238c22f,
0x121957060f578a15cc78381136726007c506f84f00011398ce0d18948ea06a834002a84a13e9a49b,
0x655c157a53284e06726007dbe1401634a2f269837f45c0004b53df6791eb0d12849593584ce11a25,
0x791eb172699b26d58dd77647e574dc37c6e66dcf76d92651c031d601d625170004a12564d6133848,
0x4fa699b26d58dd77647e574dc37c6076d9b795eb2ad4e4044f00196651c0405601d6251800053df6,
0x9b21c83e6d5f16375dd91f80d574f7371784d64708a521608e702325e8771e9060c80013c5caa128,
0x325d171350d7a9d194a16375dd91f87f574f70c8000c8207dc1b6e84f65d8b4a13e7da6953d4e,
0x35d5e13c002ed1847e74559a20c9a4305bd8c18372820035d77dd6306dba9b53c9b1611a2a84a032,
0x8717d5e2371800079c20031be7dd8506dba7f6a84e93e7cde42ad4e40464001284959738ea7591d9,
0x18000689a438464181cf4f99baa1ba7d1e306dc3539aa80123a84600006029ddb66de57d020539ca,
0x191ad6912118000386371e864000e33207f624f7181216a9c3080447dea006dba53aa8405c84f996,
0x819b1b9f77551506dbc15c690004f9a66c9b56375dd91f95d370df205bd1818b7d94e870f15e22d,
0x574df205bd1a5a2690e1a85236a9c33b020031be7dd8506dba7f4340d00047d215b5ad6a9c3524ec,
0x705e210c35b1a2a7f499615390c8006b6ad48de74e8a0706922855e3e069002699b26d58dd77647e,
0x5d1f67918b0d128495611a4e1a85236a9c3080487dd5ea801b3d8fa6256475cce0340c6f5be655c0,
0x35e105e0430021c9b26d58dd77647e574df3c4816f5788b4646b5a4484340015a3d1340c8db1814f,
0x510ab7cea15d9775954a1bc0070dc82d86d001ad691211a4000ec81125d8794a710c4aa9d4418000,
0x8dc43a9e015e0f1374727097a1d0002d86f72c0c6f9851bc005d96a6b871001d77616359043a9cb7,
0xf1374727097a7419c6b1e55343a0d8b96ade177d9f02607895856f82c769dc57483002a17297d,
0x7063710ea720d787419c6b1e55343a0d8b96ade17c5df76d9f0f5c202607895856f9620b1daaac83,
0x1b5aa48d21688711bc8375dd858d6410ea721aa11d2015f06f001775954a218001f87f1d17729880,
0x640711b5aa72e4461483001d7761630bc4346632640715e46d72daa1d0000d1907188c181bd1a4e1,
0x73d9b1d0006b8bb9d1561d07e1140c6f88312dba6eca7ab14473d832a19b10e0791da71952321c00,
0xb61d0740016221483001a221e875d977a42741d07e1fc45031be44d4d20d8512dba6eda729e07,
0x8c82775c7e1fd131d0005f1783c4dd1c9c25e8720022d91c0a6f86527a2fab06a0ddc17cce728085,
0x1d1c36a92321443a9c72871d01c59c6b1e529eac0e94460cb972a077c57767c3d785dd0d9c11c0a6,
0x204607608c1ca1c1bc003f9c6a9d966413e21c001d0212301e87072760816f419055df1d000181bd,
0x83d8c248003520e5e0890008a234cf39e9c2a474000e3321016246f20d1847d5668a5021c74691bd,
0x39e0822984942490480b77c12000831951855a5091c892488a234cf39c9c6eca924c007dc60311c6,
0x6f523485a28c0930d0127dc92225d8204c47198c04800085f1ab40d75dd858963225185916a23486,
0x60dca2b8006418c31c9d001aa215232140083c8a250000d08a2062d19093000c47198c228006b469,
0x44cb011444534b0001f1728ba6157d6f94d8c80a6ac61895dc0b0b0001715e1d0671ac7954dab0b6,
0x141be1840a772250b02c000ae2c1ca37583ab1e5671d097187278e72b800030446fa4472d852c800,
0x590861aa2f60dca72cb60b000260995006a0007e1fcb27c4ba2b86a5de2f44d4d19480299ab93e32,
0x8fe01021c25e17a37408001d758d641a88689c0a6f985729cb2d86a00083461562148910c2c75d63,
0x1840010c6a1f87f2c9f12e8085dc80534858c8301854a591d99495e23cdd0200058965af885002a1,
0x6a923485a2020080021c4f87229dbb31c9b1840024881760890b0006f42c38461224080200076093,
0x2dcc5214008b4641900020d564606a0001e055df078007dc940b0084f8a76ede504008000712746d,
0x1c4005f178380dd221c21f08f001bd0641e9406a0d0712315485cf16a923190895e201a8577534af,
0x8709d20c002d885205d77616322461590712308631e176a92323e01a84835297135cb711d446eca7,
0x9a2691bd9762c12020216f1f11c4d6310fe7198820dbd0641e9406a55034020000344a7604723de3,
0x8048896269b5a20bdd75b55d4847e112206a8dc239e69494e0c09185c1200032739d17a94f5384f,
0x7bd4f5390103c00745ae6b469ab5bf70d2168818060009b26d0c8006f4696ba7f386a1569ca1ea6c,
0x895e6689aa484080000f9fdca1200d75d634f1645796e3d80f002ad1f5c0708a32800f7c58b0f406,
0xa599f60c2f3d1ce942b703c0002159a1d18470bc588bb36c185693403dbd048691a0e1a844f1e94f,
0x47d9f60c128be5105034000e633964765936ed5e57d1d8ec18000390dde18bc13048001215f47e3b,
0x1229657c3400018655c1a495f47e9670d83029be0dc358bc6a0000f70de7029be06195706920dd5f,
0x14f171e47ac357059b651db17000aa193339951d9c01a8004a12513d9753d610d1e47a8f41a9e7,
0x37cdc5805c62df653cf18717891c2227a5248c8e17e329184c130001a93e171016585d1b6520ac5c,
0x568204fa0f29dbb7941017000739e7568f408032391f758dd77641b6e9bc1f80c6f95f575e247e96,
0xabd9f1bce45d9774445c0005317de148c15279f7252472d843184b75a944444a75c5e59719c1bc00,
0x15a3d0324fa1c3916375dd95f07e574f74257829dbb91c10279e548c172c62c1bc00171d19401a,
0x7dc9410c71391765dd1110c0015c9e48c710024710c612e96a445713c65c671e529c385122c0fc43,
0x48d7117d031f40065d8b7d9f153d4e10c430011f069d157dd9569630c86f001836146f74650086af,
0x94a3a48c2b69de20ac0021c7d5a9115dd716cce49705f279231f4000c93e185d629dbb91d5d268f1,
0xad4eaceb97d9e47d15a1b93ea38cd27dc01d42b001011f5d18495a3d072758323924757c2258c9e,
0x1e5f67a95a3d03258dd77647e57d098ea8e580ea31d891b9f40ac0038cc86242ba9cd7401710ac00,
0x6e84b12c007d9ea568f4080327ad6375dd91f95f5763a37d60a386e31c43001c3029be614430ad4f,
0x77c430004c0ac4353d4e20c4b65c5c0ac0038cc84044ba9c7d12c0035d005c483001d17e15a0801b,
0x17c9b48ce8279b397043000324f96375dd91f95d37ca76ec1026de531c2074596940210646d07015,
0x5c421abc1270577390531c5e197036671e512c0010d5a5a863746503fd71abcb62dd77510e429dbb,
0xc93e58dd77647e575093c4a76ed7126c10444c779576085d13901730e2c48cb1040005686374650,
0x324f96375dd91747e576523705810c000dc128be51050120019762df65384370df1029be6144b,
0x651db04000029c3031d77602f0b9da5e55f8c82e000127044318c4b6f1716cd7769e5c391232784b,
0x7647e575093de8e5c4c7a284300083040e3322a76244b4054e1e1577d1090c93e66e8e58dd93295d,
0x48c360549e7964712d715e10e7419c10c000f46e709f41d9893384c000e09719c12c000c84358dd7,
0x2783694c43000127041053c797d98b10c6a6ec3a0d9e10400010d575696a746503fc4c4085317de1,
0x649b276c0f001962addb7959b1700053df662c4c31e8d649db1300065c6a160006e9bb69c3a48de1,
0x1bd9f60c2b0b9be61410739e7568f40800f0c8e45816375dd91f95d424431613e130f15c511170c7,
0x76144184a76ed5a745e526c8c3342b001ce79d5a035d70c963040006f469360c671d56ae8349a269,
0x940740ac00358fe5c088709111f1716d4dd7417c10c0020c881283c7082b3fcd65c02b000492047b,
0x84872130002043b181d77d163538324055a7448c0b00062df65382b6b52310c810edd81855a7442c,
0x10d0110c0058dd77647e574df0b0000ace3321890b04c53ab37d2890f17135c2b001013f887209d8,
0x10c492043b75d630c957568637457135c4a510a76ede526c8c31c2b0002c0c9575696a745c63fd90,
0x511a910c00408c714d881b5cc07183055e177d9f08457319e548cac10c0004eac8c1e5054150002b,
0x708ac2357a80c2b000492043b75df458d890c8ce5696a746507a95710c3d6288c7086d7957a2add0,
0x5f10c0ac005586f0ad4f7d98b10c2c0c95a5a9d1941ea55cc4718ff62190639ad7d10241d230f006,
0x290d0130003121426c43001289a2690402b354d83d1d16b5232a5bb270c9235e50f03bad9d880c7e,
0x655c12905c000d5360f4745ad1a5bf069232a5bb272a864cc93388d655c11acccae0a110d578089b,
0x93a308b0131cddf18400319c706195701c1a3e953d060001ad48ca92b0e4174006ee0264c9b338d0,
0x181ad1a45d6fdbb48d211719333995701c102c390dc617448d390c92700b000f4080e47148d27983,
0x3fdad1a45d6fdbb48d21aa19310d4f33995704370d62f60dc58189c02c00539577d8324f06813d61,
0x71988185765c0d5184003fc5d6eea853df67a9e86295a251028448d184001315602cd6311c65c188,
0x1854e7d9ea7915a3d0324f0d57146813d61181ad1a45d6fdbb4859360cce8c1957043502c00358c4,
0x55d56311c6228ff941886298e78c69175bf7d10764c43655c1a48a1b195e345646725f02c000b00b,
0x35d71a0d53912513d64584e61219557e53a589e6b5230340002e684d12513d5a5a94f585f67a84c,
0x904e521e12fcbe4e04d82d877320662024001e57bc358bd83195c5938f47447413000739e7040f4,
0x6fdbb48d2164cce655c10dc391ac4c0ec6e11a6831d5a5a9d194102234242719f7141260c39000cc,
0x780159425107c1d70c12002684d26a494345686f584188965067d83655c104de004813001ad1a45d,
0x8e0680d034002a838dbba9c5d20c150014f7d839319c704c3b7d189339957069257d1f67d83049be,
0x569ea0495704800319c70d1ea0481355c8175d630c93c1a161180130015a3d134205d7761635e432,
0x7943b1b8469a0ef55c243ca5055007001560554f7d8136b469175bf6ed2348593339957043713046,
0x38081980f0ad970340b048d5360f45d9d16b45d6ec1a48ea864c9c53cce325f67a99570453234aa
]

private def ch_2_2 : List Nat := [
0x584080016575c7e771810a0de9497f020000040200c046d9b76e281a0a830167c9f40799a6721151,
0x2c000214e7d19a6250fa395a55dea020003c91153df46698943ccea3588655c173292574089054a,
0x7a9e45695c2866b3ac682aa714a40d0028c9a2690202c0c95a02d11311c653d887d0080014e55dea,
0x4800739e756820a21eb5600f0000d021ce56a880200053d4e4440e001f466989324c833958655c1,
0x151446a5d05f0d1129bd0641e0200029cac530150028e0c82c04c00569cfa226b26dbb1a0ac9c53b,
0x354d8675f4669893250f321996200803c12745ea5628c9a26904d573c9c61b554940156ede526c21,
0x1f81a0009c26d4c04800675f4669893250f055bb621e526c6d7308d1512651179760428b48103c00,
0xd8280029003cc671d9a7d03b1baba0b9be31c79049bb069795f5d844c7e090004ae326142775d13,
0x9d818b90e5859c99034001795f5d844c7e0ac006e9e37b5a72746d1094d2da3660d9f8bde10d5c1,
0x4992b5598512e4743978671d00d00057dd676a926050e671d098d780dc0029c1a5315f179d976963,
0x66989230211518185d4d3ada95f1d003c003199a7d03b66c6eae82e6f8c71e42b0d1bb26d4c27837,
0x9a4240015a02dd17a9115628c9a00f3fdc63119d621f403c00090e4714346b59d03c157d1e557dda,
0x57d817684b000781fa380e400675f4669893250fa39990b1cf26dbb2b0249ac689c53b0d000a3032,
0x52956130e340d5b591d175c9e1f9092a88b93c4e001587fdea7a231a82b913000a404b0e5090e400,
0x1e0757009f56194798e3400416704f57c5e765635926413c004992b17d859104f000ff0b0394992b,
0x1b87e574cdae8c776c75701940d0009ac689c53b13a8e1183b66c6e3358dae82e6f9cf454c7755e8,
0xa8201e6e999679bd6899c849a1489c44f00034319c7669f413e8c4f8249a5630b1d7764130ed9b,
0xa000161bb29c3a0e1cf569d102d111e42806a900680003c3403c005e6710add81e47f38c5300001,
0x132310628c65476700180003b66dbdae82e6f85306a8c560280680038d00a9c34001ea7a15a63446,
0x56e6b7a0e61a2a0655c19c4a10e52ba4dff0680003c34068ff4502c061b19c43c060000e52b7fd4a,
0x340683bae82e16039a301a001ba78c1b130005615b7a0e6a801b655c0025e20e4003fc2c09158,
0x9a66b0ca8958dd7764c71f95d649db08c00a313b562ae269e894ea006de2026450b4238ca2e57c23,
0x5684c0682d08ce34450056e89448180002c0926b1a2714ec4e0b4000ed9b1b9bdae82e73dd514c23,
0x7163aa502677026001ce79d5a080247ad5808c0058dd77647e575db06800319c7669f4061ce79dee,
0x3c00039f662c18675f46698943cc8339886641a08c0f655c1a495f5296190426034245680b03400,
0x701c10695a1da927a80b57d597194a4996103dcb12454899e516c2775cd11f85a770180017d5eccc,
0x57d591b54a499aa585cb898b61505b729e5201d76716474c26001ad675f46698943cce6219904d95,
0x590276ece664d7a3b9d36702d0019a624ee43cd23398866413655c0705cd0695a5e8761f2927a80b,
0x1e82d0b40052a770c80058625899a20b5d7201ca2d82e6320c0845185d426a82d0006d72daa0b800,
0xd5e66a94d3a4451140070dca6a89c514548859c74ca5591d71f88044c4e0015fa404872834000d2,
0x1e906168008b62589870688456ede37b43a19ddd52c4d1380026d93339955e9c1138b60bdd7031be,
0x7915a57011728ce1319304400588340d0009c83e70a761685d5842d1384e002774f45d000761e477,
0x6885b189955e9c110dd30d5be19d6475c0c70d436a8110006e0edbd454c71384e001264ad59689ea,
0x2050909800099f40d0119ca745253d569d15840b139147188a0f19c629e34545864c3e70a25898ce,
0x7aa2f8c2ac6ed5a05d937ac5c118530015f589d9a4a2e704276ed9564cce138005e57d14dd88b47e,
0x668d2044009a4115626b7a95a04400060110440014e7109a69061589adea56853001264ad5968983,
0xe450668d206000138530468c9c537561264ad617a9566895c56e25728e60cd8f6925107dbe0e450,
0x7adf766c6e06dba73c1a64d923bc330015856e6b7ace61a19d63e714dd264ad61559a29462507dbe,
0x4519b1b901060a773d5a02c11001ce79c4c06000045ce79d5a080330615f5884804400091490b159,
0x6689a7d0375f079742256a5a2685430980038cc84058921df41b8180001138cc8aa1bba9d897d19d,
0x624f043cac621e5718541b54d6a5d05f02b3ad2612c26000264995f5884b7662e121c3348276edaa,
0x71a26895d01b462689a16a9430cc006b59d7d19a624f043cac621e572dc61502b000266b59d7d19a,
0x16a258b5a20dd7c5e97837437001d0671a18854b144370019a624f043cd23b8ce0f9c26207a1f17a,
0x60260d13d499610ac337d037451cd3599c62954741159403e7098e5e907098000ec6e6f5150f9c2,
0x75dd9566741f8816f55f792723292b689a48c88e9489131c9f581c08947509800569d17a80b5653f,
0x73c9f12c9b6ee5a908250e400a38287d19a6250f0a00011828624280028c9a4260914904d3e58c2c,
0x808178cda2aa817001569d6510c9615fa4a57d2b689831b04c0019a624f03b4d2621992a9c1719cd,
0x5f956571a29165172a2506c1f025e2024001312657e905884b7662e424276ec7e9783d019bd3bc9b,
0x68aaa05c00561ea7915a56e6b3986863e739c53b0a02c450397d1e8a819c635d305c344dd264ad61,
0x438d7259be5541d93c17001144259c265bd6fc950189650a5698c5e554e793ca005043894410e400,
0x4058a1b9c6024009c53b4995fa41620d04b766928b848705c33496409daa2692a05e360e43b6f499,
0x7d19a624f043cc8665587a95a9adcf1a09b6ee712b13b02400024e33215b6258d7a9f478d5905c56,
0x4992b8c8570bdd72c87e098004519c95c7e1100c6f909341e22d144649cd12d854ac17000260259d,
0x9ace339868562717adf74999d6341b6e9bc5701742d9b0ec6e73cef75592098170015f588480d000,
0x79d5a0803405e8c091499a5630b1d7765599d0101f95d7adf79c8dc6741b6f2320c08e948090015b,
0x58225034000040200c046d9b76e281a0a83014079ba6659e6f5a2672115113c0d541f662c11025ce,
0x8024524d558c2c75dd9565501f80c6f95d791eb7ddf63719b1b81b6e9cf06992651c0704c70d475,
0x7a9015665b4993d0dd61040000914904dcf06a7431ccd651c09c8755812b895a204000739e756a88,
0x1fa650980079a17a842104a0c05c0068a25046a1729e62d9aa1094d044005949775c11000105680b,
0x74221670350017c5e2653e99c0d0001505150830000b60b98c621e326d4405c426a6267402f75d7c,
0x595d794a2a1f8250d22674042685430d4000442670dca6a96575c301f8350d026000a726dbb0dc00,
0x7c1a60e40070daa0c0350e435001780d1103e87e75d5d5519c9925f59034001d080d9c0e4000e236,
0x31d594fcaa179c10dc26605da0d1d0670392d9c30d5a2615be8940a09800511a91b617631880860b,
0x73d6375dd9564c733589575ea791e827dc144288a80aab19be6a946030408fc100015a02dd17a901,
0x4a4aa705953398964ded78ea12756575c1a7707e0d400119cf64dbb29c2600010588260914904c46,
0x1da922aa26895299ca769dd5e0b4456ecfa16c40000e63398964dbb78ca8276210b8540e4005f581,
0xd65b4993d0f87a709610b626894456ec2716dd93e95e0400058835100395f1783743500195701c1,
0x3b8aa1f12951672152767945d16d61898260019d66c6e0edbd38464454100995a02dd17a90131d59,
0x595d70a652200903302b001264f40f5855e0ba2544054125a2551e589827474e997d436842d000e1,
0x6f5a40c01500195701c11da920982d5882b03d292a8ac3adef2840f0002e0acb6150494a5ca79626,
0x1f9d7596a17bc270982600049129440ac006f6260e00a6fa33614260001579454511a97417c3444a,
0x2d854729e58303a0e0367844d045264f433044000456575d4b8a87e685d09957c0440096e7f605dc,
0x3c0c83390fa34130dd885680b0686d7a9aa5640f4fc15384ee2a9c10adbd045625853d03c000982e,
0x10c12a8410000210641e044000e8380d9e10c62f688146fa3e075c3595d705c4404000041f466989,
0x70a5d9725f0f9265885e041817683404dc37c0b711c100001c075be78814696255104204c000420c,
0x701c15ea922a9d34a4a82967210e76175615796475ec66fa600740c70c0f0013f740aa7057c5e978,
0xb0245680b229d17a9c6060d6311596295462115941f478d8e6749b41ce14519c0f1bd1901104195,
0x3d95e04c005680b7a9c65618a404110026903e6b5680b7a9c65618a404100000e02008001507d80f,
0xc8aa189635e305c000b11404273a327104d5838ea7054007a9e456ce6655c1a48a24a67557032,
0x2858d4a4d15719c3d9d35565107dbe140168f93960815000150628c9a40f0540005d587a82856818,
0x6158041e49ce71284133ac13000e1055ce79c0d7b95a56c2005e6b399581a18f655c17adf79c4a2,
0x6ed9926dcf03c00a300d9a40f034000559d7d19a6250f320ce62199655c10682304e8c9a40f04c00,
0x6ed8a0a5cd8f18103c0094a615f817001cd771810580062199735dc604150019d7d19a624f043cac,
0x963c048007a9e45695b0a0e60b00f38514a855c4996575c7e340157d1e86718d74c17178f045412,
0x2a8a639d7f92e4c09c1d6fa3c0507889412000125942736e3c1647893225075be05012001d792c7e,
0x5018894788f0270942994812001a2681f506000704aa299158fc3da74220a9bc988ad05000049c1,
0x8cc526fd4d2543f8d63f0bc1200012340ed1e09c896a1061e60480026ec8510b7155c3809aa0498f,
0x798180580026d9433414001c6735817681273c1626c7e1e1d7760ed82a2559564154216f1a24a9a7,
0x70e02881aa06225029be61406596528a8250e22b01800a7636019bd0e006000d03b4cd1e09c41225,
0x8fe364a899260fa855426083f90c0a0002c045143e59c0498a455012a85e7041473c16b21442dc55,
0x190aa70557a39cf3341429c9f069e66a80a7718186dcb270b6728060007e1e1d789626595646882f,
0x560c8405891b9f4018009c53b03d595612638cc85895b74589635f478d9d384061b99b0edbd45501,
0xa814d6a8030006e66d153bdcf17992069dc605cb6aaa0668ee671d305c0a000069a4109ad5a02dea,
0x5695b0826b38ce61a1589c53b7ddeb6341b6e99d386a157126595d71f844031e20282c450d0054b4,
0x100803011b66ddb8a0682a0c0501e6e999679bd6899c845444f02408541f604c0d019ce79dee,
0x402a0a83014079ba6659d682115100d8b7d95003801
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1104 68 0x38000000000006d00000000016ffe00000000000dec0040000040000000000000000000000000808800000000008808000000080080084c008008000000808c602b90000486400400000000000410000400000000000008800000080a8800000888000008002020000800800801a409c9040200004000004000004b0c10800000003300001003000103330714000044003000303100000024004052001f0046099766580000000000000000000000000000000000000000000000000000000000000000000000000000010c00420040000000002000003060c00000000044d3402002081454b0000000000000001080800000000000000081080000000000000008102008001000200040a00a28a01ddd9d5c140000100000ccccccc0c00200000211199819980b2cb2cb2ddddddddc04444444b2c124924928920824aa19dd99bfc22220222596490516596512580592592006eeeeeeeeeeee00000000000000000000000000008000000000000000000000000000000000000000000000000800000000000000000000028000020000000028080000800d0d08898c951dd19555000dc8800084001c000015001000001dddddddc58400000000109190d018c018001588140014c0000010d8100058d9d0cc14c000003ffbf3fcbefffff6800f
      ((Nat.shiftLeft 1 130, 0) :: (Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0xc1df3d82f171fda34006558f83e8c001ac91d863c57b775e0258764d0b469a17635a2405071ce8b,
0x6085213e5fa4400669dd77c6a260e2a40006458d82a8f0016958a0da3800370f16a1865e1f391c71,
0xf44038a940029261c9a31dcd404906a0f67f45ca4c00370f16a18691c2f7f45c3d89f241cda4800,
0xac001d0391c8e18618c685caa60006e04975a97001635910ea580058568836950015b4d1ba6e800,
0x59d60a328e3e593a3e94a5522a5a5d9781ca61e05ea368f01e0f03f86e56384f26402a0adf59456a,
0x651e40dc8182c2b001685a516a64008d8d76568c7a9665a16945a360018da3e17598370e1198d800,
0x77e400ca99001c57597e745ac46cd53a8bf8d8009b1729b66e9be710ae3657e997a99535d1c6458d,
0x9024602de2618277d4ea5adb64bd34219fc0c58777cee2729a001b8751346b9d527ca43d8fa6b09a,
0xa7c0065cbd7351d2929e000404cc9e65dcda740058d6442a9c0013b514b6514005ad717d29b00033,
0x1165d86810a84002849c3d9d40000100c04709c9745d46e1c57597e74400360f6242a00009f290f6,
0x46d18a6ea14f4401c1f393577180097e40c1d634a840022dad91aa14dde91c1f35dea10019159169,
0x29d0aea30012c4ea6c634381c1f15ca1781e4d5c55f048097890a074287d56a9755458ea2000bf,
0xea355866a1fc751df0c5cd65ea023890172a1394e9a89697aaa44e1845fdf5a840020079972a4,
0x17ea40011c6385e7905e00280a0a83a12854ad2e504bb504003c10c3250c00093a91386117f7d6a2,
0xa980023c6d7a220945b01281f63a3d8f4006f8c57b5e83848fa9400a91be315ed38461a900040d13,
0x7998e65a358801fa9c009d66c68d625ca19a3e12179665b5360dea540e3d7b5b07998e65a358801f,
0x2a78f5633c9133163d001e48bd96a9c005b5284d95f84806866a723e3d88172129338f4007b5b0,
0x58a708546f639e3aa0005b6a8599284d95f0de124a00081a1a57e6c12933aa0008f503384d33163d,
0x3fc55250913deaa001304ad442e14400287a192e138d15215c2f2a9000d2344fb344001281f4c66d,
0x5ca9c47271aa27081c3720c004ce776de7aaaa7e5067caa8004e144a1ea9a18c94ba6a138d15210d,
0x3b8592410c64c8a9767f4f5717c6419640b7882708426604836da02a9a80a0a83a123d4a2aa9b26d,
0x534b68f400aa4bc3251e42e6a2509400197279cd4a0003e8df271df241cd0c48a000a177c31736a2,
0xa1e864b84e3454815494250004be6214938534b6a9800a45385107ba1e5aa192e138d1520552512f,
0xa98944e1412a8009f0949fa7f2daa94c12b2dcb857094002a82ed35518bcaa4005215c2f2a800144,
0x5a6a37aa056558d9d6804ce77a084a6dcad78a7aa0e1a025b6a101a8f827a6a3d431932aa5a7ec0c,
0x816179004f035a3a00097893851287a082805df5a0e84a192e1421d600e73be6726dc04549b00191,
0x99fb455c0154bc4790b678b25b180719c6001484c8be700004f54d2d9150012c4e98d588700e1f1,
0x63675a0133a084a2b5e2a0e1a025b6a101a8f827a69f5719416087b9689b00138512871ee869692e,
0x78a83868096da8406a3e09e9a7d5c6505821ee5a2a800271df0c5fc6a09b64569a8caa7aa0537d95,
0x3c10a1a9e01d4634709b00099259df8f400791e50fde50013a645697aa056558d9d6804ce82128ad,
0xfcd32a80072dcd0d4339198626cee61caa10070a74387ce6c9018d9b572026179b95f8f6225f577,
0x1e2794287d4f05516a5c0e43c0002a8f4359687a9966415982ca67381f3c0006518e6720c56590,
0xa980010070a742b0e1f19b18d9b5725c6179b95f3c009900331642d81dfc051ea61c8a3b8a1a8a67,
0xdc5e854d33a1e4031e0659949880a565e8080256c2532709077e5c808965923898d8a17d4d80452,
0xa44c94e144a1c7ba1a5a4b84e700d11555c5d5d96619e3661f0013d22dad116469021a82d8602c1a,
0x8540a7803987c000dda5178d379263866156599418c5f68e8007a1f80682285dfa0e5c9aa8406253,
0xf03f028e1881b00ce0291890618ee6c000791e31bea9001878f5fc6a02d919860b21f82c1f059fb,
0x318722a6228420971b00029b9d10a5aa1f002a65c69b7c50a02e1faa5946399c855597a00c07de0,
0x22a9c0011c6c1519c19c9c5e478e9c9c88186a0b069a517a1f4f54c22d6a5c1f19190a02c86855fc,
0x8958644e9c98c5f535877f1a8804524e115534003b89c2426a37cc91494d5340059086971fc28587,
0x7f1a80b503919860b11398c5f8045c285fb9726a062533255e6d1ed7a08f578004f66222c4508246,
0x96da3e09df56c16d57e8e85e1806966694077813602837a954d5c69b7c40b579872288353400,
0x53037a914c001e202df15c4284f48b11646869864544f3ba3d60a0868d411ec7c9695e0013845515,
0xc607018078548b00187609fc969a82182c64c7b98e69506759b05268d8d5ca178600717a015b566,
0x250005b5664d94c0013d4548b6b4455fe469021a02c1a530ee2709013ddf37c5c14a6297c0c099fb,
0x4c12b2e15c5d19f7666900275a0133506826de83a1094250009b1725c8009b26d6c0004ce772527a,
0x9a4009a6a6138bb434ff5716c601982f1c4710004d5532f2a600280a0a839a6a82ed3554cbc9b400,
0x4acb82dd255e56521c7a73ce3002690f841154bc38ceb4797912e1d4b8910f8004c93515c4e2ecff,
0xa0683712aa5ccbc6edd9811a038c006ecbb779bb00153570bbaa8004f9392e0b7571c4001c40f930,
0x570be6f5537797452c005717467dd957000aa9752f269a05bba114ba154b0026d9da7a9f27e9fce3,
0x696639a8c938d4152e83a043e4c12b21d352f8573fd051b03e0004712c41364eb21c870014b4f939,
0xa02811e80015d255947a4784776a0466d7c7306c0017467ddc7684115c002526c6c18d5897282d4d,
0x696639a8c91b0942e1324c0bc11c4b4786c0012b4b84e344940006c4ad2e1390d3fd792461d1b000,
0x4f0d1138d1000b84fa87a1a841e93211c4b3dd1e7f97638c00a0c7aa0a759b1b068d8d5897285d4d,
0x9765a0b0267ec0c07de08683e4e06c3454f38d3c54d7467dd90f8001390d3fd6c661d938c0038d39,
0x1b05c286a220c3e3b90c079937ee590983e000fa37c901b000170a1a888377cee431fc1649064e46,
0x7c9af6a50538c003813c54d9f38c006799820d0966ddf284e00016c5bd7542cd10019e660e020c00,
0x21cd1104e04b93515c4712d1e10400769dc10441001304ac8715d35494e0595da21c0038dd93453e,
0x38e831ea829d66c68d8d5ca8e85e18069a501c5e782635994c02837a9201170a17ee5c9a81894cc9,
0x69407179e098d665300a0dea48045c285df7ee5c06253a45381ee59250b84c930154bc12d1e11c00,
0x7499e6608373d8b15c00a16862e287748bb67d5312c001ea829d66c6c1a3635625ca8e85e185341a,
0x6da3e09df522d71a6df102c3e61dfc6a02d919860b04111e83a10574f9392e2850f8003444b4f0be,
0x22c00788f07c40b21c005a9707c4e81bc470027568d8d63e18104004a09b99d3a645697a99557809,
0x2e0001002b4cc9b000098f827155f59259e364f7661cb734a06cceb7856c25000794872aa0535990,
0x281b33ad6c601c82ec0025249031ce678d93dd986cdcd280eb5b18072094001f47d4287880909e3e,
0x5b0e73ac50169af281cd919f624586364532c85d289df97c26139fb4358714c00678d93dd9872dcd,
0x1783e5a566530e90dd6ba95154f527131bc62a628c0200ce9c9185d002807005a00055250be2edd9,
0x12c0017680a0a8414d2e54d9f5d04b7644b0005316853002759b1a31058d5ca8f85e183d60506807,
0x2798d9d4e9a687a0004ba0c7aa0a751742b12c0012c2b26e75a00e914d6b4b9355192f1559f2de49,
0x4ae832454e4f4b724400394e90f8940002b26ce95ad434bcb7244009d45d0ac5d0019d65dcd3d605,
0x9f44f9f0ee9e9879ddfc63486816460b4a0000096d84b12c009d5a31742b821151305d00280a0930,
0x6c45d001911749112de202df17cca00ad334bc3b90d86219fc61cee13d38508b612c004553d5fd41,
0x3b84f2b138a1e02a19b14f22216850134f739cbb3496c764a2001fc7e5871708a244000306473a34,
0x175e0028916a02d80646285df618b2130964e1442885d002088895f101b1465e58e03f65a312c800,
0x5a98e5520c650c9000380dd192dc0085e1863c5e178005b55f5520a598a2001e202df17cd77181e9,
0x23d9678ce0000d335881204005ddf38fea9614c911c6f5515734ce85a1632165d7f01236400390f4,
0x2de0b3645313238380e3359546704778c5d001385128714e864b853000e0358817a99c5a1e338c00,
0x651190fc74782560282095d77181e98e0916c63d6a231809b60f8005a8473904700205174096d8a2,
0x6d977900530cdcd130e08e03e000d3358811bd9481de50cc09900d900116391e33d03e58d90670aa,
0x8184c4e144a1e864f04d8718039c507c40b788096d8530f8002dc475503e5a1ea36590796a97cc09,
0x641eb6f95d40cc02fcee0f800729e66d0e70000b075f38a97717400a0282a0e841743e5b55f55166,
0x4b4b13a9b1b0635729b83e68c4185e18178f50e0375b4a25895459a06a560d1323d175e239d8e,
0x5895f8155405d66834d00007a901914a5379b1b0635721b95f9ba1085c4c8f4373b924340c55744b,
0x246340307a0016d12c097880b29df17ccd064605636754c4a021985180918d00c12c004a66c63572,
0x6da4014ea9131908b03e001e2794177a994340006447a814097898d9d40b29df17cd312808661460,
0x6759772dcd3d43327a466184b1e9294de6c6c18d5c85e9ba054651c68e8011ca3a0954a0e8434009,
0x9ba052dd9721e0b7a41d7a9b17381f1e800645294ddb05ca6e11de55519034cd60fcd08c44b0003e,
0xed33675972f5cb8d147030af6ca010ec000ee432189103064738f529c3b001294de6c6c18d5c977,
0x8283b00137455915fc4f280ee68e3d820870004b1e83b282759b1a3635721787a0002b5dc609d52f,
0x2e0945ac3e8f8097880b7c5f30a4281e8870ed299b1b06357257e6e85c670dcf23856a5525159990,
0x32596299590f8005dc607a4916a02d356016b1bf8f640919271a186490ee19cc8330f40f800a85ac,
0x4898e7287a355d4935df6a090735fc0c494001bf6f9271e8008160a65c3e3cd120f56a55166794d3,
0x12c177a894180916a0d5805ac2663da88ee166401a0674903e000f3448685f56a55166a560d589ec,
0x5fca0000661a1dd3cd9a10133635600e217250004a66c6c18d5c9609ba178620884c380dc0763c3e,
0x86e1a1141d07c16321649741b049fb0f8003cc3d4ccbd451425fcc80016e5ad713b4948f9ac3aa50,
0x4dd154f59159d7f13e1a398453cd14318cc0016b4dd155fc4f399ac21c87000a00f9910ad679d52f,
0x6456764e1b869950741f059ce9600a7ed87228a177ea2668ee13d382025a605ec6c5335828f34000,
0x3aa486117f7d487001e202df17cc290a1f50f887331713b4d04e99d669df2849c750fa48cc40f800,
0x7f1ec04969974530000b29df37b177340004dd1559d7f9f4ea13206581a39dd419ea7c330008f9ac,
0x6541f115cea0e843216414cea3557f2fd4214c006b1b6a69cd14d975fd336c4a5342531664621985,
0x3a8d5751df6197f6a1387f0910c5cd1808e8fe570bc77288d3a9cd00019159c2b9d68086e1a4be82,
0x5b4473c0006a086214a25b55455cb5109033ac0011cd33a157214850023f918600cdcd2442d35800,
0x2440b188e74898e3400034de43a18e640c958e055a1973825d649215ea390ce4018491218853dc00,
0x228a177c31735978e621254123e25d6381d39cd6000d06b0d6618f759a06a563d130ee4e0593ae40,
0xec006a1a7354856b2463dc002896681a95359fc6a0d56b0c62663d450df61aa27aa46038d600187,
0x9ba17860370e18f01de03c154340f34497d58cd634de4639903d20565ce07a6390ccf72446117df3,
0x7aa5d0f8160481f06dfb14c0082c3838a265f43e0003b0f80921d6e09df5330534a66c6c18d5c960,
0x1a8693f8d0001ea9741607c1206dfb2440085e050f96038cd75659d0f80034de43a18c6416332568,
0x285df0c5cd81ce35659d668de414005a06f7aa4036409631e53fc000cc2d734d6000f478c747818c,
0x6a0d6355ac4110985c3e580d73f19d6415978c9d381cd0f8003fcd042400388d4410c64100061c8a,
0x4bd332f59d509473794166993774491aa5e32164320004dd299b1b0a51729b847550530dc3f415fc,
0x614e08f44c3ba4113d09002388b4e038000331679044f3ba3d8196068e775067a9f105002940ae75,
0x9f4ea6b10b414d7675957a969395095ca759dd419ea7c0f8003f10942400164d63b9fc61d0b00246,
0x821a80b00906a4097a5c01419285fb8040c430009d5299dcc89e9159f5419f1090003e321154f57f,
0xa31645fc8d3a9ac91985430ee2704f77df19040b019e21320706a2d0c65c7f02c1140061e3d7f22d,
0x116940ac381d66e7806a36d1f5f469194875b55459a298381d788e78f18c0f0e1114004dd154f445,
0x685f772970430002363e9040913e083ba3d234005b44c552065988d000d435d9d63e1886561588e5,
0xf00c1ca351c8001a067388db400381a9e085e98685eb434008fa410246819de2389000a03885d8c,
0x3b90d9000b788e7401046a090735fc0c48d0003885d8c1c97d319e9575ad2d5574000036d001a9e0,
0x751df619a8919fc0bd000020881809598875516d24000919863a88d4e10c5b55459a95818998f5df,
0xa40de0f8004dd15234001148d4dd155fe7d3a9ac414450002b9b890401ac2359da40de234003a8d5,
0x9c87114000f9099b1b05c95f114333590b7f17f61c8a286a27a81481c8d0ac38240e23517d8859d,
0x63cdea41e98847a0c5df3a8a15fcf64e043414005a96d21c67434f21bd707c500001f47d42878809,
0x1d5e083a191a9665856247d541956d21d050010055166a561a8380e0e0377f0e24097d641ca68618,
0x43000350d70e19d63c75782191a961588db47d7d1962421c1d5b60e5516642c0005105350d70e18f,
0x869ac3a8d59357f1e1384140082624589250003885e0e075e2824e75898c890725f5150019da40de,
0xfcf478c7467194566566742037a60669050015f2410542d0055166a550d431153897d4940b07640,
0x24b70fc7488e5602c1d05dcb0820765e602a831101fc3a63603a402a8000fa9479d0511d5414d68,
0x3c88719d15000e93d5628240b0745d7cd665de3742c0011d545a0f478d8e67194326186404b580d3,
0x4c09977c318857d5dcf34c8003a8d59357f1e1384c0006a00e356406b12e000671a1244ac005a96d,
0xe03763d0b4555459a0a4ad354b9307f1ac265df900317341465d322a80002c0682535001f34b9fc,
0x2d92e001ac90014869673d4e5675778b9ef131bc50905001299b1b09b9050ed8d79caa57c9085e18,
0x2de26d9470f4403cd304c99d65dcb7b1b1414007be2e6d532001776163f4c0007cd05414004e142,
0x4b97f504ea2d9ac414097880b0741c7ce1a59cf53959d655645dc648ba5626420970aa0008713105,
0x31ce1d5339b1b0580389ba1785039489065c0a6631a18cdf719cc8000aa3202b646750ede74bd69,
0x7a930000aa5acc821d6e394e95c5f11c0aa000097880b7c4295c428394ed1a0a0199dd780f3a519a,
0xf83b001305a5e735c3b4e4005ad6e3953035c3b79e095a5629d6779ea7b4e1414c8006753a5a595,
0xf9911060b5058d9f2779e83e000d44266c6b561458e757e8c06a5e64d1f9ad997ba236d03e0003b,
0x7f04361cee4c80002de24c9374f48d3317f9f4ea6b04c4e4e53d564675957a83b4d6098b98591814,
0x5c4e50f80079d325a5714dd32001325ad6e395320013d234cc5fcf53a99d6b264901ad3504169d41,
0x12343ca1a89420017f13d4143cb64f8006759a77ca17509c3e92331132000870f9f14c83b5ad6e,
0xa9850168bc541102f96c7659e66cfb270004f938510b6a985050859270ac77ea82fa4a6799b3ed3e,
0x36a66685a585cda001bf311ec999810325a80c8050c00508c43b8fa286a2508002704f2b1df4e144,
0x1644f2b2464e18650d1436a75a0133a0a834f89c518009b1b05820d5869648a717b6289c06719698,
0x90c0c09656538006fdec6065a9541c125ea0294350c005fc4f3b90f3114d000ea9417f52c006b142,
0x9194f7aa5d96146028590001d0721a9787805c0d739fc031e061c0a8094f0014243dea86d8605dce,
0x59d9352dac53538165957aa1b0701773a5e03256096436180d7f187228ee2bd4f1640050d4e164ac,
0x68da5839140019d4ea6459e1a644177388a4cdb72b8e2518005828c228000ed6b5c4e53b56e4c93a,
0x539145347864d3a6699777d07284a10016e330cc001ac6fd4e2b11410d4f9194d001385fd419d514,
0x59d3a669df26608581a39de7a9ed38504990021a05dcb7380c999bf284a10016b4dd935925e45000,
0x394f55ad9d4dd3d2367d991956b5bc3511b644415067c9ea7763d8d83099001463e4cc52dac450a1,
0xec875c5f1025e202caa0013850459000aa0f8097880b7c4290a05979c1d070995a5714dc3e00099,
0xaa4e56b5c4cc7c4e91c0aa0003b4a5e75a539001715b9f121c0b78809330009ea7b5a53979ccc,
0xed0979d954b9642d9915fe7d86cea9f07c6b27a979051ec09788ee02df310c6019246220867e47c,
0x66933280004bc3b4a50979cb64b9676457f9f61a3aa7c075e26b27a025050ec003d4e56756b4b12f,
0x9ea7b59c9979dea4c995509332713e0ec000741c2661a2853205dce4ccae2c4f3264002806677694,
0x1c57597e625d3755d71143e5ca75a0277a0a83164aa1f03b5ad6e3b487025e202df10a54b6b0a0,
0x16418002489344f1f0009d6771667a20a7b59d9385a5d9603077c790282f399fb13c18922520243e,
0x600002df10a6426b29f736a01703e5807c026080c1df6682f4e99397658029fb07c1881e5269879,
0x7384e20cfb3bcd22c16c76c4e0017f398f1a443e001e77a818788098f9aca7e487357fa80e63c691,
0xa1a6a0242a0944a0e84a1e864f0501684e77c3082216581679de7b9e8500019a4e96764e1a96817,
0x821609d6771667a9ec83002428f8097880b0a5f11f000a7dcda803e4e248025e202c1d071f181c29,
0x9d6809dd31a08599ea83a127c9f944a1e864f05a158bc541102f96c7659e66108264004e99a77c30,
0x781ec029ab9fc99582088383077da6a002fa08597ea83a11a8370d860944a1e864f05a1584e13800,
0x4c66c6a172580d881a112916181d0e488927b9a48be205984e0008359d9386a5a6441772dce6040c,
0x88da46d22f1580002c1d071467c428138099217f3c58760a5a64d3a668b977e60444300d05b2a5fd,
0x3cc1e60e5a20c004e99d668b977e60525110c0341f85b2a5fd4c66c6a172584d8439222909281dee,
0xc1df6689a20d4169a0785da23605c149fb96c1f20c001fa1a838784d4d89905c149b5695fb96e24,
0x6b050139e2824099217f3c4e661d821596764e55028839d6771667a9f27e9fcb6225111380058206,
0x1ac1323e20c00398431fa1a83878361010f8894d640158009d6771667a9f0500016b5b8ed0607c,
0x38a9379cc799056405355061768856002478f82796844388c74450159185975ec159a55061768892,
0xa3c8a818de64e55159e202df10a25a0704479c18974e213c4c36a4d1100002483248896ac30161df,
0x13d97885775f4f315800430e28857d13c00a469f736a013800139374f48d59d7f9f4f1608505c960,
0x5de212700069a17635a2388db404c72640002c1d7cc56248002909a77cd80d1a87f458001cd81c38,
0x69837165021f8568de06a9d662840065d8d7a62485da50762128000264591fa070e1357cce23cd97,
0x4cc9c0009c9d5294b0b965d47a509c0026c6c1725826e2717d1a03d92ca0286122490c4949c00038,
0xf4403cd6b4b92f284004c5472d8a00017f3c4e661c4e79c587349c0ad679d4591fa1a85991a510c,
0x5b8f00747e78954935684d52238d8e39cae00275a028251283a1287a193c285294b1402e8aa000a0,
0x75e25b8f0551575a0b58f1170fce740a39658b00018d65e17860380dd8f01de03e4665ea4888639,
0x91cb00e21281c920c1e277c820242fa4a487f47d0842d9565b9100a095fb2c4003897d1a08988648,
0x1f9e23d8e60245c61a4d2c64789135824b05f617584726858c72872002070e0e28857d31c0039986,
0x19d3e59a7746a5ea262b800734aea50724320684a080e03702502922a75b8f0599541c80031c1d,
0x3c24057554224b555cae000752c4fb001615a2099cc0b7c570552743bc0048a982c40038a265f4b0,
0x85e180e03763c07780f94897a63a37791661c800a50ae2c0fb7806a3b4db5ad7d1a2247a64802dc1,
0x4084f5f6a781a37598720018d65e188858f01de05e8f92b8001ca9f290d83d87810c7e868ef2b98d,
0x7344f81e060dd6640aa727000271382aa6c6c1725802b9ba6f1c9e77aa9f736a020a070e0372b8e2,
0x77c0a0d1fd7eda803201109020fc69374fe28cc45650767442000420d9578605b63de941dbf10800,
0x206849660dea734caa0009a775df028347ec0c07dea9581d080259825327c20000b0270a4269dd,
0x388425f442001cd81c382b89c27000081cd2a84c259dd77d38028347ec0c07dea9581d1f82594d01,
0x8044263617861a663c593e4663112327de74d4439004300294108381aa1783836598fe34c6910800,
0x644f386a1b6159507dce7b1b110c004a66c6c1725826e3c1544049c2909a775df028347f5fb6a00c,
0x9d459280a10f57f3ccf15907d97444000441c9ac91c7c6196e3c58710c2b59e754bc59282940f440,
0x388ab2a5e2110005828e1c800110725828f110009d450164a029c4a788a93cd6b2367d1c8000aea3,
0x3c55461d012b8009d6774a4595ad717c67b9e86e1c0f32ac0059d6979dea07dce110729d4592804a,
0x4e1415fda63c5870821220c4e39883001e78241d404001f9e77aa9f73482a80fe001ac91c7c618f0,
0x6197f1708291e485b9379b86e1c0f038954634622aa170c1df01de00be567e40a7ec250b64441400,
0x589608650141e9f736a00f9383f8827a81d7890502444001ac1f16e4dcae9b9070029f39a4d3d9cd,
0x9416485b905001e28209241c00026483c055550bb2aa54158be931d25b105000442ae6c6c172,
0x42000a7dcd81ea069a800fa8251283a1287a193c169054dd3a528ba414009b90578a0802df315905,
0x378b01a9e07e2980d9062480023a5c425545a8473c0ec920954355565cec0016658ce44240061c58,
0x16000415e7846090700b7c5714de6e24a6f290ef360f66a078869083c5865fe470c1df0bcec8158d,
0x32011098d189f385c60698380dcf34486817e40a65e734c0e28842000924e1415fda63c60761c58,
0x2a8380dc961584f77df3635970d06e885fd3cc2c616572140d28842000a4269dd77c0a0d1fd7eda8,
0x28294060505ba7d23418000ab9b1b05c9625821963c586b2471f1865b8f14dd879b8f05504273607,
0x2b5e235c276461a0687b97a5a03d82718430008d9f442000431104259d697a87286a7565591164de,
0x7e844001ac91c7c618f161c43a5040644e9869641ee5e9741a7881c10c00140425ace53a5694c1ea,
0x47a5434843000a1a50405fce93c4e65ad87421cd139e74be0765d357cd695dcf57bc64781b169c0a,
0x68f586d9510c0010c44140425ace53a5694c1e72b5e235e9f734094a2a00f944922a6168552f0bb,
0x7ec4f0019563e0c110009d680a0859a0e8428043128d43a5915ad644bd2e5fcf11f65d97969075e2,
0x1647d9540a161690747e3d4e594d952225b7ec25140007a81f13c58001a369a12140009565d0280f,
0x61d8208050398fe139e7505015a41d699613d5166755f85c99635883522412820001ac91c7c13050,
0x141ac91c7c618f161c581f5385048368c200025d9640f099fb16000a803e20938140004f48d5fcf1,
0x4f0552ec4f0025913d710301e98a5a0a84f000205ace55a5305c5e77a9f135c1f02de26458d02605,
0x344bb951d22f84f001ac91c7c618f161c7b975643a5a513d8223544a1d7115cd17c686521d902de2,
0x654f535d916361a82e0569a8065e8216683a104fa803e23544a1d6b5c5f1a180b7893c0245a92055,
0x9025e01805066077eca403201014003f0e015400420e681c4e695359904e00191634441100079dea,
0x6759563d6b5913d2357f3c587110d4139ac91c7c22185131fd8b62e6a02d1555f8221983e180241a,
0x80003d4e56758f5ad3a9b8f0551684595f59a182ba0e6343835019000439b1720ac2013d693d4e5,
0x269dd77c0a0d1fb7f40c6a2010818d189f182d710384b9000908000350fc1c1f17cc5f5c4e455168,
0x639941fa1594c0c09656130004c18f9ba193c1a357c592dc200747e856530301f0965610c0081ca4,
0x6a00d80657291cd0b00d000b7080200001d1304c0016b5c5f13a47013800550ae5a1a357cf478c59,
0x7c597734e902c9e8240d0026e3c04e5504c0815f598a286617818070e09677ce98a8345ddf37f462,
0x28340c8097edfd9000c6a06280420001374e9305acd73a528064000656210cd76340d4dd3a5ad71,
0x6a201080d7352943f19d1c03622e40024200018d080200015f59a0d10c002de0782ca4269dd77c4b,
0x3c15410cb7080ae07da31647d9740f58dfb390e80286f96020002072909a775df028340c9fb7f40c,
0x184d30c8007ce995dc60025e2a50fc8ee322984c0001f1f6159740b03e587ec0a0c800588199b84e,
0x57d6610cae8a60e019f35dc0d000b745961865a31643281ca4269dd77c0a0d1fd7eda8032011306f,
0x8386a3c56647d7f550653c248080006b2471f1863c587035e77a8203d4e56758f5ad3a9b8f055032,
0x1e55469d929a0200022a8dd6613000188607cc32000f53959d63d6b866185858d350c70e0fb78108,
0x3a4321317d5dd7a7cd2402d357886d19ce7a7dcd92d8ea81865fcf87ac5c24e47921aa7e6573c157,
0x619547e686598aa0b53c8ae441684d5dc542ee4c134000816213a1963cd763617698370e00778059,
0x8650163e9f734d7a80507a98d1703e075e285d38025a60e007a00fe922823a544398f0a0e840ca87,
0x734501340057c20134f56758f866185858d350fb7806a36d7d7a5c1460fd3f9a24e141080005884e,
0x800013562139015529f736a0141ea0f9684e0f4390fe399173043e000e54596b58554405687aa9f,
0x8240b034009ba6f080b711c3e81ca44229f79cf6360f13bd7f458f478d381399c1e1ee325a1634fc,
0x7a40d000a427cfa2686b7740d000180140d2ad293956b014009b1b05c80d081375ace5588195c5f1,
0x5ec6a3c5205e1f31c40d000b711d16551615a1e77a80d7360738c1f205ce854a602df356577a51b1,
0xa4060f13e9787cc71060001ac9a774180013a4b26c6c26e5c98f0355f866185858d350cf3ede0,
0x1540657e120f8007ce571c4f66b2470b02e7f42c001865e1f391c716b0f6080003c4dc5e08e95c19,
0x64d9aa8255990216ac7c0840002c7194cf6021ac259f891c866143e59d608183e000f56758f8ba15,
0x81c8823008074db9111404c13001ac25a47614888b9fd1542d57e40850091340059d6022a063e496,
0x84005ad644f41961c6b775e003076738200b03e084f56759563c447a8d4136a0362646a1a57f5f8,
0x3c68d619ac91c130006b775e0258763d83e001f35e0f11addd78255960961d9823d8d84a87e1e21a,
0x81a80452a1d9fd1e4779581089c2496981044009d677084009b27604ce53b56758193818211c43e,
0x8f024001549d01300278085729d8134e937675973d4f95816e669dd77c7c5ec340c0f1370198197f,
0x26c6c02b9ba6f09024000f5395183084400160848aa018379ce1963cf95e9ec6d4135a8f20f06d,
0x3c4dc065865e17f081f391c767800b1c5e26b28d1104d5c824090009d4214aa791e4779ee1b59c4d,
0xa2ea079cef2c4fb190733cc4d002122a8079ce1904d615a90e2c464134001c43e8480601e190f800,
0x9783d000f93b46414000258d86a1f813d33a503a0e8004319713c009b1b05c82b5826e9bc3e7cc4d,
0x31008000500219a311f84cd0f21a94020007cc50669934cc9b962940f41d789913cca886d647ec15
]

private def ch_3_1 : List Nat := [
0x4d9d4219e43a0212c4a67b4fd2a2e408001678583d02c713da536b2471f16e4bc080b1643b50f,
0x655ac258d791d97a74e98c185034000442461c6b775e00307673820020f53959d5ac640342c59008,
0x65c327a6307e0b2695c102607475016b02d900240000b0fa1557d8f0e51c044004bd295a5e77aaa0,
0x6c1720ad629b8117cc2425aa04060701cb78655f03400090e90e0758495f4710a18c24000645dcd7,
0x1b9f938862090001380d7817b3c4dc5e0207cda8170707e4d41880d0000c1d8203c5871addd0366c,
0x91c340540f0ba5c0b40002c701c46e0fa53388f3580a565d330b0007817b3c4dc5e0207cda817070,
0x80f161c6b7742c7c5710b5625821901e078490125aa0034004a43a5a56779dea96216a801b6b1fb,
0x81f391d2a1c5ac1e5ea5a5375b97193c200006b775e01d80781e1240496a80240000d0900c1d9ce,
0x9c4240000b0f8118555f9c15101e7181ce3044003c4191b17f1e52a0640058219090f1065865e17f,
0x91c117c6585c5934f40f7f5fb69c1b986166087b4a805000340540f0ba5c03c0001c3981e70544e3,
0x20000141873408036784c0219b1b09d9725882035d974e96979dea065871addd7800c1daa06b096,
0x61d82035e09580a7ec1f07a0769935164221e65c03400031fb02a5506e0701c068540d0024e39884,
0x5ca175815f1117158a1563cd7470623393d989266f00f00207699351642277c79a4a5c8581a03c00,
0x9d66c6c1a25ca175815f11171589304dd3d8261535d1ca782404400959f903c1f208599d66c699a2,
0x1e15018009d45920818060000bc3077c19000219ea7b59ca086c4a2a59138818001715a53705400,
0x8c005001609d4154cd474c4bd05400a50402a597878f35dc1500011164827a815110185801100006,
0x2427914085e248144847364d3d85c24c52034dc6a1fd03c0c0640681e120441511070350e965d77,
0x5025910060000100803011c271dc9a2289a29d10edb86b9d0755c3625d8015f07d1f52e028789ac,
0x2c1d2b1ea2441f059ce6c80d61dfb1200a9600f000ee37c79034003a8d5619b27380c07dea9581d,
0x28160021485d8f634d705400019b668e1485d8f634d7044004b5346e1c57597e62445754066d9e2,
0x355a87f1870481880c792025e064000282695418001e202c1d2441568cea354796a1fc61c1280e58,
0x1d5e06e86a7a4db5f4190001f0441602487065a385d8d350d7a519d1d5e06e86a7a4db5f416000ea,
0x68d5f3a8d56a1fc61c12062030698f3d51c1398e551e35a01100215831621e04406800350d7a519d,
0x7597e624457553b059ea074147880921cf00440c95825911863a9b668c1985d8d044000441963617,
0x7882a7d40911c25048120013b558b4058009ec7e9e64d3da531104e1c154465683d11733412001c5,
0x5861506800588c08551d63c1a0001d1f9e23d8e60244493562aa61563d8e470180000c07dea9581d,
0x68d5f05a7b9e412738187a882360f60680b7cc1e7a577394c029d5b044006e9b107800068f54598f,
0xd43a412048006e1a64d018000ea3551b2fc120020703e759b1b09d9720ae6e045b80659763617,
0x788e76d98e641343e1eb385b96d15a25d9977c11002754bd2c514200003810133078006759735c1a,
0x715d65f8450681e350e90496b0826c6c1720ad8d9b8b70dd1557d548609059a9563e0a3d56210c5d,
0x1a3106178605e3d4380dc0745562138e9550430c96642c5d789f90cc09918873ac1e001cd04418,
0x540011e3b5503f14c260018d07a174d00f57db682c4b094001396b39424000382dc373a44c5dc22,
0xd425350d7a501963c75781b67886a2b0db5f6326c82657e1786415589612bd1f804fa1a4c30d903,
0x3517e625d56353b0d41e4d00f6d9e2089f302c15000156e134065a36361705400715d65f9897553b,
0x21782d5f1e1e70883f5649d28cf40940034de464022000180e012078006b0b80901506038715d6,
0x4ec240d5fc61c317740a801b2019cb7381a030af7e4f62b1e2024873c1540958d0d8fc57d6683812,
0x3260582d687a81a9741f0581b1f48280c16000a33d168275e709400715d6354125f989115d56a040,
0x6dea5a0f478cc9334d83d8780580006cf478d9406c001bcca3da4d2080982c4b06c003a1e408963,
0x4d0196361757c1b09016048007d1f50a1e209e4508de7824ef5891606c0011d540583f0955a2cd3b,
0x6e1c57597e114244a4206741a72cf535db25a5e7a8dff3a432044009b1b05c82b9ba6f0541e049b8,
0x199dda519a4cc120012f4a4204b9676757f6121a3a9916d9e2378ac64cee9698204800044129d534,
0x8219a775b65e8d56a1b273a3a030367e40c0016e5acc821c15002754d00fa5c123316e5ac873b494,
0x864ff3658f0cdcd23cde84959a400c0000c736078480613db65650779ce3030000d4255659d430de,
0x97491649215ea217a4350ccf77e45f185f303000a50530dc3f85c0c4d1a2355046b0d05856879dea,
0x7553b04a6c6c1725802b9b847055540318d85e180e03763c07780d33a1e40896363a05325975a1e7,
0x669dd77d7b16d3b0643f5601b9cc1303000094b55681b000d37918c064006e9e905800715d65f989,
0x8f0080000c6e1ae061d570d349d66c6c1895c9600ae6e85e6f11d8d68a94370995f4166750c37a12,
0x9d66c6c1725826e021d65f845020006b818021d585d786258d68819922943703f210999357d1b86f,
0x75e77aa40244d6035fc61c0c0000c7c1f47d4b80a1e26b00909e45021b8715d65f8450200070d34,
0x159fc245870340d001a86c9ce7f0af61cfa03c0085d8d4015459a0ea540f0190d689ac6d9e202cac,
0x3e1a2b078789ea1dce7979906519237406001ac6d9e202cac7ce4003d04634a284c1779dea0ccd6,
0xdc077812b02887800a20c42f1de468fc5605091030001240c0e0374ad1521d5459a95034d53a806,
0x3b98691a3f0505601c007aa0d5889c4889107d631de0344cce03400354ea6a1a2619fc85e1861c38,
0x630a205000385033140d001a8689fc85e1861c380dd8f01de04ad150288755200289660c69503478,
0x85e0a0e19072a516f87a0f127568c625ddf99495071ea3e07f03400631a172817001e2024e721d90,
0xa51004315b6e959551e93196636e955e9dd7801725474374060011555166a540d0500b7c4290a017,
0xfccd28d5a01c00715d65f9897553b114129b1b05c9600ae6e0549001934031ac01c0d0dc3f85d8d,
0x2657d0599d430de81a12669dd5986a5ee7304d6d1f1ac360076843605de87fd6123e110180040906,
0x7598901c0070dd86240700011020066e1ae061d570d349d66c6c1895c9600ae6e85e6f635a2a50dc,
0x4c0c035c0c000f535d918141a548b64f5717c40b789b63540f300080000100c04709d174c076e1c5,
0x4c1524e8e52d96b4f411000f535d71634212367d4de7a9f00d000d53a9b203dcb5fc1a235525ace5,
0x228ac3790f4500d000cc2367d4de7c59c720867a03000031b67880b7c4113d40d5c4084dc080019d,
0xa1e864f14a2e8080010f3b8c404c006184690c120008d9f5374f57f9f1672d8ea9e8216d9e25828f,
0x8680d000490200c0356b5b8ed21c09788ac03cd56b0135fc12979934ea7b9e8219da80a0944a0e84,
0x25e202df10a42852d436b152669dd77c0a262003cd877f00d9198643d4f36a5d02800359e70740e,
0xa940c036253841f0f06d79a356380c0019623ce703400569e86d00c0000c581675b8eda320621d93,
0x42460cc0d42a1f4716a3051a0de704da720200010d4c0de208940d0340068c5ea3a1985c4353037,
0x3d4d73a5715a5627c5e77a9916352802de28155202487030d53a9a8301867f0f61e4809789186a0b,
0x709c772688a268a7440501dc57597e62445755d74ec06021349d66c6c2765ca7a9ee7c1096b02811,
0x2e0272d9ac9227f9f80a001305a69b79dea35ce96458d4a21782d5268c8232cf6028000040200c04,
0x9d406626769e27a4ee7b9f0420240a5816e85e3e689ac372482667e2267f02400028f5674117d552,
0x85e0e1f1a2075ea6b0d8208010000100803011c271dc9a2289a29d101407021b86b818741d570d34,
0xa268a7440501c086e1ae061d04d27501a769e27a4ee7b9f042025e202df15c4287d56b3956059d6e,
0x40200c04709c772688
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 654 84 0x3800000000002ef00000000002dfe00000000000fec00000000000000000000000000000000088000800000080020080000000000008000008088008000000c60238000040640000000000000000000000000010000000088000000028800080080018000000000001100000801a00d8110020400410400400400010000000000003300003003200302232300000000003200301000000020000088001f00430997e6580001000000000000000000000000002000020000000000000000020000002000000000024000000c00420048000000002000011070c00000000c04d3400000000444300000000000200010a0841040040080080891c800000000000000881820080010202066408a80028a99ff9f9d140040001002eeccccc0c00800200019199b1bb81000041044eecceccc04004200b041241650e78a18038e2bbfaabbc020003000920804b2597590cd08f3593093fe6dfff7efee00000000000000000000000000080002800000000000000000000000000000000000000000000800000000008000000000008228a20a28a208a10e00e802ab8988880c973d31d7750888088082c01008000015501113111cdcfcccccc400000000300b00820002022031032300209012100089000042ec000884c000007fff71ccffbff5c6820f
      ((0, Nat.shiftLeft 1 130) :: (Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0xb866ab420042e1f79a00034fb068b4400019a4e78140a10122b3a9f4aa6a00024d65404,
0xa0d0a60c0d869e5b42003461109bbc6e85b072b91e9175850800b9604b14aeb94d42817f,
0x9822a7d44993ae535088cf67e9ae1de2f219e2000290ba9d54d019bff0c01159d4fa4d2a,
0x395c8b0e38014ae5bbc294fc5753adc1c600602fe19e280263c4d869e5bc4002e5812c,
0x2335801b3da6ab6dabd6ed000c7706cf5baad5f2400eb703aa188be40038f768ec7f8dc6,
0x806e0ba00a8549910564001dae7b9f280147a48209586643c190006eb25ad2278ee0958b,
0x35dbdb5db6de18d64748e1d14a71915ec80a1bea755b9ab2ac5d175634a1d0f0373991,
0xc30a69a500401c9f69800024786280228eaf82c00001437d4ee6ac20d605cd6003675ec8,
0x1f542aa142e801c700da9776c8b8617401aa17d17562dd6eb9903f6b542a5006ec82455f,
0xa1bf3e9e876db6baad5b5b5cd9d7b5800ebe5174ba00934a2eb00004467b6eba498bb29,
0xd01915faf64b547347780232039003be055bd7803542fca940114757c1592ef8156f2a00,
0x1cd40ded64da7aaceadb6d45efba2d345b1314d7ecf201c8032ad7daeda188b474521d4e,
0x5e2f2192e8023776bbc763f0a58aca3d009f4467b3fb75d217c9da176a28a4a49dd2e3,
0xe3f1aed7785c763f0ab72c54b118f4f9c5438923a294d2ebad8fb37dd59cc69a9dc07839,
0x692f56b2794d424838a2d25201705d62fcf37f41724380000669c09b81008008bc20729a,
0xdeb28a29977d5eb4fa79d487000ddef194005b2e996773b8034fb0651a4010bb74234fb0,
0xbb32c00b95aaf9e24292c8f1642000e0d3088edbaec14a839773295cad774be78c8f0c77,
0x7cd645cd70032d80be364968b494f8369f0433538122cafc82c9612935801b0d3b963f08,
0x3157f1fa114ce80116882e26e0000ce780049d4ee2ae2006a22ee67226d23168831b05aa,
0x168e00147a4d78180816c901f61c48ba480025cea0a6ba4d3a491314d9e7400482664303,
0xbb4462b3d9fc6edc9aa21a2a614a80e2e12976d4980be91ce93f0492415209990c0ebf8f,
0xc1002938f82c0d3379000b67665a744c5367afc82f000482be4264a757c533b004aa3b3e,
0x7aef000f07926f700076852a5b70049a825d85f163700ca802233db749a1744e2c6ef174,
0x4cabe4ee93253a269ddbd4eab9fb9816b01e20e2de3bc8bc2955b88736770009bee19ab4,
0x2d603d8b78ef22f0ae4e080014dbd4253b700556e63e02b9936f871ac65635d2f240090,
0xba6097d2794d412014aa9969c3e8998d57820048f0545bc8377065a744cc6abdbd4eab73,
0xe5802834493510011b805d689270a55520197f60f700075e567d4488cf4bb0be2c6eed77,
0xc6bcc4950a94a79800c1866ab840bd408729ccafaa40da2c8de613c561000fe4cbbdf557,
0x4c9470d235f4a46950bad82369a1e54cc29518d369e4006d17302d14c36bf67905e8015a,
0xc9738011314d9f9a008bc29ccb24dbe308005cad4eef1deb2b978485dbaf5119f49b98ef,
0xc962c902aa744c4f64e80005a2be751f9f8a79ab724411730ba000910a29dcde7800dc0a,
0xe848ef3058251c5a2baf830154fc4c82c36727dbc00bc78f428b490682e9f5804bcc48ad,
0x642f550b802897a75e0b2a5d604fa1729a84467bc50a49ea7558da42f83eb7dcdfc8f,
0x75de83217aad41db29a965ef30309e3826005a9dde3bdc332b9651e6265df7c00502ff7a,
0x1c0022b4284cfaef26a0c6d246d09af97929a805ef4eb3bef595cbc1c2e1f72bd002477c,
0xe66a82e9a77df933279e9446911b04f86558798912b8718d3c1a2400420717ab7cfe8711,
0xf0af14f320ab6de00a2e2c17580f07800695cad4ef7c85bc77b23652f99fcbd9ca6a122,
0x1bd369c0a20ef13b862782801aad66d75bb624802b18acd82817472f6449222b482800f1,
0x6f241400dcee871a7d4af566d2d94824e3eda23ede49055143c0bac6f01400168aebe29,
0xda429cd8424ab07c2e6ee4890370002b61a772bd363a88bc22ed77ba5cc731d85612f145,
0x2ec2c2953aa8f8149ae18280037dcaf979ba1f0e2deb31f00361a772ec795a88bc22ef73,
0x6e5737cdd1040069840e360e57a6c75117bb5d38c398ede307791f0037238dd0e000eb,
0xa9ac565c8e33823d73863991d0ecf9228a2d15e381d5f14d38d66457828000d058bf4a48,
0x245165327dc0b45690e751f9e480002883b0d3b95e9b1d445e1176bbdd0736e8ec2a1614,
0xdc8e34fbad4ec84848006c34ee57a45e1176bbdd2dd1d8542c295358f238d1eb9c89ccdd,
0x12090005d85ade11951b802233d9fc981523243acbb0b0a54eaa371c2f6449ae18280048,
0x1853f5432ac932b9207092aa8fd7cbed2c4800311a9aa1956324f3240037238d3eeb53b2,
0x159224789045800e15a6d3f30291857d892179901217e4aebc1400d9b512c00168ac91b3,
0xd869dcaf4d8ea22f08bb5dc72b1805d6151e4d71924a7590f2a70b752585faaa28cab02d,
0xe1031aef4ab9de770c50ac0e0062368614f786181007b00900017054fa4d2aa18ddd624,
0xa8005661c9890014e14d7e40e12555348fd0e0002216a3858002478e181160038569b98,
0x752585faaa28b42c1c35a4132af2a0ceb3600a892e0e673a7aad527dbeb30c4113c5df8d,
0x9429dd407a2a585e070048c2d11a18542a009edba4d0b6ef1a4416004fa4c37944f534a7,
0xb749a16dd71f1a401616d7c534e359915e16005141a2fd9b11e243c5e888c16004fa4c37,
0x58d1015505947873290a8700e1688cf6dd2685b8dc03e1e81c013fa1c44380003c467b74,
0xa854014da71ad1e313fda42c00e68a6415f0a80361a772bd363a88bcb61176bbc76130a,
0xd9ea86d4fcc8244b8711002880a0bcc6617e9f42cecc24005a27690ad141a09a7858002d,
0x5f32a5350e5f31de991a14445440505a7f3088cf80e008acfa4d30a0d8071a7d49a7650f,
0xac07000079632c84070000669c09a811c53f0e446553e0b0000fb920ae56a77dd48de3bd,
0xc705457a11200254a58dc004400dcae56a77dd6f5941ca8f2c3800961b17c9c92d15e657,
0xba47614b1590969d130ad153a35d9b7989af77d695ef3281532830001acc8af128020779,
0xd3bd363a88bcb610308fdda37c703802a28a4a08a7d118acf6dd4493c2c72e3e346eed77,
0xac54eab1b0f5dee6f1de6103c00353b6a630006c34ef48fc5e5b08bb46f8e1c0001c39b0,
0x8ca2c36007abe168b87721d2632006a22f0a593d5f0d9643bb5c93d5a1d8c310002c29c3,
0x2eb4a17080f549ad03827172f5f8dc82ef74b0d9c9f861fbc4375b1066463371933564f0,
0x8585c013e934aa83601b9c280985b9b61109bbc6efe17a965e0617004462b3da22b64c0d,
0x47c92081b004b038c05f1b24b45a48c1389f91baccd4da763c122c0bc543744994ccbbc5,
0x513889a2ec2f8b2a9f444d13da9f0ea1b7b84a436be0d80361a79687001233cc1674bd,
0xbc8780115a02de103884b96ee1b004c664900e6e7741b8ad0a7d26954c282925f1b42613,
0x72ea22f081cddaefcae34761552942ca7d11ba0969c630ad16929506ba4c5c9cf04b2723,
0x472aa32060043a28b809801d6130dd1015502eca6161e1c3496f269ec441400d869de9b1,
0x98014aa84d474d1539d12cc5760a57f439ab80a68b4989836b806c604b4010c035e6e13,
0x300244134e3b6a61b16856774e3384c0145a48369e28a70262627b206c004b12d3abe27,
0x15d7f42290d802233d9349da4c05f4220721b742c0d1bbb5d23a13bc8931c6215d4d38ed,
0x40e421b912ec4145a482eb01122e813b0d110005b5f148433a2000420441e005e71c2d,
0x934aa7a3752ca2a01e68adcc19a7d08992cfd7bbeb55b904895f962d8b73d5f0e8a74206,
0xbb5dee91d852c5646212d3b3d130ad1692aa1ac518d0ecfbb42812c9c842624030000d3e,
0xaf8a69da10e84801039086c2400a201b61a77a6c635a88b878733e88cf6dd2785b8f8d1b,
0x9ed074fb052adcc14087e69f4129133d7721238828b9906818001264b3f2cefad56e402d,
0x4e1840e000080807349ccf381c1e14d408e20b01c2e0aa8a2929317481a2b429f49a541e,
0x3c467b2693d94d69c33d4c14c42c5ba111a6901c00ff8156c14009f4983d3d68980d7a1,
0x49130260047a7cce58a984801a7d82f5a520939c6bc8f82028008a4a486bc29825369c09,
0x56930d02b09a6312500a000d665b5dd2369a09c1024c43bef42400afc824367b31489b59,
0x29341caccd06b3218d016ae6ecdb3236baed585c0129939c6a08fb35ac166e0a566a704,
0x8e413511724ddaef74afc76152090d9ec6174d2489b592605c006427a630c4cabd647f88,
0x900223150acf69b4ea2498120d05422dd0b0a05ccb748e6e425ba6502800c063d9761b1,
0x2e1d414aacdd4e8b8c86c01168a4491c17003a9d8e848850016b09c111f21ae1349959,
0xd0088001b8b8758cdb858785f76b8b9032a7b9428400058a915c7d0f001d414aaa9e201d,
0xb0d9ed033100898843cc863410d126c23917bbb6e14ea5386001b93beeb7aca12000b85a,
0xc0021018606c239a88bddaef75850214f86753c187aa178cc3c18001ae9c290bd7e4121,
0x9000d866a70485812004e295797f4168e2da58329e12049c431a768adcd74e0bb417118,
0x4723f760c0027d26954f524370c4b24b45a4cdb1e0da7c1606977e04980d18e47e1176,
0xa58282400964968b499b63c1b4f82c0d2efc8207981b0d3862101e001b0cd4eb58b0261e,
0x35d382ed05c4601400b58cd304cb357242200042237000f00134120f4e295797f4168e2d,
0x954a2a02c05d644020004e295797f4168e2da5830153e934aa513da802eb21ed3b456e20,
0x9f3023b113619a9d74b58b0c95f4c486cc4cac82c0a4db82b4d40a0069f60c0691b0cd4e,
0x351a912c9c529fc120048c240a964968b499b63c1b4f82c0e98977e41041088d8783176,
0x8446c3d769f47e22c0b71b1189c3554cb0c4120940138a53fa0b49a581c0e000100e693c,
0x692352e6c934aa513da8486076b55c441758aee3c9e3711d6e441008bfd779cc81784000,
0x85c3092c6aa156b2f90500040534bbeab20b2bd413928364fadb65898800025d3ec040c0,
0x4d3040a84d1b181b0d3ec63fa88bc22ece45829e5d163f2911293951f27c9788bf2dcc7,
0x92d169336600369f053623518fc8219a9d321626ac213100001407964968b499b0369f05,
0x180010a86500a000a7524284a2500310482400319b62f85dc6e419128011e138204c012c,
0xb820aaa2bc717db8305b2e850d3221e14ca9390b80088140a001bedfb390828609d076a9,
0xeb19b6811d095c976ba8bc10aec31f442f050a8b3901176245753410f32e0a0002c5d97,
0x650329e2d4d026c21338b00d74e0a8a67d5e934a8673db42486e1712170445a0de9e2f08,
0x100e69399e70383c29a811c4160304a880a988725fb9dd082714a453fa0b47a4c8e654b,
0x39a11ed620a8019cdfdfbde0dbeb55ecf41b0002eb02379671ab010a802170fb904c0001,
0xa54eabab488ac3310736391626075c63da3d31320e15a865c118610e7202d50d8a174d8,
0x1303a3386c4e8f4d71c28840a4c83e7202d50d8a182ba6c1d42a00d445dc8db526175ae8,
0xd8021109bb84d8b7d2e088b4155c2fdd4e80a54eaa91498ac333737d406b2bc722f2e08,
0x4dd70bf753a1368b4993a57a31000176b723c3f321d001ecd74e0b98c2ba75bb417118,
0x26564164da802311031365f340e2edc8337102dc0cf4e0b8822ee46da9146e82b47b460c,
0x265672e0b06002948a7f4168f4991d2f76ca120329e2d04da2095e0dd983b0884ddc26c5,
0x988725f30dccdb740c929b28a8c478369f237e410cc1d04e3ecd5d84426062609e858a6a,
0xa84a411888189b2f9a07176e419b8816e06aa519e9c171045dc8db5228dd0568f68c0a00,
0x8257641210ea32110991ddc26c502814000201cd00d369c4b0100082576436626564164d,
0x918385b2514d3ab94ad0997021962c3f321f0d56c320026136b219005271f0581a5c1c00,
0xca964b49074152e60d085c4e10d3adda0b88c01401088484efa110868028b86dc5c2000,
0x90876d1088498eee138e6e6fa24dd08b76ca0ac0cb355c75c81e05000151e9f90986a75d,
0x865c41800060140a00a2d2e4a0f000369e09b0014d84ba501e0a7135d269d231485ebb20,
0x9b14194a45471812938d42cc0bac930180096303612d8f8622ee446291607e45c49b683,
0x98b2062a62d73184cac82c0a00a54169229b2cc0e2074fca6a06e0380241210ec221377,
0x3c1b4f04d80e00563832bb0403cb24b49605a2cbb0d383a0b2d8d05e1227b625c2153,
0xa2d26980da79c012fcb425c1d3190c0df55991d741657c6270d965b63442e271554c2005,
0x3800020201cd2733ce07078535023882c060902a2b3e934aa7b4104248da057f52a5925,
0x7f6ce95aa92d146d4f05d65f8fa4b8300001014e781350238815159f0143da7d8301a330,
0x4f8a4c3a100800020201cd2733ce04d408e20304815159f49a82080287a51a7a86c353b2,
0x287a51a7a86c16f0f038301e0d05d3eb01dcc826412f9111ec15d6608eb704218681c8f,
0x404039a4e78135023882c060902a2b3e934f68208
]

private def chunks_4 : List Nat := List.flatten [ch_4_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 3 9 511 31 247 94 0x1c0000000000176800000000002ff000000000006fe0000000000000000000000000000000000400000000000000004000000040000000000004400000000043014c000000320000000000000000000000000000000000040040000000000000440000004000000000400400400d004c08a010000000000000200410008000000000000000000080000880200000000000000000800000000020040200d80000408e30400000800000800000000000800008000400100000000040000000100000010000040000124000086000100200000000000000008306000000000004920000000080808000000000000000840400000000040040448a4000000000800080c289000000802301560104104114eaaaaaea8000008008266666660204000008008888c8ccc0010020c10cccccccc022203200040824b0410444185544cefcabfe110001000c30c00071c1200000000200000f7564724646600000000000000000000000000040401040000000000000000000000000000040400100004000004004000000000000000010000000400520004244a400010a4800020088e88a88880000000004000000200008000a888000e2aa20620000000000842200002402100088028200840210200082800024a2800084020001fcde8fa7346dff2400f
      ((0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 133, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0xb121a79eca5780000de500c00b06c279c00795e7789e50014752d95861aeb5ed8b65485315f35add,
0x86acab08003d9f6789cd7ca250021e6561a89db27a8007a9e9735e90021c895957940068145579a3,
0x22417000130742005e2d04c006c9b6869b6001fe7fe98094acad9b0869956d295a6000516c4355e7,
0x172b06792299ac01b071df8c2df00232949bf9480086e236ba23001dd225fab780025c137e939,
0xb88002149b5589b001cd72d09b84006a8e37d959734e300057139fb15c0065db39f6110b201786e0,
0x409a5361e93e1de2f4797e554336e40020c75904694d87c9f83e1de7d4bd1e4cd552e3001bf70116,
0x8689716867a455101dfa142e4001cb725f17cd30066362e1382f56b6b9b0a4ee5002e372dc97c5f3,
0xb900075a0c725f17cc192e236b9400b52d6b76dd0018ca61ccb92e583181758ac4e2922f4796ba54,
0x786e0576a115c8b43ee7001f27d1e2b980026c378ea47706e28de4571116b92dd1e4f8b95044e0d8,
0x5ac5c6ba1890693651e01f95d5da7c15c063de3b16641000aca49ae8699519e9508a7d0b20178176,
0x107429366398571a33b913f4d1cd704dc8324791a3c400f9479bf7018ba6e98732e6676ddb9d54,
0x2f654ac0005516b171f56b9de9f268036e7002e6694f975647915c175a5d080137e80d80668782e4,
0x7563a91e456398f75ae3202e72b292a65ae86867ac176779e0902e7000574c460ac1e377df54a420,
0x246e4002e7b759d7c9de78240b9c006329a71ae7b20cfb321ab3acfb9c00704dc91cf9756e800106,
0x63e47b7586b9000755e0902e9001a56a0f9b9c00ba2e2419d58e98e3b9c4949cab9ee6b919da6add,
0x1857553d9818663eddbac004214370647619d5b766063eea002e4422e77cae6779bfba506981c1,
0xac176782e9805de035fa97413ac000b2079b29385061a201d765467a84077ea8613d989527d09aec,
0x77a5db9000b92eabae3a91d8e704eeb890671245949d6729812b2ecb758c63e9aa6692719ae86867,
0x706e24aa4575aec24400615d56193dba800a69c63d1c4949ca604aca6457139fb7f57607df504de2,
0x1402450842d4370647615d5618eeb75c463e5294dca2b98124400b9091b76c8b295bbaa3a91d8e,
0x6199d8ea477cae6639c1779bf4aae9b90006318fa6a3a71985754f44a9c470648080137ea42036e4,
0x2cab2ecb001a151acd6921ab2acbbb800b75477beedb74006559b872ed0018e6163abb000b92dd,
0x7b89b87e2b696f20018e63d26bc40065d9849af0002ed64a1a5829ab29c64299a8661c2199440eef,
0x1f48c3dde3aceb5096f6001deba6f5001f57e5de7e4004210b2baf40002508e36a042b7ec31bcc00,
0x1f457a44270a1ff7ce99bd0a8910f82507d001aea48ac42ef47f9b0bdc00656f09f6f0000ac19e91,
0xbd8006ba18a49942b10142dc66c293a4c0053560b3d95862ce6baccbd90842d986d27da55c6404f1,
0x58224b288764a0b83d94095ff721013e9cc7195358e941c1af1fe119dde178e01488ca0adfb818a1,
0x9eaf900153be2116d5b3a702109eb5be400785e3805223280c7ed51818a428679be00066d4e86947,
0x194be597be400739c883d6364ad95214c57cd6be800be5cc7fc271929c415b326a1178d50775db,
0x57d92b3a0ba6acc2dd8bbe211ac5b1086b5bec0078ef8786014899832a06be000b65485315f3595f,
0x536cfbedcc7f9ff09eb152d92b3a0ba6acc2dd8b550687ec71415dd211fa57c0052d5f52c0054d63,
0xa4cd069c43bc5212e4f8c00503a2c0d4107f67b29829001b6bda198708786ad7b62fa41d0a71af9,
0x3340e0bc0f3be2c1480593c05002fb731fe7fdaf1fcb78455476ef89d5983fa803285a806519a648,
0xac5b1086b593c0055163731feac9af1fe1176e75660fea00ca16a016edfb7f648784a6712519a67e,
0x4880c7ecca6ed510a400536cfb3acc0a5b4014b77fdcc54e4f78de180522031fb329bb5440500211,
0x4299282e0f639c6a5a9a62c0565db3844295415376dcc7fe759e4337ec0c02a0101400be1e378601,
0x721013e9c665e946bc7f8467576d5078de180505488457ecca28606014008648786ad7b62fa52d07,
0x52c0094ae671d8d3b5470014752d9b86487b5ed81140057e1e0159b53a1a51d60b29b221d9283d94,
0x9e49e0bc118bc9e0024c7552a9c1cd9300099d279c4ad7353257c0075147734ed4c9d57165a975d6,
0x93dd54a9c770559982420de510025a8e80693c00735cb4c95f0018f3f8bd25e347595f11dfa2967b,
0x7103e4151a1658f9203e0018b6b43ea69c69315f9458f4b49519e99a709e0883e002481642004dfa,
0x71dc1965bf9bee62a93a6a1ab98251000ba090fe9d998930007ce342a9d69aa54751c74589e000ee,
0x735cb3cdbf726678c9c49a8005e562b84e7588006fd16735c78309e944ba3f89e0026a928aa99c00,
0x946593f9bf2e9f32a9174ea7038254944008321671ef6002179c248712672789e0005925d229c000,
0x944007d5de9a0378e9d5988887e8360ca2dbe40030dfb6ed6128ca09e6f800234951d69640071dc1,
0x945166fe4a2a9179c24870d59964ba3f922660c632601be2b5be45c069511c0766edfd9ec320ba2f,
0x7524a2a602425d52b6339440027a512780016670488f52e9f32aaf900251735166fdc992a51002f6,
0x3a13b2ac9064eb555886be07ca85972400041522be0ba08a44bec003240c7ed226ecca546fa00116,
0x5c069511c1bb1d9fd9ec320ba2f1d8002421694556000aa7c5f3149516ec4b7f62e0c8ab00067,
0x90fe662f8ad6fd1dafe7f67a6ed61a309f0be2d1d8000d8328b6fe0024a9bdd4bf400629a04eefc,
0x750e84e8aa7ccba2f20a5580083259bf5d42e8aa4e8fe6ada8808c2002fa2ae0145cc255a0c964ba,
0x9c29c920607111c71876a68c200179b0162578032780027803bf07685e6730956859f03a07600251,
0xa302f8b4308cd3e9aaf67565371dc54c8c2000036120280dab7c13e7589393a532e13e0002985c67,
0xc262d94a6acf71ace3d2cc71043806487843f16420074137f6172546725e99a70fe181989d4a1,
0x589cd7251658800589e9832fc5880075a597e2fc58800166f9488602529655800651adb3eccb393e,
0xa6a966cecfb3acc21843805050fc47931f38d16200df075a03755e08ea0761cc2001ee7c1ab7c000,
0x11e4c7ce3458803bf251831ee240a945847001d696603241e045a072a651000c24f956921c43d1c6,
0x75a3a80dd5240007b9ab50628220760002955afa80648710ab3d11771a9aa58766cefbb3eceb303f,
0x8b4950be990bc008ce5375493000031d890938ab78a072e0885649624d321d80080d416a0ab00006,
0x71043806487843f16420074137e9fd6ed51168fea31989d47657ef60bc9371dc54c82f000ae0c133,
0x9809e0018b6529ab3dc6b38f4b31c474ce3972e169ee611c00278c211d8b6513ea6acf71ace3d2cc,
0x2a5f3750ba2e24a48a626ccc9805d5b3e3a8eece01acc9303f4cc00b99f2751e2bd6623080069daa,
0x7196448997ad696170c9806f86ce170bc0067c9e928007409e7a44755a48710f471a96309cdb85f6,
0x928037a5d04cc47b12c0515490a6c279ec3736e172ecc215f67e4da2a5f17cece408f4778bab3c5e,
0x540050010a40c8611c00011ec6c804000450159282e0f2ddff0bd9b669600bc008661c21e1a8882f,
0x2e4b63dcda001a76a89e419c7278000150a51acd731fe65ecbb307f869af9d59b8661c845940a5db,
0x2f0149e00da76aa02278003689e7a49e0015358d4a0bc2f001d20149eb99f274de23d1f8731ff,
0x898854cc006398f5194ab34fe65c05b2ecc66a198721a2199441503225cc7f9ff1fcb79d9541a8da,
0xb2ecc6510540cb9225fa1fe759d86926950a586d04e44268007b9f06adb26da1e8aa288699366e19,
0x8d244241fa1b4a29f80f0422f03c000805a13dfa7f4fe02c356622d9e49f27c0051acd65d9a8661c,
0x1b45a9e4fe6600f0010540cb971a9a03d50535611a45965ed18d2d0242ce9dacc1fc0f0006f27e48,
0x5346f1b67951400168ba550a20019b669600400021e1a66e1c03d8b6529a535c61bcf4729c490e48,
0x269fe7309a001453d1cc7f9ff2dcb65500f03c00b017957949001ca711f390e482e4a23f92266194,
0x7a55e789f2725cd45805001f87d1c957800165501bc9f27c0000d335240f03c0051acd652cc21847,
0x64a0b83cda0bc9e014108661c21e1a269453d1cc719fe7fe9a2dcb662d54414b97cc0f27e3458949,
0x82d95862cea69aeb31c6218f44c5ca711f3920b9251390bc00bb6ef86acdb2c0f0021d88004116ee,
0x278000bd0a4d9cc7fa9871946b3597b2ecc8687f6bef09d6110b20176de15409a0019a51960b3d91,
0xa6e926ba1a65695b814db3c57b3acc27e11279ad096b527800785e3804f7079c49209f00211acdad,
0x3dde16d49c85291094267cc8cb32ceb409f15ed2a65512a06a3e08c00161b449f0010a4d9c62b29a,
0xb30f4219c44c648164944e48c00192bbe0f7209c001ef795ea6d89e722497107da4e1abc02c1a601,
0x3def796237a9b62688c0015358ed35289c7bde588c8c7a99a6460f6d960b3e9a72195862ce719ae,
0x6699192160b3e9a16595862ce719aeb30864c53925094001ce03d077bde588c2f7a9b60bc00231ce,
0xbc5911f4002302f54d635289c7bde588dea6d8947220f925917107d3ae931a61abc02f000ee41dc4,
0x7286f7cc262e5292f5541545cbf9fd9e1b71b28da64122300054d6310e01b7c8c001ce5289c7220f,
0x9d61176de15400f000ee41d9a5194d582cf7119182e0f65618b3a9a095ff6bacc7188611d316d08c,
0x81c2f0018c0bd8f1f40f7bde588d087a9b62318e5194ab359a65ecbb310a869cc7faf01fdaf0b201,
0xb1094000034cc8cb014979d9fb108c001d41f5e275a07969aa6add54f48c0025d3a98d1f400788b8,
0x2e9543288c272c479ec06fc9a94a5d848b823000741c7715322700052dd47494726800b014979d9f,
0x75a031f5e063607964a91f400272c479ec026a59759c99749e001e984a0c6a95f26800729f38c8b9,
0x4b4108661c6509721d46582cf889c44f98bb3a9ab31c62315358c43804bb2f5ff7ce34278034cc94,
0x7fe8c0c06c8b6990586c0018f1f4fe1f4005194a651ca7ccfd2e49e001ce7214a23000014ee41d1a,
0x9c26ac479ec00f9d574ce39803e001ca7ce432e4a23f5296518b6614da686f074137f67928431,
0x300592ddff3f5944f98b536cfa6ace718137eacc93c860f8034cc946109080a4e6a9ab288764f405,
0x16dd87620114050000f8762064a0b83c8c014ee41c108661c21e1a8889e7107d920207d46c54d63,
0x8804503c0000402791e87aedab6edc012c7b52c9b5805bbadd876201140500001009eb7b40401000,
0x955c72e8034ce025503e3286c001ad6c50511400806077803e00097168a27ccef550aa04000b761d,
0x34cd874d2020f8ca552062e9f3780aa820ef680e85c06f0021a889a466e19a903775d341166d,
0x55e9f651d74147d0015a79ec13386c6c8878646f1d970b15cd4d062b196d1b00071dc37d93461c76,
0x86487869a455ea4b05af784ce0de694d26d9cc5b1b00066c258794e86887120467e9fb298319dc7f,
0x250009b43791dc1b8a4575dd69b890001c770d16230008ce3a9223b1b1cc7f9ff2dcb0550ca8047d,
0x9b59368c8541119221969d89e001c7635a04ac9a0009071d34b8885915d7759373d8b070e3d979ca,
0x3ddcd71d0f1cd59830803a9dc789732780021e1a6919b1aa1c55ea4b05af1fde1252697a45c2696d,
0x7510f394808249f001cf27a1966d4e869b2120467e9fb934a60c4b09dc7d1fe349169f702e26fde1,
0x6bc7f64da39b5192159641276220a20021966d4e869b2120467e9fb934a60c4b09dc7d1fe45595c0,
0x9161a64c2f701d46919b8656aa9085221fa7850f772835cc712780027c87869a466c6a871575b6c1,
0x2e1a466d76a91e128800731fe7fcb7550ca8049e00d33670a2635a080a0346609789d66c9b687a34,
0x8661c21e1a889a45b59336a6d479ad38c0021504758b88d0da0018d6820280e09789d66ca058d21a,
0x9b8b8518005b6c65140000d3328ac55c0e366e1a6c86f91d3e1896db18a2001349b43b801af4f800,
0x9a45c3bc9a7a5f670cdb8c92b725e05d947002c55c1cd4d2e29154518a1921e1a889a4a91d711655,
0x524007d9c37e4db8c8aa725547c8ca1720114d2b14c008648786a22692a475c45954ba550ca805e1,
0x464ed1e9c38b2321adc98546b001d614c9a6658d1448d800ea3f1af1ea0d8b1d7760f7415d965172,
0x6a4fe0406c2795a79ec1338a2519c74d2e29154766d4e86a246c88739a1b961497a49a6ad8d1448d,
0x8e98f634fe041193b58a70e32725812e8aa961b26da1e86a2266c6c75eaaa919427800116551b000,
0x8b44d00213979d7338005689e278007a5f67e5d670c209223263d5e3f8ba14d543bc5c2880061dab,
0x19b869b2934b01f47d002198729c21d940856aaaab2215d74dc4d5a1db1c5fb9d40a398001444d,
0x8c9c57249e731ca7f9ff2dd543285c8041b339af55d976cc7d8661ca70e621d9309dd65aaae2149e,
0x8656a214887e90f772836ec716002f001cf71d34b8a45289876ae3a50d8f634fe041193b58a70e9a,
0x9dc2f002199e4876621a2880061e3a63d8d3f81046603824ca759b26da1e8d245869930bdc07519b,
0x321fb290a19dd46000701ba7739800731ff2dd540be020f98d328c87ee333f8330c4a266e1a21c82,
0x1f20084daf5280032951298a128949000fe3286f545bb1bc0053a1a6c887518fe1bd470008239954,
0x1bc004d2020f98d8ce3a51d9b864870340c7e9fb8886f5254a8ec1325a9a4858a1bc0075941485d7,
0x7510f52c0018a19870da64d470009e00d33671a00bd5ab046f61e3a63d8d3f81080dd68d0ba2e181,
0x6506ca91d75400051df67e4a97c5f38c8ba5505c148ef5340000d3351d349b53e6bdb18024622dc0,
0x918ad22dd43c13e000620de1954c003f81052dcd4d2e218a198724521c858894d7a5ab64d044ecb8,
0x31201320000cc319d6792099b869500015a5c1e7b06c55155063e338e9534d2129b53e981af7fa00,
0x19b09a1a6c887121fa9369f9d8b0784f743c73200ea789dc5cd60002020f9500018f8cd507ecc8,
0x6ee795a01176e2dae05c58c002c0f7585fb7f40a0d9dc1ce755cc110a62dae05c588000cc319e561,
0x7f62e0d8738b5681704b3bc73001e258a4d58dfb7f40a0d9dc9d4118b45cae1e176d73588000d433,
0x91a470847c701d4ac8551ce338ed617ec0602a761cc00588ea3d912974809d4111cd6158e4d1cc00,
0x1bd3e001ce41d0a4d1851adcc7f9ff1bcb79b5546bc6a32a0155d65541976cd94735c1a729647a59,
0x551c0750ba7cd3a2a964001c770d067d909755c591a3ba69c075afc4499475ea458c0041d0a6153e,
0xb15b16b54540d1e6bdfe64ee100d790016471d0675646751f66364858d630000380950681d532a46,
0x919c0751f66363b759d7449630000380950635d532a3b551d72e8459559f0013e58dc258c009b570,
0x71c9a3b453751d0001d675d276a80091dc241d0a1ada700073569e75e563692a467dc74d106709d5,
0x36d2b38c007400380da02e1e2221fa466095d83677193629b678e835ca9a3adbb7668e8bc1174800,
0x8e1c35c16d7354d37800692a469d85755073e9c26b6616aa342e95432a42170ef7497038c03895cd,
0x534003bd4336ce3002c16be13250940015ab0437214e34f9c291d85754fa4f59437aa43aa036a9d4,
0xa582106eb2135686e62d0d5fd0d9f3951c953400241d76cd37a72960841bac84d5a1db1c5fb9d40a,
0x9c1ba29d691634701d4589160ed620009455d6565c372163a91dc1b8a45758f638c5c536136ce9c,
0x65d942153b64d626ce13785d275245759d79b962000f03d8837e9e29d9dc5cc7e76e8174800a7296,
0x91cb763d543f89f3285a804878699b1aa1c589e7b047fb148551593465024119620e765880055d65,
0x750f443dcc7fcb674c0079ec121ac52154551d93965042e5d63de45701d20010742985731fe7fe3a,
0x758f61a1542e9f3950a91a0001aa8a6d8687ee587b1ca2a8f4935cc7fd611a0007c632149ec001c0,
0x1a0680019b6659a5fded002198706821e1a1a000615d54f5d2001d255d65650854693b65d9374e45,
0x98d946b55758800589ed8661c21e221a185755d23b98f729f39b0b9114fd55d941a0008e98f3f810,
0x615077b6198708758a221a0000be3a3d18d70203915d681c00615d57492a3ba0363c96729f32e4fd,
0x731ca3d0680010742a6d731fe7fdaf2dd5755197328c83f962001a081c2f6210a0bc0061dab1a207,
0x7fdc92da593dcb9850002dcba7fe59b8607000031a202541d50bd626223a63cfe329542dcba7fdf3,
0x7b0ef9605c6c9b687a1a8899b11557651052d9ff7311c6d0c7a5afe7f44d6e96889800728f4459cc,
0x701d465cc83f810965608661c21e1a888731cc006223a91d8f704feb8810915d6851f32e4ba9b954,
0x40ca1f6015354d001d4b89c173647b9987588008661c53487534004d26d58a01705cd6be4656557,
0x7121a7daa82354345cdb234001cd6291a457054d63cc88e99761d575b5f6b05f954c2030873000fe,
0x42488edd7aa087ae05c37df54e8521cc00321a865d986597f53400589870de1991a458dd9b705d7,
0x40ca80659580c800073bb1c6b118ea69e7b0e3362cb04148d4d260705cd919c0752e643c8b534fe,
0x6c88711a197ec33321629147d208a19dcc8002041f47d001349b5c1735af9195955dc07519732204,
0x706cbb893486acc916ed66e19b05d63f8851e4f638cc800154320736846b1cc00632eda694e869c6,
0x84c90250000801004c1d7e9fd810060d5b78ea2d9fc11580002dc731cc006259eb22ec8ea47b358f,
0x9e19a709408013075fa7f48a0d4338b6139e67e08db78ce0463c1d000310463384c002516555db3,
0x9b9054e5617ed942280c80557028459f0350010742985731fe7fcc81ce20632eda694e86a2771825,
0xa49570859766a9ca24240d4002e95432852804f23bc1b1704d1cc002d8258661c582147ce3d2e423,
0x86a27b2ec8538350d400bb0ee711ca8c894000357fdcc3d1ca7c5f38c8b91ce044e5296ba1886c86,
0x1e54550da37d1f9082147ccb99b8450d40089aed869b281258042147cdec2e95484c008818cbb69a,
0x74007492d4a4e085000ba99d84c008ea4763dc1b8a4575894b343584ec8b2e1ab32ed79cfe88ac5,
0x4a9c0729f3734942e5593f527789f28518f9826c6aded8661c2208565157115b19f14020a1a88aed,
0x8395b6ca2600185756133b92a729f1735f77c9de0d400b500fb580f0019283c1d6b1880d585754ee,
0x2ddff429cc90c00b29e7b06c433d7c8a800898b77fdcc3d15f729f17ccb92e941675f67c9de8a000,
0x1b4003b92d700799164a00094bb1c03ba440001d03d8967ac80d647706e2915d68aa1a56eed88228,
0x769db9d9801a8505dd4b1b4001b5d3412457586d0008021675540ca030437ed83782068d5bb1b575,
0xb06ed66e19872c5882223f94564d3b465ad651969286d42aa49b5cc7f9ff2147f2dd049d5e2221fa,
0xbb1c661e9a5418c328fe52c001a2ed869b221e0427d4b0018967ac8676478e98f912cdb2ecc869e7,
0x8119a5b599540ca550b72e9ff7cdcc728f452c0041d0a731fe7fcb75514b5358f80a3a61d4b0014b,
0x8d2592a9d6552033283e6acb55024e001c0729f17ce321cdd30014b6223a9118f1a2ed869b221e19,
0x923da2422938004e4b97ccaa55044541ab2154093c00596c159400041d33d1cc7fcb63dd112e5f3,
0x264006bdb355e4f001888ea4463e4e3e2046ba1886e920856593cb6219ff55dcc668f4a71c0729f3,
0x203825e2771b78167e785db5ce51001659b5ab21540191575b47f64d04408882667c9d9ae65a09,
0x759e26ddb0916053c9c0751e145a7260c962f8448d27b0cc347f4990023a8cd8708d50585fb03253,
0x750f4459cc7fc962da343dcb92640041d0a731c67f9ff094278661ca724f8465363c996818d80e09,
0x2e5117e0db2a98d551289984417201229fa08c1b29a798b4112640000c996224e8e98d80dd6915c0,
0x99075c7716e24c9093ce45731c67f9ff70dd609427866378ca9c63dca7264f38d6033a5e144b6,
0x615d541cee4a988729f3910b93f527788bc7c8be809ab7b6198719455ec121885500990001d71cbe,
0x809ae75a45701d4458968d0a63395765c64a250519465002c11fc889f0ce0008a7e8a6944a600099,
0x194009163475036459109ac3b1ec4b8b07b002044e1ae758ce91557701d41910f298006818d82603,
0x75c52fae23ce4570dd758232979ca1940000e53195659b4850ddab91ca60408a74dfa1edd675e6e,
0x551b221e191f47b00220bb58c8694e89e9a265ac685a641d0aaa9856a5cc7f9ff094278669c93c65,
0x3cc5336ded14c0041d0a279cc7f9ffbb4b7869546c8878647d228006b107429cc1adfe7feed2de1a,
0x6ca0496053716940cdff730f4729f37b0ba55033000b75524d119ec7edca0cc313d2771fc3300109,
0x870b975cfe7e06a2698d254fc9998aaad9455ea61fc8408e760cc003b5f6634530021966d9a86957,
0x620330023a8dd881d8760007b229888e85370e32729c93b8f40cdcc7f9ff21cb72da1a550f7bb59b,
0x75507809ac621ab911ed8646821eed868330001d2fae20cd857552a07400915d61d98f0cd8e91107,
0x1f4106363b0bc006847b1aeed869b2812090418d8ec99001ac6202f8eaed63d8d86a096c86800185,
0x74006806841d0a731fe7fcb75502f63da98e94d61e020bc002642fbb58c86a9a6c887865c681209,
0x6ec716002f0000f64a0b83c65074030cc2f52dac685074286b6a5cc7f9ffbb4b7869546c8878109f,
0x1b6cd63d8db2ecc80e028261ab05d6bb59b8661c9162046485221fa701d46d99343ddc3d283731ff,
0x920b11c831064fea023032809a1065000b77fdcc428f4701ca7ce452e4ba759410cc0064a0b9123a,
0x6bc3b84617325b260ea016c33002caae17a0ec680022a5f21a646ed66e1941d0a031fb639cc7f9ff,
0x82e368f81e195908098d8ee48065f17d5ca3b8f4731fe7fe9d2c4bb2c1433bcf72a1d73f8ca1a2c1,
0x7ec0c1940082e368f99007a0263648065f1728ee3d1cc7f9ff1fc239d4317ec0c0ae190c40089833,
0x80e0275a45700f4731ff09464865402142f00190809506341e8ce48065f1728f4731ff08c2586561,
0x42a116bc33001ca2a8ee3d20e1fdae9f031000036742f0ce20bb61a89e2ab2ac10c4659123a5bd8d,
0x1e49a38df241af51b400882ed86acbb2ac133d431e43c801413e1d70e4332e5f30c592b364419400,
0x1c8007c63206471002431946d89a282ddff429cc1b40064a0f9123ab345363ecb70e1a8caed724fe,
0x3d116731fe7fdc9a74b03dc7288111bb4a886a0eb29ae1fc399f02f002262c4bb38d434199dbd5f2,
0x8842f001b64cdea0bc000758967ac80be130d4030740091c2f706e2915d61b60b8da3e64871728ee,
0x8c831001856112a7360c71e0f6480f675864f435000037b9f06ac2f8822bbb61a8a5ae8621b64c85,
0x189b219d91ecbb29c1b0610b8943914790f2003e03164acd910310022a6420b8e86514c3870c31,
0x728a94586d001c771610b89323ce451d9cc719fe7fdc363c27096198c960a71ca2a64f97af675c65,
0xc40f539926320b83e9a1960c849cd61dabb8a448e96563c6d7c5f38c8b81ce044e1ae86c850c400,
0x41d0a6498c6860b83d85731ffa6aaa194258660c84965215cdb886d7ce458f4b875cb04dc3100035,
0x6b00f41d926860b83da91ee45b89cd71e0c1c8006143541dac19400882ed86a270c59e6b1a603d4e,
0x6aee21b5f39123a50cb85958f2547b6c9b687a1a66e19216a5411931b400812582e9ec5507b0019e,
0x8c887728a9868f4bb5cc7fd192dcb664d8a5aa153de9a215b675dc5bdaa6ab9b31b4008321273587,
0x8eacd63ecb3fa1abb47d0000f64a0b83c6d681c750e10b889561e451da4463d8d14c8a70ded8661c,
0xc4651c86d626c86764770610b8943914791f6262edff730f457dca83232641c38e8530740064a44,
0x6b8b356c650020b095ff7310a3d188669ca7ce4455d6f2e486656184e5316b8b356c310001d0bde9,
0xb2c121ae24d5069f5409147920198a186d000257fdcc428f466991729f355d6f2e486656184e531,
0xb89f77348a002458c9d670df41f400728f47329d2b0a845c720019d6413f6219a646478d9577040d,
0x6456f22800266461f5c17287250cf40f200731b0ad89e001bfb8ae6734990021a56d951b4721f5bf,
0x7c49e5997c79d9db1545356e67c9de22800b119179ec39049e0008a6baca862c1654cf279904fd9a,
0x1c5ca725162980003d9eb20311948a7a59d27d902797c228008413f7058891c9f0008a8aa1a56c72,
0x3d15f621c072a0c91e32681c170c9f14d908e89f0020b299906809f298008309e73565b8a100de36,
0x914b97058f55dd64c90821817715394c66e1e4bd1161855195170c75384d05c007a4a6095ff7310a,
0x5b5a050d77334a6002769f407801956c21a2980082e0fa68257fdcc428f46219a701ca7ce478ea44,
0x428f457d8866991701ca7ce4755e451c6012e426706c1219d64dd394c4852cd06201e07ca6829996,
0x8c0370180a5aa863487955006001a06413f622478d9c107ae241871635ca9211670ca8000257fdcc,
0x8d872000a8266459187d759c1728727d0f470dc9731fe8ddf2ad9b063ef57790841a40a605606e36,
0x8d96d0342c65a769f48064d042f80026645919d6705f41c9f2724718d9880dd342d800bd5060dc42,
0x869a35b6f00b201959e005c0091646759c12f89b665045b5a566940428647fdcc190004d1066219a,
0x7d46a148f81900027c1729806279652d86470162b88f4705cd731fe91e9d621364fcac696b63e5b0,
0x62037701bf41d0a479a9731fe7fda54229d09d252b2b6551be6c26b86995692185b47c65a919f45c,
0x71557a60477306a001652d864b8a45758be0dd998f96d6919a8690abddcc7fab66c064001c191e46,
0xb05ca55cee3d1a46a5cc7fa1a4229d6c0acad864001a06406a705c78f18f635251a8004d1094d59a,
0x27dc171e3c63d8d4949f002e24d106425356218d716368de9810c19b86e95d89f000641a8992d87d,
0x63d8d495330020cb15cd51610664a600064569e7b04b627ec55c14573599b88be915d61900068190,
0x52c00191e94ce0c594a6735e78415a55c376919a8fa1a42af7731fead9b01900068190841c171e3c,
0x669c08d9571c4437294b5c176535d5611e9190004a9c171e3970c197d4ea32d4d001cd7252a7d984,
0x66d925bd4b001ef8762359800755847a5600019e03d92685ef875e588dea6998c6d864615073b988,
0x1e637505c3064c93dae95dae12bdff5a800615073b988645c08d8717294b569605357610e1966966,
0x630060001d6480f6263691e3e706e2914715a9e97d9c97c856bd506158006419d4d210419437598d,
0x6455a0180003d9d4fd916696f6546d861ae1b4002a08a2a0007a4991f4b6916c1759f47256922806,
0x15a5c1e7736c529ae251645665d62f8560014b159ef875e5599ea6d806640a81b58c681334fc9f,
0x45a30724c65d856001e97d8b6725591b4007be1d795667a9b62796505c567a4b6158002298c05c17,
0x866e28800c914711b59d5f143b11911e4672edff79ec341d0a4d29c1818e71842aa63762dc406522,
0x1900615985581073b92a62191701cd8d8715c1ca018001581d6480fb21898aa3691e1a56dc1bb59b,
0x1900064570075ca7cdef875e5598b97a99a3f5276d9575b5a619599850f963d938626c114560020b,
0xac00f2158c2469a69504758887ea3804c650001d251ca7cdef875e52e59a3f5275b5a666614baee7,
0x778c05d8940026063cfe4b49781c8a001ef875e5599ea668257fdb65746519400679a103c6d00213,
0x5683c645c2c4711e71b61303c652518f7492d6aee8880fe229543285c908560025c920207d642,
0x79c94190656198f03c56001d24b4dc19400192c861aca4b4fe5acbd1900003d8f4b4fe334bd55064,
0x6c6c15008b802916bc476b618a48211900083159159f2b99e2779f17d4fc579ca5c2c4645c41b60f,
0x3c8b8018fa46656bc476b618a482108400b9a136400f3e58c68192195ef7956663dea66a656d957
]

private def ch_5_1 : List Nat := [
0xd4000861d6480f6192d4f4fe38021000647a435641ef795663e5ea6698a695b655d3db048661940,
0x6b1ef875e5599ea6999a095ff3f51855ec111dcc0d60d78d76534cb90821001bc6be008687c86195,
0x1c171e3c194006358f49464001e94cc5600185581073b92a621c0705cd159c783e39645c33a821,
0x2500066886415d7836a36f1958688a001906806a56864196e24d24566886415d7836a36f1958686a,
0x795667a9b61586a2647d91646759c17d15e725c37e5f28def563cfc420943e1283606a000bd33554,
0xabc7d001d69c528250977d65e779df5d89f001e97c9f9778428045c06d548c0ac072991f400649ef,
0x2a0007bde5599087a9b6095ff7315ab048a216aa75d056c47d681996353027ebc2b2926ba1a6d067,
0xbb55aaaa1a75d056c4b6268ef7a5f236ef54ac6a000a85505c341f59a5762fcb6000ac2aa92961ae,
0x2e0387ea5504c7d001e97d9f9240201f4001aa0fa69c7716e24c9093ce451d9c363e327247d075ac,
0x56ae179d99b154524000075926b20f5c15aa6aaa735e7b8934b1645515d718a19871056c47d64d20,
0x1ac6a001a66306a5947d7bde5599ea095ff269cc5c15ab85e718ac55146a0010a11d9a55c9a00170,
0x216e1419ff2bcb6001044dc5e75e0dae9ad2d80041d3e3207d0019e1b40f1aa1d881926b20f41d0a,
0x2bcbb001e97d9d6725f38f47d6223a63cfe2e8b68659b86acb6cac81ecb60008721a1a8899b870b6,
0x3f8bb8661c21d9386a2268d434ec976b60d9b9d71f40066c90189ff86a24418b7b2db264ec893504,
0x83cb61f61029a1987037215ab21d938e9434ee224118f6b4b83fa0d25dd79547d001d61f5888e98f,
0x410fc200730000fb222a2d800876200755a5c1e7736c5b89459147d03d7c5c4cf3561a1f400b3592,
0x7a98f1ec5e00219870871cd340dcda8e85e63e921edae17800620868e98f1ec736b939a488917a7c,
0x4d0258798889dea64e3a2dd0463caf93473001e97d9f9759c97c5f30823217862b85347fd880963a,
0x1ed04409d60e1fa72dfe840136acb8500866c433955d717800214637fee11ec0029862241ff75906,
0x18ac55145e0001dbb55a5c21a79dcdb16e2516452dacd6498c83ecba6ac85385e1ce198708764e27,
0x1ce0c75ab0214913dae4b8d081f40072dc93cc73001651f45e7bde5599ea6d82505dff56970b85e7,
0x304ec24400805e07ca686ac90001ef795667a9b6095ff27a4183d8866a47bb15d704eeb89c491632,
0x7d87e9d4af840b56acf67b6190e0879f2276b82393451001d6780f69a0b52bc00831812409e000ca,
0xa69c6428f4621c071247bb23a916327052a63d324b4512a154171f52460106e2d0449e57dc97f9ff,
0x19dd7a72b1859b31f40041cee7b619710878c96b1cdff2dc7d0007d076ed86aca2dac86498c83d4e,
0x711d73baec646b1845b3278007a61061dab50c7d63aec8dd91649c44280f898b64587986ae55059b,
0x961f636cb5000850dcf6bb1c93ba32710af0000f898b6624e72ddff8694357c7366c671e632a7141,
0x1899b86aca6cac82d5074298ebb1c661c8da69f662dc97cd222e95492dec234006219a8e97f63dab,
0x736e2916461f5d6236e14d1ff6219183cb7bb23a898ee63dc44b4fe8c8977265d1f400279922be19,
0x5f51d388af0011cadd941faa193007278007d9f2bd4900018f4b4fe1e49781d546045c3289023400,
0xd63a54f4b84c13000388926092e3584c53c92001444f0e22ec00344d4548b500148530d618567,
0x799fc6f4d1000be1315534400b5ed8b655857167358d0000af2d4be5544c5ecbb32000174544b8be,
0x9d5da342d52bcc8601bb1c1fd9ecd13517b2ec8d001a2744d4799fc555b81d52335000345a2744d4,
0x86a2266e1c2419d50c7919cfe44d414869c662f575c605d859326019665f9a09e71a9aa798b0687e,
0xa681a2ec002f97b5115538923474b42ec00419094d1886460fbb23a3b9c48c88d03e262d8b72a9ff,
0x390e248cfb474542d1552ec0057568651bb7f51cbf8c62f8002ecb557568651bb1c1fd470d471a7b,
0x345681240028a7a0d04c000bebf9fa2d67a131555b054124923fc49001322789e000bb2f8b55ed44,
0x71090bd632675762a9431e4673f941a719875c59326011825997caf090bb279c631a9a62c49130c8,
0x410f61263a6450a249ab7e49030a6408049001431e4675069c75eb1845b324800639073b92a6460f,
0x7d9f92418e082622bc00bb23a63d2d3f8972ea592780003e262d9892ddff86a2266cd08661cb5485,
0x16b605b2395a896cf63f8e02bc00b8a45919d62344964a0f2beec2792a604906ac8d0018861d07,
0x948ba090523f84c5446e1b8006c8878659b538b54e8aa7ccba3f8e6208b5000e56a0f63fa5b380b5,
0x6fd62265074280f639c664a33980af2ddff2d61a66e960886e45d3a37da83d8fe38051000aa7c5f3,
0x70d2a8dd8e1b800705c783e476498903c5e0005eb11e7b0c51876200747d8308d7064791988625c0,
0x8e8fe640ae842a97598a484af001a06740f234001b87d8ddc470d161b8006398d4a87d001e97d890,
0x1e4972e93e961ed865b221a22a9c6c75c95002338ddc37d8f37148d50caf64a0f1d8af0000f62479,
0x45020161f55d9df2ec00aedd71b0f711420161f59d1df2ec0048541629d7ae60d6b4b50018f254fe,
0xa681a068000f49d9ec3d0003f77e400fc007d6fe77d762fcc58051b06d8aa68be000bb6c60d75c6c,
0x2d5d60e1fa2ec24930360d032130818bebb75ddb450be0fd7610a01029fb285800f6b44082e7167b,
0x4199083c9503c793f81a21c3c8660066ded664338917f75d944881a0021a8899b19d988669c21460,
0x700050d4175c397ea0d0d8340c9b18bea77601c7ee318c012102002883c66e1a0b8002358d50d2a,
0x15000100d948d1d2d0400010e454b4100005214c184d64750e5f8d90fc00836a76c43d0001c049fb,
0x703d75de176d224dd142064c01e0002e30311756edfd0fc54549551d4d71014202c001505d34d2c,
0xb4110002097db602e9c0b44c072970f5c50441b785db8c0c45d5bb7f62e0d9d88c40b000241804c,
0x34198b540b01c81029fb4ddd70e5faa9c34048a201c0004467a72919300701c003d6a018007a7276,
0xb77fcaf14dc38c8aa1cc6e56ac1069e97e5f2241d67792a419f8900ba3f98f03c2e33cdd8699b,
0x3480b0021d8801d17ae29164601e2664a0f1d85363dc33fa3272581681e97c89034906550e31e407,
0x2def79566421ea6d817605a07a5f2241d6348fc550d81e4f802c00076ed6055a869a0b04cf7c954,
0x2268397156dea075ae86c17794110005370e327246e02e268397156dea075ae86c177940b0018f,
0x7dfb5d01612e2f0440002e3770d167d8f37108d715430458ca69927bde5599eaa61b605dcb6040b,
0xa686008856640f29f5d60a82c804f6780809a2757683004691038087ee30050529ee856dc080005c,
0x5029a6c5c58353075c60abdd627d281e40e002338def7bd1c3868ac19df63b4f365618a648d71695,
0x14d8f70d088c8ac726926ba1a19c0e7a490759063f15e214bd3e138360080008d63464215906660f,
0x632cd022ed64a0f86a9a1dacb7145363ec8425c338e322a008001ef795667a8257fdb605d5ab0408,
0x11dd76be0d0380070e32724aa3e0ec6c88720a1997d9a41c3365dd750438162765d82c805e103800,
0x5beac669904d0110001dbb58956a1a5bec133d431e43c8000e7d8538e9904d21066a19871d665141,
0xbd1c32b0797d8f371411869958601421934640378e8110013975e0dad5ad050006b83c86200655b0,
0x68002358d50d2a418ac1e5906648550138205d60e2b49f18a6ba9a869c519d30abc60050008ce37,
0x7bde5599ea095ff6d81756ac10445370e32724147a490759063f15e2141a1e4b342c08000f84e0d8,
0x2c8b2ac133d431e43c3e2912aa32231c4050007bde57a8250440072c733ce3270c0e0000803c0e,
0x56ac10dd3f235e926406002e29164602c081b80e7fc11bb4b786a2709c1403d8c64a0fa689c71808,
0x55ec121885500080018861d3f01c00018211a85101c087046517a47919ef79566621ea41db605d8e,
0x8681e0342c66995921579f4197d6c1218436603b5010820067a1a913345b60c0b00185611078099a,
0x8e8117fe458d18f701084f4f42b0bd73292569aeb04880ee00a187f038006363a8cd90bddee0f93f,
0x1e4cd5500e0018d192036420b83c78258117fe458d1c02f0f4605cc0500002e0280d9082e0f1e096,
0x891c0e0523a642027b83e4fc1e0342c66a488ed57065f5b0486500809da7c659ae5fd9842286,
0x4f49661a3891c78070006300e0520fbb0ee710176358f4f40e0023a9218425a0305c00641914fc14,
0x258780c6458d15a700bcb04ee3d03b216006be2b835e25da057841f0001483eec3b9c07101763603,
0xe0224707d8d8e9907b83e4fc1e0b19a8ed6f1e1958627d6b99656e8802d8a02c0080a036420f,
0x2c00655989f4210002c0b64207c0002dce7095a91ec1615844f602619902140f5018f219b19840b,
0x700e03c0b0000b019c171e0f73a476415a615844fcf9b053d668865008ba441f0861a5fdae86098,
0x2160d068117fdb1502bd360b33c80e0000b00de9705cd71ee6751c38e40b0008d01c0b0520f71dc8,
0x7ea420341c000037a5f67e406751c3739c291a328e585755c972020419f256a3878ac16a8fc7e072,
0x83c0f7218f56ac121540219b1984270000670a47615604f5063b5866420f70c0f6318fa6a4808013,
0x82e3a045ff6345380c2eb04858add475a450c000569577319a4282e001ce70a47615844f50661990,
0xf99a6340d0b1578eac1218430794092080065f59da7c659ae5fd98a18cd60ee9701d44580800190,
0x615844a808001ef875e5599ea6d80b0388d01c1c09d4302014bb07d4aa3a61007000080c134809ee,
0x6363a6481e03d6f8ec790f20066a1975a0a1f80d6ba7c050001f63a641914d00e0018861d3402c00,
0x920360c84b8bc140000650c1d0bc0802e470395ab04146423a6345380dd475a4502c004d2020f909,
0x2b5812a9f39bdb13c4f76be00239fa04c360ca488bc4b0700086487034447ea275501394dff2a9f3,
0x24791987625c0752020f90903d4e4e8536319282e0f8ce9a59014071ff096277a88751a0407000,
0x80cc116630f4002e0a97cc3c000fa985ad0e000868318648709c27001ed664fa9857f6b61865031,
0xd151288a10d0006158474a13418ed80c0f6418782e0f7898f09eed66e1988087888380f17610e42,
0xfeed0721a07000880fe0d19b8694e21d460fc008640c034877edfa86998585ff2b5812a9f17ccc1,
0x25e3b759d74483d000a1399fb550460f4000bc3d91e4661d89701d48083e4240f4e85364a0b8cd64,
0xe1ad10034805e0786730d0003f81058c400021a53a2421db286d94a51ad5fc7e835969d43d8125b,
0x10cbf5d8270021041909611c591e468ce9a62189701d46280f4e91e632200f59b8661c21d9488aa4,
0x6490603d84626470d00082e0f0d18791d85610273b6ed66e196fdc3880878ca48888a9081f50e242,
0x88887100002f4947d554908910f40001c3483dc856ac107027634536fe466153d6198f03c1c00190,
0x423b7591275e0d6b51eaa98a130004198791d853e9a6880400e1ad63cfe4ac3d040e1954460021b,
0x7504cbb58c69a1aa68faaa9c56a43e1461b0367c2008143c34001ae8101067c5100220100386a4fe,
0x38480bde8615000a6aaa7143e035fa04e3b759d744853000346b20b83c466118d91e4661dc084109,
0x701d43e9a914c5480550781c59a298080ad8ed76758cc448540000d07a488ec197d5d6171123d954,
0x80e0d772de5c858000083b5c270e2b80c3c7897610ccc9085600210419094d4646124791a3c8cd88,
0x1c70d62b80e0d772de5c85d0023a615843e8fd4619a55ec1218897e88540c1373248159c70d62b,
0x2e20d788ee5da0578430001853e8fd4619a55ec1218897e88540c137308a174ed15a38751bf8ac56,
0x3c85500106809c71580061d991618d15a47708062682e80c30732c1258780ee00216458d1af8adc0,
0x4215ab04554d1c215030001c70d5ee0f80d7e8139223b75d05954819f1aea18942f5f5bf95415452,
0x7a406715c7739c23cdf9569d470c2091a386148a3e830001a00c064159848e988478fa406aa6a5cc,
0x35969f67664c804791f2185d000557395a5c1e718ac551458000060b80379d99b1545154000c003,
0x17400679a603d8ca683059458848605c05db86020c000739cc268600015a5c1e7b86c500c3e5142c,
0x914b9659d69d9372002e0015a5c1e7b86c500e020f9456102c035969f67664c80409042b5d62ca3f,
0x3d1c00c00082e0f045ff0c007594588485d739cc0182e428f400e020f99a219c0729f36102c0356d,
0xc16d6690742997731fe9f6761f99520102869a56c1300c00065a7d9d993201024107e7f9d673245,
0x95de178ceb1840000ef20f996175fe7fc2c0367d9d87e18d9340858001ce0180380af20f9840b00d,
0x41a02734300005801960b847b735fe7fdc24241191e461f988701bf7d8f643d9620db19da0d0b201,
0x9f595869b042eb62b0300015a5c1e7b1545189998d8037a625751c91c461000305697079ec551461,
0x615d423cfa8e48a71e387e420154005943026c37185ce018557f9ff00c1166636a756d0b19a41d97,
0x1e918560919bfb99f67346100106159cdb99d470e3918400640037a406739c256ac10dc8591e25,
0x6b864000067086123454191cd71c6592585581c33e8fd460ea6208640c35835e35d8cb7d64206463,
0x8083e235d56340d07a488ec197d48a3e901479a9420640d534708540d400835d741655204949f286,
0x3d8c15435738607f9ff0181100dee8083e7558d0b23308e7d6561a6c2f7ad8230015ab046300dee,
0xd4007380600c2e6453f4d90a695c67311ea618b0c00082e44045ff621cc4282e0002e0c007679a6,
0x62c5400191079074fd364298e6959db9dc68ce488ed00478197d5d662d04a60802b67c965ae25286,
0x5ae2c19dd9a8416002595d981324bd4a460001001fa769f1966ba8886995154004fd0a695c647a9a,
0x62cb63f61a5add719ea105800a6813976f5058160018f084b68686300108180a7a4a996b87a05a1a,
0x13cc9976f518183154ac29d6b411ae2027c15400a8ab56b9ba9d0cd4e2862005500200155a50598c,
0x8d41b8c0c060c646b96b2b2990484e4c54020286a00793344d03c120027ca488029d04190003f5d7,
0x701c49163275863420160ed09049a5410809da7c659aea221a654120005562e9a04dc6976f5180ad,
0x8083e7542c0ac0d7edfa049c27220f8f19163863498120003582e0f045ff1518866a47bb23a574ee,
0x7956604812000037a560919d47dae67341600012019c27220f6453f6959d3e40f612f18f012001ee,
0x2445c7d412001ef7a8126d812001c27220f64416612478f1876381b4fd266a02b001926240f06c00,
0x759813d8a90d4007b83e04aed86aca2dac86319282e0fa69c6428f4621c0712ec8ea3263d2d2a154,
0x4b64a2b00fa658c0f800bb42f6ae1ab28b6b218c64a0bbb23a41cee63ded865c07112d216458c8a8,
0x701c4576458c9d63d904bd41a2a5a55d9815017f15c3e63c2103c26b2079965431a0207d5df09800,
0x5ac48120001080c07a909223b065f5758cd4e04d001e115e11575b50f80082e0fbb23a045073b99a,
0x5004d80636780117fc48784c37ee116d5ba57448001835d8ad3c1024c03c068a97ccc7334bdbf9fa,
0xbc826645074d90a639c68cc486959d4110203dd67898c9163ba629b701d407a012b50f5d83e09800,
0xa6dc07510f4583e5d9733a04e7ed6b029ae9f00a0002b018036101261e470d5ef795667a999215b6,
0x675ef5980f7a885221fa6321f771d678a050299183eeca68ee04dc0712380280041d364298571a45,
0x8661a758887e8b68e18c04e9a120007bde5599ea221fa6daf275a458e21304c0fa698c120006ada5,
0x5ce69a05b576ea10f8006329b0f97360c4e14a8f9c84b6e62e148006460fbb0ee701c4122ed0bded,
0x7501545a5c4403b148b65b96b65467a44207d43e0627b6de8f5a0a013a8dab4ae02800a6e950f822,
0x121074298563aec7183591e337bde5599367a999214887e9b6bc94013601759e2772458eef37fdc0,
0x6210a0600061c0a01c8d6420fbb42fbb21a3b80b701c405d8d80dd625a3802800b11e7b0c2680c0a,
0xbd4ca90183784260023aa69896300f06000062c404ac30480001d8dbb61ab2ac803d8c64a9a8e9c6,
0xb10072358dbb61a02c26621918e80a00107429c60601b07a479223b0ee00065c47583375d12505d4,
0x8680fb2ac80980079ec1b1007bb41b64a1a91c0f6158633d3d0480001803029ee542026101279ec1,
0x868210b01f90a913304a5d81f0000366435861ae868216601fa1e911f035001956517f0d400bb592,
0x168117fd54bd011001f590819084004fc3791d853e93d62d8603d8f92664710eb0d5cd8318124ef7,
0x3d8f92664710eb43021330117340380ef2758bc0f2348d81e04400830935d9e2108fc9881a8d8dc,
0x1c00029c27202b83d91048267bde5598077aac46dac307c114918563a3c0280026c3791d8549986,
0x4400029ce0742e019ef7956601d9100dea0c107429366d89b6158e719cc7fe33a60b06314003d9d,
0x3b0ef57894068005c1cd39df67e55436c3c0805c3be6263c1a00003809ab048007bde5599ea6d823,
0x56ac133c0f6319282e0fa681a159065c1cd068006ade9069c571cf37e5bf36dc3082329223863dd6,
0x6bdfe1745fa7021001c205a47919a5621c07511e9b5b16b4f13dd0f6be002008e9f01f00012019ce,
0x200260008703444219fa89d54160709e5daa2db7810747ccaa96111700230026d4d10a479ad86c66,
0x741d0015a5c1e7b154507c0600d50b9da565900084238661b0b289040ca550ba8d06c7583941276,
0x78021001a66b11e0b8008727d0b026000cf03d4e64a0b83e127542607da66b006478036941f001ce,
0x7c00018030bd5065984099934002e2d992b360b086cb622c88e94e63c238661b0b1aea24ca94208,
0x170b154507c21708166598491e466201b7026d849b1750f743cf1201af7fa00b848e5427c09979,
0xbd50591d44e8140861b6ba0a758968ec2300087034447ea2755013095ff2a9f3920360c84b8bc21,
0x91a3c6201b6260b7001803d4e63023698343eaaa71da90bd507505186c0d14e7c3c08008c00071c7,
0x8400679a66b02e03cfa6299282e0f6a69aaa85186c0d7ea7c04c818ed0575c2c001c20598463647,
0x1122755021052537fcf83c9642b83b8007f0ce7c1441400021095ff3e0f2590ae0ee001fc339f051,
0x4280f5398c0521b6b82114425829643283b801541fce605000758968ec250020daa9ad0840021c0d,
0x11d056bdd783414001074283365c7f6bdd79d655505da76c3a7e9801d0180020b83c188e98862507,
0x19c20500008c0600c2f54184636330b00b0501b6481e91c0f5bd718ec3b801d60619a8661c21994,
0x3b42770de9921f90801f0001406a02419cd5c05617a0f615924900f6b1864f4140001f0508d00c16,
0x2188550023001c291d850841a2341608c0007c037b61921c8621540084005813d6180f6498f83dc7,
0xbd85235876400b83e478e83b8018d0ce03759e225a34814bc7857602c006202301803235ed86487,
0x6141f0b8006401c83dc70b00000c2f61d9091d8584dd203d8f0c661865b121c85500270000641c03,
0x7d9c709c000688d00c16019c208c0008c0b708270688d0580b000270b0160b85e91e463b47709c00,
0x4059283d856a42309dc2018030bd878e98d80e09759ae86e4533a007503b3b40b00247919871dc03,
0x3cfa6319282e0f6169a189538661c91c857080600c2f64d47410137e88808c0002d9e699ac03cfa,
0x54e198708721427019c291d855801a5013d6c58f9b00b000030bd9351d0404dfa220270019e699ac,
0x2800028111b40701c00bb61a0740b1b40a02800569e7b041402d70b154508cb66319282e0fa6862,
0x5aca904cb77fd76a695662c0b000067082b7220f06d9291c0f615864f59d375e9895bf36e39435c4,
0x7d54177c79ae01100185611d2ba9073ba0303d917b60b83e19701c4759e263c87221fa8ca5c8e21a,
0x2ddff3b9c0712458c9d680d043d993bd4a92797603c490ec11964ba829b6a28280929c0440008059,
0xaa9c02400050a97ccba829b6a28280929c050005da592ea0a2adb678e8a0a069ac4140020b83eec,
0x3bce805258701d44581a001b26edfb8680c8659b05000660b17fc148d80c034197d6408c0099d82d,
0x928240000f63cfe960ca6ed5108c006748d6ac126a00f541843f99282e0f32810551512e9f3964aa,
0x782f58d5132b8793d423000a29d4a420168294a34dc28001da285685d0ca484ab64ca5a0827000fe,
0x52522775681c0a19e428002b8844676cea109c00622478eaec3b9c0712458c9d62a823091980a027,
0x8c0082cb77fc2341d0a4d18ebb1c68cd89a6a9662c224ec7c09c290a0fe3295160c147820608800,
0x3d07429340eec863a488edc4065d608cfe2add7ae02719e9c03400328791a1d7449d4ba64060de1,
0x82ec866d4e0898f51a330a0003f8ca82206780220021a5ad9b8661c0300d7edfa0881b6499107a47,
0x8e9ad63e0d3f822329b20521a5459b8642410d835d5e076e8405000b11e7b0c0d6c8872daca86592,
0x770243f98f8e9856126c09000168505d02400202541840a15a5f1e764ac5515960997964d884ee47,
0x43c1530dfb661ba9e56828415001e7b06c4b15705f14564a0b665478661c215934113b788887e9ad,
0x203759e291605701d43b9164e98ebb23b6481e2da268da1a2a9f366e192f0ba214887e9769bcfe,
0x8d8aa7ccba09c0009de209826000f67524575c921a03b19c27a7027001d6221fa8eddc1644f5cc26,
0xb17fcaeaa69e62d3b4899309dd61e4f63d5d48def50241e8d8ba2a9f3024009163b701d40793a,
0x45926440f41d0ab218e71a33098093f827758921e4f63bdd48ddc40a23606423024002e8aa7cc28,
0x801766bde18340b0001461c2456ac4b0c0b91c15024872da19649edbb107024008696b66e1987085,
0x8ed9a75934062000ec11001876420f91e3a63603759e291605701d43b8f44598e2595a8d2c12f03b,
0x31838c0431050a0440021e1966c110440082e0f8e988625074286f03c140001b6481e91c0f8996f,
0x5180d0017a0340d0015ab041406d9207a4703e3b921d6065f52d4ca1e5430ee000461aa819b8645b,
0x428b17fdc62baa90500062d8a4ec150020b8e9895394605000035b221eca86422b219b03d4e64a0b,
0x6464703a3b9210a0ee0075819710338c1d710512505d432af560c0e001b221e190899b0519264626,
0x1f0060020d98de30300002e025418d8cc11036c1054148699b8640c03a3aa69887190a02c0006c1e,
0x61408611d2ba9073ba0280c0f621907b60f865d67898f05c968d1c42f15a5dac1031ad11d186be00,
0x7d707343c7e662080080002407c1c80dd6788968d0bc5d84303242114cc02000018030bc1a0240b,
0x2000755d2ba80f6498f82e0f0e1880226015808000088659b66a1a5fc2118970020002140800e25,
0x2400614080adc883d3d6498603c080015a79ec10202f7a56007d3d5f2c529a1c63d459b1936b53b,
0xa68847ea3b04c0d0021c8919b030003b40b61c03b99cd02c00808567357002c000bde961e108485e,
0x91e466201b6260b83dc00240f7500b059875e48d071c75918d4e9508cc250fd214492f1f18a8014a,
0x70c0b0000d679ac03d9282e0f69c09039c241d0a1ac0900246701d402c1661d791318d03800019c2,
0x491aa8d00d869b221e190380b0f4ef742090480b001705b4620380066e193780d0000b61c7700e38,
0x3400679ac03cfa41d9282e0f651ad708388358f3f81002c2f7a560491ab4644664dc75b40b001d5,
0x1c38e5c77e4208e2486aa0d6b51a6198f03c0f001067357023461038000bde96748d6ac0f84992,
0x895bf36c0f5c1c9735f90420b83ce70f0205c66249d8f330fe3bd78334090001b6487189a3639c10,
0x246d019c20adc883c1b646476140849012028010015a79ec10258502c0670808035d50480e6acdd,
0x792dab6edc016be005cf670030040000402791e87aedab6edc01005afabf01e1d880400740c
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 910 67 0xe000000000001bc0000000005b7f8000000000037f00b000200000000000000208000200000432423100000044224200000002000032020000220000402403180a640001218001000000040040000000000000000000000000220080a00800820000000220008880002000000069027041008100100100100104004104100000020c00000000c00000ccc1c4108081000c000c04400908081980000007c011c265f9960000000000000000000000000000000000000000000002000000000000000000000000000000004300100010010010412a2022ac9a30240080020335d008008201550c00000000000000042020000000000000002842000000000400044614484a0224011803300000000003333333110000041441333333303000802000862c66066602cb28a6cb7777777701311d912cb0492db200a422482212fbeeeff8c8888c896592502f965d60835164d65c04bb999fdbbbbb8000000000000000000000000002200008000000000000000000000000000000000000000000000a14000400000000000000a0820800000834a002259020370647620745477d75555006626200302013001005400500d10277737334150000000104e660624064000005231d010d7214904462048041e67323057010000ff6e8ff3bfff5fca097
      ((0, Nat.shiftLeft 1 133) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_5 = true := by
  decide +kernel

private def cube_1 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 5, 34, 26, 81), [])
private def F_1 : List (Nat × Nat) := clausesOfCube cube_1

private def ch_6_0 : List Nat := [
0x62307c251b608bd63ed1c28005f9858f309001822f49cb4708001fa921cb9257ec1c0031ca088f06,
0x925e32c5c946f0b6625cc28007c6157770c00041c19f4775cb8f6152d8768c99b448a471aa0c2c00,
0x4ab0d001b7c2b0b6230946e482f58f60ad1c280079a1731d9588f0b0030ac30768a3067d1dd72e3d,
0x88b0e001e685d9e656238b1f1855924552d75e0b3106090a460be050edda4798f2e2d23100062309,
0x2c5c94ab120030ec45b46ae22c44004552dc3f11001926d222c40006c4a771a9dc3c007b634649b4,
0xc50008a27a0df13001c976a41c44007b5f17d19ec2800c2b0dc44c4c33127b5f4678c4001cb8f649,
0x5b4fcc580078a14675f3859cac54001758478a14675f3859c8925ca1740089e790ce790007e03a23,
0x1ca7723d7881d9097fc68006c5ba7f31900315765f7975f3677180017d721ec7cdf0677170015d,
0x1ca8f649076427217f4a71d001f37c19d7c0005fd879081d8f5ca9925d6771c0031a7ddec61f1b,
0x8f9f7935c8906457641d5fe4f9340061d8492a54076467664fc7c00c6f1d9531b001e2795ec7731e,
0x3f0fc00151524d12ad0cc84005152740b20002558e99b9340092e4d61d84929f9076467664f92c00,
0x2506795776a617c582c9000941fa76a500020d6795776b0a8ab0ec8c0092acc2af220014d58949,
0x22d098258cad4668bc4b328001ddc9557c9c00985f460b26001dd55243751fd66e3230a2d09b25,
0x5495b598f9cb4007505392a25621826151bcb000bbef0cac0046320ca8007f6060be0b735d654f29,
0x6755c651918b330001ddcb98860a61cbc0000b0c7d19ecb8005472dbfafd53b0552d4f590ffcb400,
0x6001d943330019e1b127aed98cc8007999e855f176b310030e8d1ed8a9b48b59b8c826c380049920,
0x14ec154b53d643fcff000320c670cd8001e058a973500157535da919859281dcd000931858fe4e,
0x73e0605854aa11f2a0a5971994ae44704a50010d440b2706518799f53c003fefdbff00555723ed4b,
0x510162a2a85c8008060a0bc1e7f6a81504b4cd640018b3ee26561d2296010bc0f7f6781514f0014f,
0x511c115e44aa19c67c4b44f00001335caff911e7761897ed720019f4a21860d99972ff001c16ee06,
0xc03050015256f0062cfb53d58a9834051fd81a700be0104086a5aa815d4f0016a59172150652ca06,
0x1b74b5b4c40e98b6f99cc268a232c0efbba7040973553cff52f05554653ed331e459a9737000f9,
0x244bff3b000654cd72164b4aa33a0015554865ce3380020b9cc823a52dce400cd5331e459a9738,
0x38b3e001976918e5cf3d001c145ab86f99c8ca700db3c001335c8822d2a82a33b706b867d994a172,
0x51d0e8313463740000d4321697289494947ac0f851c0038932770637de5295db6cfc0040d8c83211,
0xb0d992d2cfcff40d04d451d695cf42866826a9470017f92eb06e742002b6845875fe57ca74100132,
0x3e000d0a4b54db9cf800cf94751c0078a026e740001665c17e65608cfc007c6509857e6558297263,
0x558f823470ad96b0017f5f51ad0c00831e2809bfd0400d0740cf8c83e17f5f51a5ac0054d6b520f8,
0x7734500343637414d32995e5461f44001b66fd50d040092e3e18d8d0010e4d18d4d0005af41d0d53,
0x6f15fd1c00765d643b44002336a9b38916b001475af44d1746831ec75947001b66fdfed180079401,
0x9fd5f65349001f0d21d9759dc42f48003158515323748003477c3448521c677470016bd12946a9b3,
0x6cd2061c705307000341d2f4a54d562374c00260991876754cd2c00ca5d97710bd2800d1f486d9bf,
0xc92c397263940eb1ea619a999084b46561e9c262b3ed1aa1d2042a651f3dd2743d3134ca74b6e550,
0xcf33f3adb755e155f8700024467d13672278c9930983623c2788e2d4402c30f3f6df315f98855f34,
0x4418617a13a199c51c001c19e8217e622506ddc0544700007070516ae19c89e3264c2688e2d0b0c3,
0x4af240012ea5989a580073dbbc919f999f56658397266001ee94589c900001846b4d2663a8600116,
0x9fa2a72f3c001886158b4e2fb002f6be2f8002f9beef4002ed3cef05d2f4bd6f0002966721362586,
0x7690cd3c00621854ab4e002f0caef2d34006dcc985de667b490014954456cfc0045634a55d7a5400,
0xd5000ccf07c1c005794ebe6f7d4c0090a455f529438e4d480056d4abe6f7d4400d3a3ad4000775d7,
0x8ee2b6be3b00268b35cbd6000761de82757000fe1bd3d500dcd58004ad1c15c5c557550022db5025,
0x727590001e0663dae97c49e6572e300023b00e307adee6e1ee0019c67e308c0007d40367c03001f2,
0x4af5a001c16e1af8042f03dfd9e1d56bc006719f68d4068c007e248c1e4172707001279951b72e49,
0x6e1b54bb5dd7400370fe5035d001f8939cb9380088c25b480903671d70006258660d1cd6c0062586,
0xd454a3d75f0003f0f9454e4aad780036c738b52d1b9e30000e0ba2303800009e678ddd0080052a40,
0x72a190021679619675e5001d79558039642d84007b60375f600019c67d255019997cdb500003f95b,
0x8a4008a6246d9ec8cd9a6ce328b4268900018ddc5655c6d9ec8cd9a6ce328b426d8800c5745795f0,
0x260da238b5940b1fd9fdd3d8c0045634505e078000c07023ff03c10ff002efbc6f10002c6ce94,
0x66a368e426da00063d954d936000026559b85f0cd9c006017e4ab66001df7253ad94006d1bd58364,
0x79800645aac7b6c0002f0b20ba576b001ca8f649076427203a4a76a001dd551ce75206da4007b194,
0x8a19897c25db66ddb9ad27e16771e2645a04f89f0036c451e0db8000cec008c31a9b6d001e685d95,
0xdc000d19e2d1746001946813edbc008d369dadfd815e66a5b15255183c4f73a00655d74928c55c26,
0x83b720034080a0774e0700191dbf71001b1c66055502f0b20182f46651914452375a93115244f902,
0xdd0006576fdc631669ad85374001dc859176b5b68a1d682c260be8bdcc00d1a018282f7f60777081,
0x98365167f729d3aab750037265373dd23f6a5b1c677081631550246b5e5870a11166f490d334a5f,
0x34d5626b6a514de9bc0d9083a01a494a5c8dd8008fdb1c66055502f0b2011fe9466a1455a846cdc2,
0x8fed36c7198158e5502f8060b499231fdd766a58559ca8f6aa05b7600124dd5a0dbd8f6625f66ad3,
0x375c7a1180a0c0bdfd815d36c20edd4006537664523505a08ff75708db97e1465f75003766789e,
0x75a0b0be051a1b16c23fa2d9509a284932003d9897cde9bc9f0031e831d68020b7342f815fe6c1fe,
0xdb18845141535491cd2440923651fed01fc2e8b8b531e0009f6214d52774dd5dc7f99449a1645da8,
0xdd195dd9885263fdc37000234dac02da77083f76002148719797c4536d57dd4004913e40b740036e,
0xdb123ddb75dd400282283814d620026dd517a9c073a0addc00db941621c28ff76003726519144523,
0x8a231098e0db14d55d141161ca4c2c7f6056c28bd8dd380680208f25460f1466360a930037727e27,
0xc7a937721645dd682c2f815b0a2c268a2322812d27e93002228b4268a0a04b71ec7800dd52d484a0,
0x48f74d8c0065693454a08a2313836c5355748d8ec798848582972d10869300002821b7775eac7800,
0x1260182c42dda1455a846cf6a0983645e7f6e5bc9b777001dc75917dd80090dfa1260b75f7500114,
0x515ce0bc0f7f6056a32622d499bc68de00085156da917515a8da4a2c9949325fd8148b1a26fde000,
0x6625c97da0de09a34f7955b6a514a237a6fddc007737682d4503cde9bf7900378773768020b85917,
0x868788027973b6e0014a3fcff0029349112d8f6c88a278c59addd2d27e93001ae272d3ddd5755243,
0x9425000002ddd9e8be17da778001578a9d720a0bddc004b588dba3488b69dadfd815b100a1767957,
0xdb9b7de188485822f65cb458e48d26db2277719a559cadaa3db801d91a506615775c8282e5000248,
0x4b123a518e0b00b816870a499b4b6e00227091fd0de790ce8433e726691448dcd63a80b4c0cdb800,
0x776e0015720a0182f76dba2a60ad16392349b6c89ee066b6a55b6e001ddd3e464333486b6edb114,
0xcb650455126dcc78b76e62002679578a8821820b91b4f94000484bddb99e00a43921fa7698591a4a,
0x65e5f3776e00227091fd814379e433a10cf9c99a451cd57d536c315a4c0065293be6f4c0f043fefc,
0xdb80000a2ac334f91a1a074608f521a4f6e0de32a119aa4c000dc277f4370012c48e946900b5ce97,
0xcd37a0036e190c98f5fd729d354f6e0010cb0d85929ca07646559533ad9a8c9d37f61c0d82c6f270,
0x6164ad3e460776e0015720a0182f76a4d88484bd60a5cb477acf52349b6e0de32a119aa4c00921fa,
0x6999d5cf7b0029348d261e1fc814c1bd55f566f3736f143aee729c89277b0000290d8820a0b921fa,
0xdf123498c1bd55f566f3736f143aee721ca9277b0019d571733e8ad559297223c2ab7c000c78b77b,
0xdef78448c767a2da4d9d69973a4c00621212f58297263b459855f3d20a0bded1275c787f2059ab54,
0x4877b00378cbd957992460b7b000ad4a5c82aa3cde80000988deb78002f9bd3033ff04bf32d6df6e,
0xdfc0079a2fda77e001983562800b756237500376d8e8466b7d0037b6dd517020a6e9126571e62182,
0x851dce0000ddb7d8502f03dfd6cd5f9d9d3e040080206ddb7d8502f03db357e7674f800037560a5c,
0x23f00988e080052551621ba801eada5d783e120bf810036366b80e060b0be051a2927355f6c216,
0x55dd716385d3b507aa2509a23657840024aaa016e140067888e06724b5bde10006dd516e9c082b83,
0x3fefce1c009c34789d9a851b36f15fd1c0016188d3a4aa952a076461eb8600149545ba8020682b84,
0x6e4639290e6138a0019748d9166a27e2400bbeee5fd294b17d8f1845655c3059d65d26e2000be6f4,
0xe300061d844a78b0014e529633f9630016855552401680004d15d104adcf6ecaf7d5f50015654162,
0x6d46f30e1be3c003f9005610000269975879a40027f7089f8e00194942337ce366cf8d001ec84744,
0x4ad2e059be2195876e6260ed163a5bae4b5e48009d78fe44000dc248cb90002269d5cf9d40040142,
0x7e4007ddf961df7003416b628d0cd4e4c009a5c2d05bf6b6288c57f0d8216aa70482e7e4589d6a4a,
0x7ddf98f1ad8a231d6e5c37daa3512337c006759a44523e265fdd1e3e4c007ddb6d079397252d0d81,
0x48f899725f7e5124319e36dfa4871160a3f37c0075f74678db7e9f900115a552d620e59098058f93,
0x90a4644580be1a8dd163e1d9e78e5fbf045e0a58beb1915f927e40037db71db498a1ad7dd9d66911,
0x98187e5000639f99a65d6065cb446a4912136df9001ad8a2310987688daa456954b5941e1d7620e5,
0xbeb924918c6613e960b337c0067845e0a58c6457e4b92001f9e51ad8a23109a236a99448df90025d,
0x7ddb66b6288c6520987688daa61d15a552d482591e1d7620e590a466065c98c71602f858f87bf042,
0x4922f6018c6618858f82e0e5815cb3d6a4a514b5e54004b5216dd987eb95001b66fd5f7e40037df9,
0x36f06d2521c598237c0057269e518197263e55154490c6dd9e36dfac476e8ff96001d7e54e536e42,
0x471220764635958b65db27000daf4978c0037df97df966759a48d1165e5c97d81564c81d628ca9e3,
0x670d6b00243662d4a07454a5a76e51ae1c135800562d976f96002f6be163e1efc6275b60e4a272fa,
0x358006275b60e4a4712235958e58ea195db63d2898b82960ecc64165a1be9c0cc0d2b4a987a33000,
0x5027c8add835800d5de7959b83a8009d5002014635a2de438f705e786d4035800098748a1ee9f1cf,
0x23e7584e66a58c367d1935800330d6561559d500501e484db833000359525a100201ba51a682bcea,
0x54900200775194267db579cea002753a900201463a8009f22b761400008f67cdc95b573a80056155,
0x9f0006cd5f9d1b99d000d1b8c944006058c5ed6251800195db4a2623b1b59c1526f8ec000d6500ea,
0x3e39700251dc6efbba7c7e5f0795dc3221457c8de3c009f233a53449f0009d1f0797173050e57dcd,
0xca7987df4be64006a9c2507980038f51b43bbaefdc7974d3297ddaa6e54154cf6e3c00d064b634c8,
0x1538fe0b19aab999479ae36ef9f2ee33000d21f96ab8e6522ee680051b43bbaefe674ce5f9900134,
0x90a46ae82f1fe01332278c8260dc3688e2db002c3a989d6d838f24a471223b158556cf35c8f6ed28,
0xb0671016cf001f089380003806777a572cf000260de239bc0511c06b24ea000421e1d7394e37f205,
0xde11e6fe70006777a5739b0038f4510e9edb372249675caa2f99001b96c15fe3c008a232b3c0f,
0x51968ae84de745c47c8c7562be64005608c9e33b435b2e7400e02cf09a23e6405b06c9e6dca85b99,
0x1d6324f99ae7800e657f4a52c5f63c9275b61006571599bd9d669a18c9b30dc35516a9c766c981ce,
0x9a2803fa00000672a766d881c579f0017fe7b43469208f1845715966a321d79e001a46055c5659d,
0x6cd59e8c00e7d7fe7ba172a4b7e78f6daa942d5f743a2001f7965b6e8400e7f8089001e7c0088e71,
0xdbe5089df3da1b37cc007b2077fa07002efbbba2e67a37b2077fb990017f951294b1ca5f63c92d84,
0x3b6a65583ada9295f63cd6d8406a5d6cee351aba066e2739681379d1711f231d58ac1a00207dc594,
0xa980e0ae73b88006cdb045207002547dd7f61c9d523636cd46003716536f682278c545e4c0e9cc2b,
0x51ae392f1b771d354c1a00207b883a4a6af5f5d08f29e06c2b9cee3001485418161d1a481d06aa31,
0x522e2001467ce4b6d9ad8a2e23a83aaa6af741b942cea00194681457cc00771ca74d53518007cc1a,
0x68eae3ae3005e96d81a003717c2316b6e3000eab8b7189e31e4dad97794604ea003a17dd7f61db6,
0x82e170be056c41a000cc8020b0bdfd815b12e23fd518fb484426a4291b9ce8005b06c901a6f0d799,
0x3300083d49631884ecea002ec3cd3b2e98083ccc001ec005e96d8010025c97cdb1c4d306a2fda5d7,
0x622e3000cc7a6ec3cd7b4f93b0f095afccc003698bd8c4ecba621497a400330ea6c4ba8ff78dd52d,
0x1244498f332420763db8de93a9b12ea3fde3754b4cc002ec3cd3b2eae372e0fab588b8c008be53,
0x648023a9e9601889081d8f64e648007ea48727098f245c1de9002438ff827ea487698591a4a074ea,
0xf2bf6ae426022f008cc7f20573b6b7fdb733000330ba0bf6b805ff700cc0001d0b605b8dab001ab,
0x331ab4b53b40ccc0038270b834fb812cdb1c66055502f0b76b82e46e1b4f961ab002ec3cd7b4ed3e,
0x7fe48001fd814ba83dff75248002f6be382e1f8362381dae056c5fa0012d4ed036ac00649244498f,
0x1b4d91606ea0a9c83692000491126adfa92188602425682d814ba7e8008bc029202fdae016ddc0,
0x751fd702010bf2d0018ac2537c6c005f5848f307002f6be301c0af9bd303cb704b8c00009e93a9e9,
0x602425681d8f5b493b75000026d24856a37460b18f5cbdd4007a5b49215a58118b8eecc1f1b8de0d,
0xe1d88b8f2d49112660ba81777daf75001b47d217c9f2d001facb775bdaf8e0b876d2e37e800dd588,
0xe65b4e715d66c71b9f99001887d2172c5cb8f79c00124449982ea055742d908a72429de6400bdaf8,
0x7f5c08042fe8400491abe6400dd799569606239c8df9d4628c6ea4882b6b70375000b172e3de7400,
0x4df07e9000bb307e855a575b466359e8400c6fa26d1608dfa1e840085f0cd6598e880092118c49d4,
0x463358020bce42f2081e7f6a81294b5a05412d192bc625619f386105118b33000c9d276618ccd169,
0x331fadd799e86f6be301c0b87be6f4b8f033fdb4cb704e92656618c55d69c1d372f9859281d19246,
0xce1645cb3a5c80052d68153395916a5cb3ace40062f39a37390018b69e10ce40046533435067e800,
0x899d2294b20016ace17223f3a2c854819441c2661c0007f739dd7385c854ce4003e4fb557750016a,
0x6326146f342c8005a7074dcbe6163c9281d19242918eb9cf35ce42f805bfab87062cfbdd5585554b,
0x6acb200192e1ef9bd2e3c0cff6d3047a59e55c7c2ca2ac321a0de012092a768ab91a4a074b2000b2,
0xe1c7658d9e36d92bf382456fa6c7196a5fc815545a02f0b4270b0c58060b90a46e49d7314002c921,
0x9141d0b6055fa4e2e9b743dd20007636ee71b9152ea050b5e3909805c800bdaf8c07022c8ae53549,
0x742dab572000027fe0883dba82b6b701e300172575926543dafdd2009b74576b814ba5c80060242,
0x7a6488360870201751fd0beae001216adab001923cd3b998002b972569926543d94ebf72de360242,
0x7f5d4e652a4dd1e40eae000ab7263ce64000bc2d0b20182e46d3e15923647027043c1b8f1c9ce800,
0x330c5bb17bc1d72999abab9b47a59e5771b8570c8ab114a937479033140056960c6c51896ae67b3a,
0x5bd603deae0015a574761ba325c8004a93746d03330006b6288c42688e2d6a9206065c98c21352d1,
0x33a1ba3209a2d6d1e967ba1e84001b99b8b5e9954736c5cb4606e001b71da327a59bce800bcef5,
0x6c4ba93921662ae00115e91b7e9000e84bae91b46de2d09a3266dd2837a10024e679984626572fa4,
0x678826625c44954605ce46b26c1f87bbaefe8400bb2edc1eefbc51a42d81970528f6ae5695de87a4,
0x7a521663a1003822b998493a6001124bcabe9400e85b76c515e8400e84bae091267ba1001e94b521,
0x597074690b6066314a4ae95ce7c58861537e9400e8549544f7597074690b6065c98c5292ba56eba6,
0x98ce003a153557e9951e94f76e96544b074690b4bd8198c52928abe84002092d454bae9800544f7,
0x64a278b231597074690b6066314a4a339bad9d8861537338004bc4c2ad85aa518d9cce751ae8de4d,
0x2e9e94bd4de1d9b89d9293400bcef1bbb074690b604cc98c52928ab615f485f274bc0052551b8cf7,
0xc391866ddd55cc50023fbcd2fbc588bbb074698198cae7d118c9d2f0014de1e3f66e2764a3f001b1,
0x7f605abaf6be3a133af59352f6ddb488a2d43d9209a32e1ef3bc6eec1d1a42d8198c5292b4e2ae0d,
0x10e451aabc6ee5fd7d9152f001888370e66d5776860918ce001b694987964c557df98060a6e42f,
0x40923e840043e0d5fb67001606e9c043f0d72625ab800761de4cd330016852e75964005fd7d9164d,
0x1f47c59ee840075c787f2619a8bdd51b3451b9e85a89675a9281d9097f54d6742a590015c5c4da,
0x982553d4f001b38a633451d68a4008a23253d4bdd705ce14f00334c9d9e463a5002076c2224bd2f,
0x3ff0453fa900390b0e197974a320c1a53a800305e99bf6e5bc453a70015f9fd94e98006da29c1400,
0xc00004b143697ac003808d9948d8006537cdf0007c1e5772148719deac00649958b3aa002f4be703,
0x1c18b3ef755615552c8f12e13a299fce0008a232c018b3ef757b9585554b295cf41a8ace000c0338,
0xb8d92eaa274619b19157ce000e966160a5c98d9855e6a1fce91e918a94ebeaaf4be7a9c0cffc1338,
0x4cd5573d35706448799f69c003ed58555cf7e8d945913705a7910d9001883ab4e8f24a0764291b38,
0x67a2785d92c96e3c940055f0c86b4f9191809f908a2328b41d92baa2ae63b8ef91f8ffd6dee3656a,
0xd3ba500338c9dddb8e4364a2766fa50030a620ea985826625cce0007f2050be0182f3800b0a69d9b,
0x1ea7353f390be0129470c02321c00062cfbdd5585554b898a54190587a96704a5003a555f0c1924a,
0x82cd90bdfd295555486120d444180073dd57e8a500188d3b348f24a9866a0764291982972633a4eb,
0x84ed43019997c280d6bea98322240003f2402c7c8894f000fb4cd33001a7365fd4cca5554d900200,
0x5548c7eb3b6ecd9000378a2327b9060a4d9818339c93356155754897eb3b4a1b27054f9e02fe422d,
0xbd2f9c0cffc1070c2b2386a4607460928ab98f5b226018282f7f4d93ec615108354a262947000158,
0x34ecd24a07646cdcd90020d6234e92a55076467688900325e95181c19e7a7821c00055f78eaae3,
0x815d57eb3b6c9c19e14f69c000bc0f7f605755facee786c906000fb1853377a0b5102f03c839e0fb,
0x67c32001164d5104154f000a5755fccec287054f84e7e67d9c0cd284ba7266450afaa60c832001fd,
0x3fc263007e8a232338d9c8e460764a2ae63d6dee3ed58555068060b69c2db5032819cf53daf9121e,
0xac0053d2e2ecd90007e195fa12ca8548835112b4b905338005b1553e47e0008967baab8ef96d22d,
0xd3a4a9541d919d1adc2f079fd816a8050ce5394a3fef964a2289e311bc0e9c02ba98d920d6c55501,
0xc80089e32648268b6e36d0880020d6234e9281d14dfdadc2f0c8004603255d54678886f60d9c988,
0x545926a5ba6f66d0c80043d151c02b22032224647764a66f4ed430e8a826eaa370ac0055d540c99b,
0x52e269e1d5338001c30e6c60575e0b0bc89002e3545926a5ba6f66d1c000da46492b4ecba34c3ae3,
0x386105118b15000d388900b0a85dd78020b67baa2ae637382f7f61ab8ef4be7135a3033fc0fc135b,
0x494af188001eb358020b9cc2f079fd03a288c6a86484abd2f95a3033fc5412f044654b2bc625619f,
0xce1883aa6a9858297263152e35459263e2289ed11894e5286f1ad22494dc15000dd56a5986f1ad22,
0x24a0741e91aa8768a74a8d900188d3a4a4a81d919da3a454150001c0896c605e1a0b0bc890030a,
0xb489a2240022454c280285dd78020b67baa7382f7f60586ae3c4f149cc7c364ce4a91e2e8b8b5054,
0x365fd815515a1b12e8b8e0a17678ae98e1a226f4be713c0cff03f04d6d4b89a7875432001e663fa0,
0x1f9eed5dde761a3465406587e00002ce19eda617150000c8544b588182468d1da75e0082d1e7382f,
0xdb5a39b6406b1b26e116364000bfa0a3026096288cb6d9b47e5394a3fda3901ac6c9b8458ce0035b,
0xe07856625c97cd333a9538426096288cb6d9b40b9c47e5394a3fcd9150008b68cdace10002609632,
0xac00c64701c00066c88e9527609989707e00054c65ba7f20081a0ab8f841c1a98bd244b76929c4f,
0x152eeca6ef7ddb9709671c0005fd7d4a4540023f64a226d0320002b0c957550546212d1c2436787e,
0xbbdf9bba4b728d90007e222efbbb4365f95570ce0018e650a14988800054e2194e26865587e00134,
0x8657dd0cce37d7f65ec8729d642c880007e3ef8d27d94e24268e47e002ef9f2ee3ec00221f93a400,
0xbbaa5bbc7aad0d97de547098796c8800344ca553439d03640037cd96b4a192cce0007e220e9bbeee,
0x9a845f4d900251152eebbf9892d8d8fa4f2c0ce002228b231e402c9bf916252b22251338701504b,
0x37c00338d9bbeee15380d139b721cac550e515c336400e618ee4d914b11448d41650ad88d0a532ca,
0x481942b6239b94c3183eb6d1d720ad002ef7e6ee37f4363197570b52cd452cc00e0315721ca7590b,
0x2b40098ed105488364ad944dfd064b8f8b522000d0d7f5f58c91dbf316b9728df000b363b9364523,
0x5594c3d86360541499918b1942d400944ad33a22e4391625834ac7073dbb98870000dfd064b8f8b5,
0x7c315d10df002228b3900b07e9bc7e002eebbf935594cd28f618df0517988b19436400152eebbf93,
0x42cd9001f9645c26b6284f82688d942d4002d4d91f8dfe6380721ca4a50e475c565e9d570a61f800,
0x1c000bbaefe4d565334a6074b3d8007c0d9bbb4abbd56e4ce9001f92d5ad8c4b5001f0c55c8729d6,
0x22000645944f87e000881c07e2d4e93db435fd7d6318165d5c9758e7290b515d6652c89c47101ad2,
0x8b42c222512b4ce1c0002ceefbb8883ef9a220006459448d11dd0b300054d0cd46307e2cd5c98d81,
0x93e47764ce002efbb97f221f97de4f91dd92b4004a6b6951d9220008f24a05aaa1c2278c82609e23,
0x4901a660d21aa5815c70d6a75401423a6288c9ee51dcf1c00009a2d0b0d630db5501e7bfce9001f7,
0xd05bf709ad316315fdaa4817b34ab00429d715110f2bf7290bae70705ab23a400759dc7650b34800,
0x506d3e45b363b5a8f1261538a3d800944ad3a48861d7f8f962708e9000e992cce321875fd483a400,
0x60ec43b04b00275358c376e1b00cd60035a178d63ec00e2194e24f69a4d2b21565fcf6001c2e6227,
0x3580065389e48d25597fb21ad8a2310d8216aa70481115ed8e716d1a744b05d10459be3ee4a35989,
0xc1636348ec942949d04b0038e7e4ec000f612eef7e6ee5fcd665d9d98126d0e497284b00269b20d2,
0xc65b16a5fc815545a02f1fe0182ce590a46d3f0e1c19e1ccdb88e2d97e5827845e402c15ce912fab,
0x2e2d2d700c016c53b000bbe24bb9ca1fe0c45f9b3a4007178f8169d0be0b0607f0022cb4c051c000,
0x8295faa42f7f5b9741d342d00000f6c55f0770d282e169cc2fe6c0b9d8813ec0078b453d8007f200,
0x9a105831fed01050039b4150e45dc8925ca414007378f8155f0be0bc162d09a32df505001b67e601,
0xe6e84b042688c0541400d8dbc9c8368cb7d588000becfe80260168bb079b51c008460e0bd06001ce,
0x27c00db22289e2c6cf6827c9f002ef892ee401057f20081a0a2e0d2b4b5426a0757dd3419475899d,
0x1220b420004149f6b6288c42688e2d2cf70005050009f505148cda07fa1180b407f2060bdd34220e,
0x379e53c5d38515f1d5620020182c3634a14674752367f51c004202688e2de3908002288cb93850d2,
0x6360b34a14675a16693e69c000bc0e816c52e2d226805e818d0002688d470bdfd814b8b4b9f016c9,
0x304b056505002c1b179b06e3c859c877129850dd686c04e86c216a658800422ef58aee420008a232,
0xda66842000414f67c1a709a238b508e36efbb962016d22e2050bc270b20b865e58f649349c8a5129,
0x8c9ee6360b779d843562001585556c40501002efbb97fc74548f129e2dd957330675a1b4117ca81b,
0x520fc2b4005ff1d4b24b6a96c002ef2b6ee0763de8cad000b3bbeee5ff9e4212ce2db35650800228,
0x2e2050be0182cd2420ad6ed7f6f9b66feaf4200092e4f72a3d075be0015654c8d6ec00e2cad5b14c,
0xe2d4c520fc420005fdc32cf9ee2d2c57159675a16ce6c76800b8a5470c00b06c506dc200070016d2,
0x2212c3398d8c5aa78800531483f0fc0035b1796209a238b5c21c005422d22e1fc739dabbaefdc6e2,
0x5fd7d339b6abdbf8060a0bdfd735d342de2002ee3f2ef61d81339206b6316a9e700054bbaef3f187,
0x61d814819189e2ce4d945592618d05003435ee1b0011f4a39676d9f3726295a5a6e20e001e2b89e7,
0x779d82b11958800004f6dc89f27c00611876051a42000415088f24a0746578a0e172ba86eee3f2ef,
0x82c3606270a749f420fc5f5da729c542c1a001843d89fd18e927c00eafa7610008a2327b9626360b,
0x97c1a1c55421e9f4050590646074ec8f64a73b5b9a01cb14705882688e2d016d22e2050bc270b201,
0x6b42b002288c4261da236494d6577e620270002b5354958f87bf2fa0c9154b44be099e4918f6625c,
0x9188879c320017f70c3212c2b0c8001258d27c0091dbe722417644b000548f2417088839432001f9,
0xcb49f00124df98f2f708b454d6625f1c6d20ca42a7c4421d540c8000149f8060b0c8fc421879281d,
0xb489ae82718040d90a4601a494157f150ce0ac27000fc79d8722105001f485f693a4008fd9288988,
0xc74ad220700741870ab21e1c5a744b001f712c320038209f0627d240c98f2f6d13a5885359897c71,
0xa74686c029566acb49a80900d9bd62001f792f1a2b4000c9290ac9f0017f0c82b151299523c90707,
0x9190512c0012e429141dd70189297d4209f2b42b43962949b06ce05d8c2d36ad25709d12c00c75c5,
0x40105001086063cd0cfc002ee3f2ef421876064a4801d90a461c0ce6a89f0020182c4b3f1089281d,
0x50029026d25000090a464175b179ee77a78434831e5b28012b861ce2be68414008f24a150146b4c5,
0x12c2f1240e03dfd81554b14684049f50242919055fcce12c000746192b5b7b9de9e35620d2e1f673,
0x63cbd60ad112c004926546f3acd09f000322b4320014d58e3f1da288cafc492fa63cbd6625c97f54,
0x1260b63dd77c66a60a5c98c25b46e61894e5286f1d06b4944b000277a44b654c788c27000e912c9f,
0x6499b89d0500182c9927da4ad0004be098867ba155dce75e0012c007a59eea99588d57484268a232
]

private def ch_6_1 : List Nat := [
0x86288c84982dd79a86288a2d64825b984b000625394a1bc6b49522370620026546f3458800dfd24,
0x918ac9281d1080054a753a800620ad27d8f2f6d11ac005255112ce93a9882b65c98d0555d6263ed1,
0x60cea001de7610d465db918ac9281d2000020a0b108787f205092c0271ee3ab56561d82010d465db,
0x108009a36975ecd5510107465919d876d0d6f800560ea779d82010d9a1db91b69076cd61000b663b,
0x47d0d60e7820db24ae182bc42001ee3a983d5ad7610006135668c427aed760c42001be1088055101,
0x8fc768a232bf12444afa63d982f65c97f5410a0082c2f1240e03e05551011a1ce502469a184779db,
0xc921392989076b86f8006659c67d2561000cbf26461d750000ce92444998970e92b4ad0014d58f87,
0x4290a000887dd875225970c00cf58c7dd676e58c00397d333d708005f454d0d7f330cc00184911c1,
0x30c00d6a3c92b85aa33507642918561e90a944b3e029351df94d000331c24d329631c3d2db954d67,
0x94567632197c3a83e0d23e000c156be98d26e4f8439c863000d21b66ffa659c0084d9967d28a28c3,
0x62586bed0a000805615573dbe89e320983623e234591030f5a4d23c92b85aa33507642918562f90a,
0xd8962d0a9296aaa335076461587a5a14bb393815c2335e56b91991ac008ae2600db86d63500c00,
0x755586fa328402667e8d108003a45875c787f20527c6b9a8c92f6f4be6d1d53033fc2ce4304b0cf8,
0x8060b5025c98c6b46112324647770c3b9fd92a659a8d12f568b475463ef4be7033ff044294b00c80,
0xc38ee003096218246ce900002e84d7001c9719cb4309f0035784de4811c11ac006dde9108ad55c82,
0x5ac545a0006c5b48176b52c0084a8566138000ee7aa348e99b4d0004e9c85f6397b233668f8001b7,
0x61b17d9454e31f06180061b467c147618000cb4386cfc65ebf5700526ed26180098ecb06d6a0002b,
0xd3d0f4aa1567998e72178752403a0166e278c9920982188e2d568c2814ba5a9860ad68d95c85a000,
0x630268c93462e33006396698c0022d6198b8cc016ce36630007236562c003ba258dd956180035dc9,
0x1be0cb4386cfc65ebf5725d24c0526cd277ed35e47e66c9b000f67c0d2851976759a48dbe00054,
0x4a89b89e3209a2d709c33d9f051cd203a148719d26c000cb4386cfc65ebf570932cdc300248649c2,
0x4919b89e3270a2d099e2000f67c1be8c8d262c26851476740e871da0018609a324d1c3001c9d3d0f,
0x65ebf24c07789e4a14260862db458ebbe48cf52426c000bc1e816a06c4a756aef3cc485e5e400198,
0x815ba6c5606300070dc9d3d0f4a9c626d8c0adad8060abbc2f815ba6c56026c00768321534386c9b,
0x43d2a7699ea142f03fa0815a96c55d9df9d26c0078a8503fa06a689574b1768000adad8060abbc2f,
0x87de40005462c015adf076800835edd800275dcec6606849d40be0f5a0005a09b88c268c9347274f,
0x379e4af21b79c00660214916a64b13568ba79032d0e1b3f197afd5c0158eb49e7000f6795f0771df,
0xc5349df401780f1aa6fdd382911cf9f1001ec007727b0008d8d277d005e19474e8b7b00079e5f,
0x816288c6238b414751da79db67b34386ebf015f17d2ef7e67a79c002cd8e64b1356abc2e821b49f4,
0x769f96fdb66527f7c4001534386df90ae288c6bf2cc268b4056495a309fd815f47b0000bc0e0b9fd,
0x314d277d787b0007c5ec7b000739d4819f7001f10ad8b8cf80db22289db3da1f1002288c4260da2d,
0x97ebc378d6002288c437af198085974916a359923f15a5707163ad235800944327c4007b251151bf,
0x62f8c8e6336689b001f17921b35a23af0268a09b26c000dcde8a25f26e040034386d7fafc053589b,
0x855cb67a1726c0075e1567a17875cbc4a3d9241d90a467252a79e017de0426dec88c268a2320ac54,
0x88a276cf687b00077dca515e70038077dcaa5de40022309a2802271a25a93580035c9b43dc9c4649,
0x7e5e477c08a61f10011871aa7359ec8a23109a2d52dc2385ec0018c021ecbbde47b000651e78cf6c,
0xa1e04001c6a9df1651e00233c0de850be059ddb1780008a231098368b59159d6b70911781e000380,
0x72aa74c9c578000652048c688645a8446040002b81233db22289db3da204000d277dcaa713203da8,
0x649e00034f72dec679e088e2c09a28a142b03fa0791916a11478000bbde479000655e0813807c5df,
0x1ece6d2645f2a7b0006519149911ca9ec002238b0268c99266d5d790005a09b780ee8d1c38962c,
0x6502beb0940e926b4d8e5ac005755a6799b89e32098368b5675adb472a687b0c281607a2d94e6d6b,
0x56a2e79d9e1ce2d7a5b47c4008c42b7b1434a52c411f1000940e926b4d8e7b000955e45aeef64a31,
0x1a2909f578e3c0b9ca826f1bc001b46c62d814260be8483800678738b5e96d204001947c5926455d,
0x8399d5ac00bbf807e55d568d2729df811e746127675c65f20eccd9b6633289e32aee9ea84360dc85,
0x6b876dee36f0007834e6012d4a96bd3dcb6f1f188e2c790268a192645e90ad5d56a331ccd279d18,
0x459102fc7b0007b20d104acbb1ec0029552554837787b7e92b2eca5000300d69178000bdaf8c0702,
0xbe483bfafdd4c691dd16440bf29400d45615c0f920c002947bd475b00e387ad961ec001ed581a477,
0x98e089dea9a797f018fc6780f8a12c4802688e2d6d9c463994b71e097c2165ed25e776a047bbdef4,
0xe258eb441f9bcd80d579b68432fc000982188ed16518e48cbb001cb4311872709e65d1c463c90645,
0x581c08060a0bdfd815ba296256218a3a7099710c3c8982ee288c9ad03d2c4517f909a8a93a065123,
0xa222503dcb9dcf9002288c9ad03d2c4517f936456a0d84d1cb9de876c4f90018a5f93a360006dd5a,
0x88e2d651b4923644455a9c9a8c36ae916885fdad4b1100002f814f909a238b5946d2484455a6a30d,
0x4321575d10001bc2fcf98060b442288c9ad4b17f93642914d85a13466dc9a150f4a8e53e40009836,
0x15aa0b79c55c00047939931ca0f99b9c55d650e997123e258eb7ad1158bd58161000d7009cb7259b,
0x8060aa902f03dfd0d4309bdeb000d15c1fd0620b0bde00015d9399b65800620e997261b47892f560,
0xb698ed70252f6d85840048f8963ad12f560585cb7ae6a7c4004e561805ca3bede5e46658400261e0,
0x7259b0bc0f85677180824a9100018a5f8d8620e9971e946d987c59467623e827182d610f80d72d1d,
0xe41fd8150cd3e460764a2ae63d6dee1ad33561556719f231138628d6c88c00196584d70091082dcb,
0xb8cff44e176795786882804378a2322308c00327da70c4499e44c0085d9e31e2d55e1addc828060b,
0x44e719b9a80e315a74540a6c2a7c3544c000f80b02294a817de2dc5476de5ed9de26ba44c00e1ef9,
0x4210e95da871671a800858400d182b0c933001a0645304ece444c2b10315a81087165d99d9d44c00,
0x7c4004cd610c97d4210e95d591fdfc6c19c000018321175961001134cd610060c845d644c000c97d,
0x8cdd6735531fc0044df1e00d97207f4387f002069c833810005f50815129572c23699a48d7b65eba,
0x365085719dc8a677287f002eecaeefbc9a042165885f0321fd519300007fbbb2bbbef26819142130,
0x74600623d929212ae6316e041fd3058508bcb2bbb9136707f0002b4cf468f9084c0001fc2b4c113,
0xc319e4499266e271fc0085de6c2e238b19eea9495444b09a288c9578690c1260182f3190646cfccf,
0x9d1355d4dcbd85431300019e2311266d130004b09c27002278c9921d91212c8c000d70088c1ff69,
0x6119f666324952823dd57f606325cf430c31e0c30023c928549081d584004c387621826151b4c000,
0x84bd8c95118a228b592096e642800e1ef9b8d88614ff1090a678c78b40355c828060b1ac8056155,
0x4a0003d801831fe80b407f20674db041906001614c25c98cc309d1355d4d6218546d0c63dddb466a,
0x7f0da6ccb444657759cd54d2f00027caeef44d57536f2e2d8792a544b129076467671fad9aa8c449,
0xe1ee362042678c78b55720a0b4bc1d929309726330d28002462234f61e619aa3e53148bc98298d2f,
0x4cc325f7435fe288c5f96d8d46aaab2c87a0034192e3e338b0338004c25c98cc34bc004190abb928,
0x8a049804ce4ccb2002e3108828060b31e2d4be3c9281d1924291b4f98582972632d2a81610c1e8ce,
0x9cb2929306165c98d1b4318f776d19a8212f6325446288a2d64825b987a0001d192464619588c26,
0xd8ce001f051dbe8c8b20012809c01dc8270007a67827e1ee36204209c0009d1309c0055d4d6207a,
0x88d5720a0182cce30e4a07646d3cb297261608b20018546d829726330cc30002b7e5b66fe286527f,
0xe2530002238b5951095112d134611255d627772f9726364a2763e6a18ad14bc00e1ee362042678c7,
0x55d309704982d8250121ea9300019e44d054140055c498060b0adbe906460763d366eebbda05a59d,
0x69e46dd9d6d727b65130000491120182e460adf0850d2520006759a6853e51c006212f09a288c905,
0xb24c14d8fd496787644c8c8a1242f4426618f97c7134ed2269475215421e9f6360182c2b7c214,
0x12d9b1d8428a12451e396618f2f65f1c4d3b4a92269480bc4903d8d7f66fa7c356100082e8475948,
0xa1148dd8d29050e699c85a56200162500429726363d5112ed1461127759288a6a189400019e44c8c,
0x518008c9626759a48d620018455d4d6212f09a288c84982d40ea92160a5c5899d6699748d2100239,
0x1610c3ad620d837eaec3519848ce366ccc7000d2df156499ca6100067526e2523d8b80d1d467f42c,
0x3e8eb0013048787b8d88108c39299e31e238b41d91957208648060bd3e61608bd97263b44b4cf6a8,
0x7f45212c00614c346d2f63d8298c268a232b4449805402f5955444b33d0cc84479b8470015653169,
0x55d4d620479296107646bb8ebd3d9d9858297197e252349af1bbd9a8caf2bcee309a2d18ef554cc1,
0x1ac8068d581ac006f1ae18e28380c1001e9e08ad003836ba314499218c006f387b8c7f620ad14800,
0x779d8a7e68435ce76e463b06b001ee3a98960da37ed22b5db52700075c7820a0580668e42c027003,
0x108bd1da28be99863e5c97f5434c71b489a2706b82c2f1240f635fd9be9f0d4420006b5510121c80,
0x41b8b0caf081c39002d2a7c9a0d66f14800bdaf8c0702068c11fcad678522310544d9b52563bf124,
0xa90371ad477cd94dbdca3b6d00aede8e78b0e4004cd06e2c32bc2071ac0026839b4ea0dc410a9133,
0x715918b11765052002429141d5f6c64a50e0d4b9a7c520018034e420763d92852096230e66f37835,
0x28dc5a8052001f085b6a2300088e2ce8025646d24b1142646b00161e2ef081e5dc74521517fa9d3b,
0xc89c00147149ad122d08519488e2c31991d366661c52000521ac7e6536fb4c8c81f68d376a49917,
0x2883e4e4520020082c2f1240f039fd8161d9cd7c8c2ba0ab540e452271ad41a075874de2c39000f6,
0xb99b0074188f49fa7452002076cdfc8153b450245fe4d90a456a01d0602d8f69da7dc60c22f9bd7e,
0x3040088a2d6a8254b1145fe426c1fcd4a9f395b932d782880014a228b7546aa66094bd4517f90a45,
0x90825d48e5a7d7832c520009c6b5065878bbc05228a076cdfc8152c451b95fe42d482d3969f5e0cb,
0x651f30ee42dd8f0032d032c004b114dbd7f93642d711d2dca20005228a076cdfc4b114dbe236e57f,
0xc74a26462cb4d9449b7645d7b716baa9ce315242b400c148004b1142897f909c50629d288008b2d3,
0x32c0090a45074188f64a5f508bc25d7290b476c6714bca77540a4247f69f0d4a200161e2ef014a5d,
0x32dca926bf86c520033045d7b716a75f4cb32c006477188d3e318cf0022c32c707cd37afdcb5fa2f,
0x6a026a13a03b000645b3888ea001f0850d2771d69050b720cb000526b4a25fcfcbc25d33e2c1c194,
0x4a429a7c3413a800d0008cd913aa2cda0f6000ec6462cb4d940e9174a5c5722a73b4004536f88dd6,
0x71a3d2daa00d0000e4c151c5232dad3d8ec644ea8b2d3d3594dab76499173b642914a37140c7229d,
0xe92972249a9c980e400074188f5cb2622fa80e98c15a520760e400106ef63cf30d0e9290d785dcb,
0xe929720e8904390015a580e935e177dc5200076520820380a876ba5f04e0036a49917ca9c50e642,
0x139480bc8203c0e1adfd814b365068b4f632336a0e6003a9a849b20a2e737366f6902522c355e29f,
0x8155c8757cae8a481e147705a475c8766410e40057e7674ca40010ea49c890468815d90be8413800,
0xae010bc0f7f4a42d8008020a32c2b168006da1432e0b2044e0010651e39139480e42f2080f039fd,
0x564ed0030761d81468ec0003930401e01f06b4390037251c4e2da1432e0b7702f03c489d8c1001ad,
0x8b3a009591b48fa3f1805fd3b3e80090a450763d721ca42cfc001c5266a04ec106029f3e8006b5b6,
0x9257e3310500082038488758a602d04ed948b191404008020b2080e1221d5f23062abab400a65223,
0x8f416420003f17f40601414d785f497f5c672e3d9241686ea0ae81741400629804ed918b19445dca,
0x9081d0623da75ca0a6c6a7c247f4350c8005fe1b40601ae817a81086017e33101000d785f497f5cb,
0x474247f605639a40d69f0942988e0b2cd942080eb4ed010cfa000ed0c9475725d100fa415c5a9d01,
0x65117c81c5262a7404009771d3e97f15249cc12c6462c65117c81c5262a73e80090a45075c8b1929,
0x404002cd94b4f2003443325fd814689bc8b0d433a7e6d0a60b734825e1050017f15249cc12c6462c,
0x420002080e8c21d414000902d9be9f1a1fc0c0680031d40642914fc721a84a51d639a4417a0d720b,
0x84c2f7f60575610825b248400779d81790d4040051cfa406de3e800d4f5d68d130035b7d5ee55480,
0xae96d170fa47c9c95ddb91a07c741dab0fa00101202460763dd60e935e1772d0100158555a3911af,
0xdc801001b681d0500034148bd1db540e4ec0c96144f5b7b9217790182c2f2080e416058757c3a58a,
0x14aef3cf71271aa004ecd35b6415fc8152c4502f8060b5fdb923b525e0e375eba8bd7c4180000506,
0x2f476bd2f9d50393b03244ce935e1772e3d9241d908540c800bf16ed4f5f44c008a2310987688e2d,
0x4b114d357f415fc815b90be0182c8ed497838dd7aea2f5f0340019b449246625c97d060d0fa14af7,
0xdc49c0c800649725839c23a01d642f7f59897052cb1180e400449246625c14aef3cf71270016a8ec,
0x2288c42688f710e400270016d8ecd34340003289e320987688e2d0e512490346625c14906bbdad,
0xb4d940ec9a90844032d01237982df0288760002688d942ced30ec9a908440340c9bed00de0112052,
0x74440340c8f66f874de5f9f34e9cac5d7d3d852000340e5ad14a3251c7633f4d3b1f0304390022c,
0x9560217304005fe4d90a450763d360d785dcb28800c34d785f121d800646278b2d30ec9a90a45,
0x4100035e177ddcb30a3d7f6059eb13af0146ffa2abcba3e8002892c4a57d916493052a4b543410a2,
0x215060bce67f6ac07414ac1d06fe0a42f3e3e8008060b6fcd238d784180072cc27f6d6ab01980416,
0x92766724d73e800728c1d6598972ba3b104410003e98a60366906494ab59728be6625ca7abbae8ec,
0x994ec97198418005fcfa3e8005655f7e60182b070bdfd8178f74d0b410006b5aa4817b3e90f46104,
0x757d21eac4742f8060b409bf758e55e102000fa90a450763d5f5ca41a176297e4e4fa000c272eac,
0x6b6288c4268b4fa4b515491989725f3b07140a3d9241d90b6686e17af0de3e800728c190a453f29f,
0x309fd814054aa1d03a7a7d1f941800455246625c3b0ed566288c42688cb34080027001288c56d904,
0x82dbf388e35e122000d785dcb48400d99c935d1f0023d9241d90b66d0e1b35e1726e0bafdf7725dd,
0x51800307664ab592f9985f25ca7abbae8ec214ed565946a91148d22066d6719cba9f2a25d3000201,
0x651aa8c11148d2221c0049d396617c9725fae8ec34c715669f651aa0f88744523489a80bdfd9bc35,
0xd475f1dc694d506001064858a4c2455f57e4a946309cb816652e9985f25c97e9fae8ec21ced566d6,
0xbdc0315d4f1a552137552be38a35d517000561011705e00df2471ac2bd2500c0015c775485700353,
0xd475f1dc725105c002fcd6ef4bdc0315c4d3f872510af00152137552be38a35d51340041afcd6ef4,
0x8cabbae8ec648268b46c3b559309fd8169eb59946aa308060b445230dc286a18e1726f01ad22bf53,
0x89cec64974170fa170008f6490764247c720012172d7e8f241916659a1f8305985f25c97d9b79227,
0x6b5060015ac371289501000ed5674d8a0268b5b456b0dc4a252bc001d872485cb62a657e1989719b,
0x804b68c2d60ac002bdb48b4268a2326b42b806f10be05bcd5d66f6783645925801b82b002ef64a31,
0x1dd355b8f4689b21e644170006d906406f50ac761c95d485cb172657e00166de4662329702633a36,
0x8060b0dc1659cec629599adcab185cbf35bbd2f700c571354f3f9b21e544878dc00c00d4f51d7d7a,
0x5b66b135cab5a308043705ac600c0000ed6135593ecec00c00645941011148ea7691c59b04d00230,
0x5fa3c90645996687e01b6017c66de4662278ca5c97ebbae8268b46c309fd8169e048031d44e3b18a,
0x56cf515c00d6d087b9cc71d19434ac13400404036d22d09a3266d5dc37123b803000761c95d485cb,
0xaeeba08c198060ba78150c6721346e5394a17023000571715e3d4f45e86e0006f1d0fd4fc5c00175,
0x1b95e3d0f55e8150006f3f53c4fcdc1b8005394a1bcfd4f13f3705c00025ba8bcb44ec9766766997,
0x2f075b45763b023002dfba423b76eb06cbcaf6d10660182cec0565d66997aec22a78319c84d17057,
0x67857001ae0ca5e15c00725cb9244d001c3c357e8f24191649a9d807b1c57c2605ed8e1c01509aeb,
0x1e9009801d0003a588970cc005912ec72002537e1b71b800d9a347b4d764a2c70c5c001ae15e5e,
0x6487e654ac000746b9b78a23109a23648797fde3751c07f6010bc790018046ccc5f001afc7e0f479,
0x6bb664a90f0eda92da2c9c7a082d9202e9537000655942bed3639362d8006487e2bc008a23109a23,
0x11846002278c4401518b7c0f63ec006dd60702018282f7f5ba7510c3d400c3215431d71260b3d000,
0x9dc3e4e57d7222e3f4008f416a80fb645da102280983792223dace16527724d2302ebf5eccea6de5,
0xb4d266390d0002f03e7742000645da3f6288c9ad3657d4e43e9dc2fdae8566cfd0002692223dad94,
0xdae488ca8566d1c002278c4089df6be419b9f919000463f6278b19443677daf9066e7e118000183e,
0xa89670c411c1d7baeee1e25d95e4110022c435944340090a9f0a530002488a2324219ba151f0002f,
0xa30ae98cece021977d055bc310003e4359102e9503e280983688e8c9c994678ae499a44e4fd50641,
0x4cc08152a73f400e8df90c400046f1bc8318a008422a7a15389719e51cece005a723650440009837,
0x4e0fd0009c0057f151bf316b03482900011270014157f0c4fd8c5aa4b1bf316af0a646ac0d204400,
0x4400e01df62d005bccb6759a1d6284f90867a8540000d0e1b692bf11893bc68cbc8268a0ec97108,
0x75f854727747d30046278c80b09a83a319e044000463d9241d05a46a80293f500118fb41da464520,
0x205a742f82c180a400601889095a6c605a742f82c180580052d5a5810129c4f739fc802068291e,
0xa245a005335fcec952f25b2f11680051cb3570ec16b805229216800908296c55a5804f73a004c046,
0x86cec926a7571cb358b33ec00005335fc8829c005696040508805ce47a854e25c97d9e66cd3a540b,
0x8b4268a232169b1c3e05a74299195d0be01679e266e5c97c1734eba29d473eccb632395229204400,
0x5ac5a0020082dba0be05581b1118003d52a43dc6058460460082dba0be05581b1044005a1d704622,
0x16a2d29e280985a003096015dadd9ecc9275f0f50016852e228b42630232a15e266f32971473eccb,
0x270010c5a85fdaa0f92c4c8c577cf5001c61185a56960131cea885a001b76c6050a6a10be013d54b,
0x3d4175ae1905c005fcecbcaf10f991650f9cc11199d7b639d677d7965e5fae817a74200a2d205c00,
0xac9c50c4003d5aaa212c4ccf5000203b2f2bc43e6510d45d91716e1080005ae1908000a9d1902288,
0x8288dac08d0020170115a14a90983788e2da473c018170809c004315fcec0f8f58c4a74cc1d06254,
0x8d9df72a9908000700374569105ca9080170009c005055fcec566520f9df5b0d2ab1325e41d05342,
0x9dc2688e2d0188d05ea90504f29d7f3b2f2bc43e65191cc2cc4b0f96ac1700020414df32c7529c00,
0xbdc7bb48210aaba0c400bd2f920efebf55e1dc6953c4f000f9455c029431000310bd087f6058a231,
0x5c000c420415f077dca4ca1619d945cc200017f3b2f2bc43e65191cc17b63831b3014aa5c04544f,
0x678178020ba042f421fd816288c67709a238b4060809c005053b1599483e77eac4c8146a2a9a21c0,
0xbc5914b040122a70e1116999d5e4310009c0057f3b2f23b6f19516c0800056960c244c2ae638229e,
0xa140fa1c200c438e01df72a9704400644386b5a845038001f0c55df72848a6a16674380017f3b2f2,
0x30d4d01700011135c9c463c906459245a460176dd156d2228b426300738a29e575d1c24ab98e03,
0x168004b44c8c9b48b42613c00602453f17e7150f058160012d9559b130003ba250e0006ddc058031,
0x2185e5605e002f4be5131a4001a7535635b2005e185f24adb8184001dc6f3f9421a4007c0ce8da29,
0x142b5678b351e31975ad1400099edc6d85e0001b18670d4552d6c501788f705587c880140004b92b,
0x19463a641ec00679e21bc00631f98c4bb644610009c004c55f4d8178001698a5f4ec4e96d6505e,
0x5f53a200503b2275b5911f994444db97f89976e76fce45e0360025c086d11846f9607b5b57115480,
0x675234478997d7bae8db3893e5e1b432ae5ca0800018c3e18ae00f6140000983688e2d6d02c1698a,
0x1a6f7178368a232140d9628f81a96d5c4ec970551be580d8002025de50ec9718eb546ab446a0019a,
0x9a4ec98cdbd78689c6222bc460015d13d8005a429141d8f64a5f90f119b1c65fc814e50bc2d8069f,
0x6482688e2d504b3169b636e5fd34bb3b050000d911a278c99209a232cd9436e5fe2669118002025d,
0xa7ce511850168f6418b51ce23338460017d361ad419b62d6288c74d36e5f644ec2ec5a002278c991,
0x3da3389d91140006b5b68a02688e361400013d8090a450763d9297e43db1c65a97f2050bc2d8060b,
0x84bc9734d3b06a0006114069000fc714680017d361ad6da28d34ec9706118400649b48885a00050,
0x11e3c9294007642657aa8b17fd0dab644800002688d941ee641aad2b449e3b07e4fa279759a1cc00,
0x82c7f2b44b2000009a2320dae8c59164b7b970bb218001fcad4bd8820c008a232125ae82c7f2b588,
0x9799a6778997d2c5fe4d90a450763d725cb4e6c73748d002f6be30110957c081a534868a080125ae,
0x738495e09e00074009e9909880763d9387400161e2ef2234321d2420763d9388f000326783200176,
0x124485e49e0020182c184c2a00d606155ce5dc550034d5d8c87f59de248a97c35992ba4c20082ce6,
0x8b13b644a5002429141d8f57d5f9cb27d0cb1d1e4e4295f18f7289e3b187972d1469972f4bc9a455,
0x1ad2789e000f4857112a400279805fca529ccc926a772dc64609e001c9136a7461c629c00657aa,
0x1043223ef261f07278d72a48f0031b6209e000572a49e5878b23e278c9766459209a236753e2808f,
0x4e4d02d74d5d8c6e265f48c252f089224003b187b45202f0b85dcb5002f21d8ec61e63294ae28000,
0x8148967a17875dd22400c321585de686a238b311ea8268c9914a90f47833505c67398fa3c40a9d7d,
0x43d8090a450763d5f5cb4e5277298f6625c97cec34f4d974391d63266cb5000d726e0082c2f039fd,
0x88dce120b65e04422800678a2101ad2d66563d989725f301154b43934cb50019266e273000029d2a,
0x469972e0bc9a4550bc487f5790d444a7cb688c2534000d3576321fd6778922a5f0d530a7e0082c25,
0x2f269154250bdfda7c353400029d2a43d8090a457181d8f57d0a5cb49d39b1d8f7288a3b187972d1,
0x406b4d0657aa88d154b5c660242914290763d5f57e72d1e4e6c763dca228ec61e5cb451a65cb8,
0x2d4008b1e46454128000657aa8b1416448d000742b08f280892d65e3416128b8b656232363209889,
0x70d8b72e4923000342457217e4e8d0001800e9433400022561e2f4d5d86d4b17f936454e8d8725c3,
0x97a3a70e230986d0017f9512c5b22289c6d1b400234a0650af2da2289cb5230f6da92645f2a3430c,
0x926a7728d67cc6d001f0140500023a8dc262d4005878b23000230015878bd35761b6455f53a361c9,
0x9c7a082c0ba548d00194655e78f64929c1d908dc234001b4c4c36f223001234762d712461c61418b,
0x70e23098b5000b5c304d72e3d924dc9081d2d4002362126e0b7700e8521c674b50008d8b192455a9,
0x7293903000650b6dce1cc564903242d980c001e44552d6a58090a45e820b0763d364d6000b535e3a,
0x4552d6a58090a459c41d8f5c85f8a10fd392d400140b5c340c790d64b65e60242915c90763d721cb,
0x43d454749a111cb5ed79e265c97eba3b34d19c759bedf091fd0660b0d530268001237682cd6001e4,
0x5d815000b5651952d8af88a273589ad9a49a9dca715172680090a453f068074290363d7217e7292a,
0xd53008c00603665fe3c906492952a4b6a7980a764b107922289d8e5ed941c01508c6a446d1668ec,
0x7f2050c02da7c230019ae265c97d11ae8ecd3475b7c1982ce208e6f19dfc6e8845e084000247f605,
0x9900d1117b08d9ae248497111719cb3b0297cf4d228679bc44001765e6693b25c1220bb44239bc1f,
0x4e4442867111000c349a056429141d8f57e5f52a43da9112712843f4e41500194654b61ecaf88a27,
0x43c8d479396a58f284449c6f2181943b25c992d165c215e685120440023a70e2309867001c972d2a,
0x30002b0406b40c2241519c4422a49a9dcb71918457aa03000724dc2280090a450763d5f5c972d2a,
0x1a9054ac228b3926a79c4081100027034e60150006d0309c0d25c6b5068a02608623b459563d24,
0x505b3d34150039c0e5412885200439000906003b8d2d3110c126e17e724982ddd0e5da8b42e8743b,
0x148005059188a278b2d30366f378247f6057cc356c5caa7c500957d384d811000270010d015888ec,
0x9141d8f4396a4152b044630523b0d9c560b1200c0034d33e278b2d351d940365d9bdca3f0de49b20,
0x72b158584882d9d32c39002429141d8f4d9c560b120150000c678c0491154b58f6625c97cd30ee42,
0xaf0dd0e4006b4150e649601c85f93746c3b5f015000d72a444002bf24b7385a14e265faf0dd0ec00,
0x9c439002497217e4392946c3a63d7cb4cb6afd91248396a271e820b02dd6a500b0021677214e265f,
0x858d982d8e72d7c6509288c2e9aabd1ac2a02c00451176462c6503b001c85f90e4a5396a03a0fcb6,
0x47539639cb15ef23a65c2985fb4597a8179085481980b0018002dca0edc5a9dc85f8394a51d4e51b,
0x5f09db482197eba368e35d97823839000ac6b84123c32140440540b90a451a0fc0763d7217e72929,
0x6cc41002429157d439296c1fc814296e42f0b60182c9f390578a23109a23649aa655244493e8bd8f,
0x270010e4346b506972280842688ed16558f4900b0008cbcb4d106420e63d074390017f9512c5b222,
0x2b43400192dec8398db718f8371151654ae70201c793b3c97f9090c0764a61434002ecbb72b0300b,
0x9141d8f57d5f9ca0e52a05839000311ba012782f61eac0e400bdaf8c044255f020694d0d1bc1fc7a,
0x6e4440007404438628395fd804ee556d1c25c8318056027b090bdfd723079250c72853ab03900242,
0xac960060d181ab0040440010c38ebd0f111ca9c525aa7148000bce77f6acaf41d0503cac1116fe0a,
0x4813b5ed72278e9c265c98dc8c1e3c9064946cd46601b765ca5e4448060b6fc5226064a9eac714c9,
0x1482fab0ec61e5c279725755ae90321bc440020182c310603297aa02785661d60ab0c9148005fd80
]

private def ch_6_2 : List Nat := [
0xc8d7c321586b110de018290c209ce5804400011618570018a11242914680763d5f57e7293972c98,
0x444f058160005735c9b8020b0bdfd17f0cc4901678fa15c0085d9e8561ac4713431ce17c0011057,
0x7b56852dff801ce11000c358090a451a01d8f57e0a5ca6c53994dcb0e4000e44415f0d5755a678fa,
0x1d30761e66111b713c9e602429146e0763d5f9ca72d390580078dff7a9d4701fd8042f13c0045439,
0x58006f1b7cadae8a151bc875595503dc340009c6b5b6316288c42688e2d6a834bb416648f302f4d,
0x90ad1d0f3d19c006778915c009851bcd0340000105aecbdaf8c06ee10957c081a534eb0d0ad09c7f,
0xc1d918c7306b5ca9746d002f6be301109572b47fc094d31d880d182970573ac80b8cc38f24a2f41d,
0x775c6430040026ab602501800010069c4040021432e0b1207a002288c4bb6446f0017fd0e494dd20,
0x82c56062a00100088c062640d9c40d0006d5fccc9064963937a9dcab45d9714bd5e5176522301006,
0x1e98a0125d61f074dc040000490a451a0fc0763d5f5ca27939475cb63ad12f56003594359793ca01,
0xbb4740c86d0122ac3215c450c75e0082dce209600100002da01b400574e9c25889711b15c6f6b440,
0x7f5ba0e0e9c25889706f430576b47a120f214e3d6297922c8a61f074dc8d0025db19ca2280019eec,
0x238008f649076425f8791e40072b15a2cce8042f238009706f1bc006f03156960bb20182aed0442f,
0x2f6be301109575370221886002ed3cc6d2bc4f380e91b879238ecd35761d48f00050dcc8ec55b6,
0x2400072dc94e48f00050dcf15239ad8a02623400011b7235ae8a23109a238b5926506f21aec23c04,
0x2118161e5cb44572f02388ae5644230034d5d8bce248497f542100072917716a77236723ded95439,
0xb445707e699bc5508c007b65505d8090a4594d7dd9d7e6c44674a056a42f82f6108ca10fd3905c00,
0x118006a5c6a9d7d7248f4a83e08d805a20082dba0be057fdb108c009081d0a5b1ab42f3234d6065c,
0xaf42a82eb70601dacc170030d3116883e0b0bc550025caecec08a67a781b747360b1fdab41d052b1,
0x8c9ad100901ee645ec1772c5508d0f45767835188f241917116485a8883d6004615e5d60663b441b,
0x99023100460010f457678363c90645c459241a278c580100901ee645ec6a11ad115cec9743d00228,
0x11890102316492d78d80112455f43d000464b5e3602429141dab42f0b6011cc6111800709068c47b,
0x1ee6408c23001687fe00738460030d310557a9cb1100072c3d169154b5c652db1602420a43d0003d,
0x8a0a1d3440c1ea723c23000234b59288a2c05c3d08c00602429141d5f6ad23c390be010f89718671,
0x9a236508d08c004560d64a3105439000234559288a2c650170f423001a97184608d9488e71098c6,
0xfd3905c006501705c0072c23169154b5c66c6050a6429182f82d80d3e1208c0008c500e44605628,
0x6c6050bc170004408ded95653601d290a4516b675f9a96c6050a42f80468140691ce285f4179c4a1,
0xe4001d0117b70d5683608c00bdaf8c07020681a002ed3cc6d1d0178f64907642d9c5cd996811a0b,
0x716a7102d68c20b488e375ad00fc00140158a02688d94238150023d9241d90b660f4000e30d56836,
0x82c3f001ad6d9028c48711000d99808f241aed2d4a84c89c1b1b191a7923444850fe6b6d8870fc00,
0x8c9ad66c4c9b147306427281d5148a3783f000268b43f90a450717e4a8449b1ca499453c2d0dd8e6,
0x10f455180ac0300c0088de409a288c92d51dad306429165d0757e5f5ca229393784c001940fe28,
0x9795a67a659a17c6625c97eba0f4030ad8a690507291d499c891594601e44b42b000153b03f1302b,
0x66d0a80e380010024008060b0dc099bc090007e4fa278c59a6b65d15400629df1403f0003935f0d,
0xae83f054ec1319479d450f897a9ca7d9a424a81d0a47134ecd2e29f07354155968c8441eed2024f1,
0x8f649739dd1341d90a1b8752ad0ebf03a288c4057d0050030d0f55d569cb6791849dc65f1989725f,
0x875dd01400c487617d9e1000e857114a90c478602ba4298dc624c5ba9ebd86c150015d6780385d21,
0x67b0c17dad1e8480399d870040000385dce7761d0382e88e7a650ce88015000155740588d9e0ba17,
0x38b82e9ce9ced41f27950591014000580406aecbb41708c2b0440926e0082c2f7f6050145077c15,
0x1f12c9e59101400044380240035c9b8020b77d8b906490bdfd8152172d9ecc45f47a1a8552a43108,
0x1b40935c9b0160082c500bdfd814a26795d8570cc445f47a1a4a90c4200e2e0602ea4273a73b517f,
0x4200e2e0602e8ae90a6373a73b50201f279014003cf2b0300c000747b60d5a04682db18142f05400,
0x580072de70fd942801500015014010300935c9b28a0082d9e0bdfd8155d8570cc445f47a1a4a90c,
0x6625fae81649a16639a4ca8a0342d31f99b8c8268b4c28168b6c015001946762309a285200a0a86b,
0x602454557e6c6054e82f805c8c5c69178150000c5755a678150443603000288fa141ca0ec159957c,
0x58179158b5f8504e97d014006012d50d928b1ec65017000012708cd34419158b17816002539545a,
0x90a450757eab50c0bc2c0b60182e9f701d739178a50ca8197d33539030000170d0f40c1d0233cc15,
0xd36f24b1141040c030001bd91650e94b1140317f25050858158168b414160002f0b20ba51d605400,
0x65043a0013000f3cac0b1d1b76ba288c42688e2d0306e3a6f21bc8c0040c0007972c160049c231aa,
0x4a51d63ad10842a07e32af4131c092db216a39a80ce6f0580090aa404013a80b4449bda39918b2d3,
0x63adb086deba0b4096eb08000b44700aabd06400729c50ec17000011406f7280f0383b735c5a9dc8,
0x63ad1b4c1f10e6f5e48b0ac00b6d2607cef9bd7922c2b0017f1512ca9d9188a2c6501797505ba819,
0x6eaed0bc0f7f605024e96158a9710c15cf20adca4998eb46d307c9910e6f5e48b0ac00975056a02b,
0x63ad32642e629df35c360008f35ce962185972d146e6a4e4212f5eb5802e001b76b9606f0318060a,
0x86d1b6d8e0fc0072c8f430ef5e5d78020b7388258038000d7c32157250c75e0b209080dc0072926,
0x4e4ef5e43f8060b060e3af4071018e48ceab6c212f6de5805610000b4570084400002f19a05b7905,
0x717c975a80e26a1004463ad1084bd7ad600ac00499233bcea5e6db3ca01084bdb7960158440010c,
0x10c10002de974b46a13e440bf0d80088a2c8c5940ac671d2ed1b4320d8373a5886158a9726346c57,
0x580247f5e00d6a4040006dc090c60182960621850bdfd4e4983caa4042a02d13e2fc8a22c355e6da,
0x2eed18c810040006f0670b800bb436729c523c101d0d70c9886142e9a91b4e5a8264bd2608a01a2d,
0xc703e6a2710d80048d8e5ec36e265cae8e935f0c855c94785b0d800040e935dc90e0360025c98c6f,
0x740c8366292135f0c699c94792369036000366519d88c268a0373a5886151b0e00d2f6d16391d,
0x44318060a580e96218562a5c0bdfd6e85743098a9010653a06a0992288b0d6da0400048c1063810,
0x202ed3cc0c1b72b2246e6ddcb725ff431c073a0a0ac00bc82b64410cac80bb4100002ebb4366dc09,
0x342f3c994a2d7901843034005755a6dc740c82b0008c5f50e4a4100ac2e5755abb5b71d03204000,
0x735ba0710c04c9804c001d032035df690d7985880340023cd73a5886165cb451b4e457084b72f548,
0x4a58e04c1c218678a1ae04000bb4f30306d23c747a8ee070000baed0ac0d6dc090c60a580e961663,
0x306d1d1b76ba288c4268b59213c1c0008619e286b813002429141d8f64a04050728173f1c847429,
0x243104601829603a588c265c98c2f7f6056e86f46c574300e5f0538f4980588c628200580004eed,
0x976de6a0568042f0283f7f605af57907c073a26fa8c3304a7004800b458e499cab6e5d3a836001b7,
0x7f2de05ea7a74981290c0480063812499cab78b415a01829310bc0a815ceaf42001c120018e499ca,
0x8ab3cc32150934f82e7720812000e96230962a5c98d1b06d7c0d8212f560048191c20182ebd15828,
0x22a8574f20a0b0800098ed12f527478ab07c00231615fc549052c4a59188a278b2314359a65012,
0x738330025c98ed106cab0851e520910aabd0a00088fa009a8407c00080e91bc1f0218e9c52665008,
0xc251e4e5a40d8008a921cc5df4e43600318765a80216007d944998eca8960a0e98aa15cc74f8010c,
0xa64a0340d0023c906a726036c60336a19de265c02126ca8e95822a85731d3e00431ce0cc0047436,
0x721294743a63ad3036460d9cbc3095984e9c2472972d115cbd522d801a230be052e594a2c060001d,
0x260367645d6a0085800d3a62a85521cc74f8010c738060025c98c6f15f7a07d26ca8076382803400,
0x9711bb44572f5485802f7f45302000c25c98a80d0011e4e5a40200004850728170ec068f241a9c33,
0x12858800170030c190b13a65c46c575f179afddf6909248d91696e0048004758e022d3c30b13a472,
0x15c92851a807c0705d7977da448d91696e005c0005d6020a0b16078a741700017a801e15a0105c00,
0x9241d91854141c8439297143a03408770124790c05e2a85420d3e00581ce018003a5885f25c1bebf,
0xe2d879292c4a654076467671fad9aa8c4490200001aec0b813018000401c0baed0ac161d03201a3d,
0x5840d6218504b8304201430f2020007a50a048006ddc0544100007f6bb8318e28c782688d9503400,
0x95252935b0438160031dab1b0104fc04c00022ecbb48ccaef202000bdaf8c044255f02022f2caeee,
0xbc2d8049fa7c569a830580bd327544e7900fa6f05c006dc090c601829606142f7f6056e90c14c13,
0x5f6419141b5b04188a27ab02c092ce08b36a781c0025495e529357f90a454381d8f5a86c1fc81429,
0x71cb26018439297157f9082904db00bc5204c005f64d90645a9c41716acac82f82c880601800139,
0x188614e962a6346d7c05f1d04c1d90a465b17f1522c8c41b2201902abd0f00745ea7714070023d,
0x1ef6be3016f0adc087f4a007002ecbb49c23161058740c8078ab0c85711431d78020b7388258007,
0x22ecbb49c2302b3cc0c02f4d1d06e10642915b70763d725ff72d0c701ce82806000425340800008,
0x9156b028004a93a602457200a00039044070015c566f256b16018000181abb2ed014050000600407,
0x2800741cd4380c002008296b02c0092b58e6d2645f2a715cb995986925c28e9de3e008280a5fa41,
0x7340a0000a0764291b663063c4b52ad659b8c9985f0268b6bb2fa9e2140b0317157da54160545015,
0xa5c0a0015d5699e028d74864962c0a0003d7280a8599dde8cb8026877d8b72e3c90518175ce43971,
0x691975cc13000d7c3215c450c75e0082dce209600440008c0702b0d26cd782ddf62f12926987280f,
0x3a6630be05e6e1645f8f028001d032045883a7099726346c13e6d260580072a3d924b07212905400,
0x12e0b12416002e36f36e20a0b1fd2831c4b05400bb2edbbef10188c007800282b05416024318060a,
0x3c9fd8142688e2d6490cdec4598d859285158414e02a9e6c0c9fe80415dc8580c000ad20cc709a28,
0x6808c0815bbc0dbb98803001584126178304201430f201400059b7e0c63041ae8060a8a2315442f,
0x37559166554657e8592a2734f47d028000049c315046d801001e17a1ef7d80502af6be30110957,
0x19a0509a238b5924337b1165c6164a086a8b440a5394a3fc77032406b1b24580a0019f641934940c,
0x60a5c98ed11260b500bd11e4aea95107646d3e6a09462b980a001b7e0c63041ae806288c5510bcf2,
0x2c8c30d23c929829701d90a4604f433af4b674d248dbb8c99a0200003588028ad20c3463c268a232,
0x674758c9236680a001e17a1ef7d805012f6be3011095706808c080ab8dbcdb8828060b1fc277e588,
0x7f4a46d84e2059d8700c0020182df96f80d0017fc1c9e030006def51d011425883a7099717346c13,
0x4740d8f1c80440072a3d924b07211a0480061f072781000126474aa0340090a46033800342f0380f,
0x6d84e2061c674120000a58011025c08060ac24f26e90c048001d011620e9c265c98d1b04c10e0012,
0x7280d65d035cc0a00009854130001208c07c347626e0082cd7c302f7f71117d2a4200e2ba63bd4ec,
0x7f5ca2900d139970300004813c35883a7090425c98c0a0451be0160702018282f7f5ba430538f64a,
0xbcc0a03009008326787600800c35883a7090425c98d1be0198356288c874030318041d8f64a0bc0f,
0x8740ec4e7a7e4093b25c5a99802400e01e577dd35c409001e17a1ef7d80501008bb2ed006efbc406,
0x7a1ef7d80501008bb2ed006efbc4060095d0ac2301d9e00cd726e174860b8f5f7135dd0bdfd07646,
0xa7c35865f9e3e0a02800785e87bdf601404022ecbb6ef0095d0ac2301d9e0243d49e6572c07001e1,
0x817540292a4b57e8f241914bea780d02c0c00c00c545d3991d034006db8f57d0b7400c001802e8fc,
0x7bdf601404022ecbb401bbef1018025755a0ac23678030243d01d7c6625c97eba3b3807282f0a9fd,
0x1404022ecbb401bbef1018025742b08c090f4076625c3b380728038060b7e4cb8599d00400785e8,
0x785e87bdf6
]

private def chunks_6 : List Nat := List.flatten [ch_6_0, ch_6_1, ch_6_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_6_ok :
    checkRef 4 10 1023 31 1502 64 0x6d00000000002dfe00000000000ffc000000000104000000000000000000c004000000d04008400000008000c00000c00400810008108000810400000080002002000000000000000000000000000000008004000006000006400000000200600000400840400040001080400412002000000000004000000000000000000000000001c8000000080000000000000000c0000000000c00004400c040000000800000000000004090010040610210060820000800800000000000000020000020800000e2000000026000600000e0000804004400e006400200002000600a400400e00a411001000120800002000002060600ebc64000000414c1c3000000000001c0c00000d9d66f40000000001c001c0001ebb7aec01041001dc1c300000000001c000001c0f3b7a6c07380ef01de03bc0000100005ddddddcdc0100100005dddddddcc090412c1777777000204805ddcccc00004001041049049249289249a5dddddffc00020000492496582092002000014482082eeeeeeeeeeee000000000000000000000000001000000000000000000000000040000000001000000000000000000000000000001000000000000008241001208ac92c12cc0c0d9cccc1cdd910c88c8c01000c0cc89c98dcccddc1c81dccc0c000cc0c8cc000881dd890805d8819819c19dc99c9d1c15d9dc9c1818cc8c0008cccc000ffaebf7fb7fdaf9bc27
      (F_1) chunks_6 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 132 (fun hT_132_0 => (split_var 124 (fun hT_124_0 => checkRef_sound leaf_0_ok a hT_124_0) (fun hF_124_1 => checkRef_sound leaf_1_ok a hF_124_1) hT_132_0)) (fun hF_132_2 => (split_var 133 (fun hT_133_2 => (split_var 122 (fun hT_122_2 => (split_var 130 (fun hT_130_2 => checkRef_sound leaf_2_ok a hT_130_2) (fun hF_130_3 => checkRef_sound leaf_3_ok a hF_130_3) hT_122_2)) (fun hF_122_4 => checkRef_sound leaf_4_ok a hF_122_4) hT_133_2)) (fun hF_133_5 => checkRef_sound leaf_5_ok a hF_133_5) hF_132_2)) hF)

private theorem refute_cube_1 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_1, validCl a cl) : False :=
  checkRef_sound leaf_6_ok a hF

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_1 a) hF
  cases hc
