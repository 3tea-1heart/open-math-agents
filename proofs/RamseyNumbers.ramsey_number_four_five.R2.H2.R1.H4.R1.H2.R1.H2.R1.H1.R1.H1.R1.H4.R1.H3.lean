import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 13, 18, 81, 38), [(128, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x7c91c2324f0bc2c86efc001aa1361abec001084354afa001b06d233be40011096b5a626f83e53c96,
0x86adb8f9ce86c44565eebf46a5619191ea6082db0024092020666a656191bf4007b9f690247a5a9b,
0x91efe7defe001c111d55c00006646a8fd5a646ff00158971918fc25bf800a20361fe27a1cfa6aafb,
0x2187db5a956158842f04001d574500c0c001184554f02002ff66648bfc0068c390e94dc040064641,
0x4b48f4b4000524f0fc4010551c1c006ce33b2daf0c24d401c2c18000e1bc53305001bc736a45f17b,
0xb8ee96fee4baae536cdac1702a9086b5b01aef0786c0e93c3f100415470800305a9086b59be6fd23,
0x5630d0030b4063a716028322b6eb0c001b07225083202c2c00374e05630a001605756d38309002e8,
0xde7fc270a5b87fa412ac35c547521191fe6c21585400c29621ff0cc351d485fe6c250c280067194,
0x925fa87dc59fe820df0a00159585f28fe41911d5c0e308d100169c7571982b61dad415bee6c9c6f2,
0x521bb00004a91d670c7c3ac7b75c57ea1fc312a000c489c4d6aef4c38009fe820df0c0025080927,
0xb0e610381486c0e0027fa0b0c87c7e72d27435fa2e99663e5cad9b4c39a4b8af4b01e86aac39740e,
0x704ffc38000399c31f0eb1ec70000eb0e4fb600602a9f0882b8600e002f2bd30f002f37a1aa69a29,
0x49ccd87e98089707070e47cffa7dc32ec0cc41b559e6b668bb00219abd88c40005797076d70001bc,
0x8c234402996c01f71de12ada6984bb58ac116cfe715cf86e7fc30160ce602ec004aac772dd6a09c5,
0x7c71e337840068c61ae1b5000bb57d711f2318cc5b6c1af4551063da3186b62ec007570377471,
0x57dd5c0e308d2829ae49b040e31cbb001c89ae6b00162c2a820005b3f9c573e1b9ff0c058339826b,
0x381de56191bd70fbcde86aac1ad60616e5ca08005a591bd70fbcde86aa278a6b52edb5441a6985e1,
0xbb6e95f6cce18cd5a6bef54430f6d5e82ec00757038c234400aba0962818de939b06eadd6e800,
0x8b22c0028257f03381de8d158bd70fbcdaaad62c16edd001dc6d8e182a82000bb5759967196424bb,
0xad49a312024752732a1f7ea7b002dd5a6f5c3ef37a1aa89e296d6b5441e16995f757038c2349ac5b,
0x6d67b0022c58a7ba0a063795f93b038c1b08f22c001695c6f5757038c30f4030bbcdaa89da69ee3c,
0x198ad9621d2ee2c5815d9ed6d5a5b38cef56bf0f441e86d4bb000de3815a57ef56ce33c3daf7a110,
0x8c5af000bbba1d92ec00bc2f12ee01565617da47755f23e4bb000f5412157f641915f20a24855d98,
0xb6306001a6c2261b74003e4f570a4d945f69002a2de9827ebd26508225af5a1eb6aa29a08006cf06,
0xbc16a5a800c15bc9852349894c4400721b085f10002ccb50050b01ba5b0c000646590dc20000481e,
0x1bc53081201bb959067c1f0002e7602ed600008a5ebc0904a92dd6261dc4c00735d0750ffc4800,
0x90a44199667ca82c60005fae5c5c008761a807160023197415c5400729c78e3140018663189422e7,
0x4bf1a001bcc154c9dc81201bb959327a532002012de40599f6c64009315a0a240921f76664b92c00,
0x20000c51af224425471162e8bc6c0080719599687da47c51f23f682a08006198cb9ea56f14c20480,
0xc6c006fcabb3a560023f921f20a245599fd6ec006f3054c94c9dc81201bb959e945b1b5a0b42a258,
0x494480026670d7b7361b05b0698b1d0012648dbeb38249d6707417b5f07d9a67404b1c001fd19a45,
0x7931e001835ec4a7194fc78006f83e53f040003706a9849400b38249d670c1a1b9d312c118311448,
0x5edc3726389fc331200047d8b8e68c7931f002779a5258e0339d670c79d4735d047e7362dc38e576,
0x1d570a4dc5aa5c65043d4b4961bb2182d2a25644318c6d667ca4191f1cc7b1d121bec1270c7dd4,
0xb296c6000121003e5bbc6104805667c9f691c48000ad9588921aa5a91c1519552208b2348e52318,
0x5a04893e51709c1400f9555bf6eed520b187c966805042b6562188da9116238480024491c1e86c1b,
0x1231d3f500755c293716a95afa08863d448001bfc51c78ccf988aca6edb32ad0458df691df2c7400,
0xc7c003f50048dd570a4d945bec5881a09269dc80b58895458b2228bc44947aa62056348f5d0c7800,
0xa2d5162c48001c2936512a02d20081226cc4bd512e088604fc7188000201599f691df23e5c2c664d,
0x37880000486f3055331e6ff1d5a266c7d043d61d49a776ecab2b658b2a56201299e5c19449720489,
0x632bd420992e000bc2f1bcaf42020158566755f691cf97c880001043d6157f6417c957bd55a56173,
0x8d2d10c2580b5810017c8ca004bc008071f599687da4091df23e5d570b14936513f42aa0a988689f,
0x4bd8b99ae53694c679d83b61281207b14e63dd1a20481002ec59eed65ca03e2660014c5448153000,
0x225103980063189662a55a1636f31472a387ca4191d2648d10a75fd6f9c6618990809f86ed660712,
0x678007ca417f4e66cdaf8c486224ed0c258a75100b49f265adb30ea966c5810f7001682b658c70a8,
0x19e7c8f7911bca94863adaf5a0ad960a84409b3b11a3c8e996ec2810e90016658f1b2b658440a8,
0x615300e0007187d3fd7c750ef0017b5d9d4c4a34b94ff884156966298038409283eccb3bdb890c38,
0x6f1260e1667f46ca8438001f290647a75fd0809f86e74ad4333bd7b5db12b96d1368424c9d80e18b,
0x9b0ef5c8549d269058f20004325e293bc00755c2c524d94568204ad2ae58c5a56b282d2a086226a5,
0x631986ceb10a022ab4f2001685ed981f6743dc00599637f6452b5982ac2890256c76ca5edc6724fc,
0x7c85a91247a76b5078a0056a2bb66cbb12511a693c8003c9f2906477f57c3321fa60203df1d71e33,
0xa3e69b944536842520d2001264a5d47064d944f2c0e308d1c70c0d2961689582d66086b62997f566,
0x3dc00c0e308d1c7349682b59895886a9699a91c17f5667c85ac624fad48902d469c66c62c8822c37,
0x2391a47a076e2164a0007ca44c629a93c8951888262edbb2e536848760ed5208a2391a47a076e216,
0x8d1e48f5d08e411001765c9c67b6396159042d300018b22128a368f03128002e536848760ed5208a,
0x91699a814608a964a2d54c2e536848760ed044438a44545a2a6101100117521850e8458a6bc9dc11,
0x9b0379c6607f71b9154622cc6b54ed6153144c39696bcabc913dc008e610694ed000f7599fdc6e41,
0x21aa5a91c1044f75d9c39ce7f7347d5f1657f645152400a011002e511a2936a779a40b1084379033,
0x471d71e338e198b29b358df290644c61fd09193ab028ab42287e640d811001682b5982ae56876ca,
0x6bd685d8adbbe5870c639f50b718a747c9828e961f400b94da12048001d83a438001bf0e0f26f0d2,
0xbb87d274d248ce6729af8e08671a9d59ca018d1b044006f2a5219af5d9c31527f34800499bca9486,
0xc038000bb202e8b8ee92e2e4410f56ec11401d570a4d9459e205f29064491e1d7f438122ec5e2ed,
0x18d78280002b47d95920204007b9f2bb647a98a020000c6ca459a967b87d00238a05c6120008c6cb,
0x281ee7ca413d296a5dfd17d7828000a96a4709c15188b93f187c9667f5f9a80b8001635d1f2905fd,
0x256b5827990339d26905a6c725303fce9001c21b24d398007b9f2a5a9a28886442563480058d74,
0x7d145b16c2298a6002b59a0534a0004c1468e6d562cf7002749a684059b29b20f7258551ad562cf2,
0x760eb3a13346906394a60018a21c8a8a8e8000a654d51228a6001d7674a621ce8514a6001498488a,
0x1765c9c63a4853d10b735ed3c8330de649b027960a2a7cf77064d944884a0158c5b214e0f634a6,
0x8ba096a0f200302114eb3a90a3a4002144389e299a0279603628a6ca7c0c94702221d83ad333a0e5,
0x29ae5368e595ad609e27990339d2693a69f0b24f3c95313983c484c8d04e001d83acea4190a628c5,
0xa9a964602086ca2961ce09627a2a740541a9b04e001667f6017e6419161887d1852a97a8028901ce,
0x2749a41639400b94463be2936842548a6000ad2065834886599fd7e6a020400139ee7cafc90647,
0x760eb3a90642ac8314c50008b519d45edc99b0e515172b94463bca68a4da760eb054e8a5133620a6,
0x7d4548e669a10e59b03689c425f9d7674ee5269182db1314001084552442002e511a2936afa3a000,
0x2748000201bf1663a400460a2a59ee599fd7e4619161887c28901cea7ca6946d5704c53a1765c9c6,
0x916180a027902277385429a519a684395c110a8f5f99d75cee82d49a45b1108007c880bb64491d46,
0x73a9f9902c93c333966c29ae5be8da3a0005d972719c97d5468e58b298003a2ec5d880599727f5f9,
0x73a769d01506a6c3a00031658108e87c880906ec09627b96fa36842001667f5f9916180a02790227,
0x82cb2001c02ca4a2c8007a84f1197ba7dc67242c93d468e58b3bc007b9f290647a99fd096270821b,
0x5d97229a4f945c6725f50b1468e69f66ade2cb1775d9d3ba0ba45496c44200045525a82c95575d9d,
0x7d6d58e4ea621854292b3b8b200042958e8599fd7e6458602809e4089dce990339d269a10e59b0ef,
0xa027901ce990339d269394b29b29f3bc2c93ca61080096256314c500269394469b1765c8a6719c9,
0x1f939a1f20400a629c399ee5984e001206fcabb29c72044e2e0e9460423acc53a1667f5f991618,
0x3784e002e8b8ee96f6e41f442755c29371913881599f291c20298ad960d2108004628a2a2580c0a6,
0x138006604eba1d910842002f0bc6f2bd04e599617b9f291dce86ea60804e001fd905f2bd55a56173,
0x1c0d97c7d000866ce3398c38935c7068180cdc150a75719d05f04ea558862d1b138004be0062ee0,
0x132cca55856210b280000c025936277044ca558862d1b2c8008e1c748052b502b07258b26b40c24d,
0xbb146b94da1018bae52f83c3a0e5b24c5a812d83760eb4190a62a09839ff200002814a2ca58ad42b,
0x270000e8394c44b60ceb4ad06428aa270af5e44b00258ad42b08415b62d4b3271c48525f080800cc,
0x6cacab3ed7149462744012ebb0f43c3e05f2715560d5235c4b001d83a9064298a271792be598b9ff,
0x964d89dc10544b6218b46c1a0028fb94da12dcdc4a303fe2171da59f04b0017c4be008e60f6f9c6,
0x719b28d81a0018862d8541c7d000866cc38138008c68a6cc4b0004e4628a6b41f1f41a98ca020030,
0xa5b18a6a4f089898941a729c28e24d12c1f0c2580aed8c497c139186b4a0b52cc8001898c7d4be0f,
0x8012f83dc66ca360ac006ec425a163711ee7ca4191247a99fd7d82086dce586e8b8ee96f5d9b9297,
0x801c683e366c842001cac51c28e24d450a80b5637ba9ca5e9607c997e6bd7d82086c2cb63125f295,
0x90a4514ad771c427513a509d09d4332f978138159f0ed694948865e79080002299e894138005f12f,
0x238b28369902409a4828000751cd4e8488843689e64054bea3e856a49c00166869ee6b697a5822,
0x270a071dc68ca00864aa05627138365c9f57b640a042a935c12bc009f1a55ca8f7d6407064d0a8aa,
0xa5cb2915ee59963198d2001f959a1a7b9ada5ad708a42148c5002299e8122e0006fdc7280b2001be,
0x29c1f5d2b510cd7001c67412f5f2327f1383d2fc17dca5d1e4c565f35c000902692024001c73161f,
0xbd2f5569585ccde3a000119c19369f0a8e6001eea5e967e42228a459d4d7500882150f46dc19369c,
0x9b0153b8004e13a39a29724159b0eb001427064da942a0e29f22540214438a538118ea002f0bc6f2,
0x7266c054168a4ea002393fde470f1598e6c0dcef000ee8e4ff791ea70f159a66c0dcee001c939a29,
0x215387d4548c8ea0017b3b8ee002393fded3bc00705c99366c0e015226683b8003a9c75eceea54ef,
0x7aa95058128c23471cea9b03626000751cd3fcee000ea5c8ef7064da942a0e240224ee711c798d40,
0x15138a55883ac003ac46622953ac004e94247cff62c988e5727f1e479c40866bb689136a6278a661,
0x5a29af095529132243ab48f20008b3310f865ac3c8005c8544e188a568d058ef000158a4163ad72,
0xb242d394005edc98e26c39433062640a6580b6d43acef3c98862d3843ccc6b2ab0a4003c938a543d,
0x332ab3947a6b0eb5c9677d58d29e58b70300963105eba3bc00b94e6688daae6bc0fc3c4cceb002cc,
0x8b3310faac545cae5399a236abc0f43c539333b054001f58ca36151b298c540018862c7d4e10f,
0x3ca8da30120a4000f5a939913688f2002272e07c3a800af2bb028e6002318ccea3300083e197f08b,
0x9f28fc18128d1c19342d96030150003b8987064da942a90248a7c29710ef15138a548b330b2a4cea,
0x8d103271c45da92132270d898002955ee322c85479da59f0168a6bc6a5a245c9800172a35f191c16,
0x71e630dceaa563215054001d4734483a800695a99ea6871ccc000892c2cb2c800281c6261d4741cd,
0x2a9ea8a4153bc005c9675d9c498c373aa327b5f5902812da4d704980013826233718b2528cc5d9c4,
0x271c45da920de749a44f13c008c6332c9c6260ef750f271292a10372600098cea0dcf20017b8c9c7,
0x711c72a87c2be8aa50168a5a95c9f5902470c64d7c5c14e84f000891f0b0992ce0907c001d474234,
0x7f1382600013c9883e1922e004e04f001d473621260008ca1922e004e05400054260a07184f5ee32,
0x9f015138004e188a79971f2332c9c6529673307c000a07197b59dc71f1a552a7a6a47c00254aae00,
0xb3425092642a8008c6332c9c65edc71397259c9c4e9077064d29c309604e0019065e3f270006944e,
0x622a57070011cec5104e0013a41dc193585a94e53ac7a2bc005c9672713a41dc1935850a8a792258,
0x989a989c0d09658ae4611f0008a4159f1c79a66c0dc7c000981f04e281c65edc72aae5694da9f0af,
0x2c9c49b2690dc290025f978372c80089caf7125f974362bc009b0362ca682bc006947c1180c02903,
0x90a4506e4f0a5be13d8b139d4741cd8c2344ead8719882aaa5a929e1f25279ce603c0d2bc4c40c46,
0x1d800744129f04f001f61da401380059963805f98621f431ce3a2e8b8dbd76481b92974719b29066,
0x96030a8c1f082bd1f0005a26c29037a59bd57dce1ce1b1390c9a44f8d2d81bc5896030a8c1f082bd,
0xc30b30011f3f10fc3a4d2ce5829ca70015e5bdda2bc0077dda9c8aa00248a9c31204008d2d81bc58,
0x3c800ba2e9766ea068295d2ecbbeedbb8ef001c971a383ac00378e1574e20014940916388cc0000d,
0x6c1ae45507001b46b9194180019c6d4851d2b102000f700df83dc008722032cf7001f919a1f4706c,
0x1eb411aab77114bc0093a116712b001d1749434a000ba1bd765c16f12946c007dc5c9410a001b4,
0x20ebc5388f621138e5a97520f20c003f6fa6fed63f4000f43c5383d00229af1aac04fdbe9bfb5930,
0x12b94c96000f57ae2920cfdc69f0c5aa54c03d23c006a844c5b1ab59be6fd2353c966f1e4a943d,
0x22126001aa1121d626a46f11b945f0b59be6fd234ac007091b46c00411eb8a6bc3f43b0e839534fd,
0xec00a931362500875c294701aec401043f5452f001bcc152f46f11945269861d6fd8c252d6530fc,
0x545230012d68d2d001aa112d66f9bf48d006f1d5a971662523000f9755c29448f23c000ec3a0e54d,
0x9448f001237091b401bfc4ed6111230025148e297ad26c0b13a958921a1db5b049852daec401043f,
0x1e83f6bb48c3b46c0093e51c611b10400100410fd510fc0023de83f5230eebc7af024ad2f46df0,
0x540fb488300011baaebb96e6368db6008f1043f46cf93d5d5709eb8a4833f43da95bc4892424841,
0x8971263183128fd5448f220945291b0018a21e35331e93f40054534220844f88f002fab59bfc1262,
0x985eb431a346ed66ff0446c0046f046041286dcec4a2560d8c128fd4fd342111b001bf604127461b,
0x9064540df10a027962eda7d955e82228e975445621cfb15800b59bfc12619881503ed24880020e29,
0x71a338e2980d84a0018a21cfb8d5cc7a62a3ec00c118104a1b8971260c4a53c94695386208583c8b,
0xa943f0f6bb0ed1b48844226278a6614211c7ada375702159bfc518104a1bc49835ec4a3ed1e23c5d,
0x23456224448a5ebc0aa4620853b5ea54c934493e209beb5456002fa54a29215eba93021580093651,
0x20a29af09179c9244ced6144a001ebc0aa40f6bbc1c3f86e4f0b296a7c1b90828208006ff0417400,
0x61e0e208004f08862d4a8d9ea158008a6bc0ec834884411000129c270700471554ea621585db583b,
0xfebb68c8224ccc21c844688d9358104a1b895ce208003f51e439a11589454d4a7a488216164cdd3,
0x129e8111ebc0aa46243faec3b48886be9189845d2083b003070fe1b93c2ca5a9f06e420a03f002d5,
0x93250fd158560014a4e0851280033137210440002c86c2f07a400fc00baaeb796e5b98da36d80,
0x302432a41104a1585d20887548882153511000545342208454882001932927a5a1c78c0c57445d,
0x2d2315a1b311400be8443a5f6901d570a4da6cb7a94450288c5a03d20abb422ac6b487395160e444,
0x961b32a16812800110894211c755c2936aca709f266bd116580b4a85a1c46b5b3b52630604400030,
0x60882002330e263935c70cdc270670c02715093a694376222197e10790560011c755c2936ac0e045,
0x2329b20800c0aa4a6c566ce1a755ce86e240582013e30a71c77067c5093a555a52518854e1032dfc,
0x7d820a28300ae58208009029baf43186ce605cb3b525f03c82000824204a1280064ca45a1c4209f6,
0x936aca969c0e03d264825a3192a258c0ab40c29b0821b29ae748ad203483001c4729ad396e71f482,
0x584f218000c234095ce86c1613c840028a9d8319202509400755c286a9c26482208004211c755c2,
0xc013a556716208771cd2746300f40050a7c250ed54dfc32d8221c00208849602db62d46b61a73a1b,
0x12c2b0c2580ac001104a20d9329168710521590c0f43d001f62329b15800c0aa40f45621a4d709c1,
0x86c1613c3c001d570b1472a4d8e21aa95ad3947d0ae310e2630c2580ccd70ac002083c5386392031,
0x471d570a4d0c0250ac007102b470520f044935c1c013aa3c9c0ac002102d96044002d8b51ad869ce,
0x8d04412863920311a61b52b126c88b0ac004e1353e0b69009d12800621924d4440002b5a0a428a58,
0x63186471d570a4dab0e5116586b4a85a04a0002b63186471d570a4dab2a5395ad5a17628a580c231,
0xf21a0b65873a1b0c2340584f11400755c286a9c116582649f0b4a8af568711ad6ced498c1806000,
0x5a085af5c47283814c9ea042b0010c0ac4a1164d709c1c013aa3c9c0ac000611c290895a038149b3,
0x22e3d6c844000200c6400f4000f4efbb178bb45f0ace97d856901c2935081a6a5a731940cf411099,
0x1f535395936b61a114005a0a4c650828a580c2318d3125f17b111384d60062e0f8f5b211000621fc,
0x95b3094004210c15853002310e2630c2580ccd70e00064c5614818a2a1a0c2586b42db504a0018b,
0x3c0003eb41440f0027ca3da515800b5ed4718588cab47f00f5e27c6940f0021a6b6d40b6580c231,
0xb45f001d1509be742d603d8b65c983bee5369a59f047c01443b00f0008b1580703c2d086d4ad851,
0x755ce7461b3a51c0c43d920a4a7168704524e91f03d97740893bc982e1a502e7c208008d2d80c258,
0x3002d4d4f442eb428c3a3bc180018b2082570aa5a71880f61b11444114003a51c291680945209400,
0x2c0f0021a095c2062a5a703d2661bc48445f1c46b7147284a8e0e50e042a55f6af41f05e76a52d4,
0xa969c6b43d86c4403c0011418755ce7461b3a51c0c43d920a4a7168704524e94203dd02248b2e056,
0x6cc8052a7e132278a5cd86c5d058ed9c5e40da5f060005f2327f0180005f03d8c6191c395d570aac,
0xe8394b8380018a3b08a0ad49555828a5a8700f70e0000701f082bd09400061d08d2752f8335e263,
0xbb2e53680c7417cb71fc030008d2752f83398db30e01503229030009c67c244e60e144238cc236d6,
0xa3cef058639228d1a4180018b62252a69a5642ecbb418000c5869c7509be7181862d88a929a642ed,
0x89c4c529172249bb5aba0e821ad0210001605629110007f0180600071dd18c042001422fa70060ed,
0x8a4ec6a40b5123db584079c07aec0b002308d2d871858112719f0563b454885e42ca5f2503798c36,
0xe8394b98a3b08a0ad55609378a516701fb6a00300c0011f00510ec08400085d022c5605847c0044,
0x935c2704e94713a64ca45a1c41480c73a1b109426f8185e2e53680b62d88a90219f0382448939ad6,
0x5a07666c0b0000100a0883614be2e8b8ee9766e4105bd0ec1a0a5eea5e967e42290a450fe4f14c0f,
0x6b4e5b300d8621b08820a8c0d002338e0360840071c42031617e4180018e64eb703c008cca003000,
0x3903b00160589713843a001f37f95a0e000750eb5782b0013a3e1df0a40066d9303e420a2407daa8,
0xa419911c001447aad8450021886c22048208d2a3394309605108eb6104005895a374400013b474fa,
0xed397e853691065807075a2d0f1eb0f00001250758530003d1b6a60edf213000575643704a0016a,
0x47509080a9a8c5400193148598904c0f0603d8fa3343c00081a8c2090247af46a7c81f8c4f643708,
0x48096046300054192450a022902a30805d0023f205f2292ae15000152429143c0f0000a02219e40,
0x11e02350c28c234c40d58ee870dc3698c470006379447a381611c0018cb28b4448d1d218c0005a62,
0x986626ac448d1193504700160c2e336b906b66021a40011c5f4a0d48b4160484f989e511c001cea8,
0x524f20c00058448d22d4a082002f2691a779519985ab2000025a237e87a002261a447bc9a469de5,
0x7527262d8843ca7ac99f5d1a218c00725da508870015b5796c37c86001c66f9e25b0840022daf80a,
0x944ff7527262d8843ca7ac967688800008018de5bd2f62088374a30605b09b48421c866f30e944ff,
0x8867aa6b0a586d50c4766d93bdea81e8691c863808d48c3108ed81201c66f8860f00021c866f30e,
0x7e61f0de6498c360f4005856e75442401207b9c473a1886c3c174310f42d90248bf6a67d864915f2,
0xc45f9001e33c14af84700077366409205c56a022583d6659c4743d0023a350c28c1c76c1008edc4,
0x55e1d66083001b0be6308add2208007c9fd90469002341126d0de639aa800d86e73eba8ac1f16ea3,
0x4052120ca5204830022b831b4224008ce6371c3787d007e484001cf7721850df971e333e5041a5b3,
0x7445fb606f0950ca8c697bd691bc0020e0c22633209c7405214012050ce420c0020dc874a3020c00,
0x8c234721014863a73e18294747e85fb615a095efa8c6f0022b830898c4821d658405218e94329474,
0x3816e19dfa91618191ce4ed0485483001de5b9288c1c84063a73e187e8740020120d5f570e01bd28,
0x209018e9fa861ce3e504854830006f565611d20c209014863a2948120d5c10900481433906f0004e,
0x55ce88a2031a0005a94371d5f1a1ce7e6181a0000450413627ad4681a00056561374745b96a8304e,
0x404821a0003e5047f4699064555c2819a482b5989622c8888a0022b830898c6332085b8e86881606,
0x796f38a22d05a6204a3071d20c6c669153b1908200280a0c371bc001bd5820e011a08a7e61873e23,
0x9967e2508d0002939d885de216948c000de208694713b19a451908a0004969dab98483000e85a6f5,
0xa40e579443b3809022a8ae1a3024007188721c00219bc2370e3f2512204329d6710c00231c19447d,
0xa8c230260638e570240011e62048098c08771c09001e5bd290bd993af8060524f11c000484763851,
0x8308120e288b4169b4840dc3689e641948a55ef71a5ee4703b432971c8ae19258916990a06790020,
0x44f9411007f469915570a248199982b658875aa9ee275b5e1194007e61887dce57dc41bdcf1ba2b,
0x73c6e57e2b830812091c0ece450dc7086276ae2819c6491409001fd1a41a9155719c828a20320800,
0xad408a61c1c388c020000de630daba144e523443202ceae00802000804657e4098621f405218e9ce,
0x80722b8ac9610ca8e990b40879447a42f766c4300267989fa04b068c25717c871881421abe6f09a,
0xaf81404e29188008ae1380851000642fe48204289086064c6fa2047002419142819c2290248a59f6,
0x10c2237696a8c2d021e5196577e86f9c58e64ec40200038db71beb019400808d41723495c70b601e,
0x7969003c0518c0d034007070e0a5e2621569c9dd10c008a067144ae960620260c8b561059ce8626d,
0x887a19e96a8dbc17c1e1cef710e51a61259a81403662188803fc417507d9c80d001be2358118800,
0x860c208a96a8dbc17c4335698496630da27a1c1303c806f981014b2988620200002561739de8616e,
0x1ba64a00370ce3803400021c710a30584d4024080000874a308d0449b4872180d0f45c5855a739de,
0x5b8441ea6269c410022b831a76ae61078000343b1c8aca6408020001e0d975aa38a22b08a1887cca,
0x22f279443365d60785f000410f4d4172345855a111ce8607a989a710c000256173a18079d277a34,
0x73c8000262984151c000808c28ee6421036194007585007a6269e0a14e0218c0057d5cc2462001c4,
0x8d2231c1a710400200431de4010c0086dce586017e61f1955abd469bd91cbdd9b8944b1c1a782a23,
0x58463001018ea0350dc710a38585f98621f73c210de27979ec8ae0c6ac430006310c1e1061b749cf,
0x98a5f18cd986dce585f92121f0d8cd89e0a8bdab104008ae0c362318d1ab89e290da1f04a1b7e5ce,
0x18dfd7a2b81dc004313938c63002ff3661b426467399669161ad1f987d8f3355a10c001044375850,
0x1ce586017e48487c361de271dc00926176663f920389142820000691abad10563c6e56aa72f599,
0x7e559585ee10920166296ad05182a3082c60641f8c41f000127ae34b60d80bc5991105bf5f218c59,
0x1b961a9df987c2a07c008621b18081164001e1d61426297c43201a744596341a4ad18f568778621b,
0x9902a306a74146e10400bcaf3794416701f4851d666ff8fe48644289155a0e09669e616ad05165ce,
0x1061886c597e43141559584c1be5f275462470547105210993b8688a1c376ce630e000739617e61f,
0x585ee3756a13854645f2434f618c7700247a98201500067121475998fe486442890a45568382fc96,
0x7223021c0073c57151914750d9259433e4218cce6b81ab62d4794359781205a62208008621b7e559,
0x339ae0a2481a41ab51570d59898e256d03489db66a94b0d0003d9054059190644be594939fe92dd2,
0x64641911fd6510c4843593a4b7f834002f96c2308cd19344e3acd4b6cc350011d43649650cf90863,
0xbe4291558c35fe6652195459be5050d00057d610e83500038575581ddce57d617120121dcf20834,
0x76d5020800751c15783a001423fddf0e0000d16058835755ce8621b7e5597b8547c91c0eefd64428,
0xae858431f6afc820e8290e1d0578882a88b1582f0018b642e07f165aada52200022c5621c00719da,
0x7f8c189d99955ab206f96d2318cca4446e20555c6b9d1710526da63b5033a1e886a89b0dcbd9f04f,
0x941c8c6bdad0190140797c1c001915619916456000f6416fd644280c42f90a459364f5605dc3593,
0x7c91c0bdfa1e6501590d18dae7d8d613a40570280c64293452b501c5616a3701c0006065aa3a5ac9,
0x69e891557bd5e519af3b04bd1fe38ada5f71c07935201b0250016058835755ce8621b7e5597b854,
0x1a5573796917857a8c2f0015d5605e1dc57a99ce6455f5850d925c4805f987dae3418f18ecc7f469,
0x756a3470630805e900d61382890ad857193745c414ad46b81fafdeb058129f031001ce1b96180463,
0x568fd994342f8621b7e454565ee0bc000c4566646ea9c560010d3402f8621b7e460565617b9f2,
0x569918fe446670d575b493a4b0bc000959c1e0800bd5a178407e6181b857a8c25001595856e10040,
0x29052b50456b407016ae97dca060003cce26deae1dc0055d69388580015d561b464641939fe15800,
0x755d147052176d46cdad45018001cec4841584af098bf805f97f61f430587ba97c39be062cd1dd3d,
0x8c6340bc5667078201999363f921b4a9d910a242914620fdfe71257341960621886df9565617b9f2
]

private def ch_0_1 : List Nat := [
0xc29fa861cf094006c2c74a9d6716c00940056561754f97ca477d9048541c00034071d6094f6414d8,
0x6aa278a510ad5e12ada657f09985d5c0dba8c2345a527646f5436f36582558ac19ac180002593a49,
0x66258875b58b1aa89d10189e10940006011072013d5047f4697a241915570a066920ad66258875b5,
0x3a2f5796f38a26f73c340006906af5796f38a26f73c26000113d5047f4697a241915570a066920ad,
0x97d011401e001cf8ae0c8a2f2bcdab12627bda5d0d88997d5d1b81fbdcbc1b090a8eb62643f00157,
0x56840804257e61887dce57dc40990c0d1ee0fd058781e759011bef9078008a2f26ae277965d0d81e,
0x2919b1cd0c13c7c104008621f7395f7103f758d832a3199089a00330de380fc004046fbe43f00162,
0xbd041bdef6035011bc479167119c2264ebea58060524f034003623413d9390828036400800d0004e,
0x574627104207c4791428902487d820430080340003468226313600d0015d189c41081f8b667059e5,
0x20008e83b11e450a2407d82043008020003d9058783f7e559585ee755ce86c547c91c035d640474,
0x82400c428914640c400755ce10a1886c1f165207e5fa180547c8087587814c31a8c649142090028,
0x6f30e3e0196211c121ca06400434630fc001907291699acc676204b1219363819b12ba2f41900054,
0x7198821845000ff3f0c878e6e864976e5540c4001e0d832a4d8c634a8ea7c485e0c4641c8afa65c1,
0x719beb38477064d944e51f632125033d08511c007a9f580165124003e04862047001d43b9cd3e0ea,
0xc38fc9365178ce51b07d0c6270549512d8ead9a3015749b86b0c40032031865e56e57f550970c400,
0x9b9da1ad7411400728bc8e23b7fa069142819e40921211c8ae20cacace998b66d6b4452bdbc11cff,
0x3c1da280f003159ba616cae525e32368f479c85ae2ce688390f92c0e4000549512d8ead9a301665,
0xace9919c661ed0208c2d6b6d4b300f0ddc99fa321240f0023b9b5f311627ad4c830e190e406016be,
0x190722ba459fab3a65020de386b447074003fcee3f0afb8ee4c3a4d9442a90248190722ba4191658,
0x922a70a82b000641ca45acc671edad486d739dc65de329f9ea08c00750eb0ae320ea4d0aa4092049,
0x740f000160266d72809000f81222139dca210370da2751c0947023c4a3071a7e5dcc66a68508c00,
0x2431acd1c6b47bb5c1d03c23218af718ee02000620297064d944e51f423001bc734af0740003c23,
0x226313600f0015d189c402161805f91a61887d0ca5dcf1ba2b8303f0642b190729169919d2120e2d,
0x57d61712017e4698603f73e2b830898cef998d218e8337fa45990c402000755ce86c680640075a2b,
0x46075961b5020000fc64906457cc668ed1c7281d0005e1e2a30640098f150de5f03c007b80803c19,
0x565573a2017e61887de5739cf57e2b71058bd457bce2d03c895746e0ac190241d7f5e8662256cc4b,
0xad6fb1da710240002452909f690028024004063a7e80d0030bbe6338ad06772d752cb90240003408,
0x1058ddfa08c008ce38225cb074001e80dc2ef98ce2b41506781fab5e3e110095704e66d4b2c05a,
0xa12712c05a136b50b4000ae1e6d2311126c7947004a299e1ab0b4007e879941b48c44497e6c7942b,
0x82a31b44a5d4370007f72e6004a298b5ab0c4005704e2919b1cd0c1f1d10b47f72e88226310cc44,
0x1483a0e02974170220aa21c290019b64e425a82808a401b420a8c39000121044f981939082808a40,
0xa219b64e425a8280886790248444202ba582a6a30e000328399f287a38d593df6900280aa429164d,
0xa219b64e425a8280886790248445f608063a8cae960a90a4003da898783197de5bc8378b5dc20829,
0x470090770b08c2d710420a5b49421e7e8080023198c440cc387ea3c9403197de5bc8378b5dc20829,
0x6ac090000100a0883614be003bc2f10601e0201c8042502000021600d5d573a1886df9565ee151f2,
0x8a5ca7b23b074006d2f903d018e9e673e2803c0082a2373c18001d682a28bc8507965f03c3689e2f,
0x9be8374a34795ca16c7534e58bd03d472b5acef6055adbdd9b19a42a40523c4f0816df03c006ac1f,
0x73cc98bc1d0015d0563b7de4091cb17cd1d054007288407c368a28673c150000f5741d8a1cf3e901,
0x721d28c00f000257e61887c260d1ce4315f710090600f054dc074218be8673c09001c76c10150543,
0x646ffbfa41912476c2308ce647f70d7dc5c3442443257acdb76b98f5aad7b4c6105eba0540073cfe,
0x6b8e3b5d6a0300c001fd1a41a7a241bd591bcec1060001ed9b9162512c0c0c24d6fb0e030003e8fe,
0x63cce38ecc5a9433ca4d728bcad80501e5f030008c238c49ca2bd1c0ed91bfe4491c54c35f795e5c,
0x90645bd5910a240bccfab045c86dcf054007e6187380f05457a5c184300c71db04851567194909ae,
0x90828901f71549698db4078006442f91e631541d001cf3e901bfdd28c15d7201a000113d5fd1a5e8,
0x55f98621f7395f7101a07c0c576ff6711d030000780c03000259f79002890a4cc341f0001d47594,
0x795a3896aaacd939082809e489902eb2acd0cc0797a6202810b0c0a001573a1a3895a066d3605400,
0x3d5fd7a2c1040007e4187390c055eea5c190b24fb63122bf0e6f80a4d9a06de2502800292f7bdb0f,
0x3701e0007810d969365802ab40280057462bfd9c1e24d9190963d9634258ad1a4041c40281900011,
0x2464258f3400a0781f056b4ad861028007b8dc4d8a466ea38944b0aa40360307de5c07c0055d6a,
0x671949081e0a0663ca409351c7dc55728bc8e24e98db041db4454fe63cd015eb6b32970140797c0a,
0xb51c407663bf8fe05e64c42ba09061b4c090000a044f504069bcef5028007e41873a1f4315f7100a,
0x240c365d617a1b0640a646ff9064491ea67f70d7dc5506c573d50c95e4e7e5ce7b98f341ae57d57,
0x1fa13471b426a3198c447115c66e71a104d2c2b502800004028220d852f800ef0bc4085895a10201,
0x5815d18a3b1aa40711ca1721b739617e61f1940c000cd87df9565617b9d573a1b3645458250645f2,
0x3d4257f6416440a0000a2580c646ff9115dc3521be4c2bfa647e559585ee73a1b1500a002138eaf9,
0x23198c447115c66e71a12fb168b0ad4150020156561071f6901ce86c6a1395d5701e040000281c,
0x902b4b2420a60070619366e425702271296a8c050c23497a6204807002249c5a3060009625c65817,
0x9698f6b81701c19570a466c731f0b0891d16de88504c205c00078dc1099b2c288504c2064001a996,
0x60006443b335cb8e015891b06d0fe454ba63eb6061a305a69058000283b334d9582501f8156d051,
0xbca9005800570a466c731f1d1058183340d1d2f9309b08f82189c44a1c0bbec0b00015a21b430a37,
0x3704298ca466c731f1b4059910eccd72e38891b06cd410640006237334c26c0d4086278fa87112fb,
0x6c2301101666ef7bdb0f7965e9881202c006459c0ed093358f6b9969600706c005764e1f80b7101e,
0x195ca03000565617b9d573a1886c547c91c430170646a9010a171601f80b710dc10a636d01b8de3e,
0x296a8c053940b0000b7e61887dce3355f0d4967100c0680a474c765242028000323a74a306c23b,
0xb6817705be4a546c39c3a7e920318bb400a0016b5f5db05c0070529519c3a49856219a42d671180c,
0x960cd87d96875b5a60225764e6aa278a5101f9ae699e19fe6157c32755bac0c718c00ea65b0759cb,
0xbc2f10200980810028bb0441c3d504095fd1a5e89064555ef56442831e4092066bcd1d424a12b598,
0x1d00e00250060cd034c2be5b08ce38b6e3e1d84403800070f9378695a40c0000100a0883614be003,
0x2ff6703b424a9365cb962380acb0721410400003aff6703b424a972e588e0b5720fe03800038d9,
0xa21966de586d0c22c141030000440484c0dbe4040000e1e5e098c10044966d016038003345306011,
0x573097547e031ce8621b7e420565ee7d8547c91c430a466c73a8c7c7440e012ff6704c4261789015,
0x58624109ce86db3a20d9450c2941b76d14103800004028220d85003bc2f1020098080a5606a9015f,
0x259b41440f01000565617d84273a1886d20044042580d771b46c23005804002ff67109474cd87df9,
0x140002c056b43c0140097a620480e0021887dce33435259b41440f03400038047e61887dce33435,
0xa8d8e014536d0518ddcb8e1b00140025a3a6d1b08c051351dc8f8440c25803805adc0693c1305229,
0x109ce86d20150d97ca50431ae6380701000035f9565617b9f6109ce86d200805464e427c82243296,
0x86d2008054365f24303bbfc649145f8e8050007e98c04016ff6710947596960cd87df9565617b9f6,
0x163a8edb001000bfd9c474050000458005161f91a61f470cd0eeff8e86501000565617b9f6109ce,
0x1a4f500400004028220d852f800ef0bc40802602029581aa409200c71004755ca8e1617e61f33496,
0x100a088361400ef0bc4090280c0101c80458
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 734 86 0x4000000000017e800000000002fb000000000000b6000000000000000000000000000000001000140001000500000000000000400000001011000000000004860808506442b00000000000000000000000000000000000018000000800018000800000000001000000808000080800023080018004148000000000000000000000000000000000000000800048c0000008000800000000000000000c00000000000008000000800800000000024c00008410834e28840208200000000008080000a280082100000201100281003b810131300001100100190012bb103818c00040380000002402720000000002800028c310000000000040480000438a2c28000000001510014de4c0000000262258420000000040400f766204c409028e04cc0008082283ff7ffbdb808628a382ffbfbb9d9c300a0808fcefef0000a00003eeceae7771110198208000248628a3883882066cceecc4c88c888d6dd15c34555840964834d441047ffffffff7ff000000000000000000000000000200000000000000000000000020008000200020000000000000000000000000420800820000c00000100e08a0c2082000389448c8888bebc8aac2800040000016f850cefe4a634080420260032240211770711118a4400488c8c0cc8ea4c8aca98c400490a2400408370100913771371f8b8ffffc6f03ffebe7
      ((Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x7c7b6000408bede50629ed4001688eacc8e002c39be68ed0008ba44615bf8efb3001a76a9c0467b2,
0x5869f7c7b7001a4679b8449b800238a4a2d691b98b3b3ed20d50d62a8262a0e68a3a1123bb5a9386,
0x6e62cecfb8836c39a2bb79a65acbb300143589e8acce90b27dae6344e9eda922f505606151cee000,
0x6fda6913b6ed20d50d62a8262a0c8e9a28e847b5a93867c7b3003b8836c39a2bb79a65acbb6003b6,
0xae6ae7b7b8002928354358aa098a7d9a0ffd88fe53a5d996b2ed4006afb28f3b78e2928b7b393246,
0x6f2497c24759e9e9de6a6f000ed638b15a76aa0c85243a5da6842118ed41926339f53a59d4598879,
0xa91f1577867b6b916ab30b1bc0014158185473b9002c569daa8321490e97699a3842118ed1450560,
0xe19edae45aacc2c61400b15a783243a49a68e63b91d85ee000ee1bc8e246a49a68b60d50d62ee62f,
0xee8008e248a49cf8b6446e7ba0024c6f185ed26d6f000ee23891a9269a2d8ba44589858bea47c55d,
0x835b950d628b3b98bea47c55d7b5e5abfbb002c56fa13445cfeec00ed26ded000ee9a76fa4591dcf,
0xe31e9b4c35eec00eddbceebb4eee8bed638b15a7832978468e9de686f000eaface8baeeee38a4a2d,
0x69e30a722deefbc6f9a690dbc0023b8dd418ce80ee60d8b9039bfbc0014358bb9ee400a62a67c551,
0x69daaeee3090e9c699a38dd1450560ee5a08ce807c20d8b903a7ac3aee59976b8c8024ef4006f23c,
0x8ed1450560ee5a08ce4931a807c1035153aa7879ac2b97b659af824aa611c77520dd14003b78f24f,
0x1f17b55def80058bb97a2b38bc2cae6a47c5ed577b8002c569daaee24383292a5e9c699a384230,
0xad9e857ac099585003bd931148f23891a92615a68b7b6ee20db0fbf0b2b3b01e845000ac2be983bf,
0xef4008f1a76fa30a723b8b60deefb98dfba002c3617b6003baede3c69dbe9164773e46003bf0b2b3,
0x6a9be8520ca4a978edcf8de1084541583b98ce8040d8f5195a1e6b982d1ad4bbed8554aa4e021da3,
0xc505d89bc0027dc4e34879696e400e87b36f11491bb6eebb7ef638a4a2d835b9ee22c45000b15a7,
0xb4ed60c505d8a460013a5757b477b30025a981bcb06266e426c4b1d87824a01698d24600037b4f52,
0xb707780ea2b25f1ee8000dc31b4fb8000ff41680a3908420007a2b3ad42cac2b979a46ecccde0837,
0xa622d8354358a46ed68ba83ab94baceb9136f508d8bbaa39569825818a01cfe460021119a08a273b,
0xaa7540dec188a26505606711cee800a3a779a260ac2b8a2c79977ab5153b80e2a94ad7cfc008e292,
0x4e94663cc796879c4b5287837b0626671795051fee8007a2b3ad42c1d6b0ae65d57660ef8cd4ef52,
0x7f00a50560ab61e28a64c4954c04b8858ee6be7ed31112e000ee95e5898a79aafacab87c46f982a9,
0x1d6b97995d6213b3351cd5141888b80015e5898a79aafacab57c4750a6891bea94e9790d6c431d1f,
0x9f56c4b3c016d9b74129180091ac569daa8520ca5e108473feeb91b5b90b5626670b87a2b3ad42c,
0x8d67da01e8ace0b788260b075ac2b9d855d093be0f43ea24cdaa754d741588bb989ac1e47140c65a,
0x62247911fdbb5fd0023b89a2fb1eed769de75948ee800b15a76aa1483292a5e398421150d6255a2b,
0xac2b9799bd09068efbb31d54ea906f3348182f157f65ae476589a22ee5fd0031dc4bb887b56ee99c,
0x91c00ac2b909320977b31bc81c57bd002468e248a4a988b60d50d628ae359f6807a2b3ad4e90982c,
0xd8bbd093be41716a915687a0beeb56ed4006724792a44bb5694e46a76bbd0e036c776207c2309346,
0xb03dac3021a0f263cb80023892292a63b58b60d6f54358aa08ae359f68096a4789ac1ee038ac2b9,
0x2c1c507c7f400edcb87f7b5b15a76aa1483292a5e398421150d62a81568d67da020b98b6116ab3,
0xa245481eeaeb412ebb0a797c1002b0ae4241a320c765d09ab65dc6ff000060a10b783cc0b053e7b5,
0xcb400a8f7777aa3002ed4e5de79377cb664809afcb40082c62d7862000241a320c765d1a9774f8f9,
0xbaadaddeed4e5de79264ca9af80b2d0024a945d1ddc00c746a4f8f9a2454056eab6b2d9464a985c8,
0xa4ede19905b103c247051f2c189bb98b3c00b2b3ad85af06b8d1aa3cb41fd7a0a554f9a245481c15,
0xa032d7a2b30b07509ab0544247f626ee622e3a5ac74cab4c3736a9360a11cb400a83bc96a62ed611,
0x9824c77c200211a4d05ddfbcd78fe9f68009824c77c2000de0fadeef00032837b4f770022b8d67d,
0xe3a22ee626b04cadded3a4cda84582f0c0096a6053bc260b52842930dcd0ef0355df5e3f2833fa80,
0x182a3a68982b0ed6910b079ada2a3bd37f14008421160bc4001e8aceb50b075ac2b97995182bc2,
0x2629967d538fe82f5ef2000a273b1dfc7002b0ae3460b2b39745a53862188009a28b96208a33c6,
0xf0ea0f1293423c519bc618bc9a2c8ef22b2ada5d0b075ae54e547c282cb800252822d8f1e2a4fbc9,
0x2b2adb15974f6a24085381581f4182ef3d5805cb4002e23cb15a76aa148c29c8b60deed4358b2d,
0x6870019607d0fab78b0c6e400846a2d561ccb6651bd4e6860b19756cec1582207bcf0c015e2cf32d,
0x6e63489ac14e82eee037ae6d3207627b42721674a9040cb556d4a0b8af83b7af885c3fa26df054f2,
0x6e6a0dc5e8aceb58882c3e2b979bb9ef94e89ac19d20be47b8d7a17217832e00096a629a27da0f13,
0x846978b60d58aa0ee5e8ace260b2b9e47be9d2a2871b9000b86afb28f3b78e292a622d835435888e,
0x84243919b3516a9e42d63c82b0dc35a26c4b7f80135de987014bc008521a69f7fe0a38a6037dfc00,
0x6afb2dfc007a2b3ad42cae5e6ef93bece743377fe4626ee5415820da4a979251c8e17a69daa7012f,
0x3b7931b9dfd2f5796279aafaca0da4bbe8e2746aa1a1bf914ea26925414bc00a8277836928e638,
0xe0800f0de8ace359f6800b075ac02609151c77776e4004be3c93ec569e148c29c8b60de3bb98892f,
0xf03c1ae2da0b2b3ad85aa8fc392a61945c8f04004e6ed9925c779afcaa02f0c00f16358ae7ded662,
0xf068bf188e18bc8acab69742c1d6b953951f0a0b188008d62b9f680b7a620f091bab0504a8c1f015,
0xae5ed2072d6e4008f24fb15a76aa1490e30a71c08b60deefc4a4d4358bb996a376e78219905b13c9,
0xcb40084693a5e2d835a750d62ee63896a26b07b80ded3d8885416c9575ab98a689f683c4e340b827,
0xae712ef5ed87aa4eeb2d0008e98a689f683e1b83a3a34101e98aedebe03fa26df054f2c0207eaf0c,
0x6af1223a62a0f8309f3c80005b82e00027dee82687b12ee800cb5ab6f4ff420649f680ace2b09838,
0x6ac2cac248981bc6f000cb5e878ab30b2b0ae6607b752a922bb827da03ba98bbd6f6e0002343fc30,
0x1d43dac2b9576607b58faa4f20df02d4a466f00069e38a63b80ded3d8b562155db8217e0c8e16ab3,
0xd48f20ac37b06df898265071287a4600274b25f1b80006f21483292a5f618e2102385aacdaa7002c,
0xae260cb400969bc8e73f7a246acea90b2b9efa46003b955a26b060b6f1bc001e891ab30b2b09818f,
0x69e351be104eaa963e491e541d4a26b0437188006f20d86a92a5e3869daa70246841bc0013b51a5d,
0xa38b8000b84bc62ede4c6e6e0cb65a6f15e58a5dabeb2ae20d86a92a5f20efa6598238092806adbd,
0x82a4600287c083f6f0003c8edad98f0b2b0981b9003b6ed12f0025dacab8c826598024a01ab8d7b6,
0x6cf240020ca4a97a72388e6106e5bc7a2b30b026ac2b9093be3346fc76a9d5324ee222ee7bad5b6e,
0x206b6c5aa487840c9289b783f91800ee647932470023b89a2feeac7bb75b779da88950cd53d32606,
0x2359f68098a469164869e46001bd919a78e292a622e91e26b0725cafb80dc38b4eb0ae424ef86f,
0xa0e38a4a348b725ef881a9324ce040686f822867ac246002b9cc82ec9400a9040b7af80fcf2b7f24,
0x8c29c7022d8ba359f68060b82842937a2b3b782c1d491547c0ddcb8003b7b83b3919abeca629a27d,
0x7ca1f347a1e2acc6f1d42652712828cad4f3a01407b6a460032d96a2b2e15e91a3cb15a76aa45,
0x3321bd77535379820a1ab46d7b1d07f32002b0ae660093207f65d53a46f031d3f026ace877a246,
0x8f2c569daa91630a71c08b94358a5a8ae359f68098a460b0790e036aceb6168bfcca5dae32009246,
0x8405d6a9c08e54358a359f68038a62d860a56479ac2b998024c825decd4e1bc57cd03f0ef43cc800,
0x6ae4891c009f6838d324efaafc965dc9000989ab41635a036291fb8b062691c009160ca4a97a7238,
0x9a27da0e358d13acd325ef881a9338102f819c8aac2470025d996b2cd0006adbd923240032498a47,
0x45062b0d2f2e246edee091e5a4ed43cd22ea49ab8e4620033269e38a4a988b94358a2b91da1c9262,
0x8f631a73b28b634a913aefaafae5e50b2b6684ed1e6df514ef450006ae3deffb40b2b3b01e82e000,
0x4e2629f68324e9c8b5a7a9234efaafae53a7942cad9a13b479b7d453be46000b89a3344e2bb98a7d,
0xa4a988350a55900d883591c2c1e436ace80190218d33b5160704fabd3325002b0d4a6091c009a334,
0x2c1e6b3ad98f56660ae20a977611681a52b4678a8ba47ab1583feb203ebadb164ed5773500238,
0x69e1483297a721184335ac2b991e60ef98f51aa93ca5a0df1dce283b7c3fc94001a826ad93a1bf38,
0x19000ac2b991e60340353528ed7974ef2b37a325003b7b8114919ab8f469c95aa685bd44d1400325,
0x96b20977250b079aceb61917e35355ed289a334a3be585df4a00207eaf4c04c0ab13b40005a1935e,
0xc10ad7982c948e3e6890b2b35fa07167abebbad450006acb88f4698520df1293429825593f82d00,
0x23b25001148f2c569daa8c29c8b74a9a334ec919539388f4694025a98a7da0ebb1f20d82f1df1293,
0xad50082cf879b5e4e0ff3a67dd28008f2c569e308529c8b60df12934298255ad64020b0d4d4d797e,
0xa623869e10aa78b7c7be7a6af5773a79600807aeeb7bd0008ed2b4a0010a84693ee8009ded57a2b3,
0x2e4e6eb9464fcf3b6e03813adf08000b079aceb6515590682939743f0400ae7211e46a517c000293,
0xa0f90f03380cf1df08750ae895740a1beb2c55e602344d3a01c9400aceb60686f0a6895753ad0c0c,
0xa0f8624f4a00069c97b7b83ba9ded6b55e24020bd2bbd0dc35b06c4d8b5e8e1a78520ca5e9c84093,
0xd3bc5000f83a538f0c009f6838d0933e93aa92dfefab93b6b60b3c2002d64fc35e348e7a2b31d4e9,
0x2046facaa2c55e687088b4f55f0d4ae3e0b78bc5e0c3e0eadee0c001b33c80600eb7ae2f3c702808,
0x82013798798d030d3945c84b2021013bc2eeb71cd0edbeb8e6025e54e2e5248b20002c1d6b9577be,
0xb8238a4a988b60da9f71d2a11f0b83aceb67a2d2e35e2214350855dd5746cec6f3b6afae422a0015,
0xa255d0286facb1579808d2f4480725002b3ad8291be895753a028b9d33aeeafacc9400c97b28f3b7,
0x69e148c29c8b60d6097e3534a003b7b83bd0dc35b13628e1a78520ca5e10f0390ce033c77251d42b,
0xd8b158e1a78539002808cf74b8074b0023cb15a785230a722d837c44fe93ef035d7b71003258f2c5,
0xad42c1d6b9798205d34e1bc08c5771001e8aceb50b0750aeb9a25e6dc7b7b83bd574350cec41bcd0,
0x350b2003b7b83bd0d6c4d8b5e8e1a78520ca5e9c8403fa2790b7c0a3c8725675d1b33cd0e0106ab3,
0xcede956607eafad2c8002c9ab1a7ba9ded6b560b78900d2f4aa0f718f2c569e148c29c8b60d6097e,
0xd28002ca3d8c69c6afb28363cedee083238a62a47c7beabeb9577867942c1e6b323baee3435086d3,
0xa92eb24fbd002afae7217942ebaf84002a2e11e9e0c00e37624034b0023d8c78da9085efaaf575e5,
0xae5e6efbc3a0ea424f830015282f4ad2c850d6d3576d642a116af831973b05607ef7be796afd2800,
0x6e062452c32c9aa6863cedee08e292a620d8334af0b836adbd44c620029ba9d0af08007a2b3ad42c,
0xd280019c8aac1bd000931f6a4c87be6e00044ea0f09140022e8340444c006ada26f5132c8006959f,
0xda383d8bb807c1dc741f0001307b42c4805e0c00aee358ae886f54522065cec1581f84efaa4be040,
0xa88658733b056078230c07c00ef9e5abf68002a4102de0fe89c001581c88196d3bcfab1b70cd0d2e,
0x6e17b1beb9c842e6e000684b21da68aceb69954e4e0c898a7da0e344e9b8d2a0bda01f8ae8e844d5,
0x976b88d0c7a00c10931d96a8250e0dd2800abeb9c865d35cc84e30c0007645a68ada654e0c898a83,
0x8f50a4026d55a0d07c000b075ac15d9806faca5d53938320fe96a80c7424e1000aceb61bd5d5ed3a,
0x8455ae10008c4e3a3b4a0026835eb068a606e00069e38a4a984501f6e1ab6888646362ee30ce134a,
0xaef328e6456f1b96f000aceb61686fd855d829315657b1e6b0977849b6828d68096824c817b0020b,
0x5eeb90b079acd5916a0ad857b0017b1d55d1beb29754e4e25a6f20b85211d85b9a383d8e7025ec00,
0x8e2106a97b6f23138e7707c009d611dfdbc001b8d297b1dab699538ece62a0cedb7c3f5ec006ada2,
0xa3879356d3565e95ec008f6773550ab4e93a623869daa842a9ef9e9ae5591e57b0001f8b692a5e9c,
0xcef32002654e3b398a833b6df0fdbc0017ba827586aae6edf1efaafae62da4a97575e535e39841a1,
0x50ef5b9a35a0012cfc00abeb90b079aceb65660ad841a6f1a2c325d0b838a0138a1e35cfe8b35608,
0xc80244b8001beb60b075ac024c7437ee2d3e260a4bb616e43dc092e000d519b3b15015a2eec8e440,
0x461180022da4a97a723884332efaa94b8766f2b64b80068b3fa395a51a393225a8d6804bbb3976b8,
0xb7d2e001f207da82197b6e1188b692a5e38841aa4ba3da38d542ad3aa7be7a6b95647907c0069dbb,
0xeac560fe830b079ada03f014556429b4edd1bc6c8015dd08ae5ec007c7beae55df02830b2b63b43f,
0x1a65ac777f003381fa7dcc8009a1a2981e2ac3460b079acc1a56761829b90028e9a1a2a2e91982b0,
0xccab9c87c0a0c2c1e6b60fd45b7cc73b55df0c007b94a6e546ccb7f6891698a8363c3f3cadfcc800,
0x38f32ae721f027da0c2c1f8934fda2b033586b35001a84623d22e2da4a97a7238841aa4baa94297b,
0x529007aad3d8835cd400abeb90b079adbc5222d37a94a9766568bc9003c05167d8d3c50022d8429c,
0xa4a98833caae7c90b2b60ded3995ea52bcb003be7baa44e093a0e62f28008f48bcd5a78e298f25ee,
0xa01a28d260ac13a0b2b61bfc9003cb22f35a4e97831a7f27be7baa252888b4deacd4006ae68eca38,
0x222d354b06cee65d54df1b634822074eb08207150234103b62d581301748c481e04c0042a8e9a10b,
0xd2a108c6686ac8b5ed7b001a7a9238a4a988c7c96ad169a24624e83d2a8e9bdb698b38a8a0d19538,
0x6d9385de62a0f6824ea404c008f48b42bc5a3a6842e80a46343bd3af2400ef81304c008b697a70e3,
0x1973b05607ef4130027da0e3424d3aa93685ec00cd57b69e38a6013ae42c1e6b6f25ab45a6891a65,
0x460b20020d8ba6f5ec00f0c136a9a18e292a60b2832685ee6251938996b60b2b9efbca346a4d2aa2,
0x8428b9b68eaa60834466cee460026545ab662875684006a9a18e2922ca0c9a265ad82cae5ee5eda8,
0x8698aab9f12c80004d5e588b2685ab68a5dabeb8ef9ee9824669d188e2925ec130022da4a978e239,
0xa4a98451a10022da4a978e210702a9ab10a918006ae3d9b677ee90aa4e98462108e2a96840058a75,
0x2c9148b692a5e9c8e2106a9a14b88ba59abec8b2001a78e292a61146a1184500068516919a76ee38,
0xd776122d0020d3f451a21a5e2c9683dc51400093a0fc0398cd57475aceb6068590a5b6d0de245000,
0xd306f0a6894e81531f1d2e7aeeb6032badd91800577893360ad75a10023138e7cb4a147a8dfb4dc0,
0x51b25000791e98fab0006886978b3a80646ae7c0a0c2c1e43fa274c5640a85f909180068475aceb6,
0x28c7c95b63005956761829140006978b1dce8b9807aed3bad02203802dd5676e014f2c6edb184fd,
0x6a9146a23d22e7cb492e7a900b4ea922435b124645b90ab2b0ae5ee0cda11d6b3ad8291be894e815,
0xa4a98919a846114002468ba3d54b8d7aad30d6460027cb4a0d7ab4bb4c35918008b692a5e9c8e210,
0x58aca7baafae61a7982cacd8a6d8d64622d16697d86108295904c0069dbb8e292835180011469e38,
0x7e1036877a4f21b7c891ad4607c00ab145a687822693786df068e5d0c1f003b7b801f04cb24515e,
0x5187e1ae7d2c800579627baafae5e60b079aceb668a65458ee1eaca701b683639e1ed2165eab4d51,
0xc84b2f027d0b07aad878b7c7e3b9386ec007b9ed5d118000d484293224b27b8d05d114002b9c847a,
0x227b485f6c5fa0dc9400a69557c5fa80174eb5e5ebaac001167023d22ed27aad34529a7c57e462b9,
0x7a9e2b4f3a807257bb35a69f17e9186ec00350d05457485f35002afae5e60b2ac352101de93a2551,
0xabeb98f48bc87c09f42cad87eab07a995387e80068ac09754a78b3a806acab0006edab68a3d9f2d2,
0x24f8edbec94007b94aaddeab4f35ab00045a687008b42914b4d5a7a9140029a555f17e9e970118,
0x22c8a541cd400e704a10d0c108495ad6b003259aa436e9a668d179a80073dbe8dd17593809aa6a,
0xd320a85fadd4f5e5f974eb883834bcd1b439801b3aa8351ade1aa6ae6a26e6d6bcd5b371ae77e41f,
0x84293451ab68a3d22d0ab06acabeb9c865d0b2b352ab77a90078ad3ce8d41dc35a26c48055105607,
0xd04d4001a21dd5e58a5dae2399828ba385419bc71dc008f50aa2e8eeae58a32071dc007c81f6edfa,
0x180fb11bb00080352e8a3c15a2416a03c73e6832f262bee2a0e937d78b608708d200f4500095601,
0x8034145000ba28f0540da2416a03c73e6832f26209afbc662a0e9372db086ef48d342103b5e7e400,
0x9a1148f50aa38770015e58a65cd2b2ada395edb60b075a3a6f54489b4e0a7a777b046c451f9eae55,
0xeafac803aece9e11dc009a28e4515e5d13822ded98a7dc847e6d800994d1adab90b11400210a4c77,
0x23d8e5627e400459ab6da3d8e5626d800a2e6deae136d80070077a69557c5e9b4d7e8e5b668a8b,
0xae721f027d1e87e4e077000d1ae7c00b2b6b7ceeab00068a8beae01eb33aeb9e19a80058aa544dfa,
0xa95139a800a69557a5b6001b6700777e67cb4a777e88b42a938429a555f17a6d35fa6a1e2ac5d1ed,
0x7000045876ad9c0a96659a13832262a0cfc1f177c846f458009aa3d9dcd542ad3a4db6842a5002a0,
0xc14f9ab00035466b4f3b15207056f5bb0123f30a7c5e9546ac0028e9be8b356d3821b6cee10a4c66,
0x4f9b6b4e2a92cd5ed41300210a4eac4c64b54777c871d092b00b079ad9371bd31002ace0afd0f302,
0x33877003abeb41f000138f2c569daa8c29c833bb07c77459ab68aa56e1c08f63950cc896a35a0131,
0x61a35a00f905aec4c400a693e555e18033acf0771dc006ab24458003967da0e353a82750d3be070c,
0x842e2baa453c98f564e282b611dc001de1081e93a5e89a31a7b922e915311dc0035466ceda700143,
0x1dea08e692a63628326aee23058542a7f8179eb30b0e8ae67d33a354ec77001b81de2d80e92a5e39,
0xae016a002998235ced46198770016150a9f79eb3ad62a3a0f79f5e58d54db8600784aecf4ae00086,
0x21e889412b8006ada2ebc1feb28b8f5161ddf957962a4a988322e2ba30ba26a05689a325dabeb2,
0x4c4008f230ba015a268cb90783e683cee6209823bef140371945a26c9516003352b9ba699a345d16,
0xa268c0acf53e683ced51e32627860008682cf60405280b700f4c400585423d4e89f62ab7e35be43c,
0x33840e06de0de10df93100268996b60b2b933b644c77e225468d6629f531002104c63c45aa6eae07,
0x8b9316aa3c5869f79eb30b2b933b810dfb8dfb6241131001317ea3058542a7de7ace2a0b0e8ae683,
0x9f5310022da4a97a72398c2a09a1bca94008f1c08b638a49fa00161a7de7700007e55e58a92a620c,
0xab000ee62c8dda687939be9ec759b3dd654a94008f5311dab3ad9fa6aaa570230a726a9953b8d662,
0xcadeeb68ff101aebee8cef4705807b0408c7f1ca964fc96ac70dd132530521503324f0004d1418d,
0xa4e89b7c151503cba2def20de15000a693e5577ed9a2a46e0a784835df56d7b3c796afae01b80201,
0x8034401ac403c14a00540000602f190180021876356b3adad39953b53a62a0c6d200fcd8a4f840f9,
0x8c26a9a28e9bc545796299514ada0d0b2b933b64dfa10a4d16eae5581208a268cb70f53e68354426,
0x151c058542acce8a0e2a1d82cae55e588cee04f5df82d346dfa38f315000840f5b7adf0f0f50023c,
0x45a3b8bda6610008b2376992d0014161249458008b2371c471001b3718714b4cc6bf754e6591c400,
0xa3ef9400eb85c081fb56d7b41d0d772f4d1b4f4803eddb681cc7584899161c44d10cb3560710012d,
0x3de7da0e2a794760b2b93d6343f54da3a6f829e142bba3ea93a6289dcadf20c328200c0f02854b15,
0x9a1e7aceb59bc8d3a0f79f6837975e3ea895de0803334b6b4803d84001c058542a7f81aceb5234e8,
0x33130571300004d10cb3562c50026f5393885e62e3aa500283b7cfd3ea8e93c005490047982e397e,
0x93ce5cf2a59a10ba029be390a3569347933da6e103b5e06b3b4c39c13443430421316e4c0006cdc6,
0xad8d70a13093fab39600cf0d7002b92cb2135c34a010a35693b4c2f322f9d781b06b4635c001c028,
0x7ab3236e100277a3a68a9400c962661000394eaa0d300022c4b622e6a26d937be6c83610861dab3,
0x1edab8400bd68008836ac2f50003007b12bd40079ce8aceec0026842e80012d20c21147b12daf8f,
0x6f9f045e339f680a79cf42e614cd35466f9c103c4cc00878a2b1086b868fbd750d210005280d580f,
0xa4e9861210a693e557728aa0a7853035f3c803abeb533ebcd7000049be68010005056092580b85b7,
0x565e58295dd848d73c004c238aa5e54e95dbb13300161508e84c0008f230a71aa8305422d0aeeac1,
0x505608cee16f9a690ee1000a6289dec1ee1002b3ad53393dcf584715548d82b611c4008b6383caa9,
0xbe7076fa262b941582f5b10a277a99c1261c30008ee3350707001be69a436f8008de4c889bebe400,
0xd8756cf35406c1a01e00806e6d0fad0fc29ebedbcef470480902011c7009002683f50ba02a120f54,
0x1814b1009000717e9c0dcaa98b69c79d5d796afacab81c0ed93f0c539384026239b8ba860a78483,
0x1d82cac2b9796349f68020e0a7842642c675490085f565dcd1b4c6dcf20080407eb68febc12d22dd,
0xc610a4e97b78541783e6a94d4120ad78110008b42bbab0693a6210025aa7ea38aceb550a9fe0555,
0x5386d1c4001d9628698a3a0f751454001c058542a7eb3ad62a1d82cac2b97955e588d1b4ccee077e,
0x89b43505600fd1c7799c5eb044d071002a050e6293c008690362a8f6f012abadb795e1abc3f1c343,
0xd1d3b6f808898aec7941580a6471debb99c90c71001bce46ae031e5786af1c6801c3074e14e6f86d,
0x77123040082b61d741a1655d628ed218d5b1366cee081c6681e903ac2b9a0391ab81b30470c1de5,
0x218d5b4f890c480b04c16f14eab870abde5304009a07a40eb0ae680ab8c11c3070bde56fb4f898ae,
0xacc762358a1c40016471ad98a1d87100054aceb693e1a20f54be471305e7aba629953b150005758a,
0x35c090462da4a97a7238841aa152830fedf3c95982b611c562a8076ada686f0090021a20f54be471,
0x5796233b811522e916978437e3443763eaa9a071002a50121183697150008b638a481100131a9404,
0x5e8004e6fa7693400261966516bd310023b899a66fe4447000b1a6898a8235c001522e8c69c30400,
0x47000f0b0698a82000cb0ded36f000b0781c751c0c916c562c4b534925315e7933311c002d8b6815,
0xf1293a5ede249771c1bca091ca94d1b4c6dcf200807ada3faf04816d22dd01814b1009002315e91c,
0x50001dc096a3b28f1faaceb51d82cac2b904542a7e2a8d27da01e50982419d4d784713055235e14,
0xc6c1445a371c47790e49bb53976871001792758d665201dc00699a96fe43455b71c4008ee268bda6,
0x19d4d5794a829fb785ea5df53cea68248fdb1adec5210f121101e0d3ce92a7390d76db0c812b6405,
0x842930d75e23459accd70029a4faec1dc006a3b28f1fa046b3ad542a7c2cac2b98aa34a01e57b824,
0x7bab92cb210b2b3ad90aa4cc6bd6c43c0ee8438077b72984a2c051c0014a7a900b4f7d8291e5d077,
0x3f4f3c111c002de5e83c4c704c48fd1ad38698008429a4f9e5786afacab539429bd743d781a48000,
0xeaedecd418b9f48129200011c528d77a900b4f7d82920a4c35b135e77a9e985a60eab3063121ad38,
0x32c4eafadb6af503fafd20ea002934295a63d467a900b4cf9a2461df435b12df0560782b5e7783c,
0x20f642ba22505604727da0f133f4fc4d52084155a693edf98f3a9e18aa4942878a273c60372800a2,
0x82817df712c74286ee1e09315bc9414e637331daa8db3bba572f00079eb3ad42cae5e57b97747000,
0xdf712c742a0a2b087824c55414e637331daa8db3cc6ee81a67bfcbc002b3ad7480b08dac0bcd7b43,
0x5f91ca6a103e693a26df42835b12070f0b251babeb6de7b8331fbaf8ab355dcbc164bed7b4382817,
0x9fa594c5af80adcb741548000331b3950bed07440a689029200016b8074e2f8009f6833f4fc4d4eb,
0x5e818d7a0a82c17d8f6ccf0a210d54480008de2c88b64e3b7c47951d8c59a8d204e55c87a6177b12,
0x1415821e778e7c4a9e69a598a9af4f84a81fabeb748ebd350012050560879dec4a9e96531985af,
0x4797e1dc00a4d0a0d6c42c93f7b86b39a62add20acc2ba253588b8edf11e0295581fabeb748ebd20,
0xa0edf0b8f02c877003040b8b222478a4f01840a2dc8780008bb05843a9527a900b4cbc4821055477,
0xe6c77579627bab920c2caceb6d90ee99622b4a7c7aad38377de1f6d85c596138f5056077a9e1e261,
0x7aad3c7538092b0ae0e60b034ad8d7df429794bba6b4330c77002b9c84382f00068db790c780039a,
0x210bcd89ee5794a400d7001f91dd2d6fb25c1e7da014158078319f0a7a61682592f1ee5794a22d0b,
0x45cd78b1ba3a95e625eeae4840b2b3e31e7210009190a9a15a7a900b4f620d4ea0030750560a00c6,
0x428b27b94a7a900b4f620d4770015e589eeae42caceb679e65e32cabd60d2bb6d898ae001bec9478,
0xa026219f8e5351b2b800234f7d794d828ae00298d8835210008f230a71aa83077a62a6dc0842b88b,
0xe0516aceb520e220b2b0794aea4e10555fbe3a684e11c98a7d3de346a8ae0010a0d53f2b9aa8d27d,
0xd1c1a023433993f4e3ba9a10ba036ac72f9b84ea002833ac3fd0edf06ab3ad5cf35c007016150a9f,
0x9a2624e0ee000eaaceb606829a2743028e6d393f4e008eea6842e80dab1cbe6e13a8000ad33a26b5,
0x85f53e4043289543a800dcaa9e2e0a785fbd7761ce8830ca01803adebcd73a8eee3de7236b335c00,
0x50560879dea7a613a93f4e0fd3cf043a8001ace6c4a594c5afb744a80f423ab8979cb9bccea0020a,
0xd50830a13fdab7c398df24c0ad4f61b6f421641a80f8962343778a27870be70434304c1096e3a800,
0x289e1666ad3c2165626797ca66bf1980a57b77400152000286a12613c000aceb60a689054ea88a4c,
0x1317f4b4004fd1a60576818fda192d002229335420d3fdab7c3991937c93d4f611641ae2588d0dde,
0xd00053a80050560878e777b12c669e96531299afb779c12a03433abd3a545312d20e1ad5390120a2,
0x88a4c482b5d5083dab7c464df24f53d848d57588795de28aad3c1998595899e5f299afc660295edd,
0x8b638a5e9c6aa1035d0a0d6c43aa833f43f4e2df3c98f5155946cae000ee3a82c0ac26ac2890552d,
0xdcb23a8008f48bb06262baafae4b20b2b342a937ea10aa5e77955d2b8007b94aaddea402d3210ae,
0xb7cf263d455651b3f400579627bab90b2b3ad9fa702658b692a5eca7e61086ad2629eab4de7aa489,
0xa00c67c0bca79ee986b7680d79648921f1d6041c09083d1b5d064d70039ae6cae2b800a0cfd0fd46,
0x534d7001aa6f9309f637c1d1b00234a010b19d1c45c008b638a5e9c6a9be840148dd1750560c1e7d
]

private def ch_1_1 : List Nat := [
0x52ad27bab9996b60b071001ea402d3210d77016150a9faceb57942cac2b97bab746e3445e8085c67,
0x1e1bee88878dd54504ad1e00070155ace07a242b2b8007b9e6abc77000711dcea8f48bb04ae1e0d7,
0xb13893deb3d3059302b0d860b1e39ae6d6b21e22d50830d280da93fdfc7e05000582f477887003a1,
0xd8c0705151554ae81e89a323c0aeb66ab4c3bcb4534090022d8e203a5e9c6aadd840145678b22435,
0x9e3b1ea3aa18813692c267bb0025f21c5ab68baf07fac1dd5e52a3d22ec17a90078ad3adf3a21200,
0x459dfb121f88b5fbd6b3265d70b2b068955842930d50a412d3e21ea20e9ba3a6004c00004029ae70,
0xa4e105569a829d7d4c130016150a9f77ec78989945b5f888140023d22d00b062789bb758542a7f81,
0xcec23c502e3e6b0739239091056ad56c6601c4005569a829d7d5b530c462000136ac1489ec132dbc,
0x261d75561081e93a3035d54a9b5157958710023c89ec1b1c8b6ac62842930df5528d51dddad81e89,
0x2b400098309f489002d455e5e1e00004c71edd6150a9f6b5dfb12c7e8a26e71164310d8899bd7e25,
0xb2542a7dadb361f77ec4b1fa222ef5ace26e71ab0b2b94310d8a19b4b089c64ac539eea2d1043d9d,
0x8af5a021f07b2745c00a5913a9d958dcea001f21dd4a35c0043d0e674b400242441f6a2cae003b7,
0x45c00ad6b808a8045c3045c007a4dab4d1b001ade8b9c4310d2b8b46c4d7a2e41750ea9814e976b5,
0x5686abd6b3376b90af19bc0a84607c001ade88aee710c434b46c4d7a2e41750ea45e5d538dd982b0,
0xaeb9bc1f2460a8000ad8f23089e9cb06c79c88b77dab546ce45de9ddd3246ed37393e36c7ca0e1f,
0x6b4adc7ef5acddb0b02bae6f07b9f25d0a80021f8793e59090a262213b602b40046d3e87ef5acc2c,
0xb82cd1f0001c47c2a3b7052cd6ac8b1c4008f227b06c79c88b32dbcb4e9377cdb546ce75d1e738a8,
0xce8b4789a2480000b117c651c0021f8784164118000261fa7d45c00a2e77948ad001d782b592a000,
0xaa78b2a1200010a4fcad7c9eab4c35b112082a00d5b3a761e26892000159e24a712d1cd32c080613,
0xe8a03e710c4359b14add461205595238df2356a1a2e6d84fc6820b453b3b68a5dad4bf4800040120,
0x7dd3200159e24793deb9adb4c0a732a240adf12d0028b9df022b7ab1583fa0ef3ea46a68b7f4b000,
0xb012dea7ab07db1eb92c001a278b3a8074c4b60a85f5601d6b4c92d0002c1d6b968533001c17470b,
0x4b800eac1f6c7ae4b4008f48b20ec18987c841206b5b04b872aa50a5593f4012c7c9eab4c35b1133,
0xb05bcaa78b77cae574b476db1c7de24633ab74104c8008999b148a9b7598460a21368c570512771e,
0x8dd41c1e8087838ac2b99802433938c5a5a4cc004c8d74cc00440b42d000761ead675fd820a5652e,
0x4b7a2e710c434b46c5339cac977ec7d7e282668b35c710021080d33a2e318a24190ac1b8a967523b,
0x5a535002f5aceb50b08979b19538ac4cc0088e22509164b0001c62d04623a4a97a73548c12c6afa9,
0x689a58f4697996e78b3acf027a0f283a0f7cc16b0014e982d59ebba5b8002d0996b9335ac0087e1e,
0x82f565b800b0cb82e000b82c99d07c77ec4b1e2666d2cd7dd72619210d35bd6b3ad42c226b05adab,
0xba0befe7a6100067db12d1810016e2d0ae781b55fa2e8367ab03bf0b176001ab694b8837ba55900,
0x5d8008f23089e9cb06c78b576a6a72842930dfb8d575628e0a54576001df5d9760023d1a500c5356,
0x77ec4b1d3368000a5e9c38e3156ad59819e002b0ae02cacde67a14a62400761760522d88e9cd64df,
0x5d80054956844a4a4f550dda1001766259e8b5a089ec7781528ba0db4ac0efc2c5d80058542a7e1f,
0x75d5168c002d1b55da8b8f6318a24190a9cb06c79fe2d8b9956841482e3c75237a62a6ee356e21d7,
0xbd6b3842930b2b0b783517f5217c008f23089e9cb06c7c522d0b9a3a6a72842930ded691da4001df,
0xb1e2666d3589498bd6b30b0890f6b9a27192ad5752e05af66e7ada60016150a9f8aa1f77dd7b1155,
0x6dc00623897784a802add1251951396a80077dd7e278b0d6d691c2cacc21bd73b46015b75a9002c4,
0x4243fa274c74d1114d99444000b034ace8006b466e90974e37c1dbb00078d45ba001414e4cc95393,
0x1e2d455e00998ab959cac7b452344757511001415825177aad6f800aceb67a2f5068286a9bab6c4b,
0xa7354d8610699a9aa511b07140dc2eb5a4717c008999b4d62514898b75bbac2b9445be8ddd34256f,
0x77da3b241180e076a56b00274a7e2d88e03a5e9cd503f0aadb444007896b8505f8b41188e03a4a97,
0xb6e260a92cd505f0020b403566905fa2e77a468e15a58a3260ac02cacd115aec4b1ef58993517c00,
0x1e56b003a2e710c435815d9ab694b88f469ee85f5595ab560da5e9c982b08c189a2e9115a040ff14,
0x6f1929d8f566605bed678829b7f43395760028b9de9115a580fed9b6cad8113f5bc00ef8a8ae559,
0x67989390006e5e2b5bc10dfc069000a0edf0fd81002b0ae59e3360b5753ad848d31eb3ada2a87c1a,
0xedee08b41188e97a7214843541c96baa58139176b1035b5a471c8001e58f515593922a8296fd85a4,
0x1c52d00277a3a60390007e1dc781741c4001c45f6b5b04b7a96ada2694b88f469ee87289dfd17c00,
0xb6896d75ceac4e5bc0098247efd5a0dc2da260d4035c6d44eead6f001554fa9a87ddf75f1f5b9db,
0x3912d8405c9c9df68df85456e787a97817e5bdce2434323356d4c315bc001a7145bed2b590061037,
0x1a714691a69ea11821b569800983bfe12086d5a600289cec2d690002408cd0d8400356d4c315d800,
0xefd2d00155a692d75e8b5bba9eafa22bb9c43d0c4350e674ae00210171239c9df68d5178576611ce,
0xdf55ceca48200ad31a6002b069a93428376adced54a32917e4b60d6d608a273b3e4c3c516e0027a,
0x7e1515d9ce2ed842ec0048d6e0b02ec506930dab739a6b026d7816e001a624211a25b5821a600293,
0x30dabea4bba2fabe8910e710f4310d4399d2ec00780bba4c37d573b1380aeaf4c2ec008427277da3,
0xd7761e26f013a4d769c85c77df8545ce61013000ae5b8bbac16fa4c37b5a472b8000b02ec5069,
0xbd6b31c42cac28b393abeb0dbb4faf6dbb02b8002eeb004e8b9b4e448e0836e8973b3b3e4c3c50bb,
0x77f1fb39dbbd6b3ad4710b089ac0eac4a609765a4e071000ae22dabea4bb4fa9a18a1f77f1fb39db,
0x43b558427277da354576785842ec0028c4e5441f32bafec10e0005c30f55c5c9f2ec004fa9a18a1f,
0x9c9df68d515d9e161090000133a890980ddac013000bb569bca4ef024090000dbb4ccb53a5d2ef3b,
0x8f6506adceea6417507104c90a4c37b4f5528d51328bb13a89cecf930f1404c00eadc42ec008405c,
0x2ec00a5f5a840e1b24ae000718b411a5e109cac977c9000161a7ddf1c4008f23089e9cb06c78b4ae,
0x96861a0100b5b65df067e20370ca37ca71b735da27664aa067003a9051a08a28b9b4e4eae08a3051,
0xb089ac2b9c67122ba2d58542a7d168a9d77954d5e45e3dede8407c2edab8f48b4b5a5836114fd56,
0x694b88f6116790037437e2ea975cea00247b58dd0029f555d72ec00242c4b1e264b135d7ef5aceb5,
0x976609693843c00439ab694b88f611678dd40035e2ea975d0e000998a0ac6792d569b58210e001ab,
0x226b0ae719c48bb8b411a4a97d6b540f6894390f440992b19e53933a84ce438006ac8321b7a44000,
0x760dfd656e0019e625330009937f5944000eafa2e710c434b42d000b12c78992c4d75fbd6b3ad42c,
0xc55da21c00c2c8770df03315c21c0077dd7e278b0d584002c1c502eac0ea5bc00ea4b46d631a2d33,
0x31c06d14b1e930be95e421c00129be950b1b2199864b100087129be57237331cd74b9384a5199284,
0x185890031dc4c252c400166b3ad73d0ac8da244b02887df13f43f7fc4c2621c00812dd21ccd4e979,
0x1c8720020115b3acf08757588335deab4b1627a2c2c870004acf74406c186de51b76d981012a013f,
0xae4dd3a8321f184aa4871cba2e8e03e73a54339d4379e66e2514898b74786f9098ddd32c400711c9,
0xe258875ddeab47280456ceb3c097121853f59e04396dd4c5414e637991cd094001cb4ce884a1c800,
0x75dde1cb4aa4677ab4560fd119628c3c30b84a0666425000e4788b10b0340aab3ada80606f5165e8,
0x4ceb0a2e910a8568103fb6c25000df40359d856f89935096b00b02aacd81bd41a16464d1b89621e2,
0x20ec15593f89a014d464a010ba39ea78b3a1a4001f861c48640016e6ada52e23d1a7ba4482567956,
0x9b5f21deb71a4001a50a82289aa5df2a15de2de5abeb2ad5000a552cecbf1a400ea4b41c8008f48b,
0x9fe2890642b04d7750cbb4dd88ee3736f6058199288b10028b7c877adcb1000726ae3d22c831f069,
0x90ac1751998ee3750560c1e7da01de28838ac29ed8024987147203fa2453bc0d7760b4000b18f5ab,
0x2e0001e7c0337385771929d32002034b90d3a80077ec95afb0ebc1fe8a03e710c4c90d2e0008a241,
0x3a8b8000d2ae4cd5753a29cc7c6532000b89d2a9829bcb0559898f24d5814cbb0ebc1fe8b9c430ea,
0x53b1433840b8ae6048b4000d77a9d8d4f602e1ce7e274aa60a6f2c1566264d532ec3af07fa2e710c,
0x7f59ebe0aec1594c81f001abea4b8a2e318a241908b4b0696750dbb4e3732f07a0038ac2b998024,
0xc2c4a2f843d32545311c298b8000c03deb34cc007e21485ea9da9590d77fe2517accc02e000ea499,
0x7cb842aa9e2ca804c004fc64a003442eb0ae432c6cb87258f4cd5d621db77aa9ab435e260ad6407,
0x4c67438718b41188e92a5e9cd50251a4b12d23d22c83b068b1f22635df21dd35481ea78900b4f3a,
0xd6760828aa5678b4fcb2a95f27aad30d78929d1caceb616428e1581988250005f04da26c47204c00,
0xd0c69000a730059ac31ede42a770ee60467002b3d202ba240a17c008f48b20d00b047c8989944135,
0x28eed3b980221ac793f298ac5118e468ac0002c0d02a1eab6a01815186b39a62c4b21de41d0a41a,
0x2a959a95f27aad317ef519d88e24a25c069ae4327bab72b2b6c542ba240802b4e19c000a029a2581,
0x2519dbc1f4cba0ed3aa4db77d5d796afac8703baaae65f619c00b047c89a28265104d759d820a,
0x906427731f751358ecb10026853a65ad82c1dab9548ce2b000569569a07aae4ceb554a8c5f2a5869,
0x26535d6760829594c9ade8b9c430ea2d0002b0b18f483b56d238df2a84b10006938e967cad252a28,
0xe65df852c935c001c8b119cb422c7d6f0cba0ed3aa4db2e2aae65f619c009a262518b8002c11f226,
0x29c0dd082b23689baeace890e001c2e8a0312f9cd210c4341a66f4914adb1cf7c1304d6610b002a9,
0xb6d0e0002b0a6b60a400ae7211e86b5186b0013fdf06b39b214382cadb420a6890290e00340c640b,
0xb19f27aad335dbc0d6c11f22685135e61df1ac29a24154390b166b3d208d12eeb468008050e1ce04,
0x621de28aad664f08595829b1e47008d0b4e8045f0010e42c5f1645f001a824ce38c4dfa0cb8a9761,
0x8298fd64b78030b10cbe532542dc00ceb402dc516b4b70036adf09337e14a0c0a03359d84e66105f,
0x17e6898a7d3f7136047e0a828c67152dca763d5985c5f0015d620cd76dde29aa9c02ad0d415e2617,
0x6a36a20c7e0011a8f48b20d00b047c8993517d0aaa78b2a05f000b2a953f0c9ee7c9eab4eb70a689,
0x2dc0055ad556a2e1eab9a59ee7c94a19c001c4908b41188e92a5e9cd506717cac1f8e38c6d517c00,
0xc7ddc76d742f80087e1e592378b219a52819fa6737c00751978ee3777941c129e984be00155e651e,
0xa5a73d56113f400a9b5b68cdf000b819dbca4e98aa9f22de109c9df5451e5fad01ce0d6a0be7d4df,
0x18800e590b6a36fb19d7836ab549f242c003f552b494a9062433ab9750df0e2808df0742c007c8a4,
0x1a8dbec668e0da695248df2aacbe000be36ed332c312b10b48e504fa9a18ad287ddfb3876acef5,
0xc682c1dab9549ee5eda826c9fd60be000be3f552b494a906428ba247529637e377bab9c1e800e0be,
0x9cb7d77da347b57b417e88a0d6a0fdc7ddb26d7417c0087e1e590fd000dbb4ccb0c4be9a0ee996b6,
0xc1e8075b1b4194c7689b0005f8f23089e9cb062d22c7da0c622f8b819dbc32cb7a4ed3aaa10369f2,
0x73506c6c1d03f3ad0ed9b141c1472870de5331790300076f335e5da27664aa10600141580e773704,
0x7aad38c493a0c730c8bb0f83a0f6890d411dcea9e640cef9d785119b6d59e2e0448748518e626e37,
0x300026722de80c8f48b402a51f1eab4c840d69320e10d50bb8b40c001a8834c1a4a97a73542bb5a,
0x2efc4a4e2a8d1d73d57a21237e201d03b3c26c00735d49a515e4c840000c55ad552a3d8a1ee6a0c1,
0x1f4eb2647cc889b8f500a95eab4c35a4e102ec11aa78b75c0c001a885093a722d837b758542a7d16,
0x27da0c9b26c004c0f53d40022d0aa4c7c840bb8b411d52a92b1d74038b2e000032682e27da0d5a,
0x1f1ea1b7b758542a7d162ee14e062a75e2c3d4848df8826e828cc1d4e73c33010039b3cc6dd8081d,
0xc89a804611a4d612ed04074005494a2b1ee34758304aa6a06d00099c89a884693a5dbc0d6d38b60d,
0x2137a1b48b42a93a607c840832ef548b40c00228266d221000c89a8dea11a5e0d1b4002e06d2641d,
0xa950082dd8d581d0000c67dae1c80c0005fb12c789e264d52cbd6b3ad75f0b076226b9c67120301d,
0x5db6082e7c9162e5f98228c6d002d555a31a722e17c000522d88e9c24d1018314050008f67aeead5,
0x84693d54372b00017c148c227a72c1b1e2d26de0761761b60b88a7c916418b9951b400a6cc126c00,
0xa72c1b1e2d2b0b85da0b9f2459062e5f9d4655df8dea605000761a39ce9a9caab870b8001e029273,
0x8a0aa9ea11a4f550d414000ac1c4ac00297a70e32e0008c227a72c12b2d254a2e2b0000523c8c227,
0xb12c70d62789b55edd614b135d7ef5accbb3da8948a08139c4074001c9b50746d050b88b4acb12c7,
0x5faab329e8accf6a2608139c438c005481d1c63c89ec1ee36f68e9a48eab7a2b3ad4f87994e2b000,
0x2b000ee8b8846938b60d2b20b38ec70762789b7a4b01d000718f227b04375dad3d55a3a68a348d51,
0x8511944b282b000edd61508bb2ba0ddf13fde91d3a6833af3c805c4e884ea339c144504304f4359a,
0x80cf3b6ce3002c4b1e278992c4d75fbd6b30b089c64ac8b411a70ae8c493180dd0d6a975f8b40399,
0x38c0063d45564f33d60080f3eb6c153cc006b5b0f00e50a7433d4000b03d0988da2719054a7bad8f,
0x6859d0c29ae5116b5b0f00f3000e3aceb6068593cd326b7a280f9c4310d66e2514898b6dbbae428,
0xad46179b1bd38081840035c350dc7c8539877ce34fce6cf0073ceb30b02623719baca78015923400,
0xb6c560037c4fce6cf20101c61acc1a3cf43e2429801c4bafc0184000b03d09ab9a2743c48320281a,
0xe8a036aadd15800aceb60680715ba280daab7407002eb3b456713c033456000070573e01c0015a04,
0x23890b5b14899352350061272aa6140d437184e3574070b03dac2b9a243233415159ad7108701c00,
0x28d7a5457e3288e7a2b3d78e99f40fcf601801c401c008b41188e92a5e9cd5361d66308c49318283,
0x14696c30745f26e0b788ac01c718f23089e9cb060d5d93f68e9a9ca14842930dfb8b4ed6d9e2b,
0xa72c1b1e2d22c7da0c622f8676f0cba4ed3aa8b7840da1ddf29cb7d68ddf47b575d22276cfdc7c14,
0x184009cec67ca289f05f0024e86aa59f1f215800aaaa9e65f277e4e7dac99f1a88501d0023c8c227,
0x789ea7cad3ce835e60626a20b24f53d848d158001b4b4de41f166b38002c09959c64a71880030696,
0x7c001f0b48281f567a2e710c3a81f0020b24e83d4f612345f000736041d6f2c11f2264d45617c61,
0xb4c1fb1a7cb3e420d79907c0007ec16f2a9e64d77d9a807c008993517da826753d801f6f2a9e65f6,
0x4fe26788777a9f2b4d35ceab70a68919201c6c25df00a0234e07c002d025094001a456a6de27a9f2,
0xa4a97a735407cb81f8b1096967a9d8b4f6036ec12a81f0008b094250001f8f48b2c883b06d5a9432,
0xb78070022d04692a73542b87e20d9e2e093180c17aad30d6a9e661a7e119ca025000712422d04623,
0x695b51c814000070501fb12c78992c4d75fbd6b30b076ac084b2f7a09561508bb8a8ae8376b0f8e1,
0x852930ded3d54a3544ca0943cb7a2b374faa244e821c415800b7efe3e42500220256bb5da0b07c00,
0x13851a3056002109c9a377f605d951b385746c30cf327171a4139c42c252b685c0020b5d9a39ca10,
0x8c227a72c1b1e221f42e0501f15bbfc8e458ac5ca4ede0dd7a0f3559482528da35457646e0ace5c4,
0x300004c0c01e68cd0ee9f6834e14e3ae5ac4e1f15a2da723024d3505226b047d01c005093e3f63c,
0x7e17083a59ea7cad30dea977df66285f00162a81f2170001ddf257856002ca9d5f204c002b890,
0x50cc896a20c4864001a26c4721880018076ada653ba836042eae428184005796233a65ae6b60b060,
0x8d4283cb10c55cd768fb4d869001df76ec9c54a80a389c0880b4cd519c001ca8b90a416723b75083,
0x4d53a5163b89869c17140aab0ae424a00288d71aa39dbcfea91a4000fc2eac2b90c867aa73f39302,
0x1b40057962976af338690005f184621586957962976af3385f000646a1b820c8650cc896b1287e1e,
0x20e1aa59ea7c9d8d4d5e62a0a77159c78a71f400188561b45ca58831b4001a4646a08350cc896b12,
0xada654ecee32181c84281800017ec11f2264d46d1f4601dab69953b3b8c8607210a05f0007e04c5c,
0xf20a1cdc55db9c87ba1f0f8507d0003f1ecfba25b34da0676a811ec00a0f000fc610006118076,
0x879354e94559a3b89a2fb0467ae42a0bb0519c000c87dc143f19f02aa466354e2b4f6109c57d0c67,
0x93480001de7596d1f800189ab15a7791641671d48ec7d00060188561a4646ac83219433225ac4a1f,
0x9de45ab9df75d5d76c7e202f5c7f8989bb86706b934705053b928800021f8793559e3b8be2b752f6,
0x17c0017c6704c5c8460b20c1dd647d1cd812015e3386b0ded37aa77916ae629df074007c876aceb6,
0x8447d19c00b12c789935bd6b3ad42c226b0ae71217c621b50f04c5c844831f45f000601d85c578ce,
0x62158671a4646e1ab5395a20e5dad6b8355432ff3b96b20092808d66fa2e081900004c5c20e96,
0x1906004c5c20c676a2967cad293a41671d48ec1d0021156ad51eab9914ce5c55e7caae77ca8b2467,
0x4eceea0e5a607130aab987e1e4d4320a14559a3b89a2fb07153c87b7345f0019f6b8721700017c1d,
0x77df1b13920d4670008ed6b61180549d6458460bab97177ca8b2464001e07a2b3b0cf8e106000334,
0x5e5de8a8c7ab7124c659992d7b65af04a57a02eec1c6b002c4b1ef5899351a400152458e799ab98a,
0xc04a2d9c37e513231d59c48f54c603b5c6d0015ab4b8a24a45ee18a6739477e4d911323354158145,
0x16532335595e4f57f3a28004bab654d1059002456299c77c599367250560929de5aaad8aa61c103f,
0xa52ee98531966d96be571ac004d6f51ae0b78b59d85d80686db58370a47cd0e143998a673945a9df,
0xc4b8a63d592e60b78892d676106b3b02808d12006c06cd0c3fc50241b6f61ac59001de759501b400,
0x77d59629211ac0035c598ee268bec10dfb8b4ed69158a753929064db80cdd9d3a8aa1f31ef5c7d32,
0x6b433994640e801ae72aa6140dec15ab9489a1f3359c5e5327f11f566adc1d413966173459001d7,
0x17c5958aa023b5ad8460164001915eb2a1119de6abeb2ad6b80a1811a4598e6d5b5a0b78829d6761,
0x7802cae5e6b0fb3844cd55b7c82de2d67610f68902b3d8045f6b5c44480a003a21104d10d7017c00,
0x82de2e5359d843737aa9611e576cfe0c5adc6f3a80c05b5c6000272b25df17c0058aa050de8aceb5,
0x19c009d611852778e5ab9059c7523b19000781e8aceb56aec30b2b979a39846140c93beced5b58cd,
0x335356713a5e5327f11f63d59a794140e80396618cdcd028006ac67906d582dd8d646b0019c7523b,
0xa1906057aca79aafacab5846140a18a605dfaa46b8e6d5b5a0b788290de89b0761e5015898f3,
0x63f61968c00686087d354ea26b04cd0ddadd4b3b80c2e056db180004cb126b42612f4c80655d1060,
0x312c4c2619c005798a976afacab5ae1df0a260aa58118060002396ac67904640018584784cb55a,
0x181e07a2b3ad5ab0b2b079a479814ee1359d84de19e1e4d63b89a2fb0437aa5df2a1841f8febb460,
0x40e8ca02dd9741557aa93fddf2a3895c4fe1800086a4e9b46b0006086a4e614600006461611cb65a,
0x2a1841f8febb46b0026d84691392b00fc2ac146b000601ac64a2e6d1ca04845abcb68e390adae258,
0x520cc791b3c9a061cc001ad857a1e0ace116ac2c19d5691e1e4d60b8ee268bec1d67610dcdeaa5df,
0xae6359f68087e1e4d426091668ee268bec1c52ed0fe8977873d804d6cdec366d3520c91cc007586d,
0x9032c825decd4e0a0e2177610ec57d0c340030263c283cb15c39db0a0007a1e0aceb56ac2c19eb0,
0x1ae458ac730d21155a0bd845aaceb50b03dac2b9976600cbb30a00a0027fa1e35a003f0d2b0ae660,
0x76cffc6c0a0024567394e4a410ddabaa63576f1b0d000a827584677914640a00017c0a1816250e5a,
0x1640ab12c7d7f5a1a6b3ad4898982cac2b94d432c490f0a1e65793becce233434376d50d5d8aa5ab,
0x82289052960ac86ced5e2f41100056798144b55e835fe6180c0022d04623a4a97a73540301d0505c,
0x74560522e9158604400a824d44d9c052969224b219f9a613be20ceee38107400032a09d677a2d13,
0xca5078d2800a000074141d95e588ce93781df59c0c6426a1f992388074008ba456181d0006243c11,
0x33870012a5347580a19c47d79795ade884ea339c140514304f4359a0a000871296a082c55db534f7,
0xac2b94b116c675f2edd72b8110742803162619434740a0020d1500c172bc1d80c000141d95e589ee,
0x7c85c4bde8aceb5850f879a72539df7ed5103000029421c7b75869fb12c787c69aceb522626c482c,
0x740008821bd7116921f3f04ee0ee904400032a0012688527268d7682d4ecd265ad85c1d80c001e0,
0xddc113da8913a0871034002b304411000c81dab3ad87053a0bd59a3a681dd78ff04428000de06ede,
0xa964f9f6839a211a4c2eac2b90dfb8b4f5509c281708ecd25a53b1382e1fd5b5e4f9a33fc3028d51,
0x7c85c4bde8aceb50b0f87994e82d7668e9a9ca10a4c37377553da8928c4e821517137703000a8004,
0xec006167a0d0000320d1503457aca996b69a02cae6be7b80c001e07cbb6170340016250c0c0d1e0,
0x6ac2cac1e60ee9a9ca10a4fbc0dfb837755414a3e275e82834001df68d515da0b8294eb3868a00ff,
0x55ace846934200c0029a9ca10a4c37ee1085eb55378a3d795182854000560d20d58943781e8aceb5,
0xb79050f1ab98a68b7d4e3dab6994340000c188349aa6da2e0d1c96250dab9485477da35457682e0a,
0xa01ce8d454002629a27da0c250b827ac2b987c28c4c5c96828001df68d515da0b82956686ce84693,
0xb7837ee17ab4c3cd56520a062c16ea0bab098054139c93f3b5c28a404a806ae3504800a268c3e412,
0xbab009320c5a5d87e1e25cfdcad3e88a2c4d23bbb5de7694858dd627b600a0000d29a9caa684293,
0x84293b7837ee2d30f35509c2528e1f5471382a5a5d85c32076acc110775e0440018a7fa1e5a8d680,
0x8ab31d85ccd25a53b1307e1f878fdcad3e8b1db46d345dd63c9e3b3f1da179cdbdcfb04400a6a72,
0x1a376f605dd633f09d735443ec120026a0482898a689f6838d42eac288045df68d515da0ab3830,
0x5eb55d780f28f3d546018037771012002cccae5ac4e1f878fd4fa228b1348ec129c8258403cb7812,
0x5ead3d542728f3c54600dddc494a01b301d000e9238f89f683539e204a0b5d9a3a6a72842930dfb8,
0x49ab8d68009068c514e7881d0eecccae5a76f1687e1e3f5638b1da4d2ed8ec0c0029a9ca10a4c37,
0x8824cb812001f221a859fda81dab325ef5044000322e9156250e2b045f27805c7a2b3ad42cac1e6,
0x7b877ae4620b2b69941100285048629b67f976b5ae235a002204800012629a3349f6838d42eac288,
0x892429075775031c1e3737c13002afae42c0e2b3a02f50783087d3e46f27cbde50480004c1157812,
0xcde08ba28f0580b001a81cae8a3c16bbc3cb7cf90773087f19bd40bd200b0005e2d9b0074008d5a8,
0x3f08cc50c5c9dad07817d433c350afba013002629f68304ea5452d37a77e02c82c55dbca4f93f289,
0x29824bb80b0022490a41d819127e1ec7c1d00013209a81cae8a3c162daef6b45e04c00c55dbca736,
0x226b002efb51a2a452d30c5e9cc013075a8209f9c575b76e22ca7363f57d590fc24707c65de8a714,
0x3f4300793e88a2cc811bd5f270c4c337e3704e8ea2cd18233b02c00935f97301300268cd070ad82c,
0x2c008825a3231207c001dab3adaf51c0974ec130015e589ee33a6a02c62976b5ae2f508a809821f,
0xcd2b52fe8bcee080440077da35457682ace0441202df221a6a6a07204c62a2c1f50d3bbef2d0762a,
0x734f9a2608056e8044003b0f14d81200011968c8c48976a1b8a3a6f69e08056e8044004ee85cb65d,
0xb90150480004462a9476012b3ad8a4995a84eceea0c863202eac35e06ede8a81809712878fd8dc12,
0x1882496b20c4a5d87e1e3f637c41de7594876b2b04efd69e08056e8044000f81bacc1300072292e8,
0x6a07290a41752373f71f7709fba2e405412001f29a811049a86e0868e75e50cc88d67da024f0e2b0,
0xc4a1e3f40558e2cd111f71846014008120894adc0740097734ae28b9b4e41ca086a33b1981b001f9,
0x989179f683076e8a3c15a273b3e405d7821d200fb622a4dee92d80600013b7a2a4dcb6ba406d2018,
0x14185f707590a27362931b74bf267014008b237bb9cd3c418001de759da520130002103f4803c00,
0x8a699b8e51014008b237a51cd9a667c340f002e8a3c1505a802db3b6b70808c5e03f14d78fc0e825,
0xc54150833b0100040b1527806bee2a4dc130165581208b733b08f1409cfcd06006b45e03d7d590a2,
0x57962048047b8777aab918ad20b2b6994040026a06c629a265a9404acab68702cac0056a07227ee8,
0xe7f9ae8240e6c0702a3c8c227a72c1b1e2d0301402e9a9caa6842930dfb8b4f5528d5182b775d811,
0x510b3028001344c1399801c001284965806003a2e710c43590258945b0050000100a6b9c278ec409,
0x52e0510e6ed15ef94e7903c00144506680c0031fbd5dbb3949803441184564c0b0000728a8cb713d,
0xaf5eb050005658d75ca2d80120019b668ab04400e8b9c4310d66e252ac0ca3007d81d7261575b192,
0x2d56603c008980f4d71e03c00b12c71a6b3226260b2b94d52c66f19d7e252ac980328c55d4b8166e,
0xd8223888fd0280075d4976f1f87e1e014050001477c71b255d88e0376c0fc7e1f879184d6dcb7607,
0x5c050004f0300c00223889948849a64c46d1200b3889c64a052eba7fc180021f87918640966580a,
0x77c060157602b1f02eb376c2c19d490636001e89a302bb4c0cc642622683b3b7809e000f43ecf2de,
0x8000bd800728a8c5125703c0010c426480b002c1c7fb811f5bd1043108446480a0000f8f227b06c7,
0xa010753600d104511993028000195d03c0a03c00b72dd054170022666d88149deb76ad9453995344,
0xd8055a30070600011b1e29c0c2ae8c5d40781e53d818c26205b466e77418002c102b1fee13ad8a34,
0x8034411f1e29cab6314b816539ba7b774070000b5674429c47c781b0013a5e634a0018d120002d4d,
0x88e038e29805d1803c4b02a2666e2506007a300cc7847d120002f6028d2e564050000781f602601b,
0xfe83bac75f02b61bc070000100a6b9c278ec409e7f9ae8240e6c04e8b9c4310d016958f0141c674,
0x75aad02d69bce5102c008d0c7a00bc337583415929cd6c640b0002933758028002a4a3662a213689,
0xc480f0b0e8c66eb04440142e501c00aceb62e46f6c00f000a735b1ec641331ead5a6f39440c00192,
0x9f80c0003c102db3c3048080f0015752e057666e02c0001f602600b1fed32200c5163431e7da00bc
]

private def ch_1_2 : List Nat := [
0x2768cc785029c1101c002600c5347fb4c2922033a271b04ead02cabc642cada6403ee595d8d81853,
0xa563c216c41c6a488e38a4a98d8bb8b06264d59b8945201d3a5e63431e7da00bc033602a4a36604d,
0x29d57ddd0740003014958140023a8da325001b00237c1c18002d1b50a10500055d4b2700c001f1,
0x5069e944220001f6604d2889da268c6595c0a6b97763b0e0dca01d36301b95a76080002849c5cc1f,
0x778482699311b44042dd03a7da0038ac2b909029a2714818228edcb9f8e03ef78a06f5acce703800,
0xddccaa4e98b4c0675d1b03a1f879374f966372b988c29a27601340e0031f08360d7223889805f594,
0x134316596c88d3ddd9de2535b061cb8b297a70190722fd0e840e602b5c100015d5263c89ec1b1e95,
0x23c89ec1a55ed76eafae71f7942c0e0dc0bab6a028387e1e461b0c51456411b3bcdaa26d325951,
0x1344c660200021f879184d5908ec96659de2893d5101c72e948e29899c179fa0205c008b22fa701c,
0x822666d882a4a26609ec78ab2998b04000b071f76c9ea56a4a8a38a603708289cec3f08f1408000,
0x55d4b5c81110d32d135894ed17766e8168902ab91e5b0da295a92eb8e2980fc88a8817000101c417,
0xae4bc2286ab96eb10025002d1b51dd426059c422002f35a65108000c7f1e8999b62225148982aca6,
0xb022002252600b2ac2295a6609426ac31997b3872aeb6f440b940b0002c22ab6b946f102eb09800,
0x8e29808ac18999bab452082349f68002e8902b211aaeb0fea2d548802c000dfb8d6362336b9bd6b3,
0x8ee1d2589465ad151d6c77a5375f44a56a4bcc438e2988bc15a329495e565c80b0001776c13a56a4,
0x2e3c89ec1a55ed76eb9c7cdc87e1e5159046c965456c88c94d80060007188f6002e1f879184d590,
0x3806b12c789e2658469acd3566d2c0b089ae75fc65ed334982ae9555e38a60a90d7580180001810,
0xa56a48e292a622f8b13566c6d08ac114b0b02c00b1069acc2cae5ed33695d6238a603501c00e7007,
0x2899604000d800702ddf7b5dbda1d7ae5b01e40e87e1e640962516c02c00c7f1e89811620a603800,
0x66d60778a2c2c1514b09c7c9e0380077ded76f68ae40e6c0790380087e1e4d5908bc1c25aa44f5df,
0x77b0b02c0002c0eb12c71a75face260b0894d59bc64a9260ab55c0b0001003a95a9238a4a988be2c,
0xd1824a001ba36766ea667fe6c03800ede2302d5d7c695a923821692a62c48bf628b19bee2c158052,
0x2242ba27192968d9ba050380007d982889d6594857193774498ecd9115d3e9dacd13a616db07f4ba,
0xa4e9803a1f8793e6416688c96d81962880e0031f03b6088e22601945f621268e05cf78776f5acc2c,
0x6411b36ad3259515b03165a2325376d6dded80182893d072844e6099739501800524ca75d1bdded3,
0x28d9da909980b00006e91c57400b8f227b06c7a55df039ed76eafae71f794383728087e1e70545,
0x8dc0e0004ce71c5704105040e8b2928dc110001c3113d308a2d19502e81000139971e4e56848240e,
0x7c007b5dbabeb9c7de50b0dcada1f6c0ef5141b0028902e0505c009b8039b26600c005040e8b292,
0x329d7dded3a4f6083a236c8fd34cd8c7d5f56c9a0980006d4975d1bdde93d82236017d23e0f77a7e,
0x1f02c17e7026525ed76eafae71f7942c0b838372b3a021f879c1c51595a0c486ececb01e07800,
0x88cdcae49dd5c290c80bc54a1839b23606e56c28001ed76eafae71f7942e3721f879c1c516804027,
0xd28d9da660a0002860e271b256cd80d0004f4d9277a76b136e98106c1fd0c80087e1e3f5374f563,
0xa6b3ae4dc4de1fc7ef5b3a150528c13153861805f4a207800a2b9c09d49329d7dded3a4e980a31f,
0x8541a0528c13153860398b29c067466e81400160600a20e4008edcb0701e0a01706d493291bb4c2b,
0x9da660640005c1b524ca75d1bdded3a4e985d82b0a42daceb9c5038372804dc1887dcbc7ef5b3b78,
0x87e1ec51685151b36ad30c776044110014932b77b4e930d20ec7db287cd84dd5b372b933c1a0028d,
0xabeb9c7de53721f879c15151b36ad30c7760380e00014a28192841a7b5db06eafae689c7de50b8dc,
0x501706d49329d7b4f600a6b988838a030707dcb04400a2b9c065c50394975c26d8222050007b5db,
0xc6ca70ced35347f05000261d557c038601a0014f51e1876403050008f227b06c7a55df7d00307811,
0x7800b4f581fccdae7620b2b3bd41b0015d4e9f131d2787e958e0858d298a03622f3b8b041a0531e,
0x77aadc2c2007c0000ddd7567b51c1e205ebc56b198de3ae2bf9782caf41e002afae65b0b2b6ad263,
0xa300d0980053d53774d3839b205e05a303fa0c0dbafc009800028cd20689d631b054888d14529d88,
0xb4f5806c2f4cb1b5650107800222a209924261d50695960d272948aa022c1fa8d8d1c5ab79c08205,
0x7d3beda2b9620036c02cad8a61e4123be1b02c1e00295a9238a4a9807a1807eb9c842cacef5d8826,
0x22a808d1691866171c2094415bc41f00355d601b4c82a5661b54c987540b0643fc0c1b0031e079df,
0x1dd75547098008601b222a207d59f154549234a014f54ddd838d36c8178168c0fc16bac1b00079,
0x86cef02c22002980881e0001e76c1349695a92ad8e2980980306c0aa24170579cc2c1b002b906c1b,
0x56ebbcedbe0c6c1fa9499e7e81a024f414002264d41b0781b001f4efb6875eb900db00b2b61e559,
0xa56a48e29806ec107837ee2d387e1e4d758d8a3b8bccdae4850da807142c0b8d20aab30c1680873b,
0xce89c6c15275dac2d8dab66795c0fb940f0008a29f1906c00d8014b1007575f1216950500005022,
0xe90150801b0015d4e9f131e1fa56a48e0858d292a62c49f680d88a32f3b8b06265e41b5347fb4c29,
0xaa6697ab40b400aeabd7ac2a000a3278d06231ec6f15778a229a340bc6fab544c49b096465e973b,
0x14830001de28aad5fe2c7179c128527fc20d12349f654c6d39022899443fb74f080830000037767b,
0x2868d9d819a295329656a31ffc7b45020300015f53ca90c1885815c29e2cc7b19715da31f9cab420,
0x53d53284330013222a80d5c2f0c00033481d5c7f06ea2564303581f622ad7781b002b00b6180c1dd,
0x6eb9c84300bfc55163431e7da0188778a2ab58d99dc795e8c0941506c0027901222d3c6c2f0bc00,
0xa881f07c00abf210bea2094d607d88ab5de09400567c5515246c2340cc63c6e1849403098250035b,
0xa32788819588c6f3b77a34056adc2c200c0003588aa01888d1deab41f22065cec15c2c2007c00,
0x126567fe8c29744c7808020000b2b3adaf5d88252046f6c01f0c159515248d033c6e18494030981f,
0xbd6b30b089ac2b9c642d86033069d5284a5a34080001b07eb0ae42d860332601a7541d28419a2a8d,
0x512590663406815c26f1944190030b0801a0027da00e7091afc539c0fe891301900226023b8d8b5b,
0x216f5acc1300c2c22467ac218c6433855594ae8d0662f7179c13017cec3f08f1402000622ad288a6,
0xbcd651041300008efb6876c22ae7186c35b0bc79ee3c502000a9008b071f0dfb827925d8b5ba8826,
0xdfb8d8b5b08aa48bdc5e7013a273b08c21acf140b2b0ae43f0b6a28621b0cd3c25008000151304d,
0x62c1300008a55f4efb68ae4036c02cada181e4338555986cef02c0800238a4a980221f8793589ac1,
0xc56341bd696c065cec15bac4004d2b0661b00c2a04c00a355775419002e5be2297179c134501304f,
0x1300c0012b06a1857d838b1c5e704ca268c0fcf4036eb1bcf2c5703031d50300000c2a0680027b1b,
0x4ea2030194ad594907854ed486266ad006000a9031458d31b49578275da636ad99e5c6bf9c1428c,
0x15b401a3f047b7b82230500f022c4b1c69d7eb3ad6260882c226b0ae535a56a4207198e292a6035,
0x76ac41a6b3530894ab19030000279fe6b9b01b9c430080000100a6b9c278ec409e7f9ae8240e6c04,
0x570927830c55b01bc16002b90b2b31a6f5778a2d8b0bee015c87090bc140001505a8c04c00779d6,
0xacc2c227190686fc540dc2c0c7581955128030000540da300d001b071fa51d3a6e9c1a001de28b0b,
0xc631fc7af589b626202f048a603400a563cedc0fa92238e292a622f8b1355801420416b12c71a75f,
0xae62376db07042cacc791a412c7ef589988163788e00da600d0021f879355a226b0410c502e04800,
0x2fa76b1f3e9a816c0107f40f0000e4dd49372b97a51bb4d660a52883c0ba11f303c00edc0fefb68,
0x23a4707a50400087e1e03e93a5f778b1495042703c0003c1c09d3d4dd494a20f372b97a6d30a4d9,
0xae4280a41704800775d95cc140002c0bab3a0ef5de0585439782661ca81200002ec409e7fa090005,
0xa4e985d81400c1202c290aeafae6b30e280bd418de05857397970030001702c3402c008ec1c0c812,
0xe566700c0075d1bd813e88c0f001db525d7d82238897d499735f09a02c0003f1f76d4975de9dded3,
0xc0bc7e1f8780f5454988c0e7b6b9d823b070dc0b87e4f5455a31436ad3308c4d5431d1a0f2ea7e,
0x2eb4602c00004029ae709e3b10279fe6ba09039b010056d0068f808e91c50423c89c11b06c7a55df,
0xacddb01c226c07902f1f899884996c61c9802c0087e1e4d56889a2f072c1e193d0b858c5150308c4,
0x2155d01c00c2ead05413a26809663419f13ad93a9841e029c7f00ef028007c7be75eafae55d7942c,
0x279fe6a40010056d0068f8087141000fb7b8223d800ba56a48e292a622f8b13550560029deb1007,
0x4029ae709e3b10279fe6ba090004015b401a3e023a47140301c0c7c40d00400004029ae709e3b1,
0x0
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1119 72 0x4000000000017f800000000002ff000000000000b6041401400000001440000041041000001898980108801d80008019000001c0c040001819911118181884860808512442b0000000000000000000000000000000000000800000000001880080080000000000000880080000888002308001881c1480000000000000001000000000000000000000018000c180000010004890000480100000000480800000000c00001001001000001000024c00008450034828840800008800800000400000a202008080000202e80192802b8082811100020002800b00212b2a3018c000403c0000002002720000800003102238e3900000000000484800404b8a2c68510010001d9c91ef7cc0000000260259400000000080a00a6aa204cc09033604cc0001040002eeaeeaee828e38e38effffbbbffc22cb2830fcefed0c10830c33ffccfcfff9008098a18002038628a38c38a20feeeeeecc8ccc88cf7d73cd5ce510359600141149047fffffff7ff700000000000000000000000000020000000200800000000000020000c002300000000000000000000000000040e10c0082000800830010830c20c3882043789ec8c0888eccdececec880e000880cfcd4deee066cc0c06644240260c4299ff1f99998c6c004084ee8cc8ecceedcc8cc804888cee008084a0000017771771f9ffffffd771feffde7
      ((0, Nat.shiftLeft 1 133) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0xaa0683d12480c16261c1d5da2dd8765dec9426236c2219821902c0002b6ae2b80014952d5e3bebf,
0x7a1f0b02c0001e1769cf82d8983c2ab08004050e4a9c4735e8b00d373dec78597b04008220b71c70,
0x902c0001c774208b1000b006b7420f409cd789e80b2541d87759ec30020882dc70aa0f40989711cd,
0x61e40086c50020b1bc700aa0683d204c1891d6c0749e177997305ec8726236cb761df1941b208821,
0x43ac10b0c4872542dec0001d21ccdc81a0f1ad0447d34630b91d40377a5065cc47b21c08866988db,
0x635eeb04001dcb778a1c19d0e310d37b1e165ec1001d33bec440915711cd789e8b02c54c6c31ae0f,
0x6b73e0583dc7b05ca31d20449b67b98061e61a1191785da632c100102456c19503520de5481b2,
0x1c46c9e594c22b1c00b0d8d7b9b6416c5455313d6c6001ca31e06b1400481126d9ee60187986c3,
0x6300377997b2000b050145210646c671e058398a729ee6dac742d0f6d1fd30a1c18d86989f065ec1,
0x7bc7187052988795429e679f96d01318e38b240071d8a7b9b6b1d0b43db47f4c218e6205a2e3711f,
0x7b19165e1db24007b9b66c9e54807eb25de8758c6199147e69370ab8bac9001e100d8c7840065dec,
0x248a0a62cb0018061e1c985914461d312ca002c17487381a0f7286bb2102455e1b258d61e1cb0c27,
0x19883942cd0007e2ca9e7c413795b2b300047d11370ab2f216940662d4214822eae47e85eb7246b5,
0x7c6266c9e504ece001977b1ef1c61c988b71e645b2c6f826cd4807e2cacca79f1895b46f238b2c00,
0xb2c0040915712cab2dde8758c619918711f98669370ab17aceb34f72e930b28004822e1f8c56f29e,
0xb4400acd63b4000248a0a62cf001de87586b3800712c76f25376df1198c266262894212c9fd14123,
0x7ee6d1487d796170399126a980f83f502d30011f446cf618787eed2001921e66d2a51f446cf858bc,
0x988b218df967ece6919eb42aaa9eabaa2adaa4ea3a4e8b451865625b4d1f446d2858bcb2000630a9,
0x65da47be62700637e59f67ad0b4aca001d21ce0683de172aca71d8ab220a6facb79d0f30998871ef,
0x3a19e7ec5293c40b4e25652002ad41b445046141001ee8ddb65040010440504400011f4460c2f216,
0x1c78160a8387b729e743cc2b298c2cdd852aaaa9d977bc4baaea8989c0ab6a92c8637e5fd3a8e9,
0x82a0e72ac7b2deeb2800b29c75060583a1c728c243d4100102415ca819b60a8c67ba14705ef65eca,
0x4460c2f21665e50988212d2cf52ace000c447d11830c865dec0a60b09e542e9204c0f7b2c0071e05,
0x6d1e505c138ead1001bc89413795b276df1649a49b564aa81112c90aada593ead3a841492d10011f,
0xb4800b2e1c2dc79b3ace0018c318c481a1c761ca65def454a92dc79916cd4807e85e9e246d17b9b2,
0x2ca62661977cc0370003001014c4f6b500047d11832ce65dec369e8736c87a931686ce00112456c5,
0x71d8a816d1002ceb12cab3800b4acb870b7b3520b16ce632d400ec8b46ce001cd1c1e2825b276df1,
0x72a066dad47b9c17bd978321031ad40018061e1c984c44460c646d4001c4b3ad1b4acb61e1cb3800,
0x8160a839ca43de730a1c505148418665da4989f72c8637f5b66d12350400506c850400b4902415d3,
0x19530225a500f85c9369c454d6d3000a9b4e6d8959214118b38006d9b448ec8002ceb51c7b12d1,
0x67ed0aaaa7aaea8ab6a93a8e93a2c87b9f76f9c012dfb149e593c95b3a1b6466db4d362fc93a52ce,
0x649c17be6e65dbd786ce001c7b12058220a8387b624c11adca7610f79d97691ef988b218df97f59e,
0x82e152c192b4ec1a1214646c10007385197645ef86dc0b4c00b3ad24090574dcab16066d82a855ee,
0xaaaa7aaea8ab6a93a8453a4e81114311000b398db46d24090560187871d372a06839b69be613102a,
0x984c13120583e0d1dde27942a82d927343385ed39fc4450e14b0ac200197645ec86cd37194a50c00,
0x93ecc001ee6d1b27941704e3ab50001bc6b82ed3001e1769d874ace0018db46d24818061e1c6dacd,
0xb52256f2cc001db7c5f7692d500003318a983ed3b51bc89413b31e5829b22c1db529922766d10811,
0xb5800630c4872ce65def98accb3000b12cab2800b48792decd4807eb1617a7accb55b2789e573413,
0x19445d22644c898654178777943304e9eb5c001e4b7b35201fa9eb51bc8959404de545db261ad5,
0x6c877b558983e540b2d6002d72ded6b36c5482d60021c3060fb5e256f1ee6d9b2795200d4ba952d7,
0x7c650684c5988217e6cf6799f58c03001d3735e26c8777c6cd1ca1c4800361803002d674dcd789e8,
0x73c03001977b1efb59c086c03b5c792decd915201fac585e9e246d46f22565013795226c8bc859db,
0x2f2cf85ac1001e1b39898160f6082a82d5973d6300141b05c4b0acab4acc00de1b398983c2a82e14,
0x6799f04d20b407e2ca178260a0a83883cb0566737486b02e1ba88681ea6a93c9501e98a508e1f10a,
0x6f225a380083e540d6c1001db7c5ee691bc64a25b04291c4c5a3a8e0021c988792dc637e5fdb3645,
0xa7ad46f2c2795b276df1662cc0001704e26b08007b1efa39b66c9e54807e2eac13061c1e69eb5013,
0xad68e0019e66dfcb600025493a52d7001db7c5ee661db0020583c737b55960ad6000792decd4807e,
0x2ddd21cc6b81a0bb364586dca4807e1c217a389176db279422940bc488bfb61fb1e864922b9b5eb8,
0xb0ad9001cab160648081796cd1dc81001db6d9b2795202eac1624c1871f2b32cc002d6624c1871ed,
0xb04c187079a7ad4b09bcb30007c6d53158983e620aa092cada001b6b35f17b8772dde5870807f5bc,
0xb4881a3acc735e27a1b21ded56260f9502ca3800b5a8e626d37b68e002cc7bed94807e2eada6c9e5,
0xb78001144147add0016faf6dc000e57e59e67d6fb6c006097caceb9ad6b8b68007b55960acc002ca,
0x485b553d523c6e1001b36b54fb800060cb830d0d419c86cdad7eadf0011e4857b341b36b5587e9c5,
0x758c3b7d0d560d4b7c00425212917d8e565002e0b84f16d5092e1ab5314c0016553d523c4f100135,
0x2b9ae8b0af26cb72d8489363399c892dfb791e0fd7b342a578dba6fd96436a50017d115fa5b95b,
0x694c89d4c001a9595b369e93a417a6b6a5ae2b524922b797d1164156da22e1e9904004f11e3e2de,
0x73deca7a7f86c316868c05ec204c0b0165192ada906aaaceb5ae2b9aeabcb719e666d87e5fca687f,
0xb4520b48816d86620ce1b3616601878721194c77789e5984c13120fb31cd0920982c3385d92b5871,
0x481cd6dad97bddba3800636d1482d2198833861661e53609c68021e666925e892ad64100163a398d,
0x789e58e9cd04e2e7c8dcb64006f1987c5b279435b0a067c82237247b6400248a0a5ea5000772e9e2,
0xdd0a0011748999a96160d21ca447925692a7a5b5e5a17b6d97b26234e082c2d900016b65f66c9b4,
0x2409a7b50aa44e4314347c6506c9e27942208606839cd9bc2a8260b7185e158d380e9a6d0558fe3e,
0x781c68220a839cf725ed849840aa144280067ad87e5fc906cab4881a3acd915201fa17246b5b657e,
0x3e8c218d729899858c0058e07781c68220a839cf725ed849840aa14530007114c572bb55abaae10a,
0x6722e8b48c48a0061163001d372ac581a0e0aa0b71cd3481b6395f590400b3205839ca4090f79ec4,
0x7b1f56628e002058206b904005715667ad87e5fc58e414090f79dc7b1208828e573cd37b10b05851,
0x2da93c1ea61795eab5a380058e8e7b6cc8158958c00905c74090574dcab16066d82a82dee854d3,
0xae0c1310739521b9d42e85da102c0aa3ad97e47f7eed866522a4892aceb558c00678195be9a66ad9,
0xb4520b49026d883384e7859e560187871d372a0683a0d9be610aa0982ecc2c19273cd37b2b955a7f,
0x71d02415ca819b60aa0961512835809bcb055873a1275685c1b6d5d4219a671fca7419a380058d8d,
0x6258f7295c5b10f679f918c517b26209eda0028e8220e904d37b1ca5710243d9e7e4fa1456ca3800,
0x8220b769c60aa0f81d8976800785e0780008220b71c2a8190272adf0014c58e8e7b559b32058220e,
0x84800a3613a21a478400781da761e181d8282a0e611c9852120a9da0018c6260f8502a78400749cf,
0x7f41b7fa127c4b248123b11ee141bc896120018548123b12d18495d141bc8961200058672888542a,
0xae8006953f4fc00b081193e140003d0f13f4fc00ae6ba514001244a12d4512c00712c794c66085f9,
0x6b222b8c00652254fe5125493a72e2001cd33de8500006443f0f9400f80067c637e6e1000b12c20a,
0x10a6d112170540f796e60004626a6da703eb94006c1ae7fae400154526c45080069c4350843001b0,
0x802147f603392ea002459301c8242aba400a6e9c26ae80013f944429b44685c1503de5b9c004fe51,
0x6f157615c48264691424bb400705577298581a090aaec0025110a6d055e50bae9bac005fae56f442,
0x7f603391e9002e78959410eea85e19ba2eb6a5a540d0964ca7295e99b5782a52f4a48e4bc00bb102,
0x20a988782fbb800baaecb9eeb00102456112459a53aea001d3705eeb9c005e492864449b5bd10a14,
0x2f164514875c0bc80078210702f1001f9a4434bc00053949509c7839b6b1d0b6b9b47e2ef000e4,
0x4b2f5002511026db9617055e50bae9bd0004fe511026d11a1703c15796f3002f2769914721d702f2,
0x5129c69d09418aa8999410ef70004811d4451000779f0702f6002511026d11a170bae9118006a5aa,
0x7f6f96a6160d21c989860861f91dc00b287be80040d09296f9002511026d11217055e50bae9be000,
0xa49995d1ad41935266f80017923a03405c0bf0008669b24afb002f65e6f78959410e9b1126d10214,
0x498a5b940047d11646f86953fbe9978959410efb1126d10214be5f87f5b56a616390348702fbf29c,
0x85af0bb99e7eeee0019410c43002f38959410ef4ba1a5b96196a6f99b4a94051423ae5002e524124,
0x4fe51bd2196a50928dba4b5ff5eee50017e26aeeb61fb149e50384ea6104392f40012e800a3425a9,
0xbcd7e865a911a9b5e514875c01180069c434262669417794461180065ee56443e452e8701a710e25,
0x5e6f78959410e9b5f9221126d852f96f5fd6a6160d21c87cbcb94004721d702e5002f1be2e5bcaf6,
0xa726d254a085a147e1fd944e40d21c6942fbe6926d5995d1ad4193526535002f2bd97c945a54fee5,
0xb8ae869c434ba2528d3f49a516ec955f2ee118004d5910f917b8935002e68959410d1748afb7a444,
0x8159eb61f9718e480126000d335a0b12c00aaaa7aaea8ab6a93a8e83a44b119dab95974d52f6443e,
0x465e90017b5f5104d4001f1b3a41fa6b52f0017b5f51e4b80012d4a54eba988293120982d4d61027,
0x66aee001c16f102ba0004090574c83552e6002d0544f0b9400775fa676e2000a36e935775fa4bd9d,
0xbe0008160f50e0b0a94300219a6da969d09bd0000bae9bcc00a4a8f0bef20015a55003bc40045611,
0xbf4001fc6298afc0015354071872d82f122bec004090574dca819540b06691efa0002b0ea1c80986,
0x601db6d9b27964205f02002e6b7d49c0400735c452f00001ec98871bfc00ae6bfbf8007b6cc81589,
0x40d2e69ede3e290a52046b4995b50d6ff040024691424c0c009aa63022f0be1e87354b551ca3b515,
0x89d206b0d7a2307001a9019038d57bc1800b96bcaf6bd0014e9599ac14004010d5ed96799e600109,
0x6fe0400308be2470885c7965f6c99fa2308002f00227d6b1b2796270883b91f08001cd7a2f80ec8d,
0x6e53a5d9333e309001b56bd4fc1000425036b4f858561001a56a50940f0469d7b3e29b81004c19e6,
0xa76ee669b697e5f00161c26f00227d6d9ae6e53a5d9333e309002f8c261197db6c24006719fa21b6,
0xb60bf80b01c0a5f55d5a1c1cd7a1201d65f00145711ca45703af54ec1d543b70881304c25fc0e2f8,
0x89e56ca7d846880219fa4702001e27a03a0edfc89d616adb153f0200065369e894024c040020922,
0x6158044b090026198c68c2000adab8bf6b9905827787134e0b0aa0672b0180a00c1302091cd94154,
0x6170948112b220d9fe6cc20e166823a4a9901961b8236484a42e2afac955ac70a001eeb51b6b5000,
0x9430b0006b3460fb5a548a02a825f219f0a870239b3097bad47f5b605a42c28003107f7f61b1f2d4,
0x80b0ac130a001eeb51fd6d81639242c30000a86f81a0f86dca3061c1a1159b1807b9b2789e509022,
0xd11f224a6413796e00ba9a06a3b3ed616c5ab53cfb001b553d526ad06674fb86129744fb00200,
0x8a2461d82e85cce344280140a02e1b8d21431007a50fb0006708e1c984c401a1b338fb80536670fb,
0x672ac001e27a228918760ba17338d10a0050280b86e34850c401e944a400ab30a391f97f4fb789e8,
0x1f224a64137942e85e9a02c1a93e3b4baddc29b16adfa759cb5c5290010940dad3e16dc280080536,
0x2e30d0002e85e9a4badd06b0a8edb16adfa759cb5c571000e47f52919c23872613100686cceab0d1,
0x3447c8a06708e1c98699310068d804c36513ec000cc2e7970e001717942004e17596dd6b6dec295b,
0x8359a6729a4d8563ec005405f3b70c61709481129be6c6d8e172a77bba119fe9ea480b3eda94a600,
0x4a40052d547110ac2e0982d4e1ae0fb5a547cb0e85cfb67ad83b1f97f20039203b518548112b20e1,
0xb230b0020f9502a8270e4a5573bc7759d29001295395142929000f3219ac32967b54de6169a4d856,
0x67ad87e5fc80037390dc89e034a4c1b4c6b8720b86c689b30b5254e601acb5529000ef61c7059ed5,
0x871363130b002d31ae0b4d870c3c0071145942bd1d94e8edacb55809b1403392086d858246fc2c00,
0x7fb11002e51c0b761d20942d5235fe175ac0de3bc4000806000dcdc1970b55ee53bc86c3e542dcba,
0xc41201948d808fb00149539c43f980b55ac6ca3b89cb694022195eb8099f2364090816c48000dc3b,
0x1c0bd48129002163edd3735e27a1158a1295430b344d582c2a1be0683e1b3061c1a26cc4712b9470,
0x7a1158a02c83cd13560b306d3871f286c259b1295254e3f980236d5909b205c167e5eb9019fc2c00,
0x40db33e14f54976739a086176001b153d526adcb8ee183fda05d8ff001a9695a742710001d3735e2,
0xc10ff58561000251a1e886c231f46f312178260b9169ea69851f01a4827f1980a91e94c43043fd09,
0x83dfd9de1b0a82c0d6097a07c33185a65209fc6691c068d80403e179169a02c1a93d616a57158400,
0xd60f306d38721b1a161001b25856100112456ec5c400600de9be6c72aee846925da1c984c13107f,
0x52d547110a3b54e58473b5a06306d3871ca191e586d156c8687da6c60161001f2c31716026c585e5,
0x208bc1d1e880e1b736d31be0f8254b552d60d5e57c9b2b51859fc1402a173ec005405f20a0080b0b,
0x584d58ec5d2d976940658093d23561000751d13d5d8008070f21961000fb5859eb61f9bc2000d21c,
0xae2fe719822c0fb71d57568ef735d0789e882e28c442a1bc7083e1b3058a871f66c967545ac89d9e,
0x6146c0001508273680001c17649c006a71042690a530a122a9434e811ca749e260f047002b3ad6b6,
0x81a0f3061cb5e489347a695fb8c1c67541711e16864740be2c6829eb09bc0156f5aa73235c748242,
0xa730b002d33120f950280ba17a509ac2c0055d49adab4860001d02c83d22b4dcb0006c3460b0a86f,
0x7b22865f117c96a8c1bc05da0b0a26a78090b64cc4800b7dc4c3c00380e4b3ecf0030b4891728092,
0x749cf719d582c2ac0e0683cc18730fc49024a90f731e8369ec65e185a98a661e7c4800735e27a0da,
0x4bb4c6f311ec82e1c9519774115408b7735e286228c2dc4c4246c4c004891728092a7310b3dfb,
0xb5e90a52486b5746cdfd07aff11c0c11c00368dc7b22865f117c86cc4c00c4d2245f1267999a9712,
0x82e4d0aa0fb5cbfc540069710425033e12b11c76950c11acbf1ead792314001fb73e0b0aa0f304bf,
0xaa0f304bfc56d7697109210940e901e8f86b5fb5d1d26cdfd07aff65f147cb13000d334628c5800,
0x1e9fb7492a731e2c55a5c410940e90a50f86b4a05d1b37f41ebfd97c51f2c4800735e27a313c5a0b,
0x66522c2ecfc4246712183bc772e97548136bbae45d400c4ad8c4d0243dd082cfa0aa0f304bfb5e48,
0x66912c4c005694badab4c480074f126318983e540aa0b34dcf741ec86d0265d79619cd78a8fc5a28,
0x83d2245e540aa0982ecf5e586c38d373deca3d97666a2c49c7ae6b8ad154c4d6342b170014e95457,
0x5c5809be842c31a00115bb9dba69800666cc68002ded2c64001bf0345f1024a9cc60005f18c62582,
0xc2c000b71b08e2891b0bc430b0031aad2b6ae15dae4b09b309b51e48cd9fc6c005514e6cb1a72ae7,
0x73c6b7b20f7ee54b5acf391f97f70e85df286cc487319c2de505c3104ec2a51a7485095f5ff8e5ba,
0x2da6d9eeb68006a9ee5c57ac6c0005c3104ec239e94551a76a9657ba7f61718001c4c620982cd3,
0xb7dca819cf1ac2a1ce097ee547cacf391fdc3a177061b3121cc61e50b698b69546ab1b7bad261f0b,
0x317c6ca0c730bc2c0065c467bf1d0019ea44c445d99a971c001228006f82dcfc6c002830b40905,
0x85f1760ab99d6b8706b4b6954c5c007edf2b3ce47f5c186ce21f2da312d75531893daa02c9e9ff17,
0x952b90aa0982f0eae1cfad21b55092b3d8642aa2a3f13c600040905b7dca819cf1ac2a1ce099530e,
0x69e5148509034095f6267fe396eb170002ac0e0fc40c12fe94c7c0086dfbb3f1e0017c6318960a0f,
0x257d7fe396eb1a0002dc6b18000a0c5dc4c631f82dcf1adfbc7ad63907d7f617311f21f294b5f10,
0xa507c7e29ec7d209798567d9c8ff18000e738515c7c004825ebb59f6723fbb400c41a724e5148509,
0xbb400ad2b6ae15dae4b09b3097b9aa699ac97a2967eed7e23f1f1a8a52ed0015453b18794178db1a,
0x311ec83e0982e1c952d673cd1c5823c670e2e6177c9fb26a91bb7181e29e1f294b5f109440d8db1a,
0x2f0d946360021c1e29e1f2d7c62940280c8d9bcb5185b227f1e000c425103636c6b180004bb4c6f,
0x8da6ca64688d800b51bc7062976dac9dc005c585c2520b2215c20e1669a164806b66779fe369bc05,
0x5c5855e920b22153859aa487800154538781fdf97f47c9dd7161709482c8857083859a68592a4ad9,
0x7b9e46a9ac8ec3b8b8167e63367c7800171617095e9209b26f6c06872a8fbba77000783b47f7f70c,
0x789e5088249430d0020f952d60aa0982f0e85cd373f167b1fb80a1b19e36ad2b6ae15dae4b01e277,
0x1ead79230d0030d82dcf1ae1b9507842ad22e954482b46aab6ae215515a1af2dc1e0000ab0381b14,
0x7c87840905729c181ada0aa09552b46aab87bab9c24b09bc78001c4bb4781e00074ad67ecc11acbf,
0x9d5ca455024294e9559a1e0001fd02415c1b687f0010a53a55c4d9aa89155c47f7f5c1b507f0030d,
0x6a6a85d71dc49c7c2ed8c5c785f18c6258283e54b5ab90aa0982f0eae1cfad21b5517961a1ca3c7f,
0x17cedc0648c330260204c2175001f21ced68186b82dcab7f0f42a7b6c9e27942408a501fc00aaaa7,
0x82d4e86c2ac0e0683dca45575c6f01369e854024679f994291089e56ca7d0480892175002d82fd50,
0xc6ed82fd50af60217d4e0ea48a4702022049a9750014b551c71fd75416da1fc00585c44287134c4b,
0x7a0d312e0b36870c6d3db62025bc8d8100071d4540961711cd7a07134c4b8720b918da86c680aa0f,
0x7420b0a86f1c20f629f679d3d67ad87e71b3920359ec84f4005416f67df93913d809b04f400585cd,
0x719822c2ff1fdd34f54e525c75d5027c961735e81ccda9ef1b6b2d88083b0ea271fc003be044090f,
0xdb35d2035c006a5a5425034acf84ac0086e026448d0ec3ac212089d8035dac7c575002b6ae2fe,
0xa22e11e000789e50902294175002c0735e27a14e36b1bb61945422513975748d79e5ac8ee3d0ecdb,
0x78aceb51fd977b2ff4987134e0b2c02a81a0fafefe7298971edfc3eb7454db552f1539756ca11,
0x4f1225117d650d1a722369d097fdba11000aceb5afefe551c7adf097b9b26d90581000779f07487f,
0x4094e3d5674f85e6ca9a8445767df9480e511000aaaa7aad79118447bda9aa2ad9aea93a8ce3a0e9,
0x2b9712b891ab4c4313a4c720a228bb400aceb5bfab8b000064708112b3afd50811c7665d3b0115,
0x6da75b9e15705906696f1100074dd0455023d53ebb56a862b61dcba1cab4545208a2eeb90d14d872,
0x85d1c439cf61a1c19de27a076112c0aa9795f28f666a21cb1271eb9ae2b4c4d54b487740905728c7,
0x4f8c520c0053a55a199a1e000416e66d94e9568666872002161e07f6318960a0f9502a1ce0982f0e,
0x82de87951c439795f1868728f20dd3735d0408830031271eb9ae2b455072711b21e2d220c813d520,
0x735904a9cc86cbc48ad82fed77ee481e927001d286cbc48ad8c35900007f6258283ed6b002a0b035,
0xc2ade3e1b31297d90d90001a9c410940cf811c47001c7c4a1874dd082cef0a86f83d277a1893061c,
0x79fd641b527106264d93f5165d0bb6765d95c59880006b5743f4f84344a2715b440bb2700042503,
0x236e37f8178c31188e280269c880167e5fd641b527106120993f56d5a116674592ee5d64000bfe20,
0x5d0bb6765d95c5912000059f9a609c41848264fd5b5684599d164bb97448002292d88ea4b0566a5b,
0x1fe8f62c2d88e05e928c305c462812109b79ad5f63c120006d448bfc1e7e69827106264d93f516,
0x1b00042503b79a73e17da41ad8f1740edb38c29e6809900190016e89cc482343b482306141790848,
0x6b6945d0fd3e1a2434a756cbb4417d1b9e31b8004825b2259aa69a091180616835a0007b228c446c,
0x27106364aa3f5585d19d165e3401812a800012231b906364a778da3675741b8005f578458a7001a7,
0x8c244c458098caabfc1e7e46ea4a98c149c418d93f574675e395d811650012000059f91ba92a6305,
0xc542f4a4257ca48696181eb0f7ec47865c6756b9ae2b45386c35e886c9ac120996d568235fe8b017,
0x211a22e167df99885104a7d1640074d15409cd789e81d02c72e0683ed8c58bf82cc1b4e1cc36d7,
0x71a0bb7f0fae42a81a0fc0eb8728c12fda511eb4b5e4e552481d10a538596c9ac789cc8f63b0ec47,
0x1b000b56ee616f24806691da91b2450b86785e361b8002392b1b0003046b2fc7ab5e48164007edcf,
0x93d9f025f5891850352091c661b00086c6e72ae7706ec5c67f482151999a91ef21b2459282e85c0b,
0xa787cb5e9493c098900d94a472445c4805c00154539b21b0c41f61c85c2f26a9ebc0e21f2d7a5255,
0x9bdca1b0001b2b4adab8576b92c05f1721b9ddee6c9b07922e059f98cd9f170003107d872170bc9a,
0x11c007105cb490a552b4adab8ae5452c05faf2dc1b21b3107d872172f4b7482452445c001a13fa60,
0x2085983c2a0b0358260b7a1e573cd3345ec8085c40905729c1326da575546c2b47bab8c26b99bcb0,
0x5b15d3b04800241111271231211f1b208c8870bc45c6f82dcf7ed9ebc09a2821911c00b630d7c847,
0xdc2d6471b0008260b73cd37b203b0850795366c98576c5c0009123d121640040905729c1818c9,
0x71a081b800282199489a45d99bc88e16554538ec5b1c1ba2341702a8186ca36c76c9e57181380c5c,
0xbc859171d3735e84542c368dc8a31189c7a539e16b0480010a61d51b55ac1e800171544285c001cf,
0x2485989d178787aae94e3b1acb568d6002a8266c614cf48059002f00d04887095282199489a45d99,
0x5510a538ec5b1c1ba115b09e5379b2bbaa5a6917158888245c001d3735e845646368dcc4228a7311,
0x48858a0a443285c7aad0594090574dc1552da120007105917059002b6ae145aed6c574ec1e800,
0x9489126400172160d21c61ed56c9ac5445c00059545b2b558787999a945c001ac32ad5a958787859,
0x7b22805b1189c5cad2b6264a01649c6aad55e987a5e1e66448001208b58d2700085a19bc07525520,
0x368dc231ec62a2805ad5c45a689e4d6b0958b6f0859aa1640012312861d345502735e27a0da3708c,
0x1d3741cd82de27a02a83cda3718a8a2d5c45b289d516b05c002b4ad87a569d3741cd82de80aa0f,
0xb107a7120882a0e94eb434dec7294ebbd42059db3b0666156c48dbc14226164001645cc495442859,
0x1d5f62310b8b5ae25400c495458c9c0021871ec41eadf83ab434dec72aef509dba389900059861c7,
0x7d4950005926495c489c1eab41640074dd08220b43cb00aa0f308fa9898aa441679c95282166624e,
0xa9517360b382447002068382a8260b2c0d39bdf5c249900102415d3c487ab7eb434c9c551b6a38e5,
0x1ba0039203164487bdf20588b371e889c95737121eab45510a539ac3b16c145bc8985046cca2646c,
0x45c348718614000559823b20882a0e94ec75b0d37b066145f548185120007b4475715667ad87e5fc,
0xaa0b0d5e5ae5cfae21bad1865e554a3db21e0480019eb61f9141561eab45514e120480024163044,
0x5e599a9616bc85900159bf6cc8295c6119eb611748979666a585af2140001215c9058c6260f11182,
0xbc848409d3c4ab9ae2b45507211c0073712712b9122b842ab4550480015c5599eb61828298445d22,
0xae2e7ad1b655050001124c0f712000768475f050166416318983c446082a82d270b1e873e1b5e586,
0x67095002138542a1c8004090574f1272a060a87382448614505fe6f2c9087d5a86d95416400ae675,
0x7290f30895ad2b6574996a9a842c9c001db614726699f7f118670990014ebbddb614726699f7f118,
0x18c47d115e5868728f32071859ec2829c1649c74ec47420b43e180aa0f308aa0031271e0582a0e,
0x2f496001e0841d22fc007e69125a4807a62048bb85e19050a0bd681411a53364d2f4002680aa04bb,
0x730bd002b4ad96a259f66dcbd6799f5bc96000aa5719e7e69125a4807a62048bb85c14a05849d1b7,
0x451014d999672f25448eb230380dc3324001bd1f444bc858a0b3e916799f7ed6f749987b101369e8,
0xb61f97f291364a03246cb54bd0010447e00268d83348870d149199923a9636400390a085a191b09a,
0x690962f4aa5715667a913251f268d82211466579a5896000a08586c451995e6f2324002f55c5599e,
0x7b186871bea710130a8169f107c509487036c9b16e577638f47fd19708a830d552f40043de730a1c,
0x6e577638f47fd19708c368d5578ca87468144ca6388005586f3bd768591f4456a6a6cf28092368dc,
0xbc216666a5324001bcef5da1647d116a6cf28092368dc7b1868729c404c269f107c509487036c9b1,
0x8a2d55731167ad836627a45ac30a3e324002f4e25719e3251f360885f9145e599a58bd000dc32514,
0x8a114b5501c44d95706f3bd7685b1e2809270e9c91b10324006785c89da6153033640047cd63606f,
0x7a0bd325561bcef5da1647d115aacf372b66f2d57cab46c951912c205df8b8dae48c96000c9368dc,
0x3555c7ee028a0c41f6170e89aa44c900114405313d4bd002c47420882e180a87081a0f62896735e2,
0x57156612093608845179666963240074c9640915735e82f5d23711f362093258c6115625800802d8,
0x55077c1495474aa00115121852e9dbc15b96a9a84e8e200120120480019e666a5bca16364006317e,
0x871c4a3cc81c6167b1a92829c69f104270391a4582467404a21ce06728e271e53088b5796b9ae2b4,
0xb1c667bad16155d48c72671fc67d1d600de66a82a4892858bc3221c388003251f445793655c2a986,
0x3e1e8730cc7ee6c6799936427a961923a9198a492ec0838800368ce9b0f800156ae671ae1bead154,
0x7e6a585a190d21c1b0bcbc1011e88ead25255063988bb020bb001c494c22794e22d4b419514404af,
0xbb445142ccbb000bb570c8858a024acfa71fbc41d2405c3732462ec002f0c8870c80019e664d9,
0x111450c4748733c19ea44a026a193c0007ec82392167e4a23ead13c1e75bd9f3c0005765667cfa,
0xae671ae1bead1543c0c885892364fe690fd7f2db5bd0b670bb001e7b4585bbc723f80067da45bcfd,
0xa71d2c4101731e8918da711c38a102416b9c46b88c2b439d542480071e058220a839ca3890f2ed56,
0x552fa710e2454bd3706c91cb42be6f24800728818194e0aa0915c61a68e20015c32216282cf249fb
]

private def ch_2_1 : List Nat := [
0x4545ea68ca53a3e2010000216866f0268f000092679997e6a585a19322f00d21c5587a2682fad048,
0x89cf02831ca45561e8322ccb115ab49bd54c25002054e3b1ac5b1d9b9def1459c46c5e1569a14400,
0x7e5e5728b3456b9ae2b4551b28450061f19b35db7c520bfcb21440053a8867d000019eb608b7e5fc,
0x4451436209748dc7a0514090572a063f0734955c2119e22e271440071051571fb1ccc481a1c390e6,
0x24ab46aab8b9eb9c24b19bc92001546d8e5b9d086170944a159bd9c2c54e55987870c4248002ec92,
0xc26b444a6f550e139db67961507217686d926a91248006948e242f42ec0067ad87e5fc3c200749f2,
0x6cae7384001ccb9452452ece100102415ca8182a8249257073310b9451f2704bb914aeae450ae185,
0x2f5d2802d8571fb2e47d85e4524092001ca8182a824e157156b60b11ea009beb4749cc78b09551f2,
0x709a000e157156b60b380114730bb918e1000b9914902ee174507d749fb802d838400249c438515,
0x728e1710ae43d56ae671312b86fab4550fe692db42c9a3f56f7f19c1440067ad8a460026a17731e2,
0x95e8735e74b19c394a154496000bb66579c0e961503989c92000bf25b122a8514111f249c782a0e,
0x4a5871a6a3a24268a0d77c63e6b0aa001d372b122680071f12861d37418a1c2891a518474c03e6a3,
0x435291a6a3a242643400538ec6b16c84598434003858753a886b100001f18f9ac38400c4a18735e8,
0xca1c452917245a89c54c0da542503bd0964550223caa4010d550e54d1203d88f001cd7a0d77b228,
0x819848242a248004111f6317e61217866098295c6a42a81a0f2688f782107248f0019eb61f97f092,
0x818203c000abd55ac4d900210248aa0019e7e49644579364960017e3c21728032a4496001e0831c9,
0xb8e2105cd9001aa6a13a440008267e2b41c85eb0116af43400c0e458267e2e2b23644585c2ec39e5,
0x88d9404f55dd8e3d1ff465c268d6978c41745133d000289c9932f385ea22e17d066b27fe5c365ba,
0x861cd789e86c50d0a8291c20683e28120c2c45d06291d7c67c935b26e5be441513299a216277ae6c,
0x2b43385eb0116af11c003d10243d12c3ec471e05271ec09cf400312861d082cc283c2a4480071312,
0x565ed23caa2595c631115e57f3218685a1ca3da9282cfa71a7c4109484f03d09a8182a8267e435e5,
0x258000180489a210440ba04110018515e9aba99a6c9eb23c0052d54590ed14400aaaa7aaea811c51,
0xba1723e090a8292260f8a29ac46ea3299ac15b29803004693c40966cdb56c509044005994f548f2,
0x4045d1da503c800121152f4c5634e67c6406c8a0002c451502121152f6bd711cd789e83995d94246,
0x6797f618e087261045493c90243dd082cc283c2a3d000735e2281d082c2a81a0f3098a7c5b290064,
0x3c5b5459b8a2cf96c5e50541785e3702c05931160010940cf93e4004b1626ad16002fd20a1683111,
0x34096ae374628ba05b4022a69881f9952756e3962d1600041128a344d270016585c1503de546000,
0x89c370364cbcde20900d0000d0262d8908c034007248b3706c7a29f89e2a091166a71069e4c42521,
0xbe9e4a4080528149c007b262368b491d29001a93e5a5c0c0d70ea649c004b0f93e400c0dc31529f,
0x1c13a06a60540d00127b228b4ada93e5a50361702c0a7b24c369e80900d002194a40a4ac0049e16,
0x3947b3019c9200d725165fdf680db4034004067a034f16d4f96c5e2794847301789e9f8b43723224,
0x1a46716742ce50dc005707a67ad87e5fc5254b391d082d530a87081a0f3098a8729179da459d36,
0x749012d9c3731e8940da2bc219b0840020982dd052d543f9c718e0539437bfd4e0598a8ba2d2307b,
0x2100067ad87e5fc3907b0aa0f2103779d8abbe131ec00539513098a870e579d861a10b691f66d203,
0x43c0d320843f99e1edf954ce403400540fd7e4e43f80079c840aa0982dd052cfe2100083d8abbe13,
0x1b16e4fe7a5ba69dff3f8005a62b709ad7fcfe000c0672993d000391f97f59e5718c3d07b00102,
0x191014f8f53d0006859aa3cf44d923236e37f804c0cfe25ae06d5b1424f4001a94b8fe4263c6b4fe,
0x3d4fe0018c20a164457f618e087261308293c9ec475f18a0120ca17059b2c4648a79516b2273d1eb,
0x7fa906c06d48d2c001a701d097fe268e5ba4ac006719b4d927001b56c5b34251600101a1cc24753e,
0x4c0008751c72531000fe685c939a1f900297b0120c83405a1785a28921a94b92b4b19c66d384c000,
0x789e8526cc0a87081a0f2aa7c6287b3d15c4c4e03f9c939a1f3091d7c5b2545eb901300c896a7916,
0x5505b7fac7509db63d8a6154e49c7249c007b27809d42002b3ad553146b6ae06574dd0b11cd8220b,
0x724a20b61f930c2c411d7c695379a666d5141dae3d538588008160882a0e7418426b121e9c4ad253,
0xa8d381b54c0014c840922480049ecc71f12861d3741cd82de20aa0683d31629995e4febca8fa4a16,
0x309237c5aa250007b47f58c000ab033fb00711c378b1277a1f5f97985cc20a69bbcaf34762825cf5,
0x85e45c389d001636117e8260a8642a81a0f71d31c4a18664bb5e54c3f9d07347062a9b7264d87c94,
0x9b8100fa982ec002ed919b840946526a532275845f97982a9b605c569dff27400779f070dc927606,
0x8249a8182a2500011aadab8ea7bea9ac0e83a5442751a8753181a0e651bb0aa0b71e2674016569be,
0x374df1905d475f18a29ec0cf5b2116546402583485b104b19b6b9384b000aaaa7aaea82ed6325184,
0x74c693f91d724c287d4c00163ad87a61209569570aa0683dd3734707898a4c4fe724d887d5330829,
0x8242a819316454c250001fdde7c153145c9819d082c2a55c006117f8260a986630aa0683dc75254b,
0x2b3ad55760a058220e7413152d545fc7ab1d91991be7b98f629604b00047d04252b3ad52c55d84,
0x839c9250006097c8220a839d061131489995e59bbca9585b1069da992521425c42b712ac2adab94c,
0x8220e741315fd79646646f95a712494fda5bdd4c001de7c1c6839c94b0002512caaaab531de7c1c6,
0x996f46a44d48626290bb000945714daaaa7119efaaea8ab6a93a8e83a54c47d042ec940012c6097c,
0x17f5e591a726198e6e6f8405315a71dc49253f696f753000741cd7a24d09616c414c001845fa19,
0x71f12861d3741cd82de80aa0f370fe5880011aad7bea93a8e83a54c5114c001114c606612090a966,
0x7260683aad0aa0b71ea93a9d03a0e9569446f1be9b9910f91a6522605810a6162001665315c58927,
0xaa0f309690014d1e94b525d37420b43c2a81a0f30a8787dc95a000aaaa7aaea8589de7c163701ef,
0x3b160002b65a186871695695471e05839ca43c843094e67df97f0e56710b5a00074dd0b120b43d49,
0x5a60b87c2a819c9a1d640014b71e0582a0e611ca47d0f580c287dc97510e591cc7a0ce5900053960,
0x5a14b55160b46ca5a00074dd0b120b5242a81a0f1a4fe475c930a1f5a0005a191986636194d591d0,
0x82de85242a83cdc308ef4f96a0014d2507a4c14b525d3741cd82de80aa0f370fe3f800986636194d,
0x5a94b551c7712058220a83ac794c277b1ca76c651998a6155048d4e1c85b7f99c16c0074dd0b11cd,
0x5900076c9963d3e59000552c776d8f6293e254fe002b3ad557598aa5fd645a1913f98c61a1c47d30,
0x195e5438fead2b6590c24753e3d4fe0015d591b2699ac91a450b8675c98f750f5792a24741a67e27,
0xa896a001a693408a71a848c756aa165a0004393e3d5640031271dc48160882a0e94c277b1ca088b5,
0x214ca7ae6c89d6a97075859a936710a729302248048307f4d90024d0229c69d21424d93640008019,
0x3f9d3742c47360b789e8861120a8291c20683dec6291d7c6286cb11591c9370b59f1be5a0f45459a,
0x366ce779f058ef6726068382a31a0b71d117419156a6e6f8d9001662a98c61a1c5fd795311fa3d99,
0xb061609decc400aa70c700251948a23f80016cf4aaaa7aacd9aa0f4000bf2a9d82a800588943d000,
0x92962001157c59a6c9b67943585a5e288277b24a02b10a714c000ba31e457c5a569af4551b279435,
0xd1e5a61b237a865b400928a285a4b0b035794667a9b266a865a0007b1f5029b27969c0d616c40a2,
0x9164ac38a285aa2208c7001545386185c575316209d685b40a7bdc15c9d43b6a253000a731085835,
0x7b972575a668457915e4c38eda88ed002069bc2a1ce0982cb29f98531d4cad2b67b972575a675057,
0x18457a89620023f09a9325d074e0f5530000a873825853b5545386115eeea89b2794e63b400ad2b6,
0x3b4005514ec16ee668a285a196d86c91e5b0d02b7b168a729825c4f41d723d56d0000a022815a000,
0x5302696a935a2980404f8ead401e21a0405530003b56dad2b6576ee669a6c0e09615e46c962794e6,
0x668ca58a097a8290e5ec3723f5327c5bd685b69813d4c0025b968a25bc005a29ca60070423a5b400,
0x5be0982c1a09dec8fc26a4f101b27e0140ab0a988a84f13c000e4365b5bcb522a5bc00886c25b400,
0x454bd2f40031dca724b5454ed2e98d31645941f1694820d1fd69af4551b26d87e6d1e2796a2b054c,
0xc4006c9b67943585a5ec419aa4d1b0c5f86b831000277d5b27943585b10a4c260c5f88fdae31c00,
0x85a4b0d02c0d6f079466a61ea06dfe3799c46ced00109484f03b40076686668c7000c70c5d9a199a,
0x5386185c573b55c664eca759b4e1ae671d93b40061a1ca3c3191646928679f80b7bc0aa71a73b5a9,
0xa4ab437954248002f49a81a6f0aa0982d8447c48b14b2614edad2b67b9a69164ac3a172794c00154,
0x2749d000bd47c407295a6f2f7899a5136525300024b127114c60a0583a53625ca089e5571156647a,
0x9ba675129c69c43275825f20a610bb0f5bc9255a7103d002f7899a594a496a44d2b53c2ec00530bb,
0x24120c4420c000f4477c11c4397f5e4920f400c7446ab6ae7bdf04710eaa4eaac17f5e5913a0e9,
0xae5c46318687179ae28fad15420cbd47c9a2060612275a154e0aa0982d85b9cb20c5b278a4519c31,
0x4d6e22ec004252e6e9ff2740005810a604d0004d13146130006953fbdc920015911f125587f4710e,
0x6f5de875794f0007c11c5e53500245c0e09c382e819e5080bf0020c2fcaa76207630aa001ba28d19,
0x9b9282391146890865941322623800009d777dda2a8aa00128490a64a0006a44c13000768920fa6e,
0x4d43e9b840948fe6a44c41132298905e5de6ee26650a54dc920011a875946ee26240006953f2483e,
0xbcac002b05cd28000ac60e652b00025cfe4e4a60003e9b9bd77a1d5e43e0011a4709325e5124c00,
0x42521899ba291ff5f58b85cbf2b18983c2a0ce097941c0f80087c32a612860cac825190a9969a61a,
0x7c10e7fdbb5f58b85cbf2b1869a42a0ce097941c108004f03ea71a710c936466e109bd949de6a44c,
0x799246597b78ddd7443e00219bd1a96e8a37fd2d5ec4c001919b84094a516a44c4252129a266e8a4,
0xab6ae7bea93a8e83a5440f88e24a9c69c431091a47097944409b84d898901309d6d5a985af02ed06,
0xa833825e5070330017e1168110c0074959725d483a4a71dc3494420021d471667495910000c7446,
0x8728f27102414481649eb1427550786d846000bf0cc33001d34090f742c482d128702aa1d8611400,
0xae123ae5ae7f17f1626c1e000409051209e72ac555275538e7795c35885d1640091a4519c4c00186,
0x2559f7f0a126dae48c8e0021ca3e931e0280a00071dbe8160e09c9a8a10f330c22555dad0a126c99,
0x7949200156572873095d5b0ec240005657263ddb79c8e6195ca1c7a3b0c2ad14e238008728f3095d,
0xa040aa71a74850910eafac0adac6452e2b256d5c5aceb24c0085ef4694bf0ce062690271e0a0801c,
0xa72935a0263f90e238781e0005595c241991e8a2724fead21f5a0c2a5cfa240008728f2709900271,
0x61a1c09cc2256b4ae2b6ae55d5fc5867e6c79d8f5c86c1d1e8438cc238006a4936f89061a1ca3c99,
0x61899a700a0a27e0a0005595c2421f3095d5b0ec26c0070dd491972730900021694af25a199bc15c,
0x43c8e6a47824c2a6f828404a23f8425a12ea70994ad86059f95595c87c7a30ab45748467c280009b,
0x1cd684ad591357f98478001565717f6647a9beb42c954539086d8577669d67042001c78160a8389a,
0x3f84c27859552e76d846001a7485095f4781417f984465a12b1344600251118f09f85902c46000fe,
0x69d2142443abc78142b02b44c3c043000a21ce4a564adac07800101494fc1640011a9c029689fa51,
0x61a1ca3d991644385a520b03420afa7e56891e98ad01dae2b69beb924019a8828001a911a8102a9c,
0x10c008582c0d2fa7e647ad066ad9e4575ee6699fb911b0cc000a1024144872a06b142a0ce0961442,
0xaa096144261a1ca3c33c429c02a7e1cc505fe6f2c90810eb6ad154539b67d4c709c420015d7bae4,
0x1d1e8438cc0a0006a710a704328554211b6395f976d9f6294e10c0042cf910c0040905121ca81ac5,
0x109c78160a8389a43c4385af26655c61a1c308270d1f9256b4ae2b6ae55d5fd9f161e79b18f5c86c,
0x71e0583989269565710f6647abca16ad084660429449b4390725d9ba5442001a510c420011f0a1a5,
0x6d1ae7e03d0003d0c4310017c92582b315620c42002df2497e0a17c1090272a0e60acc558830a000,
0xa601d9844f566b91ce06ae09a089e5ad1db6c9540f4006a4a24b909929ff269d676d105514e6d93a,
0x98443001dbba98d108002fe45c0c4285e095f91f120fe2e9855a29c69c3d85a4bbc9995718687034,
0x1180085af26655c61a1c10989b58420011f1209155043564741ce0691c9a089e5109b2108005fc4f,
0x82cb2614ed130004565a1e4f55396c671984e04c000465595c60a0e66653a54b566d2211800626d6,
0x6d9b2794ba8b8226f192942269a4347f6140f4005595c5fd99a3e92a559b41c4c72ac581a6f0aa09,
0xbd17e10b10a700a0304647c485a281288915504c61a1ca3d9910d599cc73372066149a76d1596b05,
0x82a0e268425595c251270a00061989a3cd9ae6b8ad154b1ddb6158a1c94e2559a47442000310f5a5,
0x5b442001d0b120882e180f559558831bd863be1c47d123713e0f4003d1820f400c48287103d71e05,
0xd02b81a4ca62287240b03b11a8a210604c001a569af45440a0159a32a9c135eb88b108583b0d1fd,
0xc425aa71681300063470314ba8267e7c5b210a463f81c85d68a71a7132166a5094850d108002082c,
0x7f7058a26c72458136092244f25d07a90f56b93810800a72935a0260c24813c006156a7ac4d000a2,
0x20efd1080047c482f4dc5657f98442861c4919a5bd2ea245b25459a2144c858820b0340ae0683df9,
0x1ea5011ab40893e5444ca1e1f0a9cf9f84c000278a0864d985315eb5b19813000631868728f66442,
0x9f81c152a61c2225b52023631030004f84d09cc58a1204d8a12195113400a1e1f0a9cf9f84d001c4,
0x30003f92225d9ba5446001a5c42f4a72950280c66d07488f53744c861871a6630384d37046169c9,
0x6100c91a517101c85e181a6630400e89846438f5151c388a1f0ec2789e219b01902c09a769c66c4d,
0x860b571250118009f84669710bd29c0284600246946e985d68a71a742521434460017c60a0882a0e,
0x695a772646ba61f710a225c29862a34e6281a58e09a639f24d0412b0300047c48288dc1182a1c206,
0x3000735e27a03d454425595c5fd99a3ef2a4a160b654379a9030bd118c95f98485e09bd29b0aa06,
0x1d3741cd408280018c55a78612090a4100002874c0c4090f115d0b120b44a1c0aa066195687dc9,
0x5fd990a60ba3ef2a4827816540b5e27942398c28c487a71eb45531f4171953a5e3b16c649c145423,
0xc400b30831080047c480f400616c50cee76a9b655033001c40c6d61cd1f1215910c310015657278,
0x7a115408bd0acdc9527ec38ba85e18615c491805bac916c94e669eb97817b8c28003120c50241433,
0x4c40c00179031ec7bc1008d868728f0a60982d9909e0583c4247c28741c7c480c0003d0c5d30a1e2,
0x6295048c725399e7f19c0a0001aefd08c005707a04000aaaa7aac47aa1630321d4704074959b320e,
0x3fd03349ce1aaa006800695a74250629dafb8a2f745c86fd580ac004451f035c4b1e537b86519985,
0x48e7f5399c7e1fc7f91667d9e47550378f56019a1f6179b292a680a0e9e8069cc8047ca402b54b04,
0x199e50690f2110b6902b679f97f0166714e62a2e90a2d2301a002d03f5fc6702b002c77b98562872,
0x88005514b71eb98160882a0e7281008c5b0a18c2ccc42c61c7c9ed45101988682d86f2ba4594c22,
0x4c21c3e0ef308b47c5b259ce43c828001ed170dc67901540651d85d940280014ab00230018c1bded,
0x80d0f211a47d967b20310002208c28626fd1b8424f4b0bfc2b0011147c5b034c8735e27a0286197f,
0x7345c7a17f369ec3e22807b1192227384c2a456802217a04140340060acc7196367ad87e6003905c,
0xa44629880804a48108007b228c4627384c2a44339d1b26b151100000500a85c330012245ce403553,
0x59c373962d9088c0dc0038cdda6843001cd789e88a040c45842ce27b55b26b151100003582954e7c,
0x451016657f335e27a0439962859f11396278dc5403b03a4804038007b4883611440599335e27a043,
0x8a0683c706295657031679f97f0427b0400596943c84a45a40cc376100e9f00804a4802000220d8,
0x4f437002b9042babf6d3bfd8c8146e12cfb048004090574d5452eda03800069d3742c48220b5242a,
0x6c8deb55878721e0c999a68562220911800545673cc450020f9502c108002e877481673dc4000241,
0x569d3735e27a1151198c5598460a0a048007b44b7b046b0156118001b8375719eb61f9800e437045,
0x3607081a0f54d20169c9391401d627412a332c43a261e099878a0e135c430019910c430000e04949,
0x74dcd789e8454bd10ded748d837209802d8570231ce062cc430018c5595c041848259eb61f95242a,
0x71022632097b4b1118bd4510172a062e66fc25ee6d9b2795200d4f6941342bc43000b31ce0611800,
0x6d82a825ee6141200008048434090574d5452db6ae410729ee08a09c24b19bc08000435514bae410,
0x5701067ad87e54939153370452f477742081080d628430014ab0156088005514b0683d4090572a06,
0x7e59e1180054c5110c0074dcd789e810c282f4dc7b5531ec650a000742c482d490aa0f0a18a0a000,
0xaa09615ee6c9e219e502d0af9bc46000dc1cde8818b594024825857b9b66c9e58b86405def54016,
0xa873824b2405857b9b2789e519c3594065085f97f55006dfe6d19b3b13813000320462f50172a06,
0x191506648ba3c06135856360953975c0c347f4045b6c26b27b13c007ba2e6d84d001ca206069bd4e,
0x7b9a16158d8268a53b03092ee9428f208347f4060115045a263c5a9696f940e356218155412001e5,
0x9edf26c9e51900e0011147c120f5c4119635fd8687308131152f4dc1cde881a0f2d46c94c4f6ca11,
0x48005514b06843040121ba411108386d822c00ebfd0a584d31c6fb82e1c17c2a81a0f1a24872a5f,
0x1b41485e9fa780b45a4c3c7100680090444608b00b07472e0fbfed8c5a0b305610de025254eb1307,
0x5fd829b0b407e53a68180680080ed545987870f10d03285b10a6a46060370002a1c1204da8b1d616,
0x52522390dc368ce7b0458a1b21df1110a27069d0172086081200115844de6868c06a0982c26a7c37,
0x8a26c09869a641a0001a04953bf55c67ad87e522390120011f0a01a0006e86c125701067999b61f9,
0x4c5494557f6641a4899b7f1fea743a066289b0261a6990a000194e094c1c1769a41d9b7f1fe0e819,
0x118003159f7e6910cc33001b21fa177c69a028c587e91724199bc3700182bf6058220a8395c041d0,
0x9bd408e84669dad13cd01312f8bde37219356046001034cdb913c006217d56e5964c4c001094e9b9,
0x280c58260b10a500ca177c4277b05da79b28a01641d16545ebc4426259ac66a27a65a9a68196726c,
0x194e020a164543d2f661398465254e71246940760ba1741e9e23e09044896659ba74110018d1c0ba,
0x41c8f8259422626a680515665130004b1826260511800ae16363011bf483044004451f16d7f61a1c,
0x9844f001f4bd9ef09e1c1a66b5940a69e94140007cdf1bd8c58718613c005254e71246940760ba17,
0x194e014c82370e68584c634702ea0982c429401c17617a79074587c6522613db2544966a4505fd86,
0x38053208e66f04c898ba6525041c5d13000aaaa7aaea80f83e0018c31a06779c9140004451f0f591,
0xaceb5ae2b60201204800118f4454bd1411147c3d3704c032b3ad553046b6044006443eacd5313c65,
0x4809614ccf3dda99ac0b13d9489965015ad9452eb762b13c00ab136836e413c00609898144c0000c,
0x74027816cb13d82140007c5b26ba408e01304c008160f109437182a0b30e85a172e8772de6886e02,
0x140001305130679989ac2c2532d1228f59413a2514400815432c26614400b948a4741361e1c0a60b,
0xf10c27c984ec2d000505254eb11c42291504d801451147d910f4c8194e098d8582650214890ba9a,
0x601b26b20299496a9c6514c82859a56a710aa2508890940c2d011ada6a9c8f3056217d56ea93a049,
0x6307d3112685e1c988b18242a0e20f0b6e52291d04d8704c005254eb11c4161152f64604e79700a9,
0x8885312400b948a475877c6406c83c0015054ed8bfcda4886f2c6090b400bf1f97f59e0e9fe45850,
0x7108a6b048942ee7c5858242e0e29a0b800630c449a1c988b18242a0f14953ac4160bda21c06b202,
0x7108a6b11594df12c18099811002e50f21c228293060b4744f7403c0002e3c83c8702e0014953ac4,
0x65eb37b1ef0b6fc04df97f5bc6783a7f916b0a2565049489171945320991382220b84c0f14953ac4,
0x11c3e0b400aceb508d4a65dec36871bfabf4891fadec4c5a411120b4542c83cdb624130001104b1d,
0xb40058c7f0f94a08c000b6b308d4a04d977b1ef36abf63126b10bd411c0802d8651508944e04c00,
0x74dcd7a02e0b8000040275ddc77ebe2a80c0f80c002b352abfb102d904446260f0b02e0011f2f4dc,
0x1cc4d9a4ab11c0083ac711c007b98045676b443e002411118983c2a1cc35825e547204647080f000,
0x825c743ac6a1604c25e27944819d4e2c9ee0d6500841d7f4e26d05546c1d0003e11dc7454bd0b580,
0x8260b71cd347d11404bc120b694185085fdb503c000230b9540f11f44591c218611dca81a0e0a873,
0xae708adc1d11d977b1efbfc713683c1304971c470020a8484c000bd454ab6004d1240081a0e0a873,
0x380e0019111c43c217f2bc7f94d97504c87b1c753a50369e845448092091785515c61a68470014a,
0xa0dbd081859f69eb2020000822f15045ed81300010c46905972c2ff1180047d1111c4700022ae2b6,
0x944f86dbb8f63b0ec20001919a9bd80af80ee2713c0084679b844e000171358008191c20200021b,
0x112b771c1dbc51565dec7bd4ebfc7134e1c82c3c0bc2a83d8913122b619454225139b26b1e514820,
0x8482f000bd139d26c9b67952014985542d4b62030bc001194a08c4b7b19709400038471194aae641,
0xae2b602163080000942f10c6f1fe0965cb1bfc2f0014aae4231be09add9700cc47beff5382f71e0e,
0x7be1c644b6989c12c54ac2204c25e5b51fd0d4219402500022ae2b603843630081fc0e000206302f,
0x5c0052ab9076b70740065dec7bdc1b9ed47f5b2794e405d53134da05c00630c6095f04510165cc4,
0x8000081ca81a0e0aa0982dc70382505c465281d65cd37b0170011f444486458505c1d10c7fc217f,
0x7482f36209610b12ce009bcda1242f0002d489172ac481358d0bc00b46ca0940034e0882cb00a662,
0x1e4cc2adefa7a9a41e2a059f96d057824d50e23f0580061209828d8608bd0ec0065ed87b1ef080bd,
0x586e60a0e876c76457f7ba6161c16000bd5982d47c487a1d222d916657f6347e87e6198dee134c5,
0x71e05308639882f0006e0959734dec094001fe1f60a05839ca4090f30825001c409481b482f1fc3b,
0x1fc5b59902646c5b0c1600197679ef7e42f72ac581a0e0a9c7416c36d9919fd14444a90bc004090f,
0x39de50954a81073a130864425000431cc7f451866457f984250014853443582bb516b705adf0942f,
0xf0004090f212e10bc000950216d4aae423add8cb2511bbd9161b080f825001ca81a0e0aa0971d05,
0x81a0e0a873825c7450b14143d6d9857b8030014abfc2f72a068382a1ce0971d144159139de5c2204,
0xc4652a411106b83dc70d5e50a87382502811caa1308644030002565c037bd4e0f043bfc2f729c1,
0x80e454c160012c60a0e4c5915fe6198c6905c000441308c1d630160015452c1600dc405c03002df,
0x82115740170019767ad87b1f949922080e454c1d002c471115059485356005d9767ad87b1f949922,
0x986631a41d0002d1fc3b05c005201308d8c0b81300016524175214a578ef058000454d0752c05d82,
0x8182a0b2090819b41d1a3745d6642347c3d194ba9401d000561829a08c007f1fe0e820001666457f,
0xb4da0ee0008c00188e498922800298258408c0016d152f41707553074005256008000075de7d1c9,
0x1cd789e8058130454d0801d65d9eb61ec7bdf908dd082c299886254cda3592204c002f5c008d53,
0x93023001017ddccb220307400700aba7e0345ac83c5a9c41a793009899189b5be4ae744ba1707c16,
0x75c0168167960389ec2b2036095be9b41585c0b0164c0580008c1507e740940085e9a1e68002c05,
0x14008de70b22a603c1f9942d0002d8dc25b22a60541f99415001be6566d8981585c0b0164c0b400,
0x665f94d81e188c092045394165fe631a4cc4a9c0168ab89c36055e50b5be6566d8980f85c0b0164c,
0x6f815014002299eb40160015067ad86645a7e60389ce5b20368dc2508de503c1f9d0150014d67ad8,
0x55d820140065da47b1ef988b0059f91895054c45b60d645d1f644da4a5e809005618680766a700ab,
0x77ebe2a80caceb500dd304d0243c84b11697421c8220b5242a1c20683d8a0154852abf00c000145b,
0xad4d0c45b0219eb61f90340800001009d7771dfaf8aa032b3ad4030894b03810014000040275ddc,
0x986941e9966c0d00001009d7771dfaf8aa032b3ad40308ab8ad80574ec47420882d490a87083d8a,
0xdd517ac337c6406b014a680d81a6f0b0197f25066c5d41c0d001c916a1f89c3409c19942289b05d,
0x6df904c007f99b41c5d374df91a92a6804018cb8880e0011f12065380e62e8706360982c429f942,
0xc18140030453d5221d1e484a52f96b554eb0240001c0902e178980f01c009300489a1401c0700021,
0x56d6e62dd67e81d0001656d6e2f9d6479fa62c1b000152f91e21d8b30e32058005ad553ac15002f9,
0x9201403c0485e4c02c0400226025a9051a59301b1283f105130500006d210741521d8b30e3206c00,
0x352580100006d0940c162f95b058006a70405000b754f54887479212f95f51ceb02c0001e9009830,
0x2487479212f809001585c0eb02400011f361e99098309201602e1703e260243f1051e44ca846593,
0x1dcde396119d250a79f16845d45987a290766e9909a4802c0953d5b5b92e3ba2f7e9587200900015,
0x89c09002289b0210258282a530641889c09000bd05c3d725536100e82a1f1908d0501e0ca17545b6,
0xa7d64a3272a2e92201fd01c0601c0005c3d54cdd37e9a03c0087e877240b00039024380a4d787100,
0x84674942926845d01a8a41c0466c040029d66d073d40f60a08828266112206953114401b8dc6d8de,
0x4813133c75859995fe6302c297b2289b007025f97f41982916608170f5530388d05013545b61dcde,
0x1009d7771dfaf8aa032b3ad40308ab6015d302102455cd789e8044125341058c200a87081a0f,
0x771dfaf8aa032b300c22015d302102455cd789e8044125356308004825842f56605d995fd5303406,
0x40275ddc77ebe2a80caceb500c22015d302102735e27a01258c0482584019530a00700001009d7,
0x5fc071ba1f09e28098d141e9f488f5068dc115646c880315fda868b4580a85e193c41cc424600400,
0xaf8aa032b3ad40308ab6015d302102455cd789e80441253563080048260b6100660a05839424c599
]

private def ch_2_2 : List Nat := [
0x1009d7771df
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1036 78 0x40000000000b7f800000000002ff0000000000001600000000000000000000000000000000080400008000080000000000000080000000080000000004080486080840e442b0008000200000000000000200208000000004c00000840040440040080000000000000cc0cc08840cc802308001891e14800000000000000000000000000000000000000100000100000010000410000000110000000440000040000000000000001010000000024c00008410820e28840a00000000000000000000a00000020000000020000200190002a38010028003800200003a001018c00042380000001011280000000000080000921000000000006060000063ca0d2810000000008808c86cc200008033031c40000000008080026aa2022404000a06640001082003bbbbbbb380001040042aaaaaaaa828220400ecceec0000800808eece6c66e8000008028000238e28e38838a20eeeeeece08888888c14b1451c41010000410c50491477677777f77700000000000000000000000000000000000000200000000000000000000000000000000020000000000000000008000000020200000818820a3883082800bcc04004c4c4e4c666c44000000004884ce0ceeec444c04046242422220224def4cc4ccc48e8084c8cc4cccc4cec6c4c4cc0484c68c00844480808457371735f8beffffd670bffffd3
      ((Nat.shiftLeft 1 137, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x16b49800804814a070700248c19e10120a6be4800202929afc1800912430b3050016b5957f3fb04,
0x8fdef731c06807748ec31bcd98e212a19a36fd2e862973a1b801ebaa8e9e06c0b0329309a629e42a,
0xc24001ce3fc21cf81e407db080011c955f483df643d2ec20005c305401c55a11c4ae16956aa1ce3c,
0x82e0f701a07d8773852e51cd41be93a181b0babac2c0081e407db0a00307c2307002145a2fbbfefc,
0x801c7001945f58340b0d001b801c05a7aa39800b03012052b4a0408c3000c29c54712b85a55aa9f4,
0xbf4561466071dd075113465d874ab402e942858e9a978689025d70e002f1bcaf3bd70d6c9fa3fdc7,
0xac00c02281c1c004b9471a0e81bcd98e212a0ab2ae9bf06e18a4c6d09a0b9e66235c2a8ab0ca5eff,
0x1df0e68e38906851bc251a0698351248d31390b81b5c23aab29e28b8a9b86e40701481abaa3a6260,
0x8e6411ddf147d2e700e8ae81ba2a966fda0862137b64400307c2d70c15c54712b85a55aa9ef701a0,
0x4c70e001e12208391647810f33161d88a5071b091ce3c8ff07911f8c2a557170700170911c5955f2,
0x79de061acd001d075113464a1779d89a9a265d75b35f5688008122476e2570f0f001c5876213c9c2,
0x71714001f17da3bc4c0081e40c2a3b7c70a002cdc45865b1e3c4800771de4671100194618ffc4000,
0x1715a3091a5afa1546690690002c90b14c25af6b146c500038c7351d4c6b1c38116e300f3876aa,
0xc2c2e876b205c05981a2419e0c4469001865b16f41906001af93d4c6a65070cd75ba621ec7547715,
0x23a2570b148f23f1a47938e4551c6f8e2860bf158121b3861268262a2cd76e14ca7b07316508822f,
0x6fe8ac200047e4ec4d8600069961afc1e0461cc5c3a551a4007e31347d2e445c07bdf482e0f9e4d4,
0x4b91124df483cd4382166828b6e1b95e6c37030b001cc93e526bcc573e557e308aa9688502c8f0b0,
0x81309850f3876fa6fe1271b0b962053148366255a29c52c23c8f83b68ecf4b8e8272b8c2c007e313,
0xba86c5400be96a1a469002ef24dd4742b3465d2c50005c56822245c2daf96313519ac69238c2c00,
0x9e4d41e4e391490741477511974abbaf09c55e1638612681bf02e8b6e179ab1c0314739423fac86f,
0xac49c914302eecac5800220f320e458749c716b85e4e86facfa281bc58007e3134452e7bdf482e0f,
0x92308c2c69bbf15961af1ce3c8fe04814c594198957164b931362126f979715c28870800316881c6,
0x87621bc1b8bcaf380e5570ef5681980d83491647a2ed1751d2465307419d899ee9e27909ad100300,
0x3cd71386126fd8c6e1bea2e1668315001cc43e525c5c6874f3c2c0095dcc72a529516a5e6ef719cf,
0x9a2e50530b0030a61b085ae46596d17e3134452e7d20f3530bc5604949a1a2db86e58cc200071a1d,
0x23e458968b51d5724dc36e1b96923e270e084ab2abeae69eb7988e93a01103da8ab1c50eacc98015,
0x350789168b6e1b9bf6fac2c935c6b23a70b001f68fc2c908bf6ae16c54004b9117d20b83cd41e0e3,
0x2fa61efd3a0f27a616981a8941bb95034531c1ae88b1723cc580081256949c1687154b9117d20f,
0x12e445f483c7838ce19161251dbf05f1624f176a21686c9c6923eadda77064fc5800952af70717,
0xc6131708bd996c123e0f74a7f09dd4465d09f80a9783a98489448dfab00b05647c64002e89c91718,
0x1b216c66fabf5eb6e291c5800bf6fbbf4006868b6e1b9bf71a002ef25a7b0868a6fc176fa1a85da4,
0x2b6a509f1991c0c01a7ec6c0005810837190030b71a1d884f370d71c59f6c563b8fe50ac42c909a8,
0x25a7b0868a6fdbe04e1a6931ca969969f160001502e47c7000bf5eb6f9bbbf2128568a97ce13760f,
0x23ca642c3764284b1c2feb1c6c007e31647d254adf6c563b8fe560b24271a1d6aeb13cd71c6efa,
0xc7c00c6e056a31d941872131e001a78f23e37cdd849a4449be34e0fc6d2e51ce2c6c006a198c5f1d,
0x38b1e001c6874f3c7a036a31d9425461c360d1c1ae8e84b9ab90a861d91c1a8e482f1e0008b1723c,
0x8482c90ab26f8bfbf52ebe8c891493c8000c7f1e81256965a78f23e0b0df909a4448bf34e0f4b947,
0x54c0084a196fb20001c63ce1dc7800c5a4e9631e5c720718f3877160020495a52965a78f1c13a474,
0x859bea35530c2860982e82d53002b254e1d06ebdae9c3c654c97dbb54c000d8349164724dd412153,
0x7b5e9445eba531991c4811d5cc840081256949a10ae3c8fdc1a268b69c298e258691467ae95a51ed,
0x4d3172d2860a6b112c4a5771700258531bbc85be859eda54137ad463663f9ec2b026b1c88008565f,
0x7b4146ec362124586d3124c8d27268addc054c00859ed856956fdeb8612e234b28e66132a4522493,
0x4659d7a226c5c00c75b8c815371b1e876215c5c33860fc88dd8f23f69cb03662f817176fa15c868a,
0x7403f56324000bd30642c8c006fa1297cdd8f1a72c22fa28360d0849164775317779d864f2200130,
0x2713a7409fa0d4513722000360d08491647b95d4c5dd877993c94007b61505e607a723b049525e83,
0xa971991c4811d5cc940071b1e876215c5c370b244adbec8a128572197ce17a725ac68a258249e9d4,
0x10841565530004b1295d574000d834c90179164770e60752b0c5dd2c90006f8bf85638c865f691b9,
0xbc2edbc8f9bb8f63dd5347d25939eb6ef2281256949a1706a669f254adedc8e15a5724576cc3a6b2,
0x16b5eaf8bbeec722f0bb6f23e6ee3e8f63dcf858b160012b859b86a1aba3ea60031659d76bbeec,
0x4a47770e1c5c5dfc94005f16840f2400129891b66857c6d800876210d8349164770dd549a2867f22,
0xca80049932730c991658757290019b1104356b28002524b1d330ab3c9c00718c5c8a4fc98009492c,
0x859f87b615866956fc2b1d63f7ae145dc298e1466932d000c975645cb0006d50384f2b001df21622,
0xcc000108415655b00017ae020cbdd41404f58020001bb1195b118009167a0b72f001bf6f321cb800,
0x7adf87b615a555d56ebc7489525e8374119459d4914a60d8c9ae12f30238909f10de0d8f40f6ee60,
0x465d0cc732881a9a2420981e92811ca5097ca283ccc00214e9ae332001c6706b7cc40047d259392b,
0x6a47d88020001e945d1c7b497a5728a0dd00fd58cd00049932530c9cb2456ef2d7509dc86bc74930,
0x8812f57612302381d5a45df350032d082121d6145dda96868908000576bc74846cd26005c20ae289,
0x7509da559baf1d2cd046466607400ea0f2d00333cbb36719c3887330033593c20cd80074f2acb2bc,
0xcc95d8482b0a63fcd80049a4fcab330032d731c8c992693f35cb400cce423012f518c9cb2457af2d,
0x8848570d714987584b31574200016eccdcccda4208132533326ed5dc84200032eca820080003012f,
0x7e1ed85619a55bf0ac758fdeb5dc298e12e24e450d8c9875324bdc6692208532a08000cb42071a1d,
0x8f400901fd7f9ab8eb0a7c641c15f27f8008e2427c42c8fe3d7d9fe001fd7f9f87f4006e02066216,
0x685a9a270a002157b51c859e967a5faec4674b05001e2cd5c83e16290000cc02008000c1a4882b2c,
0x45d0982837a09f66e264f19a4f000c2875cb59ecd249981d41404f5833000216c81f8cb4005de14,
0x7e13cc802b1d63f5de140a638909a9690c64bea832645255d4a0d197413c0019e91e490d1d4ae119,
0x576bc748464f33249b35719c38853c00331cd532cb3325bb32001d3ca96ecd40093f306e1284ac97,
0x6ecf80bd615de86140d70b65e5840085b2d7b6151d5bf5df36001b856d5b001c670e21c1400c15bf,
0x5840058532cb1e15b9610032a5ba2078b2c4bcc08e2426902c8ff366619e6c6479252858835835d4,
0xc2b38001c6c161d4c8360d085916472519e5c72d1d7370016171b05875320d08591f2c67971cb475,
0x64d3839b3c00242aa0776a618cec00251994be18302421df3a00132b5094ce40085b2d7b6151d5bf,
0x5b881ac1c2cecc04bf3ca41a9860db38e5e1404f581610002c0d63c8342f07f119e1d046513760a2,
0x2f0bcaee3d8f70815b5864fcdf386b99867a47925284ac34889d46eded856956fdebc2b30ceb39,
0x8f16a699c28872dcd9c61d56e61100cd800ce1ae591a68f02c0ae39849f26fd2bc29a0a268b1b730,
0x5b971c147549b2d6b96468289a2c6dcc000ca9e14cb2a0024fcc330001284adf859d707ca390b0c6,
0x6ae387c736003364ad1f7b5eba5736001cc531bb70a605a9e96a11ca25f868167cd800cd9b8cc32a,
0x5f33a0012b47df859df27c641cdc005b97171b05876211d61249817cb7366e1284ad1f709f85a967,
0x51a623024235e3f0b33e00289a2c6dcf4007e1ed59e187ca391df3c0014c8a9c2cec006a689681a1,
0xcaa1d71b376e1ccce182ceb3bcf984c29f86fdbc4725f7a73000075849bfcf11ccf5a059167c55f4,
0x8ff190a642a5035837280be7d4f000cc2efbb2f0bb6f23e6ee3d9613dc204f020002f8cc33621733,
0xa41a06844f983197a29a899a56b5924f0001404f5804f0002c0d63c8342f07e785840084a1597c2b,
0x5b992001ae67a47926bb0d21d751d2718464c1197413c6fd5dae161908c04bd203a7328830a6a73d,
0xbb2f0662edbc8f9bb8f63dd3c9012693f336493c001cc9632a64b295b971cc4758495d90000c1640,
0x84932531c26816ab216702e40908c06ad46900000b076a491c354cf83e4000126ccf055b992002ef,
0x20946036e13cbe2fa649cccea406bb00591a0cf571c272a08000962e7ca96e5c5c6c16211d73d,
0xc2a056a689685683e8f858b090019e66247926bb585d4749d046640002f8611711d0858756a7153c,
0x85286325326f25f0fc405630900205c25a96e253c2400ca971cb1e24c92f58b053e2205dda4cc000,
0xa18358342fcc800c2a94126470d7198365f0bdbca1932327320030967a4091e530d561835a97402f,
0x3e171214e9888148342f91c99ae09354148284fa000fa3e1623e000cc9b9851776912fa94c912647,
0xc664712047570fa0030ac872e6ed4c58800313097b7327ad22445b87a70a97dbb6f13232645a19d4,
0xac758fc298e2424f2efbb2f0bb6f23e6ee3d8f7cc24f3ea58589b86e51f496145ddeb6eda497ea5,
0x4f000009fc8193c00dfd6ba3a69a3c0b23990df200c0081c036b803001fe8253c0002073dbe84a15,
0x1ae67a475cd790d21d69a3c8f9c60b239909a37c8c04892f70198acaaf3a5a98816200213859f8,
0x215c07d20b1d587988e40eaba984cc7f40058a134f1f8311735e7137161d4443491def7d0919e562,
0x4111c434791e001d4741131119a9a9fe002134f1f873cc45cf005e713bfdc587621489115a034,
0x39247afab2ae807014cc0f260985c65bb2aa6aab03012a05fec360758d665ed02588003fcfd5b207,
0x8f23ebfc2c8e64268d687c8c048911a812f701cc681ef3264551f3d38e0f348275c2829e025834e6,
0x8f23f692fb5dc7535e627f6137e1f47d911588006b9a65cdfd00162be2fabf6fb7f5ae5cf005e5a6,
0x446627d214001735e713489c0b705b22a3c824003163d3e96249920ccd92c9af83023890a20be42c,
0x91c99ac5c67158f6fe12364e14be4300091241d0926bb751d24663a0012648305824728fdf635cd9,
0x84a8abe4e00f41b5c6df9945790c00c4d224463a7d1ef9e7090023c8fdf6489117d20b83e3a9e41f,
0x73dc663e206fe123803d9962d15e430030680404786df00243c1a0a935e190c0073dc690d8f6fefb,
0x4463a7be799e02790c0084d3c7e3095cc728f23f7d9224463a7d20b83e7907e47266b1716436bedf,
0x83caf60a2da288e05e76cb8006b9fd8f173c0073bfd68c2800bbe436b9fd8f23e5cc2c8e5a37c922,
0xea65985c0332bacc800785dd8a11535cd998b30001685c6febfde1c4f008a1111ca3cc15df889f4,
0x6bf0a84d3c7e1cf86b2e1ce3f7d922445f482e0fcc22061dc6c161d884f23c0e48a1db3861298817,
0x48911701f482e0fcdb3861de1cc23f8a0dc84b0505e2d9d88ecf8003c0e4aeb380005b22a3ccd800,
0x6b238cb800851a986b3e1ca3f7d9117d0b782e0fcc220c15321e4e3a19471bc79001735e7137161d,
0x9e5a9cf417c7187a68f31f5dd9b2b20148a002134f1f873c795a171cba4f869a91e400cb9e14bda4,
0xa4ce183c279e2820960d39338ac8380165d1e4003cd2f3b46f9eea102614000dc229f48521282f38,
0x8e64268eff7c92244577aa9a0701ef73dc5876b1229701928a05f1ca6a8c8516ec15264c86d76cbb,
0x69a3c0b2397caaa715be87612a28dc191702280090ef8bea48bf6fbcc8796b9fd8f23e5cf005e42c,
0x6fa128568a7b72e877303723f7d8d94452f7d20f38732001675c064cc000715c660b2e001ae5916a,
0x7b61559dbf7ca390b07731a3f5a8d94bd20449a9cf1e15b9c675ddb8762105dc2975177a73e001cf,
0x1dcc648d125ab3f881e11f628af9dfd000071b0575e1d8862805dc276e5d45de9cfc00cca16cb5f8,
0x8768a197400033e6bc738f23fd01cf6fa8a2c0af5f33e00216cb5f87b615365675c1bf7ca3918f3c,
0x5cc2c8e5f17c9224463a7be799e027d0400be24822b3e5a171d02167e167611704033e001cf6fb2e,
0x489118e9f482e7907e47266b17174291af9bf6fbbf97490c00719cf63d6bbeef9d08006b9fd8f23e,
0xd0c007864a69d9f8f2471c8f1875797160200202805e180400d06134f1f8c25731c8c48f23f90df6,
0x20891af9bf6fb5e974bfa01d0dae31213808728f1a792a4d756492089987eb17160200179630fe,
0x273440017987d8f20a4771899ac74400202c1adf921af82a3d785d59264d67899ac5c55e61f20a02,
0xbe6fbd10c4315735e7367161d884342164770ad026705c9a3566731d1400d11c5886b17089992627,
0x21dac42291c99d1c00310c55e5927161d884340d88591e457096e26627c17318d4936a653d1800,
0x465504274600213d1746943446fe12a28dc8f23fd1dc571a325b9af6a64f4992077e22364655a345,
0x85215b827b77e9a05a0d0be78741131110c63952003483c6d4b1f05d20005b971c1473b534800130,
0x27114d19d2762bb661223785d984cc16348be49dbf6fb52952bfd916b06f2fb051cea1b6a200c0ed,
0x197465c5d2376d4b5000d15ae679fd91e498f23e5cd79c01d40b239909a37161d884f00d25070ab1,
0x8f16bd1dc6b50006b99e7f6498f23e5cd79631d468dc5876216fefb84ab170a8abe49c5ad6545305,
0x885bfbee120d24770af90ae3c6796b594afc163569d266e5a1a3552002d484f446fefb84a8abe4dc,
0x82246931d5548003163d8f400719bf5e8c53012f480e96a62080800809cf54ad4311735e58c7161d,
0x90c009224690000bbe4354a5180d98902426b99e7f6479263c5e6550d21d0ae12702afac83080a3d,
0x929a78f9a491abb749d3546460019856d994ad3d7b5eba56460025180d9867a49aedd4755d274d51,
0x69c298e242929a4785db89520935d966561af1d0745d24d8fb000fb3e0f80019e6c6493e1d475574,
0x785d576e498964d26dd949999af1d24d9618e67e0be0b834278f02392000741d14d9360002b8f23f,
0x27ae05455074dbbaee6056de9a55147ae46001d2aed5ba55eb28514981e9b80000bc2782ed40024a,
0x5dcd9918008217a5d20178a4391a167b6155764869d9f8f23e91e490b1a4751d513d49455d1b527e,
0x481ac8e2426902c8fd773664800246c1adf8f6506bda98292078a43756496b2389099e6902c8ff2d,
0x8964d265d93ee5049a8a0c199af2b87482408a3c4db2fb527e3ec001344c57c4c002df8f6506bda9,
0x8217a5d201788fb1384c3e0003eda767e3c8fa479242cb51a47567e455d13ec00929e1755db91649,
0x69daf5d0fb0016132dd1474cb0004811d5c138001384c1300054af23e6ee3d8f73e2466fa1285648,
0x4ad58001618e4238342f07e78100001003f5603f0020a821af57c006bdac6a520570000120101000,
0x46516980a69200074846466607431791c4091800876b10d20a001514653042a01001d2b82bc27893,
0x883440011f4ad257aded6ee9556ebc74adf922df0011652c98b800047d2b4949725683b7c007403f,
0x4ad98d14007484611800af1d38a22478620cc5c6c8ab1568001104356843002bc74d3249a2478731,
0x942556a34a001d00ff490028310247ca04ea5347001d00fe5f6ec46aec4eb829428ca1442e000216,
0x11a16d16bbaf04eb8294a0f28d34004aded8555db7edf0024f961ccd300084a150ae3c13347d2c00,
0xa55eb4b843a0e841409e98216cd0500004c7b68385b2866f34a512e9804e92450d380085721131ed,
0x7830a02d90c646002df6e34d57450af3457b6957ad2e10c93a11d0241334e0a214000748469234e,
0xa527e13a47b52df00295ca284751194c04f982468f317281e891e8c0b24289ad40d222a41ad9e2b8,
0xc6647b7c001424e80db86634ab7e15d2ee0d26bc97c4614000576bc748469224613283d1e3cca02c,
0xa504311445000939244ea5328a0dd02413528ca144334000431172800349a0edfa5043116df0004e,
0xbc8506fa15130459391f495bbc865f56f49a0c96256bc114006e2df97dbb11931cd2bcaeee013a83,
0x942b12e9c55e6df00017046b8b5000101618f27eb50500009566d3184cd83823f83c2c09e7e13800,
0x84f214b9313623f0b02b90ab1ad1c52f579cd000b7c9391721002e0b7edf000c80da1d5e5c5b8000,
0x9cc007db138fd730b2422fcbdad347002bccd24e47d2566e13619f68fd730b02b908bdad33400198,
0x34d87997d34007b1e844110001c271621d3800b861e6774d001ba28d218459ad2c00466269cdf3,
0x7411944d9a841ba9800501a8cd480088acc77f5100252811cc6b2abd400080d3c4f00093a036634f,
0x5bac52075500036b30884c92fd45ac81354002bcb5b5105c360d24591dd4d4b52002789e427d4c00,
0xd5c00d50c03252fd5800af198be2fac12d5902fdbef0070a1c8870abfeb05dc319ec6f481ccba1c6,
0xaf757ba1cc73926d5c00648c0719cccf52f5b8077869aaaca0972600e20f04a6238e7b0a218ae55c,
0x983197a28c8984266921d640025c9e54358002f890202ba2d373202002a03785d5c0668345f45dc2,
0x77d6e8c5c6d6c00945227cb5c0034b6e8a365e11d2c001084150b5b00212a7c2bd68001404d0380a,
0x1c0536e60989ba09e10a21aa6a80093d20d446f0ca7bd740012c4ad6e8ca273dc721d8895c93d26,
0x899976b52792dbdd74007c9ef47355003557c91caa9ef0af5658a45d4ed6751d046513d75cccf557,
0x7cb5f0002bd5a45751194c1d0d4e83d575d7a35ea805d9705845dc287221d5f570000a03a60d7800,
0x9705dd840070a21d5ee8648c071b3d5b807caa60aac08d8000731ce49b57001aa74b576a800aaa55,
0xb5400749194c35d741e8d4f55d8117d1858d875ed66479f84809e0b83e8c17c075c25d23b59002a0,
0xc030abfd77d6f56915d46ab59b5562d57537435244f50111aa002d570b5787221ac2e87196eb1481,
0x929d5b5400d495c81344d10006317a72b5200240b4ecc730e99653277ed500198be2fac1240bf6fb,
0xd5b52beef9b4ecc5aed1d44e94620180800570838c756002400115f90de2d1000b56f9bef440115f,
0x5499e91eb60d222d596bb448b5c5df78518806d5002bcaddd2465d0d4f558095267a470d222b5744,
0xd495c8124378a43002d5be2f95499e91efb0d352d5ad50030a67ad5aedd2b5400beb04bf70ac2800,
0xd1d20f1194c1d0d4c50d5b525ad656e68c2835e9825c6f059463520015c1f631d5800be2f954afb,
0x6dc5289a0c345f782e628442e36e7e4b35e7307da818719852002228c5dfd58005499e91ebbadad2,
0x61d17b98e874b46148008122476756ad71c0d24714a8c148005bac31f757001d24653049f177419d,
0x4702782c7a90c0014a40d12f814800b5643d4afac12fdbef00572ff5df5772852649c6c16211f5c2,
0xaf8800c517a005f1ea78d480046530676269c9f3d10000b2438e64300176bfb24b54001a1f2d5682,
0xd880088abe0d3600016bafebf001f16ae38d7400abebf706bf0016eb29c1d6c005bae37075900040,
0x91763753650035bd81dfd9000648c564800465307404091c48a8c76471f47be79d8c00731c16e58f,
0x9880b7d2a3da00046530740489e3539e6a31ab67001af6b120d98000b32530a3c5bab377e2274836,
0x7c91cd9b560d8349164775367749e6accbe483681cf535a17174067835e17753bd94008fc290a212,
0x75369daa3f0a61202ea37e11c7bdf49e76b0002cd4e39d576a001d0c511944cbcda400d963990b55,
0xbc365bd2f5bdaf7dae3890b251dcc75b968481e121a0d6900f776609b1bcd9400d9b560d83491647,
0x5b9dd1dde1455686922b8b6710f76b0035d4b91f6a1a0942afa25c0d8992b4d299492cd90e80456d,
0x731c1d898f5ba8b1ef6c315bf84946a6c752b568a6c0055d181dd686846281364db00064b259492c,
0xa6620a2b3c51d21027991d194c0a8674485c975898c3405f755b6e000c530146db4008e242a1b6b,
0x8b43d98b6fdc000731c1d89825bb6d55f6e0ae62dbdaf6b146db80081224774db9c76f0023c8fe92,
0x83eafc55c04b878352457529bdb9924a6524b366dc16e5c5c38862536c3d98a9b001df7861c70e2b,
0x980b8226a435009a480fa01d0da519a21e6779966c1cb99d4371267003655d9f84ad1c6a2507d20b,
0x40ccf45d1127a837436946688799de73596d94005d903ba873c7e3f624291be126f2624540b0365e,
0x91ecf75267683650ac738492002c6fa927b026670023c8fc1b0a46f84a93989204540b2e2a4a8c09,
0x9ec3d0e46fa4d2006e3c1cc390016e5c75b704e8b4d299492cd996dd59c38722136f0f0d8340ca45,
0xa6409d95202fb14d4e8007b14000732c968d9400a24119800f83486156398546702d68a90db0265e,
0x749e6762b32f920455492e1dd2f2805e1d012e88579cd0e4004c3176766dda4000b02b8e61202ea4,
0xd91df871e10d8340ca4591ce8b91c3b3dd45b5ce8ae2d63dbc0e5a0c523f0a61202c0da926002769,
0x20daf91e24d5b646f03605e4518a6075168da46f74915af1dd82c0b34292c5000b4d299492cd9b56,
0xe4004bd326b0bed59bcacc360d0179164774a6075369db8008fc2984b144bd321bf645a062c5000,
0xa25a05d87655f6c21a0d77667001ab4ba670e5cc707629658fa25e1c502b84b6e6bc7389168d9062,
0x262d949e710f60f7ce0c72d4d739391aaa3640480e40084a7102ea31d86a47271001cc707629656e,
0xb4d299492cc94c231c775bab3482d25a1df7848688a0d749a40da457762b8b686751194c1dc2d99d,
0x2dc25b6ea272a37d92e218004f1aea6e51d29a8abdc00e4c564b4c7072a5b839000398e2420b267,
0x961c67158f6fdb98487484d76d751f6a1a0a26670016e5c5c6c1731876211d612530840d83491647,
0x2d51d99c003159273e675b9c6c173187621530840da457096d2712e2fe420b23f2188600085caa1d,
0x884840d247ad5c5749194c19d89a672fd1f6a1cc84e347e1117d1fb82f1164d9678e7100242a1877,
0x519ac811e1dbb148482bdb0006a47d81224acb64a6c005b971706b2abda90c245812248c5d470e1c,
0xdb8006bcc781224d591d0d8b8a1b6c000bf47dcc7018fd8a89db1af8122478714d907318968c5000,
0x7c5f65db64001e14c92f77f6488836a1b6e5a062692898adb97158fd89ce4946200077475dd1ae0b,
0x8e2420b23fdb062813647034cd8a89685681dd1ddc52eb82861ec6b82c62001f17d976dc4009391f,
0x21036916c39c4bf4b91f271c05b6710023890b6c0b23fd91c05b49c4c55573a7100271a6eaf70714,
0x4469b000c421862b4d2994a715bacac95c390a212fdc54b91fb80e89156d27062001e177e1c889c3,
0x84d557e0f285e6805260da64705440a669b0007c6a1cc84e347e2179a0149836991c15102997c5ef,
0x456262e1e59e1492a1f55d4487aaa3a906ea6c004bc6f8ee3f0ef530f21205e9b9391f495ab7c5ce,
0x25496af3140016e5c5c37070f87221acab5af5c50c24574a67751194c1d0a6c738f23f102471bd9d,
0xc6217a2dd4af1d2465d0100508f00ed7b53da719066c7a643c7be6e9b80047d256adce84d821ba7b,
0xaf9c320e2b4bdc59bb728e242d923f0b29b0007fc5372001a87336284e325558f609f81b0ba915bc,
0x70667ac830dcc0077c7d872be70c820d60d8ac2f7168687c2d83df67d111dcc00a6de177c7d872b2,
0x7070f8706f40eb2ad51552830915d23c9d44c234465f8795117d10982d96c4774002421db735b971,
0x81224d5a9b6ba131ca3c8ff731bb7477c7d872be70c821022b7156d87df8445228ea9b0016e5c5c3,
0xb29c3c3e211bd037153d5287cc616d4f40077e1c70e2b7177426647b4883dd4005b58241374001a9,
0x8ff6470374c6131555cedd4006ba131ca3f4f63890b251dcc75b968483756913d003661bb755b971,
0x85f75001a8c62134b9311b8968ee3f73a7b0b2398c9550871320f6591e8aa640bd94008e2420b0c7,
0x84d417da3f1cf76001e177e1c889c3b0f75d9a2b71774d964e47d25dc9ab7391584d8f7760d7e055,
0x5b971b29c3c9621896420c245715dbdd9a81f2135b61f40c9c4b9557da3f1ce9b0024e47d256adce,
0xdde138d34e7d1374dc009391f6adf684f78001a81f21387df81b9f4447770029bb4d299492c4f775,
0x1ce8a05f1c6fe65ab1dbde800d3b0e4953161f18de40049aca1ce3f1bd23234e383e61227786a07c,
0x86a8a6fd37002fab56fdb5400270969967b03421a2b7b001a81f2138d1872712e7d8968ee3f9ec21,
0xde937001a970628acb7a2ee45df000572284ddc12ee45acb7a9391fde23b6adf1b5496dee7b76c21,
0x6fe122d0d84477a001328a1afde4005b97171b05876b1de5378e2420b23fd937c49aca6bc3091628,
0x4b9f483ce0df0008e2420b23fd91a884c76deb79c158f6fe12361114b8b42ea86de800c788863e86,
0x37d482d293c7f7867b55496cd0ba915d275119da5d00384e138001cd682c0ada65232977d00111,
0x20d68af8b077e9986ca5294004be6e556472b6be2eb183824583d6877ebc7521b748db4c2736766e,
0xac8a59b9e13cc8815e1d88a4586eb80ec81750ef27096b1e659ef690f47e74a5e9a2b00e84e00073,
0xae291270969967b0f47e04a5e9a03a9b800c177463e326fdbc84a157e28a97f7c7db138ee3f1387d,
0xde5e13cf1e2221d88a4586a05dd22a6fc5784a157e28adf21b7db138ee3f1566edf64f138001f5b9,
0x6e6b8270969967b0f60f1f9f409e689ac3a97812a531991c060327eb4800df64f9b8006a2131b04e,
0x22057915d427369995d20f6b09783a13800de5e13cf1e2221d88a4586a1b8a9bf15e121568a9b87d,
0x2f5f10b213b55f885ed2c1772c518f1f9bf6f212a2a5f0861d8883b77e1b9b8551f668ae0a5b1d2f,
0xc5000869a96be4fb48004dc4e7174e875253cdc0de6b2c175713800de95c13a4e47d25de23b8fdab,
0xa6dcf139ae1e552beb2e876fbb4b145b987c14f2de62776f4e8b039000f3de70577f74d3a278b8f2,
0x4f734001a9dcf561b86f3c94acd0004a6246a4620032e1e705877793c9db89e2cd384e0003918a50,
0x4f4001893d6a47dac9c1dd22b7153d0012cb4e524f53d0016e5c503b49871386270e2576f344b2d3,
0x73f2e21a1d941373cf79c1774d3925702b2d5c86001ae84d3c1ca3f31250cd13d73f2e1e61db4b14,
0x4ba6793b788edf14dc00b2b259087cddaca001374b2d394a71dd537001a91f6b2707748adc54dc00,
0xcd0005b9c14a725909c388766716315b484b2800189375b97170e217156db29a970631ac8f20c07c,
0x6bdb5dd258703379c40070f74709c049537000864de50abecacd37470529b4e529c4860034e70125,
0x942afa25c0d896d64a715bb5bc96423a1ab4b8860024ecdf3700271787794dddf8727100252811c1,
0x2b0b1080b10004c3442635b00106781de4c119794a85ed3d00039bbefab56fb4f4864f3376a1a0,
0x5b7023a068c06e2bfc738f23f1bc29456622e282d553d752c4749304675b675e5ba27540c48a8d3d,
0x6828901d3d701ca17ab9af5872f8805191545c738f23f2e01b0a612a0a9398b5533ee8a8f1c4f400,
0x454738f23f06c29a4e62343720012c94b258e64236ddbd9b766ae316612e0d83491647bead5bf6fb,
0x497234f400b5737681cc61c804c51721f736acbedc946c3dafdc80090a860ce0d1eb73001ab2f946
]

private def ch_3_1 : List Nat := [
0xdd400872b920372001c3872218953d4f4009391f4adf8d7576c8c009413d706b9af470dcb456611f,
0x3a2456b24290e3cd82861ae0b0be4702ed6dd50678311de000751d24c119d8d9d740b689a795c9ee,
0x3281df5d8d377e4b59a9926f7a3750019d12264df8004c119261e553b7d00259ab6acd752e51887,
0xc4a5dae9d401711dd6e802f7d855d80334ddfa834b59a9926f7a26f001f2dd696b581b8740b85421,
0x53f72de1db75e6f6adac5193d00238909a30b0778f12e55c873a2453d07683686d8007a8c2f91c6b,
0x7634ddf92d7c1f5a1d756deee3d84710540dd4001d9111e86a82e6f0013dde52989118705cc6bd87,
0x16b6300106781de4c1192d96958c5a5a4006af6ddfc00bb2ed753754c119d8f7e2d85a5cb78001de,
0x779d8d35f3e012d7c175bb8f610847105404f4006744899b80001f57cd137cc004c119d8cb65c978,
0x530360d0179164770987b977f8e242a19a30b23c8fe6f4baa33a00baeac85a6ecbb5d4de08f83f63,
0x7c000ced4c691c25a2b9dc8753042a5c111989f4304005b9714f5c6c1592314758762184b79705cc,
0xde19d122695e0c3d8c004b55443378001f482e0f9e47823a457428601d1944c2f1ee47433754ece9,
0x7d381001f05c18421ce8914751dcd7a18079887a834f40d647ababa0501bd8e5ea4dde760d5d35f3,
0xd47535eaeae81406e5ea4cd58b5a4616071694be080058d7b409850017061505414000b48783d70,
0x464b6282f758ef4bd8a0001707d20bc456c5bd05e0c00781d45b16f761da414e89bc7a835843bcf4,
0x206b9709177bf819168601f82bdaecbb76330400bc7831ea0d3bcf4ab814980a0779d85b2f600130,
0x5a1f01dd704747a82c6b7c000648c5ca8858762273258ab1c6dfe3890b5ddd02c8f23f4b946700c1,
0x3a4e54553b43258001df20652812b9731af70e59ab374d75c24b94645dac8e2427bf816902c8fe86,
0x5a06b960007c21c88b6070c34dd1c24c5173a170b91f482def9e5d04651396252785dd7993b7c000,
0x70eac51b746b24270917e0645a1807bdaf6003794a624461e1221cc6be59d75466b238a19a41ee0b,
0x3ef74b252dc3668e242daef6001cc3a4e555d159b1ac8e242690775a2f7001df20652812b9731af,
0x965ccd8c0087222d81c30d37470931b90e8bdc00d752ebda1cd81c3044e8dd170709f845df482e0f,
0x445f430400bd9e05b16f76a2570f747090545d0421ce81a1efd82821ea0d3bcf455ef6002f777e52,
0x556e04f4004f3236a198942fab56fb682894f4c19c658d8f5d4baf6bb2ed7c1d4914875c1f81e20f,
0x5a137000884f53d0011f61b5d84df00013d77e1c889c30da50dd0bad39314f40094a04731a96be50,
0x8480bb26580021c889c34df747170eb26dd8ad70731a96be50c4c7484946c71ac8e242ab2866936e,
0xd31af4f4007c13d4dddf20652811cc6a5af942ac96374705c3ae537001c5c3a1d885700d24770c74,
0x6a0bab4b14c4df8445f42d20fa188e5722d4dc004de4e4f5df872f7941c36a374d3b0e8b93700204,
0x557219c4007174e875312165024cba91658002fab56fb4df0573f2e87774214f39434ec39254c570,
0xf769979d2ac3470e8969a27b1fa7100321c62f7000f3d9555c86f6001e177e22194215a27b37496,
0x1d250a2b7a572327e37cc4df68ee3f9c66e86c7d154a5bda1d8883b206c7bdd315548815e45995d4,
0x554f322057876459943b7503db1f69979d2ac3470e8969a27b1faf60019884e5863dbf6f2128565f,
0x6f212a2a5f0861d8883b77e6e86c7d154a5bd92fb1c8815e45271d4ad369748a500096256b4d1c00,
0x9943d83e5e7d02704a6ba531991c0c01a7e294003809c83e5ead027029d29f919742f60030563dbf,
0xb1ab570bd85f479ec7e1fca5de5e13cc88c7a1d88a45b4a1b8a9d46fc5784855a2a689b83a6e6f6,
0x86c7e978550ea6815c009391f494a5d38a5002f23e6ee3d8f711445001f05d9f8c55f69423b8ff7a,
0x88a4563c936fc5784a154c52e99474940d88ee3f0f68ade86c2b26e570bd6e6328ab47a45f89ec12,
0xc158f86c00701c5d3a584c6afadf18294009003973ca56625884c57c167115c00de5e13cc88c7a1d,
0x76f7b996459fc782940015ef9bee2a73e58d38a5494570021b63f79c7a580000457f067862a001cf,
0x326580024e47d257c1767e1f6c563b8fe500b2426ad5c2f620d1dc6c161d9eeb1de421a29bf05ed2,
0xe4008ee3f9ec7308526a28bb915bfdeed276e6e000842fe3890a1fdc63f0b26b00321272f791650,
0x250ac49d916492ec9a49a58000395b971661c6876139612e9ae50ac4969b9f6362128b1bf76ed2,
0x2740027093adc94000a50e61bc16fb5baf90e400de439be6fb63dc6876580db26915c12509dadc39,
0xbe5af6a55c8e2fb4992069177cad8f765db89439001cf0e439003347174e875254c494914362ea50,
0x141d4271d00fd1913d604ea60749ba8eabb8409265d5915c00900f815c0015c399000457f068f650,
0x996459fc783e0008a13269ca50015376c92002f26f8f911615bb8f6310f713057c59c6ac49991e49,
0x54c009391f7c1767e1f68ee3fc542c90ab16ac969ec21a29bf05f1c86d7a5d299bfafdbe4a524b7b,
0x76e7b86b4c1ba423ee3c0b1590015376c8f86a7f1b9f690b4c0b23c3ed53002658b017849f63867f,
0x8f9a4c6cdf374ac48e936855300212a28d88ec219ed6000153567137da3bbfb7b249530021f8b0ec,
0x87d9d1d1f8899117edf482e627703a64e617599300250ac5a8c62134b86c259606fd538a1322963c,
0x9ef131fa1f54c000d8840d26b916474b9d464d93001a8662bf9b80027093af2bf749a84653084e6b,
0x3b0a58f27b0b2421b8960016b597059ba1364e50ac553c61714bb1e194962963ca282c90b1c1ba99,
0xd834916475652e27093cc526c899fc761a258009acbf8e1a356400942b16a31884d2e25b1387d59,
0xb2421b8bd1fb479ed9300245931d554c00939f03e00073f42876213e153be6fdbee1b5e974bf896,
0xbf8f854d93b812e2fe38909a37c42c8f22c69ddb92857002506a0ba84d314bb1387e2c76e4a69e3c,
0x4ea27542608e9ed749ba28ebb8414565c96001520e49d0e40015d52274969000457ef9bf6fb5e974,
0x7ae8389dd00fdbb97e4c001af6a52686c00c15c6de65864c007174eac49991e49141d4271d00fc4f,
0x9927249bd800748464665f7436991c50adc006bda993e71002459243026449ae29456e5800328,
0x1224463a1428391c431269410c00765c39c404d0800c1b7970f310021f8a480c8400af2bb2671b,
0xd944300050a0e47ca049a5210001d00fd1997dba28e10515975140024e4ca504991c507423a4eb65,
0xa51d00ff287ae4c97e1f3ca2204814a0545001d413eb7c6d5b841d00fd1944e5f286942904351598,
0x7403f2453397ca16ed35d9400940c40d82b88a3f0a642aa0376e28f843287403fa065f04a4c00210,
0x749bbaed286637000215dad9e91e49141d47403f13e5faddbbaed28662b700203859eddac00ca283,
0xa3e107423a4cd3828b7b001eba55b856d28af1bb255d2a0e48de80067a4792450751d00fc4f46660,
0xdfdb856d28af1bb74a609236991c50dfc00a56107403f44d19980a1dfc009402b8fc29908c6aa1b8,
0x56ed44a2bc6edd2983697a5e0b85164cdbd66a0e8020c7de0e001e827ee149d9d6f600b84007504f,
0xadd5ddc203cb616daf7adef7f916490c20e7403f245384cd17289bba566056ed42440014283841b8,
0xaf097288007403f46513981d2286bca555b0fc0080e1626e497509e13d14521e956260541bb26c00,
0x6b99e91e497504f0fd614cd98af1d211b5891aaa0fc004ae514a09e6ed14981e94cc006e15b4ad28,
0x21cf294e5811800714968743613c002444c8555d28a950fdeb94603d2998af1d211a489183f0009b,
0x961b80d922ac68a7b42487e7a3c83d8b03f001456e15baf1d211a5fd2684257284f89f4d5e987e27,
0xb8250c628a5e424875c510c00bc845bb8f63e4f70fdbe84a151304391649264496784f11b6593294,
0xda5066030ac84f0004990837a04ec3aa22130001f86e9ec49001d424c9c466bc74846002459eadf,
0xcd04f915254c49413c000e55c18a04d5895001c37640457c910017a5aefbbe47e001c5d3b3487525,
0x6623e925795cebb751c5d39c068dd225114d18ec00204d315f28800d45d326c00c7608258007174e,
0x4a5994d400266f691d141023a4cc005e5737174e700f789ef625245b7cf9001f8c24f7001ae7f59e,
0x7811a2d5000242a182d5140057062d0a20811df4f800c6eb44d55c18b42206204e0001fac224624,
0x85e7910145541d2d19d4914300b6be9f80a98d3eb0af9beefd5d2fe56000ad0289883d896654e2be,
0x5600095ac274de27555170c00570620120474e9b574001fad82455b00227469f87d0f782e0f8e8b4,
0x20a1f4cc00562f64ce277d958002b171558bdcba9171b751d270d5d90a86318b4445f687c7c3cab8,
0x83a56b0ad874e0e00062821d37664076f25732376a60e0027181208001d377d6e764002653391df6,
0x7c202be84000908c68421f8387c20ab4af880838007d9112d1f483d458400087e2c1f082af880,
0x521f55d60c121eca484201d2a995bd8483d52000b0af9beefd5d2fe91800ad21087df482e0f54150,
0x739bd872be24430dde4582e0f8c9487e2175200077dd95c70f1bd4a6f400751194c1dc2a19d43626,
0xbdcba9171b751d270c62821d3900863b0008386e4523a2d04091e782a55074a461895d8215c74c04,
0x3e4f9001f87d9224cc003c887915d470c628209b3e4003b2133e4c41ca508f23f1b158d3933ac548,
0xd0b6c77ed052000942b1715791ca3f4ce1f3ca223e71bad3214e13590862820c2d592c6a538001d2,
0x25757dca5600075de596d5105ddb975500031b541480013e909484f80089129b59995400018a08,
0x5e573751c5d3a1d884f7cda0a91cf294e2e4f87e2462446148749194c10d561e55414ec5cc36290d,
0x7513e001dbc96376a53e0007e95ac276ef974ca5bed744e0005e573d38f789cf7002f64e0c4b8245,
0x4e0007493818a0874c9b901ce4fa42572378cb0f26c00319223621205d3e7658faf9bc0c24598369,
0x310729423c8fd3389f4e87e2c20a472649bc6d48ad08087135245386a55c9092c30899000048c9ce,
0x91d795ce530b239909c58762168c344885d9849b1fa56245d74609900062573428ac9b00213434f7,
0x901ce554df22d2caf5c122c0013d796a11f939ab8e242dc63f0b0ec001523b0996b9fd67b418f23e,
0x29610594407448b0009187080ac1d390165739558dda73dc000b2422f55bb621c896b077ddb74d71,
0x8fcbd9082c4d400c62f7af10d0024e87f18bdcf9af0f9001314b88b8f23f7da4e87e2c76cf7462d8,
0xc54f90025622cf94f91f494f84cd3591b47272459fc7822c00c60ba43645749d470d3e0011f49533,
0xb959f07800872250f93eae07c07a68a2c180500f9813e0003405cf291e6805260da53e0011f939f8,
0x7554e902cc30dcc3cad9659fb0780057dcc706b21f01e39668a2c1803db99835e5d01414247bfb0b,
0x444b47d20b83e78989dc7bd3e2443a891294601e0aa7e0280ed7b6991c400429903800b6c1e775e5,
0x2049495f289c169eb25959907800b8318bdd0d915d2750464c1d003a1f2107cae00e001f885f15,
0xc7043038002748b1b0748480e4c52e2fe420b0768f31587e2c1f01e76cf72940e001655d2f9bec50,
0x5cc8b3e48b0000e5e573d0dc5d3b343fa1d886fb4c491be494916244a54c902df685a76e68ba30d4,
0x872b077dd274d5d5c7761b5c1a46bd0f26805260016847536991c4005a99058001f8500392561b4e,
0x57095d1c049ed60125ce04c1705a2063ddf7847fbed2f456f91cc837760d5a2be19c7d4b01600342,
0x7847f6e5154b1dd8345515400bdd0d74e40a6cf70011f4964e619338ff4e7e1730b23990a173e535,
0x1fc007e1f68fe170b2422f55c257470127b581ce04e9115742c3e1cac15577dd31cd71154008818f,
0x9152e2709356886154003dd314b8554e1ce8b1db8dc55001a9571af8e2424b1201dda45dd68beef9,
0x22c007852f6b242a1b6e154003b21322c62820161fc04d58555e5c58862b244160009d1b0550da6b,
0x91493be2fa5c240beefdbfd6822c9172a24531af22c008aec9b756e6bdcc1553dab1f8c4f1c84b7c,
0xc3607599851a400751d07491943400b5b3902cf700278daa3cd541ba5895001c5d3b0e876214c436,
0x55c1b7caa71a4008e642d55aca154668d380011853f7970a2189469af45e23e0f5c27a1ac953dd0d,
0x5400091e491031901dd4742604651342cbc2858a52000783114f8001a49188625af45e4e02c1de3c,
0x3354916817511ebb95842e734c19d1a40042dcd44d2d7ed9d8010b001906299540958001139a99a,
0x8ee3e9048f83ebdae5ac0c4280a41bd55f2a6293a151c55cd00960d1dd18a80814f906bb2ed5200b,
0x55c07518f4835ac35c7ba79459e25e015a257400872b92055b000694c52e555c287221897137c638,
0x1ae0b5740056dc245d317bd5d57400c21f84bd576b2421dd74000e81a3604e2850b077cbe3f68d1d,
0x2049493d6bdccab6ac1a56e5d1705770d81d66614690015d4614fde5c288488916bdb150d2547b,
0x155df888361a4002461c896b956ddb4192f78311835ac908335d0004a779731e153d6e70a2576d5d,
0x16e785df8722dd81c245d313a1707d08e83dbd001af1a5a9572424b0771a400abe891a55d5d16e,
0x8f02c1ce424bdc32fab91a40006d69a5b55096825a4005552f3a05e3d2e2472677bc6f8fe8209dc3,
0x3d0ee4c5c3002aa55c775a4001a604893560d0366f5ca2470f87221896bd77d87419e0c460b83569,
0x70931766aa5a4777312c1a4007e1f28e570a582c8f0e808abe7640072891871df61d067831183569,
0x83e16351a0a2dd90017061100610007d08e83dc3002fbbf53cbfda05a06994062821c35b9df87222,
0x731294b2521de427d7666f46900171611fd001f8c4d1c4b9d9764008e75f7d4005a184610007e1f4,
0x163598c36b4718fdf388e0e0021c88b60708344c6e43a20a00069bcaf36e2f57657081dfdc35ca,
0x5b971419ca24625781dec460b61ddb4c11983b103fde55f515474c3409ad1dcdb90a721be3f0ac69,
0xc976690a46001e177f798e800c3a0a841e177f7988c005b98772a10003377006980d3dd295d829df,
0x88d6a5b48488a3a5b97141aca8c5e077b1182daf4c11983a466a5cc5d11879594c42d5bc8fc5d000,
0xdd65b0007495e570012e8b1a3960009bc6b35a6295c006b0bf51a4c00167b5474849be92000bbef1,
0xa19d41ae0b83f7d0bcd57625796db86f85685692a3e5ddf80c0192da0c4466a641100084ea3ce807,
0x9224c8e2420b0778fd1d75c4424625dcab94c470322861ae0f9883d11000de54c76e25960e832245,
0x96c91cc54c76e578b28632044002b9c865b0016a5b484876228e96e5c6ca8c6cc6be466a5ccabee7,
0x875310da452504400044bc03f5e4162199884e1f212228e96e5c631cadaf91a4c909c10b0778fd1d,
0x88c005bb745e4007173488742b762b6a5740016a5e6efbb2f00feed5a8005d2ecbb4447174ecd223,
0x9393d11250189745a9a887e575e6efbb2f005aed11444000918962976dce88f568dcf295c00919a9,
0xf668000bf7c63898c00bbeecbc2ed1141621a5096df03e57611400662137e3154bae024e4596c00,
0x8e242af6b9dcda40b23c3091106df2a9cc2001dfd5971b2ae36beb97324c9087030a864746b83e62,
0xa19a40b23c9bd681ae0b0bc7aae91106df2a59a084dbe7b61593000246259a204949af731c193146,
0xd768a84dbe11400920848762298d1f4b8c83a24c30a0888f563080089129461af731c1931468e242,
0x5d00018974308005a8455b57930a5018a08d0a238722577ddbd59713c9314b9ce554738fdf659f30,
0x4c4c2942af0da4524e105c1f85d137c016422f136fa12df044000744de126f937002244a5af7314c,
0x2febc4b89c916e030800731c163c8b003005a973d3b34496af22c4500240110457174ecd30e87525,
0xd9a38909a41dd7730800abcc222cc20000457f068a9af75645936e032e424b8bf32c00c9e52909d3,
0x5afb94045274cb3e4c2891296648babc440024e7c0f95d8f9000c296d984f61f213566bd994b120,
0x95e2388625d583d83cf2cc1f43723f451f622c00bbeecbc099bb43f11400112f8bbeecbe6f0bb43f,
0x690775a08b0016d5e74288e1cd5b0f8e8f25c48b6f817bee139d90322c0084a8a22c8b0016d5e742,
0x9096e8ade16bda94bd2c690775a099001ae3125018a0822dc58849b8e2422456e8ade16bda94bd2c,
0x6fa128542b8fded0a638489f132c00beefd84eff69a9ca6b1c308007e3134889b000628209bd0a38,
0x330308c2001be6e212a242b8f23f6845b0a6425a2baa18774746b3960b4dc0094c9b7f730154c2,
0x34a3c89da632c005bac98adaf32dc0b7537bf6ff5a05530b36ae8e94bdac90a861dd1d1ace582cc2,
0x69a3c0b239aa5f25d00032f3084da66823ca4c2b5d000354d083d3700336ae8e9840f2468e482df4,
0x6fa120ae3c8fda616c298e2baa18e9841713c86b82d1a89ce47c6a826400bf6ff5a1375d25326e13,
0x300c282e0d09c6609547a088d162615d0004f85f41b53434c200099940360d0c2247314a51870574,
0x96a0a08141625e9843a664000d834588c5216458416e5c4f22451a89ee6b95a68f23e0b239909a3,
0xaf80b8ea9a7c000de6e68d4f32ee45699a08f2105ba2f0b2393c86446a8aa4cc282e0d05ce109c66,
0x6823c8fb3d378dc849a344417c70d282e0fa683e776619b058017530f8005c33084cf091e8a69b0a,
0x3c70a6beba8ded23a1df8b999001a91b5992456e3cc7d8b6b27c336ae8833c03e8bad28e83e001a6,
0xbfd680f9998416e3c89189d26c283e000f3de7316673616e3c8fb3084c2c1ce4268e8a85199002dc,
0x3c9df8b9f0001a6c2a3c8f82c909a385122379f0001c00f83e00212a2b302be3c3719900079beefd,
0x5a1f04ff79b9a1b8d4bb914f369a3c8fa105ba2f0b23968cf24891a19a0d3083e000915b9f089ed2,
0xb56485f2506bb3ed0227840f20f8005d250ac5996f9bf1e6fd0f9ae89ed23cb1461c3e003000faff,
0xcba1d8843e5a96d5e5ae312503c891cc61b13999b573e8b20576c3e001be6fed21384e0034e0f964,
0x4df1a26400665be84c728f0a5786103c0f232e2726c990003e22f005a9647174e876212644e001cf,
0x1c5d39ca876215fc916b8c44a62446256705d79849959efe1c88c8f23fbf4a56fa12784d85c522,
0x1520d89c516ee5f4fc001b07c32c918862506ddb0f60fae9f470627b89ce3ee37468004a624c68cb,
0x5c65d4dc0fa491a001bb36a5e368001b07c32eba77f595d0004513f1b07c32d1aaf9df4680048933,
0x8fefd6fafc84a15a28d8468f2158e08762206d7448933150a4834da8a4914a518295c175ddd76eba,
0x4cc91895db0f60f4bd1534d3300129461c1685d7aea8c0440f975db0f60f4c8d34cc0059efe1ca3c,
0xecac7f574691f0894914a5c1ae87c488542920d4cc54001db0f60f4bd1534df000224d5974001a4,
0x5e1fa405752900012c427b12a298004651679c982992462cb9290006fa128568a6661d2be3c8f872,
0xb95712c4804de17a4e92361224447c2dca9aca780165d034189160d21d3ec4a27740a47634d2998d,
0x3603d83d117d0b72a6c49e28509468836e94f90d418a60012989118b60a5705a169dd7785db89696,
0x690d78e2416846e2c693446170f4b72a65e9e0148350d4f9062a4005d2e369da17312fa5a93690b1,
0x2c5222a4001b07c298f205ca97e313445f483c3d988d736d4a4b1cc298008a6c473a37ba5a74bee2,
0x5b68a20a4702ca42461c8862577ddb5c4a626e29738a92df568dcf22900069da44bcb7002389046e,
0x8748b715655ae565b45420854002134f0728f23f114c4be250bea4022efbbf5655ae56b0afe264af,
0xbea4022d655ae562656d2091a2080029845be2401505400203859f231a3929800114c46fa50be999,
0x6b58a22c0059173bbeecbc03fbb482001ae2905420a03859f859eefbb2f00feed15000114c4be250,
0x8f255945d40b35a8e6420adc0661a0abeb2aee027490d035194c35322c4b14852002f4bd5ee899b0,
0x2f87db6adc3a3365c099001ca2470fba2bd4bf361be7ba840926400bbeecbc2ed0fd3cd059e69a49,
0xac02730a0da0825264005b9dfd807d4b20936d70988e48342709682290002656e785df8712fd81c2,
0xa08af00091896b976cbe4bca40015cd58360ca45267557c911291ca2470f871574be3a36cbe84262,
0x5b9e177d5b8892fd81c205c366b0be45e2d2beda3a1703488e83c9900355da8059b1dd82e0d09c25,
0x9168105dfe2bc003a4f52220d917603993e91c070326004a817fb0d5be07614120015d266afa24a4,
0x1511a814738e0f7d1700496e2bc917094f04800872bdae4cc0c65a0520d3993e91d0602c0cd52cc,
0xbeefd69b0a8f23ebfc2cd6a39909a35a1f5d702b701a02660494a08a6b506b1cccf6af4be59da9f2,
0x8f02c1cf6a0ae424bf2d2f9c7ac10d2e400245c253caf0023c8f82c0ae397c72dd733a6e0990013c,
0x7f42c0ee39849f5c81a3d71b86833da312994a4676f560db1c916e82e4b9001c07054431800cd85b,
0x8e5f17335c330006985b85b2daf5f29042b8fdc07c429aa0cc001ca2be21894c6af73616e3c8f970,
0x8342609682154006985b85adc7ca3931ce6001af156dc61336154008723a81252820cc8f23e2642c,
0x9b1dd82e0d09825a08e6001cc7212c94a3a786220d85539a3c0b02b8e612cb4176826ca268b7760b,
0x154001f68968061859707e1160012c948e68f23a786220b02b8e64284836cb76605da098289a2dbc,
0x5c1fd18c77af92c1f455000cc709174a1e97bdb87005553ce645b608ea04ce8998585b7e2ba5c063,
0xd81c20d87d45d2c16cd282e62dbc12001707f4e81ceda4bcbe16c00156507d48a8202c8f2168e9f8,
0x9004e0480014af8beb0490300048b95b85580e55945a66823c6e2890b02b908628215c8e9e187222,
0x1b1dd75e0d8ba6119c3a2314785cac06014a4e5e3805500289a2c6c150001516a20812116f8beb04,
0x51c67834e5ae83c3366115400174b338a0f98427166821640051d1119e0d2d060a085b00250959a8,
0x183534356c5bd0518c006fb4084874174004a624461a169e3c8f8540b239909a46e055b80bf0d059,
0x1ba7b026a2775d7836610503a9788a002a451c0919e7ba042802a5e22800b80bf9145951c678353e,
0x18e50ac68a6a06c2eb1c05c59b6e170c48aa4da12ad2316cdf19e0d1b9dd9eea202455000e03748a,
0xaa396925416c5500129460e539ccdae859002e615465c78f12951b8a23c8fae40b239909a4176fb,
0x5956bc12103f891530557e313df1117d20b83e62350780ea6116465c7a932951b8a2db8f9a12addd,
0xbb2f02509d13e45926ed0da500feb10587e14213244fed0d4c26a406fe1210ce010c00be2fa5c240,
0x48dc1ae83c336611240037c67836a277457002efbb2f0bb457154007174ecd30e876214c525156ef,
0x15ddb8174c684dda4c57001328a0dd6869315c00c78a54c91b8a23c8f8f10b239909a41246e02457,
0x6a213997131b0495c45915e3c295a776f4c124000b057909261ba3b37da448c5700228869db16400,
0x3400942d86a08088a2c3c85700055be16d9016573f0571a1d210643ca50ac68a4b9be05dbf3e07c,
0x691efa140d000a276dd715c742121287693b301b0352e962382fc0d000e821e45acaba0344097405,
0x942d81b0bda4d313805b0012e51ce216c007e3135194737c57000a569d375300d7e3134b94644468,
0x2388ec6e16c004a624461c1684540363c8f82c909a416d4c518bd2fed80340037cd383c5b2fcac,
0x749309cd9d23000c4c5b68c63c7ebd706524b1db37e3c69d748dcf222800289db5552f3c9a45d063,
0x1d262a4cd433c8c4450619a0d78311264001b1a8a4e293820f9788c419e0c460d3b81485c99001d4,
0x3c8e821c6891631b8f59ac9a1af454c7c07519a48ee3e9068535c1b265f87bd1103400b12e726650,
0x26400210e8ae08a001f8c4d114b9f47bee091679119d011800be16d901655c40d2461c886252292e,
0x2fd59909a3962310b23c87da718c0d002e09149c75093af1d222a1f2589974de27555122800902bf,
0x6e21215074a283fbe16d5946418631b8da103400bbeecbc03fbb43f0000dbbc5005a501188a4b85b,
0xac848f23169cab0025095a8a6a1db2b23e8dda72ac00554a276ca2002588b2386ac9300186035be,
0x2b1a451b1f69e3caea8c37c2bc651d959d77c25d2ac008fa41a141bae82307e0d2e4004b893288ab,
0x4c10a2614e33400b9ac1200cc001be6e03f84a15be1fd901652ace81a0f215a1db8f598c5a1a34b9,
0x68e3839800335a78f0cd002ef228d3002405c6cc9bb62c7cdfb1abd4749134e0b4f906750cc74919,
0x8ee3ea14b90a6933b89135ec4988f1419e0779194c0a8838ab001d474b5b3c400461324dcee001ab,
0x4b8ab000ab84da868250a2484876228c4e64b8e821c6834e45be2e37f640596ccd88cdb9d4669238,
0xbbc3f84c169435d681982592ea26af266e09155327362af12974c9c000ab5b61fbbc3f3b2503988a,
0x87631d650a7c663398b984e8a6f916000fe6914669e3c0b0df8e5477c90a00241a15f27bd113f800,
0x272f85b5fd90165459314b9f198ce68e23e942132f47c6fad8a28918873006f59af4ab000e81a0f2,
0x2ac00034ab4951f938f87c6638e23e6f83fbe0bda2a40596d8cc21d2463106da7af5417040d000ab,
0x54d1a000e687cab9000457d53be2ef21c3f05a508b0502fe38909db2de3c0b116001cc4a49173a29,
0x4592e2ea503208a4683f5b48a001a82ea1f468ba000c84696dbbc162288a000e83cae38c5cc9015f,
0x7c6638e03fbe0bd902d87380d0009cbe16d901cc4a5ce4c487468ba002ef0fc9c05a501189c0024e,
0xa29e1cc222295df2e8004949b47cf87c6638e1be0fe562f68ab6330889df228000348a2e92547cf8,
0x5d0f8001f8445ef7d20ba087a320006fa12855ed2e92edf0683c9fd42a045d0ba003137c6638fa56,
0x1de7616c3e000751d2804ba0008a272f85b565400ba3e0e6c4e13228004b8871a0f2321fd42a04,
0x3a0873ca45889019581e8f0bf9082c46800785df46132b6cccc84ba3e2017816c5bde35f99440501,
0x2fb84d1a4c62c28924959e18dda78f02c908bdb609177e1c46800210bf9082c8f0fb8117449000,
0x49128210bf0ae388f0aca3461079e15d0b72b00095a8a787302b2228f9df295280005b1d0aca2924,
0x940d334c0039a1f2b2ef0fc5005a5034c842fe428b02c8f0a269e045d0ac002f8be965469be6e212,
0xa09280006638a0d83c6009e82490007857477d182963c8f9dd8342c8e5a419c6651d1a002ef0fc16,
0x1f8d3002f86096546a0407a3c8f82c8e5a44a066389248360f4d02717e824900051d1119e0d17c7a,
0x3a0871a0f28880d4011a4934c94a0407a3c8f9fd7042c8e5a4c7cdf4a2ba47466834e7078000fcd3,
0x3d942128003a0874036039d2400165142f846800965e177edb53c8039c001104334ef85b6405956b,
0x77a014a8005b16f41505002ecbb5d48044a4a9e578d135e0bc4a8005258b2f12a0004bbb84212841,
0x5b570ba2405aebfbedc0828af8862577eb9af45e23a24461322963c8f83b84a7a0b2426912a415e0,
0x81174739df0d2e449000965e14aaef6607e26533245df8712a002244613267e492eabb4cc00be2fa,
0x33d2a001248a93d7863a87222de73182b600d0e8b916d7399863c86beef949000469244a9b301224,
0xbe55a74ecfc092cc9e42beefdacf012faff45577744b81ccdb8f23f9f81b0a61227a9398b1c446a3,
0x4bdd3c9e422fab34a800966eb0d036916ea6bc0489220c3c918852abe16d8414200198abc86701c1,
0xbeefdbfd771cd038fea30a612c7142001426d404892045d220730340da45c3c9172a215b5984a886,
0xa90c10024030486218006d40481174881cc0d1ca4b2e2c08c790b0150af8304865080066086be55a,
0xde6af74dc0d8abcacd8fb8f27908be20031c092045517c05d12e2ff9e17717c738fe800a6120271c,
0xae12c72a40267b0a26209e8217e80745d04ed2a0012a3a0879176050a5921af8be5d5662fbbf706
]

private def ch_3_2 : List Nat := [
0xa90050268050800bbd981f9d4abc99701e2755534cdc174c91b8ebcacc34202e245ededcc5c8f032,
0x2ca399069608542a8f1c84a150f60f2325e41814835e0c4421000769bd11a1a820a6122a85fc726c,
0x98b1c33ea3084000ac3c30a1282e0dc7038a9009a00059825c051420031faf5c14b0df36e3c8fcfb,
0xa45f82cf1419e0779194c0a8838210003491c21b89c1aeab9dc917dcc3250a3c8fc1b0a02984a93,
0x874cd519a48e23b2e429a4ca80009188625b11db08574d66e3336b9dc92fb9d17692388ee3ea1428,
0x9825c050a80002153d2989118201c175edb4dca80d2bac7d46692388ee3e90429072939841b08400,
0x8fc2900212a4c0ba90099ef520a00598a6c340b90023b8fa41a14298481c0685f8340ba9009a0005,
0x5d034b88298480ba90099ec28988b98f03c0e027a085f8368001660970140840006cb92e4000ac29,
0x3a0871a245d812abe2faba2402656e5c6fb01c21700af88625dcab9af5db45f1f4bf73b9c312a1a4,
0x1723c0b02b90a120c41702ea40267b0a262d6dde659b09d63312df350e0c72c21002409b9872a000,
0x2a00096421bac340da47916ea2a2f8bbef9789d554d9f6607e752fb4cd5aabc9174e1c701c1acecf,
0x422609715628c9f00113a20bc4a8009b13b27ccd0018b9d4bc6752d2e40012c9f50c9f001d17413b,
0x310a61205c0ba90099ee830a09e98b5b2e44b50db7335d727e3ca8c1b33e93278000f0274a89f,
0x569d3beeb32a09e9082c0ce3c8345c06d3e552e2a599d2601103c1c9d63350e6c6ddd78465c7b00f,
0x892045d220c3dcc245ce872210d03691e4572917b780fbe16d5c4e8c7ee203c00bbd989b9d4be5e2,
0x8603274d327c00be2f9278009bafa0840090a869bc1e0001e80da86834aa25b8490c1468216cc04,
0x34c006852cb8c34b88df3ee3c334006fb0e3ca1288874942566a06c5d0abc6901b8cc10009e902fa,
0x28e1128c00bc506bc9de3f053534530012cb88dbc7cdf8f262af4b28e5c01dade445ce33ee8a4b1c,
0x706e8aeab9dcb1cc7d17a512f0267b0a26233e920b29014dd43c75bb11de79b782e48e6765e6e814,
0x3a08707856914c180da8d29b6d802984891894a377ce7949cc28c005c4cd81231c3c340ca4734dcc,
0x596febf43f6e2fc59c5428d6d841ca305be7161288474940911b0cb28c0080caf9661c6d9df30400,
0x8c43434dc1292bdc7c0f002f82783f5dafbbf6fe5dd8940cc10009f28ef80fc50bf6fe28c009016b,
0xf28c4480da8d28c1900864f43f6e2fa59c54c91b6bfb63bf16e5c49140d873a087078cd0a612,
0xdc9bb24660da4ee74a923dcd3001a8682892900059df81510307a1655d116d9a8940db7d029988a3,
0x87231a4a824fb1c0564717d0645dd4201bbad260da5d228c00d80294fb6c99e864182f1ea4775117,
0x840a3000e821c56914a31a1d990ca4daf2085a157c8f48e60dc94777051dac8d39406288c6d2d491,
0x5b570765f815324859116a1b6941c38949134db56bf3a51b668e1a439c00811bd34c005b97128d6d,
0x709f83d20d45d670bdef1a28228c0082252812896bf3a68546859686b2423d20da18771ed1d3b800,
0x942566a2163d20d77518245df870e700044219b828ce73a087410ee8e9e187360afa50cc5a85e616,
0xbf6fe1a100428c8644e7000f759df815216685b6949df404001a1d94010a7f4f700224811df3b800,
0x781de46530280b69b17e794a0001d4749194c344d9cb62b9722b800429b34040039f603b9016e2fb,
0x2808cac3732011742000731ce4b2e245cdb2ca397be96a087a82e0d0ceb02808c2b83d40c00bc506,
0x419d4428ae001efa08a01ea0d2b833ac0ae001174e480ac1d2465302d9e51218b428000a43d83e86,
0x421e6de0b9120a0001194c3672d97862de3420004b2e236cb28e696422622b91c4e4f4834aa4fa82,
0x90da08f099d80c8a8c074062481174c3c91886250d24740cae706bdae772c7d17519efdce82281d4,
0xda5d22e4000a43491e861e917201bbac260da5d22e400bf53cbf8a42b8006e2fbbf53cbf9a894068,
0x69da1480b900224811742461c886254f83d83d06750b9942c2c729209a8217c1f91d17201bbac260,
0x7e05407a16445a86da507d029988db4b1577301e000683fa432923cdae16cb6153d1f28368e2e5a4,
0x5b57010df8df212bf9bebf4a00001e5b570729f82be25445c3078003a087914e75c4a02b8562e567,
0x21a6e07800110169409996ca0002fa28d6b5941e2830e22967bf9f8df212bf5be078002280d22800,
0x3a0871a245d815390e3c320fe756a32dca55d15a74f1c84ab30a480dcd17280009001ebbc3f2813c,
0x9a5f72dc00751d52a133daa3c74cb71023890647acebcda1f2470b70002b0a63c8e1a76914628c00,
0x848b7916490da2267d466919c904fea1025835d14f9186589174e256c2bc76ca87690e5e21e12e74,
0x2e6a3c7215030e72ca7c7bcaa45d39738b7002e255011674489d4e7001f8445ef7d2792e4006c4a3,
0x501f8962bafe788a02dde14cc9177e1c280002dc0489174c3d5ad88340da479152c750a8daa3c,
0x754ca0022063db12dc008ab624a652c9e39909df74e22789e17cabbacebc0da45445d4da0a8da8ae,
0xda454b3278e642acdd436f550a4be2a262456781aca0001b16bd466b2421dd2c55dc132a4557e4a,
0x1109d1407ebf89c03c004f1a866250abdc0280c1290ae2df02c06ff5dcca0122481174c3f6274de2,
0x2b00d002f827aef0fc9d142fd05a501fafe3e663034ac4581e0011f4b80f07af827aef0fefbbf4a0,
0x432288a0024e036fe5dafd27efa086ef2740e2ae508b0a22fe422482c8f23769c0e0004303516,
0xa4416001254d6d8245ce8722177c3b5c6bd705414b0df058000388abf976bf5f8beaefc56500580e,
0x6a06c32c9187221895df7143b5c56d2aebd18dc137d2c03400229ed7ad67c56507da3f958166e06c,
0x6a1ea0b058005b610038001101e9016b5940e0fdbe84a15be8169380dbf96716c74362508fe56,
0x90afe59c2c1da3cbf6fc471b8151b62461c078ee77da7d303b0017103816a18360de0d8c4e43341e,
0xbf53cc8c2108400be86327000399f1906167c86a002fe59efd7e2a67ac630024e80ce6085ab9bb4a,
0xe61aa031a800be0c10fce64f03b00021be09e0fc50bf53cbf8e6084009016b5943b1aafe2703f,
0x3142003c000480f034210ee402183fbeb376e06a59c54c92fe272fc80dabd29b690b631d81e4700d,
0x48c210024207a3c0b01e0003f9b8860800059c764700f5ad65c15c6874a50d8f3a180e0581e002d5,
0x26909ec28d6e5e760148345197419d4dd044ca12f1781d8004375e9f83b001a1499a78f23e37da4,
0x1440070419b5e5d0ce0d14451002909f83b02b6927000731ca43e0f49ad7b20cfc7c0baea92a502c,
0x2f141853bc8fc201c2602d778dcc65053001d41d8cc435d29e09c0b23c146bac7c1a5325d6ef69,
0x8a23c8f9a10b2396925448ddd834672700008628145db24a547305100117470e2368760001614451,
0xda47916fd6e289079ab0a4328492e05c7627171038213a22f14453d3254c7dc1ae851000f32951b,
0x985065331fae9c1066d79e0289ee917f8160025180dae6a34a082fa59c0f5ad65c15c687621bf834,
0x470546b9a8941f47a60b83d2e2701e0d036914d45c40e0a432084e80585698a288be600e90f4f9bb,
0x59df88592b6a25003d6b5970571a1d886fe0580f0003f5493cc8c2007800be96718efd7e1226e216,
0x9263caef6a43453001f81e20f471f414400705c6c88160000fbe09e3043f142fdbf80f002401441e,
0x145914045351a4a6919c905d5785db89425836842453e4d94c659d86c1cd87a11831f71440067da7,
0x75551929d267ebb14c009259fba946531a46723e9068408e0d4d93e761966c1cd87a11831f708c00,
0x1f89678816011536c4870da2214423245d3896bb76d9f92816000539259f929e176e2508c23001d4,
0xb994c46e0174823002f827aef0fd524f323bed2e6a250660a4abdc005a3d31762c9b332dc1600050,
0x12aa40267b0a2623c75b331d86cd78636286d1db99051000f34011b4c8cc2e8500016d039ca708f3,
0x749c246530b20986752710a6475a610f23c07241a58ad08c0070362b2254b5c8045f730a4318480b,
0x30c5000126d31cc53194709e360050002ecbb5d408ce8d80505c451aeb1f4c926d31db730cc53146,
0x8f880691174a0f4834601ea82140005c5067831182d30838ff1431fae9c0d8980952d778c805f94d,
0xa4c50000231416d039ca70a0a414f3530f87811b80423000e81a3603e050194f34029646e28296db,
0x11c4150041000f8419e0c460b4c20e3fda560e267cc510016d5c00e729c2194f345e287d20f28cd4,
0x4c278984b6121d65e023000b017296ae9f2d55c0d891ca0a54b5ddb423737637e4b4bc5e2ee108f6,
0x3a06890e3c8ff60320fe295fda8f1e146ecbb5d410526731c153146ae8802b6c1a59d24375507119,
0x9841900126519cc104004f2fb6bb374b886291a06a2504697a2670571a1d884340da479140708c50,
0x750a5a3b1e0862f1045c066820bc7a91eba45dc1201bb48e601df69b05d20640007caaae9120648d,
0x1b71ca4819001ae2981f003374b9b8764a45c3207f76b858e8158871a2439163c8fcd93d1f283639,
0x3d20d364195bb1641077519123edddcf0160030571a1d104fb8a31e8bd3e41819594c531e50ac523,
0x6fb1339a130640003c6a05a4007afa08c1fcdd2e6e0a480f6b85b2d855d97ca396fd707f42c8f23f,
0x7627787a647e4500019d6692d11c00c66470180c9f806000195b40e10cf3cc441000843c864a292e,
0x8bc1191f48749194c1d6141ad66ad95e1100440089a6d7a050000471401100007046b201c00da5de,
0xbc506b36f23f13a601d60440075011b05d2435194c3699f9d6142b66b59a65d784844d0440086cbb,
0x16df67ad608fe8a4c42c37642090ad6ed32499ab2f65f3860f705e99e82701a94a95db9c03801c11,
0x150749400e5c4216a0f2c3a288b09209000105675f1f8bfafdbf1be176128540e5c77c1d2503cb0e,
0x4d09331c780e210f2c3a506a21b8162c76c240016ec58f3de44d001650904910c2400167bf85d,
0x5c4a52c0d83c8e183d26452274fccf70b1a8b20576c240024e6e024c156ec5885941a8c527181424,
0xf0389843c0022e8ea718144d0000d73f2e87621091ae0f8c46656b5968a59f05bfb403723c8fc0e,
0xd0250de731a2968135a0cf68b33c3cb923ad32971ce3f6f0d83651148ca736e5e0900020c228f2dc,
0x6b5a558c180003f6fa12856fa0916a20b047174e8762113925c3931cd0446e170038e083dcf3cc85,
0x2cd110f000415e00634c791946057b3f418000836bc738f2e48e8f8c460d465303be180601498050,
0x1d194c0408f098674d149e66108420033da2cd483c3c33e8aa5b1ca528c024409ed0d1be389e9a3,
0xb60fa5a932cccf444220008e17a0f9e90d230408f03a0e261138006a47d8b6b22385e83e7a7510d,
0x1f678ae81a060004bee7d30ed77ee4b2dd20f042b704e8b55c8e24268c2c5863c8fd0d914223672f,
0x682fa5c2fdbeeff5dc18088836bc7391e3c8fee48b4812385e83ec09e90d2303a35cdb9851548c6b,
0x8aef0e41800179cba1dd3b0e21650135a8088005a882c01c5d3b0ecd21d885313cc85942b1134ec,
0x2d063793cde18774ccb9c5315af940ec8c81800305c7b790b400048450fafa088009384473c18,
0x73c185bb0571a1d0eafa03afb3cb0e4b96ab548424e503985986c18002ef0e56ad384f532356bc3a,
0x9e0059800a05281068000f00d155cf0e83a0016a208430f000be80e5fefdc3849bf83a0002293844,
0x488a9360d61b9a4a4e5ea94260200aa184c028001f06c152b2aea93070d836661452ab068b404c09,
0xbf6fb3c9aeac6fe84e27191991ca3c8fdc205f1c2962c1648f76e0f69c2193ee5a59c1330b185c1a,
0x10c49028000484573f05c797f2963c6b87284c1a001710e812115cfc15c687621be80e5fc843c250,
0x2e82400305c78168a0a58f16a20b046cc2b8483f631bf06000090185ad650281a0f00d156fabf6fe,
0xd3ebdacb1f288e8baeea0d02b000180356a20b04b46ef701ca2be0ad3de177eafacab546d320c245,
0x8856a20b04709ca6803f5318c6fe12d6a3c8fcd92c296a34b26e523090000356a20b04701ca2be25,
0x909a330a0b834c009c2519a8251c582366109c005ad65091ae5a882c105209000091710af0571816,
0x731c25302b000126bb05718c56482d876215a882731710d036915c2149a68f23eb951703ae60b239,
0x90a860b0778fd1d35c6b83e620f43a000290c86f84a3b9ec0b68c09a903a0030571816315928856a,
0x9882a0020f9786b0fa7d11c0985673de34b262668c1f310800015d046513de0a16766a0f8000d83a,
0x4bee73a068ac83a8c6e388daccea3890ab968c2c1df2f8fc330aa0da791d01d3e419d4109450f46b,
0x1284ba515e50dea735978002800195622756c83300289abeb91282898b5b79995622756c828000a2,
0x2e2860a612a4c1702ea30a028002f11a433002ecbb5d40a06d48cdb98b5b3c4cf779e6ad51752433,
0x725c4578280019d65d4312d787124ba1df30a800bf6fb0aaff6bc738f23f8c41b0d03691e450e915,
0x36e310a43284a620d03691e4502cf175294ac2b5d6c092f9de79a7b4bd491ccbc0aa367cdea83178,
0x22e937a06d973250ec3a000e84b9313a99ba0283390974702a002fa03ae80cc286e33d4b32591a42,
0x915d243631751194c03491d9d8982aba8738f23f06e960703a4751531e421bc1c001d72e2869e029,
0x82827000270ac0d4f56a20b00701ca2be0a57621895a0af63a76d710a2efbc03fd3eafacab588c30,
0x230100003b8636138e0f0e03800117b01d2465304254d628c30a800bb9aa3d828000120353d5aa3a,
0x2ecbb5d40a02a70abd56eb0cd9a974970561194c10947134450f4834b50e01001a47860db38e0f,
0x3d547378665c03a000810402a0e1e0c460d3bd47378665c010001055be075f59440838001666142a,
0x4c353129755c871028006c9ee8984a00117b985f43753108003791c51cd283ce30ec000a8380e000,
0x8e64268efdbecc0bfe9a4bd68220e9916b20403a8353e0e2ecbb5d40a03b5c158109c2b15d243519,
0xcf8100000a94603d28240716e09c1631592ca8858896a20b003e9ccd31c06805269a3c8fafa0b35a,
0x37949a1bc1e2f5b9c687621ac5c2c7117a51ef7a66068a789e4260700004822059629416a1e452,
0x5ba6209a86514880de0d979bb45def7a6787410d465134313b7764f20e47af881ac2b46880ba501c,
0x7a42605c36982826ec684c41c001927d42c1de3f48c6f36638849f14b8e815868acb2f7501cc14d7,
0x8943d33a0f978896ee5c45de909000a2e89cf41c820624b07736e39909f57cb550a55c8491c98974,
0x3600a76c518275754c891c288421af41ba9c21000d70916e34e3a1ecf75169d979bc09c0024621,
0x5b8210012c47421942081886d6a5dda49745bb1c056472442475e251c0cead25c749e9da5176ec21,
0x185a0dae16cb615a55f28e5eb0b0778f23f4b8561a0f48372f750216fcd91d65048d126a73c7773f,
0x6c270021c889c245d317bce81a2bea14830d415835f151aa30bc6f7d20f51424001b8765707f41c,
0xa24fa5c8391eba02f0cac67806c26a4c280033d1b69309e1d06eba20c40b1f0c0a000c7015ac6ba,
0x874270ec00886bdac01b436969e2797c82651e933643a00117471c2885f2af41ba5837001ef7d2a3,
0x47b4dbb98e561787e9025d4240012e3a068acb2f0ec6f364d7988280ec0051d467e1f220ea3a5a44,
0xa8e851bc680960d48d12a61313953ecf4b5708ea896b29e2b0741d243645925192200c7692fa0483,
0x980240002d0937986f07cec24000245c1f8c4df451cd935e62090000923a206718603bc4da38e241,
0xb0778f23f0ddef0916e03b0571a1d8861bac41770a2fc7131a8ce81a1d9c4eb2cbe852e6a4015a2,
0x7cdd8d341400379530c9915c275007af6c506dd2436934c0409e6473559de02267cc3b002507d69f,
0x32414a182f05000a76ae7c835000350be0d0bc0091eba0301ba4cd597814836814f91e11eee99a73,
0xf64703005a0d1e11eee5603e899de7634d050007cdfa5d43e000050fa600140010319981a20f400,
0x8955b0746da4c140012edb5468e242a78eb35c77989f45c0e81a2b2cbdd401c350515b0e81400014,
0xc4da38ee3e4bd70a143b326451a08143531ac1c2050008f23f0ddef0ec810531368d70a14684c5c2,
0x36c240002c909381bc6815d7007400091921d4c50af3d5bb2a2161d88aac0502cdaa3990b55db4c0,
0x90003a068a15387c477cbd460d51d55dd401c6f3d20da787b0f6479e28601488014007e1f455e62,
0x74000d491708d34c5af074e8a8eb2d823a01652ce8050021c56e3a3ba710d4007e02455c2990877,
0x481464bf3d1b4d568ddbabeb9a1698ab0311a025835314f94802c0cd5245a05d447847bba735610b,
0x1ce045d30fa8c170d0360cb1c91e454540c7506b34278a0806b4dd00960d98119a053ed2d5001400,
0xa4df20a64255c7701800091700156e2461c88625af41ba59f255c7736e42a80291be12a4e62075af,
0x18058ee3f7c42c1cf6a909466b0be810d35d0910da45ac10d01400de5294614f4ddc2886bd06e96,
0x7c5a94b9743a027014000163c8f82c1cf6a909f1519ac812245d1bd2f83691491436b0014000ddef,
0x94877909f5d99bd018000853cbf6fb682ff5a014016507d69f5a6080b0778f1f87ca41a8d2c5c296,
0x35d17989f45c219400e81a1a0cbc146e01c05400a8c148e8810a2718601400222af815050004b129,
0x5a184bfdd9bf5b80140001992941f50b0778f23f48c6f36638849f16fd2e0577986d26c1c06001ce,
0x60e608ea1c409bbaf98120dd8b714b16815001715a184bfdd9bf5b801800bb2ed015cc7296eb0c06,
0xde61b49b070500035e627d1703a0680532f050006e2f2cb6f3765a0bd5700dd003a207159e9a5d7d,
0x2dc1f3b05400731ca64ac39416e7d42c1de3c8fd231bcd98e2127c5bf4b8154f2fd682ff0dc14,
0x3ce5079a2d9c42100170c3607074007e3137d147364d79881c0037986c1503a2f81d3e82f0d7d015,
0x74050002a0e1e0075f8c4d1c4b9f482dc3897117722270919760210554c940c505400c156e60485,
0x7d1c3989bea922dbf413025afbfe7b5196835c050033770005bc43301814056ffbf5b8bcaf3766f5,
0x7d1c32d20f8b545570050016ac0005d3b0e71444875310397073c2d214f37e313ac7794477c84b1c,
0xc090ac8090000d0783901800be8050341673f2e87621064415b40e5c34e214f3941f8c4c9b4c511,
0xd912b905f20540066345d92417c81400357ac8130004fd3b3471613495317e3132e4469409491511,
0x4c00941f5a7c2c1de3c8fc14055c068013ac83771a1dac71ca8df8c4df482e0f51c2e1bd4505000,
0xaf6b5c3d0dda8958fc2e82c6b475151de421bc130001404c130011f0563b68c15001c06602babc13,
0x10016ef0fc065a8094f015701a0662b2abc30d5e45728135c42d820af8723a0140004caf1fe21,
0x660202656ad0dca702b20c245040186fe9f040002be21af6b54376a2563c0ba0d06e967c86755c10,
0x8f23f364298e0b07c6967c8b251c1300171042facdd84c4dd96e2fbd0c0d08c10002ef0fd3c055a0,
0x82c37102477d19da8e26121f37ed9004000c15c605a215a9c272b044954c0fd3cd0da06fe12a7f5a,
0x1004c0d5a9cac10c62beef8843faf53c055a066099acab50c2457490d751194c36a2563c8fc2e,
0x311996f81706a135c40e1c9f8c4c9b8f0f2444a57d20b83c8f9973670338038000403c10c8a12410,
0x46fd1ca3c313406f971a2b322c00e000055ad6504012c15c68740e07d6ac10520140073c455fdae,
0x73c0e08810bbc3f01805002facb97cb564887621d016ec1411040005ad651570571a1d886febe967,
0x1540a00001009fc7fe06c0c03016f82080d03cc11540600001009fc7fe06c0c039000a014820340f,
0x122ab39a9024005304d24634b39a903800004027f1ff81b0300c05be09e0fefb0191a5eb4303416,
0xbf6fb0180a114440e56ac030e7174ecd04f02621bfd254c6135dc9491649b82df9409a0c00e73d07,
0xd33057020a8eb2c882b2abd5c6c6420c2865542f3a2ea03800004027f1ff81b0300c05be09ebbc3f,
0x16f80fc125480f0000e0356a7020aacaaf0c2081887f9163a74e20756b5cc40e000163163dca56a,
0x849f50a40d00001009fc7fe06c0c03016f80fc0a0253c03e51d2b4f0380e00001009fc7fe06c0c03,
0xbfeb2abd770c2081887f915e274c045d15a751d5ad4a8cc62d70b6a8813145c7d70d2ca8c7790b1c,
0x40001f73304000004027f1ff81b0300c05be09ebbc3fbf6fb0180a0253c03c0e055980356ac01c0,
0x74c1c0be47af2a302c11000c51d612042205727186e3890a8678b35755a30b02f91ebc2a0b902ea3,
0x8e28668c2e0be0b91e9e7d026a8e8b02c0756abc861d24340c4c283674480226d01c005727186e86,
0x68198034165ab00702ffacaaf5dc30915d4041f5a7c2c1de3c8fc3701db104407000048807d48c6f,
0xa7d930b0778f23f010370440800001009fc7fe06c0c03016f827aef0fefdbec06028094f00f03815,
0xbec06028094f00f0381568198034165ab00702ffacaaf5dc3001c083163dc15c68854c70806001f5,
0x7f1ff81b0300c05be03f0253c034165a807019b17280400400004027f1ff81b0300c05be09e0fefd,
0x402
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1403 73 0x40000000000b7f800000000002ff00000000000016041000000000000000000041041000001914900091001d0001001911100181400000100901999010190486080840e442b00000000000000000000002082080000000004004004800004000c00000000000000004c0440408cc8802308001891c14800000000000000000000000000000000000000000000000000000004000000000000000000400000000000000000000000000000000024c00008450030428840000000000000008000000c000000080000000880200001900008380000080010008800018010018c000403c2080083033380000000002280020c310000000000020200000034a8d2860041840159919cd7cc200008013011c40000000002000024a2206660c022a022400008008219991999981041041042aaaaaaaa820a28a28ecceee0000828a28eeceeceee8000088008000228e38c38a38e30eeeeeeeec8c88888d1c71c51c410118c3450c0147147777776e777700000000000000000000000000020000000000000000000000008000000000000000000000000000000000000000200000000000000018018238838a2823fcc0cccccccccccccccec40000000c0cccecceeec40ce0c04e042c02220224c4e444d44cc0c0008c8ccccccccce8cccccc400cc440e000ccc20002457371735f9bffbefd770ffffff3
      ((0, Nat.shiftLeft 1 137) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_3 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 132 (fun hT_132_0 => (split_var 133 (fun hT_133_0 => checkRef_sound leaf_0_ok a hT_133_0) (fun hF_133_1 => checkRef_sound leaf_1_ok a hF_133_1) hT_132_0)) (fun hF_132_2 => (split_var 137 (fun hT_137_2 => checkRef_sound leaf_2_ok a hT_137_2) (fun hF_137_3 => checkRef_sound leaf_3_ok a hF_137_3) hF_132_2)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
