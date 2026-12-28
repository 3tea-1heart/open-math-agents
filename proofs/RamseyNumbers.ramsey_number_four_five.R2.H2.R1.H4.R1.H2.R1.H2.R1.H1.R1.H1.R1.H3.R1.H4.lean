import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 28, 66, 37), [(126, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x4640a6b0cb55da38053c8a400104316a628000c03051966d788999079c416a43189c005c57244226,
0x1b882c1c8b00067e014f2010010c425574f19f8ac004495768e014f22a0017844a26641e78a19b,
0x2c598210008b88459c7b2099421000370de2108400116460dc8b800615966613e66000070126462d,
0x215c28a8004311b84c5e519a5721c270c0c65607500323ede77b938054337ca2c0e22d824844a97a,
0x51a19432300002107da58bc0066d9e4640a6b0cb3751a1f58a2ee2a5cd896360153c8453a1969546,
0x841704c1d6c633002027e53c8080032e3067e31106027e53c8c8006b2018c40055d125cd8d8bdc2,
0x5191f6960c7082105c13075b18d00068602106286a5ac79d274f0fa3f51b47da46952f831eb0a5c0,
0x62dbe065a40a6360003149de75ca348650c86cfa4214f62c9087c2b8796c6bdb312d9309e350011b,
0x5ada05f217848d259627451f5026298aa32466338da356b1f9104d2001a979441642348650c53d89,
0x62d196f819692362963537e29001ac105907e634025f5452163be1886627000b62e179560f885a11,
0x691471b9088d4008a6173bcf851d74635c28be290021685e170019079e288a800864ef4321653d89,
0x561506258b331be065735d1a40aca61299337c275c5b34416d8d8006a5ac49e2956150624cc6f819,
0x89c008aa2789c00595668a558541893817355cf78d0003e1065d18953e29002348d63689e2989c00,
0x561506258b331be065a4695470a54d795271b9088d4005fe3489d9b466168a558541893817355cf7,
0x795eb331271a50e5b4536ce0c09d930444a7ca37002354490c5d18d51e2f70a350011f535a58d800,
0xa5e549cfa8e0f21ae07130927e6390016d14db309d9312c4a6b1af7c8440460a8e000691a50a54e,
0x2b800690ae2b8006b1f91063b000f85e5741718d308cc728ae4d89a439e84c0ae001ab7b8318e800,
0x2d0ae0010c3bd7c8e4008654785dcc540f85e574634c28bdc071c2b2b829795eb8e0f21a4cc53a39,
0x55cf74511966df58a8095c6368e9223ea3b4f0ae8e5585418962ccc73019690a60a4c27946e3ed08,
0x5fe345cd6b411be4659b0663d000a637ca589e3c000df2d57f37c005e16a3de27001a089cb52dd78,
0x3e0ae0016a89e1655cb75fe298a400561506258b331748f1a48f5785aa163d1043d57d8f0002d4df,
0x66dd186c0a6b13c3e92278d2f4421c8f000880f8885506f947888f03fd5c8a4002ba3c8a4df5e56b,
0x8f5c2085a570c850308481cc60c93d7b8fb4d8840014751a398f4005418962dbe5cca66914706546,
0x209948c0002d4df5fe345e4dd8a61685e115ada0452127d4098f1128c19b679736351a1f40a6b18a,
0x6540a81c3279c157ca2d836304a97a2c5988c0008ba305ed673ae30002303707c62194526300007b,
0x70c0c81c3279dee5c5228721e43a1f8f0003be395997c46d4d84da570912721c307d9b679746340c,
0x83d8f4f029785f218901001013ccf62b0ac000dc3ac7c6219458160002175997c865125361a5d18d,
0x89af404000adb74f4911c9af7a02283c290d9ad7c922188fd7853c8f8000c8386b5e7488334d8fd,
0x2e4bd5559312d015c5e77b0324be07744210ddc04040040607538217023e649e77b02a0ddb783c91,
0x8e20a71c138fc006419279dec10d954c1cb0dc4964e0f0a8446be3e000f21a5282b22488cf056551,
0x8fdc072c214c1e37a03c0b207404000adb309d9312daf1120f0a5f28fde816e0a04c1171e3f00053,
0xd9ad2d1223ea38000dd4040a66c5c8aa2f1cda4701c70a42b795eb1a6383f9eb001a96b1015b63e,
0x12e380a9920adc072c214d9ad81c388f8006de386920f1719b029ac244726bde808a380004a6a5ac,
0x6b23b66c0a908008fc4412a0f90400701cb0853081de37a02c900003c8ac892233c159544bd55593,
0x914000299b8aa3a5c5223f49290dc08bc1f635a50ec176be440002b6bdb30ed8909c451120f90c00,
0x5d18d8bc2166e400f1e84c1cb63d7c468dd72c00902075f032375ee4682c63de84c240001123e17c,
0x906460013091a0a04c11529d8866460005346e399180012c4c64d9009c2b6ce400018b7015091579,
0x125930dc2a83daf11247001710adaf6cc911102764e0f0d9ad0a5227c8fd13c902ea467a0683ed47,
0xa46e7c8fb51c5382813045c792000915795d18991c2b91a176bdb33bc2764d479064600190649e7,
0x918005b6446a5cb90195919585418933248641e77b0490dc6183dcb0002b6bdb32443a09de81860f,
0x376308f2208850191c006422a79dec66c4c6540a6a4490de0f7452f9197462647089ec001103d57c,
0x20f0d84a6b5223f44f91cba8e23946d4a82a49001478f220884f27ad235915a8e0cc8e0005fe3d,
0x438b49280078de81a0723fa49001938e249110226be380020f925a912a49001e37a2381a0723ee38,
0x678ba744297c8266464c51e3c88221404b40023946d4d52a078346b071d9930000287366e4b000fe,
0x53a213c9eb331288f8b4001223f44f4f24a48d362d1b71ae075354e8e4b4000b4375e192da991c69,
0x4d9da765b78b64b7c8b4001478f220885eb5915a4b63e33101000b46adad0e207536398661788147,
0x3db44893d92dee8e99e7c82f8b6087601d2d0008e0b481c270c9b37b82203d2282cfd4393c1ad23,
0xe0b4001ec5c42b919795d18963550925013be398c17c46d4d69546374b412c9211a40108fd43e0b,
0xb92f48b22c0072cb462dc0542455e574635018bc2166cef5f0dd1f51a63dbd4f44b3fa074d9ad,
0x51dbe594791ed2a8b87b0017a59cdc344791e4006607b58c0561d885047b001601ed885315642c7b,
0x7d409908b4309796064537626641925418b8a9e766c4c655ec2983912593199d181cc64f14d25909,
0x8bcae001572dd7f8d14f6258b6f974295a48a6160659b46484000ae32d572117889da03de1145212,
0x81c6b3c96d6be4301a3f34400171a48dc29019e51a4f25b6406bcb4000b738234561128f574635c2,
0x4b400696071706b330d100009908b43314e344b40004b901935b4f22b22488cf056551554bd40400,
0x71d012d1f54b4f25b5af6cc066a1ac09d93129a483c5c0cccc81d4e2d0003454e3305c1a5a479429,
0x882212d245919585418962d6d3302b901af0eda96b0067d648024ae001746258d5422f8e5c051c2b,
0x9d9301a417d4091ec00916468a5506258b5b42b901af0eda96b0067d648024b4000d82ba368d566,
0x2b9815fd7c880c22de218d964330b45d189635508be3970147171016902b4b5c23c96d6bdb3115ac,
0x2b8003c8696a5ab1cd236dcae0016d6be43019f58fc09210001ecc030578212273dda04659b8a971,
0x4b5a96b069244fb5800012a436923b47c09301f54512d000ef51c5c691a57094e2b96d211ac6bc45,
0x119028c07d5147b0000a40f691eb001a96b0693ed0e135278e8c0489cb0016d871af6ce1b09d93,
0x1710acf45a9a02ba175997c70947581cb100736d0fb1a5ab1a1ec795eb90e3b0243d7d603450ae,
0x6cc331142783c84002275aa162a6183bccb8654e6951f580002ba2a89d6a858a93bccb171a4294ae,
0x86d144f11b47e3a68a0c4d81b76097000090f5f580d1472c0051d4e70a07345663c96d211a86b1af,
0x7ca1f4da1e7621b8b51f6920b29436785fa099cb000406d1cb8ee435b5eb795273f50e87c9787a05,
0x7842672c004f1a272daf6cc911109009d933ecb783c364d8a90a5fa785f2099ee0016d7ac220390e,
0x315fa0993f785e1001f58e9e80244f7ba03814c50c13f7e9cb6bdb32444409d933ee0f4d829295f2,
0x2198835c003acd72c0b0000ee3c06f56555341ee001af6cc4409d9383c366b429295ef4d80913df2,
0x134fb1ae1f81de15b61e86e133acb06614c0158762141210005e9672c0b00012a458b03ac006614c,
0x5386933097000ae3309a581a08a9710acf484612210ef85d665f1c23751925da96b03149cfd72d14,
0x3d2183bd71642191043f6a5b40c1ad25d7d4b0f263d362100025cc0375221a50225c0047d2769502,
0x80514025f52b800858f43de183bd7d2a4678652c3c98f4d9a84f5b75386b81c970022f211c05aa16,
0x19d3102da96c1285b5b94580032e312a40b701e70843281cdd0017f25cb725c005a919681ec6b0c0,
0x538216c0b7331c05b46702da96b12863db74f5160011b3751f691a5830a527d4e0854b2dcba331c0,
0x3bd71641928643f4d1b40f897458f24096d6c131314dd489ab49c8400116300c547da4695312949f,
0x4f24a2499f6893687cb78796570947038ef7621706e1b8311f248006548466d9e2ba16670f43de18,
0x82df506ceb2c1d725cb321886001886514925c00218576150d44d4421800451f58e809489f93f649,
0x7096688221404b0000ef85d665f1c27ade549c693f61f3321e26a1b7f2038161347da50880e13e0c,
0x10c42641916d1713d2115aa122b9a066e2f702405b492300b03bc865997c7090e7ad277944300147,
0x3089121800465ec8c4860004c9016d44178305a180914025f5210005e5746258d308df541782104b,
0x8c514025f52c00066e2a5c4b53056c452407d40990a3390e3124800451f5026422199b8a82b5c9af,
0x48a423f53c67da15e226440c25b61c219b390e1b3ed1b47da44da0c0a5d87c811218002b9197b0c1,
0xac86300c1361784416d871af6ce1b09d934b51f6a5ac69091294fb915581b8cc21000451f58e809,
0x54088448b727c920008429488914e05608400220884ef888f03fd5c2180085a175f0b066c928a884,
0x8cd785c5108716d86d1f46da46960c211c005c136cc84000c0305785c5108721b47da46948462dc0,
0x8685a175f0845a96b37c84001a02c19b8a892451f58e80948a422119f8c53c104fd8097121000,
0x5418b594cc2dcb42a4b400216860f83d6195418986a1c5f5045e1732d4d80016a2d4df5956b8a492,
0x8a8b42d4c15fd65452296fa177d550026328cc43001785c64687172308b485e19868b4000f88a558,
0x154e138c7e3b4de2bc920013d50cc9210000f9b47c03d6540c1ec003487b10c8451cd8249a02c19b,
0x685b34bdea0462d834b400042031f02c00081daf6dc44248c98b1366b43824800200837c20d2714a,
0x6b1f902cdf00084248920021c8790e87cdd001122d21c440d20016c2d0b4001732658d2640055c67,
0x46d504798a349732658d7a07b178b081c6a3756c8552f229af2ad9f6ccdf210904461f24a1d24800,
0x499f47a4490460a3ac00244c9141f00709c8354a154e138c7e3b4de2bce000147865be7061a84e14,
0xe1ad06d4a155366d0e13249c1f8e33b4de2bc550001c645f00500a7c8ff000118b60d3bc00629e2,
0x384e31f8ed378af380005b12f2d08a6bd9f431b31114d6961385207854322ace03eceb3bcff82e0d,
0x86d3c84d9f3814a434008320d8b4ff3fc002707f7c09c0012a5e8b1660eb000e0208dc3787e38000,
0x64c4909d9044c005cc996258d7a07b540b0654df154eb270ea3fc1b6d10d489ad7b42e15400374fd,
0x3814a6851680a3102d280003e255913ed354998a5406c711160016c2d08a915b35418b71240654a3,
0x5249761d414a0005b0b444e457a95062c1171240655b36c82664c2b640494b00091970871e486e13,
0x2059637800370de1f8dc0012a5e8b125d8565941525872c4003a92c919288712a5e8b186d8565a13,
0x62dbe9019551849686022bc0001587504050012c91a1c86e132c4dc47082378ed5ecaf25c8200169,
0x2451c002468721b2c59f55d46915be540de001423f5224e9ad2c4002bd5044957686028c40b2bc00,
0x62dbe712406552c3bdea4712f5199f208006cdb20a82b64d901252c001e47a86c228fb421af489a8,
0x8203564c344a00044e46378ea458af64e0a198a0448af0005844cea44c004a082324de5b0b491550,
0x791162bc0080a3102c820005520a0d0722d645e47a92844caf9196d1540086cd2541c41b108489ad,
0x1204764c47001a12083e1219311d95031f0264af5b12f9018b7a950095126cc672bc00918de5c0ea,
0x448005b2406552c11cdf3799309c49640de000a33a8c91fd1c099927982b0d5af7b490488fa37800,
0x489a86b5107b573265896342e271507c0ea8ac5044c006fdc12bd5751a3d86d506258b5ccde91a1c,
0x32c924485546e1b44d6c2be395418b710de1540055c67684af4bdc478d223e8511d1af2bc003761c,
0x6cdaf0fd9055c447382764e0f0d8af0002b22990649f712593098920022985d686699d681c64656b,
0x13c241a16bd57229ce7a092265d0248006a1e32408a6bcde001226a1ab6b5e349c304bc8a6d19f,
0x69126bc74115a47405c4d0cf3a94b20e0d248000a82b64dbd63d353c8ac892233c159545552f512,
0x6f58f4d4f22b22488cf056551554bd2bc00654af3e8de249ac8ec40105916400911df02642c81d4e,
0x4d8c94d5b71ad4e81d13001a86b23b1004569009171f00b207538cf24d326dcde0004b10a4064d91,
0x4893644528000838354b471136449d26ccf44c006adad0c13b644f24d51c001bd82c834580048911,
0x4b4002285a7a1e381c2c168006cdaf3789011084459133a8c92a1286adad78c314bdf87783545800,
0x641a411d3409d9347ddd2a12d0009024511510001a1e84bda1535a570e071707f235f033c1e52e0d,
0x6852f7a1f67dc2c0a5a481c5c538cf4b40053636529a53885c510003a8c94b5446b23b1004111591,
0x6bd16511934b5a86adad1103683c5a001224b52d00027125905100063d16458004b4838354b04544,
0x8341e6442a048146bdf608812001a86adad78c300d99183c2a088446bc920016c2bd952491b169b3,
0x4b4005b4233c8ac1a62488cf05655122df608a0a52cc433d4e23607458006920f1703381d4e33d4b,
0x485c28033242078ecde53847728cf4654b7760d2c4833a9160004a6a5ac458906bd160002b0a992,
0x24c007a1f62646274093001a483c1217033242078ed4e33db724c120014464c92488fd4b5166920f,
0x2b22488cf0565512e4bd555932492d488fd0484a08da96b0694f1a155c9308a0a52cc433d4e23607,
0x241af5b4f22b069892233b8f01bd5934116588e75386b81d60000c433d4e23607458004592c5b4f2,
0x3c159544bd5560f0cc2281de806996001601144a64daf5b4f22b22488cf056551554bd614006a5ac,
0x4b59064c49688006159f5b5963c99f0012c6bd44241ac83e3b10033026077c01a67c005b4ac89223,
0x70dab6b4306d03f641cb64c9224c0009d2c5b4f22b22488cf056551554bd72c004899f3f5c30002b,
0x8348370c006bdb3240de70c005b5963c996001ab6b51c0c4ea6f5f82c4352a1de404004059524da2,
0x185658126580012caf64d6d3c8ac892233c159545552f4af001856905c70d6d658f24593652cc9,
0x5b56c3c8ac892233c159544bd55593249223f5964b42a6458f101a94d8690c0c93108352d3882596,
0x52c6933d13001c34d8de3e8c92111b44cde0012d0a99163c406a5361a430324c420d4b4e20977400,
0x88cf0565512f55564c92489dd6bdb33798f44d8567c12048003e8fd46c5a32d1f691a58304a6a54e,
0x488de689dd63dbd4d5916c89d26d3233cde001af6ccde615a463c5c7291932c5a24cde000f22b224,
0x6adad78c310c1f86d08f0fd903253063dcb64c9244c00379a86adad24030645af6d1126403f37800,
0x2113163d2c3900037913488fa3f51b168cb47da46960c5394b33c696a44010445645906bd1237800,
0x7a1850018f689856905c7291932c5a24d13001113e8fd46c5a32d1f6960c5394b390cf528736b1a1,
0x4c98572d126444026da93a83013de644c00649f74d530325cb001b26c1126403f67c0033cc426930,
0x2bd95658125c0de44da86adad0c1916d03f641126bc903912732c5a24d8f40412001223911370d9f,
0x108402745d6b1bc2f09052cfa8351b154005fc555e5745d9896359a679505a2208be212194771d1e,
0x1701907cc471d4b4e0838245a00055645353c8ac892233c159544bd5559312c2a6dd4e1ae0715400,
0x835b146c3f3e9bb240af0011652d3882493001353c8ac4d93b892233c159544bd555930a9b7539a5,
0x3114e6953081c1f7a0330e85b6bdbb8356c08c3f3f5fd83db14f14f09dce47d4a568e22bc0052d32,
0x388904f1bc6854e6954f07dce46e0d52cde168003f5115f4e2001a153dce47d4a568e2378002bcbc,
0x6844c53dde7383407da48242304db22bc006545a645921009b175a96b0307980924cf25c1f22bda2,
0x2bcf22b22488cf056551554bd154005c13572d911005d6a5ac0c04679a0b0251b7a5f23e8904f1bb,
0x6f82969019168001558962dbe065a5538bc52e0c061e803810901b36dd32154001558d5cc5a12d93,
0xc1e6025f2168de07caf635c76140f4c9b239000691a508d4e6c8bc4c8de0001907dc72bc006258b,
0x24055000bd3596235800170af6258d311512f555589933584b5386b81d01001704d5cb6444026da9,
0x4d93b892233c159405a5538bc52d388320946c5d644fa058d65458962dbe061e87c00e02640909af,
0x18962dbe061e8038106ce406554464daf129a96b0366b490488fa174004714348855478e43c8ac,
0x53d12001a46960c5391b174e43c15b41d5464c4b1289228dac488fa4f1a17354f4440056551358e4,
0x444003c10756d07000e43c0f956d4841cd65519317c4b248a381d220ce0f8284a6b11b3e93c685cd,
0x52d1107caf6258d71d125614e2759141d59544bd5559312c9281c331ac2c83cf27c04a0a170025f2,
0x5614e69507170af6258d565513109d644bd2695564df012c920251681cf20cd7083c4a0a1f215400,
0x44c002f0d644800168407c85a0003e0259e798406a430444005d99a6796888221218556311e444bc,
0x18962dc45cc47655109016c658006b5ed23d850019383c48129a96b1bf0d9ad8ad3c4891b3f4b4,
0x5ce2d4416c6cdaf3bc1146e0942538241ac0283b7c1db0601a758180018b71047656401456c3f5c3,
0x1732647b758005b0672d1af46c74425cb001582f15464c4b1202a19870655bf6dc3d469266d1e4,
0x85ca08651b82c594416c775dd00158550bc784003e24585d5719e19869a16cd1b3492f6fdea095dd,
0x424b4001704d5e462926774007744b1202a6fd1e631353d5b785d588661a46cd23480064de13e245,
0x3e0f578593198b4000d2218fb061859152255ca070da144ddd4416c19d2f6cdea095bf2d1cb46c51,
0x14b8660d46d13000863d54b478835c0666460d6f1e40b9ad46c90488fa348002543e645d62d17c,
0x7a88e49a096dd0d229cb0017019991791ea0702e6b5e64887f44cfb239268258c435325b08a6cdc3,
0x6bdd6001917981c0287f8c55772dd68351b86cfa3753c2416c779af689cb0010d0456c6c9d6001e4,
0x1508344c54001cb0a9b7499e48b5d684e1446c543be0d8541b9190d6c499270540021b3e8dd2416c,
0x46d46535c83fd4a380e0001a12088200158785932f04b28c78655bf3acdc34a175f1c33f9851c122,
0xc1a9208006699d681c6464cb2d0df150f885d7c20957915732658d2c09c654eb382194305400213,
0x4c8e00011e20dbc8349046cfa2d00074932379b20540f7089c0012a5e99858d88014990002e67840,
0x3f9be1699b7ac0a7c8540014f7351b51a0a831c7088157d8fe0018b7794f388003f4e25b1266c98c,
0x5a0f8218f5561e164d7019991648bc12ca31e1954454b7a4826b5e648a422d0e04f090684e2689af,
0x7b00b3f8006b1f2241af03c226f8e20004a0a1f2174005a16b6805a001a46960c17455000bf15454,
0x3c10a570714140f001593c0f917c5f001565310b42c00661885594c42d0d00044089af3fc001059b,
0x50568351b3fd8962dbe5cc1903d9b6bd2c464904c8cb3e9db281226b5d10e12f81dff17cd65215e,
0x35800625be155c40659b678094643e7d4cb7c03a6bd6c7fc998b8dc59d984350b014d6000286920f,
0x47c55000d655d4f624cb6f8554659b06455001a17fd2f37000358ff83c366b5223e93c241cd6f11e,
0x7dd4b258fe6a5ac03df2120dc156070e1ad488338291b3e8906bdbc0391e7200f0005546d4d830cb,
0xa85d81e0f0e58b3fc12000b530565450121517916a203e0863d558785935c970641922f04b0a995,
0xecd60005441d59545552f455001e15405400190649f779e2a678fe5d9f23e0f51595833d5464c4b,
0x6258b510494b0d6785745b4f5370003e1075e5765d19e565552fcaf340bd47898630f650c896edf2,
0x48f912d931558962c4c900d6785745b4f50480065607371930e1ad0ce0f129f205429700f900055,
0x594b7730a919000785545d22933cf55956d190b7911f2190003719513240359e15d16d3d4d6001a5,
0x128297c8d6000556258b359a4190f85d974678bc8aa3a52d710ac270a522831b37d8fd46c0e4f1be,
0x4f0dc5d147635da08565708dc000bf2f14b3918962cd66901f2bc19708835960d2dd1b2a5cc37000,
0x83c560546133dc73254b20ca319991835dc209ad46d3c488fa3e4003e1075e57667a2a8e971488fd,
0x62dbe5d12d594f52dd6d2a6446bdf20e9e83e62a66cae464792654d8b9984350b014f9000d65c9a4,
0x2a54d19856325d16053c4bcb134d656f80e6cdaf4c9db17d12579483c10a57071414710014754189,
0x7c8f57ad726cdd24c8fe00190649f78a99b678fe0a85d690ae465767ca0f050cb3d4ff1858962e0d,
0x1e4995362e6610d42c051e400414fe624ff111f66bdeb3f8006f9c23fc157d9050001966d9e7b176,
0x13c9971d1e2b9b76f172110bf770a31e40050078630d3604ae00019624ff111f66bdeb264002b919,
0x240ba7e8b75855734ca3741cd5d91e3d58e378ae0012d359a483cfe594b72a47966e3a07d223f53c,
0x2f14b1c5711e58b7002105cae0541f66df27b064001a48304a175a946df20d9ad08d226bcfd4f04f,
0x48d653a0f390442650771c78479bc1e4005e58189871001147d409909e90494e1919312d95370f9,
0x1e495024ae83c442654e81c330e1ad1e400129a90d8317bcae001af6f11e71c997ae0a7d80e26400,
0xeda97d5273f44f4fcba2640004a07024390e1ef04800155931e4bc5381281c090e4387bc790014b,
0xed1e6f079000390e1ef0e4001e589064af7091e5958c2dd432a5cc265bc6ed4e125930481200006,
0x10191254090e593155892bc3b479bb048000e607538bc1e589390f041e23198f53c8ac89039000af,
0x1424fcba1e4005d0f83d5505b5cc6bc3b265ac0ec0015544625b35d16d3d439000bf049ac8ec41,
0x71d65478b72a43964c3b625503e176171da1e4fa49da96ac4a83dca0ce07538cf501b75b5326cc12,
0x5958c2dd1e221577348800174540f8264006258d15593084ae700093583b0001f47dc06881251dc2,
0x25270d8d67c85d3f5c008c4f05db37e8c54fc992fcbc390f041e2328c883d4f22b22405c0027132,
0x7b9e14d55b41d8c56555498d040c6f270003d4f22b176891d088c477b993358880005564c4a2b9a9,
0x2b8d602412000bf22088001424fcc52a4002209c11c09740ae64d76784f8220007a4d67c99310191,
0x594092ddef1453b74c12001745b4f505c0065412691a55383b05d8b68829295e549cfd2a4880e593,
0x5cbf784f841d59554d02f4983d8895b9e565d270c5293f4ee56e2352121691a540e246f94e1a49c,
0x7b9933404b0d9ad4596239d4e694af47883630930e400190c04659b8a9711c41212d931558962e40,
0xe43b6a58b129931543b0005c2bd1e20d8c4713b4d8c452d3882464000290e5a9795ec0ec001a46f,
0x3c00451228e8830004a6a5270d9ad301221c4002fc3b6258d1555164d1212d4e1ae070ec00191a4,
0x5c5590ed475d18963455541938bc4b655c2595da1e4fd1c5a483c5c20cc0465276adca0cd1683938,
0x300a00ec003dd065f812002118480f5e16a6816888221218125c0f53c8ac891795d99e88e2a3c0ee,
0x8320a07991191891102a6bc89000f24097d220003e0f5785938721d5f47187d0220c006920f47ccb,
0x1a58314e52cbc27000300c1294930019312c4a1c5a96b0f10d9ad5c4b53056c46c881a51652d13,
0x5e4bf224557858962d070482b09d59555b3340bd260f65b99724d1b27064484f27b9ab8712222089,
0x690890e5906a441190006258d1555164d1212d4e1ae07260006adad0c5f823cbb52c8e8209300083,
0x30064000f5191792fc640021c8761f488c0305276a57164041224003d4ac8917988cf03b95926064,
0x5cd8d17859001792fd1c1658c44d1e2f0af6255815593048710ec59000648721d225ab87c9349d1b,
0x5f48816522300c149da95c59010459001ab6b5270c19132cc046c9c164f8411e164d7812c382d607,
0x41c1212d595443b2f471129a93c4366b48822469458ac8916288cee1bce75386b81c3b000643ca1c,
0x3e0f520da4785938717d83d1f12d0432d782d5736345e81c380cdad03c00164d85d1896345554193,
0x1860d3691b050005e5762d83b00001008030118260d868944303e1688218884868661a0ed9e5d8d8,
0x3fc61710477c8e2158da164002f8791ddd110c00475bf11ca32fd72641927dc0b175a47ca0f05056,
0x6fc4f348c81c4006920f10d65165722fc661e0a3645bf7103e478df6f04419000641927dc0b6b02a,
0x6a5ac0d8712f8d5251726485d190001c4bf5c9906489617494120c86fc90479bc1c4001987828de6,
0x1c4c3321314d1b2190004512f7a871000f8411587859346517680bc12d957916a52d25050fa1904a,
0x1f480030fb398bc4987f381bc3209020c001921685d68169a0466198696a4761c3556c595c1519a3,
0x5a92535565718834d58c46926780fb254df224c84d1423f4640013c1c4fd224006443e0b8df79850,
0x11d519c124c00645e60b8800007d2007f3987d001314d1b220c005c06421a165a05a68119790bf,
0x24e193e9084998c50db5240df0f9966441853e450600030cc836c8368c93865084988f6b58c4d883,
0x2d8b8560f88596b6811706000600643d51085a175a05a6816f465e42fd6a494d55956c20d141c5a3,
0x730773f522495ed20c0068e042c46400216860f421a1951d1d721c70858d5d1043d57d168000ec18,
0x71c136482604c005c8a664a0f19861318a5001cc750a21ddbf3f525790ef14cc2214a669085000b1,
0x5b57d332406552c511a264daf01dac0e8067a0645688330d61214793f525790a530853184ef829bf,
0x1212c7c8ef294001e4b13f4c3495377922d82411075b029400721c708461000f83d629561506258b,
0x6b4330b20f1904a294f22b1234d9c963c481885d35992294005b4a57556433056481f34c0537258f,
0x1748004c00295d41e4b13f4c3495374e9ad7922d8241b045b05b4f22b136189c929400085a581c38,
0x175d1294005fd802f8135e5746258d309501559341c4b65559544b91851d2956f791253e84313c94,
0x2c5a410dd1055923f5342d400174d6648b1000fa1dd42730ae000556258b05e406552c510a600077,
0x2b883214c32d4001202664972920c22dc004762d044854e93782485001e4494ae475bf71c48289f2,
0x110000a02964829001742641762cf83d6294b12d561656bc076a5ac0183a7a0b55bd70330b76fd1d,
0x2b062725366a1ab6b53d0d90f1dd42744530016d4b1af3bc5316df30a5a483c56111a83303353a07,
0x1bd7769c11001a483c3881d4e330564818f4c1f3068ef6cd9f158000e0336b4380012d11044000f2,
0x14de4494fa5084f250a5200530016f8b4535b4441584a6a436045b36c82a14c000448b824f33d939,
0xd9ad225a353c6f725e2120b122c004c1363c86f000b56258d540613e107475795d959544c22e4bd,
0x5b4441582400024089b33fcef37c5b1ec24001e47a92522e0f090ff6a0df1bc477248b0004a6a5ac,
0xd9ad488fa4f1a353c561bdc978862110f22b013001e89242c11207738211580083c247a1e31a0f2,
0x2194704ca664c4b65453320be451658a5c66f9c15e5765d18d5411d30907565512e48b0904a6a5ac,
0x12a5e998111946215f11000014a757d99110000907e204e5090003b4d42b4d931c7c0900088221,
0x4245b19153158620009a1c9ac3304e16c0053c4414c7e204e5158003b4d45ecad574d931d1801453,
0x10c4f129a97983610c00495227b47c0021986d0c870dd441255d18d18914489ed1880030cc81dca8,
0x8348435cb3764e92c8a90013a7444a0d9a929c002a44f745e6129a90d88b001141f0fd4f1a324cbe
]

private def ch_0_1 : List Nat := [
0x10cc3320a29148b3f4a76b5e61fc7d2a4641a0723ec7200093528244a97a11198094816c96d0390f,
0x21986e1c441746255018862001bf7111d540622d4005d970918a90006247613705bf51c48098df,
0x24c4409043001501ca455d18d2ecfb4d86848d8f761f30a5a4054720005b135e82ec0043e49134ba,
0x654b512026648df1891d10dc130cc851ca222cfd29dad7987f1c98962d744b6465b5b26bc250e864,
0x1d4fd1d400901a26548b00062284620021986c72000ce30d57451a31f13c3f462001444b0440004b,
0x2846d6fe0606ca7000ce30c51488fd22c009196d87072475bf095b322d8b54245284626a0c337d22,
0x29cb5475c16fd47094681907b5287a818cc4dc4e7450f1156d6b8450006816cfb1a0008650c2d400,
0x1c46400147865c147445001a86b0df0f9b40f59522c45250c8451222c0dd1a0728683d000fd488c8,
0x629585418b639c40844781cb10ce0f2ec005d9746258d30868542391914f54d932f87729c0068e04,
0x6e4c10019312d954fcbb308db451ea1b2391dc602fa0f53d9662cb1300005406c7106c0013648ddf,
0x87de4874a7301a31c542320a7000c054e45561501b15462cc248cc16540d6402b09db93000068944,
0x4686e6a5b7138a7000a749522790db5bca910e1c441935d189635501a2398115329c00374fa4216f,
0x55cb5745581b06e330c0000a7338c345122374fa4216f1c45187de47a9a38748a55cb5745581b0cc,
0x3e908300c468cc554d930d465710be53cc0000b5745581b06e330c500071508c831000338c34f1a3,
0x6a1ab6b4c05bca9870dd440c2495746244364ded541140204d6563930d0f1d8a7001e449482644dd,
0x68dd124cbe250377893d3ecc04d837000377d04c125950dc006b5ed7e1150ddbd63d3b300001c8a7,
0x301a3744376a5ab24c0b1a0be251f40ca0e0bdb46c04208e077cc200880e82c20001424f0c830000,
0x63e0b4683714c7e5a4813b1984ac220012a5e8b36518857c37000531f8813942f000080f0b008c00,
0x85d84f4fb43d366b56d7b53b4b1156f420001f47e0490fc68489b0810c33216d24d0f2e8840880e,
0x68c93534ce0bd4a46e08088007916f2a4c210d93094755d189635500f462080fd08d9511c220ca07,
0x110c3788a10dc00648800540a7c81500136235d909400085d84f4fb4d9ad0d53b20993644ea0d134,
0x9141d000330b06424cbe094fb2104d761d97a958054584d03c64e0b0dc1500065175d10f0000391b,
0x6d0cc0fd90469bd6dc2b0cc00761d95607a075ea074004d07132025001a30de085281d339b455d74,
0xd02568c1d4f4fb4ec377443c5606e33015002451ac333316d468446f43c0015355cce0dc005d06b,
0x1480e2f8d41f969204ca33598395a64907f4f8806a8585260d07400089a581c156adad0d48264d91,
0x4f5363ec4300022225a324c3764cbe28842000c3320a164ca2088005406c62cfb68891135af7a96c,
0x1498b3313d10dad6891a6dc3564d6d11015001765d18d05415001585401d62415331746391a14800,
0x14c004f4436b6082093b5283c33a0753452002469156d5418b1101d0016f854ab10815915585401d,
0x540537893d10dad3ec824ec520f1bd81d15069f006800124446416d7ad0e7d80e149d8086077646b,
0x438150013d10dad3ec824ec520f11b81d4d0bd2a5e8aa661875302f00042295930d01d5d9746258d,
0x5bca906800054fd301a324cbe13c80068262a5930d037075746258d5402f761e20844481dd95b46b,
0x5606c550fb33c844698e0840065447054c2325760684291558540a362d93111545b4cf3051a05400,
0x544b0342364d90635740842f914421896f05400561505518b332400ac274696d6e42f0001a10a45,
0xbc210f64508837285a322c71084005d0686343d001f0450c38114a0f0005bc755d1896343d08400,
0x29900f84811d93654348183c0857606842915585506c33cfb1380a000220dca168c8b1c442000c2,
0x3d9b679750605a84612465176816a04e175f16b599c6114a747613851c16fc20494156a1ac37c0b,
0x2ac5815cbe3a0e35b08c6cc15001585415462ccf9002b09d1a5b5b904c000040200c046098361a25,
0x1ae6cc742f89437c236343a7c01c82c10695d50641800022284ce144a03f4fa19e138511b8560b,
0x4edb804000451ea180185b0be250df08c84635b623a0606db103a0b059a57541904000038107540e,
0xb0130004b0340c6408004e45055bf7111d1c8fa420dd1461f4982533a1d628631d81036d366b482,
0x5a481070e1329a6661244f8fc070001f969204e132998699244f92e4cdaa8415207000696070658d,
0x16c6bc4462c74084002f84f2508037c846dc1c3b4d45ecb257598460e1329a64913e6a8200007e,
0x9148054189175a406427000723e9083761f1b1268764562876338c3280673ad147a8212f8202a025,
0xf0005b56c4402c002450755062d6c1102b0003509cbe24e000c5a98384a69032634af09c002a07f,
0x54042854486442e101a9800310ac00070573a048000fd918906bc3c4d416695cf07c42001917e82e,
0x73d354c0c909c002285882c603fd8b91444511585516d33db946842000be3a8930aca082c2c1118b,
0x5415462ccf1111a5b4c104000338c33ad1446dea09c2b1fc801081d918a05b60b1118b21da55401f,
0x1f60b200580940004220218a60400085d6b599c6114106542547613851c16fc3411cdf09ca191558,
0x284ab1118b4511b3389e7a89c2bd8d09442800352099182c48120000c432838420020b1202b000a8,
0x37cfd918904d58c4ad9835c05695565141f611cf504496e82b002198691d84e14375bf8556c0d022,
0xac2b000a11d9bf3e91d14c00338eb070ed3a17b0ac723e8dd0848a0ac0047613851c16fc2b11e15,
0x4d988209701545559ba6114104c000ad910b8406a6000c42b0002b0d45d692002bd8d1082b0020b,
0x4c004761346dc16fc3411cdf0aca81f42582c803f64621da5070904d41f078ed631cf7c17b4ac49,
0x3190200156fdc4476193e9081d126631bb50c100019512053338c33aca0451ea04c723e8dd22821,
0x7502b001a575419094001d16c6b813001805d81a79125041e1914f885c375acd52fd657181312c0d,
0x880862994e2e00e002175f16b1c8b6375665bc63711ea6c4180580e82c0e0002d06e0606c0007c19,
0x3e8513387606c0e595c4062175f0723746304c0e0022021855060002f894508df08c460218d0940e,
0x4f4436b4352093b82cea0cc8781c1b0006708415000fa1c8dd19c2104c0012c0d03190200156fd1d,
0x21c160f016001a581c1f2bc1e635d84f4436b4fb78d3b4c0334401e0016d0b10e5d189634548bdd8,
0x9daf5d18d2462f109d87f9286b43f209b404c002401506daf1118b150160d42a2a1fa0540082c1e,
0x87e1d081df8bd8d5d18a639580140046c5882c1500013476138511b705bf0d04737c153f56f5b067,
0x3f4722511d46cdf82c876941e2bd89540050016f19c717a81c3b4d45ed5d2b4c70152b054fa1c908,
0x914696ad74635368bdd805400880862983b784f804c0085d7c5acb630966114132f8a81fc80014dd,
0x6c0032022915746362f7613d10dab6b4fb78ded1a4824c0cc43c9a13df0058004507a13422330fb,
0x338513aca0015ed10dd86281f469d7054005d18d8bdd84f4436adad3eded1a4824eccc3a89a13df0,
0x6a1ac22c40285f09143d0580008c166347c5d0fd91451284ce0580011cdf054161f0fd06c1d0dca1,
0x6258b5d2465b64011195054000559503016450081e9a86b0223324513974634fb8bd367600c00016,
0x37df410c4973c0c0007a070cc070003ed094d94277c1d00073135ac070004507c058006fc0c03000,
0x110fa77d6c1e415000151500c474728e4dd87125441746362f058c33206d109f80f41d0707b2c195,
0x331b43a89a0fdf07f87f24c520911b06c000dc53338c33aca0014050005b1ecb0654df211d873d1d,
0x1522f054fb06da88ec3d1ec1500023654052d51d84e146fdd806e150d0436adad2ac421a4352093b,
0x8bdd83ed3602000561505518b3311a06d950342f6400d000443056d06c000380565405001746258d,
0x91405001141e8c333053914b55d01c6351d3ee2f760696ad360380003a452d5740558d4741c021a8,
0x474be6fc93099917e8406a430020000401385d7c5acb630966115c60316f79125034086540e05405,
0x30006fc470d5ad37c437618a07d1a75c0d000dd918724c11d7618a07d1a75c0c0016f374fd1c877,
0x1ecdf10dd8474728e4fa77cdd020c40200091408791ea0300d474fa42077310c82edab6b4600da0f,
0x1740f589635e81ee2f37c43761cf475a28e4ff2a07783c56128297ec0c0000c5d189634928bc3d,
0x65a411cb1129a96b16f099929196d920080000849416791ed30cc85bc0c9164608a1c6fc7247408,
0x88776fd1d42484139ac03400541896f8196904a6a5ac1b84d3ec0c00008561506258b331c46f974,
0x6fd1d030002d8c25984571808451151e8c83300c035740718d3ee2f1a5ab07536475d8020009158a,
0x38001004a645a483c2a2bd893fc0e000fb420502551d200df0a85d6920f2bd893fc0d00077288fa,
0xd23c0e474723746083c4a6a5ac0c5d68012d62d4f034006fc4737c0e6a4318009353d8b759a2,
0x599506258b70419690b103400030c82f8ea451657a80d8661a47493375bf1803583e00129a90c40c,
0x874102fc701e1ad6dc0e6b02a64440020005986c04000354bf630784d9bc36c90038006fc4728cbf,
0x624ff034005422951d652f8ae0300085d7c5ac085d81a79125032455600d476191c8fa420dd49a1f,
0x1e0b46463b0f8100009413c801985d690bf83d721640e000be3547925172648df175a47dc2a83c2b,
0x505d690fa0360f59459034004751e3e80c2f14b03565038c8040bf5c99002c966b1bc2400b00066,
0x2bda411cb10340060176068f83d5e45612502dbf11ca3035506258b2bda42c40b000bc2fd4b5c992,
0x331be5d0176892c594f56bcbe01da96b03a019e80356f2ddbf4740c20c8530c06001e44940c475bf,
0x30001a4d13314e038006920f17038332075380d0004a6a4360440c001b36c82a01c00561506258b,
0x6b40e3c96d01c0c791253e8c075010645922003e3584f73a0053c060002a17560250c8040008b40c,
0x22208848602c060ecb83e1580140051c063e1075d189635595462f184b92f51d0344a6a5ac0c436,
0x5c4f4020005cd6c3d00600001008030118260d868940f02a11849176699d681754656a0159312d95,
0x8651d060a66258b784af694f8539792e180021951324064006355785c4f401800110496400635578,
0x2da2423d266b623630f03b86f56501690980e40800001008030118260d868940f0280585a2086086,
0x649790ed9a444d662cbf3549f26ce602c005e0f45bd71641f7106286a5f14948887e1d3d5792b0bf,
0x6949c129a95391b0c4b83218002d73355793d61c875705c9f14948887c0b000f43dd045bc652a191,
0x8721d5f4bc3916f3c1484485f6960747c380ca0f031251a9f139972290bf034002221f030002bda4,
0x83d1f1703881d4e178e604400129a90d9ad799220a0c836df61946f0498c199233c810000f83d558,
0x174650260004010000bc3914b41cf0291484485f6960747c3839a0a1a91b220db48d3663013001a4,
0x338c32a12280007001756680d5e57e2fcd551811129a90c4366b4104021c034005bc135609d64412,
0x1c00129a90c4366b4072f865289e66fc097a5252200c874f55e40e3558001c005196c27d9c01d31,
0x161688218884868651d8680664c4b0200b6258d1840d3d0f75bc0783c3881d4e17cbc391123c148,
0x199312d9501d47185c76341f691742658b3d5c5870475bcb1004000040200c046098361a2503c0a,
0x1008030118260d868940f0280585a1821a194761a
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 760 63 0x1000000000000ba00000000000ffc000000000002d800000000000000000000000000000000008000000000000000000000000000000000000000000111800a008c800000000000000000000000000000000000000000222022000020000000200000000000020000000220020002000000000000000000093880110401248b107e010010000010000010000000000000004400480000040888c408000080004400c04408880000000000003400081001c0b0000000000000000000000000000004000000000000000045000400000004000000040044043008448000000000000000862c000000000025040000000002200024b26000000000008804a300000000000000004108000000000404000524200002300460004082082082db999b9d5809ad2828ffe77f00000000807766e47670000200203e76e727360000100208208249608a28a2881dbbbb20020202005d24024904924004804c0490013eeeccc4d8dcc0000000000000000000000000000000000000000000000002000000000000000000000000000000400000000c000000008000000000200800200002000004123640622220604000680000246420600000444000000108280235004100016150104100060220200040048004c24006004004020642860a04400402074114120640040dfffff72fcffffffffd71f
      ((Nat.shiftLeft 1 129, 0) :: (Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 132, 0) :: (Nat.shiftLeft 1 136, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x44e0768b327d69711f530014f54955496542b9589aa08689fd832ecd15a17ce0315a75d12ad33752,
0x22f7d5800a6f030fb0d0741bb7a0c6889c14961d54009ab536860c68a008229bad40b0ff03d5000,
0xd52544e6429466db3c4311275032abd5b030fb5568513d4e7309c2bab6aa92754001f8d57550003d,
0x9c2b0e2aacc422926b93c8abbbb570003e0fc489daabb1c12c89fc7cb11d0811ac65494539d5400,
0xd527c80da1cb5dc7e00b9d6ead5703bfb589aa739b03a90a519a66dc66cfd5f570020c801a2d6000,
0x7911368b45d694f565229526a7ceadd11eed6c0083c819ab5a001dc766f4d6400a72266c9e48eb52,
0x79a5a8f27ed74008b23f881b35b8004f9445b92348c00a36d907f5c0002106ad6c59084094640800,
0x36c008621c511080009d1daa540800519234226b892d640a6dd774cd299f3b86d1d1503b800661b3,
0x7f4d9baa6a6295204a4c36f44c71ee5b8ee40a69b3642b5018c4d08d7628589442a99623a8db6419,
0x6860381dffa5e9b02c0ac0c3f9daf7d6db26b62641b45a8aa1b1cdb769f52066a36c0053d59950d7,
0x946699b62208523b7a37891b3d334a67c6d5798176258a0261a0a0540800717593b8009eb5771759,
0x7d2a96400098e8081663002544e6519a62248e378919f1b55e605d89628098682816a50026a9b254,
0xbb342c0efe7f15821db88eb52d61f400205642378f21050352821af64000b16c30ae08abd90929f0,
0x9aecd9482b01d9da9a4ab4c009be80892699aecd9482b01d9da9a4aa000067ed31b680000261e049,
0x11601abc2bb163751ebb822010023b62dd898e80c713eb4d9f9615064190002559359dc700089269,
0x7627ea031cb4d9f1be52962699b5508064a7b061bf41ac7445a982a9daec081fcc98610019b7da97,
0xc77030683fbdd0200102184610034ad31907963b8ce7e6ce5a7d00062db014d90002a57d19058944,
0x731af5d2d9801c6c77030683fbdc6100162511d81be189fa529b421b42a5185e4731af5d2d9801c6,
0x3a8e476148bf996248ea0022289123408006619f40a3b62dd81be63c713e862529b421b42a5185e4,
0x1ea692a7e98cea001966c1e1382a692a7e98e80002529299d92800a6b190d2010013e5131ccd263,
0x6625aa3d024da3a6c143826058dd41408006bd8a14902001f41863340a699ad8b0aceaa01d8862c6,
0xd29f4d31b2641e48ea3b901e5d4a7e589446ce4814caa891a3b360d12674c0f5814c008b2205b9b3,
0x892d39a66b098499282bbb303bfaa9a98392482738319c69b03a9e16c9e48ea40b0352b0cdd2a800,
0xd61a2c0e080fc3eafc61001479b208831a25040089861c6861002699aec69282b01ea64d80066196,
0x6619f861d8b255e1b5360027e98caa0031c578aa861368919f960616c9e48eb5250637606549aa0c,
0x6c9e45063648c614d8aa14c0089b1a804ea3a8007923a507529093689269b36511266ac0f584d800,
0x4b1118400a455c581c8a1286a224736c4c9f2036871fcb5dc7e00b0284b9d68dba8eea710214cea,
0xbab52bb1f2d08619eb549f35536c4a02e9b9cf58184009d703d62730ac27ae4db0002a09ab9b1c11,
0xb3cb351b0946d4f564d7399a236c008aa8e6c9e48ea3e50e428dacf2cd464e2072c1a1771f83b9fc,
0x2a00bb3db201e4244ebb408003b9d9a5e9dbd1ff7f2a402cdb6bc525f6549aa00821593a80050642,
0x799e564d9300190d2a5a9234c5adb3891900031c9293e6400080ca89f136000ea686037fe7ca6c57,
0xc12d6d701f0de7ab8cec9f30e05ea6aa025b1d902a993736248a144408006619f7606d579cd001cd,
0x3b9d925297a6a9d02c0a9d57dbd2e99502e7aaf7d09b83c66d0eced4e1112ccf79aecf9094739a08,
0x3b9d9a740a5f6f4ba5fc9524c0b9ea4fdb8bdced9b4f16400018668a71c5409e4731b24d9a1a91af,
0xd10801da6b64ca0b1ecd04a42b5019062d9c58376400027476a987600111c20310e2d964c00686a4,
0x6b74564c00642077fca8a5e9b9f13f7640b02aa16b6a2c0f457683f0fa7653d59bdeab9524c775fd,
0x41668642eabc1ead0b4464cee76697a757d7fdfc0ba54a91afc113f6e00a38e7cbdc3d9b4ed38c00,
0x4fda28d9479b1437e5fdca9e5001d9a75908aa8e6c9fc5053f8d9cd002683a990001e4731b261a2a,
0x6b4a89f03eaae487d5fd565020026a9b2519200044da2d694f566547f66a7d0008aa8e6ca078f913,
0xa880bc0c3f0faab921f57f5597340040951714e3735a1796687fe07a5e9ba880b02b030fef77d1b2,
0x81d1368a747f6a2185e59d00051d5990a0fb3d582ce74001b28aa9c714ea685ad81ca87fe7ca5e9b,
0xa71c53a8ea000618d9514e0ee184009d1418324268acf44e084cb1e5645283d615469c8e932001a1,
0xfa76b1e4c04412bdf44c588006aa84c800735329aa6c9524253ecf2ccea686075195846cea00061,
0x5428000228891449d000685ad64e074d8a87fe7ca5e9b76aa2c9c0b0284b9e94f564d7c0c48ba83f,
0xb3e4251e0839ad6c1017aa02504ec7c370f9d2806cf5d6625a585e63b0aa3a800d334a67c6b1d06d,
0x76697a6a9d5f6f4ba5ff0ddfc9ea540b9ea6bf1ed09b802c0a9d6f73c66d3b53f4e1f8444b33de6b,
0xd502aa0f7077270740009413c130d1210200286a224740a8da42933a9e4731b28aa9c715054c8ee,
0x769f59cc1d00297a6a9dba5ff7a9afa934280052a16d6b981f264420c68da4275084176e3020de7a,
0xd1f46a000081dff44e97a6d3f689d9d6a039f2a110c85a16f702902001b26017d8a9119a01d765ad,
0x27a13037c682408aa6a94009a20f9aa489b500d2102686a4766e97ab42d128014899a1502001a2,
0x9d5eab0f4207400685d9a5e9aa76e97f1ea4ff428eb44a00dda96c39d44a1127cb14000ac27ae6c3,
0x75e44811b5753840a2aa3a0f9ce6a922699b500d22c581dff44e974fda2d6a3a80e7cbb84c1367a,
0x4f5e59128891ed40034282a6a9ba57926369cd3f80dee9f2aa136750aed300268a3a2a408004e54f,
0x2bad40020744da2b4ed48ea039f143ab457909eeb3f4472345529d9a5dffb4c005453f7fe978d9d9,
0xb53089aa73922699b500d22c553e4495284b140083e0c565a2823080025791e6abfef583c31a1555,
0x4f5419128891c610016150e428dac54e1c8a1286a206191c61002c5529c8a22cf2cec5001c57669a,
0x297a6af57fc31a16a4029cd00284a1a8891dcd504008a9b27923eb4da11863a545d9a75fc4fe36,
0xbdce3791f438c006c9414153638e8da413238c007224407647bfc09735d9685ffa6f0302a8510ac5,
0x51e08b593288290c381f3b2e3074006cd9896914a3db068e0d4c80081dffa5e9b7640a02ea2c0c3f,
0x8b0e3686a4764ee6429d02ae9bd01d791cc7f1ea0ba546c9afd09b8bdc943c66d3b546444b3b3e42,
0x2ccf71cf0fb3e4251e0839ad6c102baa01109e7ab1c3614c00d045340861a71c5b1684a1a883aa47,
0x930d7c11a23985300309600e635da238c0051d8f908b3b3c61001b61497d951b83c66d3b53f519f8,
0x6eab10c3fabb0492411aa8e300284a18eebd00a02e750baf714de436c5300053184e32cecf90939,
0x9a8e3001e4c212046e6a9ce489b55d4fd467e30f2eede38e8526485688bb0000b14a756882b21687,
0xc581b0dad8504009eaa50de8db18195040030c1fa41320002ba9aaa1327a09cea001a26d9e0215eb,
0xc4429da75c08e3800dd26532b5ade4442b3a9bc4026d50427aa0f74fc6a3b6c6bdc220270404b18,
0x53722444e54f908bb6017d5068502c52732756da497ae73922690aceaaa84611427c685300030,
0x364e96898f00254931b850400791cc719742ec00a72a4715ce76697a6a9dba5fc7a853571c83b853,
0x6ced40022086123b4c00a6f0302ec5000481267a12000832489aa6d952de08712b7cd36400056552,
0x6cd98968b4a3d4883a0968cb4002699b433c4ad3b51238b1b36625a2d28f5220e825a30cc008de24,
0xb240885b2d02e750ce516f2261e27a6d83992712b4cb48ded49adb16ccea37a33381750cc0048e2c,
0x731c662af4769a238b2d02efe0c438b6651951392d000d6200689f5a76f4c09fc7f55851c8790acf,
0x70ce00002105ea805c004e654b644b0e27ab5825899bc21cf35a86ab442105ea81a8009a66b921e4,
0x921e47318a38b2d02e75bf8311aa42946c9b661612e7a898e0b51238b23f6cc6a00230861238b23f,
0x824006c523892d46cd9851e6c5b65a3b1e62a9b10022c6cd988fe5a4518aa3da34ba0d7d9756c400,
0x4e8fe9d8cc33000862246ce33002d1b402183400825238fe2062adf732549aa09002188ded1b6821,
0x9025a45161a3da34b9f65d4fe00209b4de4b7e6a950fe0023348e2c6cf4cb4f4ac499f2290166d48,
0x90a54bd2cfb78ab086df3f80013ef41aa6d83616330fe48e188ddb19b1e41a8008b23f3f9b16623a,
0x6892e9226d834fe858cc48e090cc00719dabd12e0026c9aad495123b7a3f086df48c007926c9a990,
0x9306a9a9e4731740cc00821a2831fd5e5746d8ae1e2ec6f0267c887ccafe11c0bcb46a000332d06a,
0x66e92196055232e1d00b9d6d60acb40015c581c8771d2a12867e21a3baeab1f0d122c50cd4f56654,
0x2d0008b2743f8001282b9d4cc002378fd3e5123b8a0b46625a798aa2d000d334a67f1ccd4aa76dd8,
0x6623f96914c807200230861bd1c87452072001bc3ccf5bdeab0b019aa2e3388b43326b3f9c36ce30,
0x9e8252d273791795a8721c8001283abf8b4001cc2ed2e688b49465425a69b7adfbdcfe388f51c9b3,
0x791cc5f514001c8771d2a12863baccbaac7b45512ce167e21a5630dc49fc2c29d12034c46ecb1426,
0x8dacb2cd8091254a11a3001e445244a12f41842e951dd6f1a2156f73c4ed9b590001f886b0f48c00,
0x5f60038ce300072529c5739d9a75fc48d3f859a379190a168607e44b6980908b3b2c720026a9b242,
0xa18eeb1dcc545747e21a4bb0d68848802c538c00529c5739d9a5e9d48ee97f13f7a990a16869114f,
0x748eebaaccb1d512cdf886958c37127f0b0122ec7c8269e8b4b06087ce146d990001e438dc8771d2,
0x8a86a000338aa1ea407238d90529c576708a5e9dba5ea6f559801eb6d833002087f5a26f400721dc,
0x2166c4e0380008aa1e1c872000e35646a8220c6886a002007d5a238c0053d595e654930871a9bc,
0x9cde473174769a21c98a382269eb1a12c330033112e7acc8257f2ec7c8e0b46c905e423cd39504e0,
0x24714c33a629a7654a545c8771d2a12867e21abaac70280b9d7198070dc4048b16fe0ea6b1aad6,
0x14dbd1a87268a00811550cc00830da5f4720014fc22007adb61a8009aa574e6739083ab2f0e03053,
0x7b8f7aa05300033a21c89115c529c5739d9a5e9aa76ffbd6e90c6857f1cd7a80a4521e48f2c4fe16,
0x5553d812128d93fcb1f29d80aa144114c006f0f19b4ed4e1651ccd290aca0668502a9b38d558132c,
0x1656371e432b2669ed458e47c70853001e48f93d8d938198d2b22b2ab84d0f7031a8001545383e3e,
0xa41c57aaffba6f3bb80993c53689f552c6a6f0f19b4ed4e16519a42b22ca06685028aea6d550ecea,
0xbb97d38df5a6db914a85bc44126676051bc7cb183c66d868ed4fc6a0025791e88722445714a8aa1e,
0xccb0f0900eaa941001c57aae9380008029bb14521227c574581c8005714a8aa1ea41c5739ea83ee9,
0x504bb2ac089f1b10e590aaaae9246a00324c3a1e6c4009eac133190002f4ba42e0da769e9f289835,
0x3d5e60020a7cd74bb0ae70c004e54f9086a721d2a1286a22cfb1ec91c9a27d697a75bd38151869ee,
0x6f69d38c3479a092baec09a1412c28bee3000331c6a26850005d15284a090027a89b32495f29d9bc,
0xfc489dac704a330014a545d2869eeb1c48b16305654738e9d908399eac9504bbad6c10b8b48c000,
0x519682d469166aa05acc2cd891ff366ee591fc0002b2d87ad1b32162c0b351a8f000120727690000,
0x89a33b14e30ed59821bd902c7a3eec7c8261887fb46c9878169095ccb6a802cf3aedbc7923300216,
0xb4dd2176405ef18c58af0441b5faa834a780aa300028fb46ccbca162cdf251ad30021a7bb17c6315,
0x1d25714a715eabc05d5ecaf5f9372cca9b3e330027c6c630715ce7a8e0bbaf00d02c9b6335821e,
0xbd0e302000b46cc858595b1692cad90021eb46cc858b3031467ca76bb03f6f42eb1559020e3bd2d8,
0x9d83f10e6db1447022cf909476f5e6a76ec715ea38caebb9528e9bc5a8edb680003008bb1bd0b959,
0xb24661ce75909bc51de482a12822adac44082800b69f251958859ceb46d0c6062634af3098963400,
0x11dccb16adac43e82400b3ecc90adac61cecca0911e9b7300b01ebbbcc00188165a2aa166da002d0,
0x7ce9d689f5bcc0c82462b6a901fd689b45910ea7d58f3b15bc0f9e484aadbcc00c6311739f9cca09,
0xcc847a5e9bb15f50fda2ad452161e462af300062b6a901fd689b45910ea7ad4f3791bcc2000821bd,
0xfc43166c55b008b3ecc9086751ea86f69d3ceec38dbc2b95284808001f2bcd5951e42b3f08c61ce,
0x1c6cc5a21e3016c14c0014c6a91284a1a88952301327a8cec7b615c58106869ee6360a85af39daa9,
0x4e46700276aa43f10e6d166c592047790536f2549453914c0014d4acc8f514c00715ce7aaf2c600c,
0x18b187380e060bbbb853002544e6de9466d19a751106a0003f10e6db1447cc9cec5f181887f95251,
0x6f0733cc17aa2787c81656318738160021614df2518671aa6a791bc1ccf7b5aab136750aeaa16568,
0xc001419c00b7ad107e85a1e16451389a86a14c00a12868cc53b46d0b260d9b61e90a485713979254,
0x9d914052f11a8001327a89816722445714a87a90739eac605319e8707a7604814c00160024007276,
0x30000a128772244572de87a9007c71001d25714a87a90715ce7a8e0c62ee0b26d19e84a1e489101e,
0x7ca76bb0f50ca6d6f2518c000571382cd8d001c89115c52ade87a90715ea3801fa16ee0b26d45248,
0x5cf3b60004e6de90ac9b3e1663630cb40b9d466519f2aa459b65695b0c28c0008aa1e2cedf51a3e,
0x85adaaab187380e2eee9bb82c9b41805c00d701712e7a3ce266f01700276bb0390ba7a2d226b59bc,
0xb321624ed619946b65f2aa4170003a0aefeaa9ddb64591f56c4c5c27009324c00b61f205ed6b402b,
0x9a9e4730175714a879c57aad30580005e2a879bcb46cc858b3519f23d67605c00cb58a02e7505ed1,
0x8cc93000340b26dc5aa80aa7834938600ed951bc05c00869ee05a7c6c46a1c4c0a1ac7a3c488c254,
0xc601b05de49226daac2c10f0e05c0005d80c38b3132cbc5a1611e9b4fdf29daf2106850281700286,
0x4e54f90817a1cc0600b3b2e160666d4fc2c7ca76c384305c007923e9ab5a575a225899a6cc000067,
0x9e2f219809b58279eb331304b0a5b1bec6a04466002d1859386353fb31f29e24419ade3000024e44,
0xbb817721d2a1accb4ed103216bc93f7c80c000c024c1791139908664e1808d817000b3b2e164fdf2,
0x13905a42198000b30e1103dc0c17002484528507c19b281600247059605462a87a90715ce7a8e0,
0x200ca21c89115c52a2a87a90715ea382ffbb80905e6d19a579a9e4452856f01f064edb296590808,
0xa22ff0240aa1703108330025791e889a9c891114a154a715ffa6eff10809c0c0c00033a65a5ced15,
0x6e33b4549330000b3d8d15e7c1203eb36ab3b5b86f0801d86a0013945242922cfaac579f03e19800,
0x9b6ab3c43e9f1bc2a066000c09f04c2a27a6f0f13b5384fc733ded60ac27aa0c0002031213fb1ced,
0x4c4009a9e445285601bc4c911b58c000284a180a02ec59d43fbdc669526a79061399a2776ea930c0,
0x30180109329d4edb593f0acf780e7caa04c9e827300000fc41a1d6c000f1300813c9a25745226685,
0x7fe97a6c3319a444e54f300f7a168702ac50fef71980010442bdf03024f7001319b648945e445285,
0x791c0000c0b3ecc90a1e4e66ca7254791ffb1497281bc4c4002cc579f158121ffc0cc00015c529c5,
0x80e7c1327a41a26c0dff11f324c4005b097702544e54fb7a429466db3c21b7cf22aef7898009a9bc,
0x80d069f27a130660000c199c874a84a1a88b1d31a6dff546039f04c11e7acc906030000280b4c560,
0xc37320d447a5eeab142525ca09524c6f1e448913ab5220013953e427d6cf6887228000282c57fd51,
0x7fceea5e9bb14a00280b5b09712254bdf136f1e47d2a2869603021eb306600151a72039f21a1327a,
0x14922000a0b3e4201d47399bd68abba89f57321a54b2a7e497001c874a84a1a88b1e4719922715ce,
0x24201d47399bd68abba89f5731dd54aea7e640c472a868c0000c012097c4c970014f7d60f6897d,
0xbdd229128495097b1cc0b3c576367c80c6a689138206115c007d5596f5f3a8b2a1aa367e63e50c6a,
0x6456347122001d190c50994c000290b2c1925c004fd878127c2a1bc3c4ed9b46a002c50280b5b276,
0x25d3171e43140c0996d08661d85542020004892f4d1375fd5b47131001d12de433027d874c00017b,
0xa5e9b7643391c57a1686108f7913034e54f909f583da26017d821322cc991aa034db136f0f19b4ed,
0x781a47b5f1ae05700297a6dd97d56c9d9a2051f114af1cedeb6d00c0000881c0c1995c529c5739ff,
0x86625c6283708b88e457b7ad51c4731203f6f313bde519b43d19800030e38029aa76e9689bd7edeb,
0xb7c0c38e00a6a9dba70f689bd0ddfb7adf9782c1692c39e1f10300086a195986a0027f9f6621327a,
0x85a1519a2970a968f46ac600c8e457b7ee72e049a0c0c00057a0c4ba629b0de9d38c570027ba04b8,
0x9e1f11c40012e98a6c37a74e319800b7e489b500b803f1b2ab6e83e9f2259e84c15c006017d2cecb,
0x15c669ea25a5a831c697a6df55b276689f144f3b6d457000e38029dba70f689bd7edeb7e6c1692c3,
0x31e48f91b4e18db2e151ab1815d429ee292e296a06df19871a5e9b7d56c9d9a27c513cedb503000,
0x14009ee66a0e251c4003c83d9f2ae6403d0029bc0c3302c42a145700009142ff996478b53953e42,
0xbfe4753ce3a6a9d6f4051ce067eda47c6760c285a1d140bac1c08384d00098a608a4730000599606,
0x7cec3368008fa3d70936002048e5a2708da7e63e8eaedca93d93c548daae69538348da0027a1c4ac,
0x2b27b99a198b473c631580a259fd36369e4781c268a398215536800369552ba8507c1e0c676b22ed,
0x580095e477026a4528507eca858199b53840134001341304b19a7ca630e53d4b0de9d0d247766ff,
0x4e1006eae01b187001e4452856001f058b3b2c979b616401bab806c0580005aca9b616401bab806c,
0x6d9f17b649aa4160027c9fe024d0004f6df9093405a489b58785a3668d80b290007e876e86c05800,
0x22d1cc168a67d4d2259e84c0580005a3e4da7d867184d04c386832b2062e2ff91d3953c53389b5,
0x2b8da002ccb458d8585300266014050013990acf634b38d98005800911c790c0c15cda05a660140c,
0xe6e8bb04a9d5f109eb061c0086639c60b8072409da830a04c12e7cbed340f936aad613b5ccbdebf,
0x90a35616cfb18ad2bcb361c4c03716ae847a6c46034009f30e61f160d297ba44508824a998700066,
0x2e2cfa0e42131434d136368008a67d4d2259e84c61c006e9bb36a7ba06062e124c615951e1a06d1b,
0x8a54285621906c6368000162d1cd876e9bb36a7b2e124c614786a3559a160340d0021936a39c618d,
0xb180c000da97a779e5f1176762e2ea0ff180ba9d15e1abb1d92b58557d1543da5c58e10d30e36800,
0x22d8556903400529c57380ca1286a224705a5414dd11b00d966466ecda2df182e2795161588641,
0x19af46f42ead5ed001e47319264800952514e55f001c5711735080097a779e5f192e76bb2ea0b924,
0x25400705a581b3b55de955c0012c2812426bee2500159ad46688400a6a9d0ddbdad5f40014f2829d,
0x564e3a76f40b95700276bddf488525821bc689f55e4ee3c66d0668b255a555ccbbc157000e5256c5,
0xa76ec282259ea73b7ede3304a9d63e3f41f09d8ea2eaa7c649cedbf6fc009a9ed55c3f3d6c56f125,
0x3524789ca5099255e5457e6d4e54f6fe76bde253cadf28072a5e9dba5bd7ac3d0340010e7cc3832,
0xf5cc0f4002acf2bdc72000a01ca97a75a2d5a7c6f70e10275642c122427abaaa9243d0025991a53,
0xbb0a005c348967ab7cab8f889bbae8688b4330dd772a69240e6d31618c3200276aae259e872b7d5d,
0x701e40f54f565250f400198e3a6a9d6f42eb07020e03d0025457e6d4e54f0f43f10e7cb170e0ca9d,
0xc583586a01c8c48b143b11ea6c382203c599ac34a76fb5996912a7563c7c485c21c8000fcf5b15bc,
0x6973b4545959969484af648ab0014f565256f179715ce3baf7254f19b5a5ceccb18cd1456eabc318,
0xbd2e935ddc0d5a2374abd58f19f1513321aa9b0f038ab0026d06019c3ee3868ec9f151618cc256a6,
0x5c009aae8719ccbdcab769a2398dd05e6d06019b8cec9f30e330b40d2a677316924636d0170029d,
0x38a7c5458633095a99a5ced15165665a5212bd9235c0038e00bd1a2774ab001256f16a05dbd38e9d,
0x5c00d582cc38f5002f4ba5dc0d5dd688dd35f563c67c544cc86aa6c3c0e35c009b4180670fb8e1a,
0x5d47ad5e4719cc6f2f72aee835dda688dd3d66d06019b8ce29f30e120cc2d034a99dcc5a4918db4,
0x885f5821a239400791c66f2f73cc18aacd7001513b9a5c8ccb0d6ea32c009a9cc76ae3688582ac00,
0xec589f30e120cc1283a0d2fea9b167724918db4508009a9f438d2100297b1448394cb86b1335e6a,
0xcec6334515c5847a985908a6b1a96912a750147c78dc203000738d7544d7000a03d5da9b6e868818,
0x34320f6768967a1c8e505d39485e4719cc6f2f757542bd2e97703535f0f86951254f19b5a532c3b,
0x254f19b5a50ef3b18cd14571611ea6165694ecb203400031c874a84a1a88b1eccb46472ce16518b0,
0xec6a38cf52ae7cba30e120cc2d01777017002f4c3c351a800aa2a609649ba9b40d5dac3c17000ee,
0x5e5c5738eebdc95035a5b14631231832e1a0340039521791c635dbc5aaf703551868f3c62ab18c19,
0x5ecaf4dd7e2a4b3b3c17001c874a84a1a88b1eccb46472ce16518b00c83d9da259e81753d59495bc,
0x2164e0325ed632d43d001e28b52f0157f9643200286a201778a2d016464dd4d46641636cf05c00,
0x536ca2f8b40017b5f9914a0ab0023e8d93d2a4004e5808d895002474e54f9083db2cb36358046c72,
0x1cc1f61eca9093d4da7d86534c604c9e8bc1c4b4001e28b405964b44ed644c242b2cb40011990549,
0x1343ac38be002cbb293007e8556cad2fa792b4004f5658f8bc002162a57d2d17b645d59652da1405,
0xa16874fc0a86b18072409dafb05008001e28b4052b4be56d49478ad000b54de562fa77b224e9d6ed,
0x7739ce8089a2918aa1ea42950300d529c57381791072bfc092d0bc908ad5ed632d6d1b2eca2c01f,
0x245738e9abd4312d000a254e716ff024577fe99765dfa681d001374ed644a80d0022a8f9b203000,
0x88a6bd10cb31af135c009d6ed10a980c4d10024f3ab44310cb0029abd4312f80077dd9a68bc002ff,
0x308004d5195c4f5001825f8c24a910b41bb044ff9b6a83bc1bb84e50034168513371ff68aaca3b45,
0x6097e874c24aacab22d05c6410ac29442f16ecfa3fe6d99cef7a73b695ff396e1bec1b12e7aaa027,
0x494003edb86f07d9aec840e8d07cf5001e49a8b452d294741d4f40d35f3975b3a73a16a3690c5cf5,
0x454e53940007e8da40290866dbc4ef6e0c43aaaa3701368717739280026bb222207e906f0219b4ef,
0x319d6a40e532c00d05a164cdc32ceabc4c631800a3429bc5ea310ea3703c686fbce73a73a16cef17,
0x87a90308004f0c260cf5075250ad2832cef9a6226ca16b2a420352c609915f92a034006e1bc88a69,
0x150e19f01fa36a24fc379e8a13bc004ad29574e5000c2790a99a81d2d12952ccb000f50762a6c9d6,
0xa881b0c2ab4ac0007c21a412a0026a701da445adb21324a00095e4f034cb4e0fb395bc8a911a66c8,
0x431b273a16c5e997fc54a2aa206c30aad2c001289466d4aac8b79116c9d673a90c5e1ea65ff1528a,
0x94648700f576a49689ad375d6a34ea9ad034ac009b52ab22cab792c75b416c9931f742d112c0028d,
0x716ff2f80915cef4e54f908b44ade446e6a4f12057485689136869975a90878ef001803ed2b4f12c,
0xa7c2b4324238d1381c54702ca922de68a8abd8810c0379eaab09c1baab1703b05ced15165634ac00,
0x9ce48b766da2af60ad2a3c8300de7ab2aab09c1baab171680ec152c0013c4c8e587ac84e54fa8299,
0x4d8009aab56f52c0012b4b2574a66a52ce3a75210c12b0013953e428d91da8299a7d5d38e071526a,
0xa6c421044bc0c09bd92c95d394d9a22155d50a368f93c4b000a669f3a14200113266a3576368f93c,
0x8029d689bd5023a7e72959800a8142a6ce357c0053d4b4a54b002364f21e8f9a157513215a255c00,
0x1a1a3913795a280e7c2144cd4e6a5a40095ce59a93c57e3659a974b28d7d5d6689a144d2c000e3,
0xa6d1381e7368b454af41a387dd0b444ac00ce5d6cea8da412b4ac008d93c8fa2a5756975a1ea417e,
0x64d2c1f66bb201f4aa8d9b5034f1658aa51a815f4a12800342d112c001e452d2c4e57ea669f5095f,
0xde7a485a295c81215399ce489b6dd9082b09eab4aaaa06ecac5c0ec173b169151656363c00d05b2,
0x859924e65793cf53bc0090acab192a9b503945bc64800a8299a7d4257e9b81c54a2affbd9c613c30,
0x1395965793cc23d54e714bcbfc330240d3080077c313bd4e3ed2b5c928ce5d6cea8da418f8793c,
0x4f0fb33dbc694a24468db201f4ac004ad4f600e33eccf3d5c06974228a8dd05d64ac0093c0d32d2b,
0xa5bcb22519b52a4ac00716ff0cc094ae519a66d4aac8b282b0a68d03eaa3a8271171a4ac004ad38,
0x9b52ab22ca0ac29a340faa9d63a8276cb1a444454f09d88aa3274004ad4e5c8fb33d28695d6a34a2,
0xad5f5821a24ac0030a424add9538fb33c9d9443c6f1b8927423aa6bd06c875a8d4c9034f0c200269,
0x3aaaa09e7ac684c9f045c0d360f9a2ab881c2e368f93c6480012c29b212a9b52b95e514e58f0026a,
0x64a6a4adf538c4c9f1a244e08812a3502369093cb2a3e03d5d3a8df5000095d3990a519a6caaac0f,
0x4e13c9cdd6445a1a39ff034009a8b453d4b93c0d32d3803400538fb33d4b63e8d7581fd06c8d082b,
0x44da232c006868e7fcc2000d13be98a6aeb10841309e4501c52f2ff0cc09036574e54f46d8f2d28d,
0x32e9a215a244da1a65d6a415732c0032e9b3dc99205a232c0038e73444c275a8da402987aeba6485,
0x878fea65ff3867ca281b836de801bd7ad90ab96e422d46613e511c9916633bc007911b4e13c4815d,
0x685ad309934b0e19f085445052015db58763c9bdbdec1150374ff1a28480001d673a8da43170de7a,
0x159ff3867ca2ae706c48aaefe0b841072a2bec54046ecaa82608b163bc00a5e9aa76e90c2ab3bf41,
0xa6cf73bc00200efa6cf73c881575a226480000e3b7a730ad116c9d673a8da43170a61ebaef1a6431,
0xa35ba40cf70012f4dd4d4658f001826447547dba5351055c007fdea6950800341309931f52c3dc00,
0x534fac28f7b58e38029aa75a20c4306f489c0aabb042d1310f9f32bc91ba370a1a9480000f7441d6,
0x819a4360004dd4d5fd1a43c0064563965e38d4053dc002013c60cf2bb8ef63d826451f9663d5269e,
0x158d8001118aa73a64d875a8d28866a6ec138e9d6f4d8003416b5934b1f5a6a9d3803036276a31f1,
0xaad830c29d55ce39cc440013c58cf746a355c149a79c52f0d86c9bc75932a42519a66d878809d699,
0xb044c0a87611000ce5d6a3690111034326b110006f2519a66d4a8809d44211056a629b9f2991021e,
0x201adce5d6a421d11000769e0a688000044d05a16b5b264d2c15a7533c7d9aeeb9cdf5a74306f676,
0x200056894dd05ad77e98bac422667533f426e1570033975a908754d001c52f04478c058d53b8f55d,
0x75a8da42519b4752da1e6ea9f41110307169cc66110004462a9ce9f57ddfa629a3a0e3a8d7f001e3,
0x46d3c58d204715d11000469634ed1d47d5d36000600fb4bcd8111704693b47d5d60d575fdb26f339,
0x3627342e8d75a8e81da177e98bac429d4cf1f1b74700057ddfa629a3a0e3a8cd8000444d4d85c149
]

private def ch_1_1 : List Nat := [
0x47f4ad32d46cd3e5125a726631f0006619f1b46f5791f0002d0befe0b4004e13c3ed208f97fa7dba,
0xbac42104e89d67633c29a35b7c16e57587c7a7416ea604b11171280bdc9c9f009c7f045b8269e8fe,
0x9ce699b7484a8f2b7b0b1f29915a0744e7568b4547dd6a350b431ba1f000d068e4b07d47c0077e98,
0xa4999cda27d51c001dfa651368885701f5a75f40c10b0015d5f0fa4711b8d94e5c29f360fb9aa48,
0x1d6a36908791c77d0ba65115fca2a6c569d673714e3a74cb7d03042c00a629abac421044b9d52b,
0x159139d60f68a8ed14a84b0d2d0eae524004823ea7cd84d400471df68513688857d697a75210c121,
0x37f03d0b1d4ac091302aa9ab203ecb06af7710051cd876e8fa3fd5b3e800524bca7cd8524006855f,
0x121a35355262aa3a0f5c0fa68569a69137d5a23e80077e0cd6298a6aeb68842106759d8cf44d36,
0xa62eb4728d10841266759d8cf0512ca02074ff2280e7c1307c001a1159139d5a2d14854b2eb33d21,
0x918441f1806452f034007907c4bd385391b1f0001f11d4e13c3ecb342f413ea6a9cf484468e485df,
0xd22699b5033caab88a9fc2ce8362a3a004f2649c9f2f7b943e2b304a0c2611000036474e54f9090f,
0xc4443001df2f298bac42106759d8cf1133975a2da369f0a4d89cc7c003416c92cd097f6e13c60e51,
0xa36999f45644a194d3171327a73871a7d5f50a134ce489ce6dc528a430439dae7aadf1121a40b5fb,
0x685ad64c5644a754b34333c7dbae737d697a76000c1bd9dac2b044c0aaae9fe3d10c00ce5d68b54d,
0x2029aa74310c276c08fa516838d4370d98eb95bd200007edf1690fa0022a8893c1f0001f043d05b2,
0x819f17dda4388002033975a2d536999f5348671773aa0a7d42a6dda3ada260ce220000685ad449da,
0x9d676768cf688e2d07426e2512666d574f2bdc552b18e5163510c00ce5d65368d9f44b9ea191c710,
0x4a8f22727ca7f0bbdc3e3a0d82b02dc12dea0f199001b0e7110b4004bc437188077e98a6aeb10841,
0x2927cc68762853f0b400818fa2000077cbca629abac4210675768cf68b426e251266699b6ab5747c,
0x60f194466b77c7664d2c1d8007182d6b5a164ddaa5e9aa74569d52c1f66b1f2a027880a0c4c0dc2a,
0x77cbca62eb108419d4cf11044001ad685937d4569d52c9cc7d36000c3a1d6f9ae682358f4a47dd68,
0xc000d05b20b6761069877c30a75ad361da0b4000b4443629d2027ba0c4c0a8399f1341da020b400,
0x77c44bddc64ae519b52a836de57e1e8593c0b40006a6d944186f2c640ca84f04400276bb041a6030,
0x908430b73975b3a5368da427d4d2191327ac5c71738ac818307c4faa773b691b76d5f7c47102e070,
0x33d2cd09936e0bc9449d11000ce5d65367d4d2191327a1c4ac819f13e9a4bd9f70c71010c0091d39,
0x4d0301327a2b07110c00d05b2112eb77da164d284b1c51f66bbfec81f0542b01fa36a2a0c3711000,
0x4fe8333e2a2a1059f0a1baea2c68370b4000b4d110c444e56595e4f3d42d00242110440014d10e7d,
0x76ff64f41494094b0573182d000fb0b54f5ca5791dc52f1bc34443bfda164e4f3d7412b0544b13c,
0x44e3668966a5df51d8004e14e075c52f236256ff93c0935c57110000b5386014e95e47714bc34443,
0x9cd1f2000077cbca629abac42105401f40095ce59a93c2d1c51d9dfa629abac42105401d8006855f,
0x32eae9a8e1a5df51d8003444452c764e47d6851368b454b0cfbac80714b432e6a110005fa9f57e07,
0x4f02b032aeb0e7a1307d001a144da2d152cd0c76538569d4cf202eb1d8007151b4e13c15a7534920,
0xac29a00994d95db944f3749c34e7c122eea9b190882fc6afe0d42f001133a1a2a7d547d6368ea73,
0x922739b4994d829576e513c962727c122f72b28309b048d80c4f080001f59aa489ce699b748206ab,
0x6888038e08c0d36a8e21ad68d142361302a9fd3c5fcb30328e574dfa980fb2e1d6b9a082c0c0026a,
0x77d7e57e48b7a6d4a80800341112474e54f9087677cbca629abad4e108419d6763eccf4b3421f42f,
0x90c051cd870b5e4033397594d10e7d91d348653953c4c9eb171c5ce2b2060c1f13e9a47df11c40b8,
0x35df2340c68a1e44da103000a62eb10a750a40d001df236996891303000021cba168672244035c7,
0x9c430004c0de25a3eec0bc00aaab99242d0014a72e85a1a445753d4764288e699ad3cb1819a3690,
0xa527d551c4000e08d12c29bf9a2beddc44cc969450000439f04d9d42b09c2d110003304a9d42d,
0x2c158140000e84b142980e800a56147ba03695dcbaafe0eb0e1c5a2aba0cd0a4c9c341085d2b783a,
0x6940c0002b0b43a02e98142957ba036972d770b3ba958098b07f2ec0e8008948d0dda2bb113cb4b3,
0x72e47a71518ca3a50d6190a239a66bb3ecd944449e84c1267cb143a9e2250982aa56ef0b5ee80ddc,
0x1131a0e85076697a6a9dba471091a2ab8d91dd551c400686996c450000390d29d0e800031c8a1a88,
0x2c80570959115d53c521deae25400bd0db25400720ee20000583334147d002328eb331d80050d61,
0x1d8009a2958c8960007189f1a0e8507669dba4241da68a91fc1f6129ba4288e69b1819a140abfe47,
0x10e6b10c00c687d80c95a666b76697a6a9dba445a9495002321d94388e6b2544480f331d80089c76,
0x44dff68a68235cba195d910950028d255cba16869113d90a239a6c60649500096254950022750e23,
0x58c5d27400a431787a1a5809c001cb75a86a41c89121e5753d4f11d258002544ba629b0de9d76699,
0x878a94248d90a239a66bc39a2b1a5143513565a538cddceedf9c1150b2ee7a8c8b92a61240f166fb,
0x372bc2d0004fd8d152cfbb2420aa6e51eae7ccb4002c7b46250be16bb13f150a9001c89115c5753d,
0xcb5ff2580087b0e0d315868a97481b05cb71b1d1accb46973b455852bcda0147361cb4001132d236,
0x9120381d5d4f53f4747600076a54760004ba629b0de9d764c2ce73a738962709da1286a22472d291,
0x16ae41d8007900c714769ea2750c449ae23030001327c10c958c896a371a0e87672cbc75a861428e,
0xc79ff1d800a92687fc95000bc3edad73a1e30f16a66de385ff9f28a3304a9d640a9829926fb6e048,
0x53de0445c6688a3a6c9f376001d94acc9df6b61e30699c58eb9f018332eea980e060001d89587a93,
0x9d6253aae49245a6e04f0027a89d435864288e699aec69444473285a1819a3690722444340d60d80,
0x5c95d4f5833ee4288e699aec694419a36904440d12e9b235df689ad13cdd87a9fa645481eff0c056,
0xbc007482fb1c2f00203a462a40a95879d212e98b1ecc0de252ceec560541d80072e85a19c89114e,
0x2bcb262432000a551d5990a2327ecdb14492580012e98cb4370bdaf295471864288ecfb34b0896ec,
0xaaaa67b83bbf415b78a048c32145e24be2d01653490150009d17c516d451001895ccb6274000c90f,
0x6bf39879d2a3e91cb58ab1c0b9d5cc12426b16ec0c1fc23d5851d5990a239a66bb3c2baba491de4c,
0xa22037305091e9910c3a0bf1a0bc0013d4aa715172284a1a8891c760be8d8503ac3850772ea259a2,
0x730430031506e1a2deb3614af368051cd8713c007669d7f0612948f688320015ca4560629c83ba86,
0x2680ca9980dffa6c4bc687d0c80087b0e0e43ac6b1512e98868a9748177446c13c4f0022710d61,
0xce5ce8784fc55e28b61a014a9919d206c172dc6c36ab30c8000e896c3a1e6bd0280dffa6f3312c51,
0xce5ce87a900f715b7c97a1cb77446c90c1bacc051cd870f400a10328a851c684ba629b0de9d764c2,
0xf43ac3a1e4084fcce03141af7669727c3d0004ba629b2349f6884f0031a12c66a629b0de9d764c2,
0x4f58053e4288e699ad112cec60f66813f1a12e9b254320004fcce03a66a476452ba4e01ddb613c00,
0xa758053da2bb5d938cdd0a4c29c0eabef39cea1e85900926df6e33b4545d48838002470c9c89115d,
0x875340f4002ade213d3b0f61d1d6770f400855191a4b5c304f0013b4de1d938050f4004343723438,
0x78a38146595c5194793b13c001cd87a0451001c790cac1ce7b80a116b84f0003d71e432b0051ce7b,
0xbd49f8134253e706e0e79d4873c5380f44f14405789c72ac320025990dbe5c5194793b1440013cab,
0x9100902a98a6d5d4f5142564288e699ae2ab1a510e28da571accc197fc3a1c70e1421e767416bce0,
0xa19c89115d4f64288e699aec60668da400d4344b0de9ba7580255d94461e3082f000430ca88bfdc8,
0x4344b0dc8da6d8053da26b5113ecdd87a99a89ff152ff0c0569d6253aae49245a6e0080002f0ca85,
0xb2932030000222b030181327c055c50bdcb2f285a19c89115d4f58390a239a66bb1a510668da400d,
0x606833ea6bc42207400d09b4060001304ba629b21437372a2150300a828a9af1924c46d0150001d,
0x3841500041266ab06e8a7fe9715cef204c0061a663f3b459910bc00a629b215ff3728a06eab07316,
0x3053f074000dca4a882d00251216ab0603fcec6833d15bec111742d3dc1d001036f2510542fa6c1d,
0x7441289bc946ab06e8a7fe973bc81060cf7aaf105400a629b385ff9f28a06c1d6f09e0b67ac58a1,
0x80cc0c4c1d001cb2f1d6a168da431787e1e86d5d4f69990a17b1a23032476014f3ed3215a75b4015,
0x43d8f919915ee2e015e37568d12e7a112c19cce9365f36981d00317c601404b07c01ea0bc004fd31,
0x754050c800a6668a85ff81e9b0cc57a8a475b2766014f4e4b390a17b1acb88e1f30ed00742f86cc0,
0xf4001f22d708380022b4f64285e23b1833000720caff78a2d2b40590a59905640c8006457b9662e,
0x9f5340544c2a01da0ea47669d818ac3e9c10c2851483d00290b45d65717d075052530e13316a0cb8,
0x21f8755d60e7d4d0158644c07718a0dd9a76062e0fa9da0d9b470945bb13c007083d87e1d57583,
0xa0c4cc3839a75d90762d8a9c20e00090a17b18380f44fa42d1b2dd6571309f5348644cc62832e038,
0x14150003287e1e60c32002907595c0c832001c790c051cd878b8384f53987e9091dd6bfd5c5f4ac,
0x540087d5d4f58305668075d9a5ce0255ffd09b614a852f89991d8053d3143e0063e469a99178e2e,
0x2476354f46c1d000380c815a41d65717d9a01d75dd9a5ce0255ffd09b614a852f89991e6a53e00,
0xc80976457a65ff0c800a41d69a038bfc32025d915e997fc38002474e64285c1db2c38002ff73432,
0xa76e97f13f7e30f86c449eaa50dc45c6832001ff81e9b15d3f5b27680e7c0bc4c9ea1b1103d002ff,
0x11248b05f57cda6110007fe0fa6e7312e7a1103d002680ca4753d1b83e489ce6d8343da65d9a5e9a,
0x3940c30cfb52c569d6d00f68a06c443844f69aaed14d24b0150034245c4f00297a6c4112e769eaab,
0x9a8e97f5a607400722440cc157922f0e21f5753d90a17b183272cbc7591da168da67174f13844e1b,
0x1ff2569976480a76f40ba76075479b2087f5a60740090a17b1acfb26236341d0bd1b9521b56552,
0x961bab425001e48bc4f9a01da5c577669944da6d152ccedea456f024ec7124489eb130961bab41d,
0xbdd25717d184e60c800b1c489f31386d6187c58b302f001a6d152ccedea456f024ec7124489eb13,
0xc9ff2569976480a74e0571fc6d86114a085f66c9524285e6ab1a230c800a5e9b15dd9a660709452,
0xa5e9b15dd95b276094520bdd25717d3986181df26942500342cedea456f024e4c4e64285ec90e000,
0x7495c878169502fced158cc2f001a56e1d948e9dbd1fc0b8614fe081561668e6cbde239a4ed0bc00,
0x24285ec9144000bc4990a17b242f001479b2081240087ad1b3217858b35a8440015c14e1e0f400,
0xb1c3d110785821a7bb181453951e6c950bd7d58a54a2b87df9b46ccc48b10b26dbc9f2098621fc25,
0x45d9d152ccecc4456b6ab18509e6b1185fbec2f000380c89c095ff0bdb669b3b381ea456f0bb893,
0x9b0492e71886e1a06cb750ebe59d868acae6f2b43b6eebdc3f0be4c7ceefbb02e06c0069ab17f69d,
0xa76f40dc2ead42f000b97f69dc61d97d61b868b7d15524b33b455852bd2d6ecda0147361c2f00147,
0x2baec058005643276418cec5dbc1eb69a00a6c5712d6cad43200297ba6007ada60c8000bd597d69a,
0x87a2a1129574817059d11b25406e4285ec6b3e23635a30bc322e608c61a686e1a931f39d986ba82e,
0x4b0783273b7a9bc456f23cc63098625a07f166a7094009a2911101b001d274d1405c0009668a449c,
0x8ae1fc62d1b32162c425699b41633b7a8e07bb0e456f0bbaf20b26d1e063098621fc25001ddd16ea,
0x7ff130540015dff2569902dd92029dc26f4570369e8b31aacc86e1f5842f0009c0f4443b96062a1a,
0x1c573815a1286a21cb91c1d059cc05ec71453951e5406c380942f39848699ddbd12e76552a661b,
0x80f0d094009f30e80c34cb6147984b07400baaf4931a63b27cc3a030d32d851e612c17001dd4b816,
0x931f39daeabc02e7adc305c007317462a2b87ed1b3016061ee05c250769d504160004c1627a6e435,
0x1420309400230189f01d80e1f6c6ae0d02a798180004c9e9e6418350d20a8271285ada06000061a6,
0x4b3437d73b7b9745e5152baec7c818ba87809b320d025824bd18a902717787c9d2d92d650160027c,
0x62a1673052b26bc01c180004c11e7a05de66d8493b1cc628170022b10c17000169b04905f457f69d,
0x6000d09b605c00059dc7e2eabd30d932031205705f2d02efe0622b87ed1076166e16a21c160016d,
0x274b64b59407400d0e4cba9dc0d745c35b980c1d0027c80f2d0622b87c170769d7f5a66e64c772ea,
0x9e906077424b01769b4580df8c34160033b7b915075a67f69d7d5742baec7ca092f462a409c5de1f,
0x57617b40c34f183474160014aa715172284a1a888be1ab1c5191c1b4e54711254058bb9b0490604c,
0xa7d3c49c0d77e9944c543ae7c0c2ae6402a03400a600d12ec103400059cb75a86a41c89121f5393d,
0x1418001d190cb70167d87418003429273b1a2aa4545e45991746430167d87417001e48bc4f47529,
0x58d3b40cb66f3179466d05cff6e91041273c584ba629b2160069817001cfc5c1843e464bd918b9e3,
0x60e1ea7c0c30647060177464301473875879f534130eba0e992b1dfa6030388050010f4bd915c11a,
0xd473ccdf3dce008cff40ce73a054167494a539cb75a85a1a8da40fb9121f0cd3d5764285ec603572,
0xfc09a1c300340000c0401749d2d97d319869e340300087dd35866c7e40800001008030125d97e64,
0x92a7e76d5a5412606000631628f0170001f066d0058005116f8f0150026c125f969a4c7ce76bbeea,
0xa69cf1084b0f2759e97a3aa2876e4a9f818002348f19e95d47035d305a8d4388ea629a1083c9d4ea,
0x31efb06c00a37174388e1e698c00420f27516cea5e8c506c00061ab95d47035d305a8dc5d0e23a98,
0xd40eb3818001f37be760c2a91040931efb074006ae579528451c1b059d39b1f37be760c2a910409,
0xbbc1b000f0674183559a9301b8d19e95e54a11470766e74c16a371723879a63001084b0f2759e8ea,
0xc040ba2077bfeed2215077af8053180973e721cb7154a05000cff40739d613d74094009daec0fc2e,
0x892699ac1706285a1e546799c89e349ea4c6ac4c9f2522a9e1a629a12c0aa35dbc681b1e94793e75,
0xa168702a5406d9e6ae279e84c1ea7c2a94794a6d93e758342102ce774ecaaf00709400661968b015,
0x10a753c03c0a50e674eac00c516d7a09400760251bc4207e75675abb424f9528474d479b01d09400,
0x9b5aa835f974e6e0c00066d9d2182f0034e6a0260024c0968dc5c4b9ea27679ac95e54a1e249a66b,
0x74ebcb10de020009bae374e0d0c8000c19f6ae249a66b95c186a8d5022ef05acec504802000218f0,
0x8834d8c41505e1809a4c09698a6c08a1e54679ab89e7a1327c0c9f9811aa784aa94a589566d5420d,
0x7e4380013d4e62b95d9e0d800962554e83500261a09fa0d000b10aa37a58540330021f5756186c14,
0x8fdac10c003c2249a43d001968c46f6b1aa8b162872289e84cc38890e66da741634dd32e55292311,
0xa504c9f320814510025ba504758a289e84c9f32081447000fc0f53e5212611c00661ac8c4440022c,
0x14c0049a5ca50529ea289f9567869a76c520004c9f30ec80aa0e69d815db558520015e58a5c8a27a,
0xc684b23a9811c001567c136750ac27aa84d000cc12a75aa827154008399a931f39e01d1f95254210,
0x1e74d7608909a71931ecc00380023165847674511493e892699ac1674e4814e949284d9e84cc383a,
0x102756747e14c00d361c09b159305216d767d85c66c5300300c0429148002390a0bd0e658386a95a,
0x9a66d890fd5aeab942751005500205cb853659f65d8d366a4c149eb9b1d305a699b6243f56baae58,
0x14e9215419059d32e64815a24b021bc440d7e4d66a80d002dc9bdd4158009a4558919d5ae5815400,
0x9e2481002a7cea86688903400c80aacb9d80e0009bc1915694a49d80640006416158190003857962,
0x1083caec0d0027a1327cc383a0e69dc684ba600d9ae245ad3e5101981438156580599d74df094275,
0x64008ae1fa419e95e54a128751c6e10c4411c0d3fa289a66b589440584d74e4a1267e7619678698,
0xe218b44429fa289e84c9f0aa0e000761d45784200196a53288a1fa9eb0d13205c8038002318f328,
0xeabcb131a11a9b0ccde1b6875686f26d62aac980e00006438661ac862279ead11327c108aa06400,
0xd363186026b45d310a6e7bc38892699ae4a136aaaa67a0a8380019f6b2529626989e7a1327cc3a04,
0x66a4c07438002900643866196892699ae4a9484d9e84cc383ac684ba608e05c516ae541ba8706400,
0x95e54a128706147058b974f119b9fd66a4c0741d001ab95e54a128751c161b8b974c086326ec45fd,
0x5e5c935ab14a5795284a1c1051c85a99093e6766683b0a1f3beed202406bdc43000388d23c67962,
0x12e7ccba051180023a98c404b9e818a1e279519e1180092a521367a6744c0768dc5c4ba629b2395e,
0x246ff1244772ddf7599512400715d9cf9a96574013c4900175a71518ec470028d11962a4a289e84c,
0x811decbabc12c3ca1687c680a01e54806c66799c930607bc1bc002a1eaaa51c0e93e75c3ef902df6,
0x6799c8d24c181abbe01b2087a5414724a4f9d6ed02c140015e58817a4a289e9d77e84c9f26e2aa05,
0x9a66b10c461241489d9e952873c19d074140027a1327c2a9e1a629a12ddbc6a0106014a168702a54,
0x9566d835d39ba04af03307400892699ac189e84c9f0aa9499d0e018002281367e928180019865a24,
0x703000030741d454030002c40ccde1b687568302eb110c0007601867dac1be8789e7a1327c2aa52,
0x9d86502000070b99d97819433002699b60d74e6e812bc11430960fca1caa785d06ab307e4f8c46ab,
0x9d44a0200067dac89e7a13037a7430948f0a1caa951e17419b6a88d02032c45f50ced01d150568f6,
0x10729ace74dd49bac48101d00025a629b0768dc5f140222423a6b66c524385c16d5a5e90a9ea4f,
0x8a2699ae7a1301d56810b42ce1d19d0e28d1fa7889410001d37526e2a818a35ef92b1714aaa04010,
0x2aa0494a58b115a2609baac10002d08366d1d25256a928172e12e8d2fc16a1d473da761e81800224,
0x74dd41b6879b8aa81252b12bc260dea6eab1041d002278a044060000419f6b2279e84c061d37526e,
0x627a1327c0401d67d9d892699ac38a37171485c02000076d08366d948aa74317c60bf2f54707400,
0x9483bbf05b04176235096a9780d0bac4414000d41719b04000054190534d8c61809a4c0215e58817,
0x962823e2a80aa769e2a90fc2b9ac23bec15001d41b6871bc149b48a0b19b6aafc171f52357605000,
0x8e61a0aa97c01800218b45d39ba047bebc050153506b041aabf0677e71105000531507606fa1d01,
0x5d9d81be61b8df02299b064004e94c055013f1ef9bae375c15000d41add00419bbf30014a6b0d428,
0x236a86a88a03c0095035cc0151b6d10640e0a00faa40e00300bec0e0fe76aa82a038007be6e73dd7,
0xa12871bc0f7be6e73dd75d8080000f9e2ecaa409bec230a66b03c000a8281eb0051c5b93e755d840,
0x30360354386c088b19867c44d36318829089e7a0984c9f24cc383a0e69dc6b1512e98a6c140600e,
0x1485b03c00035615d9ef1be87b8c6d40550038004250d5640d00001008030125d97e64d4405d274b,
0x2eb110d1fa94a7203800960f80d2bfc441e054007606fa1c6d19d81c46580d014001615761b93315,
0x1481003800aa6aa0a80f0000e03c8d425d71810d6a88a9c1ef7af00930110514c54c6d752870555a,
0xd3631882908ae239a66b09ad1946491367a1330e0e839a771a12e9803c0e351aa235615761b93315,
0x2aa52adc2a0ae78050007606fa1caa9483504000008030125d97e6401749d2c0c022178b19867c44,
0x1489bcba7c31166dfa0540066044d36318ae239a66b09a51925ef04017235d76aa70d420dd3c42,
0x6400061d81bc10a1e692a835890180015e58818a4b2e81418002589568707ed01081594a249a418,
0x66db7c1fa6a3119241e9d82a0a06404ab7a9b0077af993d5916f15114779a59e9441d0025289269,
0x82760aaa601c3ca14180004ba629b0dc14061962395e58a3c07692cba050500096255a1c1f0c6d0,
0x6799c88e6b925efb1818a49e1a602301c3ca1418000eaa9a780a823002057eb11805e105f2e75e70,
0x859e095fac4601081e1aac173d2871b82500292b6de1a60fc3e088a16ab0296cbdafe02c2500251,
0x589567869a76c2500025892699aec69441867162925e10f698a142301c180013e511de062699b623,
0xc2519526daad840856c0baefbf8ca02da8b22edb2a493a8070b8006799c88e6b926c608c070c000,
0x2579446e9a66da168788c213d273aac235b007116cab1432001e1a629ac648b2115a3f088a1687,
0x7be5175e700600065818240258f02e57817a49d7815f0cb9a8925ef0c99e0c28588e699ac3c08c18,
0xcc009beaf7c032001d465adb779fa2431108276bdc12026ef094002a818d3631109d809a0d9b417,
0xb40331b98c1bd96b6dfa21a01060006799c88e699ae497bec608c3ca6c3b01aee0903209670b89d3,
0x75e70834421b6872a83ca6e520ec069caee815f0092af050000625806435a12874e9445201f8f0a6,
0x9c8167c01566dfe0600086c14c683ac3a1f061981134d8c6239a66b09ac694410925ef5796205c23,
0x65824002057c32e66de1060006621c0415e061d405a85a1c309572ea4a05040002aa5894a55a1d48,
0x98187ea5894a55a115a094909c3117acbd5541f0029296252b6c2600285a1c30a625506292761e1,
0x77dd6654260013e579d80f68565830a61e1094000901f0583ca629b108310ec0665aee219dec09db,
0xbaa58955db0255abdc900783077dd6655a1c6dc881c9a292d70580011c9576508a450287830001cb,
0x2aa5894948298320a82b9e010000250901f0583ca629b87011bec310ec0665b00120e4219decbb02,
0x6681000292815facbb110280b0e6ffc642611dce765c5654160019e672239a66b92460b182304016,
0x2aaab6583f3d81c77948bbc88046fec0b1876c167869812c0a02f1ab22edb2af60e8070b8ea46249,
0xa45024821a6181c000aa10818a50160021f585d7042511ba699b685a1e2383421112244f8353d06d,
0x9446e96e699b57a585a80742c046fc16c1c77dd6655a17201fc84c2070001f02d07c0011dd925508,
0x91df7644707400091d674847570954222a8bee46a5b913824001956871b7204e29207b902400257,
0xd6dc52284a1df041c1c6799c8ae238d2699ae49586c60740d08c6023406044dd0ef00bec09bdc1e,
0x66c2f0aa769e1f67e81e0ae6bc46238719e1101c04000066529a44488c190004266196065e176d3e,
0x8dd888ad9e112519a62404000042d1c383a0e69dc684ba629b05a58074194f8359be84a1e057c032,
0x14ecbcfb868cdc181900195687217201f06000b9a7374c16000aa061d4a4996238140001404144,
0xa2a6c00453745b0c1df0659568418309c807c18001d2066996e62f0640007c19420dcb5d383ec19,
0x4800654190640077dd911c1a00050c6c5406400c4717082760685b04afc04800046efbe409bb02a,
0x7d9fa5e8120441877abd0c8dd0aa769e2c4bb0200add3059ebbf02c06850065d279da960c5487aa2,
0x6784495e519b624834214f9440525896c35a128752031428a641d8c2159a6aa4904a6fb6dd404800,
0x6a74013c18002996e62f064005841705c00374a50355505c180004e4f13887911a8ae481c1400223,
0x680005c18034488967816c29c5efb04418000863f0f06593e5121c750150540006017234190533e,
0x7394a72f3e6674045f436a745034002340d3745b067170441a0533e6a74013c0d0004889678bec29,
0x9324f04d4fc5c5b04c00655a113811a4e8e2910c518110020780d3f0440074818056850356186f17,
0xb1a516799c924230ec06bb8130440d749df7654a01800045df76693c795180c11002d0b3a2506a78,
0xa1e73951f553c0d000060366b88e74110060004a09e75034000428da404ba629b87c37a74129a66b,
0x2270e0480057417952872186f658110028da404ba621f0de9d0355d05e54a1d0a3f1480400078085,
0x5201000085a16870d46d3d0aa65aab779187843f3d9a8a494881488cbb02bf80b036ed1f8130021f,
0x205db461fa3dafd569a8a488834275bb40b018005855d20e54a1eab104110001304417a34104290e,
0x95e519a66d88e0d110fe8913e5101204298a684ba371a804220446ea1687950351b4f453caa65aab,
0x85f59cc07520a61eeec06c90c7325040001fa7529c0bbb6ca2480765abd750070000603e496699c,
0x40807001ce7173fcf814000a61eeec06c90c732504c00a629a12e8dc69d71ba85a1c3a02a54c394f,
0xa75fd02e758004533a50a940f2aae919e49752ae6582a786b8a4a1b817180514a545d27a1b062e03,
0x102ab0fefbbbc2877b1aaf44502c002ab2e7840a0004b02a8dc68260eb0e084135200703673b2297,
0x5207b242769e29d0fc0dbeeef0a5dec6abd1140d002053926f785dea4aef934130000a9424d9d678,
0xbe9f69416c9d95a1ec150029b1171a238172140da1c0d0034d7534e9be497c00f0500004c0a02e4d,
0x242ec0240002e50a1ef90c40b000aa9be4d815f0af40f9259a04815a600d0340012f1a11422a5f01,
0xaac2a1ec400fa75a1d481f8ce1b81603d6157649811d3ab80a00298a6c1302a4dbbeea0240b5207b,
0x12e8dc683ac3a1f02aef3280f9259a02de105de021685a1e5401d4f01c00042010440b000485b276,
0xd274b0300885c0e1327c0199f67407679ab8d00100257946699b6233fa248353e510146580d77809,
0x20019e80288cfe110010000297c05020019ea699ae511359c9240200001008030125d97e64d4405,
0xc0497c05d240c
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 965 75 0x1000000000005be00000000031ffc000000000002d800800208000000000000000000000000111550010000110001040110050010010015010111000111800a25cc800000000000000000000000000000000000000000013020000002000000020000000000000000000220002000000000000000000000093880191601248f107e01001000000000000000000000000000880048c0000408891800000000008c00808800108000000000003400081009c0b02000000000000082200000000000040000040040004000c50004484000045040050c0044043008448000000000444446964c00001000a0a9a400001000012000243060000000000cc804a30000000000000002450800800000048c00c524201802302660084008008008b7737737562aeeae3bffffff0249a00e48ffeffcfff001000023beeeffefb790111106c8249228e48820a2081ff33b28201202015f30104d3597443c805f3482497fffddfffbdfe0000000000000090000000000000000000000000000000000000000000000000000000000000400400000002c102200000128028802a68b28b0000200002e931fc282322bcb4aaa6aa060e46c6ce044504cc0022a0aaa2aa33552d1110b61501049028e6226240a482603ccc0480ca0cc8403bc802421abc098332fd11c3626d0142dfffff73fcffffffffd71f
      ((0, Nat.shiftLeft 1 129) :: (Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 132, 0) :: (Nat.shiftLeft 1 136, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0xe50001fb84c4468decce49d26b405d179abe4c00e41c082c7ec4792001f47eec0e440087caab0790,
0xd6c2d0d288ce40fe540047451a3b39c6cc9972c8afc2da20ef87852a468603ecd09b18c70cd11705,
0xc371b09a6401abfc6050b202d0d288ce40fe5800972bf3be1e14a91a1acd09b113370511718c6831,
0x9ea8c96d25001aa76c6be60008e24d68397003943be1ee568eb3434336c8c145011b0cc6023e5400,
0xceaf08df91e4dc074caa136beb0468dec2e7e8a449b96972bf14a8609b11e56c5896a7e620192925,
0x80400dfb767937fa7ea1ddf82785e2de37955d74666338fe7d9fe3ab94ff47d6665de877ccb4311e,
0xbb7181e4ad001b36c64893892682f29128e860ad0d35b2b4008f397e4c00972bfb1452a18fa0a2cd,
0x9306a5d6c6cba6a856781a8009223c6ce3c001b36ea4d681c521b99000aa2b793ce9e85996c7b0f3,
0x930005996c7b11da3af032d56965b06cc6ae4f3a1a80093a44681b0001b36ea4d1d1c56c19322203,
0x7929fa84ff785b61fb0b245fa93393ce9e77a1651a90c1a8006cdb1939b0a38926811d0d2f2d6e18,
0x9aedc5db31e64de2dc3e306a001c47eabe1228e6c1b36ea4de4da0715d7cd20386275a0a679d400,
0xc34f5149d4e6800acb6088a750015b5e2338fe7d9fee547c6a9d5fbe46be598481268ea19ec7e1b0,
0xa46be79de87ea75474915c1b47111f9fc7e7929fa85150b9e155d657b39a19aee11879c606a00286,
0x8e956e6c009d29888b9a0006a9de9390e8e12a91a62224540080925e23898f06a8de43a3b3a12848,
0x12848a46be0d02eb139a7a186789b96d10d5c10aa2025353183cc06d4f150c25cdc91c47a7fb1514,
0x25acbbcb72e4b2574b70022688a91a704ae7400a61c012a9c2da12a230c0b79c001b371e4d71c00,
0x8eb9e79f3acecc4314c9a2d5d69a31196f0e7c0058ac35a5eb9a6e675918e7800e702da86a4c31e4,
0xc48c52e55d5b8cc2dc00a90b9e7eaf17fa0cede75898a7ae0bbc719057a1000c4316f1574c1e8000,
0xc64d0e8c00b071f023a20033acecc6330005d0b7a7ea27910768dac78fa1784b6589e777b3acef1b,
0x142642c3662dc00589697ade1a7aa1a92e60f0b84630c0b42bc3e61e8844d9b7241a0b759071a557,
0x6b10778c4fe85da78562778efc6fa2e70002dccc79fa3791faa7ea17539c0f82db05e1c304459599,
0x1c3cc302bc3f9c331e7589697ade1986a4b9ba246044dcb6682d06759071a557c64d02dc005d1a3,
0x2dc0042aa241d57598d0338fdc679c0037eddb7fddf81e0b78de7844a37b499272debe0fa9fa89e4,
0xa228ab3c40a04b7e21b971e489115c5e6409fc28b3909e717441ea20f900af9b797e947f1b17164d,
0x7ccef7539c0007241e9ecede2e21e871f64922445e4926c5c59379c00274e76987004aa3a0ea7212,
0xbacc1160be5ffa10003eafac1d802db104412a8ec3009e71b9dfb7f78a9ea85e47ff81bada38eb9e,
0xddb7f78aa4791ffddf81e09a3de379e137b499276b1e32e7a1e7e8e12b53d803601f0ce7000abef1,
0xa3a440c579cd0926c5c5937a30004811b18e7c005d2b27b2267020e84a88a2acfe729fa89076e77e,
0x41d0aa8ba50031cc5c0b0c6ede90006c5c5935c50029ea86e6797886e5b471e3c41e88368d4c2b9f,
0x1e478562e9800e0780791e158afe7ce1e6f2fe00244571799027f24abecd049a1ba4092d0e9000,
0x24834b11755e7353c65486361e9e9fbc90de2f8d6ded49b5f564cf1002fe809e7e99c475dc64b3a7,
0x809e77ad86e90007b3a378b886e5b471f898f1c5e3ba5a20da18cd4c700de928e12848a46beb0718,
0xd1755e7a51c83ccd61838ab3c3e6a989b7e9400a20da18f35862b39a9b7c126205f18c5806e9400,
0x717808f10da7ea2791e1e99dee968e9115c5e64024abeb02e501df3c6f419725954b4100048af892,
0x84af40c70ac687a115b71b66ad246d0003c1031adc1f997edee9400e0741dfb7fd0400e21b96d1c7,
0xbd39f08fa5000483e008a3a869115c5e6409467f248ab669a009028cd0b7b40337a166426cee9688,
0xbc06d002932dfa50006c55c6daf8925d5799128e0d3a5a2072cd61838ab3c2a6a989b71b40036a12,
0x1ca889133418d79249b16d78be33a8001e89d21b852c4e8c006d1c5e95e87c2ab1b7a355d668cc73,
0xd63aa0025fe3358e2fab0003c43b1ab382aea8006c5b5e2f8cea4009d293e761b85e98cd44aa38c6,
0x99e94d61f1eac0086f3585e93a5a9a9115c5e6409f67f11c33a1828092d0eaa8884bab6dede99df1,
0x86e17cd7ae0038484a0edeecf4992715c586a7ad00247eb3ac00277a4e2690e8ea604aeb00057179,
0xec800a7ea10fabe2d82dc33b10028ea684aa623babef131a3354faeec0002f948647af00133eb5c0,
0xed8007afb35899579ccced40019865191af19000e21c7ed000311ebced6279fb3002a42dba6c6dde,
0x3b7ee3a6a7b9eee40077a0ac4bb8002a39f1e1a7a61c282bedc008ca365f17c000bf2eaeb655e1,
0xd61f1d600058ba6a91ebbc6eb8ccbf57fbc00062185aeeec00a7ea17856279f3b06e88188616bbba,
0x12b60d80006e47242b3b79d8a7a3a3e963b43aafa06f105bab00388ed244571799027deadb797e94,
0xbb0c01bab91facd80cc7edf0aade77111da39627de43c695b8fe7f11c4ba47bd00178aca43a3a26,
0xabf3a79de8589696291da3a4356e338fe7fbc2ed0a02447c1e462ce645b8423be0029fa843eaf82d,
0xb3baa001578cef01cd667a3a3e97a300247eb3be7c178acb6090e8e8980712b0c86c36d4fbf002ab,
0x79d625a7a38ed0eabef18cd531cfc0ea918d62eeb3c24ea8007a1f062bc000274a6baa425c0838df,
0x244d615c9027f11e860a024b43580004712e9111c00a228aef7bf719b971faba887227e4841f3b,
0xe721bb10487d33d62917ef4008eeafd628e12b320dac40c33879fc09d29a849b43821762b3531bab,
0xef6ababf3a122be79fa37a034b118a7edc4714f14b092d898b23bbd0029ae6b9a001f05e1a3aca75,
0x7098acd5f318ac857a5eefc00aaf3a099e7e8d625a51890aedb0c0bc70d4985c2e8c00a384aa479a,
0x86ec485e14a61c2cd4803186268d8a57a462c1f397abfe8c007c17868eb2e724648e1286ec47d217,
0xb23206e26c01e9fca82e23400719b971e48eafbd9115c9027f11e860a024b43a3efe74a4fa5e7612,
0x11e7f90e3f56c8d0017868eb2d8243a3a12128486d1c2cf49485ec423430cd58accb3c189f345e3a,
0x15c68251c800091fac5e1f0aaeaf4768e8f3936c1b370800ed7aae8e47eb08d7c2abefa864768e,
0x2492c261a469000a4d5b5e3977c2ab6c7209128e122be0d0927eec4711f34b1d762e51855f5a098b,
0xe1162b0d6f7adf7986f1c3c16a8a690f288a8211d8000a3a9a129f0cc96ada436b11f4122be711c5,
0xe1212a2162b0e614383ea89f7c3ece0ef60001f05a99c8d91bd811b00294b7a5fb78007d1c46d1f3,
0xa1828092d0b79f16c5fcafac07d56d46e7489a96d813975d884b2147108d0016a672148d9c46d1f3,
0x7d73a649e74b0006cb8a6cdc19391b0038223637709c66e5c79218b8eeaf69244571799027d9fc47,
0xa46bee69fa711fb5e275540009115c5e6409fd205404747a8675c280924d946d06c55bb79fcb0237,
0x6e79a7a1fb711e4a7ea1435e1e6d9162c00dfb88e038946c8d7beababe3b8f115719c74b28e12848,
0x64a1e6caf5471145f9c100079e7db2001656391c14225c56ad97192001b943570598f13c40079d15,
0xb063b7e8349d58be05bce01e4a7ea10b9e170677a622262c007a1fb6d0f14747e5c11f9fe3f55dec,
0x1c56d092839799518c855f59e2829027d99db797ed0b3c27708009de98889c1002ababf3a122be,
0xdb6e7973600016370a1723281cd41606e88bc42503c6c3139fc619201a1e77b16266f8c06a791992,
0x64800d838a9730db9f15098061431c5ae213d31a3888fcd6f506e8803ef50036dab625e28004711e,
0xce33d122beb05fa0b9bc64a141a5c56d092169755e70e77965bd612a230c1c806143355ace23d31a,
0x9d434b12478edc7cca48248305e738951e87098cc1e15bd400706478edb971e74cc87092036b1030,
0x8cc169f760902346cf8a0015c61254d8000716f5cf7070d830b12f5003328eeb2d4e22c1c00122be,
0x7b048bc27505a8191e3b6e7322318b002c0b102e0db1ecc9f88ed74e68000c1f4cc9638ee3c7b2f0,
0x6480091e3babe9acc9f00dac45a9f4648008dd8b7bf81e01e4a7ea1071e1649f0bd79a7d38a58f3d,
0xbe21ee8c0008f9fea800d3a5cc56e9142595af00887a30016cd891de6c0064978a4df07eeabaf848,
0xa21ecb442518d9965c180f686433aae8e3aa9f2e879bfafe64e8c006f3a34711ed0ee7973a3003a3,
0x3fe7da04929001e5d6f2a0af07b7ab00030e6de8ceb936ce4c249b9bc8ff436818601e0a75bbc10a,
0x8cdf0aaeaf122beb063c7e834b1320711e4a7ea10b9e1e8f5dd4e18eac7e8fcad9fd1f2b4006e5c7,
0xc688f38af8c235b06212a22ce43bbd00373ab621dcc004711e9fee74525c55ac891ba30015b5e293,
0xc3d7198a6d6dee10021282e8ac4426ef800433a3dce5cc36e7c56e90982801850967185600e884f4,
0xef56554a1e778eaa9ae191a3ead2e5966e100373bde59b9640bf61888e15d6f61b85f9efb081191a,
0xb81c785bc5d5798e2e18cc16a05594450e0a68854c253531801b15c59de597a3973732b400bc5ec,
0x62d92715b42b6478eeaf6e5c7a6b327be487c036b13815ab690c3807a048afac17929fa87387e892,
0x7c2af5b3937a33a6800092244571799027f24847a19b10a024936d0682de8eeaf7c58b0028e12a91,
0x4b000a7f0b400926ddb1ea64d8d1f1ce9e959dedbc2ed1cc7a64f1c16a380018bed1b391d78a4d1d,
0x94559540008de436e5c792244571799027d9fd2011e8609828092d0b7a387938071b817beaf4b23b,
0xb3993e65e9d6615ace8299d2c002489118b571799027f11e86098280930bb41e4b7b8081f8175d50,
0x5e2938ce3f9f67f7c2af11d1fa19158f3930982809381ceb807a1e4a7d66c2dec246f07141e1d088,
0x5e6409f67f40047a19b70a024b42de345f1c2db17f0d100178a4df0540004b150ed1ba6ce479355b,
0xc036b118b0015091db971c70347694b0002b52caadefe07807929f347b491e43540ad002489115c,
0xa7129002ab7bf81e01e4a7c1c4b23781cd190fb44b000a3b3d12a9162f328edc17c2f5e6b8a81c00,
0x9027d9fd2011e860a02409ad0b7a3879380e05ef80a4b4a6afcea74e76a06e23b79e984796f12a30,
0xcd41ba202784ace5c1098e0007a2f558c8ca05ec05af081c0070675819b8002436e5c79224457179,
0xb8400ace9988e99001b7b526788eb3a80008508ca058c855f5ace82a1267a1000717a98508c85e0e,
0x9025f9f6a0c200086223cd6d406e8898825c730800027a228ac301b0a050b9f43972f5002d0b3c27,
0x6e8803e12bc15f8cf7300016bc1edbf618cd41ba202503f1cbf400acefd99e5f6defd00299c2282,
0x8386916b0e77965432e1bd708bf67da064008111c7373cd618ace626de6d9a982cba57941564a400,
0xd2c46e2478eeaf6e5c7cc9ef92030e05bcce3807929fa841c1c1e181e748e0925d579952846d1c2,
0x5d579d3a5cc36e7c542601850c616b884f4c688f7e6f8a666a989b7344008dd29a384a12291af9fa,
0x6e5c77929fa86483468e070707869a1284864a91af96a81732715fa0d02eb11e859430249bc433a3,
0x86223d6d0aa2027096d483e62b871c338d1000ad4b129346af8ed78a4e062b4007bd50e06478ef80,
0x4a52ce99e17cd977505234400e01c4e05f37ad624b00080a05e07a6e01290023f6e5c74364059a82,
0x6e51f1f91d59b5b7a0e28633aa0b9399e516ce4c6de5f98ae1c2b1801b0cc54271fecd6a0eb35e86,
0x901c76e000a64d1bc01ea04ff6e47e8fd1d9feedd6f9feaa8a862620a282a80d1001ec3467d9fcff,
0x59af34a52ce99e17cdde5cd972f910be9c4c38ceb34eb7504c87b008180026829d4dc4002679f63f,
0x33b1c03ace07910bcef89721ed2abf8e886000eb7504c87b05130009f6818fc1e6e7abbc10d7b1ed,
0x5c5b8818ff6e47e8fd1d9fee55b35b47de821b3ae4db39311a4a6ed4b1ece99e17cd7365d23132cd,
0xbc1ec4b3a6785f365dd41484c0027d9fee5bb4ff7b12c6e7a67851f7cd7365c4c48c4c0026d9aa9e,
0xc33150947fc71711316ce6d1d62db9d4d0d3cd66130004a4ceb86cd35e863ac4c8fdb93fd0da041e,
0xce8869880e6dee19aa9e33929c392c77ba613000c2b0f01886000866e9b7e3662e2f0ac3ef201846,
0x1b16443804b3818090a001e1779624400013027a2b0c0a0149fef08fdec6e7ab3fd0da0566711e8,
0x8cdc56d38e345f57e50a862b31304c0035dd6c30477626e5e83fd0aa073ab441e7103dbc31a0629e,
0x7a1b43c47e4757047e7f8fd8455e407b1b26eaee07866a068699cf5acf7088c4c0015b5e29368192,
0xafac10d02eb104c221c5345a06484c001c19d5fb34400248886e888001755e44c8de5470675ce9fb,
0x9f67f4012024847a19b76c7a90a0260924d8d2d0b79e959dedbb6f01e866c719382c7a0004a12291,
0x91b7386d0c5ede97cd4822bcea593854e10009121db9344005e2b28de4385f3a71f349115c5e640,
0x991f6d966351f8c5c7a0023790f3acd1b971e172150d91277b455c5e5e89027f401205c1660a026,
0xa0a67344008de43ceba57a0f1344001e8d1afac00f83fa22863855ba4f20e46445b3b48fe7d9fcff,
0xc8233913b46e9b38fe7d9fe4de5c4747e86ce828091e8599ecbc01e1d2ce64f997a734d6488856b3,
0x90fa5e71e8d9c7a0004ca387a714d15e23790f3a71fa57a244e7179d9c88b0030d784c000d156e93,
0x9fc47a182809026b42ce07817bc31902ce10004a122919d4d1001796965422000afac0d7848a3830,
0xdb84588af43c4009aa626dd0000291d4c4588af43c4005e1748df3a3468e90db971c6c4124457240,
0xb42de821f559d937e4734271ac5ece0f017c5b1902ef07b1ede9381e0110a906dd9c303c44440349,
0xc625f0f2885807f46800acf6188d0a00244571799027f24abeb004748286cd04801cab0a02409833,
0x1ff180f06d63e155830497c17b860ebd11001b160d4001b7411b4007d615a096000028098d620ad0,
0x23c350015759a331cef0e9381e00359fee79006d5818f1fe88a283c377180d4000d51aa2b0d097aa,
0xa63a812a9c1b400715b4e95e83c68e12848a46beb04920d2c45d5799510a9a9006dc351b3a7b9b0a,
0xa026b42ceb781e05e08c640bbc1ece919ae05ede01b17e71ac5c3c40316d2510116f40d4009d39d,
0xe9a0e75ebc80e23a5035001b971c351b5e87eebecd04801e8e85c859115c5e6409fcab12433a1824,
0xb11e86d1701f91f9fe3f55f607b1b2902eeb99ba6cc1e19a81a1a8abfa679343d3d427809e7b3b70,
0xa1af00902807874b3993e65057a7595521599e781b4008df3a0d643a384a1211da46beb05c124434,
0x400e2c739fc6086c28cebb43ca21294b027442cdc58381b4006e9b393797ce9e85c1664768e7b047,
0x7e24409aedc5db31e64de2f8c70c49001c56d07e1b5b0a384a1211da46beb056c24834b117542b5b,
0xa230f09c251fcf3c7171598a0a18d720a7fb401f1b4008fe7d9fd1f1b491e46be598481268ea19ec,
0xa2b1d0f42533b18b843c83ed1c12823f41e7e6f021b0ac59294412c1d0005b36223830d77533889f,
0x192cc59101e400901601d07908025b870c83c86a09f91d000c73183383ca22e11fcd75c47900286,
0xa46be715b424834b117542a6a401b71b4749f67f3f47909426a28350031ce7f1882eed0f1ecbd129,
0x9a7f21a40081f9b868283c49002ababe3b8f04ca7ea23843556e93c8233125b971e44a384a12192,
0xb3b0483c5a001a471879001ecbd06d78562656051d000e012ce06021b4009d27791c4c00025a2b0c,
0x1271ce7f1882c5a0f03ba22d109c4c7c2b291e3b6e7320c3388dc74bc6e605a9f019291e510c5902,
0x5642943a88c582535006c6079003801e7818087900150704d17c07400248249755e50a9126a401b7,
0x8de54ce069c3910e0381e09e7e11625a5284d1ad168007a3388dc79441e158a05655ecbc63305a81,
0x1507046900048af834b107491e3b6e5c7cca480c0e0715b416a9ea88921c1755e6441e674a6a0b,
0x71f329218b0dac4cf614d6244715b48dd5c5e6909027f84a88a2828c3024b42de7f2be01c3ea7c79,
0xcca4891036b115c5e6149027d9fdc511e8609028b86de7d5f15b4aed365f99db71f8001306991e3b,
0x9027d9fc47a1828b79f57c75497e676dc8f001f485f3321800ccb5862f3d214005e2478edc7ae369,
0x7c1e81fa3723e4790eb2cf48662f071680071eb8920858ec88219c56d3078398b0dac4b873d9115c,
0x1c8f001fc7c5b121800a183fa7c07022a4c371b25d105c380e06022347e000270a28a1e40016879,
0x25da825c00239935c4732547fe2a9fc30072ac0023c815c081002408fd842800025212a230c0fa9f,
0x9fef08fe34d806600286a287e0f40809ee7b381e1f800938a09fc7e207a96d9c3208abb131e2561b,
0x24790c749d6b2cf62262f32d4e3c7e08825dba6cc71a7e4de2c6670f8c198008388f5c07e19881,
0x5b58f9508f002c4c7a1b22970204002547fc307e0015cd82829523370ef083c1e07014a8ace41071,
0x44170e03818088d1f8001c6409f67f254825c47f1fa8801e9f0f871001b770e678aa782540086c95,
0x8cc07d830c09ede9518f2b87fb508e002121ca8820800ea48e1c471002860fe9f01c08a930dc6c8a,
0x218811f87183ae1239b123ef00781c052a2b39041c4008ce34d808f0008e23f35209701cef0e2a9f,
0xb3888000925d57942a549a98cc12152040083882b397009e8a37c7e00048d92b82158b85e3bcf088,
0x205b16d7a99363457088a2827096cec660f16e82631f116c002217060907a20d709ece2200037cd6,
0xe7c3cb9806c5910e03818088d16c007e071afa758ef32d6085bc58b0d88cb12818cc16a8b3841015,
0xc1d8b0dac4d90481d2be8ec92d62f15d57942b389518c582409f41605667a88816dd0044449c6170,
0x248601c2a25d57942a6a402546df1897c3ca21608487f63c60001f05a9638ddec199b971e4816dc5,
0x70c8731aa2989709a84942704c620f0f288b38271240083ae11808c85f351f8824257018000715c2,
0x9027f1e447a1824b86de7c5b17d5885b539124008dc85122be181b4ea48c85c92cd5755e50a95284,
0x7d04c16c005a96c621391680012a911685b1306991e3b6e5c7cca4862c36b10495a96cd8a4457179,
0x3f1c19800131f07a2b8d1d200984459f0bce5f901f17c300f18ef15663318c0099e5f6dc6000214,
0x6d060d36b68706382c6684a88c303ea7c0716800a71597a2333f747bc70e1106dce510a7819a2011,
0x7a3a518c00542478edb971e489115c5e6409f67f11e8609028b42de7c486afac06c5f55b4f91685b,
0xcd4371ca88c6811116ed02c16057191b400a73677c030acb3c85c69003a57c07ad7b640c0660005b,
0x86f3ccd4370c0c61ca88d917404520311677e71a116ed02c16057190d4007c174ac9ec7e21786f3c,
0x92244d615c5e63b9027d9fc47a18240a2d0b78607c486afac06c5f55b7543e74918c661a46d13217,
0x18000e969c86c5a0018a589694cc4900001008039be729e78fe238946cad0d449a385a8de436e5c7,
0x561bf1886d00169e7a361a40083b84ded2649fbb6b2cf2e4c5e85ae3246600049d9de711337e8845,
0x401ab3837002917047a0028ea72431d00018b7bdb5261865ceeda7699441c4008da3abc6eb8c855,
0x7beafe963b1fc0086dc084a880b43eaf87e0030cc56120babe7003fa1a17cf0370bee7072afcd014,
0x4d48d00173a8e3a2200087a0a6fc86002abd2c4821400ab67cac6462080058d954c481001bde0637,
0x22290eae25c006f48f25400896215ac92001bc72e048a44c23c007ce1e6f08e0025c9655257981,
0x908490018658d382b80058d662e8ad002f1bc01e2ac0028226aba478fd5b280005b15987e3fab8a0,
0x384005aec594ce00033da683085f3c35c007fde2618d6001e1a86a4790ad5a4494ccba6465cdcac3,
0xe0dcb73786148aca1ac52027f91a3e558f1001d674d1eaac80a19ef14b8172ce200162629e1a85e5,
0x7bf8172dcd2b100002ababc48472be8edd621487400005898a786a1a90ba3e400209cb248f500381,
0xe112843800b02c40b832c790a0033c7e82ee1f5cc3664e138641400638f97907fa7ea17856543100,
0x72dcd3d4ac9716f46c0094e2eb0e5c9a6a843b816f45bb002ec9f1e7dd1a001ebb990a16dbd70382,
0xc7b1308e882d2ef2c55f2e88a4716f5fa5cb0f748ea3e9fc78ac4966fc9225800419197591c00381,
0x589697869ea86a44691bde1ebde6e6259bd703828eef1ef233eb4960005bb02c486c360d032ccb0a,
0x33427b3529001f37eac048000c36e799080ab51d001cd2b16b3d286990803c6e746800e17842d000,
0x3aac15500089a22a4139000cf337114d00023a0ab07110f848a22ab0452c002bdb02c4c24ea0b688,
0x580004d154b36d209e884bc3eaf8850b41cbd560001524d154b36d209e889403eb06a68795c000ec,
0x5593c8e9665c13d2dac8c6e5c59c00e07836f1bde1c5b2d15c581564fa575997086d3d2dac8c6e5c,
0x2578c99fb946710acd5d400d4abf8e9710013c599702d938c6f0c97212b22d295cead496d00152,
0xd1bd2152616f4f62d674d12fb845e1756d5e6575d59f96467d4acd55160002a6caa274e211b6d79,
0xaae90cc9ef1fe3be0dbce1cb44a55c5593e4c5704a4005837879defaaeafde73a122beb063bdec2e,
0x1fe178ef87cf034aadefe0cb4e1960002574c53e599701f8b64f71bb225c57000582c0b107e0d834,
0xbe0460c71a610000801fc45820013c59970b80b614b1b5e400e07836f784e1f865d4001f836a4332,
0x6612243dd52d40067d9d1d4b575596488b5002d260a7d9fee53fa59d7217a6847a1824b5c1abc018,
0x1e659d7217a429a4e212a2847c302401b1a0c6f8bb42ab38b5802494927aa328798c2a000b530d96,
0x16c87d3d6762ca35512f5e6a695e368c9840a982b86cd83827a228aa43b137d530a8009f67fb94fe,
0x5c6592d4001d2901d00012a914e69891d296fd60b1175de1e77beababf3a122beb063b0ba1e6f485,
0x10cfea06cdb441e19c2c1b99867f2a30e32bc1290016ad563743c009424b8cad2d1b4f108440c2e5,
0x1840669b1b51184001fb85f3c5e4008987eb11c0d18307eebe1133cc2c3f0fa86a207d364269fdd6,
0x16cd5a3762000666478eeaed3d295b35661044a4622701fb5e6c00c129002c10fc3ea231feec62,
0x9fd12609d6275bfded264a58f0023a632a674dd68287dc458e0024747e7f55e3f47c003f876a058c,
0x73e2687ec1ded2661048d458f001634351f639998ef4f63dfb73d34ded264a529002bec2c3fa1826,
0xb392b802494926e9e92b00193739d27652b4ac001845d6759300134ded2618ad01845d67592001bd,
0x2478eeae63c5be46bdb02c4c261f1f82d0d28821b4bd46a604e36649bf274f72a5d367b7542511,
0x6f62687ec10f8483dca9a228ed47751866e9ee8fa6e414ac00ded26498004a52b665744351f63929,
0x47d7463c00ab92b58f4f4358e7589d3fabeb067d7ec44a45bd888a04ac0028ca9b058e0020bc245b,
0x274a9a19d6098df9fd11a04203f6d05660e56800801266ff84493824ae878d639569764b92b00247,
0x9f5fb112916f622280a00020be47116f4dda1a1fb043f6480058d7482f11c270e16dbd89a1fb043f,
0xa47561118466800afb0b0fe86374dd002268896c568006ff84e0aae5690d64b4f639d6274feafac1,
0x4363a632a675a0a1f71128000ab99a58e0bc245b6f62687ec161048d458400192d3cdd7edbd8995a,
0x482bec2d650fe8637129001e47be9fa86ababde178997595de79f3a4a58f4aca0ded848de3b5e199,
0xbc023a3816116d1c683d6680082c5bc258400383735cbe10b4e1d29589737cebd91a1ea8d2b001fa,
0x565a8001a46fc9b295d669400984d31e3756900028c99759a0001732223a87b2467c0006e8803ee6,
0x3c1705dcba45f646c00075901a04fc54a6cdd6bf895ae0021f56a9112844d9dad00111a06ce3f509,
0x9a49bafdb200118295776fda449b7b20c62c4193560cdb41b10004a12046a46e67af81735c96f05b,
0x2fdb2badd604ca1a05a83f45e565cf838a10006d6c9d627174ed8bf28681326ef3f7755fa595f800,
0xde746b995a27291181b175a6926f756fc621800016dbd7277879debde6e611691cddb15f97768e36,
0x26dd6270fda0574408600026926f756fc6226c005b0ad181cd725bc7e0a5c2ae603c600037879deb,
0x79460e05e77aee6117378dd785663b8cef118000abb511805b285bd7255fde1e77af79b9845cddb1,
0x64c00579a7964bfbbd7e00126dec621799328400140626fc9b002bdb07a27cc070f288c59b0a3874,
0x6f9d095a289d94d001fd9b94d4aa9b534007f9445fe8bb8a3d6a0007f524a1ed38e5a700348cc617,
0x65800abeea305b4001526592d6580020a7c8d9b3001e1789956c400d3f46111b0001fd4926e5367a,
0x16f4f6c030cc9b90021b1d04a0db326e000795b16dc0087a0a745b6001cb7361e91aa36d40059196,
0x12874710009b101a05523f1c3002bdb045b01cadc6dc2001945c9614c1c10000601f2c6e8006e2c4,
0xa443012b675e4006c5e27c2ab5998f71c00e13867478787abd7cdc6000443bf3972de771400a63ac,
0xcaa5e0babeb343975c007059b30dce0017c8cd7c00247711c40004c4e6918984a1d139002ae56979,
0xbc4c4067bb92a7ba2e8d9adf1002323057d7c400abde96c5f07b400131b87a400a8f2c879d900152,
0xabab291dfc00236739ce001ee2e4c1a015d841f9002f1bae322f9527d400a2f295b9f27d000189f1,
0x81800af73e87e05002bdd185b8100008c22a3a0300139711c400139711bd6e602002aead64780000,
0x8962167a14002d0b3424a384a83c005b15aa4643a384a8200088a2167207002475e22290e91a384a,
0x8a800aff2c9903fcb6270020b3431188c00dee0a17f11870007a8c39684ea56180025c9655285400,
0x9000089a066b63c00381e0a380025c85597b951faac168d0008aa1e765bf89e860fe27002c1c7c3f,
0xcea4d938008de3ba4e4d001e09684e9ea4c00245955cc92000a5e929da20910007825a13a979ea39,
0x99c00a86a42b6620027b0127a8900400298945b097c0006cc5a365400293a6237128cc1d251002af,
0x9a7f05e81d94fc449d52a00054596658008e417b626d0022a7661e0ff2d9a8002b71b01807b05d9,
0x9068e12a740014093d66b7d4444800661555c92e3d800011fd79ac2b24b942deeaaeaf3db11120a8,
0x2b0a7a3a82001f37df139ec009f225afdf386ac49e80068d785d1339e000b03270ba7700245a4a97,
0x7ec9197c91002478edbd16f4f6c042b368d001e77af33b9831a390aa1c00e05c9735fc64e82a1000,
0x5a933acc002e4b25fea0001fd9b804a700007016bc299001194628e46400e063b7aeeba500016d0f,
0xa604aaf00077a7b9ec00ace5316ec4a421bad80001442c636409426a2805001205cde19eeb500262,
0xb780077df8c4edb0021b16ec4b50002e5e3a80c55fee8a2e31b24004a3844a00016ec46e21b8ec74,
0xb3652001776719b91a528b6aa8b4005d2db1d29812adf001023f6813f4001d29012832a4713259de,
0x655ebedaf154e33bcc0097a529480020a1e5a6c33d69190a8e12af20025c5faed001695dcea3e8de,
0x7cdbf18a88ee70cbe80027c9ac589a000b01577575aef9a615be00016ed4b7ef50005baf2dbbd000,
0x30be96a62a3779df39eb3b6fc6298688c330a0aefa001df7a09abe91ca2025eaafa0028ece79e,
0xbf5df7a09ac4f9e0adf70c6889e9bfcccde9a4588ded07599c1ecde0016a62a37779e7c4f330c6fd,
0x6fdf72271a22400b02c40d28ebf5df26b137582b7de889a5bf846babf8002f9818cafab02c40d28e,
0xc591c06f3927c0037977466febea326065caeb5f020897589fa22116fdf3385df2688900106a2211,
0x27f1e42a8e7defd9dddf26a8775a374619c224000c02927d6a62a37779e7cef1606c9f001df7a09a,
0x37800b02c4c27130d28e7dc31cce371a59c219186cdd69a49f00089896bb9726960632aa299a042f
]

private def ch_2_1 : List Nat := [
0x219bfc431249b7b985f9afdac8c947579a12f8de002bb9726960632aa299a042f0a72ac583e0b6be,
0x37ac0b12fda38342240077de82689f0c0de5a56f970beb0ebb8da21ce35f46048d989f0027b37a1e,
0xb303aa043816000829b6e109f000f315a91e8b32225625cdf52faa37661e0232d224002249f629de,
0xe89f31228e11691cdc558ddd45a85b160008789fc3b10c4b0908e033528e7cdc0745f81632411691,
0xc5b378dd6a6717c16d186c9c075b8435102a0710a660aaa0d4001625cdde79df52faa360458af6c1,
0x49b7b49dac2e4c1600de002bdb07a21228e0f045a20d43845b7038449b7b7e5276b0d4001de79e7b,
0x350de701f8c28f362a7be1f8649b7b986bb87bb8afdf934e326b15e51cbe684580005bb6cf300384,
0xa514734c005d9724c8890004c795fcacb818e23babe47de379bceb87b2e6baef12fe3357cbc22458,
0xe1b0c49b7b7e462185ac9288934da341ac83526182b1034c008ca3a57aeb2f9060032faaa2835000,
0xa07160a43aa4732c1e3be1d74a60b4e19f89870a428008789f6febfc426135000eb5c0b538786e62,
0x5a8d38df3b4700068d78bd5068ea3785f3bccf36188d30c30cce03690f67470003527c9a6a8a641b,
0x9d63a026eb02400a50bcae0005a959b5287002375f1b20038473f86e1d800011c8ee94bccbfbd15f,
0x86eb877a7bcd4d334c00e1126ded276b1a9306fa002f5629de79e7b47180470008ee3a68ebb001a3,
0x15b60fae8eaaf318d3002bbabeebbc6338c9b2be9c0a1e17cc4d34700702409002f32fef457d8a,
0x34e3ba52af2f8c6ac7aea5845e891c7038484926dee0db3d2715da934c00af21bb137211030cc91c,
0x54e5156e98e9577235e785c4aa3abc46331dc845113a2024008ce326c95f54d813325c79d69ec118,
0x8dcb7b0ebc9719134c00ba2f12ce3b57d539448d79ec323400024ba795c434ee8bc4b38ee3a9355f,
0x779e79ef3b60237a5a9a117a23527c9726998581aa310336991c2d660c00b0d919711c0025156de7,
0xba795c42363357d532e0d38eeaf3198370384eb612a229ac3107edf9eee08d002bc86f0c8491c,
0x6e88044d3000461168e1140049cc656da38df3bce86684bada2af0190640023ba50bfabef1378c6,
0x8df3b3255e9667cafe1ee8b37114d3000647028785e37cc733cef3a117a23510a9f0079a661aa318,
0x713a5190008cee8bc4b18eef57038482e61c40b1001de79e7b60126decd38cef0ba2f18eda35e0cb,
0xc9c64003818e378de5ebb9809234d3b0d8a2c4648eef331af47000900178bd6377038449b7b191e8,
0x40dd323000bb7752c40098b4f210777588d00169b0d8a9726916ed4b116fb795f465df75b13229f7,
0x3f46457e362ffb6cceef8ea5931a9c92464002a0625a1308c6002c3ac5b38eb33bc73605681b448c,
0x230005a58a16ed4af6c48f2de77edb613137dc2b0ca88a3b510c5182c46226dbfc5a252325c9a5d6,
0xa1d5f2ffb6426ef04cc9966cec0e99d2c08a18249fc8ca81ac685a83209b001fd9b94aa728fa6e41,
0x4c89b002edd597032511a0703a64d30005bb5184b1313b7aed74c2b0ca88a3adb14351c58fd40a81,
0x21104c2b130c33234e1b41e88b4423a3a99aa23a5df038d8abcd6325788cb25ac684757551658568,
0x2345bb52c4bb42b0ca88d446226c006fc9b26c00899ad180d3002048789b9896ad3db0d561728dd6,
0x5c4300c8009f2b18e8d40005b612c4c27136d82b0ca889f2b1d464618b750c8009726926e61c2b10,
0x612c4c4c2bc58fd265d30c800b521bb134f6c030cc9713521e408000cb4f6c1702feeb3520a87b09,
0x40a04264005c05bb12de19000191de79e7b34e0426d020c9bf87a7cac4d4baef12fd065c15f2ec5b,
0x910b99755d1e000809b0cecd48e813249d1d7d26dec6283408a1861b4065bc23215d7d26c0079e7b,
0xc17115c0018413636d0309a12e55d15cb2ba057001f785b7dc2b351e06104f72636d0110c27c9a1,
0xbac78000928460d15eafbaef12f9f96858951cbd798c076a80874570023a1e057cd617a6918dc844,
0xc408d2340021a1ec41d198499000995a5914723664c45e889b1e09274526def7c15c57002b1353af,
0x2af3bcea3257981230b3b26ef685472f5af0c80021ebecf008c682c0ce7fb44423fee026c009870a,
0xb1262c321215e5c9a591779e79ee028134f6c2910c0452648d74c8441f0a08e8e26ea88e977c0e36,
0x2f2c40c2046c30c7cf328488821a1ec39d11a25eb368d9f43815c007aee60c8ba79539192d486cb8,
0xc261f6d8d4809e53cd95190009721554aef2fd9715c5b612dbaf7094e6026d88815c005c34f89a1b,
0x9e857002046c09b2223a87a7aafecb7cec486d70dd4ba123742c80080b327e030c4c9b0005b612bd,
0x378de43258973779e715c6498b4f45cb24e6266b55aaf6917e356e8b377cc4ac283ca20b103c6d,
0xafe1e2c8004e62656a08a45f85b1ad34ebd12b0ae8b375cdf3d9c3ca22376211703dcddd46d9e864,
0x9bc4df8711b015e9826c007ccb2d3db00c09b5c4d48789b00247711e55a9a390e8e12b4c8e8d4,
0x8dc3d0016a2ca371d3b52ec002e8b35c2e0ed43d8dc0eb5c3d00374dbc482c8008109b209cb8789b,
0x6ac5d27c008789fc270ec41f3e1ebf2d23a919f57b06c75901a04fc0e1522faef2ecba0f570a5bb5,
0x49b7b27d6a2ee178dcefcef36ed698066885c3bb184e95124a7d03d000ba5c3b58de3673818506d7,
0x711e57e1ec5ab13b9a3790e8e7cc46ce04a67c30cc83d0003da8cd4919f57b06c6e2c47cf87600b4,
0xb9bb51d048d937445d04001e57b16ab9a178dc45cc502001c4795f87b16ac2ae690e8e08cbb0003d,
0xb07a27cc3ca2387600b449b7b2ed02410ba5c21b33237a5845b986c27e7ab203d0016a85e37cc445,
0xf45b612bdb130987db69f082ac63a6e1e53cef5bce4715c3d002621909be063802778de5730f6bd,
0xa603d0020480b4f6c09b2088f8789b000d487a295c4860c30926c008b2bc9f082ac6028e86400058,
0xd6b3f86c741282711a91b983b03ace190000f5ff131397106426f8192e7c9ea29b221b7a4748ec4a,
0x8a48f5d61e896c182ba201f0ec431226e2e85c64d68177a46400290a5a1b11743b980f26c008ba17,
0xaf6c182ba216df301f10c496a2ec0fb98231168ea4643734a52c17341000db34386cbb001ff13139,
0x26e1b03e17b235ab9a42a38230f4004122681a3c34ebd7357316d1756a91d9c4a4100023dc687a25,
0x5e064001de0f5e7e078320864161042e9e54e5c423dc67361e896bdb060ae885b7cc07c43125c0bb,
0x120f5003812089b7fe534e69623e2123c0016064a384aa44f55685b87ebd26c00909cd91dc490de5,
0x1313971290a4e96a6ab6b521bb1257116422ea621e3a24d629884f512844d987800352d7c30d9b63,
0x7869ea86a4970583d45bb52bd87c090c9e5bd64715c32001c41d03212a980c8003e5913d4007fe53,
0xbb1a418005c356410889a5d6aa08a6681c4100087886c95bfc388a985c3759040024715c5700162,
0xc4e3a020077cc30cf10486f0c84906878996fd9f8555297868116cdbb04226400221eb9a6e6aa045,
0x8e1554aec97842b342300099a604a6c074b5099001e5bd5745e1a36c34fd56917e217d327545f0a,
0x81099711e55d17868df885e43a3b0ac4c4a346917cf4c9d73d8e80801d8bcf106878866ff1298468,
0x5d17868e068f2bdb04f37e21788a91d3cd3e89f301f56c2b31129170f09ca200f1b7166baa308c00,
0xb12627cc6ce1d802d126dec9f5aa178dfb5cd9701d0302fcd1d9099000d30246d0005708d39899e5,
0x1d107000290eb3241800409f8e8b24879040023a7d4997b09900088a8df5265e57b1953cc00af1b8,
0x20c0eb41160023b93468a62dccec4a8cc74ba0c44280041a810e2d28cef11b1d620ed0b340e12bb5,
0x82b09c3b1016df370e62e1cb42650442907e883ca2116b9ae880c458cedacde37264001b00f75b3b,
0x7e102ccf3812ba27cc3067f3208c001b57385552bbc994e626795adaf595e885b4086d000f371a5e,
0x285d6ce51726400711c7e45b11b400a7aa1a925c160238e06d91dc4796065e174026f585e3790e8e,
0x1b76c5e2a7df0e45fbaaeafafac00fa88ce966c2c482203fa19f3434269fd800820a1a30eb41c3,
0xb58c70026c48dd64080099cbac6c07af8e6c366454a598cae939800972152fd52baa5e8cc16b58f3,
0x97ad0ba60e8cc16b58e60019559a5131e3b7b6c47cf87600b439a9f1c0f3b9d0254a5997ae98cc16,
0x8d9ab524f3002a38726a6504e7824c969409d29d41c008cc16b59040031bb9cb640874a41521e659,
0xc38d2b40f383a902da121fb0c3cc00702bc3cd6a8dfb5ee97050144658f3002513cd7033237175ce,
0x23b93698ed44a1d13200180e11f3b11c07b5c62210a00126dece697152979078ea468c9d6bc1c3,
0x2fd5d739412e5af39800a8e0a8470eca9c37591720f3912b3275e810bd5d00074a4170128bf1e94a,
0x8caf1ba89f5296aed63727c00070e63ce5c8555297904bc132ba9e9b11f3528b6ed4c4c3237a4d6a,
0x1d2905c04a4847accb2a3a45f000b6c305fbc5f96519b5005d6b0cc17c00ed5161771c66c5f17c00,
0xccb3b758e99b30d54a598caf1ba419a201203f18048009721554a5e27ea382b0e70dd620ed08345f,
0x8ec684ca98b6441a18ab9923354adc97812001e9b11f317f1bec80601ec11d2905c1d912a379187a,
0x8d45f000888ee4d82a51a633b128c91d0b61ca88c6c111865cc45a62e5946b1401040039a9fa8812,
0xbaa3205aa2ca0841c8002dbb2c305f7e6f11b3b5a8a371c16a1b000651e096940011aca764533176,
0x8ca37bc7b5048001d2905c04a8dc8a1cd091eb32446810c3381cae7c34241e6ce1c8009721552952,
0xa8c7ea89528c83c0aef1c3c5c10400702bc31c12105e9b11f31c8b617c6ca7f1b87070972a35a952,
0xb3e0ea4e3b105953305d179ab048001d2908de0eceee1eee8a97a645486c000b684a88a2bb8c3264,
0x935e7a4e982dd6512abc97074169860dcb61040058973441e79390a49b7b049271b212a2a6454a5e,
0x791efa7e4ecd1e77e965600625aec590a3adc956112c18c83fa1af01945a00012791efa7eaf93a3b,
0x2e4048724a9f1a98c8650023b93693a60b712a8eaf21786ec4cd70c3105a589737ce3a326c816800,
0x96d96a3052168009eaa382bb8c26127cdc0b221b1c8006caa3ee21c7e46c003b5ceef1e82333065b,
0x2d85aabdef589734410a79f1b49b7b17dee19637a6a961b2f11ca468d99c525dc6acc38d4a6011da,
0x4410a655e749a513324e8ee3717ea31ca0a018b8a7f0989df3194008d97cbc5ce525ab6a8c317c00,
0xa23bb5024a651ee1be541cc009eac81b00016865791efa7eaf9387eb123b935e718d8618c0058973,
0xa20191cc001cea21e5947825a50004a764491473001ee315f1a2019bc633306325e9a9500790001b,
0xa903dbc4588cd59199c08f222cdc73001c41d04aa47320dac47cd8049b7b1b073a7aa1a903d7d471,
0x6a9e096804912451c40092949651e0968041e400a7aa1a903d7d471a20191c4001cde27c1eca7aa1,
0xcdc79000127c1b11cc001313971012048001cd957c1c41d04aa47320dac47cd801b126918711e5dc,
0x1e4001c473a7aa1a90231625c548794e474a41c0e120e97ae11c4007c1957b2f18cd59199c08f222,
0x71ed4ccbc5958cc791cde213139710631c400a7aa1a92eb162261e5c008c3d1e400eb4de540bf,
0x19866000230f4ab0023c88b37298001cc7927df06c47900139a60741289f000ccac9b1899c418c79,
0xceb3b1c63b2223a54079a7aa1a90582ac66899c0e1212a23b80f007b05d91980027df0654a67b1c0,
0x7b05c002267038484a884983ce88712e3b8c32a30ac5f7d70a1705c0016a6720b8db12764071c400,
0x49b7b1a2d049e0d175ab17c00a7aa1a90ab1605cabe4e8ede55e05c001508ec5c566908cdf0bc595,
0x63c9917c005b391e485f6b6bdb05f30fc3ea1a88602111a20a67b11178269fed00805f001c042a23,
0x1945a168008ee4d2223a5415baade217c5f0005f8987eb110a7ce0a89c6cc4406c6fb8970da65dc0,
0xb60ac5b8474dc317c0042a0ac27117ce2701bb8369c01b491266c717c0017eaf541f01ce474e690,
0xc45aa7ccd07825a89dd4b404e8505da54650005f3e051afac1c6c2e87acb9719743453c95f3b1309,
0x70c5e0006882b09c45f389c06ee0258468e6785eb40209fc4709a8609400429c049b7b1a20a49f09,
0xe446509580e11f3af6c0b121e0b8340b61ac519e85b5d2605eb2f752a8250025c9a9970190dc59d3,
0x5897379c668dc126ddb1094120004c4e5c4a401218c120029f1684c789f0aaeaf8ec888e95b17d6c,
0xf04511a8e1698a77de8c5b378dc69565783f412001de34c5a001625cdde79c66172370940078510,
0xb0e5c0c8f55bdbd87ec1e88083cb2b094008e012a7aa1a9058095eb026e64e6267963c81ac1e8807,
0x385598f2065e2bdb045be8807d003c11446a2291a3831c58564630a3f6eb695d68ea169a6b10c800,
0x6f59315c45e8846794e1bd446001c427e98b504a1128e12446000326f4575e2937943200139899e5,
0xc283ca21a4c5849158b1bbeeb3ca3a6fe163525c2325931832002785d23a272f17581540ed112400,
0xc8494e5bd11857a4c25000e177c49000321193989a22a45e5cc44aa3a3c29a06b0431d4518e8807,
0x116e603f1082dcf82862a8eed91b75dd0480c8007aee6095de79cab6f539169e5818250016909636,
0x971bf548832865eb40460019c5e16c0ca36a8c46bb611895bf0c8009eabf81e9112af811800cdf3b,
0x795f38f206656c1e889c01c3ca23160ca2229a9112b5111a46759c3dd4fa189bf09400a8dae118b0,
0x650c38619b884460024673ab787046001ad87e080c800a7aa1a9058095625cdde79cab6f53989a05,
0x91e08e42ab55f913b63f9f67f8d2990a20f88dcf49846cdf3b88811d5f112220a1180011aa3afe1c,
0x15a91128b0dd456002228505600337ceb3b5684504791c460b73c6282aa391b067584870f7512400,
0x6fc57002a315a5c70d5265dd645f4fe459273d26dee0a8465e20f11b420d1759d66cd8158009eabf,
0x1184915a368ea46abdd670d01a04fc56057adc48d441118b11c2dbf7ecfaa45cf56a0b1180084625,
0x17311b816f1c916e0856a91734b011800de37979c12095b7789b1a7c9e8a83f0fa86a2006c5b1b,
0x8b5ac1580091dc4795f8bd56312400de379094250013989832af6c17cc467869ea86a4169e581846,
0xe2ceb3013abccdbf016168003be46a46a8a082e9485678cb9a817fbbcbf57daf93e8bcc0e416800,
0x5f85a001e57e1749897e16ec0b10502b28e0ae88d47165345a5dc7b1928446682a46a8b983aa0418,
0x15e140aca0b0c5345678cb9a817fbbcbf605af93e8b9c62f15800334eab345c000601687427cac,
0x1228e3c8f02947b57a59336ecb304317800348b0a447a158cd172c1b42cd02048a1a8e0927f2885d,
0x462a8b981817c401800db42ce02c1ebec40002afbf01618000a06d110040000cd3aacc17c00b07a2,
0x128271705d003645a85d5de781784029c56a3a59334ea12aefb34bc09f0c15800a459312a8e1ec64,
0x51d721a4002e5416bc660001c05afb194005dc40a08400005da385f5dc4029c60000d22c05c17c00,
0x798400014793d7f96e44ac1e68bf651cc00aaa201b459842c25ba5b1c400741be8a06d001c87614e,
0x2400348b0b346000060579812b28e2ceef102462c291a60a75346666c691c6411cdaf96cbd91371,
0x1dc5ab521bb1262235f8158ba2e30c103a23c8a557a59336ec28a3eaa32a0b8605dcf017acc35c7b,
0x6dde2a7d6663e2ac1845100007867ba7aa1a90096f7870f65c9a425e0dbc5d4b498710c2a0a125cd,
0x8c00785b71013915b78de5e704a0416800e05cd1580071040a86a4797a25a84590e8ec184810000,
0x9f634afe1488643da05a001bd8104000381de379048120005b16a9e0f4581180910056de37979c23,
0x91d36787685aced006e17800af6c17cc404e4466dde26c69faba003e22a91caa8e88801957c6e3f,
0x7cec07ec5e0031b01a277cec0c502e180009eabfb2df33e03f2a8eda1b09cf828828a483f3d33897,
0x469949a1ccedce182c78d06600139119b7789b1a7eae802478e88855e1e8fe7d9fcff18234afc5e,
0x901c165a1c42eab7547c1a40091dc46dde26c69f55f917eebeb023f9f5663770b0fa887cd1faadd1,
0x3f261a4009721554ae59981675b5521c6e001f316c866fdb0d3f0ec4526dec30cca3a5c627971c3,
0x29f1a6c0b13091f82da220a219b682d6cd5a1a839b0d3c21b401f9f46edd4340daabcca990463a,
0xc261b829b60856c1d20eb4034aac1f9f6e59986e0332303000afdf3b130986db682d701d0ba2c871,
0x8e87197215031520300016d84c25b61b8006c34fa600c7cc866ff0e97868b368d9f43803000b02c4,
0x6c34fcc8301b80087866ab86e6c34f0331b1a63a80b326c430b01fb030006e860a7c69000696de02,
0x95e1441625cde71685e6f40c222af802026ddb1a7f917eebeb003ea230b0446e91f4c129c516800,
0x1cea97acd09cd2c4871001b7789b1a7d57599fbaf83fa1a3f9f51faae6405865b96591b800de379,
0x161e50256a68e43a384a1c67508c23002c07eeb26c6a1127131cc001baa1a91e59716a9d55290e8e,
0x785e255e3f9f6341b9c97cec0c502e08c00e45fb1bac0601f31b8006f5cb1cdf316d801ba9ea86a4,
0x91239920730025b9625a54479001fe781aa1d8007f4731cc0091004954730008208c467f1e5a7ea1,
0xfa887cd1faac1115f6cd434325073001bd724467cebd8021e1cc79b9416aaf4a2a873000731d804,
0x3e0aaaaf6ca641103f261f000b02c77cc7a0024616b837364755c238fe7d8d073e45fbafac059b0b,
0x7ee25884831e95897acd288399f48c0024755e3f9f6349e87a7edbd725f3af6c4c261e0b68882acb,
0x65dfb47dbdcf45eaf6c125df33e2bf85073002aed3c46e45bd23400e0c7cab856119bd72dc66d6c1,
0x7061c73cce34311230001685eaf4b07cebf17800a4473a8c8c169e745c8d91d578fe7d9fe3448c7a,
0x1788c7cebdb1309878440b68882acbce4aaaac11a672603c0f002bf89e1eb07373e0aaaad6ca6618,
0x119bde45fbb01b07cde76f0562c05e002471f24355f78de5e78fe7d9fe3412e861e828091fbb41bd,
0x549584207c003917eebeb01665b30b0fa887cd1faacf8adc1115f50715e71007a002a303c0f002ae,
0x209f3af6c0b13098682d82b8474c7cc585167a16d774022f02b381806a99bfeab47c0f0003a3f2ce,
0x12441b7589b1a7c7312a8e17a4790d578fe7d9fcff8d04ba18280900f9187a6f4468023ae0dc9,
0x1eaababd8f0999759b1148cce73dc0828aab06ad3be3aafc7a001ef541c91e8002a826b071121873,
0x5487a0004a12e8ea1a430a024b407ae45fbaf9665b30b0fa8847eab3e0117bd5072cb03eb5012c00,
0xc1643a3834eaa88d101906400e05c91f000e45fbaf966c2c3f0e68647eab0a1ef7c2cde0d804d0dc,
0xabd8f4563a65d666f6bf48c52430cba1b922a873afac10a026bfea70b8a43aecdc44ce73d34e5794,
0x75b75b209e1f9bd702ba8e38436a0ac4473001522804b002475d1578fe7d9fe3412c7a1f1e77beab,
0x28ece4a73255823400899ad230006f5c08e38449b7b1d9276aa5a012448e48b0003e120a93de88,
0x430cbafc8d120a93dc73dd5748edbdaba261cc00afac13be1ea448b232ba639239fd1423434e8c8d,
0xafac17ec8c5d1fc8ec8d000482a4f775b752785158c9aaf45b234001f378de5e77beababe3a12e5c,
0xd063001b0d3d8e681d6c390c085523a8fe9f6cd6082100238104638ec9f104005d34b8ec940008d,
0x6c34fa45bf49b7b1ddd643152630fe4d27d10acd19d98969e091097000771f7111dc0016ed4b1074,
0x80eee03b6bcd617038000d0acb209a0025c9930d26400de3797beaf251fb21c4c10463619de79c21,
0x270007f5e0e61615913b27000910048e41a0001e0401ab38100036bcfe170740005c1ec583c07718,
0x2440124595a9d2940096e5a975512800027059798c2b741ab4e3596e1d9c49c0009c06a5b96964,
0x532a9a0daa958ab001fd781aa5e94493ea57d22f29800b400bbc09cdeb7b280a57f6b9721d88a09c,
0x26a8e1d0a7396c456050c6f0c14a86074102700ea04a62965b96964546652af7bb637a3081000209,
0x9f65905ae52700003410128efa39564d0ea4527f83c47a181000291a605c549565ed0c48e46a9c99,
0x3be4617e91d32a65ed1de8cbf1d0a62965b9687959151ba8c0deb7b8254caa5aa93c1000156ad114,
0x59151ba816b44180eeeec6203b40a0def7a30631c8aa58743b0006359963d3d0d042af7a6c40709c,
0x20e9129aa629d0c48c992f81da9c3b0ec007f4761d8009100491673a6e19842246f8a60025b96879,
0x4d0ea4527f11e0fa181000291170a65ee5b969645449c6a94c491d02700093e2ba949c0009c3be46,
0x9fc5b452c655a460ec0077a1e63b11041fb58f4b16ed4b101cc502d0d288a3b511d83b04c9c3bd56,
0x1d02e7eddf26574c52c691c52a18562027f2c23e558ab00097e05bc1592b5d6ae1f4105958647899,
0x916568e673a6dca890b20025b96964544f63b92da31aa958b100162e996561a9f4a5bc1f05bb52c0,
0x8906d8420cb3c6d002d01ec1da9a3e9fc4783e860740014a5c074b1010b2a4a768d60cdeb7b07400,
0x83c282cc001ec6dabeb49665c65ea62fe3e9f6ea058b20025b968b1658521ec00010b2a4a769069b,
0x17800898322c800878ef5cd99ad5567929f91c7c4d0ea230564acb22ce7fb9d14aac1c2300011e86,
0x11e86990b700012655bd715cbde37979c5e710667edb7afa9f222afc2c3ea201117800179b01d2d4,
0x7beafce73a8e868326bfb40a1a228a0fabe9902e0b72a2f000549563bc5e481bc7beaf32e3ab9ebf,
0x72ababd148edcd6f5e716db0314006f1d479defabc5b8ef4f30400b03140b8be000ef6f378de5e7,
0xe048c1ec00de1e77beaf8e73aa4a35318005cc5e3bc5e001e448134a7cbc666472f8c13a8b39fee7,
0x2f23a4d2bf548b79707b0019955a478ecc54d0c1b01b025d840fc6d2c48c000ef665563147b010c6,
0xb02c41d02e0b6887ec995d2bf91e3bd44625af669088c001de179e44829f1edbc751e77beababc8c,
0x230976663a3e8fba1ac59907b002478edbd16ed4b02c4d442e25c2da2062264a9d9897001d416ed4,
0x9ac8c0023a32ea98e64a555bd8c65816ee9b1a5c2300012844a387b58ba6595862ae9f7beababd29,
0x1f05bb002e266adb1a4655a3e9fcaf2028625c00de379499efabc1a969aa6162b2319966256a9670,
0x61a9f4a4976f1d47bc8caac5bb52c0b10630d28e0b82da21fb264575d2bf5ae4790b7515c002488c,
0x1df0bd3dfb934770010c6315228400b02c4395fb1d0970005bb52c0b13510b6882848c00162e9965,
0x1666a91f434777590c2855212d96665984d0fe9f44151067810bea34af0025a78004318ab0007d,
0x25c3425c002c468285d621ebec2c3fa18269fd82a34b1001566613419e8db367d3f839af9d621cb1,
0x5e56c2c40049b7b2bd392cac17ec4b0fe86c2cdc2bc002bde27104197c778134f6c0b12bc00b02c4,
0x2da1b09a7fa4f1b60842a36e03fe812de3a558f619e391d689749fd08400a9ac8970b70013989a08,
0x2ac972bdbf602382c60487821711e25998f08400d3c210c087436becf30b599700fc9d3de8685de2,
0x919e216a911285e030001980cd3d1703000878efa46a316a4619c00791207be9fa86ababf3a7850f,
0xdd4210037b1ec8ca44a6b40a0168000482522202e45b1084000841211809096045cc6703088a8e02,
0x7902100021791207be9fa86ababf3a2f82da209718c347887612d742525c91e3bd4413169bf2a4f7,
0x17800af7136d44916800786a1790460240900378de5e70318416ed4af6c0b13090c9b6085e1026a1,
0x124491546730940008c06a5b1c5969a26da248c001ea7b9c1230009825b65871001b587a4771071,
0x1245628883b344900247710498ff4c7970a56e43a38d121427cf5172337adec71251fd7f9d812400,
0x1e3781c116800a7aa1a903d9721554aef15691169f316d809785eb0440e88070f045a2316bb2e6,
0xa7e2a0187197acd288399f45e000722ef674b071001b701e98c6c5a2965b2825ab359628a7f48c5e,
0x9f471001b53be1ea464771023a8e4608c00789b7a7c0f8ab1b0188c0005645e4620ea3896215605e,
0x20e91a62a317a25885581c40716b1b2940896e5a7044fa32d37425617800a7e2a0187197acd28839,
0xaba0019c88198230038372c23af6c17cc5be1d802d05ea7aa1a9058124230008c131c4158b045e46,
0xaba007969fa86477888c03cbe7cc49e0c7c2386e2080f000888e860124006f423de37979c2109604,
0x25a7806d178007059636c490002395ea38789511800a609f3be1bb11bc7cc230001208d39119fc,
0xb866abeea05a81b44290b33c1980005e81056e5179c16584942e5bdec6dde9fd2a1d58e63d55466,
0xcaa5055c67969e09304e50274a7467001c16584942f7bde9b47bad519c0095d5c1cb2a54a5e70e15,
0x6584942e5bdef7a2a2395564f8f5d07552419800969e09304e44a74a746e002afba816a0429cf02e,
0x3f23db35d520c490004a2c055a387486c66a4e2e85d58d6a59979c39906705e8105439b96d21b9c1,
0xa46988855c56049969e029449001c16584942e5bdeca5de9fd7baababca88e4269fc17a055510c20,
0x2e44f65a5c51570b8e1b5056a8ba17d68490025a9304e5029d9d04e0029fc462a0f83fa1806c6c66,
0x13c5ae884e705962e4490029fc462a0fc39a1a8119c1713c0082a25c38497080716b1be8808139c1,
0xf615bbd481569811800126a320a57a609fa4cfa1561b85e535625097a5955edcb48b634b1bc3a5c,
0x8b03d70a15bbd4852a938df37ecc45b984900381e0dbd11abdb04407cc5b5d5bce1cb41269ea86a4,
0x1bd702384a0450003db521797215989b0bbe4b8dcc402b31b9b2d1140a00040e8a3892d28a8dc0,
0xb4a99a7f0c8cc61bc6f0698ca2e5a22243a0029ea86a41243d856ef5229827e93128ef1100ace40a,
0x85526ded529783a8ed4841a81ba8388ced20e800a609fa4e51128440ea8186e308dd63ce438eccb6,
0x8a486afdb06ff09c3a5ca606854a5eb368d9f4380e0008e24e92d28af2a387a2921abf6ff09c3a5c,
0x7e5c112400c6c60a7c070e8000e31b0ea0292ea31a61e0e0002223a878690e8000e9b92223a87a2c,
0x69b112e45ae89c11380a0023b521e91b25c85552baa5e1269f41d042047012400168ad01fa2c304e,
0xe2bdb04407cc5b8e24e92d28e1ea3e1926dee0a0e84927e939461b8c23758c6ccecb69730c18411,
0x12c1997073afc5b2a50f599d643438001399384003c00589737780f7fc4c4e5c411b78de5e71140a,
0x1f1cd6005b2c1172a483a4563cf4a77ed58c2ccf3b2cd0e800de37979defaaeafcea3a2840f7fde2,
0x42dd512400522ea1b6397f5555ca3d42dd5124002c1172a483a473d29d583b134b3446001ff78819,
0x1ba7f4bd965aa5b85f3c0a68105449deb7b36d72584e74c1c8124002a049a6055baa39555728f52e,
0x16cb4119cd0aa8e1d21b12657a4e53560ec4d250b4838002c82de5c8560a54b2ac44ec4d02eb48b3,
0x2f42ecf02939e81056ea0e8a88e449001bb721240e8000e381e0dbc3dc9d0e84c4e5c4101756f787,
0x8487e7005b1240f101efe0449001e76f1753dcec4d2d21ba504fd2f3dac82dd6a9720a85d96caa5b,
0x12827b3427002c82de5c8560a65b2a96cbd0b8a88e6ea05681b44290b33c0a4007fc4c4e5c40a874,
0x3b134b486e3d827a38742ce7f1fa3eb20b70a65c82b7a0e996c477b96cdb585f284c049ce450a400,
0x47512ce7f2ec7e8fa15ca8e9cf02cb4415ba86d17a5b6584e0004c4e5c4087816f1757352b100f7,
0x374bf91f0b1384f8edf0abc2900040ab8b113c0079f81e0dbc736aee18f73b0a9aacb14d0dc09e8e,
0xe156124291f37879def2aeaf03cf678a391d80496e8ba968c8900f0038716c297887658d66665fb,
0x45473124004e4296f5efe0429001bd2caae7f0aa0e0004e64e6f429002bdb062a0f83fa228601b16,
0x38179def9384e000494e4296f5e7e0429001ff7887c7beababc496f4b2aba4706599124008ed99
]

private def ch_2_2 : List Nat := [
0xa2acf37c249fe8d180004d1829f67f6fcfe11d22a1a1e639d5090281d6cec0418168002d6d25504f,
0x181662db0c8484f4d1829fdbf11d54b80470016d13f2a13c0051596caa5b32a32012f07f45a13e12,
0xd5430a613859d2f080335723aca833000f68e4470cc000babec2f3c0fa88368339fc43082d208000,
0x18000585647ba5b2944f002d418c74cf4ac29d5811c00de1ef2ac21aaf3a0aa8e1d07eb52c4d3db0,
0x370809fd72c440d166d3182ab87513a14590025a780a51840013cc27985955572b4c6f876899fa3d,
0x2a47dafb4bc44870345c549565ea5c4311e9fe4644ddb26b651d137164002965b6596454452a18c2,
0x9721554aa68fa7db941619800aaca9afb4b25df2585642425bab060000597f5e65856413eab96d0b,
0x54452a18dc2027fc46099c6858f459001fd762281801c19ab996d96546a514a862027fbda3d18000,
0x19cc2585647ba5b1b4590003a1806d96d64544eea31ca93c670029118459de83adec602965b65964,
0x14a863dcd9afaa7c4487036d9b400e3540e00059128efa395655134b48b39fc5e4523eaacf6a9852,
0x79120a852b5d40f878a316423a609f5599912a8e1fad4551342d8b39ff0c4523eaaf64a98b71990c,
0x1a400ae6ac4a86c001fd7c9851a400b156b90867001ca76124178003d8c26156450c59001de0240a,
0xeb7b502281b25b544691a400afac03dca919cd71b8004a4809ff870e8f18a074a947eb123d1a685,
0x96d43615e630a766621d2c2971c000591517986c84e1da31be8f610b886f002a5a163d1b000de85e,
0x1b9fa5d7872027f3c68e1d0671fad4b1225140f72bac1c30691c25a781400129d8e641a48710006f,
0x1c4000387158969786a11ca9112a8e1d064b50f94700e000a746e8e1c800792a1785654ae5c14a86,
0x3c68e1d0672da253dec1c32b41a4b0a46981846f13e5b798a51a400589693d4f97869ea865c4709b,
0x1814f8a0a55565b1b00e0004f1bde696ca513c001c5e4a85e15952b61a5c14a861b9fa5d7872027f,
0x7a6c416c69778097cc0a5d5e4a840f87866ad0b091823a4732b22a6184502b05248e7fc304f1783a,
0x9fd1455a3ab15211d07eb52c4618b6c321213ebf7452913c002a452b047013c00e05cb735bd03aaf,
0x1ff4e474a613d184001313971041d2dd66f4871800055859164004a526afd858e8c26605e0011e,
0x5c04f0004f788763581a16de896c7922d64544b2302aeb96478fd5713c0013139710601044f6f44f,
0x185211840024a25a58e01a400de5efaaeaf1663ab14f73eabeb06917eac613dff51539a60454f45b,
0xb149e91974736471b000e445bb01747ea47b19cd9186c0004c4e5c40380e001ff4e469ab4b091ac5,
0xa46c55ac4aa3a42d436606e88112bd04430c2f457e81b00061039e23586c1f1bd4a5faafb843ddd3,
0x5d46e000d677f1b2f80616e2a1f1bd4a5faaf8b2e11fc74c9e1b0009704fe07831b059abeb424a25,
0x28ac5b1ae03dec116d2f5ab6485c440c291d728211000615615913a1cc003a0e3cf0700002e7e899,
0xaaeaf18d701841b179bf17800ce90f4e16bb163618400e05bc5d5bd1486918686ab5562027f8f914,
0x1d400de1ef116ababc5b120269fd701841b308595ca3ab286f50d0b36dd206c007e844de3797bc45,
0x3701be05756f62916ead5c07535c674e16ad92170c33c06c0012026a3a7f19d144e1565a89885f3c,
0x9fdd34504249868ded7ab365d608a5774420038103b6a1e4007fd45131c417abeb030b0f83fa2286,
0x7e2dac4c3212109561675521dd638a7f450420023ab16bf13cf73eac1a473a24755d3c6021d1e,
0xb1636104007e84210800969e050004a76399d276a4a208d593204001cc42108005c074a409f40060,
0x10800792a1785656190c970b61e70cde3797beababe12105c020442afb0b0fe86371d113cf7ce96b,
0xb9c4307a81b80ff10400385e4a85e1358420004c4e5c4180427929f1f8411040058812785bd09471,
0xa7c7e029656190c2db0c0df1584a96a696a61c2eaf9c0c2c3fa18dc745d329c8a159efaaeaf09a7f,
0x1080016ebcb52c0b107427dfa18eab12960a47877bc1c72d2b46842000421313971041a9060787a6,
0x7beafe133adee3b4992755d996aa3332e5abc00430e39a484f0004c4e5c4109bd1ff81a4defabe3b,
0xb53510125b968f68e4c8a2c04000048e676a4a3590593a6e20842196f804001bd703818e1e8de379,
0x16f91af6c0b10be5d1fa0b68897247b1804e0575ab87ba445701000de1efaaeaf0d28e8ee3aab956,
0x279d315800602bfdec683dcfab06913ac1ab34a013c0016f91af5742ca47abb818eeaf7bc340004f,
0x8e8cbbc0566006813ee9b9c4d479d6278ffafa7d0bb96c358283c4d0025c13ec513c004a5faafb84,
0xb9fa91f0d55d998fceb9f67f8e8ff0a02683f11339d3266c5afc500c8008e1e88ec6a55d7466633,
0x2aabeb063a3fdfa3aec5afe01148faa1a910981ac44a033b7b74c380031b018518a8320e2beab9fc,
0xb2a3a55857189bf7eb0bd08269fc9e8f9d60c80019f7515c003dca9dd44f0024755d746663f9f67f,
0xa2247898117376cd474424c0400378de5efaaeaf1343297038ab8b289ac10f83f12288a1a8ed444f,
0x12291da6220c8007929fa85e15950c109e277c76010340cb81e0c7c1b0567eabe971747f30bd083e,
0xa3a5c9a4741916f77e25c4ea87de770e0004e4b2b05e5e880881832192c39716fcacf20c800a384a,
0x160090004101162049697869ea86a4160250c9bd72c5bb52bd0e247712df79404001cd1ca91bc84a,
0x663f9f67fc6cbe01a2a049efaaeaf4558f6f56616c120038172c7c3bc7a04800029e10269ea86a4,
0x601e212d7849b7b6650c6a8cb49ee77011e16dd65990d030006f6ae16c0c0300091dc47897466557,
0x79def2aeababf3a0300f0a421132ae7884b8e23b5d10c6039159877435d6030002f80c8e04e8ee37,
0xaaf3d5581c3a934b9cb30440003e1e28f4f039e258dfbafb0b0f8f72a688aac11198bb03800de379,
0x4d2d0034001f7110841cabc0d171525586e9189a03400b9d1d0a15217021001e27ed63064002a446,
0x46be0bb0d0640da38742d83baac1cb9d1d0a02454ad04d00d0004aa440daaf3d070a7b9d580a024,
0x29c47561e21d8ac2700e000ea4d05d17c74d46b47887604c9c6641d0380003b1b018508aa1e28f4f,
0x7352bab80d16ed4af6c0b10bec261e28c2e0b688038a91f41018de203000aaf3d1980e558833be91,
0x1f1bc6003406563afac0c2cf80fc3ea1a882c56c372ae54a43a39544d027034000480ce05cb1f175,
0xaf8cb8ea3f9f67f290eb0baff3ff96c35d30a02683ccec44100000f1265c0d08d5998f03800e0783,
0x140518a8b287810aba388ee3760199678cb3be913d286b9e6447aba0380091d8f496b266557598aa,
0xd01959b0b14e86370040031b01a2a2c810aba3bac99932e3ab9ebf4089927abe0b8100000ec6c06,
0xe3c35dfb76dff77011de025e44829fa85e1031397880dde37979def12eababf3a4300e6fc1003c49,
0x4e24d52d6acd6170340092e3a55a5054d5f206d418459030001392079c33024000040200e6f9ca79,
0x5165c032c5035faafac01205b1d1664e16a85f34934811cc1b03000afec63debe16c5e599702061b,
0x14a86ab48028e7f0355655114b83644bc0d0015c08c0d003787bc45aaeaf0312003c09024005950c,
0x1d4d719d38d916a0c217cf0090012003c2ae1dbc5d4742d21eb500d54aa655134942d2034005165c,
0xc1bcd91faaf84803800599634f00d00009e07836f40d59545970447ea29afac0c2ead0fe8616d70,
0x39200ab876f1751d0b42d963035524d1544bed203c005940d2d96c27c745c2174f93c4d96b41450,
0xa459686d424bc300830dcaa3a8c8f632ae7bc2e90a024966d0d485a7f5a706a6304000e07836f45b,
0x8a80fde1ef116ababc5b0400d2d89f1d1708ec854f006001655484e4802a79caba3874ceb556c34f,
0x214090021b2d83703c004f17086cb6c542eafb0b0fe8609a7fb9c4332ee05592f024000271b2f806,
0xb52c0a40747e86e6f0e01a6ad2b00c003787bc45aaeaf0300916c63b00090000d0256a03c9f1d23b,
0xfe865acdc5d47038d56cf12f0be81b80390380027e901d17085d3e4d9050d8e9b13150380e0005b,
0x1121bb11fa8a6bec2ead0fe861d4d719d385ab6485c30cf0060000e86cb603f155a82eaf93c4e30b,
0xe6f9ca79e3c35dfb76dff77011ff131397100a7929fa84067796502781e0dbd0300d0394597170,
0x27e9052933bbeeba517796756578c9030005bd694d533a400a0003d5a6c323debb98780240000402,
0xbabe0fc3ea22120373c85c2ca4d6aa6ad12fc310e70ab80223fed7034000c02fa074f05a4e03400,
0x9860ac400f0005bb52c427ede038000350eb5074034009880a79e7b0321b4d6c457a59bbee88cb2a,
0x10ef901c007aee60340e9880a779e79ec0ce1e1b4d55e966e88caa803dbfc861e84840e1a3803000,
0x4000a0ed8840110006f328b95c810001481569803400aa250b4ad63aac1103a201c3cc5815b963e,
0x2e5e350513b9007001f61b65b9a26e698110440051c5472812000107a86b1b65b9b9a6044c251d90,
0x29e2a174eab48b39fe50bdf2a072ababc2eaf81ea04080fa86c5814a345c056e80403a048115c955,
0x70659f62abeef7016cd02c1fd3c050021b4d6c457a5997aef01c0d5deb34ccba2e293a5a9ac30f0,
0x9880a77a7be1dbc5d4b49840fc430a2100727e901d17052933128babbd772165995cd257aa8484f2,
0x18eab6e21712a91259de9ee2c4c709c4dbc5d5770ae881765357aa814065a0716b44170633300c00,
0xdfb76dff77011ff13139710067869ea86a4790099726903381e0c0516ed403abdb02c427e901d2e6,
0x100a729e78f0d77edfc047fd3900c456f781004000040200e6f9ca79e3c35
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1246 75 0x800000000002dd000000000007fe00000000000bec020820a800200800200000008008200019d93800000119800103001121800001801b01b309999088c00502e6400000000000000008200000000000000000000000001011100019010000010000000000010010001000008001000000000100000000049c400881009243883f0000080000000000000000000200000002002a6000020042a200000800002200302000040000000880001a00440804e0580100000000000000100000000000008000000000000000428004820220000028022c80020218040240000000002322224f2610104020dc1eba000208000110001a593000000200153417558000000000110001228c000000000084804230900801181bb0046000000000377677662605d5541dffffff81451405443fbff6bfb8700104365f7ffffbbb888808c124125124944d0051440efd999081191101a7b849269249ea9e68268ac9209fffe7f7fd67f00000000000000000000800000000000000000000000000000004000000100000002000002000012100000016590100100410417510434492080020102416199731511b93a3a3373731107b351b33822906200213bf3017399a2820888bb2a82822a11779931222303301376846033066200174397101e2696e01bba9a69bb3080837ffffff97e7fffffffe90f
      ((0, Nat.shiftLeft 1 133) :: (Nat.shiftLeft 1 132, 0) :: (Nat.shiftLeft 1 136, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x271d0111681f68f04c0da3fc75e7d0400cfc36c27197db400023c7da5ac6de1cfc0084a0969f3e,
0x6198b7c1f356cda2095263c6c368007d9f98f25d1282977b090cafe0667d7541069f0023de154f42,
0xcf1926911e690006218fd0df01b86c62e94549dbd14007e9f57dd43d10006218f2448a1b94cd0c00,
0x8028f15a3f3ac3dc3a8005e89a1811d0a5a681de44740c670012a3c11f44d173800334cdb38ce73b,
0xc25f6c64008b28605f420004a0a23c8b5f6d125a681de434aacfe87ba411d1700cec0055ee5b9f41,
0x7e5f48f04c1223fbfa870662fd15fa7d5fd583420018863df31b9584fa946f611902427a34500319,
0xce346cef429660004e6f9c71ed05e15ea5a7e73800314c38133bb15d1800cee59d0b190c90d681f6,
0x3f8f98bf380021327e2b79666b080acec0095636b573e7a9e5986666be675180a02632b083e8d6b4,
0x95613d200069338ce000882387ab470019e599c1a9f38ced5792d397a9e599a38028096bec20fab4,
0x8d609344d399f4955ee5d06079fc292263c681f6ce00082a6fc7b410457aa1df91f5a0d24008ae4e,
0x6702d2400ca991cb347725b567b487a946551af79661999be02547536be6c5c102b38a9ec2cb43e,
0x2a9aa848ff99e807bdf2c0a9105f4b000562ca8ca3e00c4c15d25aa3f8f98bf4a002123fe679f5ef,
0x448478ff4b2cb4cd29b7c09ef99e126a8fe3e62fd3400092a7ab433705d3bf5a317f4c0017a55c9f,
0x9642808a2dd38008e17c6bdb72d307abc62d3800d1dea72546551af796660240ab083e122358f2b4,
0x82b4e00348d366464594caf2d487245991f481d3608b66120399defd39da8dcd69fa074e60aafc60,
0x768b58d6a90f82db5aac82b4f00147535b16e64ca1f4e6d6208e3478d1da2d635992a90f82da9ed6,
0x25f2972ba18351001b16e64c2d98480f5074aafab40982aedd44008aa5d7c8baa3350001b588238,
0xa1cb60963c5f0247627f8b868970bc2f00080a0aab752002350fb515b95680a0aab2ad0b5d2aa64a,
0x34f1f1f000991916532bcb521c911f4834fd21826cf51769465520081dd3d496e55db16e64ca26ad,
0x64c9e2a5aa2a4005b9576c5b9ab6870963c11e3f158b2a3e001f193278a96a8fe3e62f5f0001f209,
0x8f0478fe2ecc993cc72ecaf1318d7d80e78c7df98b8003d4555f68c80df29e22e001b9a1c251f47c,
0x2a5568b8116eb0706a80d4e78bee0383d382a4007c9ef5d9e78fc4cc4f052c832c3753002870947d,
0xd431f7662e0006304e5c5f5f280e78d5000045ba17307d4d6d9e0b680d708b80074d7c6cb5227ead,
0x17b5400156d53078baad74a4a7cb536ea8ca44ba7b1388b8008ba87094aac15106a8fd8bcf84e203,
0x952121f00027ed58b9b9a1c482aa3c1f047ab702d5278bee128b8007bd5933df2972911800e5d67f,
0x55db915a3fa1c478f048d54006c5b25ba2e0022e5b9575f1b974a871223c11e3fc08b21f2e0d5278,
0x7c9ec97289181755b4bf1f0006e6871223c11e3fc08565e8552e97d34dd9ab7549526384b560016e,
0x79661999be026be02ac20fa35ad0a968f2447e2e1f200a3f5527ed5d59562e97d4e06376707929ef,
0x2385522e709bfac4bc003477aa2e70954ac5bf2a400ce322c8f4e6b9b62f347725b5d21ea51954,
0x70aa70470706810d5b38971f219efb9f4fdd5c00695a72735600266bac0ad3800c911f170605b738,
0xd5c00d62a7ab5c2748cf8d24a759f29f42b10afed600082810b567ece25908a2d0a358001da8d2d5,
0x7ca91a31ec2e938d6400d5e358dea90f81b0270706b5864f567909c75a0a92a7eae9f9a642808a2d,
0x16e559476b9b62a4bc78a696f9dc53a6880a13932f0d3b57d664abede43f62f98cf880d382a400,
0xa40d1001f2a468c7b0ba2e145d680076a34b575670aa734e09c59efc1b0704f57002fb2721298efb,
0xd5e358dea9d697a564b97be8cc1b0707f5b79193345d2ab4d10025da8212d6c00828d1b567e0500e,
0x64dec18d3fd5c00bb6ef02afb000d18e1542f1af3440078a697714e59a68d39df6b9b66fa13bc2fb,
0x11b57d735d64cee7915399e0334400765d254e6780f5d002548aa12d70007bd59535f26d8e9a4705,
0x6c5b993287345ea551dc796612a40034548772619a5e28e1afac6a60b5c10d2358f033bec478fefd,
0x772a95214e82aa770757d6959975ebd78009c27414757001b588238d1e34788b576aa934400d20a9,
0xd80008e23489de29a72d7732e52330829c1a9f5f003226e7232a5c98e3478ea3489de29a40a76a1a,
0x3bb305f72f80f62d735dd8c00d85e4534eb8fc4c11a3cc6df6d880096a5d7e761001ea551dc79661,
0x67f6378a69771489a34e59a13709e4a9f5c82b3ed875e00154771af986692f2b1a9afb0b5c18d5d3,
0xd849c86a03a653839763cb72ed8c00d5ad581a7b33edf0a2970581497363001b19335ecab2cd7dc9,
0x77148d94005ba2e80a27d9000933639a6b178a38725c25bb63001dc6f9489a34ecc19084ce9792f0,
0xd99c967d6e2f1e29a5dcd39e4929f9d8f63002388d1e29a72d6fb2ecc366003647263889de29a602,
0x8ea3489de29a40a76a358de1a771beaa54853b5784ddfd66f006f07069efd631664c511f000cab2c,
0xb7c2aa5c1607a5cd6000883662a40091a496d07c34748d835e559476bb6593363c89b6c8ca972638,
0x32acb1912a5c98ba489319f5b9c2ac6a76fdbe9a34ecc20a790e9cbe4ad85f980d38396069eccf,
0x2d000d98b62d17b2d0005d56d2ff6600011c1f0506825a02a210027b4f630032447c5c5b5702db5e,
0x10305b4c278600080d387fe8fd799369de43a60f8befe0cb638d6a906d09c1def2d1c78611c4d241,
0xd791fb4cbad98411428f6ccb6018b3a0c0600193d58e9146fe8603286000074118d763002a9ad011,
0x2cc00a9e0a1424ab91e40c263b9a03140007e5f2d665c2d363c1defc580664e187926014000c9338,
0xbe5e41400006f072cd93790e914453929387bce5c5a847fcb9a3cb9001d2c924a47df27be5cd9860,
0x98ee680e18001e29a5be7714e9a34e77e13141c28ea34029da82b5275a35aa67e0fa07ae8b9d664a,
0x7e5f2d665cd8f07041ef01993790e9bf832c14382d26012ad309e379f8288b4220180092ae479030,
0xd5d4853b5982b5277dd6aea7e2e607018005bb6491648930bc1422b8821370ab1a9dbe6fe0ad3a18,
0x7498480f506ea208e1da01800019c9882388ea3489f6578a459224c9a40a999da8d61a6f9dcaa43e,
0x1c16fab114000559476bb58c89b6c8c06991916532bcb7244851f4816ed92459224c60b522db51,
0x724b4cbcb9a0de49874e6fca90022ad868300203826a770a4b522fb772693b9e25f4b90032dcb8b4,
0x74aa66ff4eb79e498ee47bd597cb5aa46af7b1d94feaf00307c181d8d413b9000cab2c641912a730,
0x102620bf2e001933a4eebfafb0c5c2b05bf0ae68ad213409a7c5800abde464eaf00261d39bfb9800,
0x65234726e6abe2a977507cb5a97291061ec8bd45c5b2447f2e34c63a9eadc1dc2d52e0abc008d6a9,
0xd6000c5b5174aa66fd489a20ad44008aa5dd41f2d6a91cb9ec34d45d4400a9ead70a4b521d3c5800,
0xd4400882388ea2776a3502a62cb83ebb42f82b52d5ebab9354d840072751645a8481e460b502d984,
0x353580032447f6172751d6266645a810632482d8b09820c0ee1223c2da6e11d84c08657be904fdec,
0xcad91d62208e23a769e202a66cbb577935a976af001c9c5ae67922a9775a3a63fcb8258f047becbc,
0x8ea2776a3502a6286b2e0faed0c02fd49d3539d69fa07578c97fd93a24517b2e8d4400abf5164f2d,
0xd96350f840bee7582b67001da3524ed94002f17dbeceed84008d72e10262144300bee8d600088238,
0x47ea7ab5c2b82e4d52f9be841be800d45c9d9f248251fc599148182610b6c580064f2dcad91c5b61,
0x6d9b9c8e87abe0384b1665234726fa64da7d87516fe69ac5e238a4e2a4005226884f5100324824b9,
0xcc2fbabee2cab2c6432f3b8b9d88b9001b97be870d23c0cc47bf6e200267b8a03abc006b8502a722,
0xcc1c1be9c9b9966ac5bfbe8008835fbe800725af59ae6001948d2e6725666bdbf99669ac430705c2,
0xc911f481822d98480f5099defc1f06076357646418983608006feb1a99c274e4bc5800cab2c644b4,
0x82aa77058477191caf2d485a814c5154c060014e59a1a7ae679775a61000726e659b166472b6df2d,
0x346646534f2a400019b191648930a9534b9beb226e72360a208e23a89dda8d40a98b2e0f82f9a6ed,
0x19e4a9fdd67545e60467002388e9da8d6371045398b2e9f82f83465a285135b577b13f2e40091648,
0x52dbf2e4009919180b2acae4e4e54bc89b6cb607801d3c8f24486a647d205c5be6a0b96f25cc19f2,
0x764609722a7c867000062a5b1559476b8d165067018002e6208e22778a69809dc52cd1001b271665,
0xc17130c911c34a90027bbf8290cb055d4007b0188bd3f0acf5bf8a9003243811f9fdd63585e5e175,
0x685ca86d1e91222649e3610006218f7cdf01c95b608009728b06181001ef7ca5c04ca9a2e005d44c,
0x60584964ae4798863df37c15b50cfc19c00cd336685ca86d1e91222649e34780004f0543582cd336,
0x32a678a9003226db23b906764f2dcaca992a767a600bdafc3f62f3e13f79a3f9e84c8f0268b744,
0xc4cfd8be006059200307c086379d786100092a637a6fc3f62f3e13f410d69f4cd001d3ab8cd19c67,
0x6aa003f62f60467001845e13f79e3f7b04ca468bd9a001831fab8ae74a606100018dd9980ae129aa,
0x8ca35b0808afab480cba2a7226db2319da3c90e047ccd7e5f2971bc649847bee4ab9d2980ae12b1f,
0x786a4a941e2f0006f9bf2a4cd001b5921b16c8b9559475c64e4e54b6b9ea79661999be10440288e8,
0x5c6ca2411d0c6ec00da971491c984002e5b9c303a00098669ac5e58ae4e800bca3ca9705562e97d,
0x34f2d69da4cf9023fe8399e80785de9c6e98003098acdc20090c8398b6b4c644a8f3447d98863f11,
0x28f2e97a159118fefe681e67da3cc5c2512a59a1f45061fa7f6867d1f5581a1000320e33f64800,
0x2a1fd0030eb0b420f6cda0030ba592d01a1648008af1e9bf4179666044305e841a1df9af4aa681ca,
0xa3da42e97a15a3f79b171044002632ad1927f42512a87c64110cb15686fe8bc192f0008f1f66831b,
0x106c2af5fd0c04ac23190c8e800146551af2f1bf334a951d4d706a73a33b6117d80e8399dca8020a,
0x33177e5a02c0a88f311d118863df01c86c53d84001533a262998307f6bd130b014da0c5df93a000,
0xa1e90a442405a7d36800047431bb0036a5c524723680098a66c403007818af690a701180300a3e86,
0x690e834de17a5a73fd02ad280610418cabd0c2cdc20320ac398b71912a3c7db44c458863c171b0da,
0xa30240567d6100051d4d59ae63a0a9706a7d973ea0e67368da001bf70ab13a0002a5c177aa7ac765,
0x8b7446218f7cd92bfdf056d433f1a1000171b29c1d94c5561422d8b76e24979cf3f15f6480004687,
0x706b4cb5a7559a4b3cfd8bdf93e1a04e13f2c23c2e90477b12a3e006865c07818a71db000159f426,
0x283a920307aa58680099ac2105fd002659a6b10c0e2b8ce2000cd3a2659a6b1a98a90c1e10bdd2,
0x4fe032e90476e8f9d2f3b420086e599704a0a23c8b584d13126218f441f364b052f00007818a721b,
0x8ae4e84cef369ae7f61a791906f85099669ac6a6389560c02f785c274ab4cb5a7692cf3f62f3e138,
0x622f0addb0017a974ea79b17648002f32c2f0008d72e10262148300be69552e96fcda000bc7a852,
0xc1f20f6e9975fd0d23c799f664daa764a8c6e1a0026299830ba42f0d23c0cefd64b5a7ca5cad301,
0x3fda76a8d34371b8900006017c1a1a001c176c40026b48681805f0676c008be800acff0b308c06fd,
0x8f1f68926299830ba42fa9018973037c99276c008b2803fda76a8d34371ba900010009ad21a8b280,
0x2e063ad19368cf83a63f81daa3b27b2255a8900051d4d99db97be87d362b93a138028976ea782825,
0x99830794e6ba62b9382f84e00a3e249626379224001efb9307c181e062906e41155aba7e4ba5f538,
0x9c66f74da3748d6382609f4360af1fbf8b2a94008aa639d9e47a600b097dbf28f278ba55aa400262,
0x6a8f58fcca2a27bc10d02b15a89000b0b023b03d56aa518d9368cf5328d09eea50017d2ea8f8022b,
0x100090ee32ad0f9a91efc1f068681ea41b9045565baad7c9f9a95e58ae00a3cba5f53818cf864da3,
0xc9063ab51f1882560dc8476199062890df8864007f7020f6a50006364de9975f23d6fea900089041,
0x1597a890007bf07c181da02a57962b8028f864ba5f6a42e02bad219001565ea5d6e4ea7928764dd2,
0xc90e047c629f577178e00022a98e767a6005f68f2eae5002248be198aa639d9e979a3f8017da3cba,
0x18efa0017d2ea8fa32008ae719bde579e668fc2fc0841026321301ad4eb4c7c112caadc35d30ada3,
0x8fc4c3d59318f05c3a2c8bd0d3f5aac440006290a19b9435386a8f8c38008ade579e3fc08f5d4d93,
0x23fbf8ac8f3091283898ae90c33f00040988300bee9cd0000f02bbfb17002667f440d56b4cecec,
0x7c9f99701e382fa8028f2e8b8c45e593b3bcd2b4c5e2f0630ea41b94e0f86ab3f130f5c159318ce0,
0x6ab3f00063767059804a09eba094d3a1f5e89000130f511b0564c6376c00519db6f9b689176566e5,
0xea1b8033fa3cbacfc008aa637a740001f27e65cbf8328919368e075d67b0742937a3cad15a270ac,
0x7a593d3c00c5f3f8bd47061b9a433f0004007707c14292c0276aaba42502d641a0427dd0800c5e2f,
0x7b0188bd5ec5ce6aaeb40344240a7b6a8293763c44da3568decfc0076e3fbfb3f0cab4d0b3f001d9,
0x51e676e5c17ca5ca46a70622f828d3c5da7ad10942400d01f27e65c07b4f9833f6d9476e687a4350,
0xaaeb4077077bd3f7b29c39b405d44c11b05d5c0081cc968f400014799d536e5f22ea8ccfc00cfdbe,
0x2c23cc1413046adaeb4010632d7e3f9ecac33d5a68c89c38003d8e95699344cac74aa39e826d7c00,
0x5816000109cfdbe6db0e8aa6379109001f27e65c07b57c5e2f0621b0ea90801b9a3cba5170e3e1aa,
0x6aa98219600023c44b1b6a9118a8006d9d2c1aadd481e0963c692907b0188b22fd1317621fc7b5f3,
0xc20ff04e5c0ae7d054e0001606f9c154ea7af42523e2a5800064e637bd6054c65a421aa01048a8b0,
0x5657a975b93aa3fa1d927984110232ad160d3dd9785be705de99ea7af5ef828258f030c01a7092cd,
0xa256a000e681e7b59400c906347f07165655a8b65800082b3e42400381ea14a2b93b3b3bdfd42556,
0xab5c1d3e587bd6068d933b9fd5a95ea257a569f93d63f6a9652b23c0a73f000d03a965a24007b1ff,
0xad34007575d5c00d675aa46120622f6ab17ad334074b0c174d00147535b984a87d362b93b3b426a7,
0x4e1ec7fe9ca3ce62e357c5e2f83daad84295967b69e06d88008f3052b0630455a68eada2761002ab,
0x93a58cef6776e3fd8b62001565657a6e5097bd6aab70757863a25a3d9c007c9f9972fe07832d35b9,
0x51a8fc4576569ef15b07a94630468068ead0ee073427ba9400a1f59a3212d573b2a9aada0007962b,
0x120478f311002f5bdc30bd400a9556565b97be87c084811e3ca94007c9f99701eda1b95b9383bdff,
0x6db4fd8a667f440026f5a962b7ab117c9f9beb685d9efc1c63045a3ab5d3a9400559596e5efa1f02,
0x8fdaa2b23c2c2a5001bf38203a95535157d6f9b67a852bd62b9396acecef6e5fd55b0e38000cfdbe,
0xad16568ecf33e7b9fc4c8f026d7e9859400a255aa959333d659fc4c0323c8c8261fe9859400270e9,
0xbfdefa60006e5474e1b67fdeca3e9c39b405957d76cb88fefe9eeb40e0dd08f6164daa2716500052,
0x56b0583c636a9a72b2071fe7ab3c00a1f595ab5aa44348f212516b40622f0cdaacfc3c8fcac6d976,
0x8f22f56b4483daa2b30e6918863dfc1c86e5bf62002071fe7ac3800390b8bfab4130560f0468f22f,
0xa1a9c39acf5f452ad3628fefe0e23cd13686911ea24ac569650018863dfc1c86e5bf680004c1583c,
0x1d0ffa428005e9800203595566e5c15a945cff676d965001f27e65c07a986e56551d386d9ff7b28f,
0x3fd606a9a72b28956960001565657a975b9705ef3aa3fd3de6a1d9264c348f00974833ad1538aaff,
0x47800a1f59d6a91a30348f2b47b0188bcba0cd5ea003c8fd45581b63f6ff6a9ef2b17658000535ef,
0x784e4982fe0da3c1583c11a2f56b053e0636a9a72b30e1580076f408fefe9ec388f023d874447b68,
0x4e0565f452ad0f86a8b08f344da1a4a255a2b30e158000682cbfd1e001eca70e68028fa18b8ad11e,
0x9f42908f05594005197d800baa3d6000165a61f27e65c079606e5476d91ea001886ce68028fa18ba,
0x3e28fa313f801046867dc1423684006e55651db67911e64de1580efb42ec82811105a7c1eee42c10,
0xce98705e155960148efad1a11580064eaf79298001476d9e4b42ec8282410632691a7bb90b8bcba,
0x64e63d7603ab6f5825c2860e0001af3826199669ac6a6794300be2b93b3b3a0569635d596870d23c,
0x71d1c7ed3489a338145c4ecb6003666ccb61c1702fc5ca04b6002abab752b7aa5ce19359400961e4,
0x6a84c0323c8cb5f4d0001001daeb072ccb3000e9396a5d5cbf00011d7b0764def068103a4e55d4b6,
0x8021ba722f7b3174feb47bc1dc1d34001457b29c8028f2daa770b402fd9333cb3ad3178bc3a3e27b,
0x8028f2daa770b402fd9318cb35d6b40ea2fc5cb6002032ea60a3f42802b486e2fc5da1001342ea8f,
0x2d9b9a468c7b0188bcba5171776eb4bf81d40832c15aa2c0b60035959534d3ddbbf832685387b29c,
0x54bf80f507919374b52b78560014557863a91a742607aea7b1144429b096a9f62fc007c9f99701e,
0xd45ea148ef6b9b67f4e26f8e02d9565657a6e5ef3dae4c1f060741ead2907b0188b22fa03170acff,
0x2d94518f2dcbda3cc0b600203d41e464dd2a9aabc5cc751954864b6000bcc8b231594853a6855166,
0xd4192d3de68a9930a425129d59feadc64212f00054f3fd3e5d2f0006b9b614307c181ea41ec0622f,
0xb98ea6dde58fee4c1f068ae4e0741ecece8a40188b2803fc3d0fcbc706a7af60a0c2cd2d8002f203,
0x3b0389a624d34ff0032d68cbf0014d599ef6dde5c1e4e07463cee80cb4ff69cbc001595e9ef2d966,
0x938ff000ff5215438b170cab407502c15aa2c0e2001e539a4e3a0bf18cd337707ab67b7bc215db05,
0xd65ba424006e6872d9f27e75a97291a31ec0622c8bcba5155e2f1ae6d9db8fefe388e2003517973b,
0x38800142b159a676fe0354f3f2f000425b938a872d9f297291a31ec060ba514bc6b8502d8005596e,
0x148550ef4d0004d0e07a9e5550e00024e380e00016699de580e4ebd4e84d000704bc2f0006bae6,
0x2f0006e4bc38261999fd10009ad1346fef52fe03d435d766632795e939395f1ea27800cecefbf15e,
0x580523beb4b42ec3f62f090413e2ee4fcba411849f70508c9e000e0d3e617f5343bdbf5197db9603,
0x6a8bc0009e559475ba4a6d9baa1cbc6fa6199669ac6a63fde40c02f0d1e18f1c274ae3cb5e569e2b,
0xa1cbc3fcb601800999fd10009121348f2b46dc47c47027c9f9971efa468c5d94d0622fd55133f73b,
0xabb054447a6a856000160481c0827d0700001b47724678ba459224c36856cab2bc8b233889e425b9,
0x3e4fe8bcb60031b3c59336f2419463ab91fa430574c59b81611709e001f445e2d19c003c59336c63,
0x7c93c7b0676a8b24463f79c566f9c4c6ea8360288b5a7088452267b15800279b615b065e1ef15800,
0x10632022bead2032d8bc15afc3c67298dbe36800cab2c2a5c4aa0db69f2d2f000c89bb9665cc8c4a,
0x8c9be8e94a6c8db9394b771916532bcb4e000347369b29393952d575c7607a9e5986666bd07cd1fd,
0xbbeed1057c002039aa639b0f114e6277030b6165002388d1da58000809b289cff001c498a65aa041,
0x99440772fc651da610000c02fb62fc789920034f3c66299a520c03eb62b4772a674f56b4cdb61000,
0x14da1002abad1d3102626502f9a5dc648005966314e32610b6ad0400fa66949e4610006127064a62,
0x36cd88c853643226edb69665cc8f060d8807cb247bdaa4f11f444c9c1462055779fc5e6cc00b61a8,
0x21a2d4f1f4754006edb619659970367c93c7b067a41aa04511c15d5002620c1a177269a99d3b4da7,
0xc2622784a76c006cc418c9d5770cd64594cadd3cb6ae36db3002659a6a674da736dd2b81d5969f9,
0x3226ee59973237c93c7b0676a91176ddc99669a983674f1b69cd8b4c4127a32278006a1a114e32,
0x1b327b2acb0a96433014e322d1a736ed33c550361f921a2d4f1f4278006aa5a445e68ff1b130d8,
0x209e000da3fe4e4e54b55d7141d7c0232e581afafa03648b6381842789e001c438265ca9dc644e0,
0x485716a0da581afab8db8cab014cd100237cba7e36c5135aae541ae36800279c988347580ff5f32e,
0xaf9bb9665c80cae6a8ad45e2d4393c7ca639c9be018003fcd19393952e646459481ce074f2acaf2d,
0x9bcdb3710869c7c0007c019b4921b1278d1d1dc96c8b95c64e52d0779661999af7f44128a32020bc,
0x2d8fe501e74163f2cb1f3c593194db18e90abb1374db7b8306c141008e7d15800420ae6a89e002a8,
0x102328d44f020566be3b8a61613c00afab4812038a47c710a99d9bb9665c7c84a5cd3c7b06727856,
0x2e4002c0369c4d10023cc17446218f7cc6e1b1494f8fc2e4008ae4b80856001ea79661999fd77041,
0x595846d6a5ad490590006536f2418e90ab91fc15b7165611b45c6a5adae9240f83d692b4a00b9,
0x46ba381b08044e89a417c4590017f5c9614a4e0001c7471fb4ca3936800165a61b57f5c9614a459,
0xafa8814865501a72b23c838d12e40081203150d18f31b2b140148b964cbf69f2b3669aab8da16705,
0xa401a06c11a02b40ea7b08aaeae8c964cda45d7f5c9c8475337c639164006c20113a26905f145c00,
0x2b4b9001f25cd3c7b067279aa98a66445182ca2d8fd0f2e604150593463c6d8acc1b055001c05452,
0x10662aa8304c80016657d3d292e66a80e0daf9a714a0e9c6fc1f02f1640064e6383529001e49989e,
0x99459000bcc89bb9665cc8c598120e69c65a2086461aa164001f1c416635cb82f14a71164008c854,
0x648008120ea21a7219186a9840021f8d9ea83a6b5840036cdc69c7c0004f15a1f6c9af94c59715bf,
0x36a7b08705046ba45d7f5c9c8475337c63916400c90c947e7b9fc4417b0518c625ddad0002305705,
0x6da5997323c181c6126b148f299b2eafa03152767c9ef5cd3c3d9ec19e906a9183462d649ad64ce5,
0x8062319c0035ce19f4590010716508858569a04f13c00165616c9485887c6baa8ab9c4714bcc89bb,
0x6edb6972be2d8fec8f0650105165a3c911f2f1b08044e899ee7c63d19dd835c005fd704ccbc001b0,
0x3264d9fdec09a3ca404a042ba474004221615a687a9e5986668a5fd771be102356c8cd022b455f22,
0x5c80033665711c52a570002be021fd7961f474cd996b20c161001bb6da5997306072880a828ab9d2,
0x17880002ae74a4d7c9ec5ce903a85c45eba45c002784a8f10e2022d09aae0aa7f3249e0021f8a5ea,
0xc901c47cbc6c20127a62999c545c80330288b5aa43ca83463c4f7053aa3f2b14014b2e054629fe3d,
0x1ee668b63c9370543df47b13da8e903aa3f11c1b8d6ba0448000161811725c3226edb69665cc8f06,
0x2026c9722e400201a7cb60e37172aa2ae5c1c4715d36edb6cae599719394f0696cb9070ae460d1,
0x99b2bab9e57925396e4d3447b7b305a401f06a801ec008120ea2028aa1c4715a3584008d97283917,
0x39eae6a8288b4b208a7b1ec00200fa8bd615c9c51ec7b00262994a16f9935c800711a364cbf370a1,
0x7159e200001ed7033661159e51ec006edb69665cc181c1ec5655de598666771be68d93385d3284ad,
0xcacdc9365bab9f27b1183462d8f1925ce90438f68fea39ec47086bac14111ec00cab2ccb5a75c9c4,
0x7c4f6002288f5ee2fc001ed48201bb6da5997306071619adea148f298a66cb9c4715932fda3790e5,
0x14808476042f1b0804bf00dd88d440989c50be7119c0019c037c4030032eaf8bc6c2012fdd819c03,
0x3326b64204284e727a5907a880aa7b9fc4c8f02619c00711c5678fa003226edb697323c1b2447cf6,
0x35cb945c7b19c56521e5985fd33408c89bb6db2397306c911f3d84f00067ca9703ea62996a83c9be,
0x812649d5c51ec0089e348120e8caaa106620c0670013213dc945d08858568a5ea13c0013d38529ae,
0xaa2647140300138529ae6db063d808476042f2646c201716622fc03102357600300232106620c2aa,
0xb470811c96c3d0e0002a9ee7f1323c098d70022da5df427800c89bbc8e599732447c0341cdb19584,
0x971fdb44ad12a3c059e4a8e7f09003002737924d279f407a59971a0a8c4a8f0160710f9fd3d0909b,
0x644fa995626fc8000003ca99167cfa98a65aa1bf36cdc589386b8e7330d78b50e812bea200807a59,
0x10800c806ee599707c529b6c181c58664716a85c8dc69c03001071f1a7aa20e716641f000ca880,
0x1c7471fb8ccfa000623d9c7471fb2fe39830cc0020483ab2651bf20000996a86fc289be888107c,
0x193284f12b5e469e4d431ef7c9ec5e29fa41059f426042a3b440811e3f11b05330fa2f1a61b4cc,
0x71030202649d5dc986691044012a358f2a6ac9e274d9233324748c947e4d9fcf67b008a42d1040cc,
0x3e9f24f1eca405c381b63270664a7f3d85c0027998cf13e800098100928e3d8004e14a6db060707c,
0x689a66b125178001885e5dc5e003241951f36e0d1f2ae7103074c80652e0b4ddc9a44012a358f1e2,
0xa99c40c1e274d93ac9a73c4ad80d0cc7e79445f236b1b4f1b6791ecc1992c169f071efa401a9f45e,
0xda5a681d24471b17800c89bbc8e59970cc41c5c17a16839a7170009927577261996691044012a35,
0xbf42411ed100c0080cdbc78fab801117a5907a900622f431d5c2950034d63627f7da3c0a45e000ad,
0x78a3574f30202c1acb2f9d4a13c45e4e14a39de4324d78b64d279f407a59972a30da3c0581c0ce7f,
0x644673a04f001b491a486c44f3fc677247b00c5655d486bc5cca99f6472c7726199669a99c40c02f,
0x705e13baa7a0eeacf89f55cb6501e78fc4c2ca3c681f61580051d6e6b84f7a9e5986293344f00364,
0x13db19164893056644677733038ab17045c001ea79454986668a5fd6fc40024e2334a99c6b454d4d,
0x62f1a75080001fad11f78b22d56d430ecd74551b3f179635d1822401f00071730995be178008ae68,
0xcd8863e8e7cc721b9582b400c2d78778a1000ae967091f18863c72a5480525585bd2b1f00022e14,
0x8b22d56d4335d153f179635d182240284002b70b0b2803e20fad283149e1284a1000ac4562dbf744,
0xad0fd3e22f1700096709078a146e2dd118863c72a5480525585bd2b200004f65f398a1609fad11f7,
0x51d386b85e2a664691be986659a6a69b4300bde5b065396ca8200364623c8b50f4f4ea8fcac50052,
0xac83028400cb72f172168124c8d9b18b9476b85e2a5be996b20c05c0005c421a78d9b5921b16c956,
0x33000af808149fd284cd6f95167990716623a5e43963f10235a0e4a819f99eda00a63c2b0ad00265,
0x9b6c133dd2325e592a7f96df92a0d88f3090d8ad0002627aa304833bf70b2b0d800262994f23366b,
0x5a5c2b4009cde439683818d78b50e3600045db5921b1559474e1ae2b60433030714a96fa619a6a6,
0x67d9119dc598a656d648aa1bf6c5b237162559386b8d8812be021fd790e53a68392a0635e7b2781e,
0x8122b9a27513dbfc58e810235a9ab155dc12ee8f36283d3dd254ce0002097fed1514ee36000420ad,
0x13c4f001b191648932048ae687a9e515a6199a2974ccd1023538aad54cd31580067d9119e2e38a4c,
0x21be7f59e643307932fa0e0d1700013d6e812029304f0005c2b4e01596e13e0480a4c158008ae68,
0x13c006218f1b872525585bd2b380004610f8b4ad000803e036ad3120201104eba200008120eaf8a1,
0x7968394e5b785d2790a8cb5a76910b8bc7c9d3107e41e062902015c4fd042b709383448b42a09a7d,
0xd05c178557a9dca13c00559476b84f421176d6486c85c33030714a96fa619a6a62866db042f8d603
]

private def ch_3_1 : List Nat := [
0x8fc4c11a3cc6df61f00013db19224c812032de838ae689e1ea7966199a29335dc10235534a99be71,
0x6c62e51dc5995ae1705e334b49cf2f7920da0c4f00248931b5812038ae689e28377261791e9535e6,
0x795912000085a0483a4c8da2e170006d4b7931b151daeaf8b58a61683a36158001584f67d9119c7c,
0xcd20261a9ab15b957795d3704bb67d91cc28f7907ccbe8336080002278a5ea330006c8cd984e8,
0xcf89f55d0c2db5b501f979e3f680b23340067d91c59dc3a07cac55754dc12ede9cc28fa0f2f3607c,
0x243e8d4a99be71ad1c1a9ccd80e839e3417857a55f1e7e411682872a84f001533b9e134eeaa0f2d,
0x57496a9052967d1f000cab2c13e46924561722b9a0cc8b8e29308051d4d1f1ea7945498666b09bf,
0x98666b09bf0243e122358f2b4448478ff4bd30bb2ca8c1f1b7c09ef99e0354eea3b87c0034ac4d40,
0x976ffb441903e2f0933e9f4f9415401f00054e03c6f1f444a90035c7c9efd6eff06480001ea79454,
0xa1c7c99275c59dc3a2659a409a9ab155c2d788348d63cad1c10ccbb44a8c2a74f20030abdf27bee2,
0xd70a9001ec20080002127fd45202d73b8d8b45a70910c2da7d501052a4007c9ef5088000147535b9,
0xc59dc3a2659a40a026a6ac5570b5e20d2358f2b40ccbbbfe8fa301c64a902027880dff2a5450c34f,
0xd54555173bcc993beb31c90d3cacb447eadb5754154009e35c80e12d3d5e517557fe8f3340099275,
0x3b95e517557fe8f15400c45f27e65ca468c0622fd54fdcecaa6a8cd000cd7bf115d9f2a468c7b0ba,
0x3e22f2a4006e450a1ca97a9e51526199ac26fc090f8488d63c9beb411e3fc08550c0cd9e20384ad7,
0xda11f189834cd7b512032ea60a3c368f131c7f448b5404545500353c1ccd0027892a03d3d38578fd,
0x9926f7a9e51533b986669c6c26f8090fa35ad0a9427597c9f9970cd04413ab5d368ed56932474863,
0x7491fabae4181ef4ff667b29118000128aec7c5c0005c8ae683322e38a459224c1f1b6155565b8e8,
0x2710e23cc14ac076355017804cadaba60749e664c7c001ea7966617260181a374cdcab85c00324,
0x37a7b1e55c324f864cda2a5a61c06d5b4cd000622a57f5b5241c1a92a4006c20113a418a2437e0a9,
0x5c96e5f2c91b4463f8b6fe1f0f2148b099a3ccbb05d1013076aead3178bc180ea90da011692ba,
0x7a85299a5b97f2e3a8a82c34fc16600746304cadad19368d5c3689c7b290046ba2a5a61c06d5b4d8,
0x34f980de8f0e2796662bb1318c1368eae74ce20025b97cad2ca3f500ac388000d84a988de000f2,
0x2e30d97eb40c8380ae2fc160f18c1369eae74cb8000400be620bc0080ccd3627138a351002f988cd,
0x7fc5c96e5f2c9118fefe1f0d80028ba18bbc365f0c8388f305d1013da2ae691d336000389ffa2cbb,
0xa40d83c9ea14a6696e5fcb8ea2a23f2c23c46f0504c11ae847a8f4f181e464ccd002710be352e0d8,
0xa427b4783aa00da001937909c980ad571eca4011ae847a8cda2a5a61c06d5b4d8001bf6f8cd4e1ec,
0x7c3887c002034e1ec7fe8b38000369a3691d238260a44ad7b15c36800224d874a602b55c7b0c9,
0x71dfb4c2285120c13800c9726139a61c06d5b44e001c77ed304de334ec4e138001f0f2148daad07c,
0x13abaad008138005713f2b5ef9830b77862001eca428b47811da280ae9a40e8f82267b3244e188a9,
0x2ecb246e3f8b6fe0e23cc17442b0133807c390627b29047811da28069089138f20ed409ec7913800,
0x1ec2e290170e02ef0d0c838c1413046aeb51d3188003366199669a99e50c1c50be3596e5fb04a8,
0x971bc0784eafa88021fd7965b97d1b138001504e94dea79661999bf6f8408d6711893880c5c3884e,
0x8fc3e6043da006d002be2868a020188bdfdc5de4aad93748620020383615a21a36a887170007c9f9,
0x1c0009987010235d3c70001c56fe651f00099ac2100f2022fcad20f8bcfd1c000795e497eee2ecb2,
0x7f5e44a6ecbb8f41c000810549da034e070795e494d93bbad77483e8d43098aabd3cf2bf20f3f62f,
0x2799d0f23340080ca94e0a9002fc69cf2372d22e0001de0f8bca90025c6f25b1b46d00070af808,
0x1c000171387fdeca285c0024a1c1be98669a98a1795e40bde174a04152532e0cd80ca94e06d7fc6d,
0x1eca428ada2004f51b3a9aabf8321c309983448b1d23e2ab1c0000a2ae3267f09a3cc104a042ba,
0x7c9f913a5c8120e6f01eaf8a1a21a4021be0a9fd68de594c5c1c1385720018a8a980188bd8442c4e,
0x17000aaef11001d98b07715a3324b39fc10188004e15c80062a28188bd0b69d8483660170001f06d,
0x11e7b748639f6a33253f3585c002be28688020526f82a9ae0e171eca428a8013d46daa188f83f62f,
0xcb9c52c8b08fe3c46cbb8b66dbfb44381be0cb0507413ad2aec5e2f0603aa4368045a4ae8893603d,
0x6f9fd4a5e418800812039acf299a7479062001f27e65c6f01e172041526b3c9ea14a6299a5396e5f,
0x1385c928621b408afa041526b3ca6299830715e4b5e6d6f84e001fd792ecbb8f41b40018abe28408,
0x7905c00204991c51f262996a89cc408d5be372e4791934a72447dd22f2dd6c201348bf170002e517,
0x9c25a886d002bea20080a1fdb4460a8825c14460cafe18800d3de4181a5180009285caf8087f6f8,
0x645c51f262996a8102356f8dc04c628127318070c144c09c6d8fea2c26d111c4e000460cafe1c000,
0x121683a3613800010cc0100013f22c8c5515a46921086c55651dae6d84e19cff171f27e65c6f01e,
0x75a7f3260757055001c90123485a049321fafaaaac20274c099894838d91cab2b4872d13c00139c9,
0xd904f0020402a75158002ddb5932beaaab0012346c602024b5988e3859566461fcab2b74f2d544cf,
0x3dce94f6079fccf64dbe9a6e10b44f00255521e51540013d476c64c2dc5613c006b84f15456931b1,
0xc0091a4913c542924caa9b12e55651daeafab00245298a66155b538c0487e368ede5545d63c23f,
0x2b5184f688320c59704e000410c262018000040287a218973dc9f20ca3210180313a3213d321ec67,
0x38e64651858598e91dda74d517584f82aba204619644f0004e964c5a211546e3c4f42981e7f13c00,
0x1f0909ae47631da158006c5ae51c5500185cd988655864a0540032acad21cb452002beac00902262,
0xa20c21880051db984a6717259971187ca889747476553180006f0c58ee90408bd7b15d1700089e64,
0x91d8c151dacab2b14b2d668606d8626f0c58ee880f89a661be9a42dab2d68284f00259c18ad46140,
0x9a42f91a491800a8485c79274170006633019c009275c170600024caa80691a4913c55ca4568598e,
0x2a66ae8258293db651174f05a981d772c76a02d79053b275c145ec5145c0032966b2b2d0676fa61,
0x772c70b6c914545bd8e52784d46e3fa10498f2070a67b170006d9b9a40bd171b16ba45922871403e,
0x1e414ce98fe971263c46025a88600005ccab296c5ae916481403e02a66642ba7905382ad974ea6,
0x641e414ce91823fa5eba1263c46048a8860002469240a98a660faba82860641be9a42db06d638c6d,
0x28400cab29181f99286d91a4902a660f9e4bb07b000410be669a5e46f9901b4001b4410be669a5be,
0x9777260a66cb854fd8bd3883cb3001e4284a1002690b6c1b58e32a400d3d93c912047d7f60cd2,
0x91a4902a629983eaea0a2a5be2864a7e5f21c0b36a0533a538395eca401b5d70581c254f6a346cb3,
0x98a669a5be2dde464dd2b020a284a10024a7e5f21c3052d6a246097a8da814cb700025122ba2d400,
0x8ec5c5587b6d8a1ca72b2d0676fa659a42f91a490283eae8a98285c003206bb21c8b232cc410742f,
0xd11887c1f350deda40c04f6f8224776baa6b19d31dc0066af21dc089167db1d1e1dc006f0c518404,
0x929da7ca5c170b300097716590123485a477685c284001040a9180a001be986659a5e425c367863c,
0xa428e2d63cd11887c1f37b5431dc00558b37c8779287700227991c52dc00150a1991946a21679247,
0xfcc8308204f7069f60a03ec02e400d7006b3a09ae83e3bafc2e000a9ac674cb3001b6c18c21ddb9,
0x928b9170006c645848b82e5592ee97279f68f1452bcb8000c83093dc0e0a3aeba2ec003a5f98fe97,
0x50284758894aa7db2f171dc002845c9665c2b5182062d501d61df2aca5ae2cdbe641e414e832e156,
0x1dc77002692cc2f924e30b6c12e00014ce98fd38bf83f394a1a107726d2ab1877000ad8726028400,
0x9665c2e518180006f0c51863b1806000097716598ecc51847b1ec0072d218ecb86f9937924a7c9f9,
0x4f68f7591b2240c8fc3f9f7173209ed72ce01877001561dc7b2cdbe641e414e4a4e1f92854075860,
0xb1ec90b4a10035cb38061ec00641e414e83876d974dcda9ac0aae3b77209b1c2db24515161c7fd40,
0x72d216e63b64cb80f9e414c7b2865dd69f97ca5cb6e601852a2b6ba4f60a140008756ab654577051,
0xbec9771514d5dfc005c0025cbfa91184bdaea0a4f49bb26c70b45c0005c14b296b8606c45091477,
0x145021725d87460b26c70b45c0009777259544614d5df2d63c44a990bc1dc0060000f5171f231b5c,
0x500ad964c52f690170009a4a90b60aa9c600005c64dc1a9e0a0963cb1d1225c60982121700014d53,
0xb1dc164051b32c90b4a1001eb545d3772c082ac77074f6415314c77001cb485b98ee870f860171eb,
0x772598ed51314610f9d6aea092e29749d901ecb31dc0046d158f13d0a6079fcb8001f62be3c2cc00,
0x9a47b1823b73ac7285c154d9014c5c0003e18060000e3716c18ec2d1ec001de838760354ca125dc5,
0xaead68287b00287b1d131ec00cab296c460641c1a9ec78287700053145531800014b296c64517077,
0x9a4b90be490f82d2a6ac828a90023bb31c56f2592b48137a3c500776e47b705986a0602e4001ec08,
0x661a8180bc000b9aea0ab59c1661a86c460916c90b4bb0003e916490202fb24b9000811865920400,
0x2fc00cab2b2ec002ee3bb31bc9665c1dcad461b9501d62f1c11ee3c130292d63fa383f0827d1ec00,
0x290a38bd2d63c4f7442249b6218f7b4c6bfa8c01cc6001f350d3e7c101c027d07cc600260a5e03,
0x9fe7c0a70533611331b89023e888df7758b3300050d414e8df85d8b331c0776223340058f1a4d8cc,
0x24dfe5f8d2001f07cd4356dbd90282820cd00070c27446218f7c06e332074f48926e7dbf84233000,
0xbde1a65f67e709a80211c01faf0cd06707360003181bc001a334cc35800621867eb447d528c2543,
0xca5b1916d9408d2360292263c4f7447d8bd63e901b9b906cbf78700068cc7cd7456136330009fcd6,
0x2fe83a6cab8fdff01e8f2ac00332baae03e915c16c590cc3292d32b33000828d32e22dcb593b48bb,
0xca5b114e45b65022ae7f2cc2f358c6621b9d123c2fcaf13c00d72992ccb3000292263c4f4bda41b9,
0x91d8c151da141475345c2a4811ec9738dc5772598ed515a4c5759df330ee7a6ba828d32e22dcb4bb,
0x72df292af87907b0030c6420379138a8e4a7d05c001b16e729ca850002328dc4f02a62998b78598e,
0xaa456af5c24f47b26f082ac000b5e2af647240a90005676abd93c33a3850559476f85e2d0bbca45c,
0x1792c5345c0015651dbe178b42ef292bdf26405c3a63f11c5c0024a9b9e480ed72bc00102490f8a9,
0x63df32ae35159da91d23170d470ab7158004f64f26f081ec5c6c450ca690cab2b149ed2d1ab50d3e,
0x6c729cab2b148b4cb59b19c5e7054daddf6826771ec00709038d6b73505c000872b62da234402988,
0x982a6f85e9fcb42ef296babe2bdf2c32034e1ffa1a931607b001da78aa92cc006758863d232ac00,
0x235cbaa9925030fa4e2a4a900003ccf3561c54150006f0669665c12a3c158ab1ef448b55651c4b,
0x7d99c12c008c85683a3a1f14b70a0aadc56002271f26b9ccb391ca915a4ed95c2adc560006615856,
0x25e62996a82b84a8f0091580a12e4c8b6bed105562329cab2b148b4cb4676f947535c1ade0999dfc,
0x78a359a4b37714b828bfae83e022453180010409918bf00262aa0092bc008ca0e8eb47158009665c,
0x3163713e473d0b199a2d769e5545df3c23fbf44c3de3c3313d29b0e12c0030113a38cc002208e1da,
0x6432914db491a480bc1d9a5b17714a4e151791d677e4da7b00278c02e0970004b6f004158c683a16,
0xf89aca688cab2b148c5964b466862138671d1b68294aab1c11880098a667109738e59aa9bb3172a,
0x966629acaf02841924b31385c91c4e0020e85a3791dda18a3bb31c52bc62000970284191a49aa9b4,
0xadc620004e188c61f1c5989542bc0a2ce51138000107c716629acaf028b394462000620107c6f1c5,
0x17067179fc58a7770609adc4b000620107c7154b550af708b3ade47d94a9188001587c7154b70a0a,
0x8c862838878b4041f1bc7165998a6baa0af12a3c6d0b3d132991d8863f2acac5248d08924b4cb5ab,
0x5b99a19c574088f5148f002599730612a3cc1744621f37c1437b69004635cba4906c4e0008112c4e,
0x9fccd1e6ff5009625c008f305d101b6228ea40249fc79501dfbfccdbf807a3055ca72acac522d32d,
0x4c096fea389704410c1cc600235cba490b6c12408f1304abfb09d118825c243da8ec1c1b23c00,
0x23c578f3091288f00344620c6c1411a3a900927f25c79bf807a3055ca72acac52cb56e15cd357457,
0x643293c5ae54f0a80c8f0008f15e35026461008f0023cc244a318006e87da3897001572249b4444e,
0x9755c8926d1131b446208f9665cc184e129f37c00991b0550c408d4117b6901380023dc46ef2a,
0xabf147da0354e97d3c3c0032a149b95b8d2001c46d330ca4b4cab2b23c00100fc8be800f01aaec3c,
0xbfb45358009665cc1822115f37c27b50d5b7b6900f246924090b635b309023cd2ca5ae51d4d705b9,
0x8d413c1f0513034bfa8e60a463588f0f0001002d924d8000d2ca4559142d47a35a0013c144c0d23f,
0x8388719a2d0122b9a28874ddc6de6199669a99e578a7513abfad5c255c8926d1131b446218f0f0d8,
0x368007108f91a48cc0408d4082d2dc2ef296b9b152a035970a6ee59c184a7bf05540f118d9313800,
0x8b6900dc118d6c1360df002bfad4288b688d11887cdf050deda40d2ca5ae51dc16e590c28ee80d53,
0xd2ca455916480fa3502411b3307c14f60684c9f6fe1e0e000259973061281cc14da3da7f1e458,
0x6e5c13ad9013800a428e160269fce30001e05246926bc0243e2dacc38800382901627f09824a38e0,
0x8d42f0b649358009665cc18da368003184e37ce2382bfad4d88d413c144c1223f38cd2ca5ae51d4d,
0x20df0023cc24de3680009a2dd10d63d824c1f0638f63924578d41b35800afeb5368d6a3834c1413,
0x20b4b30bb8422fca478971ae6c5bbc294a80c4e00012c1f0607814926bfaf03e8d4242d811b3287,
0x939574e5d37726199669d808926d11a99e28eaef6dc4e9d6079fcda098df35a887108f91a48cc02f,
0x158e8001c26feb75acdb39c0091a48943608e9c2381dc9a154828b3ab00839000996c10c0e00014b,
0xc14fa0025997028afc0dc18f56c5476fa182029d641e43e000ca72acac522032d59a56748f500004,
0x283e2bfa37446218f48c765b15f32db88458b9122278cfd00290a382a9fcf8038188b2bf0840d,
0xfa07a5997016070208be7fc1f00840fd8b7440898863ebf48c765b15f32db88458b9122278cfa,
0x6fe68539544d0b3bae47944a984e49210648f07f259133e88f6d308ca432cab2b14b056db2d39ce7,
0x1602a0de7f38dd6c255a444e300259973060dc1c25cfd002a7ab00839eb538249d20b374d5439c00,
0x9f8893757a138007581256b072d8638d59a238630002a09a7f404008b22da343a160d73fc00a428e,
0x8ae6874ddc6de6199669a9ac13808f7885551b29cab2b148b4cb4673f4e305065af17d3fc7918e7f,
0x3740010463918e70027582957bb48937e7f374000240ab7063002320f04e390e8709ba39c7d82a87,
0x4467f36826090f635a8ec1f0623e46d8cdd0024b8ae0a3f400d81d37894639e7582a0755cdd444da,
0x304c0c1cff000fdd80dd52268828dd001d37726199669a99e28e14639db79d4dd82a0755eed2249b,
0x52590a0228b509000c13030041c00a41028f114a3a87022ba0a00e9650400113a38491363f40800,
0x6e88f382ac0232e210648f1131fc963e896001d677cb3789da8d4bf9f90741109ae8080fa4541000,
0xad5e270a38410008ae4788213925c26fce03e80052268539544124794620942139164902a62999c2,
0x26d11a99e236a3839db79d6ed81e7f37cd623e469202f022cc8422fa00438fc3f0f0003e9d377269,
0x9f5390ba16bf6cc7c00850e8c7cc96000491363f124000f0dd25904939574e76074ddc986659a489,
0x25800a200a9d6ed0f896044576de3b8e09015c0015f05964de15c00a428e7b42411e3f9fc0710e07,
0xa00438fc3f35800044d2ca4559300a9d6ed0f896581396dc79c1e7f04096000c885afe8ec4c6df05,
0xa440710e2fa3055ca72acac52cb56e668d31d069514070013939c799d6ed9fc3e09287022cc8422f,
0x1575224b2249b445d3771da986659a4daa9ac0ad9e501a469248f1262dd118815c96358c81d6fe,
0x382c191a87796a623c559d7292fc63cab2b14890268b466acc25c671d08e516f27b291321f25e857,
0x70aac1d0000be490b43eab069000412fe49b302d0faac18c003f47d828049a1c26fdba986659a5d3,
0xca89600055ca72acac52cb5665e8cf2580010c200c6fe2380004e59973060880f9fc7d002cc8ec08,
0x8b6871d069c007d25aba0fa4907a5c080159f4960000a104bf91abeacc8e9f4890565c259b46ef29,
0x1a70006e4907a5c080159f48e000968f0299fe7d0808ea4701aa80d0e26902a66c10702380012513,
0x26c006e8c08eefdc003f06e499f41d9701f2680041154258001d64774d4e759df30afd0fc8e6ea3b,
0x8b2ba0880e964bb0009b713302d0bbca5ae6c54a80c5364263200bb00055ca72acac522d16619dbe,
0xa389b46edba10bf99aba0ea2c0880e964cf0004101a6299aaaae1c225287a391ba10bbb6ecb0203a,
0x7e5cc5ecb26dc46ef2a6432914dae6c54a07c0007cbbc1c1f00246926f00f82bab3087089423e87,
0x7c00a41028f04c0a63f9fcf00fe070341f9f41f0023b1d1c2a9c74000cf1040698a66aaab825287,
0xae00700057b00962381f74e2b91e1607c009a14e85a47759df1d0699a41f3009ac00159701b9241d,
0x12c0046488c618d85c3c00237ae1da70a2007c0012c4e0f23701c1f768d48ae4785a1392620019c2,
0x970700622c8bf447d63c10f178ff0950d3e122ab4b4eda383c5b04b6198b7c05bc1c4e001c077630,
0x8f1434f8291212d3b68e15f077c18612d6c5a0882358d15c000367b113090f16c12d8662c5b15c00,
0x15c5b0005bc1c746c5ceca566ca9b616c0051db6a746d1d0003d5b151dbe86080a746d16c00d11f5,
0x1385bafc74964270a23c8b744138000600e8b22fd123c10c2909e7bc24441d00016c188b22f10e3f,
0x8b63cd105b000691ce6913aa9022acae9c2881d69f80e9642808a2d1380076a509462023dc226eac,
0xab09b022b4238181d22cafc57138009645bafc578b22d0e8f835c8e003448f04c8fc5715c000a027,
0xca5b151e9d6f9e46401f001cb6d966250006ea2077de241c8e0029013a3576864942518808f708e0,
0x138009a14ed4645926161040698a6607c8e1381e9702007016c1b030fe7d75a508808f708e02532a,
0x23c9672c9459b076f81ca40803d6186c48f0032aca5b151e9d6f9e46409600104858048adbf9a5e2,
0xa40188b3448f04c0a457afc5b03b099ec4407c00084c69885715c00110219ec21002599705bafeb7,
0x829e29a4049a1bf07c0013a6853b5107e45926328588e3a0e4708e0ab134022eb2cf2e9446423c1e,
0x1380007c4e6f1c59666212a3cd122d126320a062172494201f0000415a13924419888c1380007cfd,
0x98a65128f20263c9ccb3d122d93c498c8a90a07b6d329cab2b148b4cb59b19c5e2196254dc134eb7,
0x8e2161380007c4e5224b789dc9a41f0004e1f00485a20789dc9a44e0014b8589042246011bc71659,
0x8f31d0d85e0014356cfc63608901bd7198617000926bc4785b9f71dd10268b459000594145700004,
0x634282611e91608afd861424017522189c474180149cb7372952b0a4bdff4f059000d21572918800,
0x216240754322f9d6b6b04e13623515d403e46aa40590ec5ed11f78b68650d5b35c263f05c9667d,
0x3f05c9665c6342826078822bf61a7d9005d4891e9145018808711d0b7180149cb7372952b0a80c5d,
0x1e092132fe19c009d45d8f05e130290e1d677efebfc781be7d17400d11f78b22d50d5b0ec2a35c26,
0x3398ba09c6164008f05e130290e1d6bfa7d1e07b000e00be3517690a441e07306174008b22fd123c,
0x794594e4b619e101aa7539e32bbc5d926bc0fa3516e5938813a43070687bd11f78b54356c2a09901,
0x77d00bfaff072901a8589f07b003448b22d3e46a406bca41091740055d4892db76fe619966974ea6,
0x165c26e87b6fd549a2161640099669382c192490d235184d46d81d36de7539e321763c1784c0e1d6,
0xc6155850856347b0014356ded26186164003bcd4ae81f00007638ab7e81f138591f1549ae1601c00,
0xca45223c00a428e2308c00318979e8238000f4eda003c1a87ba85f5230006198b66522218002604b,
0xad03a9ee081ee850f1c3249cb7caf41ec006409c79254a0df980e9724800ca59814852001c46d198,
0x3ca629989893d5b561f78f04c458292d63f23a146360bae8080f4eda008c1408f51d566f852156be,
0x6360bae808232b41405551c526f88c0014b8587542246924049926b9b5bc9665c290a38ca357a8d9,
0x93a4f8587542246924049908f6f25929232260dc56d587de3c1303612a3f99a712389d28e35850b5,
0x6f071184bdbf8568e2bfaf0200fcc31ae909f3070406b00004991bc965e59989812a3c56df726800,
0x82ebfb005b8d67e0f9d7b5a3070ca900238582359f9069243eb588b70d8d8c1d726c00128c696432,
0x4e61081e2c8bf447d63c50d3e1323f1ae667949b6f25926036238a992430ba5da41a351ac008518d,
0xb584e0006b9a436965bc1c6490121688347582350f82db586b000980da3c56df70d800231d326a16,
0xe7080d40074ebc3e5394f6161e057991407a861001bc1c46192404138af858f2881608d6a90f82d,
0x8f3448b22d126320a1010e4fb421390e4001864e85a643c8393e4caaf0390013d5007815c3900035,
0x1ec391ac4e85804991bc964d18f1188b7440e4009393926a108b3444350fc244e0026213a599704a,
0xd11f78b6bc50d5b0982a0d501466bd1854c32dc0a08610008b70d8d90208184003c8a38d41f13800,
0x12a3c39d468c81cd122ca406a1ac0085908924049909f6f25929232b08dc13a719ac3637a658f09d,
0x2621ee4984e641acf29ac6b000a210471966d812a3c0d62dd107b00004991bc6e9b79665c3cb06,
0x6859072c9a001c46f9c151c8c003476f2592603656df78f07b9c6e984e490c07b000a313a3509c7b,
0x26df5846936360835c3a016b40f00012d5f73e850eab4269c46f947535674b09b000526b9b152853,
0x8c21773d8dceb37a488f259cb6d97e51d4d4b09b001c32309aad03a9ee85822116349a0001ca383c,
0x2383fafcb5aea20a00083b5ba8409aae03cc1b00169e026df58b68da4e1a036b435c050e40012c9b,
0x1ac7b2de1382a45924710c259972cab60980da691066656d58ba5f78f10645a351323f09c29191da,
0x9c46b0020aafdd3551da8d469aa4af0f2596f0562feba0f808914610009845a3c56df70f0000e461,
0x2fe49aa43e0b6d61ec000d83c43e2dba4370f000d1de5999bc964ae1c400012646f2597a8ae98836,
0x1c43c965bc2f456582358dc7b9989b8b686268d7aac050f000d110dc249b0022c8b43a35c9a00041,
0x288006f0c56ee3b640b90bc53aeac952938828516b86dba2ae279d3545d62e09b0006152d3974e07,
0x562c9503447d63c021d6130298feba9fe0ab59c38c1e8a14a2529386b8e5ab993324a9000534b9a8,
0x3d0b199a2d797448f1511323f79c3c0004f7108f91a4814830106666c6aa26e59260362b5188b55b,
0x8f1010e40039dda8d47b1ec0083a328dc413d24976accb24b918c2d82ad62a4000f20e8ca37768a9,
0x98a3c128610018e2ac3c001fa0e58e91c811ac3c988af2a46152d391c6071ee323a1bc9650f12a2d,
0x64193484600022da189a35eab014b30010f8b4371263c458deba46b002323a2d86f25943e2d0dd01,
0xbe490f82db582d002cab9c8c148606b9b6abaab6408f14c517909c516e8279f407a992d000180bc,
0x2f5608e2358de7e30cb3437091242d9a6a92dcb4c1c123d8120009101a49af03e22ad65308b2dc00,
0x845dd978b3002205807b002351a6a92feba0f808914610024e52d3974e07afc611ee629986b965bc,
0x2cc001ad46768841923c91e511261348e490283023506ae95b7c307c0c5a0fc47b8e80a387657d6c,
0x91e1348e4957deda401c0822fc1cfc8445a9796c774b4000611edbc6ea59971f32ce62028e7945da,
0x91a4943e1351a4776a351a43eaa6ba0241200262994af12a3c0d62d43d462d235aa4692bc0076864,
0x8b64735c9d3eccaaf04e001ea13a470dc009901282abf2ce323a2d86f1ba9665c245f32bc370c22d,
0x9b48a591637c06ec1e9005c4e00012d1dbc964ae98a66139ea0de4e04800551461c46b43ce68ca2c,
0x91d234210c9262f13abc0870516a6d1ac6ea428e034479feba0904e0013e58e11701dd8886b0009d,
0x130b28f13d29b0e138008c8e88386621e2d6f2599710f2ba62999f34f4d18f0682ca3f2b1407a8c7,
0xdc003d0a499a477966b82aba2e4aa8eecc6e808a1c5a0004e3d0a42c6668b6477a9e59ad5179e3f,
0x9f419048002fca91680098aba23e482e408b304e0004e0dc5a8c8e8198876f1ba96497a38aeae8aa,
0x9884e23dc491a48828520c08d6c6aa26e59970a22b5f35293d5015b6b868759f0abb06c0dd30fecb,
0x138007e89856039003377cdf0ce958a09c60dc000e58863c3c204120de6485a0e8ca3791c4f7685a,
0x44d2c1707ca4de9a4100688c9f460c5daeaac5a001584f9c67b44e047077c010a084f00291a40c8,
0x6e4a114de4516f627837000258f024d10470cd8863efd0dc8b0dc0016a87a30258f00c8fc4716800,
0x9f4389a5ddc5d4faf08d03000a1e8c11e3f0300c0005a32037a381134b05ca4de9a48c181cd5b9a8,
0xbb4b98eecc6dc0891648932c723c37c27446218fcdc8bce84f7cc0c04705c1c4c12010069f0bfa94,
0xd1305c1d88130488fe870fcd20427dca67f336fe0e2692302b182ab6b80c002ccb242d13c0098a66,
0x26485a0e8ca3763ac07691146c898b44f2fe6299aed030b9022459224c8eec723db70de59c2413,
0x6ed903c71580e8821cab179fa7dc5c168000240892037000a43de3f638f046c898b540298799ec2b,
0x8b43c088452ca7b11400047070427f9f41a9164918850710526b94a16a5937b05444ab7e83616800,
0x500b61aaab1385aafebb1165904f0706a7d1acab17b448b4260300046cb28b4a61e67b1ac000a05b,
0x8b280d1105c744e0014855e4b74c0c795ea9982b8c8e8b0a0e198e16dcb98d6719bc37b310c8bc57,
0x796b92a85700216290758c8049a22b6e9e57aa90b0a712e49f9244e21caaa384e000ab7e83696418,
0x269b248a0214cab08b18c0018cbfb245e000049a1e56df02168008c8e88386621dba9a097a39d3,
0xa1c66308768defd16a0ab01d317a66c0c1e926f00ea7a18c69b3008aeaac038130b291c1e7d03c5a,
0x88a3185c6b00246bc08f199b91dd902489c792a01980051d566d892198001d81e532f01b06300102,
0xb005e99abaab2c9231d3c0c1314b071ac6c23649bc06ed0c63aa8660ac005254f5a12d1b000701dd,
0x4e63a477a8570acb18b55a759e78fc4c10e3c8bf4444d8863c5a6e8c00123b45e37828b91a669,
0x9fc5a00288181ae6dada6408f14de414545a0c9e92af687457002629be1683a0a8ca3791c5e7684e,
0xaeaacb247d23300148571681e926f00b0199f4298f3446218f18c6e15c0006717064009665c0880f,
0xbc2f1078b916aba168000662f9f41703e9118c000ff03bf41e9242e0b2b80b0006e8c08ecb91a669
]

private def ch_3_2 : List Nat := [
0xa4b50867f08b0915c0015c2c40a908f00d0a67f0b0003082c168639a469a0017a442003e7d0b000,
0x8b42c1685730b06c1c13ae8b9b3008a1d132d63c0b0006e8c08ef06c1c1b076491680040a8e8f04c,
0xc2405086861680016857a406309c0e96457002ba2d4b9a1ecc02063000c208304bf8709a43815c00,
0x999517582c1251b1363c8fc290fe7f9f60715c0d169baa46900800c0023ba10b91a669ae81909ecb,
0x1d3afc144265c9f8be7595a0b000552386dc2b0000c1382b9921683a0a8ca3763a47b01da74c5e,
0x16800a20606b9b6ab59014053791389349e15c000a0228b4220002c4254e9f9d60b0000f8089144e,
0x16a88181ae6dacb6401914de4144665149ed605a000491342a8f23fc251a0fe849f44406686b2c05,
0xa8288f23f967094683f569d69fa7d81c0e06684aac440168617800539d69fa0708a5903a906e856,
0x13aa9158001a669aa44ebb6baab08c1482c169d36dc5617a8815c60a41aeaac1905e2f158001244d,
0x7584d0018e91dea76a358de640b6a915e6615856000400264615c001a42d8282d0026215a0abb42d,
0x517583944d0502c882506e88f2582c0029e279ba1244d0a82835e3f8830981c3f1c2841e0be9f54e,
0x23c9425806002358dc2d9a6a91385798aed8290391649aeaac0c08cb62ca148606c5b61b59014c51,
0x22fa00310bb080b80007a5901ad80c2629944a8f0358b7446218f48c6b1d96c134000280698ae3,
0xcaa80ca5b151dbe1b590a7853018000c2621002e060179665caec4a8f00d03c358b67fd107f0f05a,
0x2802c002640b1dad947b92e51941ba6de13916495384da405ab62e302806988188bc8f10e3f2503f,
0x64a01be3faeefd1323c035010ce8e0640023c30252e3ca89623329079906c69051d56060e98fe80,
0x22dd118863d231ac765b017002900641805e59972bb12a3c03c0d4062d9ff441fc3c03c008be80,
0x994418c80f07a599704a8f0160801c8be1005c260a1019f6bf2800dbf433a37446218f7cc762d006,
0x941b7d380f003476df514d2497f40d00006d1dea28e356de4b8acfd9414ed4534916496eaac0b262,
0x7c11144d7903c000b44015e49b26a9d21da034000ac5601a660366403e350b457aa406001da1ee51,
0x9470784dba9240a8cad80c02e03c1c07a5c03c00a40189665c12a3cc14358b68ed118863c3c7cd23,
0x39e108b22fb0ad8a002e0c249d22130f63f74d571323c1e0fe97344af03c04d11c1416001da1924b,
0x2477a8e7b08b90decc05c009900d8d47b05a47768e7b32c20dc1600016d46eb924410580003d46,
0x825c080006e81155ebf1e25c04c2c0004c0e23fbf9e71e15a0ac0040744a383c11caa8fd572c819,
0xa002014c78296fe0e0328f305065ba0b24b74c5600157568ec1bf0214c00973061e06f5684d0001e,
0xbf8380023cc15112adfad11f78b45c4045700013d8ebf0b0000ac2c29705bf8320ac0081e108b22f,
0x1304a8fdfa9ede7171f731b1d4442b0025c0e23c0ae901a8588b019064000ac2c8bc570ac0013038,
0x55c536ea80a406a06400064781a22f1a83ba402b9644a116bf04705444ab7e836064000b30715d82,
0x1a8149be9023cd218b29b1dae231476e590d18ee80d530ac0015a6f8add30641e973060701900019,
0x74d572dab4af02b970388f013c17070c911bf8ab2945dd122d068260aa7d064001e0688bc4596610,
0x5c1928cb939ec2058008d41976a4b8acef84e497f41900146550e78cac20dec9b701991a49d209f,
0x635cf3ce089082b0001e062900a8009729106026001ea795540640092748d45e505c009866605b47,
0x7e9f72615b0ac001044a8ca3cc141c11a3fa40ac2adfad11f78b45956d4399501464fc24d6c53155,
0x9e3cc1592118218b4490a2320b0005514e190a3c1c6fa00260aa590ae6207c278f30511a3f2b0ab,
0x8b6902ad017e9f71655b50e65464fc24d4c5558d70cf3822420b00051b348422fa004d0c8001901f,
0x1bca08ff071323c193445183c39b0e0c800967060c8643bc2cab04112a328f3056481c2a0460862c,
0xc95aa24ea3414608464c14b02af4431b0907c2707c000b02a8b22fa00780c95a0b00028f3411400,
0x685b1791389369e7b02b0014d51d674b02b0034705c1992e2b3f5ba84c458d42b276bb0b0268b280,
0xae621000f0ac0023c30b60438fc3fa002f9a470c14842adfad11f5c25434f84b2602b6f9cd149a8,
0xa02d810c3f8fc2e0029109a2c8bc2bcd2800b2d810c3f8fc2b0002e0c02c001da1924b9465084e45,
0x3ac2b001be734526a1a16c5e44e24da79ec0c800a002cb60430fe3f0b00092d395f1da8422f2e42c,
0xf020000840a4ab7eb447d44b1b098967091d021afc430002b0c94d51db173b2914b2a23080ab2f9,
0x55a4d7c8430022c8bc20a402c103340bc4242a629a63f768645683094650c1ed823c2b10e3cd1102,
0x1000f03c00538439884112a328f2d8070358b4ccd10ab10c000c08fb8c9672d666f8526a1b1685e4,
0x9a49672c2b072b8230526c5a155af77c80f002900ac2b0018863df07cc8d56c4d0004c11b0511400,
0x2900c8200007b0b9ba82a1391420840260aa5951b06768649465010c0f9883023c458fc4d7e836,
0xea59a10221a27b0b8008b22f7d4784f95a255d6a3a7e0a2590383200026c5e2f0b8000781c9702b,
0x1b4a7a5a5a7fc18001564a9106a1a179138981ff10c004f9c38c2857a032002900b84d7e8328402a,
0x7e843c24282622d56df50c81800049d122d10c00134687ea7b08a590605c7df090c9f5a18436ed90,
0x7d5434f84b0c92d5a0442630908000061ba080180022074eab0b8ff568fe8bc3a0625c1c057468ab,
0x614e3fc2e0818863c3c1365c7c0724087053f091ac2803c007e843080200022c8b42a964280b800,
0xa00180000f8d637cb840cd02f98a69138730c17cc1c458fecab620a84e45186ac23052181b16b82b,
0x7e6403e4692748d461374d574e6102da2faf07897018108458d41303c008fefe0c6cab62fb0fc3e,
0x8b42d0fa69d12ac6218f1ac8b5314985cc4c700b0000b13dda8d6a90b40b0000902eeda300802c00,
0x16c1a6218fa01f37c15b50dc684640044009700b06e3504c11afc0b0029102e0ab02bf04c0e8d501,
0xb1c4709033bf6c0071018b690d11887cdf07b5430600006e351edda045ba13ec0afc099881396706,
0x1da0554681e7f07e0a13c0906015002c0afd018b413d13066201c7cdf0a41437b41f002ed02287,
0xbb60aafeac07c14a400e4062dd118863df37b48b4f80b00259c18288b41cd1290621ed7cdf050c1f,
0x83090a039a389509000407448b4200018863df37b48b4f81f0004c118458f00b044158d6370343e,
0x38c24002358dc0d0fa62bb60aafeac09259c18280728ea401f0e49507c000529003a7e7595a4441f,
0x9fdd656911c13090902400232b004339e3c8282513eeda1c080cc0016c200723cafc4a37a62096e9,
0xcc15c1c1c7c29050ded054008f0299fdd656911318dac130998ae90702738cb50cc000cc208f029,
0xa002796709d14200600007dda51a07091887cc158cac039e0a55c4fbb4890227fa1c188f04805400,
0x8d40d0faed6e8c08e15a4451ac14110007b769ba5195713e0744489027059feed120100f808b02bf,
0xeaab6b94d51db9704eb640150000d0b43e06e69bb7071c1ba303058e15a46815000150470706818,
0x4f026ed02287120478f018000158d47b769ba51acc55e0702662226ed23e7b0203d34ac7a0329,
0x620ab02bf04c14069010822da398863d0d11dedc16ac0e08bba53a244130023c0e0279a7091c01a,
0xa3d4d51dce6a05179953d6cba01400404206218f1ac8b5314985c91ba51ac171c31018001da51a07,
0x9a6a9bb48f1c20aafeac038142327e149d6568899ec188f309468288e2e9a20318bc3aaac05155ae,
0x829da8d6373fdd60343e9faba424229640ea4005001d302e3f0465cbf815a44138d6370342d0fa62,
0x25ca44268bc2c037340b41d9a5daaa47013b055f11a8295aae9d603a7e04c0091a490154b5514e,
0x2358df2e037349884e0c17cb620aaeaacb902e0ac4d7e8437d63c50c4c4523f0ca8e11028c2418,
0x5f1d3022459200b8fc110440004c18769465533481dd3092cc0684dc182a8bc2c04c0098ac80241a,
0x1c0ffc155a46811000118d72e0373413a625f030304ffb63075684d46a3c10c0d0007b769ba5504f,
0x63a4706664014130365c0447b769ba5504f5f1d3022459200b0563f014008d72ecd02d1381d9a57c,
0xf33cd4540158c6218fcdd23ce597018000040287a218973d00f33cd45401c86cf012030060580f,
0x996690e23c10df78c94356c2001c0c00003ccc056298c62d8d65d2602c00ce608cde40619c601c00,
0x2083395b979d703c007dc2050d5b01c070000187a2500c05630048d216d1c04001ba6fd4803400,
0x42c3b8069142b404947529c46ecdbc298980c12001cd6b96e5c59636c1200147529b4710db62411,
0xca5bbca80f001434f9d770e3004c004e4b68427539e32bbc37b72c501e3c318294471d77eff1be7d,
0x280d000078f0c6130294471d77d05bfe7d042d1b0ee00dc5004df503c9a9eeb40ee46045cd6b96e,
0x232aa80a028006e80d986659a54855e4b03036965e26dde519c7804a1624275b04d88d40f8caaa,
0x389aad010735ae66d96ca483caaf220010000116c5c1ca589ca9bb17d4d04000735ae66d961e80f,
0x6edcb202f35ba788240a001b415411002b4af00f0472aca5b41540f001bb72c8051ef399e0904400,
0xa86a91940025df416ff028078f0c60a4990d1119f687a3813221f555410b800f268cba9811ca72a,
0x19de21a97da406503c0085875242688ae906ddbf986659a40cb05e50da59789c29d5573623519d0c,
0xa98250468704000ca72a6edcb66d9620c0f708fa3824978a13bcb1d7c9df566ff7bc0f0015792d39,
0x1574e6e019cb60942a1aabca342104400708fa3824978a1351b1d77d00bfc1ca406a8b28008469,
0x569e277d46bfd0d8b01c1aa9001c008d42f92417d22d378809b141000029044fa0436003ed30240f,
0x8b3447d63c4f84b215552228e1207eab00f001b76fe61996690d8079663c3684c0402903c11444fa,
0x10007003447dc208b5438208832e405b1cc048001304a8fe62b4c980e4ef56c8eab20b040000782a,
0x1f86c5b0829648807a8e02000b1007b794b55351925c2380128f04c04259c242a03e2c8d42308666,
0x9a42f91a4905f480f9e2b14099d6ed84c080014b53b51916497082ecb82f9a5f5021434f84bab12d,
0x38208f309130299ec096fd4bd46497080f02000986691122c0ba491ab48519e2024008d4086fe61,
0x42590a8418b266c242102000020079700c6fd4b55351925c203e3528c40b4c070000816e5905290,
0x708fa38249d81e284ce79d409000086fe619a4da37a59044fad81e2b4ce70200052d54d46de925c2,
0x8f0291300809e59c2409d46df9242a1062c99821004006fe690255792d3919f6078a1039e7502400,
0xadc3e8d4d5004000040287a218973d00f33cd4540158a630067e80bce737618040340a01e328dc43,
0x61804005bc1f1c5966629944a8f043d11f78ca2d50c20220280d608901cc7016c5494c4224970ebd,
0xa1e8862500f33cd4540158a630067e80bce737
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1199 68 0x400000000001ff80000000001bff000000000006b60100000000000000000000004000000009541400000000400000000440000000c00400484804844460028963200820000800820020820800000800000800000000110019980019998010011011100011118010001100019818100010011111101110024e200645c84923c41f8000000000000000041000000000000011002110000000110320000000001000300100442000000040000d00220002702c000000000000000000000000000000000000000000000030400200000000000000400000010c021120410400403333332db300000000240a5900082002019911196d18000000001212010cc0000000002280021456000000000200002118080c02ac0988089000820002beee7ef656001001046eaaee80020000001b9bbb3fb830a08808afbbb9b9dd804004209209229a08238228a206eccecc00888cc016440493492cd2473052850400477777773d77f000000000000000000000000000000000000000000000000000010000000000000000000000000008080000010c00000000c800800003068000002888282b8d139111999199919b9b9919391b99980900100001b9b9bc9bb91931115141995400004111999991111919811231320138b022013bb93991b935271999d4e75999841403ffffffcbf3ffffffff5d7
      ((0, Nat.shiftLeft 1 132) :: (Nat.shiftLeft 1 136, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0xbb751001665a26971e7377df0ad9c86c1ee3565a9d61a99ec0bc80613f02371707868b0a014a5350,
0x27c9fc2d0ba8cbb4410f65ad480071eaa7b98f7227c9feb67addf5da629ae279921a0bb270fc99,
0x83811ca44a09e87d5000b6af20ba79b6007d5400ad9df98a2591f52d5000996aa8381c9caab86b53,
0xd4000d57537b98f7227c9feb6d502d7addf774d35da629aa1a896272564797ec43c80601ee8b2b27,
0x6a104d4400d41c588351d526489e6277df0adabbb3ed0721b07b893996aa838129caa6aac2686a94,
0xc906da197031751d2349d2b4c4305c6699f5c572231e483c7550636725720033dcff41d0b44d1590,
0x2658ec90009826401ef20224ab483cb76c48962791247a31665a0e80ee5a71e719ce1ac6ce010cf6,
0xfc3eb4b54b76c489647a30293a355bb4995314f3606dc6d720002e0b321d54000180798f54000a7,
0xc037c784811a71a681cd5800d546d0c16dc79f19684ad40004e14894a1e769c3d42789f5c863d72,
0x7810a2750000450c6c7082861754f5b4f878351d2349d2b4c4305c67d6e1eb580001c05a9cd5c00,
0xb895bb75000278b49c836d8fbfaed769c30bb20d428c0e756c87579c67312257c783391b58a6814,
0x3087635b16a1c3610b1ed64000d02691b1e07c4211021a1f58000080f80792ac4d41ee63dc89f2d6,
0x7e87d6c0036ecad66710d35895e4ac78440865a11e4608042a1f5a0001cd5e4491e9ca300c1b54f,
0x7227fb5ab60b5c3c835abb75bc784a0d25a9c43dd5e8cd4000110219683da33579c43495c4791842,
0xa681f0428b5c8007b98f7227c9fed60b83470eedc7b5bd700037cdbb2b5a0026ad42799f42e7b98f,
0x8822799353d41c73b8c89c6cfd6b5c9e27d0fc4892a57bb6d2bf82e70ec7c831ed5821c84310ce46,
0x9a46a8c2005287d700011e46ac2a30501e07271a1e8907c2008acfd40005c9e5192628e6699adc5,
0xd228fd2501d298ed30f189e4797d0c890066699fa96caaf0882275c9c53b17f5000028052a3d7400,
0xd7287b2a1e8812dd80000f00697f5f00271c881c11ea3d78000c316d4257d768787a1d4b75171620,
0xd7f609c41ca8c28a1e1e4b5c58e5f5bb43dd7b50d8400d8273072a309828b2a878821e4b7600035d,
0xd8a278c968d8c0098adb77f620003e9e67d0b82d9fedabf6b97218f7b8d596a65d4e0e9ca1a4acd2,
0xd9220af02b9feb9720079f58fb28d23575c09a73a8c12d94005a12d4fd15d90008a12b8924739ebb,
0x63cd5d4748d274ad310c1999ad992dc00f663a2591c2907b160d40088227af19c200814fb660012b,
0xadabf720079f58f7bb650026583a72d8ea6d961a886da9aef1b39df01e799f6b6aec35919f072294,
0x1c08b39720017293650d86609903c0d765d9a20af02b9feb9720079f58f7b8350013f9a5dfd9800,
0xd568cd5e7381a82ba21a8912bd5800522fe36f68001e577d48d9c000f22793662b75e5d84000fe60,
0x936c4d9e628e5c5da3564e22591e8c39ce80a6e8d56069ceed71d4f1b497c6c97000db192edd582e,
0x4aeac3cb69001385225277dc598a9d89e2591e014aeac3cb56001dd649ee9f572b4b54b3b619903e,
0xc81722e6ca50860dac009936971639795df9343e06e79c802d2e6b950b5f182cada800a775791e01,
0x9cf56daa27989e577df59343caf02bae76ba776cb28070fa60d58001800c50a8a7876c001c506654,
0x91ec4894954e2ed1935bc786e0006ed5e479ab52256c401807b2811c83591b8007209725c0099606,
0x868c85d87400356774979e27c9fed67b9df98a3989e5f991c50b82d9346e9c6730d206b92e801874,
0x6c074935ee9f43ed48002567db243e264db4e22591e8c1d86d53c97001b07b9f49f572bb42ea0b0d,
0xd8497003597c1f525e7db27540fadd25c006c1ee9f6c9d503e936ce1d359002628e66b89e6475c97,
0x7b9b0d6c00aff61796bcb66dd0af52002719cf1f81a65d49fc25e6489d8e1ef13d8e7a7ba7db2754,
0xd6e6583a06d8d926c10bd8c0024cd5a9b1609a460c02991c200e2871fd4f7868a04425c7b63001fc,
0x357160a647d5dc5949e59341bc82042e54f5b51adb400649b042f6a00260992279898ed48079f5f0,
0x24da30111b720db800db67db243e93406794114e2ddc822591e8c3a06d53f6d001f0d6e6581b6a,
0x991c5c829cd5c5d1b40ca23630009704860d8f6d98a397169cd5e47030e853f6e06f201746da2097,
0x50b639341179720988b989f6e99357d8c00d8de57d6bfdb006a736b2e664c801bd8c0098a3989c71,
0xafe8a0185db25427baffda8df1b800321e550a628e45d89e6475e8bd646736d92b25eed640004860,
0xd7f025ca7dc01ee182739960625c008806eadabbb42cfaf5c825d48d8e719cf1f09a468182099759,
0x9ea1a886c0dac007d1f15c3590024d942bfa2840968261769486a7a13df15c05d001e57d64daff6a,
0x9176d003448604dc9b6c0013b4f8b0d1000d0b4467c00d2349d2b4c4319a67c89230884ec8900192,
0x8da458260f83134224002273ddb44d64193d0342138004104e1356513400d159fd036c725e620088,
0x629a08abd13b1e13748d274ad310c170635c44d0033d13489d034267d93d144d0036c641c979880,
0x9657dadee7d27d5c84392ad209a9486a8213a640f28c0ec6da197016c4d13400c90741380098264,
0xec6dba6865c1e013800c902ebb44e00097949d75a166182719cf1f1ee062f58e9970c8964491c5d,
0x4af64170005c807afde5949d75a166869c79c673c7e069976ba09f413a640f2dd8964491e8c10ce7,
0xb4ace13835001f0dab5b3565a996069cf160a6478943863a871fd4c71e52951e50f68aa41e117400,
0x3a14c71e7110e8611702b49f0134005293a6e4357046e4b53f9a76687ab6aedc8136be1767d5c807,
0xa2d7604c4fc7ad91125a0ac3db768c8944e0017201e4aafde508e5794ad90882ba2edd0a24689647,
0x4d84a34915a1d76174b5a769c0504e002719ccfe0518ea70ee8066d174007942395e52089d771e73,
0x705c4a4c4d9f5f0dab5b24c4e11a570884596a860ea470e04e00302c005113a4d942bfa284f08a57,
0x949c37685d71d4c1fd8e894e891c5d002739d41386b1e5d8449684f366d9c082b0f6dda322517400,
0x94051afc2b0924613f254da1fb835182348a8f49d2b4c43066165691740003c199346e0028ba29e5,
0xd74890006ec961fb835182348a8f49d2b4c43066165691d00095c5d08a930386ec81c394a547964d,
0x1740093650afc3c0ac4f01f004d8d2a1c2891874224740027490e72838970021f852e0a56082d673,
0xb4abfa4c3c7946eb7652895c3a33200604d001f07b85d12897868747942309e52a4e8b70c0e1bb20,
0x7847f4d45d0021ea2a8778428919423da711804e0012d4fe69d9ad787abbaf44e63c5d9f57201c4d,
0x13dee25e1a4d8d28529b0244e1761dd4748d274ad310c6699c200814ec5f9c4260824613800a2a87,
0x88227af6b79898ed8b679365077c3c0ae7f522b901e7db284e712933f2573e9421807b9c44d0018f,
0x145461d0008812d4fe69879f0a2b0230d9213c515185d002bcb5e20138006e44d721cbb044d0004d,
0xc55f19d0b381a985c4001807b9c5680018fda8fe001f57c1482f4004fe697c3021d18fda8890004f,
0x51a54869db71683a4d68571c35c4977c65a1284495f3582c5d00204c7c12a700ca29e153cf8c7431,
0xc78180ca938d80025f2c7d011cb5710024d9403c139cb0aeb901e7d176ca226279898e2f4fe13c74,
0x8a57a08009c6733d87653275001685c61a5184f366d91382bb762589e4491e8c530f31da7304720,
0x51889868d796a7e1284495f3582e36002d90aedd8964491e7571d4c1fe8ba0a9303c0ec827500032,
0xbb430d56750000713c749e67d518bd2261abb4d7969710b83ab308900236b3e20b5dcb9d40713e7d,
0x869719d4890003d1065ac9000c0ad27c2e00027e25f2cc8df47c65a71c4a106575320b3a09fcd6cc,
0x91e8cc9236000d935c4695d460c61ac567e811710023663a2589e47b5dcb226d90ae8cc92e036546,
0x225c4a4e3688227adecf9d44f51a1a9fa04c831f04489002d9b742b9d400b5d71b8074b642bb7625,
0x3f9c47c27da4c08b804695c311165ac549f16d4ca18d4cb00098a6989e36003677953852252879c3,
0x99c4d5005d8d9e5225385221ecb362b5eb788035001cb9d4fe01e7d7c3620022789647b5dcb63d92,
0xb82eb0fe7d7c08900220af3610185d0033cd233ed274acff4cd010cd090b429b3134000d5bd97e63,
0x3e0bcc78bc0013fb803f9e67d7382e2f6da3f8511713dd8400174894fc890003c01a4db75e5cb000,
0x2093bd90007854f4065709246822a30401c9cf1f2dcb7001c6706719cc26918208228aac1e13f14f,
0x4adb9d6ebbadb529a04fd936a4e17645752001e52f0b7d468a3036a00348d274ad310c6699c20081,
0x7d64d0ac3e9e6b9b29ce0b9683fadabb6ef1d1b92240077ecfb42c95a0bdb61ce0b8feb6aed1453d,
0xdb0004fd48881e57d64d0fa797382e0b4feb6aedae474019b9b2aef5a3520032c2276188352521e5,
0x670802093b5076c9683ddb429c58170741ec82ab2e0b7002ada260e0a35d9cea304b6d00040356ad,
0x1d1365d9152dc00795f5934febb43e0b67d9fc51ae53d4ac4f7b893bf0bcda8b7d2349d2b4c4319a,
0x7964dae42db2400b76d90b4bc00220b3ed0b2d68b61ce0bada2dd38bf42db7406b24bd3faed13c51,
0x9e6d8ae03f0fa4d264c8bb53889647a302fd54b70026263889d49df2df6101ac9b62b85a089000bc,
0xd48008220e4bad90026a53df09e07627e73c58110c036c7ad80036e1b71fb2400ab20880672ab000,
0x806c9000ef86aacab000c3cef326e8ba000b67528058f7b93dca21ad48004ad2e3261a81992ca1ee,
0x25406b12d8002c9b6060265dc9c6739f41e2f49534e698da20716cba735804e87112e8d4aac4aeab,
0xc7eca0786d01a9cb12ac6e6e8806064baac0018fca35996844ba0004f5b9172be883679a8999f6ca,
0xb66ac9e27d2666ad9ecfafa206e54c1d89f9cf1671830ca09f000bd256699aa36881c571c9977273,
0x70c2d9368cc924abb6c9b60ef8689f9eaac9f4bd256369b3037b8950009937a6aa03676e6beab000,
0x882ac9a89fd68fe27c00d9ddf936ef3baac002399a9dcd6b0fbb45127c004e14894afd87a2591247,
0x3565aa944595c46b600080606a72ad07ac90009f6e53d3be1a9ea80145f4bb66c7d63627c00afb66,
0x882ca27c008e6699aa367162071ceed6a73bb4fe0fe7d146ca4f52b019b97bac424ec9aac1eab60e,
0x247ab60eb61c681a73b6000c97609c75ed5f50b600027ed8795f5936ed3f83e0b451ae53d17006,
0x1c67d9fc51ae53d4ac5c0184f6e5ee34a27ab2bb24f6c9683db60f10a54fc581e05f202e6abb2471,
0xb689527cf19a9e57d471936ed3f82d146b9bf04f0d4003b8c8934f1001e57d64d942ed3f83e0b4ee,
0xab84792826254003f2b0ab8260965022400d4e0181a9d1c40060d88134356fe6098dbd224b77382e,
0x9dc06706069ceb9c581b09430c789f0013d4aefb6e5eebc6ef6fd4a838d59687171585226573eab0,
0x15d3b5055d474f1002a59c84695dc69cc4596a06102ad2dc005293a355b97baf19945186a0eb3497,
0x82f310c029c791d6219661198000f117ecb1653b52cb66200060984451840019861d8a4491d0005f,
0xb35433725a100e2ab5980005186a4ab34c92de0eb664491aad3fe717181bd5f519db25714a895d85,
0x96b151284011257aae1acd68082c9f002c3ae806b344ba501c0401a9ce89052ab0026c662c30184f,
0x6e7399606ab0006fdc69c6ef1e5b94f4c986a50cd4c6660002549f6fcef9aaef7a9b9661f450df1,
0x9960683a73c581b17b690c1647171e16185af0fc01aaeae425b6000128446614a4e9b9706d3c79dd,
0x4f4c927c00ab2d86fdc69c673bbc796e53d868c99427a3182581b35cac30ab0005293a6e5c1b4ddd,
0xb6000996fb7b9dda16f5886ac003376f73827dce7213a27c0027d8f64b39ceb3b41eacbc6ba6e53a,
0x8a0cb91e25d5c16716a97ab2f26b32b6006ae5e39dc2609646c782010844a1ed8002bcb340e0f689,
0x196611960010717858592ed001e309c25c888bcbe2487647a2ce703acbba0000c044c5ada000f2,
0x9685f3cad891e4a942c8d5c3d09c0ea245f0012b8069d71585225ddba2b901abc6585f428595945f,
0x3964707a9c715856590ad0199d0f4517c005293a72181619c1ab20683a736301c06f20812dac784a,
0x739c85732800199d159900195cff49ba000711c5656d80005f73981619c69c6731e58c3bd2bbee01,
0x9fee79302e7293f50a277365f27f3ccfb484745f76d97ba328667496598517c0042b406674366400,
0x819980023689de74fc9f003496598527000cf33e60586d211d6674965985214000f8ee270859e67d,
0x5bc5ad600011021a1f520027dbf83fd4000719bf9c673bbc256e53d3264aae8516621a0c0449eb2b,
0x27dd403f36ed2d4000718c6326719cd3d4ac2509a46705b930043c7ed37766881352c78131868b,
0xd8400228fab1d4220f5a000483f2aed6400d614a4e9c16e6d37766581a0e9ceda0471e120fcabb58,
0x9960683a73b6b69d6657c786203f5aa9761bbc07b10e791ce44ad313b0c5a275a00083266c7931cd,
0x8e66b2965a5293a734e1ab2cd8180aa78e10003f92b58d69bfb56b820f580014a4e9c16e6d3774c1,
0xb6a7704425c7b6a002ac7760683a73b6811c78253f2aeda8008e64c7d761002e7b55f536ca995dbf,
0xdb0003e8fc95cfc0014a4e9c8215b9bc6d3da98f255ee86897da8007076a648957ba1a9960683a73,
0x86a80cd60baac00b0eab01841b36ab0036c7d1437c65a110e2b3406b0e1aa033583b6d0026ca960e,
0xb660b9124650cff9c4c613c11d5f51b0f484749c86b319d8300a588c7988001f450df196b15112ab,
0x21728cc40063d881282596a710467650f253721ab36c301988000a87d2a59d80095f6daae6ca96ad,
0x9a9ed7aaabaac009b2a5db2d99194a6fed5bbe6a255b97b5ea3fe71621c6db40076328ca0006f5db,
0x86ac3a5006052bca2c22dc400b26064bb700024aae851dbc00b664491b579c4ffdb8007b93a4f5bf,
0xdb4004e93d6fcefb566adb66c7b5ea3e9857176edbf7104757c668c1b46d002719cc2691820dc272,
0x9cf69aac00aac6d6e6f1bbdbf52a65838d596b6db345111d2bac0713e9c56146d00006116c4a9493,
0xb9eac002571b58f64b715293a6e5c1ab2d381a73776dada71e71411614e1384006fd98b577100206,
0x5293a25db9bc753869c525585b9ca9da800da665ab2ac001bf71a71b5425da40052aab71585da8a9,
0x4e9b97bad3649dd2540063c954eb6a7b895001bfb56ef9a8956e5ed7a8ef620950004608ebcdc800,
0xb68e1aadc561759c781103ec7620007b9dd648e1002799f4830bad172942cc728214e1dc895da6ac,
0x35050ad36202eb45c838665aae0e81a73716da6175995f1e1b41164b5aab0009f1c8bea0e81a73,
0x4e87a2c10daa064ba01a700faf006b103a91ead393730026c9a0efda80052988620009f2d10bb5a,
0xced9a8f75000a609a72a8e1add4000701e9cf74001c1621bf71a719ceb8c7c4809a4610c20d4b1e,
0xd735c000370cf210cc004baad0bf21d568c89774dd67171c1105985aa5ed7ab254d61a8510195e92,
0x91cfc08b5d89535a2492d5759001bfda89837aefae3753560edb272dca578692b34833a8c1c9c673,
0x83b5c001c8215bd6e6f1b4f7363f5c52afad4c973560e969c586985d66570cf6da8eb0af01cdd273,
0x76f3ccf885b619758b48218c9ba18cb1c6571a713fc77a6b750013a6f5db21597588868858c98674,
0x20edbad991246ab5c5894373fc339c657dd185c8416406a94d5eaddc00631891fad991b76001bd,
0x642097ee49a3800de7786404c55d5e47f78001786904cde400449146c7780034267f4564da84119f,
0x50f3533844d4a5aa1ed3116bca3b484749c1646852d2f5a9181a000cf59fd037874d2441253a39a4,
0x51e91709180029486a7271a719cc4308206dc12eab5c58042f61721d54fca314289499772a96acde,
0x50cced47484749c199181ea51c2d55824680028e708b652d4e47e0c946510013b51d1fa3800a85e4,
0xddea5dca570ce461a01cdd2719ce47ab4200522581a8b9c81008a1ac7f18af26b36dea509dc6acde,
0xb4f55001c87a13a50dbf379e36adf537e6a3380091e8c0bf551e800d675cdd53dda8efdd9bfae0c9,
0xdc000d45c69c4a6cd61abc5ba13253d7000760ce33800d553a4f5bfae0c9648de7c543d64006e4e1,
0x379437c65a1284495f7091833dc000bc70b6e84c94f0b001f537e6a37c0037943a01f196ad912b35,
0xcf33e217484749c762e865db342b75001bd37dc8d54df0013a4f5bf86ab837cc9dc1926add837c00,
0x946090012c4dd1f830008260f831344d00055563dd5bd37f0b826460dc3395f2112a5a33b59c2c00,
0x7c41c9c71508010a1a090035964a5a3784a112570ce46a5209072719cc203d686a3810d731fd209c,
0xa0143dda0b95dc412271d5e51001bd37e6bbc5f56e53a4f5bfae0c9825d8339abc84de0de4650e94,
0x1d8339abc84de0de4650e947c41c9c71508010a18370033ccf885d21d8722e85899721a2178d8c,
0x55d5e47ce60020933b3dd459fd01ff6c51239990a384c338008b1d397a3c7fdff003484749c460ce,
0x33800cf75167f40399343d5ff5055e480f5001ba1324192e227fc0055d5e47d5e001ff6c4876404c,
0x480e6000ce83066cf75167f40399347fd5e8b1d34124133800d211d2706619800338f5d211d27066,
0xc2c370033dd459fd00e658f0b6e84c926916b1e439800399ba131ff641ac4d1e688a3c398005e15a,
0xae0c90df5964a5a37b7012a5750c3391a9407271080a6a1810c631f7a942770ce39b484749c19918,
0xae2d520c66000dea020bcd444969f1116a50e4000b8681ea250e6516f4df9aef17d5b94f53a6fcef,
0xbbdc704416aa6927b614c94ce000d50eaad338004f53a3bcde50c3986a21624390026bb0ded1a000,
0xa033582cce00039721ee215b9b4ec4dcc939b0ce96845db76cb6644ab54a4ba25dd0de6fca69c466,
0x9ce8b030df00143a020b633353bc30b6b21819e89d0df000ce6f5db3648565dc850d4635e5a88444,
0xdd9899b2dc78ce6001bd76ed8cf33e21597d21c8ba16219621a70df311e3b1cc99f9409d0c5818cb,
0xdcd18002211967aa72014ba0e81aabb69e3d573547400761c85893a325bfae118001ab649d83d400,
0x6e6ac1b400338df3d518215c84f53a398ef33800cdf384618fce73aced07d61857151d4f5b9d56d3,
0x2a0a49b131b66462fc24a2cdf001c67077352883ab0ce000ce20f2850b312146d3d58fdc53a529c1,
0x4ea7e502d882f576328c3b0df001bd399c837cdf0013d4e8c96fc66398006e755b4ec43398fdb493,
0x48000761c85893a868ef37a8050e0b7c6a5474002159776118000dfcf33e21748761c8ba16271a21,
0x24ca82936c9b13152ad9911bfd5c16199c5a481161614c948f1b4004f53a868ef37a8050e0b7c6a5,
0x6ff570586671692045858532523cce0006d12827dc84896a7137cf5461bd475206e755b4ec4db4ce,
0xb66447162505985aa50123d35c95ea73b2119800721b9d56d3b10ce63c939db6c9b2a55292eb6644,
0x722e8589c68855c9f94020e06c86747a037001bd338e64f53a3d61a6fdc637866a0143045f19cb6e,
0x89dcd97c950fe4ad69cad4037b340636c681b65712b721225a9c72207030b6866cf33e21518d21d8,
0x4e88f001ca79e391b4004fe6979c660027fd69ed3366917c0062c5f937610dd3f9a5ca9fded0dc00,
0xbbd180008f255c66058f6f44f1d13d50e943725a12cdf0002608246338004e95c5011c2540072dce,
0x6e73852aef474e17bb6564affce5f68133aced07179645ed6c46d1b002ae9960e47400719816fdb9,
0x3319a70b9614fc37dc84611bcf33e61981d209c71199529876291d209123855db2c8037c00cddbd,
0x3b9b946ebd46000cf33e66f482719961d8a2090e6cd6549cee0009f3ba5f509ea7868a33a710701b,
0x6e71eaec4a4065ac583d0a647a40387868fa2a1e3b800509ea7868a33a714741b385eec659263df6,
0x34a14af69ba640996a08d835e07f52460004e94a72118236714741b385ee6498fbfdf6706063bada,
0x9c41cd5e4491e9ca68409680c0a047a1f2210840001bd97e67a4c197118f13c511d3254dafc6e5ee,
0x1b97baf114536bf0d246c2812e874800091aa3b651b001cb71118605180007b33942a29e11ec00,
0x719ce6058f13d356e5ee482f1878514dafc3491b12e5aa3c4795d01100001d13d50e943725a12d35,
0xabab011e571f434ae4df00239795f57b64d942b99503e9e75f0babcb28df6388a1ee711001c460ee,
0x615180012bbee0181b16a7436716b96147d3b80063c514f6fb6e5eebbdbf52b533560e969c5614fc,
0x46095719bf9c66a0d1e5ae518001b9706ef6fd4a3b85186992a1606b6b16c883609ab9b3c7d77756,
0x3b8001461a2cd929e86581a9ac59c56169e24920000461f4ee6145171592a68653b80012e5a11e57,
0x4d400968ee3b800936b90b520001e59a9bf4e94a704ee95c454812bbee0881a73ac2da3871eb3c11,
0x9a9bf4e94a704ee12844104d591f1e64a2519135868659eaa981a73058680012bbee0181a73aa41c,
0x3b800071c64e9b97071e1901bb103a91e2505aa937c000fe790b9d0ca2c81a14237d189192079662,
0x185a789246000996fb385eedacdf0004a110df35673818eebb21a3200032083b1c83002063567a,
0x4e94a6e5c1320df81a73b6b16461c5aaf5791ce10a6bb32000615181f4b3c793506e2591ec40a518,
0x4d75c686fcc89295c5282e9e5b9706c7be98881a73d8d200024d482790f918001e5988839a9bf,
0xc86060ba65b7afbb21ee8867a1a000b1ecf0b8e1db068618c1a2e1e4d6a93ca47058680006832068,
0x321e34d42e0ce46b1c201a000b22fb33a21b3e803853500265da8c80001c7193a704680471e0c2da,
0x39400b1f21300c90c28b4f4137071e320000b83391b213d02f91d8c39433000689c67381ade19e8b,
0x6fe719cf3ccf986d209c66587629120cec83208257480b2ce54f4efddb030cc00704bfa2c130871e,
0x6058f6fd3a529eed4c977161a6152b3f36c8923291eb2dd033001206147d3f25722c781a14a4b9c6,
0x9860682d331a0001a1735349282f219c0823855db2c801a0003de0ec7a70189eeb73100f86800033,
0x95d876288b1e1126cd0e630682556271a713fc79a6ac71942eb2033001c11a1c69c6731e6cf384e5,
0x9a833723287627925562b1c3f929bf3bcc962433000336f5dbcf33e13586606d8d209c615991f4fc,
0x1d9853cf357d2a511431c732e810370003717c668806dd4040736b7af05d018db461e598a6b20d42,
0xab150dc000dea5879df1fecba2c220dc00c8e7270df4615433cdf196b3512839001c6da67395c39,
0x2f2b745186a2591247c0a81a32d9dd0e80e5c69c6730d2571da066152e3ce01cd69c7d0370603b,
0x86a2591247a3076c924a614373cd92cd4c9399e3879df1fecfa2c22316a5cb82a10000c02e00fc39,
0x13d518c420c00b3ef6d9868000406198c3bd3d518c431acfbdb66100006fe636f4064f6f2b74ef,
0x19bdbc93d1464a3bc37100001e46820cff9188bb66818864ab183fd9ae722c003121f50e8182c8b,
0x3e60ba4e81be0066f628b726178ce600192619bd99e935c4c8001c69c6730d2571008b649866fe63,
0xd271c5a93c8b5791247018f3b75851d876000e695c460d07c9c5460735791e9aa307e92b2439800,
0xa4c450c71581281be2268698c10000019bdb74856322591ddfa30e83b0e920ecb4800095c4a11836,
0x3be630dc060dc006f4d999d4650e1a35e5aa044a1125782f35398001013a501c4320e61d92097e67,
0xc219bb664489533002dd89647a30e8c924ab11b961b76b726178c400008f1018163ce64f53adbdbf,
0x52f151131e4d49689a7acaa044d4006319b1de2591c681d673045350005c599ce3bc4001a636fd8c,
0x2151291e8c8784d6cf74c924a6150e8847f6328b1f8c5a68450c4a2ca8a20025fa4c81114460c65a,
0x98e67ad9bf868e190c979d1c4818b3a60a20033ccf98660748271c1711991d987628824d406b7625,
0x2719961d8a2093501add8948544a8c8784d1b1855b87f7868b0cc006e5bdadad4d995a000a26e5bd,
0x9e27c9ff5a0b9d00b64d73669530bd0e4377693372ca25d8d96498f31062705c4c807656b3ccfb48,
0x3c01add8948591e8c8784dc903b92a5a6144a1107fc7a8b189e15d97031437000334e1489486d,
0x5d9c1438d93198cc454082ca2001da441205014631920000c9315405b5da28800c02e001c08bc876,
0x81140535c181a73c7862045abb31df44800618856661e77c4d61d8ab31854487fa2de1289200ddb3,
0x92a5a1284495ca2761ce72ed10b315069122198c62490a68f91dd40536c5839dd984900017636711,
0x66e2544800534d528a4a0200ac4298818a20022119732a70078070a2880001add89647a30e8c903b,
0x678eca322562e1e77c7fa2cc508ad0448005c131289c69cc1344a9c1528b78422b50a20001e1ca47,
0x70512c7912000f96319e3b28c8958b879df1fe8b31422b413300186625cb21ad148000188a23e58c,
0x769d84ccf96309689a7acd60431315adc314480050143318c41a133001334494050cc63106844800,
0xa620616c0016d33769c15db1e1885b000f9630e9a322562d8e8787fa2c5b08b15adc3116c0048112,
0x9f27f7c1ed949d0530760f24d24267a4c4695c45968444485b61989761ce72e265dac17ac059d243,
0x4a9ca680c0a04b96a8aa1c3d11e5778722406da10a44a406a1d52f16c00adc5d174004b53f19a78,
0xcfdc416e2762d8e8805d735cb22a5261999a4ded795f59fe5061d8acb2b99506d204079f6ca1ee71,
0x9fe4d941c4066b99506d0f18f01e7d1444f1d2cac95367b87b89a14a9a6da660824000cf33ed209c,
0x4bc0063cd9399ee768975da1a4480056ab772ce663d010022762d8e8805d735cb22a52a4ded795f5,
0x1b98ec78f84d4000d08ea988e000979f9eb4be5a35da370f2d1ba931184595d330004a11257cd60b,
0x5013387e2686946365eb68cf570e1e23a574d65a11005c786ea4e9808813a2c8e0003b1168ca4e25,
0x72cc80c5e3c5604a066d898f500022311923d5cb87ac1a2c051fe98614691a4004051272dd8b05b9,
0x110f5405b976ac1ad97672c313861ac567490cd58132a16c00501463e61acd501000d91a55aadd40,
0x63e068069d2380016dbd6fe672412d4fc669e27c9fdf07b6527414c1d83c9348e7129311a571165a,
0x739bf6198170437a9c0901440b10930140089d8b63a201748a24000239ee9949781a01a748e0027a,
0x5519434e9ce6fd86605c69c440886289298c3884b9192e3d0050012fa00400005c768d57b966,
0x8a079630050014650d3a101ce6fe286498f63221929c69c47982c4191c68c1a250883862e86878e2,
0x530760f04511a4d96844014e2171da599ce6fd9263dc670671c7b1f0de67c22045c0a27a80fca868,
0x12eb91b5c80f007b287b9c412a6819c79c16058f6fcd552879000904b53f19a789f27f7c1ed949d0,
0x5983c935ce6fd86605c1c7837a4c0fb5068d98c9b40370022762d8e8805d73652951ed7967f93650,
0xa318660625719c19c58bcb034d9935b42cf324790004a110794b53f1985c9f27f7b652741da53076,
0x5291d61d8a7b9f6bfd9b8390e675b3450a20012d4fc661727c9fded949d07694c1d9660f03b739bf,
0x9c4a26fdb95291db6ce17bb65bfe06c58920a647a40387868fa2a1e0dc00cf33e61981d209c71999,
0x5218b7b5e5ae479000bd0de5a1e62762d8e8805d73652951ed7967f936500f6b91b5c80f007b287b,
0x942b91986d7203c01c90882ca0dc7b9c72228ada6fdb95291d385eed96ff81890002789f46d27c07,
0x6e44d655c13896653076739c69c4f80f24d6183495f1e0dc620140500220175cd388007b5e59fe4d,
0x7b62591db9949d07696653076738e80f186b328c3264ac90050018e241489486d77e7c9fdd076ab6,
0x884249186850e81089e3b669f2400089647a30e8c924ab30c90dc000162727e7c9fd2d4fc5cd9ab6,
0x7388d7b43495d866654c1d9876287f0f24da2c37cb090b42c608887a4c6b5a53e4b1160dc00324c5
]

private def ch_4_1 : List Nat := [
0xcf84dd209c6173f71a710de2038a527b5e59fe4d942b91b43c01c7bb28050012d4fc66d9a7c9fe1e,
0x982648d85b1e4bd0158b9322727e7c7413f530374e94a5991a014006fdce21437000054f53a6ff3c,
0x59437001f68c1109dc350027c9fc334f1d034255b442d9902b0cc0077ec63414c5991a0cc000d433,
0xcee8941c5810564c58af81967bff6f16c00cf33e61981d209c665876283566d5043a1d6cc8e4a06b,
0xce2db1d9920d45b54037001ee24e65a9ad91d800874bf23ad003c5b63c977b85b001c1ce720ce818,
0xce467b673ab6b3bc7907064621869d5f6018bd0f4d95186917cd85b0007f4089291a8b87837cddb9,
0xcf33e6059bd209c70467666da61d8ac790e045b3b31141d99dbfed916c00cddb9ce2db1d98fbfdc1,
0x81b5e19c0095cfd46dc181b1eb685b000374c21ea2c2795cfd9185b619926e476b6c37000353045b,
0x9e1da2c7900186649b9355ee1465ab6d1d9952b0f60e9de1416c2309ed0b2a8ba240c0a692c581f,
0x2059ddc8f7c7837001b9b6c7963eff70606b6b1e1282796b160f429a2479001ee146654ae0e16e77,
0x6290e20880595412e07b0003c0dc1b070670d479cf33e2898166f48271c1665876290e209b359514,
0xc102d06c1cc6479618676e75fbc037000351edb91e6f0d7c790033ccf98166f48270e791d99d5d87,
0xd209c87a943d83570599a2d9b61d8a09c7221d0ec78621c1750cc00235d034271956ba0227d0de64,
0x2baa84870dc005283379dc85153c7a9e10de79c84070217224830b76ba6e73c4c09191b3e61981,
0x24930214009c43566d0e6cd147ed9d3de0ec88fd0dc089f47089a64c135791ce71ec009ea437b870,
0x2400079dc85153c7a8851edb96f6ee23800cf33e61981d209c7119961d8a1ec7b0008d40246c84f6,
0x1deec40e200087451fb5d649211d9954a2001866647061d8a8390e675b34509f001b96f6b6bb9df,
0x530924699b8989f218f43a9ebb764301e0e81b00a8316cb00aa609f0013638a068069d3d000c2a43,
0x3408e0008e9e27c9fc90cf33ed209ccfdc427d454f1ea214d01eed172c7b001f077ec6340910ba64,
0x8e0f50022620674abce11ded03d4000b42b990f40027c9fdd034255b442d9902b27c0072dc89f2d1,
0xdc00740d04a255ae8089f4f5b221f9d0707ba0b95f33128f5000f59930406c80c813b505cc81522,
0x1c21e81132c5dea2380023986665876289f79d457a8859c43566d0e6cd147ed9d3d679022ba0dc91,
0xba64238e2627424822661d8a9d1117adfc6cca20dc003121f9d1fc7a0e2c5e0438800618c387e8b,
0x331ed4d0ddb96f490bb9e70cc00cf33ed209ccff40704375313c1fd0279ddf9e27c9fed0b19f0,
0x5853e51d1e38800799c923934012388a4a20023c92629238005e1595811e1ec008d1228f14172437,
0x1134328007ddef7f9aa3dc00725bacc18461cca18e8bc831e8101fbd0ca0007b38923489413d400,
0x7589e6dd160025ac54448131eb981143c008a61b670f70023c01134010008d1234894e32a593de3c,
0x45c00725ba4598261d9c759b726c944df12813200769d1546aa2116000130768907400725ba6099c,
0x45c00926384d1160011645d227f8043de498e1343dc009593497a913dd22001b86dc9b7be5623934,
0x31c63001534de1418e95c7a0110ae6bd00cd4929001294c07fa2e891569da701e48c007bde67dd93,
0xcc12c9ec94c4a04c801da74551aa881540080a05a77200752c0006326cebc831e9ee04b6a07b994b,
0xd350cd399c2886a0001fd4863001fd7adf43d50f0f4dd3dcca45d16725ba6118775a314a52363463,
0x36f86b3344c007c4a8a8cf7001fa44ea3328003d5a3725e6d25160134886c940033fcf748d2b4c,
0x23a454a400cff3dd206a1a800408fd95d3009e1ea2d230006ad2b22d334d4334e671c9798882386a,
0x4a1147ec3756e4974d2c001ba131a2641247988892488000f7648ca3d5a31ab49d21ba1319079888,
0x95f3482d0c0010cd2b4c26c005195f4848800349d233dd07422207bd112c6405251c9b479ad14800,
0x205186a799f67e740d0954ea4325a44cdd83b349deda78e0668c52cfc6acf47bd209b1480012844,
0x312ca1184595c6f001211484d66d958a0729fa94810089e5d0954ea1be64c642d148006f65f99eee,
0x4410c0006f01c3f992dd3a87b00279742553a86f26a640b41cd5e47c669ca6841c925a81288032e6,
0x6c1cd5e47c669cc9204a22f4b880b07dcbc7b723ec004a8fb95cfb0033ccf996cfdc41ed9b63189,
0xc492c0003d06b15068001041ec591e0004a09c2396a8bb283d03289a769c07913001fd0d4fba982d,
0x330a29212c0005770935131aa92e114dc0061d8a289350027ebd3121540d0569d4bc00c568681038,
0x4a114458374b00091e891fd308792c3752f813190441db6a9dc6b3415415b3137659ba131a464117,
0xdd280001ca99f478d927ac1a4b0410791e96ada0a4ddcd31215604c6411b3137659ba131a464117,
0x11170019c488eb793092393448800cf5ba13128d034292d934d211289b14a0006919045d2845116,
0x204c543d3751731062adf193d0dd001286593545dc2c801b076a6b69f4cd192155170012245e31,
0x4b29c3767ec4855056471042905f161540045ef4b8855a981bc784218c55000c418ad0c784218d17,
0xbd063cf5ba1333fd0590d08a279a4b91534374006593515c630004218c42001c4a4cfb3d51395cf9,
0x9b4fb0712a3d4dd312b772d8f2925a1040a91e9b05a14aa0dd001fd78cf537522002a3a981c3ec00,
0x68d2c001f3968e34c21e282864a0009f8dd488c4bd042c781106ee937400b42ca10811c792200122,
0x82e6db9af406ca810b1e4a800431bd97e67bb8089e5d0954ea0f12c3ed2a82da3374a8374007f5f4,
0x6f529bb8ca000dd135c7181bd97e67956ee020ea0f2ca3112a7f5f43d46ad2494d21901312a000fb,
0xc884a09e5a0c0420f6d0a242347a9a3dc004aa57c884a09e5a0c0420f6d0a24c4478f7648ca68c4d,
0xf41d32800c831e81042bd12c0004a09e5aa2c3d87a894c09247a94a6a9c0204508c0cb292a00257,
0x1ecf74a917625bd97e67bba93022793e5d0342550f055180bba70b54c0924b01ba9ae97d20443f1a,
0xbb8089e5d0342550f055180bba70b54c07f24a8b02ef481315c683da241d05f19b302d43c00329c4,
0x99e550203cb287b001c41ed0f3103566dbd97e67bb8089e5d0342550f055b286015400625bd97e67,
0xaa29b8504c001fd7d0f51ab49253486404c130002d40b4c28b1fcb5002d010b223744d71c606f65f,
0x96aeeb683d4a689078600004d180bb6f6ee13257c884a969291300013097a8e0bb9af42925a2d40a,
0x220524a04c9f40899e946f4bb4304c000ca1547b31060135bd99c081304c0010c376576f72212827,
0x95592761a371204a4f15114600032282f34a9a26154007d1eb64852001e75153c7a9e12167148e46,
0x106890b01ac5ea38102c0006068dea71132a4c6996845180006f72ca83000206a00267023000f0d9,
0x25cb171206a60550014620ef4148550d25782c6a99c08c003c36655649d8181c3c786ea4c221165a,
0x1025a87b1637132ccd218193363c55001201461a64a7e101d8c5b334ce06180003112014a1a9fa74,
0xba640b0556f72c4830030cc487c081025aa503d47a890b00099c08c003cb76551546030e1fa2e7e,
0x21e2fd52130005014d4c4c12fe8b0cc000cd3a5004c9e27c9fc9f5313c1fd02249df7c0f8b42c6,
0x5db22640ba790fc5d000332211c775c166c4ca2c273042195e74c78fd3ea26990139ce9a07055,
0x18d87628872053e1a800706069cd221a40097e640fe799f4f49fdc861992385bd6e54adb2db24c60,
0x1cd3e1ec0052a654760e2342595cfd91ab010820dbc51a2e941a751a8b480649cc7b19036732e8f1,
0x9ca988d096573c4fd4d47b1ec000735ea8c2595cfd270009b6e20b894000fba8c8d3c58762881,
0xa4c51065c44db1925f512e61465a99a6c4202a5a252081ef1e096a6d78600007b9c6730800da2c7b,
0x97e675ca79a6e262367102a5a3eca41a8001803c0ae7f72186649b95cadb9e67db28933846a6f667,
0x8a19b6f61a99c55001362fe8b09c7f3065752a743f5cb471731a9c4a4c556f4550018f605b96f614,
0x3f6461087b0004a1f25a6303d3c2891a8007d1e314a7f649c81800018033774554844ca2cc152a74,
0x604627071e2d4000841fa2c1f0013a500954710c9c59b236793aa640fc9c0027c9fcf42500095f1e,
0xdbdf425cfb2920b96a6dc484102a470729b05614aa0dc001c82d5b9bc04f6498f189c1c78ca00186,
0x270001548850055000ca4e940255cb470dc1349c370006f65f99e933a8089e419710d023671c798f,
0x3f4dc3eca8270000c02110a8ba26990311e852a8374001358166c9c710ea991003f671d5e44c881f,
0x2a0004e940255cb4709c6f65f99e930f02b3a8089e67d065c4b2b193408d9c58f0636f7d09737722,
0x271f06a6314a5350e471b367514370006e572bc27dd7c4fb299263c627047b0947cab9bd71293,
0x77d457a9e1175cd22a552505527060720a8cf33e1358660596189c166587628dc95f1e3f64607c2c,
0x270006199978c6261d8a4d71920a0456e61438dd00060721c132986b691752a658189c0002c882d0,
0x48c859195b3dd3537400b23728829a48cdd002573f6462713a501c4375cbb22203113c216716246f,
0x619991f06a61d8a6314a534dc7113c48c859c46f1a8004e9c43748f619991f1876298c370824393c,
0x15000b7655019d01bd3cc01f01f0008805d7346f0002d9fde7515ea7849c128279683da2774375c8,
0xb6ef01e40619c670033ccf84d65b3f1a8547214022054001866643561d8a548821d45452d4ea70b8,
0x6299b2090e6cdfb4508e0ddc94f947504eb2e06cc135791c29a2041c5a1e15035001bd4e94a721b9,
0xcf33e13596cfc6a0dc004f123236710701bc6467cf33e13596cfc6a0d5c8500880d400619990d587,
0x5a0350002c982630fe799f42eae87c0b67f79d457a9e10d6201748ab40550ddbd4e9c8384a80b000,
0x97f49d289b6f74c6699c52871164802093b0dc0013cfe7c0aa91945785f39692812844880cab2895,
0x91a081554a1c6b003c2395c5b0c4bac64550005425f5187c55001c1805c4a70bb2eb1f15000d2364,
0x71204a731f2ec6700097d461f1a80052871838d59680fa1c2795c47918f33db1ed79c119c0078523,
0x9c479001402206c001df7c2d03fa201d36f7bb00badb9bf136aecd20dc554ca1e4557019c6a70601,
0x2fe8b270006f65f13aeed9220b42ca385681e5c463c97d46301328b1fcc15cc88002933ea5744c25,
0x8c04c2a000706069cf2006cca000273065764b513f6461a4b800348d249b6699c20082574a8000c1,
0x4c455002204f123919283faebdbdeebf1360dc550dc00b42ca385689953c2e4a82e28b3298f25f51,
0x880550002dd7e7f155c84e88f6f44e138000d467515e11b1b9b6c8852837b40a838753994ca1c604,
0x95c461e6ca1b0004e8746f65f98c5523f623f98f514aa7ce46969c47844a95e934a0fa19c00b22d7,
0x22000881c5b406cd5e7177dbd01ad652aca7202595ce13f646aaa651a46900247a33241e400a4cfa,
0x77df0d6dc376ad0aecfec7c93dbc4fc51362a1bd97c55d906a81a04534ca0014a1c4a8002d6b19df,
0x3f83703d30dbc3416cbe0dc00d5e73329457846948e46bb9286f4063f94a0d76f7b936994711a400,
0x5980fdbdc79c673c810091a06a8cf62e9320dc00517074f2ee785239196871e719cc064a2ca3d835,
0x869ee180e14dae263ebb3910bc50370020e0ddee3f98f7c2069cd3c71c370003777df070ddab40fe,
0x2f02e9f6ba13a5519db91e48872069714376f5c497c55bb98f77deeb42bb1ab640dc00528371c265,
0xbb9df70ed0aec0f1ab20d2349d289bd319a670592013ec253b27a29815cf5125c7920f8f04e0003f,
0x2ee77ed0aec6ad2349d289bd319a670592013ec253b27a2973e5c83e3c791447a605c6455001c5,
0x9558fd7c191d04fb2b204d96815f512fc9ca2d731fc5900348d274a26f4c6699c15c814ed6031c57,
0xa6c0a166d0ada2003c4e156553d04e001df515e116459002b7b5e2016c00bc2ee8805d716332e5cb,
0x5994c46859001009191b3d8bb9cd302f855001bd712670227d16e7572d8f1d05113dee6e53625e14,
0x147514acbf19c00b42bbada2003dc8bb9f03fb5b144939960ea985940055ac1c181823b6b1e19c00,
0x2e351a2e301304c0026716e7519ddf516d6bb9e12e5c8881c5386559975f066cac8057704b863e8b,
0x154f614530a50be9ccbb15c008805d716d0b2a75955df06494515c80d5e12e4e1c82657045763c97,
0x1a40015ddf7c059b02bbad9c863f5b24c519945583aa615c00516dbb593c78523919c863dee1da65,
0x3d83d81930c587f0a6891300077df0166d0b02bbad80f7235b3fa6524c5183a06a9ada4031eac023,
0x1fc29a244e0004e4e94a6e5729f467cb04c15dc11a545b6ed64f1e148e46721283f9ee3547696a65,
0xad9c83fb5b146654ae068069d13800516dbb593c78523919c84a0fe7b8d51da5a994f60f6064c316,
0x7206c3872c996ca0d60e15eaaa88fa44e570d400706069ce9d04601c81318105700057139df7c2c0,
0xbb9e148e466e5281d0fe15c00882d077d457846c138004e94a6e5729f44e8805db427577d45b59e1,
0x9194ca98f60d40048e4682067152015329ca74be15000a8c6ad234926d9a67080204734f86700145,
0x9f67572c4e15ddfd8ad01d1ee13c5108e576e4904d822aecd224e6d1513287915a2e865c07f11ca4,
0x5615f880c6b28350002c60c4d0d6795c83f981b9022674e9bd0b0000de609904c0d5bd99c5ba4c08,
0xac023132a3156710704c001c670601c7c7b2e80fa704c002d0b29df5a2ef0dc001d18f3f9927c10b,
0x46c4c000bc018356e4378804c77df0afb005a03500145bbde148e465a128af8fe3844f146684dad9,
0x9cd0b2360657d984b9e318acac643c2e6c90d4000def0d7c370013c48c8d9c5c62ed8f1453d7ba68,
0x135bf982630fe799f5bd7382eae8351f02d9fde7515e17a84c880376e53d3bc518698f64a7a71a71,
0x201fb7694c781a0741f001ce7227c13400385860dd2b4ba069849d8a27a13000394bf09e8b0dc00,
0x49c3d00264c172c20480b293e096571ccfda68550002e21e64c14812013e150000fc491226091807,
0xcf9861319671199a69876283d2081e0001a0781da247b09c1d0010212cfd96a570f427a24755d14b,
0x719c19c67307e799f48d4f05d2286f9541d07aca096571ecfd918130828b074000f35f992f06e73c,
0x6058f6fdb9982635caef9e67d0b9bd7408d9c4e1dbc1c4ae683491b408aa12cfda3f2287b5207400,
0x3fd92a95f678d5f12c006058f145bd4f43000271c89c60c3217398163dbf146634f5bd078001341d,
0x1be552501e4002512679b29ce0f25f9903071a7312f3ccf9866599961d8a0f482078006f53ddbcef,
0x9549415080ae957021c41544b0003f3be799f5461f0ed1240066d8c4403d000913f52395ebab208a,
0xf157b28a295c2512c00126609932caf08112e799f04807c0895c63ae93e21c4b0008d4f3052286f,
0x78d5f12400cf33e61981659c69c673665876283d4384b97e6399eb7022792048d4f06f13a5571094,
0x7c1a0004b6fe6098c3f9e67d1247c6f42e0b67f4f6badbe1a0c1929e9c69c6d923598b283c2ddf6,
0x33ccf996cfc1d002d00741e9184973a79c843f981bf0233ccfabaa51960bc1acfe8971a719cc0d,
0x2381d00145785ea06a204f123216717181d6fe6098c3f072799f5bda51ce0b83063deedbd1b9a01a,
0x7106bc79575a8b601400785eaa272e3b01e000b5076550f084c017502072a501d001da6cdfb451d9,
0x24b3e60586659c69c6730f5990d25761d8a21d0e07483274728a27a81b2b1041e4ca1ea2c22a680f,
0x8aa6262d8e88e4a941e50b03560c1a79ddf9e27c9fc9fb42c67c1ce8802e246609914c6ff3c1fcf8,
0x81b1a07c00868b39d01e001e31481d002528aa1c99e556f42d9813a6fc1a0000100a358ea3fd3c05,
0x7a04bb01d002e0c01720b000712930ca57404310741e07e269b5ae81083c56e51141f002819d204,
0x4e9406f65f99ec1870947364d4e14c858f824a9b0b0e6449c407e930b83295d010c4459681dc540a,
0xb664607400ce5c69c673ce83495e06cec8b4b907cd601318621a2e7c79729285619556a705807c00,
0x1d6fe6098c2e0b64d865bdb094c4f61c3e0ef869aea041f63c30928c9b9cde50c40969f19c87e,
0x85a2591c1f6fd3a6f65fb069b89c945302ca30e80ee5ab100907400982630b6195302c3a006b101f,
0x872676f53a561bf981d493e2392aba0fe790b830001e79e27c9fdf07b41a741d46eeb677c1d8a938,
0x8684900219736c1104000c21997e6399e276fe1c521ed0d5c02ba4fae5e50f400508950d4004fe2a,
0xa48169c4ff12c0098e67b05bf8708f4e9404e02c858e644a9b712930ca571143196b1502a049fb11,
0x7b41a741d46ec41125bd4f53a6fdce9801d3bc2eb0a1c86938a061612db207e2591c1a002d991246,
0x97e6399e276fe1c8ddd4701cd5726ed686d068009a6660c22a8ddd072a7c074000f5e79e27c9fdf0,
0x86a2dc795412a1d85192a6cd22ca8f0640063f5113c512fd360f4009fc41b04cd9481d0001a07619,
0x881e593650952bdae43c0227d2baca385427868a878ce9c4120329c0643d711c152a6583a069deda,
0x2703d105b469dd28adf800e3b8f60d00c00746104364e104001605e591494e5190f4008e64f7b5f5,
0xc78490014a4ac0364b10cee0680673a743d104007ba6583a0680673b6a9d1bb19c780e225b224ebb,
0x8114d048001257353604c8011942b9048b2a729b80616550120020e819b2b6a9d805363aa4d04772,
0x1a94a9a20e3565a694fc22657ac04702000ce5c1ce841712933f0121c21f899ae1040004a73c7e06,
0xcec030018fcff517bb491a8975292b9a20e354d2875a5a1cfc0a2b0104000227db9c4163f3f7bb49,
0x9cdb2d5e4739c490014a4ae0e81a73806daa746ec7803b9eeabcc480fa4d38772ab803000030f592,
0x7ba6587e266b80300003712933f012b9eeabcc070fa4d386c4dca571254d9d0f9899b200c0083a06,
0x13000810c5c831f0440ca28410027dbf9720480090e7aa0df4020000224abf841ce5c1ce803c4470,
0x9428a3384c000e17baf3bd5921973b1314a818b39ce98bb44c001c4a4e9c3f0776c841cbcea78e4d,
0x1ed7d5ea00e1a020121318f25dee00c00ce5c1ce84c07a7483a069dedaa606ec671e03848b9c25,
0x9704f0021f899ae1380052a7487e266b84c00273c7e068114d0480063f3f7bb4925eb18681cac808,
0x22e75452154002d17f5d51f4f965330ad641a8ae50631ee71500096e5c8f9f214800411d38b125,
0xa6f20c780e0604a96b160d84fcec9cbb6f313c006499f6bb4089247a30f00f84f150555f17f2c04f,
0x15000155a616d0474d909708c86d4eacde9174005f17f2c05b0033b272edbcc570004e4aca88506e,
0x85a040384a1225a9e69ba4b160d0576499f6bb4024c54b9c200968a080002a450b109acbc5d49454,
0x9c0120704c83a06b684f9dc2071293a72983f2016c8494d8ea2c6c4080004aca8805c51baa9c831e,
0x64b3b13d4a4ac5404a068043da7420000dfbe82e150007104ea4c703f0121275791c290eb2b13c00,
0xb383a06a6edaa62167146eaa720c781691c0e060f2a32886c83e030a9b9c3d00020385eebcebb,
0x8701d1b5c852019751c073542ade2000e6ed4008ce5c1ce820868700481c0f54a9d0e17babb13c03,
0x9fdf085ac1ad9ed3d24da6dcb38652079d4701760b0d9449927060418b20064008665f98e6789dbf,
0x10b1e07dae0dc1d0800007e2591c1f00062ced071845a5bc1d0014a535bd98e67872694fd2d19a7c,
0x27cb082e150001985f94a7c7404f002664f1f079e7c9feb60b82d0d24d77ec28712d172163be92,
0x4f0207c1e7752b6931df0500013e2a870579e6b85ca4a098cea50140428b050000b9d0aea4f88c57,
0x12863002664f1e7174009f0540ba1c4b45c85b6f8844b9c82000339719c1806719cf3ac7e0405266,
0x9e6b85ca4a300c988e4f750639191bb641c9c673d75a5ac04895e8b29c22b941400028a2e8709257,
0x1c001e7993cd088eba06400065bf1366098dbd4b81463f3fd45ee34b49080668aa1cb380617457,
0x32968593054092851b29dce1aec29392470300063f517b8d59ca214acd287463a1d1bd767307020,
0x99ece6f419980579e6b85c83e92a4d88e4f75020706069ceda7181c04694c78260a04ac8b160928b,
0x8685c5d8d90800081a73718596f5c4a6e93d5e472cc4695d761165a2c43ab1020000667205d8aa1c,
0xa4d7611a57364459699211062c7822000540b61c9a53f4b45f9484f2f616750390833fd25a37ba72,
0x89d033e528a89f030009994c4f1ed469f077c59931bd99ec18709472e4d4b42c85912a6dc1710b3,
0x994ef325ae06400385eedaf01080009e27d1997287267b4ace01814000148380c9f27fad820981bf,
0x87267b39bd018199f27fadac215260341bf0894a064007205d0666015e79ae17292a2393dd408268,
0x3861a899769b4d90baecc417200c00171666fc4d9801f1502d3be4d869aec527a318deb9c1f0022a,
0xcf747ce01a6e4030500c066694fd2d198bd9f27f7b6b694b66751d00b01f6f65f98e67b05bf72c70,
0xd24fecff40d289b67f4c42d0ad0db6d141400278ad8bdd999403000004028d63a8ff4f01746cf337,
0x9941f0014c599bf37a603bc3ec50e889647068006f4d997e630f09670314530e8896470640064594,
0x67f40d274bd30226842074d24459777b0190022e755f7010220017e5e9a1791cc8600408000180de,
0x49020000191730c069c03526098c639183e2641fc3b142614a994e791ce44c5f196a8612a5778351,
0x1bf98ebe860c9d45c1847260b000089bf98e188fa3c83c2200166529c098e138623e088005dd7e,
0xcfe0281a970e400d274b0b000411d3492535a42279193799ec0b166529c098e138625b7a612cbc22,
0x705c69c7400984891a57c98047982000166529c0352632ce186fa410e5e48fa3c83c4d0034ca342c,
0xaf8c9d459f705c69c7400984891a5764326011e608800080225e9b63684d6fe63afa186f8c9d459f,
0x9d16670412818e070260a5f1605a470a4200022e75506904225994a350b30e5f78fa3c83c22001bf,
0x530459685308000064206f4d998e9b5d9bf700b30794c535f196853064001721a08820180de07897,
0x41c201736b08abe3254a048cb0445ea2f203145a5b019001bf70166088006f5c498e9ba4dc011a57,
0x7041281a9705a4491cf20a5b2c58f33d84a9df1e77411af839001df87abbafc1963d92ce5c1ceb3b,
0x6b142641a00166528992cccb0e6651831439e4739131314eca24390020e0e439001a0cff4913400,
0xf918b10393bcc971a719cebec7c4806a068104b5ad2e80437a701d03b1ebd8f8265b2064009e81f,
0xac1a002694fd2d8580c720147d4bd9f6525ca4a752e0d52ce065a91373970420ce85c08a6086865,
0x5c839002b901c509e67dbf4bd0ba6e07c0065014881c8adc9407400702528de4f2b9e593620ae6b7,
0xc3c1206f208114d81adac7823a4dc41616459caf13c009343c0741f0e4bd9b83e0b679074009f6d2,
0x41c4faf6ca776700481b17b205ee0474a2b40d6c9020313c0013e1a194700481b0f7205360413c00,
0xf02d9fefd7204dce5c1ce84f882bdb28e19c01206f208114d81a0eb6b1e1f425ad44f002e36a73b,
0xb6836c786204592b28d5968d815c0012836c5836000dbb2811c82045360683adac78a9096b509400,
0x48254e148bf61634e9b0797615e04c8062045926a6ca3661e528d596a87360c253c1e0014d5b606,
0x52a1634e0683a9b0da572cc315d92b180622c6b0b10e46ba1e18e4a028479680a001c8134e170670,
0xcca9b868095dac41883a91d9272d2b891b26b87887a8609400c5f200a811a32cad5c1636dc5712a9,
0x704120700a8114d5b6068383695c25c784291357059c5aa6928580a00011b28db3625a4e0d5858d3,
0xca61a8512b094000269b85938aa45005a47b103a024002cc094aeb2b11dd0ea47d08e4d31ae02400,
0x3900900247a303bb28110969b2ceb27addd5db421434cb11ae39c25002164e0502a6c4c7817c58d1,
0xd0a1ad312b5d9ae1422491ec439c080001c0265a09416aa616a6cb34aeb27addd5db421434cb11ae,
0x9fef9022707b8e11828572e1abfd7636c080000acff41023490b1cb52a0e694a1026b17b9eb77727,
0xeacd02ab6720291370fc5a06078007749c9c2828391dac03495c2402800390e791c09002bdadc1e,
0xadac10280a0005036ec4025ae07825adac102857001c81370f7041281b570dada1bb1e0940091c79,
0xc800e001c813470704121943d078004ac574e17685a9b2c6c4025ae0282591e8c0783a9683b02800,
0xf4007767025dc104a0619436a61c51baa9c78169104209400025ae07ab67749c9c07125c0e1b9c1,
0x85938140dbb10576b81e096b6028003c89391eff0f73fc9f4907016aa457001c104872d5c16716a9,
0x2a7fbf5c81404d6a6c47041e4af0f0260183a06a75b2b686e2a71e028008681e0780002a1a2ce9b,
0xd5c231de57a728c805364c4ec6c8fa5094f358259d3337b808002062ce9809400721cbb041e0014a,
0xadabbd5e470e829cac0a002799f4bd8de6e7502e13c08882e30284e0784d6a470705c431012a4c1c,
0x4e045969d485973a6c5315c001358f4144f001c17120404a9302ad2c6c4695c45028002f5ee3866e,
0x67c298821ed0316af74904c42a2e87c7424282a402800c370f0b85900274028700280036c4695e52,
0xa4c570e4bd8de6e7503eb100a8685981012c801cd5e4491e9ca307a0ea01b35365502a18b176a592,
0x6062c8018002931275791ca3a307a0eacdc582a0a67fc5c3695e043e96d168005294d0784f705c4,
0x9684a0e8d51124764b1e0580f18aa9af61677433a6c242ceb006000a91b20a02439c0924e894c592,
0x178005094f3585c6a4c12fe87174008787fa1c5c0016d06018002570d8489ff22b683300018294fa,
0xc5c2aa303805aa98585da6d2b2cc18002470e016aa616a6cb34ace46c85d294fac56b00a82809289,
0x18f1e878626a45a000bd8de6e0f81cb105a715c40cc188132003ebdadce11783a39e5ac59b229429,
0x5d860169b20252b7122625a936484695c6231045c82b781031ca818000a3a4e99710f3282aeac048,
0x1666ec4df55d860996438985d0001283a0606018002528ddf516800062d236f680f138b1216a6cb3,
0x71693a6032a0b1ea24130c800175c807a78b04944aec4025b283a65181ee5db0136c5e0004f70418,
0xd31ae19dd541a4b17e3e8f20f17c00685b56bd1119c008ba1b8555519800641aa7e45f001c11caa4,
0x20e0f73f697491a8006c9ae83a20b9069000f20247291d31a92a93b02805a71a244895c241a000,
0xc800181ee774693c80991d313b06ab90211a33fd042c17f4208400d25c5cfe93a0a89084280c821,
0x859387d4db9b8390fac4198320844f1c1c106021001c807a7fadac108421000979c20e6c8f20f647,
0x1b9ae4c693a60f23b28204e890380004825071c5aa6014c5e8813170c8001c0180600017a1a2ce9b,
0x181ee03b3fd044dd242c722b67745fd080e001c1061c807a7c9feb6b042e776f92871e0cae48800e,
0xaa4130021a2ce9b85938199f536ca99b8390fac4038979c1c104825071c5aa60105a47ad0e703800,
0x1e286060009685c2954f058004e0db2a71e04dee777016b81280464072a904c009c07104a017141c,
0x6b8c1270bfa1c2435ab053cfa04c008781618cd6ac14f3e83200060775766b8a995e1e058d653ca5,
0xb10099b82ebe4a104f3fd07490b018775aed0b4c02000ac6b207018001c104cd30627083a060cc32,
0xd3367d0a3742ddd429c59c05b09408000085c8079280a169d40840e175c807a789f2b6b04944acbd,
0x9993c7c194c022392972024000661997e6399e276fc1a0740864594053498801ecff40d289baf54a,
0xb017238e790ba604c1bf7021e52a55a2cd53059272094bdc0e00014badc825054980ae7025502800,
0x64bf0de8a06000aeebe0ea4733838a18190012b4ba213b8180024aae9729e42e04c0088de192aba
]

private def ch_4_2 : List Nat := [
0x962428280e00019c701809010a5010001c60701b9354aa5307044d53f6cabfc4903c19002719cc18,
0x7c1457ce5a1284495c0e93dd470260151c813da9ce5c1ceb3bc790704c100fa4d188615f5d28ae5d,
0x701152a94af82427150546168029606400936e10fa790b418000621857d74a2b9765890a0a04000,
0x2b1bc5f6429606280f20078008ae175e41d0025878a3d8ee0d06c00188615f5d28ae5890a03c7dc6,
0x7222313da9ce5c1ceb3b41c180741e749039001b80f1fc81c60441952abec74e1b6a6f8180800179,
0x489e42e738346a592bf623dbc0a000088aa1c99ece865bd018390240a1400e8ddd47026015013,
0x9f42691839378a601ace86b35a00f3819b25ace88964704400928135ca799f61c145ce9a4bd6c00e,
0x91c1b000de29943a0335810f3c7db205e47894190001413da9649c69c67388f6602a694b6bbaf9f0,
0x6c9953019001c69c673028269184306684b66065ac1b6c9ae170ab64749d034ad0b4c028003a225,
0x8aa236b80a002694b6e001aceb121a0640a7c19165349d034ad0b4c02800cff41d242cd0991d31ae,
0x29d4cbd8f8c781715a47558151629c04400872cea50063fc39025b229c090001173a79ae1720f80a,
0x2410d98090022a266694b6e05300606ec40180095410026694b6e085806b10116c84b29a7a04000,
0x884c9afab87381413f39ce9c6196719cf3b0267d7c26999a2a872943fd006c809001720f84895c06,
0xced0a42508600110013a4f5bf982633be190c00e02410652237966902400141f5b3a69870100000a,
0xa272d0a417c58190021ed334287cc39fa8b09c7f95da582c140019165349cff40d289bce73ad3342,
0x72cd70eeb70504e9f897065aed086717e2e03000310c3065a53e335cd0480640082c7795e9309c0f,
0x7d1f19683910014000309a52d030107c27d85a520e407a6dc00f020532c4cff411341b14e5ad242c,
0x15c45b1206c6e9d0541d00146100250e45706c00cff41137490b34272f4cadc4e6b89719e2e17c96,
0xeaa33579ce06131e87d318ccc2e5cacd0780006ceaa301d7c0d69b973d5e738181d0027d0e407,
0xa1c2795c16a902811e4a078008802395da96b9cb3a41d968450e5f09b81e51886096cd5c89dccc1d,
0x76bdaddcb321a96499f0e767d026ed241e06cd63817307400969f19d20609673a741c8055434e1e,
0xd9dcb3226e648590e41e0815434e1ea1c2795e0b059b20500080614a5420000d638173078009fa04,
0x6cb570ace9a30160021a89820550d387a8709e5782c166c81d00014712930761a899466ba20af6b7,
0x5c83e92ac41969c02c12d5e47a30290ab170780034e1ea1f5209cc295d015ce0b0c41618a069cf19,
0xaf6b772c169f8598681600204074164e05007a060969d55201058009d1737c5e3780c2ccf2b51a8b,
0xc64fa53c1e16dd38b004148b4389ef77993905ec84a590100015526078009c27e78e1a5181d00220,
0x340086a2687d46af6b772c4f7120418a93083205521634e9ba540ba1c27036579ce0b0c757911b2,
0x36cd0b87ab7c151040d001cbcac0d0564491c2905e7fad8330d8424040d00012d5e47a30290ab17,
0xa902000257ca60b05c00dc877cd5a528412001c481293058259d0577c5e3ccd7201c3e92ac41969c,
0x72df178eb704a9303c17081a5284a9cd13812216cce9b2cc0d0020e82f335c84892a71c887e070a1,
0xa1ea409e573e83153f190782b16c7974d2514a1b389167bdde64e537b134a44040000dcfc4d25f49,
0x100d5188378ebdadc979d1c48120618a73a4c16d5e4491f20a7698c581c70e0102c2f552e334c63,
0x3603bb114f036937104d72eb78804e9f80b010001184595c0d001c57104d065cbadc0b001f09b81d,
0x342b0e6c40e81591c070033f13497d25cb78da5adc4005c3903ca3a4c070025a012789f43901c3c,
0xaddcb13dc4a4cf96c8ab3e94f024009fa0b01dc48129306de3310629d2b7c82060c69da6315c64b1,
0xd2740d2b42d300d00107cec0b000096f65f98e676fe1c50011032270685a0d4140104a95c0789a1f,
0x4e93d6fe6098e1a8a21904c300400a048006f65f98e676fe1c869400316289c1a1681403c0064594,
0x4f5ce9e6219297203c0003f424e93dd31bf73a6098e798a1ae865720f8060c00600339ce80b0340f,
0xce73a02c070000c89c1a168350104a01e570100004b3fd044dd242c6440603dbd72e1fadc060013a,
0x3749cfc0b00007cfc4dd25910113a4f5bf73a79ae172928c9010006f65f98e676fe1c5000401000,
0x100b029bd97e6399dbf87140032270685a0d414010004e93d6fe6098cef86430038100280a00191,
0x750096459402f4942f3f0300001a2a8726793e3786623928305ca7d7c009002528e5f50180002406,
0xafa23d98040025f98e670f1bf7021c0e55c7c26989c1f9b83e0b679034006440b0474901f3f01c00,
0x4028d63a8ff4f01746cf337cf747ce0030200c0124d940070240d865bd0413a4f40a08a6032418,
0x93e37865bd88e4a0c13a7c27d6fe600fc0300005d1b3ccdf3dd1f3800d916500b01f4942f3f00c00,
0xd3c05d1b3c011b900dd46ec30866636fdc0570010000100a358ff4f01746cf0046e40301a2a87267,
0x100a35
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1116 79 0x4000000000017f800000000003ff000000000000b60000800000000000000000000000000000440400400004c000400004404004004004004080440444600289732010400410010000410410000000000810030000002a282aa000288a802002282020022222802000288002a82aa08028022222200222024e200645c84923c41f8002000000000080182000000000000013000010000100110500100000001100501003010000004000000d00200402702c000000000000000000000000000001000000020000000021000000000000000000000001010c0211200000000011111125b30000000022224900104000028a2029ae98000000000a08008ac0040000004600061972000000000101000109080400ac05581990810010d3ceaaeaaede020800025dd99dc2841003cc2bbbbb3eb810410c18f7bbaaba9f822228218438e19c38c38c28c30eeeeece84550540718418e2c62cf1c71072070880877f7777f757700000000000000000000010000800000000000000000000000000000800800000000000000000000000000028200000000000020038a3444cc00030a1427ff222a22aaba0a8a898a98aa82abaaa280a20a0100090b888a88aa202033201a97004000222aaaa221baa0b822ab231001b3011020aba08039ba310139bf7d55a1a901103ffffffcbf3ffffffff517
      ((Nat.shiftLeft 1 137, 0) :: (0, Nat.shiftLeft 1 136) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x88edab70e7a694f0229b675d87cdf8725ca7d9c47383c9b57ca50b9750000040274804751d669c04,
0x725ca7d8087382b0f2755fd8050689a41c41fd8d9be9b654b9a05d6002144f94269da184616b6595,
0xadf6a043ab800078de70f1f2660080269b9828d6a075512940018b6769aa6c089b400761f37e1fe,
0xb821884da09b40071ae0a6808a6da6661e50edf60e82898a87712e00018d6a10c456907118f661e5,
0xb85aa6769aa6c087500050694719e8699987943b7d83a0a262a1dc4b8400861d3682e00026d50694,
0x6826d001d674dd5699d6002e16a8b07a29b728087c9ea0edd6001d45f6118561a6859e89dd69b6e0,
0xa6ae17c9f6022e2661e50e82898a87711d600115a6dacb88000ac3ca26e1001a668115a680084e1e,
0x85ad9b6a23b70e753d822c1d57a29b719e3021f20f0b00017d84615869a167a2775982506949b5c6,
0x6859e89c03609ce84e1e2f18d8b4b0001ca7edc97dae120dce00003739ca00c00852214f94269da1,
0x739ca7edc97d83b0f0837969c664ce511d60022a8acbc5f2227380076619750b05f5d684615869f3,
0x53da7b66da5ea0660a128561db70905f1a1655521a08f9ce24711ca439d60018384a155f61d69d9e,
0xa7262678b99f622001f451199a500062d7c80d25664ce51222000bd2127f8780064a0375a144f942,
0x84a1660e144fad96260369da1875d6000080ec3c7961e851838557d87622505c4a50ce43d8f60203,
0x292704a8ce7cc00876236859d7d1154d080650ce21de39c0ab7cc007cc03759d87e1fe729c97da22,
0x7da95205f300298a642a7f80069ca87f0a42ea6e2e8007cda77d086794a8661155f19487e73201c4,
0x626dc53d827ce18899a07cc007cdca719e379d5021d982ea1d88da1201fc7f97c681949d26b7102b,
0x6603a01e7e888008513e2f6d96257a81a2353c9067546a6c847c80880c0084a1660e144f942b66da,
0x4317f889154959d9acce0ede5a5222001f27d8087265f50d989ac0072943711c678de798a5d0f1f6,
0xa647543d8f60292a70000f1f202009a328c0029ca2475a64007943b7c80897d9e1cdf4a600062d7c,
0x719e30f1f27d8080267e980c91d50f88800889416629c729c678c3c7c8089f67e1cc730029aa3289,
0x6821c1cc0084e2a62e2a0007364a22a6a7d506996628c1cc005f10e45525674ce9ae7d001ca50d98,
0x874bda6225a51f388a9a7a1e4661f3002e074dd52f1f3001f380d838557d874bd89698a50738a9a6,
0x6503a9d295711fe001f38513e508bdb66da5ea0688edc240e75194f211f267408a6e03001838557d,
0x889d57f87300198675e588da7219f4888007a1ca719e379d45541ea21cba1e61d88c807f82a7d9a0,
0x7f8007fa1d685f47fc877f80021a947f800b5ad82c07380e12859838513e50ad9b697a81adc39d4f,
0xaa7d0021d88da10a9f27657180c00755e8729c07e5ea7996c719e379e600adf25bdfe5b97161527,
0x7f9a6791987967d8893e50948b3ce7b42c9622d2b28e6b2ce5390e34f1e40020369c4b7665f5c5f2,
0x9fa1c899a07f8009f9ca71a859f800a6915a0d945aa709cc80710a4a29265b27e001a6662837f800,
0x4d19421de3a0caba0c006f96c49a850022d8718d9f80069dd97d086794ba2a087339e37c96f5c1fe,
0xa9f27d9700e828a5662711fe0027ea0df2339ff701154d18da0c005bd70a15f97029a4556a63661,
0x19d529987943b7d83a0a287989c4a0c0084a16791847fa1d88da1765f4202836999d84d4a661e5,
0x42ecf5f953a54000edf27d96f5c03aa15f99d809a30007567e9f8006999da0e13a0c002f5a776687,
0xa15397c58c6208142ecf9f17e54e9b001f27d8085bd709fe857e5c0025159d9ac668814e67c63188,
0x2a55ab88005a96947ee10014aa25c6a240001c087d6e0001896ad48a7000a6d8159988b3d53a6c00,
0x5b68c0029ca6d707d5be5b2e19ca6470129b8d0b604a9b8966b4988b46cfb88005ed8c59ae300181,
0xa6a7052994b880084666200289a695001d9885a165611a32950f1e39dae09fee25f1824550c701f9,
0x211f27d8085bd70a15f97000978d155a98d4d0aba559ab8d0bb8a762067c5f966622cf54e8c00080,
0xa30004f9427fa8787623a0e7ea31e8729c07e5ea5b03b7c8085be7242d697f8006128c5ea0624146,
0x7d56f5c5704e5e4001be5b16e4e28c0028c84a16791e400287876235ae837a1ca701ea9c83b7c808,
0x74c007f9857921874dd5699e4001868a618a1e238b6838600084a1660a26861a0860007918461a8c,
0x809f8725e400073b32c7b35e4b21d5001d58661d60e122f4bd0017d8461568583765d5001d3755a6,
0x8194624218001d9885a19dae09fdfe7d5f95c1c0a6d1563602001be5b1fbb85c09c9fe001f27d970,
0xa31f55bd715c1397f8004fa18766216842b9dae09fdfe7c5f5205709f1f85fe02a24b97f8005e884,
0x765f4339ff7f1c07ee0563e0200287875fe7f800b5ad82c1d675800b32cd611e40ec3c78dfe61586,
0x84a16609a18a5d9649cd001cd00c0300184791fe859a176602615865c5f5a31fe001a76861d68400,
0x60e158b5da5f5ce679ce000bd755d6b30037f9d8736878767e2f21360a158857c64a24769a173400,
0x7028b76800615865c5f5a31d8001d88a9ce7380084a2760dd5000bc739d98667e5f61a679ce00192,
0xa46056c9727fa0a1f8df0429ea904084c00b3d53814006c97282ab00404011aa47f8005b16d7eee1,
0x64e208160b6c97526a448980042d165ec9aa4605921b27f9bd1f91ea78c377c38890006398a42d16,
0x84d3b595bf890a28991085ca1366cf590d9000565d5b08fe49364647aec035c1fad232028d90017b,
0x5c008701f863dc44956a5f2779a6803657a5de0682a3f110237addd0801e8c81f0480ca90d900140,
0x9e102419c43d55a450a2808006097f7e1da00183762158097d87625a51993390f769f57e5809756f,
0x614d90016c5b5fbb85c099dfb001f57e56f5c008701f84e67fa418a6316a42d109a65c315df654c1,
0x75803792ccb35840ec3c795e3365d98657d8561a0ad9e9d580461da7edf57e56f5c1c0a418d80939,
0xa0dda7029a4556a6365c65594571e4001f95b16db86679c82b7c80876800a69155296a6525c75800,
0x701234329a455695fd98a2a5d570a4808005b16db850c439707c9c033a8b7ec00766195f6118561a,
0x652772a25e5bd70a15e4001f57e570025e37029aa26991d50f6018fa4a130018b5f1fb7d5f95bd70,
0x9803c7d8c91d50f84c007a29a6614a80800611e460dd88557d87625a629480a135b16d7eee16814a,
0x1f57e5c00269a7a5e9002135c5f20ec3c795e3809c6729e680800a6294809ca701e6661c678dea,
0x7c96f0210b9c9693640060e155f61d89602669e95b1be439ca701e6719e30f1f25bc0842e725a5e6,
0xa3696b81e60016f0210b9c9697900073614754d91cecc791e68657d8461a7a6835b1e8729c07a83b,
0x791f20f02b78e679d5c65ad696010b434cc799e86b10c47cf87a0004a0f847d38575a03f55c7a000,
0x2b9ea349461b6400681c829ea001df8d5b88d8448181a056427a80052948b3ed039ad27a400729c0,
0x922e3080072de9674717a9c2809449e4a9524bb86d126ed2f8eccb84c002ba32299964be020015c,
0x9d56b5a58042d0d461e64a18184d383ed2b6e0c25299d1c5ea7a800661c280944349df308378d846,
0x18968d0fd0016c6f90b435384a0cc3f471574fd001f95b1be791f2439010ec3c0ade578dac6f667,
0x8d0252b9dd461b463a3d4e9674c4440d0de69652a79c885e076c8fd0003c0ade39d580460ae3f648,
0x25e342d1085d6c6ee484bc06258a68d237095dd091b48f613000fd7c9f65bc0978d0b5b24801896,
0x891405197434aa98d578819b8112362b8001b47e775b48f446112068d29e5e1b3aa5575d2240016f,
0x14a6a99d571154d109655bd9716b5a4fd72e137c9f50ec3c0ade35b1be9d50b60181461282b871,
0x7c8090007532e750a23b8cdc73f4005b1be42d6f7c83b0ade59d58046128308796d20676e3e054c2,
0x2980067515425946f5c29716b5a4c27c6136592f3f4a6510c2002328c425091dd8f5b484c000f009,
0x989c443901651c2972315a50b440a13080045509651c284e5c6596b4bca6510cb3f5f60ee3b8cdc7,
0x285c48c501708ae0010e455be711f1661e5974283f40030948b3ed0b48a6661e50edf27d96f0a03a,
0x5f6118561aa699e7a8ae025e33f5ac650c2971345a598675e55203b7c9f6b3ed05bc28b490b4426a,
0x14a6690e455be7d59d0217197cfd571997f5802925d7a8006a8f37f4fd0010f494f33080076619,
0x98e77a28a48a4005b1be42d164a5e45ec9a6fe2090db28a400615717d68c89c00796980edf25c624,
0x5b8a84a537a385614649144008a5f27d65e0f1e35b1be2a1299dca95a50b8a4005be299057542d69,
0x5f61d8969a7aa24661154259a651bd521e9b3ed06bec9b4acab2ce3392295c5f27d65e0f1e35b1be,
0x4dd0c3e1698a4f943e8b5ba290015f484ce5ba8b8a40047d0b434f83e000669a052937000ae60e15,
0xa528b33a29001dc6e1e045dbd6d1db7763e3720605680001d98659e8697d8b40060e159797d2a225,
0x2a4cc576890007f71ddf9a633b82710b429a9e83001ca701f95b1be791f20f1e371a29a0184762e1,
0x16f5c285a30002a277a250b4597b26a0556a205c9b2828a090d7a0400b501fe8b8df102a47f800,
0x17515a49961af7f8005b1be7eee1405295f1bd528b4a31f29783b0f0ce78d0fa2d806fe837f9fb,
0x7b46c5ee055697570d939062082daf6ca0a9601a7f800441246fc9a82da256dfeb3d581b06496c6c,
0x5de3fa48005d4568fe41190217adafb02500b831a9e900010e4052645d7c5a9bd639b852a77920b7,
0x30ddf9c63309829a9d1e001bd9209a82d306e0b77b5a2a4975a423f9c4217ac41a4000b3d5855864,
0x56a9140172281b26ba4a03aa6034178c0260e29e478006393b595bf268a289919a429200109478b9,
0xa787e7f80009838a79ae0003b3390f6025d291fe63d5c494485f2699dd1e6f648a490b4597b26a05,
0x459265a57b7268a600c963e5da46692915c7f915494b91d671814005f2056ca0a5e9406ba592deb0,
0x6018f63a5d9c4a42e6775950970ca24ce2644290a4800455235a68a6018f97671290b9572590010b,
0x9dd65898a2440a1a663f5d5765dd644ec00190217aec00b81fa9e320c5dd07699002595f16a52a8a,
0x689c875e0b6de075d63f084417ac6c001c328914a4226002921d50f6018f63a5d4953b2917c5a9bf,
0x6f5b852a8a920b77b5803258e976839a4a49dc6c5ed5a70d938820b7f86c001101b0759c62656d5d,
0x5286f771b86d1dd784250e23447800611d8a51fb7c5f57e56f5c008025e347a054ed0e405175f16a,
0x75c00a29803265d9a4a44ed0e454c23cc75572712e53b0011e12683771b86d11a915b67ac214ec00,
0x16f645f2978cc2a0a9a255e570ea760007c5f57e64802171026944ec06120968d13b001dd789b4,
0x56258a51725baa6a5c1776000021e49a5bf0f6208d076a79b36c9587ec006e234119eb089b68e1e2,
0x51e695c9b282808a925e041fe001297610b459265a57b381fb7ca5e0eca808e068cd5c1701a040ea,
0x645f2978a808e06571785e8ea55a942096e579202a4ec4011e0010b459695ecef88234100462d83d,
0x5e956209d86d1dca0d8043d20338ec579002a5fe001db8f815760005291e789dc71ddf761cb7f96f,
0x600ce43d1e001fe42d163bdfe000497ca5e20c23819dc761b4814005bd917ca5e0ec3c2a02381978,
0xf0097c9f97916c4ec000953b5b1be47848815176e1dc7f9294996f645f29783b0f0cc2a0a9a0d5e,
0x478bda1da18861d88d717d13e7f4805ea0620669111eb0a2710d431a9dfe002145f6198751e47800,
0x898009d83a89a148957d898002f6878861d5c53e9fd7a5d20a206a59f17e882ab6c1b24662600048,
0x7d5f95bc08701de6f5d709626120b47f9e59965f0e8289c435a9c317ac461122eaa089075db771c7,
0x886a85e82f4faa738876556650010b458ef3bc007d5f95bdc042d16778ec6f5009209a3b0005b1f1,
0x71ddb77c88311ed3bd6f7ca5e0ede508e0696978b3e659d841109eba0c00120b447a839862e2f41d,
0x439156f5d7815be7c511725dc245b67ae90001ca701f9791f26fa80a0000779bd75e05095176e1dc,
0x36143709c48ca5d089eb1a9e597c28360006f690915e2361eb708228c8d8001c0a01f95b280001de,
0x8c8227ac461122eaa005a41b40f9dc9d9c910a4ca480076e3e71daf7713d1de900010e455c9771b4,
0x6d13f932995f61987624a50ea5494d1b50f19980976920013e50adab7299000bda1d3e87574a5c00,
0x7aea81104d001dc575b86d1c345d1a9165d6d9eb22c309da5f7fa9b002d6b62927094150dc971ddb,
0x743e8b82c00226125c872e9b725c776ddf45cc413496986690ea767f8b497e2e0a02c07671a9c31,
0x478bd686215c53e7f57a8297707241961af7f8007965f0e83d0a02c9da349c6a7258317ae61112a8,
0x7fa760ea339a4397b496119eb08a3889aa3a6cbd5f6250b00085221a5d71a6c00064176c65889800,
0x9d8b40f9db8f9c76bddc520770b0000e8420e6458cdb471ddc13400135e2529dc1bdc971ddb77c2c,
0x13400709c48ca63089eb18c44aa04d0016c7c5f5020d8a49bd9202c70a32089eb118447b62eaa04d,
0x108417ac8b001f17d5f93b2485bd0b4596926929725dc6e1b49144d7884922d1a9d9b67ac89112a8,
0x85221a1e1e8756b3b0008168345e856e16f7c9dc9783b795c776ddf08e06220c47b65a5e2cf99676,
0x684bda1dd98757a2113e8256e22a007f2a836822ae63205c0b9251e00276b82693b0bd5f6253b000,
0x529dc1bdc777d1e5bc0842d165a57b9a43d8d0ef4a5fb3808b001f29783b7942381a33068103b11e,
0x2f57d895fe002215e9714f9fb001b86d07745e3e125af520770003e76dc70d9dc984634780022de2,
0x70a32089eb1184481a2eaa1fe7ca5e0edd86d03e772763b0421be5a814535204d0016f42d69479fb,
0x8853e5e88b000bd5f619876258903e76c6a71ddc22c00b35bd1350e6f9f17d4d80204d0004d6f88b,
0x10e4548b50dc971df676c3b795b44fe995f61987694308ce3600070a32089eb1184481a2eaa08b,
0x7c83776db47713f9345c0b0005054371ddb6d13fa657d8661d892943a9525346d2a10f600a49b0ec,
0xf8d8001f20dddb6d1dc4fe4d1704d0013b78c250b04db5ad8360ec70a32089eb1184481a2eaa1fe,
0x7b6067ec437acbd5f6a8092258b83e016903600009632089eb1184481a2eaa04d7ec052f57da4225,
0x9ec2c001c23610e455fe0948b22c0078de70f0477d9ed724437addc1a9fe000d878de70f047115f2,
0x8f87c001de75c2cb32d6b608b3b1e379c3c02447115f27b606981fb10deb5f6198757aa51401d46b,
0x771b8781b47747c71943b32800b00078de70f00911d3b7c9edb326010deb50c7c091c24f62e6bc05,
0xaa276225d000115439be7c5f5725dc6e1e2245eb125b6468d8002150b02c001d0745b822c000b1ca,
0x1a1229d98257a7ec005f583865e2001b86d1e27408f126067c9d87440045d1a6f9b67ae4511042,
0x386634120d1d8ed6cd551d8005ead9829b399400384daaf26300044968420c2718140020c71529fe,
0x46c5b692a31d800348613c20a90d2a069af5de5890c00764847d2d75b96b801fc9a6e09c42799609,
0x312695a49642e485b205001f27d43b0adbe8cdfe45cc4815eb1d9a19dae09a56b25a1e9fd3ea5e43,
0x126268d0069daa30e46f000c41bd17528491bc000e8289da71686030ce067653e5ea1e0003b7f917,
0x87846111ed81a33aa0397ee761bc006f9c97c626002057da1e8cc6f9a56b5a69742d6c9209645e38,
0x71e2676db496a387d85c1c483522380021e0e6338e000361d1771c777c760216f89a051bdf6089eb,
0x1bc00b31bd4ee8075c251bdc28c8227ac46111ed81aa87ee7610a38771b4762457c9be1dd0e1bc00,
0x3ac4d001e285287876231bed6b613eb6699719c275c258c8227ac46111ed81aa85e9d96911bb08d5,
0x535524d06d8e0000e43a8cc7700232089eb1184481a2eaa04d0143e76e3e71daf7713db653e5014b,
0x729dc75c000944d70943505c776db44fe9960e2d90cea519441b4624284d0014d5486d1890a90c00,
0x8444d002ceb3ed0622d258ce69680060de28462d135e30f0097ca600228d1d47d51a43001dd75db4,
0x42d105b2450c25d710a1962d25d6d1a0c008521f7ee43002d6b62434f942b669939e5a4ede31bc4d,
0x1103481a2eaa29e0f9db8f9d87c9f671c366bc085bddc6e1e1072835a51e9a50e0a1c46fa5d0d800,
0xa0cc425a6999828a0c0045e3412683000380183d9a51e000400765c120968d048001c28c8227ac46,
0x461283c285000085be057da835b10b5a58c9712765580512751d50a3b5345707f21669214009211e,
0xa0e1e2016c9a50b5a436000bd60dd98662da15f27d8085bc85a0d855b96c49c850002b7fa7545d80,
0x75c4db32cd6f53ba01e31bc258461a0d8d8745dc71e2677c858521fa1da11d9d90216f5c6057d9f4,
0x92cdd428ba219e50d800b5d717c9f5b65d88196e825fc374360002c0d82c001de781ca6e1dc13400,
0xc9eb278228c88500249961af1d80076e3e0d9af0d8002f5d51bc00851a1764364f9427d17a16606,
0x874867963315417a997251d9f7ddb75620772c85000ed6312d4e0ef744006cce84b4d80021a87e5c,
0x6fe88360004f9427d17a81a0a070611d9777f5fc4116c338877c9f678d6f0950b459692157b361d1,
0x5ed0b74400824e18352c410d83b6274b5cb3bdbc606284b0008752012d695ee725504c6ca048a19f,
0x82417376aaaa0da09c0081a0a3741c824765d017a95de0012cb6665b3d171c54a38a2772db98a181,
0x800274b1d15ead99960682acfb40ddb48e64a52b38060588270021a87e750a23309dde0697a90c76,
0x729c777cdd071fc1d97718000b32cd6f4366d1dc729c7899df43885616d75c5f27d42b5b16e7f0ce,
0x5dea50c9fc88c8778c86795c608c6a9cd1514003001c7725df7d81c33a497f1771d80045c7977152,
0x1be14685d909ed6b613e509f45ead9996da81a0ab70e76bd4f181c41d9dc784790711a925b66c5eb,
0xecc87d84d001b1a969fa999bb7adda3e81042e09e82c002dc5054d6a8270000322c4d75c2c84a16,
0x3a885001802926c1d8007b1f0119ed68def6ceb0a787e180006e1ee6d9eb119ed7bda314000661e5,
0x600e1460e000143505ca71dc976df66d03c78c8b60de2869d98b59d6aa3822c00854ec22c005114d,
0x4d1ac380000ec287d962002629aae0651954567a660ec001c61f07c001ca7244d7d9150adac9d534,
0x71dc9135df7d8ec4543c78d80651ac4626f4d2023154474400381456d07c3b180460e1589e566115,
0x8b57d8561a745456e1b47747c380ec50180589e5b66da5d1980b115469949d27308c538182c001ca,
0x9ce6f8c823818c46585c4687c001456e1b41f115669944f6749cc2508e068c8536591a1f00076619,
0xf1e36526f311ae072495da3d84c44819961711a0b0001f1ca71dc976ddf7d9156d03c78d944fc25,
0x425c678c09980759edff6647c001c20b1838557d87625a61981f1dd6d1454fdca71dc977df66bd15,
0x1c40b07c8757d8561a60dd9381c6424ec661e55882c001e39d009656605127b1d4e000298a5198,
0x9e8c10427075c0077e330f5d1001b8141b67ac46110347b6a868eb362d9bb10d5502d95d1b1a7dae,
0x91ddc001f07bc46778005cea5a7ea65e59b4c87eacc467ac2f9d42b7c808745d71b8628c9dc00144,
0x11d548d34740011834108307b67168c74acc42001f0778467b5a377800651a06b11d549de5d9dc,
0x78de711ded091eb10c25001dd9000978c422b4d18c042001dc7797691c42b051d63d894614035442,
0x9d47e58ab38cc380567078000101ed68c4754ac4355dc0018f62518500d511c0011c437b44300025,
0x78602b05ac549e010800118347b6b368e020017f1d275784007aec1651a05cea5a7d7902d9b0c532,
0x152b11dc1f99ba9de0001ed68eb3b107e770008757d846158698376442096328c0d177976925dc,
0x68de063d8b6250faccf60bab4b057389c00118447b60668d795e9e063d8b43eb33d82ead2bf5ce05,
0xe29d8c02504a4091e0d0244135d99a5a773d806912435bd695b10b81400b39e958d4e62a43001ed,
0x2b5e3900091080077976926057ae27101d1b059a651a05cea5a99795e8157c810af540ad2701f878,
0xa9c2eafcf92a9ff9789813c001384f4d44e000735153f178ca6c4428b69860e155f625814d18c025,
0x611f55216f5c18b5fd399998c5a92381400681a37b6c11013500046111ed819a35e94855daa66d9a,
0x9d580589e54606177e30164199240ea3e736564b0016d6117f609f59996f5a96948e27001f04d56d,
0x9d42b7c9f60216f962300701b9267f1664b000c70e5449899519a5c8fd695b10b9600051ac52a8b1,
0x18a622d5b46d3b4a74001809d42b2c5f25bd0b4418e3c53996000ac6b792cd3355db4611b60177,
0x9d630600d2462050010b4416c7d5f93c4984e690001815e2d5b46d3b4a830010b435815e1bfaa680,
0x4feccb36274ee0578dde118440d1ed818ada79a355d749d29fa0e905a65c6519592d44429061d4cb,
0xa600066db1a7e92001745cd401824b001e17b1f07799666c460d205a79b38140078545b322778400,
0x425156525ca613fb32cd5a8945a5ec7c1de1120625a839210b5b205001af92e927b1825d91a929b3,
0xa40984618a622c535547562a823258001094549425a482580042d0d60578b56d1aa6d4715c500205,
0xa7a900013fb32cd4ee2778dec7c1de118447b60668d5c55d955d25c5a5c55b1f57e56f440f125a58,
0x3a73651955729b00040356b0a600011834a7a5800205962907850945698814007b1f0778460d1b3,
0x5a9a09715c656d100290609174a10c6ce0a601a092e75a482b7d9056be4a5dd4096298a901879410,
0x55d5c5d195971697156c7d5f9258984a2c5601779aa3f199c500182431a05a95c97195b50007b113,
0x99c98b140042d105b1f17d5f9261284e5806b5bb9d62c0adc8806c5002d1b51f077846111ed819a3,
0x714007b1f077846111ed819a3a0d579d2c545594971692590b5b274002c55a65c65195430aa2c679,
0x809c50019d6aa7e715b81418245d1a6bad8b32276b8008169b4feccb353b78dc59d1824316a6525c,
0x9f8001085e6be4910800b316d611f55bd704e58c48d6a6525c9d000699a34d5ed11a05001b86d9eb,
0x1af1384e000940163925000a41769d14590d3b78c42425156bd9492e4a926a50441c069df9c0c0,
0xe9e9b3ed09ea62b26d265452b2acb970e33916942d6c70e1713a4a926416cdb215c054c23925530,
0x196759cd806568f19400659c5815486c67e13598795e7516ccb1e310ed627c9f6b36744eec80216f,
0x6bda05cd9c92a4990e9f0713b78c1903c138c04d001b81410746a746d1dd4f5766bd7981a461a033,
0x6cc085bc3ab26d29ea62b2acb6545238ce49724a5a44e42d108c4a1134004f54513690415134bd76,
0x7c80819400681a644dc581452001301944db32c7b3674b21ec7b9a6661e5521e90ed627c9f6b3ed0,
0xae1b3354f6acd184298034ddd9d4358e4004c1a86b06566290b04474c00080a586ce02001e59e83b,
0x7c9dd7440875c6e18a3275c00432c15e60a101b3771dc001a86b0654390c66290b05895e60a10140,
0x93dbf75c005cd6aa9945175dc002c6771945cea5a7ea65e59c45d2846d066cd801fa9e9d42b0a431,
0x2aa0682aa55155290e700cd74329695bc1677e40ae0f8442300519c1ba49a75185d58e559a223207,
0x8c2490946e5d518639566888c81e4f6fddc001d7661e579c650ed627c9959d65c7710e430575e570,
0x261f97916c77000b614554a43b685d329695beb93e1106716c7e69d770d12b630770007bd030f5af,
0x2ccb1ecd4ed695bec87a6cfb410bb2575b496cb2acb38ce413a49904572504e0010e43057772cc,
0x7c9f6656dd971dc1394590c5d5a56fa990b4405a9c0942a89f4049400128639396b5bb8b20172094,
0xcc4e002ccb344e5a56fb3ed08c50b442d22844e001c56c596809eb4c23975e90661e579e311943b,
0x54a43b685d5a56fa62a442d101696c7e670044534a12e1998e6723fac975559a2232076fdc893e52,
0x9aa5c1390e432ba15cad2719c0a43190098b614590eda34169ae6303e00d0816c8fc290004eb6145,
0x6cd06b685d18903ae6316bc0d9244e000507b1ee661e579db3828650ed627c9f6961eb6a195b7675,
0x5e5176ce58a62a43400081a0a111b3a9040356c4230004390cae8575e57081a0a672d8515520cddd,
0x9a9770adf6a62a40600e7953000198795e71943b589f2656dd9d66a9704e5cd6ab614554ada1748c,
0x81a0a230447adb3aec7e4618035e759a82b7c9f65bd0b5b23f0600e794d0001174a1b36025892a75,
0x4a9983852f518d232e300a4006a1ac19513661a8000d044e4b4152f651af6725c5a95290d694c179,
0x8b5aeb7a6d14948528946a04d0a4d06e11a40d79819b4774447ac250cc43371e39d422601627952d,
0x7ade39cc2214a4903aa41002eacc450001c06630148005dc174b52a8c0d213400846158698376619,
0x6fd672ec8eb012a000528ca4927c0e9ccd0000400bab3250006e1b47751a0957981a0aa94441a045,
0xba9e6a0004697981a0aa94447ac94a90123402203e409240d9cca89de8e5a5809756c42d0d64191,
0x82a4a5e5785d52671400b615290d3b78d2a6ce6582a4a6a1ada904637eb06b8000400e9cdad00040,
0x972d65a9c50017d8661d89624681c5b5acc615717d5845b16e4e1c5001aeb32cd6113b78ecf4a9b3,
0x4e4e50016c5b9383900053d3e50accb1ecd612c8b3ec9b4188b2ad2b2ce3390e54f0e3000bd71429,
0x829784996c5d5f99124a26daf405dc0010c44cbc75c006819844d3c002d6b3185610e47d5715c16f,
0xb35844ede3b3ed0b49dc5e570829f27d65e6ccce5b0aa4aee14a5b2a2dbf2a62085d7b8040045db3,
0x6028a8e40059d876410b458b65ed4759c004ae0242d0d645bf59cbb23ac059c002d97b58202002cc,
0x9316c59de48e4006d0dc7764600173a96a44a8126509d8c82203ddd926400fc0e8b9675b25497406,
0x96c5792418a904007e2e92c0090c944ede38e50e44d22484572a9989265e5dd401e0d7aec7eb1246,
0x6fc2f4524f989a570d4756d8a92c002762e0481fa901f00269984c90e89d43d2d1d4e11fa71a9c2f,
0x62a740013b5bde392d6942d105b1f99524c019ed104d607e702a02327e2e04c12926a45d42ead6a7,
0x1fa390011a40d7981a0a6bc447ae394f1d723cb45cd52514831fdf27da4b0213c002ceb3d8758d4e,
0x5bdaf929ae039949b20e6010f338dd7d9dd060d44107e349dfa9cc00be69931695b10b4f000a7ab0,
0x17d78a198762589294806d89d13c6e1b39960a549456a179445738e4462ddeba90101525e41408,
0x99a5d4e5694427a9306635c654b9b16eea685c10721c3a112e00029651c64c1016be7a000ef49a4b,
0x510380002504a5ba90d54611b35dbb001b86ce0a54a587ad79431285cd809d42b7c9f65be4b5b18e,
0x709c776ddf0fc1c92438794658c5626540d9a838001bb8ca2e0344074438a90171526f4bd34654cb,
0x7c9f677d6c96c085bcc042c575a6499a41827c00794650ec1b175df6552f3027019c9f8c49f001c6,
0x5a48c51940b684d7c6dd5b27942d6f13400549450e08c27c544bc78aec7e4618035e759302b0cc2d,
0x2740042d0d641816fd2b582a92edb286c68001b41a24677425088338c8529d49d70a49589e5970d0,
0x5149f0a594719c271ddf9701c5a649274177c5f65b03b79468662404bd343684d002338bd620366a,
0x7c9f61e2bb0216f1f918600d79d64c0cd6c96d0b15caa5a6499c26965418196a407c400e00013552,
0xacc4d5b254930060be661a00042d165c98c2d956134005cea56c44d6808f2d0bc549454bc381fc83,
0x274001fd6c136c4acc7e274009524c35d181fab3478068c25c0307f0011375eba150782311b5d07e,
0xb76759884e0e0006c4a532aa55d2b8274bcb04d54618035e75930337756c34d0b429691d65c51195,
0x13800b60b04b90345daf5e606828447ac3843a467195251429335f27d8085bc9d44c68794655883a
]

private def ch_5_1 : List Nat := [
0x13b78c38b3584b3ed0b484e5c1dc365f89b438001f27d42b5b275b8580971386558c9e50b434a9,
0x6e258549451d1016bd30929955dd44196981d6a44d0541a00038cbd1bede60dd98662d0e2cc9d038,
0x60e144f9cd5ea0a6cc9d001d94a1a1851d58b5809d42b7c868b31845a96f49a665b068002d8751b3,
0x84903860907ca465c15227c008657d38e216097c43068002118561a0e18245d0c5cc9d864680e000,
0x8a300e40035c4148aae6c4d0002a5a91b10b922a9c782c000850e34f9cd5f17a81a0a4390c6cd82,
0x340395b24c66113b05357804015c007910b459695c97b9de69a46ab51c0c059b76fd9f2d9ed93c39,
0x61ed258ed362ad515c004ede315caa71a5e1da6c8ac085bdaf91a49549455dc0e334747da71324b0,
0x94da00050778b00017c4390c4857981a0a600447acb0805b340c5715c003662b2c00015eceb3ed0,
0x6e20a14d7a1d940181c678e7b024e30010336acc4ede371a1c141de368007ccb0729c2516326d1dd,
0x6d5c385d35000d938e2a739a04b80000dd338c004390c648f93dc0343d13658da38cd974cda001b3,
0x9b1807f67866590002b41e0d7a890f1f8dd77504350d7002ceb3ed07a578b4926539515ed7e4426c,
0x19262e015cd45a90540425e021354ed6f78e4b5b19003a4a8fe446bc2047909414ca2b63003800,
0x6cdb8829a85e9408e4462ddeb03803661f01f1c247a3d729c678d45b313b038000944378e320891e,
0x1dd6d145729c777e3d0704481a495e17542dbb002ccb1ecd1f2c86d4002c1ec2c0008a4511f000,
0x775b4514e8729c73fdf65023d37d04420c931e33038000951e7ac46112068baa814c3e97a3e015d3,
0x1f1371410c3dcb06ce0a5e940180e80014150cea368003692e0390345daf648f73b8032c1c26d5d3,
0x438f9038002f46f60e2489694038dab32c7b36c8b3ce8364e34b9924300e000e864984770e800003,
0x81053829296c8a9458e80010e430f92740003a144f942a1da784a16624e77d09d00c86795174dcba,
0x4dd2e6825e6607c7a4b0771b3828531f0007368769c4b38a169c94a7a560131e3b49947719f990f9,
0x27548668ff0000eb5accb1d855c5f5b3586b216c5bacfb400343d205a57b2759a3a2147562560e24,
0x13ed84f53fb64eb5004f002cc6d53b78c507b1f08144f5210e6684f002d65c5f56d56e141ec43e05,
0x13d9262d174313d522cc6e186680b74ede3821c6404b470a2e0965004e0a5e9408e44f00003660ff,
0x3e2e05a669059df054c39584f0019262d174313db31b84decd8206c8a5d4000d94b8e34319258000,
0x3fd80a50dab31b54ecb0141f081446112065217a6a99b501ffa9e39261f27d42e2cc3b0696cac671,
0x3fc0043cb35c56e7d4ba001427d0ba794862cc00a1e14895838916013dd400d374390c274f743d13,
0x8586f851cd69cba274ff00d925f1174f6cc6e18461a084f9f45e8ce7ca57a31777f44f0019a68148,
0xaa1e0002cc6116d5be8a5a96948dde002d6619860018f582d6619d40013e7f6d95b6d8580001f04f,
0x1f3831b86ce0e6a0dd111ddb04d43e9043e80066196454f6ab9a378145109f3001b86d9eb25044,
0x468fa001c4725456e11a6d9eb1106baa28e18c63001116c4fa725456d9eb1a87b45668719e30247b,
0x661a0650fa514266ce4a6bd0542596108260011aaf5b165842a96a6424109c026301df098006e1e0,
0x7c9f6021de50463365ce1cc630007b5cc6309a0c6e1b3839a8928446bea415105425b13dab418c00,
0x502bf1f8dd775043507b000b07c1b3111a8afc7b000d938c730019263d895d98b43d86a514033875,
0xb07b00050180f76607b4dc7b000b06ce0a5e94018060001116c6051ecf36610f5299ba82a75e82e,
0x5b96c2a1205c8c0661a64dd5c3dd116c6a5a9810300002c1ec6ce0a6c410a98c0002941edb5b60da,
0xc503021586983a42196999d5ad4a661e50ed627ca665bd6e5b127300005f5e28661d5c5f58925e,
0x5c43a76676684c0000bd3e8c030000618e3394e3002118957d3e800619845b5f55c56f5c13938c00,
0x10b43578331546065e2aca95795e0017b5c95439400b3cc08528788e906999d529987943b7c9f6,
0x6f0ef7dd0e67da93f2886a4005e18155154002bfac4715c95f552836a516811bc7cc003fce5ac586,
0x118347b48daf0f0afd153e5f8001a93889d5219d2c1ec7c0f066c460d1edaf08d6a40039155674b0,
0x674702c1ec7c19b118240d1ed98ddd235062d62e1895f652b17cd72591a9000e25219d2c1ec7c19b,
0x3962b001a1766095c5f27d49022a060ec847956e5b2a8801fc579868565c0ae7599d54459a97e155,
0x6759a7b1f0ab59b11034818e5a9d0b5522b001555659d66890819ec7c19b118347b6a768d54ab50b,
0x7d49839400389ac522ad674e57b1f0454448195442d105b1f52610c48cf13c4005c5f55b22b38948,
0x6a6119dae09ca2b766213c5555659d669ec7c11566c46110347b60668da4552adaf0e53550bafd6c,
0x66ea70b87eafd04375dd350c0001ec7c11566c443e6a7afc2e5640069a057b0f100214a1e1d88d6b,
0xb3185b5ecd4ede338c03140c0b64e52f4fa3c54855daa766095c5837d6155b97d3fdfc875593dd11,
0xee3a394003dcf33f5117f16c66cce7caa75bc2e42d16ac57b5c94767cb67ddef6f1b7560e5002d6,
0x67cb67ddef6f1b7560ea001aa13cea394b07b1f04555966c4443dffa9cf20b8feafd08260ee7c8c3,
0x5ea06828447c19d6615c664a8978760216f7f1fd1d56c9a10b4597b3a9b27de2067dbfa20e500147,
0x1549c502bf1b47e774d4410f2001ee489b38297a5020d1adeb1f878a9cf20013f520ffb313b39557,
0x87624a50e5181984dd4a674f213c7b18000571992a25e1d8087f0759a00978cf266db1a9ea1a802e,
0x1ed114897981878352a74107e1ec0066db1a9ea1a802e1f89c412bf3507b00003140f10a57d78a19,
0xa802e5e6c1afc4439400699985298b6755c664a897876021fc7f5211d56d9a152025e31ac6d7addd,
0x1ec004317610accb35845b5f55becf48e3f77972602a59757a085eb502b41e0f20014510842002a7,
0x1ec006d9eb118447b6a868c2e252a766ce50007b44d15815b13959b529963c97981a0a111b3b0494,
0x41c456bc450007b6e0e54451341d925e606699986bdb477444919eb5704378d0e4946d5d9409245f,
0x925af098005a9de9dc763f400415af3c8f20004f18cf3001c56bacc5d93b78e4a4a9b33c8006e1e0,
0x3ccf26c596a96a65e5ad0425e09a0145d459d1b34ede3929af404ca344ad8c026000fd0984206909,
0x9d16f5b10b458ef80842002014d64c5bd6c92c42000295f5e28661d892941ed9a681375cd9865045,
0x6ce0a9297a5d9408e53c2dd4a11400a96a65e979041408320e979b3111eb8e4d72dd4a109768fd6d,
0x7c9f5b35845a93b5b1e3978ce20ecf4aca843db29dd801ed91a2565435fa64cef0010ba457b1ec00,
0x52854108001160c5e60a3bd769241c064f29d13b78c1303e30114005c16d7d4f20013c52941b3049,
0xa92736be4954a74030784ede3a800f14845001735f0426c4456bd0541db3829a85e9408e4462dea4,
0x458dd7757b5c8d451d042d87eaccb600113445225e4bc81a0a528447adb329d3c150a341c945d8f2,
0x7b6492e0fd43cc98cc149c00c02a32250001d4dd9c6470bcfd000bc29ca397a6c6416f6016c43d0b,
0x294ca346302d8005e4f281a0aa96a0515529d141111eb6cd3b78cb6456c12a85e334a5329f610094,
0xa90d15b5f5975de60094001459d13b78cb6308ce7c9f60216f318c8744149a5690190b9116c34400,
0x580044136490f42b000340399316c0e4005d8948320e6ce0a111a89297ab05408e4be5285428cac,
0x54a743345e329f27d93b78e490216f324a52a9771d8399c4750596942cac63816002699dc1603230,
0xe400115b12510c4850e5e60682980a94447adb340daf05941b32cd5c1f5b3d6c5c8f80580080545,
0x61d725e1232b0005bd6c5a50b25000430574850e5e6a50e54d2a07611400b32cd5c1f5b3d6c5c8f8,
0xa74783440061d725e12334000664a88365e1d87e0210f7f6a7338d27d9df1e0c8ad0149a494b3acf,
0x5eac1500d135d452b14d28e6c9880b1051e91c11179e39380902c00b32cd5b6cf8fcd035cd7002ae,
0x61ed258ed362ad535c004ee71104770ea3f050949a4ac000a728e6c044008320e6ce0a111eb6a24a,
0x1d4dd7d9dd352552b2ceb3d8758d51530e902c0004515b04cd178747c9f6101ed924082b2ceb3ed0,
0x1e199a9e101f845000455d97f02d793ca06a96d851552111eb35d4d664a8b707697ada43c08344ce,
0x8661d892943cc420580b6c513445222f17981a0a111eb6cc4515d21570a81d80b0017f3c8115494d,
0x46cd5a9054061e510800b31845c1f54ed6c78ee12aa5c9e5950e4005294175c396c6a5058005f5e2,
0x7f0b6ceb3de95d57247c2d0016c5bc943e04d9718cacc0c49e306002d9d42d002a56c513ae878,
0xbc0699806002cf7a5755c91f114006c4caae0f642a8d025e32942d2f2c1354d3775180cd809d42d,
0x111eb6cd036bc160e18950039514cd179f27da49020420b6ba75c7846c7eacc45b396f1356c93254,
0x77515b045e476496bc390004763ec1059e50ecc87d82d000a329e73a3d95058004310e5e58281a0a,
0x5b094b816f4284d7b6691dcc10b400456c1178d5925186bd80475dd9d433108000ed627da7532033,
0x179608f281945504440b67454839794422f0a329c5405a7323180655749d65d989449e42b1d5f6,
0xa8878ae454175e5114009d1520e442794a3152a65d2b98e59ca887e461809d65d0adf25b16f13445,
0x40859c19501800b32cd6116d7d6cf8fd6f34123a7d690be6615c00515411158911d8f502c14607e,
0x839b16ce0a111eb928575144562d7f54839109e59d4b20adf27daa2020c66727f8cd0630459ae454,
0x611da5b56a7d6275becf4e644972666209b65580589e550239426782f8a35282d000065d82d4460c,
0x78c39a90421505d7943900109414ad2d84200298356da462dd601449d4331d5dd428d30e400b32cd,
0x548397857f426752c8727942b7ca9e020409fea41d4540410a215959c0c4305df0b400b7a745053b,
0xe4005d82d5e5823ca0aa96746cdb14ede341daf9241303c520b4008320e6ce0a1124a6bc2db6145,
0xe6ccb35845a93b78ecf7725c609706544e5955a62806001455494121582655284c1806be7540474,
0x52a75601627940b5d8169251514973a942d000384398d02c0002e1586983766198b406635730b438,
0x60d928557d87624a503892576438ef5f0060001c14a30a95734892532c38001d98657d8561a1e433,
0x2f17081a5e0417aab20f6782600026019b88317981a0a1108f7adb641daf6d2467742510de30882d,
0x23db6819eb40ea85e9b476c2e5020f30ea737d9c42038002088142d000ff5f2085213d6e20c6488f,
0xb6445001923cad852ed9108004384f43038b614bb6438002cc5c1f24ede3978a82a95c75c2d6e0e5,
0x4444e4fe080b56d7d5487798b5fd9b55e5da9d7a818a40b844572c166026001b83960c13800b614b,
0x97118656790402e63538b0d8a621530180075eb76d974aa1403542e002198758385624a50260e042,
0x3e860018265f6150a583821d98b5b8831825213db30bc23e06610f25c1f27d43b0ade55b275b8580,
0xb800845a1765f45ea18819f27d8440216f0a403140f17c14867429001845c16a49a955b029000bd,
0x7c9b476cce30cb3428380028786044241f2125176e208b19a60e00000c5066948699f07b0467b5a3,
0x859814ed0b9d96c5f9f1b827c0e8819fc4e0015359988108005ea060e216684ff7d2086e20c40d70,
0x7d5fd5c17795c7200218240447c9eb5bc49a310b441175f9b89f17763a3f5a0d61c8007662169da1,
0x69cba5e9f4339f25c28c95dfd5dc380017d636144fae3734421397a0e2061ca1285981684ff42d6c,
0x17b5c9531e0000951e7ae2e11877001b82de2e0965004e0a5e9408e474002161bcff8513e73438,
0x2d1c21d1175c1f27d65e20d6c2a1291dddd6d25006a06828138c80fa947842d91330a95855b23838,
0x875de702246006c975c409800614e313c001ca198744f0e13ba1de38522560e244b8ff09a294046c,
0x1d000a1c90111eb8758db8c4242d105fa7c5dd8e8fcd65a1b86d91a1c8002f46f3e97d60d2e3fc26,
0x8187284a16685f4581d45dc428fd7b42d105f98e974661d1eb359686e1b64682600032085e588c86,
0xe0005f1484f6ccb358413c383c96d7d5f95bc268657d636e38513e1084e0980009a144f9427357a,
0x7288877d0971c780003a2067f1d0006fa267c5f90e9c08d9090e1bd0e00068da44bc72001b86d1d0,
0x77c880e000765ab1c9eda8c467ac78125f20ec839fe366d92f8ec5b1e0000e1174a1b81d1f60ee36,
0x3e878002144fa87a5c788617a7c9f68196f1243a1d0440e11792db85b1f98d9fd701ab424727b5c7,
0x235061e00045e4b0b800098031cc2e668ff859484f6cc4eda69dae01e2140e2d738ad955426000bd,
0x424ee410f024ce1776346d0248d87f000c0a1c90819be702a8551096f5d86d02e1c63657c467b4ee,
0x7f2dc33a001e07f215be1c0507c15f0caa87e0700002e45d54819b8abc32375c08f4850007157cf9,
0xc7368148674708515760daa76470000bd6861f766095ad717c9f522a5c0a82b7956e5b1949d667,
0x7e695700961fc00851d560e2d019d9865ac116ccb34ae701f95b1be7a078002d6b3185b5c4fb66db,
0x9021e26c006fa267c5f9221c0258006e1b64688c002368f4868784322000141f0214000b9170a56c,
0x2221e279c741a3316ca3000f03b6534204816ea48c01b8da3371c48001c0729ff8d8ce17c877d886,
0x4784378dc208c22076187c9f65bc081fc4800036120a32cc86794ce15670a901d074004d0ce7da70,
0x155e50740042906339f616c8887a3371c5b00287589068d85b71e331fc002309645c9b4263d6f425,
0x1207926d098f5bd0951e10c3378dc29d4230881d278ed9c0a3860ce2cc1d0007f07634102a416c86,
0x33a672cdc04d043000031cda05219d1e0bd6861f4f942765f4b65745ea0682880b62cca94327ac85,
0x10df27d96fa31f97f69570177205098fdbd9204845919638d65a0661a66e12000268994cc480002b,
0x5c1f25202a12a69120006e1b641dbd6d1dd0d8360004810df22317010c00861f27da8c0229516c00,
0x1f27da8c7f69599977129486757f95c7f0002a33a694284a2d49e30ddf520770719d9407800182,
0x794554d0290014860a27abc290a4001208c821a06754810c0016c430d8481fc2b33a672cdc01e036,
0x509d97d18d5d17a81a0a20045b30327ad845aa5c0d8430a5a0821b86d88c225075c1f2a92460a8ce,
0x8e06a013863043001dd8f825385401650632e30089eb1103081a45761f2a3036000bd735a187d3e,
0x6298c54d5a42ca215933158005d05f10d286fa277d56f4e58a6215310c00609703c9f575a795b250,
0x385a02d250159703c9f27d67906a068296c078134a5388b8fb2dd2b0d8004a1be89df59e16f71139,
0x419c43853932e506298c06a0a5690b440132863010c004d1091d5bd9d580460d277c366d04350157,
0x9a4c577caf2e5c430696569063d4a2450430002a0ae699d58046128315df2bdbe2e5f530678a596f,
0x5be8c4e66662988601534a22715800501576804a2f0437c96fa31399998a631805890b441184a278,
0x4ede3971c065465510361e05655c432448c7ac1d001822f1481e000159f27d42b5b6754a18015800,
0x700b125e680a400204a49b82600026846158687007429851d560d2e8b4067661963445b31845a9da,
0x88e8769dd90a57112df27d42b6fa68439c00a400508b37d087339e37c9f6219e52ac267f5be4390c,
0x856670ac7000219875b515800699486761a0a6120da145f619875b589043000bda1e230d80078a14,
0x224004ede478df2718847d2d75bad9b6dfcb709d57c88002169d93b1fc00851d5791f20ede51597d,
0x8d826119ed485a3632344e1cb6f22801c0026c3224400b5d715b9f2b66db7f02b3389d981c6b715f,
0x685d9222122253e509f47fd7a17e0621de33389d7c9f6901c62ad6f094dc0cd1699d7b24623219e5,
0x794ce7c8555bc987e6b75b11642d7b5c8ea0940010d1544dc0729f95b1be430f85a67201c702f47f,
0xd206092b1afea8550f9236637750b419722d5648b9f3188250013e509f45ea06abc3286a232cc86,
0x68d4866c25110c08193e5e8250021668425616d75c5f27d6d95b16e825fc248ce8762380de522832,
0x2511642e725ecea621726cab17de281019f6fd49a210016033775c10fa2e0d00045513214b0119ed,
0x619fb6a0d8094003dc7157c3e0013e508b37d17a81a0a33887219f27d9e3796af5bcab25c267f56c,
0x5219d8683688e1669c34616d75c44b7c9f5b66db97c2b5b16e662687f2dc131e33383eabd5457916,
0x858c0a5ead699ab214727b44609400096120d8c0a5d3e5ea18819f2ad844124855219d09400095a6,
0x1fc78ab50c2e434002147540673a1c8a9a60940000c7301c50096147540630007000bd095d969da1,
0xb60c6e034001703c9f27d4ce5b0b3b861d88c482004300297861f2ad9700f80076619885a185974,
0x121823c9480b5b8919030b400abc2d6e08c7ae0c119ed68c48000345e83e84a16685f410eaf445a6,
0x48c8c5fee38229c0b400609703c9f27d43b7956c3e2e1b8e64a701081a0823c3e0017a8183e84a16,
0x7353e50834455130b5d98662169da165611859741feadadee00f90c5b4b87c5f57b4745bc467ae7c,
0xc435a9c28000131483e002e00d1c04550e2e5be7c5481d17f9f034001f99c96c5b6e10d000094bd,
0x7c9f6202a5111eb5bd70a30087e48c48d0c7f5c05a5d45dd159a45b8fc28b8e5d9c59d0803e94033,
0xc4643595d465c86de280cc00459b77de8667c310013ba1c36a5de3874341fda1765f45ea1881a0a,
0xc4327adb60a400520421297b86a1fa54330017f89c299757b0c9eb199c40cd88639580c43100168,
0x765f45ea060a515701f97fe8c7c8ce0a00010d0c445be899d4581f17d5772056f8fd235a43389c29,
0xa525d1d5c496431001c07e68c7c83b794298557d8661d8a429001e276829000bd4f9420a212859a1,
0x9a518a59955f8c577e7854cc1711754195a8fccb70d93085eb82c202823001c008661d778c289180,
0xa2147553b0a515439be3c9f55bc0848d690c58c5f61586a5c89e6660d4858980795d949e2d2e67f,
0x8f8770140500001009cc73dd2b7c0407407b5ad84f53f116d94f9403ac07002ccb340713d840b4d9,
0x7400676de5042c71998795011942a589f26bdc2b74ec8c6da65c056d145176b903c0d9240f001dd,
0x7e5b342d106edc98d2850906e7951846d8e65d564c61368862075144713a6fdba8b01d000de33e52,
0x84004d109299b476d4371c200014572934424a66bdc776ddf536386563d97046112587b569251f1,
0xa00078983869d98662d6b134080a654a3809e3db6846961b38d0247942a7c96f0741d001ca71943,
0x5155271ddf0a04636cdf8197a8e5b3071174b649170537d8c99ce708cc0d168c7ad02d001eb8f51e,
0x4dd9d439259acce0b400455096bc1d855375f42c651c28661d84c0e892940b5b86d1dd45dd307400,
0x3c007282179d43660310013b78c21a681d0b61586983766198b40f074005f61987624a5198504da,
0x7534a75461800b400081b478ddb025c7981501d420000310b61586983675d98662d5040f79d98,
0x6ce34034005883d9aa758e47d6cc1c06e3d6ee349257209292a9a370340d002d239ad358ed562831,
0x1d98662d6b17d8561a4d24308145549c777c2d511950c427b680d7967f021f2a148b8f44696024,
0x35ca085e350d450f1f20b1b840daf709b40140d0029a455096bc0d60e155f53766a1d0b2430380d,
0x8662d3828d7107d775036d0090018364a1545d7d8746306c009d0310380000c731801db3acfb400f,
0x50d4d621c776d406d0e95440e001ca085e379d435143c0253b7c9b8982ce022cfb400e6254006dd9,
0x1ddf20dc050014571ddf06c0b5da4a9241c06c00504397257f7da750ac1b002ceb3ed061c0e53163,
0x338d232df64201735206ad17a0800092a490701d001d98657d636158681b06c0076ddd71d4370805,
0x326330c400338d2081f6412333242d001796b5176cda88e6a41182c000a81d8270001731eb408400,
0x70779002d43c279dd690c5f15b09442d0d979912a5bf56cbb2391286ec06c0407b6076882700017,
0x6ce0a5bda88e65e11810a901f0005c74c8381a0a938440fdb307d671001f0002c81a0aa94440fcd4,
0x8292d18420000276501f43cd20812d745b38e41f0001f7d8213263307c000ee33085f15b01f45c2e,
0x7c00455095cdaf015b4515c777c1b60e155f57c8754189294708f3039524ede30757607e655e977,
0x50411152a66c51a6ce656a239a9046044004050e6bdc776ddf5cd7c075417081f9957a5de0a4b461,
0x1a844819435e8115000e001af6d0050140051552045010393b07de303800725f63392543d735f180,
0x1b80150341db67ac7a505c41a9e5195626566a0140060e155f61d892943cc0e6e00540d076d9eb,
0x9a66f5a4946550b43679605bf2a5492ec8eb001f001db774e140a96306e09a66f251959e64d08c11,
0x19e8fa041e1062e1358108572631562388267e5104c00435bf2a5492ec8eb00210010279a96306e0,
0x52069bc440319502a8fa062eb804d9a58108569030009241d77c1a04e060dc447ac1f384cb93a30,
0x81a4d055df250c59a40a001eb1041477c1c316479bd1e0280a0001507e0605000348e177e4e0dc15,
0x9ce32a5a4d079dd3840c000110280a00111469736cea49600c002a6ae59ca8a9d04c0ca5ae002844,
0x6546e65ee0022738ca969341e774e1044009d1525b0d51f80c6c6a65d2b9029449fd951b997b8008,
0x46141710161500c6258d11d404447e6c6a6ae41102aceb3d875c94e48d81028005b00a028005127f,
0x242003c0e766198b57d8561a0154502901439af5cc1b014005d9c97c5f60ec3c0ade578e756017f,
0x5d9116c6a6a8c54691154185e32a498cc59028000a83a7d809000bd1bcfa03405094064b805000d9,
0x4c9eb118447b6a8690d5b080a000031419a675c64540c00145028036699d456907280a001821a17c,
0x7adb15488c41c79855af6d1dd0302227c3e5da490280076621686111fee0025e59fc0a6e00c6088c,
0xa95b14687960945548037b8711a62272a704559403000a1c36a5d3b78e1d0297a9960682aa511090,
0x7191501400515521ac6d774d441093035825f09f445c9afa058300d00003888b08f5ca034005d080,
0x685d97d17a996060321d87cb3219e5338877d9e32a0261540d1e48c469eb6c4321aaa166c038317c,
0x339f27d8a809970771de0280000402731cf74adf01007b5ad8016144f942a65cd39d4f9680a84a16,
0x9241d77c1971e3c030006100a5d2a56c51a41d707c9af338b3429fc30ddf5dc1d02800874b3219e5,
0x4e00a00174202a56c5077b9af031775d5fc7f4ce21df278d6f250ab42d16985b27dd9f64e8203400,
0x3400859a17d00a0361d87cb3219e5339f27d8a80996f7f56c481165c97b6caa58a1b17b9be72c7c,
0x6c898039620e87f036151ec08002698ccc171d048f06103800684807f1fd9a4ab6fa1e43a3db899d,
0xda974ee181109078df27da1da95465bc086c51a41d706bc9500dee0323e5dd7505db442d1679169,
0x8da3b388467b4171ca0003800110238f6367280d00198675a65280a0013e509885ea06829b302a87,
0x172288d9b296010001cb6fd2903c008565e036065e01a0410b5caa66c50544daf6682e924531714a,
0x4399a03c118a1b9390e26b14a041c25ea060a04404c006057b42c11001fc8249081978579160b97b,
0x404696024971b365234040005ea655d206a95171100d6c636991137f994034008447fb827270109,
0xac13685fc03609242065e01a041c0719ca99e404dc6d2755f034004250ea69af6f42e9085c03e36,
0x40006e0506f9036bdbd6d23e03800302870d93b2103b78de56f80a035b840daf6f5b48f80d0000e,
0x962346cc14001374b19a6523d7a6640ca067705304c00701c672a678d93711824961ed44db368e34,
0x24a7270101439374b1988f4100000a0410943a9a04e5c6514a052368f471376060b9780400011824,
0x78e60130130017a996da5d2a540db16bc0c05e3371e3b6600a86937b715f2740c002090421a88c4b,
0x300c002870361d0340084a160ada17f01033a000321d87c7c485386819a7a40c0016b5a52005000,
0x771b38285303c006f80c80c2a8684b046727000f43a284dd9a6e6d2650e44a6643a0a942c0c001e5,
0x4442f6c6aa054002c08599492824100000f2750e4e1b93f204a22936940f0013766998651e92c264,
0x6a17a824927ac1503c006cdee7bdb166c3da8635048120020a8341a578bf385ed5c88da901827247,
0x6a15e27172a9012001b166e9daa88d0480080c2a0ea7d8684b046721327103c10660c84dd4a04a0a,
0x661370200002a9005800041980494a048005ea657b9b1a95745c92005400824927ac127b9116ce0a,
0x8616d713d717c9f500d6c5b80e0500d84a160ada17f0ce04e00030f103de50541686a2304012,
0x701f99c9be5a50c3e00d0019a6b038599e903c006156b9c9c04559a6b1666e5cb8a00d000500580c,
0x771395b5f55bc08002e35984e0340000c0a0300d5b1757e5c0425af6f641030000440d4f98803d15,
0xb7c0401c05b32cdb3ed02f5cd021d98662169da18461688c7f4eee0025e50304f6113e6218903582,
0x30096328042d0d8296f7d4fb6cdbe4ac090016c5d641030004e1275b5f55bc0900001009cc73dd2,
0x340042d696326649d80030007700b608bc5280b001154256a635736bdbd97134655441d67560118,
0x5a9733565c9999558830795eb9e2a41502f56a9f70db085c090018d11d1148db15caa515debaa032,
0x975de6000b001d98662d5f615869da0240b5b5763ca277d63f5bc0c035396298c6218e48d1050118,
0x2214754fa13d84024d94b8250240001829025838557d87624a500b1b1eaa6809002017116d3c9f5,
0x2a360040000402731cf74adf01008851d502473018c00180000402731cf74adf01007016ccb36cf,
0x16ccb1ecdb22cf022147540900c7301851701ca7e56c039e41c1f25a43b7950b159788197d86844,
0x402731cf74adf01007
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 968 65 0x4000000000017f800000000003ff000000000000b60410000400000000000000010000000010c808000000980000801108d080080000090090808504446002017320000000200000000000000000000000208000000011202110000819000002000230020021801800180001a000100030000102022222024e200644c84921c41f8000000000000000000000000000000022000200000000220440200400001100300002224000000000000d00220402702c000000000000000000000000000001000000011001000001000110000001001000010000010c021101021041806665673de3080002004806790800400801a212396f18000000000808008a400000000022000214520000000001010011490c1c0664044808900000000084646666440208200219919980022082883bbb31333838c30c38e3bbbbbbbba02222218238c08a30e28828a2066ccccc844404c0d1c01041c51c60011070041800077333736666700000000000000000000000000000000800000000000000000020000000000000400000000000000000000000200000000010828838828a20a0002081082f82ab2232a2231b833333303038311831111010000313b338893000100000018910001112033a93012338230233120101331011022b323922b11201209b10150d23100103ff77ffcff3bfeffff35b3
      ((0, Nat.shiftLeft 1 137) :: (0, Nat.shiftLeft 1 136) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 136 (fun hT_136_0 => (split_var 132 (fun hT_132_0 => (split_var 133 (fun hT_133_0 => (split_var 129 (fun hT_129_0 => checkRef_sound leaf_0_ok a hT_129_0) (fun hF_129_1 => checkRef_sound leaf_1_ok a hF_129_1) hT_133_0)) (fun hF_133_2 => checkRef_sound leaf_2_ok a hF_133_2) hT_132_0)) (fun hF_132_3 => checkRef_sound leaf_3_ok a hF_132_3) hT_136_0)) (fun hF_136_4 => (split_var 137 (fun hT_137_4 => checkRef_sound leaf_4_ok a hT_137_4) (fun hF_137_5 => checkRef_sound leaf_5_ok a hF_137_5) hF_136_4)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
