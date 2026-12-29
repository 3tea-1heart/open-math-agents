import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((746529, 21, 34, 26, 73), [(126, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x7cd4f6d623439adaf800074187211b00028171c745000452bcaf6be41d1546cb82e0004151956d19,
0x679c9756066317d309f5921bc53cd46f000784267711489d1baf97d77a486794f9b6c3001d566e43,
0x63c1c84ac6000c635184b11f31708971dc914c1709d8d96e138c007b14006dd0e635af722c400191,
0xb1e148898f654cbb200063418902c70005c225c714c3d96e29654cb6618773a7fa1007088058c219,
0xa180c61e5b32d6e61213b28006b623b1dc672222084926563eb240008ec67cdb5439b96b60988c2d,
0x5f67e754317359bb154fb21d777025099d2b285c225c714e6296c0c6f0008b5f3022c9438b613262,
0x63e408398d2d800171c714c2796eca000070163cb20005f56c73dde626c3001527bac36f1de5c568,
0x6f0d135ec37559e61dce73c841f4bea19f1b22ca2da5b094167724d6d4b6000b614dca43a4d08411,
0x7388401cbe14dca6f021901956c90e6b58d88acb001dc935b56f0004965b6d5dc094be0015b57d09,
0x54ac9771b5439ad88c1cb1e148898f654cb8b40009ac94384ca198732d956c9ca8a43db240035d87,
0x8b45c22514b29c77845309d25989b57c5527bac6b180075e6203262001d89900db24007ae2d7cecb,
0x2240b03df390db76c8d492c4a08e5192c00530317b8d754acb0007d6258a9f9de52d4c5c509b154f,
0x3d4e353d9b7ae2a224c8651096458c7264b001ee6699b426487d4cb645c953da9634c23210e8c1b6,
0x5bd9a426487d5917254f630d4308c86d9ae165258405184000756c6735cf61ecb9f9687798692d52,
0x3cecd000cba5daa6bdc8b30006dc5181a1366d8432ec600189735cf5b186b2e7e5a16935cda549ee,
0xa5c1771c5cb3c009566d9eacdabeadaad394eccf3ad643ac00ab2adab4004ed4d412ce0014451d56,
0xd1351527b831735d03ad9b31ac4612cf369875d9cea5c84171c7b2853b25252cceb0016f5e613,
0x5d8ac73a7fa1aa38556f01c05044dd874750702984a110b01989017000b3130dda1acf5b18432ecf,
0x742975d97936817000894505c785c77246409d2596ec9988170c40f86c17001cd74017b3cd766187,
0xd4fa5133d39b400009423772cf000d732d527b9958a43d729b24398d6b62287400818177ac31,
0x43925395ad63daf14dc7729b12945e862241720989ecdabeadaad3bb3ed07603c88ea00706084ad1,
0xab407015d8aae1c9ec26054117493b4e40933cd2845641112e870008759861dce9fc845bcdd6dec4,
0x88c9207670b48005b17673a862116f375b7439256b5af7205371dca861aa170e517a27b36cfabe5c,
0xb2deb5b1ce73c89172ca86c07b2800735d0b4655870d732d52b490e6ddb57727009ad1001ad6a9c8,
0x248988921c0002646c62761dc89cc208ecd6c4a5abe09ab6ab4eed0b34006ddb57727009acb00031,
0x531093ad4fb29cd7421c8181762817002d162a55870d7549eeb2d0e495ad14dc772a1888c5cb3670,
0x51d563cceb0013b586ab4d2ad55aaf2d80041919520df341427e2002e2b22da4b841de5c5689f94b,
0x92c00344f557e1c001062e0b8002b0aeab1aeeb205eb4ad610000b63aeafab6ab4f8f333d5d3ac00,
0x62219c00052d5f5c50155d5e349a681293664f8669c178da79c0003421c519d17853b099d83cd3e,
0x99d27853b518d1381437e27034cea69d5e81689404f46695b51cc53e10a49d941f28b175c77243d,
0xcf34947591a649ce07b19b5f1d5a2c00340ec4fddb4ed013a95e3b0005264b5453f7b9d876e19,
0x344d4590b343892722033199b9554149df4a2c00635aa755fb80d7980c0066c987557c7d235699f4,
0x25cf7b3400998d4628c66359543a291d6ca0010156a8b3ccf55928b001514fdee76219099d2a2d5e,
0xaa14b295ea6da66aecd7557c5a636a082901a111ecc3318987d237076360018a3198d6550e8a475,
0xec52d3aa2d3b745db781444fd3e49d3637cf5569527ba871c59a735d0779717f00e94c328602b,
0x8a43d0edca848a843a3363478888f66b41969c94a96a5001d59554c5a67ea2c004ed617453651237,
0x32e3e63d0e2cdb77c6cd0019588819b350e2a1b27c6cd0018f6b699b3400532879f9985a4e332d95,
0x5b2d1001c672214086cd0b0cb369845be0f0b0006618773287a127f0b01504419846220c02c002cd,
0x656038a50e0f5ca6c8a87c6d3000cb8f98f438b36ddf1b4800656038a50e0f475728dd2a16f738d7,
0x4599416dc78a43da9400b4ccb9019861dcfa1d4b528d369e05a259a1f0c54599416dc78a43db5000,
0x86426749e1b3c1ca2d9ba942c062d4b44cb66187739cfa1d6f52d4a3c4d35e1a7706896687c315f2,
0xf43c72a870854b8f8d31d4978ccf8106d4001ec789a67880051cf333cde5453f7b9d84e5417e200,
0x50d034cea4fddb11539866d58441172a150e4229440cb22535917037a6114845000300a5fcb5400,
0x340f30594b4e93ea063c0480794445002d48a445544df3419a52ddea21717f03411400a1e8452c15,
0x8381e04671a19a659e011140066d8a7b9cf5498735ec8000cb66187739cf9fc457ba2a545520e1ca,
0x8cc411e1cd0d84697ed40018ab21cf5796a348d8699777e671000cb115c672587738215b640b4a14,
0x114450013f4f8f39c400099d2785e25f271115958aa290f5cab51f16c90e635ad88845001642a0de,
0xaee70418b856e3653e37a95274d95a9c5d8099d2115d55f1ec698d28d55e4e43c99e47592360019d,
0x5554054d02a940044513842a954e36551559c13b745db5113f5013692e3600271405db4f670002ba,
0xb580087699b58000881984ad40021c40a4b57d062e25535d4f661878627f0641a08a1295400ac154,
0x7ce975dad900299661879fed8002188a41a1d6d443a996358f61e0eb5c0053e1806ad4b599861e7f,
0xa3d8d69e17309a5b6c005bc818e9f3a3c79171c96a4c2b680066187731cea1e840c4059443971c5c,
0x14533b7000b190e635c983c2f07acc7cd79b180057d5b45ed6318d465584b12d936ada84ec60190e,
0x9ce7503a75001cc740463856a615ec7a1b3b740072617171a545d9a779718240d038a202a51844a5,
0xb196f8e9f31e4c2b7203438b3b7517b6ad70019a52ddea1d719d432742dd03d37944a229664b7400,
0xd825a587a260c9d003ed80005c451c77243d636218c0551e4c28c000b5ad8368d408ad78554d,
0x5c6751e4978ea2953e30000c29d6d89444a4398d719c985ca5079a54cd3883e096cca27dd035b675,
0x50a00b5ad60027553db58610e6b6d8000c6352c49d40032d95612d7532879f9697cc898c117669de,
0x2f00052d4cb62d6318d4612da50ad9802d9001364b15ab680050aaf7e2ad45ed936ac6b6ad900237,
0x1e5a66cd009b8267a16d5a9ce8c000b62d636ad73519db196f2f1f38e8891e50069878811ef7e570,
0x7e2009faadab8bc5a630b126e53db58610e6b4bc0023a3dc799b8008c1f35855a6755e2263a3569b,
0xb6687660cb655842f236b699a77968a080684c815b8fc5adcc73d75109fa899a7694c22f00050aaf,
0x5e0437f2070381a8465301a8661c1336a122802aa84a0000c68e995108797361e30847695fa3f000,
0x8c0a087a266544273ccb61ca0000a06100332e8661ca0000c269dfa5e0c85ad7573230001a57e971,
0xb60a050a00954a0001527b99b2f15f56ed828142abdf8802dbab4bc002364b19e535de861685f4fc,
0x799e809a55001ce73d6e10a07899a5954008028bb3ca03f0005264b2f000418bc871614095f56ec8,
0x28000280239559e9b9ee8dd523d423001de95630954006699eb6a6e001de9556b3e5855a9c3699b3,
0x9558573c42899a500dfa5c4437f21103823001e67a02695400625cf618f96156a70da66cde67a026,
0xaed442f1062e0fc50a36ab023754a0779688c17db69368dd4b5697c998f57b15e549a66ccd5a0806,
0x6459f8a1fd6ac43001c57c59b3f0003ccbc585184095810c00aa53a54eaa4f8f3a96ba4edd175de0,
0x10d5d33d3b585043b95957d437e10548ab9424eb451ebacab489eb646eb84391d6d4fc5c92b5c5de,
0x49455188c29b8004150950aaf561f8ab522acab453eb9ada48ae1714392b18db53f1725e4dd3ac00,
0x5c6ad4d2b2ad15a4aeb642ab74522746e6e7d9ad6d628495ea1d99293443001725e69d375af6d5c8,
0x9faac1f5cf6156a7f5d96ce4d00158559023ac0010d3eaad04541ee3ad4b5659a461de50aaf561f8,
0x55ceb8410552e4d575412f0f39faab1f56873eac77967618f9615c3765b308c0033cd53b93b50eab,
0x1f210001fe6d27749048120006258673c43000df34023ac2baac6bb05d4987146745e1099dc10d47,
0xaad21ab14c1f27e934004095b588f434544745e157d434ec263b4d6aad2152aac9f8486184373cfd,
0x6d10d495b867db5831b8001f06d24c494651ddeba84006207c105dd9f97b5322c42828175c79b800,
0x5adcf4e64d6e0006199710dcc73cff9366e4592953287a2034a85756e1eb0a05b71db80019b0d6a2,
0x10dcf3fe6e9b80055db86e000acab484000ace105656033cde3d15d50562519e13bcd6099b875254,
0x50e00862cf068ed35ad44e654619979fe6e0015958104440cf378f44e55d58946784d63bd4395186,
0x281cd87d104489c02c0f1b251a54496b10d1b000588d157d5e3b6a20026e46102588f43453b7455f,
0x1897349c26d2dad0003b4cf3554b5853b745e03461850df88027eb3c1a5a2d47528565ce26259a,
0x56996a31dd6f17fb58003fce26199773e81a1e881f1680d1fc441127c1706d1e54964c665eb196c6,
0xb1800b18436259aad1cf7adee7f0f98a82871c3465191a20c84351e2b45db4049b59108d16aad000,
0x96599649dd6f17fb5c00735cf5acf9b195aa31b5495b47e9781c5eb3222a0a1ca1cad6001108d16a,
0x5c1fc6d00e2fa53a489eb64005690aa31b5495b414dc7729fa5e2d75ad75732d7000f9320722962a,
0x73a865d16e0152d976575c49ea49b52f90e7685371d928cd740016b731cea19755b8054b5fa94a57,
0x751685d0ff3896bb65cea1a347956e0159968deb95e692286c002d6b5d108d188106d93e6c65fdcc,
0xcf3d15e598006e26e1b160598cf5795d3bc6c00118a886c4e55e3bcd73454b51961784de09ab4,
0x649c7724286362730c5518ccd494625d000416b553a10acc6c75ddc099e1518d1599604ed444606c,
0xd08e001925d1c7724590a0167ad8d89cc346c638a1252ac76848fd238524308e001e9711b468c00,
0x669a35c52b5c9df649c71d83d4964a18c760016a615d32ac00731ce73c8e77d724ac6d27687a2274,
0x71c28238005813b40aab55d5e586ce412af3b4d53815aab50a48ab2842ae52eb6adcab238e2451eb,
0xa11471dca3fc8a2345d3390e1ccab002ab412ad5654a842ae42522ae67ead967ae1d3475997ad90,
0x68eb25f92b3e89e2f4004252253d4c9f8ab641675c1122ac008d1dd665900007317e205d0007ae2a,
0x1d8000c5cd74188105f99740c27652698c1690bd6e17b5fab23e92b278bd001f08e1bb6e000668bd,
0x8007633cde5995e3ad02abd5d3588e4e4ab539594423459d709f94c428bd7ac2871c5d3fc89230dc,
0x2f4005394b6427e5c167448ab001eb0a1142248c72909434cd538728a88c00160574cf2380050df8,
0x14a51059ceb18f9275312f4532780071dca645b068d714c462178cd2f56e73ac65acf93ac00ac92b,
0x3356e3ac00230ab425224514f56a2764120441704e5679f831735d0621f99740c27a52698c13ac39,
0x234dd234002ad904897056aa166d12481717fd674e5b59f92576a590c5d0189760e5ca2f4a55adce,
0x1b158515d178426770763bcd7345427e2002390255d6133cde278ff3888d7acab3ad2253c6c0008a,
0x5094b9fa8765da35c4bd1d999311938a6200f5c746d9288dac835ad345df5c88d0026b795671d800,
0x23400234ef50d5e9ad99311938a6200f5c746d9288dac7f9f065e870c5d05d4bd5c9c5925ad23400,
0x9dd9362ca6888c353d2b0014250cef3ac004d11856945abd0a48aad53a10abab6adc8d7e14250cef,
0x728eb7e12b5c55d2f66b664c462dc807e2717cc3339b55e4fc234003bd4c9fa9c1d9b46b19967cc4,
0x17d7130cce2f5b55e4fc67c003fce2235594150948ab9516af56aa1ab610abab6ae10e474631ddc7,
0x4305e62ccd83c5913c004150948ab9abd1456aad89d348415dada6bae1994391d3106367d8b719a3,
0x4627ea1da356aaf5a10a842aead876add99659143124189d93609678a4d23603d25dca5b61313d24,
0x3600052e8713d61346495c8bd5c5a365d9a388760008d13c4f00105461591640067d4e5654b66934,
0x669b47f876001a33619a608005e175740dc0c45aa1c9465e247f9ac430007c1b46b24c88c2846e27,
0x4adca89d4c1dd1ba70e06b14f88c4f0014e565345690aadc76358ef6090c2f572925f6585b523525,
0x411507b85956145abceb785f8802ad099dc842aead87642522ae55aae1344391d580632344f450ef,
0x6999b218c1a5ccd6a1c62f85e1d800abeadaad3e238cf3790227876000d67f8431b0001b1474faab,
0x5c54c0c5cd740d7345895d96c738b6826805b80d1d947558cf4094a482a691d395f17f94a8b458f9,
0x53005334d1588ff66c8581acb971259e016728a5234004522746ebe88dac7d57d1b1425a1f88027e,
0x7209e5897d381df66c76000ff3bd252154c1ddcaa71ac6a6233951b1ce202780050968a027ea1886,
0x7ed727f253038338689e001a393186739cf15016214059708d00076388d85adce73d6e234dc16862,
0xa1dd55a67ea094235a9c6d09e68c8d10c760017d5adcc739cf494322156e1ddca3705a721a9395b2,
0x68d97668e21d800358ef5328765da37f96b739b45b90d371ac168948909e001091d94f344e05319b,
0x2f80023189735cf0c4359fa88279d55a56c35cbd0019866ce3278007b8765395b2794252e7ea1d68,
0x2f4e27c18673db4930287acbe6799b3fcbd001d52fa7ea194c234d13fd622f80004969345ff9e1b5,
0x59ca2948c002c861dcc739cf3fd6e231894503189e2d5bd76376976dec4438e56bdc81548c001a3,
0x13c4f001427e2002f5689f94b5310935cd15894f231d57fd6c739cfb2e865b96f4967801462970cd,
0x195eb3ac0013ea954eaa4f1d17813eab1463454c50e7e5a0d63b56b7387c5b8fd3706c69cbe002b1,
0x7853c51546414d13814e56d4c50e009ee7eb3d895a0e25ad9773a875b83c372290e1ca854af49477,
0x51546415d43454e6254c50e0038a3b9facf619977380401e879443c049ca8a438430002f9d876c26,
0x1891f5a37102669e6f48800458fd6247d211c4371a7474006207c20e0136da64580013dd8099e1,
0x9922000eb432a954eaa4f1d175ddb7813eab145518d1531439f91d73922389f0619a768de7098eb,
0x76de04faac515463456651122608005ad683592b00122281a37102669de748800389f0619a768de7,
0x51905750d13814e61943800e2b3d9a7adee8a88a0e1ca1950e9705d03e1b62c00aa553aa93c745d7,
0x5ad2b3599f4f1d1518d1531439f8eb0004f7602678545519053454b50e7e67c006084f7602678545,
0x435c4002059bdb6434916a5c87100066a059bdb625d0d245ac891b80013c4fddb6a0003adcd73d8b,
0x8b40088a0f069d3001d886426785463454c50e009f81c5a0d95b9b8329c4651838a60f0f5ca630a7,
0xb3cd15327e5a2348b5d78601ab52986b1b4436380023459947410598d00058144462340013e4ed66,
0xa61b43d0003f1ea6d5ea002ab906ac58d605657b91e570022d9056358166928004613455e4100146,
0x7ea59001632395933e475ed10505577e0f45c1467852a099dc7a9725e4d77fcdd5d9cc6d4875ad25,
0x365784dd7091ddd665ea001b5439256b5b488c1d46dc88922089daa0f47471dca174723a4cd66978,
0x9be052c894435ac6ba243d000519e1099d87713e7a8cf37939965ff53143579f8a1e7e5c96895197,
0x76e18518d153143802879fa385a197815b46b10d3d0003d1ea3454c50d66a1e7e4f9d85a1c409997,
0x75ddb78218b3c1ab5212711f21750e479b28280e9d8660aa957a8006d1ac435c4002573d13b745d7,
0xec9871dca30dea929d886426094a77841c435258498c721b288a0a6b0190b8689da950a898001d1,
0x4f8cf378ab2208b4003b0016323a38000ae18cce7a800344e077d4c50df8802875c997329948a43d,
0xa1d4c7fdb56b50e0ec006518c8a50d478746b45d7fce3531437e20023e870783b848ad372389053b,
0x7703b89df246dc488c3b0002871dca07dc80ee2346e20650ca65e87530377fe786d43b0003b32997,
0xac2a95515554d3c6a1db4f90226000aeabb2e0eb521a84154e56d517b8f47519a26146745e1099d8,
0x5b8af370be002a954eaa4f1a8745db7813eab1463454c50e7e2acbe4adcf2ac00609ce73d1d2ac00,
0x8019b7adee8aa7eb3c3872a151950e4945d86cbe431d4735cf02c0f61a51358492f8005a12b738d6,
0x5815933d045050c0013bb40f4001fc0c5d0a8d763ac0013dd8099e151546414d13814e56d4c50df8,
0x71d1d000ca365948a6200f5c77291b88dc47c81f7218c4351e2b4746b4f23f087a60203acf490563,
0x21cf24ac2871dca07dc8582291d10d4958c5d0e943000655943a560002277c91b712234ac000a05b,
0x4366900160632298810d6d074370f25b8ad738873d186a60203c8006357443a38001d46690c61a7f,
0x286380002871dca07dc88e26966a68285fa6d1c443525891a918c9739ce7000e93ca68285fa6d1a9,
0x284dc36474619cc435255d58e5d0ac7aa968482f0ec002856e73a965ac2f328f260e0f284009a1fa,
0x38287519d17854b53026761dc432579653b4f8fc33ceb4e40d39e2746e2371238669608a43d71dca,
0x6ba42284d95e16ea5a0f0bcbe0018663a0e28400262ba0eebb2e0ab2f9484154e56d517b99b278e3,
0x5ecb5764b5001c87241f908e73659761a7f8381b06c005e16ea5a0f0bce70003d1d1c74358c7201f,
0x381f16f1600015c684b972d0f6e8b76fdc25e9350011a47cb7430004993548cb93c800aae41ab19c,
0x58d18460005356148561000cf3794a57a4d5e8004ed3e4e4cf42c0041d0b2dd070010a4795b5d000,
0x17557474fe2d40056df6a408036597619cfa1e8e689807fdf250df80a1c71ac5d958e042d615e947,
0x7946b5c25a7e439729a6080c1859a41ac007e2561ad08000d18b4fe000b5905f258d590a1c741108,
0x43cb7460b54ed3e42ccf378fe53df6a4080014d994997619cc73e87a39765290850d414411662292,
0xa1e8e5d94a42143504dd440ae4598885651a49e508170859f9691a6305080010c41d5c684b94d5cb,
0x3f8cf3794f48ec1422bfb010f47cb9420004551a684b9498636d5f6a4080014d994997618af731cf,
0x142135d06b420b556d23b050fb02bf4551a684b9461266a8636d4c306c0043d1f2e50f0013b4f90b,
0x5d431a586b00017340d3526b5545eeacd9aaf0c5af583650be8a41b6d90d631ae7201b0001b6310d,
0x71dc90a18c4ac6b328be001044855742000344e050df81752b1acd932983630e72f80065d8673287,
0x3a000420595654755e4149162680d1599437e1b32f9c46e6238301d46dc866620630e864cbe000be,
0x17597619cc738e33a6875d8800158d52ad53acdc949ff91c682080e50d5e7e170845294dc035ee2b,
0x91d70454dd3955e63529a9e0a621a603a7d460002b89084915002230751b72224882276303d71cca,
0x23d152f800461c87241f4ac6b364ca39d8346000630ca65d86639cc739cfa1e8e5d8800154a2b252,
0x464e8002b513eb3545ee0ed9a428be4ed3e42cfe33cde5892518db57da903a1c4461f850cd7374ac,
0x24e7e3ddae7c8e75a0d9464005194f745e18882607dd8771ad9081b5a14ba1e7e279437fd1900106,
0x3c27000d3364b26d850762135b84d7c85d229c71de5c9940d46800630a1721c9464d13814c50c5d,
0xf4778a43a75e630c80c7425102c270005d229c77243d1dc2809e299722106219036740c80c74239,
0x5a2479097059c8b44827000d13814c50df88019ba1e7e77d975c91a5a04909df290a2c6c5cab3e15,
0x5194f745e18a6200991b761dc0f47472a2306db16b54b2d6874ed3e278cf379ff575437e0f69f896,
0x7dd87724206db55a14b9fa8750c9e7fd19000233d5d8519e109896001ee668df315836511943427,
0x944a630c758d5675a8d54840090563565664114447c005a0d3365ae5b8e783c1e46800519d178426,
0x4f8fe59a39510087340b944a630c758a54d44121484006c9b730d230000d0280e84440021cd73c0b,
0x4692382926485d886421246213dc7509c000340a485210006307cf77c9ae49800749e103acf47e11,
0x664910003b56c96545ee09d9a4391e3158c719c8725836521728519344e0531437e20066e7e77d72,
0x9440502c0002c0473404000b471c93175c87c98c6c50d464005994758d013e15e348ea6994ba4e04,
0x185f9fa138854b200743650d630a146800719ca630652d10d7c8f76d91a001234669030c0629a13,
0x6d919001234669030c8217e13884801d0d94358c285190011f2453b76e39469234640ba40c33dc04,
0x4780017ca6636169460a0240e84409001c67283d2d22130c56468004695f34d19719ca63065435f2,
0xb3d1946923a411e34c8284d6e3659761a8e9fc611620e8498c0681c436286c45d1ad190014b5a27e,
0x4840943406632903155113d29001081654759944536204980003a1101850a40d35444f48400749e1,
0x340a4a4090ed5b9b0df47e7a3f809001263f9d1782cf484099dc06546900240009d263f9d1782cf,
0x8b5d8a3a7f0f061162238481c4a4000ec27316056a5b14351f0002618dd830c5f2998d859df5ca0a,
0xcd6ba3a7f18458848330001a0721888e2d7603c4dc008166f6d90d6a4c53294e8d1ac5ae2986094,
0xf5c76485d77d72829370ccfe13dd786151b51c4a686b0d8007603ca42190542984e115b836740d9,
0xc51f00171479130d800ac2baac6bb842b347809786cf47d290d8df315517b9190240053a348a62a,
0x3893e4ded45adcf3b4fda007c4a4008d9135393c6a1d175d788a62a860e2b3cdc4ded42517574285,
0x2cf4a4df3b1514fdee7615b7da19098215c97d072210cc3d71e0a649290014e4f1a875ddb8a618,
0x3f85f499260014837c98515d17853c099d813d1f002b5026a954eaa0d91fab129745e18b5d809809,
0x515d17853c099d813cf500236445130d94e5e0dc8a62a25c9700147511664a400745e109863760c3,
0x17e798596e00e132ec003927a634e40015b66e7a4100041059164004983b09e6c49800521583d498,
0x2ec4f539517ba18669c4814bb000d034d517b99a815b6435ae721a94110aa4006390bf2edc730caa,
0x370845d0000d8bbaa53f3f9e01b0d669d6b739cf370842ec00ac2baac6bbacd26b3d29164fe75de0,
0x4b10a536298aa310f5c75c9928280d0397457d714ea0d945a729a6030c6325c001b0d669d6b739cf,
0x6ac9b5026a02605a985111e62980025cbb416a954eaa4fcfe4f9d175de0ab24ba9566b3d29280ab,
0x53978358dc5d5d01e47187ca600174ab15f5c51e4e968281024b5fa4b27e579a76d14d0dcd586251,
0x89cbf71c285d00075e18710bb0002313c4f002a954eaa4fcfe4f9d175de092d66b3d292991144c36,
0x720fe6a504429f6390bf71caa9e56e25581a44970014e0ed0a2ee2d92a347842618ddc30db417d0d,
0x3415158dee3a99a4e6542980025ca6ac2b141610acc3613d517b99a8157434e6c6dacf4a50d165ae,
0xd93b598a65383b428e41b0d610d6b739cf9bc846da79434aa71d922fe7b29800545ee865b839000,
0xc5cd34989111fa981a71100034cea69d4aa517400036545ee34d9a69e0539000ac2b141459842b3,
0x811a625c0025dd876c26095d27852929aa954d3c4ee3692d663912c541ee5d15f5c5684052d9f95e,
0xd9517b8ec34e195555b69c1c42a0560d94025c983c5d5b86b364090012c5d1507b95f66501578d2,
0x20565e7fa156b0c5cd49e891f19c0005d195c75e8008d8df3153f761db099d27853b4a5663e097,
0x73d4d45a18a001ab500900036538ed37218579a706ad44099c7ad5b5e90a6e8005e1135ad6e739b8,
0x8169665c310d68853400aa553aa8092613c6a1d175ddb780e2b3d294f9663f5b86e9114b2ac5adce,
0x1b85adcc37175534bb6d8fe7610d09825785ae6b1c88903d4dc3c71df6a41925c811828330cc00,
0x651260014e0ed0a5e9eb0ce347862718c5f30c3300033358ca365515ba901ea13055d88b40678033,
0x2096e3656b73175535b6435ae6a5c80240056c27410fe4edd8245d2099040007a20a132080049a6c,
0xd13812350df8800f5ad444026b0aeab1416bb842b30d83337cc534d517b9264a4594110aa417a,
0x88d1523d040017a89d1b88dc44606b434ca364721e96e8a6130f5c70199294a0a034440026c06c33,
0x2f9b4460445e57237444000e32b104881943296b65dcca1d755d831aa1180010d2f8be0005f46cce,
0x52d43a3126002a954d3c4ee7146000ac44facd517b8335383b5890a7da9095d3b4f90b33cde9519a,
0x5ec317367c621bc0014755d413b8ee000200de206e8004796852d43a32877fc9e4dc0009c1b47968,
0x63e12455c2621cd0c42f7f2280b515001e59f17b70800641bc6f000a1e9d279bf0014a6e9103d1fc,
0x3769d2b1042b9ba89cf45e8eb498004983350cd7375ff2b0ae3b8594ed3e33cde6fd4a441bc53d0a,
0xae82618dd8772bb6d518ac44f522b541610acd517b9374554e0ed6295d0a7d9267e0440240050cd7,
0x3816007cac411b588290650ca8ad8665dce00e872014b3ac30370be1d1218684400009519d17853d,
0x8280d02a520380684444002123d18f8290400044908c55e99438ce0880ac410440012b5e82871ce3,
0x908c552d7a0a1c765183a1ce3381600781f7203a6d58ca429d4357257ca56c4b542d047a85f63616,
0x13ebb522b5415d4842b3545ee09d9a4284450cd13b9b5165f6a752652d4e06c44001f88004453833,
0x6c40b84d0d010806a67e2854b3640b002a916515000fe4605941000745e109863761dc462b0aeab1,
0x84c3930b417c00ac2baac44f415d4aee10acd517b8276690aa417a019f28b00b3154e2ec0b00183,
0x1a37042669de749800ab18273c5f6244268dc189826085a76963d460007c0fd6d041899a58fc5f,
0x669eb8aa1f5e88a650477350a3344156c735306f3850230cc9a20632e99893ddf5fcba002ac28137,
0x3885f17c002ad184297a2ac0044527539978601ab52855310a5e9eb17dcd0c45f001374451349d4e,
0x435a9284ab001534f24b17c004113e75de05980b54eaa4fc23a95262ad115385f2e99a1e61f02c00,
0x12d7a435f28fda965119539ac888ba0005fac2baac505752bb842b309d0a5e9eb669f038a3f6c583,
0xc53e097545947ba16245a55555b7c90a5e918002b0aeab1415d4aee10acd517b827a419a42811,
0x461e3705a70240046119460007b52c25da75d0c4308f657da5699018595e64e04310005459a7b919,
0x78dc169c0b0000911146344e048cf550d297e200ad6cf4540b761db098217493b598ab58cba6a0c4,
0x6194884ba0012c25d743e168625cd9f8312ac0002c447b52c69d743dd5f11000545188641811000,
0x4ed46344e050d29599f8194b47ac3d110ba3915f5c4f77e9a7110009be0569ce4000ab544e4864c5,
0x50df8800652d0aa7aecf30c77429aa635df5ca0a036514e9393b444001484fda8761db8d826749e1,
0x5462488c1d17c007866f519b63810d195eb6b1ae0f62417c00aa5531105f92dd176c985193e344e0,
0x2d1eb30c3d668566aa2989d94b3cca8559761a8e9fc6118400750368145f09828761dc7ac4f7103d,
0x41610acd4e0ed0a17c61519e109828761dc7ae2713c3d668185462988d2b651c43286b17c0038065,
0x7703347a4275119258003404f7621c099e15186500148560961840017d48515e113dd80985f002b5,
0x38ba7527a0d8d3815b64365b6a56e604c5a44952e800668c560d9484616028ba001d1784260a1d8,
0x634567da905ca0a2e9d876e190984b4690d1a0a6669943145f001d47e8a66a4c5298008b40d78006,
0x9863770dd2b0ae85409001f88005f186b541636acc65545ee25946b3cd1381292d077454c3429aa,
0x89e420e81885628081b19e0f47f18f5c612a582f11000025c672844ac2baac6bb17d4335cd1519e1
]

private def ch_0_1 : List Nat := [
0x294f4945fc0305f4b51297571621cd9383559e83a08051100026d70735dd665884405f0003d0a229,
0x4416a1a00017d2d4497190a4e0a1c759c1fa0a451d0828a4805b4fb5a9cc73c326225d18c00111ca,
0x88d2d0c9cc740a31c06a3ed109116a0a40090a4e07e451d0508a61384432731d01349a4b4a31c0fb,
0x94c0d03a52110006310d110637f00d9480e94c2971e280a01889c29000685a28201a138444d0a49a,
0x6cc552d5d60d94a1e9d65dad0a5c6721c98881f89e420827863e140bdd00c84417d714b429001fc,
0x6a5ae7206a0005f449c26658873d6b1365e4b5fa0317b949ec6eda630468001715e0d91340009d9a,
0x26a821e80684468000d352d5d5a27c3da82665a61e806441ec84d8873d6d5b96b614fb208006d90d,
0x7da91604820014b575689f19944188735cf0d56ba0cc85b87a000687f00d9480e2086a8e1fa52d68,
0x761dc4ed3e42ccf3782975068314c21e8829a0d90316b7325e5d4290016e5e0957e9b64950d56db9,
0x1e8004666c8148251acf6d8d938125436795adcf2fdc70e4129f8680014335cd13b946745e145426,
0x3807a3656e84c504358c7245d39c7a001976186b9fe84175c77243d0a18c8850d0604b77228b501a,
0x41d0b571a12e50f72e5a2dd73758360003634c683146a815836507a745e1099d8770330cc0051acf,
0x3791c4741b0013b4f8cf3795d18d574765059d704a863001795d8dd21e95264c084468000f22d50c,
0x761dc1741f7201b38ce05818c52d0da1e7e295b165c3657e9d6b6451d0508a46818c594216151d59,
0x52d5f9f925124083f93b760917482602000782390125103dcd0200784c08001d178496909c772826,
0x6501b51acf344e04a515020d31a9f2175c77243d0a18c8850d060b27722806ad4a619761a7f02000,
0x1d72ee1806ad4a619761a7f06c0005c6119409ad5058d90eacd517b8297e2000cdd409d9a31583,
0x4346a6b9c88fc180cc001748a71dc90f4188a5948f4ca2c997619254367f6818e972120302298c29,
0x50e3480172b3c1b3f9d88641c0a5f20ccca652290f5ca6c50d6b18c8882900197619cea108012cdc,
0x7c85d38ce051962746200d8180820088e980788f09212090007222207dc47c833001e1518d138249,
0x58146589d12f8748a61a891940c1ad3a4eb159218ac030cc00328d9652290f5c7728336310d6d0ad,
0x26b309d0e0a426761dc09197619cea1e84200dc0cdf27106a88e3f46c240002871c5d07dc838ce0,
0x8fd83652290f5ca6c50d630a10a400085c6728181583d8b8c36b2288909309c00521517b8e8ad5d4,
0x802cf0a45d229c77265c634c9689256d8278aa25651ac8f62e06027000270f63d8a59409c007ac27,
0x418b8099dc56da36d0ff619cf4964c15024000e87500913dd8619ce73d0e8ec2678407518d138143,
0x389062e0267716b739cf56d6e3bcff3718a189d549572151ca7ed236d42900024389f009d1f515e1,
0x158006d90d6b1ae896240f45000192175eb7694d6d925435806e5ac6ba8e890940cc005211f515e1,
0x1420565e7f1588a16458185252bc74856128a438072191580068980768610028e325aa164007ad4d,
0xe5e184a515190b3461850e0006863000e213dd85adb873026784dc5d546344e050e00b3c3371dc9,
0x2c9d87700518c05000e335c5d7254380059228590005818dc7174e05814678576966a818c0005828,
0x739cf37175015b64950d589ac6b8d13822450c3d71c33014008086b65e7fa1e840c4591852595caf,
0x8a5a90f5ca434a7184005196278525099dc6d059000d138143175c70a03d9be29650330016b6e1cc,
0x929d106c1b000bb1a8593443350e0018426761dc3f9c48d22389d1b0cc007866f4a58365104761d3,
0x74176160008299238ea31602f8482f000d13824950e00175925c8e76310d29dd8772652b40d97181,
0x589d17852595c26761dc42cad966907d8069480d1620a0bd92a60e33ad43a7405001795ca9135c35,
0x1c813000240a4e8ad409acd0e0ec56545ee014ca3644d5b9ce0cdfa60d9484e2904c3d71dca06d46,
0x7dc8631973281b000d151962165e149426761dc13d517ba87a75ad96623751f246d970a1ca880ca,
0x6c5c66a429001f07c9517b85d71e870f5978a4ca6502400146165d1785f07c826761510a1c70da87,
0x43ab5acc3b04d4357d1e9f9253c9d41250706ce0091b4770293882706c005444ba1e9065d353290c,
0x1dc1b000d13818a1f88da181b0014e0154b06d062e0e852142516007851e099d8770bd014000251f,
0x755725f5fb494e5151b272827001623fcef4958a6d5c57ed720900068e4c619cf0a1eb06d623fd25,
0x169c80918c344e02158a755725f5fb494e5151b272805001b406d6b739cf5b8dc1a824344e02158a,
0x5842b22e11fad40500005415095211f515e1389062e026761dc230277c1fe5adce73d6e37062,
0x41b0d66d8439bc040019f4787d125cd73dd462d9a64a1b03c049440400148515e113dd809824,
0x814500f5ac9be248a01d0740013dd8099e1518d138143800250110d4955f2fdc71b0d6140439bc04,
0x5c5437e8d116404000276d8596d1dc3442650e6f0a4007ea025e0270010d49562344e050d5f2fdc7,
0x89ec93725b2181672a7f0809ea01d55a57d3bc040000943824ad5058414e01151465ee7501d0a51e,
0x504ed0140001404418b83a2b25214578426761dc230d61b0436d1e99dd0d5adcc739cf451eb5d56e,
0x6d01b0016e37062169c84958c151b5728e57ec731ba2a3e9905f829001a39a16b7396e0740051d56,
0xd005abeadaacfe4ed0b4f96253ccf378ef5794c40a880758610d97731ce73cff42485628297c01b,
0x71dca07c5d721ba9e0f4634ad3a4dc650748a4240014851424509d1785062e0d6099d8772b21d80d,
0x110cf379517b9900914b04e9d66a597040400238464135291059c247ca279651ba4a2319c2400028,
0x20047e1fc06ce8ad50502543842b35390e344ee0ed4658859745e145525099d87713b42d3e13c0d,
0x7396c369790201b4381388d4f3526db318a04c006d52306c006b4d49b6cc6281300206a5d8a02000,
0xab6ab4f8cf3785f44a5d620290026d628c66547b83a111540a858240011414dca89c5e46ccdaf96e,
0x89c55179c604c00abeadaad3e33cde2385f6414a4496da99006983300147558de2208b4002f002af,
0xaf97d4941b021795d8da06c00189b48240d04ce25adcea1a805b8573366a038060916253cb60cc2f,
0xa016e2041b3685a219c8660c8a81a906c005ad87388da450a2022758754f090003342f89d1b155c6,
0x33013001475581b4ed204915a529b34d1fd5897d6666d3f58ab141b000cf5292042e8b6282473a86,
0x53031735d004ec99901babeadaad3b42d3e33cdea2e522385f62824739124c48362052729f9699b0,
0x4364c3602853e2746ebe5bc1b531699f81b0026d3698a661769d6870203106c0068d68479719f909,
0x5a19a7d50971114646278a11b04c00624e2619cc7381b5a11e5ba80424863358c60ca1090007c1b4,
0xa1c3906c007f044b40320e6870bc007e01b06c006196b68c24001427e20004c24735cf0c5869f8e2,
0x20d885edf94c5a6149ca331b00a40068c437c1b44364c3601606c05abeceab6ab42c2f0a40c0ca51,
0x14f0ea4690c88079038484e07800a66756d42f002afab6ab4ed0b4f82933cde17c0c0c91294990,
0xaac48ab0050007cab2ab42e8b6299832d956350e0bd4c5796912a7765d8e67a9c7101e8822346c1e,
0x2208a51b0f5ca88c20712d0a704e530f1080005f59e7541e0014755805800eda001e3f4de10d3b,
0xab40daad3b42c1d1104365d8c0c81e494200bd6f215d53a59501000394f11cdca5303da72247102f,
0x3a1527bab252145745e1099d87701335824731ce73c1b5d56e3708618a7f4345a72005abc297e1fc,
0x9c13b76d3f08c090013c261db50009001490240500001009bd6f9c0b0ab0aeab1aec04525062e017,
0x649cd9461b03c17000ce324b05b1cf8541604c004fc2303400004026f5be702c2012a954d5455409,
0x7c41b000188bc176b628648e38f18773c791080730a36945421541245e7e52c17001f13f085b20aa,
0x73c16108078da51508129f94c0e4dd8a8176563e05c006299b73e2a61d953263e13817074006dcb4,
0x590dd4d94c5a5429f81d001d505d522cd647ba194043d0614f8a63e6541b0021c53c1b074e38f187,
0x1c67281b5bc130761c53c2099ed16562a04c00531699f9424da365795aab0d25f1a67b020000b3,
0x3766753d6c660516dc752c2c89fe290e1ee86687a114b3ac14046da0b5427e2120c019846240b811,
0x8a43d04c0004c210441b074b32a23e04400870fc7b94f8a838074006ddb28f81b0016f07420870da,
0xe195719ca324b42a8a48f8188bd9286c4703d2f94542802cf07400549647b90166d4f32ca8655ca,
0x70c2b21a90b013000117381d0816c35d6404d36a2d42044007558704e1c35ce353d8a66dcd7ba2a,
0xe1ee86648a1c1c600310b2a0021a9224c8020005484c2ce193514f9217d8d917a3d427e20069e8b,
0x4c000841b04c0004e1c35e6753ec36616c731ce73ec88d9175d96f509f8800dd095b71d4b08a615,
0x56d5f021d5b2013548b37ba193514f05dc6084a88f808002d30623e05c0035df161dce04dc672817,
0x1c8248d43763e53d958a6220f4906b6338507963c19b34f6509a68daa47deac109cf5a81100011,
0x9201350aaf7e200ab6ae5c41c225171fe1240c5c681c7088391925198811002364b2ac5287f3c013,
0xabc647e200ab6ae5c48945c7f989036801100021046c7634cb31ad2661877394fa1e7fa114b20414,
0x5a9cf294079441100011719cab1d8d32cc666187739cf53e879fe840594b0e481856489441308942,
0x4d90166142abe0053ccbab6ae0941c65584635c683e2988a140f5ad066331e4c23d9a62c6a47dd38,
0xa4d67050006299b649cd73deb71dc986c4761d8d324a44bd331901300152591ee8659b0454c57e87,
0x7adee8aa250e1ca1701245e7e52c160014c57c1338e3c6618773c79a1e81108f65423669910509ec,
0x73dad01c428d94280025944160643c8a438728120e67e04400866870714b0e5c785117b1c5c06400,
0x8d5a6058006757c78819000340d6a3058006b5af89014001d50461c53c14b20d78f1f16618763dce,
0x3081b001520f150870e32794f61dcc73a295d96f65438728ce05016a214c0e6510fc194b8f05c1ec,
0x9fe12181804cc230021c38c9e53d8763dcca1e7f852125d94b45e485c41ba8060601330740069da9,
0x5a4cb369956118d5bdd308c005314b0c5d045e485c4237202c248d408c006341b32d9861d8f5daa0,
0x30070fc9c9ce1b40d9156d170740005a190701d5902353cc64058d7215f248d40580008e879f998,
0x5d96f65438719ca338640501d52d171701b86e8d1e4c23d98c2c5de4e180050009fa8804834946a3,
0x142abdf88028bab6ae09414b201357c13000167adee225520f150870e30654f66187731ce73e29,
0x418b80210e044138daac050204d95a5901999c080015b57ec35f4da7b40b5bda7308f660c4084c14,
0x5917c91d4f318d480dc82481100147504cf04c004d95a5917c7d2473514f0440037cd03ccbc4e947,
0x5490ea2cb304cd44d94f569645f24704400531699f81350c200500099d49549eea2e1904d360455a,
0x579517b8cfa1d642781600149518d1381014a59b7b95a5452c05000045d579149044000526704549,
0x73a842008140c1b0014c0594704ccf37a7e579671f1cf405dd61d4f614fa549ee91d99058004dada,
0x14a7f08a519840c030004054f0b01806ed132d9861dce73e842016f20d0306c00b4e4032c8866187,
0x1040c53cd4318b34398d249c803000031c80b0d42cc924380c0001805ed32cccbb4a336618784839,
0x940c38d87739cf20c416207c8f1dda196f5f08040c0c001527ba190701b675dd5f1675c27e0c5cd,
0x5ac803136b695a6754b545ee78a8727998590da32ccf61167a0815206130440051c137e20033cde,
0x3454c57d2950d015695e34a9369811000115955f99cd7b219e61dcf02d7d8f041108f80440004414,
0x91c160014c578142e0154d81604e8b0500056ded0782705400519433b29456c140013a044b852546,
0x8652d7e92f5c1fc668f805cd78f18773c4103000288693750e2cc17001d5a2e6704d524d95a5f164,
0x4400044d33a9a74e41403165345462e015030003b14653cb805ac803136b695a675517b819115e2,
0x52831741e25c12d1357505000735cf26d6b4b44d050007b551465ee864c57c994175c77243d06221,
0x58000841871817000ab5a1718c27e4cc317345329dca05800545504b015000ab668f8051881f27e,
0x50df8055ee866325c8170581157d1e2440b46408000d33a8e469c1404411000974b0c43e1740595f,
0x6f5be702c2012a954eaa026baaec0d761db099d27853b021488daac031064294951805344e059929,
0x69626104423f40d000a0388fd619ce73c83620db805a6030004d9025240b0000e02a110280000402,
0x735cf040476156a981fd099b37a011001a53216e739857f5a6690e6044005adb8731cf5d5fa69ccd,
0x3540c051cf4980d5a0e2a1811108067ea265c5fc00c0a030006156a7f5a66ce550500069c1189842,
0x580070da66ce55054004980d03400358e26247d1088449a86898c8019a500dfa029fc5c411000ed,
0x30164896b3e5855a81503000739cf0440d280fd20c416211689a8600c06029fc055707e5a6690cc,
0x619cc739cf1058845a267768600c06029fc5c12d9c89d030003e416739cf04411001855a9dd05800,
0x1495490605c00739cf20c4162116899dda18030180a7f1707e5a6690cc04400ab00c33cde0440d,
0xf9f917df87f0440289d27dd0101001c03569e0b65e88a7d4b05c184194650cd1064005315b3bc18,
0x9441d0001b418b856c0b3fd5e5f2c87541c0014650cd106c0089a1f065777e5a6690c10640031da4,
0x8781d0781c525062e15b02d7c7559b6558732c19001f89f831078007adee0a1ca05c1c8027eb3c37,
0x5c59c371a70740052417418b891d5b02d7c675d50700077567064411e1cd3041003c4711a5f7e5a4,
0x674d77556c07400664350701d06d062e15b02d5e674d77556c070007e2000c6cf06a88b5197499b8,
0x418b8a2d5b61d0235d5e07000031134454e86019621cd071ee05c1d518d159819001062e15b02d5e,
0x53a1806ad40754905dee418b8a2d9b61c1e59e7e53299b601e001dd91d9907800071463452907400,
0x73c1110588458137e226776865c00600c0a821a6690c100c00058f906413802cf079116180d03400,
0x34003884d6692602800731ce73e809fc6d3884da29266b19a7ad2887c5b71c0704a5101800035ce,
0x4df880218b3c1ab50060754905dee418b8a2d9b61c0a03597a154ca66d800c00499b85c4dc815a7,
0x1009bd6f9c0b0804aa553aa809aeabb0213c6a1d175ddb781454f8cf3793900eac44d1149d4e,
0x5a98505405000417349b03d32944a903c0066831734fd105881f226056895c1a7695f9699a439806,
0xa29b46b1300180003597a167f52ced4e4067adee87c170601c42946014d1382315785d71d7203ce1,
0xb3c1ab5005358e23e40a52c9c7361f9fa851040659d6a7396d36da67f69365805000157bd856cdab,
0x4026f5be702c2012a954eaa026baaec084f1a8745d776de05153e00d44031134452753a187e200,
0x5c526669ee87e2a05c7901d9406ccd418b81bd5ba200b8dc6d3818a215d59617cb3c1a01ad401c00,
0x8515eb280a00007034177b80a66871741265d4070001b4195b02e37578d1034003b414731ce73d4b,
0xa1e9b6580f001a66cdab36d305b5b401a07b52cf018004e40d524177b9062e071735d056c2a02e37,
0x1dfc03a5327c660ac0a3b414731ce52c9d3200f0199a6522a018007f5ef5b40f0d288a799603c00,
0x9bd6f9c0b0804aa553aa809aeabb0213c6a1d175ddb781454f8035100c44d1149d4e860053f4e1,
0x702c2012a954eaa0213c6a1d175ddb781454f8035100c49c0635414739cf20d8836dfd6980700001,
0x8dd5e35266b2275674c6055955f2298e9f30f47571c411e1cd43846042037225f07c01000026f5be,
0x54eaa026baaec084f1a8745d776de05153e00d440311149d4e0140601d390354905dee418b856c0b,
0x4026f5be702c2012a9
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 756 69 0x2000000000053b40000000000b7e8000000000007f20000000000300000000a000000000600000400031700200006000000060020000030000404664200220c1000400f0201800000001000000000000800004100000013003380000803803900032200338180180300603007042000010000000000000000000000080002002000000000c000004008e00008420000e00cc0cc00400000000220002020800000088080c00c00041c4803906010c0080f84000000000000000000000000000000000000000000000000000000000000000000000000000000830010090c002c000007020775e7200000040ec0f1c00000000000e06020806deabfa000000000000000608500000000000020000000000000000304280f502020000010200040a40677677303008801024b777767777020b0002fdfdddc4b2cb6cb2ddddddddcc4400424b0402c1282041a6b6f93f3fff000880800258048609259051601649240043bbbbbbbb3bb800000000000000000000000000002000000000000000000000080000000000000000000000090020000000000000000000080000020000000108000202400101c19995981418198c89c8008000010180114001dc018000001c9c001d80c00000000198000018c081c2004018180198018019c8818019dd9801c0cc000008c4400006afdb5fafeffaf9bd7f183
      ((Nat.shiftLeft 1 130, 0) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x1fe589f17da11c54006ed2b6e1b086b140011d4d621405fd52b1300169bfb00c055d5a9703ef12,
0xb35a149715c5de3c59705286dc58008a645c5317001d871de35c14a5cf01249d083affa0a5c1af16,
0x1625e1e1c6c0076db0b0f1a001d306d5176db0b0c1b003146d7190015d5c1e3c600058163c4ddc,
0x15b5bda85bc0065196661215d40048527689045d5040022099db9c70000e43095c24b12e416459,
0x8e1fbc84007305caeebb000390d2cec800077dd68ea0f0a71f00131488a4c78005c3185aa297031d,
0x1a368531b36ce265de0e2468b6b26d5720016ac355e5ad723f4fd0020f8671c0c322001c96be47,
0xc8dff859c0c2f0c3f70d00206c75c4701bc466236cb230015d5c3183fb17589f6c340081a266e626,
0x3c95d5830175a13bfdd184913481fd6f21cc900067165c861d87ec30582396f2300170c630d40629,
0xca400679985bf28001946696fc9c008cc291d6894bcabc980045a157f46d8ce1c1d5bc48325001df,
0xc95d1839f9887298832a0c32d001dfc920f581d6cb0006c1b24af2b001d174e5aca80081a1c885b9,
0x4591d855fdcbe1a72f0bc970c3f730003296e6ffc7701cbc007e621ca83088226cb80057560c06ff,
0xcbe1a881dc72c30c8246b361c8932a685bc97b2b8a5e3735ca5cd1c4add0c58d768eeca11f4c5800,
0x772cd68525c5f0dc55fec051558aff30a5f05e1b87c390c32b9b6c42cb0d001e37794acc40081a21,
0x97f0c3f41786c390c332cc800c4d15c4c002648e58a457c51230a5f9b41787cb26c2c4465b2cc800,
0x7fe0e85132499d110e8b68f318a70dc4c9958b3230925449484030d00216ccaff703015c3320030b,
0x779d84713f41734001b2715bb88e4580333001d974560cb400bfdc0c0570c4c00cb730767167f5f9,
0x2fb5897858e00cd8008862273a22001625e1086c9bb876456c20047223427350011947d0842000,
0x5c11d44dd683df57f62b058788eaad10c0ba1ab068f37002f07be288c9a6658278b19766598511ef,
0xbed5c58b36bf5f6845ffcdd6085b1397c172aa14455f968df447513a19df8f5fd8bc42cdc00801d1,
0x7edeeb023509f390022982def44a3665e2b8b8277f1998e738001b086a1d87db86ca4547dfe889ef,
0xa1dd975960ce8004e91d469094e800bc2f17bda6bcd1265e278ae2e8c9fc66598531c96be308319c,
0xcca3a8f66d0a0c6b1332001a37d33a887367e60e8532da2e8c10f3a0033a77d60745d684f3a0028c,
0xcb5d158163cc9df8f68c695286b5a1b20380dab7cc8004d6217e5ff85216c4e5f05c1386e6096c30,
0x8872e0c5f78667599f1304dbc9ad3a0016058ddf38935cf0008f68c0f20ecb73b00162ce9127da11,
0x338cdd1c465b26ee1d91739bef09572fdc293acc9fe449a37f22f09eafcec9983e14cf1d175a11,
0xbd2f667b3e5119667227cfc006759789f3e00128920e6cdb3d0011544a31488c26b59b57ec268737,
0x464281ddb08761fab407d080084613cdf410011d469df2da3ad0000575605d8f75d800bc2f169af3,
0x465b218e59955c87d82d9ae5198cd82f4006c0bd876cc97db2058588b2ad014bd0023a1a0b583e7b,
0xd1df86e2047535884aa745637fdf9850f12f66ccde5f722596c816466ad6c2cc160058b0bd000bd,
0x85720c7341001b086a1d87db86c816acaad033370011544a31489ad66e43926c2c65a157d76d0742,
0x9252266f440015cc4b12000fdd05dc8bf2009e33c70af7fd20d040087223819bcd0c0077cfd77325,
0x4a19d8cc270a4748be894b8e87f0e606248a29d22f2572f0003c92044e126f21c7f62f09e33674af,
0x6763309cbb8bcbb000991de3ad14000a4748e8994d131674e6a245e0611fa28633a0bb95cbb00122,
0x6f21cd1800d10298cd63677044c4f71dd782f00057560c09d683e13c11763df445e0bc66e49d1531,
0x8e90e1a173d20002eddf3f63ac08bc83dd658f468cd9d4c50e1a173d1c0009c1f2e22f8592044dfd,
0xa30788502707cb88bc927e61649a1c2b5b690f470020f84dd15816377cfd8e878d24007596077cfd,
0x6f030d2233a0d9d261224bd9b90db6d200007c759b74800347d25d6d216058d3177cfd7663a67633,
0xa0dbc6d8984bf4c000684c59d8cc270a62f85325d234b0015f5897e3fb4a001d97e46b8732981a20,
0xb2891aa34f66194d352768b23d4000d3b4d679a456f4f0019c6895bd3800485446ab4d001f91ae1c,
0xaf2c932d48004be6b6db50a0e8b178ac4c892a95b570d81d440010c408f68c9ec428b22f01c23,
0x655897ecff55001a15c9deb3acd7be450e2466d754001c340239a6dde19695a54004494840353,
0xf99b1b323d5aa8c9f23000291d63a97e6b0741696c3ed4cf1a5755d59ded5239d5c005718269b56,
0x1d65fd4c1d3c695d5728572950019c68b4e5959865a32d5e8310c989ee6bd4c9e01c4a0593396f50,
0x4310a3dc8c0045932765d12b0718b22f85e6005e954987526283a5400c8f4d662f0d3e3d10e83,
0xd599b1de4392428068b596e5e3a8074812f246a86555fab75173755002ceb284196cea4812f2af50,
0x6927e597551280703ea8651247b850b7755001ff3ab438925b05b58002830628a1821798017d41a1,
0x9ae5f6849198e5bd5679d66f05715f179123c5f6d46a5ba1b0a540065998d37590034f65b4d67998,
0x2bac3d4400a54928ae2f09c718a135770aeb0f23d61204bdd97468385e60060ab90e4905eca6d826,
0x230665b0fc24926ce66da1572f0d66329f49ed680072ddc8761fb0c1608e5bd54004c93572ddc,
0x7bda6663598cb4d2799c68a7b608c977a4fd7800bf712bff5d000399ec0e02aa8d70000fc24b2f5b,
0x9f44306a839b465d7c00c075dbc1a6663598cb4d2799c68a7b609ded5239d5000926cb66f01d76f0,
0x66e43b29a12475fbf6fed821bc827b0380aaa354000a97362dcddc354360002f0cff598c96d27a7b,
0x926c466c1686f01d76f07bda6663598cb4d2799c68a7b6088e77a45d5000d6ac3d6e5b04e59d7b54,
0xd68008822689800a57511c62c8bc6d459d9745c82b2179d89bd56214b26c7ff533c7540fa5b0fc24,
0xd69a16099b90e490d23a0927b0a40ea0ea8260df4bf5b002ceb343f0e03991a3ad702937e8349898,
0xa0c92771d90f23d482cd0f5ff89a1cc8086aa75e00198d662bd346d671a245932764ac7e62177226,
0x66e43924348e8249ec291dcb503b4cab5cbbfa1f7375a002f0655a6d6f5b000271c421c8d324d751,
0x8761fb3016016a8d6c0083e13d535e8b22f1b5164c9d9744ac7e67685e218989b7735a6875bbf55c,
0x308f17be9b093436cadad6c008ea3d0a6832612f9b75337cc23c5626575bd321c91889d7c0072dae,
0x4c9d92b1f9cba2181a2677030d7c430e72090e46a0ece66c0c1d5a10f5665712f9b595d4c1daa35b,
0x5c800bc19569998d359c68b5ec821b05f57d5c0090e4666c0c60aa86843fb3b5e0035e8b22f1b516,
0xd662bd346d671a2d4f5630b3f5b7610003d1b243b0b2086c12d7c005c962570c266e4397f2086c17,
0x32086c1797f62685deb3acd8c4360e1b5adf620036157d5c30912d4c5e24a2fa0c27d8800bc198,
0x2439199b0e356b39a1d5c0010f5fd8a432ae76a0c278bc6d4cb5326cf15caf0d5f598ca9c27972,
0xd7da1d58685896dcff5f002ce0fe5b1bec3b281366e5f30962279efa71b698c311461b915697375f,
0xd7f51d562f1c75f003584812f765d15ca3a8f4298a34f663598af4d1b59c68932d4cac3c67626f57,
0xb281368491966d6bf55fbf8c21a23a85b2086f6024400655efcfea85b40c015d5b5a316d6d6001dc,
0xaa01396446d81e3d896913d596fde03d6382440011dca5436200231915b5d800066e490925b08ec3,
0x6634d671a2d786c00091c075dbc195699ef663598cb4d2799c68a9cd59656b9a1b1aceb083f1b25b,
0xcfc685b57e70de38e75e00356d81d578d7e125cd86e5f98c31244007209190d9b1b301d76f0655a6,
0xa504c244001b1728ea3d0a628d3d98d674d671a2d5f5e588c297e6d05e1b0c06c001ef27a9c6d891,
0x699efd8598d6632d349e671a2a716524646aac090d6580fc00d80d16d9db611692454c125c86be56,
0x475358852c765d11c4ac8bdff9d86d26f533c46c0fa5b0fc24926c466c1686e1f0c26d3083158af0,
0x4bdd974683060ab92679b2826d3da196d9604f4d97d9e693561b15f5b73f0fc003085e4486c0035f,
0x5c8008ae2f658278a1467b8910023bb5dac1b000d6e0e0fe2c8b8271c7234c935d44ae77358b0d20,
0xc2b0bc30fdd6c0067b4d6719689ed7002d76f16a5c9b38757200210819fdb5c00bf9cbbf22158dfd,
0x6b9b34a65925410853453cab29c033d7c005b9df8e81e1a17e4396ad6d0ca0492992106f35e00309,
0x9e28ca0468371d92780e03d6d89512aa1a1762c2ae82b95c13d7e123ca143783c042b295833d7800,
0x7cd8a3f992515e025638d80006b1af49f5f0035ebf9ce86e1fbf030345cb58d607f49277e3a8f61e,
0x686c2d7f617bb60a3a786b9a24992c2605b6ce969541fa38008ee0c689c97828c765d74e761001fb,
0x8c8246635ea396e77e3a1a17e40d0e49923d6c9c27000bf9ce86e1fbf03072d63581df8ea3d1a16d,
0x8b22e09e2865a8ea38005816ebf2fed78008ea3d1a1a41096d686c21b1ee492966b28e0019689e2e,
0x7f49288678770e7b2a5706761000954c935248e7a325b0f360001d6d79dfa3b4d6589c8ac9c00198,
0xa6000771cb8761fb3aca3182396df9819ae4bc98d8a968e01f845cca62a373e98001ac6c52dd8800,
0x764382268cb396a0fb4896e9c002febf163d8361459327668c6886c7b9fba62217fd26d4dae27a9c,
0x746777a89b47b5b2b294d7db18769c002985f9e38c5b5a7264841bcd496aa6000d83613f9164cab2,
0xa327707da21b1ee7edeaa711e72254d8846a5a35a8ea87518a3789744a98001dc74eca95c23d2000,
0x846214b1f76ba932791255900a4c004751674dcb2b86095ec39e03ea7000a634847535765d183a11,
0x95eca9e03ea4c007472a83a118852ccb9f79d023b283e9e2811809ed4ea3002febf15dd4a9c7472a,
0xb2b20881a16e56d754f78c5816d6980023a8f41e2d4685b5a1b0a98d7a9359f52a8d1d459d32b860,
0x1028ba8c0047516855d395c23a62a3bf9cbbf2c3575dca600059d6ad21b988034a8c00a70609e03e,
0xf56db59d54484d7ae51b580008ea3b2b20b0e20684130b56d959d5308098c5126d5eb947610003e,
0x86e20aa0170b40c95ad6d8400b086c7b9fb7ab6247a9611827076a88e29a04a1f725d44ce9a001a1,
0x6843204c2d60256723630036159f5b765ec9df61002fe722fc9515d76677d867510e8b68a9a0d03d,
0x684345b5d530a31449b57ae51032a80f61999db6d90009da887649e44b53401f59e03ec82cab0e20,
0x8872e7df61d48ac4b27408f6326f64b0aca0faa39e1d918353a44c26b9b65b5de8c5b570d81a6000,
0x5e1dc29cbc2e6bc33523f55d3f4004d67426f523195dd8c0008c3eb2b61002987472a83a1196935,
0x89a037dd8348352d9400b2aceb34fd47516898ae80df760d20310fd0032ed8e26c89f77b30910e9a,
0xcbb669d67410e9a05f52206595a9c83f40077226c89f77b043a68178755d72f529af660011d459dc,
0x30a31449b57ae5103009aa03d8529acb91d856716e4fd0036499f224b081a6800b086cd865b3f765,
0x7b9fb7aa034793e635cc28ebb6ea3509cfd001a1b5a1d5b5cb7556a8c4f76d581a68003f5a15b5d5,
0x7f51680c0010c12aa0078775f726968e0274f8003f6117451d45a15899b97f67199c09a6ac21b012,
0x5b5d58c5b5a683daa00c01e1daddc934abf80c0085322cb9fd45a9a002c2d846c96dee7ed3ec8b2e,
0x83a77cbabbb0b611b2757b9fb4f8fd001a10ed6daa1d50300787631725b5afeb734abb0022680da1,
0x11d885d9a2f6196df958e109d2fcd49bcbf96a4f800a603006a1b88278688fda204a4ce03475d1,
0x4f9dcc82ca86e208982305c1296ea880df97f5164f80058e10bf1f06e6fe5ab529ad2001deca2203,
0x44a98002c24fa149ad1d885d97e5639d5ecd867f4f8007732089a038431c9ac007e5fd45a0300043,
0x80dfd7fe14459260f753aa1ef03251afc00bf2feca5f0a611648172d4abb001d97b2889de762785e,
0xa4c006b9b6872930034d65a278ae2e8c824a4cfdd793e684348816d756316d6bb58ebf886263f400,
0xbf1ed7c2fec011649b5359f027461130b04aec0081a2189834c8039b09dca4ee6d49bc5756abf2fe,
0x769dd75d1bd940082a4c6b24c001b670d81d90007460e086bf9e41c18b2a4d6d6000420f283afc00,
0x95f660d220c71b910e71a0c32aec00b0acd10283933651b1ee492966b3660024c7ba35491ac93000,
0x9c432b0acdb2842690ae1b16a7b9cb87696d8b620035eaed5dd4ad647615481d37fe72086bf9e41c,
0x841883b6a001ee7a911da4009de7606368000426906c7b924a59acd9c007651d45a1577320881b9,
0x49276681ac08614a5843dac00b763f6b1ba6dd2adb000d9e79b35dc4776ad9a8396c437e675dac00,
0x58cf7db4007476c4c9ed24963db4002b0895a9857836c0024cdada10d21b8816d730684536c7b9ea,
0x519249de76da1ef68021852799465b10cf10f68ba5aa86d00bac2bedb51d45a156e4e7d55ed63b5b,
0xb09a10d21b8816d754688c5b5db6dddba3b8fe0a7749c00244b75ccb74006d1ba6dd2adb8007bb69,
0xcf0628fc008ea3f774fd002f0bc59569b3fb5ef6bd49c3f598a3a2c8b82709a288cd96a4ebbd8b6b,
0x57da1b08a4bfb00a3b5bc0b0458f4adac00db9b46ea1a4a9afaec005815dc1302a38007735b47535,
0x66c6890e3ac83720019965d31dc4007e46f8525b05b700022189b6f0022c8b8278a1967b924db400,
0x93def7ad1fdd80092d2e7bf75001781746a4ff74002f0dcf730015cc771d0019965f59dcc005715f,
0xde400b0f3983648915b06d5bb91ae8ba838de0007af39ce1b0ce400d48c4b2f770022ba202395c24,
0x7ba388d42712c0001804deb7d001ef7af398751f2a77c0020d91719dec000340995b7a00246aac0d,
0x1c96be308319c7edee8e23509f7e0004b73688df20d9237b918a4df6cc6c14c725af8c20c671fb,
0xdcd9889e2bdf94ce04006c1ca8c7800019789e2b8ba326604b87f7e531b072a0b7bdfc8da3909f7f,
0x1b4714cb8600167d6f8500116854ae6e6dbe1000475397a139001d1b5a1375b83002af61050e0800,
0xb2a632178a001dd8f5a410927a0da008750e24000681ca283007a1b8e9cc77565e2000caa64e1c00,
0xc78b00388cab871c7868ad322bac3e255b596d9659cc86f69892609d9ff7e52f9b65b2ae430c413,
0x4478d7bae7e395c59af1bcf89001a3685a548b8e002f0bcafdc4af3e340067d9d69d44e300086e60,
0xd32146db584bf890001a0728a7501e8e96c7778f00071e19f98ae0e851327b7232ba8bb2b895b1cf,
0x86e1f893208f442a0c212b20e96d32744132ba60b2830e1dff4be5f2178b98c850038fe1f8981a1c,
0x6801cda9424aa5ee1e8365446c8c98852a84bcdf37c00bc16f5716f0038a6799c49d9a90f8ce25cc,
0xe240007368dab87da6831c723851327e4ae81b29b674c91adb680d64ab4c0015cd59a665da4b3679,
0xe24005bd988bad6658dfe26cd10a83084acda9322bb50e1d63069eda2a260c0df0034c9e442e3a8b,
0xd50df001988bad665b89d327910a8ba0c2183a14e283fa56950038758efb0689ca2b8a002cdb0b67,
0x676f64893166e43a56f0beef256efdbd1a48f700b343486f026876fdaf06c15637e60e85323a2c3f,
0x7e619c70df0002621533678df595a4b36956622e9e596d3085002f0beef2e36f3bdaf5a540037d9f,
0xb38420e246a0cd0084ab83b6f4bdd17c1ff58cdf001986923d9e6cdda9a0a0d2ac8e1435a460d36f,
0x892d6a0e76c8e0f851ec0c1f9ca963d3000084ab8392f745f07fd63b58005956837d274cda07763d,
0x13a2e33d9665f69b9d9e37dcc46d4971a5612124519a0124cb7bf56b519f1380049ee7682e70021b,
0xc022d704e00021afe3da0e76b372386722c732a97b870e4340ea4658efbbc014b2dec698ae87132,
0xd63234be832ac520004e83a147472358e8ba0cac2aed64c92fd0e26870ae2181614acbaaf870e63a,
0xcaa0ec8821c8e8333c00c803103e7b2140021649d304e1c5322bacb14821afdf98f6260e44e00214,
0x7656ee2800b36ce0e354002388c20c7ee380003d682a85940c17238ac5b4b5800691989e4df001d1,
0xe4c003a8f2477920011a480eae4400856123cb90001bc6ce1c98dffe3c009ca65861bce3000721d1,
0x2abae5b4e5400739b38751d72f9400390e4f93001a665d995114400391e3dbc8779298dce72d1d,
0xbc5a6bcd7abd6f65e800bed765d800771d977d1de6000779db7611ce5c005715f5d9760034d48b96,
0x4899b90f20e661b882cab09b92bb1e5aafee6800c8032882716e799002fec0385c0b25c1563bd400,
0x4bb9d001fc1d2484b9ca8761f6c8a98fb9c0019b90f20e661bdbec27f71e291ad8f9fccdb9b0019d,
0x4a105e739e8b5d272a1fe75cd4fdf171e53e74006c21db0db22c12ee7800921ca7361db0e3e2c1b2,
0x8cc270a62f83f9c1a2a76c39e87ddc475ce75b8558f46e7c0077f98475168579a8cc278bef5e6d22,
0x67531e00682d60f84e7b464281dc0e742ade840009c298be0f1a1344c5b0a9e3e7f3a0001224a19d,
0x4c5cd1a0b583e138c67b0a077c6742ab5f101e1d947800e2ead08004774073b5be880086e1fe8233,
0x34165631853d4730019e69d522d1555647341d8c4a8d01cc00bca95bd2f2001cec7f8558f46e8c00,
0x4fdf17420dc65ad6ca51b0acc03033ace710340695a70154b35e35be3c73bdaf26619648530681aa,
0x39f66e43927a1e89dcd099d89e3309c29e822c83e1486a1db0c6807e114d0b0e8d16855056e553,
0x3d4007679d8ea3d1cefec0385c2f02c3305d1d63476f58bf4b83c270f233d619d48122d4a4966c3c,
0x221899dcc82f2000430fe8b69c0083f5a10e8b41c00d2e0f0a633675314899b92752d6a8ba3043,
0x762c8bcdfd6632d3527c861f12f5b000981d683d6800459201b62f2607508683d2c007e5ff482f6,
0xd2c00d2f2e1ae76d6a6dd6e28e90714cb512ba24de1cdd2c008b22fd6598d3527c844b87fa400027,
0x6855c59af0bc5a6656d7bcd826834b89e33dce2c09e260034b7643b458ae1b62b8becbaa40b09aa8,
0xe772b39a1d6c0047535746112b01fa2751001dce62a39d74b002f688626bca43919dc0e43066f54,
0xb0f80ba1ef449f17e18a2e47d45244777a40022ce9232d6778002278cc278b22fdcefb58f4bd471c,
0x65946484ece934c00163992fc09affb12cb050aeb2516e01d9ba276d33397374c001d3caa5a458ae,
0x90e46b399b6870157166bc2f169af3b5d826837809c21afe28d332a458aeb0f80e06e88bb6d9e5ef,
0x33fde22c8bf596623212e1fe0381de00009ebf8a279d65988ac4b87f80e0778001dcc8b1c0e720,
0xe9800bc1a6b5d7ade09c59969e91de8c5c36ed50e940066e439249c27000599697788e882316e3a4,
0x7b16318ba5bf7a666e436da67c82a31022fa0c2789800573127793a8c5005e1f89148e6ee20541b8,
0x6ab5b0011d8852c7e61958e756d9ae7461104df70c663d300089a19d6f4c475359d6214b1d92b276,
0x6da67e9c00c8b2ae980049d4c6aba500027086bfafc008b22fca34d6716f65a329e1a25977e49d4c,
0x8ac4b002f0bc5a6dce278c998bcc4b87f80ea44b00373e0632ea4006848e8f754afe2fa8fa8000d1,
0x7bd46e0bab001b853dda21e447b955ab851ea800db52a929dd7691475e76df245ba1b8df00012f73,
0xda7ac001cfde20e8465355421afe3d0b4cb95a8321378002f8be6f9001cf83a11084bfde37800245,
0x6e119de1a437faa8f76ab19a16837cde000d5afabe7ac7311428778de000b045d850217e08f94a76,
0x51aae147ad000db6ee1b8c5cdeb000725af82a357bb7c0021a8761f7371e2a631b301515814297ab,
0x980b286a8ec35677a3a8f422852bfec400691a0b1fb0003aceb54f6ebaf0020a8d5eeeb800911ee,
0xad0497bc2611d828f3b06c8a196447001a177a3a8f6bf0e214b202211ea811c00121ee1424eaae56,
0xa0c3aebe5613184eb04d467ac00015123b0493af003aeebd84eadbaaee439194f4a9186b0cdec546,
0x68437ba2e8001cd86facd5afa77a3dbe6bf839cf45111275d49efb1001a437e3dda9dd451c675e76,
0x23db1c8e86c15295cc96514284a1001a437fafeb23d8836a77514719d796676a0ca57ac4db1e56,
0x73d144449d7527bba000ec631eadbb6d6464654fba356be9a1be4a1afc3883ac873db14463b7b8a1,
0x65b96de380df047285ad8c6e88f67977b6a60a3c775ef4511275deb9d847002bf6920ed5afa77af9,
0x29568132560e837880a10014f555b086b822204b002f0bc5a6656f3bd37f12ed78b22ebdc278a233,
0x7f9605753a58b01189f6846ffa4b2d711b99a58e871ff12c006a1dad9676a0c4332e14046596c84b,
0x93f982116057783c0462bfe929a2626e7780023b7b955a58cbba00053c4b6c21a32c88a0e45e6315,
0xde2b5eb2831003795eab958350ac2aa104b003982116057783c0462bfe929a2626e7ac000cbc5683,
0x23b7c611186e84b000a1595c6965b2050a512daa6fb6d8ec4b0004b7261aba1b7611b86d6464642e,
0xb21840e2466d6e80023ba59ee284008f679b35dedaa296b6c70544b45111775ee5963b7321b87dbe,
0xa0f6a9fbac77ddc47535db36c001605778375b8cd4b91eb000e632d5778ce4b019a6ffde0006c5ba,
0xbfe569a662354cd0008e6edb586e2091b57730176e0384511953ec8719f11edb705a4f96ead01f78,
0x778998a5626b5beba36c61245aee467c7570e13ab21dc6c9605753b4651f74701718cd6c21a87caa,
0x370131e11a962186e7ac00114461cc87dc9de0009666998a563741696f8ce4b6c0021b9a8dd37400,
0xeb1c645111de09d7321b87c487b9b16ea7bdf1d60c139d0f84954317de63ebc0098b6c05e1b87e6a,
0x37265c7790c7400e17acec800451114e5ee771cbb3ad9e14412ba5be3113e4bb100160575d1c06ff,
0x58da325780539dc72ecee14411e25b139321bf77138004d5295390353800ec5c6ec9cbd751d46b01,
0xecb8cc4f9013800765d1cee8358f6a25690c4f851e1324d4522b9dcddf1d0021b87f7cc75d97473b,
0x6c67b98c300c655ec800d7713c0629c63b100218e43af003af139cd291cc05e29b091471a5905b1d,
0x6ea7b8937c0c384957b27df840007847758481bcec9cc05d149a5c6ecc0086e6a719144477827448,
0xab7b20011de11c69a9cd05c5d8a659589782a5c4465f11ee45e100045111de09d7321b87c487b9b1,
0x6a9946b2c208aa8ed229c6dca3b94fed4006c1b253fb4001cd7301717629451625e1c6cce5905807,
0xe041d7246e10008a71b728f138e8f465123b9a3aa28c02a460cfb6001d07628fa0f6aa3c006c52a,
0x25690ec7851e1354c9dc2bb50ddc4b003afec785ecd63e11d69efb286e1f03b7ced7b66b6c2b2022,
0xb23af468786cf85334006d6bb6104e0004bafda410a0e85165284cd8e84ee132d7473ba0d6058f6a,
0x2677b589f14e9dcb3ac6325b04669000354770cd77f984d6832576a9e4cd0023a8f6bf25438c7535,
0xc04785ceff981d5e10006b6c2c771d00021afe3da0ecde6350000cd91a908f5a4595be13b1d001de,
0x87e3a8f478729a44751646565770ae36f7cd5ed9aef6d611aac74005835083b1d8a5cdc61de78e3a,
0x8394e7468fd6119480dbd4bb26eab4939eeecc0091184db5aaec800d420ec75d18a68f7371877a1b,
0xad24e7bab40023a8f478afda447565d61be482e8d4ab4939eeed4008a5cd77a1b87e3a8f5ca1e2bf,
0x3cb924765774fb5002b46e968913b26f9b1875ee6edb0af64f46715edc0009a5be4b9144cafed800,
0x3e662e1000e131d577011c6ffecdaded5d183a1375b2ec7400ed5deedc26edabf9e6c70701504669,
0x5e3b300021aff508f6839e6c7575de2646205411c07b758978a4affe0dc3cce694a6e54220091484,
0x6ebb2a3c006b784839d1ebfb1e17b3ad3b76e9de8f568ba1bee100009a72d48af2c8b68e92326503,
0x91683421f123d62c74004213c42000c8f1d58f848a5cdc61de86e1f8f5caafe0e7468fecd19ad0db,
0x8fc009a784581df8fe3f001d6475d33aa57e100058dd6867b1e1462e0f524d66974f1c96a5723840,
0x77a29eddad0981cb1c15046596cb1d8fce2e132e4d5607704b001d677d60e10008ff1316215a49df,
0x335dcde53a0d6207c48e9163f002bfcf2cd7723f0019eca22e5bd9612faea3e0f85021afe3d9e6cd,
0x23e74a0c40ec800d41dc10c409d71d0023f7460e84f2ea3c00581d98fe0e853232669091a8b58b54,
0xb36c705411965b20531d577b2e9b2a2643058978ab76f8000593f83c74004e93518a79016acab752,
0x7f460ed7b8001b2326c8edc00ad6ac93c0b7c5f6466866c21a68db8ac3b50028f58dd183a13086bf,
0x3b85823f77e909191dd51dca4000747afec785edaac93df14653a6c21a876cc6e4058ba1c7fd13,
0xdee4593e46aacf9e0c2f846621ee920020e8532326562a41635e1d1ebfb1e17b393df14653a71290,
0xa493aee213e131d47692001d17c51d9148e3e47b86e6273bb8001dc5770118affa49c3712e546600,
0x9e68ade42c9080058e922660fe131d8551d74f1cc888e95e4524df84669200162ab5780162e9e40b,
0xec669a3c00771d3577011c6ff90a69c7400a3dd184dd6a3c007fceab4e1c90a576da466e6200b830,
0x7148b001de8a5adb0bb7a42bfb36c70541196414a4a8f5823f77ddc4763f0028fc751d75a0fe40f2,
0x40e8f003afec7851e3b6475dcd6354b3ac6919201048b96c1397e63e2dcd17629ded627d9f1ad53d,
0x755a3a1e90001602568fcefaf22fb1291ade16291e1e3981737548b001a3d374f65a2b2493248d45,
0xa41d56cac80e041d7246a48004f51241906000a46b61f9aa29729c7466903c53d449062900058aa5,
0x86f5c0c4309548b000f158bb56c9bbb22450e1f6a19a30dab70d8007361b87e6a729c7465063c562,
0xe1478eda4945b864762b08860d6120292928a436ad5066c9bb876c8916af0e041919f196d6204c5d,
0x4dce08ddaf6b1b14a95b00366595686a365643ae705900034e65b3b0036109257adc0022dd1ebfb1,
0x30611744f745a1547581181d36e61aa1ab78ae2f086bf09a8395c8f04e55cef9667990a555b6a365,
0x640003c5fe25e0f8524567c748a23392251675a166e49d52c22d63a6b784bfb85c035289a8e580c2,
0x7e6140fc3f000f75e3257472a83a217e62600026640f75e0714d72a74f9195dc10016058ddc1c535,
0x18cf774578c95c10016058ddcc95352b0630019d4899b90e4918f527062f8996058f98bc907c968b,
0x3dd78606267460e84f2e8dc008551dc962f6f2bf85120d62260023db34cb0fe3309c652de2f84689,
0x169bf99fe170bc030cd1dc18dc3f2d4b79263366d9d4883f0023a324cbb383f6422fa24630fc00,
0x4a19b6b6c218c00915f6cda117fdd145b254822b8bdf509e33d4ac43263d696bf10a144a03629036,
0x42623290004a1adedec88ea3d0e2b209ebf108418a2338504b96c8b04d63cda5587223204810019f,
0x4e9cbe14816963db34c9772c4581d142436d0c36001d683ca4c90f28bd2044c278ccaf424005e336,
0x7fc3f7e5d197c132aa5b980268bf0d2040045b254822f2be3309c3f0003f6ca1d6c063917157da11,
0x68df48cdf6a18b78e8cb42400c4a456ca1d7da116c1286963d326c4205dfe1160d250920400d0f36,
0xcb22f4811309e332bc81001bb56d620d9a142712915b2877154e9cbe170b2070c0d80067d229219d,
0x8ae2f7d427ed5c1001dfe120f5834956cf2cb0818ae2f44c278cfb5181c100178cd5c48495b000f2,
0x4200c2daaca5400ca7367fe5f74516c943f8ae2f7d42710bb588c0032dc1ca7367fe5f74516c943f,
0xc2f0c7063a8f5a588d5bcb5d1a316068f8e7731eb195b002951e16356d5b0020f851d6afe2c97eb2,
0x16385dff30a1656c00c55fe4e919589b086a1f7da116e0aa56f1373a15819d1cd9ff858aa00385,
0x885d92c9f9852a3c9a5b092950035dc4f018560657570c0dc158b043f96388c0056dd184613309c1,
0x95d08ea08fc0c007460e8461330b2e588f1e9a754d53a3a4b25412c402b70016058d908bddccc135
]

private def ch_1_1 : List Nat := [
0x8ea3d696bf8b22fca30389e3307d04a2e8623df546729869b0c900068f595bd04669040035209120,
0x324589783e5c4467269c47b8461330b240008e20e3a83e7b0a00eab726000f125e0f85322c708e,
0xa2a8906103000782063a2040088f85a56b747615459dc74f24c943f8bc757fe281c4268724289a23,
0x759d184eb700340e1570c4d0a8490a00160575d683e13c04f1746ff2057840d0ab4d20499f52d8af,
0x9164fc5db590e46685add522340ddc77e3a42ab758cf62b4b64b0aa003855c1ce3da1b58b263d800,
0x4280040dd6ade0f3c562424f76859b5e2c2d11adbf90a0016058ddf8e87843a0f5cc6840c00c48aa,
0x24a2f6432400304a3963d2ad30024b425fe58909001a166dadb0a230010ae15cebfa1f6c12818da1,
0x5b5cb3b240025f4bd26196332bf30000c21a2118e8cbbc9ff56c3f97f64cb5f98501786d26a2f20,
0xb96370020f84cf1746378543fc962fd91ff1c6e58dc005832483e179836405c12cc1ff88743dbddc,
0x8523330a11d49d1469204208f17a830d800c93053dd81c23078dcc2845d18543fc96268bf647fc71,
0x4485ea275269caa000362a99f429096859b88e43926c2bfb006d785c0ad38dd633dd783c4971d20f,
0x88743dbddc05b5cb38aa0012f498af6f233870278bdfd424001a23abc9ff0fdd97e60e85043a2da3,
0xaa4952e675a38ccb58ea891d43f7646b8528b10caa001a166e43b09b52aa0f85e60d9012425ff,
0xa10aa74420002234b9286ca1d6c1090019b49648675a38cc278bf257f1d9af28ba32820821410c20,
0x3a10a001254ba48675a38cdf409e2f7f02058d783dc2000325ce8205832a74613304200002076649,
0x4bdd3c8b1ce9839c8116b99f77d50a95c40a19a30fa2f448270848fa0d0a000268bc24a246a42112,
0xaf0008543fc962fd91ff1c61c89a3db96f28dc0058f053dd786074583e14c22191a23ac1f646f12c,
0x4d452d48520019f426fec0385c2f02c32d3d1c206859b90e496d50a8debc580aa080007460e84f2e,
0xd0c43851f92a800685adb0a95d52cd919a56d77b14a2fac8fe7f173449f87c60e1480009c71afe33,
0x8861c819dcd61bcd52464bdb6b98007e46b8734381b5a6f1b24bd1f559008dc004952e68db2a2e8c,
0x31132310004bcc155b076ee4530400400fe70d1f58a176c8c1978c100173559f1edd12a31a3c1c00,
0x8a233958cd034aa003852a9a16b4528de0e852e67fcc13111f93e027c573148006cbb78f6c4a30c6,
0x3f9622a9bb6ca1d915b072e02cc8520011f4ba02401a16b64549ac26d4831ee4686dfd8bc1709f23,
0x4ba3f304008ea3d69442afe0e851286844b22caa002bc581d914b13722ff85e06c05ff7e60e85170,
0x89852001b2877436c1ff2a83f326c431000b0db02a8c16852ecacc9d0ec47fc3f30400b3acd325a5,
0xe123dafcc1000524761545bb1e17258bc271c6288ccae305dc641d33112ead5a16b43f099ff90a1c,
0x3851e06d2b4b683e1448dd6bd9608708991b19deeb27e0cd00027ad4c1e4081ec7853100083e14,
0x83dd607e11583a386c83589733f8c4001f120e4520c008a233ad4cdbff01575703d8feabeb2034cd,
0x334920a60f07e113db852b475498cd002ff73a1bc04835c1623f8f6000c48b22fcb23a8f5a533429,
0x8ccaa22c0047d2e685adb08c4add6077dd98ea3da31a53342730442afe288ce0e22c4b12c008b22f,
0x5815d75ab783c811e23ab10c93100077e3a8f5a54a1a16b6c80e08bac8fe7e2145c0782a80009e28,
0x6ca1d915cb7f0a4148001484b6edb2876456c0c477caa8f48b8bd3a449a5771fc4a2b26875412c00,
0x46b4086e1f48527c87853719c5a31334baf9988fea05200245abdf103e1b5885d22c004e91f449bb,
0x6c8a414800c51bbeceb52a8008b22fca05222f146edb590e46686b5de42203354092a8772adc9fa2,
0x991763a86e7b0a62803eaf22c0077f1f8ea3d8a2339ec52afe18ec7852aa45abc8b03e1b47c5d,
0xa240dde41606263a28660b2553d800afc11b1ccd0022c8bc0c092ad310009148b589f147db2290a4,
0x9c9d323ebf8be8ca8da395f5b06852001625e1f13e47b93e6598b2686c173362c3123303029acead,
0xade0f84c5257701bfca4c51bb6d643919a16b51fd50f62645d8ea3d87c292b633695b0ad4282d92c,
0xa31a5410a400099174e38ea3d87c290a233695b0aa3a5c9d21c859ce35656a1daaf6477b8a4001d6,
0x695b072f5b891f5290006d64603354ab2b3292148648fec6a3e1675e9b2274ddcc7116c0e2723a3d,
0x8ea1b96c290c013abe550c4a40011f4b9a16b6c2292457e1fc83a14744991763a8f61f475160a633,
0x72f852abb3abc8bad4310c1b23ba5596c1322c008b22fca0a46edb2876457f1127e2142645d22cee,
0x1bb6c8c987645abec47e0264e9d3c732295c3104e552a8002645d8f61b87da5afe0e6c1287451d,
0xccf8547d2ead5c3d492c74f1cc8a5a20c83000a409e288cc8b83e14866bf8f4aa47d2e385a18fc8b,
0x2920e745f1e32451eca4002bf087503363db36c75763f05659017b29e5d3070ba968a40020f867b1,
0xc6645abf367c61184f6f0c483000a4c8ca4001bb6ca1d917368874372caa0011f4bab5685ad09aad,
0xde40d058359668b21271745c8846637dc20003367c6138876f74c30968a4002288ceb520ca431246,
0x12d631488b589782a91f4b9a120c278b0a49164f6d7263e64686e20dbe670335405c298eab3ab443,
0x74e5712c0067f45cfa0f4889c0d800bef09bf70a082298b59f836317f19d8be3309c200003608312,
0x7e11220c000a4998e85200245921bb6d6466577389e4f03024aa0e383e143791f464e96e2209d430,
0x7451d3d800770fe24a8f4e0897e62522c0012dd6d7a64841dc6f26612c0012e75d79dc12c007bdfc,
0x68595dcc4789e3293c0cd5024aa0de47d193a49e6e220238308ea3da065707e1168c4b22f5e759d3,
0x66373032a83791f4649e6e28122da322c0080e214100009e2c8bd996605283e1420e45921bb6d646,
0x3c49938e3daa00c8b22eafd9765a5bb5d4608c935e9eeb42eedf08b0020f8510475b5e77e3dafe2c,
0x6edb591ab5d502496ea824c0c8b14e2547157567bf2fe22c00916486edb5919a16544793f540908b,
0x2f311f7f4953800169d79bb746b50925b3a8e744cea0008b7bdfc20e144949938e3d6859511d69,
0x6e22095c3022c003788faa2a30322c95ebf072794e80083a143c5385a4ea6eddc4b9a16d646d50ea,
0x8f4ed65c9985112384ea0008b3a883916486eda1654476d64693f54091dcd79d34e91f464f13a60f,
0x685956d6463d9bb8cf5493d1f090de23ea80322c8babf0863d02e8323a20aac3720c00665a58b22e,
0x863da0fa423d194e8004e16920e2b8bd978c512495bb7e0de655b593ea90980baa083000839220d,
0x8cf5493c51aad3a22c2412d1937aa80300b8b84b000936e220238308f44b8b2bf12c008ae2f65ebf,
0xaa35496c0c8b80baa48ba8c84e31d17675e12c0020cf17f89783e459220d6859511db5918f66ee28,
0x9548b001d17675e20c000d8ea12e0e850f1264528ea288cd388d9696ed2ead51f685956d4e391828,
0x20faf22c840ce3d4648e881b822c00e3391e49bc44e707f4e78861c739b386e1f2385404e7b0c031,
0x8b3733a80096c8b22c00bcc47dfd2211c005a48b22c0082e397bc278d899001bbdd5a16d646d52a3,
0xdd5b590c8b3aa4f7beb509c298b23a6637389e3223a1b88016875b8e057a6699c4848b0002409a27,
0xe5aa808ea304a1b87c83ea77ed7faf49d338e0d0631fb1b2db75d3972dc46e5813d800264475a5bb,
0x4aa803007946887bdeb4493a0037ed7d33eb8a175d3972dc46e5814e0008b2b266373032278cb54,
0xa2c83ebd3865b73e5b678f679d9b6a22c008b998e593aea77e4e22049d333418cb6dfb4e0008761f,
0xd9e3d09a7996f6ad98f60008bcff3e8c522b5da16559b90e495eac26d4ea96cf609f238a233d8423,
0xaac35a2c8321393e30910005151891142dd24400e6084e3391edb9459d4e002a8aa40b4e000926c2,
0xb5f9668595dcd7a3d99b11fab6edb591b542442693eb57bc8b0025b4e0228e88ee921b8811905c91,
0xb09a80002692491326c405a1b23bab6799a484c90024fad5ef2440022e2b8bd9765827c8e288c522,
0x33acd95b8aebd4e5380090e187be0b935b589800496366d618003ab5a645679ef485258d99a685ad,
0x2e4f0733aeb07ad6e88b00130450ec2e58a2e4006799a48637001ef1460b6edb8dd64f465a16d646,
0x22d9f665a58b22e8f67909f238a23365d96daa833265b6a08e86e2005e265391251a362e9bb8dd7a,
0xd7b6520ca16c54fdf2d0325d379a5760c6f635933e46f0011d9a1ce32400ebac1eb5ba2e80083a14,
0x3964c121339cc28fad334509594e001983b2790702a2e9cc450b9719f11fa59958470dc50d4283,
0x661304844a28e88b1f7d1bc0051848539983b06f846792e82f071ccaae5a450350adc6a12562106f,
0x1bc00129cca21ebda6522e80009ebf086288f63623a1b881bb6e375ad51f685b591826b346f65e2e,
0x90cba6edb5dd46f00234265978b9992e8005e86f8b199661448c899e59306eda347cba86c8e15281,
0xd946f000cdb1e560558d001996639660c0065da38ba326609e4c281a208e86f6973252538001be37,
0x8df545e94e60e2c8b827afc2109a288f451238cb882aba0db802d19aa0846341095848491aceb8a1,
0xb0a4cc8e83d94a11b1acdb4cb0006f67f3e8c5226d59b90c6f0006f7be0b6ef7593da1655b590e46,
0x7d4cb0006f32d97cfa2e5a599bcf7f1bc0060e2c09ebf086288f5a867f964899e6859b2720f5eb89,
0x348cbaa257a8ce5e608362b5e7cedd08a0f75b6f459f532c000582483e4f7ae7fe6083d79d6dbd16,
0xe28e534a0f08816aa0080035e7711d975ce3940075b6f459f53480023a1b881b80ad19e07a58765a,
0x266785a5bbdd5a1655b590e46de7540300d1f02c32e3a8f681a30331521b880086e02b95b818765a,
0xdf6e12380086a20df88e1523d4ce80afdccb01fb949ef7ad1f238000d6780b02b9694e0033e68c47,
0x7bdeb47de60019b272439260fb09b50913adf9274cca364c005a5bb6d646de48e6e035467819fdeb,
0x150d283c16aa25708a3a08ccbb41f123800a23767aed08e400dfba94cfa48f44a732bfa22c07ee52,
0x468dc39400759d34127532c0064d69239bb6d64391b79031e686a1d6e035539199e0830b02b39639,
0xaa257088cb538007bdeb47e390032acba6679800770e553a25999f9538003ec8921945538004766e,
0x77010d7a5674c1395c8e00169e923a8f5bb6d4546e24391a7bde681a200c0c03e0254ed7a3993c24,
0x49d335399b2724392613b09b534024d7d8c7ee448ef88689dd8f68ca06bf20dd703c0eac939aa033,
0x89e2b8ba32671996617a02231489a16554e23acdd5246afdb5ac8080033f11d4e0008e86e1fdfba9,
0x84d7ab0a7b2d49e47dd87428c6886c7ed8a631f3aee8a8e01873e9408000082f0bc5a612c8b1bd96,
0x272439260fb0a7b3461b09029128124cea8df21d01c3600169cf83660d2265a32686d766c9c90e49,
0x4b08e0035e78d7e62dce80f6f22c0005aa808812b086f00379d5c351b000a32817609e4484b0019b,
0x347a9d5ddb8fc001521b8804a4cf7e874071b06f83dd5239e9759ce5f94e0036f80e1999fa76e5bc,
0x464051bea8238de7588b93000dfba94cddb733548e2bbac6447ee42003571b21a76fa91b00086e1f,
0xb0c239a26ebbdee7a91e0d80007a5774f634766e0035e58de3bf17ebfa68001e9759ce5fa5e002e1,
0x65a278c9a1656d75e83612da253a889edd58fc6c3462090a1d97b6f23a030586f13c468e64c76ece,
0x4a19476ea8b383b93000654e3aa23f0036f7d5164c9d17661184c1fa78ac57567bf2fe5380060d22,
0x844c0002cdb1ddb2992ba50004894365e2e6628f002c2b22370e63d613ae0e246aee6e000ee8fd43,
0xb40005b97e2604911669b000076d86729cb5faa90021ab0ec96e4ae05411618511365661800740c0,
0x1612b4d69daa458002fc3ceff64b017519167a3719e438c240c65acb7a940d191001e3d79605b8f4,
0xbf14a72ddc61a15819f9160004773c52800bcc4911659647845285872dca544580021f128a3b30a6,
0x52800b418b1616e5fac077c98cc449115f997f29bca06886460bea995aec3385800058d7afe77f31,
0x4c1978b998524001244851a0a001b16bfb46440082a0c6798b0019fcfd86001348f9db6cacd4b9a1,
0x95ec00036d92aa90023ca529d002430d2c2b61ada50002663c7f1520014965a2e665985494900149,
0xb9800775a48f6e1002bbeb9cc86e1f340dadf12ab740076615e66d80021d87ec32a023066b40901a,
0x8c5d583e1310dd0746a258e6085cf17fdf96baa5499fdc0c008eba1bbc00ebae18eca1da442da279,
0xb0b08756137456385dff7f5ae499ae0022d835fcc20006c1ca8362d7f307003200d1dcb091dc79ad,
0x8ea5b77ef2cda03c9000096a3b0f1e0021b87fa08ea8977f200d2f27711d4d4ace17074d12818d9b,
0xcc9d673a5dcc00080e75cc8008ea8977ef280d63c6c741a91fcc0008525b05b260023e7f2a70a416,
0x83e1ad187507df985a1c889b98580073534729d28771ec91b2c9b300a60f07e117411f2c2c377222,
0x306bd43cc14aca2d634c892ce80077dce5b967600f7cd400a8f98ccc0077dcec7e3ae15630a7a0,
0x4899b90e49c8024cce5bcfc005d96e744f7c9578d15314fd9d17a89cf000ce9de68de3a2d3f7673a,
0x174f75e349000ac4c9357f5633dfa65e05dd2800bfb00bd7022b3054c9637f749001de021de0019d,
0xde9b2acdc10021480e1999f1c6f1b64b34d000291a20fd2800d270386e20d291d855166e5fd99d63,
0xd2785bfb0386f4d05c5dacb37031c180dfd83916179c8466596cb4e001635e1c0855c1745c89de59,
0xccdd1d4ec356dc330afe541b030800e165f2c907308c200355722596c9b3541500023309e2cd2a89,
0x10c1717578cd9c094615745c883a596c8c409c21a0d50002037fdfd83a14cfe5b86d164c92605c23,
0x2ca8941d5b00163c6d50002316d74e090c258f05543853df025e300c0e1bd345d30800bfb0386f4d,
0x311b5ac8c4002f27795fc183c309d583e13741123c5507f5164c9d156efec0dcd86cc200385d24f5,
0x5cc0878cc400068d2a0f84e331dc28d80c47411974a6c56f853d725764c4002fe72e1f7355b00231,
0x9500057c68bbe13d09d17711d9b000312bc475dc8c6fe72d5b87c08daf4231000e17258c4003115f,
0xd495f58b87879a1d1732d871b002fe9b0086855056dcd86e1fb0b4583e144774c8641e745c86ce54,
0x30800021a1542cad160f2ba331a0b7daf0444a6ac09c7c00b7001d97460e84613a301f8cc6807824,
0xe52febbcc400178540f7ab78503a1b738c4000c28ea3d2d4c458e54e171b47516770b757f069b2f5,
0xc28c277e3a2d4c440f8573afebbd5f5cc0878cc40031f75ab78ce0f9ec241dd62310f21e39048385,
0x73a1b87c0f039cbaa0e44b12637092a31d90ce70390005b408b41d89a28c3c89252254002fbc26fd,
0x2547c5d0835b5944e458e1027d0c639566f0e4000783c8e4e156a43156521bc24b90a31d939000,
0x521d07a56d639d824a8c7a4000216d7c45e944339da830262cc8d48002fc27efe482122d9bc5a90c,
0xdf14d4a5274cd0284000021a17628cd865bafe2c660360802000120849132d9bce15ce86cd103e70,
0x64f5486e1fd7ddcdf238d011a49d337a0dc3418539000a328331e10e150e639452190e001ce87dcb,
0xa4778a23327912392b7431e93c8205b5f1179d0835b594548e32bf8b3736600c036a8ae90e0eec2,
0x26c002489845926d4d0e001d947516772ce4325be30e743000afc3b8b2a80310c001df8ea3d9ecb5,
0x835b5945480e10ca3276a0f238b00dae90e26d1d8551677086ba98e7109b001d158d0b26d4563886,
0x11d855167710ba281807283b639ad22fc58d0c0001a7d6645cb5242c009ec9e448205b5f1179d0,
0x80d3296f3f86c958b33308d98b0ecadf1274ced67309b0010c765d1a0d630605ea6112dcc9e9f90c,
0xd4e5bcfe1b765d17bf3305e8385ed4b34182b1b60f6795aaa8720059649b0009bbc9de10d6d431fd,
0x1962c97e7adcdc827a7d9641a6ce6d520002d4291de288cc9b8f6f2778435b50c7f6037fd164c926,
0x5213e002278cf738b0276140008ec352228a0f7c278182b27e5a983661a24cca1b75bf6157200027,
0xa2a7d05db90701d27a71955120a8077407b8feb242c00765d1a628b85d3e58c920d21b7fd26d4c17,
0x7fd164c926d4e5bcfe1b765d1ccc17a2e175c9b626c0009e2cdce324f91d85516771fd42f2086e20,
0x174c4001314899b90e49312f0699863a9952720f84ed75e8e426e3abc9de10d6d6150b8a10c7f603,
0x57f6b7f1a18fb546d6ed31000178c4bd6fec1b85778f74fcc40039bcc308310f77016a310005e13f,
0xd2934415784fdfc179d0835b59475468706bd43c6b7a09daccdf4e4000298ea89c821b881b931162,
0x8fb6b56dde87e3a9ab072d5c74650b002fec0385c090c000e78c6febfdcb8761f88e8edaf2442c00,
0xa24436e6201ab3a0c213cf13e0016257dfc42d28e72fec010cb4d0b0019b90e4942d63c110c88f08,
0xe7c922623ae7a8be7708cd3064f800bf90ce163158d7874c747f0e64ba483a25b95f22200298e981,
0x8f875000e77f47557492262f28ea3da2f4a1cf2488c73001284153ee730787d788c79448075575dc,
0x480731d5b588dad701b25db06b16cc5e1080f025014747f330c9ab39446adf6761cc00c2150735fc,
0x5db067703ccc251030e48ea89bcb41dd0c4838c400029e820f8741f845b2392b33900072e1d87db3,
0x31000c223e149d583cc400073e170b8c70c58cf75e0747f0c487daebbf075d93477873000756d623,
0x8b22f42d3e66e4392473bf90cbd7858c5633dd781d1fc31176c1873001a1311b56050a6f153480b3,
0x77a3dafcb7000c25d960575de0223a56cb58c4b7541dbd160f46468a3b6bc026a71cb50019d8cc27,
0xac00b3900058d505e3058b4f743385700c4001de0223d56dd583ebfe1745ed950308005895fd1614,
0xbcb2086c5dd050a00391d6a5b0850a000c439385d483fe475a96c2139c00bf9cb56e1d8b5b26d6ad,
0x5d9dcc183c39d0abf9cb8761f1760f6cf724831cdbdff1cc00e170bd4b0c4810a58e72c16bf8f50c,
0x1de0223d755cd83e13afe603c5d0d61e14f4b50019f1cd314899b90e492d62b8bc2709a332dcc2,
0x2d4e7428e14c5052d40083a14ed8c24280054d34415050013f47115414e7001d07c62993e456ecc2,
0xd97ae56c00df0a028d1b28000485243b0bf14382a65686f9480019c8dd3e003285d5215bd9c42c00,
0x8a6b56eceb715b2876af96d73b10131803986e69a1a859c42f91832b36c74f96f6594828168595b4,
0x384576961449758686c76b62971e6a9a41756c0068d053b4e115da58523dedb58927234828b6f1d8,
0x48290684226b69256c002d55b778087363d87e249aabf851ca7fdc73c519481062d40039d5b4c4ed,
0x968be0b400685adb1ccd056695c80077808735d58ea3d87e0f84e24981a5afdca741ff18128eda49,
0xc5679ca130415dd3224e0b4005963bdf1bebb905002295cb17c5315abeb549431881a3415f40b685,
0xfe4930a1184d3e5bd960b5d871e839da5cc8f6974c607865a94e8454dca68ea65cb2b4ad25b10be,
0xafc218f42d7ff2fdbf438683f8a5c7742139703074e5a0b400cada16b6cdb1ccd640150531d0fc00,
0x5becdb1c3e28c125a1654e1b4777ae0fc00385f88f83f002318ae2f09c718a2332b8b55895b39d0a,
0x761c79a83f83a147432305e83a2e59da9a3c9816a8279a367215cedca33b2be49495214c23768727,
0x696bf10a0e850b539dcd3c62447d123b9a39ca86419f70fc00761d0a0e8bda9a3a80b50023d778e7,
0xb703095cb54fa49b2b5210120a19f72d4005bd96df1214c168594d091887d50b5000278a2331803f,
0xe36d768ce8a1a5710025b28be0035f72638320008dd9a65b21e34be002288ccaed6da37f0e89e287,
0x14a0fc89d507cbe9e28d68c52000be5bd96d65214c1a33a1aaa1a576104034246d50be000beb08c8,
0xc2a12f8008461396b220c017dbe697dcb5000e7779cd8ea3d86e1f891a5729f54a119687a536cb5,
0x4ea395b20918ce3200005c1695a579caa37e32091adc338c80032205c439a68b7dc668cda3dbc60,
0x320002b8601660fa844368e8b164000c4c87de6905c13850597e0590032fd0e1c6f0c8851f8b7059,
0x5bd214c175682a85940c919ccb58be000be322331671cdbc177de691640019a6905e0f8501f7e240,
0x7a20925214c2e40d53e29b79b1ca35a1656d1dd8e01e001a10f525c56400a6332b860b8e8d4fb3b,
0x32000c9d7548527e37212f80005c439668b9e81668cbeb343e96e577e2400a6332b860a36a1cec30,
0x320fa8710a00171c38f8c3d8fc41e341800585645d0ff414005796b5c4ff6a5e459179816016f608,
0x5c800cbe1a729346963db36f2166466841e8512b7e0d7bb059001063fd060015e5c4ff56c003e16b,
0x5e697dc1e7f1fe4c525695a1b341e002408f8298cda58f4ae07ac37281e0020f851f84424050469,
0x1a579505067cad50fc008a5500fe2c8bf28149d871e6a734b5741054297956d065dddc78d8f16572,
0xe7779cd8ea3d86e1f891a5728c84a119685ad6cac80e0969183f83f5c38c3f001d50c1059690a,
0x4d1534c5b08686268f2fa15f5164006953454d316c31a875a32ba336ca8b2c4974812e319a1b3852,
0x684591892b6ca1d964171681385322494e18be573a03f001b0c6a1db24ae8cdb22c52e9a4a718800,
0x9643986d6fb36c76594828168595b4d97ae148000fdd871e6a2d5cd741054297941977771e314acd,
0xcadfe7e214d0d2510df568dfc8ae2fa1a85a2c273ac578a233abe5b9cb8c2be490be4604ec44f832,
0x9227958be036aa2800016806acc96002c89643905f1c188006c9bb9664505e147e05900314c5d2b,
0x6f3528ce1c199f5a1852001f837a45aa319918be8c8ce0365629c00853227e08f916a3c664695cce,
0x8532610c3ea185900052685adb36c2b1c5728a2c8be6aca05918805ab0969a4a010c1629f269c83e,
0x1480014a1a8761f6e72f6c9f54ada16b6cdb1c5728a2c8be62014969a5f7165f89171933a4601400,
0x7e1fc8522f058278ce72ad4af014008f4524d005014006c21a8761f6e1b2915fe7e12ec99a124ecd,
0x39d344aca4695a16b645b1f193e646288ce988050003f020e7015a54d1316c21a8761f6e1b2915fe,
0xb1cf9996623362c28934cdc1e0011d855161cd5cc4bb1e170bc302d58dd307805589505e0082a9c4,
0x84ebf8b38475a3aac963d1a28abc0d078008f5dfe120f84d60575f130b01c5e452075d685ad1ed78,
0x694428b22facb3783c0ce11d68eaadab163d1a330902d0001e695346c21a87db873a45e17157c60e,
0x8ce86e78c50b400570080791c455b086a1d87da36e1b273a4547f857d1f6a182d8f78410e0f07800,
0x67c2d5d9df8ea3de7d9b90e49bbfa2739dce17422d99d8cd202e03f00223426484a1227d9f4675a3,
0x14a23426487f8590015f5d9df8ea3de7d9b90e49bbfa2739dce17422d99d8cd202e052001628b41e,
0x871bd806081ec00c38f8c3d77c4073001b086a1d87db86ca457f92e47dad685f8b1b2624c620019f,
0x4d05a364ce69656b1ca2168007e1f183896003196ee46acc0c24c001cd5e5ad7156da95e5e23ea2a,
0x71dd07861184dd57581f9001b94e5a0c2dec6643918be032aa24c0002229c5e45189ad6871924e46,
0x25da36af26d528b6849050d406963d26a0fe1351017a629c00c67146ee4668519d51db280002585a,
0x500b18e82907e0f2c400c809a83ede07cb1002439180caab272fa1d87d2142db27351947d15399db,
0x2983dd607e11015d12c400280a76c8b129c004651f6c0e976e1d87dfe25f267367a455a3a2c90,
0xa2c905009a83dd60c005ca732ca8a7002288c8278b22fca0932c63a7791c455fc901b018a1d29c93,
0x7581b94e5a7283086d51b7b22c664605f7a29c004711572a1a8761f68dfc39b26900a06cade47c97,
0x778a78a46247134259a5c5e456b5a1c6646b1c0d3380628a5629c00784a7259d871dd08461390277,
0x74a532d400022291891c4d09669717915ad6871991ac73385728a2c0340695896000272c62c8be3a,
0xafc908bd171b8c8001d871dd083a13755d6014b54d151694e18f62fe986e2684352e8b68cbe001ca,
0xcca9aca8cd0011c465de735d58ea3d86e0f84e7b1e5a53c4ee7440e4a11238da3aa28c02a460cf8c,
0x1fc39b26334d96c91f25e8b24140268798e8cd00075901a58f47910d40a2c903640083dd601729,
0x68ccd8bc721c214306bf016c9744112d47000323a2c90c98704d89a1e63a1c000afc908f54026890,
0x5af09a0009a1e63a24c0083e1475b2e014900009329e33259e12f8c8729db86a1d87ec373515,
0xb78a70015b3fd051c09024c9a75ab71e08184e3a309decb22f470271ca285509669457729dbb2470,
0x8eb900fd13480c277843cb22f785bc4711509e334f5ca76e1f68c6005e86a2a637d82f91a40c6720,
0x9c748bd091d4740006267c5967633c222f09c590022918862001500fcbe0009a75ab73c87820613,
0x1c059001344c45916400c4afec019f2ecbb000be165ca87dcec2f0c1d07b585641c0590019f67633,
0x8189342ec0057701d770bc307b585641c07b001df5d95d778bb2f85967f01d770bc307b58564,
0x17c0047d3c3a4b6927262b422afe2c48ea8ca0c6c9ece485a16ad433340059179428c80007041870,
0x8be8aa1f23061a3a0d127605f001344c5ca76e1d87da301c16a3287760601851717ccd6ca3ea79fe,
0x67c5217c006945fd159d4c45f0007b2ef1878f01d770bc30c856c791c16117dcd3c6d57c9171b861,
0x676332b0b1a24bc00176c18610000575a131663a8f67b0a63317f12bf90c67f852f05f000be17d5c,
0x74589508b42d0b400d15344c4746761f8cf078bc271d000bfb0043385b4f053dd78187454c553,
0x8192818f8566e431d319ac863002336749b8bf23086832f80009cb18b23acdc0c0d21b4d01770474,
0x2f8272c4658b22f8e89b10d9da24631a91fa89b2877074d1281759b90dae18c00541788b4c4cdcf7,
0x7d8a447c6a000272c62c8be3a10dde4d131c1e1f68c75a2dd91ed50cdc650019f2f02d57d76185d9,
0x63c7468d31778f18ea3d44879afe2f4406e45c650028ba30431d000589508b4aa021346c21a6e245,
0x2b135771d32bacd94f77685ca4bee32ac75000658cc6a1ecbb7671878f01d770b3230c56c705850a,
0x40479001f89171716b19919a16b77db1c5a002288ce831d629917176b719919a1b1f7d1d400c6331,
0x4d5a14032ab94647dd2f19000766771e62c8bc5ac5978cd901c5d35685dcb345a0002733ce14d578,
0x6e06a000a44045a917174cb19919a14007eb96857d4a400131455a51695d1ed625e0aa2910193e4b,
0xe99f554732cc4e6190008a46468c6a1ec622ed1c6945a16800589781a8aa694a447d197d9b086a45,
0x1b81b0001b545d3e9b2a772530c21bb341768659cac1b001db6c2cd94da106d251d49706c001d284,
0x6c654d1318fba69d5b0875a33a4e68be8b5284206c00694798b22fc59f7191a306e402c4698cd17,
0x56c70584f863c1b4551c68ddb72a1a87474a2ec3ca7a69d497094648bd1f085b2a781b000557e110,
0x87ca06ca8605d1fe3dfe0be46b7885094000149a7460e8461316950c607bc05d978f5d9df0b3230c,
0x258a4622ec96470ed4148fad4736c95e5ad7156ec46a50f2327309400763974551ca7da372a1d,
0x6dd6adc5977e0f84f903cb2c8bd5d10fb144d2009e288cc782070b3bc60c328a062830956229c1b,
0x58825541788a4084d1316c21a87da36e2457d200a1e22759c4818250009026ab71e03fc6025001de,
0x1e01b0007b3215b1c1610fc0517e0f7583f001d17660e84e8cafe2f1a5a31b93145dcd7ead50fc00,
0xd1a334f06d2da4944cad7fd23870dc226ed0940006e3a8f4b18cda5094bbc6301d770bc303f2409a,
0x7d1f6a1825000057668c68d31755cd9803f0007883cc18bdd54d13172a1d68dfca323e761d9281b2,
0x83cc18bdd5a9d344c5b086a1d68db86ca8c761d947d3cd1a332da491b4ad44d2331dff870dc226ed
]

private def ch_1_2 : List Nat := [
0xc72ba0d3235eabc8eec21aa67d2840940076dca74a1a8761fb0e5dca7700fc008ea3d6943f1e025,
0x95de77c057643f4d11c545a57420e84613772cd7e46bc362f68743872f2ca76f91a1a09ce23852b,
0xc5db0cad1cd0df1839f90fc0083e131d1a3454c27c645c5f1990e4668695d503f0031878f015cf5d,
0x4c5b0869a3ca474851f9164006943f0fc00589733f8550003fc362f09c71642334c935b34ae686c3,
0x7643fe1570c4e067e60e8507468d31455a5405f14d717771a1b343f00301d74596943f8f43f00134,
0x8ce8c0a7a083e1f767a3078005731206d6058c258a4081543f77e3d695312eda307a8c7641b00005,
0x877446cc3f001de021cd87eef925ca66d28094005805577e3a07931488087359b926ef0780068d9d,
0x8bd047726b90d9be739ea9c1e0001e242b73c920e403fd14255881e001344c59d8cc27c7e2f57707,
0xd301e001344c59d8cf5109e2f57707c79d9094000780526960155d9095344c5a3676331d28c85027,
0x58c2d83e1475805e99359d42577808755cd8ea1b87cb78bcb18cdca6752826da166e439255db08b2,
0xfcf72c553a24ac0780058163766821d2141ac3f001de021d58ea0f84f457472d541603d42d0001e,
0xcf77266e43d34250012266e43c0e676f1b64b02d0001ebfb0043385c2ed3c33470142d4c5a367633,
0x9259b0b400c150c0940514825002b7af1d183a1184c63867a688675095d51a23a0b59d8cc278bf4b,
0x4c83f001df8e82dbfb00c2f0cd1c2d0002d4c59d8cc29e821487e160b40040f4a8cf85675ce48aef,
0x736833905e2f452003853d63a0fd9d4c52266e43926f2d49f98510769c3f002330fe8909e2f2b092,
0x6bb307e60e05c5d8b45e967376c919154004c49b48a2b8bd9b90e4909c26bc9f9c0e0e8521b10c5d,
0x755f941308bca43771cb875b266d2be78550005590e4666c0c4a307e721d87c162a5cdab455002f2,
0xa24278b22f15534c1e1d87f1ec99f9412f290ddc66ec3e7b9c2c308a9cb574043a88550005583e14,
0xde8590039ee72a7164001499d8cc27d28298be144d1f9412f290ddc66f9ee72a7148008e85267633,
0x83e148761fc781f845f941206dbddc6cc30b0e6d2c09816e7a1659b90f30c91b56c91f7c45e94676,
0x154528f4591a34a83e331dd9d26d228ae2f66e4392426254e44d405001344c59d8cc270a7a08b22f,
0x1781844a7e2781b00001008038120782711bef09bf70a06d9f0795f5d8610f02558c2d0143fbf9c8,
0x882716e41e0001e5b5a1d40f60780006e83d8a3a8f67b1dda4278a144946aedd03b234631b507800,
0x87d8072c2d000b22bd450940007960575d1d491d45a1574c60a28180728395f919cabf8f7660c834,
0x9ec776909e2851251abb740ec8d18c6d43f001de6863d3dabf0f0003dc254811a3ca72afe3d77b35,
0x59efcbf81e0037365b960f16d06e8320c3f079dfd782d57567bf2fe06c0007916a4ded078008ea3d,
0x800009b2306e2b26f5e7441e0b5de8ea3d9ec202791206c005b42d3dd1660060a728a0702d0015d,
0x469cb87dce45a9c1801ca281b0023a8f67b279120816d3ddd0095808d11a72e1f6d53a73ac5458ae,
0x3dc2560120469cb87cb373945a70600728a06c008a01b8b22fdcc9b3ab5e079d1081de5b4f709580,
0x1bc070800061b3e4c52266d95616d7272439260f84d7a06c270a62c8be3adcc9b3a9ded781e5b5d1,
0x9e1521b8811205c4a760740821d9677c4cd1b661a48b9c665bae51bad7b850aeeebaac3509400,
0x90e4608838d51db0f22ea07a9de61a0d43c003738b2bf0b65baa138a8c4f761190f00009816b102d,
0xab91eaa05111912964cc149d1721e55f8550011d856716e4520021dc98230fac30f800afc360fc00,
0x15e5ad7c3f0590022b8ba81a219860c3f8383edf3819093349ddbb75cc28ece912c2105ee7a822,
0x14483e4d1d45a159a2726e5cb7b7093496a98f0a7df0ba1b0cddc591cd615917f7906e1c8fcae05a,
0x1685b44aa53c417000cc149d1795925f9e016c0008c5a76ea3465d816800d52c3df2d97bb6951a80,
0xa8c17000179783c6d4d18836f1577365a2ce5b23afe0e690a1aefad73114719cf964161bf2613c0b,
0x967b7541786e1f344db90e46df022d51dbea54c53d198b22e691d8c8ebfa00a18e5b1b442896d38,
0x68e81128254cc23dfa1dc983c0013105c280004a4cf7e876c376d28655a10802500122656d76857a,
0x8ba326659806c3c77934525b876c4a8fa888e44f22ace6843da3d94aa016092c4154008ea3d0a428,
0x174008385565d9660e2c09f238a233169a58f67977818456837605b0001b4c5de8ea3d0a05a00227,
0x129b876e888fa3913c8ab39a10f68f652a805824b105e001a56663d8b22e7784309c2165d15a0dd8,
0x68d981d278a05d8129494cc9edfa1d47c076ec8a9329ea6c8b0621353a5e01c00779315253465e27,
0x17c0065da38ca8ca05d81294927a5e47f6fd34d4de45f0005b1741b17a3a8f4298a2330a2bf8b197,
0x4d47f01c0006c5f779315253465c4a6e2888f9eb7bdfca9c270869e17c008ea3dafe2c6605f0fd31,
0x6e94f17c0001e0f8505f695998f62c8ba797782708597455d83867622c4d75852dbebc33f4d91a67,
0x83a7977818456837605f00214afc218f5de52531455cc760e19daa6da5bb6e18b4adb590d3eeb5b7,
0x1d2817604a095494cc230649edfa1d47c1620257094008ae2f65d9609e288cd8317c5ac8da51763d,
0x7d1348f9b8174008f5a5afe2c4c77168e8116c0016c5d06c5e8ea3d0a6288cebf0a22c65da366278,
0x755497305d4c515695998b22e7627909c218a1969d87e91b6962ebbeb650678070019768e2e9e199,
0x3405e001b0729521740009c21a782500001008038120782711016f06999f06c1b0005f01c2583e14,
0xde849121551780091aed17ebb3420c4b5ee17c00612506736917c0047d3b124447ab7a91a47bb650,
0xa205f28eccdf646186507b9ea4785d002bb8e23009d9cb74610024a4b5ee17c006c9b88e45e1145f,
0x95e5b0ae200ec34a302b001ee7a91e1880059847bcd494c53465e278ae2e8c9981761d87ca87304a,
0x17d941898b942446b13e67243926c2e599768e2b8ba780900c0377d06aa8b337e46044de84804eb9,
0x456409e5d86d76aa0d254acc56e220c8065002f3829b196445111371900089e33659448b02718c00,
0xce1dbd503d852a7084690023e6d5b86ee2092f2076c680022c8b82765f961916959a2635dde69639,
0x671302d23a19599031835122b1742477aa84d0695a6f36c61d6c1ca8fb39194001a1fc7ae396ee9f,
0x16961047185491c000779494d0611a1841ac007f1f46286a0018b6ea4467a479419466a4392463,
0xa068c7609e47c700006ba04701c4470205486e2001c6b001498f86112a1bc66e203f7dabab109c71,
0x8d4271c4003507c62870525348f9b839a1a882586c37eb8927128a828c5bb7c39686c816c0077808,
0x6e9b187584df94c16f804c5de0223a8f43f850280a45b001a39e1f31a86b91b790277d16c5b00238,
0x9484976edfd51a112400778088f5db0e354ba5a019400195eeda59689e2b8b99c7ed996617a17471,
0x778088f57a9104b6d1a21b04b0019765b9619400de4090377db337e5311811256120654c4d48e555,
0x4f938e6e21ac0011dde020705a68136e1b880d401f795eb6e672504c00d276b91a800e59224c59c,
0x1ef7f2392e9bb1ac006816c1ac690f60f19c690023aa068c19e0f84c9d0ec83e565be30d434e1a,
0x126cc5a5b072a0bce4090017abcd9c4fa43925696d024940090300ddf6a81a75476c6b8fa4d6d409,
0x6dd18b9c4c0de561a400729db86b54b9db712c00174658b84b68c6a525340242b6b1b490e464fb7d,
0x3245273a629a4d51b000745e562469001a57627912f6a53e8329869b1c4b001b7dfa1a1a800686ec,
0xd50371b2bf83a1496c3e740741c5d91a43e003afe336ce47941c4008f6792376a0bcc084683e6069,
0xa107277d0e9ae751d4006216e580f31c80093a44091b49186a4604c958505184b8f182ed21a87da0,
0x645b287eccb145708d8c96c5c83c21afe3d9e69d0bade95c6732c1961dd2301d08452b0be560ca83,
0x9643e4fa43926c26d024682501d5a5761a18f67949434da8ed30283c8e0f8505875b6fd343e0023c,
0x8993e1e4004553711259645b286a1f465b8736451e0007bdeb44877001a577a3d1d400455eb11645,
0x95881002f35f4800005151925142449413e90db58f1a5685d88f679d536aa0c3a0de201ec0091652,
0xc6481001a51d5d88f679da87ea0f2383e142048019e406d52b6e1db88320204006b18d686cf82845,
0x93a446b0246d06a9191835c4453e560560ab316604da576e5b636e71a8004fa436d25035c8159a3c,
0x4c0771e4781a969bce0a115ac9643e1d5cd87e3c6443e001151d5668f2f3828781e0001347b2057a,
0x15800be6f8be98aec056158005985dd5af437fb0bdc7d15c56be18a1a80018c096662c8b82765d96,
0x1a8564c44777a3a8f56905e14afc1700078695d89e76a1f683c8e1438456bdef45a47e628ec3811e,
0x9184b12c00135bb1ed8d6852b76db886ae76bc560019e6622c8b97a910278cd97659ac6d2461de52,
0x6461a12e449413e90c2eb083468525300587587f74f2a968520a84b0011d4d72e1fe671fc006d1b7,
0xe9af636e768434919db35d2b1580016c3e15aa6158005eaf35a44d1ec81148006b0565a60a11659,
0x83f23148006b05659a3c82845966566461f1edcc15800694757623d9e76aa0f23850e1159cc86e1f,
0xa984b001cc775d486efabe6f74fa43b0834160001345615800bcc52599a57623d9e5ddda96ca0dd4,
0xbd872001ec7e5631fc00475517947b001d674c7f16000694757623d9e76aa0f2383e14384580f84b,
0xdc6c0dc001c9b7131181c800912504f82ab0a9d94da0b786761dd21607277f6f1ec7f97215e531c,
0x2347200214afe791ca560de449413e0be11b0a9d741a0b798719c6c001b414243919464fb5668354,
0x731cd15c140f86c8ea3dafe141718c6d2434e02212c001ca0f1b06c0005c631b490d384f822d5ade,
0xe82f8468320ce572e629a4dd12c00191b053c52000526b0565a6f41920a1165912e3c6461a87ecc,
0x89a0b1e44d6ed3e92d7a6d6466b1cc86e1f6bc52599a56863d9e6c70e76a056c86c77853c446e256,
0x1140010426b6878000451113711400ed378964441b000776942853e190008f641774560007812e45,
0xda44b8c056696bf10a1459a3cbce0a7321b87dc91923a1b0da116596c8461e2a808a43927192d184,
0x6ef19c524612dad0e046b204b001dda51824f864002bf10878850648eaa808a43927192d18412c00,
0x7321b87dc91923a8f46c3684b4f8b49244b00356611a0c504b6b6e812c00ed378965c61b00036984,
0x1bbc6646d53aa869b06bd4f1e0006e864613ad190004fa43926c2c64b48e83486e45b79cd19000,
0x1c4710023da02bf83a140ce5b740711a5d91fc0014c8d9ba3d9ed9187ebf85082b305cbe0576287b,
0xde56aac2a84c0b94cb51bc586256e580f40dc000dc2f8442a0dc0083a1496dd017072ccd8a1a47a,
0xad1a009878915846d246d507b86e207344a21d15b791871e59645b2b314f15c7f1c421afe769e798,
0x7344a455c796591b30576305c83e14086bf9da7c9e43b0c867aa25661c0b74211ad82f08400d5af7,
0x8f04b8c1ac190374fa43926c26d319099a09142186e1f0d23a8f591afe149647671d8c448ed0dc00,
0x12c00bcef482837694759e515da1d89160bc50846b5a1b1ca296656145467b8797305687d910dc00,
0x8505c1700086e1f0e5afb21b153db8395cb74f0095efcc270ac2f0c16473585645fda92510f3f26f,
0xb347ee635e07b01e0c5c8c1dd287231020f95dd674d1d0dc006b04b73079eb5ee6eabd3b451b058d,
0x764450036c4e5cb11400114375a566694758f679457687608482e266ed3e93e4b5e826071a16d646,
0x6113e90e49b08348e8b4114006d5bb90e464f8ce0e23b3f5a077422b2280119d7aa026245c711469,
0xda6113e90e49b08348e8b4158008c056696bf10a0e85166a5df1bce0a6b5cc86e1f7246c36845,
0x8da264fb56681dd8f6e8158001b1188d297719ca10a3d9654f9e5dd0e8a6da18295ac74fa430c864,
0x4f82e1f8265e9cc6b21b87c39b2191d781ec078312c5600166bce0a731ac86e1f724646c456965c7,
0xa80069679dab689f1d808a146a18d2106400056695a18f679b3768e61d88d9a86d5bb90e46212b5,
0x608ca23620a5db70d478a2fabe61c796656645b20cd4f9e76a0aa0e84e7c94cb5088586256e580f4,
0x160005eaf34fa435a566861a576279da035002c24f97a910486e9b41424693aabd502602ea819166,
0xaa03d0ee14084008d29771f2383e5619c2f845877c46f001b51fa9761f2383c671a400695a18f42a,
0x71ebe02ea80f63a9ec671a4008f6790ab6ada1a09f3564fa43925b40d03286c26940691bc21af80b,
0xbdd8213a466e8506824e1e2af0a87b86c2671c7f084004fa43926c26d1b5099a06318715ecc64659,
0x8b997659214c1940ddef1dd46495127b89d114560d4486b05859af4086bf10a0e852977c4f01a644,
0x3512e7bc2ab7ee228c2a00015df4119fe590ec14aa02a0013111dde0223a8f5690a214afc2800199,
0x4d1dbb35a1a3d940a97a4fa4392468c821b7f1f422dd6a4f4d0d4000ab2086e2001c2a00246de40c,
0x6f16a04e70e51b386c859541a002bf8f5de0a97a4fa431a320881ef6e0250940083e14afe3d77949,
0x3c0edf2aeaa041b11b1461c60abac9881e5ecfb0dc0072db34682a0002606a5be3023e4792edac3,
0xd7defb82df052a80f4228e8140003206a494f97a286dd0de1b8805506800c823a8f6810f21f0889d,
0xb22a8048200023db3797068006868f4a194681db0960e20faf06a4391b794f80c34cd48697a2852e,
0x1c11f96def08e3e1a23ab29b8882810880a03aa80280076f978e9344a119a05952284f36e1b0802d,
0x1842b028000d7231d1d80281452530778708f59c36e1bafd7a0f00a0001aafc20d52ce9188a10519,
0x11d494d1ca8761f128a87328817c6265009830090000abcc475253472a1a8761f34c4a2a1ccde688,
0x73281a206b16c6890e4617c624f8a31241400169916f37be366c21d87db212a39a200a0000a5a6f3,
0xd4916e9a196c52c70dc2564110023a8f422852bf09400069ef8d9bb6d52e0800082e486d41a0004a,
0x100a10b40082db0b4ae208a0f85015df411a227f9665627453e6084abb5e0791f775d618386314a1,
0x47e889fdb02109d14f98ab955d781e774600b723a5b5f6c6c80240083e1475abfe1916637a69d5ac,
0x21494d00a0824391b794f80c034d33521a8817add491df014655a109927aa35409439045ef1ae36,
0xeb4210000baac2f14255eb446b85cc87e3bdf0564a8110005d0a00a00021174658ae2e0a1a39e009,
0x750e162811001ef1dd258d94686246655bb7b89d3b0480b87e2467c09811aa02283e143858a1f5d4,
0x83e14634e06b18a8d5d40a000274489f064958228501009400519ee274ec120790467caa02283e14,
0x49111145ac112c79581505400044513b6ab02ea8095244442808a7c12a1bb485382bad959c604400,
0xdf052b48151200b0bc3a84655a0c836c7984ab5e07b011700b002ab9580baa0228518d0400b00146,
0xba4150005baa41704400eae260860b6ef7524595685b591826073543387e047691e6e17321b87e3b,
0x685b13b2cdb118a76c400987e91a5713aa632f5eb41dc77d5102c00635a10d246494d74aee0315b1,
0x2dd89da83b9b697af2383e1438411b85cc7521b87efabe4390e830df2f7bd169134156b1424a924,
0xb31cd15fab1f98a2e6112fc15003ae045baaee46aa5ac1a81100184eb411001a51d63d9e5494576a,
0x3586c05400c51adec0a5ed3aa8681700142491ad0577c6c12a464d6385841f98a2e6112fc150021f,
0x719d796676a0c77c8e148f0e06c81591b19915847361b1303a9580900015682cd76817915847361f,
0x8120782711016f0bc5a606c278a2330259e6622e5e9976580a02d6660a0a690df8f76a046e152514,
0x35245883caa11885f78095605400771d939411000998f9fc02c0086a1f221ccb000a0000100803,
0x4591d181dc0781c001ef1ad1fa227f27484af411d781ec0460056b775a0f08a3ad9443285ac12c17,
0x7060d4883caabc846744b21e8644008ce67dedb629fb4454775dc22840d003980463d0cc11001d6,
0x91a1bde40c0342c1f0d434f75245a109354aa00b05ee2b4b7d08a0fa227f27453ab9d40475e079d6,
0xad1b105c0073139b49c62da59b2c2a0e63dc2f0c164735856424c6e985176a4c3550140002005243,
0xc8014003ae05c17001235610208400468dc896667c30908c13a470a053ae05cb25352940814002d1,
0x23e6ec1472de742300bf309c2b0bc30591cd61590931b917084b205dcc985a95fd541f0c38f779,
0xb6de698ce67818a51dfb088004591375a0f84cf205e3e6e22005014001ef7f1f447dbba7a9b06017,
0xb3acb68424d4aa89d03b04e76df77ab7c10040000300e91a81c8023000398f681a90389189d14db6,
0x84cac0c430caa5a885d2065f749810a32812744a14ee2ab80675022b3acb0ec24aa010003200e646,
0x1c1348f80a6e220df1276500d08c107668c9ff200e646b3b7d686dfb88a302800d781e746bc83a11,
0x29274fa49652ca0903baa00a001d978d3f09400d781e1802200131778088ea3d16a140fc10001a3,
0x2b77675e0980008248919a1d5025001d8094224593220e0e84c30969d20640a5e88019c0a0037e,
0x2da494faae7a1c655c28000320ce4609c00d781e08b0144c272da494f97adf01449c140010846827,
0x5a82a000285e99c4fa49484b60856a319cbb38e509c280004adfae249c06084c6b38273965672d7b,
0x2826051e34f0dc0a02a09ce59c1cb27d7b1806d58c2800354b3a46319b55628f7a102ab929435cb,
0x8508e7565e0a0001500f039494d23e274536e1bb8682876c20922436553e5eb7c0352703800095d8,
0x4fa49b3921091a1652a8b3c120ee1401c004d12802070655a101cd413d7ade53e926c2092a804a0f,
0x4a28e88b7f7d03800029df09814028008ea3da328103a1b88028221b80963e01c705e88a13d9c,
0x68e7801dde525348f86890e466e1bb86a204f80c5eb7c49d94035dbd51a103ae2b4b7d9fdd802807,
0x1a246df40e0004a732888e05b0f86203000bcc47525348f9b086a1d87ca8129cca205e028005a410,
0x9581a1a23d135dba302720ece048144591d39c04001d67a35eb41584f0c6050000ac5b04800a0688,
0x687540441cd781c001db76012759e8d7ad055ddf8f5c605256b3827050004591d39c120037d01246,
0xb41df8f53c3702509ce59c1cb2e17b01000d52ceac650319fb562b94087c4a57e72c250024806a46,
0xec7c75f54ad8040037e49d94032e2b48060a60f07e110389d14c0f0127f20c1c76dd80501275b5e,
0x6e21a881bb9e0045e99c4fa4392521068683423a0919476e8ca04292d20f850232751e19ea82016c,
0x296901c065240401000778088ea3d0a60f851d50d9a31c0d436e1bde65edbf4d018004c5348f9a3,
0xa9e9b0a4740761176018a7c0700001008038120782711016f0bc5a606c098b22f665981746319632,
0x8095a0e556b10d86c5e68e0137826301c003951644c9f2ce91085c40280001dbb47e397627f01c00,
0x2740f211a16d64391955de53ed502c5e811dfb5e0782249c0aadc83caa0e84613055328841f19a3a,
0x47e397627f02c0002c2090dbb6e21a4f92e5e995df9270340a0000702c6b6edb886a20a227f47d2e,
0x7f2787d007029db02dbb2284fa9ece1d1a17628f05e0e84d940eea8092cbb101905a1b9683001c00,
0x8c8047bd6901dde020068e81068dfc9e00ba31f46ecdb86dd805e0e84c8b9794e01800525314d1a3,
0xbcc475261d87ca87305f6500c004000040200e0481e09c4405bc2f16981b0262c8bd996605d18c65,
0x100611d314d1fc005b072899004000040200e0481e09c4405bc2f16981b0262c8bd99660658c806,
0xe0481e09c4405bc2f16981b0262c8bd99
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1413 71 0x40000000000a768000000000b7ff000000000036fe00000000000000000200200000000040000040266880004000440044406006004026004010040844044182008801e040b001040000001040040000000000000000003003b000030000002000000003203000002000020000840200200000000000000000000000000000000000000008800008100048008080000000881100000000c40040000c00c0000101100019800000038900720c025c0101f0800000000000000000000000000000022006000022062200000200220220022002000200262222106012012180000000206060669c64000000014c0a3800000000000c4c0000099d2754000000004044444d14a0000000000000000000000202220268a500ce04040400220004401400cfccf4e8e0514431404eeeeceeee04105045fbbb9b8000828820999999999880088c16496586410cb3454c72fefdde011100012592092d92c900004007a209289f777777777f700000000000000000000000000800000000000000000000000800000000000014000000000000000000000010000000000410400014414510431c5005050053b19313b3b2393a119b919a2120040111911101833a23222221191800198b8200000205312522518721a2118338101fb8666235b3206051b1380011b92000199980001dffbfff5ffff5f3fade107
      ((Nat.shiftLeft 1 132, 0) :: (0, Nat.shiftLeft 1 130) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x7c810010fe7c4c09297cc3c01269a3e79e00944ce1f138f22e1e00dc6e772006bb7679ce,
0x2a29608202800a7121c5eb5c0702d85e2c36797906a3028039e04904966cf9948000929,
0x4120ddc93d7001169a414d8013c9fd0a8c1a6c2b5b9bbdcca651338f481169a934d26a0c,
0x20f40008a57c446637aaeb9605c61b45e2fbb0d3e00e4a8a3219ae004d8b91061e31e339,
0x9cf01dcc52e1795d8c002e718ebd23858bd034a4d4d1b33cba644d185baea15628029d70,
0x94eea51339049a6935d714c718c62970bc9a51a0c0a0061bc78539e03b98ac50033de3c2,
0x2610f4a4c003b20544a64b238c50037f9c9651355b75902b595ade6c503761b0e4f68fb9,
0xa1b61b31e45c6e5d328a9318ab276c0e5b4da2c7638009bce674f10a04d86c6b358c4165,
0x8dcba65153e2c1af3fa15ea3a0cabc3ea06c5e1429d516911c9aa3b28025b4b895300140,
0x448f932a805e1a4fa8dd459ae002bd14331bc06d4d08dcb8d9578ad984621b9630008b,
0x509acd757ab514336f407196178eb801658f4fdacd756b79b1ae57a2b183380bc6c365,
0x6c50b5cd7890e0695069434897059ab847087747acd828bd2800b27640a892c6e446952c,
0x1a349a0441bacd5c894c16cb9b3785874d00155469028abbc96600a641607384e03acb2c,
0xa53b5392c6f36284d66bacecaaf586846e5c68661f0b3004487156b28020b38076ba2438,
0x832d1879743910b8a343801f8fe61a688910ca608014cb2bb5fefc5024330c39b1729400,
0x7355bcd8a16f35cd6890e068d01ba27055086d46e02f720884708986fb035edebb1eef1,
0x802d2c2f0598010f399d3c60ac3a6595e1982e22e372e991322a87002ce950581ce1392c,
0xa8d205157795200090d9c04b76a5346e5d322d53a2a515e3dc009550b69a03738a272f02,
0x8dcba651523d38a2c65e1f4fa0088172b39459b79a03744a6290f1783dd6600b0e9a002a,
0x6a34ac24459c05169a51a9e37322a0c48f4eb88a8b154d409462006ae09a44459a2d46b6,
0x80b6685616b35de2f061a78887d51ec88e540021e0a539c4e9b34281b59ae7d4f2adfef0,
0x88236036178bc1876a22172b31b974ca2a4c81ecdee5b4e8c4008b8dcba65152640d24a5,
0x2a342aaf3abc0818b4ca0c885893d84e7167118c800de6d254a800890e068312a47a7ed7,
0xe1f0084008f4fdacd7882bd328a888cc6ed580d85e2f061da8885cacc6e5d328a932cd03,
0x7e0c800311922e372e9945484c37e34960f86bd09400cabbcc6200227154647a71458cbc,
0xe7c70394718d9464428f1727f59cc359aef8579506ed03d801171b974ca2a422100187a1,
0x58ad800d86ccb16600b29f56400a050db0d962ac94e000e06f30f0d30a85d513e8024134,
0xe06e8f59592ce84d66b9516d121c6c4b6b9e62e988c9401ec00af454446f01aadae0b04,
0x59000020293ca00804001ee67cf94be627c85f72633308aa45ed379dbb5dc73e523b96a7,
0x81ace84d66bb495e8a19c06c2d2004486950b0c051a8786d45cad2000040524024964d20,
0x198de0355b546e5d328a931796681acdeeb1294127023b3dc0a2b100416700ec63dc0139,
0x6a21d44d93ce50b0310021e1b5172a1c00a246e21cb5180c28616aba960b00057a651511,
0x5d3119280210024134e7cd462d278b0c84442e47ab33f6b35e205458c487034a83406e98,
0x6cf6236392891ae53855e030ab73d2be15cadb01008001cd1cb62dc4871b12c00173cc,
0xb5bc202901b000550dd36c1e03600540105b471246c5386dc010005154dca5ab725c7c36,
0x8bc13db36aba8b68e2483455b072b874e080053ae05a06e541a008294c6d51b80b893a6,
0xfa85c94fd7bbc1000295c8936b8215ab41f000f83f57ca3d02200890d01036512360361,
0xe4c66611548bda6f3b81acddd42e5359afcb2a108b00857a65151119b560361af846dc2e,
0x9a4d638080073df2f6902457d15984643e0081a9c22000e51c6333e7ca5f313e406eb2be,
0xa58c4013da307280d66bb61b2ad088001140a1b61b2119bcea0aa25ab5c6b7a8787e6720,
0x978d8014596d063a35000703747acb75b6961a0036ae6db0140a0099c8269353dc72ca1c,
0xc9571947c8ec511453004a43f379d8d2863576a714adb75552b3a40d51dc225a72ec3c41,
0x9905461752b000885ccea5d46832b00281430655c6b1e45a6a372e9945498ed4e295e6fe,
0x34ce1271b974ca2814482287f18af0fc005661ae72cf17e4e73aee26d46dc6949c6ccf2e,
0x4b36dd554ace91e6e15d958195c1f910b897d13f87e0061ae72cf17e4e744ed77136a225,
0x9a8fe7a1ca18d63c8b4d46e5d328a87a9c4c183b6de9c7f32b3e401b000a61ca3b768aa2,
0x35451244d004f47e1ea75bc603f003f9fe9e20001959f24462ac3f0037c0bbf1b4ce4134,
0x50e3c8b4d46e5d328a93178ed20329903f29b96a251519789a90adc507e00783e34d56,
0x98101db379cce9eaf0ab636288d2bd9a2a8b8f4ff220a268009118ab120004d4856e2840,
0x3a9c3a72c00116a38dcba64518ab18ac0026a65159875385e1a709156c253001e57a48,
0x44c25120049b406fa044c0126007d39f034f88a4c00b763b9d0e006e1510000a2665e47b,
0x4947a7ed644cba6075102f6c516325dc6400202f5951a994546014b55f526bf60b9c6fa0,
0x8b112f056138c265a5d4c6cb60fb40c80198193c1f0ff9c9138ba6ab3b7862a354e27656,
0xab48b459d0622400e5268c89a00e1bf38ac832001c6323caf49130203b66f397abc6acc3,
0x56eacf8448017a4898101db379cbd5e191c6828800071a25f04aadc7d7a488b5e09400,
0x7fe9b442820000ac5c8f5667e8043a248198784e74ced35295ca32298c8004d2547c8040,
0x449031b988faf491308a241db399d129c716bc1000096513a8afabb301a439d25001e0f8,
0xab64b391f8e9da648a8d0fc0134e7cd666c31f910393da38ca9d5117b94805c30a8c6400,
0x91b2c90000e17e81431f8a47e000dd0286290d51c7e5f20000196f148aea2290055de6f4,
0x2500113a6243c1407da0634b0062000138a5202247e483ee6280f07c0a74d92270fc011f,
0x150aef0e32006e8029ab8949448ab3e1e69e1f801328a75161e7a82ad5ad71409cc97b1a,
0x5ebc23532cf04c3afeb5ded2e490ac5ef80a003e1fa9ecf3ceae0b25000e68e8b8fdcb51,
0x396a22a2006e81430d4f28e5f25558900a8eaf59721050031e9945029d4e12c4535055,
0x1f8294a4d24559124aa006c14003ed02864aab640811d4546a64500f5389a005eb2e4240,
0x9bceddaa70d9f51312050037fc85c7079264e50cb972099afa52f90f90a6f3b8ccc1db15,
0xa3e60361aa18c8001c2fd0f471d8d4c944500f5386200056d5cdb608ee37231e7ca6261f,
0x9bc817d199845522a97733462890dd0286d96c06a78d76b2b46200890c83831a03646200,
0x61910b8560b0015a3261b45e2fbb0d3e00e4a8a32183200110b8ae9b0c801cf94be5fa1f,
0x904d26b654a281e754ab83281420e51daed6cc2015ecc888cc6f5519396a36e0b086bcf1,
0xac4742c000530184f80b6ff91c1e4f0b95c4e5f158642050036ae60885b9e31898580133,
0xb0039f297c90a4034a050f8cbee3c64ff3065c542cdbaa565e645cf2a41714ae02c0096,
0xb47a861ca3b74b9594b36c140045a6a37320b259bb470f53af6562c85800db7f5519ef3,
0x6cc769a0a0037c0b451ad0dbb470e02c000a6f8146dbfe470793c2e5713960b99b0e4134,
0xc0a37d519a0cfac05800020201c924f2ae6811640a05cfa57b573046254ba48728143,
0x610e02c0b632f385c0058012c8a582082c007185a1a0b52c2c1600a8df8d10acd250dc16,
0x83585a6f140b38620045a682c16004fe851e0622d351b974ca2a0b0580371b90402000c0,
0xa78705e7819dd42f2e9941c2b850b4422ebc26408628c4794a093877dc0475e110580100,
0x9e35862000e0beea22004ce41349a8e016d76b28914af56c36a30a888ddbcd8725018355,
0x500d4009651384d954abc347472a88a2e1ad84126168e4845e15850a88a80a76c3315a80,
0x6df4603f001c8dd52c5c59e9874b8f86c0053b16169b6a64c1af4868ab1752d69ba24e1,
0x9e4fe856d0d565b11740239987324cbc6a1c960d87f1243549530d855f82c0050251ab0a,
0x386cc6a006ab5156310005b9f297cc4e41c80fcde76bee4c66611548bbb95cb210c5aee3,
0x90720361f9bced7dc91546661150aa46d97577438612fe51279642470f8b794d53d2af0b,
0x46c28623599c826a384cb87583eba8ac4f3b188002e15970f80132c41d46c00e7ca5f313,
0x83c557abc652047e00e130f89c51a8036ae6db3668142088728ed76b02180c272d46dd0d,
0x826a8f6260a0006c30ba85e5d075e9178bc3b5052716b0711efe140030d907e22802372e,
0x4cb58f2bd83cba6131b205cca239c4ee2f75b7082ee2706362af62d62554266702997e5b,
0x4aa85d052578980133904d26a35808fd171e9fd0c393da3850c8c3b5170895909200b087,
0xa3d666458400c02687bedd6d63e24dbb00d8133897e36763bd36b4741280181a7c446c00,
0x5fb15489b1cba1a02d0051c35594021db026712fc6cc577a6d68e826800381b3c9d4773d,
0x61aebe390061a2e8e24cbf0030be8b49a1e2fe12a6970d56634f4aba02c06b43b604ce2,
0x1cd1c3559d9a00b68747360925a978631cd44aa6dc4c55f8b4001e2f97665b13a671e957,
0x34072bf62a9168711c801c44b508e4002db78c09f2fc31262e8e168005a48278f6a77d,
0x470e401b11cc6a657d1812c00de6d151013c4db598bb7dc0f400876c0e5d0e74dafd8a39,
0xa18b5d458d20187a876c0e5e757149aebe07a3629acd44a818003925df4bb47184bcb649,
0x46c2829cf94be43f379dc817d199841e2abd48bbb95cb21717890181da4789e70eb09540,
0x5f466611548bbb95cb2171789034942a0f7d5e8c25f1d3b9251d17bb856e81a2decc0e00,
0x15896af78108500007998d6411e9a4d5171b1fcba64928ac0c98070073e52f90fcde7720,
0xd4bc4761261af488562da754c696345eee3e0a9952983780480130bc4546132b503c2a00,
0x9a4d4250a80df456309dcc84e75d62f5c307985d84162ae98e069e09001250385ce74bac,
0xa384b9ef90fcde40be8ccc22a917772b9642e2f1206928541efabd184c8ea06004cc6b20,
0xe272b8bcb2101c00010100e49279573408b20537c63bfe470571c972d461a067181e861c,
0x251548410000df1fd9054002a15eb4d2c68bde02823be05001011fda024000fcde07c2,
0x7af0d251996b02e2c1103c011707c6e2b2e07802d0203785764bd8c5e05e30996a41e0f,
0x2390d4c120043544a571c2c0f331ac8207379ccd26ba578b0c88562d972b29d531682414,
0x82ce2740eb808e11785e9e88b63e29108e10e1a8ecd170800217039cceb4af109b0ec644,
0x80026635904d26a100938d4a8a82ce0f80e5edc210100005c58220a002fc2c990494a90,
0x9bcee401baca9520be0c1e8e5156590369b148bbb95cb2116d1c5a4466d141971d82fc24,
0xb59241b706a049c4d6a12fc6cd87626c240013261c9115f8db5eef0900021cf94be43e07,
0x82c078a47e1dac1e00e7ca5f21f9bcee401b175657da640454268748bbb95cb217178901,
0x8002403f8f22c20000e4f68e0fa75445e14974c8210a83df97ae34b288f812998d47e45,
0x7c87e6f3b8ccc22a917772b9642e2f120b01b598893470d565000d43b51b0954db898abf,
0x4a55378b74b40daac4fa14120045123625da396d1ca844048010abf38d441099afb9f29,
0x8a9c922eee572c8412719dd96bd204225fb4b85e43c1d9ed1eb20c8ba011c8741835b0d4,
0x994543d3d5e13206a582ce01d70842f594810480266bee7ca5f21f03cde7719982953890,
0xa18261aa503ccc6b208f40e693545c6e5d32264540e00a704013208f4d39f35458d6372e,
0x97c5c928e07801283804c4e41335f3e5fb19982a62a0d0073e6a09006ff91c15c7241f40,
0xb85cf5a498742d1c100e06e8fb32d83c014053b6198ad404f1ac100043544e36bdf6da30,
0xd7bbc0e0089c8266be94be43efd9bcee33308aa45dccd07d46fce34b289c26caa55c7428,
0x9a73c13331c02d40d76b3cea957512bca8ad065021b51888dd98e40e51c514faa8cc65a6,
0xd2039c2255df40100000808072493cab9a04590280c07dab9b6c110430184167c036140f,
0x6dd6410612f28c10000e4f68edd4b289b754ac820885c4bab94683058018796e13ae0b38,
0x4e41670dbaa09748080025944dbaa564bcc3e13ae0b38d209418000f4f68e0cabb752ca2,
0x2eff8333904d0120ba050e3c8b4d46e5d328aaf09808a7145460c6edecb2c3e13ae06a5,
0xe371e0e7f54b2cee0b004357708839fe5ea9659e8120000808072493cab9a04590280c07,
0x22c81406038177fc8e0f2411cf94be43f37900d286be8ccc22a917772b96425129607c4,
0x9845522eee572c840b04d39bb470f4bc82bb5eb8c8c77bf252140c0000404039249e55cd,
0x3a11928010000404039249e55cd022c81406038177fc8e48239f297c87e6f201a50d7d19,
0x9bc8069435f466611548bbb95cb2102c134e06259b754acbd0341d3051e5f322f90738bd,
0x10100e49279573408b2050180e05dff239208e7ca5f21f
]

private def chunks_2 : List Nat := List.flatten [ch_2_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 3 9 511 31 240 63 0x40000000000036800000000002ff000000000032fe00000000000000000000000000000000040000000000004000000000004004006000004000000000000182008001c000b000200000008000240000008208000000004400500003004000000044400220200200000402004084000020000000000000000000000000000000000000000080000000000008088000080008000000000008000000040000000000000800008000038900720c00480101e080000000000000000000000000000000000000000000000000000022220000000000000002202210601001208000000000406000946400000000080a3800000000000c0c00000d9d2654000000000000000c10a00000000880820000000000000000608500ca02240001120410000400cecccce8c000000000064640666604004105bb3bbb0000820800999999999800000000080580400412400452de6cde0000010000100124124900200004020800977327772677700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400014400400411000010400113180101112181118110010000022202110100002322222222108000001098000000003112200009000000210000002112202011120000011100001990000009880000d95fb745ef085f17aa6127
      ((0, Nat.shiftLeft 1 132) :: (0, Nat.shiftLeft 1 130) :: (Nat.shiftLeft 1 122, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x93f2d0020b93a51a6c241701a9df2e0021e1ca554921bcb40061f1dc7f28c8329ca97a6259d4032c,
0x4920b86e51cc4007e18a7be2f1132f4920b84a9bcc00083615a772f000b9988ad4ef2dcb924834bc,
0x111e27ab2f9fd804905882e12952564e6b301dc0726e0cb40051549705f67933096adccb72d0021e,
0x4905882e12952564e6b301dc0726e0cc0004ad2e7563e61b318d32d70e5c7e330629c17be2f8c528,
0x2322b8ee1105e82ccc0095aac01c0a99f320023ecc6347e330629c17be2f8c528111e27ab2f9fd80,
0x1905b52e917086400299a9c0a19267a7407190005f58164904648005e58e411c780a258d581769d7,
0x629f3788838be319f4447ab2fabd80ad9ce4fdc0726feb81d09805594ad0cc84bccf20c79923e5a1,
0x8c66c2fc319aa910023205e8e9ace99f4002ccaf95d4b00330749d58f2434c9e422cde0e8514bd83,
0x1a1565ba116fe4dcc80093e572785cccaa71122f1a1565ba116fe4dcc8000645bab9561a33200230,
0x629f5b9835702604fcdbbc8005e58ec89c780904c7a35ca329ca97a6258f40733000f9cc82a2de2f,
0x8aa477912f7cde29f6917a98064a1938a52c8f33bc9837d6e60d5c09813fc08dba440052efbbcb32,
0xea6ab76e47a9f6602b3865cebeb34001f5802e45543a329f39eeaf112f20023e921d27563c90d32,
0x1c39706449e91cc60b93a5683532755868d0af2c6f2629ec84a9b7052878a819fc188be329ec31,
0x84230cd8007e18a855e98c3340032dcd1497d9e48f2dc74a3e61b354920d2ce4fcb40082caf93b35,
0x525e48f1d28f9868364f2f337003368f9d2756438a88b628837a631cd80087b348d1d290c8b62a15,
0x25a971c351549705f67923cac2dc74a3e61b354e0ad988b98d9f2629e97be31ce000cda5a971c3,
0x1f67924090adc05c709af3800337ce3398d9d58fa348622e8ca1025d8acdc007e18a7a5ef8c739,
0x82f3593aa22c4cab933a00236755868d2188ba328404462b384bdf37aaaf601c14096382e1b94502,
0x2773b5e58e71e02412258d6d175f3d0017d605042389855f3c000683e45d5933b001f27d6992ad44,
0x816409dadccd5442d4602aeb1739d34cdad87ef30aa4f95f3ccf70403a52a703dcf80070cec94aa9,
0x8d6d175f4000252a703dcfc0075586ce98a7b1e98ba31a6a6a861f30c63d90d284be7b061c17d9e4,
0x63359d944180abac5ce74d336b61fcf2f30a81f93e57cfc0ec11c3b8aa901b3b5e58e71e0241225,
0x705e470128be5397aa1f602f9001ec7a62e8c69a9aa187cc318f6434a12f749c17d9e4816409eedc,
0xb9dea70dc06029c4fc4c36d44c0a0b9461c87d3940800d018a7c9f5a669a2aca95120bcd6a2b72e3,
0xc08008661f8c939111c1abf3e0020940b3e506f960d867c9f5749d08f24398299a69e40e8194bd49,
0x505e4742604bd497cdc3c09c0b99f5629ec7a6319a831408004fcdbc0b3e601ea8c2164e5c184ea8,
0x8f2438a9e44bd497cdc3c0ae67d58a7b1e98c66a0c740001c00d660c0b02001028f9d27563c90e36,
0x102d02098364f9582894a0b510b760d867484c8f243981e40e8354bee77cccba8f400023e749d5,
0x61a09cd544318ab62ab117a101822e8c231739dd74e6a8633f8542093d336b4311621fc127603b37,
0x8c6180c66ad02368d1d5d00007c9ec62b4000337d025a971c351549705f67923c902b0b71d27ce3e,
0x507352a6e3d0c008d9d58d238862320424f0ab42003408418a7c8c68d9447560b9463486f410022e,
0x33ccba9135315d0982e70e34500341a669aa921062b427d6e70e260d0d86755d050744000abce944,
0x19e31d1c008607a8cb460021ed157f842158c345002098364f958bc0aa2f82d836182074a43a7451,
0x7c98ad280060d86749d590e36145f2a93490030bc6b26c371cc9f0ec4347c4578cb348003465fe10,
0xa65706e78d380093a510967807c1babb4d000b9988ad4d73532ae4d30008da347574b00231a69ef,
0xd2209d2746d2f4a8418a7c9f5ac299064abd31412b662d381fa22780825709c25957450022fab82a,
0x5e184c330ed3c006f9ba6f136d240082e1b9474800345ce736d2e188ba328409762b450025a97345,
0xd2dd58622e8c9868418ad2138510ab2d662a64c6316e6d434fd2657ab42ad44007e5f37d92fd4000,
0x946540d63d0967806eaed49f98016d6f9b9c6b26be71cc9f2cbe400d3dbe6f14579df062f5200236,
0xd4f49d3df98019bc3b0cc6902be40093a5782c2894944133530033ad0cab505442a65f98a0bd224e,
0x1d361dadbcdce87d33d540093a5782c20512ad2af540018a7c9f5a669a066f9619d5505d097e60,
0x4098774cd9b12c30a9020030ec331a409020020b172a0a8000d56c4d5c002aca99894406e0ba6f56,
0xbe400d46f9841ec8ba308c69ad023d90e6a861f2749839ec189db54d49f97cd2f4a1c16f2a04e356,
0x2ae7607e62d275879df061f593c45060340002c34cdd6d6400526f961dd3366c3d6000c3b0cc6b37,
0x1f27d699ac343705c04db43002108ba308c69ad023d90e180835493df374b4ba827b7b1440626a,
0x62a108c231d5352d60008db4b863488c9440aa572d662d2743001c3d018ad0f4bd21442acc6a6740,
0xd4f49d3dc3705c04d90200340d3f43d6299a68ab066105118a82f4893b3ad3662d273a003417ca3d,
0xd0400d242598b400002a0822f0800033cc6a8f3a0010296a5cce986749d590d41d07447425f982b0,
0xc76a9abb280c7299a9ead0d796232a5e98963d0140800d057d6059f480901e526d0c003e86616d54,
0xcea5c0d6e67d4cb8eb2fa8e9dd401ed3dbe08340ab6d96e9364f2fd6df1ac99e45f31cc9c657b613,
0x8797f842158c2fd00178cb2d90020940a1e8364f9582894a5582d442dd83619d27544c8f243981d0,
0x3e3158422e8c717861f0d2d455b5f26f1c12aea6ca80060192c8d8f001796232a5e98963d0140400,
0xc3b1dc4328c7f29b65bec4712bf501c872a5f3143e2108c2317c1455b5bc95cab082adca80063f14,
0xc7710b6728c7f11ca501c4b21c517c60192c8f44001e97b2319a831d0c00d1502c2f1ac9b0dc7327,
0x7c22f04e9e05c0f02ecdd680097e60d25ba95d360a2527044cac16d7e7580030bc6b26c371cc9f0e,
0xd6c0092358d6a57d6c3a0d6e7d600096ab00aa2f7054579df067b5b003496f1454d9f979dc067adb,
0xd700080358ce45196a5cac29e705454d9f0701ba97e6267ae7354bac39e40e30c4b303602198c87b,
0xc85955f58167c901e6013fd3a962da7704b4d5dc003243eb25655950007839d33d74005f18bc330e,
0xce5f296851ac29ea90317c145525bc93a57791b7c6b260a02094a55c7327a209ac74deca31fca501,
0x96a5c0802a2f22fcea9d619f04edd5525d0981ed0e2869dc1f10426b93240023e756418a9d28f243,
0x4d93c509b7c6b267b6b8c73279b9d37931dca31fca501c85955f58167c793fd2068d344991048000,
0x525ed9ba770527200339d2e1825e32c900087a0d93e56c933434234a8e9d7548b90c654f9d097dba,
0x9b9e4c7728c7f29407216557d6059f40f4b7ca06a66b7065d1d39a275520000200aa2f8ca727c218,
0xd2ddc0018a7734582520c925a9ca4f95f496f25f989454d9f02ea31a79ea4952c28b1ac99edc7327,
0x481dc9ba1085630480008f9d59062a74b4390e6e001dc8f9d59063674b4390ddc002098422ed2a18,
0x8d35187902001d54f9d097e60d2753c94009ba098422e8c231a6a18855f0d2d457c9bc60f549c800,
0x4f02894a051300d5116d56c4b7c22fb404405c3e13ecda8c99cd00040a0952325618aba65f231a5c,
0x5f58167d039e34e07734000280aa528bdf0526055b49a278cfa8f5e0003ab9c3597e60d25ba93a57,
0x48000cd25a9735e93e57d25bcd4a628be315169e0a5ea79d2528b1ac9b1cc9f1dca31fca501c8595,
0x8aa477c9f5cd1417425f983496ea4e95d3c0a2528144c035445b44b7c22fb402a9680e0eea3b3c99,
0x7c145525554375e0020b83656cd0007563e61a0b93b492c6629c80048272629028fa44921d574a43,
0x7931cc9d6dc75f08be31ca31f05dea067294054fabb21654be5f58167e7840f5f000200aa308bdea,
0x968ba53d2c8175f0003a0d6e7d80000a252d7a5a0eae70d65f983496ea4e132ad4d93c6df1ac990d,
0x47400d25bcd4a5f98a31515ea79d4f680ba969f5d83520018a7d75f95f496f35297e628c5457ab60,
0xabb6097e60b41ba03936a75b72fb1ac98659a31cc9c26c76e4ca31fca501c8595604791a9544d11d,
0xd7dfe7b35293a5712c28d7a5296aad0e91d555ea8c66a0c51d001f079e2f8c5a005c447a8197d54f,
0x8f9d574a3c90e2a22c3a7f9a07913c6ea5f74035bf9a0001274ba724cb348fa488aa4774a3c90e7d,
0xd4a4f834a18fa9e7488390da0000bc0aa2f619d220e43d480068331cbc448bdef8d1d220e4368000,
0xc98280aa5553f1cc9f1dca31fca501c85955f58167d031e4ff806788e75d71aba68dd6d7c006825a,
0x67c793fd2168d3a50d10484008f9d574a3c90e2a144dea79f00c545526856f24e95e05791ea6df1a,
0x51549144de0c5356df1ac99e49e1d09831cc9f5db4038c76bab9f28c7dddca50153f21654d85f581,
0xd84007488b90f5f0025a9735fcc60dcd24f958282f02a082558be3061a9d7c1ea755d28f24333ccb,
0x89a4577b650017d6059f1e48e3fd34499a344364001244ca72d8c002f20d93f62001f8d7e3e8d331,
0xc7728c7f2940721d975c48752001c163eb07c1ead76ba7754f363643e868665b15c1571e5bf7ae1a,
0x2f3520a8208be328c18361a9d755d28f24333c51378314d6787425fb41ba4d93c6df1ac99e4c7327,
0xfa3e5b1d9400d71a068000cc60dcd24f9582895752d858acbc448bdef8d1d220e43d480096a5c,
0xb925f7cf1cc9ead53f1dca31fca501c858fd957d604981e510238aaa39431d8aa001344995744110,
0xe14fc0e1968000d843a60d8a20e2f110f0681f9515496f1c193a57791f6816af6df1ac98b32f360,
0x3e8686c57055dbf2e1eb84626915de6c400d720067b0e7930c5253c601ba7025f9887b8cae7354ba,
0x792b06df1ac98280aa558cb1cc9f1dca329405b15f581d919f3fc8e805031e4d8b69349e0e82a800,
0x2a800d4a3e755d28f2438a851378aa96a5ca79ef0c58aa15f5681217c1ea801455254f6f1c193a57,
0x21e8d1f8968b92f26295f494840064f173fc00d8caa4add58f986cc76296a347e18a7bf2f8bc44,
0x3e3153fcff002126c657ab4289561b8d1ef8c6ae06601003492c6626c4002e46798a2fd26570a99f,
0x53d452e8aa0023e87a3465def7e22f9687b0aa57515bc804007559f8fa01485244840063d7ca3800,
0xc7327c3b10c7711c4b28c7f2940721a38f83fd214c92b805d2d7e43968838be310aa577ab496f262,
0xd31f5804007552bd85d290c5120e9e80400c2f1ac9b0d5e31cc9f0ecb121001be2ab0bc6b26c3744,
0x6b71cc9ed979e3d908dc7912cb68008063e61b318d1ef7e25ad89244ca0b848b998a9bab8ad1813b,
0xb930cc6b2663d92c7327cccf918720c79a154ccc4f54a2b9a1001535d55e41953001523c4a2c6b26,
0x61e79d98703837981d1b92b3224406da0aba6cd020370001003e8b02a6002cd1b35876b440c38f1,
0xc9b30c7327b65a10002a2b4230dc447e6a74a1f30dc009729e70d454da06b69f37aa99a9da18f643,
0x968440dc004913282e1293a51952562c662a6eae70460065a1968ad0dd3b2bc37001f9515c36e71a,
0xc6b26c7327192d91900051549705e4815f6abd87d81f3b414f361a10023ecc6347be2f8c437cbf62,
0xddd54c92b74a3c90c5120cde8be31a78447e72f8a9a170c646e6529529c0a1b7066a74a1f30dc00,
0x8360993dd09833a0a25203438b3c9ba90c5b9df65253c5990b190000de6e841dc8c2150dc0080583,
0x7d69eac031705454d9f07019eb9f0e790389830c35580c0e1f496198c8f09e04210255190009053e,
0x599f53400019336342414fa0d825d0982a331750b9ae70e0640025c70c64d15d28f2438a8517ca00,
0x2a662d34b968400754648d9417cb398025a971d097e60ac0ad70c38221c166d454d9e7909c0792e7,
0xcbae4770003423e61b2a825a1ce7248d21e3400096a5cd19c38d1f28034aac299704192ad5f4ee0b,
0xc6b267918f64b1cc9d4cccc6878b209b27fc780780611926f86fe6c00129a09bd8040051549705f6,
0x64b1cc9c14b9f339de7aa3436866d002ecd15afa17c1aab8615293d2b9dc001f0679abc39e790b0c,
0x13b3349db75dc9b22f8c69e08eda7cdeaac19e6adc1c39e778a3d90936c331ac9a7f041e47018f,
0xe0ca33660a96b0a6d5b7cd529b145525e461d9e74613975dc002da8bdf0679ab79e3d160109da6c,
0x6df1ac9b1cc9ed99fc008f986cc6347e20096a5cd89c34c9242e66282e4e952562b5dc7d4afb72e4,
0x33c008373493e560829d33ccb4d5d098038b9dc04d93c6df1ac99e4c7327b64cb00145525c1792a5,
0xc39e4c313c601c0b9c38980d5c0e1f33e783c232865257061c956b00f4370004215a5553c407ceb0,
0x371f08c54f7a8cb00037628d0771d54c92bd7dd296a5c8f24370c51a78319c27f7c0cb8aa007d59e,
0xc39e4c330232c008c6850c5dc001455b5c113254abc4b0eed034000972b070dc1514cf001e761d9e,
0x13ed09c000c6b26c7327b66850030e7930cc0a700018a801f532d557cccfd803a982e7341dc7a99e,
0xc9e919c00094a540a24f12c4fb42da001d00d6feb6400801f555760b9df39c2856e6529502893c4b,
0xcf515497cd0d55670001f90ea7051549435f655760981f3340d0001c39c2d9b69b9c6b26a171c,
0x3d54fa799b7cc3152eb0a91c182936701b635660b6838036e7b3df613efab404b93a510943f9a04f,
0x23d9ee8c062760385098125344cb003348fa48755d28f2438a8cb7b0d0971c39c1e761e8537052,
0x494dc341ad3c4588be760c5f00ca66acdce32c00781feaccd000187a14cb35452982ac0380aa2ccb,
0x13c00971c39c0cb62a007d6e432ab0a95f39b15232c0084a9b7053632f0e79e3d90b0ca05e47892c,
0x32c0049d2e13d327563e61b3182e4e952562bf4b2c4cb7e6f262a12a6dc1515b9c6b26a171cc9f2d,
0x8f240909d3b72e27381a4ce6a9903106c129567b09017a3ccb7f98064a1ccf6f332c006b755cf73c,
0x9e8100527634000a16b1601e48f1d37813387c589d832c12f303a4f080d0001c36e71aaa685ac5e4,
0x9b23d90c0974e76b1050083599b0000e831b926a06a6c001fe3430c6de2195b0eab25d61dd38f243,
0xa30002d4d09b285ac5e48f24074dce6b53387c589d832d57040824f03a810030c6de56c3aaca6d87,
0x2642a3c149b0008f6439ec189da830b8179aa8fa31e4a15b79b29b06e83002dc990249543d04ae2,
0x8ba308c73f86354a80cba06830c8319da6a7b66ca16b1601e4900587393332c006de6c94656ab025,
0xc80e343046b61f34000c31b7c3aac61f591420e9d807026f79b0007e750d45284bdf27058a84060,
0xc9de7ccf203e468c7a92591bd9b0004a12f7da6ca16b17923c90242b71d3738244ce90060179da8f,
0xc3987d64a2142ac9d9b74d9c0a063d9ec1832c00370d59812c0e1f6b9e810031ac9a856018f64b1c,
0xa65f332e0d2de4f32c0032e5a971c33198a840608ba308c73f8603d957540824fd2ea0341f09b30c,
0x60e6c0030cc39873d59b3432a74a439b85267a9e7c26c002415220d93cb7340008f986caa09520ab,
0x67a9e7c19e0032a5204c2225260d8a0a0432ae101822ea9f3f9d8009b28579e48caa09835483433a,
0x6dea758c3b12ed012c00269b95b66c001f99726c8d941742609da449226e74a4379d8a61e8580052,
0xa0c00c330e61cf566ca912e415220913254a65b77cd289b000ca9d290e6e629f233e999b25295028,
0x742600a2521328c00236505d097e609b31aa173790548826761329ca0df260d8a1827600299a6819,
0xa332abe5d290e6e8a987a158a7d4f57c99b33f6097e6012e6c2ad355b6da6e44b002415213e8364f,
0x18e80a50b45da75d889b0005d96c5910f678004a16380d9b001d272e3c4d4004874f0dc4f67a76,
0xb6800c831e9d86867a926f4b091930846d90012951908a48005293031e910017d604981c47352a76,
0x9d85bbc9294c0b0bc800310c34d2f20017963a02412d16051fba400739713a9ab85af307ed95e66c,
0xae616ba5339b0000face0302d35eaaab832b6a5dac6b4ae6164cef25e58e71e024123b6051f47c00,
0x8ece0302daaaae07e6cc831e2c17d6047c1c6912c0001a19ea49bd2c2464c2112c0005e66c976b4,
0x7d9e48f240b72e5b7c160545499e8f090b0842309902e47c009e02fa71c310eaf7cf3f8ba3247e5a,
0x738260823050a9d840969ddab7b64600148a3353130d394a548da0b7859b6df1a5e285c71c17ed6b,
0xb68007b41c6029d1589650a6c0025a970cf70c387cd497d9e490242b9edc7984970236b021e8364f,
0x7ce9aa8dea1122f600e78ea7879a3d0c6e9001f67924090adcb7de6099c08ea779b26c0021085630,
0x8f6427912f5a1f3a669aabe107a8448be326003186022954e79e2e90021e8364f0a255b6a6c4bd68,
0xb80412928fb8493ac8008d9e68f451ab20b584589a5ceadab20c468a220195c20ac800706e98d9e6,
0x7ce99a6a107a98063d92ccc5bc831eac9687924279a3687a0d93e6cac800aca1e836a325939702e6,
0x836da93e3a0a26c94a555252f035c3971057cecf4fea326c44ae8e725939ac80091ae95152870de2,
0x121689a5ce47c0070df3a7283be40093e560a2526ddb9516f30031ac9978a171cc9eb2761fb8da1e,
0x93c2822c002a4ada7eb20011facaf383636785e68f642146ac82db7515286e6035860ebe58496de4,
0x90b13145e4a79667c08322316c5f15001843c9e78f642145e4ac9a422e5ca90887c9668d9b994a0d,
0x61cf5cb23d798498daaccd20d93db757c289484c22c00146aca91b77cd36a05c0cb0003cb0f79e3d,
0xa7aa499c310f62e0ca10a20f5000f558568288503723da92670f632060f50008b7e65a970ad70f15,
0x784f5610f279e42585e4838485a25b9a5ce22c007e65c70c384d9c0b9df63d5873c9e78f56128848,
0x3d699a6a8308a32ad0f17aab93d4007cc3d8cab93c4f50030c22d48a304c34e52952360a24f82db7,
0x34e52952360a04393e0b785fb5a1ce3d561706af7cc3d8bab1ae41915ab49adf00529e99c103d400,
0x971e78f64270c387913c702e13d50b145665a29ea904c949ce7c1f30f62ead2b10648b00148a304c,
0x90b4770c38791484f16834c887017bb86108ba308c6180c99799c560528f3d4008251f22d78a15f9,
0xabea6112328617f84264aa01a42c007c97b840608ba309933f0b81c93e6701c1c001f979e5a9723d,
0x12c005216b34df67923cb72e5b7dc0070cf42dc14d9284e4a699d1f841ea640d3002309902e47c00,
0x22c0012d359053e4add07225f9808bc2efd5e2858d9e17ed8d2a4f534de62b63d969f85ee1020e31,
0x9ba1020e3120c009052bbf63634e5a33f477c97734c00ce5f879a3d5ee1020e3134c00c39e4909e6,
0x628640025a970cf2b43860ee7314f5001d24d7458f2439ba478a98ad6df234c0034dd24d643d10aa,
0x19630a74448c8635f581238791d934378003e86316d5118c000c4deabad00b4de000f5ce636b6864,
0x1102d2fad04cc0e1969d378008da1e8363a9decf0989bb00de90dd3bb613abaa90e2e41881f4cead,
0xc63d90e18798498ea77b002674eed84ea90e2e418863604791a8764d0de001f3379e68f4318beae,
0x8366c37800c7728c7f2940721a39ed378de00210b6a318d9ef3d400a182f37a99a6aaf7a8448be32,
0xe1f386049c7728c7f2940721a39eda1a7707c26b9049001e491a4276049b0049000deba5fb8da1e,
0x5b7609804c1300020c494acaa4d449000d39053e825d097e606e80d191c83d4de96a5c33c2a8be32,
0xc4020c46ad2a4640004c19241c944c001d24d72a90e478aa6e8158ad61f2190004b92774a4343670,
0x838417f5ee188c9f2112af20c008ba3086020ab4a95ddf2802af65c443929020c00d130e84230,
0x4370e5b7102df111240022135cab449b888002414f948bf5d097e608d88396a5c08230222105ec88,
0x206ed918004d72ad126e378004b93249d354370e5b7102df1113000705f61244cc34884b93249d35,
0x862320aaad2a711c3f1dca31fca501c85955f5816450313000841fe8ba309aa64860657919750a1c,
0x6edc65715c0004c9b1354752013000907259b000c344c37a414fafd7425f8d9ba191c8786465fd7b,
0x5c14a899dfba400261fa8ca371a8e849a8c0004410632b906a25134250008f4318be7426270001bf,
0x2a1e68d8940027079a3687a0d2a2778ea7309820196ad50862252a3ae28cba534498e8250002b1f4,
0x8e8e409817b32dc7384150a9d1963a0031dca31fca501c85955f5811e55c2525a0802a8be730c63d,
0x5ee188c8979682a124004acaa4d68c001204d6414fa093d5d097e866e89479240909e68da1e83677,
0xd26578623225e5a0a84c00145525bc93a576df1ac982894a55c73271257c7b44ca323a37a413d57f,
0x50a1839e8fc54007c1ed8be860aa5a0bc44ab82d2fad05080e1969d8e80037a414f8f57425f5fd7b,
0xa79f57c0d3d704c002414f8f57425f983496ea4e95d3c4d9b70a2529563a5f1807e65a1e0e40aa32,
0x18b474d3000decaa478aa6e9218a79df27d75b62d2014400a304cc55d24d74590e2a9b851ce58a,
0x53ee32bf11c430cc6b26c7327c7728c7f2940721a39f07aa3168000629f5801a0d7a57d6b4997cde,
0xd7a00c31b7c4136c45ba700b3b8da00031ac998fc7327c7728c7f294072180000d25bc989362e9c0,
0x34c00c31b6c431152ee37d6fe0e30382aa4a640f08a550fc409a2cd07e2f04e6e002057d9a093a57,
0x37800cd2478aa489f5e734df996a5c379ec6813c6e9c097e62b6dd0354ba4b1f3ac26e801f07aa31,
0xab5bc1440091e2a921ec7d417b936097c62d25ba95e684f1360a077954e465da00035e2ea5798b49,
0xc7327c3b1dc4328c7f11ca501c494bc868e7c0f83fe2f8c5ea53cde9683a6821e84997ab8f106525,
0x1913c4d82894a55721e12217c7b63a918490008870488001d24d63c90c514c92734f0bc6b26c3744,
0x982cd02c4b0000100803892278b32b7544b6f849130519053e4ae6cc2dd097e60bf70dd25ba95e36,
0x5e58e80a50b45cf75d8819000c831e13181665ffb49bb2ba8292611144001f06e3f164130000e040,
0x6ed3d190008d63775cde0006e3f079588d3002fd8d9e17ed8d2217f8405e9905e00218ce23222000,
0x8bcaf7aae70280d5043170267722889a2e50940793c64082c473942258d360599199ff94ddf379bf,
0x7dadc17a2892de17ef436356d5fd7b640ab1c87094a557c9ed33eafa9a999903ad825f980442543b,
0x5100a9487217800bf636505e1722e52905e4fdc0b99f55ee107b264178007d85eb705e00145525c1,
0x7ef436357f5ed907c9f5b72e6b8b6097e60700a44fd42575ed298a9992997a928706afa983b2be67,
0x78adc7d5f65ed497b2647a98f60192ccce2954f96c194411981dc6d95c640006470e5c17a2892de1,
0x344d4980640030bc6b2648578a171cc9dcb90242735e71793249e7d192348aa1e178007ed8d5554b,
0x307bed4b4d4000a8688bcff000667ae111c24593404778d1001bf6ee611c000559294c10e19800,
0x3fd560025fd80357d6dbbf9c8680007b2647a98f60192cce194d7323fcd197f600d5f5b6eef72156,
0x1d01913f7480099e75368da000db29260b9435722fe740000a252559dc7a98f60192cce1934535,
0x8bc2305c44a9c1916eae175264ddbf9f0da7553f191a652c6dbeb4e8e800738a4adae503c05b35d5,
0x8c17111d5a9eaf4ff06065c0abae606c3f9a156001dc7a98f60192cce1938a55c80d14d71e1a0ae,
0x350dbb8942298d999d8f0014970d5693e5711e3a7b2647a98f60192cce1938a52954d14d4688bf32,
0x79d32cd27d8a24b7ed557cde233c3a681567dadcb9f609814b701a663d45704d7abed00ed56001c3,
0x3f0736cd6e71cbba4e46000d11a23a001455b5b79509e75400c6b265e285c732713dcb8f240909cd,
0x6a0f3138d26154021a48003208ea46c6f1e63247199165d9ac3f246000ae2ed4050ccc91c005f581,
0x76a6c00248331a89b0dd3587f50248001c53d116a01859f0cc330006cda83cc8c6166c0006645976,
0x1d97f22d9b800ca32940501001eb84650985a83488675d40984004290698661001fa23250621a8,
0x7393f4d6fa701b609efe9a06b7b2cd771ea0ae6091a48c9979c9e6c19a616061a4066e6ce4d71d35,
0x33db970ef994a540ea9c828283882295db7682a71103b8be670c44a699ad52c723a46d256dcb2df6,
0x89b70e9287cef9a9c4a0ee6704ae2b95f57d9c8bf9c00d6604fcdb048003c9e7556f3789f311dd5,
0xa9c12001f68154f7ceb070536700d5982e70e246002f311c12515497550d048006e5c394a5497028,
0x4d400179564d587049f9370529729e70e464b13c7cdc035660ac038b9c36b40390ca9d03a520a022,
0x2ae1cab6cc0aa61001d97f2507f0007e4ba96a4800230771352fcbf001c7711c258246002319a831,
0x1cc796509b800515496f24e95df66dc2894a55c731d79240b96dfb7045700b4c3542c3dcec465d,
0x7928c001c06eadbc40004f12c6ea629224800242b95e7c771cc2c4594a540a2576df494dadb7028c,
0xab2e514a3d9b8095b1699a4a7c940079de490b15001bec413c4d9bc939b7c6b26c73274071d9868c,
0x80d685cd14cb400a052c6a114cb0008f4a79a4188ca7b863290013c4db15a1587c2db79525682445,
0x90242b96df79c86a170b1165205454a3dae247250016c5a7293772d7db15b9d870e2603572d0032c,
0x5932e000dd14d72a7a0f93c3108230a2210cb4005e725c94008da3487a36001e17f3257032d9ba3c,
0xc6b0bc6e093cf1d7ede7c54f48f6425a1736c9cc794dc3422d6a32dcba56ab20f28975c940082e0c,
0xcba49712f851845951b85c800cba0f95b2e0004e229d7b3ee77de2dcba0fab226289c75d62600325,
0x71000711b85819c002915ca22a4a496e25471045be17200187670f63d8007ede75a0dc698d089972,
0xcb4d0001c76719c0022b7d1f14d12d9fa6d7dc46842e7b3c38980d671252108729e1c40004527ef5,
0xc9b27404d00031ac2e093d9fb79f158f5684f0dc701b6698ab342995c8dd14e9eab0316dd9c71222,
0xe0899813383a5dbd1d171000a569674e20b125d6ba0e86232d642a5c8007e65a971c3c9585620d0,
0x7cee57926e61d69375a72adf7976f4701d1982e6b9c388980083a1c88571d65d60a2c4b302a7dc00,
0xca4455a6e59ba260018ea15c7809e490242b94a7116528de2b056208ee3b002f36de519520da8845,
0x4463b00145525c17da26c2d8ea15c7809e48f24090a5029d698de2b752208d626002098edb789a54,
0x66e3b0022670e5c7ea508ef0b6e6546de0b66e260018ea15c77ed6b8ede4902fdb95cf291698dd71,
0x5ae26003265e727405fc8996c9ba3c902e58ed8e71e02941d473e298d637881cf0030b116546de0b,
0x3d9be515b76f24e898003c9e45adcf0013e7228c8d9e1341cfc6b1b8eee589b1d3d988340007ede4,
0x5b0006e6f9951286dec40016b5252f41d07001be515496f24e791b7c771ca5800c6b0bc6dcfc7588,
0x8e2188c8101423d169337a089942dd2d42569ed375c5a001fc76638940108f5e8bd4005b14a4c108,
0x94654ab2a21149d7cd6cbd45a78669050098f6f70420e4cc89362e7b76d00940b9aecd0f22600234,
0x8ca7b8632500256ab0520263dbd40089b26c9d019ba9641df679187a170bbce09836c4515c16de4e,
0x1432e705b794654ac2ac275f31685a00136495614172e002f56dd3670325a04527cea4cb4008f418,
0x3be6b3bc0016987c54f25cd3c6990c2d5404f6dd3385a0032d9a5e18d34887a188c9388e02a93e57,
0x988d62d5a716800d221e4e32f001fc766349421e862327a23d8e342a7aa40c4327c5f4999814b414,
0x2d711c3f0d824ef569a7358ef0030b824ef16a8c7215a72a507a23dcbe3478669052900aa57d265f,
0x5e7274066e5b05ac731dc7b1579e3d4f1c03bd8ec890ca39407c231375eacb05a0028c6ea5f989c8,
0x83f2c000f3c77153c8f44f1736d9cc7962d3be0d83e585d60c28aac9600093ecf0a252274ef00326
]

private def ch_3_1 : List Nat := [
0xa87b93e576b60d6f2034e12582ca2ab3300031579e3d4f053375b6a7aac3bc316dd9c9c5f18ae37,
0x26978638d0a9e0c43299b360032d121a62d6ea83d7571e028df320028c7232f8d1e19a414cb690,
0x495b67cecfa900fcc8007364072d48cc0f6c55e73ca3d4f1b63be0dcdb2d698b5b748accaea88b30,
0x511cb90a0bcd24e79d413d9c86f3104db30000d072e4279cf6a31c85072f8364f9582a2f5b79ed36,
0x87a188c9cd3b6401663dcda6b053370020679a4272d3b599c8790f6c41366ddbc93b3200330cc948,
0x6de0b4d9386da0d3bf3a0024e9465495aacbd7406f34997c9d289ad9ad364940b382cdce0008d236,
0xd1a99b767a6b5f3a448a4b1d4ba89388a0f9ad754d08e71e0289622001b782d61cf400a31c8cbf38,
0x8893e7228c3d88b4f168700dcb6da62b622001cd9a414ce8f622f2c4f1b63be0d1233dbd5a62acb5,
0xcc00097edb0d72c0025aa7b462b66203dad0a4e3b36ea001f996a5c70f30cdde1819e6cca3d909cb,
0x28925cf65195045cc1ce96ec384eaea6c1ea202f983600d6e0a44c95192931c8b002e1b743e096cd,
0x6eb49939366deea000f622d3c5a1b6371a62ae997c9a97c22f8c5eaba83a2332cac8ad03eadb3e0d,
0x28933cc8003d60679a3d909cb4f9c822eea98b2c968ba5a1e462df08be31a782a93dea2893322c00,
0x6c1dabb470024f95a9d6dc65497450025a2eb3262f1579cf29096872f3a001f08be31a782a93dea,
0x9a7308c814a4218d300093ecf0a2521180d982e10d74b0020e1225b9a5ced2800116520a05495e78,
0xf33d1b45cd75324a327d46d4800615882316c32564a4b5000125cbb486b45686632b34e3d3400,
0x8475800352d40d3d4d8c1851a806f88475300053469af46800d4c8c469afd4c005b201324c751b53,
0x73253d7c00d68dd35940b61eed6c00d40d360461d635a374d6502d87bb50002d56be08d6800806f8,
0x111a9aedf084e87aba9b07a880be60d8035b8353d435f7f26e5b1735a514d300034d811875b5b1ee,
0x35034d811875a374d6502d879753001fc9b9735a514d4000d31ce96f4d871add22181ca2e8ca10,
0x6d00034d811854a731e5967530010134d8118758b6000d4d0134d811875a230dd35ad881e086d1b4,
0xa44c922c0018758b600031cc9518c9001856208b22c004685334d8834c00c9b276d2d8d4d799ba91,
0x3d5a97c22f8c7307a9ce496c396e1c0a2136b6aea6f4807a880be60d8035b81b4d48d322e01b618c,
0x69852372ac4b33d788489a4c9002364f968785c83734b69a0dd28abcf64e94654a66ac115f203f4c,
0x4e161720a2120eccb0d3371a66b6b21c948324004b168789cd9a4d30013c599b622dcd3bedd834b5,
0x83541722e5d1d4482e4eab1bc289256d0006134fc55e73ca3d9083a72cc96e6529502893db782e0d,
0xf833b3747a0ca0a86ac035b7bb925838a00032a72e40909cd79e3662de67c22f8c44405e107ab45,
0x4b1b618aa1734174f8a07204db6ecd0f8a000269999e10ba38a84008d93ea21e17202e9a6db99c17,
0xab1bc9a4a205125ce203280008f64379d8b7c22f8c444062107ab45281e61663428000522877b53c,
0x949b76faea4db2c6d9c8b3d3e4ec9dcc000d7120ac8002832c7213ecbd3b4e1cd9023482e4e959e1,
0x7ab4557c008a244905e1819cd9a44793e560a2526ddb94d9b6b3cef2715f270008260d93e5632428,
0x187698f2d480081b626ada9698787cd25d30008f67b79b4b001f9cc0c98f5e77998b9edf08c444,
0x8d028949b76e5366dacf0366057e5a0aa2f7c34b03cd5a91f2d31482dcef4f9c8d4b11c430f62c9c,
0xb71c325814ad6697353e7215fa17157edce34f4c003108013cc555f0030bc309c8261eb6a0d93e56,
0x32cd81c82453e9e9e0219ad68cfe3f80079dc98f72cd4c0096a5c0a8208be90a75f0104265f180,
0xa1c447a9eda753c4b0656ea5f98862ae1d1d4f1dc7d01c85956058c2616c3fa3dc9669734179e34c,
0x9ea779ac2e0b1edb413c6eb53c771f40721655816308e260fe4c0fe00148d31f95e17c6f9f08be31,
0x8015fc55c94f353001f95e17c6f9f08be31111eaa8e9d1941eae1254ceae758be6b4ee9e1cd9a414,
0x8f6423fa5a9702a083628be9d7c17c601c325ab5d4e8569b153713c5a1c0724d5981cdb8438d3000,
0x96a5cc54202f1c34f29d699c035660a04390e1f3b42e7ac0360e4008261eb6a0d93e347874c79a06,
0xe5be2f2773fa5a0a8202f62f7c17cd4eb53f8007e4fe5f09a7b5663f8007bde98c4bc00178a15f9,
0xc9cfebf62891241784bc7357f9a45727000d322891241929e179a068f642736690505711e4f0a252,
0x2e92c7b405b7b10655811f0139a0241c655528731c4000741bab8130000504ecd014002731ac9b1c,
0xa51ed77a6f9bc00878e98a26b785e9681ba5734995e941e523a02de0025aa782a95c08d25bc98936,
0xb68000eadeb7800798598d34c002de8d1e95fe789be626806204e5783533a7465b78006e95c4f233,
0x4071fc868e7c22f8c417061ea1c5f9111956058c2634cb7a4bbf61eb6a0d93e789be62a746219533,
0xd68008bf4e05c1d9e35a001f962df08be31d30447ab458362892c3a682de0031ac9b1ca1727c75be,
0x234d0f5a0c67809c1795632d024e95db72f536494d5c41c07ce036b5c8ac06910299b9e097d6fe,
0xa9f5f002529549e5106d23eefd7c000a0202f47794a554cd427cf10702b0722ef23c955129d278bd,
0x878e98a0bd93e576f136c41c0723618ca6b05f610035f7c83d94a55bbc9e1b544d8400ac35f10c22,
0x949b74d8d56da60b3c0dd84006faea97e62ce8bad6b5a0022a8da2a00361d6a4b9ee0d93c2ad6800,
0xa042810df3a9c228ca6b05f65001b7706a5a9400355c0982810e00e7cee7b42b00db640024f95828,
0xd68008364bd0c52a7aa50c5369e364948178c82810c3d08aa7d9800878e992c52d86a54d9c0d9252,
0x9c72e3c90242735e7b6b0b8a9e6d69f9611bebaade2700096a5cd698461dc3d976693f610aa7b,
0x909cb91209324a0001b491209326ea97e62280a0001cb90242735e750584722ea98b2c92e096d1b4,
0x82e4e946696f340051259acf16b5fb7831dc7eb740721655816308e262016d000c2f0c281be611e7,
0xabe236fdc251a2300233a51d488e4c88c008d1e16d0189a5cd05e78adc008f6423732c7213e4e1cd,
0x6319140e3300209adf2f7232cb6e3d90f2579ea1c771f73501c862aa21957842e6058c99c980cd6c,
0x5fe338cc009114884314a1ded4f12c6ea5f9886288f0d5ed7f8cf0fc471288c00c771f4072165581,
0x909cd05de78a941c771f7a5c840721b95956058c2626f98b2c92e33d1d44d220b93a7804e230017b,
0x6e93c791edc771fa1901c85955718163270930002831ac9b1c5f178c9df08be316f8447aa2372e40,
0xbb66f00234785e9819f8931cd9a6dd052777b53c5992c6ea5f2d72c0d5c8bbe096d1b4001417232c,
0x84e940021086348cbe4c721cd3b72cb866b6eb4995c350513c4d82a9a5e4ab5e1064a9b52ae1fa13,
0x8a241785cd3b669b7414a525fcb0357213bbbcb5adc006eb4995d3c4d82a791edab66806462abaec,
0x2ae108c2ad08347001f08be3125e444ba1088f44b68007e0978d097001775ed933e193001b425e6f,
0x8ca100aa33ab70f2af117f8008d17f785e98ba307f93508197c96ad390699a75d7368f7f80061b44,
0x2a9cd72e408d800b6945525bc95ded0a2557f9f825e328d2288621b491fe002445212ed1dfe8622e,
0x1e1527a8698b9fe001cb901cd8a93278623525ed991e9c5233c3f11c4ada001f825e328d2288da18,
0x814289496d116360023eca91d8d800c35937fa36b6a3e61b2ad10f8491326c6570a35e956ad86d97,
0x39564a4ada0022e4d69a23a7bc9680261bf71970b68008d9cb901cd8a9414c9c888ee5515496f257,
0x8ba327a82a262ad5b16443d7055cac88c0059292590008d1e1b69e9a1e7705269736860c67b2616c,
0x8da445212e8252088d45525bc93a577b60b0a25295538115c8b969679101c7f216558163079b6a18,
0x9dded525f08be316d1ea6d0008622e8ca101663d9083a9326f734ed0c66b05269999e10ca3816400,
0x164003b42a2626b9a2ad1aa7055dc69bc007c22f8c5eaade4c002342f1e179a3d9083a931cd9a414,
0x524c51549a59bc95ded791010a2554d71f7ab2165581630799be2f0c668398764e27150dc86ef2c,
0x50e499acc19533549e06d0004805972e40909cd79a2a164006d0598a241785e68f6427343ab7669,
0x95ded791010a2554d71f399eac85956058c6d09843dbf2da709c570001705294643d0f0022f0c668,
0x7931dc7d01c85956058c262746fd4a519bd95c2894a553961da52f8cb0457213b5c00051549a59bc,
0x656ec6058c858989d1bf519c2aaa134d9ba3565f93000cc62879a3d0eadd5c1f081a2f8c4ed7a94c,
0xc75d1dacc9c5d3719a3164006fcb69c2719c0007c2068be31111ea53152790f1c771f6b501c84dc,
0x8d1e68f43ab764c51549a59bc93a577b5e44060b0a2554d71f929eac85956058c9c10f230988bdb4,
0x9c10f231fa2622f8c8317be7705266080650caad8e46a719545c0007fa23164aa491327364072d70,
0x8ca287bde68f6840e8317aadd99a70080650c90fab48c7e86a8e554719a30023479a3d0e935b75ea,
0x8768dbe08e115344ece872294cb0e500145526966f2577b5e44071fc85956058c1e570878f015e2f,
0xd30f08f5ea64e340ea06b754c7931dc7d01c85956058c9c098529469d1bd70a57abc281e652954e5,
0xab546d25bc989bf2d92504e89194f0000aa395cb90242735e68a8e50012b7364068df08be3111097,
0x9924b78a0b856333c0007c1e78be31c771f111ea4072165581630981986a23aa7abc280a87995490,
0x84a3065dea555f08beae1ecf106525ab5bc3940072e40909cd9f4f0515496f10d939ed555ea8c135,
0x7b4f0902e5735c84f8f00029679101c7f216558163079b68f0000e54b9273c23e6191dd121e3e215,
0xa02731a820ab5a30004405e9d9a01e0c4beab993002445221ebf7348260d4824f2702894a5552445,
0xe9a06e9a368c00c3633c3db40009e116e57215d64e2f8c8319a35db31cec771f407215719560479,
0x73862989adc75ba391019ad5cd05816307923a80390008be7b0c678d76cc6b5d370800878573a64b,
0x1cb8f240909cd8aa057856d990b77a9e9c45b42689e68dc21102a06017a76a3ab678196b84cdd3,
0x825c8a1b2c251ba2500090242735e68a8f0000f068c9c515496f2577b42894a55390e40023eca9a3,
0x95ded0a2553c1cba59e44071fc85956058c1e49473570878578a269784940022a9053e798bc8f6fd,
0x44ce5001b76f24e39000ac8aa25000c6b26c717c5e3276f859394e42523e482fd1640027145525bc,
0xc3cf259b112d4e5001f08be311134c25e3d7a83acb0d50d745495c83c60e4ecb5c46efc3f2fbb1ad,
0x395cb8da40909cd79ede480009112e834a039400250f072ce58a93e79a3d7232c25000734e562f15,
0x988e4515366d8943975cac91d250004818b79e3d90b2c72dc8520e54f8ef394007c22f8c4447ab45,
0x5c60e47400515497556d6de5479240115cdb9541720e5001e78f64272e444bb30280a0001bebaa5f,
0x1015e5fc9b176769fd941c600120604611a16e52ac277995000733f07c5b92000141722e529308,
0x7f8000d43cb3acd031950004405ea7cfcc14e6bb6d9cec220a71995022cd1ac3ebf83e0029f65595,
0xc213f829b67269ab973f05595bf86bb340fa7dfe6057d1ccfc5b9fa2bad70f80018468b096e529de,
0x5b94645e15000686308c7ea356bdc5848001ccfc5b8682b98c4dc8e6f66d71800c9b270facb739c6,
0x6a212615a53d1c6001886a0f46a000138862112d84800c831e71a12855bf1866d631f42123571800,
0x99dd26b46d3ac3ec6dc6b2e5b1120eaec3e001cec213f829b67269ab973f05595bf86bb340fa7dc6,
0x770af0682b69a670b850aa93923db6655c6001ea8ba308c53547c22389ec7b714c4cafb71f547447,
0xa9cd40f667b8832140154e6686d81a656aa23ddc0004405e689adec089a9a9df5cfdf2b7360b9e60,
0x11ce971a32088e2770af1b6dcb2df5739a9c21ec83a684e415726e577000691a67d495b7360b9e60,
0xd8260290a95c5a6140d499d1d00031771414c91d723437d6e5a22dcd8260058322be67698d477000,
0x8fcdd88c006a04e8488c615a53d212002151990a6948e7d1ac98e118480050532475c87c9f5b96a7,
0x6d9d1b340fa7e12c8120c79af34615199ac42920000ae88c8c7e9af8d5c56bc00630614ddbd832ff,
0x6017474eb3a5c69ac13088e2a9f3f0be60d80357d6fe6a5a4723431706d1aee5af0a4c220e82939,
0xac002bc5cb71f57430883a0a4e6bb74464982670bc3004268aaa9f0fc3608ece0c0007722f8c444,
0x142a74e43d6dae205668654240c00011017a9f3f0c1a47d6dcd82e79802f0ae6899c24141954e5b6,
0xb94159a1952b88c7e9af1cc914f491001ac8d5c56bc00854661cd0a6b195002dcd82e7980d499c3b,
0x4ca7d2fc47088e26adad7b02b8bc310c1f5691d0c220e82939a6464cfe67180100ee9faee3a7258c,
0x8b5d7244006bd856208c6bc003ccf429d746bc00c8091c7891000e23b0558c939b9444726bb65400,
0xc4307d5a47430883a0a4e6991933f99c600eebb74c916be151990a5d9a53cdf4239886b0868456a,
0xc220aa673f1810a230a76b95023920000665b9764290a0031b481ab6b7437b1329f4bf11c220ae2f,
0xbe60d81f56a5a4d0dec1706d4282baf26c428006adadd0dec4ca7d2fc470882b8bc310c1f5691d0,
0x182668fb21c005e989234872153121400405797f1207722f8c44406017474eb3a5c69ac22a9f3f,
0x1aee52930883a0a4e5b6b340fa7cae1f181b48613e5e87ad37ca1506f4dd9d48521cfd1f4745bc74,
0xcfe6718010a7dfe2b9815f4737ead70ac00770eb3a62f7184405ea7cfc2f983600d5f5bf9a9691c8,
0x882b198d1604738694a519bd43a4d0ac001d1ab6b5ec0ae2f0c4307d5a47430883a0a4e6996d864,
0x902420e9cd6803e65491c9b274282bd0da96adf27722f1101805ea7474223a66b060004ca7d2fc47,
0x7e1a40c0008a92b905687860dcf74a0ac00282f3395b994a540a2576dd2858de282e289124b72e3c,
0x356608e00e0f80094a540a24f95db70adcdb74309a5e24a14c78628824c90c00011c48cf5618a0b1,
0xd31e68ca348a331860180003a0c1b95253c599e76d83e4ae4122c9a0c000734efb749e2d5a4699f8,
0x9502893db782e0d49161cd8480f8008d228cdf310c0001670bc3094d3d84c3cf2060f072de40c23d,
0x24a529540e23e8bac0342140009c2595474001a46a5ef1822fab82a95c5c170007c1ea8c46600252,
0x3b4850003d08aa70f400170cdb74b56985235660a79ef2168d6ace0b34279480ea2c3402aa417000,
0x149a622c00531e29a4142143d949b95253c598666d89d3bc474905c170000a0430f43d00232a366b,
0x9c42b7427001b94f1666d89d2688b691a92d6627c3328bcdc08c7ab35ad3b88d000cd31adda90b9,
0x1080005058a3f3d9387423400bcd490ae546e45c001cd171e12f26905027949b923549108000f66b,
0x6b68fa40ee170003c03072de41092b9053e5a0f57845c270dc69b462b6626b48d9a4569e0310774e,
0x14d6c1fc866a9853cc9400326c9c8d40579d426ea44910004c6045d5935b2b91cb5a087b97323400,
0x3b9a9b742bd29f00e040982ac58687aac0f84c1ac0ef12471b253201331e469646f45d9d02b001a8,
0x871ad8622e8c9e90a9a9b0c66244000fa696e4144f027955b617218d222e8ca6b7a42a0a64f95e62,
0xac00c55e7272425a0dc698aba64c60adce11a5b2442810e4faef4a0ac0094a556e53c6dacfd2b4d,
0x505c8b94a45c60e96f0174c91002786ac311569eb940f01491002445212e4fa09785c80adcf8eee5,
0x9024279ef3395b994a540a03d95e2e8c9b705d634a26b7a891d0d329f42b001a97d6dc2bda6244e9,
0xc0c1abc491c9b27235017f26e5cdfd76a5024400c6c94c804cc791a591bd17674244008a82b72e3c,
0x246906b423b34eecc9a97a631994310ac00863488ba329ad617a42a101a9a6df0cc86684e873bac3,
0x911484b9e7272090f89dcd9b90513c09e556dacf1233d93af5ab1a6d08ab2d66278699b74c60e260,
0x6f45d9c58c6b122244001684c604681756410800a41ad08c93b343e0034f610420adcd901cb791cf,
0x253201331e469646f45d9d0a0001a896222614940003110b1b245a89622261442003201331e46964,
0x981b64b2cf1233d4964eab1c1d0a9b0fa18d222e8ca6b7a4ee281f01083e002872805a234a00031b,
0x6f45d9d08d002862371b24442001cd903360532d09e52955a661c9d2acb598b1579e99b753c7cc38,
0x1646f60c9248d00336b8414120389826bcf4403baaca6c0f234317c04210800a1c8dc6d1ac7964,
0x3c4a2a7aac0c5f0a1abd245645b1bd23581b61ee7322510800c6c8dc788d000ae1a1ac4511550c91,
0x5f46e4106c239604e94e6fe209b5e57300423400863481ca2e8ca52955e90aa4f95c451304273ac3,
0x7c03d956787a630d5032082a099ec30d0a2ab2a5b1b3b2371bc798c6726d238c77d084b544200181,
0x4da817003e0031579e425a13c371b6701a6b6caba65f3109ad170149a5ce11856b3ecd38e2f8c831,
0x6474b22e40c41aa1842001aba3de91d135b901a108002703e8a93e341e1723201098714aa4a95f3,
0xb76d00940b9aecd0f03e0013e721c4b96e7702f483a1c84df7509d6362d00ce67050428622e9ade9,
0x3956b33d45755877d9f36ddc1a964e94654a6c0f04342115e1109cd9033605009bde0e4cc89362e7,
0x604840031fc74460026905007bde0e4cc89362e7b76d00940b9aecd0f025002445212e824cb0faf3,
0xa5569374a50010f6fc911748d4a4a584649280006057d1b8c74a4910005d4a5eb8462b234001a07c,
0x1f2d260607175624ddbf295e5447285d0ce3217a6259d400c9000871f46f4a9473217e658fb32000,
0x863488b8c9324003471bc75883d8d100326c9d015e5fc9b9a7a4569374d10032011b1bc9b27280ae,
0xc6cc98be320c618a1a7a7b4ea6ac42000233267a3a9ab7b535280ae1f2d2606077fdae5d0dd32400,
0x7064e9465403c1028587a6c257353e905c826c4201e670d2600cedbb9cad2257183a5d74cd1c8046,
0x4fa4172209325a661cadc56db4f1c03ec0014aa4a95f34da81700c9002f3524cf5167f791f67cdb7,
0x924fd000fd2445d519296fcc77ae11236c98a5d723400604911b946244001a11e6057d6cd043f400,
0x14c00a448628c00c808dc6f1e428ae478a35788d002013f58ca44c7239f4b56597510a00358845bf,
0xb34e38bc317c26523453c9b27405797f26ea45735690c14c00c6c946a2fc14ca36171e3cf226ab23,
0x599b6700452689d3bcc922c48698b52ae62b76992b4387cd384b1256ddc1a964ea6c6d6b67a39e6b,
0xb40270c81499853000bc78442270fb736690502794a5514d87d8452326a58253692b6410800c553c,
0xd260976f7759d1116f64edc822c00d84523269ea94314d9c035660a04387cc4ab9eb0a2836d9252,
0x2187f4ddaa45c9400326c9d017f26e5cd5a535062340061c53bcccf5167f7cdb79501028552a2e0e,
0x27c00235a82508a1fd30529164609f5d48a000a36164622a71228003ccf46cca3000dd359435009f,
0x1e4dd0031bc78a3374942b91e8fd5e83c94002829249f45a1a6b0dd001bf6edb84dca30028292611,
0x9a303bf08ac80943746c604e32e11c54c210014a1fdeeb54e30006c1e4fc5786c000ae1a11e57981,
0x989c105047122dd2b42721652955240e0cd10260276cd08c213822fa65ad7bc3182b311b64e95e65,
0x908f079ef33943e0003e0dcf00c1e61092b7348b791494f166530536d9c0199f3789a63beb09a4b5,
0xda52736d00f4505c49c9f436002f333d455b5d57cdb79515532dcb11640b95cd7214110800c39cb,
0xf9870d8373c1cb0840010b6137052a9536700d5982810e1f3b9eb00d84f32c36001cb8f24090b64,
0xd80072cf28f240909877362a815494f361373649492c0f6034ca7d0d8000dcf072c2b0002b70c21,
0x9760d6dea59534204045786f70266999dcd0d2604f9d1722f41b000d3d843c852001c30ac3613ccb,
0x6fd35175292b0c7b248a916497308a0021a85cde4ea047b8d25c88a002445212e88609326f333d45,
0xa4c8a000681762f8c537b587c6fdeb81ca5af9df73151ca0ce3217a6259d4008b0010f280918ba30,
0x9740774dd676e67ba034980ad0ccd1b9f2011b1bc9b27228ae22d815f47c1ba2f4ded60c5bf33a07,
0xa6c8a4ae8b7343498033b9c894ce0ebde5d115d14eef67206c000bc784257353e905c826e21826f7,
0x845270c361b03713ccb084003c9871b0f00c1e681a7fbcd4933d4503c10285f67cdb77064e94654,
0x8e218d232f8ba321432e8402a212574cdc1aae87226a1b741b228005265d74c6c0003713ccb0d800,
0x20800956ca0f4a0002329ee18250008be9e05c08289256de54116f46d9c0b36db08c8b0026978634,
0xab20b590a02446e1bca5ca1e5732531f40021c7d1bd2a51d654246f0017a6259d400a500297a6082,
0x22c08014c7002b0a91c12892521c001f5b7706a59469b28891d645d519292b07d00136495db288f1,
0x9503d1522e6de104da786d9c007e62b7c237dacd4b04d07c004fb2f736349a5e1320002288405e9e,
0x7047d0008707c7d341cd16b1b960f66207d0032011b1bc9b2731c7d5b07d00240b95cd05c8b11652,
0x8d0237866905c08b348b0003079887002445212e88609c946c270940aa4f95cc87207d415f34dab0,
0x31eac8e16c82de1592670d260744a01b8911bca5ca1e57325307c00ac2a4704a24db2e6d9c0d22db,
0x8c581872138405b175abafb481bca5ca1cc29d2d07c002445d519292b091001364960e288503c41f,
0x7cd07364016b1b960f66201f0032011b1bc9b2707db7706a594654a6ca211759b9491228841f0c7,
0x9529b116e573d871b1d383a13d646fc8046c6c9121231b201907c00342267346f001e761c7d22df3,
0xc94c8735c88aae58ec1f001c30d887911484ba09253253202a93e577220d07d4933d457cdb770651,
0x8c4d000425260510800d3d841488779c3e92db9951b782d630f80007f4f6108779e445212e73e40,
0x2447c2b9811745b4e937af9bf1f5d929e98228009f0da1f4000d033980520013c4b1b67004db36db,
0x8601b20662af45222882c6f1d620f613400c9b27405797f1b2809c7412d160482ca4820032011b1b,
0x5e4f95d417208b7cc4d7da0574edcb7dc04d9b7706a59469b020a20901ad65339ae649a3560643d,
0x8400c2f0c0863d90c1f0f9c30d82b72e4092dcd8a84279d871353249f3407c00c9609251e12702a,
0x505c8b96df116521483d054548ba678401936678ad1332043e0024fafc280aa1fb302b0012e49d56,
0x2090f9a62ac88ac5ad739333a842b95c87255d10800116520f4159ac420006c74ec0ac42b83409,
0x1148293ee52cdc850488000280f63205c4db0d337384d0009e11541b95c8208000f4729adad3a84d,
0x2206c74cd70ac8294ac10f6320201002417b426701433b7c050024f0ac289489a0ac00698ab13652,
0x8a93e7ede17203eb95a6116522ac4d0200072e3c90242735e78a8cf525457ede17cdf65b6dc10a4b,
0x1ae2e8ca6b0aa573b9807c051a780b0f800735ce8aab17ecab6982b000cf525f3791f68f240909cd,
0x6005c000423ba6bb340ba78840c50a9945c001806b5f08c748a785102c420022a4f8d0171e186348,
0xc831e1727a8626b3b980109f07869ed083e00232a4218228000a82395c5c78634d0a18a7a6b7c0ee,
0xaf360502794a551148a0aa570f9fb76234860f7ae43e001a62ae99ac5c9b6ee108c389803e2745a,
0xac2a4707427ed6834dcd0505809c8a949610aa4fd23649e8050003e7cea4a67422adfb6983e0012c,
0x22033de34020005a18d734b5b7408000210164452209021e7c54fe8f6424f1c00fa81370667cd80,
0x33d49514c67923c9017b1b1cd8422e8a83d862557ed9787008001e7c563d4f0d5372604b03819980,
0x7c197648683e601661942383e000cf524c6791f68f2405dedc7362a4f9e1722e5b7c1c1482100008,
0x2a6701c5a450ae4554310800804fd168006019025a108c2a708042000c65ee108ba308c61808257,
0x5b2011b8c04193a0f800494427c22f8c69e0a8f108e4f95ea765ca00404394a1b130516059902e60,
0x4f8d05a1e17232073adbc783eac299704421998064990840f98ba308c5356c03d86255082571a198,
0x8422e8c6180c634995e10f800705253c5978626b1d040b744c00066789908423199431108007362a,
0x85e7c563d9093c7003e7ee34d08f7a79807c005001a62ac3ecd81409c8a9542a95c42132b03197b,
0x3e4678bdb06507a411980f800021fb2f18d6417f7c22f1e82100228cdc080000517a445212ebf408,
0xa78311a2651683e000214adcd0f9fb44e344b0f7199800840063566530b519adda39806499033733,
0xe400357649824f0e020b86b57243e003319e83e69b6493e560e60b49039000b5d8add4904b82e4e,
0x532009c8594a55c78e0274450e64a0f9a62d662b74381004ba78311a2659a09f6fdbb4dce3be21d,
0x8be9e08c0bb340b000311a26527dbf6ed3738ef8874420012b531cd199f378a8e60192ac269ccc58,
0x7cd384b00b1e8e68bdf00c68e601929a33310b20c780b001ad9dc9302df0a3992ccc42c831e02c00,
0xcbe7a0f8009064a736690502794a55274452680ba04666003e16042001a62d4ab98adda64ad0e260,
0x502794a551143e698abd1a996b67a7cc584b12539e8f2740b02c00a04d5980660e180b84587203e,
0x53c1cb791494f1e78f5c0084307ed660e49c2f1e110a0902dcd4f968720dcb6da62b40500269,
0x199f36007b8c83d1a652a660926a3e8a1cb7ed6602c0007f1ac9b1c5e285c9dc3015210dc4f32c05,
0x7ddd76d3b4f8cd2d583bf09c82d3802c00689ad271c85072f736408a0147866907c0079f1590a48,
0x8f68721c1f0000b800667c22f9202a1ee577d9ed6f34997e624d8130a5c0c4268b9ee309251281d1,
0x7b446c7668407210841472c3773669786288401f02c008aa867a4370024090871084009001472f36,
0xa64901a9260e400842188d277784149a41f0000b5f2b2199f08be312702a95f49988ba04c294b315,
0x8f6690c4149a27715ce61086827d0f6fc42001815f4790f88e48eb05889010800499343a03e002b0,
0x7a6187234b0c4379e1ed5f180c42001e05650842002407929611901c868e7b41f8a244905e17a487,
0x6057d1e43e0e48e0e40013078b31c97395d13c004cebf7384c001ea5f0cf7cc4b000427362a9053e,
0x7a6055b5c22684520a18b964b72031504e913c46c7501c868e7b668d74393e8685d99955d230e400,
0x2d49515bc95c280a82094a558be328c04b0e63eaca10860cf62a347c80b0004272e3c900f07362a,
0x4043021e3dc85ef0c68e999ed052689dc573992413c008a92b815cb554f00f8008f8aa82d270e400,
0x1f6c41c0722e74eefc3345100149515bc93a570a02a082558be3012c390f9cd901e472e961192e,
0xa794c0a87b93e577b4a16f34997e6254936354ba04c296b6680526685851bb038bbb0a152521145c,
0x8c9c8ac0310f652235c199445c8468c789f16a576fc2051af8b1e1419c0011b1d40721a39f019a2f,
0xc868e7c22f0a87b95dad6f34997d363545c003154f166530667897ca39806495fd4e697cc7b1622f,
0x171cd4adcb909e711b1d40721a39f019a2f05c2117000901cb4b92b0c0878f60619c46c745c40731,
0x2ab0e4b92711b1d40721a3b5e3e2576f3496c662514ba1994f13c0002c4f1723ed8c3995a0d02c00,
0x8d23887867001cb902423c1cd79d274c846c767d4043d95721a3b5e7c06695e2fd00211700061b44,
0x5266858528a05181aec0e0cdc2852000678199787924a2e1b954924edc8c42dbbb05232ab014800,
0x46c7501c868e7c0668be9e0a87bd324f95e3d6f34997e6204136494ba2e47404cd54b1777b668,
0x87a1b4904b001e67be3d5fc319981415e68490e6170001712e4acf073452c570f4f3116ea622e452,
0x7c8cf1480013c52525456f2570a02a082558be3012c3e7364072e967912e4071fc868e7b45c8d228
]

private def ch_3_2 : List Nat := [
0x641f2c50cf6d311c4852000527362a905e98617f148009029679101c7f21a39ed07e28911ef5ee33,
0x9024279c46c7501c868e7c0668bc2105c2100149515bc95c2a0822f8ca30149cb901cd8a9e98157b,
0x1c4008a9417205cc55fb4f1686ea622e85c00046c7501c868e7c22f8c42a95de96f2334db1017000,
0x7c0668be310aa57d26622e8130a52c7b668052697862802210a1c0800315c3d3cc45ba988b92d548,
0x12c088fb44c3a108c23111b1d08257405bcc8545a39f0020001489c085cb171cd1c446c7501c868e,
0x8c69a0f618957547cf404b28f7d824b8c0b0018a409a1084009c8b52e54402c00c6b26c732702f0d,
0x3232f82c148d2ac288098f533ce2030a4004fb3a72310084008f98668f5c825c002c213d6108ba30,
0x701c84ed382d4ef0a62891051bbde12f206921f29a6b00502794a552688fa65ab1ec698c82700209,
0x8144b000bd93e57d7c29002feb9df509c0002c9c09dcb901cdce941c41c802c00085cd1c64062f10,
0x12f10701f372027ac02910052170318bc1395c2a0a4009e2687b05c0003fb8c2409a57148004b14f,
0x5143e391bc7a97c601c17cc69a982900040968290a4007e41810000970080f655ba8e4989362eb3a,
0x601adb31ea15dce99f1d0d101a995c12d819cc7912c001a0fa16d5712c0049d32cd27d92cbf0a549,
0xa75e912e5c0204b000597d9c1b884bcbdc27a9f3602a61a44b0024b0ef6097e60b41ba35d5dc261c,
0x320ee9d1e000709ad05c449aea3a773cd0466001f3abe9a112327a869600520002a0822f8ca30,
0x75a00c75ed406647a466cbc5792f6064e5f8c9ba573098707a604791aa8012c003e85b665541e47a,
0x51605391bcc6a57c996dc73270a252954452089ab95c85044b96aad165f6706dc098b414933afc4c,
0x380aa2c4b001cb8f240908f07362a0a5e112c402725a97141021c8ba8e498adb4db3a7002900149,
0x2322147b0fe556b49222c000f6529549d23ecd6b4e0198000a02a94a558c84523dad86469bba99,
0x9507427445b34e04952c87df6bbae70e02100051bbe48335f3b9eb022c3d9489e4904b95c661d03d,
0x989362e9b608732734719018b02f107012e720b90c0878f53b818533bc3dcbe0d6b5241ee3282e4e,
0x12e0c3318a1e68f4319981415e68490e60e0008d34b7bc319de66050300004096a5c0230cba8e4,
0x8be328c0381081f16628911f6799e18f669d80310ea5f052dd6e95c9a03d27c6807c00606711d83d,
0x9a7604d43a97c147aadd6e95c9dc3d0c46218e2f6057d9bc3d002681d75d0f6f01e8b40f4000a820,
0x8ba32720193b74c8f710cb26bd82602a4149a5e119ed403878aba131faed108008a1e67e1e12f23d,
0x5f4792611043d9e4203d0023478669053259dd35840420003d82c428d1e12f2699dc140f4008632f,
0x1815f4795c04b0003d9114882e091145210a18cbe2e8c9c811310bd21c84eb9aa8654cc7a78181,
0x84ed0bdc2d01e6614c008bc3814c0082f314923412e0d79a3d4d5ea1469d1122f0e04b00065d0451,
0x8a1e68f7604d43a97e607aadd6e95c14c516057d9c07943c98231fa8be390c84b000531129daa80e,
0x18c008a24a799f88f5775ef604d43a97cf87bd9fb75baab4b50655bab9c884eed1b0530001fab44b,
0x18e3486e1e4904b001e67e23d5dd7bd81350ea5f3e1ef67edd6eaad2d41956eae72213bb6f6975d6,
0x149515e4391bcc6a4e95f26c7327a582894a5511901c868e7b44b96a5c0204b000597d9c112c53,
0x1117babcc531ae61080012c5318e348622e8ca1025d7b14c0096a5c02008000400865a9730b02021,
0xa2529544640721a39ed020597d9c11081fab43d4b84b07c0014d2e9114810afd86e188ba324e210,
0xc465147254cd815f462988792615ca02e90f4007364072c2152545790e46f31a93a57c9b1cc9e96,
0x1486a55d544d0658c2aa0dc448bcc312c006057d1e6da108008ba327aa100dc2a112b9a1eadabeaa,
0x2adf25dc3d0020982c45b95e4802f47b61c84c3d860423e9991e44bab42a0822f8c0940dc310f400,
0x8f5e4d8260801eda18310be2fab8440b4beb414203865a742100148a32610f483cb0940a844ab6af,
0x145815f59140c3d000214ae414f949515e1720e46f31a93a570202894a55165f6707100f4f03d5e6,
0x1a59707c007843d641e97b2640f4007b6647a9e95ed7f7caafa98442562f8c941861c892e8c0c688,
0x8a82172c2990242c2f1a3c0081644052545815f66f1c195d6db703d0f9274ca7d7cd4babea65dc95,
0x214b8aa08400087398d21e8622ec92106282100148d1cab2de0940b51ab58a082307a4210001f,
0x604052545391bcc6a4e95f26c73270a255085a32a83949f0d4361bc384f55597802ad7aa2e1a421,
0x803892278b32b125be07e3e6182196a5c0230bc32ea39262515362e9b6cc80b2a927d8f3402000,
0x48120000100803892278b32b1240896a5c014050000100803892278b32b124084874f0d80b00001,
0x5282100149515f6793609828561ef36de5435c0eb401f001cb8f240908f07352717a2a4cb349f64b,
0x9a02197afb0685faa4614f4294fd59759c869b2c2d51b59c36001c0726e10a4002e4ffc149f17dbf,
0x231994310e400a398064b3386458c831e0d9c14e4299782a0822f8c03808436002af1122f0c665,
0x80218bc380d80097aad0a4194fd39564e7705c8abea9b84440ee2f0d431b42680b02c000740d836,
0xe0000a252955b9c6b26c7285c9de47ed2f7cde29a414214397aa8e60192cce1916320c78360b02a,
0x31ac9b1ca168e60192c9dfb78b339a7200531e2161938a52c1407168688bc1311268a9c1a066ae,
0x535ca78e500f8000f9815f46e1ce475183e000611a14a519ee300b26f6370f800700359813f36c3d,
0x105c8046684eeef3adab465396dacd032d0746cb0fb1b11b1dc81883d81d00326c9c3e405fc9b95a,
0x9a53912038000b90e1b9b135294a54a704a6dc19076a71103b8be32a2def388479a6667883db9ae1,
0x104007a81d0e285601fb78a690504721524864b1979a60a5d64fc1d001b9b1254829b7bae5e78829,
0x9503da70b9388226dee6b86a772011112ef1043eb2dd64fdb6746cdb400c04400c6c46c77203d988,
0x3b0804a1f33528b3ad196adef8be3111019a9c110012f7cc1d8ba308c5350e43278a8561db90e252,
0x228929f879a3d0eadd07dc30da4f95c74045f6792e7d83009828561dc036db994a5450a9c6dcd9,
0xad4297593f0c8007d9e4b9f609828561dc0bce0d4920b951b903945b40d850a0ebdaf7720454ec1d,
0x93eb683410a2c360024e95e0b0a252955246e60da15fb78a690e4147aa7a21580864580b0b9081a6,
0x721c169b2cabcb51122f7be770685faa46159d3d46c36000b96983db85c84ed59115c91905a3fc68,
0x4400c6b26c7285c9dfb78a690e4147a885a398064b33864e216252c831e0da5ebec294fd594e5d6,
0xe839b75ea2e580634f77ee3407400047318d1e68f43ab741d5252f70df30c836bcdb99520d82d24,
0x2c5c1492af15c448be347bc360023d90de6d30a88be3419d2486e55389807aa309942e30a840c800,
0x86458979d80a42c56702722e1044008f43279a280c8000e839076dd7a98086458979d80a58d64139,
0x200b01418100124b92b3c1cd0470ba15e45252f70df378a69050850c83a0e41d0da577a82895580,
0x4e09e726b50c8000b21ccfac50a42c002188ca6b3b41d001905fcf7048000040200e2489e2ccac49,
0x8be32698318643d086e19a030720e615d38084008401282c1d8d27a7ec2c2e4206983db85c84ed59,
0x86550840079b4c8ca348a2180b0000e839b75eaa398064b3316320c78328a24a799fb0b0b90a820,
0x1d2019ace28643097afb0a41a4e6a970412000682ee2f4b67e1f1ee1fdbfb56d3034300024e95c28,
0x4e5d6721c169b2cabcb51122f0c66817c1aaa46159d3d46c1d00210074129ea77826f9a668316c21,
0x94828048001d26b38a199481d2e5a60f6e17213b1149a16a991a05b04c309a0130025ebec294fd59,
0xc6b26c7285c9de45252f70df378a690e4147aa8e60192ccc58c831e04a28929f87ecbc5ec1395c21,
0xb843d084007930f5252fb11e20e2090e4b98a1eac4df82f316c5c1d0024e95db70a252515b904c00,
0xab2387cc2578412001c36e6c494a54825b78a1287e1e180cbc9a439051ea9ace26ace14ef00721f6,
0x9ae8f8601d001cdb7412c2f0cbcc131d01d61c215254507df6705b79465492b60982098340d03aa2,
0x5252f5a1c37cca4b82990f4a96981f002dd9a6e10501d1d013a15e47ed494bc3d7cda6a64a905000,
0x7d9c16de54d82e79829bab2a27000d0389bb40d80b542a1a0e06aebb9074b34230f23203400791fb,
0xb4187bd0d883942048003c02c8f43a04a2a9053e3d5f8785c85ef2c8241407e8561ef304ec452545,
0x83424050b09e2d00c42f0b6ae050007a62ea691fcfed0180d7698140030bbce3b6de54824820381f,
0xa2529544520c1200014634ab42df20717b0d1e918135aa41a050008244594a540a0151524f82c1d,
0xb94a4508143a9807b6640de100c687068000748a05c140014570412c6b1ca15e47ee3cb72e505257,
0x70c55601976b5ed8244574e64be69cac419068000eb60cb260b9dc00481ac2ec4824120028579242,
0x8c6640885fd5d6c2101d002109e01c600ea4cdceac6b40641c001eda1ed9d575797af284eaa07000,
0xcc1d0031ac7285791fbb72e509a5709251954549d81a515c1abdf3076105fe091160b0701c0022e,
0x51587705b79446c35eafa6c24839f34cc89b9ee406c1d07e309a82e0480084037a202e07c0099ed0,
0x9a7250240f04025050007362a4f8d0785c804a3d90f2525014110170730bbcc138ee09836e5b11cf,
0xa8666a1c1caf428d641f5902116cc44980d001815f498084006f45d1b8b29e41f0001907ac307000,
0xb1145705b794654a6eaca89f3051e18d0678621b8ba321401090e104cf2574c6c2261c84edd1d01b,
0x100803892278b32b1240802c05060400440d9114841df604a401bde4a15871070bbcc138260d,
0x7000ac6b40641c0004520a4fb8a9d1302807a552206c74e16872bd05000bcec45156d6de5420812,
0x2109e01c078d72041d508d9070000adad22142a721f0bf04078006001c74dce22142a721f0bf04,
0x9520b5101a1501a001455b5c1abdf3052520a24f83541722dfb95c01501c9911f7b01d9e0d707814,
0x71287ce9aa65ea6028e64ab3cfb3316c1b1766297929498ae5613744814001c135eaf0741c00252,
0x6fc14001f6816dc04b1ac9b1ca1727051c3b9ae2700a45081a11544d233582e4e945a6091d33645c,
0x649635073316e0b939c8c82e5c78a44fd717021fb6ca96986499c0e981d1ace5e17529498ae1f537,
0x3c1cd17a2a7864bc94948244405c145252fb131ac99f380ef9c7285c9e9aa66afa8dea7060d6028e,
0x41c802667b972c290a94fda61901a0000100803892278b32b1240802c05060400440d72e3c90242,
0x699b511c11148293eafb94289544425a2f8ca1c0c6189e0564fdc997ab50801b0033482e56506ac,
0x8fc04915d401000c1f063fd294c10e5b8b82d93407400114abb95a67203d09c1c00209a6a997a980,
0x740001e6747c1003a607a9d16028e64a5eadb331a320c78044a5304396e6fc7da001e001eb84470,
0x47c9999ecf01c1d00055866558c84405eaf9ac3f05c0007a4fb3c99a6a997a8a96028e64b3316c1d,
0x4fd717007795c271b6557206b266e501815b341e0003db98277d5c8749d0b953f0181d05d807aa9a,
0x780007b3e702e609c17722e505c00601ad7aa30a691f8581e292e57214109c570d66099c0a07800,
0xcccffc831e011294c10e5b9bf2e280010002bc74be821002cd382329ac440feaf07c0009dc00d709,
0x290062653fb3dc001ee6011806b5ea8c06bb342195ead08004000559541f08657ab4208c1eaa3992,
0x1d01639fd76a5001c007f9815f4733f2475b807000042681ca640400144075a605c1e720a9b9699,
0xb8809721f599c1e748070013f5c5c011ee609e6772099192e5699ad054541ad44b34af03efbbeaba,
0x7f5da94019001c184ea805c008ba3206444a9c09001807aa2e8c23147c22306a711007738a4aeae5,
0x359bb8e41f001815f4733f16e7e88cb5db56ed069b41d001fe6057d1ccfc5b8ae7ead7070004058e,
0xb94a4058155c6679e0643acdf69acd1b40c03ecbb3819c831e0746107d4ab096e77804001f1312d7,
0x3063001c0001252952f9a702893e570242238aa7600071103b8bdea8c2160c41758d397002772099,
0xc7285c9c047dae6b8b60981c02918f5095d698a62a699264070280699ecf0380400252a7055601ea,
0x3d1282799dc805ae50280069b13c6714c5b17c6007001f6b72e6d82602bdc06998f01800c6b26,
0x88c07000612d8739e419001af331a85d84e3cd6a6148605c00c9b27071015e5fc9b176809da9400c,
0x1cafb72fb0281e6b5c8264e137c6db96cb290160553fbeacd7000f0331b05f2028f1e066152ba47,
0x130c04ec46e60a94a54a70286dc0958c2238aa71103b8bc3101d871280a99df605ae201000c3c06,
0x9e007001f3011495156d7d9c1d82af1103b8be32b403135da62ae9926a5210ce1b8a7805404001c3,
0xa20310240094a540a24f95db7a140774cd7b40d904133b04db01c00698af510722ac4db8a9c0542f,
0x36c9a5b40700187698095b4821164fb94b7721410240070ee2114a45115d52caf95ca9ab42a0822f,
0x35cb8f240908f07345e8a8140eb434a12f7da05b7360b9e5f981c001c0974cd7b40d903933bcebf,
0xd82e7981c063c0a00149515f635dc1d82d0abc3b024000040200e2489e2ccac490200b0141810011,
0xe2489e2ccac490200b0141810011035cb8f240908f07345e8a9e10503ad0c0780da001004001f6,
0x141810011035cb8f240908f07345e8a9e10503ad0c077ce030120904a850240abe41b0240000402,
0x7841401df380c048269904a85025a62ad6d511c382c1a01a4e004000040200e2489e2ccac490200b,
0x100803892278b32b1240802c05060400440d72e3c902423c1cd17a2a
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1170 86 0x40000000000036800000000017ff00000000017ffe00008008008000008200200000000040040040402a420440004c0004c0400400006200404040004c004182008801e040b000000000000000000000000000000000000004000000000001000044400400000100400404000084020020000000000000000000000000000000000000000880000810000008080008080088180008900088000000080008000808008888808000838900720c02782101f080004000104004004004000100000100880088000880a8880088802aaa08008002880080222aaa90600201218000000000008000a40400000000080a2800000000001000000011854694020000005015145c55a00000000aa0a280000000000020006085001202ac0001120000004006eeeeeaea60582196496eeeeeeece00961805bb9bab80000041043313331310088888964865924861b35d65d2fefffe111010000cf0cb0c70c908124320b2cb2c27f777777f7f70000000000000000000000000010000000000000001000000410001000000000401010000400000000000001008010010041049001041649e49790075609259b981bb1198b0131131b080aa8a068a2902900001baa9aaaaa8a130000003928808088a9b0a2826830e006083121007baeaeab2bb2aa822991800039b08081099080005fff7ff5ffff5f3fade227
      ((Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 123, 0) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x187621004c5336d0a62d60a900337ac46aac002c12c6d8ab7eeaa001785cdfbaa4005d98e836a8,
0x6d0a990d180ee0010eb00010046db410e0090c3babc006359044aae001e389da9ab400711ca41aac,
0x65a8d9aaaaaadea7b9f19b67262c46155e2ab2ae78da389c3382eafac1b82b5fcabc004e9061be06,
0x613a4ba1a1b1b694649022b2001df7886082aac0ce27ac4007f20594c268000c03662ac000a2d85,
0x36a0a3ec386f279acc0079506455b46819a6118d9a97c54eb27ac33828601c9dfac80068eb1338da,
0x944ce78ab432a143ec0e27a49028998c2b5002b3ad2149e4370e20bacc0072dc53eeb4001de78872,
0x850fa03a026dab7001a340da086814061e28d9c4ad8000ceb3828b5acc004310f6d9fb7fe0208c9b,
0x71dffac800abeb264d8a7b987ad59a6126a5f153acdebad9e379eb7788da4b9b671dffabc00ad1c4,
0x612b5001e379eb2430fa669846d1c47892e99e6a279b9926140300e800259443c82a3f182b3001b6,
0x8f034ae80040e303d00a926b90016dac90c4b98427a6a0ce0a8fc60ae000678b58296d0ceb29a90c,
0x3ab96d1a09261a2781498e26ae8330e2740d23c0a9be88eb30020a82c60784376ee7988d7c0aa74,
0x6d1a09261a2781498e26aea3c0d0359d2b30002a6fa23ae800aceb67aeb5ae1cd66a14431b6aca02,
0x2b11aaf0008b2410a42d8622d0b2bb00193629ee61eb354d7c9a984431b6aca025b5e37361403ab9,
0xafc00a5e95af2beaf5a481d8965d114f4edaf4005ec6b29e34af8004691d5e4d0689e9af400288b1,
0x19de98d1a66c94987d3d3ccf3002c05e4677a6bf6a9b75527e7b481b040042d2d3b6c0001e9525aa,
0xb04002d45c82a408b43c064bb94641036bd00043142006c800af4f32c4ac46ac03cc00afac146979,
0xb0a97630a2a55fe689b04dac20014d541953108142e7e239b793d496f6c20000d03a518603c0ca43,
0x2048542d1445e7e239926ea4f525bd3cc00a5e95506c35a081215146899281ec4001976c1feb0c00,
0xae1eb7c9a3062b605e1caf6c1802bb1a82610206180bb82a408b43c06a5191c0c968f3b0ac453550,
0x419156d1a0669846356d9aaacac9de7897c4b12e6ec9e6e649851b29c9873ce8baae8d3cc0054e78,
0x846b06e0f3a2a8ca367e4559a635643cc00aa99a431b62adfb9f800abcf3ace8b65a8daa8f3001e5,
0x455b87f20509a006d92c1261496eb4779e21c8da828fb25dbc54eaa00287aa68842a045d972aa20d,
0x2aa669156e1fc81426801b6424b252d4eab8497ca1496eb474de21ca0a3ec86744fd218005918d,
0x9940d994009ce740dea300163a4d610029c5256138d5700141542a35095155ce739c0025c7282aaa,
0x995adacc0042a045daa8836115918dab9f2449150cdcaa8e656b6af000601c9dfaac007a06c09600,
0x81a0309ab8001dd84214aa214002af5e20609a03721dd84176aa20d84564636ae7c9124543372aa3,
0xa26b351e8c52d61a3a91acc0021a89a328da3a90a44df586afabc0072eb83eeb4779bcaf4005e1c8,
0x81826802c16691572ac2a2547a30dfa36af001b6424b21254eb08005918d455caacc496d909b0400,
0x647d92ec400289a328da3a9037d5b72aac779066eec100157aae0aaf5dd842145daa8836af5e1fb,
0x63449835185da64b15526be0a0846077ec4001a56a5e1b1400652a84e910840b817de0645f26fe4a,
0x7c93a8405f781bf6ee2d0b42f92ec40018d1260d46176b1664549ab6be0a8e8217881fb1800b1164,
0x834b26ac0b462436bec900049b1a68b2000539e3295ab8eac7001e5419156d2c4472c659194aa191,
0xb30001c06545ecb001af52d52179a977e3e106ca00194645f24585f781bc489b46ed52b214e78ec7,
0x539e32c918b28b782acd0018d1260d4b17644210992c9196cb438d3958f059529312cd00149570e1,
0x80026b100042a04aa2ce001787ee066d826b1209b1000729b87f20509870802036da09036c294ecd,
0xbe3a92c19b1000729b82c9e3462ca2de0ab3400b12cdb100042919812ce5da0d2188600178b1206,
0xa8209a5ea1a88e7b32c483e5b8518e651bf4412a459917c98d17de0539bc489b46ed52b35e58b5ab,
0x6e178456ce6356d53ab21a92cb40008265baa110621917aacf000865e2a97ee06a529f521b609a96,
0xa20a54a4a6bca6462d20010ab39768358d5396dab2b27792c694a654a3a6aed10020fb3c267f206,
0x44210b26c9001e5419156d2d15e1fb819b609a00826c653ad27116daa110621917aad1001de789a5,
0xb128aa2148b42d1729b87f20509a006da09036c294ec95b58d83576441887a990401b4b22c4002a8,
0x66ac68414e739bfb4952711abb1e118ee3a298194624b6be0a0781d8b6c800287a2548a2ac1b0400,
0xa88e7b3070b21cab099a4426466d006d2c9636c6835e8196cb34d0eb180053acdb240079506455b4,
0x9a008240db099a44210621ee74d8b976d0000865e2a97ee06a529f521b609a0080e96a8209a5ea1,
0x8119ab2000b1a8aa2148b4115b22065e10a8119ab180009a008259a42a105e1d2b22c8001b87f205,
0xb2599b040079506455ab6d18d8ee3a538a6064a5846c85e1d26fe064624b6be0a0781d8b6d10010a,
0x786d1000330e274a05adb18008265b666c4002c1b12c683e147354873952b45b87f205099b68265b,
0x120a99c5ad54a81160358f2c40010935ed33f6331343b90c4d000a68e9ab0edde549a5b4c00181bc,
0x20f8518db10268197842919812ce5da1166e62096c682a0b2d501b4548a21b5a2a8c54e8d5f04d,
0x811768361166ec682a0b2d437406d35f2d4b46826b54b548dfb540052153a228ab5000a8e816b6d3,
0xb220d5e2065d8264420966ed6002d55e2a98194809a0966d1047176836c682828181dfb540042919,
0x134482a4589c63c6b435a0435002d1181078fdb903e56b4400aa1944aad5002d6456d5b12c40018d,
0xb3ad55e206824261340096c267f2065e10a466625da112d425b4548b52886e57ca2a8c3ed60a35b5,
0x95a824268827988a3263a368e12082a423c1dad50020482578818269c40083e14b1a0a82c350d400,
0x20a908f07620800099fc8184b5e10a4657683611b1a0a82cb509437b4d7cb5060b463fa140f6b484,
0x45c81600e18bad60016556481204007f20612d7808d192d46095ad18fe8827a85a2a8c98e8da3848,
0xb4d7cb50820a1df1801e07519472a9a529f62296a8297a86a239ecc1c2d61b4b62c6564e4f60d400,
0x39ecc1c065b2d0e34e56650f059529310350011513435b560080c0d125094a17683611b1a0a82c37,
0x10a842b813400b12710d58d8360f5d90a44178aa606a529f6214809a0080e96a826403697a86a2,
0x7761409a00a5aa063837126d35f144aad1c6229758ea1a88e7208e3385492080059559390854f082,
0x66c2877c3747060b4d445f03500119aac7278ab485037b4d7c51153a228a390005e2a9ae206a529f,
0xaf6b4735e246544aa882001ec64dd87bd907a9f20d44d5da0d636c682a0b39178aa6b820a0677614,
0xac6ac78ead6bd5221800ae2bdad1e2466aa3cd4439000209dd8519a455b87f20509a00b0882002b8,
0x7b97c8a9440505c8d61d865a721800456c24a000464863cd859a97c512ab828337adf2155df78aae,
0x58578818842dd372100021978aa5fb819b60986f802034a18d53964b3585795064ea6ab49c462cd2,
0x55c8200086a1e94a7e89a5aa0a2964a5e99a318da868da3915a88e772a9b55eaf51eb3a460a82d19,
0xa6d5737d3f6b676a8d7c210002108266a87a529fa2515a5aa0a29caa5e99a3147a868da88e737e9b,
0x8e8860017c226aa77ea3ab42f8643f0f64c218006699644915a5e9961d9b7a9caa86ae51ea239de3,
0xf64758c000ceb18c8da104313ee4515961000261be0080cfb15a4a08e33219586b6a30ce3202831,
0x4fea1aa9dfa88e7ab42f58e030961923ce35956f381495506b20d322180038ce1524e3000238643f,
0x8c8005f2a36b53f2c8e04dd49aaeaa788709285618d248c800466ab82886819619aaa3615ada5d58,
0x1be32a2d85a366d2b48600297a66a1a88e7a6ce35be3256159a79ada76a3524811c10e45cee2c511,
0x172168c800179e06ed0061cad9b63200112455877a9f172aae51e65705e069da568cfd6f8865e206,
0x5bc815669ea75491c0e843917724b16560c2d8c6829af262278c800a2e8da3a908c9064e9bb6818b,
0x7806270645419ab218006ed61584000986f8ca038c80078de572a6500232a5e99a86a239e9b38d65,
0x562658ca065e119aae0a6bc337aeb136855104fba5e99a86a239e9b38d6f5669ea75493a147585de,
0xa88e7a6d5721800a1e94a7e89a5aa0210865117c9a985a5e99a86a239e9b55c8400086635849a97c,
0x7c5ca6e20568e5d6d86c170fd891bb705e055c00aa4f3464f300294a7d44a5aa05f26a61697a66a1,
0x461a3a4400729b88165d6d86c17224705e06ed003f5877c5a38c800636ae7a91261d610011245587,
0x8d61cab15700297a66a1a88e7a6ce3595592069ea75491c10e45dc919dfb2c595a11b683043319eb,
0x6dab280a24039bb8623b0c482000261be0080c0d55d9a6126a5f2324193a6806ca458b7ba1a61c14,
0xa529f21a96a8161995577f2066e17841915465a06d19a612ab82a6a0cdeb68eb1368184e92e1b05c,
0x3480010e7261115b4c9c5f25d8fa861b0938662469d57002c60cd849a884000e47761463882210f3,
0x17ca19ad9ac59864d24e8b2a368ba5e99a86a239e9b38d65564815be9e2169d42d11524d33c517,
0x776144651c638375e2a981a94a7d9b0986f0a20080ddfa5aa04dc0d33c1d07957a24d29aad3610d2,
0xa168da1a062a52c3f443801ab29840914d20006f2b53aa18009aad361232001dd812b855c00af6ab,
0x2c9372dc00585877c5a37e08482a0b34886a1ea9a21192d47278ab4850378c97c54d8565a8b9b672,
0x7861b0bcd20004d5da0d84557349ec0d687636ae7ca8921915b1a0aa2aaba31194728d5e20666cb7,
0x5228aa328da3a9069cdf56cd2695061ba065e10a4657683611636c6828602d5df8fc2703e560d400,
0xa5ea1a88e7b30701b6d6a3000429195da0d84484828602d5df8fc2703e56a18007b035a1d907ca89,
0x836112120a82e5b0a1df0dc2f078608c91c5f19b5615b6b66b164242ba19a318ba2d3aa346ea3800,
0xbc1e0ea4d5f5586b48c2366b4552a3f459090931498b682198fa8c8440e07e188e80aa40005daa8,
0x96e916b66ba8caea408c98115038938f8300724b230004fd431b9a7418d269691000338282877de2,
0x1b4b1959293c28e000370e20b2b800a1e94a7e89a5aa0a19788182680203a39108426466d916fd5b,
0x196cb1c10e3c1654a4c4a44004592a959c278017789bc32522a4000a86a239ce7002cc196cb1c10e,
0x5f6d63d8b1205294a400196cb438f059529310f00020d83d76035108426466d915b69062e9739ecc,
0x2c4b64e529001108426466d915b65b034aea418ba5ce7b30703c211212328285c0a1df7881e0ea4d,
0xa45295daa88448482a0b96c2877c37036320bc1e1817c4719b4dc439c985a5e8c39e56b3070b58f6,
0x456760d24d0c83a8621c680d48cc460016d4ea8535093872450ea8600294a7e86a5aa05e20609a00,
0x5d972836112120a82eb0180b577de18fc2809c1803c1027846b465198d07850562ba325f2866699b,
0x9a9292ba32a18008525b989b509440231e204e510200c925290003b082452300023129aa50a466ce,
0xa196da45535f26a8ca144a5b93ed29000ae8ca3200185a2e729b68d6c8a94b2910019666d534057c,
0x52287aa68842919b39765ca0d8448482a0bac0b54a4262e25b8c97c54d96a2d6d4ea8d1b83500206,
0x82cb898c34934326ae30210000cd7c829532d28ba3446001d87bcb79c43561dea7b9f1641a37e046,
0x287aa68842919b39765ca0d8465bac00e2103311a0a181df0a0b70026aa8d8443cb02727c6be0a,
0x4721716623864523450c4a4000cd7c8282877c2f1801e47188a3297958e7b3070b58f62c4b64e4b8,
0xbc1e88e1985c523450c148005daa88361196c0d2e26a6110f2c27ca01af828240a1df6a42f1801e,
0x8282877de20bc600783a9357db5a8c2c4b6959393d8590026a6110f2c27ca01af828241642877da9,
0xa2cae9e4b700026802032de94a7d48a5aa04a50a442646458896e972b80d39e6cb328e8347014833,
0x3c1095ad1a1c9e8509d98c34934326ae302dc000cd7c828b42d46077e8d8fc2703e56b4687a2214,
0x8c232000d92460080d0c0388d934326ae304a4002de6a6110f2c27c6be0a82cb5181df2fa3f09e74,
0xc8229365a0d12900099800402321c0502285e5a0c0348ca4da180003a3290c0a26630264000c9ab,
0x232000389c2663227a4d98c344a4001008c2300009d295b4f48fc2fa184427200868406808c8961c,
0x39ec35a083201218c8001cd49184aa2c57b7a63469a320011d468aa2a8001a46b1cd1d1cc004a5e2,
0x3d1ab8fe256a632a5697a64801ce9ba71545ad6c3e4590014d5408320105408c620000a7ea08c941,
0x836112dd48a1e8811a6a6118543d532c27ca01af82a0b2fa744a65b988252448c779e20d16d8724d,
0x80c9b2702326651278ca3ec73002bdad1e2aa872829530cd859a87200271165fc8197842919b3976,
0xaae141cc72000336be6a6110f9f0b02000021a87a217211a6a6118543d532c2aa78a7c6be0b23200,
0x11aa9852b40d400af6ab4718814a7a5f05200086a1ea9a217246446ac08403846001fc8197846472,
0x8c1ca118000d5937b1d7629ee61df37dda37ac59135575daa8836112020a1c8260a20080de214886,
0x82a0baac2877d194702f0798885e7a9fd7c5f4079aaa39363e6103243cb010d3f6ad038bda90d947,
0x10c079746c1721c859c4695471c80078a3671059002ab0a1e24651c9fccf10d3f6bd038d9c414800,
0x566782169e2211aa129d725491cc0040da086814164729feaa566782169e2211aa129d725491c800,
0x929b61890c6e1ca94c0b201491fa506558f45d142cd9246a84899c070c3f91c800007018d2420000,
0x1888992a3a08c0a6d2518bc0b0121a05219210671c12f010005247e1e2506558f45084001785f5fb,
0x1be0080c0d118339aaa36118543e97a64b039e9b38d65148726bd3f10e7f1ceaa77de20bc803ecca,
0x5edf602c0002a4902e513281186a1605219119491f8781d5051480019d2d47cb15edc67d84600026,
0x2e260fc140f617930bb224fb02c0014a30681b486a169241402e19944ca119491f8784151d6f4b1,
0x6b8ac5e5d9799cc1180077de20bc0b4fdaf40da01661a0500b001b8431b6ac9ff808230340e10c73,
0xaa8fb9e559a786c2229d52446149de8705624245475ac2c57b765e6730040006222a4514800414ff,
0x6b40b0018a7b987ad9eb2b8047f2065e119aae0a0ce6aa8d846150fa5e992c0e7a6ce35940b36841,
0x54852001de7885641d9e1b1648705533d1c14800aacb44711b4dd9b118009aaa361564668df43d52,
0x778040012c4259a164005e1fb81a4a0986f80c521890767964a298b7ba89621b647118155df6bda9,
0x51cdf02c001355739176aa20d846142188264c04538b002c46828337ac52164ab81a4a1bcfb18856,
0x2c164d4e2c00b460b4829af548df6a6c577d2c3e8d95e206b255b118002adfb819b609a0371d5b,
0x6b46c1885c406566440d96c6c001ca71d153e918611a59c94310c6c002248cdbb188007bab661c52,
0x92a5639c5cb32241c06369d083f2192c4f6341321cc00aa19144072001de7882805e4a870560926b,
0x46d121d5611260d56d475d9ce840750016d89d9a05e10959ce172241d4006416d89d9666c2805e97,
0x205594910e260a73411d18800600e13da298dd173a886000815650e23884001769928e20000ab073,
0x788280601782a4a95a1c1585c62c62a5dca71ce7454fab3184681bb1c22d17c808366a0f2645f086,
0x39e9762d887c65605c860020d9a8331d40061dea7b9f11b1a31b0007adf268c526287296c0d1d5de,
0xe0561b112610755d910842646fc3c9c2742180d96ecf6529741ce717eccb2e471b43d8708600080,
0x5f624a30900018766dea1c9905b48e0002882a4a0f01f9a98404df14498704c00779e20a20a92841,
0x4ddf0bc8e40112610906511617de06ee241b50845ccb04c0096c0d2020d9a8758283a079e0935bb,
0xa01792a560645c92e246f9bb3f4b70002f1824a18d083f06d2c656890f669d32864d02400044264,
0x460b7001877a8726416d32c00a5ce7b307004d76aa20d96d610356d6691261d9b7c51c68c9077de1,
0xa5ce7b30808347004cb804c006598856d6d4c44932c002dd9662d5b6d8cb44933611887c67268c43,
0x86ab0b77b98740112681848681404ea81c910899885860d83e97034e7200130025b034ae9c0cb,
0x51548d88a221a99363a51d7d6d9b49e8fa74c63002ceaa1941ca1045a266fc5f0521706c2f92cb7,
0x2de5b5b40d32d9e95a9708dfb39ecc1c06d4206371a4a7d82877d7b6002f1801e4e5654ee174647e,
0x1c06d4205729d542611d469c9341f68322660192594b7000cf78c527ac6318c00729c7710fa33c00,
0x6b081001178ac8160081000381d6705d83c990ea001e3149eb2de5b5b40d32d9e95a9708ce792acc,
0x600e13d9e6515086b08400124999596b0840029739ecc2020d1c26a0f2645f0813d884492665664c,
0xa25766d26a9097c210e7504e137949571987fa4f69863000de2613637800689897f8e1002cc1c084,
0x2ddca71cfa431843a9eb7c854148181c91879e5b2c00e0368d8f85f9759e4b9789285620588a2d10,
0x3256172172ec2c8b0840000e26e14959c217217210008025b03881000268020318dde7882882841,
0xa368ba26b23e92e711de789bb21075ad60a09c6095a3f03c60001eb7c8541481879e672042521202,
0x2042371de7870fa68014868b7000251ae1c050842b1797da2b730b7002c04688400196621854c4b0,
0x180000946b9588419dff9680c2dc0072860a5ce7b30b733e031ac842b1797d9c673108180002de03,
0x50278706300193629ee61c637f2065e10a466ce5da0d1816d6599ea5ce7b30b78020396c2303656,
0x39c80835619946204c63001caab1e5219eb148860010ab2176835619956d149a07aeac78a1a1d60a,
0x5860d200e7a5d969a15b124620006204c62001ee61d004498418d787ee0609a0080e5b0348632e97,
0x818701b073241df7842805e4a958191724b891bb6f8fd1b0005e1fb818268020396c0d189e5995ca,
0x51cdf7393f851ada8e765f06c0020080e5b0346c08e561722469dc1782196ec223f66b6f9631b000,
0x6f1c23ec730026d2a869262287d1456f4690016d65ac8a5d12454e761c8e7a9f1b31a31b0267f1b8,
0x828675e62da5c757adf2969a30606961d1b1a8501ce149e0914feb24b8bb8b02a0b24b860291a400,
0x81a1c1a4e7a5d8b9587361e6d089ff9680c1a4004cd887c67268c5046c73002cc1acb72105c2d58b,
0xb305619c842c4a7420ff47cf20880017cb87ae2d05c5c9585c001f19b41787022092060880009825,
0x41984b21a06ee6a5f0698020396dc70352e0885c7f2062042387256050b562e0a862971043139e45,
0x7a9f209a0080d1004d88996975860d83ce70348004c0042919b397683463586651b1caab1de78915,
0x4301300013b044664de3539ca2c00b3e918711de788b4829bb2595202c00180225e0627ee06aa072,
0x4c225b55b651b645ac917de03e90c6edb454ac704c00749ce54947b24fa432c76d022001ca191c7,
0x87028828d00e1f2444725ee5b7b4c404c0078c527ac382ba0a96c2877c720bc1e89a17050220014e,
0x29739ecc1c065b2cf043a5634c220019304d8a7ba6c62187a5ce7b3070196cb438d37242233de2,
0x1ca33dc7779e23e8286ee4a0664b0c5941c9f24582f17e2d0c40096c0d08996621ee7c58ba4031,
0x68c0b001941c9ea7c9166205f782976ece751ecc1c1b4196cb438d3892560bddf03e4b0a24006446,
0xa800b8457642910841787ee066fc268020399013b04312390011a5b03422659887c56d56c4946e68,
0x441335f18b14a707acae08800800499a0137a9f1641a346c13000cb61c13000359c4f3a529fa5948,
0x6985780640674617d11d5ec460024f675f44157b5e6c0158001ac67210460017d6fe470c40062187,
0x809bb032bb8902d8f48c10031429199697ca8c4639d41b0d563d4f74d8130029aa60465255c73c56,
0x56d935860f04c267f2066e1e545506611b4680227a9ee7c6726418b055a3059334ea56709e003408,
0x6155b9c9b8055064ea5603602032541ec36781bc6ee138901b06a3d91c8c0f61c100008394f6596d,
0x211112b0d545c56000408000d10e569545908dfb6d840000267f2061004000297a64e7a684600196,
0x782276f1bb0861389240080a68705639d41b0d565a0e50200015949174578d2be5e484158001ac65,
0x68c087e07d21ddf8fc1703e5602000101ff80db6098157f206460fd959b86d0080313a952521ecc8,
0xd9e091c316ee138901a020001f48777e3f05c0f95856000135b5ef640400019163a0f40533641e3,
0x471335f18563a0d83d909ba7278c0868d7d15a277e0179580d80202099fc819b6031b83f6544e87b,
0x6ca005540d2c255170007a9ee7c6726458a4ceac79506779a36b5bb50db2ac9181000056c4064510,
0x63a0fa8c5c7a9ee7c5916291c4cc5664040761f868c56001ca100400018861d334c58a9c0379bc50,
0x1580065856021874cd93629e39c0ae7ada3149f3020007a9ee7c4086280800188645ea174005f185,
0x2a0fa928a5188007f2066e05f2c0ab461093eac52a20a549af1800084e5f6f1c27805f0001604a1a,
0x462ca828a81a4003e93a6ede0784bb18c0064de37b14e180268020303656954237ecb06d918426c9,
0x6e025456566680d809336d9ad18d5217c008020303656954237ee066d928669336b55252c632c9b8,
0x640720007d21ddf7860a8fdbc03e13958271b00017de3795996e1fc09a009a0491a4001a4267f05f,
0x17d93189ec53ab27290c3e9c4779e26f1bb84d522c1182a096828080007217c69795ca17c007b1ef,
0x728fa711de789bc6ed0141d887c5c20621e17c006505d4411c4057c6158e8360fa8c08a2a891b1f2,
0x18a5b099fc818606e101431887b9b62ae029ca5501862002a3b41ad4310f6da022c00d95462002b2,
0x2a0be460620005f78d6d739521890a4597d749d33e90c6d1abb1e11934b06bd18188005f18566a6a,
0xac8711a9181a40064dec5386262d9e7b96d622b272910470fa4317c615c477a709a9bb2fe0a82d52,
0x9ca3e05a0001c6c0018b7b9f5621104717c616702fe0a82c3783e5b0988c7f1e26e1156698d5b54e,
0x6e1fc09a0096c0da8e5d709e08f9bc2f5011c400455066696d4e98d83dc2782a36f1bb4061e620bd,
0x96e2746049090006e1d37f16d4a92209824635908360f6d2648d6a305de20e81f8e8240017c6146c,
0x5f5bf621ea7b9f1709e08f2476f1b62f66b091e5419b46ed5287a2d6ac1877de20be3a93420801af,
0x18869091ef760727a9f2621104057c6f1e0784d20c1c269e58548266b65ba8c240005f1c50a44116,
0x41e586f1e0784301a4004193a709e06f1a5405438b4bd6c82f0b4314624b0ae579686618800a2a89,
0x9ba726b4710986e96c621880081869709e06f101488bd6943150db2460667fe0396815032561c400,
0x612476f2722f5229ada52022d0bddf92041188001b893819432a5b2460800002f0b64b1ec005f185,
0x709e09c9a58b42f77c17106560c40680202098508180c4625a1988000062429104592a5f5bf709e0,
0x659671897e82c801b8865f1859ba726b471188004a9849c875192590ce6e6b47121800455064e984,
0xd4350020e53c621c426801758265b6580d59c6e4e9b9816535cd7242862001fc1a5b91c400501fd,
0x7f1b65cdb96e12e1c4007bdd861dea7b9f1641a37e0358394f1896d659fd1c426802095d4620017a,
0x24000a1dcd5b56183c715d44921a056e5b84e88e001b65cd2c21800824267f2086e4800020080826,
0x7823e6f0c0105e2405223f9882f5b46fd7d9ba465f0199663a0e891001e54e9a37c5c2781886f101,
0x709e06f1a54062d621ea0b6726423d10d1b23800802031240d95a5508dfb6d91842584241b8975c2,
0x59d431a1ad9ac500008ea529f501fda5aa0658135b55b5fa0b5860f244267f1b8795154193a24184,
0x6958440507708506e5fc8f82882841140007f596241887a9ee7c67205e5687006800501cd18642b2,
0x4e868002055cd0a5c98e83e530346200062140500017a02c0b0020e53c8eab1ca779e279515419bc,
0x80026232088f58e83c7a1cc002011c64473001fc81426801735d46281062001cd1c575200626e5b8,
0x61df19c81827e181313a6e1d8a15ad238001a1b97bdd841d1661dea7c5bc779e1641a37e07d1cd75,
0x645f8470ae1f44e8fc8753282659ada1490001751ea008f4265f837231e25305d6159640533a08c1,
0x1d0007aa72645014709e924866d84380063094168921806c7477a3d23063001ef761877a9f168d90,
0x950744cd1c61c9e9ca49219b210e0018c2618c00175917c94c1d1195cd7d1de3c1d0002787d21e3f,
0x1ce5d038078608e000c5286181cc00a1c621ce1276e1363a0f238906e1e5455066119a681b44e84c,
0x6160f61dea7c6a39c990238084705577c7d240409962768c91001d87e1a3240005f87a3049f8f40d,
0x6e1154e99a2dc007f25d09a00034b50017a0d40b391dd842a82a800501fd1185d65913405335f18e,
0x2a01084cfd950271d8487fc7b9203d86491000b73689477c7d2edeb7823e291b8879066ecb8000b5,
0x61cae7adf368cb800091a2a892e1ef761ec1c9f26b4ae1f48777de18295252ed38fdbc0a1fc695a7,
0x606b4268015203a541de3c6d9183eac52ec006598a7ba70170ae7ade31485c001d77b18a7ba70,
0x930942d5b82ec08000ab6d9fb34c006f1c5778cb000b09f9315f4bb78eb2460fa2d20a711e225cbb,
0x8848e000085f88e9bc08000084709164cb81728a53a8932e132c0d3425181659a2d20a5f49778889,
0x97c970a20a2ec002c0d3425183e8b4829b42949778a3a224910017e3066f27c51800732d5b801c0e,
0x2398a1717e3066f27c5180073868b501c5c0028a53a892391c2ecd3245b8b35fc2380084dcb715e2,
0x2391c155e289c8921e0b93434950c82d40e8002623040000c127c51800732d40703a182380064cb8,
0x7f20509a006d859b244924400795154199a6d1338edad69552244006593361dea7c6721019078da3,
0xbc89121fb7fe4c08c3d8649100040a2a892dc91250400017e23a6f23800470da788899317d245b8,
0xa25a72b887828d2b4ca8694fd418912d44b950481d9fb7fe3c1ec230f6191d800250da321df78a54,
0x101ef761ad1d9877a9f164055788902248782e4d0d254320b503a000988c02000a29ec1c95252df2,
0x9c1877cda37ac38828282d25f100002a9407f4466505d44d015f18e6160d83ea3021481708e470bb,
0x6405505c90870d423e33471a51460080e24019c80be5506e4b0ac1a95c5c0019375dec6598a7b967,
0x15c00524573811e48e38700c25de7b15c00636c64560a0a1fc9604b1d800659877a9ee7c53a9ca6e,
0x928489bc194c00727da98624b0285739d41559983a5fe93d49698570029aa60571b470421174eceb,
0x7ca891da0f2d6a32bad36b59a5494b4e9a512e58950260a06e8020382a33035c825e55464237ed7e,
0x1c9ea7c97e621134057c6f273349ad69d521700072d07459c5779e25f1859a8407bdd81728a7b072,
0x15d481719375dec629ee61d887cd13405a37ad7c615bc781e19c1c20e20a1a41e15c007bdd814024,
0x40dc26b5169cd7c1a4006598a7b96d621134057c615bc778cf80c261588c9bc5c00035501fd11a0e,
0x521407f4468385ca282453a895fa0b17de35b5ce549af1a50166d1b40ca66d1ab8e85c001bc745e0,
0x845fc81a1478d787291979cda7880e802b77108ca24fa2ad4ea365e62a8b610569aa785f0690000b,
0x471312ecb01d8005e8e401176851e39a8b57298479d0f03a001a8269786f001cb84a0e5e8045d86f,
0x78931adcb0a268da2c910017c1bdfd11a0e61588659c578a7059c765fa0b9bc387ac9f0621a23800,
0x1be0d8461478cb5729e703a0009a065e119aae0a0cdeb246790de3d9e02d0b81685c6f0018865855
]

private def ch_4_1 : List Nat := [
0x5e8e40117655e11851e32c0b5729e703a0009a065e0ab1648e0018a7b98723944500cb5e8045d957,
0xb1d522a8000982880e0a7209746494001caac90c3e99a6ed2e549c880c261aa5f460962d20a24400,
0x9bc9f2d6056dac93e92e7445c001b801e1a01a552c0d34252e668b5001fc81a5f6e0ab430fa6d1bb,
0x7ac181a40064c5c1a5074586f5388e501fd11a0e5f185a29c5779e29aa89244aa09894802035f9c8,
0xa29bb4023361dee7c417238007f25d09828252008297e9bc9f01869238004e9156686f0027086838,
0xab9f20bc910008e5e84d5da0d8448223800501fd11a0e72d07459c5779e25f1851bdca239b8a2547,
0x2d4005f1859cc6c2f5b88f86c00107459bc7846f5f1852de0f6e1fc8166f97426801b627c06b2616,
0x7f2058f9b6104c02f5e23fa735f5bf918192d5e5419b46ee3a549ab2d40074ec948aae6d2598e83a,
0xa297e82e8917c91709e06f101621ea7c46c2d5b8795066d1bb54a1e6aca48e8fe0657d6fe4614000,
0x928a5fa0ba24c08f9b8795068a9bb291eb54a2d6bc2f88057000571708e02d48141407f44683824,
0x149a07ac2f77e1a1717c9c06982cae83d7e5865b04d3159c6a170004417e2860b9bc330f25917000,
0xe1eb410a327e1a17000709e06f10415d9661d12401846ec5c7281356d7e82db83023e15c007962d,
0x1ca56d6d6e1fc8158d83c26801b6125181717c436605f5bf31deb918a30b82d85c5f002709bcbf,
0xc4134c5ca7942283e5b5846a59c130017e82c5f794527ac389c17c0cd0d982590e43c77c310c031,
0x7f1bc7801c0c4005f18566a709bcbf05a00410077f2056f1e06d81c4b97d6fe46088006598744984,
0x779e07863bab01c6ae585482e0c20f7c9ceab96d088006ec1954a3a6ac5f002709bcbf05a0041007,
0x17c00071e08f9bc105df410bf9b01b875bb400fd641f21f01c001e5455068a9b40890d5f5bf9185f,
0x6dac90705f434fb5f1856f1e09be707049f0e1f28761a640148d6230f82c91a630ac130017d6fe46,
0x5f9fd62d851a66f27c1c0000b521407f4468398b7b98815c130928a5fa0ba2422729b87f20509a03,
0x9c0bf24a0b872b4722030988c0f8005e8e408800a2a896e1fc09a03722b4434fb7897c0a0948297a,
0x81048d63a25dab549bbb15a7349f289d9015c005f1859be7005a03249c8872b415c004411c5f185,
0x13576836112086c000227f44662deea281c62289795068a9b40503e5fa0b15d0d7220335a1c716ac,
0x728130021c8d6ac208009c0bf0e1eb4d452171e5170004403e5f0149c21a249a07a1e57287c0017a,
0x131b1407f4468398b7b9cb15d8861d96449006107c5fa0b1717c435c880cd620814869a0795e8,
0x7217d80c39098d67f24c03a3d0b82d91e170521c8643a0aa5215c0004c357bdfd1198b7b9f561c13,
0x5270868bf829a0481c5788287f2580423f0bc3085c570017e82c389b0b043d849c17c0ce0f43660,
0x1717e82c389b0b043d841d6701917c0ce5917000441315f1851a8b896c5c001cb15d100f91c5f185,
0x6f03c412592fc337ae6c150b04606c0003575dec501fd11a0e6598a7b967621877ddf368deb15d6d,
0x1aa5846cbc0f1df789c4480fa6f1e0ac8307c9430b0ba86c2c0003c151eb964330f00033dc7779e2,
0x6102c709e06f104480bf711e29b2702c03c46c2c0010d17c2c9c26f0c4bf8690427c2c0006c80c26,
0x61c2c4411c4c57c6146a9c25b2fe0b0dc2c0017e82c2c5f1859c26f2fd046f1de33c5680c2c00126,
0x7f4468399e62dee59d6d621ca0b28a092895fa0bac8fa711de789bc6ed04548bf25a6c460b009000,
0xad17d722039343b0dc00250557f1eb0423f0bc3085c310017e82e6f2fd047149f788690b00002d48,
0x6ec4154a4c6ac3c000bf25de29b0202c23a461abb15520f0005f1859c02c4703e2fe0b052210c5e2,
0x7ba89620374410d5fa0b5f5c87fe036d8fa6d03c78dc41a9de789186ec965481c0003c411c5779e2,
0x7298443d0c2c1c780e5e098370014e0720e5e84d55d765f19e9a9646141c0002272dfd1198ba281c,
0x4403e4717c614149c0bf82c3178ab45f5c880e4d0ec31000940c6580c4005e80413576845e35f26a,
0x70000e03383e6c03a3d06c2e85c33001c5481c478c52681eb86857052260f0005f1859c02c0ec00,
0x11a0e6798872d670c57e82c3b435267220361026358517f2589bc3c78a1c25c144d4337ada3151e3,
0x741cc3693e0cc0062185471311d5eb2c05578a8d710cf7fe8b3ea896d824000240718a7b9870ddfd,
0x38d655669ea75490deb20cdeb4307561024001585bce80dc00ac8fa711e226054461b29e085a1139,
0x7ad88ac91c3e855789c401000629ee61c2409000aad195e2060982880de233c3300024a5e9939e9b,
0xa5aa00205004d931701c511405e80b012bd135575da1178e14679ca0ce0a09164a298b615eea2475,
0x68249869736d8454b80b002b23e9c46d1e2154da7ad2e13973924080000100803751d676aa7a529f,
0x32a722180c10e00944250200064d8a7b9e361c527ad31138b05980b40cfa6be0b6da0226413001b4,
0x1dd840f35ca0e5305d6399418a0f6168a4710184db86580804d061bd336d0da1309e7898792654,
0x839db530267f1736d85d6528a145b83e90c44d016598463a0f4ba72304c511587861336819379c08,
0xe0239b01c00173721ff0900041d16715e25c8288225f62027471313389b9441c000085e97580202,
0x7adf13398762131071334018b650d8ac2516e00f7940b020006289b94e516e0d84b81c829b67edff,
0x97c1c0019436167944b026e029b00c2ba6203c000202272dcd1c54c5d68a092b443604465e25c855,
0x1398e83e492b89a9b2512c027829666bc33000d9071675984e63a0f6be0b90dab0ca25088002c0b2,
0x82821088008111965855339eb7c587621ef7cd3164d8a75c0f0892e0cd672c26c97c388282803c00,
0x869a00892e3649d8943359cb482a406bc195a6416a4370018e3060f0cc00268ab945675998e835af,
0x65a7261def7cd93629d768deb0de119b25f0e20a82d9459e582a01043e3f2f9a95a4370002587014,
0x819e2870220521a682253e8d90ec0072c24ad10d3edde7897232db503d7580202098517f20682185,
0x2709903c000988c0f000368ce0a0279449b80202231738700f050428680f001753060080826094cd,
0x61dea7c590240aea0a856b40800193629ee75d877cda37ac3b47131138b0599af82a0b03de20f200,
0x69437000890f2009340e0d25403c00020355328a0de0e76c5d6506265913406135c98e83c0f4cdd8,
0x24037001db810240ec006459463a0f471012eea31388782a0b8fc2f03dde788da09d3a870d489233,
0x8008912443406726448f61e26118004651c5cdfb7fd9123dea08d872083e001ef761877a9f164037,
0x376e1e54e906455cb6d18484c3e3689e78a49ab086118877adf268d9189d33640370020b90c3c,
0x118006e1e54e906455cb6d0a584e3a6ad52696c577aac225016448f7c8d269e3546e26096001243e,
0x226131184e21e0a82e3f9341d2a03c80c3d3f619121fb08c4d00119471735f5fb7fc8f8f0238641a,
0x2b952b4da7349a54890612e54135e21404684cbb091190dc001182782887118008723335050001c5,
0xa2985ad119788557c58861def4cd0062c7c0dc001899463a0d83ea30de8a5743e7bdd87b0727c9ad,
0x669124544d53c626399983db875ed37b0ae7ac900dc00a2996134008410a090460017c0de0e53c24,
0x6962415c0066454158008490d72c550017c6399a83d12455877c5b876090b4cae150000ec465f037,
0x404fe645f221c5f001ef761877a9ee7c591404cd0cdde788170621c15d3a4184c6821817000140d4,
0xf800575600f85a7bdd87d5ad69677418151403e00056171b87953a41915131a0612189bc1615800,
0x4357c6166f0dc0076e0872c56001941557c63a0d83e730b47a17ccd0cdde15a8a0f999669ec455b8,
0x1d8310000100803751d676aa70117a0d4f30d4000dd755fa0080a0b8f4267f1731583e8394f72c51,
0xba30894d90c4008394f72c24ad1e2a29963ed0d629ee59d7c6167061d880c5750b0711002c00031,
0x6ecfa10000629ee61c316e1b64b8fa4304c611e71a5a00f8007cdd768deb2ba6c0961c0521a85da0,
0x17c5533433779e25f18e83c2d1e840668517b18a7b9870c440001b86d90c144000fa8a7b1606e1b6,
0x2b9014726c21c4e82a0b8fc0f7882f338279461c26e020500c85e540c00f001755fa0080a0b8f573,
0x8985c0004d669cd1450f43202ac80e10de3149eb9fc4eae6496d055001d72e1f37dd8468deb6450f,
0x80ab25cd2e1a400170ae7ac5278eb2710fa170009c26c61051431fb7fe02ac82303651329016448f,
0x629ee61c0f6e055171e21a4527acae9c26c610517edff808230361c9448f3391c03c0079de31300e,
0x6ecfa34e1372c942a8760005c6448f8985c002b2430fa6d0a5711de8e9bb6ad521b0004047617000,
0x7b14e6e024669cd4321334c0f000691b05c6b5521d82484cd32c0fa462c509000092b409000779e2,
0xdd4759daa9c04a1e880d4080dd9303c3b1597580026020000b06265040119725f18e8360fa8c0f,
0x9000669cd8482c000714ba138484c2c18e835e7460601b2c55a824001db201cd5d47103c0000402,
0x1755fa0080a0b099736d85117cfa0b0714ba121317c63a0f79c2462852611eb9c0ae0900053824,
0x80ab208c0d03a519502c0503f0f61a9323c68011789be8c0218296a1fc7717c3700226ae8348f02c,
0xb15520f400629ee61c370dc00849166e43b001725f18e8360fa8c69149eb2ba6c9c1841450c7edff,
0x924147c40902400430fa4bac75cd7d54a498f1bb025f10ae1b0502a8982b000b034d1843cfa6d2c7,
0x1b634dbe80a138f00e6e57d95107464347c9b513a490ac000f6136e47141c0e6d6548842b6d82c,
0x34d4e628557b987024001a4375386c025ad549a70acfa6eec5784d27ad18ab4b0062138847103809,
0x201941aa0900045d0e4acef08400084279440f001b803d940903b5f18e8360fa8c09669cd43213,
0x5355e540e50f4004525c6a037000b12b11a0b000618e71857709cb12b11a0ac007d9e96f5a841427,
0x1490fc240dd8639c615ddf66f505649a87903f00149091955b99f65cef578842c43f00297a669a,
0x1b606421e6079a68b84000040084707320619c842c57b7d840000655de5108c6d819f61c1c642040,
0x95034936441fd738c1a086a16052230fc4039d41386c322968415023183f0004014c2113d7794423,
0x62597619271700039ce1b0d8649c560004039ce1b0c4f49c550009b26a02118000f20080c0d0380f,
0x4741e6a247792696046050946568e218000a9860a92a55296222c95608e68c4600015157ce618000,
0x34654944340464d9121a8587f5cc148642a15549090561845ca86a21803709d7709c00654b10b206,
0x1358e66a0d83d014710c43ea32e08713a0a82cb08fda90747d0f695a7ea01180f7883c0fe0080c0e,
0x77c610902b0b0370ac00902756d476001e9699a8408550003f6382783e6c2b827001db2003f00191,
0x9c0039d41386c322921158005242b090560ac0076e086e4610004d0cc3d8c295a7c10526a01d80f,
0xce0f0f630a569f040360b9e0a8217064141da458721903ddf0ac561946b0851142c53730c35e5ed,
0x5c97c09d755fa0080a0b8f67309a065cdaf21c383fa6c9c02506d844310f118ab3b2519f0611358e,
0xa7e51a802139ce1b0c4f49c21000651ac214450b730ac5e5d97d9a2084000fc615d6000982b0003b,
0x789af82c8c088008394f6e5964b9672ac3600009651d70ed725f18e8360f2e1846150c43c3d11a95,
0x91c410005c805a26c11d6a9df7843e69902484c63316e0f80039d41b0d705a0e50fc005319608966,
0xc40086a16050558644f001795dd0b118001542c2b0c62d9e47b476699aa77c103f041951c30d02a,
0x5f02782e3d9ccb821c1b6118543c3da569f526a00fc5b0f8460c4200461a85814106190840078831,
0x669844b84c79da086814058458714c2317c9bc210009a6d8ab945d77cdf768deb645010cc225f821,
0x35d66895af82c8c088005f97c8f4b806c3185c110ba519500c044000d9940ed7263a0d83c21430fa,
0x1946443b4057263a0d83c330454c658420890f0c5e2894d9044000808c82e406bca859831000b0,
0x53d4c024110018a7b987085b8111d77cdf78689d680118394f6e5963ed675b5b52d0d978a4008011,
0x86012084004186f796c51311895048088007b14e6e0516da654199a582c5169180840064c11a29ec,
0x531945fa0b0ee3d17d8e5f20f06c7a0ce730859958079089b812def760727c9ad69e77864d205857,
0x6e4714e9ef62dee61c3e001940ed3a17d7c130339be180583600071734310019061dea08800a294f,
0x79584680361359a53c3b650360003e6503b4e84c0d94c17445406180cc360017e82c360d8008394f,
0x1e14511400731c68a4420014916c461542c31abc791a66a228104001354f531941503b0f80041915,
0x731c642053001a55a8d4326199440c948660fc411ac671191a116bc691e6765cc14400109ed7d083,
0x11842115f47b6193559287e2981da61140015941b0c8a49523288610006baf04614df9765b015800,
0x5506f0029f526a039c4116e19118d48906f1d9e98e5b1104000b0c61d8007916e6c46f0006139c6b,
0x1bd50534dd20c884d11d310780006f5ec461bc001dc6f791e91d86f002298a1ba30ded1dc00699ac,
0x16c4616c00506c36053d20000af0a228141b0d386057135c7c000db5fd714f4d7288a04e07a00041,
0x5c4a2280d74e05b0029f526a01447caf0a2630a050601475ae1f0007a5a66c1231f0001e9491f080,
0x4e09c1e0005f0879ced3471845d43380a728f5730481b4c2180e42e782451e05b1f29536e973713d,
0x1bd154ff865c01ec80002bc2898c281d54751a1e149506016b9a8a08d26d5bd9387c000db6de02,
0x861690cc476b51c8ea731383a92651030800007c7a5a46c1fa4f639370d452480781c3421173ac7c,
0x700d74947b891a51e8005ec4611800506c34f59860e01451a66ba4ea09b520c00781e13483069e54,
0xa80e720c00654c446a0c30a5403a028f5b706c411f0001f07a52446b0c832898c2820146a0c4e1a6,
0xd1665a64616029002458e83911e180e4005414d2207c20cdd5b13d4d0f16cd9c421dc6f47c0029f,
0x808c81a0b16d4c61672048801e87c0e4290386f8f41b1041b00254860298f40d272514603a9cdad,
0x6cc55000237a41a105e134abf0dda84d1053ac410005569a19408d46ce39104001ec1a0680009825,
0x2cd3816c006a87e79058001e0784d207a0a69c37928875a5ad9ac55409082bc55000a73ad324f669,
0x7c5a32405b2e45892a4b0647c0028a7b14f1204b63a541ec0018ab01e800699bd7646f00102420f1,
0x187089847c67268c43460863b8907e538700b91624a92c191f8006e09c7bc593c5f97007b61c22,
0x6384c8360f4ce139500d6445d7c874530878296a03de27106f0007ea295253d4c6b58e83d7ca8c7e,
0x4b92c8edb9299ab83966650877c933644740006f409082cc841f106455a5b207e7bdb64b9b983994,
0x28a5814f1f47e001eb7c9901f14e1c8a62187c00187610909c88610c7c001ef449006e1b66d2c8,
0x1605b29c84475383b85800106456c81f0d269c7e61d84089ea7ba721d406295676507d6450115406,
0x5b5671b806001946387d6460f4040d154550006f781e107a0a92874019b8270591ed87089f168c90,
0x18d770351445e5c3b8af699234e26b694b9829ad21d6916c005b5671b855001e07841e82a4a01855,
0x6127210c591d20e53db962d3a018006518e8353a5dd1445cee4e13c3c8740009c164556518e8360f,
0x8e83b2960d6385900175802020c4267f1738383665213094210f80061c227a9ee7c43e68c0616d15,
0x815731e90a5c85b001b94e98b7ba1a02c14040829602680e5b08cae9b0100028a5755253dab18994,
0x175ea5a94cb157c46c62802020988c82d7321d191d0001244389a6f05032860620020e53c1004000,
0x838107edb95cdb64b81000001751d676aa7011fc16c268017516c000f85b041940ed3318d8e83d91,
0x82887466755f5a30624c46e1810c329bc43001fb8197321826801191388782a430a1e218aac18800,
0x175ea9514c5f2a32f4621d1e210e025cc0c4640f82887040000344310c00ab16a1d1a58ec740000f,
0x610107adf2148438394f6e58b4e810001946453310c00041940ed3a1a13384c635c98e8360f13191,
0x1654fb15a5779e07859410dea7c91bab0300ec5a63a0f174498023d0988c0400089a210505d001a0,
0x5cc48464fd21e0a2a03e0019a665157b1b80c0007bd12401b86d1e50f810669cd8401000010a295d,
0x1c9f212cae34a54b4da54883e80849122496d443a0c050f8002744e4dc48000476d618a0c0710c00,
0xb4c191e5309dc9d2a015900216d613060004193a695e1130d27adf2640728846c062ad060006e1ec,
0x5f2a306018001d8795b8064006b55269c186e03e7b0727d5f25d57e8020282cae348878f5731ec5f,
0x14c0f57c5fa0ba569fa8ed38f6a06102d9bc151402004a180e44c0b9e097c4506c210028a5754c,
0x28a0c1140014c2d0f8435fd3d4d13b3c42d0006120c43001f97c1d96cc3e00056119f47e5d96cc2d,
0x109ed0840010c48124a0288454687810c0053477228490017f5d12f73045540c63111a12000630a0,
0xa2c3da569fa80510840077a1c15c4200021616720549f1cc508625f0803c82c1b0e42d10c5611876,
0x85a08604c97c25068420803c82c398f5ab0b9e06956a5a4cc5f293462a3b4e92326510325219a8f,
0x870d4124000986b210ac84e5f6e44800200808261ad73210ac84e5f6e42e001750ce008082681973,
0x21d6924c8d9300a0007f6ad6915800098200f20b21c395a5ab1440069da58544b001de789a505d6a,
0x1257b2117401949018001bc3e5256c6e8dc37622124006804912d6a1460080c0e272184600a15a43,
0x308493b93c4e16e3d4b63b46e92a7b5981f6ddad945499ac1777caf6aa6114400475114c8ed12400,
0x166541740061185b4d4c5f05a00057211c93084554059000c42815015c0014d170f977158002c484,
0x82c3921c800a44c03a0297c435cc430020080c0e950595ce4911c0586059001fb8197309a0080c0e,
0x92573210ee30938540a215c0011c0586005000260545006e1397db906c001745909815140120803c,
0xdb3713d17c0020d501285d002181fc32200290a40084e5f6e459000571244306e000389c95005,
0x340e016495cc5d17d49b0d3d48ceb97037698d218400a545fa5c5f000835405d374492113d3b85d,
0x74348b6449341e0307f03de28608c8000701c005a6826b462001b8110902b84e0285a3f67206e00,
0x285a3f67215c1d001064553a6804b611b91309e5aa7284e546c918ac8902b8625f08782a0ba8e3f,
0x83c1818d87089ea7b9f1645a34041d5d600809730d9b811090084ae07400470076e044184902b84e,
0x154d4819b5240592a4667fe030966b9b573871ad9688c0820b0323a0e2510e864a040c0019463a0d,
0x818591408c0801282c390a42d130120020e53db9a298561c227b9f19c96d59d8b68db24e907461b8,
0x28fd10c128000d03805925731745f506c34f5233ad14971ae6866b860f85a0a92b6060540009815,
0x7a9ee7c59168d01055064553a01da06104c472725d4338021805815001b8110902b85a086724704e,
0x6503b63a0d83c180600064c1da29ec53d4c0241d00187629ee07400031946381d8360f0606361c22,
0x8c420f853048001c2cb159e29441705800419154e807681841311c9c9750ce008601601c00a294f,
0xc43088408000438c27267b0680011867210b1280c4166221c0160001280203034168185906846,
0xba06098120000e95005925730801680c26122060580005a061c01a28045211c90580006a225dc1a,
0x77daa05c002c449210ee4e0b682887530510a4007885005c1a000a028849211383b8160001205a00,
0x2060a4175ecb38882900049210ee4f1385b8ed1ba7b9f5b76b49323549a8e6b9303a2be5198417,
0x88817001491042900049211ae6dd4510417000200582911a2205c592c4ac21016000b3210172b017,
0x8c0045d084eceb08c0017db76e8848884a07c0081859118230f9e99441f8e83aa8c170a45f129ba,
0x3b5172bcb982a6b21dad53169598067805e018001183e07d490a6136e4232cdc378049211bd3b923,
0x168219c91c1380a3f41a06e0080c0d0389c016495cc1708c065ec3e07c585240600049210ee4f138,
0x58050004d53d4c6643015017000180301561c227a9ee7c5946458e8360f68c63404076e044240ae,
0x6458e8360f68c63404076e044240ae168219c91c1380a048fd0681b802030180d0389c9500592573,
0x76aa701287a20350205b0ac1d064050ed9453e8a62dee61c050017205c180301561c227a9ee7c594,
0x1c00005d4759daa9c040d40816c2b0ed948394f6e58b7b90d62173809105d4060000100803751d6,
0x1aa6c96cae7ada3149f3028005d600808710986a819737cd0f68deb01e119b0a8828380280004425,
0x712e9b2b22b9eb7cda3030005d60080826819731640701c006520e53d6d59e8a62dee6200a4c4b0,
0x1fcd1a569f86549a802a0903f170b6a86a218015000876bd660480068c527cc110020e5b5676e4b0,
0x1505a2c336c17000b60b016000260a01e8020378a1703899052545997ca8cb80d1846164d4303d,
0x3e80b030007cdf704a0a82e3f6a42f1f56a05415000173102031995124849520c03a026dc8338417,
0x4193a29ec53d4c024150018a7b80c638117acae13a6c2c0172c4842b1fb818268009c054096d94c,
0x6a1ae5500c000096e14c6211c1381302eb23e80b0000100803751d676aa701287a20350205b0ac05,
0x5f56603000030171b4b12d81681849210261c20080cd07240d038998660c94566625951957c986a3,
0x8360f2ba6c02df37dd914051c4c44e2c01282a0b8fda90bc7d5a80c35c9c8000c0000c5ce0291099,
0x85a18100145261913c375dc0d0017380a442657d598160014f5b567621312c06a9b25b2b8130018e,
0x26a1a3e9a0034000340e2640f78a545983c80d7ca8cb80d1846164d4303d1fcd1a569f8c2a06803f,
0x7dd914051c4c44e2c01282a0b8fda90bc7d5a80d35c9c8000b0001603600808260948c78a1c03c14,
0x7dd9109d01470442749c8008782e1a098d7231a0894470ca4302400028136380c8360f2ba6c02df3,
0xa20350205b0ac0504193019720558a7b8117ac0901d9e028090000b1359a6794f5310f63a0f025f3,
0x751d676aa701287a20350205b0ac0504193025d75d4070c594838070000100803751d676aa701287,
0x751d676aa701287a20350205b0ac05041930180975de36e2b279d0c6686903a0e0c40a0000100803,
0x16c2b0141064c060558a7b80975de36e2b279d0c6680702a0f6394f59c816206a4c4010000100803,
0x40200dd4759daa9c04a1e880d408
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 896 71 0x40000000000a76800000000016ff00000000003ffe00000000208000000000000001200000000000040200000000240000800000002002000084464040000182000800e040b000240000000040000000008040000000002002260002001000200040000222200200200002000084020020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000001038900700802680101f080004004000000000004000000000000880280000c80a88000028002020800880088028000a88010600201218000000000404004944400000000001208000000000008080010019546d4020800001010541d55a00000000a20a280000000000000006085009a028c0400020082084482eeeeeeea600041001042aaaaaa8a20960825bbbbbb800010c104111333131080008086582182482cb24d2052fefffe0111000024b0c92412490812430022030ca77777777777700000000000800000000000000000000000000400000010000000000000000000010000000010000000000002400000000010000004504402515d00456110519092bb11b9a12220010110090008010800000003baabaa8a89a1200001018088080083d90b28f3802a0a33901a1833bb2aaab31b290831a818020198280811180800157fbfff5fffa5f3fade187
      ((0, Nat.shiftLeft 1 128) :: (Nat.shiftLeft 1 123, 0) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0xe13b5397626699dca4605d719596d08a55db399c00590768107270c1f065fe99c00380f732a66,
0x570f969c816f0210619e34000628b3679a458a672c5c01e87e6f05d729641d9fb99c004e9376ee68,
0x181c37de020301c8866c001ca6cc8e9ac005716268e6a0015955db49a4005916a726057f1f31c8d0,
0x95256960cf44d161ba3a5e4d83b98f1fcfa1b80096a5b469293514433dea6e58f5e4fa33c002145c,
0x4415e6fa27520d4000cf5009a1cdec33c00360d6350782613133c009891698e6442d17474c230800,
0x54933511557b100550cf0008612d0e440731e0ee45c00428c233cd42ec784be0753952528e942c00,
0x7242c0cd6b8e21a831c40bc1f701e38b0b2071bb02a0288c811ba609850b45ccf43854358df2be0a,
0x52a273756c63c0072420085bc719e3830810401b0c5f67f2350942677d1d0001f830330c9cc42c00,
0x4015415000989108298f150d637d80501526c58f000731e0d898800428c263c731e0d88e80082948,
0x2046e9826115117428c2350782ee074bd48529523a4160023a63d0e150d637caf829524cd44555ec,
0x2d26c9324a42dc070d1d0a02c0ce2f8e21a8302f08453059e34c0cf840b2071bb5ae0380a2c02a23,
0x5a9cc1d5c070c7a3401600118559599a5af6d0a19ad766119d690165e1876fc16000e3328a02a8f9,
0x461ca566696bc5a6ece66cc281f0ad8be21108cf001c91511872a69241b333c00590728145400016,
0x5a9c9730327f81969060930e99a64992c16000e66ccaa1f2213a400461ca9a48a6ccd40018733d6a,
0x92cd2930cf000b107c1971a663516a1d9cc7f82d2c40099e6a69c16998cf6fdc35e01e07dc635164,
0x3649072a4c929194fa2f49e661f87d88d27000722b51d886231087e399270000c1f1fd4740092527,
0x605f52c400059a2628b3679a4588b1701c349d6a461ca9a45d71a6b16a66058007245533d599a5af,
0x642d7f82d001194a8bc63c005ac777122c53555000280b0a0901480008f139bc2007e7e9270017a,
0x8b8ce5ee4401a3a294506bdde0440f8863a001b8521af0440f8863a0008a071486be2103dfa0001f,
0x6bcd9398a1228a5240ca4ca022d0583563a001b09258f4f96b5562f7100a536230f5fa6edc60ec52,
0x4e536751d80599f58a6a679a26a63a725f6085bc200160016a0ccb172927999cf0b5c070e3a56669,
0x56514990004610b729c3565af61c0c020e3884aa98c0058a6a679f6688216f0808e80091e68384ed,
0x9b6212a80f8e66d0007c01db89b400611e3990545e1bf99000998e31d5c32a82f06e218d40c6bc6b,
0x14546fe395e263002649b66638c75700aa8840c1f5af564076e264000546fdc31d4e99a5b00fdaf,
0x9b4005e1876fe64000212cc60719a24e8e13b539751d81842043c557da6359205990081edaf38d59,
0x7f07b8840c1f5af564076e0a8001189b6699b4006298468984001ca6cc90761393853a7185d061a7,
0x2f0763507400689a759054061c64e8e13b5392a1d80c8000c82d0b400998e32a1c070ca71e81c,
0x968be9712b97a5f9b8006217f8721651e56960a844d0e1584f2f9049b800974c296a5c44128310a8,
0x1cd871888700095a582a11343a5a2fa5c4ae5e97e6f001397506b8be6e7354d51e56960a844d0e,
0x1149b83d9c2569be582a14f6d513438a0158be891041904f858a8001496c9b752d673ae3023670,
0x88667002675913a71a05174184fdf54347e20055381fc3c0a71e61c2a269558466cde111036884a8,
0x6f1f5062710013a621c674c181f9f59b8004350f96e6e96c00428c230800439104a4c59b8000d042,
0x9ba041bcde9ce5b52d496ca6e00256960c296e5a96c00370e7245d84e673000f7354721be049c800,
0x5f499661d054a700010e4412831128001496d159452704e547752398bc6b8e4004350f30c5e9c93f,
0x6dc3a0422177c0e03800439104a07017e69118d637db3399de2be670da73000562f9044acf54f55e,
0x2a211858132a0004fd3e812008bd645fc939ce701295d845db0ac0a02c278e1676cce62b5e099d14,
0x4f57d360dd3d580575b1655b975d506d5594e5d40914d03a6f038005797d65d98655525f40080072,
0x2a17f24c0e439104a0c417d599a4466be3b6cde50913f4f5de810ff11070780d62b00e000562f904,
0x1f80e7193a384ed4e4554350f96d3e30e728bd8b51dd303800174186866e154ed3c21c4ea39958c2,
0xc9ca1819e58a6d2a00062984690211803383032001c97323a67e63679a46126d0b5c070c321da71,
0x6a4216f1c65e93a728e13b5274e5d476061349cf240910810f0b5c03ce205757c5362876c0a2a000,
0x63cbc2b0ff001554f82b02a2f901fa0e8ff0004856a205354b8b228028ac000a867d629a99e68da2,
0x8b00a2b011779b8140ac000ac8a1de144ac0013a384ed99939751d82281c6ce696c1b8521af3fd0d,
0x2f44b41d7a0010e440701e0743755000148295480015904811779b814050001478bc286bd590495a,
0x354b48814d4c8ac958c2521af564504a9554f96b0ac0a8be388a00f146210e8e657de007604540be,
0x12d07140001dcb463cde9a4512b8f224cab781fa001472b22f121af0a0ac0010d43c77794002f04a,
0x74d4d2b256309fa4c9486bd591412a4f96b4fe2f8b20403c2b02a218e2280e8513995f781502f8bd,
0x75d6b144ac6c12a521af56850001599a5af521ba4c94f2b0002d0ab3ac952b9e0144004e5d85e97f,
0x2ce139e245fc93191d375c514c96b2b18f566696bdb32945000149569b42b000140e139d7f24dd3,
0x5c1536f90700051439101e059360dd3d5895115465451000be2f44b41c51001e52f04a141d475939,
0x428c2959496b9b26d14f52c114c8f3378a51988d90de08c00a0be288115041d24124741c0dd12400,
0x7d603140ed3c04917858620ab379cd2b85196d4952db21240024c95780510010f2f04a5fc9388051,
0x735496c9b452cde161a478c111400067d629a99e68da26a4332c5ca49dcf0b5c070cff71a0214813,
0x566692e9b41d1497119c4e9c6621c307c74000e73f9397626b1d0003b4f04e9c68081f179c3620ab,
0x461ca9a5b32353a385397626b22a662540071a02174576888d0010d43e5b141e55ad9e6916261118,
0x14e0c41c006ce6b2c8e699a67351bb1f10700184729b32353a385397626b22a663fc00679a458984,
0x969174a8be9712b9765e97d170010e442624a80038539751d80a22f41e645da6638cca2a8343e66c,
0x511ca6cc852c8e678c84750100a1e18bc3699d48002645da1a4fd17525588259c6214400256960c2,
0x40287862f0da675e800254332cda29a91869d599a5566bdb43fd9d41d3a71a0207c5370c4a378a6,
0x68a6a461a756669559af6d0535e9845d99d128de51151825cd62144001ca6cc85234b2399e3211d4,
0x8be0207c5370d7a990e3868ca4fe1f45d4703800520ed4e9c68081f70d4469184235ca510000ccb3,
0x982559840e5a8a812474510e73c139750950ccb368a6a461a756669559af6d1073fd9d284284e9c6,
0x794503b4217193a058002f120488773b4f04e93f71a0407c52179c31be002acde144ae0580005a53,
0x1480067d229a9746a5c48a02d7014d02a2c14400180d2488490016a0cd084326a688b36a41643e5b,
0x751d8184910810f155f612508930512cda214a4b566696bc0c022212a8e33985470c75020009264a,
0x2288b00a14400620ab8ede04fc93800490005543e5b478cf2e81600016725cc085c64e8e13b539,
0x119af6cc2477844124742f856491044f5b95f589360080010e4411f31074000be9712b9765e97c5e,
0x98408679a45890c67d6a725cc6102d70c163b4f08713a71818685a7174769323995a5b92cc256669,
0xf938cc6058007181f085c3809873b2142140e000010099100d9264d8a00c0003a4694e6092255,
0x24757316b7122b5344a002464311e4350f30c490005525dc9354331281661e6470d0c07d647f846,
0x7a2110800071e30bc1b8d493000610810f78e4714a4b4653e8be671281b8d4310be041d0006fdc3,
0xc400465302d8740010b1704a001647c88593074724337960491d3614a4b4653e1de2f1089370c4a,
0x69da80393a384ed4e5d476046126645d8ec38c424604a70c1c78c1b0c53e434740c40024e3586831,
0x5613c4d3b89500256960c296493001949ae691180061c5a728420013c021946958a6119d6915c,
0x31000998ec33c000cd6b869c40bd4d75a378e02b3100095a589651349916304be000fc360ee324a8,
0x3e8d2000335ac77869c4311e3070308c444045af6d06d55d152d94b52500310003102f8b2378e02b,
0x7f1796c552661667b4db0c1698e0cb000a8358982d5101fcf8388cb1fc00394d63e8c7358002d4bb,
0x251a1df4cc27758a13f0003e85644d4032d9b6a96632c004c51a50da032cfa000d50581600201,
0x500ff0003e77c277594d285af7115a3f00032cb7958b60e0b84d4fc6bd5a711d50f94d759df09ccb,
0x2dcfa41d7d6e5b104952785ed044b70013b5011341c002de560e0fc7555a6d157529022dc00655d0,
0x17d828dd529b26d011531ed3e80041cc21597d7aa0a049e17a41160ded6c55232c009517932cff,
0x3e8562610a45daf6d0686b166828df5289c7b2380bcb70001256de16f811531ad45c004ed40428ff,
0x42a54958383f1e17555a595b4560da0dd1e070301163d114008866706a2f478002de604426132cff,
0x11400651a562976570e3461a76a1561d13e311c97321b085bc1fc162d17b206017f0b71cd8916d13,
0x38d5c058ca2a9184c1599a5af4fa50311c97324f180219360c14915284a67580a0ae218e0b227500,
0x158688a95e37e0a5294c7b1e10411f000b3629944780042c4a180ec2dc00701383853633c452cda2,
0x47c001cc5b429260011047ca83e8ff47c0026056358ff45daf6d02547d1f0021a86c33490003e898,
0x42930001943b1845d99d5711869da85592447cc24c11032c562a11f00126188a84c00047d262a0d2,
0x4f5b952000434741d0005314a36d44000c24d55e8294c528db500007062653135000ee3617d4f542,
0x6d995528d2000d63498c3b9426d995528990005b188ee361302190e7c899218003085b188d63b98c,
0x5a4001ec0c88506000b22bd062bc00114404de0156c00349425150447247114524dd157f44050800,
0x66e0a59989000ed3e4b452000520bb2190a26473625422d4af41a015a50f470c55080091d373b445,
0x4181c2c940784068f98d5ed05875515a40043d1c956562e9484fd88836056018954dcd874b463000,
0x57a0a5114a785ec041440016913456835f64fced384162d08143d8c0010a632475a4528051503040,
0x8c4060c2056254a91c524555b8f98d5ee1d415515280043d1c956562e84754e1d52800220e289d3d,
0x32ced384167d8b42050f32c00528fa4c1694ecfa0018c3589860df61ec0c4181c2c9d85110a501e1,
0x1491556ced3c2184fd4d54554814eb3d17b595da0880043e5524cba520ae895005614a0004d8353f,
0x3e8c232cd64c09860df61ec0c03506070b27608838a274f44f579b180e0a548db585eb08a2452a47,
0x216f1c6108e32ddc047c609a8aa445ca69d569a5596bdb4611760c99d730745065093e4d50910,
0x3b1cf5edfe2a9596bd767dd062041c35dce595d57695132c00058e4058003b4e133de54f84a310c4,
0x2ca3778c2f36c0091ccb3b4e133cc4808858524d565af1486d454db001414e1c07d01f129bc71813,
0x36c006755c4607455a504fe4f058db43de59558b3b5ce24d412e8473ede19a5596d14b524e84013e,
0x880038e1a36d8429d9472a6a15d181d269565af4fdb30b0b2419f71e6210da31239cf504ed384cf,
0x650217266a8091855a69565af6d17a36c0098261089c90ccdb61c42652029a91855a69565af6d17a,
0x3856b1dc6d33d367544a7017b8b223028fa001943b1840399d129c0571381d13f310c400187109c6,
0x1947286032c0067445114000ce1a3126a565af1d13f058fa505387004a2ddcf32d9d610c4000ed,
0x449152f822000c4724212ddc67013832d846755c1d25093c454fe1b1824d149152f845000ed11445,
0x508005ac6d76e2c6211f0003611106886011e4c400087241d811400479a208a539524736ce311649,
0x5ac6d33d367545c7017b1f623528004ddc24e0c48c41c2390673e010b4798840a47cf08714953d15,
0x29d42000ed384cf4d87d88c7e688e3058457254a528000b45c73d69001414e1c073c5c56c003b4e1,
0x725fd1148038d1f0002c5091f1751f000f08714f525155e80047d6b1b40b756295ed1f001a238d42,
0x3e4457258b5ac6d754f70007e175bc5080056d1f47c007188d1741869c8d0014a4fd376edc55e91f,
0x9ad428c5a21105729c7a419f7108003dd7a6214a3dc0038ce65095b0016b1b5d5528003dced508e3,
0x6119472962460749a5596bdb46cca56e9697008d1091f94e6043e55984932e95b115c90b0f7505cf,
0x2048143362400058973b4d73ecc856c003dd94695846755c3dc0058a6a679a2478f700022679a4,
0x466761c0091a539810c92049426559856424e496253f6318770c5c3bd57225678c089000ec56d8c,
0x63c000b00c61d8d3c16325c6787dd55f0da52de18c410071e363c00561496721f6098d001b26d236,
0x71d8264c0004839784f004558525e3720ab648006c9b461c0761c000cd8f6bc120e5e13c00763587,
0x5911808924558356313f425124e0b64de0163dc906187649af095933c16325c678a489001585259c,
0x6bc251012e0f1d6279df041e3070308c444414ae52e108741f2b80022576990ec38c5c215c070df2,
0x534ae0018f7f0330b1fb0e17b785cb5254b8f2420702f78d92000810322363c004ddc27160120439,
0x72e0f62075840ae000ae058e14d9926bc120e55a785fc710110cd4952de37ec2f5ee41909d50add6,
0x7c8132b9bf70d3707c431d5bc730163860f0e136525477863352c2e400440da210b8002b8ed3c149,
0x252535d60f1920001f10c756f1cc8cd7b5ad47670ae0010944a4792452559572da4d4b24e59189,
0x148b69364e93e5059251625f24fc13058ed385484d93e2b9c0841924b83c75a2c5555a6bdfc63cae,
0x7000a88c810f9fc8906d6d42a0a6385540007c756f1cc8dc3e1b5b50a624554000890b70c2200249,
0x2d16443df291cae04d15555c48416b7307564800491895912400097089646253f385364f94d75955,
0x582243cc32d0fb30c0091a5398248126559864e24e4d1499b00176990ec38c2e4913f630163b422,
0x700430013f059aa2d1d02b915555c48416b730752b800505387d1d0000ed3ecd7321aa001094fd8c,
0x4dcae0013f2b98c2b8009244355555001c07d07577800649b48d98756a014dce171147554000d443,
0x66d76990ec38d2430e472b8229398c9353f1491203800591f204dde4e1922b9129255510d873b601,
0x9345244915224163b4fa25c407d8220013f4de0d8057f1023e22400651a56a18a6119d691a703889,
0x6be4d0fd069392e2c8406ccf0611490ba18088003b4d02b8004610b089ca70043565af9397699138,
0xb8000896a591c973189085c61d5c070d381e8727cdf27f0e304caa2b93f44a49148b610e6956587,
0x86918108e31ec439a55961daf2a80c4182c9b2232ca310b93f058fa08800448b6634f04008152e1f,
0x6885a15c7a38c4529dc97dc2c41a311102e0011e689a70885c21460701c3726024e07a0cd6a169f7,
0x71a057f13f4dce3448a792669565af6cd063101c0c23111000461ca5a446701c39a5596bd42235b3,
0x6ea3853d687104400022679a46102e5a9c973075701c34e0441f8769c422001a269c7a590ae15018,
0x6e92e884fe53c71710445611211000925b0495152e45c0008d1685a00269565af6ccfe285d62942b,
0x924b69a5596d0fe6cd5852445721d162044000e13b4cf4d8721685c9a5596bdb46cce6474a52b4ca,
0x6d0fe6cd58524457457b621c77201f1c4002cd8a1d99e692710b5c070c804e0444ddfd1c93f38112,
0x9987100071384ed33d361c9bf70c2d69060172696cce92c85c001374fdbf71512152492d8e09a559,
0x2c836884360005c611769919d691f2180131c53f44a49148b69a5596d24d3fa4e5261e17000384ed,
0x7c2d6f1a44de492da69565566d0e62a836058e4991366cce92c8440017b0e1cb7854b524e840136,
0x73db3728d47602d690b21151e2a9063a5a21e4847dc5c0016a725cc111a25920517138505c070912,
0x59767c97b259f71d1062041e738d7595d5769510d8005042d69112478aa2d9a23e5560d83600264,
0x4bcb51a8c13d474001105007400138701c207dbc7193717036731f473c3262984675a4689a704caa,
0x985e177d5118dda1d0864404d3593060c88510e289d3d5c15e6c60a3d1521d0003090a1d0bb264af,
0x76074448522da4d3f8607258d0cc3f0013f86a196260d0cdc95fc8793452454be2244095260019cd,
0x3f98d1ec006911e2a8b2688c478d56784101d00062984675a4689a72a9565da011ec0d0fc0c4181c,
0xfdcf6cdca29445725ba1d02d1ed9e5e91f58c67449d52d9883f9c85243f0011e0cda78693f448b6,
0x398360fe6473dca1691e688db6fdc307c5c718220019e6905a70c2d168001c5376edbf709c510a4e,
0x731c31d444000e62a87441a211e4365a9647f03f000db70c1f171c60d80091c22111189a5596bdb4,
0x8883a0e8009a5596bdb46ccb21f03f0fc00460db6fe69565af398360d8001104a36dc3170005a854,
0x6fdc3815410b53f384ed4f83f6c03b0e9678e02b1b1d63a8a06bd5a6f62d53436001b3398b22a8e9,
0x795f77c84762dce35c0c419e152d6507a250fc005a964732055053f1c43a00264170365a964151cc,
0x85933f8f039cca0fc0083a194fc710589611c002ddc90ce1a4fc710594173e0e611766749604d0f,
0x39cca4b864285d68900b170002803c758470003a46269565566bdb40fdc310847504714fe1a0cdc9,
0xc80017016384ed608973294a725f6180214192e64cb229900170004fe1a8343372460085bc64cf0,
0xce1a4fc166094a35c32739491d1846755d755513a13e51e330c800729b3214b27dd061d0000c8cb,
0x7594d0c80011d064512e2ca69565b4299934004300118129c070e69564436bdb41e84211c5c505cc,
0x38caa0fc325a964725cc81460085411d5c04fce13b47a058ca2d1fc43d8210daf5655a451bd7543c,
0x11c0d419144b8309a4a18e1ba890290b8005655a6c1d50f1d65343f000761fa710d800479a269c36,
0x725cc50475701c30d9a269d641107a061bc814e37c9fc4fca7214e13b4164f8ca25d0f62dd10fdaf,
0x8e13e39d49561bd0d8009a5b3294450d90f19d634b9bd3294939c36000ba620fe74d490d8000b96a,
0x6d159569b06ddbd294a07596752c2b8e13e39dd73ad883310f3cd7c0d8000d9b0294a0759b30ad67,
0x36870f0525ae6c9b453d4b565b06dca5281d659c2b8e13e3accc3cc6f5950f7557c0d8000d9b2,
0x4c04480216061c613c5b3c50482d541100034d8019645110003090a471535c9be10c006097f8003f,
0x8441812e003d580195466c4180013b16d7d82df03d55411c000fe437542b8e06b89043966574a056,
0x6dd4b59cb0060eb4f9478c818000cc1110f6206f90dd53cc2b10c458e2591ae57891281593011dc6,
0x110e74f8ca3f9678e02b7594d7562c620180014953db27554b6210f0fd7c378440021c3c17a6c94f,
0x5684439cca534fe75567622388b02b0e8000e871689a64fc7681671200366bdb5565b00f418569bd,
0x62c3a000366bdb5565b00f43b8906b0e9bd8715a0d8000e8f05e9b21114b595685c4f38e06c0e800,
0x26959db08e03b0add68b54d12800569652b1af368fe2994b9a52e6e0a511c006f5d3595633550f,
0x3b53e1297411c360001815072169a269a051da71201fd0d8e13b53e3283a11c4a3f9496d1b756418,
0x43c470003611c4439d3e536387542b6222c0d800524446b844001713d8474f9473c23252447000e1,
0x70c18398e09a56715072169b0689a6814769c4800f5fd0ee240d9bd5c5d311ced0e8180021c62163,
0x61187296973dc39a5596bdb416941108e66cc71114a57253f6ea0d5e97f528180016a725cc5042d,
0x6997c3c8d5338320013f5fc3f802290942e0015858cf00880008a53981099566124c32679a46102e,
0x725cc1805a679a424d41612499a5596bdb46cc4538c76174226f5493c0677542e0c96415dfe03800,
0x1c98e822001855f10f0600000402645966666500c313dc0e0624694e60432481259b426559856a,
0x18354ce62d220896a0ccb17292773c2d7002e369496b9b26d14f044510c40052d518d22c0ac2e,
0xbde8034000896a52833795af2c5599adb03f8c00d80091a4708a491de69564b66bcd92946d4c832,
0x70234028118a036000d90da48925596bca51b5c9731f6084206f02d0adc30340c8e2248a06f81429,
0x13e0c8317554d545d6768369a5596d1493680d03400926480896a1dd4a0cdaf444b149dcf0b42b,
0x5ec3a001d5545da4008e0c40058a6a679a3689a90350991a4708a495aa69564b66d12c525273f80d,
0xda1a52c904310a5ae55c31001bc88c1f7000a75a2c5343f001785f9f80ec00805f75e0216f016,
0x6b8420024691d365da497ccb6559640ecec490165203f5ec38754fc535510fa2477c315254f6b831,
0x1bdc9731af6d2050802d0adc3095578e02f890297b9e829047001767cc3b1bcec56d0f114005254f,
0x3684592249558473bd5757ddc1240011d2243cc619daf3a8127841120e288cc0a7002d11c001dc48,
0x651a56ad5c675a168d810c5094f849128b4614d50340043d82638d548845128007554d545d676842,
0x651ab5d83b490162d03f5ec3e205da892010a8098e0296d46d7241a082210240094e550c40051c0d,
0x6796a0cc771b5af6d4b10fd5953dca6c1272e43d33cfe890a202400651a5605a15702a001a29a95c,
0x7b80d0283c02e2179c0f6d01012c00701f40b40d0000d449154f8be5355175031919360242a58822,
0x4405122cc24294c6fa075b054001ad7bd6114400238857b9f70804f0011123885139f705c207895f,
0x49a614405122cc24294c6fa075b01d0002d0adc070e381fc2f2744f830217246e852603fd2607261,
0x1680015dac6b4a315c005bd617c50222ca35b11642a56950570020c42dc070c210747f1ba14980ff,
0x952561680015c5a15c005bd61408681596c4590a95a54158001699860d8637c5a0008b28d978a983,
0x748e2144e13df7034100bc217187f77e2b16856542545e656791b14686a0400015857158003fd07,
0x8e010001c97dc33065c00280b8840f6bdb40902c55de2776380401d00020079c37dc1c2161407000,
0x5c91789dd57c107302d7000a0f2214c80f6bcc6150da040000ce0c1380d0280b8840f6bdb40b010,
0xed643b15b4901638cb40fc815ee0176c1c04249148b6931321383c03410001194fa2f12d5607421,
0x489201dc1e001478bd3e4358c155c90a1af1201c5d83b0740092122148bc9301c0024691d365d9f3,
0x16e623e0e56193d539950fc002f08a481343a964625fe07c5f70c5b988e531c3f001f30ed64420bc,
0x1f17dc31ce623b8e56193d655b15384b000771605e80910438bf1e12b0fd08591897f81f17dc3,
0x7a0298b80b095af88c05014006f1fe065c070c0b0be2e7a02913c004410e1e04b7f819165c34a84b,
0x7265a35433079760fd22638c62f1db3aa06421646249b12c5e4fa2f8e1673bca413c1f701c30282f,
0x58809000e17100902139751d8651a56ac2a5355c675a168c1094c3198261076569625b3098c25c55,
0x740046d085b98e6f5d554442764da4f947318493a8ed26cc88e0ef59c1000001008030399f679ab,
0x922495581d3bc1e58c051dc97488d53201e000ed35cc848901615ce52442771d55801e0015f55ddc,
0x1403f0010924d3f9241e5590f7941d3b4d73bcc86150173949109dc754155a230054005d83b0ec00,
0x12c0062058670de5444b001104a85912400072491485055a4c58c1d014ef4e8858081c0025b43de5,
0x62058734de54415001225b98e721d74e54d7504f001630153a4fe021245e12d227218e75d39535d4,
0x794150013c0fd3a63049002148088507000920154f03f14c1c95a5830a5a12ced4e93f808491784f,
0x35c450010f794ed35c411146f921fe9241d3bcc82151b0700007c2170c150ecec070494253f56daa,
0x718c0ee480781092556074ef2144e7f80d115221296e6f5d5545d97694d7582002a28028001dc6f,
0x718210fe022f0854892040c77054003b5e50156304000055c60293c4e8ed7940558c0a0010924d3f,
0x77160070005b98e6f5d51081e001631ddbd4898e755d7109514f947535d6369da11c1c0013c0413a,
0x43de5620f073442525ae6d1d5770125a02377c2775a430982c8e00a0001c3c01e4898873442525d5,
0x3cc100026a5719d685a36502a029248117e0ed64921080550924e495581d3bc4e7fd410b5c30401c,
0x109496c9d552d8b37815001586c9b40455992511921272c5cf6c1b70b5c357d73620ab781cd1994b,
0x52ce84f9478cc23000b1729cf49c1c0013f8106f37015560106d141566494464849cb173c10001bd,
0x8200c0984211d102f56f3093508c004983f11c004290e2f44200078314fd0fc004d12148cc509800,
0x440bd5bc4330a087380c242314d43f000730fc3f001cf1188f71a3120c236f5da52c230016d56023,
0x9210892669565af6d0d90b023605f50fdbd755517653e51d4d75a3327c0b019df08c005b4261083f,
0x3642c8e0a52382f73de8604297d62402c100013c0200800093040ed114d750589105852a5c070c1c,
0x19df08c001dc23040ed114d750589614a9575c070c1c6f5d59210854649765da9a5596bd3e535d6,
0x8c003b4d7504920615d0700d6f5d59210854463925d976a694f947535d6366332388273d817d40b,
0xd8290024848a499a5596bdb43654a524cd060da0a40008d6b015410724848a49339596bcd552818,
0x6dc66231c67801b0b8006f4440b8005adbd0a41c5042d70c4439d3e51c2e36818529d56bd4d75959,
0x755517688e73e195f80a000b1071ca5042d70d273c02e575585b9605a1b26d2208c14b045593cdb0,
0x689a56a5625a9a30210924c1043c234fc290ba48421229256e9a5596d1bd365493c0dc5049206203,
0x1bd88055cd5b443098422f51031470188f50540043d220781800022651a50a9245703b040000cc0a,
0x801e0006f620b4378cd298f275558078003c015565b4561496f415001946955c5919d4202d70c18,
0x39dbd7554d758676bc2702c1277c18001629aa69565af6d1f66a4d90302d70c1e43d225b8cd89628,
0x541e651a5571645599d68c1d4202d700ef214181bcb4121af37a120914b774100010f4881858d8e,
0x5fa1710e5995c1548c5b188d83b9864f5b905400108bd440c516c623e0d8324150013f6241092249,
0x6b1c18995203000966570605b189303b9e64f4180011048cbd06000651a50a95c675a35202d70d63,
0xed630590f2d00c002489256d55d2246cfe1381558a6a68df66a4d90302d70c8e0610a471455c8c5,
0x7180c4f13a020ed694051855c68d0f58c0a0010924d41040ed0155a6bdb45600c089946942a571a3,
0x6d16d55e4c63d582148e7dd002440c000010099165999994030399f026530c6609840a725cc085bc,
0x7b87d8840f6bc1095179959b96c468469295c873271ad02000499101448b2710a0400056a49149af,
0x3b124058e3031194f96b595c97322f0842005c916f1c60b5c070de2368811fd5f5a20116a358e01b,
0x99165999994030399f0240a91a474f0089a1946942a384ed5d95c675a168d394d9d8015f30ed63,
0x5a14f8e2108543013895601113090a5589c45dad349b67716104000284a6758da0ad688e00c00001,
0x7182d505c070ce14f87f169264400c6bdb5040da546108544e25580444c255917349b67709403000,
0x5719d685a36502a0ed763b12438df34fd6456c162d00c01538741c01390b030005956b725cc085bc,
0x6d4b107159049ca0b541701b049dc8014b953d514dd3f714da6243d20069805df5dc049100c0026a,
0x2ddf04800564126c0b90f4a5281d63cc275dddf9100404000031a2695a9588220cd6a5ac771b5af,
0x499a721880480053d516d410048de5ec3e75e3e535d60100609ddf048001a57775e3e535d601006
]

private def ch_5_1 : List Nat := [
0x491aa4fc15001a2695a9588220cd6a2c41c7282d505c070d273b4f04dd3f6edc562480805f9130e0,
0x6bc2c8e028751d621c2702e24190048f97b3795184e1804c0400004019df010009a95c6502a0ecec,
0x70d273b4f04dd3f6edc55a18920165805f9130e0011596c0b90194f545b504004001cd8818801800,
0x6666500c0e67c0902a4602115448be952609840c055a2695a904962089a30cd6a2c41c7282d505c0,
0x1c3403e2101c007357f6221002c0058a6a089596d1a26a4335a9491f81c0182d018000040264596,
0x71406651a50a9035d95c054357ce010edf8590e34b04e01d585259a02d7b07dc7018006c9b48d811,
0x91c08012492d8064e1c07093702d629a822689a90cd6a0b41c01800650fb5e00b000ed3c1376fdc2,
0x5719d7ccec035641390b0300058a6a089a26a4335a82d0700b00001009916666500c0e67c0902a46,
0xb41942dcc0e96b0b1cb52d008f08e03400004026459900c0e67c0902a46701c202d946942a5d978,
0x7740d70c0f298374ca230f1d60e09e77c0d000da401651f52c88c85239d85edf706a3c8843003c00,
0xd14c5331a011000a8358b5040005bd61408685d53303c0038548014164d95a6bdb463c2509158,
0x4992d44cb80400004c114400f26068359ac3fc13000a804894269104c51a2e01300102374f132412,
0x7a91a6e5a0599906b1cb5494b6b6420c012001d58a58807d328b03c0580058d7f754150001016c73,
0x238070001303ca8358112611003c0004a60440ff9840f13580704c26614c03c0004412251312e143,
0x490e30d40d4dd3f6edbf716017e12c0e48101daf09424101e277414040150595803d8872d4b4163f,
0x645966666500c0e67c0902a4691c08012492d80603138651a50a97657156675a168df30ec1d590ec,
0x924b60180c4e00758a6a08a695640b6d1c3688320cd6a4b0b149cfe56149015d2721880040000402,
0x10099165999994030399f0240a91a4702004
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 560 85 0x2000000000001b40000000006b7f8000000000bb7f200000000000000000000000001000200000000221000020000200000000000060000000020000400010c100040070005800000000000000000000000000000000000001100000000000000000000110300000100203000042010010000002000002000000002000002000000000000400000002220004006004020044200000000040000620020008000c0000040000a00001c480180401361080e84000200000000000000000000000000114011000000000040000001100000040000000400110010830010090c0000000002020024a220002082824051c00000000000404000000caa36a00000000000a08a62ad000000004000100000000004144447156804d0112028023000808004177777635302410092c17773777310208000219999980020020821989988888000400492010c92012c92c30e97f767f000000008648608658648000200040048203b9b1bbb33b3000000000000000000000000000000000000000080000000000000000002000010000000000000000000000092000000000010400010002430cba0120b0c12dc4405d84c40c04104c84000095010180800980800c44d455440004000080c144040445840514598040005980401809dc04141d9cd414198d440048cc04044088c40042be57f30ffbaac97d46187
      ((0, Nat.shiftLeft 1 123) :: (0, Nat.shiftLeft 1 122) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 122 (fun hT_122_0 => (split_var 130 (fun hT_130_0 => checkRef_sound leaf_0_ok a hT_130_0) (fun hF_130_1 => (split_var 132 (fun hT_132_1 => checkRef_sound leaf_1_ok a hT_132_1) (fun hF_132_2 => checkRef_sound leaf_2_ok a hF_132_2) hF_130_1)) hT_122_0)) (fun hF_122_3 => (split_var 123 (fun hT_123_3 => (split_var 128 (fun hT_128_3 => checkRef_sound leaf_3_ok a hT_128_3) (fun hF_128_4 => checkRef_sound leaf_4_ok a hF_128_4) hT_123_3)) (fun hF_123_5 => checkRef_sound leaf_5_ok a hF_123_5) hF_122_3)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
