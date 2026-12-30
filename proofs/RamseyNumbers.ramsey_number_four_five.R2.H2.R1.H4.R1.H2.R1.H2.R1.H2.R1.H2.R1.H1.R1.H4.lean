import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((1581345, 25, 37, 26, 70), [(128, true), (123, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x615f5a10005e5817ca83002689a59c9ae1b875590ddb75c68139979605f2a08005f16f73dd10da81,
0x7b57e400622a9c27382a6f4166961e84155a1c00a14e96158c70e8600179605877b685002833a57e,
0xa1681a20e36158c70e8200045141eea200086e1da0681002845668649d76398f75e5816c1b45cdcb,
0x864c0016d1a61c548f48bd925f514a28005f98c6d1f95e450382890028299a63a1d7c5bdcf5d527,
0x985550edb16d5684524c5f48f5b4698ca235496800168365e83d03354a235a0004510a105529464c,
0x302895a17961db0749f6140f23f56d2e0ba246275a0003b0e05c5b7674bf6f5d31c0c30e5c872e4b,
0x81c8555c13d17d5ee1a74832062168a98004a0d748005f16fa05cf7459c0e1759a26698d2149189,
0xedba76e550240a8e222095cb0e0247465a0601f929ce0ac0b89d130016d2e15f89e1c9280c549ce,
0x68d986946a581bb591c2715d23c8f71c9765c5b76e2161c03725e1b879557058e5f58044e1a8357b,
0x6dd713dd6d5aa1f74800491135f9b16d0c85e4ec5c4c76dd13000e94017961db06c9b42e9bd7d9ed,
0x3e4ba591bd709a50940c93e1e0fd5576dc13d17b5a000a09687492144d130026399a686721b87437,
0x59156709c887820031ce748004651d5d8e63dd7961db06c9b45cdc772ded1d9a36617e549ce6ed00,
0x6966d7c159a24003dd6c73152435996ed64559c272025082387380c87a200e5b7065e8000ba68dbb,
0x6c9f67b5985826e749e85a9ca732285596c101160fddb01a896721b874377ac2c0da397480053a6a,
0x7fdf95e56039a6e5b1cc5a8f52903e7223809dd004db731c396f6890dd9c86dd2000e94017961db0,
0xc9eb0021b875a55414e565ee581512b8ad6e8f90f1b667de80016832a63999d25f98c6c5b470dc5,
0x268656da5a051d0086608acad40c007e5f80ca89001e85399c7a000695a87c1065648e53d607e5f8,
0x86de80017e6c5b47fd79650e640d765b1cc5496a3d5eb7a0c8418f2662895814f545597c1f57d1a6,
0x434f7239765b1f1096387a1ee7ddf65641b6e01653c1273963081c184d867c4005802d6dd51064ae,
0x86d6096951968005d8f75a97371e60000ae3ad9a171ce968002e9a36f5bb69556721ca879525a8f9,
0x3a5005e5b06c9987c660969a56f5f05654f581f60a9f70f88e729525a90d7c4005414e5659c7b9f2,
0x6f222559c80ea8b001b06c9b476df66897e0a8eb7dc8f0fdcc231145496a2390d968007492132903,
0x3071474299b11048f91dd65547b0b8f492d5ea3000a2df80c1c57dc746c43e10647a2c0066440,
0x58dc87dc39231d6a3000695a86f61d9699c5e5945350641ceb2d1ba2b87fa31f866440986220e999,
0xa31b27e179650307150729c326c4eb23dd60e6612d14d6721b87437a3400660408a1525a8f942955,
0x7d82a7de9072a280228d001525a90da40005e59441a8f001b27e179650307150641ca7a3800301a9,
0xa39986c9f85e5943b1075b1cc29dc55496a58d0aa4400a3e90731db5b03f45a8e0028da3998a3db0,
0x7055558dc8709c591c25298888e2940017d62df9a4c00661b27e1796510729dc57e5635f5c1a4800,
0x1003f8a0f954a910014f66550a3691a4a946c9db102285496a3e50a231637de8d00179651073ae93,
0xb9047583fa3400a3a915e59441ceb2203f2ba3e759510d9baa5293085c772c3a54a34a54006c9db,
0x396970029229dc50c296001005f16ba35839ae379a99c86e1d0dc236963d9256ca55986c9f85e594,
0xa56950014f5466b2ba6a86d9ca60006a1986c9f85e59441e9653d519ae6a6719f6da1b2d9ba2b8ad,
0x5e594a3ce941ceb5f16ba6295695bd8759c534ae2d28ba5400a50c45414e60d9c86e1d0dc238f649,
0x15a9b0019c53a6a9adf15acc08ddd103a9a0008e0f9caa4299001a56f61d9699c5f26a7c66b96800,
0x53d51a626b3acf99a99a549c7738a8a340058dc15f5863a0eb6217ba3a91a6a1b0dc232b9b78e14d,
0x6668b664007da5a61ce95f16b6268ea6a378e61b08a950028da5e956c1b26d1f696a997dc2a6f69b,
0x60c229b61b9a99c66400a55796528f3a4eb41d7c5ad898de3960c2286d9ca694d9a9a56f4b49b66e,
0x5496a42955720b15359c86e1d880376dc96a2c00a35996a1986c9f85e5943a5075ad89a5a378e66e,
0x535898de390d9d1758470fc8f731ff5488c3d295001ee565995f9b16d1ffa25946628f3ae9910228,
0x74a86748005f16b626378e43674447a58e53d9946c95210228a5800a54ff5549688296000372b951,
0x7323d548473d15525a2011c00a457965104a5c006c998a44f973152a44007496b626968e575a5800,
0x26a378f5890b1517441886cad6e8277d63e5f84141e91001f1a1284001765d5cf8e42c75a971283f,
0x8e54e0b07977a9a38d791d9d511c005f8c86c69a0015153696a5800a46975e5945d96c3ace5661f4,
0x5d54d18c609586a38cfd5e5b26d1db2388f7ccff56c47001e88e2565b2560021b0dcae6de965d447,
0x6714e5346a18de88e060000372ba956dd4d3a04a26a3d18000a44476714e6a4c0a69d1062378e583,
0x7d179650ec381765b1cc548603d89a8de3d6242c545d10621b2b5ba09df58f97e1050711c001821b,
0x859f4662560002d065b77a0005e5b0754761800098a6354e65659ee7c160696845f16b11e8e661b2,
0x493405113cf0124004a140340d00006b13cf0a100018c3f76dd66503b6d5075f5c18b82a0c012,
0x56c255ce469590b41152651806c1d57045c0ce2e87049124004691e4e8d635800125224946fa1049,
0x38e9a4e800671e84b196a1e835f17560dba3b1cf6a4c0a68816d818950e392e441e4277122b805f5,
0x12c81c42108004853f54c4986c794e979a0d816c196800764b135738ae668eb67c656d849000ec,
0xa15876c1b47b5a31d97e738fd2e842181bb3dd647097372d5b095c19757d608ff124005f17518060,
0x6055c561c27b64805a1e555c13d1829740061d64709c580a0756c327061a62e56001601246a4e979,
0x1a5125ee6592c9959c9915386c794e979181b06d0f768c765f97371dcb6edce3f5521f59a95921,
0x6712ca58005f1755bdcfa54000a9c2a0d1da117c5d56f73e91000f74017372c62a1000180ba40283,
0x7397371d58059529221e554ee3d1a5609c1a5800a54f7401735b5c772caa549ce24629879553b9a5,
0x4b0cb5256370584608ffa700035a75a6c00995796c1b4991ed5fa916f6964746068c763de84709bb,
0x55d633d1c13b9885659c7ea2a8a6246199f0ddb73ac1b12a44a7000695a86fd8f611493f163a7400,
0xa711da79a8a75bd0c2020a9fd564df6fe1861a180012c530cba78001f5bda6d6da752ca70cb92149,
0x5255b09dc362cfca70003dd7371dcb8618570dc48055b564ee6f8fc5498f62d3f8600040284709c4,
0x695bd7ea00805fd0a1b609da20a9c2132493ac123e8215b62b8a4ae67129a74003c5bf55d8f92249,
0x924fa775570856d8ae9f4b19c8a416049c2a7c006a1a53e5fd2b8b84a6266729f0011da79a8a7159,
0x32d9f6d949204fa5cdcba815b094ee925578600070a4858d573baa0001597ea00804286d82713014,
0x5555e3f1352ae9d0029c6a12c67db62051da7a9c00181a5a729d2185d5836ea9da6d6fa7e9c6a12c,
0xb41fd07779a2a840086e1d1e69f0029c996959911d205b6a74f16a19f4b29c00157549c772a36,
0x6d96f131fc0c1c50c81e76aa200265a5664475533029a4ea9f6712c4a5a8352a13ada26d5de0eea1,
0x3e4ae2d063926a40f1b68ac4c085c37f032a94006d5fe6898541ea4001575495e8daa30029b30081,
0x874048e6a66d8660f1fc7faa40b84e76aa50004c7f0300b9c50c81e76aa6002684a66733e64526a3,
0x7f2a60c8c870ce309c799262b086a6001da079c37144e58e1aa98006a1a56f6a24756f73ea5670cb,
0xa7000860ec3997560dbaa71597baa19ca74a952ca991d35a75860005be9e32cc0206a26d9bd5244c,
0x60dba8e6a53c5bf37d5271dca621a26d63b554ff085c31d2a6001a567153876a50026fa6e719d272,
0x3f1756e883a9c00a991da7265992a53c4df549c7689b55ccfa3dcc05d5ba7783ba980098a605ad75,
0x695bdaa4ec39aa16e975aa8005e5b06d2835faa9000603b2a1aa0003c4df549c7729a26d573554f7,
0xab000651a26c2ab0012fa99194aa6298e65a98005daa64a66aaaa6298e6599ea60011da70d44e2a7,
0xac00072c3a1f6afabc0071e2b5a85e3beaf0002708649ab8006d5de0eead001194aa6298ea599a6a,
0x54d7560d6b6ea1dabd73ab8fa8f881310ef17a2222ab03a2143658141eb100041221b18f43b6dc0f,
0xd5d688c8f549ff230f4428d9ad4008fab0ad0003a107366b30026298ea599a6aac8004b69c98a60,
0x3213a980054ea588ab56c4415f48f965d6554398b81284c0c79c1e835ef58008809f70aab60003b,
0x204c03129a6d97560d7c6e85e56aad8ad73ab9c3712b32d2b6481181d1b16705a23de77583989412,
0x322902e4909423896b10004c199b619800a9aab37ceb695966f5f0ab176ac6b2476a93b0e64e9a9,
0x97c003ea5f6825f00173ad8f784d835beae70dc416ab1776b800127504cdadc005d973198faad800,
0x92e4397cf73996d562266e4bc6c5b523da3792430016f6265f5b558898bc6c5b57688f790c02e0ec,
0x84e14614143f4917741014a44148002d2934619c9a666add76ae1cb0e8396d9b78d22b2605657823,
0x1735b5cb0e8396d9b78ac23178ae4619c15a29148ec398e3199835bd85265c484dddac45200181,
0x488d0340009e6784953d3493d002b1771d70801f9241108e2507c0072c3a8ac5e3bce3189c46165f,
0x3dc6660d6f5d69584e72606749f27d97eae70dc407d9c1151838d8c3413d9da7e46d1f4e4d514800,
0x616ae0a1b60c01e70900041dd5719b6e53d00118add3900183ab9c38518c604e3accd500176148fa,
0x7119b61414401d82aa43002433a05249d391fcae6dd714f5cb8ac3a14800354e66058784e1480a03,
0xae0005d9755ccf797c0072c3a0e5b66de2b5c4232b822461399259c5d4f73996d561818a5b984c12,
0x3e25ae8003a2141edda07413912b9002863998780a030c8306c5b57098c400ba571ec7907b23ce8,
0x1d1b138c8f569bc681a96d9e40e17c746bc001c580c2aaec006058780a030c83070ab929a4409411,
0x90e5f49d391fcae6dd71ae1835bd89ae8ecaf58caf0e3acc52001c3aed85778e33015a7aabd0018c,
0xf6394e5da0b86c835390003b321b703e498f43f7915c560ef4e40098a6f9e920992719ed60149ba,
0x7bd60a4c068a1528d0f45cd55720ef18939000320c1b17688f0b8c09183909462792493bd5890c00,
0x82c9c709600c202ae000380e3615c37118c4d976198e660d6f5d5ba73cb76d8994e4e82d2b490e0d,
0x4785f0011a478771c47c39c7c001d1774386d814af000a4c8f790391fcc28baba000664d98c61cfd,
0x7b0386d9e1050087622888a909bc239264417c7c164ce45d42510801f0004a12217c5d3c0f33144d,
0x46c004691e9f91b47d3b35cd7000593385745ebe000391fcc2721cb8b93d6e9885ed906f19baf16f,
0x7900f0fdcc8f6385aa6f9e83d9c67b9ca7c9f4d746db60a1ba0e1ec7456f1f000af9221184d3310f,
0x4d98782d60808320c1b16d5c27dcba1215cae8e88507c60c0e6e59b774146d8240a1ba1f0001f1b7,
0x9ca749f27d35e7647c2a61db5778d09e678494751bcfe4059e250c1719175e07c0020b8096047c00,
0x5f5b135e769e1251d6065c97845da194a502207c000fd1f2b671dcb5aa6f9e839189b770a719ec30,
0xae0fa5b47c6158c712144dab671dcb5496a9be7a0e839095b66dcd09c67b8ae799c8ae9d27c8b27d,
0x8b27d35e769e1251bd3b678949424e0fd55790f45617b9200e089cf1f0003f8f03250f384d84ec00,
0xc0fd47d870a9b54d866ad9c772cfa5496a9be7a0e8391887d6dd6d342719ee2b03e799c8ae9d27c,
0x1650f6784697852001ec7456f9f800784088a2225a82250aae2bdbc9799b24ddd978001f1c371585,
0x6c5b58b8fd5f4ba5709b3a2145ed8891a7e0e1e1022288896a9be7a08a719ee499c85f9f27d35cce,
0xa9513874454e58184c7c5d9716ddb84d8391fcc2721cb131873ca0b47d600c1c2715f70498c0c81e,
0x870fc24ab7002629926400129528cd4e40037ceb1fd29a96b79887c002ab37ceb695966f5f014953,
0x729a26d636554fc1d1c3085baade5f4e5364e4009a269ae8009a59a99e64a955271dca2a078555d8,
0x3c4df57952729a2669b06d636555793f0742f1c387185034e97756f4e40099e64a94f137d5e549c7,
0x1c772a23554783d2bf000f16fd5271dca618a8554fc1d08370e03614e37a561adc004e665992a5,
0xa457ea4400689b06d579b0176a54e6b000049e865bd7c73dd11eeb769553afd523e4f4554b1722c0,
0xb00df3ada554dbd1fdb75c69149e865bd7c73dd11eebf548f4554b17229100295399815e5b06d1ed,
0x8e0137687b3d1552c5c87f800716bb58dde3d07bb04006158c70ec000045af4e3632bf0026599263,
0x7f2c1000380f1baafc0037ceb1f1b76956054eb36f571874b46e8ecafd9d9548873152b0474299fe,
0x38ce95bdfe689b5adda5581536f61d1159db043b0e5bc98564571c27f8006ddde5c4ecafdb613058,
0x1e1558702f62500adc740c8fc80960b080070dc503564761bc66eb70024a92c2f0c5bd80c2d0bc00,
0x221d03f50045809584c0792b7000740ca02580f13f15272955b0c000ec7f1f0f95795271dca8d8a8,
0x88c78b0800b09b75c6c370dc580d63580f16fcdf3f15e549c773190688832f2362a1de8ea1c036b7,
0x1215c3e96db093d554b17207c002313d18b62214ae5ba0a13d8ad3d0007b7b1835beb9ae400549c7,
0x2d13d00127b01fe60587addb5688df3ac7c84db76956054d1f6f4ae5c6037ea1d0c1c2114fdae0ba,
0x778320f1fc7be22114063f639189c81b1553d2b7002134f581adc0072e2b0e9fe000e33a6b35d5ba,
0x54dbdb0a1d3e47f2b9fe5ce5fad9ba3dd835beae70dc473eb7630d09e678495473487c002b7689b5,
0x4866299663348009aea61492fae9394a69199e6498e6f9ea719ee729d27c9f4d79d87c5daa769560,
0x97dba3e8f72ddb65be9526533300c876939001a2aadb54bd603498c80d873b0e6322954cd3900130,
0x8599654c2a61d13778ec3993330291001b16d57e4c18c716bb0c02a5821651c005d9393acae7f973,
0x49cd29899644d53a9c00631c50c29158203aed87778ec39abf6d8c05bc994cd7e5f1d4a44004bd20,
0x5820361eb799533518d14e4009926354d24b08c83e4ec1fdb75c6b7000eb51c7f6de915c69100136,
0xab2b25d9243b0c8ae0004be919966498ea5466aa5dab700133518d1a44004e6a76329168aab6d52f,
0x5f289a3040afe224e400632b7aad963ad472b9feae1334a8c85d9733eab90017e6d1f95e5609ba6d,
0x8d87820e1c7400d20c00695bd4e6b94c12134a625f9b16d0caaad9654dff5e50653ceb40deb580ae,
0x58d5271cfc8d8bc0861c7400d4e4004e4f137da2aadb54bcd2a455e631c37157e9966458d5271cfc,
0x6c6b965ab87e5604815344eb80012999664a96b9000f137da2aadb54bcd2a455e631c37157e99664,
0x3a06c1b000631c50c2b84cd47aad2fa4547000eb51cc8b0d8785a0358147000e03b10636ac30017e,
0x695bd51d30484d29897e6c5b432aab65aa554dff5e54fa3d137ad60535037e6895d57c5ac748e68c,
0x54e6653ceb7c113875607c68d9697c5ad756e97973d3d41c0ea4eb4ab9c772d520ea3420c0020d39,
0x38ce9b0d89accc6778c0492625ac4190903000321d20261ce33a6b31d0004c12134a6298ccaaad96,
0xb0d0773da92984103a519102751c00989244f0d16640098cca5ae66666395d547000747e6bb80d87,
0x17c5bdcf7447b7ac00554b1720b1002ab659133adf0749036c5b55f189aed4749119a0cd15d5ba,
0xe42575a4f0fd4700160666a554e1d51d29996b7b0a633e5241fdb75c4b13d1eb399005e5b02e947,
0x8e5f1001474bd209baab659539b4eb44eb2ab1f1491765d6a96e97c626c31c9a930216ab42a70a46,
0xacc723020d859f809222968c67782a901f7020c6001b16d4410aa477dc08968004aa9c9816b62575,
0x3668f00283775da030388ba220e5b702171784fa57e8d0001e05db88cd71548fa88cb8a0c0038ec3,
0x38cfd61cba1b9b5716160cab2000c661e1680e0b0c0321c9c26c5b592a407dcba554fda357d3a114,
0x721ca6dc3a095b654a909be7a5c50d9c6599ed5f9c9e69d27c02a7d888d708a7691277af92230800,
0xe28d5ae37900225568fb087b3d07b0025995651554b4a3422ab9c78d152a34003a0d9451553088c,
0x82c7b73e399183d5ac390d1b73a1d75c57d1040c3ea595b4b85563188d521ec005d4c25f441a0dda,
0x1c9c26c64a7de401ed553455e42a902e2231ec009be7a9c67b9ca749f27d35e769dd224f8ce30800,
0x5496a5550a1ec0061c7b6d68385a025807b000300c9c5a0c002e9a33f500141895bd6b80e020c032,
0x696a5aae1d7c0eb5647c3087b38ce9b0eb3141895ac72311f88e63780822318d140db1968418a247,
0xddb776a44074d1002398de40089550221b8a222671520e0f4745da5ec178bcd1000501aa1d31800,
0x40c00345872ea023f4c63440038ce96256f319ee7e2bb8082a929f70a4d15acc260e888761b2f823,
0x929943ad033096b8e637900225561b6728a3e8da5b1cca40da00183a221d86cbe08c376ddda9101d,
0x6d4d10c072714da38ce93b0c66256f5c5b77b9031c0c25ad6c904da001872e8fd400c66256f7b9f6,
0x8a1dd13152056b1834f984d8615a2f7d8005ae398de405d4220221b8899d0e83c6f261559f6001b1,
0xe575985f6001c27de4a0adf630983a215a8de1da7e1b698be08c376ddbc746445c43c6d806074ec,
0x38cfd61cba6c20265160aca5a000c67ba027e15961ce96256f7d82a1b9b0650ebb0da9302ad779ba,
0x8761b2f837778da001961ecdaa0e5a319f6716027e6bb6c06e61d94400ebacec3104c08eaad1ec00,
0x4f59d99d2f2d0c498d59984c27f03a6d84c1d0003699c4b2684a5a599ec298cf93087f116c136800,
0x86dfc698376dd713b0c47d9b604a2905c15774740003a0f2617d800696a568a1d9a1293ac74acec3,
0x74ec92c7205e027f22a8a42a7081236800a0e0261ce96256f3682aaedc2928744b132671598769f,
0x676671fdb72d072300c498e5598602768880a9c207638094da0012c4c99c5661d86cbe0ddb776971,
0x6721d2f9da078178a8be001a5a961d9a26798cc2115817ea5a000da696a568a1d9a1293aeb3b0d3d,
0x7f663604c21d00086e1f2b9523e4be000c61d1b5aecbe3a5002e874001895bcda61e020c24a9692c,
0x4f000b00c25e57e6d0da001531ec7438cfd61cba311b53ca835b6025812f4d5592f99c4b26869667,
0x85418a340056e846f9e25f68d00164571c2a28006edbc5d65a00179a16656c9ed661bf37d916013c,
0x389a848d1c67db66e03cafdba5c65a66da968dd93c9de5bd6d8aa8d709c41b854612277046958c2f,
0x187368fd4f0c2605eda2a8d99e689a66b9b0cb9b910a3dbe56d6370a8d0018462dc3a3c00650df,
0x4f1817b690650df6a12350d1c32e90002679a2699ae6ca78cb9b9a84428f6fe900028d38ce03228d,
0x4428fa81be56e690019437ce26a17d48d1c6f99f6d95b712a013926768b66e838ac800492c038d87,
0x4f000a428d6c5b59a6c05f8c29a40038cfd61d3c68cc26068a7b5bb5bd83aca679a2699ae6c32e6e,
0x3152878ee55591001986fcdf6457d441100017ea69b4381799a40098a649a51947576a713a61d3c,
0x38d796c9b44428d0026938cfd61d796c1b26d1ed2e9a34426598d195d8601d9b93ddce591c25cdc7,
0x6fd527297d554fc4080037ce2408dd374006452d7c5910019147663994caa357e6d1796510264400,
0x2679a2a03f1bea41935199300163555c872935548f167cb26daa0000fc6f984a4000651b2660f1,
0x632c070dc53093398d93ac955729525a8f13c8ef424dc64c003f1be3b97d6c552320f25b4bd872b2,
0x69daa3c0e13610f204976d87d000c24c109000f2424dc370006044883a1e2eab70006e1521ead000,
0x3716a9be7a9c67b9ca749f27d35e764247dad1c256eb71f40049cd01887d709bd9e61e9e0554964e,
0x380dd1f4006060e68e5358e0b0a868878d86d9b8099ef1cced81572ae0000481c7bcd8000e33f68d,
0x548f16a1986c9941f66964d304d9857115b188ef5aa6f9ea713427b9ca799d27c9f4d79da78496b8,
0x4304baf800ae136a29e20f1b67844c1c9efaec005d97397eb66e8f77bd830c9c3abab800155721ca,
0x9c0433384f4304b4946b1d51110c004a1221844b10ce710c00af9374c46112c4339ec3000ce13d48,
0x4dd312106177d01575370011a48884184ea961a44b8004792e9c2724780034c6b1d511b0c00b0e72,
0x9da749c128186c3829952b0b53e0b5000ea96195654005c9743eec3002729d2740011eb0d2e9c272,
0x9702771137094438042203e2510c0055c0b82c86000de2188543885000b5489319c2722d4009dc4d,
0x871e20d4de001a91c9bb8096f301895add18fe398dd7b57a5a3943b0d6ad6dc88872425b41777486,
0x730e33f68d650df662bb4c10961d565b0de3c8f7310726f5895adef10e398dc976d82410c005b573,
0x3710e00173ab9c3710f23bc32270c87bce3661106d0df6507d0007d3f1be3bab25f5b16d15271dca,
0x10d911f669a34430012a4c29c9816b5d5836e90e71dcaab87d6c5558f8413f07d001525a8f13b8ef,
0x5c97845cc5684fe4065273650144c124c8862a02744e50a83d901370028d5f9b465179380dd1f400,
0x9be7a098256d8f2380ee9c4d09ec125b5815555b9ca749e62987a0e9f0396de7d35e769e1341d606,
0x606729d27983a7c9f4d79da784d075949a76a9a438537001b4650df389a8662b87bdc772c665490e,
0x6d9a1001a76a9a438595000324dd0237ce26a1981057dae1ef71dbe7006643a6f9e95b382713427b,
0x9da784d1959485b635c97347e8785594da17bc73815785dd173b5a0375b61dd9b2ddd81f80009812,
0x70dc44d9764ddb16d50237ce26a1981057d6f9c0555c87286243a6f9ea713427b9ca749e67c9f4d7,
0x29c4c7bd02001c27105458e1e82c30279ef4dc004d8d0189c29e6784d195938551be1e3740064d85,
0x6a17d6f9c0555c87290e9be7a9c67b9ca749f27d35e7637587a29371215b18a1e82c3a6d963715e1,
0x3b97d548de7340018826785a4002830c9c5878a5554f26f8ee5f55271cde440006c5b54091037ce2,
0x661cd709c4151107bc9e82d636f8ee5f552579c78dab6085e244000121107bc9c3c9a4721cb555be,
0x9e8f13ba719eda8661b2555639ca746527c38a7d278d782e0e9d82a6f4dd7340061e8a7b59437ce2,
0x9c4d09ed989ca749e5ef9f2836f67d878d71541c6da762ce784d24e4eda737000ad9c772d5243a6f,
0x4395572062709c4734dc10c003f1be3b97d6d15271d94ae0df6610e00155721ca5490e9be7a3c4dc,
0xa79a31e0004c9a81f07e00155729523c5a84c92c56dc2a807d000431f52d4cc7e38cfd6050244136,
0x55e8fa758f70dc46ea364d549b00e33f55c9699b1e21c5b4173c9dd681b85bd713dcdc000780adb5,
0x99d569a1026a5a36b1b53c9465b69055dc3872360acdc001bb5ad898e63f9695ea752f408001fa90,
0x440001fa90a75c36ea5f49d8ca14e340800371914a8d297dba1fa9d37000371334c10964e6338cfd,
0x2880010c7d3f1be3b95271dca3726598d02485249a4e35e5876c1ed441326a1a237c430028f60207,
0x6a139a458b579c337e658d9a2619b06d663085ba80d792f12497d613a61c465bc6256d6a64b3e8a2,
0x491192f17961ded440bc000e95f16f74438301b63b17174c8b821617a4a837da867d2c2f0004c92f,
0x58502001a867db6194dc600a8669fb760720c9b505cfa870b840800855611a9bc865a33700099663,
0x426635b2679a1023b1a99695657e61970252880061d0237ca8669d805e1c0ac696d4fa68c7296a02,
0x37ce56a0b06d92c67cb0001802a2017a55a2f000348a2a4157a3e9d70dc46ea364d58c97cbc4cdf1,
0x4d927996631e000b00b061e856052a8055a6f19b1e21c05dd82a0df6a0dca7878000e960e4918cbc,
0x4327012d2512c004d927544ca1f4001f4fc6f8ee549c7729cc2887ea4157a3e9d70dba8d93597c78,
0x454c52ece43b5622bc856cd1a5c861000b54ba709c92b4c484185df4055d13c00478b5af8ce13e72,
0x4a9611416d5c5e13dc4c681895bd094ce5c7516b1a8c66f4255ee398de192ea253948812c4f34c75,
0x5bd093b1dd7516b680c00557b8e637972ad854e51a9bd220c412c4f34c75455082ec4b001875e615,
0x439834b69c8ed6b184001f58c184e96244f4a84b5c44c3b04f0018e5f14d7516f13c004a9335b571,
0x6ddb667c1213d765ce5f3dcfa1858e5e57ca55045383f301d621400185334c1897c4c28e56b18400,
0x38af001765ce5f6e8f73e9040ed7c3003f758a20029055e8f70dc48d8320adef87017740ab0ec3c,
0x540a24656c398ec4117c5acc86a4c02203f745d60edbc8e9565518b9854f0e5bd625610de378321b,
0x49058131ef2d4005da95398b0000af9acb04651d288af002635b2664126a67db66e03c261d02c000,
0x2f17174c8b01dff2f0003b10468088954bc0003b0f1b76d97167ce63b1049a17c0fe6675a6330127,
0x744af001716dcc72fdbd3a4c30e57c5be6174d9701dff308009aeba99a6349ec0a197c5bdd10e1b6,
0x2f000425335ac728de3f7bc246d81470c170ae1c2d400639792bcb02d5ba2f150308e63b17c5bcc0,
0x3a5e25bd5a586898318b8e888224e58a17b015d32f000398ec624b5b01e2569618318b6423a41088,
0x7bc4c425335acc03223f8e5d1578b55eddd394152208690a5c12dc409c4b001ba740bc5c56c426c0,
0x744c4578b55ee0b774e502c889725b9081113c4f000bc0ec3c0d5b76da1c5c56d398ec5bd8968058,
0x5b469870b5000ab0ec3c0d5b76da1c5c59f5b4fa3dda01616f625ef8084c425335acc01a9bd8fe39,
0x740bc425335b0b53dd6d870bd789005584b001892d4b5002c0605e28495a2f000425332d56b3ea3f,
0x300218f888224e58a17b75807015ff0140012d765ce5f438f7425306256b8e44b0013612d8713dba,
0x549c7729cc554fc6f97d6c5b4650df6a198214af12d2d4aa9c7c5765ce5f6ea604c0fa1843b5ad83,
0x8049e184000ca837161e0704f0012d4aa9c7c5765aa604c0fa5ad8391e3c0963d220e542cdb12c00,
0x5ba2a2d40070a4e0c055878af000ec7998156a128020127885002b80f1b68ac5e13def130ec60612,
0x9d27923e7c9f4d79da783753465485199ef1ce052bcb5682530c0d8878b5001b66e0b75ca593ed9d,
0x71016921dd0340d0016329dc52f0004d9756e9cf185b16d57d105c091d6b0f66f9ea71340f69ee72,
0x6c43d5f4413d9c02c48f214667bc72161b66e03a2ce1e964966762a8b45e0dde4584bc8321556dc2,
0x56c2509848926447be5906dc52f19d9281d8a9dd0540b82c85001c27101b09e44184005d5ba73c61,
0x5b630140457e885001b66e0856ea558e838675da8a81d05e4b214001604c7bcc2001b66e03a87861,
0x6740b8c0dc0019f13cc23b0fa61d6d80961141e18c03c5f5e230c006c57d1048567cc23b0fa60587,
0xf4f6258dc7bc3270dc58e81b106447401303400099c27124858c1b27a4404dd07757d104169560b,
0x49c27124858c160509e80a0b7405002d7d8c085000b5626c08dd6b0348530db66e03c0eabf879d1,
0x71c29295b1200c9660b674158c0b5000852f04f071b170a4a5f44156c0c9560b674158c085001ef,
0x60c0d5d9716ddb84d9dc0e5bd67d89b021e0de375ac850edb15f4412d5ef049c40a2ae8ac0d000bc,
0x370006c5b55f4dd700dc002c061d00a113730c004dac0308e94018161e8a4dde11203a878bc0016f,
0x5b573606729d27c9f4d79d8c3371858044517a242f00040284709c458cdc13def27a0e82cdd6f42a,
0x1ca398ddef090bc0000d2f1b85c4f73996d6062a1160084a012780d000bc5da609be7a3dce69c67b,
0x2201d904dc000c356da183a0b8782a30c007125b27814849d0088218acc3001b66e1713dcfa6256b,
0x7125b27814740218ac228320f1a8c3000256865c878396ddde0aa151406a8a5c002d7b774f6051c3
]

private def ch_0_1 : List Nat := [
0x4cd305a8bc30d716dc392fdbd034003dcfa5bd895ada0300728e6478de40745ef1042458eb430cdc,
0x6f5c03118e96504220c30026899a634904b398ec5bd7c301d12f0005c5b70e4bf6f44b0004b03509,
0x490815d5ba6a69a1c9cf7bc1030c256864f878883125930c003950436cdb001c4920270864f8ac79,
0x51c30e5b7074dc000e63b17c36cb130cca5ad4d91d75104886c5cf13def0423c8f42530c0046521,
0x404a4631c52900053d637141d62dd070235698350ae57404005f16b91e3d105b113def041a17521e,
0x9994d53a6a2c4a4709c458cdc279ef07030878a40026d53e6e3700056c258e0dc3d4e95f9b131db7,
0x741010963806c1d71501001c27101b04e38404001057e91ce95acc30019f2f0c35d91998d6a3296c,
0xa46d9b82c83a87901398ec36c962f1023291949081290005354e20502001765c5195b0c36c43c,
0x134e13cca0438004d2506550c001c01e5fe8b6ae0d5c30662f074a680a0c0a95a94de762415928bc,
0x34c001184d384f3174a04a0a0000791a9fe80a0c569e705629439284885d1184d3cd0e0005743046,
0x750e001c594c1d62d899282b43a0f1795a7f9e734e0b856b1064d300015898a04893415c6834d05,
0xec4f6ddef6861e2f0d358c2a82e150662902d0e83c6a340574304d110fb110001795a7f9e7ab9c3,
0x5d5ba36c816a4c0a69b6ab4b167c44712480862b1e45e7020f610440015b0946292659104886c638,
0x67cc23b1716dddc0e5bd878372162b0edb1ab9c45f441048b57bc44001194769b359769cce63b183,
0x42c969a1020140067c4f9a26a7be6b56c9e710850026f9c4442c127b02865f1835bd89745cf0e1b6,
0x431e0053c4ee6a1986c955721ca650e2035792904498d6a328c36c666215b66e0b20ea1e404ec,
0x1100047268aae6599c430011d465762069c3b0fa99579181b06c9a31d9986e5ce3c4df59d9a4e00d,
0x15b709c458d844fdc04f06a61e15214006c9b46617d6fc78002651fa6756ccb70aba58e6c4fe6e,
0x1f84499ccb6fabaa3e6c4fe6e214001e19437da86612332d43215bea41c35f68f6c5260c8657bc85,
0x3b1432054149c651c9ef214009950999c7e112ba32dbe9b28f4fe6e29000470436a0df10c0021665,
0x6615b708f158d262a0a972ca8000a41e19437da8661232152442579398ec5bd7c301d121400214cb,
0x2a0783f04300265291093f044214006d9b80357110c853f0e2668a8994444240d00194aadb273923,
0xa000598a640344347519a72651e11c46138350050019f37d9a650a81e0fc1e00010d9f37d9a21594,
0x5da181e000471a86940d565f065a659d2679a11d4669b10c001f12048599034000040200dae6be7f,
0x696a4689bd87683b04047f03b6eabc7109c2900049d7686085001811e0780013f9b87c001fa61d27,
0x311a930072a89da7f1f66d84c168001385a70c4e001074519a771713b0a4a78c41c9c18098629000,
0x8dca4a3c4e7759a2a05a6961d011d173c386d84c161fc01000a79c11685a000ec419716e19f2a000,
0x138001504870844002659ca7499e7c9f4d79d6ba4247e32c445666c1f1607b878216c03a56f62583,
0x1380048da80340d0015932df07b9a5581434986a38cfd60587801f2650448a56d3c872131b685865,
0x5e5b06c9b47c8ba6605a8599a171ce138001c8f25b629151c27155b0c9c18697d1680032d3fb004e,
0x4984e4751935976a704933d8e6ad211aa694e8fdaa460705bb5a4040004e485244246a9a4e33f587,
0x5a1f07b8601a93a034000040200dae6be7fa000598a649be7a9c67b10d9c01196035597c1ee69560,
0x359f15d80d10da8a96aaae4430012c6729f876694ea5d61d79181b07b5a31d9bb739661084300196,
0x9a9506721b8746a0da69744e35e5b26628e1c840836210404e0015911c47001f14b4490026f47519,
0x6476001b475434721cb555739305a0026399666658ca749895f16b8de3960d75a2d609b8479b6ac,
0xab82772e440e5b7064a8000121f1cb8b9735f5b1ad4a400039095b7910191f00070a460e4256de44,
0x16a46650390950475a4f0fc5a0006a6f4c416994411074f4760aa16661ef2a1c41f0a47215529000,
0x6d03b6dd9403ca293c5a000a4809f86620d169bd1e6228aeae712510480a879ff020a4000c40a9c2,
0x721ca662ae70dc4095529464f910f9029b10fc31758a4000a4582027e05a6f47988a2baba51029b1,
0x105b188c3503400809f80a9c266246094340e64f755d66503f3aca9001bd6946a1e5c17e2228ad55,
0x638d98b8f43fcab16800048d883598038000340e1698e364a42a46a2a1c49447c721cb554f43fd52,
0x438f90548c8bd0a638a4001601a8762a1c41f1c872d555cc0e16914429522ae238b8356c57d29000,
0x3e5ff0ec8c758a9000c4291ee809f81782a7099888a2b92a467dea65cc29094396dc0872a4475952,
0x2a48e1889c721ff835557057d618d5034002a5c1639144297d549ca7fc082a400555ca96552029b1,
0x5f0605d5ba3b13a73da91ca9a300816da9fab59c035839aca46f5a51a879809f888a2b66173ab9c4,
0x1244e475195d80d56443b0286a14e35d5baaa1967c1ee1a80d0000d4c9a8a96aaae40d0019674989,
0x6c5b42899412400565f07ba5d1e5e80605133d8e8ae4492eae70dc40955b91a2e154f03f8a110c00,
0xc8a2651b2660a98349c124006c61a5f44e000c42a076710301f1cb039731690a451522adcc8b97d,
0x7205a6f4a81f1c4124001e5e88ae44ab9c40945a000496f5a51e5e8841c188a2b9518e5ceae70c4e,
0x7e1982a48e271ff8357d619071f000555c818a5358c5a8780e07076000300aa02168005801812555,
0xab9c3710761f0c4169f794c086c9f865283069b1ace460e5d623ceb36c43001bd695c16384e0ca02,
0x9bd1d464d6484d05da9ca1d835f0605d5ba3b13a73da9a68c0205b6a7ead67043125ee17a228ad73,
0x6c0627205a0f9f71d800541a86946c20c60002a93b13a30081311b6a7c1a671f89aa8c9acdc12400,
0x1f00032a665f1cf124609ae6a6721b178765f9b16d1ffa2579660eca64403be285a876000e33f579,
0x3ea3e204c4300efab45e16a227dc8a1f0d93d0ff549ca105b1022891f00042914549ca105b102289,
0x5da605d56b8e47c32a665f076709c473c49169b06d4605e43b614e37a95a1f0004b530abd835ceae,
0xace146048e001b26d00a1d800acde565060000ca998765f23c73c4960c60124004a8ca99a8b20c00,
0x1d87c0007c555c872a470e9525a8fa1252d4c2af311833beae17a9f8888a1d99423ab0224f912400,
0x1397da25ff020a20007c554f43fdc15484e5f628a25ff0207c001ca91d525a8f63eab0204e888994,
0x556104521a189cb0f173888fa21ca9000a4554a2706221383c2900072a475496aac10b29000555c1,
0x809f866213835861f0007223c188a40005ea7c7c364a42a5ca91d6a3e88188a2b1daae6508e1f000,
0x102285496a3d10a6214f8349c2a4004b53060c7c3f4e3604a4555c18404e189cb5ceae70cfa0c89c,
0x5496a42cb553d63a4a947dddb2307c001839aca49a8ef6705e86cb5001c18404e0f1b6069f86628e,
0x2a5cf2a40072a475a8fa228b7888b560ca4178ef2d4004c0caa69502d4001f0ca9997c73ca9555ca,
0x5cdc71f0007b95920d76981755adba8e4496f5a51f0b5555c1138a94b4c83e96a5cdc7124003297c,
0x32a665f2979a9cf7599f0683f7320d5489c42883001853223e4b48a3297e8a1ff5483e4283e0016a,
0x2a55271dcc8a2ae21e3e3bc76a7d940608e744885ece52a4003d17b649cf4281a2720d7bd982a400,
0x26c8d7cc8300297a6175291ba21c277122120c830016c0fe972f0004c14f328b5001839ac3e20d2d,
0x731523d0f92b5ba67d986d9b22d83c6c5945e5075f88d0016b60d7c8dc2c758bc7323d5482342883,
0x2356b60d7c20cfaa39765b1cc67d986d87d8f55208cf4429f42b5ba26dc40a083002603de981f56c,
0x2388d0005e1e5f020c0032a669a99c86e1d0ddb720d55721ca88152258f942d9f6d9762c87d1f400,
0x22400310876f6226943770610138a92a400721ca292478f1523bc2542e3d2208388a2b1d88aab994,
0x8acf43feae549cc8f876221943948d0008d554a93bd0a20d5271dcc88aae8f8762299445088224eb,
0x555c8728a491e3c095523be3d20cd988a2b3d87622aae221942387d0008d3bca42a4a90008336622,
0x399796c9981011610000a5e8e3b1986c97920c001f52d4a976981756e8fa5ad838e4c0205b6224a9,
0xf9d638c3f6063d804270f80072a288ec8755d0a1f4002d66b1f56a1f1cc8a12a5b0ca99a9820d7c,
0x4a9305da601f1756e96b60cfa300810f95b5563c0f8001f552428f442ca431087706221397b0dc79,
0x565f06943e3292d4a9305da601f1756e98f5ad833e88111dc1234c43bc3e0015b5563c11c0011d2d,
0x8e4471007d5154954aa53d10a620c470440000cf63d29672a5a7dc13bcc4100006584398c4958040,
0x9be714751935a9c215765813533e5d6f6a93b0e6a85ba5d40d002639952d4a9769807c5d56b60cfa,
0x3e6832d2a4100001c8c67f04000149215600f8000040200dae6be7fa0005011530343e3487e56440,
0x801fc604e31421b8743710c005d866801812c0e65d5ba0fac038c40a79a8696a56f61d4a450b09fc,
0x124490012ca799ca1a811e4006a1a56f61d140fd38d8161e007f49c709a20c216124006ddb813058,
0x1e5a8696a587529b08f92c4631fc491e0e33a59d60e491f558a290a1f4007a9bc688b441c7d00160,
0x6d84c100001e1fc3a44c6d9835bd89302377457c528651d1bd6952c6721b884ae018f9826a319400,
0x3f4e3311bd61d79695ed10a077385c1940010127b00435c47d6a472194c63f4e3a29816f20180028,
0x672816ed00591c22e95b959c16007d00040485094929a1c865809873a56f3017c744400016031935,
0x1f4ec380e95c48b5bd7c74c83001875e5b07e9a31f5a8695a2ae5bd3aec22e8b13d1007ac7d0012c,
0x4252421483580c64d4e361d796c1ed81da21704273842001ee20c830017e369b13b0c76dd7121400,
0x5c318831e0ec5c5b72fdbd87474671a84b05c000f23f4e35b444a16296712c6a1a56f47417000,
0x4a6c2434f95b4b118c7f6dcf45c4ec1e18760560140197f4fd68844a2a168c68360a446242e7b05c,
0x3e8ef11e37310f470588100009be711005c349270f9762c181a583e00042b005c1e5a8696a56f61d,
0x1a8005806a4d4ae1e61f1716d3bc6a001525a90b1e40072a2821c5c000d24d9499807ca7ea360d6b,
0x5aa1f0f8001c86a7f20261ce65bd6b626378e4246d97567d4a2f8ae2b479410f97299a555dd3fc92,
0x996679a19c86e1d0ddb75c4fa5b56a87c400003e98e6599e68672a586e1d530376dd711006a3e96d,
0x49ccb33d2910800108cbb018f4b1296a1a5b0a1d3e4b11fdb75c4fa3b16d1e231140443f44200263,
0x74449000cbb012c4a5a869449b08783e4e638cb1364f4124003492732ccf4a46a000409be71108d2,
0x1a8495c465b00431240042524a68657b87d38ce922d6f5f1d319400125094929a1947d3996f5f0c0,
0x671ac32e1b874d20ddb7335714d5b92b96f6256b8e4ad394f666952729dd87d55248ff0f8009be71,
0x3f4ef6316a90a2822849000c4171521095b555c2ad049000f470582108000f842126635966599e68,
0x5ad838dc65000f74016a1706a001a931849398f76e56d5a9ca55a1c400bd2e1b5194006256b8dc49,
0x25c49b018c70dc54cc27ad0c4321b18e955868411240010d3331049879bb55849000654cec01a989,
0x6f1d966c78002c04ccc63c8e05b56a870bd2e1b519400195715b1b76e1cc0dc2d6816a86e38140ef,
0x60ff8c6bc5ec35002178e8411e400318f2380fd1f16d5a9c7729568721f2e0696d5e892c350602c,
0x66c356d5ec0cc7d0a2ae6d810051dd0cc006e9d80e1b60507d000de0d5ba1e4320ae168da4b27957,
0x1f56a3e8f25c5b71403786c49001c7729cc5556c3e96d8721f671e80cc7d001895ad838dc35001bb,
0x21b884372b9b725de40fe3d09c4a7122e1887d00049194784cc35400e9a284461d81806007b594,
0x3e4d95ed0a704a4558871f59c7a07fab9cb7f8b32ba341fc007123e7d448188418b86018c3f8e07f,
0x775da8880c320ae2155c1887d8b99c124003bd0a36485000e31fcd93110a1fc00549578ec83000f4,
0x4d9769807c5bd6b60d756e8fa11e3773c660b2007d181660833d0f95edc11fd852ddc46da3e2648a,
0x3b134198b76d86b7d0991f4838dcf40b17bab5da704753f8e42ec7f0003d018f48a1521f40012530,
0x8124d5e18a72577414bb3c17472dfe0e8ae8d087002c0615c3711363420156d765d5ba9e58173e78,
0x13050800e360489000838dcf46242c4d8d0745765d4666ea795ee007d2ad9e1c1605984d0f91ad95,
0x2247d0f5b27d0f43fd94131b855ce59264818c4a27411095f58b97d0440073dd15d4360e1b649e1b,
0x57d8180600ababc6f19b128001f43d6c9f43fd94ad8e549c9d805813b0e05c5b71403786c4a00087,
0x86e2b7a05092cf238d5f60601802aeaf1bc66c630015255dc78da49129cf745750d92786c503c8e3,
0x605340e8396d9b7806001ac14811da5e17245cc5324fe044001283d3d04a001cf745750d82c0e127,
0xb5b78801b20c005d6b66ea340a04a0001118c4a20e373d1890b17b4d8d0705769e4fa3b2785cdcb,
0x5d8fa3b158605e6801f26604a651843a04a001899109d3a1947c9813b0e05c5b71403786c87001e8,
0x1546f878110018910d61911711809d10c00801f21999449ce86249d91063000630f4f62c48c21d36,
0x56d5511dc2711ca921f354883128890f4f623063604e310d36341756ea7909e78911340b2ad6564e,
0x65127920286e971151642958755dbc0e0f7859a978d6d27a2a3a19c0f57b11e3110c005bd831fc11,
0x6e1dc0404a00043131b6090286e843000e939ac05d93611c00615003a581801f21984c271b66e1c2,
0x3a18427a160cd5b555c2878300cc00269828583356d5570a1e0c054002317055271c74870330cc00,
0x5c917448c1779da374c9554fe1086f0cc00090286e84a0028a111876ed9b129713dd6d8a59c7a054,
0x745dd5ec146d9c10e842000334d8d05da84ad9c271dcb9e5529e1341ae045e04a6da2b050100ddb7,
0x4d1bb1ad9b811781517245d1230570764dd554f410842001b76e0370522b760281500045d1230570,
0x85cc1635127257718c00330ce4886000144494cc150004d8d05da84ad9c772e793de48548aa9e158,
0x18d765c5b7509dc0dc805c21b3e19d5d10f8ac8218c003dd6d8a59d4450f1cdaa325b5859a3279ec,
0x1361b674183c90f9124b5b49309c9b191ba78a483e079175fe8ae270e02b1a5ec0b400489341ae04,
0x8a5e86745d45d0f250517712806064910110004d27db64446714528174005d9716ddb8509dc0dc2d,
0x9ea714267b9ca749f27d35e760444760601801f261594400430cc42a284461dbb66c6018c2d3dd6d,
0x9d2799da780cc007b60b6502d00001008036b9af9fe800140454c0d5643e659137c1ee695601266f,
0x8743710800580335d9716dd360f8e31421b874370cc00605870b43e000ec3e9810b5874d87c9c540,
0x481c70846002881190f4449f118006ddb813443a204643c490021b8743710c0038ceca21716de1b,
0x118001f99644c337b8464d976ad9c73e96a9c5409d2799da780cc0010987808495c4fa5b4468aa29,
0x90470190005b44918c001353265913174006a1a551dbd13400425335ad6a8fe1c1a44900130a9e95,
0x450740016455a401e4003103998474001715b1b79047019c000cc466245d425335ac633e9715b1b7,
0x8fd651e40a54a47429551fc0010c3b671bc7426859667658746f5a50de221e4fd319f802a47554a2,
0x9a2676587f140fd38c912e85c6f61e549a5555c13d17b1fc007ba027e02203e2b88a5c084a06f1d0,
0x5d414775da19c746ddde1fe1b8742269532659ee580c63f4e32447961e296f02d02c279700b0019c,
0x1fc00a28fd569617b887001bc789a923de41fc0011989174634253398d6b6a4c01ca378e5d1129b6,
0x4d8286e971624388ddd10f4876f07f674fd38c9c709870f8a58096002c0010e21019b2650e53a07f,
0x6d9b80a1ba5c5bc0e1d10f47f674fd38c9c709870f8a580960190001900b1f9831984c6d9b865a82,
0x66c90a21bc3f6ae72c440e62703c0003db72007150a445d5ba09c0f000579102303e1b03c001984c,
0x5fdb41c4001f9830d596a0a3721c64109870f9607ba0280c321cdb503d173b4fb5d9716dcb977043,
0x1e4fd141ee809f8089871a2224200a1d6421400009e5c0862b089f07b86b654c6444c9210e17257a,
0x6d9753e81468058301da1d1de1421b8742269532658717b9bc318793f40f0019c9a267658716f1d0,
0x6dd7276aad45c68324e40dc00049c20581c8082d580120018903d3e176635ad484cc638de3919c4a,
0x67837001601442d0b2442a1bd7a02c00037178fd43d11189c2325b50a9bd7682c0b0007c2040dc2c,
0xa1b65b47c6062b052717767204a296702c7b85e3f46270837554f48c57b02c008785a1bdb59393b,
0x48005b47c4d9890d44903c0002d224940f1187e60d96a09365d866ad97571dcb6e8fa3b1cf54827,
0x9c16b0482c1f835199964d91302c001185d9ca74522769dc2c000406591303cfa5d9366243519d33,
0x8ac49001f07b9f2695606520e0b4dd0a95584046001aa43d9e69e1d10000128228ac2c0016f02e6f,
0x47c63001a8148520004461e1e47c301740084da86620e7bc306f610555633743e14000745cf0e022,
0xa00061c5d7b594174004d976198622aa60710fa92271615589ca746ee7666dce6520e375bd0c02a,
0x1bd601442d4edb50a828000a418d6f5d5ba73dd70a03d2462b3d21e8805e58c6f0dc2d1442a6d53b,
0x7b4dd6f42a0b00019ab63e87c9be71342729d2799da78119250a04a0b1b68ac10179d72461e88037,
0x839940b000721ca5485d4d976188aa710280de6f0b0280026060d6b29037002719ca749d850651b0,
0x128000f987582037ec32140005d97397eb83dd985be1373d946d17b5f4ff128000c02a7ec46001b0,
0x7044e175360f98758203808320a000ad86272c5d0005a0a9600b42a00046841c1138504d862129cb,
0x624a538e377be8886e1d881551f5d173c3619c00616ae72ce32cc5e8ac63001810a1550b04a0aa10,
0x6620d581fc169b518dc40ed5c7a85a002107046272c4e5eeae70c32ae0ff6618b8346f002c010844,
0x835607f1f707c08670458a0e3548b73d0f98897b2ba2e1bc001bd557221e2cdb625c6300030311ef,
0x1c000b8327686f0005e1161b178001bc2e0c9b1845da1041e6da3e2dc7d38df41141f07c007bd98,
0x1215c189c872e46556ae07e00178e32ddb62646f7bd981f60d84e3e581946d00a7dde58880708e3d,
0x541f0d9cf9183d1f5b2094f4652495788601c00745da1f4327bc1f001765d5ba3b1cf18c5a709c5,
0x60c3d8dc67001b6784581680011d6f60c074dac01118919dc2714e38de4aa221b8762988017555dd,
0xb00871103e61c50582037b5fb65213660a73a0a316867555c88783a1680012a1a2e83a918387b27e,
0x79b85f4418f83d1f5b23d1942ace58b8980dc00720379be7a189c29c67b0a27235e7c9f42800136,
0x3dcfa5bd8373eae18cba0ddef6607d84e3e651b41040a8443b0f1e48880908e3d01c000c86f6c611,
0x5d85d199c23b1810a02c0a95584009000076042c8005a5d8285544a709c51215c189cb97d736ea46,
0x6ee37911a30f4a67b1e0868360e5b787571114fa5aa6f9ea7146e7b9c8d79f27d0dc001bc1a0a000,
0xddda7759b6ed830d66f9ea37912719ec3d29a7273e1a9f0360e5b79f61d5c4d71151b0dc005bc10,
0xa24a578f40dc0872a1e882b70e5b7115713c9e45aa6f9e83f9c67b8e27246e7c35e7d0dc008a222,
0xcc599790f0200009022786220203f001890b9ec0b8007044e0ec00709f727026690256d998078eb,
0x9f8386d9e107998020eb8a22208c3692644874a6116113c96a9be7a9c45f9ee729f27d35c6015040,
0x8dc640b8006043e61c2c582037b5fa809940c83b2e82a709f70ddc872c9c0ba4a9195e3d03f8dc3d,
0xf987021607b55558dc87099487ab77dc3a0e5b7271e15c598790eb23007000471096f60d89271c4,
0x928e13cc17241dd024006043e61e01581ed08e0265244238a629ceb0200001c094dac021c440b981,
0xb83cafdd10f47f020006d43b344546547a208e1b0cf32ec77719e92b02e000321c83b150301e882,
0x624359be7aa22379c67b86e1d10db79c9719f27d35c6002d4b70dc402042131b68a826721cb55409,
0x255d106400400fd179f07ba011ac0b8117802c00b003e61cfd581fa1780900136b0087400fd5bd83,
0x40196c6115f41000075066446202d1a0ea1b453744190001012410000316dc57066021a0ed39cc1,
0x6785125252941f8221983e4100017d1062f8b2470a4ae928f93d9982b43d7e1cf06019002313d17b,
0x8c62f8b1552ba1e3e42a29e4a0b4290200004155878390d02a6de5366dce6521447c68065b11d4e4,
0x9c67b9ca749f27d35e76024d09e6784940b615c37120109825685b68ae29670100c81e0a1b18457d,
0x3e496024008b0b18c8f9660a78142d5c8683b409000085d866ad9c772cec3e9526056d5aa6f9e82c,
0x243b119fe9280b8759c8be2c0a4ae0b4f929c0900195948a1634f37247a02c000259c67c438a5b7,
0x876130d8a773ce80f40900136178fd3bd855b47c5ce6f71e119c4d05497d106729d0599e6769e125,
0x4962b84645548f6106436f40b02400b00581081000181026c00f987400fd7b56f60c45651da8de1b,
0x2400024475bd838dd6b9be719d2760413634176179756e8599e4ec3f4ef73e782dd857117371c3d,
0x604470416f60d3676a375d9755ae6f3b1cf9c4d0680c01f6749e454555c89da786565320caf91025,
0xed557221e155c20302075c19002371f406555c88843a7a21e910610940b0001e0a0097c1ee801f4,
0x8a9520e97d6703b8ce2c2c826000473b16f60d756e8b773cfd179f07ba007d06b3840b1bc5b3f8bb,
0x1c88f03a0321e080009bc28150730641900020031d7030009bcd00a0003f4ef6156d5cdc772e11,
0x179ba73dee7d00b02c004d82617a00604473b16f60d756e8810656b081550ec3a72eae8463e10419,
0x400fd5bd83624359be889c46086e1d8aa725b4fa1c85402d4b1e882384f3241dd0741792c0900175,
0x81550ec3a72eae8463e10409002c00d500064009be7a9c67b35e729f67c05c00025b66e171066c0,
0x938546540b000195ad365d45e082000640002417065369807c5bd835ad756e8ef8dc5e1be00079b6,
0x666f9c4179d27602d36626889121b09c136e9da0d809001751780b801896040c0a0ec9e45520678,
0x1043d3a114651551d84f8840b001b16d40970dc5614306f5003f43b5bd83555c88781c6d9b85c41b,
0x73eae0f1c76d95213d55704f45ec090013621d89a223702db6041811400b0003cafdbc78a3a745ad,
0x10c0b0022b8d0ae0300062d863a2135ed8111d6f5d5cf02c0002432a0dc3615003f56f60c0b5d5ba,
0x187d8a163549f73e48c01800178fd3bd8570d6d5cdc772d523e40b0303a705552c61e8b19c259b7,
0x3d2292156d0300003006716bd58c3b0180007406018000f2bf6f1d16803d1fc0c001da40c38791cf,
0x7741055563729c292952ac4153e42c84c560a5868bc060007d07dcf0d810001c37142171d6306d52,
0x6620d581fc8080b4dac021d87400fd1096f60d891163786e1d10db708d7192644019b6681bc0301d,
0x87a4058c16039c4835dd0500700001008036b9af9fe800140454c0d0447e9ad961491301c08025ef,
0x25c5c6f61e549a5554f47057b01c007ba027e022662221edbd694077057b3d0ff549ca2880700155,
0x5b1b78e07001c006eda068db06d5e1650326620285960020006256b04a378e4c01c9d101cc63f4c4,
0x6d5d9afc0b001c87283a5aa1e3dc9712cf2024006d807400e99818702156591c8729c20956a3dd71,
0x1ee0d6f5606940c7057ba4cff01c00555639000c001003a40b6ed56728096e16a5c4f702c0068d9b,
0x6821d1e00b001b85c4f75b56a8aa1c060b86d6020c80b0000702d895ac128de3930072091d17bd98,
0x6d42fafdde02400025566eda068db50cabf809de3182f3c82b5b56a870090000b0241a55a026ec18,
0x400e998187025b602156591c8729c20956a3dd715b1b78e07001c0002c096e1713dd6d5aa1c2e069,
0x6d4093bd6d5a8b88700b0006ead1bd555a50ec09001003a46e591bd61dbb80da01e0080018c01d6f,
0x9400e9021b81b9bd61d7180c6a1e0080000b399715b1b7730c75a8093d4090018780cc6194c8,
0x1c8093bcc67b9f87e4226600a106228a02454a0d58c853fc040006ead05c6f555549a53d1c15ec09,
0x1008036b9af9fe800140454c0d04406659134c1094cc07714085bd895ac1203cc0746378e642,
0x1008036b9af9fe8001411018043492f4ca916a06c13401
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 912 80 0x6000000000001b40000000000b7f80000000001fff000000000000000000000000000000200000200002000060222240000000002020002000002200664420dc125003973258000000000000000000000000000000000080000080000008888000000000008008880000000000000004d0322050313880000000000000000000000000000004000004004044400004440000000404440404400000140451010037109300e5c996000000000000000000000000000000044004000044000004000400004000000000000044044040800004328449002c45300000000000010010d180000000000261800000000888600000004005200000000000000004108000000000000000d10a0000010000008000800020bbbbb999a8020820820bb9999b9b000000010031333311100208208009b9b999988000000020820820920960924925daeeeeeeeffe000000002490480092020490400490490417777377777770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000200200208200045a5924920b1b1b111b31a988a8a98889109020228910800001090a22092009181000018920200002b2b2b0b2b332b1203a92b20ab2b2b200b2b0b22890908007fffffffffffffc07
      ((Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 125, 0) :: (Nat.shiftLeft 1 127, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0xca000710da895616c610001178bdf983c00c4db982c000120f841b80100000402823278260b7f609,
0x925a84e7290e6809dc312de47a00009e6810c4b791f29001f26c6250e03691e79a04302debf4e5ad,
0x9fe737bb2b0023eca32a0002f1ceadad1cfca4008f64268b28001f87f90f461fb8d5b784328545ac,
0x318c5b18001b7499b36a243cbc006d4838b72e00313c5314003193871ac732d0022d8c9b5cb000,
0x5b8000e62d6d435a0e72702830006612a241980059169cb731000dc58d687363a0be881984a89330,
0x7d4568ae886bc4a5a0d494a6f7033300323c9324001b56be2d94039891c07d1139b0c7cc8005bb25,
0x45a726ff36001cd618dc36a2599d1e6c5510e83ca5735001e97ee35a54319103ccd0005856b99db1,
0x6c652585c06fd2f4d000052880be3db481c0b635232b9cd9c044d3422e4921534002520d433af335,
0x8d6c00d337702520d667b11bf0c277cdc009bd2f0d5bf99f37001ac6a249cd80048d214d22489c35,
0x9bca528e27cdc004d3374522b6fdf89a16873534003365455e6c5ad896277d014a202f15a3d0702d,
0xc0d0b01826180d729cdb7ee0cb0247cabe4d00035182159f529af2ce400462676ff380025270113,
0xb5485469357a03ca573a003126173900134cdc35891f4052880be3d0702d8d433b133999dbf9dd0f,
0xcf000545826ab3b460dc7fb2ccf0006b3369273acec000742e8941d002d0b5c24911d36206344dc9,
0x60b3e0015e62306196247d012cf33c0016b9a1d6cf4006ff3cc330ac1d5e759d3cb111b89f205ec2,
0x7c81704ac2cf8002bb3c759d3cb111b8817cf9517cac3b0812cf000c19aaceecf46023891fe7d1f5,
0xa589227304a344ca5001d674f2cb3ed7729ac619187fb3f00151579af759d3cdf2c446e20d624,
0xc1f0700178c3f3f00114459b1895d68e8da73568cf000cf15acfb076ab0acfd886170f2970cc38a5,
0x3534100151579af94a500d624d01b1975ee582611eb4000118351f59ed5b0e32c759cd8eb4000306,
0x6859b8e74300318c5b245bb2d38d595b800849be85e207f6200019967e93d08008b6500e1af97d55,
0x8261386a2170e147f5f785e130021b885f7884003a8e5573450015f564e5d10003505656c4ad0929,
0xc41db7323a7557bc4a1a0016856f07c2746001d539e3a5e5cc88400c270b58f0d868000040282327,
0x73165884e5cb552d20007556a594828b5db7323c6d57b48dd66ce474b061d1c00c270b58f0c86b0f,
0xe34a001bfc2707451186d7417074100346d121ac1f15d21bf451186d7417074900316c6331d1e3a,
0x54d573af49001b7d2741d2f15c5b18cc4ea57f483a166d2000cbf4a48db36a243d2c006d4d48b65f,
0xc31eeae923498d46be5bd30006a1ad926b733525474887c6baae800c5b185bb24cc4e857d59cb725,
0x6fd166bdc1976527b9609847ad2400d31bfc270745118544d46bdc194b4c001615af49c5706c1f0b,
0x1bcda976d06bf3c485e135a35cfdfa349cc8f13b092447f9958cb49003155455e6c625d243836a2d,
0xd3c00735d68eb4e0019b68639d34001584aa4b4c0034cd27076b336c270b5856bc31b1895eec3438,
0x70652943400d624d0d9f66518a1db123655d2000c5b185bb24cc74fcb4e35656e00152c955355ceb,
0xc932554d575dceb3ac00c3f107323ac49d5c4000c8722d2349d1a1ac1f155455ed396e6fd16445af,
0x5dc00c31eec36bac41683a16c3a953cf1e1cfd7e7323a3a5d55f157001af9765b6c4d44995300323,
0xc8c008871dc69623ae2100348c4f14c1b07c270bc5b18cc57755d665ae1a6df4b55c0058d616df4b,
0x4b1b390e471f235215fa47724001665adb7d1f4b8eb13c8715733225c716c6165c7a215595cc6b1d,
0x1f1afd2a5d9794a28c7c001234b1ad6ce471f0528d6c07e8cd4747c00160c30828b70bb49b5c2123,
0x72e2b006ad200067f4d4a7250016a5957c3917c0001b066c2c90006df47d2e3a8f5cc594e6c91ee,
0xc771f5f1cf754e68f69962d7e20a2dc96327f9184994a71dad1f9098972497d4c0d62412e920b42b,
0xa66d25fb2521643926329a2b72dc099e6627bc9b9697c0030cc370d00313c555657172c5b18c831a,
0x730e600310d387cc370bc1f13c2315d215657172c5b186c625c831a0e0d9c7525c7ccd5f1cf754e6,
0xc1daccdb0bb430c092477b8b754e5acf12c26dd035a92b001226c005e97f62ce45e000754e68e978,
0x313c555657318c731a36400c1b07c2f0c7baba54d23334006ddb1896273646f494cd5e316c5315,
0x26f36c31e17b91654c9b0017c3996a59482719cc8ea3c0bdd6367073370b26f36c31e17b91654cd9,
0x76dde5949b000e65a965209c67323a8f02f7589bc4f21c57225bf16c631cc69623ac82003073370b,
0x1184508f351af948cd001b7d04820032336482c434e1f30dc2f07c4f155cb1626d7e62ce91f000,
0x94a5067d990d624a1f43461b123655364001f1bf335b18943836a2d459af7065d949ee582611e87c,
0x729b58b65d96f00098d5b6ee049f24108420016b5c89b5f98b3a4e6001bf2095ed3916445af70740,
0xc7a211080026d8b39e034396c59e423ace96e1607b842cf1234b1436ce476c1b62ea59108006bdd3,
0x5df13c556dc63191f0001f34686b07c4f21c5575c88d9c5b18399b7d1e3a8f5cc7356573e9910971,
0x94a5035035891827d0e90034e459d3729aab3c7c001fd85df784a20879571087cc2482c1d5110800,
0x1cc8ea3cb542f2b085a21352b957000a3c3980c3c63732d4b548b438007d22489c3928e5128c00,
0xf258a548d2f0002f887af157001ca6aacf4393144daccda4974ad462157c3f0e7d2240e4c18b50e,
0xa2188b40af0742e47a5195839890109ddf404ad4c39822270fcd0ae8c157468bc91ec40c635ae433,
0xc67765593aec19a62af09d780008d24a95438001f10e451164bdaccd9cd8ea3c701210bdd566cac,
0x4c2694578001cc8ea3c0bdd5a20122b91a5e024912476545a9def7cd05a002d0b805a91ec40ce35,
0x19564eb9aec270669980c0016b11ce5d574a3a8f578b40b406eefcd1e99de9165593066bb5f000,
0x4bb0e608da3722543a585f1c9c47397563a8f578b401b80e7786b35af0210cea430400912b90c61a,
0x260923c884005f01c06e88b40128f0265f0008e63d0482fa217c002778c3344b8003062455df4,
0x4b99564e445f2b9aee21b40198c1ccc47397563d80cc10023a8f02f755d6a6290614277a060abe30,
0x7d2240e62d0d52e619cc8e9d57598830400368dc9611e4392e000c18b4380e625891f4c39823711e,
0xa55e8168008b6510773ab412f09244701c90f12e16a957a05a001aa451164bdaccd9c02252130580,
0x46a957a065001d6615882b865891f4608dc4610f6b33636a498945a31d13726d4b5424910850f11a,
0x92465194000e4258b64494595074a5294007d30e19739c4465000aecec1d95810b52d5092442143c,
0xc081d09424892f0041d3b3c650005a459c1296247d01260980195184c5fe35cc78cab96545a001ac,
0x76519583989010b3ed574c85615352b865002d774d852bb3b29400461313a4a360980371fe31e51,
0xcd695af1e80cc21a9065001d62d23d194008ea3c0bdd5a205a195144873616800704656b336924a5,
0xb50a5001144592f6b336370da895c04850f5e12eb42d419585755d28f6d8b441b2303580e778683c,
0xe6240690e000d43410f4b8004b911438d29610e000a5892270e62d5e023b512f000149465609810,
0x22e884bc5a001accda494be880be3d0b6354ba524391b34a2596178236d0a541bae43b4d485b4ad8,
0x1e2a4a25e81940054706c1f0a2f0c1169cc618657050e46131371fe28f0e6031131f39756f2b4871,
0x59c6221149304001cc4e4ccc10000b056a12f00009e98a872402ca5001cc098a5b81aa082e4b105d,
0xb86dd2f2bf0669843b45d11e0548e8156c9438005b719c5cc15704b1111047c4e16d6c438003056c,
0x6645d9cec46cc322950ebf0bcafc19a62035b5711544e4c8a500345d11521544e455193d203001d3,
0x80d6dc67172f1715b16774c4bb769f304626e2c95254d79cc100055139322f000296a4a39e829400,
0x188005b719c5c5b157034c9f016c005b16716c624d85b00027304c10027e9ad990c647a5c1e43800,
0x18800b42e0074a52b90e30698066c202e97176c4af9b316f45d1152154627c1f64645b00245b95dd,
0x1e03a15cb24493040015603a6019af85da5e8e7a2a42b935214627c040916e775ca500115464f4,
0x7229730400d1744548c1ba455294629f999a39e8a90ae4d4853d15c7e473b9ca50004b775a48a4f4,
0x7a2a40880faf85b0005b092476cca55b719c5cc1125b257159a707316c00c0d327c1f99f95cb2599,
0xa707343800b9158b98241ac85afa9003de8a891a2b8a50023535c5bb92e609247215b34d4ab24695,
0x3d229916c6b327e6708942cf17c12db25303d8890016dc64c1c5db24384b1269fb40553040057159,
0x1e2be0600fa885b001aac4f1516c78294c1d174454b19c5c895710e1cd0b6c112bedf92240012ddd,
0x16f13c1d35c28abc3b0f16c00561852b9354683c7a295294002bd352ac91c3e95c39e8c2b07c545b,
0x8f6d10982d8d5aab907872ac4b802016800040658ea3c0bdd5226d1b56d474c850924491db3294af,
0x16c00169b7461144c5c16d62d28ce90e03931e2589154608dc7f8d4446580f6495f05ba202f06a3a,
0x2880be3a731cd56b0f45911c3732705afc2b0757a52942560d624159186c6259543823534a3599,
0xc2b076ddb18955e0e02e8b74e94516705afcfa556648da3889001cd459c16be52942560d62405065,
0xe0d60dabfc09f21940016c658ea3c2245b0022489c398b5b194435453376bca5001f412b0c4610f,
0x16800705af94a564ba350502da2089001d645911cc9c16bdd394a563512e8d41d462e26c6250a017,
0x468069248519400cf1145adb716c006fdd8168a57d30cc2b0716d5856c658ea3d22514459b1894da,
0x6574d3595b1940073014a202f15a3db490f99c2d8d48c67cd00cebca45687a1ca666cfa88052da55,
0x3526f949c0194006c6250e22d947370d4658ea3c0bdd60773da2111b88120a017b0ac07c83691302,
0x2529bdc029400c4f21c5722c5b18c6556588eb22400295f45505bcc9af5add31951815a8812968,
0xb55d50488c22e4986ad46a085480ae0ee957a0b698c1dbf417b081803ea23040064d99af2a41e0b6,
0x4d4ae0ee957a0b698c1dbf417b081803ea21940044cc79d8c109ae008247b10318d478304008ea3c,
0xe225550896aad174d66728a506a88304f3701d24c6580f6495f12fb523a8f1a8b5424910af23085,
0x6cc32b46d5bf4c105cf3adec22140f4ded422c850006558d616dd18451fe350dc202246d62d445f4,
0x215cc0525198c26666e0aa0207a2c4a2478214008ea3ca5c122bd991752ccb263b11b56a8388941d,
0x6448b00085a202f06aff6d5aab4485000102152935caf8f28ab7dcc052a598c3b65ed348daa21400,
0xa642f2300058d61227067e1b7cbcdc202247d08b6d5aa352d1295d3599c7214850012c8b92365646,
0x6b6b72bc006ddb1cda2589d6b0e1d0230ae36b4e5a0ae00268c959f5a129478d7654a1ae4ae00298,
0x3326a9ca5aecf74caf00168599f822f326a9af74ed12bca5948a37011328c000d4d4ce126644c9,
0x2b8a32bd68d396bcbf3028c00371266a1ad33ab72bc0028caf4b1236a1ad90e46addb3654329a0a3,
0x3390e12c44cb53d338006e9b2531436c0d5294ce003315d4c1000751e484448b600156588eb2b800,
0x7bdc08b91365cc7b827608433aa2897a0e9000990725ea201435c00cc1cd8ea3ca5c2f1768804ac2,
0x65e2b9c9ef7026b44cc731c000b41cae68aa943b3cc00294d73a414a202dae68aa943b3a40097a56,
0x896247d15431d6bccdd0d3b25230c70033248dad6ce47b12213392c184ba8e63c730e93ce88042e0,
0x74325230e9001234b0e973014a202f8f4f366e686cc6191ce90023a8f19bcf5b3186473a4000e039,
0xa20e9001f4550e9d39cd29a3a8f16b4982fcc9b391dada2025b10ce894360d235338003a7325ae68,
0x1b391c373a5cc735785692c184baa2aa53143bae4999adf1402a8a0c0e65ee0314008ea3c0bc25,
0xcb0380e625891f4cccc70016871cc131e2d944ce892270d7376bd236b6c33156b7434e23268c94c5,
0x32e398f2dfb01cc568ce892c30e62d9443508f37a580e3380035cf304288338005add0d388cc962b,
0x166c717a5b8ce001c731f3248e2b6b4c96ce4765cce4b1cd20e3c8b6973a424b12e0084c700061,
0x85deb16865214a3c4f21c5722c5b182bb1a338c56ddb18956b0e1d0d3a682332510800315f831cc5,
0x4f8650000100a08c9e0910a1b859be8521e7f45a00001008038220ec9b278261310a14881c3865be,
0x3076b336c2d1ec330d2c84fc3ed0724ac8e6df14841b084100315c616e304e62140035a357e9fb,
0xc90a3000381fa32529fe194006c62589c381fb4c8c9257be5d6bd2c5106510713c8715c8b1621441,
0xbc2b8f7240702db8ac01a81c0022d8c8351ea247f92b5292630d09911ad5308a12df6a4aea0be3d,
0xc5b185b8ae2171a5c98b39b205731d3931fcff0dc2f081962597ca30e624d314a499096b54c12e92,
0x14a4987e6b5a890e469265fadc8a1e876480a3000398934c499ad6a243adc321a800c4f21c5722,
0x5ad7e7434e233251041cc1b07c2f0c7b86a8b63228df58903596e5f6bc7e48d256b5a890c76adc1c,
0x982d8d6e07e8204fac4174760019946f4d66e398f17b735cf4fa927ea350b46a001a86ce4310400,
0x2f8ea3d7342d8d53e7e8c50012648c666d5ca8b696a48391d876001d073d7b1f8000be3a8f5cd,
0x4a14a30d607b85497adb040b1000c5a484a5293b2c4bf581ee7c6c20489f8f12b051d297adb040b1,
0xa50330d25f35c000e039886258925fb10b15ed6ad314a30cbf4a0c7000b117694a5e967e8290504a,
0xd8378962497ec4088bf2c56a1b8004a13b30d605a9ee35ec4af43513df296e5f0606ebf86e0005d,
0x8846a001bf785c7071b71f88c1d9ad6ce4731e2d6d46e19a96a48c535c43af41c0014a1b9fa8d694,
0x5725f390655972573e98194007134e5ac6e001b7209144634a6d5ca8b4660e2969ec6a65db391ee0,
0x1689194aa2cadb014004606519400c24d9c1c760016b5f87cc4f21c5722c596e2158b3997f1c4d4,
0x5c4e7194001b96b4447c26dd3c4f21c557eb3f22c596e2158b3997f570e4595cf2319f13c6bd02b8,
0x14001a9c65973f73f0d2330bc1f13c8715c8b16c60ae304851974ec946500344384e75e4850018b,
0x728056ddb58b5180e34a9ec6576c9b5970fc370bc1f13c8715c8b16c60aec68c121571c78e7c7579,
0x6fdc4335166c6256bdc1974388b6527b9609847a194000730920b075441c000895dc1c0001c1d85b,
0xc87a001af74daa96ed1350a31e80016daf54e5bcd8d44607600313c8715c8b16c60ae33b1a1a800,
0x1d9e11f88c1e9b76c610cda2554d2c35a357e86b4f8050034b2bd7e1e92322dad6a2437fab728e2d,
0xae4a1070000040200e0883b26c9e0984c4286c5a8521f7f5f78481c01746195661ab06c1f0bc31ee,
0xa29280d0247c6b621ed472585c3c65001c7719861d8007b0a18ca1a65465001f835a358c8d26551e,
0x90eb70c07a001b76c5accda2589e5d950386bd164b1442481c195391da8673dd0620b791c362e635,
0xa12ea446566aa103db502203ebe03c007130a7630cc35ee93c651e92648c8f6be53194006b5a8,
0xbf6a305dcfb088c10eab7c5e8296890a47e00076a580f4a59910c5d9aa840f6d409a218f2be0440f,
0x71aab7a289a1c292967c27df186ac222ad409a3a07417bf40f0026aa103db50268ea3c0bc1d044ab,
0x9aa840f463b500f0019566ed3214001f9991f800a5a9371829aae897a0820024f9780f4447e66696,
0x16872acf74d6b6d4668b6500e03989624701f54ac0f7ba6c296740ac821f9114a476a19cfa8c85,
0xb0b247c6b11500072acf74d6b6d47419a2d444389f09f8688ab50261223a076fd05ec210df1aac63,
0x150000ed95a292907d9f64e86ad9cf7c6b026c00913026547e0009f8688ab5c1d1523a8f413be00d,
0x949ee7024f97a5d4ac63599d31c6d16d4549f038cb07e0da350d09bae6d6144524a59f64eb0ad9f1,
0x7417bf49b0019964eab7a289a1c292967c7b9f127e5eb0abb22ad409a3a07417bf463000d47f8a5,
0xb82dfaf81126c0027c3dafad4884a3001e83ddf1ae2b617696a328707e470a41e9f2e027c268eac2,
0xa51dafcb793c0bb82df88411af8a3001ee93e5e26eab10c5db10a39f02ba8dcf232860a63507831,
0x8b4380e625891f518e6a28c9b0ee44b7a21026d403c009b0a50ac82a8c43175cfb12b6232860c8f7,
0x6bdaa03cdc5a06e6d62d94039891c029a5e9d1ee03c001516803dca785db792cf1f1114ad6b6d466,
0x700003db76c5ac896275ac38071aa74ecfb5dca1bd6803c0016d21785d0a18763681c0700049923,
0x74076a181c00306c1c6503f366b4416a07a5aeb793dee071681f1c71368603c003245b461af350a5,
0x15000741c7a1863000c10705b461af2944d0e48489133d0c75990540022d0d6247d7438c84d001e1,
0x1e800559522107b45e754b5f9672fb19400384e35645b0006ac5b185bb4e5c85418c5b461af350a5,
0x286a59cf10ea3b0816286398f6e151c110a2dbb82bf07433b10201945b5c9752f0845655052503,
0x56ca59425c94dca13435890388944ad0c56a103d1e9c6a8dcf2304fb08a1032398f1472cc26b407a,
0x48520009b32e35b002914899b859d8b9af70653148004b1293404fafc9b0011446111335af74dc1,
0x2640057854711d81e9d0071f823286325c6148a56be2b4b144675a18e63d32ee10bec0061d2b0ea3,
0x784c3528a30009b4509918dc41a89b001af6d4a5940d4705181a86326c004512c1d0c932e4fb0099,
0x560a3450997e1c720dcd8b63c8ae9709197b8021b12bd0d40e29499001af6d4a5940d4701184ae6c,
0xb7ea5724af001c47363ac5b182b8c1c68a31a47326d176c0ab0017dd10a30031e1a71da689b0009b,
0x294ae304691cf1a4491726cd53463546436895b22bc004b1442e8618e64f09def05a8a8aeb965c3b,
0xb812b9d26c65cc3a11e176d08460662992917507aac52001147841c71e862bdc4734ab8eb16c60a3,
0x44466176967181f8e6ab3cdf1a8ec214499000526ce472655b2bdaf6d5ca8b6500e03988624702c4,
0x891c1702c4b812b65cafcb9cd29a3a9a918075e1b42840f4af0009971cba4a45da5a97050af00118,
0x71cba1d2864b1cd2ae3a8f25d94e5e07424702d04ad412289f868ab001af6d5ca8b653978380e621,
0x1ae358cabf0c6470c8ab002b07a1f1a1ec26649f8ca7c0e0b1001334c8a42bc006ce472bd1478463,
0xab5786e18d14461116be5d94e5e705c0c596e4acae5c8af1d575571fe350711668673cb1c944f,
0x335d07e0c923286718b14b22e510cb6859f676398f6c04fae10bdf174ac3a8c12148006bdc194cb1,
0x450cd6bf165ba5d978ae628af809e2412452ac001a95b560cd740ab000527ba4f2ac6a56d58711d8,
0x8b696a8f420e05d9c67cb103d122d0b801d8e8202cc005515a7b9c693e8673d5d2addb5cd70d39d0,
0x2cd721d55c12232c9599ac28b7a048000380e6249f04aa8ddb38048542db1a23a07448001b519880,
0x2bc4873c8ca1b2513c6b8d72c0c6470c81eafee0b64268e81712000121c6a8c665c8751655c12000,
0x7b9c093e5d9792b1216b6d4808b6240e27c27e1a22ae90763a04ee00800d91ec426448001d31c56e,
0xacd456c8d552cba001c676e96a11992cc0027c8a8689900013b802003647b1099128007f8d429652,
0x7185612a3aa8c5877950128005aca36d4668b71e0e0398931d7d44a8e82f07458ba4999f0b3a8ce2,
0x13c1e2fedfb82be044ba001ee93e5d94e5e7012b2e96e2bc757e55f5ca451a5b519a2d78a860e624,
0x5adb59b0b9912472dd2522ae90763a04c20b80ba0016e150af6d4759b15f2e6471a4b7232864951d,
0x244b3a12a3778560003d244c3c0edd6c8a48fa0dca0cc6881da2959b6cad2440057854150004acba,
0xbc1d162e9c10099c599aac827a2dbb8a8909a3c0a0171b00c4aac033091001d35bb43158af9c5f9,
0x440a43c5170ac007e5e23ba11174002bdf91a48ca18918ea3d04ee002c20c92c4b6c5d0ac820ac00,
0x8b6500e03989624701f54ae749b0ba93c5628f1ec742b71a861a49b2bdba0ac000adba406b217462,
0x82e004c0012a3a04c0db800d0001d05ee212800543033f44800316c60aec68483044a294546d466,
0x2107b543044b4ee028cc8d5280cc87af01300156548eb7e4841ec484b5da3324d24cc491e8a19426,
0x1e9d3d0c38896cfa103d0367404c4816c62559523207b45c0d001324cd72320480001316df05d572,
0x6bdca0346e6d62d94039891c029a5e9d1ee034004442b760b1335c17b1ee97252941b50d6245784d,
0x34aec686371ca3a1b1ec755c1a49b6e9b2465157d8d5c0ca59f0997ba4f0ac006b45204c0045118,
0x4d2648daf0ad5e0346a56dc1352520340003463034006d62d940380e625891c1701f51ab16c612b,
0xb8a5c948d404d114ba35234d60da4451f020ee8067c8ca3c270ac00741f82323267d9d47813000ab,
0x465153084a000485c87f20519120003a1ba406ad1200004d1eb85ad325d2b02a304813001af74dc1,
0x2a238b35ae12000429f95c96f191c89344a00048559521fc8146448000485704a57d7238c4800064,
0xd25c719a18e63d028094f82fb402404ca1af8480a41894813002e2b5c2821ec0af04812956571c8,
0xac001a95b711d81bc135515a7b9c62c686459d004c000ad164b144741f832e357008ca1a32bb46b,
0x1ec7f455241a4ec5654f12c480006f4ba35b8adb358362ab02a25f27a2a471a86a581509e3904ac2,
0x2c84fb8815b080c05a3912000a1ea27a04a00296a2e977a01447674791c09708dc5b185b8ae30572,
0x30c0caf848001cf120aa66443b6f2c9e42e2ca3dac42c058b48d6060d147a06be2e443000487184a,
0x2c84f71b2c9e6db2a848476aba92ac0d014b126d2dc0d001e881a89a0434b12b62dc1e21d25482df,
0xc4f21c5722035b76c62589d5e0e22d04c6e18d16445af74dca976cf7b954294351342b10c8ca1b25,
0x3800cb2817b0b991d182df364e40f00001008038220ec9b278261310a1b16805881be7ae197dc0f,
0x621288c87e2e4130001c1f1164458674dc16a9c694ecf7252b03d9303a96040238900f0000e086b6,
0x529a89243d128006b0aab50480028b04de84f8430008c129cf0ac00ae2b60d01c00286a2dcf7a1e9,
0x115171500013d565704c1152d518ef148001a47557c4f00126529a89243d13400705aa72a5c12126,
0x190001a5f91d56cbcc3f18c0016d197fc811c8ddbcc5d000db34d1216c004551736c56001565704c,
0x148540fc001903f591691303f0006559169190458692d11c64000de37d5019400591691152d9a596,
0x6b3362a8924e6d02de470ba3a2e4368d6d24a28a0d1f1adac421c3509448a8c3f17463148480003f,
0x4a1477c4920728a21c24b50480012b510b991dc12de5c4e44dcd85400186129164b1447025c94c4d,
0x7014417400925a8479ec252f2a282e092d0150009ba327b048151c07265c135accd9392de472e436,
0xbc9852e45c4adc90ba25152d0b501b21e8fad819064006b00922ede6a854000540b9acbc02e001c1,
0x7e39a28510ee1a0b800445294f9e80651e13736064007b0948ca8a66d9507c2486a86a2dcf74188,
0xbea3094128902b0012c51daa2e580a05ee64e530b98874d9fb3c0e0adc6a581008e2408c0073e86,
0x3ac460002e8c9fb6080f7b80f0019f6848ca3dd0248944602e000b9602810b9956221a686398f446,
0x449177f0a93c159b95482d43f00063145123e0f954051000dd219194413a3c851000dd464a425952,
0x7c539a2a53ad8b707c2421ec4a1813b42d40d5cf122250763a8f5c9616d2129160fc51c872214846,
0x5b048001c607ea512800449177f0f0541a7872336d8480026e8ca817b1fb2f84d609accd892925ee,
0x5720b1440012073374514651016c968950b59c9d631021200013c755b18937c510004813c751a465,
0x318535b05200052170dec5d8cc6452001645a4441700069db937e1d14800449173c15060da71121c,
0x5704444097a98635b1b66e1151440075ec811c538e463003141491025d645a6a66a51c2884789239,
0x14c47001565704418d2a11cbb8e55f14c63000637395fb20bb18c008f2fa091aab50520005114956,
0x7c5827ec54bc8481445218f1417183590de03c00c67175a45c11d2a471ce6a6361700011cbb8e56c,
0x25c9689927648bd90c130022d064230ad2b4a1e803c3f64d9591a1a12a8604dcf66588614be726b6,
0x1a56c08c0007c4a8e68a0ee1a06ed06b054135ec06c0004c7558981548df064005596437c6571581,
0x2b449177f0d1949b027a18a6a3e6723914c2b000dd1ce3a8f519440536c9fca6a117382b00075,
0x8619408c000ae1a0fcdd1ce3a465106c9fc8629a659ce8442b0011245dfc346526c09e8623e6583f,
0x45dfc346526c09e8629a8f91967239311a25b02b00314c5c230ad6c210b64491734652271b027ab6,
0x346526c09e8623e464c424c8e57c6c68a8f0fc000ac843756c465101ce3a6c9fca6a457382b00112,
0x66804765da5403f001196c88e8628b6683f00097259190ac0008c4f0ac3f37496464230011245dfc,
0x668442a49e0120d94e52941b67b8335b180ad9d42e6cf4ad2821c3300317c515c0ad120fc4b7da96,
0x6d9809fe745b0b915d47a8d957261ab80a26611c120009c0048749e73a3a941d76d96c1100044917,
0xa583329c4466848a99e84a13e2e43a7a48d6018822dee6a9d394ed1b3c0e0cc006c91527a53941ee,
0x8f8480031908db25a618668480028ba59e84a13e2e5e9235806208b7b9aa74e53b3c101100012df6,
0x6d24a13e0b54133795d04ad882e44a00321c88ae13c008729a6684a001194404804d627f084311b8,
0x6d24a12800765da540480031908c3f0fc001204ac64230cd690cc0004d62375ff2d91245ec4129b8,
0x2c033000330ac654483f04d527f0b6b10480119a565a012a3eca8c46882f466b0255e8a3c13001b8,
0xfc336cac98a9ac0f59a135257b05401e8a6712a470973b14b14400714480fc008e20a2ed9c8e55f,
0x6a192b25ac135237b1cabe05c00243adc301700049c520f649b259214c004954b3b05200317c515c,
0x8650042a37252b510b96a988b45d311c00170338e20a11d9686833001b28a8537da4a661aeb805c,
0x745e4f1e82fd80621f1742c24472b27c2e51c0f001b06da5018c006692a471ce2f63a662c40bee0,
0x8901ba19cf110130671908c515a433745e25b0bb11e156ca850f6d018d224b62c2e1ae73a3a7dac4,
0x7c0135b1d1a19c67230f5a58d78d1679a2f8b0db6ca2504c006e0638b013000318d40f0e03988625,
0xf83300117455d78e9b2895ce159690b8006e1b645423000199c2656d819001e204c4f6320b06400,
0x32c8b8b8926568aae59b032efa19d00cc006ca250da3516d6972ecf6a916511f822f363493e47957,
0x6c1d194a86719c8c3d696350c78d161100008d625b02e751b0948350cd193556972ecf6a9164b1f8,
0x6e5e33a1166a8476c9bd8944d1c0db7b2f04a8248e5a214400492f56b03d1345243447001b65896c,
0x159166aaf56b0090f44dbd94e7b1ce8f1ddbe0241440078dd0638560016959c6923286681c6c3d8d,
0x64a469e5962112d0cc0006433788441444f6320b064007c0517228673c4e5b1b8491986d2436a192,
0x9e72ba0038886252912dca99607454b401d0016413d627e4333112d3748488e7968c33001248b1a3,
0xbdcfad025001d175e3a8f686739a271ae3a6e3fbd2a7ac82102025af025002158362337444001a3,
0x775ce8ea3ca19d7671cfba24174c27616b518025000db376252927f64da74f1e809567721ce8ea86,
0x959265a4614400bd6f6024250001d0952dbd8c40256c68a390919cb41691c0558941d000255a5c8,
0x1101d490981445411ef55a4090f5c8775ceb5542a19c973f11ce41d001a364a439e6b70c8540012d,
0x13856144004592c7e0cb22e2e24995a2ab90328673c4e15847001ac0f54e0cc0078d16445aa0cdf0
]

private def ch_1_1 : List Nat := [
0xa19cf13967639ce8f1d3c487cb3f11724604ac47001c67230f6345400051a19c6721c763451001cf,
0x8f29775c246719a5b122a98c8661e923679be1a611c007884778c1d459e6074006315011daa14454,
0x8e8dd739691500045911799174544771b0fc473973c8ca75d76823a441ce3756911c00a69ce7763a,
0x4a2a67a04700117449e66688ba2c8d7a13e1780075dce8e85b001c671d85158002329d68112441d7,
0x71a9a7715073a3ca5c6066928a99e806400c3f11ce45e000477e1d015a9a77585179ce8f2971819a,
0x23905827ae68a6543b51c160023ca5c24670606692b471c9662e0074000fc190761d151cf11c5e,
0xa2e967a1284f860235e90588bcb27f0e6240504700110375641327f05824670604712b661c9b8047,
0xb3992915f6892270d5b2949156c06a0016ca74231980071847a184700270876656d8640001d11d9a,
0xe6240506b0008c199a01a8000ac6411c5e73c8c199a0440dd5906a671a28e44700236470236619e,
0x1955f6d85fab82fab5ed8f99c312df9299817c0073c5e7181da2e967a1284f860235e90588bcb27f,
0x95a86b1aa48c6c001f97c20460c5f0004745d1217c041921c7b4239e27a0e4470019a1ac8c1a9a0,
0xc5f1455a451ba11921b81b24d25c3d1486e0019c3107d9368aa943d254fc52c6e001b86d84a90e4d,
0xe41bd2a1946c540c4936373fdac1346c0009725a3747d4b12a430f5929346f001c61030fc731b,
0x64870001b812a43929921bc005b1621004ea186e0006ea19cf1ac5e6686c91714378dfc5d8cc646c,
0x1ac5e6681d1ea4c4a84c9fc166546051c160019c3109a8e64d09e8aae4071e8001be113119691a4a,
0x6b03db004d494522610d3b18c074008d92a6e0732124db48090740011c5f0106c1b87013c40a19cf,
0x8f64a93515464736b03d30912135251e50db10334181d00069232866801d3107d68a3992a4d030ca,
0x46510860c4681fc8d48c73c278e63d1782f1cc60ac14881c47000041c15c5641d08e113107d68a35,
0x651fc7ceb811c000745f08c471a8645a4607fd10074001942b1a8001aa9a73dc6178600015c565ff,
0xae49a1ac001a8645a56218112440dd1900018036455196c0d594860001b28943634e350d8007fd10,
0x59d621ac4e6808c19000378dfc5d8cc646c0006b3763747e0b648cf606b76b86b0012a194cc65962,
0x641607464915525705f7fd19440367f23586037182c60ae000f950134fe03c00c506417c041b169,
0xa259a565a02328f09c1d0015f915a07f1ea8d48ca3c27064000ec3c51c160000f93e577b9826030e,
0x892522785f0003f0ad1706463076110dd1935481892522783c000c01fe25274a0af837001fc7aa35,
0x8d40609c8ca75a0018008e69e045a0156d0a3c0601800118849b8640019564d29180004551935481,
0x6b0090844dc05ec7508bb61aa1ac008f68f0bde8ac0640005f6e0c01fc378949dadabe180648f9fc,
0x180034e256c89d1563e119d716eb1a69e871a8717b0e7ba4f0786bad860cadd01584600022b42e0,
0x9c460008ca1dcf7a2b0ac42f0f0000f00657da0231cf191a209e357f24511915464d1376528f9b0,
0x6ea743f0ae11ab9ed0bead1e80073c460fe118e1ed800278f6b40bc6e001b818d151b000a829e,
0x45ded6c22994a500d42d000065719a0f1a057c6c1e99c8e68aa30270b5e8a1aad71aab12c6789006,
0x6c0b6659c1b094e52941ee0d582600b74951d0f4bf925a84e5ec0f8d4af22e1802d0003f0ae45,
0x9e861644093c7c00037204d81d62492a4f28877262c01f0000120c7b47b000060b6188721d25c06,
0xa2da01655f1f000846451f48e0dd5c6699ca307d0024a934520f47d001ed25e3e9147c5719c8e68a,
0xbc82001f97c15c8564f6683c6815f166861199c8e68a09c7d0003f1ec7c1f41d7a9f05724f6683c,
0x21800571591a5a02308b0019a0f1a020a1167239a2827a18591024f21800721e2a1a9773dcead32a,
0x1f07d1108b2199a0f1a057c4ba58591024f19c0012c678904b00004111e21100022d9a2183c57da0,
0x18096a0a328041c001ed7da249a6660d48b001d1722862180022da06683c1f4006e1b418d241f000,
0x7e4606c2537b813c38060020f8b0db895b218000011f37e5f094db022e298a0398b5b28943507269,
0x1e406000675659a6728c19c00681a2a3c670007b011b87fe2807000018671f15f1f41c0fde22195c,
0x3fcec0cc3a000065484f5583f0701d12a1119de8239284fa4d0e88d3ec4d0cc3e3b919360818d6bc,
0xa19c6c3c3a19d50500fd3b9fb495473b19592e326a020c147b000fe3fc4d19c0092a4d6b03d13525,
0x803a0019c8e68a09e861644093c7d0004f5583f8de36374d88d512a28756724f566407b86960b0e,
0x25d120e867541403f4ee495473b19592da81f55c56640360758d46993e867b9c660b0e7ef0f8cb05,
0x3a1119ddfb656f105c008d92a3755c219c811a860a0004ad4774995b867f0a017b00170003f8de36,
0x570cc1dec019c000a07d57159360811d635891a21a63d93ca2a19ee71982c385ec3c173b98d4350a,
0xe867449103755c1de361e85b0e80067239a29a209e9d1dc0005d1f8dcb878a4f4f0987a2a71f49a,
0xdd0a0d88d550689e078d16445aa79825b8dca619fb436f1134f50a0004491016cdd5707b0007b,
0x57e450fc7b219e27455ca19c60a11f4f19e7a2a768a3db847375150515e078dd2459856a9cab8c28,
0x78d16445aab8dca61aee7ec8d001a2332398f635b86c00bc73750295165274818a8ec30483a0003a,
0x260006c8db89492001c7459aa72ae3244008d68ab000c93e53079b02358d71d166a9cab8c8d001e0,
0x6d19e32952915ae78ab76a03a4a9d78f48d248520f498752e2c902c8948d00091bd586635aa42916,
0x57e451ec86745e25708ca19c6234dd541e3459aa6f091095866f50d134250015213c4a0fc980011f,
0xcadd365593bf2c77ed90619a4234006899c8e4670003f2195f19c7c134007e5ff44028000282607c,
0x23db8458234434b1958ba80815902340074c4361aee7e043001ca71ee008843a5c2610c0045911,
0xb64210f3248942a0b23508400245aa10ed1b8ad90843cc92250a82c8d4430012c6562ea020564091,
0x8d10d16445aa085d30a9cab7ee00883c062bfb0834894110440061aeea01fb64ec70a800b46e2,
0x7c57c674a91cb2d9e6b998adda8045c6a19cf0858f621d06972b130588e811000b74951d2fc21,
0x892270e62d0d65205c778d87a1ec11001b06c91505c00811f093e530c04d046378d9ed05c6757c11,
0x94db022e288a4398b4359a496542011fa32094004482b13e1d0b421000250a15c55811449100adf6,
0x10440fc250015213d560703f070001f15f095f9180046c03f78a537b813c38130015c21804811f0,
0xc5e535b1696c08622e669a6290d413000257e6048881100321c88060442107013094288122201800,
0x374216e092604110003349e496a42100021c647c04f175b0045a48604c00592260fc21003197c07c,
0x5a47c2196c094007e4136064e7895037492084130004a6e1e208550374130001182c137e40478950,
0x20b04c250a96460465379b825c2104c001f24e811f063e4f94cb76c1254883d925a90a8000fd64,
0x2118d9f981025c65f0c5e4f5a59a0f1a05b046166860940059183194df7b5ee2598149e4f2e025,
0x658130943f7882a7e63e3742b0b23b2099a04400745a02302c0013ca9de80ac005a48672046a182a,
0x71a3e179d7c3ab17c422000478f8db8949dae2b61e56c75da01563a0f0221aed008009b481300011,
0x1104659404d62302b608967a799a770278d45e7f30e8f9f173aac094006803c1919a09e35a69fc,
0x1645a47c5b02e751ab72ecf0a80087596151cf09569a804609c5b191126802500025375ff8f825,
0xe225949b23551903800375196e0926042b001124b594681d46ac8c0f064b46cf09e35038d19480e,
0xe5ff3567c0f649b51a809a3c4e2d52b00a619f832e358d079652bc0380077dd403ad16d981a09b0,
0x4c0082c2a5402b094000960b0a82b449174cdab7952b3e9496540e5b16708db46e22d771cb49c38,
0x449a00380004d128f9947f235ae02708a9e04c0037510467298ea3d65013738278d56259c7908ab6,
0x6829ea742704c00231cf09c64088005a47a669a00f0130000e0961d1519673c135a6a01182716c64,
0x44917095815b1b094a50354d10d6358a4226802a001b8129b449dff09400875968463604dfc8d422,
0xa9645a47c5b02c012706c25294035892297d806001960ad1c6499e662ce0b0006819a0f02b0002b,
0x8261310a1b16805881be7ae197dc0d58551c1b07711d8c285d9700f9124705806c50111a80e04e0b,
0x994388b5b5451231d0415540f00313c5041cbf18c5d2323db59c2506c00e00001008038220ec9b27,
0x894388b5b548c41c5489c5c110000f455198a9f6890388b4c26d665451231d04155411001b86ca25,
0xa19877182a0000489b19045f093c136d62d0e2258a9b204400451231d041554130000e045ed465b2,
0x4512304de1106659e9822243f20c0e001c00b51448de110544225c40b8006a9c12242d001e274486,
0xa80e55964c4f14c1a0b7172fc5984371d81940e003190395c16d176c1d472ecf0b86c94e507b9b5,
0x6aa2db44380e6250c1d40460f7e4848c411000047fe288a5b80c0007511545db86c9c55881100011,
0x7319c5c0f7e4300100e0027003db0466523540f001f9788606c25094db5451e3144300004148db5,
0x9706a044000380f87218874970380003df98122203c000120d111c503c0003811c4f15225c47605d,
0xfac10c0000c0115a42c19c2b9191c6482c0015c19c2b8d87b0c000c4f14c1841cbf1648c8f711d8,
0x140a50f4007f1ff11e3546562088c0af00a022de0d00045517320dd1ce3d5891068b1965122c6192,
0x48db56aa2db44390c1d41b43d0f40044910374430002b68194a68348459668a448e41f1c24f589ee,
0x1541f0924f0540bb680b00245844c40dc37000dd7fcd515c9e902a3294147ba5e11000c4f141072f,
0x1e1740561180089044464377f1f38d42209e398f42fa8c12b080bb180a022de028001fcc0896be,
0x8d519088278e63d1542f1cea3ac11704a07acc26021d4b46db0b810940080000ab182e0225786808,
0x89142245eec1ce3d0b9a295e3fc041f02000751e6b45aa2256f711d8444af6672b088007f1ff,
0x2800a69c60f44f119146d62d0e039896240208445c4408919028370b9fc8d65095c270c450b7408,
0x1c61182272837901cd4cd113c422001ff80119accc009ac4b80200dc005998576022001555b4ea,
0x74d17750220de117f1ff8001d8d6a9520278e4120eec5074006886425519310939125c0edc04ac37,
0xafc147180ba8c1202c00aaaa909820052e0b68100565e050005480ac184148db56aa2db443921224,
0x372100b8f80b0031522717048007f1ff7ce35464278e63d3007f8942f1cec4155b348db58b432,
0x8b6d10e62402c1445eec1ce3d7f23509c08000501b5d4940a591419701ee7f2354ae4f0ee440c414,
0x484148db56aaecb45d40500025dc58dc0b0002c10c2b6808c0f1cf020110771904b06105236d5aa,
0xc048607e3f06400689968e64407c150000b0531954b13c5316711d81941400014c5318c5c1400245,
0x8027001c778d6f08800105236d5aabb2d17501d00313c5041cbf1848c8f6d5aa94257b445005611,
0x104a9a28e6dd07c10000dd1ce3aac826042dbbe45504000141e62796f5411f728738e99eb72d9,
0x8925095c3889427bb01074c18561ca07c738eaeb09809be6e9154090012a4fd453323521c78ad81f,
0x8d810001f91a48ca19a07195a05162c6419915e22181d22555711d81765c08914461116d62d7b080,
0x71de3634190002a0416957313c530637b1637c41711d81755048e5c25db58b4960e0530500019c2b,
0x514a52789013c29001e207db595dc00b545b45d409c00451230884107c00210dd8b6376d5e2451e1,
0x652a688cc8e635032b9658278dc818902945123785c71d90a1056f030006d6577002d4aed13b829,
0x8d478030004512304ced1064f5b44e1028602400020141a409232861d5a071a4f7b80c2181002000,
0x7d93c14c5297088702ca4ac8a0500022555711d817474971110307c916047d97414c1000247b1031,
0x6c9f9052c9050001a556139b293ec9043061072f6aad174c14915b491e21b81ca59af87b01000204,
0x915b81b1157009e97a747b810000096d62d0e03989624042867195a050841655693c400240054a45,
0x48c10000670ad2a4705b67998b399202443441560422489c398b4176d43504ca593dee024007d8a7,
0x455196c1ff1c8d59164aac0a5948238b5ae7c5c00e225b092b9f09f050006c836896470e22d6cdb5,
0x5480a714231051748dd46aad105c000504f549b808c258b647455190e490b12571e6350c41400010,
0x14318941c47605d04000570436808c73c1405c1045519751b0354a5949ee0ba4fb44136d4100004f,
0x894151d5b0c06210c41b0500004313c50111072f5a52310db56aa2d68194b44390c0347506f58b19,
0x1d42705c009164a210756b8ca4aa4f3309ab001500313c5041cbf1848dc47608f6d62d9725794038,
0x6c8157881f05c1d22555089c47051195e50031b00c81e4919e6b83a4ab011ce3d88724b681500084,
0x515c5a714c5f16050007e46923286681c656814055b545123785c71d8415bd0a050008b4380e625,
0x711d823d50970972582105c0057169c4f14c1a0b37b161072f711d848c8f5425c25c960841500319,
0x74d2a58d6668a397f861bf00800313c520b1072f48db58b417589761bc84711d8789500640037b16,
0x200904014055f91a48ca19a07195a065526e1bb1d40a1072f48d386d5aa8b59e6d24795ed1211c1,
0x6d247886e06600483dc2010000040200e0883b26c9e0984c4286c5a016206f9eb865f7034066dc0e,
0x7e64f7b8044512350de1105b68b5822265720c5d024006d62d95c840b9c1b448974c415f5664e1ca,
0x10d194c8237fc817840e0107458dc47045f26247b10318d4790100048c1310657225c41740e00075,
0x70809001c4761c1972571b07c91c598868673c09554740311102400c19aa172d1789d36380900009,
0x785b603804001b58b4380e62589009225631072f6a938352d16d24774e215f56672ae06622a9f463,
0x28eac6571049d00240900156c64128540974171561a404000a186610009001b86ec045580945143,
0x1d2e0b1076082970400022555711d8176571d0754cc0e0011448c137844193c0e22555711f88b810,
0x8719aa240e0020d8f99c8f2df0819891d3831013001c47605d95e501d44345c5f4ce1c6684530049,
0x175aa6198295e50b45c63807506a8645dcf27ab403800038416aad174c105997d728137e4287f1ea,
0x3c63705000188c81251787112be09e3c59a302ad446c473c4608297040002100ed10ea58d55711d8,
0xc1841cbdaa7b2d1068104140f444140552d488682f63c91d98092f8064002ec7d91016054007989e,
0x1c47605d9725794019554125607485518445ec1c414031b3040b849122124c49107db900701c00,
0x1d0594466003085664b84da9767020b7c0b001f0100131a00ba5d9a02c00d1007225666a9d3b4407,
0x6a883b45d35997d7280b041e171e8673d8e801d904e0a844688f19c02c004cd32320100000f02e4f,
0x78a040561104800040741d95564182a18416a8e0809cfb4586069caa8c1312cc8464100008958c41,
0x380702dc47605d95e500400f0487446111031b32e1383215078a048447d3b89451c070015564306,
0x31fc7aa8902c0004e3e7299c8f166099ecbe198082474e0c4030001d5f995c13705ca5980b00319,
0x21041cbdaab45d302f443a966711d8174483fc1c61a5c95e377187566a8b1888e0100002d128719a,
0x83b26c9e0984c4286c5a016206f9eb865f7034066dc0857d59010096d62d0e0398962401c4f5580a,
0x1c07000dfc5809000e5599c47605d0f8df95e50065642107544a1c18994302bc01c000040200e08,
0x84c4286c5a016206f9eb865f7019b702004c4f141072f48db56aa2db44380e625891d36e4095b167,
0xae0180240059010028001d40f16564a181573c6e63816911e281070024000040200e0883b26c9e09,
0x90471603dc47605d0fc65970843209714c090017d711d817657940098740a21043031947f034,
0x8b6d10e039891d301c0a025678ec11c59f97b40f711d81743f1965c14cc8024006e1386d1a990c0a,
0x1008038220ec9b278261310a1b16805881be7ae197dc0d019b702004c4f14c1841cbd236d5aa,
0x7ae197dc066dc0801313c53061072f48c070256c0441737b1603dc47605d1965c258339253864801,
0x1008038220ec9b278261310a1b16805881be
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 876 70 0x6000000000001b40000000005bff80000000001fff000000000000000000000208200000200400006202200640202044400060200020222004026040660400dc125403871258000000000000000000000000000000000020022000000000000020000000000000002220200000020004d0322010113880002000002000002080000000000000000000044510004411040010010004400404401000110110011037009200e1c99600018201208000008000008000000000a0040000cc020a0400004000480002060022004804408c402244320449002cc5300000000010111114d18000000222226980000000202120400000c0cd600000000008800085108000800801011145d55a02008901005580019410453bbbbbbb80045965965bbbbbbbb981040041043333331330004104104333333333088888892182592012597416412450ececeeedfc111100002cb2cb00b2c02492410080090c177767776676600000000000000004400010400400004080084500000000000000000100100000400080000000414100400000000100580000100412414014554594514533b13333b302aaaa8aba800b818020001b8120203ab2a220b22233b300000880888a803b2b2b2b2338231223aba3aa232ba103232aa32a210981007ffff3fefffffec27
      ((0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 125, 0) :: (Nat.shiftLeft 1 127, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x8469b0019463d897be9a0027a9ee7b0027d9fa9900280a0681002976f9765f9dba6000671a277297,
0x13d52d95705c60dd917d91b0f9eb5b1085d09785e9d001be5d9de9446a079727b69c0019f64998,
0x93882761790d5087f97c09a23a7c00a629c671a6771de68d763f69d32d1b65e22185748ed0830e9e,
0x90d854d4d81ec8aa79dda7da26f97e76e4f94c225e64d7b0bca7800771df674245f8fd9481e7aa3b,
0x100419a163dcf6e25393d79089ec95cc97a1ed24d8d9626807a9f0029b401066859463d9ba69cf,
0x90e9f00135a7d9f649c0845b41f9ee026a060dce6518f7d69f001505c1e78c42221a7595e6424ea0,
0xf9c17d837a84009ee7d655c6649006858f61643a80005f9db77da268e9f9e9707a584445a163d85,
0x7bc249d65732ea1502a3a88fd658e0706a40016c5e5e69001ea8c004210d5b8a28ba3020aa200195,
0x286a40029f6f9a8689dca8135542a467e245f1085b2a3799cf6358f4469f001004199463dcf6e0d8,
0x67d9271a116559789ea6001dda7ea50029a40111649c07198d61de67a996611184ec86304ce7ba37,
0x9f0cb9f595695c646d91aa000a75a56ad4b4356c30de6a9c00a74cb46d97889744216c30de6a7400,
0x63df5aa8004010663dcf6e0241a9e85c1e95b1ed6341e9a2a9001be672a6401066518f73cd8a9d3d,
0xa81be5c1e9611116858f61643a78004eea85d9db7799caa592701c66d07e65aaa461ce5fea800194,
0x734cbaa000a954b32c647a98d30d22a9400655c171837645f646c3e2be57a9400a7aa4a9698aa27a,
0x7499a91a4724ea0002a0a993b401066e0d86518f73ea8a953d9f0cb9f51b6559171aa0001a56ad4b,
0x7acd891984235f6089e7485080f497882a5002a04e27a9ee7d38595719916491b400af63d8573ccb,
0x82ab0027a9ee7d38595705c66459246dc54010637d9463d8573def0dc3832dca7499a29a4758c93,
0x20a3b634c3486ad00195645c6ab00052dd2655c171837645f646dc50f9eb246572350825c8f85e33,
0x68d00418fd6518f685cf6e07b228d890ea8962ad4f6ab9600032dd646d7f5f623ab1c222dc7099d8,
0x4050729eab0013f4e443130eb472a8001324d94e3c54e000ee1f4774b6a4002a4a81e3a95384eea6,
0xaa0eb2320347c7fac0003b87d1b51fabc004f04c13e3c41d9913c001840c8d6ae002a8a913c10c4c,
0xac4008e41688c2676237208318eeb00002203aae88ab01c57d7620e372abaac0088e1d13eaf4fd39,
0x4b6b3002af1693c8f0456a524abc004fd393ac471150c491b329ccc75d0f5e2b20000880c1c075ea,
0x114652ca35872b2abc45002b316aaf88c71762a44f23c115a9490450013f4e6b23ac458d524198cc,
0x888b2001a36847b3f6ad4f54b74995ab1c146dc50ddcba84a67faab93652062b0ac622185758ed8d,
0x2b1888615d63b8398d6a45aaac9f4050729da900115448a7aac00acab38d4656a4007591b5d597,
0xaad88ab44f05a35209d8abc7d1ddb5899bf6644f0013c8f199abc0088e1d1b44f13c004050729ead,
0xab2a1705c596c2e0ddcb298187fab06a652089eaab98d8884f4fd39aa0eb13203471242fc4f0005a,
0x4199463e9a66dcf7bea5a1535a1db8228d87294ea2e891155313d96381c1114003f4b232d4b74995,
0x14639ac800739d663d9b32dd2501a01664dac4005dd7545aa80014b568cb649d6aa9774618800100,
0x3e52a2c1e5ce3b209d80b0261d6238452164ab232dcd6824361687a228aacc00749406824d93816,
0x5cde6689a04888d90e5c616b4001c171d951f9b470988689dc77c24ac577aa1164622163d9b62425,
0x845a064a4361687a228aad40032c8b735c2ab1c5724a66d13475977aa1188898f66d9c092527741e,
0xad98d079119499bad4007aa3b1946145ab60022103652079ea8ec6545918209d863d898782674a8b,
0x445146d18f66d89361d674a8b64ea1a2a87616460880e0800c8d6b300288a2a8a001a2771df092b5,
0x19570438ad98d4458f749ef64eb5002b30e2b4ad5dd52d3d67195ab1c6889c564aa8ad8df635c9,
0x1b86d1148798d7a9b619516ae000aa2b7758cbad54b68ab177024adc006e1b471d140e18dadab7,
0x79119499bae8007aa3b19516460827618f66e1e0b026749ef94a236819393540ac6b21657348ab9,
0x775a277eb8ae9ea8eeb9194cb45918734827618f66da08521e0b0267be4393623010168c2b30018d,
0x77024ae9ea19435761180cd8f66e3b9488a45173758cb1e1d2935a062000aceb788a21670240940f,
0x9b9b4acc00621a6775a277024ae9ea1951863dab735d232d88002b372c37705c76547e6d1c2621a2,
0x61573a1e5c4888d4ea7c22dc16567d9fe8aa068bacc006e1b471d2e37dc2726acadc006a8ef6adc9,
0x949a090e4e935852e65c759734888d4e9301d46e158518dd30000cb735a0aceb79b9d663d9b90e52,
0x1304466e611a0a1e5c4a8b996c934ea7cae195ab1c1714dfae4009f67fa2a81a2eb80018f66dd2,
0x611fe8ee87a2a8b61dafaed16185b687abb00086305d80c9d27dda09340d8840b8e45650203ab2bb,
0x2e64224d3a9f0df706b8655880018f6add2af40071dc937ebc002b96e1b4addc071d142e5920dc38,
0xa2c5661e37acc00621db7799c091dd78682ae9e67a9a2acebb6a9c5af1b4af5119b98468287971cd,
0xacccb224ef4b9880014b50297689dc77e8209025886b3ae6b1786a8acc006aabd7211864865a29e1,
0x1c2726acacc0037dc5498b51c2242d400621ca73038229c171d14655b4634ce799ea709840da87,
0x37cdd72dc57faac50059aedcf748246824d66d1819486761e16d8b52d40063c344623b219d80cabb,
0x24d3a9f169ae195ab1c1714dfaec004c936538f1a0569a64eda215c5a4006e1b4addc74518d7aab3,
0x4d94e3c589a69efa215c64dc25a8ed3c400445187398d799ea1957f612857866ea1e5c681cd2e65b,
0x625ef64d33458865fdd8ac5cb0a4b50017d1c5d8ac5cb0d533001324da944cd3753cf23c80062132,
0xa5da2771dfa08b5aed8f66dcf74824682ba7aa4d90d85a1690a1e913c69b67e88a2a24a4a933ca8b,
0x63d9b73dd20dc38ad5cb64eb66258d450d8a8533616460880e0800c8d4b500285a1d4ea2a8b4cc00,
0x4dd114618d7a8654dc0063d8973eb54dc002d5dd52d3d671de656ac705c6889c564aa8af1b4739d6,
0xae57f6200080cab159fd299cd2e6422483e8c60209973872510354f001dd52d9c7799571a2264944,
0x622447c25b6be032ac5672836856310f188001ce5fe6e681cd2e49396e5b000370e0247294f6bdce,
0x71592af0df5113a6218f625d27bd936200044518635e67a8c161285a4065a1e91786882ee92a4cf2,
0xac5d672c78a50004c0b967dd68917f5f5164c0006bdf77f5fc3040a061168e5b19b800656ac705c6,
0x9fe7d9fc0063d9b73dd2091a0aea52799ea90e4d615356266e4c1e1a52a85ce21450257284e4c000,
0x836b900029059cbad40056139570e656000a3e8e4f1583b558000b924a42a500073a5b5fe5c96c00,
0x64a88a2a92a4cf2a315867d7f89070ad6b9a5024911f8234aa7310a2acb5001cd682541b91337cd7,
0xa0988709404c1114618d799ea3046561285a41e1a1d35a4475159d8a05878c6378e67f9f25b6bdee,
0x2158c43c62000091f8040ab73137001c272192a228aa4a933ca8ba31584c0002d537a5da2771df,
0x19584a169078687a44bb4c195695c1a228a37e924ea9396cf26d28b6be0315937620350d9ca53c56,
0x4c00046ccb749a064e4d7bc59625632d400660b5699aaaf5dd716bc44518689a8771df635e67a8c1,
0x53c00062396201609a234dc0063d9b73c240ddcb4c0b51599232d447358964def2d400af5ab32dcd,
0x660566498d799ea19544611e196cbb324ca729af73593819739454f034117f4b50021c84c2627215,
0x2d4001599232dcd6819390def615894cdc800100445186d18d799ea195847865b53c002d50044518,
0x656ac705c6716bc37d3a2d54f63dcf090370e130aea3b721063f51b36061208cb8a6147489764df6,
0xd47572dfeac4265ce244857d53ccb735a090d85a16879708d9f169ae14f001d2ac9a00624d53c00,
0x158cb736b7759a05ce4345185a148a72a873c69b67c7b4ce1c138f1001063f5b8228d88ec82760dc,
0x3991f5a9603e14f000e85a9603b5c80013f4e46b398664b5690026e67dd68917f5f51653c0053d98,
0x5f60b3e00022ccb71dcd6824393585a1690a1d35a469a62688a2a92a4cf2a315853d1b7213f4e46b,
0xa42874d691a6a88a2a92a4cf2a31587213f4e46b3991f5a9603e11b1647872cf10019e3e1c789037,
0xa315867d7f15e248e637ad6b93e00063d9b73c244c2ba949e67a8f153c56749403f5a090e4d61685,
0x7a8c119584a169078687a44c91d5d83e0efadebb2d4004d68161e7f9f25b6bdee64a88a2a92a4cf2,
0x649c0aa87e3bc0044518635e6611386a17f55dce649c06d0ef00282674b5708f14011146056635e6,
0x9a0ef001ea9383572c592aa4d8200d870093e2398c05123d0a3e0002900b8acf8000ef63dcf4c157,
0x229b8728244c27555ccb9f69a6527b749409f1ef4e1a02987b90dc567a245f47176075784f86341e,
0xa328d4e5523a14f001c23e0ef6b157659c1718e0649063bc004ed499ee7d3e0003bd00418fd63dcf,
0x90c24616754cccb625d27bd938ac006b1653810645192635e651984a1690a1d33a4688a2a92a4cf2,
0x4010663dcf361b8091309d4cb749a064e43a858595e2b001926d1466a22b461ce5fe2b0018f685cf,
0x7ae4a6108d2e5218ac00595496954f001902d4ef656ac705c6716bc37d3a53e2b59549694ef0022b,
0x50546685525fe2b97000751d532e5b00285a4287a4688a2a92a4cf2a328d4e5523a1520018592c93,
0x5f516a34004010646cd86e25b971947c5894c66e988240dccba85cb909611665c001a15fe2b9b800,
0x358d57dab2001415198b72c378017fa3516890d676026ac400971926d14667e24a35d696e5c0017f,
0x6245272df30dc3579dea2624482a200bc060f1eb8d88d61d21aec006198592ab9002248682676098,
0x90961166c0002448288d0c1e70f43c486bf0018b62680731f42aebe001a12e28d1c5d81dab94c58b,
0x7c262235b66b5d8882bf5be30b04da72c1005a42b04008ad21054b926a427cc10b04000903732dcb,
0x217280d045f4b1000b08d6356b572df6060988ca200f43c486c3001d88c02b72c16b0800b0244,
0x5be20b12c57852126c3d79c2299ec698abf761b6970000dc38079f68ecd507e14b18002ec9c84ec5,
0x8c4340c209ac400972b1649033f594acabb4e27b619857ae99612beb05cd682b990e4192c8db0c3a,
0x3eeb2ac5a0736c0911f023410436422e6b1002b990e4192c18b108db0c3a5be20b152126c3d79df6,
0x5be208243d79c308c6bb00114418ce649415195261d848beb2000de72d8b4c541619857ad9265184,
0x623905a2486826760980e9f60d0328cebf002c073e447c094234102aa42584182e4c8420c68cc3a,
0x2603a7da2e0cac30022486826760986b5f6985d50ca3b30c1e99ec1001cf911f02508d042679080a,
0xb056f5c6328c41609a2497000826c105ac30c1e77a83d07a2099dad30dd5b0400762316d83d98620,
0xef714dfaf13a53e5c382b237ab172d8b4c541619eb649843ed1a439a064ebbafc240e242060ba,
0x619eb5b1844217c5ba1a261ad7da74ac5cf911f00d1ca250ab8cd61316bb0003807a708ee77316b1,
0x46993aed3b5958637d053e8dd72d7c62e1ab01cf25df07d8aa20d61aec00378e072d1d3ed8b4c67a,
0x314948cec10013b5967a619857acdf5b1053e90d375cb5f1a062e1aae64325c597d96120ebf00103,
0x90a462e59b6f908436aca5e5c5f16e86ac125ec1000de369d83f4d6b0c0072df662c59360345851d,
0xf1ad880b9000240ddc1909952e5be2e40072d8bb042432e4258459b040073e441048d705c67c010,
0x41235c1441ec379a03f6b9359d80ae2b002c12e6441048d704deb0cfd4862b359d86843579e62,
0x423999c0a2e40072a333141f5861d16ec6000036f97eb04008ae4409037706426582b760fd35a2b,
0x705c6648b98adcb3fd0562da0ae6439064b0619bb108d2525c5f9085f16eb18c80e034585f07c4a2,
0x260fb8ac009ea7b619857ae7d610b976ddf688036f96c5c1e77b0222f2422e400b06aca5da2655dc,
0x96ea35f97c422c8001a268c036f9797b22b9f67c5c1e70d5d88c4d63ed16286c70009d269c688192,
0x221c171e7c50196b20fb359d81d435368267aa78891b1a36090be3661c514842f001b467e24a35d4,
0x422c90002f2762bab1c1718dd0dd924ea443ec3e7ac8d260d6909088521a2b97c9702f001489f4dd,
0x706200dcdf019eb91113236ca002ac655c13fd057d21a8803737c1114806b15eb9113a8c24a2348f,
0x9037079c790a670980701aa38924b8a9cd1488f8c2c9002449c8077adb19288d8c1084348fb2c00,
0xa5c2fb24fb42d92701c61bd8765916340a18dc2f00098359d80d4da79deab25489f4759f2ca65acb,
0x99ac9002b9909310f98962df3b1c002e5314f98962dcb731a17c5ef7f1f31e4d80d254b1ddc77ec1,
0x8aec90017079de93256c59d4b7b5a1b1c792e9cb62d3158585610509064b4259b104b87c21a079ad,
0x6258b7c5f33609d71a2baf9926f91dab2ca001dc77d9c2cc036f976b267a9f1319f58962df17ccd8,
0x685a37c5f31e4d8275c171a54b1df40dd9209cb3778143eec3088d69ca366c6c70027a9f1319f699,
0x623904a6b5b003756ac6d9d8716bc09a6b001e39243cb3000ae6426846759ecb001314f98962dcb,
0x7182e0b5cb6498b069f07d03832dca59d61685a3906433f40d120b888e1d02c1f8b83a5be20822cc,
0x24e5d6bcfd358986c5d88c03579d6e5c0068aa6b002c7619857aecb9ad95104036fa505c26b001c1,
0x79cd6262145d1088a96c7ac06b2400b26ca9ad4b9f67b32c674c53e6258b72da37f1f31e488909c2,
0x7c5ef7cc799b483189c2936ca6fac9671dc68ec9001765c1de7a59c5b1ecb28006f99ca99de3f422,
0xb3000672a66559a779c13f5f49342209ec30dcd6052728d9b1b2c0052e7d9ee7c4c53e6258b72da1,
0x47cfe410f547c009c9d45c6cf002c33783745a726b6ce001314f98962da37ccfd262cd000036faca,
0x4d94551400abd3c132d2000d121119590005914538945002d038ce258964232d1001455088cb4000,
0x534eab4c00296d24f0fe4104c3d4538f16b69ca5002d33f904294d941ca5001643453f45c53b4c00,
0xb05db5c1e79402224e42b50004c942588e358800b4cad465173d4535ad4d3aad3000fe410f514d6b,
0xb55a200dbe7b1707a56cb5400771df912c1105c171aac6490547d1b37d9d2e54fb5400688bc00dbe,
0x79c5032680586d6001ddb56d4771df912c110493705c67aeac6488d4bd1f6765c5f908434f4b5400,
0x84c21729b2035627c4ea21166b64000b41a72ed8000036f970325e7b5c00772446704100dbe7c170,
0x2d6b52d9649c67ec9db640047d9668dc17c1670b867b5d9cab12fb62426189341a473819b97dae,
0x64ad837d9a47d1b4be4768d86af9eb3d16790962234c87282279d082ac3c58d45880de210987d92f,
0x8de39032170e8988cdf631564422b3b2ad5000fe410f5b56d9b319c656aca5ddc779c1719f0414ff,
0x9064761abe7ada1252425898423567089e79b0c872827050ab58d45b56c3b39218803cb540072c0e,
0x775a02e64153d9bb680000dbe7b16c7a570b6400b319c656aca5dde705c67c1053fd92b60df6691b,
0xb70002a9cc7ccab035c53ea135b16e10238b6c00b6595ab1c1719053fd9237d1bb6ad5671dcb5400,
0xa02dc58ce0361b87c5f6b3dd497c357616fa34338b80b87421035cab740037cd27156c5ca408bc14,
0x64ad8b74672bd6768641ae64a669060f90db6e80586dd002426183e24d0691e5066d9a249e3436db,
0x760a20ce2eb7800b5ad4b74036f9705d9de940b310493705f090ad8b7400656ac671c1719de7c02e,
0x1e0837da6e00163b68e041a6e002627526e988002a9cb730ab714fa5f96e5f10d869a025e4a7cc2b,
0xab1f06488db7a805866e5f8c979e5c0f19d882626b52f00108435a09064a66e5c5f21a6b49798a6e,
0x7d0aab5400586c02a8937d24b94054a510da500073d8f4bed5b75ddb51dc77e44b044124dc1719eb,
0x586c0a50aa24ea1a8df492e5c7145466ebc74a52079ea8ec32760260c22483c155be301500062680,
0x9a1ef6b80d84ec0001ddb51dc77c24b0595ab1c1718370e1cb64ad5150ef63d7ea8e43435a015000,
0xe1cb7299207818b55880b2c0585672a9f403613b7cba2e266869adb800041a686badf0019063d06,
0xb7cba999ae6b5258809cb1000771df0919c00dbeb069c5c1767a59b941845b04124dc1719ed90837,
0x6b43a756335f41f876e1000036f9705d9e976dde941845b02410493705c67b6c49082e6481e84cfd,
0x162b408c2fcc24d90f38c63598bf0011f3d4b6308965352d0011945d2d3d4f5001767149c0fe20,
0x8e43a5be208220f4b6e22fd01ab562b408c18d36598e32fc002fc9faacbf000cc2f53f5a14d38ae2,
0x5f6338741f110007ae42610182fd06b7dae111d58e57d02e1d110009acba2e2238741f02e3b8ce35,
0x43dbb5e0490014a535c3124b75e10f4b4004710141ead366d04d8e32fc007143f11186419ae7556f,
0x311368fce36656612400aac9f4b40033162a2d8c1247d5353fa2686124004b689a193c4fc49690b7,
0x1017a8e20b8203a04a208703d1251f3d4962b626529476d580744846296210000124bf4b562b408c,
0x719de3f4370e02e72dcab55612a84b7d00d84ee178d0d1116c5c9e67a5eb9003161aa18bd06b7cd8,
0xb5c6790aac6703e24e47940622490db72dba01631100032d67685a390e4166ec4656ac6719aa99c1,
0x110009ed859f699b504073edd125923f5967042e11040001c67ec9d124003f4fb658e068df059ed8,
0x9758b6c906258007c096b6096000d8b1d062fc0066e4d2cdde088446c9ad41a172b8960027275177,
0x42cd02858733a37664003f5062fd80001b2361d44ed7d5d44e874bf00049648fd2fd3b2589d105f3,
0x2f9ae080019267e9b7c93b6bcd8975d424d995f4d5762233402c76e720883572e5762dbb00116,
0x7cda58adbe25800259c1274417ce5d62db24189600297a60038a00052c672224d708b884a285d20f,
0x62ecd72df383c8866dc24ed76356081e5d83da420d5e78a8063d80025a7ca6681a0d3b3610662e08,
0x26a15820004185c2b1802b0009f54b9f2d73d80068cfd25a7d52e7c19ed7671de3d9066005c25800,
0x77244670036f9763da089f299a0281142837c13b274d87cd0662c9600170105e77c0ac62dcb7cc35,
0xbc984ed9b934ae89614848706ec00649c07184965a7d6ee7c3d8008a28425992a98493d89600096,
0x2580068cde7713b675bb001486ed80001062b05c7c180658ac0018b72df337478221c15019639cfd,
0x774f62b18b72df36009d704dd4e83e7adbb3f4988809a6f9a29121a234b81490d4224a23e2e8c033,
0x948fd654187d00a8e45211a1d83c00688bc00dbeb05db9357079c228200072df30ddc1274f600096,
0x771de7d1a3b60fd9524d0500e8e4520321d3d80000e9c8a80077682a067e9f208771df0919db064d,
0x52d409f22852180418d84ed9b821dc0924d1647872cf6000f662d06170d84ed9b13a0f8a995671c1,
0x65a7d52d403627c39d990bcd57611461cce8d85288e2416da2764036f8a472d7079c3516c003da7d,
0x84cbab7cf600195104036fa505c096001314f989685f17bc347289632cf66499fa6dc0718497c93b,
0x972a3150001022812ddc77ee059d9c3f5a100dbe8a99d92d702a1e90349323631612427b42c4241e,
0x5f8884350820d7c7da1a25cf6000cb0dc3872dcab55612a9f43d9dd152d4771df3f424b059da52ac,
0x912c124debab08db79616019d3da5c4197e2e6bf2e4003f6629b9ad325e78803c60000674e09714f,
0xa644938592259c1151cf7c040774b9b51dfa0244b04937aeacb788d10000102d610000776d4771df,
0x2e40077454688bc00dbeb05db9097079c2216c00771df676c1ab25c5fabb150006505b9ea7b6167d,
0x9085b001c6125952583b00dbe5c1e96116c480f6001924010361996705f016e28b59a3b616790867,
0xaa59b2e4009ea7b9f699384f6648b94010332d867ad967045b6103772e284398b59d6168ddf12cba,
0x51ceb70c0047cf5345b05297870dd1629c3001e31144500176a9d80000036f9763d800670036fa2a,
0xaad2d2d239870094b40083a035d41d8860f002e2aacb73114d744000c20370ee2ab6ab6c0b79cd4d,
0x156079a97870c0094e4f195c3760828edd147cf583e2b1692daac162d2234b4005354719a2b0005a,
0x75dbf002e2aadd13114d83c001960f70ee2ab5b09cdd1535473adc30007d6923c7440047cf56c22b,
0x17855466075e26a529b513c0053547180ebaad6b631a76fe0e80d7517a21178006c0436fe215e2a8,
0x704373802e72dfe3f580716587499b298452c4af90a5213da14b4186a6b01140013d2d70dea83d1f,
0xad882850973ea2937c45000036f9e8b05dba797079d389686513c008a13d2e5dc778f669595ab2a1,
0x285a1d353614e6e08a72a8ba24457744f68995ab1dc77dc1090ef5f8373829e785f63f538aea3b,
0x79822b7d8d538006f8f68a9de5c1e966c246116cb01ed0792d00228b51dc77ec1680efa8d7e4345e,
0x5392d0024724deb919845b04b089e743521421635c4df351d882e2c099a70000d66a13436715b172,
0x2e5de7d8f60f980a95d22bd9a918450012d00dd2ab1c537ca658d2d0012dab19c779805d9e369d9b,
0xab89785c4900194100496418fa69cf649067bccb1167a614e125a43704370e1cb72817179dd4b4d8,
0x705de64d9a714370e1cb729ef37ca66256336133381f6a85eb614fd90e47919a123422038af51908,
0xddcb5199ba71a6ab19c771de91c2e5d8937ade35b10d64defa7589361a71780000ebd74995ab19c,
0xa2d897bcaf3da2a7799b2e53b124006719377a605d9a143671519720899b948af0018525a43705a1,
0x8e312a0af884618ba3d240af00009075f72bc0054938178008a04917a85a4287a4688a2a92a4cf2,
0xa42427b687a458d2be9a13d356e04f00288a2a92a4cf2a2d891799b19608425a1969b26c5ca73036,
0x165cb2bc0065045a6a9e7bd404d538a899d3f4af001beb66d7b05db77d7079de9b50bc0896c61685,
0x5f90d421ab6817c90e2461685a419ea1e9146ccb2be88a2a92a4cf2a2d89179ef66c3b9354052078,
0x92a30e1ca9490d4205c1381e23d935f21d8edef7c4460ca30424006418f73d0613da2771df092a3,
0x6c444750225de524857342400655c14b437425cb4198b42400802445dc937ad6c4857a5ce4c4b400,
0x5b1e69308002a2f5380067a245f17d4220a5b1e62f92d00109574cb73e4424deb5b10d4208f3162e,
0x7ce1d0d02c760328cc39015eb4216c4b400575484b5053fcdf35c89251fa539085b8c58cd2d00179,
0x46d8b2e9cb5a4371e5c16554872109001cf9112d656ac801f046d053fd7d5d58b7309464e1a045f1,
0xa499ba4e413c909b66c177e0842400689a8771df6757e3f5e14252d092a3936524201e7a97c8919e,
0x3fd4835cac000b85f2544217953800092a399d08079ea5f23b890327619e0d5cb46d8b4b400a205e,
0x4fa91625a142594101ef7c6d90d1ca689a8771df5f92d2b18b0bdf34ed9d3f49853a248699e65505,
0x24deb7c56c64d0d4240062eb972c794b400650409f5a5656ac7051b414ff37eda42400a16904c687,
0x2bc002bcac9ed85426d9b05dfb50ac001a277d7e4254153189685a89064b66d4955eac4b50646cd8,
0x5255762dcb655c13794e0019616dc14c53e6edcb62d09001beb66c176ddf5c1e72f1a30893e90986,
0xd82c099ca7f8bf2b0002b10040d902bda26b1dc6754e659c1718549f4f89ecde72d3162c5400141,
0x3f6999fda166d95ab1c137c8b4151d3e9f0800dd72d7c5dc108924d94818029738e5216c4d211237,
0x324bc101cb1798b66c4441a4d6c9b17280e8d489319d92b000689a8771df551505fa82675e1a0503,
0xa30af53547570eb2bc00a3e8e5454a3b4af001314f8ac6f9e8b05db77da340cfd686535e5ec220cb,
0x348006f9e832c8b705ec30d797aa4e215d8685382be9a659353f48a20a3b2fc00a228aa4a933ca8b,
0x2fda2771df0917e34a88a2a92a4cf2a2d89179efa0aba2beb8685939390d5e4ac0027d696ac1151b,
0x27a9f13a4c53e6a150a0a819fd95ab1c1714df2fc001527aa16909f13aa1e912b1904010663dcf,
0x318707622e33c8f4354e00195ab1c17143873cdf7c0342a9f181593474006c85c13a5b5f575874ed,
0x435080ec977cd4e001485748854400729cc4754857488224cb73dc591034678937adfe8908d1490a,
0xce330e4057ad08234390014e3b50662dcb54595ab1c171437911f0800937ac115f5752361a874bb,
0x894ae01000656ac0edc1716bc46def7c5f42458b72dcc0d0117cc37912005f5758921a87426760bb,
0x7c40444d082249123cc58cc040008d798808bc044159e2fa248297d0100037c917ea380280423e52,
0x62dcb1e4d67624d1d424010040010646db8679d68917d580007214d51ce65816a3c0bb001cf91083,
0x157656ac705c6970390019d40cfd625a166e4161685a4287a4688a4a933c94e734395215d2ed60,
0x240ddc7935b466dd069c0075ab75800065593706068018966c240ddcb7d24d948160600a8e54e,
0xa4688a4a933c8bb5818b72c79951a7911d46e1af6d1c77f0df625134606e234767622f1c58742d4e,
0xa4644a20937ae92236933c8bbb21c77f8df20d0a43470760751c000735a0539489fd5d9ee85a4287,
0x70600714240dc3872dcaaf18b6cac84520261c3e9081805a39010005227f575519ee85a40cb73e87,
0xa6d927193e9ed959f4700004040c5ba6d3e0e400531416a039a099d0128167e24a354e96c70656ac,
0x2b822852210cc098d4510014835c83715135019e8928d755b2418b89524d1b8510922f9108d14400,
0x3f59b651ab905854c53e625ef7c43472851656ac7d1c546c1162dcb7f1f32621a880522e2c5935e1,
0x624d87c54e0018b72c2f40dbb659c1538006502f0bc00656ac695c171a5c1d40067439735a01c103,
0xa36000bc00010511d67d3e27b4c53e6a14e6499f701c6891b465a8d96dd07582f010005390041994,
0xa462fa200aa49f8a4cbe3c9052ecdf71db40bc001794955d86656ac705f03fc0a6822f92185444d3,
0x531416a19f8917c422a35b179799eb9124024c2fa099da068d752006bd955227f5767ba169020287,
0x74a17b82f001a2771df010545f82f64870701c6655969f4f89edb44f99f8917ca3508752a301000,
0x3fc28760cf1c0005754039c5400186611854445100192101c07185b659314f8394619f4ecd084631,
0x32dcb2744462db480880002a85de1b4597d1d400b65ec4e9791f1c794da146177741b48342a1ce23,
0x71dfe1f02e872235f1d97689e0a200820310363e7f4ab1f0006859b820d30013a7a07c705c7220c9,
0x77da31c0bc1d4805c2d779de90896c909ed0f8d3461d0129af8c4350d9cb7298b6c911809ff61cd0,
0x67d981f07c0027f1527b9f004b66d7200001f1a201195ab1c18913a2fd7c37cfa1f00000dbeb05db,
0x2fcac1f05e9e804b65beb05db77cbc5c1e77a6d40885190851002821f2812007c000032fc042fc00,
0x7b480445141f185381c12587c0018b619cb908792000044514615b81ec969a22307a8d8007c00228,
0x411192b4bc000431310118d5e534e839c0052947564ee2f00000dbeb30f676dde5c1e9b5cb35b184,
0x75c720013c4e4ee1c87d4a072001454c88c39c634e4ee1c9283e800412636d4e7000bc39ed050863,
0x3a1245ecb775c43000711c8720000c07e353b8002f288a18fa1c8431310141c636cd3f3a1245ecb7,
0x880e12cee888bca22861c9d81d8fa10d454c88c18ce710c004f139a90fa000431310141c636cd3f,
0x10d1161d8479a2f0c443001a16258590e416690d5b172799eb9203124e2f61c14451fd361b87fa68,
0x872311901d286032a4a8730630020096dd00e1ca3ddab624d88144b0017678e8d800370e1cb7298b,
0x1e43780171461a1ae47200043af1b418eb262c8072c2279c37b3c630004ba357d78d162c571371e7
]

private def ch_2_1 : List Nat := [
0x2859f88cbc819a16164128400a357d459717a584445a1616492f00040d1b6aca10018b201cb089e7,
0x12d764356c79a480c62f051fd04a238b04337c43001c512cdf12c0067e238b0df18c63000ff66993,
0xe11d731f02ac43001ca136138743f07e33370005d98178d0d5fd6c5ca485ea68088679e04b00200,
0x909f0b604300195ab19c719de1c8a118d033f50668589615b8362439059a10d7d5bc4b714df814dc,
0x7f02b04e310ac000b84300dbeb30f61f2d7779707a59f2cd845b103201147b5856e0969426824c1e,
0x7a4b367d845b08040d147b5a1625856e07b3624b25a6824c1e909f00282b06137621fe0d463001cb,
0x1884b221c21c800b32d718c0018c43705952587c6159f40c43001dc77d9c00dbeb30f61f2d75c1e7,
0x8b8a4289fc1f00071c7267db4750bc88c7baca1189d971c80040d0668589615b8361fa905d42a9cb,
0x12dc237cdd72e2d290c68b84b0019f88cbc751b86bd1461d84799e97ae2f248279005f4350831890,
0x4416c5c9e67a64830ecf750225ea681c80032c6773c801c82e1f1033f506685856e241750622f16f,
0x1cf751b86bd1461d8479a2f09e4017d0d44e6c321cab60a67f47c00103419a1615b890e41189cd,
0x88cbc1f1c2580df6a9c51f0005d87c0e1ca2410d44d9a298ab7f5af741a1616411f0005b0c379890,
0x3591642d7f361d0248000b87c62d86201cb7ac2279c37612cf6e10b6d9d8369186852d1f0001c99f,
0x18b6188072dcc7ac2279dea610926d1036852d24800b3cc344113298ab7e8d77097678d085d21f,
0x671dc7784b1f1c72487267db4284bc88c7b45187610ce8bc43001d0751a1616439046273510240a1,
0x5e5267a9ec4368ddc670036facc18d707a4b352d8420114444e070585258430004352e7fa0063,
0x70587611e67a62f5c43180092001a16159b9047c00195258036f9855c1e9445841c80068d9d7704b,
0xd4b3771de110273d9b18d995051f028800368a16719577a005dca2001be3d9db62057284001c911,
0x2885e6484040ca200039288a2000036f97079c35760a1359162a8000dca2461166859b359d89524d,
0x71c2e288006859b934e7001034619f660da7621c888d613574498dd00040a99032f0002a995705c6,
0x6c4ee0014b18c886995f374001e4a252c6332c672219c772427094324e5d6e0bc179a639d03375b4,
0x658939cb80ae232880067195771de7042d0ddf0802a85de22461166858939e547f0220500911239,
0x8000a0468d5fe39875161180a0018b72dcc2893b0e4dd3b8036f8f676dde5c1e72cc352858846116,
0x39e9c9440a0d5d862029061cc0ac1988c0a001cb061880b0367280a1049d976026c9734500a001f0,
0x2840000dbe3d9db7797079cb3029034611167ca15fc5761c350b1cb8e60288c3e05a42028006259b,
0x8e4e7030f7001765b10825d7485cdd001034611167d985dc4a61e2388a008e43772e020580c0fa42,
0x2a8a362287598139064b400756a85de22459983b506498006c9144198767d986be1c889fd03ed8,
0x280072cdd801f05ded8458e79502203814112396c4dd000cb0e1ca3dd265d9e34b6020f8dd7acdd,
0x5c974420dd0000a671a6655dc779c10b8a168589374ee0dc2d801f039e545dc2203814458448e5b1,
0x1ee1d138a40013b0e688a4a933c80a52c636995f4993c4e4e85a9553c142000e65a9553a92600176,
0x660761298788a37375741bd089016c290006859b906525c8dd43508888c523d988b9063f4a4149cc,
0xacd0d1d96c79a370c54e0014b18ccb19dcf671a6779264f1393a16a554f0709435d9e32910346111,
0x67d988722203c4e3751494987032395440040d184459f66177129878b21c801d0818df2c5b464de3,
0x3732c3872dca3dd51418fd361f164d0d5c96c79a529303108a2f9e0141d9d87f47104a233dc00,
0x661b41d65b3b400418fd3b4ed001ca7311d4b4005d9e33de00aa28d4b5ca88a1d08d98111066e0f7,
0x841513dc003b51b3fd9f662a666875801600dc3872dca544ed00039539a16259b3ddc5af12d3b59f,
0x5d8ed0022867195ab1dc7042e3b4f70e4a10287c2840046d053fd9f662a637d9a1d6000dc3872dca,
0x3de7f9ee85a427ca1e9150a88a48a4a4cf229000285957053d32c67801f05ded8460e73dc006f1e0,
0x554f03c0004b560759066e12d0017637574420905b1d4901b8451871be2f4b4006619746cf700039,
0x3c0a10011b828be2f800709d63c29b40d06625946c9ca7bdf10d14200288a4a933c9264f1393a16a,
0x8011b4142e0e08b7299f871341348b000a152e7f9ee85a4287a452d509765d1082416c798bea995f,
0x9459b18903460ff4a8f3284003d9a63b628671dca1283a04a43de22aa0a19e93d9f27fa6595ab1c1,
0x35c6273e0c834372f8006e1b41d9c78542e2561c41469271ff290008a19c00dbeb31ec4f5721a9cf,
0x4611167d985fc5761e11742396bdb1290be4a927189cf5d221095ca0440d7f4be000e43cd34414ff,
0x845913f174884697284e135ff4d09c36e152f80040d06624d87c5420015635e017c5894b40066d03,
0x646233f0525ba305440015c768c54e0027a4f67c9fe992fa515c9ec44113699933dd225cd2d5099f,
0x14e461166255152cca7295950cf035d947c55e000a91363988446564000ed427c59f355d88442c,
0x39dd4091a9001c07121127026855a70014b329ca5a8f057d6a0029b40cfd62594565ef7c54320d6a,
0x6be398c4350d9cb72a33058117f4159342473df80c830878be001897bdf10d1ca8cc110c9fdb09af,
0x4891044d8761285a419aa1e91946455cc915796a0eda76451e3f19fa6d745ba2186da9461d080457,
0xb1cb80a230589a0fa420321625cfc49cf357800285bc7817ea11e4a0e812fad95c1e77a5a65b0f7,
0xb09ef7c4250ca3b57800699827b5d4079a9001fc7f41a040e75a800461115fc5761dd08e6316c435,
0x7021109813621aa0019f66211579a16259b906515a9af6a679078247b4e7644fc409745b83b8861b,
0xd8087c5888543b04d028449557800479aa7b41e9e5b26c5ca8e8360218885413256116ec0064597,
0x28006f1e05f97079de9790c95b15e40d063f5a16259b5aa41945bb699a97b5b26c5ca079cf8e834,
0x40d063f5bc7818966d945f97079de9945ef7c5e43256c0d1ca5a9b26eda90280057a280287c46092,
0x7f90a33cc685635269b180a725fd5e000e4609347508872db26c5ca060898d50a318920000aa6c39,
0x578006259b5a8e794572079cf6edaf418fd6c9ca730920611e5595e22092002727517f6ec000d089,
0x4457f15d87742396c55e390f34d0fc408885d20c808d425e14248005592c49c885d20c808d425e14,
0x2240a002008089d27400391824d2002209d8095e001bc7817ea11e44f68319cc97aa81a649240d18,
0x24a28670392cd3d00dbe324cb6ed5e5588872c9d5fd184599b39db1944188d5725ccc64510a6c9ca,
0x6714b18c0a001bc7817e5c1e752cc9274009ea85a427ca1e919fe7da00e4551563c0920000a9ea7c,
0x66e51079736ed146e15e000929fe7a9f0c6002286f1e05f89d0009d8a19c52c63248000289227628,
0x701c715c7661db80ba158dc950c5cf40a2c3209c7fd5e0018966d6a9441e6edb86bd06608005fd18,
0x8e637ad46f951820a1f96080088e240b9bf002b50565460800781e4325ea5798240d18445d067db4,
0x4f69919d5e670cb6f8c96edb84510661d9f6d1af71dbf609184598939c527f2390615e000571d9d8,
0x66ce79462a1068d5cd754507b88e1d0ac4e728180d9880ac00752006e04141a446bd6a104009ea7c,
0x66d6a90651105a99e41e7b5aa4790266151028006e1af418410019c0e4b300dbe5c1e75391845989,
0x53835761163582b0008b76dde2f80a27684a0e813195e0adbc781e45c1e77a54e3256c4611668589,
0x1bb750357617f359165440040d1867d985fe11291d4290000903771ce740d186d17f740be001e7,
0x15c76760627f1bf0ce4d8d415290002918966d6a945af5c8fd7b113359d8698db479346444269ca4,
0x780ed76dde5fa8479283a042b5c27a9f13da64be73d5129088324674d0e7391034612c67daf6d1c7,
0x6bcfd358ae851ad3b8033d9de944b35c9ec2cc0040d1867daf6d1c71d9d86fcd642d876095e001bc,
0x77de33d9763ba9b0e503735a162594952cb0e4002cd510dcbe705de654f62cc006e15e6259b39dfc,
0x18a512a800672cb770b3001db77cf63b5a210de3a98bc5d903735a162594952cb29000292282cddb,
0x649c05fdb4740b3000432a903461927017f6d1d02a80068589650409526d7bcb300cf62a9ec4f572,
0x801f93406001510dc2471e429340618a154082c36835099ea282234581e14a668e5870180040d18,
0x6f1e03b5e4779709ea7c4f45ea66802cda1625947f1ef7cc066bcfdb34d66c5d8850355d0fc28235,
0x656ac771c10dc2d7c2422ac6741439001bc780ed5b17079c353258844ca90e4001e4392909d0acaa,
0x6504034905af8a4001bc7817079de9325845b12262d8672dcc0e49d00228275db3b4670003918d9c,
0x845f2b327a27a7c4169910a802780062c0672caa0013e5327a9ece1a6567a009d18d95ab1c664903,
0x441226acbe001182cc571d85e9e9882f00010c9e40cb376ea63d89e00189650405099f64aa6711c6,
0x5396c611146e2662f8c9085ed07a797518108400669026a997645fd69d0a5d2210442172821002d9,
0x2f1896842117994509f167d92700d87c91466587338d5762360b05288c210027a6157079de990e41,
0x2900017994509f1649c0718d87c9fb6d19995cd576007342642780019ca42a80a279bc780ed76dde,
0x1ed99118d58c0aa000fd509060ec7b40a69324a4079ed6a19e9de2361c6f148718d86f0027975183,
0x64df12a8005c1e708a521bd9f662111d5d4078aab65ed3246f001913f1025f16e64e2386dbf71df1,
0x6149e1bc009e93a540ec2f00066c7c5aa411046f4e8ec550aa325ea1101e092521bc0044d107b0d7,
0x5f1273f0f3368002f17079de96105e649c0844d0076317b80933800625a194d791bcbc5c1e792422,
0x90c246145e66eba541937b1ed3246f002699bcc95400040d184459f61cce129778e5d06c5b471dbf,
0x79c2239d4044dec36c7a76231129161c62367d9e47950000c91e1cb50059500001be9a63dcf93def,
0x27800775e25f9db77cda625a194d791bd483b1502f1575c1e79f67b0889e1bc00a087ca067f9f170,
0x760853180036970539186249e278009ea7c17a7d36800249707a54e5b0be6105e95594105427c992,
0x324ec0014b2780aa0ce9a04c69fe7b9f170b65e77a54e3dd6c4611644cbe329ca61d8d5663b50c82,
0x67d7f61dd0105b471d826fc41001896859b63dcf906517bc1e7a9723b03b64d3d7b0c9540004426f,
0x79951001a163d8590d50001bc7806f19ced76ddea10c6084416869a63d5090c5e614c60010346111,
0x6869a63dcf179ef66e2aab1933fe6032d570010346111105db635ea3d865a985e55c005411163584,
0x66c7c3a58f73e818a8cb1a9de9fcf79f222aa159b28905d10824000581d6419b8564000855155d89,
0x241034444176de33d8647aaa66348b10c41000903686358043652a65089000151a685e5800002a83,
0x77224a8d7c4208b0017e1c1db1c00000da2771df3c48b000ac5f9df67da234c701c00019e8455d4b,
0x5f87077e534e9a25e4aa7a0cb1c0006f9a264ddc43424ae979938d3001489fe7c22cac67c706f9a2,
0x7610a024818d4d30002407a5222c001c0512fe9b2b0700018f73def22c7000da2771df3bc70000d3,
0x22318e436728461485c13a1d3c4004e9542a8c97a88b111af3f506479b16c9ca6459e70089844cf,
0x3993c4e4e81695521087449192dc3b000e611d554a06b398002689786142000fd4191e6459e84409,
0x39e523c59fa6d986be8884475a4991752933f102078f25f16e0ee1b7bdf10d23b0c9d88c03572c46,
0xb5de77b42222dcf39e52291af3f5066c5b2729cc8e83408c1a02012871fa0b808001a834d7079c22,
0x2ee933c808001ec0213a7a0c97aa4f22c446bcfd419b16c9ca8e834224140490a7e97c6fc0800170,
0x64dec7b4c90200052140721ec6a012000086a03b5227f9f17079c2239d409a51335df16528815292,
0x4800626811c1bc780c67897e76ddf5aa535e408a698f73e887be4f092baa486539ceca4cf25a412,
0x771df3bc08001bc781e25f824ae9ea94e3b5e482760357f830aa8126a11e644cf5203b001ec7b4c9,
0xa51388c7a1c00067d9e47844000512fe9b2b03b000084d5314cd8f73e9b3f5063608a0ecac00da2,
0xce1145a21644463f22e5b8700013a550aa220d3001e78c4352ec005227f9f17079c220d5d839c78,
0x4835325d822de8290335c1af2ecfd6c62e5b8fc8f4a0290006a0441c0d35c1e72ec35760091280f,
0xa169090687a4408641316268162dcb731fc0edbc781e25f9db94d791c1ec291e75c13a7a08802000,
0x79149a1b8290006245e1bd9462dcb7c435760d8354fd4590b67cce1c0009e8bc4ec3b0028266c7c,
0x650a4049a81107e3f5066e07b362579d6235f0717610a0d4db7d9480f84400192702aa1f87e0018d,
0x641515813b4ce9f00da2771df3bc70001bc781e25f97076de77a6490896c6153b1c1314cd9063dcf,
0x3e185ae4967042d1c400104d29ed3b104009e8da4ec211c000774080ec441c004b64405045111000,
0xb6471000431c04140ea63dad976c5b2cd3b1040068594102d9672a6105dc62dcb1c421b24410013b,
0x409106a991701ee7ec3026a151c400105315067a9ee7d1c5a110185b6641ab19a3fc410010316ea6,
0x34c00169d147cf52d8ce002796b6125d10a259882edcb0d82c068dc8116f2f000060a9730960019a,
0x3654a8fce51ada45a0d30011f3d4b63094d34c0034cce4fd391ad1f3d4c2338004c9362108723119,
0x6b99f099c76da097f83133a8634d621ad1f3d4c20c400b406b230e35986b0028ba24d3b888e45512,
0xb1ca5d2134284d1ac0061ab92e9162e0bc07a666b6125d10a259882edcb0d82c36cdc866237696f,
0x9a031000fd4786b9e5ad6b9c425615858360b1ca5d2134284d134000901eb7dc49a0956b61585836,
0x108004c5419ea7b615945c1e77a67d90e419416c610e11c6d9b5ded584314504d649c46ba790901e,
0x1ac0067d92845fb7c842108003e09e0adcb62c2b000214ee7b61699906801c442b64fc2697425e16,
0x6257079de95b02b0853b5267b6158438594a6641a0071275ed1091e1ad8b4504d0840072dfc2eca0,
0x610e149511271862ea159083572c2404204084001c0575c1e92edcb5398b4ed116102b001a10c470,
0x3b4f65daa06702b000416f1e03b5e476dde085034617f7402b4c5419ea7b649c45c1e77a67d6b96c,
0xb0805001916951e1ac002e69e771de00e581340076de33b4f65daa0670420013317831000b376de3,
0x95ca47aa3b209d80d4767f9f6954260c17088eaa9f13d9f4c9215341adec769725d251850480166d,
0x140420014110c2b00021641514ec310ada16518f1f9cf7bcfd418d81edb822842135bc780ed77824,
0xe0c873c70001f07d038728a614000a018b72dcc0e44d0004040109120009ea7c4f531a646aa01f0,
0x21c00169d1274001993f168b6ab4960011945ca325000198874f06600091252471ec00140ab1d800,
0x2daad21c002794d168b7aacab000cc312ab2780058945b4487465171d0d931cf44556b6386038e26,
0x88c8725962514662311945c74364c74e51518066000962509e2753f25800a1887a2e892ac948ac5a,
0x5bc168c887002ca5b1e3421745ba178cc986b4c573df69da5e996707bdd35c5e708a42062318c815,
0xc9d807108098b187096000229081821dd88c5b60f571881d30e8988cdf60c8870003009a0988d71,
0x11eab3f98c6c1e527400589452307f211041fc0021de77a83d5c4c3882090e8986b6337da6574cc5,
0x2789411c960013f53686a24600009da1a8951c605e04781d0c29c470005aab6ab2d0ab00139180ea,
0x78c642c5e77a83d5c4c3882098383a261ad8cdf6995d39d8320723088a1c03242b61f41fe8b2ac60,
0x52a261d164631012580043866724967c2d89082279dea0f571882090e9ad8ce650801c8886600096,
0x52896000961749d4e4ea1a123639e56cd076d6d225800a188ea25473a86848c9d000a5a1a89b4d47,
0x295393a86848d01639b5794a70008e4486851ce33896b29400a2c961805d14ca53f917a18ad34689,
0x29cd83eca7001cf7c2d89b027052398dc0c88a170e8988cdf6315085d8b17261d259625152f2107d,
0x4158662eb97ad9a1c1ca37e421ee471d822038687a88d58d239b18e051e58e5b90310785db5b39fe,
0x29d034011a16d8662deb64d9a416426107b37c707290e1d8b058ce0378fb1988c00194100d2614ff,
0x16d8662deb64d9a415841ecdf1c1ca4387658ed1380de7c0fbb6066908b02d0004e5363a88c7c2d8,
0x23422038a558ed1515cf211f07c6d89b027052398dc0c0561788e1db38b17f9e309827001034011a,
0x88a17abece09c0068c2140c7c2100059c8c2d194100d2614ff4158662deb668df1c1ca9064791876,
0x8f04c2300009c7d5145d7c1f42782700027a2c9d4e4ea1a123638c4795f06ced829d079b0148e40c,
0x314b14204c00055aae075b48c0002758a8b1807d6905d7c1f40dc552328623a894494a130270013c,
0x2304c0004c52a266308c7c47481d125ec4c0004c231ef7c5f4360143ee393540c852220ead38ce1d,
0x2c5c98749625800030208d48e0013c9a9b5acdfeb28d878cfb1ddd83548c00286a244c9b2d8169f4,
0x78eca130003f4fb3808c0028b13096155044648c2b44c001ef7c5f4360fb3543a762308ccc542176,
0x3a96b3e504464ad29400275473a86848d6b5b4f981ca5000e33896b27400131451d104464d11deb3,
0x23a2285ece2303a261f6355d88c04c2968b25894180684e54727427000682b6ad1a0005894529539,
0xe9088806479c3d1300065040349853fd056198b7ad9a37c707287b906479187623422039ea58c27,
0x9d9f67260e1fcc50ca8b422302c61c2ac60278472501c00064075e388887376b31a0008ee3317c8f,
0x1c1ca4387658c8c380de199772c20990a5291ad87c1f41306879dea0f41c17e20889ad0e898375d3,
0x3b4f6656ac705c6671dc6482e07190400d2070002116709d034011a16d8662deb64d9a415841ecdf,
0xe99063dcf419ef90c2407adf7103d72836336154789511c00b00170f400211670e8006706309c00,
0x67045b3047001bc781e45c1e77a6456116c66c71b65ed11d92701c67ed9626805855670c2aa11c00,
0x11c5b59c4c0e90379048672cc0e8006484c719961300064111635847985b00005a6c4c0019461447,
0x3143a00103659c1719913f17423e33315cf7bc240deb172ca6908188c98805885849636b48c11c00,
0x7a4c96116cb651344122668ca7299364186916511358524447649c0711a727197854fc0c08f7d633,
0x120630019063511180006f9e06705f000e954c276f1e05c0470027a9ee999f4e10e8276f1e05c1e7,
0x4f9386599846211304267b98804c6300103401a36413e19800672cc00d7079de95b0121813e13103,
0x1c400676ba3f5ed8ec6b70082762aa0c0710004c4f87ea69351a00018dbc7917079c666484c701c6,
0x62dcb7cc358549ab65131adc42707b0019063e9a73d064d424228b96f1e45c1e77a56c1c53868c05,
0x10a9965a81106831040052d3d18d941a0714f9316247b672cc11463001bc7917079de968d6c0140a,
0x7bdf10d1ca105bc791a30159b02a839458b72e815ca999f1701ecbb24913440d72a5431040009e7c,
0x79de93256cb6513440be299ab6351b8ecc0209d8aa885645431ec003f48c705961c4004f931a1189,
0x908a729bc790711ee7c9f46b4e1533a441001a30159bae8e97aa51478c95c8c07b2aa1ac6b00170,
0x6599846211304267ba3104c270004140d0019996641e409c4209c00650416418fa69cf419ef4d46a,
0x8c43372c58062569b1b36dd17430b7104004fd39570eb0e8000e86309d9213068701c64f93811de7,
0x52a3b644413f02c0d47772d6e315cf7bc2410937061c78c87d250410024d9b0554650f2dc42001d8,
0xb66312edcb66836728168ec11315cf7f4240564d11c0011d5a54c3ab656ca3d9a64d13a38ca69dca,
0x79041a10c667d7f15e83845d08e5af6c5275d22186c479f156ae08576215204958ed051a44700170,
0x10937061c78e47d2502c0019f15e1b8e5882edcb0d9ca058117f5f80542493415000c93a52a285bc,
0x400076231162566e5b745d0c1f45d71cb77f5f86d66c095caab4bd108000d82c0d477729cb045fd,
0x162566dd171f45d71df86d02580a3b0cc100003521a0210800268978582c000420d42c72c24041f8,
0xc125b010001bc791705b1ed6992c66a515cdd06bdee644fc5d2210543aa3e8e528100b04276231,
0x7c002349390ad80b5cb7f5f4475af2663b73a6f07d73948150005f675183046576c4752d3d0419c,
0x645d9c5af0b184e1c1b5043f98a07e590552a669937c5f41d2d893415001b96ddd841c3572d8c,
0x804257281f760261de238711714c0f8e410000380d1cf0940072a3b0cc3272def6318aab66a6d41f,
0x888ed3d822195a64604b569530e995ab1c1a3c2ea394a1f626055e34a59a64e525ccdd739c5af1b4,
0x6622237559ad173381140540016c6044685799eaa4287a4688a2a92a4cf2a2c5ea318766010771de,
0x19866e22948dd7485664def625444cce04518d611e607c0032cff6ad9a64e527bd895113354546,
0x7f40c000c3634be03800656ac704370e1cb7280c07c15030000880e0800c8d40c001465243154025,
0xa40cba0e87a4688a2a92a4cf2a2eb8624909f15f039eaad82208c89948e78712e3745c731d6069af,
0x7be456258551133080008a99c07c003b4f667015001dc77a223b4f66980c5694ba115068d9f1d685,
0xa228aa4a933ca8ba318961def10593a10e731a8357eb8215d89f03372d70062310300052d3d64d70,
0x73c256619b0305f6742422de67aa52055db07dbc79172048ec6982032513488ca61285a423ba1e91,
0x908b0541f799ea3f6526f172048ec69820478c965d13488ca729848ec618844e51133040000418f,
0x11a7c039ea93a34089870525239dfd375d66c9cc0615b4fd393a80e0005a3a11c4909f0600017d9d,
0x4f6ac1251b0300032cf746e22ab15aa115068da1a1690a0e873f6a8a4688a2861a4a933ca8bae189,
0x46177741b25780e000b0458d62b9d887cfa038006400c4010663c2573d9b041dc778ed3d9a60394b,
0x5042ba11a302a836998b72dcca04ee9fe7ba169057687a46883c29257dc2a4c795d8f278d26038e7,
0x6b048659c1719867ae999f5911341c72dcc414de0e4df58c140014b655a571967649a340c100014c,
0x500039e522e0dd8481f001c2734830500004014040006484c7193e9ed959f4180010040c669ea7b,
0xb4ae39c050027d9ed3e4c5a3624053f5ef7c40a66ecd62dcb7f01407c222ba22852120243314a35,
0x4fa7b615867ae99071cb91e46135842342279d63b3ac3881210f014001a3210053f531b358b72e17,
0x3d80e06010650400514b656ac695c146d670140500014656ac695c1414ff46cdf66870728764d005,
0x15dd788bf2b1a26f8145314114405000105c2d979c2f050009e93ea6c3b04000b66d70380019ced,
0x2bc1f001a3111a1070001805b799eaa169004a87a456ca228a4ea92a4cf2a2c5e2bc6568d1806000,
0x1819c0c06000775e2688036f81863c250701f5c04f79de94516c63412060009ea85a413aa1e91,
0x800063e9a651cf0810634a7b9f1351c4d86e1804c2582c8cb1154b080006486871a7a9ec729f420,
0xa687e4d67a9ec729f4050006016d187a93819426000673b4f60806016d007a992131c64e19619518,
0x6487e719359ea7b1ca7d06000004026e9bda5696771de0159006020775e2688032b29e649c665826,
0x6951e080009ea7b61570a8de77a67d90d84680ec40aba07991712df08000060ac00da23bddf06000,
0x4a3ba8c827613a7a0850ac00081384d59dae9ea1c48a361b81963b96882761700d67c4e9fe9f4cf,
0x4984386ba0788b291659d03db7dca71023336133f51e1e9ad255d98617c080004e135ae9ea1c48a,
0x61570a8de77a6439418401d14919ae66e68078123b1a001c00418200ae7a9ed855c2a379de99f643,
0x1959f0ed3b84570340098c4180018fa699473def090186f1e05f9db77c1c081921f9c4719fb4d67a,
0x649c071996460c17b818081db786c15f9a23bc07000261969e4ec032cddf68820001bc7817e76c26,
0x6016deaa1690a1e91a228aa4a933ca8b1799d4606576de1b057e6f0b568818000071805b401ea,
0x6ad2161285a4287a4688a2a92a4cf2a2e8c625ef64d48560260000868408001db786c15f9a23bc20,
0xa4688a2a92a4cf2a2e8c625ef64d485600700020098650800000dbe04aa30ac00689df2d57ea8d0d,
0x4acd12dca345c080019001c1863c2566dcf6748b799ea0201f0ac206f1e0a8cec6824161685a4287,
0x3c8085c13a550d420dd82164f02c0079e312edcb088360c1ca06dfd7e00b39a4d4e54a168e8ab6ab,
0x1bd115257a61d98129d08e5af6c5275f1bf88e1b71e0d02e7a611e95c00b00285a4287a4688a4a93,
0xa099812a92844bba4d703ca7c4e954ae088645133f07a5f22306c009e97079cbb0884a2014906000,
0x5f00d3f1d99a4f335cdb225d849dff6d89980418001a84b1a094d7902d8b72c18a1690a1d52a4688,
0x6285a428754a91a228266177128b0a49d02ee936bdb25c0f27f27c4e9e8ae0887b17994c1788e1c,
0xa88393c2500085326377b06e94c1f3ccff3f0735f20d6fc200012c49c735f20d6fc1f0018b72dcc,
0xa481a05a937f5bf88e1b71cf205c0894c080013a7a020094f34b01f94c0b02c003f1025f1bf88e0d,
0x4454961d985dc4a8e5d06c5af02d70b640e79de92ee3172c5408984a16908083672a87a443ea2242,
0x4450064810719707a5966113e4c69b1bd3b02c0053141145bc7817e76ddf071a340d1867c1b0606f,
0x461920429b67dc05c1e784422075ee024bb8c5cb3418b4ecf8618e190965214db33d614145905800,
0x1b0a0845ee0741e00078165cb06c00b640e048186d1651e1cb62c595841a002799d01e0600068d03,
0xfc8907cfc1b0c0845ee0241e0016e2063307c005841b44cdb8c41e3f17c8609842dae9dc1807800,
0x8c40f0627703c00325130fcca7280f080fc5f16eb180f0019e302117b80908000078c9215d844e31,
0x680040d92701c4069a064dfb26c0f62e8072dcc2ec35760a90a50a44d4203c000794f6d0d09865e,
0x3c0068193646493f17c069613251399c91ac41e6b48c5941f215d806800862192701e0005016513,
0x271ad8617c3f19e1b2d958dda165cb0a40b0000f659c17182e0b6d872d927c18b0e01ab640e16561,
0x4fa7a9ed867ad7079e999f56c610223850e9092003e8267577a050374192661c0712116d1ae4950b,
0x4280f2ee317d8db0a1da040002a4a87300f000bf2b010011beb041476c04001bc7817e76ddf02c16,
0x71165648fd479ad256185f10a03cdb8c414002826759ba048b919619e43e7ed923f51e6b4958617c,
0x5941b9098697dae84c23728117c1f422c0d03c000601405000451256180f908bb72c5903c006b9b8,
0x32591679fb8443e076427b8092edcb16561a0004002d9038120400f586800380003c14659c10b8e0,
0xa580577407020046f1e002d7e76ddf6501c4fa7a9ed855c1e77a6999f6490896c610e1039a044102,
0xcd18459a16259b7f01388cb85f4529362e0916e750fc6bca0828c052e3d6a80700001009ba6f695,
0x5d2518840d02c006259b022515c808001564d0e4024007b1102a9ab558080017079cbb0d5d815c19,
0x845d06bdfc02d2c039936452d41407001ec5ca511880d73e210dd74835d935c0e001a63cdec3f172,
0x17c1576c270314c506846f1e468c2102a8362dcb7328101e7a9f13d9fc0602488021034619867d7f,
0x1809221ec0217240d189459867cba5fc627426d6bdfc034178700600001009ba6f695a580501067,
0x6e9bda56960140419c5f055db09c0c53141a10076704300d9da0c0aa058b72dcc9ea7c4f67f1a9cf,
0xa56960140419c5f055db09c0c5314101d9c10c036740a62dcb01970b64bb288571f1180040000402
]

private def ch_2_2 : List Nat := [
0x4026e9bd
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 976 72 0x3000000000000da00000000005bfc0000000000b7f8200200200000008008000201000001000801810808082081911200000100180101010000111003130006e092201cb892c00000000000000000000000000000000010000000000000000000000000000400040100000000000000268191008081c4000000000000000000000000000000000000000200200020000000200000020000000000000022800201b88498070a0cb00004000000000100000004000000002200200002200000200006000000001020001002202200000000219422480162298000000000020002862c0000200444471c0000000004410201001203698000000000000000208400000000000800862ad014000802002400000000019998988800104124305ccccdcccc00000000008999988880000004105cddccccd4004004432400c92492cb0012412e877677776ff00000000824024824820025820804824820333bbb9bbbb98000000000000000000000800008000000000000000000000000000000000000004000000000000000000000000000000000000000004a00102b2cb24b2cccc9c8cdc894445455d4144c08115004cc080100c4455540d0444c4c014044044454014c5d4c594cdd5cd5455d49510d5d58405d4959544c4c4c03ffffbfffffff5607
      ((0, Nat.shiftLeft 1 125) :: (Nat.shiftLeft 1 127, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x84f71002a2b4e17b4c001447293370002a1b0dd5b0c00976627615e60f07756058f256855dda876f,
0xd4210628dce05aa34000d81d9368c30f750023c98e05dd0005a96d34773001fe7e16ddc8008fb0a,
0xd334ed3800752b4abdf9dc2fa5316a3c06f39652a35981ab3c745d25df760021987375c540f9324e,
0x24778002ffbd9d5ad2af7e54c5a8f01bce594a8d6635223351a48362467556806d39cd72f18ddc00,
0xd4b53de0007370f87198de0360de922325238274c6dcb3915ade0009d679018e094b18231cba495a,
0x6e9d88a2fede3780015d95a05de400776259542dad4279148358376d5777dc2afa89d553f78d3b51,
0xd898b639b34577a001d8756fead3777e5b25321c3970d73b5cd7b5fd876262d8e6cd15ddc009019d,
0xb6b509e4541883bd960dde427e6b41a37a11f0d7374ed4752d4f77001b28730d7374cd735ed7f61,
0xa36558965b815607ef3c745d25ce8d0002dad6af09e92234359318087e8d5aa8d001a3d562889655,
0x41a45ac625dec2d09eb5a3400bf25b8177b0014c502423c06f3949294a4d7637a2e70d7374ed4752,
0x9333c0877c002285aa2286692dd4359331503f780022941a6b40655dee25ddc00de377752b47e68d,
0x935d8de8b99acc3c3626955cdd3ab1d442fd4aafdf0430256ac561f93037df400dd68c9e7150700f,
0x3c0e524a52935d588a45de8b9ad2920bc83abd60de08c66378001d4ad1f953140908f01bce524a52,
0xad37f1a37ad4c47d474ec35cd11c00bdaf30be453d77f00352d4f53001d8756f3df800531409096a,
0xbf0fabdcdd3b70d454c5ab523c06f396528677cdd4c393b1503c4700377df5a3d562889655de1f9,
0x5ab3e10c5aa468d001a7685b87fe5e98774de5dda34479019d6e9d8dfa28896559aef3ad2b1875f9,
0x16980de000de0399331b0341ecef7800252a30359331b0341ccef7800097948352364c5558087ddb,
0xde0006677a3977d0005f874c3c3dcdd3b51d4a8d6e77887c71933780016a10e91de0e4569dacfa04,
0xdd4000e4249331b0341ecf37f000e5a370dd49cdd3b51a340099e269542d09e45abeb04124dde292,
0x6721fa34005ab753915a769d1cfb37810249498038b750030d7374ed475210e91dfe52dd77cc540e,
0x96c5f2e5f87f96a5821f80f1acf85676973a34000b427916af4124da485f2e4c3a35b9dd6281c64c,
0xe43594a8d00255894fc9359c96c5f2e6017f96a5821f80f1acf85676973dd400a3655894fc9359c,
0x7fa8d0014c502427877dde28ddd427916b04124d8969217cc3670fa5558076f3e16a911516a87e4c,
0x21f1c64cdf00095625bf25b7fb78001ddada02a368d0023c98dfedd400a35069142795625bf25b,
0x569cb9e3180199f0035cda35eda75fd876adad16d8f65645946dd1366c0062d8edb19b67db445916,
0xa30e214d60db00036c319e6c70019bd334d73751d4a1cc34e467e1fdf24cc4aa20de75019b4002c7,
0x10620645de07e09efe6d1996cb7a2524c3921fbb95a865d1b1f6c09074cf1601a849a2c6a00252,
0xba8379e77d56ce037252db0e2865456d000bb986864923c252db0e221580a488de000053140df6c7,
0x38a520e4249333c87dd15686a00199de897948e2de8001f82dbf9b4665b2de8e4b1e02e021fdf24c,
0x97a627fda46d7751a95d959fe11c007528d6986a6d255de2256725b871fe581fbde99bd31cdc34e4,
0x75da3d5628545b4d334e1ab51d4e8d001cf72e786d000d7368d7b69d7f61dab62dad161a80011e06,
0xc427c660c0938bee040081a5e989ff781b569a6d7fb7ad306a66f80001cf6d2759f0e9de8007fe61,
0x452129da5840381e0800e01a16e1ff97a6175da3d56688165840381d334e1ab51d4f80001cf6d37a,
0xd4e05d474e963814038000380e0a0697a627fde069a6d84b7ad306a66f80001a7685ff985d768e68,
0x6d2755448040381c42058454255e10804e9bbd988824e2fa1100380675a47fe5e985d7681a3d5668,
0xe0a4c03e20aceef7e781000230e652acce87e6efe08007a5e558664681a3d55e678262d4f51d39cf,
0x8c0f93382001a76e1e09766275dd8d555e58664d4dd5d474e73db49d55120100e06fdc420550a01,
0x376b3ab41104e8c090389373817e11001a0d55e09775376351d395e73db49d5d57795120100abf10,
0x985e0785a6d615e58756755de7f204d4f3bd474e745d273f7a9d5517f88e3a4ec93142bf7105d9f8,
0x681b843f83001d768f55d4f51d39cf6d2755446c4025557a6489b8100240675a4845bae078275e5d,
0x975009546c57a6489b85001a7687837825d75f8168c6ad31cf6d2755446c4025557a6489b84001a6,
0x97661781a643f7a3a4ec931b27f957300505097e7ef107e3311fab3271611a09ac4f86001a068de0,
0x5460b7f8ec932735097e881f889a554002d67050aceae7560290b87001991ab4c73db49d551e15d7,
0xd4f818e646d474e6e623915cf9d48e954838997ee040075e5d985e069b58d5b53d474e73db4dea75,
0x80a110006a66d9b0034c78f7a919fe84142e0800681a36d5116d400e1b87681a3d55e04465d98b82,
0xe13816d5d797661781a666f4ce09cf6d37a9d5517f8ec932735097e8a5f889a554002d67050abae5,
0x93206cc49cc4ce294824b959c23889956e50005030310c447e0b43693561abe0405b38b9400e0211,
0x9d7103a55a3b0c093381001a1691b566f4c75dd49766173db473675781a6de8e97f95756a6d7ecec,
0x7e772e0400d4e1dd474ec3dcde080095781d4f51d39cfdeb107f85c9cd5e89b810006a6cb4c73db4,
0xe050f82d99deb4ed4f51e0400e047e57961991fc89b3b747821a9b2d31cfdea753a4379315a142b3,
0xe059bd3386846e5e0400d5b81e1b4cd386ad4753e040073db49d4e9568ec8a24c6721fe1800845d4,
0xce0369345e12c0012db91b15e993828984b0008edea55c420512e7357a2612c0075e5d985e069b58,
0x8970f12c008444b12c00d334e1ab51d4f87001cf6d2750884b665b2e146c5695e586647f20489a55,
0xe155e9915a89a553a70f0da4d660b812c00e05a068db5d55e04465d98b876d04be1a2866151871cd,
0x386699e0975d7761a3d555e9922854782897810004b69da1e13837825d75f55e1dcf6d1cd9d46c,
0x9930d87781001a068f557825d76022579619921d7a3827f30dc473c0d089935d2661b92f8e55db84,
0x69381e1f55d59d77965d781b8d604b001cf6d275e06117378475de5975ba781a66e08e955e12255e,
0x4024d6615a2e1b800380a368d001cd776f387782c3711894342264d9a198814be9f1b80004b9019d,
0xe1a11b944b001ff97a61819d769da068f557838773db49d46c9ae8d735dd6e2f3676269570f23836,
0x641ff985d7681a3af8836e00097a62781a6682c93a7867fa7c6e00012db8685a466f4c81a62781a6,
0x22655adc00681a37825d8464650dd87566485ab8a85dda34007e5f18faa0adc76844007da3f6e206,
0x1f186a81e10001a0e5a954c7c78100255b308eb3000735d4c4eb3adc5067380001f9dcae50008e,
0xcc49cb97805097e37616b0acc8998d88384919d577ab365850047816731b2381ec428c06413bbe8d,
0xb30008e6467c6238fb810015e99226e0000a35d797661781a63a786de95756a0b7f9fb3b24c9cf3b,
0xe18007c6238fb85000e9e1b7aadd5756a033b334c4c9cadc0075e5d781e16995e9938085aa3b31d4,
0x68de079ab754628402559bf858994312c00736b7663868966fe162650eb700255c3c364024d568b8,
0xe05e157a64e025577a29e142dad427806455a9056e00012f4fd3b4d73db49d5b8a359064f81b31a0,
0x36ecc003817615e9938075616a8eb7001a068f79989b88464650dd5ae2e8859d89928d0019064e0e,
0x8620254996372cc002648e5d8b700085ac2b3246525d5779fcad196cf1f81bc6e5a2cc001f1e12dc,
0x72e74a35d17fa5e9877969acc641939a781e1543859deb0a8d0020badd8db72cc50df1e11f9906a0,
0xc519f0030fc34fa2283439284a298a29d4c2f0819319fabc7167c00e1543859dea86c20014e57656,
0x1de7a2a167df180a3ead4f50bf7867c00525f48133d76d9f8719c8a225955015a97788a4572c28,
0x67c008a22595577406cc001f180a3ead4f50bf78b000069ac567d437c6028faa0b00f57e22296d9f,
0x78662dd59f799dda86c050d497d204cf5da76d54b319c8730fc34fa0d24da128a124a75d84d17b38,
0x5316a62a2291492a488d9489660de13ab39258008f263dd2626e1b8002258730fb0000752c299269,
0x6e228896c09570f6638850c96258007c7858fa643d7880014981096991e1cf5da76ecc258008a61d,
0x859d2991e165a6edd0866721cc3f0d2299f002cc896c072e7466314218860019064f8167da068de6,
0x1dd67df1e178890655992a4784ac65a6edd2256737b8702fc36f62299f00143525e8755fca873b,
0x50d49859fc9933b219d267c008730fc378078596229437c785e21f99066ea9378accac0bf7cc21b8,
0x5db7b00225c3e1d2dedca0a84cec8c745546e000e06b79766167da6681d4797756e19c89655a8f88,
0xc361db7261dd5b88719c6e0003937b85aa1779963954c86370a9f8900264b725d7873b659d2744e5,
0x43f70e2616e115e548de9e4dce2400b726e97427957788942f67308df3890024650d49795f47f389,
0x27b8c001d4ad2a5dd615e2c006598de10de37279e2800699a0751b87c5f98fab4a82a5acf7580996,
0xd538d92ef67765f85ec0c202f98b0909df596f8a002f6be02fbd800741cc9e38d0015a619cb9e27b,
0xe3b8bdd74fd3b787359fbd98d77789e280099ad88978e0038586152e2b4cd35cdd3f504238bd5753,
0x96e1c7fb0d580e57ed5bcedd2e3c0050d5e7c5f98fa41912a080b8a8e6dc9766109e55a90ac54b8d,
0x525b87d1fc6633b871d1c3f0d5503438f7b936821345e16b386e0007c5f98faa0acc27957708959c,
0x9f71404fa532923ff7b00305bbe13904ace3c00b95fee2d6d84f7b0034fd3b4d7359f6598de278f,
0xdec007c5f9e2f90002648e6dc976617a1e16e215a9aa1a8ddd8977b7c5f9e2db800149dee5b0b78f,
0x7762589b7bd3f4ed35cd637896e000e4246dc5dedbf7bc2c2d09f05bbe1390618dec0076261a9b7b,
0x9148c20d6067c00751b88f263dd65e98605adedc85aa87d74fd3b4d7358de25b8001b885a33a86a3,
0x681a3d3b4d776117359f63646525d57d2a185a64b725d786669ba25b0255c3d980b4b7ad682a1027,
0x9f05bbe139061884400762d8a982d09f8fdec00992dcb62a60b78f09f71404fa532923fe110034f,
0x9e31801b7b003080be62c2427955f58965bdbc00919497a1d5a86a3775de8976f84626dc77bc2c2d,
0x9e31172d547ce5b0c4379328103e19b938f0018d65a1d1a30de240058583c2df409e8faa8ae569cb,
0x1927377be274de3350d4f548730fc34340824d17b2d0fa8fe3c2796df57cd60dec00976aa0f275,
0x90644a96a085dd580a39e064b8ce18dbddddef8f63789d4dcdd3b5084400d334d73750b0353d538f,
0x8440097e6f7777485aac6e000e29b8d559f8463c98e6697f747d6dc776ac8599f00215845f17e63e,
0xdec009078b85e187e16adec0009c2dc16ef84e418636f0023c98e087d6447c5436e1d47fa69aa216,
0xdc77b77a5bdbe5dc1dd0e36759e3110de4c72c0f87ea75de18dec006f752e2800dedf05b5f57faa8,
0xcdf92001f57e2f0bb82fe4400c23900b65b7d70cc242fe400098b070be4b7438d9e17772f9000246,
0xa72ee540017319e4dcb5517712456a17377d03b3569d0cc29cbb940027bcac9e1595be4c000501a,
0x72e7b0ff960038c1373ce53955516072e7b2bb1827a8f011f4a74330a72ee5000126857d03ba6033,
0x72e7b2b89ea3e9d7d398000330a739e5c000b6ee866810c6759e794073940016160df4a3cae56986,
0x77a4be465be5b8c137949882fbba19a04319d6790733ce5f9812685a45f406a9dcb49edec0055160,
0x3948cf7bdec008e66077b940022664f4cd35cdd438a8730d0d24ddedf18fa419138b85e18e4202,
0x550d612685a45f40464ca74390d652e68009882fbba19a04319d679e5c1ce633c12691e4811c6b99,
0x96f990b6ee866810c6759e41ccf39ae55545839872cae0cc29c628fcb804e540017319e4c5672f37,
0xe440064f4cd35cdd438a8730d0d24de56182b239a99d09d71107409a079500152bab8ce344d92f91,
0x7c63e90644e2e17e42088ae5b8e78864f4c78f7b0039164260d338586390e400080b953d65bde391,
0x8652e44008222b99239981e87994363df18f90864cf59565b89790001d4a86a377625ded4357aec,
0x6c10ee600019473537990039565c8b1947350798001132107b5ff9500191651ac44dac0000d93039,
0x76796281ccf3989339913c525355c195186c39a0018b638651c08b5354441f99003986384fe6597,
0x27190232bcf1cb5683ee6c4f1c18be6800e6d47534d2339845111ee6c007e8449fd8e8939b00085,
0xcf32d02016c679e0033f0230ec64280573de740013c7062f9c001dbcf429a1015e470d0d24de6a81,
0xcf15a03b9ce67989303ec5c525355c31dfa7ae7f9722497000a068902433a1391e75cb5683ee6f9c,
0x51d4d7b0d233a65b7a1e8780031dfa1967fc9e1ec9c000d24de78850767962b9707030a133fe45cb,
0xa13170a428cf61e000850718acfdcb5683ee6e858798b6386551d4d7bcd233a2a9946500363d8327,
0x56865000d03318457d62478cc0033fe7408a13170a428cf6850000ee7065a079b0f95a72f3fe7408,
0x3432d0f95a72e74cfc1ca0409a14650002a05a4d340000902294a7987a4e03ccc19681a179b72c3e,
0x91255a82a99a6178965b7d560bf1f30be8fb4c6574275c40239300f19400d735e6b365e6a5cc3465,
0xd41cbd4d77d521f85e4c906ab0ddf184c2f8fe5b5b5f5970002b081aae1e001437c602e17888fa41,
0x2ab0f3fe4da28b96288d3ab39194007c602aa6de00149531f43e8aa3f28aa1400d35d0e378f9d678,
0x2a9da76e8f5de1385d6daacd9970006fd8fd61e19766273757195deaaa1e972de5254ca16557d204,
0x9834c7438d9e3858a5cb50d7789a5585e41aae130b6625b4d919400786de98aaa5261e7d2045333d,
0xab1d40bdb8aae1385d6ac9c0067d439821185a2984f7b5b56a6fe17aac2d3666297000195dd97190,
0x85540dd5b8e5c0067dff97a06cfc00971f68fd0650242c9dd57fe61a85d8856169ca5c0026085aa1,
0x25ccff97e06118561c84f7b19752d516d993578a7585aa17aac2d36662e60007da068fe5eab106,
0xc5264100a20ca16aaf2f0bf99001cdc3f967c798e6000906447db8167e1185617dec65e5a648a796,
0x9e27b7d63f911f17c1634fd05be7994194c2789b287140cb2f0be06816efc1c27e6000e05ce74318,
0x37c399321fd49bbe6800981ff7565e816d17472b0a30e0528325cdf7179900255e614e5765672e74,
0x14e5765672e749e27b7d63f911f17c1634fe26e6b81991d0e68004194c9089e28672e6606cbc97,
0xe59f1e6df68fd065024289b97c9dff75661a85d885672c9c00cff97e5c00e078067e1185465def9b,
0xd82c4b10007da3f911067c540909e8e5d90972557fdd598626a85d88567297000d334d42350e639a,
0xa0b3902c379333cce2c4e58bd8846251f4b31f970014d570c6e580062d8e6a5156a400d8848181ed,
0xe5e138fa419128faa42785caecf55a099cbc50650016ac0217aac2daab3d76d7372e789ec05a288d,
0x9738167e11641ac856dea877b50d49e41f48139b195aa9566460f0273629c3d4c8758a24a4d031a9,
0x9d399e6000e0797641d5ade61ba1fee5c009737998aac7861699397002f2bb5e1e0255be42797000,
0x780aa0f9c00255be427e6800681a3806284ff990034cd3727d3f27001907fdd597aa1de6166b5cb,
0x4139881a5e98ab6ab1fe7fde1858a76aa6f72e74e65f04fd05e6b9c555f43ea8ae600076cf8caf0e,
0x14e57656e6397d3e8dd3b97002087d63f911f17c1634ff9741797001f684a3f911067c54c50242,
0xe64c87d6a86691e6160b244916b38124007f87496da609c2da4aaf3e80d6033816b980019f25896,
0x786169c8499570f09e1c2e69267198628979488c2358012400895a3671d48730d3958a17cc3a0c24,
0x97a6125ce594aa10bdd8c3616bbe6b9ca1c671988a2259570809c83a4960230490020697a62adaac,
0x85a159ae717805a00327d735ee5c65d3f4e734967da3f911067c54c502424124d7a049641967fdd5,
0x781d89ac5a002acac82f2aeabb240081a5e98aac7fde0786168566797dd719400641ff75661a85d8,
0x85a15982dc9767178327001f68fe44419f1502427a06516b4c73db49e1cc5dec985a15982717fe61,
0x579527c785e22412b260b72a4e5c00c9ea1755d4981bfe1629782625deaa2ae41aaca43656de5c00,
0x783987a327756a1e5c0050d5e7c7887e63e7a6a0215ada05cf04f10e6000d310873db49e1cce5d43,
0xe026495616e1629b082d752b5aae5f09e3e85e135ab99002b77565db09e1993980039764196ade5d,
0x6a577c4cab9049caaca455d480be3fc00aea288da080bcf338b13962f62118947d2cc7b0800781e1,
0x954eac3c369358a2e6c400380991619570f85b858a6c27d2040dc369324d876aa5333dcd18a76ce5,
0x8794ca15779570f2ae410da4daaca42e56d3675897f5787354e780085a159bf9d002deaaa1e53285,
0x8ac4b0ac20034cd35ce73db49d750e7b809930f8a61d5dcab906ab2916d3675897f5787354e7800,
0xb79e97865db721575e6fb08007a398e665d989d7e76deaa9498133d76f9ed71ac6ab5e735cf6d275,
0x954aaa3ca45b53f2ad00aae5a0be3f7d61e00143579f1906447a57e7d4af962c400397b094357b85,
0x628ff3e8fca2b1600255968ff935f58fcb917c2f0a316ce2a205391a20ff002deaa949879f453285,
0x20710a882303e4ce5c006a9cf6d2755442285e28906135b7165310120710a882303e4cc580029cea,
0x9d5b4d4022546178a24184d6de5d4c29f999565a3fc379320587f58d53573fc003e8fca2b9900101,
0x7c02f8fdf55b5aa001e19766275e1e85a6f3fdf190617545b4d31aa3fc00525f48133dc5b4cd35d0,
0x968a40be3f7d56d3fc007802dad6f509e3e402f9969f08780097662aa9d76a9b4544ab40241aae5a,
0xc5800e60ff3fc00821e99638095500969aa000ffe026495616e161e98aaa6ab4c6d1512ad00906ab,
0x2ae416fe5a292055b798003809925587a5d98a16e16aa75eb7641bfd31b4545002ae41968a48156d,
0xe800073dd06b79f00275c4019930943b1c5e7800a85d564260d338589a556d21e97662546aa75d00,
0x85e28905f184d6dbb79a346a20b79ea92853fc006b5966d08f3a951a9217904a47c56d530d1e7aa2,
0x34755d4f543024c250ec716c2002c2b11aa3ff16e6216982b77565d985e09c6d1e7e75e834c6d151,
0x96b9a09e3e7c316003949c6b7986178a2417c6135256dc179a3eac209c36a4b16002a4c4285e7aa2,
0xe814953305b8dfce78ed93013ceea2c6c110781ca33160034cd35b4d4151c5b858a6269542d402ef,
0x9683f8168f509f0c58007839f9d7166b590659b4addd59848f3aa55546a4c4226228ab906717c613,
0x815bfe6000c5a5d989d7add90981bfd31ce74275e162989a556d0225254cc3c36935517d0164032d,
0x7d2a3531d56434c739cf6d275c3d510da4d0310005a5acb43fa3df05b7987839ac143f0025d989d7,
0xb5426c86c465d916b910b080015c5917550b1000755d46fdaa002c46a9dec5b809916195616e1629,
0x65d916b910a1400b08d1d434ed375c6d1cd658ea228eddc24cc371b6a61f044d007b4aa0e8c7d41c,
0x655c5a2b996d1cd228eddc24c0ab0dc4f1b0474a870152775c07b386a683a30cf7d41cb5426c86c4,
0x97661896a6a15f17e6a5a1400526857d0fa7f1012b241a133bcc710a9e137496dc1413b094b3a4a9,
0x7c785e223e9079f98310addf9976a4a80ac04d52a078d21596a1400c9daaa8e26e03949c79f9d6b7,
0x3fc3f776c2a15de50d5e7c788809e1976a075d8f73e75c401d026810fc007a5e857ac20028550d5e,
0xbab16000f4709bd10e85001d7075c2a0409c47100d90023a4d568b8d4b546ef57d6f58d64ff00381,
0xa582d10420cc35ceb1301182000be93a8606443bbb9e000370c42d93281e1285bb900709bd75050,
0xc5a55c42a4170ab568e92a68f7d39e60ab5ad82fc58002fb9e935c23ef9e0038a6ecfb894eaa74f9,
0x3a4a9e7a8f609f46080050d5e7c6028fa41912a07e593d334d73db473675d40ff975e07863992e18,
0x7863991a167c6028fa41912dea80ff608310b681e1285bb9002adc2a99d46080095710a905c2ad5a,
0x85b9e919dea85d470a5fd5f8f608007c6028fa41a80ffb64310b681e1285bb9002adc2a99d4e7800,
0x60ba0919de7879e99216608007c6027e6a0e8000b7aa1919d5e780064f4cd35cf6d1cd9d75060a64,
0x948183a31073f4c6bce939315e8c008fa41e86a42ad5a5dca98828f00c04c4ba2000270b6b5e8400,
0xcfa400255a92fd2916d7fa7c33f38e8d4cdcc5f9364eabc340670dc55cd3a595e8c008824c93839,
0x949cfd3035655b1a4891e8c00345005b5f09f3a49d5cfd31b1e94003a43665680a49cd07a52c3f0d,
0xa861d811fc8572c97dd79873b749d1e8ba3809f9ab582003a30b7a1916afe955a5de20930370e675,
0xe799370b57e3fa5001a4901d87555ee8c00783586095ec59e1901820018269240675de785d599161,
0x35897e15e97a669240761de57ba50031677a4692df180ba08fa410bdc288a17bbba6002a1e8f16,
0x913a72acafb3d00c31920bdcf73440abf11c480fe9c005697729a20a3c0301312e9c00809f9ab7a6,
0xce5cfd31924015a5dca63fa20930353a28a6bc033930d3f800088370da4c937388805f533a800241,
0xb72a1579618561d811fccf72c76ddae9ba73fafdb3ca45b60520e7c648d873e75ce0226bc00ea275,
0xd51bbd5f5bd67aa002a93fc76c00ff0002f20eb55b4a41da3eea400b739e85ba7001a49019de8dd8,
0xd88e9324d569773609dce31307e8202cbcc44bed51bbd5f5bd648e00255c42259f37a3ee4d2fb52,
0xc5ba764dc2e774cd36aaa86de73db4736759e3505264608a047d1cccd3a9914ff2916d817aa40037,
0x93838046833fc002f8186ecea3b64c5181181291ce00d6080078465ba4ff001829766275fa5775af,
0x9364e0e011a0daf002b6ab21597e6d751d77fa7cde8cf3fe4292ba1b6710a90ac35c13172a260a4d,
0xc42a4170a42b2a26bf168978a2fa1c5694587ccac4b31273160026d7f8d19f37abb8cf04d82c5800,
0x928d7c58370d8279324de978a400f4bbb16003a5568be2e311e940087cc09b7117f8b89f3a500255,
0x3fc0070a5fd5f8fe940075316ba667b65de858370d82d9324d92ab2e94272938abb900c580078642,
0x911067c540909dec580023a0697a627fde064da4d3358d35f68fe4473db473675d41f13ffa575f16,
0x95710a907a170a4ae599854ea9b5687f8cf108e9cbe803801ed23ab001e177ae9ea8000fc5a7da3f,
0x874b8a4a806ec8d9481ee9000eadff50e4677bab0019bd31cf6d275eaa4690a4781a2941a3f99c7e,
0x919fc7873be0264955d274629e842d5deb0abd00dca7ce927573e7663071930509d800e90363a64d,
0x2e999e2989a559082d732af5dcd1eb000919e1e0264aea558a7a10b63eabca4dcfa4001ff50d49,
0xa86159d99be934c819cf6d2759e2b69b5fe9f37a298cfeb1e11fa42c408117013abd99608eaa4d82,
0x95710a907a290abae6ee8542f0664c9b43910b2fe9000adab58182d0be559178088de18e676003ab,
0x88fa40002d1fa67aea238a63e29248bb8abae8009263988e298fa45923a40b47eae8a42aeeee9000,
0x73db49d7a481aba957101eae9ae45c855999b4ea7fa7cdea80298cfa4c18cb4a0cbc973801e91748,
0x114000469103415ce3ab0024c938212e33bc9045114009d7103a419931950e442cbfaa0019beab4c,
0x8e6238a645921522ad4bbb82fbc1fe33faa73f4c6546a3a4e43be521721ac54d0eae4c114217473b,
0xa82d084d82001d475e5d9858280a76e91ff7e6a0acc451fa64e0223ac0d000255a93801e8a478649,
0x810fd2a68ea4c0d063380800cc37af00140909deeb80060bac819ff97bad00143919deeb000809f9,
0x7f3c0201ec7baf002043f738a380dec00099de11fa5591ea4c407a84c5cae5993a8ed931465a011,
0x3f10c447e0d8279361c05babec155519cc26647ceb2f84cf0c02f0bb965666547d49c16313ae4e2,
0x40217b822941a3f917b07d4f2947213c0b2667b1003ac81a5eeba29205068fe45b4faf0882393011,
0x44db7000ad2c15fed000ec9c01650e6ddc95ed2fecc00645a270109700001484412141ec800bc2ee,
0xb2ecf21edbb5701b7d7f5d6389044f1c72609ecc0062d9ad775fed8001b4691d55fed400695b7,
0x3ca222ad5a2a4e9a3c04c4fb3664e0c9a34ecbb5eda34001c06df5fd75941fd137257b8d2099fa34,
0xecbb6edc0094b2f07ca12671356ca3ecc0055651264f0cbfb10014fb7eb92673acbfb184e3e906a0,
0x81338eccf025fb09215b85ce0bb95ac6e133a6a0c9bb7701b7d7f5d6507f44dc98262c9fbb3003b5,
0x8d0008d2648a6238fa4884e17bba340020697811eae341e858a8d99ecd55ec49988e45cbc978d000,
0x1ebb393023b4c81c0ee085e340000f066d3ecc000b47e0dc369324db4c0fc461c05b2d8d1de7314f,
0x77bb9001e11fa468e64980a2988e3e9164884e1752eee0bfaabc3b8002062672fedc0008a3495710,
0x731e38997787a17856abeec00ee267e015e956290b7b9eb246879cc78e155deab85fba002029daba,
0x7d72fc981eef8005a1632a5cd85693c4fafa8418083b0ef4008a626503bc0002d1fa678a7ae90940,
0x1724291d99205068fe133b4ea932d3518113f68e03731cec9defbbd2289ac4e470013a4892a52042,
0x3424cc7b727570eefbb000180aa4d0a80073615c4eb90d02093738063bb003bb95710a93bc99de1,
0x14844535417b5d690fbe001c06df5fd759444c7bed17def4008a481418ed93251b4e043f411a3bb0,
0xedd5a54703094973824c8fca98571b06693ae6ee2fa13a8281ef7beed8691d55f4edc86cd2f4bc00,
0x89bb9957bb001ccedeba920399331085c19bbbbb001e11fa55c42a41e85c664ea3782aeee4856e17,
0x15ddf5405700214d7e77d75660016651d4a49124000691d55f3b93b5f7bf0022988e3e91613eed52,
0x1234251214a5000ed997b12770001feffb615c04c4ac46a197d7f5d59800a084a491fa599a8a505d,
0x121a81d55f3acee4ed873b800ed9b3679156cc00d7f5d9dc75a518e454955f5d63262794e77002c4,
0x2a3b66cc75d7f5d639152557d758c989e532a000b104811124505442a0756a0a800166c36776cec4,
0x4ab2dcfb3855c3ea4cbe2a08148aee2a00092152ef61738151bbb1ec99cd85419ae4eea068f01312,
0xeea0691e029dbbb99de11f92f95710a91191e82a172d0bc1994ba123a8de4eb3acbe51090978fe04,
0x1513b8ab904a43b800341d44893aae726856129b5660001e383484bc00545422acd1a88ee0025f,
0xe924700229206677847e8e710a920641a3f171993a8ed3b8d07516648ab956a159b44233f2f4bd66,
0x3a8ed22a51c4ca32773aa500091c7a77a551fbb999e428a6470016650152809ccaea48a90ab545d4,
0xaea4259a942a000785e399cd0ef25587aba002029da7600229206677847e95639c42a4170ee665cd,
0x8a48199de11fa558e47a8190659b8eb625fbd62859800dd778bde567f966001cf6d2759e0a891e76,
0xbd40097f75ae80084e17bba9400276909e178e67c0bbc957750b7a18fa135aa178a2abbe61591c00,
0x59800d21d4856b9a8ea11ebb90015d959fed20005397c4fd17c78001e9de956480b47ea523e99e23,
0x72e747d63f85e487879c57b0200215b8217bd42d1faee99f028c70200255e3af50016691fae80af5,
0x976612a2baee566e3a47c09660022999de11fa39bd5068fd5d959f5e3800eb95280b025395d95b1e,
0xc7800ed7b614846e597854d21c78009e31801b020014e57656c79cb9d1f58fe17921e1e715e91c00,
0xbbaf0849f58ff033e0970e64c6641904717a205603417dff3607a79c79c06df5fd759444c7b2097d,
0x9562596df3c79f08423e912a0c0cf27d425932fcecc1125f17664b2a0691076790341ecf31e002d0
]

private def ch_3_1 : List Nat := [
0xa78d4003beedbb51d46dc6d5f5881e3273cee8009d6790181ec4f3c3900d07e91a0a197cf20e7000,
0x479c0d81d93681867ba703bd6df0fd7c16d772d6503e44c7fa3d7b0edf377c59cd72181015350b2,
0x915f584e940bef077c0057adf81b0272dcc267b75515a0931e0b6d3a52ee8fa440964ca82223cbb3,
0x929e72e749e01e3832b6647817393c5c5c0015456b1ea7800edf2fc630201eb2864008e64988e3e,
0x54a029d85c97a0657a69786238fa45922940bc5c0024773615ae6e085cd47847e9562596ddf81a19,
0xee9c06df5fd759444c7f5ec7bc3c16cb7b0945814ad1e72581002fc96df591c0097a69818d400140,
0xeafb02cbb16669e002ee88a13906a091c7e53edf8670209025931cb733b30455456b9c0743693681,
0x373c07b1bed7b614846e59537b52175a435d0c7a7800701b7d7f5d651131fc7b5eedf0030fc5016,
0x323a7afcca69e001cc76e74cac1ec5c000d82c9e41e3833766456bf0003bf200da4da7adfeea91,
0x9158185e289064784c7eb42f053df5108f2cbc240964cecc1187f17a79cb9d30e078e0cad9915a9e,
0xe59537b5d690e507ea4300274078e0cad991e056c38780025591e2591c0057a397871e0020641a3f,
0xec7376645660400b7e43cf00da468eeea793f429c80e0953353889cc4f9c0001e9e71bed7b614846,
0x91c7e09d4fa7981b7613b42f07d442cbc2409717933b30461f1e1cb55323bf24de730f05babec008,
0xcf32b0440d04a916040017229206d33531e819068fe45a7a47607a117000576567d69e001cd856b9,
0xa13382700dc0edd0014e5769e8fe4472e7441a134fe17af248779cebb71828b2f090250c81e9330e,
0x91e253f24d96df5581f3b76dd001cb73173bf0000931725c39931735559972e7b810fa17f1828735,
0x811cb264e3cd554a243bcd4009dab6ab242531e178efc9eca1cbedd0b4278faab84e175aadd00255,
0xaeb0f0b615162d3a523ea8d9988c85cd72f8655b354922864dcb40c86400090f00955b4be519d31b,
0xdd7b9b7400865e1779e39dafc9d27b530a1cbf1707973caddaaeadd856190024890a029d9dd1ea55,
0x41735785de73ab6c639a28a26cbe7207981cadda604009224285e769bc7a88ef9cd4007361986400,
0x243c12f94679ec03693416cd400785de78e72e8647864008654e57656a7a3f911cb9d2127c13f,
0x9169e73619cd65f9be3c83981002471fba11e9ddc3ed3161992524c0473594b2f28f18c4fb138f35,
0x2981002ba5985c170008a78e41a3f9169e86647173a1777350025f9be3c83a19001818a48141a3f,
0x7c1e17793fe0255416f9e8735002067fe62b7581cd54054a76171dd53a9e8fdcb768f81e32bc3a83,
0xe7000785de78f809916195676bf274c3f14e86455321d0ca526648d24a92e380057656a7a3f91249,
0xeec008e64890a0288e3e9142fad5ddaea94ee400cd5cde3a399224289a5580a7688e3e0b5dda52ba,
0x7a4ccf00f0440dc8291eebc0001c06df5fd759444c821e579efc00740ea9d7bd00217c09cb73177,
0x18235000ce348736155fd0e351cc000468ca3bb202fb66cf3cd7c67d758e455795d4cef0400094df,
0xc5030effc09488df064c0873cce073d775f6cf61d887300073e5a3519d7954d151218e1cc00ed997,
0xd88f9324d6640f2e7118d40089a23c3d4c527005b61d872047d4426673d24a4d76c0cef6fc5ce74,
0x1cc0097f74d0c00856a1aabbb906bcaae130be3f916478d66460e231cd6a364730038d7427556c23,
0x72d4eb325bf02d308c0f93073002058056df0000e725d98b431ce49ee69e1cc00779e373873bcb79,
0x742759e31072d4e776d308c0f93219000738a481e521999239ad5e14078d7425d98a759e1e380b10,
0x776ba77e2596c73002dd1cd4357a0286552e3649a7bb998ab6171dd170008a4814071e86639976b5,
0x586fc60e04c533d0a23fa79f58563c1cc00927b9a7a19001435795280b8d92249a7bb998ab61fa55,
0x2648e6dc975e11cc00d3181170738a6648e6dc975e1170001cf9c97662b7226865e3755d873aa3,
0x9570fa8fa660662b7615bcb7960400aeb74b7400cd47ee863e915cd855e860e3cdd5f06496a41581,
0x6064890a498666280a238fa9e9d9ddaea9477c2d9565b8945c00181579e17625d6040087626755de,
0x839da5ab3e4145f9370b0b1df001e8855838f1f58fe447c16a4170bc2ba1604001706a66dff1ce29,
0x97662763a3b755e77aa1856f2de619001e157961755de813a6a854c6054e57656d229e8fe44b45f0,
0x755de811fcc6aa1cd5e8855838f1f58fc39a0c1002b3c1700053b48a7a3fb443976a83cd80acd400,
0xe1f82805cdc3489661b9394e3949680905ece1df0005c69240675ff1ce19785df579618824c93a1d,
0x864007a1836e9df8962895782e8645d543994b560d758a49030b15acf9da864008f375aeaddd56b6,
0x7855e5861d755de811fce9a195395d95b48d56d1e1e0ede5da72e749eeb6cfb368045f07968cbca0,
0x24c93a198640097662762dd5796177a04cf5dbcd5e86e973895dae09a0d6356e7000bcb79cd400,
0x5ab0fe082de85cdd3b55abeb0d475210f6ccedd274573db000ea00f9e715395b91d36c390db56b6c,
0x83b7976ab6cfa0117e4d5a82c416fd77c007a1836eb6cdd5df93755e1f8273434c35df0022889655,
0xe8645805055aa19001a49019d7fc73e71e157961875d577a047f3a686620531df5395d95b48b45a3,
0xcac1ecbca0355435f223915053540089a551f9618133e8664288e76914d54158635400755dee9ab6,
0xe1d9cb39cd8737cc3702391cb56b6c0014e57656d21a068db583b7976a627fc73d5629e1dcb9d27b,
0x6999cb3b028737c72f0d568e4e70007fc7350d5e8a5f99d9e11fa557764868358ae9a675356896b3,
0xc355a39117002c045352667b90025596e254b8001d12ecbc740014357b1e9d87e9562977625baa48,
0x69874ee5606721cc34e438a521e1cb56a1f4b7121e00050152baa029d9dd69874bc117ee59c8737c,
0x9495a0e64c87d170036c6d59bd33757534d737511e15ee71e11e0008184745d0691778e85017754f,
0x673528bdb245c008737cc355a3912d001d0e35e39e152219cb2050167154ad778871ddc35a6390e2,
0xac387895cd673024b5cb1e0006d59bd31d4d35cdd45178e62988e45baa480beb5775a6b170272d2d,
0x752b5681dd45c001e25d98a06b754357a0245c737e5d88a623916480beb5ab9dd6835869ac575356,
0xc3e1d871b2b14001ce2989a3345e42526c776204e0b3dd575676f585cdda4b400809f988e45ac02f,
0x89a33c3e1d871b24b40078ec57438d9e08672d9c8730fc37110d08a935996e4bf391762180099380,
0x745dacdac500173569d233f3cba800d31cd21a3989a33956c51fac50025d98add4b59bd31cd21a39,
0x8a626956428652d002c51a99b1ce2989a33e0a55d57561f82d7535860d61776047f276abe42346ea,
0x4761cc3f0d228e29505c0020e7752e9dba19164241a0e0012db163c98f75aeadd68db5839dd1ce76,
0x93416163b0667b11d000171df354784b6067fc47989b566f4c78f75d35cd8cf51839a61d3b95819c,
0x9da171ea5556b0f0b437480e9162ee56d99843b74bf261e00020506916d308e4c0440fc4710e8436,
0x1d00080a768d0d5000811d2d31f8239331003c74002331e0811d2d31f8239331003c780024292202,
0x1d1e3779cc1e17785ebcaac239302d067101d00020506916d3e84239331003c7800078356428a474,
0x9301103f11c40270da4d05b2dec2514ad5a85d26906f084ddf000d5503af1e0d5001e17314f4b400,
0x5220e0002d0de4cb4e94bba3e03e22840f20c711c9a81870e0c85992c8b200229205061e245b4c23,
0x209135f45600234c371207fb5013b615c57002776cc48b104c57da81d634002a0a04098640084a10,
0xaa4c93b2d0e423914be4aed388e518112ace33e83b24159992161984ef0b4057701b7d7f5d6507b,
0xd31e0735cf6d0a89d67875c2297e151d2b94b4d577e4254ae080a76edc9985f3a568e92ca55c43b3,
0x91a4880a238fa942a000a86a31e8740015ec787eee25573f4c8958f6306a3422d15c00819ff9899b,
0xe00451f8450021515c747518f735cf6d278ee264e02558a633c3c2d8746a2a1cc77977aae1715c00,
0x50d5e80ab52042f9155288e391cf8d66cb2001e015e5f75dd4342c28e64680a7688fa48f9f9ac2b3,
0x570fe001a26946018879570fe0006a66e1d755d8a87a6586047f33dcb1db768fe354001ce6f34000,
0x396504ba4ac0019d101b5754a8003f9b3d7f5d64594209131e5793f8003fb5fd75916506018879,
0x3601a23548a49f00c68c77eb5ab4fe3f80004826c85df00008c84fe4abb61112b189a865f5fd74fe,
0x57d6247e3400252a308da380dcf20eed8671b5565417547e0e000444ac5283800755fccf33807a52,
0x425c3002772e953504b32cc005355c2ce770020e07b3c036918d3b6110525054d2ea0e0006d1d585,
0xcf3287f60057e53765fd001c39ddb720913d7d6cd74f6891f29fab90019168b5dd7e77001c3651a5,
0x7c96c7c800a32910780dcf21b001dfab44854d4186dfd9488da380dcf06774f28a55f27f40007a34,
0x77e1b7f4000bcd99154888c317c2b983a1b7c8ce3495f5898547df2001fded9b31b75fd758ec7115,
0x5871bc4e0410241cf734271572e0feaf00f045f2ad602f01fd916920a08d94b21dfc12a44d500031,
0x88e45ad42f35400798d08a626954d5d31ce73db49d678c3c220dc369324d7321d56d7766500ef4e5,
0x6e4588c319194c755cceee41396bc84f1b83b007c800ad6ab80bbb918fe0025f774b23563991a02,
0x9361d665fdaa9f23f82f91623919d5733bb90577ae5003f800775deeb0a888e450bdfd002aa3f82f,
0x80ab50be4588cf58e473c41e9eeebc03c239320e001de7f6397c80099161e02558a633c3c370da4c,
0xc48232f8b7b4fc0c901404a912dc002508ac4e0e001f2aaa0e919e9757bbaf23508e4cc400f7c800,
0x735cf6d2759e0223f9f28a48140797956391cf94ad71085de98095a52604cf7342760e664c19324e,
0xb4f1008c0f9304500152e36392a2239142f3f8001d0b766c73756297f64680a23916b50bcb70034c,
0x7865d15800115a4900ff7fec211400158459766275cd5854b750d5e2c9dd63d8273e7566cfe20501,
0x544d53baafb3c710de75655cf354000b6cfbf4a40bc395b72fa0d05109b1354007389dc48b7001d8,
0x781e698b3d769517c9b173e750dc23bf6af0bcb700100b3efdea5f20025dcede07480ab45e5747a2,
0xcf1f8d00075ed1781e698b3d769517c9b173e75ea022bf7380b85f935fd002209331a2dcd575ed1,
0x5b5056c5cfc40199331a354d5002af3bb73b3e137c21ee85006c5cfdea75a00370da4c07a52a4850,
0x7f2a1e9b2c2dd4c355cec3f0d0d24d17c4ece04e001fd9773b781d2b45e5747a2546340b6cfbf4a4,
0x456dbe700815f58fc31bb68386fba9ddc32107744d6f2dc0069240675ff1cc565796177a1d75604,
0x9324d968b788e3ebe5f02dc00eb2465321e9766278dce75c22c3ed6875d5664e5c6f1310241af1f0,
0x96af97c16f002b6ad4b20be453d623957108e5cc56cfcef64d664bf3540057a64e02558a5000dc36,
0x85d22002025bcd58a48148a39ad5cc77970354003547a54b8d926482bd425f91935400955003d63e,
0x91943159e3731e1975ce75d2256fbd665b1af217342268770f2dc008d4239331003db100229e5cd0,
0xbe5f04640015a4991a4888e3e340af5bd42899195f8d50013f961f034000d31cf6d2759e1512dcd5,
0x3e8002dd9b1ce293555e587809560446623eb24687a5d7573d75ed176ad6545002dc008f8d04025a,
0x373c204003e9061e1268fd637d47a9687800248af3ae5014c73023932b65540fe6b103e8fc09e92,
0x921de4b47800081419268fe45b4df5108239325acbc0f87c111eb105c301b7c36934f2eeb21a4643,
0x2de067fe6266f4c781cf6d1669d678545d708a5f85e28906135087878797920450007880a76b4081,
0x7b1bed5b062d974385c003b30624ccb43994b2f0d4a0a2957ca5f3170007d399138001704b1144e,
0x99d0575d9297ed173db49d67884c22e684e555db730f8d71ac173100b437932d30468325d8a17f37,
0x98a9eb752ee6e0817000819ff7da628fe44419f1eb94053242ad849ab10493465785e029e16342f7,
0x1704bd3f4e1274d17df68fe44419f1eb85c0028d7349617c001703fe0449eb1de7c785e22449571e,
0x932a2e28502040097dc28a078003ae50242ab1e185a67195e075ef770905194009cb488a1c219400,
0x16000811f4a2a880ccbbd10f2000ea4bcb70015dd210570896001e073e751e1d799ed98602d0dd00,
0x4304a439355c9c651d29471eed0acb850f20003ac471316016a5b2da143e2833a3ca54594330ee8a,
0x1ad62620906399e424fc0018b669ca424fa000f23e98b6690a3c8001d46b588eb24159639293e800,
0x3f1ca3e9344d94d572243da70d01ea488002409857d6289def994fc000f23f10c129883c8003e875,
0x9465435b2dcdcf24892943a0f4e12c62d8ec7090160004b10a5727d67a2a4b000645a242929001c4,
0xc64c9378a3021f1426da8aae7f8c41021896a7cdea8333e8007b3c2dc5858d7010c99a46962ecbc,
0x8977109e94bbaf0a88d11940034065259e073db4206759e078784d775e4a3bab2a90370d90009fa1,
0x265ddab3a1e764a501e14b54fc631728f2f19400d63a5264008a10598c81001d4dd61584eaca8ddd,
0x734991965577625ab1b88f1407c14b3eca628d54595cb76a04c6333274b7001f33e68a28c000b465,
0x74275cd03727713391bbd6c990002de85e18faab992138616a358007da067fe3f91262709f120458,
0x25873e7a162dc00cfdcd26611709dd8578f8a225b0255b7b57d4a4652759810d6cf5da76d7756973,
0x3a0eb143e9cd6000b797a6181899a7b79911f1343ac50c78e9c99000b72669e8fe447c4d0eb143,
0x1cfa0eb14385b9e438007087840228201e0977109bcf2809f1a8219074f2003ac50e16aaeaa2acf2,
0xf829a28580021f9331208c9ccc522000993fdcf6d2755450e7da068fe4497a627c5ff1610e000f2,
0x19655dd62584e154bb8ac2ea1ac9fe873ae0f0ac9d560c371135ea27cdfb0d24d0612252c4dcb738,
0xdee154b4003429e9112c000ff6d15135c00dd748dee15194007da068fe4497a627c5ff161cd3fdd4,
0x67cd698748358001965eb6c2f2052da794e95b79911cb9e1f07c7ac91b0aad6f274027c2d2f00211,
0x400360dc2de861e9323eaaf8ac2b71a48407c313de833a0b442ed2f00073e83ac50e16e78730012f,
0x75e5d7812f809f18fa41912a02acafa914240031e2a8110c43003ac91943525e173a047d264b6616,
0x1000dc2d9338aa88503c8002ae18a91000dc2d9338ab5050238001cd93d334d421cf9d750238f2,
0xa8ad4860780000f08e4c4d00075e5d985e023a417c646730f2c42a4b64ee0664c3b1c53a8ed56d2f,
0x73db49d678d407875d2f976617508e904f27c6a450ca48596da9cd14bc0070878401e02025dc4134,
0x3ba17a9a718593600310a90ab3ba410664c290ec5b5c5346a785a643a8ed56d350026064f4cd3508,
0x749d14d9ad6598d73e754d4370b64c3baa685a649c4ea85d5ba88514d400d334d73e75d41350b4f2,
0x78136919434d5d5c9ea62ae41a9ca43456d4d4007c5f98fa41a80ab09ea44d80091943525d57f33b,
0x736758a217a9d38d3750e2a1f8724ec45222f957488006598ddc14c3a8e59930d87538001d797661,
0x7c641912172acaf97e73781dd97618aab27bcef67624b4880091943525d5c9dfca85dd63e5f73db4,
0x5f8768061664b7aa95cf6d2759f1386f78a87750c7f4d1a1964e000152810c710300be9393800122,
0x59800c42fd4d02fa8a17862ef533c03977a9f31f2fa4e30159001f17e63e90644a82172be5f9cd42,
0x8156d5f800dea7cc7c5ecb7380f829a296f002172aeb22bf0c0beeff037a9f31f17b2dce03e0a68a,
0xc657e5bf7184d6d366ef629c3644771ed415116449d590012a62d0d148465e58a0001186d88001f0,
0x5a7ccb7380f829a29660035c6598dd4e1dd434e73db4565000d8379364c8814c3971b59a41a9c0f,
0xf0061000360de4d93061302efc47c005a7ccb7380f829a286100241a9d7e4d02393310c461f0da4d,
0x629c3644771ed415116449c5100159d334d739cf6d350d4f5459a1786061c42fd3024e0bcbebbe7c,
0x85b3ca8ea17486163e5f8a217dc641a9e134d0239316dc161f6f78a87451d43195334dd71963971b,
0x4683a31f50731fc6cec070009331a3b00aa0e8c7d41cc9527002dc4d216a9c610025d98adc76022,
0x9324e3b025948be7143538d76a130d1bc15ce15900196637708754c3a86f396fdce029a137f49cc0,
0xcedd2072a2a9c19932163b264714ea3b55b07000565966341cdc264530ea07000d35ced4353d521f,
0x727573f4cd398dd435307000145e0b458f97dcf6d22885f71906d684d6db8f0509f100a81318661,
0x42c0018618530e5c7cc02fa4e42c00d334e63750d4f52d550b144004d7554893891943525d57d1fc,
0x24650d49756c2795e97d1fc992168762ba8ea197f7a9f1e09742242f100d8379364c5be203954c,
0x7208145cf6d1089d5966350b7c64185d31dea7ca01221b25d4d81c00264587847d0dca3d5b4c122,
0x962c28e6468adf19061810d93d310810c001cc5173db44237a9d55aa019663522e10de10c0010d2f,
0x781dd97662aa6aa75ca970b03a3c831d9347d148c43115843b0da4d874b8cd1bb1f0eaa745100208,
0xa71e4488007052942c008fa41912185ddcc92d0b776f685851144006ff0875e5d0b42feab0942c00,
0x42930003b548882189be6690a48800489fa9432a791220010bed5976a35d42909d81c8d892f0016b,
0x62c6212b1d491fa4d400651122097872704771eea565082931001224c11220978c11ea48800695c4,
0x12b1d491fa4880095710bf4fb935342f809a2b526ec2b3e4ed9333ece31306c1f94a914bd224c7b5,
0xc9a2595437488004d4360de4d9328ac4e200af3ece01f94a820340bc470f2f8f94bd224c7b562c62,
0x6400094e894931001e07765d98aaaa86ab75c225f8a92902f8fdc2c016db6c1d36042ce89d48a80,
0xc2827c40be0a813937ab0d30d144003ee259368a0a4f9d10e3c37130589dcb73a281350002d06710,
0x734e9145f191943525cc859f45de18489bf715aa75e5d986a3a86a6a9ca92916dc14cf4c64c4d78a,
0x856714880050d495b5fc7f8cfcf331c981e9489d38f134880064f4cd35cf6d0d79d678d415156a60,
0x87246c45d5184610025d9841948a5fb4f55dc35487311c370f2fa4d0d122001d4489f17e641a9618,
0x2a4a4a3d310025fd561390753d504187313c470f0d24d2f841001d7b706c97f55862209055ed51f1,
0x19f4b061001cf6d2755455a734e97146148841751317c5f9906a5862159c44100143527277d2a6,
0x488ed586fd3a2520e44100177c21cc91a4b7c6440be62c27aa48800930415df087301998a4b0bc41,
0x9e55c2cfb28d31001cf75e7597f55b4f53d513487311488001cc610fdcf6d2759e15a3a5c510437,
0xbbb0709d35001d4aa2159c63c9aa18859f0a894bbb8cd2994f4c554595d17f33c4c4007ef3c74a4a,
0x98e3c9aa187c2a252eee3346e7175bdc35ad5b541364d40f0ac2c271040097f55b4f8f84f713370b,
0x75218bf3559ae4ae3fa1c2d22000417d9ff8fe4497a617c4d08182f73708419224d5d44c6a885671,
0x4d400c470dc3cbe934344c4004b061735ddcfdf67fe3f9125e125f10bf7484e155aab2aa2abc08ac,
0x861777324692df17e42ea82e4cb4540fa860b800906a27c42f91afd76136001f67fe3f9a03818e83,
0xd374fd41081052273db4782759e25d989515682275dcdd5753d51312e21c93436c41344d6b7b7136,
0x736751b26bbce16e26a1488001ceb7b719663753d434e73db49d5511b1cd776f3c9f89a84410034c,
0xa0cc59324e3a0c351922001e09766275f5548ab710443104007da0691196341dd1698dd4f50d39cf,
0xbdf14da42500c57a061001062f18d4d800c216add21331400488393c24c518c57d0bca20bc00252,
0xcf159001f67fe3f9125e985f13420675d9697d3685642502a8755380012c1873f7d9ff8fe4497996,
0x7e6a059a5d0b710a90132a681a3cde7d1615bc0075edc1b25f57a15e26a55980091949531d27f06f,
0xdc16691943c9daaa9e18b7264a98ac104007c5f98fa4159a5da821809e64a90ac59800c2177565f1,
0x6359c4b87689483af960dd82e001a0c21e510c00184414e0730fc436598d6b5cf6d2755455a7356f,
0x7d9ff8fe4497a617c6060bd964d94c90940bbce5761d5aa2169ac43dd379735e87770d5a84987201,
0x75683aa21629e6b9ca1f9324e0d4c363504a2a927d0276015596dd27ef3c104000b84112f4fd385f,
0xc3b922b0007a2159c46100374de61510c0012f4fd3881d35a3671964d94c90940bbc6f3c252761e5,
0x10413a4d60155748f82b34c731cec3b2bc60140489ca0e91cc0399300d2b000659ad1bcf072e83,
0x13800148f86a1ae440f8000641654157cc73e000204431854e95a087c271e6a17a88acc2b0b09cac,
0xa0f3e0684e0030a13955595d27335ccf35e65b450343ba20c3e49a9c6762d80f8651911fc7b2115f,
0x7818f97ed3185cf6d2759e22884eebb46d60893408e4cc40270da4da482913a084212365b293c028,
0x1d773e75d565fb4c23933538a21f6f4a7001964d8610014c90940bbdd8756a8ad21629e6b2b1d7,
0x1c80087c50d0d660021885e714e0009594e7c1cb9e305c29632b03c27eb2c603a3e000c2f0709cac,
0x2e1315bc0010f74de617776ab4e00029c81e2938a89669324e0e47294a83714e71c56097cc284d45,
0x71d293f0001ec845115f3d98d0002905698628007d1fca2b380a580001cd776c9856684d64d8167c,
0x14933120baad14d110ba00141ca133835ca4cc001b46b58956384e10018b668fa428fa001c33f18d,
0xee882ec0085963bcd4f7324a0c6966029b3f0bac4403a2a880a40dce0ba0018ace00da6033384fa,
0x3e8441294a59d474944a00131c4d8a0cf38a60e13e8441294a59d47495330026b2ea18a88ba000bb,
0x49400491412f4fc00180519655c4a4732b292831a5a9b150fc2e8cda8aae1013300e8aa2029ce0e1,
0x4a4841f4555283a001c74a529000902608b57c90001251b4671a550494003e8483f05571da865d0a,
0x2803ece8bb12ab5b24ba760cd92aa2abc3110296151635943a7d1fc4c713a2a88cf338495c3240fa,
0xd50a75bde00ea4c0e423a0ea218e179a03a0021f302684d64dc4105814630de5adea809f28317b2d,
0x91af109dd8c2c4a001f67fe3f9782f4e04a001d7071cf6d2759e3557d9ff8fe4497822d4df10bc4e,
0x1c83a0019fa7a565763f911f0415f1c2b05918ac760540004a67e9ede6565763f912627c1057c70a,
0xba1f158e467547d0003fe059fa7a56d22447c2e87c5637547d0003a128547d9ff8fe44979f10bc4e,
0x85980b243a0004a151f67fe3f9125e7c42f13861d334d1cb5012800985ff1f41c67e9e95b48911f0,
0xe872d4c6c783549ad6f862a24d0239331087d000da4d9a20518f7aa027c96a83178e0cb54f5543e,
0xaddf67fe3f9125e419f10bc4e0e800129d7073557d9ff8fe44979f10bc4e1874cd35cf6d275d4022,
0xc532b0a05e001dd53b79979cb76a74cbf2b07854001d729100b25bf775e096942e604a0002e1f43a,
0x74432001dd6a85e001f68fe44ac9049340c178a41296a1280012416cb4a1151bf6ab489794e72dd1,
0x229e154c90940ef25573a16c3ea31283f1245e4b29e5754e8fdcb9d314c603228b2f150286ff2b,
0x206288fe11a784a0012d1965ede45e001bf4b69e9595d53a3f9110572e787c5f091b0ac15d02b04a,
0x5056b48463000622cc620018b669bc4245e001cb76a74cf72b0ac1e94a843a24c05c170004a179c2,
0x65f60d74790006d1af4b240001786d1ad564e4886f87d0010b1c912208795e079001944c0720014d,
0x948e838f1bc4c9dce9d0bf173c5030a3009c8c08caf3002e87a387c233201e47dd88b318a21241a8,
0x188009e72007809cf29102c7d000370da4dc981ecf00ba0a913840917b23d88626a197d835d18800,
0x3a2799480ca081e02f3c05c0006c79090ef1f43718b2642c720791220b375e1c95acd33d96257d1f,
0x5c00527005a96d7d218109f52b8d8aac176ecef24652a282b2333e551da05c0005d5418a4c93837,
0x6ee973937fa69f4a268423062001d0e36785ddcb0ac009164bb6efb88ba19894baa8177c641863bb,
0x2840042c72210774496e24000c8f260481ecf73c1f00ba129d7d07d000e4dfe9a7d289a108c1e400,
0x1e47d7ce892871b4bfb51784814855504790001ecf01f3845e1205250553ca055462006a19762509,
0x5d11e29c0058956800d27ba578e1d62b80007ca1cf0a70006d1a55f540c82840012052155411f400,
0x243651e65229cae1f76462d9ad835d188006a1974275d429c8d83622b8001b4a7c6cae1af3c19d50,
0x830bd83582b5aae18b538c0ae467c63e88ba1aa83cc0a7572c220dc364d03193177a0411188ea,
0x2c04a10040015055974478a70018b66b5dd807d0023f05c1700262ad82d09e3eaadf184e185a879,
0x11bb07f1b7b9396f9c88c1129b0040001f1a73c57cc618fb441d9e07c003908cc6f1319c07cf33a,
0xaab650f3029d5cb088374d03193177a07b2d907d1b4a7012897d03b7cf2ec8c7c02298cf00b01000,
0x8552d709bfb0225955ddd4b0fa8c7905c830bc6260d60ad6ab862d4e302b919f18fa4488ba1242e6,
0x2f31443aae1807c00205c2752565754e25a5e7c20572e78c2b053e0ac909d005c001292c73611,
0x6fddd07e5e98aacadb9d856638f1f052ca640c6228d5472dda9d27bcaca007b2f05c00956fa09c62,
0x2ba84e155a94bc16b2a8e18896a7e2b0a6bcb82b03c9d7114d069002a1b4a161880005d2c751c2,
0x7d310c668aa209f0cc2903718d133c72c0829c8c2300031cce18cae00046319d318e99261286f88c,
0x11b641f47d000b89380fc409fc61cb551f32da872cc00c34343924d7144d308bca0c393c24c5180f,
0xa0c393c24c5180f7d310c668aa209f0cc2903718d133c72c7d42c721ec841dd441c800d94ae230a7,
0x9edf4c630ecaca0a289d048140a72ecca910d64c034690038ac28ac09cb3c34343924d7144d308bc,
0x1c8004b1cd775bf1a65eaa2b40bcc585616862638f26ab5ea27c14bc14a61c90328d54595cb3ddd1,
0x25eaa02f856a298d66930c20e6832b800870b89364e98c3831283230007c2138f07d002a3b5e16,
0x59a4cc48239d49f27c002330d0d0e4935c52ba18531403948c000aeaea1587e4cacaa708e750f0ae,
0x98e3cdd5f327cb6a2284a08c493035230008561787e4cacaa708e750f0ae0025eaa02f85940862a2,
0x934b81a400011f68fe447c41718869205c2e28721f70a2309658ea885804001cd777052b08c514ae,
0x93215858a529b109a03693411a2a83a20f91f37f036face12fcf0902845e14860e585e003864c4fb,
0xa026885940bcefa860ea3b64c3eea251811a49f4a0e883e41e0374701000523005aa18a8aab08d34,
0x73db49d5c26fc221e1e0989511455a735dd7da3f910e9188830bdf1ad469d49bb178a47c2131dab2,
0xb6460000a4acaa48582d0dcf493140ba692860ea3e429a8946d10117d033a0e88dfc5e00032011d7,
0x1cb8a894fb1796a8606093019a8811a0cf0519f4a228adfcf90a433d1033000a62a6b21a4003b437,
0x751c51885e7d8334c4b8939af06708a8a180cc000fc5117800911f11a4338a7bc957080b43300051,
0x16260c14ac7176f0f2759e25bc40ea72c1851954cb5f47ec3ea2b380a429001cf6d1e09d55a6fce9,
0x39b4185e00193d334d73429d402900266dd43c002ba8561cb02b2a86a3c35c2c28343924d1944d,
0xe41c2e6c29002447c47d52c298222b4ba679802d171e1bba4a09c290016a179930a74cd378ad4029,
0x17193d310807c0007c5c64f4cd34b7d401f002606fddde84798f9f107c1f002a1a8ddd894297d92d,
0x7c002652d16062002600105e002088f22b980d417193d31080a400976610f2150a5d4bd41f8ae60,
0x419f11f56a07c004b79b955bfe23ac1940064f4cd37501885e9766107c3c8fe4591df6e852d775bf
]

private def ch_3_2 : List Nat := [
0xbc411e4006419317206978760002e07f4fd3b4d6419317c5c81a5e07c000a41f125dd195f68fe44,
0x49774657da3f911067c54090bae6aa60ef216a8c650034fd3b4d17df68fe447c4767ff3f97a61,
0xd334dd406217a6012a610f1f68fe448562885df1e281787e1c9324ea9f1a0e652a0c210400acf017,
0xa4000e87381a5e7fc1f0001f1e41767f3f7d9ff8fe4497a610e9f10bc4e1874c420170002919593,
0x1243a64260d3229ef2550ca5dbe42d09eef05c00ebbac4183a00193259c2d325e9874dd405e818d6,
0x1720697829002600ca5d98616ef255782b20b5bf3b829000174b2565769e8fe44416087c47d07c29,
0x98478238f2a90a43b9420664c41439e2a8314c290010e160320003f7d8768fe44d31067c5b450029,
0x501d485aa31240064c760fc3a0034c420320002964f4cd35cf6d275d4151071f68fe440ca600125d,
0xc4c530014c500ea859c5a9cec930500478aa0e912277f128000ff16169f68fe44981dd419f1ef1bf,
0xa8b8a3454832b312703b14c33000ec181c5160008a0f914c693ee8a14c005a27c2a8ea28dc50d0ec,
0x125d985e06fdd41c8338fdf61441c010000cc1c23a417d8f27c710a92d92930504c4a1624c064c0,
0x7c42f13936070000fdf67fe3f9125e985067c42f138290003ad334d0c9cf6d275d4029734493fe60,
0x8fe4497a610b9f10be0610404000170102e07c32070737fe0697804001960a41c7d9ff8fe4497a61,
0x1bf4980f38cb02c934030628ac543593031620030000100a378eb6ddb80412f4fd3b4d17df61d9ff,
0xbf95e586fd875fc09fa1bc5dd151f98694eae0a2ab9cb76a749e27bc6370cac052801e19a5256ce3,
0xdad16d8c17d990dd9dae05c006d9946451205c002022820645dd2638f25e98a6edd43cd57a376387,
0xcf14c1bc290025e987747622560eb120c1f00379d225e07000d5787d4f51d375cda35eda75fd876a,
0xcf0030002de86afac3707e559531495dc6f7f1d1cf02c0018358483989fc0b7a1baaafac1d1dc1f9,
0x532ea1bdd1cf02900240675ba00c17071dd7501fdd6259542c975d860d610a6457f222ba94b744cf,
0xde2f50a40050d49919fc0a5a3d5417e1c6a73486dd2629bba1957bc0a400dd778e865db71d88a583,
0xb80068f5505f876c9cdb037498e3c9bab6be2018994bc3d03934b80b0009142988e6e992dcb74f5,
0x5dc320034cef5d0e36759e1cd5631123dcbc35fc96d545d834936030604dce018002238a6b0bda26,
0x8959c870181ab70bd88a0cb3be44334b88fc5413a469004410e4b1a04000816017ed480cc00745d2,
0x53010001d1748325cecc8a5019ba5b0bfc0ad418001f9ab6b30ba6e99239b725d04255ac3a104000,
0xef1d5ac4100002c752b47e54991818531fccf06f060000a42c7537504149919fc0633bcf2dc1be29,
0x805a3d54178a6b6e1c6abfd7c151cb9ec07283186189b040007741097a61dd2dc8a4189162350e46,
0xdd26209e559baf88982900379072629b9a32064588fbcbc65509c18000109595d53b794fc1c9baca,
0x986b1ad2dcef1f90b000dd77887e4ce865d252dc88d4991959531fc761731bdd1cf02c000808a2b5,
0x1bf3c745733a8bfc543a00261ad2dc7e629526465654c7f1d85cc6f7473c0cc009142968d9c7502c,
0x87e1c9324e2503994af60e9f90bab399239b7021cedd256ce5df4ea2ff1500c00526c75654c7f0e3,
0x7741068c810a6450400082de58f23991a338da23916f60400011c03040187742c205a3671d40cf75,
0xbd818001a3d5417453871a998735e3b023991b7498e3c88e45adaf88062652f0f40e4d2e01800018,
0x400068f5545387661cdb00180001006256de53f80610bc410001dd0620b7963c8e6468ce2988e45,
0x68010001a7e0c0304240675e568c1700c00041ff97b79dd1dd061d482de5ad12e7e64241b77917a1,
0xad1d591a2391428c3814a30b1869b205c0004240919f9ad0177520b95810001a068d1105c00795e6,
0xeb24650fbc95735757a1916b4205f897017002027e6239142f206ae670711424c060005f13f7e0db,
0xd59830bf58abf7420d9cdf032cf3361b9da56817002565754ede5d1d61a6d5b8772e74cacdf05c18,
0x8a417681a3d5743de5dd894b245f82b1c1700017752b40cdf9665b9eb24650d49ef382159fc812b1,
0x15ab4579de87418d61a069b56e1c1f95b357e13f20645bf7a104000e09cd2270d07c00de41f06000,
0x220800cc541f001d07795e06000eb24650f3573b8e05c0000c4597a6181adc040179019de8dba,
0x55a3d7b82e0004443124590c90b800ed98e24c95455870b0009df956dd94d7f5d0a4001c45093020,
0xe02ec54b93279993728c024290bb3c07e4ea4e1f0166ab387e014007ed450b9b3ed86b491fa31e14,
0x9e27b69a0288e3e9172b37e520bc28ad70e060140153f36e8c2c61a6c8180008167020ab9f8be47a,
0xa4444304f5a429001b3edb5fd758e26115a7d8576429000e239f1307c009595d53b7905dd172e74,
0x80a7672eee551fb2db2c2701f948ef0e4389324d31016a47380a6776df5fd7594211131fd8505800,
0x7d418001b5061cd752b4bb226956b1c3c2f875996ca1cdd2638f26a699f81fb8e586fe91a4881302,
0x919dd80ab50ac000aefc57961e0314e3a040a33d0ac004e2172a2abb81de0a400bb07407c0098e3c,
0x8c8dce42e001b3edb5f19f5d639155e57533832000441212b49144339ec36af40b8000bc290aca8,
0x2701a514321202ea468c3bc3893023c804c57d5046cd319dc60e8003f052319530e000ec82e9328e,
0x9301befa8e6cfb62375fce75d1b58e221155d40b000230873910400a468b06e4c0843f0032ccf338,
0xeb149ef2e7532da0b5e38d604c3df53673dbf2748761c76f14c603066573efc929340c0e80b0fc41,
0xeb24650ea175429002178a2411f40bb7229922e07547402c0066e6907f4c8a623751cd0a648b82bc,
0x9a5b588dd4ef2b102c00062478540b0a59b9a74c8a623737ac91ba178eaa5abbb9047d02c00b7223,
0x80a238f8df949d1841e3ad72bbb828c3814014050023f9140ba781066e69d322988c1702c0002c10,
0x8f26ac3e101fa1d5859947554515cb9d120c508756c16002565754ede69e05dcb9d2789eda069816,
0xb40160019b9a6bfd3229015cd058188542b8cd43578fe2c9dd014006d416751e3bb2468ce2695774,
0xef1e8756b4a8eaf854438f3437e0335a9992061dc3dcd6558c080160020288df98fab5ad07d775d4,
0x7943302c001165e9840b0bc05042dc8a41695b79a792c911f092481970567795e0140005bac91943,
0x29e4b23f926ca2042fde40b9843cd2217b62e8b21d54055e02c00b71d88a55ee02c875617b5aba,
0x29cd36115f5891e05c000585213d4d570b5321d36124f83016001b3edb5f44070d75c88322c9fc16,
0xc43315d8de3f49d0ab13d28349368a0fb2d13424a30169dc17175e26cfb63ad3b722098b23b05800,
0x2524c9923940655b0ef54b9d4795feb9560acf8b7edf3dc0111f73b1ab4c5b5d1749d0ef67573558,
0x8cdf954ab319b3b7f3910ae4c0469aa461a0c000084399482b0002d0bf780a400b230885c2000229,
0x650592107f57c3e002338bd437e63188ed50e800752a3a8780774290820b7952e8e64623cf59e645,
0x50d52d786ada58fb4df93d63e19b5f7347dcef6ab542b9336b89516a8f0f0f852434485f43e001c0,
0xdab61c3f6b73516d8c41645946ad1211000437666bb67104000ea648e48f9d679b0de87435cda1dd,
0x9d6791134c7370d87447cec6656d7727a7b72c3e001fce442b9329a044470035cda35e1ab69d7e1d,
0xd7f5d1280056d7727a7b72c490025dbd43e081ddbdac3e86a18f8688e6461f6267e6e4b548360c8f,
0x18d022b5a5018006cc2c0f43d000cc138ce3498457d624784e0006361d5c4604e0027705c7f69594,
0xc36c0874471246621cdccf31432c240324d939cb2441103e8cc8203cd84e9dc4a05eaa01b130f455,
0x2c885c3eb703a081ddbdab5b0ea11a226956467e6238f87d52ee4b54831134c581837348f9d679,
0x3b3c0ac479321a6200600030c800f03a4e038008704d9370d0d0300025d0c01700229b725d05816,
0x2dd85416b200685dd4a8ea1e01dd0820b7950f4ba399199523e7989a317e5cd5494bacc6637017,
0xac4170002f01a61b722905f430ea15081ddb0e467e6238f87db9ad520c06001d40ceb4795f991817,
0x8fe450621591c1705833b7264974f509c2dbbc060022391943ef1d5a8c3300261b722391943ef1d5,
0xbdac3a85f989868b56e41134c7370d87447cec1660c42cbc3907b1b0f40023e759e4491981600006,
0xb35fd74070005518cbd529072c1a51280040c429372f03039cf31b0783e002f50b6c8082177756a,
0x11c3e5818323c169d679cf04932c24032529364e3704ecbc910440f9dc07a3320c4df30d684129b3,
0x1c070024650fbc756a3030007e6d5206259554bb92a30b6c8081ddbdab5b0c681134c7370db021d,
0x198dc058240c00ec833b04c2b9328c044060033c0ac479321a6201600309081fe0b52e03c000e83d,
0x8a418854338fa451f40c7e407752a3a86b3e022677552b821752c0f82de543d2e6542d23e7973694,
0x9e6b0c000776b50392e80605b982c000f5e866b038008f87db9ad54f883080070000697a629baca,
0x91e233d40e9addd09ea0b407d01c000bc0788c2c080301f610a812e3d4279ac07002e6b42124b8f5,
0xc228309cc3a486ad303573840c4c07002729ae15b0ea8774200b42f91c2c001f9ad1d4d0c078fe45,
0xc16a24f13749ada0b00001e425014c761e8754f03949294a4d0b226956a3ac61510c2f9a818b22ef,
0x1c00019ff97a6101d068a63f9141891d019ac2de84277742c7e6b4a81d41f6d001800b047da52ee,
0x1a565754ea780b8fe127fe5e25d060bf79a0c20d0dd10b1cbcac070a0060034c6b42c0030ecac14,
0xb22a28a4cd9ac05000ab2be3fb19051b275649cf01400015a10180300c001140581a5e01400685a7,
0x649f573e759606c85d269066b84de0ecf1009f05b41f901c008a2224fc060026897de08165836405,
0x7554f7335cda35e1ab69d7f6ad876b45b63105c070c821debd535ed02c0041a292523f9164c01ada,
0x73b055570d7f33c0c12aed84c0d5c665da842435000641655f0d400701c3208771ed410c000ad2d0,
0x92213364359afbc88c06000190b64c93b1008cec02df9074095014c7548a3c2d1c968c30c6a78dcc,
0x14070182fb22174fcd05463e889b4648060023f91406b69927d5cf6d2759e2589686c08a17906c8,
0xc403e0002fb2020b4d34c40357e4078fa13b9ad54f83d00242501e80d4007e6239ac27a52a001c00,
0xf4007e6232166b0f8190b64c93a55c40238944484e81a80130f800b92179200b11000b22d301d34,
0x63dcf6d1cd9d6781b03d9143e9094053035754e524a4d082b1c37bc2e66b1a819931cc08d77a9e17,
0x9d62573d920f4000f5e0776c3909f90fa239ac0e9546c9d62573d92038008fa4584ee6b54830f800,
0x252459303d9ade0ecd8f73f100642701ec184eeec162849ada01c007e407906d084c07001011b255,
0x732b15dc2f2aec80f400d335cda192d786ada75fdab61dad16d8c41645946ad12038008540e41a29,
0x9a25f781dd039cf6d1cd9d6781b26bb1af38a626c3e1d1a83d7e6238fa4529083b5406002420d77e,
0x1c009a25f015e07740e73db4736759e06cb1af3e030f8746a0f5f988e3e914a420ed50140001807,
0x1514661705ec80bc17001e0039cf6d2751b2c6e025501e15545192ac17b202f0f400030337e43e,
0x30207e42d956d5894060025e985d701adc8a4050f58f73db49d46ce025505e150e833914200bc05,
0xd786ada75f2d36ad8681dae1345ad0d8c30104060023e916130bc06018000eac28e417002629b83a,
0x7575fc1b6ad8430dad16d8c4105c0085417080060ce648e48f3aa55b0f105315b895f92178dd7368,
0x922130eb8005ceab554c7e40600255b588f7555e0e800e00ea7a54c56df9e375cda2e3b435e1ab69,
0x6cfb6d7c754435d5fd8e22c3d000521195c54ce6485c65c85b0f40073a0e05c00019518a217906c8,
0xf613a06a004c06002d052013099f5a3291c8424ce03d9ddc31ec773f141511b34f5327203d0003d,
0x304111ab8d561767f0fd3a4a9cef312741750d707e4de855cd896c3b87130a8349374aa4a8a2f83b,
0x18000cea3a486823652c6c1e0a80063dcf6d27501a292524cb72648e65d23cea7a65506710a92d3,
0x400ab0ea480a800019e003a5d73db49d6dc1b0228a561e015e955fc0d837cf02a855518a2170ea48,
0x57ac6955fc0d837cf02a0e9f988e92ac08d9486807b1b01800564355dcab906c8290d95b43a00151,
0xb5f9b214c50c353942cc21cf734409d7130dc2a0000697de003a5d989cf6d275b706c08a2958780,
0xa90a42af08bb9e582d3a04e8019816cec240ae4ca3011058008e671b083d003bc0d6710e800956b0,
0xe003a899f954ab311ac805816000190be4cb2a6d0e442cbc460002c6550f0f80073db49d48f37b10,
0x4e0bcef24a300a0e800b09d20833b0664c086520942a0003d05a23ef2550b427bbc160023e9142a,
0x82c1302a4cc98116228c0900a0002b0973ba300a0464ec90be028000642feaa4c93af0c242b094be,
0xc9aee620130280005a15a8f8023ceac414c56df937aa5ace130aa39922490ce4585d5a3a43a082ee,
0x3aa55b0a15c42a43046ae35585d9fc3f4e92a7312771305c3450e8a7e4de0eea5ace13521fe344cf,
0x645941747b209505057d46016002292524c9901923ceea9011001d47340a8a494932648e43d0648f,
0x85e41b224884c2d955e550b10e00d13a94c56df9e375cda2b3d786ada5d5d7f06dab61dad16d8c41,
0x9d40a54411058173baa423e64e011909e23bbc050002d11a55916a4e00ab3aa48531e588e7105c00,
0xcf62376a42545d5402d60280097d82eb64250c0c75615b4406001a169c057fc0675e5d7803e73db4,
0xbc110024253149754921bdfc812b1ce33d0a083361daca40c0000785407000d55878057a5581119,
0xb7229019e0029dd2ca26954079a205046425240c755fc81199ac7a89d48373d920180088e02916b5,
0x21385548aacd9028005440750a6884e1790407002052bcd9922a2799cc4d170c42264025a01c00,
0x397131009c906bc55d7e2e00a9a0d9362b5ce00d03245a482823721a2c1201c00099dfc86910500c,
0x77a17aac0a001e001ddd734b20462695642531490d6e7c3c360de4d931cc8101d87577cf73466500,
0x28000c82e032910300070dc0209b744d6cd7d798535d34f41044000c8381200c000a8b09cc54977,
0xcf73406ebc84d00665346c56d39442c4f1b271570440ccf00d0ffb26cfb6d7c6dd758ec71157dd85,
0xc0015dcd8541f0282f91623eb242ef14c50d490d6e7956aa7330f8101d0d8379364ceee415de1d,
0x144597a61819d70199b9a6bfd322973db49d6780880797c0a5462885e419221373142549f589a5a,
0xa792cbca3f911f0416edc2b0b09c06002156066a0180097ed1854050000100a378eb6ddb80400c4b,
0x5769e4b23f911d57c105ad1f9c170a2b0070004515a5e98606e8d5ead1de7e6a1015d77958301a56,
0x105916500a0b446bf40a002c83baefb3ee209e3e9147f2bd198d26d1ec8457c0a00261761d75ea56,
0x2085d1ed7dd01418c80c0014c50d493946f3a9d5875fcc373ccc49ad7368d7b69d7f6ad876b45b63,
0x34000b44695710a92fd2ae413a8a456d42e375cda0d1d7b69acf5f7576ad8706dad16d8c4164594,
0xc6d880c4dd8fb1f7c00a000ea56f8dd7368d7b69d7f6ad876b45b63105916507faef407b62e88587,
0x50518030009c40a7e61a032c83baa40d8379364c0356157ae27f1d5874afceeb3509d21415b3946f,
0x4f25cf2b307927028007e6b37555e54b06e375cda35eda75fdab61dad16d8c41645942087b5f553,
0xd21d76d1cf976755440a85c20904190b64c93a5584f103b1427f8d10314c50d49c14e51bdd52e5fc,
0x465e98808020000be3f916fd10a243da7ed1a07044000642d9331abf4080e527020007943e01dff,
0x73e75544ea8a21790664b5ac884e1d50ae3c35ced7368d7b69d7f6ad876b45b6310591650821ed41,
0x7480ccec2508652020005855e7f1d5b46e37e54c3946f0233c02000a792c8feca85c2fb2011001b4,
0xd8c410c2f30664c938231100c000116d1cf9d55185e41b22130206c3a9e9976615315b0642d93255,
0x3ce24c87417ae0796413000190b64ec40c30268c04800ad2d07554f7335cda35eda75fdab61dad16,
0x754c500e53c1d5b44129ae1dc35ced7368d7b69d7f6ad876b45b6310591650302087bc15535062d,
0x97a61760139595da7a3f8482f08008001b473e759e1518a217906c884c2f8fe45508427d65a031f9,
0x287d842318faa04ba6b09c0a002eeb9ad51de1218d444ba2a40a079e97b4700a0000a97d8f021ff,
0xda75f79e25dab6156b6b45b63105916507b029cf9d534c4013409535057d4600a0015fc8a0704c00,
0x8308ad2638f0188fdf97e105c2aef2b00a0025f63ed38542085dcdb0c3578de8d73687e75e53ecd,
0x8c75cda1f9d7acdb4369d7e250c36ad876b45b6310417001e575f070602d91c16002c8029e575dd4,
0x2800ad1d553ecd7335cda225d7b690335f84f6ad86a0dac3045b631040c002470b66bc1c3578de8,
0x900c001ff97a617600a0be3f9141697d8f855cdb0c1773e759e00c7e41d53140394f0c34128766b,
0x3a94c56df9378b40aa81ace13756e4b8217048009916157a1d7f1d5c34e538e525315b7e5d2ad33c,
0x3c2903c009d419930ea5315b7e5d2acf3b08425948160025f63e157340c7625d9842dbd5cf9d710,
0x9c12001e50f820c22ba9c5cf2ae75a90370da4c9340d03400049e50f9d47340c7625d9841673c3c,
0xb200d5780c7a1cd0b008001d8976610365f854200d5e97a1f9bd6cd8941284e3ea802703400b42d5,
0x3c00071d77825d0340097a6110dd7030007340c7fe5e9844373de09d66b4d21dc440a000080280f,
0x875cdacf0d7e4e55300a000430625eb29ff0480097661781ff0f01177615b0c11001e06d2c6544ab,
0x5b79a7a5eb29ff020007800f6d262906c6b2151290d950816001ddb0e15049e075e6bdfaf30380a,
0x57ab47f204875de7e6a153043030ff7f74cbadce73cd79d71136534abc06001a7020117600a0340e,
0x8824cad1de7e6a110c0c3feeb816587c8d964aaf73e7508c080000811456019e697a6181adce8d61,
0xabeb38742f7e70dbf4e53c652518e30280003d51906a2290d95080a00045159e697a6181adce8d5e,
0xde69e97aca7fc08001ddb0e150480c001e097662761d79aec603a20931b473e750dc0a775cddfaf3,
0x189c9228824c3c40a0012ca7a3f0282fa8a17b77437940701c0097aca7fc0a0000869f700280c,
0x7e40c001e575307acdf9030189c80a8fe20931610e6523a00a00215a9ea38970bdc42d2b2c1a500c,
0xb354f7fe5e8942f8fe47b682dc1e6b4991a8824c568f1949233a1467e631b900a001d57a2b3c1c0c,
0x985ffaea15031e5752b3a9ea37e7728952edc42d09ec1a5007002f5b4c2d0300002a5fb4e150315e,
0x3000761e99779f9d4ed93019880c1a8a71c4215b4dd4acea37e625dc427b06940280001c0a7625d,
0x6505d1ec1303800991618824c0dce894afd0e40d0003e75e6173e757fe6458620930373a252bf439,
0x81cd3a4659cf5eb0571a028000b4199564cc40f1948e8555ccd7368d7b69d7f6ad876b45b6310591,
0x3c65594b10894e8b6955109ccd7368d7b69d7f6ad876b45b6310591650821ed5350413890b5d0464,
0xc40e87e41d02546a30c3024000280c97d8f856d3735cf9d678b0c0d7fe5e0be3f9140e9ae2093037,
0xc97d8fb4db473e759e151036178a2417fe5e986130be45024198826b024009324e0dcf19480b,
0x53a9e8fdd10e736a0c140240069f7001c0a025d87a79f976759e02c3b64c72c1988151a8a7185c07,
0x1c4515a5e98606b73a35855e8824c939fc8121d77b1aa840575c09854188fc39a0c1a0533e01400,
0x100a378eb6ddb80400da40144b040010000100a378eb6ddb80400da49019d01808
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1338 73 0x3000000000000da00000000005ffc0000000007fff800000000000000000000000000000000000000021000008100a001000000080000020000200002020106e082a014a992c00000000800000000000000000000000004001104004000404001000000000400444000010000001000268190028181c40800800820820820060820800820006400006066e6620646662444400e606620606200660e66e66cc621b88498072e4cb0000000000000002000080000000000020000000040202040000000000000202000200000040400020021942248016629800000000002880aa6ac0104124dccdf3c00000001454b000000000249000000000004000420840000000010111116c950140408040204012c90c90ddddddccd40104124b2dccddddcdc0000000000111110010010410410ddddddcccc0404400b2cb24304104ba412492c8777ff7777608000800125820124924960961825961961bbbbbbbbbbbb8000000000000000124000000000000024000800000000000800004000000000008a00000008204108000000104900100800b2c10000cb2c12692c920b2dcdcc8ccdd88ddcdcdccd44880910015598411110cccddcc19d45cd0c4040cc88c88801d9dcddc95c1959955dd9599155d959945dd959944cd84803ffffffffffffba03
      ((Nat.shiftLeft 1 122, 0) :: (0, Nat.shiftLeft 1 127) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0xc0015c28359ce148d60017f5356700d2e90800595714b9675fd575fc004899256d8b08c2673a41,
0x63a430013a4e4ba5d98e4c136735ec46d650000158e405940300c005fc034b92a5d564000035915c,
0x2435192b4c5819113e63936641cd4751b336450019173d22480cd910002e9764811b73dc64f930,
0x18d655e54f95b62e41269977940059645919769113e639304d9ec914005192b3ed075613665646,
0x8c2673a46001e54e92b3ed585a195911364f8f8794002e976481e54d8f84f99173d2208e417d9e5,
0x5a17660158600009193e646444882362ccd649f656e460018e4d990474cd6492046dca56df626997,
0x335fa46d3073649002474f98e4d9436419c4291d3351b56d4c6fa480019a7c95891c007964679400,
0x89225894008aa298a8003b0ef29e4b000a628ce528c0044d08298a33964a0018e4d9436410a4752b,
0x3f8f68aa288962f8ea318ee328d23c8f64c4224b9200028d0442e398e2363963e398ea400ab93000,
0x531bc74453744003f8f68aa288962f8ea318ee328d23c8f64c4224b42000922494f98d7c9364ae2c,
0x6419c474cd46d5b729ca001d1639366411d7d89a08d97268004f98d6459a4d82362e2c4212b2e91b,
0x3e5074fd8d4d9ca001807949a3e4eb89626268009209a7293e6459a08d8b5615b2e89a0018e4d943,
0x89a4600246794f84f9397c9bb4c5f6001364c1907351d46ccd794005212f729376353f4f90a74400,
0x535704a9640016d26a4259170268005b95c59dd16009a5e1f691965911bb4f9306389a000f93ae25,
0x8741b6860e1798b169f60002f1858a3042b1b8606bd78002254659e89c206162a5522b5d40059d75,
0x9098561c2f629a907810062195d400045a96b42e0858603475864c110a4200178614116a5ad0840d,
0x575926b400629a90458561c1e0401886649001414ad112e8bf4812d4f6417118c53192655757d8e4,
0x6da183a4d3d042304981d5b7934001688862db90a64d002426b4f40361d06da18385a2258b3045e,
0xb82f085866140f045546b52c2f0909340d6c9b7048962618b830c11d0f41721a6e429260008661d,
0x3a9002ae4e000e93be368de4d000aa2a0f26e4008d4e53a4ff2a9ad000ba2fd204f6417398c87a49,
0x8ca348f23d938f4934ab8da373b101290e6000e58f8e63a9002acab001ad935b9426378d8e58f8e6,
0x6492056dc53ed4c3a8000a1bd5d4fb750985619248893630e64659e80c206140f260008be3a8c63b,
0x5d4005d97d4ad00000ea4f8288b8984d9d46552b2e920531c4260002622d26000646444882362ccd,
0x4f8282618e4d9d4655414acba4814c739c472d751c12208e417fc980014d26098001c472d4d1c197,
0x3a8003a83a2d50335465565321f4335acd16c9262d4002dcb52e4ce1f4b5000ec404a43a800400ea,
0x620ce4707e000b5394651f8ec404a8194003a8bb3007e16e1d8381b1f800565321f56b339294716a,
0x6a42f08585194e93bc3a1f938144f26250348c650007e2c903355294c87d598ce4707e000c24c87d,
0x6e153a8004b4966bcb5000e53d62f288b2001546142f629a90ac796bcbc4b07e0022a1ea278962f,
0x10c4483cc24ec43001662a8ef3a44c0ecc03447d13000404ff1303b300d11f56600117675a384c6c,
0x3904287c254f1bd8b9df8b46509400629a98542b614101e86d044e46f42587c178280a8744c394f2,
0x84c1b10c004acb87dcc14809d619cf7142362d4c1b99466d4d52cb534cc84b11f255af3aa2f10c64,
0xbc216198510cc4320cb481184f4421d1cf866024e95b2599b5355474e420352c6dc440011f45d9d,
0x4f00047c9545e0184c0a19400111a9130c4255171ce0111000481cf4e82362cc125d861e84c0002e,
0x35cb02c0003b0ef148623555f001534251557d4267d530003b4f0bb38cd554cb088d530007d1f0d7,
0x3b394e9189b9164d90ec002c1b93bc3b38cad2ecce1f43b000c03447d38c0054d5f4f04838cd5,
0x800101993a08d8b851f756c176519b5354b74cc3078206861d02a0a0ee308ca348d4f53dd062a825,
0x60d2b5617b66d4d0940048825398443d064629a98546d194c4320cb481182209d1b18668dcf71606,
0x11000344ce4a11c5dc440011143d5d4f9912e15b62c23099f00ec00261484fd8d645363b51127c25,
0x1944e110440003a0d8b9198003a4f72886500161110440003a0d8c72e47c16400110a015cc266529,
0x3e8a2288003bcfc288b0000444c87d26159528650e83631e10771242b4006956b6892426000198b2,
0x3015e0f996435282c0002c0a25845215cbb301960f9282c8a20018a240bc4b1336a21905490000ec,
0xd86631ca28413b511162c0008c1248cddc28800289102c0ef3f23028633452352840014857354bb,
0x3384e1100014894564b7666203452525000294662c05225159458985109800114434a5294008d43a,
0x46499679a06187e07c20179850590c85090284982b4447b06c86c94196350e83631ca28413b524f2,
0x305e14614c1fdcb7084419519678206143843a29110007f1ff08c650015b62e0208d525d5977f06f,
0x3e58f3ae24895414ae2760c3b4d98d6413e0a1fa1115d539bd1fc654659e081850e15543825000b8,
0x488ba64920531c5110004f8284fd8e2e94d4811b711df52c3b0009e571670e0005912e279734a825,
0x21a136a41421800530ba2e09f538656f47f240001113f0ecba4d99046d1d70992530440018d64537,
0x6499c6614d52c2362dbd3487f194c327cc11b89d618b534cc84cd1a2561d07c4f039a13c51282917,
0x311376409f19431679a00818545c393a090001366411d219cb7091b2e8b827c651fc706f48600090,
0x6a41102a0d278000bc1b838980001f08185875540450e6a5558a41b306278960e3c489250002e8b8,
0x3a09e3043914185240008951889e2a439546142f2398a925122202b801aa054a1000f13a08954898,
0x615a9044a1000a13c4e8234c10e450614940009046dc26f9372fd924b53456c650c59e2521c284f1,
0x6319008d8b4dde32e8bf0c59e4b53480e1c250a13c5128948e616271de2a8ac900008d168c126050,
0x8ac94001372fd924b51d6302378dbf0c59e80c947d8f144a252398589c778aa2b2380072dc42411d,
0x8306a0009f304971b9862d47e34cc84b11a2549489e253c46413d78615a903c1882a180507e0022a,
0x1e8c11b80003d5480c9443a27894393c4c12444f1b9a91e98609e141a8bc6e12c6b00d8761902015,
0x818a679a90ac1e1ac181ba254622782e05251171e4c8350bc4b48a6a9120544f8646a000f13a050,
0x80c311ac004f828218ed8b18e535bd2414b3491b531df789ea2399047592660231f8651a98561c2f,
0x225462272506e615870bd8a6a6150ac101b5aa81416056191b4001ade30c47780c6e0011d03dff,
0x56dcb714107054d1c1937fd1d040001b4e85480a1ac39870c1278100018561e0d0bda90400a8740a,
0x6f5c10a191768814818e77d4b110005052b60c441a98d645364dc2362ced8b0ba2fd9a46d2d4d14c,
0x1100019470761dd08c6b001364dc6a645da08d3a488ba1111b110004f828639bd5346a001ff7a470,
0x1114850c6a645da4e922514ba6498e46d20589df110001118d6413e0a11d6f46b4e93f2e91b481c8,
0x614390014850c6d768fe4f8286394d764500e5851b8004e83b515912e98e4891b4819277d621b400,
0x80c0a045a90b82161a1905c0a000fe0e46b635da4dc6b0013e0a1d95346b6391d641361ac0014039,
0x4fd36640ba4747f46d207fdc208d977cd4b02800635914d93708d223b4ba2fddd7fd924d13d0c552,
0x2e99256c440013e0a03b4fd36640ba46d20709c89047f65df352c440016f3d8441b86b4e80a4f83b,
0x4dc9f641d95359c561832e11d56d8b08d97760701b800635da4dc6b0013a60c44635914dc234898b,
0x3a4ef2983a3ca0f0fc414e0d11f8008be316b6328d07900192335e95755b62dd908d4d1c1971c000,
0x204e90fc41346115003f000ec3c851128df1280015c54148bb204001f8aa2d0e53c83f15cc01f800,
0x361d05e1626219168ba7a1312154b6d5ea7ec8c2f0681e43f8c2328d235418f73d4aa0b8001f84a,
0x4f8281b9001c11d6319008d8b4d9bf3b46a639e353431679d980c500e58504c77045a96c82e08586,
0x57592474af26de3040000400a0b94850d001b46b4f8281c18e4758c53423765e32bc0a000443f86b,
0x27dfa4ad587659c5342e001004759233558575207c02e001364ddde1a9004c43b7c1fa504fe0e4f6,
0x40a3b8ca3c8d23d930ef3b057158ab3383e151db80830090006761321c246a601050240002e5213f,
0x7c0fe3d9430e46a040005213f609fa4752b4c4fe3d9cd779c746c7f311ff7f0da4682445e2f8ea31,
0x4b9734a80a0418d4dd009106b7c92b028004f828738106402e09100475923351b481cd70931531fa,
0x148542e4bb280250016e3e1574d967090005cd004a96e5f1574da4563a484e4100009a0e16e59025,
0x4b9677f94650d412e9763f91b56d623d9f57b9520e4c1226004622f8ea318ee328f2348f64c3bcec,
0xc0005b82455d3959e4590dbb4c42e0019a095f24c5466ed2a4ad6e60557921670940008d3962c24,
0x6282f05c00549514382500137040250b92a4b9670c1394e8ba5d91b481bc7d54b04000911bb5d931,
0x5694b4b54e461116f1b1305300c9a37ad17360258002a075868504205d0e8314f0d1ab8740d07185,
0x5d96851958610fb4ad4e5c02e000234e53a62c242e8bf5d92a5c173489204b992905f559cfb3b962,
0x4803b000f99192f5cd2a0c0000b8173e6465052a5cd2e59dfe55d3991dbb4453005c0005e4405c00,
0x10400489203111f45c956761380419021a70fc004a96e5e82455d395156773d367299b4ad4e2e172,
0x2ec80110006e4444f0523b044000d52815e188bb67ce50d909455421100073dbb0fc3f001845c946,
0xf4224648021501c6c68e0645c206841969c448c2328d235418f73d4aa11000110e93bc360ccb9,
0x718a1084c0bd858600f0360c6c81212800110421d200076141b2150bc1b615a103c1a831a702044,
0x1c6c68e0645c2b321ba51c07001f81104a1d00c3d21d2246462a1507807818440020007489874f4,
0x4b92046130651677d55752dbc110ae01cf4108748001d8506c854433209651dba01c002246462a15,
0x874b312cc80200063591040170c03b5c1734bcfb3989f105220fc234e53a62c242e0c17415b25d86,
0x200021181cc7909000259476e8170002b079ba87547468c8040006160e03e0c8201a69d4f021b6,
0x4a94152d622b8fe6f1be660ca2246413d8a08c106160e03c17320952cd1a82824544166da1805010,
0x580027c107f53e4e5677c1574c56e6ed2a040005214650d672e0c17c15746c9d619395b9cd7bde0,
0x6c883675178be3a8c63b8ca3c8d23d930ef3b0572ac52301ed498170016e5e95759d3e7f50a6714e,
0x7742469db205c75798bd52c9113d8a3161d0720e208f06d8310de030ec0053c1339e030c424001a7,
0x4408c29679d80c444001dd0c59e80c840ddb6110001ec7a61c43002244083f001855547b66023,
0x5c0005d4f541b66604d678230c5dd05c0013e1d4cc1c10c4469d4f6d9b71359e02e080c41376044,
0x46de03111a0ec2f6288b0ac3f110bd05c7b1cd878340c0621d8613302c226dc3753e0a69c2968483,
0x14000592a5cd2f4b8fe3d96755c177f5397c1bb4c4170003905d304c5e07553905c006edcd4e465,
0x7bd622b99832823774051d07a02020079a18221d04c1969c050018661c2703e1480c050c5b133d2c,
0x4a8165f148014004741005d485194359d575b8ed4a941754fe3d939780392e0c146c892444f629cd,
0x2e976480100016e55d674f8f84c008915656ec080024605943020004fc304dd900144127d6f4bd73,
0x5ce93bc5905c002adb91650105c00444fb50416000104e53a2e97646d206f1f452c10001ce6ed31,
0xc59e3041a07c200b185619a76b80f53c122520c89e258be3a1d231391ad8ec5c8ce3c6aa3d02e1d,
0xc0004659e0818503e038109b1782c618c13d0740b0005052d6c4171c46f30417001923855d56d8b,
0x83a06011ae171aa02e1d0c2308ca348d5063dcf52a804000306e4d63b0f21204e35c30000e93bc59,
0x5c004c0ed7822d05a4170e1e47c17399180b1925895d56ce1306020c59e54a170681f081853d089,
0x252278962f8ea316b63b8ce3c8f4173a4ef0d83a199dc31c3c49cf202c006e4ab359010e8f236448,
0x5455239c316781f08029615a76b81102ce443225136278b49402c002245c839aa02e1d06db61362d,
0x88176480b575eb02c001bc7130417001923855d56d8b304d802e09049a70a59e68431208f002c00,
0x70c17001923842580a000a81d61a14060424383753e0c6c8348740d071856282f05c00905c38791f,
0x905227900400004741ec5052d6c40b444ee46017539924887170c04000c17ac3268d17360174886f,
0x13205c17001591f5a25ad2705c0067a030818503c0b001394ea2e2e8bf4813d7d14b6f00463023,
0x936350a8003910329025000c27c5290880015c542ec1c001013bcec2a01b000e32f857281297c418,
0x4b12d380320005415cdf0c0003942c0b00067a030680969c1a0003369c1a1619e4662f094f20b000,
0x4c87d0b04669dae02433848b456417684ff5ada207d294a07c249a638e0a018511ca218888d01800,
0x2f9264a1a805c0007018088a0578622ec5b838094a52849d8a690212613587409001776651e02400,
0x3c825070580aa336d123484df2e5382019f7e1566146101000024e90aa3305dd679d794840900129,
0x18000402e011ce6ed204c0ba334165195824d8b4898c7e4dd52c1a4662f8c4e606c326c406024e5,
0x5054e7f4160014e5bcf63f91d0e4cd7311b040005755b7f5e258809000f963c16505585390f7c139,
0x538f63f83905c006ed317c1d55381600006059304e5bb0180057558105fd2e94346c09024003e58f,
0x4c5e02e97646c177f4c1505623d8fe77de254889801188be3a8c63b8ca3c8d23d930ef3b08106000,
0x105fd51943504ba304f63f91b58952225df78a004622f8ea318ee328f2348f64c3bcec2041a00130,
0x5bcf63f9e07302362d556154346ccd3748f6794b4662f8e9d78c63b8ca3c8d23d930ef3b08102400,
0x67a0323d851e01700010204ec3ea2f8c232058003bcfc8be308c810000164e4090601a5381005d8c,
0xe627894f1068003d8fe0e5e04c1436edcc08d8b46cdd52dd7058174662f8c4a38c9040c10b06000,
0x52dee068e8439196794f0a5a706000061411c5bf08dbb4c22c7801a3a10e4659e53c2969c180022a,
0x4c13178cba2fc241693469e0e87019064006edd54c41a000184e5bb4c1318b0ba7551b50471701bf,
0x162162e869169188181c000ed78de00903167839045a7234796c8582f40d2ea16169181a60606c00,
0x8c4798c83905e347303146ccc52dd7058a342e39206383de36058004659e682032351704cc969d34,
0x4e4237f5bf51943504c13b5e33f88d6783105c000609b62dbf1c4fe18585069390641b50c3f0722f,
0x912487c9bb4c405000070a0050212a5c1734b96755c0401809649684758c6401605dbb7c13101000,
0x40258d698fe4000c0a5c4045b57f5b95759dd16000591a45595bb911304f98e010007958e4f939,
0x1800015765192b60405002440a1ce480ba335464ad22630fb41ce64c119681c702d1726cc601400,
0x6359173c0627c4148920310b847c955192b36ce672a2445cea68d673895a19e07014003ecee89626,
0x59d7c7d55a4bdc9398494620054474414f42a4080000158e40011745c57e0e0070016e0e1710153f,
0x7d15a809518a5053d0a902400645f54895a64a025815254505024004fc9f634412e0c14d92027586,
0x1721a02c001d07610a0c820120502d07d856ca190340b0016051d9233cb60280039a254622802428,
0x1080e8641700060171b305800629a80bc21261850361d048004889b6321e305eb265866cc0b3905e,
0x5d8c04c18614116c80d87047328d817d8647c4287c0b0001e0ae1c6cc4717cca0600003d8561c1e,
0x361c11cca3605f6191f10a1f014000a1f45698b724490280b648e15385d684c17ac12058e454a08,
0x59c098992d8940b645f54895a62d927240a53849384c17ac5d68412058e454a0805c1306185045b2,
0x1009635a63f900030116c5d0074a96e0e17a91806015394e8f83f530021762e8bf7b1204f536,
0x2122019923342856d2046dce725394c0f80180010568574080024448939648cd3e15b46d3072406,
0x59d5a024000180847409018004fd376340a001923355b4811b725303e13973dce0a0090018c64137,
0xb3352002428646440998b4e4f8795677d55a024004891d6300b0012046dce4e4f87d130795c9,
0x22c08001760212b5bc0800001009638fe4000c045b17401d2a5b8385e80502806024415a16f53806,
0xc045b17401d2a5b838014061040827d376356f4be264ae255f0e83c53e3f463629a910c7b614bd,
0x3c0e61c0a000f83f543429fd4be264ae255f0e83c463629a910c7b614bd22c0900001009638fe40,
0x31c0b000722c60c2ec3e0480053c35830736c80d8741d07e0802c000ac20079b38745f074f30d608,
0x3ce29126288962f8ea0e8c63b21c838ca348f23d930103b24b2ac5744c126c0738303e2ecce2b09c,
0x3d8fe02a2c420090013050dcd71d1b0e4c42e0db4695a62c0b0bd8a0281e38a1d13c0a0018503c0b,
0x84e0120db00500b0022a8a2258be318ca3492a4b28d0b8e4a78e0f78d80a000094e53e739675f12f,
0x45d9d53e13804836c014048008b0f84e53e7c167519314adcd3f91b190c44689502879415176754f,
0xb414000731c9b26c0836842d07d858740d034008922545da38a213806078a43d19cca04c001e505,
0x23905c17000e92ac18002360f8458e0bb3381092c9c44cc72b0170004f031863885f030006860e,
0x48138be3a8c63b8ca348f23d03609544f31241420c0c8753333c55661506c01805cf242cec29809,
0xe005018084dd8d640284740927c0b4c143735fd46d394f8c42e0db739c759d1a2552b5698b3f864,
0x46c0b0022c0280a0019233552030006321c1553333c0b00001009635a63f900030116c5d0074a96e,
0x7c21628888200f0398702c00468cb2241411cf30d0378300d0018c02c550991a331c756839724c6,
0x474d0031348741f0858a2220803c0e61c0d0000b474cd340e10311b4d1cd731c97183914cc50361d,
0x8f23d03c8d6495b930103b24b150dc378a003c006860811c403cc0f0000d8700d001344cce003800,
0x92c5415cde02800031521d18661c8d6859a09c1111e193cc1553db203000801188be3a8c63b8ca34,
0x3311b735cc718390380d468cb13c890320003d8c645188be3a476318ed928c95b8d23c8f64c040ec,
0x74855028004c1e57303902d397f9fd0a00c001f27c02802c003f90a4e40a4c1e559c0b62d5a374c5,
0x5696262d921558c4740c0000a8992b894ba3c51b030f84e5f202d3e0e54e59dee6495a62d1d1c58c,
0x340a519432e8bf3e11b51d397c80b4f83959ccf7b80c0280000c045b0074a8063f8f18962603400,
0x7250856c7964919679a02351732c0c00001009635a63f900030116c5d0074a96e0e17a0140602009,
0x26d8c62dce6fc531c4cc1e6254662880c9410010000030116c01d2a028f63a2258980f0000b4c52b,
0x20090340a03e2c3e1390400b4ac79044cd46c0c02c004659e6808d45ccb044005759a648284f91d,
0x1007014080240f02d30648cd56d1b7240200001009635a63f900030116c5d0074a96e0e17a01406,
0x5b17401c05020090340a03c0b7954303802475908711a044cb318792252b2618a2fc160300000803,
0x20090340a03c0b7954359c024758c0309b62dbf568713310a1e5051011980c01001635a63f00c04,
0x158e3f900030116c5d0074a96e0e17a01406
]

private def chunks_4 : List Nat := List.flatten [ch_4_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 377 78 0x3000000000000da00000000005bfc0000000000dfd8000000000000000000000000000002000000000000000001000000000000000000010000002000000006e08280040882400000000000000000000000000000000000000000000000000000000000100000000011010000000000268190028181c4000080002082082082000080000000400000002224c00220c42440000c4062006022004c04444c442241b88498070e0cb00000000000000000000000000000000100000000001000001000000000001010001000000000400000211002080162298000000000008808a68c00001049d8cb3c000000000001000000000008000000000004000420840002082098099abe69d010040806028c0004024009cdddcccd0090410430dcddddcccc000000000111010011000000200009899888880044440104904900024b24820122836767776fe00000000820820005860920100004100820bb99139b33b30000000000000000800004020020000000000100000000000000000000000000000800000020000000000000000000000000000300004800022928a20829c9c88889900cccc88ccc004000000100400101108cc888080800c80800004844c40401d8cc99090014141108959551119510511c04145000840403f2e9dff57fffd807
      ((0, Nat.shiftLeft 1 122) :: (0, Nat.shiftLeft 1 127) :: F_0) chunks_4 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 127 (fun hT_127_0 => (split_var 125 (fun hT_125_0 => (split_var 122 (fun hT_122_0 => checkRef_sound leaf_0_ok a hT_122_0) (fun hF_122_1 => checkRef_sound leaf_1_ok a hF_122_1) hT_125_0)) (fun hF_125_2 => checkRef_sound leaf_2_ok a hF_125_2) hT_127_0)) (fun hF_127_3 => (split_var 122 (fun hT_122_3 => checkRef_sound leaf_3_ok a hT_122_3) (fun hF_122_4 => checkRef_sound leaf_4_ok a hF_122_4) hF_127_3)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
