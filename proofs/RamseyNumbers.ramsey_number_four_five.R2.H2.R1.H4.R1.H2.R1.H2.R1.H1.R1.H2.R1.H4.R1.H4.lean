import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((746529, 5, 38, 73, 26), [(129, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x558a474282000d93b1a86edc468845701266408476cf65bde77a978559cda04004867a489336c280,
0x39dc22e632a115b58d614c8e857e85001464d16257ce83acad1a520a10006d9cd7417ea0c007a9ed,
0x6eda349d916dddc58a88000da70962a1c009ce627ba725b1e379595a18004da8568da96ee85000da,
0xa28004892d6b5b01e90a5e685a25016a1a26ee85001a96edc47f9a349c853e8781fdd5a2400a1da9,
0xa31b0502891ea85001249f0d25010a5e5516d5c86468c001ad69d24a2c00368e76c9404297f545c2,
0x1b57198ea3400a29b06a501a3000489249ee7c3494042979545b57198ea28006f9c0a167ba2e8a,
0x71f7a1400a368e58546588de77d8ea3800a38f53a14f7b99563125a380058d46571202b4a93628e,
0xa09562ade8540790e5cc93285114206f1c46a28c6b68b6fd224927b9f1a334940a397f3897c75441,
0x5914656d202b4a93628f000f53a14f7b99563125a30005854657162590dea186b5da5f38973a1800,
0x5c28d72045a180054506429577a28b6f9bf0e1c9115bc711a301e8f5868651962379df639df0028c,
0x408e48086a5cc2073e5f07dd6199948613b315df001c2a2dbe115bca3690001a36f5bf70d91a2d0a,
0x1b5d6105fa7c87b0194095e5a5f1d703e91001503bddf72e86a41704190aa2dbe6fc4510dbc6898e,
0xa2c236398b4ee60860fa1b4c52960e3bcf311475a35405e691002905d8e738a8b6f97362c700a53b,
0x284005d9793ce93000c56293b646539480a87c45104207de92001cba45a36edbd6fdc37f43d6443c,
0x284a45d43d78a278c6356783c08e77982799ee7c69067861fd06a9238cef63475502937858e62cfa,
0x3a20f6a93e67e2a599ba79995a5000638fa3dd8b589fd3a06857cf3a48009d9386b1a8364e66a9d8,
0x57cf93cd8a1a1fda50007292f635a63e58a7f46819d15a540054d5852d1b572739ca9277162694f5,
0x6992fa500054d4b8d423a518e3dda58494d46e92a4800771a583e126a94d4be9446c3d58a543a18d,
0x371e991d9f500b99424e2f4bd0024691c9c91c0061981370dc001ba79995798006398b3ea96001ac,
0x83daa4bda26edbd6fdc3a48bd00155535e2792730a1be7027208e108483d52d4a874e94358276d78,
0x162b354003a1ec3b94a3559284512069868d25a064299a235279529ca7335400560bd46d624314b,
0x491c66218800268369a94892a9d6779a0006ad9f4aa680015754506370007aa57520d5535e279028,
0x4fa779d52468e8d39d6e71800789e49765810dd8016349a0dc621ab67d3e62000368ed6a5a35c1b5,
0x4f9229de75a4800371517a1063b4f30e5d88a1ab26d3e9a000719a939d027097f5b9ff7398e7fc00,
0x61572081cc73c1f758417c8d55bd88535ff9a2926a4da6add883c39528e85225e01c110263062000,
0x3a4f64315079d8d7663b5e19f500b95fe4ea1c7a46e97001a452e0f9a0007298d374f9805c56918a,
0x1ea7b4a55d8a2a42358a8287894d46d5c58a733a0f59c9e659a98001a9368e76add810de253668,
0x729c5635c600188562974fa929de75491a3368e767e98540e954e688a436725c6544dc41a2c26d88,
0x7dd489680b97a97001e80e62c52e1323014792582457288e2c001ca635c5409721ae5f8b0005416f,
0x419735aca719a977298d62a017c81f75841718005615352e2d846138499f06dd62314d378414106b,
0x95e5a03e2c001ca634dd3e601715a46298507dd65c841355f235400718e93bda48b0dca356e5c0e2,
0x441847b1f16e97793c00378fc32c6b639a454d4b8d6131bca70a1e23a8145e54593cb83848c2d5d7,
0x5e0e18fc8c84d4a040117550c1054d789f7074199722c0015352e3584ca70a1e24194d0514995c8c,
0x79a4f000fc552350a1e25351b431628fc005b8e25cd6b8b19f696345a24f3a4f65258d95dd991975,
0x68dc679dea7b4d55622ca41578fd538d4287894d46d5c9ce7293cde7698e3540067d628d0e83d566,
0x7180068c6b4086b0000b979480163406a188444352a103a14d62000621ad4fa929dda1731cf9d524,
0x4d4d84e5e529483a0a6000a6195889686b719ad6a5ff369546add88b44306a18298004f9249de75,
0x6a9ab439ff0012a48a779d5da001ca634dd38e01715a46158a081cc73d7207dd6105f2299e896014,
0x5ea5d9980fa5c007b1f16e97793c00755d71fc3a7fa3f000da439a39a13d9de7549c85204f78b000,
0x7fa9b002987856b7d9fc1fdd607e9a001785f8f2a6400725fb2ad6b3c9e15e2980024f619e53e184,
0x68d9d49d91214813ea3fa6987a6d828554b528ec43d0d1d5862c22e7764b4a166a6800398e31ec77,
0x20187ca300ac08000625b9d678594a74003b1db1d58760a2e8554a4350f2c1864a1dd92d66a7000,
0x27767e75a690139e9c52e0f855a560927214813ea3fa75c973c422add63c87f3199452617a625d,
0x70590020005622c02298364ec76c7561d828554a4350f2c186775e992d770200052e6883d3d69698,
0x79297619d73e00f6125d020006d9c16a1c4115c071d906d80053555789e410dc00f5bb710086d9c7,
0x14e559e27a843701500f5bb710ec8b153a622767e9a001294b1ac7fdd81e5e87ae990224f6d94e,
0x6a501a7c0064196398e32ad75725855c99375a5907c8e792030569e002040edd70ddfe110ab8369c,
0x7a039a880061572966a1001eb0e438812367f99638d855c993756590d48b83ea00029ea729c001a8,
0x364e6705a45f975a8ce36359686e04195e80bea4001855caa122c8e84a58196a30018d65a1b81065,
0x18109ca2f24ea7002a20e4e381190a9800a645c7ac5c000e83d59579a645dea5001bb711a2115be,
0x6359686e040bea7001a26099070e046343b0bdd780e100b43753413051f28654a3a0f55214f97a73,
0x3b17e5d5a4a8ea76f18d38e08805a26f5bf642a873204082a7000310ddd7aa000115be702a6a9ce3,
0x62000691888694a3a14897a5722d6f3c988000390be10534130525e86548528e8aa40079deb5bcf2,
0x1a2609bf0c5d7aa5e819588535e2840436200093d98620ec5be57520e83b94a64a1a511865e9e5,
0x399a45d61ba8d8d38ea9000456f18d80420731cf07dd61060861572629937c988364e669175a8d88,
0x9ead001855ca5e95c8b5bcf2ab000794f89997aaac007894d93ea552a1a619e53e2665eaaa000d9,
0x9c8938d2af6b5a14faa90010aaba924f9c6545709ddc26d675a1aaf001a96acdaab8003ca0d5bded,
0x6099070e0463431aa1d780c2d7caaa0f5d88414d93eab61a1a528e8522ad5d48e7b65e5bd4f01a73,
0x641c3810310e5d77602dab9fda49c6ac5ed5d468455c60016fabeb1001ad69dc6ac0007a065aa5a2,
0x420368a5523a15527228a48004bea4a9e99621be702a9ac1c6364e6691757b6a3ac5d8a99c6001a2,
0x730207e0005bd4f3c9085b5c973dfb0e0983b95527228aa400364e6679755b5ed725cf5bd4f0e1d8,
0x2510d8ac003b8f89a4c43100009c2875a2b0801c7f0280004f052338654a12918ac0007c9fc7e02d,
0x619e53e11f5a4557f028002926099caa5ea7b5555d4f259c287884f8cd9eac1cc081fc0726031098,
0x8ade87ad5593c285bd4f3c8ec3a16d7259e54a278a4360a0007b575398f26099c59c28a954a86987,
0x52a198681675eaa0a0005bd4f3c8ec4216d725cf67a2b548e85549c7a2280e292002278a4368ac00,
0x1c69c0ce9c66c9cccc334287029279dea7b69955575398f26099059e04ab5e213e3367ab093ea5,
0xac80015053476b00019ea5d0d4605412a19aa40052894868f861a97001e4a5dd76180f3e25d61292,
0xad4000623359c179714812117ad0003b10d461672704a8ceb3000e638d6d73d6aac1fb8644711916,
0x7f2345a8942591123c0022c8fac857000e63c99c219fc976b5158001585515d1f154005a84b13119,
0xadc005208942117270488ceb60019c7f2b5975482190845cec2704867a3347c0073d6d398f267167,
0x97548224ee42098ae00011c46458460014d7905523eb0864565b51f366b267ab6976b57ec4711916,
0x8ceb8000d939ab26796d119fb5aab5ae2b959e3313c4e46ab2000ef13c8e8ce5e1214845eb9001e4,
0xad65d520863b908262b2000884684e21eb87edfc5b4f259e332591c2749536eba0016a3bd1059c94,
0x460954705127a5e7f2b5ac80052ab7ac9cf23d6d155e439a1aae99c23c00ac219ac99cae9e4155fc,
0xaa4005aab5978137ae4faa63359cf2ae6a90004f1391a13c0067aa943088aa40073d6d3c9678d19e,
0xad5ba7ed668cc18079c0ac800672b2aa5e497455ad5fcaa40013ea97edfc5b49327a334719e25518,
0x3999e5b5cfac84f8cd67599ba61ab77ed6aad6b9aa400118928688b97984228fdadc00789e497586,
0x7dea815c00115f710437756b7001483ac9c8cd6712117ad8005aab538e5dadab2000e83d548aa4d9,
0x866b5ace5d67ab615c00364e615d9e5f96d726b27ec468654bada5d228e361dd3addbe702b4111bc,
0xaa54d789e41545773d6d398f21599c59dfc8d2b567a5d435182244a43e1924056002b015d9c47dfc,
0x36457258943c44b0004b1304d46449001481244845c480019e76d0d461876084a43e19240570008f,
0x118d97061952c4d001cc73c4b7f19c118d97059e52e3486448059d79741212c001265d520488d19e,
0x975483b9ec5a586795190014d9754812233270eb4214a21a1945c00365c1679498cd082708f0019c,
0x76d1a21c8d37c97474983b8f8440e05998665451175c97983676216109d60e9d7180b55108d001e4,
0x1411c234001248d23400679db60a195284a46097001174644f8cc48978137ae3093c118658222181,
0x48978497f01f0665c14400148511411c14000ac097235fc7ec5507de45344f8cc480665c14851,
0x1225e12c006708d731cf140518d19e25ddb608528685515c4b7f14d051eba5e4f050005284a46052,
0x8cc570004912eb0864575204823e334644f1200097a5d04c8e7ad4d46a4f21d8145857001cf8d050,
0x59d71200015814364e67059e52c4815c461361aac1cc059d712c12050007f1fb155e41414d13c51,
0x7c84b000310edbc158001361a528e8249663edba229843f44d000488654a3a0f5599866e84d00012,
0x2791c15c00765b45385100055121fc86446134008d04b14449670461354d79055addbe159d70dc2d,
0x868912280041cfe225818685700049135e48694d119fc27c572591c274953d0db21c4d001183d495,
0x36c4d000dd1365e5208a118897914d3a0ee7b096250577f09f11800154897f103250963c48900219,
0x218908644600096250f115c003a0ee2504f001e48694d13c88609d94690cae16d21c967f11c27495,
0x4999012c006b123699a26fc4900014681cc73c5012d9e148466704d155fc1265e5208915ceb40d0f,
0x134006f5c068845711236a050001db12da848d21689bd70d566418d71dc51144d001bb711a2115c0,
0x7985700126148c23d85500123499a8710841480076c4b641a849921689c3634f6135ea541c771445,
0x491af2200048d266a9d8309902ac57a95d05dd525594121c0030126689bb6a03c486265bc86001e5,
0x4c27b9f094002991e5eb24000069d606c447248f001d780d7b234006c22c695272148144c8900138,
0x6c22ca619f27c009cd6f7a9552780025e75a2d24695a33689d002779e49425c006b5b0a68950012a,
0x283ab5903d0005f92c9cd757b54f3c4009765e04c1575eab37c00695a3368db002991623616000,
0x7bde95f50700186610f840c0037e5e618137ae4f3f40010c3d7003d002995f9e7398f25bda84a4fb,
0x41c0041cee7b186610df45a8361d9844aa7a8c0f621d7702aba98df0015853904458005214f3f503,
0x9788b04c8e7ae1493cef5dd729925a6546a3e11260117000e87b11652a8386a14635986090438ea3,
0x7a57d37c00610f865669461585394b3be11614c58f9445dd1800283614efa9d77621c0992a646000,
0x7d81846400755d6111c97f81b0d629460006e9ef7a57d45c007885737d07520f153e7259917461ef,
0x283811983fd442e85d3811a00119a0ea4614ef4640053a6852d533be11615180fdfe8ac3806a40,
0x22c1323a0f8461a850ef60572968250925b3143f7f83a0d9d7aad954695854cff512322e85d3808e,
0x52a0f84519a0ea466104468005615341118559e80fc387f9190025d3f4ba001e441d4853d174665e,
0x89a2a0f01b970df000f23b17e5d5ed690df10c3d6f9c06edc46888e4694853cba45d03238003a1ec,
0x3e588812a6159d7aa91c000fd40df10e43804dc937e8361587640f981188468005614b54d3f84566,
0x8d566092268a83c9803f069f20865a37e4f99184654f8468000e013724df37c00a0d826418d86aac,
0x1e97c5520e0137262a9701b47400611813e0e06556c726640e11c001a44691c5626852d534fe11,
0x40cfd001e97c51d5d0390e013731c94525c1501f85c451041c7dd1d0011c95e5e5c813442646491f,
0x4740052177468fda0d826418d3d988810560e5d7aa91a001585593f4316652a260f2604751f868fd,
0x1152a000e83b9ec5298486a192e9876191d03c1679d6f6d9c5115c0811904740075eab80c397300c,
0x6a12f620002e98740e4f0e5cc621c0811907980011420712016a188001b64bda26f5c36418d71dc5,
0x475484a96f79dea7b57579a1a529880e64fa9443700f43d00073188702046418800045621bc7118d,
0x210aa4758464a5e51009725cf175777ec36451e5262312c1524a05d000f8381952dd4447400a0d82,
0x4fe5c5b02715cb70024093804174575dd3f3f51c7111f75a5e111c90245d0003d09dbb711d66892f,
0x7582c85df4069a22763b6b5b0210db43915508c62bcac3e82c000390e01372650979843811d2dcc0,
0x1743d3f42c001bb711a22a92f17400604b79024e174043b98497809725cf7ec3602a1683c45111be,
0x18261e1a2dc005d42c2e9037b1ba5dd3f59a261743d788fd0b0007921a6082c7b1ba5dd3f59a26,
0x701a2115c44bda83f4003b0d93d1585255079dea7b5563d90c528b776c2c6f5c0688457112f6a02c,
0x47c000f5a8788574bda26fdc3468ee610ba97a57868135c4219027301009726727ce2b13d1a001bd,
0x468002e903508006edc4688456f92f6aa0f856278c49d1743e6b49f3e51215d726565799d774fd1c,
0x5be459123e0297985e560685675df60dd1a001e77b51f5d4f247c006a12f2395079dea7b6355d51a,
0x8d1f0011a6edc4688456f92f6aa0f89c9d6b5b027cdb4f67767e75368ed49cc167591981dc5a11f,
0xd1d7958370e5fe7da401108f97217025cf029e6001505c0ef916448fa490297985e56314397a221,
0x1bb711a2115be4bdaa83e27275ad6c09f36d3d9dd9f9d4da3b5273059d646607856847de78c579,
0x3b98497a5704d71086409cc04025c99c9f38ac4f7c4005dcdf4fe649011c65404978f8025697edef,
0x7983d6a0574bda2691bf845f1541163bd4f9ce7259a3a8f83c5de6031544655923e11a001e78d5ef,
0x2de1a3e4ba615f10015053cf29cd177a5ee292725dcef59a3e60985868ba29000509e48694e6091a,
0xf9be4bdaa83c9d6b5b027de236d3d798139dd75972754546249ca40003d6a1e24bcdf6920300182,
0x6f9bb6892f6aa0f2549d29000469ec6e8a479dea7b57793d564fc38725668aa267c6036edc468845,
0x6f9bb711e596039732945c42c422739c85485d199a20f4bc9d25495000fd2914852516411e210c3d,
0x12406358a38d190012f6aa0f89c9d6b49f27c00521493a0ee7b116411e27914a40d86559e810c3d,
0x4680054170458ef64d85978137aea55dd79512436491d4680069268846144603f7f8388ac1a7d9f2,
0x8c57908d750d1d795a210e42d0dc6d901f29700973c8f02a1747400469ea7b63508d758859664ce3,
0x9d4ed49cc164660771684691d5411f45a459123e3c57702a72472179781a025fb4640079dea7b635,
0x4725e04c09991fb655693e11a001bb710456f9c04652f27daa15e0f89c9d6b5b036d3d4067767d9d,
0x47c004bdaa85a31115be0f823884841b5129719504e6799177474005411653e739c9669123e01177,
0x8451f3b98497a5704d719027301009726727ee2b13c4f001ef5ddc04fd1c59a578a8267584006dc9,
0x6299597a5704e645f4e05c57a755d79cc260fdbe0c5cc9c9f2260310011a79dea7b6355d51d69268,
0x6aa1689c451103b725cc06c5485d19001a4636142600079dea7b6355d51d6926884614634e344985,
0x1427921a539813fd190f45713c31541163bd4f6167397a7204deb5de64654f899912649d62612f,
0x474002a95053cef7a5855ddeb978132a80079d7793d3f04d6697a26614ef3e5872612f6a8aa858aa,
0x71144081fc5a41c3126047c00702170f01b97144000450fa179701b47c005414f9cde99c97759a3e,
0x511d69806d0f1bd885a336c66379a1639cb9495d798006b5b0a7de50001c105f75100002a190111f,
0x6aa0f799c41143e6fa5c08c6d885e6001e5768979d524695e66f9c008c3c8865c1b5e600045081bc,
0x8d57793d754fc390e013731c959a268a91f799a49a21106dd69701a0fc3e711f737dc0080df0012f,
0x79800475ea7b68237c430f4276f9bb711d67f89f692688443f37c007ae4f47c00788aa475e77a9ed,
0x656645f577394fe45831540310002c52d53290e6465ec6e91f0e0df7994e2a82c001e497587614e3,
0x5f5724fd1c95c4f001536904f8d613384a32325713c00634f638d1252d53614ba97a1a04deb47d81,
0x5996c980c4131fc11d536922a8441b11c00375d92297511cfe11c0050a1a6051a7b44f765753f8e1,
0x114436f1c4789a215d4e0c4475294b4302c0004f7b11f475e77b4390e013731c95de5e0813f511d6,
0x221adab84f000390cd8882447000f665926635bc70c456f9a2a50d90c400560950b1aca51be6fd2f,
0x6ed3d12da3404940019a601253e19525400411779919599912159968108c001eba948a00047761aa,
0x3b0ddd72e8000e84475dd60dd93810aa001aa221ab369a349c8530cf72900048c946b1ad6c1e5,
0x1af459244680082e0915919001af6c9273688530cf74580050101428b23f800368ed68cc149cdf,
0x7068b5d5ed5bca47611a50101429a3491272159130d133ea896363f5f0381f1e886db708d519291d,
0xaba14001a212dbf0f5a87628b222ae80c006e84b4a8fb7bc00399c15f9ba001bb7104b115be700e6,
0x755d63c0ea06cb65522919400a29a9369016ca1a0028b464fe6bdb2490da6a6170003d761aa221ad,
0x72cb60006586e18634e385dbe6fc45869ad22122491aa760d268cab725404098e32dcb4ed5155d93,
0x66cff0014d555202a4ad3fce5360d6358006f21a348006b68b6f9bf48924115bc349a3635023718e,
0x2cc2f82e1b634b30004f7a1eb194b6348456fa1765a04159d73fcd6761aaab8881940015d1f232ab,
0x1eb0e4138123696593754102d8006a8886acda3b4df68e6049d9321591810f7770565c12d5e5eb,
0x368ed215913dddc2b17092a17000fe6bdb249cda3b5912c9dc4b5703fc00826043f9936ca6037cd2,
0x348562e8397a1fe111d664cff82d8d2ba1b2202385d404050a4ed791f1916de4a544b3001af6c927,
0x4c8b3000e6705757b56f195bb710456f9c0a2cb33bce3a89d8659aa812062e865001722cdd883cb6,
0x13c0047c8aaad4a5898c4d48a0014d555324828857cad3acd20005747c8a2314a254b60014d55564,
0x621a86fdc313de8159d72228b0b6ae6a5d87f60f368e76c9401cd7f7088a53555480ad2a4d840162,
0x555202b4a936100a1c4f0005747eab6558c991255f57aaa981380e0001765fd2d19400690656884b,
0x9c49e0012c9de7913e81364ec221a212d2a621bf70d6f79dea7b5adab9a976047159d739c653814d,
0x634865bde7ab9d8982260c89e3fe041583975ce03fc00114ff3fc00105f88216a3fc005349e9be70,
0x6d9a36bd8d399025b5c973ccb081447593b2097d000d93b1a21404b135a8671bf70d9059d212228b,
0x6ca08001be6fc4508144711d66052449da920ce77e00068daf40581001ada2dbe6fc88490456f1a2,
0x3e4d6464b60c9678b83200045081446f1c49818d6a4e3221245a9aa68dbd7ec3c05e2e05c00404da,
0x1c40e9d72a8e3658ae812060dcaa0016a628aa7c8aa00088491aa761a36edc383c382ade87ad8d,
0x7f5a30c8005f6087e032114177121405c002aa146a5e20c8320026d9aa6e9ae709b0ce330cd05014,
0x512b76f1c4755d65a8e32a0326b68b685bf48924221a36bc824eccb808de550aa002087e1a90b524,
0x73e2b0501774caa6fa8b159d7820370b5f25a8e30c9c4818ae05c000c9a92a1bc220ae0c80011420,
0x2769dc328511d6edc4604a47611a49127a8940428c3464b27ae890e04f001e213c320016d679c9,
0x491af429515c2866dc4f001bb712a4604ef49127a848522e0f6acf730de2534137ac5747c8c660a8,
0x6aa01081cf07c0b759e40fd4d04df247d07069983c63444a7224c93001be7028b8204f9b4a86a522,
0xa19b724c00705ba05d2c735757b56f13c456f1c4634e3628939d8328504f0026d9baa3a848b83e11,
0x5c5179959563125529843a25e520aa00156370a8002086a522491a36bdfd500677b473540f354570,
0x409401ae0f89ccb6393b72d9375a602086d725ed01d502a25f2a94d9bddfa39735fce224c0015cc4,
0x63614788e3628931c8b6221ad6a60824c001edfa10477754b6000936b68b6fd224908868daf6a9d8,
0x294652cdb741c004b5d455cf1000ed772515e4c3000bb559e82ec0070dfd6358a38cb6000456f1c4,
0x8fc563e8f155e936dd1d0015355a358a42386e1823df22e8c36adb27623144c3475cf11e876380f3,
0x89d73001071d979771b76ae3154d544cd07000ed3cc7c2e68941ca54cd07000b841d216c29b75d33,
0x41c006c9b03b5dc484655e5d14b55d5f4005cdb23b5dc3dd793c573001074b540750f1678f76ad54,
0x4ccae7f8ba47693a25b755d07001ce3c5543dd1d000e36291d41d735012d738ba679577fa2b3dd54,
0x1394dd46351cd000763c0a52f0b338173001a96edc412d8139927644855f5076361b08e3554d21,
0x3181a3c8e47c997aa1733c4f07e14d555cd4815e584ad3ad07001d446e8757ce87e000579613a1d4,
0x41e08368e76884b6a19070dab6c9d8195214ed8d70953558f98d6278c58a08c3c7f6189803019dd7,
0x4b5ce5450a3b5506ad54a02279e59e7e80079dea7b50741c0048d266c1e56ed904da0868df8001a4,
0x15d8a7f43019c7375c8a8707a4711b4115f2280056d6145ce83d59a6555f5dd254f11c5225e47000,
0x48553542273c90a01d51229e80e47a8ca380925f085fd1cc2e87218010c7759f3068c700156348f9,
0x3491fa95615894a51a060007a0e28947000820da39da212d9070dab7607c2e57f725e54ed8d83dc2,
0xfc8f7ca17000c78190a3b4f3541ab7607c5fd33471e8a25b755e0b00179771b76add85460f471e8,
0x42c4a45c00535647353256e2c00057869cd529483a21a0015b585173a0955221a0015608cef8618a,
0x87dfe5c83f97e598442486806971f507d9a0015b585173a19a57d354f26a5226b9726c06ccc13a11,
0x9b0cc1384a42c4e0018a64e2c869cc8d80a0d9c987d9a5d59a000ba0bdf28601a868007323602836,
0x3de37925d185e28668e36359686e2c0bdcc8d80a0d9c987dfe5d43f45e117366a52a6b3a14f57d3c,
0x4c4e368e76add82e4398d84e001a9471bb711d812da36a9ab39927484ed37ddc21553542605c17f,
0x6add84b4330e55182a0b001a96edc468c45701271399113800368e76add82e4398d99a001fa82deb,
0x7118d6a6ae760e366a270e5cc67a3608140511d52d60b0010a82da9139c46f84582c00820da6684b,
0x1a9710456f9c041c4e1380079deb82d216b1e57104b115be8204e82c0054d5082c49699be115bc,
0x42a2c4b47c2e57f31dc97099701ce4229e8651d60e66006e320961897c2e085fd138005457070a2c,
0x732320806f511d64ecc92280013a08368e76885012d906fdc36add87953b41d8d83d2154d5089cf2,
0x325d6738412a1e87c8397301c2a0002e57f2fdd77088a0e5e8380a85554d481322b4a9a1cd831c00,
0x28d3b325d6105f20181c732579683903dd73814d55520734ad2a5613604e0015031d2d9ee7d49d97,
0x2680082c4e6b049699be4867e115bc71153635a9ab9d889ce3368e740a0f6798a9e4a87aa351bc29,
0x726ae6adbb7104b7f8da3b4456f9c02e835731d568da649ce66456d771688aa335400a26a1f3bd93,
0x1e23f41c009de7867e8089d532a000269236b1e5711f870045268006904e9de7867a8054e278ae29,
0x1d575a60310785e81f094e497d8e085717d52b5a6330014da115b585204c8ad57ceb82c00214e4,
0x44e1b6384a002388cc7e3be859a94a9ace83d54f5ddee4ad959b0cc1285342cd75305b50dd263c4a,
0x8b2794b47c2e57f725fe708ba732368c9078800a82c571291fa95615894a5184a000bc1295608e52,
0x7f8ac2be0c44cb116d4d58d554c44a001d447eab21d9599c5b00085650e414c0054d5089cf24299e,
0x12800a01339e4a267a2716c0012a804ce798b19e42a2730154981c25fdfa14e050e4ba0ede87add7,
0xa667d7852714c870012349936149e56edc436c456fa0f129ea7b45b54d568d6313e4230fa18980c5,
0x35c00390bf75d732bc001143475c875cc78319f249e200b5cc62c0a786523ec7a900870012d5027b,
0x42d2d5027ba667d7852765d9439087000af319271cdfd62de194cfb35e2002a529007a42c0008144,
0x16152a8851943001d57581b860238c839158e042c0079dea7b6828d631194230f1c28626006887,
0x530e82f14f5dd064ac7659a3a2cc005854a735730014d2cd554c9064828757cad3acb3002a547d4c,
0x35c20754787dc06978c75355573520578ad3acc7000e875148734c700150370c7408ca4ecb315d73,
0x520290014d58dcd2cc00558b37b6358c4af1bc764ed7331d4c53555480ad2a4d82bc000e4bc73106,
0x1f0b95fdc9708072bde87a839731508c88a35c207546f0a4e41e13b5ce5f7dca3018ef978b33a28c,
0x1c4007a1ea04c390e033731c95422c828d775a6006cc91b8258610297c71328aa419735368f1bc00,
0x5311f5854a5cd464dcca351124958c2bc00535559bd209ccad2a672394d82588a001c973c83758d7,
0x5023635dd52e0b538429000294b5409ee7d49c6f55871228af0e4337320a35dd61b9ed540dc0a400,
0x3a17753d664acaf001eb6686f001ac125234867e691a66f95383c456f1c489d9e9e4297ad9a0e5cc,
0x50c6f1da3a2bd4d229e8a3c398c82497c217f4730b9278721806dd63181a391f365c048e00400057,
0x57021000a82682982050129a4689bb6fdc383de54867e54e2767a7921d5042a2c4b47c2e57f725c2,
0x279ea9dd40558b90c6500a400485334b1e56edc459c4b6884521a5014a602e4f69596314d464c605,
0x731c90a5ac125a048d21376946f8ca115bc7113b2cd8d3a63b541ea22829001013b0501369908550,
0x27a770c540938b9128006b04948d21375a66f956328456f1c43a53b634717789e22a3b0b8000e438,
0x1fe187f8231f248739541cc00534297a1550b9013b05013578129214c5e56ed63688f61482900156,
0x47d4a21ca853cee99d9221c004813134d5e99ca8001ed898a20d1d7920e008e1b21c0021453390c6,
0x1cc8704c390e1c9940b98155489e4808e1806e5c2bd4a520e81cc009bca89c15c5193a340af0014c,
0x115be701db499365e0c036d2c9820f59e781cde87a839940b995853814af528e85797753d411cc00,
0x758621b92d0cc0049d3b638e462dfd0c0684b677670637e48700121a01336b1e56edc4404ec12da2,
0x9359c14e052bd5452a273a14897a5c0181f7f073001d738087000390e033726502e65621d9739194,
0x7fde5761bb710d93b10e68845701264d852301a3694f6980e71cde77ae0f1e46f8b0130e4387252c,
0x70da963433938872e4560c2567f4b549d9739194758831b9c94b4620c0006398b390b5001214cdac,
0x65197390b50027767d676823420c00364ec43850541e77a9ed6add813578559753d915149a26edbf,
0x7dc782d400541787b5405d478385f7601694fcc7001e821d561d0e9939507b4b920d2d2946e75a55,
0x9dd402ed7b38430000b50e5cc6802035dd575a77980c43257a390c73a55697d725c4e14ad7e5a540
]

private def ch_0_1 : List Nat := [
0x1cc306b04948cdd699be328456f1c44ed8d1a9a9ab9d8368e7778b579deb1bd500e5cc3a5a035dd5,
0x65d94390d00015708e18318e43c1978b2568a8ba23df631c0083e110d83f7f8b50028254073001ad,
0x2d411394af31cd07a25634cc70014a3a15e5217797941041d753c34898e5000392e9d87f83634c00,
0xd04ea36934b94e8000bcba0edd7861fe0b4c686a078ad544e800a652c59d9c9e20055242920b9,
0x5794853d0d97a5c2c044725287f96d07d6c1f9fc4444c0c0000bcba34e187da2f23cd3002779e541,
0x68c456f92614a8b300f6438db39e601ce8031de77ae2c04d3a5056767278800af34e362d54a3a0f5,
0x3b1a871150212803d94158d9c9e1464c6005704c000570c122491386b0d93b0506a1bb7104d12da2,
0x680dda51be328af000456f9c0085503b1a0a5021001216b084364ec3d84d1e42108400489386b0d9,
0x540b33a4af000d93b1a26ed506a12113000131ad368e76add80e5cc085c42bcec795504842100049,
0x688f61484c000af084b33644c48d366a1bb68c21001ac12523375a66f8ca2cc004993b131ac48488,
0x8400364ec1404d5e04c27956a04f60c523221a26edc36b5a9ab9d8368e70cc31001214c5a86ed63,
0x221a66f9ad115c46a6ae760e70b82e0002179dea7b5550c5ac48c88699be6b445711a9ab9d839c2e,
0xc8ff0b8000c14d085e87ad550b8d93b0501344ca649e541eda057548c886b50e4544a084006b123,
0x551a3800310002e486806a1bb5044b689d01496d724f62ac2e0016f79deda65757404b6403d78926,
0x486806a1bb7114112da2115be672787428b5f96d72436908316c1b1488da801540c4007fd334d90e,
0x5566f9ce709c43300189630f80c400364ec1404d0b9d80c56f7b5757404b641a8498886b6ae0b800,
0x731cf0e5e87ad6d3856aadc1f758417c8335311f21c3103d25655923e02e0014a8580f5080f0014d,
0x9396f20ded2e4654b5c2574310002e6b04948d21220dd699be6b4456f1c4ab9d86343d789de729a0,
0x3852b7a6655d56c988aa61a16128005bd787b5751b8e14b5801e13f7dd69104007a1eb21d561d0e9,
0x39c3015daf49c710c4130e5cc6802035dd575a77980c43257a3904a558e95bc4179c310025f5c971,
0x4b4b99424e0e44a001ae9dc41001ac1252348488375a66f9ad115bc712ae7606a635a90f5e2778da,
0x5b5fb130005bde77a9ed5e1563d852689bb6fdc36a28b63488ab9d86a43d788da39c30104657095d,
0x7f96d5b01f1f9fc44569044005e2422d41139411000a8571055794f7a9ed4d22a08d741a6184508f,
0x981b06c522492003695436d60596481301179deb34e3604cb5528e83d55e53d484365c2c04472528,
0x424690c0000c4d93b0501344a486806a1bb711419e04b688456f967671261545278a8b2183015cf6,
0x670506a1bb7104b688456f855149e2a2cf60854d58db06c5344c52249200368d1555ea5516053e48,
0x6edbf6a28b221a9ab9d8368e70f5e20a54d10520194ad2a5c2400d85882900121a01ac50678364ec,
0x1c4313a5634dd392b4a935100044005bc9e7aa3b22831000d93b0501356f79dea7b556554f6149a2,
0x84009d2760b8110c0296b0492cd23220dd699be6b4456f1c4635a9ab9d8778e70f5e20854d6bd27,
0x1a36bcfc3553e5599f8a25f079cf075d609a2d550a0a34e25b82e002709b0cc334460a4006b6ae,
0x7f5f426514271cc1582d75c22001aca51be6fd2f114436f1c4761a2084dd7686a0b9244c2759dc2e,
0x2b0f05ac31001da274979d524a2da3368e75d8a2295c28d4bd57430001a80f52f8423d689bf08818,
0x76231288462e52d5143120591956560e42200250938391180067e4691c184790d45287265c95a1fb,
0x364ec3f55079dea7b556554f69cd879c9db5d578089bb7105d688456fa264bc840c1ad6c1ff43915,
0x688dd635ca0b9e25354e144e93556f79daf5e02c76021491309d6770b8009c02933829001580a42e,
0x59d7075d6190a30ddf28b41a05800491309d6770c4000466d9aa6e9ac29a512f4a5be6fc456f1c4,
0x5800768316bcd52981e0015352e6884e11085da0c5af3554e559e2790432462838c6b079cc73e5f,
0x9b66a9ba6b0a6944bd296f9bf690456f1c4688167298d804207301e085d883c3d0e5e27ad4a5354c,
0x731cf0e5e87ac1f758c84ed970794d555202b4a9400d8a1d625fdce0780015d1f5314a7349507800,
0x78a0f368e76c804079a0679cc89c397a1eb0cd4c529529be739c271058009ddca634e37160140820,
0x80ce613c1e00001008036cdb86e67f6b02e05a749d84948c88485a6691be6b4456f1c4ab9d8851a9,
0x745e15457592837001c97f81d7587f0c8007a1ea471fa0b800558bb7a14047029002837bc9469032,
0xdd8d65a1b7357308cf58d59b7e91f47037002520c8380e91faad954958c86c238d5fa5407c5f106,
0x4b57c0dc007e9505f07c419b7785515d639124006361b08e357e9505f11c419b747d5f66d1b11800,
0x9c2b528118000dd4a3d4e852046948180c838109eb7591f1fe927d80697809125ed95d751b1e1,
0x109d61fdf6018461266f48272201e35a6611b12d4c97c1f1b750cf33ad5f118005354a974eb52049,
0x1fdd67e9ed09c27001559cc466361b08e357e9505f2891f1066dd51928d25d6251180094a5306032,
0x2146edc4688456f9c039a8b468a4762086060f89d2449c85205913ea3f0a5130b8460dcae7fa89,
0x5e5d14b5570a4007e950471eb42a060dc0079e358c4230d03e75e1b382600e51c0e0f17f8fa1fc29,
0x29085a9368e701029001bb711a2604456f9c039a0849c856442e0dde77b4295d5ab784ed3dc65,
0x78073a09562ede87e97081a379321a0edd70b4290017e5d5ed501505c2067ae379321a0edd70b43e,
0x595e05fa4c8683b75c2d0ec0013829761aa085ab6edc4368ed68981115be700e649cdf646607703e,
0x7261f5d57245e5997d040182457d4f7d53207d4897006001e77b57d11800541708dd2d5e57f7add1,
0x700f737d91981dc119505c2379252d5e57f7add147013761650ecef64e1762a28869cc8d80a0d8b5,
0x77046541709252d5fdd1591324d55b53c694200a000296c1af6c927368ed6a5b16edc439845215be,
0x37d9121660770f70f9e0a095658de87e9462f16474424001af6c927368ed6a5c4114856f9c03dd91,
0x4d9aa68cda39c040dc00691a2821810dd2764429001d86a8216adbb710da3b5a2604456f9c039927,
0xdda46882979dea7b4e6821818d4235d52786085645e1194f3745793052d981573dcfa3182900123,
0x39927645dc0a5708dd9e0194d09004001eda09757802900029085a9368e701004001bb710456f9c0,
0x1a409c27001aa085bb71123291c011424001e226804761aa085ab6edc448cda3b445701a4689a3,
0xec3e56d4f420692b4544b83b0003e3acd857c924f03e000ad151280f800a115b481322b55f3ac3b,
0x75a32880771e01f074e4900bf1ea523c18e1da1b8c42a541f99103b3a15f53d324f054248d801000,
0x6794109d237e1264d88468cdb9f0da39d0183e7b3092d3e57f1bc7c2e5c950dc27f8ba41c7e731d5,
0x7f923368ed26845700ba689a3399272e191772565e5e7931500100001024762270f4436edc46f9c0,
0x744490011c0e51d0f8007ad4c0ec0052952585310900054c049dd9e89e298adaa085ab091bb711e2,
0x49c856442e0903e7ac3b535554c5202b4eb5790a125ed7ea060dc00124f777157a4dce1240016d54,
0x205130f80068a0860527215912042e0f9eb3dcfa125ed5523f7e9b75f02e001e20dda468a0f82181,
0x50678115c067a270dc2e49936211a3368e7405543099c708f95fc3e814ba7f9f6109d61800400085,
0x368ed691af54da971127115c04599178846771708dd9e0180a5340400004486804cde56a9bb711d8,
0x19e9155c2e0015042970545b5a182e001a26a1bb0280048c976a99e89c06001ad011b06c84148d21,
0xed1f529619bd46571629ccea9c95f258ee98d9201c00821816edbd6fdc30b9e77a9ed8d63128556,
0x5c5ee9959563125529843a25e52025001e77a9ed8d631a08d619c7029e914ec6d758d7731cf0e407,
0x942500156370ef72e906397080906081cf1981f75a18340c54ec37001e804c39730d7980c40965f,
0x221aa7622783d9e9dd4109de2028e60ba8b6f9bf114936f1c468c07540370954d9be8577c0700057,
0x95e87acd60ed1f21d6103d524c425000390e1cc7242035dd61853b32e02379540940054c06691af,
0x72d91721703b4f36957f83e05090390ec2400101369a867154800270028b6f9bf115bc711a36a0e6,
0x75837115c88160e5fc240028d35e058397f0dc00090458082073039159eb21c2400154544ed0b800,
0x15455e3c3dd8e1080072d914edc85da0e11061724410002e72d8e6453b090d67a0390e1cc72461,
0x109cb639914ec41a36025d86338c4675a0e1807e081cc7c85675c2d0900020861724460004510441,
0x104007220e5c1ed5d825000240f4436edbe68e8b09c24001e20942768dbb6f5bf70da8398247a9ed,
0x6edbd6fdc33983d7899163846758f7105cc0942e55dea0b800094371142500039159e87add7380d6,
0xe1e80804272e02638370000448924091b26be3c4982ea2dbe6fc456f1a3638de09000368ed68db1,
0x6edc30f5a8788e66e841811d3119d664d9638c27001b26be3c0b9260b800115bc711a83996d725cf,
0x821ba68d366901705c000299c1484b499d0119d65b5c97ecab180f90b800489240ddbea2c2e09da3,
0x1b6a0dbaa65eb6083985458090009d27604521a01aa761419e19e89c246d8276b5b0795bb0b8e6,
0xe54d04e363a0105225e0dc00561494314d7925d61c10766997ae360e4420002452e6883d3d36c37,
0x61cb7790395294d04e363a0105225e040000dcf63a4d91f5d70293d36e0f528426da83a65eb61de4,
0x67c1010a0f2dcdb7664649e995f9eb215150e1c97f89b189d61fcfa1180052842108006da83a65eb,
0xac00725fe189d61fc4900038111eb75a9914c7fa75e15adfb7c8180ae300ac003d8e93650e1f5d7,
0x9704b0016e725fb2b16b3e84a000da39ce467e3f124381ec3a1f0ac0adeb788f22c54d8311b0ed62,
0x785fe5b8ba3ce3630d6867e2e0d07575cef1dc34001153c949129e1a65eb0e43804d1c7264d188c1,
0x3e8321fdd68c01f039f9038006082b6459d0d11512de212881784faa65eb124380ac005f87b2e1c9,
0x2107d1d5848862e47c2a0c9f907c0800148525041240097a5c6141938df91f432000892047d61de4,
0x9a1588560f36d272142b39a085f85e1ecb872591675fe0d0ba8d8c367c0e7894d1265e614e33bd10,
0x724c31243c6458e9825c3dc1f55dfc8141c038006b5b0795ff6edc476008115c00de779d4460914b,
0x70006a94b83cdb695bb6f5bf70cda3b61e0f5a87899d5a17079dea3994d1054e732265e45e1ecb8,
0x552278a62b725fe5b83575e1d1f5823d9db2401c001c25b97f724380e9eb75cb1828ba0b6077c96b,
0x41d7040006a82407000071aa039b6090fb038005600e03800364ec6a1bb711a3115be368e767c1c,
0x241e47a1eb76d871d50f618b07751f92d555dde9090003d84275c7d070006d9ba3ec907101c3d87d,
0x8318e0d0003d81c1f5d72dddba65eb0e4388d9fe0d41c000ba0fe0a461540c80083d4a4341c53879,
0x789e47a1eb76cc22c58261e24876225fc327f8400e83675834551578a41a7d9f2062969041c001ce,
0x105cc5e4b830d8e644f755e05114208080e000d93b1a8028fd6edc468cdb114da39c240714e1e490,
0x7a4ef53d5c7a9573a91b5800e0000e071aa52e0f36da56edbd6fdc3368ed8783d6a1e25c1e77a8e6,
0x789a36a14d538d939857125aa52c5e2e21683e5e40da547dec378397318e8d9a108144755cb5dc5a,
0x7f8200014d04d1097984165ec7a54f0800061cb77914a5350c070000415803a8b6f9bf114436f1c4,
0xd8b97f8320d5d78447d5290f6185f7c1e953c24000f61f5d7071dba657b79deb082100be360d835,
0x8ca2b0b48f7c8240002f0a824a65db891828757f82832551fe0da2b8c88f08df68a0180600079e36,
0x61e87ac2319a992c5db8918261e1d8897f5d9ed0ca2c7f8f00e83675c245520a0d02d5adf208000,
0x79deb6420d111fe2ea360d5d71f4f6171e2792100619833df07a54f02000561490814e789e4840c2,
0x9b4144b1290203176a7a50675039d86a8d93b1a8028fd6edc468c456fa8b36cda39c206da83a657e,
0x7b5560c1ad6c1ff028006da835bde77b590a65756220d2e8447f81700001008036cdb86e67f05817,
0x4a828634f606000561507a9ed558f60702945468295fd95296060006a00a6edc4115be05d5079dea,
0x8020000e613c23001a24a9c371ab17b69508000364ec3f40a4bda26edbf70c210c5da69daf06283,
0xa5151a0a57f654a5824000b73e585629fd091497c65d53424000f2abded19c240028308da26fda7,
0xadd6e5ace20c0000a1ea7b556090e66042919cb609000689c30902400150abc2800024782b17a9ed,
0x198a726e9084a2d3894d0241b5ac49972b7064320018d3e46b88d855c9757b65a97ea1540dc02e90,
0xa5503be455c8321aa5f372905b970389065ac66ade1207c19534091265c024004086b63a5f950dc,
0x689a3398095594e7a9e2792285401d758480fe58974268b41aaddf201464914e363405000307823d,
0x722055e41d001ad69c310240008431769af4fa779d4205614b54e110928b685be6fdcc73e13115bc,
0x15852d53845180fcb57fa290e9d723df27d82d7319d8d8c36452760e190755a5651e51c5407400,
0x7ac130aa100140007cfe7ac2007c0061c980900004c2f840200020482593755d63f8448d9fe0d41f,
0x115be700e602581820316aced0768308dba706a49d5757b6775bcefa848b0911907d99771704b4b2,
0x691757b6a05bcef23aa1535e422de661c154648d0340b73e190300b001d8061aa4bda4015bb711a2,
0x30004bc0b0f5e25340c4a8fb238f402c00399c15d48e7b56f030006edc4a91a2115be364e66e9c1,
0x34006a03d79447789eb364e60c54d6aa085d5ed68dbd6fdc315c3b47d6f104876600f1148c8129e,
0x3bdb0a850a22e0f6913d9de7549cc1036040e4ba7adfe2b83e7894d15d1f2319803400659930fa60,
0x3c0b0000c6edc4115be7029c0358205ce93c8ef6a975a861522c0c000d9399aa821757b5a35bc31,
0x6a14d3642c6a80e9a27525c0c0028302db60400c025be114436f1c4789a811deb534d90ed1f21daa,
0x49cba6463630c0e001a80f5e5788d90c5da535aa0b268038979d40d001ad025be0c5da11443711e2,
0x8554b3b1507a956070f603c00364e6821aa52d5368e6889c3127de26c14d4f42c9dd9f2e07b9d5fe,
0x54c9f78a0f8554d5389d36c2c6c13d9de7549c850ac0f000ec76d5079e990b14d789e40881000182,
0x1761a0a5785fda580d001db3d81c030000300d6edc4115be7000e6880f6a80a3b00a0000f0414b,
0x52d53692687c61108431769af0a13e7a9ed0351539c5e2e072676297d01b75a5c0683c7f2260640c,
0x9900c00208604283b5bd6fdc379dea675fd105cc7d0c342c1b6469609557034003f5a26fdc30240c,
0x52d5369268178b81ca110865e8a431769af4f99f03409685cc84c397ac1275d1f2f984448ee654b4,
0x5600a4bc0c6edc4688456f9c03640969268821810c5ab3b41d014000f5e25354e0b0493ec0c364e6,
0x6cdb86e67f05808016749d8110112249007010000040200db36e1b99fc160226d9aa6e0526b0140b,
0x29e54880625e7b678279e006001bb711a3115be8228b02800491366c009001a408c070000100803,
0x79cf25bc09001d36d1d05f80700001008036cdb86e67f05808016749d811011c101d236a9d80267c,
0xed4a54a6f9ce709c407000390e1cc724076418d0244535dc59816d0f0f28b96701c00811c7a657e,
0x85d883e147880701c000040200db36e1b99fc16020059d276044049dd41078090019e89c077a033,
0x180901da86a9b60b9d8004000040200db36e1b99fc16020059d011010061400948c88691a26edc3,
0x1008036cdb86e67f0580504404
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 788 74 0x100000000002dfe000000000001fc0000000000005800000000000000000000000000000000111010000001000000000000000100000000100001010111800015cc0040000001000000000001001000006660000000001460000002220200006000000006220026204440209a002440b911c0000000000000000000000000800000100001000000010000000000000010000000030000002200002008c4002085c08c000000000000000000000000000000000000060000000006600020000600000000000000060000000000000200006000404000004b0000809428c4000000000111100259300000000200249080000004ec6400000000000000042020000000068000061cb100000000000c0c0000007941850080008001033200410410419999999980400000451ddbdc1cdc0010000001ddddd9ddc1c31c71c7773b3000004453000401441021c51c71dddd9c19191111a28008208a09e08e00220e08228efc2eeeecfff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000300000604105e400246166061617614616160002100200000000006626400003971991013202a2222a6065600020666060206200000660400061662000206020001032b20039bab8a9fffffff5725c1fffffff07
      ((Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 137, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x942fd00141515c7870d98a4d54f6fc7d8dd84d857b6fc00134bec82659f029217bf000aa2af046fb,
0x94033bfc007cca288afe0014053db48ca3ba82fc712fdbec2c20a22659f3bf0007d985659ed7ac6b,
0x1c4bf6ff524d7935eb615917ce227aa396d2328eea00b2fbbf40071e1cbf985659eb2086b93eaf,
0x2fd5054571e1c366293553dc05f637613615edbf4004d300659f520a11b01cbc0400291f085f00,
0xd74f54934e2971e1c3670200145ab6bb71e1c749b4b62d0c06d3b7011aec007d8dd84d857b701,
0x70ebbc0df6615ed84cdf525c7c061caec005cad3c0a4d7ad85645f3881ea74a39b71b48caa004703,
0x1c787255366293552f2d5e984a8333afd001f6615ed84e1837de94ddc7c061cbf000bf2fd8bdcb,
0x8e6466d23b0562c0ab060022f53d72b4f0305f0471efd87185bfb05002a6b49cec1000892dc74b03,
0x5f0a0022088b098e7088ddb4c20007d7076130900211c11d2c1b08001ea7b2139404687021c1c00,
0x872553643c864b533a83c140071305bff0a659f388b08502ce6d2378ec2abfc007d482846a8abf04,
0x1c78721ec218565afd7d5c38470b001f028a17888470884307a51c20008bd4fb4f0370c17c11c7,
0xbf2ff54134c170a501b49ecce84a197a44785d857c2bb0030bc2a2d6598472df085ec011e131cb0a,
0xb34e4c1b05001406d232746a05163d74e20891f3390118b996b15f505611c12ff0023662ae9aedc2,
0x65984c11ec84c158b84785c17891f074d31c1400515d3882247cd967d4821e2118e69dc11b43d632,
0x746328e1b48e5f58b59661304739ec84e180562c11e177a2d13c956bfc00c15d18ca386d2397d62d,
0x8ba3cb44178909274dd29808661705b029d3d82a88ab07cb0a0002c09e22ac1f2c1400bff058f642,
0xaec008ca386d0158ba39b44178909274dd2982bec1486b01857dabe0023d909d18ca38739b40562c,
0x430007d9857a5ed862be0018faedd5bfe2f53dcbc130aaf9d15254574e20891f305d85b4ded37e13,
0x732acc2c0088d45745b58cb0a0017f432ff002e975ef7002118be2d7d590002f5bdaf76018b6410c,
0x2220aacea78f5c34007d5847b1f984e18614de7a1f38893611a1c71b0c001d576aff7670a775d3,
0x2503b05008a4a839a42b8b00b01aab94c2122c001c522a49220004737a15a4871258002588984c89,
0x8d5d07523890530c35f361621ac5eb6e8f54ed846fdb82262425a193348b48a1510e4d07a1d87a89,
0x5203a871c6a84007d5847a9ec84e4d378d28a5480ea1c718940014053ddc705495163d732a1af30c,
0x8b775c34c623515dc6d6378ed3a8e5ba542be91ea1935ea611f28882aa7acf3d88b000d634a29,
0xbdf0b629d9bb17ebac8b779cf8eea5725b5a8ddd732bd22c00505ba83e21895f6a8c008cea3055b5,
0x659f53d635ac5d0c3c008edc96d17ec32bda95cc6d6a3c3800751898d5c6871f537213611ecc3000,
0x6ea0f885f3c3800b46db057110017ec31305bed26d70dc3dc98c9d0625c19ecd133619c40008f5f3,
0x889d20aa2cac815c40008e5d0c4706889ba8a1f3c40005014fc39cfc41b473a328dd6fb49d0c3711,
0x8e5657d5d4659847ce22c1dc37119bc40008ca378edceb4b1083dbab464705710003107d5967ce20,
0x4becc7531370c9471a1c935930ea2934c94002e966f1300220889d2c1dc37119bc4800c41c96d23d,
0x11e173cb100031073e3b725b44ea39589f5659847a9ec84c4785f127ce0f6ea33a748309eca3c8fb,
0x253108de3b73dce4c623b49bab4550056be91c94001c96d141a8e39a75f509d96612ca20dec84d34,
0x7b213860de7a136c5400c41cf8eea5725b5a8f14001454c623b49c98ddbab4550056be91f10001cb,
0x8e635741d275238892d2054178bb0f000945fb0cc53158e635905d074a32881cf7270f250007d584,
0xb6c110f21336ea7b4d821cf18001b5c45ba885f6b4f0305f17001d0749d48e224b481505e2ec5800,
0x71a1c350a18a6b20eb18001f27cd96c640052718753165971800313c5ed2ad9c6870d48a43a8e2c6,
0xc3f188f60f726376ead191c15b49d4c4dc6870d40ea29c6000c61c98de3bc6620889d20ab13c5ed2,
0x8d717c6622a95c6870d4286290e844acb170020f8e9bac68008cdb5a95d4c4dc6870d40ea296d400,
0x3fd857aded84e5011a1c08718002d3c0c11c5c005fb1873e3b725b5c6b17749d488241c65b500313,
0x6d2d0b63177d9ed614c2002d2597116d237a28c23080073e3b725b48e6d0c6620889d2c4ed870f17,
0xc45b48ddba30800309c98de3b7382a8b2d205711b19ba05e21b4df630800524c2719ce8723b11a13,
0xa84c20023d726378edba73ad191ed2056d100318309d2c5a208e71930800c4cc2889f3c6621aae39,
0xb4245c6a338e717a742720edd615f2882221ce13a79d211c4685e1cc4c2107dc39f6500fdea96181,
0x6d400725b4b42a38e69d09db520f17b62c4749b500196b25f26d400731b56dcc283ed173e3b725b4,
0x30800c389452cc26d57ec51d4c4dc6870d48a43a8cedba8dba7263b88dcf2500072db58edcf73b10,
0x6d3168ee4673ad2054178bad10017e6d54053eacc31d08e2d2054178b9b50030fc65b5001c974632,
0x22c00251d5c29d388224730c28f5f3659b5b454053db48ca378edf53d5d073acdb4b0625000c6639,
0x6b2b6a54178b9e30564664000501b46b232745d0516b674e2405e2eb141525000ba19022c945febb,
0x595f278dceb769709c17a62d1002328ed90739d0596bb001b48e5f5799e3b769809db50023b73965,
0x934d74dde9862570cf0f001458f54974dc4881f335d85935ebc3800c28c274e208923d7cebb6d239,
0x2d683c50001183d100978728ba0c2123a564bcb5c440084e5110c41856670d21d14b10001f3615eb,
0x8721e1082203a67c5000aac2ab7c928a711867140861c878420880e99f11002569444335e174dc3e,
0xb331b0b29dc74003d89a5c892c6283c7000b2acc0ab1b003164dc952f21dc6000388b594b1600021,
0xb457fbff0e745c28ca386d13a8e5ae78ea274dc4882247cb0f909cec7427a769879817c471c25000,
0x25cf684d8522b1c002409f492c4400b46b0752ccc6c2cb06d100027c72d76149722a13b4400251cb,
0x711c2c3e42921e37cad16b29ba7015b44004e9aeb45e68ba6a0425201b11c72b0c6dd4b440009ea8,
0xa569809ed1001d4625c371a1c93c3c84c33c800005c158bb1f0017fbff0ec7800744c28ca385feff,
0xc84270b29ac8800aa2d717b21001d388224b463d7cd857af1e73320595acadaa905f1f8e1d08d5e3,
0xa6de6249acaba6009f0521ab0b59857ca2271a1c198468668333ad10031fae2a678e39922356b2be,
0x9564d2d4308568311e1933b23002d1c29454c57fbfdd18ca3870b22891d28d58978eb80562c8bab7,
0x1d34c56d5bc928a5d48d58979a2eb8dc68701540438ae28ba1039c8c4c0216c9a8a97815254800,
0x5b56fc589275283624ce865c68703cc58007116d5bc928a5d4625c68721e0e03c84c1e8568b0d324,
0x17fbff1e709d18ca3854a208931fa9b24c5b0f921e6c729a0b2a825e13229852706c9455200131,
0xb44005014f74235686db7d5a5ac87b5480075494b454053dac54b0a309cc74e24adaacc7e3874094,
0x5972400235b6de36ea217cc7b7da9eac9f5b45827af20595acada9505c27a63160030029217569ef,
0x87021c98007d5e68b9a5a60157ce220b297c94008ce3854b24686db731bac5a2189df6c5800751d0,
0x70dcc04582a5e98c3e220b3270022474a35625a178dc373325abadc20d85695eb1ce137ca2294046,
0x5014f6b2b60562c8b9e62c63f9070d0a9f3b36e03d71600326c7eb66b239595e375320625a1b61eb,
0xc9c00892af0b02788a9a7cc158b1857ae4d35c3910e174de8b7a6120de290ff27001458f549c5b27,
0x725a5406aca57281605a5b327001a36a59f42728001d4742327257f62a36b59c4bf327c3f218882c,
0x4c6b8c8a3278dd08e7220014053dacc9e235b56f751a1725ba8df27003278d589685f579a2eb8dcc,
0xa294c6e32a0013188dba542be92de3ae2b7057290017f62a36686fc749d488224b5b1fc842caadf3,
0x168565872b001d2751d0882244ea397cb1f6b9e3c6e9c0466aa61e00b156aadf33bc8385e100b5ba,
0x695f57ca22ab82cc8800cb1f579a2eca05a15961cb400abadc20f2c0031f0462ea602c88aab7cb28,
0x83e2188df37da22732270b29504698c9c00c9f22726328de3bca5cccaa35625e3b8e95405accaf2d,
0x882248e5f278f2bcb931ae2be05eb9c9c00731f3a56e00442ca632e0021091dbacac008d6db78dba,
0x8e152c9d7f62a36685c2bf1d2751d088224b5a397cb21c6c2c09ee09ec9a548007263bc9dd2751d0,
0xcbc008ee950b2fbc9c007ae4d35d377a61895c33c88007414072dd288224ab5c4c3f1600316c8a33,
0xda1ca0c2101656c9c0070a830da13864ce4dd2f35ca48549b9343409a61a1c2fcc000a62fb05e9c,
0xc9db44e9ae6df2f0b027a9a9ea641727c668a66acc149c0b00292159352f0c09b9842fa1c2684c46,
0x11f330033172de3a8b32001405bdb48edcecc4007130f88222c8985c9d4053f0d8edb4c9c0072de3,
0x35ca48549b936610c02fa1c2684e1811a58cd18380a038112c0bc00816068212ccd0003c8ce85e19,
0x91adbcc9c4c9e24b1aaf7d5a5ac9f38882a27c668ee296d13a6b9b70bf00525c2cce83c58004dd2f,
0x26a399edb4cbc00abf277382c889f3b808253f03c9c008eea66d0158b9408e5e6c0f27002338e316,
0x26972cd53735ca436e15936830c21d2f32f001f085c47864d08a683c50b595b3500011cbeb678dc2,
0xc9f22c3f1f88222616a67382caa32f5014fc36376d327001cba742aa7b2f8c9b44ea39595ae799c2,
0x8ddbaca72b542bec9c005fd8a8dafcc5b2751531cc9c28e5b49ecce84a197a44785d857c316001c4,
0x1acadb329ec4026a196083e852177a4804dc80001c17099bcc8008cedb6eb2f001454c623cc5c9,
0xab1d001e630e98cdc007cdf688a27b732fcd6396d2378edbac182a5329e6e080a2b36001e3c9735,
0x12ee55a0c01697b68d09cd80074b368f64a726378ede373a956b13a521b7a2b37b70f6c75f288a9e,
0x6eb329aa7b6b9696e27fcdb393458c7b1e8860d100213865ec3358cce40011c4394738002e3406e4,
0x8643e001ac74295695e37d54fc7400c754053db48ca378edd0c35ce7ce4c4c2108f72b799f58b9e0,
0x8ca378edba73a4bc753a501486ddd2a29a57c87f88a170aa9e0fa7b06dc20659b959c31fc000f840,
0x1b76e169cec0050239749a57d5f288adcaf9ed84c4711a17871ef08556940687119bce8008f5c9,
0x1041d8a61c0e8c100168169b0305a94a9d87f8608346000222a782acf400af9ed84d3711e151c73c,
0x8b2600fc600002a1822c1800070dc466cc10003935a1d632e32f901b9253b94c199dae12c6018000,
0x184008b02b856171c4244de607a6120fdb0000c193443856171c4244dd757a6121c0ad0d460a6815,
0x11c438664d0d5c40201e8761e66c160866994c4905800856171c5375d5e9848700d4cd6306b18653,
0x616211fdebce9b46b2328de3ba55d06e9ce6972fcee8acf2dc3d6a9cca7b9ff3d181306c015aac61,
0x3d64dceea910e15a2b321c67b4dc3684de90ce57124007119bb8d01b904cb956c5b8c00d400890d1,
0xc35ce4c035126108f72b929baccb1d7d5e079a2ecee7b9fe6a0db396bb360d4007cd85885a57adba,
0xcbdc98ca378ede3c7dba73a95cedac0468a52298cdc2c5caab20c600014053db46b2328de3ba55d0,
0x1ac17c19e3a60270b23b1fc00185b42028a1ac008e5e3a5e9c7382c596987263204461002108f64a,
0x8e5b46b0f58ca3b1273d1240052db71fd858872f6eb1f5caabcf061a29b41fc007cdf6889721ee9e,
0xd8006d1ac8ca3b64295cf73278e7bc18360f89a852171ac80609e9a01374bc6a089b896836001f5,
0x5800725b459449000c1180368ce37c7db418622aadf30d8001fc49695f37da220da39cd6dbac87b,
0x8931f8cf1aa8dba7ce210d40054b16c9dcc058350d9d474a20126328de3baedd0caa39cade37cb2e,
0xd86183c601a8006eb2fa581518400886277d8600031f05e33cbe98c6aa3884277cc7ba783600220,
0x7d5e68b9a5ca01516a9c5b0581ac00c99e3ad1acb632d696aa7c86b001b450239589cb78e970d5d2,
0x7d9347c21485de911e1960b342918060d3dbe4d5872f871ef6bd47f002356272fb8d011ad4053dac,
0x4a8b0ee291fd85aa6de1e6068233484a194b13e11e17808f06186b0018060d0865c791d9601e400,
0x731a5ca2b4168585b0c1001d274140200001806b751d290530af54053de0731ac742387d5e69aab4,
0x8fc80626e3404c178ccd695f2aa9cc1869718400cb1e68b815a71accb4cd0014053ebc6b1f579a2e,
0xa5dac0462e732b93fe227cb2816856584cd001a57d54f78df2a5eaa7306b002241af1a83e458ea33,
0x7ce2088ace3eedbc945a1616c34400a8eda8ccc130400c6a458cf1f1accdaf0c1732da3340078e9c,
0xda211af2fc7c36001f6345e30d9ccad2b96b011b603600297c7c36b6c360014f7d5e68bb28305cc,
0xafa139aac111c3c37a17871e004187b8dc34065206406122885d955464b74b46b00235626e3404cd,
0x4a92d804ec466d9925aa7c4cd0031f0d638589d00d400ad2a3b12336b0118b93a522ddae5ae09ded,
0xae5e0040ee874ec11cde85d87b8ccd4046b00219997343b000b8dc394819018489f6885543a870b7,
0x4a8b0ec3d8a619cd06b001d278e207c835a72976b1cc4e948b76a3b106b8cdae09c790462e9aac1,
0x731e0916b4b126a1fe290483ba2ccd001851ad4053ebd4c1ac742387d5e6731e0aa6dead2c49a879,
0x880007b380881e0021585e043309859d583c1b672a1b46400b8d01404005014faf5306b1d08e1e6,
0x871c7a30a5997100d40061cde22613866653b18060c226099871e1c364d59f53d2f12d0010865519,
0x6b1cc4e962522a3b12336b8118ba6aae4107d8833fec1b30ee8741e85c3e4b5c32fa52064069f43a,
0x7422050239b51f209edd1ac00bfb084d061001cf8edc91a8610d9d49046b335d278e200d5f2a7297,
0x3c84e190cd527adc493d90001504d0d97a4ce93a832d552002afc84cd0006b8cab109c6b00080,
0x8e14053d300ea296b0383568ba114c4bc39c8de984a16861c40c9529802505641a71e6780089a86b,
0x641f17adc493c6b002c4ab5d072d407c4007099064000748808c9406d080000cd1adc26422474880,
0x5023978dcb7d5f288aa2b704684c800ce0d001b46b2a07c4007adc493c80001d41ac808903c84c33,
0xbf331ac00bf9c78703500094058355fd8a8d9c78721ebf0616146b685a5835f1642afb708205800,
0x6dc9f19a29cc20d001504d09f19b33a0c94001f3712220b23b6d13a6b9b70d6a6056c727c668a683,
0x5540ac1e3c7224ae1d3834006958a8d9f670aa8251f371035882221ac2c8eea66d0158e13ab6dae,
0x6b9b778e1b7571e834006958a8d9f627e29aa2b97cdc40d620889490bf0086c00835d5746328e1b4,
0x78e1b62a36bf2a8ae5c4c0a4d7ad8527df30d629882225242fc002f001d5c7a1b0020d7c5624e940,
0x8ec37a1db46dd3a924007ce208886b0b23b3b5b45213a500c339db7396871ac007c5624e9406b9b7,
0xae49478d85501e9849b433a7b968007106b615ebc8a24934d70e5377a61285216862570fe2909825,
0x89252c3cedc7006c6f110bc0062a3670afcaa25a7106b9258571e1cbf590532c7356290e86b00134,
0x1b000616ab0b32125c8a84c6b0020d0bc6b755d1bfe328e1b40553a502a66b9e39aab8041c474e20,
0x83400711d388224c3f1c1aeb06b29a0aa40c47181ac003b46b2706caa02ca6acc6b06b000971b251,
0x70815a986b4c6b878d6d24a29836abb782a9f4b507e1c87a55108380780aa12670206b00066cce83,
0x87952354bc3227224d307826a6b96a9d4de80e6f4f9ca5a8005bc5ca9a9a0b249001d5746ff8ca38,
0xb1c3a8a4d592400ae5504d1e37a61285216861403383f8a5ec6b27ba0f3409d8060c748124971e1c,
0x614947ce220d42ca9ad61706b0016a711eb934d7925377a61895c25a9ad61716a001c7bf61c6414c,
0x588d58a43a8e2c73925a00145525c435e4d7ad857ce220b2a6b585c5a8001ad8a8d9a170afcaa16a,
0x17f0bc6b86d8a8d9a1bf2a85a9c78721e1858596ab978d406b2a0aa4270bc00711eb934d7c093d,
0xb128b0483d002b94d1e37a61285140b7abc0fe296b334aa4799680071e1c878d98a67d354bc4f46b,
0x81a290fe582758665e0245138a10002989d2815127400320c59ae7f0012c4fa023c1869c8003903d,
0xa11ac4e940b75ae78c2798e98aa8798227281a038a5860fc9d9625a002a9ad02778e9db787982272,
0x6b0e4a413da681b6e338a08089a81001a5398c009689f1fe29968006165a7b70184e1811cdf85d3d,
0x6cd56e09bce254a08301ba16022625820280c76729549e4f210c00ae53478cf285d40af029080a4,
0x61da7349279506e5825e6d86e0002206c2029290988006b0e4892b4a682210c29080a4876904f414,
0x6ba6a040062f53d598d51ba53958ed3ba1d2e6cc0792d10c009886eb306e000cc292152f400870bd,
0x84a589c89d1058697e031b8003ec9f88a299f6632948384e19a773460183be2f9420cb674434e940,
0x6b9e309e98aa879820ec11cdd37c4085d66379871ba1d39cee890cc000be2e45295a6706819a0c3f,
0xb7abc1e6084b6290e8d258000cd20684a199ca1711d2d000db116174f43f84a19a10d20013a502dd,
0x374df1021797c3b875663786e2fd8ca1c841000096a4583c43615606b140331e3ae443002b4aa5e3,
0x60ef8be4bd598bf1bacc3b4e68928739c400002298820876533b86e00185b76aa1e6083b12d8a447,
0x18060d95420430006bbd6f610db44e9406b9b778e6aae697040403ec9f295f684e199f4ec01980,
0x6c1994c3d000ec11e171ba2997c3a0fe129609d61a0280d2c21000cd2068492c80986298f35346e,
0x2113a6b8cc000fb888846b93a6b2b4a69e34b6290e8458721771cf20f83f8653454c3d7da45a30e0,
0x78d40b79ac212a96b92d8a43a1161585c3f84a1996272a109d4f58632a039d66b7b03d0029caa9ac,
0x58456ca1a36a6e54243d0018210cc10020821084001b46b189ad10178cc1100001018210e080f4cc,
0x78c7b8ce970544000141a8e330543d694fb888404e940b61ae78e9c210c11ac9f66e7db8d0113ae4,
0x344000c4c59ae617b1ae9ccd1001890d901331e3346bcc683600297a60158cc83b1c7b3300050162,
0x450e6000a62810f5cce60020280d2c3800060183be2f9421eb3465495cd734e29809e91161556204,
0x7cc35bfa22532c7bd4f9bd8d1820e68a4d3cd2583b800116170fdf084a19960e635d86809384b158,
0x65e024513854c000841d9400a022673cc00101b40d8ee78e97330158e0e43b800af2bdc687b3b5f6,
0xc69ba7ad624edac392246e2a9b1c274b629c05ed87213862989f04585e720fe580e61d3ce2227586,
0x4b6294ec3a1161c85dc70fe12866f596272580a62815144890675530018665e0245138580008ce38,
0xa6027b76a96b0ee001406d1acaf2a96e87c1d96365400821530569778d406d1acaf2bdaa5ba3b624,
0x3c1ed241389624d758468881c0226d984e069c00b76a96b153000ee61621695536018342197655e3,
0x4b629a769811617c69ba78c3f84a197ad624ee726d1b8582bd9f0a0298ed8920054512655635cd8b,
0x114440ee178721d0fe191ba7c3cdec968e0618a02994d5457344a750025f9cdae96800885a554c27,
0xa5ccc0563839036001e3af2bdc687b3b4607adf67ce224eec76e0f99d67500334864471ba179e400,
0x8227933000a60270b299101ac0f400755cf8ec3d730ee608c1821a7101b40da798a44585c3f84a75,
0xa542c6b228589ba3b8007d9f38822274cee5004078c2ca6040001acad8158ce381eedbb1ce43b800,
0x365163d7304054cee78d406b2b60563369c5c696c574c36002e00aa3baf5b469c00a60278de3b,
0xcae0f0569a3d94c6e28a0ae1585c3e3be7ba1937708cc1c6f5bd98060ef9be275001a5aaee017040,
0xcae0f9d5ac4e9406b9e3ca48473183a6083531b83e28a9842b8560409a1838016001f67cd50a1000,
0xbeb8adc150d800775cc8be987982f000168462f7d5e68ba310bc36309c98de3b73c2a888401ee84,
0x9cdae9cc00a669809e75001408e5fc21000309c98de3b1ec2a88a84cae0f6f93a502396fde353083,
0x9d6bba15ee4fa03802619cc0875f22bdaf9be1ee001b672a0b9bdee7b8000684e9556c132bb00261,
0x8b8158ce381ec2a8eec76d0e4af589b8d011421c1184484e198a5eccd0381098060cc12921585e04,
0xaa417b8000d9455263d731f67ce20889d3211acad9ee845dd766bc8d42a172410d8007e9fc53de6,
0x1d74867a484001103f962030005c626e34045075d21872bb112290e042a167a48120002358fc5c,
0x6292f7124d0c21d7b9fa7f14f79a2eaa0158e027a65204c1e09a9ae80e2926d2162587741249e9ee,
0x4dd2f35e03936290c21d26d20485306b9e09a89b001498f61b7c6b6a80a435e1585df67cf0088222,
0xaa1d30b23b62860a99b409dc470b1f8e2993918926c47290458653733a8307c208789b0021585df0,
0x442368f6ff74e20891c47089c1b14c4bc9f8349b001ac7b9dc6fa118be107e9fc7f5e68b9f388222,
0x251f63da3648222745f2ac2cc170360018a4310c00236909d1bfe380aa40c44664800026d3a50084,
0x1fe294d04585df0484005fd8a8d9c70d61c879f64d30826c000d97f26d4588dbe5023978eb8431c2,
0xa3258bd41b0649d9598602a029d13877dd66766f0013a6fd3d3f6173c93420ec14691b521ee001f6,
0xbd98060ef8be4bd08a624f41ece0296e008a0822000c18212d8a4450e83b85e1c8743e0fe12865c7,
0x8a61e9f4cc71cc198e906241bb8d01ce04c1396c08800469307826a9bc6b27ca58a613866f59f4cc,
0xa5e9605429002a3506333ee224860f915bd8fdee6b2b478d4faf1e68b815a68224d0f285c453f41e,
0x84e290cccc34e54601837aef8be662001e3776117b8009d69705c15b1cbd0020fc6a336f6bc8fde3,
0xfe12864de9dde896a6360e0839a620020438263000cc34d8060ef8be5eb7e6549ccc53140011c45,
0x608c17e4cc8a65a1161585c3f84a1998d86280a65457353512968000d6febd6f698a1585e7a31629,
0x7d8847ce226b1b43ed4cad4f92f5ee53ebd779133fa1196835bfa62bd6c7bd8d131629820e608800,
0x7663daf1d5c68bd000847ce9e0da117754fb38f50d8007f1fab3836000367549b73e3b7242273029,
0x31400730362f4298f610726376e9be4e9406fde30bd4c20cbd001d573e3b0a5c90a40084639771dd,
0x4e9bf4f4d1ae5e6b0427b2a9e7c8d100083b051b469483440051610c29c98ddbecad408e41578eb8,
0x16a7d68d9f0ea1c424775b95e19c75a68d10016c5a0ac3e4004f68f36c4b9f568138e6001e3a71ac,
0x755cf0a63b83dc96f645c6a338fc153454053dac7d5e6ad231b39de74130625e0b8d019a9ae3e44e,
0x799d2b1836001d526c9b000bd345f64d150895f0852176ea377a447865c9608d08a5451fcbd000c5,
0x8f610746386f8155023978eb8775d3882317c822001f60da25515be5023978dfaae2b98c41505e24,
0xae2b9a8817891e68bdd275dcb6243600084711ebc8a24935d335e21525be0d80008a2c2f49b0da36,
0x775d3882248bdf2c7de6aaf1c0b2b0aa1280d800ae015adc9221a602f400bf036516236f9408e5e3,
0x9d4faa1e642400210806b1bea82a909eaf0f03384cd1000368da428f610746328e1be5023978cbd,
0x426118e5d7779f161d2448d3642400425ac501e3ae6a279a2f75dcb779875212442400ad2a0aa5e3,
0x755c787236886fc34534541e9848d98a4d5425906fa245023978eb9a89e68bdd772dd2624360013d,
0x618d100134ae5e984a1479a2fb05de09eccac6ca046240fe2974a7dc518906a5670cd10017f43036,
0x4e9406b9bf78d3daaab47c8d17f5ed84e188bec111cdf8561777827304cab32ca332299ae0398c9d,
0x4d1e97ee12852164c1de8c43f8a67dcd01a601831e4c1889088106b07d97bd64e1d99d5288822000,
0x8c008a67d330798881f8721e108383542003217a366706808954d1000d16b2b4aa5e353ebc7d5fd,
0x424008822207e810767a3798714a6704a8708cf37b27398d8361a08280a69c9512418b674764514a,
0x145136018380a04421389d19d75928002089c960298a05449062d9d1d9145291300079276089c960,
0x340450ee1c84a19856178753d961bf6e1098822208dde74130625e0b8d019a8f9169a367c7519d47,
0x392530426a04808a346700189b8d011316c169a367c7519d4319c00741c1625680006bbd4d10e8db,
0xe8450ee1c85e1d71c3e0fe12866f5a325806c199580a19c9d619979c20277d384a0008822244c67,
0x4220281158138008c6ce779d04c189781019a9ae3e45a68d9f1d4775794345d43001283060833229,
0x6e10908c23001d05a189b8d0175cf9bd44e9f43a1161585c3e0fe128668c960db399098811360183,
0x330c11acd108c000e83b1161c8761585dc70f83f84a19bd65808d3d36cc1a326f06c1919e5608c00,
0x2765f61a6319c0079ab94691b5204e001acad2a978d4f7d5e68b9434a134469307826a6b84e08e29,
0x77827522ccb28678a67d3301f8721e304420792499d87148230004536e1585cc10fe0384a198206e,
0x78d50adebe31423001d573e3b885c96f541a8e338fc889142908d3a501ae6fde34f6aa7c84e8bec1,
0x724c28de3b885ba6f9408e4847b9dd0be478bc2c79a2eaac150bc0008d454c6236f9c98dd408e5ba,
0x741da8e221055baad46700295a6c276d0158ce9805e2474e216e93bb1dbf6e33c52de646e9213800,
0x6e0e46246e822798a67c116170fe190f21c024509a930780880018060d0865d951b800845d9af235,
0x53c67799fd8b8158ce38315d3885bd6e93bacdb82228a0ac718542f00224b14e431400885ba4eec7,
0x7f1fdaf5de8c46e822798a44585c3f84a199c960298a0545734484e0002f5263d211acaa6b6139ee,
0xb86e2058226143608dcc0bdd573c298ee21211c96d1acaa427a75ba4edbf52cf513a11905de05800,
0x1ec31a13379872e4be940290014faf6bc7d71a695e41729c08c008446a8d64175022002f2bd08b,
0x4ee3acbdd06bc5c8bde67d4e489275a626ab1de04d8e78741e85429689eb1ce13379872e4be94029,
0x8bd4f1a9e3b069b09dacb76c97c822001cc0a540589e36e9b2a5829001ac6d02378e9ca6caf05638,
0x71a1c0a6218a1d38904684f200cdeb9642f001ba6ca960a400755cf8ee216f0220a541a8db28b9e6,
0x1404e0022f52dae0bdaca729b05638742c605e759a9f2781e155b207a9eb6883600162595d4626ea,
0x19c0013c505edf740da367c811e9d853915829476cc67001a2635ecc1e1386095874b911a1c7a136,
0x39189acae3406ea139eb19e1c8783c112138a41e854330d0267b5ec0e04293e57a1dc37a6734bc6d,
0xa602f00036799f58ba983baddb35aca7275056338e067885a56e85c4edaf9a9e0785560d80074e24,
0xb74ee0bc008ee95739ac59467001e66d63ba60ee0b2cd0d800bb0368ee956b1620bc298be287982c,
0x53dac79a2ea7295a60ee056386d2cd3142c74c2308c000bc368bc67125b473a971a9d3882247c817,
0x1ae6bd690bc00731e4a542300022525458f5cc79023846396b29ca6c158e24674022001f80bd40,
0xbb16994eeb2e006a44060003e9ec1b066531b4004c5505b43691e4b78e9ca6c1519c00785e79a836,
0x8e9591e4b78d4053f0dc75e67d62e8c66a694150a9a7040e4a686d85c1e0ae1ea2a80cedb806dc2,
0x78e9ca6c156ca380bc67744220014f5b5e68b9b204000089c930a328de3b885cf6f1ba6b42f19dcc,
0x408236b1ad589776ca2e2a9e679d7d08c00a729b2bc2f5417a2c8369a9e02a57608c00516236b410,
0xae15090b2001505e9e78b85a22c00a729b0548800238919d01b800089d58858a8d810ba5e3b8d01,
0x2c9b28b94b79c82b008b00059742208928b07a150f2130d0be002328ddd08d5a96de8a22db28b260,
0x5e5b28b84c980550c64f2c9d017a24a2c308543911e5122c006a6da160b2000be8d5a56a5b472c8b
]

private def ch_1_1 : List Nat := [
0x9071f1782aa6ad709cd1003315be35750be001d58858a8d9c7ba61c87ae34043a8a5020e08b53d6d,
0x8b9e7345b4b95cb8ca378eeadb01d0739a56a57b20858303035f53f38cc0002358fdd4740598ca24,
0x8c0019dd18c9b40d9b28b22e345e719c000bd500d8360018aba6e3406e4408c06c82f19c670022c,
0x2118e46e6b08879236921d56d2328f5d119c0008e118e5ac1b88822d4588d312f86790a48931ce,
0x301034719f68d6c1e8de001a85e9aa1e8c0001ec229a2228008721e0e83c8a61307a150e034a2c8b,
0x1702f4c26a780c5001e478e365014f755d3891e67d62e90a3d841d18c9b26d240b7c2ab80ed62501,
0x6cae9acedbb8d017405c40a2f7d6e03002a8edb438c005014f6b1e67d62ea70888e0c574e21695b2,
0x8761f07a17456070fa8e3d132538a946800b8ee43e4001e8775393f3d0ee0017a5d8a9398008858a,
0x7b0336898c7ae57950d44acbfa28289866363983bd6f30a000399036edf768cee8d2e53e6e962095,
0x958280f21c9600b0fe2923b34a141c984ec98e187b03368a547ac0b0018e60ef5bccec00213994ec,
0x1b48ee9572e2f8c4e40aa28b82cd6c82f4ee6a781e146901ba58835c958741e856170fa7b06c19,
0x10a13865ec0cf349ce573b2630a0000bdbb9aa1f781e1454515594e4fe671421c3d03cb366510828,
0x1380039189b8d01301037dd0267da36207a35c958741e856170a2280aa0313a29b59eb1421cc803c,
0x855ec0cf34109a29ce57202633b00b001d0c82b2b582a30000b7c288bf20b82d60a828001eb7a9a2,
0x3980b000e374dd188224525f205c0b138286ca283022f8c4e40a989b58508721e0f04484e198a41e,
0xa0006b29ca6c888ce3802e36755d18f40b0000b754af8858ab6c2fba5d0b8d018bd0279a6a781e1,
0x622e9708b8a2080000d72561da2c1e85e038a43823a545303384cdf200008d9d58f6106b5d18e088,
0xc82d7b582c2bc00a5a970a8a8002df589d18e08b221ad8a01f2026a79de65c880000a87813755880,
0x70e30022f569cb79e98300008ba9b044af0031f16e2c8b9e779a2f2bee0c81ce72e9716c002a1cb,
0xb95aa3b8c0000e34bc8a37e1338c00ba5c4b8d0194902121763b00035c9536e1d8a64d0788e99e7e,
0x2e29ca200f014ec97188228df84c0f0021c878448a41e10a67108006dcc06d4e3622e9b8d013e502,
0x16e338e1d1526dd594af6c8b08a269781e103e31acb2403c000aa3b09cc0c822f3b5891085007c21,
0x6b69c222db171485ec4f878529a5e0784e603c008ba9b79de66b57d5dcaa1080074e20891f213880,
0xba5c787ae340502109b2589ada7088b6c5c520529a5e0784e602c0003e2162ae9b8d01408426c962,
0x83dd502c000180b6f2217550484223791f8212466b0880180008c67378c502d3a6b82803dd58858a,
0x1d5c29492f8d1746326d023001bc03df87d80b8940b0021083dd503c00846397706e6b0887923d,
0x3edc788a1e0785b002378fdb420000524be16dc96ea3716c00628d1709b48de3b0ac2a88a800785b,
0x921f60d9f085db28b22e3f42308c0016e0f92e366e85b001f6895504d1ba6ca2c8b9f085d8a3f45b,
0x889e607a1d8bd4bc0dae0626916c0003e257d836002118e46e6b0882005b7570a88d454c5d18c9b4,
0x75436041e316e3673e3b72541915b28b8af891e68bc6a74b2c040007d9504d1b28b22e785f085cfb,
0x531b83e28a0ae1799cef2b93708c00741cec4eac407281605a5b023000298ea476b4880880008c22,
0xa40083e367302278d4053dac799f58b9b28ea470bdc98ca378ec159a9cfc35e04c0238c42aa68f6,
0xc7d7da5c5d0b2980f4007302979a2f53f0374817a71ac04632b61c90a4008ba980b23b724270f69e,
0x1200095a550845b001d2685a972c3d8e0af16e9ca54179d43d0001115a6a585e0784a95d85b00325,
0x181b208c00686b26d23b0a884001e605e2f53f031a8004e9406ba6a79a2fc0c3d0f400781e112176,
0xa40008df6791f3882220a58aba5c4b8d014085b1203d6b088a6e9c8ce381aa6a6b94b7d484392c7,
0x78d4053db4799f58b9b20be409a9e04c0ed6250171a310a5034719f68d6c1e823001a85e87a169a3,
0xb880602c1008e118e48019c6e6b0887900f92dba0180008dd574e20891f303e3d309d18ca380a08b,
0xc28c274e248f41702e9bad9e4040006b0118e23c910e902c000040200c048260c83afa05ae6b86e7,
0x23c910e90a400bcaf45fd0caf9c254094249859808608c0074de488224bcaf45fd0cc3dc405800,
0x746328e1b40a43d000164c54588dd18ca3808de76b4296d2353a56f904598901717ad70b027a682f,
0x3293d709520f400686dc208b1696b826c3d001d50403d0be9b6b00b891d3515d18e0290bc008f648,
0x868617faddb2656190480017fadefc4d2af0f45cae1c726e1c87985aa8d98a41e855e984a60354c8,
0x5155fb8d0171e1c879025dcaa6ad7d154480a4e9159a90f4008ce386e4568d63e6a22624c277219e,
0x3845894da0690b59f5b9906d50b2221dc5a001a1b71a5208480029b6b00b8f0600f6e779dadba6af,
0x1685a001b46e6371a8003a4595bc67001c78721e0e85a7c0fb85e220785a000483a4595c5305e455,
0x1e1792c85a00065199a51b8008d5a81685e5c6d75f4591362017481151a4ce2177c05a00224abc67,
0x174811533885da43c8540005a6e46a8de3c3a46e9f4450ea17870f271c50695451a2226b69a09ec0,
0xa8fa90454001f085c45ce2220a8fb8eed6514273f9c2836c8a0d9e2345e0005e5c6d75f45913620,
0xb9de7ba55089534b8d014085a8ce386e6356a054892af165715e6d51544c162562d45e6907788ade,
0x3345a1785a0009b27d4570a0d2000084a1834229980cc60d801bc749b9517345e002d5ab45916800,
0x695b91aa339f63c0c4b53ea4e71eabc7cb1b703d0005a8ce7d0c4b5939c707c67892ab05c5a001b9,
0x15000615a57acfa88a4dc09c2926abc3cb1b70540003d152f25fefc54134201857a61234260169a1,
0x9660a98318cc5c6e6d6094007cc9b1989f88a7d0a9b9a9ad61705a001a16e46aa923c1506627e7d,
0x34e29116170fe12865e94ddc78703a0f2c716800169857ae4dc08d770a494df227a612862af95cd0,
0x721fe8683d000e90a5a9158810017fbf054096a4531b9169857cc9b8882aa9a4117054001eb934d7,
0x8d98a0f5c4152e779de4ba69bb8d016b00b40a3c181ad5dcaa6ad7d15656206338e1b915a3e6a226,
0x11c5500054885ba8ce37a5a9d3a5c909de48f2a96b0540007b7ce338de22a74e90b0fb9044915000,
0x9f039874f3158008f1ac1aa9b905e473d85ad5c98dc2a6c040aae8a05e246e059531307b6133c617,
0x81202420df56043002089e62980d1320400aad370a8468ee1c37dc93053bad6089e6296e00b89203,
0x112222740a00081676222424d0700899c1402a1d02800619608092c210003e88154c810018360043,
0x10e089e62902aab158a80280073e3ba5dc94eeb56e00b8927c210a62814d546004480a711c78724d,
0x8ce38029e7792c72bc0a002f2615eb0294cb1db802eb57263ba29cf6c00a002be7b6138604785617,
0x158e98cec70aa3b02dc9ad40a0023c6b06aad6bd726370a8560029b2a1ac1723c15400884553a45c,
0xa03c546ea333a64c8f1cf1aa410280091e3a3a5c98ee4c73c5400054029f37da208885579059,
0x7582304217ac7182279942871c81299e5f2b4e04f1862e0a62814d54600445991580005c0bad855,
0x6e05666c4d16c1a9f68127c44870b8305c64f2089e4da8ac56001c419a7da049f0fc440ee128661c,
0x85c433c6089e6294b83a871b771e7c66cb81640020df3882223ecfa526c83f61585cf24bc55182dc,
0x2e2037193c368c38ae870dc4d0001a07e178782020400616ddaa4fa2080bb36dcaf9ed84e1811e15,
0x865c7524d7608c11c6089e68704a5f38186298a0535515cd12028001345b2067da04450ec3a85e1c,
0x792f209c5920df315a208893bad4fa02ec8182dc6e04d66dc416c819f4450ec3a856178703f80e12,
0x151ba8cce99323c73c6a9044d001f6541ba8ddc951521134007300a92a356e46a8ce37a5a9d8f1c9,
0x164590023c9046a228004c545af9c98dd506e8560024a151ba8cce99323c73c6a90454000361364a,
0x8729d1402720a9ab700b28000bcaf4136211505673e3b726a38cc8a3a6356946a3ea2257c78a7427,
0x4d1ba8ce377254573c8a3a635c4c6a57ca0694fb7c22285c4507a1e9f4ba280003e86588a7d1e03a,
0x8729d3c4824b9b72e2810f40003c540bc00b85b18b22eb882f0f40a166e72800f1500a001e754225,
0x7d20b8121511d009e04d0004d88596159cf8ec8a724fa88aa38cce98d7131a86557e7d1e0450ea17,
0x4b9b72e281134006e5ba8d57e4ec9327a1c8a5c7332f560d803050834d97675a61f12758db672a5e,
0x8d7136e63371a1c0e8a28a4c13304d00221659853ea2213633a74e98d713208659f4450ea17870f1,
0x8b58475235c4db91aa338ddc68729d0a5c911a1309ed01cac8c5c54001cf8edc9135f3888fa8b5d4,
0x70af56752749546a4df413400b353b58cf76e0765ce8acf0a000237a75c909ecd164007d9f3888fa,
0xa4df4150001345488596614fa888596e5ba8d57e3a63827a29331836010865da61f0a07263e2367b,
0x2216598527a29331836010865da61529d1642c150006e82a1f222281c98c88d9edc2bd59d49542,
0x7a173c5304cced0f4008cc59c7cfab484d0002f0f5cc1363c2286a73e355f8547ce220b02aa743d,
0x4de367a44d0003d7570a30a3d731d388224525f36584d6e635bb17e27a29330c1c3b0f2561dbac64,
0x8731f11a13abedc1c872001f3a11342005400196614653ea7d1143a85e1c0fe1271eab056a436c92,
0x21b7448d0003d63d7f431b91aa33ba63c0a4e91349b1ca1b7443d00236bf054888fa8b58471b04,
0x642af120b0002aba987d2b40026f04a9a2d1f6227ce844d1457c2177084707a19878ce340baa0ca9,
0x84dedb4edc044b10018f5fd0c6e46a8cee98f029054e923636bf0a9659852b5c78703a8a4d55306b,
0x31a87934371e0006dcb8a04b8002299f4ba8721ec04bb64d3c350be002d3b70112c8001a0fe87046,
0x64e2b950d31e0001e064a74822c9ed84c47854be0ec3a871c62ea30046242e13c574da6e1818ac70,
0x3a478002333a635c4c6a0a6d02c6221e15f731eba742720acb2c9ed2f83a871c62e8b84f15d36a7f,
0x8dc59a74153a5c909f13adab12c4c0001b96ea35acce92f800755cf8ec2f8848a724786e5ba8d6b3,
0x46d38c2be7b6138626b118978704398d937198643ae9299a6bd66d76d9c25c000be21159cc2fa33,
0x524976e6353a5d43b6388c01105eb625c008ce371669d054e93f827ada35b2c6a218eb8742907a15,
0xb486a056338e235740a6890c0886b36e8780030a74cc0000e405e30298003030a309cc74e208923d,
0x1a09300036158c5002e9bacc30023c2286a73e35b48158ce38740a6182c76e897001966147825e3c,
0x7c21485dc97a4478647f8a5823402f001cc7ce22a78936e637a7427318008d6ec5f9d430c938722d,
0x3042f0000ab9af2ba2f40f62c2c0780bdd5c28c2302208f5f3028000bdf625cc60d9504d0c56ea37,
0x9f13aa6b12c43d001d5c28c2302205263d7cf19659f54cdef852177a04707a198758133e2925734,
0x6eaec5f8c31e222aadf24cdef85c4784dedb4c17b1edc3a43d000a11a21c1e0008ce37a74593a5c9,
0x3d8f5c98ddb9caeec5f8e930c7888aab7c815c7e2c4cedcab8f185c7384c470f400159cc0f5b9,
0xa29ed6e14c25c008f5c98de3b6e5bacac158b02a889f25bd33731ef85ebf11c2d84e8a1cdb853095,
0x65da66747c25c2a8edc95256558c76aa6b1494b27b4df84c9700222281f272533afdef85c470b613,
0x8dc158b049bb17e30c9e1967d0f4006e5babb17e30eeabd4978b2b3054970009e8a4cc60d8030508,
0x8ce37a7415c7e2c1242cbb17eaf4c3c5703cb22d244659f49700196616217d43db4895159cc25e33,
0x1f6315cc7ce2225db95fb15b4c171832c6eac7054918b2299802a8eccc215c930584526d125c00,
0x78a384e1d8783471a309b01806000b489703e3d726376e72b5f815c7f15cb091980856119125497,
0x84e19cd0d40cd83600c14baf87a21485af995c984c53731c34001f51e222cb1f24cdef852177a047,
0x60d804baf87a2f995deb280008f5c98ddb9caeec5f8e930eeabd6f60622d611c6c321ccb03a0f229,
0xb429e2c8fa8b584b23120d000bb17e30eea1e2f58b584bd9d471b0c872dc3603c8a6138673435033,
0x2c9f58b58471a1c879ec84c61371930f4000f4970d1f6315f3889cc281b91aa338de9d3a5c909ed8,
0x8b478062223a6337cea30f400751c6c321c87b2c184d88a43c864c1cd061001b91aa33b40e9c4ed8,
0x731cb57c610017e0622d611c6c321ccb0d88a43c84e7d350334b9e82d24e060007d83dbb17e30c61,
0x60d80be6f810400822064b2026199243c41001c37aa4d93c3910431a1e681c663639866490f0e400,
0x2922285617bd861a74832c92f7b213860f28b03c89015032970e55f2704131e4d0700899c0800041,
0x21f52c8833fe22a75f27315f020008b58471a1c8783a8a67d0e0bb4f1666dcd42f27e64ef5288d5,
0x1acd57a83832d5da364f2d80c0013357def85dcc11e13a7473030000f71a8ea458cce9c4c181aad0,
0x809087b5e97315bafc74020006e46a8ced03a713b60b2031f2888781a0b1871936063a0e8dd8a613,
0x10c0c00008659857d40cbb17e30c78889f24cdef8521711c1e84e19878cf8a4bacd27d60d80c6aa3,
0x27a29330c134e4d70e3005edc7b6be84e1811e1510c0c00015c7e2cb709e8a5edafa13860cc11e15,
0x74a3005c18054918b229980cc0c4c1950d503000acec727a297b6be84e18330478544306000032b3,
0x4b9816dce51c28707000bb17ea94c3032330562c278659f40c0031aa8dba7adcc4eebd7ca200308f,
0xf4003aa1d070c3bb6efbc03928e1585c707bd2e6dce5a1c3c00193bc439000bb1a61585e7d7bc91,
0x41c68001edafa138604711a1585e1c10def0852e6dc3d605ea1c2502e4b6a083d000da35a2996334,
0x9424d1cccba765773084b2672280763dcf062d35240690014a59d14280009e52da78970018360194,
0x8752ea78306dc279369d2d8bfa080c001936046b7aaf51a20825e290ec3a36e1d8713d2e46985c21,
0xc00065985885f5031b91aa3351148b41f2882220f313b60b20f63a1a4a3368d6856179f5ef2ec65,
0x814a4823348a4274e12c4f69d451cc56150340300021585def4b95a6ddf0914b23a83c39591a1c70,
0x289eb95030002330562c278659f43c001b91aa3351148b41f2882223fc3011ca33f21964d811a29e,
0x7d430bb17ea94c30f31aa8df6731f388222b4ebd05f2c1808f6eac7054918b229980cc0c48530591,
0xc5ed8915d28807fc643d0017ea97150f2330571fcb085246600f000c6aa37d9ccb4ebd05f030f000,
0x82069c5decc2613861c311e1530cc9bb66bbc0e06199243c08002d8915d2882c4c64690031536a29,
0x85cea8741e03000ba02f0d1cf8edc90200c0c22d6103c6e46a18544522d0a742720ecc0f5930e468,
0x27e1c71e8c06407958300018c216600e89f8719a71c300018227c6b9f6602ec856602f00134b70f2,
0x67558550e80e4000ec3a1149f8761c85cb971c3ea301901e560d0003aa1d07a170f8302ecb99f43a,
0x890300e59b71c668727d0e83c000348a67d980cc1b8bb87583600c1bd4328561680af63f44131108,
0xbe53b32861001c78703a8a67d330663063a504350f40012544521e3a6e9673141484fb88a45b3011,
0x33186382711a4007d921b71f3888113eeb51a0008a67d980cc2ea1c87983600c12ec20856f835566,
0xb731f046b60f0000f6f566ef61843a1161c85dc62e83f84a192e2584b9e81a23a3ec9f888c127608,
0x2be24730390e4000e8da871484f0ba2e0700023d125f63a6dcb631f046b61b8000f0e9b60698f5f6,
0x600c1420a584e194640c002d866c688e8fb888391c0690f1447c8390027d1846551148b31e3a6e96,
0x8ce377246e0f6f5bd8393a544521e33aa1da59cc505213ec2f88a457c81e2bc3cb300c36a2933183,
0x74144522cc78c30a6c3c00229980cc60d80be2f94219d21e6e729cd5083900296af5e30bc006e46a,
0x184003a42f73141484fb88a450e43a2444527e1585cc10fe12864cc9609d61a6397dae4b9ef7a271,
0x85c3f960617d9211a1f0569cc7ce20a2de0a583704a640dc008ea453ec9f888112be9a78e6f4cde0,
0xbd654bd9ebbe2f90d4000f6f5bd83ccb19bc7d010de7d0e465a5b2878c5dab170160370003b0e845,
0xe4e9246bd5218778c52a5e69c7c0904e279f9b804c001a2d80e4008a6603303160d8030435bf8d3,
0x4c13002338e31a1edf6ad6c70443500037c6aa31edf67313bad5ac0d43b0e8458761c85df0569e0,
0x9cc390003504e3d515f3889cc0dc88ad9e3c7ebfcb02c3a6bd04c006b1653a72cb60110dc0073e3b,
0x866580e5e37ca9b2bdacb30f63bc6d568e10e4004cd445bdef7a1d07309cafcc120c9d531863e263,
0x20d4c6e28a0ac2485439001e37ca9b6b2cc520f63aa1d5301e855b80928a0f0000e845856170fe12,
0x44afa69e33d971531cc6e2bfa282b85617090268603e9ae8698ccc60c0c000e90e6600f16f732bf,
0x4cdef85c470ae13a29b8531ed1cc95ab8e904c0003013726328de3b1edcf0aa22a100fcac39cb31f,
0x694fa88859b35f26e427afc3900049595ac222a978c27afc39002378edb96e9cf0aa22aac40c7df2,
0x6e1acb6011b71edafa13860478561710def332294cd2e9f03a871f2888b6086500f000515cc0e4e9,
0x71e1c6e43a8a4cc3046b3553b0f0001943c9f44585def4cde37ca96aa9cc0f0006eb1aa8d3bad5eb,
0x78cea87696732aa7c81e8561754c79332290e83f84a19961092755d619ae98e5f0f4006943c66d89,
0x7e1e7be17080200003a1161585def0fe12866de34a58424799bc9d4f5ed618ca98e6b1240051148,
0x9a41300229980cc0c4c134cd59502f0003d1a9ac0bc88ad6a9731e34cd71780498a67d3307988ade,
0x6b2bd521e33aa1da5c2f0e8452461c85d870343f84901b8cbb2e4527a44f941647b44a56a8878009,
0xa5c5c520e736a1d61cb993650276220361c11820000137243973c3c3a4206e5bac6aa34eeb5731eb,
0x3ea220f00073c848ec3978c20a5da5625f27be224b846870b603650080004cebf7bc2754c39001e3,
0x7adb86b011892c77b6be84e1811e1585c43820cc8a67c081b05968a0e5e30f1a51005c2a020001f2,
0x4e338e1b96ea47081c98edcf0aa2215840aadcc7c8174cebfb1def85c7384c4703000a8d3bad5cc,
0xb85b18b22eb89e6031d5c28c2302208923d730177ceabad8a86b0118e1e3512c33a4080000c61621,
0x5caf8c8a88a04240dbb7dd9f68dd81e8758293f45420002bfae82704c00b76cd3e80c002f2bd008,
0xb25ae084b914a5699c1918e88064008f545525cc7929ba59ac6e565bb0e930d01030130f1a530224,
0x882177bd2e395b7a1c22002d8c4da5045f20f06588adc521e73f217c68227be7d7312e1103b8721d,
0x9a45230eed0f660215a2bbc2200045246176303f849e80f400892c42bc3c000e56de870e4007c8fc,
0x6189d0f000a8f1a6e9cc1093ba5d1d6bd649a4aa780a756439001b9a59cc2fc220f0394b95d781af,
0x78042158492de8801c0595805000aa29d59158005dd3945c4900164554a7108006b9af5743d00183,
0x64005e16b47807001e3a6dac064e9520ea87422bb0c3406e32ecb914839a5a7d7303a871410f669,
0x2d2569480e8741401c000ec3a8761c148515d17c715bb828220013d2ce696b8ac01c07001795c11e,
0xc69cc791e7a5edc05c05000e9385441a9acbb2bd220c373101b8ea35c419131e201daf9a4b308a7d,
0x81d5c28c0732ac08000a8f1a791e72bedc08000081d573e210153378007c4da57bc6585c459f6a3,
0x2b9b818a69a469a02409000058ce3808a21a8f1a6e9e479cafb1c05001d5c28c08923d790af08800,
0xa6805001cc792bacac093a5a57be170ac1e87a8014062a6809002e07bc6585cfc0ac1e87975a2a80,
0x73c2a889ba6b6eca6cc3ba9e3406e34cde00256f541e70672b130e9695ef85c2b07b3887a800341b,
0x854ae09137980ef0ec3a8761ca685214175024005bd503a4f6cb29a05c0900005309c98de3b885b9,
0xc2726378edb91edcf0aa22bb28430c0fcadad221e34cde0025ccafc83531b86bcf8a2a699982b,
0x8f71a8ea458ce3773e9d3ec0720c27b70170469a034007cde488a9ba582a2a1ac6e6bd172d80800d,
0x78e9ba59ac6e47bc6aec7cde7888c30a8a84041789ec7b70373a5480e4ea14a1d034004cde00340f,
0xb30ea8741e85cf24d1e70c0da9827d214662ecc3662ecbb6ef06c007300d754c08823d7cc0d0000d,
0x69b79567e2d82200148b30bf0d2609f4662ee1d87832854fd4f6906e04aa0964124b7080003a548,
0xb6101b8cafb732c79c200883b0ea1d870ba2e12e4f1e014a6906c008a67d2ea1c87838078bb85d3c,
0x8ce2206d335c55f780071a9acc4edaa6d0106458ca1ef196179f4450140078df2a6e966b03d06f13,
0x409775f4aa0200051571755e78d80700008b9ae1b9db18b22eb89e6014090343651541755cf1ecfb,
0x71e1e148535980900007021d574e248f4162be38a6dac512c33a40700236629e7792e9a6d01b8dac,
0x36e96209235e29980380c65401c002e8b84b95d4f1e015c529a40d001454d225755e10f58a9a6e9,
0xcc080000778e9b0a1ac79c09021d574e2089149595f37c8af8ca380304e22c27b5db9b08eb8768b,
0xb5ed609ce9ac008000450ec3a85e8b0fe0384808248d7531372385778664020006225d711e99425b,
0x246a6b2d7a6c277929a9082c02000512c33a409001e37ca9b0a1ac6b5f38a04e07c210227d6e42a,
0x8e1f3889e52a85d16e436a4817f8e9a21487fcea8752a80408001d5745d38ca388822422c1717c08,
0x8753c051ae9a40d00171895e36b69b0300002236629e7792e9711c2a6d01b8dac6b502182215f4af,
0x3e41940ae51ddaa0380024b1198086689e8852160683287653a2c0e04a69038007bcfa85e223f01e,
0x9c2c88a9a1421c8783a8a41e856600e032a2c070000dac0273daaeb79b9a76403880e622e9406e3,
0xb9ae1b9db18b22eb89e601c08031e72ae360a1d57445f8ca38891e319d315be424cde00386aab989,
0xa689885c508781e03800614089002a88aab1421c8783a8a41e856600e032a2c0c0008624a6002000,
0x4cd715bde03a40eb0c0d6140c02189901b9038003d880ac2b70340d0006a6b189030f62952086622,
0x2d2a9b048b4ad1f6227c9335c5ef85df607a1ec44ba050006c62c08e42039e3adcbd2018503800,
0x21f5039b179a2e0200063d968b5b9c10158b2a42000e0000eba18fba5b9050158b2a42000861408,
0x615717a612861e3338d0a8aaa982837c8b503a4e0c4338ceaf1780e001c707c4003800755d18e131,
0x4ba837ca226dcb516cb6a267e2ec38871482e81600080615967a612194d09f414001b18b22e201e6,
0x2236bf1345400eba18fba5b91aa330522c0541626ca9b480800185659e984a147d5ef338d08a571,
0xa92af0506627e7d038006584d121f5511483aa1d070140000e61596924adb480e0009b2a6d203800,
0x2a4c471805000ba18fba5b91aa33039d5745d3882240271f7cb048b40e00236bf00e0571f8b224,
0xa9a1b58e905800755d174e328e2208931fc3ea6051b90aaab2706cb5c27a69ac025f2c16cc3a414,
0x7cc1688a336e42a686a6b585c0200092722b70255305a0640026df38885b20416a927d27c16001b9,
0x1681400145525c435e4d7ad8505a336e5a1b5d6a03800708087100e6c62c8b9e605236bf0196149b,
0x13472050006c62c8b9e60389b614141aea4038006e5a1b5c144d1505c5e978c5ea8814001c40954c,
0xba18fba5b91aa33b4016594148b0e9056d8a98a9aaefb0b005001c71ae1c5303a8a4d505800594e9,
0x8a43a871c7c8aa6aaeaf0b0070000100803012098320ebe8060280501ef2bd17f4300886e36bf00e,
0x50007f1fab200e002a49f49f02800ba2e9bdd058b40800221615c05414c711eb16a2c936b3054d3,
0x8ee6ea99ca05d424fa27449c058c0a001c2251c416c81029b90aa3ba981789eaf6f82703a358f0e9,
0x28148cc2aa981789ec77000700149514d729300856177112f80e2916e603308160d8002a041bc2a,
0x9491f050003a589ac0ba3bc9a85e8311414002fc15220251d3028008dafc01c9b021b18b22e15222,
0x7109c74e241b01600094531c4271d3891bf9340922d3c4b9f27a9164dc14b30ef85c47865232318c,
0x510e90318903000021b18b80a03d20889c06faa40a5b97981405931adde34cd44025e03a40d02800,
0x701be900296e42a88aab0571f891d34c6b7032e85fae9baaf7bba2dbbdf57c93348de88480c001e3,
0x7ca20b3dd301c00bf00d711d3893220300002985032fc035c474e24c880a00225541c00340003e42,
0xab00a0017f430077561b236387080a8b1b1056e8022abba6f76162d0300f701be900296e57e1e144,
0x8b81005dfcad9ac0463802410002e88b40a6f46a41a28bbd81bb52430d481e00a002ec5f8c342c64,
0x7f0190012624629b2d2d05800024297f009000cc27a29050005f9814180c0000cc3f0b0280a001b1,
0x5a3c24cedaae3005c16001fc7d54404c78b34160031fad816065b91aa9d024820463002400ab235,
0x8f5f373185042e8028c18200c026f7c2c090022d050098ce386e6ec064c3058a6392b68c01102400,
0x8a584116157e52202800acecb4b629368914ae3533e197e44785d847bc0a001d5308c088224c2949,
0x7bdf52786585ebf9f44784c7c7b4745cc10002358aa92742321c615ac4270ae9d040008200a33014,
0x8b2b3b2c15aac16a4893228718587e7a60255c0a001fc7e5847d462266bf9ec2705800041fc7e584,
0xa969d778be8b5fc059f504c16001c96faba8f9fc040005253b6fdb8028c160d80491084f12b65c10,
0x3b4f14b80a001fc7e5847d4144babf60d807edef852174220211e137b47456c140022cacecb05427,
0xb1dd47b6be84e1811e1510ccc8a62b3680c002e8030c3029cf8ec1605235228e977a2d8a81828e17,
0x98e879d826048007b613860478561710ccc8a67c3683f63264406e312d6b570aa050008d40b8f0e9,
0x332299f03a871c60765a0580073dde0bc450ec3a856178761c7bc3f84a1914850b22589a6970f012,
0xb1ce962412526cd3e81635c188a6603303160d8095e548090811a1356c74028001160385c18000c1,
0x885eb701bdbb0104edbf6e00ab85b18b22eb8ab56b13c031fc7e5e604d444babfac5fb7801189014,
0xc8d48a3a40c0002a0b29d040007f1e67eabf0b23baf5c909ec86b2b570118182b605c0c00185,
0xbe0100008a24c12001d942a2d038006c62c8b8108edc90d40c6f5b91a860a74270380b156b53ec0c,
0xbe016001fc7eabf8b715c30140002c09e3b04c00040127f1faaf62d611c6871f91122933183602f9,
0x611dd741dc8e2bf524918a48989dc0531bf6e0162592286615cd0a4304160018d10612cd183602f9,
0xbb17e30c10a7813050938d4128f1cf0590d3d529306bf5260823d164b6294d8cf86658118080022d,
0x7aa4d35aa14f00a00008035f6afa214c5c073e3b505c9020007300a7cdf688222032e8022f5bd80e,
0x30008b584c3133ab9e886073038008b2cf056ab0b00a510783a62dc32a7ab811030007ca2d611c3,
0xa9d1628e17045efab92e3a91039694038000340c0aa22aac0ac7d443a40e7d533ab9ef85c7384c47,
0x20cf6cf40a510e9041f5c322d02800a9eae04410001850300c001ccae80a7762088a2d0b0787d548,
0x8a41e8547384e60330380c8243068a37db8a500c000833daae05c11a680c002e85fa9f30c0e0340c,
0x7a15980cc0e032090c1a29b8532941ce1337c0e0000dadde3510e96240c616abc7c508721eab83a,
0x7a800380062587244ea8766007a1585c241b68a0ba186e07353011000e914189040008721e0ea29,
0x38003a6cc521163aa1d07a171b4e14b910396940400003810b314804501b8c4f5904a9ec3e85c2d,
0xae9e37ca9b2be24042ae03883531b8a282b856170982484e189826b0e83f98e580f00400185aac0e
]

private def ch_1_2 : List Nat := [
0xbe806016f2bd0070240803dc06f63a91eec725be8ca378ee3e73c0ab85b18b22eb882a889e6031cc,
0x10080383afa01805012e66f1b18b80f7e1e7035e4a6c0b8922774c010000100803012098320e
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 978 68 0x200000000000bbc0000000000bff8000000000005b00820820800828820800820820800800066666002006666200604444440060660060040446666622300002b90000000000000000000000000000000400000000008002000000044004000000000100040000040000041340048827223800000000000000000000000000000001000440000010101000000004000010001100400040400410000118800450b011800000000000000000000000000000000000000000000000000000800400000000000400000000000000040000000400000040000960001012819080820028806766265b7600000000440492000000000440800000000080a008a484000000001000000210200000000001000000002c2830a0100890006048400000000026222206440820820829bdb999dd828208a0a23999bb5d980820820a66f76711001882c800b238218028e28a3b9bbb8222222224d04924824134134d44d3053481fdfffcfdecf600000000000000000000000020020040800040000800000000800800000000000000000000000800000800808008008000020a00a2a8e00000e2800ae082838666044fec2362a2236266666662664464640040205120000022622320604644601515c66ec4646626a426608e020076adb090e6088400663622237025341037313113ffffdfabece83fffffff0f
      ((Nat.shiftLeft 1 131, 0) :: (0, Nat.shiftLeft 1 133) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 137, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x80420948003e9e05a96d85c116d62058a510014356cfa94000900559060190c336a54356d573a24f,
0x626530018a62d8d349b90014d4e5125a5611099a7a184039b97d13d668000e43768c37000be0f211,
0x1e876675a38042f6b01a66a545b0cd94d9a0010a109e8039f41fd3e41654001394484e585a469405,
0x8cc005f4637721917e4f9424390a3a302514ed5f552177396a5b4da8ce2059c1785a5267da10de0e,
0x85c116d63558a33000e83e96517e35864170442585a4f0013b57e177396a5b50c8d45f05e1985825,
0x17b36d685e1a12f83c38e014fc206b1f4061b5052174ecfa4056220a3594c00772337816d93d6a,
0x335052240072d6d66d7b36d685e1a12f8e34053f209f48cc0066a537723350de05b64f5a95b8519a,
0x20d3e5188e6a5f279c31072023f8006b1ae0b43267c8e2fa5209a2c38c1b1014778cfe43e0522089,
0x7a1e52300f389f44fa5500090404eb2588e6a5ef0ce530007a1d9b87be0122420241a1404e23ac1a,
0xcc3c6a5a1228eb8b04595659000d338967115f4960005188a812570013e4fcf9958000de0e06c19,
0x910eb968767bc649152e190004952f914a2191ef968008e8c03f925961469642094d9f3f80080604,
0x8f10f9613a1f9581019369209608887a088000648e8fe6b0c00d1ef8042d67c890f88900130908af,
0x880af3ae2c2c5ac226409088800241240458043c1d9a1954890008915e401563a804c08ecc10d1ac,
0x20d14534cd42969641af558fe0024090889002335f4637719b8656d17cfa5a97a85c116d65622243,
0x858378381b065e8950423351221000880a6212160de0e06c19794840000a03609794842100011045,
0x4fdf4060146d4840008421a5433512109e8039f44f93f1fd1121000804330f0766a5a13f9f421017,
0x685ce2f83c13db538e014fc206b1f4050840019b5b56a72cda18d678645f211ac0d1ef0b59f2f8e3,
0x340b5ef22000211d53a57b210002f4b0668884ed4385e432263a904c02117d5edcb36d6d5a178,
0x44fe2381a241a97943d68c0f7d0444013a1f95864da4695893f800806040cda90748a7c8e2208fe,
0x8cc008e8c08ecfe72d576a4336e2010c43a2420c7c8444013a1f848455b15fcfe0016d11dce76e3c,
0x48950ea69d6495000951616d98c61d239500064da563254001ad6a989015b6586420017f309ad,
0x6bd646c4008ce425b07e6b5aa0158c3a990591970000565d64014003de425da546ddec6318748e42,
0x1d9b88047307da97c83d68d975314d4e90f1900065c446c57f5b0f75d9a77b164120ea65c006c590,
0x211b36d0bd3b1d53a4be67da15f56b2de173513b4fd473fcaf221ac3f920900642aa0c8201116d25,
0x229a979c3306a013f8000f0208053a0019f684882de0c36cd45edb3588aa8c8fe0014d4e90f21000,
0x22463555973b1d52f8fe65c002f4b06d19a65c00684fe2dc116d4db351625edb451e352f4aa3fe02,
0x5f46400141529bf709cd74144191974ed4385dd85a96d3c464001d2384e55b56a70e1485d5b90e27,
0x7fc1906de5668004f93f40d030014651d0366800555547fc390dda10a03b80de30899700064665c4,
0xd73d16a1321890800054108616b39908511cc74d6a57c276d1ce8599766a404c20b2a02868437,
0x90d209063a551576b8c07fc6949574674398584c360df2ba5444d0e1f65a0014d5fcc26c59661254,
0x575d3668008e9576a5ae3025b306542b8716d5250d4676765c001134387d96c00510a874db509d5d,
0x37cae9525a0013b669cd74015512183996b66800669d157ddd8d16790a5a3996b8604c37e5c48143,
0x4d1626d4054cdac6c5844cc000d99d5d02f67d330ed71789330019601405002422a04c6d5576b8d8,
0x665c471d037d568668fc748e54f144731d074d675aa1309db48615b5ea432263a554c096d4d5fe5a,
0x958fa7d16a749d42bd34739969013066800152010cc340f1a96b1a195c452d8d06580070940505ca,
0xe19c7257057d25830a3049f4114444514d5fdb12180072d0c5a9ce57d628a2570016d13dce84c00,
0x16b3a4db2c1686694390c899063a302575b44784db5761ce2bc4935ca679486804340f1ac684b6,
0x46322bceb2c5ac115f45a1676697f5990e95c006c4056119a001b58d4af588e849400739d42bca6,
0x5b55b72d0e0023a3008495dd4298af4d05465a017d0340f1ac68568668b65fd664390e0016d72d25,
0x5b65a8ce576c4056a98c974009519a95e5a0014c210840017e5b11595c0043a402253090caf750e8,
0x374f76916429ded48c0069dec121643a987001936ddb6585610018c61d2348c006c4056a98c6c400,
0x2c9ac4e99f6865d76c116d5239519a5b161611875d8dd3dda4590a77b50e002336c56c5852361d76,
0x5b5cb56e4389c890963a8d97a6cd6264e328d411218002c0ff3b1576b8b2969930010e2c0ff3b0af,
0x57d250016d5a90a428006d635495623950e0016e71141529bf735d05108685e144ee562110e748e5,
0x4961790d6d5a8893c4da7b177151a18043c494007253457dec001ac669b60016c5a50a64c0066dce,
0x4e9ae23c542bcb13ac54001344c054150005a8da3a1672bdf44d1776853a6b018051b57b0004ed43,
0x3ad62724b634ca98da4022643911468205a4ba452a4008e8c01159a7d16c598f68d8002203467e01,
0x584f66117661ca9001ec85c11211b5151ac4e99f684a94d0b63697a6d0bc3ae3690130150002bce8,
0x395c35aa1785011211b556d62481348e8c05e9b42a4880d19f8053a6b81f150006b19a4e9a15b177,
0x5b515192175a96b4307e0013c1f90f1900019133219995054a6fdcd74144754b077125959e05b454,
0x858495acbc448db724422dda178c3e3d800734880d19f8053a6b88e2a40072d15596354e44e21800,
0x2a5494c9d64e2136d56588432094f64f0841925643c40561a41f1f420901388466b88a8292500217,
0x759380953385e163d8495acbc8a8db7243b684b73d8004f0841925643d586907c7d082119014cc00,
0x4e5498f1cd7413a6853385d6b36d685e134658627d2214fc4e4190b1fc4e000af594b3735b588549,
0x9013721800951b65b16942c81001cf4856e901c48ea3b301416fcc11f9d27508611c81495ac3d9ce,
0x13e4fd3d445250024047c6e7be011941a4b8953893e7d00e02de8068008ea404dcf6000818ea33,
0x67da1221334cc006659b2c15d769340016e5adc436d6806a3a8ecc0950818f142495f42084440133,
0xc5e4608cf631b063d5633c003d9111059600205840230c5e608c00535254f400050186d5370013a,
0x389fd08c0933d4c330414190b1fc230017f8cc413b8ca641af558410013d6597f8ccc20144184812,
0x710db5a0a74cdac6b8a9220342c99f681b8901ef8043e675700b01f6d12e0ec5c864264ddf44f93f,
0x14c3302c8ccc03052d0b00042d690b1f4051ac205b10b0004fc7f4182c001ce525cd741345b96b,
0x6418f630cf0014d5fe336d8c14dc324b5f411d3e048e21040981c8e241ae3280078de20f99f0ac41,
0x594b3735b566d49128495b9d636e2f5a02c328f64e1125a55a33d25509f4208146b1001101400005,
0x61d763dded29c48001cd7454904448759386dd58611a408c3e68da56242c001a169d7608c0008caf,
0x684af76c116d561611875d8f7690dd29d647b4b3000643d90f6d82c298af525db4e9a1044486dd84,
0x1c549734ec2c0ca00048330b38ea404b5497353a67da12bddb045b548c48001b6302404b5497353a,
0x7393810158829a42287c389f41342c0004832a3a2a4c05246443dd6299380b15833c2c0024047d2d,
0x7816e7102c5fe333040533db647c713b06f6a5566bdb0630140002c6b1ae32a3a2a4c05246443dd6,
0x16e5fc0533d566bd8c6c06f3b0df4f16885d377d13e4fd070b0005b5d2751406fc1485d3c21256,
0xa81f6d21909826001490a19f6852d091577bce80e1a3554366d4320ade20d800751de5253473448,
0xb19983448098280d99f685cb090506d5ef0c8381d9a37a9c90f5b42d97a36826001cd1b88867e01,
0xf82209db40ec1e78cdd001d54046f2ada924207228b6000e83ac8c13400105e20899f0ac36001ae,
0x1996e8484fcee85d3c754ca2c1d1960b6045b5134320d836001375a9f4369673b8002c08867dda,
0x8ea336b5991217e64cca85d3c098003051f1c4260d96e0b1a91bcec37d3c5a2174ddf44f93f41c26,
0xd96e8cdc43054147e171c53c0b1a93b06f098006654185d3c754b0744116d62958836001406fc26,
0x3ad002288e102092d800116367d1672d8008ce5413400748e570d6a0d96e9742c00026748e570d6a,
0x5f993525cd85cb04f1d509800305b647d7e5b19385d3c959d52c06f735d16a5490452d6de58610b6,
0x610b0735494e158690230f9a369589134006c4f65f84d000c2099ac0b14013599120b68e9ad9012d,
0xb0005ad6942cb3001b65b1152ce175ac812040066448135b65f96c64e5785c506d53c585d575d0f,
0x7353a67c88134006b02c501bf1356e711cb975d4595ce76d497353a67da1205b15b0b385c1148db5,
0x631af3dc0030184901af47d566a4711bcec308002047e2da3a30081002404b4b6001d47396520400,
0x3dcc09011f1c4c26b9566bd8c6c06f3b13c85d6b5a90c30800134c25253c396175a8c2001ad6a964,
0x1d2120480016e711cb505bf204c2749d4525cd574a92c0ca4f2175ad0c8955b2a4001fa57014cf,
0x454405620a6907c7d0836ea1122c7c0016a3b8e84f93f41dba141b52c8710491f900c02399681cc2,
0x690230f9a36958908c006b87c1f000395c35a8360d80030a174f256754ca75cb0734c0525381910f,
0x134dd745492d8c04e02385cee4f93f658e241c90141b581c1208c004f011191b575d0f58558610cf,
0x1f88185dd2751497356b574b04322556c26000260b0a9665416fc480d8233d97e014cf3dc230007c,
0x2d9497353a67da106814001cb43080450452d949575cd768b0134004f0840b0005b9c472d1550464,
0x5d1734b81a0004e050235314d494f60999912036505bf0b2173b96a6b0e8369677d0441348345045,
0x3f1ca40d6a4f1f58616859c157441a486408e8c03065b050002a04c908df36165972299011f2959d,
0x5a96b4301a0001a5b56e3c5c45a94185c1a001c2505037d56859e5b06800051c250141748e5665c4,
0x4e44913db50b0004556c08d377d13e4fd07098006b19a495f4110461151408c000694070a175b56e,
0x1c285d6e5acdb5a02611c2c7d13708d6c2cc230013e4fd3d4447f4490b10d6c7a00533d8235964,
0x9023a300c10682350141661c440d6e7d56896c3f0b218055d18d15f08c005ad08360437a1e72482c,
0x6d442589ce50dcc741d309db4859979011f1a5ff06de8065a10f83b78c1a001d17755f0b00073d21,
0x14cf50dcc741d33dc273018285a407951f06c697fc10000f6069131f42c056185ace6420d83ccb4,
0x5a01a5301059d7e9080533cf7300b650d5d74c100002c054108616b39908360cb2d1b53cd62599ce,
0xc02d94374d5d424cb42ccc5b0ef6d93e4ddf40d8005b56a4301a001c250141711ca40d7d7d5c7,
0x82d463bc5c1899d8dc3e684b7108000a02467c240014c0da3a2d94374d5d424cb42d6c014cf3dc36,
0x4dc8867df44f93f65a0a82420080006b08610c00900b647d43741d31b827575ef4246556d2e89824,
0x81ac10d257d045111141191f12143739d8595098c0496d42705e1385a3109436001cc7fc6912000,
0x7d04408000735d15255f7384c000e9121434e1ce8c542594ea8c093118006602c2c0e90d8f610954,
0x1ce84db52bc4942443001541214373a136d565589090980072c264555447c4c2c0206b04349446,
0xd8462d9ce8e8c00804f6d538125128bd69568cf495f44dc826b0446f84c2c0430400050d4974046,
0x41cb111e136d4490c8121040981c906b956239af4258c1bdb0080000416e711416fe175acdb5a01a,
0x5ad3736c1a5a1980b1f42c13e3a442098ef098005004670a172d96e4dd6b36c1a5a1ce7d13e4fd04,
0x105357f8cdb633c053051f1c420099c2505037d56837c6f6a5566bdb0630050016e711416fe17,
0x3b9f46b08311444450260014d335b6428ee1fd3e41426000105b56a3c420001980b1de4d1e12c010,
0x68423b8366d94d014004f93f41c42000ee7d1ac20045111140d800141b512a2f099384495a33d25,
0x100991019926517d01800538540513b08c056654170a1708046778b65b56a8e8c03699359c26,
0x768df09db42dda10ec5378826001ac8206a6e88d281e308c009224a0800011444400140023e01405,
0x6e51846e4b0805515e4980424165fa83d757acf03c9485717286c231c5ba1aa020986f22da90d800,
0x3c0f25215c5ca2f08c716e8261a86f6a60222c230014a735d02c14475442001171d87a6e19d68def,
0x15607098005f599109170d8761e9b8675a35a9ef6e51846e4b0805515e4980549090597ea0f5d5eb,
0x615887e8e057843000714dcee6e9fb1a8b7679a12503e675a37e1b92202f6d5181ac2b92de208009,
0x92c6a0805522e0711c000f822079e31180037cbe67c967d84362d8d349854752931c440011846c59,
0x768440a5b42dda11d046098009202092d18489273144a0006f2c0bd6a5b41d0467a9a16e4b7460d4,
0x119a12dcd4110731a967830d336869045b54f962819f24823a300400504c0016a068da59c266b047,
0x45b51d0531c4416e80822e0910400755da0a5b41d0531307137cb76843e68de3264088184d001ac,
0x5263109a174ec4186cdb2dda10f99d68db94611b1645d7e8f2570260004d1bcb02f4476a5d16d1ac,
0x8a8995520611c0006a1b36cb76843e675a36e51846c59175fa3c95c10400109171d9b87bc4a15601,
0x6cdb41ac272f5d38c025594bc481576a5ae0f59d68db94611b92c591764983cf25c9e2235553b0df,
0x2a9478205b468766e2012441f6a4200f5a36e51846e4c93426001171d84a6e1ef15601526311057b,
0x2f93b56d203f95511c00501bf08dc472c2611d4a735d02c1443a4ec5edb36d0b22f9ac67da12dcd4,
0x6b16211c4d868258662756c47000be67da12dcd42a9478205b468766e2011cc0c7c84d001bf85e14,
0x5884e000b0055d5860ba4ee1a8ad7a1340011d7d6644211c007114a109cd740b0510e93b17b6ccb2,
0x1e857664b01b9da135bf0d83600015136241560109db41d05378c4d001d1138170461813c006d629,
0x1055b8c4440007414c441c48867cdf0f9a3265e381808110006b04c119a1574b73d04459c440017d,
0x8196214a2c575208e8c010014050002dda10f9a378c9902206130006fe177bc554ee0109db41121b,
0x1e491686060dc4c0021a8ad7a100001560109db45e87414c4c350df1a8732c8796b20c7c869045b5,
0x46e4b61586924d55d5ab52d45540fd050006b04c37dba29c6a1ce0c1a41181887031e57c82213400,
0x11000769d511015892184ec1410052120258c55b8644d1c41637dba1cdf07c83e675a36e47267918,
0x89a32660621c0c795fc0446a8304400071058df7f178679a11cd700f9a37c1f86e51b61586620d2,
0x21422002248797b6d027134006fc15892188797b6d13b868298c55d3fc52111ac130df29d786843e,
0x1ac089a12dcd437c6a1cc8d821f25180e4823078d576a43d140000f8be089a33b0df1a09979606,
0x6d5ef588241421b1055b8c4140017b1adb409c501c42d67cec37c3e089a36b8a7264217960621450,
0x878178d56558a303a14309800099c33c4ef5a93e11d171284f0d9c42c06e6e014110558044d05417,
0x16c96821ef0bd408d4f158841001cf48455804265ec1a4321b8915b05db54c962104006cdb409dd3,
0x1cb1054a74201510553a4ec754205edb36d07967da107da92dc310f59d68cd46e5474611b9324d,
0x480175755b8543a001b8805ef07da96b9400303a3bdf24f83a000766e0411040073dd5529d051044,
0x4694a735d0510e93b17b6cdb42f99f684962dcd451c3a0cc386a5f907d67810d3368f42296a58a35,
0x889624ee32134001044705e168602506a1917c4d002354395f11c004ec1143841000445f5cb10517,
0x430db86d78679a156d700f8be0ed9d4c8466b1626d42f061f806800529cd74144135dc5ec1a43228,
0x6e201154209499f684378387a675a36e51846e4c6224d260c4409455645e6a04d001cb135cf5ec1a,
0x5594d304bc6d1400094227502514ed5f88a204816a05d5436a1659c4d0f076684b70e1f913400,
0x8248b6f58b348e4614b54745c0011846d2c31054000454c12f1b4450025951a202bcde8b04595445,
0x7a96734cda5a97a8893b0440f6d45011457794546345c8b0af881468108b6e9bd16c308200f00019,
0x570e703c00635b962d9c68cd20f9a16151d2e07b3c045000330d03c1d9a96b19f6851a2dc38671f9,
0x6d01a5f5cf52863735d08654417ddc135c35000f6e2017bc55920201151846e4c934c44c4667e959,
0x68578350df1cc916b1f206050000561e1a91340089e1956c3a0017d73d4a18e278655b068000e8bd,
0x37c5c000500f879675a337db95e19e46d70614186b00c7e1fc62073349f0618500002f061f806000,
0x8c55b86d7b6cdb458a321484d170626e2061400f000a337c9b5e1a36843e188000dc39685a31e499,
0x3c41a06800665c45f43a0000f6fd4070cf13bd6a4f84f056184ec4006841439cc0943a5291773d21,
0x179a801c001e43b404466b21106de855530478701900023da96b89e245ba14000661d894041001c3,
0x190790ee11118070019f62098409455645e6a0640016a8893b100e14f9f501c6467d882610251559,
0x324690011846e4c934c4190640003b11846001b8805b94611b140209324d310073953b57e1648154,
0x5f1c6940070cc3428c9b6a5ac6e947118691c0640808f22e0401c0085a2b4ec700018d628f5348e0,
0x31097190fb1607c67c790edba7989e01c00261884087c00145565ab69975190006fd400541a1056d,
0x8587d0006a22e071f00073c4452863735d02fdb48654417ddc01c766e2016e4554611b920209324d,
0x619f74f8f94ec7d8887f1f0001d05378c530001281c0a026167a0191fc0057d544807e002091300a,
0x2fc6f2d1b46a5b523c531f1ba2ac8b81c7c0007928c7167da16e1ac261b91f11846e4b62249190e4,
0x1f4df26c991a1b88186a215e52a0677460c0bc18709f805880000b01bcab6a60722c7d001d575cb0,
0x501496fdde08c23001ab7ad7520c0083cf05d4820013e3853b8580a04e0704c002808d78c81001ba,
0x6b080000801e4a31c59f685b86b201260726e51846e4b92481360b02fc6f1f5a920d4b209867dc13,
0x1f0ba08c556fe1a2008437c721a087685e87941e6b0a819dd10bc167e0070006f23da9210001c491,
0x1d4f208c006e44562d9c68dbf348e40f9a1500156141a1051d5f0b51c01e0007a675a301c4212857,
0x5553e4811e7d5f159567290de01c002dc38671a37a82347585348e0325313d4ac16e0808c001ec77,
0x6e1bd0cc346a5ac51c4667da18008b920236fd400541a1056d5f1c61c2500de0e0641b1f9e83e8e1,
0x8db407800749d850c190000f5b40f0017d01d174684252863735d01504486544634bf6d1dc17c1e,
0x36cd47a947078443b17b6cc5b820234747b1dcf23c0c81b13110400614d2380ac4c52231023000bd,
0x86417094672f6164ec11782285ec66000443a57b19c0046854634456e0330d03c67da12dc38671a3,
0x618680012192020529cd74144065406fc411d9b87bc454611b9324d31131199fa564e7571636cdb5,
0x5e1a111868001dc77d5f1f0005ecdb5e19e685700f879119a36b0e36e4161cd1b7e1856202d349f3,
0xa19d6b1ae38c1822e2182a05174d5521eb0340806e16020006fd40661d20b07c5ec686e0db0d1ac,
0x86c6800140055d28593b0a0001a0551d9b8804455291846dcf92d7b924db5e19e685706143e1e446,
0x81a211485d370680b140525ef738597e95c86e2f12486001987482c0b0000a1ef220597e1fa4dd5c,
0x6b89b2648f81887000551d9b8804455291846dcf5ecdb5e19e685706143e1e446675a36b099061b5,
0x4954412102b565424160004d6d008219bf5002c0a05221dcf52944740080017b36d786843e119a3,
0x8861e9245d054833714b571fa070006fd4005416661d2891f86202d0acd2789867cc73071fc8293e,
0x524280017b36d78679a15c03e1e43b1199d68dac6b9b9061b54611b61416154868042109d4a92e25,
0x6d02b6fe1a50052171d27fd43510258c62184c1c000558054a09dd38782850dce7644b0ac00748a6,
0x1cd0b14a501496fdce09c2d21800071cd0b14a501496fdce0b4276d08607000879d912c2d0001c,
0x2b1f04893e310e23e0a21edbc4d55730d240700002044189b8070676d0860adbf5001574a234ec08,
0x3d11e0fc08000a6750af2f01c4747b1dcf23c0c81b1833e1225e5b2515504401c00185348e061983,
0x6a5ac67da12dc38671a336cd47a9f951e0422cec19db36d05b23421076087a01c4ed4388dce12c6d,
0x108db350df5edb32a94716e0803c0003c66021174694a735d0151440658d501bf154456e0330d03c,
0xe000529d080544064553b1400807967def930969341d0011746854070000d06e0f19f68517468b7,
0x216167940d07400501497be17779ce1957b2bcdb42578684496d43e1e446675ac0603c001d53a57b,
0x4611b0701d128550adb4804284ec380f0105ecdb5e0a7679a15c03e1e446675a36b1ae2641881852,
0x50dce8c5622e62d040005ecdb5e19e685700f8791183b675a36b1b9061b546d85058160000f6e045,
0x2c01d6fd40055987493b88c1645c6e041b80400052944740160004a0421e059b36d21a0a452171ff,
0x5d4186d4f25722f86c49040002182d6d15e5ecdb5e19e68570614431e4466b0d97e15c4de1b07400,
0x6fd17129de73876155b87bc454611b92c599260f7e81d1347d6d0d45ed78679a15c03e1e446675ac,
0x1e446675ac4a0185ccf113807002388e405919c191c3a01dc5020105b41401400041cd0b14a50149,
0x87de80341000178679a15c03e1e446675ac4a0185ccf113808001cf4844d6d17b36d78679a15c03e,
0x1c501c6f129a99004d2107d6d157350086e8791c5a16b0721459c041775bd1c01c0035cde5e88c,
0x9324d040005f17347008001cd529174994901d7d1e99d73c4a2d0841f5ba1e59f261285ccf113807,
0x55d543a17a5551c789710740067da11c8694611b19188391023b4c90500028c796e19f6e4984611b,
0x5f160fb0b4005f4bf1e9b4675a373d4a058637421917e5090c8990648080106e8141183b6ba11,
0x6e047805b91cc9e0b8170602f045a01411846de631185920640b61917425354f885986250bd7cc3c,
0x4045a8203f634234747b1d4c7434230011846d2b30c3f0019d68c14050000f8460ed9d68dac02034,
0x251f308c00020470bdac030236e51846cc462131409fe5800c0019c7a8744317a4716f34c9c45943,
0x349bb5e449001b88040c68823635b962dea348746151d1ec7531d0d030004611b31188614d23d586,
0x18d1519c7a87436c947cc5847585618d2160001ecc712c58000721a454000db4349b1d5ea12c00,
0x15f50d3087557168004611b9324d16000030584611b08d9c311881c931408f5581456ada85e40c,
0x80150500c4a05863454671ea1d05a3e90127d169421909440255f31711d4a4c716800615863485c,
0x12c004747b31d2912db880473278456fc5003248030000cdea12c7412c002f44d1e0602edbf6a648,
0x1519c68c0c6145c3498b6e2007b8336a48b029ea1d06587d6555d30028005f17a43065000af55d30,
0x4d902515596ada85e45e3d4722dd9c6fc23054736e2160cda9044475f11c87cc3595574800c0018d,
0x9064391143404234a0580fe49050a411e4f05c356a57a55e1f02800312454d8c308c0092020160c4,
0x30d6f45a432240c55da90d49d11cd0290230021f87460030006e9470f19f6845a0291846d8803240,
0x3498508c0046058310964d9ef30c1590c0c225576a49e35072671a308c230017c5e9773683c0011c,
0x28007700a28c796e19f68601142480803c4702346d1d6358b31c49391315800a0018808d8b6e59c,
0x394e812c0a002438748955c230000a5ecdb19578679a14716f5c03e1e446675ac020186d4da8d562,
0xf8791199d6b16f020186d4da8d56202800528167400a6d0bd13478181bf6a61a054258642350d5b,
0x27d013795f55d30150000f84668dac6e5b80d01d0001d7140a73d21135b45ecdb19578679a147170,
0x348330d1a96b1dc05583618c922c477b931408110b960861fe0240e78c545bc9a7a4f15c409000da,
0x251f32ee1f595574c05a001a2020470b9e95c4f13689a03800675a3020696e58a6e1782ddbf800e0,
0x1699c6145c380d262cc96e0f50cda9251f32ee1f595574c05a000696e58a6e178348336a5dc6180e,
0x330f5b868db916800075a10f11c0245a9024190d43404a4438356a48b23e0402400920416fc15,
0x78a1802c0b00008150da11d710b9e60b8006d0bd181bf8681509619169a91582350d5b394e812c4b,
0x380d20cc346a5ac770c9039314096f581fe0b99d1ecdc1d40b291013795f55d3002c00368475c411,
0x6e21f11c9d290d002c006a5ea0380e001705ecdb0b800150a4404de57d574c00e000696e58a6e178,
0x6a48b23e04024000cdb86e59c68c2e290357704703800920416fc1502d9c68d6f0b9dc038330f435,
0x9024190d4302d576a5ae0cc918040b000e83ad7127d557880b000e351c094740b9024190d434040e,
0x6e040288090016555d3011c00348e46151d12559581220d4000cc5a039b887db92759c3416f03800,
0x6f4330d1a951c1e6fd570561f038007140902e48105bf0540e6a447031433a0eb56c9f865ea095b9,
0x712a528167418d12c1d67da10f11c0257d2fc637721917e5090c8990648039b962d9c0d407001b8,
0x55478b96511da90f431676080202f8d40a0005a6a4478b8156fc45105b828c09000072c00a45d1a,
0x14a90dd080543245ac4382f0380048648080163b0386d0090705828c796e19f6845b259787bcd4,
0x7d1c8056f6894a098080380067408038216b8912060109a1a1301b0380008557205ac8b88805421,
0x499700f99d4a0085bc3f368d327171555e206c001e59f6857836d7b6d00e0f5a955e2e3d0156fd77,
0x7424502c0a000620380e000ec37c165e1a145c3e68c626e1b907c00070626e00e3b0df05978679a1,
0x3fce555da91383d674080440005c1188c0e001a37a83d02c0002a409041b07c0e45d1a4a94a90e44,
0x36d7b6d01106d9d6883d6a5573d1775bd1c04400020263c61a138520bdac1301b0000e8842974d43,
0x5291749921189b852640044df07d78679a15c03e675280203f3bcf1271555c5e2028001e59f68578,
0x7683d6d17b084005e0517695d35d557a1e703421000f11381b0022e8795d044001117d7140a735d1,
0x12949900110857d1e99d754082a0f113821001c505c1b5f008675a24703e6856f084db3d157575a9,
0x2032034f178d55034001e47167da12dcdb350aa82146384ef50dd3021a210c26001cd7454a45d26,
0x6e011055bf709ef1145505db5805490900d67da1221ac2dcd837c261e8572040d0003e0899d6b1ae,
0x1606a51c5b82017002409040d5281690dd03b0e90e1b350cae6b0ff245576a6010cc0d001174986e,
0x19f6845b5e208350aa088006e58b671a302c3e684300d60c02c001b8791adb867da102d786e4d4,
0x4681c4a98d169a902db803dbf868150962e8656555d2050d5b394a2389460883e675a30209a3680f,
0x50d5474c4809db40e00a0000702821036480800f45c4a01c001094a059d05f4ec3a4386cdb42b817,
0x186082a8d45c1786780a0024024641806430cda950d577500d00117498111b84a055bf9005580428,
0x2c00a1094a059d05f4ec3a4386cdb4064ae6b00d9202005d1a0712a6340b6e06d289ce50ce251822,
0x80c0f00011188156fdef156010a02450d5474e0309db41197b684d85e00f001cd0b14a5252602c00,
0x2400d00117499cf4857d901c503c4d6d17b36d78679a15c03e1e446675ac6b81855e217502a50d54,
0x279b805c00751431f1d9181b45ecdb5e19e6857007458044009024190d43751576a5ae0cc0d80501,
0x456511da96b9ce77d300cdb850d7d80490404e22752a05c79684d45e011001d40447c5f41100033
]

private def ch_2_1 : List Nat := [
0x6d17d0251846c1c160791899f6e096312017bd360562e594476a5ae739302414330ce24649d01400,
0x40200c04639916564e018058f646705c88fe470e80702c0a03d4a059d00640d92020044440e0ec,
0x5f5803c5c55b408675a245a3f4703d6a56f2908955cde0280000c060163d5380900153529d801c00,
0xba1a034003180c471576a5ae0cc7805db86d0e33509d119a1338d01c99c5bc0b000383a5d56d181,
0x1058d0340b000330d1a96b15708c0c181b41183c6840f001b962d9c68cd23903e685850d51d770b5,
0x684350300045a1c8fc15226419200f6e00b068085f19d6880c470a455da95bc9d3400b0000b4681c,
0x30001e8a338c1403c004611b070583107a675a30406425ce30502d05c3b7980d0018d6e58b0759c,
0x614b5474110014722e0404000920200358d0740c67da16e0330d00f469bd51d52078e11c07e0de0e,
0x45523853b858146a4336e1b962d9c348e4614b5474110008f04014000e36f4986884562c70348e4,
0x18cbf069b4772195b57c70815030110503328da938c8f0400c001b880450050004681c6341d67da1,
0x2c00b031c55b4ef3c6275496a094e3350142f8b768407001bf100154ee18050002448f6b8100017d,
0x384ef5453b5b4e3888681cc8b095cc7c20957c125521002c005493e7dc0a0014f528167424301c0a,
0x26db823e2161601174dc3558602e3f90157031d23a1805551c7897102c005455438e0922c0c0000a,
0x7889c4583f048002c1cf4857d135b47157b36d78679a15c03e1e4460ec1d675a36b1ae061b54611b,
0x350a015c7a78c17001782dc7268dcf100392005281814000ec544e538555549ba1898007db847171,
0x5c000487928da105c383a5d56d1806051c3c408675a20f5a95bd5735c1200151394e155552050d8,
0x50c197391659562319d98b42703800731d3038298840e000802c86a6b2018304c57e1a7382774d43,
0x6fc15060008fc0e038004844a05c009001274951550383b1d56cdb41e4a3685b85f578714d405c0e,
0x7928da105014000d8351810d9cf068003a5d55f581714f15b419001d25453b0e0ec6d22328c2b,
0x544e53856a5481a051ba07c625e181679a14611b891700f99d92c156fc0a925ef155868048216407,
0xd00f469bd51c1e01c0015411804760380006444544163951705d6a0d80b0000745c0b05c0e06019,
0x1d9870d7c701c65b5c2714155f40b2c0bf6d1cf5281618dd08640e920200358d1141d6e19f68433,
0x92d8892464391867dc0a04ce11313b1fe2202c000040200c04639916564e0180502646706470e953,
0x9258620c8252c0a0016d3c5c35a84f034005f47a15d9d68dcf75c53261b91bcb41c5a96d5ac4611b,
0x348e4614b54740b0000d7157d1e857675a373c841f5ba1e4a367da16e09802db95451846ce192c0a,
0x7197c03800394e15e9527011c555717883b6840b6e0a36e8d15e00b0009c4583f634456e58b67040,
0x20d406cb4020005f57b5e0db03c0038d52279a93bc8f5f00c7000c000a11d8a36a4e323d52030ef,
0x5c4d6d00a8fe4002d51039b803079041a10f1c04700f73dd71bc7d6a54355d16338de5bd9c68872,
0x45c170223f9001270dc05f00400001008030118e645959380601409919c191c3a54c077342c52917,
0x394e176840548276d1ba14c143600100001008030118e6464e0180502646706470e95301dcd0b14a,
0x100803639916564e0180502646706470e95301dcd0b14a45c170200403419715515f47a15cba
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 567 64 0x200000000000bf4000000000017f8000000000005b008000208008208208008000200000000222220000042440000004040400000600000200006240223000021900000100000000000000000000000000000000000000000000000040000000000000000200080440000413400080270238000000000000000000000004000000000000000000000200000020020000000000000000004020202200188004100011800000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000800000000000960001012800080800820802662664b6604104100c80cb2008000000da080000000000020028404000000009001001234a00000000001212000002c2830a5300230152008c0000000002626620604002002000d9bfa99ddc0000000000eeaae4c880820860beef6770100118608008028208200e28a1f9abb822022322001590416411492c5044701010157eddc5fdfde0000000000000000000000000000000000000000080000000000000000000000000000000000000000000000c0000040000000040020800000a20000c0008304460406e806666c646060646620644460000040010000000004666720666200401111c44cc4040646c444400e000064404080a6088000404640447260601027003112edff8f83e4223fffffbe5f
      ((0, Nat.shiftLeft 1 131) :: (0, Nat.shiftLeft 1 133) :: (Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 137, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0xc462db2024d26d15898000311d944c08040037dc3338a80009157c0100118984d9f136,
0x706cc01349b3d2590d80c1d7536003c9e8f7473d000b2aec1e6c008bcbde4f47ba3a6800,
0x704ae653a43ed4010786ac9e91095b83680081ecd2074868021b0183aea0e0081c1d2125,
0xdb80162b42f16d1fb6003d1d540702891ae49c8026db4dabd272b289391d4e046cd80003,
0xdb6d80104852c77000dbdcc3f52db421149238ae4fec05f978b68fdb0003d52db41a108a,
0xa913d732d6713c00b15a438bc8a4956ae8ce712e6b400060432fba0032d9f47dc8029182,
0x4524980bf38c3173792581f185b0056a108a4916d80bf2793c00813fae4b6002f23dec5b,
0x6cd408ed4d36b771b66eee89f7fdbdac1c5b58ad21c8a491c618b9bc92c0f8c25802105b,
0x32990c74993c001d0dd283600d26ad67a5d63b5e11c918984e302c4a23cebb1ab82e91,
0x7abe26b5a001d0fc50b3494011492c9a12f600371b0b760801086760a0400934c299085b,
0x4d20f2caebd268008e080432992dd2402d0a862a325004d20f2c7a3e5dec6ba0023130,
0x9d451c1b30041f66c67a44256e0ba0024a27184a641343a1fa750795a41e8c677c0e4725,
0xdbb82569bb337290ecc1280793fa08a6784011d70a4aa828e6d566003da20307a49f6e00,
0x928865215904d0fdb3b349400301685431510a8004e218e0840107ba46e462010d56c2e6,
0x8e4a654eba73c02e916a15eb774002cf3d258f0c05a158e4a654200bd8aa2576a2eecc00,
0x84e09744d7eecc729e1e4fc533c11ca02f54b03537600b45a4462ba96cc011e8f8c05a15,
0xafb529f540bbd80160af85ebe009d4cb6afcda801ece0ddcea64e47b0020f0d4da41b948,
0x84ae9fb54b03521a001d1f87aa9548023924103c2aaeb48a2e6cf63a1436b074842574fd,
0x4da40df48c107eab0dda12c8141728f2e4a91ccd800200f87ae61f00556a4eb86a44db63,
0xc107f6e00aad49d7b4489b6c7b7704ad36906e5221ae5c112c8141b90f072a9da000e92b,
0x9405e6db49d4c9c8fc01bd800e03a453680083cdb69b7ddb81b89b9b00221277a6ec0148,
0x512350e8d0013d909337d12918207aa72e4b6be53261d54802ccedba0865215904d1ec26,
0x2c802cd409b3d2354bdceec003fa0b2a34a972dcacc0056d00b336004904d52b19b66800,
0xcf69357a5d66e0b34b7a3a964590037288cb5696564508e09a51520b9b6a0aedb3535ba6,
0x6e31e91900796400edaacd376591fd0594a9b939696dc63d23040fd9e409ae84592cb200,
0xcf3987f41b93295259003b5d755b3001225948234b2002cacf3ce81fd9a82ca54dc9cb4b,
0x106de46dd37a71374b7a2c87f41652a6e4e546badccb32c8033cb259ce5d6b200166ccb3,
0x106de38269405e72d4a86d9954250371374b343d18d39005071e0cdb00177592c4e40059,
0x76131543ab88df42bb294f2d82926001904cd993000ca4f322e41020641560ca40f77600,
0x741fb3f392639944e5a5b1f1f906503e91426e13001bb9fd071fb62031f049a4dd2de8c6,
0x4f281c8c8514e6918207ecc9a8b25ba3779072b1e97bb00375b94b72b9ee5bbdd4e400b3,
0x73802898211ca2a41636de839bc57365af8ccbb1d354b73b9c00404593475b3de0019542,
0x72321453926001d07edb28995424f2819139dd802cc919a6ee7f4114cf020e76eedb74e8,
0x8d6e5653648235c800b1d58dab2003d164a200131dae7106de46dd75eef7541655093ca0,
0xc68752000482351a006ea71c820b355668a2a5b7235b99b2411aa200472462675a8a96dc,
0x491f0eac05a3e8ff87260021d0858a9400a54623d0a8c0008c4b3c7380329930eb90018c,
0x4729108879e96400592667b49ab5992ddaa2a460b6f66aaa451734dc39ea46d5711d18a5,
0x2cacd444c005076dba743ac019ea012de8592c801d766918814400459666d2459098b200,
0xaca82f516a15ddb741680177622b95c01290ac7a404c701d28472a2d219edd4e3ad959e,
0x7383e51bca96402e903693db3b35a935a88ba83c0b200a0edb79822b8004e218e478402d,
0x133354d7a3f32c299e0ae34cb5bb4c6c6446dddcac8b94d8009353320c36f8d0029182,
0x5d3f2171abc85084005be186ce546b08007e1f235370972c0cdec29f2808429cddd8d242,
0x6e34d302b0032dc6938d334282bbc8ac000e045fa7200b95ac84c265a61269b82b346d84,
0x4d90800f0204704c58945482f506a2d5b247486341e090e86e953683ce6e44215e8d85a2,
0x30d7d84e35bb2e941ccd8a0237878000fc6f55b8c003618a358400d99349a0026371c107,
0x3c130932da11903d30c689b710a5f86a06afbc000c7c803c2009a2ce6e44dbf052de38,
0xa532cc80031adf08cb66d29e8efc087035769e80130932da11903d30c689b710981afd36,
0x1be596e1ca532e80009ee68c6b760b2f16c10042dff055d4f4013dc53d2ef073250d6e1c,
0xcd659a61ca52dd96c100136e56d030b2fd6fb4985c7409eb07354232134018a7a3951307,
0x63e401e10a29341cc84f1bf14f477d2f3596608a4253cbf190582b0041d13097eaea9600,
0xcd534c6f45be59974a0e15c009ea01bc9a00aacd0aeca2cb74568b784a29e268e352bf36,
0x2695c983e82bfd1aba84964005782cf5ff3c5d2df082984b2d9b4a7a23702da0d5d8ae00,
0x130fc4283a9a349b349e42670b9dfa0a16bb04c00c7c803c2009a2ce6e56b0f5f8296f,
0x98f5285b09800277e0a18e35847e04c001006640180005026e39003032c0902c3656a64,
0x3ab0168fa3fe1c5600cf3a33e2b106de38dd7589a50ca5905ea0d42ca6126c832032d61e,
0xa73534da7d6ebb50b9d784c0059104724626dc2c8b200238ac5600aacd3705900249187c,
0x2c8001e3dc816d8e4b000e8a56815801daa24884f49ab25e9758a545965248c159d55c6d,
0x9189b70b232001904f4f641538a7a3e58cef8e09a51390498c0169b40b2510c0a2bef6ce,
0xc441d640031900188bc10e95200a0b289f9007838c6630048abce25300248b213288011c,
0x633d0f7494dc1c3e00081001948c822f05b773b1eb8529e0a4dd3f6524d3084558fdd34c,
0x63b8f202baf84585785bb2cce006a686a8c2158001e1f1ee42b8c7368ad2698a9210ceab,
0x42468297e1a81abe7b0007ab852b69603f486e99cce001007ad61e0014a78293766cb628,
0x1ed8f90048aefcbbacd7c286d1030ad36fa91849ae340e1140f47cbbd8c810024d305b,
0x64120c70ca4d305bbfa10dccd8d1e58c68765270d0b214f980006a0e2a96f03052fcb5,
0x25802501733e09ba4ba2a056abb369623951b6882a4c004df82969b7984b64d9e95c9867,
0x3f21f0c4d0019c4d1cb6880462cc15a6dedd1c028c24ba2d5d777e2d85cda4da8cf4ae4c,
0x5ddfaf66d2c1ba393c048805990485498e1949a60f2cd26b18d0eca4e1a16429f13400fc,
0x85a367ce521001269b3819c0026165b4ae00c1375283d30dbc9b28130b2da4d0005d6a14,
0x480d800c7c802701841b3451b3e848d800f47cb19d8ef501e4004c2141ccec737e413c3e,
0xf00290dd4a186de57945702e1436960dd1c9e54aa2423cd346c934c42e7cd35be11b009,
0x9285640e8512a56541b9328968b268786c0f738f7215c4a31cda588e376a479a4c1f1067,
0x7abd896009645e0e420063b201b0803b1b726cae08838b795e5017158d801308ab865d19,
0x1f1ca9095060f07c0046a24e058006d2744d00505203ca4365b8b8224824ef21e0022b2e,
0xf8189b1e0f00148dbb9e501739585d4ba7ed52c0d439001db0d39002e43c070f00070,
0x41cb0e5849c8760c1e5c8ce3937a7872001d836e43f1f371c09a1d8024c309049de43e,
0x95b80b0002e8c03044ad91001299509c42248f05ea25d6a56c7c0098cddea3c006d36a3b,
0x510e4843b97d760e39003edeef2520ec003b8396073822ec864ef21c801c0dc4d9740110,
0xa75a5da72451937020b0990010c832c4e400a3d2838670012e615a973e07c448f48042f3,
0x3ca5710f47cba58ceccca3a0b03b51e401071bd316e79679e40063b918c00b857350da5a,
0x4d9c03c00650f43e9f0f8002c29bd1e400796424d2acf83d1b32f47c9a18c68005c47159,
0xcfba03ce631840800ca464305b763b9e515c0b9b6ad520fcfc52799e1a0a43f261fa0eaa,
0x531f0fc0052ee1148c862bd6248340031f900787c01157092e5cf516ca42b1e9004d679e,
0x842f10200451fa188157ac5a0cc232648c0085411fcbc43801930c3f411fcbc40801248c,
0x468027f41db510533c0860b6e23114a2a4173cbb4398c6cae1a8d5aa5850e46230021d02,
0x861c968af6833af77f03c00357378e0c2c12a99c800934f1bd2800233289e934f07e906f,
0x856e246b157882aaed58584b9280bb557160d33fb4faed7ea761aad8a68008c49228fc7c,
0xd36b54a0046ba01ba4d5e0b4bac4a32a7e299e269147e39430f37a578499d53bd81d1a00,
0x5095172c340234008c49228fc75672e564000803a83826525152007417f18a6006934bac,
0x46c6e48a2134a2acd536ae176d92511d4da4d5a95538c06e0afe94654fd650458ad0ee5e,
0x2f2e2c0a5255290054509de7f92651d9269e4eb2cf0735be5a0efd44aa400b961a010000,
0x5b8008d0a27af321049197c4161aabb56a00d26af4bac4d46e48a28209a50b15a5582ed5,
0xbf5e01211a9adc00a9742dc8cb527bfb205fafb52a9530baa401245109a50d55c36494a6,
0x6431c100de531ad95d001d0b7233289e93c86383e100706c518ac6be5b2b86235066cb,
0x6030000d403a96f6b261002737e944004d1c5cbc5a185608001328a989a381277e5a96c0,
0xd072e0cd004a04d1c101229eed0cac3225c0d65eae41b819c38d7c9b04000fa2e29823b,
0xa34cf3920de45b2b866b5582000d5c0533c3934c01473386ae0d10064d5c1d36d383391,
0x91c800ca27a79740d613018300bdb395f0c9e0a72428be046a9530ba7800b25cdeefec1,
0x46249147e3a9f192b4832dce5245109a50866aa9586720027a7e4614cf01a72611e6f553,
0x52aec8e45bfa3608bc5a1790054509df24764ba74e29e00231248a3aa19868d003211aa9,
0xd6279348c49228f8b4835a6d07a2d430c8b057afcfe5a0046e48a2134a0f5566ada4dab8,
0x3d10457281615e780ca409456000b8acc99015801a838aa5c40b800901a7e640069357a5,
0x1055dda47aaa1d1438bf8b1650016001ce23a45b418380060af60c2295ed22c000e2e36f,
0x30802838d651843b4a2db5cc800c16d818cab92431a0f0e86e958e6bb1cf657004a04d1c,
0x16001455f1615c6cc730dc6de050a60024069f8b0006408032898c6b877221c9fb28c25b,
0x8e49278b0101a1db5517000133904800e45acfba056b86c8b0f44ab7e30c21063e371c1b,
0x134706d8d0652304e72b8003648c92bc533c860d8004ac6042838d0786f240994098b82e,
0x39002a811323419899c4bc5dd503400172af80432f86400472a2f111626f8cc802e4c200,
0x451f8ea7c5a15e501739240120f17000200ca26303b910e64850686a29572c3683310a99,
0xbd1b8dc00c4e1d98570050728099409a39241b02400d5720241e09003645ca24d1191892,
0xc9a48fc1d3e1d4e4192bbb8dcb957c01ad0c9e5d4520ac9600220900331b699bab401598,
0x4d4123609002d162be4191800094626a091b04800121006512918273ca2ac176aa688d54,
0xd7ea761aad89c801245109a50866ab0d4a570026a091b170005cb857350db4e76918128a,
0xc00441400aa54c2e7b005fef6d3209e401910d8da3992134a0f236002974cb961e9f5c7f,
0x9e0a724280899014006a82aff7b3c904103666b641000672c95f006b432797514cfc1592,
0x3f308f8758315cf60a675fc32085c1c810009409a3820a7bb432b01b170f3570c8015f0c,
0x6596c1000d1ab57ba2412206d077ebfd1236006772d467d8d8008c491f0320017231248a,
0xb0365004aa52c0a8d723a86fe7722e4ae01b15044ec69c8a5d3b0c9e1cd0d7cb2b406ccf,
0x502ad0809000b33da4d5e80b5a5d60241a085a2c4329a922884c5e941e9ab560bae14a6d,
0x542185400150da0fb49937a291201bdc06002ec9cb121790d800421dcbebb0715001286f,
0x81080091510d801a452e97582a171c918923a8a800b45886500762a2753273a400c1091,
0xd2eb1342e004904d28ab0d9aab86c92a94d7213a348a515697588d4b8b8ecb4150031b8c,
0x1723124193aad08b9e741089491040e48e00d2697587222803712310555db6125109d1a4,
0x365af9117231248a3f064ea0a5a331a09942a9d5065045f407483409650171280170d9,
0x19deef2232b8015d94080b8060848971ab28170029182c4b9e50f10bb56a091c9bb8dc2e,
0xc119400cc4bc199c572d0011892451f832750541998ce17678ae91040e45c003d3565169,
0x10555db613d35650262e2bb3d9f74684fa6515dbc7037c128c1831b90ac00335adf00623,
0x588661419004906c269435454009fe48362a1411da87b08de04a2b0c8b96825006e1fd23,
0x3a828b491040e446007f6e24620aabb6c27a6aca047820183010b5b7dc86e315188c00b4,
0x3f1d4150c6634132855f9b29ceec4e0c07000460150d2090033d9f74684fa2346249147e,
0x1b298e5b150034845d2eb1348c491d446006a1ec242a14cf2f41911e934bac4d231248a,
0x7429b184208504377207d231c0b01d90102b000648e1d0d88f3ce8c6638214107d169049,
0x7d231c0b118004a67092e1b2d71546e48361312aac2b52a3608b458a00ee5e2a2842400,
0x4c3784c002f93f20250023114517882a0d2d2bb3814005c364464a7429b1842085043772,
0x1d898010721ce3693289378540065096e40b030c7218e0fa8cc0111441c877dce8bc1343,
0x1006446d46aca0f74f2e3b5619ecfba3427d1352304e70900019b6130a947677e974b112,
0x6f08c00a3b3bf4ba58890ec4600a4609ce190006446d4051ec14004084860448e4912364,
0x65096e40b030c7218e0fa914660088a20243bee745e6fa1a61bc110008e02439c6d26512,
0x46c3962512288c019ecfba0150e58abc90115c364944205001a8d5d0ca0f67d0c8336c23,
0x7084800f5974c5be128f47c60448e4937091b2081180a11b51ab28a7971dab00500170a5,
0x13299957a0a000521d4f2d86b14cfd94934c211563f74e229307130000316d90123119,
0xc60a49999a60a1f8e90de719ed8a104c01074da54e0c8c43e5d2f463416d5b3753b11c29,
0xac7a401359e79229c74399bb44a418f05b70cca1ae1f08102b8c71327c7a559f85af41c,
0x803e82150024488398f021020800004050f88c5b64048984a2ae1974cc782d94bd4961e,
0x6c92836420e002de2cb202f1c1bc6b6570d4d09ecfa3718a8c2c00a406650d55c364958c,
0x220724964b9044beb84836406008f00c060012dc8391e0b2042c001811249640882d718e,
0x36380b80042291b00028021d025e2d89008004a415abd267b3ee8041e82a0cdb0580630,
0x2254522d45c581b24a43a300ce802d23181007d040a00d26ac4606003a14c42066dae41b,
0x9cc2b52e98be26af34580c4e2112472491e8f8800b2a1f05d22d5add60b8eda900c0018,
0x1781b24e80d9080c0094ca87c211205d22d5add60b8eda902000010143e2316d90122612,
0x6294c0a00056d2653b299418a1100405faa30780271678082800b8b056db24a439b2788c,
0xb2019a8d5941ee9e5c0cbb5619ecfba343b63e83c22ca12db81631c807d4860ce824a098,
0x4050f88c5b6404898482730ad4ba62f89a80e3b2018472482045820304402a44487a,
0xd8ea81000cf67dd0e60a8336d722f89520d95c351aba1941eea27d0517023017e9764206,
0x6a2e1b24a5301801a4d5ac34bacdc118b9286aae14ba63969f5c514793aa45457ebf61a9,
0x4a03b3b8aa5bbc1e0015028ba4d90bf416006cb5e894a060771a09001e810e6035b84951,
0x5c35342d23dd44fa0f0ce0ab822355f08233b703c000cdb5c867801a8d1560b27b23201f,
0xc135ce2b86a34aa264364f2d02f3583b25930db6f31226818542ac42858019ecfba1cc09,
0x69546f06c9e35ed17c179ac8300c95c03798ca068200cc9836fe665cabca254478340144,
0x6b8268f4a289c5c48f912149c5908546a4072b5ed5e6603000d8549e2bcd6d05604000d4,
0x38b8a192257964cc07bd81c00064e588428107e9356b0d2eb370463524915060b0357072,
0x680171576bd28cd81bdb44280d00351715b6b826946b9e3a349abd2eb37046392491506,
0xf9e1880ec532dde67a5e580e00351aefa0f0069356b0231a8d73c8308a18af06b48c57d,
0x39eea287492281b9ecfba1cc095c348c5a13e83eb819066d81772653209eaa49a53218e,
0xcfba1cc090aae019b66a3486ba1b9182a20fc01f465905513c1411379d2029b03802c481,
0x98be26a038ec80611c920800b660c1100c9f4b01c4224b154410d4742e012020001c119e,
0x7c4d40720184704005b300a532a1f086c5586a80400010143e2316d9012261209cc2b52e,
0x187c462db20244c24139856a5d31
]

private def chunks_3 : List Nat := List.flatten [ch_3_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 3 9 511 31 388 67 0x800000000002ed000000000005da000000000001bc00000000000400010000000000000000000800004004800000000008000040400000000008800088c00002c400000000000000000000000000000000640000000000000000000000024000000000024000200000001045000200c008e0000000000000000000000000000000020000000000000000000000000002000000010000000010000004620011428442000000000040000000000000001000400000000000000000080000000808000080000808024000000000080000000800028880002580004002060200000000004400051c5800000000800a280000000080820082002081010012719000000002400000484080000000000080800000b9a0c2802011c0338021000000000099999999900010014013b3bb31330001000040b33932a3300000000266464400000000041040401040410404bbabab00000000008800000800a0022000882080049d8cd9dc8d480000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000001411000010110410001042400084620242424040000808080880080404000000020000000804040800088080002088208048a0a480242020c0002880002080208000c004800c04c4c000c4c0c06ffde350510a0ded5d36cf
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 137, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x840df38587ace0d910b9cb1e88a25f73e6acb414b43011fb2e0025aa481e0d279cb400baaec0bb2c,
0xba9ee7ab0ac0416cc000cb1e8972658a25f76dcf9aab31aa5a052d0c047ecbc0096d9d6a5db80e2f,
0x37c1d8f6b3030b79fb310026c68b2e82a318d603126308dda737ce18120853302cbe448365c7a2da,
0x4210a96afb0526a9b9cf7b2e0cc400c0816921eecc66abd5cfcc4003d8149686a42a35124458de77,
0x8425c679ea822309d0498d60acc800baaeccc58561cd334c008365c679ea81b01947318223012635,
0x7ae6e2109205292ccc00cca0d971e8ba8d37a89227a6a9bb01945cf7aee0985ee92016cc80061587,
0x81b3134e6ccc20c34c005154838c699df310033134e74830d30031ec7f26c9f20ca3200025b676d8,
0xacdcf2dee29f807cd4007a82ec06ca0b1cf96ae0053340020d1a49d67a7781b31002448365c679e8,
0x526abd5cfcd40067a43cd2709d2d07960a8d416126308de0837c89cd4149aaf573f360025a1aaad,
0x985e87bb36843357a82ec06ca0582c96a4e051cfbd735002709d2d07960a8d41612637938df22735,
0x1263069e08c0b369c2d005adbc28297bacb9725f1a87cab7350002eb6c16c05ea1fa5ccd8007b665,
0x48d30021082d6fcd400cd72c7a25c8420dcbcdf8dc4910a35b2d0acbc00cc640cd66c82a318d603,
0x90e77cd270778bc30a3bb41e59849605adbc2829822308dacb122041aa7f5aaad73d52734d8aba93,
0x7a9f19c2d090de5561cf9aaad0525a1ab2f000d3cbd455214e38c9bcc64028a35cd65c679e87ba06,
0x69d4e56e032e66c9d0891f9ea912651a5ed9f4d30025c67b2f91d4956e048d9cb9b60873d64cbc00,
0x5320b8c635810a269d4e220822e67e2080034f2f8418792d4c5920b8c63573e6d810a212637ab5cb,
0x7aa5c208005214e3a0968ee7c30b37000df226b376cb79967e7a8f89bb0105814977340006ab2e0d,
0x3317a332cb0d30025634e0f430a41c6308de6c9d337227341a8b996a7e220f89b9a705208c0482,
0x340d300082278ec538e18dc4929235829089b274b2c929aa6e7ae657a8d356e47525ec73e0bb8082,
0x8ba737a9eb9a66ec05e50525a56f000b244835cf9473200163979eb7b669901e583331562749cd5b,
0x9b73672ed00525a4455e44e35cd60acd000cca5c9961097e2873e7383d637b60c90332000d383e74,
0x7a9f19c20690de5bdd5873c29bb88200302cda70b41e505b0a7b9f156f380025c8425f8a26273e6a,
0x9dc2981af7cc80020b329b20f58e5e77a0c90244cd3388419e822308d849122358ea04828205aa7b,
0x797323b256cbc9b81a779fcbc30a3b0fedb0a6cb07aad73d52734d8aba9304b3200176979cf77aee,
0x8d60f82945cd65c67b327b4968ee5e308ec9df2f8188200338822308d8488ea045a9ea7c670b4243,
0x3317a14bbb2e70a5e5b52fb041f190dcfbe6f542a358223012732000825695d9c60c90244288e8,
0x8d9e59c2047a949cd000ccb345614b7960c9cb3200243945f1ce4005915882230794498d67282b34,
0x8d5f1040498c2f58233200270aadea19afbcec00795ec9c2e042a35124458c27f09f3a0016456208,
0x9846c911009aa6ecca108364b591cfce80067b3973f3222f34cc5e88194bbb33acec29be6fbb510a,
0x73e6d810498dde56715b28ce295955ab4e78e8c37862e97a0fcf0001b0a08eb3b001f02523a9965e,
0x8c63581049116308de083854cab60630e3d9dc1dcf8009ce0f83163cf4008420d5914c92e0b8c635,
0xbb26cb6a0a8c6350bdee810498c208c0946c29cdae1e50a6deb5010ce8009ab3d4026c83e0c52e0a,
0x7c26c83e0c61c820033c67b39cf9cfcd3317a33a83ca48c26c821f0416488b9ee402f5ce800ce94b,
0x39e3a7873a114e33a24050ded80e6cce8009de7c814209b2719cf33ce80020b3b9133a972658420d,
0x968e8c29115389157a038be318d19c37441a4b360014c56d8782e318d5de810498dd9c28ce295955,
0xa40857acba6513cb800cd95a52d63cbb309d0922107ea4b010532e001de7b66ccda05b427705814,
0x9132e7c1e18ea3d9b03c122568c2ad3983a111455818180cb973679cb680ab83602ddec2adbb5901,
0x9c6749cc92ccc841fa92c0414cd80081e308d8f180d4ecc0007c1e18ea6c3ba3081cee0033a83640,
0xcc26c9c6747ae699b9ea7955bc060d7a2440525a0b82cb2b3a0025f8a26273e6a9b5cbcb8eecc26c,
0x40a1b9082001de8167acf000cf338ce0005924b73e6a9b5cbcbb2e0020d7a240911edcb33c000ee,
0x7a240911eece1f07863a9b30a122308dc3605b3c52d63bb203386349582e9c2820dc3a79606ae59c,
0x95a5f8a03c9a9cf6980052d6338656738e6ab554315a60019869b2020a5b675a984336ceb02cba0d,
0x334cb0da5fadb0a40da6001de8173c9dc362470acb800ced9d909a677a05cf2770d8e8c29547b8e6,
0xad8cd0a2cacb8006999b6a0a1cba4a52d6380e3173a6a82a0b0f256bd94653ead0e8292e6ca9e5e8,
0x8c23769a2b9be7573a6a0f256ab43a31554399cc6a32e69800795cb8a336002fe5e81028e32c28fe,
0xce8003edcdadb3800049122328d63a82d463edcdad8cd1d6ca670293b6cbab41ecb8007863a8f448,
0x9024469b1ec99b17ba5f8a1cf9a901578fecba30ce946ce08033632b28286980082e318d60428d9c,
0x1167cd00009aaad405a31acc42ea3db2e800773f00336bf9a65924b56dcf9a901c2b08041a60020d,
0x68d012574181742912cb44742000458327f9083673af4d08008ae6f73b41001e177a3a8f4a191021,
0xd14009296373b440024dbd1ced0c005914c61e0b8c63579e04126308deebbb5a738829cff40c7b26,
0xcd60a6764280dcea098a0db0abd10124c34b469205347002308d8498d73582a036774600206815a7,
0x529144b6d550a206680065d9a47997001274a556d24006b9af491ae00020078099fab3a6005d2000,
0xa25d318c00630b24b55f54cff700b6a274a0019a87cb6b55591b92d54d9a0031647b17c611e00147,
0x684002d063541445352d54000d29a149d294ad505400029cb22d15c2d000d274a684002d063151a1,
0x4a5880011e74f1265f15668bb3054254cb674c002d063685c013286a2524631804b5d30015c54d2d,
0x508b654000620b46edaea1b4a3046e872d5d28005094d86cbb452d5d280049d295d286001955b588,
0x9342d0d1ce7327f0e8e6112aead835a7c13b23488f42107e7eacf4a479d35431265f15668c12eda1,
0x5836b467f285d30030a68c16c9ad1c7b4066800245ee22a7797dde3890195ad15781405a5a38292,
0x7c1e8f59a00341d1345d1b478c635124a38dd9a245ee97dd393743739015814f811a780d5054000,
0xb441496a92078190d0859e5a735a039bd500030a68c16b44a11b63a74c007ba5f24d01ab6d10525a,
0x2475255b8123672e08bad8779d9a00210c09a66674283640911509a9d37b99a8d65fcd493406ad,
0x3aee0d1c00785e26c74200248699f1c2a088c0488e9e1789b174c00669eec2a088c2363ca0453da6,
0x2823066e080db02d1e560e8e75196181234a0a790de06ae58704205bfb4172ead68cbad2c000f046,
0x902d1cdafe04275bc20c74c00822308d8f28114fd3400c0816b4736bfb080434c001f190f428e848,
0xf256830e752d4682a318134c002fec2010d2c00b674dc0816921a66980074f4b66b4dc0b4c059ee,
0xd32083be3069800c0b0a0583e8c036d2dcb68f4c042c70a74e819df9eb4c00187bb5e7d38009ba75,
0xd06803aa56ab4e62e5452800058f443aa56ab4e631554d3000c79b1c99d3001d391339699f1d0a3a,
0xc9b27ca321ca72a48722481bc280007873b8ea3d9134ccc74f001f1d0a3a8f4a0911d3d320c77a6f,
0x902f08319a002fe56dee9024804275bc20c540007c1e99c1e45425c679a9699996a0a066b4fc7b1f,
0x836d9d3c008434d67afe00150795ec66675669ee69a44831878434d6799a0007d4425ab441469800,
0xa750c2816042c7d3c00842febed99797500014bd3e1067ad9822300525a1263542b4f0030a61c16,
0xe8e751961604ba73280ab9df2f187d3c00669d3d3da6cede56a34bbfb0a668009134f830799d6ca,
0x922063b1cd66eb1358742fe9dada59360399ff520006c1223ad4400c2b4b7959968de28e83c95aad,
0x52e0ad49a8d4e3a8f74cd300030ead3b154730bfac753000ef3ca3a30de2ab5a30f5e5d2d735e955,
0x30de2ab5a30f5e5d2d7a556483687473677adab10e4bf964a0003538ea800f256ab4e62e545d4800,
0x97a27985ce9aa6d72900669f174f4f8419e90e088c236126328d7519134c83069d499b6a0ef3ca3a,
0x66800731ce3699b3b0e8ab4c58ec330d67b9fe9d2f032ab8da000748167b308bcac8da000a096e65,
0x74e43126328d4488ea0a78820515a37aa707959a97a27738da9a99a001e777a7b81b34bddcf0a6ca,
0x406d912dd83352001f178b0a68f4bcdb4f0023a8f43c316add30008425c679a97c6088c20c90244,
0xd303c958c262aada0101c2b4bcd99968ce72e946d4800d3e5c9965f79d01b2b0a0a74b05b36b8da3,
0x1f14065fd5400c2b4b0583e8c336b8c36664109e8e7ae605518378d1a7813540026a9b7528ea3d,
0xd3e5c1b644b620cd2c008ea3dd50c2d50009bb4304016b8f560003c9583ad570ad526905810b8f54,
0x25e89dced3c0005810b8ee30019ac0b4b74f559ab56d2c00d4b56d570ad2c16b8c109a73668f54,
0xc7874c7f27ca321ca722ca8da00261c09ed90210831a9d50009aa6ed3ded90248832e36a70284352,
0x481bc480008425c679a97c6088c20c90244126328d5ed3f4488ea0a97a2778820515cc68cfa36ab6,
0x90248836e3bc520001ed3f65b89dbc517358d5211ff220020a80e316f0003e9ccad9210032a48722,
0x4859b1d3210020c96d9d6a5de8160d9dd4c1163582f1f0031ec7f26c9da3ca336c87294819e69f22,
0xd50dad5721d3ded90248c7ee39a520368009b520c7e407b4fd8ee5b97a271be328d4c582aad514ec,
0x8320db634e0bb27002409102ebb7452467fc9c0089f4f9b5cac88007ade49a5200015a57671d2f52,
0xb2c36ca1ea1fa5cc7c00665a3b32ed26b459727a78b28001f1d565c97e28d0f4673c160d99925727,
0x3be3a78b1f0031f8419a679a953a088c20a8d44966800c0b27c29d30431f779db912ab0b02e0e230,
0x62b55341d3c299968ddb042ababecc0e237381463023a0f0e7958da002109719e7c5ea82230665a3,
0x1068366afe24f0a66800665a81f09d6a59a000dac89e4482699b670d11e766a2b739609d9ccc7f02,
0x7b74fc8b2157721002718b32272a6d9c120739609d9cc0525a976b8c002c0b6448ca3505826a483c,
0x912fa833280025b9965ed3f229aa6d7b95d5e0149694992d6444a3572e0b6659e24c85a4b270030a,
0xa487c24d99ca4009aa6db2814969e40a578cd999b3c93ab6920d085679a78168280f358d41f8f41e,
0xc4997c561f2db463046eb54b60015c54ce5d1800d3aeb0a42ebeb2a00270ae02c9102d8ca0c099a9,
0x2db153946e87130b54b6001882d1bba1969452a16e1ef620005094d394aa65ce50015c54caad1800,
0xabab60d69f04ec8d223d0841f9fab3016986211e2d8b418f46395c013127a258c3fcaa57d3000312,
0x7f4a9fab347805a60b62d063d18e57004c49e89630ff2a95f18c00caa0d245ee912779fc447783a,
0xc203cd56f8d73a1242d8dce04c20c28a440b2eb245ee9de7f7783a112aead835a7c13b23488f421,
0x30205a48c872779ded9372873b435818a0525a733297915d5e3366649395a920d085679a781682,
0x6a5a882230290a0000a036b0118e4ad115a9b5ca18c00668638419e6a6088c236126358120a5a863,
0x6a60d912fc0b0aa0020f2062e482760525a977000b24405a488365c945ee73edc2a8008431fbf99e,
0x96d9d6a5202d20d92d4c591cf82e318d603126309d87705355976dc058b600244bf02c2d000614aa,
0x790da001e933e2e2d8009195a521ca9b670738a02a8b683c818b9209d814d565dc0016342dc2a800,
0x532ff7b20bcea318d60411e92ab41f8ec3504e9f4c0007846a8eaad0f0ff000048adf03940055e2e,
0x7a5f09c0da729ce9aa750525a97416920ff74d888425c7c5507b0ff003554c25c541ec6200083573,
0x5a489d550622dccd9e85ccff0021067a088c236124a48d6046a10abf9687c4ef8e9e868de254000,
0xab9a882c1953146a020d272d602808a65500020f20515910e53fe658b9ce9aa6db29000525a975ca,
0xa4aad270dc07819552807300aaba990218c0033833588001e18ea3dd303c95954ab43a399cc07e35,
0xbd829b29978d60b531ee97e286318c00047ab41f07a3d65c008ca3582d4653cfb3fa3b6219927e56,
0x6a5e97c270842427295773a6a0525a974169215074f556320d4c14c9d60b8d6078c0492a800912d6,
0x25b675a979eca1de301263582d4c53e0d7ba443fa5f8a048cba3a6641e27ead3fc002a8ff96d9d,
0x1de301263582d4c836441223a030ff74de177a719ee0563000d54ff3fc0083c819c6ca456441e530,
0x35e7f69c009aa6d0525a974169219a4c18c6a61063000791ca96c0483d9a0013096d9d6a5e77b6ca,
0x81e058c236544498d6037320b53146836441223a0827b779d37b8fb97eae4447c070095a999a4c91,
0x92d4c591cf82e35bb4498c0778ac00902488341692d4c591cf82e35b48498c0776ec007b642d05ce,
0x244b2d15432716ec0096d9d6a5e7841bb7b64273a2b8364469e5ab7c1469c0069c2c9c1e469c00,
0x482709d82c0525dce70005a4873eedb71eeb5400911bb4542c9c27166aa10020d1e64b592ed73e86,
0xc019abfe700525a28286972d52a8009be71738e5c000066a702da2c73a2e9d920bfc001ee2e9bde4,
0x8c237b30363814c8365c679df78a069e9a7000d07aa5f34000b4adc0418c000aa631a783c81a8479,
0x738d00b199b7ca18eb551b5a32800083c81a86ff2da2cc05ced562e481d376eab34199b71a363038,
0x78642b45d373b55b7da7003015686d7b5a390b5573adf69c0066a699c0a069e5b6a5207a642c06d8,
0x83640910488e820a1a42739578167b779d37ba5f8a1cf69c2c446d1280007b5f056a86001a77c1e9,
0x15a54150001e777aca1de301223a081e19ee71d15a7000a0c020f96d9d6a6078c2101263582d4c,
0x7a6d1cd95b57a0d900fece8ff7b946bda280a588b28ff0015079eca1de301263582d4c835a791150,
0x82d4c540003fd5079eca1de301263582d4c836409128669dd33fc00569577c24274d5054000d5701,
0x531645ce0b8d73612637666d138b55ab5d368de18ea3d2e8a19101da01a7000770a630b2c498d60d,
0x3fc007863a8f74c0f256552ad0e844730e602eae6a0a1b4736578a33a4cd8ca99ad8080ce77b5400,
0x96d9d6a6103fe5a542ca79d5a55df07a64269e0d90244b5ad574f557bad18a33657b3a334fe51b38,
0x9e4ba69c008354c5917382e35cd84911637664e2ab550995ec74cc31c63d9f01d540007a5a754000,
0x9719eb675569de8819a3b71e277e3a0fa309e83654000531645ce048be36cd99968edc389e20daad,
0x3fe0f205309be71b2915402449d5508425c67ad9ce6088c1f1291a83be3a789a372de85cc6300150,
0x122790a0f2a800665a3bf8ef8e9e228000525f14cf34665a33be3a788820008218caa2826a9b59a,
0x9d6d4040ef0015a55d00208aa7b9f1922f0bf8f9665f47a25bb2829206d4984102a80090ca0755f4,
0x2a8002a8ef90ca0755f40122796e0f010007c6fe525997de187ba48795e896e2e9c6ca4c1000a661,
0x2a8002a949c7cef9c55db420c910e80525a1223aa0c1e106ad2a800cfb3b910ef00218cc6449c751,
0xcd1e82a800011982a9a2c819928125010002a95a55cef4019d9b2152a8002aa5b675f7855499c5f8,
0x5216342a0a96a740531fb66fe5272c665e83fc0096d9d7da159b2737adf07d6de8b24328029766ca,
0x525a538488e8e807a83ab4413fc007de1897a6c9d092c7eadbf94f66531c814ecc46a422cb54000,
0x8c23612635810042a99a7932201000660aa290ff3bda27c100978aa000ff54149c7e74b420c82a44,
0x4bda35532678b1ed31500012c5513153df190dd568f2678b1ed30ff0019a793222a8008425c67a08,
0x6a00097a27985003fd4b42a0a96a750519a795e8756ca90c297ba48b501069c00541a6b659a001f1,
0x4c244394dab2a0d7a339bbdd9368006a25e69e0d48e44541a669c007d1f77e1e958d4bb450a96814,
0x922f0040ff001995415000163979f76a0004015053da628d9ace414976cf059d9935500011583c81,
0x8123692e43819ee922820d9500014c518da69e356a100541e57d1237a227986ca3fdd50a643b51ee,
0x911ee699a3285e28e99a0019a4cda6ce6d9764149764d05933002cf584146699a001f448e27679d5,
0x911509787d7e1e7bacda001004ce0f368e592d64764da0015066533858e566a4b591d94cc0083640,
0x38aad3fde797a27764da002ca0a42eb2eeb0641e8f5f1a01a330b26c78ff000ff36a6f55e0f8620c,
0xb2a0b8d5d90a4498de503882ecfeeb3fc0036a715755a83e168620c9119e5324b592048be3154199,
0xcfefabade9368003fdf07e1e990ad10525db3c16921d992e4e7b9330027156a15861e76794c92d64,
0xbe0e265f3fbeaeb7a533000da96d9d7d1994ce6f55e15861e76794c592ca82e350a4498def838997,
0x8355bbc755368009be71764e54cc0096d9d4ccff765f0908ff0026f55e1879d4cb2a0b8d42912637,
0xcbc9e5400096d9d77a059dcff000aa36a5c97e289893385a5b67615670ffcd9d5909f0a1a40922e3,
0xa686b2da20781977a806680089e8ea18369359a00336c815b3fe1683e0c972f77a829b42ee0525a,
0x856056899e9de8625a408ee0b8d41d54000858a283e0c8d6409119e812158be3638aad669d9bba5e,
0x85e0b8d54e126373a0e2958ff688967ac8dae59a002715755a3a2185324b592175419966a5b674ff,
0x7b9a3c99f2c79a70014c92d6485dd953945908ec958967ac8dae5a60027385730679635821853164,
0x855a967a650026c8b274497330b9a3bbf267671e8a1f299400cc1a68620d9024a69e5f8a1d96a400,
0xccc2eb2ad07a9e856ed50025f8a1d9b400085730679a68620d9124acb1e897e28765a60019966a65,
0x50155b54009cf3d85a0f972ee6a25e7d829bde650025b67665cdad59cd9a8559c6680069a6c8b274,
0x85e0a8d546124458c2379dc363865677c1d8ee7f68c9739d4fb54005316485e048bce29594e5153f,
0x83e5c679f6b5720b8d4ccbe173b14eb54007a1f7b2aeacb0297aafbb8c00666d57dda781a409214b,
0x2d59b22c9d2d07d9f5b8ef768f267cb1eb54007a9e8b28290ba44bee0dbdc0092d64766e300216,
0x8d54612637386563927777da3d55ee9014f0763b25eff0026c8b0924965668e4377dd99dd61392ff,
0x83d50002ffcdb01c4800972d085a2cc08007a2f79d2ea863010019949a5c67a06bfe0f8614b85e0a,
0x99400cf66583e409125ea1b3b68a6500100b8e429b1a2858ef6799a0015066a65b5702c4ae389e2c,
0x85cb980e8cb59a71114653f2da01cd28c0baba99022d5002739965b675f0689e13ba3a5803c39a56,
0x4019a9b1a2862d5858ef678040025b676427863a8f6153bad00f2566719e52df87caad0ea0d90244,
0x494ef0033b91332115999dd2577da33bc007c1a2cede19123d1141d9dcda0026a9b4043699854265,
0xaccb719ad4beef901df10b5a3b79e873410b36b29f81b0200ea60da001002526e3bf1ec8326665a3,
0x8620652e4a85e0a8d44928a308de083854636a613bda2cee44ce445765d89dd5477c1d8f5d737cc3,
0xab8083680085a0f9719e368ef8324493f3b441a2bf5f0766273680052e4a82a35b8c498c2083bc00,
0x911f87c945b59a7120448de1780e317a14653eec500a30ba705502937ddbb2eb306680a300a73699,
0xbacda0025b909f03a800660da96d9d7c21568a426719e784ee8ea3d840ea95ae3b40e60ea1883640,
0x54000c833b913323a800b8e109719e822308d88281082000da738cf3aa1683e5cd134f7d1f8861e7,
0xc833bce5d93a8a441630922087baf53a800984ea3a8006652568e4377de276677bf961b80e49589e,
0x9b1f03a800368e5739989b1f0400949ba3a96c825425c3a8da00126836446673bc81500019e81950,
0xc02650025e8ba0f984007e1e97d2702ab0055e1879eeb668003aa0f58e5e832447c33b689500022e,
0x3a9a23ba157863a58d606719e39a56862100f164b7c9f3b8009866566150540007a59a9c25c2aa16,
0x2aa10c015797e2898a15861e773d9c8ad4cbaeed82e350a449b4eddd0010c7b43c9b5568cda00198,
0xce897519d823ac154000532e856e0b8d5e7d54498c163630773b8003695096d9d7c0ee7a59a9c25c,
0x66800841507d1f6b30ee69e0d901500025f8a26273dd7666cc040ee836442d02eb735524e5657931,
0x9719e7d1f6666cc66a650424869d4cba15b8123679f5558d8c1dd500025db48140bad899400bfb1f,
0x1263079e07bb5600be659c2b80b9cc94265000aa0a6fabe02e446eb994009be2c2a9209a6709d950,
0x68b1e4972668e65001508559e842c15924b995cf540008620d568b49c0aab04005316485e0b8d548,
0x58ed30026c9d1ed2d2c10014c5924b82e3573c498dd994f948538e8994ff77a6c9f0968ec213fc00,
0x22400116770763b8f43d04c20ace7e01a9b02011ad2d600199995a37cad5002103fe0d902c1cc218,
0x8ec96b002d96814226d82240037875b02fd000493c632b0075b58008c237220df226d68c8de1d6c0,
0x9d1eb7da6e7d643b572073dea76f345495e6a1f7819e8761cd520b4b36d68c088922fd8c8459dc1d,
0x73cd30010c54210cd8d056e0d911bb0b1500025c7d9f5b79500025b67550662d39719e8566f9b22c,
0xced1ae42c0c69a26c009be6c9d1eb9a4d36652549ad5970d3003205416334ded9025c836105924b,
0x9024493ded689de26f3473cd300199b55f156d49bf9f67b26e812345915d24e56214e826e929dc14,
0x831e7912c0badf168f267cb1eb4c000b99abb6c0001f448e5c48c00660d385a0f9719e58d606a20c,
0x581d851955ce889001f6b32d86a1a792081042d269c00ba15b79df158d8c206d80021683e5c58da8,
0xbaeed7c608282302a8002266134d23666d39be2c2a9209a6709d99a69e5c8a12675d9bb30ee836a1,
0x90a50856057b640922c067aeb840a15320b8d449116309fc362a8001ee1683244b2e5c67ac09c029,
0x91a1783e0c902445162726dde26c00822fe8c1f1280d3001ce8b246860aa96f4f83caa001e72a99d,
0x27a563909b002185221782a35518498dce1958e49dddf68dee7c5ec9015e0763b25cee002e35322c,
0x26c008b26c9d12566ad5b409e001269719e34c9b81aff9b8ee9c62c9b12590da3765d777d52b8277,
0x20ee000330c6b92a8008559e840ff69a185689e001992a9989949b96d9d27a1567a103fda98615a,
0x8cacb5189ca68aa9dcee080ff260429fab32e523002308dc8837e7eaccb93fc008ea3d0e80aad299,
0xb5a30bf6323fc210823d3fc003a52367a43765524fdcdb5a30bf6323fc210823d48c008373a28e40,
0x7a148bb0f63fc9e002e3b40d0cd9f77a1f557948b36ec3d923670ff938882623048c0076552761cd,
0xbedd73fc0096d9d27a718b26c9d1db7af339a66e0b82c24884959238431f9719e7d9f556d5e90df7,
0xcd88b19aab22c008431f9719e822308d849292358114953de83fd485393148c004210ab2f31cb339,
0xcc6440b2cb422318d44928a379612c5193e8119c66c005214e51731910ec4c4969588d0b15eae6cb,
0x9a6437b19b0024483739bedd73fc0022d9bbb32c9120d3ff398d5d712637becdf0a466aac8b001f7,
0x9b27448ee3b40d07a08b430a41c637cdc998d4ff0b1bb834459f1df66ef973e43a212522c00cd9d7,
0x1995a198003bf34831cf93c99001e8862ea52246bb32c7aa0a8d4ff126370a46637eab198009c62c,
0x3688926c6673a2c91a1822df4972105924b73c040025b89e0f22c00663202788b85a0f9719e26618,
0x9aa6d8014552f367f55b556e1d55d8896427b648bc41018c0000402886248a72bc6f23c772518c04,
0x18c662261097226748630016492ee373dd59cc89000e58b06600213972108594c5924b98a17ce9cf,
0x8ee833a19f77855a0699a6c1c016b726400198898408b755d267b34765cf9cc890024790df122c00,
0x641ea009b00219822305825e58eee12635711f87f429b5ee1831c1576f8be8488e81e082ad0f441,
0xa8a40031345c506084fa028131c9e0025e58eee7e1fd0a6e1b9ade70410922f8be9ed105a2ab5de,
0x4722a8f23f870e5000da178506c1aa6b11f368006097b7f05c435b96d91f366bd36800710fca66b6,
0xef6a9ac47db01705e608ff0005013d823bc000cc248ec0b290e536a99a8c1108ab63680074211,
0x106ad0649e6899f416482523a7881e910ff9e03336a3b07c9b000ff742114723c1404f559624a8ff,
0x765cf9aa6d72d5b7c4995320485e2f8c63426e0fcf563b5dfd2640026e00976e67f557522e97e263,
0x85f3a82e318d5cf9b6041263772d9c56d5538a56271d8582a9801f8b99487f4990008b679d5cd215,
0xa6e9d16c22ad91c002108596492ee68964273e6d7d5ed921cbbc410b849b00099842165316492ee3,
0x515d5461982230b12ee124480fe328d63a8ec29082f8a141e154c2ab67b10424a0ce8a3e8a7e834,
0x909f0470007f49b22d9eb5f348560c73e6a9b625909cb7d1f57c1ed9215bb8650bc5ea0425d7aee6,
0xb5f34831cf9aa6d8964217e5d72df57b648b22f1040630024692a0f896427c1230011c58e4683e25,
0x1b75568c8900216832d72640067a5c854d35321781236a38362240018c8984c99471237f49b22d9e,
0x47000789f28e99f0e896ae49b0006684dfd66499896427c1ed9225022610b9816b96c92863a0426e,
0xb6c3b0be779f022082b8be829494007c1ed902485384505ae5b24109bb5568c9ba90178ec210767c,
0xb96dd05829b6d1c002a4a79257863a8f680084551527c5ac459104a1129849400538558ee3d05e48,
0x92ee6b8e17cea0b8c63580204126379794538a5679dd87115575d1c68b1377917495f268df17b269,
0x26da27c9a37c55bb95d77b26905addb6c29264007c1ed7d648539a305ae5b249b0409b0021053164,
0x9bc8220800705f672acc26c0084dfd66499b391c67a5c34c8b53164b9ae385e048be0038a56979e7,
0x58e00558001992322489001d284c664940092e1022e2622c0066482705ca9c2cc669d792d1c00271,
0x592e385d6355d4883e00705d7b495bb30297e1f1b526368f3a27e5678a3a554e76600097210b8e62,
0x9599f7c9db9733a554e78e8c4302b718c008be37810498d59e82d560009955998840d3678990014c,
0x6ec2c2080018c8b49599224992091c9b1d756d587662e3a9eb9ba744059a68ef1531ed521563893e,
0x1b63a2640055c9b9ccea67ec1498890025c8420d9024497e28b41338b963705d7b31ca9cceab0674,
0x1c796a5d496d105a4e766cf73a6c9d11c470000b82cbbc9f1aead49400185009aad10b11c000a1,
0x766e24cc0055e2e58dc126df6b526cb30297d6dcb4865498008420d902447b9a32651c8b9f222489,
0x26ab3dd990c93216924f8004ce6c26dce9c6cf7a5f8766d190c16921ee26c007c1f59c643705f6,
0x678d38192671e5a9749b4f99868e4377dd99dd613925676258964ec208007b9f192016b66d10b198,
0xeaaead81b02064a65260003b0e6b626c00226e2706714026ebd41022400cd9d7b9c890019920889,
0xc4d176744f9de7b0ec3910e3b1580daba995fc4d498005c98629d9d00256a48dc09aa73609b9de7f,
0x9254a8761f6d535002eca9c290caf6abab606c08192994d4007a935b114bbb10a0a6f6498ec67e59,
0x736584994fb64754f42c440488eac40827b4d49b95a593b126002839fd353c59fc4d1713d7229dc0,
0x243765d59b133226088c236126328d604499c175ee2224009c672185009aa6e72ee254810921d8,
0x9ba7490dea73ee4b88142240071e5a974897b9f19201649ae4704109ba719d50022400795ec9a526,
0x4ce6c755f48a133001207c1eb9a6739d150b05330019e972067a08955e2e705f47da6c3aa737d5eb,
0xcdaf5042e24f400705359b13d0b07c9c2e2cd9500026a9b500cdb014f400729ce9b535001578b963
]

private def ch_4_1 : List Nat := [
0x22400208898420d902444ced071e5a975e87b9509c510bd93dc026db2829208009b13d9c9009b87c,
0x2265c8a2104cc007a1e5b28294ce1022489002d490c10921ee4cc0083640911ee93816042e4b8911,
0x21083640911ee4f59968d1c2651c001335413d9c53d0025cb421069800755ce4d66a9b67140275,
0x541c175ee2540009c6724026e796f5b8810540006653e6624368dd977d619dd2c39256962593b13d,
0x7b9f149a4805ae4704109ba71401500013d4ce6c541ee7c52692016b91c10426e9c5004f40090dd9,
0x1337a26c542437652c705d7b892c002719c8614026e79552b892c042489605d4c6c4579ea4b000,
0x2091c8ba6f7ddc197210836408a1ed75e6c755cab3082001c796a5d699f74719e8193d4b19934d1c,
0x14e8162d48151fa2de9badc094b0008ea8011a560649c0eaaaad53a4b000971a68416398a0047000,
0x45d2c5794f7715682d28382355204714e3dacc1f4a00028f3a3a6328d5469dc338ed3b4b02007852,
0x7b82e9c1a3729df266d10526e4a19f689eb184f8522f585c9f9594653c9c4fca3502aa4a000c4df2,
0x9593300248b69054c400666d24a12c75e43ce5f17b26e0bad105128002ccb50294b00083640912fc,
0x72aa3c59fc4c55a6408136815edc61793b8721a5093d0022a932418393b00034362a54e8000f0e7,
0x503136a9ac1cd1f5f5b02a45e609400004d5ed7d7185e8713b500005edc61793b8721a5093f00020,
0x4ae6b5d5c969c0068950c4d7b60a1b7f05c4ae2d9ad7578da60005e6e1b31e950001437ea9c046b6,
0x4ed078ec3b9dc08a71fa2996541c004fe1c54d4229a1da71b6021078d681085070021b4edc6609fc,
0xab2ae0e43a9fda9001a641507698001705e609a800107c4daa6b19f47c948e9b078907001a75edc6,
0x9c24372ae9ba9cf585d8735314ea826a5a66d71345d310019f688949fc3b8ece56d4006a1a669800,
0x6cc7a5ed824ad895d50b4ac00922f23e1b500243755cf68af53e1a60031345d1700014b26e4d55ea,
0x915047d0007e8a6595f2002770ee3b8717d508c886a816e40014cad9154729a1aa7280020ad001b8,
0xa7008838006a2f57d6b56a4110c836a55f7002c5b08297d80017182719f486db97c808a71f500249,
0xbd5a63e3134ac5c7dd821412b00014b91eaba9f898d314c400414f89baea051eab921d0021b7c9b9,
0x7ba43699cf45d614add84ac0005131b91ca9c1ea4c4009b9b56d4007ba43756e973d61735319bae0,
0x1d87112fa72e4579fa14e3ace83e8c0369e9df13e8c5984a4c4006799b81a15b51f64c66a9b9b5,
0x4c59b6e1b31e922609895d5fc13d147262a9de3e0ee3b871310005c7d582142b50469c7e8a65999b,
0x625759dd147243b8ee3e8aa1c540009aa6e2d07c9c161bd5ca794f8ba9a24c7134c400b19f666c00,
0x4ee0e6a6ae21832a8da60004f6997b6e5c64eda6001a72a5a9aba930c9a6001b8541b3609227f04f,
0x698006a6ae21832a8df50026d9c0b46e400b91ea44670585ca43ae9ba9f84bd508764e735a6609c6,
0xada9c259fa50c6d002328e61e7dc006995067e1d2523a93820735f569d7b7ca9c02277a043b8ed3f,
0xc4daa67da22523a8746d939b0735d47cd227d53b8cd1f671f7124470b63095a07392a39de7f0c808,
0x68a1d185f093ae4761cd439f53943b25a7750c087ea9c1b4008ece5394004c4146a2e47e12f439a6,
0x46936980045d9f688948ea1d394209383b0cc968c9d873543125fa9f29c04408ab9310006d45d9f,
0x8cdf7124470b656ad8e425a7c50c087ea9c6c00069d7b7ca9c022814fe3b0ec338ca7c1260e00031,
0x451c978e2a8fa228807a0021d1864ebd6e4735a8439332663a081a6aba0ec4daa6c19f751f34893b,
0x2b61bb912f2863a7c820a7008a061a511474107a00031045a6a449c838006e1b31e922609895d5fc,
0x66db9729e5ba4b41f2ea5846d8199c4c60e1ea1d6c24e7606d001a21eb136a05cbd582718507d2b5,
0x661a377e773a4e4116568d54f1063778a3a0f87a0015758dc18660f8025d4a1e84ae0d90244bf1ee,
0x1d990df15066eb90104a0006653e34d9851a431e9d92b4007a1e549a6d90dce75ee728400666cf,
0xb2aec738ad002409220d0599e818ad7a0a14a2da7553573a6dbc089224004a2e2704109b95a40128,
0x496700a52b001e8754adb9c294bc004a1e82b42e9c029bd9c1b8ae44452b0019968c99496d14a000,
0x4ad317966d9c02c4ac00665a34a1259c01693adc75c29bd9310012b05a4e766e2706f64bd9968edc,
0x14d3e0004f2a677a6c3b8ec55504008ea3d11a561543aa6eae1353e0017f5c0a74c4008420d85a44,
0x675319e8bb50400401a2c4d17675315053ebedeab10538ea3d0f2561543aa6eae1353e0002e4fac4,
0x6a541b1198a6c11022770eeb609a923b19fc4d17135315040004e3b0280d9ed980006168b1345c53,
0x4fa6abd6088c0498c941bec2e1223a0827b676c418453688a100198a6c11022ae674007e1eaa9cd8,
0x519df9dce93925653c478d5e28e8418dd330faf51b4007a0a1754ad54ae2761cd7055a5512fb7810,
0x9d500224001992386082000828611c1b5c796a5d8014b85dfa225ee4ad9e90e06855d92859934da3,
0x7f91c975c78ba6f706c90526e9d9eb18c008062828416b25c10426f9c489470009224e7b8a10026e,
0x5a58e4d12e5108200326c791bc4d1746919461961b40000402886248a72b01310c44632086d74a13,
0x978f8001eec25a37b4617a22e97ac23e1ca796f5c8152c4d177169c7e9fb5396a3f63b308c8a044a,
0x461a0d34e96de059ddde689ca7a670460007a2c27d9cabef2014e3a12230820366df3c460007acf8,
0x6deae81a7a308bc50d1b00119695a0822307a03e8eac214dca6891a0034d3ca306de07464009798a,
0x9e8c2075432f2b5ab80ba642a111f6bed2b001e8736c27d9cabef2014e3a8f44811a309583681c3a,
0x4bd09742118fa238fdef4f8006fd8e6490942400746124763f4bc0014e3a0fa30a5c3681c3a6de06,
0xc823ab81ba64af4e192625754a92a0003681e7f6903ea5c3a39943332b60aa992bd374e19250400,
0x7169c7e9fb5a9184691b680e925e3b4ada272a70b092a81a056dc8200277076354f9418c2950fa7f,
0x6d19b79d1a002d47d9e8664d34b2d246000c8dc8c931c1b48290248834f89db09831f17b30e57952,
0x8ea7a3ae5636ea2392078d9468112a0002cc3de28ea7a3ae5609e36392045191b003096e9cf83261,
0x19e819187b11a185eb3e24897a6198d2a7a1e5b092a001a3664d377ef5b4a772411b9c1cac19e2,
0xb19e28e8458d6803ae56064e4acd46558e0504008ba767ad38002108364466ec67a2d20b8299c12b,
0xa71410025c67918819ec6e8617acf898d417a1e5b0918001a3664d3b49df772f59dd1b9c1ca0a706,
0x7781d30844aa9750001e026b5624008c2360fa3a8101e5a9faa7012026b55d400209c8521527e9c5,
0x175695b725ce98ee77778c29794e81e3680d75001750da828116a7ea9c710126263a8f67a11a56,
0xa12069ea827781d30a35812aaa30bc066b55040050643ce5ee7c6480b95e3e2eab7d7581a056dd41,
0x66b5208007a2c266ec57d9ca797205046114e3a8f5bab7dee7c648bcafb0fa3020846958360e844,
0x25e3bb7ef220b390b270729abc18538e83e11a30958360e844a12069ea827781d30a35812aaa30bc,
0x7157c624003e43e8c15e0da08695b74673c58d75001ca7a67050400505a3681ee7c5ec90248578f8,
0x6269c7e9fb5a94f505a2c4d177863a8f575922f43f919696088c0498d5094f91d7461c4ec82001c4,
0xc706d5bd8e425062bb094240053e844d91a4bcfe4240046323c931c1b48289a66721eb97e64c2462,
0xc4d17779092ba5c4a9ee90c82001fb5a96f418aec24ae0035178630a003612a7a5b60667b237ef24,
0x1b5097b9e868c820022897dc8424004ae622b80020a0f98563581eb83240911c4bd19ba71e77e9a2,
0x6d128184ae00309bd50546000ba9e868f06664992b800b24149aa6e4e0828420d9019b2bb23c931c,
0x558ba382b32b8001851878a3a9e8eb250db21aa246800b46d90b1180020d911b92d2fc728ae4607c,
0x2627b8ae67a436ea067acf898ef573da3666d277d2c9dddc4691b9c1cac19e28ea803ae5639d46,
0x77de29de7a0ecd8a569d04426ad92a001487ea9c710115f1cdab8089dc3bad87553f1f9c2ea7291b,
0x4f8007101150eb680cd16a9bd6b11f344001357b5f5c63461c4ef04170d100295a741109ab64f800,
0x4c0a8ed750001b910480723a50c009de7b0ee3b3953e3627a6a4c767cf13469c7e9435b0fc1d6b6,
0x46c614aae4b65e59c02c2b800c7e70729e5549cd4a93e5d543ab9a9044d8a552a0000850e9950c00,
0x972628411b0026a9b9387f5636d60f2ba109719e7ba06822308da436e84928232811eb3e1e873e63,
0x2193a658009c1b97a82c836d9648006c713c51176a1be4a9ba6e1226cf165f40083e619b1414a800,
0x9fc9467f1345c4f59982299d50001b9101c1123a7480095a9711d436f8000e8399fdb5002ae6a4fc,
0x6b494818d89fca60031345c4f59982298a60019e90e0673d52735960229c7e9be74a93a64d80b49b,
0x729e5b91d58420d1f244285617350e29aae3f1a67d4a6000086fa9ca4e997e8490b63026e072999f,
0x649eb6c713c511713da860984339b3c58a60026198d92648009c2ea729be0017d7c1058ba6198d92,
0x5194fa21cd202b875c00912d9835d50017577da37a0a67f45d8b9b1778a600163299be7aae479669,
0x70438ea560f071001c41a29976400b2dbb10a3062a08760008420db2c9a10a37670408c63581021,
0x8349ab2df2002770ee3b75d9e90dba73dd811632765605f0717367ba06b81d54f812820d93f13699,
0x8ea560f09d001cc7357c7d0006c71345ddbaadf281a771c43b8eeaf75dcc90dcf7357c1c4006799c,
0x1c14f1c40090dba73dd81149d8c9f4ae2af1d54f636048d8749e28269036c4d177653f1369907043,
0x1c00076ddc6c49d001d710a371c2351007000071772ab7ca069dc3b8ec9d836cb10a37102318d604,
0x9e827001eab91d50b0712b0138ed8d276ab7ca069dc7090dba73dd87d0458cab81d4700020d1c2cb,
0x558baacce01c4007f45d8ba6c729419c07068d99b31dc66aabb482e912c77560d10a307899e09e06,
0x6e50c2e00068d991c6d1756fe0bad21c40078a3aa01330f07183499910710019e34ed2519614b0b8,
0x6e9cf83d2a9b1487d2b8abc7553d8d811568d8749e28237c366904bc4d171569c7644d4fd2a002cb,
0xa003c06019acd92000421023710000b91d5796699c02c649eb276ab7ca069dc3b8ecb8834458ca43,
0x3440006818a05b90001e0827ba0607062b31062f8dd5641dc43f0bfa72b667dfa1d4f15b19a0023a,
0xa060431d9f75d3e3c607500d13f075ad8d1002308de071065641eb310dc402e9975c005b0d17ea9c,
0x41c00116328d440649e26e4d1066b31062f8dd564fa0741dc43f0bfa72b667dfa1d4f15b0d100278,
0x7c1059df0e5483b8edcd658e56a0d19113e8d4406e5073440011c2d9589b4f8006481e66a32acc47,
0x2779ec3b3913e8ee568d607396ac106376b53d2fd3d001a2c4d17541a841c0067a436ead4819cf,
0x542320ce3b395a86c1c42fe9ca656c6a9bd7cd22752418cdf74880069c4a151425b0001253e9f150,
0x1a74fdc4a72995b16c001aa6f5ac47d9a0019c4cc998e8204f53d002066999cab9332663a08281,
0x7c105285cd48a770ed3e8ece56a13d6596c8ea7a0f0940d086a8922001e2082819ee075b3136696c,
0x77c27000a609d631c5e84a9ea9c1be729e53aa0f3461083644bf1115490e4897d41c998199c09c00,
0xb6a1d3e269794a60019934ed21c755756d10b871001a31c5df1c4007b8279b5ca9cdfdba5e868c71,
0x53c758c8459dddf6c713c51177784fc5982610ce09c00299fd8ba6c3a9eb9a674795eab90a600163,
0x9e409220d67a061c5e8299ca9a66d9c0f87aae47552690dba73df49847dae09daac388c036a0a04,
0x84226991c829800791e79a6c51c471002259848200270b082e91059832421c400704827f8ae0511b,
0x715f1a71fa7ed6a41c007b5ee6d0d1002699b6707ae42832409102e0b2c5299e87b9b42b80046d09,
0x7c26e94014b25076799934e06b482eb475568ddf78a3a9e8488c03641c00c8dc870b24c706d549a3,
0x902447b82e94ac40526ac25cf41c007b5eb7c2409ba0c05250b102e43800346409220d83253908f8,
0x129696396d4d13e00206822309ec488e8204f4000b82cbb92a002c5b102e4880041de8b150e90a0c,
0x5b3094195e620fe5b0004f9e1d463a8f630a5d333903a57a7c334218cab60dd6c0016a4ce3a08281,
0x6dd334fa3a222050827b2200090a0f832409124d4a93d6956cb16c4053093ed06578fe356b635400,
0x354007b5f09216a418d50032072f1345dde549c57369c7e9fb355ed7adf0902489b96a832504f5a5,
0x14b25c2549c5a71fa7ec0f3564283e0c9024d4f891419e1d463a8f55ea5e7c3f84408690a6455,
0x941f009c003566a9b82c7ae4283e0c9024d3e50654b06579c5784fea72807e9fb1298e5b52f4d936,
0x1b46d00027199237f4821c4ae41d1b424a6c8e10c931c1b6267208868da06af1345dde4da4483242,
0x8c277822056dc88001b9102ab2800046f1f9c1e80a6c52200068c6d46ca067a308207100323c931c,
0x2200046d0941c007a9e89c2c50a4ae0010690c712232372324c717672dc2b09e7c81de2823512445,
0x756d20526e7b2fb0a670c0de94d8007b5f09230fbe88841df12b9a377c6d78a3a6783e8c2060da7a,
0x755990526a499cf5d97d001077c739c3d3e755360526a499cf5d96c001c85d9ec70a6eb24144f800,
0x3e6f4465a5682068223072e70a54498c9e91d720ae1de784239e823003394f9960011b679f1ce74d,
0x721a35d9cb7a1c2b088800088909ba7129c5b17dc8dfb1b724c7196899c85d9c2b241418a6ec3d4f,
0x46afa0a4a04680041596468ebab51a002f558533658002b9ea9c30c72cae0030f754615b0001b596,
0x7c70f754149aa6e7b2fb5d9cfb48299c30334823001ba5b0ae1c599b49a377de28ea77a00458d406,
0xa4880019934ed20ba70b44290526ec31ec220009120d830238965e98e6671339a708867a064697d,
0x5ad1a001e8b15220ba700526a794295d9cf90e0d1f2cb348007ba408360c678887a126b170c0ba70,
0x828101473742112bc4a150525356b0023c161a1af8af2bc0046b156b1afc58581cd791cc0012854,
0x1ad1395a328d4ab184e9cea9c6d277519fa814338ec9ccd693a64810c642732b60a0d48c0488e853,
0x2bc7300021541a1000af150af0023b8f43b08277542320cd7d0023e6852d295424b4005d978578ed,
0x27c6b959cc5f5a18ca3582f355189c39293a66770c6050ceb60a0d48c0488e853082811cdd08452d,
0x5bca38d60a1cc001cf062adc47329c5f5a18d5fa82d6a1cc0020a427b4ab000ab1869c6d309909fa,
0x55a3677278a08e00daf5388baacc730020d4ae40b2d6b770739860f7b6f46289f1aeb30e2373814f,
0x519613a4ba555dc382b31cc00220d2665a3bf9dfb482e9c2d10a4149aa6e1cd9e81a773a54f57a04,
0x424a6842437217672e6d9c02c2bc0046c737c4d2665a3265df78a3a67871a0048d1e3795a0639e77,
0x4ad2634a6d899cb348005d9c8899e87ba40b160c0ba70c30294ac00498a68982c9c1cb3480068cd2,
0xae460c392d5188e958470f235a0c414b400d34f28c1b7a5c368143a9fd2d002108364041dee4ac00,
0x7b176180ed2c6565ae770769906c448ea7f0da30a54f20c96fad50507adf2c40081a056dd6b0026e,
0x18a6e3e6487b6f483d192ad4f711fba70230013e7c5ee90248832537129c7e9fb5a94f3a4978ed2d,
0x18a6e524f9921fb2ae9c62427000279bd57545fd08c731b4af4acd2680b1426267217699dc2b2414,
0x73720275626183e0c901c27b6c90526ebd0f909c0046d9e7c6088d94981073001c8561c2b2414,
0x3319f308c89ecd2001c8561c272e6d9c2c9052e0c26f30b244185ed8330f999ea2c400592e6720af,
0x31d1a9f8a4000f13f63b34ab64842a67e99155190003f414988ed5d34ab64842a67e99154f200024,
0x3c9195397a1d4c78ed21290a40003b054339de9906c2aab8c7000e52900bab43c1063aa0c9067f13,
0x20eb631c00c4c55308c8a66810a80612ab15a58e2f934510ab001ed2ae5e98dc1544fa7129c7e80f,
0x16c82942b679c207359f554c23767ba742216c00a72957e8c7209e767d172acab000e52ad9f691cc,
0x8d6046e81479549b25eab10a4922f10fc3e3e23b8e951c302916e5ebb9e709c0041498574d22adc4,
0x2080016c73419fb5248200071bc5cb16c007f4af09c712c51b67ad7823348c236831cf9aa6d12632,
0x14c591fb73d9eb4a048d2360a0980026c3aa739d1ed7ae489a66e05082531647edcfb482e0a6c7,
0x3e4a60b02d8d6c7102ab068189f882000716c5ea76ca6aac2c0b635102c72ac007ed9e812088d8a4,
0x2982cb1c40aac1a0627e260007129c20920791cc9a66d9c276ae01403c9829149c7c6d721582adec,
0x4308c6deab069db9fa7c2c715479bd6bd1d03c0013c4a5294759d342c4001c4ab7d2b82ac007b0f9,
0x4185b068009da6c051e49a670b271f1b5c862558a700f2adec3e4988d4a6126300b244822c7115a5,
0x26d9cdca0680003ca4a701a67a048223603c0072189068005241a9b00f9b5e403c007b5eb92269,
0x5800f41d4c591c85581a73d99b492c380989a6ab7adec2740f001ca0a66c3aa747ae6e0b814b1c98,
0x7723aacc3a2eab4a0008290008b898208009a66d73d99b30e07b2ab68ddc09c0009c668ba6f70482,
0x1c8009b814b1c1e8ea3da004407cee2c4007b1f19b814b1ed10b8ab001f07ad85521f17e9a3a71e2,
0x8ea3d9e6800e8e7318dba8894521fa3d29c9f9c4022a55faae32096394ef6a9ac1c8765ed9051129,
0x67c942500073d99b48e29592c0a4e020a0783cab68db4770a4ace632e8b13e0726151818476001e2,
0x45cef31c0078a3a8f679a003a319553613a735c4aba9306cba00199b49a31c87200185b649e07a3a,
0x920947c47272cba31e78090338ec0b07cd2ad811a71fa5209e368720002a08a99a8dc4348003ff13,
0xbc4c79e0338eeb907c11a71fa5209e368ba000ee6e9eb98c4195aad064721c8007b1f156cee000f8,
0x72ed20a4ab2ac0098c4195aad064b17c5852509e68894001ba250bab49a34b029770b12c40072cba,
0xa70b172ef1046b90f4330eead9dcc7021e28f6ae319cd5547200199b48e29592c290e02c4007c55b,
0x53156812318d2361c8720006648c76001c109dca1da6a9cee90520783f0d1c8942adba7c185521fa,
0x51fab269c1ca081c45b8c23673dcb044498ca03ae43d0cc3bab67731c0878a3dab8c67355525000,
0xae43d0d4330eea29dc96022aaab82a16c002bc721c8001ccee2ae692c4006e9207c1eb9a66e61548,
0x320f167cc7002b626c339dcda001cd0a955aa8dd3c6a231c0031c0878a3dab8c6735552e80016c11,
0x31c000667e2e992788c70f63b394c8aa82aab9402e8003c4c8690c80025631cda092770ec438eeaa,
0x920112eaad0f43c8ee3a395e231c2aa8eaa088f1321a49fa7b2dc08adc0f002b1ad808500249ecc8,
0x1c6308d9cf9aa6d126328d60406814729cb5256883c9480ec9ba6d47eb0d6ea631029c7105b3e0f4,
0x16c0056d85380a418663b1d281c800912fc265286146116c0003d5758d837211b67876704b11ca08,
0x6b71345c5060872a71fa0194827850001c42a57b1c800b49a36d02920a0f16c451c9e28f41d0867c,
0x7f5631420703c0019a6f069c173c2720ad216c0055c7670427728ab16dcf72c1aab55b554e78e9e2,
0x140007c5ee90088832504d8230002322c0f84107531642be0b8c63572204126308df3a670e29585b,
0xbdec41c80022dc82be101ced71c60c73e6a9085f16c00902447b4d10ba70909e7b10290526ab2c7b,
0x9ea047894f08c008c27b0fa3a080940011b899c8220007a07273e4394dee9020c208009aa6d051e5,
0x89e0f2780067999b4a0608e0f832271402300225909ed7c05f9226e941eb08da377e773a4940da82,
0x140001420d832427c05f9b9eb08c6d68df17b17808c0066423678d308c0090050346c579c5000225,
0x539452c0a413812ab84e0029ca6468abaacadc3a8e805082812900090a537c10e940ae0ba705e1e5,
0x8d60acd423000821420f832409119b7b9ed4882e9c243051e5b81521ed10735a2778515f5a18d60a,
0xb24490a0c1380008de8b14721392b83640911ed0ba7090a520a5e583dcfb2d521edcd689de5f5a1,
0x9360f1380008c8b16d6456210138711cdec9b9c2052c908c00cd1cb49a6d9c19e70ac9052f3b81ed,
0x292b7b19b91a0009b6700b05b0015870ac90526a9b8f968ef372e707b42c9124283050002487b642,
0xa667aab01c1a00083e0c902447b51016dcb549cd7169c7edfa5a94e515062c1128d5b1a65de14468,
0x1a2425aded7c05f9026a9ba500b2707adcb5770c548b00a5cd716c579f207793d9dc94694450d8e4,
0x4187390a0c91110291e71ee6a4881403c00c19ab0b26ac4d17778d5290007c05f9b9eb3e5781cc00,
0xa2189229cac04c431118e5d03dc7198767f49e08d1b424a6c8c6d84324c70888984e140681c5a0,
0xd94fa0a041a0009719e7ba0668ddf9dc943a436a0a7a811e253c50002108065c6659e34c2300001,
0xc1de41f55d28888a1dde1be3b9f03b29000084208f48800355265a31cc0082b351c40081a77250e9,
0x2388351a9d81036a08830008d25ab9234001241d2223ba1c962980083240910501c63512473b442e,
0x8365c6796b20f5568ddf788949e83620c00b44680b9df77b0768de424c859595d29a32235a421eb9,
0x558e2959a36d1ed7c240832501ce5c679e28ea048d2360e837ae483000a4909ed7c05f902505818a,
0x124a4001fb7e96a2340008e5520c6d7210968d64629ee9005f8324220c0066483592e5b394cd55e7,
0xa088da62048296a14400291e1d463a8f67c0f2560840d11299290002369b2c0178ed4e035088d67c,
0x1c98a715ea0b05f57a4283240b2deec21d376dde146b7290e90eda5ae6060e6562503c8e8361b01c,
0x9dc940ec36ae6820e6568103c5aa0a80e35a28498dce11c800c8c6d80509c931c957367a1c854ac4,
0x2913d818729dc946283b0d9cfae682bb83995a040a56ab2e0a8d4471c8006799c1c63528ca400206,
0x22072001e71f6c41c800951cb5797879072909ed17e408365c7a082b130e4a85f0020c901ed689de,
0x8219e208009558a73c7d002e517c5f001f090a0c90072689de787518ea300f2560eab90dc3b8ca7c,
0x49222308de7c0d83b8eeb90e6560f047b2c2920b36d5708791a21bd4e6f28a3847dbb86f00210,
0x41b552ac008045195564720510005f1be5cb5ca61f8001f8718d6c41bde7779a21bc007a1eab10a6,
0x20c519120c90a507c051000721445f2acaf7b6428307e14400900ae29a0d970af0008bbc5cb2b800,
0x689037863aae43c9583a20c00807366295b72060836431f8006eb088433617c0013816b24109a66e,
0x7960c901ed7bb0820c008420d903367b55ec233a3f946ae4fb2c000971e57a15e5d978b11f07a5ba,
0x1f8005d901c20af7b4b0002014258a299c822c83000838047e90336629ed183081f800b94b097083,
0x42487b6f42c1f1d565c840b00030a8425c6e8a6832d72c0009a66e052c97047e20cb07973697210,
0x3fb3acba3051b38620808caca0a080002014270a3b9ee2c0002c08320c0005016922f47b4b1002c9,
0x2030a840828c2369719e6e8498d6047a13d82ac47796a7a5a21f8007ba5c8420d62a2873e6dcd95e,
0x8de7c53dde22a046927e81480ad815a6c06016b31c4006d48e0ca9e200001f810921ed20cb0b95d5,
0x28e379f14f22a0b8c67e81006a609c74a9eab8800c40600006016b3018001c6318d449220a31fca2,
0xacc7f179af6e0541317754d744521b71a4c17800178585d05e002117413788e3e8fdef1fc0012488,
0x518973eeb91c4000418c232487b9ed2465cbd0939587101a3582f3553d467e8978ecfba6c0bab855,
0xd871000917ba5c836cb26871cea0b8c6358104901a3020eb905437a7c060008e2029e0c4830014f,
0x9f0378c8882c0009719e77c682880024e5601a409220c8359e5ac718114f5189723ab9018008da82,
0xa929f9fc9c2aa9302c002c23bae4ba53d5638a0b95a350e4492227c318003b4c6accba0003b0fe30,
0x543f8c29b0de328d1fa28d6fa7e04018008eeb92e94f558e282e568c635acc3a0e6041263002c36,
0x20d1ce4402c00b96d17542ec1de77a5ccb295d5e02c17a6e019a3b70a283640b2c9a19cc677c0b,
0x180083473b39e76d3077c029be850001ed0ff0abd3550fc000426ed55b479ece02c506ea448303f,
0x9ba4804006001990183f90248830109a66ed55a31425c679e28e83c4cc3e95a305183a81234ae437,
0x8b591c80fc00801fd01a5e89dc701800145c7581c42c6c97047e08d8a0186d425c868c8b181ee,
0x810498c0ac6b69f378510001540d4f6360b8c635810498c1ada7cde054008043f7f83f0026e4e050,
0x53d4628e352729928175178000563b1454f518a38d48e270a002a9971008af0150033a82e318d58d,
0x19db1178007b88c9725faae0d24e5676ecb19c15581c4732b817b3a82e31636042b1ada7c7405400,
0x7ac5e001ed9b1ca506699c05b0b81517a5c181df28870b7015001a36c470778600020db2c9aaaddb,
0x7d14f1d6b81f8008a25f73c680001590248834a29719e1a1de179ec49a696ade40540068db179669,
0x1f9df1c27790248116328347190e0473df453eb81d415000606c640921de834719de43810458c9cf,
0xda301f8009a6707adea666cc3909d51aab558e01f800756e405599673369a670819eb9b1411a126,
0x9b0651f8009c1e43aa742800077de28e83c9587e8199e6720d266441f8009de7a1f9e49b1ed9203e,
0x548b53164558272e800261e47966c08ded92307194b10031f7a9a31f88b5316455827261e4c1edc,
0x7c6e47b0b19a4380007eb90b19a5eb9b09d506ab2ea1008c828c19e90dcf0e248cd0601c1df0e000,
0x79d41057551cda3b1c6726aab054000554cbb6c0558e082e350bec7aaeb876c67730515801500038,
0x6199c78ba6f7041a14014b243f28038972101a199054987926cc1ded92065018009a6cc7ae6c,
0x50438d547368ec719c9aaac15001857560d0b0b80e000261e49b0ea196dc405857560d0b0b46ec15,
0x665a3b70a218000c7dea7c599b31a3771e28eaab4cd46558e0144009721097c68664159a6cc7ae6c,
0xc5982610ce178009dc458c87553d8d55a042d47437c719e2486903b8ef1345c4b7653fa6c4d1c000,
0x52051b91850e1ec275d567a436eaab0b02e818b81793d181cf7d2b8abc700e00077c5ec4f1445c4f,
0x6814282c90fc150e0987926c3a86592051c7dea7c6dc01800b9185795ee08edc144009a5eb9b141,
0xa483aae43b0d632124210767c0500000402886248a72b01310c446303c061d9c755d63706001422e,
0x95a925183aae4358ca34124218119e1ce441141d9f0150016380065920508b81a0f256281eb0b244,
0x9d2048028261e060fc008ca3582d9e3760455679770e0066b30e000124211141d9f01d0026e0f133,
0x9e5dc38019acc5e000999101d836355320b144004003c4ce92519610d1560e01f07644ab4730b19e,
0x518e4958ebd1e441e9960500055a048c4411c692bd4db1c0005316461d568123138865a4adc36d2c,
0x836441c0009b27406900178001f1cf90c3f00023665a36d1e28ea3d0503f1459e179df81a7a9dc70,
0x61191619341e800a067d0369b71011adaaeae4247ae7710eaa3159a1584d5fc74001e82b429b5111,
0x10b1e15c6c8f0268004d1046fd0b1e1539ae1c2600003456a6dc42a57f1f80095aad064741d000,
0x726bf10c000f435a48b10007e9ec240ceb61d01169841a5a8310c74001c42a57f288001545462c9d,
0x269b66fd1f366bfaf4d2171ebbc443000984d24864074734740029ba585427443780bea4e2354c22,
0x7f043c4dac6a87847dbf0500013c7e649b99ee8178824066adadc3c10492a0d9f10dc42a4a21d09d,
0xfe6a17a0058d4b7e87022d87840828c23667ad4124428ca3580c29422cac35ba400f62c63b3947a
]

private def ch_4_2 : List Nat := [
0x1cad71bc42000662784e7f60c05ac8908597b4af08d9968c158e9e2054001d9c172ac8051ea796e2,
0x832442c23b1c8421be5c10800729e41989e10c009b1b4801fdb21c12784e0564290244058109b8a6,
0x1d89e13a007f416b20109b8ab109ed7c2402be0c08d9968e501ce5c055e28f415001a26d242778af,
0x9feb539c08a906f0030761c2917648b1c1610800801fd61c149726802e6e7ac0b001f10501400066,
0x12c4a5987000008046b51c8001ac7002011ad470002a4200c0ad470001a3b706b0a6c72ce74095b5,
0x74458ee3d108659205d04e9f2c4339a8509dc6f2548a9fc259d0861c1adc4d1715cc313e7e1ca9b,
0x8ea3d0fa308dc1d8d43610656a48e7519610e00b0025c97c9f95911912928354c55a0bcea318d604,
0x8ecb1a7c1305e4802c007c414795ea7f6e29d03f9a8ea40070000236640b1c1f1051a317640921e2,
0xb200b9b2007f4149726084111911878340b0000b1c25c982101f1119aa448354c82f3a8c6358101d,
0x8ec15920170de9f0540004e9f0d4339de7f254e768ea41ac720540068a6c76e009a01400043055c1,
0x9546558380940005810b1ecc101dcaac350025c9820d27e565329282f3a8c635096041241d11630,
0x2e699b67016e44c7cd066425056c8704a8040599340b001f168de28ea3d076350d5963ae56a48e7,
0x9227c096869a200c027205400095010d67268a0061e687782500300d0e000d4006d30ac020009400,
0x1725c0bb1c000ad6b23f1b50c82aa8c3800258ae8bf3f0c3ad425002699b6700b415ac2c801c10,
0x9516190963f69f67f055cc3321f1345c5730ce09deb30e1d22fea91c04cb20081be9b2284b9f838,
0x68c740020061e687f5e7b3873001a29b20061e68c1e0c78429be86f002869a2009be714026a0b700,
0xcda9f5e8642d70a05400054740e0731bc150003705e9f0dc00920380e0001cf001cc009aaadd54c4,
0xe00097260841119120d5315682f3a8c6358104911c1d1163095a3b8f59ca48370547c9aa6dd54b1,
0x65e328d5612c5cd0e23a0f04895a300e828ad838001e2d081e6c6adac7530f0412fe59a0d5426cd4,
0x9be6c9c7009a8385614c5cd306e91182e448d4470763dab5e230db10e0007a2ca0a481c320d91111,
0x9e6040e0007886f6c46f002c7b51111cc0053173559fd9be7130ead11c418d46f0024893b0a80066,
0x20b8119e1bc00c203805810b22e20fe6a1cc29b29e85306f8ea3d0f03e8c2ad0d81f8d60b0659e,
0xb0eca176400a60d1d07400157569001e000b530cb78109228617661569001d000abab650e300a073,
0x82e448d41d268005894a4a4980018f5dd2e21c00920ae04086001007c25e200009be714007a001e8,
0x812318d20c106920d0dd2128255424736b63e8314c6a321ca7701954b898435b6850d98f89d00111,
0x81231a08410d292288009a8781d08b5614c5587a801fdb22c32015d21a863f63b27a5e3949a67ad7,
0x5dc4b1329badc09024009baf5040ae00256a48a98c8340b5b5ad8ab00256a4834099b5ad8a900156,
0x6720d91099271ad3085568632a642604ab6024000f04724a3a8d59f03041c4cc53085555852a056f,
0xe09d0fd7659161b88ae1e07a402007f55d299028ec169224ea19cd27b4f3940995a922ac848199e,
0x9deb9ad83e06ccc9f80da65c44c487135c329c586a9ac8f1e380a3806c000fd52561cd818ab04800,
0x2981b0028627a5e3948404ac31d2ad562d7064c5375a4554907341b092b63e831a9c1b001b56a67f,
0x9107921000902480403e8eae27883f6c6ad1a81955e7d1a438000781ea007f480b215d06e4821816,
0x1e4004286a44244689b1830794c1e28e866b0eca516800e9cc1cc73002c8b51fd0a66f9c66cb2910,
0x6e83804aad064799107355d734286a7a14b68aca2041200084830109be719f873034730001e1223a,
0x1cc0019a719b130515cc2feb10e00055d731e1e86e90a52e009b300206ca06c0095a920d03006f08,
0xd3d9f210006e9b10e03f5d9581ee6c83244d453d574c20e0001ce6f4286a0e038001fd832c3b5de8,
0x5dc877813295c12001454c5fa1369b2640067da43320348545240000fd58818a60580c9227ba18c2,
0xc315821ad7a189e978e524313154c2315b9adc99710faa669b0a9faad8241d67b554565b4a57e58f,
0x32b79e899360faa76b60982a000b18ec120f0418ea837881b0e07a801fd202c8574e821073b0c74,
0xa185d298619c55d8009e3f63bd3ce50a99f3b256a4826372b63e9b50caa70a800c4c55308c59ec07,
0x9b10a8014b0c8000a9ba0d50a9b1a2801fd83244c4d171a94529848d453d8e8bc14ab75dc4c0a800,
0x3c6585e8fc1d6aead9430ee7702400c4d1715e7b6744f5c8a72954a1cc0052eec42829c3038001ba,
0x8d99e90c498ca3504a6a9b83f5dae25495804248735e88182a1d95a73832a1861b11980e2001cd9f,
0x64dd555dc382b302400819df9e82a00012658eb36e92048000f8368c012001ea9c1e50261020a30,
0x461870b2448340b0000b055f102423665a378a3a8f451678120a964530eb95956812318d29239e79,
0xb8b080430a84350c3110054001e0619ab4402c3fcd1d57a05b442ec79429b930c2ba100480008ed1,
0x288e953c12001e556de82b4290aa0d912f64402a002fb06e3565c2a003446d03fcd1e8b9eec79429,
0xb3c8524e92054004995b7b9e890248bc0ad834100a6d405400048159aa6d0a823665a361ddf81a77,
0xd100b4995b7b9e890248b6ae72b60d1e26e0a6d40400b0002302d8705a487b80b0026a9b50005599,
0xb26c54ac41e0ae840824f63090d98125cd50c73ab99f3f2d6054007b0eeb91ee920100480004815,
0x15cd15b0fe6d79415002067a1d516d107955eb9010920159aaca65e350a41bbda0d054007383f,
0x800b32241205423666d168c1b755280b86002c0056d497715681231104e082eb3b65189a819cb41b,
0xa6415c571606daf1617263d3c0a80074139a268d4f1e623d6e889f906c00128545094d2f8150000b,
0x2fe590a8000a9e1aecf1551c4a6415c571606daf1617263d3c0a8000ab532fe590a800aecf1961c4,
0x8ea370a440a0ea007820b289bac41c0ab0a05810b902a002002ce6cb901003a7e0142a2f5b1d4de1,
0x1ada30e00073e6a9b500cd95e56d13cea328d60d90244518b1374758ed1073692ce05fbd83c104ed,
0x8a02a6649fa48387383e2ced10b1d55260482e3102c0061f07836440ba7044029bd83e0026aab485,
0x74458ee3d1e1f00949667f1345c5730e7cacc4f5c99176898759ff00e2288e200a80002e5c98210,
0xb955b5256455b3a82e3527ce0126300aa6aab46b07e3b68cb13b837a7e4804c2a001ce0b02d9126c,
0x1e41e066302708e64b2d0c0519f810b200aa65c402154af34c0a80003457a65ad710de550510008b,
0x9fa990342a002002cc89b442a835d54402c4a1259aaf6b3d978ca3524e56400b18ee0b10292ab546,
0x9024473a6ab3d978ca3527e562c63b82e92ab5461ac19271a3cb5ee0c0d69a1ad7a4c5b4554059c4,
0x16d10cdaf65782928f3a8c8ad518cd32de8980689a89f958b1ab6b607a3a0e85f0002a52d870fa0d,
0xcea32518739aaca2c4cd32de8ada6027e56ab43a8e81e1cc001a1ce1f1ee9b0ae1e0730018783644,
0x7655d5a02d9e672100a85f800b31cc8b56d6473e6d72c0b0020d7564016d10cdaf657ae40a4a3,
0x679181cc616d0857b26e1cc009c7060b244c3e0c1cc00800b39c45f001cb9b5cf98164cd2106782a,
0xb22e505861689b4c4d1714e3a8f48a0741f08644ace7e16d101104c01429a63461ba1cc2c210025c,
0x6d1de7b2680840008707800b39b2e51746592021000217f4899ca6c0a46117648b44100b2c708400,
0x306e001ce1ce0b8d4490867157706801fd4482c91307b96fa074458ee3d0580c920299a67c3f5a2,
0xb3ae579c16920737b60b8d5a2bd049778341ba440b088c19507863a9e84408a9308400074458f67c,
0x1d315479bd6b878000521294d51d0f2edddaa07400066279fd13ae505873000219bd51801fd7125e,
0x1146e2c40c14e7e6adad1e26f225ec9a29f79c13b3878001fd80e05b39456d67f329c439aae74a98,
0x74a981d31547b16c5dbd6bf186b924c671a1d0001870a2288567b3a82c6b8c6351259707e448ee3d,
0x32fac3f0a8106f0c27e0a46bc1de797874c4d172e4525dd6964d27030006b60580db5515c4732ae,
0x148000585f920789c55d7f6ce0323582c6f066d7cb60cc3c0c0004965c1f9123b8f46e830fd2c634,
0x7f66f9c4891e8528c6358104907e308ee3d678b130f3a1adb17b037a7e4804c0c0020b1bc19b672d,
0xb92c47f66f22700042489b05d0840022d5b525560a82366564388e095a921cc219aa6dab434032e5,
0x6e8121d0000b3009b052795e8b92c4042481746f0025c1a21014800125978c02c20ad1cd8687a178,
0x8e81ca5820a640e5d4b56627e55077054bfc57161e1d04e68da245c170006bdac1611f63c780025c,
0xf041a0c770007907a308e8280eab60a00081875ad8111709b0e9b5a0c34106921700095aac0f041,
0x1dd9c26c750a000078288eaca0e8cdad828001e804af7286cab130a7345c670e91de56ab42804800,
0xc5c1b6bc781631863d1f06c0017011b2a995d415c4f15c5b1706daf1e058c618f47c5c00028ab4ed,
0x1de3a0719ca80201d40eadb389fb0a172c379c78710bfa65b1054bd06c1200154964ec1e000c5716,
0x669be71225101be6a1e8b18ee6c1d21082e0d9033653d46b901004a608a1cd0a256ab03c104ed,
0x6c0004a007f6c8055e8970529aa1082e0d900b1cda6851a2853ded6230ac201004800b12c30b015,
0x1120d496400c2b97b81c800669bc7a1467e042c85d69971008552bc31412003079a1e7070004a060,
0x1d516c218ca3504823666d10b02e9aacfb28b18ec1b24e56a4aad21479078198c23a67a80cb43a,
0xb3c1ba1a687b9a377c1cab4413b55653c1b0001e0668007000c28937baad9a01e065e7a01a27781b,
0x8c88e270267f71345dde14e3a36ac807277120229f29303407712b72641b00061a1b06d3c210026a,
0x7b8919a27c79dde6881b0001b0b0219370a7b891972609a20b27e5679d4f51a929b3066889728e3b,
0x544070026cc19a27f71345dde14e3ab201c1227c03407a66b77109901c0006e35125972202c0870a,
0x73b00545fd711ccb2083ab9d2a63488f40507eb30840082d4f5189728e3b8c88e27026ad807739cc,
0x359ad06c000b0219370a7b891972609a09f95a9201e318d449220a38de7c5794f77a043808a68a7e,
0x7bb0a1856c9c60c06c0006c219a997b3ec38d5fd1766fc29ee24e5c9a292ab438cd4191ac1ccb5de,
0xe0009120d971e87b821c29ba8326f9b07b9b6cad4029084001856c9c60c0840008d9906e448365c,
0x8a26ace9133fa328d546737380a2561d49f670380021020a309719e1223a7b9e54f5ba5e1df1b1b1,
0x7b6c889dc10300002c0c0481617e4806c2116c3818578cd9e58425c02c000e30acd9ee57a5c98052,
0x804b9f81b001e8bdeea08400971e8794120324805815b91fd7046606c001daec70429b50120005d,
0xcd80c5787658d4bce9c151ae2b907c44e6a8ca35058612c4f60862873428958461049f24a3aa819f,
0x8d4b1403360ba0b5a95eb29463d8cd32eb60a25604446104928ea9667c2012e7e0840006e1083640,
0x6c8b56c2a06c0006e002a06592066b2021795eeb883f9a85ebdc1b0025c980529aa1065c1a17a32,
0x6c00b47061845100016196d1c1c2e0e0000840c61c21002002a2c817585184eab45009a82c08400,
0x1587e618210001b08d990e248084510b02e9a997b3e35b73077b89397292ab525065abcb4570c27e,
0x11a567043ab21fd61d6352dee245fa050219f17513e9b618082cab7ad15951cb93267e6ccf305000,
0x14a6ace90344e328d546735880a256ba8468e8530840008d996d3070bad1c1816920538ea3d93448,
0x1d9c1b90210582100336796109702800248b6c2e0a4218425cb51e508400c2b367b95eb8ae4b5228,
0x8031345c140a15e56c217f6c87049e93642778160426e29015818a24f5e85be5c9820a8d51305000,
0x10d359b560732b80b6328d426a48415594953e0d1d59e08400831fd90ac87041b0005b10c1b9b1a2,
0x5f032000219341b58c324d4210008b56c2a0a8007560d05a48971eec28328d4828c0490c80019a6c,
0x8c635810490b630ae082735460c8000860019a6c10d359b67673ca253c32ae02d1d63208400735cc,
0x52c7658d35428ad8c635810490be3020946736b80a012048002a10cb22fb175cb9a66d521eb9850a,
0x5b01618648971ee031a358d4877d0a8d46e124210002a7560d05a489719e945e8818211856c0c80c,
0x94000848b525871cd645580c921c105ac8b673a82e318d6041241d8c23b0dc2710c42084007560d,
0xb66c78ba0b8d5354026a1241d1163b8f42d0949667f1345c5730e7cacc4f19d91d25a35988a2de7e,
0x95d58356c1865c679487ba0668ddf9dc453a63553d0a28a6e4e0210015b5256461556380617c0e2,
0xcea0b8c635636040763b2d69f2c425001d5834169225cc3dee206dc09400086002a06592066b205d,
0x10d35c88275834e971cc82e35ae02f09c00800a819a6c10d359a66d9c1382d82522d495915609e5c,
0x18c0f01a5a0240b052440482366421094277560d05a489730a7b8090008b525871cd645581b7066c,
0xae6751de560ea0c5ae929fc340500019a4283012001c11987606c0b0000100a2189229cac04c4311,
0x5010921ee97e683b41b0866cc01e7b0c140020c5ac2100277779a279ec30d5ce2a5607301b0026e,
0x9d66cc026a9b410922c31de560a692bbcdd0d1b7370d655282711cc092b62383151a947ec1b00012,
0x3b692375b7370d6551c4a50d7a08312a810096dbc0c2905000d11ccb0eb60902500248bc01008c00,
0xd01e065b79e4d606c009120d945c257afb3a4978ec1d8ca3502d780507658d4b4281b7e8237ba5f,
0x44c3e8d7449aa0bab4345181e0649c239c59e699ae430034109f81b0030c0a707d126a65ead8d485,
0x785de8ea7c12007001e979c15b0c0701c001d96352dc108d5a7b91097e287095e25ced8ee56a481b,
0xa64250020d901ee2465f8a26827e5670a925797825d138ee3582d462708e71699ae40d0424d01da2,
0x941093425002409220c042dd09c007b8918a268709de7863a8f70c1204695a0a9f04451488035c4,
0x27a4d79c16054280026c68b070b829c18277b8918a268709de7863a5784811a5625e7c0e8888d6b9,
0x6867c1129903407000160426e0567579e68d3dee65e3209cb10a6b9bbc9395aad0ea3a0782700066,
0x9e487b89197e289a1c279d5e5e2c325ced8ee56c003573a9258085731c42ad6b815ad779e1d463a,
0x505b06c077040b10e401989e935a2c1dee0426e7782e97c93958b0c1ab97863a0e8070000709428,
0x307c182e09400201f09ba68042487b81b001c11640c9a66e9006610c808360cc1f0fc182e05000,
0x1c415095e7d3e5e65e3540ab9078411dc933a56153ce4812966ddc480d450500095aad0ea3a0781e,
0x9a1ec050007fac801c1b05076569c101c00051789c55d7085a9b88d952287b8a1900168360c08739,
0x73093ae2920b4268c81b000149c41b094429a5ec7ae6805000483220940016c2510c1b000807c26e,
0x550c5371ad0280001c8b56d87591c2b21fd198149b01b9c6757b26879de9bac07000434d66d58050,
0x8b15479af6f51d09400134565115f6012908800acabc0883a9fc14002328d4b18ec199f40aa6dc4,
0x6b6bc0227c08b15479af6f51d098009200a1241d1142b8ee3d2c50305de1a6dad715c4a98140227c,
0x99c4a6c135d63b0740d8d68106425001542d69b7141109a322c4dc8edad3142600049074458f5e1,
0x8ca35028b18ee0b066661a9ad371547129b5d40da040a001e9bade709644455978d70d82c2500025,
0x8f644b1cb140cc3114296b6ed0ac26a6dc5712a6050089f022c551e6bdbd474080001305e4809800,
0x3de9b9f80d05000314dc6b40a002c87f88b56d49590ee7ecf524e56a4aad0d0850940a1241f65e3b,
0x97ec324e56a4aad0d08507e328d41902954731c40514623aaead824a0a770c1d29fa9903408001fb,
0xbec40014002d4545e52f29dc01616ea2e3f8240a0026cc026a9b408168109215e56dee3a4978edfe,
0x1306963d724bcc101400519c501405001130764499915028008d40aa6e990389c9fa6606405442b3,
0x49c22000b5151944bc0d002c81695e56c978ed1c7ba5f3b65602a350160b999101aa44bec40acdb9,
0xad44d6412f475d18713b0340082c199991042ac7062b3adced08a9b04c0d04c00715c41356564170,
0x8ee3d0983b30e9b1ca7c9dc498c8330140004e351241f0280d0983ba6e7c1c8130000da6dc571011,
0x8c833020009c66f2245f021f01e8659aa48739abc4d1715c057f88b56d49590ee7088c3d5fb9f813,
0xc3c1315dde9f013001ab6b5e78ac13000088b8ea50408001356ae6c15cc340065920720ee7c9dc49,
0x23b8f49709a9b715c45f808614134d66c1945d920080022e06850280b18ca340b2441251681045,
0x4c228b8ea50413001356ae6c15cc540065920720ee7c9dc498c83308800614134d66c1945d92013,
0x230f59f81807c198d41f0000d3b40a8d6b382c1899ac7440180022e3a9410880025c26a6dc57117e,
0x4d45b9122e0763579e0bbb70f204050006517648088002cc224d5ab9b31345c577c1001966e920ee,
0x2e60b26a358ec49114269f29b1c8070000780066015c1b21fe22d5b525647ec0804c1f614229b043,
0x27c9dc498c833020009c5c1142c84d5fe6ae6c9d14c15c65089eb9202c911fb522c73d10c9fa66,
0xb20a81697a554b53f5c55ce9b3ec0ead67e2fc701284b700585953b86c13001fe098725329b7ec13,
0x7c003f0bfad4240014c518fb716b52fe582d69b03a7e1284b63965475d186d3b07c0025c3b02013,
0x920138ec24960b507ec87f94c7ec9aa6c0d9987202a3544281b1c181000a000a81681f5c5fb7169b,
0x34007c1e168b447a67079c43b13007f40a002001980702a6f14007001ce6ae6cc4d1715de130c65,
0x61c180015a576860d6f46af07c0dde1563b0a677020338c82044afa020007edfa5bc13001c571181,
0x7ae6c0140004c18b205a0424807d5a576860d44e6ac0da6c081563b0ec08001eb7064d07c007f5fe,
0x89229cac04c431118c0f01a5a0246d805a068c057c495d54628ea6a9ba5f8a0079a00a020669c41b,
0xab44111892a3e8a80c0800066706c87f88b5918773e6a9b5cb10d5b9b3557ac0cbc4070000100a21,
0xdab96941e81041119465bdc580e96a28e32496002800bc60d7a2de084680a471251978d6ee0d81c,
0x5199707a35104938bda58100c0000c9020c940150235556d5e835e80865f1a2771c49440d978d4e9,
0x2e42902442c015ae41b73c68591e80280065c1e8d4411187782a8f538e806c00d555b7a0fb97c68,
0xc89c1b21fe0608b5927473e6d7a9cb56c0a0000704c18b21c11da55139c2058109a66e10f207780a,
0xc201006c001923b1fc55c80cc485814c487700a7656124ba3e15315c59e300e22880030000a89e68,
0xd541b00e4021a0c7a20dc32289a029035e7bba9bc81028ec5500c007b4039a29b7a00d22c030030a,
0x6c03001c2795269a64e0401f00178d543f591762990273a3b05b20284550369b070009b6c3cd978,
0x90086830a694068055978c9e72c63bc8008308030026a1a01f5e1f10fcae0700000c6807d7807355,
0x4a40913550555b5780c3fab90200002a715695d04c18b201c00c9e9544e70816042695e35506ded,
0xc4d6a501c000411de960e4120031345c551512f5e59529c0a000661d89e0604e7c2c8058109bb08,
0x9a1038ec0db0e9b3340ac81e758c2352d88605ccad80c9120d076358281295a920e89b0d0859fdb7,
0x8d41904aad0280004c1c7a1ee90248b0e0d05ac405651035cfa6d7605e3b33c0ac800a0025f8a068,
0x3b9ee04c00d555b579fe02a6c9d51cc00109200db0dee3f9888eccd97d46604147edccad80c9101d,
0x5e3b5509a731ba1aaadac43c8e8bf020000281b2026a2b83f0280004c800280a0026a9b86804248,
0x22d6401dcf9ab222026c01c000200ab21fe0608b5316461d5b9bc0d7edcf9a9014029bc29b19b0ac,
0x7b21c1198762784e7c0109a66e02e4291043443201f5e177a3a65e35a003c066ad01c007f818,
0x96809c8c6d80724c7005028030200700c000040203c069680980405cda6d1a01f49ac80fdfe5900a,
0x196487a9483da7e2e6ad11c3d8d60b42a667aeb90441201c0000402886248a72b01310c446303c06,
0x3c0696809c8e01c931c0140a00e00198a8b21fe22d4c5915b7edcf9aa6d06843c826c1785708900,
0x9bdfe22d4c5915b5cdcf9a901089b19b1306ea0b26a358f44730ead0200000402886248a72b01063,
0x6ea0b26a358f44730ead02c0000402886248a72b01310c446303c06968091b6010140a00e0001e71,
0x4f00e00011334ed69604519cd716b6048110017a554557169b044004460d9100d0014c5915b5cd30,
0x519cdad81e0f0778e89b78753966ac2fc0b0006a4c2ad11c3d8d63b428418bc117ec0e9f84a63966,
0xad80c9101d8d41904aad00c00939b1c4f1445c57c580b7a25f039ba8340d9115e65e328d4cd2c60b,
0xe00198079c66f22408b20109207a9b300b0c0bd555b579e8470fe8eccd97d88519717edc473014,
0x1a5a0260101408b20039a8132b83f0040000402886248a72b01310c446303c06968091b6010140a,
0x4028a40f
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1425 85 0x800000000002ef000000000005de00000000005bfc041041140040041040045041041040002aaaa802802aaa880282202a200282a80080282ea2a2a088c0000ae4000000000000000000000000000000080000000000000c00000000004040000000000008000008800010450002209c88e0000000000000000000000000000000040006000000005040000100000000400040000002000101010004620011428446000000000000000000000000000000000000000000000000080000000800000080040020004000000000080040002c0000820000258000404a066200000000008888892cd820820805545348000000001106082002080545805b75900000000040000048c080000000000080000000b0a2c2806011c0aa802300000000001011011110410410515babaabbbb0410410510baaabbbbb041051556aaeeec88000a95441441541451410410abaabb911111112aaa28a2aa28a28aa8a2aa28aa0ddddddddddd98000000000000000000000000000000040000000040000040040040000000000000000400000040000040000114000000000450051155404451050052d005bc8ea8604ccc2eae8aaaaeeaaaae82a882a0e80082a86e8284008aa8eec2accee48c4c44aaa8aa08aaaaeaa888a80808aaacc000ec000400aea88a808eaccac0cccc4c4fffff3fafb3f8fffffefcf
      ((Nat.shiftLeft 1 136, 0) :: (0, Nat.shiftLeft 1 137) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x906bd04c5f0001717ebe9101317c0094e563db07001db6ea4f859bfc18007160b78dd393e166ff05,
0x74dbe93f0c001eb17f0a161b0c262e7e70b002bdaf817c2800161b08db09001c84d636c20003bc5f,
0x4f0f0030bbe2fe9030c7de2fc35394e2c0c38009199275dd393ee30b63e05f0d0023f76a2e72192,
0x229dc650d486ca64128b8b9bea66b808a2705b0f001c84d62e7e5394663ec220b608173bdd7b4244,
0x71bc9ba9a2e71100153b78c28a421c4000be2fe612402570f9199275dd554ee305e3e9067e06632,
0x2286e1e350fd0716150a6c3881099a6da0c3b1162fa681ec48001b3102fe258a43b088c28794c,
0x6da3e90699ae27e1b5d50d48a924ffc459d7c2700c5ef4f9bc6cf1289e292643686c218bea70b311,
0xb7a990b715001f71b22fa642dc50006359b770f51b649a64ff0b62fb79f7c4c008da0b77312001be,
0x15254124345ac49000124469ab17000ff0aa49a5dcd0766f06e1e124469ab16001dc3d6493ff10,
0xd8283f6a150948a20e20c66a29d3f493185254e481ab6b1bb21cd169a7b8adf321c003d0ca68b18,
0xa15e9589e82a16a7f8c194524001cd742258a6689b83b7c087a7c220721e480000244b01f1786e1e,
0x26ac5e1e24cfd50b19000be2f56ac600053950c61ac000bf8a42230a1e5301c6ce670c66c04055,
0xc4ef242714c56cc0be2fc5ade49299a7d200244b924a76b319c62278a4990da1b1482eb4aa71ab11,
0x7aef017f0a8c9b1612402548f8e313c2311c3c007e5ed9045e6da2ec4c00c49b6c463e9067e0d48a,
0x2f93e9e26f6ce83a141f01ea2c540069e2e6da4104eeab3085c4400c1ddb01a16c18f696f0ec3eef,
0x7f9fd8ae774edf3c6c005f169498ba5271a001f71b22fa65020f43e11ca1896278795308df410854,
0x9055304e323de27c48c2150bea643d11e2587b1ba8a9c025bd9bd6501db3a171c0031a6bcaa15e35,
0x1431182e997de2f7343d0fa2589ec008c6f9bd5315071879f406d3ea884d1a283c7000c57113d45e,
0x6d31f001c07ed0e83a2b8a1fec78007ddf48bd3e085b327a67a0c310426cc7400bc909c723e179b6,
0xec319b00904055c7f20a69bd536af30f1f0001ea0db31316fc80008bd031164769683758d5b214d,
0xc7c00c7cc0c6d9d3554d6f69a2413e7a4ec9b010156855bc596ca359f1fe8ae777cc59002259ba67,
0xa667e04e323de2708a1b87835353127701cc771e1659a6731f1b6eb695125f1ae1ef1c0019d6a912,
0x6f6a40ba1b878283ee7e5203d108799c5862831d001bf93dba95b1c6298d3d45e2523e9063854eb8,
0x94dba6c64f951d8c7417179b6b4b118d9d67de2f04eba0bf110023eb442d8bdf7c44f5bbade3fd56,
0xc80003d58d735d0896660f638384dd5331d0002d0be3eb141704ee3b30f5c7000bbdebbc30ac7216,
0x99b1d38553c740085a536ea4f952c17631c8bdf78fd87665f0c7553b7ae338cff05e419f813226ea,
0xa64f789cc2beefcc0702bf703c44006371d7dec50aac02846ca6721002c5b3013b14008fd87735f0,
0x21694dba93e546f9d882ee37723205e410672000311be2fe60afac03206fe4f6eae1c84f525153,
0x616c01222525021a6721001f486a1e7bca561723000f06f2a1c88008fd99771d58cabf04c85b9321,
0x15e75c9400beda1c0724000f554cf7c81bf93f217de2c8bddc82f234fb2220cc986ebf1e02a0a619,
0xbd6f6446f744400c99a8bc6f2bcef5bd912bdf260031bc957c5a526539ea16e28631c3c98006bcaa,
0x3d0f4001a0631c39d6287b27500053c9d5252cbac9c006bcaa15e358adfc7a943c9c00bcaf3bcc00,
0x7466f7c0789a6a13d243b91d51eabf9d40004eea1eabf75ac805283c9911bcef1c9f259d45b53950,
0xa703d38e251a18508dd17c26f9a4f4c940040d041b21b8798990299a703d0f8e3896272e46861423,
0x41d89c94491c6278a69d0f0232e66a1c40086e1ec943e0f034a6666308b9a772500227a84c22fa99,
0x535d573413afee40a907b02dc6250486cd21ea199a448894231c4009d6c00aabf754c991a4304eea,
0x8642aa65856583b382bf7c0a4535657558930e43aa8132e6ea9a0d61c40054f234f8716f1bd82f12,
0x1f78b22f1c61694dba93e542023e7608105ee31c4006fe4f6ea561c5021be258a6c00f4a312238,
0xc0071b85ba93e546f9bf82dd7b432005e3e8b8801c400c87241c63f6662e755beafc85b92ea04c71,
0x20e2f8782db0041a5dcb0241b6866f737200004110e2210400896290f63815045a0e75002f8bfafa,
0xb49d6ae82f8beca7dc858b9786fb20000138daea6f955909bc75ea454f2069cffb76de0b720001f7,
0x22e6da42756baae42f75ede0aa4f6fc0684dd8c840085a5376e1098dba6c64f951eb7632090417,
0xbfaffbe724c9c00902c875ac80024105f217de2fc99d582e426db21002baae42fc9800842133db25,
0x9c68c045e99b13ea5407376a28f0bc8f0007de2f41f27909d5afeb80bc17ae727001b68fab8c56c8,
0x151bda169c1316f590aaca0006f0bba73280027ea6435492950006d1ce990f44728a25879d13f442,
0x12f2a0021b87b2989f1b308bea880906e6fc6c000f8369fb29002950f43e896272ff284f94c595e9,
0xbc90942d0a6063c001a1bc909ca153b78c9caa258a43d30a99ca800c6d0811d4da65bd30a9dac31a,
0x320c95bf93dba95a64c1debc84138daeac9da721507afdd5909b68fb2a8f2febfef9c07244310d,
0xc1eeac81a1c85a77d21a879ef11d048e18fa654c37e25303200008541e2fafc7ec8400bc909ca320,
0x6fa360023c5114f546346f9b693e3e90413c9f25c81ba993200021694ddb6ea10c9c00c95ba59e56,
0x780f9912db001db3be44980008cadb772130021694e6076e100000100a0d01a1084de001800b6e36,
0x2a32b0004a14d60ca8003ccc9a872800153b78f30aaa1ae8c9c94005624284e1300013905b798256,
0x1858f24b2baeab933325003285ac9929a2786f1ea84d809d9d9987307a6ca0f2a672f4bd4775816a,
0x84603cb8000c8339b72d0032b674d62226dcb0001cc6a9ab2b001dc3c20a6f1b3a6a86045e9c94bb,
0xa872e128535193b2eb2f002f4bd4036719f1dc575ab2e001c07ee2889857cb9de81c0380c0300152,
0x3026a9b007a88bc0794d9fc99cb6a1cc0005ac9929a2786cd8674733026a9b007a88bc07a89a0f2d,
0x22a2cc80063cddcb2c2cbcc9cc19d35a6dcc54da9cf2a843486c2408317cbc00298d886f3100073,
0x8e2860472fcc953b782aae8c9ccf30cd227a9c99c94002f8c79ab340003c0eaa1ccc002ecc59b007,
0xcd400c68bc12eb0ccc006c0588bb2f0032574db98560a7e72500252529eb7e5f2c962eb39bc6cca2,
0xbc9096cca28e2860473254edecd6272f8c715334c5c44a0f350003c26734534f2ccea0a8c080766c,
0x2bd54ce4004ed4b2a3380004a14d3b518bacdc00cc9533ce272f8c715334c5c44a0f360018d8bace,
0xcae6c9aaa0b081e2f27f5349929a2786f1ea0f376699cce474a84271de6d33d52518a8cd400ce0d7,
0x7e52c8dd4d71f36002efbc325985eb7e5f2cbd4acd5dc3c20a915b328a38a1811cd98f66cdd1ccc0,
0x6098d39dd051f3c001e076e56cec009024429f3a001f97c987ce4006c058cbe0f7e4580025252953,
0x4611800227a9c99a9c0097e0f935becf8008fe467e51985404609becf4007e7398662161e3f7bdd3,
0x44d17001836411360c006a5986791a660008523d80997001ee7fe14654002f4c1538c100197655a8,
0x75c8f71947a5ce772afb6618345d93789c444d8801604822207d51a00005831fa0140045d1a63988,
0xbfafa61240cf5dacf9f9ce6198870c61e2eb384929e1e7bcfd4fd1a6498271ce74f18e001d395257,
0x640e76618345d93789c444d8801604822207d51700147585d72665ba84970a26da1cd064000162f8,
0x77d5145c00cf9f9ce619885878b84929e1b879ef6f94a53ece6f1f0288fd8e1454fc9324666736fb,
0x6a40095a5740f358bda800098ca2a1ae8cd678006c5b7906647b593002f8bf992be9849024645ddc,
0x7e99dcc5613f61e0baa708824a7e6c01d9e000731b66ca7c077e8005863b3f61e2f02ea9c240826a,
0xf3ca2a1ae8cd33400771df5460c001be5294f6f0f06cddc7ae86914117a4a26794725a256a08f,
0x865be7c94a53e456f0f06cdeb28a9aa19e933547678bb2e6259b89701c0895a9f23ccd0018f6799e,
0x8782ea9c220929f9b00785000cca2525c3b95a9a23cb99b8070229f67800832177e5ed9060a9133a,
0xd21b090209ab3f0025b5202d8bcfd8782ea9c240826acd40051d9e63cdf895a823dfa67731584fd,
0x96ccd0018fcfcddd000095a5725d038962fc97250019dcc63b2473525d0335a2f9b72cb08c9a86a7,
0x3373e7e5ed9062e9133a865be7c94a53ece6f1b37aca28e286045e98532523cff7eb4067ade40c2d,
0x18d8b9b652ace6ce860461425d03897326a2de3ff250025696cff0b62fb7b328a4c72fb1985000,
0x2e6a2c9400c960c829b652a456cca2a18116a08f3fdfa66e1425d03896decca140025625e256a1a8,
0x7eb3289497b4893cd49929a1e273415a9684a0a95ef42001af15ca89f27b5ed2bd04009b31901c08,
0x7a7328962925e5b0b62fc94248789c58499d056a5a1282a57bc940083061829b66cda8a188f045e9,
0x8528654c11d0ca26a08f7e99bbc909c94cd00245b39dcd0c008ba0a83342000a2d0a2e6d9b3a1811,
0x20c4598f629f2948046f99300117bbef064d84900cd985f97b6419133a86622d09b65294f6cdeb,
0x29b3189e1b54e894a8df8972d95a5ba6aa123c2d3322fcbaba09e6607a8303853a7f3812cba549a8,
0x12daf15ca8aea979f1a23221400193cf98d7e5ed7c9eb9074263db76d94a71db36f0dd8ee864b099,
0x8ee864b09929a27045534a99ecca2595a5b6f03b23c2d8be14a829f2e4079bb250000e13e835a02b,
0xd123bd15c871d4ad18000120a7e7450012c29a1e54c9c4a942d1000cf9f97b5eb907426d94a71db3,
0x29e19889a86a00094b3e7220c0132500346cf9f9ce6efd0af07234328a386a2f2427256a00083134,
0x6a000c4a3463800638cdc95f9d09c85294fd0dc78ef46612406a0cd002febe1c2d18004161e3f53f,
0x6a097894bb2fea0c480096c2d8bda88ed4827cfda09a8000994162714c105ab196bc572aa775d469,
0xac054a3cfd8782009317a3c000244b59964130b8a166a152270f347000f12eea0c9400530f16ce85,
0x2ff25a3c994173189e1b150d4a1748132a02443aa532dd24005916f2ab480023b246a02f347a7c8f,
0x1184ccd6a01b74a000994173189e1b87854308d43f6855084c24ea02443ba532dd280025d038962f,
0xa7f192d46a50b4b002f242712d265b0b62fd29b3a14548a4bfc974900348d2a3b5209127cfd87a82,
0xa844c6719a1d3490003acb74e000912f2a0d34003c5b3a80bc8ee8e4161e3f74c0025696c8f0b62f,
0xac312003496299b2588d894731b66cd2f4c5309889f1ed234d8ed05cc61b87828350fda528ed3aa0,
0x64800bbef06d9e99067ed25b19596725d038962f24f2b66ef2427122ff25594916d2a0a1747150b2,
0x8ee8f2474d6d1b1a8285d1c54ac28f000994173189e1b150d4a144ca80910eb2da5349002f8bf992,
0xecc2152a0a144cd1c0025d038962fa3e8f0020c924a786622c4b12002f2424bf74348924a786749,
0x71a69b8696a00089e29264bf2ee3ba8091d3c0053348a3e5b0b62fd1dd0924a78674aa3c0089629,
0xbc909a3db3a174f150535a84b15caa5d5a825e252fcbba89a80025696da823c2d8bc4987a9f7d0bf,
0xa3e2525e5696c8f0b62fa7c22878fd071489b8999dc6b1a5571ac002fcbba8a8f00144545e9c498d,
0xa14117a712a3e2525e5623e9f08a1e3f41c521639b899d04c11ac00024079b3120016a12daf15caa,
0xc4a9fa888f958978968fc69af15caa2a27cd44001b4c2a9f500002e0a21b30400531536cf4f1ac53,
0x8bf16b79d0924a78674ad2800c58ffb9b16001b3d4685152278a6a72663b27f4da09483f75100011,
0xd289740e2f7df528ed70594a78648fc5b49b79d01ac002474da82a713054a17520025696c8f0b714,
0x354fda51b3a168e2ca9400348a5165d39b1a82a1a384c6719a1d294002f24246bd43514fb487a747,
0x1ac00a514c54db3d32852ca940025696f4b0b62f9b32b3ad42c580025d038962fd342086e1e8ecd4,
0x89e1ec78fda50117a7129b1fa4fb41a888f105b307b30b7a839fcb2cdec2668259b4d3670741d949,
0xbef016a00028a389f9a87acc11ad8d6299b830921b64929c739ab1625d038962fd35f7cae3b26505,
0x1505354d6aa3c4bcc00089f4f2663bccc91a831a000117a7124faa2a3f1a6bc572a8a89f2940019b,
0x531653c9b4a82852f05489ea70f02e3061e9c67e10a94001b3a173089f1a8e03c11e1e9c442c6800,
0x4350a42d811ac001ae40bf9b1bfef995a5725e256a2f2426941b0bfc42475442a772cc1ac00a531a,
0x20a8b9df33400b6e3233613639c86fa6164aefbc3096da3e9046b6118bbfaffbe5a8c06f24250c,
0xbfef0af701bc90c4350a42d0960746a52128c5ebb6c00336947e745cf9dfa500082e3477debcfa94,
0x2128c5f97de2c63ac006538912563e71a0029484a317af100020a8b9dac24006118bbfaf8bbdb7,
0x14861895b7cf8977e65684c1998330001c8c2710afabd6de404e71a49c6195b3e4e1f9aee347df1a,
0x1ceb0d180005414afb33003170933000330709c69593625e25cf9d09092a7b6444d800c2710afabd,
0x2a44a5b26c7f456ba2e8001e9a1b33a800bafabc02b46cc21e1069f2d0b79bf49002270f0999a8b7,
0xaf9eb505717a6866ccab5b2e800349505477ad2cafacf8ec514d093cacf271d5dcd2b0a80b702e86,
0x907096ddc690244959078bc97896e828a45b39daba00097e1576a5f001ed90644ce8f98cae813c0d,
0x53e137aebeaf4196de60912563e6e80031a4da5fba213561ebafabd065b798244958f94d8007e5ed,
0xcf861d30007e5ed8bb428ca444df4c002e872310afabd6dd8e06660912563e74a002326398e00252,
0x68936002487f960805e88f7510026a99a6e12b2a58283319434f4d1401a4d4000c42beaf5b7d3255,
0x391084b34489e1b54ce2148614aa25b3a5b0ec2d8bf502e5cda829a13c0e6f168a0c2badf51765d2,
0x766b7689d2d4c004db4ad31c870a525294f901f97b6416cdc77ae44cea1988a86a063baf9f27a499,
0x982320b62fd4ea02e719cc21b878c7d409c24d42d4c0013c08038225a26ea0cb92f9cda6b516f02b,
0x95a5b3feddb782dd54008962925cbe31e563fe608cabbb7719d50001486189629b38970eca295a5b,
0xa1a817a75354f5414569574a97a3553e5078ca2fb7b433fca2b3c93cd32b89c99ac1c98e597d4c00,
0x742557e5ed8de4441f54002525294f7e5ed905eb6debe90244cea19889f2d4ccd8df5541f53001b3,
0x353d51be6da41985edd4c00c4345afabd6de40d5256d5a3206660d5000d0a0c7e73ed580025e25,
0xa73be32cc2856cd4c30b47a816f02855c67570000c04319cc000cc0200800074052926bc3ff54,
0x2cebc4ed467f4602c2e94a00030b471529fa82851340a5916f9b9c97b01b2ce398eabc4a0b057928,
0x5780028a38d52258a43b0821e3f542520a0d5e4977d28531b3a140c040539ba6a5a8b60fe9fa801b,
0x5d47d57800152856d23b390e88667e360d46956400176b985c8c819af02aa5c1b9b80ca15b36d170,
0x87847410208e14cd3d28002290821b879f491ddf578638c85cb9564531b3a14532c98043d2d699a2,
0x5bea0a7c550281b9bcf2001027d22f87847410208e14cd3ee90025696c8f0b62f4a240579d091df4,
0x2fe493e632ba64728903d50a78e22f9fabc95d673042a24ecccaf25a9d4c5942087854d48f210685,
0x4a000d4ee83cb1063abeaf4196de44980f9958f2001be6da3e90661af5eb545447a52825e2574052,
0x213470029fa80b402a6ed1c001485103d73c644ec9400c418eaf819ba400905b76da44638f93be56,
0xa7cd8071a534def99f4f000a7288ffcc2bca1733c97470726e13975154b09b140540ea3a6cc699a2,
0x821b879f4d1e40bba475905c77dca742e5d3e3b6d28514d8043d2d699a25d47dd1c00390e88667e,
0x501503a4c8688e9001d01440f5ce6f13b47000ef8cb4789e29264168ee856d24029cffc96bcc9400,
0xd1ebcc940095a5b23c2d8bf255da49b99da72a970aabc066321724028a9f2db479b84e5d4552c26c,
0x729d0c948f95c2aaf0191440fd1e325ccb613aa299b1786c0b0d227a145414d79d1c00a7e972d82a,
0x156855d5b32ad6fd48002d8b4a7f4f0005103d7313a6f2d8b4a880ba145414d7903c005da49b98a0,
0x307473e75389ea72646d8ef4dd1c000821ed4b53af05203f53000ff10657d3c2a9b2cc3ab5300010,
0x601cf1b9c189325001b3131b45bd7d4b57d002bcc9441c9400264168ee856d353000a240e388be7e,
0xd5f335f6a0d5c00a16820301f9bea22d3570021b879f491d64769ca742ccc9421a897da14532c979,
0xd4b5786e1ec95f4392475923b729d06d285030539bd79600b64b526a89542e8b1000220822fbb1f4,
0x821e43cb1001b36d1704b4001500c14c1a2b66f5e58073d0f7061f9dc6443c003e4b18c85cd4e27,
0x912563e4b100128ba5be6da3e986bd7ad447a4e925e25d1e402c5769245c8b2327412da141a89f52,
0x59000cd7161cd2d002603e65643c0031cbe9bce90001502ea0054002c55884e5f7aebeaf4196de60,
0x97df97a54157547d0c4a2a5e8288e989c990f23b246a04b74da9c2e86c34998b95b1fd65e5e945d9,
0xd442b732baadd57538c8765a22e4006d850d169f72970000521440d05686a05646db09849f959000,
0xa682baeab76e5c155d4e3211d6acac000bd1a67d704007a5474f0616cf50734b9a829a0384f6f283,
0x3f1c97fa242e400d0f340b4b9a19b34f0aca7ea0728b4a4a6e078ac0001c13e6e5b1cd130ac6ca92,
0x70400916ce7691d0029fa81ca2de459a82d2e5712f469730b88e9a4551f1320006d4ae7054054230,
0x384f5c51d0726e2f46973224691c1a1a837a50107941a269a1842669a671819551826001b36c96c,
0x9b84e2b000af9648962925e5696c8f3febb0821b8789c52142393318e0a00ed7097df97cb092b0c8,
0x7a85b9be5e314c77f97973d978e4c80022525c3b95a5b23cff0b62faf0208789c508a03204f07171,
0xaf0ff2df491397156ca9a1b3302aa02b00041c2d96d7000041a7cb706e6f2dc000884f879710704e,
0x7ad1d28a385c22f2b2278a4995923baf0913ff461397113ea0d240a56e862a426000ac0821e590c8,
0x4f0ac002efbc2f2425363c8b1099edcfa1776826002416de40cea448662243e3209b106da5f7e5f2,
0x8bcfd508a0320001003c8c8b1001dacf9f9ce6198870cc251d61c4929e1e7bcfd4693f6099239dc7,
0x9573e77d1a00117d59c83c8009494f7e739865cd61c49879f099a692c62731d53741df896ce25c48,
0x25ca396d8275d640024443d0f001be721924d800cf4ac320f28c91ace619ce83f89419742d032000,
0x43dcd066d07422525c3f8665b0ddd79a182649f0465875900063a0b8d11a43c19b41d0336257de2f,
0xb242d9780095e9723e7d0022525c3f866560dc8f9a2977c1d361d856491997800591369494f84e42,
0x3216497936c320b72a7d74d8264919098005621390a5f43dcd769ca0665e7427d74d8264ac4466ce,
0xaec006359b248739aa5e0031a321dad16176da417b5640033e635f96fa2e32000b6c26be2febea40,
0x6f1e85b197b6c00731c9542bb0025e6e6b7aed3c6f0dda92660ba1b09e5e000e132666a902b0967f,
0x512e6bbb6dfb65e39a800089c990f23b4b491d36a0a9da9325a900020878b9d4648325fea9146,
0x58061cc4a967e9318195549d92bc000adbc9fe831d16c2a4af4ecaf001c07ee28898608462a80e11,
0x9b4271d0002a5e87feab6565176595001b9ade7d6a42086e1e3f6a0bd2f58459c2bea43247751d61,
0x821b87a3b3f73156a93a24901d0512e6bb576487a2018f4740019a671955757b2b9295507433ea1,
0x6105541a19e9248007aebe03415a19e9978af6359b23892184731aa9f51f16b089889c97d371e,
0xa01a99dcc52d25f2c248006359b2386d1ce9f24abc3fe56d363b29a1e3f41b9b26f2346a5708d,
0x74235b995cffaf00d056867a4ae878fd570a024b2b9999d220740002e08046422a78ed2dd34ae,
0xadc74002258a4970821e3f54850b3138b2b674af000740341575e86505e9248004791695d8d6e48d,
0x7e641c251d6dd849033a9110f866228c8a28e1708bdf263c8d2bc747698d6e65495cffaf0927add5,
0x958f90025f562137ad0f066be33c006f928ba492002fe6de41bfef9ba4636a2136f88d0016497ded,
0x8f88e1b473af4a25c2388be9f7ad447a4ea3e6329b34b25e252bb4d878fd06e8eaf015054003e4ef,
0x33dda90b1a9248d0558405400cf98d2495833deb6debd33c002364029ccf4a092ba6616358a66db6,
0xb613824ee325e7133e6d0dc8b8662165049879ef271631d0007c088650cf000acd1474002efbc074,
0x885941261e7bc9c58d2800136c307463a0b8d0f943dda0673e635f78b22f74c80756540be57b01d7,
0x74e54768ac95dd78d958980ef75419b8c974a1f7476c90b4ef0022c8bc2fb609333e719b43722e19,
0x1d25f3bd2d2b1285611d0540090b3d4b400769d3635280025495dc6c25f74e22fb002d4740064a46,
0x29e1e3f53f1d0003e50f066d077d8d75e5b48a3b4fca6878fdb39f74ea2f1d000056f8bfafa61240,
0x49d8d96dd73bc007e745ce4f2866323373a066d02b0009494a53d2d1d23284df9ce7568674371c49,
0xaad824ccf9c66d0dc8b8662165049879ef271632b0001d1363bf452b11a1d00063a0b43c19b41df,
0x9c66d0dc8b8662165049879ef2716322c004d8ac8d18e754f943c19b40cd75e547dc808b25bb0097,
0x96c9722df761ece7c103af02ab60a09c66d0de1988449879ef2716322c008b22f40ec00aad824ccf,
0x64491021b879ef7c2d077ccdb39bc288fd8e1454fca0246a1640781d00084cf943c19b41df75e54,
0x6f2c2caf4067561cc48b002f8bf9849007464a46468ac5294f7548b45df9ce62c8ca19885873e50f,
0x15800144b9cdc53aee6c51b51159e87022b158008ed61d373f33c002472d8ee89cc4ac0020c635d5,
0x6747300097cb2cfb088f6a69f2b29a33c99cc6a16769309cc91ce6607a8315af48459cbd5951dd60,
0x6cca25c2388bd8f2be863740d7a4ae86e1e2708b1cc97cb2cf3fede1858d6f0561580052142cc72b,
0x8d897002177aebd6d98ed148b002e89494a53df97b6417adb7af9849010f91232cea1988b42d0df2,
0x24800926177b4af000f929e3225e0c22d51186bea51be6da3e66d708bebc3fd67caca02b800634c8,
0x6da417b48d612402b856000c82bc92469517b5ebba6bd6d89200241911b7320002bd1a77ded63492,
0x519522a5e8765978e40d000512e453aed46d45e87020714400158923e63225e0c85c8b54461afa94,
0x63d708bf2b54dbca992a37e2595a5b2b00d23dd7332a1a7eba09e6607a83146f48459c67ef51dc60,
0x5294f7e5ed905b371deb9133a43e1988a32a06868eebe64df2d0de9264e429b443892c89e1b8798d,
0x12cba548150000100a058260dc100692e50841bf93b3b1ac2605474bbef015b4ad31c27218490252,
0x29c9923e3886627635fa7c9bc332a663eba37e252b2a109f2e99815a0c1f07a2f0980003853a7f38,
0x15a9903a148be8311426001708bf508529f12f186b056000f84d2321440017f068ca5b6113424c95,
0xa1a3bc2ad27a4124152c86d53146cd17f0609a3296d84bcb328962924c9529c8f8e2194259e7c9bc,
0x4a6a999f2361533168967b508bc25c98560024285745479f97b6417094a53e4505e406cdc77acff,
0xd40560011e9494a7e5ed7ae41d0b0a6dc176cdc790184b4a868ec9529c99298e28e21989e1b495e9,
0x63955719c26cdc794a406123b29c9929a2289e1b8789c50a8e494937a553999d7741f0b302f8bdf7,
0xcb46b0011e949f97b6416de403fecd831378c861003063e63296c561580053d5847860001cd77056,
0x8ed21b4817066411ac004209987aa52703b895427412554c7400232639b371e3b26731a96890ec3a,
0x336370bed95c23e05ed2484a08ee6a26423896a50ec74002527af0a6c6406109529e38866221ac74,
0x7af0a6c640610ff22c9529e381d0560020f849df234007af0a1d1b11d0008bec00bd70b648b001f7,
0xc29b16106b75dd574ec254d214963b1d0006358a4586b002f27350915a4a6ea5b185551adc674c8d,
0x900ff18706c2e5b6114a1ac7493dd7d55f78bec05c0260024a185ba5565b1d06100252235c624800,
0x7dc6100306c2c5f6118e71e3b4fca6878fb3f6c0b75f71800090a157b4560002618056249ebc29b1,
0x4fc9929a1e3eea5270fd8f83bb00179c6d228026001c74858eb481925c008ed3f29a1e3ecfdb02dd,
0x980073450a7c099be6a06e1e124500002632056249ed555587af0a6c6401824a6e9842563825e3b,
0xc4e0b8d30f7adf792a2cc29ba6c65b61240255194e63eb00173fc9db48c824c501d18f4f9f47be1a,
0xc52e1aa6b1800088a710fc74001e4795e6971597af08c29b1b4ed206460002163d8267213583e2e,
0x719c26da3e9055656659611c77762c8c82d6f93e53019b286b494a0520742721a878470802e9faa7,
0x3d4ae00097719e5010ac0025c954f525c001831325c8d01060001c87195997255144970006082dc8,
0x607af0a6c4ae63a0b79ad205c1990460001c8719b68fa41966d10b62f776327dc19b28ffb36de,
0x8bcf51aeda77559508ae14aca3fca788acd2721e440200baa718000896290f6380821b0ef29a94ae,
0x7982f0ab4571acdb7851144005614f7e5c67960a2b0002b31318234721c6709b68fa59545840b5be,
0x90419b302f0aa2fb35f72e40014642791e579ad3b0ad275419b302f0aa2fb35f7144007b5f9b4ec6,
0x2b1ebc29b1610512e5ed7e51e90417b49dd8c93726e19b348c3fd8914400909e4795e6b0ad275417,
0x7366a08e258a43d8e02086c3b0e2a51800094a15985d314400099e076e4a6ea5b180518549209800,
0x8a43d8e02086c3b0e2a522c007b5f9d16418b8cd8dc177722c8c82fb4ac626e197c88c624a0cad9d,
0x74c8bb982f8bdf73363722c0026e19231893fc8b7dccd8dc2fb642d8f817b48a0cad9b7366a08e25,
0xbcd09bd4b913ccaa7d6912cef000da10e2233c005a1772a8b9001484fc99246a52b0006c0609098e,
0x6258f229f021a7fa1c440de6d3c800864f2a94980e21b9cc208a4233c8000ec908967308cf2002f2,
0x8bddd0bec2b99d5440007de2e3363754c2fb1ae6756bf0b63eb74cf3bcf2124400fe1ea94fb16890,
0x2a22355dcc488005394947d1e0005d2a67a9d869468002e45d2a59f6995d1b9170018e3c8f20022c,
0x621755455d1f4d8008782089e2906823a17177a517701fb48a281885d5515747d340011a478aa,
0x400e2191000089e2906a857a517701fb4da28839372a67a47d23ce1170011e12caaa8d547f537,
0xc5d230002d8f9170821b102a50ee2548cb91759f6984f1ba9f5a44b45c00701fb4da2b8a20e7f923,
0x7a5238fb3572c6da7d1700123701fb4da0e8a1374684f9ae9f01d23000b9175b52a59f6996246872,
0xb99d775553afd17bcaf33bd098faf5bda7e2e47f1d9a4bdc7600117bb8a03ee1e1242029a2706a85,
0x1242029a2706898a15e945d8a63dd57c2b899b3573917002f2735099ae6a1285558917002cd0a8cf,
0x2a56287df180e064e000b7aee33cfb878a0a7c49082270241a9aa85469230023e9f88a624a03f61e,
0x244b72d694e21b8784006ea59bc91242a663c1e21a7f4e00012420866278a41a73c6ea162d871e9,
0xbee6756bf3282d5a6dd7487b88e2d871ee87600102279dc203280013e9948c2f0b6e6b75bc33e9f,
0x2debb8fb878204dc4f48d38000b9175b54e228631ec32adebb8fb8782089c1aa15e92a56232800,
0xe21b10227c78380004908046866278a537068382602313e85a018f9aa9f2a48612e7aa6ab32e038,
0x45c38bc9092e5b513e9948c2d0beddb98cf3bc38000ca701fb4da0e8a1380bee6755bcafc2db74cf,
0x5e0958e0ac3b5107dcf26cc76b1ae60e232755ddb08380002f0aadeb35df1d800066d27747677d53
]

private def ch_5_1 : List Nat := [
0x329107de2fb01700e000b375577d10002d9afdd5328008c9dc776ccb09d52e0000bc768bdf721800,
0x6251700086b1aba26e197548c624ff282cdcaddf66d53cd0fa89cb8002420e0862e09b8648c624ff,
0x45ecd0aac626cff8658923038000f854d5f3ea270821e45edeb28fb45c000bc2db1a5926e193f48c,
0xa6421896290ec2086ea510060001ebc29b16108b528387b5f9182416cc17a1ad27a5dd8b2322e245,
0x10041a94918e03d894c52ee98a782b06e839bc0c45c0026cff8648c7c9a52e0000b6596dd8425638,
0x7a54148c2045e1b8793c102a524638a044239e9145c0089e291021b3142ec5ea7739230002086e1e,
0x6cdb46dd6d45c00636f2425176118b6dd0b965ab5fc5d1fda645c002e2c66de595c956775b4b2e86,
0x6118bbfaffbe7016a10c436f24250b4298148c00d16456c1b9c2860af02a45cf8506ee7a4ffa1ac6,
0x7293951800896290f6380821b0ec40a953a0004e02971a884f4e4000a8b8b18b8001b76d16d4e000,
0x6cd382e1462e00077dd063552002315d1416c1e9c2abca182f08ec626e19231892832b9a99bbc909,
0x5c5e92a55b48c008b22fb7ddd0b5425caec3f61e11e99084228a5170011774d234e9528c5417a686,
0xa96837c81c0d9b39b28da489631d8d5680077d52896296343b0821bbc90972aa50d03c9993913a86,
0x3b4cd6ddb06e584b48958e1239155aaf2ca0a8ffb18380002da6421896290ec48116190800e86e1e,
0x6c2bc0b699086258a43b0821ea94fd265482e0007825b0e15853ded7e64105d172e232775425d172,
0x5d1416c0937a70aaf32ba199b052f2425caa95392666a5e8238a4c745c00335236c30a45c00d1645,
0x3c32ba94995209c87820a9c2c0c2ba48c005614f7b5f9904c805db7612402573a8e0ff2e1d345e31,
0x37800bd228bd45d478aa748a888d61000b91744f67d5a003351b539002413233a888173fed2b3493,
0xb30ff275d7754ac186c23b4fb879013784929a82c4a9f4e63e3bc089b15a701fb5844f1555455d1f,
0x8789fa0b12a7c089b0230922945c0045deb7df0a6c5849009522e3852b426cd23159ed7708632acd,
0x45cc83fec00b699086258a43b08a1ea94fd2654845c00159ed3298e0b63e6cec03fc9d2b0613b4fb,
0x7b5f9906df6dc2d6124025638a6421896290ec2287aa53f499520de001ebc29b1612402548b8e14a,
0x86ea51011f001587b5f9906df6dc2d610958e299086258a43b08a1ba944045c008c8de8bc2f45d58,
0x2a53daccaa58c002e45d2a5a65756241963001c07ed365860e7f9fdce1230002da6421896290ec22,
0xa9c2319a73a7db356a82701fb4d9618384f4dd64003426cdbca0a9a7a563701fb4d9235860e4ddfd,
0x75cef1001854e8b22a8458c832958f7bc75a6964092736ce8248cb9175b52a6765895d4187500229,
0x45debc29b1612402548b8e14a47e3eb00ff276c62b0af185ed3b4fb86a1e7709f244cab984929aa5,
0x75cef6cf17a09e945ddc488b9175b52a6765895d41860001c07ed61489220013458d170022c8bc2f,
0x12dec2eab345c00488b9175b52a51a9ea768a1f63c80018023b74ff274ac186e63b4fb3ca1e27c91,
0x89de910018a2cce9986aa9cf277117701fb4d961839377f738ab4cb3c8002e55a174a9a7d9f5895d,
0x6a8b22a7e180f2180003fd104400075f558dede2b0616cdbc274ed3ee1e27c91a0a7fa68ef29820,
0x3e24222c00159ed06555561eb7df0a6c584902d22548b8e0a021874329102b2e62721e2982089c40,
0x378754e860904c805db761240256383fc8b5614f7e4b874d5251838001eb7df0a22eddb351fb79df,
0x425caa7c4f5c44e16da26987db94a09a8231ca258a55411420038aba0c510024a6e8510e2163da5b,
0x6986000060915da1458d9f5ca144000b6991b4218a59b0821ebc9090704f9b97113860001da4a2f2,
0x181c07ec7583a287f04e9d9401b8510005b175575391c1d4001819f16c5d5c4600004e5c5731746e,
0x85661995d7180007e5f2c24516e64f9f42d915da75dca5d0a0cac73674ed2721e220208a66608e6c,
0x160c843f3a8ca1988b09c28ffaf051b002d93e996e46d0862966c2287af24241c13e6e5c44e14400,
0x5685d6d69f67da612d691b9068a6357f5fe52c6e0002da6421896291142203a831d4005614f7b5f9,
0x22c4f22227a7c9906148a14edc486e0011e2a8578d5547f48b0005d13e0ea7dfd7f84b52c88000b9,
0x22227a7c9906148a14edc488b003426cc75b76453fe0cb18617b491b30ca6f1d7a68ef1b9c07ec03,
0x2469a22cb95685d6d69f67c4b198aa221ec8d5fd7f94b2200089ea706083a0caa001c07ec0322c4f,
0x1ec7d9f350caa0002f1b86e0022f0bc6e7e642638ca831b30b6ccb0081755bc3fd53ae8613bc9f,
0x175b5698aa89c9906148a14ed2a7129f29f7b04f8a0aa00020878aa83a287fa2b264188ee8327caa,
0x2e00075d9b549cd9b8aa000070229f22c00159ed830aa00c8b4258d6f1d7a6ade244ff18403000b9,
0x89e29a9c99cc948cd59b2721e3302cafcc60002086e1e3f5481cc99cd332d07505a16ac60a931943,
0x221f7d09b31b8033233aa1a19888ffcade904addb788b9b0aa909f231820878fd1cef2424b800c00,
0x1455357c547a6851440075dd04826ea641c1440005db7612402548f8e0517af0bc285fb4a3252893,
0x4e46d32aa70c06e0002086e1eca4fd1b98dbc90914451001bc75dd557eb87a428a3aa12446e001cd,
0x8e27e0d48a1b8518bc2f0b4ca00c007dc511440089c990f03686e1d5223b126220c49c27e82c4a9f,
0x9961775c3800038cef06858f696c6000e3e904567b555561ebc2f0a17e326c58e83184901b32548f,
0x1b800986653d5d783e176c1db25c5f003066ea4a1440096c2da6421896290ec2286f29a973bc3e61,
0x17c00336373180096699afc6d0b2a72e000902ca624198c88a776d12a8003fcfb4fc88002deb34f5,
0x1b117c5f001e03da162a8000e25b8bc5fc4f0f7adf7928aa319b01b82a3fee62b1be3ee1e2e020,
0x87a16966d11082d8bddd8ca71064a0b285f002389f85f17c00986653d5d783e176fa4f76db925c97,
0x5d8b8002ee3d58d14acaaf02ab9acc18ccc0006e5442a3d6e6b309b2e0007af0a6c58417c3d11c95,
0x2024f378001b052a7ebc194de0003d11c958961e85a59109f4889db9282d6fa2f9c4b86c0cc280a7,
0xd4c16a2cf2001f48784929904889485e8da3d5028bc2089e293794c6ce85068168c8ef000de635b9,
0xb68ff2bd76774730033b2bca73e6198c8f289c20cc21b87a853f5b35094c280c2350731cc0026436,
0x2cc5b699a2190849f13d6ec64001756b0b02cd402cc009286e0a8ffb98f6001be75e59a648a1cc6e,
0x508a0190f90643fb9abc9a82a93c4e5d5ac188fe6986400232b305ca20319b01ca669f3041ba86bc,
0x726e99c0c7be85675b33094c190008bc73636f2424f6cec8f85b54896292283b0835286e1eca4fd,
0x1b6258a59bb983b08a1bbc8b6ca50999ea5d48313e66c1cc00544f51902d96699228211b62908a1e,
0x9f4b3000f5636f2d3f548a5099ba67d484e0c66c5d4f918ae6699a2210840002f0b64f966996e421,
0x6359b768af29f2b21000bcb4f424b38c8f2172270835287a6c3f431a20fe000f9064afb9abc7282a,
0x228fe3f8000a8ffb9906000f289ea50821e244143f53f8ee85a38b23f800cec8f8588a21174280fe,
0x1be6e64f1cc003bc641ce2f211be6e64f190002124a2b906af0198c8fe775743d4526348400216,
0x6a2f2d3cb38c9093c85c89f5250a6c3ac840024a2b8cc7d21e124204122289c995217a368f537884,
0x2cc001cc840bc2db9a59a648a0862962422878637d2cc69489210008bc84cec8f85a40bf88abfef9,
0x89cc1a9d4cd4e8f72ccc0033b23e169008a579522be473e6327d21e3ca27080de0002fb9acc47cf9,
0x675ef86a1d0732989e6ca94100528504000636f2424b38bcde928aeb68cc2fc527d21ea66ca08104,
0xbe4108b22f17081bb01000010cecaf91c638c9f487b5389c20040002bada2fc5cbed7650b0118ced,
0x27e3b18c009018976c8a9642d6fa2fb298d2b85217000c2864211513d4cc6f9d79669922989bfaff,
0x151b2a14840021a87831080a69b2a7520b5190003d8ae7d06c87a9908104298c1a9d4c6ce8fa09cb,
0xc66c211d08943ba84699988718c001a5cc2f5a68914b4cdbb6ac69000af29f191a5cc2f6968914b,
0x19000634b38bef242463cec8f04e3285a954908a3069f12c09598647d0fd52142a2099298e289def,
0xec2286ea5ca410000bf0859d7be1a7d0fd1b8ac3fc690033b04c64675ef86a883f464002f242695,
0xbe701bed0dbc90c4250b42981170002e2389f835041b16c1513d45c18dbe966992286d1906989629,
0x40006d85e8d20b8bb0f7ae4a219f78bf0a0b715afd8d7545f0005f512347a410040006118bbfaff,
0x2721e54c492967308c248a403000106d85e17e3482e2ec3e4a74df78bd8d0b714964950400090410,
0x6d85e8d18e82e2ec3deb929f78b22fc2ac00bdb1b49dd24e1690074256383fd06276c62b1d71f050,
0x3fd079585c00244b4dd6140006ddb194c260024a975ba04000c1c2600c512aa5b25f13170108f817,
0xc2b2609850b2107959ba93e540b45f0023e05db617a0f8bb138d18e7adf78bf0ab0013c9826b2050,
0x33a859a44c026a21900031a347dc63001b6178c68d20f7dc5e0024105db617a0f8bb138d1eb7de2f,
0x3cd2589d480821e3ec640018db32f221509559c76f53e53348a91e93042e86f290a627a1c542f8c2,
0x3d46900063719be7098619151b50f51f959214ffb301904ebc190007adf7c2ad104e32190f554ede,
0x494c10ba1e5227e2703d9c47c000f554ede3cd2589d480821e3ec7c0006982c8d1b800719be9564d,
0x719be7087c546d43d47e564853fecc06413af064001eb7df0ab44138c8a01f2cc2155671dbd532a4,
0x66bc3fd56565bd282a41d0c10ba1e9f84221000546d43d47e564853fecc06413af07c0006e18c64,
0xd4abc9b0412d2972100006484af0ff559bda902e86e1e3ec41522971e46664484002ccba88521800,
0x21000511e91f1b0c2884218f53b17475ad7215566f6a43042e86e1e9fb2989c3d25225c798abc80f,
0x1e989674ad1b065a16b1af00b02c0098e653d4840006421263994f51900018dbe211eb7df11c2b2f,
0x2eebc5306502c00bb9f7511515d1e97d21a879b0759ef1242e0810486629c2ad7a929b5e9bd72d56,
0x6f41c4bab5aa4e80c400210636f80b3d58d69c6c7dd447d21e0b82041229a929b149bd72ecaac5b1,
0x51151b51e93d5d6636cc50959b46f214a258a47a866214243d8e020d4a1b87a7e0ef290a031a866c,
0x6c092fa6f10c0014a258a43d8e02086e7e0ef290d428a85246f556ad47a864e834aa99a1ce0a000,
0x25238241c7ad4090018db32f24242854ede10e191e9566f6a40b82986c280004910e1b87a97ca627,
0x18dbe719c2b2989066320c5eb7df0ab44283d553b79253ce270821e1069706c099be6c2f8ec6293e,
0x84a171cdd89680b001c849e1202c006ea4f951bf0b62f859d8027132106923404024001786402c6e,
0xc40016eb4ab4d71f5a40c40062894a667e070899b1a5d499a671125f9ae1f4280000b98e643d5da,
0x3914d6f443a17330c6a109c280005414d805e5262e92955043001b3ccc4c0296f9a5ec0c5735f929,
0xa843100298a683a1480010c31a1431002320a2f2d4a6c2d01ca8a990f4428961803dd17bebc106a8,
0x8e9fc7864c10c00a629c110c2072929bdb303285178007f8e698a4c68d1214800148430c68509f33,
0x1755cd7e4a4520003d1089439225862229c54d7bdbd6945e10e856cc4c0296f9bdec18852ad93b,
0x62894a667e070896945e6699c1f5126b8280035213a6f17800bcb5213a6f2d34f0f443896a874443,
0x192f218c640004e1571719000068168c81a0019a6731f18c0086e1eca6277d31e0a019af04114843,
0x46c280029d6f425aaa6d0ec87002320507d1571702a9aaa9bd1f4009f11b551572ac7d000522ad6f,
0x759760a0470802c11a3889e299f8363ddd10d48906a856ce90191c07ed0e8a0871300ac5c554f554,
0x7d21ea64470a0003d5da3b02890247bf9f487affbe44708229a64c01b2fbbf302bf7030a000762d6,
0x2270fb2906a1b87699a15057bc6d6ceb00d9761fad6760af729280d800c84640d8000a18d69c6c,
0x744bc5da8c5357d2ca8503c006358a252999f86d0708918c5e190005d5732c2bc0aad71f97614855,
0xc7a1bca455002f242436000360821e3f455192f21781c2d299a883d108a28940faf02a106d7aa07e,
0x8e228a667e1b4352245589f29068f786e85119056cc7dac290066bc0a81db5f170b0870286400020,
0x1885b6b5a26991403c005d57e189a2699141880089e290f8bfa647d001c07ec366358a4a0ec43894,
0x1fb21afeea0a81904ebc0a0006c073c29eb511e90a06403cf563486066bc0aad71fae71f420879f4,
0x8618f7bc6200238a667e070352258f1645900144545673d42869df48784708229a647d301a10a000,
0x86e1e4f9656f728166f230b1b896990f40f000628e2999f8590ee2530089bd19cbd71f1640010894,
0xa1e6909432a84280014d0c5bd0a00003c287adf7c470aae013c8232754f554ede3ccc989f1ec8820,
0x545b01cdda91dd8b59d65d8521385e072990f4428961888a717bda50a23210c390a0000a0d51e4d8,
0x87b290a30a6c0130c428000f5409a70e400545537dcc2bae99c6e250f431001eb511e97d35269cf5,
0xae1b004e32545537df118f1d5327224f965165bdca043002f20a028002278a43e086990c4000821b,
0x1cd2869e4718a38762999fad60841c8948975a6e0ec481161969576032833600a5369a6f4280030a,
0x6358ac7894ca61ba64220a00003d030e4310821b87b290a05569df77d14403c000a0437ad44545f4,
0x4d53c44c9c81d5c893e595f4165bdca0430004708a99088000d8281cd5154debc2b20c78f30a000,
0x3c00511517d07369eec76a47761d6b585200043511517d0734a247bb1d875ad610c007af0aae1b0,
0x7ac13c2828001b603e2c8bd030c4390a02286e1eca443bc8527af0a6c01354f1530aeba671b8943d,
0xf41ca6411000549d685a0c210441fc4aa203c001705f02653959bf93c0bc4c287200f024008d18e,
0x24f329ba0a81198e6476811001ebc29b004e328332063486736eb7de2fb00228780f54dd08966e,
0x2e5f78bc4f8f83110c0085b27951d80e5ebc29b004e3283320b30860be2f69df70e40098e6577c39,
0x6cc396fe4f046278a5ba0fa56a64c010c1100263949da148007af0a6c0138ca0cc81a121af20d9a7,
0x141d8ae4110022fb0103c9ac815400baeddb790310c0085b275e254762d275abac9885b283900028,
0xa1a8301c1fa885900240320850e400149ebc281190417098396fe4f329ba0aa56155f7cbeeb21644,
0xb7ad340c31624208787a8644889423085d1a64429c4e1629cd1526f165b31362ea705a6f6aa15400,
0x985595ad26ea4f799bf85855000556fe16c9e54760550024f32b270a8557df2fb743979de678d53,
0x3ec0b710303c007dedd0c40f0800f0022fb79f7178009045505c550008d949c576a4d170007af0a,
0x3e16c9e547600f001bf93dba0a94d03de754a258a6400f485a653f13e3e3f61e0880f001534945e,
0x56011171ebc28550a0138c9b3709c571db08318db32f20d8b903e566ea4f6fe1679ad1b481703c00,
0xc9e547605600256b49ba93d216fe16559d6aeb26216ca154008545c0a000159ed1485c0440090955,
0x4c13c4b5245f000e91505f022851345aa684d00299a703d8944d1645f00244141d8ae45e00216,
0x540016aa1a68279b43d8e2994c85faa05a000627ed0e8a18c681c3188006719a449a015c5d5a062,
0x8784d628e126a19888377ca727446205441b742110a990540016a86a0490a869a09c1f9b6830f415,
0x7af0a1602652855159bf93dba1792acd953c99074b240626c8535bd71e0a8bb428c9e33ea270821b,
0x74421a6442888e74f1b371e86534123926caa01b15400a643d10a258882339e6ca481b07ea213400,
0x1540040c31902c708a1e155e93aa866cf331341c0866c9b81d02a9a6f54dabcc3134005049689423,
0x3a9ef0ae86a7333a84551316c5b85d6d5fe83a2d8d5f8154006719a1dd6e2adb25c45d8a2779edf3,
0xf8478962786e1ec78428622239c556cdc7a194d7a412391414aa44746a80741b9b05a0013ca49e9,
0x1900052639ab5d21880086e831101e17e6609c5f0001803a27038000ac4407aa19983417c00a643d,
0x16c5d5c45f001fb439c08a0770004f191715395747064001ea1385b99834a0025189fd65e58989e1,
0x535e9048085066c4a8963c62507644302aaaa0e48e05f124201190586627625f2190776719a449a0,
0x624641e44f5c56c7a84e40197999a475027346ae09c006719a681121e40016c5d5c464001b371e86,
0x1715b0ab1e400a19e95053c4a8968949839e2786622910c0c7a8108a1b879f2109d6a0d45110fd,
0xf8980f2382242023cab1319753aa372487001495511c23c0086e920d02b99a9a0288900227c7887,
0x1ee248720009c00a69bd536aa30c94000980f08912619889f2671f150e339e6012240013c797ec87,
0x2384d8bebc1680e17c27ccc871dd9a190796d6287a88989c2286e1e0709402a6e301a0499508c1d2,
0x3f05a2ac4c56d4050ea23a8c42d26c17c004f53b7e1fe8385a0022d9ddfe134004a18d62a453ba32,
0x6987b239f387847082df17c0083a2b7f88e0005a2ad4050dcf7e21f839fe1ec00768ee914478784d,
0x17156ca9274004f0e715291a0c448b22f0e81fa72aa6f41f001b31e44f175b5a643d0fa2589c5f,
0x138a9022990f84789e1e3f49fb1c150026f9b8c52a400a643d10a2588a71315d19bc1f06cbba889f,
0x40c27000287e41553f2fc270a709c571a53959bf93ed509ef20d85fa19e95052a911d679d459149d,
0x2250f6382debc11675a0f2a11c00854520a0007e5e9c2541275b9548c52ec4e9166fa881bb1ebc,
0xa65bac9c3d10a22959b79c4274f01f39c5474691a0e401122f1c01f001bfc9e540b6bc1041ba5c1b,
0x8886439c8e4f1b53c4277fab4581fd12aa29bc23076bc11c00946586e027000a9020477424506e4f,
0x6ff279504a915da75d8d1500006c2d9bebc1041da5c4a0024fa65b94a03d0fa256358a914ee8c842,
0xa0e6f9ae6e08e2f1902b09c703c53c5b0e788a8110997809d4ab01f00094189fd1c0008382709c00,
0x7c006358a2590e8960e7fa2a81dcf11c00275ea1381f1524f11dbac9db94a00e13c08b558d62a45,
0x882d951bfc9c1f0021e07dfb0d9c011db993e546fc5475e165c9ce915a106c2d3ba6caf04107697,
0x9ec8e7a047001b56bd681c000174575a054001fb7008e8aa07778470014f50458c270a07c208bedf,
0x9ec4d14df850cbd7da2f08c599bc530021615ad275b26aea2f31aca2142055901a0c1814c4715070,
0x78943c0f18ca7a51cfa2f67b27c008966e0f6380783b25059000218943d1163811400a643d0fa25,
0x14c0e0228319c9427da169cc041e2f16467000f08b26b27c9f000678b5fe7f73819c001686719c00,
0x3e0a97f8bd6b6334ac530022fc9907b20ac0008e8383e8e1fea67388aa077f5cf894940ec9f001e8,
0x9585e2b02019c53174571511e07c006d5af1c11e19c0027dfb7a06714c0e022833a45954d605af32,
0x53f096cc7923cab55d4e470530005815d4f528544784700286049e907debc28580994a11dbf93dba,
0x8388e7f83e8e22a81dcf8943b1529a6f56d6fe4fa65ba250540000a1326e4edfc1500017447c29eb,
0x1c1a6134ee8c8340f33399a9a028700007b7cc700024fa645f4a03d0fa25914228784d3f07b17c00,
0x17dbfc9d6d951bda907b878708943d8e03ba680a1304a915da699f316854000200badf1ec0086e1e,
0x19db3d0a2c8c82086e1e1008e135f87cdf650c1f0030a7ad4fc25b3151b5705c015000151fb1e44f,
0x63dcb3669717c0010232ccc3c0d29a9980a16800529b38bb423363254cfa1500007c531505853d4a,
0x168001e44fa65bf85a53c9d6d951bda905a86c490ba1988a45bb5f2769a66b514689d7bd541bcda1,
0x8c8218bf3321c5f001bf85a53c9d6d951bda905a86c490ba1988a457c9da63da1635cb75e97504d9,
0x878401041b9b297074870018d628981c00015058c270a6cdeb17c3616a4fa65b94a2d56358a914ee,
0x1c2450d8c52744e2a408a65bf06e1ec9e54c5e2f1d49f001b993e546fdd75b6456f475a92bc0ba1b,
0x6f5bc0d9563fecabfaffbe6fbbf302bf7032ac00549d72b4001d42e8bebca6f17074ab0013c21d52,
0xa8c1e104006fe1694f2715972950ad91475af0ab86e1e1004106e979b01d06c002ac2e139cea909d,
0x7434636a3a00f17f4251881d001fb0d88f09d8d7f4eea8e6c074750021ba0c408c8449b03407666,
0x6b8720030a7ad4f5070927c1b93e996e44f02152b56450c62faf04111875275ea13827c5e662a66b,
0xa8eb054eba7f4d825862a026d094250016812ca8ac10869c723ccfa8c87200153580f89b27c1c92b,
0x112eb10f320d08568666ae8f00782ba681e0004911a197c8727ec364782763da16744b240981e8d6,
0x15ad275b26aea2fb2885559bd406a4a0c300740093e996eb2713c08958c0178ac0961ba0c4110232,
0x6eb27022563001e1909d9ac4e06c000d90e6841e0005fa18127a41d1602653d4a7ac67079bf85b27,
0x8784a07800438ee8c8640740007e278a43e062380745d14c47a1b0a049e97ad4f5070927c1b93e99,
0x749d631ea8a1b570daa5fdbf93e996e8c09581e001a1635b921dbc93e54a91bf2b6165ca457382e,
0x9d1e807c0001c08a65bf85b2715a9bb49d6c9aba8beca2143055a83404070030a7ad4f5070907877,
0x6eb276e65663470300774f0637c9ef8840700286049e9078580994f529eb19c0707c5d11c0700228,
0x7ca19884e77bd3c094000f8702262fa66921141e002278a43e0623801c5416309c29b37ac5a93e99,
0x86e1e1e7336d6287a81e0946309e990f44289618889d139e401562f40c1e00094070c002a6e09c00,
0xa907b09dfb702280780067c79769b532e459dc7f09c0093dbac9db94a256b558a636451dcee8c822,
0x7c83718e7209dbf93dba9590774640078008585675ad209c00c29eb53f096cd38079bf16b275b5bd,
0x2237e22d872000ac0014d8c078580994f529eb19db38a20a31a2ed08cd8c9fbc98507558a26a19,
0xa92830627b0accb7857f0600093e996eb270fa569ec5e2b02086c2b749685f126785400e5d4afc36,
0x994f528670605d11c180018c07e28021fb7a0366fe16c9c5609ed2c9aba8beca0821b215566f501,
0x9598a25a2574640320fdc855c00c006858d6e64f951bf75e165ca457382d8bc4a8782007c00c2858,
0xbc80707a86049e9061eb53d411630907c77075da2758c915ea8a1b570daa5fdbf6de4f08a1e6e9b9,
0xcf2198862539def3954701c000040281609837040180dbbef000e4e0400903c1190417054287e41b,
0x28e2503c0061df0998dd8e03d895d0b26c40bc0f001f98fd87769d301d8201c00854521700900339,
0xc92e205ee3741d78958228c110024f6eb070240790955560ca4a1d373582b0c1703df78bc2fb11d0,
0xc9c56951db024118fd87769e5c92e205ee3741d7895820f63837d5509409001f990958769e57de2f,
0x909f90540074d92609e546640044008fdd364982719168b80f00009928106eb070240003dbf85a53,
0x5e3e9f8c1a92a76f020879553f7398855f7bc09000602481b001f9561f74762fc34180000f04615,
0x8580f0000993984c1caa96c1592a4f9f73b85a402552d769cabed8dc05d706c1861e2e71b0db8e2f,
0x718736480400097011c601000cee16055c81cd92054000548d010150030e7e6340540003e4acef0c,
0x8f9d60bad7a907a6f55604400c1c5104000928106eb0703c0093984c1caa96c0f0564a044047e60b,
0x5417060208bec00b415002278a41a1be8ab2840218180023e0b62f08227ca41aa2815002e35d017,
0x1cd82055f78bc2d8f817b8cf528e25c906f05400511f4c8e1a879ef126198899436697044f5c9065,
0xa5c186088075e3eb8c17054000622f7dd447d0d987a22124180002d8f817b8ca32b6250600082e43,
0x7400760829001b001ba93e546fe1615815210697946ed1415001f9055c67960b05400055dac91ca,
0x1521f6250f4a38e22f37c208793e7d01f000a11b2990780072127c1634639f78bc1bb101706641,
0xc90260012874dca6081e8f81707ec47601b8be407dd447d21e1242088a29364dba7cc0aa2b02981f,
0x7afbbf301c0afdc0c15000f528e25c906f09c007dd447d32386a1e7bc2089c1aa2b2905ec43d47d,
0x8e219a64df0dd3e7bcb699c1d0001594e566fe4f02c070741f82e43918737618209a2f09ec405e3e,
0x641b5481d895bf0f43f8e222c9cdfa5d3e36426002e3b12c906c1b00017066410640054a250f43f,
0x100f040158fd87c25da1cd8d60a4d72807099c871a53054006642609800ce407866973700700086,
0xc763472216c9c28b0436002fbbf301c0afdc0c2b00151512d43d5ef885d6b15592147a6242800009,
0x3d5d7951be6ea56b8567c86e4ba813104000d9c578e34638cd859d5065bfafed00e4130d8006082b,
0x1640802000608e751d52396250a0000d99910582c442b544f52181d6fe16c9c28b041d0007154634,
0xd8411304f6bd490d800bc518bcd11110001348e7e1f37d94310400631a070d144be770d800a0e85,
0x380a74f16b4fdbc30cfd8f80e0200a11041116680d2a10d808000d334287114001745b15d4e10400,
0x99a692c62731c0e000f5335d7953246f9bac9dd08962995ae10f43f120e58e2328be996583b30894,
0x6620c3de2c8cb0360d130fde26200571278271454fca06f66da84330140001604822207d405001cd,
0x715e3d08cd8ca16544196fdd5b42bf04c39014006640854d51350e71e1f0a1d9629c0ebef24c0702,
0x6fa2ed0a32066e34d5e4858080000f040059548d3d64d98dc50140007739866211261b879ef0a005,
0xc7616545db928ad89476b683d8e1dd0ecdf50aa50943c4facc1d1310140075d519570f7564a1dabf,
0x4c2b20cc00649821adcd998e13763854c3d894ad0a0000164e613072aa5b021926086b45a2e935c8,
0xb7488901897988cb60360003c0eaa50e800859e479a2e565c76f3556243386c468bee00b43600078,
0xa148b0900089e2905823a166c22c3c002660d8958e03a8b23211a1b878191013ab26a508c2d24669,
0xb35c76f2a602824799258ec2400142b60cf3b7556248a0ce1b9f8498641723232b42c90f0240326c,
0x2d0ba2fa9c200b800b42c90b63eb802089c3c05812a141200095091e490355b6061484240022e,
0xbef0109216791e68bacd50ad871dbc33f55a99890283386c498648c8c82e8fae005c2089c120f812,
0x71dbc4b04986eb21e0120021690024d54ffafede0bc240006171d2131ad80bc240024a1d8ca0d9cd,
0x87849888da092bfa64220c06da9c120002d0bade1b466a7c240002476de479a4a1d8128bad8ce619,
0x1bf93ebf6e82a958430900093984c1caa96c2875dd554c12666e305e3eb88a29f8359c1ef57cfd,
0x8e0dd0d4d060a8775dd5953390df27ba9bf216bf06c000c1bf091d5b0c1b05c1b00056b8ae305c30,
0xafc130e405001820ace1736660d400335c560952894df8e03d090006641b77f24735d0896669a03d,
0x5ec40d80078d15900120023f61c0553e52529f00480f0401b091530d5d5715e3d0a32858196fed0,
0x7d13e0f00053e527e5f78b22f909dc049820df276fc36548a38943900254b042fb1437000cab0c2f,
0x95435294e386df78b22f7e5dc0d2270dcc2c9e996fc3f001df54a258a64d0f4a38e22f0821e7e4df,
0x15354655c8df78b22f7e53e82dc871e53c9e4f951560dc2d3c0f3b02b53fd25b80410003c54d51,
0xdc006082b0fc413d64d7e60b90dc885a53c9ec10de2fb15f7b51441f1d67d21e62559126191e837,
0xe551954717e439000f598f247e47182d446f9f486a1e1f5ef0822f614270e4000e43771412d160b,
0x10a259c423744e19bd859e1f01e1bc9a6a1a707a1a2e43d01c000210726e070000e652909f90e400,
0x290e032a665342a38adc0700054c30c8dbf93cca6e82a95ae1b01030c6406242286e1e072990f43e
]

private def ch_5_2 : List Nat := [
0x8694c7bcdf614210014f9494a7de2c8bdf9773247341c741d7896540f4a38e1bac9d8565a566fdf0,
0x7e5bf0d8210003907021546551c5f9070003d5d795263c93277e5d0896296fc710f638a6544309f4,
0x89c7d069bfa2a53c9c561f329b281708c00546557e71108c0094a427e4220003c0fd51954307de2f,
0x7d21e77449889424c42a0000f04037071820ac21088233d4278be637ddf9512437d32386a1e7bc20,
0x22a380e91f1d1314f89ea103108a0b7202a0003c0a1530c8a586ea51003100259b802d0c000512da,
0x8f8380d800d160b0c800721be96431001926091945a406264d76df90a9f78b22f7742f50acc0c095,
0x7e6430d8818bdf7511f4c8e1a879ef12420866271f41abee8ac06a70a42cafc1a00151b8df78bc17,
0x89ea5030140ef4ea000c001e6495218ec2900240625ddb608c26e1908000088326f8319649725638,
0x8e18e0e9bc71c0c6149e2961ba1014a969a05834a0e66028050003bd3814001f00ce1b99883ac899,
0x2aa5b0a81a75d5354655c8df77562c8bdf94f82fafc2d8fac005ee30a6d83fe4062430081db22895,
0x1d754d5195723755f94fac20a40a0000100a058260dc100603403be2febeb000540508e4e61307,
0x76df9964958e0363d4818bdf7512da7d21a775efb499405c8a9f80c00009010040000a088320c40a,
0x18666304911aaa10ba1bca40c0002a0280c75d51956e37ddd58bc178fab80b40a000220ca4625dbe,
0x75429b0808001926640875d4f9494ab8dd57c0170663e8cac2ae2e228a38d09dd24c2dd562f9f9bc,
0x514f545c82b6258583d8e1db928df1dada095ddb32d2064040031d7c14a0a0140000875d4f52953,
0x20000040281609837040180d00ef8bfafac000593984c1caa96c0402a3f61c0c021821ad169362e,
0x5441904dd5c9808001820ac0802a52529f00903554c080031d9564d3d40a0014f544f50924d0941d,
0x39f2465a0c8c8a70641317ae30380075ccdae5be05eb8050009494a7c01b03000021c5d08c633632,
0xe53d513d5d70525498f246e81d7422559f39864488bc7e038007540c05153955f0077398640e,
0x9358272807099c871a530200002199039820ac140300a0200053d513d552896630f638074df09414,
0xc9e566fc1f028000040281609837040180d00ef8bfafac0005c280403c108fd8702009c25da1cd8d,
0x761bfb101e8f81702800959ba93c116fc0a001da72a4d01c0a93e54a5dbf85a53159e506007001ba,
0xb11d8030002105602dd8951ba02c007e643510137d21a879ef126196500a3d6c5ba87a0280002856,
0x1820ac070c80a721c694c070024602df9029f78bc27031bfc9c569531c0280093c1e8f9ba05e56,
0x8260dc100603403be2febeb000170a0100f04008024071cc32049d393e546fc808f9d715817b8c07,
0x40281609837040180d00ef8bfafac0005c280403c10020070dc1c6082b08422028010000100a05,
0x0
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1, ch_5_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 1096 100 0x8000000000006f000000000000de00000000000bfc04104104400500100004004104004000288a08000008a888008222082000808800802822288a0888c0000ae44000000000000000000000000000002400004000000020000000220020400400040000600020220020104d000200dc08e002000000000020000020800000000004000000000040040000000011000000004000000000010141100462001140404400000000000000000000000000000000000000400000000044040400080000000000000000400400000000004000480000008000258000404a06420400414402eaa629bed8200a080150134800000000c486000000000101801a71900000000040000048c280000000000080000000b5a2c2a1605dc06280a3000000000051110111100000000017373233330410410700babab3bbb041041c56aeeeec88088a91441040548451651430e7aeae81011111228a28a28828a20828a28a2aa285d999d9dddd980000000000000000010400010010010414000000000000400400400000000000100000000000000000000404000000000014504515415541034c0050d405be26a8026660a8aca8aaaeca82aa88aa628a4e00008844800400cee8ecc8ae24460444462aaa2a22aaaaaa8a022a48024a8e40c22c040c024aee4e8640ee4cc44ccc4c47bfff3fafb2b8fffffffff
      ((0, Nat.shiftLeft 1 136) :: (0, Nat.shiftLeft 1 137) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 137 (fun hT_137_0 => (split_var 126 (fun hT_126_0 => (split_var 133 (fun hT_133_0 => checkRef_sound leaf_0_ok a hT_133_0) (fun hF_133_1 => (split_var 131 (fun hT_131_1 => checkRef_sound leaf_1_ok a hT_131_1) (fun hF_131_2 => checkRef_sound leaf_2_ok a hF_131_2) hF_133_1)) hT_126_0)) (fun hF_126_3 => checkRef_sound leaf_3_ok a hF_126_3) hT_137_0)) (fun hF_137_4 => (split_var 136 (fun hT_136_4 => checkRef_sound leaf_4_ok a hT_136_4) (fun hF_136_5 => checkRef_sound leaf_5_ok a hF_136_5) hF_137_4)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
