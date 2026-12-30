import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 67, 28, 37), [(129, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x7b9d57b4337c1fd6d585001f6745ec7ddc16d5fb7f4337b80076de47d9d77bdf8744337d1ee705e4,
0x691a64e800b113a4f2c5b193b4f54a358d6001e4789f27b9d57b4337c1fd6d5a600185699e4789f2,
0xa1985001e679c0471404001e37d5fa6fd4a001a14111f67a0765c3ca04280aa174f000614d6ae983,
0x78df5759f17f1b378c007b1f40cdf07e1e27c5d6769f578800741f57e5da6cde17880089103651c3,
0x7e1e3769e17c5fc6cc0400181688047894a0cdf07e1e3769e17c5fc6cd81001ed529d4769f152800,
0x1d63a4f57619688a605c02ba85e10016b731cd4d1a200168635335a58e6994a000047894a0cdf0,
0x6c0178b5e4002b7561e3000f93fea15cc2b95a5b961910da07484fb4159d30d667fa33205c558de2,
0x58e37598897980001844785e25c21a8899a659973d5054de006fd9958d66226050c1e36cdae8ea33,
0x5e05a04260aa178fc2887c2e0da3aa8db06822c57cbc788005c21a8899a659973d5054de006fd99,
0x7622f78800798f95ce5696d913ed05468c3659e2785d88342c78400789fe0b03f835e36cdd28cc3c,
0x7199470e0595a5ba003c0e207644256ea45674fb4163f07827aa0c304dd280c3a856b755820835b9,
0x80109759bf665c626ca98dd668aa7f0f08931d798cd478f9246cd7d559b66f248784003e6213fd73,
0xa2d364922e6b97d1360d0bab75863f74de2001f07e1e47b5e17897086a2296d9a659975ccf541537,
0x7897086a1e88a5b6699665d733d5054de00425bf665c6300a98dd668a95f0c8890e8c7759ef51e3e,
0x6fdc50fcf2a85c28142d0ca6279c00adeb878d490fe156eab9a10a1524007620d9804d0328879000,
0x58deea84407c56657c533012f71e779e4c478400675a081ea30f1f10002d960810da075999d7b800,
0x8cdb3790000f03687e810a1e2001e10cde2798f93fd736525696d91484fb4151a30d8f659e47f9e7,
0xf9884ffa85736525696d913ed05468c36594978a07791d88344d0801a86e470a025a1149001fe,
0x7b1f40cc06111f07e2155257086a1e88a5b6699665cf541537759d0666b75856616a300381083549,
0x672070f205ab9c279c00785e3829e40f1e7001c570a058cc3c784007714a68a6899dcf7396d4e1e1,
0x715e379c000f205a042a85de2ab1c570a087d40067dea8199c81c3c8160a709f20019665dea819e7,
0x5ae5d614003b4fc1d9f42b5fa001936e6847e400a060a2842886d1a5d9f6001e788970645f5831e4,
0x22440dc37e80088970645f6616213fd9470e80825b9614005d96d86c3a0a1852cdf9462097e973,
0x785e10020c791c5add5b521bc85d8565997819936e680a140a8c1fa5c21e0420d03a6a02c998d585,
0x79e7001c58220c70a050f1e1001e76143c815e165a22a05700aa170a21b5da213fdc36140081a0a,
0x7c0330c9fb5d9e73e591635735ae5b79c0086e860e9fb001763e51a5cd6b11a5691838094149162c,
0x9895f97d4a73da3699693f5077365d5cd153b4db1da391d800884ff70dfc0020964e806e5486cdb0,
0x301298a5f529cf68da65a4fd41dcd36e5d455737f40064df9a2148121f07dc330c80c150127d1ae,
0xadd486f0658363e9756b734fc455282b5ed1880b9225f73e773adb56e15702c005cc4b4563e00032,
0x1d8000f207831e77e9a065d902ce22645fc5d96d2be1b854285fc763f90246194a21fd7c1f8615b3,
0x681765b61ba05910a21585c2a830a3521b37c0337d0a71da881515f1f8ed5cd6b9740b0019464d18,
0x7c1f8614658344b4d1a369a105e9c151d28000bf1f95f4a0005cd6b96ca70000b8160a7e9fc65a22,
0x46629704273cf7841d17b1c1108004dd6631de700105a80999aa5c73c9099dcd3f4eb498ad7d128,
0x921574dd66585e768614951b51080068cdf69a149517d71d4755c00491e768da66016e51d5798410,
0xa2ab6f1b9a169f4a0421f85457c0b001f07e1856cc49180427366796e689804b76523194903d5b6,
0x99c90ac2ad0e8420000b5c16886a1e8899a5d99665e06829930f20c29d09718a98aa7f0ea155e68b,
0x574251a2454a00010970644f94757686d970ea150a17f7e55d1080087976424f930168971cf499cd,
0x9aa5e95970645cf0e11dab1976402d9894a68da65a5223012809a4508a170a21baa176108007e684,
0x2fc0086d764691c37cdd96907045cf97cbf00206829930f03281e0c6cdf76b8f52fc4757c425cd6b,
0x86d5d5da213fea86ea851505557c55000320e262529a3699692fc3a85428a10259163f078130522c,
0xa20121525f57dcf2fa61529a36996945d0736c42001735ae562fc002fe05a043709a4508a170a1f6,
0x66a1a1540088970645037d607674550004263d9688970644767d6ac81e0c0b4552fcf93f1155d96d,
0x7a5e102de3154427c1b38303c8299688970645f502c000cded10842001a0155968283c81d9d40d70,
0x5c96a96d28000553e56729d28000f9469735ad6c97476001755d91a154005c96a9744200004525f2,
0x5ae5d1d80035abaacab3ad2b56040b4a1705bc551d96d109155cd6b9740b0021e5d5764a16829d23,
0x76da041d036619d81c3ca04280aa17574006497169957000285fe9a524004a16f154765b44245573,
0x5d8553e4ff5be1a889739a997418535099d81c3c0da05a8dfa1540086e1e5bd574cd846993c50d4f,
0x755ed7cd9e81c337c1af7445e6d1145c40076c4e834fd7655d002b2acc7600055ac87615400ae95d,
0x3e6213fd735c55786a229a997418535099d81c3c0da05a8dc35c400471776995d50d40686c041d04,
0x2b04900217a0c2a6ea9a64800a05e285c2a6140076d40b01d57b5f36bc337c1d1128494504900176,
0x31d4353dd9835a0676070f20570df161598261920a02019a9a4f97c74e478fc1a7bdf8744333d24c,
0xa04280aa1764800262170aa8165e2440d9265192000285268165c98000f9884ff47194a204941cfd,
0x74e663b89312a887d400489072c4749314c1a1e7001c3718f3701af7b1e20014bb014b001927e997,
0x410c71e800215e776cc5502c1161d57b5f30cc302c5f0744fc5cc782f22c7d63f5f14cb0de700014,
0xa228312a543b8f4164c25d1d31ba669014c14d7c3f1e7001fa681975094fa053c0a2151ea0d79d00,
0x755ed7cc330e4300c5f0835d179d944645824df545d732f2668b0260dc148fde7000c25d2667d400,
0xa0d4f6e874531e7001a05094f4f1a679d2241cfd14cc71d0c45d10053266214680ee4c79c0076d40,
0x7660d2f9426819d40c550020564a071e898855e7a059789103a69946ea831e80079e2440d1f6519d,
0x6781169a6a5d09800055ad076aeabcaf97186e1e55c4952c7a0f03a81e155fd4cb0ec1501db488fd,
0x3a0d3504d51a5323a0000a439931f600100410c779c001c46e401920014cb0c71b04fa401407660d,
0x1a4003a14e534d51a5644c8514f4721bc8240451000e84ed3f33ce8000e84f544144d51a5323a000,
0x9a81114e0d766141a4337b5d5025079185a6d52f2a46f9301e1462c1c800214898146f001f0951b5,
0x822c14051850a91a50c42432814ab5f24b8fdd314400261799fe8a6493e79d9e161a65dcfa74d74,
0x1a6140cded209d50246e435b57de46745d33acd5001735d12426000850691a4007b64c754820001e,
0x5e67fa2851144001b86ba293d000823546ba2932000eb429d17ddb54040076dd93add7745ef3a000,
0x435313ae106f8506e1d79222e07051000e81a6140cded754094c45a405d3919b5434581bd324f54c,
0x6bdf78b4171c8006d1f07dcc06bcf61c8000a07266da65dc989a81114e0d1453e5006b4f5db7668a,
0x5dc9830400660c7698989a811835d93f50a840c16fa0785c51304008a872aa10c425b15ce6a14cf6,
0x66d9e79d640014cb0d32001db3a20d138119a8986999b661074c4004f94076cc141d3166c5369a6a,
0xaf2be52c72306c14c5325e67f0da071461585e890ea05591a65dc989a8111a42235481215e714400,
0x2bab12bcaf971668511c8001557086a1e8899a5d9971cabab105115400ac8764a2b41c8005094f,
0xb928001b4718c1801e63d4ce6fde3354001484756cc1000531f93011c9578d3648dde7c9e17a87e,
0x6347e0019a5a0a796c7e3562a4a047306b711c00416003d5996fd5f8dc3a0ca43016620b4b6a2e2e,
0x29d09305a65dc984926a96c11835cd765401a5d30cded7d0099184711c00661a54dcc1000f9474a7,
0x47072646b41dabaaf2be5c61b1247e0011a47533374720021a87a225d9971cab21dab4ad5961f968,
0x5ae5d29c0031c981d96dad19147533374f836d175cd6b97498002baaf14faf99d81d4b1e83c26000,
0x260fa29ebaaf2be52c7a0f03a81e156757f509322fa0db05d95007e000765b6b46451d4ccdb45573,
0x2baaf14253ebe4f14b1e9a60ea155fd4c4c980b04fa501db7660d488be2600040d0647c7e5da1b,
0x7b5e32b4ad000fa40174975cd5acfc454d977918409f2821e936dc541e0976d40339d57b5e32b4a7,
0x974a700174975cd5acfc455de7c9e9784ad31d43764d08355f2f8ad00107411db3654046209339d5,
0x85cc1000fd76d40755ed7cc337c1d1128ee2b4005da1b260765b6b4ad5914cda5698a72b5175cd6b,
0x3861b9768837cad306073554376cd041d2237505408906725f57c5314c0079cc2354000f2810a02a,
0x1540411d7055c7e6819729cf93fd1c5cd9414ebaaf2be5c61b12447002b21d9905acbfad1914cd1a,
0x5c4498795702c005c21a87a226697665c51144005c61b124981e9a00f20740d9d12400ac98114c00,
0x3c0da05a45fc1240002eba35abcaf4470000100803781e57a2c74e80b11c53aeac4af2be52c51,
0x804f775def7e1d10cdf44f9c16e2380ea15082475f1467192fa6056154005dda666d437644e83451,
0x7b4331e8001445550d4066da65d26a95811310c28510d3c5b57ddd11540076dd9834119a97469998,
0x10a1e9db3add77bdf8744564fa981aa17718285197c6ea48a289c1f80050d4066e0e405b57c1d5,
0x4f8337d1b8706380ca2e29c1c5f1467f2800340f9a8550024891c2229c006f856922985f1c651898,
0x2519340928001525519f211022fc005b1674687e000551f9776999b6614376c4e834eb804e875df8,
0x6e09e2720e9ce8266d98805314c8045b1874d89c001a9665664c8004696c011285519f671024c400,
0x96d32699775d10a1e9db271320019b4c9320020d96420069f80ce450dc388153a000eb75def7453e,
0x441a7bdf89a9d10cded5d0eb7553c00132011674f2675b132001db7649c270005dd874d93c0018d,
0x156a8719465f1ba6f6179213a271435019b699774c93c96a141a5310cdeda15d5049019a97415400,
0x4a0d3a06950d9b3a00076d435019b755ed698334f0694c400a62900909c000f9884ff5ac4981d9d,
0x75db87bd3e745320017f51a8c7189c4c4e86999b661433de0175db87bd3e74531001745ea6a4f811,
0x460d969d90ea0550d409b59b74c690cc227b40991a406d57d4348271131001a666d9850ddb3de01,
0xcca7049ed5f409919b54353c5fd46a31c6271420021585c3a81422710824f0004c61585d325d26a,
0x5fd7c85daf6f4ed53000719c0a60f3159c3435951928052c005d26a0460d969d950d409b59b74c69,
0x5197f53c0014531509a666d9850ddb7660d804f7041d77bdf88b9d10cca77d13e706380f14b5195a,
0x4ca0129dc18e03c0ca2e53c4e8365a0703a8557f519c6702983cc1270e6aa000d53c004294b6fa17,
0x75df84f97a1aa17a317f5300066d9850ddb3ddd77bdf8744337d13e53d775e90aa306a85d7f53c00,
0x51a8c7189c3a056428e8001a089103676070f0368169170d4f0021d5314f6997742a0e1e9db3ad01,
0x10a1e87a001db5c0eb75df83a10140400765748366a045700010a839014f86a61a171557f40400,
0x270f352c1270c4e8366a0341ca0131000555316d15400699774047a5c56d50931404003e45562971,
0x66d9850ddb3ddd77bdf8744337d13e155315dd863a05500132804a7705c972e3851a8c0f03271a2e,
0x969015fd3c9017d4040051a8c7189c404006799581e970f0368169170ce80015786a1e8894f87501,
0x3a00050d40405a6660e8410e8001773e9005d1d39a8113a2141a433049ed7540941cc49596b3e56d,
0x5fe1585db70b0226f62e914ed1904c5ae89a0256092070dd010021e8894f874e876d073f5985c1a6,
0xa05010013e4c531000f94718a50800856170b1ef089bd7464d931b71fced4518a4c4006197d470a7,
0x3b4f3629c38143c0ca981591475def8b9d11313ea0064530005fe1585c317d02c7e131404500c821,
0x1a65d142405467194c7e1d70b2150801a5c64d5f501000310b1f40b0000801a91d71000337d1c0,
0x3be19741d656d8d001ac6b50361c0066591551810016f5e1505d80059d8d01167001154753336d73,
0x958d0004497e576403d81dfaa3e8ba00269656b3b573701ec605af0116a5bd27551502a06d5f873,
0x3b4f35adc381659a003c0ca070e0258ba450798d0002c85571635f4700ed3cd6b70e05966800f207,
0x36e066a4003b4f35ad7c6ea5991684a002a81c3765c00700f370dbaa0194001467198d7e0337d1c0,
0x651976dca75f1c996426a06840f2070958d001a9604045a96f49d521f5c5845c9001334556a778d9,
0xa70897d931e3001db575073f5007660d045016619561d1c488be6357f856170c42c7d1f86f422,
0x7e2151a669069716417d7ea05928897f4005fdb7856177983329c227b57d7564d7e4007e0690b1e6,
0x95d7704469818006845a311a65dd74509009596d5ada93f0ed59e716ca2d745f9519c07d0332c444,
0x79a159581a5c4c21b02681c3c0d85ea1e4e0922a000fc1126959d33454d9461c38143c81d9e315a6,
0x179146de2a85e485fd7c3e63e000240aa878a8008196b8a99567a07a5c3c815c381800699775d069,
0x935d1818007f5074111f755ed7cd900cdf07e1d1819468fa07a619e129a645177509f97f4000f036,
0x411956b2978f800819a16790481800699775098a4006979a153b4110801a5fd717d5465f4c5701ec,
0xb21472c007c1f881a070f03617a2a85e3e699775098a1a57f3b41a5c5465f5c07b24e74606001a1,
0x3955472c00628da69904685fd001fd818337b5f475507685a65dd42628ed701467e57f855d172def,
0x6f6175fcf93fd6b5f1fd47177699a141d04754967b59e81e410f43608257a840699e5a59d33468e1,
0xa041903a7b72c0063543501cb3f4fa755ed7cd770cdf0745a63b9a117a074119e6340074dcb71946,
0x755ed7cd9524e570cdf07e1d13b85e6d698849c6519bd85d7f0a0f93fe945ad7c6e8060ea48a2a5d,
0x81d6d0f0c1815fca514201a691f9670111a4cc3f37952415967f4003f4fa2b5dba2143501e731cca,
0x110b19a68659dc34cd15460d99cc000f0368162a85d7f519c31126959d33455183660600256974c2,
0x3e4fc81a07315f524e735197f85e836f5ba9dd810116a5bd27549c52d20f818004cd15460d99dc00,
0x719c03b69a001f07e06979a156d41a5c57f5f5465424e7197e49e746f27b0010747dd57b5907f56b,
0x7e4008185a310c79591c5ad6d6a56760671011b25a96f8b5d19ec337d29a5197f7e6173b5bd81800,
0xa69ec7d1d10ccb17e2151a5710801a5f64a934e338c005fd8685617799bd0cd3c3b66d7e42c7bdd1,
0x725bd8180075c2c854660801a935f9001e738ddb7660d41cc7404e3001408198a3e4fc5b58c7e546,
0x198209307ba51c6531010021585e8e0ea050897c6ea45a243781c24acc003e69a5b58c51a5d5fe17,
0x38c005ad8a95a5d4656daceb3000660813e931d11fcf481800405f97e0337d2065ae569756d3feb3,
0x1595a3d1d1404006997438d4376dd983507405007e5ef7e0337d206856171ede3ace9a519b76f4ed,
0x745efacc00856170e8310b07b815f47bdf808a814056b9643709a4540400a6946a55bd6b4eda61af,
0x10079d0450d987660d306074042819a814f83aaccf4ad29871946a517f404001584a7c2b4001d7,
0x74eb55ae590e0258feba000f9a697f51ab50002c854285c684096595acf95fd46a3e9a7d1909ce73,
0x85617a0c3a816810862e1913e74ebc9656ba6946725bd724000dc258febc00028a06840ca2e1913e,
0x974069a5671f933468040fda5548e30026e8b1b29b80076dd983507661873060748a737e0337d2ba,
0x50d406856481d078fa970f03630605755ed47dc38aa170cc307c190518175fcf9a516b0c60d9b80e,
0x6340081c3c815fa70da0a98e8000e838da040d9d81c3c0da057c5fa38c008758d86dcb38d01655c9,
0x468040fda55487e000fd755ed7cc337c1d1178ee72c00679a6634fa5ddcb6819d40dc9000c25d256,
0x8340e1f8965de578d8e159e5899c2b01aa11f8004cd1a394e1550e1002947f65d698069a5671f933,
0xf0c1815465fd7c3fdcb74cda8fd1c2b0c71650747e46754ca7b5f36819005e410cc307e1d19b820,
0x3a19e6988a3e9176307e000c29ac8a0f4c50e605a61072244a31e545c41a5f64a228005adc981ce8,
0x901e65f422930da000fa72e07679c96996b3e5176308a0007e3e4fcad5ec7d17f744337c1f8519c6,
0x7f400551522188b49d0b4e4d972400755073126b06016918e10019e214c269a6b0ecc57b507058c7,
0x5f0f93b58c6bd1f682a66ea8324e57725fd58d334e4435bc8b7160372400610ce011586459610d05,
0x6a23e7240047da07f5545488622d0842d39365fd0016f4cd84694047f4005bd910116f000595de40,
0x682a66ea838f96f4cda5011753e0fe3647e001545488622d0842d393663e001a88f9fd001c9799fd,
0x1435007e856170ea05229d336a073a0c1519bd385ed7cc330edf09ac5e311072b9c9699957f51f,
0x8e502808d9709ae455485f1b629c8a001545488622d0842c84366a64cdba59e58032850a81ba288a,
0x5fd1ca515d724000f0c181450661a622a155fd42a5177228000b1ef7e22e1308a5bd333418401196,
0x8f97c5f5a99dd31965ba6559809a846a40091e456dc373b6565ae3e00020ad56b5f2474ea3900215,
0xc42c815f47bdf80d63985dbd08a9803056961676a5a6655a16623da0597745b74f8a72808a00174,
0x65df4a69948e61585d7c2443a0b2057e0228f9a9000330c5f8855715fd7c3e5970014622a077243a,
0x1f4a69c05acf3965c38143891425a01956997d531f875c1a9363d0003a0c6057d1c3700f38e400,
0x4508a0008a718e86a639854280823d0cc447e1d75c41a9519566273a3c116425f2280069a4d5f654,
0x725f1661977d02c7e1a60b65859d334757336d6b5f0f8964a7374c46dd42524c985d319f5bd1a9b8,
0x7d239854337e02075d7106a541f80065d865fdf4855317e02c508004888a68103676073a03c30546,
0x7bdf8818335080066101a3da050800892296808a0007e76d073f5d98348a61da6628f95094671a9a,
0x3d1198fa073b5b86e8c15ae6fa0c50975678b96d4cc0f46a5e37490415730014671a3985428509f9,
0x509977d17366101306076819d40c55001a67e5ef7e17481a1585d310e87b815bd089e31a9865f5b7,
0x50d98574c181d016819d3c1c0a543a856945fc7e0005538e1a87c8a1f90079d0450ddb574fd7660d,
0x1e4601c001f9576aa1a87a229fd9b1459850d0d76d702aa380ea150a17fa292a6e87e0010079d04,
0x66e229fd0d50d980d8aa76570834f10441075eb37e26a8b93e1594b1aa17a615a5fdb44a9b18d008,
0x575d975e1b835013d0318559a19a6f4f9b5020007d07e86e1f6680740104575a150c07001576a851,
0x50011435d3850696d4337b64602451000070cdf07e00855e1a8899b661433c5d701c004010468543,
0x5d0514017786de750ddb7660d7e5ef7e03381a1585e891edbd78dba6dcf301c0055e1a879709a851,
0x85617a242c7e1bd6e9313cd7d6dca7198005fc28a29ba4329b7184ca503a0b2818b8501440001da6,
0x1f800431c66f46aa4a851e40c932625f59029cf06dc6a0005007c32a047b0004c19292930791a800,
0x9d45b2f55badc5b000942398f2855293c7d716111f400aa12f0a856a148a0013648dde624db0fa0a,
0x982625ac7e642951f50f274e3ab9487407d0003e6fce39d4bd8467a604e30016f1367a38c00552b6,
0x75d7106a541f800a282887d9a1f4a7950a0acd3e1f400069b77be2e13079931865f645229bda140c,
0x86c51198005dc115c06a6ea8aa002887dc31e59a1f64c0f2075f6a829e456f53a016859880c1a800,
0x745f399a2d0620705415001db7660d41c660cc317e2151f820198007d0665fc201f9f81ee2e1306a,
0x55f77447d001f07e02c5c41a5f17d425c66f69404415755f37464e17a077d4c51a80041e543105a,
0x16d237316aac0047c85b0016c0118122954549f267dcc4085b7085b0004d1195f8c19f2280029e54,
0x9aa661f5b73a8c016e4c5f47490a8a062071b85b0006f2260781418712469c66c05a1f0b59aa1c1f,
0x5fc201a8337b5f4755073105a9596b4269a6f45b86e940a03a8168aa1c2d9b1bb7124c16c005dc11,
0x425b75b4a778e5a95088706141a80016e1585e890c42c7b5ef7e1bd089ba755d13cdb729e5416c00,
0x22a4c1d1bba287d00089712052280086e940e8c70a2058528a6edc49307d0021585e896f4226e8f3,
0x205a2c320142d98901001525615e338e30009d284a23d49d001237316aac0047c8a00007d5de14,
0x25554ad9f2ae1d02900088a7f0d8a481d282fca40026a99981062073ec909a48f409ea211da57d0f,
0x1f267d058c1da43800552b667d0526ab8adc9a0023f9089b38c3e0fd0e6fd0143c12a14a4604fb,
0x9aa8203c0f001284c5522683f90d310004633a435783f4c4005210e57d0f731da3ed28001e17a50f,
0x9892523dda8c02e000a128905274006dcea3009dae4a40762c03d814a1310b9010fd52578ce0b800,
0xa9c270028a0a07487e5a668a05b0040b8a79381d6d62c9180f6049dae49a119484392843cc02e9cc,
0x3c12b6ddaf29e4e38c1d3320770a9e211fe768840025a984280b68727400414fb484db268000a427,
0x250958dca4001234a5cc5a8d9011f243de9579b9288002688448d1b4a4d9210005b0a2242696408f,
0x2896c010a409e6b9999a665815522225494330270002909e1f66827002003d5bf330005496f88a6a,
0x9adc46c9ba079bb2899a8b62c5b1d1210046041e00177851b222a2d7442e6e81e6ee2c0ca0527484,
0x5515221827000337b5f4755073105a9596ba686a5fd096f47d09e1b87a940e8c70a0298149d8528a,
0x218a62c23c1a8005fd800a28a6e90ca6dc66f493a51f581c5e3064e6dcf0680275bd93659020b800,
0x85617a26400e8886f5ba5f17d3cd0c6ddaf5b58c92a610d69a0ae8709a6b668271a95858cce09c00,
0xa68ed425b75fe15900885f64a210001a97f6017ea515e2207d0021585c886f5634258c1a8000102e,
0x5fc2e5f909a52b96d0b03ece983d6f6bab6ae0270021585e40220b06f57d3a4ed299b79288a001c6,
0x5bdc59d07d0017f60028a29ba4329b71893a5257220069756b2882e0002762d6c9756b5a8841f48a,
0x981d0aa079ac5866a2ca600aa55909a48a5486a560ce0780010c7d7316a0110f3319f228003e108,
0x31c5941dd5329ed7cdd109c2e85617a26400e8886f5ba5f17d070ed430846ddaf5b64a976610ae87,
0x3305b00152561633382e000a048d360a0d9a29296e8270006650d4074c5b8341e7c1f81a57786e1e,
0x1a48174c330b4127b5f4986980269a5b5bd85e466d0275b0040b83f90d0116d542fc800240025095,
0x74db590827001c6431ba70e800780069974079576221a87a229fd709aa5b669770da0750d400456b,
0x80d0f761c27163a16c00431ba6b28aa092f0a21f55d9a606a84142a23d9f551a54856676da150272,
0x2e8337d15f3319f198006859e66e0741c3c0da0576e7f5019174dd57b4fb416410cc300f59f0820d,
0x800f58d5ae1a8006946686a1f98d57645054849476cc181d43308660019a16d437660d98171135f8,
0xa21f55d9a6050726866001a167a071a95766e1a1a80041dfd76d4074dd57ce4274417445a05519f,
0xa082887d57669815750550d9f16d5409c006f6486dc661a94376dd98353a982075c5f80f02da1e7f,
0x69d371a80043e03709c58c8f2758660019a605544159f16c005ad7c9a2672416c01066430276ea8a,
0xa5c8a000041a86a0021a9fc362100055dfd41ddb501d57b4330c03d7e05b87c28a29baa5da01999f,
0x9681d5b08f8b23a8c2026c01d0006a5b17e99eb95aab83a5ae7420f8705b87d9f69c284de8a681ba,
0x211577f50776d40755ed7cc330c03d7c1d16d017228432d07c9a657991900460d0d911a1db70a248,
0xa28a1f00068190552697c9ce2280066981551f267dce40a69672076403ca547c001a167a070f205,
0x21aa088497207669ba73954aa59c228000108a1f21a9719a739547c87c0015741d981f29c87dba,
0x30607a29ba6ee92a713e681d3552bc3226b22800669815519f4099c81c3c816957099089a697389d,
0x3a60f6fdec6bab8adc8a000bd1f16c99d6a22a11714ec94dbf7d0331f0002295741e716609d87c28,
0x16e1f41e710a198a28c181dba6ee92a713e681d3552bc67e6b9e0397d1bf274000116c5fa67ae56a,
0x9accc7d0390740086a7fa088481d9a6e954a48802fc800016c99d6a3ece92761a669995509d00157,
0xad81d50ddb7660d0444e1f08a2748055c5b87d079bc286628a306076e9bba4a9c4f9a074d54af19f,
0x2a1c20cc307e1d98363a2e09d001575bd054859f76d435019e81dd57b43c0f6050cc307e0661f000,
0x661a1a72956b03c81d9c675660740043df2288001f2229fe8221207251ba678f5414cc801f4a4943,
0x660270017f0781d86e9b0a1baa281d00027425bd07575011a527495289ce9a65c6418f55d6f47902,
0x1575bc279a5ce289755aa1b49c86716238a19666a9c3060767943599db6b507274006418fa711e,
0x6949d2916f1f0fb5a87c0021e8888481d752519e331f450c31835d9290002761e5d49528a5c7389d,
0x2000055c5b87e580e8868140c7e02c835d950d4067a0774c2a385eda1c3d0c0665a9273eca827400,
0x291548719a769d4962b756c0c7e0b7290002188b87e07669812fca40021a2019a651f45503121a5a,
0x218005521c669da75258add5b031f82dc800007cad880274b07b5f4a6a92291275a9cc2887c001c5,
0x87957275d950d40685d541c1d0020d844bd27400ad9542021a668800008622e079699e2f543845d9,
0x7388000036a1e2a85c281f0000761585e890fdbd6ea67a74f35ac7c0116a49dc583cb07b48620175,
0x765435019e81dd3385ed0ee6473a16a957e6e6890ec00275d950d406859e81d07755ed0ec7c8a264,
0x2003b6687c81d9e50ddb7660d41cbd0c42c7d1f86615fa680ca568119d909883b00258031f80b20d,
0x41d1e3703b001db7660d41c310b1f47e19814617a680ca56816402198886002155fc1ea50800003a,
0x7181e651f45fa150c60da265a765ba21d43a5d9e0ec005d61b87a8855d6f2003a0ecc64088650da1,
0x9c5987129c58dad09c0050d406859e7f60774d0758c3c1f0e17b4ae218000116c99d6b5a83b54945,
0x661a12196667df2409ce672079a43c64295274006b1ada708600028a29baa90279a490219db57507,
0x661ce679f250d6676daa41c27001575bc2787d9a2750776d435019e7f607755ed58c3c814ae09c00,
0x2b895001db7660d41cf70c5f455daa9fd6329495002152017f079525d5a52542786a222125c81d9a,
0x651f45b57f0c60da265a765ba21d43a5d9e29000549a5255435019e81c3c2120555d077f5d57b563,
0x69598684868894358d6f7660d0b1f829a1b87d756689d09c000ea05a04790a2178b821298007181e,
0x81c95210045bd6c5d4fb108950003b255070115787975268006622255d6f2683b0003b09ca454895,
0x755ed2b81d001db41cf755daa75df89fd630cdf42949a001a10ed4376c3b000a45489a76d436859e,
0xab563549de5bcfb09c0007427256152017f079525d4046943b269435019e81c3c2120555dfd41d63,
0x881cc0ed8f67d969ba7ca069519c1f8359a57dd807c0001172958c39f036a1c265c60d84dd80ec00,
0x4b5136d1d0ae05b0026b9f0c316c0016e1f96028a2a876e82b4a6366ad774d83b0016f414f83f9c2,
0xa05b001084b50b44e186d1c2741d6ae213ae5715ec67001053e0fe709eb16d9a0d954a1c7332eb9
]

private def ch_0_1 : List Nat := [
0x95c67259360ec0009c1fad86a0ec5b19dc57ae0f778270010842cd919c0016c6722ca85528766a1f,
0x3b10cb49925719c7c86c964b83b00163548dc5bcfe0ec00854805fc270eead58ddf09c0010cb4,
0x26899c06200007148b5519a87e7c2a2870a02a85c5b0016f07e17416896f42a6e939a768125c1f,
0x9c0009c3b2016b07c2e6bdb43b41f0001f19c8b16c665bd6a3e01f0001f16d084e56a6f6171a81f,
0x1a80041ddb50d40679fd755ed7cc330c0ae0f5f07e1d11781707c1f000f83f8d90ec00078a48557f,
0x7e1bd6e821a76620308b0017f0a21b4d95d22c000f20507d98684863058586e1f50e2a85d5d5fd36,
0x22c955fd365761b144510021585e890b1f86f5ba0ca9da700c6426225400a06956408b85617a242c,
0x91d3a22c0087a22a088481d986794376d703de01acdbb4f86a001571aa076794376dd98350766086,
0x6061f9602885617a242c7e1bd6e80ca748b001eb779ce83c950003c2c89581e265fc20779235ad7c,
0x74271a957144670ed6f549c522d436859e81c3c8141f01c0076dd9835076608ba0695681909a495,
0xaa4d93712507c0067a9766a1f99087854440a2872a009866a96ac1d001de73925024005e40702595,
0x77e6941d9039d2b0740083ce96d8270003d075a607d9a1f21ba5e5a7d411074009926b110c402507,
0x112a90240800143501d1128f419c3b5bd5007607678c22146e0e66b9299a605540106d5aaa909dce,
0x701ec7d2670cdf07e16b075db765d7835070c6150697108254021980ee9c5bda064150552979a46d,
0x898b66cd5b09c00430f3a369c5b5c07d1a064267552695ac6d112a90241d0020570d0c3ce8da756d,
0x5b6679c56b6ee9a3b5ec7d13e6bc330c5f07e28b2e4a809dde7755b759da3a451002196059f960ef,
0x19e50ddb7660d41d982181d70d9da01fb552985746d146a84252f0ea155ac567e2595c42514400,
0x45fb2540076dd983431854201f88b001094316b70d9d9598da02a8095430ea157654c835f85c46a,
0xea1b5dc2f002152560d968695dc59a21fb90dc30c02f0762c0282f00020069719517d3164a7d4ae,
0x7655d8361b50851000670ed6f54051699741a96d99d6ba69ec7d0337c1f822d435005874dd10bde6,
0x21b968110c6157d4200697131415054000203c0be07020004010414543685e786da65dc51001db,
0xf2076356b4269a7b1f45b5d10cdf07e0150ea150a28a1b86a41c6f31e4a1a41a2540024cc57d46a,
0x69719297d2740099a6b1f21b96811268003086a0e41541df59acc7669819c469010115aa7b25800,
0x5dca48561721dbc5527439009000286028aa1e4a2a29321d54344cb3915b9d05f6e4ef290000c615,
0x25605789c3430f35b5c07b1f499dd10cdf07e16b25a070f49a3110724cae95c440249d96a611a4b7,
0xed6f54008654916980976dd91320d41c7e7e22e5307b8559a87e39020000b2151f8201f80050d40,
0x3dc4e041d7acdf88b93e0cdf452c7b0019e66d0404800699745c1779a940048111a4090015714467,
0xa69c05acf399dc36b2055b5fb4d83c81c4e679432540086a1e8888481d9aa60096601250ddb7660d,
0xa76975b5a066a674de9c9916b25ccb1101025a93871c529000731ce49496000105de2c9c5b204000,
0x9656259a695ac6d110963faa95bca600143501a1679fd81dd141c3c0f41717a052b93970c308d90c,
0x2e2696428f1ccef741d656c2700044258b8001a06769c2c00086e863042881dc3a2a8f0949f68190,
0x3b5af2e4bd81c3c3060587dc366a97290002c16609dc30e68d95c6d2e2a92f400a028b1b50b2a027,
0x54296871b929000255ec7d0330c5f07e2155c4a476dd941da166086298115753646d6d5be675416b,
0x50d406859e7f60741c3c815d57b5c30cc3d7c10ca369da5c4a5b5a06693999d37a72645ac9732cb8,
0x29800479102d8bf001a021d3713cbba4c7d2f400a7697680874dc9732e93871c529800654a4835d9,
0x2681722d43500c47445e41cae2760d1a66196977630b73047c4e565990b8298458b0bd2fccb13d54,
0x5ad8a99d8d5b5434d9db7654c835f87e4bd002070f20570d0c3cd6d701ec7d2670cc3d0c1f07e16b,
0xa18ae2d8001a6615dd8c2dd652fc7367e8a0106d5a8fe1f4b6954ae815fb1f4001bcc72746932000,
0x1a8c57d4b61a57763288129391f68da01c31f4001b9621f5545bc993e0fe5a9b980c7d0003127411,
0x7d0337e08b50d40309d19acc831507020002f509a68ed7b1f45b4337c1f899c8b50d407441532107,
0x1a6615dc191f5c32168d9286e26400815fb1f4001ed5702051291a65d0a61f5a06699d87cf0701ec,
0x946d9acfe5e181010a4001a622d435018d5ad09a69ec5b5d1264f71bcc82765a264001a8c57d4b6,
0xf09f0955da613e58a594d91b1296b5bd146bcb909c270003b5bd50550a48143c0bc2f001c30e68d,
0x265956794376dd975e0d3dc318559888971218b055c2f598957b02770ca4a356227c2700205a0286,
0xaa03aa2c2b981d950d9e635a609c000cc277c0270005155e1a87a226689c0259866cf150dd70bc00,
0xaa03aa2c2d962607654350164755d1698f75d0c4958270002f09df4a69c05acf399dc3676055b43c,
0x9982485c9312869968c7090000801a5c6541280009def7e0337b5f4a69c05acf399dc3676055b43c,
0x2b89d928696009100195245a622d43501d3744243dcae274699865a16419929805f640090003126b,
0x2e0916610776d43501fd178954e53732c9787296541b9020000ec1f5bc95001a622d43500c4744f7,
0xf20570d0c3cd6d701ec7d2670cc3d7c1f85ac2f09297a369d6819a86a1fa72589ae6455c8785419,
0xa726455d6b2e10776cae5005e7463609c1f6958401095001394dccb25e1ca59506e4270000809e07,
0x1a58c09c1f3798b4c0046581f00195679a181c3c0f60570d0c3ce97a369d5b5c07b1a0669a886a67,
0x81c3c0f45e815c3430f3a5e8da756d701ec6819a86a1f99e9c9ae6455c878556b310442e1072441a,
0x588bf17cc65516f148fb5a8628f24008c1f000de62ce50115457d81338fb5586217e408f02327000,
0x5ad574269a3b5ec5b5af74415320f7315f59acb68359a984692dd77630591f5c32168d1ba4a27165,
0x871a021e150a17ea7e0b6e452000996346a1ed6b55d09a69ec41d6d744c8054150001f264c26347b,
0x1ec9a55cc43dc932ba57274442e261968692dcc1630523798b3952582cd905400594bf3184f54154,
0x87dc366a9707c00255a622d74501d307c45056070f03d05e058b5c30c1d1430f38b16d702670916b,
0x775f2074003384d56c240010c3ce8d700b97b09f6bd3e074ce1355b074005401d0740081c3c30605,
0x1b4046059f408240001d70e05a003c27c25a62a84fa59ad16b4529a7b0b96bc24541541957e56c04,
0x7b0b96bc2417d505507086c1d05400338d056c5f00166588700921f09000a368070c520009f5897e,
0x635a6054000cdf00554376dd922dd7834f76543185598889712181f2c05227c254fa595ad09a68ed,
0x8780901c00054510bd571ec15000157d29a7016b3ce6770e055b43c81d9daa03aa2c2b981d950d9e,
0xcdf4a69c05acf39a26770e055b56c2403c0ca070119da62a80ea8b0b658982627648f50d0559181,
0x21435001572c1d0015786a1e1e99b5dda6054002b5cba6009001db75ceb0200001d4671808055f8,
0x2b409755ed7cd9a6761f744f3a75e7328ee701959acb5944380de05024000f20570cf3701f40cdf8,
0x55e1a87a22a69c06696b3ce9896dc3814560c90a8b84e5de0d03532148a70700900143500153f4fa,
0x1396b01524949aa01400a60564284e5de614c96d29d095f01d001467181d81c0976c087e0fd0cdf4,
0x1912a03c0069a105ddb84292426024001886a9a607c0096e600380d8b80f000328ba6203c0d83660,
0xb4a5075bd85d7f07c246600f1397727a0d8e0a70ca2e0728201405001245ae5b9800f03a828b9ba,
0xa528a0e9baa1cf00adb79281c001a16790403c0076c087e0fd3ac337d15786a1e88ab32127f6693e,
0x5ac0f6997786cc779cca9c990072984259a5fe159ae890ea05094371ba4b01400719bd85d7f60028,
0xea051b8250de4b01c0001c095e40550d40054fd3e8ad72e07755ed7cc337c1f8744ee2d5b59c26c,
0x7cd9e9ae64674337c1f8745a63c0ee5dcb72d5b5a22259c21224ce65ae7e03a76111465e57f85689,
0x16f338e06122f4084f054004e5654dd632d04f16c09000fd3e8ad76d43500c779dcb32a07755ed,
0x155bd840ec04379964141c0015210c5b49d6a39066054001162c024155484316d275a8e419809,
0x8adb66e4efa58f232c1d00184010a282996070005e57f8561721c7502688071394dd632d05b25c09,
0x24e88074199381f4e537588cb25dbc870090001c5422b6f1275a8d98201f0028aa1c270ae4a07150,
0x398ca755ed7ce679ae640cdf87456b30a074443c17817814b72b83002546230b8110878567660028,
0x8ac245ad8a99d2f5b41d001092e16d99c24001bc4b93944c65349ae56c1d0017731c59895079196d,
0xa7d920bc00385ed7cc330f5f07446979a159ae641781a5c4282457d0ae4ea1d7951950110f62dc1d,
0x70000756f4791b658940116c1097e3ed5e10c1d0019d354854326b3142f856173682f000285fdf6,
0x69710a04a310915f4ae0ae4ea1d795181d07e675b5094bd8a074005ac1f0901f0016f071ce778fb,
0x81cd50e66b0bc003848c179f3519d11d64e0bc000be07385ed7cc330f5f07e1d11a5e68566b9905e,
0x7b5d538607674d52166b114287d992a2a9f5e41d0021585cda114000cdf07e06979a15069715f42f,
0x81e15674d5160289acc50a5071686f8b5d10bc6e20a4d0cdf80686902400a2a9f5e42f002050742f,
0xa141b0680074ce181d9d1bc1a85e400897d2081a000280802f2086e0680050d4079dd30241d0f03a,
0x114005f4a76e01d400f4602176f81d0004c1928506e8aa24280740079cc41326b0581a4f8741928a,
0x41c7e7bdf8140330302d7b62e06a6f0753eacc454f020209c48168b0e809001003d20685c7f08882,
0x526671116b07c964e537589bc32e2b8a16f07c008952f5dc1d00075231460680069974025db7660d,
0x18820128454ed3f33c2000144504d31280018c6135116114005394d18c6135116080000681d5b57f,
0x1962ba4dc504000071508ac2719dc5865a76ae96114005f8700120b6ac270016558827a281918248,
0x128004d8670eca8114005f8701981d0001d5b57f52667a404421d6b25845595394dd620820d25c10,
0x519490b97989443a1d771141dae44a59537252b616eb844dd66ba2b04000072b622ab869dab77696,
0x7c008a1bc71690a80208342c080005f865834046598f9b8bb3edce8adbca402007c0007c102305d,
0x803b09dce778fb0800018176011a76ae32080005953758939180cb07d1b3e059080247308320243,
0x2a27c054000541c054000a0108d82ba1d795188c07c205416f339a50ed48010435b1753ec4204000,
0x68005e57fa29366ee729b48f06800856172002a0696b4248751979a1c2b8d8154dd3958ccb71443,
0x82765416f338e2520fb0f81c001654dc1a5188c20d2f4e4245b6716c9bb8b28a13c195422b921bc,
0x8341a071795fe874bc2b2305d8d82e10c450744aae405001462304420d2f5b6679c5b26ee2ca280e,
0x655435019e6a20774dd57b5f30f2050cc3d0c1f07e1d12ba6b9905e05d112dc150a0101b0718fd71,
0x40200de0795e8b1c0b11eb21d853af6bbb10555a005875a066a1a87e279615701c0966107411db,
0x428a0a7c99682de9551526e5fca299a87c28040005a19a9a0a05ac090000428a0a6594501c00,
0x7356b5a934070000040200de079447014d660da46981a0000428a0a7c8a1ac017001a066aa37f015,
0xa851c54c8107c004d96e99d6859d1a0740007004609605d6187adc50700028982529605d5365ba67,
0x708f26fdf40cc308e82e001070808165a7f4158109c00711c743424002109e4118361476420001fc,
0x800cc415f4715990ce33114001360d760fb3a56f889d67e1960cdf43303e0002e7fa0067c2e001c5,
0xc82d988410001c771a25801d5d40452a6899dce0fc3e0ba05a2c3c114b21059f8cc320b66207000,
0x81c41128f5330457d1d67e033104002c9968890b5bd93484b066d55128000fc3ea2c452c84167e33,
0xa268a6899dcf738410b83e1159f65a225bd214699b66966104003d4cc7d1d67e033114008143c,
0x52960105751311a66809555cf114410016f6644a556b0115a273e681300053d9a128006859b41c45,
0x815c31380002560772187adc513000131556844504a0773c09468495bc090019a1291a5bc4c001a3,
0xf2076744c0021b87c1c698410104c5d56033553139a0669fa814ff0f207674410021d71aa84303c,
0x144005b18299d335a45000160540cd51d531321d555c61c50c6ea8a5e46b4704f001a0669fa814ff,
0x14004289dc52a6899dcf7383f5b938414fba501f8159f2c9c6111f4a2dc0449bf7f9d6761f89802d,
0x1dc33553719095ae675b00428855000f95ac516996466e07470491c56f51d33334510001c8796f,
0x99dcf7383f115386981c87a945bdc6111f4414fb431c067dc38168b2c9126fdfe759d87e2600b456,
0x10c4a5c664e94a5c1c591a615800145681545801056144005d56c10a677356b4d058000a268a68,
0x220595a179a29ba43129159c6a92947081c7ada6688459a1cf070003e51a5ad6f0744981da659059,
0x130ff7c59d81c3613c00875551441c770cd54dc64312d70e057143a2ca23a2ca8070004d87154547,
0x140586998e16c00770cd54c516097569a25155c65a18e430e803d9d5545600004288510004f0719a,
0x9626798e680fc90480fb414c3658c1a04b2175fc111f4a2c2b7e02d1740054ea1a51ee0fa3317400,
0xa2c2d0b800111f41790c718b389c5e0019d875c670e98a2c0c7e02b178003fcf94cd6b16c041454a,
0x3ac3e0016f1585d5a05896004145a299e639a03f241cf3ed054e0c3658c1a06072c85ea503e0ba33,
0x541dc3345154d6c609a668c3e5a18e3fe213a00f675550f8001548a99e2b7356b5a9c5490ec378d7,
0x715c28152d8603c0ea0764e8ba00a951aa46e99d87456001dc14582699a3861eb714550002e582b6,
0x70a7c0e4299145f00193658c1a068481c3a0e0252c05e8fd5554c1404c8967a2d8d0f77445d00220,
0x1715518000519535e440a286081c3c816877082d7e27c0adf40f43d0002517ea4675ba8746000037,
0xe8b2a2d2d2a43d0028a5e5511c5556819d0bc610003c815c29f018059f09182d74a875e55155871,
0xa04f8683e155604d96f468f83f9689605668a6798e6873dce4153830c3d111ed182071842517e05,
0x8143c0ea8b0b4a97c1f84250c0adf45ad9d99e68a61cf110484b56c240044153867ddcac43e00041,
0x2a45f251963e004858927496a95abc0f8004145f771a273a6817c00a66ab5e45f001c670d0c13c00,
0x8a03a6ceada520c5d460001dc68a639a025738fb74abc8fe050e05f0003e13e1d895a0676270bd0c,
0xa043a0e24317846a506000216abcc667102188005a2580f9465e68a17e16a669e6599f0b5f030681,
0xc9f01223307c008696f180ff3e51a6756b189dc4cc5b0114a9626798e68241cf3ed054e1d2658c1,
0x6745b554045914a69a679a16e241cf3ed054e0c623d96888c1a043a07e8b20553179c698262a61d8,
0x23c04658c1a043a18953a508920420a2c2407c000f9c698262a61d80c9f012233188003fe2146933,
0xa7a996e9962068179c3a216a418800771a207d6866a679a21d555cf73964484fb415a60756e160c6,
0x5546213c3e71a050f29818d02a79935e4525446b6483e0018f67e62ac4327c04818c00519535e68a,
0x5ad55591a61406251953ab1ba205e721609a019307c0013e0964c1ea0151aa86b648620016866a1d,
0x121f0150d8a2c330b55f075ee9804692478919d39486200153a44810f80007e160f8ff3e6214699d,
0xb5f457e62981c0640783daab1a17c91448000ff3e4495ae679a16e73d1c0f84f71a05ac6984bc3a,
0x658621214654d79a2a7f6e88179c85816a40e8480004f71a054243c0e96bac698a2c487c0540cc32,
0xa28846ea33430c01880013dc68150c0f03a8ce98a2c320b40a98a2d641b14dec0226490280085999,
0x69848771a2076679a058118942416e73c04801383d599741ef7ddd66cd5f02946189794703e02800,
0x5bdcf7382d7e02b7d121414302a877251360763b711ff804c707c001801f59d6f87a2212a1d55564,
0x2a8776d02b7d004b015c0c0582dd36074f08eda071155804c70c00087621895686697986a6896287,
0x7c004cd1a16c046594a4166873848001685e668a28841f28773dce6e96f96105431210b5f07e196,
0x181792129e5bc62000f95ac305bd1a1416c69a6768d4a18000868490c000771a207c301216f86849,
0x7b5d24b63f25d7ca40647c02d06e87028006cc189f0640021665aaba797918c005195307e1601d96,
0x81c3c306051884f7f21d895686804c2321a961094316f5acab9a26373c63771ce415383ecc325044,
0x8344b0015f790c0188000f08d8152f4350a090ac08243312599584b7655f850c07e02c12c000a00a,
0x5b9cf401071bc62001dc68a679a1cf73845415383eda67481d5b96c250460124667c4baa0627604d,
0x5544e519535e44b85a990d88181c0f698627356b3f4fa281cf9a59063eae414893791e1940099e68,
0x519535f0667704b52866002ac7c9e9830816cdf07dd1c4cc337d1ae37c349684d5c631198005a19a,
0x4411000492117912400194ff3e51a5d4041983c0da05055fc55553ab1dc12d4a0540081d9d5544e,
0x5214502a1b87c1559d6f129551394654c4981c112043e9fd790280003da6189cd3f4fa73d6e9725a,
0x3e0fb31a28714ec49dbf7d0a910e8b9903910c00771a21280071a9a7b0ed6bc3d002c0b08150003d,
0x8245264c430018e03c0f001a067503198005a2675ac3d875a066a1a87e275bc2821c4a18eab1456a,
0x12aab18c075a8f849cc6716280280010c66875557883d5ae6759c0f699805a533401dc6086e01051,
0x16a5f8f810c000296d5fd46546c35401510e070f20578a1d6808c892275a19a86a1f99d6f0a16b,
0x89c8718d608adc819d7e6085569a1968c63000041460a63da39a61073c670016f10c041460a65863,
0x5ec158fc57018000ac2d7e02b0016b5a9231a0005b57f99d46546c37356b128150f61d6819a86a1f,
0x550915cab8fc57001605498213da6875a31308c87e199626342428019f420c2ba1d785e4f8546c3,
0x3e0fe8817b5c9b9958578755513d53ab48d1010d429360ec3b001a066a1f0a28a0bd7951951b0c8c,
0xa04c187c17668560017e1a2679a006104555803b5bd7821006000fe1583b000060ed6f5e08401800,
0x241d698090000601051829f27a60b6e456041965e56054954545c868c4c19da67357d98c5704000,
0x6e5094327c2ac29914100014654c1f07c006699b554690021a1259a51a1d13c4900196a04c187ca1,
0x7704a5826873dce4e0495bd053ed21024045f97b5c81d3fa56698c31a61f0a0c107c4f1121d15c8c,
0x48538024045f97b5c81d4d8fe959a630c371a61f0a0c107c61111b99167c0a409002070f20518c10,
0xe437914090003c8144902406158518280467d96549542319d43006001dc129609a16f73dce414fb,
0x10518298f67da354a697a5546984c87dcf6819d0a10c0bca9a1d79545c85e867649cd5f67d98c29,
0x6995268c4f8661d0ea1f6681f002050257e608556995268c4f7ae1d6819a6761f4a4286e42f02400,
0x9a5cf1266798c900dc25920236da3c0a4399141f001cd5aceb84126720447d147704490017e60855,
0x7c9e9551b96819a6761f0bc2808c0007c04145f268d527a60c551bc6819a6761f0a02f6e52b4a58f,
0x6699d86a1f4316f0e8a90eea007c005800907c235f982155a6549a38643a87c4e668090000414609,
0x5f8689a1cf131a615a1a87d6f0e82308c006684555456001820744c002200ecfe6e619a019308c00,
0x71dc17d2500e4259ac67002ad07c4f8741f0020aa059615c008142301051825f27a5936e68008c00,
0x2e832570081e62e07c008755513d4654d7921489a28f16e5ba409354a98f68cdf1c66999dcf73610,
0xbdb94098f65a69a3e2773c4f6dd53920255f2639adcd0e5ed7d0eb499c117210b015868db37c135,
0x4d50c4a98f37e6999dcf73610705f40cdf06d1b3560390021a87e585bc2815c3a07c676819d3c10c,
0x301f0791b456039002679a0901a8007356b4916e37a5a8404d705f40cdf0791b456067001b96e902,
0x3c5a62067f5bc39ab6b00e83900039a28282861baa1051a9cd5ac67491375b99096a69135cf57d26,
0x5184f875a06742f02400010517c9e9831bc07d9a8755513d4654d792143915c170a01f0008904904,
0x91d3a762135c5f80ce450e0378141d0000908c1f5f8689a04c73da615a1a87d6f0a2203f9b9a2979,
0x8c0086a585bd0565a810e85e07c004d81d6985686a1f962635bc28184fe3e1050946d6e45d9f029,
0x51c29b005ab05b18b2c30341e03400566491182900121414fb2a88f659d851e6257c6b2f28aa3dba,
0x447d01f6681c15a1d555a613dc6a6a055b90c4bc3aa2c2b980235be1e88a5b2500e989904dc89,
0x6bc290021d555baa912a2141e0019a15a1d555a66e96ea912a2141c0021a9fd9a15955698622040e,
0x65a810e81c962630b85f0e0255623f04c148b42987555079ba5baa46985d21535034006819d3c227,
0x54d6e5e40e1896f2050512ca1562876d1f0224337d0f709dc1018000a0700354654d79a280e5bd05,
0x7c9e9659b94080900006025dc1296099e6873dce4e01d5f8040361b87c41668568755513aa869946,
0x543d875a06699d86a1f89c280e82f025608adc8035a30117e156190180069a0e6000d0016f10c04,
0xb097f546c3038006806681dfa8143c0340054d523340900168040065b57f18e6751951b0dcd5ac4a,
0x160770090361d5555403a050f2070417e60855699a36861904a1f0e813000047c810001e27f2c0,
0x64e80070005f8141a04c469a65be1a68412050005b57f546c30543d5ae6759c0f699826016946c14,
0x64e800780059d6f86a67591a65b91c205471ae8aa31ba074004b51a5bca886a2216596771ea825b9,
0xa2c1c1c01d079dc529331222299e681a9cf4801f17964206606994708d6e4f50d07000145e9825b9,
0xd875557180e8143c81c140101c5b57f546c30543d5ae67529dc0401e0380013909430280e96b,
0x11a408a167d96a281e77014a2c3a2004086e1f7d19b7042005400294817b9f8962630643891014,
0x699dc3356941100224dd8281900205a008964c15529dc336090540099e6873d073dc155be1a0f815,
0x21a8783e79c110780046848416812841d0005115c2805c17001dc334570a0170700059c0f5291a,
0x99e6873c1e5bd1a1a9052859f65a8aa0489410f107ea120414abddc050000e84086e1f090450801f,
0x10146811da559601800070175281d1a81400066554145f84c469a65be1a68412048000101521419,
0x7a2c702c47ac87614c0535abbafc1a0280604c0e519535fcff3e6215ad7c6e81281c3c0c16f4697e,
0x528488886aa0695414fb0a9a06407328e980280c08662028007e2330b20d7600a0000100803781e5,
0x741ef8382c7661403800031dc52a671011c4bd362a80aa456f02800040517a4576f02a8300c001dc,
0x201ed7d0407391c4bc244d8aa0fdf1a4637521555bd9f236073eea8748358fe400dc1698e598f19b,
0x3800815c3519535f1bd0280e0405115c078882a81d6f19aac556afaa085205e7028007714a99e68,
0x6081c66556a8215e72212f2aa915bd1a16c5068da6048000100a028000f03a81c66aa04e6f546,
0x5b21b99c42638fb470de22107554726800a0001459e67160404d8140011a4cc5b05000770cd85813,
0x50001013677013882186f012000ff3e6215ac0e815c3519536e9bda240a04814608136997846975,
0x9163f089f07489bb0161058006f0a39f28717179b02c2b0c1600220861bc054007705588218859bc,
0x81c3705c9b7c01b08a879142605c00b02c2586c317d79a24170017b055ce4e10530c164b48c81c37,
0x51d5313e1d0501605c3b85812001ce4e10530c174312d676070aa8706df0060649f148714170008c,
0x7d16c73c4c6985686a1f962635bc3a8142b3e01268d361015313e1d68227659057383ba881200012,
0x15e0a0302a63d48831b37c033085f49882b06e99058000496b1a1095d625a39bd0480099e68201ed,
0x6f579432896e8190003c0ea1f66a1daa04e6f54606000041e9144160f03a86e1f831bc5206505c00,
0x71d4705c006f1c5514120000a5a0120101881419875a066a1a89d6f658174144a73a680280013d46,
0x99d510b20d5b97a722143f5d901c00609a668e185b2677356b5a9243b0d73acee76dcf990ca7fdbe,
0x3807001680620513e1d8ada066a1f89e58048170105182807821a363db969a69a25cf1257906df8,
0x6f454a600a0000100803781e57a2c702c47ac853014d6aeebf0680685617029607700901e217f205,
0x3da6609694cc0e0000404051831540296b994389157c09546148af64dfa8240a000fca68be5195f,
0x5540f0003c0ea0787e5a1982c0c5f87d21d554220280e99dcd5ad6a45e9a4d1150243e5bc0a00167,
0x6981500182335a6ab1a3639a10da1f8581541107abcc64150237012001cd5ad6a45d155be1a53c3e,
0x517586c423ec0e6806681d06ab91f0d8c9319a1376a5091003727d038005541281c0e0380063969,
0x701f42c4fc5ae6759c15461204cd19488dc0340054c0e580090380003e6759c154cd82335a6ab1a3,
0x81d6f83066ab0166cdf07de1d556af054337d1ae6f4850d29879c5496a310b00a0000d875c670cf3,
0x1a1585c075b40a7704a99d67055330280002a050354654c0e010107a451829520305765a225202a,
0x87e0c9699a6f02c7e155a64320b489206624788e030000040200de0795e8b1c0b11eb214c053581a,
0xea1f8325a669bc0b0317bdf87d21d522996b9bd0d2988c45401000581345a804041e9144160f03a,
0x81004001db379ff0900f001a16792c03800875556f48849cfa6f0698a2233180d00004041e90583c,
0x3009334046096a698f83eda35d61b04c3a8140d6819aab8c68a1b96f2a53c99d0380f3ad26728c9,
0x1d6d0296899dcd5ac4a519535e689010095be1a878849fe0766955204113e888010005800902400,
0x71a9a0f5f43b6c00cc317e261020b7570020000100803781e57a2c702c47ac853014d60680685617,
0x854070280400a1d21d9a87c010000200de07940b11c0535abbafc1a01a1501d6d0296899dcd5ac04,
0x6c702c06
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 968 83 0x10000000000001a00000000000ffc00000000001bd82002002002080080080002000002010010018001198001008001110000100090018011911111102e040021cac000000000800000000000000000000001400000010055c400000101110000000000000010110100000105c020321fc9e4000000000000004000000000000000820000000800080a008800000000080880000000800000000384400870200000000000000000200000000000000041000500010500004010400001001100110000000410040000000000204664069e6c000000004005140000000155490000000004040446140000001400545000000000014001400006ab5a8c010046008c05580410000412aaaaaaa800001401403bbbbbbb98105145145bbbbba9828145144145bbbbbbb9b88c8888021925924924910504406fd99981111111064b0092492492cb2c934b00b0017777f777777700000000000000000044500100000000000000000400000000000000000000000000000000000100104000000000100000000004104114104000040a54144102baa2a2001818018119a99930339a808882202a10080000000aa8a0a00000088080003923a96838832121102eea202512a4c8b1a2210039eaa0803880a00001aa80807ffdfbfdfff717e7a0480f
      ((Nat.shiftLeft 1 127, 0) :: (Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 126, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x47d9f773004001ed359f654c000681896d52002749d42754400b915154ee5b99525515f384e1,
0x3596686d5b6c5d17e5f7002a4adc647d8004e13e2095f001645a97837cdf0000477df381e0b71954,
0x9a1ea0c0cba4000a02da0ee800216b95df44e1192dc6b98007ea1786dc9b94008c6a20c6e4001ed,
0x841f26caed001886167cbb00061acd8dea29f2e9ba99760988502eb00154b99abba80001ae882827,
0x1cb721ce44af00022b475cd771da8a51274dc8572ef001837ee2b736298b5d35703b72d1ebb800,
0x6522a33d068d6aea156a07e18328c747ef4000ec3bd1fbcc004e11c3b2f2001d38a5c7729cd446f1,
0x4c51e70af2bcef5b36f48cd953822a33e35ab96aa141f860ca31d1fbd0006218b9faf5002cd58e33,
0xc6c2001164c58b8ca7e33d898cef7001c6725cc442f600199bb6eea217d5faf0572f17ee393c0f4,
0x7ed83a217d5f94d8e5987b6ed8f6f0571d2bd95bbdef33bd884dac29de7e3318c5ad6833e351d618,
0x5f57e53598bb6f05a2cdbe5174dd8962e7ebe800736f8be0006327e625884c6f9001c772911be000,
0xbf168b36fb5f585bb27c50189b0800bc03bbb54f662fc001374597e6227c619680ed1ebcafb00288,
0x62d199f8b06262f5a1b373a0ebe80060d827ee2b7362d01e895f57e4def4002f4b0af8be98360a2d,
0x1fb8ad3745d1d736298b5c48a994be9993b6ed941dcbe800535987b6edbeacd56d6835afa002f5,
0x8e52074dda5725073afc002cd598b00f91647286724cc8d9ed4e16a3d0ca4e938001224f9193befb,
0xbd595652cd58d3800123480acbf40047af2bc8008a5958a02c9ec364e2fc3c0f44c51ebd6f24e000,
0xbce2e459944e0008a62f656282c11c8d9c9bfc0083a046f2fe00199bb538bf4f03d11a4c6f22c628,
0xbe80080afebd00085ac28182a0ba02bd2885f57ebeafb4e13f535987b6edbf9b3bfcac2c6284d995,
0x729b0862c407f01001956522ec0000be2f08e63d572f67495bbd6f7bdc00812f40b9fe819e6bc20c,
0x6cefdc02288a82c2c4ae9ed3f4f4cf3da335ad1e729b086301b1031096acbdc00b36f9be4008cd6b,
0xdf008a22a096a4c06331e2329ec0ebdc00729cdbe1fd819110b8ad809b604eda91301002fabde06,
0xbaf46cf008a0ae2c523c10008e6331eb03002ed841f2485b0c0800bdeed841f284d24485b0861b3,
0x42d11c19b3c17008a1210d5b2a156b322f70020479a0c821c8c18006cdb0c02285ac3532285c1400,
0xacdabc140060181779194611b538f6c1000a217e535987b6f9b66f78583786302c0dcdc11fe819c7,
0x7aa1e9e8c03316bc16282c606290279bccb8e520be216322180def7001956530058d8b8c8cf08d3a,
0x81b065fc007b2087a201829b70ba06801c87d0007d1f27b1f200304a22f75f9ec536f946d244fded,
0x735c77f4b8521b65cdbc690007fa06c19b3c02282912842d29759cd899a40017f691f27d2f40b9fe,
0x691ec7d1096cde882b008a02e818a44a10b759cd899a4001a40ba0282af46cf008a0b10b22042282,
0x848b17fa067a201829b2292155ad2842dcd1bdfc821b57f000631868d305000551e1719ecbf82000,
0x779194c54e661ed691f26cf008a3057f2ed842126ba35780780d616a12330da06be1a4001ec51509,
0xc1c0089e257aaf70018c8caad33c238f2a40c48dab22c07dfc000e1b52cab56cb60ef75fe8860181,
0x5730b001c570a50c2800c26106b905a511877b09001996899fa53090002c1e27bc20007b1ea7a109,
0x8ca7b42d0e03c7e862873370f00220421c7c3800bd02e7fa06c1b0d002d4386d6b5f0c002d535ed7,
0xc4c00061c08fa4515cb782aac0b712001074b9133bd2e0009f58d6c10f110008b27d63c40001e0a4,
0x249597110001f183dadc5000bed2e852f66d55dc4b1200211851f36c614002afb00758607e07e2c,
0x33e3c002cac32ccb36f2001df68e847e800011fa7e5b17e400bc916ad800bd9c0914436d5e5ad910,
0x36b164cd24a558a6cafac5c0061da87cafac58008a5557362b632986250b71db67f715001fb8f239,
0x46c42000481291e1200055eda31158559ec3793fc6000631958a2980d42785a1e627075615a79ada,
0x82a5b794120a00ab0ea8109876a3167c9f410800c61bb6e042972431f6186be450a61e12158799e4,
0x34aadab159074c087a4102c420022b45d1d735c48a989649c18b4230929897aaf0d436859fea9015,
0x6a1f2c35f461c0061acdb2ed4386d6b623cc5442631958a22aa60350d9fe81989c5e0a4682802817,
0x77ad57b541b66da5c9ec425e86a20a2ef1700233880d2c58008ad17500e8c540042d4839da800187,
0x521899822c68007b11b491de7a8e187a9509e0abc0280281eab25d0949cae6667d9acc640061ce1,
0xc64004cd1846cf7c6800abb19c69de7b51b5c9e6c64005615a7991b49295790d06caf095a5c4789b,
0x819c4be1e50490bb41bec5f1963c1780a0a4681409e1e34b07ae71a778e15615a119e6490d06ca71,
0x78a5f964510491ea52686c1bcbf86e9c67664c16752657500087a702e71b001958a22a0d436859fe,
0xe03680a0a862286bc348590d015e1c5f1bc1dd44611b7bcd35c95ab6ad5b5ed91080077958569e4,
0x7c60f8c6356c5a7bc9df68dfaa2a899e5dd49442c32cb606cfc5583c5b198a5cd42dc77f6066d82e,
0xb5ed9435d471db67f5d400233880788a0f75954818d967161075000b6adcb770b5b50d001f97af14,
0xc5c007f6066da338807cc5c00c2d65bf800385585698d799fe8142e809e2431bc15a18c09fa002d5,
0x5482d9071d00222a840ca84008ca7b03f1c0011846dd48c9e09ee7803f190031771f0e8cc557f87c,
0x841995ac7833e2808eb3abebf1caac0171d7f6066da20a806ea85d4001c7c3aa0a846e19cc082a1e,
0xc7c00601dd551f96cef6b056769f1e0003f1ba8aa85a6afc00782849e28ac71d4499c52661f699ae,
0x5132200321464fd27d4e8b9b3c8800c81946159758f21001547e5b369ef659f200031e45925504e9,
0x699b2a2a83a7826ac2a2ab0372d033862590825bc7f22601dd551f96cef65bd67103220032277ded,
0xb6a1c74673021e0a641a8400c872365da4c8c00551f96cef659dab85ebe703230020ac6c67032a1,
0x842bf00322c92b0a8aaca8725a29a60171dc8800c7f23775df7b544c94000a0729e724000a8ab0b4,
0xaff2600235c71aea4b22001266a1a80007833c508a2398ec233954871499886a0abebf81b2265863,
0x48717002338e4cf32e85afc0042f17c657fa21d4425a871621c8b267f5b68ce20afdd4001c7c3a33,
0xde18c6717811968a0350b27bc9800c65232ba2865b02921c5c64001b8f75dcc81f286c64006c9b0,
0x8332900132535353af28000f57ad7bc9c000bb19c5e0465a280d42c9ef19001fd819b60b91172a16,
0xcf2c000e1b51de60e889e97e33329ca98c6267ecac00afd6b735c7be21644437860c8ca800664d7,
0xa8e66120b41b6414c1e8cb4007c9f47d000c158c626324fe7e3018355d592504e32c788e659be216,
0xdf2b0027acb30c60e889f97eafdcd71ef8858370ce18cb72d0001c8a22a09e0a07b2e0025b08193,
0x55437860443228755400cadf46818acb581c3305632324fcc055d591544433e878e52032218be216,
0x4a156dd301184d80955001e86de016dc00605dec3162c158c626321e0cf8a13f8e520654d2be216,
0xca9cd71ef8859acb5d110dc33862d596cc864820086b9acea32ba286a91e1285c8ca7e5598a79259,
0x5fabf482f8858ed0ce5b64821acdac386feb54d7b76d9435b8b6e42cb0005567acb30c60e885fabf,
0x300358a11e55c5c36956554009eb2cc158c62639481239faf8858c060c37861593232c0030c60e88,
0xb5958b60dab6b2b001ec46d247aa1ecbb2b6c9553c1a0cb18177b0c38705632328e52048ef8858ed,
0xc5de646d246807b8332f002d5664d7c2ed7b670274d0d769d06e242cb400631899fb2c002d4c30e1,
0xcc400b5ed556958799241eccc8327762b300032b60583a217ecb2bf735c7be216444378632d56958,
0xa14358a195bf90d65993252649872e2ae5b990003332accc00792dab6c94cc59564a56cc800b76fe,
0x813324f1211e96b324cea1a6400333a16860d62809012656fe659939865b2af32001244ff3281333,
0xa192334b330017d68c047cde57ae03cc8007ce0b81dc67cc0065596bfb3000330386d5b6664781e6,
0x8021661edacea3011f902e2374b34489b16ad6956cd5cd0003d91c6bdd82f575cd0005af2a1ea85,
0xc00004611b799e0ccf17813308a0352ba7bc72854f32e09c2b1aa7f9e0333207b904ce96d5cca192,
0x56958c5de69911b9900038734993175af2accc7aa15e04f1230d628becfd77d4d4e8ef6cd1601300,
0x89068c3655649935832c0018160f2cc0000c32ca60583a217eafdcd71ef8859110de18ccb00b5ed5,
0x42f35001e4b6894b6e5c2590b2922865560b773400155c02d456958585e646d244fde46c8d03021e,
0xce00069d857cc04795eb80f37002fbad8f54c54dbcf36002d4b5959b60c087b347a958cd000735c7,
0xa004ccec00492fb21aed3f4ffc368069b3a00131534fece40087a22302220015a561e6490d0cd91e,
0x6572c000230962acf4005dc4c36e78cf1f3489b36c576cf0003d5163f9765c854cf000219b269977,
0xb2d83b3737889eace1de9f98ace597ce9e678204ced216aaadcf317860370c73da92ac2341f8aa2c,
0xcec0062b34484847f218c5f02bd2f4000377f1fc002ed6cb0dcd0007fb2c46933cd6398f0cfcd2ca,
0x4c00046b352c6222d46e8a2397a99533d595dd83bd27e77958cedb2c5e18485fc6aaf4002f79d9bc,
0x158585e4b6adbcf19564a289546a87868cf800582ddcf0006cb17861210df3d159aaa9130ab48d,
0xaa3e58000bd300b52d6b633e7b1ea8793f0b32e8a06e6541656560974cf17193bf51e7d2aa6a960,
0xb515a56161b58d0145e681467b613c485e2b6adb4c10ccf1bc15a18655928a22313e560d6162f091,
0x552e6465b13e1dd8763d00131601dd552e68f6c66c5c38763d00187cb02e80a0a5811846d337b300,
0x601dd012e569740001973573e69522b94f577516cfc00011f37fde5cf800695a947ef40023d65cfd,
0xcfd31601dd012e56973f001ae89f06721bc571265219018e288a8b385827a0826ab0258f68acfd31,
0xcfe8a55341b99b36c5765f0dbd000060197691166900089f06721bc57126641968aaac8f425d0400,
0x42e3d36e0489d907215ed04006b9b35dd765f0db36c007990978a01827405dcc019e8242c262ce16,
0xa29e055109d0a2136db16bd1fd0000721c55734200216cfe8a78154baae6426a46c423cf6288a8a4,
0x7cde57ae037cc00cd5a42933f8e50ba28a1baaa4d04008a7358e63c33da4d03410dcb30f2185222c,
0xfd3cd19471dd6a5f9876adbd9d102a02575bad14008e63c33cdbd100048ae5795eb5cb4300004,
0x459313d745001a56c5aba2aa4cf74471148d1520b0dc12a2ae57099d100033cdb9e7454c6c977745,
0x656288a83585b41d118065d31d00007cf45695abd128aa91e042621d0948710a18e74400122b95dd,
0xa217f3855a561878c634799ae4262178a09c19bc63526d1000c158cb36328d133cdd873857fa2340,
0x561e646d0961e318d1e2825ae887066f18d49b06000e1691987b56835a2f6cf0d7cb46001334c580,
0xd1df9bdaba7494e5ec47d200077ddd46747002e5d0dedd180065f445fa886034653b44002d7b555a,
0xc934a002f01d50e2922898596d240085b46695aba2aa48ede033e354267bc70726ff2e3025d08687,
0x5e15b74b4e001ab4891f6a5afa8f4ad340063d905974c001dd7b54ed2c007e61d701cc576ba25602,
0xd2000bc15c6ff4e6ae3b33c7a9ef1ca932e300649773143421b6c55a1f486420c6cd4e5ec47d2000,
0xab2af1fe180cc75c750ed30006ac478ed7633e356bb4f00348886a06cd78539ab11e3b5d8cf8d5ae,
0x42cc63e21dd200059d5b74b5000221a81b3d3d675a8a26b9b28d6121e31633e28d328c8ef3008d26,
0x9367b46cb96417b811b3d2800695b1a283f7811b427483f519d32f0573506ae3b33cf38d472b04a4,
0x59731436db1574ab3ed040178d39b389f48001a9ac9c0d295d4004325602826c79e02d30db508de0,
0x47daf875cc56dc38a9955962c3e978d39b389f4a002f6d212247ee50dc7a860756bd0e874a48a195,
0xd29a56c68a875e07311b8695b701c38a995597314362cb6ca7ac2ab1e235640608116a6cf4c00122,
0x88b48858371ea188ef4c6af4d4891f63daf6a50d876a3731c05749540202827246d6b04aca440000,
0xb10b22042145a09b6798b85cf4d0022865731436db8133087d2673a61240944234c0030ecd633,
0x86d6f0dc2d6d61d934c386c00401fd8182e82b4d8a19559731436dbd44b58b1d440000881086db51,
0xdc2d862416bcbd8764d731b5575c070e2aa8d951d6b22f40085ae5b940086ef6732168743786c00,
0x8eccf1ea7ba932e1916543455d35bf9741990683060bb16126ab85cd480089f22d34004891f6a6e5,
0x1c471000370b61da0dc38a8bb6552659730171f49edb318d6ad5000bd9cc85a1d0df53000bd695ab,
0x292281c1955722c17f4e002188747570e2a655654362c156d06d4715e34e6ce271c4003f4f89450e,
0x1007b11b425457a2018282e81b358ce22d4acfd387e8634a695b1a2b5356f541c6161c40042d48,
0xd4a060b82c80a7b0d616d51cc72619d480056d5d6adbaa921dcf7540035328abad480070dc08674a,
0x8a22aabb4aaf7524891fb94370d6189edaf0b0bf0ae06d4c278055d935b51c400695b1a29e046d09,
0xd58007ee2b73755002da6ee028242e7f9e279909d480063d86a96bd00183a2181778718a5686558f,
0x811266b8a58415c74f590015dae9ba80ae8ae800b50e1b5958b6352d60007b1e8427570003509e7b,
0x781b6a2973014c49bb5b00006a28077811b427595a03b7214287d926ba93a741c0ce5bd680067cea,
0xd6800d6b569ee888060a0b181d6d99d6518c09d37715e430a5d64003ab594335900168508a542529,
0x17e63f597b3578291b4242d9075a5a07029526d6400664ea498a5571d32605c87a129781827aaf,
0x73a216b96ba74c8d7400666ef81210c09aed70007b3578291b4242d5fe8801a832ed26294985735b,
0xe1b56d9d4b5945d1d6059297b5bd7168d751846c3b2ca7ba141c0ce5bd64005fe88a243b78126,
0x87a5b073600015a5635c6bb060ba02d79bcc35266375f001f287d8dd78007fb06c18004611b7eb5c,
0x55b605f98fa8ae801a7ba205c60526508ead640045d1d649c1978986fc97886a56b80da768b0cc0b,
0x22a4cd840067dd33aa124988ad80000dc35862328d759b5ed5d7decd5e018291b4242e0b58778a41,
0x116471373af640000c02e41d8c005f98fa882828b60d85426067ca040c904295480ba97620018d,
0x649c1288318625ed85bf25e21a5a97abea56b823a743296c1c87b639f332d91820eae6ba89d56e96,
0x9fa5eabc0c0569cd7c008c634d7e97001ecd5e018291b4242e7f9878c6348dde255b6245d1dad181,
0x4611bd7232340d379a0508d2178aa4431bc11aad2227801f5f5f98fa36ac09a960011747581649c1,
0x8c26ab3660002e2ca025a15c665d3c0aed8624404f65002d7b569656958c182e0b20282a1ea5d87,
0x74ef057b6800210c0a13863678d43131aacb141b878f206508979beda0001e46357367000279ee82,
0x310ba9ba9c3040eadf6b00241a702969a23a70001fcc65af6a00210c0a181ff6900199811a648768,
0x45b6d001f3d19a5db0008cb6b61a7db9218c73026136b002d95a3522943b2c929d9a7b8060a6d973,
0x79a829e5be6d8318625e5cc20312919ba9c0380c8d2236196bdb73737d986cdf3a7000db19760304,
0x80a486f29c001bb80a090b9fed4444dac00dac23d9ea4abeac841966115cd9a01828a52c9fe0a129,
0xa7199da352799feb64b26195cb921874f02a7000a72f05a15c619969f6e48630dc5f6b5c1e67f82e,
0x3700065d985e371001b36b56adc000664e74336e84302da61857066dbc00716f05736e0022b7122a,
0x7cdb3dd0000600c90773000272e282dc8006da0109e7ba08790996ba8b37b3ed0dc5f37dd785a8dc,
0x3aa4314005adf6dd418dce41a441908218ab23f0c635314c50021e88f74cde349f40fdd400dc4df,
0x7110b6fb6f5a148b7cb2bc1feda5e6db4dc5cedcb7b728281e974c51e47f8ca189ef1788c1890419,
0x315dea228960c3b610077815c492ed74d6861aeb9f1893140046de0a268a6069c6570560e2aabad9,
0x2c8ad47b6d00124bee9c001e57ae038fc0053531bcd4800302bb6184852404cad79a44370005f98f,
0xd2180d00065ec2b0800dbdf9b96f66c5abd52a470f3d87775001ed77d4d9e0ffdc8000123fdbc00,
0xbb2ec001816267c8340077deb7c5a768e34a258c6051780c0080df1835ba7c400b94046af7600038,
0xa2ed6b600f87b770b9fe02778d6158792da971bbde4007b1ea46f7800202829bbc1eda5637700180,
0x55c27804cf34850110968e5b642d9262656a1c4ede8006157d8d18c62dfb8aeec497156260db50e1,
0x3304c62a87df000d562d8b4003c1558e5238a4c056557348da8555674f7b0032c4fe29301958a159,
0x5fa7c4dc008d1864dd17609896067edfc00084c98603107eacdf800cd0cc62a87df40046d244ff34,
0x33cd2140448e65c711b642d8913a8714000b2d974df0560f00be531602f90037f62d164dd8062186,
0xcb000c158c8ca341419b7d1b2ded1a888c0be1578a5b6656289bc2714000cb13f8a4c06562a56557,
0xcaf7f001974dd7ebb20d502ec001ec7d1ac849156def074d5edec0045d1d64a58791561711e4e4ed,
0xa2c0fdae1e55f777a8c4515880011649715c5400d6161562da791bb80a09960c464b51e000067f7b,
0xa2e5e03e1e6fb777a82e7f909d48a2559706fc981135e451ac6ba125899a32d41a3d8062000c5588,
0x26097d7aafa95ae08c8758a9d450cb6680063d868c6348dea262eecb50e1b5ad8dff807b18862592,
0xa9377002d4386d6b619ade13f46e1e0b016cb1fe82896c619a001878c634a2c0f879ea42752559bf,
0xa2e0d03e1ec1e0a0b9fe81b32d908b22522c1c00de1244e61e1ac2c0705c96d5c9983312a326b023,
0xb0c2306e32190ee904495d53d2f99a00109d5f5b8060a78aa4276d3576d15c03b1c126d6c008d237,
0xb3b77c1d873857fa268801dfe81b37be7647cc3a20919489ab32b5b7aa1ea041c05a0a0a25b0cea4,
0x58498060a96e0f0ce16a903286023276350c55db0db5190ee4b57531307001ec66acab2d81b3677,
0x8e350c6c332ceeb21ed5e97c1d17c001144f4eedfc006eed036258b45e3b4ec8276e8a935b0001c,
0x1066313299bc1bf573820003508ea4e04005f25b9545e791735f0006ef5b80b5b0003385aa40ca18,
0x20919489ab200cadff5b5f109e06328d707e08370ce1896cc8178db88675c358436c0085aa42755d,
0x80c00d903a22d1948b7f21c4ca9c9db4d5d106d198d7c0017f83689a21e001dfe81b37be7647cc3a,
0x5f5a3012030b9fe81b32c1c008df818cb1c03d7c615a3012030b9fe81b375f00080a0a80df181de7,
0xa257cc1ef9d935b8ca7e0d7670eb767b54d4c8eb47dab3297612de987a0b0b20b0008922d22d6c00,
0x3c5a9452a8235ff001ff3617079258955bc0ca18448136e64078607795eb7f9f10b9ff0011b7827f,
0x4891f9fde077d3f010f16a53aaa08d7fc008ca7e0d7678583b6103adda10571ed6fd4d7fdab4891f,
0x10fd0b01c819b196f530ce16b203286031b20004888b9fc8277e7bb942c0703396f82001ff2275b,
0x83689a21a701e06550db002f9d91ffe06328d782b229c7827fa257c7fc0022e7f7808277d3f9edf9,
0xcd124231e67fa7f0b0079ee0b0018177ad6e02d87fc00386d4b2acb606cd9dece36d3982dffde707,
0x2275bdd9229fddf82c008de8bd6f83002d4b5b80b6380002cac1e0da268801dfe81b37de4005615a,
0xc5e180df3da93850011747764e1000631fb8af558b517477648a589605c48ab8361d396360b0d781,
0x6adb1e1a288aaa60d616d29c9d53850002365463e06a78a6aa700d52b574e18006288520ead11a0e,
0xceea64d1c1e18004591ce1183c011a4cf387fa05ad82e809e23411543cec5353be167e775f9011a9,
0x7f9e49f82e0b0362c60287b458a7869c6246f3860005134256491214f0213cca1a1d4d4c44c220ec,
0xa1f88002288a83585aa4cf618c5f87c0133e198ac0b0de18007ee2bd55c48a787001174693360f38,
0x80a0a78a769c10b6f046cedb67caad97d8a64f888901c05a6b994b6e1800144d0965244843334c88,
0x7ca2497d93070169ae652db880038608f81a922d0de18c0195c5d1a4ce29ce1fe815e45806e2d42e,
0x118ac9db17862c40dc1f0c6ac5800047b886cb176aa184f2aa0df76d15dd3cd31e20009db3b6f1b6,
0xc01959f91a4ce29ce1fe815e45806e2d43f0ba02829e28b27042f88341244853c34ccf9e088ab6aa,
0x45d1a60e7e77531464f558000c01818ad399f8d0491214f1e67f88d01ead9fc88e20008a22d08d83,
0x705a6a9a8021efa0015856a0b8ca3461f85e19606251746933ce4863d53c488f35800058035ddb88,
0x5b4000d436859fe81b6cbeb46a0116216fa002d0360d8000f546522214f3e06394813c72aed8a6fa,
0xed4d362da5c2fa001174698c60e328d1874cdde9f98ace73a780d8b6adc5cc4c9e2fa8a1955b6dd,
0x8d782b233a4911bbed60001e02327fce8000d781dd889229ed4ef39002328d27e0d78161f764e5ed,
0xe1e2a8a58970592979be36cdb00160b56d85b70062581d562d47764e1e2a9de2964afae0d874e739,
0x733548082e7fa06d02fa001ddd2d16464f5b2000657818a5ab2c5fe819f35b4007ee2bd562d45d1d,
0x4f1a5780cfa004c5dcce32686ce40048ae53d5ed536fb003457796d8aac87e404dd9b1a933d875c3,
0x3ea51e1400bef393d4f3a7239481e072a29705c4a990b21ce6a0207bd36c0014d4c5ed3bc0449121,
0x1e079a805cc4ce2000710a18e786001f90134a725b15775480a09874406d42e7fa06972690c012,
0xe15ed4f82e0b03680a1edc847851f1725c06c55d91c454f8007fa067cda56c7884f9247acd05d93e,
0x971af860148fc004fb6c21531464f54f800a936c8633ddb0004591cad88520ea4ab6a6cf618ce4d8,
0x1164c5193d5310003585a3f5b62a4f93e0012247ee5bedebdc9edad8367f93bd0e3f048d079176,
0xcfb8869785002fd1b8ac0d0cf4da865dcc9db0003d4f3a7239481e0735ca42eaa3988781e806963f,
0x5dc671b0be9046700085a903786339360d58fd1c20eaae169c3f4ff3c6804803c8fc007836c7fa06,
0x354f53f4f1adb6c7fa064db3ebe0ec6be224ec473417619c005353a3b0cf2cd214d91e42cd02b206,
0x8fd2247c83aa867b96fb7b5ebdcab65353b0d1fe818d53c4d0cfaf8481767f2186bc670003786067,
0x335736069c02e2f800b96fb7b772ad94d0d206362f898a29791958a1701ac6c0013e8a19508e29,
0x18cb36ce9f8677b1ea87a9c9ea22300be8a5958a22a0d42c85a067106ccb90b215bea925d08467,
0x7ae39482147623f001f6a916bcf6181e4764793e001ec7aa1e49222300be8a568656281ad1ecd86c,
0x1fd3c331b2a18120526a9a8005ad6a33df78e67000085dda7e9dded224ca5351cad8795ad7633cd2,
0x9a978598d6ce4009aa9c3d51cad8f11e5205accf9a8007836d7fa06799f36c6701e51ead876860f3,
0x335735fd8190b6d86eb6973dc8008e63333f6c000b11e2068cef8cf8008a568656280d6164fa3f,
0x33efb0011a4cdde4c467b5ed91b36cdca295a339656284891f0d6e5bededad94d1e4f15ad2033c6c,
0x6adec7aa1ea702c7fb6f8fc00459193d5f7001ed54f767dd530012247ee5bededad94d1e4f15ad20,
0x15ab99a800b546cb5d815a13e54d4d7de3f46d187b36d7fa061e5e67cf436adb19c23f002fb9aa3f,
0x6cb39003387998164a9c492563f4cc04a86bec0046d187b158569e67fa053402e809e24f10c33c46,
0x2a6073f4f19e08c222b8a9862269742a400851d17557481d936c64a9443081c00ada8e3cdbc4f271,
0x8142e0b036809e22a522b94f57bab64ecd02a400ce47934051491214f25633cf33b91c42cec6da60,
0xb8b08085e6c7545d45d17400333349dd8a9440048ae57b9ef4c524604cccd27762a07001f7bedfe,
0x11ead85d4c7387f9ee3b02ebfcb0809f9865b1d51c31740060592945244f1e67bdfe33e577e404,
0x790a953607175197b8ef7e4044853c6c4ec33d69864d9731c35745d0005d34124484f64591c3b05d,
0x2a4ef534f5472b63c46b481113b9b69897079207001164c4bf64a4683e5d6d4a36f55d2a4005615a,
0x3d4f1776b64467a129be9fa5d21821a905d0014d5c5ee251164c4a9605921de7a95a43040a9001b1,
0x5ad663f84a9f8a90023f3866a175ec7aa1ea71243002c7fa06dbc30cb8278060747ee57ade52a5f7,
0x81b2e2a5164c4bf605925d67a96c7733032861665af3d62ea49f8862a400601ee3b27a8e11e332f6,
0x6cdf28e000b5e51b552448558799ef3d9fe8e02c7668e918005696bb56d78fc007b1ea879243002c,
0x4e8004891f4e8cf2a63f8e246600ec945212a400459319198191800385687b5981e4d68e11e8bdd9,
0x49051799ef7f82e0b2ff2c202a39666f1b49c53a001803bdee491214f1e67f8ec33eff471b1bd569,
0x59a2f6ae46002d7b55587913a4e800600ef4853c3b0cf472f5599691de380013a459316059294656,
0x81b2e09e0a9765b6f83286111cf5c1a92ae218179fa9b226f6598a90013a5693a000e15a1ed4f8d6,
0x9aad58e0008a6466562ab5dc4b566a4e8002a638459194c58164a46b5ed54e9ec7aa1e4927a0b0bf,
0x6ccd68bd3d000358593a73478cf9ca8fd3d4d934341ef3da3676638386d5662d9c07028613d002d7,
0x9edfa0b1fe819ed782647cdf96c5a5d4e80599ab8d8004f6329edfa0b1fe819ed661e69930681168,
0xccd3d0013d8d8358593a736f8729fd81a38385110b21eb55b6b650db69926f973968684e8008cb1c,
0xb6565cc331436dbc9a04caaf885b17860374e8008e0e1596d57833118ed95ad0d33edb4832672a16,
0x15a18958350b2168784f2442a2f23e4e800c32ca60d81afd3a8a1958a5cd8b13d8ca857ead5782d7,
0x4f4004cd4d4e98cc0232b50e1b59615615ab62da798517fa05342db0ba02789214f33c4319564a28,
0x875cc6e95d5b9c38a9cd8b19591800601654ca38001f9d2b76bd95b8d800601a145965001cd1e2b9,
0xb5ed5d7158569e67fa0534cd00ba02789214a50c6f04615a18ab717c088889e786db478e1f9011b1,
0x76d5d745c38b1db0013ac170cb29835fa88606fb3875c8ca464e8007834ba29a501180c1116bec00,
0xba0278921431bc11856862adc5c889e1dba217e4cd3c3ccee45a4600181d1e277e4046c61d731ba,
0x48ceb3416b34a78a18c832a188716a5d837cf5e987aa403c859fb04000e1d7158569e67fa0534cd0,
0x130635733481d872a1ac10003ccee45b33002295a195746283595b0d6166ad3ec18004c8ee4813c,
0xc616b0dcac1000338c85af0400246b55e0b5f045fa88a29a5011ed77532918004cf6c607047b5f9,
0xccd20762197315b869d172a294c8004cb045fa88a29dd694044c8004cd81aff33a1520ca30486037,
0xc02d44f15a341320030cb298365e468ca35c71fab55e0b5e784c9ed7e4046968aa017e6ad33606bf,
0x36de05f9868d237a260d225abc540477489001605f9868d1fa231e09f53a0013a4cb05632324cf33,
0x6498191b1c9ee85a001c6ad5396d6a0ca181ff0400381d9dab54d6a91800d62cab2d97b36ce4e8e1,
0x6f04615a18ab7172227801ddbd7e885f889000e15a2d57803b2c9fe819f329759859b16950c31533,
0x6057ea21db00089c32cab2d97c12d7b575c5615a8c9e67fa0534023e04d30b82c80a0a879e24850c,
0x7fa05340630d423e047934e160b82c80a0a879e248696431bc11856862adc5c88996786f8074a75f,
0x30cb2acb76ce15a304b54b2818a5d6616430c5bc1334776453769685a1002d7b575c5615a8c9e6,
0x19c670011b461ec4c9fb8af558b7878aa29225a1d62cab2ecdb39374e8e136de05f986a260dbec89,
0x8a5375f98663e89a220d01e06bac670011736d92625ecdde774dc00c158c60f008ca8846b074c6f9
]

private def ch_1_1 : List Nat := [
0xb82c809a163702c36fb00271891bc68400a268801e06bad3a000e1b52ca77acbb3467d562de1e2a,
0x2cab2d7e8353a77afb4908a6b086a2c0fdae1ede1589d5e4132679a009c10007b158569e67fb17,
0x7065e6f99a7ff80b2acbb36cede6f9581ff0018663e348dee486304b5380bedea8792403c86a2f04,
0x6fb459767e9e82121aa40c00069d85012030b9fe81b3780c007ee2bd562de1e2a8a70445d1d64989,
0xc02cdb391a80ef9581ec7aa1e4929c888c02fa29656288a8350b2167fa067136f0c027cba0142e07,
0x34a39480508a1958a5ca2fa16aa9890de1821cc8a1c50000350b2167fa06dea0914050002cab2d83,
0x14607799fe816570b82c809e22405e685144c0900013fdf0947f83681c007b1ea879244fcc0564cf,
0xc0007fa050b83680b7d485308f37ea1d8a212ad11a0ec5e18cf43107eac81c00711b642d3000256,
0x56961792dab6f3c656288a835858906491a1305e81de625124df25c341b2cd03605218479931da66,
0x4853c655928a10c958350b21687856860910a8bc13e3e1400019dffc158c8ca340c2d4b5ad814158,
0x8b758b2acb606cdb3b79be56014000633008cad4b59615615ab62dab6de67fa0534051cf02e809e2,
0x7f64a7885000035d9e1631606db42e8095c5c196842486f06700133140e1b50dbc0050000507ee2b,
0x61a347ee2bd562de1e2a7ead4b2a29b55e0b2d7e63e0da2a7db908cdac67c703b01984206165c0c5,
0x5717065a10921bc19c000ed8420570799fe8142e809e24310f6f2107c9b019c000c11b461ec14305,
0xc55449f48b2f000bb18b24000775df7b544204007828a9f40fdac679ee820d7670a20282b66818b2,
0x1727b19c0019d09514bc7e4046ae176a5afaf61d701cc576d36ea02826d1311e25cc67001dd7b481,
0x5080612a7b58000386d4b297fb2e0db36ce4e9de5089019decd5e0a424bc0ba06dd8a20d6e857006,
0x7fc002947049961001868d237a8ae48606719c0061ed78d237a8a0db34a24e8902f15eddb600d6e8,
0xb517f7fd9f3a9d3d69f449a129045c2621e6c89e0b65ea92afab3730a2919e4208603181c0019d68,
0x628baf40bc10005fa0d50b6b17361a2e82ba6ec002d4b2ad55fecb581600030cd6616d8a91000e1,
0x745c06f52a4a800621804591934594a415bbd98800383dd916777060005c2636187a5e0b5929076b,
0x1f36b52a6d3766ad4c7748b5048b0012a7e6907752a00188c192a7e5dd45919a40d134400bd95b,
0x32c64a768fa7aaf0d6167048bbcaccb3ad0b44d810ed34b55040844000d1cca8222d80679825048b,
0x8a58f5855e81d878c6348dea2d80285c1b6a4560bb3045098964a8b9780f111bf452736b1ae84962,
0xa6b52b8a4438d80018712aa2a082834400cd629656288a9617115e6a05f22c007ee2bd562de1e2a,
0x8d0d10019f3964c438f44b40036216409f6033739065b0a4d800324292ac438a1408000b6415480b,
0x8a22aab9610795e17d266a06586061360d1408350b71c90699061bf974d1001024b5684080061cd1,
0xa7ed06d550001f37e5b36954c85e1b6bd02000d87cdf91c770cdc71001a46773763963360006558f,
0x168000605a976426fd99d345a0030fa2c3354aae640587d28369902601974a1506158b45960002cf,
0x42d0ecb8753367816987aa68bd8c5a000e1b5481b650d2485aaaea318190d8df4a2d601c45c3a926,
0x8a2b01d42954ac0ac823d8c0d9ee8bcb9873865bb5421b6687434551680058478292328d55e9ef1c,
0xc732ea66876fc219756200190161f49e6826b85c855267224c698c2a0d60000370b47a862418ec5a,
0xa81880024c69a8a204d83952d42c758607e40000361f37e720400d8000e54b50b498ea4b40008e7b,
0x6c9a6a2e8a03c81a08178b07e860754b59d601976914e639b38ba07001f3ba9f9dc34867400720d7,
0x2318dea2181908124c69a8a2059d601976914e639b38b99d00162a92ac6416081188931008c634,
0x8607ea3c0090b21c8337c799758f7053a2674a61003447cdf9d2242002049873086c006410081100,
0x58000a45c88872208eac64212bb6910021ba3d9d402ac08e35c73226ba7898481a44003952d42c75,
0xa440008419a1e4102c18aca070022881e91d5d60ab0239ec1b172414982902c5f54a2cac87e86075,
0xa450072221c89000028f6774d401bfab25d81d0000161a3f4d6fe5d81ea4ab00e640588024ca0da6,
0x18204841a67090f676181d50e52ce5400003181f8b19d0010958078292329ef1c42f2e09c7e86075,
0xf71da440069a913970943dc2a440052f1d70a9100216401ec78284a2a78c70cf1e22808eacc4d90,
0x1c862221c8823b0299498b4a8612641880033018e10a6400a128a9e005c7023c4e918121b66749,
0x53a2e6cea0002a2c8f37c831e65d4e58db374a26a7800c8a9908d26b0213642a2c969900213bb613,
0x6cdadbda1d5da5330cd8002c07094b6ca9e640d88c6a07cdf96cdadbda1d5da5330cd80018065d8e,
0xa8d90183638128b1c47100075438a48a29178081424e59098886e99360238d5ae986a2642a07cdf9,
0x5418562d16248007cdf96cd4b4adab2f4bd003505a8d5719b14ad2b00337dc14b0034d6fe5d062ab,
0xac0352f400424e542d0e29c963aa0282492ac2491e3568ca35709b0c72a39e3632068b2f58065d28,
0xc0c7a8617e8ed2b7f892156ed2f612780920007c0fcbd4ac007f8552f5e046c9224800a12781cb1c,
0x718f746d09a3ce50dc7a8610e1d5c600118498ea7162c71800842ed849e03de84461ae6200085837,
0x5ab4f86c0066729719c60022c751d4001fe155c6c6b038e57f14988910f4499c53e62c718005f988,
0xa0c28ab242692a086c007e776bdb50908000642181e83a1c278a02827926c7f214c744d19f36c5b3,
0x6ba1b9119094df37e720909b3bd9318f62aa916fd4162100400018065da46794e94c0069a1ba900e,
0xc0e398eb6c85a328d57f14a7bc72f01d688cba7878081425bf975c610204d325309e4281ea410000,
0x8ecd85880046de0a2a7869b1c484cf1e22870823b016f00204d33491e07ac71009e11b781620031a,
0xa2162858bdac07a0b5e020478d5a358ee4146d099ef1c7232e1c599ca492100001d5625bd001e82d,
0xa2092db31cc8a7878092000a74007a0b63b3609200216c0d7e29cbdac1e01e11bc8871000405f8a7,
0x861fe2505525a028265c100bd36071248400020489d993600046d18c09e0cc2289e078c70bd0017f,
0x460bd798f7155731c400884d879892001ae841994a5e25cc559e32278071002fecc50db6dd41f8b5,
0x930d8000cd1550eb687a85973bc36e665263dcf4930bd0011b461e0798f79e17315492000921c51b,
0x656fe751620019935f0b360b12d6286550d750d800206101958a22a2934242d261fa181d50e1e8f4,
0x72040579958a0782931c42e781fa18204754387a192a49098065da44a14e390d8000b12d46e8a173,
0x36000b64d87377242dd736000888d885837c0c7a8612b818406558f8a2ae29061438d8000d858a06,
0x8830e7f7056dad94352b001093611a51508394d8000d8c158c8c8cf8e735735fd8190b1b9b675d73,
0x361e09e31c33c788a1954ad6fc158c8e52072887aa8d8002d9bf90d751cd2d606888405bc0046908,
0xb6440b69958a0a42c5fe42c9679a09425e236000c158c8ca3933dc6001fd819e20ba02431bc5bc00,
0x348cf1e335819200fcac9e2aa21c87002d7c158cc023446987c6a1b0017fa21813616fcd70e889c6,
0x930f43e5263e4006a22c7166100376a923d001a50f2e50f0002c43fa29a5bd2e5aa83cbf4ac001c6,
0x7606dba132b0002b1fe81b35d023c8e59935d5c0f28a78109831ae840f942e6129228654ac000b3,
0x4c6f95fe88774047e4ac8a5958a22a0d616d16fa8f5a56c599cf786a2a1d781cc70d09d52026a02e,
0x5066100081b99f96c6f68775470e610018065f446794e67800bb61283000c158cb36328d11a80f1a,
0x695a6b954cd2ddd3d541a3c008ce3f711b26b87f8c6359e6b90d61602a029868a696e55334b774f5,
0xd6019ef22788c01557367800859f6a3e8a206e6ba9f98d9b15a978bdaae6ba3556d8f8f1d1a3c00,
0xbd9b1d534a70eae8758fcf47f8f67098400d2ddd7b544504f5504007fa0629526679f36ce61a3f56,
0xd52700018065e70d2d4e811b335a2f98400295c849941832619c1410018065d9853a70001f9b9404,
0xb21ed510f57ad25109726e941001f9b94046c6708661d7273dd523dd2966ab9d163f6c86400731c3,
0x8a22a50606295c887d6167a0c50400d5d61829610002e0b20282a7bd5c35859417f5e298619d2ddd,
0x1c5fd819e2588bd00040656288a8b1290787fa3542e7bc7065860c009e011c4bd36071002295a195,
0x654d18a22adb3868eb038ca35859619eea45700e9042954aae16190182838014bcfc600037288a33,
0x20478db0a7ac05a58060002359ef1cd372e9e1c86fc81974d8c0c72168810021690875a920736000,
0x94da4d2d4e7d0e46cd2842a26292283a59549afe4362e1705574a7b85463180007cc60bf90d15494,
0x8aa1d585c3d041d3e15cb1a831603c002d9504bdd5e01829e20b9fe81b35d3a228cc7e8606060197,
0x7fa06be6c822df37e6390f229656288a9610d55c8f45f285a80f000d38b30f216b963d6c423cf628,
0x2e57b4587ade55c8600021192ef61600046d095157fa2060c158cb34ac8ca34d5e0182a037882e,
0x2c8b6498bd001fe79a617cda5287560d6019ef1c302785cc554c23329c0085860284005f97fc6881,
0x2486a100008a568656288a8bd7fa06798a746a6e5fa88a2a61015f3285a529c0020688a28a729c00,
0x65628b69730b0b8a083c000b158a28b6995b6efeb746a00335c3a228cc71101958a0b11e1fe9ef1c,
0x8812b655d38a2ed0b27b0d64a394e74606a0003c7b1e02b2d929c407f6060ba0a1a91a4212bd457e,
0x571ce72e502480074f0adb2ae63c92001f262071000d7c2c6a2c4b58a195b750d752db1a80046908,
0x1fd1aa29656288a82c9ec350da160a892831f2842ed780bd929e291013863175fdaea106a00092,
0x10229656288a82cd5a169ec2a0d092831f2841e02f55c3823329d1a204711a8005fa846b918314a7,
0x3f2ae842131c50b381ae19a3186022c59be9e6b99740a82b1b09819ab0a70002e80a0ad5cacb646a,
0xabaac08819974c50015c29d1b4260cdbaf16a233db0658618f4b6ae184a7001e63de0046126265c5,
0x8c4a81fe1842e79ae4ce6f80a8290fc6ce531499361f3181a518000601974c5466158e3a56436000,
0x4398f186ae18000831f2840f76b9181c40029ef0831f2842ed84c71781e63dcd2c5a8a46126711ae,
0x3916789947730a7001f34094b7753129c00858608d471dbaf0431266a0e73ddc4932333d06586239,
0xd0a4e1800046d096b9c878b425712674dbf39e2297418ab98f05e3a8e6833d0a7601974c5286154b,
0x39d181c4004310f19a186c06600081a20600df560d6188060a8d41e0b4719070d29de03de8a499a6,
0x433697387100060469089b97ea20714250c781e6a2a04698058590fdba10199b08615c1fc60000e5,
0xafd1b461c4798f7811233d071571d384302860660dce791111706ae07e35044d395a8c04010000a5,
0x7fb2f8a5958a22a040100003c6646a7fa0610229656288a81010000c00ac044001818164a885f97f,
0xb750d735c7be216b6e2c444378631904000656288a8bdd5a16572f874f657ca10372057886618000,
0x85968be06600229bfadd435cd71ef885adb8b1110de18c6460001993dd233d0100ba02828608a6fe,
0x47d2265628294714306a7cca10dcaf8613b6bded3ee1d0400065d985346a0002e82860656282f756,
0x19564a288a8bd0b21e711689ec35859ca445be6da5ab69731a06600010199fecca64799328a568,
0x654668a1993dcbd0b1235727b3d1d30d6164864ac0a1878b01d941000229bfadd435cdb6e2cc9881,
0x5fa6a1000061e318d1aed7811002d4b2ad5b2d8386c11b6440606885f97fafd1b461e0041fd81881,
0x1000019881775df41d4338c66001f9d280469d5b58cd5204004cb47af9f9d28660006860625a21cd,
0x850e32ddb55c466002290fc404690889d7e7353d8a288a362c6582399415abc6665d805394650cfb,
0x9a9c4198004ce274a57e4f53071288a34b8199978e18053946404fb5c5072dc66002197774777d07,
0xab717222239e0668a43f2070e9b44010000606885fabf9a9cd20400656288a83585866606885fabf,
0x863021000061c11a5d6f1980046d18d72328d1e67fa05340d30ba02829e243d0c2d9bc1584686302,
0x6a05f10000040e15615a10305633008d11a61f1a040001991b46040799fe815a20ba027890c6f056,
0x29c00c158cc02328d08b61ce18e6d50f199101958a22a5843557a4c17cf4498810022935d5e3e62c,
0x102fe4363915494c905a4004000195346288ab6c8e6355841e5785f499a83d065862129302d904a7,
0x88a338e97e3459fa22297d3246b05a85a12932f029c00b557f666d7b66887d18122e2088a3329e29,
0x2b19c74df4849ac100008a6b1736f8858978b02d0785f9065d4984a87818a8f630368b2b00022e20,
0x7205a00181a217e8e8ac655928a81e17e5d499bf6348a848a7000403855661e348dca7606885fa3a,
0x386d55fc3ca21810400086d878d237b555629c8b516228ce3a5f8d1a2229c905aa89907d1ac84a4c,
0xf000042d4c30e16323461d1b141eccac10002cab2d83041ecd5e018291b4242e7fa06788811005a,
0x46a2230157564be368d28a556855d30c0003c1238e520300ed55d59478da349568545c8a1d31e229,
0x775e36ae7eb491f20ed3a989a100002702155a7a7783c002d4385870c32b66dec7aa1e7d1246c83c,
0x2fa29656288a8350b1fe819c47cf2e09e0142d306fa62975e4100210f27a491de38587100008f6a4,
0x20e4847c2e7fa066c5f322c00711d342d5c75dcb739122040061ce17797fa205a001ec7aa1e888c0,
0xa908b001cb7095c29c0047d343cc9c0020c49334206228e63c11cf4479cbbcd5c5d9c570aaea981f,
0xc0aed8613b0df3d216a42b000656288a8358588b3dd1ead8f24809c3b083a98a7c0aed8613b09485,
0x8b10b3d734714b67fa067cf35889fc860476bd76214000b86e80a0ac6e4811c1f5d5f1b11af2d800,
0x809f1234006c51f20daf862a67f08d000f747ab63c920270ec20ead2b1c2a9823abea72148d4893b,
0x75f1b92023448470e1c2bcdda7c678abd766c4ff47cb62340088a3911cf4479c2bcd762376f7f82e,
0x9e0c500335735fd42db62d800632cdc1e329f931be69c21c8dcd5cd81a2c42c2e2c43f80a0a8a1c5,
0x236d9436db2da39db3038ce163d27bc7285478c57fa06ccac24c69cd1ab6bccca2fd76234000fc7c,
0x9f931be487214d8000d1632cdc1dc68ca7e4c6f9214d3002d94376c8cf1c316787f8553440049334,
0x81a0449332b0954a71b33f54d2340035d5cb74d38308d23400780d32d8d8b650d34c00632cdc1e32,
0xdc8d1c0e167803f7fa0649332b0ae64c69c3bcfd5348d0008d142d9cc772434d1c0e16b6de00fdfe,
0xb0948bccf53e9f3472546bcd30006a64df3571cbbddb3dd23d6ade947d766bcd10022923599142d9,
0x11cd300050cfa338d67bc72851fa183032e0c87596d36df8d1c0b6e34de079a785cc55344004929c,
0xc72851f8e0860c08407534d24a72c23d242ad9df794f59e20834c00780f79fd1ead89c3b0c75a976,
0x22c002c5fe81b32cd4a44c6228e50b2ba16e1aa43459935d5c34d8cb36f98ca7e22cd10033e8ce7b,
0x239db2338d4f49ee851911eadaf32fd763291f31e180dc1f0c6ac34c00632cdc1ef98ca7e22d31,
0x1244900124a720ccd0d3205c474e1642d5c0dc35861d72d0af9ee8544ab6bcdda2fd202717631cd3,
0x85881c0a18b133d07c31ab0c7002328d67ba142c81b2e97421126180dc1f0c6ac31c0031cc95a976,
0x13134cf747ab63c920270ec31f6c8ce328d67ba1464126180dc1f0c6ac124007110b6f8c733c35,
0x1b21665d4d2a46c0019922c491240068d7d0109c0b82c80a0a879f17ade77a50731c007fa06cc89c,
0xbc29215573b68490011ecd8d3001e079a785cc5522c007106c9ecc00b20609e014c173b686c00035,
0x65d4d2a45d0011a235958a22a344c7124505a2d91b36c8ce7bc72853002c7fa0622d24330d32be16,
0xcba01174d3888be4c06b989707905d00181afd925567a7125d96dbe0ce1644432861c1ab81f8d45d,
0x64ca9001aca9eb36a8cb47912ae45c11956234007fa065548b002222f86c001958a22a0b1fe81827,
0x80a0a8a1e80581c974212a48d5accb482fd858c88603723400b5dacb56a40de1823420234007d26b,
0x386229bd301b1be98a5d791705586b64e94479f4bc1aa70aa3174008a46c606bf9e9cd3308b0b8b1,
0x302229bc6c4c1be98a5d791705586b26d1e234004fcc023595176288a8c70b206a2027cba01605de,
0x69569162e538deb934e4001dd0e5807e74a56cd8000ab0d42b016329ce41a0dac8dc4802abc34400,
0x2a593789562a4008dea47db370941d0f2b97900a9a679a0cd83919750d69519ad2567239c007cdad,
0x45ab6775803604a8cb75234002fc957cda5b964d794e628d6e2540065d8051a9b256f65b895001f4,
0x9f2e8060a2362042351c39c4705be9ba5d346162a5ac8dea47d8e70941d0f2b9a71e402a69a0c95,
0x60c5d5fa88605de3848d8a4b93006c1740088108c3a062f82e828b92e4006558f8a22aab82c7fa06,
0x5c00f0386b1c28b905271a4847797fa208d000e15588426ea3210002e4c01b06c001241430cb2acb,
0x8d237a22a203c0e778e10a28b2198aa0d15014a29308d000c088a6f4c1be55e62975837905a8d237,
0xc0be0018177b0c3858c8d1872e4001b229656288a82c81827cba018288d46a6ec158fc31835f85a,
0xafc4aa2c8662915849e8829b70ba0655b2e6fe5d64a29ac6f8734848b1272645d00305633008ca34,
0x61a34a2c0f23400475c166886000e15598725ee4210001748d2e4bec318316a888d2375f97f3840f,
0xad03126400b557fb5e88a05682ec3b2a9272e40063d7eb9288a0587384bb7fc3b2a9272640062486,
0x8583286099493773318f5fae4a040a0a2ac08c1b8ca35904c65aec5121c1aa08d000992e4e161e31,
0x50d69501ad24e722e4009ea810a0ba9bdbe97421ab2af0de1808099001929765b6f88dc31819e833,
0x988baa0cb9a72b62fc93345f3696e5935dd28e9b5b9d524c0065d8062d66a6ef634400cdce465d80,
0xf0c4792622e4000ae830140698294791d3558b9000ba02a62aa1e426d5628c00a91f606c3c79267,
0x24c002e4930ae41a0c6901570981e424c00a90930f0c47926224c009bd08310d1001b628cb9a9093,
0x384a924d878dea26b115788e52897024c00491ac8df818ca3561b0cb284a5f91e6a8a324ea3ad5c1,
0x1ad5c28c0061cea49c5c1ad5c28c0045d8f345b66fa5d24e7a264215fb0cabd8608218b9093001de,
0x1aec3570318d77be04b90018fb9186c317ea042802aac08c1b8ca35904c6b14ed706a828d1e1205c,
0x3cb90027a0ce160ca1828d1d3b4b93637b61e3728c00386ef5fe12a04f00a2c3360004911e3c05c,
0x7aa1e0b01c7fa0609e01828936488d6825b28d8177b0c386d6626d82e58761b2cc61bb234008d28b,
0xa0c9300237a97639f28b31d7f3840de1241e0c2d85acda580d002d4c308486189218c83795921000,
0x2edaea7484b2acb6048661ee4036188781c96c330ca16034003857f24e12665686248621800309a6,
0x49844001ec2351bd5d098060a7882e7fa061116145d1d579927065e6f9bf25c98886af498238ca35,
0x5e1d13ba0f7e5447ac4400337bab846088600235d7484000443504400199bbe0c1fc005a23f0ec7f,
0x5fe88a24077fa06781091fcdb5a359858a2bc2c3ad20c112182138108eaf25c86dc5f3b99536c564,
0xbb61084e1848644380f204e02b8d14960c1246e2b72e0b787100168224bd7fa06d64712846a22400,
0x8ca7e0d76785a10bb844002d9d4889666041c437d661881b17c082e772481c400d96061c6ef57b02,
0x4384400199831d3bc15e2240061a0d1c400475c11111b461e0a24c7e107162537b36ce9fd995f35b,
0x6f84463d7ea2289780078190946c71b675985b52225ff0eef02892687eac08e356bb6a8616b21064,
0x109514a58182e0b2029edbb0d78108f67b7153ab16bb78a837e3d7774b511473e884001926065e,
0xb27b0d42385aaf0a8a7940910016850adf0ee889849146c8421000780bd7fa06a29f3d65a528491,
0x1a7b25c003a92643093578a52f60624c0074e1018dae8d4930010946e0c3a9d34995e0eca58182e,
0x46d18c09d37715c430a52f60625c00b675221199810917828a24d1825e06d6768858840002cd9435,
0x19925cea4990c395082620c245d35bd5c29491001e09f40fdac4c98c097fa050b9e28389326000,
0x85daf6a576876bd30dcc809c06e95d19c00386d4b2ad5b2c4445d8f5f88461a34b92182445019c44,
0xb2ad55fecbb5ed8b360dd49175098f2418d22ae44ea18811ae19de02327d210002f1f9011ab6cd4c,
0x2111b46050c32ca76c84001878c6348dc8456958045aec358d499bc80a090b9fe789e642484002d4,
0x342160b82c80a0a879e24850c770463f056862ad6c3022219b9e29601e65d7dbe5f908a218122800,
0x60589cea329f83b579d318e1018c005f9868d27d230910015a561fa8c9e67fa050d78108c7918c36,
0x198660019b2295a6b811c3411002d55fed88375245e0424c8a0011b4608ab55e0666d7b635224517,
0xcaecab2c6361e318d23719acd66c118330d6b9ac5697f8351763c90b913a8606704000b5ed556958,
0xb29de5fecba26888340781917bad8f044000040200df07d5f8b9c107ee2bd562de1e2a8a40d11084,
0xb34636359b62a8b2e675130668357e31e0bbe4110036b99e6802466001f2c346300380cac44002d4,
0x13000809a11980045eb4649810c618956770ca160cc4c0018c7ee2b8b7870455a561ae79044b2acb,
0x7fa0679809970677ec4c04400655838a22a95a7b079930d61699af019c008af556ec4c99d7e6067c,
0x725d9ad9319c009ce6e2aef08584c001878c6340470cb5ed5569586b9e418d8d62a8b2e6241982e,
0xa34278060a788ba19c4c001b9132407884c0002e0b066210008184c19cc48286609c4c001519d5be,
0xcdda9d1e1c24000b3d69b42d173ed383e9016490001826031522800634d08c8670011e2120613224,
0x70272e6018282802a667887b85a6bab0762aa186f82306e3596e60318d190418aa08a7cee66c490,
0xb489db4c12002e5161dd7971590c3a16000cdeb6a703a1049f574930007bbc21624400a5224a568d,
0x7cdb16ad2a048000277d04a7bb148a089f3abc199601424ecf161b169569a28f83f61d4b9dd78715,
0x721e1981a04a34a2c09048000b4058fae80a41aaac1a002160a63e04a32e0423abeac0a28222858,
0x3333414e516298145d8f5f86747884131fe8199c241b9741dc76a4099e6078a6c6f9084390624666,
0xa268aa108a0c6ac08e3206ae5777150ea431048f59907428fa06800694807c404c55e906800491b2,
0x7e4046c61c765c072574104007774777d07784b738d7113000b974777e1144dd5784b75c44100007,
0xa0a94a2023abeac705c20c6b8aee843510e2e04c105976031562d94b3d66b4cb0b490723c1a00041,
0x1040045e679a26063d7e068518ca7bbec8c860070e27806800478846c1aa8603704c38858aa06a7b,
0x22800229a03c2fc228005c13f72d534d54d3c48a000115fce120000386d5d96d9b685800289a2007,
0x162d54929cb66da23c8ae06a49ec9e0ed5c1600065d3823c0022a0c665705cd3f54d4d3c5033ea4f,
0xb5ed556958945e4490b279a572808a46522dfc5e98c518ca7b230079e007000b03d89f5d08a000e1,
0x56a5101c00b5584b5f025716874c8c000b2162d5612d7c095c5a1d322800386fb160008582a0d058,
0xcada05f91d3b521cd2ed772509202a8583722800c32cb5f91de10070dc35862329ec8a490af230e1,
0x475c13b57c485ac23c003855a560da94524799fe0b82c01c8c0004131c8022850c30075f93901c00,
0xa202e228900008f78124cd1ac8df818c98680f84be69ce088277e7b010bf6c5b35d88f002899fd7e,
0xa267f31d7e47784704ed5f121d6e32bb67e0d616bb88c00124830f0771d34395c3b51e4483b29606,
0xa1680331536ae3f37c8f001a03b521bb6ef8182e2288a000506272b68277b2c63b36ce2308f241e0,
0x4852c24e5b2aa160d433a148a0001c9ef670923fa18cb24c002be16bc2ed6586a7cca1695b191b1c,
0x47c8f002359ee85070cc96e3f0ca1832c31b0c8f001e0a24c75f91d229395a0b20edfe819e62948f,
0x9042624c004753f4e4af0ee16a20c7a708f23c007fa06bc20c6586a7cc8fe076754e3f534df3c5ab,
0xaadc154ab54380814a3e0f40085af02aa5b0721e891b269a3fa4df608eafab1c15490e32e7703283,
0xf4005a08f63d7ea203b478930d4ab0f47b96e558fc1c879e4a4ef07212f179736ec4e80a770b6e8,
0x858af24000a2688781838322b8b787771d3106069795c721be455123c0ed4388f0008a4903d68090,
0x82a7bd5a1633c97bc302862c40c42507eac240005724474c138630225c003c2ed481d33b55c47af0,
0xd6164442adb49225cdc816da6d892001fe8189049121798ed47520655838a9c4445be9772e07a02,
0x8a22d65497000900b82c808923c2ed482fc74ced0aa165711e2bc9200124484ed4759560e2a9edc4,
0x60e7b248006808f2017e2402e261213b51d2fad92488f000f0bb520bf1d33b42a8595c478af26000,
0xab09800355990920002c878925a355734ae859cabe1fd445be6da5ab68685cc68000ad2ca164e435,
0x96c79002162a9cb96f2e9eccf4fa3f1e6b68909d65d4d7b5b335a2f1e40054ca1534f3274000c41f,
0x486d9782895f8c74f0687fa06798925a0798af878aa5e229be1a000655838a8790d75682a8507833,
0x22a0aa0ea80289e00293891ae27400070160ae5b904339de7a02c8a000aa1da5ba4f2e1e40014124,
0x5e1b1744f83ba0f4945b2800003e9a03886907710a5f354ca19e9b11d16a280000d4068d49d0582b,
0x591786c5d13b96a83df96b9df9e51915ca30001c05a0196de228232e042321aafdc5907cd5328564,
0x904aa0a5279eb6a8603229400476b47049e85ac32822428e35274a00038108c86abf71641f354ee6,
0x1680edc828a0c2818fa88a50dc3527a188d5c12754a22879ad47900216ab0238d49d0701606e5b,
0x2e41020007055243ab5148088f808000685fe89a20417fa06781834562bd57878aa5e1e4db1c479,
0x20080003b2ac7b2d25b95527cba1e7929372dc84bc5e5dd736ec4e80a77ba02d62683022aba8c15,
0x3886907710a5f354ee69e9b11d16a1480006c649063f0a4cc9e8520018f294932a127054000d406,
0x2a2c3ad086dc5f354ee65e1646c4f83b9d14960f16c5b002328d49d0701696caa49ca8b0eb414aa4,
0x6c9a65ac74288a84bd272aa5b9545e791736ec4e80a770a00ca0c0c002c3ad0a31d0000725b2a927,
0x7d815001976099853c4e001f354ee6ba9b15a815001921e65e6f815475c114b8108eaf6405b87a24,
0x14aaca88238d49d0702706e0a26641a0c0a0a552aa25b02c219dc0c000739e42809a0a148005ac15,
0x2aa805400e0423dceaf1480004480386d577a89a21e060c3b8322be1e2a0311763c4e7cee669415,
0xe1c4e8a91e7cee6054aa1da18695b2332e4892779e81c09e0a96c528d43131aacb141b70641a0c0b,
0x5accf48d207dceb47db16ad6a0c4006562be1d176483d979be06c0063d7ea2688781830ed248322b,
0x31c4964879bb46a7cc528d67ba172e96c3286025260150013e54d4d0c4d06c91e890aacba5b14800,
0x561e479924832516c8676062447827804aa981306da2a42d950480c002d577ad70541b8ab8760e88,
0xcd1b260467055958a9c442dbe14a669759303000cb81e198520022be1c128a815002f0030153855a,
0x1920f65e6f83d001839ee85a232e0cd7e1265b6485b00216be00c5a011b5ed556958791e649251,
0x9f2e9218009565b7932e17973a4e756ee0272ee8aaea2708737b5b3359f38bd971d00057cdfcdc73,
0x29372c4e9d6713104e0004e922e8aac9b1cded6ccd67ce2f65c4e0004e64df31cdb3138008dea2
]

private def ch_1_2 : List Nat := [
0x5fa88a243b019e0479241ecab2d16b0f66e1d08613b2e09c2b82899906835480aabea80840b9dc3d,
0x465767a473002759c4c413800cb8270ae0a26641a0c1802aafaa02102e7702c0016e2be1e2a06d8f,
0xaaeafba20a06426a0c19001c126eb51cd9760b155254f3b074001f36ccdfcdda94711f0e8826c61a,
0xba2ab705c2ad47365d82c554953cec178006491763c8602e1e276f0721ce455271ecab5ae6e13874,
0x13800cb8270ac8a8289996e41ba029aaeb5704730021e276f0721ce455272ae5596de4179736ee02,
0xa243b019e00665e6f80845d8f1cc9d721151ed6b138080007902008001174218f218732745e7384e,
0x18316e882000c0000860e882017e126bf0303516c08001fb8af55e1e2a031680dc358d43d20288,
0x7cdb306c3d5a976951a930d1c4652e8503a7a5bdae83a001af6c51f0f400cdf7006c002017e06c19,
0x525ed268835903a0025e22a5596e1e790220e99760b15524ec13a307a5e35c822001a96bd6a13800,
0x94a480beab02d9223c060002202c2087a770e9b306c4e0f51c5a976208474640b001f365d828c315,
0x370d6188d40c7ee2bd57878a819a2289019e01fe0c63dd3770865703bbc1c849d15769b02aeb5,
0xb71b8020000219918c068580b60e882017e126bf24192018007ef55e1e2a066897820c226da7400b,
0x15cb82de02c00648f022ebf96d2348033858c03b432862e14786b572e0b79d317e154481478a49,
0xc70201a6a3051f3bd591590080003d139754d0cd76a920500085aa420469856411500e8c9753480c,
0x6c8084686c888c04c530b866fb69beb725d0f00b1aedf1c127adadebccbf3d571030371b43586241,
0x2d9019ec7aa1e9eb2e09e01828087ee2bd57878a88d01800655831762aa21995f97f31df44929c,
0x2f98c60f058d2881684902c007b0082f98c60f058ca3446a034c6f910008001fb8af55e1e2a23408,
0xe1d178a9bb64807979be01c007f80601800b36ce0200b7ec0c45cdb6488f0200063d7e4e87103000,
0x8aa7bd584985836db192be08f1a1684fb6dbc29c8306a8655377deb536867c4cc0c406001fb8af55,
0x500065c6a534637b5b3bfc14000e1b52cab55deb2c080182e0b04180a0a8797e5fcc77a80765583,
0xdb6c858496488f1a0147836da1968330785ac080013fa70b15a13e0521954ddf7ad4da19f133031,
0xd4ae9ed200b1fe81b2d99019001cabe1fd445b60500025c06656068a80831c2e0b20287a7b7a835,
0xcc193714248925d05822001e01811e088c933a860bc005af2a1ea8648c7c088007fa06cbc9206c00,
0x4fde033a86090001b83f9da86714248925d05824001c74472d0bd3f4906e0fc22c5ccccd276a1686,
0x85837860198a01b0ba0a089fd6d911cb4245ac7a32123a143f34a8602c00c5c63cc193478c9a1424,
0x5f97f0222902dec7aa1e4906c1770022cf0bf82c8a120170ed478080000b126d9bfabf435cd8b014,
0x7c1f57e2e7040e1b52cab55deb2c087ee2bd562de1e2a8a406036060b8410b2025f8070180060e88,
0x1c0063d7e1058102c1579a05068150005066d8618ee48631702c00b55deb5c07030080000100803,
0xb5ed556958945e6490150002e0b20282a1e01dbb01c00c304402000b2acb0215a561e40551701d81,
0x8a40d04408b2acb01dfe0551763c120300b7795a01c00b5ed556958791e6048120018164a5e6f88c,
0x6b2a402c00cd3178612448425260f2482c433c0800001008037c1f57e2e7040067ee2bd562de1e2a,
0x3f80b7fa067cef0030a1579b174d768884702c0036ada030000b82c80a1e11df15d9b10f6184ec25,
0xa0c0d002167d82903a4103400b34502f99b633058ca3418d1a0d61680d31be40856a10b55deb627e,
0x380088a39db2338ca7bc7106190273020182a8734ef77885531c919d266291c2982af05c0d0ac05,
0x604676291e1480e04a200358f5faaea51c22466603400711be42c120025d64e669ac9178a01a3827,
0xab10baf2842e04c865976014603ab6464b05996e114130018529966038007fa0679924945b2cd0cc,
0x3800d1e1965d804643ebfd665e9b4054003750547884a39b2c5daa861b949025b9013196403c898,
0x42cb8cedb2c5e18096e4262aca10269298a0540e865dd131df41de738d507c5a70640065d8003946,
0x429b5540b75c41a002197741a088e838d0a06800a7d66731c942a4f79c22001a77c4b712d0706800,
0x628d02e1213268706822865dd45919c9def0640065d80595164657a2c0220001a65d806169f599cc,
0x233db22033d8f5faaea081306419001b2340840680079b6d815e20646586058c5c618d0632110e,
0x9800096e4ab00e0380004cf7213176aab804c00a1278222bc1182286317212763dc240002526022,
0x776190540063d7eaba82704b80904c8641309a181580e9d81504c0016317324639d98a11a87ab488,
0x8642477def7ae849e1f1c5022860886b45891ea670dcc189740900085107755b55196e7302400180,
0x33d3c480f20380009b178602203a316398556d691f40e000632118a6363461569598777329809800,
0x86022a30133c93c534cf7b904b241500120b10cf04c00604197113042e6804c154c4c7091975180e,
0x464260014d4ef3309000469313c8154f197865ee7a53b3ccca4720f7601500058c5e7e18d8a06400,
0x5f8c7db01986022a301370415648ed9593c144cf212b66aaa6090268659762d66b2477038007b9ef,
0x82a1e9ec350da160a81a4912179b6d8140e2c7088cdc4728149a181a20198617e08ac40340003a88,
0x8d40e05000c5cc918e7762811002162b6f872a4a62a773261804c220380025d950462a0342e0b202,
0x38007b1ea4927a3301500158945e2491210380e0018106e889457e49121afde6815e2046180dc22,
0x64006340f1980f000047e5ad875cc70dba57411002885fb6c0555894414487357f6060461803837,
0xdb11a737352d8b11ba2897c1964c2400121478d006c00324cea1c8803eadaa8462b676994f705866,
0xbdc36e96c0440089a9f69c2f000e335507429ef7ad74c51c30a800737352da5f9a1931b81909800,
0xf6f656d228748e01000465f72fd465c48e6ea9f0a80004597601855182f58dc304400045dd0a946,
0xdc358a2aa08cad09a33880cf1d46e2d43f43b139da8a188dd3dc1919811ad82a601dd011f9d29a5,
0x64cb11ba2806404002338830833c758a06e2d50e8eeb29d862374f70641119ab60a9807763604400,
0x70169ac0f001e6339fe81687a302e80a0a7888803e34ab4460917e01216088ad045cdcd4b697e68,
0x33e28a30231cab01db13188110b81e998040020a1981c05a6b04400cd4b681a5f0b81a82a2864c66,
0xb672a6804c3f5fa8404c000d31681b3503c00c5cc913c6362804490d014e407880f8cf6cc5878,
0x38000398106c047aa1e1b004001587900d012180de160880fa30cc491e67f813db2205f83fa1004,
0xae4ce1191203800491b2cd26b64c0f00233880c57fa06301e6cb9246cb34df45597d93998e2246f7,
0x56014010001b1ea561e40340e737352d9fd81a6997de20b82c82a280701603de69a0c50fe780e218,
0x8ca3446830b2acb60ecdb3a03be53110063023178603703800c32cab5ecb60ed50127bc700e60415,
0x495ba30d7105000a72b63d71104c001419b633058c8638e41bc5daa861fc03c00010502f99b63305,
0x15f121091006c0058d6c10dba41e26785abb1c1a00311c499458d8bcde34064003a0e34281500311,
0x962525c0680097c19601ddc49f98f6f656c9f06c19000150652506d6306b378d25c024190018e,
0x7b1da16064002729424666cba7ba0b6c08f161e0cf0a28ca1e3bac3131d41843a3e0b6ac06418,
0x1fa182d6227fa06c5de618d2462867944cc14d1e13e407881a97d930441806666cb8139ef7dc5811,
0x1641800013601dd0e5f37e6c10f7838755b6e89a1664504c007dd164671004c0003a2a8b1cd8ce20,
0x4c180541963857c517b05107759bd9b009001635b1793641900180774397cdf96b61d6e8e857571,
0x972338e9bc1c87833e285f99f49eb0a8a5908e88a09b9c4ef067417642180a6668b0751bc1a43a5f,
0x2e677a38c949d0f6f209788040001116a318d1ae18d8a634b9a2e1e9ec66a382e7fa0679809c3b35,
0x4565d6b0f0086b302400569587900d8a409606889457eafdcd8b00416a318d2b16b81f860636298d,
0x734098188bbe1c78585a8d237444378604a6b0ed3211549eb97a20a134090002e0b20a8a1e807016,
0x122a704400605a064a7a7d25b0ce160ca18094228c6a461dac4900d002291b181682889e9f45fabf,
0x5583ca90350ae329044a1211ea9c9b04c00a227a5f91a88812974a9085aca90370d42b8623290420,
0x3011a5f98fab9c1050f412a32adc350500047ab66aab5af00a016a407683254140002b0168301400,
0x14000d42b016329040a122bc01400a7014050008822205400049c44c0a942dac8dc13792629a660,
0x974a942c0516a372e5ac62915849d701000490116b23704de498a603011a5f98fab9c105005858e7,
0xb9c1001807c32cab5ecb60ed5011ec7aa1e1740925d958a82c7fa06cb8278060a0346c0541271130,
0x1807010be633058ca3446830b2987b2d83b36ce80ef94c44025d958a80b014000040200df07d5f8,
0x11c098a96de053b6b0080000e08a185d83d0240077b455696d8a808020000040200df07d5f8b9c10,
0xc16328d11a0c2ca61ecb60c50b36ce66e03be53110063016290d4b1859fe819f3cd5b488a3c0227e,
0x1400734b57fa0688a3903df311cb35daa46c5ac4ec0900001008037c1f57e2e70400601c042f98c,
0x8a0233f8ac0262c0395ab54d7b600c579c5b7485b71242d9ac88aa411c37861769203d0b9fe819f3,
0x7c1f57e2e70400601c042f98cc16328d11a0c2ca61ecb60c50b36ce66e03be531100630162921c08,
0x46830b2987b2d83142cdb399b80ef94c44018c088a0230167e779dd56a3dc5e180dc010000100803,
0x40200df07d5f8b9c1001807010be633058ca34
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1257 69 0x10000000000001a000000001b5ffc00000000001ff80000002000000080080002000000000010010000188001018801010000000090010010910101102e050025cac0000000008000000000240000000001100000000100510400001110100010010014000100010100000105c020701fc9e440040040040000000000000000008084000040040008000088084440000800800c4000840000400384400870208000000000000000200000000000000041000500050500004004000005000100010005400410240000000200000440468e4c000410408809240000920119890000000004040446140000001401145000000000014001400002ab5aac120046008c05580410000012aaaaaaa80125964164bbbbbbbb380000000412aaaaaa828144164145bbbbbbb9b888880816116592596590410040aaccd980101011008000824b2cb2cb2cb2c82c9049457777777777000000000000000000104001000000800000000000000000000000000000001040800000000000800001000000800000000164964925965925900524120965813b33b9101b18190311b33b322bba012a822a221818110018092ab2a800000a8000003933b23131332101301230202182a0a821b321002182a0802990808001b280807fff7bf9fffa07e110680f
      ((0, Nat.shiftLeft 1 127) :: (Nat.shiftLeft 1 133, 0) :: (Nat.shiftLeft 1 126, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x97a047edd4b6752003514f350912049043ed44006e88e963510013c979ddd40004c95080e412474f,
0x1ae696bad5000d47526ea580f24181124805f88d8333164f4b5ae6dea31ed79695a8aeb530013c,
0x81358001a7cdb38ce75551f545d756492049043c961b95f8eccef57002017c62fd58006b5a4aeb55,
0xd5ce43712739c9ab0b5700330cd0c6d5d7ececed5a59f1b085657570033f609756e658d583c90524,
0x207d4f58cd5a7cdb55ce33951daed5175d5924812410f03e96244b9ae06e5d499f24979d34c8e3,
0x5fb3b7d6383b56967da91b19523c899091f86759002410f258b99b9c917ececed5a59f1b08565758,
0x1b1952308997d3a85e059435c0002a6e6da96b0075b5b001a968d45d68000f03e31e58913346e724,
0x3882057d231884008955985e200000388221878030033bcf33c003245f8269133b3b56967dd0,
0x5a54e3fb5900358d675b9625cd71fdd77340e0260b2e2d60002123313ee3885d0749455a5313fb5d,
0x740038835cc925a772440f8269735bd60006e5fd9735c0022088633814358c2238c63b86e2000145,
0x8d881116ca2483f913340ee4131f5d0035ad62064775d8023620445b28920ff34d6000d60e34cb59,
0xd7f6000e0e8ea057d231d8400741d24b9314190454b60000c52a230d7c000f8c7cd35e0020647600,
0x1d04ad3485dde8a29b83b62002caad059b2800d7b5b9625cd87340e0260b2e2d84002123313ee3,
0xcdb55ce3394b1476bb54ae9755e7586ef5dd875c5fb3b3b3580011dd84e635eca4336200e3783b61,
0x2364fd14e67c9fac56dc0e2442676151d1d6b87b7c2c2a481512a9fb6828d8c006b4dbb0b61001a7,
0x5d9a7cd90caeb38d88038de0ed8c00d8f35d63580033f61182d05755e4e36e75c963434d5320f07e,
0x7f25fb2a310f63086f64000e3398d74cb150e2447725a7ddfaa9adc1a499ad2c20e69f05015a49f0,
0x1a7d5179d91e4969f7a986ad82e3d94b127edad80009b73475c2cb6b650000383a378e90643205,
0x7709996adc1bb66001a7d57630012c51d1d6b9b7d820031236d8000d8f65cdb60ce3600033f61365,
0x8c698ce390e69fa8c140542e0b6927c17669ebaaf62172f6700363d94e3235354cb153983891361,
0xa9369001455a6173c0fe8fe4292202da00038c8d39932c57590e2447725ad706e476dc7dc99a9ac2,
0xdac0069f36aeb38d6b6a00367d95a7cdabad53385e75d1fa4f1ecd0da1d000e20d717e7d6330d423,
0xda400cff655e4e3234e61fa4f4cb151ec389129f7725ad706e476dc7dc99a9ac21a41405576a49f0,
0xa17586ea589703c907664b1476b9b7daf3569f36d5338ce579d77696ef60d717ecececd5c00dab69,
0x22b90e04da4000f8919122b90ddd81e26d74008a60791a4c812410fb58001c06af579e27ca34e4,
0x4b0c48c23b741d574931dac0088e318ee1b8ec0081a03c436900357d635d90769391e08b65e81f57,
0x75a61db3356ef6bdac00d05745e34320e33d1977db153164e1b0b6c000c429e30db000cdb633ab38,
0xd436d000e47822d9925e8925b7f8e9972446ac736e75b4a930b6b48235ae371fb27eb3b79a5da67b,
0x5d3465deaa148a405291290006bb6ddbc0091038a131980f6e001dd384dc96ec27ec9ab8edc289ba,
0x1c658971add8f3fb71fed05782691ed0c7d93ec27e0cf1e8a46daa6a7c6a050155de927c47a00348,
0xdbe5b9a5fb7f9d6b711eb689a7e2c20e428a9a9f1a81405577a49f129000db9dd3865b7ef6f4a947,
0x6ae7c4cd365431638c7ad6e5c33c2c9136f51dadd8f3f2936b00301b69fb75adc9a5d433c00774e1,
0x3932d4cd36dbd476b763cfca4290000f03e96244dc22496e646eb71001d1781dd4cf7000241dae49,
0x292440b3737f8cf391e0978a40032d4cccf33c0096f0178373001d49a5d674d32dc800dc25b7fb50,
0x75531db00000e3b7fe058ea3b001d074948dd400d6e5c290a4002789f0e4dd00089249780cf001ab,
0x37dfb1cce97fa44972b3b6b6d6e5a527d53d2369b8cc48c2369edd69876ccd736d8f38daa3b741d2,
0x741d27553129000dc64133dc06af6bdd0a4db1334d950c58e31e87a000e4782644a93096e5e235ae,
0xa9b9b6b01759badb1d4b8c9e987347fb6d0025e991fe312308da618ec9e292e3db0006fb6adac00,
0xa925e748394b931b0907389030592b6623da5a17356337d24bdb4005a54f40dde4213792e17dd800,
0x69f36d8f384b1476bb54ae97934459daf6d9625c312308d8b88ed1d74376794f096dfb6dc6a7fadc,
0xb69242c1f8ab6a6790238e7680ba4f343770012e4c50341169dd8004cd365431638f6ecc365cd438,
0x752dcddc0096db7ddc2a6e5bab69d6db36c00258970c48c2367f8b88ee5e475d0dd9d2b8edc279fb,
0x2e23b475d0794b05a5e43ab7765b784b92874a17b72767e6760010640d34de0006dcb1ab5f8491fb,
0x6ae769d8009ed3280f6c000e3d973569f36d8f384b1476bb54aeb6b5e76c75eda0aa58970c48c236,
0x9625c312308d82c2e24c474b1818b05ff247da3320c1c66ad41445bdaee38edd4749d07954920c00,
0x4b083a2e29819ab4754780236d50455e6ca0ec3f9108300083925abdb48300276891d175d47b682a,
0x9076c38c8370224925d175d05b692a0aa58970ff0b12c930c48d9092e11d20c00d973569f36d8f38,
0x931d1799749ed32db21291d74000c6985fe5fcee7db458cd74d0f405e45b35ae34d9d4415305d000,
0x9b5feddc004c1ba5ff6d8011dd8f3f60b770022f8d9f10d633491f6db4008924775276001c089229,
0xd633daebadeb59885d0ddc003a90ede4038c60e7d23ade800741e5527790033f60982003777525b,
0xb8c997514aa2c009ed32db206b81d3986766ad50dde786ea5b75182cd5a7cdb63ce11d51e008d9ae,
0xde8004c1ba5ff6d7da330d45b8c2e38edd2de77a0028b8a6789f2008d9ba0d4458ce5b5fdd713ebc,
0x8ef7a001fe7ee61b75d6de8006bb54dad79dea5b991badac00de9d4b8c5b8cdf65d5fe7ee61b75d6,
0x1beda9a96b145da80074b79dec00752e3de97f7da330d45b8c2365e740d0f45ceced3b1696a5d0,
0x51e8bdae24de93052a472fe308da3b741e5de56976d007924e4ad52986177faba5fc477d8a6a94a6,
0xd8df58cd4708db7a9b7d000e375b65cc2dad8c3851f346dcb0a997e08e3313b7c001ab74624a2c00,
0x35b6e83c9937e00130529ba9625c0f1fe20d24caa697e1d3b8edcdf27b7e97ec002c911dcd9734,
0x4c82c38f65cd335cdb632c338ce52cda97ecececdd4038ec358cdf429e358e9efdc8008c2368ee3b,
0xcd1a7cdb63ce147daf6b0022496dc0df5fbdc8830f258991badc8009a77e9625cb703c7fb7274eda,
0x5f9dc7d633d9423d8ea651db7dfc0038f342c25a74f7cb8f7d000830f03e9602a6e77738cc6d9735,
0xb2447e37d4d67bdff34399dc9686eb7099d8547475ae6dec20e69f05015a49f17c192df400d725a,
0xa29f05015a4b7f0037d7edd4b702a6e6dd969d775950df4004c133529ba9625c75c3c905feb6924,
0x39b616100051d1d6b9f7a9828acec2694e061335cdb38def6a8ed8400124cd1f139b6151daeb0839,
0x2c3347da330d45b8eee3def7f001359ed325435c7e9d7b72da750990b244dfdf68cc3508d84d8f65,
0x610e3d9730cd5a7cdb630e33851f6ad5179dfdd4b8f80cd09e2c2da610007d85b8cf800013375eda,
0x27b300e24cdad977f9fb972dd0ab7d001b99625c0f0b0b6b6b001c0daf2adf57f65db99625c0f241,
0x9702ade8009ed32541d7e05fb7e997e0800b72dd0ab810037d9ed50d71d765dfbb72dd0ab7d000e3,
0xcd736d8c38ce3399336ade9b9971fe5fdf6e02335e435d023bd0dd0797455a73b3b37a00197de9fe,
0x20c3c0fa58912e09302a6e76c38cc6d973569f36d8c43ce3394b11dda8a6de800cab7de08e3d9730,
0x3b37d00e3b0d6338e5f48963a8f21ce0800741e55a77d00083318430f258474a60a8a6001d4b8f7a,
0x38f65cd5a7cdb63ce3394b36ae08a66e6589703c7fada5fc2cdff455e743d037f000a65f8a60033b,
0x6e5fa9625cb71fe5fdf6db6338e0370d5f1e0f35cdb63ce37bdaa3be0c00cff655e4e635a9ce0c00,
0x25a20c3e5d1740037a4cd4a91a47929d7dfd359ef6ce0d7e969dcd9735cdb63ce339dab82de800,
0xb682c931fe5fdf63ba33d1435d0f41d0179e02e37537f3b800cff41d0400cd736d8f38dab7b8ef7f,
0xda974611d4b8c5b13e336100052b7b7eb816100000f6488174003726137a799746e6589703c925d7,
0xa44d0610002c57f61341d974338ce6d15327c9f08d69212ca5b0aa00a1840033569f36d52bace179,
0x75eda6133438ce64c9fa772dc75099b08390a2a6a7c231a415052b0a49f064b455db43dff400c579,
0x6b9f76125b9a5b7d836538ddc4c9840033569f36d52bace179da974d81d0d9f68cd0562c6dad8000,
0x8cc3508a3bda1d0d5000b6b0075b67000e377132d80006e75c9625c0f24120f66ca92c51d1d0e244,
0x1ba9625c0f24120f6696b2a5f9470e2446bb60d973569f36d52bace3395e76acececd9cb1cd1f5,
0x3ba299e2859f1c0a3584d525b65d82cd483819a7cdb630f03e96244ce3394b377dab8238ca6cd07a,
0x2c42c5d6fb16c4f8cca6000830aa589708d0b33420c00b6aec0f8e3cd083001b09c2746ab571ea8b,
0x9ae26100099f2409a44bef606100020ca60a9bab6aec5d43e38efb16c4f8ccee002589703c236da,
0x610000f8389060348e008d83fb284554c8196dba9702c09ae2d500027eee611ba2c6580f08dbec38,
0x6e9fb972e409a8d000e3db150905d70fa449b760a34008a678a167ca36063b9d76126dd5244cd360,
0xda7570025b891fe971ba4c2647ec3c90769d500020e8d9cb30cd03e0e24180d4a8131675e2697a5b,
0xd5c000ab570f03ebef805d5fed9930529ba80e47d98007edd4da6e0d9800906da80dd752b017edfe,
0x3745e5846100038c8d961500a9d7bb3680027b9c8e3d98009cb54d9a589703c7fb575d42ce02fb,
0xfa44269ae372c2dc800da357a3770782444cc3e90604dbb16d5c0081f575e771dc1e09076ec5b57,
0x82dfc5bb83000ea83a238de18dfc006eda05a58570b7a0016952211ddc0096d758108ed5a41b811e,
0xddc4088e31862198dcf2001bb681bf5a783001e1dd77a0037ae0dcb785696158b3c8f200003dfd85,
0x9b4e4541364cce339f72d4dfb1c65cdc716906dc80f6e26923dbeb48022f51da4b0cf2deb8300f7f,
0x8cd845e4d6e013675edabd82c38efbd5c00dcf709102c610005ee06613573ca07d50f20028d89a5e,
0xe0c00de8e3ddde04ce0475184b71fbdfc00542f675f7a00330cd0260b038b8b77002077fa5b5d5f6,
0x386aa45777cf870023a8de0586223e180080a1088d238620e8df850012e4c503e10006eda96fd69,
0xce3393c18e1b877de0ee22ba6b80e51e916d9f3a99771ab89001a4883880011d511a46d9f8aeaa6,
0xe3be1a0e0d4310ce3393f87063870018b620932316e4e937845013763e844002938300e3b0d431,
0x6818b620892312ee24000b038b6ac7e27876ed8b620932316e4e937405a3376c34d040e1c00845e1,
0xe1400e2b8b72dd25a52e3dd074629be2c0000f867fd9d8c4ede2c0062d88224852312ee28006ef83,
0x691b67e0d8b0ea608c6a8e57717df37c62fa8692056c7e278b78403e1a0ae15ff5eb8488c988723c,
0xe1e9105c18056a5dfc007cdf264b87000e4239504d933caa5b38ce77eedc26ab4e1e44bef6f51d1e,
0xde8389126dd838500357dfe2697a6de1579ddce3d82444d53254315bd838399fa15b1ab1edc81052,
0x5391477904a62fa4de1de240072dd82eac392da485d59e2c0000e3be2081ae92d6bb890037738f15,
0xaeb8d00389e0d88e3169539147253768cfe51ec836f89001a02eac3691a35678c0038929188e2d69,
0x8e64fe25bb4338d2938e45dd876d2e45c009020a8417a81698915228738e0023bd90814752d691ae,
0x45c000b03809ae2e340013c9f5d6da2c789000e34d532c56f6de8e67e8389109fb2adcd82692107e,
0x6b91e7c5755dc6a2cc002cd757d84fdd285bef8d2cc00dff749e2859f2295e78545f8dbec5be2633,
0x9d3663c9b9d72589703c9051723603529237de008be360d4c48cd2c54da46dabaa98b3ddf74810cf,
0x911b9a37506c646899dd3c8009076c80ce352a043c8cf6c65ed41d4be0f20028ddde5c6e4f200270,
0x272a3644cd117dfc000fa41e365c80db952b29da5fba3400d41b191a2677517003663c83c0fa58,
0x4cf7f002789f1b18a4047828d000f29d6b7dfe8d911175e71c150f20003ea378d9727b6e5df9868d,
0x9d4e3db800dfe5b891fe971b16e52a4c264985ae3706facf10691dc4b11d9c8c48da00e1400775e0,
0xc1dfee0175e40000ccb88db8f0003e9076c77ce39d78d972616e785003859103e3a64154316db838,
0x2b7044544c390904904d67b4c8e0ad0458da00475a436ec1e4400db08a77d23e3e58991b975261,
0xe50007fa5c6e754e479300130529b180e47e48007edd4da6d9e4400e1644e4766236586e768d5368,
0x36e5e7689cb92e51fee4e5caddb915391bba6416e390ce360bb680017596f80752fbc1c3e90603,
0x4c052c1c6e382ddb669c6bac20a039a9368003570f3570003e0e26f9d757e4800912fbdfc5b5e76e,
0x971fe5d65b7da338e03508e367c7929136edfd79e00d64b53654dd735279d5e75adc360442e15293,
0xb8007e1f75139700226979b1e58009d6b7e483ee37950024445d79c7054e480081f685ef2a6e658,
0x8420ee123a101f48c799001cbe11eb53d4c40f99002368ec2dad5cbe11eb53d4c40f98000330ba36,
0x17aa104f99b02c36912c4339ad8b9b82a108397a48a0504c008fa4077b9b00003e1a0ee6800e6403,
0xe308c2212804c008477d00f62816028f24548a1c84400676313b7620003d06630064006ef980fec7,
0xe342c9be04c6773cab8733db14a9b7e5ea608c6a8ce395dc18a49f151013066c717a9f847836218b,
0xd98e8adf92220006e75c97366e5488003683c97b6e65897395d983c90796de8e3ddf7f782444d933,
0x73762a6a4886e1e64f68000b42ea9dd88006eda3d6945615b284400690deb04f2000885ee069ee72,
0xace118ef683ab7372ebe7369a9210642a174dc6000384de1eb5337300368521697af68001d872ebe,
0x144cd181b91ca58b682e0429318000ba9fb5d7247d9f38ccd64d8d4a4693180a50baa8c4c270d82f,
0x326308da531822496db17f9fb6de5c992a76e78f0ba397e2eaac8d614936a4cd418000dfdd45e454,
0xdfc2f34979b5054359304d8cd3529304c0081a7b9ca7dd9a752424177ce8912b72294a3c92c51cd2,
0x6add1a2c0481c60000b3a3413222071817bca9b9d72589727b9cb661d5fe912b73ca5b0ba394b147,
0x6e57bba3916d243b50007da338e0d67c527844002ce078925b6d1fe972e86e5060022d011b12cc00,
0x691b6b3aa36b839acf68002e86d175c92ee09afb234e3963270ab680005b13e33c9000845757fa5c,
0x75531e64006ef9a4339b72d2b82b7885f09e600081b686e6589703c9078d9120348e007de363112c,
0xb9b4b91fac0d237c22f8d6920b40b05abdb1ab46bace6912ce638ae662168dbf6bd55da00072dd2,
0x9d2799f506769d75e6d48a5b1a1f685eef06e75c960bc0e2440f241cb4e3bec5bc92338e5756480a,
0x515f77c1c768ea3aa56eacdb528c15cfa9133a5f6bf1dcea1acf65f0025fb561a8159097c001826f,
0x86b3dcf9b5e6e988165f0025f00f867be318d20580a1c9165f001a053a5f97c00690dbaced50011d,
0xd639b551d7ddf035ea3aa65f6ef9a4339b72d34839dea6cbe0025f72d4e515d577b1dce9888621d,
0x5e64ccd03c905b138f604f1394d532cb5ae399fa2f879b1acab90111664f6d2bd49ccd5d4b68be36,
0x905da75f8d933346c4e34f32d8125f000bee58049d1ab2f8007466f9d2799f6f076888e55d70e244,
0x9243ee70009625ce543c2378dcd25f0017b6e658970be97cbe001ab74626e6000e5b957466f9e43c,
0x4d131400be00013da3989be749e488e59d7768be97db9ba39c6d329e54260ab34c9ce304c00d624c,
0xea9f28e91da0408c5f47be3ae740053945374ce66368001bb3a8be00e318420e7d1222f80072dcd,
0xba2bd380436d2fb5d40a2fb68e75cb7354e2f8006814568eb309c3ada29fa44a3da00088403acc27,
0x4e5d46b9c8c0ec64b11d80e12904111664f8022f8dad9b7c3e9112733435114808ce397e8ccb2acf,
0x72a4cd7676e78009e13c84b9d0028d45e12931306c768003989be749e67d2239675ddae71796c53c,
0x919d4e7c3e90603be37fe71d7b682c0aa5ce80009124cdff9f0027b4cb6c9043e913689c03cb839d,
0xdcea8000038c60e7d23ae8800e8621681a3517a1001cb5154868e177addb2b24b8a196817a100226,
0x7c0358cd79b81b90a83b0c6eaad1fb165754d9f375deeb6ab00f843342c5a44a5aa3a16eceae89cb,
0xc06da75eb000270d98e381ba072a789793c4e79d835d46b9c848ef8ae92c8022f8db7f3104520258,
0xa7cd029691e900072d45521eb76d4c62d9814daf93e1d92e28815f965ba3001bb3aba2dcdcbe8400,
0x3104520233961b90aaea7ed757ceb010ec5e87a3e9221681a351480002bbacc590464f09c3a4d8cd,
0x31258c4db90e275ba82a7eeb0e84009139fdfdca5e53c4e71c751ae7236638d2c47768836008d835,
0x22396a34800fb859067280e0d48e0083e3647924752f8dffa1e839ce565c7b9b998480001ca7212c,
0x94205e80005154c71f9e001af62d88232a80003e0b38d90675b6b6675e7c8120cac0be000bee7aa8,
0xf880c43d0ce4facc280e6a3a7c15a4a9134136166b4e19ff7be31e8000aa39e681a9b0d8868d59,
0x8a2057f196e8c0072dd062d8876dde7608c4ea4247eb5814ba03239c582e8724f3423fe8400e823b,
0x4eb1e47e198d6388140b86ed2e8000e8545521eb76fa385eb30a2a608c698e5980ba4f874690024b,
0xe846900f881a400d69a362d885648c816d1e8400e8069aa39e6a5b272f3a62d88cfac376ddecf5a3,
0x3a185e4b91489e8800471373dba10020e80a0548ba00023b00c358ce0ee8a378e8c8e2000e82ba,
0x8a2178aa3d20a1e8e51987069000897791f8fa198d61b8a8008a22a77a280017a448aa923a185d12,
0x6b9c8d983c906097cd2cd739d8111d4cb03c1eb07dc721a5bbe2373741cbceac344ba0e88aacfb3d,
0x4a2a0039bb290c448001a530919ca1a40089a5e72882001d42fa44e7f7f729c35e6784e70ac7175,
0x874b78da980d79d00188795d59216786373003644490c83a0ae81255e9d5d90003803d8c2fb02e33,
0x9a231ac61d7d23cac40080a05915598f21de9400dcf8b5179d8a39b863a400202815314ba45489de,
0x622686bdbf86164e9a559461d954007f17d659f48ccb68d835e9800d93a48ec035d0358ceb30e7a5,
0x68dc7acfa780a0548a6c7fe2f8da1d7c1ef0d63964d1595400e9e189ea8a377a700134b5cdde9c00,
0xea1886bdbf593a659000e3202815454c52271dde7fe2f8db337c1ef0d63987593457a800255e3145,
0x475ec849020464f49e2ab2ab16ee55593a86238c515a371fa7acc69001d56fd678627aa29d8ea000,
0x5edb99625c20869e626f9d2799f6f00e1da91088e55d7931790f241729c34f139751ae72303b192c,
0x9d2799f506bc038769d7d7179b522b729c3b3a875d5ae721c7c92c6acd2cbec5939acae9c8000080,
0x4b1af0d630dff3a5e611359d79e5522227a9c5de220008621b87abbcec1164eb735757220001826f,
0xc1f6e8486e9eedd1ca2a002709d366d7357dd22959000729c39e12a5d6076b9c8e79c77da3396eba,
0x8ce555e6118a9098567b59000dfccf9103e95400e021175cd49e7579d6b70b854a4f0a4c05209a44,
0xb8dd79e62a74215b5b03001a3b0da020164729c3222449e13081cbe96c8800164a36077fa245d5f6,
0xe3179516d46922b729c8b3ba700164729c39e12a4c17581dae721f68ce5b514be75244dfd79e0211,
0xb29b93983fba2fb6d3245d7a9001a4722ceea0005edb99625c223031826f9d2799f506bc1d7d71da,
0xb0d3768fab001af6e185ea8001826f9d2799f50675e0676979b522b72a87ea12c476008d8c411658,
0x3a244add36c582e8e7ab358b75e53d371a3acd3d00258c4db9eadb8eaa74616bad6b5a0039e72cba,
0x474c48d8b8eac008567b424c19275a001ca9e12a4c2076b9c84b35a312362e11d8567b9cb66424c1,
0xeafac3ffad0f270adc543fc0090649db105eb4004a930849323fcc1924ff0027b9cb663cbac0012c,
0x270adc54eb8000abae4ce11e4d75e4c0075d05bb3ae0028d8ae299e2703935a00207892555e75a,
0xebd30c4dd4ec27b9cb669d490906b70e244927904253d0020684b07bab807ed75ec000ebb66e4faf,
0x96313955d46e579ec27b9cb669d490906b70e24492790427a7003a7ea53dd6a073fe58891b995579,
0x47b15179e68dafb06bb5e8456d5b89625c0ba39e3423912a40e7b1001cb742c3b59a3ec4003fe24,
0x4c207e9dae7212cec606477ab962008da646e4358cdd4ec1f65dfb10027b9ca7dd9a709d490906b7,
0x729c3a1d756583cc90aac06fbb90727e93222000ea7b172b5a3fe5881db989255ebd79ec4009e12a,
0x201b24f4004f7b15ed886e65897088c0c609be749e67d41af00e1af75f5c795da2f1284dd79b522b,
0xd71da2f179b522b729c3a1fa85d43cc9301bec724c86eb913de314568c8020000621af6fe50659a3,
0x70e784c17581df68ce5b750be9137f5e780846e38aa154267b200001826f9d2799f506bc038911d7,
0x71ec3b06bb6839ea32185493d961b9ea9c7003ab0ba393a244358dc5e53d0017b6e65897080591ca,
0x9e12a4c2076b9c871e15477ab962008da646e4358cdd4ec1f65ddc70027b9cb669c1dfade56045a3,
0x35a3fe5881db9892555e7af4c3a72200022080ea5c7d68ff962076e62495579ebd30e9c80001ca,
0xdfde0911360f8389067540b19db0e33fc00ec27b9cb669d490906b70e244e408a426ea845fb5d4ff,
0x6b9c84b0ffeae159ee72d9a7042494912b74d8110ba394f4d6b09793848800258993136e5d43fd79,
0x3fc00592784c1c381d7596df68cdd42fa44dfd79e0211b8e2a855099ecbe003a9221ca9e12a4c207,
0xe99964ddb568dacb3ab30e69f28c1586a92641f03fc00816029b1227fe2f8d9f0864358e51587193,
0x8160253922755de7fe2f8dafa7c2190d6398719345480001886fdd56594e6c93d000ff622686bdbf,
0x203643fe3b5d03393eceac45120000e9373e2e4f5154e045d5b1b1d6ba17b38ff001bb200ff4f78c,
0x9f506bc038911d7d71da2f179b522ba1fa870c3c9052c47575c92fb38f6039932b286eb930d40927,
0x11e00100004c692217b6e65897080729641826f9d2799f50675dda8ad79b5013000be1826f9d279,
0x220001a6077fa24955755e611eb9d79e7570f36bbd8800022691b9f7ec3e0b241ac2041a4008ae29,
0xcb5fb38f010b0b0cd0be000042008889b989be79769d7e7080002077f8609be798917575dda84579,
0x9e9f05015a4506001fa9c9d91bb1a3fc002f9e0611337ecbe000be75ef6b6b6b38c2ccd0be00133,
0x809ff489640019d6220b7557da6a4886d64001f112a924f40005ac70e4270529f454000ec31b1c39,
0x8ed648a2175d12d1aaa609ec7399578621eb163f73564001ae6ded6a99d00a52bb02185d00059205,
0x6ede18ecbe0016468d745ad9d5aa02225ae6ded6a99a90a52bcbec086164001bf70b3acfb3c5d000,
0xd4d245d7562f8002fa5b9a5fb4cd24391f85e4ff58b5c9c8e31d5d991281159068c2364553d64964,
0x9a5d99cafbd706b0017596f2475ef638f6bbecff000be81dfed5e5bac35c2c281cb5d72f8002fa04,
0xff38dd9bd9d79b62ed713d0006b3fce3766f69a5d71ac009cb34d70ff000ff2c46b8cedae25d7,
0x862d1464f63d8009ca2e765c7000b1b6ae275c2d8d8c54b5b71eea3592728b9d95d000d71f747564,
0x8a5a96fca44ae6e8622a0018845205b448ca2a18b5d5739a29001bbe68a43dba08297a3d8008a217,
0xbd8e3daefb1ac0071f5c476fb38dd9bd8f68aa21291888a6178a20580a453d800566298a40068d59,
0x201ca6c6709d03c905ab2fa7cdd179a178d1ac7e93ebd4f4848ce39e26e35d175d7ecd4b5ae3d9d7,
0xa1c3c200ff4e4e36bb2db1879046bd200002f32d38e72d711dbef2416e396482e7c22faf42d20000,
0xe626f9d279b61dae55d70e03c9079c811c6cb4ff38cbe002780122d6ae6f9d27971ad8769d70e179,
0xbfad8a2c800017b6e5b39625cb906b200be81dfe5d70a96e8b9be79769d75e6111ac004f25e7ef0a,
0xe0869851dbee72e3c5b8e791c612180ccc57ebe738be001b96ce58971fe5d5f68cc358d8b8474bb,
0xe086bee7216e39e4643485b1332bd040be2f800b61b4926430fa44751fbe46dfbaa72228f6000bb,
0xb60bb0e086476fb2d78f8d89fadebd0d6338e42a7dae55ddfb331212f800769d75e6115d5fe3d8bb,
0xe3c2e1f63994eb2358cd4da933413d00206d511dadf8f3d800a2e6f9d2792fa2496db16d1fe97264,
0xadfae7678f0b87d8e52a4c2af350cda4d740022496dfe971ba9912a4c1b7a9df83da7223675addd9,
0x25249c591d6e8b58d92a2fdaeb4e2b001d7781795d2588a42a38eec8a8009d7ae21b138a40023675,
0x8fd757fa2b9722a001f6846335e4358db7f9103e25316474b58fc007fb917eedeb66ea2888a9103e,
0x68d595a95742e3f002218fe2b8a39b8622b001e5de59f76e3f0018b615db82d6b8ac008a9334d9d4,
0x1166c8ada356557860448fc65a9df80969c42d9f5addb1b6592f8005623f8fc006ef9a7866c0022b,
0x9ca06476008d8358cdf65d5777fb91972614c133eb8ae6e8681c64f75e7992a47bb03bda60373ac5,
0x5e5204591600215476008d8358cdf65d5777fa5c8ae243d9ba990f6003914c393eba2b000be4f62a,
0x7a480000f69ca2a8925b729fe4c26423675addd921b8f986522524445936c5902241203d8005d109,
0xe59da75d79e71b14e5aeb185904527af4cc8ca390bdf1b61756d08800207200be3d9c63ea2422261,
0x565573d928ea9b8b8d8528116001a92a9853d800885a355e1811259709b86c94c2f800e626f9d279,
0x7862300e31867860fc002f9165d1858aa178a20b7f16e2f800566d67f22a001e5741d553d74001a3,
0xfa49c59ae6dc382d66f9d62f8dab5234e3960352fc3f8ce39a05ba0aa52b4ec0b941aa9cbe6ecea,
0x5e4be23658c4dba0fc00ebb1c2f8004755a0fdd77817920eb78a78f0fc004cdd47eeeab660322a44,
0x9c3958fc00234e3963270aa2b0020625244dfd792f88d38e58a042a75f27458000fcbb25244e7f7f,
0x589d4ba9fbca6b00b03f00244cd37f9b00075de020d160003f45b298fc8d38e2b961d70aaec0fc00,
0xe6a8b5ea8a85e287e5fc9168b001e57414f53103a2c00e85fc8a2d28628a0003f9ca069b03e90603,
0x28c795d05314f77ab1ccfa3135b863ab2002178612bac4006158b1c1de76d3a4c4aaa30006ecea,
0xa3174a300068d593d92b4a0c86e185659bfac80010ec51168baca2168d5955cf6860444a2596e28b,
0x7e5fc914ac002b4b143b0a5cdb8010af41aa9827b3a172b2422b000e85fc2aacb4a070b3800aca21,
0xf641ac2bdb082a09c39c2aa306a8a002580ab0cc043ea2eec02a91a31bb3ab885d17a2b28a85e28,
0x815f465a947e6a30001a06ebda300068d596c9856384d638006e1b24a1b2001bb78788a2c000f38f,
0x8868ca9c27b083ba8d8562c701b5de4eb1e4b91f2ea19a50ac00174795d0c194f10ddeb16b18a333,
0x7f2188faa300136e7059345ae72ac62b275adf1ce3c38c4cac0028a963132b02a9870cc043ea2d8e,
0xb458562f1e1b6ce000986fd4cc8db8b4400886a3795d0ac7a3779db90ace0018562c701b5de4eb1e,
0x8a1fc7e645ab0000f38f3128a9064f02c31342aca44a5a28000aab00f843b1445b39a3ac95955e18,
0x9e706415ee9863f1a5aea2a580aaceac1bb3ab8810ec53d228ab2166584300217ac6183d1193d000,
0xe85050017a6597d3b4ac0027283e008be36479247c0358ce3975212be2eac1f7f7ed795d5f32b1d7,
0xbb03e911d74cd36c31d441596ab2d9ba88a4140085cf4e86c52a9cd4ad4f4c5016580088c0385dfc,
0x8655d509eb414006ecea2b105bba61765e19beb588c038c40c8ce177d3a12b0008fc8d38e580aab0
]

private def ch_2_1 : List Nat := [
0x1641a4e713a4aa76b8b58d9f109ec224ad38258e88574615058a31e7e4920021755e1887ac564dcd,
0x25cbba61765df79e6f9d6b55e40c8ce392342a32eb0bb03e911d702b9f771334db0c72b0e751f3,
0x21a2f8da6fad5f10d6b28ce3932e215d18563aac85e2a56609848aa416b139ab424800b66ea2298e,
0x40a037b2522a8005d4ac24a3f234e39602aac2ec0fa4475f9fdfd334db0c72979750594e7136b8b5,
0x5e4bec4c8d0fc0047443248aa75de05e4acade29e3c430008d38e58bb02a2b0004cd36751fbb66ea,
0x2480010e709d6b78fdd9e4a61250430008d2b25875dba1c79c10c000fc43818bb9c8949139fdfdca,
0x812410fa44dfd792f88d2b2e675cbb4d91d206362d43f0035210c430027281a0d9b03e9060480d62,
0x6ce58972e48fc692343c9067224a0381843831fb5883f0030aac1ca0b26c10c000fc9210d75d5924,
0x5d65bdb6049043e9133439136387721a4006e5b3962e42343c9067280e0658a047ee5b10c000fdb9,
0x7ccaa2f8a4885bf67d9c188620018562c742f800565605b8fc2a8002686ab09795dc5e17ea124800,
0x7c0358ce391a5ba6de589703ce3c3d9064faf6030c5627eeeab901aa98924d8e45e483cd0d006291,
0x10c62234ac961ba5d65b8ac4ad58e449179811f315ae0a44520fc009ca064766d56a008be36a2dae,
0xe365c6e4690033498b8d18800bbafbe34520008d766586e5ba99c43000802203fe5a5e20a269c274,
0x729ab9f3745e68571e06476008d8358cc431a5ba9625c0f38dbef34e24430017596f5e18b24bec52,
0xcac820008d38e586e42a2b1d79f1d171a6fc9c866d2d8200009c275a35b176a871a4002ce2d9c274,
0x85e4292ddb2480020a212218562eac762b120800795d567dd876d312200068faa565574a0f932218,
0x5a9594a0f920800886a3220be001bb3ab883d092ab17a248001641149ebd330aa001e575591137a1,
0xa2cbe8848862dd876dde4c482001a3ea96a565283e4be000922083ce3e41af60333121750be68faa,
0xc90aab1ab96b84556082972e4248be68d6a5655742c82002212218562eac762b12f8000aae520a61,
0x2789f1ca458be000829e27cdd1ba75d7929882001d1719b49be749e6d8769b175c382f2445e6fb,
0x49dae750be68e1788628ab0885eb1e808920016a5655742cbe000822f9d1719b49bed876838cd082,
0xaf4929f37475d79a14a6e34ff208007466f9d279b61dae364497dd75e6cabecbcc90aa33092b1921,
0xdd0be75d7929892001c62489200278dd1caa14ffe34be000826e5b370e58972e40f38f3103d905fa,
0xb19ae4e44fbec520f813002789f374729d75e4ee298006e5b39625cb903ce3cc40f6417eabd24a7c,
0xcd813686c36906b0fc0410c69202728191d802360d6338e4825d492299d19be749e5da6c5d75e4aa,
0x63587d203fd01ccd12c36911d8022f7c345d1c430034bd334d5c173600f30fc001eb42d0735d01a7,
0x10c006f44f01246836125f123d22008bdf0d1747148005bd720fc3f001bd78c04986077f97c13c00,
0x9127c4cc3ee164168604b0ccf691a55686b002721498d61c43d237f9103e9060348e008bdf0d1747,
0x2217896e66c98756b14c68f92202208006ecea3d24888e4d7b480001a3ea9594a0f61e8007837f,
0x565852609dac725298000b38d9be75b96daad40c8cc8d38e58c3a03209a36c959614f6276b1c9492,
0x4755a6979f91b58e703ee16417edcf686c52009297369985d977e6f9d6b5a040c8cc2a20ae568db2,
0x7ed32639f2b54dbad80d03a9105c0a022a505c00477ab961bac7366801f08bcbe00345d1caa001a4,
0x565852609dac7251ac00b0da1733859106be7e732fbac05dba9608db04f236d3205c00c713c20ce3,
0x33e0405c0029b58e724c731cf0fb85906c52009297369985d977e6f9d6b5a040c8cc2a20ae568db2,
0x9204420c00695ba4a8820000490e077764433c3e1ac00c84176911d569a5012467ec6b776440fa41,
0x808be001a3564926c9b8b89286a4ba625e282e5029800615a9276b1c9492002217899b741d5ac534,
0x2919b3200090649db1cf685d99be75b16b5032332b02a200a6884838d9e28019b741d5ac531a3e48,
0x4cf1fad40c8ccac0a9cfb14926ecea3d1e188cee000c8885a3564926e128941a982e0562492001e2,
0x575fb74b1f3fc006ecea7863b88c038c4358ce177d3a13cc00208be0fa44773104c9fb685d99be75,
0x9edd99beb5030ff002217899b7556d73ec53fddc9103ee14be7666f9d5b420e360aae22d48300310,
0x8bc920008368d052f83e911dcc41327edd99be7590f1f0a9cf24ac520c00695bc5a905002338e1f0,
0xeb24424b7f48e73771fe984170011d24a8981dfe972ee985df9ee81686c33fcf33b88320c00801f0,
0x808a6001a31e8a66c959b8d853d8a4ac6651e800685cce179f20c0061f482a81720da4b0da173385,
0x39a58072339570eb00bf8d8b51ea21788a662585630701d13a5660285e281c000741d5ac7144c628,
0x241810cf93385e342c9d4f538cd739a9cc39021d000e7c3ee178d0b2419be75ad6dab9604234e3,
0x78c4f148049864620ec36911d9487a0fb85e36419d6043997c926c07ec801d07005c009124c7747a,
0x69452001bd010435f20c7fa461e9fb0fb8d9d6e4d99b313c0081f5891b5d9060410c005ec4305dbd,
0x3103d8e558b00cb119945f0cc1da44485dd1d0001497c629feead5a6cda5b92467ec700020710d5a,
0x87a3d1d0003222168d05298002af49b90aa7e9f08d63857d1538e92bec0a20c00eacb824a36d1435,
0xf2411d18a2574a23a4477483c35fac7d5f38efb03233299bbe21e22918682aac85d5540d5e8f9db,
0x2f8006366c7803e90533810a6002739f1e020c006911d1c0049ce89695e056a7ca09cc76a6f9d6b5,
0x2e6360ccc5adf66e21e272d52525003b8000fb8d90675813664f14a493882e636789cb3155252500,
0x9137f3ba049043cadec1c70330ba390e8c28ec23a9150789cb0a38453eed76dd5630be0013c52924,
0xd4338ce4fadc3c90604e953c492238c4b98bdf48663a3fc006f1a05a4f5001e272d693cc006ecbe,
0xe34ee0011d4b3ab51d8a81c433fdbb3b8be812416dc3cadec10cc2e8e43a08ea42f8003ccf58ec03,
0x397a98238ce390ba4fadc3c38c8dd4641bd932d2a0402b494f1242a8b98d9f20c69103ad59131a,
0x9110200e1042ceb88e317d2198e90b00149584407d23142c00789cbe6549631db40800b1f1a36cff,
0xf83c912c13c8db4c8f2002418113c52933492037e9e02e62f8daeb0d4338ceb738c3dbdb153ff8d,
0xce33adce30f6f6c54ffe36444090b3d403458eb1020252440002238c5f48663a458006ed0b42c00,
0x8e42eadc3c236416366c80f7fe37191000010ca63b8f2906044f14a4cd2480dfa780b98be36bac35,
0x693acb0da11000005db99625c13c74b0da1730832fbac6d84081dfe5f017003211017c62b97a9823,
0x4e9d22f80029baa68d284dda966de285256298008ede266dd274131ac5de938a60002a38f0e1d000,
0x3b8006ec803a91a3263b788a4624800018e1d2709d5d9948c9299bb200ea4323b4829a7890840d89,
0x320ee8eda36c9856a6b14a25999660eaa7077dd981725a0ce2200000d4c90ee3994a8c766a7b1c27,
0xac5286e104c94ff0019b6a6b14a1b8c9665389d9cbcbe00241c588a73ec52f9fb4c31f2badab8880,
0x408002fa70eaa504a1376a61466cbe0003c0aae6c4c8ac39fb90dcfb14be3fda96160b6e2502f800,
0x766751d03cb983bb1ec00e827e1a9f05015a49167be058d225870be001a32f8be0018e7ee47c7c8a,
0x2f9bb3a90b788a4624800023b00e238c4353263385df446ba142c00320be8ec030d4c98ce39949dc,
0x3f080001bb3aa3b78b996250200082299bb3a90b78a4d626b1740be001a12eec3bc48220090a0502,
0x4b1479c2b777c90904c98c0110848a186b4529fb638beb0ec10e6a40a2da408c88efaa6816952128,
0x6e75c963660ceb740800818c91012c2f80081d7c629fe972066e672d2094910aadfc40203669ee7d,
0x78994a999b6796a185d014c504bac27482763ae46cc50000439579f6298d25155001a13ce3b2f97b,
0x8d8c5961b96e987140005f2f1209f89625c236709d6b7764110cc2e34c7d8c2328e65294e3b7c423,
0x5f1ba6de58972a40ba3908d020005020ac3684f51400068d052080040ac3695474a92d478bb14201,
0xba328e6537c40c64594440f14d199734ceaf850002c3685472fb669eeb7c72c1242410e48a52a04,
0xdfefc141bb3a9026950b51d2a4b51e789e1684bb948c98c2368057cbc5896ea587408d51ab7348d3,
0xa901d6ded9bb5028edbb3d450001e272ca453d8c779020012a4b51e2e4c58d8ce002069c84025244,
0x100759137f339a5b0da14b3669ee7d2cab7c72c177cb00ccd20ba368e65380524812410d03a30a93,
0x749d59088000082201e25ad9b7490200003458eb80a055848000083201551417b629b9d725897272,
0x8d8350ce338e6b7af4cc0f36638e416ce81812e41b920c7d5f32dcf652c5409bb3d080ab33ecf33a,
0x806362f8c92ee52561d931446b9ac00ed020017b629b9d725897272a24759120710da547b568062f,
0x695b44e51e6ea58971f8b908d9d6b77642e1f78f8e6af08ea6076930d022b89050020710da54e51e,
0x971f8b908d9c2b70b87de3e3908ea651a7b77c90abc1da4c22042da518002ed05518009187a1e800,
0x3a90b785e294991624c98c1103c5d04ad3485dd592e814214a001bb208820007a695b44e51e6ea58,
0x6e96ab6217291d08a2452b2819d605241da556e255400639fbc7ef322959002fdc51de2b73155400,
0x554009c275addda76411948c98c23629c618e2b429a79755319091f7621886640645ff57800695b4,
0xe427e1aa7a7c1b93c1405692459ef814448d22555e1d554007899b749555788d38cacb99d52295d,
0x624c98c0f1749d529c61442389011f7bd0b001558ec030d4c98ce39949dc766751d08db983bb1ec0,
0x1841129ab42980042d559ee7d2f8909063b229e2dd59b42c002ed55554003a90b7854a9e5e294991,
0x7541094c0d47e93a302ea9ee61948a6795d32890afa4973cbe0012cd9a7b9f4be9c2758c2b777dda,
0x645197bcca001e266d6a748be234e32b2e67548a574be002709d6b7ea9d904528949a99e4d2b62c6,
0xb60ca8c0ee3b800ac5286e265c9659764e280a83554009be74b61d9ea9b294a564de6529e3881618,
0x57dcfb14ee554ff6a4f9615376e0ee000ff4a2f5ea8ff0026f9d1d9eaa564de145540066d6b555a9,
0x68c82298bb2f8ee9c275adfaa764114a137948f93263066c616a6b4328500008d38c2ab988a1d1fb,
0x4cca6001284dda98158920000141ccb0da4202069ca89252444097c519fe971b9d20aad195942dbb,
0xc95b82b0006158c7786d574a6002562993720214200006e3aa9c1859948d6a6e6ac48ab147473dfb,
0x3e8bbdfef1201e22b2709d7aa4a1d07618c20000234e30a8acb988a1d1fb90dcfb14a66a5d5ac528,
0x9d6b7046b4ac5d07618c2f800939de76e422b0006ec8068c800010924249240006e65c13c4f001a1,
0x1e8617fa5c2427b684fa2eec3dfef12023b529e22b0be236e622874299fb74243ac5cfb141700270,
0x2376c476e08023626445ad04f0034405c506f5e3010435f04f5ef48818aa9c84094b462524432630,
0x8a1cd2be055f5f48cc2f08abe730835a5498487400003880740025ad82440fb5bc025c0b05000206,
0xf860d4338ce3993fa59a231871f48f074001e2741d23cd498488000074789d0291d2ac54eb6a45,
0xd71fa9625c476dc0f24135dd326715ad0744310ee239b7420e4d12ea6ce213c001d2c3730832023b,
0xdfc9ebf090002077f97c228009b3770b1e0b694f75480001bd830435f074000e339a7b4c84f141b9,
0x9ef8d76b849cdd222ae31e9bdcd36b278a60008322890201bd1d07aa138d24000d72849ef8d9136b,
0x9ce80695e02395acb57c2af78b912885f09ab0af0008a1495a5f1a51ea460b1fbb6adc290af00284,
0x1d1b99625ca103c22b8d1e8a6001e4789d0969b99625c0f090732c329b5c2bdbd1d004240002bc04,
0x8ec030d6338e4be816258ea3c870030011688e318d61b7d2378f21c2f800cecec2bc006f5e30125a,
0x80236b80452fec0c643b114002295a201ccb0c526957cbd64d1c6b1e72c573c800026c2003e20000,
0x1b77eead491f82fc0092e48420be00273a09e020000477ab961b9984809cf74781da73282a10a4,
0xe137831a4174928b8c9eb6b81dac2a9625c2e38d911db2008a1e8be85ec3731472fd7c8060449045,
0xa12fc768ca002412432e77a42922022400076b8d9119f779db90890001e4240ea1160632636a127b,
0x479ba5f2ef807568d98f0d633138e60008a2403e0f2581e9a54e51e6e97c807568d98f0d6337d44e,
0xf0903980032a5c0a8e69075bb6b6c2909eb8cca0003e0f24439a075f2f56e8712b0e60007a69539,
0xb8dd627a613b8002403e910ee01273a0080781dd6e9d5c9b0fab090000ca2295a1e9a53b8009625c,
0xa8903b8ca14a615f0f99075bb6b6c758450003e0f244bd5ba1c4ac3e40001273a0080781ba29327,
0x1e83ee37ada12f581bab05c00971b90aa6181a7b31ada2909eb8c520004551569732c385e28399b9,
0x4cdd6812f713c000122410c45000176c338d8e709d1aa4b36a13c03789d0115bd78ca6010431488a,
0x40490001b96e987298006c363569a5b0da213c3e0f258cd1b90a9ba39327bb5d6240009077739150,
0x569b7370dfc3cc400090d998d390a69603c23a4162bab80da458923b0cb88d9a272cc45a53652151,
0x7e1cba994e0a1debb18b754c400241e36441c17b80f8f48c70000c4b05a41c07000039a91b60a027,
0x8e4231c0c43291d4b3ab7c0d262b456507e1c000691b6b06a40e8ca0017b61fabe3cc169144b0ec1,
0xb3854a2dac00fe755b9960cece18a1c000691a556890000909c275addb0d1272634a69602e0ce32,
0x3c69d3b8003119b620eb39800755d2574c40026d78490b0da1689cb1c16977d325414e772444103e,
0x33920807568be3635c350ce338e6bd028cb33194398eecef3a755d2292954c6d8e88ba2e8004450f,
0x685b3b0ee46946e47a0162b8f21920b88b035c00d98e3235a16cef662ac3b908e811a51bafc4931f,
0x8e63608cd79ed2c77cb034ada94c10a4c30a901db90ee6dd7c81201490ba0011e51e016d25b3b800,
0xb0ec172c3a372a4075b7b66ed290d766d883acd700378e112876cfc630d7002412ea709d6b70b833,
0x685b3766c3b9252694d247a538041d96ea67e0ba0027b9f52c319df2c0d262a53804c24911e811a5,
0x430eae6d7a6260b3c40066d854360be6cd70035c9c8401d6442e83c9d6b70b8330ca398da9308cd7,
0x4b8737790414d9935c00430eaa69de40d082f93785cf90027ba05a121ac340905bc5a55652d290d7,
0xa4c30a91b7074eeb90ba00022042da3e40068486b0d0241716bc5a55652d34cf935dd2291d0b6931,
0x5ed87d22062aa721008d252709d644adc110b8331f78f8e6308d91a08c61ad0f1319df9065335cf9,
0xb9322ab0d70027bdb14ec017ec55cd7d6330bc22af9a251d50d6422000e3db05014000d10a6960ba,
0x3f37c491f838c008108e492fc8063613a330d4f1001a585d4735cee6d2365f0358cc8e13afc38c00,
0x8602e93e289239d3e80081201490f10017e96b5bd9e587582c38ec3689475a4f196ef7ca8e4ddafc,
0x35c22001a251d696dcfabf2e339399bdcfa0009e286f73fb764d1d23f2dc490bf7e1cea9abc08e39,
0xe364476dd24a0beb72172fec351da2088005142238e0632636a138d3c65b6ea582e0fab0da585cee,
0x13a330d40c0d236af8f168ae0dd9d21400090450088af7857e99e063276c3aa366ea58a1384de0b8,
0xb8c22000220f83c9602a6e97c99c509ed32819d35fae07d6333c6360d422000c6739d65faed392fc,
0x962898b9b09c0e42383cbde90758500008a978702e9b0ce363ce6709d1d06a92c08b5c9ef6b2909e,
0x1c00014070a257b81850001b0ce3639c274740e46aa824b0a4756e34d13127932539001c0006e75c,
0xb052636f4f9f02e0ce398c03a1ccdf08ea4aaaec09ed9e673acec70442084ae28868ba0014e62dde,
0x690c60011deadf062b456507e2fc005ed87d20aad18924752369203906c30f83c30644685a272eb7,
0xc69d6b70b8338ca3908cd74b0bf348bf001a46d8ca906c1a938d9103935c00dd08e6898ab0fab,
0x1da44e3cb824a361bebdd14358e521330cb6506f00270adc2ee3e39628231faa69501da4c343e4c6,
0x758220008e0f3abcb6697587600344a24a6960ba2fda16cec3b91a4694904756431b743908e96d8a,
0xca6071d8009ce2d391baa0b277586f000229ce2d1406f6c3639c274391aaa0876961b90a9ba99f27,
0x149ba5f26281c520025e81e5bdfa64818520f27bb69d6148009846f1d9ba97a07dfa64eac6f0017c,
0x30036a4b09b70742851ee56d06f002dabdc73148006c338d8e709d02a6a86f14a738b45014000,
0x94db46953e7e2ad1dae2b9432076931bc000a01eb0a93034760027b77cc1906531be9308010b686f,
0xe3c92ade72234760020610272234949c275912b7564110b833e3c7d08630468611bda17653d2eec3,
0x143442997b61e5e8b74881caa9906f1d91d48da4102c380e41685a20f0c13c92a542c1634df10000,
0x89f4e04c3fcff35d01a7cd817115bd140030884004c006ec50b0da1688f5140006908214000971b9,
0x9d4170f8389078d80d7b62b126d895a9d657dda8512b72e6360cc2200244c6ddc05c000040287e22,
0x629fa256441008b0aa5cb930d2ac76002410f83c912e6774bcc606f002e56d17cc3c95911dd10000,
0xf082001655348a81e5c5f18a0a9b480e41b943c7ef181f4009cc22dd1a2b0da85962d7806f80d7b,
0x4d09000241b6a0381188baf99240000f08e9077780e04771df9131ac5438234005f18a6ea5880e41,
0xb0c03689cb7854b5a48281ceb242589708d1f4000a9ba61dfa2403e911dc63491462ed4d98b41dd5,
0x1a86eab7c442106e39812410d4ca1d800974761f67505c220f8389058d80ddfc54220007d6a050,
0x6882106e3920e7c0d662244e990644a903906c005362d7687d002071da5e5353c76a049071c0f876,
0x775dc6347600273dd1a26d2c36a22d1f66f78040ad6ef06a3903040002751da731f5a86eac3adec1,
0x972a706c2ab944081c766a1ba142c398b1100da2812413cc3c78663088009793c812410f83c91263,
0x24000819fd98d7e74df58cc3508e36a90f109ed9234003ce6c7860698c82000228197b629fd6d9fa,
0x7e9fd973116e8900014b5a4f7410eba64920003e0f03a91258b542a6e8829888d97734246ed541d6,
0x5390413c007f57e969f58cf670d4230b028912a40e4a6002072424180e043c5244cc922bde15fa5d,
0x5948a9702ad9ee57e890001a8142c300da272c905f1ba9625c0f24122a0329a5d13de177d4b5a72d,
0xd291a901f13c005f1b42403c9632c0aa03b97187ec900024180c9029a5c0aae57ea5ad9c900025d,
0x1be03cb3122f06f0004f5349081d654f206812410f83c0ea4498dd3b65fa09d7ea7df27d63305435,
0x29a5d241d6cb4400025c0a84096b67100006d9faa9ee5100400025d595d62f315240000f83c91350,
0x6c005a54b435044d06f0017ccaa696ea5c0e0172984f0004f9cf7468ac36a22d201e01be4180c40,
0x98de11bc009cc7d6a050b0eb700da272c1120e7caecdf4b46f2bde1976065fa696d9fa7f65c06ea7,
0xb752d435d54d06f0024180c6f5f32a13dba970389137f228a6b577713c0081cf181236491330cc92,
0x9884f0002e1f8c233a394ccdcbf19a16892001ba9625c0cc2e8e5fd08d7e96aa42bdd36dc270a169,
0x32de09e9fa901507e911bc006a050b0eb700da272c11aec4f0f83a912d5c6e061bd7c81c922088d,
0xea44b571bcca06d41da22a079926901c0674c6f5f9927e9f68cede0d00caf86f001f27d6330d2be,
0x2341b000db37a44c54382480020b3214b67b95fa23400771df913150e082000521cdd6cb4520003e,
0x3fcff35cd9a408b38ce5adacc409c27506c4f535a2b0ec4ae06f9060324b3276a5e9ae075f1b4,
0x229ae5a769d77eb32cb472b96b06d022001d3209d6ccb2d1f5da97a5b7f89f6d073b7b0b7e822,
0x13c000884074dd6cb5d78b65e96dfe27e5c6d2de0ab0b7e8220025d9ae5a7e9fd9702ab96b06d040,
0x75dfa7f65cb782a752e5c3db413c00278a14d46f001d3209d64d45828578692b329a5cb782a7eb67,
0x13c00cd736ce3832900313c00535ab9be79b18222406f13c8da1c7d0880081e044f08d0004f9ae5a,
0xd54a10025d969fd971ba0a84fb689e001339f2042400075e6227ee313f3fd05795d74321233d15f5,
0x69355ce38300dd07854b5a5043c13425907b2abb54ce5161982780081cf18136dd4d752ac00cfda8,
0x7731a2fc0065e5b7e9d7e04ba0027cdd179a1482ddf8916e332e000240e45e49e2ae8520b65cd736,
0x770bf299f58ceb3169a45e0a6000b82fdfb1cd332fc0065e5b7eab0b702a304006e9feb73777ec82,
0x278006b4226c6709d1ab2849e29a5d96a697f65c6e82aac022001d3b8cc16ea5cb71fa5fb670b244,
0x461073de9b304005fe5bac184de82c5e4729b2fbc90bf001ba0aa5bac0a60025d9a5fd971ba0aab0,
0x7fb97ddea61cd334db873876f1a91e5ddf136292a8015b1cc100dbbe0f8a304007878ae0dd052d69,
0x39ea608c6a8cd7717ea130838062c7a485e7c51e17800912fbdbc0a47a927c4c20002c911dcbecb8,
0xe5f77a988277ddc910231aa338e550c68184b42e93cd0e1ccda4418000e4dd133cb5367fb97e1ddf,
0x62d8852c8c17c00972e4098b8bec5e0032a278a6971fd2fcc1b685e5e4182e28520838bec18001fe,
0xb95d71586227c848ce39b8efbd7c38e352dc56a76b9ce06abaaf85f00dbb699a052c5e001e1291cb,
0xaf9cec54389106200de12938a17c006ef83e28620005f00dbb699a052c5f0025d2085e6e82a5d6da,
0xac9e00dbbe0da662d889a8898613a8151495c9e000a41898b6ed0ce389e001de761db4c4620005f,
0x1733d060002918b621d81054b2fc006ed0c00f9b2921082a135e93a104b8002440529103c31aeea4,
0x212338e6e3d7df50692d54dae1eeb3aea9f2485f27819b28b82fc03e0da6ce98b6214b24c6c4df3e,
0x6bda052c190014d6c6709d2f4060902ac8ea15791fa4f179fd972a76e82a5d6dab944a75c569889f,
0x164128ce3902e300f6ca065bb00c621738e43218111262f819001e57556715ca0a605c0038a22003,
0x62d88224e24c45e000627848862c5c0025d98c409adfd2f087235d7a9d394f1797ddae752c6ae2de,
0x170190022d96f966d1fe972e50a86c001bbaa38a5b1bf17c002f087979396bab8170036eda052daf,
0x9adae769d71a5395e61123575cb5b41cae51b00006482b54406b8bc4e4190001917b2c17c031b1da,
0x862c14acdd060006bdbf5b092000627858b755d2e653147ec301e362d19d6fe42a6a182080020ad5,
0xccb1b1f5da21dfd9ae5bcb2a76d1f8b6ee51cd274849a386b4208036ec9262d882148952f1d4c5a6,
0x18b620852248f4c4190024180c225ef42d07356d9fad0336690186ae6f9d279bc1b10e2440646c,
0x7d493001bb784031b0000649200dd574b9947d3190ac3860078db9b2d19d82d7d3b6198e1927d422,
0xe1eb41b02224d8b6208523f1d4d2182780024803755d2e651f4c642b0c078d8b4676943b6198e192,
0x4f2d97505e002709d71b6c5fd53732a9dab9e47d76917bc26b81f2c96db47e2dbb947349d21268e1,
0x4e5ab9e5da75c6981d79845925d5f58cdf83591b178002783c98f12bd1b15372c6ae6f9e4bc17a5e,
0xb1979c7059845275d5f8278005ef42d07356d9fad01a4179dcb565d98dae7f43c9c275a9db15366b,
0x4d5b4b6dfa5f9f512e338c0351f400772d5cfe5d96a637f5b60f2709d6a76c54d9adab9e5da75c69,
0xcb1ab9d0bc21e5ed9735cd86cce09222003280009c31b6c54dcc9ab9e47d76917b1a6b81dd375a5b,
0x13c00758a06c5ba9d0a15d5ab540e42eb5ed973513f361b1fdce3395fb83cec033b5d05a44f0014d,
0x13e79b75ab7e94d5f9b16eae065d82cd49031f36690e4d7b38ce6b37d633e0f820e8270d662a9023,
0xc2dd76d32717800179ad2784f9be756ac3c5373098db1dc49174ee02404f0007d0f25898f120a9d3,
0x27800535656ae6f2f264c61da75179b67247e975ba1b41f40074ed9b81fa6c54d595ab9e4bc75a64,
0xd0971bef401f5b16ea745d5ab278a0dc374246074cd363877206000cd179c90a00025bdc66c5e724,
0x6ea745d4a0dc374246074cd363877206c009dd294bc1b0603e9104f81a03974177703c962e60a85e,
0x7081b0001b13db16ea745d49e06c009e1654c264dba33751f6b65757ec4f0001b9e16581c1b001b1,
0x80e41b0c3e91017bec3c962e606dab9be749e5b1594bcc6264769d4170a0b64035d5fa249a66156c,
0x2ee44a067fc4ddc0f31675e5be59fb7fa5c0aae2c39b3178008b25d8184f0027281a5d4e13b1b1a4,
0xb56440fa4180e810697596df68cdd70bf16178007edb77fa5ca9c2ab95b306a39bb80c0680081894,
0x6ac7d9fdb1a345e81c8d905650f0bbb981b002064eddc80e449043e1f4009e12a4c1ae179384ed65,
0xcd28e9128400a7ea96d89e002784c08d906070fa44979d4bcad91b85e0001b13dd977e6f9d6b5,
0x2e42d502bd7dc41a9d5409da3accba00007112c368d54945c98096b2e000691b6acea7379f7480a3,
0x8f6188761c4643100202816fa48a98870b8000ba8d83101cb8a46c31881468ecb552027256b0c400,
0xc5bb00c622fa288f6188761c46431000b88297a2f8008a23d86217871192e8006203100c622e228,
0xb89757e9d71584ac1662213248ce39d7df54b6cd6b87b278a128c31290036edbf6a66e54a180c400,
0x972e47f5fa4ecbf0005e6c6709d27fbd03c23a415e4902ac7e93e857665d7f4d9972440a9bab96da,
0x550c02dd1f22602b2cc6000c10a8729d6f6cb5d975e6930800b95fb96eb0304006c6709fef40f0a6,
0x5310a14e4ba5e1b33400335d0795315b19d8087c8f47c00188d893180a28b2e17334006ec9268d88,
0xbaaea929335427076c2abc61278a531803189cd1f0cd3420ae817a1f0008a2cb85cd0001d079534,
0x5e71c1f2dec905b8cd927d47c001fb5d6fe7da118cdd79e4350bc348c236af83601ac3adc0504421,
0x911d9976697f5d4776de5e71cc905b8cd927d47c0013b7f65c28cc20f83c912709d5d99a5d4776f2,
0x1055b5b1eb1f0000c4bf9e12a4c32c6b87c8b1d99d43c30ae4c29fb0c4001f1fab92e53082a9d43e,
0x4459559276dea77dc2519239468350be308d8d5af409aac61b287c4490c8220aa6d7d7fc7c00373,
0x6dec6ae0a3a9c1116527192390bebd1f1bb68da65506e000031f0621f000559a437ac831800b18a3,
0x1eca0c4001b83ca1f1c84575649f58ccd649df8a9db66dd561b800cb472b96b01b95c30a87319ae,
0x9e6d8765b10e2448b25d98e6b7f65c769d75e46e1e4bc4e71c6b83c906c623411166bd49cb68d83b,
0x9e22d6ae6f9d279769d7b61790e0792f2444e5aeb1811166bd49cb68d83b01eca1b8000c5ab9be74,
0x776786ae6f9e6d80645c24803064009d73276b7f28c001ba410f83c91270cc91781e2d1a47c0008d,
0x4e45c1e5ae00ec6ae1a3045a4552bd698190003e06644064002ce5e81cc2000a30aae57eb175708d,
0x442088a23e86508a74d20038a220c60007c96263bd06c308199048d9e1ab9be79b61da0e0bc91179,
0xae011165a449d566dea77dc25192328e51a0d63035409aacd2cef3a795d559c9c4293792e1734800,
0x1725d101fd9715c0aae5ac067318d26b956691b6b0ec4b20070e69fa90080502193e9103808002c6,
0x9e0089d1ab02000972e47f5fa4ec40002e5305fa57021002786ae6f9e6d87685f75c385e403cb462,
0x904089105f0aa75cc838781dac5808002e2084389be786ac5f002709d02a6ac219e05c000a30a821,
0xb96db1cc9a49c9a0012a4c1ae6dcdc7eea7b95f81cd27386c2268a2b785f000080f83c910a302000,
0x2148f105344c56c4048f0015c485fa1cee531800b1ab8691566dea77e09a571217e873b949a001fb,
0xcc85f6ae79b609a6b956691b6b0ec4a9df846cc67ece1b6c2223c937cd77648d68cdf50880062d88
]

private def ch_2_2 : List Nat := [
0x17dab9e6d8269ae559a46dac3a9df8319fbb6c8200c926998b620852252e17c000f83c912709d71b,
0x552666e01900019cb0089ae5b8b65e1b1fe08a41170210aa75cc873cb5ceb145f910da0e31602000,
0x8761c464080038a290036a5bf5259f5486d22618964220029f279b609c6cacf8a290036a5a36feb1,
0xe244129d71587e93d3bc15fd98884c92338e5f5d7d2db35ae1ec19284226ec03188a42fa288f618,
0xd0735d03366841b5edb30c672100086c4bf6ea709d2f45d43c0a88e905abb96e2b6b0c5e4aba15fa,
0x2c6ae05959c9c15e3d84e4b4de1706c00308a375c3c90490768bcd9539685aeae07c6941900342,
0x75eb07f765cb5a175ab8691566dda5a9d797dc5946927160648e4358c04b026ab024006b5ae55822,
0x5e058499f7a9db66dd560c4006849a0c4000242acc8a396e6b1cdd6cb409002e5085fa9e0b34edda,
0x8193bc6e039043c0c4006cc40b6038910190c43c9040981a034ec090033228f1b96e2d9adfd75831,
0x15800b6038910190c65a5f9977584a7d565c6c3cd9f2d0a8b197019002338e0358c1f012d2612800,
0x80c090025a5f9d6129f54e13b595d315982685a4ae05c001b4a352a4c1fe6ddfba9ede7e09f28927,
0x692b817c0081cbc9e05c001b31704f819384ed6574c56609a1692b80640002419172060c53b0fa41,
0xce09222003024009697e765d6128097d72c5945c1b40013c7d818314e13b5960317264c61ddd95a1,
0x1b9a168b415e743165272da360d6337d581d146e002b81b9a51b80002663cb0c217350d9735cd86c,
0xac52bb2acf86e1e059cda56968087c002e7c09f91ec00755e559d6c270730005c4e750c703c90490,
0x1c168da05ead080a057fd22208001f09268da04a2d06e17a809ff4fc7c00003189cb1ccd01ee17,
0x2487300c820007c209be3b003189cb755e559d31a545780a3d1f00020803188d082a135ea9d7fc82,
0xb42cb941d823c0000cd0188930008f5e9f956d3f2a48f002021055b23c002487300c7300338ce4af,
0xcdc7caf48f268031889e755e506c49000d082a135ea9d7fc9e001a3699c44a09a0007323c9368da6,
0x1a55c769d45e45919d27126a76d9b755821000257dc648e6930d42f8c236155761244b468deacc82,
0x5e45906d67685cb270214a03c85f3106c00cfda5691561540076b7f124009072d1cae5c04217ea78,
0x5d5f8a9db66dd56084006f803189d57941bae1a1e673f086db5e43c7e869c715c845fb5d41b00055,
0x100097665d98e6b7f5d71b84908735cd9a1ce2b806c551cd79164090033f085790f0591a71c49e11,
0x5521485e4b08400165777d84c8ce300d41b00049d9735cd86cce0922200306400066d80e24417c6d,
0xb2dc52159d17c0017e057fd1c17c0000c931885f815ffa7467001b66dd56190005e99d82c5f0016c,
0x8400270575b23d8524b4de1715c00ce336cff655e01b1611b498df18e39acc358d8b519da317ed0,
0x75421ae2b3685a2d941b37d1b0840015e3e4956616178cd9a4ce538084bb2a73ecf33d649ef8e1f6,
0xc627545759857002b8acda168827d957806ea7161687e0df46c5f00064a9df80952117c9200c62,
0x17da45e0581e1262d6360d43b8e6c901ebd15c6368da0b42b11ec2100003189cb2eab11ec6300092,
0x15c0008735cdd83ce06224803084006cc566d1d34c30e7ec56002d8b94c10e130571d3087672ed38,
0x8d91c7fc19000037a9e8c0a17ac52bb261e0ee308da1b058b5a5b671986600335cdc63001be79003,
0x96c3c905fe9702a15ad8b94c14c15c17dd308457ce0631b17816126199a371128b412b6e17a30e05,
0x262ca39d975a86066440f838e3641972d82342a0865bac008000566d25ec59d708400064c2e5a64,
0x9043e0f244c7350084009ce787681900275ad43c0aae20bc2d8e409000086aa6f9d2796c422b1811,
0xae2d8754af7ddad0d83891192468491890c8f9344960a84f6292d7da6a198e03c7db1c0640023607,
0x7644f98d9d10422001bb1b0038b25d13e639ae5a7f65c01e366cc09064215f18a191aace3399e6a7,
0x18c00699bc5b05f0002f0d2be0d000b62f16d058002288fa1815c00125e267c560025ed41e25b19f,
0x1980092e9d861ffa68640002a14b3214800628869c8560c66415800236070856597ae6158bb76663,
0xf82200038159aace279ae1d56b4574e0bbcb0078d83619a4ba7464018348e69887056002058519d,
0x2357c161aa6284f7667281a034ec220006218d7c08856161aa6284f76672636061253b9920390431,
0x5b19b2589b7413415800818949c8630008a9702ab89b44a930c58df0698d25056000229103e0e241,
0x2ec2f8e5384ec2d8d8db01e726366480dddc60660003e18d65228569702f8e42a0b636b6807991e2,
0x8d86e972e4229b397959320070002a0270e6cc6e00258c4c2a6d2e51b4009ca060c53bb9a0319c00,
0x9be75ad6bf6ab2001c8d81c21596e62ef171d8070017c6284f15a44198671f5df77281571fb1b407,
0x32ddd482f877c1900055b0ec40645f00c079ce788b480a01da9bde26a96c66c9626dd04d00700022,
0x6400741d25255b4c504088009be75ad48edd0e40a82f8ce3998c792f282b95f5988c87eb456531f,
0x8800065aa9be7e21c1900344a257b6cc407f5ba0643821e449f2e92464122f087eb1f0899b620eb,
0x749f9bac56001aace3399be79b61d56ce5a5f9d975b3b08a90a18e4154007d638129f0ae54115def,
0xb882aadc1115ab185eb45a9544ac3b8c0eb14d0786d9856190354a78cc530022892e05c52fd2b52e,
0xb9af414c6600241b88539c02a17c0020dda158001884922d8b989d02545324682292ebc7dfa14c00,
0xab832906e20c020a4c53000910c921a4c8b076e10c80062c5f24682290660f27014ef2b65fa14c00,
0xc7ca466d883ac1900056988959106214dd998c8eadc2e0cc7e8ca398da542e53e7c1f7d1594a9cd5,
0x9be79765d6a1a90390190001915744a257b6cc407f6d86e8539d48e3902ab9a82b96e27e83e9108b,
0x45aa9c863911d90eec0044009be74b62b9765b304686af42a32f27668e4044009cc1913e06a25aa,
0x77ddca0446118000f875972e20a853000e6bcb1f810460004f818c95611a118c520658b16e66e9ce,
0x9d5aa5edb31567214c4691053001f57f4406e82a98aefb95e266d6a6721713628ca2457e4550022c,
0x972ef6e86d0017b6cc5f76672635fd100556eab79882e769e0b9890198008b26315433adc5f0026f,
0x3908e963270a8260001114c666aa79b61b39697e765d67d44ea186d09afcd44e423a58c9c2a04400,
0x13733098008b1d975a86099b314f5121ee90980067efc3ac4e6404d92e178651c14c005f84ebf351,
0x9d5ba0e1d9912626344914c006ab389be790e244188267d57e6cdfd1006d6eae9988877896a67217,
0x997b6cc5f14e7211a44765df1d66f9d65c0fa41a05ba81262788c866ef9754e45b411000557f440,
0x3143db9673b6a04562c07ea074331f98b9b291e282986024000660747a01d5a2f8d8358ce39044bb,
0x33a628063621de20cd8cadc2a0f241b96da811fa7571f749614c4f8064009be75026360a88e0f241,
0x188199cc56238879c262ade7c0b8331fa3631e41950b922d3ec21f7a9c1da4c20042da0400081d1e,
0x1588e98ab7256440b8331fa328e636950b94f9f77c2a7d15940ca41356e2ab8200c293064000e244,
0x98862807568d9e20d4338e6bd33194664ef02400d10090401981d1e806360ceb70a83cb880900273,
0x88110022c969fd040000446c8b04f98e5a7f65c6cdba025aace3392be6fba6d80e0872f2449cd1e,
0x44008ce38049f1ae59215f3c82f3e080005f84e8cc3504a36ae43715c6482e0565419001fd5fb3b,
0x754bb0e244188101b1d676411a183ccb4e49cd9f2291ebf0196cee47ec2013992db5f18c82d0babd,
0x436a6e6c6a82d94cfb3c02c0002d15066a62c81fb4e910380b0001e07691064006ab38ce66f9e458,
0xb003d01c006cee4b89fb57f1f390c4bf33a66c0c8ce390282e32e4f02e308d43d325067c6c05601e,
0x9ca89765df7727522ab5a05200f241479f802d59d20c42ab3a66d85cee0ba2217550f74661886e30,
0x180203fcff35d01a1cd8076a050b0c03695a44e0095f1ba9625c047446284f2ee0618e441b058,
0xa900b00159c38c87ec0390e47ea9cfb1408b0ebf25c270e6a77e025a703b0a6a402400691a355008,
0x73cc8b140302ec368c086bdb866d7a4115d80a88946180240025da6022bf09c39a9df80969c0ec29,
0x9ca7f1e9a12edd977ddc9be7522a5ca042a0255c7eee5c39b3024001c4096cee2b943c7eee690f1f,
0x5edb3b96e40a80b0020618cbb912721eb13639fe9703c6cc2ab880b0003fcfd7c6284f8186391277,
0x750d9b787ac905b8cd927d4190003c0aa49b69d7060008b2779c9d9044009be757454d4c1fb7500b,
0x7c004a54d6d8609e6a775df884527648d68cdf507800066f0535d1064006ced8746554c3325e5fb,
0xcb17b7f65c060190e2441e8495e41e6cc1f745307edd4b7b2416e33649f502c009e5d790dfb752db,
0xa78b706400620937fe05a741e001a3021af6e33a6233e300b7cf51f466022261b9c4190000b04606,
0xd42f35a308d9f17eabe0daf2c1a9c1c829b6806b0cca016aea906109ea911c1900c62079e56756c,
0x65d176a795e5d7e7211064004aa5553530cc979685b3765d436644bf87a7db24846338e2de75cd4,
0x9d47a684bb745f68ceb5bfb130725c060190032c5ec199be75744185370a6cc19000117f65c06270,
0x9c8119be751eb7077d79a05d79261190c3c961757502a7ed8eb95b30780002d7f0660618e770466f,
0xb1d2d0ee3035a332a1f5648220022c9de726cddfa05d7e72437fa5c7ec2ab94200004f8186391277,
0xa86893e6308ae56cd2fcc1dc911df0f950b69d7088007edfa91a4a91c22a9df87dd400880009c65,
0xb94b5a5af62ce24d1073969c094006a58862c850b800df46262c260026f9d5d195579081fd97018,
0xb95fb7ea460caa71952d35a337d9f564833001f87dd400c8004a52fc49b60e244a9ddc7e02509803,
0x16e33649f50ec000602a1c663bd1791524f0ce7975f9c84643649d47edf58cede16c33001d1095b3,
0x88004a52fca826b5426001f67d5920b800098036982e52c260024990c3e911dd751fb1e979b7a11,
0x88117f65c0cc3b75de02ba79b69797443e913ae1a24f1e82e8ccd64b451196a7099b3b95fb7e832,
0x35826002fe0e07a7da118ce38a9435358d48c2367c52d0d8a5a70a105a47c22910a430076a407400,
0x8d9f1691b67e92d0dadd1469c9dab30ac39a902600270eb8481524f075b3ca8260e0511e92d7da33,
0x9557909a440e32abf9b309800098180aaf4ac0481524f0f81d1e9b37da118ce384a52fca9d70d4d6,
0x7da330c12fcc1dc0c000685b3ad6fe0bc300001109a5c7f4260024990c3e911dd1e9798442b001d1,
0x5ec225fc2b75de09e5d109a750cc2a0c244ac03e024009625c0f2b0bd8b00cc000602a98eb00f87a,
0xb0ebd016aea906109ea911ca5278cd014001205493c1d07400caafe6cc1900009d0b41d03360641e,
0x144a57537ba473a03f3b442089c6d28f61d01400685b3af9cd0753028dd4b79fa0a7061cab0018ca,
0x9107a189f6c92338e035358d40be308d9f14b436a7016015294bd4d54db67e8481524f356a2b7aab,
0x14004a52fca953691fa0d2b3b79cb05015a440faed0c4d1527b40f0017f0add7782795e5d106438,
0x2c3b2b9d778279b69797443e91068eba4f1e8060ba333585b3512d14465a9ea203db3b95fb7e832,
0xcff410ff42018000240513c6ccfc3f078050018a5ef42d0740cd9bb1b0038b2630425c062709d405,
0x7764302c00d0b400267280e4191e760fa44776d91e9797ef9402400771df1f644a043e75e4902400,
0x58c14615b26d41500098275284d1b586325050007899b741d54d096861639eb148140f001dc635e0,
0x8a072338e72105803699633d8144a1856d414001e203d9b5b82d8d9d07544d4d19111016001a6,
0x6cee5b902a02c00d20aad185da7c28b9414972ee0540c8e4037880f66c2d8d9d075534860449200f,
0xa8aecc80f000090fd7cd034402e440fa4133cbd80d8d92a770466f9d5df7eda1a06c3b12b5afc0f,
0x380a001d19540f9107a05ddc7fa5c080180a9fabd32cb95b30973003c000fa4975edabd82c97072,
0x3e6f9e41175e4990c2b0fa44e1d771e817771fe97018beea7cb05b8cdf81a24f0292706cd1b1a91,
0xade075e797441903a440f8389d6b00b02a97005001dc0383e0e275ac0309702c03800282fb03800,
0xd943508da4a92b30e40b000380b2759702a0280001b350165d4e13b1b1a402d8a5ef426db400297f,
0xd0eb87db456844a9dc0b001aa74677caa557ead902edd75dd65400b0000a9107a05ddc7da330aa5c,
0xcd740cdb43ce339d1782ceda93b56903800975384edad6d9d302e79b19d775a490af3f0fb406907a,
0x8ce38b78d67c5d37515398f08354189c275090481529caace0d9735cdb38ce7826a5af52c0f0033f,
0x62709d42412054a72ab38365cd7366ef38ce782058000380f5e40f0003e02ab0050009107a7db24,
0xa9c149107a7da338e1f103c165e73fcd740cd9bbd0f38ce745e080f0032435ade54dd3750d598f08,
0x7c4ed49d9d132c66b529685b3b6034109427fcb48667a03c006a9d19dd294bd4dcaa557e9fd971b6,
0xb7ac60ba33048160017f02c0f9e5d79242bcff350fb40cd87ad0f38ce5f68ce38d173b2bc358c236,
0x9c27512036aae9c38365cd736ce339e09a96bd4b038009e41f75db3926439dd290f9d47edfd6b47a,
0x74e63062709d436a70e0d9735cdb38ce7826a5af52c180000e0ad7975cae35868b755374cd598c18,
0x926da75c18002441e82e8cc358d80e648185e73fcd736ce339e0b3c6a73e52db80380016cd6b7953,
0x64b45d0f405e45bb79d4dec0e0033fd957916cd6b7953264e0d841b003366ef38ce782064000f80a,
0x7595005800059aa746774a52f9554dca9fa7f65c6daa77e0189107a0382e8cc1bcd7366ec19ce003,
0x7ec675dd66ce494d6770f84b8d47a7c1fe50ea77e00b001aa74677ca9fa0607a05dfe9702ab75d7,
0x4edad772c6d973504a33cd86cce3392233b00c4d6bd630380003c0e975384ec0b74dad6d99205a79,
0x69b5502c009be749e5d7926430fa44775d47ec7a7fade0384e8cc5b0485ab199a6b5d94a40e00138,
0xdf6e000daf6a54b0380002e5a65d7e039aa745294be55ca818911dcd9735cd86cce339e09a952daf,
0x77365cd7361b1a4ce088ae003685a06bd4b03c006a9d19dd2f9547d74e0390765cd43ecd86c0c738,
0x9be749e5d7926430fa447740f81a7776765cd7361b1a1ce08800daf022b86b5ac5500b001384edad,
0x3803755e267d6d189d8911cf4c5340fa41b161815e488080f001af022b86b5ac5500e0000b13c0e,
0x3cc036bda052c120004f1b1d603d384edad691d3ae1a17336cc12d97ec0f002069ddd92eda1bc5da,
0x4d1d286e1eb6f3bcf63dcf9f9064004a5ad692b8730f300daf6814b05800975381b1ad692b8685cc,
0xf838e34d997249b61b396b67148ae06c009107a188ac67dd98b25a0ba336cc358c236b6036d8931,
0x188ac0ba338e0358d9f10da9e8673dcfa0a8fa3d87816000166840e00dd57899d06e440644903800,
0x3c120386c2bdbb8b25a0419200dd5788164a52f6b5a47eac6ae06fe66de0380006db39107ab6049,
0x300018a9e0d8370932accae5730aeb0ec449c9705800864a92dd7d048004b9283ec0f0026f9d279,
0xb11d525934048009107a36c2e8ce380d636031e01ac0c000ac048169d7300f02a732daad4a4032de,
0x33c120e32ac55ccb0ec4259344acfd030009d4120a8e8b6935755314d100048009d7300a9ccb6ac3,
0x732c303c036a5a652c10001e27419d52c4103c001b1bb98e5a0425c00db67e9e2742a77e00f0303e,
0xb0ec425934735de7540a9107a36c2e8cd9f0d0cf030000f80ab680a001a952daf69b5504800cab12,
0x1f6039059f91c3e911dd014000400f9600a9132c05cdb1c59f028008180c0401200de27416952dcc,
0xff3fcd57ccdb38ce40e6aa774a52f6b5a4acc0c9746c04803789d05a54b732c3b10964d1de7540a,
0xfa4705c319602ac61ba5f2ff745e67e93375deebb0070000100a1f88a27d381301c0410c450140b,
0x25d7b1e30fdd14cde075dee5e6f60fa4405ddc0f2fbbd28dda20cc917f0280013c7d80e06905ec,
0x3c000197b7e80a7f65c03004832128571103800721bd0fdd14a9b19c2f42983c030000107a8540b,
0xd7e33210160000410c0e00007038070001003e5d7983fcfde3048007003fcfdbd040000121285646,
0xdd27cb203c44e585e4c775c3a6e82a20636492ec1de396d9faa931108c070017bbd1c33388e5d579,
0x6f43f6c53917019002f013c7d80e4119c3e05c0001c0e721bd0fdd14a92d6c6700584f80e0d905ec,
0x75db14e41b5edfa70d75c9211a1ec836efb7f65cb782a7530f06c0013c7d80c317b31806c00039c8,
0x5c009dd294bc12019a401e6f9d27905c38910490641b0100f84a5d90de30fdd704800721bd0fd79,
0x9540a03e2c9c8117b1dcc680a0025d029ec9ca4a7700a0026f9e6d8044388300b5f25d4edd77b243,
0x9540a4ec198b2720467578c3f77c20a057f75c2b028008300b5f2fe06019001d17a43f8b07403c00,
0x8b25d13e5a8300b6cd7c062d8010007983fcfde3028000180a13de30fc1e4ec09024005edb305c0f,
0x98f067b80a0026f9d279045b175d2a4d9c86b938b1a061657b5e5b312644b603802400010096a80a,
0x70cbfbfb0a4c27805244031d4dc13802a2c9c8119d5df0aa81c31d70280084a15c702a3070c0f1d7,
0xfc090284f02d384eda401dc89fd2a6c404002062ee729fc119d5df6c681c4dd70f31602c005edb3,
0x2729fc5e6c40b002062ee7f6c68d23421b980a001384eda401dc89fd2a6c4070000471810019bd,
0x297b6cdc35d40b1000c1a68d9f02abd1d70f2da0100081f56031248480c00207d5924811d4bc80c,
0x7bd2202000290036a5bf022b16e32301c000040287e2289f4e04c0504804039c6040066f43f02407,
0x6ecf4e2228188a42f80700007ce9880200324c622e007001a3021a66e08caf73eb2c2d8bf3d81602,
0x9067cb6979a150927c841fa338e6e3d7df54b5c86b929685b3b36e5b89fa0e244481f7a9c27acc07,
0x5eef470c3c905752ac078b5387212d05807001b130808001fd972628562d2ce709d2f40a9ab0f08e,
0x961a11648134e3693c3abeee0479ba0a8778e662a4c23036a4aeabb6daecc2c1500f9972c7000c00,
0xcd9bd0fc089c2749fdab01c4f8187d8346c4e13b8b67cdd1a47220390579b312db203e0f11331c7f,
0xc53b0fa4180c070000188a270104500e5b962646e8070000100a1f88a27d3813014041141001b35,
0xad52a4c1fe9701a7ec2a18e44c39dc004000040288a27d3813014041141000e5b70d7b13c078187d,
0x100a2289f4e04c0501045040066f43f00e5b70d7b13c079de729fc119be75719a177db12cf96
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1369 77 0x8000000000000d00000000002ffe00000000000ffca00a00b00828020a2c000b2002090580000180019d801991950088801c18115c0180199999819c17028012e5610000000000000000000200000000000000000000024062000280880080000000020c0080000000000082e010190de4f200000020000004000000000000000002000020020000000000200200000000000200000600002001c220002910000000400000000000000000000000000a800000000080000800000000800000088000880208020000920928906766675f7624924960ce2cba010008002c61800000104a080a8b2a0000000200220800000000002000200003458d164300ab0156008c00000000004444444404b2c920b25ddddd9d9c0a2c920b2dddddd5c140a28b2cb2dddddddddc4440440b2c92c92cb2c900822077666ec08088888165965924925965965964005924bbbbbbbbbbbb800000000000000000000c80000000000000002020080000000000010000000010400000000400000010000000c00000000032432cb2c32c32400220010cb0c19dd9d998191811d001cd9dc819ddd9c140054418100190001dc458004000140000001c9ddc5c1d91c1991c195c0411811901848901c019d951401d99010001cc40043fffbdfffff7abf3903417
      ((0, Nat.shiftLeft 1 133) :: (Nat.shiftLeft 1 126, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x5214b564d535400b16ce5255d579a143d0c67a0e0e21266a2fa3d930a2244a14025ce356d111dae0,
0x85dc4b84007a9ff719e07e9f96cd59001a37a9ff719f96cdb61723a528008622e719470014752ada,
0x38d515392a68cc8779f881030b88004454a57951645596b59b49d40a3d8e0a2249e4268a5d760630,
0x564006850f4319e8383882e1251ee2446e15295e54591b1959b21ad581407118e8c27975d4a001e4,
0xb86e2782187bdcab8c005454e171b66ce3ab88007ea016cc307f9f970ee1001a35d95e69ec658ec8,
0xb4128b4897b52d556ed6b9800b91e4539e9779f80c1fb811b9b94008622e7bdcab9000445597a9ff,
0xa3d930a224524268a58e60679a083c6d90582a397101d876402ca400016366ac88be8fb19930a224,
0x51e0b6820e0e14a001e45454e6820e779f80e03982c307ee120b4a405ae669d275012a5d1996422f,
0x7a800695275018e51dd69de78219d84b9470021a51e0b6820e0e147002d7b64d552ae3b95599021a,
0xb3ac56914751c00b91ea791fc7a5de7e0307ee046e603001ea7fee1781fc6cdf7801c36e60381030,
0x6b00068da04354a0010342a0351d4a6b1a057ac5691470020e850386b212431af6b000b814a52800,
0xb8000685a94aa03001e441d1178a1d5659b13a296850c67a0e0e28f0a026891af001ac5295eb15a4,
0x6bc00b1991b8163b22e0001a7501744a98e6662f9e682a3d930f1b60a22454d058e4680761d5c0b2,
0xb80006bd51539a352a0e4450d0e20b779f87f6120c02d291fb7681617a03b8149b42d2b51b26e11f,
0xc1fb811b96b000860047bdca80c006b2e06bec55755e80da36b00086a1868d4a8390d7d43882dc6,
0x64e2b8bc8a6652ab840080dea791fc7a5de7e0307ee046e603002d7b64d56b2037a9e4539e9779f8,
0x759a375e775d964219a1b21938bd019a99a5fe1b51c00641914312a849a30e20e5d99eb9000b46c8,
0xe1d884a79646e5001765919c8a2c8649ac001476b2ceb16cf695a4b194063ae1b9279761074452e,
0xdc470929492a7b1f5fe0dae5002ceb16cf695a4b198db95766b19c8a2d164ac86b00068d4a83911,
0xb36e800296035fb806e5782e500038a3c2809a24b9c0083a15679c0890fb0986707819a3e9253256,
0x94655ba0307e298054249eee5001e06cdfaba4007ee00954307e1fe055c29ce3475dd981ecbb3183,
0x8759b5662f13a296859c64a679f6c854d60b2ae783a15679c0890fb09867531dcb9598ba4fd6e5fb,
0x5494f570d2348001205043a834b1d2438005214b1d470411151885f53c5f0015e546c679107445e2,
0x58ec84b000671a98a22c99e7b5d2e72119a5194954dc0891916f426a0a986d8188e6574385f45400,
0x805da178163491557149b42d2b51b26e11f57000b1991a09b68e52c64a2b8bc8c0421d9e80e57000,
0x4e6436068300207606389fddf74800b95a352a0e4450d8503882de48494e779f87f4300e4a40b5fb,
0x142e595c216ea481500033c541413d140005214b1d4701b904b9400184b39c13221d32001c8711b1,
0x6659aa351b52553a7423891919e6820f1b68e4108740e9ea6aa0e07749815e543a29325c0ab9c087,
0x159b8de45454e528d2839de7e1fd0e20b0c0392902d7ee0176a1217816b999269e288ae2f5d033,
0x89fe95c360927b4f40068d4a6a60e445448503882de4539de349f80c0392902d7ee011781645515,
0x54d6066ee783a15679c0890fb09a926f5be8414c772e94f64a6e5fb946550c1f8090159ec540007d,
0x4f400152c5b1d49576c867228648540018d5710342998151a1672288b1924555e5467db19e4b2111,
0x51dacb5ed9354544f54957ad068d4a83ad2445e4539deb51f87f5b20c1fb7685e6e11f15000b15a4,
0x68d4a839114352b0e20b66ae7a3e298b028891820cd2825d5756ed6b554e792b68c5c651c0080ee0,
0x3127622452a4910669a4001114ad9a56e0e854c430a7614c8953a936e5fb1595c00033b9e2c56c00,
0x2f9fe6c832921a40010342a258b98072abe88dc16f95c3207630e0e855a44bcbe7edb96e16857000,
0x66ae7855a4b51b87ee000c0562f9fe6ca96921970ca228407471a230c8005315a622226e1fb80030,
0x2f9b24bcff64e2f669ac002d45695a001e453ad4779f86e1fb0c1a40015c60a29315114352b8c4c7,
0x47da4001116b05c83e156d4c88e9b27691fb54005314e791111d9ac8543884a8f66a4a001b87ee00,
0x2f9b264e2f3fd9a0c8000e21266a2fb9e2964d8251d5c51c0092ad5691de7e1fd854307edb27685e,
0x182316295700040d0a600c29d947002ceb5d495415eb42d9356d2569a451e0e8554a6e1fb80032,
0x66a0c849976910d4ae31311938ad82895476e5fb115f80c1a40008388d5c42a2e894717048da4da4,
0x64d92500cbb2d5770224115885722389a31729a40010342a2e89580308c46e5fb9d8307e04511400,
0x6499665d23b54006914c538539290a51cc469000609885722b4359364871a459665d23928006922f,
0x3ec9526ab0559d9b5800b22c9691115710a8ba2572a231d871706d56688d8329365da40022fa4993,
0x6723f5c1dfb58004b1606859e430fb6707d99e3f062e0002d64b1606859e430fb26ad6001996590c,
0xde2c8e42103e3f0a8189a4069ba7121d8e4a2e30008da4ed6af98eb81996590c3ec9564a28ac021,
0x9a4069c58d63940b992c6859e432d6001963390c5c1a1b98001685c6e5fb800302f9feb5a8fa482f,
0x6ead6114c45394714c450011147876a62e3539686e1fb800302f8bc15dfeb5a93a3c4b0de3b0a818,
0x20484459a40020e8554a6915370224115885722389a31728450010342a2e895ca88e276187195dbb,
0x30880322b6444333127bb58006095c8a62b436e7202231c47488a916919664999432d60012c5819e,
0xba80089623619c18925709818a62e80012a4310f38ee6001926652a4310f38ee30014ab590342a25,
0x212e6636670adfb806e86a6ea4e5462062270026a62a70618695da90005e531867062495c2606298,
0x204077011644a77519d05e607ba80040d0a8b9c66a5a3322256a400446b656c338a22cb8d2c581a1,
0xb8dc64b160ad9a121033b998d9e6670ae010a5fe0f2eb892ea0a1c1a9da90018809aa7bac0088a24,
0x1143882e12645a966a2fb9d5b8a59360abe42a2e7184500153b5a146f5a96095c8a62b4450d8c6e7,
0x6e6d60019364940b998a3b5a141619756d6000388499a8be8f64d920a2244a14025ccb55ecb6a400,
0x9d9de7e0890c1fb6e44788696046ec001117914e779f80c1fb6a60e528c231147996d68ac1188664,
0xb35c089065bbc004210137aee0019a6648d83197a58119e99364929bb4008762178a21001e43114e,
0x4bc9255dc0892512658696ef0002ed8bd93649285012f2e6eebbccb530711dad5bb400b2ecc5a557,
0x9e88bbc80049eeebc4003220e856ecbb61d885e27294e771b97ee550c1f8bc1938ae7a02aed00128,
0x38619415d778e6e5c052148004310f679d08660678ef3001fb954307e2f0bc0006699943d2964e2b,
0x669e28321253a6465c3877030049f88540a955b855dc06f693bd000bc6f28bd935012f62af368590,
0x4bef6bd8000e1a9a3d4c1d9a900052884b9bd54c6a4cb856efbd8001c476b56f50022b8be7a0461d,
0xbd19364928502f1bc9a983a15bd54c1705a32e3ab2dda55dc089260bd9e4779f80c201990196a400,
0x7e1fd866cb59c307edda79d574160a70224799c8098fa9068f6e4799f1a90010342980b59a330eed,
0x59d05784a69060a002c8b25a96095c8a62b4450d64d92b8de431d2b502e6b9d4e6458a6861532dde,
0x75579864de0018a3b619415d53b40050123480de378003e9b911e82882966399650108628cb39e19,
0xa7e0a600c2772659d889a5a94a48472002d6f6608f5ba064228764826650190de63a793b5740f105,
0x854c26e0fa6e6826452b471442b0d15a4ed00192b8dafb9ae7839a164215169c06e22462026a3c37,
0x3e82d644c2a0a146daea6f63962026a610e0605f982567001e8751f519b2344f35a5342ccb30020e,
0x31d4e349de7e1fd0c1fb805da3792c581a1b998d671159ee679cc3c3f8ab3b43817ae72101682e12,
0x85038178160e60b6f6129927b0b5910ba22a0826079b6a62508e45f4385f00182572298ad11435e4,
0xa29325d4ab14270b948795dba08a48140006859c456288b26737a0e17ee73b400310c29ecde0020e,
0xbb05000038178160e43382e129928da74a40b59169c23892829e57446db60f239a0e07749815e543,
0x9902e046228a41e066e794215619c0980ed0018d3b56364a288ae2f9ea6a66411874508394a30a64,
0xc1fb805da142e668563901993b60e0e05eb9c398a68f990288901107a769402514000310c251eec,
0x6190e00038178399927b9d82e88833046290781909a50a558608e603cc00445e4538d2779dc7e1fd,
0x991e24d0000781995a5f61915001e4539de771f87f4307ee01768f383a15bb1c0892640781994260,
0x21978ddd5c23e92cbb90000078b86bd706e8be47a0a001a16790c7480097e57619af002014561d,
0x8fcbe9f000bc5d258d994310f65a0a92e19901e36c970478be94000629815ee2b502966380d9c24b,
0x3f9df1de195d18ab58007188382e830027c981ba478be8fc310868d9f0001c47661a9895dba0851e,
0x9ec260ac27a62951c48396e7c001928a22b8be7a9f19c664115c221b5a839f00095e6061aec00051,
0x9e6ed8658a6053f5d29f2713f001d7755df3d2ed0010c43d9678e4b8664b0018d9f12cb819c8b267,
0x4fd904fc0078dd5416f50013f2665b1c476a628fa48180be399c40f63a6e502ed62a194fc004a18e,
0x5c16a3a769340c1f87faec6e91e2fa7cbc5d2941635c2f58658a606294b82608a0aa3e3f92c83,
0x1c476619e28769895c19805ba9423f088218b27c000be4bcff638b0644bb9c6500012e43d053852e,
0x58e0a885b9a0e55bc18ebd97b21a199e5e364170902506ca0a002699c0152c2765c051bd8005314e,
0x581a16719e8b27b3ec270547d6be556e9b99423f88515828008ae7a0440a886556e640002f17492e,
0x21d991e29f00083a15702249f1dc1705a4fe3a76a0a7ee016e5158860a000307e1fe82a406492c,
0x539750012c581a1206224329f4d019078a3199e095975618d696d750019c64963bdc000e4177e2f6,
0x4412a5af8001fb8067cbda7b9d8118a62bb9ef7bc52e2e1756650c65a96031f87f42e88934781da,
0x6850c65af89d8173185d802298b1da604335307661a95a3c238901007a09951c4289565d0d435000,
0x35170be4662e6228912f0a9fa70028639da83e8f539bd13e979c41a350004a13a638b02ee71be400,
0x8a62c5a5816c91f70224bb1158fc21a60760754c8f85c35000be4662e624478206ea5697d8697c00,
0xb29606850c7123075ddd9e6cb639694a12f2e4d4000d497d70685d243214659bdbe27605cc617600,
0x2f925e9508eec6e91f94250000d4bde2b9e811350008b27b0541797a557725f002f14b8b83512c,
0x6850c65a9304a7605cc6bc269638869e64b0024b5c24b0002808e95bd400bd64b8659960629b9e4b,
0x6f64b672f78bd635c27aa3599086d68fc45002f14ba4b4b2ca581a1431c48c1e377569b2e4b0024b,
0x68cc39950e828383220b849915d4307e1fe97c333521d885e2a0d4eb89dcbd624bb2506e91f4fe14,
0x558f82709c0018d1419c4b176649968bcce62999914500022c99ee814000115a954cb340d0a60050,
0x2f07c8ee2788dbe70693142f14b89cb212c580810ea69270006590c685763398a38606865cd74ddd,
0xac0d855c089293099bda3e100ddc6ad09c002f14b9d24320e6b6e7b91409a58e21a792cc0089457,
0x2f000b9e1570224a4c266f68f8403771ab42cc004449c6619b5662f684b3635926722cb2267b9d53,
0xe20b6b5c466ee48c26e75cd40018d64ac854ef78b2670ac0d2cd9b2f1c682e990dcb3002b6ad037,
0x9ea25660b3bc4d469d76b9140685d28398e43ee69e59b21ae79a49c002c84b160685d28390f432e6,
0x431a1350005dae4501a174a0e6390f4312a0e20b9e59b75d5b8c2b5710d40021d788b18b89c14cbf,
0x54ef78b1a199e7d034b37911166ee783a15679c03ee93709bd8d286831d76467947c00351a76b52c,
0xa625712c188ed750028f0bc37a65c696dbe61a92a625712c188ed3f00198be27a3518d64ac84b160,
0x6b4004453f4fc007001a83e156f428a6175002240981e4fe5b13d754fc0082e990dda9001be61a93,
0x914006353f64af7b213f0022b9e811828008a22c99e7d6482b036c86a553719754fd3f001e42fe25,
0x1cc26999d78c2a67124b002c84b2ca581a174a0e4303882dc484a30645d777679b2d8e5a5284bcb9,
0x825bd71293ad457035d77767199a3c59d8e05c424a12f9789205c00a3e6e075d78261171250000c6,
0xbe19105c28a3ef213d536f575a6271a20238b18e31940a25d005c008924b8a62c60433942f213d53,
0x2e24505d765c18a81a1975e3c63a79a11907410c05c004a12f2e63c001a174a0e432140e20b65a12,
0x5c1d743196742f8a118e4a52f644be2e66e83ef213cb5a7e3b0a89c0010a2711f6b5118293fbc52e,
0x74a0e432140e2e782d968484f66af8a599154c0d6f671a458e92d40bb89c0017662aee33a06864e5,
0xb212c58153685d28390c0e2e782e1213dc46463078dd7a22795d6246381e6214096cef27000271a1,
0x74a0e2110c0e2e782e1213dc46463078dd77768882679b2d758918e5a5404bc66630be4e0ef0009c,
0x65a1213d9aa599154c57035bd3f671a44ae639888ed40530b46284232e3e47c00b212cb296054da1,
0x3f4ae4bd91849290de2264e9f54c664bc009ba7913d8e8ed2f2d4be83d2f001a174a0e432140e2e7,
0x9f5758901e6225b729c33f49c0012e270ef47d76628ce8657075d2f384e54049c0010c65af8a5857,
0xde9f198ef7ea3f765b2bbd694587b270002acae3f5b9801d9b2d693bc002718d6493fb2153bde67,
0x4449c66d59b9e0e686157499e63592670fbb22ca582679f47d709530357589234a5988099985328f,
0xb9e8f8d2150bcb047e8678ddd3bd1f0000903e3b2acef766006e1b98f6b16f51f002cb5a4ef000ba,
0x4b2ca58153bdda199e7db040d5d624a59880994c4bd9b662e78399e3edc247d1f00223899ca4bc00,
0xa444f6223e530426b4008918888e261f07c0020eadc38b9c3366ef58918888e261f13f0018d64ac8,
0xb063c0012c5d959628ce865dd1f20970215b9d99431ad659ad0015355ec9b2e09001c083e156f6e7,
0x91400bb8e539d0f914004451f4b9ad74a0e8513f0e2e73521213c7c6459a0a1535d5bd9c69863823,
0x6852c5dae333aeeb9d7039e15700be54d2d64e45002455d94074a0e639930e2e754e1213d7564671,
0x8f2456359247ec843553bde6703575a587c66017002454353f749766b50f414e1914003507c916e6,
0x855d72ecbe9c52d6391f0018d6491fb210d54ef799c0d5d6961f198270006001760a298ac9c875e2,
0x855d26e1ad8665d415db274008c6e670da1642234b176621be88ae3628cea5c37b9e6e8657006a12,
0xe2e70a2988484f08d919c6c16391f0015355ec8b2593b2d4032d8a531888883727612af99a56e0e,
0x8a62b790532fcfa2711f4353f7492c565ad1f09d43dc066615b9c17000d41f11f275c05d60f855bd,
0x1c083e156f438b9c28a621213c23646c1add8e74a714b176184ce5c09c000307e1fe05d0341d82,
0x29c47a3e96665964311f001e4272246214c88e261e9f82509d0009c54d5764db8b061508c33a8c9c,
0x82ec84b160a3e96685d28384f1090cbd9c428df88c1d79980903e396b400789e0875154fc0088e26,
0x19b566e7839d227400275074b9ad271e24fe1d8882e0a9fe27000891880994c4fe238991f29c47,
0x6223c002c84b2ca58153685d28390c85038b9c2882dc428df86f44f8c29878ddd08e883bec1185ad,
0x6850f6b40054d5764db8b061508c33a8e45001c083e156f438b9c2882e986642343237659c6a4623,
0x891880994c88e2629c47a3e9613c4212c408e49c001e441de24fe1d8882a0b9fe940009163c4b1ad,
0xb9e92855bd6e23d2740027111436e66852c5dae3628ceb9e06856416e1c86dd67270002749c941ad,
0x4beaf6d998186962740b8e9ad0e20ba9dc6a200083a15679b83ee3d2adbd3bdb17669a7cd836b400,
0x100004450d790532dac1a21c0854380a2f62120b999c6baea7ad9c10a5feba83ca2000891880994c,
0x82e9866c4f942c118440add9e692223ed16620ab5324d6e58c51840001c688d88a444b8e4406d568,
0x875f77f60c70c9a70991a92349e418185d795e8606c0c8f69602409001c083e156f438b9c2805884,
0xa51bd71a0cae5919e5d706dd93becc186cda907327916024007ddfd7080ca181b002b13f5bd2b9b3,
0xa7e943ec24ae4662ae7b3bc367e1d97741b02400b062666ee7a3e0e85437679b83ecab02598a5a92,
0x54ef76867d99e881022462026531b9025e47825041cfd66de287598b9e8f83819a5a920dd9e95dbd,
0x669295dbd0920c842b99ed910d9f87fa79709d7a18110329606c0060a298ac9c63592b212cb2960,
0x7dd1676473b32cd100007925078a1d4455966d988bda16722cb9e0e64a1567ac8580fb54dc089026,
0xb296054da1672671012f895be72ae81000066d98b9e8f83a9285437679bd6e0fb842b971ab40a49e,
0x916157004000225729c188c4b002240984064a2f82a1d66c4f2c52f895be7288d1429310000b212c,
0xa9dc6270006f986a62570606b001c083e156f4380a20ba61c6062a76186b958500004012d9b8bee7,
0xb212cb2953bdda199ec1142240986b5312fabdb6660612749c0e2156b5b88ea3d02dbda4c0b0020b,
0x64d5306c006341b8b80b8b19c4b176649a7628ce82a1d896062c5d074e4602c001011114cb69e992,
0x892235a1866e25783e150661d6d438058b184a3906c4f446e6685994b0090022fb9d5ba3ec3af897,
0x6e1fb802510c1f8765db774f402c00b5ed935445544177ee01025034298002cd4942258b9ca6e44b,
0x6f98656e0eb561574af38640b25e0c8492b441970d4e114899a3a934165423ceb0da6605c0055e09,
0x1000068da55d940b91a16390f9e6772181b002d1602c8996f28bd93501286958a8944b891ca4bebe,
0xb559350128af89756e0e831293fe1574997640e186693415d723e6e11400669994a61b43d8e75e78,
0x8952f729be6196195ec8140408bd93af95b83a1574a1902dba11440001896062b50193140001022f,
0x695405d99352a0e5843882dc6100008952f729be61961a82d5141930e2194a12b8540b25c450001b,
0x1038baf15e8171004b6941b446e66852c5d99952a0e0e028a3c170022410111b99a14b1998bc45,
0x7861d49a682e84c8a5723085b975ca70623114000e028a3c40001a55017664d4a839610e20b7181b,
0x4bda506d40b841b0004083a157015355e0964db87ed400c1f869589865dd4152d755db2fa555c092,
0x9a8f114003208083850001a568d40b85768a95474a0e71a0b0e04500111b9a31685998bc4589188,
0x838380cef5148007750f4152d395db49a552485000224620458992f88ca782e121422ab45828a59a,
0x1ac000e0408499a590c58b033bd45b002d16095c8a62b8f2457ed9355e090c1f8502c162450865d2,
0x1481b0020e855d27015355e096e1fb800307e1b21ae2f64d401418986450001996690f469dd6c630,
0x274006659a4a452000500e04016e12b459a14000b212c582d15cd61590d61140006c451404016d9b,
0x865d743d05395d549a7425c2502c0b002d160a298ac2664d406958914ae7a3e0e74a197962688ca7,
0x4bca78aa12a3cc58a5919a4119b80b63a775e9072b9215e5d5864ae001893ae19415d52b80050189,
0x2c4ae02d76625e58640b000c520e299a612a3c116466e7600b41d8e5ea7702c00695a35d8b100226,
0x684b1351d88992f3222a02c0041d7a4ba7775d8e86540624d40010c43dd78c2b5710ae0020e855d2,
0x9e671350ae0f5fe0ac29804e1001404258919a195c1e33840002c38b9d5b82e2984a69644119b8ae,
0x625e5864d4000d4760d4001910ee120ec0006e264be9b29e0b8aa12316296459a9a553041bd3858e,
0x6583b351d28383882e126696468cc53222c898332ba7963940624d67961102c002c4e13527963940,
0x8390c43c3882e126445063940625e5846307109d002779e486140005f050891882755402d994310f,
0x1d8352795018e2740002d0342af15e817274d45018e9de78760864b80b001897961935000685d2,
0x95c3a669bb5b11c6e817001765119a585c672a0b894388394a05c0002d11436e6685902741b05c0b,
0x775d93f89d002244bd8806c0040d7a9de789a98005da5624eb12e2581d2f729d3741867362758516,
0x72a0b3e83870dfe854307edc06e1572740088d61a79888899a0ce12854377026955e090b9f86e200,
0x760d49e544644170023105d7c60a775e89d5119166a795843d7f9ca70cfa05c00695898641b275c6,
0x7ee005c0301edfe6c8493e2441dcf400221a1411384005f0c59de695e81141e6b760d60011143417,
0x9e26a9a1d86000e38683551615d1be6199a8321265c38a3a153d1686d85c7723993c2c038006e1ac,
0xa402c5d189865d73fa0725556765cb801686e0950003a2789a44a495fc2c000d45d8d640d0a5e8c3,
0x5d877a0d740240040d0a8b84b8957a4bdca9de789a9be61a276025701dfea79610cc3166a1583197,
0x2c40e2557c60a778c97a06c5b855c054d57669b87ee00832120c02f7f9b265cff46aa92f89d5c244,
0x66a8da602e7fa0c269bd0a9fa469576c80b000540cac5b193d026cf1140b635928a22b8bd9c66417,
0x1300e4be2687c852a5f82ea1588049448af7edb82516b02c0016dc08540e0015458574620761b622,
0x3148566a698569d0404c9c570904b005c005d8c59a60a0400b0ec831fa7184a8d6686d54e9d18570,
0x7541755161622246685b03a1555e096e2006c9d94680b0003b9e5d73f8d73e9ca29c9f36e2a84912,
0x825b21ac0e00189865d54150175ce59e5910ed29585938ae6b22c17001928a22b8bd826640b62619,
0x4a56164c0e00179756190c8006640e0ec831fa0b9e4ae0380055161622228902e7e1fe0382a7e957,
0x8660977454000b102d054040e02c005f5828ac17000175d8c58a62c9a58103a2f865d79e5906443b,
0x16c004314465991aae79719d78428e8c1bd6de0916c00552a062222890380de2985669605c00b9f8,
0x8d454728fa70dfe0c1fb16da506c40855b87015716c005d93516d909e5d7865818a4828898809a9c,
0x6062920a226218709abb274006958939e193da1f75dc37f81b9e4307ed9184838855b87015725400,
0x4045b6649d55161621848899aa5e0c849446f437626099a619775f80b85b000955d9446467975e19,
0x9a42a8044c2f97035800551616218466a97a360c510336f58985557826196e2006c9d94689d00105,
0x9ad12044db23a69a84828898809a26af1c0254003f93b35cfc3e8f6728a927cdb7fa2a448806a699,
0x1f8fe35cfc3e8f62a48536dfe83a4c85512201a9a66690aa01130be5c095002120e20e854d675c95,
0x2719c0103d00018570181df7e956764e500010132715c0613580069589326192559166a79591d7,
0x448af7ee012ad1b2b51c6e215214238980b002d45ad1c001d7bb6013f8302bdfe395127098181ce5,
0x5f2775e83205c0b16d928a22b8bd99274955d9446747e6459aa369d9e553b4c6d3d0615c0e586581,
0xac837254000e08582cae4e5c41fa2c99c2b7ee016def60a5f77f95659db201e226164894c2216c00,
0x142335e9ca4509d0010150d795fe779948725625451171fda08385b254007289f7d99d8b1a9710ae,
0x9d695f6895ca274005d89d6663572a2545d9d8b1a083ae7274004310f511919e5d78663025581,
0x8be79a819375c380de0e8a5054b6157567721d0949ac365c3aaac71a60965584176e556e1b95a0e5,
0x8c28e7111b001a5625f68944b89e24864e543dd79e6786443284929404378a59322e6b3940064199,
0x4252665c3aaae276809d00219b019d89c378a6b8605280010c43d446599166a79a82ab75c3883871,
0x3f1b8800d76c91a394002755458584395765d11b641998be79a81930e0a68392875d054b5d59dc87,
0x64a288bd993951b6959d5d89d001f6895ca46c00551616119aa360c5103365da5856907d9bd6f957,
0xb462f6699983212511970e1a5626157d84b8652f612906f557825b87ee000c1f8765dd3f89d0009d,
0x4ac0066a0c849970de906f557825b87ee000ac2f6ca71468ff019d96c4be9a6385c04c394002757d,
0x4a0004310f4a5919e5d786630625765d0c8721c482d28500008a22b8be8d664333961539400b4561,
0x9ac35c800a3ed50de296f557825b876c4195546001765d0c81da8f2992875d054b5d59dc870e926,
0x46e244be276112b3959264c52501909e5286261975d054b5d59dc87425265ca8f518388540b00076,
0xaa1536f528002198c18a6f176ab8762c4009e26b0c88b4049d002ceb3d78b184502c9d2c5f68944b,
0x7ee002f9b23fd2f0010c43d96a4cb175de3275704a18e526d066ad2569b87ee002f9b23fcb100052,
0x5d9741d89ea61be6f60c84142645c49e5d73fa07269fe6040744a777554000149542d066ad2569b8,
0x1d932e005a1b85180044916755969de789aa9301dfe75c313fa070b1bc559d932e005a1b80b000,
0x5018a36c2c5182c002799ad91046120dc069a55a001d73fa07735465589a0e9fe9dc30806ed90546,
0x12c00565f68944b88e2723584a3433854b16352fb18e554d5a0b219629815d09e448325fe6a0b000,
0x8962389d493058456a8d75c9e3f89a7f8308064177cb10018a605765d19d88d84a349e448325fe6a,
0x18d12e192c5a77da2588e2736d84a34338552f569d7518fe81d1635dd03f04b001765d1446759a,
0x88d84a36900cd288558e4bc2c001765119d66a235258463a904a0b10009d75e19605010c97f9a89d,
0x5f4178a22b8bc2c4b163b199a4be128543802c006642c46da7675760b0000b04b4310f6589d2c5a7,
0xb64d52c4008a22f0cd9a2b9499e59112c005e2d7b64d55f6288bc3366a9d5258e0b00002ed7b64d5,
0x9dc265e6a64047302c00255141417a254008a19c74a0e0e20b8482c12d40002ceb3ec6114d5002d7,
0x5f4b1b3978355924310f74a0e0e20b849919e5d72ba300cd5b8b1c466a17585646249f2557c20a22,
0xb16ce2c5495757d8a22f6719a74a0e8483802c0080e18869a37d60d681c683a0b0e0950000b68540,
0x1a174a0e500380ce0b80e126744b6695ea758e518006517d80c95002c5b3ac7b4045114002540b,
0x82247718d5002288bd4612d8f35400114d52c4958a22f5659c518450012c58ec66692f84a150e159,
0x21c5b5180080cd5650b1b398f695919e5d72b9d88c03356dc499d9a5d02b8056427c780a5fe68c2d,
0x2ba300cd5b8b1c466a174ad646249f5197c20a229dc265e6a64047335400451175e8a21427740543,
0xf165a99b709a3851800684d56499c8a0d5001d24310f8383882e12355400b17d2c6ceb3d919e5d7,
0x4066ac1702d0bd7ee014d01678239471b5564009dcf45e57a185123d93387d7070df77f9b32f5fb,
0x5e93356400451175e9c69de2121cd650d5d00219605835197c4511750d39201c625c8785221515bd,
0x800307f9b22691a574000e033bd4c182e2484a8d669911b5534aed3a76797615975d455757c9ddd5,
0x20a1997f5c1122f5fb805b87811c58c008494420d5e0016155174669848328d65e906f5576e1fb,
0x8658158d7c9dcf40c861449702f5fb805b87811c58c0050d63591ca70dfe450309f1630021e88564,
0x788615151c5c1b87ec492f5123d0005f0c59dcf49a57a0c861359335c1d718219518f4001004f1d7,
0x1fa8d1b55e6699154ed3a7679702247616320e0b200f445dca879645e8c30420a35a779a27150c87,
0x865812215955d6f6e200611b2a351a26888001c06f69356400235394508e2227a220005660e8555d,
0x9a887601434517b2361981d59709f7825d93d0005e8324cd63002789e55a5e8059895d001d70f1fe,
0x59148fa7c0415d002ceb3cd4b1976674f4b441766a0c84944579970e1748555d760883f94558e77,
0x4e5146699160153a766a82a1d0ca7c1ed70185329c5320021981dc8709f77f9d90c1fb805df904c1
]

private def ch_3_1 : List Nat := [
0x4494e279c87728d1b55e6e6407edf80c15e001179f0c20c07b43a8a9fe5b09d5e000380ccc184a8d,
0x5bdc057a244c8004521e5c9454cc870ca775cc007914e6e5de7edf80c172001809aa0a87432591e2,
0x1329e27956a220c99144a12278380160ea36621b55e5bd320013283a155cd809a8324489ea346d,
0x9e2799ad5a0c99144a122a1f80140a98a59949dc574003f95d605434c932001494bd9a856120e12f,
0x1b5839f2f496e9d08224184262220f6f693ac19622000221912ee712200083144221bd65ab022000,
0xc97f9a888001b976a00578006026a9ea0a874321440a10de24497096a09279c8239dc77a8d9fe40,
0x114879ca4c8005d1322218122e199add722000575d70f1f8864884521e5c8f6579586128d27912,
0x9f2830c1f87f9de70d00220005d99d2207ea346d531326020a591ca45e7ca0c307e1fe779c34006d,
0x9ad5a0c9910448b876124480536e629f1e20c1f85380a77252014004c98082a1d591e27295153917,
0x6020a8756478951538cb7700a6e6407edf80c00a001179f1d06d8307e2437785c4000a001d79e279,
0x8a22b8bd99016036a99d5d805000f42c4174bec61b5a762a19220053fa0735c0a4521e3d97201400,
0x922576e80a0018a32e1978de75c206711676e1fb800be769b24786d0019d63cb15d9a70280063592,
0xa752854c2ca428e85584702245306d5d1c428df87fa307783178e5b5c2060786a875819fd0609c64,
0x70a0ba38f80e1bc0caae142b80983788831002288ae2f6650c43d962740a80d782c52f2218e14929,
0x99610a3838838240d5bd8565493d570701404db87ee390bc6d0010c4a5966467975c3c7fa30711c8,
0xf1d87e2191b581142295e914878f670624578265a28fb2c37246590c4004062d420325fdc482d96,
0x55c1d2c9c0591706ec6495c3100168966cb104cb0028fb55bd55db87ec2f0ae71244000c5909e5d7,
0xc50f4152d640329e67776087425434083a88ab356e152447609a29400cb769f77ea000a5b89c66f,
0xb5c491876001e11321d2c8009f1341309b5c206a65c47208091a142d4760015458574612c964c52,
0x8e6466d016002152f9fb905b86dd6732c000e9c88887621615904be1d80045d3a2f876905fe0e20b,
0xa7d93b55096f41d000b25c2061d8cb0e0851020b8928f45d3a71896200be7ed6455a140581d6dcb5,
0x415456648750d7b864168a6e78541d54d5764db87ed092f9975c2967840d9bc16001c089026a3c37,
0x6645b838c245c9f6a4ae71037ac876002e7838c245dca27d64a1da9be1fb7100c7e2b201c760010f,
0x16e0e54ed3854c27022445dca59066078105c2712d23b78019472566e1fb0900da4cb500229a5876,
0x4062d421435fd9621e651fcc34013e644762d4f472917309c683a0b0e01600164a1c113d0006659a,
0xac8371d800b9e0e855a07022445c2627e8f6a437712b20c40080d780c53275a789ddd8059d721a19,
0x101421430ca789de7276087515d786636b019354c316647627d17450c28387f16c31001a9710ae,
0x511966459a9e45054ed3761d775900866c045181216968540d7ee01701b8891e04702661c61ab85b,
0xa1c515c061a8a98711bd5087f0010cab99671061a5a9255970035fb6f5b42d1b88f47f001994310f,
0x8214558e7721c1d54d57111f86e1fb0c0b5002198dac05ed939dd530c9c089105099871fd909e5d8,
0x58593b01d72d505705bb8903295c269c824b553a001ca27cb56a47f1fc00641915111e001d875e87,
0xea22acc26244910003172981a1e1922c1187505515e15c2062f8cb722414f8004e8311fd3a00154,
0x47a7976100245995119a4ac3116c16002e783a15681174e93e5857464ec075d05514329dc8750d09,
0x162c41769e0305800351a580c160000a254b1b3acfb1816351a580c0a001760599d63da38b267,
0x6dd6b076361987e9c2bda886116c006650c5119666a964adca70c827fa224d4300f1fb61c4655831,
0x88a2464c37702a3a3d576e1fb0ac1f9c40e001ca70c827ddfe88935768300f1fb80587559b87816c,
0x80c172c6ceb3d785f2c69ddd60c9014140e47a79761d74021f865818a62b0c6e78545b5516162184,
0xc40075cb54154570dfe0c8307ee776e08755c1d07c00551611d22464dc055db87ec2b06aa306800,
0x9de96a517c03601821e0729c37fa470b41f0007f5ed879ddd60c9054d45b72287559b710dfb7e030,
0x1014203265a77a497c821ca70dfe0c1fb805b87815791dbd0b6100c40007e198d831405080c996,
0xa991c0e1b88541f002e783a156801a20a2209a8f07c316061975d0f415452c970818be32e412981a,
0x1d83227c9b0ac787fa775f2080c610a39bd014000b5c691c310018161e96a52ae035fb805c4185e0,
0x68e288b0952c6ceb3d8f47a679e5d84001a6650c43d44659d766a198dac054d2bb4c828882607d01,
0x7260f855c582c38014007b00902ac54f40b1140501400b38b14be2f2540a000d50140a059760399d,
0x9eb7c2df00c097b1a28321267e0e0e003000037d1a200c00725ee83dc567e0b83838024007c405,
0x9a4975f2097a8437e1e40c0a98100a000b1608097a9ae6c19443409001e42314e999de7e03902400,
0x4526590976a15305800b39a6645649b81103800729d145c0b00009b39a6b19919e66e6388b04526,
0x280b038b10688b9b99152550b40d0b494eb50cd0280005949541936a1265904d06800646799b98e,
0x7450a5f5f9336d405800069919b88b059d145d0a5c9945f5ea0580052550b40d0b494eb50cd06800,
0x55dea7e5e4731e902400058b1b3954039a6645ce7467955d0a731787e40e00016b3acf039a6b46d2,
0x22f649d243e0e85038b9c4056e0b8a62484a8f2b80a03809b39a6646799b98e22c1149a6925d7c,
0x73a1e590119980a0b18642af137cc68b10241833bd6242e65725c196ea988fc21038007a9e97900a,
0x5500b4c964028110b26642839bd9f8802f137c5d13102418e42e5115a5b2248f9954e97725e05800,
0x845896050149d795e2679dc2b804297f80788abf25e98a9984061855525602c1e59007002796380e,
0x7c00b3c0701c006499c8a018001d24310f83a140e20b8499a64553b45bd059d875cae7aa300cdc4,
0x2ba300ce28712116050107dae698b14299407c0001cb107dd145d0a5c97d7a81f0021e0298b5f527,
0x9545d13102418925a4b901c00745174295e5c82c7fc45001ae698b1429940c4008a29d0cc21001d7,
0x558d1771da4a8f330c0e0001f9e58e08431058070394c1161e5900a770115f66642839bd9f8bc4df,
0x39d102dce45d0a5615e5c97d7fc0e0021e5900a5f58042af192c73be1fb8040c7e1fd940a35454e,
0x1845e1549e45075cae406300cc9f7126745ea685c2b804a2614190a6530580002dce5500b000b1,
0x9a9803acfb440b87964029d60781642af137e4b142f87ee016380c7f41941a56391864565876807,
0x85e6c5fc1f0024b1cc127ec0c7e0a3a99e575d2a9e4e663a9f408a5389070380001e298ae96a4431,
0x1ea029e47f1ccb501f0017c62154039014981f63a79038004a911434e30c40075dd88c107711d6,
0x23085dc416c0028c391158122e11999d7140004052663a799ddd75e617114008a696a440e0980e,
0xa453592c8e038000c4e6038507e05d8c05b711811140e001e575de3776796390238907791de5a85d,
0x809de769fd114002c6cf69ad307d7c039789e67775cae761d616c338b21f62579739015518127e96,
0x3988a8a62b11696315517925013e0141c0d38a714098e01c0005c45651ab08450001ea029e45c9fc,
0x78a6f63929498e60240068409061d24310f83a146583882e126694954d916f40703ad1b3c500c5b0,
0x30a650240041d116015c9b151941e2804120366d9bd8e498e621d10038000c55c545e49420141c0d,
0x840fa980df6e8f503800405080c996a5809666e78380e791515395c779f87f50d0c1fb768473e980,
0x434307edda6e157075c0890e86200e142662269611e606e82292074001d70f2195b58714000200a9,
0x37c78002e783a151d1074455c545e2874b85c0d054c1d7022419874001e439d515395c31dde7e1fd,
0x805078ed8078a1d2d2f25c15334d4c768fd1e20f854df0e113848e6024002f9c0892ec199baaa8f5,
0x8514a024006c19b832126f5ae0de224902665a9213c00024746650c0c596572965448d7925013dfa,
0x13e295444e7921d41de21e0004450d791ae5461452874001828a62b025a869d5313d11435e46b951,
0x779f87f50d0c1fb769b855c1d3a12d9398e5fe82995d4308fa0240041d114b87f001a869d531d1a3,
0x54d9d66d5179100821ceba54c024001e045608098a62b43d05641990cae783a151fde45454e570c7,
0x819c832c78001ea029e47f1de7e0307ee046e40a002d105ed207c1f000b10680905c456a1948a22f,
0x5dc591c14d1c0007627964191849290e215370fa4d4d83fce81e1818a62b0dd93a7c8a0021978d70,
0x1c15253c5833059488f75f9951ba055b8aa16400b62dab6edcb76de555663288c000cf12122494e0,
0x12922120005494f1d43f41070000621b95218800534cc0fd6e4897e65448815522a8583dc48002e5,
0x230488402d8f41302276020006f698a94599d8485214b188754110ba04e071d6212000120621c0cf,
0x7f9da0c0a87ee636e167119b724e96972586581e09c9843270641999e41d75c998d8f5920645c051,
0x65d23020006e157701ce89154099c37fad52a1bd59d2311996a581300153701ce891549842670df7,
0xa5a198c033551c499c9f0adfb4d446559876fe2404c0083a157513502193148137ecbd5c056a5996,
0x2f5fe5c1c32f9583fdce611912ed539c5930aea3020000e2e782e12665916690c9e553659d72b9ce,
0x22a1f3d9cf02181865d778e795c191848ff0e2151e0be90408002298ac1385408752e9782014d430,
0x806505c5e38658142126658e6832124a4380de226661509a926e1bd55c130001f5e2777583240505,
0x4a45d39813001084999639a0c84929440380de226661509a922f9bd5c1e38662d1b5bc5b01f001fb,
0x22e19999e331d711200044507315d69dd8e04c307e01f6048b865d778ddd5c171824d35503b9b999,
0x4a999b9e6e854510461d5c17131c437e0307edb855c647022495dba08a4804c00778435a84300181,
0x6397f49a193a1e344171398c74aa666648eb9e411200004de476048404329dd8e498e844106644e6,
0x314c74a90d9999910df8b9e0e855b855dc0076243a1885500e364c09200e001014203265a779b296,
0x55dc08918809987550569e66e639991490c0c5298c0e6a7c3782ea67100e001900ed0c0c45600171,
0x65a960367063929644e69b909149bda7e91a383709987712a6120007ec48039e31461999af6855b8,
0x5fe6c038005c44331e6610c0078c512e2191644854d93149299b99112000641999b8590010c0c630,
0x38a0c8492937c370be226652409987658b4a4a3b6f4775b048001e47600e0c1f810de31221940432,
0x38000c1fe07c485c1712f9e2876152e43840a123881f00110418e21880078cbd2e21d86449480f8,
0x315d69de6c6386207dfb806505c5e38657f480e2832124a4df0e0378899949215099966e29255dbd,
0x2a0b9fe0a80078c4c866c28e1010c97f9b5d8444e684838856b86e1c86dd6707c0004c0e44507,
0xb8486061975e6616679bda0e430316388382d290d9f81741f001014983263a77120001346654c2e,
0x75ddd1650c0c47041dd69dd8e4a5913985d1e000791de5a870001fb8065007d705c42a8898855056,
0x7e078404480ca776382e5c1e32f619ae06d0cebd07c001342e89153702150e033bd42e000b860619,
0x6061d9a619315e15c41300229a5ae7049fb855b80755704c0007c1303a2b038008a62c9a41107c30,
0x224307edb8b5158208a4a501f0010f4147f641998bde4762791658e4b4e8121093910d4919604c11,
0xb4852b9e0e8541f78e1910d210c97f9b008001d66026c10c005c0d05c4c59292a4450d7605910df8,
0x865645edd19de6c8318e5fd203892a444597600900009b3acf69ac60297c3500804c0eb4582b8629,
0x21d591e27460c83ce92fa6404c00791d85c6786380e850e437d0603800310c29d40e0005178cb8,
0x7185096c1e9c27c2c01f002ce699d6028d4025700391104d8e9de78218090006204cb94250237c13,
0x10c004441f04da813d5307c006399354c4f07e849e5d16460c07c0021a80745ce8320f840e970224,
0x79171539dc779f87f4307ee01768431d2e302ae783980854ed6e15707c0030da3028136010e64d53,
0x96c09001a31d04d001649f172120005c01f69c0a62a19819d779d1104d8e9e684641d04301f0001f,
0x40d0abc4092c41a07c512e21d789515384d02964601d17320f8521055dc0890c251dc6439ce09c36,
0x82d64a4612664266469805816000dc4e5c82f5fb6ddb859c500020f3e4df114002c57d6504507c00,
0x664521d95327dc08915409984aba986f07600038b9c3382d992b86d0019354c5083e1502dbd0e2e7,
0x805b80aa2255c661d800789e08066f034820005105ac01b6151d939720bd7edb76e1671e00075287,
0x9861a606d000dc7022445c2630a0e8506d6f667a606122400b01261b60e854c245dd41d964be1fb,
0xb9d9314876001d69de7875c86865014222d5fd96996961e170209711d99354c8983e156f46da4667,
0x8b57f65a651b4c31e0165c171788f09bc0900126188871e0004006d1b4008793245154751ce85553,
0x119671b400200715506d000d86eaec058000241fb39a6028d45f5781d9d69de78761d721a1940508,
0x9c367fa4c70a061dde17ea1d9a1da764650d565951860d40042139658a6a5a922086d5c4557edb8,
0x752962f964035702de710d40064cdc54d17075c08908709a8f0591d3fcf5388df402101b57b8664e,
0x29019552576180c0001fb39a6028d45f5781da799ddd80d52d21d0940926074df54d5745d976e1fb,
0x3aa1048d96a580c6026530951b3acf762d11648f030002c5d81641223dfb8067c54c0c7e02a889c0,
0x1fef1790650314a546ce698090000a0300c00193525536381d9e677760875ed51938c4194004b4e4,
0x4d0c0c40c001054b4b23917083d092f8b93aa7c030008a62b0250f4159066432b9e0e8543540d0a,
0x75de379e66818357e0300e5fb906156e0a86dd67194001c1dd0d40042af160619031d778c8b5c059,
0x27e99af5c41c4007900c1c1d61b40c000b107d4e601de7e20a0c0481c000761789e06d0018122e19,
0xaf4767ecbd0ad709c4bb1c4006e1b759c76001d4590f40b8101497054cb4702248ec190aa5761954,
0x1e000b38d4759789e09d9ddd75f4868b6c0421261e087441911c6150e03382ebd71071000714e5c8,
0x7ee01591b80aa2255eb3065c027e5755186208002c41f8bd8082999149644302165a15aa1d474517,
0x6662f21d7d42502498df60517864b25c0828543856c4089212a3eb3388960e8f45b00b0e800750be,
0x83071002ce7598e9e03a0000c0e90a1fd11bc41360570865e3030001e2ce759781c6789dd0f4152d,
0x720767ecbe2c0ff644bb9c450000b10681f6389d1e0004287fbc581865d70e8b10698e9e684645d1,
0x1fcb40522c0cef5891af07815002e7054109563905014001705c42e3c2671fc00370507013905970,
0xbd9f8800d86e9b259c900522c0cef5891af078140004537cd86e913400c39f839bd9f8801b259c90,
0x5000664102ba710ac298047f000143d199040ae8ec9f0aa225501e0658695814000c338a7e3e439,
0x8662d5f593405085fd539945083e1502c3882d64849c404591055170502d2d1fe5c07fb9e2cb082e,
0xb50805aa14119590b40083e1502c38102243d212a3c9738913054001e2ce351d60e9789ddd727486,
0x140b00be710b4007ee014d076782065c57f30e651400082e12a3ce23b8683d5549c4be7ecf06e171,
0x95d6a619db105549488382ca20b4003fcf538876001084e5960b42d001d173a10551c6140000b4a6,
0xa3e920e0a683824afe687844100026096c29a1e1104005c02d2f9fb805814d1b80a9e006619b5171,
0x3d01e1d8870b44c42139658418043015559a4e14840789966812414000240d2541e0000a81995c41,
0x1c06d75815000710510f415906662f0c81f5f593b3acf3503a5e153b4e77054dc7022445c1614164,
0x51e40550abc5811961943d05799906662f0c8b264d705c5496380e2c44360282995d130a1403000,
0x859d6659b85551431e465900aa1e0805ae5651715c2d0010a1d1ae6c20c05000b39a6038000280c,
0xb0435f40b5515310593020008bc4b66443001ce61153a8c5256c410000e2c5a854c1407dab8a22f,
0x854380ce12a359a6114955158b455eb3cf65c809000080242d0280c40e1e4c9147520f8543882e12,
0x370fa3611a3fce44dd960315355c447e1b87ec30030006f559a4012804612ad700300087932451d4,
0x5c4611fa8d0b40054d57669b87ecff2f8bd5c02c001d89e66b56a22644116220c84a70550380ee15,
0x53c3f000cf3314f160005214d3303f161191540052d5233c4a4c541464da12c001d47242c4300170,
0x78c69468fb9ea19a999a659810e03783a93afc999204b154751c8434606e3768d28162161310fc4a,
0x371350b1ce70224551c37ddfe768302a1fb8048c6e1e059e63118939625c07a709a42609c2d2ac51,
0xe0218499a0fc00030f658e1f3603f854380ce12a36f58919a6458454e79551d78658160d4603000,
0x7ddfe768302a1fb805b87816798c4624e5807a7010cab5c06a190f50b000468fb66996566a810c00,
0x56a2264411621109c1543a2b31f82b805712ac513f809000f658e1f73dd44d42c739c089154985c3,
0x805da530d35c0512f5e39ea196057f4480c0000a024172c6ce3517c9dc320303f8542c791d89e66b,
0x7514ebd117991cca75d16d82b832a86440f9c63d2ec2c0000e675aa2c5516a19b791534013c781fa,
0x5fd12278bd7ee016e2d459c9310d649f1d411800078199625761843001809ea6a82a1d759647881a,
0x4084c37d174d996a41845509f29eb34f03775ec21280066a9db4c464f062388874084a0008675e19,
0x65984426906f42e000505902e4250237c550020c440872090245cdf12c0012a0c849106f40b21d64,
0x21d7046a442ac77766715b21901a2261ebf01800702241297012d9aa745545dd43a49f591375502e,
0x5cb17597c9dc2c0002c2c6ceb3cd475ac69e2779a82e54d578259a6e1fb802124404b0c02f7f9b2,
0x449164e17f21e1975e07931c40b8007ee01bd9159f8d83044545c2e0003f01a15018007901505400,
0x54d919e42e602d182a1db3d6478951744c145c2e000b102dd6592779a811040d69c4615c02e0c0af,
0x745b60c01273153701ce05a5b909da400762fa3d03c1ca4c2f0020f854380ce0b84a8dbd62466949,
0x2bdfb805b8064abb52573f843619d724c4686565a35830fc006027a9aa0a875d65927c7888853af4,
0xa97195d865507e2029911800131390fe0c468ff37c874c17f126199bddf804af0fc0066991b4e71,
0x4c006001c014224059640403f5c046646713c0b08042d0655495d8604000848ff0e20e2fa014fc19,
0x54060b8dc45c2f2c6ceb3cd47583ab1a779a81054d578259a6e200831b237d1a3fdd921e196057f,
0x751cc6da7c55c30049c073a6096dba1d8be8f40f0729303000385d11420c54d9a024000300a0242c,
0x3d802c5d67627803c009aa0a75848538307e1de03c00444096027a9aa0a875d6591e22214eb89d1,
0x2b0b0804060000e1d0b166c0c0000a025822c5d65f277024004280f0240c6020f829d159009001e4,
0x180c0280940d07608b1b39d85f2799ad5a8899104588832129c1540e03b8550d390ff4413b14570,
0x6e45ea0a73855910f0ea4ec0800001009e87adf0b7c03016ce2c41a01c0001c08635928a22b8bd99,
0x7260f855c582c38024007b13d01ac85812cb45a1b3d51538c531dde7e1fd434307eddab98fa636f7,
0x2a1f80d4100021e4c9ce5500f0000840d7d500080018205e298ad077900802000009eb7c2df00df1,
0x1d89e591832126f43883a157499e70224bde2c6202699d54a603b3253757ce41cd831813b45a1b,
0x7826305533049797566181dc07221c048000f0a89e535645797561b054004ccfe5e46381d6a6c412,
0x74a0e4a4310e20b644e6710a37e23017415001405e2770421f3d9ce550c9729c37ddfe57dda0c201,
0x1359d6522804000028082c40f5f01241dd8054109e6288ad5a8899c6210f15954020006358e4310f,
0x84a15749ae0de22636f719e7d531d4ba4fd030000200e2c410545e441d946ae280860e671d202000,
0x38913040007022419c1e531da6bdba088768fcbe040000415178a1d13a298ad941d00c6c2e783a0c,
0x8ac10791513150db998dbdcde83a140e1d184a826440c001115715178a50875fa8041085438848e6,
0x7e0390480079151538d2439dc779f830cc2838307eee66359c8a22c99c5fb9c100000c0298205e29,
0x10c43dd283a140e20b745c4a123075c1a0020f855d10e20ba1012670332b8160027d30cc89ee5f,
0xb88c34d27b0c02796c1c0003804ae7739d17514c850426da3a76aec4d1ba0c02b7f876a54beb8012,
0x942010c02b7f9a91f48096cd361a3f95dba09c00739d1752107181c78a50876010783096c1c00151,
0x59c08901a6722c99c2604a0e678fb071649f41e09d4e1685c8e9da455af805ba088768fcbe04800,
0x6001007d400400042810444126358e4310f74af1838138503882dd1710a37e1648c0b8774ef04000,
0x1cc6f448120010c43dd2839d70e20b8c1c404000b46cfb5c0c04014651ab8a0218399c7480c0000a,
0x88814001c08901e098127ee016e019b5257619583255f1cc6f44812000300ae956125b288c99515f,
0x75de5a60fe611c257e0760c0d000505901283c4537dba44c87418d8052015d6246bc1e048004542a,
0x4480d0020f02dbd5900d8042a8881e09819a6256611543255f1cc6f4480b000305d40d7fa24ae826,
0x45c0b700dc752245901e036576e822066018fc300ac66952b320516448a102c00619543255f1cc6f,
0x5901e1e254a6186550c957d8381df375c12001177516407a546180d36d5f4d873048000e08482c12,
0x5164991d402c00078140644335e565a986034246dc9357e9881d83050000c02b7f9a97083404850,
0x5a95f24d8381c120006d501789e2770419c8b2679c80b83a15679c0890fb098127ee016e13f2aed4,
0x7220ea2c7804698a318375df3050007ee016e2f68393f066d467a5610cfb6180d090ab551c8a60c9,
0x85445211ba0365603400700120c02b6a41461a576e8220663f1d8be04800550c92895f9507303484,
0x340d0010c43dd2042f18383a2e03882c13710a37e0ef8c1dd048006359c8b27899e72098c3a2412,
0x5f2775e0150180002d0a14164035d89e18db981202c00444126359c99c0d88a240aa015d40d0001e,
0x1009e87adf0b7c037c40501ec5b18097b13d01ac8b29604b15368408030b1b3c0e75ad30280b,
0x551d473a1554ec864d921040a000088ba25429d47460f020005f2776358e4310f4a431398e240808,
0x7460f030005e2775f11b896277d954751ce6121554ce564d921040b001a1021405e2775f11b895f6,
0x855b87ec307e00d43462110ec9b812001d18321042523711c63a0e64b5dd1522d03400895f6429d4,
0x3d52d434df7761071954a8054622220de2dae1bf04800110ec9b8140022a8d4c33167404c0006c40,
0x855c07515355e096e1fb800307e1b2049114b862774be86570624bdb10c331674020000496c05076,
0x5e17d9a8080017c60a6c028007b5ef011ca010005e80a4b00b021906662f6480c5f2776381306c40,
0x10c65aa84a1ae566b111c120011b895f603223751845f6288568d0cc0b0000e0117a021800280c,
0x4b19969d3c22c515c0d33c54c409062f9fb804ad0498d9aa700c88744a7923991831ae5653765812,
0x2789a7ddd9abe46b3183b34130017d6ae288ae2f9ea0a874216759b8555170053400126854004800,
0x9c6702ec795ee41058004250619a1d3c415001a17499e63592670b38b2013eeca582b999cbc098ab,
0x6044c56e06905c8058002ecb09c4190021d3c4f506468270160e016002718ecac06400abc9c184a6,
0x2d8538f67a3c8134b1a764ae3bc6e69b81563819804165b587865d79324e0d812000161982aaaab4,
0x92650c9014148604c0002da854c1242a2e7459873a0c83e148414c645b070224529c66d9cc44551,
0x74598b9e0e5320c83eaa529b6731c0890e825d51abe9214cb62ea1d1663d3c415184f5639ba9c257,
0x745986da0c852aa6c14a74911abd516359c3a0b699e3d05461054004b1a76484f4a9118c50db8dce,
0x66e37b9e0ebddd204c00055cc0540083e156bae74359b05800701d489026056b1435bd6c20c05400,
0x64008c55c8dd9c74a0e0e03382e122b991388e69e50263815001a854c13059c089188530158c55c,
0x43612388e644c1a001a10541b06553739c05322383dca744fd6cdc37dc15002c864d927485283ae7,
0x399020780006c1a701d454d5764ccd6e1fb5302061988959bb3f5d16f923a45960700083e1574438,
0x8c55c546370781f702150e033bd412002241f1fb620265311f07c0054d5764ccd5318888837848e2,
0x69d404d0d746148414a71a1684c380540068db085a120e013001800498205e298ac130552c6481c,
0x8b9d18320f852106c1d4529c685a130e008001946ae280859d855f2859d406800056317c9a305400,
0x835cf6cdd16da4204800004027a1eb7c2df00df101407b16c6025ec4f406020b1048046a01a0550a,
0x73db304d0d745b6908120019b6c28f3fc373a29f04c00049d46e5fb83cbf74551835a30480004cfa,
0x4a3168d9b6c22f7ca37849828a6f70e20e7492c69c4f048007394c7301260a29059c0752243e826,
0x6759b8551454413660154b1a15000e001a7665964dc15002a86f559a40577ed8411d4c04c0040d07,
0x6581200001009e87adf0b7c037c40501ec5b18097b13d01808038b16a153049946ac1a8a22f08417,
0xde12a3ce6095024983e994324850539c13002314341b7460f841c07195388ec864d886f992a4523,
0x70dfe04c00701d454d573eac8b2593064cdb2db87ee0073d9297430081f87f86b70e23621bb88a56,
0xe2e70ce12bd6243999a622ac8988d0540006c1385438b9e123999a54ed1ab1ceb3c8d88d513e87a,
0x5c157339b87ed212fde1b106c1ed6c0680054ed170224b3d885454c89a231f1fb251f82a41600215,
0x7e01c3a40a9740a00129441900501c0019139814409264b43e39c0a4843202800544ba07cd0875c0,
0x100b05d828a62b41c12314138dc1505ac864c1964852b9c1a02957074e63a11002800335b87ec30,
0x75d81864110022462154898833a61202c00004027a1eb7c2df00df101407b16c6025ec4f4060200e,
0x485810ca6c048008aa323162964d929a4520440b7004083957749b87ec307e01c644e60526e4992d,
0x4c6b04840839d204400635928ae2f5699a3b0ff04c001ae2f64c1c644e6051024992d0f9dd39e19,
0xe212668408901b6222a898c8044000441b751c03e957825cf731b87ee00974307e1fe70e2362222,
0xaddc37f83d0d8a59e666a7d8d639d24992c22d9943c13000c53222c0cef58922662012002c804615,
0x6140d0001154c137001b02e2a0440083e156f43882e12644e604a2a06dd1738400a154a61ca08cfa,
0x8320f85210b22c966a2fb2db87ed91751c6649930c0207e0fa88dd2051bb0352d9596c7745486501,
0x7f9c388d8861222a5dbe04592060e5044001ae2faad9365d9648c1100107046314341b141d154d57,
0x8928e62154a6c80054006e1fb800307e1b23fc443b26b04c0006dd4700fa55e0973db87ee000c1f8,
0x2c8046150e212668408d41b044000462a8d61f66a0c849970e20e0555704d936485204400701bd,
0x7561c0640006dd1738400a0fc5529ba61c37f8238a03d059604b0c90f1a14f017001996599243016,
0xa46eb05c008a033306f5a36266101d001604b084684106722c0651220622622eb1ccc957c1a00179,
0x855bd0e20b849919e4178aa3587c1a6641d059924310f2b9d70ce2c16e675e42b805010a5fe6043d,
0x55604b0c9684106719e8b1376a48004000664166481543dd2425d73ac3286497aed0161c150020f
]

private def ch_3_2 : List Nat := [
0x22f04d9a0440006c0b8a80b0001154c177022406d888aa3587d54898ea2149f3720ea751064679,
0xad01414ff9c0b82f97004c008aa1f31629045936486b1001c83991399d29e4144992d605d786411,
0x6e1fb800307e1fe6c811750fa70e2362184888131ad92060e502c008bc4083993649d2ab6a30c8e6,
0x4a2a06dd110028669536f5cea6154a6c238a1ca059604b0c9210194d4070000b7015355ec8b26cb,
0x1009e87adf0b7c037c40501ec5b18097b13d0180803804028b15f00d5e2770400b83e150e212,
0x7adf0b7c037c405025ec01808038040280703c0c4511b7d95375223855840e21266a2f56d93a8c01,
0x1009e8
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 948 71 0x8000000000036f000000000005fe00000000000dfc200900900004024028000004000100400001000015c0104148081080181405d00000108181014017020010e5600000000000000010010000000000002080000000200a0080000009980002008000000008080000000082e010390fe4f200000000000000000000000000000044000000004000040044044400000400000400004000400001c2200430100080000080000000080000000080000029000288010000000000080010800900090000800208020000000000001554455746000000008808a2000000008884802080492c040e453200000002002a080000000001800080000951a5460200ed019a022402080000095555555400aa8800a29fd5dd9ddc092ca08a2ddd5dfcc1c0208000209555571550c440040b3cb2622590898082207eeccec08888a089e58010418629759638e41258026fbefbfba2bf8000000000000000000000008000020000020800000000200000000800000000000000000000008000000000028000000000820a28a29a6a828202222238e881151111101d9c5cd0d1f550141755400cc00000540c0400000d15110000000c00000014115110550400104013727005c9c0ec305112021ff1d26015d052800150400037febddffbf98bd3a8341b
      ((Nat.shiftLeft 1 123, 0) :: (0, Nat.shiftLeft 1 126) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x709db77d88755dd0b5b5635e14c8006e5b374dc00b5d67858d4c400b09314d2c3b11324d541328ca,
0x6fdc44c9344c4037219e00c006e53175d31001c276d9e665d2769c86202d779d76d534001c575131,
0x3d24364535524b62ea6650400340d63b535002b6ad1340016459a5d4c80081e02678a08593100001,
0x70ddc7819a70400759de701ba6d9dc70000705d87898f70000015c7729a0014006b5b374dd9289af,
0x81a0a681c30016d21937708003f906480d4704006e9b44e1c0000057002d74dda705ba6d1d801400,
0x36423a2c1771dba4e1b06f1119f98f70c007156d37a038211e285c7001d181a0a681c5001c0709d1,
0x4eeb34c5346c541410a01c498271498bdc170dd37642d759de6bcf490da634018645f43b4fa969b7,
0x4e6b0146b1a2566720005815e5726871c004cd3cab99465e04abd605b2b770dc30015e9a13257174,
0x7e5b84e9387f4726c9a88d16b8fc2423a57484795d1029a839750003b4f75f0d5855215e1ca002ae,
0x7f4722f58f9564e2881c061548c96b7600074dda6cd3e75df9751b84053a2f5d40019e664ef75c00,
0x76d3e75ca274a459316b6e1379453a6c18f284bd7f23c061d4001b3635d93bdaf76c007e5b84e938,
0x750003be076bdd96cddc001d7679d23be076bdd8001665be0f8483458a934c5b96b5d40b5d6779d8,
0x6cdd674c2d78000419d47500059962849df001d4acd3b4d1d8770a274c88211d68c4686c9f94e1b8,
0x1e12816d86cfb7460671478681a32d03483d4f4ea5a0405299c7800203820a1784004fa027718d,
0x8c4551cc78795eb605ee789735b60b1e0003ed017460671565675ab2d06f83d4f4ea5a0405299de2,
0x13cbd4ea3c001d3769b324a01715735b60b828002887374e106cde200204770a274db32208475a10,
0x5b4bd80d3a19e3c002b34d2b51e1977a5948f1e87b97f1e0000968b08213788ef8283b2783795dc5,
0x95e6a5d2aa46cd9ad93a4e056ad8002a8b477a7a09ab60016d2f5378213a225d62d27e0009e805c5,
0x9f90174606715a02483480deba096b68d955d87f90286645921e92aada1637cd9a62b6001b96b5f9,
0x6e5ad9ce57ad8007a1ee5fec400020059d69cc199cc002d08975ac3001d18199868203b080081023,
0x8d6d9fa0b4dd976e5ad10de995d94b10bea2e731e000ad9977a594b08bd4e84fb10730968b0821c,
0x5b601a106f279d37687a248ef2521c6e5ad9ce57ad8001e1665bddf83d148f1d376ab63bc92805c5,
0x4a91d08c347ae82364df1fa98b1c0080e08682c600197b09e959e0f652c40d8257968b6742080ea0,
0x6809e74dda916332499164ac7acd34ad5b3221e2759e853e102d0431553a99cb71e0005996f77e0f,
0xa1ac700078ada045b2b60019f7a6c4671e50d99c0013cadc7840e17ada04b19a35b4fb819c55956b,
0x5b5ada126a1e97495eac2fec700204b196c5b5954fa024edc5771ad6cdd359a0f0b43575a571107a,
0x27a017156d5ce0328c67954a3002c765ec27a57359e0fb11946a036095e57ae8b675815d82080e0c,
0x6523c2f5d376825a2d3a75c2013c785b1688046f871b96b67395eb60010385ec7ad9d7679da0b466,
0x551b374c67ad800405d1b1e3c002b68116cadc7875dd8769348f20facd661e00065ec27a56783ec4,
0x872162f2ca001b96b6572fa73b240019c37832576b6c80013e809ad6cdd395c37b1c005b16d4fa02,
0x2f53a13eb6806040d1977ade9b11940968b0821db1d68452c874eca659a248cd55692f68078002c9,
0x3beac200dba623c001234fa0276dd66cdd30b52300196689233555a4bda048c0028c788f17359e0f,
0x81815da1d48e3c5a2c85d26a6b61c858bc48c00ab0d536cfab20004fa024eec76b5b37666a6bd74,
0x5698e1e698408d9b2c005b4bdb19e1796710dc337a23c00197b09e95cd6783ec4650bd0d825a2deb,
0x1238116c4fa024eddc6b5b374d665bddf83c2d75844a263c74606716c66818f0d03568d4f7ae57,
0xb32b34d1e26cde88406f1560f9681c0423099c3279431b30005996f83d2a08c34384dca0a981fecc,
0x75a89059e87b8123822056d211211845cd6b300074606716c6279d37696b68dd724a458cd916490f,
0x8116cadecc5cd675b60f80e0b4dec67860808cbd6b6769c5eba093a8f1d3571742f9811fc401a44c,
0x5f21687e8266192094f57b995a119f0019f671c967000719eb605ee65cdf4f15b5e97836d007b800,
0x9019f4f1977a6c465073a2a10081df8719f0019f5996732ab8ac6af67c0083e122f46f0d2107addf,
0x7ad7c7b8004f1977a6c465036a29eb08213604bd4cec85d9749a9c90020b5b56b8049e769d7248ef,
0x281553c8bab38006057c4e65f5dacd001e9b12c400036095eba097c87c0065de9b11945e83609685,
0x5fd39abeb2ac44200201279d3768923bdc97b93f87de8b118e759dd625ca108e12ce57b35e67ad7f,
0x968b7ac2084d812f533b21765d26ab34007ba1f7a13fb118e759dd0b5d3625b372ab4108b3b35e6,
0x1977a6c4650360968b7ad690820e82d6332ab86b55d5da6ab3c003f99f6b4424f1977a6c465036,
0x7acb30b0348a25a09ed2001ad6ceb4b40f7798b35fd39abeb2ac6d10017c8556332ab8575769aad0,
0x4f13f87de8b118e759dd0b5d37698975ed182d6d5a601248efb497c85578a509485aa737ecd000f7,
0xae0ca4c136ae96783e1277ebb2f5635e1ee87de84e8fe4fcc25611331cd54e5e65fecd00160b36cf,
0xd08fa088f000feb39ca2cce11d5814e555abaaf1be0fac5661d40079ad25e97f1d5c81d400b36ae,
0xb118e759dd179891d48f3dde6b48b35fd60ab939178005f2d08556332ab8abaaf6b6b1599df83e16,
0xb11940d8251ce8b7ac205a20e6061c4ceae6e5766b66a1d4feb385e00163574ca1d4007ba1f7a13f,
0x871d7720005f58752c8f0000272ec5011cc7398101000671c6b356c8049e769d7248ef1793c65de9,
0x5259f0019f6b66a57174452c867c007219f82d145b598805df4906f8419e67c005b1688049e1bdda,
0x5d147ab1a836d173e8d0728006088f23c005ccbd8748f67d5e71e684c974ab1a836ea345cfa1b4d0,
0xd4350008fb09732f59f875ca732689a9ad809684512357cca48c0057174452c873000579c79a132,
0x729705bd3b0d4005691d365ca001df5a13b67c005cd6d59e0156a841e97bb1e0c5a1a26b6c974e57,
0x76890240002f0d95252f5987ea25ca001705c96f35eb7ace8e4d1b374dd9289af3bd9f0003549d9f,
0x1e97bb08a35b6015789e74dda4caca24949679a63d1ca001ca49d6d59e847280071d5c2526a3bc3b,
0xff4289448c00581234190385d9d6a296522a0662bbae435241ca5ccfbb099f5ec350011d2f1ca,
0x5c9fb3ecfe59e0f2b8bd4e9cc0010640e17675a8a812335d9b741f56b66a571744752b34cd63f5ca,
0x3296f4ed704ddcc73ab1abebaaf2be3114550d827bac6851672f60f874004f147689ce001d07d5b9,
0xa1aa94642384c800c1e82325eb10314fc76639d69682d07230b1c006f9bd3faa3002b8515450016e,
0x3fd5e59256a8e02742055a99365a04b1dba35d3a460e55ea5fa1880b1c003f921345185e9a6a1681,
0x15ea8e5980a09742055a82b7399681162070ff8c0d10c901a084a83c23b20005f2b1855625e0f9,
0x448c0b340059cbd83ec90018760945abd76b1c8f52e15aeeb94e9ba3f9b87d2c83e5f55893b73ac8,
0x94872948007d1b84e2547f0b27598f93ad0000230d282b38006e9c074dd94e02d759b0af98e626c4,
0x812afae0caae939af2d1516cd608fe01652b26cd000c74e2be312d10014546d82b404983c23b3a82,
0x1f07920689b5000484fd6e8d055ded314b6558c5002b83294560ac9016d3000f941df55893bac596,
0xb5800b4eaf5dab1589643fd2b95ad4484c5608bd83c05b24ca6b96197e5a042d5000d6391007a65f,
0x74205ae93965a04af252b4652002d561cdb015003e8d53f9bab595c9a1613293ab26d7000ff464d0,
0x9800aed65ae66bb4010b60005796496ecd0017c85578b355eb5cfb4695c58a694eeb16b6afae0ca,
0xfb4695c9a9ad80a09742057396858a1285680b60ca57e5b9a0087682698262036d900028099de,
0xb253a6e8fe6e1f40ac1c1963fb7000586dab6c00571743e4ff464fa400d0464009aa686b95f3fada,
0x5504174d9d0ce71b780080a09741a21955ab740061c05b64db4666a6b602825d0815968116db6cca,
0x6e8fe595b87d2dd6b66a571743e4ff4852b578d695a5e7a5ea7b51865e040c56d4ddb28b16a4f93b,
0xb760f6b66a97d5c5d0f93fd214ad5e35a597a5ed461978117b08e89a14117782106233b7400b253a,
0x5855c5d25a3e4ff4ac1057a652e4fe455ae342577b5182eedd000cab78056097d4e9ba3f9b87d04a,
0xb46d3002524f1335dadcb751a5726a6b602741ce58a1523c05b6652002ddae6bb52d822f60f016db,
0x7d13e0f558bdb78003287d13e0f4e8bdb7400742056a6dc000fa402d6b5800ae0caae939b4ebc,
0x558668975744aedf844c24fdee812c65b6e0002b4308c2000b92f515968d0041e997adc6b6df,
0x7bdeb0dae2001619a25d5d12b3093f7ba045b53d68291b8602741a2b88006e5ad9781020011936e1,
0x57162856cd5f1077d5eb0dac46a55a2743a8266a6b6e2000f93fd5e59256b8182846e27c1f168181,
0x8309d398005716284a159a2cd8657c57deb3f836b11ab3c5a53dce69aa5c018109225a0d0e6002e2,
0x358e60016159e12588f957964975a5002e260c05584e63e55e5926897574464db7ad051f25e6b609,
0xa248186400015825f6157c5786052b7990535a0c000e669405609845f6157c578589813fd2b79905,
0x8316783e125e12b3093f7ba045b4238657c5f5eb78619002cea0a090d9e86e5adb10b697ade1e521,
0x57964b598436c057ad0559e0f0d20137a5d8256d3f876109e11080084a151ec7b000f93fd5e59256,
0x2060c001eba097c86400610db015e67ad0559d7a0da5da26c41d881978e6000e63287b5e1623e619,
0x67ade0007b5e1623e4ff57964b58e64ae0c309676960f4fdee8102386436b12dc6b65e1e6dda2521,
0x9a656b81746092b844c24fdee812e27c1f1681817bdeb0dae0001615b65d4f6e168291b880074205,
0x10a0c32ade6b6e3579649a65e57174466e036d83414051f16197442001077d59eb8c003e4ff57964,
0x3fa5a6d1d30ac8d000425bc057c58210800009c472ec50119c71981799eb5fde80d97f002afac6b2,
0x799810016fa8c0574205b797d82602b219365a04799eb416ce83d7a6989d1f2854725e234d41d940,
0x588f93fd5e592d639a56109635e405108001088d4ad81016c9314d67997cb5c42001825f4c5b54d6,
0x779da0b581002699a1ad824080e1d3769c024cf839800592cd9ad74465051f08d0007bb4d78abeb1,
0x7ac36b108d3e5077d6e3571a9568e6605e34e9a06b0f1669da0b5d66398d534e6001ba3e1e46d99a,
0x6398d53628001ba604f86d9d5779b02cc2c53e286260c0016758e1278c000157983a128557e5f145,
0x515f17aeaf0dab1b108d398f941df5b8d5c6a6287582d74ec84a47d7025c394e50020c2cd57b2000,
0x7a5edb71806e556b20007ad1e0d9e85e2126007d5153a5d1ae970e6001e3015845e60e84a155f97c,
0xae9454e1c074dd9af1807a2be6c02d758576258e44ac8001623e4ff5796435e564ad1d34cb83f4d6,
0x34cfdb5c00ae2ba51538701d3766bcaf9b00b5d66258eb111215ed5001843997c85578b22b1abeb8,
0x3f5ee810d308e190d9e8b10b73c5ab7ea6d2a0a9556e00011e5f2d5abd76ac5625bcf93fd2b476d4,
0x414d8b2000ae2ba4e6bcb46d1002af5dab1589a55bcf94e938701d94755e592d66c0c4958de4fcb8,
0x80cf968d6d80604579644fc349598e75a820c42d078228c2d7001bab200559e0f84978b5ed1b81e6,
0x17c5da155e1623e4ff35d1d4aed434cfdb8000612d16a005abde67a5ea7b56783e12ac57c67562,
0x80a0965a04b3ae6000ff35d1d4acd3454fd594d6959ed2dee5002afb82b1b8000479f25e21259ee4,
0x7c1807a19d794361080083cbfb99ad95c4f1e938a26be10dd9045d66258a6398f44ae7001d0816de,
0x87e04a0823b2000015f0601e8675e50d8e5000423950640ec885ed7b917cb82b8ae945af2e759c05,
0x514e559e0f2fec87a2c4602d75b601811974fd8e759dd0b4b3769890be2ab5c0050ec67bad700036,
0x588f9b59045796495ae77c4e5ba00059da55be0f9752bb21e834d153f4b71d93a9784fb9c00ae139,
0x4e9576ba5e138fd47cd3b9c000da1fb220483e821f48c97d3f6b8c2ad1384acc3ba40085ed7abeb1,
0x47ae45e2126e96739805398005f2155e2e86ead5abd76ac6b2588f9b59045796495ae7016e97a180,
0x1e30157983a128557e5f1457aeaf0dab1acac4235077d6e33b1a98a1dd6214dad2e70010640ee7,
0x47ee87c5676965db7476978e6001baba2e80010547cfd34d1f00182b2405ba4004e9576b84e97ae8,
0x16af59de384ab15e1625bcf9b59044811f37842002e73987bb4d78abeb1588f9b590457964706e9,
0xb5d06b55ba1080078c055e57e83ad7000e678de773ce5398004190385ee4b5d7c39800108e6612d1,
0x8bd6a25954b9c0023025812ea0026d8818c9b40003c4b7eee70020ea4830b900010aaeb4ed1514e6,
0x6deeb001623e4ffb5904579643451f9592b2e1a69f030baa82a22e712e0f082047ec531848e0ae2d,
0x6bd113d87334d4944400bad5c9a6681d808a4eeb000ffb58d12392b8b5a65a9d04ec968bc2b7d1fb,
0x74dd96282d7598f3c4b759656bb8000fc5383eed0013b7396a8b41c7d1fb2a2ec0013badede4d1bc,
0x705b2e14934cdfbbe931d8ed644cb8ce435aaf00002bb386523e3fbbc00ba580185069d4054ddc0,
0x34cdf1d8ed644cb8ce435aaf0002f059c056013a6e84a7d0fe6e2f00020fbb93a6e9063f9b87d259,
0x4d1bd6bdd54b9b632d0f32c000c43279431002f040ee94e9ba3f9b87d2591281c16e0f2e2ef52693,
0x4eae940d80bba0f0156732c00418feba53a6e1f49644a0705b83d37bbdb2a4c760c62c5a93badede,
0x564003294b521ae419821c9e50159d1b9e85ca0030159499a26793b43c007a2c465e04bc0f632dba,
0x7a1ed0d815795940aa8b9b5684eeb7446de679343b5af644f69041c7d1fb2a2f0001822e40595965,
0x7b687055940aa8b9b5684eeb7446de4d0ed6f5af645263da416781c7d1fb2a1110017259526958b7,
0x68adc7edb5bc8004eeb7b79346bef1000b8bb19e9c8107d1fb2a2f00020fa4c231daf0015805ede8,
0x8cd90741fb6d5b50017259526958b77a1ed0d837055e56502a9b6f03daf15a9688b68b0708c4b127,
0x7a1ed0d837055e56502a9b5b53daecb79bd49af067873966722a0107eca8002f15a9688b68b07025,
0x74d380b5d663db5001795fa0e444003ed0141a756e9c074dd94e02d021d6779b06c98f446f201580,
0x4440558e0e96d65425f6680b5b11976d4ee8b54f4deb4ad592ade335a8a80018f6c1dd8b4006e9c0,
0x11158c05bc000425f6680b56d6c43b9978b54f4deb4ad592ade335aaec000fb4051a3451a000a8,
0xda82088258c8187782d02e30a1831651edbcc00806040adda65c27779e906594a2af2000ff4691a,
0xa2c2506e8688848bd4005a96b942f60008f5ee15bcde80c6f48ca30061de0b6f50002108a85bd000,
0xbc81cbd4055c96596ef68c818755de0b40b8c0320c5e57a1ed25d9494e3f2590a67a006490ebc568,
0xa014f8cc300b9e8626c4894312ce593b459660006e1657d26b042f7000fb40506469b87d15c96660,
0xad2b5add6a8b9b1742de73a2e0000558e0e84af7425f63b9a08b5b6755de4dc2d76969661a364a4a,
0x2cced3dd762c262889192305a7d28b164a7069ea8c029068006acc99be256463308422a2cc90018e,
0x2981a5a627790360b1a3b114f8ae0c624b35da259882e5d29206800a00300b9e8b11973254f62625,
0x84a155f4f86d9d5779b00b5da4dc1a6e2f77d1817901089da39ac3653d64b12b365e2e0680042469,
0x425f66d5983b9388b4a7002f7565654e25696e6b5d010b91e87f0b742cf38b4a70013a6e9985e60e,
0x5a96653eb7aceb4ad41a002800c02e7a2c465e043241a53d6c59ab7aceb4ad4c900111bc212014a7,
0x7d18179227041a3648369ad4fb116465eb38ceb45aab5adc1a001091a4c95a48b22a0479233069a3,
0xc6f465e048cc1c061de8c02d2280029d3a6e9985e60e84a155f4f86d9d5779b00b5da4dc1abddb8,
0x71e68975205d0104852b978e429c005ed7d8548a0d9eba0987096ea8111b072f35d26022c007a2c4,
0x4ca689752035574040fd978e46b547524b840a1666ca70011a5726a96d62acef5949adb78c900160,
0x5aca7001de0b40b0b230888211228664800581c75b25d48131041ad978c9001e57ad763256071ca7,
0xbc43b904c9001ba6e1f441a5922c055c96529c360c9e8b11978101c3251a5726096d926d81890a33,
0x9a275022016a2272a2cd588a8002b32a0a8001ad0ee0989c00600b7016565959200018072325a93b,
0x3642084d492f0a7000d2360fd8b40046e278ac005c9bd34405a397b6f4004ad1d366270011a57269,
0x68fb404a74e959419c074d927a1ed0d9947ad762a16071d329a1748b51b8aeea345bda2d025b204,
0x5e836a1ac4145d663ad5000fb41959928006ead56f400abaaf582b14c8a80013c4cebbabaafae55e,
0xae1304dab0aead1acabcad542af936000a8ae2ba4e6d1516bc6f64a446f0855985f138799ebaf994,
0x3dd36002aeae2b0b4545ac6b277d6630a0f84944562f02f0fb4050234544001ee8116caded557aae,
0x759dd2cd893dc5f001364fd44578a8ae139b45456f54392af083a1517d7ca0030b118e759dd2cd89,
0x17c5f002aeabc8dac48d001635e4055e40084a6b04144002b84e54550ef083a1517d7ca0030b118e,
0x17984a155f1e67ad7a0dac4236b8ae939b45456f6bc4445f7b99865138a1abe145d6639980013f,
0x58982511f4015b85c938562be30a4a0019846ad5b464a66000abaaf572b1b3562b5400515bd92a4a,
0x57aaeae2b0aead1515bdac6b2af1649297917d11839447d005bb1b85c938562be30936000fb46906,
0xa0d687813e3b18856000ae2ba4e6d1516bc17d117b99401686a0c517596963937af85f000a74d998,
0x3e5077d6e3571a98a1d67742d0b1d3769584fd53ad1895a188a00ec0a1b398a09b480717c007b994,
0x4fd53ad1895a188a00ec0a1b398a09b4807234005e6128557c799eb5e836b105fabaafac6b25988d,
0x47ac85f198002147c4e5560003e5077d6e35895c8557c799eb5e836b11a98a1d67742d0b1d376958,
0x145d6144006e9b8319f4419f95f6c8b118e759dd0b5d3769886cdd792e0209e015b24a00180609e8,
0x30d6f210058c43d976ec929f16018240e4a000fb3f8ddbb0006b24a4e24a00036b21eb5f2c80018e,
0xade194d131771b36b5d30b5d6112895e9e6401765f25f1e502458d91100030ab4639d644d2b0b5d3,
0x8e01e7a8978c01e00201812d20d02f7941e20a1989630074277d0310a66788012208007ba045b023,
0x759dd44d843102d74dda624056cc412116f8c5140f65d38d384dcc75ac825b0235b619404344c4d2,
0xaf882002aeabeb1ac81eb555e2a0424681e0008d5996077e0f848fc5e2c87a2c41113f30ab463a4a,
0x5944e5e162ac6b0579927a036b21e584d9d0c2aa310008566b5f04e7acf70d989776c46384e00142,
0x601827a11e0daea864e3001aa6815a31c0050e946568ba642384d7a0c286b1051144004693685158,
0xb42526b44983deb8243414400169a27d1b84e1fc1518c31e2193989628b34485400214145a231e06,
0x5a1968115c145788384ea00307a165600051440046ce36f506485820145450c515ad709da33640ec,
0x580490018e2cdd614400108fb404c43e5077d6e3145628544e5f1657ac050d9e860042002b14eeb0,
0x10d38124000dac87961367430aa85400106608055944e5e11b48451b121fb220483d6c598494c25a,
0xaf08210849b4d06399bd108003ed01125bd851585944e5e0547a2c4600b72ed8e75a0699c2d2d1d3,
0x7596e0b5d3014497c44e578a8124003f113bb0846b2319743d138006618240c49002b832aba4e545,
0x7d04e3f9aeba25e4344113800345b840d575dcd4145043dec7138005816677e0f84ac85e2c44ad8e,
0x855784adbbb7aa9138007a2c40c4b6639d67755b0b5d36256e6ec05b79d081602621965aa048c01c,
0x5f2e0855045e11fb587c979ae73ce512400139f1138005856e9a12b5d0510004e0dac884deb0c17c,
0xd9eb8657c856ea5e2d613800ad0c21248d57964b56563fd1a144051398241903601e80dac883deb,
0x20400150055856e1456d9a13d465742087240d1e474b734d15310007ae1923082001826010315000,
0x1f0007c6115856e1456d9a2dc4f5195d2e2681204129147c8123a5e0f1da8c19a084f5675eaa057a,
0x708e968f743407b1c7c002dc6ecc5ba10648177b50d65f1e6314005856e1465d3147cba25e480e4,
0x2d8c42047c5e17496c7c002d62087c014c556dbbb79d08153182628535d6775885a8340b6338c191,
0xac6b21253f7ba041f16677e0f84978204fc110420015e2a0810008d57964b56563fd1a139e8b1031,
0x5816677c8183e123f114b21781115fb113f976b43098e759130b5d30f4848c43d00042abaaf078ca,
0x675ae85c7c001e8b1031639d6776310b5da625b1b79d081602825965aa04b4a305f01cb3a5a12400,
0x379ae6e91f97956134a800211b1849002b40f8490f8000da1fb21e5811eb9696d36c104f50640e5e,
0x3791f4157c232902a1ae1ba5e7a879652810780036c9d799055e99437a86482e1b7a09310004191d,
0xac6b260c055b83d2355e592d5958ff469619a25d5d1191f1e82d83e4fdee8116d2093d3110640d1d,
0x20ac40f43d0010447c3e002dcb79d0816a98a1d60a02c9883d0004207ab832ad107800abaaf078ca,
0x4157c5d83e6b6de74205b9a13809968103d4feb43098d75aa92c8300a1e8b12622d8b05543d0004e,
0x16c08ea754e1975d310b216064399882c001097d9ab108002355e592d5b36689a6563fd78b5876,
0x2060f848fcb2178112c44fd8e759ddad0c20b5d3769896cc2c80604b48345da190766206428a501d,
0x7e01e00001009bf711cbb14030119c7197f0785f32ab8abaafac6b20757557405074000f560599df,
0x109d6810bd0b5d37696c5b53d0b1b34c60b0781e0013e531d7685fe0b000795eb1b9763ce6a669ae,
0x7a5696528b138005b16d82c44001f83b9a34f4746759a7690b490a21c2018096c0f4007a2c463997,
0x984a408156871b90f40007836795eb5da6a6b43d6b84e86ac268ec6078002f444806041c19709696,
0x6598ba095685a2012c4b0021168d3db19a065ecfb08f1491e9b116c8049376862659940b42b77a8a,
0x8d81e00036795eb5da6a6b5ae7e0ee68d3d6819a769240b4a20a9d677a02638156d96c811e909462,
0xa2679d37f8886ae360b0000783d12ec463997109d68102d74dda5b16d0b1dc6ce02679fe685ab,
0x8128a189960821c12c0065c428116c5b54c4f5dc0b202781ad6cdd97fa6a6bd76431eb6680691c2c,
0x7abe0b1e9b11940d9eb5da6a6b44b6b83d13a1ab09a3b181e001f83b9a34f5a0669da490a28096c,
0x7a6c465036095eba2d76082139a9ad12dae0f6c21381e002045b2b74ed464d1d868dfe0b00059a0f,
0x84ae459ac4acd978116cadd3b4d1d877218289d36cc3d002b960ebbaf4055b95d9a15f07ab30b197,
0x6e66a5d9eb4140612c4b001097d9a017c005b54659a0f1c29337113470bc0e5558f45a7d05912c00,
0x1c2015b04b8087367a1c12c008116c5b54659a0f2f44b4c607809e52899e769fe6759a3cc62001ad,
0x7e5551647c001ad8083b769d785a1c2f062000055b95d9a15f17c6265de9b119409474a2d2408213,
0x6cd1c4f839204001c2015b06151966a4c629aa645d8be7ad050d806372c444d1caad970e5b97823d,
0x7cc81000629a9767ac364c6c465c82001ad9aa645d9eb414360d1e8805805b10b2568ca743374cdc,
0x5204b5f97560a139a0811c07c8056e3056c18a029a9bb5d9f20f400204825b20465ec41d10957dac,
0x12c00601115f98232a13962640d023184be2fe8ba6d29161bb5554637166a4c4b0003d5e4ca0794b,
0x555b3371296e9b454481002b34ed346cddc74ca21f00012d4b5e6bb78c7b84a5cae5f21f53a4a60c,
0x26a5d9e67ad940d9e8b1054601970f57e84d0b1f2589903408da0255662fa93a2e8c868580cdd3,
0x562146516f6753b1f19f096962340020511151e80d9eb5da2b9a9742040032948205755d22b47881,
0x6088160cca44501151867b48100081234ca5b9bb79dcf39481001113ed01418547a17b6f9ed0d9e5,
0x97e892f0d91f91355645165f41688d0003d614b000101619e65d9879a9065d0d740102458d923400,
0x37105485768ac4f5f65f3080060cca4e8b04048d6197b799e95d98765e6a4191d1f17413d6683d00,
0x6ea854197d31000309749a976799eb65036b11971f28659a0f08e855f51d0e47e4f9dc3080046d2b,
0x817dab1066e8c20007c5bdf16e1f9781d7679da9302d31400799eb65036b11971f1665be0f7c423,
0x3083d5e6125d1669a87c5d9977aec40d881000fb4057b308c45da6a5d11b230c565de9b1194a2e85,
0x7a6c465036095e5a2deba082084d7623e6a5d03d3ed0141a2d8adbe56035204002048d52ebbae53a,
0x419746eaac308008060465de9b11940d8257ae8223d035ee8459ab34ed34279d36cc8d0008181197,
0x6ea9385df10d1e56756da58c4002ce97e9313cdc484c4001977a6c4650360968b7ae820817623e6a,
0xa55540cdd328014b0e7a8be761608363ddd891892a8004ad05370c7001769a9744acc423d0341a27,
0x2a906475ba0e5f1ad8aa0017da157b45c7995cbe56cdc698f77e4cd645b82a8ef901f15ad37a70a1,
0xa4cbf1847095d375504374c9e334004e8c21f16683c23311e67ad940d8347a28ba4cc75d2689a806,
0x85dba6d1512a800aeeb9234aa608547a1060d9eb5da6a5d227335661f6b395d340ddd36ccaa0020f,
0x8104b000aa5ccddbb1066094b7c5bb4e8c2314aa001142a94852d82151e840d060d9e526dd3675b3,
0x4dcc32a9ab735b86ca392a8007bcf56e1f4295b0754aa000aa0f5749a976799eb650367a2c465c4b,
0x754a50010537113554ea169f4308005ccddbb106609875f53a799eb61836b11971f16683ecea4ce9,
0x1f16683c23b3a85a4c793a6574dcba30974294a16ad549d9bab0dd3a549a30c00a70f56e1f4295b0,
0xc35d9879a9034191d5d1862b9f44025a364bc44d553a8c3001e67ad94618367a10345ec45f597,
0x52c701f4005ec7da107d00257b29d30dc81002b72044b60cb03288d2a91430d3a6085440ded6184b,
0x7a6c465036095e5a2deba082084d7623e6a5d03d40d066187d8adbe5603512c003752b688811f548,
0xb42b75857938aa000ca5214b5b95f4ae27364dc2e502486666989b74cbe9cc8d0004b5b20181197,
0x7a6c465036095e5a2deb082135da6a5d11b236bbae4aa484dc4ad6f51d491bcaa001ba701d34e13a,
0x954c50003715e579547a20289314005beb31f13b4d2c26cdbc74d380b4a26e24c30c008060465ec2,
0x4ad21370e4000786e9c074dd94e13a0b5d6316b34ed34289af3bce300166315e82ee571ea8911480,
0xa147f674e66c9384dd4f6e16b639d67e63d0b5da75cc30022f8b16b55251200a274e57050e60011b,
0x159ba54456002bbae4c338d06391749a26a9d976799eb6503601ac465c7c59a0f08c34715d4a2687,
0x3294857c5f158003ed012a96cadcc33294852d6e57e685d11b390c78ac722e5e59999d26dd3851b3,
0x74db06cd5131c00af95230c0016858984aa000560f5749a26a5d9eb0dac465e045b2b71f16684963,
0x5b16dadc7c59a0f08c34a2e932a8c74a4dc4b5552f0c7000bf9906ba306e3ce9b6e8c3639d67742d,
0x519345b6016cdd3278ef0020fa4c70398002f4b9994e40003d5766a5d9e67ad940d8727a2c465e04,
0x3294852eb9af4c74515f9a1743911e89d00650e659ab33bd6c80604a287084d97082c431c00add3b,
0x16c806040d1e565deb7a6c45d9940966aa2a84a0974080354ada27e4816e13aba5034187a3bc00,
0x74dd60b52d002cb17acc17800072ef4900080604725b87d1f90add3769b375d3e47c0040d0638d12
]

private def ch_4_1 : List Nat := [
0x3e8c7000565ccc7aed6778e0fae514594efadd12b253a47d6d4dd2d1e05e158006e1b27e6396cddb,
0x83c9d40d064762d2f1e97a9ed65c6e125566e89d000bd31deb4149da4cdc470bc3095627400354db,
0x811fd65da87a4c5000ca57e685d0c265e045b09d274007a6c40d9eb31d0341a2d308005b53d51966,
0x6e1f47acc22b2f25d974988ef00103418a3701d36e82d759384e8c52fe571ea89116552893b7396c,
0xf4005cc5e78c1e3285e00114276bb59d6583eb9314bd4e8ef5b5374b4781785e00201811c90d197,
0x3e8dc47c009aa765d9a8798ef0003d078ca5d17984a6a9716604176969eb0d834806c45b197adc7c,
0x38d6c811977a5a834a744217444cfd370e3002b738d123bd7447cd544cfa3f4dc38c007990534913,
0x7b5004191d2f0d95545a7d0ea558bb2de6638c0044cfa3f4dc44c007a4d2421133f4dc44800aeeb9,
0x1f197b09126f9743bc3d002045b2b71f07c000e33295f9a17447d1265e045b2b71f16683d13348d5,
0x12c00852746b04b001ad6e43d77d5c1f26a65d76b11eb0d83d0004b014561783d3ed0138d6e3296f,
0x68da8799e97a9ed5d9976ae046756c502b780a074d090678a274de284084222316ca03a78541bea4,
0x2c8585547c00106700a31780057e685d11f4491365e043556c419ae85e0b68c56001df572b39a04b,
0x5d27428c0081d31795eb355135d27468da867537b19e96d0df3823f071f496a616e0232f02693a88,
0x38e1782da3158006d1ba8ed562b4e3000ca28d978116c80a07678a274dda8585e1f07c001e9449a8,
0x47d1244d97810d23556c7a9ed401064760281d31230d9289d3a09161b5495987e83e891e6572ec14,
0x28de67a9ed65e0461c545b1064e9316ea1768d9d6ae96a802384c30a904b000051f16e57c569a174,
0x5b07c00186799e97a9ed61d97810544196c4e8ae4c5ba96a1708da367696158003ed0112c5660d86,
0x490bb001032f4db3553a42197382043d56d111b6755376c0a30018361c5640c5600036b119781131,
0x7a5126a0d25d275420db314005b16d112022edd30ec669a8c55d0c72ec00179c02f4db4ea936e1f4,
0xae55faee682757431cc2419978116c5b44480a07199d31a1d66d08853066000ca59e0f28cbb81197,
0xadcc5002b957ebb0b1977a6c465036095e5a2deba082084d760d6db274001f1eb5d85601573450c5,
0x2ec44000a274c8821231210003f8786e9c074dd94e13a0b5d66c10c3c4576d6c47f997811885b134,
0x31444806040d1977ade95d8a36a0d29d50836c440016c5b444ade024dd346c88481d97b10367ad76,
0x2d0ae7be6159e1202e891100061d7d7ae1b280a3001e9b11860d9037ad872740001573274ca59e0f,
0xf44b199df572b39a04460cca275978116cade0281d34678a274de27a088758544e8a340d065edba,
0x4da1078a167a2142f0546aea412c006cdb174dd9211af3d09a795ea0d9e8504560007c159eb12c00,
0x5b13b81d9e2ec00842162f0b8994a300214b0ac668c6600183274ca65e045b2b74ed3415a0712d9e,
0x371492fa7d9b0b931c001f1e528cbb65de9b119434825a2d083f42084cdc51d4966cbc408c500204,
0xadd3b15934158003ed01314c78116cadd3b159343140065de9b11946a0d28b425a2d083f50608213,
0x739491bcdc001c04e13a74dd96c02d758f115c57002b74ed346cdb174dd92109a6bcf431c008116c,
0x309940d825794fea2deba082084d760d5ba31d6c80457ae6bb371fd68d3d27da0768f124c9f001a2,
0xa2e82082130d5ba15eb9aecdc4ed466799b5b6013d09e76892110005b0dc804dc001b9159977a6c4,
0x5e4753280560c4b00044579c74ca68acd7412c053157327c7c28de57acbb5d9977a6c430994094fe,
0x780065de9b11940968b0820e5e4ca0798377d68015695b94627c00579c74ca6828d742ed97b12e4,
0x5e5e384966ace10861341cc94212c4a4a80108cf5a6064ddb207800ae41e5756eaeddf9a2b357c2c,
0x5d197b12e45e4753280560c1e0004b27e045b2b780a076781e60cb0614ca25179a481e00005078ca,
0x12c00579c74ca68acd740b2e4b1197158a32ec44001791d4ca015750b0001101e0f55e4ca68acc56,
0x1b8119f1511715a65a08cbcaa075002b95d6bbaf54852ec13057e84c8277eb351934b02b5afabf,
0x252b5221d6776802c9f91d49f7c5816e94f3e1b01d4005c5e35a5094dcb43e18a6c27008cbcaa09f,
0x59ab3861342517121088776805a60b4ddc06c9b03b89f0004b32979446128553a5997dace1086134,
0x7683b138008116cade0281d9e289d3768750149fae55d5babb9a14857dfe669a03c475000ca5e612,
0x52e681d04e12d6c804704255f6b1f311000ade0212c4b000055b95f17cf113870805ae5b1f88099a,
0x8128a082131f62b35d02a88bc12c001103d1d5977a6c4650360968b7ac2083a135d9790b0ca9a948,
0xd9e56519d26dd37ae176d1766ba6a5717412eb7808c189e2b39966acd464d2c0ad6bf12c005b201,
0x95dc074c3713800376273353a310750028e66e16840bc13800ae6bbaf54852ec1151827a1ed40d06,
0xa088f1f903a257b1880065de9b119409682a2c8f0821340d06208625ed7413966a10758ad6f39d58,
0x7c795eb13a0481d9e85862840732f1e883ec49686d150df4e84a4057ba3aa56504e0016683c23,
0xa3e8c5f46d40d06a69c085d9d6554faa0e81880083e5a128103ed016e0465eea499cb4229065f462,
0x23c909d66a40d066743b74dc0a8073002072eca2251e274de88408875854154b24e9f9188232f06f,
0x1f1e5acca34d19e66cf4621997484e0004e77d5cacd34ad473810621380065ec40d825795eba0976,
0x3284e5b20465de9b11940d825a2e820816884d7d40d7ba116637210858bc12c00ade021395e71d32,
0x1896f1cd966895a4bd2b1d1a05d26e1380085a1c2f073000dc842162f0620015e4c8a33704e0004b,
0x650250828b08000208735d19b75dda4ad02278d9a4c620016c811977a6c465025a2c205a213139c8,
0x8d18a5ae444a9911a0007d1f92b475000d94ad5b5d0aaba4c0556062b4687d24e6e068001977a6c4,
0x926199c261368855458134000c2881a298a4cdf2492b56d74ba4c040674819b84e18c6c84088484,
0x178bc1f8751a1e8b10df4ad5b5d2e92e5011b84d20878b304d001c06e23f4e16b6c8848d0820001c,
0xb184d0019e66cf46658874868001665be0f1355e4c84d00114594620820481c23678a274ddaa0a16,
0x4d06885a102f20f84e5a59c2081010070fb40607594a2789d37a05599cb70c4b84ea708c0756e16b,
0x810ad0401c3ed019d2072edf9594a2789d37a210156672dc314ea306e16bb18550007c795eb136b3,
0x6e13a0ec0081cbb289e22109474de8840752f06fa306d3ca0a700fe6e1b24e06e0020f84e5a59c20,
0x71ddf572b34d0551b997081e9b11940d8257968b7ae821a176840759a8352f83b74dc09b05e3f8b9,
0x450208115f81c239a19ea09748592b1f8d937e9813800acd464d2c0ad6bfaf84d000ca13ab78084d,
0xb10341c194095ebb0a8b5dada5a1741cd2b6883b002b78084d599df83c7c795eb1395e4c84e00062,
0x1d07042d273ed9d23614015bb23e2b12c0012c050eeb95babbaf54852ec11396c8060465c2084de9,
0x5d96c372012044b3284e014354d967975653f85713c1e0008f40d061f4a70d55813800ae6bb5214b,
0x76a690203500160078440edad6e43d579c74ca68acc565d197082137a6c465036095e5a2deba08c7,
0x976e60d1eb0d43b94906475c074c7e02289978790ec00822c685cdb3807fa603b0015a4ad2a5d093,
0x145614f6685d119aa43d84e5a0c1e80702b0c6300ec000d0707ac4936d1d2a0b80f400329675be0f,
0x7a0b32d95512c00701063f9594e84a6e1f4110009a25a5d11916818aa6250b83d000055b43b6956e,
0x40d0635c4e00183274ca8a1d62c84b61d03419865ecd77b686474b61facea16ad2304b001eb3dc36,
0x5f44e0d40059c5517800ba4547a1034184e0d9e55692a26dda24c56001f14e84a6e9f43f9b815400,
0x6899365a0459233959916403b12c353294852c381c2139683d7682b0d400aeeb91585e83e5db9835,
0x779910b5358c1ed0c43d00182151e840d06138367959d26dd385db36d1ba5443b002de74205825ce,
0x476e912c003294852c3b01451585a27ec3d1c2010705a8c99107c188943d00213994208123307018,
0x7325766de52e9e80d84b001a2341fb7a5ea65e042589a072301580051dce341fb799182b8d335d3a,
0x65de9340d63f44b002048cc5a6441f062251880013972b74fe15800591653f91512c564ad4913add,
0x2a3139f16086f001977a6c40d8257ae8223c4e4752b34cd63f46e0016783c4b978564ada27ec62,
0xa19931cc00689357eded128544e84b0003daeeb912c051ba336446f4ada24d5fb7b46283c541543d,
0x8e84b0004b1cd47524751c5e57ac9a1b5d35d8db7b444728440011d471871d400592e1978101e5fb,
0x689931d44b61d825f4f74ea85378fe11a56978b81e5491100040d065ed8637a817b62a0cdd36cc86,
0x36cfe414de12c0027597812333a5914dc4413987798f74d4de470fe350440004483c6208c1f7d1fb,
0x2048cc627d0e96441f1d50637a2a2fd3a6eac685c78002e936d3a7ad05784de6e0fe1d40013972,
0x97a5d2e0105564d2a4199ec78002bbae4440156783c7865de9b10c20d8fe7acdb40da885dba15c44,
0x5919b51c7d001977a6c4309940d825794fea2deb378db3f503474d06a2176e9fd7e99666d4759256,
0x7d1b80d4004191d379053f4d31f60f994732e1491cc001881f7ee2a2fc496e9562e0ba7a2560d9e5,
0x5d1190f444329830144b58478812333a5914f47336deb415e12848e918998b2306c5b20b5de54418,
0x59ccaa35619a26157c103fa5c6b8440015e9a5adb79d073962b343d000f93fd1a5796a0d5ad6e669,
0x13cb49adef594443ec7800005110fb1987332ad85bc780016e57ed99a2695d9ad7ae0901c730016d,
0x596d8835449adb38e80a208001514baed7dae5064e9ba13df19ad65204001e183150ca4e97d419ba,
0xb12287582d2c82874c781cc440145452ebb156b90d4003ec81014823296e57c73836696b4730016f,
0x1cc004191d479ba34d3a3f454359ed1cc000d55c5a03d41df5b8d96811a27396283a12856800c1e8,
0x9a55c5d0ff4ac6e810737c5f00ec73000735f6e94e85583dba08cfe486826e1f435836965182297b,
0x464d1cc00b74ae97dfb5d9a679884001034191d47ae534d3a4544f5965e20800b7a021e0006b5b9,
0x7953a211760e51c158001cd2b59e0f08c825f6e9a093a0dac4210fe48565358e195a5e4617ba248a,
0x158003e5f5b8d3b78162838201b80057a69571743fc6e81073a8c4e1bd72159cc8757dba4fe97d9b,
0xaf54852ec1135649765697adf041034751e7ecd3699157b4b71580015ab9aed4852c3b0ec0032856,
0x48008f1e1b1a0374e829c4640484c1022004800b74ae979fb591a64edea66c6f002b95b851586bb,
0x4e86f3f921594d6959e67a5ea7b51865e040c56d2308e4dc12949b86c9f4269d3bbe3f8bd9d05271,
0x2d9550ec000ec05158ca59e0f04aa3139cc5be1dba6b366de5ab1347a8367a020504120012b20ae9,
0x200459543b0021768ec66a1977a440000db799eb414360d1e8804d637ac45b4fe65d651d5f49585a,
0x66d644ec4c0000512d6783c3b40d06474de414fd34c406e9c074d3a4e02d758bf95e661e8b8a2549,
0x618367a0d63791c3f8d4295ab28671550ba281552cc5a9343b00103419867a9ed1513a2b84f7ee5e,
0x65036b1197810e94f546285649465e20079a184c000ca0ec9d65e043a537132e936d3a799eb41594,
0xb11946a036ba9e59ee8b66c197593e9358d158002e256999642e9e8acc3774d346cc4e000db799eb,
0x131034191d100de6e9053f4d313955525649765e041f47ee5a164a915a048cce96447d0480065de9,
0x254303c6c4245da8a1d60b43500035adc786b5b91b95e9a55c5d1193fd1a0483bae583aec0512d61,
0x7bc4b001e43e1a3629370ec0078cca575619a15e57cf941df5b8c6e68968659ce811628396da013d,
0xb72280d4006b5b99a5fb464e94dc3f8e9b3635d39342d0fc0041df5b8e286a44c001d67743b6e8b4,
0x2ea6613800735ef6ac3f0003501583614ca5e6d783a121eee44e820812c41284b1315e0fede74205,
0x96e606b40d826625d8077ac64002de7420580993739649ac792028616400689a64edea66c56000b6,
0x51027536226200c92c0c0000f7d00d9ac0a1063a104003cd0b244ce5686f0014852c6b1ac009a668,
0x5a1a27396283a12856800c2c4131d67742d2c82874dda1904198976799eb65006a0e4801ed298589,
0x524567ec5a106335aab74ed346cd4174dea2684e00191061de8942d7682e104003e5077d6e31b95c,
0x9a57413964b866b1e697a199413800acc4e138005703d9a4786b43d000596b6695d119a4ae47a04e,
0x2e0ed3c1552cc73002a9b583084c621b8007d2546e0640005f7d93d68c590020e84820810596b5b9,
0x2e0d2554ed3c0b31b80084e5808c2f0a288894580bc000c0b5a7d562e075001b8980a60a10ba7cd2,
0x61f40c9e93c1b87acd2355fc3cd9a68d3d0d4001901c09dde8c0310c9e87b46e1cc2f0c075a7d0b,
0x84e5808c3409a88aa4177782f05c000c46c7a1091d06c0003560c055ba0d1646e2c85c759de8c228,
0x7420582602021da659a27396a811648ce56644355214b0e06c8c01c170175f80517d6e8346403000,
0x4800004026fdc472ec500c04671c65fc1d4f133abaaf078120315e0f4ff139790b0ca9a6686b6de,
0x3294852d751b2699a2300201e000a7445f156d6f0bc00014123281a5be0d078005756e9a6684b076,
0x6edae4b12e1d838001cf79ce50d4007420582602659a27396a59233959916410d3d8b85545d0782f,
0xd4125b92e0f92c0f1da160260f604a2997651e90f40008c5aa2e887ed930d9e84f8216c62c0f400,
0x8195a6804e0003d5e42f96cb8571040f4003294852d751b17e60a0e84e699a258588ff410b855438,
0x61de0b45d001d1819a01700051d649583d0144e329480495d5b92e9a5ae746066803d000a75bdd1,
0x669d27682d325de1cc00592cd959621b0ff175977a6c4698361d1e58010b6746e00204072f68ce30,
0x9dcf75717698875000ca5214b5756e17e69171ae1906eacd3b68a006810b675e50d872b10f865e04,
0x592cd5115c5d1197ec3e689a923a3e9342d1cc00acd3b8b9a25a94f7ee3363dd60400f644410a0b3,
0x5d1197ec3eb91a223ac48f9a90b64d1d400014735e4a783a12856c274606b185c81169a0030b1075,
0xadde8bc18051d9905af1e800689a6799e97b4d337d80494763b591692431e40083acd510208115c,
0x1f5977a6c4651a60968b9f2730ddd31f400810797ee7c0707a5aa338c0187782d1f4004fa3e6c42d,
0x839e9b102c650259628bbc8197781c0623206400592561d5790b1625214b9a6683fd045f86c84cb8,
0xae65b7c53a0400f5f5659dd095a0b429a809883010576b10b34a4410014852d7e1b2632000065c20,
0x783d1cc7d4eda25a9fb066048cc1c061de0b6301055c0b2129dc1007800202bb5e4a74460e84a15,
0xb11940ddd3a2e73208006999b7a87d0015c0b2123fc3d591447eda666dea1cc00159fb9dc100f400,
0x77458000361d1eb498df210007a6c4340740ddd33c1098c014059dd624608c6be6c54c0580065de9,
0x791ae21800a6c8663abe531b18bc27778a6160c32cc58001dd8c5b06c54c218003b43e160c36258e,
0x600f342c9568086232305a821a2d69160580002b0ce8c2300074dda050581600034cd07988800035,
0x588ca5214b200ff412b93057e60a132e2bd9607d7ee7cbc82408c8222058059085a86221000211e8,
0x98e58234b8bc82408c5820908058625a824002120f43d002639f0b8234000663323000592cd95979,
0x104006896a06633810187781c0b4418c03d000ff4107d221fb0f5793294852c80ae4c15f98284ebd,
0x69255d677a8018d693b93722463000ca5204130482001d37642d325de1340032948ae6c1af44d,
0x96df10820403d7d4e9655c44d42489b0d4f18c6776863000f84a039988a6291de224005d8397ac39,
0x58863002b318c63000739a484acc2418dfb1599e428240003dadd34ad482aed7929d1183a12856b9,
0x58005e42c3294852c809a660ae4c15f98284ef2af48d08c1c162c4058375aa30058005726918ecd,
0xbc820960730008b982f20981c8c032796a025c24000246ddf4964633fd041f48805a125101059277,
0x61de0b5da8c01b5214b25de5151e80d81b000a756165958310c824795ed0a59488a8b06c1b00204,
0x5f682228360880041a96b0c3649aa425034a788400054609e8a58360a4007aa81650240016a5a232,
0xad6b9562145c965958246754f08a328b191061d50c896bc5eb428f634cdf3c08b000225ac294e884,
0x5eeb5ae558850245c9656765653cb8088f68c9af7541806c00b356223c00acc8213534aeca75edb1,
0x5ad9509dde8c032795eb2597648ea02e53a2c6229884802e8602c0006eb71e13b22c824d149aeca7,
0x5a0b40c4327a28b4e82384d590c2a002c004d90f08800522bb29d65ae614b09c581ac695944021da,
0x23e699a073acc1c1341b0157208a14b09c581ac6170087696b6554802c2777a30aed654ee53ae656,
0xca5214b3058289d1e08800015724acd9799eb0d9e8b11c365e04ae56caeeb74ec8206c00571c7,
0x2d1a411604ca685d11b06c2752c2260947478d902c0029d7b561725952b958d97ad1e0d97d22827,
0x7b036120004988425023a82a40d827001604c9c79a1045d1c18b5e67a9ed400d951d494586d08800,
0x60d86274ca799ea7b4a7649878513a6ad9d68d3712172594279593b0c56a8ca30061de0b4270003f,
0x199724d8ca6b906bda32061de0b5da8c0484f65368dff67999428f666de52600b00097265e512000,
0x1d8db644f709c0080dc03fa3f5c82d77af606232088003ed0102c224695c23e691ceb30704d09c05,
0x6006d000055856d3296783c22198bd4e8ae3f97209c27001034184070066000bd4e8ae196f6a4e32,
0xba5874e9eb128ae2b05b83c360d1e83f937a4c5a8901320e2f0c656964462080040d06618ae7b53a,
0xca4eae920c0071c822080060c6d3293aba46d0015c23e699a073acc1c1342760c9d329978b86d,
0xb1090001df5b14622c0057882411c12b8835856e9a1740f8de465003e93236117341492e0bc99484,
0x5babb4f48b41ee324092126db5d83a7ac3a0002065a0e4ed62248001c8bd84deb08176b6e081d0e0,
0x58a351256cb8c84000843f1f7570730716d0e8ca20c7b2b962126e35cd6c9403a0013b73849002b9,
0x3f1f7570730716d212b95856eb6ebb9a17622debb8c3601ac49244c7582d21000328667656784988,
0x100845788222d741ce699a01c5802774dd90b5de062325a8788d6416bc270003e378d84008b000ec,
0x329601993a4e1d359e0fbb42d021d68043a0e675bb9a87b484002098ddb77ee4d6343a0003a40d06,
0x15e2115c71e699a1ae328664e93874eed0b4087583ab79b77ee3a9358d198004108b5d2699a1ae,
0x7dd5c0196077e5aacc49371d774ab76213401800b8c4958a1259cca586db9a25a5d9eb0183492006,
0xb5da1c5993d884001d07edb719800581df96ab3124dc75dd2add884d04000103418406e8663b0fc,
0x76a7eb0d97081e99b9a8668f519c005d1190f8de23c005708f22c001259eb790a6dc5666de593549,
0x156783c67806040203476997081eb7a6c49b8db095a36a298a0a031fc933d4250016d4de0319dd3,
0x61d7d65e04799eb651a6618360fd675b60f4de9cb98a1388b4b0dd66de9563a4d66d4d8988709400,
0x65de67a9ed5d99b602754e9a3675a72ad375518c6856a68a238cceb645904346700083ba5ba0949d,
0xd1e565d9d7a55a6986700203b199d795970dac40940023e699a0773282540c67014060180027586,
0x1f59b7967556c360d1e8806ee5b4250e40019dba701d34e9380b40875aed0e83a002170956d80604,
0x221a65d1157b4b70e400329675be0f974395d1190f92b1d88869a5e455ed13cb74e839002690e839,
0x52c547a1ed0d874795a666c9b675da1461721a695d12b6ecd1824f124c3a000050e561694519a14b,
0x6755a689a6551e95b60465c39001ba701d34e89b151e87b457698d156857001f10d467002b9aed48,
0x5bd5b6887d6993e7a5ed6c5976a6040c64db3a2f0b5d370857001030e43a3297b0919b15e1719da7,
0xba5675be0f6e95b689a61e1e96dd976a6049f9d39342d1fc006094baed7dae48317a0f6eae67c5b7,
0x34c20811eb5b5e10e400198845908b9591a410ff704b80183915c051fd616965a52cbd0180032883,
0x52d7b5f68515c00014393ed1b06c1b001730e51e89cd33e839000bd52ebb59eb997483595ba456ac,
0x5f6b920c5e6ea5dab0460820445423220d345de65ed94a145e0010146cd9799eb479940d20160823,
0x704bc0f9491fde606cd840503378da3e917220060001b478571781b000d934cfa1fc00608da52ebb,
0x5d12b0e47f83e657ad672e14a5207209c0020904704ae1b40509c1b001f40196071d329a25a41174,
0x8c8656441807e938945a07c00ae561aee6852d5c5d0e4410ff14515220390016071d325ce6841120,
0x9a073acc775b44d7021709422000270e4ca20c7b59e0f2b8fe5c920571629a473acc1c5b44dbd822,
0x595927a2567b436794b814a729f04374c20812eb0e4009a4732356d13420702c685c270015c22e69,
0x10c005d1190f91e454765d992149e8979ed8c4367944374c1526c2a9b6e705400acc5609d740f915,
0x85c2509400220395916f95a5d054730716d10e1709415001c074dd90b5de6c0188c96a1e23593daf,
0x2fc53054255beb351d49b78712e0c8796599b2b466db7082045402716919054004ad741cc1c5b443,
0x5400acc2509400806041c213080270001c5b45a518c35aa32644f065e2e094003293a4e16783e12,
0x22410ff056b95856e146bbaf6682214852d744651509c2559256974b77a0100d9e59799d6ba17,
0x7d1e1fd492e0bc994220008360ab952ebb07c000141f40d062b815581c75ce68411744ad1e1fc15,
0x34cc326dd3454856d0978c16aadc4159256978600420f530706c62f09400581c74ca6841174704ae,
0x601c8c96a1e235905af09c00ae5ae0eabbaf6697414852d74465bb09c547a03e4792b0705a0d9e5,
0xae4244e99d151ed652845b4230a4290014852d9d794547a0360e400700250940074dd90b42b77a01,
0x1c4090000e0262002400411c10a40040d062b829701ae9a55c410ff094250006785c39aed7b59e0f,
0x485978b8625aab74ed346c40995a591180900031228218bd7b04c14296242857632e951a0099e672,
0x9c256081f52c4a2b8ac83ebb5f4feae6e60a55c22e699a073acc2316ecea0937a4c367a05a1dac4,
0x7304eb9586bb79148669d2768c97782d0500032979446124e84a04c006094b5e47b0380001815,
0x7e2967580795e80d81f0002a795ea0903669847b124d67a2807c005708b9a668acc147d06621014,
0x755de6043eb92926282d76ac453c2e2cd898941f002b95d6bb9a14852d610d5e46059a681da0b5d6,
0x1859a749da6282d778182316a1e2416edaf53014001f41988407cca5e51178e0eb353a790675d1b6,
0x3291178d3a19dba050005d6699a07707c003e0143fc1f04eb95d6bb9a0735214b5841c5f83584de4,
0xb913ab103f6e1ba3b83b755b607c0078cca5855d9a014000090500578cca5855d9a0090000e0501f,
0x606b73b9e44d1b6756b56294f0240001822054150001f0181b06c000500560d85328137d1794447b,
0x50006094b5e57d854130001b025604ca68acc150502c838050817e8100e5d53a7c56c04df46e1ba,
0xa0a88499691fa91a999706c003e01219de40e19a76ade02209054005b8124b812001a21f478079b7,
0x9a668960150f1da098220d1e566c1e6de051e16a65a048cc17644170028c66c1e825b7088000d874,
0x5b96aadc4122d0406de860021a2e9b5a41b001f4198845908b959043fcb80502f3294852d755fa13,
0x22c630f53b088003fc88079d0234161607ab116a0de30058001e5a665de9078006b83c768678c026,
0x1c416002b95d6bbaf6699a0801cd4852c1c5fa1398e5808c1b05422410ff0581e5b9d019dbb05400,
0x84a1519d444e81003d64595090595c5c42256d472246ab0e804dd6905400410ff9dc561254966de5,
0xcdaf1158a3d1099fcd104400510105967742468794950909ca857b05c0005c27054ca069794460e,
0x4d017968232f1491fde67ad941f0982809ca2db18bd69a6d375ec24a18689dc4f0281174dd9758f8,
0x524102f25a04c0004c15581c74ca68412b35d02c5d60e848cab92927a01a0817e810674e96cadd3b,
0x5559e2ce4d05000581c74ca68412b35d02c5760e848ca06820811c55b2b74ed34271e57ac681fe77,
0x400f0adda590160995c9a2625d8077ac07001f4198845908bb356f959043fd74834b80503e6dc4e,
0x768147fda06690b3e0480540012456679993d014000ca0697983a12855c5172035a6800c2c405144,
0x4c07ae55d5babb9a54852c5c17dae048157d066191a26dc7801c001cc6e072f60648c174187782d,
0x48007d066191b86ddfcb7a051e20968d6a658087693d8cd9a6410e02000746c2b19a30440004405,
0x4f4486810b0480012414679995250a3d87179496050005908b958ff0c9e5259eb94cd5120f042ce0,
0x66d9469a538f8971b19042d0d1a47655ad633d10140afa1a2211c08001a36693d05400048147fda3,
0x5756e9a6686b8081cc1cbda3206591061de1742d768123e128056000516422e563fcb80c831795ed,
0x6ae1e9bc230c4122253b5aa338c0187782d04800b0cb477937061692328b08412000050453632859,
0x150b5d68a205935b7054008c23e5a8150007db70756dc1400027071440400f591650590957171,
0x856e47a13a082045f6c40fc127d0662116422e56410ff0fad60c4b823814056de679b75564d2cc08,
0x4c07001835f8ca29d7d0fc17968232f1491fde665186a2e9b5a4120000860d853297929d1183a12,
0x315e024070180b0180001c08581c74ca68412b35d02c83a1285692b9020812c45b2b74ed3404805,
0x3f1f75704077c73acc495b1d774ab76213401c00004026fdc472ec500c04671c65fc1d4f133abaaf,
0x416532a5c6ba7868da84f5ea6740800001009bf711cbb14030119c7197f0753c4ceaeabc0c018ec,
0x775e65f5885da75535a3685370200001411021f46e1fc68da87a44c6a5ab77636621a15340800144,
0x5bd3e5352264165bde339ad6b13c0a4dcf88dda12461e08c34a5809000fb4040860c9d618ca131a9,
0x48000040c018ec7dc0741d88635dd02c0060d855f8caa4ae44e97db104c6a5d67744b0b5d376988,
0x256440240002009014111096b04813071440416532a5c4f5ae24642020007d1fc6e013001a16ae36,
0xaeeb90257e5f53a1bd7ba0d94799769880f7d00d9ac0a13e3a3e0c62455a02400015714895a5ac91,
0x20093ed01204055ac0a3293da35ac12269419ae02000aed655beb99ad5a4dc0a172316c80a0006b,
0x3b0fc7dd5c01d07b8c4924a0458a0e84a1502d3e5a1a264280536330c1e8b104c7582d0a1d376a49,
0xae5c04e8f8604cc6c14e0280059c441ac0900001009bf711cbb14030119c7197f0753c4ceae03006,
0x58a0e8480b4f968a00307a2c4131d67742d0a1d3020090140a1514b156bbae4090006b0397eaec67,
0x4e87b12c0a00001009bf711cbb14030119c7197f0753c4ceae030063b0fc7dd5c01d07b8c4924a04,
0xab80c018fc7dd5c01d07b8c4924a0458a0e8480b4f968a00307a2c4131d60a0080244401583150ca,
0x4f968a0030b104c02009029835f8ca4e87b78c4b03400004026fdc472ec500c04671c65fc1d4f133,
0x3293d57c91254f100400004026fdc472ec500c04671c65fc1d4f133030063f1f701ee3125628380b,
0x4cc0c018fc7dc0741ee3124928116283a1202d3e5a2800c2c4131d60b5da020090281f0340559d6d,
0x1009bf711cbb14030119c7197f0753c
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 967 68 0x8000000000000d00000000002afe00000000000ffc00010090000002400800012000010100000140011580114000880000081010800000008091405017020010e56100000000000004000000000000000000a0000000a00200a0000008880000022000080888080000000082e010390fe4f208008000008200008200008000000051000010051001050055100000000501400510005004101001c200043010000000000000000040000000000000000100020001020000001000000000010011000000020802000000020000451455535600041040aa0aaa01041040aaa5810400410c040c4532000000000008200000000000a000a0000155ad160280cd01de02ac02080002095555555000b2c900921dd5dddd9c082080082199199981802082082095555555544040044b0cb2c22c908900822077645ed088880089450001018011659659659600012bbabbbbaabb800000000000000000000000000002000002000000000000000000002000000000800000000000800000000002c000020000924b2cb2cb2810c00202022cb081155555001dd511c91115555555554049800101145c0180000d59150000001c00000014155514154110010401011004c18088115101000dd5950015d18080015500003ffebddef9fe0bf0a0341f
      ((0, Nat.shiftLeft 1 123) :: (0, Nat.shiftLeft 1 126) :: F_0) chunks_4 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 126 (fun hT_126_0 => (split_var 133 (fun hT_133_0 => (split_var 127 (fun hT_127_0 => checkRef_sound leaf_0_ok a hT_127_0) (fun hF_127_1 => checkRef_sound leaf_1_ok a hF_127_1) hT_133_0)) (fun hF_133_2 => checkRef_sound leaf_2_ok a hF_133_2) hT_126_0)) (fun hF_126_3 => (split_var 123 (fun hT_123_3 => checkRef_sound leaf_3_ok a hT_123_3) (fun hF_123_4 => checkRef_sound leaf_4_ok a hF_123_4) hF_126_3)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
