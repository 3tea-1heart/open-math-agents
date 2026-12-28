import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H4`.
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((746529, 21, 26, 34, 73), [(127, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x2c1b0ae34bd814286b2551c5c8d85b17ea591c001946210a4611c1aee3002cfb46e2002d2b4ee1,
0x254f8551ab7c641000da5844c4bd978c40c036154bc007b293042126ce418c40a8c4007668a5952f,
0x16d5b101b90009040c7b2935b41d7ea3a1d1ae594f8551cd799f368a41001e85b5018e9915953a,
0x79654e8265b2993f83147000629844e927622e7001946056f4eae60010a906e4904007a1ec032e5,
0x85506000a81166aa4c4c05600204e51252f002a26e4d76d8ab976674bd1c5de4185a3a65181b99e5,
0x74dd70b02e7f1fe6f42a9bae1b896ab42e55b6e74718f5d2674bce4595d98e9975dd06206930300d,
0x1b96d8fb9040065181b99e843d3a5b11c00119475c0340e06edd07497c8060481d834591a5ead4,
0x49d7eba1fa9cdae63a85ae99f4700004c15a6a6a0b9d2149bb4cae8001fa801ae125f843a7355273,
0x470005f17d4c27300201812070b1fe60c2a45a6756db54710a40575905e77b9f06909d204a37a6e4,
0x47130b9d1c0017d60e07a14005e9895d1d375db8340e06ca165d9779ce0481d1c0b1fe5242ab8e6e,
0x49d8ab8d1a4dd8bba0005e98975d306e183808d06ca165dcda22d25b7517499352dae30028546989,
0x795e96d65b015a11fa74a9ce40919aa4ee9001764057564537b7400496dd45d264d4b64d40061187,
0x9b2ae6d4e42465b0629409293a699a21e7432c05795b208a17ba800340e06c9735aa179b2ae08816,
0x142595a000ba97632cdc6ed6a916ae582eb0c4fe44191ba800b75945e137bac00ba48d3c9735aa6a,
0x5253162cb345114001155a2ea5252e62d2e001922d0cb372456c9735a26c79da1691e9088208e19e,
0x9da9c669a0259659962c08a176c8c86d66c07972745316454f67c3da3931002b7399ab666894c400,
0xbb0f3435944b8005ed7249eec001b265e0fba8007827659405a5d490016f3cd7b5a6aea9c050c424,
0x215f980180071fc7f9be2a6058612e5f18c370e03c96d5d9e47a1ec701a1451315259aba8c86d66c,
0xb8dd375db8381735a97c812070b1fe60c2aa8a67905b5470004691e60e0281d351608b74cd436814,
0x75e10859b865dd956a0606c8b7f8198001504e6cac5b59052e002d24a92a002db472dcba12e5e989,
0x85597a3c8d39c9196c7ca520a09198a4cc966d49001d375e102b9fe6e1972ae8f35c6c4c4005e9d3,
0x748e46ed6091eed000711bcd2ba000234e72465b1f29482824a4d9b669eea3166b8c0035c6c70443,
0x4a005241c7f9be1a2e3bb68f7646c5815aa32b18296604dee8d99b662124b80065e128559a0280d,
0x369b25cd6a4babfb02c2611855b10f4b800b32ceb412a4b91a4798380a0722d7c4c41408a6c85db5,
0x646e300202a3c1465eea9b21104a0004ec0002bfb0149001846156f4453100171795e85b56e32cdc,
0x1814617ce657e449180c17c005e18149eed00202b00146e26c8441280197071fc9d005b000044501,
0x698db481e25645f001b2b02ed446e36458b5d8caa8d274820f85e136e877089bb7debb0929c59909,
0xb8c116066c49d2012c4a5d4fe9180017ccb340ec6e0878026d04a02819b5bb55a321113a99a6458b,
0x764451dc1a8015d3905f0006c704432b6096859b17c5f001d375c0b7f1b8014d097db28597604e00,
0x17d7c81e965fd8032ee3469b2bb5778585f0013060296a4a4617d1e4c977700d06c9bbba9d283e13,
0x918149b1b504a000701a7f0059d19a390c85807ebaa5b5d81d74a476ec5f001d397c0b7f00591800,
0x4b8004b8e1374f55b9e47a1ec5cd6aa6d31b0949b32ceb412a17d8763527629306018ba48f460602,
0x4458b63920a84df6b9fa7fc8c6acd2b00006118749d8a4c18b5f6076052e40d02642740016e60296,
0xbb9d7859b86c8d0bb800b011a4c1745fe96a497c381b821e009b41280aed444f363aee0017d81eed,
0x40e74002ccb3ad04aa74bb8cb37103b8db29ce075b9e85beed4ba16469779d0005b5767a131b0ac1,
0xb0949b3273806ce4591ab42d25e9d756a106e1977645f001846156c43eee00274526c24c5e85b56e,
0x39e6266952766ef002e45b19443e74002ccb66da4711c0018617d6b9d171a15e85b56e32cdc6caee,
0x6c9735aa165daefb916c9d16f5de104a59760e027665f06dfc1c5573faf0001e87b29b02dfc0c805,
0x35d291dbbbcc00b1ac5b1800b651eb6adbb713522cd4ab9bebc8000c8313faf1001d375db8340e0,
0x5b16f65178796c808ac6b1c893f957bcdd99ddc06e1af78260159441a06c35c560019784a156680a,
0x7a1eca6e925bc320c6f139cf8551ab7359967df608a1704d75b2237b1996b1e112187942856002e4,
0x54a6c985b5049f90c4f8551ab7d9ea7359f1e40032cdc6c9735a97c9b1b5049f98001c7f1fe159e4,
0x83e171e4221e4005a56a3ce37000771e5af7e9ff071fc6b0313e1546adf67a9cd67c79000e076573,
0x341c06bdfa7fc1c069fc6b0050c83134ce43e26b669546ad527a9cd7819fb95f685022158006caea,
0x678cf094005b57686ef4001665625e9dc00b66dab6edc4d535000565b576791e87b2925be37a6c79,
0x159803688b495359def437274791e85cd6a7c26ca6c127e6006b41c7f0d7014757066575825745a4,
0x840fe65d577642500014159803688b49535712777c1eeb90a37956f15800bc17a4a68560e0281c14,
0x472bf526c2b0d84095894a68560e0281c5674dd797c1b7f1b8340e06c9735aa165daefb916c5bc71,
0x84197765529726201e5a1598f5f50c40d2924c93000e1ac1b97061e479556c1fa3501c7f15815800,
0x751c001530e1f249548706361f5bc74a580751c001d375db8340e06c9aa5cd6a85976bbee45bde5,
0x4a57d8060481e5c09952bcdd9701b86bdfa9801c7f2f1a64060dd1c479351b15b8d9f21f5bc74a58,
0x35158239d64943b69299888c93f62a679d0744350746496260054139aa9a062010911c0018f40d77,
0x16db916c32cdc5bde56c9aa5cd6a08a17470e1376b05ddc14a51e601c46c1fa7fc1c7f1ac6b6f1,
0x7e9ff7a81c7f1ac551560c8f8bd4006252960292bbdc17111ebc000825a179d2558488800d420eef,
0x761bfbdc00050791e40060292bbdc1bd51e4d5b9620887ea009b6c86bc12b18d0a0eeabd8006c1c3,
0x36ef648929622c8b1ac7bdcd06e1af7ea63070c27f15177431664e6bc0006ca0f6587981959751ea,
0x7e9ff98c1c21859231fc6b152a54d20c8e456d54669e3751a678c00384ddbc1113d6e3645735d8ca,
0x3317678db2ba87985c22bd9faa0daf1e400308592310c349af7fd546add47d99fbd800340ea6e1af,
0x89af7e9ff071fc6b031390d21815494de267de3001224a5895d111639883ccdf36ec8646c6b1d03,
0x701b86bdfa7fe68071fc6b02b0c831390d2669546ade078ae567e147d822788006caea83e1776477,
0x5be37a6ef01e57da59807898f381af7e9ff071fc6b03234c790011140d8e5d8f336d739715278cd0,
0x5aa73646c0a59034c17f470006258f4a4dc5f53580592bd15b24c00afd49b0ac361093471e47a1ec,
0x601c1a4aef78c00444f5b8d6a7893062d8049e92622ef479c178c005fd7ca59e2000934458e3ccdb,
0x70132781bc74ae547000b0ac178c93471d7445b8638d036db26461640d7647000384dd78d894a51e,
0x11c44637638f336d739ce0164696331035f97f5d930455355695bbd1eb621b39e60f658eaba9d9,
0x5d9e375e166e1b2341e3002ed80a070517d9cd294c0e05d17f7026ca4aa44c812801b36f01a84de3,
0x9b2924c8128001c1681a9a8d1295d2862e52940075db8340e06c96a9ce16a59776012994c0033103,
0x81c145f26c4c0128013560088a491c000934716f78e53bb60281c145f673489294c0dc381745fdc0,
0x1294798070692bbde3000f55cd1c74dd7b95d26e0d06c9bb859325ddc14a6ef6029247000bb602,
0x5dcf55cd6a472e3789304553560292bbc88801c16e5d74ca6d70012818d056aea764a50016f4711c,
0x62e53002e4b8d894a51eb75357045a8021685e09089e9685e75855e3511c001e47a0a5384dd78d89,
0x4d58c7045a80115ac2095be535e1d375db857a3569dd956a0606c197fadd00161578d4578004dd27,
0x7a59e741f46ec0cbaa0281827a702c7f82a9b97c4555a766478ada3bc00006c197faea001894a51e,
0x4a000581c2205a9aa9a4c828749bbbc00074dd7859b85dd1ea19c12b46c16a00ac15e79e35685a4,
0xac1c1479776e5d785c2247000bc1294c1775f20785aedbc0004d580bc178bb60281e53051779b217,
0x4312947a6e1b2f0002175dd294793556df2704d18cdbc7480da4e22206dd000e13751cb76f05bde5,
0x2956d32cdc6c9735a91c24e738060481d03b8ef0bb56f7942708add24c0074dd78582c7f9b85dc2a,
0x1850c769c8686084f59f4f400705b94ca6d9a1c06edd06d8977659d3965418461001ce79da147000,
0xbe0006359036ef7001d7859b86c8d0bd0005b590864db54654000cb371b26355a85cdb37c227a51c,
0x775dd0013562ef848139478b35f201812072b46c566449b82c7f82a2cc003d111636f90018862d27,
0x89e991132701bb741d96763f4f89f27c007045a8011c57a44000d03b1c06e1c54ca09169fa699ae,
0xbb4b3002f9644db3298d24ee3b45764aaf42cd224a5306217c806c89715ab1ac4b05517a9dd6ca17,
0xbd2ed80a070517c9b115b5812802d50708e169fcb84d44cae26d9c0826e9ba4004a5305dd7c81ef4,
0x3d57327cb34d580ba51e94c5a912007a5875e1d375c93baa026e18109cd04e69c6c97cbc09f00177,
0x4a5306e1d75d26dbb578809b504a0049cd36288d24ed2b44b30020481eed75ef06e1b2340b3000e1,
0xb56f49715bb853db8a54b0ac12cc006458e36efb0018762927be800444f363ae9000b39cd7d38122,
0x686684fa4018d3d000e06e26d9a1b5258d34dc0027cb3bed1161efa4dd154c2d65d1774d57d80604,
0x471c1430d16e1bc74a2003654001745ded5bd2d64def76355a32cdb6c96c79217470221850c769b8,
0xcdfa7fdea9801c234c121dfc550d3acaa9559b5050e3a25a21e098aaa934701d749bc26000791ec,
0x11746edeb7d17000b549adeb7d1f4b4b72d4002d94a4b4b52d400398446667e720003450b881c8,
0x261c11b11c79de99a026a75171751f4b4b717400b7ede498622d85d528de388b9174005815d34d1b,
0x9009e15400739e769098002044dc62001356017d8060481ed356d3d4792b9516c36d8d370e06e1d7,
0x130b6000dc381c06e1329b5b534c4b23600124128195b14a6a154e5261c1345da6cda485d3e089e9,
0x5b1e4470b6431b97066d9a1326d5b60b4519a84b130f917400701b84ca6d9a0526d5b60b4969a8f9,
0x7066d9a1326d82d144d49a84c2dc00bed1161187b452a175224a5305d177bd0559cd8d8060436d5b,
0xb56d65f2d78065c569517a9dd6ca17089e991132701bb741d96753eb60b7001224c17c80604a89b9,
0x2d5f46c80c340ec861c06e19e744504526d021b504a063215a20223960302dc00620b74d58bb4d18,
0xbe59136cca6356924ee3b45764aaf42dd2947935704ad16a447ea007a517826b05782279c9885e14,
0x2e57d8060756c277ca1e70422346336f1d2036938888137800385c116a007c95e2e400174e13d573,
0x342176c91f001765dd0349800bb56f795f209c22704d16ce17b757640d1f001164d4e20012947935,
0xba530611902cef840855002735f53015493b9d2d002d11552a154008060756d1fbb5325bde570022,
0xae93e26855000b31745d000cc40debbddb324e17b44224aad356ad5b58b63410c18461000dc18855,
0x1545d331037ac61bddb34c093446172dad1638227a4d04310a4a8db705c956932821d96edd067da0,
0x6b9c57e8ea069aa84e586f01d20648068008219f665967d8c73a9546aa5a18400b392d8060447d5b,
0x1f6f75fdb34461763988089e936cdfb201ab12c6b1d24bd9fa681af7641a0016c7b20f78a9201061,
0x44587bdd8d62afa708cb36e795b1e47b1b26a99f6660f85d96088c77daba550069681a000cc40deb,
0xb20cb36e08b19b26aac485d6c791ec08a0fa599f665f66580431e5a5509a0017c8065c56d5206afb,
0x62ef8089e936cdf9e56c7b19f83d99658c7185ae6adff18400186ba01861002fb6011161ef7635c2,
0x61370e0ba5b86bdc26426336dea544610001a4853b5f6019715b268cc40debbddb34461763988,
0x23557485241897f2583aa70240bc6574a9d321a06c9e085c227956fbb602052ea05a6aa0a5b06062,
0x85db23b1b37c95b8057d5f13b15400bb6c481ec65f1212d800370e0701b86bdfa7fe60071fc6b0d3,
0xac0203215e5a65996cd8170910c521aa17c81207098c700174156bf5247918578b20622d96f79422,
0x8252d001d8751bf47c005e2c82d96f795e80896c85db2340ec6e1af7e9ff11db39b41c239fc6b1f2,
0x4f400545ea47d2d85c227a5356e5c99b50a6d9af7e8d423937002096853ea9c374d4006c8ec6cda6,
0x704e7f06068263391af55dd9528006e66d98db66bcd43410a23a006c9ae0cc12819ea8455965a03,
0x279fa744c26723e278005a5379717b4f60952a176c8d06e1af98d37000227a51c6855e7e6004f9ac,
0xafd491e4c7be588646c836cca636e34dd27b117b806c6b1e5c49159549ea47d2d85c227a5a0765af,
0x609704c121b5ad1b56d331c0049af4154e1374f55cc9eb389f2dd6f794b90893285dc06c8d015400,
0x8001531c008060481d5b0b1fe6082a4c2d699ed56d6e1906e27c9704b400385b913a0057aea809f2,
0x1f481962930d4344107d001b56b1f97ee5dbaa020a92d002ce31d744b6735f4d64c1b560a029b2ea,
0x4dc000544c80100baa0212d82484bf00170b09e57a16cb0d0f6218eb20d8b1ac72fc8980a063a027,
0x4b4c5359b26a973859765dcdd331375c2c27a1845b07d43cdb63855000bf9b2417ad5b8057d5f13b,
0x54c2a7ae679047d001375c2c27a1845b07d43cdb6387d002d938adab6edc1557974dd76e0c7afd49,
0x44617639c32c422ae89a0017974dd74b5b8314d66c9aa5ce165d977374cc1f5225f60481e5c0b1fe,
0x489254d17d80607971530e09a381af7e9ff235ac34c9a0015a9289abb56f26800268cc40debbddb3,
0x340ec6e1af171d198064268005d09a1857818ac82d96f7942285db2340ec6e1af6ce637c95318400,
0x85c22795e9686096e5b07e9ff9801c7f1ad350972daf970d8b644bcad855001785bec82d8b6001b2,
0x7a5a6088ec8f1aa1f06d666588848018400156ccafd491f5261e6f4184e1374f55cc9e489256009a,
0x746601789e001c06bdfa7fdd507087235fe6b0e4245a3a689909e6e8b02a1f400545ea70d1f82535,
0x179d15441e97061000619726b27861001b96b660350972f000826b0685e90142209aaea661725c1e,
0x70990636b427800be588be19136cca63569b8c7d428be7e9ff071fc2f209685e909a9d185d785a39,
0x87c9e00122494e24d180568616049ebb56f929663515558df97fe5d049b0a80610023a8756fbe14b,
0x209ac1f25a561579f9800d80704e7f1561c4318f2a8285a17d5c26acd56b9bf9ae2650d52029c0,
0x238883529a6d892425a30fe8b969ac248005855e7e6003525b6b1b62481d74a8b6eda342629594c7,
0x4dd5a92a3257a0002a5b8501d4dc00490c79295259492801356b16299137000e468e8ba0c124d400,
0x6bdfa7fe600708e7f1ac258d4391b69b40e4f66b5486e7565868c914914a0006f1c6e83e18d4f400,
0x490c731c009726d549b6928d45855d0013731d7f9296539da30fe5a6b28b6d8d423a004d4c7001c0,
0xa68ec002ed5e16f795e809c260896c85c9e6e5b33b1aa5295d039375fcc756a4a8f55e2025b31c00,
0x801356b162990920001c220927fab2194277a414391a06f67f248000cc427ea6050c886edd20bc1d,
0x221ac258e42669a2441d749246e9a37aa7f56414ac892000d0429aa725ea545593b21f5696549092,
0x6ba6b308006bdfa7fe600708e7f1ac25aae014319acf8545ab7a937001b9249c06bdfa7fd439801c,
0xa76175441e97092001373410a3b21f5495a5952430a004d5ac58a64308000708e220c27f2aeaa405,
0xc7be588644db3298db8d365fd6924ab0a898b3084e7ea006bd5e429e7471e96b85e74426089ea,
0x4a17c8060481c61249d375e160b1fe6e44e8002a8255e79c98471e9179d10999ea74c90784999c61,
0x398346665a82dac550143e2890c9fc04a00070c2002b05bee4be6e362191788db5097b62ea224800,
0x20530028b3e99714e1596c0a0761414c00b92f9b8d0a7b29b62191789c936d427a97b8060456564,
0x14e0057a3065ddea0d65224fe14c000708e7f1fe352f16da999b41e741d1039bb50c5914dac7fe5a,
0x39da31ac0057aea04a3090d976ee8fa2d436b1fb1ae5d3546719c008060481c2660542b2ecab1ac7,
0x795e80896d5b2176cc535f1425ed81808d8226c519df9801ac0708e7f0d4559b68f24ea2ca155d40,
0x31cec5097c810963f93d55a6b939524dc006057b81cec000d8ba1569ae4e548c7000d06a8c25e16f,
0x7fe60071fc6b137b92f97a1eca6d88644050c54336cca9ace6111d26e9517a94a001785bde85b56c,
0x249b9705d7528d01adaa488e2309b07e9ff5e16f7a01c7f0bc8116d5b17c31d423b061001c06bdfa,
0x812076c1ff972680b4977f1ac54838191d13e5de0c99da663f0986b000e1374f55dc615aac2b0d84,
0x5f1425ed81808d8049f9801ac0708e7f0f95595793892002019715b54a307799724800489253897d,
0x81a1165ddea0d5a1ac000708e7f0310c8f941dac0d65a25c005e16f795e80896d5b1035de176cc92,
0x40deb36de256e015097d5faa4248006d86b24ae44450a7b29bbed8e724cc821b3664977ea000cc12,
0x494e25f65c54df2739eb5bda1792e41ac00249785bdf256e015f57ca954260492002e444588bed8e,
0x71fa769b0308005a95275497b916d4dd035dcbc001eca6d9a0c8e425c00340e0431aa5a86b24922,
0x60602ba1fc06c07000c2a16744896e3080040d6e489253897d812079702654c38a669d7caf17f1a1,
0x85c2231c0075e63980bc2f000431b975e6d1ac6b00194a16745e9d35de3a54a5c9897c01d4e9697b,
0x249f274e3a56e0654aea06df97f2626b1574f4070006b6cdc06bdfa7fcd1071fc6b1b92f13700216,
0x74d785354263acb362ca226c6b1c920002cba9fc7e6f1556993949d248005d0c201d035b97731d37,
0x3094d5e1d38782c7f1fe5995b54ef10a925a666427555395370018e70eb4308007c96656d25a8092,
0x3425a6a9370016f795e85b56c32daa01d37a16744a56e01c0040d6e4a4de5f5808060481c2660492,
0x7fc1c7f1ac2f03225c159fc6b002855c5295d17a74c0b7f0050c4329895277097669ac7fd076bc34,
0x5f58b805425d61b56ce254cbc6bcbe43007001fa9ac1c7f0052f0005d1885098b5faa41adc06bdfa,
0x7e9ff5b5e8071fc6b16f34e370ca9b1ac005a98f01ee47a1eca6d3744531bed8e40cdb37de21ad29,
0x43d4d5b972379295f65c54d51879f25e1ea4ddff6bdae6c1124dc006b1ad6ad0e4dc0001ce0371af,
0x57400379295f6018120709982605425e1d38782c7f1fe5995b54ef10a925a6664275ad3954a0018e,
0x69800539426214a001223897d54e5c4dc004dcde4a4db3b97d8060481d6a099815289224800bb96e,
0x7a9576c64e750007265c545527aa4e6c5c90017d5ed7c539c9001f24dd5b8057da95825297b604db,
0x43d7731db3345b975e6d6d9c9365d45f57b53982808127e5ac439ab551ea538008125c9a1510b5fc,
0x3b8d9638ec43d7731db3345b975e6d5e1b650982808127e6006b01c7f10e55d54939dd000ca36d8e,
0x55ef3755c0905de714007b4cd715c5000c76ccd16e5d79b5786d8128001c239fc3e55755a4e7d400,
0x4a6c714006b1f55dccc43db3715d397c1b7f2e871400088149b0128001c7f156714a1500a2390c8,
0x775c581d82605426217875d0f6e577344c76cc920017d5f1225297b6060236089b15c57e6ea74c14,
0xbaa02359ac7ee5d0a9c50014e80a5fba81b7e5fc1c4721bdac3e1a6001826054a53800249746994e,
0x724d97d5fc7f41c7e9ac6bcd6248001c95798951939ea6c5f5001b96cdb6319dd0026c055fa801af,
0x526c984127e4726b26b359af7240074df57f01b7240057492a15295d17a74da6328db6390f5dcc7,
0x358226d9ac7e5fd3241280a0655c8109e3da4d9a724007c93756e018197d5eea5609426c5ea545c9,
0x35a6a1c957701af729d550cc6a04a7749a7290e988c00329025dcc7725b3710d1389b9729d79b687,
0x756812359a6a53fa4d051fe0623e260017850982b2e02b288a052c79b0896d8127e600399ac071fc,
0x7e9ac6bcd6898001c95797e6260827898d66b1f97ee5abaa066f46d56dd5415da6a505001c06bdfa,
0x4fc4e224d1398ff23d7796cc711cc6001c46e5dd6d8e231a16841c65dce933830414c6001fc7f41c,
0x18dd13219d31800b0d86a95c488d05001d375e5f715824a2c261970794c67c93756d618188abaa00,
0x63d743b8d9638ec8987255cc65e14249d8c60a025bde5228149b0127e5ac359c06bdd599505490a2,
0x8cc0075db9714ee366261ca5f60928b09865c169ac223001054a1865c16aac1c50017c60a0741400,
0x65e39000ee366263b07255d279396f5a5e57a151088c75ba6b8f6b06bdb06cdb935a80779c76a4c9,
0x606023882231cd8051b3226c58e55693a3c55ca139d40288c6001fc7f65e072006b02d578c59e230,
0x490a218dd13219d8cc005c16d7a223000c6384dd5de235e233415c54a142711cab0ac361970794ec,
0x80a3e7e5ac358d38cde97008a55d24755a090000ba9d3050129b23e000d634dc06bc8a1c95775665,
0x24031a61b09364a17874d824160297c1b7f0d91c8c60016f5b1e898400648dd63d7489a234a182,
0x985293798c711f2716263baf1560ec5a6ae5097d54d72970c60018f715c5001286312946acfb3678,
0x808d819df9800896b01c239fcb14d4559b693a3ca2d57284e7501a314c00654c69e2c26197088de5,
0x4fdc5000ef3d9771d23a9ad5219c00384ddac1c4729c1718de389b95ddd731d78088535f1423b181,
0x79ca39e400711b9388d76d9c53f8d855cec8e9425dd7236a6c131c50007197d81508675ca6c12ac5,
0x60d225844c79ca3281eea9a995dd9a31e3a9f1520b2629fc1e741bb2800055cbd2e23a38977584cf,
0x368a35844ca299784224079c5000c78ea3c0381e745521fe6b9600871400716ae9e4e73f87197c27,
0x35db671e679741f715578e9dcbcd7765c1e33cda28d61890a0000fe4f55619d72b2ac6b1dc55dccf,
0x5693fa0c4a65cd8855720ce623e86f28000bc4a06317c8060481d22a882c099fe605c66e6990aacb,
0xbc9c41ceae714005e9d375ca07f1fd0701b7ea02819ac6bd8160c2c811229797c13142369778e952,
0x2f155a7738af27f88b07200350859dc00712ae22e77494a32ca51500a19dc0074e5f06dfc7faf1,
0x650a04a583632027157808814508ec36089b16777f25e0701b7e82d1a5afa3d4365dbb8561802853,
0x39cfe6b09c0c471a666b5a5af1d0673e9b96aebe1a400b0ac36196f9846b795e85b4cb371aa5a853,
0x5c5e57a21d0996e5495a55cef9712439cfe5c89c4d9690c6991a400b993a7961d099525695799124,
0x6b1a31c5569adaf1d0fa6aca05b92213a00a0eea280007a1ef5bca0001945e9d375c2c7f1fe0a869,
0x6d8d423a004d4a0001d98ca3d68c0a492142000da4dc5001d375e3a0b1fe5495a55c2a9912439cfe,
0x56965279246e5352800028178bb56f795e809c260896e4889e6e5ca7155a55d2439c3f68e5a6b28b,
0x28000802830653500069384dd5dca07f1fd0702c7ea0074dac6bd78bb56f795e809c260896e71522,
0x4d920bb5d375d885d63a0b1fc7f93a5495a5942ab3e5c490e7992cd5c9a345ae89adaf4d44e134f6,
0x374da4eab55c5c46e5dd8751635d5a5944c71d243928a68dc5000cb371aa63d7c8060481d8128261,
0x9adaf315356ec159fe770017160de8875165b9525696536ab599124131dd6b28a391a37bc006498c,
0x826e5749a19e5659ddc5001dc681241f4d06ed482b4438522508e790015256a5c991245c9ac682e8,
0x749bb2a80055889831a466eac09c26a4ebd681244f0802864d934007154bb3ecd7bce1375b95b9e4,
0x3a24d440963410c6a86c1b40f1f26a490187419d03c002a8d238c7f1b6581b4002a8488015096c1d,
0x4d920bb5d375d885d6160b1fe0aa6e7158f5d14b97267b3d6b549ddb3696875dc5b9717ad5b45966,
0x25000b3ecd1b5115e97174dd77a21d0b1fe5b1520a936971755d2167bcaa00185621361b40098581,
0x440159fdc06ecd0250007e9356bd10001885d57252e1637d6c791b78219fae826ae0942568aaf9dd,
0x791ec55a9668169490d21f554342646a804969dd001525696597264491ac3909c68c944d96cb95d2,
0x1dc775885d54b5b1e4b9696749a05a52437c7d6dcd0821bb67d462b0428522508ddc0013693d6c,
0x6e61f1080d749436ec940015b4dd37001d9755c07700074dd70b1fe0aa6e77152971741849460c94,
0x391a92027296004010002a8945e8614458ebed74620df971365496c791ec771a04907d3410c4ddeb,
0x33c04b113a254d2551e667de909a9d079d10f5fa13533b14040016c791eca5a2e68196490ea301aa,
0xa8d79b9c76da5d99c3d874045c4040015a595243928a68c3d001dc775885d5723da166dc0e6ce08,
0x375165e97175c4c875b935dc76d83d3a80003c946498f632b5368dd7117a74dd74582c7f9b913161,
0x5e97174dd78742c7f952569650aa5c991245d1726b1ef4d8e48419668e90774006498f63278ad4da,
0x971915b9e41b152a8e68771b76810a4907d7740036cdf644dd5aec075ea16ddef0006d2a911328db,
0x5495a5965c490e75c9a337d10134aa00103b8def0017f3a9dd4691e60d116158b4d9ef63972374e1,
0x7f9100544e9fce1701717a10a5b1364cc4d4cc007bd835c5e84696c2a97a74dd74d97e8742c7f920,
0x385725b9e47a13668569a6cbc6be791388ea2cd46dabbae4264cc0080283050120f679001d375c2c,
0x9e1161b5339f8dd5c57a874aa0016e5de1a9f8005495a5965c9c92439da32703f969ac4cd7a3d0dd,
0x8129c090aa0006d5e9113318c69d169d44e7740074e1d031330017c8060481ddd32d016a8aa63d8c,
0x6bdfa7fdac34d57235dc491a36803a790c8a756e675d118e6008e218a533776784691e118e894966,
0x5f20181207970944ddfc549eb0702d7ea686bc336e64c250009e1384e000b3ecd2a8dc898e05fdc0,
0x741d16ec6389e1f029f8001b9139fa801af5790a7e1b777400445ef185885fd8ebed74ba53636cdf,
0x97151776689b42d7e124a0a1f6bcc37e9dd0000a89dbb145d29a80d0bc4ca4cd407600126820019d,
0x4088d491a3681e43216c7193a7ad7b805373cc005f18f80604374e16497732d01869915b0f44d972,
0x72a8b9e5b6238d43cc00898e055daf7fcd36b1dd001dc774dc380f3649af7e9ff374cc6b18e5d0d3,
0x2518c488f37757c63d5280604374e19715a59592490cb404e76a99168c3f3d25a5c9ac4d969a89b9,
0x991ac391a30fc65440159fdc0341aa6edd2b941da4e58031e5038c704e9a5fd015b1754d9f80017a,
0x63d2236ae1584c0b89f039ecd7188033e586a46e9ca82001dd5f1528060481e5c569650b1fe0a924,
0x50dbb74a310ba31000cb4063a6a9755dd365b1e4085d1675241f2827be4960d225855b36a870018c,
0x550e69ca315de16a29a06853e8c4007a426a741e26dd0af1bb6fd43a28003684c586899319666442,
0x2500093dea6c5b78d10a1f524674637464f0013652d88a28005a6a26e4d76f9b6976675ca4f55951,
0x428946319248aa2369b9719c4130c0584d733e72491b66919da2624658040009460d22b8631b8acd,
0x88533010005f201812070b1fc7f82a9ba875fc04328db93d565465c991745c9ac551363e169258d0,
0x18e60138239d629885a74cccc5e894000f374dd7010e0701af7e9ff6b0d32352468cc8675d108e29,
0x4e240018c64922b86e2b34945f18f81cdd5eae687624000e0701af7e9ff6b0d32352468cc8675d1,
0x8197c0523e7e600898e06b01c701af34e6a50c8d491a3322298859d7441d0a1c811063a69568f260,
0x5f2018c58c280040028a5be1d5e861929744de310017f8928a9856f7961d5e8225e061929744de01
]

private def ch_0_1 : List Nat := [
0x585664587a00293884808900068037a74ea0018c281165fd922517c806043a89400138b5004890dc,
0x56d16598e83fe4d3a8005eaed5bde57a02609c225b8dd5d25c3a9241f6324304302a240347a3a248,
0x7f96f5c40f0a9364826e3a8dd5de167140f0016ba596e330ea6cdb98d10c1f52467463744ea001eb,
0x675d074463980238a6214cc0d5e13650e615bc44854cd1007a0017c8060481d811e9d375e1d0b1fc,
0x1b02c7fa6e0a8940006d2500f9f9035c57a8740f0017f03c0f000e0701af7e9ff6b0d32352468cc8,
0x74d78bb54d614040002c0a9fe3a8001b10c6bc7d259ff491ac68ce41f4005b92e7a16b5bce1bb5d3,
0x9e11a47983251031e8005fd90ad00f00004b3caab347a5f20481c0f9e11a47983251035fc7d9b8ea,
0x6bdfa7fdac34cbb23524680b00eabc714005f18d8120703c7a9f87d40cdd63d33001715ea1d1f400,
0xde3dae8224cc00b3ecd4ccca1f6784698340d2e6456bbe47d0027e1f5033758f1f4003722638190,
0x9716c4e9204cd244f8c14305e9a0647463f170c7170006e45e745ce6785e001af305fa3040068cb0,
0x85d1675241f28230400171835e9228e9775d5275b24956d613685c00103185915dd744dceb8ea1a,
0x40c04002ed9856f794cd089a86662130400328df1718f3057a374f46445c001d78e9775d5275b1e4,
0x4f46717000770047098a7157c6360181e0d03ccb6a9a51f538b505c3061d8e96f5dd276213a63183,
0x63177488675e09e6e5caa2e796d88e3505c001d375c2c7f84e44067001835e99474dd7af82c7f1b9,
0x74dd70b2e57f1d21d1fa6ec159fc9e000dd3d1911f4009856f795e8361ed09999a4c1017061374e1,
0x630a02800060c69652614e8690009e2a8f374dd77e09e001c259d8d2c1ea7d8df7996c09ab81f57a,
0x985160b1fe49d2019d105c8f613469001e85beed74dd70b2e57f9d2441bb0567f304001a4611a400,
0x1965a6b09e604c11a5c259d8d2c20d7996c171855b8ef1700028069b3c6d5bacd3750f60d7a74dd7,
0x6b1b60f43d001e47a16fbb52774dd70b0eab95fc7f9d29dc69001c26340f03c0032ce76a9a32703f,
0x441af054d09fdaa6edd207658a680e04e160fc00b3d6eb34dd369835e9d375d16ad4ea131b9990d7,
0xbdcaa3cdd375df80f400604690f43f5e861375920f40074dd70b0ea7f1fe991ac3913d68c3f1966b,
0x60c5c1e9812517f03cdd0fd6bb01786154d010002a9c259d8dbddea40c7d4b96b170005d05c5fc3d,
0xb32ceb8acf38ae1b512c4698c03c00afd49011dd5497c8060481e5c569654903d9e138b3ecd4691e,
0x88444399568f03d5d1775e8dd0f4004e03d0f40074e5fba9f91c4721bdac3e03f0014d4d9850f400,
0x19400228d36b0847e45c001933183f5e1369856f794228cdac7e5fb8f812211bd9752450d6228a29,
0x9947a0015734dac589f9974121b400791e95ba336b1f97ee3e065d35d17a37469001c0359ac6f5fb,
0x1a47a1a40074e5fba9f91c9ac34c840017a1b5d5681a3364ce9f872675d1375748f9f96b0d66bc63,
0x50cc96e85490c5e001c262990adc7a000d9338726a99d74463359ac7fe5a02063001af18e6518c00,
0x11acd33e52469635f66f375985c615010005e86990174a29343856c579b936cca261e75ed7217ab7,
0x194841b5d568c635fda0791e98cc226b1f97edff8a6218f819049af0365d87c7a179389e145b3d6e,
0xf4007e5fb7fc12bc9af974f71a07535019001865740f0012803ebf524044158280a078983d17124,
0x1fe5b0d800630f0515800f4196b0d63b5af7ea65071fe25af26fa9c555e72646694819002b0385c1,
0x6419001424fd785c8ca8f9f9801ac359af9ad517a9b1bccce68d9a84996761bf2314639836a507b,
0x6385e000c789c0a85596839b1b294347ec76e9bf741d255959a3a7b39a940b4a707a6a178004a57d,
0x5ec1408836b2c195e85e3197824aca376c75dc898f64e3999a5648fa529309019000ca17977408dd,
0x2972a661550c1e7404018c00ac0e16e45e000c63b14e2494260eb03857875db90d80080a0797c5c,
0x6b1c7968c9019a9a0069001d718c630017463892655c9198001799560cf0529775ee0431e277d426,
0x8569865c3009a991a46d9b5d46d97b351425296662255540400c0005c81e741431006d001c4728d6,
0x54c9d3955558e6406400ac03d711450d8000d8ca198630897a376b03843d1797731e278f5b30299a,
0x64005c223795e83656c55c720c8ee7556903c19608270c12960cde0d8925f604710bd099f2aa299,
0x968d06a834000dd38580649e3a4af9bbd91bd4300022619419370e0775dc5b5e86bdff5bdac8dc97,
0x664fc551f61998b645423697559a1b1980044d4f28c660017b5c94218c000c83125d076b1ff0d1af,
0x7fa7f6f5bb748e41146d001fc9782d1a4006819a0d1fc7f65e071fa801ac6be3e429ae18cdb8219f,
0x80a07918141b59a198347f592979ac36aad390c8599c61de2e0c000771522f1af3428f1a4329f02d,
0x1dd253894c2c8660008522cd41dc005f980508da5d56686c66002235b5e47a1ec1ade2a6d6f0c183,
0x791e87b29b918141b59a0d1fc7f65e071fa801ac6be3e428636ba0867d993f066a4882b153f5018b,
0x6919e3246d0018380a075f06614e616514d5e1d397eea06df97f1fe1bdacbc50ebc87019800b9101,
0x374e16006d5bee4b8de4a49e3bbdc419800796b03783d0d9b07e9ff6edd0071fc6b4d45608e75925,
0x39d04a4c7e55d990353f83a156ad973e9de1346d000e137ab00d86d6c1ff700c56b0360006b32c66,
0xe73f99a5588c7a9d86c596842120887b002c54fc7a001d59fd571bc00700c56edd2074a80a25b,
0x1ed571ca5f088149a86d5148f6b555209e7668a39488f000d435c751b26523c006b55579df428c82,
0x3297b18d428f9f9801ac071fc7faf1bc87a23c943f84a9a86f1b44a001571c9d597c6d0526a25000,
0x3c36001290c06641570795e85b0362498f0c0000d9836560281c4a6514d5e1d30fdfc06c36000db,
0x1573f87197e6b60d816bc74529125f1b9a8836001860d84a7a16d03c0f001714c44a0017088de8,
0x1116541d9aa0e8b0484a0016cb90531857a9d19474dd75de3a548367f01b809836042c8114a5f036,
0x5c8530018c5f20448aa2a582d9115e6e5c65fa68786433aecb5c9a16ed43b2a2d2b0a6b182285245,
0x579e1471a16e5c690ceb14d7b18d421ea3e9b606564487359967ce351ca614c00812960b57e9a142,
0xa0c1214c007f1fd0700b7ea0074dac6bd7a428dd3847d7bdae5dd9112853494e2685b08244a00244,
0x75ee502dd27f9bb4406f05453000dd3847d7bd916017248aa2b2a4419dc46e6c7a028b6854716600,
0x9180b7f1fe6ed830c92239d9a7706f05600440778195a198005f20181207a5a5c5697eb2c535e9d3,
0x235510dddb501991fe9323c005589576dea659ab840fa079d0701ba50c67000cb0d9e87b29bb95d2,
0x99e5d5c81f6b27a19cfe399571c89b23cc565ef38541e741d1029bb89d43085baaf01e001af7ea6b,
0x97eea06df98017b18c726b0155087a9a87b1b46f0780060c275297b80604a88263a9b9a666e35db6,
0x41570655e57a16c079a660e0206c3f7f01e000db3281e7f01b809830b2045297b07800bc41e80a07,
0x508ec6060236014226c507d5693a3c55ca139d402881f001fc071fa6bdb08e4e207c005e9d375c66,
0x93a3c7a95a26d1f501991fe9318c005c9b1971ea5443f0016f985e57a2b0179d731c365e0226cd05,
0x352638fa001d48e388630017b8060409a990fc6355e3d938a25915939ac55009b0fc0039cfe28956,
0x18c0041570795e8ac05e75cc75b02236ccabc4635ee0709c3f0fc005087a5c9b19b5ea6d95156606,
0x5ca6208848136008fa06a0d5a0c800a2e7d1220021a92a542b852e5076668625b060480017b5fa96,
0x32c36405e47a1ec6aa9b1f4050c83139d9a0d5dc969526b0bc3e1af6ad54429cd67df614c635087a,
0x314350d901791e87b29b1281e001055c1e5ac05e31db06cce257a3065e8b9f4491a4d4130350003f,
0x6683407c00374616481e0001e01d8f5c1e57a0925b0070001e374e15dc1f0c9fc7f41c7ea006b1af,
0x1ae9b0797a74dd791ae502dd27f1fe60d2207ddc548bc6bcd06ec6f13015800d4440858195a01c00,
0x735a207c0074dd7139b917a000315e7d098078005b5e206400afd49b0ac30656a0c00788d6d7a1ec,
0x801ae57a43032ea0c15948e0b67032001e67cdcd688300025c9b5516d8d45848e7ea436b80c799f3,
0xa7c0e000880769a07c0007c320708e2201d7f8d4a69bd6d82ea2e1890d970295e8465b0380e001fa,
0xac6a7fa6e0a429002ed42ae31f58ca893a6e5c67057e18ceb039e509c1f7ea006b95e7c643566ea,
0x708e075fe352936f5b60368b855970ac008015e90e300b1fe65ddc4d55a0ac007b296b9445860e7,
0x741d20640e038004a52c630340001ebb5016440e03800b916f0c800796b00f427379b95dcc76cc2b,
0x1aa0074d5e8f812088147c9e1bb2696e5b33b962645de8f50d6a5c73240e000e03416a5f20181dbb,
0x4199574dd74158280aea800f713835000dd38577039055c223609e580a07358d92e4c76f5fe0701b,
0x1aa0074d695ed5e8f812052b05ca69979b34616290e30939bb558e99ed9604800b080eb040e0017a,
0x3416a5f201812076edd2064290ac32038004157088d82795e880a07358d92e4c75b1bd7f8ee0701b,
0xa5034315b0c9e55ddf231c276e5b39b6306d997325dc20565a4ce71141200035374e15dc0e048e0,
0x8e82c3a82e5966739d2f01c0041582808d68fa006f5fe07029000e03416a5f18f8060481dbb74819,
0x380001eccb3919474e270034039740a506380d00496a5f18f8060481dbb748197bd03bb5d375d77,
0xa160481c29380d04316a635bb74819a85036000e37cd5bb5d36adb43aa5d038006b9b77ea6007c2f,
0x38834b9d8a7018cbe12703835384120a5935c8f401c00380d0be56a5f2076edd2bb41e048005d17d,
0x8085701000375745ac2938103064120016e601e85c0e05a97ca580e00007612c2526ccb06ce4651d,
0x1c000040200dcb731cfb800401d8603ec2526ccb39194752cb41c0b512ab8516038125e90660dd3,
0x3c08aba81b15e007fae15cce74c815240ab9b25b35db56e4c51f1b2ac4c704c070010560a023648a,
0x3f81b7f07204800b31154c0e260e02160574c80e0000f5bac2526ccb3ad04a8074c2d6a158380ad5,
0x6f407002bf5252db0ac3314d66116c6c97331e105dd0f6518836ccab2196b1ac776d515655f81a62,
0x60a023581b7f92d6f6ccb3932b3c58388120017088de57a00704acc038e241582808583581b7f932,
0x64004ec0ea15838092d172ea22a0031573390156c8909b21696e415d97704c7c402b122c0e00105,
0x314d66ca165d829b22c6b116c6150f6359336c070018861d7543c290016c6150f3bd8d07800b32cd,
0x1fc9782c0ac001304b40012000712ee623906e202580380001c124840e5c6cf7a16e066ce5252d,
0xa759d7442103800b1ac45b1850790fa158d458db36012039fc0ae0206c0e000bb4008b8187c0380e,
0x28c32001e9085d18fd9d0ac0017d71b3de57a019b3abf5252d6a80e485245f20481e5c099520ddd9,
0xa1583808da97c1b7f08b1cce20d4008060481e5c3a98354a67489d99042b0c937584da0d0007b9e7,
0xd5224ed7c8060481c2c3a9fe99db590434b32ceb892a0495a9a9d91442b4c8322ac52584d401c00,
0x3212196c910380006af74851161588b12c8b180e0017a74dd76e007380d0bd1735d9770a6c803825,
0x99986cdcea05662686caf548a45a004800038b6794c76c9b311cd07adaf7e9ff56e01819ac5f23e,
0x701af6e1fa7fd9859a60071fc6b20c3fc12224bb234964fc0e002f7446c06141a000b64f5e58bcc7,
0xb22c6b1d7b566010480040cdd3316b039165f60481e5c5481a2daed606617958531db26ccd08bdeb,
0x36e0832d9f6c8c77d8293495657dfcaac1c8023e03800551f98f95caac290018564588b1127864db,
0x66ceafd49038e0370f56bdb85d26318ae97099036dea5440e001730396e791e82d8124458d70af7,
0x6c966841006608a83029000d66d52db32ceb3ed05c2237a12a3656e12cdd9b174048004985fbd2cf,
0xacc13046000ac005c22303de8b0949b316e456ce4c0dd332d05f6d681207b54eab86676d641315eb,
0x66ce4b4c56ca165d9773742b2fe6c905eb56d618190022807001165f60481cea99e417ad664008a,
0x56d664008aacc1304600038000040200dcb731cfb8004624071540e5e5d375db80497341429b3d21,
0x8415b599984020c2280e002cf48419b391e4692d5f601812073142c3a9fe6ca6e99e161b0fb6f9eb,
0x6b959a7c12001734140e5c00fb0949b31154c2738060481d1e0b0ea7fa6e99c6c6d4fb315be6c9eb,
0x105d29c20c769be598e511a93075fa0a581ba1275c82b000125d57236c29001278718b5915442cd2,
0x6b812000340a5fa04eb36f1d2076931180d3a215599987683500193605275d5723b8340021684198,
0x605275caa16c5b76acc4048000d9d2105bc8560c0299b8529305c1700046076930d8000497237eaf,
0xb088a9ba67976c11b01256deb76a3b6f1d2660340a5fa07615a4c0d038000ac358ed663a0177e812,
0x1ba6204800374cc5ac0e358d96d52db32ce4791ab3ed05f601812075c00f795e84a82c3a9fc7f827,
0x5c005b9e85c2cf066ce4692d600c535a926c9aa5cd058592104e008f81181a6c1f04b3908096076,
0x1033758f048005e5d375db8048dd05c0e63d8635acf0652db380e002235dacf06616b39b24b4c5,
0x4306c10c2b3a82a7fa9702c0b0026e5f121a355a676250ac0063d8c3852110cad56a2591dd968c29,
0x16b5f52e0ac0074dd7bd12d6e176314d65cc125b980791e8b95d2a4821745bb04e008fa0281829,
0x1875d501084001f15a046e5862456ec11001d26ec2991c212026d96c11044007bef96359136c34,
0x4218d1009b5182900011806068fa0004e6084598086c8b1ac4614f43ad8d5ed96429016b88680c11,
0x23e050167e60096dac071fc1fa8d9a8e4025a3a6c29b12c6b16c861d0a404860a400614313d0eb,
0x6859b0d18c484116bdb8980110001131e1783e137debb661bb325639b824a71660a6ac1688380011,
0x36d274e5205f20197268565526e1b792c29000cb049b25b980791e87b2922d82b3846c10dc12b609,
0x6a5c2d9e5548c76c8d08bdaf6e198982711b0110016e6002b649e8384b61b043bdef96159162ea3,
0x4791aafd4902c11381af6e1fa7fe606b06c34ce12357d811212580b00173045760a4dd3316b5f58f,
0x280d862130b9b2a4c818881013e6d321b5044006bdfa7fe606b0d3234964840e0000e17ecf066ce,
0xb66ceb68b3b6edc1756f794de04400374cc5f6018120703accb391e38ae256ed27ae1b705bc74a20,
0x5bc2900079b309361d8494c1a000e0371b85d8111e56db30a561d8494c1100011648f55f60403acc,
0x2dd6f0b4005f58f806049a15a56c520b46c92a6a3462012ce4200297adbc7480d0be930ac002cc5d,
0x374e12e580911e9704ad16a0008a3e57a028189809d5a88a9c09a9d0b5929162b0309c91c2b0009f,
0x728cb486096c88d30ce4494ba684647a5d10899e326385542e002ccb66ce478e2b6ae2b6ed2b702b,
0xdd3846c4782e0d64a95cb6be59136d517a9c32611c7d1e9030228a82e00158554d40d4006498c,
0x31d2180816f22a0ac00602fb44587635c294cdb37e085b1e467e54a49d651086684425062022036,
0x7ad76bde1b4458b638db37d6cb112748139230861657fb2c9634ac9391ab552c626430959244d29a,
0x2c56c4f012001c06e1d79b5b50aebf525af7e9ff98263071fc5482e5f58f806044de4a2d83633012,
0xb391eb69c1b6df2b70290a400049eb5d9c1bd21b31de57a51eb32bf524b654af7765116818e4f8db,
0x6365336d6c0d80079292471a16c1fa494880c0001b1c12b66e471e93a8c7861766ee450b800b32d9,
0xb91e758300defb0d911bdc12000b65bd8174ef48d5273a9875d66e52cc279d9e191d10dc007bd87,
0x428be7e9ff071fc0d51c705ad758d46848e494290017d63e01812079710c4dc1260029afd4954a4a,
0x7e9ff9ac1c7f1ac4f437002c494ec661ec952d8b4e6cb0d8004d2d20b8005daf431de57a4b6be6f7,
0xd02e0d96f0dc3d6c03f7e6000d5fc070290023e57aa00fc007e9ff071fc0d43d0024a7c952581b0,
0xb6dc0a400afd490a51e38a44168b97a60031e3e8097609c34a70b65bef00d97c4842900019b8829,
0x2d244169e9802098f95e80a062602756a9c766450b1fe69c543242d00029b32d9b391e38ada2e6db,
0x79d1c0c1e931c342d96f8d653679a77458719139a3d810dc00086535b10136d8d0d000478e2704ad,
0x101a1791e90d0c7044007e6000d5fc07035000b65bef4b1253b15875d5393b181808d822440001f2,
0x6edd29a8af12ce404800045730682b341b2048dd385800a592631210b6cc525c4824370d55e0fd25,
0x80a073508a0ece7a74900929a048000f4358f95e80a064955a684b20f9e47a62509c0aa722b0b051,
0x28812002cc7112d315b2858127c89879d1c7d2350319e69dd10f86408dfaa362a070137f1fe1a02a,
0x648125a970796b037acc71012001210491e389c12b644168b92d1e98023e57a06261f45680c8ae47,
0x7f155a76ae9680601662014008783d0d5b00fc290016a5c1e5ac0567fcde6c01a0018f374e1a1980,
0x168ada795a91e2b288060003d0d5b08f95e80925691a10f9e47a5d15b027678dba70c95a42c09966,
0x9a8d423925691a1679e9740fd6eca428950518b101400261e7471f47a59e741d1031bb0f8237ea2a,
0x2025801800b32bf5252d0d8c56c9aa859760a56f014308d56c328db63569019c16c1fa7fc1c055ad,
0x261e77d02756917031d2a702c7f85432450679d108c0885176018b58adbd6ecc5014004b4c53f5aa,
0x3ee6a1520005406000dd386866001a48405b651e38ada704ad9105a2e5e97ea00b6e3e57a0281adc,
0x3e8050024c3ec08020009256c408db6381a002fb42c337fdad471e77a43809a9d02000478e21b052,
0x87a6e99d706d5213155a6ca165d806b32bf524365bc1a602fb0206c758305b0db63551941ea6d1b7,
0x19d26f11c79de42d40a8ac080000d0be93204108880600173414120157d8060481e5c4dc2c3a9fe,
0x2a4c040005bd8164d3904800bec1094d4b61c100016c36d729412b5595439a8966410000d95824c,
0x749bc7ac1002176018000bc0c01a939301d8011b018004709879df47919e7440c04023056008511b,
0x300d901800648d9580c00211c261f47a4e5030a991e2b28810001be6f1d23942f0305ba4c0800006,
0x91e2b288050017d8060481d5b0b0ea7f1fe60a1e9ba67975bd455701b0d176812018107ae3b02176,
0x2e6447a5807045a2b6005c209ba95e80ae2261e77d027b480ca711b0b1fe6f4543259e7442385176,
0x40200dcb731cfb800401c0b4a4115e5d375db8014d66d52db32d9b391e38adab6edc45c06374e1,
0x341b28e19e14259018006e08d88109034918525b5d85032e366c808000e0371b85da208500d01800,
0x3885874c7722e005e414368d40705a7f8256f8a979e05861a4685e97d022019735f26c484205a008,
0x31e177a4166865ba107c22e0a02c00021a1a11d622cab2a60a1455a91408001e47a43431c080011e,
0x8608b142849659e020008a9447204455a51040002aca9861bb9155256a6ba78095a6153d83303000,
0x24576881df98292a680a685e90bc2285008001b202d760204065178985e5088a320a38040ab2a40c,
0x7c0da0c9e57a5a45b08b2da8875a0a36db82ac515698d7662c405a00300060008340cb321b86bc87,
0x7fd796b02534ee22342e030005cd7c8f9f9801ac1c1ad071fc7fa5f79d79050390966a48436021ee,
0x97c721c0733e41100226041792101000025382e26bdfa7fc2e6b08d34c10000d7030f76e1af75dfa,
0x6c1d63508b1cd25995a4191d13259e06800bd0c785de90501696c7e390604f9a102dd67041200179,
0x691a17a5f408a2a0a01d0341fa6a5b048d032c87048006c8121f23804e9e679d08440904800705ad,
0x526a0486c07cc56c820a10731d66504800691a17a43c08a658e03e7459e080006e1af9801f001d6,
0x8f9f9801ac071fc044254841a79c2397c127b8da6907575a651b00c0018004812000701ccd408c00,
0x446c191d17599e691a17a638088100026508075a1011001ee369a41d5d69946c04000030105cd7c,
0x9a81035c39021ee368326908b75a0a2ac5156a2c020000219294ccb61db202eeb020000419232db2,
0x66bf5240c6558c7102579d212c808381af7e9ff235ac34c06001738f9f9801ac071fc7f82397c14,
0x1e00d8a00b000d032cc82457621e14a6828040003c4fe6340c002cc0f4356be3e381730200001acc,
0x8a15603000685e47a422041b202dbb5d834915945e16094d2b5b16f031560c6f202569856123d842,
0x85e949d809848114f434a48138440d030090011461d2b4618b044004f42194d6936cdf644421e0f1,
0xa4834048006e1af98c11000161825b320e41f80d0001085db20300032db26ee455696039060271a3,
0x6ed7602645afd49549600d8e4272a75a412059943c4f61d009000db37d911d0f10580098e6b04d3d,
0x371c06e1923c88d492d2b8ace7740e0e9e0a71a00929d020005cd7c9b26a485b55a00b4f80d0400c,
0x7e5fc08d1e388580180009408478e21dc8b161f9801d3368d40705a7f1fe051802a5be86205024e0,
0xac4130240048515526c2020000040200dcb731cfb800401c054a68560e0281c060217974e5fba81b,
0x2009b3019526cfb08080011e468ae7f983808ab22eea22a0035ce7055c12426c96db5315b21f0c7,
0xa3d5a581b282ab1390c76617604dd733da907ac4b1ac85e021024005e59574dd76e0173c1734141e,
0x1f96033e5b76632075d26a40a6ee47034003928c6a5a733c0c001780840b0006c7044307e32854d0,
0x66212028006e013ac55a146329140a02800035b8236880300c0000d8295a146329140a03400030b8,
0x297631db2340c87001121c9154ab196e4206009000cb6c8c702ec8b1ac40780c599ee02a888d99b,
0x7f9ac31cd734db22ac8d321e0491a3004005cd7c8f9f9801216b01c7f80935dbe2ac6874c1408a6a,
0x1c0501971795e85b8da0205fb3c19b39494791a60e0281c8b024e037065775af07dfa7fd761b01c,
0x200ee001c0501801a151ab3019526cfb080f004000040200dcb731cfb8004
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 807 69 0x400000000001768000000000b6ff00000000003ffe000000000000004000000000000000000aaa0002200a00a00080000a880a0200002000808880aa0a00860201002920432000200000000000001000000000000000000000000000c88000008d95008000009000100000c0080c8480080080010811110100000002620232002411c001f000000000000000000000000000000000000000000000000000000000000000000000000000000000900020020001201000048001400608009241000398032380000001baa303000232003103801801003333b810e0042007800000000202a08ba4340000000000000000000000000000000001850614000000020515555575600120000ce6eba0000000000000004081000202800100020590500016eceeeeee4048058003bbb838165965965bbbbbbbbb8000000100bb03bbbab888888c965821825965d2497510fefffe111111102cb2cb2c924928b28b20000b04077ff7776777700000000000000000000000000000000000000000000000000000000000000000580500000000000000000000100580000010000020000010041020500016001022aa18a83823003821838000000000820000031bbbb2b93b800000010012b82818002818280334000003a00004222ba02b2128382823a80000292a3023818818000ff8b266b78fffb0e082207
      ((Nat.shiftLeft 1 129, 0) :: (Nat.shiftLeft 1 131, 0) :: (Nat.shiftLeft 1 123, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x3ba0a660ed7858280a075acf62bae769dddad9660beb4ba00077e7f0bee7002d7b6adb4993764ae6,
0xba800371e2ab9606160b379acba400ba1953b60966185699df78aae0c166ac27eb9c2f2beb9ba000,
0x7e64d08dca06aed001a82d9df82da7581ddbb0003b9e2ba5606a20bba40066185abaeb000ea7916b,
0x84d82baceaba6ed6a0b6bb1df3c5a777566395637f42417df92095c731d41ec8595ae8001e4ba95c,
0x3c60a69ddd598e558dfd0906b7e52c2095c17dce5fdcc7507b21656ba400649264a98fba1887fe07,
0x77eaeaaee70bcafae6ee000eabb6ed001a88260482d882d9dfbb0ee78960bb000ba6ec581c4bb000,
0xec41596bc4000ac1d72a1e0845692af00021c8b0c3bbc003b9e2599607fa063de0b60eed615a6,
0x581dd7c56b391597f048720ac68cfbbd0007fa8160d2abcaf161d754d14463af3001945bd81512f2,
0x68dc8571f9121f7092f6001595a1f67e24c0602172af5001883b4f0826bc41d85699df0c27eb9ef3,
0x2f872823085fbbe00006818972f8001f67f4247e4422167f0b67e2a6561f88138ef7002f5360e4,
0x82e81699dfbcaf90682b9680e872fa5feef8b0e72faf9000f0bc6f7be80073a4e17c4547af1bdef9,
0x7a966582bba0405bca4e0682b9680e870be8b17fbc5755face4d2d2642d14089cbe400571f17a960,
0x1df9fc2b0b67b09a1c8b2ef2f8e7bec0060d2aa417a5f6f87d9fd091f97eef9810e4699df565f1,
0x5724dba40059963396fc001a6812e9ba4000906b26ca07e5fb4b1045f45f7395c1097fbeda6ba6fb,
0x7f64a17c26872ef03e27bb000bb2eebd1ff81eed616f93c507bedfdba5df1164e06afc7c6f53916b,
0x69dddad9660beb4bd000766e72b83f92d790a1425e8ee3c57d87c14bb16b3cd595a254bb0007c6fc,
0x5ae4b3d9792b942b9d7a829a7776b65982fad2e8002ec699c3835565aef592cf35e4ae5097a3ba0a,
0xadab40bef4002c9b2aca001725d58a452e90012e4c6e6b26caba13fba5827fa0281d88bd11678556,
0x65560459c4775a7bf4003ba0aa21a764af9bf40077ee70bcaeae2fb001dd59af42bac6b202fbe400,
0x599607fa7760e92b00af0bec6bf800ba5147a587582065209cbf800609fe80a07621e15acf6beefd,
0x7fa069dd834a97abe1fd091f9570397928d6802fa4a942beff000f66a1a078d72446fe5d9da7a430,
0x5d9e1ba5d978da7681dd3dafc7f55c7e424c0400656febfd765d5164512265f00001da7a43059960,
0x5c30049c0049932b91274cd3832ccb002fd80525b2acc62b016570081d83b06905db00000ee82aa0,
0x652e40018a5d522bc5944e00049ced3a976779e9581fe82d83a4188496cabfeccbc98a5c8ff4cc00,
0x61525a5eca29acc62975bc5945bd81475159e14826702001c4789dd69f00001444d18ebfc00bc522,
0x66138b32ffb2981496f1615879d6130889b69ce2b23030aef073b020021f8705609a4ac0c00a2cf7,
0x7f4247e5fbc0970655829f67780525b042d699a00e6c3ac4afb22c60bd3300209699a0a602dc097d,
0x7e5709d67d6158680525b05a60e6c8b1ac00bf04001335cdd9779e35db00599607fa0660d2a5eaf8,
0xc1990665344198ec1c003fd1f65f060018a5c96f3ff0500173661d977b0069d7659afc7f5070909b,
0xa852c5f45f7382b87f05b32cab2d2562207a4192c1d814b5345f98ea39af6ccd73e89015a4a49c00,
0x7fd6bb5d5c7e64d08dca06933002e2b8ee832d333b8f182b0449ced5d9da779e9a82fc7d9fd26c6b,
0xba18cc12ccb2ad74ded9b6f070018a62d72483040012ea058881d6060d26ba000779764b9e6b6188,
0xb318a62d7548b08002d74ded9b6f090017677974c12ccb29256098881f08000ed3a9335d0ee78971,
0x72823085fbc3400068189c30c0018b5d50648993c2c005c57a9e52a61b0a0018cc21165d1dec26ca,
0x5d1de69e83bd09b499922ab0b9783272b0fc3997450ec64f10001875f934c3c004890664f0e0030c,
0x4c6d860a0281ed7621e15ad563dafb92da82b979836f5c35fd091fbc419545974c2b07000ee3c60a,
0x4b024c201a06dceaf80077ee70bcafae710001c355af592d0c5e5699a65e1ec7c47b0800307c212e,
0x62922af8004b931b6182615fe80a07b5e795d1e258126af96c3df10699c35ad56bd64b5e57ac35fd,
0x5e8b6be1fd7d4247e55cc4400656bec212e6098881ebe001735d9dec2000afb095ceca77acc62d75,
0xbb92660e0281d6c3df10bb800c22e84b931b61c4789887fe07b5d74661d978d83699a76852a811f0,
0x5789073e4a2648a36aee00171afb11826ee633095ceca77acc4e2be0012e4c6d86a1a6766d75d1e2,
0x62595ac78732ee001f97ec38085ca4681a0619f9326f845afc44007d9fd091f90e11a67e116be64,
0x4b1d41f08593c75002f806178966665a59f3f9243c8777e0cf33c0039569bbaf85e31108dca0697f,
0x7d64e5ad5c06a4d33c00bb96c59a7e0b475adabf1164e0697f0ae4d57038730cf7f42209a1c5f419,
0x17d0652c7507c2164fc48007262004b110018b5d5065bd819f4751d40026efc7f6ee001f02d845,
0x5ac7873312001fd090227e55c20a4e0697fc4712c4ebf928b607ab6968280521fad8000981c87313,
0xb26758120b33eee49875adaf8c5315645974b4ec3a49c1d4004191f66715001815e134c50007e64d,
0xb33160018560a029e56b5c1c34c5a6ad800c212e6218281ccf00107c212e4c6d8615887fe0769ad7,
0xb5e0d70ef5558f392cae5e6f4c35fd0909b7ed262aa5e0c9cac3f0e645974d0ec5e075001254baca,
0x5ce7949c0049f07af8ee3c60a5d198765de78da76847533f0bc598560ab680a079d6795c131b61a6,
0x7fa0281d5f785c361527771a66a1d9ad8ee78960655265b31046ebe001985d2e2bb2e332eb600170,
0x1755cae4bc4da321942e54dc5c005cecc77938c1c00565627daf4001e2581265b31046eec00182,
0x581667fa0646d832bd2a5eaf87f4241a89a9ec26188a67262c3885e7381a968bbc5effc3d90b9318,
0x96a2c388bbc5ecebfecf606d0bc6d25fa13000309fae7c6174bb1fe60d26ac166c42b0002e2b8ccb,
0x77eb07fe0760d264aaae84d605997a5d11baeef87f5a90906a269f99f0050b64e9ec1a0ac26299c9,
0x84d9864aeb3b9e24992a581668197a3deabbe1fdc409a69a757717384c0041df4c1ddc7a1a66a1d9,
0x3babe001e13b58257dfeac0006557a3c0ed1a9fd662f8819e2582ab002c9b2abe3c209390ed616f4,
0x32c003b8f1ad974b5ee2b6ae332d66bf2eeb71fd9ec241aca64b13d46edd1905b5e65aad80066195,
0x771a6b8800609277fa0281d5f70ddc699a8765df0c2be7d2b6581265b0cb5d3103deb6002e2b8ccb,
0x909f1aa134f52b179ce06a5a2ecbd724bd0012632d8380a075c6795cd74b61e2b5d6c84cf759710,
0x909a27c6a84d3d4ac6b179ce3881a968bb724260c67bb8c00371e2581667fa063dd834a97abe1fd,
0x4f52b5d06b5f05e739ddc01df3882b231a492a48098298725d03d7a8a0bd001fe819834a97abe1fd,
0x661264a8ee7897a63eab58206be1fd4ac9f84cbd00107b88bdb8d60711f459613391627f49a1aa75,
0x7724e699a877c1a5fc2b96a1f84e1c8b0beaac000983192a7b1589b38a13002b0616b63c2092f592,
0x2f40060d264aaebab97a5f6abb5ed8b6adcb757f729ce8786817c1b4f4e2968bb72613ab800bd47f,
0xab8002f5887fe0727582392043a8977d9fd61708091fbab8ee3c598410a032ed85d1d9b5da6bd5dc,
0xb1c8ada4a08494818e73555f1b1dcad800154d5bd1dc6986f7d6ae8189d46e105b2b60001e0525a,
0xfeb4bac00810e716c9d7fc857e64d0d2eb0016557ce4b8c001bc6c362e2000242682206dfb8701d,
0xbac00829a7686b67ddfd252ebb8e0608c217eeb6001dc69aeb5e6f87fe9a0c0b61167e7d6520bd6c,
0x6470e61d7e7fe0793af8271f66047e38eec003084d6d85f17f729ceb5e1e049c9adab6001835c679,
0x9dc2b676c87c2102b96c46c8e001ca73a1e048558724a07718002c9b2accb3935b3d79b42d263543,
0x7f42426822968e1c441ec624a0ac2687319002f87f4242682238711c601ac4e5a928550788e87e18,
0x729ce4b534048107e5fb15d8d0142044252870081802c7224701c600030e645974d0daa25b3c6800,
0xb5d29b617c5e5709f48e7fe06a695f0c1f470e7e5b1a00beb446c5b97319250d822d9d8631a61f0f,
0xd0217eeb60020ea91a178c945cee3771c36988e0019861974765de78e75bae0a69da1ad907c2eec,
0x532edc9c70004e30fb92f1659944571b0008ebe179a1d7377938ad9cac3ee4bc5966511523800,
0x1b5ca7383217a5e38433c606d0001ac6d5f5e5c396a5c698647bc2b0a61fc712c5386d71e480786d,
0xc7accb2929239fd0906d7ec6d0017562d8a48b1e0017c1b46d0028757dc3771a6c74005cdde78eeb,
0x6a5ea2da9aad9fd2381b968600020e8589dc7c007a8919da4a0d9c90788e0031d63173779e36860e,
0x6446d0012632c60370ee789835c5fe80a075b0f7c406dc2135a1d7f729ceaf95f5e434771a6c7da1,
0x766e357ef4a1ed7b6adcb79435d5725bcecc7c0017c6b4b2b60006d6598d664ec5059450c0050d50,
0x989207574765de8727d69c22015f09d64e0c186b0c912d8e7772f4c8000516df60dfe581e9c01f1,
0xb52a15a4a0981d28a1c3cec3ac69108af41fda19e1dc939c485174599a6c431f0008c5824a711e2,
0x7c1f52d9c4002e358b200002108dfb084007d9fd0905e7e6b6388f1c7ed85c6d7c81fe81a7760c9d,
0x7119863cee7892a581fe60dc40031f08606c81dc7c1f1711c400160bf1f0001c478974765e369da1,
0x3c1607fa0660d2a5e98fbe1fd4d529b289a63173b318a77a78bc9754171f003084d57c5fdca73a1e,
0xc1cee3c50726d709e307001834f2cac1eccb35705d58ab3e784889a6511c3b099c1c00662be3b9e2,
0x3de5a684af2ea14539a6c84005cdd977b077f6f8c85835e92ac1c00bf107c0179c7929b2accc8400,
0x77165b0322c8800698ae8529168723002c8b182fc8800765e39e09a088e1478f0c47181aca026c1a,
0x5157a5c6f87f677091f90b6b95d1dec86b9001e2598f72bf22c8eb9c4042b02b90032369a09c8c00,
0x294ae471dc291655669542dafae400b053c516ca5d1dec2ecec3ecfb430eb498ec840060d2ab053c,
0xb7d86b7a75b7174b6abcb5ec9bb1755cb0e3b0da639915bd939de9d0b4389ecf5099c92e66867e91,
0x92a9500295991afa54007fa06c1d355f2b93b8f141d79be1f67f4241aca026eb67e5ce4b01a96b21,
0x7d9fd699a8764e50906b7e5ea5a52cb7adcb6ad7b26ec5d572c38ec369915be9d0e0f567e9522890,
0x7f4f0bd09a1a85e73ad79ed3d0aeda0986bb721cb780f8a295000ee3c5076195f7d1c377166bbafc,
0x3b907bb17477b0ba540060d605c5e2c75d95d307002bca558358207789f4c01d977c306195fc82e3,
0x31eb32cab5d29b66dcb792cc1d60bade261b07000f141c6b7f55f7c1f4c1c004d57ca56d8b5f07,
0xc0122b4160638ee41ed265d70528eca2181c1c00b7e955cdd977b07c0160bf1fd3b8f126d869d695,
0x4f2cac1d35c75607d2e3bd060000ee3c50757f21739f4ad9fdbf31d00173b32cd765de5d71e62acf,
0xb22f87f4227d01973b0fc39973b11464dc400318c3c2bc6a1f7d00032ef971000181c4c7eb9a552a,
0xba5d9841a7be69500174c79de7d00061983ab6aa82afb69dc45d1de78e75a2b0b5c2ec9dd292b979,
0x62acfae575271de44572b20004512265eb9000f182a954d579c85cebe1fdada9500170b31f4a8301,
0x9e27d26c22014e247b1896ca59288f346cec3ecfae6d0636d23440062d750e121474d134400b32cd,
0xbe1fd6186ba28cb5d1c400116711264aac14f2c9b297d55a955eaf87f4247e6c84d5455d171779e3,
0x3b4db7856557dfe818f6345953b8f1829c4630cb5bb00775a97ada084a10becd10013563d794a92c,
0x5818678a9500176631de7a4cb5b995582063a89d710003c6a0bf1fd5c2b673b055feccb29295b800,
0x3b99560d71a1dc4001865d28ab040032e953c6b67f6fc08606c01dfc81ed790b6a5400655837faa8,
0x81913276950012660dfe80a875b15f44cf7791dc274b683a9a6a695001c44d58f5fdca7392aa56c1,
0x4992abd05f7f6e381821a54005c6955d2c177a7d7992a041f95957a014ea94956a540078a9559960,
0x7229a09e7a019f70642687295002579681f8701905dfda68004d6d85fdca73ad7a54ee3c574b05e6,
0x60dfe80a07580345b02f7e5fb0c83044cf7979652745bc41e483aa46859e9da1d864911840faa02e,
0x3a913b00302d8a20befb9dac6681a78516e002955d9da77974370ee78b045c6ccb29294f17f729ce,
0xad9fdbf021819f1c8060001837f960789f16195faa2a400176769de7a56e599607fa0660c9da40f6,
0x344001d5f1b8ef42f400599f07d8e556875002e0b84752f460345c4a54cb5b9355157f729cea90f1,
0x34400274237e4f63aaaabecb693ab80296e000bd7fa06274217d9fd3d8a026ca23967b5682dc027c,
0x3b8f182986a28d13b6bcbb1725d5143b193344005fdca3453269ddf5b9ff0c27eabc2f2d9dcae165,
0x859a0a54004b935b6145345837fa8a3aa0f595e4771a8344005e55f92df155e8a000ed7855f71000,
0x778f65c8a24464a2708d3688d001c45d9da7a5604bd32a198380a072756c0c0f63a913beca269e76,
0x170c16a4001f45d9de5d3047d000459f47d000a55fe819834d97abe08d78516b2165a54005d89d,
0xe4af9eac6001fe81a7760d2f4da905997abfaf87d9fd568247e4f40e4afa36940bec0002cfa5695,
0xb20f42bda99ea717f6c6091f944438a5400085ca068189c6710015a5a654b20007d9fd568247e4f4,
0xb32cd629f4a55765d516ae4d1001da779e95caa4a8157a5601b01604bd32a198380a0792c2f5b17a,
0xa1976621de81e90a9183a8286000ed78516ae5825c20255975bf56b7a52fa196cb22f543286000d1,
0x9395d5fce550983b752fb7286000d1a1ad8b6a95ac1887fe07275823a8d10013fb6e95002cc629f4,
0x2885592af9002bb39504569797a5f10155694ac0001887fe072758239097bd1f67f5f15687f091f9,
0x4c9a969ddf0c27e0d1f9bf5f17715d2d91bbe400bd2e3bf400084237d9fd7e45eb015d7c6f43ccd5,
0x7fe067c5dc2f53269ddf0c27e0d16c7e5fb39432569f67f24c16085125c83546c2f400be5ff818bd,
0x73a1e2f5837fa0281efda28347e5f17720f5756055ec8699323d2e72bcbd000ee3c60a61af927565,
0x4089c1b0004bd3260e0281ec8b9cf42be86002065812f4ca0e60da9b20f483800a19355157f5f1ca,
0x941f67f57c3c15a2689f179ce3d27c94c2b0b4af121c887e7b1b026724fb2ef17bfece64181b3ee4,
0x1b0004be8660dfebf5dc70da69f0005992f60d6c808bb0020ea1960b71fe60d365157ab758560af8,
0x7f8e460d825146c001572ee0e9f1607f9834d9455e98560af87f4f08249a27e75392f4771a61b1df,
0x5e586bb2f87d9fd5d572091f93b16fa0a77282dc26c6b0b6c0b7a7b0ac268b46b0006c7c565bd2fd,
0x4c849721a43ee7cbf6060841872a8a001dc70da39f000c01dd7c5d977da9596fd7fa0660935516df,
0x3c60a41c6b1255aa29f64befc1ac003955d599f94c8247dda9125c8365a412400569697d9fc932fc,
0x9e18260d36a2d7a612f87f499522cf1b0003b8f18284969d5a7d932bf049002d8b6a952f6bc1b0ee,
0x12594b91572ecec3bd70839973dc6c5812f4ca8460d916a6c892e795e9859c5fd26548b3c49001fe,
0x7782f5d6b3416c65bc6b003085d9da778eac142fb186b000d11af08b32cd62973765dec797548b00,
0x5cdd9779e3c0975269059e16f1b0004bd3260e0281ccab224b770f45eacc629a92be711aced7bd73,
0x7f55a091f97ecf41b2dab6edc1b000b318a1b3085d9da778eac16900e677a34af0be941b0003b4f0,
0x2f4006546c78b00775e9660ca3a8ed7b576595311b0005b5572ee0e1ad607f9834d98f5eaddbe1f6,
0x4d52e7717f72afd8196e788003a8ed2f52f4c9923292e7716534400b6c9d59606791dc1d4b677f00,
0x61935aa9795fdca7a5ff81afb1d7001d400be1f67f4a03955ac01df5b9e90012f4c992618ca69ddf,
0x344757856dc01dd32931ac1654d4f663d3661aadaaafb1d40078adb2f6dc3d8754d98fb747500192,
0xb58491b2d8630490006c3b8f1829981d6cc2f57677aa0a906c000ed785705b6a0c01d9ba4bd002da,
0xb72dd5e65d6d8e52805c7f6f816206c806470e5a6804d3cc6c001f4c217377b1e18000182d5b26ca,
0x57dc37bda61b000068187f4241a822968e1c44ba2f4000ae1f6d31a3670f7fda1068189af191d400,
0x8e4d10021e87c2b1d4003b8f141dbc5c12c4f67d5f5b87386c4998649e75609295e65d6d8752f606,
0xd14f185609273440060eeb7fa026158657d29371c35f1a67bc756d12c6e9c904853728f70ad6c,
0xb76755f09a7f6f825206390d8b8d6016c877be5c861b66d0e2365bc6e1ce6853d0add630e1c049e2,
0x5c67d344f0825a6681e260eeb81d85619293731b7297c87812725b46e92c1b0004993c4aadc6157a,
0x7fa064a53c5c1795d1de78d83be1fd9e0f1090226f3114b13d2e9b873a5a0686c00173765de78c6c,
0x7241314e1d3dd9e5b1d0344006e1b46da19679d05b0f444c5b96864c713d344001b1c4ac0ed36d16,
0x788003453c6218281cd1001837fa0281d5f62030791292457f5e5ca73a760d1fb0ca573452c6e9bc,
0x3142607df78f25a6761b8742701a7a180005eade6e1b49725ab721b6d81f7259e6ea6d4f49f3010f,
0x791880c0b64a53cb7ded5fc5b729ce60e020d1f97ee0faa02f0c9a097a760cc2e720617892c6e9c9,
0x6d1d08782a7223b6906c0018c182ccb2ad5b5f09b646cc2176769de5d0dc3b971344ea275657fe06,
0x771d02d9df0a9c88eda4344003a89d595ff819e4799dc621742d9df4d6873717f739834992a581b8,
0x7d0004992a345e90018860a0778800739b8389b48797d34606276f844cf623ca2928d10015f581e4,
0x6d1b68782a721f45b0f444c9d16e5a82a6d1790f1624a2381e7241223800679a186e0a001d08eda4,
0x739e960ec17fa0281cdc57c347ec32791dc97a57244b61bdda77c8e4b1ba7243704a7623800345b8,
0x4b1837fa0281dba724347ec366ecd104853778f45d16c8dde9002919d891344001b1e24d57f5e5ca,
0x5e9b87397f4d588615ffbae75be1fd4989b82800789355fd7c729ce879e9389bc6e12c7a4006d12a,
0x81c9dbe1f660e0439126bd07f77262698416a1d9679ea5d221684f768c8f9220e000dc389746f12c,
0xb56d623800b5de91b08e6546c001e982a0e4a98381e87621e90017a6d20e5fd7c87a0e00135621ff,
0xb05de78d793da509e1264aaf87f4ae0889b5f718c47133881a6e8ba92b039714e23db61c0f47a400,
0x9724a6d88f4323b001dc70da68e40081a78be1fd26c9a47a0e001c4ac1e136d1681a774d56555974,
0x5e9b48ed7c4d5827fa0281e4bbf5dc8e43fb9e3b0021e1d61f77e39596fdbd1fe81983be01a07126,
0x4b2fd7f97a60e0e499e90023b4a92c60dfe6e9bc71dc9bf51e9f1dc70de86a1eac441230e3d8ec00,
0x9c4005656895284001c38e67c6a2e70a0278d671001560fe39b9e3b0006c7a63b370e25d1d96f239,
0x92f0a7a400616795d0dc8ee4b5e9794b1ba6f1c77251e9c56ba10f36a0c78370d7f4249a41a06dce,
0x5d572456900030fbc594605154d17ba28000200792671001957a52e4c5e260a0281e717851655974,
0x4c585699a8bd9d977dff5d0303727e5aee7a70e4565fa7f005121c89c68460d2a5e9b494875a298b,
0x60d2a6d0755f28a729ce8d0129f1c80b0487de2c1aaa00018b5d5724569100290596f4392900012e,
0xbc59445596b91924a9b463c755017ba8000728120d1c97edba0c92c979b41cdc81d5a35f234af000,
0x60d264a97a6d2f87d9fd1d42427df95f29c3900510662679a1884f79f08f92221002a080a87af30f,
0x81d834992a5808c5e9b4be1fd1d64a5f092099c93ddba282407400f30d9e86a2c076a0002a07fe07,
0x63c755017b8840060d264a9606d0755f28a729ce8d012725b89f1c86e9d00b1a18b24030e8a001ff,
0x3b4f08269fa41dc8e5d977da85d1ea372918852ea0585a80309fa8aaf30fbc59445596b91924a9b4,
0x1745f67587b1308a91000f7900a0089d09d59e03e1a0761f5f28a30cbe39e900022c731a8a2800,
0x24826070653de1f900a003e1a0a9c87d06c0020a6148c6d24a24826a45c9a41ba8280057159392a0,
0xba1887fe0760d264a97abe1f67f4247e5fba820a798eabb574208b677cdc98a4e231b46781a92a5a,
0x3915c5ae4d82800771e669a395fd35731d4789887fc7b8101a93f12215e9001717a6211b12e4c681,
0xbb15f81926be1fd2820a0013560a07c3f0e639404d190a40005fde24d621001075fd35621ff06af5,
0xa116b4c6833cc9b7f5a88370d180003b4ea621337fc9d4cc00829568870ba41799764b6d9823952e,
0x6d8a03946c00060b608eb5c6c3b8f15d1d9779bc4b1b8739e98299863d35649264cd568858280ab0,
0x8370d7f60a3c5bcad9ce1b01a1b0005e99550a0a002dba552f64933002e0b992cb86f532f0c9c1fd,
0x5f075a4000b812cb85b632ce52820a001827fa0257d6b4c533b688eb82d7b855632e4ba11793cda8,
0xa4caea400006a5c82ad56c9b055af4396533cca0179329ace16a44369ddf3667f0a5a42ba48ae055,
0x91f9a419560d451b0003b8f16f290739b84b2d56c9b055af496ce53cca0575329ae2510da70167f,
0x5d49c779815c8e929400b55b0bd10c3cca03891e23ca5928a50006c4b93557d657fa065e6f87d9fd,
0x4449c206d194ad25fa900015f595fe8198260ef87d9fd4bd362953cb2accb358ab3ed0b498e48953,
0x280f424a4a2301e724dc8f8bc0d89b3da7b614360031649601b26ca62956566cd3cda078d735c914,
0xc81bada5e9691e1947b4f6900001a9725a1952c4f5b60d8e26d08c92826071c987cba5f0dba4400,
0x681a826e99388309d826725ba4b17d6d075a540061527a4400be1f6a41827fa0792d6055a91729ce,
0xa5573779e39f5a03ce91c5925b258a5d438565fc489196519f3be086c69000182a4691000f645aa3,
0x9d8928ca954b2296f02b7391e29ec00017d6d075a5400091f97ee90571256096b80a90002907fe0d,
0xa65221d5946d0ec37197a400036d16676b95d5da8c295b040060a91808db4596b674f6681a8a6430,
0x694dcb1db41d6c0002e0b84cba41fdbe1ff81a0d582c0c592562956940654b2c15f173765de69975,
0x60e014bd36b02c12ed6081af87d9fd565b0091f94315c294005f173765de69975489946f4ec82197,
0x3a4347e4bb582c80e1323d27a2bec00017aa54e26e1b294e900017929690b56c9b2956b324b62982,
0xb56c9b2956b318aae575769de5ca904d983619fe80a0792c2f61ec0549946f6a7a40005f97872a25,
0x62975ae6c7001364e92cb2983619fe81dbcb3279580e247ae9769ba726330c0130edf79d826b1800,
0xb5af8069fd0da5a0d800835a06a276a6430b58006d2952321f8781c836996a2c8002f80724a07000,
0x69f67f651564a05710c0d8007fa0281e4b57d60559294ad6b3dac8389bc6e1ce976586d83536492,
0x6811600116a42e0b84cbb197a5f43660929b2956b318ab1ddaae695389b873a5d5f9b6529877fef8,
0x529849d516be1ff8195f805a6682991d43005e9797092170f7458007d9fd56424265f9b3d5c804f3,
0x4c876a5e907ddb1822c267c3600024291f95703846690001f79b5b26f12c9b40092d834bd36639b4,
0x78e7d4a6c9b2956b32cd62975489943b0ef65cdc4597a4d983645fe5295f5ee0152223680bb580f7,
0x4b2d56c9f77f0247e5596c15c394f3574a07353269c437667f5ccaeae07600195294365ce91765de,
0x52aaa001875f94aa40006099281e4b9e6c776afb5c82f1d4b17211109c389e91600202aa98229400,
0x5ce9177975489916394a294003d8a545aadaa8a50025d94e0a6ca5300179a411465d7241a7960578,
0xc1a98beaa0012f4c98645ad56c9f7295f9090a5002e0b84cb45800b26ca5595cb318a94d7929598,
0x67c30926976b89070abd59c1a0626fae000090a07e5fb570053cd1b96d597d8a66ca54bf29798032,
0x605917fa0757e01681a6aa9f77f5b2bf26069d4eae1593cd5c135f9134007e1fa950380c8f58bc3c,
0x559a069acd48a51a6597638380c0ecb48f5a5ed12404d00129b26ca55acc6297548997638ec3694a,
0x165571255380066173a45d9779e39f44d5e65d6d8e52805c7f6f87fe0657f1649601b26ca62975,
0x451110ad7e56c9c8e1492d6c70015fb3e069e17245111272c6002d54a5255e55f81a5dbe1fd82aaa,
0x5e25d945b6170e594400605849e6e8001da8c295b20000909b7e54e3dac6806a3681a878ee95c9da,
0xb32cd62ac77f6fc9460157d65bd206c36f85e6510019db058fb22e95d5e3451a065cf64195cba14a,
0x69b69c19d681e3ba5da8743003e76c4eaa002fcaa99d681e3b22e9aa8008370daa800aaac9b2956,
0x3c4c876c70019d681e3ba5da876c80ac3003efc7f67687026b040055a8492d79aa9fd26ca0a8ce5,
0x7ee5d5e52b9c0779787b97ec778e7d9e452724060cc4c86b130524ab1c00ba5da1d41492826c4dc9,
0xb060d06ac7bf021be1d65e5a74af0d8bd68a542b97a3e132c8ba5e39e4520ce1c148007f424829f9,
0x979a71ee2f51a5f472952c1c8aaa2f0019064d344198eb04004511c65db13e94685da2aa800aaad5,
0xbc2e9c92f0008341a8bdfd0920a7ee701de5e1ee5f471b185da54c1db57a17002fcc34215a1d6,
0x7e674a8e5d69c1a5e1466962f93e5e97dd356d679bd67001b1211c29bd6797c001ed1c2a07a9a22f,
0x649974aeff41a17675a02f1677f6fc8c9d60d0217eea30c8959c836001ac6b6328c8000909b2820a,
0x1b1700d8ee3c5bc1d9b85f5ce2944d36e5160ab07fa0281d6b3dafb14accc3ecab56cbb06b94518f,
0x6f04d4b142b55798ee4b134006e18e501345e5919764b9612f6d83fb5435396e64f45c1925a13400,
0x134005092cb55798ee4b294006f1ba71dc947b119f01230e3d1b00064d963b0520015065cec650f1,
0x7381272567295b8388f147abcb557a8ee4b134006f1ba38967000525404d3706c2958e6d1401d57c,
0x4d187645ff81d41be1fd60cf1bb2d56e20a974a500182a45fe80a07771e88e5df6a2e77a84dc3dca,
0xb55a64a52c4f13d7bd795f0756d0dc389866e1ce49e75975832f5ffc6b0f294004d5455e46d1498d,
0xb31d9779e3b2ad569812729294593c7bc2b5f1837fa1f49d606d18688cbd000a55cecc765de78eca,
0x91f96c1f33955b554a096d32028c9adca50004dc58a56f167724e23c4bd771e81b1a87a84d00173,
0x3eedc4a25d9f1c8b69b6829f77f6d739448be1ff470306c4cd11e7eadc2f2f400b56c96c9f77f1bd,
0x324004b935771e88e545765df5e57c5d6df5c875148ec48991650ee3c5866f0a54592c6d2de639b8,
0x5e6d2975b6829fd396f87fe060c127b4697348903d5d6002cfb4127001b26f5f77cc247e5550165b,
0x82a6f32400bf2b8061589be3d001bf6b91c926ef6bc267f66c068189be32001e08e1bf67dd385c00,
0x4b18e6e17d7382b7594a645817fa0281c3085d555a95e980f5b3da70f19fa5e32af41a8f5f67f558,
0x65dbc3b0da326d5495294f53c4592c5e57c6458e6e1ce839280ac6485e5055464002c9b2acd32516,
0x19160e07b0830758006e1b4738750ad7c4a63552aca67584b361a9d43a7dc99b3d49324003b8f1,
0x24db138df359232002d54a5164f17c60dfe1d5606d223838006fe086959f75936638c9b26d54f0c9,
0x529849d6328f464001b17ddfc091f96bc3838e51002087cda552499591fd38c938f400b3c9a7ddfd,
0x5cd8a765de78e7d69975681ef48864650ec3bd97370c947a0eb26cab36518219f75936639b41d57c,
0xd80012073955d6002d7b9adab70c9002c94a1394f56a5e4f59765867db60d62f3945c2f4002f570,
0x7a852488ec650ee3c5bc2952c45a956397d6e1ce3ec2b9f1c885cbd5564b5e6dd325d689c1303e1c,
0xd0117f61dbf00d8f8640015fb3e425784d0003670de1af84d19182a4602771e88e5d977da85d572,
0x15e5a949444f5571f92b4240d1fd9eafcb223e034a5001e4909a85796a525113d4ad9e8397e424
]

private def ch_1_1 : List Nat := [
0x804642f5a83d8de571f9674247f630bf04d000a57823885dbf9d9d32419c5261d689c703db98acbd,
0x74ec8671d6000f637aaf571f967586091fd8c12fbf0bd001916512f4d8ee3c6955f5b8739bc0ac4d,
0x9d8a54bd16619b27de96098228720e000a578238241492b67a758247e4380e511294007ddfd6c6fc,
0x7e48219000655525f57a90a4b556170015692e0e6557a54a0e000f16f076a557d6e1ce0acbd6a1a0,
0x85cf16f0644d92c619b27ddfca59b026ce54c96c69dcd83800a557d19242459555a9b27dd1196c24,
0x77acd5c8ec369817fa0281c2f0c04d4560e57ecf7915e22891782766b83d91c4d00201839e46a1ed,
0xee3c5bc6e12c6c9f77f0247e5b0394a057532895cd5d9a777ddc2da0e0013552970c2176b31da,
0x2d84a77d831b5fe92d72244ec3695578236745ae5f59c91c8b85d60232418ac004c91669d5774a17,
0xb323d000ec481948c8008ad76768b67b632a55b838a2b00136895837f96092e178c8007712e79945,
0x60d36515b85dacc769de38972a56328ac007920e6562b8ca3d5d9e6515721b60e001da778b65c9dc,
0x838008395692e2b3b8f16f1b84b1361d9b27ddfc6192e6c15f818e5be0a04ca6b69ddf5b96e00195,
0xab86f000ec8d9558ac003c5bc6e12c6c9f77f0247e5b0394a057532895d26a4d9691c80b2298b412,
0x65e795bcef9b9a567c6f134006e1b4388c200217581d269d4d30a1c0b06f72124b8892161fd9281b,
0xaf8cf5f1451b61e839837fa0281e4b57c347eddc0c83f95ee78ad72779e3049c959cc24b1578dd86,
0x5d92e4d46d57d795c9d978ddc92e579e4127256f59cef6de086959f1bc6f0004d5e57f729ce5bb08,
0x73de485d9c2444a5824722c8c9044a0017b65d7277976885ca73a1e0d1fb1bc321bc00b306d33c00,
0x7404a000390e111748006dc2a7211d73dbc6892c5515769dcd5b8008852e4d5dc73a1e0fdb75f2e7,
0x5bd945e24b55955781b36b84ac2176769e40bc752d9ed5ba580d5f974a7a0f954101a74592c581bc,
0x80a0733c4a1be214d57992d578dd7c5ee32128005815745957003085d9de8c9721bc006186f3b0da,
0x5dacc769de1d6955c8fa3b1b37815592d836055385c00371156d17b8787576a215d96e0013660dfe,
0x6cde05564b94dfd606f88195eb3d4883800729ce8396e001951298e5e96e5f617885ce878c212800,
0x5daccb35da779723b0da5e20e1d92c791b27ddfc2d8247e5b07b4e5574a07353269c4a0017d6e075,
0x1d8004d8764b186791b27ddfca58b6091f96c09b7b4e54c95d69dcd134001344a3b8f16f16e88708,
0xad72604e9272cf8044d5f6951da428e0b5524b62f4f63782d570b37e59d9ea1d0444d0015b5aa4d,
0x60ce91d8247e52f9094e2815943217000ee3c56e6f17f8857ea41ff81d70c2176b32cd769de5281a,
0x5fa1785c0073a1e30a2b003085dacc769dea54755c8e2309ce9757f6da90529ff81d8106af87d9fd,
0x80a075d5da7782f61d728f535a414a5c2255815745a4bb00cf001795fe4b895578f4005f57a8ae21,
0x56ed27c9276fa013e19d9b8004b9451b5837f9757695f791dc2da5f003085f135954004d98333dfe,
0x61dff938237e48197c0049ed18049c349ff8199d3dc3037892682769c80080a0792d870d1f95594a,
0x1964a098923de402800f8ce6e001ca8ae5597d76b32cd769de8657248194638e99b9834be72b494a,
0x3a476970247e520271b6b3dbe5654e3d90c2d8cc524dd2d44a001e47c8b66f949374b56f8005808c,
0x62acc134001284d654cf5ea17371b497d7f8857ea414a7fe07c2176b32cd769de606f8069f67f572,
0x59dc90483734452002c9b284a66593148ec136214b9355b98d656d25152760dfeb395f5c9e612800,
0x57d600d1fb0ca5e95c52c2176769e48f430245b86da7638a332248c43e4a16036002dab72de8f52c,
0x4d22b63d7d4f183646a845584128000d9e212ad5b5d29495165e57f729ce5b9954f2df60dfe80a07,
0x73dcb52a581e8520017f63e2b5f6321bd7b61134148006658a136cab57164a516276065fd8d58225,
0x5ed7f58237148003fd156506f0017a92d5714929b26cab31723fcda55594781155f6c81d59c6ccc2,
0x5f9788964b55c8900172b330f4d2cab557b45a2b582251e800149366186f5c984b32cab55344a516,
0x438520017f63e2b4817d33c004d9862254152928a917f72a250d1f92ed603dd124c8382be7a22400,
0x7fa0281ea80bc5261c7a3fd942257a92ccfa4129529ca73ac90d1f97edb85554e0c9f295db76d5b6,
0x209e4949557c9b715e01521a06b67645c9015c00b3cd33dd126b492169cc92a5c3004f15d0d15c00,
0x90c47dc3b39c5a5654e7e85a001e4730b6675ad7b4f88f1170a9c859c4b2d5a45345a001f97ed4e,
0x5f9ca73acd8acc26e17d864e215e06be09d7f6a10645700160231d08cc0f169f915c820c24e15c00,
0x26c4a002cf5207a002d54a53c63c5a000575cb16bfc9d7fd8715c003fd81652ff54ccf4a54ab26ca,
0x1285260d2f4d97a15c5ab2accb35723fc6f369816517da54cf1d4e2529b37807a57a06be09d7f6a1,
0x1d62b388c2069bc26e5d96aa16d960366c82999c92aa58448a079c96ce3e316d34aecab46cd14800,
0x1d62b388c2069bc26e5d96aa16d960364a692aa5079c98f831316764ada0a81cc15c001bcda5f695,
0x9c3d5122848f92889002cabb482b364e0697e96ad39bad19de0b2702d680f59d8a11bc005f695,
0xa8422065ce5f8d139cc0881678fcbb448f7206626b5ac378d10007b13e4f8759d3e19c802676c4d1,
0x642ff1bc003fd81652f2bfed433c5215cdc4826e6d0891bed51d52b4ecd11480006c1a739170020b,
0xb66829886c2d0327ea796b6bded9a9a533c00300e71ec4f93e1d6c59da00de031c9314890018a,
0x37a7e6742d8769813cb368dc84227f2c0b0000ef265302262033eea37a7e0b6982cda37227f2c089,
0x224b02709938d085604f89889001302c0b66829886c2d9fa765ac26725ed031a5a026a6bcb0002ea,
0x7ed179686f14972b32ffb2acb611812257d15e2b5fc4a000dc9b9b482ea11d422065ce5ed7f0ad2b,
0x6d04f86857000e3561af76e0369452003085d9da778ea129887fe07275834bd365eaf87d9fd091f9,
0x5e981be1f67f6f10902245f1196852271306966a6be8003057861b4370e226c890017d5f0193712b,
0x4daff5e9877fef87d9fd14824089177e481c465a9396707a4a09b132497d900b0001fe819834daff,
0x4daff33c0061f0f72934049c95ed678ad2c2cc00bc4b060e0761f0f72934049c95ed678ad2c2c000,
0xb32cab56cb45889580b0650cf80a072cd22661924d98f4acc31ef11979678fc340c9fb2240060d81,
0x8fe4a04892900b3001f77f417975b80a9c8475d06903a8a8b30021e87c75071efa6720269fd2c000,
0x17b065ce3445786aa004c4f7be2c0ac570019d3e59c12e68344005808c2c0b308819c465d59c17,
0x81a77be1f67f42d0902245df99fb110e16715e1e8621f1d59d071ef3e48f5ac4b3dd192bcad53457,
0x5d598bc5156508900196225385d59864af13712f4d9945bdb45e98f9e6e89f457b26d54ec57000b3,
0x8ac347ec197f43205e572cc00bc4da650cf7f91566122641344b68963578229b34e8b05f4b000138,
0x2cd8333eff3a5877fef87f42445df91d8819397e8897c0652b13c7b89a4f210b30020281f0f729ce,
0x4b18381d677270f728122c0006167515c89b32cab56cb2c0b34d92c60e0759dc9c3dca048570017a,
0xbc59433dfe580b35062363598b90b30017a63e4b489556598d888b3000b016a2b60e07c3cb000136,
0x528d1000bb581573dd3245ad5b29a92bd6dad46b0be6dacc247e4391ac00b32cab56cb4a5165f0b0,
0x5bee89f4d11ad7a63db44a6181d59d7bcd8565f6bd2f8a644a0013688d837fa0281c6b1ac005f17b,
0x9094e224002f5e41ac003b507660570004a3b4f082573765de78da6680572cd386297522598bc4dc,
0x4a6a883ec9b2986b352f1acb66827622578528a519242b3d5e19000594a52940083a4b961550d5f9,
0x92537e55557242294005e1b3be1fd78253554890012952ac9b2978b360e1ac007fa0281c2f62030,
0x226d3b44a52c56b5724d294007b64257964a867709dc82c53226eee7f6c8061616726f2c400be1fd,
0x8e1d673dcb2104b7264f098510de762f4008763013efc7f4e70920a7ec77964b3002c9b2aedb34b6,
0x9a0b10020a280e541c2158ec88f99c12e6841c007da4a563139bc0f6721d41c00934b3672119995b,
0x190004a0bdba96b1e1f92da425555b3d4b1be2537f4b1000b1524ad9dc1441dfd085f0b223e6704b,
0xb55b25708290a5b554a5002c94e46b000da191811aed4621ff0689d296d54ad162c578976f87f60a,
0x7ddfd6c82145afcb223e6704b52d1d56e68998781e0007e64d1e11d002f894dfd2f400622902c400,
0x4acb36726672dd32704b724847dd490989b2daa51e000554bd1e0247e4a556d1641c9b052a11e000,
0xa84b3792422d95e5249b0016b572594ad682cc4c724e7098c7a94b30007890a385acb5934a557116,
0x81c1a2758152878374f82d49b7ddfd6c82145afcb223e6744cc492b7315c19000091f9295168289b,
0x39d08211b138e0325949695ed5ad689649b000ce13d0356c84898780018ac15723fc645f86b2c5ff,
0x26c242820a7ed031e0e7420772125993ca81dc001ec7893c78001f77f421062fcb223e130de2d878,
0x1d464b32cab56cb4a52b459887fe070689d474775f98e418fa605b3a386400134641813ff0665d06,
0x15f085d97f769de3a82b1912cb55b27ddfc091f96c15c395e42815d2d932735ed69c4a0017d6e295,
0x2d9ea79198c55973b0e96655b502442d59f74dd76fda67b0770025dbe1fd828640004a3b8f15b9bc,
0x7e7129351d091f76a2ea5ac717a9a677e7f0ac7509dc8a284804e271c400751cc1ec8593c780002b,
0xb5d2c5f5b819071570421e1a87a9e4615a6765df9fc2b0b67e26e272a48593c640000f04e1c26c00,
0x25800605284d1725be9c0e0f567c5199a68090357ddfd99c186c66fab200258710009d4c533b688e,
0xc55973b0e9334b239ab26bc0d003145bca00017e639063e8895c99654089000711dc77002d5458c9,
0x6a1d977dea0ae951d49b89eef224777e5fa090237ddfd6c848722f84582768d669fe418f80da70a0,
0x7a28559457000ee3c56e15dbc5fd35621ff81c1a190ea3920466185411425f5b8b7496b26f5771a6,
0xbc70f5d5e8c812e5a16b39035001ff818643b6f1c3d757a285c80770017f62135190003b6f1c3d75,
0x724e2099b492936231fe60ca50012c4f58f224007e4247f47706af89357a0d53660dfe81e5e190ed,
0xb557c1a9161d4896f167724e2099b492936231fe60ca5002f5b5516b99627f46a4ad7c1d4896f167,
0x77d7569b0f81d31ad58358af47f6d50b5361a89a1692b2258559dc99ec26294002952e4d562bd1fd,
0x4bd365ea5dbe1fd6d8a64d540640a50017c63c75515b4640e2364fb408a62724a4f85529800295da,
0x17ab76f87d9fd25ac927ea0215317a23993d752a602c3efa29800390a57a23977d754d30f81d83,
0x7d9fd27d314cda6b688eb5ec9a82f77a30f5d4b10020281d6bc3de85d4b100135614a64d942648a6,
0x59dc9388262324a15c00294a65f0b15392e771e827df76a175216d57a8b029400614b160d365eaf8,
0x21088a2a4f89c7b294003b4f0826f15f8a57fe061dc577d9fdc3ce45d5e8a1559b546a4592b225bc,
0x699df370756d035002041e078001d97a4a60017e665405d5da7782b2d9727a8e956e4467dcb74c51,
0x3515d7f191ff81d3560d365eaddbe1f625ac9a81dc294ec29972bfd905018e5ed501e1a879198,
0x791ea615a677c2b0a457371156d17e5d6359b9a371e819209d18c71a28570017daac7539e13bbc57,
0x294005d4cfc3e071c400191ff81c1a60ccf4bd36bc97ab765dbe1f67f496091f97eca6968785c9a8,
0x3ee7c720731224f15c0033ca580a07b9ca50013650992298005ea5d9624b6d8737203e518ac2bcd9,
0x71dc8364732e24f99c486c8474f54d350b0000573b4f07a239765df1c4a6b7496b24a55c91566295,
0x9ed1b2b0924c8aa000e23edb29f1c893c732c8004592c581bc8a0b10017a6d25d388fb6d9bc9f1ab,
0x6418d4a0b04d9837fa0281ee70c0b123ada4ccb22aa282ed6055e862a8006c9f793c9f268732a9c8,
0x51840000575fced3c2097a239765df6157c6a0710ac757a89b2a996b919263d3615c003691566122,
0x720d9a1e4bb9ed22e16f49d46b3aca0facb100004d9837fa0281e872c6d5b26e75bd415e24b0f840,
0x15d2e4d57f3b6097a239765df5f1a81c42b1d5ea26c405e98f6d25d51522388fb6d98380a076367c,
0xbe320818aa0012e4d5655fce43c2f458ad57f5161a8896f167724e209a4a231fe60d3616857001dc,
0x58ad57f46a225bc59dc7389b42b075ad4b0001a677c756d0e23edbc68dc81ce4f121b24f6e61a9fd,
0xb7496b24b24c5a66a0a5766f65ca851c5155f5982a8a500165bd0e42c80063d7c2a93151d65392f4,
0xb2a11597f131121c869a71b9ca50017a2957f191ffb76f87d9fd25aa07e424190003b4f0824b0,
0x1005719136299837fa0281d7f5aced3c209391689787b296d5226e62c567727207f413098379d835,
0x25916b99653a8e4589fdad840b758f5f05e8ad1e5fc40001362998364a071798847840001ce0d594,
0xa567e5aee739168565fc9304872017692719ee2a9409207c0f1964007c007d9fda81f909064002d5,
0x4d98380a075ad883a8e4810f02941f001b85e8c238af87fe06621603b4f0825d0615a6765df0c075,
0x55c0801c8cb6a474cc92179f77f5b28a81326e460adca199fb0d013000402c9314ceda239161901f,
0x4d8a660d927fa0281d883b4f0825e88e5d977d7c1b9c86a1a3b9c757a8d83ec272b06c92d324b08e,
0x2a4898e7f23c8c6b0f4a04afbcb17bc6fabfc816410223c0009a7b0c03181c6c002358d02b10000,
0x7ddfc0901b065f996a5c6d86c8b0c31a933b688e4588fbcc305827b9009223c007fe0795af860c09,
0x8b2351eda372256120aa000ed3c2097a239765df615a8a54755f2dd25ac91027c71dc859c2c1cc48,
0x3020b5808c1963f9297dc4caf000aa810822164e9597f1edcc2a8006a1a677c751157c0664e1b02b,
0x4cef2032da23a626b0b05c8ec3a5756657e56e1d42244220af002ff641505018e2c000811cc274be,
0x721f0a9c87d01c001852a8e71047f9397f2bda8699d977dea1d42b066351b1c968e2c9208c18e81,
0x60c2406df97ed2f9681cb5496b9add2757f3aa2b5f013002c92bceabb482274b66a1df93a0b5808c,
0x4b16059dc98941207c0063e2b5165560de483da80700007ddc04db85e8c23888f621ff81ef87d9fd,
0x7701c4d9837fa0fa1da8791ea5f1a67641f23cbb58157a181c002258dd9850d6f5c9753b08f00116,
0x340c9fb07c005fdca070b2596d53a8e44597c589fd8aeb64d92c389837f9677248c09a4a07000,
0xc81dc7a23977da81b9c8b9c759f027362f81625707dca1dd941c56f5058d1b4f9660ab371462b06d,
0xb9449180361280d0d4134b935070ed3c2095f05e7f46d30a2b1d5df15e39034004d9837fa0281e87,
0x20436001de0d4350017055a7d948107e4050d4004d54563c1c001836260704c000040200dc0705c6,
0x9f4107e4390e005ac5199482f242b35243e0d80065435559735ca4b9491466953605877fce908df9,
0xe0054665267d55745c273db7124000d8ed824b219173765de78c217fe0669975682990c2f1a5d6f,
0xb281c136cc0d9c378573779e35d5a0126f13bd709f410945f9820390e19f464360016f9f4107e439,
0x555817fa549e65ea215e560336e2cf3a2976d8169be1c1717d3ac16000ef94603128005e81316ac9,
0x3ad98124005c27d041f97ec05939890c0324bc5ab26ca0e44db32cd5d4384659f128495e5787454a,
0xb284db3175bc56f1267d5e0107e4050e438939190c19fac5d10bd55ace5b2b6c56c4e06e66817104,
0x49c9681ef058f0125897fe4e08c217e5fd0167d15eccc5aca17929180005d56fbc4570012f16ac9,
0x9f4107e40593989168492c864a642112400b3316b29654a4f3179fd5886d001c378573765de78da6,
0x9e277064220a21c05800058f3bd1597da01085a6a6416000ed3c2095cdd9779e369812725a01b457,
0x712f4b1a069df0d7f419088288703500173765de78c359f4125e4107e54e059a0806f4bf606c35fd,
0x2112f5287a5e09c8190957db817dfd806fc681dd7acb71b400779e30d67d04979041f9538f668201,
0x5386d3d816001f9090237f5ff81b2062434a8d2f9345c394eb254710014e4448193a5296d8961d79,
0x8c21278697f4eb4f41b1797d968e1878552e9c9928260d400b26ca55acd058355cae97691466871,
0x596f4a30f36a147a4c72396bb6d84900060125700d6ca136cc05816002d51692949516625ff63d79,
0x718f625ff93a8f84823085f97d9fd0141b178f0384355e65c125e19f17c8e5df878091564802400,
0x6257906e129699d2f21d22450304e80d4004bad87a28f23ad72c95f8198927926058000d8164b935,
0x38455024005cd8cc12cc0d8003ac165cd8cc10ed784dbb3316b2ad557d658185a4a4f608c217edfd,
0x95ddde5d03504d7116aca0d92e4d6d87a016a7c8e63d5f5960644cf7498217f57c28c5e87a4a,
0x37db40d4002c95f596f4819793cc217f4a206c5e92a5c3545587a55065132792604ea26e1b63a016,
0xac434b9dfb698c0715d86d067358670001b1785f970591610f180007f64a1785f230553f449002c3,
0x359b69705b0560491da601e3a054009dd60248491b5b86d0673585b6da5c1c400851ee6986d000f3,
0x17c493ace8429665e46d971b6124002484912400084a37f64a1785f154563f477001602486d6e1b4,
0x3585919d7a5c471948080543f054003ac5c971794285e1b9f77202719c857e64d0d067001fd06c5e,
0x9281600177b61da7788eb5d74059dc2d845791ea9397c62430879260d4b768477818497c06d6e1b4,
0x7fede938230849d7e5f67f45e05916b548020c7f430150009eb70ebb688e5f6d78787f3ccd528855,
0x1785f05816002d5169897fc681a53d07000136ccb3527b3ed26385d48c160012e4d415072df62413,
0x19832994350003407dfb994660d400b498e4817d878167f4217fe066255361cec3695e6cde005800,
0x198005f574878499d9a00d4593a1b8775c569c6600091c195e241f2908dd6cc49001cc0d610311fb,
0x375b30d400774b769e92851a01b4008c92066867000663ad01480916399a34a763b0f56815e67dd7,
0x35866000217fe0662430bf5f0790b67b46619d7d5d21e1b5b86d0d61643568276244ff578907ca42,
0x1252019d01668913b0da9288a058005f5748786612676929a0ab9c9730c5124005e9609706d6d9b4,
0x12f45932624469381c0001cb284db32cd5c927b3c160d5fd235ff8182406c5f62430bf5e42d9ed,
0x5c1794f4f606e5a304a23a24a6e050874359de0c0b59e9d8df684160015f0788b7263c31822a9835,
0x3495e3d5d12419f9d84900174c104600016071740dacab545a4a58904dff81d0108c211a09d7edfd,
0x808340bdf974a7a199492d9e43d94e124002b4ab720f556ccc8d8df0a8b78e866002979d9a016800,
0x874340ec110ea4d4345c561afa35e06e19a48c3b00067480eb6399a279667fe063b0da0c0491e981,
0x198005796a524f52b4670007a54d8e66a363b15e19800792af3d8de6194e7e5fa6742408df77fd59,
0x1b8007fe4e08df92091156c818d9e0369b31b4006246661cec36981808340bdf974a7a19e36781b3,
0x8c212782528df97f5c93d29206c1d6da1c9700f8759d3e19c12c6e9a1cb56c090018e5e1533b187,
0x966c15c2176769de05b1649601b26ca62aa45cacd1181c1257d8786d624301683b2d9a019a06,
0x6e295358c16d93d95c7b0a02771d238e04c211f72d61d52488292760580092e5b5e884a21096e015,
0x2b8256e295359b6932576c17a0a0168e1562d660551a705800a2160774b769e926820d8589e09400,
0x56d75769de0c02f5d01cb6c16b6a93a148eb5da80849ebd5fd5590caec1b92db69c179058005c27a,
0x6a20d0849c7d9fd4b55106d7577adb27974b688eb5ec9559590e24b432bb5e5b69c03b001284d038,
0x5d1de118006e1b4359b6932576c17a5e13b424846ddf7a9c5d0b9c84b4275d43876a7a0bc2e00131,
0xac1827fa02669870d01f5adf97ed20978f6446fb5f61e0583b5c02e1192f51175768300941600177,
0x6083b0ec00095fe81982084697f4b23c2d54f46a1240057efdc81fd3c09617add09400784ed36d14,
0x236781b3198006698751175769de0c1739f9e80d16b7e449b6e85b688e0849e7dad748559190f3,
0x27a068355e6a1a677ebd3cc306b959a11fc9fa4960ae702cf094848720271b800a15e82795c4846d,
0x5406d1b9c38e5df6a0307aa7e67c1272434b9c2f2b6b76cdb99a01b171f7485b12151c1b40057121,
0x49c90d2e70bcadaddb91b8217f41b9a19fbfd30605fe5786e002065793e67e6806df79b1b11b800,
0x579a84f8f35bd595a2847da4c60859ae8e86e06d00021bd5f642d581c4007a1c38e5df6a0307aa7e,
0x7de6c6c47100131b688eb5ec95546d7e4230d20d9f9a677c301b40056cf51b5946386e5707181a0d,
0xa2ff5265a67c542e6681c40081a9957830af5499f9b36e4ad0d01f0beb32a65e606ff4a19f9a01b,
0x8c697e5fb56ec9b543253d3d6387b4a25e60477000f51c423085fd06c228701d92aae7fa98604ad,
0x7bda61c400b6c6d5ce91765de78e753c209049c96987159077a66bd0c1b39f8345a9f94a15b1b400,
0x16c001dd5b22c8f000231c60623000b26d54a13b6388b001815aa021dc00090347f67ec803077dc3,
0x2cdb309100025b39e870e3977d6f6a2e70be887a8ad6e01267dc9adce86e5b69a2571705b5e504,
0x9a0ac0013067e6806df77f5b10866c24800b26d5b2c8b53d817fa026518e5786bb3c910945b7705b,
0xbc8059f495000497a1c38e5dc77da80c1ea9f812726e70bcadaddb92495e7fa06604217f6ff06d9f,
0x3d45b55495124ac8e5df5e1b30c2529f80ab9eb72b43b00173a45de9d4f0269fd250953f97a92e52,
0x59a3977e5c7c4306d9b89f82fb9cadaddb76d50e1b4005f4468792f0ecec368661b48c7e5fb0c88f,
0x650af00177b608e7a2d7bf4b27f98225400639784486d5ded8239e8b5d26bf6062786d0012f1245c,
0xc1ea9fae72b4b15d59f2b0da7445b16c00bfd30501875797c8d8b10017567cda744ac2b0003ad12,
0x674309f8a997981bfd6f9f4068c5b46ea1e9002a2de2a16c001b4954bc4927a067a1c38e5dc77da8,
0x3a4f52bc5b5ce91765de78e753c2095dda0049c9269f77f5a64be8b0849408206599b83cee3361ef,
0x173a45d9779e39d4f0825776809a7f5a608494818f3b8def0c27e2a65e606ff22d6f0e27d1b400,
0x7a8122d4da780b36cdb78791c5f2dd8d0969f1c80b0487de2c1a86d0019a5d5502d40090e365f0b3,
0x231f97ec3216c6d3b1872e173779775d6ff16c002552f2d4497a0b80008f1b4954bc497a1c3771a8,
0x775be7d9e4107e5810e08b1dc00b32ffb29811de0207e5e1ed2b5f21e19877001875d6ff1b400,
0x1eca94aeb35f06787866198005bd9f9f6790158122cb85555e94a005e1b99a0b9001e0745cf6dcb8,
0x765de78cf0825a65dc127252f1b4ec368773d4af1709e81a990c27e0d01f0bdf92e6ccbfeca6065e,
0x7ddf117db6438b10007d7a99f2e1551ba4b5e07d0016b3cd59a12491f47d001502c58e19c005ce91,
0x86c67001552c46e5aea01929c93059016525eaba3a1b82c400639786de5c949b502c059269ca8085,
0xc27e0d01f0bee77e4adaddae19d6f1f5823c0b12e19f671ea5aea07f29c9244872005022520a027,
0x9f9a677c302e4000e15ca718255a4ba117a3cceb6a09e834b1000f52bc5c5989e81a85835a8699df,
0x8791c0499f7257c8d27c720481cdf77f25e06c5f6bd829725a4410ea041e10459920ba000230d20d,
0x19c0023cbb5bcb17a0b5369e02e0ba2c4005413e650d23acbb0016f2c5e870cb36a18e5e1b36ddea,
0x177b608ea15e8b5d260849e7daa03ad825597a92cb10012f4ceda23ad7b24b12bc9ea14b536867,
0x59850ec5b199312e5f97ec322c53319eda238ec3a6d7b259a1b481402857a17a085f6a825255816,
0x19c003b6097a23977cb36a0050298e5e1b77a9509710e67db6492942dc5b000ec3a4810ec0062588,
0x3b6097a1856a0b57a8daab012725af6e45b56cf52bd7d879b34d26867c5b000b816c5b0007f208e4,
0x729c27857410cf2d4004c45b5ded87688eb5c45a81e816c004cd3fb688e2785fb5ec9a803b60467,
0x6ccb50005b2d4671a2d5b82d74f6e1b606932c5b000ed3c0951789f1a8e44aec9bd43b7a23977c05,
0x4b2f59c33cb53ae1e5f44b002112e27356db74a0bd000af5f61e2d59c12e119a1b312c004d28e,
0xc68d9f813618eb050002d8c77244c3e04b6692053d7d20444878f5524a192aaea620b0b5a09d844,
0x275814df092786917d3d300e71ec4f87444ba8de21d9d131c982c26a964a0661e050569725a359b6,
0x889a9f61c87857076ccb2ad592acb4dc3b17c56606894d18e6cdb73f0140030819d76b55da3a8ff,
0xa05b3079c78d27c05800059ff81e4e08c217e5fb7d9fd6081b16c143b4f061573779e39d40504819,
0x3acf75e8a396a4a058ec0eec95d6cb25acc05800604cfbc8af22d759f55b36aac5cc96a72a027cb3,
0x5e04b00291199733c2751dc9a7f4af250d339044001ff81e4e08c21279f67f5820141b3b4f066185,
0x278d38184bbfece50181b3e5e57873721e09f1b31005b0016fa70050e0f52b59fadcb86e5559a252,
0x230b27ee39771df0c9a80c1ea9f812726e70bc5b2bc8f780b36ce349f1c80b0487de2c1a85b0005c,
0x2eaff501815e1b397a4b1cdc89c5a3a804021c002bceb3dc8f5e9942dde02e0ba33d4692c3e1dc00,
0x438bd0019c67dea86d5ca802c7229c9c405948bd002ff5013e605782289092e47020ba0008f780b8,
0x225216c001b8b31b800a8064930593a2616e1aa774be0018e5e1b36de5c6d4bd2e15e9926c1645f,
0x698b977dfb0c0329fae70bc771716627a0621cf52b6b76b8ba5bc7d604bd1b95ca80bea72495e805,
0x56d587a8f59bd9f058004c60d69a3b981aa8b80f8a873385a36b23a1b8003c20916edb4c6da239a8,
0xb285b655827fa023aea90d01f7ec5c5989e6e25e3a0c16da4c95db05e1405be791b95f70ddc2cda8,
0x4c6852bada239a80849e7f67f980eb3941b69e70ad1b6110005dd2f0586d3b0da451986144425ac9,
0x8e17d054007a044118952c4440012f2595c110e42caf5a144400195609567fa0281e840942f3cedb,
0xa9c83ac2727a198359d1b8002b54927090b585b002ca55891056605e2d3b449c836d66b5ac240df,
0x3a15b0e1b69ea4c95cae0a1b00552b1ba1e09c2e71e381305b8750903c9b0e9f787276098150017d,
0x77844631734bde13b514ac0db655825c1fe80a0766987a201f0bd6b0c2d4bfc8b6e25e3d911bec81,
0xd202608ed614b9054000519263d9bb74157e4237fe060d202608ed661851c4b91993105000059da,
0x34038a703a000f52beb767c5c6e4bd9a02e002a01916b7f1f0a7048720be016715ea520580008dff,
0x878926cc4c002a01924c924590200b9497a3a2ba6e05b000120b9c913000660167a8120b9c905800,
0xa043a3d6b767daf2e2645784c00206a146d15cec3683a3d6b76b81616dea0499f131c92e17d6e55e,
0x879b316c00624320c08b9f82fb9c4c118b1130004bd33bfeda23ad73204c086f67d9e87a86d15cec,
0x16eff4c0cf4d192410eb6398d174d05f6efade1ebc1b33f05b0016f5d43a36aac3d4af6e59f5f668,
0x7fe4e085f619c71002857a0217daa01b800b56d7b9ad819800b24c8bd83b7a1ea5dc127241c2785f,
0x5dc6d1dc0008c157fd88054001c4153b4f0825fb615a677da8131ff81e4e085fd0281b16c4c00188,
0x7e44c7898264e073b0e90ed896687776a857a0217f55696e4b2117a5e500426dd1104617d3f11000,
0x825851789f1a8e44ad598e5dc77da80285b16c007898264dfe81cec57d891dde8130004c466b2415,
0x7a95b3d4ac124007fe0793823085f97edf67f41b16d9b1c468b56e0b5d3db86d81a4cb16c00ac0f0
]

private def ch_1_2 : List Nat := [
0x49c9b9c2fadc16085fd06c9f12c16002060582e2b17d6ce1e0580063d7c634497a1dc1b5a83b236,
0x254f082585231f97ed2fbfc32126dd25adc2cada239e88e5dc77c6d15da8320303b0da0e9ea9f8f5,
0x5cdd9a25a669db56cec4518d72b449000681a8f0110001bd26b66dbb702e000441305b6258822eb0,
0x7fe0793823085f97f5820ec1b5e25c11137c249e3ace55f5866da1e814495d999368b5050003b609,
0x2707e3c8a192854158fc0b800380b505800051900598a136cab5534b2ed76398db752b0b98904d92,
0x110521da24175b74c1c26940a0027f0b67eba96b2d9ed110001f88138c3b001344b58e5ec5d87816,
0x19b789885db087fe07769de938ea08c217e5f67f40a5c882b549d06ecc4decb17c2e611810ecef,
0x45856ab89e17cd6a6028971b60b99a1f8810ecf233cad3ae05519a712400bc5814d12d150993802e,
0x7e5f67f58206ced3c20961573765de78e7569977014127249a064229f61c87857076ccb2ad592acb,
0x9c40776d306bdb13808a91c90188f246d24348070001b0885f870e80a0659684b001ff81e4e08c21,
0x605fe8083407dfb978a91ed2b63d7c224c101eb5acc2f01c0012df77f4208702c0a1c892d550f808,
0x65154490b71880024d5e3c9f367db173c5b00149af5a56c66c13000561af7cc4b002ccbfecab56cb,
0x9f82facc395aed516c4c250d818a009b1b116c0067da53c84b9305998462661ac79cd66e062000fe,
0x188d816c009b1cf5786a0006567e007095e194003c91924c395aed5132007bc94188d819400ad430,
0x265cf1940067da53c94924c62001f77f421819f016c2d9f8656c46a67cf2464930e56bb544c7bc94,
0x6bdfc0e6d5930061662a984d6690040003c2b647acc046b8392a6d5380886c6318aa63690040015e,
0x94a5c5543e6d949a2c996619773d5467c704680400206a66ae0c24a9f9f00bc62196bd524043c919,
0x1d6f9e67dba0107e5fb22c380143216c1b268190885f87a1c0b01d720040849e92856ab8d6a6028,
0x197d3ad13654070021e872ae0764a018003b4f0825855cd96765de78e75699771b5a0049c94bef1,
0x9e1a4102f25a5e8eb9d19769d460a0004ac8904000779e39e57768012724334be0d0849e7f41b,
0x38ca80a00006c1d084287d8523bca807400a8ed6064220981d8701d000690a010694bc8be5a5e028,
0x75f77f421836a3b59a80804c24c28240f22a11c1ed2b0417929cc195e9a05c5c870f431804000ef,
0x28496240460a915c1fe809e1ac0db0d01f7ed6b978f6bec075caccb2ad5b2ed749adbb646fbfd87,
0x1aed2b3927074003811c2a473720f3464ab251309ec9005c0001f2070ddc6a00a00131835a801c00,
0x52c406cc170017c1621e95c27080002a01d7cd5e4c2cf2b6ceb28f2b2c4b0fa5407c006c5b7b26cb,
0x979f30a1614c2cfb3acab2c4712dc89527105c006065e07ce0470171eca91cdc823cf39f1f36e420,
0x5ae843cc1d002b025720615967a239771ea765df231f97ec12725720c032bfe7eb9c17bc4ef6081d,
0x5f00b0221e94827020006c4847cddb7096b69519b9cad07c00414ef60a026c48438c93586a37ce3b,
0x1cdc83d9a2699df76ee76b8084642063d405edb38781d001502ed970800052c406cc0b000902ea47,
0x55f97ed770c92f07572765a63b5e13d9828096b02800bfd904f81d6055e80a5e07ce01a91c228a9,
0x200b4658f080080016b3ce848ecf02941d000ed784f660a025ac17001f77f40a05c664c685836c9,
0x2c006055e9781d7a9f3049c902ca902008000f04723b6de4b5017902c001ec73721a33e48a6b9b9,
0x9501d000664c68583407b25774bc1761596699d977d720c2ff4fa7eb9c08415828ee5e076540a04b,
0x540f065d945e4e8aa6576d81f001050a01d25add63d79540607d98e12ed2b2d27b381d002c98ec4b,
0xc2ff9f81d60981bc40a0025e0741fb754025ac9b297b5e2ce87a4bb3d55175f3381b30740063c5e,
0xb609523ad71b81f002ff5419202c007fe066240a091fb0c80bac095095856592f8e5dc765df17d72,
0x1de78e75049c90642201828001823c209bc58107c0b5c9d99d5a626931080004d00b6380b00177,
0x4bc5f27808095dc07408000664c53eb242c826f11b9a66a1dfb9c08020008ee4b5e9793acb06602c,
0x779e30a283049c90cc19018080013e5005d07400614207fa0281d890c8285c808118952c4080000b,
0xa283049c90cc1901806000083b5e1ac017609fe80a075ac664c5a80c95697a4b5e6691ed1c07572,
0x85f6148070000a08c217e5fb7f41b02196640edac1827fa0762432978065caff118b101800779e3,
0x81e4e085f66083b07d8102c070018961eff118b102000659903b5e105d2d6099380a075ac07bec9c,
0x180001eb02559602d5061dff81d8f93823085f97d981b743bb249601c0019931b24157e407021ff,
0x3580729ce0241401006789887fc237e471b56e0b5c66b86d81a0cb04069010000199a01d725d5de,
0x1c00669995d5da01ad823ad71c57f5f952018004d8a604d7f4101c278060000100803701c171ae5,
0x5fd041c6d527916018005ded87788eb5ec95c92c4a8673b0da30413604e8ab0501f21d9599c6c673,
0x180036aac01e686e45172408001786ce5a8d5a371e4818e8a14c319167e5b0070000601d3629813,
0x29977b604662dda7788eb5ec90ad724b12a2c81377104400b6105815bdeaa70383d59f021995f952,
0xa38166bdb7265b135e2793ca4bbc379ec09000ec36981a393401c070019a6657e54808000067297f,
0xb5ec9b292c4a8672cace04e4e772cf4117f0acb6105ea02007659405ec7526c096059147c07000b5,
0x9d390ea810977d9fd6142445df97ec0601d36298135fdca41071b549e4580600177b61da7788e,
0x659404f97b1d49b025816451f02400084c17f4643a0fe7a9bc3022c09853afc0a001ca08c717e407,
0x96a350a40b68c782a90a6f0508561d6859e37c0c001c77224807a810321d1410a2a8481ce4f02c00,
0x64409001f9032f8c50ec3bd9647d91a39b17ddfca81ea02409001f67f4647a8093b0da607142d65c,
0x480067c3c73e6f92558040001e44e9367ea702d10a7a03000024247ddfdbe3143b0ef659b147e8e,
0x2db168e731e07c2a90a054006e45172414002f8061785483a3d41067db17f26f6bc100015cbd4e4,
0x5e1b392a5c96a352402902d2468da11e2152a9bc42806000f567c149a1d55e1b35565c96a3596c29,
0x2d82b4b12abb413614eb2780962d723b0da6056fab2816b80c7e5fb028127a8107f4150e9515488a,
0x24005ded87688e1152a9398901c00789887fe07018664c6c901d7f068a602177b6046769de23845,
0x8186904cf308c217edfd288c117a4a3a0d56f055a887506407002d5b82d74f12cb86d8625ff1a4cb,
0x8c217e5fb7d87f0292c20c8043006000693051639483028005ded8118077688e7712c4aafd596f4,
0x39409001ca93823085f97edf60292c20c80394070019b0192e4d57f729ce024074d98904dff9389d,
0x29dc785a66aa7f7c43f6c25b3a0860280055afd96c863a1b0795eba09a777c0e0ae2d0280020c80,
0x3ace5619b056aad776055f19869ddf6a4757c42b5662d0986c9289a154d5028002795d4c9cd10da9,
0x735aa2ddf16c0e8365b2691c895874028003ace5661b0569f102c006092e4d6125e6f87f4249680a,
0x4b810001dc70de18e5df6aa7f5097c5e4753c02772048030000240aa80ed825dc8e5df02c9e57532,
0x12c029f67f2f8054ed3c010214163ad046600a0009e575327344303016001825e535054002c812,
0x580005c0b2795d4c8ca7c5b06f0e805c007e1fc214162795d219323a0ca6edf105c003ad0466016,
0x1b24a2685538417000f005d16278eb3941661998261fd5082427dfb5f12e2fdbbbea1cae80e2825a,
0x7a816608154b935be1f67f57c091fb1d65a05c9e45932574ca7c5b06f0e8058003ace5618bf87313,
0x279164c8095765b218e86ee0ca09a9795eb619a72fddf03aad0ae1c5f009001dc70de18e5df6a02b,
0x608159412e4d612be1f67f6fdbd0247ecf36a0093ace5619bbab6055f19851da777c2b05c7502400,
0x3b40a278795b1164c88e73472b680c2c92e4cc09000eb39598261164fc0b2c80a0000a0595c04156,
0x2982056129680b77da669d47028000ac171d40b000f04109f02800b24097e5fa934247ddfdbe015,
0x4d98904dff81c0706809b56d74b116b689eb6ceb39586261fd091fb6ee0502ab0ab409001985097c,
0x24000040200dc0705c6b940d0100602577b608e7a2d74a9897fe07a3d82254f082531bd9a801800,
0x142763a026184c16edca872a20240a3b0ef265844b4090019a5f9004d18402800605934d17e5ed14,
0x3d8c11a0a23a24a6f0500d61d9de6b6782d3667668409001e136dc4ab61259677674f60b61d6800f,
0x5380a001771198c779730dacab5501c11374e92c4a9795c18981ef87f582091177ee5a0249d5fdca,
0x2dcd028005756c9340c001a00f615925b06f0e802c001e94a5e2f87f48d091f98055d8a5a0790f6,
0x1ec4f93e286c80b0019b5fd76c21da778082dcb40ad728a4ec36981029e2bb4ea40586ab0446b9a7,
0x6c1f803800735a969e23a6cdf5f1a47202a02d4a5e2f87d9fd6c0247e4e820db21d25602c006494c,
0x5249003ebf048b77bc0f0009a251fd054007e64d1e410000430e438acd190b490a5c0f001bc3a1bb,
0x48003b4f082573765de78da0698575d67dbc58102c0ea0a9b619989d41010c390e0f3acd192b415,
0xba5da2dc1000173765de78e7da6da65d5a00e438660f34659f129811ea11579cf6c5fc565ef7d4b7,
0x528e1470da6cd9d2221a02c0036ead618df6b118681e38a6e97682b0480003810a0812ab586a6de5,
0x765de78e7d69d75681e537e23691c85f02a02df9090117de286c809000390e11967c4a6061102cd1,
0x56a05775a702800278094d9164cad5b26ca62607136cc244070680c0280f5c18284810735a904973,
0x1e88a052777542d5545a96c9a6c51c030005c05702c00029f606098931325a5a7815cd0380a001b0,
0x5f09ac4ce19299d1561803000b26ca136cc2457502e9d014390e11b4851928d976459f928ec36aac,
0x18a5d40bbc69d604059580e4a14f65cdaab1b30140012c383c99f9ce116c40e002126800c4e925,
0x9f8a95adef016ca0e6cc9f40b014004e97cc4c75928050399a5f94101400bc42e604da4d12d1500e,
0x6080a003085cd98765de78e750292c45869261f67f424089f97edbb815a7031823c209411a6b102d,
0x6831202c0002ed5b25d2a75b06f5f654af85e00b0012c4593ab24987f5d2091fba75bb02c00ab4ed,
0x2eccb2ad54e8050018a5caa43b181ab00b7e5fa091fdbe0985e1164cad5529b0568b760aed7ad04,
0xb940d010064d92ab56ca5dc467783601c00024eb394464d98961a0701c1a0140a66d7f5d9da77808,
0x100803701c171ae50340401807624137fc050040000803
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1111 71 0x40000000000036800000000016ff000000000037fe012480412410000412000000410010000ecc24cec00e0cc000c0000ec80c0044006000c00cecec0c0ce60205002020432000000000000000000000000000000000000000000100400001001c04014000014000000000c004048000040000011011080000000002620232000491c003f000000000000000000000000000000000000000000000000000000000000000000000000000000000900020021000000000000001200208000000040220031200000202a9010200222000220300080200023aa910e0040007802410400e44c0cfbc7400000000000000000000000000000000018506140824100806766665f7600004020a6aaba000000000000000408100024380010002010010000488aaaaaa20400490033bb838165965965bbbbbbbbb80000001043b83bbbbb8088888944820825165924144d0feecfc111110102cb28b2c12c92cb2cb20028b04077777777777600000000000000000000000000080000000000000000000000000000000000000000500000000000000000000080080080000014000000004001000000016013011b3303a383a80382803800000010000000003bb3bbbbbb9800000010003b838080038301003303000031000003033003313b838383bb03000193bb0138198180007e8b266bfeffff3aaa6107
      ((0, Nat.shiftLeft 1 129) :: (Nat.shiftLeft 1 131, 0) :: (Nat.shiftLeft 1 123, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x9d0007caa8799efa7aaf002a4abc28aaeae7bdf2aa2a400274abaae002a3abdeaabc00a7eae946ae,
0x7be5eaaea70a2750000100a6c9cea49d2a07ca75aa1ef97aaba9c289d000abe74aba610a2a7ab25e,
0xab0007d61c9baa8002a498aa56da59a0c1f867385a0c685ad0a9000b0ebe2fea4001e87918da8000,
0x8283ed8009ea788dfb5001f97f335ed0008520b6faaf00290a5418ab8001c864a0072002c3af8bc,
0x8e881a47b900280a0eae08231ce0c6edfaeeb22e8cecbee0006f63c8ea91be88c0472aedc00ed0cf,
0xef000ee9b63fcfcb47bb003b9196b1ee80097db699a577231fecbb1ed7b6593b8ee705c9010ee000,
0xeaa958cfbb00027096a7094000a2a3a9fb8ef0bc592b3eee8092a3c3ff1fc1724043b8002b1ad63c,
0x2d9b00968007c1dce8c6ef564ed27a8ddbdeaa2f8cecbee000eedbd8f23aa46fa3a812c5bbd00231,
0x2f3bc989b69668307fbeea9bd8de3c557bf0022e8ce95b2acb058c6b473809fbe0016c583b8a7eab,
0x6cdb6edc73efc00f01bd2f065571b62daab1dbc1002378f3b98ea9153db63aa62c52b33bfc000164,
0x1121784565110006c5be1204454c4400280a0ecf096ab335b698876ef3c1003bfeefc1a0283b3ccd,
0xcefb4cd73610f5a066ca1121af08db5858256522110007e8dbb9687b522d36c0085e14597c2002af,
0xebbac8ba33efacb19eab3181dcebc3001b0ef1bd98a378f23aa2e916da7ebf14fbe832966577e6d0,
0xb47b8003c36d9021daabb4425ee000ee3bf5a3bbf041f113c36d9021daabb442511000441c8ecbb1,
0xf0bc30021a89d8b609c473a507ea0b83a92f04003fcfcb47bf003b85b160194b6aadb60a2a73f073,
0xe2b8c8b11e6b5ad0025014a9be31e48cb44f1400585653b4ba8b18b9438eaf034d6b778cbc400211,
0x86a2762d82711ce940527ea0ba6c52002af6c5bef1208d6f660d267d6bc56b64d6434452a4152800,
0x7398782e20584a22eb31e58a59355d528005b2223ab14c58efefea2a9c28a7eab0401dca73af0d4a,
0xa7b38b38fff0d4aabdb16fa08585657a0ba643418b632535900024d3f69bb0aec8d5900021a89dc4,
0x6b400eefb86c1bd87e378f23aa2e9153c32b42166dae77e4529890227769d9ad10642709418a8ea7,
0x59216d10008de3c53d553fe166daec0001f641645a0bc6b5bd8de3c55590003aa8428c8ba330cacb,
0x96a7aac1ebb1685b3bb859b36da1f1db616f4348eb6264000bb3446f7aa8422eb26ec000732f1b6,
0x2f15c2daab0a2a7d565fee0005b2c198b5709c25aaea4a90006cdb072110e300011190a0283b3c27,
0x72ddd7f8744d2da4d00086a11821bef18003a8efc53c40017e5962c5f80098960d365fa9c28d3400,
0xaac2096616d56f6d2f3831934eaa108bac94d0006f7c4a3018b2f5a8b834d6fc65fa1482eaf89d8b,
0x989099c6da002a5aa004989fe00044a86acee1900021c642a4ab3b8d35b686666a0283b3c27ab825,
0xb6a7a90e376471f9f67097ea70482809eaba001d2d81fceafa6f4c68d22fb2d900027e9e237d5400,
0xafe3b96e779edf41dcf96ca531cb8c4d190ee044a9044001f57fb55b69a256243ee000641f57fb55,
0x81d4b5240044ab9ae1f38f2719d4001dd09b6bbcacdf364000a96c198934002619d55b5b94b7b6ba,
0x8dc0cbe06bc724754563302bf7b590002626427b9d6b18f271acd053caa39e40c8dd4fbe06bc7149,
0x58db27b6ba7d3c7001909d68f9c63cee000801f3ae675001b0ef2b11de7b8f271accf27f07f9e729,
0xecbb11c8c6eb957eb0c48ba33b2fc8002788f27c8de793cb1e610107b6bacadf4239c8f200091d10,
0x5731e95df9cd7360e67903237bf2f8c706bf2400f1fc87cd5c611f095eab7b6baaff3b1d5f46c9c8,
0x9e6fa23812cafb8003ca573c995df991e03cd7366c838aecd71cb8bf24003ca798dd4f95fb4f2800,
0x9f27f8de791dc8ebeb2b04bc8001685b134eed496dbb896683f21b06f63c8ea910c7c99fe7c1de37,
0xbe812a7f1f0a2a790d4b55def3fb12f2563490fbbc3cb001edaeabf7d0726cbc9001496da789663c,
0xa8f1e1c7cb001b0f2158f2e5c9de7b8dd086f7aa43233a55a28c3c958d0c003b59e2798f27f1dd08,
0x1dd08f33c790d7252cb17bef6f300068b1ff2410a8d5b0a2ab7bfcc0025c44a779ee374227dc7c10,
0x525b69e2598f27c8de793c96f5ca578ebc7cef1e1f05f0429fd88b943000563cb6dbb59e2798f27f,
0xd8bcd001f5af6c07f038a45728ebcc00275ac5b06423c7d6bd5c9fc64000432719c23c43000433cc,
0xaac755ac72ec3aef3baaeb3cf002338c295f38008f3cc6c1f37babf5bd7207e577c2ab8eb3a2e47c,
0x65bcd001496d99096683f37cf6c1bd7d6bdeabbb7f23ef399664000801eeaeabf7d5c87d15b58def,
0xa96a1f3e6e9ca6243000433cf6c3cd8f3cc430007bbcfae9b37d7cf001b06f5f5af7aaeedfc8fbce,
0x971b69fc77423b8c78bc2c6bfbd9ed7bd5bc78005cbc7c7b1f0431e000833ca835cbb9ee000ee10c,
0x6f7c8eaa7a9f6338fa5c9ec774235ac7c9f04afaee000c7a709e1499ebcbc78008f2719f2379de79,
0x9b80498b1e0031e6c3b88f2719f3c88de779e65c9fc77422fa04b1f90d4b55def49b12c78009c278,
0xec9b6ec65719683eb820eb33a8ce2e310c6b2fc8002a5a87cf9d5f35725f7c2a7aac28ee000c7aa5,
0xa0291edc8caec7709f1bf2c00f3e757ce0057184591f0aadedf26baaffbb0a075a9d577d25f6c9c8,
0xf35bd583aaeee57f396458fb4edaab7b6bf33e80097d00023cf316095fcbed07ff4000593bbee63a,
0x33ebd7b7c97d2bfca5516ca2ef44d2b2c5d952ffbe00cf480055654b2c6931b3a95c1dc4bd1003d0,
0x927b1dd08ef70f0023797277f28006dbd064259a0fd28f3cbf28cf640006f7aaeee33f396458dfc,
0xa2ab58d03a01edafc1f077b440c008f3cc5825fa9c28a7eab7bd5b7b6bf09e8007c1ded164f2b0f,
0x8de793c9605241004aa3bf8f840c00a7c75c7e4381d4b5240064149c3fcd6f560eabbb97ea7f3964,
0xe11576c8263d46bce2f4bd8c60b877b350c0010cc7bb8f21b040eb1ef23c1de7bf32b33be918e955,
0x400fcc590000efa463a556379de793e2a3a9c10a7cffa007507fb40750c56d8c52149001edf25f4,
0xe2db2f1bcedc31ec3e9f0a075a8f160e590ee000b40c452d08406cdc7800f0fc1abdbe5960ec3c00,
0xf18c4b43c3ef60b8a9cef2000585653b60e2e9bbef4007bc25a015b8641f0c81d7b7c97d335ceb66,
0x87e8ba44eaee2ab0a075a9fbf3fe808641f0cbc856d8452148001edf25f4d9b8b55db2f38f5dc338,
0x492917e7640e8310cabbcd4726c9c5278c9b37c80016f61207524005816c7e622aeec052564eee3a,
0xd897607c32186d0b34c43e738f2c0056d637beab0a075a9d6b3ecfea01497f0f29e6375554f8ea1f,
0xf53e67b3d400b42cd310f9ce3d0001fc414f2a8e798dd558ea1f40a91d93893bc3a03c3491f2a,
0xa8c0fca81f0cbd055d081d6abb341d33336f4000f40f585b38f1bc3ef60b8a9cef40000e03ad93d2,
0xeee3a87d02a2e91d9bd2e2fcedc3d00a027aae807bc1d07c32ceb36f1b1e337c2ef60b8a9ce52000,
0x9eaba01ef0741f8673a5a0c68ea1f85a91f4b1ee2fcb00148277c87b7c9aeabf7d1b2f2d6f591f9,
0xf496887fd5002190c96887e16f4ad0e2fd3ceb38076ab3d47555fd40031e311efaad571d7d300028,
0xa0283096ab0810c003d5a463a591555a2379de79866803c810a7c2558075ed90c4300003fd4ca88c,
0x3cc4cab3807d0c0023cf31486d90c56fc87beab5807581d8c430007b7c9aeabf7d1b2f2ea34301f,
0x433cd6f7aaeee33f39645a1637f2bd88a10aee8c7b7c97d379545b20d0f58bb5ad7ece1a417a8ecb,
0xce0c6312d0eda910c279bb16c5a262335b63340003f2a88bd25a21fed80007e80a0c25aac2052000,
0xaac28f5800a3291bb3bb8e9bdf54005a210865bd6da3cf2955bb000a028309427aaea3a9c7555cf5,
0x773acd71e107c3c3f36f04ccabdb16f95783950e291a941a0c3c0059168865b69896097fb4a9c1d,
0x6c948337d50cbd6eee1f6f7d2e2e3aa2fcedc30ff2fd4c3c006da625816c7e65fa9cef0a29faadef,
0x1b04330f56d637beabf38281d6a7ea96b6f4fea023cf3149f23d53bd6c430007b7c9aeabf7d5f4,
0xe2fc3f386176370e53598ea9102362cc949ef60b8a9ce4300086aaf6c5be7884a83adda6d5096949,
0xeedf0aadedf26baafc281d6a3a9d577d1483d5b27233887cc6312d0859b697c763f16c88873efe80,
0xaac7555cf51af38bd0c48dee778800a5d688f28feabce544f56b738311490010cf3df38016457184,
0x8ea8bf3a47dc1e25b09d642798dee75d8c43d738524003bd5c250fcefcea788b6ee366277d078800,
0x838b65438a5b25a94102d4eef811ac90ae75d8c4c3c0082e2a739e2002a3a9d49eee1fa3fd2e2e3c,
0x23ca5fbb87e3aa2e9af4b8b8ce47c7b70f0c61d8834d87641de7b22841571e2ef61af19b16fb66,
0xc3fbb8ea8fee000a5d688f210a3f0f000325242809e9faadef0773ac3e8feabbbf3968544c46b549,
0x5b1d898bce5478b3d7d2b7c27ce0c6312d0f0400ee149867d45a3cbeee8f524006d94952400a3291,
0x97ea73a828aadef0773a313d3c4c610af62f20006f7c16da625816c97ea72daab0a3c10021985bc7,
0xf3a5fa9d510a2ab6b41d3133a52400eee1ff063c8ea910cbd2e2fc8f2fd4f04006da62f29605b2e7,
0x1bd7611291db65a219448007b7c9aeabf7d1486c949f05645a222864bc6dbd5bb2623bf70581bd,
0x557ca4480087e478ea91743d2aec72740008656887e478ea16a45840cbd2aec8ab3472d909e6c9ad,
0x7214956d847beab2fd12001ed7d2ba524005255b58defaafce0a075a9faa5acfb44a3c6b5b674297,
0xa9fac7616b3ecfe8ea91b44320c6cdceb381dccabdbb008ebaeba1c6c1ad001126cdb08656c5a3c7,
0x973c10021984dad54a94bc25c6b400859ad6b4007b549ae9b28738c7200056d637beabf3a470a075,
0x3f9ad001127215b58defaafce0a075a9faa5acfb3fad16b5b36da1cb0222f0647741d84480054a94,
0xd12ac6db4d4300043112a01ad7b7c9525c8afdb252027a8f8ced8cdee0cd0015b7beab0a075a9d6b,
0x98b4d44aa75816c0a2ab2daa4002c1ab1d00026297d604480009427aac7555cf5ce0c6312d0a9216,
0x88a19a0283ca82509d0caaea39640fa31641d560840082f15795dbdce88a318c4dba338bacbab000,
0x7b7c9525c8afdb25238c742a46daac5b1689668343216d5cf93d55754475406abb341d31b3a40400,
0x302bbb346906db2ec33b373ae95db05721f7f36443000afd481c9b2ec3ae6c34b80e57613b443000,
0x71613d1000432c143000865b36da22aec726c9c5466ac001126da195b168d5e8a9661643023bd877,
0x14830072ce33abd9b2ec25708eba7e3aed0a1cd08009cbcf6c2c4872ba520c01caf66c82380f38,
0x6fa4445e01a0517003573622972ddd665954d9f11b617b706d00161597c2361be360008220e59757,
0x45e0b8220e5a459b281ed64d56c7438ca3891391606607a2dc164002b859b71b4791e856459001cd,
0x1b7476d238912de605e81b4009807426ebce46381b40008c13bd877b361654a5c9528ab2e031b614,
0x210e4167380b2d08586d2ba2935617851990b00045dbe6662035400f08d845cae0020883b57f0969,
0xec3ae6c33e872bd03e8ca442c0b000ceb3b08059001b2ec1f8ebb3cccdbdcf8399e657228085bf7c,
0x58dada01efa7aabf38281d6a3a9faaeb16b3eed1ab10cd102c6da62971580b00084f42aeebf164ca,
0x59569619272b800af7340e0399e792111752c0e06f46d000df2bdbb11000112b28eeb640ccd4055b,
0x5221cce1b36c110761ca1d958178f69ded038032e48cd000ae8a4cdaeac01b46d0021c869d233400,
0xcac7604279560e03ec0085e20839be36000a3290df8320c43ace35a0567bb341305ace35400aeec0,
0xf3866308b8adbaabd8cd354d82b86d823743ef34da8de35b611b400870346cdb0e3361440d6761ca,
0x1f5215fe9c2786f5d898a5f929585bcb13ec00cd36a378d6d84cd001c856def958ca322b25ae3b,
0xcad01745c5d0e0001b36c1d2438e00037433434d84fb6cdb0e3110359d872b2b1d8109e558380cd,
0x820e0aeabdc9f340e039a4679e48445415649dd512a38726601d09baf0440021a6f9b7434e03ef92,
0x6d9ca9e11091e3ca527f95c2ac484a0015b7be56328c8ac96b8efce198c22e2b6eaaf6354d82b8cd,
0x560b11b277ae63795ead110007d5fe245b6729394424ac4874001ed526baaff8c5201d7d5fece091,
0x8dead9da5f128001646d1295b112bbb01ef958ca522b25af388efce30baabd8746cdb0441d872876,
0x442bf7e1ca190765ad58198b81b7ce1284a002b2c6a560ab3635843d846d0023b309d8bd8b11b277,
0xce6ce020e0000741d958335d88f3ca9c4d50024790fc19defb030cd001b6729101d0006cdb0e305f,
0xab745cafac488a1fe57cd53edb8e0198b8cac43d6b6101c37a473903c7f0016bc18d101acb01c19,
0x19819b54fb001b67287499bbc380008efcec10d56f4858f2719f3ca8de796d9ca9fc103166691e43,
0x2c0b1afd9f1909f5af5a198b806761b9018b443d0ff364040091ccda530499a39a4765200345af5a,
0x67eb35be6a3ec00a87bcc4a5f1fc00129f57f87facb1a9582abd8e0b69583ed016f7bcf284a0006c,
0xc12391ef6540c006d9ca4e1010015b7bc4aeabce8c295acb1a0aaf63eea53804a0005b1fc76560b1,
0x1b27767c0c27efbd685d8d819b28d58b90e003aaf3a30a56b25bb1a7bcfbbd8fb002473355243000,
0x8f2629c44a000fb43a3bf38d5763bc8f3ca9f0d50016ec69efb6af6561a21990eef1bdf290e000b1,
0x8e9723540012a1c84db312800129ed526bfe30647d5fe40503430d50aa7bc6bc18efce30bbb761a2,
0x9ad32e15320002a9ef1a8efce30b04ea9d85ac38a448a190d543a72b11ee45c0098a5c5610e0023c,
0x1916b2b8b8846296b1ce8213224361223676660b220005c96f87c94d6761cf20b3789d5436a684af,
0xd44204c8008efcec11d80e28ca448a3608897d0e9ed6f27f5a062d109b610f43fcf088002727bac4,
0xa14b07f1bd3913297ec41916b2e36187f674d8d8a3038c13658e536000ae846297399982d360034f,
0xc2eb4d8004e1fc223aaf3a30a571a67c5b22000222b2c699f9593622000a1672989380010927d58,
0x604008efcec11d82293e003aa82bce8c28ba571ad76398d01987f0467d520e08a7f22fa76cab2262,
0x8efcec11d80e29135586001fc605bd1d8b1561810008ac1239a44800c83a5aee72e0b0f2b61e1e1f,
0x9ef1af064a7f17260400bd81a2c1bd8f1815c93600117bd81a2213661a3c6f4762c158220006059f,
0xe01f00132d3e6207ec407c00958cae49ad003aaf3a30a571a16d8600247549810a936eaa3e4d800,
0x8f1bd1d8b2562f62c13600138a85ee2200084db3221364e1ee7f2075bd866f4e407e56aca3bc11ad,
0x2200007c8845d3607c006cdb017d81000fb6c9364d8000a91791d8145c00bd87f2c0767ba7a6c800,
0x4412abaaf6c07b55b7bd8107db67287484ea191c88acb1a3802a07c008efce92b04ea9726f48a,
0x66891eef383104a8f1bd9c1d81d90eef9a21981f002719f26243bca689d819bbe128004811b9f044,
0x595506611a4d80082f5745c008ce2eb2c4a0001f58d717b549722baafe3be31f5520647f951111ca,
0x53ef8ed02fc58c881e5632963c71ed526bf17766e244ae5517727bd4da1a85dbe73400876af72400,
0x6c5e8134a5a6d5d935d5002b1ef23c8ea8ba442a9c6b38c432c6acd7f2bd8ecc2c10f20c6798dc0c,
0x858947541da794a851e2528004da17529be6c608585e8134a5a6d5d9354a0033aca3c3f194a78961,
0x4d5e2d8a160d2cdd842a4d4005c5518efbbc11bdd9a3c8ea8ba4432f480fe2d90cc67994e37b414f,
0x5bfd203c94643317542f323164f800b42cd0ab690573840cc4f4976642798de0a0020b8a9dd72d0d,
0xa8612e379bdb3a55c2d176d04f8006f7668f23aa2e910ca0a85861d8834d93610ab1a8ed3e30b04,
0xa47d2203044f8008e63ac137bf494a001ed526baafd481914a91d3eeee31a2eb25bb1ad663a7be56,
0x572574f40056d6b490d1572d022a54d914f2414a001121d902b05b0275cd87d3e58e4762464aed4a,
0xc13aa6f54a7b6bf191574f589b40c6166570774b4e800950c453c5995d890013d242d0d90c422859,
0x92aa58593d6f7aa836958cdcd0021f35d3490e4a53e57353365280091d2a4eaa5b061f99ab28efce,
0x2163267cacfb4754009666652b8bf4a9173589757bb8e9bd73400a9616b40c6166570774b75400,
0xafe3b52064c1151736c190fbb9294f6f63aa4432756d03105d1641d4e47dbd8c2c58830408ecac1f,
0x91fb961270ac5f31f400a86be011f34e800affba7407d0001f5b1684f9b6728746c13a58d717b549,
0x88a1cb01cd002a19d8047cd3e002191f53ea8676011f31f400ee7baafe70ac5ee4f8001f5ed58d3a,
0x2b1ef23a8f2910aab33bf1ac123b910007353e755f5aeabd7b9fcac6b38f20a002719c23c75400,
0xb7800b7182758e123ee2b780046245a26dc001be73a0246245a06ac000100ef2b9c400c931f0426b,
0xbc518002ac85ede6dd0d71aa0b8a454468971800759a8136e20021ab7a02609d67a1f123ddcda265,
0x8efbb763ce8ce955475a94e2e27c3412b5b0c8c6a305945e569ac669c6797193685dbe7391850e02,
0xd59114880050eac48a458455d5674a2f543001436f9b785dff446ef50c0086961594892e9bb50c00,
0x1708c1e369e41091400dd47b7626b8c0b8d71c60020b48a45a2e908e60e9acb8d675c87415f1b41,
0x7598b6084d224bd6b9180020ed5d17a2d6948a3960a6b49ddc77c4d48800a3290b380f8c33276007,
0x3fc947c29e8f1ed526baafeb752064306f61b1185b971c6a566189f16735d681971815f1a4548943,
0x7621a6084de6f9de879ee8913001dcb89430020d84290488004f9d5910767ce009d560acd843f3bf,
0xdf6ef819ff811aed04455c24938d9f76a3b7180044e278b22a6ddff446ef44c00739d650d0d44db7,
0x47ab25b97195a30165d81ec7b001655438a8225adf6ef116046a1dc002278b22a59550e2a0896b75,
0x915d876a3d134008ee395c64500296af3788c834e0b5a305ff0029bb766077c0082375df4455c1a8,
0x8384d000bd7c4ba55b8abbe5a7c40062d822f5ff001ae7721783a901ed8b6084d115e877dff98281,
0x26dd876a818f44d0028ba5759915d88ceb25c4612e15794e2eb207b0004d7fdf16a10d711dc1ee90,
0x1da002f073582be610fcefc947c1ed44dc61ee0b1361a62d825961783a8c7100f3b4a57a1dfcc645,
0x7b8689b5c1a847913001f16ddae82045df49b00182594ed85dc47a1dfa6edd5765d1ec006f68f,
0x2be57184356918f0fcefcff7b54967e3b44e278b1655438a26e5a5c11e7699838fced6dd18209b,
0x85e2c94dce1eee782200d987b000ef22a91d923a914900d1d07b55b5adad19b359c679250e253ce3,
0x3c279d92371e48f5dc4d0021a845b7167380743cbdb61170b75585c0009b91d63545ed5253690f8b,
0xd85032e16b13400134e3af95c3568ba463c3f0321ee2a82de285217b36d00a85c609692f5b76ec89,
0x3cc34a5f647f05c0007d6cdb68291887e22aeec0520644884dc123b916b25b971c6b659582a0d059,
0x3687d0005c3bc8aa47642415538a799c4660c03355d6bb41ed31384ce0260f2cd1e400c1245a4765,
0x38a797ccf29c56008079ed064afcca7b55b1e4006cdb0865f34f9d522400520642f1b06f479af6c0,
0x1700088abb1907deaa10a32900ca3058d715454912a53e2c7d0013e756b17cc8f0008ad909055697,
0xaacd1f4004f9d58f1f3557bc38a790a8103cb1a580c2c7e0790d4b1e4001f53e7548f7f2bd17079,
0x969da3c000321ad26ce30001a0b6d026c00040f20dd60cafb4198300cc1d5ad57b41ed17784bd826,
0xb6e327a16d5dc00f0dc95fa1a6f9b1839502bd139424d96b538c96dbc5e846000af3778c91300268,
0x8f338d38239ed096b40086a1d5f9a8001be745b74350d0020e82cae5421a844af6c5139424d96b53,
0xd69c638f352503d5809d4267bcad77460e300338d38239ed0971800435be7e06d85cc22bb87bda11,
0x6a0e37423cc3d551f679388e3001ed56d635adefa78662e3678c1ad38c2a30b1a38c00e1ef68f090,
0xac96e5c71a230f3202bb9582a2f059e1d032e16b38c003bc8aa32919147986622842bb6d948190bc,
0xa40328c1635c5517b63374384de63e09834d682ab35c95f9368b1a64691e54ce3000e3c123b91691,
0x1345c829b36c219196bf4f9d57b84d001642245c38ebdb00da1700038c8f88abb190bc6f7aa8428c,
0x8f085557ca6d9ca206404f266e4918001bd9e3aa6187ff382ac68e3000741d9ee2ca7abd8b017000,
0x7b55b58def38db36c181864741b85cce17233ccf001cd7d5fe4627838e621727a6ca5c9ec2a38c00,
0x6b4001d0762f0659e972973ca9de7b34cc1d6a34066d51996b55d1b8db049ad77001b36c06538c00,
0x97e5c9efaa9f42a8f87f7bd6e6463b8cc66c135a9c5b20023c9e1bd247aa61b3858d71544c63104a,
0xafd48190e3735f57f9776b5556c885463ca8de77d6db672a7f40666ce2b205413f44cf002786f662,
0xaf6c07b55b58def460741da5f530b09727bbd82a33c006c1cd36aa15ca3c6f7aa8d2958c118000cf,
0x6b56f5ddb338ebf865101718f7bc5c000bc2c6bfbd9ed7bd5b6b40027d07b442625b615dc0033eba,
0xee6476f571eec5c0026297d4c5bfca6c9fc7d6bd6b4008f1bd8d231a5577000741da5f5325c9ec2a,
0x54557f388819baa6f63720679a44109c72bd903707c00ee7bb6f4cf000cf171b0736a15ddad6d9ca,
0xe45da9685c0001022b29134000a2a3a9c1f1345c449b6728748653c999b0a86b28ee4ac10cf55643,
0xcd560d9835f1b640d05c8390d5d179575594bc5c000b4219bb5d000b515d7d8cf001655a5273ad74,
0x170007434da85b68652f002379de7913704adb143e1b672a192068ca46439995155dd5f39fced3aa,
0x129b2001725545c7d5c8405fe82bca6f7aa8bfce8cd51b2cc45e4004bc5c6f7aa8bfce8cd51b2cc4,
0x9415d7440053ee77e7c4ca2b3789655862c2e9c4e5a4d9415d74400f291253f033a9c6003ce544c4,
0x71396941dc0005c8dd6fc4cea17000b43c37445c8de795beb33a9e2c516558410a9a2c2e9c4e5a4d,
0x8b0b4713969345c0012759561771dc0012782e2a775270015d565dc5952782e2a775df002178b0ba,
0xf2a7c170004be3c5e7b98ea8ba45b671b66f19d13115155e471714f3abc4c0eb32532877ddc5a617,
0x3e000989b672a5999a47ad95152b8bf492f001f5721017f9d58f3ca9f0b40005c7d5c8405fe82a3c,
0x935790004d417045280091e435452f002a18f23aa452f756b3ed14f8de779e44dc10f872a4790d51,
0x514005774c74714c0c10ef4eda9a995e60651edd51c0039c876ef2883a995e60690ae97440071396,
0x3c3859e2595612e947515c4e5a505140089d45435b1838a511e50a8ea6a66cee39f905034f1782,
0x943285757951c008de779e48e4bdca4094a5bd45b40c455f1321f3696083adb95ef5e28aa1761d45,
0x29447942a3b3ac20522de09538c9470015dd32069363fa6d790018785de2739c45860e2ea99e59f9,
0xa2e91f194553d4785ad0311515da47514006d902b454789e2a435655860e85cbaa65b17e7b4ca179,
0x332d52d0005b1602d8f8001bd170b45a16c3e21f516626d9ca85ad03115155d2a17000743668f23a,
0x8dd47001f37c15c514007d5c87f9d548000988f87d5c87f8b49e9d8972439ed204bd5155ed6ba019,
0x91d980011e6b19891d1e0020447af2478005298785e0e73979002278a90d5960e528005714f52a79,
0x8f29740a3aa2ed151cb61bea2a657986a11435e26c60e5411e6624251b48a05e407c00b9cc454576,
0xa7eab7bd5b5b9ed526baafe3be33b25206407425ce8c66cbaaeb05c1d3aeec4b4480f8741457568f,
0xc13658ee4067dfcaf7640d11e003bb8c71aab8b400076516ab1bc000a027aaebf7bded56c5c0001f,
0xd9b620372ece7c659561880ba3b5aede8a59355d3b40056d63321460016ec69efaac2a4800087fb6,
0xfbd253ef8c2735174edb3d02325b6324007bc25afd5b7b5470029eaac200abb4b341e725467b6bf,
0x449b61d2596f56c8ea912300fca8ed002b37cc8f7f3bc9123aa2e91088c05b00f55cf29e72a8dc0c,
0x5187f002baafd795ddbd8ea91478c9448ed72b04900ed003bc4823b32704324001d0761cd6c5e400,
0x291d97b63b4002d0ed7b56391dca6118c449027cdfcaf5776f63aa451e3247faec2a0883eb3735,
0x56d4b4f5894f400b06beb0e22b01fc7b76456c34240ed91704478ff81dca6b0005814f3b2793891e,
0x4f4747cd12af87f002a187d3d6f7aa83695aba33c693d001ac449b672a5999a1645160acab6b3e07,
0x1606320774400c123b916b24836595b87bd8590789b6b0003c8e29e589003aa842908c13d0007f,
0x627bc6a33302f608f3806acf07946d9f35725f80f57e43611839b1543452be3244d70969e8bc513,
0x6da5958257ed1dd002c37b55b58d6b4f5bd74513c11ac916913cddc003b66268c5540824364d7da8,
0x6a3c64357e82d0d00189ac5bdeda8c841df000ffed1b67293956d6e52dedafdd092a435553900112,
0x9168ba45718c0f3ea9bd3cc00555dfc123b9168bac96e5c520d9630959acad434ea859cd764d99f8,
0x630790007f5a1647cdfcaf5dd4e560434f3c1079ac5bdeda8c84079000798f222aeddcca8790023b,
0x229ed56d6b44d13000741d979aed6c2690d001b36c38c1d076441496307f000796c38c1d07680149,
0xd9935f19655862c288ba7082d00164a5d133cf0444c00a85d54e40088bb6aeec0a332a8430fa3ec3,
0x58f642411e3fd247289b003048ee45a2e91ac96e5c520d96568c2f60d059d85030b41e0996b26d44,
0x8ea91063b6c6b048ec9b00112965b644c004e622aeec0ca91387d22a3c2deda918eac3af9ed2295b,
0xa5f0fa30f3edb040b40087d22a3c2d8ea91ed82d0015b5ad264780044d3926d68b04b45de8fa669a,
0x9ea430b40088bb685a8cca9640208adb9570015752d26510006c92652cc4129350013974222ca82d,
0x1e4001e47f4349b5b1603fdb67291e7b549aeabf0b66695eb21663b31b044d7aa6f544312cf55ea1,
0x1fe3c1e5ad2d3b79fc2a1e4006f678eaa626b63e9acf31fc008f27c6b57238a796d8efa46540c2cf,
0x828791d073aec9a1e400a847f7d479c123b3ceb2481ad38079002baaf6c07b49a58dca462471fc00,
0x9de7bab6ae0abca8c2f63edd82c6458da91bece9033151fc001e5b36c0741cebf1b85fce079001cd,
0x56d631fe1316738320f69eecf0a85ebd87f0007f4f9d57ceb38f2b79ae45a448b03f2a1fc009725f,
0xaeabdb01637b8b04e2f64802a9ee3bf3a5cf0704eaa8f0e2918e89b001b36c38c440741d94968958,
0x741d95826ce04e1d59725f9ec2abd8b12c2ba5bcd3d6a3406019b9074001f57baba380007221c,
0xc480f95f2a0f838cd45b003cdf30d3001d5ac5f5af63c7f2b326c00439ad9ee3c27c2a6f75a16c5b,
0xea89b001b672a6691eb22209b002a126c5b6d9ca96666562b29523b92acfc10d3ed67f9e42a0c291,
0xc12078ed9f34c00a50b45ddbda669a8de7906039c6b048ecb40009b43a5f98a779ed4c8deae6f630,
0x32fb26c0026cb46d9ca84e471648895ab222000275582d1fc34dbdf37aa6199f8f8b40023cf316f,
0xe05c928a118a5ce6660e2d0005956128a202e9ae2880016738958c8acacf8ecc0c12f60e67908c5d,
0xd649010a7b5cb692bca278a142880084629789ce7120e541a1d60af8ca3567b983c0a5c18af0021f,
0xa319f6f43839304d964526c008efce30304eaaf60e039a32796f41a0200cb3c1e51b4f81f942d361,
0x7c0084e591655832254b3ca200272b11fc26e136db3f274a2acb1a48256ab842d3e30d6a07ea818,
0x1fc7416dc8872baaf6c056d635ac3ecf08826ca26da862750e97e7b7f1325bc2a3e8c8bdb38b3c1a,
0x816ecd23310f5a16c00eabab0b400acab08ec2c001f20b1b507e80a0c5ca8ea751eab198200b479,
0xaeabdb006e2c05b1d1f8cf043d68198ced9c40398db0416c0056d6e31a336cb5a3707400059ce256
]

private def ch_2_1 : List Nat := [
0xa2e9591419c12d90406d000280aaa316e1c7d15b58df88c3cea2eae916d1c10263366b1b65816c00,
0x58c12f3af91e16f5c99f4906d002bdcf0411d000a8c6d8c1635c5f4af6c08ef3cc10390e2eb1b400,
0x4038bac5b00040106d105ad91e54b962d5cd05f1fc0094e2e12aca0cc79001f81b4711d21c7d27d,
0xe4100cf2b220006d9ca9986d0010e98a779ed588dc5ba7c6d56d6e7d2baaf6c08ee33a547fa8f04,
0xbedc394e2eeb6cab202d0c2d926c008edbcc13ce03163bedf4aeabdb026994c3870c4a7b9388deeb,
0xa56f9ab80acc8070375b034006c1c380ca2001388dc9bea9bdeb3ad26c008c28ba564506704030cd,
0x7630a2df8f3a45cd6f910412cdb0196088002a3a9e5f2217126ca27bbad7cc2d5bfac1e0fa8c290,
0x1fdf81fc005c59f8c2951e019be6d9048af000a27bbad7cdf0aeabf0b56f7d14809e80eb07856d63,
0x5600d0a29faac884e2371fdc36f7aa8f80d003ad1c42deb05b6ce662bfce8ce9558df4aeabdb0074,
0x92967b58d10ce83220006c1c3872a11fdbdeaa3e1fc008f2409f2b0f286d1fc000b06d43a629de7b,
0xbe4785bf2097e1c6ce5784f37ce86eafd482bc0090e666ce1c9f41222154be6471e17222000f3a33,
0x95257336bf1b981cdcd30014809e80cd4d17e04ac60cd002d9bac1905e95d7c160eabbb44272d000,
0x3cd6f97ccd334001e09fd68f3001b3b587827f5a3900034433a0ce20025495ccdaff3717ccd001b3,
0x5b35ceb65d82e4f0c30f19176f8cf3eceb401b429650e3c88001655857d4acfb0025f34cd300091,
0xaac882d0122bfce8ce9559ce23925412acbb42fb334d35bc78d6834372bb52027a0329b441d04006,
0x574fd7d8866d28d93486000eb6edd6444bd6d38f940bd0001633ceb401b429650e3ccd000281c69f,
0x31e13d6c4ab427df1afb3ec0cabe0b853650c32b21b359582ec88bd001f8c7722336d1096ab2f569,
0x10cdcaef60d9738f1830a0e133ef2bf0eaf82c86cd6560bb22334001e0fad683410cdcaed48ce181,
0x2f4006ce66950bd5bc63336d99f41684ed1ce06e0f2bfd68292f4003884ab2ed0bec060335f0d03c,
0xb2832a30162a6d1d7c4310abbcac2904af9334008efce8ce9559cbd870f39f56f388e499a5418ccd,
0xf738cd45fafe56076abc442a33c008c1548b8cd066e4b2818a0258339917e256cd4cd002cb0ce83,
0x9a653334cd0028ba4295ab8a9066d1d7ad525830b4cd300266950cda4295aba802a6d133b63d7815,
0xc065616488000cd5ad6796230a2e95066d5952ca8bafb538067e256d7b360dccd000cf6ccd38c154,
0x8d9548c239a2c8800088a8ea797cbd336d99f6eb06695872306cd5499a5484e368bacb0ca8396191,
0x8bad790d1da168a9673b95d6f2c8c3afeab0947f002308e68b2f40043a624e2779ed588dc88ac23b,
0xaaaea7eaba00107c01dcd73a0d613c54880007feb42deb0886d9ca1b6b08ed14ad27884cbd55236,
0x7e2b0cd65633c00b22ca0c0cd001ca1b6b0ad1142f567550a98da79d8f5e222fd0480a01f3922000,
0x28ba42958cc8843a629de7b562ae06680950cf8da2eac2ca99a586895f329f8cd4880015453a39,
0xeb4a1d63f4005a55d5d0f30006d94d0e34df895b3534c0057e58a0eca06416b2ed108425c44d3,
0xa010e041f007480a329172b35ce8a945213a971590c3556152d9034d8117f18fb3f5693ce176f8d3,
0xac2b48da7904a9f3cd5f7e207d496f90cc3560d3000822372b3cc0034eb0ad2369de790a829a7eab,
0xc2833572ccae13f0fc63ee0babd00cd5f8c625f2183c002570bb15400005522e34e7bbf50e7286d,
0xabc86394927d9b4a364d388005e1595752e218003884ab2ed0bec060335f0d03c10cdcd8365d5005,
0xb8fa001f857f189628397cd15becbb40783e806d683410cdcd8354014d5cb213f0fc6c77173ee0b,
0x4ab2efb0180cd7f650d0fa000facd5f857e58a0cd112afb030e2388009595f962833441db4300,
0xeb0888c16734e3b8ceb01b66643a629de7b562540f0e2a44fa0ca80a0ecf09429aac1ed6b620d00d,
0xa9c740f0005ad5f58d06a01f8959fb33b350a4006d40d7eebd7d07f289ee381f3affad6cd480b729,
0x58dfb15b5f1580096d4b97aa70a024c387f0009ed682ac04297d03c52e53128320ce830a4007e25e,
0xeb5b070dbd458fa0015f5b9f4af5fb38800eb5ee2c82db8ed6950d3000320ce83220009783ca9df4,
0x435bd8de8aa9740734050023e4ce8a434009507a9c1bd872198fac11e8009faee86500001bceabac,
0x711e0705c911001b686755a950d001b36d9191e8006c1c3289196d9001e8cd8bb0801b6305405,
0x461f37c1455bdeeafc6a5201db433a31613c6405001004368a8de8fb7e540cad04600007030cd81c,
0x14809680cd41d070007ec4158e302f68ba4295aba80c0419b4412256f9c2f59017ad0b5116d81c,
0x2d0006d9004368ad5637b7c8b0eb01d9012256f95524370fad0b5188596866cb240000289457b911,
0x2d219b6a7a9ba377567d99c12630af2bc004e0b45bd72181025b06e17f372d0001e23c426f92d012,
0x72bbafc99a02d1445002d0712bdb31e9c595b353396367c9527f64014006c1c3464b4003ad1c42d,
0x8ea8f2bc001e9c525400328cecd456002619783ca9c7f5ae779ec28a7eab0149ef3a331580500005,
0xce1483d800462192be9122ce9aec1caaef41d86c56119001004f9d54600098a5c9e9000013843bc1,
0xdd9190010e5b1587b8e0afc6cdbc1cbd0a9a30e9480001bc76aadeeafc1c478005b1587b8f684ebf,
0x5702ac1607c6c103c4c3c7d20000b4eb42d465f34792019619aeebf22e8c7b8a9591d14493aee4f1,
0x655a64ad2b0036f2a68cdc48b4b800a96438f305040f1c7d2800065866bbafea522e91445eeaacd5,
0x6ecb7001c987690d8db16fa08838475a4470028bd95c90d3644cc000ef640ddc9a2d32000fb8a599,
0x1881e5c9284ba5795352b2a431692b85132cac100253311f5e82eaf868b75a55d6292511c003acb7,
0x87f640d271e43658e925002bfe0c1caacb930d722dc005b1587b8e0aff835201c086ab09b350aacd,
0xa27cfad0b52011cb7445eeaad5c5902a19cc3c6d2595f35cd948aec3b22e91d903711c00af92e,
0x4b8b7002df0c88baed48072abcd4b770dbd8f8b7003ad0b68fb5e579516f572d02ca16e0ef0098b7,
0x28a2de789023c9ff200aa9f048b7000b79023c3568ba459b5bc8b3babb8376552034cd76495e1f,
0x2fcb156125002789023c9ff200aa9f04920002194b678a963cee59b3b8002de199e2a535481a44b7,
0xa2925b7c8b3a6bb072abbd0b170dbd8f805000bf2c5582c4009023c70d9b8ea9122ce9aec1caaef4,
0xcd56c32a839644700005ac02c8ecbd7eebd552b459e2e8da779e4f7a8ea73fa8015895464472dcee,
0x23e2ddfb0b16399a47a50b7000b7ac0bd4516711cb70025699b35a513b91d632dc006f68f18c0d,
0xac23b2f55459e3611d2511c006d9ca328ca000a27cce9000b79ca851b659a0eb00b0bd7ed67158ca,
0x1c6a30b4477ec2c58fce8c0bda2e95c6b042be770640cbee2e94ccdb2a58c04bf26d5811c00cd656,
0xeb68f0b4af0021c035d526c007ec98a8ea70b1632f7044308a70fad0b68f16d1216c002ddc3eb463,
0x11db316ebd26d6c5a262416a37561fd90342bd6359c563b63aa3fab8fbad70c470023091e8b70e3a,
0x729c31cebbeb49a0b5b318f3595ab08ec8ba45548ba369dc5b8f23a66c9b0028fb5e5c16c0032938,
0x3dc0099a47b4ed50c0ee001ca1b63e91e98328008f23a556978de779706d2dc0058d677ec564b680,
0x1c4bca8ea7aeebf97d125325c9ec1806680b64ee3dc6317f3a3dc006ced536a22963359ad6bc10ce,
0x3f800eafad70ea14f56359d2d3dc0026e302f68ba4295ac2562dcca3dfab8fbad70c9b0028f6f662,
0x52105cd5fb22b044940098a669aa6e6cd60735190028f6f46d98a662f2bb9b9b38890c0016359d2d,
0x1f96bb3d2d94f1a0a024c387e00119a613e491256cdb02268018c71abb35c69fb4900082a22aed60,
0x5806e84f384900058fce8c31aab90c000fef3a302f68bac256431246d86da9619a0283a62ae9ee58,
0x4926244a6e1b9cd605b3ce06311c00a3d3e889b322680a0c633fd0c7ef3595ab08ecbd552369e483,
0x7ec56a02831cebbafe226cf523fe57cd4d06306e607371f8003a44726cf71f9ca70c712f2a7aeebf,
0x2f6b09589b865b3a21cd9618c1f800a02831ceaeaeebf9ee5888a5c6314c1b9813ff3726c0058d67,
0xb19b36c1fb8668043073aec403dc0070c7eaf93e82ac66cdfb8668043073aec401f80098a6e1fa30,
0x1f800ac02c2f5fb59d2657352735190007e3de62466b08ecbd59d5449a369dd4c9707e002be4fa0a,
0x90d4c490003563ca2d6f8c12659d190007e6d9caa9619a011995a66afa0ab1a137ef3a43148aec40,
0x9727b9f4193b8ee0016359dfb15926a016f531079ee5c494006da781b619a0eb09663b2f56755126,
0x1e0b0c4096001b3b5430b4c961c3591c0008f919a3d24989258c0bd91e8ba56b0592669a9b3531cd,
0x2daab0a070001189f67a9ec1806680b447095065afccd8b89697ea70a29f04af9c80781c0005bd5c,
0x970700025797f353418c1b85fcdc96003ce8c0bda2e90a56b0356561c09b865b373622aed6044aa7,
0xa463058d677ec56a0073aec9a0eb8d1c0009887058d677ec56a02831cebbafc9a6cc965bd4c41e7b,
0x6118caddfbaf456cd56708031a3336360d62bb64f1834dd4310007e3b9ca70fad0b470a3cd58f28b,
0xaecd688b64accdd0c400829eeafce31ce801f8007c2ab0a076a9cffa021932c65aeebfacc597ba3c,
0x112516a7aac281f8003dc7e6115c5146f746ab7ec310a2a76ccffa005659cbdac25696335cd948,
0x9eab19ef64314c179fbb3f52cd41e92a56323860c4002595c1fa070c431001ee382bf38c73a0096,
0x19d0c531fbd4a439295433e8b8c05e0007028bad0b4316d9ca80e075bd5c7babf520e330680a0c25,
0xcc0c279c040c07b08d7007057322b80009d0c26c007ef3515a5659eb02f47000280a0c2509eab,
0x17800a8f1a020192bb36b2806c20c886a1d36d612b8006c5be120455b59d5c1213200001c15cc8b0,
0xb16395bce8c0bda2e90a5735cea1331ea58f247adf81db55290cc5b43c326cae0a041cd8cc0c301,
0xa6ab08ce53550ca002590356c320008c0bd32ab01c00028a0381fad5bd5c0b40d7babaafd4817870,
0xd9896c1c0006d9ca178ca2f470ac2721b45e0016359dfb15a83322949c9d585a3eb3e8f8f114,
0xac3359585600138a51d532bab8fbad70cca0028fa64d58f2912a69adbe330621fbf7640283aca8ca,
0x3300026d0caec4026c00cd51e522bf5b1ee3280058d677ec56a00ca2891eeb56c0b5ee382bf4b948,
0xcd830c930191e430a3812b83f000410e43fa8e79c92d1032431b2f70fc00960d6cd8cd0036dd6462,
0x1ee382baafdb35233a84eb3adcc70fc764269fbf71a04841c07369603f00158316d0f0ccc3343f,
0xa56b09583f4e2942bc05000a2eb42d329fb26e802b9ee382bf6cd48cea134f8d50fc3f0016c1bcae,
0xfc001c031288ae7b83100138a50af5c633eee9aa3e3c0c400015b511c311787015bce8c0bda2e90,
0x9140cc903f9622e94eca17971c6a30a541926c003184717800866226cc560025312847002f7c706c,
0x8c28ba429506280a623a1593e06000288e97b95c5907eaf86f81fbf3fe8015ab38f2b70e039a4679,
0x30440e3b5c4c5000186c13988818003ad0b68f0623331a9a6ca3c3713ed6a222cac5060005c71a,
0x40568b063aa74e981d5c01400060a23a5ee26d5c72a07060000606d9891297d817354c9ba7df2818,
0xe4e2a5d587758df060007e0057d2baaf6c01d33ca8ea77ec2c0f1b595b33314380e691060317286d,
0x288e97b91180eabeb6be5916c0a2a30b64a19e83c136bacf730e28ca4517372719e4d8355514d92f,
0x8ce58a0d540ca53b40310002c5b95b8efce8ce957d2baaf6c00c5b67286d062949cbbb92a9a06000,
0x8580b6cf2b8709d5b09b00233eee9aa3e3c1d000a469d8e83c001b672a168fa8f8f23a45291a6ab0,
0x2bd670c43c1d1548b89dac25894c9ba0ecb0c8310023620279a0c822740096253a0eca0c819b42fd,
0x7286d5b168322834aab04c5678ed1457080552b49e2578da16ceeea4ded006c21afc31002949c9d5,
0x80ce0728ae1c0001c00d7286d5b168516ab4aab02e63be19540aa369e6fd3cc12034000c470035b6,
0xa3329b3b710183abeef7e3414929ca0fc6c3d9731daab7c0060022eb38a959cbdac25894eca26c00,
0x446ab0a80d001b5061fbaf5f457c31288e9eb42d034706cf6fb18ab26d4e8efceac16796283338a9,
0xbd03dd935e0d36045fc6218fb3962a7581a0012edd8e0356c1060009847f3895f9ec9e8cdf4aeb5a,
0x610e6da54561523b3058581a7ba13aff83cecb9aac1d0c4005155caae570a8b9cef36e0c1b06acd,
0x288e9eb42d036b00b23b2f5fbaf54e38ab47d22e8da779e5042705aa9d67b38f120a8326eca27691,
0xa400ac02c8ecbd7eebd538e27d22e8da779e45a59ece43882b2858276916da8ab7e548e9520e800,
0x2611fce257d4b9ee3b27bce8cc47a55f417abd94c29a475a7ec2ac04790cc16cd33bb30390bb14,
0x748700001d0beabbd0b10e8000c429ac02c0ea3b2f5fbaf6949c94e389f40f2369e482a0d6720031,
0xaacb3e0c703ee1a845b16fa0e54079b1e928f5ece5c860024d96a50b6f507a2325b4790020b8aa1d,
0xa3c3c8588baec8621800eb7af26c009023a8f28b70f6564e0d0d29ad921fdbc3acef3684c3d5b0bf,
0x70c3495f64cef3687c3d1c2cd3ec2aaae1a844b36c5bee0e0e54079b1e928f5ece5c70002949c9d5,
0xa452b22ebb18c3ace879002cacac12c288643a54a295854ad7480ec3d28ba464085b6564ee30c88b,
0x7568f0f0839008baed6c70d4887213ceb6f0e83a0010e9668a5b1584821c84e43951b0b403085933,
0x1c000ac02c8ecbd7eebd538e2ad1f48ba369de794109c16aa3a9d67b38f1162802a4700cc79a5272,
0x562e3cecd8988f40aeee9fb65162134da0b8a8fd5d5876811a218000ce591295895079002949c874,
0xb8e54218004d89d82cfd5b1586891b314008e8eca14af00169559a04689d000320e04ac52540bee0,
0xd69fb0ab011c079a0c865a15246e5466aca41816b443a00086a3291360af6f4c5162d1b7c161e2ca,
0xdbd4843a54b2ad09641eaad2807613ce86a0003a9847f3895f52e779ee3b27bce8ce957d2bdb022e,
0xe0d482e6ab7c01d5bf3a3d213c1470000339656c561ee95383b4062188005a1525c9ee382bf1ab83,
0x180043862b2a54560705155caae570a8c32e459cdb1be0c1b85acd0f7640d3653b01a068007babf,
0x8ba369de794109c16aa3a9d673c6ce160a9a006a06b760612ed94e00d16c2b945aaf643d02a87f1b,
0x6d62e16858b381a00261961b50600001831257b026c2d0e8a23a40dac02c8ecbd7eebd538e2ad1f4,
0x20ab46d495412a719619aeebf22e917b911aac305702ab34fcc16a5ee43100280a0c18ac23b2094e,
0x6d4ce4f335729f90da8c97ca9dbc3a000f12348ba33362a5f9dbc7ec16a5ee43a00033062b08ecf1,
0x8eb760c4000be8ca44a939b769c410d932b0dc3d00065866bbafdee446ab57028a9ccb0eab0c0261,
0x1c008ee365383a0001a0c43a6cdb680ce01f9c55155caaebe339f90a2a3cd43dc00f12028ca44a9,
0xa44a90bb7d01e333475fe0acd27c070014ec462e94c2ab2ad0bf421aeebf1581baccddd7c0b01f2f,
0x7196bbafdee4455cc00cbcd5f90da8cdbca901c006cdb638145572abc01f90a2a7cd4fc0be8c,
0xa554eac22e984186d653b28ab0675ebf4d602f2b01c000c6790eab098418a0db5338071b47e25807,
0x85d650e3880541a100b00202b7021001b71a372956655358d3c0e102c0057d5b7ec0759fce8c0bd,
0x1b00cc8421001514da2e11c5e94e0bcef34b28cb0b8399e4166cdb6b32032686f9af4e37aacd680b,
0x94c22ceb38bd82e08ecfefccb6d80700283158d802cdc3475a11c2a9ef0d085404f1b302c007283f,
0x7d2baaf6c07b911aadfb57028a8ea70b16e0363bf3a33a55b5c13000e28ca44e602c180814b11c5e,
0x2c00eb40d2fc2d02c0b0027a9f66e8dc21000441b9ca03400570e6a3e7d44c0b000a23a7ad0b407,
0x6c0b488aa5d540d001b511c5e94c339e716c042808059a9f04ce038a442eb3c560840b70d3911113,
0x8b1d20c4004d89d8a8eb7583100074b1423000b234e9a08800082a5d5420002da1e27aa6a5408000,
0x403ec533c0882396654582e118009ccc2bd97600dce60c60882d368822ce21c762e5002c000c620,
0x7d2baaf6c08b9fb02e5b0a6779ec95ec09e26f5a0b42aa7eabc04331280d0805688a8026440a8ea7,
0x94ed247643af820000bc570b6aaf000a076a9e8825112cd68f0be912dc0d000183895f52fce8ce95,
0xb01b36d9487d21c87d5f56e617edb5d900d70dbd240209891258288c0ceaa44b703400a6a3353a2e,
0x95022001b51b51844a7bc622e94ecab2c190880070dbd4e6a1ee5778ea916d87a7182000056866bb,
0x9ece257c95436da8cc9e7d0f9ae9125835a06ccbcdc2300022984291fe779ece252c95436da12a7a,
0x88236d46d4626244a7ba9f1858028aae2e94cb6aeeca06417a5416b444010b5f05c00984291fe77,
0x1cebb08c0019666952bf1b85fcee57c882fa442eb40d25bc631c73808c0008017080007553e08800,
0x52c95436da111f4ae8b46445f32f3b080006d46d462629de7b9ea6e8ddbd08db3b5419a5416b449a,
0x5390096db51b4200001802ce28ec0b003ab48bad70ea18f8310000d0882008e610a47f9de7b3895f,
0x7366216d12582a745828aadc32d83d00022082b08ec3a9de79ad100482a50800002e830823b0ea77,
0xea776d94e9722e96ed26d6530f400ac02c8ecbd0ea779e5fbaf54e389f48b96706856866bb6cdb6,
0x866bbb023b0ea779e5b37d14e3888d7351696f2b5edc3048b6aaefdbe42a02c000f40ba0c0d8663b,
0x2eb00b23b2f43a9e5fbaf4e27d16706856866bb6cdcd459c3714bc20291afa3a01c0002e8303456,
0x4f68ba21bd2dc0d002b00b23b2f43a9e5fbaf4e27d16706a196cdcd601643f80b000070c4200f68f,
0x179b51fe7b27b5a06ecb952edb84160580015a19aeec06cdf47355f56d64062612f1b570cfe4c630,
0x6a5995d4c6466902c00a5e8f2c884d684710a7b6d47f0680005a97a3ec58f016001129656095f33,
0x728413d7380340002c0da0283060e257d4b8ce957d2baaf6c08b840a9e220f9b36c3ad0b41684f33,
0x1b43a9dd18034008efce034189868308c0d0015f52df4aeabd111fb70d9617c63cea576465998b34,
0x369b005e599ea54128339e42103400a0c1705c0006261a0c176d5c3998160000d38818986836d423,
0x85bd05817a0c230a4950340006033388e48cc170016444aa71c4160000d590163895f52df4af6c0,
0x2c220580dac23b0ea779e6b440120a940b003abeb5c3a863e05800035b6462629de7b9ea6e0ea37,
0x9ce74e9fa907daf3e8050180702ca23a572591ee382baafdf438cc1a028357c2506311ac23b01400,
0x69c070020982185034000941da000b0023001c070020c82da401c0086622ca80600001008039b26f,
0xcc0160000100fb39d005e7f9be839ce8b9e88d0b42807a429583e0e8cdaa037632a56e79aa611446,
0x83e0e6ac170000100a6f9ce740140779a9ea9aaa7bdea0b1b96f2517e245a472802ebb22d6b78df4,
0x19e83d646482e0c06a8c0cad094eb6dc3d206c0083e0e65c1a001b36c1d444018001228362489690,
0xa3e0007c005b01b6d8ae98938a3e998ea8b83e0e82e0c65c1d0021606eab02f3a310c6b401b000b9,
0xeda9195e3a7401d001b61ce5fefcfca01d01901f8ea3ca2e9182e0c0c8ea06b14dc07b96c20001d8,
0xdc3d208000a02cf09ea394fb6ad8200001d888bc570b6aac28a8ea70821644065762cf94cc4adb3a,
0xa0c27096a3aafb63b41ec103496e7bd842a07800adbd2dc064a03b6a8c2708400080640cad094eb6,
0xa460b8301a082166d82194c1e0c823d9a62f296c582e7719f996e7b1487707800826085f02300280,
0x8c2c8922569429001bdd9bc4989600b00083e0ebb210037660a40005c1887e1c075bdcf5778ea8b,
0x88829a032a09c25a8e9e0b28c83e0e0200dd8e0b8301a0a400ed80ec502c002196d829a329082e0c,
0x8edbc525edaeabf701480782987018892250b29082e0c6941e0020f83a106ac2c00168590bc6c33d,
0x43dd76a44e0f8002f0bf688b1302f60f40088c1e0c400751c16e9100b4007c9b97edf4af4290016e,
0x94aaa0f4008702deaba86cdb084d10cb32dce8f502eab0a3040f43ee7a230781e003a3e93a5e9a26,
0x5703f2da9eaade793ca10a2a3a3f3913316c50100fc005b03d7401f3568b82e0c08c1adfc3f0024f,
0x82e0c08c40003aeec43f2f1f35a16c2fe9faae5229d47a01d007c3ccb4640ca3c15679662370fc00,
0x21e9eca00b11c005a16c102529883da7eaace428a8deb13f1403a918ea8ad2c2510800d99d08ea8b,
0xc40010847740408f2977f1ebca44200047a8ea60a29f93e5258047000a413f39c52b694a646444c,
0x15c60e4fa984e0fc00e7a230c7a8eabac0b7b20fdbd109645704093e9ea9aaa02f2821f16c5010,
0x1296a620513ab39c58530fc00886181432a12800992b60fc426f44f22b290fc002f16c948bfa7c42,
0x188a1832ed6a620bea7eab14cb6c59bd398eaa444a003a8ea82d8a1de7f43f7428fee23c90d4f,
0x53d55f12918e820001228428c5fe1e85420080005915c1304a4884a00228899b31400060d882ec4c,
0xe8fa4e97a643dd375e1b0fc501282062221860bba032a63825a78a0078002f1b0cf4206f5de8f243,
0x7dde1a726308c0095fb49f23762679c508e21f360c400e93a52efa656a182d69eca8a00800007831,
0x83e8ca420b83023dfe626da59a0c64dc2667623c8e8315e94f8dd899de79c525b2382f3a325cd893,
0x8ea8ba454f8dd899de79c52b696ce892f040a29faac122d6f56e24e7960ca703f00221083a3e7a23,
0x1421b849bf830510fe4e7969314000649a347c51001885e8230fc500008f6f5d8989106d84a0023c,
0x21b825cc74dbf43c51002626da590c4310014f90e37626779e6b696e4bc1028a7eab0480bbd73a,
0xdba5b1440095fb4140000604a8f23aa2c500c4227cf661458808c52e7a2310023001cc74dbf43c52,
0x14800589664c03f5783f00231a2e958ea3423e626da78965f36c1fc1414f90e548bddbb28192b27b,
0x7661a595612e853ca5fa4fc97a05e09224154c3f000a57a15dd32e539c92905da14c0091a154a746,
0xbd73acdbc30d83f86c5283129e8d6a0803f00162599304721857ae679452000520fe126ff9e88e0b,
0x316c50f214c0053e438dd899de79c52b62208e92e5396ed0c102817105a7eaba01b6c941202c83,
0x8ea8ba443f0c4227cdfc7e7b4ef329072ab0a02aa9e7b14c2fa02833265b1aeb63c9899e6f803023,
0x1150bc2f0008735316c508ef4990caf0c0483100328cd94257a4e79523a702f000510604a08e3c,
0x6ff9e88e0b7661a585e829687576e58d64da6c2f0002f0fe15831bf0bc00588a67a55e9384ba703f,
0x23c8ea8ba46b38c662061b696657a0f3a0c8c4b43c30c728cd7361048ea8e79c580ece42f86e12,
0x158007e735cd84135ea3c6f05d64190e679186ca0336c8befc99a5bc9856001bd7624392a009f04a,
0x989b69e25995f3a310c6b40566c110516ab76f230a2a33d71bab8190ab32b2af602a2f1ae77c240c,
0xfc4c833a4e8c230021b849bfe7a2382dd9869617a0a5a1d5db96359369b1600012a31a42958d2b3,
0x570568f23a0be8ba46b38c662061b696657a0c31ce832ca335cd8c41048ea8e79b4316f0c0ece458,
0xc5018003b9f002f9de796d8f2416b6c125b0bc00a953ea9031003b98f1b6ace620bc005a16c4d023,
0x8560ce9ba3e93a50fc005e97f939e512e0ca382f0023aa2e918c4182302fa032a09c25a8e9e03c0e,
0x3414003a4083a559ba6854520021b84a096fc4b0003f0be1b849bfe7a2382c1a0bc000bc520bc00,
0xa01b60480b20483a3291bd6febeb3acd86921c35b402fa5419b2814d8f5e3684b14ba3e7a2383e0e,
0x90e2f951dbb2a5b9ec19060008f0185915514cbc8dd899de796c2b623a4b94e5bc102817105a7eab,
0xfc58b425317654adaffbe00c160001a4c634b12ce80b160005fd625992c0bc00a42952b4aa5576e,
0x952b6bfef803059001b86fdd343c56000515705614400590bc23db0989b69e259a0c507f3290602f,
0x632915b9e88e098320bd6c341645adbb5f99a3476d5596e7b8bc19b281400046115941680094c5d,
0x6418002571433a9ea78310c68be5c9eeceb2c19060000504a14564160bc23e1b6c2626da78965fc,
0xe7a238275b0d0182ab638320b06818000186da5fa9c2815c98a7f02dbb5f04a4b8d3098be5c9eece,
0xd5b69e0500bc0097ea70a0572629faaf02ca76e0400b07253c533a31ad00fe8bd78350d40086c56,
0xc058be812ce72b0283bd683b0002a1de9f13714c1087cd73610458002cbb2819144001288f0602f,
0xec22ef3847f3b41a4c0ca40baac2a09acd0c02ea0f141f671d9026003ca6da5714254cea7f31ad0,
0xa402f0d562598bb83fa4e8c58001b69e0500bc00f123aa442e001642f1b00be3cf128ca45558de79,
0x21b8796213800118a67a44eb60460029fc0812c3010adb2392e43c245a000bc6c02e1288f06231,
0x6db05c6e571642aab819ceafa3180ab43392c012d8f5cc906199b6c1184e15b9e88c49120456700a,
0x480a0001003f391140012a31a42958d2b3028b6aac28a9d126db1b19680ab80a0005a0a2a3a9d12,
0x8ea91acc3d93ea6aa96c3ab16c50100500008c31051600985802a3c8ea913ab16c5045a8f0c0a29f,
0x741d5124007ade7a98480003d11d6c098005915c08c4a0501400276a924fa7a6d02df9ca0230023c,
0xca40a0026294847a7eaace5680a2a303a917ae3a9b4470004a6f5d0108480004812442099bd09800,
0x93eaabd4120500094989a7eb60a25bc101400004754040000aea3aa0b414099601205311c497adfc,
0xcd84110400a96a1989f39b826003a8ea82d7d444760040526e9b662050008f27c8de4c9de7905191,
0x19280d9445a8c2709c001044d22b39ca40fa32910ec30a0cbc191a20ec00c52b6d948796c30cd704,
0x8020001f57cdb00ec001127c64637f2a779e67f6da579533a3187cb403b0b5b08bcbc145a20c291,
0x4c4bcc80ea300de8c56e9052e9621e99668540e0039e88e0f8380d0340045c3fe796259ba3158d9,
0x8f0279f053989898de779e67f6dab620e5492e5bc102817024a7eab0480bbcef5ce8691f2d01475b,
0xb2c13000140ec22110260384a9e2626465fa9c5c1c6806c03519091261a2ccb2906162598a303800,
0xa2a3310c611691b4030a0c6438da204c00112789ea7d63f238be5fa9c28a7c120432dc30c431a34,
0x30f1b04c009eefc1462f060009c41011691cac390df640500004df5815b36c18fc8f2495df0aaf3a,
0xa2ab7c0220004a04e629e1b67d605965b063f2376df0aae570a2a3ce8c4318149e40c0606bbd82a,
0x4c00088138f0d5a2e915ca310b5f52167cd96379e445a8f0c0a29f04812002a9a96a198a5fa9e6e,
0x929f512ab7ac6b863db37c2ab92e530a2a304f241d86776cf596f2c060c60480011414a44330c2d0,
0x5201e0280e04ba8ea82d7d4440118f7603d93ea6216a89e8d5a46379e7651140a00012acd3e0123c,
0x930a8bd40e00001008039b26f9cfb39d005e7f9be839c01c1657d4b78c295ba3b6f1497b6baafdc0,
0x15279060005b95b8edbc525edafdc00b4125bc0e93e9e7e40bca00e0023c929d8048005be7c93eaa,
0x9e3b59e6b613424001fc7af290780003ab3038000066c9be739d00501c16029f27aaa36f028a7c3a,
0x90277627899262ada7d04014a7c6603800f284f9feb642251a7f040a027002a3ca428a7c9894a51,
0xf64fa796c51c0ba0328865f9a08230000e091f50795c08c0e000049b66e98824000120381e0127c,
0x9ce7401416028185ba3bada519869fc102809000742a408d5c5804294a9f6f4281d6a313f0408c00,
0xa80009e4f57027000050580a0616e092a6aa8109e4a8032f50a400109bd2284fca427000029b26f
]

private def ch_2_2 : List Nat := [
0x190328de51e2e47e50091182aaac0bce833d984b589838ac35003ae2dbb166033000c22e361d8834,
0xa00c6944640878b91c373e033156798dc3300366f191752bbd609cb49cba5a4370004503fb69e739,
0xeb02dec80e87023048270cc1ea3c4f22b29038005915c87de7a3fb83568bf4835a8f2d0a05ca7eab,
0x3101e00001008039b26f9cfb39d005e7c070580a0616e56e3b78dbc525edaeabf7014809029ea3aa,
0x8708a7432904a9787e3aa47643bfd21140feda790d339190328df629478b2e061aae47b400b5db3a,
0xf23af484503fb69e739190329478b91cb8186abb414702f32ceb1e0addbd6d02056cd054000b68f,
0xe3d20af6ed6c09034461584e024000570f5a28c8880fedb3919251dc0150023187d22a2e95d656c,
0x441680f39a0e015000156cdb02f1105a16c0f23185a902fe9faac459e65151c0ba033a19032e6ad0,
0x1d0026a3cb7290a05ca7e8031a51190152608a6da195a03c85a1f0e38b91f1e76c09001b36c089,
0xd3790a40003e8c840085a23187f5e09c000b5b0025f308c00871b36c2132f33a02eab308b1bd815,
0x72ab0a80fe273994427000100529f1981400027ce6510a56888a10cab70190270023187e8bd923a,
0xca4a80427903237c2409000157402309c1e02409001f37f32909c126f4149e63753d557e61f8ea91,
0x8c00e8c56e921b8a04c07800acc049d8128d2957d63159010000090108f4f9f38f1b0ef1fc30a9f,
0xe7a2306c1b002a3cb4281729faae80944640878b91c372d81ee7a238320b068270012207b9e88c17,
0x6f4400a400a3cd5a2e91f48270500feda79ce4640ca379478bdc2470aaab02f3a0dcb63e01e5d998,
0xa440fedb3919251e2f7091c2aaac3702f3a0a40007b9e88c2907d458001daae375d866a0c6407400,
0x515bd3568ba47d209c10000149e41d8882907d45aacd5a44660aa8303c64ce78b9441d001bd3568b,
0x6c751d9db06c00a7eab9454751680e669d19038e681b00010871d05915c87c230481b076a30a2ab,
0xbd95210e7b1b00400213cb43ee7a23894178902ca420c82da505c00741648c68ba54d58d2b34896c,
0x701480900e024100b5b36c11063c1b05eb301276ae5f0aae348f2959465898683309db8c72b38f5a,
0x1d6a7c9a5f024000040200e6c9be73ece740179fe6fa0e70070580a0616e56e3b78dbc525edaeabf,
0x63e57ce8c60269faaca87c0b604231a2e95356349e30c988149f4100017254a348be54b2c1000028,
0x8de2f953ca9e67f04f2dca4c61f2cbb4051d6c190c28b12ece08013002781c662a8e7d0501b00022,
0xc601d000199e2629f414a8f29260190023c22a7cca6379e414064000b5b36c1100403b0981b8f27c,
0x52a3c3028a7ca804c009e091989009ef2c9f67a420c6052a30a29f2a30c928128d18f8becb97cc4,
0x56e3b78dbc525edaeabf701480900e01013870150b5b36c01744013000137d5fe0641d8f27c8de79,
0x859105b33a9668331864b40c495176054000040200e6c9be73ece740179fe6fa0e70070580a0616e,
0x1729fa025119021e2e4705fa31581ee9228ee5de73d0f06800e7a238320b068170002d6cdb048a57,
0x1bd761106da6297ea73e2ab0a017000d5a2e91f481aa8ea703e5fce5b6944060841e05c0600028,
0x3237c240d0001508e1f05c06a933dd25b60527995e164433a0f8c6b402bd6c0da302103e51ce406,
0xcea2f318106da623e3020240004254c0a62966fe1441000017048d5a440d2a011ce40d0030c05279,
0x264702db644266e0008ce4a8c26fa4bcc00200098a5fa9d6c0a2ab2db0202c000269faaca802f09,
0x525edaeabf701480900e010135915c0182203631a2e90a563a8d008a8f0c0a29f2a003000149e40c,
0x2000065fc0bf2902c14018000040200e6c9be73ece740179fe6fa0e70070580a0616e56e3b78dbc,
0x2e4a53e2f952ca0180076f2242075a7eab2a01cbf9775a0aaa33700d80b00261999db0240006df3,
0x1f32f27c5b189030000645002c005814f62408000086c1bd065fc01960989b69668319009db8ac,
0x5b95b8ede36f1497b6bf701480900e0101300c3101a3c0200c6c0197f1f902c1caadb60a2a797c06,
0xa456cf480feda62ce4640c9b69465785b8bcead091cc45d80b0000100a6c9be739d00501c1602818,
0x4c03a933d7ccbc5b28a2feab0940d0023c02c0b001b0054bc5a00c0008aca4149e6375542e8ea1f,
0x520240380404c030180d8f0080300b008000066c9be739d00501c160616e56e3b78dbc7b6bf03804,
0xbc5a16c87e312feabd64b302000004029b26f9ce74014070580a0616e56e3b78dbc525edafdc0,
0xa9c2815c98a7f6e9440f001b602657ce8c602d68556108662f952c902c0087e3185b6c91f1e76c0b,
0x8edbc525edafdc05200e0101300c0603402030170200f6d80902e4a5dddb5a07284222dc0030025f,
0x616e56e3b6f1497000e0101300803582626d9bd76110004000066c9be739d00501c16028185b95b,
0x26c0380404c0603403582626da59a0e195a21600631a563453e2f952c8004000066c9be7401c16
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1159 69 0x40000000000bff800000000002ef0000000000001e0000000010400002000042010400000001b2302a80021a0001900199801003220000010193999920110602050029204320000000000000000040000000000000000000000026024200000262000000240240000200000448404400240000200000020000200202620372002411c003f0000410000410410000000010410410600000600660020600262620066000620060246000660006009000200200000000000000008000000000000000c8044c00004084041804004c400048808008850044484410e00420078000000003110131c434008200033030c000000000001010000031e5c7940000000008388896fb6000000013312ca00000000404040450c1031204011102220141141151bbb9b9b78136d349166eee6808a08a20addddddddd80124534d06fe6e6ffae2000624400200175db2914d249fbfbba047d78009a78279708aa9b7db7d84026020ddfffffddddd0000000000000000100000120020024000000000894020100004004104104100400000400010004000000000000000000000406d96d16d56114d84525d000566646ee666446ecfcccca60de844000626666606665dedc4448c66000000205d85000066e4e5c04e64c4c046644464e6e4444e6e646446c2a6000007d5850818818000ff9fe6fff9ffbd3fade3c7
      ((Nat.shiftLeft 1 130, 0) :: (0, Nat.shiftLeft 1 131) :: (Nat.shiftLeft 1 123, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x7448f528dc63c0063c04590040018868564684004c8dc4bdcb74133189a642057998002d25c978b4,
0x8986e5dcd90a00044ddf1c04186e68000bb60d756e9db09a670013b5464f4e94f540ff3fc00539cc,
0x665605ed9592c00621965900467160662682ecb960d795d667431db4c8263724b4bd39509cb0a235,
0x78185cc9a4004fdae6c53c2d18f42147699a83fe550a24b43cb944ddf1e06173028000045fd8a,
0xaa6a954b393d4f2ca6b6c55d4ed3a3fa6c0004a4f93d4026b0010f2e5139a5df045e41907b8d26a,
0x1ee248f4238f80d0be1e9b000954b393d4f2c8fe6c6339ac1e7766d0015d4ed3a3f8fe00147699a8,
0x23d4a3588b6f1c55bc20089c0366009b50f2e885428e46092c2a5cf6c16958db2798425d61b44c16,
0x23c8b528d69b8006f1c55bc223920082c859b400635965fd8a6659f5ed9566e6c4514e63dcc7454b,
0x381696152f64670001a66a268075d02ed835d5db099446e9324bcdc9bc0007c1d7081d0014e731d1,
0x496a7497a619e19bc00731d09c1447717544de47c4700496a7b5721c9bd870586a4e34be71000d2,
0x77986041e19c400791f10496a7497a619e19c4006ba6f0a5479c41605226508e038d4477175791f1,
0x4c9304bcd69c400075a6058148994238e712ed835d5dc090299282400271090290a9b228162929e7,
0x6c9916a5805e9a86b029045e49c8007c5e77782a041e15c872871e7000bb60d756eddb770299c800,
0x581489a70001a66a0110a9e49cc005127251da66a1db0442a5d5e49c800091d09c67244de75a962,
0x67674001324c0d6394949c8005c8728726f0026f9ca70699a89cc1d742679c667001473827074142,
0x5a674000a063997602750001d05814062268d0318700e7fd6f366729d0e32818e7a5809d000250c0,
0x9d932651695a8d479c969d0006458e59e760017a614d49d4009bde1049e40a5b29d1d09c6756a4d4,
0x68564581989d0bb2e5836390c98532651ca5a8e61a46f8684096e5d97a609d000425135b26d9d275,
0x97a60980009d19643d7f5ecba2e58a992629ddc15a6045b25d97a609d00096e5c2d2609dc0092d88,
0x740d60581450a269ec00716001604f3527a000126d410776787166d0887b8d27900271075d09e000,
0x351de1b13c6c27d001c59b4221ee34049e10aa7a7727a001329e5e10a9dc9edc59e8229f0004c271,
0x9de609767c9ea7d784126d53c041dd075cc740388d0647905904db989d85144cf9dc009d5915a56a,
0x5127792d88685645819899e5b4265d2e660986770026d99e670019643d7f5ed9b2e58a67e6444e62,
0x1965fe6a67c2a9a80092d8859160662679f00066d7b659a166c0096d099764b9810f98a7a00274,
0x2ec0096d09974bb979109dc009dda66a2759aa4b621649da5b4265d2e660986760027c9b6769e276,
0x58cbb00185608d46f8a0579102ec00510242ed1379d626b53c435102f024000bb60d75911dc76c29,
0x24b62164581989de6d0927d60e756a1139bcbb784120900064dc759e7d001b5790296c8bb64dc7,
0x6a0bb60d9371d69594d4724226f40e11a082ec0044de1048bb1907b8d0bb0027564dc75a46c35277,
0x5814716240827f0026d9f96a58ce644060708b44f01c4163352e7f001d4748160514289a7e00277,
0x2a681000e37486c5a9107793ca000060d7576dd97702a0a5b29fc64264e22a49389e1d1f5fe20dd0,
0xa5b25796344282000641ee34049e1a0142a067e5a56a351de1b15e44282001bc7156f0801736624,
0x50a735aa817501d2ec00a09859d4d4784126d53c440a06c829790641ee34a0800a0a6d9f96a7c5de,
0x1907b8d2820002a1b1dc35066a00006a1db1b0663527f0016c2ed449fd13a09a66a2699d68077df0,
0x90009fe80a09835d5dc0a5b258ca0751d235056300e2a0c0044de1049b5041d9198d4281b20a5e4,
0x590bb0019b9d8246590f5fd7b6558a67cbb96e5d4165e44283512776f969594d433d9d1cd3425623,
0x348e0614c05a4d9389d45f5c2229c50819c001986664b5fd9f660006219658199001996717f62196,
0xa10005993c6c5b59f9c58cc11079dda0c00348e0614c05a4d97517d7081f081a67167e67c000910f,
0x9364d0014553111a180053d3a4f4f63d800a127e5a9636c9f10a685001c50802270a005f4e482c85,
0x40d064b9746cc3d00255a1e540f55254d120f4003a0ee5243d4a9126bd740f4005194d44a870024c,
0x5a563595b2350cf7b0291cd347722888d33051cc742400b81b8f8238743d4ed3e3d8d137a4f93549,
0x5d66da167e441660f40096d0552e83442800f575765d7754100f40041e851ec4c6d63d8d0227167e,
0x2ce4f53cb23f9ad6c4a04f93d9ad10401660ee2c0ec000f6529324d94e552ce4f53cb23f9b57544c,
0xa5787c623131347b03d0013c97db16d63398c4c046847741c179c23986040c0094a4c9365360a55,
0x5103d69a7f4413c6c5b50443d0003d60d859d584990d40ee5b9750552d03440a0298736b5b233d5d,
0x599656c8d4434cf675c8724291cd34290226f5c588e3e0384625414742087701b020238752a0019f,
0x9dda80ecd26156964c3b0012a61584351a00ee5b415be599102987333d784d2230ec0071d935a563,
0x72c3d699a80841d07dc580017066244a8009f8167142008a24800190f40092d7f5ed956299c56c3d,
0x7494a72d420f43d001dc7c5756cc006a1db0a9757c59f0015d589ad5d000348e061569509cd7514a,
0x6cc296b9b27343d60d8542652934d494ca09551093d514f94f5413d4052a0016659d1073400735d4,
0x2063c4e1373b4810003b62196665955912a9f58361509350d260980091c17343b0012a091445d19f,
0x94e552ce4f53cb23f9b1204810025b46d1b001805f0d44000094a4c93653954b393d3e53cb24f500,
0x38468216c456131926b0019666595591743988196d1b6f90071d6584dc9039bd0899f002529324d,
0x84ddd039bd8481e5ea338702d0b40059561674d433d341b0735e2239dc0071d9359561724d4089bd,
0x578d2380f95d93372dce7453539cf557c6026dc2761075f49425cd98905ba0c006b5b16d44c0455f,
0x5ed959ae8394a4c93653206552ce4f53cb23f9b5130e45f56f6fe830025b455056fa77441a20b55d,
0x16157110a2000759d8046850028356da66a17a350fd5d84a75a83001886297f6280056d9f92d7f,
0x435105bd703c97a5cc73871ff001a66a17a0a8d469176a16886f9c696d2c5b1c471800711ff039c4,
0x75412099d709400381337393539d5f6d5d80a829251b275e270417876616094250025b9716c979c4,
0x7397e4d1c28a03771800719ff415be9dd1068a5e9756c7116f094d481180094005d95c0955e6b5b5,
0x9750a97980440d4585c60016c7116f71961594d433d805c10a71800441a297a5c4150a600e33c933,
0x712555bcb393ce453cb2131b53f8b2001be96d6c7116f5c1c33c9805cdbd624207012d7fc0071a5b,
0x38da458533739104d4b35795d3d4607097d5f8f23f8006b5b575412099d72cc0094a4c9356c94c81,
0xbc37818fe0024b634bb6618a5fd9b5ed959adff3fa8309425001c656cb296d174550542975600d4,
0x4425e971053f8d28155e6d48557e15820226f40e3f800571762cd5e381337393539d5f7602a25221,
0x594f35c17841534719636c9d538d33739d18802e1a23e1a0001cd7a88dd5000e039d337393571800,
0x699d50010046da35b1c45bce43f86842a5c5c25e3cd1059468001be7fe5c5c9bd97890470fe000fe,
0x5b0457116f390f33652c4150a82134719352a1c058dad1023e5783e4711e1506788a1d06dd007414,
0x7116f3ccd94b1054d1c64d5ce58db24cce31cca41b1a88fa230a46e25513771750940096e1384c00,
0x98c634040100009588659a1011642ed986659567c6871d9359590721c9089bd7140e84d6c115d5,
0x7021a180774118d0019072132620002c881658e659068001940153201400349b45a5326504500001,
0x4c9ca63596424695d4b94106f8680d6f458089d7870120c63411400a117b656789c5a67420405809,
0x3518e2c53242a5b2d26d451309c5cb4ccd667c000ec450915b015695a8d41a25b621652c56b638e6,
0x6f5c52823e0384642908820ae2b5c22f56c021dd5f5074101d740d906c508744500005621695956b,
0x6b5b25790d4d5341c5cc085a6050168899f0004567dc764e7d59569659c8724d43497f5ed9529022,
0x998b0194b15a8ce399307168480020708852aa0b7d8c46840071d9359569641c833dc934c2271563,
0x410121bdda75e1a045a6258266c80d6f457730ce28430081c2255f68f6220cc690002a269a826800,
0x1a55b982612e66299069000693712f740576981da16845d5091a4005a8e66cd8d659091a5752e5d8,
0x4567c05621695956b63932728699b6784c271699cb740d64cc57421142d0050025b975a14289a,
0x48cb2284005926d3913028cf22580033a074c1c5035c0080950025c4b0d63c52f72c814ce5e45069,
0x871626c9770bc7209e2246534684004c27172cd64cd9f0016c7116f1a508428652c47c8d15f25996,
0x5ed95810099ac009e271699d015dd5000ce25530714207000d025958497b65909590a35e5a8398e4,
0x72c2b8d012045ed68400600586a11b15dd05ed954be0437009819631adb29f40062165729a12c51b,
0x9f4ce6857e8191b5964b5fd7ba117d654e7810d958db22a63e1ada66a0082bc2a87423a155b43c83,
0xa117d36683600586a20615dd0034838710f0c44c8d289002123c80d5fa06a0c005ed7c46e7d0026b,
0x5fd9946d95169a1000b1161a846e1c15dd092d7fa117d0c4d98d0831310fa28009f595665605857f,
0x4bd3372e890019470d7e65000755c508022701c2801a1651c170d7e6840068689621657280da2a12,
0x1084299fa25c518ce399800685084299f7166608022701c280194a24d65f8aa2ae6b7745a68400,
0x36125e4728726b002118686fa2c005fe12035c08461a1de8a001c5800207005a6540d666125fe6b,
0x8440038e124be897400d7011907da6a2816a2800194b1350e34be89741199ae7869816a29964268b,
0x361c0c63457c4c48e6b002789c59f699d07751905a11035bd1621c0bc310d63d0d4007021186877,
0xa1020089c003409872040c5618d04c979230d4006216572a6b46e4b5fd7ba28357168408022161c0,
0x584d939ce5466042a4a06c9781ee3e89e3402012131e143c5074056215ed8341102e1f020000d5c5,
0x2240052140444c5000dd384c52b043498ac0013d4e93737677001bc716840802270a068017d59677,
0xd283d7d0ce108f6370ac108d5da9dcc54464c93a5493e55a2c002b089354d71fd11000890fd0e,
0x4c27167dcb741dd358e546416051658462681a0e85c94080776f4608890f56c49a2d7675dd804808,
0x340dd278be499292dc9e000d535c7f938009324e9524f95435001805e9a846e4b5fd7b6543502278,
0x7753005814040e5838f289a1175dda5f5bf251dc09a3e278c50d64e5b43f226423847f124004f53a,
0x56cb31249e71420701c25f683020009e130698e5058141962680894131d8278008182007c49715a6,
0x705c3651c24c1c5080080026b020d438e7d5d9954be8972dd066560585195fe8a85e123f40e2390f,
0x701c259200651965fcb23c97e62165728a148c0d2555c57c4f762340a831870490025b975a199808,
0x24049000499e1309c59f699d070ce542057594b1350f25fd96665952597c72849001c59b42008863,
0x3c89e081bd5cdca0346f86869001c081840278009bd79254001265c4b0e53c4b1204f2981726f661,
0x2b00044d205d55f6d5d85795c348a10025c4b06970cd6394f1a25652065e981234826198a6415095,
0x325b878d6e5c5413608c00089354d723043438890008e7d8107b6773164f940ac9588995cd59448c,
0x1e42dcb70024f4ed3853d3a4dce92f800958b52310b9654996943518de2dc00489272d4b500136,
0x2f8ac958b52dc12784d714c00504d54380096a594d9e05c4446bcd700143518de354006b9ed1a8c9,
0x2b012784ac0015f571d83b4002dcac048ac0024f4e14f4f9374f4ed35c00958b535cac000538cd5e,
0x6540e5c9641bc1a365ca839fe1b97a8d63e88d620b1b343853348f92488e3b4ac2f8d76c42c000b7,
0x2b0b595e582325a049e12300057db57915e5d4d23b492000be35db114c007021a080776f43765999,
0xc55f8d02c0000e5c80d365ca8197a2319643c6023000591601b9958d63e069627f9b34385395892,
0xc4128d02c002784c27167dd5699cb740d6394f10581459481898942842c231bd080221609e87123,
0x370e73b42a251a88901613c000b1c59b4200885870164801965ecb2656045844f819230355c871d7,
0x802213d65585953957b4c1969b56413c00818966590f48d7f570d93c9309b6002a44f20dd02cd5e,
0x12469429c10b08113c682c97465808001723c9307166d081c05900d65a065ed9581161204006f607,
0x6384f001966897f5ed95690a66419d6016162449000682c9746582c00132022529324d94d6c7116f,
0x99b237142898689ce681a40005147730707f5f704468000081264b59160655a3694b16698b5f165,
0x7e1700490a8d0515d8318702a05de47722619c268f88100090430959bd250a8177915f6c17677144,
0x57d5c8d0318702a791d85d48100069364f22065e57db5972344f10a0c4dc1461c5081789869001b0,
0x1a4000a88c4291e5c1793c88c0017677144099ad6ca3e7a00a042257e0415e5e401e687dd4723000,
0x8d0301a4004512051da60e234048116b9f89a095230001a4867f8816c08c870318d0127e0909bd0c,
0x269a66a01d730172313f6ba685d579770d93c8261463e898671a4001a4ce3526e22dcc2315f4fdae,
0x38d474fdae9a094001b07e5700490a7e0512410c9bc178994238e6e22c8c7308c000696a5a79b947,
0x9710a144943649589e2605c690014238d474fdae6c6684f0673ea3e58895000904326f2541789942,
0x870318d01223096000586a21c51c318d012230901c90c25000784c9045e97f46a230001a4f32325e,
0x8891700402510a47914971705d66e980d69854a72c90214d97f8508600a8f8960a82677091001a8,
0x77175210005d88489e23508dc511dc0a5e9074347303400051051d035884210000488c230006f420,
0x6a147231f9211760d059771443814221dd089c14218007fa3406886708310d034001f334829511e4,
0x699fd1a8a10006c145a889d47508e0510a06c8297717544de19bc91001106c1802440e5c9734297a,
0x871b608022241c00a8a052cd9101dc8f81519c3e8ea180acac000914291e451709b9b46dca06c811,
0x5c9e1244002850d470732b06c6a21c51d72784c9045ac7f46a6c963588fa284004291e119706f575,
0x45f6148ac19c508ecb500226051cc7403006e3d8742e0fa3e2b0001b091511a8434291cddc87175,
0x538b50006a324117d8522de262b0147323a0c0be000671423b2dc006a21c0a46a03972771ed7f8d9,
0x8f90c0346f09e1a218002b027059d08f81b0fa1d2b00047085150b50a979770d92f9a60741173240,
0x7e412285806d8a02b5b22451e451751cd4b2d45c9b88818dc26f5b70680e5c811699fe364ac19cb7,
0x14414740f321c960d00e0d000298f3221b66010a1b1475e0e089d42284004f0a06b48800086298f3,
0x6dbd58806890f9784970d0005ca6f6f50c24084000345c9bd088940d000231b52113c381b450a27,
0x6d13c511ad6cd620d0000d105210d9231b54f0e050939529cb73a21860310dc2f7003e8d23e8e422,
0x6cc940008697a5c0d0b1601b64f0ad6b5b16d5620453f7d9bb1a8297e9de510340010a51c345e82a,
0x7c9ba5f0be001e47e84d2d400351a94015c249b47e93c5d4b32580051d006c1b46ed3c511ad0a562,
0xbe6a8d74fd00259bb0a496001ae6c4294f0b55d5ee3b57c6d8d70002a2593f6c53c2d57577026,
0x5c8a36f4221a4690008489cf25e0be0010a4965c979b05c0f25e4842580025096451106c26e40094,
0x2cddc8993c099b209c176f4e78f972154d94143e52a1809c00441b05d8be0a9dc510266b5e8041f8,
0x51cd438da9508699795c97027210be231b56d13c0d0000a8923cc276d13c511ad6cd6209c005d978,
0x78575325d74fc487cdef0a494001aa5a4d47b93f6b9750a5e1790122500099d474a88c0003425096,
0x23094441b04526e60900428b4000b4428940a8a36b53c7c9ba6149400162099b328c00210942c44b,
0x4cc2089a2f140b600119539cc744144ce2674c5048000749d4529cb05050899190013267cd700034,
0x8be26141260016c9b5c45bce435d102d9672f10a43113151793652061580400ce539cc7457e70814,
0x88158e8b70ca240c80059cbc29504499cf4c92074dc520c228012600185600cf5f9c2081c535c14,
0x59cbc749d44114a72c16465c520c228003200132999260014e731d105933499109b98f985c552c20,
0x589b20a4300b9dc8f85227e3a91d4b2d8000a8a36c8b696e5d4250a981755e46a770e20c90049910,
0x41953418004f8f6934de459554a4004751254d1d0024f4ed3e3d8f60025796127001c508a00214e6,
0x41a4c9364f4e94f200d8938dd5b54c9211600140551283600055553378db2348090cd85b88000116,
0x529ce74416159358a8b60512089a3137ce24d1626b5b232e190a42e8addc8f8524389f7194b4753b,
0x60916001165b26d710d75bd10391672f0847510c44cd9059204580096d0949975441672f1d275104,
0x42980339345f9c2081c505223888374a8009b5820510a600ce4d17e70a23888374a8004590042a5b,
0x390835dce2888cb4d0da4d80035c144422659cbc73dd34313514056888e24d0cb3692f001854aa5b,
0x44cbc0c80096e5d426604bdc508a004d9104ca6163dcf2156a39936001672f1cf431324d456215d3,
0x7442e0c23e8e89f52dc64bc0035c1d731105396775116000324594e731d1059334a9369b4d74bd10,
0x88177090942a005d57976c154bd104ca89498d62ad16001672f10c214e45de262dce2329d2529ce,
0x60832001c59b65b081c2429805f8ce4d8004ca8935dc535a6d96c207090a5f92f001167166d96c20,
0x75a64cd3c4d016050dc889354dc0096e5c4580045032699a80a8a36c91661536075cc5390042a5b,
0xa8a328c005393f731d16c416051334f0dc4d4c2888d34d0b1368c200185401805393f731d16c4ce,
0x13c52e3655000748e3381695a8b11e8ad12d3c6b5b16d4cf045347d8a388c84051e19106a12c00,
0x6a01d730a36b54e4f15538032000c2555d212d6712c0052939550d2718c01f04d366345c9bd08955,
0x645132c0ca5e5e5048117b4c2001ba6d9b42944b0003297916429089756c9b5c435d6f3913712da6,
0x529cf23dd3328e2140838981471600088ca000cb5e5aa32800699a80a8a36b5b212d3c6c1672f1a7,
0x6c56f4f0e434c9429494000c2329b0979169756c251c43916f3080059cbc6450c44d4e731d115816,
0x74940025b608cb0026e441672f1a744d805d5aa0a8a36c9ef294ca0025e45a5d4296c401c44fdae,
0x5d14e4fdcc6b9b176909075a60406a7d8ca0011442116978c2000c26153632d0a4014e329cc251a6,
0x250ca4018056c2c7ae6e42412735756a9d80a88c001834242c232736ba68230004d90a2510056c2c,
0x16547539a67301d328000ecd27a9f5510116d41d731ec574387c634164590024b591606548c4d90a,
0x4f8f8378d12fcca00255a1e54549223a0ee110bf3f16e0015254d125480051d4e699cc0753700284,
0x9d96e0015b2c9073287b131b58d1ec574226f5c54dc3b352757a9f56a0a60744a731d037c875b93b,
0x5cd3f0ee619888c001b17693c041f45cc0044d6e51d4e4dda6732842bc211eddf8d0115b800670d2,
0x3b8442fcfc110004ed3e3e0de344bf32800986622c800231965fd7b6110a60e645b95b2c8ca9765f,
0x129b57b0e2574a632a55950e8a1059164001ecc38d022085bd73287111563e0de344bf3a000488e8,
0x98e80017a611eb049b5574107c1f4510e8000d2352756a0246018656c2c9750941e5f5edea7d411,
0x1ec4c8d0fc000fc3a0e8000af1e1cca101d1e000614666c0fc000e86c06c7ac126d5ec574a56c9f0,
0x320d43c850a00056c2c96e85975759910941d7b654783f137075d0416712c8e897ce8001c5a1022,
0x9b56e001965fd6e488004fe5e6b91697652936535b028711055bd4e4ddcc86e6d0841f7000b59200,
0x4366a9f27a4880053937731d10841f7094a8016e65a6a43d225fd7d5a585365d320d220024b59109,
0xa12260d7577144099b25cd0d4414e4ddcc714a50841591c280026a9f0b996e5d986605cc0099122,
0x731d17161b4411c0841f7014a05c150306c294f08f8da91c2b5e23489812044b77b596184e8000e8,
0x71420089c28012265999655649b51b2c05a34d220024b5f50f48cd929483740e723d220014e4dd8f,
0x5e5dc510266b5b23a10d4881d9e1cc12c385e9f8048108d1737e5646590f190e8000b0295e85cc00,
0xa539c5528a262549500113489964256428db29ce684880092c7843ddf046731ec648d12200175,
0x142245cc0065999655649b4e44dc1d731d04167112d7a3c851255f2121e8041ed1c10c1505089895,
0x9756c7116f3649592d0f5cc642bded04a340c1cc7461b07dc00ac0c8f895002843901d740601505b,
0x24b43d73190a9a061d075d01f4837f8e800147699a84882a5d5793a2857713f979ae6c51651026,
0x699a876c2a5e544099b2a14d9348e0571423a1965926d0744b9e229750415e8fd1040012da95e84b,
0xfa3e588f91a8976ba240441b8d0e80002a5e4a36b5b24f06a348fd5e86c6ea78415d4718ed12c00,
0x7403812c84365884f0e03a142416279e0510d0f22844b001b16d4116200038142529ce886180d82f,
0x9c5057194a73a188843e0c4370bdc08f9623e47e25e298915f06e34284006d0342f8a114400075cc,
0x3a15c57ccf5e13489a221409b430e8002291f8077001a03dfe8f01b4e6323a0003814289c1474051,
0x9c50552e3304dd49116304c00400e87d81c079c26f41a03c0e7fa3c8dc134e53589cd65e01300097,
0x3b1462365a9648d00149505124480086a221f9348b0f357c7e0001c079c26f41a039fe3a000731d0,
0x9c8e3414a052e4a8cd003a1f61587e4313526dd1234130024f4f9514f54f541013b80095952448ee,
0x7183d3b47e00084364a15113c6b5b16d5dc2cd620a4ee04c34221636a413000130601405a2650867,
0x1329ec4b00196665955926d3904b04c2a5e4a36b5b24f06a348fd5e86c6e87e415329ec13000d7,
0x73a278845b4d4140ddc28901c152463c578220000a9dc510d2381c65094a3b67e5e8f25e1348807e,
0x5108d0004b4147e221444f14b772330701e709bd1800e3906424dfe89c83740142200038142529cb,
0x8909c150f12700007573740642a45020e1d7f87d284007166d080222a60020dd005a2450893381dc,
0x15400529cb739d18605b20c9c0a97a770f2099b25e02e89a3e1500a391fe1909c00227885780dcf2,
0x280ad7a4e8000d2381b45089c4145589d783c9806b15c2cdd70409c0002a5e9a93c8ed5e0e789855,
0x5eddd1d45e8cc41001751041392d7f5ed0f3648d285dd2209c5113c6b5dc2cc293a0d46a55c04c00,
0x6b80603639222862343c10ce10f0004858132242234004f5504e8f7220005113c6b5de621626590f,
0x178e48e86410c00048106d4100001d62269731d03f43816d7a875e104a34088646f4e47906070029,
0x10ddd0f1c59b6810887b7863404843000107842a1557a771056a4fd099b2529ce745617ec3026c75,
0x28006d17609c27001a66a12210c0010d96665955916e390515e9a95702709c0092d7f5ed9543cd9,
0x640065999655645b8e412d05529cb739d18606f26cf958a3e0f80a36572211bd0802205dfe89019,
0x16cfd892341cc1608864715e40f029910190002a0666da04190004b415c61f9769f89257c641ee34,
0x44c4397916976529316c7116f09c0a92d7f5ed0f36419784129e410415dd529cb739d19a4360e221,
0x4250797d7b2ca634154a739d10f0f926ce61907b1323406400575888d9dd1d43c000f93d49b09c00,
0x658d95fc3e00139064c00ecb20f0439ea706f27c5bd963657f064000b25f96e5d0f0000642c96e5d,
0x41dd9a4383f6342986439df94c9c643455001c59b6810887b7863404851000c00ee706f27a5b96f,
0x71420089c28017d20cd91bc005b1c45bc511546c6a4f212d0d9f94a4d1788805b002277841473012,
0x4ad4a8600a0024b5fd7b6550f48d6116e7a4354a72dce7446f1546ca01a9099b27182e27e3e15400,
0x66509655645b96c7116f3900a6d0b4219006a4be594a36c9f9048687e2265c9bd05c0a0004b0290d,
0x739d1199352cc2757427001b45d8b3574f91e1dd041d70a97a771a9099617ec3e0011310c3e15596,
0x348e0508190295b0b10941e4b5ecfc654276143b9c1a66d278028000f82712e78698270010d4414a,
0xf84b35059645b05a8a0299b27b029131b30f800615696444b001a89fe756c03e0004b9e1a606400,
0xe0ca8d255a1c2221dbd95044558de344f82fc44000a0299ad6c9ec57429131b3154000ecb20f019,
0x5e9b011000199766c059001dc7642a041d715400351ea155106c1807d5881e01d045cc7415d389ec,
0xa0066350a01cca66b5b233d5d0a5346ce231904c5e2410f8000f0b24150352c5b00059350446a27f,
0x33c5b0024b5fd7b6550f48e82a00440015b0b25b9750941d7f5ecfc6543e1545b11019415154427f,
0x5c90708f38991c17068028000650d4405b5da7e594f34d09138d4a746281c0723f45b000d4244a6,
0x90411119666509655645b9e75b1626c9c40a56f771e43901216cb4219f86a4e35c8846f56550820,
0x5dc440003e48db092d6458162655003991b5b26d710b45bc41000a058da90f8009900a5103e44c43,
0x90006599965564588e6111c59b65b08a5d802602151c9844400019440a058cd438e7e9f5422fa27,
0x8804100144091db7702a0a5b21044492d7f43d231b4a058ce33f5422645674227a12715de7e3cd78,
0x6550f48d61105c5a106f740201581638a242a444000199f90d7194a298fd15a30081c25f4f25e134,
0x5943d9f56c7116f390be28d796c8fd1a83d001c59b42246e7d8005a435100f5c65945b0024b5fd7b,
0x66595590a79b51b170000641d7310d441c6529ce27c2e8f84400044659996556416c1943510718a6,
0x3b2e50f9867c96e60974440003d699a876d79099b2111c508017892265dcd9172842a43d00196,
0x1c5081c21724b5fd7ba117d6550f48cd95846f740a96a6241b1a80586600196665955927d9b45c,
0x595797e5f8048240024b5ed9543d23585a92986c601a889dac5dd78051cc3cc38190af8d1f704468,
0x6c1440f9b276ddc0a43d00024348e0508440f5b41986865999655649f5005b1c45bce4218696a4be,
0x58144348f91a1a875c661a4005e8266a5fb5846800012041d8774296b84a198005ed0046c3e001b4,
0x65455510d2380f950827699d6128270006675c2a7604ca10270650444041584270003d0f99515599,
0x800312161c8080e09c000667e441631c800348fa16c199f9105945b001a66a2850a8410024b5fd7b,
0x38d4205c0075e1c048318d05b0006909d966651b65564400e616d447702a0a5b275c121c9c508a34,
0x2e4449843c090000915b0b0b35744109c3b60cb90f504065c53f0226596482e025dc0e16c1716226,
0x936535b1c404d6f04c0056c2c5d11b0f8e63e4fa29c6a25c4d8922676020714141b419910270003b,
0x75c0a000275fd7b199d70a9d8130e6a109706626415771f82700196665955902709c009791697652,
0x584667edd7098130000a5d4170901356c2c96cb31053c574d2380f9508276d03e65455665601a066,
0x3c97e70820181bd3900e191fe05c0056c2c96d0a45d752cc414f15d349b43e43e60195155a966560,
0x6d1914f1ad58d886983404c0092d7f5ed0f364174f188774ad38d395295405c00381b4529cb60083,
0x3ccb34d048350a02b47a7da231a8149101700013978c245a5d4296c7116f05d9666595591009b4e4,
0x6b5b5621a628d62048e605d5b0b25b2cd175d4170025e309169750a4996c9b4844004d711e15bd75,
0x26d3444d0c8a05015037890170015b0b17496d170f8e63e8f949975454412386a75244594240013c
]

private def ch_3_1 : List Nat := [
0x6659559017348e00925e30916975c6529cb739d14296c134b11f0a7712345bc226f4e45c8fd364f2,
0x739d14296c134b11f1c43f6345bc22190e4364f21808e26dc28c1135f9652497369a440a42700196,
0x45d750d0003802756c2c96d17429085d5c61044d2c5d83f42a199d709c00978c243d16975c652a89,
0x7757b659640c8170001305e4b5fd7b09d3c621dd0d25e30916428ad38d395295404c0056c2c96cb3,
0x2e199425955d5002cc417513c7184d1f1d88d01805c00978c245a5d4296c7116f554e3380ad4f188,
0x4f1880625e30916428ad7757b659995909404c000b16696d914208c0600005d5b0b16696d0a42126,
0x2c5802b5b96dddd0443d0010a69df5609b06dd65045b909c006599965564250180001305c4b348d4,
0x1054a739d10588e2d8df464580004b348d409d7b658180b25b231916c167110000f50a09e5b09c00,
0x336411a40039a84180547097d365205cd69774d42b4680017b40196425645d1cd2f175399d275104,
0x11569600d416000161956657f2f58441d045d4b31055d1a4e61a060708d23817d300d9160001904c,
0x6c36708548917d140d91a40065999655640c8320018532cd4429801a00056c2c96d0a49910161be,
0x3886f2286d002841a4d438d69301d4364e222869000ad281b27741d731d0752400c16a046348f4e6,
0x2bc117b4690025b429262f51041c69190cd904121b4d42b5dd2bc117b47200169749d4528c072cd9,
0xa10d74406d298d41a40033ce51b53221c005acc37487e000bd2e913440691b464334d4904ad049dd,
0x3151105c001a00505d141603292d7f5ed0f1a4d23806da24170014b1c96c7116f364694292c21c7e,
0x72dd083ce5774160517d2996b0401c89ce4635da75e0e81823080776f63586a2203833826339dc35,
0x7000115a06001c000170283b1153260d8532e756a0d2352746015b0b1c141d093f17b655309e271,
0x59486258250004f0941c0001712cd23501c5ed9909d9d678a605c00028134504409c000700a04c27,
0xec0094a4d5b1723d9fe3891d2b0d550435000fd7897909c000f9005b02c9b50a69dc45c16f3cce4,
0xd4000ed1d51943354d12fd0254d683311f42dab4b9cb8ec6e0ec003d93e4ee4d378d12fd02468cc,
0x529798850e47506934f60ec00168636f5c5038460d65d982611483b3bce2529798850e47506934f6,
0x6e412045a60a5fa5d46a7bddc7f4271ccad7d9740d51c1483b5b26d7116f390860940096c3b3bce2,
0x8e8e61949b410607097d5f8f30d400645a76a58009c006599965564095916d1b06dd4b595636b5b2,
0x48db056c2c0d15d96d174297560041154e33f54a739d1199da75c4a0a8266c9dd761fb0c0761305f,
0x5bd2c3c8a6119bd394207012d09c000964b5fd7b654270d561348d40f50a79a5b5d42c4782500110,
0xedd48c0207097d5f8f20ec00074566983b000a6601c62b5dd5ccaf19241048117b4350025b5b1c4,
0x9d0a4983b299c652ca02b5b2774367097d364350d40007dcc0c0368f436000d438cfd5854a72c6f,
0xd55b0b25b45d0a49975441151043b299c652ca02b5b2774290d9c27617d130d95cc350011e43d23,
0x140118924106c1b0015b0b0345765b45d265d510104a06c86a0a5f676012045da0ec0092d7f5ed95,
0x379065043e0011d4494336cde3194d47c3e001352923d8f82b0f4002145406c1d0860006c0074240,
0x354d1524bf47c440013e4ed38378360003606c1b000ef3646a239cc5dddb900708983e3d93e4ee4d,
0x148b789844051c58002211400732400c23d0ba3e1b8443d93e4ee4d344de2fd49460440011da1d43,
0x7323a0c01b0025b11045051c524044001ce8a1354d0e5128005283d3ec851503e06da61a8297d9dc,
0x6c004411c281ad6c83d3ec5406cef1a9a85e4270f81b0001b6986a0a5f6770522de261126d2b014,
0xc11d50d4136cde3194d47c3b0013e4ecde4a5410c0001e8b17194b2b43b479751294a06c6335dc5,
0x4e94f05219200d8938dd5b54c920300006a239b2751630f800699a876d885e4266c8273f47023a40,
0x52c3770134152241403b2d83e3f4df5e4906f5626b5b22125b0a5dc43852475069324d4ec3093e40,
0x5949f7502f6a1db099b28f82e0b8002d856058143f5208c57937d3488d620be3e0bc007184a394fb,
0x72dce745104d42e56c2c0d0245765b45d1539975150410f8fd37d79142218903706c004791c5d430,
0x4d1409435659996556406d0a46d255b02c9b5c435d6f440e409d792100a0010006cd438d4aa24a7,
0x4d7928db27e0a5049b905c00789aa049657e413000010080361d8c64a65010bb6618a66c170700a,
0x51528090005014849025000d19255a5c62d09000388c9140368fc1c00177051c5390222160006c00,
0x14e4f4e94f09153524e95012855cd0564470b8e5914747080f03c002a0c18b82e000245602537557,
0x86c1f07421701c5030158fa3a0ac0f0001615829771ef06e264391d4ec1c5e5d788e1c1190a41a4d,
0x7421701c26f0266c80b032005f4858340b001645819505c73299b66e54b281ad6c81203da66a1db,
0x5df8048106e5dd594b069c0f000a66d9b9281b2048297b5ef04561775a72b417001a66a1db86c1f,
0x1541c6e4a605c1700012131da06cca8991d4381c00165295b26a82605c004700f6597f5ed9502c56,
0x56c2c0d15d96c4145416158df05d965901b8985074d656d9b958db204829769dc3290e4740f0017b,
0x600df3697e7082007dc5052261422f05d965ed9577561041eb05c0092d60655f69f4107ac170000f,
0x28db27e0a5049f904c005fd7b7e1dd0402e0001f075c26f17e5c10a0900056c2c0d15d96d1542856,
0x17503c2e36813091a605c1603c0060073428468721e0a8426c9dc0982e000da0902e6596404d79,
0x3697e708207148b051104562603c564d0df8883788c2a771d843812475da3282f0011e0b25b45c17,
0x501b7156408196130a97622424c3500226888504d5d3371636c829771d843812475da3283000180,
0x7099658db22a86a7d81c0005637c35888304d58f9b862715cf58db2081c20a4aa771d87d81c07000,
0x9b86271420089c22a9dd5ed967d9641a8566ca0228c0e16c1c0001c4550463e6e4c862714fc73c20,
0x7000070da358b14c8cf441152905637c358985074d616557b6596419cfa8f8a0070004d01c4418f,
0x15b0b0345765b1050a0582f071b003d8f9b86223dc5359cf08022708aa595636ca0077429169ef,
0x8e94b030006c00f63e6e23dc573c22595636ca000bdef0a8296a00f001616557b1699646d649b42f,
0x7142280085398fb1483d91d4b05400699a876e1b07c1d085c071415099b21080c2950a8f8620ae47,
0x7012d41a4d93d3a53c2b094dd3a95707c0054d493ac2b0014b2b43d7d8d6149342de233897907c00,
0x9324d14e4f8fe454e94f140f05e6230ddc00e8393d015000730541d07d0a11842878150001f370ae,
0x1411d41a4d8fc53054008981406dc52a4208901f001965901b8990e4753b054da4d2198892c4d506,
0x8985074d6558cfa054005fd7b654e207c5074d6558d6134c25001ad6c8a50a5dc0557f09ce207d0e,
0x359cf4b020089c25950a800aa2addd5ed965926d3ee5d21660984150011c15815095965916206cdf,
0x89c29b50a800aa2ada69766098456215f63ed626c87c0a63a7705203c00030160558f9b88f6f1c5,
0x7152c081c24297e0ac00441239ba4b5905c4d8150000f0551048d8f9b88f6f1c592d6452cd64b020,
0x88a191592c4297e7083788c2a5e5dc3890e099ad1411d41a4d3d8537b63504067775965ec0f001bc,
0x99b2434197ec59294d303c004514e731d1528175d41c03c150b8da04d34091a60582b22c1447226,
0x4242c0540051da66a02a0a0130000f25547699a856c2c620415757541d091e24b5ecfc655f04dd44,
0x1c51446f078238ec1c0012c368d6119bd4b5c0080190025b41d09428bd05c00614cb4288c61032,
0x7b411329dd4765651a570701489823439128f9b3378a21ec642a5568ea1f3b05d1f5317f1fe13811,
0x774e60707b190a90523a87e261f4237fa3e20ca28fc53476564494695cde13956174ec7f13104400,
0x9b16e044002f1969b10f5fd7b2f5953650a065a7595616d9b97994b58d6a6b5b204829108111848e,
0x429cf188aa6996a7757b659f6590563120b054000541794a4c936535b02c7104344d6f058114426e,
0x31c1b74cdf8985006000614cb230190011063e6e23dbc714d608022708156c18532c8c054004b02b,
0x43c2c96d04428bd07800158256c8e20a4a507def1416974c1c00196061645d1672f02c399cf4108f,
0x14e4d94a5b418190026e23cba6f0d64292c064000640c0581892d7f5ec1e0708f2e9cf7996906000,
0x5917459cbc0b0e673d0423cc706dd337e261400c0024b5fc1e158e207c50064258fdb20a5dc4391d,
0x369845f9c20ac24699960c8209b8140596459cbc0b2264aa2f41179140563880c0000c0581965832,
0x1226d390d3075a62d0a504400105da0a4127600f0000f04d14539cc7454a0457505418030cb0b90a,
0x4d4489b4d3075a62c416050da889340440092d7f43cd902d27058299681f7710e054006599965564,
0x768d3120150017503d5b30a5e4594e731d1976529350a52a535b0ff371c49596f055966641165564,
0x1ee3d064007166d1bc221edd38d15f048d376a880600065999425955902c9784345829429e40484d,
0x45c180016c0b1c444d0f5bc1971418081c26017e368180001d051dd888104d1ed3688e2b9c239033,
0x81bd8bc0e20dfe0440096c1745c170010830a5b0b0190014e63dcc74416528dc4d61a4b50a06017,
0x63dd1528175b02c7125e10d1343d165bc290610a364bd2d4641ee340484d768d36da88600da5f9c2,
0x313f6b9b14f01151c132555b0b03c96c415d664425072c8fc41537030000441592d7f5ed950654e,
0x7047165dd5441c70f15e5e97698cd320d5f82a3408811000010080361d8c64a65010bb6618a66c0a,
0x70a345f4226f6830358081813001a66a0436215b0b15d96c4141cfc1e01d731d0389f01e438099b2,
0x3e813181c04d415070001907b132340600057c9d8d238089bd2080676815000e73d55f27565181c0,
0x954da85a100c6779524c5e8c58724e2256d0fce19087f02400595611adb234d63078000b55d578e6,
0x398fa074160508e4cc60215c07095f269dd898e23717d7601008d355d9da88a01208ca4d0098e239,
0xa200e1f5da8940708c00268ed0600056c2c96d073f1d56f81e441c70f1660b6635755e0601c731d1,
0x8c1d051dd041e10a97a3c93488935370e74cdd157c9d7923419023001c59b4221ee340495f34e03,
0x88807000641edfe8d00e1f412895da01c070001608c23001ad6d588049dd784267787517a3309400,
0x36407014086f9c707807000076118581007000086f95e08dd020e01a2176060e72613501cf35e134,
0x8c286118532dc18101e5b1109e8070000848dff07828000050212364c1e08c00979169756c7116f,
0x1c42997916975c15b15c8100b0011048e6a0a4007300b02c001240561185680090000944d0f09407,
0x268933e82900183014110026401c07001a66a00b56c415d6640440b0004343d7576c41099b202c79,
0x4c1c261351904c8681580dd80382a16c1300016158e207c35141cb4ccdc4d6224d0da5e9d7049d8,
0x140832860177688060102cdd75797a39cf226178898150015b0b25b2cd156f95d079c74415e0a5cc,
0x3e88812086000e81c0f000b31550e96927958f66b80f03c0057c18812011f0858d0e41901c0006f,
0x4365b4582c9780f0001343c0f08c2803c009791697652935be94d6c079c471d6f3641c055d00581f,
0x3c0003c0704c2c96d07414fc754070010f04d054351697813001d515dd01bc13001750440803d05,
0x4150d45a5e0200092d7f5ed950240702c0f10c110210543516978070015b0b25b105055d5d541cfc,
0x9b55e571c4075cc740d38056f0e07157cd971e3420d7a08a1402c0056c2c105095d409000430444f,
0x620a36c80910c085d5790444113c0b440712946c7321b0742110a6d80e12038080025e45a5d6f96c,
0x15205570182ccf3579784d0e78893503c001adb2588e6025936f8fe96c0b0016558cfa02400699a8,
0x828e67731489938e15b43f1fe42060002cd5e04d5f269d8054003cce75e134261358881300085,
0x1800074140422606010001805f8f2070004d48273a228e1340c60c87018060006b8c91a8107d810,
0x701c21001c278984d5ce1ba3e28d6201a15820226f40e0180057db5041cc276348e0226f482018c9,
0x2dc74425e45a5d94a4c6f96c9b5c45bce40197921006000d9019a468d800180003d0c0555c8041a,
0x4ca36b55e03c006d5e45789a04c15001a468d8004000211726f57a0889081e152040f001750444f,
0x48d38215e0381081d8603c0057c9a79012001ad6d4a3049e10400013c0b6f9c703c100541257de1,
0x190944d6e5b1c45bce403c1213c0b4400600005614bc67910754120025e4580f015852f19e755be,
0x6699e2980600105435169780f0002c5d25b424e60444f455be2140b71e059f40b0006b025b202c00,
0x4298460196665953399a5917e7092f0801a8280500007659996556402c0603c4f015850456e7559d,
0x72535738226f40e5ca08364102a1c01b95e1023e3e96203c005f180804ce069c25f80b0000532d85,
0x5781071c1c70820181bd3900e1907b80e341340f00165584d30400065999655643900b71d65695c8,
0x6b41100020181bd3900e192031f04d8d0110011305d1e5b25e459c4429be5bc0f92d7f5ed9543c25,
0x6f6220393580cfb19010001c8725351922206c120025e45a5d429be5b1c45bc117081c71c1057963,
0x6f4200440092d7f5ed9543c490451009d0a6f9655841033d636c9341c5cc058125f82b7081408060,
0x88814730716c962024090001196d6c711705bcf3391653f8120010a6f80b5f1655b0cf84d7e7080e,
0x589b28f871730670581489809001104701264d65695c872535089bd7140e84d6c7116f390f315134,
0x65999655640265e45a5d429be5b26d02dc471d6f595c8724226f40e5ca08364a8121c02cc0d578fa,
0x7081c5f40e001646597f1904c84a340387c80c0d001c7595c9089bd03a13590646580b0000f5d410,
0x25e5795c458d3428b0034000b0345765b4550a6f80b6000d39885039996567d0460502c005fc60,
0x25a66a17576d885e4266c8410359371d651c5cc72421014007fc0d440710b9cc745a4091333680d,
0x6618a66c0a0300501c066596402001000010080361d8c64a65010bb6618a66c0a030190144f02c0f,
0x10080361d8c64a65010bb
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 792 72 0x400000000001ff800000000003ef000000000000de000000000000000000000000000000001100000400021100000000010010000000400020000001100106020500292003200000000000000000000000000000000000000000200000000000200002002000000000000040080000000002000000002020002000026202720024000003f0000000000010400410000010410400000000400060040200040020044000400000040000460004009000000200040020000040040000001041000000200440000044022440020044400044000024000007722010e00020078000000000010111c5140000000220208000000000000000000021c4871400000000088a8086ba6000000015010c210400410204024658e102220401990332100104104599999dde810418410666467828828820adc5dd5ddd8000000200444545445020104009002001951841451841fbd9dc00b03000a2082d860820831415000010000ccdfaf988b8800000000000000040000000000801040000000000000000000000000000000020000000000000000000000000000100000000001409001049641041041151546404c4244446640040084420000000606404604006786c4660006000000001a00020064626400066200204462006464627424446664256422000487e200b8002180003f9f67dbffbe9915aec067
      ((0, Nat.shiftLeft 1 130) :: (0, Nat.shiftLeft 1 131) :: (Nat.shiftLeft 1 123, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x9a31002ebbb6eebc2f1559655aced8b40064a316398789e29002298b59280231639e98ce3009a00,
0x43e29002379eddb80000004027ddfe802297fe316262c09a288d5db7fc008c5878ae327a5db8da35,
0x1087db0a71a2c278180d0a9e6a367e0c834afe350022811e008c4008b22f09a2861c478120070dc9,
0x71de681a4409dedada0a0f5e3a3a35001da6224488dca8d80077047249db9111d43285729c7869d8,
0x8fa8d06ac2000320d2bf8d8004b51c725858dd637023109a358ca9d8d91d628439fa847b00a8690c,
0x6263561e278ae32770929111d729c786ac25353075635001c98dd638c5e9700269fa2302d9aa2e36,
0xa2f010011d4809124a9dc0000bf684bfa32a7490bfc0076c0ca16fe000c430a1abf4004a9266d629,
0x58dc0c062c8be29096094801c6204276a8ca12231fdca9070200300bfd2310c91a128d1087d89c1a,
0x711d98127103a1f001c97021d8ddbf7a522617002199a829ca95e232c1ef5f97e0012d471c961637,
0xc098789e2b8be3208e096c01a0729ea2d995817e4c1bf8561f475202497e0008666a0a729c787d16,
0x70b05000761c87a4af040001604661b05c4804210826fc0c009060a22657001238788972a0a87c00,
0x25d82dcb82c0019c691951ec180055b04228843c13bc100057b04597056cdaf6c527c10008aa76,
0x1e8764ac7a0008a210f04ef08002ecbbaf058965bcced122f49762682df07ad43c1c0065d9d4ee5d,
0x4a12c2dd280015b57d743c4f10030755b08579af65db38aa76809cb6bc001e965c15af6c5276bc00,
0x2151b3d1d45120f6445d001e52ded321400215981dc001dc5d5985d001286d08580e149ddcc21400,
0x17400bbaf01dc00bdef85785c6b6a99d9cb70a02be5a3641432d9142ba5174cf1175281dd573a982,
0x61696c0e06970863569a931afbc477bb05dc20671a55a4785c3410e450b6214005785d1712b49cb6,
0x25c35708930b755962bb2ee2dc00bc4671a47747aec3415a4385c2d9142dc008de0076dd80391f,
0x1180e47d85a58ea970863569a930b7321afbc45d1deec21400b4ad43202fb00c800036c0ed4760ea,
0x47c0e614eaa5885000c805a6171201810d103a7d3a846a591f614f100206a18d132000215c380604,
0x76a9ea303b66e5787d60729c78561a6d6236fc2d701156f4f12147f226c09702f05ad4985db71204,
0x915c472a652b50c449363ecea002356de3e90f026262c8be29098258a233825206c01a0718810890,
0x4d8fb46c00771204a9da8bdb7a2f011f63c03204a140924e713d000916af770f10012a499dc11e04,
0x44047811c44b0006219aa2d280021e88dc7869c00442d59e9616c454a8ea11e046b9c493cad43112,
0x49a8471e1a0295b0018a475884a22706a0908d4400026096288ce090681ca78f1728f4b051b4a120,
0x1b75fa3e56c003d23256dda482aec01ed08e133d0003d1dc06a27481da3d0008ca9d7691dc0043,
0x85a1932da88797e001ca879c76a2155d00056d2a49a35910926d5c78561ab91ca476c2b8d306fd5f,
0x6aa3e85a1908d44824cb6a1b045a0a711d981271039440015f5f98a48e4171da88555f00174911aa,
0x24a174758f510004812a6dc9f8f95f002e1b88e4b917c725306fdc68555b0015f771204a9ea6dd5b,
0x8268b0e1980015b5916860a17771204a85627db08fa09a2c38644006298f475820014456d6457ddc,
0x711d981271039b4001615a2e460ae3661dc24923905c7855ca6fe234c1c0608004812a1589f6c23e,
0x6254464582b86e2392e45ed99a2db46293a61595a51440017e771204a9e17a9aa85a19828cb6a116,
0x875a86d0004751062a2c7120409a2811d91001204a9888bdaa8658a6a1236080061e278ae2f8c98e,
0x8b091625264b5a8875c064400609b48b22f8a4268a1884753864d8b3c5ca64582001896292d48dc0,
0xb84e46097e645da8be32625dc4b52a725c0875aa859a831123a104360800475204e1dc8a185a7426,
0x62e4227c23825613d1b400043246848f2fd76d0c7627103849811167120a785b08268ba34386d000,
0x8cc1aa7828af51b8c12c042060400008c2246e4c46c0076a278ae2f7a9894b51c725856d123bfe37,
0x17a0c6c05b5a2556ddb501ad2b65d504000586c16ddb5a341c6c02d16e65b49d5b640698655178b5,
0x76e1e43049762710400048e41bfefd729c786a378f2231158b8f6420320470195a15c459c1027e33,
0x1db6bd0cbc45d1deec6bc0027d5f8f9686c05a8268c0e9cc001894b51c7258504043a123c10afd,
0x76cb5b485d0000e6bed2754b5162d9432bd0505dc12ecbb965588ed1225d9b45d002f117477bb05d,
0xb45b6ddb54b20603e8ca465c0ec5d9f4ce43112a0ddb755c4b66610505d000863569a930b717685,
0x2dc004aafd040458b02617633174004b51c725c06156362e3d9099527c2582567586c1a581c6c01a,
0xa1665b4828af45846e309f52c36a4c3b40089e33108268b284a16fe8d8ab17a0c16ed2286bdaf02f,
0xea4d9ae2b64f3a80008c258c0230001c0b45b06a9e3b4ea6ba4f2b50c4d9013b400bf5b76c301,
0x11e04710b708e090702d16c1a3b62c8be9e4b042a12858d9db406d23a9b09965c0a0dbaf64c160ea,
0x6b91b001616d4856492d471c96158b8f6423a9953a8006d1dc4a8ed00241b05ca71e1a88dc059c5d,
0x725c011e0458dc462e3d9099559d1b89cb7109b5a15754045d0009d08e09af41c0b41aa782893e65,
0x11d48ced905ca71e1a88cea175926262c8a4268cd2a57c9f8f9680d1b0826d50e85d0012d4705d,
0x8b22f800681098b90a840949f30213499ca71e1a46cea0012a041cc8b101001926262c8a5cc4a8ea,
0xbf6843a80089e332dc4209a2c032842dc003aa33098a68b12a04010000ea4b51c7250111c9229a04,
0x6492d471c962e3d90a45655ca87a236d5c7869c059cb708e09070ea4a8928be8c1087fa1010000c9,
0x3d0470005d041207704724a048b229099924718b908b7910f129010001ca711102dc003b41058485,
0x6169d11c4276890a12444980b869c70400047520c00a610d26586842140a8698b909c7ab82382644,
0x1059217109da4752029a2877010002278ae327719857d6810800042288c8268b2306252d471c9,
0x58564215924718b908474758a6722ca30258241c040006212889c1a8242311c0064d1d6218f89c42,
0x6f64d6a926911a8875c111c004b55b7021d62e3d909a86fec94982f6aab6934a86f5121080004042,
0x8b0268a04011ee46498b9092d291c0875266a04700189c012d499c0875a817400109925f1c943d46,
0xa7a4a600ad0a2045f40c2267e21400b91924b51c7021d62e426a123498a417400475204e1916145d,
0x818ea03032a341c0b492928850023c9f9e63a800812850a02aa78920002382650a581c069b00b4ce,
0x2162c8bc26094148ce0924250a5abb0681c6c02d33a9e929802b4895f4420009101abb2163309827,
0xa74901080076a278ae2f08dea24696600d312a06adcce0bd12ad8a83b40010ac90483f0bd0cad9bd,
0xa329166d7bbaa57ba5c12b64a3b4004b51c56dc97021d6158b8f6426a1bf65523499aa858ed10a32,
0x2b51b002e7ba5010024f9242b3d0006a9b785a198f9a83b61e3b4006559b900f1000258241c6c02d,
0x614f15eeea3b52a49a25101a86d6157190146e3e0d2d4afddd0ea093d02d04000096090702da44f4,
0x1a86d6b91080051010b86e23918211c5d109926262c8bee65f0268a188769c943dbd70e041191f,
0x1191f614f15eeea6ca4090d01a29b72b44211d42101dc9261b0b99c3d21ab60323b400621da86c47,
0x2e2391a7b92e65eced6ca438a4426dd4211ced001db8ddc911a0443dc3404005f1c943dbd70e04,
0x1e928002ecbb9655887c120814ac48001b26d63d90243a283a824346b2960b6d433dd89726f0851b,
0x4a0003a5289ba026c528001946411e5100073903aa503000485595e4a165c15b36c5a949d2c0007c,
0x1445887a82c7a00202589a96ad27588008625a5a5df588004a197511280012857a0b5fce57c218,
0xb6c4b003493c3ab6dd89bc213224c1eb06121562288447924358470012c4a07a411845dd033947a,
0x8561a806043ca236fcd10800e53dc00f89546d615a1ac159aea2a8fa4692a7ccf0705a0b0b88fa42,
0x11c005090d3c87a0018876a178a447240485a1b26de4311c006b1b0a48480004783519885ca71dc4,
0x649898b22f09a288cd874051f431853c5606f4ed11c7a77229592176323d90996096095a01c6b291,
0x771d9435040001c06ab140c0064d8c8f642659686b0e54fd8789e9008e09068e50018863e2739400,
0x19e618e5591616ca4090e8a671ac4118866a94394004fd2e61e278ae32125caa52710e20940e46,
0x61e278c98e4121b7f1c7855ca88d1b4c1c97016346c00755bf5cd1b001dc83519765c48127103904,
0x62e3d6c9955a17559ce758800591616ca3d46d2d471c962d637012876a324112c001fc88dca4a000,
0x5a6325a40086dfc4a1c78557361e2763ae4b8dc06fd305fc004b51c725c058973001da4116900163,
0x7494f60184798ce8de9662e4208c9300206940e06100063ae4b8dbf4c1c98ddef7a580608005fdda,
0x69aca792c0012c5a61776a278ae32199dc835197667103a5b99c088740d049824b51c724936150c,
0x99c2b0ba4f610007707a76c3f4063c96d8b0322c4b233099690010c1e87a0023d909b208e095a01c,
0x265ec601e781827ada720f52ca54646ca8f5a1ac5a40062e3d6c9686b29317d191e9de1b67e02e1a,
0x49e781930941c908e3e8003409eb65a4004b51c5cdc9615625a628a74268b1848ddef4fca64647a,
0x8f12c8cc438b026608008c9044100085d6961e278ae32639dcb9119b8dd99c40e96e670221d609bf,
0x2984353e7e7b1840018b8f5b25a1aca4c5f835191e9ca2ad2e9c899610007720d1e9ca405db4b98b,
0x61d2d471c96156260a28a74268b1844b18b8ddef4fca610c7a9f9ec5a400612379e9ef02a164fc3e,
0x5916146db28f6404b51c62dc96163758dc04a1827be28a553f09a2c10cbc9f87a7b093001695fd04,
0x6a1bf86d4a410e57707a4058b8f642adca80beb6394008a29d09a2c0fa1610c0aa10e5000e524d69,
0x7021d62e3d909a86feb75282f2a2b64100046d0461dda394e5001fc5d11b0012d4713f725c087585,
0x6b038575ed79e0d941cd0dd7cae5c96fd305fc00b7adf04047b85a756ce44118763a275a4004b51c,
0x6100005413a2182001556c84290d135fd85489bf85619af9c60157c7360da89ed08ea85fc00a2a94,
0x7a582825847b60d465c179d2e9406808a7ead6b8030370e46499ea00b1b2a71596b03900180aa1cd,
0x20d73580521e7818689f80c99e0002c27ad8348fa4308c36a5991001bf85619876be719c001637,
0xa341a6580061595a51910017f0e530489c97021d616376a1db7a513645ed600f67cd2e29899a0439,
0xa41e30758583519489be779bf856487182b8003900163581c9666394c28b76dc6869914a4442023e,
0x759e002e4b996a7360d7b55db9df18e6377257f0018789e2b8be32639965fc391995d6b1e1a7a9f,
0xa2032610517a9ed4426779c33942a00dc39001b255559b95acb9ce75bd95489bf875c08e5e0a7a9f,
0xc9a900039b82e1b897f63a3309a2c8c19e8f64090d8b489bf85619876beae5c6700058e5e99f982,
0x1a27e0b1ab6c9596b29ea701a908646a400902430c9ab0018e89e3361c268c2e07a6e29f99e90243,
0x8661d706be6a6e1b818789e32639960e400735c0536394c1c66a57cb92e2b818789e2b7a58260209,
0x154b91555a9a16d000649a9b8154b86e266e40b91b2555af001876262f6a4000e61b7f2256a215,
0xb89b463a330999e8b2308f6406318b555221099c6fe158661d4c6be719c0016397a582a2184145cc,
0x6fdc6855d3002375f1e976da4735a24a5226fe19876be0f9c0a89828241a40c1ca79ac40c00b82e1,
0xe5cc61e278ae326399674d036323d909b208e095641c069aca78390015540db29019c40c0072530,
0x7b58584d2908c3ea89cc001035557c6d5a47351d9119c7b6ba015826118f0019363d1d40c0069daf,
0x1b91d9ec680327e63c00601cd3e213476aa60815818a6afa88010209c681761d40017c734f8912aa,
0x8fa4f16ddd461d4001b45fee47f17c735cc0018789e2b8be326399674dc08dd307a5db63dcc75066,
0x7c5f000244b5dc17354d67240afc2f7500002d841b9556d6b5284587518400225979ed794000b636,
0x4a92609a2c8c1a88661d702394c1e95727ea2015825847c244705cd53593555b5751d4001ed57580,
0x7a55c9fa887c015826256118400203639d489d87750004b51c7021d6a12669da2412030003963a33,
0x8f6426a1bf4991369eb74102f3cab6448a8410000e58e89e334a92661c268b2306a219875c08e530,
0xae5c08e5e99fa88608279ca0325d556d47f4c5ca146138280044d1971ded84e030012d471c08758b,
0x7c60b0011b8292a499ed6a2158661d71dc084e39055e9a220a001a767a3d9018b489bf85619876be,
0x6fe198759c10abe7013101639729e9a2182146a8828004a9266a215875c7702448e5ed7a55d57171,
0x7b55d6c1e3831d40010463a278cd8709a2c8c2e0b8a0a751846100082a0b69d9e8f64062d8c48955,
0xbcd56bbdbb5962a9cdc5678005695e3c2140005c3a05952e0f0016b5b9813a20b0027e8f1e982800,
0x8280ba341c16db00b512575bd92a4d148ad0484f9ca9e480270a9ea93270916d0025cd82e14bd20f,
0xa7a0b000262ac278b24c06e0c0709203031a3a0b0018e89e3361c268b230b8158b899e48ca4555b7,
0x6912a79bd2b64a87c00916c9b41cd0beb62a061449bd92a4d774ad04a3cb4adc82e3308e090701a,
0x8c235175b2555595bce717400175556de0ba35d46c120575ea1740002c0aa1235000238241c16c2d,
0x448ea6f40c9289294400751ea48236001a76cab75542f292b64c4a982c00b8158b8a1f89e3309a2c,
0x5000a2e992262c3aa350329d9540089e3309a2c8c235a768d071b00b55d8dac90beb62a0ab09e06,
0x6814095c002b9df51222954005ba145b8000beb62a1126f64a934288060413d20954868c014226bb,
0xaee35a584a0da069f40f9296ebd2575596bbcdbb3c2ef8a96572c7ea1c14002f1172ef9566065190,
0x711be8124d13d5d6c079830140005d6165108e09071b00b41a5769e052c9ade368ae302244ca668c,
0x8305d001d3611aa85a196a1bf4c1227018b8f6426559e82d23291556dc1432cc945a843112075245,
0x596fabed575996c3b8cb00209a3423096278b2351f80032cc945a846f9c4810c49352013d5d6c079,
0x4ad27164a38a24f76cad430a3002278cc268b2308d636a76d0b25db1f15049ca36780055af3bbef9,
0x988913228a31db8d50ca59dd82dc1459be34a069341613000aee4a0bc3681ab703e0b002d0b247c,
0x1740048ca4556a16dc5d1f81c6c02d16d5db156ebd0cbbc45c3a2ef5e5766782306a9e28e368ae30,
0x1b4ab60272ad86e464cf14c9981a4f145ae4c451001aa85a196a04c6c9596c04882423096278b235,
0x35272ad8990553f4c6503559e000238241c06a9e28c0089e3309a2c8d69da481c0b69e0aa8403285,
0x50a4f1cc539c05100113465a828ab867800145808599e144001b4d38190c33a0b0006e464cf81827,
0x69db2add555642f39daca3ca389e3309a2c8c20b9f851678bf8100ca76938d61a0745e17c2b0ba9e,
0x911ed576a76b9e339e0c0705b2fe3340c2384cbf000a229ab84fc11819e103e9e920712b5362fc00,
0x4feda275b5ad6450000b03204a5828046b767800575ae39e4f600ad43112388da930e2001c731a04,
0x6ce02944004ad272d8b6000ad4311276c588f24c6799e001ae39e4f930ad431db8f19e8b28c37c32,
0x8b1be67a4f3d2491611283cea5580ba59e41d8742d91452cf316000944b66c67c8e1e47900021197,
0x82e8f2c0e21600040c2328e09794b00705b3886e7b44f36e2891250706455656e6d6b52751d44068,
0xbbd792d8001f0741712b49d3d3f0740016b6ed0a8a9cb715111d0002fc588cc6e574e717e0c6005b,
0x2f11beef4852b7aca5b2d3b758bf0007455af13a2ef5d874000742d96b595bb73e2a1d000bc4e8,
0xb0d127c5d277625b25109224b0bc0fafebe67005a740c810745695e212a32fd6b73dd649253674e2,
0x28cb093cad4311276dd54dadd7790a000260922c8c0e22c24f2b50c448a138800a3e9e82d809f9d5,
0x9227214874002be0169d032041d15a57a142116ba8cbf1d0002c0ad93d790010c448a1284008a233,
0x1482728e722840042826090e28b2307b625b242fafd9c474a15e68f28e9e82e7e1d01181a4c03c61,
0x8a874000bf5596b6ed098aa7972dc845cbf002f1170e82daef5d9521f12b49cfc2fc00090a193179,
0x2b50c449db7563c4d9deb242f0a201812bfa0c0c8b22f02820a58bf5695e2108a4911e2796b6edd6,
0x1c16c745756ebd1ed32ec9bc45c3a0b6bbd761f12b49d3d3f074001ae1d02d93ca18a23308ca3,
0x8b41b001046a2158661db8567ad6e0616a171dc11d209830230563306c2417a4e9310c184529c81b,
0x98ab09e2c818913aa9d10c850900006edeb7c1024ee14101b002ebbdeed556f86c9264a9b506d64,
0xb7adf04010001a76cab7556de0bedf616e1701bf392b6520a8449bd934120923328e1f6b17d09000,
0x7258b8f6426541b09161591b28b41006c006aa16865a809010baef7bb6f8052e159ee01318509000,
0xa2c86482aa37dcd8297c324430019206d8e89d87b7aebb82ed55424b841406c005922d090004b51c,
0x1b76aa3e90e16865b26a1bf48c436a5545a9953f52510c00489955518561e278ac23825b00695d,
0x1991498789e8b08e0906874002e05aae2735a19117f148006a5545a99b3c5cdaea44255f64a44c,
0x214004992a6d5a8856198744c1d15461d8f89e2b8be32319c78102380244099ed82aa8024079c474,
0x61ee05516ab89cd685fc5fc74002278ae2f8c82328e096b01a5768b21aa4729c4806044c4d20320a,
0x29c850003b8b230829ab1fc3385a044c5c4a8805af9bf4c122520f60cc001d1a76bdb20e44244c85,
0x319c82a6934833001ac5756ebd08632c55215ca71201811313480c8288500246a91ed15eb047921,
0x109130cea06655461e278ae2f8c83876c85a2985489296fe19876b90f9c00dea2941cd729c48114d,
0x52725c64c052001638dc85550521480061d8f8c9c776ea20f8074627176085001a76bdb20e640,
0xcc33002e1b818789e3265885001264a9b56a2158661d149a9b8154b859b3c44caea37255c649452,
0xb81544992ab859b3c5b56a2158644caea37255c6494330008574e371d0740023e908526bc8574e37,
0x2d4b482f0d2d7795ed6695da69e328400912ab7b59c84c740019b3c6ba49495130000cc746a5af,
0x16b6ee2a9fdcf72d652fc002b5565adbb8aa73759cf2b9df49220674b6000551713d4ad273f0ad,
0x3f25a549a331c005695e228e265db394e349fdd6720aa54a5a3cce8001244789e388006cc9c9fcd2,
0x93ce85596b2fc8a6ed9d57a028ba7372ddf7ece8002f1bbce8170c74f52b49cfc3a0002b91a450c7,
0xad5da68863a0004f52b49cfc28400285d89bc1e3a1ae5756ebd04f32cf4bc45c166ef31d2716400,
0xb51d82d95a5788a2fc704c92f278460003e25696af81142800320223a24c3a0008ee6f76109001ae,
0x9825082288ce091180e28c1c0691fa31850ec74735c151909078e8058f4428598f643a819a79434,
0x8104631846001c77357c719c380604118b6002e1582e066d898b28c0960907059001bd131546262c,
0x6f4b6911ed575ae78e0c9201c11a37776e7b9ae2b81898b28c098258a0744058547c46001c670e01,
0x6b1853c95d22531a95ca7061d5f1bf70e01528cfa583e11216118004992a6d5a885619876b57010f,
0x3a00013ce381a4d33c3ea58b600059119a76ca401099b44d546262c098258a2338250128c1c47d0c,
0x8a2a04051f431853c9bda29ac574894c4e87b4b69194a7061d6fcb6002b0509ca6697c86dc3805e7,
0x3a15a57a1422870538f400055510a1388766c469808e8001a76ca401099b44d60551898b0260e83b,
0x6ed9d22a7357a022b876284f4000897b486b58c83d1565acbf850f06ed9d8ba02758721d9273c000,
0xe83b826a0669e56ac34b51d83c15d6ba483d2f13a2ef5695e228e26349c94d2f278f0001565acbf,
0x921df3a0003d0e8156ca510a1389ed6c4695762e809727c9cb7ece80015a5788a388d23d0009028a,
0x4c2f0d434b5de57b59a575e178e9a45c003a15632d6b2fc8a6ed9d57a2e80af4759cf72dae45e20,
0x2858d2726a27947444f3130008ba7672c9c80944508005596b2fc8a6ed9d8ba029d9cb2fc00aeabf,
0x5f1898b1c670e01810268a233130203440e4050947d853c1170ea093a28f08686088bf3d306509b1,
0x8e1d172dc851d4b2d0b4003065095e5c9ba2780066c3a551890f9011d12961474001cd705c75a946,
0x66aba7da6785461ed7c7189e5596b6ee2a2d15e210a12fa7f40af9596fabed575996c3b822001f2,
0x8b18901554ae99b0880009a288cc74902baafc4b2541301613ad28c0d8189d686425010891f93185,
0x725c058c2200022b8560b80f16262c47c268a101088007010f6f44c912a27b407575ae78e0c92022,
0x2d00066da9550740019b0e96084dc0735c1518520012d471c97018b58c4c0001b554526d6b50892d,
0x65c848aa960fad1762737a2387edcb3a0006e0819e6387a0e800206055e59a03477ad52fc00b86e2,
0xe2863d000896d50d0f00020979434b54e8579727c9ba8e22a745cb720769d94b428e8000e8285b3,
0x38314269a3d142558e82fc004086945d5a349244ed1e3e542000553a53b45c00579723a50200015,
0x40503476a647c9d159c171dcd616b52fe3e0941c824bf000f07b5e3830bfa7c1c908d1601c670e04,
0x2fc00b90a28ccb4276e0475898b068a315d168e800155566e46b8b4922e06262ca30268a23316818,
0x4911e3e4e80011d1a0528f82584dc17354614800554468fa4208822002402fdb5ad4e811a3e90822,
0x3c142491b68a9c8595c2739533c0006cc848aa9601e7f709cb59542000e86cd978a9d673e533c000,
0x721ee7e94b001563c142285b365cae8a91481dc87096551c001d9b15962a73dc273953508005788a,
0x478a052c006cd9721234a58079fdc272e537e8887ba50815e859000170e9285706cd972ba3446914,
0xbda96bd40abca7dbbdc3810c7044005695e228ec5913b5ac0084dc171dcd795474086952d5a590a1,
0x428c731c008fa43094a38254b37cdb7b466aae505d225321c1734d1429475acad170e9ae0a15c011,
0x84ded31c0071dcd7942d0c8c790855a468fa7c5a945e3b587c1f00028d4b170df36dedb5a4c0a204,
0x490a1511b622081941fa7a1ee8147c000e95c2f6bd6f2bbc7c285441d9b17ea0277dee8147c00244,
0x510df6e0811a6021f0005695e1a4df1969601d092712f4c8bb51c004911e2ecdf0007c5695e1a564,
0x54cdf001b82062a595cf709ce54c81000a15095e3c08aa80df228001f23da2aa005d473a4555c0a1,
0x6d9b36e514a80f30dd5242811001653b8ee000c8930370dc00be6fabed575996c3b8ee001cf709ce,
0x430f161560701bd2fc3b1489dad5b5565ae15a480443a824c7705c7735e50b47c5588a204ee37e2a,
0x444c4b51c8f642725c0656e158d67b801b161850440064822b90b4b81898b22f09a288cd0140d1f,
0x80d18a23302275625a90fedf4251f565856b29128e421689b4c452001b26de43088006a2158661d,
0x16400b7adf16000701bf4c115649bd9341681852556de11edf14800b90b414a2c626deb805200026,
0x1311c8f6427258565563175671640061c8589d8e1f000648596bd898fa2c58d6009a283c48040529,
0x3c50147c8a0007c4b44c4723d909c96159558c5159c8a000226aa16865a814ae1162edb80591f12d,
0xea1b836a87b4bf001596b0a3a3e918fa421905aaa2a60e8bf002e1162e0229926bd898b16009a28,
0x6b0a3a3e91908641698c84d31704bf0023da298c6b21b575ed3c0005294c0f9c12fdb28f64090d8c,
0x15511a3e2d846000bf8664d149bf05808819b28f54c0809b42452000bf6febe2541353cf06c959,
0xa3e91a2a3e908641698c84dc171dcd37d2e97a2a274816ceb549db6204006c8422d80044c523c852,
0x46e0d84ded2fc00649af43dbd11ae42d2e06262c09a288cd0147d85149a885619af8132d9596b0a3,
0x9f80c811c484e0d1b8f000200a040e7627137c002d9c755559b91ac2d2e061e278aca3909e963182,
0xaf8bf44d0a5543320400b90b4b818789e2b8be327a5db608f08f6426c8a3565ac428006309737c26,
0x14c112696ade71760bf024418291909a31204008067807cbf002ed2052d8e530051d30e5bf85619,
0x9c40749c0069c59229c0206de16169390474b6394c1d33958789e2b8bdbf8658a6198e7a6be53582,
0x85701d38e527b82e2731b446d7f49c0061d8f8ae2f8c9c731a047a644801ed09a889f815026a8,
0x552e13c5bf495393f527001264a9a88561904527649a9b82e1b8ae4554330440049c14b847cb8127,
0x96096c01c5768c2254700142b86e01f12d1311c8f64272585655631756717400701bf4c142002e0,
0xaeddb01a4d6f494461164d4ff2500064927625270022c51d55564a48f9b016a09a303a51c006de3e,
0x230509525539800140e6540500022a9cdcf739c560d180018782a278c998030a6800ff000260ea28,
0x6f4ea76201818d39364a380e3a3ea705dcd399563b9186e1b914172444004087019d2f4459441970,
0x79a01818c46f5d8380219364aa9c17735186e1b91417214000750a68a2338797e801db0302e4327e,
0x3b8501400089e338d42781a9d76d0c6f4ea9343201abb46000660568d69ea669d0643276e7ea110c,
0xad9b016a09830948c0383fd11480d84619815a35a7a99a74190c9db9f90c6f4ea81a4d928e039956,
0x1559c4ae111806000232a76353980008cd889d208d44fa764d76dbd430e0000a464e3e909b70d159,
0x13d20180268cca39566065190511a350043002308d8e021a503a80c326fe800925f02ab25cda7a99,
0x4b44f001bf74d3048a3761450554436de3e1f9b00b41c5756ebd0cbbc45cbbce676d0c6f64d92812,
0x51d271744306c1429242b858bb811c1f0430004f6fc4348ae05519590ee26dee45544300163215c9,
0x3980c76e3c1740058dc94b58789e32658500018763a2710c0010d260461d6a011001aa85a196a123,
0x10328c23824c72c05b1745d00159576f45b87c001563b860001ae39d7993d784313671e1a1c604,
0xa3e9fa4e0b784739fa44031c7a16bd2ac2faf05d0010c4d8ab9cabc14c2f93ebd2c1c7a7e447847e,
0x681c16cc75e68c431360eddb712048f2831e47fa691d1f45d0005d8cc26298a217e0c4745b1f979,
0x65575ba85d0012d471c962e3d9099559ce75d5786d6eaba2e5b8ee06145d8b026096288ce0940ca3,
0x93a7214c7e0006e17e0c5c69f1b4b34a47d001264a9ae1744363a33b80a6b8ee5b9ce7ba13a62e3d,
0x23e9098c25e0d9c9c772a1a184ab6ac320d24f4a5b277ad516a9ca78642ce095c4d72140016ca8,
0x29ea7c1d218007260a5e1621f5192147e4a4ab1b45e832725c41c14c9918a06a724b350d54b885,
0x4887d2c9192145e9098c25e1b9c9de1864f178001f9292ac6d17a0c9c9710709918a06a71313505e,
0x9c8620016f560e718400175ac1792d471c95885e0004363a33b80268c2e3b96e739c867823972562,
0xb616869e14098071c6f18c7b46acd1b005aa07d001131894a520a826672188003c8f6431312ac99,
0xbc3681ab718c0f4690e988a5695a05447d001191f4a82ad4f1f4009cab614c990da0693a4f4fccf,
0x1f59f3da237852e440a62647a9c8ab184001f4a61b85f4fd02602937846f4a073032852ac3f9cab6,
0x63a33098868c1e07a55c188007021d6fd2262e3d9092c8cdb26542621a2c184436168f82e7e189ae,
0x16c1c5c5125e69c34cce818850012d8e53010d8e8cc262986e8c11d7a4f85c47e001ac1852d8e443,
0x2959483a24861cb2c000525513e4b00015839c5b5c51282d79a705b0004363a33560261b85f830e7,
0x4690e170a57ad5ab38ba3a13b2ac002ca1aaf42d39a4f0309224800318c2a14b20006d3ad437acb0
]

private def ch_4_1 : List Nat := [
0x8586c0f8a1469503ccab001d275e632c8002c27e600922ae72ad82faf5c7aceac0da0602e1618c05,
0x430236f4c72c8c2002278cc262986e2885f8b2308311d4081c1bc5b614ab67d08431bd2caac31e35,
0x9a30308a46c1078260c4764e448d8075bd408b21bc6cace414ad1a78484a795a2b8c20012a420ab,
0x98e6803e9602c3e8b06933d05281904de227a00f0011e4bd403dccf0021a979c732c006f4b22c800,
0x39d67561c0875856fcc28cc23825b04a8c775e237b5022c90c449f62a23cad82fadccb0b64f77910,
0xbaef7bb6f803db23d95939dac59ca38cc1470086bba23181e11892e2900f00011bb877182f21f1ae,
0x40ab69c86f1b03681863468a90019f03ede160103d8a824d2c5ce27292234b9da03c00b84e42a000,
0x8c27e2a47d6105159c7d0017358aee1f4601f400291b0122094fc0b858d8785aa01573bbacd180a9,
0x19d851bc2d398cf4850e2c24f650ae9f980958920fc5b001b25bd59615ae6b0a3a3e3382c2621a2c,
0x431433a9ee9421c3704a0000b03204a5828adebd129c760028000262986e2885f8b23016d3f408cb,
0x4f6358f29676c844315a6f4ae46a6c7b9de89828002301990232c670b4cf93ca5650288f27e76ceb,
0x4413372980339e6a5a3c02c280009d128280a00085d2824800408cb1a42d33e4f41467281908ac28,
0x415372b9e8961fd861cb0a00044133729bd6025f3acce79949a5a3c0f832b49522ece95684a00028,
0x40ca308e0931c1c0685b8a0927b5e3408cb0b61f93d58779859a0288b28c1a43b33e9a281902844a,
0x6144a5688465db3ace0e71e1a3980c8120871454000ae1528f9c8d081827128004a85d7021d6fcab,
0x46ee1dc60bc87c6b828291b08264e08c251ae338b1021bc6c4692b1506d3ac6a540280027e5c580,
0xa00003c28b7858041856c85424d04b840f000a44fc9f89c90121686a1aa86454002ebbdeedbe07d,
0x615aca3c8682ca99f854002de16010615b20a0a45213f27e27240485a2e16aa196fc2800093412e1,
0xbb6f8151266c96f565856b05b6105159c28002ee588601845b000a448d3f6c89f8cd6f564268b230,
0xa469d39a160f8510001b62e3d654511440048d313d85b001266c9596b0e716d676105100028baef7,
0x571854044839a160f8510005158e377021d7d9ec6fe0d449cdbb877182f1bc87c6b05a7c55c61501,
0xb78582a1ef24e3706d8b908a414400baef7bb6f81454708955564a49098b1321d58e376fdec7c512,
0x3a83a1a69933d240c21a4142b5de4c230dc4ac61001d417e2885e001e45d000f668916878f243051,
0x715c45e86b00228801db0b80c0390ca11bd2c9d81864a9bc1718400198688c06a00102a9c6508606,
0x1d72c916a00991f40015a9e1a902184261be3019ccf4850e65106194985dea7231d72ca0e45a78,
0x2331f6477c55c2350c79a060f027ad87d00185175201ae3309a30361021bc7da9c654ad213646b,
0x8dc6b551959003a8c038a807d2a6367c50219ccf41977bd89fbd4510021e91dd72a4005716d3bc9f,
0x27ef51ac0016c5104126baef7bb547be011bb877182f1bc9932923e9087c6dd8b1305a6c20983163,
0x9c8d001031f6367c46b5708d430b279a06accd31ac0085e2391dca1f4008d9f14086733d065def6,
0xea306dc38a806b8cc5f4808d91dd7b1cbd0f206449e67755c1ac007c5e157297234174327279a06,
0x63465a3c17156720649c960ab0023da298d154179c819272582a4004ad213648d001546563d90243,
0x8ce7a0985f8c120362fd4086f234a92ae421b11a1295a65c8483a66a9dd65e9c572e01891e82a400,
0x30d89f8ea81aa734cc2000268c0d840aa71bc8d194bb0010c449018a232a74268b2350fa162c000,
0x2ee000b8c20e8611a2ab905de9841201a4caec3c1840040aa71a4653a13b51c5aa7861184008b230,
0x8a200afccc0f2069657a7a1c500c03001b08260c9386b614a940c238fa42175b7480562c1bd2caad,
0x7b9f4231501ac00616a7195442848c568e96c5779b1b500e302346f7ba2880224860cd00c000983a,
0x2c9f331e6308e3e908035515c6548b901e68183a8c03c34c3819eb6acea033c70418bc6522499170,
0x7d8bdb1cbd000922c9f6430bc00244acdf17d95c431e634e062ec0040c9278df17b5f683102431bd,
0xf604818be63612949c57a2182ec00285212f9eb2f800569773a4c2000be6e2248e9942f80043112,
0xd0bb0011c1ad958ce3d90c2617ca61ba302ed0275cbc1bda12f5bd30af6bd49f7c5dd5e6c7a6035,
0x2f4002ed9239d1c5619562e3d2ec0058e37551c0875bf2ecf147d257d9003f892b35a125616b1ac7,
0x272ad89a0bccf526bd3e4c371d7a268008921872cd4000a1294e84ecce001924718b8f6426540f,
0x908ce2684aaccd0818270dab6128004685c569976ce05268003cc9a09c1e92a4c1281256a5665c4a,
0x912b378465a7ca1484ce8f9eb3555a2fab609c199301235a56491942f80045db1651f8350d50023d,
0x2f0d92ad8d1964f9268f064121567292e5218c6b000a1485eb354d4849f86c4d9001946953b35400,
0x6f5e37b5f3830258fa4240a6300c030011c6146b8ccb09e82617ca62886e8c20c6f51d4086f128be,
0x9a28aad0376cb24306b001264a9ae2ecbd58e377021d6fc6b6262c09a288cddb40d1f430bc248c7,
0x1ac006b8bd939638ddbf1ad1c184610006b47dec7895c625018b2280986b000f1551896162c51ca9,
0x1c900db08260c185c058d922f51c144030021d1852351c6b648fd62563551bf3c5251840047051,
0x8b228098610012648db03f60c291478f9896dee0550c2bdae33c6f547d25579bf8549f719e28dc51,
0x1e63385d032f0008260c938b28ddc38102e1e15c13a4d0544d93125368bb001dd7b15c2c80062501,
0x685e130af6a6af521e56485973900040c56a68da31dd2742593800008e3e22c80858f43680017de3,
0x8cc262886e09e3040a751bdec13acf9344d254e4912b331de1195a1a69213088721c00749d0966c8,
0x409711bdec138e0b3cd5634d5001bf71a1539000484d53540098a5642ce9604e0000fe3ed1d494e0,
0x869e571cef0012119d058c13b1a4ee000a21b9025c46f7b04e382cf6518d3a13b3800040e332886e,
0x5689f1a800354e08cc562769fa68da31cef0b4801d63e93d5c338b237a30b3c66155025689f35400,
0x80604328822f28e03a7421d384f0e43559329a331589d1aa9fa69025c4da7b0c732ecf200758f8ad,
0x1c004992a6b8bb1aa377b0b25724f7882d85a49058969d40702228a74a61b8045c6cc7d807001c3,
0x86087000e84ec6a0012648d471440047c61b8154b8d9b901bd01db0830bb6b8514e4e42d637571ec,
0x8264e476ab0963e909b70e8c2bdaf55788c1a46a63666842547581504e06322c419dde4be6c72de8,
0x568ca0019065d2f568aa1c0ae93114370bb000258fa420ea4045cd2568b500204801c32b4006c147,
0x8f6420728c0ee9a32a349fcaa1c1cb93037ad412354ae46a5a2ec370015a65e18959ee354006cdad,
0x68e891c8001a46a2d4ef0b64f0dd171949c56a964be7f34a43111056e152538f33313785dde11000,
0x804d1081091c844749d0964440015e408667b61731a1a1c8a1510766c6021c800155adaf47280990,
0x948cc0023d908ca65e349fdcb3561805a067b9e8268aa000e945dad90a7f170b14de4f2b876001c3,
0x7790585d4e7287600076568aa1958d331092d49c3be964bc0a19d053227d539e638e680280026017,
0x94015028001a46a028763a5176b6349fdcb2c57a93dc414c374240a0015a2a98d331090649c93d2f,
0x265de7ba1724a267120401d9468cbb03981424370011daac562769f11237029021c9ed36de681a21,
0xa7ca3908561968f1c9543c51f4e0fe1d8001858547c72000558f64208c5c31cef0b64f2b937468f5,
0x9f5c374659549d02ec00b8154b8cf147c07874fe249bf4e1ed275717b23bb3c192718d156582d400,
0x331090649c34a4393e584be7f4caa00e8676e1bc3be963203005a4d9583e371ee94226861fd345de,
0x6f4aa3a4370dc00568bb8f6422aa1d3288408e7f8d2a73bcba72c2dad8d51c012930aa00065636a7,
0x90a7f8d02372cf72c4c760e4f729de98caa0012d43d92b90762d5892b4728b28c038691a19b0ed60,
0x6f5d82a95a2c58d3326f0649c960aa0023d908ca65e7f8d0d42e9eead89a1c2067a0b1000e9155ad,
0xa5a358b0b11a4ba0018d3326f0649c960b5000762a9545c4f17b11f1d800624618022c47d0c03869,
0x801854300e6f5d82ea712e8003a45590823170c73bc2d93dde2b93717000568b58f64221023a9cef,
0x8ddc0249ed1d91c2e8a390865a3e9c6155465640a603b0dc001715a2e9545c49f7b179430ba001db,
0x1323d909c97019503d6303c0064989b92e0552e33c5c001d0f1d80064c5a29a288cc37724032f563,
0x6fdbd47d25258959340f001c900cbd9ea370a873b5d807b10c79a0609eb60bc3da60bb000764b51c,
0x30af665ef5816127a0d42ec00a7c56786330986e8b00f874bb4b50f64989b9282b81542b2e33c6cd,
0xb8cf166e406fd1f328bb724038dd717b0bb0010fa09bd09cac818e02eda124a637d9d2b3cbe2ec00,
0x76044001c900d638dcd16262c09a282a8aa001545c4f17b11f344008cc262886e1be2c8c189b8154,
0x47d972c63bb3c1927258110007d8d12c400624611ca2caad1f098698a0f12b560039bd2c4442d637,
0x438f32a8005517127dec5e50c2740064ae42ed031589d249ed1715a2a90f112e0552e33c59b901bf,
0x249ed1715a275852c0b50986f8c06733caa43ab2651013528e7a20609c3dad83d002282e8b500143,
0x831020dd1d03c3d128008ce7a0985f298a21ba0c4740f4086f1298d154cc2ae7293c191280040c56,
0x8fa426dd8d30af6bd55e230658428f351ee469e88183cad81927258170004992a6b84a40c9278ded,
0x8c2f50e15ea809f2308e78a10430aa351eb23800614b06f44a6c2098305c2902348dae2a64e12800,
0x4740f408555689d0f40040c927b5020dd1d03c3d0f40078c5f8cc9240c9c001b06de09830c2bd83a,
0x2986e4740f2ed02128004b51c7240358e376fc4a551958f64090d8d239264a9ae2720c0f6332986e,
0x552f53c55e47c9f78a37724788110f70c4a001264a89c831ae12903249ed408374740f1104400233,
0xb8cf16fd1f49455571ec1384d8de4d725bd43c3d001e28ddc91e20443dc3154008f85c6dc7230af6,
0x551bd614ad21c0e4a8bc8300a0dc6840837001c970163110008743d111b08260c128258b189b8154,
0x19ca08fa423201692417424709fdb86c55a01c000f4444b50f1da2c8bc07144268a2333c5ae40d60,
0x1112d43c768b22f01c5109a288ccf16b903581546f5852b4870392a2f0a18300a16868a45021a51e,
0x8b0261a6282b51e19ca08f8c802a16868c69783a0f013aec13000340b6b69287096264891df02800,
0xf48086a9f318569651d4e0f504c00280a54784a0023e908808681931a4a965de0f400581546f589,
0xb8019366e393c926f5de98c0f00103510927b50204cf147c61b80b1b8e378edbd6fdc38112512a3e,
0x7280a0011d1a819000261ba2c3458904c004b50f04e33a08262986e2b22c8c11d409893380f9086f,
0x4c0004e3340d4412a3e249ed408d1624618b10c1a5bd0645aa303a31cef0b40a81a4f799de60263,
0xa300ca103d5688c31ccb0c02aa6430000e915e990c21a318c35e83d0003b0e8c73bc32a10300aa9a,
0x4c000c11d3b86f7ba2880218890cd0c000168a68a2000c23019d217ba18890cd0c0001a51e49013,
0x365eb3be183140a001035104a8f8927b5020c1545c595901ec04e304306779a064848f7bab689070,
0x3c004992a2720c6b8a103dc900d638dc0a470138ce7a098a61ba3047419408ce9099429cbe4848d,
0x4069d39a160f8190016804ede160100884724c13002ebbb47cbc2f204c002f05f8a2009edec7895c,
0x1862c430261a22870e004c6370389b7626f064004b51c13c4c875c91ad856fd4a520688b2307a87a,
0x6400065924111cb845862e3d565b206400b90b4162e05655d6c8b68f51325d8c86ded79e0106589,
0xbb43000019042ebbdeedbe0110640069c19089aa86559b78586a0a82d2e111ee46fd1c5218b908a4,
0xe4426311386ded79e01835c404c00b785810cb4b903d0016804eee0c2de1601011c2224c13002eb,
0x6aa195edbf6652264442002eb0c2f7566f80cc220f80004c190f6eb0c2f75655dbe011089b28f5a7,
0x71c448fd4d770494667176405001134c548124c16fe1987671adebe111d810405608bfa580500022,
0x42eb0c2f7be0110440069c3eb78582a1876a62b8be32b855b74e377a4423958a618056a0b68561d,
0x5655dbe0226c8b68f6401184f4b51c1321d74c6b6fe375f148670891fe3086e7e7a9ed7b07a0f800,
0x2c1486f441395aa85a4d114c9a768476c403107a0140062a2c8be2909a28621db1e841002eb0c2f7,
0xbc4055a0770c2de1601011c2224c3e0001169c050fade160a811ee14b51c56dd31121d616376a1bf,
0x327e114004b51c61692100454b93f3d8400009089e90158450006b520410005a246911000004c1b,
0x6ba7ea700c810640267113049301311000085d807bc4c001e317e178c44a001de25e1737c7181026,
0x11c936c2098304061c4389e2b8be321412c28e3e0e1d36328b8dc567a5db1290d25c4537e4e0981d,
0x1140061c5089e2b8c9d34b0a319e3e0e2376328b76c5d1590d25cdf0981d1be9c4846511400b7858,
0x8f41d002e4116e0552e36649f74e37789e021a978a2339ed9528e3e039224a5bf8661d22c1511275,
0x512a34acd47b8450015427c4a000554327b6f5dd0ba4a124001158e114000981d1be30a708d21065,
0x405891ca2c4328aa3f0621144a8d2b951ee35044054c812400115734b51c7258b58a371244a6145c,
0x22c95b11d47c571190eca6c6719945435ee79e0635015144005118d1300012554128f11551f12400,
0x1d240b815412995b8c4c8425414637724e44951522c9570e0403a750543caec51001e078a9e4a45a,
0x8ee9e26c564b9103d5de531fc85dc715c00089b08260c30af6bd55e076288cd2c28e3e23045125a9,
0x7c5195c5e7818150f2bb15c00724e4495152021a70e0415c2b8329f2cc570002b0ba4f0ac00774af,
0x219e08dce4494b38260c074570012c28e3e6304c15e377829fa79e2169292e2092308b95095b11e3,
0x85dc71a8007b08b4a4660002621a30781e95705c001a91d240b8154655b2b8cc2bdaf55784a15e33,
0x9ec7600215869bf48995902a06ac3b8c20a1c4007b1e2570700002b1a9e31e6170ac004660d77a1b,
0x552e3665d38dc5c8cd2c630711da9f7815c7a6301e5b230af6bd55e1287600240a803b1e4001c02b,
0x40a1319c6f72921978650b29c0b000800df0309782910464208189b38e680f2b6508158643c002e0,
0x9c42c6fd226168aa3db2190c2408671bc844842c0021987444022880542c4665b3c02c000a61b92e,
0x249e3018000985f829198340c811c40265b99e71018080d032aec060020ca7c560f0268280c81009,
0x7864a2182e9ec09000571d987142278ae2f8c9d34b0a38fa37631db7a42c01a0037c2b8549750919,
0x7843b0b1ec431e6818d323e9cad85a26d2e02400571f14fd7116864a702c0007078d0c4647a6f5de,
0x1e9ed796132dc3b0012c28c4c8f8d47ba564ac12231b8942057a02c001546563d9018c24809a7e98,
0x8ce7a0986f8b2300aa1a4848d7acd465124720d6940ea032040ed93688414fcf91cd7a0ec00249e1,
0x80009001936898c908414fd2c8ce7a2186f076090aa1a1cd2b295243a1c85e83c0020ca7e934042c,
0x58a376fc096168aa3cb06c9bd30af6bd55e212a30ec3c249e34660d77a4a0ba04712670b60907628,
0xac000b82b868340ec44320160864d426bc0541f2225007c0024a4a78dde4643b001734b51c875c9,
0x8f9603080e630646f6f640af521069c1aa33892407e9f1592e26c2b8742c07c00110c84241606249,
0x8cd414b86726e7dad82a8688330d320ac00624611ca2ca451f4328aa3c268a233168f16c8ad4b0a3,
0x2b2630b0008ddec7c4d17b4ec4660d79e01819c45e82b4b23309827a72b60d82b00064a70261a468,
0x249bf785252e02b72475869156f5c381082a380e9d02c26e634b9463d42b002424b23307a4a1a9de,
0x1d61686a8e03a7426c2c8cc564b910518f50b00009827a72751904e136499786a318a64c42c0021d,
0x9d68602228a4c261bc04af9bf049252e29c210644848d9a46784e7a32c2a01000391c381125208b8,
0x8cc1ca08261bc278c206a701e211214ac8d2952435a4c6b91386e6979c040002c8ddec2ca4925816,
0x6f41e09e4c6b9130227a70e049c08214e8e9240e13a75058000a829868080002b1110f6f4049092c,
0x4b233070261be30a70844852b2952435816724448767a6fc2a02216494952e6bb930360100043e82,
0xbb860bc8046485e74c6201000b900907ee0552e33c59b9011f6c8c2bdaf55784a1560ca7c0463242,
0x8b22f47e8a09a283c5b258155160ed020000101b584246cade16093a287201000102eb0c2f7be077,
0x5516a556f8118b4b85a12da1b5fc09000084b51c141d31121d615a8a286b6c9955ec080018918472,
0x20ca4e490b6160fc121e9ed29a339a60028e421340e6026f1ec219ac160001b022debac30bdee0,
0x616376fda8a3cb07604144c6b6f45a64c9952a9ea461b785de928160b9e38107a835012dce699c16,
0x25c9b4266f725d88dc0e00044149a86babe9204b06109086862795618081060004b51c141d31121d,
0x2d058baef7b82f805989184728b29147d0ca3c268a233168f12b4a390960038646f418875a844d31,
0x3014816c0e0001410ee1b80090000469c09039924112d4708a875c962e3d909a86546b0a004002e4,
0x89e2b8be327a4a3909db6311b03a158661daf8446090a80c14001a86fd134893025cdf09a7e03204,
0xc2f7be077bb860bc8066485e74c6201800b90060180069c3dbac306bc39026e413cb474ee08dd87,
0xb9a3761ae7a41e007800bac30bdd55be033078006bda9b781800161092de1609311c1600014102eb,
0x15ac07804022de08955014000601e08955b78582a187140420780007ade161692a187140b474ce5,
0x21898b1470963e909310d09bad8080012d4704f7246b615bf8dc482c148035d851e718d4080001b,
0x2c00065ac011b06aa0985a196a0086492d471c91ad8b8f6420a19502000b90b4162ebbdee0be059,
0x6ca3d2061d03805000226a85985a19565a86fdac6c2094893028e3e909850d048ad80b26e0a4c494,
0x45a7014080603dbac30bdc09be2e413cb474ee08dd8789e2b8be327a5db02c140e5ac04d5955860,
0x1013026de1600811c04001ac01004002eb0c2f7be2ee180090005824c0800001009f77e5febf1ff,
0x6545402800010104992abac3002477bb83ebc6f2029921787e74cbd01000b903701e1d0280a00016,
0x8c0b90803000268c0d84086f2340d0015f130238f8c2bdaf55788c8412b351ee02c0062cbd8f642,
0x9350f6f403001891862c43026096288ce422b40b2f00a0012d471c900c0ab90371123703d2003633,
0xbdc09be077bb83ebc5b08260cbc80364ae40dc078740ab8154b8cf16fd1f494551c15c8dc4e135c9,
0x585686c1ac8260c102eb0c0091deee30af2bdaf55781d8a2334b0238f88c115921240300010bac30,
0x6b20983040bac3002477bb8c2bcaf6bd55e0763363ae41440400001009f77e5febf1ff0140400c22,
0x35e3001800004027ddf97fafc7fc0500c040580604c09b785802047010006b00601800089615a1b0,
0x6f5c3805e68ec078cca609cac475e1b349585a4d0b41293007000a340e3e248c7201ed32c07000dd,
0xbd4080021d2720c6fe9f494b35700601e377a45c8c23312ca340e3eaec9231c347b4cb01c0072515,
0x28d038f8c7200ef028008dc0f17233a7ca340c568f9e031d1d570ef7a6300d068afd026d4c2bd89f,
0x2f29f02a332986e475027846f9100b2002a8fa703389a18c08002168689571ec4b5db50bebf02c00,
0x3c5c8ce9f28e3e7806657007000e449515019c38115c2f20c2ce9f028008240839125455c380604,
0x2f20c2e0b3a640a0023703e0c0215c019ec4a40a001e0a645a2e11d4953c3e008000071100802a37,
0x70ce26a9918cd078670acc0b0a80e0010331cef2023e0681ca640d0000a724e449515019c38115c,
0x724e44951570e01810bc03633098a61b91d4086f03a3e2021a02de1a68350c6bf02c009100b02c00,
0x7b23009a3340cc73bc2d93c0d0701aa64070023e9083405ebfa05b5798c2942f636ef54089f03400,
0x21e97b1e68c0260828102000571f002000649a91d240b92e055195b8d9901c0a8240b8dc08571e9,
0x8200a002e0552e3665d38dc710210364e33474261ba30691e95c408000c73bdc70b61793ded77a68,
0x27b37c0c14e0a082509a0db02c00098a61ba0a475026ac0c810561bc673b90e328ae56ab265dc5,
0x260e14d114438fc028008240861c5089e2b8be3274d038dc0f31ddb3bc2d93c0b2980a4769f15808,
0x199e98c1951e40b0018789e2b8be3208e3e9083876e8b1591d3fca61a0df408990820619c694792f,
0x475e95700d5c644691c785c0a0010308e3e02d5c0364485dc7038007b5f15c40d000440568803000,
0x7021d6fd2262e3d9099521407002e40200a74c50b8ee0020008dd63029546647103a33098a61ba30,
0x15c5c4e702000004027ddf97fafc7fc0500c04042eb0c0091deee0faf1bc9264a9ae01c081f85e,
0x1010bac30024770faf101db08260c638438cc2617e30480d84086f0206d35ceb4a55062e421b008,
0x28006ba4e02a301e5954893e3e00a001e93615c5c5dd3e8f84480a00001009f77e5febf1ff01403,
0x552e3665d38dc7003d2002923169932923e02db7571e0a643a8c20a3603285971030fa7d5291f595,
0x7ddf97fafc7fc0500c0404030024770faf101db08260c022e402987142278add340d981740a002e0,
0xc0404030024770faf101db083008b900a6a6e0b8cbc8100b724e470d1502c008dc0f02c0000402,
0xb900a6a474902e055195b8c0b481c939115495c3810063e95c4f87801800004027ddf97fafc7fc05,
0x6540b480068dc704a53e3e80100001009f77e5febf1ff01403010100c0091dc3ebc4076c20983008,
0x4027ddf97fafc7fc0500c04040090f8076c20c0200a6a47490154
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 896 62 0x2000000000001b40000000000bff80000000001fff001001001040000000000000001000000222021900000010003600002402002000000020023210200023010280049021900000000000000000000000000000000000000000044000000000840000400400400044440000000000000000c00400400004480400413101b9001048f001f8000000800000000000000000000000054000000044004040004500000000044014057400004001004800100100008000000000000000000008000200980080800000001080000019980008018000008019991188700210034000000000022022ca2a00000000220a2800000000000202000800c6ab5a0000000401033312db300000000a64e5900000000000010124708023018044808100410c0243777f3732300496432fdddc4c00200208219b99999880124304305cfdfdcccc440020410c10412cb4012492a97f7fff080880000648218619e5824920820004824bbffbbbfbbbb800000000000000000000000000800000000000000000000000000000002002000412002080000022000000000400000000010410490490c11daa002ab0800cd4c5dd8cdd884d99888814800110000407545454dd99d999980044000080408808000055591b01054819009f4109091dd819985f49591c9c4c00409cc808080c400003fcfd379bfdf7f9fd2f113
      ((Nat.shiftLeft 1 122, 0) :: (0, Nat.shiftLeft 1 123) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x5d800004025c97500d735f5805b1515ed74000010097500d765dd515cc00004025c8035cd745b003,
0x7a97c001b87406c1b000004025d4035cd745fd675ed8254577000010097200d735d17c5317b6056c,
0x1d04422d7c5f0008762687e278822888a2988e2a4151241913460c15f400661e5098197660301c31,
0x5f1475254a75160719ac5357a595675ec6b760fe738ae5f00047920581c66c54d5e9675ed511b0ec,
0x7680d600002a0445b59d6155d3dcd55454d5e97b59d7f0017863d92549425418a6399304c126102b,
0x1cced3d14c5e9fe114975a0137650d4a41451d656b0450017c5fd5d61cf55496c3dd7b5457c0019d,
0x53c2e73a0308045000a8111983b4246692e6040036cea3d5414b1a168d6c579987a5e24d97b09832,
0x4b5813a8f5115414b1a35b15e661f17a5365ec240999a670320c0ed3d151548a225c846a60677c21,
0x4151241913460c1304004c97c378ea4c1976792d1910b608005052f6857c001115f61056d805717c,
0x508240989366a030c5a67a82d02a06418008762642e1f89e208a2228a4c1892254311a2f8be0022a,
0x505a1698827648a35d4224e030c43870106000827a5f10c80c62dfe01c820018c63ca31d04463998,
0xac3f545d4789651a8e00fc003d56c579985ec26545d93dc82208004195d5b55f5fd98098983b4de,
0x8415b6015c418db3a987505a168da6228825758c63d92549505358e5e9930bd6704c12612065edb8,
0x1158f4e4970016c579985ec97544ec20800635908114a3b03b21d9a3f8246615e1140045445608be,
0x59d7a0a54c755130017863d396298d640a304d4b0494a611960add4581b16b029418003a8f54e15d,
0x3f1685494b44c97001065756d57d7f661850991352d4a3dd06001907f939524397942c6b5604a5d2,
0x660457c57b0919a4e549544fb3b08441800418db3a98725d385b15e660455ec264e5495454c5e98f,
0x610296298e5246b3ed7f001980919a4b8de3d1384b03b7c60421139524fb460003a8f54e12c5b15e,
0x52d4a049843b19d499a91819a068867e59d002164c92f694607e41a674005ed29581ac0b1ad6c412,
0x524aa3ec3c129eb5fc002d57f59d7a5319d641493ec3c129eb2a8ec76a164997f0009416da576800,
0x6bce05fd3962990528ec3dcb552da74e2040ed9a12129581ac6a82925c0039d2c5fcf75454a6417b,
0x5fc004590a2506b8219d0015e0f0e07ac3a5fc008421156e138518051d5c25d2d419814615f0f55e,
0xb1c86c56067400578e05fdda2510d1be0e1ac2b721b70a5da001a28206b1c5147680021e040397f,
0x4e4ae641b2049f90017b544ec3dd357d14139d39508ae6298d641fd28d4f049847399d7699879419,
0x3b09f4505014df08a8004e54280225000b55b47d12d9d59e244e5f96359d000e73c14168d3689000,
0x498662520a820206c84a6bc0680a2c8b42c0ad868b8006b5c809c177b22d0005014df08b00044066,
0x19cd68b8005b1675e8e03d4fe531357d0300dd9a6716b8a947524f98b952289a9808940ed168a800,
0x1490545d4666557569de148007dd1a14452394e8400cc148008b90c144527dd57568da7dc003445d,
0x6b42c059867b49d0ddf0148004655b578e03d5357d0300dd9a6703b212020f9e67ac16085c87ee0a,
0x99986780d8a97b5454c5e8ec5a04614a138495e380f53f93527df4435140de2c14800524fb14960,
0x505a11307f6b5fe0b0167cccc0015b571802ac00674db3a938505a168da64da253c04c1fcab641fe,
0xea11538114006a9ac0a50000182148ab8491984d6058d4733139629906a8130a5ac1480039e24,
0x67034568004e58a63590130126111a3a93850625468005b4ae28df9659670ad7b5454f751ce1ad1a,
0x5700084d108495b2ace03d4895ad9c09060660ec0348e7648e0018a635908004c0482e3c1b27d07a,
0x63d38505a168d6d5a17a61d4c5357b5b15a239495719c5a96b3d43f0007a3c0f91307f181fe4988f,
0x2d0a6611fe6c82b0999859dad5ed605310a6f95e74c29725955a0520003f25e1d4210b1491a35ce7,
0x148005a15d34cd3000fc645515757b3d56c25c0050da26994138452365915a16b671b208c520007f,
0x4b4f53855e4b1f125c00149088415b600972d0a6611b20ad676b57b581be4a0d36542974d5e1cde5,
0x2d1846c82b59dad5edce5810a56c4260097421431fda2699fe069410999e384e4061354d9ee25c00,
0x147525af04c0f12c522ae10465606b5ab0ac520005225cf03f1515ed6c59cf56c8ad2c59c14800,
0xb02b6182b000d33b0608b119000662c4d30016b2399c7e8242380022450765e6204b10021084897,
0x581286b51a000602519c710ad03db257000198aa7f8b11fcd95208e6a128001146e89e199fe46800,
0x1191a0016c59d7a3814c4415c3b06646813131af710d92cd486c88e6a20b22422661d90348e0011a,
0x469ba581ad118d92d0a61fd847f81a1ac266619e578187100f7394f725364d5ee2380004c4c6bcd9,
0x12cb2670d96bd481197a6a14c5ed105b0e071089250623b1b219a0b76c20148003848e5ed515317a,
0x2380039191254b26697d4b88e0013b62d8d4e45284c9756cab8450850da269941390950ac8e2d56d,
0x6c9a46c4ac670296387a296058182d2b4002d56d1f48e2b9b208d9a670ad0859e378645f486215ea,
0x21056d804b55d630ad2d07f549b2815a42b19c1e8ad0019304db87402c51d4a6bdc27501253560,
0x55d59780d8328ca000b42987f5498e815a4620291e99c0b1b12b1606c9675edbe53d280017d2f8be,
0x25861370d84309c2580026467240eb430e827090001053291f4acce3f4f3134cf430ca0014630199,
0xea0932890258ce144553a0eb270ce0010943146345de338008822288d0f47d1230099001023f4c7,
0x6bd491ac12738ac67024079986780d24818765f21aa06295a42661e339ff0383a7acce0001f141eb,
0x524ad001424a19304db80b0ce5b1675e8ad2b4005ed515317a3b1d45806c595b171947380296298e,
0x59d7b544f74b483631ea11052000e14b55d20d8c79040068ad644a65498e620290b1b16d160481d2,
0x6816924000144553a0eb2709c00074111ea2b4001491550da2699412fa1056cab600ad2d56d1f48e,
0x6780d061d97c86a818a502c9078c900000e0e9eb258001401f7ac3a824ca2409627109431461edde,
0x6bc12258902549267a090919a0ec6c0009981e1e2419a106060f9eb7c41f0740d764900002407998,
0x4d506381a0acad6e06c5e94c5357b7096c51dd01b00059d7b4a5515306b5806c594ec3a5b171947,
0x20c0020d2d5746c6446c000f7384d5379512557b445675e9815358520c004b55d20d8c64d8579040,
0x8c25669fe4b8850e585749cb7a94d219bf74c291b0001b083384de2a0954446c0012d5758c61552,
0xa5d30f59844c2620c0050da2699411b13b84d8b635475242b4e5af3901303dad581295b1675e9b2,
0x5e890615cb20d4d0fc004b4f50f59809026669fe4b8390c5a63e4e47a82d0ed3802a0224000749bf,
0x840b784613148000fc5242e1056cab845801b1154ee1362d8d51d490ad396bc1303dad581295b167,
0x13075099fe1b0004ed4362da2698a6504d93c1555c4c6255a83b0dd5457b308b92a910450d31b000,
0x6c5be5801900138506251d4001b1396298d28d3b3a938506251b0001b0d739d713118f3822457998,
0x5b5f969d67555535617b355ce544ec0655e20d961adb76cc2920c0060935769f420c00661e50b019,
0x1555c4c66a0ec375515ecc22e4aa4351434c90001424e58a635907f53b0498404c4c1d4ea1f4ae,
0x51d532e5496bd8803c296f849000491ea0112400451ba309515ecb7001b171429270004d9357b892,
0x1240039ce44ed4362d8d688950ac903644c2d47f2d184385fe0682667818248496716b6549c580b7,
0x6084c1fda96b5fe0b1860706c0015b2ac6c20c49505a650cd7555713117838224579981307f099fe,
0x54cb95ed0a5317a5806c20d3962990400131240039d3b62d1a0adad20c00504756994335d7163e24,
0x23800709c651d6045083000ea69cb52b9553552d631922e0125edb259c6c000524210b1249784d47,
0x4b4e1378b26692e24000630b85ed6c59cc23808e385b84a02c20d5569095319a83b14a2a914434d3,
0x39ce4645432d1a2610d2068ec3359a78c7a1b0005086c64cb53a8e14a06c000131b1436888e1b000,
0x3b5112d4b836d7b3116c3806c0018c5e19263cb8555525ecdb64d672b8126c87a00090630b85ec6c,
0x555525ed9359c127307a0012d4d97c3b5112a0b836d7b3116c3807a0006c505a3699431e92d4d97c,
0x4cd3d37c4f001094307b17cbd3e85f00012189c418800649cc0488e0014168da650c7a63178648b8,
0x1ecc33e8475651f240005013d518e847d3a240007719b5396267c5f0005f1544f370d82bdcd77131,
0x80c40000ec7849e1988181603764226619e02d9a061f213d052410c1ecc33e92111c47000906645f,
0x10da2699e42b41a20dc286c7651e1a8551085c99878626c9eb11c60669f009e0602d987a82608832,
0x379814c9110fc00631852e21c555525ecd564d915b1675e84004d42561506298e381bd0ad6023943,
0x61db77c8b10000004025c9755e62b00d735d1765dc3f125152fa105ba1156cab6006c1e8404b4e1,
0x7f00d0819c079d90701f69443001a75555352db3355606c42c0ae0e0a1f3102084c093678430001c,
0x8c256700c7642122ddf11c005093e4e58a635907f54f4ec12610ea28c435bdb3721be54c226619e,
0x1d4d755571311a93815e2099809026671df08584068187c8430004339c43001434fd3b6898462de4,
0x6b42953d607204f00049610230959c085df76c8b12400069f20619e090267c1db07449000435f13c,
0x8083e01800210fb53d8a63a065240c0f8e0578826610d098a0765e50741b7c06c001a952d525220f,
0x18005840609037661f47b55e4d5663d4060019a1046c7d54b521ad0b1ed6b0327f8266615e018e0,
0x4e075685a3699e235e244d92c124066a60a52d52522080ac310bc4f6b5fe83df3580266794f05dc8,
0x591f27b85027d0d1e8004c893678de2446c001a78214b24d9e3dc9113c006c5c858017001415f13c,
0x89ce6f89f581ac51d0d208503807a001986795e1e8e01e8006699c081ce6f8845fc9d7d54b3dd35,
0x7f1f80380581005001a26944f1e84f000de3dd3668d4b815fc0cc330012d4d5647cdef0ca050dc7a,
0x5c0900010943065175b938934238004151751937341995f9835588300051154e83accb1951d1e800,
0x27ca0698e020e238848e1e8557fc0e7ac04764901951d5c0d032e0c1e8003acdc3153d26c8d409a0,
0x358d42d80500055240923408e15400474f2168920017032e0c23800089ce6f8842516077dac51d0d,
0x7c9ee7bc280dd9a6720e0154b1e9986780d57820764e020dce6f88b5fd60435ac27d481550c1745a,
0x5e8ec11c43018e73a9424f9396298d640a37f54f04c12610170b02b1b0334b5358761f13c1a07040,
0x19cf813c006b1b751c43001421d5396298d640ea7f41228c6c6c9260899e1819c080330017b5454c,
0x6699c0c8837c22306a2110c13641fe0999e13d0c4754566ddc53957559247d549210fb15400174bd,
0x168004d5647b05a000ec0cce735e245057c4f1a1584553d535591ec154002a166619267b46016d19,
0x499b26dc226796034da56c41a0609a7c855000e7891415f13c68de24d881168f43d4a84988b199d9,
0x1799e6cd6034da56c41a0609a7c85a000552a85a508754f9396298d640ea7f4a304c12529845986c,
0x1e9264406e1a147529ad16800198897647a001421d53e4e58a635903a9fd28c12529841b1266c822,
0xec455354b80949821fe0ac2667a2d0c000499102883b80883000aa168e735e245057c4f1a178881,
0xc42f6e9fe0ed490999e808208b5b20d483000fe3d49f4d5f40c8370c19a20c5b464944520a6a547,
0x8761f154302a12616d191819a671f0211a952d9020c330001a611860859e06c840020a6a6085202b,
0x5607a695b306818581f26c49a20c0039cd7310550005a3b03339cd7891415f13c4e1a168da67892c,
0x155421d53e4e58d641fd049846c8226619e03420670833b06044153121fc8100e0cc002a94a7f110,
0x56cab600055b1675e8e05303350d3f4eda26118b790230959a6700a0240c764217848b7740500033,
0x1434fd3b689a66118d6adaf504230959c4e56004c2139219429077f9db4ca185a87e22cec0cc00,
0x5554d716a483670847c88e5ed0a5317a58c493b0490016c5a8e02380009023679840601a7c883,
0x238ec16e2c41c9f3ed4963590800121e1b2124000d83720c606c9ed3bc2c5245e62a0a0a5616c490,
0x6417b5256c2408e3a4e36709f1810312400154aa458fb3e49f181078b090000494711659c906716a,
0x6a8125286c5821942a1859db20885e678ef0819c18005000e735d415f13c4e1a168da64d8495454a,
0x6cc5e0cc0005c5e49910246163de1425cab080000161025e13851470cc49508754f939635907f4ea,
0x2add93808112400508754f9396298d641fd3a81228d896c9cc7015552c22679480adaa5802052910,
0x529906b5490b0fb6b0b303db2240001985e84c972ac49380891780051d4a6b5fe0b0397b45e0015b,
0x51c4a04daf6b0120b1896c54b0a58a3f14924800641ad5242c0ad8b3edac1280f6c84a0005e44147,
0x5053c685a369971585e22409284d1025d5b2ace03b05b4651427cfe599b77b4131d1ba7582b0cc00,
0x14df2590f5598a8619ed1ad8b0c8377022c0481f7f8370018e8182f0bc005b1675e94c0cce735d8f,
0x1c00084c972acec0dd0d27c703edd853c36672060d43e7d0e028035000823803e0bd4f3ecfc27d14,
0x5053c685a369971585e20d5471c0136bdac0482c625b152c29628fc52435001906b5490b1d76b00f,
0x525ab3bd6022d0a77cab0d4000cd7b544351d53e4e58a635903a94f28c1205dc00ac33000e735d8f,
0x282165ddb024355457b5a9e17748b0240011c9784d490d4ef5a88b77c350015b2acec11c4700147,
0x56cab380552405a5858f11c0017866585fe63c058907f0d40050d3f4eda26118b635e408c256699c,
0x39cd75053c68447788470014a6413939cd75053c685e20d4478409785216459535c4b95e0050d400,
0x5b59189047000754e58d3a9f90d4005457b5b1675e83584c9711c754e58d3a9f90cc000143301400,
0x129600c00056cab380ec154fe27c5a51d493f04c1fc4a7f96123d8f0c030001104505b4645a000b5,
0x61963102080d4005b1675e94c0d4e735d414e1a168da6568470c09784d472e5493f8ef3f09f13107,
0x1196863e245f04c1fd907f8266603556cab578e03b055018060009742a13581496b4cc3bc2c0ac6e,
0x28d4f0498404c7d5b4ae3bc17738196f82c0ad6065a0e6a86c0a1477b5f384c97769630140039cd7,
0x84560411aa118db3556d28c64679964c00600009014330c17b5317a019421d53e4e58a635903a9fd,
0x6692f09198410524b5061115f820090004c019476a9606f8ae3a8db1153831204398870180084db3,
0x24004b530410330020e69c2852df33dc404c2080c0006782677ddb22c190013c4e1f3810406943b,
0x64300cc0984e11411323793c4bda57cc18018007018954030000093a8a30ccde4c904149180c15f,
0x69483671f0210090013e4e58a6359053c12610ef05c2c0ac0625d0a84d6051daa0180056cab60006,
0x67084085847c818060007992c4112f69483671f0210350021025d0a41213852162e91c2a56863d2f,
0x45047001471c0136bdac049666244552d493f046000330d52f07c1d411d914a11036134604000083,
0x3c164151f21ac007cd643dc8f7640d661e80919a020418185e000fb3f14b61d89599860498b1c46b,
0x689a51018f5c5615a04684e114108a1ac8f11dfe0c43870189548060004752d4f61c5e59847000f7,
0x16d19411f01ac8f7640d6601b794430c8137f8090017b5454c5e80639cd74f00956cab600ec06418,
0x12813130fc5258a400090015b2acec064e0061a5025472484a5b44c114fc52409002134421122c60,
0xd4406952f412101492c2ade23805b1d9250240020c186716a3b0191000063d715840925e1351c92,
0x69443149044bd3237843000f73d44c52ca810cde7f13216d2610c000d52f16d2610c0039cd74f009,
0x4988b1819a0ee042580c029d98342666086118000cc434f0ea378a34c9041492e669261804300040,
0x31ce51b000145094307917467368f13e0c7144002ec514745d19cdf358f831c51002178584700104,
0x17c00368d822072448750010c1e474368d813472448740006c49d4e1c9993a101511346d474000c5,
0x5f1a47949c6c1a4006699c0ec34811f42580c0f1d9145051d05f1e4751b06949c340011d17d45,
0x19cda1c8004751b1e46736872001051a4751e50c17c69000694307468c791ec6c3c5272d8723fc69,
0xd0246600d5fdd91a47519c611d0ee1e4c946c340010c474bb1d40019c613c474000722ed0943079,
0x368d8134a7448760010c17c5f00075184511e4510000d01dea1a40014474670510010946cbb18400,
0x408c81a4000d069764266617f1450517c791d86c49d4e6647d409448a22930434000b629cff1f400,
0x1ec4d0004d1f512134000d0606683b810960303c029d9834514145f1e4761b0691347d44834000f1,
0x68960303c764266604d1d4611c8671e46c3e0746705d0d0004145f1e4761b04d3c4698340b669e3,
0x3a8ae28c30625cc0ad4b555b105c203dd60584277f6191e02e4504613847852118762689c34695ff,
0x669e60ec3a8104600030625cc0ad4b535556c41708160139fd764780b80d66114794451583c0013c,
0x5c20581fd1e114119260f01f7983a8103b1219a080002b8ea36cc4114f5440ac67060114001805b,
0x821025d0484e1451c476aa19580090015b2ad803b0e0064430d040694450c1897302b52d4d555b1,
0x35d3c080e02399c2ae1025c604121485834000aa154351298f58420000094f9396298d64012611b2,
0x20da51248a0ec0039cd73c13c231e61243b001907f9391f8e7169a14e1ff0b43a00147529904e4e7,
0x731323d130679db15889695b7069607c1b12681a000bc1303b4e58d049f96c8ea36cf54f0ac671e6,
0x64139524e735ce34f0200d000799f0204846947a10c003a9fc521aa5804e6ddd9159980343c000db,
0x4e58d049847f03c52dcc35530679db0905622c1a6dcba01800798811e9a520d9c10c430014752834,
0x2c5a52553c39009000065b1675e94c0243484d1025e111995b2ad043803a2a8130ec434f0e73a93e,
0x846140d0008182a068380bdfe78c266600b06800689e408d9a0281a00213441b625e111995b41043,
0x7f8660e9040d210024000c42d6982d00025689a50e0117c054390f023c3a00036046010440041218,
0xf55b3f0f5600a62d0336fc33001515ed6c59cb35e8e92a80951d4a525af6ad60865c70a41a09c2d,
0x1492e75cfc2d011000474ca14844341704b38434001bf7d9d7550340016c59d6a5e8270e90484052,
0x147525af6ac1703d600a6190682d7f82609598679a2694116699c07c335ed0a0f9e64f0e40d104,
0x2ac973be13524340001184dba25d6056cab6c0290682d7f8256941f0cd7b44119044001a83e79833,
0x44340ecab3b0e00655e660240999c7f821688310440025d0a84d6051dab0ec005b08e670e03a4b0,
0x381c429042790714510d58094695b01402979e060f83c0015e209656610d6d82467071688210ec00,
0x4ed846198b6342c4e409044136bd4784c9756cab3b0190f17b4416c0d062689a57105a1f0050003b,
0x44000e8e71557d4452c7446e0240004c127100600001009725d5798ac035cd745d9770fc050193f,
0x8b006641ba7f82c0ad86638166ddf34fdf07980f0253e6b81144458150ed5913064c090006828cdb,
0x4f1fe0e07e6891408d9a5809a6c53e39ce44fc957917d21409000ec0646067021689a50e05a16c7c,
0x6946016d197c03d04db70b02a6c6060a443001906e80f0b1b70f4002a8430d000024aa198b310c06,
0x36c4000047856118762687e27882288a4c113c75170bc2b8f51140039cd71553c48c68284343b040,
0x11560465a56c41c11400865b71146d44445000406945b465f0865b70b01b661b1035d9115111a06d,
0x100e16dff0a0276c404000457640d660046dc6d1591101000581196c42b0a18b7fc07011eb01000,
0x5809a6c407000ec0646022d9c011900f40f580406c4506942c071d97f80d0e5e50100004c404f0ea,
0x5e8e053110025846c93f10d3e010660d13c3a8074507e7f8136dd661b58c444564c99e3793001000,
0xf42b639be53c0e000136dc2c05d4f638093a93f6103c0480e001661b58c445324c0de024005b167,
0x28c934443c0013c03960141a56c5b00702c0ad8e4fdd93a80d660a3795110c82e24e030d000039ba,
0x4c196740a30f0005f511111507ec40001d903598795e80c82e80c3c3a8db310f5740914b17d0f000,
0x4fc3c04c4409998100ba10c580f000765fe0343979444000f77453010c000f026660402e8583dd64,
0xb01753c2a0f86f7882f002060bc2a105e30a8006e83d0ad8e6f94f0f400580536c5b07c82c0ad8e,
0x28c300c000658305b4300000e6dd3c0b0186881753c2a0f86f7880e0008b0d0186883c4503d04db7,
0x4fc120d03c28d114c1323793c4bda50600e000ea36d3c310186951e4bc3c000303a8db740c40d000,
0x4c1323781c001a2694340c196728385c5fe10c58100004c1324bcde0d00004c0e581b16c02b62d8e,
0x581b16c02c0ad8e4fc1c3a8db0f1874f0c4541f33d5965900e000a3444400601c4f0440799c08430,
0x7f9cf63c125a1d8070004f80e578826610d0919a1cc417942c05d4f8183e1bde9038000bd0d0383d,
0x3d41c0018f5a01e4391e505a378837078002286b1788f599fe7401307800578826610d478261c434,
0x1c40608c0008423670210017d444b84b5813d41e000e735c554f018689a50c41c0792f5f5114b581,
0x5c230018e0ac1c4fd8461821689a50a83e0bdba08c120ec1c0006a0cde70741f031d90bc00451ba,
0x78340380063d68591d73d4a84448a23dd903598794220c82e80c220015e209e5434730bc000b029,
0x187c1a50740c0000c021f10200053c23070000381c53c236193f39cd71553c3f0187cda50bc22,
0x5454c5e8ec0640e3815e0bd980b16506c240999a6e8410718e818087640c4f0093a93f6103b04804,
0x5ec240999a5454c5e8ec064171053e8182d021fe764136bc126113f39d3c0301506dac020000117b,
0xa83e7c5e60341d07dd9034006193f39c554f0fb061a5292060f9e87980d0741f7640c0016c57998,
0x6954343834039ad048a63f1933657103000725955841200013049af0380039c554f0fb061a269442,
0xc54309dfe4381f0d03a0248f3f1933657102400024e4708c61a1d5024005317a0300d4fd84085a2,
0x939cd71553c061a5034345f5114b5813d4090018f7556653587034004fd840840e689a56b41a,
0x64174f80c5ed675e8096193f39c554f0fc061f36941263dd5590a83d409000345f5114b5813d412,
0x959e689a550d0e0d03a04995585667081200068298d90480039cd74f1611a02063d115f00c000ec,
0x7c00040368041000193631785481e00161598db07400611c72cc1a0000c4fd846181a0b4277f826,
0x70dc15b4a873111085a20c5fe0999857e1d89a1f89e208a2293047519c106705d358ee4cd946ed62,
0x7f8390c42d8180b029ea0200007c205f5114b468604db07c000d1304c9a5378184f0200001e584db,
0x3b88d028003b019024006298e5242b020e0025515297b6b5672a97a580124f81a4fc1f678240999a,
0xc42d689b12104e7c0db4f056190de7952d8762602e1f89e0d881648a1ef8a535304611d4801dcd6,
0x3c0b000157c13c09cde8392d876265921f89def881358a22930475184651dcf6350e23140b0002b,
0x3000030551280b0013e028116c5ae0b00f6b00a001114c80a02cea4f17c0d40a000561900b6b1ae,
0x6946457e1d899cc87e272ce208a2293047518c65370eb3fcc5028006c5ae0b00f6b011000a354187,
0x678240999a671db02551529905edfe5b1672397a0e4aa02d3e0281e03111044151381d7c0db79414,
0x7300e085a270c387f810670261619857e1d89a1f89e208a2293047517467358ee4cd946ed6202c00,
0x454c4f97b35c4a5c41400013529ac4002352412001900453e1544a04000584db705bc5b54c5ed67,
0x48004458c02c12641ad0b02b051675ed51531bc5c56870021689a50e1fe160163ddf3590150017a,
0x5441a5ec040000a048205f5114392d604ea4f12c505e2028000540c35d8f5857104990051675a070,
0x1009725d5798ac035cd745d9770fc0556cab6000451c080293f61186039900b029525ad05d60,
0x39b202d611a18c0280035cdb730ae02c000796102cdb70ca802800678240999c5a8095287e7f808,
0x628d763d665c58702d7a59d684700b0014c0354d48d4902c00582194290711d675ea1551c080800a,
0x5c6197cd2358d641b86b3d4f015c98679fe061a20e00b001674296f471685b4db034000b1b14f829,
0x4400641ad0446e4f8f00440002dac04d90079ad03c0d5e8116c8145313e855105ece735c475b13c,
0x838110017a5317b5a88e024aa0441252810040008551048c472ea1904800044136b06d06cea7c13c,
0x5ed0a5440958c140b0117ccbf4f11c3a86402c006b5b104d3e6b0e706d3c7c8140002c0adf34f028,
0x440059c0d470100818f4f80c639b10ac0c0019e0986476cdb164100000b08132678246701059c0d,
0x48806625cc5340600062019a21f0060001e7456d198757f8bd1f92a491222ecc042414000db61d4d,
0x23809224aa694847c13c01ce74f806000112a01404c065b58f4f8ae6b806000752f52a490bb424c0,
0x2d478544785a192e80648d4c5e9670351c63010080060000c5e94c5ed6c01820678240999c76d6a,
0x6d634f1f201c00004025c9755e62b00d735d1765dc3f01404840978762687d7d89e208a2293040a,
0x599c770dc24f8b403dcb01c0059d7b429515301c581b04f807631c95c56847007000204c99e024e4,
0x5d9770fc050121025d7d0193f611860b0075e94c5ec1251c0e641ad5256041c08080216898c1f161,
0x2800580688650711e1551c08039c364021688a6639491f02971c0900001009725d5798ac035cd74,
0xa58e298f0644d915095295a26957181943284e1591f20294785510488471f2193a45002400039ad,
0x193f611860b0071b4095e9675ed0a5441c639602fca66c11c4f99136568004005317b5b0096c13e,
0x8417d0193f61807005324f829638f02980700001009725d5798ac035cd745d9770fc050121025d7d,
0x5d9770fc050121025d7d0193f6182c0042001db1582194290711c0885401001755e62b5d83f01404,
0x9725d5798ac035cd74
]

private def chunks_5 : List Nat := List.flatten [ch_5_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 491 72 0x2000000000001b4000000000017f8000000000abff000000000000000000000000000000000222000400000220000000002002000000000000000000000023010080141001900000000000000000000000000000000000000000040000000000000000400400000000000040000000000000400c0000000000040001310139001240c001e80000000000000000000000000000000000000000040100400000000100000000000400001000000048000001000010400000410010400400410400000401880000088044880040088800088000048000095c5c0870001003c000000000002022ca0a0000000000082000000000000000000000c2224a000000000113101259300000000220249000200000400040654480010080118023000004024133733733102092c104cdcc4c00000208208898989880000020000891988888000044000410c10c10c92482693f777f080808000640208618608001000000040003bbbbbbb33330000000000000000100000000020000000000000020000000000000000000200000000000000000008000000000004000000000008820800b0c3a012c9041058c8d888c08980c8008080044000400000500140010dc889dcc1004000000008c080c01c85950408d4400408c40005959555858c90d0159884d000888c408c008440043dcf93a5ffdfff93d47107
      ((0, Nat.shiftLeft 1 122) :: (0, Nat.shiftLeft 1 123) :: F_0) chunks_5 = true := by
  decide +kernel

private def cube_1 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 13, 81, 26, 34), [(129, false)])
private def F_1 : List (Nat × Nat) := clausesOfCube cube_1

private def ch_6_0 : List Nat := [
0x5b4030023e8fe3f0016b5b57e6155008d889014f2fd2a7947e409ef56c3f5b1a07a42f0180972a4d,
0x9383f409567941f09df35c40035de95624e0012c55da980e13821594e5ac1c57261e4d5c40000d71,
0xd7169d3c4e4d2876120a5a917a038202a65d7261d895b56b5f98554c056214f08c227246b2fd1a,
0x80092a4b3e1072a4a9001875ad7e5424e6206b938003e8f711558568d793c004de3c8fd8090151,
0x50d473256b5f94f3e002364652f8c42cd164545715c00539665e002008004d93b384f8000025ed25,
0x9107001a73f53c4e63834a1d848a50a5a980e080a99265d4693c3f57cd535d6457558652175b64e,
0x1b556789150016d5b1a03242f0b86d5ad5b5f9857354f08cbf7ad1a4a88f16df3795ed26819889ca,
0x3fc2f1b55b5ad852485b08ccc3492a281e588955091ed7281941c00676170aa0d1c99e6884b1d0c9,
0x354d751d970aa0d1c99e6884b1d0c91b556789070003f0f4d535d5d6459451d434556d5b107680c9,
0x4a8a0796221f8247a5ca02525000fa3dc45558d57956c6812a2fccc53c923fd15001073e8f711549,
0x4e5ac1c5075c9875b56b5f9851b55008d884543f0f55b3556c6802f494ff7ad4f15c002485b330d2,
0x83472688191d1f6324541b556788540015d6454761d8056d50549c741c0015d2c55da980e1382159,
0x64a4f57d0735c570012c55da9821594e5ac1c4d535d073dc5461d801b556541da494005254765c2a,
0x1d17b001a78753c5e0000a5a980c226142f0b82c73125000573f0451092569d3c4e61d0a5a98202a,
0x505916514750dba6396d7e4003f170115497e58e63d255e12c55da98220d565396b071354d71c9a2,
0x1215c4575ec0385d493e83d50d945722a4f1a74b1a980d597e5ac1c4570018e5d96d85c000fcd7,
0x5ec0385d714f4fa50c3f650cf50571000294b1789280049dbe32d6c4919e5ec00115496f8d35b571,
0x31650000fc1154932ccf34d47645975042a3dd785664b8355720483315e55564e000721d1a292c00,
0xd1da035c8218b8505968a00e2e000408837952a204cc32cb8115122e0004f14a38a510015955d55,
0x72814070005554f5f9da0b01472a4e0024e8f13d8fcd3346404ea08945a756557941ac314d053ca0,
0x4960d94c00275f67d02665c60110d2834344945972dc97a48b019ca0b00d7ae520001e6141c0b1e2,
0x7d039494000a92565e540b1ca091f62680744dc922d25001eb7348b950000341472814000d37fa4b,
0x1a0376054f008d937465948005664e314bf55d514aa13821db071e24e65394925834743909218113,
0x7d2560018472c05954008f12f46e3f902382952569d784f02a65cd2340e23e0924e54684913275f4,
0x2fe544a82c789ca09254001a73f5784f1398e1510a99734a122949b3e25553c0236465374be1a05f,
0x55e138213995cbf468b44a9db0716994d25274ff7d892950d22401c0024e554ff788924a8cc95c00,
0x35e2c51c90001712e17049dbe32ccf69524679a20bc19052523f01c3413c69d5995cc50700095959,
0x494005743d65228218900001c484573413c281a7565ac1c49085c034f5497e4fa070005c18c11442,
0x5c9871b5da53d50901808f1155ad8508c570013749525000e9319635c4002424f3dcfa11442150d5,
0x24115001ab5b56c679a04918758d6b5f8e453c923fc900012115cd04f1a7564c56b1551c57124125,
0x1154955a585b25b4cd390905b1a0249273fd8753d7e5ad15000f740a3c8fd250015d0fd9632d5f,
0x34e54001244ada2788100641494c008fe406014f491a276810064149480049c450fd803ea3f8f1be,
0x49658001be32ccf9495d8f1253ea5495c00651962180e8a2280015a6ae536018754950605cb5a83a,
0xd04f0a069d59315ac556289615d49558822574e8fa51d978b01595c0095d1595c0033d710fd5a,
0x645946594750d5f388d34f0a05b5a78cd596b2350565900125562084e8fa5254765cd30aa4b83658,
0x54d4f08cbf7952a20978960002e25833cd11143f4f4fa2e00059259960cb335271156d64e580015d,
0x454bf3792a5596b615e508d15000cf345271143f6f8fa64d258f16d56a3f900cd60d895596b5f985,
0x7a406001154943f32daf5b19e6816d491833916b5f892540ff621e91ad150015a562084e5a7565b2,
0x1800019a74f139518d23e21244e552488f009f1364300cdc901800564bf3792a56de271dca55806,
0x3fd6991e482a4f23d50c2b1af000fc8f23f901808e151491a229410064140194f94a555561269d39,
0x6881006414959f65655784e084e5af2fcde4a95b789ca090060015594a53789da8f2454a94f919e7,
0x8213969d596bd5594a548f0fc018002fcde4a9567965308d8b6bc00575916519657dab0189b41d24,
0x5696194daf5541c00236475b86ee37061b470118929a980c1c15e572e258591156f8cb0192556958,
0x60045484cb33c1c4ad588455d4215c3155553d7e7948908df107000408a92e0003c8f5410ac15c00,
0x7696b6154f08cbf7952a6bc005615d84515000fa93d0811611570d56acc55b1a053d7e22504000fc,
0x84d28411be1143f3e81c000d56ad6c679a05b524249833924d6f800411154100035cc649d561bd72,
0x79c00355ab5b1be00115844fa42053570c55554f76904354902400049c6f61d04000187001c6bd58,
0x84d28241e75743f650d56f99e6800f1c89216e0d348f91605b000fa4205316da06f9275c96d5b0cd,
0x53d7e7948908df10700004090651cc5740d421e257155314900000f8345938886160f9240006bd58,
0x53c895f85b0015a5841c6f05b3f18049cd535d244ada2562134a02614d9711090456114215c31555,
0x1c2340349da15f5246796c070005c127695a1249244ad9e76c5b314bf3215122c6a235c923400,
0x6809279c002f56c6809216cdc79c00354d75b19e505944914385c900014985d7b48545701bc0608d,
0x3454765c2684e5020c8179483000ab235ba5b5e75ad7e6154f08cc52fd574aa13795281f8cd3916c,
0x220c52fcb4571082200053c5b5f9847f40a221cb546253401a700156f22c2808800127115bc63945,
0x768c553de9000d532c5a20197515bc84d47061c055e5030cc51b54f769e9000d33454792d9165d41,
0x92d978342a20c005554f611da1b4c374d4765c0a7c4007a4456f1453454765c5a098c084c6f55e50,
0x65e130a8266f0187020d1524b34c54001e73f1497a483221456f01870121639f13155784c8035d47,
0x161e7001270fd1583cc66607e5ad7e6154f08cbf7952a22000525e9150d7344456f1451500051d58,
0x5059484d4303dc04a5e75554f16d84681da5b06d675d30285b000bf3792a1b556795e2140723220d,
0x5b528334e45b1a0248060015845541652130fd4303d28354d338a4b1620d220004fc8835cd556115,
0x1a3b914f03ce3d9192c6a63f9015991e4815cb80708356961150fc3e90a16c8835ce949d5766213,
0xa5578512832a332889a349f627854001aa350d65012a8ad5f319985596b615e6794230700049a41,
0x16d5c33918480f020c003da201985b0016107159699a9135a05b04b6619c7995f6487f554156f0d8,
0x20daa35a2b50054000c66615b5ad6c681cc2442d73488001a66a44d6816c6615f64a05055b76f029,
0xa416834277987f20d6554d1555557360270005b3f55c480ce454006a8d68ad4020c00150885695f,
0x3fd0c2b11500118480f315c54000543356d1447868998671dc5695f25da66a5925fc0b814156f1f6,
0x294f8008d9194be618b545ced4b0005b4786899857c976497f055b75515391e482e0f23d45432923,
0x259400019c8cc9a279f679c0042a3d1263e9024174c0054d7f610964b0f33ec49500008d8668de38,
0x6f029500ce461201523d904a98fe4891de90015785128328e44a9e65554079d6c679a048c1d614ff,
0x4b0003f5014815c339fd0015454d0d43400660885b4cd22000565a66a5153348857d6564a05055b7,
0x335fd53d2c0a978480ca338e448da2571511f2208a5e47746a031c97302d0300069a05055b74612c,
0x5059409c00344cf524766d1c049d3d914fc3ea4650c3f650272215f648837a5654190d5fd8425c94,
0x34d475796d3da30461b36ddbf481a74f1448d0180a61d434003dd028ee3c8fd186ce414806a00143,
0x83c0059160338c27a4f64b1624b000461b36fd204f1a77a4003d8f0579307452c0006a5042764596,
0x9023f894005795c65a110014109c3f6459634d475796d3d99d461b36ddbf054986992088c2a06178,
0x934008ecf63c0fa84547338c2481c0118188b630000fd4055e845963395d7f5b31a9188ee448f642,
0x5254765ce24f1b48241a6982a93c001a9187a5b36dd58309205921169d444e51281d4765c2669815,
0x934ca33964844e04455893da748da21e0d3524766d0fa4f6300013993cfa449483893d1d9b493c00,
0x308c84809669d3951a0244d584352783d0d000ca338e23803f1e1a248da74f1466d2230624d00230,
0xfd2c338e05920f001184a2014b000895535fd8453e30504276459634d4757d5e4b0f6935187a5b3,
0x51c4565dbc069c005630000fa4493a82a30388764f5b48c00019858826300014165196045c003a15,
0x150003e8f751d975601a70214055bc0a6300020f8c1184b1b36dc0e6481583c00339648455738230,
0x59211420e0505946583f045c003a15150004a23050594658117000e4820e80641560548fca991e48,
0x4620793c0093ce083c008ed08420006460251d464e9394290d0010d565a66a60f8ee458f646150ce,
0x9400083d11562520006a461b36dd5881d444355c4494765c15099a69400055d0d5755c4213983d28,
0x1e1a285523935e94fa1f88c180a61d9340038a4d50a4d00250382525719165147508fa388764f5b4,
0x560b815000030546a8d43594d93e4d8ecf64195c5610d030004e6505042764594658d35195f3a83f,
0x3245892e0d1500048c496799d5b24f002413ce3f15e472a64893400482413c0f38fd2815e4783a48,
0x4fd91651968554757c3f03dc03f0d548454328ce5910a3aa113d92a55d5969a0e7995593e4d1f8da,
0x543e8f751d45645bc061c08c0f63c15c480ce1500058508570ce35928565a66a6308c00050427,
0x481c057992061bc5149842a520015c845968555f0fcea940003e8f7515bc06045700d71c55a69a30,
0x358e757959649a66a41a701201c4156f24d318451fc6f429d3768a253cc274c003d8f058a50338d6,
0x39d5969a549365395800481c01e4763a254002413ce3f901535fd842594f2f0d84a95679a5300250,
0x515443f1aa564986999257cd73192756d985ad7e615500c5cc045c0482413ce402594f321d3000d6,
0x480aa700fc061bc511aa59559261a6648c66601156d6b615cc0c4aa001d33e65655e1484c29161bc,
0x589613e6299343f48da235d5f595926a94834a2a1cc0f7020d1c5a60a9d30012874d62585323e64d,
0x2a8ca3395774e503e6290fcd757d9295e2a289486a8540014303dc030c716986d569e49352395c00,
0x3d6523fd0c2b257001518e1d4294333e0d900a52001b48241a6982a2a8008ee458f646152304fe52,
0x6100a7c4003fd0c96c00551506125a00247920a93c8f5430ac430005f9855402391de5921552a4f2,
0x4e4aa4f22a50c0f700c3484716986d6555a0a9e485123099b74de4591a575acfc96a5b545f175252,
0x525d0001a1c5c0970004b0ca3392a55df158a507c4008a43f35d5f649f16a9596981a1c5c07c400,
0xc67555097400328ce9756294162002298783f35d5f64a5c6982a099bc061b45e123689e404019,
0x6de01481a73f544978d70fe1597d5c358c254d8453df10021f88c180a61d97c0057c71649a609a5e,
0x6a93982c0e79123904fd8fd5173a60001e9481a75114a448e84f9395720b3a0004fdf1589187a5b3,
0x3a0004451255946769aa9755398800905a74963f4f14a559d47683353ce1364ef2c2610015c84596,
0x760008f9506055172c370d0d2980003a0ca33a6040638544a59852379071055979894a29daa75553,
0xca3391a4a9577d66040956789e6795235655a08d85905aa35d6b9013c4e464760d28082d0ddd0,
0x7612c1a9204a156905da8fe4053e61358c2565a619a05038e800157546074e5aa54d59699d51c661,
0x4612082da74e5f1000ce359e9894c254d8453dd8001f18c1378f1b36ddbb6fd215153d64cc31b4e8,
0x258f8008d92ccee37d172ed866091025495000616e21227c65458be310b32cc00619826289562800,
0x2943053df13289548d9e688b30d1c9230fc4dd3a82c95000c83687c1b5e42cc0069d3c4e5463220b,
0x1d0dc1b55079071039d11d0004fd4109d91651968565051d5f0fc0f6d1c0404ea3563854d515fd84,
0x320b31cd49800fa4e874000743e9124e8a265e0010c740014551dbc65c186d0a24f2226b82983473,
0x800733493c521b42a8188b8bb00225845536111153d581d074001b370137061bc3e9452cc0048474,
0x5426698c400123688746a9392ed58444f74095c651378f1bf8f9427d53d34837981813694f1d000,
0x1d11a1d000905a7495395610d570c44dcfa515476f197061b45e0290a9a9440006de075151251997,
0x845596987c348796d06682a054e80e3e94551d97888a2440006a8bb4e495001d8590952cd10480ca,
0x55556301823e937459bf3693d45800525456f0c90602992e0d608004dd3a6fe0a199160012368895,
0x5153a3e910000ca4a91090525459aa4e50d570c44dcfa515bc114ea1c55a6991000159699a979871,
0x9a289f36756c76000348da1b5165ad9d056222789a7d982001857ac96458002cd10461286de07,
0x2c0023ad3b090003054e598024d93b704c1000db8c0c14e1f2629221ecbe304004ec61628df45e30,
0x7622205424675d95b16d5ad9e5f9851b5567ad161c950431ed836380d0296e0a5758c17d43638cdb,
0x51d5f329aa4ea450fc0f6d1c03f0d54692a565a66a646485e65542448e4f67a225b0156742400182,
0x8dce81d024338d64612c6cdb7565a6039920540c0016455d104fd4109d91651969412c4360283a15,
0x30400358543f5e954d843094f1d0004b1596980e6481515000485456321709d3d3e8240000c15236,
0x92c69818690021154d7f6125f53cc8258c13a19751d1244c275ee173ac000542a698e80021d8800f,
0x7d4694325f448c151d973a0690015c4f9f14300050427645967c4d3709474f80e5b65f3f03f32cea,
0x73069000d133d494f43f3e910000241a46900128151576aa074e4eb001a73f5e951139534eb3511a,
0x6fd201d0eb69de94314497cc13a1921a510485456317485d6d4f4fa50df9175855acbd5b1a00bc2c,
0x8b4af48947504fa2bc00344cf1d922001452cd0a3f0af2bc0057211651aa03d3e85516001186cdb7,
0x65138489452cdba3f041241271da172400051d413e938000f63c120700186f1163595e64996260fb,
0x3f16d2ad904289e51058321aa53d8454d82001c0061bc241a6565aa35944458f94f8000699265c11,
0x344cf5247f3f0d82add900157852130a5bc3a197608d133d496e8fc5b44d680cd5b1d800145485ba,
0x761492358f234003e8fc09e1776000760d656553699a95fd842594f2f12a799d91c4d73187f1fc00,
0x1fdd955e1484c296f0e865d47608fc7617b1a400359535fd842294f30893235215ecfc7f94976400,
0x51d91571413e4f7420ae2bc003f1d85ec7f000698ee458f6462bd284f920904f38fe4015e47920b8,
0x565a64f8156f0f7408458f23e29ce04f8005360f60800699a9068156f02915a0d32e4b4f8008ec7f,
0x2a9920440e8a8584492f2d18c5d0cd5b4af0013d198d3388c82dcb70014951d9165cd357141609aa,
0x32ce02d18200127632174f4766d13e0012a55caf4f87f4ea0257141609aa565a679a0a554b76d209,
0x8122303c7f0023b4f94951c45645976f0d3570153a1a61e1a20992389da7945486d20488c0f4f800,
0x2bc001c45a6985a000af6093e1fd4951c45645976f0d3570153a1a61e1a23d82648e2769d3c521b4,
0x7f63854d7f610a553caf0d13c69dae48c298348176d69745cf0c081000f83680259cd9744330c1cf,
0x23549515476ddbc6459763976060456d15c504f7168d52d24b420ea8da3720557565a98342916800,
0x6898c48d4765c1a6982a09a1487157090002cd414fd948540f168001fd21169376ddbf09024001d8,
0x23c810005a699596a9398001665ce809a141fc000540e6485a00024700186f05a609271d98e85c78,
0x98a36517194df2f89f5a232234006aa2b4f00e698d20addc0240b5fde317569319d55ad51734ff,
0x69816566006a9392340020559699a97980e074215f98555605770660240b349e3290963fe38294f8,
0x6f019140008d91a8ddf3235a787d784f0296f0d297ce865c9e27c004a9571fdb76f0192359265c0e,
0x6516d57190336295b19e681232464127e3d3e4f33da3f55e4d9004d2ada984ce4278500ed9777026,
0x6415c065a28a4f98a9237e4589347169a10200a4000cf488d16d1c049d494f510914fa6e8fc91943,
0x35c71201a6290004fca45244530cd71b471699e420123934a40021484c292bc006e8fc85d6d50d94,
0x35de41c4b400157291bc514fa3f13f85d436515c8a4f98a9f952071699aa564a4000af290fa3dc45,
0xa4b40023b9163d918a43d8f05719448cb43e949515bc30c451b4d779071290004fd43854c30fc6d,
0x4f5bf440002d0fa631376fe174f4b400149515b76f0c34dc18115b41b4f735c71699e42012389978,
0x8aa1e0fcd71c5a64f82a099bc81018065a25e1234f800649971757f54daa5193c6d22e0613e00137,
0xa997295463e22252cb10cdcb751672d0003bce12c0b145d862c4006317485d6d50d946415c7f629,
0x3e0b10cdcb751674f8002d13f4f949515b76f17630c18115b41b4d71c5a67912369cfd5e13c54638,
0x4de45060452bdb41b64635c71699e45648048daa4e53c8095c8894c4fa5b5a9676053e001518e0a5,
0x13f4f98c85d4344194572298a9f91c5a6565aa4e53c521b42aa2e0613e00149515b76f17630d8e,
0x8422903cb400121292368dcb455d3e53217631456ddbc4dc452bcf735c806987129000525103e94c,
0x4f87650d9435d5c175858a56b2f56c6802f0b1cc0300030d8e5ad8549c5d35d3e001926582a0995c,
0x630fc46450000035b19e490240000c1a4ca33824140a46cdc02cd37061bc4fc90699453f1ba5b4b4,
0x1e80011c7635c7a6985057d926582a0995c8515789e1c48c46689e488c100340f73069001c668424,
0x24000699e408c17795f35596c7bc900015f64996971a65702a09a1455e2787123119a288c1003dcc,
0x69920c411730a40011a240fc6023c541848fe3e9055348c95688900016b5b5852401a64831045cc,
0x79123871a70999751a2e88e112cc004a9572423b9163d3f2465ad85291a67902348de59355624000,
0xc40f7313e002175c0b4000901412785d702400056c7a35d0449c3f5c8902cca46158b5ac90001a6,
0x22e88e116e80051846268436a8d2279f4180688189e0000f041cc5300069cfd51a2e845535fe23,
0x518b30002a09a1473c002d12735da12659265d2468841699e40f14c6e9466aa11564f64f91a2783c,
0x1aa8b9461a4001a4c32403c56c7a35d0449c3f654b32918562d6b0f000698b355d596a9cf65dba,
0x54d844954614d2944a5d595d1001231e5a23487c62c004a95979890000f740a3b8f1506123e54c7a,
0x6515c1a58b905d1241d911cc31e956744003ea3b8f1194963f64d56601835b5d90021c404f669d51,
0x54553610d7975277c8002642635d04871e448df2001971a5ed00157565cf65c69764000699265c11,
0x7b42a09a27871484f20403c4088dd1002114055154d849755a595117d00011cc37c9ed8447a4055a,
0xf0003e0b100a302c40062c9e791ba0354c7e4003e850464762d1f2001d1699d97c8fa8ed197d1aa,
0x5a5088d90e46a3754e385fd842954f7e61c55d59241a66a614074a4081fa7348b2c4584f1ba7ac0d,
0xc006cdc0061b86f03c745f211cc32d127464d76857d3dc9965d244d19e6882414d2b7b5a576e11,
0x4f1486d20403d4288cb4002112c5017d1a65455361071974b100159241a61c4c61e9562c40000d70,
0x35c71979a6879d92d0006a9ed054e8699d909a2787a1050970000fa8ecb16a9ed054e8699d909a27,
0x89dd10003d588f63c0a894162002112c43d8a43f35c7169959588f62c4006f0422d03d5c2118a43f,
0x7e8008ee3c4e5f235d0479123904fd8fd51739f90015a4092596a4130d23688671ce067c8000a826,
0x8fc290a99755980989da5b56b615636202308837795cd7d428949f31881f82028000fa3dc45568d7,
0x188d937612195f9001a67ea3b8da3c469394f237349f97c95c7f4d73190466151115e448e4187525,
0x73923688121e019749f9002413f63f545ce73800405128e163580a56016d5ad7e620377d4f894802,
0x8ee368f11a4e53c8dcd27e41268923874290a9a90a0001e019748120419620c120019265d467e55c,
0x601af588001c4d7318453e8128eda28f123905258fe40559806bde658800588281c4d731998114fa,
0x602385b4a560cf85ad7e6140253cd98c1f200162699fa8ee3c4e53c349f235d0479123905258fe40,
0x60d5b9696b5f98596d8895d4f08e380ec94794a5734f80b402728d9096308203b0023c17a3f90212,
0x791230ec008d9394f237808d2572290fcd756a5e6de225199c0ed232eda20ec00905f2914fc9196d,
0x5556c6802e7348f3fcf38da379482e0003b8ee458f4fc919d342a5051a296703f5b4d760d5a1b64d,
0x1a60ec42115b735d5f569926588328d5c30d958886d969487918034a2a48d6b5b57e61423795ef,
0x9183b0001a055c00b800328ce0f12100cb4061b42c5aa0a12a55caf5883d0b87135c3f8a61557028,
0x6256b61553291c0480548ee418f6400ec000ed201523b9163d936460ec006ce0c4623b914438f64d,
0x5120197a5f35c3f0f00055d282bdbc765a60b99265ded57cd73190449c3f56d986e83b559da59d80,
0x700d746018459bc140f626592765a61043c0003b0f1b370118458f60f0004803d3c1a7461e9431b7,
0x5846d001b3701188ee45069928f64657e563196158e4d308791b40049d3239c500003c00d27485b3,
0x64906069a656a4490a3f6264054c3c001203c074461b71d000565a61b5200f52c8ee458f64695a4d,
0x8ec186f23d3d8f03e95e64a422663f6264054c6d0003c3585000c6d1d1b3701188ee3d3d8f0578a8,
0x460eb6cc6d000d6140031b559585a639e5423d184b1b36dc5a140008ee3d94c8f002441d1b370118,
0x468bf54d6597428000f03d920701162c4004a1572bdbc765a60b9927b55e1b63b420f93e8ae25000,
0x140942c5187a5b36dd214804200e413f5a73e993545444323c44a3f6016d60d8858d6b5f8c80ddf5,
0x8f0626e1ce0a5a95721f96050000b1481187a5b76eda7874625110c97c3f1a8fa1643c000280f06a,
0x2d000141236887860ccd1bde40487c348e42d850000126f170168120004504812002415e125164fa,
0x5b56b615880ddf53e00236630738008a615571620019620ceb00156769e25404b600e7000d2390b6,
0x6a8eb4f00e57da6348c64119856de448cfd5e1518e02a65ca57b5461142997e035706271cfc5414f,
0x8dc500fd6273a114061f545536125d57d65649d35e1236887860ce41bc7c79050000293a1bc74c00,
0x1e1833346f2d1e40387c3ac500003c328508ecf03d923679a21e1833346f39cf7418a80f0008d91a,
0x19d6d3f1af0023b9163d91a3f93580900e7241535fd566249760ce7000eb57c0e699af39c0048da2,
0x901ea54d15002453f246455833355b501656616c5ad9e681f32448d735ca0b51500161559e761d83,
0x5ad7e0e0a553cdd3e0025000084559241a66a40e16992659b76f20574c4509466349af4563c19e3f,
0x614cd540310c0235b1a096c9f7963853dca294253e203008d98c0250023c189bb8fe408498062638,
0x5715b791409164627dbc09445070fc070001fdd97cc453f16d5b0cd27c006ddbc114fc2216d5ad7e,
0x48cbb68850001bc5c05a765a6094000fd621424139e3646a37455aa3ad394f15f039a6808c641198,
0x23c189b88fc45601935b4b400123688781f0cd2d09f001aa4e53c094453e99318a1219cc650241,
0x42211070008da371421156490699a927e41495615598760c841f5dc2d0fa115bc16a315b56a60050,
0x91d53921892e16523c1c00054461b70ec000f1570703b2506a070003292a070508ecfa3dc4558425,
0xd806255625d830a0000a0cf488d16d1c049c03070ce359201d1599043b8ee458f4f391a3f90057,
0x38150017b7f8fc274598505565c1506df605400420fa57992055d306c4a851f66f958275fe0f000,
0x3ce468fe4015e4754d7f612482588a53cb8320bc24c900a1274853132d24679a20f0155615d65a0e,
0x2a44c8f95353d840f00091e48130003c8f5138ac130e60f0001a9083e8ae06c004803b8ee459063d,
0x649978f64657811650f906c415743e00e0c49dab354244919e3f1a51564d1e53030909555e62403c,
0x2be136f1d91b5a68ec2e649ed57815700f9830116501b0f815000d6565a66a4156cdc04623b9141a,
0x6cdc04623b061bc2c4f03d8d6579920689869a2d73c1b2a06a3e8550f0004190a1541b001280f157,
0x16841805ea7b01e088327f8ee2e92e3654e59975150001a84e3e9124bd6400c50000441560013800,
0x40547b4ea06414105e41500054d7f6114f32068258545755f7c5be0391381844150005ed1311206,
0x504179054001535fd8453cc825913175be1a80000d5f590ea6255315c004852f32d2446d9e689f5,
0x23c00175be22800351ed4d019050ea790411a8008f23f15d214bc5432c4e4919e688101a9ed3a819,
0x7800819e41a00d04dfc7284804c00575647c40e819dd1a1697d5ec46832394ee17d684ccd95d54e,
0x5fd8453cc8228fc1104e8001e57c4104c13001ab23da57e01316a01079a97a8205a5e178c1f011c9,
0x8de5f8e0c1294e8649971403f1501300c5757d643a9ab61d536116704c00484cb4919e688101a953,
0x485820780000d5d6595f5c98762567054000543c48074904f03f5a78d9187a5b76edbf545395110c,
0x8fa40602415b19e48c20002453f2465b16b6797e48d6796c3c0010726d6c7cc20001840541500127,
0x53d676016d33588390d31c8371d9b4819f54f0383e0dd008380021154d015652a241567c0200f23c,
0x3a8200001e00d5d591916595f5c98756c15081aa3a9394103f8096255c0e0f5e448cfd5463871ca5,
0x6a9ed069a67642a099d1870464f20403c4088c3c000030555d591916519603c1157cb35c9871bc20,
0x9e11997744400014c0340d001a78702665d3e5180d6e83f001916519603c1188c9e519a70f400,
0x62d9265da71054688c2c0fcdf0c9ec78d690900045d360098a0fc00699e4036231021c0fd9209826,
0x45946acd50f924831db4a56996dea54c20001018e1535fd842943d575a15f424491a2694262901a,
0x831274a582090008d91a8dc386cdc0061b86f02049d82466459183c84424565574a9a60698b64841,
0x1150a054005649054d568fa5b7c18048d9e5b038001c0061bc765a6069927b4116518b5743e93403,
0x4a4150000315d5f410456f1e47b42e0900055d2a0901e00c15575646459657d7261c386a8ea09546,
0x8ee458f646054f03d92368a11570a864594659aa4194251a443490a06e421ce3f9002449c1e60a0c,
0x59c2400127079b370182061bc464f73e929871234c1a20821162cf60991a080003a9ed2642000020,
0x688d31f426001a75e1394f02974db865c4e388623e8380001a62d9769d395184e448260017261d89,
0x80872570cd88484039dc8c56d5a9800e000846253d91154d840915a699a9099b4700713803848c9f,
0x10400449d25199702c3e000386995a4092596a4160d23688780e0000487168923905255615a6a600,
0x905255615680202768725702459d805ad6d61588334414483e5194865c310a8eb3044800042115bc,
0x55a00809da1c95c091676016b5b585620cd105120f94665c2d0c41a2a9cd8857808812001a679123,
0x409258f23e5525a612418e14f48ca58e4a67923a3b0ee1b812000385c98741048049a248e4149558,
0x6f0ea0a5a95681200018045bc699ed73c2d002364e637049c0061bc0f01200012608ea1c5a6568f7
]

private def ch_6_1 : List Nat := [
0x94450a5a93a95a0800008003590266a8128ed08418fa5719165196560445082d7020d164e210442,
0x5596b615e5798230e000608ea1c55a6982d00123255a2098008ed083dcfa57191651961102d7020d,
0x7b5cf0b9a60800000d6408026905250e02d700186f03c080000942d1142d000fa64e3c8fd805b583,
0x1f56d14d803816a211dc0f00049d82465293ea0c1103c0023b420f93dcfa2b82d00020079c0061bc,
0xe04a6480e8c56d5a9800e0006cdc00618b069bc64997904114943c00d640e1561104761d838319a,
0x84559241a66a42d0f01e00d640e1251ea4161d8348da21f4060015661d831c47d688e048c84905dc,
0x481b370118061bc6e544030006d5186ddbf5113c715c30600c000060301c04cca33815049574a820,
0x4091129c1300158154033e91252812000015cd779300c499796d51d6e0186d1c34f00c0017c6f40c,
0x164d130e2f4664559cf49184c924f23d5052b41c0012f4d4f435c5205400154123e9124bc12000f7,
0x845594057869d535fd840a82265d3c4e546820130481c7d003078594f4fa04c0085d8f0780005512,
0xc1e524d185d373d01e000fa6313d85c1e000fd69d518e13c4e4a5848f89540253cd93746507000,
0x31998558205acf44023c59e3e5463872ca5298340d4333bc2d0017e6156708d0b7954f4a8bf08000,
0x8f9518e160294a60f1cb5414f3b14e598024d93b7041e000340d4333bc3c001494dcd10e0005855a,
0x2983c104003dd028f13a8f80354638294a60f1cb5414f3b14e598024d93b7043e0001e0b4f740a3c,
0x2822211400611cb02844001b061d6b55820108008f13a00db056987558205ad008f95259e3872ca5,
0x5241e0003e104f43e84500e175243e0015a109475259165d5c0b8455b4c9558205ac450019b8bc0e,
0x40a3c4663e54638294a60f0ed451cb4d87053c02374450012f4c4f10f8000783e2e5643d0fa00e17,
0x1200067d6d34ce4335a45b11b679a0064107cc920509d3fdff939cf65deb0596b834de21447000f7,
0x128005b4e43352b5b11b681f3248ff54407379560816b01c005554f72dde01c070003572d6753cde,
0x53c50000f23d5052b44e0023c4e9b011d5a01d008f9528e048294a634d143b56a605361c14f008dd,
0x1500056952141b251d4965cd311051540de301554ade5150005b4d3390cd0e96c681cb249673fcde,
0x8f951120130004a914f43ea4613a49130546d96d34ce4335492756c681a47cc2f24819468ff938bf,
0x3180756d000d550720070001307157820af4e5ac0783e11529150d133ca13ea3c4f5b011d5a01d00,
0x3fc6b6055053cde07800344cf318872855b5417e611c85ac0a0161b01400128d133d3d21db011d5a,
0x34ce4334605b1a07dc2f248193fdfb9389d2fdf3468070015a016596c16d390cd4ad6c5a5a077c92,
0x79b6561503181e0016d59cc0324ec2d41e0001c55e082bd394a5ac01e453d24613a491301e6d96d,
0x3f5a78e1535fd844f1392954f3e2128200236465618be45c1e4652e3b407002453d246138529244c,
0x70435000073c4fe43e3c465575663e821518e139294a66b1140f0ed1c1cb45d366180201c0001d59,
0x3f90f8f1575663e821518e139294a66b1140f1cb53c35374ec1c1503b4034dc450014e598024d93b,
0x8f047564fd69e4454d7f612438fd00148244f537944470001c55e084e4410b4034f53734447000f1,
0x640197dc6039080319675ad7e12000564fd69e3854d7f6113c4e4a553c353661282065078be07800,
0x6584251d430384a540c95b62f674a02182e8880700255111c786d5b5b4c91280000e176d94909d6d,
0x348cc0d0b672cbd59c1e0000711447914f413a469244c0781c55e082bd396b0480b55a5495d64594,
0x5e1a7071600a99254d7f610036d85d59d4d3181e00157584ab8200385db63fd495b551640197dc60,
0x13a469244c0783e3f57869c1c5802a65d3c4e5535fdb634a12820155b468155fb7dc1905400078fd,
0x29e3e01c000781c55d61820032e53d4dcd107800564fd69ca754d7f6114a400520901e002453c4f4,
0xd14f60584641cb02d970201e0023c04cfe4016185c034f415000a78f8130001301c158f12f078fe,
0xdb685d6d524fa761433a4526156b2f56c6802f0b1cc0b0000f8153c4f4584ab85c036d8ff5256d,
0x93823614ff224450015a5c55256138574af6c0fa4a450108000b15a5c4424e02c001978b02e0f800,
0x91a491302c109b65b4454e0e9149855acbd5b1694ada07788953cff0b000691a3064105b12b681e5,
0x53dcb11c001150067e3e4f54f605c234d6a114001093d6c16d11445001c234d6d10800914f13d04e,
0x560418202f001191155a5c5588213a6c0474010b5b43453d81335cb5b1a00202f938080023e54834,
0x1c06c618070015411ce91040000d3d4de173458c51c2f000080bc034f53785cd1631470200056971,
0x6a60301cd02813c69d59315ac556280783e0b23c020fe8fa3853d84294a6769141042f464ed45d36,
0x5bd735de4c0300649808474076ed1801c008ecf33c0f13d1032ac0800236475b86ee37061b47024a,
0x54d7f611fc0b14f08cc8780370f80059d6b5f82f0018459cbd4ad697842c000ce460746cc1e00001,
0x4c52b4d0ca351320f9206cdc0460186f23d3da3e5799254d7f6109853cfb2f0960f800020fd461e9,
0x699a9784296f1530b9ed11c00812204f04500123328d42c9206cccf4604d6a63d1497f8f95310400,
0x6a48556604358d45715746a137cd2805c8d7003e0012c328ce2d95c8a848000fd69c1e52c4521482,
0x2f441001b65b42f2f4c95b169679a00f803524fa7619050d9431841022368dc471213f33c5c2444d,
0x1303e58560404fd8fa3d0795c59211651aa351424e523679a2106161ccd2481186cc3e0016d0bd6c,
0x115510c19220c2e02c0a6f010750a17488708800651960c04800120461b311c00914f13d04e91a49,
0x1215c884310c0457304f56dd712800568c635d986256b559855b56c08d887b9e507dcd0884857101,
0x13c19e128146257ccf66593570a3165977b62751818700538880e13c005b5835ad56615e607dcd,
0x845e41000d88c500016414211595015455375450001aa25539528226984a5c99513db40601a7b450,
0x74ded15c000601a7b455001535958497454000473291a48d9e6885000e174f54a6d1aa0618b6f1a6,
0xdc50000606d0186f1ed7442a5220403d4288c600013c500c8948377d460001a66a4556d1c05e029,
0x5c1300244078503f5a790d514e54a00d64150d446857568c635d985ad635f96d62060461e97d4c8,
0x5de4c0300601c3e8ee368f12f8dc133f90014161055b46fc0385d1844149329744696d3356c679f3,
0x6117653d6730cda4e94765e0a2a8660540085d3d441496fd744616d380cd135a05b015000015bd73,
0x6fd18180004523a150000f9b46fd3637dc11d450000354edb37057547c3e00003055006323e52553,
0x147505931ac005b56c3346a001180edb30ec008fa3854d84296392994f540ec53966008540f850,
0x4f5953693a19a0a1b0006d1bf0698b6499742c116515154d7f0a1373804d6806a1ac387559357c38,
0x83e1bc00180fe401560e06e4f46c3256d1b00060d8725d7f54d0b439236895f1f205348661b800,
0x8f06c00c153fa3e8e153610a58e4a61506f6fd373b536008ec59d745d949054004f57659cec53966,
0x5a496784ff54c21000036da175b42f105a0524bd6404d0841d614fa7616935c5d649e17800b02c00,
0x8880e03800524fa50c273195457d7f64a0525c2e198dc79e2a4fc6c0016d1059e680bd3712307585,
0x1acc33194957cfa02c0060d87550975fc6c0006c654da19a050399751cfa86d5f038000682e289c0,
0x3800565a66a43b328ce4a89055e1155415914f13d04e91a491300b558211b00e6d01a6499704594,
0x8bcde524fa5055f50d926722a0b9464fe33054000b5385759764dcf6f1490622f054006d0aa061ed,
0xbcbd3246c5a5493e9413182d551e105400055721b25a054004606d6dc6d00026055a67985555556,
0x60d565ade6080200013d945376cdf581cc4504c3980fe1f82d7982d002453c4f413a469244c0556d,
0x3f8205c95a69a0a154678bc150023e8e15129639298540f1cb5414f3b14e598020f86f000fe4016d,
0x681432f5f38a817059c065d3f1fdbc38019170912040b0013d946174ddb763145080000563c0b46f,
0x351574e51a4aa028015c0393c1b42605403082453c4f4139b691a175b64952590130fa7602f1059e,
0x1302f1059e680c92f5f35a4172741670197094af4a4e0135a977dcf7fc190ac09770090000b359aa,
0xf1cb53c1567d7a0bcec539660083e054004f6513bd376ec61478ee05400914f13d04e6da465b649,
0x4dd2981c090017a5b56c68c200019e681f305dc0094af4a4e04784d820160023e8e1512963929854,
0xfe400424dd296cdb78045a05800359aa351571b5394692a8000e4f0098f0153f900058204f651,
0x4651e3802d0013d05a3e8e153610a52982b46435708ec59c16001bb7d51e3b91c18c61634c75382b,
0x130090023c0b41667d7a0819e7cc17700213f92d381194a5b78047f058000bc21084006d1bf061b8,
0x319410f8004f14636a3416416000095643b699a9328ce4692a2415755416914f13d04e6da4692421,
0x4a89055ce0555564a4212be146f02e649970f9b16ad46059b457e340461916416001453e93f57e0e,
0x155c0094a13e95d86805519628cc5a01400699a9155c04b425380af4a421001590eda66a4ca3392d,
0x84d293883e015493e95d50e1a319465415b612357200a014005b42f104cd319f35749d3e83e001ad,
0x1bcfe0855a3a92d47a0802800914f13d04e91a4913016359aa351571b53946a020393c0855a3a92d,
0x5613a81c090000b024058f00a5643b181a66a4fe4b4e04a5196cdb78045a01400359aa55c6d4e42d,
0x4e53c36612388f8194ba618ed45c0a0013d024e09452d6b80900129465b36ddbb8791e169a6568d7,
0x26e0a7cd5a6f816001a67a15a038000b40902929465b36de1e169a67a15a02c003812d479bb6b835,
0x593d3695608529516014493f02c0032cd34ac51794210000e169f18052932ccf46d58575f544868,
0x4795a3a81600060844fe401018e153610a553c0b461e911db36ddbb6fcc869d1e4e54497cc13a197,
0x465b36ddbb8051e169a63a95a084004f4099455c465b36ddbb82d1e169a63a95a02400460476ec57,
0x61c056123679a23186a04019559ad051da0ec2e8cd46645fd8e14f2940a0240065e355183b00129,
0xb6a8d44e4093f90f1bc470b409000160b46f4f10002421380e24b51e6a5b86eca1822030715a,
0x479bb4f41c0819e48c10000fe43e3e11e38544ca0b4a52991a0f1cb53c2b464353b1676a1c24f40b,
0x51f35b1c671018028002689c65dd1050006a93c0550004129465b389a2774d970a46904000380e2,
0x3282d46810845018e1535fd842954f02929465b36ddbb8042b4785a698a640052355e84f5454fd12,
0x5acc9024005fd8453c10108cb46c2b4b8ba3654e59975040004a60181c5a6985235de80493f04000,
0x7a4476cdb76edbf69cfd90d0c47939512388fe5f29500304e865c1054cea15e2e14885614187116d,
0x598021400a002174f510525b45d06a679f305c0b0011811dbf90d3d8fe174000a0000902e4402918,
0x53d673b14e598021400a0000a3291a02d006323f8f94990e3863976296392996a6063a53d673b14e,
0x791ed1000d7442a88e045080b0000302a443f90f8f8478e0ca296392991a8e80b63149639765a981,
0x23f8f8601bdb490d5115426698185615a7b4c611150034003f90f1806f6d123689aa155a6061bc,
0x576002a99744843519a70480034cd15b5584e86b65caa040006a8557b5a67442a5220403d4288c0f,
0x25da70c55f04546115d744859040004dce004149049d556897699a933438135a012de6040005613a,
0x5e1d248da206414000e03344d6804b048006d1bf061bc03e114043d545535fc100398962c2e64997,
0x1500200035055394f212364612e8ee054006c5a75ad238e9a20fc7c37cdb1dc15000626e0180a456,
0x4e53c7ca2f0480048e3a6887c36c7b1dcdf4d917618150001505014000370d8db38d4e598022c050,
0x845018e1535fd8429639039890a14f568976a5e61b988048027d43517a050c55f051d70441569e43,
0xfd15e38568a561d725ad7e6156d620377d41c0fc358c0e10540048c26679a2561950884a05000,
0x7982e1699207ded82dcd0a55c0c04505000049aa4e53c3481548c260519e68958089a61284f5c812,
0x2c014001230999e68958654c35b5565ad85051d108d927b5e50c41907dd27355b0c1cc05000699a9,
0x32402008006a9399453c4ddb36ddbb349f5514143f4578e0376055a2954f3a8de191d60ccef364e1,
0xd1d45613a82802001399454682d454485d575d505400569d55613a809cf649971ad5d0c56d740d3,
0x2dd6d5613a6ba028286b5759764dcf6f056008006cdb77d4026982e1699265c1569d236887c34866,
0x435475751202c003291a02e4403500040124f414845018e15154d7f610a58e54f00937380d334651,
0x3654e598b0704020017f6100d0900e25d5f169128045914cd3034004f40b345d55155f4480d00158,
0x8e1514025f294c13a19265c0d54cd47b45746818569f53a862190d33262f5ad7e53cc80ddd60ccef,
0x2c095251257d983182f02800654c30bc090023c0240a009187a4476cdb76edbf69d0f3f50c1bd44,
0x54d849755a57da66a5928141a7005b74c0e001aa4f22a4fce02215a57e21038001b25a0bd7203400,
0xf53865c1a73da604000524fa50c276515c40551039b4061bc03d536125d5695f699920680e0000e,
0x211405535fd845414f324da5b4974f034301a748d9e231c91215d6699b0c012001b4061bc03e11,
0x6dda74314497cc13a19265c0a028003291a0380956152040126a826434574e1970a9cf6f1780600e,
0x3f50c4e5445465f304e86499702c0e30cc65255f3e80b0025a0bd5089255038000340e461e911db3,
0x6a939038c65695f8841200153611503195a57da66a5928141a701d316c12001187a4476cdb76fda7,
0x2bdbc575453e812001aa4f0e24a6278992d0a5bc3a9ed569a60b814001493e94309d945710154412,
0x56010040000481484501545535fd845414f30cc93695825d3c0d0c069dae48d9e4b48c381c94a448,
0x57c113e845164100000b3291a049b4061bc03e114055361150040c331949569a63e81a6495f02c00,
0x48c33255d5b4976b619068116480f00010318c0574fa0e89d7cc8c239c904800569a60698b649a7,
0x405535fd845414f324da5b4974f1ab6b92d044006d1bf061bc4600f32a11469010f55154d7f61150,
0x6f0290400031958051394f202800d2574123e8595e1231cda20480069dae48d9e4b5be0500005211,
0x48c266882c5607385812002114055154d7f611500495a25c10699a97002c4b4e06c5294f21e89c5a,
0x382f546163f5231cda2040004061f5440e562020995d304fa16414000c60380e0015a5517f15c97,
0xe5620281d5d4a4fa164d35b5ad8605a038003291a044106a9394f0d2048ea4b41457202560c6,
0x740b0000a02c0f041187a4476cdb769cfd431395115197cc13a192039549695f5fcfa25c593240a,
0x318ea09d535fd8400de178d4f08c32321e03b8377d51a3945f5b933365755380e00085175a9615e6,
0xd4196e0e0365298c2260740f001187a4476cdb76eda73f50c5123897ca5304e816482648fa1700b,
0x9c036900f3a8de4b45c53ddf80dcb010030021154d7f611e153c2a08d97795e05183797df57ec5c,
0x7ccca468020000e3291a48df369cfd05c9d7013c8e1515e0fa348a5208032140b6a59274c03000c6,
0x9300c0180704e368dc0507802914f13d04e91a491300a6d96d0bc41679a0324bd5a4036d1bf05d18,
0xbc4167923328d4481c054d7f610186f14f370963ec9811997308b110d574a20c00c000056f5cd77,
0x55dd9698f98301a65c43010000056f5cd779300c0180704c028ee458f4083c4f413a469244c8f96d,
0x25d4f834dc1cc0a000186f1d96998b15405001204a1c0061bc010d654d59611a653c793080400116,
0x3e47c12597348431620d038006a8250640a3a8a14283b0e5f60b9cf6980b0025a569546a57f61029,
0x76c057000e6a82502caf0280f79451324d35412911197034090ed4701000555563780f00159845a6,
0x15bd735de4c0300601c1300a3b9163d020f13d04e91a491323e00db6010ca339234a9a254557,
0x165a5517f12097724c90e805000ea014a1525bc7b5ad0b805000e20152d4a626014000340951c05,
0x4c028ee458f4083c4f413a469244c8f8036d8043d8b15455c84591650ca6a94650923678fb4288b,
0x10f6014ce358747015357984648186f15053c1a261a63622d73c1b004000056f5cd779300c01807,
0x56f5cd779300c0180704c028ee458f4f13d04e91a491323e00db6
]

private def chunks_6 : List Nat := List.flatten [ch_6_0, ch_6_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_6_ok :
    checkRef 4 10 1023 31 797 64 0x800000000002ed000000000007fe0000000000016c800800900000020000800000800000000000020020022000222000022002000000400000002022220202002400400400400400000400588007910005ca007c40000000000000000000000000000000008000000088000000000008000000000000080000088088000080400020000040000000000000000000000040000000400000004400000400020400000000002000000000040400400200d400040394005800000000000000000000000000000000200002000002000000222002000000020000000022220030800840180000000000303000002b6acda8104004033034d0000000000808008a484000000004044444d14a00000008008a2000000000200a202eaa501de02a40401120004000022222a810410410433233333380040041043333333ba81051041053333bbbb3880088010410090010430410451c333337770004400442208208000449249000249248019999999dddd8000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000100400000000400414514004411c11400593039333003b13133111000300000002202222223b2ab022aa801001000033aa90820020030000203a22202326060032323020201220220120010009b880007c5aff9feff8fd9280b
      ((Nat.shiftLeft 1 126, 0) :: F_1) chunks_6 = true := by
  decide +kernel

private def ch_7_0 : List Nat := [
0x5ac4a6b9b252a440011747dbe6c444525b45ac008e1435e53e4fce05a0000056790c035a16b4d803,
0x6ea45001b06d96e9114f639985adb26e54a541ae111c1049c50fc108b5144720a91000635935358e,
0x7a91e402388e40f000c92646b804957cc1403dcb03c001108170577358750fdc57a0129180045118,
0x2466bd496b9b1049c515dc10586b0018d6515091a3b6bd496b9b104813714576f9c10422703d45,
0x35c6b64c856b94e5290003c005354f64e470019803c6b64d4e7cd495290d89c006ba0e06dbb1b5f3,
0x5980003c6b559b246db05496b6bc0f0016e5c11b1ac009111b915b26e570334d2455196aa2703d68,
0x5ac466edb9110696fa44001566c91b45dbe6c09b5491f6d2270019191d8e6600f03c000116459956,
0x8381b6ec6c920005254a6de440009e636279111b6e49b6f8696ec466bd49165ae8341289c006c1b6,
0x1ac0f89d8e53d8d921496bdb7559b246d176c11f831b40dc0f002446ddb245d1f831b40ddb7001ae,
0x39cb038008e151924005221908d1c70622065c50d227001be700196ed144ac6c352174a1b700166,
0x1b0693fe2a845b4345435c9790fc776f4280853e451e95de220880e05e040c4487880e001aa7a01a,
0x65e4a00152479486be0982d4e0398e6694f635358a2480dc26346279280027846635946edc553d35,
0x1af434774794883c0e0380070d14915bd711334adc871c1972000558d9369554a2499290054d2f,
0x8464c00245465aa35ce41f60f8247751daf92c00345975380e524596ba111dd484021f8e2398ec0e,
0x465aa1f4d7038002798d6514f4d62a0649b6edc54ac6c03a4b931af6d0420960987d480380052547,
0x89c00364da4a00e6394f91d8d64d9a9202653935526286bc373462f89c196edc54ac6c1de1f83e45,
0x244ca4adbb834398a000914d23354e465aa40238511798c93e4fca18cca25de343b484205e83bc74,
0x87d2b87c005254a4362f0018e6694f63593920265254a6be273ee38511725e53e4fd77378904d50e,
0x6c1a4ea4a14884627001bb834128840043500166388e62104a1f89e3b87c008860d4ae21001bb,
0x92c0006446705af16547886191a453470e48a0008a09e6354f541978bdae87e276ee21118596be27,
0x5117982c126ed3f4a12b3180e002286edc51b0690424b6bc77392204724b0005951e4c86528470d2,
0x5a0fb914d2334d74a1196a87d8261f001b745dc89280e89e476389e635508bdae92d0d4021f64147,
0x5398c64d196a87d266460a0846d1cb7a20f095c1051ba184140014951dae87d2b6ec1b0498d87c00,
0x71968050007201455955368140021f6bd0d3fd3150d725e5688b13e3ed7738245530d2334d739928,
0x519ea478cd452456f62b0599410a1f0016b47db16bd495ac000511b45dbe700fb065bb4523828d2b,
0x6ba1f06c126361f001bb7152b5a21f34914915bd8ae240599410a1f001288260b4bd0b50d794f8e0,
0x365e947a4a00019046276b94a084d93691e4a1487a60b5192f382234de230004a0498d89c0052547,
0x559553680e0021f6bcff50d725e53e88dbb7152b38146929ae12877634e6041144720a87c0052821,
0x87c005a56c4dd6c0018e67c9e635945419d369357200055955368140000e64647639980516b7221f,
0x65150675964d623001a14a14882d4e63d356519a27a2300156659285554882d915398f4d5946689e,
0x63594541966753592c00645a391d9f6613188c0087e23645a391d9f6613187c0088e476399f2798d,
0x3c0003c0e5b21f68556925964015554d4e65c0e0022392d4f91d8d6849e669a04d5a10018e67c9e,
0x40153639974bcda0e0b83512b1fdbb2e0004952d6e9bd7020a2e2260fc536bcb800137115c135133,
0x18e65cff27846635bb715430c1724add0495bd7003f1a4d174000350d75395e741d409dd0000fb,
0x7414f54d8d74a48099438e9738f0fe579d4321545717a5dc902e0004a148842194ac236f4d7495d4,
0x2e0002e24705155638c8279545de1f3fd73548905e8fb5700f758b800143501d887c002e1526be3d,
0x3fc166b9499340055a492e19191c145558e3221f5523a3fd735dd52525ae2417a3ed5c03e3b7584a,
0x6e9bd0fcd62417a7595c938008e13f5e54393c009352b4c5bb4341b6b949938005a0d487d256e9bd,
0x82823940004c5f38be51001504022f6b968049bb4ae50000c893a4f3ed0087c0f4c63a5ccd48ed25,
0x935254b5bd8293314cd62417a7595c75800940da93a4e00250636515a0d43ed004952d6e9bd1e1ae,
0x150049bb7152b5a0d43190b1e1435c9793f8274f95c739777648d934003224f87cff5cd0b4c4d4,
0x9352b6ee21118596be4d000c693d0b5003075e4d00198939d6529ae9358d06e51714d4059bd495d6,
0x3fd7342d4951c596ba218652b351254b5bd700531a6263303825c643ee005184e7a9d6001508bdae,
0x500305c9791b0274fa0f85dca5dc771a41e26484331e225c640ba01934007589e6364d368c893e1f,
0x9e635949354e939af43442522099340052459931ae8846c938006420b51daf3fc42119bb71543,
0x6b81206d8d93800525af43548826101099409a510016842d435c979748274f97738090601de5724e,
0x6dc51e0166f4e6186520012f4c59382d473fd435c97909d3e5dce0241807795c944009392b6ee51,
0x935989464e8bdae9492b6ec1206d8d758005a10042d4850d725e6114f977380906015c3f9de09d8d,
0x511725e6323293e284a257977774ed44490601121724e001bb119af524596ba218840091d8e75928,
0xad0052211525af741d00023893d438c979314a12893e568ed79c6f0acef0ac008be11521008e24f,
0xd24e0018e65c9e636214ac6c740d4495ba6f5c01a4d10fdaf524536ba0a041d00012853a171a64e,
0x56d445d5724f8905dcb80002b400fe74a3d50e3c8ea52001bb83439944006e9bd701c408c69828d1,
0xb8759917414f6359327a480999a525af939259452b1b0d435d285393557a17438699494a40238,
0x8852b6255e62135351254cdbd7580053e476359127a480999a525af93a514952b350d74d55e621d0,
0x62e5363594049ae265495dcff4f97950e53000a024cd694c00624d4579256f5884ce520009e63594,
0x50d3e5e4b80025450d725e4274f8e0561003f9d216dae12e550023842e54001374adbb620197055e,
0x1615895e740002e1d0639d66459894d899495e4a18862935631944be552c977358936f461930ff,
0x571545e977600902e000611746163850d725e4904f977610005797861e4f571715e8906113e60184,
0x15e758ca320c55555d455a5646002e9bb062530015c5517a5dd80241d6000b87418455a495ed74,
0x520266be1994423704ba064d78507d94c00639972798d53a21400ba548d76bcff2f5435e5774fa56,
0x5214a36619465aa08dc11f4198525600156926533f91b91414364da645196aa5653d536350092152,
0x4f8a1288215dced78890205804391226a57529fc4404c95c003142b4549685e0119e57000fe4011b,
0x10c9043a570023893d5a50e325e5e7284a24f8ed4f5571bd6f709239600095a3893d5b5d5438c972,
0x6359327a485399a524266be519386c4525733e583f9008f5488f2198e823705435c9790653e85177,
0x7a03f705fc0cc0772c070011e965b17a81c96c001a49b6fa5a00149929af205b47f81c9640053e47,
0x8ed496b8467147701c0050d725e4284f977241807fa5b4014e541977c5ef265496bdb4118847141c,
0x24d264668065d0015a961c079d170a4ef970003142b702580ac003f91b914cd391196a8078e8ff,
0x50e325c979284a20a13e3b577241804482b5422f6b911171cd049c5970dc25c64974d11de3b43007,
0x5e4a12893e3b53d55c2b71114960cd5a8001a4ef458685a82b002576389e635948865a01e388e64f,
0x6aa4d53d8d64e480994e40256750070018e27a4d635978854e4ad0035d481f609934008e24f50e32,
0x6b8c33705c2115b25c64735e280427199ca8241e01c0046e453496a000076dd2845d6a3fa4533519,
0x50e325c979320a12893e3b5773789091d406010c4498e119bb2783063594968285409910a5c8bd11,
0x529107f04c130006b84a21227635946ede209c992546d0b5ca07a111986380430000075a8fe8e24f,
0x5dc9060112254c525c308bc4c4c4300023b430970015a9625c701e70a895000c33715b0c03000149,
0x541cb7c4156f8293bce7480a557d9e184001846e80c4c002388e56893d438c9405c979284a24f8ed,
0x5c979286334fa345dc901f08121048601b4391e37a04c83d28199fe966010710d0bdfc5383364c28,
0x7c0570a9be430007bdf196dfe15c2a6f910001284ae4c3984c4300006c1263497001496bcff50e32,
0x7150c5dcd61de3b8e9434f97901c00211af8ee3a50d725e4904f98043110214d71b60e5410096dfe,
0x5141c5c5af4f8773fcd653d8d920300000764647639980c0fe46e455a8cd455196a8616b9b125dbb,
0x45c5236461001ae6c43033d14915ba6f4fb0598d470108283000115575a56a20046418714fb479ea,
0xfdc1080446d15f0018e53e476359a09817851100015c5197a7a4214300030ccf5717a45245700fb,
0x6d0cc05c3f706140959e001770c1496bc614555d695a880119061c53ed4a4790c3214844040339f8,
0x6edc53ed4a4790c328c84ad48440405ad9e646473fd435c9ec7c4211dc84331e21c56b0009e96994,
0x5adb16015c30d5d695a84641c3edea4795f001715e8905cd804f98000149185af4555d6960046418,
0x6f60a0598d0416b0006f5bdc248dc045c2a3bd5f0025301d5e57e3893d438c8c3284a2254070015f,
0x30d5e0ada76a51b0ac000ad176f9b7065bb3812b0ac0033514701c44ac2b3802b0011f33514471ba,
0xc000678fe3ed5e185ae6c56b1840046e453359e0023828d438c979284a24f9583b53d55d5f79d5a,
0x6359127a4e441143484f23c8a6d020071e9708005e9ce23c8f001434f9795ac006c5ea071805dc30,
0xc1496be275dd6b708ff45c51831b40dc3000180570ca4adac205b40801c7a6270016b5ccff53e47,
0x660ae0e9c53303f2e8002e8466ecba0023a3fe3c8f509400a6708005795d695a880119061bb3ed1e,
0xfd948060825a4c0019191c7c6399883c480e9c51983f8060826227000a62f58e35c4829e082e991,
0x11d0e0b8006edc54adee0ba4c6390e53e476359327c980d9f18060f069be0a4ef3a4b70b8001209e,
0x7f033734b743848805cb055c10fc937158d6503a09c2481e13074150003e125cb2dc0035e270b846,
0x71ad4a01d35d2b4ddbb81819054001f4bd83ce41301d001002e8e41302e0f07d83d2819dad071e9,
0x13900338777141b0e8826359853c2e001496bdc250e325ad72285770858024084205e86d015479e9,
0x7bc3d635f30b8000641b11c9720d8d8194f0718e661ea8851e4adef0e800211775ad73709457a91e,
0x4e1865955719c00401ef4a12f64e0953d4765c3a0002e8ee3a50d6b5dd800e9bb4adad071ea47900,
0x2e8bd4f5575bc0245822000db61959459b82f4004a523394ba001123bd114585c375864b88300120,
0x645b719c226ec1906d9481935088001a46c8394f0a18e65c9e6512f4d6060682272c832ee038042f,
0x338777141b25c826359853c07001af8ee3a50e325ad725e4a15dd802403a479e17a81c6b52882547,
0x3800038b801c2b185150c0fe46e455a919695aa055ae6c42e35c7d21422211775ad73709457a84e,
0x9156a455196a81d2041d002388ea3b709496b80e6ed2a6464763934129940540006c972098d6614f,
0x4ac65585196a9e31f08183c6e132013302f0740008a45074d7074005d1886296c4e6529552f08800,
0x4ad39089de0e82753a2f74822001d852a500e80053948400300016a465aa5387c402095202e0001d,
0x19404740220012b5b18957865001707404c0011b9159e465a570d5d088000891b6782e0741d00174,
0x539780d4d23506a21c6d84835000730d5e819c624920f8947908dc1330440d4006f60a08c6700022,
0x639984d18c6504a281ae52426074220d59e0b81d000354e43a88d2f57900750350017f55a2f24460,
0x6b9490b99191d8e4d1326502309a25038001192a63a5153d8d0982e001bb7152a644c991d2750090,
0xad1b915c3074005852b88ce0560350024f5a14e4ad6a321781b49f83d9b1f15b7882e00019039c1,
0x878197053208e250b800039bb0752a28e39644c98f24749d8e4d18c6504a6b9490863d4342e08835,
0x53d306360d920261880064647639346502e6b9b106dc5059bd705240961e15ccc390ae0e80052426,
0x6dc5059bd70524094d6878a015e04330541ba38054fd3f8fb420a80540050c2f7946e001364a98e,
0x93d684ad785ed4a1b5b083d5b1f1e2194001b8a30d465011d00d4003f8fb194525fc6e0002e6b9b1,
0x1b8003f8fb149ec4ad39381469291770124494e6194000d4653f8fb14a1f7b15588dd457835000a3,
0x471bd8953201c0071d6e4ac6e0006528ca293d684ac6e5286d6c20f2547c6a8dc1e465000c56cc95,
0x63934650150384a6edae524263fd438c96b5c979284c90841d0d4651b82b3f8fb578527b12b35d25,
0x81035001244c9bd0ac004c5373e01d0024090415000f23d5022a40e002358c2368c4071899191d27,
0x560c55691e575a56a1e7791e91c431195340d5940b831001806d01c194004d1940982b894cc08c40,
0x6a1ea07145600c91c4004d1941281670425879478651c3483a33c52001493fd435ad725e4c908452,
0x30c71001bc57873328c30755a58831479ae6c5e525dc547d43148ff1c47c00158571711cc004795d,
0x6c944541725e4f82453f168ca20c00074e68911c4ce153e14e20c006bc718adb6074820015e1cc71,
0x508212877635940404225483578731c4c33fd5a479437948200147522203491c254008502570483,
0x6bd435ad515e53f380c8075486cdb225c4a7158d47c77042184722d5388786883001ae6c4977151f,
0x6493c2a400578735e0ca074950008321d5e1cd783281d20c005981d88d92554870008252431528ff,
0x2ed4a0b9b3128bb001ae6c4977151f149b224572510bb000952a564511725e4914fd782e00007623,
0x2ed5e0c5ae6c4977151f14831000bb074ce6b9b125c4a47e2b050bb00149098ff89551470e633800,
0x8dcf68e1496b9b150d6b5c8c9240f3129944d052255bc21c31000821c5bc148001f0834d02b650b8,
0x34d9156041c400149342a58c650045915668d9f27d4e66c52000875996c148003c4f403a4205431,
0x1c40050d6b5e4e04fc7c000715254a3fd7b50d7956071001ae25c4b7157b059c1561465d579115ea,
0x740f318da5617951082000710753b5a2370acd6398a04cdc1810451f0ff525ae12cd956855105e1,
0xbde30b8002e0fa1c4f7538836b9490b8ff29d431f17927d3f320710009712dc5368167044520c00,
0x6241d21c00578fa20c4512c7d6a8d91e835001490982e3d8ff1282b50cd6894a008dc18104433035,
0x1e0a93dd4e4b4da87c388ea268dd242a400519527a8ec28204150cc492373ce3a2417250ca9001d0,
0x21c712a5745e15c5e8b850d6b5fcc912c78240f835dd917871000fd8e8908dcd60acb80001d328d7,
0x9d2f748b8001745e15c7598061ca900134631940b9ae6c497129c58ec166f5c10961e51c5785035,
0x35c782e0bb3e95c759803b0b80008310d8c5552f42cbb001435ae1f5c8c9554906015c3e9de10d8c,
0x21e73380087d553815c3e9de4d58c09d2f748bb001ae6c497129c56bc1670547096140d4a9074ca,
0x558e0571de09d8d2e0a0338bb001742a55e36c00074bb55a2f3815064d5c4bcfa75cd44cdc18100a,
0x3fd496b8b865097714ce3e95e3295c759803b0b8001353500f1e0da3380050d6b5017232490600bb,
0x75d337040a811e7020b80021f7492f2ec00525476b9b125dc533994059c10943585035000db074bb,
0x5616b290e02ec002e1d021c1d578fa628353fdaf50d6b5017232427635932804a6b8bb16cf74bcd4,
0x56cdd001825ec90561753255b5518737400074bb21cca2093f5e535505947300c370000d55b5d4ff,
0x6f85318c2a33071000521c4b8254fa371d0375435aca45c8c961490148005ccdd559445c8905f587,
0x11dc5460d233498569196a9e179de32111e6bcf7525476c54e6319382c9910c1019a048521580425,
0x460cd56919695aa7844e7ac841dcd61c40050d6b1f1725e4c94fc901c55e30d19575a51c4003e905,
0x4603a8de398e0b8000141c534631940b9ae25c4a71518348cd0e94e41071000713fd73525ae25dc5,
0x525b10801c7d9f721471000ff5cd496b9b113897714507accc1dcdc001346502e6b897128837163b,
0x403d8b4f83dc5316a192e0001c5a956919695aa7855d478fa6b4b8371435ad7978cc956180211af,
0x12dc53e118538d21c4006e6446b9b125dc5460cd465aa214ca2e1af12a46634dd0014715dc10598d,
0x71518348cd35d196a87d21614095c1059948a935374001c5b25c156511794fcdd4d18c6502e6b897,
0x50d6b5e4c9560c6328e02c8f2000dd3fc7c6fdc346133715c10647c000141f07c0014951dae6c497,
0x460d2334d7465aa578b2210fa4143a6bc351f0001c41d1f0f23fd496b8977151835d5e2ecfa1c400,
0x465aa1243f7052f78de820604065bb3ddb40bd1e7d01c8147437cbd4a4bb000bc1d0ef1d00025dc5,
0x601af8d0bb3e95c578ca2ec0029ce0570bb7141970533348e64d59424cbb00118348cd35ce64d58c,
0x35c26461c5065c124c23894bb001340b9940b8000747c6b9493da308c632286332ed340b9941f000,
0x215806bd496c5ef0801c479e92f0006b9e8524210b9af2044829c65381e90f91e3dc3372c280f18d,
0x2044829e043903f0fc00211af525b10801c7a51e3ddef12c3d634bd000bb25c84714f3460d235c3a,
0x8107c001435ad72324901f1a9465a56a95d3e9ad2f047261c5460d20fcf30e9af601496b8bd12000,
0x1a0060008d211808ec1c8e9e98dcdc1f1942fc9910dfa826141982507dbe80406015ca0140028016,
0x40bf10dfa82614095be7045382806198293bce7489592bda20180043d07428a5198002d4b6340d3,
0x3900522d7a324890140026005324d6514777a63b4784e3723a3de378c006059c18101a0180063594,
0x6504a8ec3a8ea37014005cc05014000743535c06001ad14020018d71f6140941f70607059942fc96,
0x6f82a00134631945384a4103a07c00120ff525476b9b125dbb71518348cd465a56a95d3e80601534,
0x64c430f41085215095c114cd639090141f90a80050d6b5c8c924084600f36bcbd525b17c1fe15c2a,
0x9582a0009771518348cd465a56a95d3e81f0a81d33806651af128060002a3fd0b5cd4951db15398c,
0x1196aa462edfe0e80024c2309a250d400074e05702a46133715c10642a000d235d356319453826,
0x575a5014000a83a7151833519695aa574810fdfe260bc0a80006447704e0570356343a365508bc3a,
0x1c10d58d8a9500a8006ca440180001414019ae5242e3fdaf50d6b5c8c9241800a8fa5715e30d19,
0x348cd07d4e64d506c81d374e66bc770a8005242e3fdaf50d6b5c806074e00a8446d0258b24a5182a,
0xd40046133715c10643a0003509a2c929460d400635944d4da5422f0d4006fcf80502a6b89771518,
0xb8060180025c4b7158d65118041504d22d6bc77120000743a70ccd051196a8e0398356b82b211af,
0x461c3348cd0501f465aa0b81d37405001b26e4b8214d70b8003d8ff50d6b5c8c90d5706c814121ae,
0x1e1ae524f63fdaf0b1435e4a7560ea75d400180064647639980c45246c710142a019496b9b125dc5,
0x2993a6bc06000ea40c621a46c6be120dc1f001362798d6514f88535318d4369330e9c16481926dc5,
0x2798e66a470a800318da1cd566f01f000066394f91d8d66935350da4cdc112dae065bb5245b3dc1f,
0x8dcf98e1435ad72308900d4006bded5ad515ddf46b06520431001bc6c9560b8004dd3507c2c00194,
0x1883507c000c5492a1e55cd430c4000b0f84bd9064c1d53d97051bc1cd5e3282c000da07cb407c00,
0x5c1d06a63b56919299e13dd1e0b0003c4f403a420541f0b02e1cd5e5e0c33291e5755a6a0b00c536,
0x8501a6a830465d00b000524263c0a63dc5b3684315a1985023704190c4003e0fa2ac2e0023892639,
0x3e0f716cda10c568661408dc10642c002373e42c0b8316b9b106c4b715b2368d9059c12584381025,
0x55d597c97620048000e73a5592b5b82e8310014507177600300018e53d8d64c2c18a48524266bca6,
0x128b52e4d3354e52c4520004a41d0a294ba60d13458e3128000c5161a04848cba34cd52c44a00165,
0x214000ccb72100041d0a2947c000b52e4d3354e52c4710001925dbe705cd2f8530ccd7859e0041ba,
0x1f03141d8344d1a38c31000311211a6d5fb564310007c214311f0004a523498d3224001211a489fb,
0x569737ac4e0c4007bd435ce3a1404e8de30345eb1b05271410460d71260414e0a1c4847804a85c89,
0xc029e3b6bd49164aa6b9b13dc3d6c8da364962fd97539d0465a56a95d04dad080307a5f70c4a4,
0x21d2d461c586811044000b1362798d53e210c4f83e8480515665cda5382c00170741a9575a546448,
0x6fd5c5e95e1818d6249e461c56381b6b8a64e9496bc11001353e0fa4bd9064c1d53d97051bf578d7,
0x278144184b6b94916d0307c0092149099af944371b069848140001f0b011368d2558b4018c63e0fa,
0x5244a0004c36d5851179124000f5506b9d052518715af11831000f6411496b83d0b00053e47634ea,
0x6b8605c94950cff128003184a018f83e9501817a6fd5c018006e4313dc49461c5064466f9af8a1ae,
0x461770fc1f000da3481f6389e636210b25a3a8061293711dc56e431460786b84c8bc06000f83e83d,
0x526bc598661447019704e414c7c00046715181dce4148005262f6bcff741a9119c55ad19259aa,
0x10c5607d8d12c5b6b81f0014f0b18e8865a6e41f6b87c130db125445c9785795b614905dd7d5ac1f,
0xf0d746094715c1064490003c210491c94b715cd0e43c001777f065124005414e64c2c000f83dd35,
0x5ad19259aa5dc3f07c00635932792f638485c1d06a6473e9ad465aa27c4b6b9e85245b6bd03050d1,
0x5dc315ec4c36d580c400465186a83f0c40007c2c1254f0f5ae6384a525356bcff5c1d06a431119c5,
0x8e8850025a14105210006419725d47850490017b130db5054e5313f7243f001af3fc46715435ad79,
0x26c80238293f0a0000cb38cad26c001982939ce93bcad264005e5ef560970008550e397bc9300238,
0x304895d9f5474a400080238fc0a47085dee744892c490699ff50870001be70453828992d4b934cd5,
0x56466000e9340b51c00029080238703f0291be1731c89509a61bc00290662d4b9354a4000291be17,
0x6e89935c7104c00716140411851ca006a0414e0a1986f5f1e02483372c660007026cb548c6639db8,
0xc1e9479f7210528ec938de301b09750d73138cc7ad5a7e86606447049be705cd14e198594704086,
0xa6343bc74485860a40006c1671416001c18101a11c002798d53e210c549165ae6c4131254e6b420,
0x83db4344890803c7f43b195f60cc3e735cb0e5c5069be1c829561755e40d04c00425438ca337c4a1,
0x465a56a95d3e843258136394f91d8d64d4e6b447059ae7a149098236be518645640e301b01493a31,
0x65c9e8843357429695801e9775acff524596b84904c006761d3746c3d8330015e570ca0a4006c83f,
0x6ba2185219968197047c14d7b130d13314636c637a8738004e61431000134d52f641933e81d53d8e,
0x258566ca090c54f6343309a148641970423018006b9b10581b70425850330018e410312798d52459,
0x25813158f740d4e525ae74016465aa11c1f0003309a14864197042304c000181f364133e0f74d443,
0x16547108468501f000064d8626390653d8d64c313681f4d4060004b6b94916d030c400368d96c843,
0x195e908400525b17a8300cc004d4f84bd9064c1d53d8e65d3627a2107c6c8755e1ccca07c003d901,
0x82517a41c195777e16b1907b5ce0023d1013c390018e4d89e636210ccff3d9435ad72969e55dc21,
0x7db2578735755a695a85ed1e0854f6349e0e6373e63850d6b5c8e12401f00062052480cdb4099af,
0x181504bd7a641bf0a41d0f0006e55e1ccc35e15d569a847821084008dd048e0605c9430ec00368d9,
0x51e194704d05c3e6f1c80fc0057873574c30f8006943e0601785017002008086414ccc0f8004d4f8,
0x478390018e4d89e636210ee5a0843c348ea0fdaf3fc46109435ad725dc60600f84dc298902100059,
0x91d8d64c9e0e6374189f0c972244ca1ce4f6f00600062052483a85b528f86fd2f0f9a56a1d06a439,
0x4fcde384c54d496269b38101607c000c4f116dae6c4167045804400044063c4f403a420541f0854f,
0x8d038f4f08663c1588503d438e57f044003c4f403a420563850d6b5c9792401f578733841f001bc,
0x46c45704166b949098233c219298f78f4568f00f215438e57f07c004181107d1b115c1059ae52426,
0x3e4110b82146c4507dc127c94558d4719d04d411000f13d00e90815924356f15e1ccca30cb008400,
0x625801fcb3715770416b898851de3b0c40029caa8ec934d40f084000f44a3dcaa07c0053e476349e,
0x3d0aa1451f5480e6a1699083e0541f0011b07c213e0fa6743857831321783292f6401d07c007595c,
0x515737a84e0e4004d40f0d4005924b5b031000f13d05147c0e6a2420543b0f9bc591a10840007cf1,
0xe5a80ed6b5dd800a55c075903212f0ec005cc851423b119c5040778983b0015d30d5c601773a16b,
0x6158256c9061c1f002370458e3d9362798d525ae6c41f4102146c380f4310edd061011000353e95e,
0x91da11c09249cb0480005e1905c006421a049c50403100073255903212f084005edd036c734fd75,
0x5717a799800a1775ad73744125318962c871fdc5069c104226858530480073412714108988b05d47,
0xd4f83e83857821048ff5ad776015c0a4c8075904bc1200149165ae6c4396a0300cc200c52f32076,
0x6389e636219681259a4b5b0120001212835740db511725e428561785795b614905ddd15ac120001f,
0x1443000073254de318c35ad4b1fdc5569737343417e165f5df08dc10340b79c0b001665b1a105c00,
0x3dd785395e318fa27c0b000353e0fa4bd5e02c30571805dddf5adda5f40902c00378c35ad5d6a109,
0x1f9bb9686963a0c0dc120011b0494f91d8d64c143449e92149099af6d01702dd007cdb5117952958,
0x740a90f817000f13d00e145a80fa42054140000b3c4f40391f145a8908170543e02c006c5496bdb4,
0x858ac14dc133c1a575a8798200800053ca6635af92149084001ccca5e0b40841f000f83dc35145a8,
0x80ff5ad776015c0a4c8075904bc2000149165ae0c52f32076571d66018962c875dc7f7154504226,
0x511b05cfa0d5d05d1565457b5513f5f0140015e05c3807c216389e6362196820740a905c000d44a,
0x50173c4f4039bc47d529095659815659514d5733fc2e0140046d660d56c3e1560859d6389e05c00,
0x8fd520395590815546493fe375355349e1b018000056059d6d90c0301e3e8fc050a806044620480b,
0x529146ccd40589c8a40b0019664807639346519b27c070014d54d8c63d3427d9c01c008f8f13d1bc,
0x45db16f9c052819715146cc10350168889c044006500b6c8d2529ae451bd0580b0011f45db16f9c0,
0x2455a9c35540b000068d5396c16e5540702d346399c5355364c116c8d2529ae451bd058060011f,
0x2c116fc6b70c3a02c00554da3491871419704114d18c6514d251993e150044006399c54c943e011,
0x3e0fa4e95e638874d99802c004ed8e6713a12dae3dc5b01c000180b01c045b0060015501c070011b,
0x39529081554495640ff5340b001d04f00f02c074dcf46255e01c008d53903c0002c0f01cda01c00,
0x4c994059ae098238662551c14000f83e953639994d950660c8571545e8c909dce7648d048003c4f4,
0x1d845704146399c53553640166b8f74c02608d5251a257812c5606773d24502373c1c205c004d934,
0x23e8fc0b0481707d8e665346515012dae3dc5b02c0053553631903dd34529ae6708307c00368c8,
0x8d63603e495d15e5e1545717a0494d641934c027325ce7648d01c00639994d99832427739d923412
]

private def ch_7_1 : List Nat := [
0x57515479a5800187140b529ae6c51f34914471bd828166341005c00368c847db14300b000075540b,
0x554178fa3f07d1b04411000f13d15e03a420547330cc84795a529447941f002358d96a924fb3f861,
0x27c883e0170018c641934d088670f827c1f0011b368d2461c5065c10518e670943e0fa4e84805c00,
0x1f5358e665364d1946609f220f807c0005cf13d00e57a4205473328c807d4d639994d93465198,
0x6f5c14901935a1e204210018e4d9340518c651c166047110983e05e175ce228fd5013e5e5ca03020,
0x15847864166b823070003e02e178f949e0b51c4f7382a6c5ea0701c00026084238952c490670a800,
0x7a02a1d4f0080003c4f40395e909ab6b0155751e2b9a81ccd8310ca0814d631904d1306701c16898,
0x4d014651c111c1971498460d72c87d358130ad473d8170014d631904d09610d306704704c166b947,
0x6f5c1359142c8cf35cae3609d812082601c0023e8fc174f01c46c486a4fa2b9196a8d83102063936,
0x3614d6420b4c1470a81c001aa465a76b15e0c0000a9ae6c416704250842a000a38e02e001360502b,
0x82d47018006f4314509835034000166b82608e254912c82833001bd7051406a080c400070ae6399c,
0xc0558d9501807044178d63603d270b861454300716a69d5e575a5800186ed2a0d0146399c53433,
0x272178b86d3200703c613ecfe4780b044008e02d4fd407300f001a7579ac0c40700001581675b643,
0x85e2901c6d3200f184fb3f91e02c0b0014d6319082d344c147670336f5c145124065bb348d44ad17,
0x5c005e5cc030180011f15ceb05c00094266c4110016a0458e4d0146f5c1450196ecd23512b45c9c,
0x4555d696000bc4087947150173ec73288e23b5444f55779d5f05c0005c6d52a1105c0005ce26c50c,
0x6c9b346c10000614781c464fe05c17001aa784470bc1c0013f288ed3b93d55d1348c0200800578cf,
0x639994d9340502b631946f5c153914065bb716543992b8c940284110613e31002400178b4106b94a,
0x4c1475219c0cdbd70514490196ece605cfb8e02d50632730a14f8020400046d9e465aa3902a05c00,
0x5358c6420b4c1470cdbd70514490196ece605d2b69c6e01d5e33dac2584705c000414d6319082d34,
0x64116ece64ac6b01d1b679196a8e411c21261470c4131f407001a701d5e33dac2604701c006399c,
0x11535494d202c004d8140adbd704196ec22621614dd253980b0000b040174d9340502b651bd70514,
0x4c1470cdbd70524065bb1b9d04952b398100000b6399c5358c6420b4c1470cdbd704196ec2262161,
0x49ce4f88d951d35400c5fc100000b041360502b6f5c1065bb1b9d04952b3980b0018e6714d6420b,
0x6919f22017000e64ac025d0106919f22002002380b632501cc284024f8020015e5e00f571715e827,
0x4f93f3802100017040fe8e02d03e32501cc6057b284a24f888511723b51177427171ca4488d05c00,
0x6f5c13594d065bb665980092505da3085740a5715e827049ce4f88d951d35400c5fc020023850018,
0x3ed5e0a5715e9485e17e09d467388d079d97a53e091d38100c025dc73d5005c004d9340502b63194,
0x5797803d5c5c57a3ed7e09d48519ce2341e765e94f82474e0403009771cf5401e000e668c2149574,
0x51c336f5c1490196ecd605d2b0881e691a027c02000fe8e02d03d405ed4427d7243827235ca08800,
0x25cf024004d02b630d65359966010040006909f63da00b13466c17000026399c5358c6419382d30,
0x45868688090018e4394d64193234277281e0015e5e00f5717a5f8106394d6319382d500a10075548,
0x709d94f8090009f1b6171a8095d2388e42d03d445c9798c9404fa3b284a2324ed55c1e051c1110ef,
0x98238422551c0f000095ec0f5d010571715e98e5359064e0b09d47738336f5c149019044d68788d,
0x400005c09024000056790c0301563655366394d4c19003c0003d2b02409001bb7101906dc16b924,
0x313e739d32341e000f13d00e2564205417002358c2368c527024020240000643015636559467134,
0x50422001340502b631c13594d665980757b05c1e3e9741153f368185041e0015c255715e97f04827,
0x64e0b0741751d7b0cdbd7052435822570955c57a5fc27031ce235d974d3e078003e9741153f36818,
0x3400638f95359064c277388d324d64f92c2161a8ec37708d851c8c694131e424001270798e53590,
0x90005ed5c1cd715e97f5f80c034244d014631c18114d66598048274f9ce74c858ec443608c101a5,
0x76d400a0004d014631c1534456650409d724bc0c3683275ddb500250000190c030159503d906614d,
0x75d3e4bcc43dc2c364eb1109d87a04150410701c0007816dae0b000631934d43509d723680c0c9d7,
0x66414095c109d720ac19044457140c358e607032368d93ad2f5689d3de041045578425001db50018,
0x7054839819115c504c2c1f5aa3647a094000101709404000045b004001d021c1d5798a3e8285358e,
0x7700c02800114eb0709d0300a811e70200800021256373e8824d541630185354e5618e3dcca0502b,
0x20004d43536812001340518c7054d0641171412570fa11408368e65382b410080017a04812001db,
0x655936654d070003dcf8529ae12c120000a500184f8e0324086394d63193048fa0a57a09dd97388d,
0x20250200000a3e0a23f69017008008d6308da3149c0202c020023e07e3f68c170a0000064300c05,
0x297f5795c5c57a5000c3b13e09dca7648d02000084958dc2270414059ae6382608c338654705c00,
0x20008fa3f010080495001000690080741e5ee37035745623806140020005780d034000217b05d74,
0x398120017a09dd97388d034005d17f5717a03027729d92340c001504014a6b81b059c56f478490e6,
0x8048d63649c0b025a308408029400613e380c9030126f414059ae6382608c33865470080049125,
0x581675b64300c0558d95018028d6308da3149c07010000056059d6d90c03015636540603c100901c,
0x5342a82d4702000074073e12f631346390649c2a82d4701c004d43a630e65352f639040ac0700001,
0x818c32443204133c14702c00639043d9346303651c130280049c08638140adc1398197151802400,
0x140adc1398197151802000368d93ad19695aa01db2574fa02d27024082618e11c1401c000294d,
0x12dae0985b40d4704e1910c23704d4065c546009001270218e5360b51c336f5c149019714e646008,
0x59d6d90c03015636540603c10090020111b01c1f020096314d6380a051c1350197151801c004d106,
0x70020123e8fc073c4f403a4205638500184f8c90340807c1d389584fc6b02000084296f00800001,
0x8654702400270983ae042740a0006b6c89c3e21c5380900001581675b64300c0558d950180f04024,
0x15e1cccf32056522080c01a028004d0140ad8c704d60440957873320c5028f85383006a0847225,
0x123e8fc073c4f403a42054088dd2707c1d0258e5358c82d470cdbd70524046254700a6ca2e27009,
0x3c4088dd270254d82d470cdbd70524044e68951c028000056059d6d90c03015636540603c1009002,
0x10073c4088dc090298e0502b704e60451c8961951c010000159e4300c0558d950180f0400201007,
0x159e4300c0558d950180f04002
]

private def chunks_7 : List Nat := List.flatten [ch_7_0, ch_7_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_7_ok :
    checkRef 4 10 1023 31 682 60 0x8000000000006d000000000005fe0000000000016c00080080000002002000000080000000000004000004400006000002000040000000000000404040020600040040000400000000000058800291010182007c40000000000000000000000000000000008000000080000000000000000008000000000000008000000080404020000040080200000200008000001000008000400000000204520000003400000000000000000040044020400200d40008030400580400000000400000000010400410000000000000010000000002200002000002000003002122003080084008000000000020200000235a8d28004904812024d0000000000808008a4a4082482096062226d96a0000000800882000100904a0323126eb5015203b49601120004000022222a81041041043333333b3800400410533332b3bb800100004122a2a22a2808880810010400012412410411433a32377000040044820000900804028a0002082492519d5d9d9519c00000000000000000040040040000000000000000000000000000000000000001000000000400000000000001049018008001001051450001041141051059313333301310810111102020000020000000000331b31333b00180000081313b3130021202000a033231020032120b3333312233320322110010001338000600a75ccefe8ff9090f
      ((0, Nat.shiftLeft 1 126) :: F_1) chunks_7 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 123 (fun hT_123_0 => (split_var 131 (fun hT_131_0 => (split_var 129 (fun hT_129_0 => checkRef_sound leaf_0_ok a hT_129_0) (fun hF_129_1 => checkRef_sound leaf_1_ok a hF_129_1) hT_131_0)) (fun hF_131_2 => (split_var 130 (fun hT_130_2 => checkRef_sound leaf_2_ok a hT_130_2) (fun hF_130_3 => checkRef_sound leaf_3_ok a hF_130_3) hF_131_2)) hT_123_0)) (fun hF_123_4 => (split_var 122 (fun hT_122_4 => checkRef_sound leaf_4_ok a hT_122_4) (fun hF_122_5 => checkRef_sound leaf_5_ok a hF_122_5) hF_123_4)) hF)

private theorem refute_cube_1 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_1, validCl a cl) : False :=
  (split_var 126 (fun hT_126_6 => checkRef_sound leaf_6_ok a hT_126_6) (fun hF_126_7 => checkRef_sound leaf_7_ok a hF_126_7) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_1 a) hF
  cases hc
