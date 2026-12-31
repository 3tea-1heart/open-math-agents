import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H3.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H3
-- Credit: Original cube-split baseF/transfer framework from RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc

private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)

private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)

private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)

private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]

private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'

private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')

private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g : List (List Nat) := [[0,1,2,3,4,5,6,7], [0,7,6,5,4,3,2,1], [1,0,7,6,5,4,3,2], [1,2,3,4,5,6,7,0], [2,1,0,7,6,5,4,3], [2,3,4,5,6,7,0,1], [3,2,1,0,7,6,5,4], [3,4,5,6,7,0,1,2], [4,3,2,1,0,7,6,5], [4,5,6,7,0,1,2,3], [5,4,3,2,1,0,7,6], [5,6,7,0,1,2,3,4], [6,5,4,3,2,1,0,7], [6,7,0,1,2,3,4,5], [7,0,1,2,3,4,5,6], [7,6,5,4,3,2,1,0]]
private def autsG_g : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12], [2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9], [3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11], [4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14], [5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13], [6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10], [7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]]
private def specs_g : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (2,0,12), (3,0,12), (4,0,12), (5,0,12), (6,0,12), (7,0,12), (8,0,12), (9,0,12), (10,0,12), (11,0,12), (12,0,12), (13,0,12), (14,0,12), (15,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12)]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 8 59186376 ++ symClausesAux 8 autsL_g autsG_g specs_g (8 * 16)

private theorem unitT (a : Nat → Bool) (v : Nat) (h : a v = true) : validCl a (2 ^ v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨Nat.testBit_two_pow_self, h⟩⟩

private theorem unitF (a : Nat → Bool) (v : Nat) (h : a v = false) : validCl a (0, 2 ^ v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨Nat.testBit_two_pow_self, h⟩⟩

private theorem cons_ok (a : Nat → Bool) (c : Nat × Nat) (L : List (Nat × Nat)) (hc : validCl a c)
    (hL : ∀ cl ∈ L, validCl a cl) : ∀ cl ∈ c :: L, validCl a cl := by
  intro cl hcl
  rcases List.mem_cons.mp hcl with rfl | h
  · exact hc
  · exact hL cl h

private def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false

private theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h; dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private theorem transfer (L1 L2 : List (Nat × Nat)) (h : eqCl L1 L2 = true) (a : Nat → Bool)
    (H : ∀ cl ∈ L1, validCl a cl) : ∀ cl ∈ L2, validCl a cl := by
  have e := eqCl_sound L1 L2 h
  subst e
  exact H

private def cube0 : List (Nat × Nat) := [(2 ^ 64, 0), (0, 2 ^ 80), (0, 2 ^ 96), (0, 2 ^ 32), (2 ^ 16, 0), (0, 2 ^ 112), (2 ^ 0, 0)]
private def cube1 : List (Nat × Nat) := [(2 ^ 17, 0), (2 ^ 1, 0), (2 ^ 64, 0), (0, 2 ^ 80), (0, 2 ^ 96), (0, 2 ^ 32), (2 ^ 16, 0), (0, 2 ^ 112), (2 ^ 0, 0)]
private def cube2 : List (Nat × Nat) := [(0, 2 ^ 17), (2 ^ 1, 0), (2 ^ 64, 0), (0, 2 ^ 80), (0, 2 ^ 96), (0, 2 ^ 32), (2 ^ 16, 0), (0, 2 ^ 112), (2 ^ 0, 0)]
private def cube3 : List (Nat × Nat) := [(2 ^ 17, 0), (0, 2 ^ 1), (2 ^ 64, 0), (0, 2 ^ 80), (0, 2 ^ 96), (0, 2 ^ 32), (2 ^ 16, 0), (0, 2 ^ 112), (2 ^ 0, 0)]
private def cube4 : List (Nat × Nat) := [(0, 2 ^ 17), (0, 2 ^ 1), (2 ^ 64, 0), (0, 2 ^ 80), (0, 2 ^ 96), (0, 2 ^ 32), (2 ^ 16, 0), (0, 2 ^ 112), (2 ^ 0, 0)]

def H1 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

def H2 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube2, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

def H3 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube3, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

def H4 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube4, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 a hF0 hU0
  have hF : ∀ cl ∈ baseF, validCl a cl := transfer _ baseF (by decide +kernel) a hF0
  have hU : ∀ cl ∈ cube0, validCl a cl := transfer _ cube0 (by decide +kernel) a hU0
  cases e1 : a 1 with
  | true =>
    cases e2 : a 17 with
    | true =>
      exact h1 a hF (cons_ok a (2 ^ 17, 0) _ (unitT a 17 e2) (cons_ok a (2 ^ 1, 0) _ (unitT a 1 e1) hU))
    | false =>
      exact h2 a hF (cons_ok a (0, 2 ^ 17) _ (unitF a 17 e2) (cons_ok a (2 ^ 1, 0) _ (unitT a 1 e1) hU))
  | false =>
    cases e2 : a 17 with
    | true =>
      exact h3 a hF (cons_ok a (2 ^ 17, 0) _ (unitT a 17 e2) (cons_ok a (0, 2 ^ 1) _ (unitF a 1 e1) hU))
    | false =>
      exact h4 a hF (cons_ok a (0, 2 ^ 17) _ (unitF a 17 e2) (cons_ok a (0, 2 ^ 1) _ (unitF a 1 e1) hU))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1
