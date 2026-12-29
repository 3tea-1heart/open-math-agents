import OMAReductions.R_Erdos556_erdos_556_R3_H3_R1

/-
本文件改编自 vinnor 编写并发布的三色圈 Ramsey 数上界 Lean 证明。
https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
MIT License

Copyright (c) 2026 vinnor

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- Foundation
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- CoreMax
section
namespace Erdos556.Core

abbrev Mask (m : Nat) := Fin m → Bool

variable {m : Nat}

def join (S T : Mask m) : Mask m := fun i => S i || T i

def Apart (S T : Mask m) : Prop := ∀ i, S i = true → T i = false

def size (S : Mask m) : Nat := (List.finRange m).countP S

def edges (c : Coloring m) (r : Color) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => (i, j)).filter
      fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)

def inside (S : Mask m) (p : Fin m × Fin m) : Bool := S p.1 && S p.2

def across (S T : Mask m) (p : Fin m × Fin m) : Bool :=
  (S p.1 && T p.2) || (T p.1 && S p.2)

def e (c : Coloring m) (r : Color) (S : Mask m) : Nat :=
  (edges c r).countP (inside S)

def cut (c : Coloring m) (r : Color) (S T : Mask m) : Nat :=
  (edges c r).countP (across S T)

def phi (c : Coloring m) (r : Color) (k : Nat) (S : Mask m) : Int :=
  (e c r S : Int) - (↑(k * size S) : Int)

def Bip (c : Coloring m) (r : Color) (S : Mask m) : Prop :=
  ∃ side : Mask m, ∀ i j, i ≠ j → S i = true → S j = true →
    c.color i j = r → side i ≠ side j

structure Optimal (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (B : Mask m) : Prop where
  ok : P B
  best : ∀ X, P X → phi c r k X ≤ phi c r k B
  least : ∀ X, P X → phi c r k X = phi c r k B → size B ≤ size X
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem size_join {S T : Mask m} (h : Apart S T) :
    size (join S T) = size S + size T := by
  unfold size
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have point : (if join S T i then 1 else 0 : Nat) =
        (if S i then 1 else 0) + (if T i then 1 else 0) := by
      have ni := h i
      unfold join
      cases hs : S i <;> cases ht : T i <;> simp_all
    simp only [List.countP_cons, point]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem split_indicator {S T : Mask m} (h : Apart S T) (p : Fin m × Fin m) :
    (if inside (join S T) p then 1 else 0 : Nat) =
      (if inside S p then 1 else 0) + (if inside T p then 1 else 0) +
      (if across S T p then 1 else 0) := by
  have ha := h p.1
  have hb := h p.2
  unfold inside join across
  cases sa : S p.1 <;> cases sb : S p.2 <;>
    cases ta : T p.1 <;> cases tb : T p.2 <;> simp_all
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem e_join (c : Coloring m) (r : Color) {S T : Mask m} (h : Apart S T) :
    e c r (join S T) = e c r S + e c r T + cut c r S T := by
  unfold e cut
  induction edges c r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, split_indicator h p]
    omega

variable {c : Coloring m} {r : Color} {k : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem gain {A X : Mask m} (h : Apart A X) :
    phi c r k (join A X) = phi c r k A + ↑(e c r X + cut c r A X) - ↑(k * size X) := by
  unfold phi
  rw [size_join h, Nat.mul_add, e_join c r h]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extension {P : Mask m → Prop} {B X : Mask m}
    (opt : Optimal c r k P B) (h : Apart B X) (ok : P (join B X)) :
    e c r X + cut c r B X ≤ k * size X := by
  have cmp := opt.best _ ok
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem strict_of_smaller {P : Mask m → Prop} {B A : Mask m}
    (opt : Optimal c r k P B) (ok : P A) (sm : size A < size B) :
    phi c r k A < phi c r k B := by
  have le := opt.best _ ok
  have ne : phi c r k A ≠ phi c r k B := fun eq => Nat.not_le_of_gt sm (opt.least _ ok eq)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_deletion {A X : Mask m} (opt : Optimal c r k (Bip c r) (join A X))
    (h : Apart A X) (pos : 0 < size X) :
    k * size X < e c r X + cut c r A X := by
  have ok : Bip c r A := by
    obtain ⟨side, good⟩ := opt.ok
    refine ⟨side, fun i j ne ai aj col => good i j ne ?_ ?_ col⟩
    · simp [join, ai]
    · simp [join, aj]
  have cmp := strict_of_smaller opt ok (by rw [size_join h]; omega)
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem minimum {α : Type} (P : α → Prop) (rank : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rank y ≤ rank z := by
  generalize heq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, P y ∧ rank y < rank x
    · obtain ⟨y, hy, lt⟩ := h
      exact ih (rank y) (by omega) y hy rfl
    · refine ⟨x, hx, fun z hz => Nat.le_of_not_gt ?_⟩
      exact fun lt => h ⟨z, hz, lt⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem optimize (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (x : Mask m) (hx : P x) :
    ∃ B, Optimal c r k P B := by
  let gap := fun S => (edges c r).length - e c r S + k * size S
  have relate (S : Mask m) : (gap S : Int) + phi c r k S = ↑(edges c r).length := by
    have bound : e c r S ≤ (edges c r).length := List.countP_le_length
    unfold gap phi
    omega
  obtain ⟨Y, hy, low⟩ := minimum P gap x hx
  obtain ⟨B, ⟨hb, eq⟩, small⟩ :=
    minimum (fun S => P S ∧ gap S = gap Y) size Y ⟨hy, rfl⟩
  have rb := relate B
  refine ⟨B, hb, ?_, ?_⟩
  · intro X ok
    have rx := relate X
    have cmp := low X ok
    omega
  · intro X ok tie
    have rx := relate X
    exact small X ⟨ok, by omega⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_core (c : Coloring m) (r : Color) (k : Nat) :
    ∃ B, Optimal c r k (Bip c r) B ∧ (0 < size B → k * size B < e c r B) := by
  let Z : Mask m := fun _ => false
  have ok : Bip c r Z := ⟨Z, fun _ _ _ h => Bool.noConfusion h⟩
  obtain ⟨B, opt⟩ := optimize c r k (Bip c r) Z ok
  refine ⟨B, opt, fun pos => ?_⟩
  have sz : size Z = 0 := List.countP_eq_zero.mpr (by simp [Z])
  have ez : e c r Z = 0 := List.countP_eq_zero.mpr (by simp [inside, Z])
  have cmp := strict_of_smaller opt ok (by omega)
  unfold phi at cmp
  rw [sz, ez, Nat.mul_zero] at cmp
  omega

end Erdos556.Core
end
namespace Erdos556.FiveDisjoint

abbrev I := Fin 9
abbrev Edge := I → I → Bool

def legalPair (x y : I) : Prop :=
  (x.val + 1) % 9 ≠ y.val ∧ (y.val + 1) % 9 ≠ x.val

def valid (a b c d f : I) : Prop :=
  [a,b,c,d,f].Nodup ∧ legalPair a b ∧ legalPair b c ∧
    legalPair c d ∧ legalPair d f ∧ legalPair f a

instance (x y : I) : Decidable (legalPair x y) := by
  unfold legalPair
  infer_instance

instance (a b c d f : I) : Decidable (valid a b c d f) := by
  unfold valid
  infer_instance

private def Win (e : Edge) : Prop :=
  ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧
    e a b = e c d ∧ e a b = e d f ∧ e a b = e f a


theorem boolCycle [Fact OMA.R_Erdos556_erdos_556_R3_H3_R1.H1] (e : Edge) (s : ∀ i j, e i j = e j i) : Win e :=
  (Fact.out : OMA.R_Erdos556_erdos_556_R3_H3_R1.H1) e s
end Erdos556.FiveDisjoint
section
variable [chordFact : Fact OMA.R_Erdos556_erdos_556_R3_H3_R1.H1]
include chordFact

-- FiveSide
section
namespace Erdos556.Five
def bit (r x : Color) : Bool := decide (x.val = (r.val + 1) % 3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bit_inj : ∀ (r x y : Color), x ≠ r → y ≠ r → bit r x = bit r y → x = y := by
  decide

abbrev I := FiveDisjoint.I
abbrev Edge := FiveDisjoint.Edge
abbrev valid := FiveDisjoint.valid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem boolCycle (e : Edge) (s : ∀ x y, e x y = e y x) :
    ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧ e a b = e c d ∧
      e a b = e d f ∧ e a b = e f a :=
  FiveDisjoint.boolCycle e s

end Erdos556.Five
end

-- Seven
section
namespace Erdos556.Seven
abbrev I := Fin 10
abbrev Edge := I → I → Bool

def ordered (e : Edge) (a b : I) := if a.val ≤ b.val then e a b else e b a
def Avoid (e : Edge) : Prop :=
  ∀ (a b c d f g h : I) (r : Bool), [a,b,c,d,f,g,h].Nodup →
    ordered e a b = r → ordered e b c = r → ordered e c d = r → ordered e d f = r →
    ordered e f g = r → ordered e g h = r → ordered e h a = r → False
def ban (row : Fin 5 → Bool) (k : Bool) : Prop :=
  ∀ (a b c : Fin 5), [a,b,c].Nodup → row a = k → row b = k → row c = k → False
def row (e : Edge) (x : I) (a : Fin 5) := e (Fin.castAdd 5 a) x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem splitEdge (b k : Bool) (yes : b = k → False)
    (no : b = (!k) → False) : False := by
  cases b <;> cases k <;> first | exact yes rfl | exact no rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cert_pos (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (r7 : ban (row e 7) k)
    (r8 : ban (row e 8) k)
    (r9 : ban (row e 9) k)
 : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 0 1 2 3 4 6 k (by decide) h5 h1 h10 h18 h25 h32 h36)
  (fun h36 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 0 4 6 1 2 3 k (by decide) h5 h4 h32 h14 h10 h18 h26)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 5 2 3 4 k (by decide) h14 h1 h5 h20 h18 h25 h32)
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h14 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 7 1 2 k (by decide) h5 h4 h25 h28 h15 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 1 0 4 6 2 3 k (by decide) h15 h1 h4 h32 h21 h18 h28)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 8 1 2 3 4 k (by decide) h6 h8 h16 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 7) k
  (fun h22 => avoid 8 0 4 3 2 7 1 k (by decide) h8 h4 h25 h18 h22 h15 h16)
  (fun h22 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h29 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 5) k
  (fun h20 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h7 => avoid 5 3 8 2 7 0 6 (!k) (by decide) h26 h29 h23 h22 h7 h6 h36)))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31))))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))))
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 1 2 3 4 0 6 k (by decide) h16 h10 h18 h25 h4 h6 h41)
  (fun h41 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => avoid 6 1 5 3 7 0 8 (!k) (by decide) h14 h13 h26 h28 h7 h8 h41))
  (fun h27 => avoid 5 1 6 3 7 0 8 (!k) (by decide) h13 h14 h27 h28 h7 h8 h38)))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h29 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h26 h28 h22 h23 h8 h6 h36)))
  (fun h13 => avoid 5 1 6 0 8 3 7 (!k) (by decide) h13 h14 h6 h8 h29 h28 h37))))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))))
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 7 8) k
  (fun h43 => avoid 7 1 2 3 4 0 8 k (by decide) h15 h10 h18 h25 h4 h8 h43)
  (fun h43 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31))
  (fun h26 => avoid 7 3 5 2 6 1 8 (!k) (by decide) h28 h26 h20 h21 h14 h16 h43)))
  (fun h8 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h20 h21 h14 h16 h8 h7 h37))))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h30 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 1 2 3 4 0 6 k (by decide) h15 h10 h18 h25 h4 h6 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 0 9 1 2 3 4 k (by decide) h6 h9 h17 h10 h18 h25 h32)
  (fun h9 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => avoid 6 1 5 3 9 0 7 (!k) (by decide) h14 h13 h26 h30 h9 h7 h40))
  (fun h27 => avoid 5 1 6 3 9 0 7 (!k) (by decide) h13 h14 h27 h30 h9 h7 h37))))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h33 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h31 h33 h28 h29 h16 h14 h36)))
  (fun h7 => avoid 5 3 7 0 6 1 8 (!k) (by decide) h26 h28 h7 h6 h14 h16 h38)))
  (fun h34 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h14 h16 h34 h31 h26 h28 h40)))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h17 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h21 => splitEdge (e 4 7) k
  (fun h33 => avoid 5 0 4 7 1 2 3 k (by decide) h5 h4 h33 h15 h10 h18 h26)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 1 2 3 4 0 6 k (by decide) h15 h10 h18 h25 h4 h6 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 3 4 0 1 2 8 k (by decide) h26 h25 h4 h1 h10 h23 h38)
  (fun h38 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 1 0 4 3 8 2 k (by decide) h15 h1 h4 h25 h29 h23 h22)
  (fun h22 => avoid 5 4 7 2 6 1 8 (!k) (by decide) h31 h33 h22 h21 h14 h16 h38)))
  (fun h23 => avoid 6 2 8 1 5 4 7 (!k) (by decide) h21 h23 h16 h13 h31 h33 h40))
  (fun h29 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h31 h33 h28 h29 h16 h14 h36)))))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 2 3 4 0 1 5 k (by decide) h23 h18 h25 h4 h1 h13 h38)
  (fun h38 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => avoid 5 6 7 3 8 1 9 (!k) (by decide) h36 h40 h28 h29 h16 h17 h39))
  (fun h34 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h14 h16 h34 h31 h26 h28 h40))))
  (fun h21 => avoid 5 3 7 2 6 1 8 (!k) (by decide) h26 h28 h22 h21 h14 h16 h38))
  (fun h7 => avoid 5 3 7 0 6 1 8 (!k) (by decide) h26 h28 h7 h6 h14 h16 h38)))
  (fun h24 => avoid 5 3 7 2 9 1 6 (!k) (by decide) h26 h28 h22 h24 h17 h14 h36))
  (fun h23 => avoid 5 3 7 2 8 1 6 (!k) (by decide) h26 h28 h22 h23 h16 h14 h36))))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 0 1 2 3 4 6 k (by decide) h9 h1 h10 h18 h25 h32 h42)
  (fun h42 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 8 3 4 k (by decide) h21 h10 h1 h8 h29 h25 h32)
  (fun h21 => r6 1 2 3 (by decide) h14 h21 h27))
  (fun h29 => avoid 5 6 9 1 8 3 7 (!k) (by decide) h36 h42 h17 h16 h29 h28 h37)))
  (fun h9 => avoid 5 3 7 0 9 1 6 (!k) (by decide) h26 h28 h7 h9 h17 h14 h36))
  (fun h8 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h26 h28 h7 h8 h16 h14 h36)))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))))))
  (fun h15 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31))))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h26 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 4 0 1 2 3 8 k (by decide) h32 h4 h1 h10 h18 h29 h41)
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h16 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 4 0 1 2 3 9 k (by decide) h32 h4 h1 h10 h18 h30 h42)
  (fun h42 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 4 5) k
  (fun h31 => avoid 9 3 2 1 0 5 4 k (by decide) h30 h18 h10 h1 h5 h31 h35)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 9 3 2 1 0 6 4 k (by decide) h30 h18 h10 h1 h6 h32 h35)
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 5 1 2 3 4 k (by decide) h9 h5 h13 h10 h18 h25 h35)
  (fun h9 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h8 => avoid 5 6 7 1 8 0 9 (!k) (by decide) h36 h40 h15 h16 h8 h9 h39)))
  (fun h34 => avoid 5 4 8 1 6 0 9 (!k) (by decide) h31 h34 h16 h14 h6 h9 h39))
  (fun h28 => avoid 5 3 7 1 6 0 9 (!k) (by decide) h26 h28 h15 h14 h6 h9 h39)))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 5 4 k (by decide) h29 h18 h10 h1 h5 h31 h34)
  (fun h34 => avoid 5 6 9 4 8 1 7 (!k) (by decide) h36 h42 h35 h34 h16 h15 h37)))
  (fun h33 => avoid 5 6 8 1 7 4 9 (!k) (by decide) h36 h41 h16 h15 h33 h35 h39)))
  (fun h31 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 3 4 0 1 2 5 k (by decide) h28 h25 h4 h1 h10 h20 h37)
  (fun h37 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h39 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 0 1 2 3 4 8 k (by decide) h9 h1 h10 h18 h25 h34 h45)
  (fun h45 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h27 => avoid 8 1 6 3 5 4 9 (!k) (by decide) h16 h14 h27 h26 h31 h35 h45)))
  (fun h34 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h9 => avoid 5 4 9 0 6 1 7 (!k) (by decide) h31 h35 h9 h6 h14 h15 h37)))
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h28 => avoid 6 1 7 3 5 4 9 (!k) (by decide) h14 h15 h28 h26 h31 h35 h42)))))
  (fun h30 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 4 6 3 k (by decide) h23 h10 h1 h4 h32 h27 h29)
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 3 4 0 1 2 9 k (by decide) h27 h25 h4 h1 h10 h24 h42)
  (fun h42 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 3 4 0 1 2 5 k (by decide) h29 h25 h4 h1 h10 h20 h38)
  (fun h38 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h21 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h13 => avoid 6 2 8 1 5 3 9 (!k) (by decide) h21 h23 h16 h13 h26 h30 h42))
  (fun h17 => avoid 5 3 9 1 8 2 6 (!k) (by decide) h26 h30 h17 h16 h23 h21 h36)))
  (fun h28 => avoid 5 6 9 3 7 1 8 (!k) (by decide) h36 h42 h30 h28 h15 h16 h38)))
  (fun h20 => avoid 6 1 8 2 5 3 9 (!k) (by decide) h14 h16 h23 h20 h26 h30 h42))
  (fun h33 => avoid 6 1 7 4 5 3 9 (!k) (by decide) h14 h15 h33 h31 h26 h30 h42)))
  (fun h24 => avoid 5 3 9 2 8 1 6 (!k) (by decide) h26 h30 h24 h23 h16 h14 h36))))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 6 4 k (by decide) h29 h18 h10 h1 h6 h32 h34)
  (fun h34 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 4 0 1 2 3 8 k (by decide) h31 h4 h1 h10 h18 h29 h38)
  (fun h38 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => avoid 5 6 8 1 7 3 9 (!k) (by decide) h36 h41 h16 h15 h28 h30 h39))
  (fun h33 => avoid 5 3 6 1 7 4 8 (!k) (by decide) h26 h27 h14 h15 h33 h34 h38)))
  (fun h31 => avoid 5 4 8 1 6 3 9 (!k) (by decide) h31 h34 h16 h14 h27 h30 h39)))
  (fun h35 => avoid 5 1 8 4 9 3 6 (!k) (by decide) h13 h16 h34 h35 h30 h27 h36))))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h17 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 2 1 0 4 6 3 k (by decide) h24 h10 h1 h4 h32 h27 h30)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h21 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h13 => avoid 6 2 9 1 5 3 8 (!k) (by decide) h21 h24 h17 h13 h26 h29 h41))
  (fun h16 => avoid 5 3 8 1 9 2 6 (!k) (by decide) h26 h29 h16 h17 h24 h21 h36)))
  (fun h28 => avoid 5 6 8 3 7 1 9 (!k) (by decide) h36 h41 h29 h28 h15 h17 h39)))
  (fun h20 => avoid 6 1 9 2 5 3 8 (!k) (by decide) h14 h17 h24 h20 h26 h29 h41))
  (fun h33 => avoid 6 1 7 4 5 3 8 (!k) (by decide) h14 h15 h33 h31 h26 h29 h41)))
  (fun h23 => avoid 5 3 8 2 9 1 6 (!k) (by decide) h26 h29 h23 h24 h17 h14 h36))))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 3 2 1 0 6 4 k (by decide) h30 h18 h10 h1 h6 h32 h35)
  (fun h35 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h10 h18 h25 h34 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => avoid 5 6 8 3 7 1 9 (!k) (by decide) h36 h41 h29 h28 h15 h17 h39)))
  (fun h33 => avoid 5 3 6 1 7 4 9 (!k) (by decide) h26 h27 h14 h15 h33 h35 h39)))
  (fun h31 => avoid 5 4 9 1 6 3 8 (!k) (by decide) h31 h35 h17 h14 h27 h29 h38)))
  (fun h34 => avoid 5 3 8 4 9 1 6 (!k) (by decide) h26 h29 h34 h35 h17 h14 h36)))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h30 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 0 9 1 2 3 4 k (by decide) h5 h9 h17 h10 h18 h25 h31)
  (fun h17 => avoid 5 6 7 1 9 3 8 (!k) (by decide) h36 h40 h15 h17 h30 h29 h38)))
  (fun h9 => avoid 5 1 6 3 9 0 8 (!k) (by decide) h13 h14 h27 h30 h9 h8 h38))
  (fun h7 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h13 h15 h7 h8 h29 h27 h36))))
  (fun h16 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h35 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h33 => avoid 5 1 7 4 9 3 6 (!k) (by decide) h13 h15 h33 h35 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 1 8 3 9 (!k) (by decide) h36 h40 h15 h16 h29 h30 h39)))
  (fun h28 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h33 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 1 0 5 2 3 4 k (by decide) h17 h1 h5 h20 h18 h25 h35)
  (fun h35 => avoid 5 1 7 4 9 3 6 (!k) (by decide) h13 h15 h33 h35 h30 h27 h36)))
  (fun h40 => avoid 5 6 7 1 8 3 9 (!k) (by decide) h36 h40 h15 h16 h29 h30 h39)))
  (fun h17 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h35 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => avoid 5 6 7 1 9 3 8 (!k) (by decide) h36 h40 h15 h17 h30 h29 h38))
  (fun h34 => avoid 5 1 8 4 9 3 6 (!k) (by decide) h13 h16 h34 h35 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 1 8 3 9 (!k) (by decide) h36 h40 h15 h16 h29 h30 h39)))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h10 h18 h25 h32 h41)
  (fun h41 => avoid 5 6 8 1 7 3 9 (!k) (by decide) h36 h41 h16 h15 h28 h30 h39)))
  (fun h9 => avoid 5 1 7 0 9 3 6 (!k) (by decide) h13 h15 h7 h9 h30 h27 h36))
  (fun h8 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h13 h15 h7 h8 h29 h27 h36))))))
  (fun h21 => r6 1 2 3 (by decide) h14 h21 h27))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27)))
  (fun h31 => r5 1 3 4 (by decide) h13 h26 h31))
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))))))))
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 1 2 3 4 0 5 k (by decide) h14 h10 h18 h25 h4 h5 h36)
  (fun h36 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 5) k
  (fun h26 => avoid 8 2 1 0 5 3 4 k (by decide) h23 h10 h1 h5 h26 h25 h34)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h15 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h22 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h31 => avoid 6 4 5 1 7 2 8 (!k) (by decide) h32 h31 h13 h15 h22 h23 h41)))))
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32))))
  (fun h7 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 5 2 3 4 k (by decide) h16 h1 h5 h20 h18 h25 h34)
  (fun h16 => avoid 6 4 5 1 8 0 7 (!k) (by decide) h32 h31 h13 h16 h8 h7 h40)))
  (fun h20 => avoid 6 4 5 2 8 0 7 (!k) (by decide) h32 h31 h20 h23 h8 h7 h40))
  (fun h21 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h31 h32 h21 h23 h8 h7 h37)))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 0 4 7 1 2 3 k (by decide) h5 h4 h33 h15 h10 h18 h26)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h15 => avoid 6 0 7 1 5 2 8 (!k) (by decide) h6 h7 h15 h13 h20 h23 h41))))
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))))
  (fun h33 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 3 5) k
  (fun h26 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h27 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h17 => avoid 5 3 6 4 7 1 9 (!k) (by decide) h26 h27 h32 h33 h15 h17 h39)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h22 => avoid 5 3 6 4 7 2 8 (!k) (by decide) h26 h27 h32 h33 h22 h23 h38))))
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h10 h18 h25 h34 h41)
  (fun h41 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 6 1 2 3 4 k (by decide) h9 h6 h14 h10 h18 h25 h35)
  (fun h9 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 0 5 2 3 4 k (by decide) h17 h1 h5 h20 h18 h25 h35)
  (fun h17 => avoid 6 4 5 1 9 0 8 (!k) (by decide) h32 h31 h13 h17 h9 h8 h41)))
  (fun h20 => avoid 6 4 5 2 9 0 8 (!k) (by decide) h32 h31 h20 h24 h9 h8 h41))
  (fun h21 => avoid 5 4 6 2 9 0 8 (!k) (by decide) h31 h32 h21 h24 h9 h8 h38))))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h31 => avoid 6 0 7 4 5 2 8 (!k) (by decide) h6 h7 h33 h31 h20 h23 h41)))
  (fun h15 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h32 h33 h15 h13 h20 h23 h41))))
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))))
  (fun h35 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 5 2 3 4 k (by decide) h16 h1 h5 h20 h18 h25 h34)
  (fun h16 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h13 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 2 3 4 0 1 6 k (by decide) h22 h18 h25 h4 h1 h14 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h17 => avoid 5 6 7 4 9 1 8 (!k) (by decide) h36 h40 h33 h35 h17 h16 h38)))
  (fun h24 => avoid 5 1 8 2 9 4 6 (!k) (by decide) h13 h16 h23 h24 h35 h32 h36))
  (fun h22 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h13 h16 h23 h22 h33 h32 h36)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => avoid 5 0 4 8 1 2 3 k (by decide) h5 h4 h34 h16 h10 h18 h26)
  (fun h16 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 8 4 k (by decide) h26 h18 h10 h1 h8 h34 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31))
  (fun h8 => avoid 5 1 8 0 6 4 7 (!k) (by decide) h13 h16 h8 h6 h32 h33 h37))))
  (fun h15 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h20 h23 h16 h15 h33 h32 h36))
  (fun h22 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h13 h16 h23 h22 h33 h32 h36)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 1 2 3 4 0 9 k (by decide) h14 h10 h18 h25 h4 h9 h42)
  (fun h42 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 7 2 3 4 k (by decide) h16 h1 h7 h22 h18 h25 h34)
  (fun h16 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h31 h33 h15 h16 h23 h21 h36)))
  (fun h22 => avoid 5 6 9 4 7 2 8 (!k) (by decide) h36 h42 h35 h33 h22 h23 h38)))
  (fun h9 => avoid 5 2 8 0 9 4 6 (!k) (by decide) h20 h23 h8 h9 h35 h32 h36))
  (fun h7 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h31 h33 h7 h8 h23 h21 h36))))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))))))
  (fun h34 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31))))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h20 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 2 3 4 0 1 6 k (by decide) h22 h18 h25 h4 h1 h14 h40)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 5) k
  (fun h26 => avoid 7 2 1 0 5 3 4 k (by decide) h22 h10 h1 h5 h26 h25 h33)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h27 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h33 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h6 => splitEdge (e 3 7) k
  (fun h28 => avoid 9 1 0 4 3 7 2 k (by decide) h17 h1 h4 h25 h28 h22 h24)
  (fun h28 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 4 9 1 2 3 k (by decide) h5 h4 h35 h17 h10 h18 h26)
  (fun h35 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => avoid 9 1 0 4 3 8 2 k (by decide) h17 h1 h4 h25 h29 h23 h24)
  (fun h23 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 3 6) k
  (fun h27 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h27 => avoid 5 2 8 4 7 3 6 (!k) (by decide) h20 h23 h34 h33 h28 h27 h36))
  (fun h7 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h20 h23 h34 h33 h7 h6 h36)))
  (fun h29 => avoid 5 6 7 3 8 4 9 (!k) (by decide) h36 h40 h28 h29 h34 h35 h39)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))))))
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h15 => avoid 5 6 9 1 7 4 8 (!k) (by decide) h36 h42 h17 h15 h33 h34 h38)))
  (fun h16 => avoid 5 6 7 4 8 1 9 (!k) (by decide) h36 h40 h33 h34 h16 h17 h39)))
  (fun h13 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h39 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 2 3 4 0 1 8 k (by decide) h24 h18 h25 h4 h1 h16 h45)
  (fun h45 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h7 => avoid 5 1 9 4 7 0 6 (!k) (by decide) h13 h17 h35 h33 h7 h6 h36))))
  (fun h15 => avoid 5 6 8 4 7 1 9 (!k) (by decide) h36 h41 h34 h33 h15 h17 h39))
  (fun h21 => avoid 8 4 6 2 5 1 9 (!k) (by decide) h34 h32 h21 h20 h13 h17 h45)))
  (fun h16 => avoid 5 6 7 4 8 1 9 (!k) (by decide) h36 h40 h33 h34 h16 h17 h39)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h23 => avoid 6 4 8 2 5 1 9 (!k) (by decide) h32 h34 h23 h20 h13 h17 h42)))))
  (fun h24 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 1 0 4 3 7 2 k (by decide) h14 h1 h4 h25 h28 h22 h21)
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 3 4 0 1 2 6 k (by decide) h30 h25 h4 h1 h10 h21 h42)
  (fun h42 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h7 => splitEdge (e 4 9) k
  (fun h35 => r9 0 3 4 (by decide) h9 h30 h35)
  (fun h35 => avoid 5 2 9 4 7 0 6 (!k) (by decide) h20 h24 h35 h33 h7 h6 h36)))
  (fun h9 => avoid 5 2 9 0 6 4 7 (!k) (by decide) h20 h24 h9 h6 h32 h33 h37))))
  (fun h15 => avoid 6 4 7 1 5 2 9 (!k) (by decide) h32 h33 h15 h13 h20 h24 h42)))
  (fun h30 => avoid 5 2 9 3 7 4 6 (!k) (by decide) h20 h24 h30 h28 h33 h32 h36))))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 2 3 4 0 1 5 k (by decide) h22 h18 h25 h4 h1 h13 h37)
  (fun h37 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 6 7 4 8 2 9 (!k) (by decide) h36 h40 h33 h34 h23 h24 h39))
  (fun h16 => avoid 5 2 6 4 8 1 7 (!k) (by decide) h20 h21 h32 h34 h16 h15 h37)))
  (fun h13 => avoid 5 1 7 4 6 2 9 (!k) (by decide) h13 h15 h33 h32 h21 h24 h39)))
  (fun h17 => avoid 5 4 7 1 9 2 6 (!k) (by decide) h31 h33 h15 h17 h24 h21 h36))))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 3 5) k
  (fun h26 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h27 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h35 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 9) k
  (fun h30 => avoid 6 1 0 4 3 9 2 k (by decide) h14 h1 h4 h25 h30 h24 h21)
  (fun h30 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h15 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h8 => splitEdge (e 4 7) k
  (fun h33 => r7 0 3 4 (by decide) h7 h28 h33)
  (fun h33 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h13 h15 h33 h34 h8 h6 h36))))
  (fun h7 => avoid 5 2 7 0 6 4 8 (!k) (by decide) h20 h22 h7 h6 h32 h34 h38)))
  (fun h23 => avoid 5 6 7 2 8 4 9 (!k) (by decide) h36 h40 h22 h23 h34 h35 h39)))
  (fun h17 => avoid 6 4 9 1 5 2 7 (!k) (by decide) h32 h35 h17 h13 h20 h22 h40)))
  (fun h16 => avoid 6 4 8 1 5 2 7 (!k) (by decide) h32 h34 h16 h13 h20 h22 h40)))
  (fun h28 => avoid 5 2 7 3 9 4 6 (!k) (by decide) h20 h22 h28 h30 h35 h32 h36))))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h17 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 1 2 3 4 0 6 k (by decide) h15 h10 h18 h25 h4 h6 h40)
  (fun h40 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 6 7 2 8 4 9 (!k) (by decide) h36 h40 h22 h23 h34 h35 h39)))
  (fun h16 => avoid 5 2 6 4 8 1 9 (!k) (by decide) h20 h21 h32 h34 h16 h17 h39)))
  (fun h13 => avoid 5 1 9 4 6 2 7 (!k) (by decide) h13 h17 h35 h32 h21 h22 h37)))
  (fun h15 => avoid 5 2 7 1 9 4 6 (!k) (by decide) h20 h22 h15 h17 h35 h32 h36)))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 4 7 1 2 3 k (by decide) h5 h4 h33 h15 h10 h18 h26)
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 4 9 1 2 3 k (by decide) h5 h4 h35 h17 h10 h18 h26)
  (fun h35 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38)))
  (fun h17 => avoid 5 4 6 2 9 1 7 (!k) (by decide) h31 h32 h21 h24 h17 h15 h37))
  (fun h16 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h20 h22 h15 h16 h34 h32 h36)))))
  (fun h33 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h9 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 5 1 2 k (by decide) h8 h4 h25 h26 h13 h10 h23)
  (fun h8 => avoid 5 4 8 0 9 2 6 (!k) (by decide) h31 h34 h8 h9 h24 h21 h36)))
  (fun h39 => avoid 5 6 8 4 7 2 9 (!k) (by decide) h36 h41 h34 h33 h22 h24 h39)))
  (fun h23 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 5 1 2 3 4 k (by decide) h9 h5 h13 h10 h18 h25 h35)
  (fun h9 => avoid 5 4 7 0 9 2 6 (!k) (by decide) h31 h33 h7 h9 h24 h21 h36)))
  (fun h40 => avoid 5 6 7 4 8 2 9 (!k) (by decide) h36 h40 h33 h34 h23 h24 h39)))
  (fun h35 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h9 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 1 2 3 4 0 8 k (by decide) h13 h10 h18 h25 h4 h8 h38)
  (fun h38 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38))
  (fun h8 => avoid 5 2 8 0 9 4 6 (!k) (by decide) h20 h23 h8 h9 h35 h32 h36)))
  (fun h39 => avoid 5 6 7 2 8 4 9 (!k) (by decide) h36 h40 h22 h23 h34 h35 h39)))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 1 2 3 4 0 8 k (by decide) h14 h10 h18 h25 h4 h8 h41)
  (fun h41 => avoid 5 6 8 2 7 4 9 (!k) (by decide) h36 h41 h23 h22 h33 h35 h39)))
  (fun h9 => avoid 5 2 7 0 9 4 6 (!k) (by decide) h20 h22 h7 h9 h35 h32 h36))
  (fun h8 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h20 h22 h7 h8 h34 h32 h36))))))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h26 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h13 => r5 1 2 4 (by decide) h13 h20 h31))))))))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 0 4 3 7 1 2 k (by decide) h6 h4 h25 h28 h15 h10 h21)
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 0 4 7 1 2 3 k (by decide) h6 h4 h33 h15 h10 h18 h27)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h22 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 6 3 4 k (by decide) h23 h10 h1 h6 h27 h25 h34)
  (fun h23 => avoid 5 1 6 4 7 2 8 (!k) (by decide) h13 h14 h32 h33 h22 h23 h38)))
  (fun h34 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h23 h29)
  (fun h8 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 1 0 4 3 5 2 k (by decide) h17 h1 h4 h25 h26 h20 h24)
  (fun h24 => avoid 5 1 6 4 7 2 9 (!k) (by decide) h13 h14 h32 h33 h22 h24 h39)))
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 0 9) k
  (fun h9 => r9 0 2 3 (by decide) h9 h24 h30)
  (fun h9 => avoid 5 4 8 0 9 1 6 (!k) (by decide) h31 h34 h8 h9 h17 h14 h36))
  (fun h30 => avoid 5 4 7 3 9 1 6 (!k) (by decide) h31 h33 h28 h30 h17 h14 h36))
  (fun h24 => avoid 5 4 7 2 9 1 6 (!k) (by decide) h31 h33 h22 h24 h17 h14 h36)))))
  (fun h26 => avoid 6 1 5 3 7 4 8 (!k) (by decide) h14 h13 h26 h28 h33 h34 h41)))
  (fun h20 => avoid 6 1 5 2 7 4 8 (!k) (by decide) h14 h13 h20 h22 h33 h34 h41)))
  (fun h29 => avoid 5 1 6 4 8 3 7 (!k) (by decide) h13 h14 h32 h34 h29 h28 h37))
  (fun h23 => avoid 5 1 6 4 8 2 7 (!k) (by decide) h13 h14 h32 h34 h23 h22 h37))))))))
  (fun h15 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 6 0 4 8 1 2 3 k (by decide) h6 h4 h34 h16 h10 h18 h27)
  (fun h16 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 6 3 4 k (by decide) h23 h10 h1 h6 h27 h25 h34)
  (fun h23 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 2 1 0 6 3 4 k (by decide) h22 h10 h1 h6 h27 h25 h33)
  (fun h22 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h26 h29 h23 h22 h15 h14 h36))
  (fun h33 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h26 h29 h16 h15 h33 h32 h36))))
  (fun h31 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h40 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => r7 0 2 3 (by decide) h7 h22 h28)
  (fun h7 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h24 => avoid 5 4 6 1 8 2 9 (!k) (by decide) h31 h32 h14 h16 h23 h24 h39)))
  (fun h35 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 3 9) k
  (fun h30 => r9 0 2 3 (by decide) h9 h24 h30)
  (fun h30 => avoid 5 1 8 3 9 4 6 (!k) (by decide) h13 h16 h29 h30 h35 h32 h36))
  (fun h24 => avoid 5 1 8 2 9 4 6 (!k) (by decide) h13 h16 h23 h24 h35 h32 h36))
  (fun h9 => avoid 5 1 7 0 9 4 6 (!k) (by decide) h13 h15 h7 h9 h35 h32 h36)))))
  (fun h26 => avoid 6 4 5 3 8 1 7 (!k) (by decide) h32 h31 h26 h29 h16 h15 h40)))
  (fun h20 => avoid 6 4 5 2 8 1 7 (!k) (by decide) h32 h31 h20 h23 h16 h15 h40)))
  (fun h28 => avoid 5 4 6 1 7 3 8 (!k) (by decide) h31 h32 h14 h15 h28 h29 h38))
  (fun h22 => avoid 5 4 6 1 7 2 8 (!k) (by decide) h31 h32 h14 h15 h22 h23 h38)))))))
  (fun h34 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 9 1 2 3 k (by decide) h6 h4 h35 h17 h10 h18 h27)
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => avoid 6 2 1 0 4 9 3 k (by decide) h21 h10 h1 h4 h35 h30 h27)
  (fun h30 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 3 4 0 1 2 6 k (by decide) h29 h25 h4 h1 h10 h21 h41)
  (fun h41 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 4 0 1 2 3 8 k (by decide) h35 h4 h1 h10 h18 h29 h45)
  (fun h45 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 3 4 0 1 2 6 k (by decide) h26 h25 h4 h1 h10 h21 h36)
  (fun h36 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h31 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h28 => avoid 5 4 6 1 9 3 7 (!k) (by decide) h31 h32 h14 h17 h30 h28 h37))))
  (fun h33 => avoid 5 6 8 4 7 1 9 (!k) (by decide) h36 h41 h34 h33 h15 h17 h39)))
  (fun h26 => avoid 8 4 6 1 5 3 9 (!k) (by decide) h34 h32 h14 h13 h26 h30 h45))))
  (fun h29 => avoid 5 1 6 4 8 3 9 (!k) (by decide) h13 h14 h32 h34 h29 h30 h39)))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 6 3 4 k (by decide) h20 h10 h1 h6 h27 h25 h31)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h29 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h17 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38)))
  (fun h30 => avoid 5 1 6 4 9 3 8 (!k) (by decide) h13 h14 h32 h35 h30 h29 h38))
  (fun h28 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h13 h15 h28 h29 h34 h32 h36))))
  (fun h16 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h24 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 2 1 0 5 3 4 k (by decide) h22 h10 h1 h5 h26 h25 h33)
  (fun h22 => avoid 5 1 7 2 9 4 6 (!k) (by decide) h13 h15 h22 h24 h35 h32 h36)))
  (fun h39 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h33 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 1 0 4 3 5 2 k (by decide) h17 h1 h4 h25 h26 h20 h24)
  (fun h24 => avoid 5 1 7 2 9 4 6 (!k) (by decide) h13 h15 h22 h24 h35 h32 h36)))
  (fun h40 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h17 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 3 4 0 1 2 8 k (by decide) h26 h25 h4 h1 h10 h23 h38)
  (fun h38 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))
  (fun h23 => avoid 5 1 8 2 9 4 6 (!k) (by decide) h13 h16 h23 h24 h35 h32 h36)))
  (fun h39 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => avoid 5 6 8 1 7 4 9 (!k) (by decide) h36 h41 h16 h15 h33 h35 h39)))
  (fun h24 => avoid 5 1 7 2 9 4 6 (!k) (by decide) h13 h15 h22 h24 h35 h32 h36))
  (fun h23 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h13 h15 h22 h23 h34 h32 h36))))))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))))))
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h5 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h14 => r6 1 2 3 (by decide) h14 h21 h27))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32)))
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 1 0 7 2 3 4 k (by decide) h13 h1 h7 h22 h18 h25 h31)
  (fun h22 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h16 => avoid 5 0 6 3 7 1 8 (!k) (by decide) h5 h6 h27 h28 h15 h16 h38)))
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h29 => splitEdge (e 4 8) k
  (fun h34 => r8 1 2 4 (by decide) h16 h23 h34)
  (fun h34 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h17 => avoid 5 0 6 3 7 1 9 (!k) (by decide) h5 h6 h27 h28 h15 h17 h39)))
  (fun h9 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 4 9) k
  (fun h35 => r9 1 2 4 (by decide) h17 h24 h35)
  (fun h35 => avoid 5 3 8 4 9 0 6 (!k) (by decide) h26 h29 h34 h35 h9 h6 h36))
  (fun h24 => avoid 5 3 7 2 9 0 6 (!k) (by decide) h26 h28 h22 h24 h9 h6 h36))
  (fun h17 => avoid 5 3 7 1 9 0 6 (!k) (by decide) h26 h28 h15 h17 h9 h6 h36)))))
  (fun h23 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h26 h28 h22 h23 h8 h6 h36))
  (fun h16 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h26 h28 h15 h16 h8 h6 h36))))))
  (fun h7 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 3 4 0 1 2 5 k (by decide) h29 h25 h4 h1 h10 h20 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 4 5 2 3 k (by decide) h16 h1 h4 h31 h20 h18 h29)
  (fun h16 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 4 7) k
  (fun h33 => r7 1 2 4 (by decide) h15 h22 h33)
  (fun h33 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 0 4 5 2 3 k (by decide) h17 h1 h4 h31 h20 h18 h30)
  (fun h17 => avoid 5 3 6 0 8 1 9 (!k) (by decide) h26 h27 h6 h8 h16 h17 h39)))
  (fun h30 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => r9 1 2 4 (by decide) h17 h24 h35)
  (fun h24 => avoid 5 0 8 2 9 3 6 (!k) (by decide) h5 h8 h23 h24 h30 h27 h36))
  (fun h17 => avoid 5 0 8 1 9 3 6 (!k) (by decide) h5 h8 h16 h17 h30 h27 h36))
  (fun h35 => avoid 5 0 7 4 9 3 6 (!k) (by decide) h5 h7 h33 h35 h30 h27 h36))))
  (fun h15 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h26 h28 h15 h16 h8 h6 h36))))
  (fun h22 => avoid 5 3 6 0 7 2 8 (!k) (by decide) h26 h27 h6 h7 h22 h23 h38)))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 1 0 4 3 9 2 k (by decide) h13 h1 h4 h25 h30 h24 h20)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => avoid 5 6 8 3 7 0 9 (!k) (by decide) h36 h41 h29 h28 h7 h9 h39)))
  (fun h22 => avoid 5 3 6 0 7 2 9 (!k) (by decide) h26 h27 h6 h7 h22 h24 h39))
  (fun h23 => avoid 5 3 8 2 9 0 6 (!k) (by decide) h26 h29 h23 h24 h9 h6 h36)))))
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h16 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h9 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38)))
  (fun h17 => avoid 5 0 6 3 9 1 8 (!k) (by decide) h5 h6 h27 h30 h17 h16 h38))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h15 h16 h29 h27 h36))))
  (fun h8 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h17 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 1 0 4 5 2 3 k (by decide) h15 h1 h4 h31 h20 h18 h28)
  (fun h15 => avoid 5 0 7 1 9 3 6 (!k) (by decide) h5 h7 h15 h17 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h28 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h17 => avoid 5 0 7 1 9 3 6 (!k) (by decide) h5 h7 h15 h17 h30 h27 h36)))
  (fun h40 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h9 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h17 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 2 3 4 0 1 8 k (by decide) h20 h18 h25 h4 h1 h16 h38)
  (fun h38 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38))
  (fun h16 => avoid 5 0 8 1 9 3 6 (!k) (by decide) h5 h8 h16 h17 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 2 3 4 0 1 8 k (by decide) h21 h18 h25 h4 h1 h16 h41)
  (fun h41 => avoid 5 6 8 0 7 3 9 (!k) (by decide) h36 h41 h8 h7 h28 h30 h39)))
  (fun h17 => avoid 5 0 7 1 9 3 6 (!k) (by decide) h5 h7 h15 h17 h30 h27 h36))
  (fun h16 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h15 h16 h29 h27 h36)))))))))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 2 3 4 0 1 5 k (by decide) h23 h18 h25 h4 h1 h13 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 6 1 2 k (by decide) h8 h4 h25 h27 h14 h10 h23)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 2 1 0 4 6 3 k (by decide) h23 h10 h1 h4 h32 h27 h29)
  (fun h29 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 2 3 4 0 1 5 k (by decide) h22 h18 h25 h4 h1 h13 h37)
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => avoid 5 3 8 4 7 0 6 (!k) (by decide) h26 h29 h34 h33 h7 h6 h36)))
  (fun h20 => avoid 5 2 6 0 8 4 7 (!k) (by decide) h20 h21 h6 h8 h34 h33 h37)))))
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 7 8) k
  (fun h43 => avoid 7 3 4 0 1 2 8 k (by decide) h28 h25 h4 h1 h10 h23 h43)
  (fun h43 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 4 0 1 2 3 5 k (by decide) h32 h4 h1 h10 h18 h26 h36)
  (fun h36 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 4 0 1 2 3 5 k (by decide) h33 h4 h1 h10 h18 h26 h37)
  (fun h37 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h20 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => r7 1 3 4 (by decide) h15 h28 h33)
  (fun h15 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 2 1 0 4 5 3 k (by decide) h24 h10 h1 h4 h31 h26 h30)
  (fun h30 => avoid 5 2 6 0 8 3 9 (!k) (by decide) h20 h21 h6 h8 h29 h30 h39)))
  (fun h24 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 4 9) k
  (fun h35 => r9 1 3 4 (by decide) h17 h30 h35)
  (fun h35 => avoid 5 0 8 4 9 2 6 (!k) (by decide) h5 h8 h34 h35 h24 h21 h36))
  (fun h30 => avoid 5 0 8 3 9 2 6 (!k) (by decide) h5 h8 h29 h30 h24 h21 h36))
  (fun h17 => avoid 5 0 7 1 9 2 6 (!k) (by decide) h5 h7 h15 h17 h24 h21 h36))))))
  (fun h31 => avoid 5 4 8 0 6 2 7 (!k) (by decide) h31 h34 h8 h6 h21 h22 h37))))
  (fun h26 => avoid 7 2 6 0 5 3 8 (!k) (by decide) h22 h21 h6 h5 h26 h29 h43)))
  (fun h33 => avoid 5 0 6 2 7 4 8 (!k) (by decide) h5 h6 h21 h22 h33 h34 h38))
  (fun h28 => avoid 5 0 6 2 7 3 8 (!k) (by decide) h5 h6 h21 h22 h28 h29 h38)))))))
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 2 3 4 0 1 5 k (by decide) h22 h18 h25 h4 h1 h13 h37)
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 2 1 0 4 6 3 k (by decide) h22 h10 h1 h4 h32 h27 h28)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 7 8) k
  (fun h43 => avoid 8 3 4 0 1 2 7 k (by decide) h29 h25 h4 h1 h10 h22 h43)
  (fun h43 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 4 0 1 2 3 5 k (by decide) h32 h4 h1 h10 h18 h26 h36)
  (fun h36 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 4 0 1 2 3 5 k (by decide) h34 h4 h1 h10 h18 h26 h38)
  (fun h38 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => r8 1 3 4 (by decide) h16 h29 h34)
  (fun h16 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 2 1 0 4 5 3 k (by decide) h24 h10 h1 h4 h31 h26 h30)
  (fun h30 => avoid 5 2 6 0 7 3 9 (!k) (by decide) h20 h21 h6 h7 h28 h30 h39)))
  (fun h24 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => r9 1 3 4 (by decide) h17 h30 h35)
  (fun h17 => avoid 5 0 8 1 9 2 6 (!k) (by decide) h5 h8 h16 h17 h24 h21 h36))
  (fun h35 => avoid 5 0 7 4 9 2 6 (!k) (by decide) h5 h7 h33 h35 h24 h21 h36))
  (fun h30 => avoid 5 0 7 3 9 2 6 (!k) (by decide) h5 h7 h28 h30 h24 h21 h36))))))
  (fun h31 => avoid 5 4 7 0 6 2 8 (!k) (by decide) h31 h33 h7 h6 h21 h23 h38))))
  (fun h26 => avoid 7 3 5 0 6 2 8 (!k) (by decide) h28 h26 h5 h6 h21 h23 h43)))
  (fun h29 => avoid 5 0 6 2 8 3 7 (!k) (by decide) h5 h6 h21 h23 h29 h28 h37)))
  (fun h34 => avoid 5 0 6 2 8 4 7 (!k) (by decide) h5 h6 h21 h23 h34 h33 h37)))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 6 1 2 k (by decide) h9 h4 h25 h27 h14 h10 h24)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h35 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => avoid 5 6 8 2 7 0 9 (!k) (by decide) h36 h41 h23 h22 h7 h9 h39))
  (fun h31 => avoid 6 2 7 0 5 4 9 (!k) (by decide) h21 h22 h7 h5 h31 h35 h42))))
  (fun h34 => avoid 5 0 6 2 8 4 9 (!k) (by decide) h5 h6 h21 h23 h34 h35 h39))
  (fun h33 => avoid 5 0 6 2 7 4 9 (!k) (by decide) h5 h6 h21 h22 h33 h35 h39))))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h10 h18 h25 h31 h37)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => avoid 5 6 7 2 8 0 9 (!k) (by decide) h36 h40 h22 h23 h8 h9 h39))))
  (fun h30 => avoid 5 0 6 2 9 3 7 (!k) (by decide) h5 h6 h21 h24 h30 h28 h37))
  (fun h29 => avoid 5 0 6 2 8 3 7 (!k) (by decide) h5 h6 h21 h23 h29 h28 h37)))))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h29 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38)))
  (fun h30 => avoid 5 0 6 2 9 3 8 (!k) (by decide) h5 h6 h21 h24 h30 h29 h38))
  (fun h28 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h28 h29 h23 h21 h36))))
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h30 => avoid 5 0 7 3 9 2 6 (!k) (by decide) h5 h7 h28 h30 h24 h21 h36)))
  (fun h40 => avoid 5 6 7 0 8 2 9 (!k) (by decide) h36 h40 h7 h8 h23 h24 h39)))
  (fun h9 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 3 9) k
  (fun h30 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h30 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 4 0 1 2 3 8 k (by decide) h31 h4 h1 h10 h18 h29 h38)
  (fun h38 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38))
  (fun h29 => avoid 5 0 8 3 9 2 6 (!k) (by decide) h5 h8 h29 h30 h24 h21 h36)))
  (fun h39 => avoid 5 6 7 0 8 2 9 (!k) (by decide) h36 h40 h7 h8 h23 h24 h39)))
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 4 0 1 2 3 8 k (by decide) h32 h4 h1 h10 h18 h29 h41)
  (fun h41 => avoid 5 6 8 0 7 2 9 (!k) (by decide) h36 h41 h8 h7 h22 h24 h39)))
  (fun h30 => avoid 5 0 7 3 9 2 6 (!k) (by decide) h5 h7 h28 h30 h24 h21 h36))
  (fun h29 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h28 h29 h23 h21 h36)))))))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))))
  (fun h32 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h14 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))))
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27)))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27))))
  (fun h31 => r5 0 1 4 (by decide) h5 h13 h31))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cert_high (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (r7 : ban (row e 7) (!k))
    (r8 : ban (row e 8) (!k))
    (r9 : ban (row e 9) (!k))
 : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 0 1 2 3 4 6 k (by decide) h5 h1 h10 h18 h25 h32 h36)
  (fun h36 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 0 4 6 1 2 3 k (by decide) h5 h4 h32 h14 h10 h18 h26)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 5 2 3 4 k (by decide) h14 h1 h5 h20 h18 h25 h32)
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h14 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 1 0 4 6 2 3 k (by decide) h15 h1 h4 h32 h21 h18 h28)
  (fun h28 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h17 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 2 1 0 9 3 4 k (by decide) h21 h10 h1 h9 h30 h25 h32)
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h13 => avoid 6 0 9 1 5 3 7 (!k) (by decide) h6 h9 h17 h13 h26 h28 h40))))
  (fun h7 => avoid 5 3 7 0 9 1 6 (!k) (by decide) h26 h28 h7 h9 h17 h14 h36))))
  (fun h30 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h39 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 6 7 2 8 3 9 (!k) (by decide) h36 h40 h22 h23 h29 h30 h39))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 1 0 5 2 3 4 k (by decide) h15 h1 h5 h20 h18 h25 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 1 0 5 2 3 4 k (by decide) h16 h1 h5 h20 h18 h25 h34)
  (fun h34 => avoid 6 1 5 3 8 4 7 (!k) (by decide) h14 h13 h26 h29 h34 h33 h40)))
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 0 8 1 2 3 4 k (by decide) h7 h8 h16 h10 h18 h25 h33)
  (fun h33 => avoid 5 4 7 3 9 0 6 (!k) (by decide) h31 h33 h28 h30 h9 h6 h36))))
  (fun h8 => avoid 5 6 7 3 9 0 8 (!k) (by decide) h36 h40 h28 h30 h9 h8 h38))
  (fun h7 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38))))))
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 8 3 4 k (by decide) h21 h10 h1 h8 h29 h25 h32)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 1 0 8 2 3 4 k (by decide) h15 h1 h8 h23 h18 h25 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 1 0 8 2 3 4 k (by decide) h17 h1 h8 h23 h18 h25 h35)
  (fun h35 => avoid 5 6 7 4 9 3 8 (!k) (by decide) h36 h40 h33 h35 h30 h29 h38)))
  (fun h34 => avoid 5 3 7 4 8 1 6 (!k) (by decide) h26 h28 h33 h34 h16 h14 h36)))
  (fun h23 => r8 1 2 3 (by decide) h16 h23 h29)))
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h13 => avoid 6 0 8 1 5 3 7 (!k) (by decide) h6 h8 h16 h13 h26 h28 h40))))
  (fun h7 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h26 h28 h7 h8 h16 h14 h36))))
  (fun h17 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => avoid 6 2 1 0 8 3 4 k (by decide) h21 h10 h1 h8 h29 h25 h32)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h27 => avoid 5 3 6 0 8 1 9 (!k) (by decide) h26 h27 h6 h8 h16 h17 h39))))
  (fun h35 => avoid 6 1 9 4 5 3 7 (!k) (by decide) h14 h17 h35 h31 h26 h28 h40))
  (fun h34 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h14 h16 h34 h31 h26 h28 h40)))
  (fun h7 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h26 h28 h7 h8 h16 h14 h36)))
  (fun h29 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => r9 0 1 4 (by decide) h9 h17 h35))
  (fun h31 => avoid 6 1 9 4 5 3 7 (!k) (by decide) h14 h17 h35 h31 h26 h28 h40)))
  (fun h39 => avoid 5 6 7 3 8 1 9 (!k) (by decide) h36 h40 h28 h29 h16 h17 h39))))))))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h15 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 4 0 1 2 3 8 k (by decide) h32 h4 h1 h10 h18 h29 h41)
  (fun h41 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h28 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h27 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 7 4 k (by decide) h29 h18 h10 h1 h7 h33 h34)
  (fun h34 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h26 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 3 2 1 0 5 4 k (by decide) h30 h18 h10 h1 h5 h31 h35)
  (fun h30 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h16 => avoid 5 6 8 1 7 3 9 (!k) (by decide) h36 h41 h16 h15 h28 h30 h39))))
  (fun h31 => avoid 6 3 7 1 5 4 8 (!k) (by decide) h27 h28 h15 h13 h31 h34 h41)))))
  (fun h7 => r7 0 1 3 (by decide) h7 h15 h28))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 5 4 k (by decide) h29 h18 h10 h1 h5 h31 h34)
  (fun h34 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 4 0 1 2 3 9 k (by decide) h32 h4 h1 h10 h18 h30 h42)
  (fun h42 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 1 0 4 3 9 2 k (by decide) h16 h1 h4 h25 h30 h24 h23)
  (fun h23 => avoid 6 3 7 1 5 2 8 (!k) (by decide) h27 h28 h15 h13 h20 h23 h41))
  (fun h24 => avoid 6 1 5 2 9 4 8 (!k) (by decide) h14 h13 h20 h24 h35 h34 h41)))
  (fun h7 => avoid 5 6 9 4 8 0 7 (!k) (by decide) h36 h42 h35 h34 h8 h7 h37))))
  (fun h16 => avoid 5 6 9 4 8 1 7 (!k) (by decide) h36 h42 h35 h34 h16 h15 h37)))
  (fun h30 => avoid 5 6 8 4 9 3 7 (!k) (by decide) h36 h41 h34 h35 h30 h28 h37)))))
  (fun h31 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 0 6) k
  (fun h6 => avoid 8 3 2 1 0 6 4 k (by decide) h29 h18 h10 h1 h6 h32 h34)
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 0 1 2 3 4 6 k (by decide) h9 h1 h10 h18 h25 h32 h42)
  (fun h42 => splitEdge (e 0 7) k
  (fun h7 => avoid 8 3 2 1 0 7 4 k (by decide) h29 h18 h10 h1 h7 h33 h34)
  (fun h7 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h24 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h27 => avoid 5 3 6 1 7 0 8 (!k) (by decide) h26 h27 h14 h15 h7 h8 h38)))
  (fun h21 => avoid 5 4 9 2 6 0 7 (!k) (by decide) h31 h35 h24 h21 h6 h7 h37))))
  (fun h13 => avoid 6 0 7 1 5 4 9 (!k) (by decide) h6 h7 h15 h13 h31 h35 h42))
  (fun h17 => avoid 5 4 9 1 7 0 6 (!k) (by decide) h31 h35 h17 h15 h7 h6 h36))))
  (fun h9 => avoid 5 4 9 0 6 1 7 (!k) (by decide) h31 h35 h9 h6 h14 h15 h37))))
  (fun h34 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 2 3 4 0 1 9 k (by decide) h21 h18 h25 h4 h1 h17 h42)
  (fun h42 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h16 => avoid 5 6 9 4 8 1 7 (!k) (by decide) h36 h42 h35 h34 h16 h15 h37)))
  (fun h21 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 1 0 4 3 8 2 k (by decide) h17 h1 h4 h25 h29 h23 h24)
  (fun h24 => avoid 5 4 9 2 6 1 7 (!k) (by decide) h31 h35 h24 h21 h14 h15 h37))
  (fun h23 => avoid 5 4 8 2 6 1 7 (!k) (by decide) h31 h34 h23 h21 h14 h15 h37)))
  (fun h17 => avoid 5 6 8 4 9 1 7 (!k) (by decide) h36 h41 h34 h35 h17 h15 h37))))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 4 0 1 2 3 9 k (by decide) h32 h4 h1 h10 h18 h30 h42)
  (fun h42 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h28 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h27 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 3 2 1 0 7 4 k (by decide) h30 h18 h10 h1 h7 h33 h35)
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h17 => avoid 5 6 9 1 7 3 8 (!k) (by decide) h36 h42 h17 h15 h28 h29 h38)))
  (fun h34 => avoid 5 1 6 3 8 4 9 (!k) (by decide) h13 h14 h27 h29 h34 h35 h39)))
  (fun h31 => avoid 6 3 7 1 5 4 9 (!k) (by decide) h27 h28 h15 h13 h31 h35 h42)))))
  (fun h7 => r7 0 1 3 (by decide) h7 h15 h28))))
  (fun h30 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h21 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 2 1 0 5 3 4 k (by decide) h22 h10 h1 h5 h26 h25 h33)
  (fun h22 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h28 => r7 1 2 3 (by decide) h15 h22 h28))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 1 2 3 4 0 6 k (by decide) h16 h10 h18 h25 h4 h6 h41)
  (fun h41 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 8) k
  (fun h8 => avoid 6 0 8 1 2 3 4 k (by decide) h6 h8 h16 h10 h18 h25 h32)
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 0 9 1 2 3 4 k (by decide) h6 h9 h17 h10 h18 h25 h32)
  (fun h9 => avoid 6 1 5 3 9 0 8 (!k) (by decide) h14 h13 h26 h30 h9 h8 h41)))))
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h10 h18 h25 h32 h41)
  (fun h41 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 8 1 2 3 4 k (by decide) h7 h8 h16 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h13 => avoid 6 0 7 1 5 3 8 (!k) (by decide) h6 h7 h15 h13 h26 h29 h41)))))
  (fun h8 => avoid 5 3 8 0 6 1 7 (!k) (by decide) h26 h29 h8 h6 h14 h15 h37)))
  (fun h17 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h7 => avoid 5 3 9 1 7 0 6 (!k) (by decide) h26 h30 h17 h15 h7 h6 h36)))
  (fun h40 => avoid 5 6 7 1 9 3 8 (!k) (by decide) h36 h40 h15 h17 h30 h29 h38))))
  (fun h16 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 6 k (by decide) h9 h1 h10 h18 h25 h32 h42)
  (fun h9 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 0 1 2 3 4 9 k (by decide) h6 h1 h10 h18 h25 h35 h42)
  (fun h35 => r9 0 3 4 (by decide) h9 h30 h35))
  (fun h6 => avoid 5 3 9 0 6 1 7 (!k) (by decide) h26 h30 h9 h6 h14 h15 h37)))
  (fun h42 => avoid 5 6 9 3 8 1 7 (!k) (by decide) h36 h42 h30 h29 h16 h15 h37)))))))
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 6) k
  (fun h27 => avoid 7 2 1 0 4 6 3 k (by decide) h22 h10 h1 h4 h32 h27 h28)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 7 3 4 k (by decide) h21 h10 h1 h7 h28 h25 h32)
  (fun h21 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h28 => r7 1 3 4 (by decide) h15 h28 h33))
  (fun h22 => r7 1 2 4 (by decide) h15 h22 h33))
  (fun h7 => r7 0 1 4 (by decide) h7 h15 h33))))))
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 1 2 3 4 0 5 k (by decide) h14 h10 h18 h25 h4 h5 h36)
  (fun h36 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 2 8) k
  (fun h23 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 4 0 1 2 3 6 k (by decide) h33 h4 h1 h10 h18 h27 h40)
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 6 1 2 k (by decide) h9 h4 h25 h27 h14 h10 h24)
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h6 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 7 9) k
  (fun h44 => avoid 9 1 2 3 4 0 7 k (by decide) h17 h10 h18 h25 h4 h7 h44)
  (fun h44 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h15 => splitEdge (e 2 6) k
  (fun h21 => avoid 9 1 0 4 3 6 2 k (by decide) h17 h1 h4 h25 h27 h21 h24)
  (fun h21 => avoid 5 1 7 2 6 0 9 (!k) (by decide) h13 h15 h22 h21 h6 h9 h39)))
  (fun h31 => avoid 7 2 5 4 6 0 9 (!k) (by decide) h22 h20 h31 h32 h6 h9 h44))))
  (fun h17 => avoid 6 0 9 1 5 2 7 (!k) (by decide) h6 h9 h17 h13 h20 h22 h40))))
  (fun h7 => avoid 5 6 9 0 7 2 8 (!k) (by decide) h36 h42 h9 h7 h22 h23 h38))))
  (fun h24 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 3 2 1 0 5 4 k (by decide) h29 h18 h10 h1 h5 h31 h34)
  (fun h29 => avoid 5 6 7 3 8 2 9 (!k) (by decide) h36 h40 h28 h29 h23 h24 h39))))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h8 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h31 h32 h21 h23 h8 h7 h37))))
  (fun h13 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h6 => splitEdge (e 1 7) k
  (fun h15 => avoid 8 0 7 1 2 3 4 k (by decide) h8 h7 h15 h10 h18 h25 h34)
  (fun h15 => avoid 5 1 7 2 9 0 6 (!k) (by decide) h13 h15 h22 h24 h9 h6 h36))))
  (fun h8 => avoid 5 6 7 2 9 0 8 (!k) (by decide) h36 h40 h22 h24 h9 h8 h38))
  (fun h7 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38)))))))
  (fun h33 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 2 9) k
  (fun h24 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h24 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 7 1 2 3 4 k (by decide) h8 h7 h15 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 6 1 2 3 4 k (by decide) h9 h6 h14 h10 h18 h25 h35)
  (fun h9 => avoid 5 4 6 2 9 0 8 (!k) (by decide) h31 h32 h21 h24 h9 h8 h38))
  (fun h6 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h31 h33 h22 h23 h8 h6 h36)))))
  (fun h15 => r7 1 2 4 (by decide) h15 h22 h33)))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h13 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h13 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 8) k
  (fun h16 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h16 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h21 => avoid 5 1 8 2 6 0 7 (!k) (by decide) h13 h16 h23 h21 h6 h7 h37))
  (fun h22 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h13 h16 h23 h22 h7 h6 h36)))
  (fun h31 => avoid 6 0 7 4 5 2 8 (!k) (by decide) h6 h7 h33 h31 h20 h23 h41))))
  (fun h15 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h32 h33 h15 h13 h20 h23 h41)))
  (fun h8 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h20 h23 h8 h7 h33 h32 h36))))
  (fun h35 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h13 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h13 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h21 => avoid 5 2 6 0 7 4 9 (!k) (by decide) h20 h21 h6 h7 h33 h35 h39))))
  (fun h17 => avoid 6 4 9 1 5 2 8 (!k) (by decide) h32 h35 h17 h13 h20 h23 h41))
  (fun h15 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h32 h33 h15 h13 h20 h23 h41)))
  (fun h8 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h20 h23 h8 h7 h33 h32 h36)))
  (fun h22 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 9) k
  (fun h9 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h9 => r9 0 1 4 (by decide) h9 h17 h35))
  (fun h13 => avoid 6 4 9 1 5 2 8 (!k) (by decide) h32 h35 h17 h13 h20 h23 h41)))
  (fun h39 => avoid 5 6 8 2 7 4 9 (!k) (by decide) h36 h41 h23 h22 h33 h35 h39))))))))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h34 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 2 3 4 0 1 6 k (by decide) h22 h18 h25 h4 h1 h14 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h6 => splitEdge (e 3 7) k
  (fun h28 => avoid 8 1 0 4 3 7 2 k (by decide) h16 h1 h4 h25 h28 h22 h23)
  (fun h28 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 2 8 1 k (by decide) h9 h4 h25 h18 h23 h16 h17)
  (fun h9 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h8 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 1 0 4 3 8 2 k (by decide) h14 h1 h4 h25 h29 h23 h21)
  (fun h29 => avoid 5 6 7 3 8 0 9 (!k) (by decide) h36 h40 h28 h29 h8 h9 h39)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))))
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => avoid 8 0 4 3 2 7 1 k (by decide) h8 h4 h25 h18 h22 h15 h16)
  (fun h15 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h24 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 7 2 3 k (by decide) h13 h1 h4 h33 h22 h18 h26)
  (fun h26 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h33 => avoid 5 6 7 4 8 2 9 (!k) (by decide) h36 h40 h33 h34 h23 h24 h39))))
  (fun h13 => avoid 6 2 8 4 5 1 7 (!k) (by decide) h21 h23 h34 h31 h13 h15 h40)))))
  (fun h8 => r8 0 2 4 (by decide) h8 h23 h34))))
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h15 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 7 2 3 k (by decide) h13 h1 h4 h33 h22 h18 h26)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 2 1 0 4 9 3 k (by decide) h22 h10 h1 h4 h35 h30 h28)
  (fun h28 => avoid 6 4 8 2 5 3 7 (!k) (by decide) h32 h34 h23 h20 h26 h28 h40))
  (fun h30 => avoid 6 2 5 3 9 1 7 (!k) (by decide) h21 h20 h26 h30 h17 h15 h40))))
  (fun h8 => avoid 5 6 9 1 7 0 8 (!k) (by decide) h36 h42 h17 h15 h7 h8 h38)))
  (fun h33 => avoid 5 6 9 1 7 4 8 (!k) (by decide) h36 h42 h17 h15 h33 h34 h38)))
  (fun h24 => avoid 5 6 7 1 9 2 8 (!k) (by decide) h36 h40 h15 h17 h24 h23 h38)))
  (fun h35 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))))
  (fun h13 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 1 2 3 4 0 9 k (by decide) h14 h10 h18 h25 h4 h9 h42)
  (fun h42 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 7 1 k (by decide) h8 h4 h25 h18 h22 h15 h16)
  (fun h8 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 7) k
  (fun h7 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h7 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 9 4 k (by decide) h26 h18 h10 h1 h9 h35 h31)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h27 => avoid 5 3 6 4 8 0 7 (!k) (by decide) h26 h27 h32 h34 h8 h7 h37))))
  (fun h31 => avoid 6 0 8 4 5 1 9 (!k) (by decide) h6 h8 h34 h31 h13 h17 h42))
  (fun h35 => avoid 5 1 9 4 8 0 6 (!k) (by decide) h13 h17 h35 h34 h8 h6 h36))))
  (fun h9 => avoid 5 1 9 0 6 4 8 (!k) (by decide) h13 h17 h9 h6 h32 h34 h38))))
  (fun h15 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 4 0 1 2 3 6 k (by decide) h35 h4 h1 h10 h18 h27 h42)
  (fun h42 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => avoid 5 6 9 1 7 4 8 (!k) (by decide) h36 h42 h17 h15 h33 h34 h38)))
  (fun h27 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => avoid 7 2 1 0 4 9 3 k (by decide) h22 h10 h1 h4 h35 h30 h28)
  (fun h30 => avoid 5 1 9 3 6 4 8 (!k) (by decide) h13 h17 h30 h27 h32 h34 h38))
  (fun h28 => avoid 5 1 7 3 6 4 8 (!k) (by decide) h13 h15 h28 h27 h32 h34 h38)))
  (fun h35 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h8 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 1 0 4 3 8 2 k (by decide) h14 h1 h4 h25 h29 h23 h21)
  (fun h29 => r8 0 3 4 (by decide) h8 h29 h34)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h21 => splitEdge (e 1 9) k
  (fun h17 => avoid 8 0 4 3 2 9 1 k (by decide) h8 h4 h25 h18 h24 h17 h16)
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 9 2 3 k (by decide) h13 h1 h4 h35 h24 h18 h26)
  (fun h26 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h35 => avoid 5 6 9 4 8 2 7 (!k) (by decide) h36 h42 h35 h34 h23 h22 h37)))
  (fun h15 => avoid 5 4 6 2 7 1 9 (!k) (by decide) h31 h32 h21 h22 h15 h17 h39)))
  (fun h13 => avoid 6 2 8 4 5 1 9 (!k) (by decide) h21 h23 h34 h31 h13 h17 h42)))))
  (fun h8 => r8 0 2 4 (by decide) h8 h23 h34))))
  (fun h24 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h29 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 8) k
  (fun h23 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h23 => r8 2 3 4 (by decide) h23 h29 h34))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 6 1 2 3 4 k (by decide) h9 h6 h14 h10 h18 h25 h35)
  (fun h9 => avoid 6 4 5 2 9 0 7 (!k) (by decide) h32 h31 h20 h24 h9 h7 h40)))))
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 8) k
  (fun h8 => avoid 7 0 8 1 2 3 4 k (by decide) h7 h8 h16 h10 h18 h25 h33)
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h31 => avoid 6 0 8 4 5 2 7 (!k) (by decide) h6 h8 h34 h31 h20 h22 h40)))))
  (fun h7 => avoid 5 2 7 0 6 4 8 (!k) (by decide) h20 h22 h7 h6 h32 h34 h38)))
  (fun h35 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h7 => avoid 5 2 9 4 6 0 7 (!k) (by decide) h20 h24 h35 h32 h6 h7 h37)))
  (fun h40 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38))))
  (fun h33 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 1 2 3 4 0 9 k (by decide) h14 h10 h18 h25 h4 h9 h42)
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 0 1 2 3 4 9 k (by decide) h6 h1 h10 h18 h25 h35 h42)
  (fun h35 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38)))
  (fun h6 => avoid 5 2 9 0 6 4 8 (!k) (by decide) h20 h24 h9 h6 h32 h34 h38))
  (fun h7 => avoid 5 2 9 0 7 4 6 (!k) (by decide) h20 h24 h9 h7 h33 h32 h36)))
  (fun h42 => avoid 5 6 9 2 7 4 8 (!k) (by decide) h36 h42 h24 h22 h33 h34 h38)))))))
  (fun h16 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h27 => avoid 8 0 4 3 6 1 2 k (by decide) h8 h4 h25 h27 h14 h10 h23)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 1 0 4 3 8 2 k (by decide) h14 h1 h4 h25 h29 h23 h21)
  (fun h29 => r8 1 3 4 (by decide) h16 h29 h34))
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32)))
  (fun h23 => r8 1 2 4 (by decide) h16 h23 h34))
  (fun h8 => r8 0 1 4 (by decide) h8 h16 h34)))))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 0 4 3 7 1 2 k (by decide) h6 h4 h25 h28 h15 h10 h21)
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 0 4 7 1 2 3 k (by decide) h6 h4 h33 h15 h10 h18 h27)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h22 => r7 2 3 4 (by decide) h22 h28 h33))))
  (fun h15 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 1 8) k
  (fun h16 => avoid 6 0 4 8 1 2 3 k (by decide) h6 h4 h34 h16 h10 h18 h27)
  (fun h16 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 6 3 4 k (by decide) h23 h10 h1 h6 h27 h25 h34)
  (fun h23 => r8 1 2 3 (by decide) h16 h23 h29))))
  (fun h34 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 9 1 2 3 k (by decide) h6 h4 h35 h17 h10 h18 h27)
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => avoid 6 2 1 0 4 9 3 k (by decide) h21 h10 h1 h4 h35 h30 h27)
  (fun h30 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 3 4 0 1 2 6 k (by decide) h29 h25 h4 h1 h10 h21 h41)
  (fun h41 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 4 0 1 2 3 8 k (by decide) h35 h4 h1 h10 h18 h29 h45)
  (fun h45 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 3 4 0 1 2 6 k (by decide) h26 h25 h4 h1 h10 h21 h36)
  (fun h36 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h31 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h28 => avoid 5 4 6 1 9 3 7 (!k) (by decide) h31 h32 h14 h17 h30 h28 h37))))
  (fun h33 => avoid 5 6 8 4 7 1 9 (!k) (by decide) h36 h41 h34 h33 h15 h17 h39)))
  (fun h26 => avoid 8 4 6 1 5 3 9 (!k) (by decide) h34 h32 h14 h13 h26 h30 h45))))
  (fun h29 => avoid 5 1 6 4 8 3 9 (!k) (by decide) h13 h14 h32 h34 h29 h30 h39)))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 6 3 4 k (by decide) h20 h10 h1 h6 h27 h25 h31)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h29 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h17 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38)))
  (fun h30 => avoid 5 1 6 4 9 3 8 (!k) (by decide) h13 h14 h32 h35 h30 h29 h38))
  (fun h28 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h13 h15 h28 h29 h34 h32 h36))))
  (fun h16 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 3 4 0 1 2 8 k (by decide) h26 h25 h4 h1 h10 h23 h38)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h17 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))
  (fun h39 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h33 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h24 => r9 1 2 4 (by decide) h17 h24 h35)))
  (fun h39 => avoid 5 6 8 1 7 4 9 (!k) (by decide) h36 h41 h16 h15 h33 h35 h39)))))
  (fun h23 => r8 1 2 4 (by decide) h16 h23 h34)))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))))))
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h5 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h36 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h21 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 1 2 3 4 0 7 k (by decide) h13 h10 h18 h25 h4 h7 h37)
  (fun h37 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h34 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 0 4 3 5 1 2 k (by decide) h7 h4 h25 h26 h13 h10 h22)
  (fun h22 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h27 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h29 => avoid 5 2 7 4 8 3 6 (!k) (by decide) h20 h22 h33 h34 h29 h27 h36)))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26)))))
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 7 8) k
  (fun h43 => avoid 7 0 1 2 3 4 8 k (by decide) h7 h1 h10 h18 h25 h34 h43)
  (fun h43 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 6 1 2 3 k (by decide) h7 h4 h32 h14 h10 h18 h28)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 3 2 1 0 6 4 k (by decide) h29 h18 h10 h1 h6 h32 h34)
  (fun h29 => avoid 6 2 5 0 8 3 7 (!k) (by decide) h21 h20 h5 h8 h29 h28 h40)))
  (fun h32 => avoid 7 4 6 2 5 0 8 (!k) (by decide) h33 h32 h21 h20 h5 h8 h43)))))
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 1 8) k
  (fun h16 => avoid 6 0 4 8 1 2 3 k (by decide) h6 h4 h34 h16 h10 h18 h27)
  (fun h16 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 2 1 0 6 3 4 k (by decide) h22 h10 h1 h6 h27 h25 h33)
  (fun h33 => avoid 6 1 8 0 5 4 7 (!k) (by decide) h14 h16 h8 h5 h31 h33 h40)))
  (fun h22 => avoid 5 0 8 1 6 2 7 (!k) (by decide) h5 h8 h16 h14 h21 h22 h37))))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27))))
  (fun h34 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 7 8) k
  (fun h43 => avoid 8 1 2 3 4 0 7 k (by decide) h16 h10 h18 h25 h4 h7 h43)
  (fun h43 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h14 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 8 1 k (by decide) h7 h4 h25 h18 h23 h16 h15)
  (fun h15 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h29 => r8 0 3 4 (by decide) h8 h29 h34))
  (fun h20 => avoid 7 1 6 2 5 0 8 (!k) (by decide) h15 h14 h21 h20 h5 h8 h43))))
  (fun h23 => r8 0 2 4 (by decide) h8 h23 h34)))
  (fun h16 => r8 0 1 4 (by decide) h8 h16 h34)))))
  (fun h7 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 2 1 0 6 3 4 k (by decide) h22 h10 h1 h6 h27 h25 h33)
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => r7 0 3 4 (by decide) h7 h28 h33))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 7) k
  (fun h33 => avoid 5 1 0 4 7 2 3 k (by decide) h13 h1 h4 h33 h22 h18 h26)
  (fun h33 => r7 0 1 4 (by decide) h7 h15 h33))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h14 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 0 4 7 1 2 3 k (by decide) h6 h4 h33 h15 h10 h18 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32)))
  (fun h33 => r7 0 2 4 (by decide) h7 h22 h33))
  (fun h28 => r7 0 2 3 (by decide) h7 h22 h28))
  (fun h15 => r7 0 1 2 (by decide) h7 h15 h22))))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32)))
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 1 0 7 2 3 4 k (by decide) h13 h1 h7 h22 h18 h25 h31)
  (fun h22 => r7 1 2 3 (by decide) h15 h22 h28))))
  (fun h7 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h23 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 4 5 2 3 k (by decide) h16 h1 h4 h31 h20 h18 h29)
  (fun h16 => r8 0 1 2 (by decide) h8 h16 h23))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 1 0 4 3 9 2 k (by decide) h13 h1 h4 h25 h30 h24 h20)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => avoid 5 6 8 3 7 0 9 (!k) (by decide) h36 h41 h29 h28 h7 h9 h39)))
  (fun h22 => avoid 5 3 6 0 7 2 9 (!k) (by decide) h26 h27 h6 h7 h22 h24 h39))
  (fun h23 => avoid 5 3 8 2 9 0 6 (!k) (by decide) h26 h29 h23 h24 h9 h6 h36)))))
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h16 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h9 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38)))
  (fun h17 => avoid 5 0 6 3 9 1 8 (!k) (by decide) h5 h6 h27 h30 h17 h16 h38))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h15 h16 h29 h27 h36))))
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 2 3 4 0 1 8 k (by decide) h20 h18 h25 h4 h1 h16 h38)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 2 3 4 0 1 8 k (by decide) h21 h18 h25 h4 h1 h16 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38))
  (fun h39 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h28 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h17 => r9 0 1 3 (by decide) h9 h17 h30)))
  (fun h39 => avoid 5 6 8 0 7 3 9 (!k) (by decide) h36 h41 h8 h7 h28 h30 h39)))))
  (fun h16 => r8 0 1 3 (by decide) h8 h16 h29))))))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 6 1 2 k (by decide) h8 h4 h25 h27 h14 h10 h23)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 2 1 0 4 6 3 k (by decide) h23 h10 h1 h4 h32 h27 h29)
  (fun h29 => r8 0 3 4 (by decide) h8 h29 h34))))
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 2 1 0 4 6 3 k (by decide) h22 h10 h1 h4 h32 h27 h28)
  (fun h28 => r7 0 3 4 (by decide) h7 h28 h33))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 6 1 2 k (by decide) h9 h4 h25 h27 h14 h10 h24)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h35 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => avoid 5 6 8 2 7 0 9 (!k) (by decide) h36 h41 h23 h22 h7 h9 h39))
  (fun h31 => avoid 6 2 7 0 5 4 9 (!k) (by decide) h21 h22 h7 h5 h31 h35 h42))))
  (fun h34 => avoid 5 0 6 2 8 4 9 (!k) (by decide) h5 h6 h21 h23 h34 h35 h39))
  (fun h33 => avoid 5 0 6 2 7 4 9 (!k) (by decide) h5 h6 h21 h22 h33 h35 h39))))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h33 => r7 2 3 4 (by decide) h22 h28 h33)))
  (fun h7 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h30 => avoid 5 0 6 2 9 3 8 (!k) (by decide) h5 h6 h21 h24 h30 h29 h38)))
  (fun h9 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38)))
  (fun h8 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => splitEdge (e 3 9) k
  (fun h30 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h30 => r9 0 2 3 (by decide) h9 h24 h30)))
  (fun h39 => avoid 5 6 7 0 8 2 9 (!k) (by decide) h36 h40 h7 h8 h23 h24 h39))))
  (fun h28 => r7 0 2 3 (by decide) h7 h22 h28)))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))))
  (fun h32 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h14 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))))
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h31 => r5 0 1 4 (by decide) h5 h13 h31))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cert_light (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h9 : e 1 2 = k)
    (h16 : e 2 3 = k)
    (h22 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) k)
    (r6 : ban (row e 6) k)
    (r7 : ban (row e 7) k)
    (r8 : ban (row e 8) k)
    (h31 : e 5 6 = (!k)) : False :=
  splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 0 1 2 (by decide) h7 h14 h20)
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 1 3 (by decide) h7 h14 h25)
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 1 4 (by decide) h7 h14 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => avoid 5 4 7 3 6 2 8 (!k) (by decide) h27 h29 h25 h24 h19 h21 h33))
  (fun h12 => avoid 5 1 8 2 7 3 6 (!k) (by decide) h12 h15 h21 h20 h25 h24 h31))))
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h27 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31))
  (fun h23 => avoid 5 3 7 2 8 1 6 (!k) (by decide) h23 h25 h20 h21 h15 h13 h31))))
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31))
  (fun h24 => avoid 5 0 8 2 7 3 6 (!k) (by decide) h5 h8 h21 h20 h25 h24 h31)))
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 5 0 6 1 8 2 7 (!k) (by decide) h5 h6 h13 h15 h21 h20 h32))
  (fun h28 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31))
  (fun h24 => avoid 5 0 8 2 7 3 6 (!k) (by decide) h5 h8 h21 h20 h25 h24 h31))))
  (fun h27 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31))
  (fun h23 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h23 h25 h20 h21 h8 h6 h31))))))
  (fun h26 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h19 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 1 8 3 7 2 6 (!k) (by decide) h12 h15 h26 h25 h20 h19 h31)))
  (fun h8 => avoid 5 2 7 3 8 0 6 (!k) (by decide) h18 h20 h25 h26 h8 h6 h31)))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 6 1 5 2 8 3 7 (!k) (by decide) h13 h12 h18 h21 h26 h25 h34))
  (fun h15 => avoid 5 2 7 3 8 1 6 (!k) (by decide) h18 h20 h25 h26 h15 h13 h31))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 5 2 8 3 7 4 6 (!k) (by decide) h18 h21 h26 h25 h29 h28 h31))
  (fun h15 => avoid 5 1 8 3 7 4 6 (!k) (by decide) h12 h15 h26 h25 h29 h28 h31)))))
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 2 8 3 7 4 6 (!k) (by decide) h18 h21 h26 h25 h29 h28 h31))
  (fun h13 => avoid 5 2 7 3 8 1 6 (!k) (by decide) h18 h20 h25 h26 h15 h13 h31)))
  (fun h12 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h12 h15 h21 h20 h29 h28 h31))
  (fun h24 => avoid 5 1 8 2 7 3 6 (!k) (by decide) h12 h15 h21 h20 h25 h24 h31)))
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => avoid 5 0 6 3 8 2 7 (!k) (by decide) h5 h6 h24 h26 h21 h20 h32))
  (fun h19 => avoid 5 0 6 2 8 3 7 (!k) (by decide) h5 h6 h19 h21 h26 h25 h32))
  (fun h13 => avoid 5 0 6 1 8 2 7 (!k) (by decide) h5 h6 h13 h15 h21 h20 h32)))))
  (fun h8 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 0 8 3 7 (!k) (by decide) h12 h13 h6 h8 h26 h25 h32)))
  (fun h18 => avoid 5 2 7 3 8 0 6 (!k) (by decide) h18 h20 h25 h26 h8 h6 h31)))
  (fun h28 => avoid 5 0 8 3 7 4 6 (!k) (by decide) h5 h8 h26 h25 h29 h28 h31))
  (fun h19 => avoid 5 0 8 3 7 2 6 (!k) (by decide) h5 h8 h26 h25 h20 h19 h31)))))
  (fun h27 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 4 6 2 7 3 8 (!k) (by decide) h27 h28 h19 h20 h25 h26 h33)))
  (fun h5 => avoid 5 0 8 3 7 2 6 (!k) (by decide) h5 h8 h26 h25 h20 h19 h31)))
  (fun h13 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h27 h29 h25 h26 h15 h13 h31)))
  (fun h6 => avoid 5 4 7 3 8 0 6 (!k) (by decide) h27 h29 h25 h26 h8 h6 h31)))
  (fun h21 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31)))
  (fun h8 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31)))
  (fun h19 => avoid 5 4 7 3 8 2 6 (!k) (by decide) h27 h29 h25 h26 h21 h19 h31))
  (fun h24 => avoid 5 4 7 2 8 3 6 (!k) (by decide) h27 h29 h20 h21 h26 h24 h31)))))
  (fun h30 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 2 3 4 0 1 7 k (by decide) h19 h16 h22 h4 h1 h14 h34)
  (fun h34 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => avoid 6 0 5 4 8 3 7 (!k) (by decide) h6 h5 h27 h30 h26 h25 h34))
  (fun h21 => avoid 6 0 5 4 8 2 7 (!k) (by decide) h6 h5 h27 h30 h21 h20 h34))
  (fun h15 => avoid 6 0 5 1 8 4 7 (!k) (by decide) h6 h5 h12 h15 h30 h29 h34)))
  (fun h24 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h21 => avoid 5 4 8 2 7 3 6 (!k) (by decide) h27 h30 h21 h20 h25 h24 h31))
  (fun h15 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31))
  (fun h8 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h19 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 4 8 3 7 2 6 (!k) (by decide) h27 h30 h26 h25 h20 h19 h31))
  (fun h15 => avoid 5 1 8 4 7 2 6 (!k) (by decide) h12 h15 h30 h29 h20 h19 h31))
  (fun h8 => avoid 5 0 8 4 7 2 6 (!k) (by decide) h5 h8 h30 h29 h20 h19 h31))))))
  (fun h23 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h27 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h21 => avoid 5 4 8 2 7 3 6 (!k) (by decide) h27 h30 h21 h20 h25 h24 h31))
  (fun h15 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31)))))
  (fun h5 => avoid 6 0 5 3 7 4 8 (!k) (by decide) h6 h5 h23 h25 h29 h30 h35)))
  (fun h8 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31)))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h21 => avoid 5 4 8 2 7 3 6 (!k) (by decide) h27 h30 h21 h20 h25 h24 h31))
  (fun h8 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h6 => avoid 6 0 5 3 7 4 8 (!k) (by decide) h6 h5 h23 h25 h29 h30 h35)))
  (fun h12 => avoid 6 1 5 3 7 4 8 (!k) (by decide) h13 h12 h23 h25 h29 h30 h35)))
  (fun h15 => avoid 5 3 7 4 8 1 6 (!k) (by decide) h23 h25 h29 h30 h15 h13 h31)))
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h33 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 3 4 0 1 2 8 k (by decide) h24 h22 h4 h1 h9 h21 h35)
  (fun h35 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => avoid 5 0 8 4 7 2 6 (!k) (by decide) h5 h8 h30 h29 h20 h19 h31)))
  (fun h27 => avoid 6 2 7 3 5 4 8 (!k) (by decide) h19 h20 h25 h23 h27 h30 h35)))
  (fun h24 => avoid 5 3 6 2 7 4 8 (!k) (by decide) h23 h24 h19 h20 h29 h30 h33)))
  (fun h26 => avoid 5 3 8 4 7 2 6 (!k) (by decide) h23 h26 h30 h29 h20 h19 h31))
  (fun h21 => avoid 5 3 7 4 8 2 6 (!k) (by decide) h23 h25 h29 h30 h21 h19 h31))))
  (fun h18 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => avoid 6 2 5 3 7 4 8 (!k) (by decide) h19 h18 h23 h25 h29 h30 h35)))
  (fun h12 => avoid 6 1 5 2 7 4 8 (!k) (by decide) h13 h12 h18 h20 h29 h30 h35)))
  (fun h5 => avoid 6 0 5 2 7 4 8 (!k) (by decide) h6 h5 h18 h20 h29 h30 h35)))
  (fun h8 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h28 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))
  (fun h6 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h21 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31)))
  (fun h12 => avoid 6 1 5 2 8 4 7 (!k) (by decide) h13 h12 h18 h21 h30 h29 h34))
  (fun h15 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31))))
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 1 2 3 4 0 8 k (by decide) h14 h9 h16 h22 h4 h8 h36)
  (fun h36 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h15 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h12 h15 h21 h20 h29 h28 h31)))
  (fun h5 => avoid 7 2 5 0 6 4 8 (!k) (by decide) h20 h18 h5 h6 h28 h30 h36)))
  (fun h8 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h23 => avoid 5 3 7 2 8 4 6 (!k) (by decide) h23 h25 h20 h21 h30 h28 h31)))
  (fun h26 => avoid 5 2 7 3 8 4 6 (!k) (by decide) h18 h20 h25 h26 h30 h28 h31)))
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 2 3 4 0 1 5 k (by decide) h21 h16 h22 h4 h1 h12 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => avoid 5 2 6 3 7 4 8 (!k) (by decide) h18 h19 h24 h25 h29 h30 h33)))
  (fun h12 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31))
  (fun h13 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))
  (fun h6 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h21 => avoid 5 2 8 4 7 3 6 (!k) (by decide) h18 h21 h30 h29 h25 h24 h31))
  (fun h26 => avoid 5 2 7 4 8 3 6 (!k) (by decide) h18 h20 h29 h30 h26 h24 h31))))))))
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 7 8) k
  (fun h36 => avoid 8 1 2 3 4 0 7 k (by decide) h15 h9 h16 h22 h4 h7 h36)
  (fun h36 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 1 2 3 4 0 7 k (by decide) h13 h9 h16 h22 h4 h7 h34)
  (fun h34 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => avoid 5 0 8 4 6 3 7 (!k) (by decide) h5 h8 h30 h28 h24 h25 h32))
  (fun h18 => avoid 5 2 6 4 8 3 7 (!k) (by decide) h18 h19 h28 h30 h26 h25 h32)))
  (fun h20 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => avoid 5 3 8 4 6 2 7 (!k) (by decide) h23 h26 h30 h28 h19 h20 h32))
  (fun h5 => avoid 5 0 8 3 6 2 7 (!k) (by decide) h5 h8 h26 h24 h19 h20 h32))))))
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => avoid 6 0 8 3 5 4 7 (!k) (by decide) h6 h8 h26 h23 h27 h29 h34)))
  (fun h20 => avoid 6 0 8 3 5 2 7 (!k) (by decide) h6 h8 h26 h23 h18 h20 h34))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => avoid 5 0 6 3 8 4 7 (!k) (by decide) h5 h6 h24 h26 h30 h29 h32))
  (fun h19 => avoid 5 0 8 4 7 2 6 (!k) (by decide) h5 h8 h30 h29 h20 h19 h31))))
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h19 => avoid 5 2 6 0 8 3 7 (!k) (by decide) h18 h19 h6 h8 h26 h25 h32)))
  (fun h27 => avoid 6 0 5 4 8 3 7 (!k) (by decide) h6 h5 h27 h30 h26 h25 h34))
  (fun h28 => avoid 5 0 6 4 8 3 7 (!k) (by decide) h5 h6 h28 h30 h26 h25 h32))))))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 1 2 3 4 0 6 k (by decide) h15 h9 h16 h22 h4 h6 h35)
  (fun h35 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 6 1 7 2 5 3 8 (!k) (by decide) h13 h14 h20 h18 h23 h26 h35)))
  (fun h6 => avoid 5 3 8 0 6 1 7 (!k) (by decide) h23 h26 h8 h6 h13 h14 h32))
  (fun h29 => avoid 5 3 8 4 7 1 6 (!k) (by decide) h23 h26 h30 h29 h14 h13 h31))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => avoid 5 0 8 4 7 1 6 (!k) (by decide) h5 h8 h30 h29 h14 h13 h31))
  (fun h25 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31)))))
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 1 2 3 4 0 6 k (by decide) h15 h9 h16 h22 h4 h6 h35)
  (fun h35 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h33 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 5 1 7 2 6 3 8 (!k) (by decide) h12 h14 h20 h19 h24 h26 h33)))
  (fun h5 => avoid 6 3 8 0 5 1 7 (!k) (by decide) h24 h26 h8 h5 h12 h14 h34))
  (fun h29 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31)))))
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 1 7 2 6 4 8 (!k) (by decide) h12 h14 h20 h19 h28 h30 h33)))
  (fun h5 => avoid 6 4 7 1 5 0 8 (!k) (by decide) h28 h29 h14 h12 h5 h8 h35))
  (fun h24 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31))))
  (fun h25 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h12 h14 h25 h26 h30 h28 h31))))
  (fun h6 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))
  (fun h25 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))))))
  (fun h21 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 1 2 3 4 0 7 k (by decide) h13 h9 h16 h22 h4 h7 h34)
  (fun h34 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => avoid 7 3 5 4 6 0 8 (!k) (by decide) h25 h23 h27 h28 h6 h8 h36))
  (fun h30 => avoid 7 3 5 0 6 4 8 (!k) (by decide) h25 h23 h5 h6 h28 h30 h36)))
  (fun h20 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 0 6 4 8 2 7 (!k) (by decide) h5 h6 h28 h30 h21 h20 h32))
  (fun h26 => avoid 5 0 6 3 8 2 7 (!k) (by decide) h5 h6 h24 h26 h21 h20 h32))))))
  (fun h19 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 6 2 8 3 5 4 7 (!k) (by decide) h19 h21 h26 h23 h27 h29 h34))
  (fun h8 => avoid 6 2 8 0 5 4 7 (!k) (by decide) h19 h21 h8 h5 h27 h29 h34)))
  (fun h25 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 6 2 8 4 5 3 7 (!k) (by decide) h19 h21 h30 h27 h23 h25 h34))
  (fun h8 => avoid 6 2 8 0 5 3 7 (!k) (by decide) h19 h21 h8 h5 h23 h25 h34)))))
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 6 1 7 3 5 4 8 (!k) (by decide) h13 h14 h25 h23 h27 h30 h35))
  (fun h8 => avoid 6 1 7 3 5 0 8 (!k) (by decide) h13 h14 h25 h23 h5 h8 h35)))
  (fun h19 => avoid 5 3 7 1 6 2 8 (!k) (by decide) h23 h25 h14 h13 h19 h21 h33)))
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31))
  (fun h8 => avoid 5 0 8 2 7 1 6 (!k) (by decide) h5 h8 h21 h20 h14 h13 h31))))))))
  (fun h18 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 1 2 3 4 0 7 k (by decide) h13 h9 h16 h22 h4 h7 h34)
  (fun h34 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31)))
  (fun h23 => avoid 7 4 6 3 5 2 8 (!k) (by decide) h29 h28 h24 h23 h18 h21 h36))
  (fun h26 => avoid 5 2 8 3 6 4 7 (!k) (by decide) h18 h21 h26 h24 h28 h29 h32))))
  (fun h25 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => avoid 5 0 8 2 6 3 7 (!k) (by decide) h5 h8 h21 h19 h24 h25 h32)))
  (fun h27 => avoid 7 3 6 4 5 2 8 (!k) (by decide) h25 h24 h28 h27 h18 h21 h36))
  (fun h30 => avoid 5 2 8 4 6 3 7 (!k) (by decide) h18 h21 h30 h28 h24 h25 h32))))))
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 6 4 5 2 8 3 7 (!k) (by decide) h28 h27 h18 h21 h26 h25 h34))
  (fun h19 => avoid 6 2 5 4 8 3 7 (!k) (by decide) h19 h18 h27 h30 h26 h25 h34)))
  (fun h20 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 6 4 5 3 8 2 7 (!k) (by decide) h28 h27 h23 h26 h21 h20 h34))
  (fun h24 => avoid 6 3 5 4 8 2 7 (!k) (by decide) h24 h23 h27 h30 h21 h20 h34)))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => avoid 6 0 5 2 8 4 7 (!k) (by decide) h6 h5 h18 h21 h30 h29 h34))
  (fun h25 => avoid 6 0 5 2 8 3 7 (!k) (by decide) h6 h5 h18 h21 h26 h25 h34)))))
  (fun h8 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => avoid 5 3 6 0 8 2 7 (!k) (by decide) h23 h24 h6 h8 h21 h20 h32)))
  (fun h28 => avoid 5 2 8 0 6 4 7 (!k) (by decide) h18 h21 h8 h6 h28 h29 h32))
  (fun h27 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31))))
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 5 4 6 0 8 2 7 (!k) (by decide) h27 h28 h6 h8 h21 h20 h32)))
  (fun h29 => avoid 6 0 8 2 5 4 7 (!k) (by decide) h6 h8 h21 h18 h27 h29 h34)))
  (fun h23 => avoid 6 0 8 2 5 3 7 (!k) (by decide) h6 h8 h21 h18 h23 h25 h34))
  (fun h24 => avoid 5 2 8 0 6 3 7 (!k) (by decide) h18 h21 h8 h6 h24 h25 h32))))))
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => avoid 5 3 8 2 6 1 7 (!k) (by decide) h23 h26 h21 h19 h13 h14 h32))
  (fun h5 => avoid 5 0 8 2 6 1 7 (!k) (by decide) h5 h8 h21 h19 h13 h14 h32)))
  (fun h24 => avoid 5 2 8 3 6 1 7 (!k) (by decide) h18 h21 h26 h24 h13 h14 h32)))
  (fun h6 => avoid 5 2 8 0 6 1 7 (!k) (by decide) h18 h21 h8 h6 h13 h14 h32)))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31)))
  (fun h8 => avoid 5 0 8 2 7 1 6 (!k) (by decide) h5 h8 h21 h20 h14 h13 h31)))
  (fun h27 => avoid 5 4 8 2 7 1 6 (!k) (by decide) h27 h30 h21 h20 h14 h13 h31)))
  (fun h29 => avoid 5 2 8 4 7 1 6 (!k) (by decide) h18 h21 h30 h29 h14 h13 h31))))))
  (fun h12 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 5 1 7 3 6 4 8 (!k) (by decide) h12 h14 h25 h24 h28 h30 h33))
  (fun h8 => avoid 5 1 7 3 6 0 8 (!k) (by decide) h12 h14 h25 h24 h6 h8 h33)))
  (fun h18 => avoid 6 3 7 1 5 2 8 (!k) (by decide) h24 h25 h14 h12 h18 h21 h35)))
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31))
  (fun h8 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31))))))
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => avoid 5 1 6 3 7 4 8 (!k) (by decide) h12 h13 h24 h25 h29 h30 h33))
  (fun h6 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))))
  (fun h26 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => avoid 5 0 6 1 7 3 8 (!k) (by decide) h5 h6 h13 h14 h25 h26 h33)))
  (fun h27 => avoid 6 1 5 4 7 3 8 (!k) (by decide) h13 h12 h27 h29 h25 h26 h35))
  (fun h28 => avoid 5 1 6 4 7 3 8 (!k) (by decide) h12 h13 h28 h29 h25 h26 h33))))
  (fun h18 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 2 8 4 7 1 6 (!k) (by decide) h18 h21 h30 h29 h14 h13 h31))
  (fun h26 => avoid 5 2 8 3 7 1 6 (!k) (by decide) h18 h21 h26 h25 h14 h13 h31)))))
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 6) k
  (fun h24 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31)))
  (fun h8 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31)))
  (fun h5 => avoid 5 0 8 2 7 1 6 (!k) (by decide) h5 h8 h21 h20 h14 h13 h31)))
  (fun h27 => avoid 6 4 5 1 7 2 8 (!k) (by decide) h28 h27 h12 h14 h20 h21 h35))
  (fun h30 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h12 h14 h20 h21 h30 h28 h31))))))
  (fun h19 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h9 h16 h22 h30 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 6 4 5 1 7 2 8 (!k) (by decide) h28 h27 h12 h14 h20 h21 h35)))
  (fun h23 => avoid 6 2 7 1 5 3 8 (!k) (by decide) h19 h20 h14 h12 h23 h26 h35))
  (fun h5 => avoid 6 2 7 1 5 0 8 (!k) (by decide) h19 h20 h14 h12 h5 h8 h35)))
  (fun h24 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31))
  (fun h6 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h25 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31))))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 7) k
  (fun h25 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h24 => avoid 5 1 7 3 6 2 8 (!k) (by decide) h12 h14 h25 h24 h19 h21 h33)))
  (fun h26 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31)))
  (fun h27 => avoid 6 2 8 4 5 1 7 (!k) (by decide) h19 h21 h30 h27 h12 h14 h34)))
  (fun h28 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h12 h14 h20 h21 h30 h28 h31)))
  (fun h29 => avoid 5 1 7 4 8 2 6 (!k) (by decide) h12 h14 h29 h30 h21 h19 h31)))))))
  (fun h15 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 3 6) k
  (fun h24 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h24 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 0 6 3 8 1 7 (!k) (by decide) h5 h6 h24 h26 h15 h14 h32))
  (fun h30 => avoid 5 0 6 1 8 4 7 (!k) (by decide) h5 h6 h13 h15 h30 h29 h32))
  (fun h21 => avoid 5 0 6 1 8 2 7 (!k) (by decide) h5 h6 h13 h15 h21 h20 h32)))
  (fun h18 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h30 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31))
  (fun h26 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31))
  (fun h8 => avoid 5 2 7 1 8 0 6 (!k) (by decide) h18 h20 h14 h15 h8 h6 h31))))))
  (fun h19 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h26 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31))))
  (fun h6 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33))
  (fun h8 => avoid 5 0 8 1 7 2 6 (!k) (by decide) h5 h8 h15 h14 h20 h19 h31))))
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => avoid 5 1 8 0 6 2 7 (!k) (by decide) h12 h15 h8 h6 h19 h20 h32)))
  (fun h5 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33)))
  (fun h24 => avoid 5 3 6 2 7 1 8 (!k) (by decide) h23 h24 h19 h20 h14 h15 h33)))
  (fun h26 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31)))
  (fun h30 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))
  (fun h6 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33)))
  (fun h8 => avoid 5 0 8 1 7 2 6 (!k) (by decide) h5 h8 h15 h14 h20 h19 h31)))
  (fun h12 => avoid 5 1 8 4 7 2 6 (!k) (by decide) h12 h15 h30 h29 h20 h19 h31)))))
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h24 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h26 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h21 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31)))
  (fun h8 => avoid 5 4 7 1 8 0 6 (!k) (by decide) h27 h29 h14 h15 h8 h6 h31)))
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 4 7 2 6 1 8 (!k) (by decide) h27 h29 h20 h19 h13 h15 h33)))
  (fun h5 => avoid 5 0 8 1 7 2 6 (!k) (by decide) h5 h8 h15 h14 h20 h19 h31))
  (fun h6 => avoid 5 4 7 1 8 0 6 (!k) (by decide) h27 h29 h14 h15 h8 h6 h31)))
  (fun h30 => avoid 5 4 8 1 7 2 6 (!k) (by decide) h27 h30 h15 h14 h20 h19 h31))
  (fun h21 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31))))
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 4 6 2 7 1 8 (!k) (by decide) h27 h28 h19 h20 h14 h15 h33)))
  (fun h24 => avoid 5 3 6 4 7 1 8 (!k) (by decide) h23 h24 h28 h29 h14 h15 h33)))
  (fun h6 => avoid 5 0 6 4 7 1 8 (!k) (by decide) h5 h6 h28 h29 h14 h15 h33)))
  (fun h8 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31)))
  (fun h12 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h33 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 4 6 2 7 1 8 (!k) (by decide) h27 h28 h19 h20 h14 h15 h33)))
  (fun h24 => avoid 5 3 6 4 7 1 8 (!k) (by decide) h23 h24 h28 h29 h14 h15 h33)))
  (fun h6 => avoid 5 1 8 0 6 4 7 (!k) (by decide) h12 h15 h8 h6 h28 h29 h32))
  (fun h5 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31))))
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 4 6 2 7 1 8 (!k) (by decide) h27 h28 h19 h20 h14 h15 h33)))
  (fun h6 => avoid 5 0 6 4 7 1 8 (!k) (by decide) h5 h6 h28 h29 h14 h15 h33))))
  (fun h24 => avoid 5 1 8 3 6 4 7 (!k) (by decide) h12 h15 h26 h24 h28 h29 h32))
  (fun h23 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31)))
  (fun h21 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h12 h15 h21 h20 h29 h28 h31))))
  (fun h18 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => avoid 5 2 7 4 6 1 8 (!k) (by decide) h18 h20 h29 h28 h13 h15 h33))
  (fun h19 => avoid 5 2 6 4 7 1 8 (!k) (by decide) h18 h19 h28 h29 h14 h15 h33)))
  (fun h5 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31))
  (fun h6 => avoid 5 2 7 1 8 0 6 (!k) (by decide) h18 h20 h14 h15 h8 h6 h31)))
  (fun h21 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h18 h21 h15 h14 h29 h28 h31))
  (fun h30 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h18 h20 h14 h15 h30 h28 h31))))))
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 2 3 4 0 1 5 k (by decide) h21 h16 h22 h4 h1 h12 h33)
  (fun h33 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => avoid 5 0 6 4 7 1 8 (!k) (by decide) h5 h6 h28 h29 h14 h15 h33))
  (fun h20 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33)))
  (fun h21 => avoid 5 0 6 2 8 1 7 (!k) (by decide) h5 h6 h19 h21 h15 h14 h32))))
  (fun h12 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => avoid 5 4 6 0 8 1 7 (!k) (by decide) h27 h28 h6 h8 h15 h14 h32))
  (fun h18 => avoid 5 2 6 0 8 1 7 (!k) (by decide) h18 h19 h6 h8 h15 h14 h32)))
  (fun h20 => avoid 5 1 7 2 6 0 8 (!k) (by decide) h12 h14 h20 h19 h6 h8 h33))))
  (fun h30 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => avoid 5 2 6 4 8 1 7 (!k) (by decide) h18 h19 h28 h30 h15 h14 h32))
  (fun h5 => avoid 5 0 6 4 8 1 7 (!k) (by decide) h5 h6 h28 h30 h15 h14 h32)))
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => avoid 5 4 8 1 7 2 6 (!k) (by decide) h27 h30 h15 h14 h20 h19 h31))
  (fun h18 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h18 h20 h14 h15 h30 h28 h31))))
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h12 h14 h25 h26 h30 h28 h31))
  (fun h21 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31))
  (fun h8 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31))))
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31))
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31))
  (fun h8 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31))))))
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 4 0 1 2 3 6 k (by decide) h30 h4 h1 h9 h16 h24 h35)
  (fun h35 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 6 1 7 (!k) (by decide) h18 h21 h8 h6 h13 h14 h32)))
  (fun h19 => avoid 6 2 5 0 8 1 7 (!k) (by decide) h19 h18 h5 h8 h15 h14 h34)))
  (fun h20 => avoid 6 1 7 2 5 0 8 (!k) (by decide) h13 h14 h20 h18 h5 h8 h35))))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => avoid 6 0 5 2 7 1 8 (!k) (by decide) h6 h5 h18 h20 h14 h15 h35)))
  (fun h8 => avoid 6 1 8 0 5 2 7 (!k) (by decide) h13 h15 h8 h5 h18 h20 h34))
  (fun h28 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h18 h20 h14 h15 h30 h28 h31))))
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h21 => avoid 5 2 8 4 7 1 6 (!k) (by decide) h18 h21 h30 h29 h14 h13 h31))
  (fun h8 => avoid 5 0 8 4 7 1 6 (!k) (by decide) h5 h8 h30 h29 h14 h13 h31))))
  (fun h26 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 2 6 1 8 3 7 (!k) (by decide) h18 h19 h13 h15 h26 h25 h32))
  (fun h6 => avoid 5 0 6 1 8 3 7 (!k) (by decide) h5 h6 h13 h15 h26 h25 h32))))))
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 4 0 1 2 3 5 k (by decide) h29 h4 h1 h9 h16 h23 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => avoid 5 1 8 0 6 2 7 (!k) (by decide) h12 h15 h8 h6 h19 h20 h32))
  (fun h26 => avoid 5 1 8 3 7 2 6 (!k) (by decide) h12 h15 h26 h25 h20 h19 h31)))
  (fun h5 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33))))
  (fun h28 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 4 6 1 8 3 7 (!k) (by decide) h27 h28 h13 h15 h26 h25 h32))
  (fun h21 => avoid 5 4 6 1 8 2 7 (!k) (by decide) h27 h28 h13 h15 h21 h20 h32))))
  (fun h30 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => avoid 6 0 5 4 8 1 7 (!k) (by decide) h6 h5 h27 h30 h15 h14 h34)))
  (fun h18 => avoid 6 1 8 4 5 2 7 (!k) (by decide) h13 h15 h30 h27 h18 h20 h34))
  (fun h19 => avoid 5 4 8 1 7 2 6 (!k) (by decide) h27 h30 h15 h14 h20 h19 h31))))))
  (fun h29 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 3 4 0 1 2 8 k (by decide) h24 h22 h4 h1 h9 h21 h35)
  (fun h35 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 6 2 5 4 7 1 8 (!k) (by decide) h19 h18 h27 h29 h14 h15 h35)))
  (fun h5 => avoid 6 1 7 4 5 0 8 (!k) (by decide) h13 h14 h29 h27 h5 h8 h35))
  (fun h6 => avoid 5 4 7 1 8 0 6 (!k) (by decide) h27 h29 h14 h15 h8 h6 h31))))
  (fun h21 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 3 4 0 1 2 6 k (by decide) h26 h22 h4 h1 h9 h19 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => avoid 6 0 5 4 7 1 8 (!k) (by decide) h6 h5 h27 h29 h14 h15 h35))))
  (fun h18 => avoid 6 1 8 2 5 4 7 (!k) (by decide) h13 h15 h21 h18 h27 h29 h34)))
  (fun h20 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31))
  (fun h19 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31)))
  (fun h26 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h27 h29 h25 h26 h15 h13 h31))))
  (fun h23 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 4 0 1 2 3 6 k (by decide) h30 h4 h1 h9 h16 h24 h35)
  (fun h35 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31)))
  (fun h6 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31)))
  (fun h26 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 5 2 7 3 8 1 6 (!k) (by decide) h18 h20 h25 h26 h15 h13 h31)))
  (fun h27 => avoid 5 4 6 1 8 3 7 (!k) (by decide) h27 h28 h13 h15 h26 h25 h32)))
  (fun h29 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31)))
  (fun h5 => avoid 6 0 5 3 7 1 8 (!k) (by decide) h6 h5 h23 h25 h14 h15 h35)))
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31)))
  (fun h27 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h27 h29 h25 h26 h15 h13 h31)))
  (fun h18 => avoid 6 2 5 3 8 1 7 (!k) (by decide) h19 h18 h23 h26 h15 h14 h34)))
  (fun h20 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31))
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31)))))
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => avoid 6 2 5 3 7 1 8 (!k) (by decide) h19 h18 h23 h25 h14 h15 h35)))
  (fun h5 => avoid 6 0 5 3 7 1 8 (!k) (by decide) h6 h5 h23 h25 h14 h15 h35)))
  (fun h8 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31)))
  (fun h27 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h13 h15 h30 h27 h23 h25 h34)))
  (fun h28 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => avoid 5 3 7 4 8 1 6 (!k) (by decide) h23 h25 h29 h30 h15 h13 h31)))
  (fun h20 => avoid 5 3 6 2 7 1 8 (!k) (by decide) h23 h24 h19 h20 h14 h15 h33))
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31))))
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h21 => avoid 5 1 8 2 7 3 6 (!k) (by decide) h12 h15 h21 h20 h25 h24 h31)))
  (fun h29 => avoid 5 3 6 4 7 1 8 (!k) (by decide) h23 h24 h28 h29 h14 h15 h33))
  (fun h30 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))))
  (fun h6 => avoid 5 0 6 3 7 1 8 (!k) (by decide) h5 h6 h24 h25 h14 h15 h33)))
  (fun h8 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31))))
  (fun h6 => avoid 5 1 8 0 6 3 7 (!k) (by decide) h12 h15 h8 h6 h24 h25 h32)))
  (fun h5 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h19 => avoid 5 2 6 3 7 1 8 (!k) (by decide) h18 h19 h24 h25 h14 h15 h33)))
  (fun h26 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31)))
  (fun h6 => avoid 5 0 6 3 8 1 7 (!k) (by decide) h5 h6 h24 h26 h15 h14 h32)))
  (fun h12 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))
  (fun h28 => avoid 5 1 8 3 7 4 6 (!k) (by decide) h12 h15 h26 h25 h29 h28 h31))
  (fun h30 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31))))
  (fun h19 => avoid 5 2 6 3 8 1 7 (!k) (by decide) h18 h19 h24 h26 h15 h14 h32))
  (fun h20 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31)))
  (fun h21 => avoid 5 2 8 1 7 3 6 (!k) (by decide) h18 h21 h15 h14 h25 h24 h31))))
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 0 1 2 3 4 8 k (by decide) h7 h1 h9 h16 h22 h30 h36)
  (fun h36 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => avoid 5 1 7 3 6 2 8 (!k) (by decide) h12 h14 h25 h24 h19 h21 h33))
  (fun h6 => avoid 5 1 7 3 6 0 8 (!k) (by decide) h12 h14 h25 h24 h6 h8 h33)))
  (fun h18 => avoid 5 2 8 1 7 3 6 (!k) (by decide) h18 h21 h15 h14 h25 h24 h31))))
  (fun h5 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h26 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31)))
  (fun h6 => avoid 5 0 6 3 8 1 7 (!k) (by decide) h5 h6 h24 h26 h15 h14 h32))))
  (fun h12 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))
  (fun h19 => avoid 5 1 8 3 7 2 6 (!k) (by decide) h12 h15 h26 h25 h20 h19 h31))
  (fun h21 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31)))
  (fun h18 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31)))
  (fun h29 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h28 => splitEdge (e 5 8) k
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h12 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h12 => avoid 7 3 6 4 5 1 8 (!k) (by decide) h25 h24 h28 h27 h12 h15 h36))
  (fun h8 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h33 => avoid 5 4 6 3 7 1 8 (!k) (by decide) h27 h28 h24 h25 h14 h15 h33))))
  (fun h30 => avoid 5 4 8 1 7 3 6 (!k) (by decide) h27 h30 h15 h14 h25 h24 h31)))))))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h15 => splitEdge (e 3 8) k
  (fun h26 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 2 6 4 8 3 7 (!k) (by decide) h18 h19 h28 h30 h26 h25 h32))
  (fun h29 => avoid 5 2 6 3 8 4 7 (!k) (by decide) h18 h19 h24 h26 h30 h29 h32)))
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 1 8 3 6 4 7 (!k) (by decide) h12 h15 h26 h24 h28 h29 h32))
  (fun h20 => avoid 5 1 8 3 6 2 7 (!k) (by decide) h12 h15 h26 h24 h19 h20 h32))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31))
  (fun h25 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31))))))
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h18 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 6 0 7 2 5 4 8 (!k) (by decide) h6 h7 h20 h18 h27 h30 h35))
  (fun h25 => avoid 5 4 8 3 7 0 6 (!k) (by decide) h27 h30 h26 h25 h7 h6 h31))))
  (fun h23 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h19 => avoid 6 2 7 0 5 3 8 (!k) (by decide) h19 h20 h7 h5 h23 h26 h35)))
  (fun h28 => avoid 5 3 8 4 6 0 7 (!k) (by decide) h23 h26 h30 h28 h6 h7 h32)))
  (fun h18 => avoid 6 0 7 2 5 3 8 (!k) (by decide) h6 h7 h20 h18 h23 h26 h35)))
  (fun h29 => avoid 5 3 8 4 7 0 6 (!k) (by decide) h23 h26 h30 h29 h7 h6 h31)))
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31))
  (fun h25 => avoid 5 1 8 3 7 0 6 (!k) (by decide) h12 h15 h26 h25 h7 h6 h31)))))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 6 1 8 3 5 4 7 (!k) (by decide) h13 h15 h26 h23 h27 h29 h34)))
  (fun h20 => avoid 6 1 8 3 5 2 7 (!k) (by decide) h13 h15 h26 h23 h18 h20 h34)))
  (fun h6 => avoid 5 3 8 1 6 0 7 (!k) (by decide) h23 h26 h15 h13 h6 h7 h32))))
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => avoid 5 1 6 3 8 4 7 (!k) (by decide) h12 h13 h24 h26 h30 h29 h32))
  (fun h19 => avoid 5 1 8 4 7 2 6 (!k) (by decide) h12 h15 h30 h29 h20 h19 h31))))
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => avoid 5 2 6 1 8 3 7 (!k) (by decide) h18 h19 h13 h15 h26 h25 h32)))
  (fun h27 => avoid 6 1 5 4 8 3 7 (!k) (by decide) h13 h12 h27 h30 h26 h25 h34))
  (fun h28 => avoid 5 1 6 4 8 3 7 (!k) (by decide) h12 h13 h28 h30 h26 h25 h32))))
  (fun h6 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31))
  (fun h25 => avoid 5 1 8 3 7 0 6 (!k) (by decide) h12 h15 h26 h25 h7 h6 h31)))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))
  (fun h25 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31))))
  (fun h14 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => avoid 5 2 6 4 8 1 7 (!k) (by decide) h18 h19 h28 h30 h15 h14 h32)))
  (fun h20 => avoid 5 1 7 2 6 4 8 (!k) (by decide) h12 h14 h20 h19 h28 h30 h33))))
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31))
  (fun h20 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31))
  (fun h25 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))
  (fun h5 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31))))
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => avoid 5 2 6 0 7 1 8 (!k) (by decide) h18 h19 h6 h7 h14 h15 h33)))
  (fun h28 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31))))
  (fun h27 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31))
  (fun h23 => avoid 5 3 8 1 7 0 6 (!k) (by decide) h23 h26 h15 h14 h7 h6 h31)))
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => avoid 5 3 6 4 8 1 7 (!k) (by decide) h23 h24 h28 h30 h15 h14 h32)))
  (fun h19 => avoid 5 2 6 3 8 1 7 (!k) (by decide) h18 h19 h24 h26 h15 h14 h32)))
  (fun h6 => avoid 5 1 8 3 6 0 7 (!k) (by decide) h12 h15 h26 h24 h6 h7 h32)))
  (fun h29 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31)))
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 4 8 3 6 1 7 (!k) (by decide) h27 h30 h26 h24 h13 h14 h32))
  (fun h28 => avoid 5 4 6 3 8 1 7 (!k) (by decide) h27 h28 h24 h26 h15 h14 h32)))
  (fun h6 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31))
  (fun h29 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h5 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))))))
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => avoid 5 3 6 1 8 2 7 (!k) (by decide) h23 h24 h13 h15 h21 h20 h32)))
  (fun h25 => avoid 5 1 8 2 6 3 7 (!k) (by decide) h12 h15 h21 h19 h24 h25 h32)))
  (fun h27 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => avoid 5 4 8 1 6 3 7 (!k) (by decide) h27 h30 h15 h13 h24 h25 h32))
  (fun h20 => avoid 5 4 8 1 6 2 7 (!k) (by decide) h27 h30 h15 h13 h19 h20 h32))))
  (fun h5 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31))
  (fun h14 => avoid 5 0 7 1 8 2 6 (!k) (by decide) h5 h7 h14 h15 h21 h19 h31))))))
  (fun h6 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => avoid 6 0 7 3 5 1 8 (!k) (by decide) h6 h7 h25 h23 h12 h15 h35)))
  (fun h20 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h12 h15 h21 h20 h7 h6 h31)))
  (fun h18 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => avoid 5 3 6 0 7 2 8 (!k) (by decide) h23 h24 h6 h7 h20 h21 h33)))
  (fun h13 => avoid 5 2 7 0 6 1 8 (!k) (by decide) h18 h20 h7 h6 h13 h15 h33))
  (fun h12 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h12 h15 h21 h20 h7 h6 h31)))
  (fun h14 => avoid 5 2 8 1 7 0 6 (!k) (by decide) h18 h21 h15 h14 h7 h6 h31))))
  (fun h27 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 4 8 2 7 0 6 (!k) (by decide) h27 h30 h21 h20 h7 h6 h31))
  (fun h14 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31)))))
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => avoid 6 4 8 2 5 1 7 (!k) (by decide) h28 h30 h21 h18 h12 h14 h34))
  (fun h20 => avoid 6 4 8 1 5 2 7 (!k) (by decide) h28 h30 h15 h12 h18 h20 h34))))
  (fun h6 => avoid 5 1 8 4 6 0 7 (!k) (by decide) h12 h15 h30 h28 h6 h7 h32)))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h34 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 3 7 2 8 4 6 (!k) (by decide) h23 h25 h20 h21 h30 h28 h31)))
  (fun h12 => avoid 6 4 5 1 8 2 7 (!k) (by decide) h28 h27 h12 h15 h21 h20 h34)))
  (fun h14 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))
  (fun h20 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h12 h14 h20 h21 h30 h28 h31)))
  (fun h18 => avoid 6 4 5 2 8 1 7 (!k) (by decide) h28 h27 h18 h21 h15 h14 h34))))
  (fun h6 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 4 8 2 7 0 6 (!k) (by decide) h27 h30 h21 h20 h7 h6 h31))
  (fun h14 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31)))))
  (fun h5 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31))
  (fun h14 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31))))
  (fun h29 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => avoid 5 3 6 1 8 4 7 (!k) (by decide) h23 h24 h13 h15 h30 h29 h32)))
  (fun h25 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31)))
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => avoid 5 2 8 4 7 3 6 (!k) (by decide) h18 h21 h30 h29 h25 h24 h31))
  (fun h14 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h18 h21 h15 h14 h29 h28 h31))
  (fun h20 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))))
  (fun h5 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31)))
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => avoid 5 3 6 0 7 4 8 (!k) (by decide) h23 h24 h6 h7 h29 h30 h33)))
  (fun h13 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))))
  (fun h18 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31))
  (fun h12 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31)))
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => avoid 5 3 6 2 8 4 7 (!k) (by decide) h23 h24 h19 h21 h30 h29 h32))
  (fun h13 => avoid 5 2 6 1 8 4 7 (!k) (by decide) h18 h19 h13 h15 h30 h29 h32)))
  (fun h14 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31))))
  (fun h6 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31)))
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 1 8 2 6 4 7 (!k) (by decide) h12 h15 h21 h19 h28 h29 h32))
  (fun h13 => avoid 5 1 6 2 8 4 7 (!k) (by decide) h12 h13 h19 h21 h30 h29 h32)))
  (fun h6 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31))
  (fun h14 => avoid 5 1 7 4 8 2 6 (!k) (by decide) h12 h14 h29 h30 h21 h19 h31)))
  (fun h5 => avoid 5 0 7 4 8 2 6 (!k) (by decide) h5 h7 h29 h30 h21 h19 h31))))))
  (fun h26 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h27 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 1 2 3 4 0 8 k (by decide) h14 h9 h16 h22 h4 h8 h36)
  (fun h36 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 4 6 2 8 3 7 (!k) (by decide) h27 h28 h19 h21 h26 h25 h32)))
  (fun h29 => avoid 6 2 8 3 5 4 7 (!k) (by decide) h19 h21 h26 h23 h27 h29 h34)))
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h9 h16 h22 h30 h35)
  (fun h35 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 6 1 5 4 7 3 8 (!k) (by decide) h13 h12 h27 h29 h25 h26 h35)))
  (fun h30 => avoid 6 1 5 4 8 3 7 (!k) (by decide) h13 h12 h27 h30 h26 h25 h34)))
  (fun h20 => avoid 6 1 5 3 8 2 7 (!k) (by decide) h13 h12 h23 h26 h21 h20 h34))))
  (fun h6 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 6 0 7 4 5 3 8 (!k) (by decide) h6 h7 h29 h27 h23 h26 h35)))
  (fun h13 => avoid 7 0 6 1 5 3 8 (!k) (by decide) h7 h6 h13 h12 h23 h26 h36))
  (fun h20 => avoid 5 3 8 2 7 0 6 (!k) (by decide) h23 h26 h21 h20 h7 h6 h31)))))
  (fun h14 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => splitEdge (e 7 8) k
  (fun h36 => splitEdge (e 4 7) k
  (fun h29 => avoid 8 0 1 2 3 4 7 k (by decide) h8 h1 h9 h16 h22 h29 h36)
  (fun h29 => splitEdge (e 1 8) k
  (fun h15 => avoid 7 2 3 4 0 1 8 k (by decide) h20 h16 h22 h4 h1 h15 h36)
  (fun h15 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h36 => avoid 7 1 5 4 6 3 8 (!k) (by decide) h14 h12 h27 h28 h24 h26 h36))))
  (fun h20 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31)))
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => avoid 6 0 7 1 5 3 8 (!k) (by decide) h6 h7 h14 h12 h23 h26 h35))
  (fun h15 => avoid 5 3 8 1 7 0 6 (!k) (by decide) h23 h26 h15 h14 h7 h6 h31)))
  (fun h19 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => splitEdge (e 4 7) k
  (fun h29 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31))
  (fun h30 => avoid 5 1 7 4 8 2 6 (!k) (by decide) h12 h14 h29 h30 h21 h19 h31)))
  (fun h34 => avoid 6 2 8 3 5 1 7 (!k) (by decide) h19 h21 h26 h23 h12 h14 h34))
  (fun h6 => avoid 5 3 8 2 6 0 7 (!k) (by decide) h23 h26 h21 h19 h6 h7 h32)))
  (fun h25 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31)))))))
  (fun h18 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 5 4 8 3 6 2 7 (!k) (by decide) h27 h30 h26 h24 h19 h20 h32))
  (fun h15 => avoid 5 3 6 1 8 2 7 (!k) (by decide) h23 h24 h13 h15 h21 h20 h32)))
  (fun h29 => avoid 6 2 8 3 5 4 7 (!k) (by decide) h19 h21 h26 h23 h27 h29 h34))))
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 5 1 6 3 8 2 7 (!k) (by decide) h12 h13 h24 h26 h21 h20 h32))
  (fun h25 => avoid 5 1 6 2 8 3 7 (!k) (by decide) h12 h13 h19 h21 h26 h25 h32)))))
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 4 7) k
  (fun h29 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => avoid 5 4 0 1 2 3 7 k (by decide) h27 h4 h1 h9 h16 h25 h32)
  (fun h27 => avoid 6 1 7 4 5 2 8 (!k) (by decide) h13 h14 h29 h27 h18 h21 h35)))
  (fun h32 => avoid 5 2 8 3 6 1 7 (!k) (by decide) h18 h21 h26 h24 h13 h14 h32))
  (fun h25 => avoid 5 2 8 3 7 1 6 (!k) (by decide) h18 h21 h26 h25 h14 h13 h31)))))))
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h34 => splitEdge (e 7 8) k
  (fun h36 => avoid 8 0 1 2 3 4 7 k (by decide) h8 h1 h9 h16 h22 h29 h36)
  (fun h36 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 1 8 3 6 2 7 (!k) (by decide) h12 h15 h26 h24 h19 h20 h32))))
  (fun h30 => avoid 6 4 8 3 5 2 7 (!k) (by decide) h28 h30 h26 h23 h18 h20 h34))
  (fun h13 => avoid 6 1 5 3 8 2 7 (!k) (by decide) h13 h12 h23 h26 h21 h20 h34)))
  (fun h14 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => avoid 6 3 8 2 5 1 7 (!k) (by decide) h24 h26 h21 h18 h12 h14 h34))
  (fun h19 => avoid 6 2 8 3 5 1 7 (!k) (by decide) h19 h21 h26 h23 h12 h14 h34)))))
  (fun h27 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => avoid 6 4 5 3 8 2 7 (!k) (by decide) h28 h27 h23 h26 h21 h20 h34)))
  (fun h12 => avoid 7 1 5 4 6 2 8 (!k) (by decide) h14 h12 h27 h28 h19 h21 h36)))
  (fun h13 => avoid 7 1 6 4 5 2 8 (!k) (by decide) h14 h13 h28 h27 h18 h21 h36)))
  (fun h25 => avoid 6 4 5 2 8 3 7 (!k) (by decide) h28 h27 h18 h21 h26 h25 h34))))))
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 1 2 3 4 0 8 k (by decide) h14 h9 h16 h22 h4 h8 h36)
  (fun h36 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 5 3 8 2 7 4 6 (!k) (by decide) h23 h26 h21 h20 h29 h28 h31)))
  (fun h12 => avoid 7 4 6 1 5 2 8 (!k) (by decide) h29 h28 h13 h12 h18 h21 h36))))
  (fun h24 => avoid 5 2 8 3 6 4 7 (!k) (by decide) h18 h21 h26 h24 h28 h29 h32)))
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 1 2 3 4 0 6 k (by decide) h15 h9 h16 h22 h4 h6 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 3 8 2 6 4 7 (!k) (by decide) h23 h26 h21 h19 h28 h29 h32))
  (fun h24 => avoid 5 2 8 3 6 4 7 (!k) (by decide) h18 h21 h26 h24 h28 h29 h32)))
  (fun h20 => avoid 5 3 8 2 7 4 6 (!k) (by decide) h23 h26 h21 h20 h29 h28 h31)))
  (fun h12 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h28 h29 h14 h12 h18 h21 h35)))
  (fun h15 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h18 h21 h15 h14 h29 h28 h31)))
  (fun h25 => avoid 5 2 8 3 7 4 6 (!k) (by decide) h18 h21 h26 h25 h29 h28 h31))))
  (fun h6 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h33 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h19 => avoid 5 1 7 0 6 2 8 (!k) (by decide) h12 h14 h7 h6 h19 h21 h33))
  (fun h13 => avoid 5 1 6 0 7 2 8 (!k) (by decide) h12 h13 h6 h7 h20 h21 h33)))
  (fun h23 => avoid 5 3 8 2 7 0 6 (!k) (by decide) h23 h26 h21 h20 h7 h6 h31))))
  (fun h15 => avoid 5 2 8 1 7 0 6 (!k) (by decide) h18 h21 h15 h14 h7 h6 h31)))
  (fun h24 => avoid 5 2 8 3 6 0 7 (!k) (by decide) h18 h21 h26 h24 h6 h7 h32)))
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h12 h15 h21 h20 h7 h6 h31)))
  (fun h27 => avoid 6 0 7 4 5 2 8 (!k) (by decide) h6 h7 h29 h27 h18 h21 h35)))
  (fun h13 => avoid 5 2 8 1 6 0 7 (!k) (by decide) h18 h21 h15 h13 h6 h7 h32)))
  (fun h14 => avoid 5 2 8 1 7 0 6 (!k) (by decide) h18 h21 h15 h14 h7 h6 h31)))
  (fun h30 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31)))
  (fun h25 => avoid 5 2 8 3 7 0 6 (!k) (by decide) h18 h21 h26 h25 h7 h6 h31))))
  (fun h5 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => avoid 5 0 7 1 6 4 8 (!k) (by decide) h5 h7 h14 h13 h28 h30 h33)))
  (fun h18 => avoid 6 4 8 2 5 0 7 (!k) (by decide) h28 h30 h21 h18 h5 h7 h34)))
  (fun h25 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31))
  (fun h20 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31)))
  (fun h15 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 0 7 4 6 1 8 (!k) (by decide) h5 h7 h29 h28 h13 h15 h33)))
  (fun h30 => avoid 5 1 8 4 6 0 7 (!k) (by decide) h12 h15 h30 h28 h6 h7 h32)))
  (fun h23 => avoid 5 3 8 1 6 0 7 (!k) (by decide) h23 h26 h15 h13 h6 h7 h32)))
  (fun h18 => avoid 6 1 8 2 5 0 7 (!k) (by decide) h13 h15 h21 h18 h5 h7 h34)))
  (fun h25 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31))
  (fun h20 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31))))))
  (fun h24 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 2 3 4 0 1 7 k (by decide) h19 h16 h22 h4 h1 h14 h34)
  (fun h34 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 5 0 7 4 6 3 8 (!k) (by decide) h5 h7 h29 h28 h24 h26 h33)))
  (fun h12 => avoid 6 3 8 1 5 0 7 (!k) (by decide) h24 h26 h15 h12 h5 h7 h34))
  (fun h13 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))
  (fun h30 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31)))))
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 0 7 1 6 3 8 (!k) (by decide) h5 h7 h14 h13 h24 h26 h33)))
  (fun h18 => avoid 6 3 7 0 5 2 8 (!k) (by decide) h24 h25 h7 h5 h18 h21 h35))
  (fun h28 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31)))
  (fun h29 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31))))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))
  (fun h20 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h19 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 5 0 7 4 8 2 6 (!k) (by decide) h5 h7 h29 h30 h21 h19 h31)))
  (fun h15 => avoid 5 0 7 1 8 2 6 (!k) (by decide) h5 h7 h14 h15 h21 h19 h31)))
  (fun h20 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 4 0 1 2 3 6 k (by decide) h30 h4 h1 h9 h16 h24 h35)
  (fun h35 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 6 4 5 0 7 2 8 (!k) (by decide) h28 h27 h5 h7 h20 h21 h35)))
  (fun h12 => avoid 6 2 7 0 5 1 8 (!k) (by decide) h19 h20 h7 h5 h12 h15 h35))
  (fun h13 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31)))
  (fun h23 => avoid 6 2 7 0 5 3 8 (!k) (by decide) h19 h20 h7 h5 h23 h26 h35)))
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 4 0 1 2 3 7 k (by decide) h28 h4 h1 h9 h16 h25 h34)
  (fun h34 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 6 1 5 0 7 2 8 (!k) (by decide) h13 h12 h5 h7 h20 h21 h35))))
  (fun h27 => avoid 6 2 8 4 5 0 7 (!k) (by decide) h19 h21 h30 h27 h5 h7 h34))
  (fun h23 => avoid 6 2 8 3 5 0 7 (!k) (by decide) h19 h21 h26 h23 h5 h7 h34)))
  (fun h28 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31)))
  (fun h24 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h25 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h25 h26 h21 h19 h31))))))
  (fun h8 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h28 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => avoid 5 1 6 4 8 0 7 (!k) (by decide) h12 h13 h28 h30 h8 h7 h32))
  (fun h26 => avoid 5 1 6 0 8 3 7 (!k) (by decide) h12 h13 h6 h8 h26 h25 h32))
  (fun h21 => avoid 5 1 6 0 8 2 7 (!k) (by decide) h12 h13 h6 h8 h21 h20 h32)))
  (fun h23 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h23 h25 h20 h21 h8 h6 h31))
  (fun h30 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))
  (fun h15 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31))))
  (fun h18 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 5 2 7 3 8 0 6 (!k) (by decide) h18 h20 h25 h26 h8 h6 h31))
  (fun h30 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h18 h20 h7 h8 h30 h28 h31))
  (fun h15 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))))
  (fun h29 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31))))
  (fun h25 => avoid 5 3 7 4 6 0 8 (!k) (by decide) h23 h25 h29 h28 h6 h8 h33))
  (fun h26 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h12 => avoid 5 1 6 4 7 0 8 (!k) (by decide) h12 h13 h28 h29 h7 h8 h33)))
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => avoid 5 0 8 3 7 4 6 (!k) (by decide) h5 h8 h26 h25 h29 h28 h31)))
  (fun h20 => avoid 5 2 7 4 6 0 8 (!k) (by decide) h18 h20 h29 h28 h6 h8 h33))
  (fun h12 => avoid 5 1 6 4 7 0 8 (!k) (by decide) h12 h13 h28 h29 h7 h8 h33)))
  (fun h23 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h21 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31)))
  (fun h15 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h20 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))
  (fun h32 => avoid 5 0 8 1 6 4 7 (!k) (by decide) h5 h8 h15 h13 h28 h29 h32)))
  (fun h12 => avoid 5 1 8 0 7 4 6 (!k) (by decide) h12 h15 h8 h7 h29 h28 h31))
  (fun h27 => avoid 5 4 7 0 8 1 6 (!k) (by decide) h27 h29 h7 h8 h15 h13 h31))))
  (fun h14 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))
  (fun h20 => avoid 5 2 7 1 6 0 8 (!k) (by decide) h18 h20 h14 h13 h6 h8 h33))
  (fun h21 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31)))
  (fun h29 => avoid 5 1 6 4 7 0 8 (!k) (by decide) h12 h13 h28 h29 h7 h8 h33))))
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31))
  (fun h20 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31)))
  (fun h18 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31))))
  (fun h25 => avoid 5 3 7 1 6 0 8 (!k) (by decide) h23 h25 h14 h13 h6 h8 h33)))
  (fun h26 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31)))
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => splitEdge (e 3 5) k
  (fun h23 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 5) k
  (fun h18 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31)))
  (fun h26 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31)))
  (fun h33 => avoid 5 4 6 1 7 0 8 (!k) (by decide) h27 h28 h13 h14 h7 h8 h33)))
  (fun h30 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h18 h20 h7 h8 h30 h28 h31)))
  (fun h32 => avoid 5 0 8 4 6 1 7 (!k) (by decide) h5 h8 h30 h28 h13 h14 h32)))
  (fun h27 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31))
  (fun h12 => avoid 5 1 7 0 8 4 6 (!k) (by decide) h12 h14 h7 h8 h30 h28 h31)))))))
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 3 4 0 1 2 6 k (by decide) h26 h22 h4 h1 h9 h19 h35)
  (fun h35 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 3 4 0 1 2 6 k (by decide) h25 h22 h4 h1 h9 h19 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31))))
  (fun h29 => avoid 6 1 5 4 7 0 8 (!k) (by decide) h13 h12 h27 h29 h7 h8 h35))
  (fun h30 => avoid 6 1 5 4 8 0 7 (!k) (by decide) h13 h12 h27 h30 h8 h7 h34))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => avoid 6 4 5 0 8 2 7 (!k) (by decide) h28 h27 h5 h8 h21 h20 h34)))
  (fun h14 => avoid 6 4 5 1 7 0 8 (!k) (by decide) h28 h27 h12 h14 h7 h8 h35))
  (fun h15 => avoid 6 4 5 1 8 0 7 (!k) (by decide) h28 h27 h12 h15 h8 h7 h34))))))
  (fun h23 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 6 3 5 4 7 0 8 (!k) (by decide) h24 h23 h27 h29 h7 h8 h35)))
  (fun h14 => avoid 6 3 5 0 8 1 7 (!k) (by decide) h24 h23 h5 h8 h15 h14 h34)))
  (fun h12 => avoid 6 3 5 1 8 0 7 (!k) (by decide) h24 h23 h12 h15 h8 h7 h34)))
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => avoid 6 3 5 1 7 0 8 (!k) (by decide) h24 h23 h12 h14 h7 h8 h35)))
  (fun h29 => avoid 6 3 5 0 8 4 7 (!k) (by decide) h24 h23 h5 h8 h30 h29 h34)))
  (fun h27 => avoid 6 3 5 4 8 0 7 (!k) (by decide) h24 h23 h27 h30 h8 h7 h34))))
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))
  (fun h28 => avoid 5 1 7 0 8 4 6 (!k) (by decide) h12 h14 h7 h8 h30 h28 h31)))
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))
  (fun h28 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31)))
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => avoid 5 3 6 1 8 0 7 (!k) (by decide) h23 h24 h13 h15 h8 h7 h32))
  (fun h6 => avoid 5 3 6 0 8 1 7 (!k) (by decide) h23 h24 h6 h8 h15 h14 h32)))
  (fun h12 => avoid 6 3 5 1 8 0 7 (!k) (by decide) h24 h23 h12 h15 h8 h7 h34)))))
  (fun h21 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31))
  (fun h13 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31)))))
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => avoid 6 0 8 4 5 2 7 (!k) (by decide) h6 h8 h30 h27 h18 h20 h34)))
  (fun h12 => avoid 6 0 8 1 5 2 7 (!k) (by decide) h6 h8 h15 h12 h18 h20 h34)))
  (fun h13 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))
  (fun h21 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31)))
  (fun h12 => avoid 6 1 5 2 8 0 7 (!k) (by decide) h13 h12 h18 h21 h8 h7 h34))
  (fun h14 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31))))
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h13 => avoid 6 1 5 0 8 2 7 (!k) (by decide) h13 h12 h5 h8 h21 h20 h34))))
  (fun h27 => avoid 6 4 5 2 8 0 7 (!k) (by decide) h28 h27 h18 h21 h8 h7 h34))
  (fun h29 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31))))
  (fun h23 => avoid 6 3 5 2 7 0 8 (!k) (by decide) h24 h23 h18 h20 h7 h8 h35)))))
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h15 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h5 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h12 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 4 0 1 2 3 5 k (by decide) h29 h4 h1 h9 h16 h23 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 3 7 0 8 (!k) (by decide) h12 h13 h24 h25 h7 h8 h33))))
  (fun h28 => avoid 5 0 8 4 6 3 7 (!k) (by decide) h5 h8 h30 h28 h24 h25 h32)))
  (fun h27 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h29 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h23 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 3 7 0 8 (!k) (by decide) h12 h13 h24 h25 h7 h8 h33)))
  (fun h27 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h28 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))))
  (fun h18 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h27 => avoid 6 4 5 3 7 0 8 (!k) (by decide) h28 h27 h23 h25 h7 h8 h35))
  (fun h30 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31)))
  (fun h12 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31))
  (fun h13 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31))))))
  (fun h26 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 2 3 4 0 1 7 k (by decide) h19 h16 h22 h4 h1 h14 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31))))
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h13 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32)))
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h12 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32)))
  (fun h28 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32))
  (fun h29 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))))
  (fun h5 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h27 => avoid 5 4 6 0 8 3 7 (!k) (by decide) h27 h28 h6 h8 h26 h25 h32))
  (fun h30 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31))))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31)))
  (fun h12 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32))
  (fun h15 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))))
  (fun h18 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31))
  (fun h21 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32)))
  (fun h28 => avoid 5 0 8 3 6 4 7 (!k) (by decide) h5 h8 h26 h24 h28 h29 h32)))
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))
  (fun h28 => avoid 5 0 8 3 7 4 6 (!k) (by decide) h5 h8 h26 h25 h29 h28 h31)))
  (fun h21 => avoid 6 3 8 2 5 0 7 (!k) (by decide) h24 h26 h21 h18 h5 h7 h34))
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h27 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))
  (fun h30 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31)))))
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32)))
  (fun h13 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))))
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h5 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 3 6 4 8 0 7 (!k) (by decide) h23 h24 h28 h30 h8 h7 h32)))
  (fun h21 => avoid 5 2 8 3 6 0 7 (!k) (by decide) h18 h21 h26 h24 h6 h7 h32)))
  (fun h27 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32)))
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 3 7) k
  (fun h25 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h25 => avoid 5 4 6 0 7 3 8 (!k) (by decide) h27 h28 h6 h7 h25 h26 h33))
  (fun h32 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32))))
  (fun h18 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))))
  (fun h13 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h18 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h32 => avoid 5 0 8 3 6 1 7 (!k) (by decide) h5 h8 h26 h24 h13 h14 h32))
  (fun h25 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31)))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))
  (fun h12 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31)))))
  (fun h19 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 2 3 4 0 1 6 k (by decide) h21 h16 h22 h4 h1 h13 h35)
  (fun h35 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 6 0 8 1 5 4 7 (!k) (by decide) h6 h8 h15 h12 h27 h29 h34))
  (fun h25 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h26 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))
  (fun h14 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31)))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => avoid 6 4 5 0 8 3 7 (!k) (by decide) h28 h27 h5 h8 h26 h25 h34)))
  (fun h14 => avoid 6 4 5 1 7 0 8 (!k) (by decide) h28 h27 h12 h14 h7 h8 h35))
  (fun h15 => avoid 6 4 5 1 8 0 7 (!k) (by decide) h28 h27 h12 h15 h8 h7 h34)))))
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))
  (fun h29 => avoid 5 4 7 0 8 1 6 (!k) (by decide) h27 h29 h7 h8 h15 h13 h31)))
  (fun h30 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h34 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h6 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 1 6 0 8 4 7 (!k) (by decide) h12 h13 h6 h8 h30 h29 h32)))
  (fun h34 => avoid 6 1 5 4 8 0 7 (!k) (by decide) h13 h12 h27 h30 h8 h7 h34))
  (fun h14 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31)))))
  (fun h20 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))
  (fun h15 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31)))
  (fun h21 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 0 8 2 6 3 7 (!k) (by decide) h5 h8 h21 h19 h24 h25 h32)))
  (fun h28 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32))
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h29 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h27 h29 h7 h8 h21 h19 h31))
  (fun h14 => avoid 5 1 7 0 8 2 6 (!k) (by decide) h12 h14 h7 h8 h21 h19 h31))))))
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h33 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))
  (fun h28 => avoid 5 1 7 0 8 4 6 (!k) (by decide) h12 h14 h7 h8 h30 h28 h31)))
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))
  (fun h28 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31)))
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 3 6 4 8 0 7 (!k) (by decide) h23 h24 h28 h30 h8 h7 h32))
  (fun h13 => avoid 5 3 6 1 8 0 7 (!k) (by decide) h23 h24 h13 h15 h8 h7 h32))
  (fun h6 => avoid 5 3 6 0 8 1 7 (!k) (by decide) h23 h24 h6 h8 h15 h14 h32)))))
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))
  (fun h12 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))))
  (fun h25 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 3 7 2 6 0 8 (!k) (by decide) h23 h25 h20 h19 h6 h8 h33))
  (fun h29 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31))
  (fun h14 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31)))
  (fun h28 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))
  (fun h13 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31)))))
  (fun h21 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h27 h29 h7 h8 h21 h19 h31)))
  (fun h12 => avoid 5 1 7 0 8 2 6 (!k) (by decide) h12 h14 h7 h8 h21 h19 h31)))
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31)))
  (fun h28 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32))
  (fun h30 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))))
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31)))
  (fun h27 => avoid 5 4 6 0 8 2 7 (!k) (by decide) h27 h28 h6 h8 h21 h20 h32))))
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32))
  (fun h15 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))))
  (fun h24 => avoid 5 3 6 2 8 0 7 (!k) (by decide) h23 h24 h19 h21 h8 h7 h32)))
  (fun h25 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31))))
  (fun h26 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 5 3 8 2 6 0 7 (!k) (by decide) h23 h26 h21 h19 h6 h7 h32))
  (fun h30 => avoid 5 3 8 4 7 0 6 (!k) (by decide) h23 h26 h30 h29 h7 h6 h31))
  (fun h15 => avoid 5 3 8 1 7 0 6 (!k) (by decide) h23 h26 h15 h14 h7 h6 h31)))
  (fun h28 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h13 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))))
  (fun h25 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))
  (fun h30 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h29 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))))
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31)))
  (fun h15 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31))
  (fun h14 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31)))))
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31))
  (fun h24 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31))))
  (fun h27 => avoid 6 4 5 3 8 0 7 (!k) (by decide) h28 h27 h23 h26 h8 h7 h34))
  (fun h29 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31))))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31)))
  (fun h12 => avoid 6 1 5 3 8 0 7 (!k) (by decide) h13 h12 h23 h26 h8 h7 h34)))
  (fun h6 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31)))
  (fun h28 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h14 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))
  (fun h15 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31)))
  (fun h21 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31)))
  (fun h20 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31))))
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => avoid 5 2 6 1 7 0 8 (!k) (by decide) h18 h19 h13 h14 h7 h8 h33))
  (fun h6 => avoid 5 2 6 0 7 1 8 (!k) (by decide) h18 h19 h6 h7 h14 h15 h33)))
  (fun h5 => avoid 6 2 5 0 8 1 7 (!k) (by decide) h19 h18 h5 h8 h15 h14 h34)))
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))
  (fun h12 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31))
  (fun h5 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))))
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32)))
  (fun h12 => avoid 6 2 5 1 8 0 7 (!k) (by decide) h19 h18 h12 h15 h8 h7 h34))
  (fun h6 => avoid 5 2 6 0 7 3 8 (!k) (by decide) h18 h19 h6 h7 h25 h26 h33)))
  (fun h5 => avoid 6 2 5 0 8 3 7 (!k) (by decide) h19 h18 h5 h8 h26 h25 h34)))
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32))
  (fun h12 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31))))
  (fun h20 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 2 3 4 0 1 5 k (by decide) h21 h16 h22 h4 h1 h12 h33)
  (fun h33 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 5 4 6 2 7 0 8 (!k) (by decide) h27 h28 h19 h20 h7 h8 h33))))
  (fun h23 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31))
  (fun h12 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))
  (fun h24 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31))
  (fun h13 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))))
  (fun h30 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 2 6 4 8 0 7 (!k) (by decide) h18 h19 h28 h30 h8 h7 h32))
  (fun h13 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32))
  (fun h6 => avoid 5 2 6 0 8 1 7 (!k) (by decide) h18 h19 h6 h8 h15 h14 h32)))
  (fun h23 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31))
  (fun h28 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))
  (fun h13 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31))))
  (fun h26 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32))
  (fun h6 => avoid 5 2 6 0 8 3 7 (!k) (by decide) h18 h19 h6 h8 h26 h25 h32)))
  (fun h5 => avoid 6 2 5 0 8 3 7 (!k) (by decide) h19 h18 h5 h8 h26 h25 h34)))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h27 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31))
  (fun h23 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))
  (fun h5 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31))))))
  (fun h29 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 5 2 6 4 8 0 7 (!k) (by decide) h18 h19 h28 h30 h8 h7 h32))
  (fun h6 => avoid 5 2 6 0 8 4 7 (!k) (by decide) h18 h19 h6 h8 h30 h29 h32)))
  (fun h5 => avoid 6 2 5 0 8 4 7 (!k) (by decide) h19 h18 h5 h8 h30 h29 h34)))
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => avoid 5 2 6 3 7 0 8 (!k) (by decide) h18 h19 h24 h25 h7 h8 h33))
  (fun h26 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32)))
  (fun h27 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h5 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 2 3 4 0 1 6 k (by decide) h21 h16 h22 h4 h1 h13 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => avoid 6 2 5 1 7 0 8 (!k) (by decide) h19 h18 h12 h14 h7 h8 h35)))
  (fun h27 => avoid 6 2 5 4 8 0 7 (!k) (by decide) h19 h18 h27 h30 h8 h7 h34))
  (fun h5 => avoid 6 2 5 0 8 4 7 (!k) (by decide) h19 h18 h5 h8 h30 h29 h34)))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => splitEdge (e 1 8) k
  (fun h15 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h15 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => avoid 5 4 0 1 2 3 7 k (by decide) h27 h4 h1 h9 h16 h25 h32)
  (fun h25 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31)))
  (fun h32 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32)))
  (fun h33 => avoid 5 2 6 1 7 0 8 (!k) (by decide) h18 h19 h13 h14 h7 h8 h33))
  (fun h27 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31))
  (fun h5 => avoid 5 0 8 4 7 1 6 (!k) (by decide) h5 h8 h30 h29 h14 h13 h31)))))
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => avoid 5 3 6 2 7 0 8 (!k) (by decide) h23 h24 h19 h20 h7 h8 h33)))
  (fun h12 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))
  (fun h13 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31))))
  (fun h26 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 5 1 6 2 7 0 8 (!k) (by decide) h12 h13 h19 h20 h7 h8 h33))))
  (fun h23 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31))
  (fun h24 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h27 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))
  (fun h28 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h18 h20 h7 h8 h30 h28 h31))))
  (fun h21 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32)))
  (fun h24 => avoid 5 3 6 2 8 0 7 (!k) (by decide) h23 h24 h19 h21 h8 h7 h32))))
  (fun h5 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31)))
  (fun h27 => avoid 6 4 5 0 8 2 7 (!k) (by decide) h28 h27 h5 h8 h21 h20 h34))
  (fun h30 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31))))
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 4 0 1 2 3 8 k (by decide) h29 h4 h1 h9 h16 h26 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31)))
  (fun h23 => avoid 7 0 5 3 6 2 8 (!k) (by decide) h7 h5 h23 h24 h19 h21 h36)))
  (fun h26 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h15 => avoid 5 0 7 1 8 2 6 (!k) (by decide) h5 h7 h14 h15 h21 h19 h31))))
  (fun h13 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31))
  (fun h12 => avoid 5 1 7 0 8 2 6 (!k) (by decide) h12 h14 h7 h8 h21 h19 h31)))
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 4 0 1 2 3 5 k (by decide) h29 h4 h1 h9 h16 h23 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => avoid 5 1 8 2 6 0 7 (!k) (by decide) h12 h15 h21 h19 h6 h7 h32)))
  (fun h27 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32))
  (fun h30 => avoid 5 2 6 4 8 0 7 (!k) (by decide) h18 h19 h28 h30 h8 h7 h32))))
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 6 2 5 4 8 0 7 (!k) (by decide) h19 h18 h27 h30 h8 h7 h34)))
  (fun h15 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32))
  (fun h12 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h26 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h6 => avoid 5 2 8 3 7 0 6 (!k) (by decide) h18 h21 h26 h25 h7 h6 h31))
  (fun h5 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h25 h26 h21 h19 h31)))))
  (fun h24 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31))
  (fun h23 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31)))
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 4 0 1 2 3 7 k (by decide) h27 h4 h1 h9 h16 h25 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 4 0 1 2 3 7 k (by decide) h28 h4 h1 h9 h16 h25 h34)
  (fun h34 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => avoid 5 1 8 2 6 0 7 (!k) (by decide) h12 h15 h21 h19 h6 h7 h32)))
  (fun h23 => avoid 5 3 6 2 8 0 7 (!k) (by decide) h23 h24 h19 h21 h8 h7 h32))
  (fun h26 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32))))
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 6 2 5 3 8 0 7 (!k) (by decide) h19 h18 h23 h26 h8 h7 h34)))
  (fun h15 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32))
  (fun h12 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h30 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h6 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31))
  (fun h5 => avoid 5 0 7 4 8 2 6 (!k) (by decide) h5 h7 h29 h30 h21 h19 h31)))))
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h20 => avoid 5 1 6 0 7 2 8 (!k) (by decide) h12 h13 h6 h7 h20 h21 h33))
  (fun h32 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32))))))
  (fun h26 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h25 h26 h21 h19 h31)))
  (fun h24 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31))
  (fun h23 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31)))
  (fun h28 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31))
  (fun h27 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h27 h29 h7 h8 h21 h19 h31)))))))

open Finset
abbrev V := Fin 13
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) : False := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 8 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 8 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    by_cases many : 5 ≤ #H
    · obtain ⟨z,hz,w,hw,t,ht,nd,s⟩ := three H (filter_subset ..) many x y hx hy xy
      apply cert_high _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
      all_goals rw [roweq _ _ _ _ _ _ _ rfl]
      · exact hhigh x hx
      · exact hhigh y hy
      · exact hhigh z hz
      · exact hhigh w hw
      · exact hhigh t ht
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 7 ≤ #L by omega)
  let p : Fin 7 → V := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ h =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext h)
  have pm (i : Fin 7) : p i ∈ L := sub ((T.equivFinOfCardEq sz).symm i).property
  exact safe p k pi fun i => clique _ (pm i) _ (pm _) (fun e =>
    next_ne_self (by decide : 2 ≤ 7) i (pi e).symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bool_seven (e : E) (sym : ∀ x y, e x y = e y x) :
    ∃ (f : Fin 7 → V) (k : Bool), Function.Injective f ∧
      ∀ i, e (f i) (f (next i)) = k := by
  apply Classical.byContradiction
  intro hn
  have safe : Safe e := fun p k h h' => hn ⟨p,k,h,h'⟩
  let j := fun a : Fin 9 => Fin.castAdd 4 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 13) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem side {m : ℕ} (c : Coloring m) (r : Color) (p : V → Vertex m)
    (inj : Function.Injective p) (miss : ∀ i j, i ≠ j → c.color (p i) (p j) ≠ r) :
    HasMonoCycle c 7 := by
  let e : E := fun i j => Five.bit r (c.color (p i) (p j))
  obtain ⟨f,k,fi,h⟩ := bool_seven e (fun x y => congrArg (Five.bit r) (c.symmetric _ _))
  have ne (i : Fin 7) : f i ≠ f (next i) := fun eq =>
    next_ne_self (by decide : 2 ≤ 7) i (fi eq).symm
  refine ⟨p ∘ f,c.color (p (f 0)) (p (f (next 0))),fun _ _ eq => fi (inj eq),?_⟩
  intro i
  exact Five.bit_inj r _ _ (miss _ _ (ne i)) (miss _ _ (ne 0)) ((h i).trans (h 0).symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bipartiteColour (c : Coloring 25) (r : Color)
    (hB : Core.Bip c r (fun _ => true)) : HasMonoCycle c 7 := by
  obtain ⟨cut,hcut⟩ := hB
  let S := fun b : Bool => (univ : Finset (Vertex 25)).filter fun x => cut x = b
  have htotal : #(S false) + #(S true) = 25 := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun x => cut x = false)
    simpa [S] using h
  have hlarge : ∃ b, 13 ≤ #(S b) := by
    by_cases hb : 13 ≤ #(S false)
    · exact ⟨false,hb⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := hlarge
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq hb
  let p : V → Vertex 25 := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ e =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext e)
  have pm (i : V) : cut (p i) = b :=
    (mem_filter.mp (hT ((T.equivFinOfCardEq sz).symm i).property)).2
  refine side c r p pi ?_
  intro i j ne col
  exact hcut _ _ (fun e => ne (pi e)) rfl rfl col ((pm i).trans (pm j).symm)

end Erdos556.Seven
end

-- SevenFinish
section
namespace Erdos556.Seven.Critical
open Finset
abbrev V := Fin 12
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) :
    ∃ T : Finset V, #T = 6 ∧ ∃ j : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = j := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 7 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 7 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    by_cases many : 5 ≤ #H
    · obtain ⟨z,hz,w,hw,t,ht,nd,s⟩ := three H (filter_subset ..) many x y hx hy xy
      apply cert_high _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
      all_goals rw [roweq _ _ _ _ _ _ _ rfl]
      · exact hhigh x hx
      · exact hhigh y hy
      · exact hhigh z hz
      · exact hhigh w hw
      · exact hhigh t ht
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 6 ≤ #L by omega)
  exact ⟨T,sz,k,fun x hx y hy => clique _ (sub hx) _ (sub hy)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_set (e : E) (sym : ∀ x y, e x y = e y x) (safe : Safe e) :
    ∃ T : Finset V, #T = 6 ∧ ∃ k : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = k := by
  let j := fun a : Fin 9 => Fin.castAdd 3 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 12) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩

end Erdos556.Seven.Critical

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

def Missing (c : Coloring m) (r : Color) (A : Finset (Vertex m)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c.color a b ≠ r

def Full (c : Coloring m) (k : Color) (D : Finset (Vertex m)) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → c.color a b = k

def Rich (c : Coloring m) (k : Color) (D : Finset (Vertex m)) (x : Vertex m) :=
  #(D.filter (fun y => c.color x y ≠ k)) ≤ 1
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_block (miss : Missing c r A) (n : #A = 12) (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ ∃ k : Color, k ≠ r ∧ Full c k D := by
  let f : Fin 12 → Vertex m := fun i => ((A.equivFinOfCardEq n).symm i).val
  have fi : Function.Injective f :=
    fun _ _ eq => (A.equivFinOfCardEq n).symm.injective (Subtype.ext eq)
  have fm (i : Fin 12) : f i ∈ A := ((A.equivFinOfCardEq n).symm i).property
  have mi (i j : Fin 12) (ne : i ≠ j) : c.color (f i) (f j) ≠ r :=
    miss _ (fm _) _ (fm _) (fun h => ne (fi h))
  let e : Critical.E := fun i j => Five.bit r (c.color (f i) (f j))
  have sf : Critical.Safe e := by
    intro p b pi h
    apply avoid
    have ne (i : Fin 7) : p i ≠ p (next i) := fun eq =>
      next_ne_self (by decide : 2 ≤ 7) i (pi eq).symm
    refine ⟨f ∘ p,c.color (f (p 0)) (f (p (next 0))),fun _ _ eq => pi (fi eq),?_⟩
    intro i
    exact Five.bit_inj r _ _ (mi _ _ (ne i)) (mi _ _ (ne 0)) ((h i).trans (h 0).symm)
  obtain ⟨T,sz,j,co⟩ := Critical.six_set e
    (fun i j => congrArg (Five.bit r) (c.symmetric _ _)) sf
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #T by omega)
  refine ⟨T.image f,?_,by rw [card_image_of_injective _ fi,sz],_,mi _ _ ab,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm i
  intro x hx y hy xy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ne : i ≠ j := fun eq => xy (congrArg f eq)
  exact Five.bit_inj r _ _ (mi i j ne) (mi a b ab)
    ((co i hi j hj ne).trans (co a ha b hb ab).symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycle {x y z u v w a : Vertex m} (nd : [x,y,z,u,v,w,a].Nodup)
    (xy : c.color x y = k) (yz : c.color y z = k) (zu : c.color z u = k)
    (uv : c.color u v = k) (vw : c.color v w = k) (wa : c.color w a = k)
    (ax : c.color a x = k) : HasMonoCycle c 7 := by
  let f : Fin 7 → Vertex m := [x,y,z,u,v,w,a].get
  refine ⟨f,k,fun _ _ h => nd.get_inj_iff.mp h,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨xy,yz,zu,uv,vw,wa,ax,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem scarce (full : Full c k D) (sz : #D = 6) (avoid : ¬ HasMonoCycle c 7)
    {x : Vertex m} (nx : x ∉ D) :
    #(D.filter (fun y => c.color x y = k)) ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨da,xa⟩ := mem_filter.mp ha
  obtain ⟨db,xb⟩ := mem_filter.mp hb
  by_contra ab
  have db' : b ∈ D.erase a := mem_erase.mpr ⟨Ne.symm ab,db⟩
  have rem : #((D.erase a).erase b) = 4 := by
    rw [card_erase_of_mem db',card_erase_of_mem da,sz]
  obtain ⟨p,q,u,v,pq,pu,pv,qu,qv,uv,eq⟩ := card_eq_four.mp rem
  have dm : p ∈ D ∧ q ∈ D ∧ u ∈ D ∧ v ∈ D ∧ p ≠ a ∧ v ≠ b := by
    have h : ∀ z ∈ ({p,q,u,v} : Finset (Vertex m)), z ≠ b ∧ z ≠ a ∧ z ∈ D := by
      rw [← eq];simp
    exact ⟨(h p (by simp)).2.2,(h q (by simp)).2.2,(h u (by simp)).2.2,
      (h v (by simp)).2.2,(h p (by simp)).2.1,(h v (by simp)).1⟩
  obtain ⟨dp,dq,du,dv,pa,vb⟩ := dm
  have hn : a ∉ ({p,q,u,v} : Finset (Vertex m)) := by rw [← eq];simp
  have hm : b ∉ ({p,q,u,v} : Finset (Vertex m)) := by rw [← eq];simp
  apply avoid
  apply cycle _ xa (full _ da _ dp pa.symm) (full _ dp _ dq pq)
    (full _ dq _ du qu) (full _ du _ dv uv) (full _ dv _ db vb)
    ((c.symmetric b x).trans xb)
  simp at hn hm ⊢; grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem rich_common (size : #D = 6) {x y : Vertex m} (hx : Rich c k D x)
    (hy : Rich c k D y) (a b d : Vertex m) :
    ∃ z ∈ D, c.color x z = k ∧ c.color y z = k ∧ z ≠ a ∧ z ≠ b ∧ z ≠ d := by
  let B := D.filter fun t => c.color x t ≠ k
  let F := D.filter fun t => c.color y t ≠ k
  have h : #(insert a (insert b (insert d (B ∪ F)))) < #D := by
    have h := card_union_le B F
    have := card_insert_le d (B ∪ F)
    have := card_insert_le b (insert d (B ∪ F))
    have := card_insert_le a (insert b (insert d (B ∪ F)))
    change #B ≤ 1 at hx
    change #F ≤ 1 at hy
    omega
  obtain ⟨z,hz,nh⟩ := exists_mem_notMem_of_card_lt_card h
  simp [B,F,hz] at nh
  exact ⟨z,hz,by grind⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem rich_miss (size : #D = 6) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : 4 ≤ #W) (rich : ∀ x ∈ W, Rich c k D x) :
    Missing c k W := by
  intro x hx y hy xy col
  have h : 1 < #((W.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  obtain ⟨p,hp,yp,up,_,_,_⟩ := rich_common size (rich _ hy) (rich _ hu.2.2) x y u
  obtain ⟨q,hq,uq,vq,qp,_,_⟩ := rich_common size (rich _ hu.2.2) (rich _ hv.2.2) p y x
  obtain ⟨r,hr,vr,xr,rp,rq,_⟩ := rich_common size (rich _ hv.2.2) (rich _ hx) p q x
  have pw := disjoint_left.mp sep hp
  have qw := disjoint_left.mp sep hq
  have rw' := disjoint_left.mp sep hr
  apply avoid
  apply cycle _ col yp ((c.symmetric p u).trans up) uq ((c.symmetric q v).trans vq)
    vr ((c.symmetric r x).trans xr)
  simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_bridge (size : #D = 6) (sw : #W = 6) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ x ∈ W, Rich c k D x) (opp : ∀ x ∈ D, Rich c k W x)
    {x : Vertex m} (xd : x ∉ D) (xw : x ∉ W) :
    (∀ d ∈ D, c.color x d ≠ k) ∨ (∀ w ∈ W, c.color x w ≠ k) := by
  by_contra! both
  obtain ⟨⟨d,hd,xdc⟩,w,hw,xwc⟩ := both
  obtain ⟨u,hu,du,_,uw,_,_⟩ := rich_common sw (opp _ hd) (opp _ hd) w x d
  obtain ⟨t,ht,_,_,tu,tw,_⟩ := rich_common sw (opp _ hd) (opp _ hd) u w x
  obtain ⟨v,hv,uv,tv,vd,_,_⟩ := rich_common size (rich _ hu) (rich _ ht) d x u
  obtain ⟨s,hs,ts,ws,sd,sv,_⟩ := rich_common size (rich _ ht) (rich _ hw) d v x
  have dv := disjoint_left.mp sep hd
  have vv := disjoint_left.mp sep hv
  have ss := disjoint_left.mp sep hs
  apply avoid
  apply cycle _ xdc du uv ((c.symmetric v t).trans tv) ts ((c.symmetric s w).trans ws)
    ((c.symmetric w x).trans xwc)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem critical_twelve (miss : Missing c r A) (n : #A = 12)
    (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ #((A \ D)) = 6 ∧ ∃ k : Color, k ≠ r ∧
      Full c k D ∧ Full c k (A \ D) ∧
      ∀ x ∉ A, Rich c r D x ∨ Rich c r (A \ D) x := by
  obtain ⟨D,sub,sz,k,kr,full⟩ := six_block miss n avoid
  obtain ⟨t,rt,kt,tri⟩ := (show ∀ r k : Color, k ≠ r →
      ∃ t : Color, r ≠ t ∧ k ≠ t ∧ ∀ a : Color, a = r ∨ a = k ∨ a = t by decide) r k kr
  let W := A \ D
  have sw : #W = 6 := by simp [W,card_sdiff_of_subset sub,sz,n]
  have sep : Disjoint D W := disjoint_sdiff
  have ws : W ⊆ A := sdiff_subset
  have rich (x : Vertex m) (hx : x ∈ W) : Rich c t D x := by
    have nx := (mem_sdiff.mp hx).2
    apply le_trans _ (scarce full sz avoid nx)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    have ne : x ≠ y := fun eq => nx (eq.symm ▸ hy)
    have e := miss _ (ws hx) _ (sub hy) ne
    exact mem_filter.mpr ⟨hy,(or_iff_left hc).mp ((or_iff_right e).mp (tri _))⟩
  have fw : Full c k W := by
    have mt := rich_miss sz avoid sep (by omega) rich
    intro x hx y hy xy
    rcases tri (c.color x y) with e|e|e
    · exact False.elim (miss _ (ws hx) _ (ws hy) xy e)
    · exact e
    · exact False.elim (mt x hx y hy xy e)
  have opp (x : Vertex m) (hx : x ∈ D) : Rich c t W x := by
    have nx : x ∉ W := disjoint_left.mp sep hx
    apply le_trans _ (scarce fw sw avoid nx)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    have ne : x ≠ y := fun eq => nx (eq.symm ▸ hy)
    have e := miss _ (sub hx) _ (ws hy) ne
    exact mem_filter.mpr ⟨hy,(or_iff_left hc).mp ((or_iff_right e).mp (tri _))⟩
  refine ⟨D,sub,sz,sw,k,kr,full,fw,?_⟩
  intro x nx
  have aux {B : Finset (Vertex m)} (bs : B ⊆ A) (nb : #B = 6) (fb : Full c k B)
      (mn : ∀ b ∈ B, c.color x b ≠ t) : Rich c r B x := by
    apply le_trans _ (scarce fb nb avoid (x:=x) (fun h => nx (bs h)))
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,(or_iff_left (mn _ hy)).mp ((or_iff_right hc).mp (tri _))⟩
  rcases no_bridge sz sw avoid sep rich opp (x:=x) (fun h => nx (sub h))
      (fun h => nx (ws h)) with h|h
  · exact Or.inl (aux sub sz full h)
  · exact Or.inr (aux ws sw fw h)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelve_contacts (miss : Missing c r A) (n : #A = 12)
    (avoid : ¬HasMonoCycle c 7) (x : Vertex m) (nx : x ∉ A) :
    5 ≤ #(A.filter (fun y => c.color x y = r)) := by
  obtain ⟨D,sub,sz,sw,_,_,_,_,h⟩ := critical_twelve miss n avoid
  have aux {B : Finset (Vertex m)} (bs : B ⊆ A) (nb : #B = 6) (rb : Rich c r B x) :
      5 ≤ #(A.filter (fun y => c.color x y = r)) := by
    have eq := card_filter_add_card_filter_not (s:=B) (fun y => c.color x y = r)
    have sm := card_le_card (filter_subset_filter (fun y => c.color x y = r) bs)
    simp only [Rich,ne_eq] at rb
    omega
  rcases h x nx with a|a
  · exact aux sub sz a
  · exact aux sdiff_subset sw a

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A B D W X Y : Finset (Vertex m)} {r : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem missing_bound (avoid : ¬HasMonoCycle c 7) (miss : Missing c r A) : #A ≤ 12 := by
  by_contra! h
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 13 ≤ #A by omega)
  let p : Fin 13 → Vertex m := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ eq =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext eq)
  have pm (i : Fin 13) : p i ∈ A := sub ((T.equivFinOfCardEq sz).symm i).property
  exact avoid (side c r p pi (fun i j ne => miss _ (pm i) _ (pm j) (fun e => ne (pi e))))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Missing.sub (h : Missing c r A) (s : B ⊆ A) : Missing c r B :=
  fun _ ha _ hb => h _ (s ha) _ (s hb)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Missing.join (a : Missing c r A) (b : Missing c r B)
    (ab : ∀ x ∈ A, ∀ y ∈ B, c.color x y ≠ r) : Missing c r (A ∪ B) := by
  intro x hx y hy xy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact a _ hx _ hy xy
  · exact ab _ hx _ hy
  · rw [c.symmetric];exact ab _ hy _ hx
  · exact b _ hx _ hy xy
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Missing.add (a : Missing c r A) {x : Vertex m} (ab : ∀ y ∈ A, c.color x y ≠ r) :
    Missing c r (insert x A) := by
  have e : Missing c r {x} := by simp [Missing]
  simpa using e.join a (by simpa using ab)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Rich.many {x : Vertex m} (hr : Rich c r D x) (sz : #D = 6) :
    5 ≤ #(D.filter (fun y => c.color x y = r)) := by
  have eq := card_filter_add_card_filter_not (s:=D) (fun y => c.color x y = r)
  simp only [Rich,ne_eq] at hr
  omega

structure Split (c : Coloring m) (r : Color) (D W X Y : Finset (Vertex m)) : Prop where
  sd : #D = 6
  sw : #W = 6
  dw : Disjoint D W
  dx : Disjoint D X
  dy : Disjoint D Y
  wx : Disjoint W X
  wy : Disjoint W Y
  xy : Disjoint X Y
  mis : Missing c r (D ∪ W)
  xd : ∀ x ∈ X, Rich c r D x
  yw : ∀ y ∈ Y, Rich c r W y

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem swap : Split c r W D Y X :=
  ⟨s.sw,s.sd,s.dw.symm,s.wy,s.wx,s.dy,s.dx,s.xy.symm,by rw [union_comm];exact s.mis,s.yw,s.xd⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem no_self {x u y w : Vertex m} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hv.2.2) x u y
  obtain ⟨q,hq,vq,xq,qp,_,_⟩ := rich_common s.sd (s.xd _ hv.2.2) (s.xd _ hx) p x u
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  have := disjoint_left.mp s.dx hp
  have := disjoint_left.mp s.dx hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_other {x u y v w : Vertex m} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hz.2.2) w x y
    obtain ⟨q,hq,zq,vq,qp,qw,_⟩ := rich_common s.sw (s.yw _ hz.2.2) (s.yw _ hv) p w y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) w x y
    obtain ⟨q,hq,uq,xq,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) w x y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.dx hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)

end Split
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {B D W X Y : Finset (Vertex m)} {r : Color}

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem support {x y : Vertex m} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) (sy : 3 ≤ #Y) :
    ∃ T ⊆ W, 5 ≤ #T ∧ Missing c r (X ∪ T) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  refine ⟨W.filter (fun w => c.color v w = r),filter_subset ..,(s.yw _ hv).many s.sw,?_⟩
  apply (rich_miss s.sd avoid s.dx sx s.xd).join
    (s.mis.sub ((filter_subset ..).trans subset_union_right))
  intro u hu w hw
  exact s.no_other avoid hx hu hy hv (mem_filter.mp hw).1 vy col (mem_filter.mp hw).2 sy
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem leftover {x y : Vertex m} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 3 ≤ #X) (sy : 3 ≤ #Y)
    (bs : B ⊆ D ∪ W) (size : 12 ≤ #(X ∪ B)) (mi : Missing c r (X ∪ B))
    {w : Vertex m} (hw : w ∈ W) (wb : w ∉ B) : ∀ v ∈ Y, c.color v w ≠ r := by
  have eq := missing_bound avoid mi
  have nw : w ∉ X ∪ B := by simp [disjoint_left.mp s.wx hw,wb]
  have t := twelve_contacts mi (by omega) avoid w nw
  obtain ⟨u,hu⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset (Vertex m)) < #((X ∪ B).filter (fun u => c.color w u = r)) by
      rw [card_singleton];omega)
  obtain ⟨mem,ux⟩ := hu
  obtain ⟨mem,wu⟩ := mem_filter.mp mem
  have ux : u ≠ x := by simpa using ux
  have xu : u ∈ X := (mem_union.mp mem).elim id (fun ub => False.elim
    (s.mis _ (mem_union_right _ hw) _ (bs ub) (fun e => wb (e.symm ▸ ub)) wu))
  have uw := (c.symmetric u w).trans wu
  intro v hv vw
  by_cases vy : v = y
  · subst v;exact s.no_self avoid hx xu hy hw ux col vw sx uw
  · exact s.no_other avoid hx xu hy hv hw vy col vw sy uw
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_cross (sx : 7 ≤ #X) (total : #X + #Y = 13) :
    ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have small : #X ≤ 8 := by
    let T := W.filter fun w => c.color y w = r
    have tm : T ⊆ W := filter_subset ..
    have tn : 5 ≤ #T := (s.yw _ hy).many s.sw
    have mm : Missing c r (X.erase x ∪ T) := by
      apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
        (s.mis.sub (tm.trans subset_union_right))
      intro u hu w hw
      exact s.no_self avoid hx (mem_erase.mp hu).2 hy (mem_filter.mp hw).1
        (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
    have b := missing_bound avoid mm
    rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) tm),
      card_erase_of_mem hx] at b
    omega
  obtain ⟨T,ts,tn,mi⟩ := s.support avoid hx hy col (by omega) (by omega)
  have b := missing_bound avoid mi
  have e := card_union_of_disjoint (s.wx.symm.mono_right ts)
  have sw := s.sw
  obtain ⟨w,hw,wt⟩ := exists_mem_notMem_of_card_lt_card (show #T < #W by omega)
  have wm := s.leftover avoid hx hy col (by omega) (by omega)
    (ts.trans subset_union_right) (by omega) mi hw wt
  obtain ⟨U,us,un,mj⟩ := s.swap.support avoid hy hx ((c.symmetric _ _).trans col)
    (by omega) (by omega)
  have wu := disjoint_left.mp s.dw.symm hw
  have mm : Missing c r (Y ∪ insert w U) := by
    rw [union_insert]
    apply mj.add
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · rw [c.symmetric];exact wm z hz
    · exact s.mis _ (mem_union_right _ hw) _ (mem_union_left _ (us hz))
        (fun eq => wu (eq.symm ▸ us hz))
  have h : #(Y ∪ insert w U) = #Y + (#U + 1) := by
    rw [union_insert,card_insert_of_notMem,card_union_of_disjoint (s.dy.symm.mono_right us)]
    · omega
    · simp [disjoint_left.mp s.wy hw,show w ∉ U from fun h => wu (us h)]
  have bh := missing_bound avoid mm
  have sd := s.sd
  obtain ⟨d,hd,du⟩ := exists_mem_notMem_of_card_lt_card (show #U < #D by omega)
  have dm := s.swap.leftover avoid hy hx ((c.symmetric _ _).trans col) (by omega) (by omega)
    (insert_subset (mem_union_left _ hw) (us.trans subset_union_right))
    (by omega) mm hd (by simp [show d ≠ w from fun eq => disjoint_left.mp s.dw hd (eq.symm ▸ hw),du])
  have md : Missing c r (insert d (X ∪ T)) := by
    apply mi.add
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · rw [c.symmetric];exact dm z hz
    · exact s.mis _ (mem_union_left _ hd) _ (mem_union_right _ (ts hz))
        (fun eq => disjoint_left.mp s.dw hd (eq.symm ▸ ts hz))
  have f := missing_bound avoid md
  rw [card_insert_of_notMem] at f
  · omega
  · simp [disjoint_left.mp s.dx hd,show d ∉ T from fun h => disjoint_left.mp s.dw hd (ts h)]

end Split
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W X Y : Finset (Vertex m)} {r : Color}

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (sx : 10 ≤ #X) {y : Vertex m} (hy : y ∈ Y) (a b : Vertex m) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  let T := W.filter fun w => c.color y w = r
  have sub : T.erase b ⊆ W := (erase_subset ..).trans (filter_subset ..)
  have tn : 5 ≤ #T := (s.yw _ hy).many s.sw
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
      (s.mis.sub (sub.trans subset_union_right))
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (sub hw) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := missing_bound avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub)] at cap
  have xg : #X ≤ #(X.erase a) + 1 := by
    by_cases h : a ∈ X
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have wg : #T ≤ #(T.erase b) + 1 := by
    by_cases h : b ∈ T
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem impossible (sx : 7 ≤ #X) (total : #X + #Y = 13) : False := by
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact rich_miss s.sw avoid s.wy sy s.yw
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) x y z
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.wy hw
    have := disjoint_left.mp s.wy hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.dx hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := missing_bound avoid (mx.join my (s.no_cross avoid sx total))
  rw [card_union_of_disjoint s.xy] at h
  omega

end Split
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_twelve {c : Coloring 25} {A : Finset (Vertex 25)} (avoid : ¬HasMonoCycle c 7)
    (miss : Missing c r A) : #A ≤ 11 := by
  have bd := missing_bound avoid miss
  by_contra! h
  obtain ⟨D,sub,sd,sw,_,_,_,_,rich⟩ := critical_twelve miss (by omega) avoid
  let W := A \ D
  let U := univ \ A
  classical
  let X := U.filter fun x => Rich c r D x
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have nu : #U = 13 := by
    rw [show U = univ \ A from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    change 25 - #A = 13
    omega
  have total : #X + #Y = 13 := by
    rw [show Y = U \ X from rfl,card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu => (mem_sdiff.mp hu).2 (sub hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_sdiff.mp hw).1
  have s : Split c r D W X Y := by
    refine ⟨sd,sw,disjoint_sdiff,du.mono_right xu,du.mono_right sdiff_subset,
      wu.mono_right xu,wu.mono_right sdiff_subset,disjoint_sdiff,
      miss.sub (union_subset sub sdiff_subset),fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro y hy
    obtain ⟨hu,ny⟩ := mem_sdiff.mp hy
    exact (rich y (mem_sdiff.mp hu).2).resolve_left (fun t => ny (mem_filter.mpr ⟨hu,t⟩))
  by_cases hx : 7 ≤ #X
  · exact s.impossible avoid hx total
  · exact s.swap.impossible avoid (by omega) (by omega)

end Erdos556.Seven
end

-- SevenEleven
section
namespace Erdos556.Seven.Eleven
open Finset
abbrev V := Fin 11
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem hh (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h36 : e 5 6 = k)
    : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 0 1 2 3 4 6 k (by decide) h5 h1 h10 h18 h25 h32 h36)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 2 3 4 0 5 k (by decide) h14 h10 h18 h25 h4 h5 h36)
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31))))
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h21 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h13 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h21 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h14 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))
  (fun h13 => r5 0 1 4 (by decide) h5 h13 h31)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cw (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (_r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h5 : e 0 5 = k)
    (h13 : e 1 5 = k)
    (h20 : e 2 5 = k)
    : False :=
  splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))))
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tr0 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h5 : e 0 5 = (!k))
    (h6 : e 0 6 = k)
    : False :=
  splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h14 => r6 1 2 3 (by decide) h14 h21 h27))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 2 1 0 6 3 4 k (by decide) h20 h10 h1 h6 h27 h25 h31)
  (fun h27 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h14 => r6 1 3 4 (by decide) h14 h27 h32)))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26)))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))
  (fun h13 => r5 0 1 4 (by decide) h5 h13 h31))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tr1 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h13 : e 1 5 = (!k))
    (h14 : e 1 6 = k)
    : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 1 0 5 2 3 4 k (by decide) h14 h1 h5 h20 h18 h25 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 0 4 6 1 2 3 k (by decide) h5 h4 h32 h14 h10 h18 h26)
  (fun h32 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h5 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h31 => r5 0 1 4 (by decide) h5 h13 h31)))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tr2 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h20 : e 2 5 = (!k))
    (h21 : e 2 6 = k)
    : False :=
  splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 5) k
  (fun h5 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h26 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h14 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h32 => r6 0 1 4 (by decide) h6 h14 h32))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27)))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h5 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h14 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h5 => r5 0 1 2 (by decide) h5 h13 h20))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) :
    ∃ T : Finset V, #T = 5 ∧ ∃ j : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = j := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 6 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 6 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  by_cases many : 4 ≤ #H
  · have pair (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ H) (xy : x ≠ y) :
        e x y = (!k) ∧ (∃ i ∈ ({0,1,2} : Finset (Fin 5)), e (f i) x = (!k)) ∧
        ∀ i ∈ ({0,1,2} : Finset (Fin 5)), e (f i) x = (!k) → e (f i) y = (!k) := by
      obtain ⟨z,_,w,_,t,_,nd,s⟩ := three U (Subset.refl _) (by omega) x y
        (mem_filter.mp hx).1 (mem_filter.mp hy).1 xy
      let o := fun i j => e (g x y z w t i) (g x y z w t j)
      have no := ok x y z w t s nd
      have r5 : ban (row o 5) (!k) := by unfold o;rw [roweq _ _ _ _ _ x _ rfl];exact hhigh _ hx
      have r6 : ban (row o 6) (!k) := by unfold o;rw [roweq _ _ _ _ _ y _ rfl];exact hhigh _ hy
      have alt (a : Bool) : a ≠ (!k) → a = k := by cases a <;> cases k <;> decide
      refine ⟨?_,?_,?_⟩
      · by_contra h
        exact hh o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 (alt _ h)
      · by_contra! h
        exact cw o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 (alt _ (h 0 (by simp)))
          (alt _ (h 1 (by simp))) (alt _ (h 2 (by simp)))
      intro i hi b
      by_contra h
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact tr0 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
      · exact tr1 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
      · exact tr2 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < #H by omega)
    obtain ⟨i,hi,xi⟩ := (pair x hx y hy xy).2.1
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq many
    have notin : f i ∉ T := fun h => (mem_sdiff.mp (mem_filter.mp (sub h)).1).2
      (mem_image_of_mem f (mem_univ i))
    have blue (u : V) (hu : u ∈ T) : e (f i) u = (!k) := by
      by_cases ne : x = u
      · rw [← ne];exact xi
      · exact (pair _ hx _ (sub hu) ne).2.2 i hi xi
    refine ⟨insert (f i) T,by rw [card_insert_of_notMem notin,sz],!k,?_⟩
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exact False.elim (ne rfl)
    · exact blue _ hv
    · rw [sym];exact blue _ hu
    · exact (pair _ (sub hu) _ (sub hv) ne).1
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 5 ≤ #L by omega)
  exact ⟨T,sz,k,fun x hx y hy => clique _ (sub hx) _ (sub hy)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_set (e : E) (sym : ∀ x y, e x y = e y x) (safe : Safe e) :
    ∃ T : Finset V, #T = 5 ∧ ∃ k : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = k := by
  let j := fun a : Fin 9 => Fin.castAdd 2 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 11) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩

end Erdos556.Seven.Eleven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_block (miss : Missing c r A) (n : #A = 11) (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 5 ∧ ∃ k : Color, k ≠ r ∧ Full c k D := by
  let f : Fin 11 → Vertex m := fun i => ((A.equivFinOfCardEq n).symm i).val
  have fi : Function.Injective f :=
    fun _ _ eq => (A.equivFinOfCardEq n).symm.injective (Subtype.ext eq)
  have fm (i : Fin 11) : f i ∈ A := ((A.equivFinOfCardEq n).symm i).property
  have mi (i j : Fin 11) (ne : i ≠ j) : c.color (f i) (f j) ≠ r :=
    miss _ (fm _) _ (fm _) (fun h => ne (fi h))
  let e : Eleven.E := fun i j => Five.bit r (c.color (f i) (f j))
  have sf : Eleven.Safe e := by
    intro p b pi h
    apply avoid
    have ne (i : Fin 7) : p i ≠ p (next i) := fun eq =>
      next_ne_self (by decide : 2 ≤ 7) i (pi eq).symm
    refine ⟨f ∘ p,c.color (f (p 0)) (f (p (next 0))),fun _ _ eq => pi (fi eq),?_⟩
    intro i
    exact Five.bit_inj r _ _ (mi _ _ (ne i)) (mi _ _ (ne 0)) ((h i).trans (h 0).symm)
  obtain ⟨T,sz,j,co⟩ := Eleven.five_set e
    (fun i j => congrArg (Five.bit r) (c.symmetric _ _)) sf
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #T by omega)
  refine ⟨T.image f,?_,by rw [card_image_of_injective _ fi,sz],_,mi _ _ ab,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm i
  intro x hx y hy xy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ne : i ≠ j := fun eq => xy (congrArg f eq)
  exact Five.bit_inj r _ _ (mi i j ne) (mi a b ab)
    ((co i hi j hj ne).trans (co a ha b hb ab).symm)

def touch (c : Coloring m) (k : Color) (D : Finset (Vertex m)) (x : Vertex m) :=
  D.filter fun z => c.color x z = k
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem touch_pair (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    {x y : Vertex m} (nx : x ∉ D) (ny : y ∉ D) (xy : x ≠ y)
    (ax : 2 ≤ #(touch c k D x)) (ay : 2 ≤ #(touch c k D y)) :
    touch c k D y ⊆ touch c k D x ∧ #(touch c k D y) ≤ 2 := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp ax
  have ja := (mem_filter.mp ha).1
  have jb := (mem_filter.mp hb).1
  have xa := (mem_filter.mp ha).2
  have xb := (mem_filter.mp hb).2
  have sub : touch c k D y ⊆ {a,b} := by
    intro z hz
    obtain ⟨dz,yz⟩ := mem_filter.mp hz
    by_contra out
    simp at out
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #((touch c k D y).erase z) by
      rw [card_erase_of_mem hz];omega)
    obtain ⟨wz,hw⟩ := mem_erase.mp hw
    obtain ⟨dw,yw⟩ := mem_filter.mp hw
    have rest : #(((D.erase a).erase b).erase z) = 2 := by
      rw [card_erase_of_mem (show z ∈ (D.erase a).erase b by simp [dz,out]),
          card_erase_of_mem (show b ∈ D.erase a by simp [jb,ab.symm]),card_erase_of_mem ja,n]
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(((D.erase a).erase b).erase z) by omega)
    simp only [mem_erase] at hu hv
    have du := hu.2.2.2
    have dv := hv.2.2.2
    apply avoid
    by_cases wa : w = a
    · subst w
      apply cycle _ xb (f _ jb _ du hu.2.1.symm) (f _ du _ dv uv) (f _ dv _ dz hv.1)
        ((c.symmetric z y).trans yz) yw ((c.symmetric a x).trans xa)
      simp;grind (splits := 60)
    by_cases wb : w = b
    · subst w
      apply cycle _ xa (f _ ja _ du hu.2.2.1.symm) (f _ du _ dv uv) (f _ dv _ dz hv.1)
        ((c.symmetric z y).trans yz) yw ((c.symmetric b x).trans xb)
      simp;grind (splits := 60)
    obtain ⟨q,hq,qw⟩ := exists_mem_notMem_of_card_lt_card
      (show #({w} : Finset (Vertex m)) < #(((D.erase a).erase b).erase z) by simp [rest])
    simp only [mem_erase] at hq
    simp at qw
    have dq := hq.2.2.2
    apply cycle _ xa (f _ ja _ dz (Ne.symm out.1)) ((c.symmetric z y).trans yz) yw
      (f _ dw _ dq (Ne.symm qw)) (f _ dq _ jb hq.2.1) ((c.symmetric b x).trans xb)
    simp;grind (splits := 60)
  exact ⟨sub.trans (by intro z hz;rcases mem_insert.mp hz with rfl|h;exact ha;simpa [mem_singleton.mp h] using hb),(card_le_card sub).trans (by simp [ab])⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem common_three (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    {x y : Vertex m} (nx : x ∉ D) (ny : y ∉ D) (xy : x ≠ y)
    (ax : #(touch c k D x) ≤ 2) (ay : #(touch c k D y) ≤ 2) :
    #(touch c k D x ∪ touch c k D y) ≤ 3 ∧
    ((#(touch c k D x) ≤ 1 ↔ #(touch c k D y) ≤ 1) →
      #(touch c k D x ∪ touch c k D y) ≤ 2) := by
  have cap := card_union_le (touch c k D x) (touch c k D y)
  by_cases a : 2 ≤ #(touch c k D x)
  · by_cases b : 2 ≤ #(touch c k D y)
    · rw [union_eq_left.mpr (touch_pair f n avoid nx ny xy a b).1]
      omega
    · omega
  · omega

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pick {P Q R : Finset (Vertex m)} (sp : 2 ≤ #P) (sq : 2 ≤ #Q)
    (sr : 3 ≤ #R) : ∃ a ∈ P, ∃ b ∈ Q, ∃ d ∈ R, a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #P by omega)
  obtain ⟨b,hb,ba⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a} : Finset (Vertex m)) < #Q by rw [card_singleton];omega)
  simp at ba
  obtain ⟨d,hd,dd⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a,b} : Finset (Vertex m)) < #R by simp [Ne.symm ba];omega)
  simp at dd
  exact ⟨a,ha,b,hb,d,hd,Ne.symm ba,Ne.symm dd.1,Ne.symm dd.2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem moderate_miss (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : 4 ≤ #W) (modest : ∀ x ∈ W, #(touch c k D x) ≤ 2)
    (two : ∀ x ∈ W, ∀ z ∈ D, c.color x z = k ∨ c.color x z = t) :
    Missing c t W := by
  intro x hx y hy xy col
  have h : 1 < #((W.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  let L := fun x => #(touch c k D x) ≤ 1
  let P := fun x y => D \ (touch c k D x ∪ touch c k D y)
  have good {a b : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (ab : a ≠ b) :
      2 ≤ #(P a b) ∧ ((L a ↔ L b) → 3 ≤ #(P a b)) := by
    have g := common_three f n avoid (disjoint_left.mp sep.symm ha)
      (disjoint_left.mp sep.symm hb) ab (modest _ ha) (modest _ hb)
    unfold P L
    have sub : touch c k D a ∪ touch c k D b ⊆ D := union_subset (filter_subset ..) (filter_subset ..)
    rw [card_sdiff_of_subset sub]
    omega
  have link {a b z : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (hz : z ∈ P a b) :
      z ∉ W ∧ c.color a z = t ∧ c.color z b = t := by
    obtain ⟨dz,out⟩ := mem_sdiff.mp hz
    simp [touch,dz] at out
    exact ⟨disjoint_left.mp sep dz,(two _ ha _ dz).resolve_left out.1,
      (c.symmetric _ _).trans ((two _ hb _ dz).resolve_left out.2)⟩
  have force (a b : Vertex m) (ha : a ∈ W) (hb : b ∈ W) (ab : a ≠ b)
      (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
      (eq : (L a ↔ L b) ∨ (L b ↔ L x)) : False := by
    have p := good hy ha ay.symm
    have q := good ha hb ab
    have z := good hb hx bx
    have h : ∃ i ∈ P y a, ∃ j ∈ P a b, ∃ d ∈ P b x, i ≠ j ∧ i ≠ d ∧ j ≠ d := by
      rcases eq with l|l
      · obtain ⟨i,hi,d,hd,j,hj,id,ij,dj⟩ := pick p.1 z.1 (q.2 l)
        exact ⟨i,hi,j,hj,d,hd,ij,id,dj.symm⟩
      · exact pick p.1 q.1 (z.2 l)
    obtain ⟨i,hi,j,hj,d,hd,ij,id,jd⟩ := h
    obtain ⟨iw,yi,ia⟩ := link hy ha hi
    obtain ⟨jw,aj,jb⟩ := link ha hb hj
    obtain ⟨dw,bd,dx⟩ := link hb hx hd
    apply avoid
    apply cycle _ col yi ia aj jb bd dx
    simp;grind (splits := 60)
  by_cases h : (L u ↔ L v) ∨ (L v ↔ L x)
  · exact force u v hu.2.2 hv.2.2 uv hu.2.1 hu.1 hv.2.1 hv.1 h
  · exact force v u hv.2.2 hu.2.2 uv.symm hv.2.1 hv.1 hu.2.1 hu.1 (by tauto)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

def Two (c : Coloring m) (k t : Color) (A : Finset (Vertex m)) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y = k ∨ c.color x y = t
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Full.add (f : Full c k D) {x : Vertex m} (h : ∀ a ∈ D, c.color x a = k) :
    Full c k (insert x D) := by
  intro u ui v vi ne
  rcases mem_insert.mp ui with rfl|hu <;> rcases mem_insert.mp vi with rfl|hv
  · exact False.elim (ne rfl)
  · exact h _ hv
  · exact (c.symmetric _ _).trans (h _ hu)
  · exact f _ hu _ hv ne
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extend_five (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : #W = 5) (fw : Full c k W)
    (modest : ∀ x ∈ W, #(touch c k D x) ≤ 1)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W)
    (ds : D ⊆ A) (ws : W ⊆ A) (za : z ∈ A) (two : Two c k t A) :
    ∃ T ⊆ A, #T = 6 ∧ Full c k T := by
  by_contra h
  have need {B : Finset (Vertex m)} (b : B ⊆ A) (bn : #B = 5) (fb : Full c k B)
      {x : Vertex m} (xa : x ∈ A) (xb : x ∉ B) : ∃ u ∈ B, c.color x u = t := by
    by_contra! no
    apply h
    refine ⟨insert x B,insert_subset xa b,by rw [card_insert_of_notMem xb,bn],fb.add ?_⟩
    exact fun a ha => (two x xa a (b ha) (fun e => xb (e.symm ▸ ha))).resolve_right (no a ha)
  obtain ⟨d,hd,zd⟩ := need ds n f za nz
  have dw := disjoint_left.mp sep hd
  have dz : d ≠ z := fun e => nz (e ▸ hd)
  have cross : ∃ u ∈ W, ∃ w ∈ W, u ≠ w ∧ c.color d u = t ∧ c.color z w = t := by
    obtain ⟨a,ha,da⟩ := need ws sz fw (ds hd) dw
    obtain ⟨b,hb,zb⟩ := need ws sz fw za nw
    by_contra! no
    have light {x : Vertex m} (xa : x ∈ A) (xw : x ∉ W) {q : Vertex m}
        (s : ∀ u ∈ W, u ≠ q → c.color x u ≠ t) : 4 ≤ #(touch c k W x) := by
      have sub : W ⊆ insert q (touch c k W x) := by
        intro i hi
        by_cases eq : i = q
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hi,(two x xa i (ws hi)
            (fun e => xw (e.symm ▸ hi))).resolve_right (s _ hi eq)⟩))
      have := card_le_card sub
      have := card_insert_le q (touch c k W x)
      omega
    have e := light (ds hd) dw (q:=b) (fun u hu ne g => no u hu b hb ne g zb)
    have j := light za nw (q:=a) (fun w hw ne => no a ha w hw ne.symm da)
    have := (touch_pair fw sz avoid dw nw dz (by omega) (by omega)).2
    omega
  obtain ⟨u,hu,w,hw,uw,du,zw⟩ := cross
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,w} : Finset (Vertex m)) < #W by simp [uw,sz])
  simp at out
  have pick {a b : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (j : Vertex m) :
      ∃ p ∈ D, p ≠ d ∧ p ≠ j ∧ c.color a p = t ∧ c.color p b = t := by
    let B := touch c k D a ∪ touch c k D b
    have cap : #B ≤ 2 := (card_union_le ..).trans (Nat.add_le_add (modest _ ha) (modest _ hb))
    have lt : #(insert d (insert j B)) < #D := by
      have := card_insert_le d (insert j B)
      have := card_insert_le j B
      omega
    obtain ⟨p,hp,po⟩ := exists_mem_notMem_of_card_lt_card lt
    simp [B,touch,hp] at po
    have pd := disjoint_left.mp sep hp
    exact ⟨p,hp,po.1,po.2.1,(two _ (ws ha) _ (ds hp)
      (fun e => pd (e ▸ ha))).resolve_left po.2.2.1,
      (c.symmetric p b).trans ((two _ (ws hb) _ (ds hp)
        (fun e => pd (e ▸ hb))).resolve_left po.2.2.2)⟩
  obtain ⟨p,hp,pd,_,up,pv⟩ := pick hu hv d
  obtain ⟨q,hq,qd,qp,vq,qw⟩ := pick hv hw p
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  apply avoid
  apply cycle _ zd du up pv vq qw ((c.symmetric w z).trans zw)
  simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem two_fives (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sub : D ⊆ A) (na : #A = 11) (two : Two c k t A) :
    ∃ T ⊆ A, #T = 6 ∧ Full c k T := by
  let Y := A \ D
  have ys : Y ⊆ A := sdiff_subset
  have sy : #Y = 6 := by unfold Y;rw [card_sdiff_of_subset sub,na,n]
  have sep : Disjoint D Y := disjoint_sdiff
  have inside {B : Finset (Vertex m)} (bs : B ⊆ Y) (sz : 4 ≤ #B)
      (mod : ∀ y ∈ B, #(touch c k D y) ≤ 2) : Full c k B := by
    have mis := moderate_miss f n avoid (sep.mono_right bs) sz mod
      (fun y hy d hd => two _ (ys (bs hy)) _ (sub hd)
        (fun e => disjoint_left.mp sep hd (e ▸ bs hy)))
    exact fun a ha b hb ne => (two _ (ys (bs ha)) _ (ys (bs hb)) ne).resolve_right
      (mis _ ha _ hb ne)
  by_cases sm : ∀ y ∈ Y, #(touch c k D y) ≤ 2
  · exact ⟨Y,ys,sy,inside (Subset.refl _) (by omega) sm⟩
  push Not at sm
  obtain ⟨z,hz,dense⟩ := sm
  have nz := disjoint_left.mp sep.symm hz
  have mod (u : Vertex m) (hu : u ∈ Y.erase z) : #(touch c k D u) ≤ 1 := by
    obtain ⟨uz,uy⟩ := mem_erase.mp hu
    by_contra! bad
    have := (touch_pair f n avoid (disjoint_left.mp sep.symm uy) nz uz bad
      (by omega)).2
    omega
  have sz : #(Y.erase z) = 5 := by rw [card_erase_of_mem hz,sy]
  exact extend_five f n avoid (sep.mono_right (erase_subset ..)) sz
    (inside (erase_subset ..) (by omega) (fun u hu => (mod u hu).trans (by decide)))
    mod nz (by simp) sub ((erase_subset ..).trans ys) (ys hz) two
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem critical_eleven (mis : Missing c r A) (na : #A = 11) (avoid : ¬ HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ #(A \ D) = 5 ∧ ∃ k t : Color,
      r ≠ k ∧ r ≠ t ∧ k ≠ t ∧ Two c k t A ∧ Full c k D ∧ Full c k (A \ D) ∧
      ∀ w ∈ A \ D, Rich c t D w := by
  obtain ⟨B,bs,sz,k,kr,fb⟩ := five_block mis na avoid
  obtain ⟨t,rt,kt,tri⟩ := (show ∀ r k : Color, k ≠ r →
      ∃ t : Color, r ≠ t ∧ k ≠ t ∧ ∀ a : Color, a = r ∨ a = k ∨ a = t by decide) r k kr
  have two : Two c k t A := fun a ha b hb ab =>
    (tri _).resolve_left (mis _ ha _ hb ab)
  obtain ⟨D,ds,n,fd⟩ := two_fives fb sz avoid bs na two
  have sw : #(A \ D) = 5 := by rw [card_sdiff_of_subset ds,na,n]
  have rich (w : Vertex m) (hw : w ∈ A \ D) : Rich c t D w := by
    obtain ⟨wa,nd⟩ := mem_sdiff.mp hw
    apply le_trans _ (scarce fd n avoid nd)
    apply card_le_card
    intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,(two _ wa _ (ds hd)
      (fun e => nd (e.symm ▸ hd))).resolve_right hc⟩
  have mw := rich_miss n avoid disjoint_sdiff (by omega) rich
  exact ⟨D,ds,n,sw,k,t,kr.symm,rt,kt,two,fd,fun a ha b hb ne =>
    (two _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1 ne).resolve_right (mw _ ha _ hb ne),rich⟩

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B D W X Y : Finset (Vertex 25)} {r : Color}

structure NearSplit (c : Coloring 25) (r : Color) (D W X Y : Finset (Vertex 25)) : Prop where
  sd : #D = 6
  sw : #W = 6
  dw : Disjoint D W
  dx : Disjoint D X
  dy : Disjoint D Y
  wx : Disjoint W X
  wy : Disjoint W Y
  xy : Disjoint X Y
  d5 : ∃ U ⊆ D, 5 ≤ #U ∧ Missing c r U
  w5 : ∃ U ⊆ W, 5 ≤ #U ∧ Missing c r U
  xd : ∀ x ∈ X, Rich c r D x
  yw : ∀ y ∈ Y, Rich c r W y

namespace NearSplit
variable (s : NearSplit c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem swap : NearSplit c r W D Y X :=
  ⟨s.sw,s.sd,s.dw.symm,s.wy,s.wx,s.dy,s.dx,s.xy.symm,s.w5,s.d5,s.yw,s.xd⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem no_self {x u y w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hv.2.2) x u y
  obtain ⟨q,hq,vq,xq,qp,_,_⟩ := rich_common s.sd (s.xd _ hv.2.2) (s.xd _ hx) p x u
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  have := disjoint_left.mp s.dx hp
  have := disjoint_left.mp s.dx hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_other {x u y v w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hz.2.2) w x y
    obtain ⟨q,hq,zq,vq,qp,qw,_⟩ := rich_common s.sw (s.yw _ hz.2.2) (s.yw _ hv) p w y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) w x y
    obtain ⟨q,hq,uq,xq,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) w x y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.dx hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem row_miss (sy : 3 ≤ #Y) {y : Vertex 25} (hy : y ∈ Y) :
    Missing c r (touch c r W y) := by
  intro a ha b hb ab col
  obtain ⟨wa,ya⟩ := mem_filter.mp ha
  obtain ⟨wb,yb⟩ := mem_filter.mp hb
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(Y.erase y) by
    rw [card_erase_of_mem hy];omega)
  obtain ⟨uy,hu⟩ := mem_erase.mp hu
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  have aux {i j : Vertex 25} (wi : i ∈ W) (wj : j ∈ W) (ij : i ≠ j)
      (yi : c.color y i = r) (uj : c.color u j = r) (ijr : c.color i j = r) : False := by
    obtain ⟨p,hp,yp,vp,pi,pj,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) i j u
    obtain ⟨q,hq,vq,uq,qi,qj,qp⟩ := rich_common s.sw (s.yw _ hv) (s.yw _ hu) i j p
    have := disjoint_left.mp s.wy wi
    have := disjoint_left.mp s.wy wj
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply avoid
    apply cycle _ ijr ((c.symmetric _ _).trans uj) uq ((c.symmetric _ _).trans vq)
      vp ((c.symmetric _ _).trans yp) yi
    simp;grind (splits := 60)
  by_cases ua : c.color u a = r
  · exact aux wb wa ab.symm yb ua ((c.symmetric _ _).trans col)
  by_cases ub : c.color u b = r
  · exact aux wa wb ab ya ub col
  exact ab (card_le_one.mp (s.yw _ hu) _ (mem_filter.mpr ⟨wa,ua⟩) _ (mem_filter.mpr ⟨wb,ub⟩))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_cross (sx : 7 ≤ #X) (total : #X + #Y = 13) :
    ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  by_cases sy : 3 ≤ #Y
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
    obtain ⟨vy,hv⟩ := mem_erase.mp hv
    have mm : Missing c r (X ∪ touch c r W v) := by
      apply mx.join (s.row_miss avoid sy hv)
      intro u hu w hw
      exact s.no_other avoid hx hu hy hv (mem_filter.mp hw).1 vy col (mem_filter.mp hw).2 sy
    have b := no_twelve avoid mm
    have sub : touch c r W v ⊆ W := filter_subset ..
    rw [card_union_of_disjoint (s.wx.symm.mono_right sub)] at b
    have lower : 5 ≤ #(touch c r W v) := (s.yw _ hv).many s.sw
    omega
  obtain ⟨U,us,un,um⟩ := s.w5
  let T := touch c r U y
  have tu : T ⊆ U := filter_subset ..
  have many : 4 ≤ #T := by
    have eq := card_filter_add_card_filter_not (s:=U) (fun w => c.color y w = r)
    have le : #(U.filter (fun w => ¬c.color y w = r)) ≤ 1 :=
      (card_le_card (filter_subset_filter _ us)).trans (s.yw _ hy)
    unfold T touch
    omega
  have mm : Missing c r (X.erase x ∪ T) := by
    apply (mx.sub (erase_subset ..)).join (um.sub tu)
    intro u hu w hw
    exact s.no_self avoid hx (mem_erase.mp hu).2 hy (us (tu hw))
      (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
  have b := no_twelve avoid mm
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) (tu.trans us)),
    card_erase_of_mem hx] at b
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (sx : 10 ≤ #X) {y : Vertex 25} (hy : y ∈ Y) (a b : Vertex 25) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  obtain ⟨U,us,un,um⟩ := s.w5
  let T := U.filter fun w => c.color y w = r
  have sub : T.erase b ⊆ U := (erase_subset ..).trans (filter_subset ..)
  have tn : 4 ≤ #T := by
    have eq := card_filter_add_card_filter_not (s:=U) (fun w => c.color y w = r)
    have le : #(U.filter (fun w => ¬c.color y w = r)) ≤ 1 :=
      (card_le_card (filter_subset_filter _ us)).trans (s.yw _ hy)
    unfold T
    omega
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
      (um.sub sub)
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (us (sub hw)) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := no_twelve avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) (sub.trans us))] at cap
  have xg : #X ≤ #(X.erase a) + 1 := by
    by_cases h : a ∈ X
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have wg : #T ≤ #(T.erase b) + 1 := by
    by_cases h : b ∈ T
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem impossible (sx : 7 ≤ #X) (total : #X + #Y = 13) : False := by
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact rich_miss s.sw avoid s.wy sy s.yw
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) x y z
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.wy hw
    have := disjoint_left.mp s.wy hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.dx hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := no_twelve avoid (mx.join my (s.no_cross avoid sx total))
  rw [card_union_of_disjoint s.xy] at h
  omega

end NearSplit
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem routes {a b p q u v z j : Vertex m}
    (nd : [a,p,q,u,v,b].Nodup) :
    let L := fun i h => ¬ ((i = z ∧ h = j) ∨ (i = j ∧ h = z))
    (L a p ∧ L p q ∧ L q u ∧ L u v ∧ L v b) ∨
    (L a q ∧ L q v ∧ L v p ∧ L p u ∧ L u b) := by
  simp at nd ⊢; grind (splits := 100)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem scarce_minus (full : Full c k W) (sw : #W = 5) (avoid : ¬HasMonoCycle c 7)
    {z x : Vertex m} (nz : z ∉ W) (rich : Rich c k W z)
    (nx : x ∉ insert z W) : #(touch c k (insert z W) x) ≤ 1 := by
  let D := insert z W
  have sz : #D = 6 := by unfold D; rw [card_insert_of_notMem nz,sw]
  obtain ⟨j,hj⟩ : ∃ j : Vertex m, ∀ i ∈ W, c.color z i ≠ k → i = j := by
    by_cases h : ∃ i ∈ W, c.color z i ≠ k
    · obtain ⟨i,hi,zi⟩ := h
      exact ⟨i,fun a ha za => card_le_one.mp rich _ (mem_filter.mpr ⟨ha,za⟩)
        _ (mem_filter.mpr ⟨hi,zi⟩)⟩
    · exact ⟨z,fun a ha za => (h ⟨a,ha,za⟩).elim⟩
  have link {i h : Vertex m} (hi : i ∈ D) (hh : h ∈ D) (ne : i ≠ h)
      (ok : ¬ ((i = z ∧ h = j) ∨ (i = j ∧ h = z))) : c.color i h = k := by
    rcases mem_insert.mp hi with rfl|wi <;> rcases mem_insert.mp hh with rfl|wh
    · exact False.elim (ne rfl)
    · by_contra col;exact ok (Or.inl ⟨rfl,hj _ wh col⟩)
    · rw [c.symmetric];by_contra col;exact ok (Or.inr ⟨hj _ wi col,rfl⟩)
    · exact full _ wi _ wh ne
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨da,xa⟩ := mem_filter.mp ha
  obtain ⟨db,xb⟩ := mem_filter.mp hb
  change a ∈ D at da
  change b ∈ D at db
  change x ∉ D at nx
  by_contra ab
  have rest : #((D.erase a).erase b) = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab,db⟩),card_erase_of_mem da,sz]
  obtain ⟨p,q,u,v,pq,pu,pv,qu,qv,uv,eq⟩ := card_eq_four.mp rest
  have h : ∀ i ∈ ({p,q,u,v} : Finset (Vertex m)), i ≠ b ∧ i ≠ a ∧ i ∈ D := by
    rw [← eq];simp
  obtain ⟨pb,pa,dp⟩ := h p (by simp)
  obtain ⟨qb,qa,dq⟩ := h q (by simp)
  obtain ⟨ub,ua,du⟩ := h u (by simp)
  obtain ⟨vb,va,dv⟩ := h v (by simp)
  have nd : [a,p,q,u,v,b].Nodup := by simp;grind
  apply avoid
  rcases routes (z:=z) (j:=j) nd with ⟨l1,l2,l3,l4,l5⟩|⟨l1,l2,l3,l4,l5⟩
  · apply cycle _ xa (link da dp pa.symm l1) (link dp dq pq l2) (link dq du qu l3)
      (link du dv uv l4) (link dv db vb l5) ((c.symmetric _ _).trans xb)
    simp;grind (splits := 60)
  · apply cycle _ xa (link da dq qa.symm l1) (link dq dv qv l2) (link dv dp pv.symm l3)
      (link dp du pu l4) (link du db ub l5) ((c.symmetric _ _).trans xb)
    simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bend (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    {x d u w : Vertex m} (nx : x ∉ D) (nw : x ∉ W)
    (hd : d ∈ D) (hu : u ∈ W) (nd : w ∉ D) (wx : w ≠ x) (uw : u ≠ w)
    (rb : #(D.filter (fun i => c.color w i ≠ t)) ≤ 2)
    (xd : c.color x d = t) (du : c.color d u = t) (xw : c.color x w = t) : False := by
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,w} : Finset (Vertex m)) < #W by simp [uw,sw])
  simp at out
  obtain ⟨p,hp,up,vp,pd,_,_⟩ := rich_common n (rich _ hu) (rich _ hv) d x w
  let B := D.filter fun i => c.color v i ≠ t
  let C := D.filter fun i => c.color w i ≠ t
  have lt : #(insert p (insert d (B ∪ C))) < #D := by
    have vb : #B ≤ 1 := rich _ hv
    change #C ≤ 2 at rb
    have := card_union_le B C
    have := card_insert_le d (B ∪ C)
    have := card_insert_le p (insert d (B ∪ C))
    omega
  obtain ⟨q,hq,no⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [B,C,hq] at no
  have := disjoint_left.mp sep hd
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  apply avoid
  apply cycle _ xd du up ((c.symmetric _ _).trans vp) no.2.2.1
    ((c.symmetric _ _).trans no.2.2.2) ((c.symmetric _ _).trans xw)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem stay (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W)
    (rb : #(D.filter (fun i => c.color z i ≠ t)) ≤ 2) :
    ∀ w ∈ W, c.color z w ≠ t := by
  intro w hw zw
  obtain ⟨u,hu,uw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({w} : Finset (Vertex m)) < #W by simp [sw])
  simp at uw
  let B := D.filter fun i => c.color u i ≠ t
  let C := D.filter fun i => c.color z i ≠ t
  have lt : #(B ∪ C) < #D := by
    have vb : #B ≤ 1 := rich _ hu
    change #C ≤ 2 at rb
    have := card_union_le B C
    omega
  obtain ⟨d,hd,no⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [B,C,hd] at no
  exact bend n sw avoid sep rich nz nw hd hu (disjoint_left.mp sep.symm hw)
    (fun e => nw (e ▸ hw)) uw ((rich w hw).trans (by decide)) no.2
    ((c.symmetric _ _).trans no.1) zw
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near_rich (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    (fd : Full c k D) (fw : Full c k W) (two : Two c k t (D ∪ W))
    (tri : ∀ j : Color, j = r ∨ j = k ∨ j = t)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W) (few : #(touch c r (D ∪ W) z) ≤ 1) :
    ∀ x ∉ D ∪ insert z W, Rich c r D x ∨ Rich c r (insert z W) x := by
  have rb : #(D.filter (fun i => c.color z i ≠ t)) ≤ 2 := by
    have sub : (D.filter (fun i => c.color z i ≠ t)) ⊆ touch c k D z ∪ touch c r (D ∪ W) z := by
      intro i hi
      obtain ⟨di,col⟩ := mem_filter.mp hi
      rcases (tri _).elim Or.inl (fun h => Or.inr (h.resolve_right col)) with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ di,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨di,h⟩)
    have sk : #(touch c k D z) ≤ 1 := scarce fd n avoid nz
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add sk few))
  have rz : Rich c k W z := by
    apply le_trans _ few
    apply card_le_card
    intro i hi
    obtain ⟨wi,col⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_union_right _ wi,(tri _).resolve_right
      (fun h => stay n sw avoid sep rich nz nw rb i wi (h.resolve_left col))⟩
  intro x hx
  obtain ⟨xd,xw⟩ := not_or.mp (fun h => hx (mem_union.mpr h))
  by_cases no : ∀ d ∈ D, c.color x d ≠ t
  · left
    apply le_trans _ (scarce fd n avoid xd)
    apply card_le_card
    intro i hi
    obtain ⟨di,col⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨di,((tri _).resolve_left col).resolve_right (no _ di)⟩
  push Not at no
  obtain ⟨d,hd,xdt⟩ := no
  right
  apply le_trans _ (scarce_minus fw sw avoid nw rz xw)
  apply card_le_card
  intro w hw
  obtain ⟨hw,col⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hw,((tri _).resolve_left col).resolve_right ?_⟩
  intro xwt
  have dnw := disjoint_left.mp sep hd
  have dno : d ∉ insert z W := by simp [dnw,show d ≠ z from fun e => nz (e ▸ hd)]
  have bd := scarce_minus fw sw avoid nw rz dno
  have lt : #(insert w (touch c k (insert z W) d)) < #W := by
    have := card_insert_le w (touch c k (insert z W) d)
    omega
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [touch,hu] at out
  have du := (two _ (mem_union_left _ hd) _ (mem_union_right _ hu)
    (fun eq => dnw (eq.symm ▸ hu))).resolve_left out.2
  have nd : w ∉ D := by
    rcases mem_insert.mp hw with h|h
    · rwa [h]
    · exact disjoint_left.mp sep.symm h
  have bound : #(D.filter (fun i => c.color w i ≠ t)) ≤ 2 := by
    rcases mem_insert.mp hw with h|h
    · rwa [h]
    · exact (rich w h).trans (by decide)
  exact bend n sw avoid sep rich xd (fun hi => xw (mem_insert_of_mem hi)) hd hu nd
    (fun eq => xw (eq ▸ hw)) out.1 bound xdt du xwt

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A D W : Finset (Vertex 25)} {r : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem not_covered (avoid : ¬HasMonoCycle c 7)
    (sd : #D = 6) (sw : #W = 6) (sep : Disjoint D W)
    (d5 : ∃ U ⊆ D, 5 ≤ #U ∧ Missing c r U)
    (w5 : ∃ U ⊆ W, 5 ≤ #U ∧ Missing c r U)
    (rich : ∀ x ∉ D ∪ W, Rich c r D x ∨ Rich c r W x) : False := by
  let U := univ \ (D ∪ W)
  classical
  let X := U.filter fun x => Rich c r D x
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have nu : #U = 13 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint sep,sd,sw]
    rfl
  have total : #X + #Y = 13 := by
    unfold Y
    rw [card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu =>
    (mem_sdiff.mp hu).2 (mem_union_left _ hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_union_right _ hw)
  have s : NearSplit c r D W X Y := by
    refine ⟨sd,sw,sep,du.mono_right xu,du.mono_right sdiff_subset,
      wu.mono_right xu,wu.mono_right sdiff_subset,disjoint_sdiff,d5,w5,
      fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro y hy
    obtain ⟨hu,ny⟩ := mem_sdiff.mp hy
    exact (rich y (mem_sdiff.mp hu).2).resolve_left (fun t => ny (mem_filter.mpr ⟨hu,t⟩))
  by_cases hx : 7 ≤ #X
  · exact s.impossible avoid hx total
  · exact s.swap.impossible avoid (by omega) (by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem eleven_contacts (avoid : ¬HasMonoCycle c 7) (mis : Missing c r A)
    (na : #A = 11) (z : Vertex 25) (nz : z ∉ A) :
    2 ≤ #(touch c r A z) := by
  by_contra! bad
  obtain ⟨D,ds,n,sw,k,t,rk,rt,kt,two,fd,fw,rich⟩ := critical_eleven mis na avoid
  let W := A \ D
  change #W = 5 at sw
  have sep : Disjoint D W := disjoint_sdiff
  have nd : z ∉ D := fun h => nz (ds h)
  have nw : z ∉ W := fun h => nz (mem_sdiff.mp h).1
  have eq : D ∪ W = A := union_sdiff_of_subset ds
  have tri := (show ∀ r k t : Color, r ≠ k → r ≠ t → k ≠ t →
      ∀ j : Color, j = r ∨ j = k ∨ j = t by decide) _ _ _ rk rt kt
  have cover := near_rich n sw avoid sep rich fd fw (by rw [eq];exact two) tri nd nw
    (by rw [eq];omega)
  have sn : #(insert z W) = 6 := by rw [card_insert_of_notMem nw,sw]
  have sep' : Disjoint D (insert z W) := by simp [nd,sep]
  exact not_covered avoid n sn sep' ⟨D,Subset.refl _,by omega,mis.sub ds⟩
    ⟨W,subset_insert ..,by omega,mis.sub sdiff_subset⟩ cover

end Erdos556.Seven
end

-- SevenNoEleven
section
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r k t : Color} {q : ℕ}

def both (c : Coloring 25) (r : Color) (D : Finset (Vertex 25)) (x y : Vertex 25) :=
  D.filter fun d => c.color x d = r ∧ c.color y d = r

structure Panel (c : Coloring 25) (r : Color) (D X : Finset (Vertex 25)) (q : ℕ) : Prop where
  level : 3 ≤ q
  sep : Disjoint D X
  rows : ∀ x ∈ X, q ≤ #(touch c r D x)
  shared : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → q ≤ #(both c r D x y) + 1
  outer : 4 ≤ #X → Missing c r X
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Panel.pick (p : Panel c r D X q) {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (a b : Vertex 25) (good : a = b ∨ 4 ≤ q) :
    ∃ d ∈ D, c.color x d = r ∧ c.color y d = r ∧ d ≠ a ∧ d ≠ b := by
  have num := p.shared _ hx _ hy ne
  have lev := p.level
  have lt : #({a,b} : Finset (Vertex 25)) < #(both c r D x y) := by
    by_cases eq : a = b
    · simp [eq];omega
    · have := good.resolve_left eq; simp [eq];omega
  obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp at out
  exact ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,out⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem all_three (sep : Disjoint D X) (avoid : ¬ HasMonoCycle c 7)
    (shared : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 3 ≤ #(both c r D x y))
    (size : 4 ≤ #X) : Missing c r X := by
  intro x hx y hy xy col
  have h : 1 < #((X.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  have pick {a b : Vertex 25} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) (j k : Vertex 25) :
      ∃ d ∈ D, c.color a d = r ∧ c.color d b = r ∧ d ≠ j ∧ d ≠ k := by
    have lt : #({j,k} : Finset (Vertex 25)) < #(both c r D a b) := by
      have := shared _ ha _ hb ne
      by_cases eq : j = k <;> simp [eq] <;> omega
    obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card lt
    simp at out
    obtain ⟨dm,da,db⟩ := mem_filter.mp hd
    exact ⟨d,dm,da,(c.symmetric _ _).trans db,out⟩
  obtain ⟨p,hp,yp,pu,_,_⟩ := pick hy hu.2.2 hu.1.symm x x
  obtain ⟨q,hq,uq,qv,qp,_⟩ := pick hu.2.2 hv.2.2 uv p p
  obtain ⟨d,hd,vd,dx,dp,dq⟩ := pick hv.2.2 hx hv.2.1 p q
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  have := disjoint_left.mp sep hd
  apply avoid
  apply cycle _ col yp pu uq qv vd dx
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem panel_six (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u) (fd : Full c k D)
    (tri : ∀ j : Color, j = r ∨ j = k ∨ j = t)
    (dx : Disjoint D X) (wx : Disjoint W X)
    (hit : ∀ x ∈ X, ∃ w ∈ W, c.color x w = t) (lo : 3 ≤ q) (hi : q ≤ 4) :
    Panel c r D X q := by
  let E := D.filter fun d => #(touch c t W d) ≤ 1
  have small : #E ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨da,ta⟩ := mem_filter.mp ha
    obtain ⟨db,tb⟩ := mem_filter.mp hb
    obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
      (show #(touch c t W a ∪ touch c t W b) < #W by
        have := card_union_le (touch c t W a) (touch c t W b)
        omega)
    simp [touch,hu] at out
    exact card_le_one.mp (rich _ hu) _ (mem_filter.mpr ⟨da,fun h =>
      out.1 ((c.symmetric _ _).trans h)⟩) _ (mem_filter.mpr ⟨db,fun h =>
        out.2 ((c.symmetric _ _).trans h)⟩)
  have reds {x : Vertex 25} (hx : x ∈ X) {d : Vertex 25} (hd : d ∈ D)
      (de : d ∉ E) (dk : d ∉ touch c k D x) : c.color x d = r := by
    apply (tri _).resolve_right
    rintro (h|h)
    · exact dk (mem_filter.mpr ⟨hd,h⟩)
    obtain ⟨w,hw,xw⟩ := hit _ hx
    have many : 1 < #(touch c t W d) := lt_of_not_ge (fun cap => de (mem_filter.mpr ⟨hd,cap⟩))
    obtain ⟨u,hu,uw⟩ := exists_mem_notMem_of_card_lt_card
      (show #({w} : Finset (Vertex 25)) < #(touch c t W d) by simpa using many)
    simp at uw
    exact bend n sw avoid sep rich (disjoint_left.mp dx.symm hx) (disjoint_left.mp wx.symm hx)
      hd (mem_filter.mp hu).1 (disjoint_left.mp sep.symm hw)
      (fun e => disjoint_left.mp wx hw (e.symm ▸ hx)) uw
      ((rich _ hw).trans (by decide)) h (mem_filter.mp hu).2 xw
  have sk {x : Vertex 25} (hx : x ∈ X) : #(touch c k D x) ≤ 1 :=
    scarce fd n avoid (disjoint_left.mp dx.symm hx)
  have shared (x : Vertex 25) (hx : x ∈ X) (y : Vertex 25) (hy : y ∈ X) :
      3 ≤ #(both c r D x y) := by
    let U := E ∪ touch c k D x ∪ touch c k D y
    have cap : #U ≤ 3 := (card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add small (sk hx))) (sk hy))
    have sub : D ⊆ U ∪ both c r D x y := by
      intro i hi
      by_cases h : i ∈ U
      · exact mem_union_left _ h
      simp only [U,mem_union,not_or] at h
      exact mem_union_right _ (mem_filter.mpr ⟨hi,reds hx hi h.1.1 h.1.2,reds hy hi h.1.1 h.2⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    omega
  refine ⟨lo,dx,?_,fun x hx y hy _ => hi.trans (Nat.add_le_add_right (shared x hx y hy) 1),
    all_three dx avoid (fun x hx y hy _ => shared x hx y hy)⟩
  intro x hx
  have sub : D ⊆ (E ∪ touch c k D x) ∪ touch c r D x := by
    intro i hi
    by_cases h : i ∈ E ∪ touch c k D x
    · exact mem_union_left _ h
    simp only [mem_union,not_or] at h
    exact mem_union_right _ (mem_filter.mpr ⟨hi,reds hx hi h.1 h.2⟩)
  have cap := (card_union_le E (touch c k D x)).trans (Nat.add_le_add small (sk hx))
  have := (card_le_card sub).trans (card_union_le ..)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem panel_five (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7) (fw : Full c k W)
    (wy : Disjoint W Y) (lo : 3 ≤ q) (hi : q ≤ 4)
    (alt : ∀ y ∈ Y, ∀ w ∈ W, c.color y w = k ∨ c.color y w = r)
    (sm : ∀ y ∈ Y, #(touch c k W y) + q ≤ 5) :
    Panel c r W Y q := by
  have small (y : Vertex 25) (hy : y ∈ Y) : #(touch c k W y) ≤ 2 := by
    have := sm _ hy;omega
  refine ⟨lo,wy,?_,?_,fun size => moderate_miss fw sw avoid wy size small alt⟩
  · intro y hy
    have sub : W ⊆ touch c k W y ∪ touch c r W y := by
      intro w hw
      rcases alt _ hy _ hw with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    have := sm y hy
    omega
  intro a ha b hb ab
  let U := touch c k W a ∪ touch c k W b
  have cap : #U + q ≤ 6 := by
    have num : #U ≤ 3 := (common_three fw sw avoid (disjoint_left.mp wy.symm ha)
      (disjoint_left.mp wy.symm hb) ab (small _ ha) (small _ hb)).1
    have h : #U ≤ #(touch c k W a) + #(touch c k W b) := card_union_le ..
    have := sm _ ha
    have := sm _ hb
    omega
  have sub : W ⊆ U ∪ both c r W a b := by
    intro w hw
    by_cases h : w ∈ U
    · exact mem_union_left _ h
    simp [U,touch,hw] at h
    exact mem_union_right _ (mem_filter.mpr ⟨hw,(alt _ ha _ hw).resolve_left h.1,
      (alt _ hb _ hw).resolve_left h.2⟩)
  have := (card_le_card sub).trans (card_union_le ..)
  omega

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r : Color} {q : ℕ}

structure Panels (c : Coloring 25) (r : Color) (D W X Y : Finset (Vertex 25)) (q : ℕ) : Prop where
  x : Panel c r D X q
  y : Panel c r W Y q
  dw : Disjoint D W
  dy : Disjoint D Y
  wx : Disjoint W X
  xy : Disjoint X Y
  m : Missing c r (D ∪ W)
  inner : #D + #W = 11
  outer : #X + #Y + q = 17
  top : q ≤ 4

namespace Panels
variable (s : Panels c r D W X Y q) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem swap : Panels c r W D Y X q :=
  ⟨s.y,s.x,s.dw.symm,s.wx,s.dy,s.xy.symm,by rw [union_comm];exact s.m,
    by have := s.inner;omega,by have := s.outer;omega,s.top⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem no_self {x u y w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_⟩ := s.x.pick hu hv.2.2 hv.1.symm x x (.inl rfl)
  obtain ⟨q,hq,vq,xq,qp,_⟩ := s.x.pick hv.2.2 hx hv.2.1 p p (.inl rfl)
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.y.sep hw
  have := disjoint_left.mp s.x.sep hp
  have := disjoint_left.mp s.x.sep hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_other {x u y v w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) (good : u ≠ x ∨ 4 ≤ q) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.y.sep hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_⟩ := s.y.pick hy hz.2.2 hz.2.1.symm w w (.inl rfl)
    obtain ⟨q,hq,zq,vq,qp,qw⟩ := s.y.pick hz.2.2 hv hz.1 p w (.inr (good.resolve_left (not_not.mpr rfl)))
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.y.sep hp
    have := disjoint_left.mp s.y.sep hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_⟩ := s.y.pick hy hv vy.symm w w (.inl rfl)
    obtain ⟨q,hq,uq,xq,_,_⟩ := s.x.pick hu hx ux w w (.inl rfl)
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.y.sep hp
    have := disjoint_left.mp s.x.sep hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem edge_large {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) : 5 ≤ #Y := by
  have mm : Missing c r (X.erase x ∪ touch c r W y) := by
    apply ((s.x.outer sx).sub (erase_subset ..)).join
      (s.m.sub ((filter_subset ..).trans subset_union_right))
    intro u hu w hw
    exact s.no_self avoid hx (mem_erase.mp hu).2 hy (mem_filter.mp hw).1
      (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
  have b := no_twelve avoid mm
  have sub : touch c r W y ⊆ W := filter_subset ..
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub),card_erase_of_mem hx] at b
  have := s.y.rows _ hy
  have := s.outer
  omega

end Panels
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r : Color} {q : ℕ}

noncomputable def active (c : Coloring 25) (r : Color) (D X : Finset (Vertex 25)) :=
  D.filter fun d => ∃ x ∈ X, c.color x d = r
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem active_sub : active c r D X ⊆ D := filter_subset ..

namespace Panels
variable (s : Panels c r D W X Y q) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pack {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) (sy : 4 ≤ #Y) :
    #X + #D + #(active c r W Y) ≤ 12 + #(active c r D X) ∧
    (#X + #D + #(active c r W Y) = 12 + #(active c r D X) →
      2 ≤ #(touch c r W x)) := by
  let U := active c r D X
  let V := active c r W Y
  let B := (D \ U) ∪ V
  let T := X.erase x ∪ B
  have us : U ⊆ D := active_sub
  have vs : V ⊆ W := active_sub
  have bs : B ⊆ D ∪ W := union_subset_union sdiff_subset vs
  have xb : Disjoint X B := disjoint_union_right.mpr
    ⟨s.x.sep.symm.mono_right sdiff_subset,s.wx.symm.mono_right vs⟩
  have quiet {a : Vertex 25} (ha : a ∈ X) {d : Vertex 25} (hd : d ∈ D \ U) :
      c.color a d ≠ r := fun h => (mem_sdiff.mp hd).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,a,ha,h⟩)
  have mi : Missing c r T := by
    apply ((s.x.outer sx).sub (erase_subset ..)).join (s.m.sub bs)
    intro u hu w hw
    obtain ⟨ux,xu⟩ := mem_erase.mp hu
    rcases mem_union.mp hw with hw|hw
    · exact quiet xu hw
    obtain ⟨ww,v,hv,vw⟩ := mem_filter.mp hw
    by_cases vy : v = y
    · subst v;exact s.no_self avoid hx xu hy ww ux col vw (by omega)
    · exact s.no_other avoid hx xu hy hv ww vy col vw (by omega) (.inl ux)
  have sz : #T = (#X - 1) + (#D - #U + #V) := by
    unfold T B
    rw [card_union_of_disjoint (xb.mono_left (erase_subset ..)),
      card_union_of_disjoint (s.dw.mono sdiff_subset vs),
      card_erase_of_mem hx,card_sdiff_of_subset us]
  have cap := no_twelve avoid mi
  have ub := card_le_card us
  change #X + #D + #V ≤ 12 + #U ∧ (#X + #D + #V = 12 + #U → _)
  refine ⟨by omega,?_⟩
  intro eq
  have nx : x ∉ T := by simp [T,disjoint_left.mp xb hx]
  apply le_trans (eleven_contacts avoid mi (by omega) x nx)
  apply card_le_card
  intro z hz
  obtain ⟨zt,xz⟩ := mem_filter.mp hz
  rcases mem_union.mp zt with h|h
  · exact ((s.x.outer sx) _ hx _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm xz).elim
  rcases mem_union.mp h with h|h
  · exact (quiet hx h xz).elim
  · exact mem_filter.mpr ⟨vs h,xz⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_cross (sw : #W = 5) : ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have top := s.top
  have tot := s.outer
  have inner := s.inner
  have rev := (c.symmetric y x).trans col
  have sx : 4 ≤ #X := by
    by_contra! h
    have := s.swap.edge_large avoid hy hx rev (by omega)
    omega
  have sy := s.edge_large avoid hx hy col sx
  have p := s.pack avoid hx hy col sx (by omega)
  have b := (s.swap.pack avoid hy hx rev (by omega) sx).1
  have lev : 4 ≤ q := by omega
  have many := p.2 (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  have sep : Disjoint (touch c r W x) (touch c r W v) := by
    apply disjoint_left.mpr
    intro w wx wv
    exact s.no_other avoid hx hx hy hv (mem_filter.mp wx).1 vy col (mem_filter.mp wv).2
      (by omega) (.inr lev) (mem_filter.mp wx).2
  have sub : touch c r W x ∪ touch c r W v ⊆ W := union_subset (filter_subset ..) (filter_subset ..)
  have cap := card_le_card sub
  rw [card_union_of_disjoint sep] at cap
  have := s.y.rows _ hv
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (sx : 14 ≤ #X + q) {y : Vertex 25} (hy : y ∈ Y) (a b : Vertex 25) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  let T := touch c r W y
  have sub : T.erase b ⊆ W := (erase_subset ..).trans (filter_subset ..)
  have tn : q ≤ #T := s.y.rows _ hy
  have top := s.top
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((s.x.outer (by omega)).sub (erase_subset ..)).join
      (s.m.sub (sub.trans subset_union_right))
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (sub hw) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := no_twelve avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub)] at cap
  have xg : #X ≤ #(X.erase a) + 1 := by
    by_cases h : a ∈ X
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have wg : #T ≤ #(T.erase b) + 1 := by
    by_cases h : b ∈ T
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem impossible (sx : 7 ≤ #X) (nc : ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r) : False := by
  have tot := s.outer
  have top := s.top
  have mx := s.x.outer (by omega)
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact s.y.outer sy
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_⟩ := s.x.pick hu hx ux x x (.inl rfl)
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.y.sep hw
    have := disjoint_left.mp s.y.sep hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.x.sep hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := no_twelve avoid (mx.join my nc)
  rw [card_union_of_disjoint s.xy] at h
  omega

end Panels
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A D W X Y : Finset (Vertex 25)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem trim (avoid : ¬HasMonoCycle c 7) (sz : #W = 5) (fw : Full c k W)
    (wy : Disjoint W Y) :
    ∃ T ⊆ Y, ∃ q : ℕ, 3 ≤ q ∧ q ≤ 4 ∧ #T + q = #Y + 3 ∧
      ∀ y ∈ T, #(touch c k W y) + q ≤ 5 := by
  by_cases sm : ∀ y ∈ Y, #(touch c k W y) ≤ 2
  · exact ⟨Y,Subset.refl _,3,by decide,by decide,rfl,fun y hy => Nat.add_le_add_right (sm y hy) 3⟩
  push Not at sm
  obtain ⟨z,hz,dense⟩ := sm
  refine ⟨Y.erase z,erase_subset ..,4,by decide,by decide,?_,?_⟩
  · have := card_pos.mpr ⟨z,hz⟩
    rw [card_erase_of_mem hz]
    omega
  intro y hy
  obtain ⟨yz,hy⟩ := mem_erase.mp hy
  by_contra! bad
  have := (touch_pair fw sz avoid (disjoint_left.mp wy.symm hy)
    (disjoint_left.mp wy.symm hz) yz (by omega) (by omega)).2
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_eleven (avoid : ¬HasMonoCycle c 7) (mis : Missing c r A) : #A ≤ 10 := by
  have cap := no_twelve avoid mis
  by_contra! h
  obtain ⟨D,ds,n,sw,k,t,rk,rt,kt,two,fd,fw,rich⟩ := critical_eleven mis (by omega) avoid
  let W := A \ D
  change #W = 5 at sw
  have sep : Disjoint D W := disjoint_sdiff
  have tri := (show ∀ r k t : Color, r ≠ k → r ≠ t → k ≠ t →
      ∀ j : Color, j = r ∨ j = k ∨ j = t by decide) _ _ _ rk rt kt
  let U := univ \ A
  let X := U.filter fun x => ∃ w ∈ W, c.color x w = t
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have yu : Y ⊆ U := sdiff_subset
  have nu : #U = 14 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    change 25 - #A = 14
    omega
  have total : #X + #Y = 14 := by
    unfold Y
    rw [card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu => (mem_sdiff.mp hu).2 (ds hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_sdiff.mp hw).1
  obtain ⟨T,ts,q,lo,hi,tn,tm⟩ := trim avoid sw fw (wu.mono_right yu)
  have left : Panel c r D X q :=
    panel_six n sw avoid sep rich fd tri (du.mono_right xu) (wu.mono_right xu)
      (fun _ hx => (mem_filter.mp hx).2) lo hi
  have right : Panel c r W T q := by
    refine panel_five sw avoid fw (wu.mono_right (ts.trans yu)) lo hi ?_ tm
    intro y hy w hw
    rcases tri (c.color y w) with e|e|e
    · exact .inr e
    · exact .inl e
    · exact ((mem_sdiff.mp (ts hy)).2 (mem_filter.mpr ⟨yu (ts hy),w,hw,e⟩)).elim
  have xy : Disjoint X Y := disjoint_sdiff
  have s : Panels c r D W X T q :=
    ⟨left,right,sep,du.mono_right (ts.trans yu),wu.mono_right xu,xy.mono_right ts,
      mis.sub (union_subset ds sdiff_subset),by omega,by omega,hi⟩
  have cross := s.no_cross avoid sw
  by_cases sx : 7 ≤ #X
  · exact s.impossible avoid sx cross
  · exact s.swap.impossible avoid (by omega) (fun y hy x hx e =>
      cross _ hx _ hy ((c.symmetric _ _).trans e))

end Erdos556.Seven
end
end
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R3_H3_R1.H2 := by
  intro chord c sy avoid r A mis
  letI : Fact OMA.R_Erdos556_erdos_556_R3_H3_R1.H1 := ⟨chord⟩
  apply Erdos556.Seven.no_eleven (c:=⟨c,sy⟩) (r:=r) _ mis
  rintro ⟨f,k,h,e⟩
  exact avoid ⟨f,k,fun {_ _} h' => h _ _ h',e⟩
