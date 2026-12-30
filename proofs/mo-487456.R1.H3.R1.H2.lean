import OMAReductions.R_mo_487456_R1_H3_R1
-- Credit: @nobody519

open OMA.S_mo_487456

namespace FourPoints

-- A commutative Moufang loop of exponent dividing three, written additively.
class Space (X : Type) extends Add X, Neg X, Zero X where
  cm (x y : X) : x + y = y + x
  unit (x : X) : 0 + x = x
  dbl (x : X) : x + x = -x
  nn (x : X) : - -x = x
  nm (x y : X) : -(x + y) = -x + -y
  undo (x y : X) : -x + (x + y) = y
  mf (x y z : X) : (x + y) + (x + z) = -x + (y + z)

open Space

variable {X : Type} [Space X]

def T (y z x : X) := -(y + z) + (z + (y + x))
def A (x y z : X) := -x + T y z x

theorem nz : -(0 : X) = 0 := (dbl _).symm.trans (unit _)
theorem ru (x : X) : x + 0 = x := (cm _ _).trans (unit _)
theorem plus (x y : X) : x + (-x + y) = y := by
  simpa only [nn] using undo (-x) y
theorem opp (x : X) : -x + x = 0 := by simpa only [ru] using undo x 0
theorem inj (x : X) : Function.Injective (fun y : X => x + y) := by
  intro y z h
  exact (undo x y).symm.trans ((congrArg (fun t : X => -x + t) h).trans (undo x z))
theorem selfNeg {x : X} (h : x = -x) : x = 0 := by
  calc
    x = -x := h
    _ = x + x := (dbl _).symm
    _ = -x + x := congrArg (· + x) h
    _ = 0 := opp _

theorem tm (w x a b : X) : T w x (a + b) = T w x a + T w x b := by
  have f (y z u v : X) : T y z u + T y z v = T (-y) (-z) (u + v) := by
    unfold T
    rw [mf, mf, mf, nn, ← nm, nn]
  have t0 (y z : X) : T y z 0 = 0 := by unfold T; rw [ru, cm z, opp]
  have g := f w x (a + b) 0
  rw [ru, t0, ru] at g
  exact g.trans (f w x a b).symm

theorem tn (w x a : X) : T w x (-a) = -T w x a := by rw [← dbl, tm, dbl]

theorem ta (w x a b c : X) : T w x (A a b c) = A (T w x a) (T w x b) (T w x c) := by
  unfold A T
  -- Apply multiplicativity at each node.
  change T w x (-a + (-(b + c) + (c + (b + a)))) = _
  simp only [tm, tn]
  rfl

-- Certify elementary three-variable identities by incidences in the
-- distributive Steiner quasigroup. No distinctness of labels is needed.
def D (x y : X) := -(x + y)

theorem dc (x y : X) : D x y = D y x := congrArg Neg.neg (cm _ _)
theorem di (x : X) : D x x = x := by unfold D; rw [dbl, nn]
theorem dd (x y : X) : D x (D x y) = y := by unfold D; rw [nm, nn, undo]
theorem dist (x y z : X) : D (D x y) (D x z) = D x (D y z) := by
  unfold D
  rw [← nm, nn, mf, nm, nn]

section
variable {x y z a b c d : X}
theorem flipD (h : D x y = z) : D y x = z := (dc _ _).trans h
theorem rotD (h : D x y = z) : D x z = y := h ▸ dd x y
theorem fw (i : D x y = a) (j : D x z = b) (k : D y z = c)
    (l : D x c = d) : D a b = d := by rw [← i, ← j, dist, k, l]
theorem bw (i : D x y = a) (j : D x z = b) (k : D y z = c)
    (l : D a b = d) : D x c = d := by rw [← k, ← dist, i, j, l]
end

theorem nD (x : X) : -x = D 0 x := by unfold D; rw [unit]
theorem aD (x y : X) : x + y = D 0 (D x y) := by unfold D; rw [unit, nn]

theorem cd {u v a b c : X} (i : u = a) (j : v = b) (k : D a b = c) : D u v = c :=
  i.symm ▸ j.symm ▸ k

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem three (x y z : X) :
    (A x y z = A y z x) ∧
    (A x z y = -A x y z) ∧
    (A (-x) y z = -A x y z) ∧
    (A (x + y) y z = A x y z) ∧
    (T y z (A x y z) = A x y z) ∧
    (T x y (T x y z) = T y x z) ∧
    (T x y (T y x z) = z) ∧
    (T x (x + y) z = T x y z) ∧
    (T (-x) y z = T y x z) ∧
    (T x y x = x) ∧
    (T x y y = y) ∧
    (A x x y = 0) ∧
    (-x + ((x + y) + z) = (y + z) + A x y z) ∧
    (A (T x y z) x z = 0) ∧
    (T x y z + T y x z = -z) := by
  let p2 := D x (0 : X)
  have h0 : D x (0 : X) = p2 := rfl
  let p6 := D y (0 : X)
  have h1 : D y (0 : X) = p6 := rfl
  let p8 := D y x
  have h2 : D y x = p8 := rfl
  let p18 := D z (0 : X)
  have h3 : D z (0 : X) = p18 := rfl
  let p20 := D z x
  have h4 : D z x = p20 := rfl
  let p24 := D z y
  have h5 : D z y = p24 := rfl
  let p7 := D p2 y
  have h6 : D p2 y = p7 := rfl
  let p19 := D p2 z
  have h7 : D p2 z = p19 := rfl
  let p5 := D p6 x
  have h8 : D p6 x = p5 := rfl
  let p21 := D p6 z
  have h9 : D p6 z = p21 := rfl
  let p4 := D p6 p2
  have h10 : D p6 p2 = p4 := rfl
  let p76 := D p8 z
  have h11 : D p8 z = p76 := rfl
  let p11 := D p18 x
  have h12 : D p18 x = p11 := rfl
  let p15 := D p18 y
  have h13 : D p18 y = p15 := rfl
  let p10 := D p18 p2
  have h14 : D p18 p2 = p10 := rfl
  let p12 := D p18 p6
  have h15 : D p18 p6 = p12 := rfl
  let p40 := D p18 p8
  have h16 : D p18 p8 = p40 := rfl
  let p43 := D p20 y
  have h17 : D p20 y = p43 := rfl
  let p67 := D p20 p6
  have h18 : D p20 p6 = p67 := rfl
  let p14 := D p20 p8
  have h19 : D p20 p8 = p14 := rfl
  let p13 := D p24 p2
  have h20 : D p24 p2 = p13 := rfl
  let p50 := D p7 z
  have h21 : D p7 z = p50 := rfl
  let p68 := D p7 p18
  have h22 : D p7 p18 = p68 := rfl
  let p39 := D p7 p20
  have h23 : D p7 p20 = p39 := rfl
  let p71 := D p7 p24
  have h24 : D p7 p24 = p71 := rfl
  let p41 := D p19 p6
  have h25 : D p19 p6 = p41 := rfl
  let p66 := D p19 p8
  have h26 : D p19 p8 = p66 := rfl
  let p52 := D p5 z
  have h27 : D p5 z = p52 := rfl
  let p70 := D p5 p18
  have h28 : D p5 p18 = p70 := rfl
  let p17 := D p5 p20
  have h29 : D p5 p20 = p17 := rfl
  let p64 := D p5 p24
  have h30 : D p5 p24 = p64 := rfl
  let p42 := D p5 p19
  have h31 : D p5 p19 = p42 := rfl
  let p16 := D p21 p2
  have h32 : D p21 p2 = p16 := rfl
  let p37 := D p21 p8
  have h33 : D p21 p8 = p37 := rfl
  let p65 := D p21 p7
  have h34 : D p21 p7 = p65 := rfl
  let p80 := D p21 p19
  have h35 : D p21 p19 = p80 := rfl
  let p44 := D p4 p18
  have h36 : D p4 p18 = p44 := rfl
  let p69 := D p4 p20
  have h37 : D p4 p20 = p69 := rfl
  let p38 := D p4 p24
  have h38 : D p4 p24 = p38 := rfl
  let p79 := D p11 y
  have h39 : D p11 y = p79 := rfl
  let p49 := D p11 p6
  have h40 : D p11 p6 = p49 := rfl
  let p23 := D p11 p8
  have h41 : D p11 p8 = p23 := rfl
  let p31 := D p11 p24
  have h42 : D p11 p24 = p31 := rfl
  let p75 := D p11 p7
  have h43 : D p11 p7 = p75 := rfl
  let p26 := D p11 p5
  have h44 : D p11 p5 = p26 := rfl
  let p51 := D p11 p4
  have h46 : D p11 p4 = p51 := rfl
  let p60 := D p11 p76
  have h47 : D p11 p76 = p60 := rfl
  let p22 := D p15 p2
  have h48 : D p15 p2 = p22 := rfl
  let p58 := D p15 p20
  have h49 : D p15 p20 = p58 := rfl
  let p53 := D p15 p7
  have h50 : D p15 p7 = p53 := rfl
  let p32 := D p15 p19
  have h51 : D p15 p19 = p32 := rfl
  let p46 := D p15 p5
  have h52 : D p15 p5 = p46 := rfl
  let p74 := D p15 p4
  have h53 : D p15 p4 = p74 := rfl
  let p29 := D p15 p76
  have h54 : D p15 p76 = p29 := rfl
  let p77 := D p10 p6
  have h55 : D p10 p6 = p77 := rfl
  let p48 := D p10 p8
  have h56 : D p10 p8 = p48 := rfl
  let p59 := D p10 p24
  have h57 : D p10 p24 = p59 := rfl
  let p78 := D p10 p5
  have h58 : D p10 p5 = p78 := rfl
  let p35 := D p10 p21
  have h59 : D p10 p21 = p35 := rfl
  let p25 := D p10 p4
  have h60 : D p10 p4 = p25 := rfl
  let p34 := D p10 p76
  have h61 : D p10 p76 = p34 := rfl
  let p73 := D p12 p8
  have h62 : D p12 p8 = p73 := rfl
  let p47 := D p12 p7
  have h63 : D p12 p7 = p47 := rfl
  let p62 := D p12 p19
  have h64 : D p12 p19 = p62 := rfl
  let p33 := D p40 p20
  have h65 : D p40 p20 = p33 := rfl
  let p56 := D p40 p24
  have h66 : D p40 p24 = p56 := rfl
  let p45 := D p43 p5
  have h67 : D p43 p5 = p45 := rfl
  let p72 := D p67 p8
  have h68 : D p67 p8 = p72 := rfl
  let p55 := D p50 p15
  have h69 : D p50 p15 = p55 := rfl
  let p57 := D p50 p40
  have h70 : D p50 p40 = p57 := rfl
  let p27 := D p50 p43
  have h71 : D p50 p43 = p27 := rfl
  let p30 := D p50 p67
  have h72 : D p50 p67 = p30 := rfl
  let p28 := D p68 p24
  have h73 : D p68 p24 = p28 := rfl
  let p36 := D p68 p43
  have h74 : D p68 p43 = p36 := rfl
  let p54 := D p39 p24
  have h75 : D p39 p24 = p54 := rfl
  let p63 := D p39 p15
  have h76 : D p39 p15 = p63 := rfl
  have h77 : D (0 : X) p8 = p4 := bw (flipD h0) (flipD h1) (flipD h2) (flipD h10)
  have h78 : D (0 : X) p20 = p10 := bw (flipD h0) (flipD h3) (flipD h4) (flipD h14)
  have h79 : D (0 : X) p5 = p7 := bw (flipD h0) (rotD (flipD h1)) (flipD h8) h6
  have h80 : D (0 : X) p11 = p19 := bw (flipD h0) (rotD (flipD h3)) (flipD h12) h7
  have h81 : D (0 : X) p24 = p12 := bw (flipD h1) (flipD h3) (flipD h5) (flipD h15)
  have h82 : D (0 : X) p15 = p21 := bw (flipD h1) (rotD (flipD h3)) (flipD h13) h9
  have h83 : D (0 : X) p43 = p77 := bw (flipD h1) h78 (flipD h17) (flipD h55)
  have h84 : D (0 : X) p79 = p41 := bw (flipD h1) h80 (flipD h39) (flipD h25)
  have h85 : D (0 : X) p76 = p44 := bw (flipD h3) h77 (flipD h11) (flipD h36)
  have h86 : D (0 : X) p50 = p70 := bw (flipD h3) (rotD h79) (flipD h21) (flipD h28)
  have h87 : D (0 : X) p52 = p68 := bw (flipD h3) h79 (flipD h27) (flipD h22)
  have h88 : D (0 : X) p14 = p25 := bw h77 h78 (flipD h19) (flipD h60)
  have h89 : D (0 : X) p66 = p51 := bw h77 (rotD h80) (flipD h26) (flipD h46)
  have h90 : D (0 : X) p37 = p74 := bw h77 (rotD h82) (flipD h33) (flipD h53)
  have h91 : D (0 : X) p48 = p69 := bw h77 (rotD h78) (flipD h56) h37
  have h92 : D (0 : X) p73 = p38 := bw h77 (rotD h81) (flipD h62) h38
  have h93 : D (0 : X) p39 = p78 := bw h78 (rotD h79) (flipD h23) h58
  have h94 : D (0 : X) p58 = p35 := bw h78 h82 (flipD h49) h59
  have h95 : D (0 : X) p64 = p47 := bw h81 h79 (flipD h30) h63
  have h96 : D (0 : X) p31 = p62 := bw h81 h80 (flipD h42) h64
  have h97 : D (0 : X) p65 = p46 := bw (rotD h79) (rotD h82) (flipD h34) (flipD h52)
  have h98 : D (0 : X) p75 = p42 := bw (rotD h79) h80 (flipD h43) h31
  have h100 : D p2 p8 = p5 := fw h0 (flipD h2) (flipD h1) (flipD h8)
  have h101 : D p2 p20 = p11 := fw h0 (flipD h4) (flipD h3) (flipD h12)
  have h102 : D x p4 = p7 := bw h0 (rotD (flipD h2)) h77 h6
  have h103 : D x p10 = p19 := bw h0 (rotD (flipD h4)) h78 h7
  have h104 : D x p24 = p14 := bw (flipD h2) (flipD h4) (flipD h5) (flipD h19)
  have h105 : D x p15 = p23 := bw (flipD h2) (flipD h12) (flipD h13) (flipD h41)
  have h106 : D x p43 = p76 := bw (flipD h2) (rotD (flipD h4)) (flipD h17) h11
  have h107 : D x p79 = p40 := bw (flipD h2) (rotD (flipD h12)) (flipD h39) (flipD h16)
  have h108 : D x p21 = p17 := bw (flipD h4) (flipD h8) (flipD h9) (flipD h29)
  have h109 : D x p50 = p69 := bw (flipD h4) (rotD h102) (flipD h21) (flipD h37)
  have h110 : D x p52 = p67 := bw (flipD h4) (rotD (flipD h8)) (flipD h27) h18
  have h111 : D x p13 = p25 := bw (rotD h0) h104 (flipD h20) h88
  have h112 : D x p12 = p26 := bw (flipD h8) (flipD h12) (flipD h15) (flipD h44)
  have h113 : D x p41 = p78 := bw (flipD h8) (rotD h103) (flipD h25) (flipD h58)
  have h114 : D x p49 = p70 := bw (flipD h8) (rotD (flipD h12)) (flipD h40) h28
  have h115 : D x p77 = p42 := bw (flipD h8) h103 (flipD h55) h31
  have h116 : D x p68 = p51 := bw (flipD h12) (rotD h102) (flipD h22) h46
  have h117 : D x p44 = p75 := bw (flipD h12) h102 (flipD h36) h43
  have h118 : D p14 p2 = p26 := fw h104 h0 (flipD h81) h112
  have h119 : D p17 p2 = p23 := fw h108 h0 (flipD (rotD h82)) h105
  have h120 : D p7 p19 = p13 := fw h102 h103 (flipD h60) (rotD h111)
  have h121 : D p43 p2 = p75 := fw (rotD h106) h0 (flipD h85) h117
  have h122 : D p76 p2 = p42 := fw h106 h0 (flipD h83) h115
  have h123 : D p69 p2 = p49 := fw h109 h0 (flipD h86) (rotD h114)
  have h124 : D p51 p2 = p67 := fw h116 h0 (flipD (rotD h87)) h110
  have h125 : D p78 p2 = p40 := fw h113 h0 (flipD (rotD h84)) h107
  have h126 : D p77 p2 = p44 := fw (rotD h115) h0 (flipD (rotD h98)) (rotD h117)
  have h127 : D p6 p8 = p7 := fw h1 h2 (flipD h0) (flipD h6)
  have h128 : D p6 p24 = p15 := fw h1 (flipD h5) (flipD h3) (flipD h13)
  have h129 : D y p4 = p5 := bw h1 (rotD h2) h77 h8
  have h130 : D y p12 = p21 := bw h1 (rotD (flipD h5)) h81 h9
  have h131 : D y p77 = p67 := bw h1 (rotD (flipD h17)) h83 (flipD h18)
  have h132 : D y p41 = p49 := bw h1 (rotD (flipD h39)) h84 (flipD h40)
  have h133 : D p8 p24 = p43 := fw h2 (flipD h5) (flipD h4) (flipD h17)
  have h134 : D p8 p15 = p79 := fw h2 (flipD h13) (flipD h12) (flipD h39)
  have h135 : D y p14 = p76 := bw h2 (rotD (flipD h5)) h104 h11
  have h136 : D y p17 = p73 := bw h2 (rotD h130) h108 (flipD h62)
  have h137 : D y p23 = p40 := bw h2 (rotD (flipD h13)) h105 (flipD h16)
  have h138 : D y p26 = p37 := bw h2 h130 h112 (flipD h33)
  have h139 : D y p42 = p72 := bw h2 h131 h115 (flipD h68)
  have h140 : D y p19 = p71 := bw (flipD h5) (flipD h6) (flipD h7) (flipD h24)
  have h141 : D y p50 = p13 := bw (flipD h5) (rotD (flipD h6)) (flipD h21) h20
  have h142 : D y p52 = p38 := bw (flipD h5) (rotD h129) (flipD h27) (flipD h38)
  have h143 : D y p10 = p53 := bw (flipD h6) (flipD h13) (flipD h14) (flipD h50)
  have h144 : D p7 p43 = p79 := fw (flipD h6) (flipD h17) h101 (flipD h39)
  have h145 : D y p16 = p47 := bw (flipD h6) (rotD h130) (flipD h32) (flipD h63)
  have h146 : D p7 p14 = p72 := fw (flipD h6) (rotD h135) (flipD h122) h139
  have h147 : D y p22 = p68 := bw (flipD h6) (rotD (flipD h13)) (flipD h48) h22
  have h148 : D y p75 = p39 := bw (flipD h6) (rotD (flipD h17)) (flipD h121) h23
  have h149 : D p7 p76 = p37 := fw (flipD h6) h135 (flipD h118) h138
  have h150 : D p7 p73 = p40 := fw (flipD h6) h136 (flipD h119) h137
  have h151 : D (0 : X) p71 = p49 := fw (rotD h1) h140 (flipD h25) h132
  have h152 : D (0 : X) p53 = p67 := fw (rotD h1) h143 (flipD h55) h131
  have h153 : D y p70 = p74 := bw (flipD h13) (rotD h129) (flipD h28) h53
  have h154 : D y p44 = p46 := bw (flipD h13) h129 (flipD h36) h52
  have h155 : D p43 p6 = p53 := fw (flipD h17) h1 (flipD h78) h143
  have h157 : D y p69 = p45 := bw (flipD h17) h129 (flipD h37) h67
  have h158 : D p2 p71 = p50 := fw (rotD (flipD h6)) h140 h120 (rotD h141)
  have h159 : D p2 p79 = p39 := fw (rotD (flipD h6)) (flipD h39) (flipD h43) h148
  have h160 : D p71 p6 = p79 := fw h140 h1 (flipD (rotD h80)) (flipD h39)
  have h161 : D p71 p8 = p53 := fw h140 h2 (flipD (rotD h103)) h143
  have h162 : D p71 p4 = p72 := fw h140 (rotD h129) (flipD h31) h139
  have h164 : D p14 p6 = p46 := fw (rotD h135) h1 (flipD h85) h154
  have h166 : D p13 p6 = p74 := fw h141 h1 (flipD h86) h153
  have h167 : D p13 p8 = p45 := fw h141 h2 (flipD h109) h157
  have h168 : D p22 p6 = p38 := fw (rotD h147) h1 (flipD (rotD h87)) h142
  have h169 : D p74 p8 = p41 := fw h153 h2 (flipD (rotD h114)) (rotD h132)
  have h170 : D p72 p6 = p39 := fw h139 h1 (flipD (rotD h98)) h148
  have h171 : D p26 p6 = p70 := fw (rotD h138) h1 (flipD h90) (rotD h153)
  have h172 : D p46 p8 = p39 := fw h154 h2 (flipD h117) h148
  have h174 : D p45 p7 = p41 := fw h157 (flipD h6) h123 (rotD h132)
  have h175 : D p52 p6 = p17 := fw (rotD h142) h1 (flipD (rotD h92)) (rotD h136)
  have h176 : D p18 p20 = p19 := fw h3 h4 (flipD h0) (flipD h7)
  have h177 : D p18 p24 = p21 := fw h3 h5 (flipD h1) (flipD h9)
  have h178 : D z p10 = p11 := bw h3 (rotD h4) h78 h12
  have h179 : D z p12 = p15 := bw h3 (rotD h5) h81 h13
  have h181 : D z p44 = p40 := bw h3 (rotD (flipD h11)) h85 h16
  have h182 : D z p70 = p68 := bw h3 (rotD (flipD h21)) h86 (flipD h22)
  have h185 : D z p14 = p43 := bw h4 (rotD h5) h104 h17
  have h186 : D z p17 = p67 := bw h4 (rotD (flipD h9)) h108 h18
  have h187 : D z p26 = p58 := bw h4 h179 h112 (flipD h49)
  have h188 : D z p69 = p39 := bw h4 (rotD (flipD h21)) h109 (flipD h23)
  have h189 : D z p75 = p33 := bw h4 h181 h117 (flipD h65)
  have h190 : D p24 p19 = p50 := fw h5 (flipD h7) (flipD h6) (flipD h21)
  have h191 : D z p71 = p13 := bw h5 (rotD (flipD h7)) h140 h20
  have h192 : D z p79 = p59 := bw h5 (rotD h178) (flipD h39) (flipD h57)
  have h193 : D z p53 = p31 := bw h5 h178 h143 (flipD h42)
  have h195 : D z p38 = p64 := bw h5 (rotD (flipD h27)) h142 (flipD h30)
  have h196 : D z p74 = p28 := bw h5 h182 h153 (flipD h73)
  have h197 : D z p46 = p56 := bw h5 h181 h154 (flipD h66)
  have h198 : D z p45 = p54 := bw h5 h188 h157 (flipD h75)
  have h199 : D z p4 = p80 := bw (flipD h7) (flipD h9) (flipD h10) (flipD h35)
  have h201 : D z p16 = p41 := bw (flipD h7) (rotD (flipD h9)) (flipD h32) h25
  have h202 : D z p42 = p66 := bw (flipD h7) (rotD (flipD h11)) (flipD h122) h26
  have h203 : D z p22 = p62 := bw (flipD h7) (rotD h179) (flipD h48) (flipD h64)
  have h205 : D p19 p43 = p58 := fw (flipD h7) h185 (flipD h118) h187
  have h207 : D p21 p76 = p50 := fw (flipD h9) (flipD h11) h127 (flipD h21)
  have h208 : D z p49 = p35 := bw (flipD h9) (rotD h178) (flipD h40) (flipD h59)
  have h210 : D p21 p14 = p31 := fw (flipD h9) (rotD h185) (flipD h155) h193
  have h211 : D p21 p43 = p56 := fw (flipD h9) h185 (flipD h164) h197
  have h212 : D p21 p71 = p28 := fw (flipD h9) (rotD h191) (flipD h166) h196
  have h214 : D p21 p5 = p67 := fw (flipD h9) (rotD (flipD h27)) (flipD h175) h186
  have h215 : D p21 p68 = p58 := fw (flipD h9) h182 (rotD (flipD h171)) h187
  have h216 : D p21 p64 = p62 := fw (flipD h9) h195 (rotD (flipD h168)) h203
  have h218 : D z p23 = p34 := bw (flipD h11) (rotD h178) (flipD h41) (flipD h61)
  have h219 : D p76 p12 = p59 := fw (flipD h11) (rotD h179) h134 h192
  have h220 : D z p48 = p60 := bw (flipD h11) h178 (flipD h56) (flipD h47)
  have h221 : D z p73 = p29 := bw (flipD h11) h179 (flipD h62) (flipD h54)
  have h222 : D p76 p71 = p54 := fw (flipD h11) (rotD h191) (flipD h167) h198
  have h223 : D p76 p69 = p56 := fw (flipD h11) (rotD h188) (rotD (flipD h172)) h197
  have h225 : D p76 p16 = p28 := fw (flipD h11) (rotD h201) (rotD (flipD h169)) h196
  have h227 : D (0 : X) p80 = p40 := fw (rotD h3) h199 (flipD h36) h181
  have h228 : D x p80 = p39 := fw (rotD h4) h199 (flipD h37) h188
  have h229 : D y p80 = p64 := fw (rotD h5) h199 (flipD h38) h195
  have h230 : D p50 p20 = p80 := fw (flipD h21) h4 (flipD (rotD h102)) h199
  have h231 : D p50 p10 = p33 := fw (flipD h21) (rotD h178) (flipD h43) h189
  have h232 : D p50 p12 = p31 := fw (flipD h21) (rotD h179) (flipD h50) h193
  have h233 : D z p47 = p55 := bw (flipD h21) h179 (flipD h63) h69
  have h235 : D p50 p14 = p59 := fw (flipD h21) (rotD h185) h144 h192
  have h237 : D z p72 = p27 := bw (flipD h21) h185 h146 h71
  have h238 : D p50 p16 = p54 := fw (flipD h21) (rotD h201) (rotD (flipD h174)) h198
  have h239 : D p2 p52 = p66 := fw (rotD (flipD h7)) (flipD h27) (flipD h31) h202
  have h246 : D p80 p13 = p27 := fw h199 h191 (flipD h162) h237
  have h247 : D p12 p20 = p34 := fw (rotD h179) h4 (flipD h105) h218
  have h254 : D p70 p24 = p62 := fw (rotD h182) h5 (flipD (rotD h147)) h203
  have h256 : D p13 p18 = p35 := fw h191 h3 (flipD h151) h208
  have h257 : D p16 p18 = p59 := fw (rotD h201) h3 (flipD (rotD h84)) h192
  have h260 : D p67 p24 = p29 := fw h186 h5 (flipD h136) h221
  have h262 : D p38 p18 = p55 := fw (rotD h195) h3 (flipD h95) h233
  have h263 : D p66 p18 = p33 := fw h202 h3 (flipD (rotD h98)) h189
  have h265 : D p66 p24 = p27 := fw h202 h5 (flipD h139) h237
  have h266 : D p41 p24 = p55 := fw h201 h5 (flipD h145) h233
  have h268 : D p39 p18 = p60 := fw h188 h3 (flipD (rotD h91)) h220
  have h269 : D p39 p19 = p35 := fw h188 (flipD h7) h123 h208
  have h270 : D p64 p18 = p29 := fw h195 h3 (flipD (rotD h92)) h221
  have h271 : D p53 p18 = p22 := fw (rotD h193) h3 (flipD h96) (rotD h203)
  have h272 : D p26 p18 = p49 := fw (rotD h187) h3 (flipD h94) (rotD h208)
  have h273 : D p2 p12 = p25 := bw (flipD (rotD (flipD h0))) (flipD h20) h81 h111
  have h274 : D x p16 = p22 := fw (flipD (rotD (flipD h0))) (flipD h32) (rotD h82) (flipD h48)
  have h275 : D p2 p80 = p41 := bw (flipD (rotD (flipD h0))) (rotD (flipD h125)) (rotD h227) (rotD h113)
  have h276 : D p2 p53 = p68 := bw (flipD (rotD (flipD h0))) (rotD (flipD h124)) (rotD h152) (rotD h116)
  have h277 : D x p53 = p66 := fw (flipD (rotD (flipD h0))) (rotD h276) (rotD h87) h239
  have h278 : D p2 p48 = p70 := bw (flipD (rotD (flipD h0))) (flipD h123) (rotD h91) h114
  have h279 : D (0 : X) p13 = p26 := fw (flipD (rotD h0)) (flipD h20) h104 (flipD h118)
  have h286 : D p7 p51 = p44 := fw h6 (rotD (flipD h124)) (rotD h131) (flipD h126)
  have h288 : D p2 p72 = p37 := bw h6 (rotD (flipD h122)) h139 h149
  have h289 : D p2 p47 = p65 := bw h6 (rotD (flipD h32)) h145 (flipD h34)
  have h290 : D p2 p64 = p45 := bw h6 h275 h229 (rotD (flipD h174))
  have h295 : D p19 p75 = p26 := fw h7 (flipD h121) (rotD h185) (flipD h118)
  have h296 : D p19 p51 = p23 := fw h7 (rotD (flipD h124)) (rotD h186) (flipD h119)
  have h297 : D p19 p53 = p48 := fw h7 (rotD h276) (rotD h182) (rotD h278)
  have h300 : D p2 p33 = p58 := bw h7 (rotD (flipD h121)) h189 h205
  have h301 : D p2 p62 = p32 := bw h7 (rotD (flipD h48)) h203 (flipD h51)
  have h304 : D p2 p74 = p38 := bw (flipD h10) (rotD (flipD h20)) (flipD h166) h38
  have h309 : D p5 p16 = p72 := fw h100 (flipD h32) (flipD h33) (rotD h288)
  have h311 : D p5 p51 = p37 := fw h100 (rotD (flipD h124)) (flipD h68) h288
  have h315 : D p10 p13 = p16 := fw (flipD h14) (flipD h20) h177 (flipD h32)
  have h319 : D p10 p15 = p68 := fw (flipD h14) (rotD (flipD h48)) (rotD (flipD h271)) h276
  have h327 : D p2 p55 = p27 := bw (flipD h20) (rotD h275) (flipD h266) (flipD h246)
  have h330 : D p13 p48 = p32 := fw (flipD h20) (rotD h278) (flipD h254) h301
  have h332 : D y p25 = p65 := fw (rotD h6) h273 (flipD h63) h289
  have h333 : D z p25 = p32 := fw (rotD h7) h273 (flipD h64) h301
  have h334 : D p8 p16 = p51 := fw (rotD h100) (flipD h32) (flipD h214) (rotD (flipD h124))
  have h335 : D p8 p75 = p64 := fw (rotD h100) (flipD h121) (flipD h67) (rotD h290)
  have h338 : D p2 p28 = p54 := bw (flipD h32) h158 h212 (flipD h238)
  have h339 : D p16 p45 = p32 := fw (flipD h32) h290 h216 h301
  have h341 : D p6 p50 = p37 := fw (rotD (flipD h10)) h158 (flipD h162) h288
  have h347 : D p18 p71 = p58 := fw (rotD (flipD h14)) (rotD h158) (flipD h231) h300
  have h354 : D p79 p13 = p28 := fw (rotD h159) (flipD h20) h75 (rotD h338)
  have h356 : D p48 p7 = p38 := fw (rotD h278) h6 (flipD h153) h304
  have h358 : D p45 p19 = p74 := fw h290 h7 (flipD (rotD h195)) (rotD h304)
  have h362 : D p38 p19 = p54 := fw h304 h7 (flipD h196) h338
  have h363 : D p65 p19 = p27 := fw h289 h7 (flipD h233) h327
  have h364 : D p64 p19 = p28 := fw (rotD h290) h7 (flipD h198) (rotD h338)
  have h365 : D p37 p19 = p55 := fw h288 h7 (flipD h237) (rotD h327)
  have h366 : D p6 p25 = p44 := bw (flipD (rotD (flipD h1))) (flipD h164) h88 (rotD h154)
  have h367 : D p6 p78 = p42 := bw (flipD (rotD (flipD h1))) (rotD (flipD h170)) h93 (rotD h139)
  have h368 : D p6 p68 = p73 := bw (flipD (rotD (flipD h1))) (flipD h175) h87 h136
  have h369 : D p6 p76 = p65 := bw (flipD (rotD (flipD h1))) (rotD h366) (rotD h85) h332
  have h373 : D p6 p23 = p64 := bw h8 (rotD h128) h105 h30
  have h374 : D p6 p69 = p51 := bw h8 h341 h109 (rotD h311)
  have h376 : D p6 p80 = p16 := bw h8 (rotD (flipD h170)) (rotD h228) (rotD h309)
  have h377 : D p6 p66 = p45 := bw h8 (rotD (flipD h155)) h277 (flipD h67)
  have h379 : D p6 p47 = p40 := bw (flipD (rotD h1)) (rotD h376) h145 h227
  have h384 : D p21 p74 = p79 := fw h9 (flipD h166) (rotD h191) (flipD h160)
  have h385 : D p21 p73 = p26 := fw h9 h368 (rotD h182) (rotD (flipD h171))
  have h386 : D p21 p72 = p51 := fw h9 (rotD (flipD h170)) (rotD h188) h374
  have h387 : D p21 p45 = p78 := fw h9 h377 (rotD h202) (rotD h367)
  have h389 : D p6 p59 = p28 := bw h9 (rotD (flipD h160)) h192 h212
  have h391 : D p6 p34 = p62 := bw h9 h373 h218 h216
  have h393 : D p6 p31 = p56 := bw h9 (rotD (flipD h155)) h193 h211
  have h394 : D p6 p29 = p58 := bw h9 (rotD h368) h221 h215
  have h415 : D p67 p37 = p16 := fw (flipD h18) h341 (flipD h230) h376
  have h422 : D p15 p47 = p31 := fw h128 (rotD h379) (flipD h66) (rotD h393)
  have h430 : D p8 p65 = p50 := fw (rotD h127) h369 h149 (rotD h341)
  have h431 : D p8 p47 = p68 := fw (rotD h127) (rotD h379) (rotD h150) (rotD h368)
  have h435 : D p8 p25 = p69 := fw (rotD h127) (rotD h366) (rotD h286) (rotD h374)
  have h437 : D p41 p18 = p34 := fw (flipD h25) (rotD (flipD h15)) (flipD h64) (rotD h391)
  have h439 : D p41 p53 = p29 := fw (flipD h25) (flipD h155) h205 (rotD h394)
  have h442 : D p41 p23 = p59 := fw (flipD h25) (rotD h373) (flipD h364) (rotD h389)
  have h448 : D z p65 = p37 := fw (rotD h9) h369 h207 h341
  have h451 : D p65 p18 = p28 := fw h369 (rotD (flipD h15)) h219 h389
  have h461 : D p24 p77 = p73 := fw (rotD h128) (flipD h55) (flipD h319) h368
  have h467 : D p18 p37 = p56 := fw (rotD (flipD h15)) h341 (flipD h232) h393
  have h469 : D p46 p37 = p28 := fw (flipD h164) h341 (flipD h235) h389
  have h494 : D x p46 = p64 := fw (flipD (rotD h2)) (rotD (flipD h172)) (rotD h148) h335
  have h508 : D p8 p31 = p54 := bw h11 (rotD (flipD h161)) h193 h222
  have h509 : D p8 p32 = p56 := bw h11 h435 h333 h223
  have h516 : D p7 p54 = p32 := fw (flipD h127) h508 h393 (rotD h509)
  have h527 : D p8 p28 = p57 := bw (flipD h16) h430 (flipD h451) (flipD h70)
  have h535 : D p43 p18 = p32 := fw h133 (rotD (flipD h16)) (flipD h66) (rotD h509)
  have h537 : D p43 p47 = p57 := fw h133 (rotD h431) (flipD h73) h527
  have h553 : D p37 p20 = p54 := fw (flipD h33) (rotD (flipD h19)) h210 h508
  have h562 : D z p51 = p57 := fw (rotD h11) h334 h225 h527
  have h573 : D p79 p54 = p68 := fw h134 h508 (rotD h422) h431
  have h594 : D p45 p15 = p57 := fw (flipD h167) (rotD h134) (flipD h354) h527
  have h596 : D p45 p56 = p10 := fw (flipD h167) h509 (rotD h330) (rotD (flipD h56))
  have h614 : D p21 p39 = p57 := fw (rotD (flipD h33)) (flipD h172) (flipD h469) h527
  have h625 : D p18 p78 = p48 := bw (flipD (rotD (flipD h3))) (flipD h268) h93 (rotD h220)
  have h626 : D p18 p79 = p23 := bw (flipD (rotD (flipD h3))) (flipD h437) (rotD h84) (rotD h218)
  have h627 : D p18 p51 = p75 := bw (flipD (rotD (flipD h3))) (flipD h263) h89 (rotD h189)
  have h628 : D p18 p47 = p73 := bw (flipD (rotD (flipD h3))) (flipD h270) h95 (rotD h221)
  have h629 : D p18 p74 = p46 := bw (flipD (rotD (flipD h3))) h467 h90 (rotD h197)
  have h630 : D p18 p42 = p57 := bw (flipD (rotD (flipD h3))) (rotD h627) h98 h562
  have h639 : D p18 p72 = p45 := bw h13 h630 h139 (rotD (flipD h594))
  have h642 : D (0 : X) p29 = p55 := fw (flipD (rotD h3)) (flipD h270) (rotD h195) (flipD h262)
  have h643 : D (0 : X) p56 = p28 := fw (flipD (rotD h3)) h467 (rotD h448) (flipD h451)
  have h682 : D p18 p54 = p36 := bw (flipD h22) (rotD (flipD h535)) (rotD h516) h74
  have h684 : D p20 p70 = p57 := fw (rotD h176) (flipD h28) (flipD h31) h630
  have h685 : D p20 p32 = p71 := fw (rotD h176) (flipD h535) h205 (rotD h347)
  have h686 : D p20 p60 = p13 := fw (rotD h176) (flipD h268) (flipD h269) (rotD (flipD h256))
  have h687 : D p20 p56 = p38 := fw (rotD h176) h467 (flipD h365) (rotD (flipD h262))
  have h688 : D p20 p55 = p36 := fw (rotD h176) (flipD h262) (flipD h362) h682
  have h690 : D p20 p79 = p75 := fw (rotD h176) (rotD h626) (rotD h296) h627
  have h691 : D p20 p51 = p49 := fw (rotD h176) (rotD h627) h295 (flipD h272)
  have h693 : D p20 p22 = p78 := fw (rotD h176) (flipD h271) h297 (rotD h625)
  have h694 : D p20 p46 = p72 := fw (rotD h176) h629 (rotD (flipD h358)) (rotD h639)
  have h703 : D p24 p60 = p42 := fw (rotD h177) (flipD h268) h614 (rotD h630)
  have h705 : D p24 p23 = p46 := fw (rotD h177) h626 (rotD h384) h629
  have h708 : D p24 p49 = p47 := fw (rotD h177) (flipD h272) (rotD h385) (rotD h628)
  have h709 : D p24 p75 = p45 := fw (rotD h177) h627 (rotD h386) h639
  have h711 : D p24 p48 = p72 := fw (rotD h177) h625 (rotD h387) (rotD h639)
  have h758 : D p7 p23 = p36 := fw (rotD (flipD h22)) h626 (flipD (rotD h573)) h682
  have h768 : D p34 p79 = p16 := fw (flipD h437) (rotD h626) h442 (rotD (flipD h257))
  have h773 : D p34 p22 = p64 := fw (flipD h437) (flipD h271) h439 (rotD (flipD h270))
  have h810 : D p72 (0 : X) = p36 := fw (rotD h639) (flipD (rotD h3)) (flipD h198) h682
  have h813 : D p20 p73 = p45 := bw (flipD h78) (rotD h687) (rotD h92) (flipD (rotD (flipD h596)))
  have h814 : D p20 p64 = p27 := bw (flipD (rotD (flipD h4))) h694 h494 h237
  have h817 : D p20 p74 = p47 := bw h17 h684 h153 (rotD h537)
  have h819 : D x p27 = p56 := fw (flipD (rotD h4)) h814 (rotD h195) (rotD h687)
  have h821 : D x p74 = p36 := fw (flipD (rotD h4)) (rotD h817) h233 h688
  have h833 : D p20 p16 = p30 := bw h18 (rotD (flipD h230)) h376 (flipD h72)
  have h841 : D p14 p30 = p49 := fw h19 h833 h334 h691
  have h847 : D p19 p73 = p46 := fw (flipD h176) (rotD h813) (rotD h639) (rotD h694)
  have h889 : D (0 : X) p60 = p30 := fw (rotD (flipD h78)) (rotD h686) h315 h833
  have h898 : D p6 p30 = p54 := fw (rotD h18) h833 (rotD h415) (flipD h553)
  have h925 : D p27 p78 = p12 := fw h814 h693 (flipD (rotD (flipD h773))) (rotD (flipD h247))
  have h931 : D p30 z = p78 := fw h833 (flipD (rotD (flipD h4))) (flipD h274) h693
  have h933 : D p30 p75 = p12 := fw h833 h690 (flipD (rotD (flipD h768))) (rotD (flipD h247))
  have h937 : D p30 p71 = p73 := fw h833 h685 (rotD h339) (rotD h813)
  have h959 : D y p27 = p60 := fw (flipD (rotD h5)) (flipD h265) (rotD h202) (rotD h703)
  have h966 : D p24 p30 = p63 := bw (flipD h128) (rotD (flipD h75)) (rotD h898) (flipD h76)
  have h969 : D p21 p75 = p48 := fw (flipD h177) (rotD h709) (rotD h639) (rotD h711)
  have h974 : D p50 p23 = p77 := fw h190 (rotD h705) (rotD h847) (rotD h461)
  have h990 : D (0 : X) p45 = p63 := fw (rotD (flipD h81)) h709 (flipD (rotD (flipD h933))) h966
  have h1000 : D x p47 = p63 := fw (rotD (flipD h104)) h708 (rotD h841) h966
  have h1007 : D p7 p77 = p63 := fw (rotD (flipD h24)) (rotD h461) (rotD (flipD h937)) h966
  have h1053 : D p65 p11 = p38 := fw (flipD h34) (rotD (flipD h43)) h969 (flipD h356)
  have h1059 : D z p36 = p63 := fw (rotD h21) h758 h974 h1007
  have h1071 : D (0 : X) p27 = p54 := fw (flipD (rotD (flipD h80))) (flipD h363) (flipD h1053) (flipD h362)
  simp only [A, T, aD, nD]
  exact ⟨
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) h199) h227) (flipD h66)) h643) h338) (rotD h1071)) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : y = y) (flipD h1)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (rfl : x = x) h4) h78) (rotD h78)) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (rfl : y = y) h5) h81) h112) (rotD h279)) (rotD h686)) h889) h898) (rotD h1071))),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (rfl : y = y) h5) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (rfl : x = x) h4) h78) h143) h152) (flipD h260)) h642) h327) h1071) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) h199) h227) (flipD h66)) h643) h338) (rotD h1071)) h1071)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (rotD (flipD h0))) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (flipD h6)) (rotD h79)) (flipD h27)) h87) (flipD h73)) (rotD h643)) (rotD h819)) h1071) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) h199) h227) (flipD h66)) h643) h338) (rotD h1071)) h1071)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) h129) h79) (flipD h21)) h86) (flipD h254)) (rotD h96)) h508) (rotD h1071)) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) h199) h227) (flipD h66)) h643) h338) (rotD h1071))),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) h199) h227) (flipD h66)) h643) h338) (rotD h1071)) h959) h889) (flipD h931)) (rotD h93)) (flipD h75)) (rotD h1071)) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) h199) h227) (flipD h66)) h643) h338) (rotD h1071))),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : z = z) (flipD h4)) h78) h143) h152) (flipD h68)) (flipD h810)) (rotD h821)) (rotD h90)) (rotD h138)) (rotD h279)) (flipD h167)) h990) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) h112) (rotD h279)) (flipD h167)) h990)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) h112) (rotD h279)) (flipD h167)) h990) (rotD h1000)) (rotD h95)) (rotD h229)) h227) (rotD (flipD h16))) (rotD (flipD h3))) (Eq.symm (rfl : z = z)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) h102) (rotD h79)) h79) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : z = z) (flipD h4)) h78) (flipD h60)) (rotD h88)) h146) (flipD h810)) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : z = z) (flipD h4)) h78) h143) h152) (flipD h68)) (flipD h810))),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (rfl : y = y) h6) (rotD h79)) h79) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (rfl : z = z) h7) (rotD h80)) (flipD h39)) h84) (rotD (flipD h174))) h990) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) h112) (rotD h279)) (flipD h167)) h990)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : x = x) (di x)) (flipD h0)) (flipD h6)) (rotD h79)) (rotD (flipD h100))) (rotD (flipD h0))) (Eq.symm (rfl : x = x)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) h129) h79) (rotD (flipD h127))) (rotD (flipD h1))) (Eq.symm (rfl : y = y)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : x = x) (di x)) (flipD h0)) (flipD h6)) (rotD h79)) (rotD (flipD h100))) (rotD (flipD h0))) (flipD (rotD h0))) (di (0 : X))) (Eq.symm (rfl : (0 : X) = 0)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rfl : z = z) (flipD h199)) h227) (rotD (flipD h125))) (rotD h93)) (Eq.symm (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (rfl : x = x) (flipD h0)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) (rotD h81)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) h199) h227) (flipD h66)) h643) h338) (rotD h1071)) (flipD (rotD h925))) (rotD h93))),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : z = z) (flipD h4)) h78) h143) h152) (flipD h68)) (flipD h810)) (rotD (flipD h810))) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : z = z) (flipD h4)) h78) (rotD h78)) (cd (rfl : (0 : X) = 0) (cd (rfl : z = z) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : z = z) (flipD h4)) h78) h143) h152) (flipD h68)) (flipD h810)) (rotD h821)) (rotD h90)) (rotD h448)) h97) h694) (flipD h810)) (rotD h810)) (di (0 : X))) (Eq.symm (rfl : (0 : X) = 0)),
    Eq.trans (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : y = y) (flipD h2)) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (rfl : z = z) (flipD h4)) h78) h143) h152) (flipD h68)) (flipD h810)) (cd (rfl : (0 : X) = 0) (cd (cd (rfl : (0 : X) = 0) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : x = x) h2) h77) (rotD h77)) (cd (rfl : (0 : X) = 0) (cd (rfl : x = x) (cd (rfl : (0 : X) = 0) (cd (rfl : y = y) (rfl : z = z) (flipD h5)) h81) h112) (rotD h279)) (flipD h167)) h990) (rotD (flipD h1059))) (flipD h3)) (Eq.symm (cd (rfl : (0 : X) = 0) (rfl : z = z) (flipD h3)))⟩

theorem cy (x y z : X) : A x y z = A y z x :=
  (three x y z).1
theorem sw (x y z : X) : A x z y = -A x y z :=
  (three x y z).2.1
theorem an (x y z : X) : A (-x) y z = -A x y z :=
  (three x y z).2.2.1
theorem slide (x y z : X) : A (x + y) y z = A x y z :=
  (three x y z).2.2.2.1
theorem fixed (x y z : X) : T y z (A x y z) = A x y z :=
  (three x y z).2.2.2.2.1
theorem twice (x y z : X) : T x y (T x y z) = T y x z :=
  (three x y z).2.2.2.2.2.1
theorem back (x y z : X) : T x y (T y x z) = z :=
  (three x y z).2.2.2.2.2.2.1
theorem tslide (x y z : X) : T x (x + y) z = T x y z :=
  (three x y z).2.2.2.2.2.2.2.1
theorem tinv (x y z : X) : T (-x) y z = T y x z :=
  (three x y z).2.2.2.2.2.2.2.2.1
theorem tl (x y : X) : T x y x = x :=
  (three x y 0).2.2.2.2.2.2.2.2.2.1
theorem tr (x y : X) : T x y y = y :=
  (three x y 0).2.2.2.2.2.2.2.2.2.2.1
theorem rep (x y : X) : A x x y = 0 :=
  (three x y 0).2.2.2.2.2.2.2.2.2.2.2.1
theorem changeBase (x y z : X) : -x + ((x + y) + z) = (y + z) + A x y z :=
  (three x y z).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem flat (x y z : X) : A (T x y z) x z = 0 :=
  (three x y z).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem sumT (x y z : X) : T x y z + T y x z = -z :=
  (three x y z).2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem value (x y z : X) : T y z x = x + A x y z := (plus _ _).symm
theorem az (x y : X) : A 0 x y = 0 := by
  unfold A T
  rw [nz, unit, ru, cm y x, opp]
theorem an2 (x y z : X) : A x (-y) z = -A x y z := by rw [cy, an, ← cy]
theorem sw12 (x y z : X) : A y x z = -A x y z := by rw [cy y, sw, ← cy]
theorem rep2 (x y : X) : A x y y = 0 := by rw [cy, rep]
theorem rep3 (x y : X) : A x y x = 0 := by rw [← cy x x y, rep]
theorem t0 (x y : X) : T x y 0 = 0 := by rw [value, az, ru]
theorem fixIff (x y z : X) : T y z x = x ↔ A x y z = 0 := by
  rw [value]
  exact ⟨fun h => inj x (h.trans (ru x).symm), fun h => by rw [h, ru]⟩
theorem doubleA (x y z : X) : A (A x y z) y z = 0 :=
  (fixIff _ _ _).mp (fixed _ _ _)
theorem neg0 {x : X} (h : -x = 0) : x = 0 := by rw [← nn x, h, nz]

-- Expansion of the associator, following Bruck, A Survey of Binary
-- Systems, Chapter VIII, section 3.
theorem splitFour (w x a b c : X) (h : (w + x) + c = (w + a) + (x + b)) :
    c = (T x w b + T w x a) + A (-w + x) (T x w b) (T w x a) := by
  have k : x + (-w + c) = a + (-w + (x + b)) := by
    apply inj (-w)
    change -w + (x + (-w + c)) = -w + (a + (-w + (x + b)))
    rw [← mf, plus, ← mf, plus, h]
  have t (p q r : X) : q + (p + r) = (p + q) + T p q r := (plus _ _).symm
  rw [t (-w) x c, tinv, t x (-w) b, cm x (-w),
    show T x (-w) b = T w x b by rw [value, sw, an2, nn, ← value]] at k
  have j := congrArg (T w x) k
  rw [tm, back, tm, tm, tm, tm, tn, tl, tr, twice, cm (T w x a)] at j
  rw [← changeBase, ← j, undo]

theorem expansion (w x y z : X) :
    A (w + x) y z = T w x (A w y z) + T x w (A x y z) ∧
    A (-w + x) (T x w (A x y z)) (T w x (A w y z)) = 0 := by
  have e (v : X) := splitFour w x (A w v z) (A x v z) (A (w + x) v z) (by
    rw [← value, ← value, ← value, tm])
  have i := e y
  have j := e (-y)
  rw [an2, an2, an2, tn, tn, ← nm, an2,
    show ∀ u v t : X, A u v (-t) = -A u v t from fun u v t => by rw [← cy, an, cy t],
    nn, i, nm] at j
  have q := selfNeg (inj _ j).symm
  exact ⟨by rw [i, q, ru, cm], q⟩

theorem expandA (w x y z : X) :
    A (w + x) y z = T w x (A w y z) + T x w (A x y z) := (expansion w x y z).1

theorem expandZero (w x y z : X) (h : A x y z = 0) :
    A (w + x) y z = T w x (A w y z) := by rw [expandA, h, t0, ru]

theorem common (w x y z : X) : A (A w y z) (A x y z) x = 0 := by
  have h := (expansion w (w + x) y z).2
  have ts (a b t : X) : T (a + b) a t = T b a t := by
    rw [← twice, tslide, tslide, twice]
  rw [undo, tslide, ts, expandA, tm, back, twice] at h
  have j := congrArg (T x w) h
  rw [ta, tl, tm, back, back, t0, cy x, cm (T x w _), sw,
    expandZero _ _ _ _ (flat x w _) ] at j
  have r := congrArg (T (T x w (A w y z)) (A x y z)) (neg0 j)
  rw [back, t0] at r
  rwa [cy]

theorem common2 (w x y z : X) : A (A w y z) (A x y z) z = 0 := by
  have h := common w (x + z) y z
  have s : A (x + z) y z = A x y z := by rw [sw, slide, sw, nn]
  rw [s, ← cy (x + z), cm x z, expandZero _ _ _ _ (by rw [cy, common])] at h
  have r := congrArg (T x z) h
  rw [back, t0] at r
  rwa [cy] at r

theorem common1 (w x y z : X) : A (A w y z) (A x y z) y = 0 := by
  have h := common2 w x z y
  rwa [sw w, sw x, an, an2, nn] at h

theorem closedFix {a b y z : X} (h : A a y z = 0) (k : A b y z = 0) :
    A (a + b) y z = 0 := by rw [expandA, h, k, t0, t0, unit]

theorem fixMove (x y z : X) (h : A x y z = 0) : T y z x = x := (fixIff _ _ _).mpr h

theorem regroup (w x y z : X) :
    A (w + x) y z = (A w y z + A x y z) +
      (A (A w y z) w x + A (A x y z) x w) := by
  let a := A w y z
  let b := A x y z
  let c := A a w x
  let d := A b x w
  have ha : A a a b = 0 := rep _ _
  have hb : A b a b = 0 := rep3 _ _
  have hw : A w a b = 0 := by rw [cy, sw12, common x w, nz]
  have hx : A x a b = 0 := by rw [cy]; exact common w x y z
  have hc : T a b c = c := by
    unfold c
    rw [ta, fixMove _ _ _ ha, fixMove _ _ _ hw, fixMove _ _ _ hx]
  have hd : T b a d = d := by
    have r : T a b d = d := by
      unfold d
      rw [ta, fixMove _ _ _ hb, fixMove _ _ _ hx, fixMove _ _ _ hw]
    rw [← twice, r, r]
  have h1 : A b d c = 0 := by
    unfold c d
    rw [cy, sw b w x, an, sw12 (A a w x), common a b, nz, nz]
  have h2 : A a d c = 0 := by
    unfold c d
    rw [cy, sw b w x, an, common b a, nz]
  have j := splitFour a b c d (-(a + b) + A (w + x) y z) (by rw [plus, expandA, value, value])
  rw [hc, hd, closedFix (by rw [an, h2, nz]) h1, ru, cm d c] at j
  exact (plus (a + b) _).symm.trans (congrArg (fun t : X => a + b + t) j)

theorem an3 (x y z : X) : A x y (-z) = -A x y z := by rw [← cy, an, cy z]

theorem partA (w x y z : X) : A (A (A w x y) w z) x y = 0 := by
  have k (v : X) : A (A (A w x y) w v + A (A v x y) v w) x y = 0 := by
    have h := doubleA (w + v) x y
    rw [regroup w v] at h
    have e := closedFix (show A (-(A w x y + A v x y)) x y = 0 by
      rw [an, closedFix (doubleA _ _ _) (doubleA _ _ _), nz]) h
    rwa [undo] at e
  have j := k (-z)
  rw [an3, an, an, an2, nn] at j
  have g := closedFix (show A (-(A (A w x y) w z + A (A z x y) z w)) x y = 0 by
    rw [an, k, nz]) j
  rw [nm, mf, opp, ru, nn] at g
  exact g

theorem partB (w x y z : X) : A (A (A w x y) w z) w x = 0 := by
  apply (fixIff _ _ _).mp
  let a := A w x y
  let b := A z w x
  have ha : T w x a = a := by unfold a; rw [← cy y w x, fixed]
  have hb : A b a w = 0 := by unfold a b; rw [← cy y w x, common1]
  have hp : A (A a w z) z b = 0 := by
    unfold b
    rw [← cy x z w, sw x, an3, sw, common2, nz, nz]
  change T w x (A a w z) = _
  rw [ta, ha, tl, value z, ← cy (z + _), expandZero _ _ _ _ hb, cy z a w,
    fixMove _ _ _ hp]

theorem exp2 (a b c d : X) :
    A a (b + c) d = T b c (A a b d) + T c b (A a c d) := by
  rw [cy, expandA, ← cy a, ← cy a c]

theorem rawC (w x y z : X) :
    A (A (A w x y) w z) x z =
      T (A (A w x y) x z) (A w x y) (A (A (A w x y) x z) w z) := by
  let a := A w x y
  let b := A w x z
  let p := A a w z
  let q := A a x z
  have e : A a b z = 0 := by
    unfold a b
    rw [← cy y w x, ← cy z w x, common]
  have f : A q b z = 0 := common2 a w x z
  have g (u : X) : T w b (A u w z) = A u w z := by
    apply (fixIff _ _ _).mpr
    unfold b
    rw [cy w x z, sw x w z, an3, sw, common1, nz, nz]
  have i : T a q p = p := by
    apply (fixIff _ _ _).mpr
    unfold p q
    rw [cy a w z, cy a x z, sw, common2, nz]
  have j : T x z p = p + T q a (A q w z) := by
    change T x z (A a w z) = _
    rw [ta, tr, value a x z, value w x z]
    change A (a + q) (w + b) z = _
    rw [expandA, exp2, exp2 q, e, f, t0, ru, ru, g, g, i]
  rw [value] at j
  exact inj p j

theorem equalC (w x y z : X) :
    A (A (A w x y) w z) x z = A (A (A w x y) x z) w z := by
  have j := rawC w (-x) y z
  rw [an2 w, an, an, an2, nn, an, an2, nn, value, an3] at j
  have i := rawC w x y z
  rw [value] at i
  have h := selfNeg (inj _ (i.symm.trans j))
  rwa [h, ru] at i

theorem partC (w x y z : X) : A (A (A w x y) w z) x z = 0 := by
  let a := A w x y
  let p := A a w z
  let q := A a x z
  let k := A p x z
  have h : A q w z = k := (equalC w x y z).symm
  have hp : T w x p = p := (fixIff _ _ _).mpr (partB _ _ _ _)
  have hq : T x w q = q := by
    apply (fixIff _ _ _).mpr
    have j := partB x w y z
    rw [sw12 w x y, an, an] at j
    exact neg0 j
  have hk : T p q k = k := by
    apply (fixIff _ _ _).mpr
    unfold k q
    rw [sw, sw12 (A a x z), common a p, nz, nz]
  have hk' : T q p k = k := by rw [← twice, hk, hk]
  have g := doubleA a (w + x) z
  rw [exp2 a, hp, hq] at g
  change A (p + q) (w + x) z = 0 at g
  rw [exp2, expandA p q, expandA p q, show A p w z = 0 from doubleA _ _ _,
      show A q x z = 0 from doubleA _ _ _, t0, t0, unit, ru, h, hk'] at g
  change T w x k + T x w (T p q k) = 0 at g
  rw [hk, sumT] at g
  exact neg0 g

def Depth (S : Set X) : ℕ → X → Prop
  | 0, u => u = 0
  | n + 1, u => ∀ x ∈ S, ∀ y ∈ S, Depth S n (A u x y)

variable {S : Set X}

theorem dz (S : Set X) (n : ℕ) : Depth S n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro x _ y _
    rw [az]
    exact ih

theorem dn {n : ℕ} {u : X} (h : Depth S n u) : Depth S n (-u) := by
  induction n generalizing u with
  | zero => change u = 0 at h; rw [h, nz]; exact dz _ _
  | succ n ih =>
    intro x hx y hy
    rw [an]
    exact ih (h x hx y hy)

theorem six {a b c d u : X} {n : ℕ} (h : S ⊆ {a,b,c,d})
    (ab : Depth S n (A u a b)) (ac : Depth S n (A u a c)) (ad : Depth S n (A u a d))
    (bc : Depth S n (A u b c)) (bd : Depth S n (A u b d)) (cd' : Depth S n (A u c d)) :
    Depth S (n + 1) u := by
  intro x hx y hy
  have i := h hx
  have j := h hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at i j
  rcases i with rfl|rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl|rfl <;>
    first | assumption | (rw [rep2]; exact dz _ _) | (rw [sw]; apply dn; assumption)

theorem corner (w x y z : X) (h : S ⊆ {w,x,y,z}) :
    Depth S 1 (A (A w x y) w z) := by
  refine six h (partB _ _ _ _) ?_ (doubleA _ _ _) (partA _ _ _ _) (partC _ _ _ _) ?_
  · have k := partB w y x z
    rw [sw w x y, an, an] at k
    exact neg0 k
  · have k := partC w y x z
    rw [sw w x y, an, an] at k
    exact neg0 k

theorem face (a b c d : X) (h : S ⊆ {a,b,c,d}) : Depth S 2 (A a b c) := by
  refine six h ?_ ?_ (corner _ _ _ _ h) ?_ ?_ ?_
  · rw [← cy c a b, doubleA]; exact dz _ _
  · rw [cy a b c, sw, doubleA, nz]; exact dz _ _
  · rw [doubleA]; exact dz _ _
  · rw [cy a b c]; exact corner b c a d (by intro v hv; have j := h hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at j ⊢; tauto)
  · rw [← cy c a b]; exact corner c a b d (by intro v hv; have j := h hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at j ⊢; tauto)

theorem vertex (a b c d : X) (h : S ⊆ {a,b,c,d}) : Depth S 3 a := by
  refine six h ?_ ?_ ?_ (face _ _ _ _ h) ?_ ?_
  · rw [rep]; exact dz _ _
  · rw [rep]; exact dz _ _
  · rw [rep]; exact dz _ _
  · exact face a b d c (by intro v hv; have j := h hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at j ⊢; tauto)
  · exact face a c d b (by intro v hv; have j := h hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at j ⊢; tauto)

def Span (S : Set X) : Prop :=
  ∀ K : Set X, 0 ∈ K → S ⊆ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) → K = Set.univ

def Central (z : X) := ∀ x y : X, A z x y = 0

theorem test (g : Span S) {u : X} (h : Depth S 1 u) : Central u := by
  have f (v w : X) (p : ∀ s ∈ S, A s v w = 0) (x : X) : A x v w = 0 := by
    have t := g {k | A k v w = 0} (az _ _) (fun s hs => p s hs)
      (fun _ ha _ hb => closedFix ha hb)
    change x ∈ {k | A k v w = 0}
    rw [t]; trivial
  intro x y
  rw [cy]
  apply f
  intro s hs
  rw [cy]
  apply f
  intro t ht
  rw [cy]
  exact h s hs t ht

theorem assocC {z : X} (h : Central z) (a b : X) : z + (a + b) = (z + a) + b := by
  have j := changeBase z a b
  rw [h, ru] at j
  rw [← j, plus]

theorem medC {z v : X} (h : Central z) (k : Central v) (a b : X) :
    (z + a) + (v + b) = (z + v) + (a + b) := by
  rw [← assocC h, cm a, ← assocC k, cm b a, assocC h]

structure Core (K : Set X) : Prop where
  zero : 0 ∈ K
  plusK : ∀ {a b}, a ∈ K → b ∈ K → a + b ∈ K
  cent : ∀ {a}, a ∈ K → Central a

theorem zn {a : X} (h : Central a) : Central (-a) := by
  intro x y
  rw [an, h, nz]

theorem Core.minus {K : Set X} (c : Core K) {a : X} (h : a ∈ K) : -a ∈ K := by
  rw [← dbl]; exact c.plusK h h

theorem cyclic (x : X) (h : Central x) : Core ({0,x,-x} : Set X) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> subst a <;> subst b <;>
      simp [unit, ru, dbl, nn, nz, opp, show x + -x = 0 by rw [cm, opp]]
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · exact az
    · exact h
    · exact zn h

theorem spanCore (l : List X) (h : ∀ x ∈ l, Central x) :
    ∃ K : Finset X, Core (K : Set X) ∧ (∀ x ∈ l, x ∈ K) ∧ K.card ≤ 3 ^ l.length := by
  classical
  induction l with
  | nil =>
    refine ⟨{0}, ⟨by simp, ?_, ?_⟩, by simp, by simp⟩
    · intro a b ha hb
      simp at ha hb
      simp [ha, hb, unit]
    · intro a ha
      simp at ha
      subst a
      exact az
  | cons x l ih =>
    obtain ⟨K, c, inc, le⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    let F : Finset X := {0,x,-x}
    have f : Core (F : Set X) := by
      simpa only [F, Finset.coe_insert, Finset.coe_singleton] using cyclic x (h x (by simp))
    let U := (F ×ˢ K).image (fun p => p.1 + p.2)
    have mem (a b : X) (i : a ∈ F) (j : b ∈ K) : a + b ∈ U :=
      Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨i,j⟩, rfl⟩
    have inc' (b : X) (j : b ∈ K) : b ∈ U := by simpa only [unit] using mem 0 b f.zero j
    refine ⟨U, ⟨inc' 0 c.zero, ?_, ?_⟩, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨⟨u,v⟩, i, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨⟨w,t⟩, j, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨iu,iv⟩ := Finset.mem_product.mp i
      obtain ⟨iw,it⟩ := Finset.mem_product.mp j
      change (u + v) + (w + t) ∈ U
      rw [medC (f.cent iu) (f.cent iw)]
      exact mem _ _ (f.plusK iu iw) (c.plusK iv it)
    · intro a ha
      obtain ⟨⟨u,v⟩, i, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨iu,iv⟩ := Finset.mem_product.mp i
      exact fun a b => closedFix (f.cent iu a b) (c.cent iv a b)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | i
      · simpa only [ru] using mem a 0 (by simp [F]) c.zero
      exact inc' a (inc a i)
    · have lf : F.card ≤ 3 := by
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (by simp)))
      apply le_trans Finset.card_image_le
      rw [Finset.card_product, List.length_cons, pow_succ']
      exact Nat.mul_le_mul lf le

variable {K : Set X}

def rel (c : Core K) : Setoid X where
  r x y := ∃ a ∈ K, a + x = y
  iseqv := {
    refl := fun x => ⟨0,c.zero,unit x⟩
    symm := by
      rintro x _ ⟨a,ha,rfl⟩
      exact ⟨-a,c.minus ha,undo a x⟩
    trans := by
      rintro x _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨b + a,c.plusK hb ha,(assocC (c.cent hb) _ _).symm⟩ }

def proj (c : Core K) (x : X) : Quotient (rel c) := Quotient.mk _ x

abbrev factor (c : Core K) : Space (Quotient (rel c)) where
  zero := proj c 0
  add := Quotient.lift₂ (fun a b => proj c (a + b)) (by
    rintro a b _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact Quotient.sound (show (rel c).r _ _ from
      ⟨x + y,c.plusK hx hy,(medC (c.cent hx) (c.cent hy) a b).symm⟩))
  neg := Quotient.lift (fun a => proj c (-a)) (by
    rintro a _ ⟨x,hx,rfl⟩
    exact Quotient.sound (show (rel c).r _ _ from ⟨-x,c.minus hx,(nm _ _).symm⟩))
  cm := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (proj c) (cm x y)
  unit := by rintro ⟨x⟩; exact congrArg (proj c) (unit x)
  dbl := by rintro ⟨x⟩; exact congrArg (proj c) (dbl x)
  nn := by rintro ⟨x⟩; exact congrArg (proj c) (nn x)
  nm := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (proj c) (nm x y)
  undo := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (proj c) (undo x y)
  mf := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg (proj c) (mf x y z)

-- Collect all bottom-level associators. After killing these central
-- elements, every generator has depth one less.
theorem collect (s k : Finset X) (g : Span (s : Set X)) (hs : s.card ≤ 4)
    (n : ℕ) (h : ∀ x ∈ k, Depth (s : Set X) (n+1) x) :
    ∃ l : Finset X, l.card ≤ k.card * 16 ^ n ∧ (∀ x ∈ l, Central x) ∧
      ∀ (Y : Type) [Space Y] (f : X → Y),
        (∀ a b c, f (A a b c) = A (f a) (f b) (f c)) →
        (∀ a ∈ l, f a = 0) → ∀ x ∈ k, Depth (f '' (s : Set X)) n (f x) := by
  classical
  induction n generalizing k with
  | zero =>
    exact ⟨k, by simp, fun x hx => test g (h x hx), fun _ _ _ _ e => e⟩
  | succ n ih =>
    let r := (k ×ˢ s ×ˢ s).image (fun p => A p.1 p.2.1 p.2.2)
    have size : r.card ≤ k.card * 16 := by
      apply le_trans Finset.card_image_le
      rw [Finset.card_product, Finset.card_product]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hs hs)
    have hr : ∀ x ∈ r, Depth (s : Set X) (n+1) x := by
      intro x hx
      obtain ⟨⟨a,b,c⟩, i, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_product] at i
      exact h a i.1 b i.2.1 c i.2.2
    obtain ⟨l, le, cent, q⟩ := ih r hr
    refine ⟨l, le.trans ?_, cent, ?_⟩
    · rw [pow_succ', ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ size
    · intro Y _ f m e x hx u hu v hv
      obtain ⟨a,ha,rfl⟩ := hu
      obtain ⟨b,hb,rfl⟩ := hv
      rw [← m]
      exact q Y f m e _ (Finset.mem_image.mpr ⟨(x,a,b),
        Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr ⟨ha,hb⟩⟩, rfl⟩)

theorem liftBound {F : Finset X} (c : Core (F : Set X)) {m n : ℕ} (h : F.card ≤ m)
    (q : Nonempty (Quotient (rel c) ↪ Fin n)) : Nonempty (X ↪ Fin (m * n)) := by
  classical
  obtain ⟨e⟩ := q
  let f : (↥F × Quotient (rel c)) → X := fun p => p.1.val + p.2.out
  have sur : Function.Surjective f := by
    intro x
    have eq : proj c (proj c x).out = proj c x := Quotient.out_eq _
    obtain ⟨a,ha,ha'⟩ := Quotient.exact eq
    exact ⟨(⟨a,ha⟩,proj c x),ha'⟩
  let : Fintype (Quotient (rel c)) := Fintype.ofInjective e e.injective
  have le : Fintype.card (Quotient (rel c)) ≤ n := by
    simpa using Fintype.card_le_of_injective e e.injective
  have p : Nonempty ((↥F × Quotient (rel c)) ↪ Fin (m*n)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using Nat.mul_le_mul h le
  obtain ⟨i⟩ := p
  exact ⟨(Function.Embedding.ofSurjective f sur).trans i⟩

def bound : ℕ → ℕ
  | 0 => 1
  | n+1 => 3 ^ (4 * 16 ^ n) * bound n

theorem uniform (n : ℕ) (s : Finset X) (g : Span (s : Set X)) (hs : s.card ≤ 4)
    (h : ∀ x ∈ s, Depth (s : Set X) n x) : Nonempty (X ↪ Fin (bound n)) := by
  classical
  induction n generalizing X with
  | zero =>
    have r := g {0} rfl (fun x hx => h x hx) (by
      intro a ha b hb
      simp at ha hb
      simp [ha, hb, unit])
    have e (x : X) : x = 0 := by
      change x ∈ ({0} : Set X)
      rw [r]; trivial
    exact ⟨⟨fun _ => (0 : Fin 1), fun a b _ => (e a).trans (e b).symm⟩⟩
  | succ n ih =>
    obtain ⟨l, le, cent, drop⟩ := collect s s g hs n h
    obtain ⟨F,c,inc,card⟩ := spanCore l.toList (by simpa using cent)
    let Y := Quotient (rel c)
    let : Space Y := factor c
    let f : X → Y := proj c
    have kill (x : X) (hx : x ∈ l) : f x = 0 := by
      symm
      exact Quotient.sound (show (rel c).r 0 x from ⟨x,inc x (by simpa using hx),ru x⟩)
    have d := drop Y f (fun _ _ _ => rfl) kill
    have sg : Span (↑(s.image f) : Set Y) := by
      intro U hu subU cl
      have u := g (f ⁻¹' U) hu (fun a ha => subU (Finset.mem_image_of_mem f ha))
        (fun a ha b hb => cl (f a) ha (f b) hb)
      apply Set.eq_univ_of_forall
      rintro ⟨a⟩
      change a ∈ f ⁻¹' U
      rw [u]; trivial
    rw [bound]
    refine liftBound c ?_ (ih (s.image f) sg (Finset.card_image_le.trans hs) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.coe_image]
      exact d x hx))
    rw [Finset.length_toList] at card
    exact card.trans (Nat.pow_le_pow_right (by decide) (le.trans (Nat.mul_le_mul_right _ hs)))

theorem four (a b c d : X) (g : Span ({a,b,c,d} : Set X)) :
    Nonempty (X ↪ Fin (bound 3)) := by
  classical
  let s : Finset X := {a,b,c,d}
  have coe : (s : Set X) = {a,b,c,d} := by ext; simp [s]
  have size : s.card ≤ 4 := by
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  apply uniform 3 s (coe.symm ▸ g) size
  intro x hx
  change x ∈ (s : Set X) at hx
  rw [coe] at hx ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact vertex x b c d Set.Subset.rfl
  · exact vertex x a c d (by intro v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact vertex x a b d (by intro v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · exact vertex x a b c (by intro v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

structure Steiner (Y : Type) where
  op : Y → Y → Y
  comm : ∀ x y, op x y = op y x
  idem : ∀ x, op x x = x
  cancel : ∀ x y, op x (op x y) = y
  distrib : ∀ x y z, op x (op y z) = op (op x y) (op x z)

variable {Y : Type}

abbrev coords (P : Steiner Y) (o : Y) : Space Y where
  zero := o
  neg := P.op o
  add := fun x y => P.op o (P.op x y)
  cm := fun x y => congrArg (P.op o) (P.comm x y)
  unit := P.cancel o
  dbl := fun x => congrArg (P.op o) (P.idem x)
  nn := P.cancel o
  nm := by
    intro x y
    change P.op o (P.op o (P.op x y)) = P.op o (P.op (P.op o x) (P.op o y))
    rw [P.distrib o x y]
  undo := by
    intro x y
    change P.op o (P.op (P.op o x) (P.op o (P.op x y))) = y
    rw [← P.distrib, P.cancel, P.cancel]
  mf := by
    intro x y z
    change P.op o (P.op (P.op o (P.op x y)) (P.op o (P.op x z))) =
      P.op o (P.op (P.op o x) (P.op o (P.op y z)))
    rw [← P.distrib, ← P.distrib x, ← P.distrib o x]

theorem steinerBound (P : Steiner Y) (o a b c d : Y)
    (g : ∀ S : Set Y, o ∈ S → a ∈ S → b ∈ S → c ∈ S → d ∈ S →
      (∀ x ∈ S, ∀ y ∈ S, P.op x y ∈ S) → S = Set.univ) :
    Nonempty (Y ↪ Fin (bound 3)) := by
  let : Space Y := coords P o
  apply four a b c d
  intro S ho subS addS
  refine g S ho (subS (by simp)) (subS (by simp)) (subS (by simp)) (subS (by simp)) ?_
  intro x hx y hy
  have k := addS _ (addS _ hx _ hy) _ (addS _ hx _ hy)
  rw [dbl] at k
  change P.op o (P.op o (P.op x y)) ∈ S at k
  rwa [P.cancel] at k

-- Three parallel classes of lines in the Moufang net, as in Nagy's
-- Burnside problems for Moufang and Bol loops of small exponent.
variable {L : Type} [ml : MoufangLoop L]

def I (x : L) := x * x
def cross (x y : L) := I (x * y)
def same (x y : L) := (x * I y) * x

theorem flex (x y : L) : (x * y) * x = x * (y * x) := by
  simpa only [one_mul, mul_one] using (ml.moufang x 1 y).symm

theorem alt (x y : L) : (x * x) * y = x * (x * y) := by
  obtain ⟨z,rfl⟩ := (ml.rightBijective x).2 y
  change (x * x) * (z * x) = x * (x * (z * x))
  rw [ml.moufang, flex, flex x z]

variable (cube : ∀ x : L, (x * x) * x = 1)
include cube

theorem il (x y : L) : I x * (x * y) = y :=
  OMA.R_mo_487456_R1_H3_R1.mul_inv_cancel_left_of_mul_eq_one (cube x) y
theorem li (x y : L) : x * (I x * y) = y :=
  OMA.R_mo_487456_R1_H3_R1.mul_inv_cancel_left_of_mul_eq_one
    ((flex x x).symm.trans (cube x)) y
theorem ri (x y : L) : (y * x) * I x = y := by
  have r := ml.moufang x (y * x) (I x)
  rw [show I x * x = 1 from cube x, mul_one, flex] at r
  exact (ml.rightBijective x).1 ((ml.leftBijective x).1 r.symm)

theorem ii (x : L) : I (I x) = x := il cube x x

theorem im (x y : L) : I (x * y) = I y * I x := by
  have m := ml.moufang (x * y) (I y) (I x)
  rw [ri cube, il cube] at m
  apply (ml.leftBijective (x * y)).1
  change x * y * I (x * y) = x * y * (I y * I x)
  rw [show ∀ a : L, a * I a = 1 from fun a => (flex a a).symm.trans (cube a)]
  exact (ml.rightBijective (x * y)).1 ((one_mul _).trans m)

theorem cr (x y : L) : cross (cross x y) x = y := by
  unfold cross
  rw [im cube (I _), ii cube, il cube]
theorem cl (x y : L) : cross y (cross x y) = x := by
  unfold cross
  rw [im cube y, ii cube, ri cube]
theorem symmS (x y : L) : same x y = same y x := by
  have h := alt (x * I y) y
  change I (x * I y) * y = _ at h
  rw [im cube, ii cube, show (x * I y) * y = x by
    simpa only [ii cube] using ri cube (I y) x] at h
  exact h.symm
theorem canS (x y : L) : same x (same x y) = y := by
  unfold same
  rw [im cube, li cube, im cube, ii cube]
  simpa only [ii cube] using ri cube (I x) y

theorem centerLine (x b c : L) :
    same x (cross b c) = cross (cross c x) (cross x b) := by
  unfold same cross
  rw [ii cube, im cube (I _) (I _), ii cube, ii cube, ml.moufang]

theorem firstLine (x a b : L) :
    cross (cross a b) x = cross (cross x b) (same x a) := by
  have h := centerLine cube x b (cross a b)
  rw [cl cube] at h
  rw [h, cl cube]

theorem lastLine (x c a : L) :
    cross x (cross c a) = cross (same x a) (cross c x) := by
  have h := centerLine cube x (cross c a) c
  rw [cr cube] at h
  rw [h, cr cube]


omit cube

inductive Colour
  | r | g | b


open Colour

def third : Colour → Colour → Colour
  | r, r => r
  | g, g => g
  | b, b => b
  | g, b | b, g => r
  | r, b | b, r => g
  | g, r | r, g => b

def label (x y : L) : Colour → Colour → L
  | r, r | g, g | b, b => same x y
  | r, g | g, b | b, r => cross x y
  | g, r | b, g | r, b => cross y x

def star (x y : Colour × L) : Colour × L :=
  (third x.1 y.1, label x.2 y.2 x.1 y.1)

theorem diff (x y z : Colour × L) (h : y.1 ≠ z.1) :
    (star x y).1 ≠ (star x z).1 := by
  have f (i j : Colour) : third i (third i j) = j := by cases i <;> cases j <;> rfl
  intro e
  have t := congrArg (third x.1) (show third x.1 y.1 = third x.1 z.1 from e)
  rw [f, f] at t
  exact h t

include cube

theorem starComm (x y : Colour × L) : star x y = star y x := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  cases i <;> cases j <;> first | rfl | exact Prod.ext rfl (symmS cube u v)

theorem mixed (x y z : Colour × L) (h : y.1 ≠ z.1) :
    star x (star y z) = star (star x y) (star x z) := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  obtain ⟨k,w⟩ := z
  cases i <;> cases j <;> cases k <;> first
    | exact False.elim (h rfl)
    | exact Prod.ext rfl (firstLine cube u v w)
    | exact Prod.ext rfl (firstLine cube u w v)
    | exact Prod.ext rfl (lastLine cube u v w)
    | exact Prod.ext rfl (lastLine cube u w v)
    | exact Prod.ext rfl (centerLine cube u v w)
    | exact Prod.ext rfl (centerLine cube u w v)

theorem other (z : Colour × L) :
    ∃ u v : Colour × L, u.1 ≠ v.1 ∧ z.1 ≠ u.1 ∧ z.1 ≠ v.1 ∧ star u v = z := by
  obtain ⟨i,a⟩ := z
  cases i
  · refine ⟨(g,1),(b,cross a 1),?_,?_,?_,Prod.ext rfl (cl cube a 1)⟩ <;> intro e <;> cases e
  · refine ⟨(b,1),(r,cross a 1),?_,?_,?_,Prod.ext rfl (cl cube a 1)⟩ <;> intro e <;> cases e
  · refine ⟨(r,1),(g,cross a 1),?_,?_,?_,Prod.ext rfl (cl cube a 1)⟩ <;> intro e <;> cases e

omit cube

def net (cube : ∀ x : L, (x * x) * x = 1) : Steiner (Colour × L) where
  op := star
  comm := starComm cube
  idem := by
    rintro ⟨i,u⟩
    have e : same u u = u := by
      unfold same I
      rw [← flex, cube, one_mul]
    cases i <;> exact Prod.ext rfl e
  cancel := by
    rintro ⟨i,u⟩ ⟨j,v⟩
    cases i <;> cases j <;> first
      | exact Prod.ext rfl (canS cube u v)
      | exact Prod.ext rfl (cr cube u v)
      | exact Prod.ext rfl (cl cube v u)
  distrib := by
    intro x y z
    by_cases h : y.1 = z.1
    · obtain ⟨u,v,d,i,j,e⟩ := other cube z
      rw [← h] at i j
      rw [← e, mixed cube y u v d, mixed cube x _ _ (diff y u v d),
        mixed cube x y u i, mixed cube x y v j, mixed cube x u v d,
        mixed cube _ _ _ (diff x u v d)]
    exact mixed cube _ _ _ h

theorem loopBound (h3 : ∀ x : L, (x * x) * x = 1) (a b c : L) (gen : Generates L a b c) :
    Nonempty (L ↪ Fin (bound 3)) := by
  have h : Nonempty ((Colour × L) ↪ Fin (bound 3)) := by
    apply steinerBound (net h3) (r,1) (r,a) (r,b) (r,c) (g,1)
    intro S hr ha hb hc hg clS
    have op (x y : Colour × L) (hx : x ∈ S) (hy : y ∈ S) : star x y ∈ S :=
      clS _ hx _ hy
    have blue : (Colour.b,(1 : L)) ∈ S := by
      have t : (Colour.b,cross (1 : L) 1) ∈ S := op _ _ hr hg
      simpa only [cross, I, one_mul] using t
    let U := {x : L | (r,x) ∈ S}
    have inv (x : L) (hx : x ∈ U) : I x ∈ U := by
      have t : (r,same 1 x) ∈ S := op _ _ hr hx
      change (r,I x) ∈ S
      simpa only [same, one_mul, mul_one] using t
    have green (x : L) (hx : x ∈ U) : (g,x) ∈ S := by
      have t : (g,cross 1 (I x)) ∈ S := op _ _ blue (inv x hx)
      simpa only [cross, one_mul, ii h3] using t
    have sky (x : L) (hx : x ∈ U) : (Colour.b,x) ∈ S := by
      have t : (Colour.b,cross (I x) 1) ∈ S := op _ _ (inv x hx) hg
      simpa only [cross, mul_one, ii h3] using t
    have mul (x y : L) (hx : x ∈ U) (hy : y ∈ U) : x * y ∈ U := by
      have t : cross x y ∈ U := op _ _ (green x hx) (sky y hy)
      have k := inv _ t
      rwa [cross, ii h3] at k
    have full := gen U hr ha hb hc mul (by
      intro x y z hx hz e
      have t := mul _ _ (inv x hx) hz
      rwa [← e, il h3] at t) (by
      intro x y z hy hz e
      have t := mul _ _ hz (inv y hy)
      rwa [← e, ri h3] at t)
    apply Set.eq_univ_of_forall
    rintro ⟨i,x⟩
    have hx : x ∈ U := by rw [full]; trivial
    cases i
    · exact hx
    · exact green x hx
    · exact sky x hx
  obtain ⟨e⟩ := h
  exact ⟨(⟨fun x => (r,x), fun _ _ eq => congrArg Prod.snd eq⟩ : L ↪ Colour × L).trans e⟩

end FourPoints

theorem OMA.solution : OMA.R_mo_487456_R1_H3_R1.H2 := by
  refine ⟨FourPoints.bound 3, ?_⟩
  intro L ml adm _ _ cube
  obtain ⟨a,b,c,gen⟩ := adm.1
  exact FourPoints.loopBound cube a b c gen
