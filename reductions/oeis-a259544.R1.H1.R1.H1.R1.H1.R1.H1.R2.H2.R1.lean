import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Reduction oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1 of step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2
-- Credit: @Falcury

-- Source: https://oeis.org/A259544
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386162
-- We strengthen the diameter obstruction by dropping both lower bounds
-- on z. The hypotheses only concern sublists of lengths 1 through 4.
-- Boundaries chosen by the number of viable search prefixes, to fit
-- four independently kernel-checked certificates in the time budget.
-- The corresponding sharp example of diameter 119 is
-- [0,5,6,27,47,101,111,119] from the parent classification.

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ b c d x y z w : Nat,
    1 ≤ b → b < 4 → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → w≤118 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) → False

def H2 : Prop :=
  ∀ b c d x y z w : Nat,
    4 ≤ b → b < 8 → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → w≤118 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) → False

def H3 : Prop :=
  ∀ b c d x y z w : Nat,
    8 ≤ b → b < 15 → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → w≤118 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) → False

def H4 : Prop :=
  ∀ b c d x y z w : Nat,
    15 ≤ b → b < 57 → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → w≤118 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) → False

theorem oriented (small : H1) (low : H2) (mid : H3) (high : H4) :
  ∀ b c d x y z w : Nat,
    0 < b → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → w≤118 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) → False := by
  intro b c d x y z w hb hbc hcd hdx hxy hyz hzw hbw hw hg
  by_cases a : b < 4
  · exact small b c d x y z w hb a hbc hcd hdx hxy hyz hzw hbw hw hg
  by_cases e : b < 8
  · exact low b c d x y z w (by omega) e hbc hcd hdx hxy hyz hzw hbw hw hg
  by_cases f : b < 15
  · exact mid b c d x y z w (by omega) f hbc hcd hdx hxy hyz hzw hbw hw hg
  exact high b c d x y z w (by omega) (by omega) hbc hcd hdx hxy hyz hzw hbw hw hg

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro small low mid high b c d x y z w hb hbc hcd hdx hxy hyz hzw hbw _ _ hw hg
  exact oriented small low mid high b c d x y z w hb hbc hcd hdx hxy hyz hzw hbw hw hg

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

