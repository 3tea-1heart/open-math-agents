import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-!
For original boards with 60, 30, 48, 42 fixed at sites 0, 63, 7, 56, it suffices to study two literal
numbered-chair regions. The masks below list the permitted sites for each numbered tile, one row per
tile: bit s of row i allows tile i+1 at site s. Their union has 916 (tile,site) pairs. Once tile 12 is
at site 47 or 61, injectivity eliminates that site from every other row. In the 61 case, tile 32
cannot be at 58. These conditions give respectively the two exact 901- and 902-pair regions.
H1 is confinement of a hypothetical high-scoring board to this arena; H2 and H3 are actual score
bounds for the two possible placements. The threshold is four times 137617 in centered coordinates.
-/
open Finset
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
def H1 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x2000800000000000,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181023e,0x183c66663c1800,0x2400810000800020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x1000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x2480810000010066,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x480810000810066,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4000000000000000,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x2480810000810066,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x100,0x1866428181426618,0x200000000000000,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000800066,0x2480810000810064]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, q 59=0 → q 29=63 → q 47=7 → q 41=56 → 550468 < score q →
    ∃p, 550468 < score p ∧ fits p ∧ (p 11=47 ∨ (p 11=61 ∧ p 31≠58))

def H2 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x2000800000000000,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181023e,0x183c66663c1800,0x2400810000800020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x1000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x2480810000010066,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x480810000810066,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4000000000000000,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x2480810000810066,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x100,0x1866428181426618,0x200000000000000,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000800066,0x2480810000810064]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, fits q → q 11=47 → score q ≤ 550468

def H3 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x2000800000000000,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181023e,0x183c66663c1800,0x2400810000800020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x1000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x2480810000010066,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x480810000810066,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4000000000000000,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x2480810000810066,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x100,0x1866428181426618,0x200000000000000,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000800066,0x2480810000810064]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, fits q → q 11=61 → q 31≠58 → score q ≤ 550468
theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
 intro confine left right q c60 c30 c48 c42
 by_contra h
 obtain ⟨p,hp,fit,side⟩ := confine q c60 c30 c48 c42 (lt_of_not_ge h)
 rcases side with a | ⟨a,b⟩
 · exact (not_le_of_gt hp) (left p fit a)
 · exact (not_le_of_gt hp) (right p fit a b)
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
