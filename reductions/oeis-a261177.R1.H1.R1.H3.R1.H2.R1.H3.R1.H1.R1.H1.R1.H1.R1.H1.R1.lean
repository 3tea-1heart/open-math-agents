import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! Separate a score-preserving normalization of the original board from a numbered-tile obstruction on the resulting 978-pair arena. The first claim concerns arbitrary four-corner input boards and preserves their exact score; the second bounds tile 36 on every high ordered board in the arena. The break separates three certified entry prices from twelve disjoint physical obstruction prices. Original registered four-corner geometry: @sbkoth; centered divisor expression: @thehalvo; prior numerical Delacorte results: Pavlovsky. -/
open Finset
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Normalize without changing the original score, into the 978-pair arena. -/
def H1 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, q 59=0 → q 29=63 → q 47=7 → q 41=56 → 550468 < score q →
    ∃p, score p = score q ∧ fits p ∧ p 31 < p 63

/-- At the required score there are only two chairs for tile 36 in that ordered arena. -/
def H2 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, fits q → q 31 < q 63 → 550468 < score q → q 35=48 ∨ q 35=62

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
 intro normalize places q a b c d high
 obtain ⟨p,h,arena,order⟩:=normalize q a b c d high
 have hp:=h.symm ▸ high
 exact ⟨p,hp,arena,order,places p arena order hp⟩

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
