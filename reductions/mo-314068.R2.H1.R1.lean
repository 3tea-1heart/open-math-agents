import OMAReductions.R_mo_314068_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_314068_R2_H1_R1
open OMA.S_mo_314068

def H1 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H],
    Odd (Fintype.card G) →
    Fintype.card G = Fintype.card H →
    (Finset.univ.filter (fun x : G => orderOf x = 3)).card =
      (Finset.univ.filter (fun x : H => orderOf x = 3)).card →
    (∀ a b : G, a * b = b * a) →
    goodCount G 4 1 = goodCount H 4 1 →
    goodCount G 4 2 = goodCount H 4 2 →
    goodCount G 4 3 = goodCount H 4 3 →
    ∀ a b : H, a * b = b * a

-- The open case only concerns even-order groups. The odd-order case is decided
-- by four-element subsets and needs no analysis of involutions.
def H2 : Prop := ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H],
  Even (Fintype.card G) →
  Fintype.card G=Fintype.card H →
  (Finset.univ.filter (fun g : G => g*g≠1)).card=(Finset.univ.filter (fun h : H => h*h≠1)).card →
  (((Finset.univ.filter (fun a : G => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : G => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : G => orderOf a=4)).card =
  (((Finset.univ.filter (fun a : H => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : H => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : H => orderOf a=4)).card →
  (Finset.univ.filter (fun x : G => orderOf x=(Fintype.card G).minFac)).card =
  (Finset.univ.filter (fun x : H => orderOf x=(Fintype.card G).minFac)).card →
  (∀ k : ℕ, 2≤k → (∀ g : G, g≠1 → 3≤orderOf g) → (∀ h : H, h≠1 → 3≤orderOf h) →
    (∀ g : G, orderOf g ∣ k) → (∀ h : H, orderOf h ∣ k) →
    (Finset.univ.filter (fun B : Finset G => B.card=k ∧ ∃ g : G, g≠1 ∧ B.image (g*·)=B)).card =
    (Finset.univ.filter (fun B : Finset H => B.card=k ∧ ∃ h : H, h≠1 ∧ B.image (h*·)=B)).card) →
  (¬∃ n : ℕ, Odd n ∧ Fintype.card G=2*n ∧ (Finset.univ.filter (fun g : G => orderOf g=2)).card=n) →
  (¬∃ p : ℕ, p.Prime ∧ ∀ a : G, a≠1 → orderOf a=p) →
  ¬IsCyclic G → (∀ x y : G, x*y=y*x) → (∃ x y : H, x*y≠y*x) →
  (∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i=goodCount H m i) → False

theorem main : H1 → H2 → OMA.R_mo_314068_R2.H1 := by
  intro oddCase evenCase G H _ _ _ _ _ _ sz squares triples least periodic di elem cyc comm noncomm profile
  obtain ⟨a,b,hab⟩ := noncomm
  by_cases odd : Odd (Fintype.card G)
  · have oddH : Odd (Fintype.card H) := sz ▸ odd
    have noSmall (X : Type) [Group X] [Fintype X] (o : Odd (Fintype.card X))
        (m : ℕ) (hm : ¬Odd m) (x : X) : orderOf x ≠ m :=
      fun e => hm (e ▸ Odd.of_dvd_nat o (orderOf_dvd_card (x := x)))
    have eq2G : (Finset.univ.filter (fun a : G => orderOf a = 2)) = ∅ :=
      Finset.filter_false_of_mem (fun x _ => noSmall G odd 2 (by decide) x)
    have eq2H : (Finset.univ.filter (fun a : H => orderOf a = 2)) = ∅ :=
      Finset.filter_false_of_mem (fun x _ => noSmall H oddH 2 (by decide) x)
    have eq4G : (Finset.univ.filter (fun a : G => orderOf a = 4)) = ∅ :=
      Finset.filter_false_of_mem (fun x _ => noSmall G odd 4 (by decide) x)
    have eq4H : (Finset.univ.filter (fun a : H => orderOf a = 4)) = ∅ :=
      Finset.filter_false_of_mem (fun x _ => noSmall H oddH 4 (by decide) x)
    simp [eq2G,eq2H,eq4G,eq4H] at triples
    exact hab (oddCase G H odd sz triples comm (profile 4 1 (by decide) (by decide))
      (profile 4 2 (by decide) (by decide)) (profile 4 3 (by decide) (by decide)) a b)
  · exact evenCase G H (Nat.not_odd_iff_even.mp odd) sz squares triples least periodic
      di elem cyc comm ⟨a,b,hab⟩ profile

end OMA.R_mo_314068_R2_H1_R1
