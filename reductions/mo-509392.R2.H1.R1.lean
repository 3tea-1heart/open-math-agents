import OMAReductions.R_mo_509392_R2

namespace OMA.R_mo_509392_R2_H1_R1
open OMA.S_mo_509392 Finset

/-- Grid components and the weak discrete isoperimetric inequality.
No path construction is needed in this step. -/
def H1 : Prop :=
  let perimeter := fun (S : Finset Cell) =>
    let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
    (X.filter fun p => (p.1-1,p.2) ∉ X).card +
    (X.filter fun p => (p.1+1,p.2) ∉ X).card +
    ((X.filter fun p => (p.1,p.2-1) ∉ X).card +
     (X.filter fun p => (p.1,p.2+1) ∉ X).card)
  let patch := fun (n : ℕ) (m : Cell → Cell) (S : Finset Cell) =>
    S.Nonempty ∧ (∀ p ∈ S, onBoard n p ∧ m p ≠ p ∧ m p ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adjacent a b) x y
  ∀ (n : ℕ) (m : Cell → Cell), packing n m → ∀ S : Finset Cell, S.Nonempty →
    (∀ p ∈ S, onBoard n p ∧ m p ≠ p ∧ m p ∈ S) →
    ∃ F : Finset (Finset Cell), F.Nonempty ∧ (∑ C ∈ F, C.card) = S.card ∧
      (∑ C ∈ F, perimeter C) = perimeter S ∧
      ∀ C ∈ F, C ⊆ S ∧ patch n m C ∧ C.card ≤ (perimeter C)^2

/-- A connected occupied patch with controlled perimeter suffices.
The path may use the rest of the board. -/
def H2 : Prop :=
  let perimeter := fun (S : Finset Cell) =>
    let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
    (X.filter fun p => (p.1-1,p.2) ∉ X).card +
    (X.filter fun p => (p.1+1,p.2) ∉ X).card +
    ((X.filter fun p => (p.1,p.2-1) ∉ X).card +
     (X.filter fun p => (p.1,p.2+1) ∉ X).card)
  let patch := fun (n : ℕ) (m : Cell → Cell) (S : Finset Cell) =>
    S.Nonempty ∧ (∀ p ∈ S, onBoard n p ∧ m p ≠ p ∧ m p ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adjacent a b) x y
  ∃ D : ℕ, ∀ (n : ℕ) (m : Cell → Cell), packing n m → ∀ C : Finset Cell,
    patch n m C → (perimeter C)^2 ≤ 50000000 * (32768 * 50000000) * C.card →
    ∃ P : List Cell, respectingPath n m P ∧ C.card ≤ D * P.length

private lemma scale (k p a L : ℕ) (pos : 0 < a) (iso : a ≤ p^2)
    (ratio : k*p ≤ L*a) (lim : p ≤ 50000000*k) :
    k^2 ≤ L^2*a ∧ p^2 ≤ 50000000*L*a := by
  have pp : 0 < p := Nat.pos_of_ne_zero (by
    intro e
    rw [e] at iso
    simp at iso
    omega)
  have kp : k ≤ L*p := by
    apply le_of_mul_le_mul_right _ pp
    calc
      k*p ≤ L*a := ratio
      _ ≤ L*p^2 := Nat.mul_le_mul_left L iso
      _ = L*p*p := by ring
  constructor
  · calc
      k^2 ≤ k*(L*p) := by rw [pow_two]; exact Nat.mul_le_mul_left k kp
      _ = L*(k*p) := by ring
      _ ≤ L*(L*a) := Nat.mul_le_mul_left L ratio
      _ = L^2*a := by ring
  · calc
      p^2 ≤ 50000000*k*p := by rw [pow_two]; exact Nat.mul_le_mul_right p lim
      _ = 50000000*(k*p) := by ring
      _ ≤ 50000000*(L*a) := Nat.mul_le_mul_left _ ratio
      _ = 50000000*L*a := by ring

theorem main : H1 → H2 → OMA.R_mo_509392_R2.H1 := by
  intro splitGrid localPath
  unfold OMA.R_mo_509392_R2.H1
  dsimp only
  intro M hM
  obtain ⟨D,paths⟩ := localPath
  let L : ℕ := 32768 * 50000000
  let R := 1024 * M.toNat
  refine ⟨R^2 * L^2 * D,0,?_⟩
  rintro n m _ pm z k pos ⟨S,_,closed,area,bd⟩ size
  let perimeter := fun (S : Finset Cell) =>
    let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
    (X.filter fun p => (p.1-1,p.2) ∉ X).card +
    (X.filter fun p => (p.1+1,p.2) ∉ X).card +
    ((X.filter fun p => (p.1,p.2-1) ∉ X).card +
     (X.filter fun p => (p.1,p.2+1) ∉ X).card)
  change perimeter S ≤ 50000000*k at bd
  have ne : S.Nonempty := by
    apply card_pos.mp
    have h : 0 < k^2 := by positivity
    omega
  obtain ⟨F,nf,areas,edges,valid⟩ := splitGrid n m pm S ne closed
  obtain ⟨C,hc,ratio⟩ : ∃ C ∈ F, k * perimeter C ≤ L * C.card := by
    by_contra! bad
    have strict : (∑ C ∈ F, L * C.card) < ∑ C ∈ F, k * perimeter C :=
      sum_lt_sum_of_nonempty nf bad
    rw [← mul_sum, ← mul_sum, areas, edges] at strict
    apply strict.not_ge
    calc
      k * perimeter S ≤ k * (50000000*k) := Nat.mul_le_mul_left _ bd
      _ = 50000000 * k^2 := by ring
      _ ≤ 50000000 * (32768 * S.card) := Nat.mul_le_mul_left _ area
      _ = L * S.card := by dsimp only [L]; ring
  obtain ⟨_,pc,iso⟩ := valid C hc
  have le : perimeter C ≤ ∑ B ∈ F, perimeter B :=
    single_le_sum (f := perimeter) (fun _ _ => Nat.zero_le _) hc
  rw [edges] at le
  obtain ⟨mass,shape⟩ := scale k (perimeter C) C.card L (card_pos.mpr pc.1) iso ratio (le.trans bd)
  obtain ⟨P,hp,len⟩ := paths n m pm C pc shape
  have nr : n ≤ R*k := by
    have eq : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
    have h : (n : ℤ) ≤ 1024 * (M.toNat : ℤ) * (k : ℤ) := by rwa [eq]
    dsimp only [R]
    exact_mod_cast h
  refine ⟨P,hp,?_⟩
  calc
    n^2 ≤ (R*k)^2 := Nat.pow_le_pow_left nr _
    _ = R^2*k^2 := mul_pow _ _ _
    _ ≤ R^2*(L^2*C.card) := Nat.mul_le_mul_left _ mass
    _ ≤ R^2*(L^2*(D*P.length)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len)
    _ = R^2*L^2*D*P.length := by ring

end OMA.R_mo_509392_R2_H1_R1
