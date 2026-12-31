import OMAReductions.R_oeis_a324918_R1

-- Reduction oeis-a324918.R1.H2.R1 of step oeis-a324918.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a324918_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/296735
-- Credit: @para1lel for the binary split and the packed forest recurrence.
-- The local functions below mirror the private definitions in that reduction.
open Finset

/-- Count only nonempty slots, with width variable x and polynomial variable X = x+1.
D a t represents 2a-t letters and t slots. The binomial transform back to k slots
uses k.choose t. Summing over the splitting slot gives the two shifts in S by
Vandermonde and Pascal twice. This is a finite identity for each packed entry. -/
def H1 : Prop :=
  let pktB (N : ℕ) : ℕ := (N+1) * ((N+2)^3)^N + 2
  let pktSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
    Nat.brecOn (motive := fun _ => ℕ) n fun i =>
      match (motive := (x : ℕ) → Nat.below (motive := fun _ => ℕ) x → ℕ) i with
      | 0 => fun _ => 0
      | j+1 => fun w => w.1 + f j
  let pktGet (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 1
    | _+1, 0 => 0
    | i+1, j+1 => P (i+1) (j+1)
  let pktAux (N l p : ℕ) : ℕ := if l = 0 then p else p + p / (pktB N-1)
  let pktNext (N : ℕ) (P : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ
    | 0 => 0
    | k+1 => pktSum (fun b => pktSum (fun l =>
        pktGet P l (b+2) * pktAux N l (pktGet P (n-l) (k-b))) (n+1)) (k+1) * pktB N
  let pktRows (N x : ℕ) : ℕ → ℕ → ℕ :=
    Nat.brecOn (motive := fun _ => ℕ → ℕ → ℕ) x fun y =>
      match (motive := (z : ℕ) → Nat.below (motive := fun _ => ℕ → ℕ → ℕ) z → ℕ → ℕ → ℕ) y with
      | 0 => fun _ _ _ => 1
      | n+1 => fun w i k => if i = n+1 then pktNext N w.1 n k else w.1 i k
  let packedAt (N n k : ℕ) := pktRows N n n k % (pktB N-1)
  let geomAt (N n k : ℕ) :=
    let p := pktRows N n n k
    (p + p / (pktB N-1)) % (pktB N-1)
  ∃ D : ℕ → ℕ → Polynomial (ZMod 2),
    (∀ a t : ℕ, a < t → D a t = 0) ∧
    (
    let J (p : Polynomial (ZMod 2)) := p + p.divX
    let S (a t : ℕ) := ∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 t, D b i * J (D (a-b) (t-i))
    ∀ a t : ℕ, 1 ≤ a → 1 ≤ t →
      D a t = (Polynomial.X + 1) * ((if a=1 ∧ t=1 then 1 else 0) +
        D a (t+1) + S a (t+1) + S (a-1) (t-1) +
        ∑ b ∈ Ico 1 a, D b 1 * J (D (a-b) t))
    ) ∧
    (∀ N m : ℕ, 1 ≤ m → 2*m+2 ≤ N →
       (packedAt N (2*m-1) 3 : ZMod 2) = (D m 1).coeff 0 + (D (m+1) 3).coeff 0 ∧
       (packedAt N (2*m-1) 1 : ZMod 2) = (D m 1).coeff 0 ∧
       (geomAt N (2*m-1) 1 : ZMod 2) = (D m 1 + (D m 1).divX).coeff 0 ∧
       (packedAt N (2*m) 2 : ZMod 2) = (D (m+1) 2).coeff 0)

/-- Upper density 9/16 for the single convolution bit on two-slot coefficients. -/
def H2 : Prop :=
  ∀ D : ℕ → ℕ → Polynomial (ZMod 2),
    (∀ a t : ℕ, a < t → D a t = 0) →
    (
    let J (p : Polynomial (ZMod 2)) := p + p.divX
    let S (a t : ℕ) := ∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 t, D b i * J (D (a-b) (t-i))
    ∀ a t : ℕ, 1 ≤ a → 1 ≤ t →
      D a t = (Polynomial.X + 1) * ((if a=1 ∧ t=1 then 1 else 0) +
        D a (t+1) + S a (t+1) + S (a-1) (t-1) +
        ∑ b ∈ Ico 1 a, D b 1 * J (D (a-b) t))
    ) →
  let α (m : ℕ) := (D m 2).coeff 0
  let β (m : ℕ) := (D m 2).coeff 1
  let U (m : ℕ) := (if m=1 then 1 else 0) + α m + α (m+1) +
    ∑ i ∈ Ico 1 m, α (i+1) * β (m-i)
  ∀ d : ℕ, 4 ≤ d →
    let L := 2^d
    16 * (∑ i ∈ Ico L (2*L), (U i).val) ≤ 9 * L

/-- One-sided correlation. Summing U(i) times the sign (-1)^α(i+1) costs
at most L/16. This form uses only natural numbers. -/
def H3 : Prop :=
  ∀ D : ℕ → ℕ → Polynomial (ZMod 2),
    (∀ a t : ℕ, a < t → D a t = 0) →
    (
    let J (p : Polynomial (ZMod 2)) := p + p.divX
    let S (a t : ℕ) := ∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 t, D b i * J (D (a-b) (t-i))
    ∀ a t : ℕ, 1 ≤ a → 1 ≤ t →
      D a t = (Polynomial.X + 1) * ((if a=1 ∧ t=1 then 1 else 0) +
        D a (t+1) + S a (t+1) + S (a-1) (t-1) +
        ∑ b ∈ Ico 1 a, D b 1 * J (D (a-b) t))
    ) →
  let α (m : ℕ) := (D m 2).coeff 0
  let β (m : ℕ) := (D m 2).coeff 1
  let U (m : ℕ) := (if m=1 then 1 else 0) + α m + α (m+1) +
    ∑ i ∈ Ico 1 m, α (i+1) * β (m-i)
  ∀ d : ℕ, 4 ≤ d →
    let L := 2^d
    16 * (∑ i ∈ Ico L (2*L), (U i).val) ≤ 
      L + 32 * (∑ i ∈ Ico L (2*L), (U i).val * (α (i+1)).val)

theorem one184 (D : ℕ → ℕ → Polynomial (ZMod 2)) (recD :
    let J (p : Polynomial (ZMod 2)) := p + p.divX
    let S (a t : ℕ) := ∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 t, D b i * J (D (a-b) (t-i))
    ∀ a t : ℕ, 1 ≤ a → 1 ≤ t →
      D a t = (Polynomial.X + 1) * ((if a=1 ∧ t=1 then 1 else 0) +
        D a (t+1) + S a (t+1) + S (a-1) (t-1) +
        ∑ b ∈ Ico 1 a, D b 1 * J (D (a-b) t))
    ) (a : ℕ) (ha : 1 ≤ a) :
    (D a 1).coeff 0 = (if a = 1 then 1 else 0) + (D a 2).coeff 0 ∧
    (D a 1 + (D a 1).divX).coeff 0 = (D a 2).coeff 1 := by
  let P := (if a = 1 then 1 else 0) + D a 2
  have eq : D a 1 = Polynomial.X * P + P := by
    simpa [P,show Ico 1 2 = {(1:ℕ)} by decide,add_assoc,CharTwo.add_self_eq_zero,add_mul]
      using recD a 1 ha le_rfl
  have h0 : (D a 1).coeff 0 = P.coeff 0 := by
    rw [eq,Polynomial.coeff_add,Polynomial.coeff_X_mul_zero,zero_add]
  constructor
  · rw [h0]
    by_cases h : a = 1 <;> simp [P,h]
  · rw [Polynomial.coeff_add,Polynomial.coeff_divX,h0,eq,
        Polynomial.coeff_add (Polynomial.X * P) P,
        Polynomial.coeff_X_mul,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    by_cases h : a = 1 <;> simp [P,h,Polynomial.coeff_one]

theorem two184 (D : ℕ → ℕ → Polynomial (ZMod 2))
    (supp : ∀ a t : ℕ, a < t → D a t = 0)
    (recD :
    let J (p : Polynomial (ZMod 2)) := p + p.divX
    let S (a t : ℕ) := ∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 t, D b i * J (D (a-b) (t-i))
    ∀ a t : ℕ, 1 ≤ a → 1 ≤ t →
      D a t = (Polynomial.X + 1) * ((if a=1 ∧ t=1 then 1 else 0) +
        D a (t+1) + S a (t+1) + S (a-1) (t-1) +
        ∑ b ∈ Ico 1 a, D b 1 * J (D (a-b) t))
    ) (hj : ∀ a : ℕ, 1 ≤ a → (D a 1 + (D a 1).divX).coeff 0 = (D a 2).coeff 1)
    (m : ℕ) (hm : 1 ≤ m) :
    (D (m+1) 2).coeff 0 = (D (m+1) 3).coeff 0 +
      ∑ i ∈ Ico 1 m, (D (i+1) 2).coeff 0 * (D (m-i) 2).coeff 1 := by
  have kill (A B C : Polynomial (ZMod 2)) : A + (B+C) + B = A+C := by
    rw [add_comm B C, ← add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h := recD (m+1) 2 (by omega) (by omega)
  have hs : Ico (1 : ℕ) (2+1) = {1, 2} := by decide
  simp only [show ¬ (m+1=1 ∧ (2 : ℕ)=1) by omega, if_false, zero_add, hs,
    sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton,
    show (2+1 : ℕ)-1=2 by rfl, show (2+1 : ℕ)-2=1 by rfl,
    Ico_self, sum_empty, sum_const_zero, add_zero,
    sum_add_distrib, kill] at h
  rw [h, Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_X_zero,
    Polynomial.coeff_one_zero, zero_add, one_mul, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  congr 1
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < m+1), supp 1 2 (by omega),
    zero_mul, Polynomial.coeff_zero, zero_add, ← sum_Ico_add' _ 1 m 1]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Ico.mp hi
  rw [Nat.add_sub_add_right, Polynomial.mul_coeff_zero, hj (m-i) (by omega)]

theorem sums184 (L : ℕ) (U A : ℕ → ZMod 2) (lastBit otherBit : ℕ → ℕ)
    (link : ∀ i ∈ Ico L (2*L), lastBit i = (U i).val ∧ otherBit i = (U i + A i).val)
    (h₂ : 16 * (∑ i ∈ Ico L (2*L), (U i).val) ≤ 9 * L)
    (h₃ : 16 * (∑ i ∈ Ico L (2*L), (U i).val) ≤
      L + 32 * (∑ i ∈ Ico L (2*L), (U i).val * (A i).val)) :
    16 * (∑ i ∈ Ico L (2*L), lastBit i * otherBit i) ≤ 5 * L := by
  have bit : ∀ x y : ZMod 2, x.val * (x+y).val + x.val * y.val = x.val := by decide
  have partition :
      (∑ i ∈ Ico L (2*L), lastBit i * otherBit i) +
      (∑ i ∈ Ico L (2*L), (U i).val * (A i).val) =
      ∑ i ∈ Ico L (2*L), (U i).val := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [(link i hi).1, (link i hi).2]
    exact bit (U i) (A i)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a324918_R1.H2 := by
  intro h₁ h₂ h₃
  let pktB (N : ℕ) : ℕ := (N+1) * ((N+2)^3)^N + 2
  let pktSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
    Nat.brecOn (motive := fun _ => ℕ) n fun i =>
      match (motive := (x : ℕ) → Nat.below (motive := fun _ => ℕ) x → ℕ) i with
      | 0 => fun _ => 0
      | j+1 => fun w => w.1 + f j
  let pktGet (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 1
    | _+1, 0 => 0
    | i+1, j+1 => P (i+1) (j+1)
  let pktAux (N l p : ℕ) : ℕ := if l = 0 then p else p + p / (pktB N-1)
  let pktNext (N : ℕ) (P : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ
    | 0 => 0
    | k+1 => pktSum (fun b => pktSum (fun l =>
        pktGet P l (b+2) * pktAux N l (pktGet P (n-l) (k-b))) (n+1)) (k+1) * pktB N
  let pktRows (N x : ℕ) : ℕ → ℕ → ℕ :=
    Nat.brecOn (motive := fun _ => ℕ → ℕ → ℕ) x fun y =>
      match (motive := (z : ℕ) → Nat.below (motive := fun _ => ℕ → ℕ → ℕ) z → ℕ → ℕ → ℕ) y with
      | 0 => fun _ _ _ => 1
      | n+1 => fun w i k => if i = n+1 then pktNext N w.1 n k else w.1 i k
  let packedAt (N n k : ℕ) := pktRows N n n k % (pktB N-1)
  let geomAt (N n k : ℕ) :=
    let p := pktRows N n n k
    (p + p / (pktB N-1)) % (pktB N-1)
  let lastBit (m : ℕ) := packedAt (2*m+3) (2*m-1) 3 % 2
  let otherBit (m : ℕ) := (packedAt (2*m+3) (2*m-1) 1 +
    ∑ i ∈ Ico 1 m, packedAt (2*m+3) (2*i) 2 * geomAt (2*m+3) (2*(m-i)-1) 1) % 2
  have mirror : (∀ d : ℕ, 4 ≤ d →
      16 * (∑ i ∈ Ico (2^d) (2*2^d), lastBit i * otherBit i) ≤ 5 * 2^d) ↔
      OMA.R_oeis_a324918_R1.H2 := by rfl'
  apply mirror.mp
  obtain ⟨D,supp,recD,links⟩ := h₁
  let α (m : ℕ) := (D m 2).coeff 0
  let β (m : ℕ) := (D m 2).coeff 1
  let U (m : ℕ) := (if m=1 then 1 else 0) + α m + α (m+1) +
    ∑ i ∈ Ico 1 m, α (i+1) * β (m-i)
  have hj : ∀ a : ℕ, 1 ≤ a → (D a 1 + (D a 1).divX).coeff 0 = β a :=
    fun a ha => (one184 D recD a ha).2
  intro d hd
  refine sums184 (2^d) U (fun i => α (i+1)) lastBit otherBit ?_
    (h₂ D supp recD d hd) (h₃ D supp recD d hd)
  intro m hm
  have pos : 1 ≤ m := (Nat.one_le_two_pow).trans (mem_Ico.mp hm).1
  let N := 2*m+3
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      (packedAt N (2*j-1) 3 : ZMod 2) = (D j 1).coeff 0 + (D (j+1) 3).coeff 0 ∧
      (packedAt N (2*j-1) 1 : ZMod 2) = (D j 1).coeff 0 ∧
      (geomAt N (2*j-1) 1 : ZMod 2) = (D j 1 + (D j 1).divX).coeff 0 ∧
      (packedAt N (2*j) 2 : ZMod 2) = α (j+1) :=
    fun j hj' hjm => links N j hj' (by dsimp [N]; omega)
  have he : α (m+1) = (D (m+1) 3).coeff 0 +
      ∑ i ∈ Ico 1 m, α (i+1) * β (m-i) := two184 D supp recD hj m pos
  have base : (D m 1).coeff 0 = (if m=1 then 1 else 0) + α m :=
    (one184 D recD m pos).1
  have val (n : ℕ) : n % 2 = (n : ZMod 2).val := (ZMod.val_natCast _ _).symm
  have kill (p q r : ZMod 2) : p + (q + r) + r = p + q := by
    rw [add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  constructor
  · dsimp only [lastBit]
    rw [val]
    apply congrArg ZMod.val
    rw [(key m pos le_rfl).1, base]
    dsimp only [U]
    rw [he,kill]
  · dsimp only [otherBit]
    rw [val]
    apply congrArg ZMod.val
    rw [Nat.cast_add,Nat.cast_sum,(key m pos le_rfl).2.1,base]
    dsimp only [U]
    rw [add_right_comm _ _ (α (m+1)), add_assoc _ (α (m+1)) (α (m+1)), CharTwo.add_self_eq_zero, add_zero]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_Ico.mp hi
    rw [Nat.cast_mul, (key i hi'.1 (by omega)).2.2.2,
      (key (m-i) (by omega) (by omega)).2.2.1, hj (m-i) (by omega)]

end OMA.R_oeis_a324918_R1_H2_R1
