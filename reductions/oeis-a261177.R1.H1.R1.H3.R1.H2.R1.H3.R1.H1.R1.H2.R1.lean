import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-! Four-corner Delacorte boards. The two difficult families (24 and 36 in the fourth corner) need only be bounded after all 1770 free-label exchange tests pass. The zero-exchange ties additionally order the physical seats, removing at least 8! times 2! times 2! = 161280 interchangeable labelings on each four-pin fiber. Each test is an explicit necessary inequality depending on the two seats, their divisor memberships and the original board centroids, not on the score of a second board. The quadratic curvature term is essential. The other three entire families form one separate unconditioned bound. Fourth-corner formulation: @sbkoth; centered divisor expansion: @thehalvo; the numerical maximum was previously reported by Pavlovsky. -/
open Finset
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-- The exchange-stationary tile-24 case. -/
def H1 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 23=56 →
  let x (s : Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s : Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let L (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let A (d : ℕ) (i : Fin 64) : ℤ := if i∈L d then 1 else 0
  let w (i : Fin 64) : ℤ := ∑ d∈Icc 1 32, if i∈L d then (d.totient:ℤ)*((L d).card:ℤ) else 0
  let X (d : ℕ) : ℤ := ∑ k : Fin 64, A d k*x (q k)
  let Y (d : ℕ) : ℤ := ∑ k : Fin 64, A d k*y (q k)
  let r (s : Fin 64) : ℤ := x s ^ 2+y s ^ 2
  (∀ i j : Fin 64, i∉({59,29,47,23}:Finset (Fin 64)) → j∉({59,29,47,23}:Finset (Fin 64)) → i≠j →
    let dx := x (q j)-x (q i)
    let dy := y (q j)-y (q i)
    let gross := (w i-w j)*(r (q j)-r (q i))
    let cost := ∑ d∈Icc 1 32, (d.totient:ℤ)*
      (2*(A d i-A d j)*(X d*dx+Y d*dy)+(A d i-A d j)^2*(dx^2+dy^2))
    gross ≤ cost ∧ (gross=cost → ((j.val:ℤ)-i.val)*(((q i).val:ℤ)-(q j).val) ≤ 0)) →
   (∑ i : Fin 64, w i*r (q i)) - (∑ d∈Icc 1 32, (d.totient:ℤ)*(X d^2+Y d^2)) ≤ 550468

/-- The exchange-stationary tile-36 case. -/
def H2 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 →
  let x (s : Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s : Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let L (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let A (d : ℕ) (i : Fin 64) : ℤ := if i∈L d then 1 else 0
  let w (i : Fin 64) : ℤ := ∑ d∈Icc 1 32, if i∈L d then (d.totient:ℤ)*((L d).card:ℤ) else 0
  let X (d : ℕ) : ℤ := ∑ k : Fin 64, A d k*x (q k)
  let Y (d : ℕ) : ℤ := ∑ k : Fin 64, A d k*y (q k)
  let r (s : Fin 64) : ℤ := x s ^ 2+y s ^ 2
  (∀ i j : Fin 64, i∉({59,29,47,35}:Finset (Fin 64)) → j∉({59,29,47,35}:Finset (Fin 64)) → i≠j →
    let dx := x (q j)-x (q i)
    let dy := y (q j)-y (q i)
    let gross := (w i-w j)*(r (q j)-r (q i))
    let cost := ∑ d∈Icc 1 32, (d.totient:ℤ)*
      (2*(A d i-A d j)*(X d*dx+Y d*dy)+(A d i-A d j)^2*(dx^2+dy^2))
    gross ≤ cost ∧ (gross=cost → ((j.val:ℤ)-i.val)*(((q i).val:ℤ)-(q j).val) ≤ 0)) →
   (∑ i : Fin 64, w i*r (q i)) - (∑ d∈Icc 1 32, (d.totient:ℤ)*(X d^2+Y d^2)) ≤ 550468

/-- All boards in the other three fourth-corner families. -/
def H3 : Prop := ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 →
  (q 39 = 56 ∨ q 53 = 56 ∨ q 55 = 56) →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468

open Finset
namespace OriginalGridSwapStationary
variable {I S D : Type*} [Fintype I] [DecidableEq I]

/-- Changing only the two entries of a permutation changes a separable sum by its two actual differences. -/
theorem sumSwap (q : I → S) (f : I → S → ℤ) (i j : I) (h : i ≠ j) :
 (∑ k, f k (q (Equiv.swap i j k))) - (∑ k, f k (q k)) =
 (f i (q j) - f i (q i)) + (f j (q i) - f j (q j)) := by
 classical
 rw [← sum_sub_distrib]
 let A := f i (q j)-f i (q i)
 let B := f j (q i)-f j (q j)
 calc
  _ = ∑ k : I, ((if k=i then A else 0)+(if k=j then B else 0)) := by
    apply sum_congr rfl
    intro k _
    by_cases ki : k=i
    · subst k; simp [h,A]
    by_cases kj : k=j
    · subst k; simp [h.symm,B]
    simp [ki,kj,Equiv.swap_apply_of_ne_of_ne ki kj]
  _ = _ := by simp [sum_add_distrib,A,B]

/-- Exact change of one physical divisor's weighted coordinate sums after exchanging two labels. -/
theorem centroid (q : I → S) (x : S → ℤ) (a : I → ℤ) (i j : I) (h : i ≠ j) :
  (∑ k, a k*x (q (Equiv.swap i j k))) =
   (∑ k, a k*x (q k))+(a i-a j)*(x (q j)-x (q i)) := by
  have v := sumSwap q (fun k s => a k*x s) i j h
  linarith only [v,show a i*x (q j)-a i*x (q i)+(a j*x (q i)-a j*x (q j)) =
      (a i-a j)*(x (q j)-x (q i)) by ring]

/-- Exact two-dimensional curvature, including the square term when a divisor contains just one exchanged label. -/
theorem squaredCentroid (ds : Finset D) (price : D → ℤ) (A : D → I → ℤ) (q : I → S)
 (x y : S → ℤ) (i j : I) (h : i ≠ j) :
 let X := fun d => ∑ k, A d k*x (q k)
 let Y := fun d => ∑ k, A d k*y (q k)
 let X' := fun d => ∑ k, A d k*x (q (Equiv.swap i j k))
 let Y' := fun d => ∑ k, A d k*y (q (Equiv.swap i j k))
 let dx := x (q j)-x (q i)
 let dy := y (q j)-y (q i)
 let e := fun d => A d i-A d j
 (∑ d ∈ ds, price d*(X' d ^ 2+Y' d ^ 2))-(∑ d ∈ ds, price d*(X d ^ 2+Y d ^ 2)) =
   ∑ d ∈ ds, price d*(2*e d*(X d*dx+Y d*dy)+(e d)^2*(dx^2+dy^2)) := by
  dsimp only
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [centroid q x (A d) i j h,centroid q y (A d) i j h]
  ring

/-- All 1770 unpinned-pair tests for a 64-cell board follow by maximizing its actual energy in
the finite four-pin fiber. These local tests do not compare two whole-board objectives. -/
theorem priceAtMaximum (rank : I → ℤ) (ds : Finset D) (price : D → ℤ) (A : D → I → ℤ)
 (mass : I → ℤ) (x y : I → ℤ) (pin : Finset I) (q : Equiv.Perm I) :
 let R := fun s => x s ^ 2+y s ^ 2
 let C := fun (f : I → ℤ) (p : Equiv.Perm I) d => ∑ k, A d k*f (p k)
 let E := fun (p : Equiv.Perm I) => (∑ k, mass k*R (p k))-(∑ d ∈ ds,price d*((C x p d)^2+(C y p d)^2))
 ∃ p : Equiv.Perm I, E q ≤ E p ∧ (∀ k ∈ pin, p k=q k) ∧
  ∀ i j : I, i∉pin → j∉pin → i≠j →
  let dx := x (p j)-x (p i)
  let dy := y (p j)-y (p i)
  let gross := (mass i-mass j)*(R (p j)-R (p i))
  let cost := ∑ d ∈ ds, price d*(2*(A d i-A d j)*(C x p d*dx+C y p d*dy)+
      (A d i-A d j)^2*(dx^2+dy^2))
  gross ≤ cost ∧ (gross = cost → (rank j-rank i)*(rank (p i)-rank (p j)) ≤ 0) := by
 classical
 intro R C E
 let fiber : Finset (Equiv.Perm I) := univ.filter fun p => ∀ k ∈ pin,p k=q k
 have hq : q∈fiber := by simp [fiber]
 let K (p : Equiv.Perm I) : ℤ := ∑ k : I,rank k*rank (p k)
 obtain ⟨p,hp,best⟩ := fiber.exists_max_image (fun z => toLex (E z,K z)) ⟨q,hq⟩
 have fixed := (mem_filter.mp hp).2
 refine ⟨p,(Prod.Lex.toLex_le_toLex'.mp (best q hq)).1,fixed,?_⟩
 intro i j fi fj ne dx dy gross cost
 let v : Equiv.Perm I := (Equiv.swap i j).trans p
 have ok : v∈fiber := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro k hk
  have ai : k≠i := fun u => fi (u ▸ hk)
  have aj : k≠j := fun u => fj (u ▸ hk)
  simpa [v,Equiv.swap_apply_of_ne_of_ne ai aj] using fixed k hk
 have maxpair := Prod.Lex.toLex_le_toLex'.mp (best v ok)
 have L := sumSwap p (fun k s => mass k*R s) i j ne
 have N := squaredCentroid ds price A p x y i j ne
 have T : (mass i*R (p j)-mass i*R (p i))+(mass j*R (p i)-mass j*R (p j)) =
     (mass i-mass j)*(R (p j)-R (p i)) := by ring
 dsimp only at L N
 rw [T] at L
 have delta : E v-E p=gross-cost := by
   change (∑ k, mass k*R (p (Equiv.swap i j k)))-(∑ d ∈ ds,price d*
     ((∑ k,A d k*x (p (Equiv.swap i j k)))^2+(∑ k,A d k*y (p (Equiv.swap i j k)))^2))-
     ((∑ k,mass k*R (p k))-(∑ d ∈ ds,price d*((C x p d)^2+(C y p d)^2)))=gross-cost
   dsimp only [gross,cost,C,dx,dy]
   omega
 have keep : E v ≤ E p := maxpair.1
 refine ⟨by omega,?_⟩
 intro equal
 have esame : E v=E p := by omega
 have kbound : K v ≤ K p := maxpair.2 esame
 have difference := sumSwap p (fun k s => rank k*rank s) i j ne
 change (∑ k,rank k*rank (p (Equiv.swap i j k))) ≤ (∑ k,rank k*rank (p k)) at kbound
 have transfer : (rank i*rank (p j)-rank i*rank (p i))+(rank j*rank (p i)-rank j*rank (p j))=
        (rank j-rank i)*(rank (p i)-rank (p j)) := by ring
 omega
end OriginalGridSwapStationary

theorem fourPinned (t : Fin 64)
  (h : ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q t=56 →
  let x (s : Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s : Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let L (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let A (d : ℕ) (i : Fin 64) : ℤ := if i∈L d then 1 else 0
  let w (i : Fin 64) : ℤ := ∑ d∈Icc 1 32, if i∈L d then (d.totient:ℤ)*((L d).card:ℤ) else 0
  let X (d : ℕ) : ℤ := ∑ k : Fin 64, A d k*x (q k)
  let Y (d : ℕ) : ℤ := ∑ k : Fin 64, A d k*y (q k)
  let r (s : Fin 64) : ℤ := x s ^ 2+y s ^ 2
  (∀ i j : Fin 64, i∉({59,29,47,t}:Finset (Fin 64)) → j∉({59,29,47,t}:Finset (Fin 64)) → i≠j →
    let dx := x (q j)-x (q i)
    let dy := y (q j)-y (q i)
    let gross := (w i-w j)*(r (q j)-r (q i))
    let cost := ∑ d∈Icc 1 32, (d.totient:ℤ)*
      (2*(A d i-A d j)*(X d*dx+Y d*dy)+(A d i-A d j)^2*(dx^2+dy^2))
    gross ≤ cost ∧ (gross=cost → ((j.val:ℤ)-i.val)*(((q i).val:ℤ)-(q j).val) ≤ 0)) →
   (∑ i : Fin 64, w i*r (q i)) - (∑ d∈Icc 1 32, (d.totient:ℤ)*(X d^2+Y d^2)) ≤ 550468) :
  ∀ q : Equiv.Perm (Fin 64), q 59 = 0 → q 29 = 63 → q 47 = 7 →
  q t = 56 →
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)) ≤ 550468 := by
  intro q h60 h30 h48 ht
  classical
  let x (s : Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s : Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let L (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let A (d : ℕ) (i : Fin 64) : ℤ := if i∈L d then 1 else 0
  let w (i : Fin 64) : ℤ := ∑ d∈Icc 1 32, if i∈L d then (d.totient:ℤ)*((L d).card:ℤ) else 0
  let r (s : Fin 64) : ℤ := x s ^ 2 + y s ^ 2
  let pins : Finset (Fin 64) := {59,29,47,t}
  obtain ⟨p,hp,fixed,fare⟩ := OriginalGridSwapStationary.priceAtMaximum (fun k : Fin 64 => (k.val:ℤ)) (Icc 1 32)
    (fun d : ℕ => (d.totient:ℤ)) A w x y pins q
  have f₁ := (fixed 59 (by simp [pins])).trans h60
  have f₂ := (fixed 29 (by simp [pins])).trans h30
  have f₃ := (fixed 47 (by simp [pins])).trans h48
  have f₄ := (fixed t (by simp [pins])).trans ht
  have bound := h p f₁ f₂ f₃ f₄ fare
  have endq := hp.trans bound
  have indicator (d : ℕ) (f : Fin 64 → ℤ) :
    (∑ i : Fin 64,A d i*f i) = ∑ i∈L d, f i := by
    calc
      _ = ∑ i : Fin 64, if i∈L d then f i else 0 := by
         apply sum_congr rfl
         intro i _
         by_cases b : i∈L d <;> simp [A,b]
      _ = ∑ i∈L d, f i := by rw [←sum_filter]; simp
  change (∑ i : Fin 64, w i*r (q i))-
    (∑ d∈Icc 1 32,(d.totient:ℤ)*((∑ k : Fin 64,A d k*x (q k))^2+(∑ k : Fin 64,A d k*y (q k))^2)) ≤550468 at endq
  simpa only [indicator] using endq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h24 h36 hRest q f60 f30 f48 cases
  rcases cases with a|b|others
  · exact fourPinned 23 h24 q f60 f30 f48 a
  · exact fourPinned 35 h36 q f60 f30 f48 b
  · exact hRest q f60 f30 f48 others
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
