import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1
import Mathlib
open _root_.Nat renaming log → nl
open List renaming replicate → rp
open List (cons)
open Finset renaming range → rg
open ArithmeticFunction renaming log → al
open ArithmeticFunction (vonMangoldt)
open Set renaming Icc → Jx
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace FirstOrder183
private def hardHBOrderedFactors : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | j+1, n => n.divisorsAntidiagonal.biUnion
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1))
theorem mem_hardHBOrderedFactors_iff {j n : ℕ} {a : List ℕ} :
    a ∈ hardHBOrderedFactors j n ↔ n ≠ 0 ∧ a.length = j ∧ a.prod = n := by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn : n = 1
          · simp [hardHBOrderedFactors,hn]
          · have h₁ : (1 : ℕ) ≠ n := Ne.symm hn
            simp [hardHBOrderedFactors,hn,h₁]
      | cons a A =>
          by_cases hn : n = 1 <;> simp [hardHBOrderedFactors,hn]
  | succ j ih =>
      cases a with
      | nil => simp [hardHBOrderedFactors,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [hardHBOrderedFactors] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA : a*A.prod = n := hprod
            have hA : A.prod ≠ 0 := by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen' : A.length = j := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail : A ∈ hardHBOrderedFactors j A.prod := ih.mpr ⟨hA,hlen',rfl⟩
            rw [hardHBOrderedFactors]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩

private theorem no_pair {x a:ℝ} {k m n:ℕ} (hx:32≤x) (ha:1/3≤a) (hb:a≤2/5)
    (hk:x<(k:ℝ)) (hp:m*n=k) (hm:m≤⌊(2*x)^(1/6:ℝ)⌋₊) :
    ¬((range ([m,n]:List ℕ).length).powerset.filter (fun I=>
        ⌈(k:ℝ)^a⌉₊≤I.prod (fun i=>([m,n]:List ℕ)[i]!) ∧
        I.prod (fun i=>([m,n]:List ℕ)[i]!)≤⌊(k:ℝ)^(1-a)⌋₊)).Nonempty := by
  have hk1:1<(k:ℝ):=by linarith
  have hk0:0<(k:ℝ):=by linarith
  have hx0:0≤2*x:=by linarith
  have hpR:(m:ℝ)*(n:ℝ)=(k:ℝ):=by exact_mod_cast hp
  have h2:2*x<(k:ℝ)^2 := by
    calc 2*x < 2*(k:ℝ) := by linarith
         _ < (k:ℝ)^2 := by nlinarith [mul_pos hk0 (show 0<(k:ℝ)-2 by linarith)]
  have hsmall:(m:ℝ)<(k:ℝ)^a := by
    have p:(m:ℝ)≤(2*x)^(1/6:ℝ) :=
      (show (m:ℝ)≤(⌊(2*x)^(1/6:ℝ)⌋₊:ℕ) by exact_mod_cast hm).trans
        (Nat.floor_le (Real.rpow_nonneg hx0 _))
    have q:=Real.rpow_lt_rpow hx0 h2 (by norm_num:0<(1/6:ℝ))
    have hpow:((k:ℝ)^2)^(1/6:ℝ)=(k:ℝ)^(1/3:ℝ) := by
      rw [←Real.rpow_natCast (k:ℝ) 2,←Real.rpow_mul hk0.le]
      norm_num
    rw [hpow] at q
    exact (p.trans_lt q).trans_le (Real.rpow_le_rpow_of_exponent_le hk1.le ha)
  have hn:(k:ℝ)^(1-a)<(n:ℝ) := by
    by_contra! hn
    have z:(m:ℝ)*(n:ℝ)<(k:ℝ)^a*(k:ℝ)^(1-a) :=
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m)).trans_lt
        (mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hk0 _))
    rw [←Real.rpow_add hk0,show a+(1-a)=1 by ring,Real.rpow_one,hpR] at z
    exact (lt_irrefl _ z)
  have hl1:1<(k:ℝ)^a := Real.one_lt_rpow hk1 (by linarith)
  have hfull:(k:ℝ)^(1-a)<(k:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hk1 (show 1-a<(1:ℝ) by linarith)
  rintro ⟨I,hI⟩
  obtain ⟨hs,hl,hu⟩:=mem_filter.mp hI
  have hL:(k:ℝ)^a≤((I.prod (fun i=>([m,n]:List ℕ)[i]!):ℕ):ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hl)
  have hU:((I.prod (fun i=>([m,n]:List ℕ)[i]!):ℕ):ℝ)≤(k:ℝ)^(1-a) :=
    (show ((I.prod (fun i=>([m,n]:List ℕ)[i]!):ℕ):ℝ)≤(⌊(k:ℝ)^(1-a)⌋₊:ℕ) by exact_mod_cast hu).trans
      (Nat.floor_le (Real.rpow_nonneg hk0.le _))
  have hset : I∈({∅,{0},{1},{0,1}}:Finset (Finset ℕ)) := by
    have e:(range 2).powerset=({∅,{0},{1},{0,1}}:Finset (Finset ℕ)):=by decide
    rw [←e];exact hs
  simp only [mem_insert,mem_singleton] at hset
  rcases hset with rfl|rfl|rfl|rfl
  · have : (k:ℝ)^a≤1 := by simpa using hL
    linarith
  · have : (k:ℝ)^a≤(m:ℝ) := by simpa using hL
    linarith
  · have : (n:ℝ)≤(k:ℝ)^(1-a) := by simpa using hU
    linarith
  · have : (m:ℝ)*(n:ℝ)≤(k:ℝ)^(1-a) := by simpa using hU
    linarith

end FirstOrder183
open FirstOrder183

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.H1 := by
  classical
  intro x a hx ha hb k hk
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (cons p.1)))
  have t_eq (j t:ℕ):T j t=hardHBOrderedFactors j t := by
    induction j generalizing t with
    | zero => rfl
    | succ j ih =>
      change t.divisorsAntidiagonal.biUnion (fun p=>(T j p.2).image (List.cons p.1))=_
      rw [hardHBOrderedFactors];simp only [ih]
  dsimp only
  intro L hL hbal
  change L∈T 2 k at hL
  rw [t_eq] at hL
  obtain ⟨_,hlen,hprod⟩:=mem_hardHBOrderedFactors_iff.mp hL
  rcases L with _|⟨m,L⟩
  · simp at hlen
  rcases L with _|⟨n,L⟩
  · simp at hlen
  rcases L with _|⟨p,L⟩
  · have hp:m*n=k:=by simpa using hprod
    have hm:¬m≤⌊(2*x)^(1/6:ℝ)⌋₊ := fun hm=>no_pair hx ha hb hk hp hm hbal
    change (if m≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) m else 0)*
      (ArithmeticFunction.log n*1)=0
    rw [if_neg hm, zero_mul]
  · simp only [List.length_cons] at hlen
    omega
end
