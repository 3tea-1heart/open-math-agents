import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate
open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ η>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ),
  (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,|g r|≤1)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→
  (∀ r∈U,r.Coprime 2∧g r≠0)→
  (U.card:ℝ)≤x^e→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^A

def H2 : Prop :=
  (∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
  ‖∑ i∈Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
    if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ))→
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  ∀ η>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→ 4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→ ∀ (U:Finset ℕ)(g:ℕ→ℝ),∀ i:ℕ, (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,|g r|≤1)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→ (∀ r∈U,r.Coprime 2∧g r≠0)→ (∀ r∈U,Nat.log 2 r=i)→x^e<(U.card:ℝ)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^A

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  let chenSwitchBits (x : ℝ) := Nat.log 2 (⌊2*x⌋₊+2)+1
  have chenSwitchBits_le : ∀ {x : ℝ}, 4 ≤ x → 1 ≤ log x →
      (chenSwitchBits x:ℝ) ≤ (1+2/log 2)*log x := by
    intro x hx hl
    have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
    have hf := Nat.floor_le (by linarith only [hx] : (0:ℝ) ≤ 2*x)
    have hp : (2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ x^2 := by
      have h : (2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ ((⌊2*x⌋₊+2:ℕ):ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (show ⌊2*x⌋₊+2 ≠ 0 by omega)
      push_cast at h
      nlinarith only [hf,h,hx]
    have hlo := log_le_log (by positivity) hp
    rw [log_pow,log_pow] at hlo
    push_cast at hlo
    have hh : (Nat.log 2 (⌊2*x⌋₊+2):ℝ) ≤ 2/log 2 * log x := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ h₂).mpr hlo
    unfold chenSwitchBits
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hh,hl]
  intro hSparse hDense hInterval hRows η hη N
  let A := 2*N+145
  let D : ℝ := 1+2/log 2
  obtain ⟨C,hC,hSparse⟩ := hSparse η hη (A+2)
  obtain ⟨K,hK,hDense⟩ := hDense hInterval hRows η hη (A+2)
  have hD : 0<D := by unfold D; positivity
  refine ⟨D^2*(C+K),by positivity,?_⟩
  filter_upwards [hSparse,hDense,eventually_ge_atTop (4:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hSparse hDense hx hLog
  dsimp only
  intro t v L ht ht' htv hL hLex hv hLow hWidth U g hU hg hRough hLarge B h hB hh
  have hx₁ : 1<x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hL' : L≤1 := by linarith only [ht,htv,hLex]
  have hLx : x^L≤x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le hL'
  let e : ℝ := (1-2*v)/2+1/8000000000
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
    (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0)
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ))
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let U₀ := U.filter (fun r=>r.Coprime 2 ∧ g r≠0)
  let I := range (chenSwitchBits x)
  let S (i : ℕ) := U₀.filter (fun r => Nat.log 2 r=i)
  have hSub (i : ℕ) (r : ℕ) (hr : r∈S i) : r∈U := (mem_filter.mp (mem_filter.mp hr).1).1
  have hMap (r : ℕ) (hr : r∈U₀) : Nat.log 2 r ∈ I := by
    have hr' := (hU r (mem_filter.mp hr).1).2.trans hLx
    have hc : r≤⌊2*x⌋₊+2 :=
      (Nat.le_floor (hr'.trans (by linarith only [hx] : x≤2*x))).trans (Nat.le_add_right _ _)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hc))
  let R (U' : Finset ℕ) (q m : ℕ) := ∑ n∈B,∑ r∈U',h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0)
  let E (U' : Finset ℕ) := ∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
    ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*(R U' q m)^2
  change E U≤_
  have hRow (q m : ℕ) : R U q m = ∑ i∈I,R (S i) q m := by
    let F (n r : ℕ) := h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0)
    change (∑ n∈B,∑ r∈U,F n r) = ∑ i∈I,∑ n∈B,∑ r∈S i,F n r
    rw [sum_comm (s := I) (t := B)]
    refine sum_congr rfl fun n _ => ?_
    trans (∑ r∈U₀,F n r)
    · unfold U₀
      rw [sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hActive : r.Coprime 2 ∧ g r ≠ 0
      · exact (if_pos hActive).symm
      · trans (0:ℝ)
        · by_cases hOdd : r.Coprime 2
          · have hg₀ : g r = 0 := by
              by_contra hg₀
              exact hActive ⟨hOdd,hg₀⟩
            simp only [F,hg₀,mul_zero,zero_mul]
          · simp only [F,if_neg hOdd,mul_zero]
        · exact (if_neg hActive).symm
    · exact (sum_fiberwise_of_maps_to hMap _).symm
  have hDyads : E U≤(chenSwitchBits x:ℝ)*∑ i∈I,E (S i) := by
    unfold E
    conv_rhs => rw [sum_comm,mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [← mul_sum,mul_left_comm (chenSwitchBits x:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    conv_rhs => rw [sum_comm,mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [← mul_sum,mul_left_comm (chenSwitchBits x:ℝ),hRow]
    apply mul_le_mul_of_nonneg_left _ (s.nonneg)
    simpa only [I,one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => R (S i) q m)
  have hPiece (i : ℕ) (_ : i∈I) : E (S i)≤(C+K)*(x*x^v)/(log x)^(A+2) := by
    have hs := hSub i
    have hU' (r : ℕ) (hr : r∈S i) := hU r (hs r hr)
    have hg' (r : ℕ) (hr : r∈S i) := hg r (hs r hr)
    have hLarge' (r : ℕ) (hr : r∈S i) := hLarge r (hs r hr)
    have hOdd (r : ℕ) (hr : r∈S i) := (mem_filter.mp (mem_filter.mp hr).1).2
    have weak (c : ℝ) (hc : c≤C+K) :
        c*x*x^v/(log x)^(A+2)≤(C+K)*(x*x^v)/(log x)^(A+2) := by
      rw [mul_assoc c x]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    by_cases hCard : ((S i).card:ℝ) ≤ x^e
    · exact (hSparse t v L ht ht' htv hL hLex hv hLow hWidth (S i) g
        hU' hg' hRough hLarge' hOdd hCard B h hB hh).trans (weak C (by linarith only [hK]))
    · exact (hDense t v L ht ht' htv hL hLex hv hLow hWidth (S i) g i
        hU' hg' hRough hLarge' hOdd (fun r hr => (mem_filter.mp hr).2)
        (lt_of_not_ge hCard) B h hB hh).trans (weak K (by linarith only [hC]))
  have hCount : (chenSwitchBits x:ℝ)≤D*log x := chenSwitchBits_le hx hLog
  calc
    _ ≤ (chenSwitchBits x:ℝ)*∑ i∈I,E (S i) := hDyads
    _ ≤ (chenSwitchBits x:ℝ)*((chenSwitchBits x:ℝ)*((C+K)*(x*x^v)/(log x)^(A+2))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [I,sum_const,card_range,nsmul_eq_mul] using sum_le_sum hPiece
    _ ≤ (D*log x)*((D*log x)*((C+K)*(x*x^v)/(log x)^(A+2))) := by gcongr
    _ = _ := by
      rw [pow_add]
      field_simp [(log_pos hx₁).ne'] <;> ring
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
end
