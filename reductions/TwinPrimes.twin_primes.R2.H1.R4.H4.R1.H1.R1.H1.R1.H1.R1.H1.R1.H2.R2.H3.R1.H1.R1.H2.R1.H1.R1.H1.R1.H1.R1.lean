import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
private theorem crtex190 {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  exact ⟨b,hbq,hbr⟩

private theorem card190 {S : Finset ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    (hS : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ Z) : (S.card:ℝ) ≤ Z := by
  have hsub : S ⊆ Icc 1 ⌊Z⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs : S.card ≤ ⌊Z⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)

private theorem weight190 {x : ℝ} (hx : 1 < x) (hlog : 1 ≤ Real.log x) :
    ((1+Real.log (2*x))*(Real.log x)^2)^12 ≤ (3 : ℝ)^12*(Real.log x)^36 := by
  have hTwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  have hBase : 1+Real.log (2*x) ≤ 3*Real.log x := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hx).ne']
    linarith only [hTwo,hlog]
  have hBase₀ : 0 ≤ 1+Real.log (2*x) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx]))
  calc
    _ ≤ ((3*Real.log x)*(Real.log x)^2)^12 :=
      pow_le_pow_left₀ (mul_nonneg hBase₀ (sq_nonneg _)) (mul_le_mul_of_nonneg_right hBase (sq_nonneg _)) _
    _ = _ := by ring

private theorem sqrt190 {x v s E w F A T : ℝ} {N : ℕ}
    (hx : 0<x) (hLog : 0<log x) (hE : 0≤E) (hw : 0≤w)
    (hW : w≤3^12*(log x)^36) (hF₀ : 0≤F) (hA₀ : 0≤A)
    (hF : F≤2*x^s) (hA : A≤2*x^(1-v)*w^2)
    (bound : T^2≤(F*A)*(E*w^2*x^(1+v-s)/(log x)^(2*N+144))) :
    |T| ≤ sqrt (4*3^48*E)*x/(log x)^N := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply bound.trans
  let K := 3^12*(log x)^36
  let M := x^(1-v)
  have hK : w≤K := hW
  have hA' : A≤2*M*K^2 := hA.trans (by gcongr)
  calc
    _ ≤ ((2*x^s)*(2*M*K^2))*(E*K^2*x^(1+v-s)/(log x)^(2*N+144)) := by
      gcongr
    _ = _ := by
      rw [div_pow, mul_pow (sqrt (4*3^48*E)) x 2, Real.sq_sqrt (by positivity)]
      have hP : x^s*M*x^(1+v-s)=x^2 := by
        unfold M
        rw [← rpow_add hx,← rpow_add hx,show s+(1-v)+(1+v-s)=2 by ring,rpow_two]
      rw [pow_add (log x) (2*N) 144,Nat.mul_comm 2 N,pow_mul (log x) N 2]
      unfold K
      calc
        _ = (4*3^48*E)*(x^s*M*x^(1+v-s)) * ((log x)^144/(((log x)^N)^2*(log x)^144)) := by ring
        _ = _ := by rw [hP]; field_simp [hLog.ne']

def H1 : Prop :=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
  (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A

def H2 : Prop :=
  ∀ ε>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ t v r s:ℝ,1/3≤t→t≤v→v≤1/2→0≤r→0 ≤ s→(r≤(2-t)/3-ε-v+2*(ε/100))→
  (s≤v-2*(ε/100))→v+r+s≤1-2*(ε/100)→
  (v≤1-(2-t)/3-2*(ε/100)∨s≤t+193*ε/100)→
  ∀ (V U T B:Finset ℕ)(f g a β:ℕ→ℝ)(w:ℝ),0≤w→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2)→
  (∀ i∈U,x^r/2≤(i:ℝ)∧(i:ℝ)≤x^r∧i.Coprime 2)→
  (∀ i∈U,|g i|≤1)→
  let M:=x^(1-v);
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→
  (∀ n∈B,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧|β n|≤w)→
  let γ(g:ℕ):ℝ:=log g/log x;
  let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+ε/100)⌋₊;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(d e n k:ℕ)(h:ℤ):ℂ:=(
  let D:ℝ:=d.lcm e;
  if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
  fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
  let J(i j:ℕ):ℤ:=
  if 4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2+3*γ (i.gcd j) then 0 else H (i.gcd j);
  let m:=((𝓕 (fun u:ℝ=>(b u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let Z:=∑ q∈V,∑ i∈U,∑ j∈U,g i*g j*∑ n∈B,∑ k∈B,β n*β k*z₀ (q*i) (q*j) n k;
  (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n)))^2≤
  ((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(C*w^2*x^(1+v-s)/(log x)^A+Z+(∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈B,∑ k∈B,if n≠k∧R (q*i) (q*j) n k then
  (β n:ℂ)*conj (β k:ℂ)*(g i:ℂ)*conj (g j:ℂ)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0).re)

def H3 : Prop :=
  ∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/20000000;
  ∀ t v r s:ℝ,1/3≤t→t≤v→v≤4/9-1/4000000→0 ≤ s→
  r≤(2-t)/3-κ-v+2*(κ/100)→s≤v-2*(κ/100)→
  ∀ (P U V:Finset ℕ),
  (∀ n∈P,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n)→
  (∀ j∈U,x^r/2≤(j:ℝ)∧(j:ℝ)≤x^r)→(∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s)→
  ∀ (w:ℝ)(β f:ℕ→ℝ),0≤w→(∀ n∈P,|β n|≤w)→(∀ j∈U,|f j|≤1)→
  let M:=x^(1-v);
  let γ(g:ℕ):ℝ:=log g/log x;
  let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+κ/100)⌋₊;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(d e n k:ℕ)(h:ℤ):ℂ:=(
  let D:ℝ:=d.lcm e;
  if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
  fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
  let J(i j:ℕ):ℤ:=
  if 4*((2-t)/3)-2-3*κ+6*(κ/100)≤v/2+3*γ (i.gcd j) then 0 else H (i.gcd j);
  (∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
  (β n:ℂ)*conj (β k:ℂ)*(f i:ℂ)*conj (f j:ℂ)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0).re≤C*w^2*x^(1+v-s)/(log x)^A

def H4 : Prop :=
  ∀ᶠ x:ℝ in atTop,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  ∀ (o:Fin 6)(b:List (Finset ℕ))(lab:List Bool),
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  ∀ (m:ℕ),0 < m→(m:ℝ)≤2*x→m.Coprime P→|β false m|≤((1+log (2*x))*(log x)^2)^12

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1]
  intro hZero hDisp hBad hShort hprime N
  have hZero := hZero hprime
  let ε : ℝ := 1/20000000
  have hε : 0<ε := by unfold ε; norm_num
  let A := 2*N+144
  choose C hC hZero using fun k : ℕ => hZero k A ((1:ℝ)/3) ((1:ℝ)/1000000000) (by norm_num) (by norm_num)
  let K := ∑ k∈range 13,C k
  have hK₁ {k : ℕ} (hk : k∈range 13) : C k≤K := single_le_sum (fun i _ => (hC i).le) hk
  have hK : 0<K := (hC 0).trans_le (hK₁ (by decide))
  obtain ⟨D₀,hD₀,hDisp⟩ := hDisp ε hε A
  obtain ⟨Cbad,hG,hBad⟩ := hBad A
  let b₀ : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let m₀ := ((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re
  let E := D₀+K*|m₀|+Cbad
  have hE : 0<E := add_pos (add_pos_of_pos_of_nonneg hD₀ (mul_nonneg hK.le (abs_nonneg _))) hG
  refine ⟨sqrt (4*3^48*E),by positivity,?_⟩
  filter_upwards [(eventually_all_finset (range 13)).2 (fun k _ => hZero k),
    hDisp,hBad,hShort,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1] with x hAll hDisp hBad hShort hx hLog
  try dsimp only
  intro t v r s ht htv hv hr hs hInner hSep hWidth hBand R hRs V U T f g a hV hU hf hg hT
  intro hA o boxes lab hb hLen
  have hx₁ : 1<x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hLog₀ := log_pos hx₁
  have hV₀ := ht.trans htv
  have hTotal : v+r+s≤1-2*(ε/100) := by linarith only [hInner,hSep,hWidth,hε]
  let M := x^(1-v)
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  let W₀:ℝ:=((1+log (2*x))*(log x)^2)^12
  let B := J.filter Squarefree
  let F := ((W.zip lab).filter (fun p=>p.2==false)).map Prod.fst
  have hF : F.length∈range 13 := by
    rw [mem_range]
    have hU : F.length≤lab.length := by
      unfold F
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_right _ _)
    have ho := o.isLt
    omega
  have hSl (n : ℕ) (hn : n∈B) : x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧|β false n|≤W₀ := by
    obtain ⟨hJ,hsq⟩ := mem_filter.mp hn
    obtain ⟨hI,hlo,hhi,hcop⟩ := mem_filter.mp hJ
    have hLe : x^v≤x := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le (show v≤1 by linarith)
    refine ⟨hlo.le,hhi,hsq,?_⟩
    exact hShort o boxes lab n (mem_Icc.mp hI).1
      (hhi.trans (mul_le_mul_of_nonneg_left hLe (by norm_num))) hcop
  have hW : 0≤W₀ := by unfold W₀; positivity
  have hs₀ : 1≤x^s := one_le_rpow hx₁.le hs
  let Q := ⌊x^r⌋₊
  have hR : 1≤R := by
    have h : (1:ℝ)≤(R:ℝ) := by rwa [hRs]
    exact_mod_cast h
  have hQ : 1≤Q := Nat.le_floor (by simpa only [Nat.cast_one] using one_le_rpow hx₁.le hr)
  have hrOne : r≤1 := by linarith only [hTotal,hs,hV₀,hε]
  have hrx : x^r≤x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le hrOne
  have hQx : (Q:ℝ)≤2*x :=
    (Nat.floor_le (by positivity : 0≤x^r)).trans (hrx.trans (by linarith only [hx₀]))
  have hV' : V⊆Icc R (2*R) := by
    intro q hq
    have h := hV q hq
    rw [← hRs] at h
    exact mem_Icc.mpr ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1⟩
  have hU' : U⊆Icc 1 Q := fun i hi => mem_Icc.mpr
    ⟨Nat.cast_pos.mp ((by positivity : 0<x^r/2).trans_le (hU i hi).1),Nat.le_floor (hU i hi).2.1⟩
  have hB' : B = (Icc 1 ⌊2*x^v⌋₊).filter
      (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P) := by
    ext n
    simp only [B,J,mem_filter]
    tauto
  have hz := hAll F.length hF v s R Q ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab false U V M g
    hV₀ (by linarith only [hv]) (by linarith only [hSep,hε]) hR hQ hRs.le hQx hU' hV' hg hb rfl
  let z₀ (d e n k : ℕ) : ℝ := if n.Coprime d∧k.Coprime e then
    (M*m₀/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ)) else 0
  let Z := ∑ q∈V,∑ i∈U,∑ j∈U,g i*g j*∑ n∈B,∑ k∈B,β false n*β false k*z₀ (q*i) (q*j) n k
  have hz' : Z≤C F.length*W₀^2*(|M*m₀|/(R:ℝ))*(x^v)^2/(log x)^A := by
    simpa only [Z,z₀,m₀,b₀,F,β,W₀,hB'] using hz
  have hM : 0<M := by unfold M; positivity
  have hZ : Z≤K*|m₀| *W₀^2*x^(1+v-s)/(log x)^A := hz'.trans (by
    rw [abs_mul,abs_of_pos hM,hRs,show 1+v-s=(1-v)+v+v-s by ring]
    rw [rpow_sub hx₀ ((1-v)+v+v) s, rpow_add hx₀ ((1-v)+v) v, rpow_add hx₀ (1-v) v]
    unfold M
    have hc := hK₁ hF
    calc
      _ ≤ K*W₀^2*(x^(1-v)*|m₀|/x^s)*(x^v*x^v)/log x^A := by
        gcongr
        rw [pow_two]
      _ = _ := by ring)
  let T₀ := ∑ m∈T,∑ n∈B,a m*β false n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n))
  let c (d e n k : ℕ) : ℤ :=
    if h : n.Coprime d ∧ k.Coprime e ∧ Nat.ModEq (d.gcd e) n k then
      Classical.choose (crtex190 h.1 h.2.1 h.2.2 (-2)) else 0
  have hCrt (d e n k : ℕ) (h : n.Coprime d ∧ k.Coprime e ∧ Nat.ModEq (d.gcd e) n k) :
      Int.ModEq d (c d e n k*n) (-2) ∧ Int.ModEq e (c d e n k*k) (-2) := by
    simpa only [c,dif_pos h] using Classical.choose_spec (crtex190 h.1 h.2.1 h.2.2 (-2))
  let γ(g:ℕ):ℝ:=log g/log x
  let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+ε/100)⌋₊
  let OK(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let F(d e n k:ℕ)(h:ℤ):ℂ:=(
  let D:ℝ:=d.lcm e
    if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
    fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle))
  let J(i j:ℕ):ℤ:=
    if 4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2+3*γ (i.gcd j) then 0 else H (i.gcd j)
  let S₀ : ℝ := (∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈B,∑ k∈B,if n≠k∧OK (q*i) (q*j) n k then
   (β false n:ℂ)*conj (β false k:ℂ)*(g i:ℂ)*conj (g j:ℂ)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0).re
  have hd := hDisp t v r s ht htv hv hr hs hInner hSep hTotal (Or.inl hWidth)
    V U T B f g a (β false) W₀ hW hV hU hg hT hSl c hCrt
  change T₀^2≤((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(D₀*W₀^2*x^(1+v-s)/(log x)^A+Z+S₀) at hd
  have hm (m : ℕ) (hm : m∈T) : 0 < m ∧ (m:ℝ)≤2*M :=
    ⟨Nat.cast_pos.mp (hM.trans_le (hT m hm).1),(hT m hm).2⟩
  have hq (q : ℕ) (hq : q∈V) : 0<q ∧ (q:ℝ)≤2*x^s :=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ s).trans_le (hV q hq).1),(hV q hq).2.1⟩
  have hCa := card190 (by positivity : 0≤2*M) hm
  have hCv := card190 (by positivity : 0≤2*x^s) hq
  have hA₀ : (∑ m∈T,(a m)^2)≤(T.card:ℝ)*W₀^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun m hm => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA m hm) 2
  have hF₀ : (∑ q∈V,(f q)^2)≤(V.card:ℝ) := by
    rw [← mul_one (V.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => by
      rw [← sq_abs,← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf q hq) 2
  have hWeight := weight190 hx₁ hLog.le
  have hBad₀ : S₀≤Cbad*W₀^2*x^(1+v-s)/(log x)^A := by
    rcases hBand with hMargin | hSharp
    · have hSecond : 4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2 := by
        rcases hMargin with h | h
        · exact h
        · linarith only [h,htv,hε]
      have hJ (i j : ℕ) : J i j = 0 := by
        have hγ : 0≤γ (i.gcd j) := by
          unfold γ
          cases i.gcd j with
          | zero => simp
          | succ n => exact div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_pos n)) (log_pos hx₁).le
        exact if_pos (by linarith only [hSecond,hγ])
      have hz : S₀ = 0 := by
        simp [S₀,hJ,F]
      rw [hz]
      positivity
    · exact hBad t v r s ht htv hSharp hs hInner hSep B U V
        (fun n hn=>⟨(hSl n hn).1,(hSl n hn).2.1,(hSl n hn).2.2.1⟩)
        (fun i hi=>⟨(hU i hi).1,(hU i hi).2.1⟩) (fun q hq=>⟨(hV q hq).1,(hV q hq).2.1⟩)
        W₀ (β false) g hW (fun n hn=>(hSl n hn).2.2.2) hg c hCrt
  have hRen : D₀*W₀^2*x^(1+v-s)/(log x)^A+Z+S₀≤E*W₀^2*x^(1+v-s)/(log x)^A := by
    exact (add_le_add (add_le_add le_rfl hZ) hBad₀).trans_eq (by unfold E; ring)
  change |T₀| ≤ sqrt (4*3^48*E)*x/(log x)^N
  exact sqrt190 hx₀ hLog₀ hE.le hW hWeight (by positivity) (by positivity)
    (hF₀.trans hCv) (hA₀.trans (by gcongr))
    (hd.trans (mul_le_mul_of_nonneg_left hRen (by positivity)))
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
