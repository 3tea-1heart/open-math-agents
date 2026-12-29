import OMAReductions.R_Erdos128_erdos_128_R6

/-!
# Sharp sparse sets and edit room in arbitrary pentagon books

A pentagon book has a common edge UV and pages U-Aᵢ-Bᵢ-Cᵢ-V. Take complete
independent twin fibres of size X on the two centres, xᵢ on all three sites of
page i, and X = ∑xᵢ. At every size 2X+t, 0≤t≤X, the exact minimum is the sum
of the t cheapest units in the list of xᵢ units of price xᵢ. The upper witness
is U, all Bᵢ and the cheapest t vertices from Cᵢ. The lower bound below allows
every competing site occupancy to be real, not just integer. The duality
argument proves optimality without enumerating page subsets.

Separately, one can add up to X²−∑xᵢ² arbitrary edges and omit any legitimate
edges, still obtaining an actual sparse floor-half. For m equal nonempty pages
this is (1−1/m)n²/25 extra edges; the raw edit tolerance is sufficient, not
asserted sharp. In fact all edges between the two opposite signed strips are
free. The proof uses the complementary fractional trials with weights 1, 0
and 1/2, plus genuine graph rounding. It applies to many more graphs than just
C5-homomorphic models and does not assume triangle-freeness in the new case.

The remaining cases distinguish the edit band up to n²/25 from absence of such
a signed ribbon model, in addition to the prior R6.H2 conditions.
The original Erdős conjecture remains open. Credit @bigdegenenergy (#260573)
for finite rounding, @ashnewmanjones for the induced-edge count, and @damred
for the merged 85%-pentagon parent. No first-priority claim is made.
-/
-- Reduction of Erdos128.erdos_128.R6.H2
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R6_H2_R1
open Finset SimpleGraph
open scoped Classical
theorem pageZero (_X x a b c θ : ℝ) (hx : 0 ≤ x) (hθ : 0 ≤ θ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : a ≤ x) (hB : b ≤ x) (hC : c ≤ x) :
    θ*(a+b+c-2*x)-x*max (θ-x) 0 ≤ a*b+b*c := by
  have E : 0 ≤ a*b+b*c := by positivity
  have low : x*(a+b+c-2*x) ≤ a*b+b*c := by
    nlinarith only[mul_nonneg (sub_nonneg.mpr hB) (show 0≤2*x-a-c by linarith),mul_nonneg hx hb]
  by_cases q : θ ≤ x
  · rw[max_eq_right (sub_nonpos.mpr q),mul_zero,sub_zero]
    by_cases z : 0 ≤ a+b+c-2*x
    · exact (mul_le_mul_of_nonneg_right q z).trans low
    · exact (mul_nonpos_of_nonneg_of_nonpos hθ (le_of_not_ge z)).trans E
  · have q' : 0 ≤ θ-x := by linarith
    rw[max_eq_left q']
    nlinarith only[low,mul_nonneg q' (show 0≤3*x-a-b-c by linarith)]
theorem pageOne (X x a b c θ : ℝ) (hx : 0 ≤ x) (hX : x ≤ X)
    (hθ : 0 ≤ θ) (hT : θ ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (_hA : a ≤ x) (hB : b ≤ x) (hC : c ≤ x) :
    θ*(a+b+c-x)-x*max (θ-x) 0 ≤ X*a+a*b+b*c := by
  have hX0 : 0 ≤ X := hx.trans hX
  have E : 0 ≤ X*a+a*b+b*c := by positivity
  have core := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hC)
  have low : x*(a+b+c-x) ≤ X*a+a*b+b*c := by
    nlinarith only[core,mul_nonneg (sub_nonneg.mpr hX) ha,mul_nonneg ha hb]
  have hi : x^2+X*(a+b+c-2*x) ≤ X*a+a*b+b*c := by
    nlinarith only[core,mul_nonneg ha hb,mul_nonneg (sub_nonneg.mpr hX) (show 0≤2*x-b-c by linarith)]
  by_cases q : θ ≤ x
  · rw[max_eq_right (sub_nonpos.mpr q),mul_zero,sub_zero]
    by_cases z : 0 ≤ a+b+c-x
    · exact (mul_le_mul_of_nonneg_right q z).trans low
    · exact (mul_nonpos_of_nonneg_of_nonpos hθ (le_of_not_ge z)).trans E
  · have q' : 0 ≤ θ-x := by linarith
    rw[max_eq_left q']
    by_cases z : 0 ≤ a+b+c-2*x
    · nlinarith only[hi,mul_le_mul_of_nonneg_right hT z]
    · nlinarith only[low,mul_nonneg q' (show 0 ≤ -(a+b+c-2*x) by linarith)]
theorem linearCorners (X t s b : ℝ) (ht : 0 ≤ t) (hT : t ≤ X)
    (h₀ : 0 ≤ b) (h₁ : 0 ≤ s*X+b) : 0 ≤ s*t+b := by
  by_cases h : 0 ≤ s
  · linarith only[h₀,mul_nonneg h ht]
  · nlinarith only[h₁,mul_nonneg (show 0 ≤ -s by linarith) (sub_nonneg.mpr hT)]
theorem bookDual {ι : Type*} [Fintype ι] (x a b c : ι → ℝ) (X u v θ : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i,x i = X)
    (hθ : 0 ≤ θ) (hT : θ ≤ X) (hu : 0 ≤ u) (hU : u ≤ X) (hv : 0 ≤ v) (hV : v ≤ X)
    (ha : ∀i, 0 ≤ a i ∧ a i ≤ x i) (hb : ∀i, 0 ≤ b i ∧ b i ≤ x i)
    (hc : ∀i, 0 ≤ c i ∧ c i ≤ x i) :
    θ*(u+v+∑i,(a i+b i+c i)-2*X) - ∑i, x i*max (θ-x i) 0
       ≤ u*v+∑i,(u*a i+a i*b i+b i*c i+c i*v) := by
  let A := ∑i,a i
  let B := ∑i,b i
  let C := ∑i,c i
  let K := ∑i,(a i*b i+b i*c i)
  let F := ∑i,x i*max (θ-x i) 0
  have cap (i:ι) : x i ≤ X := by
    rw[←hs]; exact single_le_sum (fun j _=>hx j) (mem_univ i)
  have x0 : 0 ≤ X := by rw[←hs];exact sum_nonneg (fun i _=>hx i)
  have A0 : 0≤A := sum_nonneg fun i _=>(ha i).1
  have B0 : 0≤B := sum_nonneg fun i _=>(hb i).1
  have C0 : 0≤C := sum_nonneg fun i _=>(hc i).1
  have B1 : B≤X := by rw[←hs];exact sum_le_sum fun i _=>(hb i).2
  have K0 : 0≤K := sum_nonneg fun i _=>add_nonneg (mul_nonneg (ha i).1 (hb i).1) (mul_nonneg (hb i).1 (hc i).1)
  have F0 : 0≤F := sum_nonneg fun i _=>mul_nonneg (hx i) (le_max_right _ _)
  have s : ∑ i,(a i+b i+c i)=A+B+C :=by simp[A,B,C,sum_add_distrib]
  have ep (k l:ℝ) : ∑i,(k*a i+a i*b i+b i*c i+c i*l)=k*A+K+C*l :=by
    simp only[A,C,K,sum_add_distrib,mul_sum,sum_mul];ring
  have e0 := sum_le_sum (s:=univ) (fun i _=>pageZero X (x i) (a i) (b i) (c i) θ (hx i) hθ (ha i).1 (hb i).1 (hc i).1 (ha i).2 (hb i).2 (hc i).2)
  have e1 := sum_le_sum (s:=univ) (fun i _=>pageOne X (x i) (a i) (b i) (c i) θ (hx i) (cap i) hθ hT (ha i).1 (hb i).1 (hc i).1 (ha i).2 (hb i).2 (hc i).2)
  have e2 := sum_le_sum (s:=univ) (fun i _=>pageOne X (x i) (c i) (b i) (a i) θ (hx i) (cap i) hθ hT (hc i).1 (hb i).1 (ha i).1 (hc i).2 (hb i).2 (ha i).2)
  change 0 ≤ F at F0
  have t0 : θ*(A+B+C-2*X)-F≤K :=by
    simpa only[sum_sub_distrib,←mul_sum,sum_add_distrib,hs,A,B,C,K,F] using e0
  have t1 : θ*(A+B+C-X)-F≤X*A+K :=by
    simpa only[sum_sub_distrib,←mul_sum,sum_add_distrib,hs,A,B,C,K,F,add_assoc] using e1
  have t2 : θ*(A+B+C-X)-F≤K+C*X :=by
    simp only[sum_sub_distrib,←mul_sum,sum_add_distrib,hs] at e2
    have e2' : θ*(C+B+A-X)-F ≤ X*C+(∑i,c i*b i)+(∑i,b i*a i) := by simpa only[A,B,C,F] using e2
    have g1 : (∑i,c i*b i)=(∑i,b i*c i) := sum_congr rfl fun i _=>mul_comm _ _
    have g2 : (∑i,b i*a i)=(∑i,a i*b i) := sum_congr rfl fun i _=>mul_comm _ _
    rw[g1,g2] at e2';simp only[K,sum_add_distrib];nlinarith only[e2']
  have t3 : θ*(A+B+C)-F≤X*X+X*A+K+C*X :=by
    nlinarith only[K0,F0,mul_nonneg (sub_nonneg.mpr hT) (add_nonneg A0 C0),
        mul_nonneg (sub_nonneg.mpr hT) B0,mul_nonneg x0 (sub_nonneg.mpr B1)]
  have l : 0≤(C-θ)*v+(K-θ*(A+B+C-2*X)+F) :=
    linearCorners X v _ _ hv hV (by linarith only[t0]) (by nlinarith only[t2])
  have r : 0≤(X+C-θ)*v+(X*A+K-θ*(A+B+C-X)+F) :=
    linearCorners X v _ _ hv hV (by linarith only[t1]) (by nlinarith only[t3])
  have z := linearCorners X u (v+A-θ) ((C-θ)*v+(K-θ*(A+B+C-2*X)+F)) hu hU l (by nlinarith only[r])
  rw[s,ep]
  change θ*(u+v+(A+B+C)-2*X)-F≤_
  nlinarith only[z]
theorem thresholdSelector {τ : Type*} [Fintype τ] (c : τ → ℝ) (X : ℝ) (t : ℕ)
    (ht : t ≤ Fintype.card τ) (hX : 0 ≤ X) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ X) :
    ∃ S : Finset τ, S.card=t ∧ ∃ θ:ℝ, 0≤θ ∧ θ≤X ∧
      (∑i∈S,c i)=θ*t-∑i:τ,max (θ-c i) 0 :=by
  classical
  obtain ⟨S,hS,hmin⟩:= (univ.powersetCard t).exists_min_image (fun s:Finset τ=>∑i∈s,c i)
    (powersetCard_nonempty.mpr (by simpa using ht))
  have card : S.card=t := (mem_powersetCard.mp hS).2
  have prices (a:τ) (ha:a∈S) (b:τ) (hb:b∉S) : c a≤c b :=by
    have bn : b∉S.erase a:=fun h=>hb (mem_of_mem_erase h)
    have cap : (insert b (S.erase a)).card=t :=by
      rw[card_insert_of_notMem bn,card_erase_of_mem ha];have :=card_pos.mpr ⟨a,ha⟩;omega
    have r:=hmin (insert b (S.erase a)) (mem_powersetCard.mpr ⟨subset_univ _,cap⟩)
    simp only[sum_insert bn] at r
    have e:=sum_erase_add S c ha
    linarith
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha,hm⟩:=S.exists_max_image c ne
    refine ⟨S,card,c a,(hc a).1,(hc a).2,?_⟩
    have eq : (∑i:τ,max (c a-c i) 0) = ∑i∈S,(c a-c i) :=by
      calc _ = ∑i:τ,if i∈S then c a-c i else 0 :=by
              apply sum_congr rfl;intro i _;by_cases k:i∈S
              · rw[if_pos k,max_eq_left (sub_nonneg.mpr (hm i k))]
              · rw[if_neg k,max_eq_right (sub_nonpos.mpr (prices a ha i k))]
           _ = _ :=by rw[←sum_filter];simp
    rw[eq,sum_sub_distrib];simp only[sum_const,nsmul_eq_mul,card];ring
  · have emp := not_nonempty_iff_eq_empty.mp ne
    refine ⟨S,card,0,le_refl _,hX,?_⟩
    have z (i:τ) : max (0-c i) 0 = 0 :=max_eq_right (by linarith only[(hc i).1])
    rw[emp,Finset.sum_empty,zero_mul,Finset.sum_congr rfl (fun i _=>z i)]
    simp
theorem integralBookProfile {ι : Type*} [Fintype ι] (w : ι → ℕ) (X t : ℕ)
    (hX : ∑i,w i=X) (ht : t≤X) :
    ∃ S : Finset (Σ i, Fin (w i)), S.card=t ∧
      ∀(a b c:ι→ℝ)(u v:ℝ), 0≤u → u≤X → 0≤v → v≤X →
        (∀i,0≤a i ∧ a i≤w i) → (∀i,0≤b i ∧ b i≤w i) → (∀i,0≤c i ∧ c i≤w i) →
        u+v+∑i,(a i+b i+c i)=2*X+t →
        ∑s∈S,(w s.1:ℝ)≤u*v+∑i,(u*a i+a i*b i+b i*c i+c i*v) :=by
  classical
  have cap (i:ι) : w i≤X :=by rw[←hX];exact single_le_sum (fun j _=>Nat.zero_le (w j)) (mem_univ i)
  have size : Fintype.card (Σ i, Fin (w i))=X :=by simp[Fintype.card_sigma,hX]
  obtain ⟨S,card,θ,θ0,θ1,h⟩ :=thresholdSelector (fun s:Σ i, Fin (w i)=>(w s.1:ℝ)) X t
    (by simpa only[size] using ht) (by positivity) (fun s=>⟨by positivity,by exact_mod_cast cap s.1⟩)
  refine ⟨S,card,?_⟩
  intro a b c u v hu hU hv hV ha hb hc mass
  have g : (∑z : Σ i, Fin (w i),max (θ-(w z.1:ℝ)) 0)=∑i,(w i:ℝ)*max (θ-w i) 0 :=by
    rw[Fintype.sum_sigma];simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs : ∑i,(w i:ℝ)=X :=by exact_mod_cast hX
  have e:=bookDual (fun i=>(w i:ℝ)) a b c X u v θ (fun _=>by positivity) hs θ0 θ1 hu hU hv hV ha hb hc
  change _= θ*(t:ℝ)-(∑z : Σ i, Fin (w i),max (θ-(w z.1:ℝ)) 0) at h
  rw[g] at h;rw[mass] at e;nlinarith only[h,e]

theorem ternaryHalf {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (k:V→Fin 3) (bal:(univ.filter (fun v=>k v=0)).card=(univ.filter (fun v=>k v=1)).card) :
    ∃ S:Finset V, S.card=Fintype.card V/2 ∧ 8*(G.induce (S:Set V)).edgeSet.ncard ≤
    ∑u:V,∑v:V,if G.Adj u v then
      (if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0:ℕ) else 0 := by
  classical
  let p (i:Fin 3):ℚ := if i=0 then 1 else if i=1 then 0 else 1/2
  let q (i:Fin 3):ℚ := 1-p i
  let s (i j:Fin 3):ℕ := if i=2 ∨ j=2 then 1 else if i=j then 2 else 0
  let T:ℕ := ∑u:V,∑v:V,if G.Adj u v then s (k u) (k v) else 0
  let E (f:Fin 3→ℚ):ℚ := ∑u:V,∑v:V, if G.Adj u v then f (k u)*f (k v) else 0
  have pib : ∀ i:Fin 3, 0≤p i ∧ p i≤1 :=by decide +kernel
  have qib (i:Fin 3) : 0≤q i ∧ q i≤1 :=by have :=pib i;dsimp[q];constructor <;> linarith
  have val : ∀i:Fin 3, 2*p i=1+(if i=0 then (1:ℚ) else 0)-(if i=1 then 1 else 0) :=by decide +kernel
  have pair : ∀i j:Fin 3, 2*(p i*p j+q i*q j)=(s i j:ℚ) :=by decide +kernel
  have cnt (i:Fin 3) : (∑v:V,if k v=i then (1:ℚ) else 0)=((univ.filter (fun v=>k v=i)).card:ℚ) :=by
    rw[←sum_filter];simp
  have mass : (Fintype.card V:ℚ)/2=∑v:V,p (k v) :=by
    have hh : (2:ℚ)*(∑v:V,p (k v))=(Fintype.card V:ℚ) :=by
      rw[mul_sum]
      calc _ = ∑v:V,(1+(if k v=0 then (1:ℚ) else 0)-(if k v=1 then 1 else 0)) :=sum_congr rfl fun v _=>val (k v)
           _ = _ :=by rw[sum_sub_distrib,sum_add_distrib,cnt,cnt,bal];simp
    linarith
  have mass' : (Fintype.card V:ℚ)/2=∑v:V,q (k v) :=by
    simp only[q,sum_sub_distrib];rw[←mass];simp;ring
  have both : 2*(E p+E q)=(T:ℚ) :=by
    change 2*((∑u:V,∑v:V, if G.Adj u v then p (k u)*p (k v) else 0)+
      (∑u:V,∑v:V, if G.Adj u v then q (k u)*q (k v) else 0))=_
    simp only[T,Nat.cast_sum,←sum_add_distrib,mul_sum]
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _
    by_cases h:G.Adj u v
    · simpa only[h,ite_true] using pair (k u) (k v)
    · simp[h]
  have finish (f:Fin 3→ℚ) (hf:∀i,0≤f i∧f i≤1) (hm:(Fintype.card V:ℚ)/2=∑v:V,f (k v))
      (he:E f≤(T:ℚ)/4) : ∃ S:Finset V, S.card=Fintype.card V/2 ∧ 8*(G.induce (S:Set V)).edgeSet.ncard≤T :=by
    obtain ⟨S,hs,hS⟩:=OMA.R_Erdos128_erdos_128_R6.round_to G (fun v=>f (k v)) ((T:ℚ)/8) (by positivity)
      (fun v=>hf (k v)) (le_of_eq hm) (by change E f≤_;linarith)
    refine ⟨S,hs,?_⟩
    exact_mod_cast (show 8*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(T:ℚ) by linarith)
  by_cases hp : E p≤(T:ℚ)/4
  · exact finish p pib mass hp
  · exact finish q qib mass' (by linarith only[both,lt_of_not_ge hp])
theorem labelledRectangle {V I:Type*} [Fintype V] [Fintype I] (A B:I→V→ℕ) :
    (∑u:V,∑v:V,∑i:I,A i u*B i v)=∑i:I,(∑u:V,A i u)*(∑v:V,B i v) :=by
  calc _ = ∑u:V,∑i:I,∑v:V,A i u*B i v :=by
              apply sum_congr rfl;intro u _;exact sum_comm
       _ = ∑i:I,∑u:V,∑v:V,A i u*B i v :=sum_comm
       _ = _ :=by apply sum_congr rfl;intro i _;simp only[←mul_sum,←sum_mul]
theorem ribbonScore {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (m:ℕ) (k:V→Fin 3) (z:V→Option (Fin m)) (b:Fin m→ℕ)
    (cnt:∀i:Fin m,∀h:Fin 3,(univ.filter (fun v=>z v=some i ∧ k v=h)).card=b i) :
    let mark (h:Fin 3)(i:Fin m)(u:V):ℕ:=if z u=some i ∧ k u=h then 1 else 0
    let row (u v:V):ℕ:=∑i:Fin m,mark 2 i u*(mark 0 i v+mark 1 i v)
    let score (u v:V):ℕ:=if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0
    let err:ℕ:=∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0
    (∑u:V,∑v:V,if G.Adj u v then score u v else 0)≤4*(∑i:Fin m,(b i)^2)+2*err :=by
  classical
  intro mark row score err
  have sm (i:Fin m)(h:Fin 3) : (∑u:V,mark h i u)=b i :=by
    simp only[mark,←sum_filter];simpa using cnt i h
  have sr : (∑u:V,∑v:V,row u v)=2*(∑i:Fin m,(b i)^2) :=by
    change (∑u:V,∑v:V,∑i:Fin m,mark 2 i u*((fun i v=>mark 0 i v+mark 1 i v) i v))=_
    rw[labelledRectangle];simp only[sum_add_distrib,sm,mul_sum]
    apply sum_congr rfl;intro i _;ring
  have con (u v:V) : score u v≤2 :=by
    dsimp[score];split_ifs <;> decide
  have each (u v:V) : (if G.Adj u v then score u v else 0)≤
      row u v+row v u+2*(if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0) :=by
    by_cases h:G.Adj u v
    · simp only[h,ite_true,true_and];split_ifs with p
      · have :=con u v;omega
      · omega
    · simp[h]
  have z0 := sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>each u v))
  have sw : (∑u:V,∑v:V,row v u)=(∑u:V,∑v:V,row u v) :=sum_comm
  simp only[sum_add_distrib,←mul_sum,sw,sr] at z0
  change _ ≤ 4*(∑i:Fin m,(b i)^2)+2*(∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0)
  omega
/-- A four-percent one-sided ribbon model exists, but no model obeys the proved price-plus-error budget. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
 ¬ (∃(C:V→Option (Fin 5))(O:Finset V),40*O.card ≤ Fintype.card V ∧ (∀v,v∈O ↔ C v=none) ∧ (∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true))) → ¬ (∃(W:Type)(H:SimpleGraph W)(f:G →g H)(core:Fin 5→W)(O:Finset V),H.CliqueFree 3 ∧ (∀i j,H.Adj (core i) (core j) ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true) ∧ 20*O.card ≤ 3*Fintype.card V ∧ (∀v,v∉O → ∃j,f v=core j)) →
 (∃ (m:ℕ)(k:V→Fin 3)(z:V→Option (Fin m))(b:Fin m→ℕ),
    (univ.filter (fun v=>k v=0)).card=(univ.filter (fun v=>k v=1)).card ∧
    (∀i:Fin m,∀h:Fin 3,(univ.filter (fun v=>z v=some i ∧ k v=h)).card=b i) ∧
    let mark (h:Fin 3)(i:Fin m)(u:V):ℕ:=if z u=some i ∧ k u=h then 1 else 0
    let row (u v:V):ℕ:=∑i:Fin m,mark 2 i u*(mark 0 i v+mark 1 i v)
    let score (u v:V):ℕ:=if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0
    let err:ℕ:=∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0
    25*err≤2*(Fintype.card V)^2 ∧ 25*(∑i:Fin m,(b i)^2)≤(Fintype.card V)^2) → ¬ (∃ (m:ℕ)(k:V→Fin 3)(z:V→Option (Fin m))(b:Fin m→ℕ),
    (univ.filter (fun v=>k v=0)).card=(univ.filter (fun v=>k v=1)).card ∧
    (∀i:Fin m,∀h:Fin 3,(univ.filter (fun v=>z v=some i ∧ k v=h)).card=b i) ∧
    let mark (h:Fin 3)(i:Fin m)(u:V):ℕ:=if z u=some i ∧ k u=h then 1 else 0
    let row (u v:V):ℕ:=∑i:Fin m,mark 2 i u*(mark 0 i v+mark 1 i v)
    let score (u v:V):ℕ:=if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0
    let err:ℕ:=∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0
    25*(2*(∑i:Fin m,(b i)^2)+err)≤2*(Fintype.card V)^2) → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
/-- The remaining graphs have no such balanced ribbon model, even with its full four-percent error allowance. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
 ¬ (∃(C:V→Option (Fin 5))(O:Finset V),40*O.card ≤ Fintype.card V ∧ (∀v,v∈O ↔ C v=none) ∧ (∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true))) → ¬ (∃(W:Type)(H:SimpleGraph W)(f:G →g H)(core:Fin 5→W)(O:Finset V),H.CliqueFree 3 ∧ (∀i j,H.Adj (core i) (core j) ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true) ∧ 20*O.card ≤ 3*Fintype.card V ∧ (∀v,v∉O → ∃j,f v=core j)) →
 ¬ (∃ (m:ℕ)(k:V→Fin 3)(z:V→Option (Fin m))(b:Fin m→ℕ),
    (univ.filter (fun v=>k v=0)).card=(univ.filter (fun v=>k v=1)).card ∧
    (∀i:Fin m,∀h:Fin 3,(univ.filter (fun v=>z v=some i ∧ k v=h)).card=b i) ∧
    let mark (h:Fin 3)(i:Fin m)(u:V):ℕ:=if z u=some i ∧ k u=h then 1 else 0
    let row (u v:V):ℕ:=∑i:Fin m,mark 2 i u*(mark 0 i v+mark 1 i v)
    let score (u v:V):ℕ:=if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0
    let err:ℕ:=∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0
    25*err≤2*(Fintype.card V)^2 ∧ 25*(∑i:Fin m,(b i)^2)≤(Fintype.card V)^2) → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R6.H2 :=by
 intro band outside V _ G tri g l
 classical
 by_cases c : (∃ (m:ℕ)(k:V→Fin 3)(z:V→Option (Fin m))(b:Fin m→ℕ),
    (univ.filter (fun v=>k v=0)).card=(univ.filter (fun v=>k v=1)).card ∧
    (∀i:Fin m,∀h:Fin 3,(univ.filter (fun v=>z v=some i ∧ k v=h)).card=b i) ∧
    let mark (h:Fin 3)(i:Fin m)(u:V):ℕ:=if z u=some i ∧ k u=h then 1 else 0
    let row (u v:V):ℕ:=∑i:Fin m,mark 2 i u*(mark 0 i v+mark 1 i v)
    let score (u v:V):ℕ:=if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0
    let err:ℕ:=∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0
    25*(2*(∑i:Fin m,(b i)^2)+err)≤2*(Fintype.card V)^2)
 · obtain ⟨m,k,z,b,bal,cnt,h⟩:=c
   let mark (h:Fin 3)(i:Fin m)(u:V):ℕ:=if z u=some i ∧ k u=h then 1 else 0
   let row (u v:V):ℕ:=∑i:Fin m,mark 2 i u*(mark 0 i v+mark 1 i v)
   let score (u v:V):ℕ:=if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0
   let err:ℕ:=∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0
   change 25*(2*(∑i:Fin m,(b i)^2)+err)≤2*(Fintype.card V)^2 at h
   obtain ⟨S,hs,cost⟩:=ternaryHalf G k bal
   have bound:=ribbonScore G m k z b cnt
   change (∑u:V,∑v:V,if G.Adj u v then score u v else 0)≤4*(∑i:Fin m,(b i)^2)+2*err at bound
   change 8*(G.induce (S:Set V)).edgeSet.ncard≤(∑u:V,∑v:V,if G.Adj u v then score u v else 0) at cost
   exact ⟨S,hs,by omega⟩
 · by_cases wider : (∃ (m:ℕ)(k:V→Fin 3)(z:V→Option (Fin m))(b:Fin m→ℕ),
    (univ.filter (fun v=>k v=0)).card=(univ.filter (fun v=>k v=1)).card ∧
    (∀i:Fin m,∀h:Fin 3,(univ.filter (fun v=>z v=some i ∧ k v=h)).card=b i) ∧
    let mark (h:Fin 3)(i:Fin m)(u:V):ℕ:=if z u=some i ∧ k u=h then 1 else 0
    let row (u v:V):ℕ:=∑i:Fin m,mark 2 i u*(mark 0 i v+mark 1 i v)
    let score (u v:V):ℕ:=if k u=2 ∨ k v=2 then 1 else if k u=k v then 2 else 0
    let err:ℕ:=∑u:V,∑v:V,if G.Adj u v ∧ row u v+row v u<score u v then 1 else 0
    25*err≤2*(Fintype.card V)^2 ∧ 25*(∑i:Fin m,(b i)^2)≤(Fintype.card V)^2)
   · exact band V G tri g l wider c
   · exact outside V G tri g l wider
end OMA.R_Erdos128_erdos_128_R6_H2_R1
