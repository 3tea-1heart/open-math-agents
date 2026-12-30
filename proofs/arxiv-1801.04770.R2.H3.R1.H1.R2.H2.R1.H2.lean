import OMAReductions.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1
import Mathlib

/-!
# Fourteen septic norm forms

For each binary form F of degree seven and leading coefficient a, consider
the roots of a^6 F(X/a,1). We check seven distinct real roots by sign changes.
Integer polynomial arithmetic certifies six algebraic units and a multiplier A.
If F(u,v)=1 then A times the linear factor at each root is a seventh unit.

The product of the absolute values of each column is one. A pigeonhole
argument on six real logarithms gives a multiplicative relation up to signs.
A positive integer product in the interval [1,2) turns the approximation
into an equality. Dividing out equal residues in the exponent vectors
shows that for any chosen prime the relation may be made nontrivial
modulo that prime. This requires no table of fundamental units.

At each of several split primes we check a set of power identities. They
force six residues that are independent of the choice of split prime.
The projective enumeration includes the point at infinity. Each stage
passes a necessary condition to the next. Equal residues always have the
same key, so collisions can only retain extra candidates. The last stage
has no survivors.

PARI/GP and integer searches were used for discovery. The proof checks
all algebraic identities, finite enumerations and sign changes in Lean.
The resultant calculation credits its source at the point of use.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384038
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384546
noncomputable section
namespace TwoLogs
open Set Real

namespace Septic
open scoped Classical


lemma close_one {x : ℝ} (hx : x ≠ 0) (h : |log x| ≤ 1/100) :
    (x^2-1)^2 ≤ 1/16 := by
  have ht : |2*log x| ≤ 2/100 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hh := Real.abs_exp_sub_one_le (ht.trans (by norm_num))
  have hr : exp (2*log x)=x^2 := by
    rw [show 2*log x=log (x^2) by rw [Real.log_pow];norm_num,exp_log (sq_pos_of_ne_zero hx)]
  rw [hr] at hh
  have hd : |x^2-1| ≤ 1/4 := by linarith only [ht,hh]
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  linarith only [he]


abbrev Id := Fin 7
abbrev Tuple := Id → ℝ
abbrev Columns := Id → Tuple
abbrev Counts := Id → ℕ

def evalN (S : Columns) (a : Counts) (i : Id) := ∏ j, (S j i)^a j
def Rel (S : Columns) (a b : Counts) : Prop := ∀ i, (evalN S a i)^2=(evalN S b i)^2
def cost (x y : ℝ) := (x^2-y^2)^2+y^4

structure Data (S : Columns) : Prop where
  nz : ∀ j i, S j i ≠ 0
  unit : ∀ j, ∏ i, |S j i|=1
  integral : ∀ a b, ∃ n : ℤ, ∏ i, cost (evalN S a i) (evalN S b i)=(n:ℝ)

variable {S : Columns}

lemma eval_nz (hs : Data S) (a : Counts) (i : Id) : evalN S a i≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hs.nz j i))

lemma eval_unit (hs : Data S) (a : Counts) : ∏ i, |evalN S a i|=1 := by
  simp only [evalN,Finset.abs_prod,abs_pow]
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow,hs.unit,one_pow,Finset.prod_const_one]

lemma eval_log (hs : Data S) (a : Counts) (i : Id) :
    log (evalN S a i)=∑ j, (a j:ℝ)*log (S j i) := by
  rw [evalN,Real.log_prod (fun j _ => pow_ne_zero _ (hs.nz j i))]
  simp only [Real.log_pow]

lemma log_sum (hs : Data S) (a : Counts) : ∑ i, log (evalN S a i)=0 := by
  have h := congrArg Real.log (eval_unit hs a)
  rw [Real.log_prod (fun i _ => abs_ne_zero.mpr (eval_nz hs a i)),Real.log_one] at h
  simpa only [Real.log_abs] using h

lemma cost_ratio {x y : ℝ} (hy : y≠0) :
    cost x y = (1+((x/y)^2-1)^2)*|y|^4 := by
  rw [show |y|^4=y^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,← pow_mul]]
  unfold cost
  field_simp
  ring

lemma product_rigid (hs : Data S) (a b : Counts)
    (hc : ∀ i, |log (evalN S a i)-log (evalN S b i)| ≤ 1/100) : Rel S a b := by
  let x := evalN S a
  let y := evalN S b
  let F (i) := 1+((x i/y i)^2-1)^2
  have h₁ (i) : 1 ≤ F i := le_add_of_nonneg_right (sq_nonneg _)
  have h₂ (i) : F i ≤ 17/16 := by
    have hx : x i≠0 := eval_nz hs a i
    have hy : y i≠0 := eval_nz hs b i
    have ht := close_one (div_ne_zero hx hy) (by rw [Real.log_div hx hy];exact hc i)
    unfold F
    linarith only [ht]
  obtain ⟨n,hn⟩ := hs.integral a b
  have hp : ∏ i, F i=(n:ℝ) := by
    rw [← hn]
    have hh (i) : cost (evalN S a i) (evalN S b i)=F i * |evalN S b i|^4 :=
      cost_ratio (eval_nz hs b i)
    simp only [hh,Finset.prod_mul_distrib,Finset.prod_pow,eval_unit hs,one_pow,mul_one]
  have hlt : (n:ℝ)<2 := by
    rw [← hp]
    apply lt_of_le_of_lt (Finset.prod_le_prod
      (fun i _ => zero_le_one.trans (h₁ i)) (fun i _ => h₂ i))
    rw [Finset.prod_const,Finset.card_univ,show Fintype.card Id=7 by simp [Id]]
    norm_num
  have hn1 : n ≤ 1 := by
    have hh : n<2 := by exact_mod_cast hlt
    omega
  intro i
  have hi : F i ≤ 1 := by
    have he : F i ≤ ∏ j, F j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact le_mul_of_one_le_right (zero_le_one.trans (h₁ i))
        (Finset.one_le_prod (fun j _ => h₁ j))
    exact he.trans (hp.le.trans (by exact_mod_cast hn1))
  have ht : (x i/y i)^2=1 := by
    unfold F at hi
    nlinarith only [hi,sq_nonneg ((x i/y i)^2-1)]
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (show y i ≠ 0 from eval_nz hs b i)),one_mul] at ht
  exact ht

end Septic



namespace Septic
open scoped Classical

variable {S : Columns}

lemma logs_box (hs : Data S) :
    ∃ a b : Counts, a≠b ∧
    ∀ i : Fin 6, |log (evalN S a i.castSucc)-log (evalN S b i.castSucc)| ≤ 1/1000 := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_gt (∑ j : Id, ∑ i : Id, |log (S j i)|)
  have hb0 : (0:ℝ)<B :=
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hB
  have hb : 0<B := by exact_mod_cast hb0
  let M := 20000*B
  let n := M^6+1
  let H := M*n
  have hp : 0<n := by unfold n;positivity
  have hm : 0<M := by unfold M;positivity
  have hc : Fintype.card (Fin 6 → Fin H) < Fintype.card (Id → Fin n) := by
    simp only [Id,Fintype.card_fun,Fintype.card_fin,H,mul_pow]
    rw [show (7:ℕ)=1+6 by decide,pow_add,pow_one]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hp _)
  let val := fun (a : Id → Fin n) j => (a j).val
  have hlog (a : Id → Fin n) (k : Id) : |log (evalN S (val a) k)| ≤ (n:ℝ)*B := by
    rw [eval_log hs]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hB.le (Nat.cast_nonneg n : (0:ℝ) ≤ _))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
    exact mul_le_mul (by exact_mod_cast (a j).isLt.le)
      (Finset.single_le_sum (f:=fun i => |log (S j i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      (abs_nonneg _) (by positivity)
  let y (a : Id → Fin n) (i : Fin 6) := 1000*(log (evalN S (val a) i.castSucc)+(n:ℝ)*B)
  have hy (a i) : 0 ≤ y a i ∧ y a i < H := by
    have h := abs_le.mp (hlog a i.castSucc)
    have hh : (0:ℝ)<(n:ℝ)*B := by positivity
    unfold y H M
    push_cast
    constructor <;> linarith only [h.1,h.2,hh]
  let box := fun a i => (⟨⌊y a i⌋₊,by
    apply (Nat.floor_lt (hy a i).1).mpr;exact (hy a i).2⟩ : Fin H)
  obtain ⟨a,b,hne,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hc
  refine ⟨val a,val b,?_,fun i => ?_⟩
  · exact fun e => hne (funext fun j => Fin.ext (congrFun e j))
  have hi : ⌊y a i⌋₊=⌊y b i⌋₊ := congrArg Fin.val (congrFun hbox i)
  have h₁ := Nat.floor_le (hy a i).1
  have h₂ := Nat.lt_floor_add_one (y a i)
  have h₃ := Nat.floor_le (hy b i).1
  have h₄ := Nat.lt_floor_add_one (y b i)
  rw [hi] at h₁ h₂
  unfold y at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma relation (hs : Data S) : ∃ a b : Counts, a≠b ∧ Rel S a b := by
  obtain ⟨a,b,hne,h⟩ := logs_box hs
  let f := fun i => log (evalN S a i)-log (evalN S b i)
  have hz : ∑ i, f i=0 := by
    unfold f
    rw [Finset.sum_sub_distrib,log_sum hs,log_sum hs,sub_zero]
  have hsum : |∑ i : Fin 6, f i.castSucc| ≤ 6*(1/1000) := by
    have hh := (Finset.abs_sum_le_sum_abs (fun i : Fin 6 => f i.castSucc) Finset.univ).trans
      (Finset.sum_le_sum (fun i _ => h i))
    simpa using hh
  rw [Fin.sum_univ_castSucc] at hz
  have hlast : |f (Fin.last 6)| ≤ 1/100 := by
    rw [eq_neg_of_add_eq_zero_left (show f (Fin.last 6)+(∑ i : Fin 6, f i.castSucc)=0 by
      rw [add_comm];exact hz),abs_neg]
    exact hsum.trans (by norm_num)
  refine ⟨a,b,hne,product_rigid hs a b ?_⟩
  intro i
  refine Fin.lastCases hlast (fun j => (h j).trans (by norm_num)) i

end Septic



namespace Septic
open scoped Classical

variable {S : Columns}

def quo (p : ℕ) (a : Counts) : Counts := fun j => a j / p
def rest (p : ℕ) (a : Counts) : Counts := fun j => a j % p

lemma eval_decompose (p : ℕ) (a : Counts) (i : Id) :
    evalN S a i=evalN S (rest p a) i * evalN S (quo p a) i ^ p := by
  unfold evalN rest quo
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← pow_mul,← pow_add,Nat.mul_comm (a j/p),Nat.mod_add_div]

lemma reduce (hs : Data S) {a b : Counts} (he : Rel S a b) {p : ℕ} (hp : p≠0)
    (hr : rest p a=rest p b) : Rel S (quo p a) (quo p b) := by
  intro i
  have h := he i
  rw [eval_decompose p a i,eval_decompose p b i,hr,mul_pow,mul_pow] at h
  have hh := mul_left_cancel₀ (pow_ne_zero 2 (eval_nz hs (rest p b) i)) h
  apply (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) hp).mp
  rw [← pow_mul,← pow_mul,mul_comm 2,pow_mul,pow_mul]
  exact hh

lemma same_counts (hs : Data S) {p : ℕ} (hp : 1<p)
    (hr : ∀ a b, Rel S a b → rest p a=rest p b)
    (i : Id) (a b : Counts) (he : Rel S a b) : a i=b i := by
  by_contra hne
  have h := hr a b he
  have hh := same_counts hs hp hr i (quo p a) (quo p b) (reduce hs he (by omega) h)
  have hr' : a i%p=b i%p := congrFun h i
  unfold quo at hh
  apply hne
  calc
    _ = a i%p+p*(a i/p) := (Nat.mod_add_div _ _).symm
    _ = b i := by rw [hh,hr',Nat.mod_add_div]
termination_by a i+b i
decreasing_by
  unfold quo
  have h₁ := Nat.div_le_self (a i) p
  have h₂ := Nat.div_le_self (b i) p
  by_cases h₃ : a i=0
  · have := Nat.div_lt_self (show 0<b i by omega) hp
    omega
  have := Nat.div_lt_self (show 0<a i by omega) hp
  omega

/-- A power relation with a nontrivial residue, for any chosen modulus above one. -/
theorem residue_relation (hs : Data S) {p : ℕ} (hp : 1<p) :
    ∃ a b, Rel S a b ∧ ∃ i, (a i:ZMod p)≠(b i:ZMod p) := by
  by_contra! h
  obtain ⟨a,b,hn,he⟩ := relation hs
  apply hn
  have h₀ (u v) (hh : Rel S u v) : rest p u=rest p v := by
    funext i
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (h u v hh i)
  exact funext fun i => same_counts hs hp h₀ i a b he

abbrev Label (p : ℕ) := Fin 6 → ZMod p

def Imposes (S : Columns) {p : ℕ} (z : Label p) : Prop :=
  ∀ a b, Rel S a b → ∀ i : Fin 6,
    (a i.castSucc:ZMod p)+z i*(a (Fin.last 6):ZMod p)=
      (b i.castSucc:ZMod p)+z i*(b (Fin.last 6):ZMod p)

lemma label_unique (hs : Data S) {p : ℕ} [Fact p.Prime] {z w : Label p}
    (hz : Imposes S z) (hw : Imposes S w) : z=w := by
  obtain ⟨a,b,he,i,hi⟩ := residue_relation hs (Fact.out : p.Prime).one_lt
  have hm : (a (Fin.last 6):ZMod p)≠(b (Fin.last 6):ZMod p) := by
    intro hd
    apply hi
    have hh (j : Fin 6) : (a j.castSucc:ZMod p)=(b j.castSucc:ZMod p) := by
      have ht := hz a b he j
      rw [hd] at ht
      exact add_right_cancel ht
    exact Fin.lastCases hd hh i
  funext j
  apply mul_right_cancel₀ (sub_ne_zero.mpr hm)
  linear_combination hz a b he j-hw a b he j

end Septic



namespace Septic
open Polynomial
open scoped Classical

/-- One monic polynomial with seven distinct, ordered or unordered, real roots. -/
structure Family (P : ℤ[X]) (r : Tuple) : Prop where
  monic : P.Monic
  deg : P.natDegree=7
  inj : Function.Injective r
  root : ∀ i, aeval (r i) P=0

variable {P : ℤ[X]} {r : Tuple}

lemma all_roots (h : Family P r) :
    (P.map (algebraMap ℤ ℝ)).roots=Finset.univ.val.map r := by
  let f := P.map (algebraMap ℤ ℝ)
  have hf : f.Monic := h.monic.map _
  have hn : (Finset.univ.val.map r).Nodup := Finset.univ.nodup.map h.inj
  have hs : Finset.univ.val.map r ≤ f.roots := by
    apply (Multiset.le_iff_subset hn).mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    apply (Polynomial.mem_roots hf.ne_zero).mpr
    change (P.map (algebraMap ℤ ℝ)).eval (r i)=0
    rw [eval_map_algebraMap]
    exact h.root i
  symm
  apply Multiset.eq_of_le_of_card_le hs
  have he : f.natDegree=7 := (h.monic.natDegree_map (algebraMap ℤ ℝ)).trans h.deg
  apply (Polynomial.card_roots' f).trans
  rw [he,Multiset.card_map]
  simp [Id]

lemma splits (h : Family P r) : (P.map (algebraMap ℤ ℝ)).Splits := by
  rw [splits_iff_card_roots,all_roots h,Multiset.card_map,h.monic.natDegree_map,h.deg]
  simp [Id]

lemma zero_dvd (h : Family P r) {g : ℤ[X]} (hz : ∀ i, aeval (r i) g=0) :
    P ∣ g := by
  apply (Polynomial.map_dvd_map (algebraMap ℤ ℝ) (FaithfulSMul.algebraMap_injective ℤ ℝ) h.monic).mp
  by_cases hg : g.map (algebraMap ℤ ℝ)=0
  · rw [hg];exact dvd_zero _
  apply (splits h).dvd_of_roots_le_roots (h.monic.map _).ne_zero
  rw [all_roots h]
  apply (Multiset.le_iff_subset (Finset.univ.nodup.map h.inj)).mpr
  intro a ha
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
  apply (mem_roots hg).mpr
  rw [Polynomial.IsRoot,eval_map_algebraMap]
  exact hz i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/mo-362215.lean#L246-L254 (via LTS Wiki)
-- Adapted from @M00M00M00 to a list of seven real roots with a separate splitting proof.
lemma norm_integer (h : Family P r) (g : ℤ[X]) :
    ∃ z : ℤ, ∏ i, aeval (r i) g=(z:ℝ) := by
  refine ⟨P.resultant g P.natDegree g.natDegree,?_⟩
  let f := algebraMap ℤ ℝ
  change ∏ i, aeval (r i) g=f _
  rw [← resultant_map_map,← h.monic.natDegree_map f,
    resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans le_rfl) (splits h),
    (h.monic.map f).leadingCoeff,one_pow,one_mul,all_roots h,Multiset.map_map,Finset.prod_map_val]
  apply Finset.prod_congr rfl
  intro i _
  exact (eval_map_algebraMap g (r i)).symm

lemma prod_linear (h : Family P r) (u : ℝ) :
    aeval u P=∏ i, (u-r i) := by
  rw [← eval_map_algebraMap,(splits h).eval_eq_prod_roots_of_monic (h.monic.map _),
    all_roots h,Multiset.map_map,Finset.prod_map_val]
  rfl

end Septic


namespace Septic
open Polynomial
open scoped Classical

def represented (r : Tuple) : Subring Tuple where
  carrier := {a | ∃ (d : ℤ) (g : ℤ[X]), d≠0 ∧ ∀ i, (d:ℝ)*a i=aeval (r i) g}
  zero_mem' := ⟨1,0,by decide,by simp⟩
  one_mem' := ⟨1,1,by decide,by simp⟩
  add_mem' := by
    rintro a b ⟨d,g,hd,hg⟩ ⟨e,f,he,hf⟩
    refine ⟨d*e,C e*g+C d*f,mul_ne_zero hd he,fun i => ?_⟩
    simp only [Int.cast_mul,Pi.add_apply,map_add,map_mul,aeval_C,← hg,← hf]
    change (d:ℝ)*e*(a i+b i)=(e:ℝ)*(d*a i)+(d:ℝ)*(e*b i)
    ring
  neg_mem' := by
    rintro a ⟨d,g,hd,hg⟩
    refine ⟨d,-g,hd,fun i => ?_⟩
    rw [Pi.neg_apply,mul_neg,hg,map_neg]
  mul_mem' := by
    rintro a b ⟨d,g,hd,hg⟩ ⟨e,f,he,hf⟩
    refine ⟨d*e,g*f,mul_ne_zero hd he,fun i => ?_⟩
    rw [Int.cast_mul,Pi.mul_apply,map_mul,← hg,← hf]
    ring

variable {P : ℤ[X]} {r : Tuple}

lemma integer_value {x : ℝ} (hx : IsIntegral ℤ x) (q : ℚ) (he : x=q) :
    ∃ n : ℤ, x=(n:ℝ) := by
  have hh : IsIntegral ℤ (algebraMap ℚ ℝ q) := by rw [he] at hx;exact hx
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp hh)
  refine ⟨n,?_⟩
  rw [he,← hn]
  simp

lemma integral_product (h : Family P r) (x : Tuple) (hc : x ∈ represented r)
    (hi : ∀ i, IsIntegral ℤ (x i)) : ∃ z : ℤ, ∏ i, x i=(z:ℝ) := by
  obtain ⟨d,g,hd,hg⟩ := hc
  obtain ⟨w,hw⟩ := norm_integer h g
  simp_rw [← hg] at hw
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    show Fintype.card Id=7 by simp [Id]] at hw
  apply integer_value (IsIntegral.prod x (fun i _ => hi i)) ((w:ℚ)/d^7)
  push_cast
  rw [eq_div_iff (pow_ne_zero _ (by exact_mod_cast hd : (d:ℝ)≠0)),mul_comm]
  exact hw

lemma make_data (h : Family P r) (S : Columns)
    (hc : ∀ j, S j ∈ represented r)
    (hi : ∀ j i, IsIntegral ℤ (S j i))
    (hp : ∀ j, |∏ i, S j i|=1) : Data S := by
  have hn (j i) : S j i≠0 := by
    have h₁ : ∏ k, S j k ≠ 0 := abs_ne_zero.mp (ne_zero_of_eq_one (hp j))
    exact Finset.prod_ne_zero_iff.mp h₁ i (Finset.mem_univ _)
  refine ⟨hn,by intro j;rw [← Finset.abs_prod,hp],?_⟩
  intro a b
  have hm (k : Counts) : evalN S k ∈ represented r := by
    have hh : evalN S k=∏ j, (S j)^(k j) := by
      ext i
      simp only [evalN,Finset.prod_apply,Pi.pow_apply]
    rw [hh]
    exact (represented r).prod_mem (fun j _ => (represented r).pow_mem (hc j) _)
  have ha (k : Counts) (i) : IsIntegral ℤ (evalN S k i) :=
    IsIntegral.prod _ (fun j _ => (hi j i).pow (k j))
  let A := represented r
  apply integral_product h (fun i => cost (evalN S a i) (evalN S b i))
  · exact A.add_mem (A.pow_mem (A.sub_mem (A.pow_mem (hm a) 2) (A.pow_mem (hm b) 2)) 2)
      (A.pow_mem (hm b) 4)
  intro i
  exact (((ha a i).pow 2 |>.sub ((ha b i).pow 2)).pow 2).add ((ha b i).pow 4)

end Septic



namespace Septic
open Polynomial
open scoped Classical

/-- A common numerator and denominator for an element at the seven real roots
and its reduction at a root over a finite field. -/
def Compatible {q : ℕ} (r : Tuple) (t : ZMod q) (x : Tuple) (u : ZMod q) : Prop :=
  ∃ (d : ℤ) (g : ℤ[X]), (d:ZMod q)≠0 ∧
    (∀ i, (d:ℝ)*x i=aeval (r i) g) ∧ (d:ZMod q)*u=aeval t g

variable {q : ℕ} [Fact q.Prime] {P : ℤ[X]} {r : Tuple} {t : ZMod q}

lemma Compatible.one (r : Tuple) (t : ZMod q) : Compatible r t 1 1 :=
  ⟨1,1,by simp,by simp,by simp⟩

lemma Compatible.mul {x y : Tuple} {u v : ZMod q}
    (hu : Compatible r t x u) (hv : Compatible r t y v) :
    Compatible r t (x*y) (u*v) := by
  obtain ⟨d,g,hd,hg,hu⟩ := hu
  obtain ⟨e,f,he,hf,hv⟩ := hv
  refine ⟨d*e,g*f,by rw [Int.cast_mul];exact mul_ne_zero hd he,fun i => ?_,?_⟩
  · rw [Pi.mul_apply,Int.cast_mul,map_mul,← hg,← hf]
    ring
  rw [Int.cast_mul,map_mul,← hu,← hv]
  ring

lemma Compatible.sub {x y : Tuple} {u v : ZMod q}
    (hu : Compatible r t x u) (hv : Compatible r t y v) :
    Compatible r t (x-y) (u-v) := by
  obtain ⟨d,g,hd,hg,hu⟩ := hu
  obtain ⟨e,f,he,hf,hv⟩ := hv
  refine ⟨d*e,C e*g-C d*f,by rw [Int.cast_mul];exact mul_ne_zero hd he,fun i => ?_,?_⟩
  · rw [Pi.sub_apply,Int.cast_mul,map_sub,map_mul,map_mul,aeval_C,aeval_C,← hg,← hf]
    change (d:ℝ)*e*(x i-y i)=(e:ℝ)*(d*x i)-(d:ℝ)*(e*y i)
    ring
  rw [Int.cast_mul,map_sub,map_mul,map_mul,aeval_C,aeval_C,← hu,← hv]
  change (d:ZMod q)*e*(u-v)=(e:ZMod q)*(d*u)-(d:ZMod q)*(e*v)
  ring

lemma Compatible.integer (r : Tuple) (t : ZMod q) (a : ℤ) :
    Compatible r t (a:Tuple) (a:ZMod q) :=
  ⟨1,C a,by simp,by simp,by simp⟩

lemma Compatible.pow {x : Tuple} {u : ZMod q} (hu : Compatible r t x u) (n : ℕ) :
    Compatible r t (x^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact Compatible.one _ _
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul hu

lemma Compatible.prod {ι : Type} [DecidableEq ι] {x : ι → Tuple} {y : ι → ZMod q}
    (h : ∀ j, Compatible r t (x j) (y j)) (s : Finset ι) :
    Compatible r t (∏ j ∈ s, x j) (∏ j ∈ s, y j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Compatible.one r t
  | @insert i s hn ih => rw [Finset.prod_insert hn,Finset.prod_insert hn];exact (h i).mul ih

lemma Compatible.zero (h : Family P r) (ht : aeval t P=0)
    {x : Tuple} {u : ZMod q} (hu : Compatible r t x u) (hx : ∀ i, x i=0) : u=0 := by
  obtain ⟨d,g,hd,hg,hh⟩ := hu
  have hz (i) : aeval (r i) g=0 := by rw [← hg,hx,mul_zero]
  obtain ⟨k,rfl⟩ := zero_dvd h hz
  rw [map_mul,ht,zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hd

lemma transfer (h : Family P r) (ht : aeval t P=0)
    {S : Columns} {u : Id → ZMod q} (hu : ∀ j, Compatible r t (S j) (u j))
    {a b : Counts} (hab : Rel S a b) :
    (∏ j, u j ^ a j)^2=(∏ j, u j ^ b j)^2 := by
  have he (d : Counts) : Compatible r t (evalN S d) (∏ j, u j^d j) := by
    have hh : evalN S d=∏ j, (S j)^(d j) := by
      ext i
      simp only [evalN,Finset.prod_apply,Pi.pow_apply]
    rw [hh]
    exact Compatible.prod (x:=fun j => S j^d j) (y:=fun j => u j^d j)
      (fun j => (hu j).pow _) _
  apply sub_eq_zero.mp
  apply Compatible.zero h ht (((he a).pow 2).sub ((he b).pow 2))
  intro i
  rw [Pi.sub_apply,Pi.pow_apply,Pi.pow_apply,hab i,sub_self]

end Septic



namespace Septic
open Polynomial
open scoped Classical

abbrev Samples (q : ℕ) := Id → Id → ZMod q
abbrev Selector := Fin 6 → Id → ℕ

variable {p q : ℕ} {P : ℤ[X]} {r : Tuple} {S : Columns}

def character (M : Samples q) (w : Id → ℕ) (j : Id) : ZMod q :=
  ∏ i, (M i j)^(2*w i)

lemma aggregate (M : Samples q) (w : Id → ℕ) (a : Counts) :
    ∏ j, (character M w j)^a j=∏ i, ((∏ j, (M i j)^a j)^2)^w i := by
  simp only [character,← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp only [← pow_mul]
  congr 1
  ring

lemma label_product [Fact p.Prime] (M : Samples q) (ζ : ZMod q)
    (w : Id → ℕ) (z : ZMod p) (k : Fin 6)
    (hc : ∀ j : Fin 6, character M w j.castSucc=if j=k then ζ else 1)
    (he : character M w (Fin.last 6)=ζ^z.val)
    (a : Counts) :
    ∏ j, character M w j ^ a j=ζ^(a k.castSucc+z.val*a (Fin.last 6)) := by
  rw [Fin.prod_univ_castSucc,he,pow_add,pow_mul]
  have h₀ (j : Fin 6) :
      character M w j.castSucc ^ a j.castSucc=if j=k then ζ^a j.castSucc else 1 := by
    rw [hc]
    split <;> simp
  simp only [h₀,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

lemma impose [Fact p.Prime] [Fact q.Prime] (h : Family P r)
    (t : Id → ZMod q) (ht : ∀ i, aeval (t i) P=0)
    (M : Samples q) (hv : ∀ i j, Compatible r (t i) (S j) (M i j))
    (ζ : ZMod q) (hζ : ζ^p=1) (hne : ζ≠1)
    (w : Selector) (z : Label p)
    (hc : ∀ k j : Fin 6, character M (w k) j.castSucc=if j=k then ζ else 1)
    (he : ∀ k, character M (w k) (Fin.last 6)=ζ^(z k).val) : Imposes S z := by
  intro a b hab k
  have hh : ζ^(a k.castSucc+(z k).val*a (Fin.last 6)) =
      ζ^(b k.castSucc+(z k).val*b (Fin.last 6)) := by
    rw [← label_product M ζ (w k) (z k) k (hc k) (he k) a,
      ← label_product M ζ (w k) (z k) k (hc k) (he k) b,
      aggregate,aggregate]
    apply Finset.prod_congr rfl
    intro i _
    rw [transfer h (ht i) (hv i) hab]
  have hp := (Fact.out : p.Prime).pos
  have hz : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp,hζ⟩
  have hm := hz.pow_eq_pow_iff_modEq.mp hh
  rw [orderOf_eq_prime hζ hne] at hm
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using h1

end Septic


/-! ## Integer polynomial arithmetic with seven coordinates -/
namespace Septic
open Polynomial

structure C7 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  deriving DecidableEq

def C7.poly (A : C7) : ℤ[X] :=
  C A.c0+C A.c1*X+C A.c2*X^2+C A.c3*X^3+C A.c4*X^4+C A.c5*X^5+C A.c6*X^6

def C7.ev {R : Type} [CommRing R] (A : C7) (x : R) :=
  A.c0+A.c1*x+A.c2*x^2+A.c3*x^3+A.c4*x^4+A.c5*x^5+A.c6*x^6

def C7.full (A : C7) := X^7+A.poly
def C7.monicVal {R : Type} [CommRing R] (A : C7) (x : R) := x^7+A.ev x
def constant (n : ℤ) : C7 := ⟨n,0,0,0,0,0,0⟩
def variableX : C7 := ⟨0,1,0,0,0,0,0⟩

def C7.add (A B : C7) : C7 :=
  ⟨A.c0+B.c0,A.c1+B.c1,A.c2+B.c2,A.c3+B.c3,A.c4+B.c4,A.c5+B.c5,A.c6+B.c6⟩

def C7.mulInt (A : C7) (k : ℤ) : C7 :=
  ⟨A.c0*k,A.c1*k,A.c2*k,A.c3*k,A.c4*k,A.c5*k,A.c6*k⟩

def raiseX (P A : C7) : C7 :=
  ⟨-A.c6*P.c0,A.c0-A.c6*P.c1,A.c1-A.c6*P.c2,A.c2-A.c6*P.c3,
    A.c3-A.c6*P.c4,A.c4-A.c6*P.c5,A.c5-A.c6*P.c6⟩

def times (P A B : C7) : C7 :=
  let x6 := B.mulInt A.c6
  let x5 := (B.mulInt A.c5).add (raiseX P x6)
  let x4 := (B.mulInt A.c4).add (raiseX P x5)
  let x3 := (B.mulInt A.c3).add (raiseX P x4)
  let x2 := (B.mulInt A.c2).add (raiseX P x3)
  let x1 := (B.mulInt A.c1).add (raiseX P x2)
  (B.mulInt A.c0).add (raiseX P x1)

def power (P A : C7) : ℕ → C7
  | 0 => constant 1
  | n+1 => times P A (power P A n)

variable {R : Type} [CommRing R]

lemma C7.realize (A : C7) (x : R) : aeval x A.poly=A.ev x := by
  simp [poly,ev]

lemma C7.realize_full (A : C7) (x : R) : aeval x A.full=A.monicVal x := by
  rw [full,map_add,map_pow,aeval_X,realize,monicVal]

lemma C7.full_monic (P : C7) : P.full.Monic := by
  have hp : P.poly.natDegree < 7 := by unfold poly;compute_degree!
  exact monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hp))

lemma C7.full_deg (P : C7) : P.full.natDegree=7 := by
  unfold full poly
  compute_degree!

lemma ev_const (a : ℤ) (x : R) : (constant a).ev x=(a:R) := by simp [C7.ev,constant]
lemma ev_var (x : R) : variableX.ev x=x := by simp [C7.ev,variableX]

lemma ev_add (A B : C7) (x : R) : (A.add B).ev x=A.ev x+B.ev x := by
  unfold C7.add C7.ev
  push_cast
  ring

lemma ev_int (A : C7) (k : ℤ) (x : R) : (A.mulInt k).ev x=A.ev x*k := by
  unfold C7.mulInt C7.ev
  push_cast
  ring

lemma ev_raise {P : C7} (A : C7) {x : R} (h : P.monicVal x=0) :
    (raiseX P A).ev x=A.ev x*x := by
  unfold C7.monicVal C7.ev at h
  unfold raiseX C7.ev
  push_cast
  linear_combination -(A.c6:R)*h

lemma ev_times {P : C7} (A B : C7) {x : R} (h : P.monicVal x=0) :
    (times P A B).ev x=A.ev x*B.ev x := by
  simp only [times,ev_add,ev_raise _ h,ev_int]
  unfold C7.ev
  ring

lemma ev_power {P : C7} (A : C7) {x : R} (h : P.monicVal x=0) (n : ℕ) :
    (power P A n).ev x=A.ev x^n := by
  induction n with
  | zero => simp [power,ev_const]
  | succ n ih => rw [power,ev_times _ _ h,ih,pow_succ']

end Septic


namespace Septic
open Polynomial
open scoped Classical

/-- Integrality at the two extremes forces it at each intermediate exponent. -/
lemma middle {A x : ℝ} {n : ℕ} (hn : 0<n) (hA : IsIntegral ℤ A)
    (hB : IsIntegral ℤ (A*x^n)) {i : ℕ} (hi : i ≤ n) : IsIntegral ℤ (A*x^i) := by
  apply IsIntegral.of_pow hn
  have hh : (A*x^i)^n=(A*x^n)^i*A^(n-i) := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_right_comm,← pow_add,Nat.add_sub_of_le hi,
      Nat.mul_comm i n]
  rw [hh]
  exact (hB.pow _).mul (hA.pow _)

lemma inhomogeneous (A x : ℝ) (u v : ℤ) (n : ℕ)
    (h : ∀ i ≤ n, IsIntegral ℤ (A*x^i)) :
    IsIntegral ℤ (A*((u:ℝ)-v*x)^n) := by
  induction n generalizing A with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have ha := ih A (fun i hi => h i (hi.trans (Nat.le_succ n)))
    have hb := ih (A*x) (fun i hi => by
      rw [mul_assoc,← pow_succ']
      exact h _ (Nat.succ_le_succ hi))
    rw [show A*((u:ℝ)-v*x)^(n+1)=
        A*((u:ℝ)-v*x)^n*u-(A*x)*((u:ℝ)-v*x)^n*v by ring]
    exact (ha.mul (isIntegral_intCast u)).sub (hb.mul (isIntegral_intCast v))

lemma unit_pencil {A x : Tuple} (u v : ℤ) {n : ℕ} (hn : 0<n)
    (hA : ∀ i, IsIntegral ℤ (A i)) (hB : ∀ i, IsIntegral ℤ (A i*(x i)^n))
    (i : Id) : IsIntegral ℤ (A i*((u:ℝ)-v*x i)^n) :=
  inhomogeneous _ _ _ _ _ (fun _ hi => middle hn (hA i) (hB i) hi)

lemma volume_pencil {A x : Tuple} (u v a : ℤ) (n : ℕ)
    (hA : |∏ i, A i|=|(a:ℝ)|^n) (hx : (a:ℝ)*(∏ i, ((u:ℝ)-v*x i))=1) :
    |∏ i, (A i*((u:ℝ)-v*x i)^n)|=1 := by
  rw [Finset.prod_mul_distrib,Finset.prod_pow,abs_mul,hA,abs_pow,← mul_pow,← abs_mul,hx,abs_one,
    one_pow]

/-- The scaled roots of an integral binary form. -/
structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  g : ℤ
  h : ℤ
  k : ℤ
  deriving DecidableEq

def Form.eval (F : Form) (u v : ℤ) :=
  F.a*u^7+F.b*u^6*v+F.c*u^5*v^2+F.d*u^4*v^3+F.e*u^3*v^4+
  F.g*u^2*v^5+F.h*u*v^6+F.k*v^7

def Form.scale (F : Form) : ℤ[X] :=
  X^7+C F.b*X^6+C (F.a*F.c)*X^5+C (F.a^2*F.d)*X^4+
  C (F.a^3*F.e)*X^3+C (F.a^4*F.g)*X^2+C (F.a^5*F.h)*X+C (F.a^6*F.k)

def Form.base (F : Form) (r : Tuple) := fun i => r i/(F.a:ℝ)

lemma Form.monic (F : Form) : F.scale.Monic := by unfold Form.scale;monicity <;> decide
lemma Form.deg (F : Form) : F.scale.natDegree=7 := by unfold Form.scale;compute_degree!

set_option maxHeartbeats 1200000 in
lemma Form.scaled_eval (F : Form) (u v : ℤ) (hv : v≠0) :
    (v:ℝ)^7*aeval ((F.a:ℝ)*u/v) F.scale = (F.a:ℝ)^6*(F.eval u v:ℝ) := by
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  unfold Form.scale Form.eval
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C]
  simp
  field_simp

lemma Form.product (F : Form) {r : Tuple} (hr : Family F.scale r)
    (ha : F.a≠0) (u v : ℤ) (hv : v≠0) :
    (F.a:ℝ)*(∏ i, ((u:ℝ)-v*F.base r i))=(F.eval u v:ℝ) := by
  have ha' : (F.a:ℝ)≠0 := by exact_mod_cast ha
  have hv' : (v:ℝ)≠0 := by exact_mod_cast hv
  have he (i) : (F.a:ℝ)*((u:ℝ)-v*F.base r i)=v*((F.a:ℝ)*u/v-r i) := by
    unfold Form.base
    field_simp
  have hh : (∏ i, (F.a:ℝ)*((u:ℝ)-v*F.base r i))=∏ i, (v:ℝ)*((F.a:ℝ)*u/v-r i) :=
    Finset.prod_congr rfl fun i _ => he i
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,show Fintype.card Id=7 by simp [Id],← prod_linear hr,F.scaled_eval u v hv] at hh
  apply mul_left_cancel₀ (pow_ne_zero 6 ha')
  rw [← mul_assoc,← pow_succ]
  exact hh

end Septic


namespace Septic
open Polynomial

/-- An integer polynomial of degree at most six with a common denominator. -/
structure Fraction where
  num : C7
  den : ℤ

def Fraction.atRoot {K : Type} [Field K] (A : Fraction) (x : K) := A.num.ev x / A.den

def Fraction.values (A : Fraction) (r : Tuple) : Tuple := fun i => A.atRoot (r i)

/-- The residue of d^6 times H(N/d), where N is the numerator of A. -/
def sub6 (P H : C7) (A : Fraction) : C7 :=
  let d := A.den
  let t6 := constant H.c6
  let t5 := (times P A.num t6).add (constant (H.c5*d))
  let t4 := (times P A.num t5).add (constant (H.c4*d^2))
  let t3 := (times P A.num t4).add (constant (H.c3*d^3))
  let t2 := (times P A.num t3).add (constant (H.c2*d^4))
  let t1 := (times P A.num t2).add (constant (H.c1*d^5))
  (times P A.num t1).add (constant (H.c0*d^6))

def sub7 (P H : C7) (A : Fraction) : C7 :=
  (power P A.num 7).add ((sub6 P H A).mulInt A.den)

variable {P H : C7} {A B : Fraction} {r : Tuple}

lemma Fraction.mem (A : Fraction) (r : Tuple) (hd : A.den≠0) : A.values r ∈ represented r := by
  refine ⟨A.den,A.num.poly,hd,fun i => ?_⟩
  rw [C7.realize]
  change (A.den:ℝ)*(A.num.ev (r i)/A.den)=_
  rw [mul_div_cancel₀ _ (by exact_mod_cast hd : (A.den:ℝ)≠0)]

lemma Fraction.localAt {q : ℕ} [Fact q.Prime] (A : Fraction) (r : Tuple) (t : ZMod q)
    (hd : (A.den:ZMod q)≠0) : Compatible r t (A.values r) (A.atRoot t) := by
  have hn : A.den ≠ 0 := by intro h;apply hd;rw [h,Int.cast_zero]
  refine ⟨A.den,A.num.poly,hd,fun i => ?_,?_⟩
  · rw [C7.realize]
    change (A.den:ℝ)*(A.num.ev (r i)/A.den)=_
    rw [mul_div_cancel₀ _ (by exact_mod_cast hn : (A.den:ℝ)≠0)]
  rw [C7.realize,Fraction.atRoot,mul_div_cancel₀ _ hd]

set_option maxHeartbeats 1250000 in
lemma sub6_eval (H : C7) {x : ℝ} (h : P.monicVal x=0) (hd : A.den≠0) :
    (sub6 P H A).ev x=(A.den:ℝ)^6*H.ev (A.atRoot x) := by
  have hn : (A.den:ℝ)≠0 := by exact_mod_cast hd
  simp only [sub6,ev_times _ _ h,ev_add,ev_const,Fraction.atRoot,Int.cast_mul,Int.cast_pow]
  generalize A.num.ev x=y
  unfold C7.ev
  field_simp
  ring

lemma sub7_eval (H : C7) {x : ℝ} (h : P.monicVal x=0) (hd : A.den≠0) :
    (sub7 P H A).ev x=(A.den:ℝ)^7*H.monicVal (A.atRoot x) := by
  have hn : (A.den:ℝ)≠0 := by exact_mod_cast hd
  rw [sub7,ev_add,ev_power _ h,ev_int,sub6_eval H h hd,C7.monicVal,mul_add,
    Fraction.atRoot,div_pow,mul_div_cancel₀ _ (pow_ne_zero 7 hn)]
  ring

lemma annihilated {x : ℝ} (h : P.monicVal x=0) (hd : A.den≠0)
    (hc : sub7 P H A=constant 0) : H.monicVal (A.atRoot x)=0 := by
  have hh := sub7_eval H h hd
  rw [hc,ev_const,Int.cast_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left
    (pow_ne_zero 7 (by exact_mod_cast hd : (A.den:ℝ)≠0))

lemma C7.integral {x : ℝ} (h : H.monicVal x=0) : IsIntegral ℤ x := by
  refine ⟨H.full,H.full_monic,?_⟩
  change aeval x H.full=0
  rwa [C7.realize_full]

def scaledBack (A B : Fraction) : C7 := variableX.mulInt (A.den^6*B.den)

lemma back_value {x : ℝ} (h : P.monicVal x=0) (hd : A.den≠0) (hb : B.den≠0)
    (he : sub6 P B.num A=scaledBack A B) : B.atRoot (A.atRoot x)=x := by
  have hh := sub6_eval B.num h hd
  rw [he,scaledBack,ev_int,ev_var,Int.cast_mul,Int.cast_pow] at hh
  rw [Fraction.atRoot,div_eq_iff (by exact_mod_cast hb : (B.den:ℝ)≠0)]
  apply mul_left_cancel₀ (pow_ne_zero 6 (by exact_mod_cast hd : (A.den:ℝ)≠0))
  rw [← hh]
  ring

lemma norm_of_characteristic (hr : Family P.full r) (hd : A.den≠0)
    (hb : B.den≠0) (he : sub6 P B.num A=scaledBack A B)
    (hc : sub7 P H A=constant 0) :
    |∏ i, A.values r i|=|(H.c0:ℝ)| := by
  have roots (i) : P.monicVal (r i)=0 := by rw [← C7.realize_full];exact hr.root i
  have hfa : Family H.full (A.values r) := by
    refine ⟨H.full_monic,H.full_deg,?_,?_⟩
    · intro i j hij
      apply hr.inj
      exact (back_value (roots i) hd hb he).symm.trans
        ((congrArg B.atRoot hij).trans (back_value (roots j) hd hb he))
    intro i
    rw [C7.realize_full]
    exact annihilated (roots i) hd hc
  have ht := congrArg abs (prod_linear hfa 0)
  rw [C7.realize_full,Finset.abs_prod] at ht
  simp only [zero_sub,abs_neg] at ht
  rw [Finset.abs_prod,← ht]
  simp [C7.monicVal,C7.ev]

def highNumerator (P : C7) (A : Fraction) (n : ℕ) :=
  times P A.num (power P variableX n)

lemma high_value {x : ℝ} (h : P.monicVal x=0) (hd : A.den≠0) (hb : B.den≠0)
    {a : ℤ} (ha : a≠0) {n : ℕ}
    (he : (highNumerator P A n).mulInt B.den=B.num.mulInt (A.den*a^n)) :
    A.atRoot x*(x/a)^n=B.atRoot x := by
  have hm := congrArg (fun u : C7 => u.ev x) he
  rw [ev_int,highNumerator,ev_times _ _ h,ev_power _ h,ev_var,ev_int,
    Int.cast_mul,Int.cast_pow] at hm
  have ha' : (a:ℝ)≠0 := by exact_mod_cast ha
  have hb' : (B.den:ℝ)≠0 := by exact_mod_cast hb
  have hd' : (A.den:ℝ)≠0 := by exact_mod_cast hd
  rw [Fraction.atRoot,Fraction.atRoot,div_pow,div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hd' (pow_ne_zero n ha')) hb']
  exact hm

end Septic


namespace Septic
open Polynomial
open scoped Classical

def C7.action (H : C7) (u : Tuple) : Tuple := fun i => H.ev (u i)

def C7.rev (H : C7) : C7 := ⟨-H.c0*H.c1,-H.c0*H.c2,-H.c0*H.c3,-H.c0*H.c4,
    -H.c0*H.c5,-H.c0*H.c6,-H.c0⟩

lemma C7.reverse_eq {H : C7} {x : ℝ} (hx : H.monicVal x=0) (hc : H.c0^2=1) :
    x*H.rev.ev x=1 := by
  have h : (H.c0:ℝ)^2=1 := by exact_mod_cast hc
  unfold C7.monicVal C7.ev at hx
  unfold rev ev
  push_cast
  linear_combination h-(H.c0:ℝ)*hx

lemma C7.action_mem {A : Subring Tuple} {x : Tuple} (hx : x ∈ A) (H : C7) :
    H.action x ∈ A := by
  have he : H.action x=H.c0+H.c1*x+H.c2*x^2+H.c3*x^3+H.c4*x^4+H.c5*x^5+H.c6*x^6 := by
    ext i
    simp [action,ev]
  rw [he]
  exact A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem (A.add_mem
    (intCast_mem A _) (A.mul_mem (intCast_mem A _) hx))
    (A.mul_mem (intCast_mem A _) (A.pow_mem hx _)))
    (A.mul_mem (intCast_mem A _) (A.pow_mem hx _)))
    (A.mul_mem (intCast_mem A _) (A.pow_mem hx _)))
    (A.mul_mem (intCast_mem A _) (A.pow_mem hx _)))
    (A.mul_mem (intCast_mem A _) (A.pow_mem hx _))

lemma C7.eval_int {x : ℝ} (hx : IsIntegral ℤ x) (H : C7) :
    IsIntegral ℤ (H.ev x) := by
  unfold ev
  exact ((((((isIntegral_intCast _).add ((isIntegral_intCast _).mul hx)).add
    ((isIntegral_intCast _).mul (hx.pow 2))).add
    ((isIntegral_intCast _).mul (hx.pow 3))).add
    ((isIntegral_intCast _).mul (hx.pow 4))).add
    ((isIntegral_intCast _).mul (hx.pow 5))).add
    ((isIntegral_intCast _).mul (hx.pow 6))

variable {P H : C7} {r u : Tuple}

lemma norm_one (hr : Family P.full r) (hm : u ∈ represented r)
    (hu : ∀ i, H.monicVal (u i)=0) (hc : H.c0^2=1) :
    |∏ i, u i|=1 := by
  have hint (i) := C7.integral (hu i)
  obtain ⟨w,hw⟩ := integral_product hr u hm hint
  obtain ⟨z,hz⟩ := integral_product hr (H.rev.action u) (C7.action_mem hm _)
    (fun i => C7.eval_int (hint i) H.rev)
  have hp : ∏ i, (u i*H.rev.action u i)=1 :=
    Finset.prod_eq_one (fun i _ => C7.reverse_eq (hu i) hc)
  rw [Finset.prod_mul_distrib,hw,hz] at hp
  have he : w*z=1 := by exact_mod_cast hp
  rw [hw]
  exact_mod_cast (Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one ⟨z,he.symm⟩))

def Form.coeffs (F : Form) : C7 :=
  ⟨F.a^6*F.k,F.a^5*F.h,F.a^4*F.g,F.a^3*F.e,F.a^2*F.d,F.a*F.c,F.b⟩

lemma Form.coeffs_full (F : Form) : F.coeffs.full=F.scale := by
  unfold C7.full C7.poly Form.coeffs Form.scale
  ring

lemma Form.base_mem (F : Form) (ha : F.a≠0) (r : Tuple) : F.base r ∈ represented r := by
  refine ⟨F.a,X,ha,fun i => ?_⟩
  rw [aeval_X]
  exact mul_div_cancel₀ _ (by exact_mod_cast ha : (F.a:ℝ)≠0)

lemma Form.base_local {q : ℕ} [Fact q.Prime] (F : Form) (ha : (F.a:ZMod q)≠0)
    (r : Tuple) (t : ZMod q) : Compatible r t (F.base r) (t/F.a) := by
  have ha' : F.a≠0 := by intro e;apply ha;rw [e,Int.cast_zero]
  refine ⟨F.a,X,ha,fun i => ?_,?_⟩
  · rw [aeval_X]
    exact mul_div_cancel₀ _ (by exact_mod_cast ha' : (F.a:ℝ)≠0)
  rw [aeval_X,mul_div_cancel₀ _ ha]

end Septic



namespace Septic
open Polynomial

structure Packet where
  F : Form
  n : ℕ
  A : Fraction
  U : Fin 6 → Fraction

/-- These identities alone certify the algebraic input. The auxiliary values need not
    generate the full unit group, and n need not be the order of an ideal class. -/
def Sound (D : Packet) (B C : Fraction) (H J : C7) (G : Fin 6 → C7) : Prop :=
  D.F.a≠0 ∧ 0<D.n ∧ D.A.den≠0 ∧ B.den≠0 ∧ C.den≠0 ∧
  sub6 D.F.coeffs B.num D.A=scaledBack D.A B ∧
  sub7 D.F.coeffs H D.A=constant 0 ∧ |H.c0|=|D.F.a|^D.n ∧
  (highNumerator D.F.coeffs D.A D.n).mulInt C.den=C.num.mulInt (D.A.den*D.F.a^D.n) ∧
  sub7 D.F.coeffs J C=constant 0 ∧
  ∀ j, (D.U j).den≠0 ∧ sub7 D.F.coeffs (G j) (D.U j)=constant 0 ∧ (G j).c0^2=1

def Packet.columns (D : Packet) (r : Tuple) (u v : ℤ) : Columns :=
  Fin.snoc (α:=fun _ => Tuple) (fun j => (D.U j).values r)
    (D.A.values r*((u:Tuple)-v*D.F.base r)^D.n)

variable {D : Packet} {B C : Fraction} {H J : C7} {G : Fin 6 → C7} {r : Tuple}

lemma Sound.data (h : Sound D B C H J G) (hr : Family D.F.coeffs.full r)
    (u v : ℤ) (hv : v≠0) (he : D.F.eval u v=1) :
    Data (D.columns r u v) := by
  obtain ⟨ha,hn,hd,hb,hc,hback,hi,hN,hx,hj,hU⟩ := h
  have roots (i) : D.F.coeffs.monicVal (r i)=0 := by rw [← C7.realize_full];exact hr.root i
  have hint (i) : IsIntegral ℤ (D.A.values r i) :=
    C7.integral (annihilated (roots i) hd hi)
  have htop (i) : IsIntegral ℤ (D.A.values r i*(D.F.base r i)^D.n) := by
    change IsIntegral ℤ (D.A.atRoot (r i)*(r i/D.F.a)^D.n)
    rw [high_value (roots i) hd hc ha hx]
    exact C7.integral (annihilated (roots i) hc hj)
  have hvol : |∏ i, D.A.values r i|=|(D.F.a:ℝ)|^D.n := by
    rw [norm_of_characteristic hr hd hb hback hi]
    exact_mod_cast hN
  have hprod : (D.F.a:ℝ)*(∏ i, ((u:ℝ)-v*D.F.base r i))=1 := by
    have hs := hr
    rw [Form.coeffs_full] at hs
    rw [D.F.product hs ha u v hv,he,Int.cast_one]
  have unitRoot (j i) : (G j).monicVal ((D.U j).values r i)=0 :=
    annihilated (roots i) (hU j).1 (hU j).2.1
  apply make_data hr
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Packet.columns,Fin.snoc_last]
      let L := represented r
      exact L.mul_mem (D.A.mem r hd) (L.pow_mem (L.sub_mem (intCast_mem L u)
        (L.mul_mem (intCast_mem L v) (D.F.base_mem ha r))) _)
    rw [Packet.columns,Fin.snoc_castSucc]
    exact (D.U k).mem r (hU k).1
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Packet.columns,Fin.snoc_last]
      intro i
      simpa only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.intCast_apply] using
        unit_pencil u v hn hint htop i
    rw [Packet.columns,Fin.snoc_castSucc]
    exact fun i => C7.integral (unitRoot k i)
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Packet.columns,Fin.snoc_last]
    simpa only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.intCast_apply] using
      volume_pencil u v D.F.a D.n hvol hprod
  rw [Packet.columns,Fin.snoc_castSucc]
  exact norm_one hr ((D.U k).mem r (hU k).1) (unitRoot k) (hU k).2.2

end Septic



namespace Septic
open Polynomial
open scoped Classical

def magnify (P : C7) (n : ℤ) : ℤ :=
  let d : ℤ := 1000000000
  n^7+P.c6*n^6*d+P.c5*n^5*d^2+P.c4*n^4*d^3+P.c3*n^3*d^4+
    P.c2*n^2*d^5+P.c1*n*d^6+P.c0*d^7

def edge (n : ℤ) := (n:ℝ)/1000000000

lemma magnify_eval (P : C7) (n : ℤ) :
    (magnify P n:ℝ)=(1000000000:ℝ)^7 * aeval (edge n) P.full := by
  rw [C7.realize_full]
  unfold magnify C7.monicVal C7.ev edge
  push_cast
  ring

lemma one_root (P : C7) (n : ℤ) (h : magnify P n * magnify P (n+1) < 0) :
    ∃ x ∈ Ioo (edge n) (edge (n+1)), aeval x P.full=0 := by
  have hs : edge n ≤ edge (n+1) := by unfold edge;push_cast;linarith
  have h' : (magnify P n:ℝ) * magnify P (n+1)<0 := by exact_mod_cast h
  rw [magnify_eval,magnify_eval] at h'
  have hc : Continuous (fun x : ℝ => aeval x P.full) := P.full.continuous_aeval
  rcases (mul_neg_iff.mp h') with ⟨hp,hq⟩|⟨hp,hq⟩
  · apply intermediate_value_Ioo' hs hc.continuousOn
    exact ⟨neg_of_mul_neg_right hq (by positivity),pos_of_mul_pos_right hp (by positivity)⟩
  apply intermediate_value_Ioo hs hc.continuousOn
  exact ⟨neg_of_mul_neg_right hp (by positivity),pos_of_mul_pos_right hq (by positivity)⟩

def Brackets (P : C7) (b : Id → ℤ) : Prop :=
  (∀ i, magnify P (b i)*magnify P (b i+1)<0) ∧ ∀ i j, i<j → b i<b j

lemma roots_exist {P : C7} {b : Id → ℤ} (hc : Brackets P b) : ∃ r, Family P.full r := by
  choose r hr hz using fun i => one_root P (b i) (hc.1 i)
  have hs : StrictMono r := by
    intro i j hij
    have hh : b i+1 ≤ b j := by have := hc.2 i j hij;omega
    have he : edge (b i+1) ≤ edge (b j) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hh) (by norm_num)
    exact (hr i).2.trans (he.trans_lt (hr j).1)
  exact ⟨r,P.full_monic,P.full_deg,hs.injective,hz⟩

end Septic



namespace Septic
open Polynomial
open scoped Classical

/-- Evaluation data at seven roots in a single prime field. The witnesses are
    checked by cross multiplication before they are used. -/
structure Chart where
  t : Id → ℕ
  slope : Id → ℕ
  first : Id → ℕ
  unitVal : Fin 6 → Id → ℕ
  zeta : ℕ
  w : Selector

def Fraction.matches (A : Fraction) (q t x : ℕ) : Prop :=
  (A.den:ZMod q)≠0 ∧ (A.den:ZMod q)*(x:ZMod q)=A.num.ev (t:ZMod q)

def Accurate (D : Packet) (q : ℕ) (T : Chart) : Prop :=
  (D.F.a:ZMod q)≠0 ∧ ∀ i,
   D.F.coeffs.monicVal (T.t i:ZMod q)=0 ∧
   (D.F.a:ZMod q)*(T.slope i:ZMod q)=(T.t i:ZMod q) ∧
   D.A.matches q (T.t i) (T.first i) ∧
   ∀ j, (D.U j).matches q (T.t i) (T.unitVal j i)

def Chart.sample (T : Chart) (q n : ℕ) (u v : ℤ) : Samples q :=
  fun i => Fin.snoc (α:=fun _ => ZMod q) (fun j => (T.unitVal j i:ZMod q))
    ((T.first i:ZMod q)*((u:ZMod q)-(v:ZMod q)*T.slope i)^n)

variable {D : Packet} {T : Chart} {q p : ℕ} [Fact q.Prime]

lemma Fraction.matches_compat {A : Fraction} {t x : ℕ} (ha : A.matches q t x) (r : Tuple) :
    Compatible r (t:ZMod q) (A.values r) (x:ZMod q) := by
  have he : A.atRoot (t:ZMod q)=(x:ZMod q) := by
    rw [Fraction.atRoot,← ha.2,mul_div_cancel_left₀ _ ha.1]
  rw [← he]
  exact A.localAt _ _ ha.1

lemma Accurate.compatible (h : Accurate D q T) (r : Tuple) (u v : ℤ) (i j : Id) :
    Compatible r (T.t i:ZMod q) (D.columns r u v j) (T.sample q D.n u v i j) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Chart.sample,Packet.columns,Fin.snoc_last,Fin.snoc_last]
    have he : (T.t i:ZMod q)/D.F.a=(T.slope i:ZMod q) := by
      rw [← (h.2 i).2.1,mul_div_cancel_left₀ _ h.1]
    have hb := D.F.base_local h.1 r (T.t i:ZMod q)
    rw [he] at hb
    exact (Fraction.matches_compat (h.2 i).2.2.1 r).mul
      (((Compatible.integer _ _ u).sub ((Compatible.integer _ _ v).mul hb)).pow _)
  rw [Chart.sample,Packet.columns,Fin.snoc_castSucc,Fin.snoc_castSucc]
  exact Fraction.matches_compat ((h.2 i).2.2.2 k) r

lemma Accurate.root (h : Accurate D q T) (i) :
    aeval (T.t i:ZMod q) D.F.coeffs.full=0 := by
  rw [C7.realize_full]
  exact (h.2 i).1

def Form.atField (F : Form) (q : ℕ) (u v : ZMod q) :=
  F.a*u^7+F.b*u^6*v+F.c*u^5*v^2+F.d*u^4*v^3+F.e*u^3*v^4+
    F.g*u^2*v^5+F.h*u*v^6+F.k*v^7

omit [Fact q.Prime] in
lemma Form.mod_one (F : Form) (q : ℕ) {u v : ℤ} (he : F.eval u v=1) :
    F.atField q u v=1 := by
  simpa only [Form.eval,Form.atField,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one] using
    congrArg (fun z : ℤ => (z:ZMod q)) he

lemma Form.homog (F : Form) (q : ℕ) (a b c : ZMod q) :
    F.atField q (a*c) (b*c)=F.atField q a b*c^7 := by
  unfold Form.atField
  ring

def xx (q s : ℕ) := if s=q then 1 else s
def yy (q s : ℕ) : ℕ := if s=q then 0 else 1

lemma projective (F : Form) (u v : ℤ) (he : F.eval u v=1) :
    ∃ (s : ℕ) (c : ZMod q), s<q+1 ∧ c≠0 ∧
    (u:ZMod q)=xx q s*c ∧ (v:ZMod q)=yy q s*c ∧
    F.atField q (xx q s) (yy q s)*c^7=1 := by
  have hh := F.mod_one q he
  by_cases hv : (v:ZMod q)=0
  · have hu : (u:ZMod q)≠0 := by
      intro hz
      simp [Form.atField,hv,hz] at hh
    refine ⟨q,(u:ZMod q),by omega,hu,by simp [xx],by simp [yy,hv],?_⟩
    rw [← F.homog]
    simpa [xx,yy,hv] using hh
  let s := (u:ZMod q)/v
  have hx : (u:ZMod q)=xx q s.val*(v:ZMod q) := by
    simp only [xx,if_neg (ZMod.val_lt s).ne,ZMod.natCast_zmod_val,s,div_mul_cancel₀ _ hv]
  have hy : (v:ZMod q)=yy q s.val*(v:ZMod q) := by simp [yy,(ZMod.val_lt s).ne]
  refine ⟨s.val,v,(ZMod.val_lt s).trans (Nat.lt_succ_self q),hv,hx,hy,?_⟩
  rw [← F.homog,← hx,← hy]
  exact hh

end Septic



namespace Septic

variable {p q e : ℕ} [Fact p.Prime] [Fact q.Prime]

lemma power_choice {ζ c : ZMod q} (hz : ζ^p=1) (hn : ζ≠1)
    (hc : c≠0) (he : e*p=q-1) : ∃ k<p, ζ^k=c^e := by
  have ht : IsPrimitiveRoot ζ p := by
    have ho : orderOf ζ=p := orderOf_eq_prime hz hn
    exact ho ▸ IsPrimitiveRoot.orderOf ζ
  apply ht.eq_pow_of_pow_eq_one
  rw [← pow_mul,he,ZMod.pow_card_sub_one_eq_one hc]

lemma scale_test {f c z : ZMod q} (hh : f*c^7=1)
    (hz : z=c^e) (hc : c≠0) :
    (7 ∣ q-1 → f^((q-1)/7)=1) ∧
    (if 7 ∣ e then f^(e/7)*z=1 else f^e*z^7=1) := by
  constructor
  · intro h
    have ht := congrArg (fun x => x^((q-1)/7)) hh
    rwa [mul_pow,← pow_mul,Nat.mul_div_cancel' h,ZMod.pow_card_sub_one_eq_one hc,
       mul_one,one_pow] at ht
  rw [hz]
  split
  · next h =>
      have ht := congrArg (fun x => x^(e/7)) hh
      rwa [mul_pow,← pow_mul,Nat.mul_div_cancel' h,one_pow] at ht
  rw [← pow_mul,Nat.mul_comm e,pow_mul,← mul_pow,hh,one_pow]

lemma scaled_column {u v : ℤ} {a b c s B z : ZMod q}
    (hu : (u:ZMod q)=a*c) (hv : (v:ZMod q)=b*c)
    (hz : z=c^e) (n : ℕ) :
    (B*((u:ZMod q)-v*s)^n)^e=(B*(a-b*s)^n)^e*z^n := by
  rw [hu,hv,hz,show a*c-b*c*s=(a-b*s)*c by ring]
  simp only [mul_pow,← pow_mul,mul_assoc,Nat.mul_comm n e]

end Septic


namespace Septic

def prod7 (a : Id → ℕ) :=
  a 0*a 1*a 2*a 3*a 4*a 5*a 6

def weighted (q : ℕ) (w x : Id → ℕ) :=
  prod7 (fun i => x i ^ w i) % q

def partPower (q e x : ℕ) := x^e%q

def Chart.Sel (T : Chart) (b : ℕ) : Selector := fun k i => b*T.w k i

def Chart.known (T : Chart) (q e : ℕ) (j : Fin 6) : Id → ℕ :=
  fun i => partPower q e (T.unitVal j i)

def Distinguishes (T : Chart) (q e : ℕ) : Prop :=
  ∀ k j : Fin 6, weighted q (T.w k) (T.known q e j)=if j=k then T.zeta else 1

lemma prod7_cast (q : ℕ) (x : Id → ℕ) :
    (prod7 x : ZMod q)=∏ i, (x i:ZMod q) := by
  simp only [prod7,Nat.cast_mul,Id,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,mul_assoc]
  rfl

lemma weighted_cast (q : ℕ) (w x : Id → ℕ) :
    (weighted q w x:ZMod q)=∏ i, (x i:ZMod q)^w i := by
  rw [weighted,ZMod.natCast_mod,prod7_cast]
  simp only [Nat.cast_pow]

lemma part_cast (q e x : ℕ) : (partPower q e x:ZMod q)=(x:ZMod q)^e := by
  rw [partPower,ZMod.natCast_mod,Nat.cast_pow]

variable {q p e b : ℕ} {T : Chart}

lemma character_value {M : Samples q} {x : Id → ℕ} (k : Fin 6) (j : Id)
    (he : 2*b=e) (h : ∀ i, (x i:ZMod q)=(M i j)^e) :
    character M (T.Sel b k) j=(weighted q (T.w k) x:ZMod q) := by
  rw [character,weighted_cast]
  apply Finset.prod_congr rfl
  intro i _
  rw [h,← pow_mul,Chart.Sel,← Nat.mul_assoc,he]

lemma Distinguishes.valid (hc : Distinguishes T q e) (he : 2*b=e)
    (u v : ℤ) (n : ℕ) (k j : Fin 6) :
    character (T.sample q n u v) (T.Sel b k) j.castSucc=
       if j=k then (T.zeta:ZMod q) else 1 := by
  rw [character_value (x:=T.known q e j) k j.castSucc he, hc k j]
  · split <;> simp
  intro i
  rw [Chart.known,part_cast,Chart.sample,Fin.snoc_castSucc]

def valued (q : ℕ) (a : ℤ) := (a%q).toNat

lemma valued_cast [Fact q.Prime] (a : ℤ) : (valued q a:ZMod q)=(a:ZMod q) := by
  have h : (0:ℤ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  unfold valued
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne'),ZMod.intCast_mod]

def formRep (F : Form) (q s : ℕ) := valued q (F.eval (xx q s) (yy q s))

lemma formRep_cast [Fact q.Prime] (F : Form) (s : ℕ) :
    (formRep F q s:ZMod q)=F.atField q (xx q s) (yy q s) := by
  rw [formRep,valued_cast]
  simp only [Form.eval,Form.atField,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

end Septic



namespace Septic

def passes (q e f z : ℕ) : Bool :=
  ((!(decide (7 ∣ q-1))) || (f^((q-1)/7)%q == 1)) &&
  (if 7 ∣ e then (f^(e/7)*z)%q == 1 else (f^e*z^7)%q == 1)

def Chart.guess (T : Chart) (q e n s z : ℕ) (i : Id) :=
  let d := valued q ((xx q s:ℤ)-(yy q s:ℤ)*T.slope i)
  let a := (T.first i*d^n)%q
  (partPower q e a*z^n)%q

def coordinate (q p ζ v : ℕ) : ℕ :=
  ((List.range p).find? (fun k => ζ^k%q == v)).getD p

def labelOf (q p : ℕ) (T : Chart) (x : Id → ℕ) (k : Fin 6) :=
  coordinate q p T.zeta (weighted q (T.w k) x)

def agrees (q p : ℕ) (T : Chart) (x : Id → ℕ) (d : Fin 6 → ℕ) :=
  decide (∀ k, d k<p ∧ T.zeta^(d k)%q=weighted q (T.w k) x)

def toLabel (p : ℕ) (d : Fin 6 → ℕ) : Label p := fun k => d k

variable {p q e b s z n : ℕ} [Fact p.Prime] [Fact q.Prime]

lemma remainder_one {v : ℕ} (h : (v:ZMod q)=1) : v%q=1 := by
  have hh := congrArg ZMod.val h
  rwa [ZMod.val_natCast,ZMod.val_one'' (Fact.out : q.Prime).ne_one] at hh

lemma passes_ok {f : ℕ} {c : ZMod q} (he : (f:ZMod q)*c^7=1)
    (hz : (z:ZMod q)=c^e) (hc : c≠0) : passes q e f z=true := by
  obtain ⟨h₁,h₂⟩ := scale_test he hz hc
  rw [passes,Bool.and_eq_true]
  constructor
  · by_cases h : 7 ∣ q-1
    · have hh : f^((q-1)/7)%q=1 := remainder_one (by rw [Nat.cast_pow];exact h₁ h)
      simp [hh]
    simp [h]
  split at h₂
  · next h =>
      rw [if_pos h,beq_iff_eq]
      apply remainder_one
      rwa [Nat.cast_mul,Nat.cast_pow]
  next h =>
    rw [if_neg h,beq_iff_eq]
    apply remainder_one
    rwa [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

lemma guess_ok {c : ZMod q} {u v : ℤ}
    (hu : (u:ZMod q)=xx q s*c) (hv : (v:ZMod q)=yy q s*c)
    (hz : (z:ZMod q)=c^e) (T : Chart) (i : Id) :
    (T.guess q e n s z i:ZMod q)=(T.sample q n u v i (Fin.last 6))^e := by
  rw [Chart.sample,Fin.snoc_last,scaled_column hu hv hz]
  simp only [Chart.guess,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,part_cast,valued_cast,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]

omit [Fact p.Prime] in
lemma agrees_ok (T : Chart) {M : Samples q} {x : Id → ℕ} {d : Fin 6 → ℕ}
    (he : 2*b=e) (hx : ∀ i, (x i:ZMod q)=(M i (Fin.last 6))^e)
    (hs : agrees q p T x d=true) (k : Fin 6) :
    character M (T.Sel b k) (Fin.last 6)=(T.zeta:ZMod q)^((toLabel p d) k).val := by
  unfold agrees at hs
  have hh := of_decide_eq_true hs k
  rw [character_value k (Fin.last 6) he hx,toLabel,ZMod.val_natCast_of_lt hh.1,
    ← hh.2,ZMod.natCast_mod,Nat.cast_pow]

end Septic


namespace Septic

/-- For p coprime to seven, a projective direction determines the character
    of its scale. These two cases cover all such p used below. -/
def factor7 (p : ℕ) : ℕ := if p=5 then 2 else if p=17 then 12 else 0

def chosenScale (q p e f : ℕ) := partPower q (factor7 p) (partPower q e f)

def rowWeight (w : Id → ℕ) := w 0+w 1+w 2+w 3+w 4+w 5+w 6

def shifted (p n l : ℕ) (T : Chart) (d : Fin 6 → ℕ) (j : Fin 6) :=
  (d j+l*n*rowWeight (T.w j))%p

variable {q p e n s l : ℕ}

lemma choosable (hp : factor7 p≠0) : p ∣ 7*factor7 p+1 := by
  by_cases h : p=5
  · subst p;decide
  by_cases h' : p=17
  · subst p;decide
  simp [factor7,h,h'] at hp

lemma chosenScale_ok [Fact q.Prime] {c : ZMod q} {f : ℕ} (hc : c≠0)
    (hh : (f:ZMod q)*c^7=1) (he : e*p=q-1) (hp : factor7 p≠0) :
    (chosenScale q p e f:ZMod q)=c^e := by
  have h : (c^7)^(e*factor7 p)*c^e=1 := by
    rw [← pow_mul,← pow_add]
    obtain ⟨v,hv⟩ := choosable hp
    rw [show 7*(e*factor7 p)+e=(q-1)*v by
        rw [← he,mul_assoc,hv.symm];ring,pow_mul,ZMod.pow_card_sub_one_eq_one hc,one_pow]
  apply mul_right_cancel₀ (pow_ne_zero (e*factor7 p) (pow_ne_zero 7 hc))
  rw [chosenScale,part_cast,part_cast,← pow_mul,← mul_pow,hh,one_pow,
      mul_comm (c^e),h]

lemma weighted_shift {x y : Id → ℕ} (w : Id → ℕ)
    {a : ZMod q} (h : ∀ i, (y i:ZMod q)=(x i:ZMod q)*a) :
    (weighted q w y:ZMod q)=(weighted q w x:ZMod q)*a^rowWeight w := by
  rw [weighted_cast,weighted_cast]
  simp only [h,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [rowWeight,Fin.sum_univ_seven]

lemma scale_split [Fact q.Prime] (T : Chart) (i : Id) :
    (T.guess q e n s (partPower q l T.zeta) i:ZMod q)=
      (T.guess q e n s 1 i:ZMod q)*((T.zeta:ZMod q)^l)^n := by
  simp only [Chart.guess,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,part_cast,
    one_pow,mul_one]

lemma shift_ok [Fact q.Prime] (T : Chart) {d : Fin 6 → ℕ}
    (hz : (T.zeta:ZMod q)^p=1) (h : agrees q p T (T.guess q e n s 1) d=true)
    (j : Fin 6) :
    (weighted q (T.w j) (T.guess q e n s (partPower q l T.zeta)):ZMod q)=
        (T.zeta:ZMod q)^(shifted p n l T d j) := by
  have hh := (of_decide_eq_true h j).2
  rw [weighted_shift (T.w j) (x:=T.guess q e n s 1) (scale_split T),← hh,
    ZMod.natCast_mod,Nat.cast_pow,← pow_mul,← pow_mul,← pow_add]
  apply pow_eq_pow_of_modEq _ hz
  rw [shifted,Nat.mul_assoc l n]
  exact (Nat.mod_modEq _ _).symm

end Septic


namespace Septic
open scoped Classical

/-- Collisions cannot cause an exclusion. Every surviving label must pass through
    the same six digits and therefore has the same key for every chart. -/
def key (p m : ℕ) (d : Fin 6 → ℕ) :=
  (d 0+p*(d 1+p*(d 2+p*(d 3+p*(d 4+p*d 5)))))%m

abbrev Gate := ℕ → Bool

def allow : Gate := fun _ => true
def noneLeft : Gate := fun _ => false
def mask (w : ℕ) : Gate := fun k => w.testBit k

def acceptHere (q p m : ℕ) (T : Chart) (x : Id → ℕ) (f g : Gate) : Bool :=
  let d := labelOf q p T x
  agrees q p T x d && (!f (key p m d) || g (key p m d))


def scanDirection (D : Packet) (p m q e : ℕ) (T : Chart) (f g : Gate) (s : ℕ) :=
  let v := formRep D.F q s
  if factor7 p=0 then
    let pass := fun l => passes q e v (partPower q l T.zeta)
    let x := T.guess q e D.n s 1
    let d := labelOf q p T x
    if (List.range p).any pass then
      agrees q p T x d &&
      (List.range p).all fun l =>
        if pass l then
          let k := key p m (shifted p D.n l T d)
          (!f k || g k)
        else true
    else true
  else
    let c := chosenScale q p e v
    if passes q e v c then acceptHere q p m T (T.guess q e D.n s c) f g
    else true

def inspectAll (D : Packet) (p m q e : ℕ) (T : Chart) (f g : Gate) :=
  (List.range (q+1)).all (scanDirection D p m q e T f g)

def Test (D : Packet) (p m q b : ℕ) (T : Chart) (f g : Gate) : Prop :=
  2*b*p=q-1 ∧ (T.zeta:ZMod q)^p=1 ∧ (T.zeta:ZMod q)≠1 ∧
    Accurate D q T ∧ Distinguishes T q (2*b) ∧ inspectAll D p m q (2*b) T f g=true

def Necessary (S : Columns) (p m : ℕ) (f : Gate) : Prop :=
  ∀ z : Label p, Imposes S z → f (key p m (fun k => (z k).val))=true

variable {D : Packet} {q p m b : ℕ} {r : Tuple} {T : Chart} {f g : Gate}

lemma key_eq {d : Fin 6 → ℕ} (hs : ∀ j, d j < p) :
    key p m (fun j => (toLabel p d j).val)=key p m d := by
  have hh : (fun j => (toLabel p d j).val)=d := by
    ext j
    exact ZMod.val_natCast_of_lt (hs j)
  rw [hh]


lemma scan_ok [Fact q.Prime] [Fact p.Prime] {u v : ℤ} {s : ℕ} {c : ZMod q}
    (hE : 2*b*p=q-1) (hz : (T.zeta:ZMod q)^p=1) (hnz : (T.zeta:ZMod q)≠1)
    (hc : c≠0) (hu : (u:ZMod q)=xx q s*c) (hv : (v:ZMod q)=yy q s*c)
    (hval : D.F.atField q (xx q s) (yy q s)*c^7=1)
    (hs : scanDirection D p m q (2*b) T f g s=true) :
    ∃ d : Fin 6 → ℕ, (∀ j, d j<p) ∧
      (∀ k, character (T.sample q D.n u v) (T.Sel b k) (Fin.last 6)=
        (T.zeta:ZMod q)^(toLabel p d k).val) ∧
      (!f (key p m d) || g (key p m d))=true := by
  have he : (formRep D.F q s:ZMod q)*c^7=1 := by rw [formRep_cast];exact hval
  simp only [scanDirection] at hs
  by_cases hp : factor7 p=0
  · obtain ⟨l,hl,hlv⟩ := power_choice hz hnz hc hE
    let pass := fun j => passes q (2*b) (formRep D.F q s) (partPower q j T.zeta)
    have hy : (partPower q l T.zeta:ZMod q)=c^(2*b) := (part_cast _ _ _).trans hlv
    have hpass : pass l=true := passes_ok he hy hc
    have hm := List.mem_range.mpr hl
    have ha : (List.range p).any pass=true := List.any_eq_true.mpr ⟨l,hm,hpass⟩
    rw [if_pos hp,if_pos ha,Bool.and_eq_true] at hs
    let x := T.guess q (2*b) D.n s 1
    let d := labelOf q p T x
    have hx : agrees q p T x d=true := hs.1
    have hw := List.all_eq_true.mp hs.2 l hm
    rw [if_pos hpass] at hw
    let z := shifted p D.n l T d
    have hlt (j) : z j<p := Nat.mod_lt _ (Fact.out : p.Prime).pos
    refine ⟨z,hlt,fun j => ?_,hw⟩
    rw [character_value (x:=T.guess q (2*b) D.n s (partPower q l T.zeta))
        j (Fin.last 6) rfl (guess_ok hu hv hy T),toLabel,ZMod.val_natCast_of_lt (hlt j)]
    exact shift_ok T hz hx j
  let y := chosenScale q p (2*b) (formRep D.F q s)
  have hy : (y:ZMod q)=c^(2*b) := chosenScale_ok hc he hE hp
  have hh := passes_ok he hy hc
  rw [if_neg hp,if_pos hh,acceptHere,Bool.and_eq_true] at hs
  let x := T.guess q (2*b) D.n s y
  let d := labelOf q p T x
  have hd : agrees q p T x d=true := hs.1
  exact ⟨d,fun j => (of_decide_eq_true hd j).1,agrees_ok T rfl (guess_ok hu hv hy T) hd,hs.2⟩

lemma Test.label [Fact q.Prime] [Fact p.Prime] {u v : ℤ} (h : Test D p m q b T f g)
    (hr : Family D.F.coeffs.full r) (he : D.F.eval u v=1)
    (hn : Necessary (D.columns r u v) p m f) :
    ∃ z : Label p, Imposes (D.columns r u v) z ∧ g (key p m (fun k => (z k).val))=true := by
  obtain ⟨hE,hz,hnz,ha,hw,hc⟩ := h
  obtain ⟨s,c,hs,hnc,hu,hv,hval⟩ := projective (q:=q) D.F u v he
  obtain ⟨d,hs₁,hc',h₂⟩ := scan_ok hE hz hnz hnc hu hv hval
    (List.all_eq_true.mp hc s (List.mem_range.mpr hs))
  have hi : Imposes (D.columns r u v) (toLabel p d) := by
    exact impose hr (fun i => (T.t i:ZMod q)) ha.root (T.sample q D.n u v)
      (ha.compatible r u v) _ hz hnz (T.Sel b) (toLabel p d)
      (hw.valid rfl u v D.n) hc'
  have h₃ := hn (toLabel p d) hi
  rw [key_eq hs₁] at h₃
  refine ⟨_,hi,?_⟩
  rw [key_eq hs₁]
  simpa only [h₃,Bool.not_true,Bool.false_or] using h₂

lemma Test.next [Fact q.Prime] [Fact p.Prime] {u v : ℤ} (h : Test D p m q b T f g)
    (hr : Family D.F.coeffs.full r) (he : D.F.eval u v=1)
    (hs : Data (D.columns r u v)) (hn : Necessary (D.columns r u v) p m f) :
    Necessary (D.columns r u v) p m g := by
  obtain ⟨z,hz,hg⟩ := h.label hr he hn
  intro w hw
  rw [label_unique hs hw hz]
  exact hg

lemma Test.last [Fact q.Prime] [Fact p.Prime] {u v : ℤ} (h : Test D p m q b T f noneLeft)
    (hr : Family D.F.coeffs.full r) (he : D.F.eval u v=1)
    (hn : Necessary (D.columns r u v) p m f) : False := by
  obtain ⟨_,_,hh⟩ := h.label hr he hn
  exact Bool.false_ne_true hh

lemma axis {F : Form} (ha : 1 < |F.a|) {u v : ℤ} (he : F.eval u v=1) : v≠0 := by
  rintro rfl
  have h₀ : F.a*u^7=1 := by simpa [Form.eval] using he
  have hh := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one (show F.a ∣ 1 from ⟨u^7,h₀.symm⟩))
  rw [hh] at ha
  exact (lt_irrefl _ ha)

end Septic


namespace Septic

/-- Original evaluation in the quadratic ring. -/
def Row (d c b : ℕ) (x y : ℤ) : Prop :=
  let D := -(2*(d:ℤ))
  let δ : Zsqrtd D := ⟨x,y⟩
  ∀ u v : ℤ, (star δ * (⟨(c:ℤ)*u+b*v,v⟩ : Zsqrtd D)^7).re ≠ δ.norm

def expand (D c b x y : ℤ) : Form :=
  let δ : Zsqrtd D := ⟨x,y⟩
  let β : Zsqrtd D := ⟨b,1⟩
  let w := fun j : ℕ => (star δ * β^j).re
  ⟨c^7*x, 7*c^6*w 1, 21*c^5*w 2, 35*c^4*w 3,
    35*c^3*w 4, 21*c^2*w 5, 7*c*w 6, w 7⟩

def Form.byFactor (F : Form) (a : ℤ) : Form :=
  ⟨a*F.a,a*F.b,a*F.c,a*F.d,a*F.e,a*F.g,a*F.h,a*F.k⟩

lemma Form.factor (F : Form) (a u v : ℤ) :
    (F.byFactor a).eval u v=a*F.eval u v := by
  unfold byFactor eval
  ring

set_option maxHeartbeats 4800000 in
lemma expand_eq (D c b x y u v : ℤ) :
    (star (⟨x,y⟩ : Zsqrtd D)*(⟨c*u+b*v,v⟩ : Zsqrtd D)^7).re =
    (expand D c b x y).eval u v := by
  simp only [expand,Form.eval,pow_succ,pow_zero,
    Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.star_mk,mul_one,one_mul]
  ring

def Fits (d c b : ℕ) (x y : ℤ) (F : Form) : Prop :=
  let D := -(2*(d:ℤ))
  let δ : Zsqrtd D := ⟨x,y⟩
  δ.norm≠0 ∧ expand D c b x y=F.byFactor δ.norm

lemma to_row {d c b : ℕ} {x y : ℤ} {F : Form} (h : Fits d c b x y F)
    (hn : ∀ u v, F.eval u v≠1) : Row d c b x y := by
  intro u v he
  apply hn u v
  rw [expand_eq,h.2,Form.factor] at he
  exact mul_left_cancel₀ h.1 (he.trans (mul_one _).symm)

end Septic


namespace Septic

/-! ## Row 1, coefficient 67, lattice index 3 -/

def packet1 : Packet :=
  ⟨⟨16,819,-3402,-65205,41580,603477,9366,-430163⟩,1,
   ⟨⟨3113098978263040,-214290839175168,-2589777543168,99816009216,422986880,-5109033,-6355⟩,20183863263232⟩,
   ![⟨⟨5203975995392,1898658660352,6048442368,-891656448,-2673596,45377,55⟩,5045965815808⟩,
   ⟨⟨-50057140240384,476275736576,203752153088,-4029490688,-26833488,250467,321⟩,20183863263232⟩,
   ⟨⟨43175511064576,-785875271680,-32577863680,304643584,5420736,10143,5⟩,20183863263232⟩,
   ⟨⟨-1186302394368,13308919808,6897536000,-88067840,-1353794,9729,13⟩,1261491453952⟩,
   ⟨⟨2116202585391104,153335273160704,-261764972544,-68300996096,-165193824,3261221,3911⟩,20183863263232⟩,
   ⟨⟨-25893402114523136,-1866496446758912,3716596047872,825395774976,1975564208,-39435619,-47265⟩,20183863263232⟩]⟩

def back1 : Fraction := ⟨⟨-1696621577,-29438545512,-40807451788,-16721728018,-2267603695,-62615042,265599⟩,26628979⟩
def high1 : Fraction := ⟨⟨-1433238694789120,99234724904960,1157688569856,-47107713024,-195771912,2408485,2991⟩,10091931631616⟩
def ann1 : C7 := ⟨-16,-1351,-19208,-61460,-45262,-8001,-238⟩
def annHigh1 : C7 := ⟨-430163,3096331,148609048,44784306,-2702595,-325437,-1015⟩
def annUnits1 : Fin 6 → C7 :=
  ![⟨-1,-35,168,938,805,7,-35⟩,
   ⟨1,175,3948,6762,2807,21,-35⟩,
   ⟨1,-385,-10003,-539,10794,-3332,-175⟩,
   ⟨-1,-553,-13902,39872,71351,-7497,63⟩,
   ⟨1,973,-185724,-8638,116487,8911,-245⟩,
   ⟨-1,15561,-1155840,22748838,-77758541,850129,2765⟩]
def leftEnds1 : Id → ℤ := ![-859537405460,-112923786208,-47665543940,-14806201296,13531225820,51647252990,150754458092]

set_option maxHeartbeats 6000000 in
lemma alg1 : Sound packet1 back1 high1 ann1 annHigh1 annUnits1 := by
  unfold Sound
  decide +kernel

lemma intervals1 : Brackets packet1.F.coeffs (leftEnds1) := by
  unfold Brackets
  decide +kernel

lemma fits1 : Fits 67 3 1 32 5 packet1.F := by
  unfold Fits
  decide +kernel

def gate1_1 : Gate := mask 0x20000000000000000000000000100002000000000000000200000000000000000000000000000100000000000000000000000200000000000000000000002000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000004000400000000000000000080000000000000000000000080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000040000002000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000008000000000000000000004000000004000000000000000000000000000000000000001000000040000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000001000000000100000000000000108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000040000008000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000008000000000000000000002800000000000000000000000400000000000000000001000002000000008000000000008000000000000000000000000200000000000000000100000000000000000000080000000000000000000000000000000001000020000000000000002000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000000000004000000000000100000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000010000000000000000000000010000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000040000000000000000000000000000000020000000000000000000000010000000000000000000000000000000000000004000000200000000000000000000000000000000000000080000000000000000000000001000000400080000000000000000000000000000000000020000400080000000000000000000040000000040000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000010000000000000000000000800080000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000800000000000000000000000000100000008000000000000000000000004000000000000000000000000000000000000080000000000000000000000000040000000000000000000000000000000000000010000000400000001000000000000000000000000000000000000000000000000000001000000000000000000000010000000000000000000000000000000000000000000000000000001080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000020000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000002

def chart1_1 : Chart :=
  ⟨![1,21,48,59,90,114,118],![8,41,3,91,85,23,55],![50,111,45,45,24,45,45],
   ![![103,114,112,62,22,113,17],
   ![120,73,27,107,34,97,85],
   ![55,55,65,6,52,53,16],
   ![88,15,55,20,36,101,3],
   ![58,52,114,111,125,70,96],
   ![17,58,52,10,107,4,35]],
   16,
   ![![2,4,4,0,2,6,0],
   ![4,5,0,2,2,3,0],
   ![6,3,6,4,6,4,0],
   ![5,1,1,1,3,3,0],
   ![3,2,4,6,1,1,0],
   ![6,0,2,1,5,0,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test1_1 : Test packet1 7 11680 127 9 chart1_1 allow gate1_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart1_2 : Chart :=
  ⟨![20,42,217,305,360,433,831],![758,381,455,965,527,973,115],![652,799,26,664,495,137,492],
   ![![558,69,882,598,862,272,830],
   ![274,978,156,969,18,390,277],
   ![208,345,241,627,317,943,521],
   ![820,482,814,352,392,51,53],
   ![492,680,828,281,655,841,504],
   ![249,267,135,101,74,960,494]],
   105,
   ![![6,1,1,4,0,1,0],
   ![0,2,6,4,6,6,0],
   ![4,0,6,6,3,0,0],
   ![1,5,5,4,3,3,0],
   ![5,4,4,1,0,1,0],
   ![2,1,2,4,6,6,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test1_2 : Test packet1 7 11680 1009 72 chart1_2 gate1_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded1 : Row 67 3 1 32 5 := by
  apply to_row fits1
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals1
  have hv := axis (F:=packet1.F) (by decide +kernel) he
  have hs := alg1.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet1.columns r u v) 7 11680 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 127) := ⟨by norm_num⟩
  have h1 := test1_1.next hr he hs h0
  let : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  exact test1_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 2, coefficient 67, lattice index 5 -/

def packet2 : Packet :=
  ⟨⟨-121,-2702,10479,79940,-62335,-273966,30793,72208⟩,1,
   ⟨⟨4275707670698031040,43143878218928256,-371614914049291,-855565516916,6179837114,6787892,-2923⟩,499265128657316032⟩,
   ![⟨⟨-34241135462462544,71009594714465,12913535261594,-143455182662,94869808,277017,-98⟩,499265128657316032⟩,
   ⟨⟨6981789059233501392,-138509740340977841,11840996800974,2697484515902,-2133282272,-5887521,2106⟩,499265128657316032⟩,
   ⟨⟨-6407090429858192272,-82408248895690003,300884859259699,1853076670830,-2316604774,-4753095,1775⟩,499265128657316032⟩,
   ⟨⟨2372838187259409584,-50514539532912455,29121986197722,1049821455738,-903243704,-2418863,870⟩,499265128657316032⟩,
   ⟨⟨-3630270421956906640,18539874966418685,754894478402933,-4318747510506,1614842526,9724161,-3279⟩,499265128657316032⟩,
   ⟨⟨55539118400123897440,-601380392468540234,-8668126817714771,60902111595688,-28216765126,-137474838,46941⟩,499265128657316032⟩]⟩

def back2 : Fraction := ⟨⟨-1887648744079144919915,277883582620217257835812,525755460272339527489799,-185402288622934823372066,19495373017656081720691,-663784649453844250523,939075938586279114⟩,15384743961653084969⟩
def high2 : Fraction := ⟨⟨-497677833726060944,-1458402358673271,96555428157342,36684657306,-1927511784,-1858447,834⟩,45387738968846912⟩
def ann2 : C7 := ⟨121,-40957,212716,588938,-200515,20867,-707⟩
def annHigh2 : C7 := ⟨72208,-42579047,-70403592,-29528800,-4250106,-158025,2674⟩
def annUnits2 : Fin 6 → C7 :=
  ![⟨-1,-35,168,938,805,7,-35⟩,
   ⟨1,175,3948,6762,2807,21,-35⟩,
   ⟨1,-385,-10003,-539,10794,-3332,-175⟩,
   ⟨-1,-553,-13902,39872,71351,-7497,63⟩,
   ⟨1,973,-185724,-8638,116487,8911,-245⟩,
   ⟨-1,15561,-1155840,22748838,-77758541,850129,2765⟩]
def leftEnds2 : Id → ℤ := ![-732234291788,-245986183135,-68174734727,60902893247,207365798405,488454710407,2991671807586]

set_option maxHeartbeats 6000000 in
lemma alg2 : Sound packet2 back2 high2 ann2 annHigh2 annUnits2 := by
  unfold Sound
  decide +kernel

lemma intervals2 : Brackets packet2.F.coeffs (leftEnds2) := by
  unfold Brackets
  decide +kernel

lemma fits2 : Fits 67 5 1 (-242) (-27) packet2.F := by
  unfold Fits
  decide +kernel

def gate2_1 : Gate := mask 0x1800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000200000000000000000000000200000000000000000008000000000000000040000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000040000000000090010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000080000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000010000000000020000000000000000000000000000000000800000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000010000020000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000010000000000000000080000000000000000000000008000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000010000000000000000000000000008000000000000000000000008000000000000000000000000000000000000000000000000000000800000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000400000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000200000000000000000000002000000000000000000000000000000000000100000000000000000000000002000000000000000004000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000100000000000200000000000000000000000000000000000000000000000000000020000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000001000000000000080000000000000000000000080000000000000000100000000000000000010000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000004000000000000000000000000000000000002000000000000000000400000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000000001000000000000000002000000000000000000200000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000100000000000000000000000000000000000000000000000040000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000080000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000040000001000000000000000008000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000400000000040000000000000000000000000000000000000000000000000000000080000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def chart2_1 : Chart :=
  ⟨![12,26,36,37,89,100,116],![2,89,6,112,36,59,104],![118,73,34,18,10,119,81],
   ![![114,112,103,62,113,17,22],
   ![73,27,120,107,97,85,34],
   ![55,65,55,6,53,16,52],
   ![15,55,88,20,101,3,36],
   ![52,114,58,111,70,96,125],
   ![58,52,17,10,4,35,107]],
   16,
   ![![2,2,0,5,4,5,0],
   ![3,5,2,0,1,5,0],
   ![4,0,0,5,5,1,0],
   ![5,5,2,5,0,4,0],
   ![1,3,2,5,0,6,0],
   ![2,4,1,3,2,2,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test2_1 : Test packet2 7 17501 127 9 chart2_1 allow gate2_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart2_2 : Chart :=
  ⟨![75,202,273,290,350,630,882],![433,507,890,598,339,812,935],![791,40,792,662,433,977,39],
   ![![830,69,882,598,862,272,558],
   ![277,978,156,969,18,390,274],
   ![521,345,241,627,317,943,208],
   ![53,482,814,352,392,51,820],
   ![504,680,828,281,655,841,492],
   ![494,267,135,101,74,960,249]],
   105,
   ![![1,2,2,5,1,2,0],
   ![0,2,6,4,6,6,0],
   ![3,3,2,2,6,3,0],
   ![6,4,4,3,2,2,0],
   ![2,6,6,3,2,3,0],
   ![5,6,0,2,4,4,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test2_2 : Test packet2 7 17501 1009 72 chart2_2 gate2_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded2 : Row 67 5 1 (-242) (-27) := by
  apply to_row fits2
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals2
  have hv := axis (F:=packet2.F) (by decide +kernel) he
  have hs := alg2.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet2.columns r u v) 7 17501 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 127) := ⟨by norm_num⟩
  have h1 := test2_1.next hr he hs h0
  let : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  exact test2_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 3, coefficient 139, lattice index 14 -/

def packet3 : Packet :=
  ⟨⟨7160,4312,-218148,-240100,408170,356034,-54635,-29891⟩,1,
   ⟨⟨69211885795386674608947200000,11978211697678621465600000,-17080607513619234944000,-1177209496466457600,307964745931840,1662821768,-210201⟩,404296050954973578035200000⟩,
   ![⟨⟨-1242712754355674093158400000,-330280660525848775680000,-143528672126839936000,-6069881900608000,429819210560,4224392,-269⟩,808592101909947156070400000⟩,
   ⟨⟨70996911889778136578867200000,-20556205830563307586560000,-5358068903454523520000,306091426462169600,50389905364800,-81452904,-32177⟩,808592101909947156070400000⟩,
   ⟨⟨-17848834454042140918374400000,-2420581696947431987200000,4138157090283180672000,65355057728435200,-26711447470080,-106454832,16829⟩,808592101909947156070400000⟩,
   ⟨⟨-6799532907811584547712000000,-557818712942843958400000,1683957518310973696000,-37317594263819200,-16006809471400,-13117821,10327⟩,101074012738743394508800000⟩,
   ⟨⟨26908701510421693243801600000,12705586913993245998080000,-793154467580627072000,-256006374800217600,16038267511360,219347992,-11369⟩,808592101909947156070400000⟩,
   ⟨⟨1283137997522663937290240000,940087917011814043136000,123394238090749363200,-9341556236317440,-1636291520032,1962540,1073⟩,80859210190994715607040000⟩]⟩

def back3 : Fraction := ⟨⟨285668153749629169625870995544,7156980325771612950846836935692,23873240565702575124685475495140,16765944677961365845320310328110,3388014590872859565696092418594,22874918659643229356018439566,-1778895265714267108291454⟩,1991723874405048005003363⟩
def high3 : Fraction := ⟨⟨-29558360566444974075110400000,-5129054138650903617920000,7285838945833974656000,503228255596078400,-131443659114840,-710772931,89707⟩,101074012738743394508800000⟩
def ann3 : C7 := ⟨-7160,-341656,-4657828,-13921740,-9536380,-1905316,-12859⟩
def annHigh3 : C7 := ⟨-29891,1639421,59796807,360261881,-221874716,17209178,22995⟩
def annUnits3 : Fin 6 → C7 :=
  ![⟨1,567,80710,112140,48503,7525,273⟩,
   ⟨1,-763,104860,-122402,41489,-4067,-77⟩,
   ⟨1,1645,37149,106183,91826,24220,-329⟩,
   ⟨-1,2107,-1012396,-880194,2461543,-3073,-441⟩,
   ⟨-1,-36323,-2311015,-368347,248724,32046,-651⟩,
   ⟨1,-3703,3350991,-29501899,1517670,-11872,-189⟩]
def leftEnds3 : Id → ℤ := ![-35703325630243,-12232897959980,-5905683874780,-1843313619244,2313000943706,9183710332395,39876509808142]

set_option maxHeartbeats 6000000 in
lemma alg3 : Sound packet3 back3 high3 ann3 annHigh3 annUnits3 := by
  unfold Sound
  decide +kernel

lemma intervals3 : Brackets packet3.F.coeffs (leftEnds3) := by
  unfold Brackets
  decide +kernel

lemma fits3 : Fits 139 14 4 14320 (-144) packet3.F := by
  unfold Fits
  decide +kernel

def gate3_1 : Gate := mask 0x80000004080000000000500210100208000090000000800400000000020000021000040020002000000000000000000008000000000000000000000000000000400000000010088000020000001000000000400200000008000000044090000240000000000000000000040000000000000028840000020000000000002000000009000200000000004404000000000000000020000000000010000000008000800000000820000040000000000080108001200101008000000400000000000000000000a000208100000700080000000000000000000000080020000081000000000000000000002000008000000408000000000000000000000000000000400280000200000000200000000000204000000000000446200002200400200000

def chart3_1 : Chart :=
  ⟨![0,4,24,26,49,63,66],![0,19,43,17,2,33,65],![8,62,65,21,7,7,51],
   ![![45,43,64,8,22,6,36],
   ![15,10,59,21,19,14,10],
   ![12,16,27,16,7,42,67],
   ![47,35,67,40,48,59,3],
   ![10,53,9,52,45,42,14],
   ![67,42,48,63,7,55,49]],
   30,
   ![![3,4,1,1,4,4,0],
   ![5,1,3,6,0,2,0],
   ![2,4,2,4,3,4,0],
   ![3,6,1,4,3,4,0],
   ![6,2,3,3,4,6,0],
   ![3,2,1,4,1,4,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test3_1 : Test packet3 7 2311 71 5 chart3_1 allow gate3_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart3_2 : Chart :=
  ⟨![25,92,113,134,157,198,227],![117,182,156,130,56,28,49],![80,175,21,121,127,78,68],
   ![![51,131,209,173,58,58,3],
   ![33,123,53,157,142,35,12],
   ![155,43,133,90,13,203,170],
   ![229,160,33,71,225,90,111],
   ![122,132,42,160,107,235,92],
   ![5,158,190,12,107,61,134]],
   201,
   ![![3,0,0,3,3,3,0],
   ![2,4,0,0,2,4,0],
   ![3,4,2,4,3,4,0],
   ![5,3,3,1,4,5,0],
   ![3,4,2,5,5,0,0],
   ![4,5,4,3,0,2,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test3_2 : Test packet3 7 2311 239 17 chart3_2 gate3_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded3 : Row 139 14 4 14320 (-144) := by
  apply to_row fits3
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals3
  have hv := axis (F:=packet3.F) (by decide +kernel) he
  have hs := alg3.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet3.columns r u v) 7 2311 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have h1 := test3_1.next hr he hs h0
  let : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  exact test3_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 4, coefficient 139, lattice index 18 -/

def packet4 : Packet :=
  ⟨⟨-15272,7840,359436,491120,-195790,-415464,-81767,10500⟩,1,
   ⟨⟨-19421357142836073603288137728,-15841830043177454428852224,-510090325014084033536,140958067705874688,5867949686336,-77180964,-1479⟩,17849003088113315001619185664⟩,
   ![⟨⟨-273848113829943419394922381312,-187995131472453608028381184,13304784183392170179584,1007649332365989376,-62877540827712,136367448,11435⟩,35698006176226630003238371328⟩,
   ⟨⟨-1583207203305222846745280512,-928687097644607737581568,198027994751673211904,7308298259726080,-781085340416,3023708,149⟩,128410094159088597133950976⟩,
   ⟨⟨2658122870997827712973378945024,1839369235427030525159260160,-130470154218665810863104,-10502128402343296000,654303905222336,-1566228752,-120909⟩,35698006176226630003238371328⟩,
   ⟨⟨-1065865264972692782256619257856,-683755361403208238380965888,73545049533690537155584,659172044823849472,-138890409733824,626699272,25703⟩,35698006176226630003238371328⟩,
   ⟨⟨3002217803947186622823858176,1662535985257134564513792,-439157430740116043776,-2967578575661696,2421650413664,-15277170,-503⟩,388021806263332934817808384⟩,
   ⟨⟨298188502721927870422093398016,210295575687689540713570304,-10464094455905163054080,-1190481530790208000,41307970355392,55548824,-6603⟩,35698006176226630003238371328⟩]⟩

def back4 : Fraction := ⟨⟨12048956722785730082616,-461814641565936367665924,-305382789996673159397960,29164821769796659468358,12805872169238148867936,-87279791054102531364,-500241570901272206⟩,2949284126300043601⟩
def high4 : Fraction := ⟨⟨-25802812448159597965836288000,-10613697432270125852499968,6452055202159523804160,-68275996601327104,-40645811377728,294753112,8589⟩,35698006176226630003238371328⟩
def ann4 : C7 := ⟨-15272,407288,1252300,584332,-71764,-25508,175⟩
def annHigh4 : C7 := ⟨-10500,3524479,-543998,-2124199,324534,213514,1652⟩
def annUnits4 : Fin 6 → C7 :=
  ![⟨1,567,80710,112140,48503,7525,273⟩,
   ⟨1,-763,104860,-122402,41489,-4067,-77⟩,
   ⟨1,1645,37149,106183,91826,24220,-329⟩,
   ⟨-1,2107,-1012396,-880194,2461543,-3073,-441⟩,
   ⟨-1,-36323,-2311015,-368347,248724,32046,-651⟩,
   ⟨1,-3703,3350991,-29501899,1517670,-11872,-189⟩]
def leftEnds4 : Id → ℤ := ![-85820660330716,-13873212757508,-1342493149523,5755647846326,12372019652299,22094537085592,52974161653527]

set_option maxHeartbeats 6000000 in
lemma alg4 : Sound packet4 back4 high4 ann4 annHigh4 annUnits4 := by
  unfold Sound
  decide +kernel

lemma intervals4 : Brackets packet4.F.coeffs (leftEnds4) := by
  unfold Brackets
  decide +kernel

lemma fits4 : Fits 139 18 8 (-30544) 1024 packet4.F := by
  unfold Fits
  decide +kernel

def gate4_1 : Gate := mask 0x100000000000000000000000002010000020000040400000080000800000280800002000000000008000000000a000000000000001080000000000000000000100200024080800000000000080000000000028080000000000a0000000000001002000000000100000080100800000800400040000020000001800000084100000040000000040000000000004000000000000010000000000200000800080000000000104000088000000004000800000000100081400000000009200000000000000002000000410000000000000000000902024000000004000080000000000a5800000000100000000020000040000000000004000000000000000000010000010000000012000000000004000081000000000004000000001400000400000000

def chart4_1 : Chart :=
  ⟨![8,20,54,57,58,61,67],![9,58,43,2,12,42,31],![10,57,22,25,21,56,60],
   ![![45,8,6,43,64,22,36],
   ![15,21,14,10,59,19,10],
   ![12,16,42,16,27,7,67],
   ![47,40,59,35,67,48,3],
   ![10,52,42,53,9,45,14],
   ![67,63,55,42,48,7,49]],
   30,
   ![![3,1,4,4,1,4,0],
   ![5,6,2,1,3,0,0],
   ![2,4,4,4,2,3,0],
   ![3,4,4,6,1,3,0],
   ![6,3,6,2,3,4,0],
   ![3,4,4,2,1,1,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test4_1 : Test packet4 7 2321 71 5 chart4_1 allow gate4_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart4_2 : Chart :=
  ⟨![44,109,151,153,170,175,201],![201,134,76,96,27,77,98],![44,203,67,238,227,206,35],
   ![![131,173,209,58,58,51,3],
   ![123,157,53,35,142,33,12],
   ![43,90,133,203,13,155,170],
   ![160,71,33,90,225,229,111],
   ![132,160,42,235,107,122,92],
   ![158,12,190,61,107,5,134]],
   201,
   ![![0,3,0,3,3,3,0],
   ![4,0,0,4,2,2,0],
   ![4,4,2,4,3,3,0],
   ![3,1,3,5,4,5,0],
   ![4,5,2,0,5,3,0],
   ![5,3,4,2,0,4,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test4_2 : Test packet4 7 2321 239 17 chart4_2 gate4_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded4 : Row 139 18 8 (-30544) 1024 := by
  apply to_row fits4
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals4
  have hv := axis (F:=packet4.F) (by decide +kernel) he
  have hs := alg4.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet4.columns r u v) 7 2321 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have h1 := test4_1.next hr he hs h0
  let : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  exact test4_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 5, coefficient 187, lattice index 13 -/

def packet5 : Packet :=
  ⟨⟨5145,-11977,-271446,-140210,957740,547764,-329672,-89176⟩,1,
   ⟨⟨15727515132939861763045012500,12681712384732450326172500,-2573112548350000030500,-1558302056442043500,-129841026411215,-235809679,91302⟩,502933349189761485949800000⟩,
   ![⟨⟨-170639126549041511736900000,40124722664391657547500,-26269072351895110500,-557441844697500,323524665800,4103939,-247⟩,29584314658221263879400000⟩,
   ⟨⟨32583864576069416410854637500,-4589915561008034798047500,-3140219365935568497000,20020001159862900,30738548630265,313936889,-22382⟩,754400023784642228924700000⟩,
   ⟨⟨36259021136922022724451075000,-9531815050174000805707500,-3140707837813515616500,207063146944376100,22347142911450,26369273,-13679⟩,1508800047569284457849400000⟩,
   ⟨⟨-84064300197517715528763450000,-46467670995571841359627500,29916703376908148524500,676491031388434500,-334814655731220,-4283678791,254623⟩,1508800047569284457849400000⟩,
   ⟨⟨-53095475283098113539450000,6968132399425488952500,-23150971010660104500,-2713523537105500,563106049800,3528721,-333⟩,167644449729920495316600000⟩,
   ⟨⟨-103533020175522283215187500,19115352728744190660000,8797632653308369500,-343151203077900,-79763598705,967414,23⟩,107771431969234604132100000⟩]⟩

def back5 : Fraction := ⟨⟨-28469857396202811991767121477,299054449694735556419703987700,417013915157908997920969727253,-609621151395137396071697101983,-87902569526094826995030811860,-2151822413718524639236914588,-481076251337066991118496⟩,1881423701597539439356829⟩
def high5 : Fraction := ⟨⟨3522381736613448950009118000,2897781547407052383535500,-521572443095171786220,-337780821909484548,-28441620126528,-54334609,20005⟩,60352001902771378313976000⟩
def ann5 : C7 := ⟨5145,-3913,-697550,-785568,1279173,183015,4473⟩
def annHigh5 : C7 := ⟨89176,4721832,-17236952,7596112,13234610,2234286,8247⟩
def annUnits5 : Fin 6 → C7 :=
  ![⟨1,95,-968,-1490,1375,457,41⟩,
   ⟨1,193,6809,16367,-6010,-1832,-1⟩,
   ⟨-1,93,41081,-44105,-26119,-2749,103⟩,
   ⟨1,811,-9735,19169,28414,-6708,-367⟩,
   ⟨1,-1255,-1933,23999,60639,30351,-1019⟩,
   ⟨-1,-309,-10642,41408,-10655,-56051,227⟩]
def leftEnds5 : Id → ℤ := ![-27955586236411,-10113978437504,-4735825220991,-1138194453311,2666644886005,9248895166633,44005044295575]

set_option maxHeartbeats 6000000 in
lemma alg5 : Sound packet5 back5 high5 ann5 annHigh5 annUnits5 := by
  unfold Sound
  decide +kernel

lemma intervals5 : Brackets packet5.F.coeffs (leftEnds5) := by
  unfold Brackets
  decide +kernel

lemma fits5 : Fits 187 13 4 10290 (-229) packet5.F := by
  unfold Fits
  decide +kernel

def gate5_1 : Gate := mask 0x1000000000000000000000000001100200000000008000010000000000008100000000000000000c00000000000000010190000000000100000010000000000000000000880000004000000000200000000000000000000000000000080100020000000000200280000000a1000000000000010000000000000000000010000000000004000000000000000000080000004000000000000400000000000040800000000000000000000000000000400000000000000000000000000008000000000000000000000000000000000000000000004008001000000000000000000000000000000000000000000000000000020000000010000000000000002000000000000008000000000000000000000000000000040000000020000000000000000000004000000000000000000088000004000000000010000000000000000000000800000000000002400000000000080000000000000000000000000000100000000000000001000000000000000000000080000000000000000000000000000000000000000040000000004000000000000000000000000000008000040000000000000000000000000000000000000000000000200000000000000000800000000080000000000800000000000000400001000000000000000000000000000000000000000040000004000000000010000000000000800000000040000000100000000000000000000008000000000000000008000000000000080000000000000000000000000000000000001000000004000000000000000000000480000000020100000000000000801000000000000000400000000000004000000000000008000020000000000000000000000000040000000000000000000000000001000000000000220000000000000000000000000000000000000000000000000000000000000410004080000000004100000000000004000000004040000000000000000000000010100000000000000000010000000000000000000000000000000000000000000000000000840800000000000000000000010000000000000100000000000000000000000000000820040000010000000000000050000000000000000000000000000000400000000000000000020000000000000028000000000000000000000000000000000000000000000000000000000000000008000002000000000000200000000400000000000000000000000000000200000000000000000000000001000404000080000000000000000000000000000000000000000000400000000000001000000000400000880004000000000100100000000000000000000000002000000000000000000000000018000000000000000000000000000000000000000000000000000000001000000000000000000000004000000000000000000000000000000040000000000240000000000000000000000000000000000000020040004002000042000082000000000000000000000000000000000000000000080000000000000000000000000000000000000000080000000000000000088000000000000000480000000008002000400000000000000000010000002000000000080000000000220000000080000000000000000000000000000040000000000000000000000000000010000800000000000000800000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000002000800000082000010000400000000000000000000000000000000000000000000000000000040000000800000020000000000000000000000000020040000000001000000000000000000000080000020000000000000000000000000000000000000000004400080000000000004000400000800000000004000000000008000000000004000000000000004008000000000000002000000000000000000000000000000000000010008000000000800000000040600

def chart5_1 : Chart :=
  ⟨![173,441,1033,1088,1106,1111,1309],![1241,735,769,1337,1367,899,1229],![243,989,1347,1115,854,61,921],
   ![![1304,138,1384,102,690,764,1293],
   ![1095,515,864,472,265,1051,26],
   ![1161,310,42,254,939,870,608],
   ![876,1351,960,1224,300,335,1037],
   ![876,669,1057,1032,1172,824,1105],
   ![223,429,872,797,1058,1116,994]],
   1294,
   ![![12,7,12,14,2,11,0],
   ![9,15,6,13,7,13,0],
   ![1,12,4,7,16,12,0],
   ![11,13,3,15,0,9,0],
   ![13,0,6,1,15,8,0],
   ![10,14,8,5,12,8,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test5_1 : Test packet5 17 11669 1429 42 chart5_1 allow gate5_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart5_2 : Chart :=
  ⟨![182,290,641,710,804,1301,1381],![719,303,618,167,978,1595,299],![514,575,1024,910,1464,1567,1142],
   ![![174,1607,114,1232,119,869,845],
   ![651,249,1166,1569,885,281,201],
   ![1104,173,763,893,51,1450,464],
   ![522,1185,176,491,202,749,376],
   ![245,867,1567,753,707,744,1137],
   ![805,196,559,352,663,270,262]],
   642,
   ![![6,0,16,4,7,3,0],
   ![15,7,15,14,4,12,0],
   ![11,12,12,15,11,5,0],
   ![1,7,9,8,6,6,0],
   ![11,11,0,3,0,13,0],
   ![8,11,10,15,3,13,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test5_2 : Test packet5 17 11669 1667 49 chart5_2 gate5_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded5 : Row 187 13 4 10290 (-229) := by
  apply to_row fits5
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals5
  have hv := axis (F:=packet5.F) (by decide +kernel) he
  have hs := alg5.data hr u v hv he
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h0 : Necessary (packet5.columns r u v) 17 11669 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 1429) := ⟨by norm_num⟩
  have h1 := test5_1.next hr he hs h0
  let : Fact (Nat.Prime 1667) := ⟨by norm_num⟩
  exact test5_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 6, coefficient 187, lattice index 18 -/

def packet6 : Packet :=
  ⟨⟨17320,32088,-402948,-336420,708750,329994,-140931,-22807⟩,1,
   ⟨⟨635075901732546700797465600000,21756299848659136080000000,-3774145794780172992000,-20007948631480000,4170776495240,-6255867,-534⟩,12971781017345524167270400000⟩,
   ![⟨⟨-2074216793966852679363584000000,-1011587634845048232591360000,-42319369310892683904000,3539826724381491200,73803216100480,-711217088,-11481⟩,1141516729526406126719795200000⟩,
   ⟨⟨6883301084263908392285593600000,1116073009748795472629760000,-374477825478933493120000,2461148805732172800,683807285016960,-2044481216,-94767⟩,1141516729526406126719795200000⟩,
   ⟨⟨-6463789826684103512712796160000,474869199427367515743488000,91558029255954505267200,-1976878164063333760,-166151675486704,699811170,23571⟩,57075836476320306335989760000⟩,
   ⟨⟨-18603014365869854063217459200000,2607395935599218120094720000,137849740298239827840000,-17507325789693811200,313349151706560,1682555368,-42969⟩,1141516729526406126719795200000⟩,
   ⟨⟨10640967650587131435555942400000,-3900154119313125656122880000,-74216874691922430592000,51064581988626745600,1666381717707040,-12720996444,-269803⟩,570758364763203063359897600000⟩,
   ⟨⟨1015235327176281448993587200000,370775336029227481424896000,-27133555404279668505600,-6892443340720360960,-183428510645056,1631639144,31117⟩,228303345905281225343959040000⟩]⟩

def back6 : Fraction := ⟨⟨-10141004951301994931952,-205800268264232960658436,-5126425933337867797820,348028179870877120736,2957378057352086588,-175508976415756695,996811519172861⟩,960162977956043949⟩
def high6 : Fraction := ⟨⟨-6074336352551513248038912000,9566352224422165270732800,694945971249483432960,-33398947904097792,-1365344495552,8202472,201⟩,4150969925550567733526528000⟩
def ann6 : C7 := ⟨-17320,4557608,32557104,2510360,6,-2962,-15⟩
def annHigh6 : C7 := ⟨-22807,-9531005,-55626524,-4960638,689863,-11559,-123⟩
def annUnits6 : Fin 6 → C7 :=
  ![⟨1,95,-968,-1490,1375,457,41⟩,
   ⟨1,193,6809,16367,-6010,-1832,-1⟩,
   ⟨-1,93,41081,-44105,-26119,-2749,103⟩,
   ⟨1,811,-9735,19169,28414,-6708,-367⟩,
   ⟨1,-1255,-1933,23999,60639,30351,-1019⟩,
   ⟨-1,-309,-10642,41408,-10655,-56051,227⟩]
def leftEnds6 : Id → ℤ := ![-91819516690025,-26255007849446,-11355372894110,-2301877012109,6576466260354,20463034466473,72604273718859]

set_option maxHeartbeats 6000000 in
lemma alg6 : Sound packet6 back6 high6 ann6 annHigh6 annUnits6 := by
  unfold Sound
  decide +kernel

lemma intervals6 : Brackets packet6.F.coeffs (leftEnds6) := by
  unfold Brackets
  decide +kernel

lemma fits6 : Fits 187 18 2 34640 256 packet6.F := by
  unfold Fits
  decide +kernel

def gate6_1 : Gate := mask 0x40000000000000000000000000000001000000100000000000800000000000008000000000000000000000000000020000040000000000000400000000000000400000000000002000800000000000000000000000000000000000000000000000000000000000800000000000001000000000002800009800000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000080000000000000002000000000000000000000000000000000000000020000000000000000010000000000000000000000000004000008000000000000004000000000800000000000010000000000000000000000000000000000000000800200000000000000000204000000000000010000000000000000000000010020001000000000000400000000000000000000000000000000000200000000000000000000000000000000000000008004000000000000000400000004000000020000000000000000100000800000000001000000002000000000000000000000000000010000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000002000000000000008000000000010000000000000000060000000000200000000000000000200000000000001000000000020000000000000000000100000040000000000000000000000008000000000000000000000002000000000000000000000000040000000000000000040000040000000800000000000000000000001000090000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000010080000000000001100000000010000040000000000000000000000000000000000000000000000000000000000000000000000004000000080000000000000200000000000000000000100000000000000000000000400000400000000000000000000000000000000000000000000000000000000000800e0000000400000000000000000002000000000000000000000000002000000000000180000400000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000008000000000000000000000000400000000000100000000000000080000000000000000000000000000000000002000000000000000100200001000000000000000000000000000000000000000000000000000000000800002000000000000000000000000800000000000000000000000000000000000000000000000000000040000000000000000000000000000000006000000000000000000000084000000000000000000000000004000000000000000100000000000080004000000000000000000100000000000000000000000001080000000000000080000080000000000000404000000000000000010000000000000000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000001000000000004004000000000000000000100000002000000008000000000000000000000000000000108040000000000000000000000000100000000000010000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000008100000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000004000000200000000000000000000000020000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000002000400400000000100020000000200000000000000000000000000000900000000000000000000000000000000000000000000000000000000800000000000000000000000080000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000100000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000400000000004000000000000000400000000000000000000000000000000004000000000000000000000000000000000000000000100004000000000010000000000000000000000000000000000000000008000000000000009000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000080000000000002000000000000000000000000002000001000000000000000000020200000000000000000000000000000000000000000000000000040000000000000000000000000000000000080000050000100000000000000000000000000000000000000000000000000000004000000000000060000408000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000010000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000000000000000000000000000000000000004000100000000000000000000000000000000000000000100000004000000002200000000000000000000400000000000000000000000000040000000000000000004000000000000

def chart6_1 : Chart :=
  ⟨![640,727,896,949,984,1149,1150],![901,79,404,396,903,231,123],![850,79,741,268,1147,1250,1396],
   ![![1304,690,1384,1293,764,102,138],
   ![1095,265,864,26,1051,472,515],
   ![1161,939,42,608,870,254,310],
   ![876,300,960,1037,335,1224,1351],
   ![876,1172,1057,1105,824,1032,669],
   ![223,1058,872,994,1116,797,429]],
   1294,
   ![![5,12,5,10,4,7,0],
   ![11,9,8,2,15,15,0],
   ![6,4,9,5,0,12,0],
   ![15,4,7,4,13,2,0],
   ![13,15,6,0,8,1,0],
   ![13,15,11,3,11,8,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test6_1 : Test packet6 17 17508 1429 42 chart6_1 allow gate6_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart6_2 : Chart :=
  ⟨![721,728,952,1337,1366,1375,1441],![96,1068,499,615,1546,1605,1482],![914,1273,1587,1354,229,1451,1542],
   ![![114,869,845,119,1232,1607,174],
   ![1166,281,201,885,1569,249,651],
   ![763,1450,464,51,893,173,1104],
   ![176,749,376,202,491,1185,522],
   ![1567,744,1137,707,753,867,245],
   ![559,270,262,663,352,196,805]],
   642,
   ![![10,14,11,1,15,11,0],
   ![0,14,2,6,16,9,0],
   ![1,11,6,0,4,1,0],
   ![8,5,16,5,7,6,0],
   ![6,2,6,6,9,0,0],
   ![2,5,9,12,7,3,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test6_2 : Test packet6 17 17508 1667 49 chart6_2 gate6_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded6 : Row 187 18 2 34640 256 := by
  apply to_row fits6
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals6
  have hv := axis (F:=packet6.F) (by decide +kernel) he
  have hs := alg6.data hr u v hv he
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h0 : Necessary (packet6.columns r u v) 17 17508 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 1429) := ⟨by norm_num⟩
  have h1 := test6_1.next hr he hs h0
  let : Fact (Nat.Prime 1667) := ⟨by norm_num⟩
  exact test6_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 7, coefficient 187, lattice index 19 -/

def packet7 : Packet :=
  ⟨⟨19746,90181,-315924,-775495,173810,569163,61432,-25337⟩,1,
   ⟨⟨-56857033941158561703069801864816,9991764428941361862823496400,2544527965452733909789128,-107312889866609734128,-4413719340685647,43682967323,591938⟩,4397121856873966006275595932672⟩,
   ![⟨⟨12234383226974148529352452282944,-2605009315654691855566834896,-417787253728727869350864,10984880754676792440,380285646585588,-3601081333,-47809⟩,8794243713747932012551191865344⟩,
   ⟨⟨1078426722457947864359733994224,1369071473578410638401149744,281259229929168558151800,15427830548696084208,125462193001335,-4302601595,-36746⟩,4397121856873966006275595932672⟩,
   ⟨⟨-42741975657775580617716456278400,-8100512929282399205700500280,-19113646971602748383892,31681316458666307322,585897191164539,-9253004246,-99035⟩,549640232109245750784449491584⟩,
   ⟨⟨-4498743451627785668665150934928,-1069896310968538967637577680,-48446951785972430582376,4215010423197299904,231655024359639,-2205639767,-31574⟩,399738350624906000570508721152⟩,
   ⟨⟨15189703760418243996344923610496,2814467542911688735749055248,5125590374578151000256,-10256262843106144944,-185775073090044,2953004347,31687⟩,732853642812327667712599322112⟩,
   ⟨⟨636842624625733251833724159858816,-179003336053645333503597087504,-7827891448437250077771504,683655214815799409880,17800756509392424,-220647767849,-2631401⟩,8794243713747932012551191865344⟩]⟩

def back7 : Fraction := ⟨⟨-4207735410588005472911,-28072636839840627027005,-45667091321249058809676,-15102699825741095356570,-520693741544452068996,-1974367248344522001,54476078276456626⟩,22319399007599897⟩
def high7 : Fraction := ⟨⟨30014825068425518895439880786304,-5605111278329853262744459728,-1391911847163429676862256,59165154406562551992,2419758020709528,-24344873605,-327445⟩,2931414571249310670850397288448⟩
def ann7 : C7 := ⟨-19746,-208967,-726560,-905778,-279556,-9567,-36⟩
def annHigh7 : C7 := ⟨-25337,-18469,4667422,16604508,-3913003,-45671,39⟩
def annUnits7 : Fin 6 → C7 :=
  ![⟨1,95,-968,-1490,1375,457,41⟩,
   ⟨1,193,6809,16367,-6010,-1832,-1⟩,
   ⟨-1,93,41081,-44105,-26119,-2749,103⟩,
   ⟨1,811,-9735,19169,28414,-6708,-367⟩,
   ⟨1,-1255,-1933,23999,60639,30351,-1019⟩,
   ⟨-1,-309,-10642,41408,-10655,-56051,227⟩]
def leftEnds7 : Id → ℤ := ![-120745240077220,-33288611287953,-16201785164304,-6246084730840,3221065774852,17471825470819,65607830014643]

set_option maxHeartbeats 6000000 in
lemma alg7 : Sound packet7 back7 high7 ann7 annHigh7 annUnits7 := by
  unfold Sound
  decide +kernel

lemma intervals7 : Brackets packet7.F.coeffs (leftEnds7) := by
  unfold Brackets
  decide +kernel

lemma fits7 : Fits 187 19 5 39492 781 packet7.F := by
  unfold Fits
  decide +kernel

def gate7_1 : Gate := mask 0x8000000000000000000000000000000000000000000000000000000008010000000040000000000000000010000000000000000000000000000000000000000200000000000000000000000000080000000000000000010008000000000000000000000000001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000002000000000000200000000000200000000020000000000000000000002000000000004000000000080000000000000000000008000000000000000000000000200000000000000400000000000000000000000000000004040000000000000000000000000000000000000000000000000800000000000000000000000000000000000000020400000000000000000000001000000040000000000000000000000000200000004000000000008000000080004000000000000000000000000000000008000408000000000080000000020000000000000000000800000100000000000000080400200000000000000000000000200010000000000000000000000000000004000000000000000000001000000a0000000000080000000000000000000000000000000000010010000000000000000000000000000000000000000040000000000000000000000000000000000080000000000000000000010000000020080000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000040200000000100000000000000002000000000000000200000000000800000000000000000000000000000000000000000000200000200000000010000000000000000000000000000000000000000000000000000000000000000000000001200000000010000000000000000000000000000000000000000000000006000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008012000000000000000000000000004000000000000000000800000000000000000000000000000000000000000020000000000000000000000000000000000040000000000000000000000000000000000020000000000000000000000000000000004000080000000000000000002040000000000000000000000000000002000000000000000000000000000000000000200100000000000000000000000000000000002000000000000000000000000000000000000000000080000000000000080000220000000000000000000000000000000000000000000000008000000000000000000000000040000010000000000800008000000000000000000000000000000100000000000000000000040000000000000400000100000000010000000000000000000000000000002000000000000000000840000000000000000000000000000024000000080000000000000000000000000000000000000000000080000000000000000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000000000000000000100000000000000000080400000000000002000000000000002000000000000004000000000000040010000000000000000000000000010000020000000000000000000000000000000000000000000000004000000020000000000000000000040000840000040000000000000000000000000400000000000000000000000000000004200000000000000000000202040000000000040400000000000000000000000000000000000000000000100000000060000000000000000000800000000000000000000000000004000040000000000000000000000000000000000000000000000000000000004200000080000000000008000000000000000000000000000000000000000001000000400000000000000000000000000000000000000000000000000000000000000002000000000002000000000000000000000000000000000040000000000000004000000000000000000080000000000000000000000000000000000000000000000000000000000000000001000000000001000020000000000000000000000000010000000000000000000000000000000000000000000200000002000000000000240000000000000000000000000020000000000000010000000000000000008080000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000004040000000000000000000000000000000000000000000000001100000000020000000000000200000000000000400000020000000000000000000000000000000000000100000000000000000000000000000800000000000040020000000010000002000000001000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000100000000000000000000000000000000408000000000000000000000000020000000000000000000000000000000000400000000000000008000000000000000000000000000200000000000000000002000000000000000000000000000000000000000000000000000000000000000000000008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000200080000000000000000000000000000000000000000000000080000000020000000000000000000000000000002000000820000004000000000000000000000000000000000000000000000100000000200080000000000000000004000010000000000000000000000000000000000000000000000000000000000000000040

def chart7_1 : Chart :=
  ⟨![77,116,207,242,590,668,804],![291,791,1005,98,1042,613,1294],![364,702,1234,877,379,954,1242],
   ![![764,690,1293,1384,138,1304,102],
   ![1051,265,26,864,515,1095,472],
   ![870,939,608,42,310,1161,254],
   ![335,300,1037,960,1351,876,1224],
   ![824,1172,1105,1057,669,876,1032],
   ![1116,1058,994,872,429,223,797]],
   1294,
   ![![14,5,3,15,10,15,0],
   ![0,11,4,10,2,13,0],
   ![5,9,10,14,5,11,0],
   ![11,2,2,5,15,13,0],
   ![7,14,16,5,16,12,0],
   ![3,7,12,3,9,5,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test7_1 : Test packet7 17 17511 1429 42 chart7_1 allow gate7_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart7_2 : Chart :=
  ⟨![13,45,636,780,911,1151,1302],![575,1221,1587,1160,158,2,654],![1564,1167,501,776,225,1378,1093],
   ![![869,1607,174,1232,845,114,119],
   ![281,249,651,1569,201,1166,885],
   ![1450,173,1104,893,464,763,51],
   ![749,1185,522,491,376,176,202],
   ![744,867,245,753,1137,1567,707],
   ![270,196,805,352,262,559,663]],
   642,
   ![![13,10,16,14,10,9,0],
   ![8,3,11,10,13,11,0],
   ![11,1,0,4,6,1,0],
   ![0,1,12,2,11,3,0],
   ![13,11,11,3,0,0,0],
   ![10,8,5,12,14,7,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test7_2 : Test packet7 17 17511 1667 49 chart7_2 gate7_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded7 : Row 187 19 5 39492 781 := by
  apply to_row fits7
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals7
  have hv := axis (F:=packet7.F) (by decide +kernel) he
  have hs := alg7.data hr u v hv he
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h0 : Necessary (packet7.columns r u v) 17 17511 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 1429) := ⟨by norm_num⟩
  have h1 := test7_1.next hr he hs h0
  let : Fact (Nat.Prime 1667) := ⟨by norm_num⟩
  exact test7_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 8, coefficient 227, lattice index 5 -/

def packet8 : Packet :=
  ⟨⟨-141,3934,58611,-318920,-1905435,3025302,7339157,-2202548⟩,1,
   ⟨⟨80315973150860152764,1508018508594930843,-2060552750333868,-21596285906634,-11536768896,10315643,2240⟩,13906948747755587904⟩,
   ![⟨⟨62221682191567912956,1780138836209394099,-2163311224252074,-25810650319626,-14459521236,12144371,2666⟩,41720846243266763712⟩,
   ⟨⟨-1488191307055231860,-20844132261838929,57020249214882,78265598970,-25727612,-22861,-2⟩,6953474373877793952⟩,
   ⟨⟨332579679940374742080,8679521255634612612,291507829198173,-93717900703476,-57983860614,45017440,10045⟩,41720846243266763712⟩,
   ⟨⟨7277378311192313241468,-15122299645656017649,-91562075960851647,87821351930754,131320126186,-58657077,-15235⟩,13906948747755587904⟩,
   ⟨⟨18898180710516943380,356299163452276209,-1311138431595954,-3042534760110,3193142964,2650273,370⟩,41720846243266763712⟩,
   ⟨⟨-161086907142054604800,-3353746561513968204,20524974007324851,-8837299492848,-30573800142,11325620,3167⟩,20860423121633381856⟩]⟩

def back8 : Fraction := ⟨⟨-494431846126698051388318,-7961672980718346319674569,-29343930535561105935006826,3060194233143410775418781,14743895354703376924477620,4546369685488822156842,-72244811398335146354⟩,142693048609169865409⟩
def high8 : Fraction := ⟨⟨-274959648127615691520,-7067481278017464684,8301355091318457,99469424539548,52437455474,-49467584,-10663⟩,13906948747755587904⟩
def ann8 : C7 := ⟨-141,2177,82411,407099,-28084,-204078,-63⟩
def annHigh8 : C7 := ⟨2202548,-4571903,-48585418,151891341,-85229998,-11312182,4144⟩
def annUnits8 : Fin 6 → C7 :=
  ![⟨-1,-6139,-40131,-49343,-658,3360,189⟩,
   ⟨1,-5509,-75397,-115801,189882,-38388,-2863⟩,
   ⟨1,-23331,463953,-518805,163786,-18032,483⟩,
   ⟨-1,399,939519,-7054537,-2052239,-114079,-343⟩,
   ⟨1,16765,-276955,789411,509040,52430,-1589⟩,
   ⟨1,-88753,-13684391,549830519,-53938017,-2146095,15071⟩]
def leftEnds8 : Id → ℤ := ![-5244003003624,-925361624661,-348277421605,-38723000973,239314912295,630604344186,1752445794379]

set_option maxHeartbeats 6000000 in
lemma alg8 : Sound packet8 back8 high8 ann8 annHigh8 annUnits8 := by
  unfold Sound
  decide +kernel

lemma intervals8 : Brackets packet8.F.coeffs (leftEnds8) := by
  unfold Brackets
  decide +kernel

lemma fits8 : Fits 227 5 1 (-282) 13 packet8.F := by
  unfold Fits
  decide +kernel

def gate8_1 : Gate := mask 0x200000000000040000000000000000000000000000000000800000000000000000000000000000000000001000000000000000000000004800010000000000000010400000208000000000000000000000000000000000000001000000000000000000000000000080000000000010000000000

def chart8_1 : Chart :=
  ⟨![9,62,67,71,134,167,198],![184,25,10,209,20,132,39],![154,177,98,65,154,49,210],
   ![![77,54,191,66,52,17,198],
   ![131,86,157,124,79,42,134],
   ![154,18,19,27,87,32,24],
   ![34,37,68,12,14,56,122],
   ![166,201,153,159,174,200,114],
   ![209,115,186,49,33,66,96]],
   107,
   ![![1,3,3,3,4,4,0],
   ![3,3,3,4,0,4,0],
   ![4,0,2,3,4,4,0],
   ![4,1,4,0,2,2,0],
   ![0,2,4,1,3,0,0],
   ![4,3,3,4,4,4,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test8_1 : Test packet8 5 1025 211 21 chart8_1 allow gate8_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart8_2 : Chart :=
  ⟨![31,32,51,58,97,142,180],![132,37,42,101,16,85,95],![32,31,47,64,85,15,151],
   ![![3,136,36,14,56,148,142],
   ![111,22,63,165,88,128,114],
   ![17,158,177,105,15,1,130],
   ![89,133,48,135,71,158,71],
   ![76,85,98,15,138,76,15],
   ![58,4,10,43,129,128,123]],
   59,
   ![![1,2,2,2,3,0,0],
   ![1,3,3,1,4,0,0],
   ![0,0,3,1,4,0,0],
   ![1,4,2,0,2,1,0],
   ![3,0,1,4,0,3,0],
   ![3,3,0,2,1,1,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test8_2 : Test packet8 5 1025 181 18 chart8_2 gate8_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded8 : Row 227 5 1 (-282) 13 := by
  apply to_row fits8
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals8
  have hv := axis (F:=packet8.F) (by decide +kernel) he
  have hs := alg8.data hr u v hv he
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h0 : Necessary (packet8.columns r u v) 5 1025 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have h1 := test8_1.next hr he hs h0
  let : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  exact test8_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 9, coefficient 227, lattice index 13 -/

def packet9 : Packet :=
  ⟨⟨-3439,48874,216993,-602280,-1066345,874482,619031,-98508⟩,1,
   ⟨⟨-2561541764775571606608599120,-3978474104672339702573832,3056556323933638782435,-250280078094060444,-50399575207474,2650720724,57643⟩,360096105702785477104801088⟩,
   ![⟨⟨2141207973839283621727448548,2430310070768148290184783,-4285135743556590034211,400736752429140954,70914859689434,-3850290909,-82919⟩,360096105702785477104801088⟩,
   ⟨⟨-488631880687561488167688668,-2244586572548377582916485,-414422581425236649006,68649218267328646,11794745797020,244428171,1126⟩,360096105702785477104801088⟩,
   ⟨⟨6066974346626199744418560272,7714312979706411707293200,-6083499457434223532515,427589073649084556,95624034067966,-4813936324,-105943⟩,180048052851392738552400544⟩,
   ⟨⟨-425952719929351597547877232,65024339310876552177712,-1526091832217190413331,650031054144909936,56188969840622,-4537007256,-89343⟩,180048052851392738552400544⟩,
   ⟨⟨90023095862704454901712080172,208809977592176236860617113,29923651125611274636072,-10036454234451013742,-752195908243704,60249378457,1180900⟩,360096105702785477104801088⟩,
   ⟨⟨51638006531204629101125636156,-17049542884620849339963727,-6398329179953770227319,1263184146151927878,94230407036306,-12040717795,-223523⟩,360096105702785477104801088⟩]⟩

def back9 : Fraction := ⟨⟨-90330590865063991903039533,1249909245728237410934973420,3369802763127470439870112109,1800382724674085687213736385,69354971042167548771881111,-422380548336385335826400,-1403160226988413946642⟩,1890380412205869372542⟩
def high9 : Fraction := ⟨⟨-2731360070350440196414956156,-4246150470057135383454573,3207058839053333314482,-161835283478269130,-46615547593764,2147172067,48422⟩,360096105702785477104801088⟩
def ann9 : C7 := ⟨-3439,115423,-817901,-2373861,-1282064,-49434,301⟩
def annHigh9 : C7 := ⟨98508,-12610633,105506870,-135579451,38349822,-1229746,6944⟩
def annUnits9 : Fin 6 → C7 :=
  ![⟨-1,-6139,-40131,-49343,-658,3360,189⟩,
   ⟨1,-5509,-75397,-115801,189882,-38388,-2863⟩,
   ⟨1,-23331,463953,-518805,163786,-18032,483⟩,
   ⟨-1,399,939519,-7054537,-2052239,-114079,-343⟩,
   ⟨1,16765,-276955,789411,509040,52430,-1589⟩,
   ⟨1,-88753,-13684391,549830519,-53938017,-2146095,15071⟩]
def leftEnds9 : Id → ℤ := ![-59242548977597,-9070036649556,-3418389019813,-472144572229,2125186607599,5704392691786,15499539919807]

set_option maxHeartbeats 6000000 in
lemma alg9 : Sound packet9 back9 high9 ann9 annHigh9 annUnits9 := by
  unfold Sound
  decide +kernel

lemma intervals9 : Brackets packet9.F.coeffs (leftEnds9) := by
  unfold Brackets
  decide +kernel

lemma fits9 : Fits 227 13 1 (-6878) 415 packet9.F := by
  unfold Fits
  decide +kernel

def gate9_1 : Gate := mask 0x80000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000000000000008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000800000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000400000000000000000000000000000000000000000000000000000000000000000000000000400000800000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000100100000000000000000000000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000020000000000000000000040000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000001000000000000040000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000040000000000000004000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000020000000000040000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000008000000000000000000000000000010000000000000000000000000000008000000000000008000000000000000000080000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000004000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100000000000000000000000000000000020000000000000000000000002000000000000000000000000000000000020000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000

def chart9_1 : Chart :=
  ⟨![25,46,68,122,127,149,174],![13,83,86,55,142,145,158],![207,2,186,100,82,82,95],
   ![![198,54,66,191,17,52,77],
   ![134,86,124,157,42,79,131],
   ![24,18,27,19,32,87,154],
   ![122,37,12,68,56,14,34],
   ![114,201,159,153,200,174,166],
   ![96,115,49,186,66,33,209]],
   171,
   ![![2,6,1,2,6,5,0],
   ![4,2,1,4,5,4,0],
   ![6,1,4,4,6,6,0],
   ![0,2,0,2,0,3,0],
   ![2,1,0,4,0,2,0],
   ![0,4,6,6,6,2,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test9_1 : Test packet9 7 26263 211 15 chart9_1 allow gate9_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart9_2 : Chart :=
  ⟨![195,209,289,372,749,887,893],![193,864,374,244,79,495,206],![322,748,342,632,377,86,219],
   ![![180,532,355,897,767,47,60],
   ![12,901,283,397,711,968,600],
   ![550,75,587,218,725,889,509],
   ![555,185,151,506,89,843,32],
   ![724,605,305,518,685,952,827],
   ![980,874,659,655,677,902,362]],
   105,
   ![![3,0,4,3,4,6,0],
   ![2,4,0,6,5,5,0],
   ![2,4,1,1,6,1,0],
   ![1,2,1,0,6,4,0],
   ![0,1,3,3,6,6,0],
   ![5,0,1,3,5,4,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test9_2 : Test packet9 7 26263 1009 72 chart9_2 gate9_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded9 : Row 227 13 1 (-6878) 415 := by
  apply to_row fits9
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals9
  have hv := axis (F:=packet9.F) (by decide +kernel) he
  have hs := alg9.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet9.columns r u v) 7 26263 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have h1 := test9_1.next hr he hs h0
  let : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  exact test9_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 10, coefficient 251, lattice index 11 -/

def packet10 : Packet :=
  ⟨⟨1206,-39515,-149016,735910,1306200,-1561476,-1281728,244360⟩,1,
   ⟨⟨50899161228702628375789056,106086313406564718153408,-10438463963087692992,-67443458252016816,6674639393160,2390133991,-58229⟩,2581889655189298817009664⟩,
   ![⟨⟨-303833284207527772827648,1409609745817899589440,104043036464675136,-394499859287904,-102703635360,-11666033,331⟩,1290944827594649408504832⟩,
   ⟨⟨-243083651971557351658131648,1330748981749366031098368,-390840701361100489008,-375084226303509312,45744409413837,12745157360,-315685⟩,1290944827594649408504832⟩,
   ⟨⟨-56696705333281412034797952,203816597845485976959168,379247537595301820064,80207413950977424,-26701690650894,-4304127025,113177⟩,2581889655189298817009664⟩,
   ⟨⟨-245113479410075510526491904,-180576153655530201110592,160468717670328237120,67258196282271600,-11630601624876,-2487868193,63127⟩,860629885063099605669888⟩,
   ⟨⟨-14189050018224493294042944,66347886638230850996928,39369706140579813648,-50704530460216416,2524532287527,1629711941,-38566⟩,1290944827594649408504832⟩,
   ⟨⟨-305604215580116291295176064,1127630797689566129018688,2083422715929584217288,439041139345070208,-146463729383565,-23453063800,617189⟩,322736206898662352126208⟩]⟩

def back10 : Fraction := ⟨⟨3116227627528193411185,-19069561608880272948512,28480683037977929318623,-10875125724061058998691,501320709600598330352,-5561260752687849467,14174189352493990⟩,77155142079237047⟩
def high10 : Fraction := ⟨⟨9074986673161562533287360,-28918520424954738961344,-17879590919580835824,25491774358892592,-1061148415149,-785631451,18494⟩,645472413797324704252416⟩
def ann10 : C7 := ⟨1206,103453,-821660,1748467,-754922,35231,-392⟩
def annHigh10 : C7 := ⟨-244360,-1873928,-3110716,633500,797986,-171486,231⟩
def annUnits10 : Fin 6 → C7 :=
  ![⟨1,161,2219,-170849,-177121,-2009,77⟩,
   ⟨-1,4459,59255,-527891,673890,98168,1239⟩,
   ⟨-1,2709,-373464,-3254314,-4709831,105595,-679⟩,
   ⟨-1,-25697,-1086848,6568282,-117985,-90601,35⟩,
   ⟨-1,-21679,99498,641816,660135,-25123,-511⟩,
   ⟨-1,57617,-19759425,-65414853,-43899422,14465612,-21791⟩]
def leftEnds10 : Id → ℤ := ![-6159194826173,-2416995852910,-928473754144,196657155036,1521567423064,4219363104316,43082076750808]

set_option maxHeartbeats 6000000 in
lemma alg10 : Sound packet10 back10 high10 ann10 annHigh10 annUnits10 := by
  unfold Sound
  decide +kernel

lemma intervals10 : Brackets packet10.F.coeffs (leftEnds10) := by
  unfold Brackets
  decide +kernel

lemma fits10 : Fits 251 11 2 2412 (-257) packet10.F := by
  unfold Fits
  decide +kernel

def gate10_1 : Gate := mask 0x10000000000000000000400000000000000000000060000080000000000000008000000000000000000000000000000000000001020010000000001000000000200000000000000000080000401100000000000000000100000000000044000000100000000000400000000000000000000000000000000000000000000000000000000000002000000008040000000000050000000000000010000080000800004000000000000000000000000000000000001000000000001000000008000000000000000000000000000000000000000000002000010000000000800000000000000000000000000000000000000000000000000020000000000000000000000020000000000000c00000000000000200000000000000000040000000000000000000000000000020000000000020004800000000000000000000010080000000000001000000000000000000810000300001000000000000001000000000000800004000002000004000010000000040000000000040000000001100001001000000000000000000000000000000000080000000004000080000004000000000000000000040000000000100000408000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000001000000000404000080020100000000000080008000000000000200000003000201000000000008000000000000000000000000000000000002000000000000001100040000020002000000000200000002000400080000000400002000000000000000000000000000000000000000000000000000000000000000020000000000000000000800000000000000001000000000000000400050000000000002000000000000001000000000000080000010000000000000000000000010000000200000000000000000000000000240000000000800000000000000400000000000000410000800000010080040000000000000000000000000000204000004000000200000000000000000080000000000000000000000000200000000000000000000000400000000000000000000020000000010000000800000040000002000000000000000000000000000000000000000008000000000000000400000000004000000000000000000000044000000000040000000000000000000000000000000000000000000000000000000000004000000000000000000000200010000400000000000000200000000800080000800000000000001100001000000000000000000000000000000000801008000000000400002084802000000080000000200000201000000001400000008001000000000000000000000000000000000000000000000000001000000020200000000000000000000000000000000000000000000200002400000000001000400004080000080100008000000000000000000004000000000000030000000000000000100000000000000010080000000000000080000000000100000000000000000000000000000000000000000000000000000010000000000040000000200000000000100000000000000000000040000000000000000000000000000000000000080000210000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000010000000000000000000000000000400000000000000000000000000000000000800000004000080000000000000000000000000000080040000000000000000000000100000000040000000000000001020010000200000000000200000000000000000000001000000000100000000000000800000040000000000000100000000000008000000000000000000000000000000100400400004000000000000000180400000000100000000000000000000000000404000000800040000120000000000000000000200000000000000000000004000000800000000800000000000000024040000000100008000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000080000000000000000400004000000000000000000000000000000000000400080000000000000000000000000000000000000000005000000000000000100000600040000000000001100000000000004000000000000000000000000000000000000000000010000000100000000100000000000180000200000000000400000050000000c0000004000000000000000000000000000000000000400000000080000000000004000000041000000000000000000000040000000000010000000000000800000000000000000010000000000000000080040000002000000000000000000000800000002200000000000010000000000000000000000000000001000400000000001000000000000000000000008000000000001000002010200000000000000400004000000000000000000000800000000000000200002008000000000000000000000000040000000000000000000000000000004000000000000000000000804002000000000000000000000000000000000000000000000000000000000800008000000000008000020000000000000000000000020000000000800600000000000000000000000000000000000000000000000000000000004001000000800001000000000000000002000000000000001400000040000000000000000000000000000000000000000000000001000000000004000000000100000000000000000000000000102000000000000000000040000008200001000000008000000000000000000000000000000000000000000000000000000000400008000003080000000080000000004040000000000080000000000020c00080000000020002000000000000000000000000000000800000801000400060000040000000000000000000080000000000800000000000000080000900000000000000000000000000000000000010000010000000000000000000008000000000000040000200000000000000000000000000000000000010000000000000800000000000000400000000000020000000000000000004000000000000000000000000000000204000200000010000000000000040000000000102110000000000000900000000000000000000000020000000000000000001000081000000000000080000800000000000000000000000000000000400040000000000100000000000000100000000000000000010000000000004004000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000080000000000000000100000000000000000000000000000000000000018000000040000000000000000000000000000000020000000000000081004000100040000000000080000000200000000000000000000000000000020000000000000000000000000000000004002000000000000000800220800000020001000080008001000000000000000000000200022000000000000000400004000000000000000000000000400000008000000000000000020000240000000000000000000000080014100000001000008000000020000001000000080000000000000000001000000000000008080000000010000040000000000000004020000000000000000000200000000000000000000000000000000000000000000000080000000000000000000000012000000000000000000800000000000000000000000000000000004000000000000000000000000020000000000000000000000000000000010000000000000000000000000800000000000000000000000000000000000200000010800000000000000000000000000004000040000000000000000000008100000000000000002000000000000100000000000000000200000000100000000000000000000000000000000000000000000000400000020400000004000000000000000000000000000000000000008000402000000000000000000000004000000000010000000000000000000000004000000000800000000100000020000000200000000000000000000000008004000000000000000800008000000000002010000000100000000000000000040000000000000000000000000000810000000000000000401000000800200000000000000000020000000008802000000000400000000000000000002000100000000000000000000000000800000000000000000000000000400000000000000000000000000000100000000000000000000000000000000000000000000020000000001040000000000000000000000200000010000000000000000000000180000200008000000400000000000020000000000000000000000000000000000000000000004000000000800000040000000000020000200000000000000000000000000000000000000000000000000000000000000008000000000000000000200000000010000000000005000004000000200002000000000000000000000000000000000000000040800048000000000000000001000000000000200000000000000000001000000801000000000004000000000000000000000000000000002000020102004000000000000000000000000000000000014000008040800000020000000000008200000020000000000800000000000000000800000020000000004000000000000000100000000000000000000000000000000000040000200000000000000220000000008004000000000000000000000000000000000000000000000200800000000000020000000000000000000000000000000000000000004800000000010000000000000000100400000000000000000200000000010800000002000400000102000000000008008080000000000000000000000000000000400000180000800000004000000800000000000000000000000000000000000060400000000000804000000001800000004000000000040020000000000000000000000000000000000000000000000000000000000000000020000001400080000004000000000000000000000000000080010000000000000000000000000000000000000000000000000000000000000002008000000000000000040000000000000180020004000000000002100000000000000800000000000000000000000000000000000000000000000001000000000020000020000000201000000100000000000000400000000000000001000000000000800040020000000000000000001000000000000001000000000000000010000000000000000000000000800000000000440000000000008000000000000000000008040000000000002000000000008000000000000000010200000200000804004000000000000000000000000000000000000000010000000000000000000001004000080000000000004400000000000000000040000000000010000000000000000000000020000002000020000000000000000000000000000000000001000000000004000000000200000040800000000000000000000000000000102000000000000000000000000040000200000000000000000000010000800021000000000000000000000002000000000220000000804000000000000000000000000000000000001000440000000020000200000100040000000000004000000080000000002004000000020000080000000000000000000000004000000000004001000010000000000000000000000000000000000000000000000040000004000010000020000000000000004050000000004000000000000000000000000000200000000000001800014010000000000000000000000040000100000000000000000080001000008000000000a00002000000000080002000000000400000000000000000200000000000000000000000008000000000000000000000000000000008000000000000000000000000000000010000000000000080000000000000000000000000000000000000000000000000000000002000000000000020000000000000000000000000000002010000000000000000000000000000000100000000000000000000000400000000000000000000000000004000000000000000000000000000004020000000000000000000000000000000000000000000000000000000000010000000200010000000000000000000002000004000008000010000000040000002000000000000000000000000000000000000000000000000000000810408000000000000000000000000088000000000020000000000000000000000000000000000010040000000480000000000004000100000000000000000000000204002200010000040000000000000000000018000000000000000080000000002008000000000400020000000000000000000000000000000000000800000002000000000400000000000000001000000000020000000000000000100008000000000000000000000000000000000000000000000000000004100000000000000000000000000008000000000000000000000000200002000020000000000000000000000000000000000000000000000000000800000000000000400000000000000000000008000080000800000000000000000000000000000000000010000000000000800000

def gate10_2 : Gate := mask 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000002000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000080000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000020000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000100000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def chart10_1 : Chart :=
  ⟨![93,282,295,339,405,582,615],![464,174,168,97,320,289,71],![139,44,585,108,304,101,429],
   ![![623,496,112,302,404,62,560],
   ![252,289,463,535,128,4,385],
   ![366,127,513,234,603,485,328],
   ![9,285,650,15,419,596,627],
   ![611,34,607,453,581,218,643],
   ![222,576,407,300,344,293,538]],
   307,
   ![![5,3,3,1,1,3,0],
   ![6,0,4,4,1,1,0],
   ![5,6,2,5,6,1,0],
   ![6,3,3,4,1,6,0],
   ![4,1,6,6,2,0,0],
   ![2,0,2,6,6,6,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test10_1 : Test packet10 7 39391 659 47 chart10_1 allow gate10_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart10_2 : Chart :=
  ⟨![399,530,694,880,2222,2338,2342],![2884,1084,2692,550,636,2214,711],![735,564,709,2190,2298,1294,1635],
   ![![1033,1880,2543,492,1047,2538,2434],
   ![2519,928,2505,1440,404,2378,631],
   ![303,2553,2611,2337,1731,1763,1425],
   ![303,1047,347,2147,316,2023,2815],
   ![222,330,2109,2590,2448,1732,113],
   ![1134,60,1971,2386,2535,814,847]],
   2474,
   ![![4,0,5,6,5,5,0],
   ![4,5,6,5,5,0,0],
   ![3,4,5,2,4,4,0],
   ![0,4,3,2,2,0,0],
   ![2,2,3,5,4,1,0],
   ![3,3,2,1,3,4,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test10_2 : Test packet10 7 39391 3011 215 chart10_2 gate10_1 gate10_2 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart10_3 : Chart :=
  ⟨![439,1482,2111,2138,2484,2853,3109],![1596,656,512,1388,2338,82,1669],![2964,774,654,1679,87,3014,1891],
   ![![1221,1279,347,1903,1597,3199,1048],
   ![2384,3450,940,2205,489,824,2697],
   ![550,779,658,570,1945,837,2454],
   ![1553,1873,731,2032,401,132,357],
   ![360,2907,1142,1461,1051,1048,3213],
   ![1213,3266,2638,2968,1427,1938,1227]],
   1974,
   ![![1,6,4,5,0,2,0],
   ![2,1,3,6,5,1,0],
   ![4,3,3,2,6,4,0],
   ![3,6,1,0,1,0,0],
   ![5,3,4,6,3,3,0],
   ![6,0,1,4,4,1,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test10_3 : Test packet10 7 39391 3557 254 chart10_3 gate10_2 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded10 : Row 251 11 2 2412 (-257) := by
  apply to_row fits10
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals10
  have hv := axis (F:=packet10.F) (by decide +kernel) he
  have hs := alg10.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet10.columns r u v) 7 39391 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 659) := ⟨by norm_num⟩
  have h1 := test10_1.next hr he hs h0
  let : Fact (Nat.Prime 3011) := ⟨by norm_num⟩
  have h2 := test10_2.next hr he hs h1
  let : Fact (Nat.Prime 3557) := ⟨by norm_num⟩
  exact test10_3.last hr he h2

end Septic


namespace Septic

/-! ## Row 11, coefficient 251, lattice index 19 -/

def packet11 : Packet :=
  ⟨⟨21140,56091,-553602,-1107925,591920,1276317,132790,-78787⟩,1,
   ⟨⟨21636337185570221066485976800000,-4241109910589548548867840000,-203756515897560532788000,9041854601146894800,276114142976035,-1097263069,-22874⟩,1068233176682946473078118400000⟩,
   ![⟨⟨157442598389356290536785526400000,14319222148285913574747360000,-872089409555575612464000,-12497530427451714400,491144681066900,482622903,-34007⟩,4272932706731785892312473600000⟩,
   ⟨⟨-37972653851631307477279273600000,4137024037031171779437280000,1298327747924504146416000,-12827400382722156000,-3402234143830900,5602760191,278921⟩,4272932706731785892312473600000⟩,
   ⟨⟨14010277437890862877207099200000,4647161522194117291014048000,351257636072121957371200,-3278809411155759040,-250166825911534,517883303,18827⟩,427293270673178589231247360000⟩,
   ⟨⟨-180879170963587049269613164000000,37620731992714166353811040000,1734621306362822879428000,-79869069363853243600,-2397151410939635,9598652686,198501⟩,1068233176682946473078118400000⟩,
   ⟨⟨-37852917612469640232855520000,2711819206322849880992000,2168183439164003178400,177813488356577360,2979733648269,-13736590,-239⟩,213646635336589294615623680000⟩,
   ⟨⟨-761680824530455019122848395200000,29315830258776221890431520000,29011727395368348408232000,1847174566984871129600,25047822629493370,-202416447961,-2544861⟩,2136466353365892946156236800000⟩]⟩

def back11 : Fraction := ⟨⟨-1054716622574116210759757,-4070443531600718092713256,2630172155981077994160490,2211407711639374829070910,-96093106357394818595,-1318076029025883266314,-10477990963348195429⟩,1794332761621808687⟩
def high11 : Fraction := ⟨⟨-30435580322819731289533004800000,6520454075569663808598880000,300773665949836747584000,-14350411887055344800,-432124383592720,1592502359,35149⟩,4272932706731785892312473600000⟩
def ann11 : C7 := ⟨21140,181993,335804,-294350,-211050,35,126⟩
def annHigh11 : C7 := ⟨78787,-914445,3222422,-2632028,-2276365,-149569,231⟩
def annUnits11 : Fin 6 → C7 :=
  ![⟨1,161,2219,-170849,-177121,-2009,77⟩,
   ⟨-1,4459,59255,-527891,673890,98168,1239⟩,
   ⟨-1,2709,-373464,-3254314,-4709831,105595,-679⟩,
   ⟨-1,-25697,-1086848,6568282,-117985,-90601,35⟩,
   ⟨-1,-21679,99498,641816,660135,-25123,-511⟩,
   ⟨-1,57617,-19759425,-65414853,-43899422,14465612,-21791⟩]
def leftEnds11 : Id → ℤ := ![-117660688256212,-39130943214330,-19833096627287,-7820502909229,4177210307805,23389044882874,100787975816375]

set_option maxHeartbeats 6000000 in
lemma alg11 : Sound packet11 back11 high11 ann11 annHigh11 annUnits11 := by
  unfold Sound
  decide +kernel

lemma intervals11 : Brackets packet11.F.coeffs (leftEnds11) := by
  unfold Brackets
  decide +kernel

lemma fits11 : Fits 251 19 7 42280 17 packet11.F := by
  unfold Fits
  decide +kernel

def gate11_1 : Gate := mask 0xe0000010000442000000000040020000200000c0c0020000000000200108200b00001000010000000080010000000000921008008400000200c00110020800000000800009000200000004000000c802000000011000040000000000900000000400404000000800000800000000400200a008100012000808022000014002004004520800000008010020008000000000000004014180200100210000200200220010110804400000000204820100400804009042020000040000004a0210000010c0124108104000000404002000006000482020000000000000020100000080002000000000000c8000808040080020404000000100100040000804000020300002800000001000808000001002000000000000222840420000860002000000000800182004044000000010000004541402208080380000008010410101000000200004000800800080008400020010800060001000020800000000004040000000280c00008000000000032004900100010000100408011000004000088000000100000000900000008080802000001000402001000004026008800000008d0000012040040020000010000000002100202180000000000000000000822000030800000000000420010000000000010100408c0000200000020c020000100004220211000040000600000000000008041090050000820000000080040009001021004000000000000000100800100120042000020000020410001210008011080000008000020000400010400000a0003000082040090000321800004c0080000014080002000000020008005020080000000000000000122000000810000080000000000000080100000001840210000001004000000400044014000000040000000000010140000800010083000000001400000008000000030400042001000800010000000c0040a88402c02000000000a000012008000100080000400000010000000200002100000109200000000304000008000100380304000202100001000a40080020000000000000044002000000010000000080000009000004c20000c48400000480200000000080044824000001410010380000008000082400402101044000000000010100000002010004000000008001000200000000000200080400000100c008010481200000400300002000020080400000000000000014040001800000200004000004002000400000000000004000080300000000200100000040010010280020000490180001000008400140020000000108081a2080000a000000000000000000000100002000002008000012000204000000010000000000100000010000440

def gate11_2 : Gate := mask 0x20000000000000000002000000000020000000000000000000800000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000200000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000400000000400000000000000000020000000000000000000001000000000800800000080000000000000000000000000000000000000000000000000200000000000000000000040000000000000000000000000000000000000000000000000000110000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000004000002000000000000000000000100000000000000000010000010000000000000000000000000000000800000000000000000000000000000000000000000000040010000100800000000000000000000000000000000000040000000000000000000000020000000000000000000000000000000000000010000100000000000000004000000040000000000000000000001000000000000000000000010000000000000000000000020000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000004000000000000000000000000000000000000000000000000080000000004020000040000000000100000000000000000000000000000000000000000000000000000001000000010000000000000000000000020000000000000000000000000001000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000

def gate11_3 : Gate := mask 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000001000000010000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def chart11_1 : Chart :=
  ⟨![52,68,83,149,322,345,586],![218,470,556,93,564,175,515],![475,497,42,292,502,110,360],
   ![![475,578,373,283,548,50,20],
   ![570,527,459,121,543,94,53],
   ![451,193,433,540,306,338,221],
   ![557,371,312,587,302,372,469],
   ![576,597,66,460,594,266,356],
   ![419,34,588,205,95,362,255]],
   432,
   ![![4,1,3,3,4,0,0],
   ![2,0,0,3,2,0,0],
   ![4,2,2,1,0,0,0],
   ![1,1,2,4,0,4,0],
   ![2,3,1,2,0,0,0],
   ![3,2,1,2,4,2,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test11_1 : Test packet11 5 7788 601 60 chart11_1 allow gate11_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart11_2 : Chart :=
  ⟨![12,155,168,189,332,639,806],![631,108,724,409,697,147,75],![71,150,168,660,801,169,288],
   ![![451,450,431,530,447,422,436],
   ![319,227,4,212,579,405,259],
   ![802,499,54,355,360,186,45],
   ![226,802,525,730,72,194,660],
   ![327,257,725,669,141,4,10],
   ![627,561,89,715,418,267,461]],
   339,
   ![![1,1,0,0,1,0,0],
   ![0,0,2,1,1,0,0],
   ![0,4,1,3,2,0,0],
   ![4,0,4,4,0,0,0],
   ![2,1,2,1,2,3,0],
   ![3,3,0,4,1,2,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test11_2 : Test packet11 5 7788 811 81 chart11_2 gate11_1 gate11_2 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart11_3 : Chart :=
  ⟨![271,646,1119,1225,1234,1554,1583],![590,701,1289,1135,1632,1495,1380],![74,294,1372,1698,1092,389,748],
   ![![104,1062,755,398,96,627,743],
   ![1137,483,20,254,1659,1761,1171],
   ![821,897,21,1202,1603,445,1483],
   ![1644,1740,1340,98,1245,734,888],
   ![1418,1719,304,1390,1597,68,1739],
   ![1854,1273,1262,1802,1926,1451,637]],
   1817,
   ![![3,2,3,0,3,1,0],
   ![4,4,4,3,2,4,0],
   ![4,1,1,4,3,3,0],
   ![1,2,3,4,1,3,0],
   ![3,4,1,0,0,2,0],
   ![2,4,0,1,4,1,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test11_3 : Test packet11 5 7788 1931 193 chart11_3 gate11_2 gate11_3 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart11_4 : Chart :=
  ⟨![131,962,1615,1745,2359,2650,3109],![1770,109,1737,3017,1140,164,362],![737,1121,146,2973,26,1702,2532],
   ![![1880,1611,1813,1268,543,621,1550],
   ![2754,1355,90,2903,1197,2882,64],
   ![1220,2709,2549,1983,2475,357,1870],
   ![624,647,1522,1181,2419,3030,3026],
   ![1950,3056,370,642,3118,315,423],
   ![357,1863,1810,112,734,2658,1773]],
   190,
   ![![1,2,3,0,2,4,0],
   ![4,1,2,2,0,3,0],
   ![2,0,0,0,0,0,0],
   ![2,4,2,1,1,3,0],
   ![2,2,4,0,3,0,0],
   ![0,1,1,0,1,1,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test11_4 : Test packet11 5 7788 3121 312 chart11_4 gate11_3 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded11 : Row 251 19 7 42280 17 := by
  apply to_row fits11
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals11
  have hv := axis (F:=packet11.F) (by decide +kernel) he
  have hs := alg11.data hr u v hv he
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h0 : Necessary (packet11.columns r u v) 5 7788 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 601) := ⟨by norm_num⟩
  have h1 := test11_1.next hr he hs h0
  let : Fact (Nat.Prime 811) := ⟨by norm_num⟩
  have h2 := test11_2.next hr he hs h1
  let : Fact (Nat.Prime 1931) := ⟨by norm_num⟩
  have h3 := test11_3.next hr he hs h2
  let : Fact (Nat.Prime 3121) := ⟨by norm_num⟩
  exact test11_4.last hr he h3

end Septic


namespace Septic

/-! ## Row 12, coefficient 253, lattice index 13 -/

def packet12 : Packet :=
  ⟨⟨4320,-40859,-291018,538265,1537900,-826917,-965146,96919⟩,1,
   ⟨⟨138293322889857010237440000,-320412041353671081984000,-48120376350855168000,2275216955781120,444892649328,6440263,-245⟩,51980328150797459128320000⟩,
   ![⟨⟨-1271042351198538773299200000,1323718856917554954240000,-27087457254653952000,-11474464105728000,398398815360,22950811,-449⟩,1559409844523923773849600000⟩,
   ⟨⟨-4389862040246386320998400000,1323718856917554954240000,-27087457254653952000,-11474464105728000,398398815360,22950811,-449⟩,1559409844523923773849600000⟩,
   ⟨⟨-243224425067659804016640000,-313017422055497662464000,64286785712495001600,8426069556480000,-733855536192,-27671855,637⟩,34653552100531639418880000⟩,
   ⟨⟨-16429158349928324687462400000,-2413278745622886481920000,1342532524451751936000,97608149929036800,-13486618654200,-422063401,10499⟩,389852461130980943462400000⟩,
   ⟨⟨331514093915364497817600000,-724949970993302077440000,-235190656249233408000,30205515933849600,13403285812800,305485891,-9209⟩,519803281507974591283200000⟩,
   ⟨⟨4902568700452654282113024000000,746957525969450185850880000,-404935623748414338048000,-30145392845212147200,4033634393850300,128072541347,-3166453⟩,194926230565490471731200000⟩]⟩

def back12 : Fraction := ⟨⟨683115895349545226173,-180517914848838540911360,22320041024731556844008,-508204718270604469222,-16071177663469050191,583429821479597462,-3202381796027281⟩,703320798037933127⟩
def high12 : Fraction := ⟨⟨1071803072393254010880000000,-1510303113159972618240000,-2715088607333646336000,-123217628758272000,32891108028480,950549987,-24793⟩,1559409844523923773849600000⟩
def ann12 : C7 := ⟨4320,-2087533,56120960,-6937448,158662,4991,-182⟩
def annHigh12 : C7 := ⟨-96919,466329549,7235527348,970994598,14382459,-314433,-1757⟩
def annUnits12 : Fin 6 → C7 :=
  ![⟨-1,91,189,-49,-70,0,7⟩,
   ⟨1,-189,567,1071,630,168,21⟩,
   ⟨-1,4739,-39130,-17612,8323,315,-49⟩,
   ⟨-1,-5131,-18459,2345,24248,3234,105⟩,
   ⟨1,79205,1493268,-1437814,-17087,18809,-525⟩,
   ⟨1,49777,1216586,-93454564,179328709,2540461,-26453⟩]
def leftEnds12 : Id → ℤ := ![-22666769051985,-8013982715561,-3062864980411,406904761672,4223682104323,11211886397686,58760143484273]

set_option maxHeartbeats 6000000 in
lemma alg12 : Sound packet12 back12 high12 ann12 annHigh12 annUnits12 := by
  unfold Sound
  decide +kernel

lemma intervals12 : Brackets packet12.F.coeffs (leftEnds12) := by
  unfold Brackets
  decide +kernel

lemma fits12 : Fits 253 13 1 8640 (-317) packet12.F := by
  unfold Fits
  decide +kernel

def gate12_1 : Gate := mask 0x2000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000008000000000000000010000000000000000000000000000000000000000000000000000000000008000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000800000000000000000000000000000000000000000000000004000000000000000000000000000010000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000080000000000000000000000000000000000000000000000000401000000000000004000000000000010000000000000000000000000000000000000000000000001000000000000000080000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000002000000000000000000000000800000000000010000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000800000000000000000000000001000000000000000002000000000000000004000000000000000000000000000000000000000000000000000000000004040000000000000000000000000000000000000000000000000000000000000000000000000004040000000000000002000000000000000000000000000000000000000000000000800000000000080000000000000002000000000000000000000000000000000000000000000000802000000000000000100000000000040400000000000000000000000000000000000000000000010040000000000000002000000000000400000000000000000000000004000000000000000000000000000000000000000400000000000000000000000000000000000004000000000000000000000000020000000000000400000000000000000000000000000000000000080000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000800000000000002000000000000000000000000000000000000000000000000200000000000000010000000000000040000000000000000000000000000000000000000000000004000000000000002200000000000040000000000000000000000000000000000000000000000000100000000000002000000000000000000000000000000000000000000000000000000000000000002000000000000040000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def chart12_1 : Chart :=
  ⟨![18,63,66,98,120,136,175],![233,113,105,207,242,12,189],![214,220,230,207,101,71,263],
   ![![117,150,234,81,215,265,55],
   ![115,148,232,79,213,263,53],
   ![244,269,95,115,10,148,11],
   ![86,41,219,45,256,167,205],
   ![194,82,15,83,240,4,188],
   ![146,88,73,87,253,161,74]],
   249,
   ![![6,1,3,6,5,1,0],
   ![3,0,6,4,6,2,0],
   ![3,1,1,4,0,5,0],
   ![1,0,0,2,0,4,0],
   ![1,3,1,5,4,5,0],
   ![3,0,6,3,3,0,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test12_1 : Test packet12 7 26253 281 20 chart12_1 allow gate12_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart12_2 : Chart :=
  ⟨![6,8,443,564,941,1154,1259],![856,707,223,981,909,25,672],![745,627,282,1054,1021,711,954],
   ![![94,1218,1246,1163,606,499,379],
   ![92,1216,1244,1161,604,497,377],
   ![99,345,414,1234,329,1183,354],
   ![507,1004,251,259,659,352,772],
   ![844,872,721,261,937,1293,809],
   ![388,1116,959,775,4,507,553]],
   98,
   ![![4,3,5,1,0,1,0],
   ![3,5,1,5,3,0,0],
   ![4,2,2,4,6,6,0],
   ![0,4,5,4,3,3,0],
   ![5,3,5,1,3,0,0],
   ![5,1,1,4,4,6,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test12_2 : Test packet12 7 26253 1303 93 chart12_2 gate12_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded12 : Row 253 13 1 8640 (-317) := by
  apply to_row fits12
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals12
  have hv := axis (F:=packet12.F) (by decide +kernel) he
  have hs := alg12.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet12.columns r u v) 7 26253 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 281) := ⟨by norm_num⟩
  have h1 := test12_1.next hr he hs h0
  let : Fact (Nat.Prime 1303) := ⟨by norm_num⟩
  exact test12_2.last hr he h1

end Septic


namespace Septic

/-! ## Row 13, coefficient 265, lattice index 18 -/

def packet13 : Packet :=
  ⟨⟨13256,143472,-127764,-1504440,-946890,1149876,687897,-13034⟩,1,
   ⟨⟨11771373611509026019215496372486144,-48411353402349343233656166854656,443533072885367658972656640,308916448625659352800000,3460903405304051840,-172299744453116,-1268287771⟩,426567855770314306418212864000⟩,
   ![⟨⟨-1438844365049022192123951972352,-233686661665816452167811072,-16884323744862747048960,-579985018631836160,1157071699840,415185568,2683⟩,426567855770314306418212864000⟩,
   ⟨⟨-7253436688090699606163556401152,-857504383187128426254303232,97163056482581353600000,13066473211010401280,104996393566400,-7513213792,-53367⟩,853135711540628612836425728000⟩,
   ⟨⟨127798076874368935807221144485888,15306349877467756315919269888,-1009437217399505480535040,-115857392277186810880,-682564155685440,62342929488,431713⟩,853135711540628612836425728000⟩,
   ⟨⟨-12253988073562226904377630130176,-1508112106375725677566672896,97748572996231493626880,11503142119606312960,72767198479680,-6249930576,-43521⟩,121876530220089801833775104000⟩,
   ⟨⟨-1103339573430125825068617760768,4292786790892482128989130752,927598465901768035415040,46545356059601038080,-32407836124160,-27890172268,-179423⟩,426567855770314306418212864000⟩,
   ⟨⟨199161943690778352104159051776,-744230453059847785504342016,15864702375475922777088,4057592052277650432,-8327834802112,-1544058432,-9043⟩,170627142308125722567285145600⟩]⟩

def back13 : Fraction := ⟨⟨31801062515438960156595006230064,648821440026126631435487618856900,4736931015395660719266778825796700,13172733326815601238041371913300954,5980894991848146107246791320212528,280807389295834576002921826869198,-419447788024763555810420792⟩,262551732467787288647852443⟩
def high13 : Fraction := ⟨⟨-1933258615681378018480310669410304,7950744886248437814848459431936,-72842623371617257891824640,-50734299116118439718400,-568395700049099840,28297289258456,208294651⟩,121876530220089801833775104000⟩
def ann13 : C7 := ⟨-13256,-385208,-4037508,-18590932,-34737568,-14415540,-669469⟩
def annHigh13 : C7 := ⟨-13034,-5298363,-38287732,377598193,-542994662,15512000,384874⟩
def annUnits13 : Fin 6 → C7 :=
  ![⟨1,1195,-8310,-15712,-6351,-785,-11⟩,
   ⟨1,3553,11611,5489,-1082,-264,-1⟩,
   ⟨-1,-341,-10215,-21761,-3908,7870,-205⟩,
   ⟨1,-4501,-28672,47026,-22043,2835,133⟩,
   ⟨-1,-383,20277,-263065,514057,-215969,-149⟩,
   ⟨1,1423,293169,-2714171,-693530,14156,401⟩]
def leftEnds13 : Id → ℤ := ![-143241448493443,-32248658723151,-16295180141235,-7619757297632,243791593617,11426558567329,44262694494512]

set_option maxHeartbeats 6000000 in
lemma alg13 : Sound packet13 back13 high13 ann13 annHigh13 annUnits13 := by
  unfold Sound
  decide +kernel

lemma intervals13 : Brackets packet13.F.coeffs (leftEnds13) := by
  unfold Brackets
  decide +kernel

lemma fits13 : Fits 265 18 8 26512 992 packet13.F := by
  unfold Fits
  decide +kernel

def gate13_1 : Gate := mask 0x200000800000000000000400000000000000800000000000080000000000000000000000000000000010080000001000000000000102000000000000000000000000000000000000000000000000200000000000000000000000000000000000080000000000140000000000000000020000010000000000000000000000000080000000000000000000100000000000000000000000000000000000000400000000000000000000001000000000000000000000000000000000010000000000020000008000000000000000012000000000000028000000000000000000044080000000000000020000080000400000008048000800000000000000000000000000000200008000000000000000000001020100000000002000000000000000004000000000000000028000000000000000000000080400000000000000000000000000010000000000000000020000000001000000000000000000000000000000000000002000100000000000000000000000000002000000000000002008000000000200000000000000000000000000000000000000000000000000408000001000000000002800000800000000000000000200600000000002000000000000020000000000000000000000000000000000000000000001200080000000000000000000000000000000000000000000000000000400000000000000000200000000000100000480080000000000000000000000400000000000000000000000000040000000110000000000200000000000000010040000020000000000000080000000000100000000400000000000000400200000000004000000080000000000000200004000000000000000000000000000000000040000000010000000000000100800000000

def gate13_2 : Gate := mask 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000400000000000000000000000000040000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def chart13_1 : Chart :=
  ⟨![30,39,65,70,117,128,196],![123,136,147,48,169,238,230],![24,104,65,213,165,99,77],
   ![![69,55,159,175,94,195,220],
   ![179,223,87,186,141,23,118],
   ![17,87,80,87,48,17,108],
   ![73,24,20,33,47,163,224],
   ![83,189,158,121,134,210,210],
   ![50,130,56,33,201,231,93]],
   201,
   ![![1,5,3,0,0,5,0],
   ![3,6,5,4,3,1,0],
   ![5,5,3,3,4,1,0],
   ![0,1,1,6,1,3,0],
   ![0,4,4,0,2,0,0],
   ![5,1,0,6,2,3,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test13_1 : Test packet13 7 5213 239 17 chart13_1 allow gate13_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart13_2 : Chart :=
  ⟨![15,75,105,111,187,209,325],![3,15,21,527,416,168,65],![247,200,391,469,192,481,522],
   ![![336,199,146,278,121,243,581],
   ![628,123,113,108,416,435,71],
   ![84,426,500,57,256,440,335],
   ![348,367,130,239,412,340,555],
   ![352,230,386,336,613,383,373],
   ![73,465,435,400,169,218,363]],
   269,
   ![![5,0,0,2,0,4,0],
   ![3,6,5,5,5,3,0],
   ![3,5,0,6,0,4,0],
   ![2,4,4,3,4,0,0],
   ![2,1,5,3,1,6,0],
   ![4,6,1,4,5,6,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test13_2 : Test packet13 7 5213 631 45 chart13_2 gate13_1 gate13_2 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart13_3 : Chart :=
  ⟨![475,634,1300,1603,1960,2288,2546],![677,1060,1101,1184,2583,2852,886],![2648,542,1081,761,1744,2002,724],
   ![![866,1339,128,428,2713,2792,316],
   ![985,1243,543,2112,422,870,2397],
   ![2205,2026,1500,445,1663,1566,2228],
   ![1178,1845,1441,1436,1775,283,480],
   ![1389,1302,25,823,1779,48,497],
   ![981,274,125,1657,1715,799,2619]],
   2564,
   ![![6,4,2,0,4,4,0],
   ![5,1,5,4,0,4,0],
   ![5,1,6,4,0,4,0],
   ![1,0,2,2,6,5,0],
   ![4,6,1,1,5,5,0],
   ![2,0,0,4,3,4,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test13_3 : Test packet13 7 5213 2857 204 chart13_3 gate13_2 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded13 : Row 265 18 8 26512 992 := by
  apply to_row fits13
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals13
  have hv := axis (F:=packet13.F) (by decide +kernel) he
  have hs := alg13.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet13.columns r u v) 7 5213 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  have h1 := test13_1.next hr he hs h0
  let : Fact (Nat.Prime 631) := ⟨by norm_num⟩
  have h2 := test13_2.next hr he hs h1
  let : Fact (Nat.Prime 2857) := ⟨by norm_num⟩
  exact test13_3.last hr he h2

end Septic


namespace Septic

/-! ## Row 14, coefficient 265, lattice index 22 -/

def packet14 : Packet :=
  ⟨⟨-9288,-273224,-356748,1244180,1634570,-202902,-450401,-34937⟩,1,
   ⟨⟨25833231729325179169563431337984,-34709989921350913665174454272,143817115761193243622400,1516708187747560120320,-53918235562867200,-6300429203152,25052351⟩,72033859171273764776804352000⟩,
   ![⟨⟨-681169929550212124951002611712,-69759826373216594699771904,-35371663066299576683520,10674417483988231680,120881759987520,-26446034104,99737⟩,144067718342547529553608704000⟩,
   ⟨⟨43694894400242333268712882176,-150958663339567134115749888,7739945010687055703040,945616331646604800,-22157047967040,-1176578648,4819⟩,48022572780849176517869568000⟩,
   ⟨⟨269609854356808476099016458240,266474202990792429853753344,19896613873891491566592,-5065527692449373184,-59241258421632,11170522384,-41975⟩,9604514556169835303573913600⟩,
   ⟨⟨117003066715371500292729470976,-140651775203928904645337088,-19384945854844947010560,2959584415344115200,52431880628160,-6722948248,25019⟩,6860367540121310931124224000⟩,
   ⟨⟨1963271310321215559451330510848,-3112529678237442664984817664,753176290969560995712000,-36323640750685397760,-2048967790682400,120766419956,-433963⟩,72033859171273764776804352000⟩,
   ⟨⟨-28091852630772766065161256665088,2377010852873906035723259904,1171168490313132412953600,-105202211071670979840,-2961306436082400,261252556964,-959107⟩,72033859171273764776804352000⟩]⟩

def back14 : Fraction := ⟨⟨39818129986388726489061195044,-63280464788294800103225943452,-2747106807699537674382714893704,-4315154778917241899795667805148,2576715886154450858931182078123,-153953519362331424494007375545,-442355633448218875022738⟩,22181237155144730432086⟩
def high14 : Fraction := ⟨⟨-2880884431444048406258402820096,3866241079293031555736260608,-15990443147964488371200,-168957149184620801280,6009807272191200,702025065188,-2791489⟩,3430183770060655465562112000⟩
def ann14 : C7 := ⟨9288,-104536,-499676,5199644,10359214,-5861098,348031⟩
def annHigh14 : C7 := ⟨-34937,2157869,-44908031,363789279,-913758951,-69514613,-814569⟩
def annUnits14 : Fin 6 → C7 :=
  ![⟨1,1195,-8310,-15712,-6351,-785,-11⟩,
   ⟨1,3553,11611,5489,-1082,-264,-1⟩,
   ⟨-1,-341,-10215,-21761,-3908,7870,-205⟩,
   ⟨1,-4501,-28672,47026,-22043,2835,133⟩,
   ⟨-1,-383,20277,-263065,514057,-215969,-149⟩,
   ⟨1,1423,293169,-2714171,-693530,14156,401⟩]
def leftEnds14 : Id → ℤ := ![-18937213727179,-4997202692545,766712912774,5210225907334,10541377733430,21739854588685,258900245277498]

set_option maxHeartbeats 6000000 in
lemma alg14 : Sound packet14 back14 high14 ann14 annHigh14 annUnits14 := by
  unfold Sound
  decide +kernel

lemma intervals14 : Brackets packet14.F.coeffs (leftEnds14) := by
  unfold Brackets
  decide +kernel

lemma fits14 : Fits 265 22 8 (-18576) (-2960) packet14.F := by
  unfold Fits
  decide +kernel

def gate14_1 : Gate := mask 0x100000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000080000000000000040000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000400400000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400200000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000002000000000400000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000040000000000000000000000000000000040100000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000080000000000000040000000000000100000000000000000000000000000000440000000000000000000000000000010000000000000000000000000000000000000000000000000020000000000000800000000000000400000000000001000000000000000000000000000000004000000000000200000000000000000000000000000000000001000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000200000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000010000000020000000004000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000002000000000000000000000000004000000000000000100000000200000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020020000000000000000000800000040000000000000000000000000000000010000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000200000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000080800000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000200000000000400000000000000004000000008000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000001000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000400000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000002020000000040000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000100000000000000000000000200000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000000

def chart14_1 : Chart :=
  ⟨![12,14,44,77,95,111,172],![109,167,81,82,126,112,208],![59,49,29,171,127,47,188],
   ![![69,195,175,159,94,220,55],
   ![179,23,186,87,141,118,223],
   ![17,17,87,80,48,108,87],
   ![73,163,33,20,47,224,24],
   ![83,210,121,158,134,210,189],
   ![50,231,33,56,201,93,130]],
   201,
   ![![3,0,2,5,2,2,0],
   ![4,2,5,6,4,1,0],
   ![0,3,5,5,6,2,0],
   ![6,2,5,0,0,6,0],
   ![3,3,3,0,5,3,0],
   ![4,2,5,6,1,6,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test14_1 : Test packet14 7 17533 239 17 chart14_1 allow gate14_1 := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

def chart14_2 : Chart :=
  ⟨![2,233,259,344,474,590,623],![164,176,415,444,377,424,606],![68,289,363,340,219,58,206],
   ![![243,581,146,199,278,121,336],
   ![435,71,113,123,108,416,628],
   ![440,335,500,426,57,256,84],
   ![340,555,130,367,239,412,348],
   ![383,373,386,230,336,613,352],
   ![218,363,435,465,400,169,73]],
   269,
   ![![6,2,2,2,4,2,0],
   ![0,4,2,3,2,2,0],
   ![1,4,4,2,3,4,0],
   ![5,5,2,2,1,2,0],
   ![4,5,3,6,1,6,0],
   ![2,3,4,2,0,1,0]]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
lemma test14_2 : Test packet14 7 17533 631 45 chart14_2 gate14_1 noneLeft := by
  unfold Test Accurate Fraction.matches Distinguishes
  decide +kernel

lemma excluded14 : Row 265 22 8 (-18576) (-2960) := by
  apply to_row fits14
  intro u v he
  obtain ⟨r,hr⟩ := roots_exist intervals14
  have hv := axis (F:=packet14.F) (by decide +kernel) he
  have hs := alg14.data hr u v hv he
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : Necessary (packet14.columns r u v) 7 17533 allow := fun _ _ => rfl
  let : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  have h1 := test14_1.next hr he hs h0
  let : Fact (Nat.Prime 631) := ⟨by norm_num⟩
  exact test14_2.last hr he h1

end Septic


namespace Septic

/-- All fourteen primitive norm forms, for arbitrary signs and without a size bound. -/
theorem all_rows :
  ∀ (d c b : ℕ) (x y : ℤ), (d,c,b,x,y) ∈ ([
        (67,3,1,32,5),
        (67,5,1,-242,-27),
        (139,14,4,14320,-144),
        (139,18,8,-30544,1024),
        (187,13,4,10290,-229),
        (187,18,2,34640,256),
        (187,19,5,39492,781),
        (227,5,1,-282,13),
        (227,13,1,-6878,415),
        (251,11,2,2412,-257),
        (251,19,7,42280,17),
        (253,13,1,8640,-317),
        (265,18,8,26512,992),
        (265,22,8,-18576,-2960)] : List (ℕ × ℕ × ℕ × ℤ × ℤ)) →
    let D := -(2*(d:ℤ))
    let δ : Zsqrtd D := ⟨x,y⟩
    ∀ U V : ℤ,
      (star δ * (⟨(c:ℤ)*U+b*V,V⟩ : Zsqrtd D)^7).re ≠ δ.norm := by
  intro d c b x y h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact excluded1
  · exact excluded2
  · exact excluded3
  · exact excluded4
  · exact excluded5
  · exact excluded6
  · exact excluded7
  · exact excluded8
  · exact excluded9
  · exact excluded10
  · exact excluded11
  · exact excluded12
  · exact excluded13
  · exact excluded14

end Septic


end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1.H2 := by
  exact TwoLogs.Septic.all_rows
