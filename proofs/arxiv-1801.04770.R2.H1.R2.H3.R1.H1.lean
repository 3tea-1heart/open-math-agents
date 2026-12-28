import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H3_R1
import Mathlib

/-!
# Two quartic Pell equations

Akhtari's theorem bounds the number of positive points on aX⁴−bY²=1
by two. The point (1,1) accounts for one of them when b=a−1.
We give direct proofs for a=128 and a=2048, showing that there
are no further positive points in these cases.

In each discriminant, two square extractions leave one binary form.
For −2047 the extra obstruction is the trace modulo 89, applied
to exclude nonreal residuals and divisibility of the scalar by 23.
The small denominators are certified by homogeneous polynomials.
For the large range, paired conjugates reduce the problem to two
logarithms. The interpolation estimate is proved once for both cases.

See TwoLogs.D127.signed and TwoLogs.D2047.signed for the stronger results.
-/

-- Credit: @Antimony67
-- Source: https://arxiv.org/pdf/0903.1742 (Akhtari, Theorem 1.1, general bound)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387047 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387403
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388075
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388289
-- Source: https://math.deweger.net/papers/%5B6%5DTzdW-Thue-JNumTh%5B1989%5D.pdf
-- Source: https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf
-- PARI/GP was used to identify candidate units. All certificates are proved below.


/-!
# Weighted Rolle operators for an auxiliary exponential polynomial

A jet is a sequence of functions. The differential operators below are
linear even on arbitrary sequences. The analytic premise enters only
when Rolle's theorem is applied to an actual tower of derivatives.
-/
noncomputable section
namespace TwoLogs
open Set Real

abbrev Jet := ℕ → ℝ → ℝ

def Smooth (f : Jet) : Prop := ∀ i x, HasDerivAt (f i) (f (i+1) x) x

def op (a : ℝ) : Jet →ₗ[ℝ] Jet where
  toFun f i x := f (i+1) x - a*f i x
  map_add' f g := by ext i x;simp;ring
  map_smul' c f := by ext i x;simp;ring

lemma op_apply (a : ℝ) (f : Jet) (i : ℕ) (x : ℝ) :
    op a f i x=f (i+1) x-a*f i x := rfl

def chain : List ℝ → Jet →ₗ[ℝ] Jet
  | [] => LinearMap.id
  | a::l => (op a).comp (chain l)

lemma chain_nil (f : Jet) : chain [] f=f := rfl

lemma chain_cons (a : ℝ) (l : List ℝ) (f : Jet) :
    chain (a::l) f=op a (chain l f) := rfl

lemma chain_add (l m : List ℝ) (f : Jet) :
    chain (l++m) f=chain l (chain m f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,chain_cons,ih,chain_cons]

lemma op_comm (a b : ℝ) (f : Jet) : op a (op b f)=op b (op a f) := by
  ext i x
  simp only [op_apply]
  ring

lemma op_chain (a : ℝ) (l : List ℝ) (f : Jet) :
    op a (chain l f)=chain l (op a f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [chain_cons,op_comm,ih,chain_cons]

lemma chain_perm {l m : List ℝ} (h : l.Perm m) (f : Jet) :
    chain l f=chain m f := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [chain_cons,chain_cons,ih]
  | swap a b l => rw [chain_cons,chain_cons,chain_cons,chain_cons,op_comm]
  | trans h₁ h₂ h₃ h₄ => exact h₃.trans h₄

lemma smooth_zero : Smooth 0 := fun _ _ => hasDerivAt_const _ 0

lemma Smooth.add {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) :=
  fun i x => (hf i x).add (hg i x)

lemma Smooth.sub {f g : Jet} (hf : Smooth f) (hg : Smooth g) : Smooth (f-g) :=
  fun i x => (hf i x).sub (hg i x)

lemma Smooth.smul {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (a • f) :=
  fun i x => (hf i x).const_mul a

lemma smooth_sum {ι : Type} (s : Finset ι) (f : ι → Jet) (hf : ∀ i ∈ s, Smooth (f i)) :
    Smooth (∑ i ∈ s, f i) := by
  intro n x
  simp only [Finset.sum_apply]
  exact HasDerivAt.sum (fun i hi => hf i hi n x)

lemma Smooth.op {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.op a f) :=
  fun i x => (hf (i+1) x).sub ((hf i x).const_mul a)

lemma Smooth.chain {f : Jet} (hf : Smooth f) (l : List ℝ) : Smooth (TwoLogs.chain l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih => rw [chain_cons];exact ih.op a

def Zeros (m : ℕ) (f : Jet) : Prop :=
  ∃ u : Fin m → ℝ, StrictMono u ∧ ∀ i, u i ∈ Icc (0:ℝ) 1 ∧ f 0 (u i)=0

lemma zeros_finset {f : Jet} {s : Finset ℝ} {m : ℕ} (hs : s.card=m)
    (h : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1 ∧ f 0 x=0) : Zeros m f :=
  ⟨s.orderEmbOfFin hs,(s.orderEmbOfFin hs).strictMono,
    fun i => h _ (s.orderEmbOfFin_mem hs i)⟩

lemma rolle {f : Jet} (hf : Smooth f) (a : ℝ) {u v : ℝ} (huv : u < v)
    (hu : f 0 u=0) (hv : f 0 v=0) :
    ∃ c ∈ Ioo u v, op a f 0 c=0 := by
  let g : ℝ → ℝ := fun t => f 0 t*exp (-a*t)
  have h (t : ℝ) : HasDerivAt g (op a f 0 t*exp (-a*t)) t := by
    have he := (hf 0 t).mul (((hasDerivAt_id' t).const_mul (-a)).exp)
    rw [op_apply,show (f (0+1) t-a*f 0 t)*exp (-a*t) =
        f (0+1) t * exp (-a*t) + f 0 t * (exp (-a*t) * (-a*1)) by ring]
    exact he
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_zero (f:=g) (f':=fun t => op a f 0 t*exp (-a*t))
    huv (fun t _ => (h t).continuousAt.continuousWithinAt)
    (by simp [g,hu,hv]) (fun t _ => h t)
  exact ⟨c,hc,(mul_eq_zero.mp he).resolve_right (Real.exp_ne_zero _)⟩

lemma Zeros.step {f : Jet} {m : ℕ} (hz : Zeros (m+1) f) (hf : Smooth f) (a : ℝ) :
    Zeros m (op a f) := by
  obtain ⟨u,hs,hu⟩ := hz
  have hh (i : Fin m) := rolle hf a (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    (hu i.castSucc).2 (hu i.succ).2
  choose v hv h using hh
  refine ⟨v,?_,?_⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := hij
    exact (hv i).2.trans_le ((hs.monotone hle).trans (hv j).1.le)
  intro i
  exact ⟨⟨(hu i.castSucc).1.1.trans (hv i).1.le,(hv i).2.le.trans (hu i.succ).1.2⟩,h i⟩

lemma Zeros.chain {f : Jet} (hf : Smooth f) (l : List ℝ) (m : ℕ)
    (hz : Zeros (m+l.length) f) : Zeros m (TwoLogs.chain l f) := by
  induction l generalizing m with
  | nil => exact hz
  | cons a l ih =>
    rw [chain_cons]
    apply Zeros.step _ (hf.chain l)
    exact ih (m+1) (by rwa [show m+1+l.length=m+(a::l).length by simp;omega])

lemma chain_zero {f : Jet} (hf : Smooth f) (l : List ℝ) (hz : Zeros (l.length+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, chain l f 0 x=0 := by
  obtain ⟨u,_,hu⟩ := Zeros.chain hf l 1 (by rwa [Nat.add_comm])
  exact ⟨u 0,(hu 0).1,(hu 0).2⟩

lemma chain_bound {B H : ℝ} (hb : 0 ≤ B) (l : List ℝ) (f : Jet)
    (i : ℕ) (x : ℝ) (hl : ∀ a ∈ l, |a| ≤ B)
    (hf : ∀ k, i ≤ k → k ≤ i+l.length → |f k x| ≤ H) :
    |chain l f i x| ≤ (1+B)^l.length * H := by
  induction l generalizing i with
  | nil => simpa [chain_nil] using hf i le_rfl (by simp)
  | cons a l ih =>
    have h₀ := hl a (List.mem_cons_self ..)
    have h₁ (b : ℝ) (h : b ∈ l) := hl b (List.mem_cons_of_mem a h)
    simp only [List.length_cons] at hf ⊢
    have ht := ih i h₁ (fun k h h' => hf k h (by omega))
    have hs := ih (i+1) h₁ (fun k h h' => hf k (by omega) (by omega))
    rw [chain_cons,op_apply,pow_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hs (mul_le_mul h₀ ht (abs_nonneg _) hb)).trans_eq (by ring)

/-! ## Polynomial times exponential -/

def sequence (a : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,k,x => x^k * exp (a*x)
  | i+1,0,x => a * sequence a i 0 x
  | i+1,k+1,x => ((k:ℝ)+1)*sequence a i k x + a*sequence a i (k+1) x

def atom (a : ℝ) (k : ℕ) : Jet := fun i x => sequence a i k x

lemma atom_zero (a : ℝ) (k : ℕ) (x : ℝ) : atom a k 0 x=x^k*exp (a*x) := by
  simp only [atom,sequence]

lemma atom_low (a : ℝ) (i : ℕ) (x : ℝ) : atom a 0 (i+1) x=a*atom a 0 i x := by
  simp only [atom,sequence]

lemma atom_step (a : ℝ) (k i : ℕ) (x : ℝ) :
    atom a (k+1) (i+1) x = ((k:ℝ)+1)*atom a k i x+a*atom a (k+1) i x := by
  simp only [atom,sequence]

lemma smooth_atom (a : ℝ) (k : ℕ) : Smooth (atom a k) := by
  intro i x
  induction i generalizing k with
  | zero =>
    have he := ((hasDerivAt_id' x).const_mul a).exp
    cases k with
    | zero =>
      rw [atom_low]
      simp only [show atom a 0 0=(fun z : ℝ => exp (a*z)) by ext;simp [atom_zero]]
      convert! he using 1;ring
    | succ k =>
      rw [atom_step,atom_zero,atom_zero]
      rw [show atom a (k+1) 0=(fun z : ℝ => z^(k+1)*exp (a*z)) from funext (atom_zero a (k+1))]
      convert! (hasDerivAt_pow (k+1) x).mul he using 1
      push_cast
      ring
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,show atom a 0 (i+1)=(fun y => a*atom a 0 i y) from funext (atom_low a i)]
      exact (ih 0).const_mul a
    | succ k =>
      rw [atom_step]
      rw [show atom a (k+1) (i+1)=(fun y => ((k:ℝ)+1)*atom a k i y+
        a*atom a (k+1) i y) from funext (atom_step a k i)]
      exact ((ih k).const_mul _).add ((ih (k+1)).const_mul _)

lemma op_low (a b : ℝ) : op b (atom a 0)=(a-b) • atom a 0 := by
  ext i x
  simp only [op_apply,atom_low,Pi.smul_apply,smul_eq_mul]
  ring

lemma op_step (a : ℝ) (k : ℕ) : op a (atom a (k+1))=((k:ℝ)+1) • atom a k := by
  ext i x
  simp only [op_apply,atom_step,Pi.smul_apply,smul_eq_mul]
  ring

lemma top_atom (a : ℝ) (k : ℕ) :
    chain (List.replicate k a) (atom a k)=(k.factorial:ℝ) • atom a 0 := by
  induction k with
  | zero => simp [chain_nil]
  | succ k ih =>
    rw [List.replicate_succ,chain_cons,op_chain,op_step,map_smul,ih,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_smul]

lemma kill_atom (a : ℝ) (k m : ℕ) (h : k < m) : chain (List.replicate m a) (atom a k)=0 := by
  rw [show m=m-(k+1)+(k+1) by omega,List.replicate_add,chain_add,
    List.replicate_succ,chain_cons,top_atom,map_smul,op_low,sub_self,zero_smul,smul_zero,map_zero]

lemma eigen (l : List ℝ) (a : ℝ) :
    chain l (atom a 0)=(l.map (fun t => a-t)).prod • atom a 0 := by
  induction l with
  | nil => simp [chain_nil]
  | cons b l ih =>
    rw [chain_cons,ih,map_smul,op_low,List.map_cons,List.prod_cons,smul_smul,mul_comm]

lemma atom_bound (a x : ℝ) (k i : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |atom a k i x| ≤ ((k:ℝ)+|a|)^i*exp |a| := by
  induction i generalizing k with
  | zero =>
    rw [atom_zero,pow_zero,one_mul,abs_mul,abs_pow,abs_of_nonneg hx.1,abs_of_pos (exp_pos _)]
    have hh : a*x ≤ |a| := (mul_le_mul_of_nonneg_right (le_abs_self a) hx.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx.2)
    exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ hx.1 hx.2)).trans (exp_le_exp.mpr hh)
  | succ i ih =>
    cases k with
    | zero =>
      rw [atom_low,abs_mul,Nat.cast_zero,zero_add,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using ih 0) (abs_nonneg _)
    | succ k =>
      rw [atom_step,Nat.cast_succ]
      have hh : |atom a k i x| ≤ ((k:ℝ)+1+|a|)^i*exp |a| := by
        apply (ih k).trans
        gcongr
        linarith
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
      have hh' := ih (k+1)
      rw [Nat.cast_succ] at hh'
      exact (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
        (mul_le_mul_of_nonneg_left hh' (abs_nonneg _))).trans_eq (by ring)


/-! ## Real interpolation with controlled derivatives -/

def raise (a : ℝ) (f : Jet) : Jet := fun n x =>
  (x-a)*f n x+(n:ℝ)*f (n-1) x

lemma Smooth.raise {f : Jet} (hf : Smooth f) (a : ℝ) : Smooth (TwoLogs.raise a f) := by
  intro i x
  have h := (hasDerivAt_id' x).sub_const a
  cases i with
  | zero =>
    convert! (h.mul (hf 0 x)).add ((hf (0-1) x).const_mul (0:ℝ)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring
  | succ i =>
    convert! (h.mul (hf (i+1) x)).add ((hf i x).const_mul ((i:ℝ)+1)) using 1
    all_goals (try funext y); simp [TwoLogs.raise] <;> ring

def nodes : List ℝ → Jet
  | [] => atom 0 0
  | a::l => raise a (nodes l)

lemma smooth_nodes (l : List ℝ) : Smooth (nodes l) := by
  induction l with
  | nil => exact smooth_atom 0 0
  | cons a l ih => exact ih.raise a

lemma nodes_eval (l : List ℝ) (x : ℝ) :
    nodes l 0 x=(l.map (fun a => x-a)).prod := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih => simp [nodes,raise,ih]

lemma nodes_list (s : Finset ℝ) (x : ℝ) : nodes s.toList 0 x=∏ a ∈ s, (x-a) := by
  rw [nodes_eval,Finset.prod_map_toList]

lemma nodes_zero (l : List ℝ) (k : ℕ) (x : ℝ) (hk : l.length < k) :
    nodes l k x=0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    simp only [List.length_cons] at hk
    rw [nodes]
    simp only [raise,ih k (by omega),ih (k-1) (by omega),mul_zero,add_zero]

lemma nodes_top (l : List ℝ) (x : ℝ) :
    nodes l l.length x=(l.length.factorial:ℝ) := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    simp only [List.length_cons,nodes,raise,Nat.add_sub_cancel,
      nodes_zero l (l.length+1) x (by omega),ih,mul_zero,zero_add,Nat.factorial_succ,Nat.cast_mul]

lemma nodes_bound (l : List ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hl : ∀ a ∈ l, a ∈ Icc (0:ℝ) 1) (M k : ℕ) (hk : k ≤ M) :
    |nodes l k x| ≤ (1+(M:ℝ))^l.length := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [nodes,atom_zero]
    | succ k => simp [nodes,atom_low]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hr : |x-a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,ha.2],by linarith [hx.2,ha.1]⟩
    have ht (b : ℝ) (hb : b ∈ l) := hl b (List.mem_cons_of_mem a hb)
    rw [nodes,List.length_cons,pow_succ',add_mul]
    unfold raise
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact add_le_add (mul_le_mul hr (ih ht k hk) (abs_nonneg _) (by norm_num))
      (mul_le_mul (by exact_mod_cast hk) (ih ht (k-1) (by omega)) (abs_nonneg _) (by positivity))

lemma nodes_ne {s : Finset ℝ} {x : ℝ} (hx : x ∉ s) : nodes s.toList 0 x ≠ 0 := by
  rw [nodes_list]
  exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (by rintro rfl;exact hx ha)

lemma nodes_mem {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) : nodes s.toList 0 x = 0 := by
  rw [nodes_list]
  exact Finset.prod_eq_zero hx (sub_self x)

lemma lagrange {s : Finset ℝ} {f : Jet} {D E : ℝ}
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E) (M : ℕ) :
    ∃ P : Jet, Smooth P ∧ (∀ x ∈ s, P 0 x=f 0 x) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ k ≤ M,
        |P k x| ≤ (s.card:ℝ)*(E*D^s.card*(1+(M:ℝ))^s.card) := by
  classical
  let H := fun a : ℝ => nodes (s.erase a).toList
  let c := fun a => f 0 a/H a 0 a
  have hn (a : ℝ) : H a 0 a ≠ 0 := nodes_ne (Finset.notMem_erase a s)
  have hp : 0 ≤ D := by linarith
  have hc (a : ℝ) (ha : a ∈ s) : |c a| ≤ E*D^s.card := by
    have hl : 1 ≤ ∏ b ∈ s.erase a, (D*|a-b|) := Finset.one_le_prod fun b hb =>
      hsep a ha b (Finset.mem_of_mem_erase hb) (Ne.symm (Finset.mem_erase.mp hb).1)
    rw [Finset.prod_mul_distrib,Finset.prod_const,← Finset.abs_prod,← nodes_list] at hl
    have hh : 1 ≤ D^s.card*|H a 0 a| := hl.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hd Finset.card_erase_le) (abs_nonneg _))
    unfold c
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (hn a))).mpr
    rw [mul_assoc]
    exact (he a ha).trans (le_mul_of_one_le_right hz hh)
  refine ⟨∑ a ∈ s, c a • H a,smooth_sum _ _ (fun a _ => (smooth_nodes _).smul _),?_,?_⟩
  · intro x hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact div_mul_cancel₀ _ (hn x)
    intro a ha hne
    rw [show H a 0 x=0 from nodes_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩),mul_zero]
  intro x hx k hk
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  have hl (b : ℝ) (hb : b ∈ (s.erase a).toList) := hs b
    (Finset.mem_of_mem_erase (Finset.mem_toList.mp hb))
  rw [abs_mul]
  have hh := nodes_bound _ hx hl M k hk
  rw [Finset.length_toList] at hh
  exact mul_le_mul (hc a ha) (hh.trans (pow_le_pow_right₀ (by simp) Finset.card_erase_le))
    (abs_nonneg _) (by positivity)


lemma shift (m i : ℕ) (f : Jet) (x : ℝ) :
    chain (List.replicate m 0) f i x = f (i+m) x := by
  induction m generalizing i with
  | zero => simp [chain_nil]
  | succ m ih =>
    rw [List.replicate_succ,chain_cons,op_apply,zero_mul,sub_zero,ih]
    rw [show i+1+m=i+(m+1) by omega]

lemma ordinary_rolle {f : Jet} (hf : Smooth f) {m : ℕ} (hz : Zeros (m+1) f) :
    ∃ x ∈ Icc (0:ℝ) 1, f m x=0 := by
  obtain ⟨x,hx,h⟩ := chain_zero hf (List.replicate m 0) (by simpa using hz)
  rw [shift,zero_add] at h
  exact ⟨x,hx,h⟩

lemma nodes_unit (s : Finset ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hs : ∀ a ∈ s, a ∈ Icc (0:ℝ) 1) : |nodes s.toList 0 x| ≤ 1 := by
  have hl : ∀ a ∈ s.toList, a ∈ Icc (0:ℝ) 1 := by simpa using hs
  simpa using nodes_bound s.toList hx hl 0 0 le_rfl

/-- Interpolation remainder in absolute value, with no lower bound
on the separation of the additional point z from the original nodes. -/
lemma remainder {s : Finset ℝ} {f : Jet} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hz : ∀ x ∈ s, f 0 x=0) (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, |f 0 z| * s.card.factorial ≤ |f s.card x| := by
  classical
  by_cases ht : z ∈ s
  · exact ⟨z,h,by simp [hz z ht]⟩
  let c := f 0 z / nodes s.toList 0 z
  have hc : c*nodes s.toList 0 z=f 0 z := div_mul_cancel₀ _ (nodes_ne ht)
  have he : Zeros (s.card+1) (f-c • nodes s.toList) := by
    apply zeros_finset (Finset.card_insert_of_notMem ht)
    intro a ha
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨h,sub_eq_zero.mpr hc.symm⟩
    exact ⟨hs a ha,by rw [hz a ha,nodes_mem ha];ring⟩
  obtain ⟨x,hx,heq⟩ := ordinary_rolle (hf.sub ((smooth_nodes s.toList).smul c)) he
  have htop := nodes_top s.toList x
  rw [Finset.length_toList] at htop
  change f s.card x-c*nodes s.toList s.card x=0 at heq
  rw [htop] at heq
  refine ⟨x,hx,?_⟩
  rw [sub_eq_zero.mp heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg s.card.factorial : (0:ℝ) ≤ s.card.factorial),← hc,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (nodes_unit s h hs))
    (Nat.cast_nonneg _)

/-- Derivative bound plus the expense of correcting small, nonzero samples. -/
lemma extrapolate {s : Finset ℝ} {f : Jet} {D E H : ℝ} (hf : Smooth f)
    (hs : ∀ x ∈ s, x ∈ Icc (0:ℝ) 1)
    (hd : 1 ≤ D) (hsep : ∀ x ∈ s, ∀ y ∈ s, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |f 0 x| ≤ E)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, |f s.card x| ≤ H*(s.card.factorial:ℝ))
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    |f 0 z| ≤ H+2*((s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)) := by
  obtain ⟨P,hp,heq,hb⟩ := lagrange hs hd hsep hz he s.card
  let C := (s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)
  obtain ⟨x,hx,hr⟩ := remainder (hf.sub hp) hs
    (fun x hx => sub_eq_zero.mpr (heq x hx).symm) z h
  simp only [Pi.sub_apply] at hr
  have h₁ : |P s.card x| ≤ C := hb x hx _ le_rfl
  have h₂ : |P 0 z| ≤ C := hb z h _ (Nat.zero_le _)
  have ht := hr.trans ((abs_sub _ _).trans (add_le_add (hh x hx) h₁))
  have hfac : (1:ℝ) ≤ s.card.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : 0 ≤ C := (abs_nonneg _).trans h₂
  have h₃ : |f 0 z-P 0 z| ≤ H+C := by
    apply le_of_mul_le_mul_right _ (by linarith only [hfac] : (0:ℝ) < s.card.factorial)
    rw [add_mul]
    exact ht.trans (add_le_add_right (le_mul_of_one_le_right hc hfac) _)
  have h₄ := abs_add_le (f 0 z-P 0 z) (P 0 z)
  rw [sub_add_cancel] at h₄
  change |f 0 z| ≤ H+2*C
  linarith only [h₄,h₂,h₃]


/-! ## Isolating one nonzero coefficient -/

def blocks {ι : Type} (b : ι → ℝ) (k : ℕ) (l : List ι) :=
  l.flatMap (fun i => List.replicate k (b i))

lemma block_cons {ι : Type} (b : ι → ℝ) (k : ℕ) (i : ι) (l : List ι) :
    blocks b k (i::l)=List.replicate k (b i) ++ blocks b k l := by simp [blocks]

lemma block_length {ι : Type} (b : ι → ℝ) (k : ℕ) (l : List ι) :
    (blocks b k l).length=l.length*k := by
  induction l with
  | nil => simp [blocks]
  | cons i l ih => rw [block_cons,List.length_append,List.length_replicate,ih,List.length_cons];ring

lemma block_property {ι : Type} {b : ι → ℝ} {k : ℕ} {l : List ι} {P : ℝ → Prop}
    (h : ∀ i ∈ l, P (b i)) : ∀ x ∈ blocks b k l, P x := by
  intro x hx
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hx
  rw [(List.mem_replicate.mp hh).2]
  exact h i hi

lemma chain_comm (l m : List ℝ) (f : Jet) : chain l (chain m f)=chain m (chain l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [chain_cons,ih,op_chain,chain_cons]

lemma block_kill {ι : Type} (b : ι → ℝ) {k n : ℕ} {l : List ι} (i : ι) (hi : i ∈ l)
    (hn : n < k) : chain (blocks b k l) (atom (b i) n)=0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [block_cons,chain_add]
    rcases List.mem_cons.mp hi with h|h
    · subst j
      rw [chain_comm,kill_atom _ _ _ hn,map_zero]
    rw [ih h,map_zero]

def poly {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ) : Jet :=
  ∑ i, ∑ k, c i k • atom (b i) k.val

lemma smooth_poly {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ) :
    Smooth (poly b c) :=
  smooth_sum _ _ fun i _ => smooth_sum _ _ fun k _ => (smooth_atom _ _).smul (c i k)

lemma isolate {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ)
    (i : ι) (k : Fin K) (hk : ∀ j, k < j → c i j=0)
    (l : List ι) (hl : ∀ j, j ≠ i → j ∈ l) :
    let d := blocks b K l
    chain (d ++ List.replicate k.val (b i)) (poly b c) =
      (c i k * (k.val.factorial:ℝ) * (d.map fun a => b i-a).prod) • atom (b i) 0 := by
  classical
  dsimp only
  rw [chain_add,chain_comm]
  simp only [poly,map_sum,map_smul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · rw [chain_comm,top_atom,map_smul,eigen]
      simp only [smul_smul,mul_assoc]
    · intro j _ hne
      rcases hne.lt_or_gt with hj|hj
      · rw [chain_comm,kill_atom _ _ _ (show j.val < k.val from hj),map_zero,smul_zero]
      rw [hk _ hj,zero_smul]
    simp
  · intro j _ hne
    apply Finset.sum_eq_zero
    intro t _
    rw [block_kill b j (hl j hne) t.isLt,map_zero,smul_zero]
  simp

lemma product_lower {d : ℝ} (hd : 0 ≤ d) (a : ℝ) {l : List ℝ}
    (h : ∀ x ∈ l, d ≤ |a-x|) :
    d^l.length ≤ |(l.map fun x => a-x).prod| := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons,pow_succ',List.map_cons,List.prod_cons,abs_mul]
    exact mul_le_mul (h b (List.mem_cons_self ..))
      (ih fun x hx => h _ (List.mem_cons_of_mem _ hx)) (by positivity) (abs_nonneg _)

lemma Zeros.mono {f : Jet} {m n : ℕ} (hz : Zeros m f) (hn : n ≤ m) : Zeros n f := by
  obtain ⟨u,hu,h⟩ := hz
  exact ⟨fun i => u (Fin.castLE hn i),fun _ _ hij => hu hij,fun _ => h _⟩

lemma leading {ι : Type} {K : ℕ} {c : ι → Fin K → ℝ}
    (h : ∃ i k, c i k ≠ 0) :
    ∃ i k, c i k ≠ 0 ∧ ∀ j, k < j → c i j=0 := by
  classical
  obtain ⟨i,k,hk⟩ := h
  let s := Finset.univ.filter (fun j => c i j ≠ 0)
  have hs : s.Nonempty := ⟨k,by simp [s,hk]⟩
  refine ⟨i,s.max' hs,(Finset.mem_filter.mp (Finset.max'_mem s hs)).2,?_⟩
  intro j hj
  by_contra hne
  exact hj.not_ge (Finset.le_max' s j (by simp [s,hne]))


/-! ## Separation on a real grid -/

/-- A nonzero exponential polynomial with separated nonnegative
frequencies and nonzero coefficients of size at least one cannot
have very small values on an entire separated grid. -/
theorem separation {ι : Type} [Fintype ι] {K : ℕ}
    (b : ι → ℝ) (c : ι → Fin K → ℝ) (grid : Finset ℝ)
    {B d D E : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hfreq : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hgap : ∀ i j, i ≠ j → d ≤ |b i-b j|)
    (hc : ∀ i j, c i j ≠ 0 → 1 ≤ |c i j|)
    (hne : ∃ i j, c i j ≠ 0)
    (hcard : grid.card = Fintype.card ι * K)
    (hs : ∀ x ∈ grid, x ∈ Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (hsep : ∀ x ∈ grid, ∀ y ∈ grid, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ grid, |poly b c 0 x| ≤ E) :
    d^grid.card ≤
      (1+B)^grid.card * ((grid.card:ℝ)*(E*D^grid.card*(1+(grid.card:ℝ))^grid.card)) := by
  classical
  obtain ⟨P,hp,hP,hbound⟩ := lagrange hs hD hsep hz he grid.card
  obtain ⟨i,k,hk,hle⟩ := leading hne
  let l := (Finset.univ.erase i).toList
  have hm (j : ι) (hj : j ≠ i) : j ∈ l := by simp [l,hj]
  let A := blocks b K l
  let U := A++List.replicate k.val (b i)
  have hA : A.length+K=grid.card := by
    have hl : l.length+1=Fintype.card ι := by
      simpa [l] using Finset.card_erase_add_one (Finset.mem_univ i)
    unfold A
    rw [block_length,hcard,← hl,add_mul,one_mul]
  have hU : U.length+1 ≤ grid.card := by
    rw [show U.length=A.length+k.val by simp [U]]
    omega
  have hZ : Zeros grid.card (poly b c-P) := by
    apply zeros_finset (s:=grid) rfl
    intro x hx
    exact ⟨hs x hx,sub_eq_zero.mpr (hP x hx).symm⟩
  obtain ⟨x,hx,heq⟩ := chain_zero ((smooth_poly b c).sub hp) U (hZ.mono hU)
  rw [map_sub] at heq
  have hu : chain U (poly b c) 0 x=chain U P 0 x := sub_eq_zero.mp heq
  have hlow : d^grid.card ≤ |chain U (poly b c) 0 x| := by
    have hg : ∀ a ∈ A, d ≤ |b i-a| := by
      apply block_property
      intro j hj
      exact hgap i j (Ne.symm (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1)
    have h₁ := product_lower hd (b i) hg
    have h₂ : 1 ≤ |c i k * (k.val.factorial:ℝ)| := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k.val.factorial : (0:ℝ) ≤ k.val.factorial)]
      exact one_le_mul_of_one_le_of_one_le (hc i k hk) (by exact_mod_cast Nat.factorial_pos _)
    have h₃ : 1 ≤ |atom (b i) 0 0 x| := by
      rw [atom_zero,pow_zero,one_mul,abs_of_pos (exp_pos _),one_le_exp_iff]
      exact mul_nonneg (hfreq i).1 hx.1
    have hid : chain U (poly b c) =
        (c i k * (k.val.factorial:ℝ) * (A.map fun a => b i-a).prod) • atom (b i) 0 :=
      isolate b c i k hle l hm
    rw [hid,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul]
    exact le_trans (pow_le_pow_of_le_one hd hd' (by omega : A.length ≤ grid.card))
      ((h₁.trans (le_mul_of_one_le_left (abs_nonneg _) h₂)).trans
        (le_mul_of_one_le_right (by positivity) h₃))
  rw [hu] at hlow
  have hl : ∀ a ∈ U, |a| ≤ B := by
    have h₁ (j : ι) : |b j| ≤ B := (abs_of_nonneg (hfreq j).1).le.trans (hfreq j).2
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact block_property (b:=b) (P:=fun t => |t| ≤ B) (fun j _ => h₁ j) a h
    rw [(List.mem_replicate.mp h).2]
    exact h₁ i
  have hhi := chain_bound hb U P 0 x hl (fun n _ hn => hbound x hx n (by omega))
  exact (hlow.trans hhi).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+B) (by omega : U.length ≤ grid.card)) (by positivity))


/-! ## Integer linear relations on the small grid

A subring of real tuples is used only through a lower bound on the
product of the coordinates of each nonzero element. -/

section Box

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]

def DiscreteNorm (S : Subring (I → ℝ)) : Prop :=
  ∀ a ∈ S, a ≠ 0 → 1 ≤ ∏ i, |a i|

lemma force_zero {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    {a : I → ℝ} (ha : a ∈ S) (i : I) {B : ℝ} (hb : 1 ≤ B)
    (h : ∀ j, |a j| ≤ B) (hsmall : |a i| * B^(Fintype.card I) < 1) : a=0 := by
  classical
  by_contra hn
  have hl := hs a ha hn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hl
  have hu : ∏ j ∈ Finset.univ.erase i, |a j| ≤ B^(Fintype.card I) := by
    apply le_trans (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j))
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hb Finset.card_erase_le
  exact hsmall.not_ge (hl.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))

lemma box_exists (V : J → U → I → ℝ) {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    (hn : Nonempty I) (hv : ∀ j u, V j u ∈ S)
    (H L : ℕ)
    (hcard : (2*L+1)^(Fintype.card J*Fintype.card I) < (H+1)^(Fintype.card U))
    (hsize : ∀ (c : U → Fin (H+1)) (j : J) (i : I),
      |∑ u, ((c u).val:ℝ)*V j u i| ≤ L) :
    ∃ c : U → ℤ, (∃ u, c u ≠ 0) ∧ (∀ u, |c u| ≤ H) ∧
      ∀ j i, ∑ u, (c u:ℝ)*V j u i=0 := by
  classical
  let Y := fun (c : U → Fin (H+1)) (j : J) (i : I) =>
    (∑ u, ((c u).val:ℝ)*V j u i)+(L:ℝ)
  have hY (c : U → Fin (H+1)) (j : J) (i : I) : 0 ≤ Y c j i ∧ Y c j i ≤ 2*L := by
    have hh := abs_le.mp (hsize c j i)
    unfold Y
    constructor <;> linarith
  let box := fun (c : U → Fin (H+1)) (ji : J × I) =>
    (⟨⌊Y c ji.1 ji.2⌋₊,by
      apply (Nat.floor_lt (hY c _ _).1).mpr
      push_cast
      linarith [(hY c ji.1 ji.2).2]⟩ : Fin (2*L+1))
  have hlt : Fintype.card (J × I → Fin (2*L+1)) <
      Fintype.card (U → Fin (H+1)) := by
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using hcard
  obtain ⟨c,d,hcd,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hlt
  let e : U → ℤ := fun u => ((c u).val:ℤ)-(d u).val
  refine ⟨e,?_,?_,?_⟩
  · by_contra! h
    apply hcd
    ext u
    have hu := h u
    unfold e at hu
    omega
  · intro u
    unfold e
    rw [abs_le]
    constructor <;> omega
  intro j
  let v : I → ℝ := ∑ u, (e u:I → ℝ)*V j u
  have hm : v ∈ S := S.sum_mem (fun u _ => S.mul_mem (intCast_mem S _) (hv j u))
  have he (i : I) : v i = Y c j i-Y d j i := by
    unfold v
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply,Pi.intCast_apply]
    simp only [e,Int.cast_sub,
      Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,Y]
    ring
  have hclose (i : I) : |v i| < 1 := by
    have ht : ⌊Y c j i⌋₊=⌊Y d j i⌋₊ :=
      congrArg Fin.val (congrFun hbox (j,i))
    have h₁ := Nat.floor_le (hY c j i).1
    have h₂ := Nat.lt_floor_add_one (Y c j i)
    rw [ht] at h₁ h₂
    rw [he]
    exact abs_lt.mpr (by
      constructor <;> linarith [Nat.floor_le (hY d j i).1,Nat.lt_floor_add_one (Y d j i)])
  obtain ⟨i⟩ := hn
  have hv0 := force_zero hs hm i (B:=1) le_rfl (fun j => (hclose j).le) (by simpa using hclose i)
  intro j'
  simpa only [v,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply,Pi.zero_apply] using
    congrFun hv0 j'

end Box


/-! ## Propagation of small values -/

lemma poly_bound {ι : Type} [Fintype ι] {K : ℕ} (b : ι → ℝ) (c : ι → Fin K → ℝ)
    {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hb' : ∀ i, |b i| ≤ B) (hc' : ∀ i j, |c i j| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (s : ℕ) :
    |poly b c s x| ≤ ((Fintype.card ι:ℝ) * K)*(C*exp B)*((K:ℝ)+B)^s := by
  have h (i : ι) (j : Fin K) :
      |c i j * atom (b i) j.val s x| ≤ C*(((K:ℝ)+B)^s*exp B) := by
    rw [abs_mul]
    apply mul_le_mul (hc' i j) _ (abs_nonneg _) hc
    apply (atom_bound (b i) x j.val s hx).trans
    have hh : (j.val:ℝ) ≤ K := by exact_mod_cast j.isLt.le
    have hh' := hb' i
    gcongr
  simp only [poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- On the larger grid the exponential polynomial is either tiny or
at least A in absolute value. It cannot be tiny on all of the
smaller grid if its high derivative and nonzero coefficients obey
the displayed bounds. -/
theorem propagation {ι : Type} [Fintype ι] {K : ℕ}
    (b : ι → ℝ) (c : ι → Fin K → ℝ) (s g : Finset ℝ)
    {B d D E H A : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hfreq : ∀ i, 0 ≤ b i ∧ b i ≤ B)
    (hgap : ∀ i j, i ≠ j → d ≤ |b i-b j|)
    (hc : ∀ i j, c i j ≠ 0 → 1 ≤ |c i j|)
    (hne : ∃ i j, c i j ≠ 0)
    (hcard : g.card = Fintype.card ι * K) (hsg : s ⊆ g)
    (hg : ∀ x ∈ g, x ∈ Icc (0:ℝ) 1) (hD : 1 ≤ D)
    (hsep : ∀ x ∈ g, ∀ y ∈ g, x≠y → 1 ≤ D*|x-y|)
    (hz : 0 ≤ E) (he : ∀ x ∈ s, |poly b c 0 x| ≤ E)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, |poly b c s.card x| ≤ H*(s.card.factorial:ℝ))
    (ha : ∀ x ∈ g, |poly b c 0 x| ≤ E ∨ A ≤ |poly b c 0 x|)
    (hr : H+2*((s.card:ℝ)*(E*D^s.card*(1+(s.card:ℝ))^s.card)) < A) :
    d^g.card ≤ (1+B)^g.card * ((g.card:ℝ)*(E*D^g.card*(1+(g.card:ℝ))^g.card)) := by
  apply separation b c g hb hd hd' hfreq hgap hc hne hcard hg hD hsep hz
  intro x hx
  refine (ha x hx).resolve_right (not_le.mpr ?_)
  exact (extrapolate (smooth_poly b c) (fun y hy => hg _ (hsg hy)) hD
    (fun y hy z hz => hsep _ (hsg hy) _ (hsg hz)) hz he hh x (hg x hx)).trans_lt hr

lemma factorial_bound {m : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (h : R*exp 9 ≤ m) : R^m ≤ exp (-8*m)*(m.factorial:ℝ) := by
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ R*exp 9) h m
  rw [mul_pow,← exp_nat_mul] at ht
  have hs := Real.pow_div_factorial_le_exp (x:=(m:ℝ)) (by positivity) m
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp hs
  apply le_of_mul_le_mul_right _ (exp_pos ((m:ℝ)*9))
  apply (ht.trans hh).trans_eq
  rw [mul_right_comm,← exp_add,show -8*(m:ℝ)+m*9=m by ring]


/-! ## Explicit estimates for real exponentials -/

lemma exp_distance {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |exp x - exp y| ≤ exp A * |x-y| := by
  have hh (s t : ℝ) (hs : s ≤ A) (hst : t ≤ s) :
      exp s-exp t ≤ exp A * (s-t) := by
    have he := Real.add_one_le_exp (t-s)
    rw [exp_sub] at he
    have hl := (le_div_iff₀ (exp_pos s)).mp he
    exact le_trans (b:=exp s*(s-t)) (by linarith only [hl])
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (sub_nonneg.mpr hst))
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh x y hx h
  rw [abs_sub_comm (exp x) (exp y),abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh y x hy h

lemma geometric_bound {a A : ℝ} (h : |a| ≤ exp A) (n : ℕ) :
    |a^n| ≤ exp ((n:ℝ)*A) := by
  rw [abs_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h n

lemma sum_size {ι : Type} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card:ℝ)*C := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

lemma mesh_error {m n i j : ℕ} (hn : 0 < n)
    (a b : ℝ) (l : ℕ) :
    (l:ℝ)*(i*a+j*b) - ((l:ℝ)*a/n)*(i*(n:ℝ)+j*m) =
      -((l:ℝ)*j/n)*(m*a-n*b) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

lemma scale_exp {x y a b : ℝ} {i j l : ℕ} (ha : x=exp a) (hb : y=exp b) :
    (x^i*y^j)^l = exp ((l:ℝ)*(i*a+j*b)) := by
  rw [ha,hb,exp_nat_mul,exp_add,exp_nat_mul,exp_nat_mul]

lemma mesh_separated {m n : ℕ} (hc : Nat.Coprime m n)
    {i i' j j' : ℕ} (hj : j < n) (hj' : j' < n)
    (h : i*n+j*m=i'*n+j'*m) : i=i' ∧ j=j' := by
  have hh : j*m ≡ j'*m [MOD n] := by
    have h₁ : i*n+j*m ≡ j*m [MOD n] := by
      simp
    have h₂ : i'*n+j'*m ≡ j'*m [MOD n] := by
      simp
    rw [h] at h₁
    exact h₁.symm.trans h₂
  have hjj := Nat.ModEq.cancel_right_of_coprime hc.symm hh
  have hje : j=j' := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] using hjj
  rw [hje] at h
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (Nat.add_right_cancel h),hje⟩


/-! ## The two nested grids -/

abbrev Pad (R : ℕ) := Fin R × Fin R

def weight (m n : ℕ) {R : ℕ} (w : Pad R) : ℕ := w.1.val*n+w.2.val*m

def sample (m n : ℕ) (D : ℝ) {R : ℕ} (w : Pad R) : ℝ :=
  (weight m n w:ℝ)/D

def grid (m n R : ℕ) (D : ℝ) : Finset ℝ :=
  Finset.univ.image (fun w : Pad R => sample m n D w)

lemma weight_inj {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n) :
    Function.Injective (weight m n (R:=R)) := by
  intro a b h
  have hh := mesh_separated hc (a.2.isLt.trans_le hr) (b.2.isLt.trans_le hr) h
  exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)

lemma sample_inj {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n)
    {D : ℝ} (hd : 0 < D) : Function.Injective (sample m n D (R:=R)) := by
  intro a b h
  unfold sample at h
  have he := (div_left_inj' hd.ne').mp h
  exact weight_inj hc hr (by exact_mod_cast he)

lemma grid_card {m n R : ℕ} (hc : Nat.Coprime m n) (hr : R ≤ n)
    {D : ℝ} (hd : 0 < D) : (grid m n R D).card=R^2 := by
  unfold grid
  rw [Finset.card_image_of_injective _ (sample_inj hc hr hd)]
  simp [Pad,sq]

lemma grid_subset {m n R S : ℕ} (hrs : R ≤ S) (D : ℝ) :
    grid m n R D ⊆ grid m n S D := by
  intro t ht
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨(Fin.castLE hrs w.1,Fin.castLE hrs w.2),Finset.mem_univ _,rfl⟩

lemma weight_le {m n R : ℕ} (hm : m ≤ n) (w : Pad R) :
    weight m n w ≤ 2*R*n := by
  unfold weight
  have h := Nat.mul_le_mul w.1.isLt.le (le_refl n)
  have h' := Nat.mul_le_mul w.2.isLt.le hm
  nlinarith only [h,h']

lemma in_grid {m n R : ℕ} (hm : m ≤ n) {D : ℝ} (hd : 0 < D)
    (h : 2*(R:ℝ)*n ≤ D) : ∀ x ∈ grid m n R D, x ∈ Icc (0:ℝ) 1 := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
  unfold sample
  exact ⟨by positivity,(div_le_iff₀ hd).mpr (by
    rw [one_mul]
    exact le_trans (by exact_mod_cast weight_le hm w) h)⟩

lemma separated_grid (m n R : ℕ) {D : ℝ} (hd : 0 < D) :
    ∀ x ∈ grid m n R D, ∀ y ∈ grid m n R D, x≠y → 1 ≤ D*|x-y| := by
  intro x hx y hy hxy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  have h : weight m n a ≠ weight m n b := by
    intro he
    exact hxy (by unfold sample;rw [he])
  have ht : (1:ℤ) ≤ |(weight m n a:ℤ)-weight m n b| := by
    have := abs_pos.mpr (show (weight m n a:ℤ)-weight m n b ≠ 0 by omega)
    omega
  unfold sample
  rw [← sub_div,abs_div,abs_of_pos hd,mul_div_cancel₀ _ hd.ne']
  exact_mod_cast ht


/-! ## Evaluation of the coefficient box at a grid point -/

section Entries

variable {I : Type} {P K R : ℕ}

def entry (a b : I → ℝ) (m n : ℕ) (w : Pad R) (q : Fin P × Fin K) (i : I) :=
  (weight m n w:ℝ)^q.2.val * ((a i)^w.1.val*(b i)^w.2.val)^q.1.val

def evaluate (a b : I → ℝ) (m n : ℕ) (c : Fin P × Fin K → ℤ) (w : Pad R) : I → ℝ :=
  ∑ q, (c q:I → ℝ) * entry a b m n w q

lemma entry_mem {S : Subring (I → ℝ)} {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (m n : ℕ) (w : Pad R) (q : Fin P × Fin K) : entry a b m n w q ∈ S := by
  have h := S.mul_mem (S.pow_mem (natCast_mem S (weight m n w)) q.2.val)
    (S.pow_mem (S.mul_mem (S.pow_mem ha w.1.val) (S.pow_mem hb w.2.val)) q.1.val)
  exact h

lemma evaluate_mem {S : Subring (I → ℝ)} {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (m n : ℕ) (c : Fin P × Fin K → ℤ) (w : Pad R) : evaluate a b m n c w ∈ S :=
  S.sum_mem (fun q _ => S.mul_mem (intCast_mem S _) (entry_mem ha hb m n w q))

lemma evaluate_apply (a b : I → ℝ) (m n : ℕ) (c : Fin P × Fin K → ℤ)
    (w : Pad R) (i : I) : evaluate a b m n c w i =
      ∑ q, (c q:ℝ)*entry a b m n w q i := by
  simp only [evaluate,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply]

lemma power_bound {a b : ℝ} (ha : |a| ≤ exp 50) (hb : |b| ≤ exp 50)
    (w : Pad R) (q : Fin P) {B : ℝ} (h : 100*(R:ℝ)*P ≤ B) :
    |(a^w.1.val*b^w.2.val)^q.val| ≤ exp B := by
  have h₁ := geometric_bound ha w.1.val
  have h₂ := geometric_bound hb w.2.val
  have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul,← exp_add] at hh
  have hr : (w.1.val:ℝ)*50+(w.2.val:ℝ)*50 ≤ 100*(R:ℝ) := by
    have hu : (w.1.val:ℝ) ≤ R := by exact_mod_cast w.1.isLt.le
    have hv : (w.2.val:ℝ) ≤ R := by exact_mod_cast w.2.isLt.le
    linarith
  refine (geometric_bound hh q.val).trans (exp_le_exp.mpr (le_trans ?_ h))
  rw [mul_comm (100*(R:ℝ))]
  exact mul_le_mul (by exact_mod_cast q.isLt.le) hr (by positivity) (by positivity)

lemma weight_bound {m n : ℕ} (hm : m ≤ n) (w : Pad R) {D : ℝ}
    (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (j : Fin K) :
    (weight m n w:ℝ)^j.val ≤ D^K := by
  have hle : (weight m n w:ℝ) ≤ D := (by exact_mod_cast weight_le hm w :
      (weight m n w:ℝ) ≤ 2*(R:ℝ)*n).trans hs
  exact (pow_le_pow_left₀ (by positivity) hle _).trans (pow_le_pow_right₀ hd j.isLt.le)

lemma entry_bound {a b : I → ℝ} {m n : ℕ} (hm : m ≤ n) (w : Pad R)
    {D B : ℝ} (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B)
    (q : Fin P × Fin K) (i : I) (ha : |a i| ≤ exp 50) (hb : |b i| ≤ exp 50) :
    |entry a b m n w q i| ≤ D^K * exp B := by
  unfold entry
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (weight m n w:ℝ)^q.2.val)]
  exact mul_le_mul (weight_bound hm w hd hs _) (power_bound ha hb w _ hB)
    (abs_nonneg _) (by positivity)

lemma table_bound {a b : I → ℝ} {m n : ℕ} (hm : m ≤ n) (w : Pad R)
    {D B H : ℝ} (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B)
    (i : I) (ha : |a i| ≤ exp 50) (hb : |b i| ≤ exp 50)
    (c : Fin P × Fin K → ℝ) (hc : ∀ q, |c q| ≤ H) :
    |∑ q, c q*entry a b m n w q i| ≤ (P:ℝ)*K*(H*D^K*exp B) := by
  have h (q : Fin P × Fin K) (_ : q ∈ Finset.univ) :
      |c q*entry a b m n w q i| ≤ H*D^K*exp B := by
    rw [abs_mul,mul_assoc H]
    exact mul_le_mul (hc q) (entry_bound hm w hd hs hB q i ha hb)
      (abs_nonneg _) ((abs_nonneg _).trans (hc q))
  simpa using sum_size Finset.univ (fun q => c q*entry a b m n w q i) _ h

end Entries


section Evaluation

variable {I : Type} [Fintype I] {P K R : ℕ}

def scaled (D : ℝ) (c : Fin P × Fin K → ℤ) (l : Fin P) (k : Fin K) :=
  (c (l,k):ℝ)*D^k.val

def freq (a D : ℝ) (n : ℕ) (l : Fin P) := (l.val:ℝ)*a/n*D

lemma scaled_gt {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    (i : Fin P) (j : Fin K) (h : scaled D c i j ≠ 0) : 1 ≤ |scaled D c i j| := by
  have h₁ : c (i,j) ≠ 0 := by intro hc;simp [scaled,hc] at h
  have h₂ : (1:ℤ) ≤ |c (i,j)| := by have := abs_pos.mpr h₁;omega
  rw [scaled,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^j.val)]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast h₂) (one_le_pow₀ hd)

lemma scaled_ne {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    (hne : ∃ j, c j ≠ 0) : ∃ i j, scaled D c i j ≠ 0 := by
  obtain ⟨⟨i,j⟩,h⟩ := hne
  exact ⟨i,j,mul_ne_zero (by exact_mod_cast h) (pow_ne_zero _ (by linarith : D ≠ 0))⟩

lemma scaled_le {c : Fin P × Fin K → ℤ} {D : ℝ} (hd : 1 ≤ D)
    {H : ℕ} (h : ∀ q, |c q| ≤ H) (l : Fin P) (j : Fin K) :
    |scaled D c l j| ≤ H*D^K := by
  rw [scaled,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D^j.val)]
  exact mul_le_mul (by exact_mod_cast h (l,j)) (pow_le_pow_right₀ hd j.isLt.le)
    (by positivity) (by positivity)

lemma small_relations (S : Subring (I → ℝ)) (hs : DiscreteNorm S)
    (a b : I → ℝ) (ha : a ∈ S) (hb : b ∈ S) (hα : ∀ i, |a i| ≤ exp 50)
    (hβ : ∀ i, |b i| ≤ exp 50) (hi : Nonempty I)
    {m n : ℕ} (hm : m ≤ n) {D B : ℝ} (hd : 1 ≤ D)
    (hw : 2*(R:ℝ)*n ≤ D) (hB : 100*(R:ℝ)*P ≤ B) (H L : ℕ)
    (hsize : (P:ℝ)*K*((H:ℝ)*D^K*exp B) ≤ L)
    (hcard : (2*L+1)^(R^2*Fintype.card I)<(H+1)^(P*K)) :
    ∃ c : Fin P × Fin K → ℤ, (∃ u, c u ≠ 0) ∧ (∀ u, |c u| ≤ H) ∧
      ∀ w : Pad R, ∀ i, evaluate a b m n c w i=0 := by
  have hcount : (2*L+1)^(Fintype.card (Pad R)*Fintype.card I) <
      (H+1)^Fintype.card (Fin P × Fin K) := by simpa [Pad,sq] using hcard
  obtain ⟨c,hne,hh,hv⟩ := box_exists
    (fun (w : Pad R) (q : Fin P × Fin K) => entry a b m n w q) hs hi
    (fun w q => entry_mem ha hb m n w q) H L hcount (by
      intro c w i
      refine (table_bound hm w hd hw hB i (hα i) (hβ i) (fun u => ((c u).val:ℝ)) ?_).trans hsize
      intro u
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.le_of_lt_succ (c u).isLt))
  exact ⟨c,hne,hh,fun w i => by rw [evaluate_apply];exact hv w i⟩

lemma poly_eval (a D : ℝ) (m n : ℕ) (hd : 1 ≤ D)
    (c : Fin P × Fin K → ℤ) (w : Pad R) :
    poly (freq a D n) (scaled D c) 0 (sample m n D w) =
      ∑ q : Fin P × Fin K, (c q:ℝ)*(weight m n w:ℝ)^q.2.val *
        exp (((q.1.val:ℝ)*a/n)*(weight m n w:ℝ)) := by
  have hz : D ≠ 0 := by linarith
  simp only [poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  unfold scaled freq sample
  rw [mul_assoc _ D, mul_div_cancel₀ _ hz]
  rw [← mul_assoc, mul_assoc _ (D^_),← mul_pow,mul_div_cancel₀ _ hz]

omit [Fintype I] in
lemma distance_at (a b : I → ℝ) (z : I) {α β D B L : ℝ}
    (ha : a z=exp α) (hb : b z=exp β)
    {m n H : ℕ} (hm : m ≤ n) (hn : 0 < n) (hr : R ≤ n)
    (hd : 1 ≤ D) (hs : 2*(R:ℝ)*n ≤ D)
    (hδ : |m*α-n*β| ≤ exp (-L)) (c : Fin P × Fin K → ℤ) (hc : ∀ q, |c q| ≤ H)
    (w : Pad R)
    (hleft : ∀ l : Fin P, (l.val:ℝ)*(w.1.val*α+w.2.val*β) ≤ B)
    (hright : ∀ l : Fin P, (l.val:ℝ)*α/n*(weight m n w:ℝ) ≤ B) :
    |evaluate a b m n c w z - poly (freq α D n) (scaled D c) 0 (sample m n D w)| ≤
      ((P:ℝ)*K*(H*D^K*exp B))*P*exp (-L) := by
  rw [evaluate_apply,poly_eval _ _ _ _ hd,← Finset.sum_sub_distrib]
  let V := (H:ℝ)*D^K*(exp B*(P*exp (-L)))
  have h (q : Fin P × Fin K) :
      |(c q:ℝ)*entry a b m n w q z - (c q:ℝ)*(weight m n w:ℝ)^q.2.val *
        exp (((q.1.val:ℝ)*α/n)*(weight m n w:ℝ))| ≤ V := by
    have hmul : (q.1.val:ℝ)*w.2.val/n ≤ P := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
      exact mul_le_mul (by exact_mod_cast q.1.isLt.le)
        (by exact_mod_cast w.2.isLt.le.trans hr) (by positivity) (by positivity)
    have hdiff := exp_distance (hleft q.1) (hright q.1)
    have he : (q.1.val:ℝ)*(w.1.val*α+w.2.val*β) - (q.1.val:ℝ)*α/n*(weight m n w:ℝ) =
        -((q.1.val:ℝ)*w.2.val/n)*(m*α-n*β) := by
      simpa only [weight,Nat.cast_add,Nat.cast_mul] using
        mesh_error (m:=m) (i:=w.1.val) (j:=w.2.val) hn α β q.1.val
    rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity :
      0 ≤ (q.1.val:ℝ)*w.2.val/n)] at hdiff
    have hdist := hdiff.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hmul hδ (abs_nonneg _) (by positivity)) (exp_pos _).le)
    rw [entry,scale_exp ha hb,← mul_assoc,← mul_sub,abs_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (weight m n w:ℝ)^q.2.val)]
    exact mul_le_mul (mul_le_mul (by exact_mod_cast hc q) (weight_bound hm w hd hs _)
      (by positivity) (by positivity)) hdist (abs_nonneg _) (by positivity)
  apply le_trans (sum_size _ _ V (fun q _ => h q))
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,V]
  apply le_of_eq
  ring

end Evaluation


/-! ## Quantitative criterion with separate scalar hypotheses -/

structure Layout where
  R : ℕ
  T : ℕ
  P : ℕ
  K : ℕ
  H : ℕ
  Z : ℕ
  m : ℕ
  n : ℕ
  L : ℝ
  D : ℝ
  B : ℝ
  d : ℝ
  V : ℝ
  E : ℝ
  A : ℝ
  J : ℝ
  npos : 0 < n
  index : m ≤ n
  coprime : Nat.Coprime m n
  left : R ≤ T
  right : T ≤ n
  count : T^2=P*K
  Ddef : D=2*(T:ℝ)*n
  Dmin : 1 ≤ D
  Bdef : B=100*(T:ℝ)*P
  dpos : 0 ≤ d
  dmax : d ≤ 1
  Epos : 0 ≤ E
  Vmin : 1 ≤ V
  Vmax : V ≤ Z
  boxes : (2*Z+1)^(R^2*24)<(H+1)^(P*K)
  amplitudes : (P:ℝ)*K*((H:ℝ)*D^K*exp B) ≤ V
  accuracy : V*P*exp (-L) ≤ E
  exactness : (A+E)*V^24 < 1
  threshold : 0 ≤ A
  derivative : ((K:ℝ)+B)*exp 9 ≤ ((R^2:ℕ):ℝ)
  decay : V*exp (-8*((R^2:ℕ):ℝ)) ≤ J
  extend : J+2*(((R^2:ℕ):ℝ)*(E*D^(R^2)*(1+((R^2:ℕ):ℝ))^(R^2))) < A
  independent : (1+B)^(T^2) * (((T^2:ℕ):ℝ)*(E*D^(T^2)*(1+((T^2:ℕ):ℝ))^(T^2))) < d^(T^2)

namespace Layout

variable (p : Layout)

lemma Bpos : 0 ≤ p.B := by rw [p.Bdef];positivity

lemma mesh (r : ℕ) (h : r ≤ p.T) : 2*(r:ℝ)*p.n ≤ p.D := by
  rw [p.Ddef];gcongr

lemma frequencies {α : ℝ} (hα : p.d ≤ α) (hu : α ≤ 50) (i : Fin p.P) :
    0 ≤ freq α p.D p.n i ∧ freq α p.D p.n i ≤ p.B := by
  have ha := p.dpos.trans hα
  have hn := p.npos
  have hi : (i.val:ℝ) ≤ p.P := by exact_mod_cast i.isLt.le
  rw [freq,p.Ddef,p.Bdef]
  refine ⟨by positivity,?_⟩
  rw [show (i.val:ℝ)*α/p.n*(2*p.T*p.n) = 2*p.T*(i.val:ℝ)*α by
    have hh : (p.n:ℝ) ≠ 0 := by positivity
    field_simp]
  have hh := mul_le_mul hi hu ha (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg p.T : (0:ℝ) ≤ p.T)]

lemma distances {α : ℝ} (hα : p.d ≤ α) (i j : Fin p.P) (hij : i≠j) :
    p.d ≤ |freq α p.D p.n i-freq α p.D p.n j| := by
  have hp := p.dpos.trans hα
  have hn : (p.n:ℝ) ≠ 0 := by exact_mod_cast p.npos.ne'
  have ht : 0 < p.T := by
    by_contra! h
    have hd := p.Dmin
    rw [p.Ddef,show p.T=0 by omega] at hd
    norm_num at hd
  have hi : (1:ℤ) ≤ |(i.val:ℤ)-j.val| := by
    have := abs_pos.mpr (show (i.val:ℤ)-j.val ≠ 0 by omega)
    omega
  have hr : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by exact_mod_cast hi
  have he : freq α p.D p.n i-freq α p.D p.n j =
      (((i.val:ℝ)-j.val)*(2*p.T))*α := by
    rw [freq,freq,p.Ddef];field_simp
  rw [he,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*p.T)]
  have ht' : (1:ℝ) ≤ 2*p.T := by exact_mod_cast (show 1 ≤ 2*p.T by omega)
  exact hα.trans (le_mul_of_one_le_left hp (one_le_mul_of_one_le_of_one_le hr ht'))

lemma approximate {I : Type} (a b : I → ℝ) (z : I)
    {α β : ℝ} (ha : a z=exp α) (hb : b z=exp β)
    (hα : p.d ≤ α) (hα' : α ≤ 50) (hβ : β ≤ 50)
    (hδ : |p.m*α-p.n*β| ≤ exp (-p.L))
    (c : Fin p.P × Fin p.K → ℤ) (hc : ∀ q, |c q| ≤ p.H)
    {r : ℕ} (hr : r ≤ p.T) (w : Pad r) :
    |evaluate a b p.m p.n c w z - poly (freq α p.D p.n) (scaled p.D c)
      0 (sample p.m p.n p.D w)| ≤ p.E := by
  have h₁ (l : Fin p.P) : (l.val:ℝ)*(w.1.val*α+w.2.val*β) ≤ p.B := by
    have ha : (w.1.val:ℝ) ≤ p.T := by exact_mod_cast w.1.isLt.le.trans hr
    have hb : (w.2.val:ℝ) ≤ p.T := by exact_mod_cast w.2.isLt.le.trans hr
    have hl : (l.val:ℝ) ≤ p.P := by exact_mod_cast l.isLt.le
    have h : (w.1.val:ℝ)*α+w.2.val*β ≤ 100*p.T := by
      linarith only [ha,hb,mul_le_mul_of_nonneg_left hα' (Nat.cast_nonneg w.1.val),
        mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg w.2.val)]
    rw [p.Bdef,mul_comm (100*(p.T:ℝ))]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ l.val)).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))
  have h₂ (l : Fin p.P) : (l.val:ℝ)*α/p.n*(weight p.m p.n w:ℝ) ≤ p.B := by
    have hh : (weight p.m p.n w:ℝ) ≤ p.D :=
      le_trans (by exact_mod_cast weight_le p.index w) (p.mesh r hr)
    have hp := p.dpos.trans hα
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (p.frequencies hα hα' l).2
  refine (distance_at a b z ha hb p.index p.npos (hr.trans p.right) p.Dmin
    (p.mesh _ hr) hδ c hc w h₁ h₂).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.amplitudes
    (Nat.cast_nonneg _)) (exp_pos _).le).trans p.accuracy


set_option maxHeartbeats 1400000 in
theorem lower {I : Type} [Fintype I] (S : Subring (I → ℝ)) (hs : DiscreteNorm S)
    (deg : Fintype.card I ≤ 24)
    (a b : I → ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) (α β : ℝ) (hea : a z=exp α) (heb : b z=exp β)
    (hα : p.d ≤ α) (hα' : α ≤ 50) (hβ : β ≤ 50) :
    exp (-p.L) < |p.m*α-p.n*β| := by
  by_contra! hδ
  have hd := p.Dmin
  have hd' : 0 < p.D := by linarith
  have hb0 := p.Bpos
  have hB (r : ℕ) (hr : r ≤ p.T) : 100*(r:ℝ)*p.P ≤ p.B := by rw [p.Bdef];gcongr
  have hcard : (2*p.Z+1)^(p.R^2*Fintype.card I)<(p.H+1)^(p.P*p.K) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ deg)) p.boxes
  obtain ⟨c,hc₀,hc,he⟩ := small_relations (K:=p.K) S hs a b ha hb hua hub ⟨z⟩ p.index
    p.Dmin (p.mesh p.R p.left) (hB p.R p.left) p.H p.Z (p.amplitudes.trans p.Vmax) hcard
  let s := grid p.m p.n p.R p.D
  let g := grid p.m p.n p.T p.D
  let y := poly (freq α p.D p.n) (scaled p.D c)
  have hdist {r : ℕ} (hr : r ≤ p.T) (w : Pad r) := p.approximate a b z hea heb hα hα' hβ hδ c hc hr w
  have hsmall : ∀ x ∈ s, |y 0 x| ≤ p.E := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    simpa only [he w z,zero_sub,abs_neg] using hdist p.left w
  have hall : ∀ x ∈ g, |y 0 x| ≤ p.E ∨ p.A ≤ |y 0 x| := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    have h := hdist (le_refl p.T) w
    let f := evaluate a b p.m p.n c w
    have hu (i : I) : |f i| ≤ p.V := by
      unfold f
      rw [evaluate_apply]
      exact (table_bound p.index w hd (p.mesh p.T le_rfl) (hB _ le_rfl) i (hua i) (hub i)
        (fun q => (c q:ℝ)) (H:=(p.H:ℝ)) (fun q => by exact_mod_cast hc q)).trans p.amplitudes
    apply Or.symm
    by_cases hh : p.A ≤ |y 0 (sample p.m p.n p.D w)|
    · exact .inl hh
    right
    have ht : |f z| ≤ p.A+p.E := by
      have hv := abs_sub_abs_le_abs_sub (f z) (y 0 (sample p.m p.n p.D w))
      have he' := hv.trans h
      linarith only [hh,he']
    have hf : f=0 := force_zero hs (evaluate_mem ha hb _ _ _ _) z p.Vmin hu
      (lt_of_le_of_lt (mul_le_mul ht (pow_le_pow_right₀ p.Vmin deg) (pow_nonneg (le_trans zero_le_one p.Vmin) _)
        (by exact add_nonneg p.threshold p.Epos)) p.exactness)
    change |f z-y 0 (sample p.m p.n p.D w)| ≤ p.E at h
    simpa only [hf,Pi.zero_apply,zero_sub,abs_neg] using h
  have hg : g.card=p.T^2 := grid_card p.coprime p.right hd'
  have hsc : s.card=p.R^2 := grid_card p.coprime (p.left.trans p.right) hd'
  have hh : ∀ x ∈ Icc (0:ℝ) 1, |y s.card x| ≤ p.J*(s.card.factorial:ℝ) := by
    intro x hx
    have hf (i : Fin p.P) : |freq α p.D p.n i| ≤ p.B := by
      have h := p.frequencies hα hα' i
      rw [abs_of_nonneg h.1];exact h.2
    have ht := poly_bound _ _ hb0 (by positivity : 0 ≤ (p.H:ℝ)*p.D^p.K) hf
      (scaled_le hd hc) x hx s.card
    rw [Fintype.card_fin] at ht
    refine ht.trans ?_
    have hd1 := factorial_bound (by positivity : 0 ≤ (p.K:ℝ)+p.B) p.derivative
    rw [hsc]
    exact (mul_le_mul p.amplitudes hd1 (by positivity) (le_trans zero_le_one p.Vmin)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right p.decay (Nat.cast_nonneg _)))
  have hc' := propagation (freq α p.D p.n) (scaled p.D c) s g hb0 p.dpos p.dmax
    (p.frequencies hα hα') (p.distances hα) (scaled_gt hd) (scaled_ne hd hc₀)
    (by rw [hg,Fintype.card_fin,p.count]) (grid_subset p.left _)
    (in_grid p.index hd' (p.mesh p.T le_rfl)) hd (separated_grid _ _ _ hd') p.Epos
    hsmall hh hall (by rw [hsc];exact p.extend)
  rw [hg] at hc'
  exact p.independent.not_ge hc'

end Layout


/-! ## A choice of parameters for degree at most 24 -/

lemma nine_exp : exp 9 ≤ 10000 := by
  have h : exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (exp_pos _).le h 9
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma exp_hundred : (10:ℝ)^29 ≤ exp 100 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 100
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h]

def side (t : ℕ) := 10^13*t
def levels (t : ℕ) := 10^6*t
def powers (t : ℕ) := 64*10^20*t

lemma count_eq (t : ℕ) : (8*side t)^2=levels t * powers t := by
  unfold side levels powers
  ring

lemma side_large {t : ℕ} (ht : 100 ≤ t) :
    10^6 ≤ ((side t^2:ℕ):ℝ) := by
  have hh : (10:ℕ)^6 ≤ side t^2 := by
    have hx : 10^3 ≤ side t := by unfold side;omega
    exact (show (10:ℕ)^6=(10^3)^2 by norm_num).le.trans (Nat.pow_le_pow_left hx 2)
  exact_mod_cast hh

lemma card_upper {t : ℕ} (ht : 100 ≤ t) :
    1+(((8*side t)^2:ℕ):ℝ) ≤ exp (2*t) := by
  have h₁ := Real.pow_div_factorial_le_exp (x:=(t:ℝ)) (Nat.cast_nonneg t : (0:ℝ) ≤ t) 2
  have h₂ : (10:ℝ)^29 ≤ exp t :=
    exp_hundred.trans (Real.exp_le_exp.mpr (by exact_mod_cast ht))
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (exp_pos _).le
  rw [← exp_add,← two_mul] at h₃
  norm_num [Nat.factorial] at h₃
  unfold side
  push_cast
  have hh : (100:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith only [h₃,pow_le_pow_left₀ (by norm_num) hh 2]


lemma width_upper {t n : ℕ} (ht : 100 ≤ t) (hn : (n:ℝ) ≤ exp t) :
    2*((8*side t:ℕ):ℝ)*n ≤ exp (2*t) := by
  have ha : (50:ℝ) ≤ t/2 := by linarith [show (100:ℝ) ≤ t by exact_mod_cast ht]
  have hb := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 50
  rw [← exp_nat_mul] at hb
  norm_num at hb
  have hc := hb.trans (exp_le_exp.mpr ha)
  have hd : (t:ℝ)/2 ≤ exp (t/2) := by linarith [Real.add_one_le_exp ((t:ℝ)/2)]
  have h := mul_le_mul hc hd (by positivity) (exp_pos _).le
  rw [← exp_add,add_halves] at h
  have he : 2*((8*side t:ℕ):ℝ) ≤ exp t := by
    unfold side
    push_cast
    linarith only [h,(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  rw [two_mul (t:ℝ),exp_add]
  exact mul_le_mul he hn (by positivity) (exp_pos _).le

lemma count_box (M N : ℕ) (hm : 10^6 ≤ (M:ℝ)) (hn : N=64*M) :
    (2*⌈exp ((M:ℝ)/700)⌉₊+1)^(M*24)<(⌊exp ((M:ℝ)/1000)⌋₊+1)^N := by
  let z := ⌈exp ((M:ℝ)/700)⌉₊
  let h := ⌊exp ((M:ℝ)/1000)⌋₊
  have hz : (z:ℝ) < exp ((M:ℝ)/700)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hh : exp ((M:ℝ)/1000)<(h:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : (2:ℝ)*z+1 ≤ exp ((M:ℝ)/500) := by
    have h₁ : 5 ≤ exp ((M:ℝ)/500-M/700) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h₂ : 1 ≤ exp ((M:ℝ)/700) := one_le_exp (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₁ (exp_pos ((M:ℝ)/700)).le
    rw [← exp_add,sub_add_cancel] at h₃
    linarith
  have ht := pow_le_pow_left₀ (by positivity) h₀ (M*24)
  have hu := pow_le_pow_left₀ (exp_pos _).le hh.le N
  rw [← exp_nat_mul] at ht hu
  have h : ((M*24:ℕ):ℝ)*((M:ℝ)/500) < (N:ℝ)*((M:ℝ)/1000) := by
    rw [hn]
    push_cast
    nlinarith
  exact_mod_cast lt_of_le_of_lt ht (lt_of_lt_of_le (exp_lt_exp.mpr h) hu)


lemma amplitude_bound {M P K : ℕ} {t D B : ℝ}
    (hM : 10^6*t ≤ M) (hK : t*K=64*(M:ℝ)/10^6)
    (hB : B=(M:ℝ)/12500) (hN : (P:ℝ)*K ≤ exp (2*t))
    (hD : D ≤ exp (2*t)) (hd : 0 ≤ D) :
    (P:ℝ)*K*((⌊exp ((M:ℝ)/1000)⌋₊:ℝ)*D^K*exp B) ≤ exp ((M:ℝ)/700) := by
  calc
    _ ≤ exp (2*t)*(exp ((M:ℝ)/1000)*(exp (2*t))^K*exp B) := by
      gcongr
      exact Nat.floor_le (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith only [hM,hK,hB,(Nat.cast_nonneg M : (0:ℝ) ≤ M)]

lemma correction {j N : ℕ} {t L D : ℝ}
    (ht : 0 ≤ t) (hj : j ≤ N) (hn : 1 ≤ (N:ℝ)) (hN : 1+(N:ℝ) ≤ exp (2*t))
    (hD : D ≤ exp (2*t)) (hd : 0 ≤ D) :
    (j:ℝ)*(exp (-L/2)*D^j*(1+(j:ℝ))^j) ≤ exp (6*t*N-L/2) := by
  have hh : 1+(j:ℝ) ≤ exp (2*t) :=
    (add_le_add_right (by exact_mod_cast hj : (j:ℝ) ≤ N) 1).trans hN
  have hh' : (j:ℝ) ≤ exp (2*t) := by linarith only [hh]
  have he : 1 ≤ exp (2*t) := one_le_exp (by positivity)
  calc
    _ ≤ exp (2*t)*(exp (-L/2)*exp (2*t)^N*exp (2*t)^N) := by
      have h₁ := (pow_le_pow_left₀ hd hD j).trans (pow_le_pow_right₀ he hj)
      have h₂ := (pow_le_pow_left₀ (by positivity) hh j).trans (pow_le_pow_right₀ he hj)
      gcongr
    _ ≤ _ := by
      simp only [← exp_nat_mul,← exp_add,exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hn ht]

lemma exact_norm {M : ℕ} (hM : (2:ℝ) ≤ M) {L : ℝ} (hL : 2*(M:ℝ) ≤ L) :
    (exp (-(M:ℝ))+exp (-L/2))*exp ((M:ℝ)/700)^24 < 1 := by
  rw [← exp_nat_mul]
  have hh : exp (-L/2) ≤ exp (-(M:ℝ)) := exp_le_exp.mpr (by linarith only [hL])
  calc
    _ ≤ (exp 1*exp (-(M:ℝ)))*exp ((24:ℕ)*((M:ℝ)/700)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact le_trans (by linarith only [hh] : _ ≤ 2*exp (-(M:ℝ)))
        (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le)
    _ < _ := by
      rw [← exp_add,← exp_add,exp_lt_one_iff]
      push_cast
      linarith only [hM,hL]

lemma derivative_budget {M K : ℕ} {B t : ℝ} (ht : 100 ≤ t)
    (hK : t*K=64*(M:ℝ)/10^6) (hB : B=(M:ℝ)/12500) :
    ((K:ℝ)+B)*exp 9 ≤ M := by
  have hb : 0 ≤ B := by rw [hB];positivity
  have hk := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg K)
  exact (mul_le_mul_of_nonneg_left nine_exp (by positivity : (0:ℝ) ≤ K+B)).trans
    (by linarith only [hk,hK,hB,(Nat.cast_nonneg M : (0:ℝ) ≤ M)])

lemma two_errors {t L D : ℝ} {M N : ℕ}
    (ht : 100 ≤ t) (hm : 10^6*t ≤ M) (hn : N=64*M)
    (he : 1+(N:ℝ) ≤ exp (2*t)) (hd : 0 ≤ D) (hD : D ≤ exp (2*t))
    (hL : (2000+20*t)*N ≤ L/10) :
    exp (-7*(M:ℝ)) + 2*((M:ℝ)*(exp (-L/2)*D^M*(1+(M:ℝ))^M)) < exp (-(M:ℝ)) ∧
    ∀ B : ℝ, 0 ≤ B → B ≤ N →
      (1+B)^N*((N:ℝ)*(exp (-L/2)*D^N*(1+(N:ℝ))^N)) < exp (-1200)^N := by
  have ht0 : 0 ≤ t := by linarith
  have hm1 : 1 ≤ (M:ℝ) := by linarith
  have hmn : M ≤ N := by omega
  have hn1 : 1 ≤ (N:ℝ) := hm1.trans (by exact_mod_cast hmn)
  have hnm : (N:ℝ)=64*M := by exact_mod_cast hn
  have htn := mul_le_mul_of_nonneg_left hn1 ht0
  have hc {j : ℕ} (hj : j ≤ N) := correction (L:=L) ht0 hj hn1 he hD hd
  constructor
  · have hu := (hc hmn).trans (exp_le_exp.mpr
      (by linarith only [hL,htn,ht,hm1,hnm] : 6*t*N-L/2 ≤ -7*(M:ℝ)))
    have hh : 3 < exp (6*(M:ℝ)) := by linarith [Real.add_one_le_exp (6*(M:ℝ))]
    have hh' := mul_lt_mul_of_pos_right hh (exp_pos (-7*(M:ℝ)))
    rw [← exp_add,show 6*(M:ℝ)+ -7*M= -(M:ℝ) by ring] at hh'
    linarith only [hu,hh']
  intro B hb hB
  have hh : 1+B ≤ exp (2*t) := le_trans (by linarith) he
  have hu := mul_le_mul (pow_le_pow_left₀ (by positivity) hh N) (hc (le_refl N))
    (by positivity) (by positivity)
  apply lt_of_le_of_lt hu
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_lt_exp]
  linarith only [hL,htn,ht,hn1]

def scalars (t m n : ℕ) (L : ℝ) (ht : 100 ≤ t) (hmn : m ≤ n) (hcop : m.Coprime n)
    (hr : 8*side t ≤ n) (hn : (n:ℝ) ≤ exp t)
    (hL : (2000+20*(t:ℝ))*(((8*side t)^2:ℕ):ℝ) ≤ L/10) : Layout := by
  let R := side t
  let T := 8*R
  let P := levels t
  let K := powers t
  let M := R^2
  let N := T^2
  let D := 2*(T:ℝ)*n
  let B := 100*(T:ℝ)*P
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have hr0 : 0 < R := by unfold R side;omega
  have hn0 : 0 < n := by unfold R at hr0;omega
  have hcnt : N=P*K := count_eq t
  have hnm : N=64*M := by unfold N T M;ring
  have hnm' : (N:ℝ)=64*M := by exact_mod_cast hnm
  have hm : 10^6*(t:ℝ) ≤ M := by
    unfold M R side
    push_cast
    nlinarith [sq_nonneg ((t:ℝ)-100)]
  have hm1 : (2:ℝ) ≤ M := by linarith only [hm,ht']
  have htK : (t:ℝ)*K=64*(M:ℝ)/10^6 := by
    unfold M K R side powers
    push_cast
    ring
  have hB : B=(M:ℝ)/12500 := by
    unfold B T M P R levels side
    push_cast
    ring
  have hN : 1+(N:ℝ) ≤ exp (2*(t:ℝ)) := card_upper ht
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by unfold T;omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hd : 1 ≤ D := by unfold D;nlinarith
  have hD : D ≤ exp (2*(t:ℝ)) := width_upper ht hn
  have hsum : (P:ℝ)*K ≤ exp (2*(t:ℝ)) := by
    rw [← Nat.cast_mul,← hcnt];linarith
  have hbig : (2000+20*(t:ℝ))*(N:ℝ) ≤ L/10 := hL
  have hpair := two_errors ht' hm hnm hN (by linarith : 0 ≤ D) hD hbig
  have hL' : 2*(M:ℝ) ≤ L := by
    have hh : 0 ≤ (t:ℝ)*N := by positivity
    linarith only [hbig,hnm',hm1,hh]
  refine {
    R:=R,T:=T,P:=P,K:=K,H:=⌊exp ((M:ℝ)/1000)⌋₊,Z:=⌈exp ((M:ℝ)/700)⌉₊,
    m:=m,n:=n,L:=L,D:=D,B:=B,d:=exp (-1200),V:=exp ((M:ℝ)/700),
    E:=exp (-L/2),A:=exp (-(M:ℝ)),J:=exp (-7*(M:ℝ)),
    npos:=hn0,index:=hmn,coprime:=hcop,left:=(by unfold T;omega),
    right:=hr,count:=hcnt,Ddef:=rfl,Dmin:=hd,Bdef:=rfl,
    dpos:=(exp_pos _).le,dmax:=exp_le_one_iff.mpr (by norm_num),Epos:=(exp_pos _).le,
    Vmin:=one_le_exp (by positivity),Vmax:=Nat.le_ceil _,
    boxes:=count_box M (P*K) (side_large ht) (hcnt ▸ hnm),
    amplitudes:=amplitude_bound hm htK hB hsum hD (by linarith),accuracy:=?_,
    exactness:=exact_norm hm1 hL',threshold:=(exp_pos _).le,
    derivative:=derivative_budget ht' htK hB,decay:=?_,extend:=hpair.1,
    independent:=hpair.2 B (by rw [hB];positivity) (by linarith only [hB,hnm',hm1]) }
  · have hp : (P:ℝ) ≤ exp (2*(t:ℝ)) := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by unfold K powers;omega)
      exact (le_mul_of_one_le_right (by positivity) hk).trans hsum
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (exp_pos ((M:ℝ)/700)).le) (exp_pos (-L)).le
    exact hx.trans (by
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith only [hL',hm,ht'])
  rw [← exp_add,exp_le_exp]
  linarith only [hm1]

lemma exp_three : (10:ℝ) ≤ exp 3 := by
  have ht : (5:ℝ)/2 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) ht 3
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma log_large {L : ℝ} (hl : 10^44 ≤ L) : 80 ≤ log L := by
  have h := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 80
  rw [← exp_nat_mul] at h
  norm_num at h
  apply (Real.le_log_iff_exp_le (by linarith : 0 < L)).mpr
  linarith only [h,hl]

lemma threshold {L : ℝ} (hl : 10^44 ≤ L) :
    ∃ t : ℕ, 100 ≤ t ∧ 10^31*L ≤ exp t ∧
      (2000+20*(t:ℝ))*(((8*side t)^2:ℕ):ℝ) ≤ L/10 := by
  let z := log L
  let t := 100 + ⌈z⌉₊
  have hz : 80 ≤ z := log_large hl
  have ht : 100 ≤ t := by unfold t;omega
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have hpos : 0 < L := by linarith
  have h₀ : exp z=L := Real.exp_log hpos
  have ht4 : (t:ℝ) ≤ 4*z := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
    unfold t
    push_cast
    linarith only [hh,hz]
  refine ⟨t,ht,?_,?_⟩
  · have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) exp_three 31
    rw [← exp_nat_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ hpos.le
    conv_rhs at h₂ => rw [← h₀,← exp_add]
    refine h₂.trans (exp_le_exp.mpr ?_)
    unfold t
    push_cast
    linarith [Nat.le_ceil z]
  let x := exp (z/8)
  have hx : 0 < x := exp_pos _
  have hx8 : x^8=L := by
    unfold x
    rw [← exp_nat_mul,show ((8:ℕ):ℝ)*(z/8)=z by push_cast;ring,h₀]
  have hx0 : 200000 ≤ x := by
    by_contra! h
    have h' := pow_le_pow_left₀ hx.le h.le 8
    linarith only [h',hx8,hl]
  have hx7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 200000) hx0 7
  have hzx : z^3 ≤ 3072*x := by
    have hh := Real.pow_div_factorial_le_exp (x:=z/8) (by linarith) 3
    norm_num [Nat.factorial] at hh
    unfold x
    linarith only [hh]
  have ht3 : (t:ℝ)^3 ≤ 64*3072*x := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t) ht4 3
    linarith only [hh,hzx]
  have hcard : (((8*side t)^2:ℕ):ℝ) = 64*10^26*(t:ℝ)^2 := by
    unfold side
    push_cast
    ring
  rw [hcard]
  have hxL := mul_le_mul_of_nonneg_right hx7 hx.le
  have h2 := mul_le_mul_of_nonneg_right ht' (sq_nonneg (t:ℝ))
  linarith only [hxL,hx8,hx,ht3,h2]


section UnitBound
variable {I : Type} [Fintype I] {S : Subring (I → ℝ)}

/-- The distinguished coordinate accounts for one of the degree slots. -/
lemma lower_coordinate (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a : I → ℝ} (ha : a ∈ S) (z : I) (hn : a z ≠ 0) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, |a i| ≤ exp B) : 1 ≤ |a z| * exp (23*B) := by
  classical
  have h₁ := hs a ha (by intro hh;apply hn;rw [hh];rfl)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine le_trans (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => h i)) ?_
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ,← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show Fintype.card I-1 ≤ 23 by omega)) hb)

lemma unit_gap (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a : I → ℝ} (ha : a ∈ S) (z : I) (h : ∀ i, |a i| ≤ exp 50)
    {α : ℝ} (hα : 0 < α) (he : a z=exp α) : exp (-1200) ≤ α := by
  by_contra! hsmall
  have h1 : α ≤ 1 := hsmall.le.trans (exp_le_one_iff.mpr (by norm_num))
  have hne : (a-1) z≠0 := by
    change a z - 1 ≠ 0
    rw [he]
    exact sub_ne_zero.mpr (one_lt_exp_iff.mpr hα).ne'
  have hb (i : I) : |(a-1) i| ≤ exp 51 := by
    change |a i-1| ≤ exp 51
    have hh := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos 50).le
    rw [← exp_add,show (50:ℝ)+1=51 by norm_num] at hh
    linarith only [hh,abs_sub (a i) 1,h i,(show |(1:ℝ)|=1 from abs_one),one_le_exp (by norm_num : (0:ℝ) ≤ 50)]
  have hnorm := lower_coordinate hs deg (S.sub_mem ha S.one_mem) z hne (by norm_num) hb
  change 1 ≤ |a z-1| * exp (23*51) at hnorm
  have hd := exp_distance h1 (by norm_num : (0:ℝ) ≤ 1)
  rw [exp_zero,sub_zero,abs_of_pos hα] at hd
  rw [he] at hnorm
  have ht := hnorm.trans (mul_le_mul_of_nonneg_right
    (hd.trans (mul_le_mul_of_nonneg_left hsmall.le (exp_pos _).le)) (exp_pos _).le)
  rw [← exp_add,← exp_add,one_le_exp_iff] at ht
  norm_num at ht


lemma tiny_index (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) {α β : ℝ} (hea : a z=exp α) (heb : b z=exp β)
    (hα : α ≤ 50) (hβ : β ≤ 50) {m n : ℕ} (hm : m ≤ n)
    {L : ℝ} (hl : 2000*((n:ℝ)+1) ≤ L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  have ht : (m:ℝ) ≤ n := by exact_mod_cast hm
  have h (i : I) : |(a^m-b^n) i| ≤ exp ((n:ℝ)*50+1) := by
    simp only [Pi.sub_apply,Pi.pow_apply]
    have h₁ := (geometric_bound (hua i) m).trans
      (exp_le_exp.mpr (by linarith only [ht] : (m:ℝ)*50 ≤ n*50))
    have h₂ := geometric_bound (hub i) n
    rw [exp_add]
    apply (abs_sub _ _).trans
    have hh := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos ((n:ℝ)*50)).le
    linarith only [hh,h₁,h₂]
  have he : (a^m-b^n) z=exp ((m:ℝ)*α)-exp ((n:ℝ)*β) := by
    rw [Pi.sub_apply,Pi.pow_apply,Pi.pow_apply,hea,heb,exp_nat_mul,exp_nat_mul]
  have hne' : (a^m-b^n) z ≠ 0 := by
    rw [he,ne_eq,sub_eq_zero,exp_eq_exp]
    exact sub_ne_zero.mp hne
  have hnorm := lower_coordinate hs deg (S.sub_mem (S.pow_mem ha m) (S.pow_mem hb n))
    z hne' (by positivity) h
  have hx : (m:ℝ)*α ≤ n*50 :=
    (mul_le_mul_of_nonneg_left hα (by positivity)).trans (by linarith)
  have hy : (n:ℝ)*β ≤ n*50 := mul_le_mul_of_nonneg_left hβ (by positivity)
  rw [he] at hnorm
  by_contra! hδ
  have hh := hnorm.trans (mul_le_mul_of_nonneg_right
    ((exp_distance hx hy).trans (mul_le_mul_of_nonneg_left hδ (exp_pos _).le))
    (exp_pos _).le)
  rw [← exp_add,← exp_add,one_le_exp_iff] at hh
  linarith only [hl,hh,(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem primitive (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {a b : I → ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hua : ∀ i, |a i| ≤ exp 50) (hub : ∀ i, |b i| ≤ exp 50)
    (z : I) {α β : ℝ} (hea : a z=exp α) (heb : b z=exp β)
    (hα : 0 < α) (hα' : α ≤ 50) (hβ : β ≤ 50)
    {m n : ℕ} (hm : m ≤ n) (hc : m.Coprime n)
    {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  obtain ⟨t,ht,hN,hbig⟩ := threshold hl
  by_cases hr : 8*side t ≤ n
  · let p := scalars t m n L ht hm hc hr (hn.trans hN) hbig
    exact p.lower S hs deg a b ha hb hua hub z α β hea heb
      (unit_gap hs deg ha z hua hα hea) hα' hβ
  have hsn : (n:ℝ)+1 ≤ ((8*side t:ℕ):ℝ) := by exact_mod_cast (show n+1 ≤ 8*side t by omega)
  have hsq : (n:ℝ)+1 ≤ (((8*side t)^2:ℕ):ℝ) := by
    push_cast at hsn ⊢
    nlinarith only [hsn,sq_nonneg ((n:ℝ)+1),sq_nonneg ((8:ℝ)*side t-1),
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hs' := mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)
    (Nat.cast_nonneg ((8*side t)^2) : (0:ℝ) ≤ ((8*side t)^2:ℕ))
  exact tiny_index hs deg ha hb hua hub z hea heb hα' hβ hm
    (by linarith only [hs',hbig,hsq,hl]) hne

end UnitBound


/-! ## Removing coprimality, order and sign restrictions -/

section Coefficients

variable {I : Type} {S : Subring (I → ℝ)} {z : I}

/-- Realize both signs of the logarithm by integral elements whose
conjugates satisfy the uniform size bound. -/
def Admissible (S : Subring (I → ℝ)) (z : I) (α : ℝ) : Prop :=
  ∀ γ : ℝ, γ=α ∨ γ= -α → ∃ a ∈ S, (∀ i, |a i| ≤ exp 50) ∧ a z=exp γ

lemma Admissible.neg {α : ℝ} (h : Admissible S z α) : Admissible S z (-α) := by
  intro γ hγ
  rw [neg_neg] at hγ
  exact h γ hγ.symm

lemma Admissible.upper {α : ℝ} (h : Admissible S z α) : α ≤ 50 := by
  obtain ⟨a,_,ha,he⟩ := h α (.inl rfl)
  exact exp_le_exp.mp (he ▸ ((le_abs_self _).trans (ha z)))

variable [Fintype I]

lemma Admissible.gap {α : ℝ} (h : Admissible S z α)
    (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24) (hne : α ≠ 0) :
    exp (-1200) ≤ |α| := by
  obtain ⟨a,ha,hu,he⟩ := h |α| (abs_choice α)
  exact unit_gap hs deg ha z hu (abs_pos.mpr hne) he

lemma ordered_positive (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    (hpos : 0 < α) {m n : ℕ} (hm : m ≤ n)
    {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  have hn0 : 0 < n := by
    by_contra! ht
    have hm0 : m=0 := by omega
    simp [hm0,show n=0 by omega] at hne
  let g := m.gcd n
  let i := m/g
  let j := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn0
  have h₁ : g*i=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g*j=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hij : i ≤ j := Nat.div_le_div_right hm
  have hc : i.Coprime j := Nat.coprime_div_gcd_div_gcd hg
  have ht : (m:ℝ)*α-n*β=(g:ℝ)*((i:ℝ)*α-j*β) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,h₁,h₂]
  rw [ht] at hne ⊢
  obtain ⟨a,ha',hu,he⟩ := ha _ (.inl rfl)
  obtain ⟨b,hb',hv,hf⟩ := hb _ (.inl rfl)
  have hsmall : (j:ℝ) ≤ 10^31*L := le_trans
    (by exact_mod_cast (show j ≤ n from Nat.div_le_self n g)) hn
  have hlb := primitive hs deg ha' hb' hu hv z he hf hpos ha.upper hb.upper
    hij hc hl hsmall (right_ne_zero_of_mul hne)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg g : (0:ℝ) ≤ g)]
  exact hlb.trans_le (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hg))

lemma ordered (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    {m n : ℕ} (hm : m ≤ n) {L : ℝ} (hl : 10^44 ≤ L) (hn : (n:ℝ) ≤ 10^31*L)
    (hne : (m:ℝ)*α - n*β ≠ 0) : exp (-L) < |m*α-n*β| := by
  rcases lt_trichotomy 0 α with h|h|h
  · exact ordered_positive hs deg ha hb h hm hl hn hne
  · subst α
    rw [mul_zero,zero_sub] at hne ⊢
    have hn0 : (n:ℝ) ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hne)
    have hβ : β ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hne)
    rw [abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hh : 1 ≤ (n:ℝ) := by
      have : n ≠ 0 := by exact_mod_cast hn0
      exact_mod_cast (show 1 ≤ n by omega)
    exact (exp_lt_exp.mpr (by linarith : -L < -1200)).trans_le
      ((hb.gap hs deg hβ).trans (le_mul_of_one_le_left (abs_nonneg _) hh))
  · have ht := ordered_positive hs deg ha.neg hb.neg (neg_pos.mpr h) hm hl hn
      (by rw [show (m:ℝ)*(-α)-n*(-β)= -(m*α-n*β) by ring];exact neg_ne_zero.mpr hne)
    rwa [show (m:ℝ)*(-α)-n*(-β)= -(m*α-n*β) by ring,abs_neg] at ht

omit [Fintype I] in
lemma sign_change {α : ℝ} (ha : Admissible S z α) (m : ℤ) :
    ∃ a : ℝ, Admissible S z a ∧ (m:ℝ)*α=(m.natAbs:ℝ)*a := by
  by_cases h : 0 ≤ m
  · exact ⟨α,ha,by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ m)]⟩
  exact ⟨-α,ha.neg,by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast not_le.mp h : (m:ℝ) < 0)];ring⟩

theorem two_logs (hs : DiscreteNorm S) (deg : Fintype.card I ≤ 24)
    {α β : ℝ} (ha : Admissible S z α) (hb : Admissible S z β)
    {L : ℝ} (hl : 10^44 ≤ L) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^31*L) (hn : |(n:ℝ)| ≤ 10^31*L)
    (hne : (m:ℝ)*α+n*β ≠ 0) : exp (-L) < |m*α+n*β| := by
  obtain ⟨a,h₁,he⟩ := sign_change ha m
  obtain ⟨b,h₂,hf⟩ := sign_change hb n
  rw [he,hf,← sub_neg_eq_add,← mul_neg] at hne ⊢
  rcases le_total m.natAbs n.natAbs with h|h
  · exact ordered hs deg h₁ h₂.neg h hl (by simpa using hn) hne
  rw [abs_sub_comm]
  exact ordered hs deg h₂.neg h₁ h hl (by simpa using hm)
    (sub_ne_zero.mpr (sub_ne_zero.mp hne).symm)

end Coefficients


/-! ## Specialization to algebraic integers

Only elements all of whose images are real are needed. The norm
argument itself is in the full complex embedding set.
-/
section NumberFields

variable (K : Type) [Field K] [CharZero K]

abbrev Emb (K : Type) [Field K] [CharZero K] := K →ₐ[ℚ] ℂ

def images : Subring (Emb K → ℝ) where
  carrier := {v | ∃ x : K, IsIntegral ℤ x ∧ ∀ σ : Emb K, σ x=(v σ:ℂ)}
  zero_mem' := ⟨0,isIntegral_zero,by simp⟩
  one_mem' := ⟨1,isIntegral_one,by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun σ => by simp [he,hf]⟩
  mul_mem' := by
    rintro a b ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x*y,hx.mul hy,fun σ => by simp [he,hf]⟩
  neg_mem' := by
    rintro a ⟨x,hx,he⟩
    exact ⟨-x,hx.neg,fun σ => by simp [he]⟩

variable [FiniteDimensional ℚ K]
open scoped Classical

lemma images_discrete : DiscreteNorm (images K) := by
  rintro a ⟨x,hx,he⟩ ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply ha
    ext σ
    simpa using (he σ).symm
  have hint : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact Algebra.norm_ne_zero_iff.mpr hx0 hz.symm
  have hprod : (z:ℂ) = ∏ σ : Emb K, (a σ:ℂ) := by
    have hh := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [← hz,← IsScalarTower.algebraMap_apply] at hh
    simpa [he] using hh
  have hn := congrArg (fun u : ℂ => ‖u‖) hprod
  simp only [Complex.norm_intCast,norm_prod,Complex.norm_real,Real.norm_eq_abs] at hn
  have h : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hz0;omega
  rw [← hn]
  exact_mod_cast h

omit [FiniteDimensional ℚ K] in
lemma image_ratio (x y : K) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, |A σ| ≤ exp 25) (hB : ∀ σ, exp (-25) ≤ |B σ|)
    (s : Emb K) (ha0 : A s ≠ 0) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 50) ∧
      a s=exp (log |A s|-log |B s|) := by
  let v := fun i => A i/B i
  have hv : v ∈ images K := by
    refine ⟨x*y⁻¹,hx.mul hy,fun i => ?_⟩
    simp [ha,hb,v,div_eq_mul_inv]
  have hu (i : Emb K) : |v i| ≤ exp 50 := by
    rw [show v i=A i/B i from rfl,abs_div]
    have hp := (exp_pos _).trans_le (hB i)
    rw [div_le_iff₀ hp]
    exact (hA i).trans (le_trans
      (show exp 25 ≤ exp 50*exp (-25) by rw [← exp_add];norm_num)
      (mul_le_mul_of_nonneg_left (hB i) (exp_pos _).le))
  have he : exp (log |A s|-log |B s|)=|v s| := by
    rw [exp_sub,exp_log (abs_pos.mpr ha0),exp_log ((exp_pos _).trans_le (hB s))]
    exact (abs_div _ _).symm
  rcases abs_choice (v s) with hl|hl
  · exact ⟨v,hv,hu,(he.trans hl).symm⟩
  refine ⟨-v,(images K).neg_mem hv,?_,(he.trans hl).symm⟩
  intro i
  simpa using hu i

omit [FiniteDimensional ℚ K] in
lemma ratios (x y : K)
    (hx : IsIntegral ℤ x) (hx' : IsIntegral ℤ x⁻¹)
    (hy : IsIntegral ℤ y) (hy' : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, exp (-25) ≤ |A σ| ∧ |A σ| ≤ exp 25)
    (hB : ∀ σ, exp (-25) ≤ |B σ| ∧ |B σ| ≤ exp 25) (s : Emb K) :
    Admissible (images K) s (log |A s|-log |B s|) := by
  rintro γ (rfl|rfl)
  · exact image_ratio K x y hx hy' A B ha hb (fun i => (hA i).2) (fun i => (hB i).1) s
      (abs_pos.mp ((exp_pos _).trans_le (hA s).1))
  rw [neg_sub]
  exact image_ratio K y x hy hx' B A hb ha (fun i => (hB i).2) (fun i => (hA i).1) s
    (abs_pos.mp ((exp_pos _).trans_le (hB s).1))

end NumberFields


section Statement
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

lemma real_member (u : K) (hu : IsIntegral ℤ u) :
    (fun σ : Emb K => (σ u).re) ∈ images K := by
  refine ⟨u,hu,?_⟩
  intro σ
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
  exact (h.coe_embedding_apply u).symm

lemma norm_real (σ : Emb K) (u : K) : ‖σ u‖ = |(σ u).re| := by
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
  have he : σ u=(((σ u).re:ℝ):ℂ) := (h.coe_embedding_apply u).symm
  conv_lhs => rw [he]
  exact Complex.norm_real _

lemma signed_image (σ : Emb K) (u : K) (hu : IsIntegral ℤ u)
    (hs : ∀ τ : Emb K, ‖τ u‖ ≤ exp 50) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 50) ∧ a σ=‖σ u‖ := by
  let a := fun τ : Emb K => (τ u).re
  have hh (τ : Emb K) : |a τ| ≤ exp 50 := (norm_real τ u).symm.le.trans (hs τ)
  have ha : a ∈ images K := real_member u hu
  rw [norm_real]
  rcases abs_choice (a σ) with h|h
  · exact ⟨a,ha,hh,h.symm⟩
  exact ⟨-a,(images K).neg_mem ha,fun i => by simpa using hh i,h.symm⟩

lemma unit_admissible (σ : Emb K) (u : K) (hu : IsIntegral ℤ u) (hui : IsIntegral ℤ u⁻¹)
    (hs : ∀ τ : Emb K, exp (-50) ≤ ‖τ u‖ ∧ ‖τ u‖ ≤ exp 50) :
    Admissible (images K) σ (log ‖σ u‖) := by
  have hp : 0 < ‖σ u‖ := (exp_pos _).trans_le (hs σ).1
  rintro γ (rfl|rfl)
  · rw [exp_log hp]
    exact signed_image σ u hu (fun τ => (hs τ).2)
  rw [exp_neg,exp_log hp,← norm_inv,← map_inv₀]
  apply signed_image σ u⁻¹ hui
  intro τ
  rw [map_inv₀,norm_inv]
  have ht := (hs τ).1
  rw [exp_neg] at ht
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) ht

/-- A fully explicit bound for a nonzero linear form in two logarithms.
The hypotheses on u and v say they are algebraic integer units whose
conjugates and inverses have absolute value at most exp(50). -/
theorem unit_log_bound (hK : Module.finrank ℚ K ≤ 24)
    (σ : K →ₐ[ℚ] ℂ) (u v : K)
    (hu : IsIntegral ℤ u) (hui : IsIntegral ℤ u⁻¹)
    (hv : IsIntegral ℤ v) (hvi : IsIntegral ℤ v⁻¹)
    (hs : ∀ τ : K →ₐ[ℚ] ℂ, exp (-50) ≤ ‖τ u‖ ∧ ‖τ u‖ ≤ exp 50)
    (ht : ∀ τ : K →ₐ[ℚ] ℂ, exp (-50) ≤ ‖τ v‖ ∧ ‖τ v‖ ≤ exp 50)
    (L : ℝ) (hL : 10^44 ≤ L) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^31*L) (hn : |(n:ℝ)| ≤ 10^31*L)
    (hne : (m:ℝ)*log ‖σ u‖+(n:ℝ)*log ‖σ v‖ ≠ 0) :
    exp (-L) < |(m:ℝ)*log ‖σ u‖+(n:ℝ)*log ‖σ v‖| := by
  have hcard : Fintype.card (Emb K) ≤ 24 := by
    rw [← Nat.card_eq_fintype_card]
    exact (card_algHom_le_finrank ℚ K ℂ).trans hK
  exact two_logs (images_discrete K) hcard (unit_admissible σ u hu hui hs)
    (unit_admissible σ v hv hvi ht) hL m n hm hn hne

end Statement


/-! ## Working in the field generated by two real roots -/

section Pair
open IntermediateField
open scoped Classical

abbrev PairField (x y : ℝ) := IntermediateField.adjoin ℚ ({x,y} : Set ℝ)

def chosen (x y : ℝ) : Emb (PairField x y) :=
  Complex.ofRealHom.toRatAlgHom.comp (PairField x y).val

lemma chosen_val (x y : ℝ) (z : PairField x y) : chosen x y z = ((z:ℝ):ℂ) := rfl

lemma pair_card (x y : ℝ) [FiniteDimensional ℚ (PairField x y)]
    (s : Finset ℂ) (hs : s.card ≤ 4)
    (h₁ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₁ ℚ x y) ∈ s)
    (h₂ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₂ ℚ x y) ∈ s) :
    Fintype.card (Emb (PairField x y)) ≤ 24 := by
  let f : Emb (PairField x y) → s × s := fun τ =>
    (⟨_,h₁ τ⟩,⟨_,h₂ τ⟩)
  have hf : Function.Injective f := by
    intro σ τ he
    have ha : σ (AdjoinPair.gen₁ ℚ x y)=τ (AdjoinPair.gen₁ ℚ x y) :=
      congrArg (fun t : s × s => t.1.val) he
    have hb : σ (AdjoinPair.gen₂ ℚ x y)=τ (AdjoinPair.gen₂ ℚ x y) :=
      congrArg (fun t : s × s => t.2.val) he
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h|h
    · subst z
      exact ha
    have h' := Set.mem_singleton_iff.mp h
    subst z
    exact hb
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod,Fintype.card_coe]
  nlinarith

open Polynomial

lemma cubic_integer {R : Type} [CommRing R] [Algebra ℤ R] (x : R)
    (a b c : ℤ) (h : x^3+a*x^2+b*x+c=0) : IsIntegral ℤ x := by
  refine ⟨X^3+C a*X^2+C b*X+C c,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

lemma quartic_integer {R : Type} [CommRing R] [Algebra ℤ R] (x : R)
    (a b c d : ℤ) (h : x^4+a*x^3+b*x^2+c*x+d=0) : IsIntegral ℤ x := by
  refine ⟨X^4+C a*X^3+C b*X^2+C c*X+C d,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

end Pair


/-! ## Certified fixed-point intervals with integer endpoints -/
namespace Boxes

def scale : ℤ := 10^240

lemma scale_pos : 0 < (scale:ℝ) := by
  have h : 0 < scale := by unfold scale;positivity
  exact_mod_cast h

structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Holds (p : Box) (x : ℝ) : Prop :=
  (p.lo:ℝ) ≤ scale*x ∧ (scale:ℝ)*x ≤ p.hi

def cint (a : ℤ) : Box := ⟨a*scale,a*scale⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def opp (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def quot (a : Box) (n : ℤ) : Box := ⟨a.lo/n,-((-a.hi)/n)⟩
def magnitude (a : Box) : Box := if 0 ≤ a.lo then a else opp a

def bounds (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def times (a b : Box) := quot (bounds a b) scale

lemma rounded (a b : ℤ) (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < ((a/b:ℤ):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  apply (div_lt_iff₀ hp).mpr
  have h : a < (a/b+1)*b := by
    rw [add_mul,one_mul]
    have he := Int.emod_add_ediv_mul a b
    have hm := Int.emod_lt_of_pos a hb
    omega
  exact_mod_cast h

lemma divide_box {a : Box} {x : ℝ} (h : (a.lo:ℝ) ≤ x ∧ x ≤ a.hi) {b : ℤ} (hb : 0 < b) :
    ((quot a b).lo:ℝ) ≤ x/b ∧ x/b ≤ (quot a b).hi := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨(rounded a.lo b hb).1.trans (div_le_div_of_nonneg_right h.1 hb'.le),?_⟩
  apply (div_le_div_of_nonneg_right h.2 hb'.le).trans
  have hh := (rounded (-a.hi) b hb).1
  rw [Int.cast_neg,neg_div] at hh
  exact (le_neg.mpr hh : (a.hi:ℝ)/b ≤ -(((-a.hi/b:ℤ)):ℝ)).trans_eq (by simp [quot])

lemma const_ok (n : ℤ) : Holds (cint n) (n:ℝ) := by
  simp [Holds,cint,mul_comm]

lemma add {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (plus a b) (x+y) := by
  unfold Holds plus
  simp only [Int.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma sub {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (minus a b) (x-y) := by
  unfold Holds minus
  simp only [Int.cast_sub,mul_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

lemma neg {a : Box} {x : ℝ} (ha : Holds a x) : Holds (opp a) (-x) := by
  simp only [Holds,opp,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma abs_box {a : Box} {x : ℝ} (ha : Holds a x) (hs : 0 ≤ a.lo ∨ a.hi ≤ 0) :
    Holds (magnitude a) |x| := by
  unfold magnitude
  split_ifs with h
  · have hp := (by exact_mod_cast h : (0:ℝ) ≤ a.lo).trans ha.1
    rwa [abs_of_nonneg (nonneg_of_mul_nonneg_right hp scale_pos)]
  have h' : a.hi ≤ 0 := hs.resolve_left h
  have hp := ha.2.trans (by exact_mod_cast h' : (a.hi:ℝ) ≤ 0)
  rw [abs_of_nonpos (nonpos_of_mul_nonpos_right hp scale_pos)]
  exact neg ha

lemma div {a : Box} {x : ℝ} (ha : Holds a x) {n : ℤ} (hn : 0 < n) :
    Holds (quot a n) (x/n) := by
  unfold Holds
  rw [← mul_div_assoc]
  exact divide_box ha hn

lemma corners {l u a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d)
    (hl : l ≤ a*c ∧ l ≤ a*d ∧ l ≤ b*c ∧ l ≤ b*d)
    (hu : a*c ≤ u ∧ a*d ≤ u ∧ b*c ≤ u ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have line (v : ℝ) (h₁ : l ≤ v*c) (h₂ : l ≤ v*d) (h₃ : v*c ≤ u) (h₄ : v*d ≤ u) :
      l ≤ v*y ∧ v*y ≤ u := by
    rcases le_total 0 v with h|h
    · exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hc h),(mul_le_mul_of_nonneg_left hd h).trans h₄⟩
    exact ⟨h₂.trans (mul_le_mul_of_nonpos_left hd h),(mul_le_mul_of_nonpos_left hc h).trans h₃⟩
  have h₁ := line a hl.1 hl.2.1 hu.1 hu.2.1
  have h₂ := line b hl.2.2.1 hl.2.2.2 hu.2.2.1 hu.2.2.2
  rcases le_total 0 y with h|h
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans h₂.2⟩
  exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hb h),
    (mul_le_mul_of_nonpos_right ha h).trans h₁.2⟩

lemma mul {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (times a b) (x*y) := by
  have h : ((bounds a b).lo:ℝ) ≤ scale*x*(scale*y) ∧
      (scale:ℝ)*x*(scale*y) ≤ (bounds a b).hi := by
    apply corners ha.1 ha.2 hb.1 hb.2
    · norm_cast
      simp [bounds]
    norm_cast
    simp [bounds]
  have hd := divide_box h (by exact_mod_cast scale_pos : 0 < scale)
  rw [show (scale:ℝ)*x*(scale*y)/scale = scale*(x*y) by
    have := scale_pos
    field_simp] at hd
  exact hd


/-! ## The odd logarithm series with downward rounding -/

def series (A B : ℤ) : ℕ → ℤ × ℤ
  | 0 => (scale*A/B,0)
  | k+1 => let x := series A B k
           (x.1*A^2/B^2,x.2+x.1/(2*(k:ℤ)+1))

def partialSum (x : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, x^(2*i+1)/(2*(i:ℝ)+1)

lemma series_ok {A B : ℤ} (hb : 0 < B) (x : ℝ) (he : x=(A:ℝ)/B)
    (hx : 0 ≤ x) (hx' : x ≤ 1/3) (n : ℕ) :
    let p := series A B n
    (p.1:ℝ) ≤ scale*x^(2*n+1) ∧ scale*x^(2*n+1) ≤ (p.1:ℝ)+2 ∧
    (p.2:ℝ) ≤ scale*partialSum x n ∧ scale*partialSum x n ≤ (p.2:ℝ)+3*n := by
  have hx2 : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  induction n with
  | zero =>
    have h := rounded (scale*A) B hb
    rw [Int.cast_mul,mul_div_assoc,← he] at h
    simp only [series,partialSum,Finset.range_zero,Finset.sum_empty,Int.cast_zero,
      Nat.cast_zero,mul_zero,zero_add,pow_one,le_refl,and_true]
    exact ⟨h.1,by linarith only [h.2]⟩
  | succ n ih =>
    let a := (series A B n).1
    let b := (series A B n).2
    have h₁ := rounded (a*A^2) (B^2) (by positivity)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_pow,mul_div_assoc,← div_pow,← he] at h₁
    have h₂ := rounded a (2*(n:ℤ)+1) (by omega)
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at h₂
    have h₃ : (a:ℝ)*x^2 ≤ scale*x^(2*n+1)*x^2 :=
      mul_le_mul_of_nonneg_right ih.1 (sq_nonneg x)
    have h₄ : (scale:ℝ)*x^(2*n+1)*x^2 ≤ ((a:ℝ)+2)*x^2 :=
      mul_le_mul_of_nonneg_right ih.2.1 (sq_nonneg x)
    have hd : 0 < 2*(n:ℝ)+1 := by positivity
    have h₅ := div_le_div_of_nonneg_right ih.1 hd.le
    have h₆ := div_le_div_of_nonneg_right ih.2.1 hd.le
    rw [add_div] at h₆
    have h₇ : (2:ℝ)/(2*n+1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hs : partialSum x (n+1) = partialSum x n + x^(2*n+1)/(2*(n:ℝ)+1) :=
      Finset.sum_range_succ _ _
    have hh : series A B (n+1)=(a*A^2/B^2,b+a/(2*(n:ℤ)+1)) := by rw [series]
    dsimp only
    rw [hh,show 2*(n+1)+1=2*n+1+2 by omega,pow_add,← mul_assoc,hs,mul_add,← mul_div_assoc,
      Nat.cast_succ]
    simp only [Int.cast_add]
    refine ⟨h₁.1.trans h₃,?_,?_,?_⟩
    · linarith only [h₁.2,h₄,hx2]
    · exact add_le_add ih.2.2.1 (h₂.1.trans h₅)
    · have hh' : (scale:ℝ)*partialSum x n ≤ (b:ℝ)+3*n := ih.2.2.2
      linarith only [hh',h₂.2,h₆,h₇]

def nearLog (a b : ℤ) : Box :=
  let z := 2*(series (a-b) (a+b) 270).2
  ⟨z,z+1622⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma tail {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/3) :
    (scale:ℝ)*(x^541/(1-x^2)) ≤ 1 := by
  have h₂ : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  have h₃ : (2:ℝ)*scale ≤ 3^541 := by
    rw [show (541:ℕ)=200+200+141 by decide,pow_add,pow_add]
    norm_num [scale]
  have h₄ := pow_le_pow_left₀ hx ht 541
  rw [div_pow,one_pow] at h₄
  have hh : 2*(scale:ℝ)*x^541 ≤ 1 := by
    apply le_trans (mul_le_mul h₃ h₄ (pow_nonneg hx _) (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _))
    rw [mul_one_div,div_self (pow_ne_zero 541 (by norm_num : (3:ℝ) ≠ 0))]
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-x^2)]
  linarith only [hh,h₂]

set_option maxHeartbeats 1000000 in
lemma near_ok (a b : ℤ) (hb : 0 < b) (ha : b ≤ a) (hu : a ≤ 2*b) :
    Holds (nearLog a b) (log ((a:ℝ)/b)) := by
  let x := ((a-b:ℤ):ℝ)/((a+b:ℤ):ℝ)
  have ha' : (b:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hu' : (a:ℝ) ≤ 2*b := by exact_mod_cast hu
  have hpos : 0 < (a:ℝ)+b := by linarith
  have he : x=((a:ℝ)-b)/(a+b) := by simp [x]
  have hx : 0 ≤ x := by rw [he];exact div_nonneg (sub_nonneg.mpr ha') hpos.le
  have ht : x ≤ 1/3 := by rw [he,div_le_iff₀ hpos];linarith
  have ratio : (1+x)/(1-x)=(a:ℝ)/b := by
    rw [he]
    have hne : 1-((a:ℝ)-b)/(a+b) ≠ 0 := by rw [← he];linarith
    apply (div_eq_div_iff hne hb'.ne').mpr
    field_simp
    ring
  have h := series_ok (A:=a-b) (B:=a+b) (by omega) x rfl hx ht 270
  have h₁ := Real.sum_range_le_log_div hx (show x<1 by linarith) 270
  have h₂ := Real.log_div_le_sum_range_add hx (show x<1 by linarith) 270
  rw [ratio] at h₁ h₂
  change partialSum x 270 ≤ _ at h₁
  change _ ≤ partialSum x 270 + x^541/(1-x^2) at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ scale_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ scale_pos.le
  simp only [nearLog,Holds,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have hs := h.2.2.2
  norm_num only [Nat.cast_ofNat] at hs
  constructor
  · linarith only [h.2.2.1,h₃]
  · linarith only [hs,h₄,tail hx ht]


/-! ## Integer power-of-two range reduction -/

def ready (a : Box) (p q : ℕ) : Bool :=
  decide (0 < a.lo ∧ a.lo ≤ a.hi ∧
    scale*2^p ≤ a.lo*2^q ∧ a.hi*2^q ≤ 2*(scale*2^p))

def logBox (a : Box) (p q : ℕ) : Box :=
  let l := nearLog (a.lo*2^q) (scale*2^p)
  let u := nearLog (a.hi*2^q) (scale*2^p)
  plus ⟨l.lo,u.hi⟩ (times (cint ((p:ℤ)-q)) (nearLog 2 1))

lemma log_two : Holds (nearLog 2 1) (log 2) := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using near_ok 2 1 (by decide) (by decide) (by decide)

lemma log_ok {a : Box} {x : ℝ} {p q : ℕ} (h : Holds a x) (hc : ready a p q=true) :
    0 < x ∧ Holds (logBox a p q) (log x) := by
  simp only [ready,decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have hscale := scale_pos
  have hs : 0 < scale := by exact_mod_cast hscale
  have hx : 0 < x := pos_of_mul_pos_right
    ((by exact_mod_cast h₀ : (0:ℝ) < a.lo).trans_le h.1) hscale.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℤ) ≤ 2^q)
  have hp : 0 < scale*2^p := by positivity
  have hl := near_ok _ _ hp h₂ (h₄.trans h₃)
  have hu := near_ok _ _ hp (h₂.trans h₄) h₃
  let y := x*2^q/2^p
  have hlow : (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) ≤ y := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.1 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hhigh : y ≤ (((a.hi*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by
    unfold y
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_right h.2 (by positivity : (0:ℝ) ≤ 2^q*2^p) using 1 <;> ring
  have hp' : 0 < (((a.lo*2^q:ℤ):ℝ)/((scale*2^p:ℤ):ℝ)) := by positivity
  have hn : Holds ⟨(nearLog (a.lo*2^q) (scale*2^p)).lo,
      (nearLog (a.hi*2^q) (scale*2^p)).hi⟩ (log y) :=
    ⟨hl.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp' hlow) hscale.le),
     (mul_le_mul_of_nonneg_left (Real.log_le_log (hp'.trans_le hlow) hhigh) hscale.le).trans hu.2⟩
  have hs' : log x=log y+(((p:ℤ)-q:ℤ):ℝ)*log 2 := by
    unfold y
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    ring
  refine ⟨hx,?_⟩
  rw [hs']
  exact add hn (mul (const_ok _) log_two)

lemma interval {a : Box} {x : ℝ} {l u : ℤ} (h : Holds a x)
    (hl : l*scale ≤ a.lo) (hu : a.hi ≤ u*scale) : (l:ℝ) ≤ x ∧ x ≤ (u:ℝ) := by
  have ht : (l:ℝ)*scale ≤ a.lo := by exact_mod_cast hl
  have hb : (a.hi:ℝ) ≤ (u:ℝ)*scale := by exact_mod_cast hu
  constructor
  · apply le_of_mul_le_mul_left _ scale_pos
    rw [mul_comm _ (l:ℝ)]
    exact ht.trans h.1
  apply le_of_mul_le_mul_left _ scale_pos
  rw [mul_comm _ (u:ℝ)]
  exact h.2.trans hb


def small (a : Box) (w : ℤ) : Bool :=
  decide (-scale ≤ a.lo*w ∧ a.hi*w ≤ scale)

def away (a : Box) (w : ℤ) : Bool :=
  decide (scale ≤ a.lo*w ∨ a.hi*w ≤ -scale)

lemma small_ok {a : Box} {x : ℝ} (h : Holds a x) {w : ℤ} (hw : 0 < w)
    (hs : small a w=true) : |x| ≤ 1/(w:ℝ) := by
  simp only [small,decide_eq_true_eq] at hs
  have h₁ : -(scale:ℝ) ≤ (a.lo:ℝ)*w := by exact_mod_cast hs.1
  have h₂ : (a.hi:ℝ)*w ≤ scale := by exact_mod_cast hs.2
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  have ha := mul_le_mul_of_nonneg_right h.1 hp.le
  have hb := mul_le_mul_of_nonneg_right h.2 hp.le
  rw [abs_le,← neg_div]
  constructor
  · apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ scale_pos
    linarith only [h₁,ha]
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h₂,hb]

lemma away_ok {a : Box} {x : ℝ} (h : Holds a x) {w : ℤ} (hw : 0 < w)
    (hs : away a w=true) : 1/(w:ℝ) ≤ |x| := by
  simp only [away,decide_eq_true_eq] at hs
  have hp : (0:ℝ) < w := by exact_mod_cast hw
  rcases hs with hs|hs
  · have ht : (scale:ℝ) ≤ (a.lo:ℝ)*w := by exact_mod_cast hs
    apply le_trans _ (le_abs_self _)
    apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ scale_pos
    linarith only [ht,mul_le_mul_of_nonneg_right h.1 hp.le]
  have ht : (a.hi:ℝ)*w ≤ -(scale:ℝ) := by exact_mod_cast hs
  apply le_trans _ (neg_le_abs _)
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [ht,mul_le_mul_of_nonneg_right h.2 hp.le]

def logAbs (a : Box) (e : ℕ × ℕ) := logBox (magnitude a) e.1 e.2
def valid (a : Box) (e : ℕ × ℕ) : Bool :=
  decide (0 ≤ a.lo ∨ a.hi ≤ 0) && ready (magnitude a) e.1 e.2 &&
  decide (-25*scale ≤ (logAbs a e).lo ∧ (logAbs a e).hi ≤ 25*scale)

lemma valid_ok {a : Box} {x : ℝ} {e : ℕ × ℕ} (h : Holds a x) (hv : valid a e=true) :
    Holds (logAbs a e) (log |x|) ∧
    -25 ≤ log |x| ∧ log |x| ≤ 25 ∧ exp (-25) ≤ |x| ∧ |x| ≤ exp 25 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hv
  obtain ⟨ha,hb,hc,hd⟩ := hv
  obtain ⟨hp,ht⟩ := log_ok (abs_box h ha) hb
  have hl : (-25:ℝ) ≤ log |x| ∧ log |x| ≤ 25 := by
    simpa only [Int.cast_ofNat,Int.cast_neg] using interval ht hc hd
  exact ⟨ht,hl.1,hl.2,(le_log_iff_exp_le hp).mp hl.1,(log_le_iff_le_exp hp).mp hl.2⟩

def goodRow (a b : Box) (p q : ℤ) : Bool :=
  decide (|p| ≤ 10^140) && small (minus (times (cint p) b) (times (cint q) a)) (10^79)

def goodMatrix (a b : Box) (p q r s : ℤ) : Bool :=
  decide (p*s-r*q ≠ 0) && away a 1000 && goodRow a b p q && goodRow a b r s

lemma row_zero {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    {p q : ℤ} (hk : goodRow a b p q=true) (hx : 1/1000 ≤ |x|)
    (m n : ℤ) (hn : |(n:ℝ)| ≤ 10^75)
    (he : |(m:ℝ)*x+n*y| ≤ 1/10^200) : p*m+q*n=0 := by
  simp only [goodRow,Bool.and_eq_true,decide_eq_true_eq] at hk
  have hp : |(p:ℝ)| ≤ 10^140 := by exact_mod_cast hk.1
  have hd : |(p:ℝ)*y-q*x| ≤ 1/10^79 := by
    simpa only [Int.cast_pow,Int.cast_ofNat] using small_ok
      (sub (mul (const_ok p) hb) (mul (const_ok q) ha)) (by norm_num) hk.2
  by_contra h
  have hu : (1:ℤ) ≤ |p*m+q*n| := by have := abs_pos.mpr h;omega
  have ht : (1:ℝ) ≤ |(p:ℝ)*m+(q:ℝ)*n| := by exact_mod_cast hu
  have hlo := mul_le_mul ht hx (by norm_num) (abs_nonneg _)
  rw [← abs_mul,show ((p:ℝ)*m+(q:ℝ)*n)*x=p*((m:ℝ)*x+n*y)-n*((p:ℝ)*y-q*x) by ring] at hlo
  have hh := hlo.trans (abs_sub _ _)
  rw [abs_mul,abs_mul] at hh
  have h₁ := mul_le_mul hp he (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hn hd (abs_nonneg _) (by positivity)
  linarith only [hh,h₁,h₂]

lemma matrix_zero {a b : Box} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    {p q r s : ℤ} (hk : goodMatrix a b p q r s=true)
    (m n : ℤ) (hn : |(n:ℝ)| ≤ 10^75)
    (he : |(m:ℝ)*x+n*y| ≤ 1/10^200) : m=0 ∧ n=0 := by
  simp only [goodMatrix,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hk
  obtain ⟨hd,hx,h₁,h₂⟩ := hk
  have hx' : 1/1000 ≤ |x| := by simpa only [Int.cast_ofNat] using away_ok ha (by decide) hx
  have u := row_zero ha hb h₁ hx' m n hn he
  have v := row_zero ha hb h₂ hx' m n hn he
  constructor
  · apply (mul_eq_zero.mp (show (p*s-r*q)*m=0 by linear_combination s*u-q*v)).resolve_left hd
  exact (mul_eq_zero.mp (show (p*s-r*q)*n=0 by linear_combination p*v-r*u)).resolve_left hd


end Boxes

/-- Exactly the joint consequence used for an exceptional large
denominator. The certificate needs a bound on the second coefficient
only after the two-logarithm estimate. -/
def Separation (x y : ℝ) : Prop :=
  ∀ (Q : ℝ) (m n : ℤ), 10^500 < Q →
    |(m:ℝ)| ≤ 10^31*log Q → |(n:ℝ)| ≤ 10^31*log Q →
    |(m:ℝ)*x+n*y| * Q^3 ≤ 10^20 → (m:ℝ)*x+n*y=0

theorem finish {I : Type} [Fintype I] {S : Subring (I → ℝ)} {z : I}
    (hs : DiscreteNorm S) (hd : Fintype.card I ≤ 24)
    {x y : ℝ} (hx : Admissible S z x) (hy : Admissible S z y)
    {a b : Boxes.Box} (ha : Boxes.Holds a x) (hb : Boxes.Holds b y)
    {p q r s : ℤ} (hc : Boxes.goodMatrix a b p q r s=true) : Separation x y := by
  intro Q m n hQ hm hn hgap
  have hbig : (10:ℝ)^220 ≤ Q := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 220 ≤ 500)).trans hQ.le
  have hpos : 1 ≤ Q := by linarith only [hbig]
  have hq : 0 < Q := zero_lt_one.trans_le hpos
  have h2 : 10^20 < Q^2 := by nlinarith only [hbig,hpos,sq_nonneg (Q-1)]
  have hsmall : |(m:ℝ)*x+n*y| ≤ 1/10^200 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 10^200)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 10^20)
    have h₃ : 10^220 ≤ Q^3 := hbig.trans (by simpa using pow_le_pow_right₀ hpos (by decide : 1≤3))
    have ht := mul_le_mul_of_nonneg_left h₃ (abs_nonneg ((m:ℝ)*x+n*y))
    linarith only [ht,hgap]
  by_contra hne
  have hL : log Q < 10^44 := by
    by_contra! h
    have hh := two_logs hs hd hx hy h m n hm hn hne
    rw [exp_neg,exp_log hq] at hh
    have hu := mul_lt_mul_of_pos_right hh (by positivity : 0 < Q^3)
    rw [show Q⁻¹*Q^3=Q^2 by field_simp] at hu
    exact h2.not_ge (hu.le.trans hgap)
  have hcoeff : |(n:ℝ)| ≤ 10^75 := by
    linarith only [hn,mul_le_mul_of_nonneg_left hL.le (by positivity : (0:ℝ) ≤ 10^31)]
  obtain ⟨rfl,rfl⟩ := Boxes.matrix_zero ha hb hc m n hcoeff hsmall
  simp at hne

/-! ## Simultaneous approximation in at most three coordinates -/

section Approximation
variable {ι : Type} [Fintype ι]

lemma simultaneous (d : Fintype.card ι ≤ 3) (t : ι → ℝ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ c : ι → ℤ,
      ∀ i, |(h:ℝ)*t i-c i| ≤ 1/10000 := by
  classical
  let X := fun (a : Fin (10^12+1)) i => (a.val:ℝ)*t i
  let Y := fun a i => 10000*Int.fract (X a i)
  have ht (a i) : 0 ≤ Y a i ∧ Y a i < 10000 :=
    ⟨mul_nonneg (by norm_num) (Int.fract_nonneg _),by
      unfold Y
      linarith only [Int.fract_lt_one (X a i)]⟩
  let box := fun a i => (⟨⌊Y a i⌋₊,by
    apply (Nat.floor_lt (ht a i).1).mpr
    simpa using (ht a i).2⟩ : Fin 10000)
  have hcard : Fintype.card (ι → Fin 10000) < Fintype.card (Fin (10^12+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) d) (by decide)
  have h : ∃ a b, b < a ∧ box a=box b := by
    obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    rcases hne.lt_or_gt with h|h
    · exact ⟨b,a,h,he.symm⟩
    exact ⟨a,b,h,he⟩
  obtain ⟨a,b,hlt,he⟩ := h
  refine ⟨a.val-b.val,by omega,by omega,fun i => ⌊X a i⌋-⌊X b i⌋,?_⟩
  intro i
  have he' : ⌊Y a i⌋₊=⌊Y b i⌋₊ := congrArg Fin.val (congrFun he i)
  have h₁ := Nat.floor_le (ht a i).1
  have h₂ := Nat.lt_floor_add_one (Y a i)
  rw [he'] at h₁ h₂
  have h₃ := Nat.floor_le (ht b i).1
  have h₄ := Nat.lt_floor_add_one (Y b i)
  have hh : |Y a i-Y b i| ≤ 1 := abs_le.mpr ⟨by linarith only [h₁,h₄],
    by linarith only [h₂,h₃]⟩
  rw [Nat.cast_sub (show b.val ≤ a.val by omega),Int.cast_sub]
  unfold Y at hh
  rw [abs_le] at hh ⊢
  have ha := Int.floor_add_fract (X a i)
  have hb := Int.floor_add_fract (X b i)
  change (⌊X a i⌋:ℝ)+Int.fract (X a i)=(a.val:ℝ)*t i at ha
  change (⌊X b i⌋:ℝ)+Int.fract (X b i)=(b.val:ℝ)*t i at hb
  constructor <;> linarith only [ha,hb,hh.1,hh.2]

def IntegralTrace (S : Subring (ι → ℝ)) : Prop :=
  ∀ a ∈ S, ∃ n : ℤ, ∑ i, a i=(n:ℝ)

def UnitAt (S : Subring (ι → ℝ)) (a : ι → ℝ) : Prop :=
  a ∈ S ∧ a⁻¹ ∈ S ∧ ∀ i, a i ≠ 0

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

lemma rigid {S : Subring (ι → ℝ)} (d : Fintype.card ι ≤ 4)
    (hs : IntegralTrace S) (v : ι → ℝ) (hv : v ∈ S)
    (hp : ∀ i, v i ≠ 0) (hh : ∀ i, |log (v i)| ≤ 1/100) :
    ∀ i, log (v i)=0 := by
  obtain ⟨n,hn⟩ := hs _ (S.pow_mem (S.sub_mem (S.pow_mem hv 2) S.one_mem) 2)
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.one_apply] at hn
  have hsum : ∑ i, (v i^2-1)^2 ≤ ∑ _i : ι, (1:ℝ)/16 :=
    Finset.sum_le_sum fun i _ => close_one (hp i) (hh i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn] at hsum
  have hcard : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast d
  have hn' : (n:ℝ)<1 := (hsum.trans (mul_le_mul_of_nonneg_right hcard (by norm_num))).trans_lt (by norm_num)
  have hn0 : (n:ℝ) ≤ 0 := by
    have : n < 1 := by exact_mod_cast hn'
    exact_mod_cast (show n ≤ 0 by omega)
  intro i
  have hl : (v i^2-1)^2 ≤ ∑ j, (v j^2-1)^2 := Finset.single_le_sum
    (f:=fun j => (v j^2-1)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hn] at hl
  have he : v i^2=1 := by nlinarith only [hl,hn0]
  have ht := Real.log_pow (v i) 2
  rw [he,Real.log_one] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht]


variable {κ : Type} [Fintype κ]

omit [Fintype ι] in
lemma UnitAt.power {S : Subring (ι → ℝ)} {a : ι → ℝ} (h : UnitAt S a)
    (z : ℤ) : (fun i => a i^z) ∈ S := by
  cases z with
  | ofNat n =>
    exact S.pow_mem h.1 n
  | negSucc n =>
    convert! S.pow_mem h.2.1 (n+1) using 1
    ext i
    simp [zpow_negSucc,inv_pow]

lemma force_relation {S : Subring (ι → ℝ)} (hs : IntegralTrace S)
    (d : Fintype.card ι ≤ 4) (r : Fintype.card κ ≤ 3)
    (b : ι → ℝ) (w : κ → ι → ℝ) (hb : UnitAt S b) (hw : ∀ j, UnitAt S (w j))
    (hw' : ∀ j i, |log (w j i)| ≤ 25)
    (t : κ → ℝ) (ht : ∀ i, log (b i)=∑ j, t j*log (w j i)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ c : κ → ℤ,
      (∀ j, |(c j:ℝ)| ≤ 10^12*|t j|+1) ∧
      ∀ i, (h:ℝ)*log (b i)=∑ j, (c j:ℝ)*log (w j i) := by
  obtain ⟨h,hp,hh,c,hc⟩ := simultaneous r t
  let q : ι → ℝ := ∏ j, fun i => w j i^(-c j)
  let v := b^h*q
  have hv : v ∈ S := S.mul_mem (S.pow_mem hb.1 h)
    (S.prod_mem (fun j _ => (hw j).power (-c j)))
  have hq (i : ι) : q i≠0 := by
    simp only [q,Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ ((hw j).2.2 i)
  have hn (i : ι) : v i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hb.2.2 i)) (hq i)
  have he (i : ι) : log (v i)=(h:ℝ)*log (b i)-∑ j, (c j:ℝ)*log (w j i) := by
    change log ((b i)^h*q i)=_
    rw [Real.log_mul (pow_ne_zero _ (hb.2.2 i)) (hq i),Real.log_pow]
    simp only [q,Finset.prod_apply]
    rw [Real.log_prod (fun j _ => zpow_ne_zero _ ((hw j).2.2 i))]
    simp only [Real.log_zpow,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hl (i : ι) : |log (v i)| ≤ 1/100 := by
    rw [he,ht,Finset.mul_sum,← Finset.sum_sub_distrib]
    have hs (j : κ) (_ : j ∈ Finset.univ) :
        |(h:ℝ)*(t j*log (w j i))-(c j:ℝ)*log (w j i)| ≤ 1/10000*25 := by
      rw [← mul_assoc,← sub_mul,abs_mul]
      exact mul_le_mul (hc j) (hw' j i) (abs_nonneg _) (by norm_num)
    apply le_trans (sum_size _ _ _ hs)
    rw [Finset.card_univ]
    have hcard : (Fintype.card κ:ℝ) ≤ 3 := by exact_mod_cast r
    exact (mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℝ) ≤ 1/10000*25)).trans (by norm_num)
  have hh' := rigid d hs v hv hn hl
  refine ⟨h,hp,hh,c,?_,fun i => sub_eq_zero.mp ((he i).symm.trans (hh' i))⟩
  intro j
  have he' := (abs_sub_abs_le_abs_sub ((c j:ℝ)) ((h:ℝ)*t j))
  rw [abs_sub_comm (c j:ℝ) ((h:ℝ)*t j),abs_mul,abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)] at he'
  have hh₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (h:ℝ) ≤ 10^12) (abs_nonneg (t j))
  linarith only [hc j,he',hh₁]

end Approximation

/-! ## Logarithmic comparison at an isolated conjugate -/

lemma denom_large {Q : ℝ} (hQ : 10^500 < Q) : 1000 ≤ Q :=
  (show (1000:ℝ) ≤ 10^3 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 3 ≤ 500)).trans hQ.le)

lemma log_large_denom {Q : ℝ} (hQ : 10^500 < Q) : 1 ≤ log Q := by
  have h := denom_large hQ
  exact (Real.le_log_iff_exp_le (by linarith only [h])).mpr (by linarith only [exp_one_lt_three,h])

lemma tiny_log {v δ s : ℝ} (hv : 1000 ≤ |v|) (hs : 1 ≤ |s|) (hd : |δ| * |v|^2 ≤ 8) :
    0 < 1+δ/(v*s) ∧ |log (1+δ/(v*s))| * |v|^3 ≤ 16 := by
  let t := δ/(v*s)
  have hv0 : 0 < |v| := by linarith only [hv]
  have hs0 : 0 < |s| := by linarith only [hs]
  have ht : |t| * |v|^3 ≤ 8 := by
    unfold t
    rw [abs_div,abs_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hd hv0.le
    have h₂ := mul_le_mul_of_nonneg_left hs hv0.le
    linarith only [h₁,h₂]
  have hhalf : |t| ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hv 3) (abs_nonneg t)
    linarith only [h,ht]
  have h₁ := Real.abs_log_sub_add_sum_range_le
    (show |-t|<1 by rw [abs_neg];linarith only [hhalf]) 0
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,sub_neg_eq_add,abs_neg,pow_one] at h₁
  have h₂ : |log (1+t)| ≤ 2*|t| := by
    apply h₁.trans
    rw [div_le_iff₀ (by linarith only [hhalf] : 0 < 1-|t|)]
    nlinarith only [mul_le_mul_of_nonneg_left hhalf (abs_nonneg t)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ |v|^3 by positivity)
  change 0 < 1+t ∧ |log (1+t)| * |v|^3 ≤ 16
  exact ⟨by linarith only [neg_le_abs t,hhalf],by linarith only [h₃,ht]⟩

lemma compare_log {u v x y z : ℝ} (hv : 1000 ≤ |v|)
    (hy : 1 ≤ |x-y|) (hz : 1 ≤ |x-z|) (hne : y≠z)
    (hδ : u-v*x ≠ 0) (he : |u-v*x| * |v|^2 ≤ 8) :
    let L := log (u-v*y)-log (u-v*z)-(log (x-y)-log (x-z))
    L ≠ 0 ∧ |L| * |v|^3 ≤ 32 := by
  let d := u-v*x
  let t (a : ℝ) := 1+d/(v*(x-a))
  have hv0 := abs_pos.mp (show 0 < |v| by linarith only [hv])
  have hy0 := abs_pos.mp (show 0 < |x-y| by linarith only [hy])
  have hz0 := abs_pos.mp (show 0 < |x-z| by linarith only [hz])
  have h₁ := tiny_log hv hy he
  have h₂ := tiny_log hv hz he
  have ht (a : ℝ) (ha : 0 < t a) (hd : x-a ≠ 0) :
      log (u-v*a)=log v+log (x-a)+log (t a) := by
    have h : u-v*a=v*(x-a)*t a := by
      unfold t d
      rw [mul_add,mul_div_cancel₀ _ (mul_ne_zero hv0 hd)]
      ring
    rw [h,Real.log_mul (mul_ne_zero hv0 hd) ha.ne',Real.log_mul hv0 hd]
  dsimp only
  rw [ht y h₁.1 hy0,ht z h₂.1 hz0,show log v+log (x-y)+log (t y)-
    (log v+log (x-z)+log (t z))-(log (x-y)-log (x-z))=log (t y)-log (t z) by ring]
  constructor
  · intro h
    have hh : t y=t z := Real.log_injOn_pos h₁.1 h₂.1 (sub_eq_zero.mp h)
    have heq : d/(v*(x-y))=d/(v*(x-z)) := add_left_cancel hh
    have he' := (div_eq_div_iff (mul_ne_zero hv0 hy0) (mul_ne_zero hv0 hz0)).mp heq
    have hg := mul_left_cancel₀ hv0 (mul_left_cancel₀ hδ he')
    exact hne (by linarith only [hg])
  have hh := mul_le_mul_of_nonneg_right (abs_sub (log (t y)) (log (t z)))
    (show (0:ℝ) ≤ |v|^3 by positivity)
  rw [add_mul] at hh
  exact hh.trans ((add_le_add h₁.2 h₂.2).trans_eq (by norm_num))


set_option maxHeartbeats 800000 in
lemma cannot_approximate {x y z u v A B : ℝ}
    (h : Separation A B) (hv : 10^500 < |v|) (hy : 1 ≤ |x-y|) (hz : 1 ≤ |x-z|)
    (hne : y ≠ z) (hδ : u-v*x ≠ 0) (he : |u-v*x| * |v|^2 ≤ 8)
    {k c : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 8) (hc : 0 < c) (hc' : c ≤ 10^12)
    (hA : A=(k:ℝ)*(log (x-y)-log (x-z)))
    (m n : ℤ) (hm : |(m:ℝ)| ≤ 10^28*log |v|) (hn : |(n:ℝ)| ≤ 10^28*log |v|)
    (hlin : (c:ℝ)*(log (u-v*y)-log (u-v*z))=(m:ℝ)*A+n*B) : False := by
  have ht := compare_log (denom_large hv) hy hz hne hδ he
  let L := log (u-v*y)-log (u-v*z)-(log (x-y)-log (x-z))
  have hL : L ≠ 0 := ht.1
  have hsmall : |L| * |v|^3 ≤ 32 := ht.2
  let a : ℤ := (k:ℤ)*m-c
  let b : ℤ := (k:ℤ)*n
  have hid : (a:ℝ)*A+b*B=(k:ℝ)*c*L := by
    unfold a b L
    push_cast
    linear_combination -(k:ℝ)*hlin-(c:ℝ)*hA
  have h₁ : (k:ℝ) ≤ 8 := by exact_mod_cast hk'
  have h₂ : (c:ℝ) ≤ 10^12 := by exact_mod_cast hc'
  have hl := log_large_denom hv
  have ha : |(a:ℝ)| ≤ 10^31*log |v| := by
    unfold a
    push_cast
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      abs_of_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    linarith only [h₂,hl,mul_le_mul h₁ hm (abs_nonneg _) (by norm_num)]
  have hb : |(b:ℝ)| ≤ 10^31*log |v| := by
    unfold b
    push_cast
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    linarith only [hl,mul_le_mul h₁ hn (abs_nonneg _) (by norm_num)]
  have hs : |(a:ℝ)*A+b*B| * |v|^3 ≤ 10^20 := by
    rw [hid,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)*c),mul_assoc]
    have hkc := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
    exact (mul_le_mul hkc hsmall (by positivity) (by positivity)).trans (by norm_num)
  have eq := h |v| a b hv ha hb hs
  rw [hid] at eq
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  exact (mul_ne_zero (mul_ne_zero hk0 (by positivity)) hL) eq


namespace Quartic
open Boxes

def f (x : ℝ) := x^4-252*x^3-570*x^2+7684*x+4961
def D (x : ℝ) := (2*x+1)^2/127
def U (x : ℝ) := (D x)^2
def W (x : ℝ) := (-3107-5347*x-741*x^2+3*x^3)/1016

def UI (x : Box) : Box :=
  let a := plus (times (cint 2) x) (cint 1)
  let b := quot (times a a) 127
  times b b

def WI (x : Box) : Box :=
  quot (plus (minus (minus (cint (-3107)) (times (cint 5347) x))
    (times (cint 741) (times x x))) (times (cint 3) (times (times x x) x))) 1016

lemma UI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (UI b) (U x) := by
  have ha := Boxes.add (Boxes.mul (const_ok 2) h) (const_ok 1)
  have hb := Boxes.div (Boxes.mul ha ha) (by decide : (0:ℤ)<127)
  simpa only [U,D,UI,sq,Int.cast_ofNat,Int.cast_one] using Boxes.mul hb hb

lemma WI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (WI b) (W x) := by
  have ht := Boxes.div (Boxes.add (Boxes.sub (Boxes.sub (const_ok (-3107))
    (Boxes.mul (const_ok 5347) h)) (Boxes.mul (const_ok 741) (Boxes.mul h h)))
    (Boxes.mul (const_ok 3) (Boxes.mul (Boxes.mul h h) h))) (by decide : (0:ℤ)<1016)
  simpa only [W,WI,show x^3=x*x*x by ring,sq,Int.cast_ofNat,Int.cast_neg] using ht

def num (m : ℤ) := m^4-252*m^3*scale-570*m^2*scale^2+7684*m*scale^3+4961*scale^4

def contains (b : Box) : Bool :=
  decide (b.lo ≤ b.hi ∧
    ((num b.lo ≤ 0 ∧ 0 ≤ num b.hi) ∨ (num b.hi ≤ 0 ∧ 0 ≤ num b.lo)))

lemma locate (b : Box) (hb : contains b=true) : ∃ x : ℝ, f x=0 ∧ Holds b x := by
  simp only [contains,decide_eq_true_eq] at hb
  have hs := scale_pos
  have hm (m : ℤ) : f ((m:ℝ)/scale)=(num m:ℝ)/(scale:ℝ)^4 := by
    unfold f num
    push_cast
    field_simp
  have lo (m : ℤ) (h : num m ≤ 0) : f ((m:ℝ)/scale) ≤ 0 := by
    rw [hm]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have hi (m : ℤ) (h : 0 ≤ num m) : 0 ≤ f ((m:ℝ)/scale) := by
    rw [hm]
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  have hf : Continuous f := by unfold f;fun_prop
  have hh : (b.lo:ℝ)/scale ≤ (b.hi:ℝ)/scale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hs.le
  have hI : (0:ℝ) ∈ f '' Icc ((b.lo:ℝ)/scale) ((b.hi:ℝ)/scale) := by
    rcases hb.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Icc hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
    exact intermediate_value_Icc' hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  unfold Holds
  rw [mul_comm (scale:ℝ)]
  exact ⟨(div_le_iff₀ hs).mp hl,(le_div_iff₀ hs).mp hu⟩

def case_ok (b : Box) (i : ℤ) (p q : ℕ × ℕ) : Bool :=
  contains b && decide (i*scale ≤ b.lo ∧ b.hi ≤ (i+1)*scale) &&
    valid (UI b) p && valid (WI b) q

def logU (b : Box) (e : ℕ × ℕ) := logAbs (UI b) e
def logW (b : Box) (e : ℕ × ℕ) := logAbs (WI b) e

def detI (a b c d : Box) := minus (times a d) (times b c)

lemma det_ok {a b c d : Box} {x y z w : ℝ}
    (ha : Holds a x) (hb : Holds b y) (hc : Holds c z) (hd : Holds d w) :
    Holds (detI a b c d) (x*w-y*z) :=
  Boxes.sub (Boxes.mul ha hd) (Boxes.mul hb hc)

def b0 : Box := ⟨-6389745181993361049168384037741776638128386520284819723428939438625563032973679437102788456654690766388892075524805824167775126601046268091459637151853728084408224185375824540035275118164290570621498801451947904654644953644529195421323889632,
  -6389745181993361049168384037741776638128386520284819723428939438625563032973679437102788456654690766388892075524805824167775126601046268091459637151853728084408224185375824540035275118164290570621498801451947904654644953644529195421323889631⟩
def l0 := logU b0 (0,0)
def m0 := logW b0 (0,6)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root0 : case_ok b0 (-7) (0,0) (0,6)=true := by decide +kernel

def b1 : Box := ⟨-624693806302434302212706767521480398857455778172216077788501994945249473660236902414315584868857860915525158918123977359689708131341333044132425720913236366942994407228851620579836077582496031409907792283137552152745936459701522766687922970,
  -624693806302434302212706767521480398857455778172216077788501994945249473660236902414315584868857860915525158918123977359689708131341333044132425720913236366942994407228851620579836077582496031409907792283137552152745936459701522766687922969⟩
def l1 := logU b1 (0,22)
def m1 := logW b1 (0,5)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root1 : case_ok b1 (-1) (0,22) (0,5)=true := by decide +kernel

def b2 : Box := ⟨4890725577919542116119098067778407691266847329952146956242526918314489874222753605432249995494967456316328525083821901138565222676101288787534221490653046108137489525414087144348096037631809854505082951498478396869094489213775311457144958972,
  4890725577919542116119098067778407691266847329952146956242526918314489874222753605432249995494967456316328525083821901138565222676101288787534221490653046108137489525414087144348096037631809854505082951498478396869094489213775311457144958973⟩
def l2 := logU b2 (0,1)
def m2 := logW b2 (5,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root2 : case_ok b2 4 (0,1) (5,0)=true := by decide +kernel

def b3 : Box := ⟨254123713410376253235261992737484849345718994968504888844974914515256322632411162734084854046028581170988088709359107900388899612056286312348057841382113918343213729067190589016267015158114976747526323642236607059938296400890455406730866853628,
  254123713410376253235261992737484849345718994968504888844974914515256322632411162734084854046028581170988088709359107900388899612056286312348057841382113918343213729067190589016267015158114976747526323642236607059938296400890455406730866853629⟩
def l3 := logU b3 (21,0)
def m3 := logW b3 (4,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root3 : case_ok b3 254 (21,0) (4,0)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma volume : away (detI l0 m0 l1 m1) 1=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair0 : goodMatrix l0 m0
    69388562959790381028307071966178463023726804852035160948316275608718109462277321643890430947844290486042347197
    (-1499488675327475831506417122836979806577006248915251840626309887346022508012638700911029604180410473076700103451)
    69513030303095108114337375390556838241191095973514062850917845491753021640797143264638269228760795191378974852
    (-1502178417898476889852649125688077259752169976213606016911240341716327666095094563695652562261173946120542947783)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair1 : goodMatrix l1 m1
    1098154205363840383975757179060378556635197889104121976712906399227110904212750663715628864305032541433146803
    207948037165666735219485799489071426561750865795627510935464489865479757971899188372802966663863470079612761
    4816044015533485422767017825242729784532517117993261341988893955148756793551768248912159388672671377102059976
    911972922420154564622779092773565910296008810923571480018542306605730733960240016269527227489357415252692179=true := by decide +kernel


/-! ## The involution on the roots and two relative units -/

def level {K : Type} [Field K] (x : K) :=
  (4*x^3-1010*x^2-1648*x+31560)/127

def dMap {K : Type} [Field K] (x : K) := (2*x+1)^2/127
def wMap {K : Type} [Field K] (x : K) := (-3107-5347*x-741*x^2+3*x^3)/1016

section FieldFacts
variable {K : Type} [Field K] [CharZero K]

lemma level_eq (x : K) (h : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    2*x^2-64=level x*(2*x+1) ∧ (level x)^2=252*level x+380 := by
  have hx : 2*x^2-64=level x*(2*x+1) := by
    have hs : 127*level x=4*x^3-1010*x^2-1648*x+31560 := by
      unfold level;rw [mul_div_cancel₀ _ (by norm_num : (127:K) ≠ 0)]
    apply mul_left_cancel₀ (show (127:K) ≠ 0 by norm_num)
    linear_combination -8*h-(2*x+1)*hs
  have hne : 2*x+1 ≠ 0 := by
    intro he
    have hf : (127:K)=0 := by linear_combination (2*x-1)*he-2*hx-2*level x*he
    norm_num at hf
  refine ⟨hx,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  linear_combination 4*h - (level x*(2*x+1)+(2*x^2-64)-252*(2*x+1))*hx

lemma d_quadratic (x s : K) (hx : 2*x^2-64=s*(2*x+1)) (hs : s^2=252*s+380) :
    dMap x^2-(8*s+14)*dMap x+1=0 := by
  let y := s-x
  have h₁ : (2*x+1)*(2*y+1)= -127 := by unfold y;linear_combination -2*hx
  have hp : dMap x*dMap y=1 := by
    unfold dMap
    rw [div_mul_div_comm,← mul_pow,h₁]
    norm_num
  have ht : dMap x+dMap y=8*s+14 := by
    unfold dMap y
    field_simp
    linear_combination 4*hx+4*hs
  linear_combination dMap x*ht-hp

lemma w_linear (x s : K) (hx : 2*x^2-64=s*(2*x+1)) (hs : s^2=252*s+380) :
    2032*wMap x=(33*s-8222)*x+207*s-52498 := by
  have hw : 1016*wMap x= -3107-5347*x-741*x^2+3*x^3 := by
    unfold wMap;rw [mul_div_cancel₀ _ (by norm_num : (1016:K) ≠ 0)]
  linear_combination 2*hw+(3*x-741+3*s)*hx+(6*x+3)*hs

set_option maxHeartbeats 1200000 in
lemma w_quadratic (x s : K) (hx : 2*x^2-64=s*(2*x+1)) (hs : s^2=252*s+380) :
    4*wMap x^2-(s-182)*wMap x-4=0 := by
  have hh : x^2=s*x+(s+64)/2 := by linear_combination hx/2
  have ht : s^3=63884*s+95760 := by linear_combination (s+252)*hs
  apply mul_left_cancel₀ (pow_ne_zero 2 (by norm_num : (2032:K) ≠ 0))
  have he := w_linear x s hx hs
  rw [show (2032:K)^2*(4*wMap x^2-(s-182)*wMap x-4) =
    4*(2032*wMap x)^2-2032*(s-182)*(2032*wMap x)-4*2032^2 by ring,he]
  ring_nf
  rw [hh]
  ring_nf
  rw [ht,hs]
  ring

lemma poly_dual (x : K) (h : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    dMap x^4-2044*dMap x^3+4102*dMap x^2-2044*dMap x+1=0 ∧
    wMap x^4+28*wMap x^3-822*wMap x^2-28*wMap x+1=0 := by
  obtain ⟨hx,hs⟩ := level_eq x h
  have hd := d_quadratic x _ hx hs
  have hw := w_quadratic x _ hx hs
  constructor
  · linear_combination (dMap x^2-(8*(252-level x)+14)*dMap x+1)*hd+64*dMap x^2*hs
  apply mul_left_cancel₀ (show (16:K)≠0 by norm_num)
  linear_combination (4*wMap x^2-((252-level x)-182)*wMap x-4)*hw+wMap x^2*hs

end FieldFacts

structure Opp (x y : ℝ) : Prop where
  fx : f x=0
  fy : f y=0
  distinct : x≠y
  same : level x=level y

lemma Opp.swap {x y : ℝ} (h : Opp x y) : Opp y x :=
  ⟨h.fy,h.fx,h.distinct.symm,h.same.symm⟩

lemma Opp.sum {x y : ℝ} (h : Opp x y) : x+y=level x := by
  have hx := (level_eq x h.fx).1
  have hy := (level_eq y h.fy).1
  rw [← h.same] at hy
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) (sub_ne_zero.mpr h.distinct))
  linear_combination hx-hy

lemma Opp.pair {x y : ℝ} (h : Opp x y) : 2*x*y+x+y+64=0 := by
  have hx := (level_eq x h.fx).1
  rw [← h.sum] at hx
  linear_combination -hx

lemma Opp.relative {x y : ℝ} (h : Opp x y) :
    U x*U y=1 ∧ W x*W y= -1 := by
  have hp : (2*x+1)*(2*y+1)= -127 := by linear_combination 2*h.pair
  have hd : D x*D y=1 := by
    unfold D
    rw [div_mul_div_comm,← mul_pow,hp]
    norm_num
  have hw (u : ℝ) (hu : f u=0) : 2032*W u=(33*level u-8222)*u+207*level u-52498 :=
    w_linear u _ (level_eq u hu).1 (level_eq u hu).2
  have h₁ := hw x h.fx
  have h₂ := hw y h.fy
  rw [← h.same] at h₂
  have h₃ : 4*(W x+W y)=level x-182 := by
    apply mul_left_cancel₀ (by norm_num : (508:ℝ)≠0)
    linear_combination h₁+h₂+(33*level x-8222)*h.sum+33*(level_eq x h.fx).2
  constructor
  · rw [U,U,← mul_pow,hd,one_pow]
  have h₄ : 4*W x^2-(level x-182)*W x-4=0 :=
    w_quadratic x _ (level_eq x h.fx).1 (level_eq x h.fx).2
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  linear_combination W x*h₃-h₄

lemma same_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : 0 < level x*level y) :
    level x=level y := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  by_contra h
  have he : level x+level y=252 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination h₁-h₂
  nlinarith only [hs,h₁,congrArg (fun v => level x*v) he]

lemma other_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : level x≠level y) :
    level x+level y=252 ∧ level x*level y= -380 := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  have he : level x+level y=252 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination h₁-h₂
  exact ⟨he,by linear_combination level x*he-h₁⟩



/-- The complementary pair contributes a fourth power of a root-difference ratio. -/
lemma cross_sq {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    D y * (x-z)^2=(x-y)^2 := by
  obtain ⟨h₁,h₂⟩ := other_branch p.fx hx hn
  rw [← p.sum] at h₁ h₂
  have hc : (2*y+1)*(x-z)^2+(2*z+1)*(x-y)^2=0 := by
    linear_combination (y+z+1)*(level_eq x hx).1+(2*x+1)*(h₁+h₂)+(y+z-1-4*x)*p.pair
  unfold D
  rw [div_mul_eq_mul_div,div_eq_iff (by norm_num : (127:ℝ) ≠ 0)]
  linear_combination (2*y+1)*hc-2*(x-y)^2*p.pair

lemma cross_log {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    log (U y)=4*(log (x-y)-log (x-z)) := by
  have hy : x-y≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn rfl)
  have hz : x-z≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn p.same)
  have hd := (eq_div_iff (pow_ne_zero 2 hz)).mpr (cross_sq hx p hn)
  rw [U,hd,Real.log_pow,Real.log_div (pow_ne_zero 2 hy) (pow_ne_zero 2 hz),
    Real.log_pow,Real.log_pow]
  push_cast
  ring

def form (u v : ℝ) := u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4

lemma factor_pair {a c : ℝ} (p : Opp a c) (u v : ℝ) :
    (u-v*a)*(u-v*c)=u^2-level a*u*v-(level a+64)*v^2/2 := by
  rw [← p.sum]
  linear_combination v^2*p.pair/2

lemma factor_four {a b c d : ℝ} (p : Opp a c) (q : Opp b d) (hn : level a ≠ level b)
    (u v : ℝ) : (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=form u v := by
  rw [show (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=
    ((u-v*a)*(u-v*c))*((u-v*b)*(u-v*d)) by ring,factor_pair p,factor_pair q]
  obtain ⟨h₁,h₂⟩ := other_branch p.fx q.fx hn
  unfold form
  linear_combination (u*v+v^2/2)^2*h₂-(u*v+v^2/2)*(u^2-32*v^2)*h₁


/-- Information retained from the fixed-point logarithm calculations. -/
def Good (x : ℝ) :=
    |log (U x)| ≤ 25 ∧ |log (W x)| ≤ 25 ∧
    (exp (-25) ≤ |U x| ∧ |U x| ≤ exp 25) ∧
    (exp (-25) ≤ |W x| ∧ |W x| ≤ exp 25)

lemma read_box {b : Box} {i : ℤ} {p q : ℕ × ℕ} (h : case_ok b i p q=true) :
    ∃ x : ℝ, f x=0 ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 ∧ Good x ∧
      Holds (logU b p) (log (U x)) ∧ Holds (logW b q) (log (W x)) := by
  simp only [case_ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h₁,hl,hu,h₂,h₃⟩ := h
  obtain ⟨x,hx,hb⟩ := locate b h₁
  obtain ⟨h₄,h₅⟩ := interval hb hl hu
  rw [Int.cast_add,Int.cast_one] at h₅
  obtain ⟨hU,lU,uU,hU'⟩ := valid_ok (UI_ok hb) h₂
  obtain ⟨hW,lW,uW,hW'⟩ := valid_ok (WI_ok hb) h₃
  rw [Real.log_abs] at hU lU uU
  rw [Real.log_abs] at hW lW uW
  exact ⟨x,hx,h₄,h₅,⟨abs_le.mpr ⟨lU,uU⟩,abs_le.mpr ⟨lW,uW⟩,hU',hW'⟩,hU,hW⟩


lemma int_root {x : ℝ} (h : f x=0) : IsIntegral ℤ x := by
  refine quartic_integer x (-252) (-570) 7684 4961 ?_
  unfold f at h
  push_cast
  linear_combination h

lemma int_unit {K : Type} [Field K] [CharZero K] (x : K)
    (a b c : ℤ) (h : x^4+a*x^3+b*x^2+c*x+1=0) :
    IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  have hn : x ≠ 0 := by rintro rfl;norm_num at h
  refine ⟨quartic_integer x a b c 1 (by simpa using h),
    quartic_integer x⁻¹ c b a 1 ?_⟩
  rw [Int.cast_one]
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  rw [mul_zero,← h]
  field_simp
  ring

def uMap {K : Type} [Field K] (x : K) := (dMap x)^2

lemma map_integral {K : Type} [Field K] [CharZero K] {x : K}
    (h : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    (IsIntegral ℤ (uMap x) ∧ IsIntegral ℤ (uMap x)⁻¹) ∧
    (IsIntegral ℤ (wMap x) ∧ IsIntegral ℤ (wMap x)⁻¹) := by
  obtain ⟨hd,hw⟩ := poly_dual x h
  have hi := int_unit (dMap x) (-2044) 4102 (-2044) (by push_cast;linear_combination hd)
  refine ⟨⟨hi.1.pow 2,?_⟩,int_unit (wMap x) 28 (-822) (-28) (by push_cast;linear_combination hw)⟩
  rw [uMap,← inv_pow]
  exact hi.2.pow 2

structure Frame (a b c d : ℝ) : Prop where
  p : Opp a c
  q : Opp b d
  apart : level a ≠ level b
  ga : Good a
  gb : Good b
  gc : Good c
  gd : Good d



open IntermediateField
open scoped Classical

lemma conjugates {a b c d : ℝ} (r : Frame a b c d)
    (x : ℂ) (hx : x^4-252*x^3-570*x^2+7684*x+4961=0) :
    x ∈ ({(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ) := by
  have pair {y z : ℝ} (p : Opp y z) :
      (x-y)*(x-z)=x^2-Complex.ofReal (level y)*x-(Complex.ofReal (level y)+64)/2 := by
    have hh : 2*(y:ℂ)*z+y+z+64=0 := by exact_mod_cast p.pair
    rw [← p.sum,Complex.ofReal_add]
    linear_combination hh/2
  have h := other_branch r.p.fx r.q.fx r.apart
  have h₁ : Complex.ofReal (level a)+Complex.ofReal (level b)=252 := by exact_mod_cast h.1
  have h₂ : Complex.ofReal (level a)*Complex.ofReal (level b)= -380 := by exact_mod_cast h.2
  have ht : (x-a)*(x-b)*(x-c)*(x-d)=0 := by
    rw [show (x-a)*(x-b)*(x-c)*(x-d)=((x-a)*(x-c))*((x-b)*(x-d)) by ring,
      pair r.p,pair r.q]
    linear_combination hx+(x+1/2)^2*h₂-(x+1/2)*(x^2-32)*h₁
  simpa only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc] using ht

lemma unit_images {K : Type} [Field K] [CharZero K] {x : K}
    (h : ∀ σ : Emb K, ∃ u : ℝ, σ x=(u:ℂ) ∧ Good u) :
    (∀ σ : Emb K, σ (uMap x)=(U (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, σ (wMap x)=(W (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, exp (-25) ≤ |U (σ x).re| ∧ |U (σ x).re| ≤ exp 25) ∧
    (∀ σ : Emb K, exp (-25) ≤ |W (σ x).re| ∧ |W (σ x).re| ≤ exp 25) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [uMap,dMap,U,D,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [wMap,W,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,hh⟩ := h σ
    rw [hu,Complex.ofReal_re]
    exact hh.2.2.1
  intro σ
  obtain ⟨u,hu,hh⟩ := h σ
  rw [hu,Complex.ofReal_re]
  exact hh.2.2.2



set_option maxHeartbeats 1400000 in
lemma certify {a b c d : ℝ} (r : Frame a b c d)
    (x : ℝ) (hx : f x=0)
    {l w : Box} (ha : Holds l (log (U x))) (hb : Holds w (log (W x)))
    {p q m n : ℤ} (hc : goodMatrix l w p q m n=true) :
    Separation (log (U x)) (log (W x)) := by
  let K := PairField x x
  have hi : IsIntegral ℚ x := IsIntegral.tower_top (A:=ℚ) (int_root hx)
  let : FiniteDimensional ℚ (PairField x x) :=
    IntermediateField.finiteDimensional_adjoin_pair hi hi
  let X : K := AdjoinPair.gen₁ ℚ x x
  let z := chosen x x
  have hx' : z X=(x:ℂ) := rfl
  have hX : X^4-252*X^3-570*X^2+7684*X+4961=0 := by
    apply z.injective
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_zero]
    change (z X)^4-252*(z X)^3-570*(z X)^2+7684*z X+4961=0
    rw [hx']
    unfold f at hx
    exact_mod_cast hx
  let s : Finset ℂ := {(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)}
  have hs : s.card ≤ 4 := by
    have h := Finset.card_insert_le (a:ℂ) ({(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h' := Finset.card_insert_le (b:ℂ) ({(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h'' := Finset.card_insert_le (c:ℂ) ({(d:ℂ)} : Finset ℂ)
    unfold s
    rw [Finset.card_singleton] at h''
    omega
  have hj (σ : Emb K) : σ X ∈ s := by
    apply conjugates r
    simpa [map_ofNat] using congrArg σ hX
  have ht (σ : Emb K) : ∃ u : ℝ, σ X=(u:ℂ) ∧ Good u := by
    have h := hj σ
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h
    · exact ⟨_,h,r.ga⟩
    · exact ⟨_,h,r.gb⟩
    · exact ⟨_,h,r.gc⟩
    exact ⟨_,h,r.gd⟩
  have hd := pair_card x x s hs hj hj
  obtain ⟨⟨i₁,i₂⟩,⟨i₃,i₄⟩⟩ := map_integral hX
  obtain ⟨α,β,γ,δ⟩ := unit_images ht
  have hi' : IsIntegral ℤ (1:K)⁻¹ := by rw [inv_one];exact isIntegral_one
  have eo (σ : Emb K) : σ 1=((1:ℝ):ℂ) := by simp
  have ho (_ : Emb K) : exp (-25) ≤ |(1:ℝ)| ∧ |(1:ℝ)| ≤ exp 25 := by
    rw [abs_one,Real.exp_le_one_iff,Real.one_le_exp_iff]
    norm_num
  have hU := ratios K (uMap X) 1 i₁ i₂ isIntegral_one hi'
    (fun σ => U (σ X).re) (fun _ => 1) α eo γ ho z
  have hW := ratios K (wMap X) 1 i₃ i₄ isIntegral_one hi'
    (fun σ => W (σ X).re) (fun _ => 1) β eo δ ho z
  simp only [hx',Complex.ofReal_re,Real.log_abs,Real.log_one,sub_zero] at hU hW
  exact finish (images_discrete K) hd hU hW ha hb hc


structure Four (a b c d : ℝ) : Prop extends Frame a b c d where
  ba : |a| ≤ 300
  bb : |b| ≤ 300
  bc : |c| ≤ 300
  bd : |d| ≤ 300
  ab : 2 ≤ |a-b|
  ac : 2 ≤ |a-c|
  ad : 2 ≤ |a-d|
  bcGap : 2 ≤ |b-c|
  bdGap : 2 ≤ |b-d|
  cd : 2 ≤ |c-d|
  det : 1 ≤ |log (U a)*log (W b)-log (W a)*log (U b)|
  first : Separation (log (U a)) (log (W a))
  second : Separation (log (U b)) (log (W b))

set_option maxHeartbeats 1800000 in
lemma quartet : ∃ a b c d : ℝ, Four a b c d := by
  obtain ⟨a,fa,la,ua,ga,sa,wa⟩ := read_box root0
  obtain ⟨b,fb,lb,ub,gb,sb,wb⟩ := read_box root1
  obtain ⟨c,fc,lc,uc,gc,_,_⟩ := read_box root2
  obtain ⟨d,fd,ld,ud,gd,_,_⟩ := read_box root3
  norm_num at la ua lb ub lc uc ld ud
  have ha : level a < 0 := by
    by_contra! hh
    nlinarith only [(level_eq a fa).1,ua,sq_nonneg (a+6),
      mul_nonpos_of_nonneg_of_nonpos hh (show 2*a+1 ≤ 0 by linarith only [ua])]
  have hb : 0 < level b := by
    unfold level
    apply div_pos _ (by norm_num)
    nlinarith only [lb,ub,mul_nonneg (sq_nonneg b) (show 0 ≤ b+1 by linarith only [lb]),
      mul_nonpos_of_nonpos_of_nonneg ub (show 0 ≤ b+1 by linarith only [lb])]
  have hc : level c < 0 := by
    by_contra! hh
    nlinarith only [(level_eq c fc).1,mul_nonneg hh (show 0 ≤ 2*c+1 by linarith only [lc]),
      mul_nonneg (show 0 ≤ c by linarith only [lc]) (show 0 ≤ 5-c by linarith only [uc]),uc]
  have hd : 0 < level d := by
    by_contra! hh
    nlinarith only [(level_eq d fd).1,ld,sq_nonneg (d-254),
      mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ 2*d+1 by linarith only [ld])]
  have r : Frame a b c d :=
    ⟨⟨fa,fc,by linarith only [ua,lc],same_branch fa fc (mul_pos_of_neg_of_neg ha hc)⟩,
     ⟨fb,fd,by linarith only [ub,ld],same_branch fb fd (mul_pos hb hd)⟩,
     (ha.trans hb).ne,ga,gb,gc,gd⟩
  have hdet := away_ok (det_ok sa wa sb wb) (by decide : (0:ℤ)<1) volume
  refine ⟨a,b,c,d,r,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    certify r a fa sa wa pair0,certify r b fb sb wb pair1⟩
  · rw [abs_le];constructor <;> linarith only [la,ua]
  · rw [abs_le];constructor <;> linarith only [lb,ub]
  · rw [abs_le];constructor <;> linarith only [lc,uc]
  · rw [abs_le];constructor <;> linarith only [ld,ud]
  · exact (by linarith only [ua,lb] : 2 ≤ -(a-b)).trans (neg_le_abs _)
  · exact (by linarith only [ua,lc] : 2 ≤ -(a-c)).trans (neg_le_abs _)
  · exact (by linarith only [ua,ld] : 2 ≤ -(a-d)).trans (neg_le_abs _)
  · exact (by linarith only [ub,lc] : 2 ≤ -(b-c)).trans (neg_le_abs _)
  · exact (by linarith only [ub,ld] : 2 ≤ -(b-d)).trans (neg_le_abs _)
  · exact (by linarith only [uc,ld] : 2 ≤ -(c-d)).trans (neg_le_abs _)
  simpa only [Int.cast_one,div_one] using hdet



/-! ## Integral trace via a four-dimensional rational span

We work with tuples. Stability under multiplication on the span is
closed under products by composition. This avoids any assumption that
the four roots generate the full ring of integers.
-/

abbrev Vec := Fin 4 → ℝ

def span4 (r z : Vec) : Prop :=
  ∃ a b c d : ℚ, ∀ i, z i=(a:ℝ)+b*r i+c*(r i)^2+d*(r i)^3

def stable (r : Vec) : Subring Vec where
  carrier := {v | ∀ z, span4 r z → span4 r (v*z)}
  one_mem' := by intro z h;simpa using h
  zero_mem' := by intro z _;exact ⟨0,0,0,0,by simp⟩
  add_mem' := by
    intro u v hu hv z hz
    obtain ⟨a,b,c,d,h⟩ := hu z hz
    obtain ⟨e,g,k,l,h'⟩ := hv z hz
    refine ⟨a+e,b+g,c+k,d+l,fun i => ?_⟩
    rw [add_mul,Pi.add_apply,h,h']
    push_cast
    ring
  neg_mem' := by
    intro u hu z hz
    obtain ⟨a,b,c,d,h⟩ := hu z hz
    refine ⟨-a,-b,-c,-d,fun i => ?_⟩
    rw [neg_mul,Pi.neg_apply,h]
    push_cast
    ring
  mul_mem' := by
    intro u v hu hv z hz
    rw [mul_assoc]
    exact hu _ (hv _ hz)

lemma stable_root (r : Vec) (hr : ∀ i, f (r i)=0) : r ∈ stable r := by
  rintro z ⟨a,b,c,d,h⟩
  refine ⟨-4961*d,a-7684*d,b+570*d,c+252*d,fun i => ?_⟩
  rw [Pi.mul_apply,h]
  push_cast
  have he := hr i
  unfold f at he
  linear_combination (d:ℝ)*he

lemma stable_rat (r : Vec) (q : ℚ) : (fun _ => (q:ℝ)) ∈ stable r := by
  rintro z ⟨a,b,c,d,h⟩
  refine ⟨q*a,q*b,q*c,q*d,fun i => ?_⟩
  rw [Pi.mul_apply,h]
  push_cast
  ring

def order (r : Vec) : Subring Vec where
  carrier := {v | v ∈ stable r ∧ ∀ i, IsIntegral ℤ (v i)}
  one_mem' := ⟨(stable r).one_mem,fun _ => isIntegral_one⟩
  zero_mem' := ⟨(stable r).zero_mem,fun _ => isIntegral_zero⟩
  add_mem' := by intro u v hu hv;exact ⟨(stable r).add_mem hu.1 hv.1,fun i => (hu.2 i).add (hv.2 i)⟩
  neg_mem' := by intro u hu;exact ⟨(stable r).neg_mem hu.1,fun i => (hu.2 i).neg⟩
  mul_mem' := by intro u v hu hv;exact ⟨(stable r).mul_mem hu.1 hv.1,fun i => (hu.2 i).mul (hv.2 i)⟩

lemma int_of_rat {s : ℝ} (hi : IsIntegral ℤ s) (q : ℚ) (he : s=q) :
    ∃ n : ℤ, s=(n:ℝ) := by
  have hh : IsIntegral ℤ (algebraMap ℚ ℝ q) := by rw [he] at hi;exact hi
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp hh)
  refine ⟨n,?_⟩
  rw [he,← hn]
  simp



lemma Opp.powers {x y : ℝ} (p : Opp x y) :
    x^2+y^2=253*level x+444 ∧ x^3+y^3=64358*level x+96330 := by
  have h := (level_eq x p.fx).2
  rw [← p.sum] at h ⊢
  constructor
  · linear_combination h-p.pair
  linear_combination (2*(x+y)+507)*h/2-3*(x+y)*p.pair/2

lemma trace_ok (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (hn : level (r 0) ≠ level (r 1)) : IntegralTrace (order r) := by
  rintro z ⟨hh,hi⟩
  have he : span4 r 1 := ⟨1,0,0,0,by simp⟩
  have hd : span4 r z := by simpa only [mul_one] using hh 1 he
  obtain ⟨a,b,c,d,h⟩ := hd
  have ht := (other_branch p.fx q.fx hn).1
  have h₁ : r 0+r 1+r 2+r 3=252 := by linear_combination p.sum+q.sum+ht
  have h₂ : r 0^2+r 1^2+r 2^2+r 3^2=253*252+888 := by
    linear_combination p.powers.1+q.powers.1+253*ht
  have h₃ : r 0^3+r 1^3+r 2^3+r 3^3=64358*252+192660 := by
    linear_combination p.powers.2+q.powers.2+64358*ht
  apply int_of_rat (IsIntegral.sum z (fun i _ => hi i))
    (4*a+252*b+(253*252+888)*c+(64358*252+192660)*d)
  rw [Fin.sum_univ_four,h,h,h,h]
  push_cast
  linear_combination (b:ℝ)*h₁+(c:ℝ)*h₂+(d:ℝ)*h₃



def other (r : Vec) := fun i => level (r i)-r i
def Xvec (r : Vec) := fun i => U (r i)
def Yvec (r : Vec) := fun i => W (r i)
def beta (r : Vec) (u v : ℤ) := fun i => (u:ℝ)-v*r i

lemma stable_div {r z : Vec} (h : z ∈ stable r) (n : ℕ) :
    (fun i => z i / (n:ℝ)) ∈ stable r := by
  have hm := (stable r).mul_mem h (stable_rat r (n:ℚ)⁻¹)
  simp only [Rat.cast_inv,Rat.cast_natCast] at hm
  simp only [div_eq_mul_inv]
  exact hm

lemma other_mem {r : Vec} (hr : ∀ i, f (r i)=0) : other r ∈ stable r := by
  let S := stable r
  have h := stable_root r hr
  have hh : (4*r^3-1010*r^2-1648*r+31560 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.mul_mem (by exact_mod_cast natCast_mem S 4) (S.pow_mem h 3))
      (S.mul_mem (by exact_mod_cast natCast_mem S 1010) (S.pow_mem h 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 1648) h))
      (by exact_mod_cast natCast_mem S 31560)
  have he := S.sub_mem (stable_div hh 127) h
  convert! he using 1

lemma vectors_mem {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0) :
    Xvec z ∈ order r ∧ Yvec z ∈ order r := by
  let S := stable r
  have hD : (2*z+1 : Vec) ∈ S :=
    S.add_mem (S.mul_mem (by exact_mod_cast natCast_mem S 2) hz) S.one_mem
  have hW : (-3107-5347*z-741*z^2+3*z^3 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.neg_mem (by exact_mod_cast natCast_mem S 3107))
      (S.mul_mem (by exact_mod_cast natCast_mem S 5347) hz))
      (S.mul_mem (by exact_mod_cast natCast_mem S 741) (S.pow_mem hz 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 3) (S.pow_mem hz 3))
  have hi (i : Fin 4) := map_integral (x:=z i) (hf i)
  refine ⟨⟨?_,fun i => (hi i).1.1⟩,⟨?_,fun i => (hi i).2.1⟩⟩
  · convert! S.pow_mem (stable_div (S.pow_mem hD 2) 127) 2 using 1
  convert! stable_div hW 1016 using 1

lemma of_inverse {S : Subring Vec} {x z : Vec} (hx : x ∈ S) (hz : z ∈ S)
    (he : ∀ i, x i*z i=1) : UnitAt S x := by
  have hh : x⁻¹=z := by
    ext i
    exact inv_eq_of_mul_eq_one_right (he i)
  exact ⟨hx,hh.symm ▸ hz,fun i => left_ne_zero_of_mul_eq_one (he i)⟩


lemma units {r : Vec} (hp : ∀ i, Opp (r i) (other r i)) :
    UnitAt (order r) (Xvec r) ∧ UnitAt (order r) (Yvec r) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := vectors_mem (stable_root r hr) hr
  have h' := vectors_mem (other_mem hr) (fun i => (hp i).fy)
  refine ⟨of_inverse h.1 h'.1 (fun i => (hp i).relative.1),
    of_inverse h.2 ((order r).neg_mem h'.2) ?_⟩
  intro i
  change W (r i) * -W (other r i)=1
  rw [mul_neg,(hp i).relative.2,neg_neg]

lemma unit_beta {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0)
    (u v : ℤ) (he : form u v=1) : UnitAt (order r) (beta z u v) := by
  let S := order r
  have hmem : z ∈ S := ⟨hz,fun i => int_root (hf i)⟩
  have hm : beta z u v ∈ S := S.sub_mem (intCast_mem S u) (S.mul_mem (intCast_mem S v) hmem)
  let b := beta z u v
  let w : Vec := ((4*u^3-756*u^2*v-1140*u*v^2+7684*v^3:ℤ):Vec)-
    ((6*u^2-756*u*v-570*v^2:ℤ):Vec)*b+((4*u-252*v:ℤ):Vec)*b^2-b^3
  have hw : w ∈ S := S.sub_mem (S.add_mem
    (S.sub_mem (intCast_mem _ _) (S.mul_mem (intCast_mem _ _) hm))
    (S.mul_mem (intCast_mem _ _) (S.pow_mem hm _))) (S.pow_mem hm _)
  apply of_inverse hm hw
  intro i
  have ht := hf i
  unfold f at ht
  unfold form at he
  simp only [w,b,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.intCast_apply,beta]
  push_cast
  linear_combination he-(v:ℝ)^4*ht

def quotient (r : Vec) (u v : ℤ) := beta r u v * (beta (other r) u v)⁻¹

lemma ratio_unit {r : Vec} (hp : ∀ i, Opp (r i) (other r i))
    (u v : ℤ) (he : form u v=1) :
    UnitAt (order r) (quotient r u v) ∧ ∀ i,
      log (quotient r u v i)=log ((u:ℝ)-v*r i)-log ((u:ℝ)-v*other r i) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := unit_beta (stable_root r hr) hr u v he
  have h' := unit_beta (other_mem hr) (fun i => (hp i).fy) u v he
  refine ⟨⟨(order r).mul_mem h.1 h'.2.1,?_,fun i =>
    mul_ne_zero (h.2.2 i) (inv_ne_zero (h'.2.2 i))⟩,?_⟩
  · unfold quotient
    rw [mul_inv,inv_inv]
    exact (order r).mul_mem h.2.1 h'.1
  intro i
  change log (beta r u v i * (beta (other r) u v i)⁻¹)=_
  rw [Real.log_mul (h.2.2 i) (inv_ne_zero (h'.2.2 i)),Real.log_inv,← sub_eq_add_neg]
  rfl


lemma paired (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3)) :
    (∀ i, Opp (r i) (other r i)) ∧
    other r 0=r 2 ∧ other r 1=r 3 ∧ other r 2=r 0 ∧ other r 3=r 1 := by
  have ha : other r 0=r 2 := by unfold other;linear_combination -p.sum
  have hb : other r 1=r 3 := by unfold other;linear_combination -q.sum
  have hc : other r 2=r 0 := by unfold other;linear_combination -p.swap.sum
  have hd : other r 3=r 1 := by unfold other;linear_combination -q.swap.sum
  refine ⟨?_,ha,hb,hc,hd⟩
  intro i
  fin_cases i
  · exact ha.symm ▸ p
  · exact hb.symm ▸ q
  · exact hc.symm ▸ p.swap
  exact hd.symm ▸ q.swap


def skew (x : Vec) : Prop := x 0+x 2=0 ∧ x 1+x 3=0

lemma opposite_logs {a b : ℝ} (h : a*b=1 ∨ a*b= -1) : log a+log b=0 := by
  have hn : a*b ≠ 0 := by rcases h with h|h <;> rw [h] <;> norm_num
  rw [← Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  rcases h with h|h <;> rw [h] <;> norm_num

lemma det_size {a b c d L R : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ R)
    (hc : |c| ≤ L) (hd : |d| ≤ R) :
    |a*b-c*d| ≤ 2*L*R := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hl := (abs_nonneg _).trans ha
  exact (add_le_add (mul_le_mul ha hb (abs_nonneg _) hl)
    (mul_le_mul hc hd (abs_nonneg _) hl)).trans_eq (by ring)

lemma grid_coordinates (x y b : Vec) (L : ℝ)
    (hx : skew x) (hy : skew y) (hb : skew b)
    (hu : ∀ i, |x i| ≤ 25) (hv : ∀ i, |y i| ≤ 25) (hw : ∀ i, |b i| ≤ 20*L)
    (hd : 1 ≤ |x 0*y 1-y 0*x 1|) :
    ∃ t : Fin 2 → ℝ, (∀ i, |t i| ≤ 1000*L) ∧
      ∀ i, b i=∑ j : Fin 2, t j*(![x,y] j i) := by
  let D := x 0*y 1-y 0*x 1
  have hn : D ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hd)
  let t := ![(b 0*y 1-b 1*y 0)/D,(b 1*x 0-b 0*x 1)/D]
  have hmag (p : ℝ) (h : |p| ≤ 2*(20*L)*25) : |p/D| ≤ 1000*L := by
    rw [abs_div]
    exact le_trans (div_le_self (abs_nonneg p) hd) (by linarith only [h])
  have ha : b 0=t 0*x 0+t 1*y 0 := by
    simp only [t,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    unfold D
    ring
  have ha' : b 1=t 0*x 1+t 1*y 1 := by
    simp only [t,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    unfold D
    ring
  refine ⟨t,?_,?_⟩
  · intro i
    fin_cases i
    · exact hmag _ (det_size (hw 0) (hv 1) (hw 1) (hv 0))
    exact hmag _ (det_size (hw 1) (hu 0) (hw 0) (hu 1))
  intro i
  rw [Fin.sum_univ_two]
  change b i=t 0*x i+t 1*y i
  fin_cases i
  · exact ha
  · exact ha'
  · change b 2=t 0*x 2+t 1*y 2
    linear_combination hb.1-ha-t 0*hx.1-t 1*hy.1
  change b 3=t 0*x 3+t 1*y 3
  linear_combination hb.2-ha'-t 0*hx.2-t 1*hy.2

lemma bounded_relation (S : Subring Vec) (hs : IntegralTrace S)
    (X Y b : Vec) (hX : UnitAt S X) (hY : UnitAt S Y) (hb : UnitAt S b)
    (h₁ : skew (fun i => log (X i))) (h₂ : skew (fun i => log (Y i)))
    (h₃ : skew (fun i => log (b i)))
    (hx : ∀ i, |log (X i)| ≤ 25) (hy : ∀ i, |log (Y i)| ≤ 25)
    (hd : 1 ≤ |log (X 0)*log (Y 1)-log (Y 0)*log (X 1)|)
    (L : ℝ) (hl : 1 ≤ L) (hm : ∀ i, |log (b i)| ≤ 20*L) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^12 ∧ ∃ m n : ℤ,
      |(m:ℝ)| ≤ 10^16*L ∧ |(n:ℝ)| ≤ 10^16*L ∧
      ∀ i, (h:ℝ)*log (b i)=(m:ℝ)*log (X i)+(n:ℝ)*log (Y i) := by
  obtain ⟨t,ht,he⟩ := grid_coordinates (fun i => log (X i)) (fun i => log (Y i))
    (fun i => log (b i)) L h₁ h₂ h₃ hx hy hm hd
  let w := ![X,Y]
  have hw (j : Fin 2) : UnitAt S (w j) := by fin_cases j; exact hX;exact hY
  have hw' (j : Fin 2) (i : Fin 4) : |log (w j i)| ≤ 25 := by fin_cases j;exact hx i;exact hy i
  have h (i : Fin 4) : log (b i)=∑ j, t j*log (w j i) := by
    simpa [Fin.sum_univ_two,w] using he i
  obtain ⟨k,hk,hkl,c,hc,hh⟩ := force_relation hs (by decide) (by decide) b w hb hw hw' t h
  have hbound (i : Fin 2) : |(c i:ℝ)| ≤ 10^16*L := by
    linarith only [hc i,ht i,hl]
  refine ⟨k,hk,hkl,c 0,c 1,hbound 0,hbound 1,?_⟩
  intro i
  simpa [w,Fin.sum_univ_two] using hh i


lemma small_gap {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hb : 2 ≤ |a-b|) : |v| ≤ |u-v*b| := by
  have h := abs_sub (u-v*b) (u-v*a)
  rw [show u-v*b-(u-v*a)=v*(a-b) by ring,abs_mul] at h
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg v)
  linarith only [h,hh,ha,hv]

lemma beta_upper {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hla : |a| ≤ 300) (hlb : |b| ≤ 300) :
    |u-v*b| ≤ |v|^2 := by
  have h := abs_add_le (u-v*a) (v*(a-b))
  rw [show u-v*a+v*(a-b)=u-v*b by ring,abs_mul] at h
  have ht := (abs_sub a b).trans (add_le_add hla hlb)
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
  nlinarith only [ha,h,hh,hv,sq_nonneg (|v|-1000)]


lemma close_factor {a b c d : ℝ} (hp : a*b*c*d=1) :
    |a| ≤ 1 ∨ |b| ≤ 1 ∨ |c| ≤ 1 ∨ |d| ≤ 1 := by
  by_contra! h
  have h₁ := one_lt_mul_of_lt_of_le h.1 h.2.1.le
  have hh := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h₁ h.2.2.1.le) h.2.2.2.le
  rw [← abs_mul,← abs_mul,← abs_mul,hp,abs_one] at hh
  exact lt_irrefl _ hh

lemma sizes {V : Vec} {L : ℝ} (hp : V 0*V 1*V 2*V 3=1)
    (h : ∀ i, log (V i) ≤ 2*L) (hl : 1 ≤ L) : ∀ i, |log (V i)| ≤ 10*L := by
  have hn := ne_zero_of_eq_one hp
  have h₁ := left_ne_zero_of_mul hn
  have h₂ := left_ne_zero_of_mul h₁
  have hs : log (V 0)+log (V 1)+log (V 2)+log (V 3)=0 := by
    rw [← Real.log_mul (left_ne_zero_of_mul h₂) (right_ne_zero_of_mul h₂),
      ← Real.log_mul h₂ (right_ne_zero_of_mul h₁),← Real.log_mul h₁ (right_ne_zero_of_mul hn),
      hp,Real.log_one]
  intro i
  have lo : -(10*L) ≤ log (V i) := by
    fin_cases i
    · change -(10*L) ≤ log (V 0)
      linarith only [hl,hs,h 1,h 2,h 3]
    · change -(10*L) ≤ log (V 1)
      linarith only [hl,hs,h 0,h 2,h 3]
    · change -(10*L) ≤ log (V 2)
      linarith only [hl,hs,h 0,h 1,h 3]
    change -(10*L) ≤ log (V 3)
    linarith only [hl,hs,h 0,h 1,h 2]
  exact abs_le.mpr ⟨lo,by linarith only [hl,h i]⟩

lemma log_diff {x y L : ℝ} (hx : |x| ≤ 10*L) (hy : |y| ≤ 10*L) : |x-y| ≤ 20*L :=
  (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))


lemma compare_point (u v : ℝ) {x y z t : ℝ}
    (hx : |u-v*x| ≤ 1) (hxy : 2 ≤ |x-y|) (hxz : 2 ≤ |x-z|) (hxt : 2 ≤ |x-t|)
    (hv : 10^500 < |v|) (hf : f x=0) (p : Opp y z) (hap : level y ≠ level x)
    (he : (u-v*x)*(u-v*y)*(u-v*z)*(u-v*t)=1)
    (hd : Separation (log (U y)) (log (W y)))
    {k : ℕ} (hk : 0 < k) (hl : k ≤ 10^12) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^16*log |v|) (hn : |(n:ℝ)| ≤ 10^16*log |v|)
    (hlin : (k:ℝ)*(log (u-v*y)-log (u-v*z))=(m:ℝ)*log (U y)+n*log (W y)) :
    False := by
  have hh := denom_large hv
  have hbp := small_gap hh hx hxy
  have hcp := small_gap hh hx hxz
  have htp := small_gap hh hx hxt
  have h₀ : |u-v*x| * |v|^2 ≤ 8 := by
    rw [sq]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hbp hcp (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    rw [← mul_assoc,← abs_mul,← abs_mul]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ |u-v*t| by linarith only [hh,htp])
      (abs_nonneg ((u-v*x)*(u-v*y)*(u-v*z)))
    rw [mul_one,← abs_mul,he,abs_one] at h
    exact h.trans (by norm_num)
  have hne := left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (ne_zero_of_eq_one he)))
  have hwide : 10^16*log |v| ≤ 10^28*log |v| := by
    linarith only [log_large_denom hv]
  exact cannot_approximate hd hv ((by norm_num : (1:ℝ) ≤ 2).trans hxy)
    ((by norm_num : (1:ℝ) ≤ 2).trans hxz) p.distinct hne h₀ (k:=4) (by decide) (by decide)
    hk hl (by simpa only [Nat.cast_ofNat] using cross_log hf p hap)
    m n (hm.trans hwide) (hn.trans hwide) hlin



lemma relation (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (ha : level (r 0) ≠ level (r 1)) (hg : ∀ i, Good (r i))
    (hd : 1 ≤ |log (U (r 0))*log (W (r 1))-log (W (r 0))*log (U (r 1))|)
    (u v : ℤ) (he : form u v=1) (hl : 1 ≤ log |(v:ℝ)|)
    (hb : ∀ i, |log (beta r u v i)| ≤ 10*log |(v:ℝ)|) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 10^12 ∧ ∃ m n : ℤ,
      |(m:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧ |(n:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧
      (k:ℝ)*(log (beta r u v 0)-log (beta r u v 2))=(m:ℝ)*log (U (r 0))+n*log (W (r 0)) ∧
      (k:ℝ)*(log (beta r u v 1)-log (beta r u v 3))=(m:ℝ)*log (U (r 1))+n*log (W (r 1)) := by
  obtain ⟨hp,h₀,h₁,h₂,h₃⟩ := paired r p q
  obtain ⟨hX,hY⟩ := units hp
  obtain ⟨hV,hh⟩ := ratio_unit hp u v he
  let Z := quotient r u v
  have h0 : log (Z 0)=log (beta r u v 0)-log (beta r u v 2) := by
    simp only [Z,hh,h₀,beta]
  have h1 : log (Z 1)=log (beta r u v 1)-log (beta r u v 3) := by
    simp only [Z,hh,h₁,beta]
  have h2 : log (Z 2)=log (beta r u v 2)-log (beta r u v 0) := by
    simp only [Z,hh,h₂,beta]
  have h3 : log (Z 3)=log (beta r u v 3)-log (beta r u v 1) := by
    simp only [Z,hh,h₃,beta]
  have hx : skew (fun i => log (Xvec r i)) :=
    ⟨opposite_logs (.inl p.relative.1),opposite_logs (.inl q.relative.1)⟩
  have hy : skew (fun i => log (Yvec r i)) :=
    ⟨opposite_logs (.inr p.relative.2),opposite_logs (.inr q.relative.2)⟩
  have hz : skew (fun i => log (Z i)) := by
    exact ⟨show log (Z 0)+log (Z 2)=0 by rw [h0,h2];ring,
      show log (Z 1)+log (Z 3)=0 by rw [h1,h3];ring⟩
  have hmag (i : Fin 4) : |log (Z i)| ≤ 20*log |(v:ℝ)| := by
    fin_cases i
    · exact h0.symm ▸ log_diff (hb 0) (hb 2)
    · exact h1.symm ▸ log_diff (hb 1) (hb 3)
    · exact h2.symm ▸ log_diff (hb 2) (hb 0)
    exact h3.symm ▸ log_diff (hb 3) (hb 1)
  obtain ⟨k,hk,hk',m,n,hm,hn,hlin⟩ := bounded_relation (order r) (trace_ok r p q ha)
    (Xvec r) (Yvec r) Z hX hY hV hx hy hz (fun i => (hg i).1)
    (fun i => (hg i).2.1) hd _ hl hmag
  refine ⟨k,hk,hk',m,n,hm,hn,?_,?_⟩
  · rw [← h0];exact hlin 0
  rw [← h1];exact hlin 1


set_option maxHeartbeats 1700000 in
theorem no_point (u v : ℤ) (hv : 10^500 < |v|)
    (hu : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) : False := by
  obtain ⟨a,b,c,d,h⟩ := quartet
  let r : Vec := ![a,b,c,d]
  have hr (i : Fin 4) : f (r i)=0 := by
    fin_cases i;exact h.p.fx;exact h.q.fx;exact h.p.fy;exact h.q.fy
  have hg (i : Fin 4) : Good (r i) := by
    fin_cases i;exact h.ga;exact h.gb;exact h.gc;exact h.gd
  let V := beta r u v
  let Q := |(v:ℝ)|
  have hq : 10^500 < Q := by
    have h' : ((10^500:ℤ):ℝ) < ((|v|:ℤ):ℝ) := Int.cast_lt.mpr hv
    rw [Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at h'
    exact h'
  have hl := log_large_denom hq
  have hq' := denom_large hq
  have hf : form u v=1 := by unfold form;exact_mod_cast hu
  have hp : V 0*V 1*V 2*V 3=1 := (factor_four h.p h.q h.apart u v).trans hf
  have hh := close_factor hp
  obtain ⟨t,h₀,h₁⟩ : ∃ t : ℝ, |t| ≤ 300 ∧ |(u:ℝ)-v*t| ≤ 1 := by
    rcases hh with hh|hh|hh|hh
    · exact ⟨a,h.ba,hh⟩
    · exact ⟨b,h.bb,hh⟩
    · exact ⟨c,h.bc,hh⟩
    exact ⟨d,h.bd,hh⟩
  have hV := unit_beta (stable_root r hr) hr u v hf
  have hub (i : Fin 4) : log (V i) ≤ 2*log Q := by
    have hroot : |r i| ≤ 300 := by fin_cases i;exact h.ba;exact h.bb;exact h.bc;exact h.bd
    have he : |V i| ≤ Q^2 := beta_upper hq' h₁ h₀ hroot
    have ht := Real.log_le_log (abs_pos.mpr (hV.2.2 i)) he
    rw [Real.log_abs,Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact ht
  obtain ⟨k,hk,hk',m,n,hm,hn,ha,hb⟩ :=
    relation r h.p h.q h.apart hg h.det u v hf hl (sizes hp hub hl)
  have flip {x y : ℝ} (he : 2 ≤ |x-y|) : 2 ≤ |y-x| := by rw [abs_sub_comm];exact he
  rcases hh with hh|hh|hh|hh
  · have he : V 0*V 1*V 3*V 2=1 := by linear_combination hp
    exact compare_point u v (x:=a) (y:=b) (z:=d) (t:=c) hh h.ab h.ad h.ac
      hq h.p.fx h.q h.apart.symm he h.second hk hk' m n hm hn hb
  · have he : V 1*V 0*V 2*V 3=1 := by linear_combination hp
    exact compare_point u v (x:=b) (y:=a) (z:=c) (t:=d) hh (flip h.ab) h.bcGap h.bdGap
      hq h.q.fx h.p h.apart he h.first hk hk' m n hm hn ha
  · have he : V 2*V 1*V 3*V 0=1 := by linear_combination hp
    exact compare_point u v (x:=c) (y:=b) (z:=d) (t:=a) hh (flip h.bcGap) h.cd (flip h.ac)
      hq h.p.fy h.q (by rw [← h.p.same];exact h.apart.symm) he h.second hk hk' m n hm hn hb
  have he : V 3*V 0*V 2*V 1=1 := by linear_combination hp
  exact compare_point u v (x:=d) (y:=a) (z:=c) (t:=b) hh (flip h.ad) (flip h.cd) (flip h.bdGap)
    hq h.q.fy h.p (by rw [← h.q.same];exact h.apart) he h.first hk hk' m n hm hn ha


end Quartic

/-!
# Finite denominator certificates for integral binary quartics

For x,y positive integers one weighted denominator is r*x+s*y.
A positive-coefficient test excludes x ≤ k*y. The coordinates at
the next step are y and x-k*y. Only the list of k's is provided.
-/
namespace QuarticCones

def form (a b c d e x y : ℤ) := a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4

def clear (a b c d e : ℤ) : Bool :=
  decide ((2 ≤ a ∧ 8 ≤ b ∧ 12 ≤ c ∧ 8 ≤ d ∧ 2 ≤ e) ∨
          (a ≤ -2 ∧ b ≤ -8 ∧ c ≤ -12 ∧ d ≤ -8 ∧ e ≤ -2))

lemma large {a b c d e x y : ℤ} (ha : 2 ≤ a) (hb : 8 ≤ b)
    (hc : 12 ≤ c) (hd : 8 ≤ d) (he : 2 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x+y)^4 ≤ form a b c d e x y := by
  have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^4)
  have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^3*y)
  have h₃ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x^2*y^2)
  have h₄ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x*y^3)
  have h₅ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ y^4)
  unfold form
  linear_combination h₁+h₂+h₃+h₄+h₅

lemma clear_sound {a b c d e x y : ℤ} (h : clear a b c d e = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*(x+y)^4 ≤ |form a b c d e x y| := by
  simp only [clear,decide_eq_true_eq] at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩|⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact (large h₁ h₂ h₃ h₄ h₅ hx hy).trans (le_abs_self _)
  have hh := large (a:= -a) (b:= -b) (c:= -c) (d:= -d) (e:= -e)
    (by omega) (by omega) (by omega) (by omega) (by omega) hx hy
  rw [show form (-a) (-b) (-c) (-d) (-e) x y = -form a b c d e x y by unfold form;ring] at hh
  exact hh.trans (neg_le_abs _)

lemma cut {a b c d e k x y : ℤ}
    (hok : clear (form a b c d e k 1) (b*k^3+2*c*k^2+3*d*k+4*e)
      (c*k^2+3*d*k+6*e) (d*k+4*e) e = true)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e x y| = 1) :
    k*y < x := by
  by_contra! h
  have hk : 0 < k := pos_of_mul_pos_left (hx.trans_le h) hy.le
  have h₁ := clear_sound hok hx.le (sub_nonneg.mpr h)
  have hid : form (form a b c d e k 1) (b*k^3+2*c*k^2+3*d*k+4*e)
      (c*k^2+3*d*k+6*e) (d*k+4*e) e x (k*y-x) =
      k^4*form a b c d e x y := by unfold form;ring
  rw [hid,abs_mul,he,mul_one,abs_of_pos (by positivity : 0 < k^4),
      show x+(k*y-x)=k*y by ring,mul_pow] at h₁
  have h₂ := one_le_pow₀ (by omega : 1 ≤ y) (n:=4)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ k^4),
    show 0 < k^4 by positivity]

def check (N : ℤ) : List ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,_,_,_,_,r,s => decide (N < r+s)
  | k::ks,a,b,c,d,e,r,s =>
    let q := (k:ℤ)
    let A := form a b c d e q 1
    clear A (b*q^3+2*c*q^2+3*d*q+4*e) (c*q^2+3*d*q+6*e) (d*q+4*e) e &&
      check N ks A (4*a*q^3+3*b*q^2+2*c*q+d) (6*a*q^2+3*b*q+c) (4*a*q+b) a (r*q+s) r

lemma check_sound {N a b c d e r s x y : ℤ} {ks : List ℕ}
    (h : check N ks a b c d e r s = true) (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e x y| = 1) :
    N < r*x+s*y := by
  induction ks generalizing a b c d e r s x y with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    have h₁ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) hr.le
    have h₂ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ y) hs.le
    linarith only [h,h₁,h₂]
  | cons k ks ih =>
    simp only [check,Bool.and_eq_true] at h
    have hz := sub_pos.mpr (cut h.1 hx hy he)
    have h₁ := ih h.2 (by positivity) hr hy hz (by
      rw [show form (form a b c d e k 1) (4*a*(k:ℤ)^3+3*b*(k:ℤ)^2+2*c*k+d)
        (6*a*(k:ℤ)^2+3*b*k+c) (4*a*k+b) a y (x-(k:ℤ)*y) =
          form a b c d e x y by unfold form;ring]
      exact he)
    linarith only [h₁]


def pathA : List ℕ := [
    0,1,1,1,3,3,3,16,4,1,2,17,4,1,4,1,1,2,9,2,4,1,4,3,31,3,6,23,1,1,1,1,1,
    1,6,2,4,1,6,1,4,5,5,1,1,1,1,1,1,10,3,2,1,3,1,1,2,8,11,1,3,1,1,1,6,2,
    51,1,1,109,1,2,1,1,2,1,1,8,1,2,1,1,4,1,1,9,4,1,56,1,2,2,2,2,1,3,21,47,2,
    1,3,2,36,1,1,7,1,3,45,1,2,2,1,1,1,2,1,1,2,2,9,5,3,1,3,11,3,1,1,1,478,1,
    9,1,3,4,1,1,4,1,1,1,1,3,1,8,2,3,16,251,3,2,1,5,1,2,3,6,4,11,1,11,3,7,1,
    19,2,4,1,19,1,88,13,12,1,4,74,1,3,10,2,1,1,4,2,1,2,3,7,11,1,2,10,1,1,2,1,10,
    1,1,1,3,8,3,3,16,3,3,3,2,1,1,1,1,1,1,2,5,12,1,1,17,1,1,34548,2,358,4,1,2,1,
    3,1,3,17,7,3,3,10,1,1254,2,1,1,1,2,1,2,1,12,1,1,1,5,1,14,2,1,2,1,31,4,4,1,
    1,3,1,1,1,1,4,1,13,4,7,14,2,1,13,1,2,1,1,1,1,4,2,1,2,2,3,1,1,3,1,2,1,
    1,1,5,1,1,1,1,1,7,1,1,1,2,4,5,2,4,17,1,1,1,6,1,4,2,3,14,1,9,2,1,13,5,
    7,2,13,1,8,2,12,1,1,5,3,3,3,1,6,4,3,1,11,7,10,2,1,4,1,6,33,1,55,7,3,1,3,
    3,1,6,1,1,30,7,1,12,2,1,43,1,1,3,1,1,1,1,2,1,2,1,1,3,11,1,1,1,1,1,1,2,
    2,1,2,1,1,2,7,1,2,2,5,1,2,18,1,1,3,1,4,1,2,1,4,2,3,1,5,1,3,3,12,1,4,
    1,4,2,1,1,2,5,1,13,1,3,2,3,1,1,1,1,1,1,89,1,12,4,1,1,1,11,2,1,2,9,2,4,
    4,13,1,1,1,1,4,1,1,9,1,83,7,15,1,1,40,7,1,163,8,4,2,24,1,364,1,1,1,2,126,1,1,
    1,2,2,2,1,1,12,5,1,5,2,1,1,1,1,1,2,1,10,2,69,7,12,1,2,4,1,6,2,1,4,4,1,
    3,1,1,1,2,2,1,2,33,2,3,1,2,1,5,6,2,5,3,6,5,1,5,10,15,1,6,2,1,1,2,1,3,
    1,4,1,1,3,3,1,2,7,2,6,3,7,2,1,1,1,1,1,11,11,1,8,1,57,1,1,5,1,2,6,1,37,
    1,19,1,8,1,2,1,1,1,3,3,11,2,6,6,1,16,2,2,7,1,2,5,3,4,361,1,2,1,3,2,85,1,
    1,3,2,15,1,2,11,20,1,3,3,2,1,1,1,54,1,1,5,1,1,3,1,58,2,10,5,5,1,4,1,1,1,
    4,1,16,3,2,1,2,1,2,3,4,1,1,11,1,2,6,1,1,1,2,10,1,9,2,4,1,12,2,7,3,8,4,
    1,2,2,11,1,3,1,5,1,8,1,2,3,6,1,4,3,2,1,5,2,10,10,5,1,4,1,1,2,2,4,4,1,
    1,3,1,10,1,4,1,1,2,15,1,7,1,19,1,97,4,129,3,1,1,2,1,1,4,4,5,2,2,149,1,2,1,
    8,1,18,3,1,1,1,2,1,2,1,1,5,2,1,11,11,6,1,3,5,15,1,28,9,1,1,2,3,1,1,26,17,
    1,3,3,5,2,12,1,1,1,10,1,2,1,37,2,2,2,8,6,1,1,1,1,5,40,1,63,1,1,1,9,1,2,
    1,1,40,2,16,1,1,1,7,1,1,36,1,3,1,66,1,22,1,5,2,2,1,1,1,2,1,3,4,1,38,1,35,
    3,1,2,1,6,1,8,2,3,3,1,21,2,5,4,2,1,14,62,1,7,1,1,1,1,6,1,4,1,3,9,1,13,
    4,6,1,1,1,3,4,2,5,1,7,1,7,5,1,8,1,2,5,2,1,10,2,1,3,1,1,1,27,4,14,2,1,
    2,1,7,1,2,3,8,13,9,1,1,3,3,377,2,1,1,3,1,9,6,2,4,2,1,1,3,8,2,1,1,2,4,
    1,1,1,1,8,1,1,1,2,1,5,6,3,2,4,2,1,1,2,1,69,1,12]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathA_path : check (10^500) pathA 12080 25568 9240 (-10184) (-5935) 1 1 = true := by decide +kernel

def pathB : List ℕ := [
    1,1,1,1,50,2,2,7,1,19,1,1,413,2,3,1,4,1,12,3,1,1,1,1,6,40,9,1,2,5,3,1,2,
    101,1,1,14,1,2,1,1,1,2,1,2,1,4,2,243,1,2,1,1,9,1,1,7,1,3,1,1,1,1,3,2,17,
    5,1,9,1,2,75,1,2,1,15,14,10,1,2,1,3,5,6,1,1,2,2,1,3,2,2,1,1,1,6,1,3,2,
    1,3,3,1,1,2,127,3,1,1,3,4,4,2,3,1,1,6,1,7,1,3,1,1,1,2,1,13,1,2,11,1,4,
    1,3,2,3,1,1,2,1,1,42,1,6,3,6,1,81,2,3,4,2,1,1,1,3,4,4,1,7,2,7,2,7,1,
    1,3,6,3,36,29,7,4,3,1,2,3,2,1,20,3,1,8,2,1,6,1,1,6,1,1,2,1,2,1,2,3,9,
    3,63,1,1,2,1,8,2,8,1,1,2,6,1,1,1,7,1,2,1,2,1,1,104,2,1,1,1,4,1,1,7,3,
    11,1,2,32,3,1,2,1,2,9,1,1,1,1,6,4,1,9,1,6,29,1,1,1,2,10,16,2,6,1,1,6,3,
    6,1,2,8,11,12,7,2,1,1,3,1,3,3,1,1,4,2,1,1,33,1,32,2,7,1,1,13,2,11,3,1,1,
    4,2,336,1,15,1,2,1,3,7,1,3,10,4,1,2,5,11,2,1,1,2,1,8,40,2,1,771,1,1,4,4,8,
    1,2,5,2,2,1,1,1,2,1,1,1,2,1,3,1,1,1,1,1,1,55,1,5,71,30,1,6,1,1,3,5,90,
    1,7,1,6,2,9,1,1,1,25,4,5,2,2,2,3,2,1,1,1,1,9,1,2,1,371,1,52,3,6,1,2,2,
    25,1,132,1,2,4,1,4,1,1,1,8,16,1,3,1,5,3,1,6,8,4,31,2,2,2,11,4,4,1,1,4,1,
    4,1,1,2,3,1,2,2,1,13,1,1,2,8010,2,3,1,3,3,1,2,3,2,2,116,14,1,1,29,1,6,1,1,
    15,1,1,3,1,2,3,1,2,8,1,3,2,8,1,1,11,1,31,3,1,2,1,2,3,1,1,2,5,1,3,1,5,
    1,8,20,5,1,1,2,4,7,1,5,107,5,5,3,1,6,1,162,1,45,1,1,1,1,5,1,1,59,3,1,5,3,
    2,2,6,25,1,1,1,2,6,2,1,10,2,2,2,1,2,2,2,1,1,1,12,31,12,2,1,1,1,4,2,1,1,
    1,1,12,13,1,3,2,1,3,2,8,1,1,6,1,1,8,10,1,2,120,41,18,1,3,4,1,2,112,1,20,7,1,
    1,3,1,1,4,3,1,7,8,1,4,1,1,74,1,2,3,2,3,7,1,2,9,37,2,12,6,2,1,1,9,1,3,
    8,2,1,1,78,4,1,1,4,1,5,1,5,7,2,4,1,2,11,54,1,1,7,2,1,3,5,2,7,14,1,2,1,
    10,1,1,2,13,1,6,1,1,3,1,3,9,3,1,7,3,3,1,1,1,4,2,2,13,4,3,1,1,11,1,1,10,
    4,11,6,1,1,2,1,173,17,1,9,1,1,103,3,7,1,4,1,3,1,1,1,28,11,1,7,6,6,1,6,1,2,
    2,2,8,2,2,4,5,2,1,1,6,4,5,475,1,21,1,1,11,2,2,7,2,9,27,1,1,2,1,1,1,2,6,
    2,1,3,1,1,1,1,2,2,1,5,4,1,2,2,5,2,1,2,1,1,19,1,1,15,3,9,7,1,5,4,1,1,
    1,4,1,13,1,1,1,2,6,1,2,11,1,11,3,7,1,1,2,3,3,1,1,1,5,1,1,3,3,21,1,2,2,
    24,2,1,5,1,3,1,6,1,2,6,10,1,31,21,1,6,4,1,1,11,2,4,1,1,1,20,1,1,1,7,1,1,
    3,1,1,4,1,2,1,3,1,1,4,13,1,52,5,9,1,1,2,4,2,2,2,3,1,1,3,1,1,5,1,1,6,
    1,1,3,1,1,9,1,3,1,4,1,1,2,1,1,2,1,7,2,1,2,1,4,2,1,3,19,1,1,55,2,21,2,
    3,1,1,1,3,3,1,165,1,1,1,1,6,27,2,15,1,24,1,2,3,2,1,9,6,2,9,2,1,1,9,1,1,
    17,3,1,1,2,4,20,2,4,2,7,1,2,1,2,1,3]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathB_path : check (10^500) pathB (-3040) (-4096) 6144 12160 4961 1 1 = true := by decide +kernel

def pathC : List ℕ := [
    0,8,6,1,1,1,1,3,5,1,2,21,3,1,1,3,1,15,4,1,652,1,7,1,7,1,5,9,1,1,6,1,5,
    1,6,7,2,19,6,6,1,3,3,2,1,4,1,1,2,9,4,1,1,4,6,1,1,1,4,2,2,1,33,3,4,3,
    1,1,2,1,1,3,13,1,1,2,2,6,3,2,12,3,4,1,16,2,2,15,2,1,3,1,1,24,2,1,2,3,2,
    10,1,43,2,11,5,1,3,3,1,47,11,132,1,4,12,1,2,1,3,32,1,1,49,2,1,12,1,4,1,2,170,1,
    1,7,1,1,10,3,15,1,26,2,1,1,1,1,4,1,42,2,1,6,28,1,2,10,6,1,2,1,8,1,8,1,38,
    1,2,12,1,123,1,1,2,2,3,1,2,1,5,1,3,2,1,8,3,1,6,2,8,1,1,17,6,16,1,1,2,1,
    9,1,2,2,1,1,3,1,9,70,12,1,1,1,1,1,1,4,271,1,4,1,1,1,4,3,2,1,1,18,18,4,3,
    2,1,14,1,2,12,5,3,2,9,2,4,1,2,4,1,38,3,1,9,2,1,1,462,16,1,1,4,1,1,1,10,2,
    6,1,3,5,2,2,3,1,1,45,1,5,2,2,7,2,2,7,1,1,1,3,7,1,2,2,1,1,70,3,6,1,5,
    1,1,2,87,4,1,44,1,6,1,1,2,1,2,4,2,2,2,2,1,4,3,3,1,1,1,1,1,1,1,38,2,2,
    3,1,2,7,1,2,13,1,1,4,1,1,4,13,7,1,1,6,1,1,4,1,1,27,2,14,1,1,1,4,1,1,1,
    241,4,1,1,1,3,4,3,2,1,1,12,20,2,17,12,4,9,1,2,1,1,2,1,10,5,2,1,10,1,1,2,2,
    3,16,7,2,20,1,2,3,53,1,4,2,3,3,1,1,1,1,1,11,2,1,4,9,1,5,5,20,1,1,18,2,1,
    11,1,2,1,2,1,1,1,1,1,1,1,2,545,3,243,1,2,1,1,24,7,7,9,1,3,2,1,1,3,2,1,1,
    2,1,1,25,4,2,20,1,15,2,1,4,2,3,4,7,5,4,3,1,7,10,1,2,2,1,1,1,7,2,1,1,3,
    1,1,7,1,14,2,1,4,1,3,1,12,2,5,1,1,1,1,3,1,1,83,2,3,1,6,1,2,1,2,2,3,1,
    1,1,4,1,6,3,1,1,1,4,2,1,6,1,3,1,2,33,4,7,2,5,1,1,24,5,1,2,1,2,1,7,1,
    5,1,2,2,3,1,13,2,1,1,3,1,1,1,6,3,7,1,84,79,1,1,7,1,1,5,1,1,4,6,2,14,5,
    1,1,22,2,1,32,7,2,1,1,1,3,4,13,1,1,1,1,1,2,4,2,2,1,1,1,1,2,1,6,1,2,1,
    4,10,3,1,18,2,1,2,1,33,3,1,1,50,1,3,1,4,1,4,1,2,1,1,8,2,13,6,1,3,4,1,20,
    1,3,67,1,1,2,1,3,9,1,12,1,22,1,1,2,5,3,2,2,2,1,2,16,2,1,1,1,3,2,8,1,4,
    1,1,1,2,1,2,1,3,4,13,1,7,1,5,106,1,1,66,2,1,4,3,1,2,11,43,27,1,1,1,3,10,1,
    38,1,2,6,1,1,3,2,1,2,1,70,1,1,4,2,1,3,3,1,1,1,1,11,6,1,1,3,1,13,5,1231,2,
    2,3,6,18,6,1,1,1,10,5,1,3,6,2,33,3,2,6,1,2,2,1,4,1,28,31,1,3,1,4,14,4,2,
    44,10,1,2,1,1,1,1,1,9,4,2,1,3,1,1,1,2,3,2,1,5,1,3,13,4,1,1,6,2,2,1,1,
    8,33,1,8,1,5,2,2,14,3,4,29,2,2,1,1,1,5,23,2,2,5,1,1,1,28,1,1,5,1,1,1,1,
    1,2,1,1,1,57,1,96,1,1,2,2,2,1,1,9,15,8,2,1,5,5,1,2,1,16,1,56,3,16,2,2,1,
    1,3,2,1,1,10,2,3,5,1,3,1,1,7,1,4,1,1,7,187,7,1,5,1,22,2,190,2,63,55,53,5,2,
    1,3,2,3,1,1,1,1,3,4,1,4,5,4,3,1,2,1,1,1,1,1,1,2,2,1,52,4,6,14,4,3,1,
    2,3,2,5,4,11,8,3]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathC_path : check (10^500) pathC 10705 34104 34584 9440 (-1744) 1 1 = true := by decide +kernel

def pathD : List ℕ := [
    7,12,51,3,1,8,3,6,1,7,1,3,1,38,2,4,1,1,1,8,3,24,2,1,1,1,4,20,5,1,4,39,1,
    5,3,6,3,3,12,2,446,1,1,1,90,2,1,3,2,1,6,1,1,1,3,2,12,2,6,1,1,1,15,1,3,3,
    4,1,5,4,6,55,4,1,2,1,6,1,99,130,1,3,11,9,1,5,8,1,1,2,3,3,1,1,1,1,1,1,7,
    2,3,3,1,16,9,3,2,3,2,2,3,1,1,1,4,2,2,1,1,10,1,9,148,1,1,3,1,2,3,3,8,1,
    1,1,5,3,2,2,1,2,1,5,3,12,1,14,1,3,1,3,1,2,3,1,142,2,1,2,4,4,5,1,1,1,10,
    1,2,1,1,3,1,1,1,1,1,1,9,1,3,2,2,1,3,1,1,23,1,2,15,3,1,3,3,1,4,2,2,2,
    1,1,4,1,3,14,1,12,1,3,1,202,5,3,1,3,49,1,1,1,1,8,1,12,2,5,1,1,2,1,1,19,1,
    160,20,1,2,1,1,2,21,1,1,1,1,1,4,10,6,12,1,4,2,1,7,4,7,9,5,19,4,1,2,39,9,1,
    12,1,6,3,4,1,2,1,1,1,2,15,6,3,1,1,2,2,3,1,2,1,6,1,15,4,5,1,2,1,1,4,11,
    1,2,1,5,3,18,1,1,3,3,16,19,1,5,7,1,2,18,1,5,2,10,1,7,3,2,5,1,2,1,8,37,2,
    2,10,4,1,1,1,1,1,2,1,1,7,4,7,68,1,1,1,2,1,1,1,1,3,1,1,1,53,1,2,10,2,62,
    8,2,7,1,2,5,5,1,2,2,1,1,2,1,1,8,17,1,30,1,1,1,36,1,4,4,57,2,1,1,2,2,3,
    1,2,1,14,2,1,3,1,1065,2,376,1,3,1,7,686,1,24,1,3,4,16,1,1,62,1,1,3,2,126,1,14,6,
    4,10,37,17,1,2,1,2,1,1,1,1,31,2,6,2,4,2,61,7,1,1,1,8,1,10,1,1,5,7,1,61,1,
    2,2,1,1,7,1,1,4,2,1,1,3,2,1,5,1,1,8,2,2,5,660,6,1,1,11,3,1,2,2,1,2,3,
    1,1,1,3,1,3,21,18,1,1,6,2,1,1,4,1,1,3,11,5,1,15,3,1,1,1,48,1,7,2,4,2,17,
    1,1,2,1,4,1,12,1,4,1,2,4,2,2,1,173,1,3,1,8,3,7,1,2,1,56,1,1,3,2,4,1,28,
    5,1,1,11,4,3,14,4,2,4,140,2,1,4,1,1,14,1,4,43,13,2,13,1,6,1,10,2,1,1,1,2,8,
    3,3,1,3,5,40,1,13,4,25,2,1,5,1,6,1,4,2,1,7,1,4,1,1,1,1,4,6,2,1,2,2,1,
    12,17,3,1,2,8,4,1,14,1,2,1,85,4,3,2,3,4,9,1,58,3,2,1,1,4,2,3,1,1,2,2,13,
    2,5,2,5,1,1,1,6,1,9,1,1,1,1,3,2,3,2,7,4,1,7,1,10,10,3,1,3,1,4,5,1,1,
    1,2,3,1,1,10,1,5,1,61,3,2,3,1,3,90,3,1,9,3,19,2,15,1,2,13,1,6,1,2,3,2,2,
    32,4,39,1,16,5,1,1,1,20,1,4,20,7,2,25,1,1,1,4,1,1,1,6,1,1,1,6,6,2,5,4,1,
    2,1,12,13,2,1,3,2,1,14,13,17,2,2,1,6,5,1,1,3,3,1,1,1,6,2,1,9,2,1,1,6,1,
    421,1,5,1,1,1,1,1,1,1,2,1,7,11,1,8,1,1,1,21,1,5,1,4,4,1,1,1,4,2,1,1,2,
    5,1,1,1,5,1,1,7,360,6,457,8,1,1,2,1,7,12,3,1,1,1,1,3,1,3,1,49,3,109,515,1,1,
    2,2,4,2,14,1,63,1,2,4,1,4,1,5,1,31,12,1,11,1,2,5,2,1,1,3,3,10,3,1,1,25,1,
    1,2,3,3,13,1,3,1,1,4,1,1,1,1,2,3,8,223,1,3,1,1,1,2,22,3,2,1,16,1,5,4,1,
    11,2,36,1,2,3,9,1]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathD_path : check (10^500) pathD (-2043295) 8319104 37411584 41693440 14644256 1 1 = true := by decide +kernel

def F (u v : ℤ) := form 1 (-252) (-570) 7684 4961 u v

def band (i : ℤ) : Bool :=
  let a := F i 1
  let b := 4*i^3-756*i^2-1140*i+7684
  let c := 6*i^2-756*i-570
  let d := 4*i-252
  clear a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1)

set_option maxHeartbeats 1200000 in
lemma band_sound (i x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : band i=true) :
    2*(x+y)^4 ≤ |F (i*(x+y)+y) (x+y)| := by
  let a := F i 1
  let b := 4*i^3-756*i^2-1140*i+7684
  let c := 6*i^2-756*i-570
  let d := 4*i-252
  have he : F (i*(x+y)+y) (x+y)=
      form a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1) x y := by
    unfold a b c d F form
    ring
  rw [he]
  exact clear_sound h hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma bands : ∀ j : Fin 270, let i := (j.val:ℤ)-10
    i = -7 ∨ i = -1 ∨ i = 4 ∨ i = 254 ∨ band i=true := by decide +kernel

lemma between (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    -10*v ≤ u ∧ u < 260*v := by
  have hv4 := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  constructor
  · by_contra! h
    let x := -10*v-u
    have hx : 0 < x := by unfold x;omega
    have hi : F u v = x^4+292*x^3*v+7590*x^2*v^2+60516*x*v^3+133121*v^4 := by
      unfold x F form;ring
    rw [hi] at he
    have hp : 0 ≤ x^4+292*x^3*v+7590*x^2*v^2+60516*x*v^3 := by positivity
    linarith only [hv4,he,hp]
  by_contra! h
  let x := u-260*v
  have hx : 0 ≤ x := by unfold x;omega
  have hi : F u v = x^4+788*x^3*v+208470*x^2*v^2+18909684*x*v^3+104078801*v^4 := by
    unfold x F form;ring
  rw [hi] at he
  have hp : 0 ≤ x^4+788*x^3*v+208470*x^2*v^2+18909684*x*v^3 := by positivity
  linarith only [hv4,he,hp]

lemma chart (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    ∃ i x y : ℤ, 0 < x ∧ 0 ≤ y ∧ v=x+y ∧ u=i*(x+y)+y ∧
      (i= -7 ∨ i= -1 ∨ i=4 ∨ i=254) := by
  let i := u/v
  let y := u%v
  let x := v-y
  have hy : 0 ≤ y := Int.emod_nonneg _ hv.ne'
  have hx : 0 < x := sub_pos.mpr (Int.emod_lt_of_pos _ hv)
  have hv' : v=x+y := by unfold x;ring
  have hu : u=i*v+y := by
    unfold i y
    rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  have h := between u v hv he
  have h1 : -10 ≤ i := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right (show i ≤ -11 by omega) hv.le
    omega
  have h2 : i < 260 := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right ht hv.le
    omega
  have h3 := bands ⟨(i+10).toNat,by omega⟩
  dsimp only at h3
  rw [show (((i+10).toNat:ℕ):ℤ)-10=i by omega] at h3
  refine ⟨i,x,y,hx,hy,hv',by rwa [← hv'],?_⟩
  rcases h3 with h3|h3|h3|h3|h3
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr h3))
  have hh := band_sound i x y hx.le hy h3
  rw [← hv',← hu,he,abs_one] at hh
  have := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  omega

lemma start {a b c d e x y : ℤ} {ks : List ℕ}
    (h : check (10^500) ks a b c d e 1 1=true) (ha : 2 ≤ |a|)
    (hx : 0 < x) (hy : 0 ≤ y) (he : form a b c d e x y=1) :
    10^500 < x+y := by
  by_cases h0 : y=0
  · subst y
    simp [form] at he
    have hh := mul_le_mul ha (one_le_pow₀ (show 1 ≤ x by omega) (n:=4))
      (by decide : (0:ℤ) ≤ 1) (abs_nonneg _)
    rw [← abs_of_pos (by positivity : 0 < x^4),← abs_mul,he,abs_one] at hh
    omega
  have := check_sound h (by decide) (by decide) hx (by omega : 0 < y) (by rw [he,abs_one])
  rwa [one_mul,one_mul] at this


theorem positive_denominator (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    10^500 < v := by
  obtain ⟨i,x,y,hx,hy,hv',hu,hi⟩ := chart u v hv he
  rw [hv']
  rw [hv',hu] at he
  rcases hi with rfl|rfl|rfl|rfl
  · apply start pathA_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathB_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathC_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  apply start pathD_path (by decide) hx hy
  refine Eq.trans ?_ he
  unfold F form
  ring

theorem denominator (u v : ℤ)
    (he : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1)
    (hb : |v| ≤ 10^500) : v=0 := by
  rcases lt_trichotomy 0 v with hv|hv|hv
  · rw [abs_of_pos hv] at hb
    exact (hb.not_gt (positive_denominator u v hv (by unfold F form;linear_combination he))).elim
  · exact hv.symm
  rw [abs_of_neg hv] at hb
  exact (hb.not_gt (positive_denominator (-u) (-v) (by omega)
    (by unfold F form;linear_combination he))).elim

end QuarticCones

/-!
# The integral quartic at 127

The proof combines the binary form, the finite certificate and the
relative-unit argument for all larger denominators.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387047
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387403
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388075
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386648
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383020
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382899
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/88216 (by @lettucrisp)

namespace D127
open QuadraticAlgebra

section Geometry

lemma rectangle (X s : ℕ) (hs : 0 < s) :
    X < (Nat.sqrt (s*X)+1)*(Nat.sqrt (X/s)+1) := by
  have h₁ : s*X < (Nat.sqrt (s*X)+1)^2 := Nat.lt_succ_sqrt' _
  have h₂ : X/s < (Nat.sqrt (X/s)+1)^2 := Nat.lt_succ_sqrt' _
  have h₃ := (Nat.div_lt_iff_lt_mul hs).mp h₂
  have hh := Nat.mul_lt_mul_of_lt_of_lt h₁ h₃
  by_contra! h
  have hpow := Nat.mul_le_mul_left s (Nat.pow_le_pow_left h 2)
  nlinarith only [hh,hpow]

lemma line_point (X s : ℕ) (hX : 0 < X) (hs : 0 < s) (a b : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      u^2 ≤ (s:ℤ)*X ∧ v^2*s ≤ (X:ℤ) ∧ (X:ℤ) ∣ v*a-b*u := by
  let : NeZero X := ⟨hX.ne'⟩
  let U := Nat.sqrt (s*X)
  let V := Nat.sqrt (X/s)
  let L := fun w : Fin (U+1) × Fin (V+1) =>
    (((w.2.val:ℤ)*a-b*(w.1.val:ℤ) : ℤ) : ZMod X)
  have hc : Fintype.card (ZMod X) < Fintype.card (Fin (U+1) × Fin (V+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact rectangle X s hs
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  let u : ℤ := (i.1.val:ℤ)-j.1.val
  let v : ℤ := (i.2.val:ℤ)-j.2.val
  refine ⟨u,v,?_,?_,?_,?_⟩
  · dsimp only [u,v]
    by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hu : u.natAbs ≤ U := by unfold u;omega
    have h := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' (s*X))
    zify at h
    rw [sq_abs] at h
    exact h
  · have hv : v.natAbs ≤ V := by unfold v;omega
    have h := (Nat.pow_le_pow_left hv 2).trans (Nat.sqrt_le' (X/s))
    have h' := (Nat.le_div_iff_mul_le hs).mp h
    zify at h'
    rw [sq_abs] at h'
    exact h'
  · have hv := sub_eq_zero.mpr he
    dsimp only [L] at hv
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    dsimp only [u,v]
    convert hv using 1
    ring


lemma norm_bounds (K : ℕ) (hK : 1 ≤ K)
    (X u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hu : u^2 ≤ (Nat.sqrt K:ℤ)*X) (hv : v^2*Nat.sqrt K ≤ X) :
    0 < u^2+u*v+(K:ℤ)*v^2 ∧
      u^2+u*v+(K:ℤ)*v^2 ≤ (2*(Nat.sqrt K:ℤ)+3)*X := by
  let s : ℤ := Nat.sqrt K
  have hp : 0 < s := by
    have hh := Nat.sqrt_le_add K
    change 0 < (Nat.sqrt K:ℤ)
    by_contra! h
    rw [show Nat.sqrt K = 0 by omega] at hh
    omega
  have hs : (K:ℤ) ≤ s*s+s+s := by unfold s; exact_mod_cast Nat.sqrt_le_add K
  have hk : (1:ℤ) ≤ K := by exact_mod_cast hK
  change u^2 ≤ s*X at hu
  change v^2*s ≤ X at hv
  have huu : 0 < u^2 + v^2 := by
    rcases hne with h|h <;> positivity
  have huv : u*v ≤ X := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hu,mul_le_mul_of_nonneg_left hv hp.le,sq_nonneg (u-s*v)]
  constructor
  · nlinarith only [huu,sq_nonneg (u+v),mul_le_mul_of_nonneg_right hk (sq_nonneg v)]
  change u^2+u*v+(K:ℤ)*v^2 ≤ (2*s+3)*X
  nlinarith only [hu,hv,huv,mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg v)]

end Geometry

section Algebra

lemma clear_power {R : Type} [CommRing R] {p : ℕ} (hp : 0 < p)
    (a b x η : R) (hc : IsCoprime a b)
    (hn : x^p ∣ a*b) (he : x ∣ η*b) : x^p ∣ η^p*b := by
  have h₁ : x^p ∣ a*(η^p*b) := by
    rw [show a*(η^p*b) = η^p*(a*b) by ring]
    exact dvd_mul_of_dvd_right hn _
  have h₂ : x^p ∣ b^(p-1)*(η^p*b) := by
    have h := pow_dvd_pow_of_dvd he p
    rw [mul_pow] at h
    rw [show b^(p-1)*(η^p*b) = η^p*b^p by
      calc
        _ = η^p*(b^(p-1)*b) := by ring
        _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hp]]
    exact h
  obtain ⟨m,n,h⟩ := (show IsCoprime a (b^(p-1)) from hc.pow_right)
  rw [← one_mul (η^p*b),← h,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)


lemma scalar_cancel {D n : ℤ} {β γ : QuadraticAlgebra ℤ D 1} (hn : n ≠ 0)
    (h : algebraMap ℤ _ n * β = algebraMap ℤ _ n * γ) : β = γ := by
  ext
  · apply mul_left_cancel₀ hn
    simpa only [re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.re h
  · apply mul_left_cancel₀ hn
    simpa only [im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.im h

end Algebra

lemma drop_coprime {R : Type} [CommRing R] {a b t z : R} (h : IsCoprime a b)
    (ha : t ∣ a*z) (hb : t ∣ b*z) : t ∣ z := by
  obtain ⟨u,v,hu⟩ := h
  rw [← one_mul z,← hu,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)

lemma flip_dvd {x : ℤ} {a : (QuadraticAlgebra ℤ (-32) 1)} (h : algebraMap ℤ _ x ∣ a) :
    algebraMap ℤ _ x ∣ star a := by
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp h
  rw [algebraMap_dvd_iff,re_star,im_star]
  simpa using And.intro (dvd_add hr hi) hi

/-- A single linear congruence suffices even without trace one.
Both uses of coprimality are essential at the second extraction. -/
lemma product_coords (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α))
    (X u v : ℤ) (hn : X ∣ α.norm) (hl : X ∣ v*α.re-α.im*u) :
    let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
    algebraMap ℤ _ X ∣ η*star α ∧ X ∣ η.norm := by
  let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  let z := η*star α
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
  have hi : X ∣ z.im := by
    rw [show z.im=v*α.re-α.im*u by simp only [z,η,im_mul,re_star,im_star];ring]
    exact hl
  have h₁ : C X ∣ α*z := by
    rw [show α*z=η*C α.norm by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right (map_dvd C hn) _
  have h₂ : C X ∣ z-C z.re := by
    rw [algebraMap_dvd_iff]
    simp [C,hi]
  have h₃ : C X ∣ α*C z.re := by
    have h := dvd_sub h₁ (dvd_mul_of_dvd_right h₂ α)
    rwa [mul_sub,sub_sub_cancel] at h
  have h₄ := flip_dvd h₃
  rw [star_mul,show star (C z.re) = C z.re by ext <;> simp [C],mul_comm] at h₄
  have hd : C X ∣ z := (sub_add_cancel z (C z.re)) ▸
    dvd_add h₂ (drop_coprime ha h₃ h₄)
  refine ⟨hd,?_⟩
  apply (algebraMap_dvd_iff_dvd (a:=(-32:ℤ)) (b:=(1:ℤ))).mp
  change C X ∣ C η.norm
  have hb : C X ∣ (star α)*C η.norm := by
    rw [show (star α)*C η.norm=star η*z by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right hd _
  have hh := flip_dvd hb
  rw [star_mul,star_star,show star (C η.norm)=C η.norm by ext <;> simp [C],mul_comm] at hh
  exact drop_coprime ha hh hb

/-- At all primes at most 13 the algebra modulo p is reduced. -/
lemma prime_square {p : ℕ} (hp : p.Prime) (hle : p ≤ 13) (z : (QuadraticAlgebra ℤ (-32) 1))
    (hd : algebraMap ℤ _ (p:ℤ) ∣ z^2) : algebraMap ℤ _ (p:ℤ) ∣ z := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hs : ¬(p:ℤ) ∣ (127:ℤ) := by
    intro hd'
    have hh := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 127)).mp
      (by exact_mod_cast hd')
    omega
  have hn : (p:ℤ) ∣ z.norm := by
    obtain ⟨a,ha⟩ := hd
    have h := congrArg QuadraticAlgebra.norm ha
    rw [map_pow,map_mul,QuadraticAlgebra.norm_algebraMap] at h
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,h⟩
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp hd
  have ht : (p:ℤ) ∣ 2*z.re+z.im := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show (2*z.re+z.im)^2=(2*(z^2).re+(z^2).im)+2*z.norm by
      simp [sq,norm_def];ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr _) hi) (dvd_mul_of_dvd_right hn _)
  have hb : (p:ℤ) ∣ z.im := by
    have hh : (p:ℤ) ∣ 127*z.im^2 := by
      rw [show 127*z.im^2=4*z.norm-(2*z.re+z.im)^2 by rw [norm_def];ring]
      exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_pow ht (by decide : (2:ℕ)≠0))
    exact hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd hh).resolve_left hs)
  have ha : (p:ℤ) ∣ z.re := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show z.re^2=z.norm-z.im*(z.re+32*z.im) by rw [norm_def];ring]
    exact dvd_sub hn (dvd_mul_of_dvd_left hb _)
  exact algebraMap_dvd_iff.mpr ⟨ha,hb⟩


/-- Remove a rational factor at most 13 from a square of a primitive element. -/
lemma remove_scalar (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α)) (c : ℕ)
    (hc : 0 < c) (hle : c ≤ 13) (z : (QuadraticAlgebra ℤ (-32) 1))
    (he : z^2=α*algebraMap ℤ _ (c:ℤ)) : ∃ w : (QuadraticAlgebra ℤ (-32) 1), α=w^2 := by
  induction c using Nat.strong_induction_on generalizing z with
  | h c ih =>
    by_cases hc1 : c=1
    · exact ⟨z,by simpa [hc1] using he.symm⟩
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hc1
    let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
    have hd : C (p:ℤ) ∣ z^2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (map_dvd C (show (p:ℤ) ∣ c by exact_mod_cast hpc)) _
    obtain ⟨v,hv⟩ := prime_square hp ((Nat.le_of_dvd hc hpc).trans hle) z hd
    rw [hv,mul_pow,← map_pow] at he
    have h₁ : C ((p:ℤ)^2) ∣ α*C (c:ℤ) := ⟨_,he.symm⟩
    have h₂ := flip_dvd h₁
    rw [star_mul,show star (C (c:ℤ))=C (c:ℤ) by ext <;> simp [C],mul_comm] at h₂
    have h₃ : (p:ℤ)^2 ∣ (c:ℤ) := algebraMap_dvd_iff_dvd.mp (drop_coprime ha h₁ h₂)
    obtain ⟨d,hd⟩ : p^2 ∣ c := by exact_mod_cast h₃
    have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd;omega)
    have hlt : d < c := by
      rw [hd]
      exact lt_mul_of_one_lt_left hpos (by nlinarith [hp.two_le])
    rw [hd,Nat.cast_mul,Nat.cast_pow,map_mul,mul_left_comm α] at he
    exact ih d hlt hpos (by omega) v (scalar_cancel
      (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) he)

lemma small_residual (δ : (QuadraticAlgebra ℤ (-32) 1)) (c : ℤ) (hc : 1 ≤ c) (hle : c ≤ 13)
    (hd : δ.norm=c^2) : (δ.re=c ∨ δ.re= -c) ∧ δ.im=0 := by
  have ht : (2*δ.re+δ.im)^2+127*δ.im^2=4*c^2 := by rw [← hd,norm_def];ring
  have hhi : -2 ≤ δ.im ∧ δ.im ≤ 2 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*δ.re+δ.im)]
  have hr : -14 ≤ δ.re ∧ δ.re ≤ 14 := by
    have h₁ : -26 ≤ 2*δ.re+δ.im ∧ 2*δ.re+δ.im ≤ 26 := by
      constructor <;> by_contra! h <;> nlinarith [sq_nonneg δ.im]
    omega
  have chk : ∀ i : Fin 13, ∀ j : Fin 5, ∀ k : Fin 29,
      let a := (i.val:ℤ)+1
      let b := (j.val:ℤ)-2
      let t := (k.val:ℤ)-14
      (2*t+b)^2+127*b^2=4*a^2 → b=0 := by decide +kernel
  have hh := chk ⟨(c-1).toNat,by omega⟩ ⟨(δ.im+2).toNat,by omega⟩
    ⟨(δ.re+14).toNat,by omega⟩
  dsimp only at hh
  rw [show (((c-1).toNat:ℕ):ℤ)+1=c by omega,
      show (((δ.im+2).toNat:ℕ):ℤ)-2=δ.im by omega,
      show (((δ.re+14).toNat:ℕ):ℤ)-14=δ.re by omega] at hh
  have h := hh ht
  rw [norm_def,h] at hd
  have hs : δ.re^2=c^2 := by simpa [sq] using hd
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hs,h⟩

lemma extract_sign (α : (QuadraticAlgebra ℤ (-32) 1)) (ha : IsCoprime α (star α)) {X : ℕ} (hx : 0 < X)
    (hn : α.norm=(X:ℤ)^2) : ∃ w : (QuadraticAlgebra ℤ (-32) 1), α=w^2 ∨ α= -(w^2) := by
  obtain ⟨u,v,hne,hu,hv,hl⟩ := line_point X (Nat.sqrt 32) hx (by decide +kernel) α.re α.im
  let η : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  have hn' : (X:ℤ) ∣ α.norm := by rw [hn];exact dvd_pow_self _ two_ne_zero
  obtain ⟨hprod,c,hc⟩ := product_coords α ha X u v hn' hl
  have hη : η.norm=c*X := hc.trans (mul_comm _ _)
  have hb := norm_bounds 32 (by decide) X u v hne hu hv
  have hz : u^2+u*v+((32:ℕ):ℤ)*v^2=c*X := by
    rw [← hη]
    dsimp only [η,norm_def]
    ring
  rw [hz] at hb
  have hx' : (0:ℤ) < X := by exact_mod_cast hx
  have hpos := pos_of_mul_pos_left hb.1 hx'.le
  have hle := le_of_mul_le_mul_right hb.2 hx'
  rw [show Nat.sqrt 32=5 by decide +kernel] at hle
  norm_num at hle
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-32) 1)
  have hnorm : α*star α=C (X:ℤ)^2 := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_pow]
  obtain ⟨δ,hδ⟩ := clear_power (by decide : (0:ℕ)<2) α (star α) (C X) η ha
    (by rw [hnorm]) hprod
  have hmul : η^2=α*δ := by
    apply scalar_cancel (pow_ne_zero 2 hx'.ne')
    rw [map_pow]
    change C (X:ℤ)^2*η^2=C (X:ℤ)^2*(α*δ)
    linear_combination α*hδ - η^2*hnorm
  have h := congrArg QuadraticAlgebra.norm hmul
  rw [map_pow,map_mul,hn,hη,mul_pow] at h
  have hd : δ.norm=c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx'.ne')
    rw [← h,mul_comm]
  obtain ⟨hs,hi⟩ := small_residual δ c (by omega) hle hd
  have her : δ=C δ.re := by ext <;> simp [C,hi]
  rw [her] at hmul
  rcases hs with hs|hs
  · rw [hs] at hmul
    obtain ⟨w,hw⟩ := remove_scalar α ha c.toNat (by omega) (by omega) η
      (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
    exact ⟨w,.inl hw⟩
  rw [hs,map_neg,mul_neg,← neg_mul] at hmul
  have ha' : IsCoprime (-α) (star (-α)) := by rw [star_neg];exact ha.neg_left.neg_right
  obtain ⟨w,hw⟩ := remove_scalar (-α) ha' c.toNat (by omega) (by omega) η
    (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
  exact ⟨w,.inr (by rw [← hw,neg_neg])⟩

/-- The sign of y can be chosen so that y=1+64h. -/
lemma orientation {T y : ℤ} (he : 128*T - 127*y^2 = 1) :
    ∃ h : ℤ, T = 1 + 127*h + 4064*h^2 := by
  have hodd : ¬ (2:ℤ) ∣ y := by
    intro hy
    have := dvd_pow hy (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨Y,hY,j,hj⟩ : ∃ Y : ℤ, Y^2 = y^2 ∧ (4:ℤ) ∣ Y-1 := by
    by_cases h : (4:ℤ) ∣ y-1
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  have hy : Y = 4*j+1 := by omega
  have hd : (64:ℤ) ∣ (Y-1)*(2*j+1) := by
    refine ⟨Y^2-T,?_⟩
    rw [← hY] at he
    rw [hy] at he ⊢
    linarith only [he]
  have hc : IsCoprime (2:ℤ) (2*j+1) := ⟨-j,1,by ring⟩
  have hc' : IsCoprime ((2:ℤ)^6) (2*j+1) := hc.pow_left
  norm_num at hc'
  obtain ⟨h,hh⟩ := hc'.dvd_of_dvd_mul_right hd
  have hY' : Y = 64*h+1 := by omega
  rw [← hY,hY'] at he
  refine ⟨h,?_⟩
  linarith only [he]

set_option maxHeartbeats 1300000 in
lemma trace_form (z : (QuadraticAlgebra ℤ (-32) 1)) :
    (z^4).re-63*(z^4).im=z.re^4-252*z.re^3*z.im-570*z.re^2*z.im^2+
      7684*z.re*z.im^3+4961*z.im^4 := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

lemma fourth {X : ℕ} (hx : 0 < X) (α : (QuadraticAlgebra ℤ (-32) 1))
    (ha : α.re-63*α.im=1) (hn : α.norm=(X:ℤ)^4) :
    ∃ z : (QuadraticAlgebra ℤ (-32) 1), z.norm=(X:ℤ) ∧ (z^4).re-63*(z^4).im=1 := by
  have hc : IsCoprime α (star α) := by
    refine ⟨⟨0,1⟩,⟨1,-1⟩,?_⟩
    ext <;> simp;linarith
  have he : α.norm=((X^2:ℕ):ℤ)^2 := by rw [hn,Nat.cast_pow];ring
  obtain ⟨β,hβ⟩ := extract_sign α hc (by positivity : 0 < X^2) he
  have hb : IsCoprime β (star β) := by
    have h₁ : β ∣ α := by
      rcases hβ with h|h <;> rw [h] <;> simp [sq]
    obtain ⟨v,hv⟩ := h₁
    exact hc.mono ⟨_,hv⟩ ⟨star v,by rw [hv,star_mul,mul_comm]⟩
  have pos (z : (QuadraticAlgebra ℤ (-32) 1)) : 0 ≤ z.norm := by
    rw [norm_def]
    nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
  have hb' : β.norm=(X:ℤ)^2 := by
    have hh : β.norm^2=((X:ℤ)^2)^2 := by
      rw [Nat.cast_pow] at he
      rcases hβ with h|h
      · rwa [h,map_pow] at he
      rwa [h,QuadraticAlgebra.norm_neg,map_pow] at he
    nlinarith only [hh,pos β,sq_nonneg (X:ℤ)]
  obtain ⟨z,hz⟩ := extract_sign β hb hx hb'
  have heq : z.norm^2=(X:ℤ)^2 := by
    rcases hz with h|h
    · rwa [h,map_pow] at hb'
    rwa [h,QuadraticAlgebra.norm_neg,map_pow] at hb'
  refine ⟨z,by nlinarith only [heq,pos z,(Nat.cast_nonneg X : (0:ℤ) ≤ X)],?_⟩
  have h4 : β^2=z^4 := by rcases hz with h|h <;> rw [h] <;> ring
  rw [h4] at hβ
  rcases hβ with h|h
  · rwa [h] at ha
  rw [h,re_neg,im_neg] at ha
  have hneg : z.re^4-252*z.re^3*z.im-570*z.re^2*z.im^2+
      7684*z.re*z.im^3+4961*z.im^4 = -1 := by
    rw [← trace_form z]
    linarith only [ha]
  have hmod : (4:ℤ) ∣ (z.re^2+z.im^2)^2+1 := by
    refine ⟨63*z.re^3*z.im+143*z.re^2*z.im^2-1921*z.re*z.im^3-1240*z.im^4,?_⟩
    linear_combination hneg
  have bad : ∀ x : ℤ, ¬ (4:ℤ) ∣ x^2+1 := by
    intro x hd
    have ht := Int.mod_modEq x 4
    have he' := ((ht.pow 2).add (Int.ModEq.refl 1)).trans (Int.modEq_zero_iff_dvd.mpr hd)
    have : 0 ≤ x%4 := by omega
    have : x%4 < 4 := by omega
    interval_cases x%4 <;> norm_num [Int.ModEq] at he'
  exact (bad _ hmod).elim

theorem quartic_form {x y : ℕ} (hx : 1 < x) (h : 127*y^2+1=128*x^4) :
    ∃ u v : ℤ, u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1 ∧
      (x:ℤ)=u^2+u*v+32*v^2 := by
  have he : 128*(x:ℤ)^4-127*(y:ℤ)^2=1 := by
    have hh : 127*(y:ℤ)^2+1=128*(x:ℤ)^4 := by exact_mod_cast h
    linarith
  obtain ⟨k,hk⟩ := orientation he
  let α : (QuadraticAlgebra ℤ (-32) 1) := ⟨1+63*k,k⟩
  have ht : α.re-63*α.im=1 := by simp [α]
  have hn : α.norm=(x:ℤ)^4 := by
    dsimp only [α,norm_def]
    linear_combination -hk
  obtain ⟨z,hnz,hz⟩ := fourth (by omega : 0 < x) α ht hn
  exact ⟨z.re,z.im,by rw [← trace_form z];exact hz,by rw [← hnz,norm_def];ring⟩

/-- Reconstruct the full integral equation from the binary form. -/
theorem restore (u v : ℤ)
    (h : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) :
    let z : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
    128*(u^2+u*v+32*v^2)^4-127*(1+64*(z^4).im)^2=1 := by
  let z : (QuadraticAlgebra ℤ (-32) 1) := ⟨u,v⟩
  have ht : (z^4).re-63*(z^4).im=1 := (trace_form z).trans h
  have hn : u^2+u*v+32*v^2=z.norm := by simp [z,norm_def];ring
  change 128*(u^2+u*v+32*v^2)^4-127*(1+64*(z^4).im)^2=1
  rw [hn,← map_pow,norm_def,show (z^4).re = 1+63*(z^4).im by linarith only [ht]]
  ring


theorem form_solution (u v : ℤ) (h : u^4-252*u^3*v-570*u^2*v^2+7684*u*v^3+4961*v^4=1) :
    (u=1 ∨ u= -1) ∧ v=0 := by
  have hv : v=0 := by
    rcases le_or_gt |v| (10^500) with hs|hl
    · exact QuarticCones.denominator u v h hs
    exact (Quartic.no_point u v hl h).elim
  subst v
  simp at h
  have hh : (u^2)^2=1 := by rw [← pow_mul];exact h
  have hu : u^2=1 := by nlinarith [sq_nonneg u]
  exact ⟨sq_eq_one_iff.mp hu,rfl⟩

theorem complete (x y : ℕ) : 127*y^2+1=128*x^4 ↔ x=1 ∧ y=1 := by
  constructor
  · intro h
    by_cases hx : 1 < x
    · obtain ⟨u,v,hu,he⟩ := quartic_form hx h
      obtain ⟨hu',rfl⟩ := form_solution u v hu
      rcases hu' with rfl|rfl <;> norm_num at he <;> omega
    have hle : x ≤ 1 := by omega
    interval_cases x
    · norm_num at h
    norm_num at h
    exact ⟨rfl,by nlinarith⟩
  rintro ⟨rfl,rfl⟩
  decide

theorem signed (x y : ℤ) :
    127*y^2+1=128*x^4 ↔ (x=1 ∨ x= -1) ∧ (y=1 ∨ y= -1) := by
  constructor
  · intro h
    have hc : 127*y.natAbs^2+1=128*x.natAbs^4 := by
      zify
      rw [sq_abs,show |x|^4=x^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,← pow_mul]]
      exact h
    have hh := (complete _ _).mp hc
    omega
  rintro ⟨rfl|rfl,rfl|rfl⟩ <;> norm_num

end D127

namespace Wide
open Boxes

def f (x : ℝ) := x^4-4092*x^3-9210*x^2+2088964*x+1308161
def D (x : ℝ) := (2*x+1)^2/2047
def U (x : ℝ) := (D x)^2
def W (x : ℝ) := (-181437134981-298026558839*x-12347734655*x^2+3033747*x^3)/65504

def UI (x : Box) : Box :=
  let a := plus (times (cint 2) x) (cint 1)
  let b := quot (times a a) 2047
  times b b

def WI (x : Box) : Box :=
  quot (plus (minus (minus (cint (-181437134981)) (times (cint 298026558839) x))
    (times (cint 12347734655) (times x x))) (times (cint 3033747) (times (times x x) x))) 65504

lemma UI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (UI b) (U x) := by
  have ha := Boxes.add (Boxes.mul (const_ok 2) h) (const_ok 1)
  have hb := Boxes.div (Boxes.mul ha ha) (by decide : (0:ℤ)<2047)
  simpa only [U,D,UI,sq,Int.cast_ofNat,Int.cast_one] using Boxes.mul hb hb

lemma WI_ok {b : Box} {x : ℝ} (h : Holds b x) : Holds (WI b) (W x) := by
  have ht := Boxes.div (Boxes.add (Boxes.sub (Boxes.sub (const_ok (-181437134981))
    (Boxes.mul (const_ok 298026558839) h)) (Boxes.mul (const_ok 12347734655) (Boxes.mul h h)))
    (Boxes.mul (const_ok 3033747) (Boxes.mul (Boxes.mul h h) h))) (by decide : (0:ℤ)<65504)
  simpa only [W,WI,show x^3=x*x*x by ring,sq,Int.cast_ofNat,Int.cast_neg] using ht

def num (m : ℤ) := m^4-4092*m^3*scale-9210*m^2*scale^2+2088964*m*scale^3+1308161*scale^4

def contains (b : Box) : Bool :=
  decide (b.lo ≤ b.hi ∧
    ((num b.lo ≤ 0 ∧ 0 ≤ num b.hi) ∨ (num b.hi ≤ 0 ∧ 0 ≤ num b.lo)))

lemma locate (b : Box) (hb : contains b=true) : ∃ x : ℝ, f x=0 ∧ Holds b x := by
  simp only [contains,decide_eq_true_eq] at hb
  have hs := scale_pos
  have hm (m : ℤ) : f ((m:ℝ)/scale)=(num m:ℝ)/(scale:ℝ)^4 := by
    unfold f num
    push_cast
    field_simp
  have lo (m : ℤ) (h : num m ≤ 0) : f ((m:ℝ)/scale) ≤ 0 := by
    rw [hm]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have hi (m : ℤ) (h : 0 ≤ num m) : 0 ≤ f ((m:ℝ)/scale) := by
    rw [hm]
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  have hf : Continuous f := by unfold f;fun_prop
  have hh : (b.lo:ℝ)/scale ≤ (b.hi:ℝ)/scale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hs.le
  have hI : (0:ℝ) ∈ f '' Icc ((b.lo:ℝ)/scale) ((b.hi:ℝ)/scale) := by
    rcases hb.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Icc hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
    exact intermediate_value_Icc' hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  unfold Holds
  rw [mul_comm (scale:ℝ)]
  exact ⟨(div_le_iff₀ hs).mp hl,(le_div_iff₀ hs).mp hu⟩

def case_ok (b : Box) (i : ℤ) (p q : ℕ × ℕ) : Bool :=
  contains b && decide (i*scale ≤ b.lo ∧ b.hi ≤ (i+1)*scale) &&
    valid (UI b) p && valid (WI b) q

def logU (b : Box) (e : ℕ × ℕ) := logAbs (UI b) e
def logW (b : Box) (e : ℕ × ℕ) := logAbs (WI b) e

def detI (a b c d : Box) := minus (times a d) (times b c)

lemma det_ok {a b c d : Box} {x y z w : ℝ}
    (ha : Holds a x) (hb : Holds b y) (hc : Holds c z) (hd : Holds d w) :
    Holds (detI a b c d) (x*w-y*z) :=
  Boxes.sub (Boxes.mul ha hd) (Boxes.mul hb hc)

def b0 : Box := ⟨-23373242552453106330683419026188165658062915246971894348858576400805428721615060467452354285513336604545529090733159045878360794297839016739576794496638276950853536071842600904221280793009947904867936476172107590311176401645283125619551326920,
  -23373242552453106330683419026188165658062915246971894348858576400805428721615060467452354285513336604545529090733159045878360794297839016739576794496638276950853536071842600904221280793009947904867936476172107590311176401645283125619551326919⟩
def l0 := logU b0 (0,0)
def m0 := logW b0 (0,28)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root0 : case_ok b0 (-24) (0,0) (0,28)=true := by decide +kernel

def b1 : Box := ⟨-624980922554424352369168305675673757134274550344952480506130342221778937774010756914975142519285555251421143778532037153841736019983602358319753702110293457556521303716744520975928013644154795571662853504721500170921096864492636839054467354,
  -624980922554424352369168305675673757134274550344952480506130342221778937774010756914975142519285555251421143778532037153841736019983602358319753702110293457556521303716744520975928013644154795571662853504721500170921096864492636839054467353⟩
def l1 := logU b1 (0,30)
def m1 := logW b1 (0,6)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root1 : case_ok b1 (-1) (0,30) (0,6)=true := by decide +kernel

def b2 : Box := ⟨21873303602515066552921598995504628187535853264250692187769033299395397103388138299949773795878541956212466588783291339759234222622283883277779691557590329885055634930519955097012298771971442058496940923992113334269024181179539624566690165550,
  21873303602515066552921598995504628187535853264250692187769033299395397103388138299949773795878541956212466588783291339759234222622283883277779691557590329885055634930519955097012298771971442058496940923992113334269024181179539624566690165551⟩
def l2 := logU b2 (0,1)
def m2 := logW b2 (27,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root2 : case_ok b2 21 (0,1) (27,0)=true := by decide +kernel

def b3 : Box := ⟨4094124919872492464130130988336359211227661336533066154641595673443631810556000932924417555632154080203584483645728399743272968307695538735820116856641158240523354422445039390328184910034682660641942658405684715756213073317330236137891915628722,
  4094124919872492464130130988336359211227661336533066154641595673443631810556000932924417555632154080203584483645728399743272968307695538735820116856641158240523354422445039390328184910034682660641942658405684715756213073317330236137891915628723⟩
def l3 := logU b3 (29,0)
def m3 := logW b3 (5,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma root3 : case_ok b3 4094 (29,0) (5,0)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma volume : away (detI l0 m0 l1 m1) 1=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair0 : goodMatrix l0 m0
    117001650057582710566232499358605843253327192991346028373827832982669226097582535929279639814573
    (-50489475907807867068428365680587799903611191757452000887845846118465975646700118354557506036922015)
    416408762763798919106762481423817065144487002274623662211463802458825556093771866000294520535332
    (-179691997377949412750954615424986476849530855405512951798033271844585509704113339090016989559235623)=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
lemma pair1 : goodMatrix l1 m1
    2815642458036109272623221206773294697263630733813418663778615923473654540237777467331811213462403
    532307557584620527049043830726750396806476757092384434468549320284131718696741772732942807805397
    5688416241223583303881616887354087413250961911441682072934449754490829982475459062799905448574773
    1075416002215854045303040847447155913209303228736892207927299895925731907507193309787349696381960=true := by decide +kernel


/-! ## The involution on the roots and two relative units -/

def level {K : Type} [Field K] (x : K) :=
  (4*x^3-16370*x^2-26608*x+8369160)/2047

def dMap {K : Type} [Field K] (x : K) := (2*x+1)^2/2047
def wMap {K : Type} [Field K] (x : K) := (-181437134981-298026558839*x-12347734655*x^2+3033747*x^3)/65504

section FieldFacts
variable {K : Type} [Field K] [CharZero K]

lemma level_eq (x : K) (h : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    2*x^2-1024=level x*(2*x+1) ∧ (level x)^2=4092*level x+6140 := by
  have hx : 2*x^2-1024=level x*(2*x+1) := by
    have hs : 2047*level x=4*x^3-16370*x^2-26608*x+8369160 := by
      unfold level;rw [mul_div_cancel₀ _ (by norm_num : (2047:K) ≠ 0)]
    apply mul_left_cancel₀ (show (2047:K) ≠ 0 by norm_num)
    linear_combination -8*h-(2*x+1)*hs
  have hne : 2*x+1 ≠ 0 := by
    intro he
    have hf : (2047:K)=0 := by linear_combination (2*x-1)*he-2*hx-2*level x*he
    norm_num at hf
  refine ⟨hx,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  linear_combination 4*h - (level x*(2*x+1)+(2*x^2-1024)-4092*(2*x+1))*hx

lemma d_quadratic (x s : K) (hx : 2*x^2-1024=s*(2*x+1)) (hs : s^2=4092*s+6140) :
    dMap x^2-(8*s+14)*dMap x+1=0 := by
  let y := s-x
  have h₁ : (2*x+1)*(2*y+1)= -2047 := by unfold y;linear_combination -2*hx
  have hp : dMap x*dMap y=1 := by
    unfold dMap
    rw [div_mul_div_comm,← mul_pow,h₁]
    norm_num
  have ht : dMap x+dMap y=8*s+14 := by
    unfold dMap y
    field_simp
    linear_combination 4*hx+4*hs
  linear_combination dMap x*ht-hp

lemma w_linear (x s : K) (hx : 2*x^2-1024=s*(2*x+1)) (hs : s^2=4092*s+6140) :
    131008*wMap x=((8185*3033747-2*12347734655)*s+(13304*3033747-2*298026558839))*x+
    (5116*3033747-12347734655)*s+(6140*3033747-2*181437134981-1024*12347734655) := by
  have hw : 65504*wMap x= -181437134981-298026558839*x-12347734655*x^2+3033747*x^3 := by
    unfold wMap;rw [mul_div_cancel₀ _ (by norm_num : (65504:K) ≠ 0)]
  linear_combination 2*hw+(3033747*x-12347734655+3033747*s)*hx+(6067494*x+3033747)*hs

set_option maxHeartbeats 1200000 in
lemma w_quadratic (x s : K) (hx : 2*x^2-1024=s*(2*x+1)) (hs : s^2=4092*s+6140) :
    4*wMap x^2-(187537*s-767682902)*wMap x+4=0 := by
  have hh : x^2=s*x+(s+1024)/2 := by linear_combination hx/2
  have ht : s^3=16750604*s+25124880 := by linear_combination (s+4092)*hs
  apply mul_left_cancel₀ (pow_ne_zero 2 (by norm_num : (131008:K) ≠ 0))
  have he := w_linear x s hx hs
  rw [show (131008:K)^2*(4*wMap x^2-(187537*s-767682902)*wMap x+4) =
    4*(131008*wMap x)^2-131008*(187537*s-767682902)*(131008*wMap x)+4*131008^2 by ring,he]
  ring_nf
  rw [hh]
  ring_nf
  rw [ht,hs]
  ring

set_option maxHeartbeats 800000 in
lemma poly_dual (x : K) (h : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    dMap x^4-32764*dMap x^3+65542*dMap x^2-32764*dMap x+1=0 ∧
    wMap x^4+191991100*wMap x^3+9789102598*wMap x^2+191991100*wMap x+1=0 := by
  obtain ⟨hx,hs⟩ := level_eq x h
  have hd := d_quadratic x _ hx hs
  have hw := w_quadratic x _ hx hs
  constructor
  · linear_combination (dMap x^2-(8*(4092-level x)+14)*dMap x+1)*hd+64*dMap x^2*hs
  apply mul_left_cancel₀ (show (16:K)≠0 by norm_num)
  linear_combination (4*wMap x^2-(187537*(4092-level x)-767682902)*wMap x+4)*hw+187537^2*wMap x^2*hs

end FieldFacts

structure Opp (x y : ℝ) : Prop where
  fx : f x=0
  fy : f y=0
  distinct : x≠y
  same : level x=level y

lemma Opp.swap {x y : ℝ} (h : Opp x y) : Opp y x :=
  ⟨h.fy,h.fx,h.distinct.symm,h.same.symm⟩

lemma Opp.sum {x y : ℝ} (h : Opp x y) : x+y=level x := by
  have hx := (level_eq x h.fx).1
  have hy := (level_eq y h.fy).1
  rw [← h.same] at hy
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) (sub_ne_zero.mpr h.distinct))
  linear_combination hx-hy

lemma Opp.pair {x y : ℝ} (h : Opp x y) : 2*x*y+x+y+1024=0 := by
  have hx := (level_eq x h.fx).1
  rw [← h.sum] at hx
  linear_combination -hx

set_option maxHeartbeats 800000 in
lemma Opp.relative {x y : ℝ} (h : Opp x y) :
    U x*U y=1 ∧ W x*W y=1 := by
  have hp : (2*x+1)*(2*y+1)= -2047 := by linear_combination 2*h.pair
  have hd : D x*D y=1 := by
    unfold D
    rw [div_mul_div_comm,← mul_pow,hp]
    norm_num
  have hw (u : ℝ) (hu : f u=0) : 131008*W u=((8185*3033747-2*12347734655)*level u+(13304*3033747-2*298026558839))*u+
    (5116*3033747-12347734655)*level u+(6140*3033747-2*181437134981-1024*12347734655) :=
    w_linear u _ (level_eq u hu).1 (level_eq u hu).2
  have h₁ := hw x h.fx
  have h₂ := hw y h.fy
  rw [← h.same] at h₂
  have h₃ : 4*(W x+W y)=187537*level x-767682902 := by
    apply mul_left_cancel₀ (by norm_num : (32752:ℝ)≠0)
    linear_combination h₁+h₂+((8185*3033747-2*12347734655)*level x+
      (13304*3033747-2*298026558839))*h.sum+(8185*3033747-2*12347734655)*(level_eq x h.fx).2
  constructor
  · rw [U,U,← mul_pow,hd,one_pow]
  have h₄ : 4*W x^2-(187537*level x-767682902)*W x+4=0 :=
    w_quadratic x _ (level_eq x h.fx).1 (level_eq x h.fx).2
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  linear_combination W x*h₃-h₄

lemma same_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : 0 < level x*level y) :
    level x=level y := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  by_contra h
  have he : level x+level y=4092 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination h₁-h₂
  nlinarith only [hs,h₁,congrArg (fun v => level x*v) he]

lemma other_branch {x y : ℝ} (hx : f x=0) (hy : f y=0) (hs : level x≠level y) :
    level x+level y=4092 ∧ level x*level y= -6140 := by
  have h₁ := (level_eq x hx).2
  have h₂ := (level_eq y hy).2
  have he : level x+level y=4092 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination h₁-h₂
  exact ⟨he,by linear_combination level x*he-h₁⟩



/-- The complementary pair contributes a fourth power of a root-difference ratio. -/
lemma cross_sq {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    D y * (x-z)^2=(x-y)^2 := by
  obtain ⟨h₁,h₂⟩ := other_branch p.fx hx hn
  rw [← p.sum] at h₁ h₂
  have hc : (2*y+1)*(x-z)^2+(2*z+1)*(x-y)^2=0 := by
    linear_combination (y+z+1)*(level_eq x hx).1+(2*x+1)*(h₁+h₂)+(y+z-1-4*x)*p.pair
  unfold D
  rw [div_mul_eq_mul_div,div_eq_iff (by norm_num : (2047:ℝ) ≠ 0)]
  linear_combination (2*y+1)*hc-2*(x-y)^2*p.pair

lemma cross_log {x y z : ℝ} (hx : f x=0) (p : Opp y z) (hn : level y ≠ level x) :
    log (U y)=4*(log (x-y)-log (x-z)) := by
  have hy : x-y≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn rfl)
  have hz : x-z≠0 := sub_ne_zero.mpr (by rintro rfl;exact hn p.same)
  have hd := (eq_div_iff (pow_ne_zero 2 hz)).mpr (cross_sq hx p hn)
  rw [U,hd,Real.log_pow,Real.log_div (pow_ne_zero 2 hy) (pow_ne_zero 2 hz),
    Real.log_pow,Real.log_pow]
  push_cast
  ring

def form (u v : ℝ) := u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4

lemma factor_pair {a c : ℝ} (p : Opp a c) (u v : ℝ) :
    (u-v*a)*(u-v*c)=u^2-level a*u*v-(level a+1024)*v^2/2 := by
  rw [← p.sum]
  linear_combination v^2*p.pair/2

lemma factor_four {a b c d : ℝ} (p : Opp a c) (q : Opp b d) (hn : level a ≠ level b)
    (u v : ℝ) : (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=form u v := by
  rw [show (u-v*a)*(u-v*b)*(u-v*c)*(u-v*d)=
    ((u-v*a)*(u-v*c))*((u-v*b)*(u-v*d)) by ring,factor_pair p,factor_pair q]
  obtain ⟨h₁,h₂⟩ := other_branch p.fx q.fx hn
  unfold form
  linear_combination (u*v+v^2/2)^2*h₂-(u*v+v^2/2)*(u^2-512*v^2)*h₁


/-- Information retained from the fixed-point logarithm calculations. -/
def Good (x : ℝ) :=
    |log (U x)| ≤ 25 ∧ |log (W x)| ≤ 25 ∧
    (exp (-25) ≤ |U x| ∧ |U x| ≤ exp 25) ∧
    (exp (-25) ≤ |W x| ∧ |W x| ≤ exp 25)

lemma read_box {b : Box} {i : ℤ} {p q : ℕ × ℕ} (h : case_ok b i p q=true) :
    ∃ x : ℝ, f x=0 ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 ∧ Good x ∧
      Holds (logU b p) (log (U x)) ∧ Holds (logW b q) (log (W x)) := by
  simp only [case_ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h₁,hl,hu,h₂,h₃⟩ := h
  obtain ⟨x,hx,hb⟩ := locate b h₁
  obtain ⟨h₄,h₅⟩ := interval hb hl hu
  rw [Int.cast_add,Int.cast_one] at h₅
  obtain ⟨hU,lU,uU,hU'⟩ := valid_ok (UI_ok hb) h₂
  obtain ⟨hW,lW,uW,hW'⟩ := valid_ok (WI_ok hb) h₃
  rw [Real.log_abs] at hU lU uU
  rw [Real.log_abs] at hW lW uW
  exact ⟨x,hx,h₄,h₅,⟨abs_le.mpr ⟨lU,uU⟩,abs_le.mpr ⟨lW,uW⟩,hU',hW'⟩,hU,hW⟩


lemma int_root {x : ℝ} (h : f x=0) : IsIntegral ℤ x := by
  refine quartic_integer x (-4092) (-9210) 2088964 1308161 ?_
  unfold f at h
  push_cast
  linear_combination h

lemma int_unit {K : Type} [Field K] [CharZero K] (x : K)
    (a b c : ℤ) (h : x^4+a*x^3+b*x^2+c*x+1=0) :
    IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  have hn : x ≠ 0 := by rintro rfl;norm_num at h
  refine ⟨quartic_integer x a b c 1 (by simpa using h),
    quartic_integer x⁻¹ c b a 1 ?_⟩
  rw [Int.cast_one]
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  rw [mul_zero,← h]
  field_simp
  ring

def uMap {K : Type} [Field K] (x : K) := (dMap x)^2

lemma map_integral {K : Type} [Field K] [CharZero K] {x : K}
    (h : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    (IsIntegral ℤ (uMap x) ∧ IsIntegral ℤ (uMap x)⁻¹) ∧
    (IsIntegral ℤ (wMap x) ∧ IsIntegral ℤ (wMap x)⁻¹) := by
  obtain ⟨hd,hw⟩ := poly_dual x h
  have hi := int_unit (dMap x) (-32764) 65542 (-32764) (by push_cast;linear_combination hd)
  refine ⟨⟨hi.1.pow 2,?_⟩,int_unit (wMap x) 191991100 9789102598 191991100 (by push_cast;linear_combination hw)⟩
  rw [uMap,← inv_pow]
  exact hi.2.pow 2

structure Frame (a b c d : ℝ) : Prop where
  p : Opp a c
  q : Opp b d
  apart : level a ≠ level b
  ga : Good a
  gb : Good b
  gc : Good c
  gd : Good d



open IntermediateField
open scoped Classical

lemma conjugates {a b c d : ℝ} (r : Frame a b c d)
    (x : ℂ) (hx : x^4-4092*x^3-9210*x^2+2088964*x+1308161=0) :
    x ∈ ({(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ) := by
  have pair {y z : ℝ} (p : Opp y z) :
      (x-y)*(x-z)=x^2-Complex.ofReal (level y)*x-(Complex.ofReal (level y)+1024)/2 := by
    have hh : 2*(y:ℂ)*z+y+z+1024=0 := by exact_mod_cast p.pair
    rw [← p.sum,Complex.ofReal_add]
    linear_combination hh/2
  have h := other_branch r.p.fx r.q.fx r.apart
  have h₁ : Complex.ofReal (level a)+Complex.ofReal (level b)=4092 := by exact_mod_cast h.1
  have h₂ : Complex.ofReal (level a)*Complex.ofReal (level b)= -6140 := by exact_mod_cast h.2
  have ht : (x-a)*(x-b)*(x-c)*(x-d)=0 := by
    rw [show (x-a)*(x-b)*(x-c)*(x-d)=((x-a)*(x-c))*((x-b)*(x-d)) by ring,
      pair r.p,pair r.q]
    linear_combination hx+(x+1/2)^2*h₂-(x+1/2)*(x^2-512)*h₁
  simpa only [Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,or_assoc] using ht

lemma unit_images {K : Type} [Field K] [CharZero K] {x : K}
    (h : ∀ σ : Emb K, ∃ u : ℝ, σ x=(u:ℂ) ∧ Good u) :
    (∀ σ : Emb K, σ (uMap x)=(U (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, σ (wMap x)=(W (σ x).re:ℂ)) ∧
    (∀ σ : Emb K, exp (-25) ≤ |U (σ x).re| ∧ |U (σ x).re| ≤ exp 25) ∧
    (∀ σ : Emb K, exp (-25) ≤ |W (σ x).re| ∧ |W (σ x).re| ≤ exp 25) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [uMap,dMap,U,D,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,_⟩ := h σ
    simp [wMap,W,hu,map_ofNat]
  · intro σ
    obtain ⟨u,hu,hh⟩ := h σ
    rw [hu,Complex.ofReal_re]
    exact hh.2.2.1
  intro σ
  obtain ⟨u,hu,hh⟩ := h σ
  rw [hu,Complex.ofReal_re]
  exact hh.2.2.2



set_option maxHeartbeats 1400000 in
lemma certify {a b c d : ℝ} (r : Frame a b c d)
    (x : ℝ) (hx : f x=0)
    {l w : Box} (ha : Holds l (log (U x))) (hb : Holds w (log (W x)))
    {p q m n : ℤ} (hc : goodMatrix l w p q m n=true) :
    Separation (log (U x)) (log (W x)) := by
  let K := PairField x x
  have hi : IsIntegral ℚ x := IsIntegral.tower_top (A:=ℚ) (int_root hx)
  let : FiniteDimensional ℚ (PairField x x) :=
    IntermediateField.finiteDimensional_adjoin_pair hi hi
  let X : K := AdjoinPair.gen₁ ℚ x x
  let z := chosen x x
  have hx' : z X=(x:ℂ) := rfl
  have hX : X^4-4092*X^3-9210*X^2+2088964*X+1308161=0 := by
    apply z.injective
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_zero]
    change (z X)^4-4092*(z X)^3-9210*(z X)^2+2088964*z X+1308161=0
    rw [hx']
    unfold f at hx
    exact_mod_cast hx
  let s : Finset ℂ := {(a:ℂ),(b:ℂ),(c:ℂ),(d:ℂ)}
  have hs : s.card ≤ 4 := by
    have h := Finset.card_insert_le (a:ℂ) ({(b:ℂ),(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h' := Finset.card_insert_le (b:ℂ) ({(c:ℂ),(d:ℂ)} : Finset ℂ)
    have h'' := Finset.card_insert_le (c:ℂ) ({(d:ℂ)} : Finset ℂ)
    unfold s
    rw [Finset.card_singleton] at h''
    omega
  have hj (σ : Emb K) : σ X ∈ s := by
    apply conjugates r
    simpa [map_ofNat] using congrArg σ hX
  have ht (σ : Emb K) : ∃ u : ℝ, σ X=(u:ℂ) ∧ Good u := by
    have h := hj σ
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h
    · exact ⟨_,h,r.ga⟩
    · exact ⟨_,h,r.gb⟩
    · exact ⟨_,h,r.gc⟩
    exact ⟨_,h,r.gd⟩
  have hd := pair_card x x s hs hj hj
  obtain ⟨⟨i₁,i₂⟩,⟨i₃,i₄⟩⟩ := map_integral hX
  obtain ⟨α,β,γ,δ⟩ := unit_images ht
  have hi' : IsIntegral ℤ (1:K)⁻¹ := by rw [inv_one];exact isIntegral_one
  have eo (σ : Emb K) : σ 1=((1:ℝ):ℂ) := by simp
  have ho (_ : Emb K) : exp (-25) ≤ |(1:ℝ)| ∧ |(1:ℝ)| ≤ exp 25 := by
    rw [abs_one,Real.exp_le_one_iff,Real.one_le_exp_iff]
    norm_num
  have hU := ratios K (uMap X) 1 i₁ i₂ isIntegral_one hi'
    (fun σ => U (σ X).re) (fun _ => 1) α eo γ ho z
  have hW := ratios K (wMap X) 1 i₃ i₄ isIntegral_one hi'
    (fun σ => W (σ X).re) (fun _ => 1) β eo δ ho z
  simp only [hx',Complex.ofReal_re,Real.log_abs,Real.log_one,sub_zero] at hU hW
  exact finish (images_discrete K) hd hU hW ha hb hc


structure Four (a b c d : ℝ) : Prop extends Frame a b c d where
  ba : |a| ≤ 5000
  bb : |b| ≤ 5000
  bc : |c| ≤ 5000
  bd : |d| ≤ 5000
  ab : 2 ≤ |a-b|
  ac : 2 ≤ |a-c|
  ad : 2 ≤ |a-d|
  bcGap : 2 ≤ |b-c|
  bdGap : 2 ≤ |b-d|
  cd : 2 ≤ |c-d|
  det : 1 ≤ |log (U a)*log (W b)-log (W a)*log (U b)|
  first : Separation (log (U a)) (log (W a))
  second : Separation (log (U b)) (log (W b))

set_option maxHeartbeats 1800000 in
lemma quartet : ∃ a b c d : ℝ, Four a b c d := by
  obtain ⟨a,fa,la,ua,ga,sa,wa⟩ := read_box root0
  obtain ⟨b,fb,lb,ub,gb,sb,wb⟩ := read_box root1
  obtain ⟨c,fc,lc,uc,gc,_,_⟩ := read_box root2
  obtain ⟨d,fd,ld,ud,gd,_,_⟩ := read_box root3
  norm_num at la ua lb ub lc uc ld ud
  have ha : level a < 0 := by
    by_contra! hh
    nlinarith only [(level_eq a fa).1,ua,sq_nonneg (a+23),
      mul_nonpos_of_nonneg_of_nonpos hh (show 2*a+1 ≤ 0 by linarith only [ua])]
  have hb : 0 < level b := by
    unfold level
    apply div_pos _ (by norm_num)
    nlinarith only [lb,ub,mul_nonneg (sq_nonneg b) (show 0 ≤ b+1 by linarith only [lb]),
      mul_nonpos_of_nonpos_of_nonneg ub (show 0 ≤ b+1 by linarith only [lb])]
  have hc : level c < 0 := by
    by_contra! hh
    nlinarith only [(level_eq c fc).1,mul_nonneg hh (show 0 ≤ 2*c+1 by linarith only [lc]),
      mul_nonneg (show 0 ≤ c by linarith only [lc]) (show 0 ≤ 22-c by linarith only [uc]),uc]
  have hd : 0 < level d := by
    by_contra! hh
    nlinarith only [(level_eq d fd).1,ld,sq_nonneg (d-4094),
      mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ 2*d+1 by linarith only [ld])]
  have r : Frame a b c d :=
    ⟨⟨fa,fc,by linarith only [ua,lc],same_branch fa fc (mul_pos_of_neg_of_neg ha hc)⟩,
     ⟨fb,fd,by linarith only [ub,ld],same_branch fb fd (mul_pos hb hd)⟩,
     (ha.trans hb).ne,ga,gb,gc,gd⟩
  have hdet := away_ok (det_ok sa wa sb wb) (by decide : (0:ℤ)<1) volume
  refine ⟨a,b,c,d,r,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    certify r a fa sa wa pair0,certify r b fb sb wb pair1⟩
  · rw [abs_le];constructor <;> linarith only [la,ua]
  · rw [abs_le];constructor <;> linarith only [lb,ub]
  · rw [abs_le];constructor <;> linarith only [lc,uc]
  · rw [abs_le];constructor <;> linarith only [ld,ud]
  · exact (by linarith only [ua,lb] : 2 ≤ -(a-b)).trans (neg_le_abs _)
  · exact (by linarith only [ua,lc] : 2 ≤ -(a-c)).trans (neg_le_abs _)
  · exact (by linarith only [ua,ld] : 2 ≤ -(a-d)).trans (neg_le_abs _)
  · exact (by linarith only [ub,lc] : 2 ≤ -(b-c)).trans (neg_le_abs _)
  · exact (by linarith only [ub,ld] : 2 ≤ -(b-d)).trans (neg_le_abs _)
  · exact (by linarith only [uc,ld] : 2 ≤ -(c-d)).trans (neg_le_abs _)
  simpa only [Int.cast_one,div_one] using hdet



/-! ## Integral trace via a four-dimensional rational span

We work with tuples. Stability under multiplication on the span is
closed under products by composition. This avoids any assumption that
the four roots generate the full ring of integers.
-/

open Quartic (Vec span4 stable)

lemma stable_root (r : Vec) (hr : ∀ i, f (r i)=0) : r ∈ stable r := by
  rintro z ⟨a,b,c,d,h⟩
  refine ⟨-1308161*d,a-2088964*d,b+9210*d,c+4092*d,fun i => ?_⟩
  rw [Pi.mul_apply,h]
  push_cast
  have he := hr i
  unfold f at he
  linear_combination (d:ℝ)*he

open Quartic (order stable_rat int_of_rat)

lemma Opp.powers {x y : ℝ} (p : Opp x y) :
    x^2+y^2=4093*level x+7164 ∧ x^3+y^3=16758278*level x+25134090 := by
  have h := (level_eq x p.fx).2
  rw [← p.sum] at h ⊢
  constructor
  · linear_combination h-p.pair
  linear_combination (2*(x+y)+8187)*h/2-3*(x+y)*p.pair/2

lemma trace_ok (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (hn : level (r 0) ≠ level (r 1)) : IntegralTrace (order r) := by
  rintro z ⟨hh,hi⟩
  have he : span4 r 1 := ⟨1,0,0,0,by simp⟩
  have hd : span4 r z := by simpa only [mul_one] using hh 1 he
  obtain ⟨a,b,c,d,h⟩ := hd
  have ht := (other_branch p.fx q.fx hn).1
  have h₁ : r 0+r 1+r 2+r 3=4092 := by linear_combination p.sum+q.sum+ht
  have h₂ : r 0^2+r 1^2+r 2^2+r 3^2=4093*4092+14328 := by
    linear_combination p.powers.1+q.powers.1+4093*ht
  have h₃ : r 0^3+r 1^3+r 2^3+r 3^3=16758278*4092+50268180 := by
    linear_combination p.powers.2+q.powers.2+16758278*ht
  apply int_of_rat (IsIntegral.sum z (fun i _ => hi i))
    (4*a+4092*b+(4093*4092+14328)*c+(16758278*4092+50268180)*d)
  rw [Fin.sum_univ_four,h,h,h,h]
  push_cast
  linear_combination (b:ℝ)*h₁+(c:ℝ)*h₂+(d:ℝ)*h₃



def other (r : Vec) := fun i => level (r i)-r i
def Xvec (r : Vec) := fun i => U (r i)
def Yvec (r : Vec) := fun i => W (r i)
def beta (r : Vec) (u v : ℤ) := fun i => (u:ℝ)-v*r i

open Quartic (stable_div)

lemma other_mem {r : Vec} (hr : ∀ i, f (r i)=0) : other r ∈ stable r := by
  let S := stable r
  have h := stable_root r hr
  have hh : (4*r^3-16370*r^2-26608*r+8369160 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.mul_mem (by exact_mod_cast natCast_mem S 4) (S.pow_mem h 3))
      (S.mul_mem (by exact_mod_cast natCast_mem S 16370) (S.pow_mem h 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 26608) h))
      (by exact_mod_cast natCast_mem S 8369160)
  have he := S.sub_mem (stable_div hh 2047) h
  convert! he using 1

lemma vectors_mem {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0) :
    Xvec z ∈ order r ∧ Yvec z ∈ order r := by
  let S := stable r
  have hD : (2*z+1 : Vec) ∈ S :=
    S.add_mem (S.mul_mem (by exact_mod_cast natCast_mem S 2) hz) S.one_mem
  have hW : (-181437134981-298026558839*z-12347734655*z^2+3033747*z^3 : Vec) ∈ S :=
    S.add_mem (S.sub_mem (S.sub_mem
      (S.neg_mem (by exact_mod_cast natCast_mem S 181437134981))
      (S.mul_mem (by exact_mod_cast natCast_mem S 298026558839) hz))
      (S.mul_mem (by exact_mod_cast natCast_mem S 12347734655) (S.pow_mem hz 2)))
      (S.mul_mem (by exact_mod_cast natCast_mem S 3033747) (S.pow_mem hz 3))
  have hi (i : Fin 4) := map_integral (x:=z i) (hf i)
  refine ⟨⟨?_,fun i => (hi i).1.1⟩,⟨?_,fun i => (hi i).2.1⟩⟩
  · convert! S.pow_mem (stable_div (S.pow_mem hD 2) 2047) 2 using 1
  convert! stable_div hW 65504 using 1

open Quartic (of_inverse)

lemma units {r : Vec} (hp : ∀ i, Opp (r i) (other r i)) :
    UnitAt (order r) (Xvec r) ∧ UnitAt (order r) (Yvec r) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := vectors_mem (stable_root r hr) hr
  have h' := vectors_mem (other_mem hr) (fun i => (hp i).fy)
  refine ⟨of_inverse h.1 h'.1 (fun i => (hp i).relative.1),
    of_inverse h.2 h'.2 (fun i => (hp i).relative.2)⟩

lemma unit_beta {r z : Vec} (hz : z ∈ stable r) (hf : ∀ i, f (z i)=0)
    (u v : ℤ) (he : form u v=1) : UnitAt (order r) (beta z u v) := by
  let S := order r
  have hmem : z ∈ S := ⟨hz,fun i => int_root (hf i)⟩
  have hm : beta z u v ∈ S := S.sub_mem (intCast_mem S u) (S.mul_mem (intCast_mem S v) hmem)
  let b := beta z u v
  let w : Vec := ((4*u^3-12276*u^2*v-18420*u*v^2+2088964*v^3:ℤ):Vec)-
    ((6*u^2-12276*u*v-9210*v^2:ℤ):Vec)*b+((4*u-4092*v:ℤ):Vec)*b^2-b^3
  have hw : w ∈ S := S.sub_mem (S.add_mem
    (S.sub_mem (intCast_mem _ _) (S.mul_mem (intCast_mem _ _) hm))
    (S.mul_mem (intCast_mem _ _) (S.pow_mem hm _))) (S.pow_mem hm _)
  apply of_inverse hm hw
  intro i
  have ht := hf i
  unfold f at ht
  unfold form at he
  simp only [w,b,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.intCast_apply,beta]
  push_cast
  linear_combination he-(v:ℝ)^4*ht

def quotient (r : Vec) (u v : ℤ) := beta r u v * (beta (other r) u v)⁻¹

lemma ratio_unit {r : Vec} (hp : ∀ i, Opp (r i) (other r i))
    (u v : ℤ) (he : form u v=1) :
    UnitAt (order r) (quotient r u v) ∧ ∀ i,
      log (quotient r u v i)=log ((u:ℝ)-v*r i)-log ((u:ℝ)-v*other r i) := by
  have hr (i : Fin 4) := (hp i).fx
  have h := unit_beta (stable_root r hr) hr u v he
  have h' := unit_beta (other_mem hr) (fun i => (hp i).fy) u v he
  refine ⟨⟨(order r).mul_mem h.1 h'.2.1,?_,fun i =>
    mul_ne_zero (h.2.2 i) (inv_ne_zero (h'.2.2 i))⟩,?_⟩
  · unfold quotient
    rw [mul_inv,inv_inv]
    exact (order r).mul_mem h.2.1 h'.1
  intro i
  change log (beta r u v i * (beta (other r) u v i)⁻¹)=_
  rw [Real.log_mul (h.2.2 i) (inv_ne_zero (h'.2.2 i)),Real.log_inv,← sub_eq_add_neg]
  rfl


lemma paired (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3)) :
    (∀ i, Opp (r i) (other r i)) ∧
    other r 0=r 2 ∧ other r 1=r 3 ∧ other r 2=r 0 ∧ other r 3=r 1 := by
  have ha : other r 0=r 2 := by unfold other;linear_combination -p.sum
  have hb : other r 1=r 3 := by unfold other;linear_combination -q.sum
  have hc : other r 2=r 0 := by unfold other;linear_combination -p.swap.sum
  have hd : other r 3=r 1 := by unfold other;linear_combination -q.swap.sum
  refine ⟨?_,ha,hb,hc,hd⟩
  intro i
  fin_cases i
  · exact ha.symm ▸ p
  · exact hb.symm ▸ q
  · exact hc.symm ▸ p.swap
  exact hd.symm ▸ q.swap


open Quartic (skew opposite_logs bounded_relation small_gap)

lemma beta_upper {u v a b : ℝ} (hv : 100000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hla : |a| ≤ 5000) (hlb : |b| ≤ 5000) :
    |u-v*b| ≤ |v|^2 := by
  have h := abs_add_le (u-v*a) (v*(a-b))
  rw [show u-v*a+v*(a-b)=u-v*b by ring,abs_mul] at h
  have ht := (abs_sub a b).trans (add_le_add hla hlb)
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
  nlinarith only [ha,h,hh,hv,sq_nonneg (|v|-100000)]


open Quartic (close_factor sizes log_diff)

lemma compare_point (u v : ℝ) {x y z t : ℝ}
    (hx : |u-v*x| ≤ 1) (hxy : 2 ≤ |x-y|) (hxz : 2 ≤ |x-z|) (hxt : 2 ≤ |x-t|)
    (hv : 10^500 < |v|) (hf : f x=0) (p : Opp y z) (hap : level y ≠ level x)
    (he : (u-v*x)*(u-v*y)*(u-v*z)*(u-v*t)=1)
    (hd : Separation (log (U y)) (log (W y)))
    {k : ℕ} (hk : 0 < k) (hl : k ≤ 10^12) (m n : ℤ)
    (hm : |(m:ℝ)| ≤ 10^16*log |v|) (hn : |(n:ℝ)| ≤ 10^16*log |v|)
    (hlin : (k:ℝ)*(log (u-v*y)-log (u-v*z))=(m:ℝ)*log (U y)+n*log (W y)) :
    False := by
  have hh := denom_large hv
  have hbp := small_gap hh hx hxy
  have hcp := small_gap hh hx hxz
  have htp := small_gap hh hx hxt
  have h₀ : |u-v*x| * |v|^2 ≤ 8 := by
    rw [sq]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hbp hcp (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    rw [← mul_assoc,← abs_mul,← abs_mul]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ |u-v*t| by linarith only [hh,htp])
      (abs_nonneg ((u-v*x)*(u-v*y)*(u-v*z)))
    rw [mul_one,← abs_mul,he,abs_one] at h
    exact h.trans (by norm_num)
  have hne := left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (ne_zero_of_eq_one he)))
  have hwide : 10^16*log |v| ≤ 10^28*log |v| := by
    linarith only [log_large_denom hv]
  exact cannot_approximate hd hv ((by norm_num : (1:ℝ) ≤ 2).trans hxy)
    ((by norm_num : (1:ℝ) ≤ 2).trans hxz) p.distinct hne h₀ (k:=4) (by decide) (by decide)
    hk hl (by simpa only [Nat.cast_ofNat] using cross_log hf p hap)
    m n (hm.trans hwide) (hn.trans hwide) hlin



lemma relation (r : Vec) (p : Opp (r 0) (r 2)) (q : Opp (r 1) (r 3))
    (ha : level (r 0) ≠ level (r 1)) (hg : ∀ i, Good (r i))
    (hd : 1 ≤ |log (U (r 0))*log (W (r 1))-log (W (r 0))*log (U (r 1))|)
    (u v : ℤ) (he : form u v=1) (hl : 1 ≤ log |(v:ℝ)|)
    (hb : ∀ i, |log (beta r u v i)| ≤ 10*log |(v:ℝ)|) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 10^12 ∧ ∃ m n : ℤ,
      |(m:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧ |(n:ℝ)| ≤ 10^16*log |(v:ℝ)| ∧
      (k:ℝ)*(log (beta r u v 0)-log (beta r u v 2))=(m:ℝ)*log (U (r 0))+n*log (W (r 0)) ∧
      (k:ℝ)*(log (beta r u v 1)-log (beta r u v 3))=(m:ℝ)*log (U (r 1))+n*log (W (r 1)) := by
  obtain ⟨hp,h₀,h₁,h₂,h₃⟩ := paired r p q
  obtain ⟨hX,hY⟩ := units hp
  obtain ⟨hV,hh⟩ := ratio_unit hp u v he
  let Z := quotient r u v
  have h0 : log (Z 0)=log (beta r u v 0)-log (beta r u v 2) := by
    simp only [Z,hh,h₀,beta]
  have h1 : log (Z 1)=log (beta r u v 1)-log (beta r u v 3) := by
    simp only [Z,hh,h₁,beta]
  have h2 : log (Z 2)=log (beta r u v 2)-log (beta r u v 0) := by
    simp only [Z,hh,h₂,beta]
  have h3 : log (Z 3)=log (beta r u v 3)-log (beta r u v 1) := by
    simp only [Z,hh,h₃,beta]
  have hx : skew (fun i => log (Xvec r i)) :=
    ⟨opposite_logs (.inl p.relative.1),opposite_logs (.inl q.relative.1)⟩
  have hy : skew (fun i => log (Yvec r i)) :=
    ⟨opposite_logs (.inl p.relative.2),opposite_logs (.inl q.relative.2)⟩
  have hz : skew (fun i => log (Z i)) := by
    exact ⟨show log (Z 0)+log (Z 2)=0 by rw [h0,h2];ring,
      show log (Z 1)+log (Z 3)=0 by rw [h1,h3];ring⟩
  have hmag (i : Fin 4) : |log (Z i)| ≤ 20*log |(v:ℝ)| := by
    fin_cases i
    · exact h0.symm ▸ log_diff (hb 0) (hb 2)
    · exact h1.symm ▸ log_diff (hb 1) (hb 3)
    · exact h2.symm ▸ log_diff (hb 2) (hb 0)
    exact h3.symm ▸ log_diff (hb 3) (hb 1)
  obtain ⟨k,hk,hk',m,n,hm,hn,hlin⟩ := bounded_relation (order r) (trace_ok r p q ha)
    (Xvec r) (Yvec r) Z hX hY hV hx hy hz (fun i => (hg i).1)
    (fun i => (hg i).2.1) hd _ hl hmag
  refine ⟨k,hk,hk',m,n,hm,hn,?_,?_⟩
  · rw [← h0];exact hlin 0
  rw [← h1];exact hlin 1


set_option maxHeartbeats 1700000 in
theorem no_point (u v : ℤ) (hv : 10^500 < |v|)
    (hu : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1) : False := by
  obtain ⟨a,b,c,d,h⟩ := quartet
  let r : Vec := ![a,b,c,d]
  have hr (i : Fin 4) : f (r i)=0 := by
    fin_cases i;exact h.p.fx;exact h.q.fx;exact h.p.fy;exact h.q.fy
  have hg (i : Fin 4) : Good (r i) := by
    fin_cases i;exact h.ga;exact h.gb;exact h.gc;exact h.gd
  let V := beta r u v
  let Q := |(v:ℝ)|
  have hq : 10^500 < Q := by
    have h' : ((10^500:ℤ):ℝ) < ((|v|:ℤ):ℝ) := Int.cast_lt.mpr hv
    rw [Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at h'
    exact h'
  have hl := log_large_denom hq
  have hq' : 100000 ≤ Q := by
    exact (show (100000:ℝ) ≤ 10^5 by norm_num).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 5 ≤ 500)).trans hq.le)
  have hf : form u v=1 := by unfold form;exact_mod_cast hu
  have hp : V 0*V 1*V 2*V 3=1 := (factor_four h.p h.q h.apart u v).trans hf
  have hh := close_factor hp
  obtain ⟨t,h₀,h₁⟩ : ∃ t : ℝ, |t| ≤ 5000 ∧ |(u:ℝ)-v*t| ≤ 1 := by
    rcases hh with hh|hh|hh|hh
    · exact ⟨a,h.ba,hh⟩
    · exact ⟨b,h.bb,hh⟩
    · exact ⟨c,h.bc,hh⟩
    exact ⟨d,h.bd,hh⟩
  have hV := unit_beta (stable_root r hr) hr u v hf
  have hub (i : Fin 4) : log (V i) ≤ 2*log Q := by
    have hroot : |r i| ≤ 5000 := by fin_cases i;exact h.ba;exact h.bb;exact h.bc;exact h.bd
    have he : |V i| ≤ Q^2 := beta_upper hq' h₁ h₀ hroot
    have ht := Real.log_le_log (abs_pos.mpr (hV.2.2 i)) he
    rw [Real.log_abs,Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    exact ht
  obtain ⟨k,hk,hk',m,n,hm,hn,ha,hb⟩ :=
    relation r h.p h.q h.apart hg h.det u v hf hl (sizes hp hub hl)
  have flip {x y : ℝ} (he : 2 ≤ |x-y|) : 2 ≤ |y-x| := by rw [abs_sub_comm];exact he
  rcases hh with hh|hh|hh|hh
  · have he : V 0*V 1*V 3*V 2=1 := by linear_combination hp
    exact compare_point u v (x:=a) (y:=b) (z:=d) (t:=c) hh h.ab h.ad h.ac
      hq h.p.fx h.q h.apart.symm he h.second hk hk' m n hm hn hb
  · have he : V 1*V 0*V 2*V 3=1 := by linear_combination hp
    exact compare_point u v (x:=b) (y:=a) (z:=c) (t:=d) hh (flip h.ab) h.bcGap h.bdGap
      hq h.q.fx h.p h.apart he h.first hk hk' m n hm hn ha
  · have he : V 2*V 1*V 3*V 0=1 := by linear_combination hp
    exact compare_point u v (x:=c) (y:=b) (z:=d) (t:=a) hh (flip h.bcGap) h.cd (flip h.ac)
      hq h.p.fy h.q (by rw [← h.p.same];exact h.apart.symm) he h.second hk hk' m n hm hn hb
  have he : V 3*V 0*V 2*V 1=1 := by linear_combination hp
  exact compare_point u v (x:=d) (y:=a) (z:=c) (t:=b) hh (flip h.ad) (flip h.cd) (flip h.bdGap)
    hq h.q.fy h.p (by rw [← h.q.same];exact h.apart) he h.first hk hk' m n hm hn ha


end Wide

namespace D2047
open QuadraticAlgebra

open D127 (line_point norm_bounds clear_power scalar_cancel drop_coprime)

lemma flip_dvd {x : ℤ} {a : (QuadraticAlgebra ℤ (-512) 1)} (h : algebraMap ℤ _ x ∣ a) :
    algebraMap ℤ _ x ∣ star a := by
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp h
  rw [algebraMap_dvd_iff,re_star,im_star]
  simpa using And.intro (dvd_add hr hi) hi

/-- A single linear congruence suffices even without trace one.
Both uses of coprimality are essential at the second extraction. -/
lemma product_coords (α : (QuadraticAlgebra ℤ (-512) 1)) (ha : IsCoprime α (star α))
    (X u v : ℤ) (hn : X ∣ α.norm) (hl : X ∣ v*α.re-α.im*u) :
    let η : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
    algebraMap ℤ _ X ∣ η*star α ∧ X ∣ η.norm := by
  let η : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
  let z := η*star α
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-512) 1)
  have hi : X ∣ z.im := by
    rw [show z.im=v*α.re-α.im*u by simp only [z,η,im_mul,re_star,im_star];ring]
    exact hl
  have h₁ : C X ∣ α*z := by
    rw [show α*z=η*C α.norm by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right (map_dvd C hn) _
  have h₂ : C X ∣ z-C z.re := by
    rw [algebraMap_dvd_iff]
    simp [C,hi]
  have h₃ : C X ∣ α*C z.re := by
    have h := dvd_sub h₁ (dvd_mul_of_dvd_right h₂ α)
    rwa [mul_sub,sub_sub_cancel] at h
  have h₄ := flip_dvd h₃
  rw [star_mul,show star (C z.re) = C z.re by ext <;> simp [C],mul_comm] at h₄
  have hd : C X ∣ z := (sub_add_cancel z (C z.re)) ▸
    dvd_add h₂ (drop_coprime ha h₃ h₄)
  refine ⟨hd,?_⟩
  apply (algebraMap_dvd_iff_dvd (a:=(-512:ℤ)) (b:=(1:ℤ))).mp
  change C X ∣ C η.norm
  have hb : C X ∣ (star α)*C η.norm := by
    rw [show (star α)*C η.norm=star η*z by unfold C z;rw [algebraMap_norm_eq_mul_star];ring]
    exact dvd_mul_of_dvd_right hd _
  have hh := flip_dvd hb
  rw [star_mul,star_star,show star (C η.norm)=C η.norm by ext <;> simp [C],mul_comm] at hh
  exact drop_coprime ha hh hb



/-! ## The extra ramified prime in discriminant -2047

Reduce the trace modulo 89. The fourth power of the trace is fixed
for both extractions, even if the first square occurs with a minus sign.
This excludes a nonreal residual and also the scalars divisible by 23.
-/

abbrev A := QuadraticAlgebra ℤ (-512) 1

def tau (x : A) : ZMod 89 := ((2*x.re+x.im:ℤ) : ZMod 89)

lemma tau_mul (x y : A) : 2*tau (x*y)=tau x*tau y := by
  unfold tau
  rw [re_mul,im_mul]
  push_cast
  have hd : (2047:ZMod 89)=0 := by decide +kernel
  linear_combination -(x.im:ZMod 89)*y.im*hd

lemma tau_square (x : A) : (tau x)^2=2*tau (x^2) := by
  rw [sq,sq,tau_mul]

lemma tau_seed (x : A) (hx : x.re-1023*x.im=1) : tau x=2 := by
  have he : 2*x.re+x.im=2+2047*x.im := by linear_combination 2*hx
  unfold tau
  rw [he]
  push_cast
  rw [show (2047:ZMod 89)=0 by decide +kernel,zero_mul,add_zero]

lemma tau_root (x y : A) (hx : tau x=2) (h : x=y^2 ∨ x= -(y^2)) :
    (tau y)^4=16 := by
  rw [show 4=2*2 by decide,pow_mul,tau_square]
  rcases h with h|h
  · rw [← h,hx];norm_num
  have hh : tau (-y^2)= -(tau (y^2)) := by
    unfold tau
    rw [re_neg,im_neg,show 2* -(y^2).re+ -(y^2).im= -(2*(y^2).re+(y^2).im) by ring,Int.cast_neg]
  rw [h,hh] at hx
  rw [neg_eq_iff_eq_neg.mp hx]
  norm_num

lemma tau_excludes (α δ z : A) (hα : tau α ^ 4=16) (h : z^2=α*δ) :
    let t := 2*δ.re+δ.im
    t^2≠33^2 ∧ t^2≠46^2 ∧ t^2≠92^2 := by
  have hr : (tau z)^8=16*((tau δ)^2)^2 := by
    rw [show 8=2*4 by decide,pow_mul,tau_square,h,tau_mul,mul_pow,hα,← pow_mul]
  have bad : ∀ b : ZMod 89, b^8≠16*(33^2)^2 ∧ b^8≠16*(46^2)^2 ∧ b^8≠16*(92^2)^2 :=
    by decide +kernel
  have hb := bad (tau z)
  rw [hr] at hb
  unfold tau at hb
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro he
    apply hb.1
    rw [← Int.cast_pow,he,Int.cast_pow,Int.cast_ofNat]
  · intro he
    apply hb.2.1
    rw [← Int.cast_pow,he,Int.cast_pow,Int.cast_ofNat]
  intro he
  apply hb.2.2
  rw [← Int.cast_pow,he,Int.cast_pow,Int.cast_ofNat]

set_option maxHeartbeats 2600000 in
lemma small_residual (α δ z : A) (hα : tau α ^ 4=16) (he : z^2=α*δ)
    (c : ℤ) (hc : 1 ≤ c) (hle : c ≤ 47) (hd : δ.norm=c^2) :
    (δ.re=c ∨ δ.re= -c) ∧ δ.im=0 ∧ ¬(23:ℤ) ∣ c := by
  obtain ⟨h33,h46,h92⟩ := tau_excludes α δ z hα he
  let t := 2*δ.re+δ.im
  have ht : t^2+2047*δ.im^2=4*c^2 := by unfold t;rw [← hd,norm_def];ring
  have hhi : |δ.im| ≤ 2 := by
    rw [abs_le]
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg t]
  have hht : |t| ≤ 94 := by
    rw [abs_le]
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg δ.im]
  have chk : ∀ i : Fin 47, ∀ j : Fin 3, ∀ k : Fin 95,
      let a := (i.val:ℤ)+1
      let b := (j.val:ℤ)
      let r := (k.val:ℤ)
      r^2+2047*b^2=4*a^2 → r^2≠33^2 → r^2≠46^2 → r^2≠92^2 →
        b=0 ∧ ¬(23:ℤ) ∣ a := by decide +kernel
  have h := chk ⟨(c-1).toNat,by omega⟩ ⟨δ.im.natAbs,by apply (Nat.cast_lt (α:=ℤ)).mp;rw [Int.natCast_natAbs,Nat.cast_ofNat];omega⟩ ⟨t.natAbs,by apply (Nat.cast_lt (α:=ℤ)).mp;rw [Int.natCast_natAbs,Nat.cast_ofNat];omega⟩
  dsimp only at h
  rw [show (((c-1).toNat:ℕ):ℤ)+1=c by omega,Int.natCast_natAbs,
    Int.natCast_natAbs,sq_abs,sq_abs] at h
  obtain ⟨hi,hc'⟩ := h ht h33 h46 h92
  have hi' : δ.im=0 := abs_eq_zero.mp hi
  rw [norm_def,hi'] at hd
  have hs : δ.re^2=c^2 := by simpa [sq] using hd
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hs,hi',hc'⟩

lemma prime_square {p : ℕ} (hp : p.Prime) (hle : p ≤ 47) (h23 : p ≠ 23) (z : (QuadraticAlgebra ℤ (-512) 1))
    (hd : algebraMap ℤ _ (p:ℤ) ∣ z^2) : algebraMap ℤ _ (p:ℤ) ∣ z := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hs : ¬(p:ℤ) ∣ (2047:ℤ) := by
    intro hd'
    have hh : p ∣ 23*89 := by
      rw [show 23*89=2047 by decide]
      exact_mod_cast hd'
    rcases hp.dvd_mul.mp hh with h|h
    · exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23)).mp h)
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 89)).mp h
    omega
  have hn : (p:ℤ) ∣ z.norm := by
    obtain ⟨a,ha⟩ := hd
    have h := congrArg QuadraticAlgebra.norm ha
    rw [map_pow,map_mul,QuadraticAlgebra.norm_algebraMap] at h
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,h⟩
  obtain ⟨hr,hi⟩ := algebraMap_dvd_iff.mp hd
  have ht : (p:ℤ) ∣ 2*z.re+z.im := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show (2*z.re+z.im)^2=(2*(z^2).re+(z^2).im)+2*z.norm by
      simp [sq,norm_def];ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hr _) hi) (dvd_mul_of_dvd_right hn _)
  have hb : (p:ℤ) ∣ z.im := by
    have hh : (p:ℤ) ∣ 2047*z.im^2 := by
      rw [show 2047*z.im^2=4*z.norm-(2*z.re+z.im)^2 by rw [norm_def];ring]
      exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_pow ht (by decide : (2:ℕ)≠0))
    exact hpi.dvd_of_dvd_pow ((hpi.dvd_or_dvd hh).resolve_left hs)
  have ha : (p:ℤ) ∣ z.re := by
    apply hpi.dvd_of_dvd_pow (n:=2)
    rw [show z.re^2=z.norm-z.im*(z.re+512*z.im) by rw [norm_def];ring]
    exact dvd_sub hn (dvd_mul_of_dvd_left hb _)
  exact algebraMap_dvd_iff.mpr ⟨ha,hb⟩


/-- Remove a rational factor at most 47 from a square of a primitive element. -/
lemma remove_scalar (α : (QuadraticAlgebra ℤ (-512) 1)) (ha : IsCoprime α (star α)) (c : ℕ)
    (hc : 0 < c) (hle : c ≤ 47) (hr : ¬ 23 ∣ c) (z : (QuadraticAlgebra ℤ (-512) 1))
    (he : z^2=α*algebraMap ℤ _ (c:ℤ)) : ∃ w : (QuadraticAlgebra ℤ (-512) 1), α=w^2 := by
  induction c using Nat.strong_induction_on generalizing z with
  | h c ih =>
    by_cases hc1 : c=1
    · exact ⟨z,by simpa [hc1] using he.symm⟩
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hc1
    let C := algebraMap ℤ (QuadraticAlgebra ℤ (-512) 1)
    have hd : C (p:ℤ) ∣ z^2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (map_dvd C (show (p:ℤ) ∣ c by exact_mod_cast hpc)) _
    obtain ⟨v,hv⟩ := prime_square hp ((Nat.le_of_dvd hc hpc).trans hle) (by rintro rfl;exact hr hpc) z hd
    rw [hv,mul_pow,← map_pow] at he
    have h₁ : C ((p:ℤ)^2) ∣ α*C (c:ℤ) := ⟨_,he.symm⟩
    have h₂ := flip_dvd h₁
    rw [star_mul,show star (C (c:ℤ))=C (c:ℤ) by ext <;> simp [C],mul_comm] at h₂
    have h₃ : (p:ℤ)^2 ∣ (c:ℤ) := algebraMap_dvd_iff_dvd.mp (drop_coprime ha h₁ h₂)
    obtain ⟨d,hd⟩ : p^2 ∣ c := by exact_mod_cast h₃
    have hpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd;omega)
    have hlt : d < c := by
      rw [hd]
      exact lt_mul_of_one_lt_left hpos (by nlinarith [hp.two_le])
    rw [hd,Nat.cast_mul,Nat.cast_pow,map_mul,mul_left_comm α] at he
    have hr' : ¬23 ∣ d := fun h => hr (hd.symm ▸ dvd_mul_of_dvd_right h (p^2))
    exact ih d hlt hpos (by omega) hr' v (scalar_cancel
      (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) he)


lemma extract_sign (α : A) (ht : tau α ^ 4=16) (ha : IsCoprime α (star α)) {X : ℕ} (hx : 0 < X)
    (hn : α.norm=(X:ℤ)^2) : ∃ w : (QuadraticAlgebra ℤ (-512) 1), α=w^2 ∨ α= -(w^2) := by
  obtain ⟨u,v,hne,hu,hv,hl⟩ := line_point X (Nat.sqrt 512) hx (by decide +kernel) α.re α.im
  let η : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
  have hn' : (X:ℤ) ∣ α.norm := by rw [hn];exact dvd_pow_self _ two_ne_zero
  obtain ⟨hprod,c,hc⟩ := product_coords α ha X u v hn' hl
  have hη : η.norm=c*X := hc.trans (mul_comm _ _)
  have hb := norm_bounds 512 (by decide) X u v hne hu hv
  have hz : u^2+u*v+((512:ℕ):ℤ)*v^2=c*X := by
    rw [← hη]
    dsimp only [η,norm_def]
    ring
  rw [hz] at hb
  have hx' : (0:ℤ) < X := by exact_mod_cast hx
  have hpos := pos_of_mul_pos_left hb.1 hx'.le
  have hle := le_of_mul_le_mul_right hb.2 hx'
  rw [show Nat.sqrt 512=22 by decide +kernel] at hle
  norm_num at hle
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-512) 1)
  have hnorm : α*star α=C (X:ℤ)^2 := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_pow]
  obtain ⟨δ,hδ⟩ := clear_power (by decide : (0:ℕ)<2) α (star α) (C X) η ha
    (by rw [hnorm]) hprod
  have hmul : η^2=α*δ := by
    apply scalar_cancel (pow_ne_zero 2 hx'.ne')
    rw [map_pow]
    change C (X:ℤ)^2*η^2=C (X:ℤ)^2*(α*δ)
    linear_combination α*hδ - η^2*hnorm
  have h := congrArg QuadraticAlgebra.norm hmul
  rw [map_pow,map_mul,hn,hη,mul_pow] at h
  have hd : δ.norm=c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx'.ne')
    rw [← h,mul_comm]
  obtain ⟨hs,hi,h23⟩ := small_residual α δ η ht hmul c (by omega) hle hd
  have her : δ=C δ.re := by ext <;> simp [C,hi]
  rw [her] at hmul
  rcases hs with hs|hs
  · rw [hs] at hmul
    obtain ⟨w,hw⟩ := remove_scalar α ha c.toNat (by omega) (by omega) (by omega) η
      (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
    exact ⟨w,.inl hw⟩
  rw [hs,map_neg,mul_neg,← neg_mul] at hmul
  have ha' : IsCoprime (-α) (star (-α)) := by rw [star_neg];exact ha.neg_left.neg_right
  obtain ⟨w,hw⟩ := remove_scalar (-α) ha' c.toNat (by omega) (by omega) (by omega) η
    (by rw [Int.toNat_of_nonneg hpos.le];exact hmul)
  exact ⟨w,.inr (by rw [← hw,neg_neg])⟩

/-- The sign of y can be chosen so that y=1+1024h. -/
lemma orientation {T y : ℤ} (he : 2048*T - 2047*y^2 = 1) :
    ∃ h : ℤ, T = 1 + 2047*h + 1048064*h^2 := by
  have hodd : ¬ (2:ℤ) ∣ y := by
    intro hy
    have := dvd_pow hy (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨Y,hY,j,hj⟩ : ∃ Y : ℤ, Y^2 = y^2 ∧ (4:ℤ) ∣ Y-1 := by
    by_cases h : (4:ℤ) ∣ y-1
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  have hy : Y = 4*j+1 := by omega
  have hd : (1024:ℤ) ∣ (Y-1)*(2*j+1) := by
    refine ⟨Y^2-T,?_⟩
    rw [← hY] at he
    rw [hy] at he ⊢
    linarith only [he]
  have hc : IsCoprime (2:ℤ) (2*j+1) := ⟨-j,1,by ring⟩
  have hc' : IsCoprime ((2:ℤ)^10) (2*j+1) := hc.pow_left
  norm_num at hc'
  obtain ⟨h,hh⟩ := hc'.dvd_of_dvd_mul_right hd
  have hY' : Y = 1024*h+1 := by omega
  rw [← hY,hY'] at he
  refine ⟨h,?_⟩
  linarith only [he]

set_option maxHeartbeats 1300000 in
lemma trace_form (z : (QuadraticAlgebra ℤ (-512) 1)) :
    (z^4).re-1023*(z^4).im=z.re^4-4092*z.re^3*z.im-9210*z.re^2*z.im^2+
      2088964*z.re*z.im^3+1308161*z.im^4 := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

lemma fourth {X : ℕ} (hx : 0 < X) (α : (QuadraticAlgebra ℤ (-512) 1))
    (ha : α.re-1023*α.im=1) (hn : α.norm=(X:ℤ)^4) :
    ∃ z : (QuadraticAlgebra ℤ (-512) 1), z.norm=(X:ℤ) ∧ (z^4).re-1023*(z^4).im=1 := by
  have hc : IsCoprime α (star α) := by
    refine ⟨⟨0,1⟩,⟨1,-1⟩,?_⟩
    ext <;> simp;linarith
  have he : α.norm=((X^2:ℕ):ℤ)^2 := by rw [hn,Nat.cast_pow];ring
  have ht := tau_seed α ha
  obtain ⟨β,hβ⟩ := extract_sign α (by rw [ht];norm_num) hc (by positivity : 0 < X^2) he
  have hb : IsCoprime β (star β) := by
    have h₁ : β ∣ α := by
      rcases hβ with h|h <;> rw [h] <;> simp [sq]
    obtain ⟨v,hv⟩ := h₁
    exact hc.mono ⟨_,hv⟩ ⟨star v,by rw [hv,star_mul,mul_comm]⟩
  have pos (z : (QuadraticAlgebra ℤ (-512) 1)) : 0 ≤ z.norm := by
    rw [norm_def]
    nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
  have hb' : β.norm=(X:ℤ)^2 := by
    have hh : β.norm^2=((X:ℤ)^2)^2 := by
      rw [Nat.cast_pow] at he
      rcases hβ with h|h
      · rwa [h,map_pow] at he
      rwa [h,QuadraticAlgebra.norm_neg,map_pow] at he
    nlinarith only [hh,pos β,sq_nonneg (X:ℤ)]
  obtain ⟨z,hz⟩ := extract_sign β (tau_root α β ht hβ) hb hx hb'
  have heq : z.norm^2=(X:ℤ)^2 := by
    rcases hz with h|h
    · rwa [h,map_pow] at hb'
    rwa [h,QuadraticAlgebra.norm_neg,map_pow] at hb'
  refine ⟨z,by nlinarith only [heq,pos z,(Nat.cast_nonneg X : (0:ℤ) ≤ X)],?_⟩
  have h4 : β^2=z^4 := by rcases hz with h|h <;> rw [h] <;> ring
  rw [h4] at hβ
  rcases hβ with h|h
  · rwa [h] at ha
  rw [h,re_neg,im_neg] at ha
  have hneg : z.re^4-4092*z.re^3*z.im-9210*z.re^2*z.im^2+
      2088964*z.re*z.im^3+1308161*z.im^4 = -1 := by
    rw [← trace_form z]
    linarith only [ha]
  have hmod : (4:ℤ) ∣ (z.re^2+z.im^2)^2+1 := by
    refine ⟨1023*z.re^3*z.im+2303*z.re^2*z.im^2-522241*z.re*z.im^3-327040*z.im^4,?_⟩
    linear_combination hneg
  have bad : ∀ x : ℤ, ¬ (4:ℤ) ∣ x^2+1 := by
    intro x hd
    have ht := Int.mod_modEq x 4
    have he' := ((ht.pow 2).add (Int.ModEq.refl 1)).trans (Int.modEq_zero_iff_dvd.mpr hd)
    have : 0 ≤ x%4 := by omega
    have : x%4 < 4 := by omega
    interval_cases x%4 <;> norm_num [Int.ModEq] at he'
  exact (bad _ hmod).elim

theorem quartic_form {x y : ℕ} (hx : 1 < x) (h : 2047*y^2+1=2048*x^4) :
    ∃ u v : ℤ, u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1 ∧
      (x:ℤ)=u^2+u*v+512*v^2 := by
  have he : 2048*(x:ℤ)^4-2047*(y:ℤ)^2=1 := by
    have hh : 2047*(y:ℤ)^2+1=2048*(x:ℤ)^4 := by exact_mod_cast h
    linarith
  obtain ⟨k,hk⟩ := orientation he
  let α : (QuadraticAlgebra ℤ (-512) 1) := ⟨1+1023*k,k⟩
  have ht : α.re-1023*α.im=1 := by simp [α]
  have hn : α.norm=(x:ℤ)^4 := by
    dsimp only [α,norm_def]
    linear_combination -hk
  obtain ⟨z,hnz,hz⟩ := fourth (by omega : 0 < x) α ht hn
  exact ⟨z.re,z.im,by rw [← trace_form z];exact hz,by rw [← hnz,norm_def];ring⟩

/-- Reconstruct the full integral equation from the binary form. -/
theorem restore (u v : ℤ)
    (h : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1) :
    let z : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
    2048*(u^2+u*v+512*v^2)^4-2047*(1+1024*(z^4).im)^2=1 := by
  let z : (QuadraticAlgebra ℤ (-512) 1) := ⟨u,v⟩
  have ht : (z^4).re-1023*(z^4).im=1 := (trace_form z).trans h
  have hn : u^2+u*v+512*v^2=z.norm := by simp [z,norm_def];ring
  change 2048*(u^2+u*v+512*v^2)^4-2047*(1+1024*(z^4).im)^2=1
  rw [hn,← map_pow,norm_def,show (z^4).re = 1+1023*(z^4).im by linarith only [ht]]
  ring


end D2047

/-!
# Finite denominator certificates for integral binary quartics

For x,y positive integers one weighted denominator is r*x+s*y.
A positive-coefficient test excludes x ≤ k*y. The coordinates at
the next step are y and x-k*y. Only the list of k's is provided.
-/
namespace WideCones

open QuarticCones (form clear clear_sound check check_sound)

def pathA : List ℕ := [
    0,1,1,2,8,1,1,15,2,1,1,2,1,5,2,2,1,1,1,1,4,1,2,1,2,1,7,2,3,8,4,2,1,
    11,1,1,1,1,1,1,4,1,2,1,3,2,1,1,1,2,6,1,3,2,2,1,15,4,1,1,2,1,1,2,1,2,
    1,5,1,9,2,2,1,1,1,7,31,5,1,7,3,1,10,2,6,1,1,1,6,6,21359,30,1,1,1,1,2,1,2,
    2,3,1,11,5,5,6,8,1,370,1,10,6,12,2,16,1,35,10,1,1,21,3,5,1,1,1,2,1,1,4,3,2,
    11,2,11,1,1,7,12,19,1,1,12,2,1,1,5,2,2,5,1,3,1,4,2,1,3,1,1,1,1,1,1,1,1,
    5,1,3,1,1,1,1,16,1,2,4,2,58,1,6,1,3,1,2,2,4,1,1,1,23,1,1,2,4,7,8,4,5,
    1,4,2,141,1,20,1,2,39,1,4,1,131,1,3,1,118,1,4,2,3,96,1,4,1,3,1,1,5,3,67,1,1,
    8,1,1,2,1,1,1,1,1,1,13,10,1,2,34,3,2,1,1,3,1,2,1,3,1,2,1,1,22,1,2,4,2,
    4,1,1,1,1,1,2,1,3,2,1,1,9,4,1,1,2,1,3,4,2,3,1,4,3,10,2,1,10,4,7,1,1,
    27,1,15,8,16,3,7,1,4,14,3,8,1,1,2,62,5,22,1,1,1,1,2,1,5,1,2,1,2,21,1,2,1,
    3,1,13,1,100,12,16,1,16,1,1,6,2,2,1,2,12,4,2,1,1,1,3,7,47,1,12,1,23,5,11,1,1,
    1,1,7,2,1,90,1,2,6,1,5,1,4,2,1,1,1,1,3,1,235,1,3,1,28,2,11,1,43,2,1,1,1,
    2,10,1,1,1,13,3,157,1,2,6,1,51,1,3,1,5,4,1,1,1,85,1,4,41,2,2,1,1,1,1,18,1,
    9,2,12,1,1,2,1,10,2,1,2,1,1,2,19,31,1,4,2,1,38,2,1,23,6,1,8,2,1,59,42,1,3,
    3,3,2,1,1,3,1,2,2,4,3,1,7,1,1,2,6,5,1,1,1,1,1,1,2,3,2,3,2,4,1,2,2,
    1,10,2,2,3,14,4,4,1,2,1,3,1,1,1,6,5,7,2,2,2,2,2,4,6,1,6,1,1,10,1,75,4,
    1,1,3,1,1,1,5,8,1,1,12,1,113,3,2,41,4,13,4,1,37,1,67,2,1,2,1,1,1,1,2,3,4,
    3,2,1,17,3,1,1,35,20,8,1,2,1,1,3,1,2,2,4,4,1,1,1,28,1,2,9,6,3,1,83,1,6,
    21,1,1,4,3,1,3,13,1,1,8,2,634,1,1,6,1,1,6,1,47,1,9,1,4,2,1,1,2,6,1,1,1,
    3,1,1,3,1,1,4,1,2,1,2,6,1,10,2,1,26,3,1,3,2,12,1,1,1,8,1,2,5,1,14,1,1,
    1,1,1,1,4,1,6,4,1,127,1,4,3,8,1,1,1,5,1,1,1,1,1,12,4,1,2,3,1,2,2,1,1,
    1,8,2,335,1,1,1,2,2,4,2,2,3,2,2,1,2,1,1,1,3,10,1,28,73,1,2,1,1,42,10,1,1,
    9,1,11,1,2,2,6,1,3,35,3,2,3,2,2,94,30,4,6,1,2,1,2,5,3,3,1,12,1,1,1,1,1,
    12,2,1,1,1,1,23,1,2,1,53,2,7,2,9,3,2,5,13,1,3,2,9,2,1,2,1,1,1,3,12,1,2,
    1,2,5,1,4,1,2,1,10,26,1,2,3,1,3,2,2,1,2,4,2,1,54,1,1029,1,4,5,2,3,1,2,4,
    1,4,5,4,5,1,1,3,1,19,1,5,1,4,7,5,4,6,1,1,2,37,1,2,76,5,3,1,3,5,3,314,2,
    1,4,1,1,1,2,4,3,4,1,4,3,6,1,14,12,1,1,1,1,3,1,1,2,1,7,13,3,1,1,2,8,1,
    1,2,2,1,1,5,1,4,22,3,6,2,2,1,1,1,158,1,2,3,18,10,5,4,1,2,3,7,1,2,4,1,12,
    2,10,1,1,6,1,2,3,1,23,1,2,9,2,3,1,2,4,5,7,2,1,3,2,5,203,1,43,2,1,1,1,1,
    6,1,67,36,1,7,4,58,5,3,1,4,1,2,4]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathA_path : check (10^500) pathA 2767649 6475368 3109080 (-2141536) (-1542896) 1 1 = true := by decide +kernel

def pathB : List ℕ := [
    1,1,1,1,818,2,2,7,1,1,1,1,1,3,3,2,7,6,1,1,2,5,1,40653,1,8,1,33,1,2,328,3,1,
    11,1,1,1,6,9,1,1,5,11,9,1,22,1,8,4,2,1,3,2,2,2,1,1,2,2,7,5,1,1,3,2,7,
    24,10,3,22,5,1,1,1,1,1,1,1,1,2,6,1,40,1,1,3,6,1,1,1,2,1,5,1,3,1,1,6,1,
    1,1,3,1,2,1,1,1,1,11,1,7,11,4,2,2,1,3,3,5,1,4,1,1,1,122,1,1,2,3,17,6,1,
    1,1,9,6,27,1,1,1,4,3,1,1,2,1,2,1,2,1,1,3,6,1,132,23,1,3,1,1,9,1,1,36,2,
    2,17,1,3,2,1,10,1,4,5,1,2,5,7,2,2,4,3,1,1,16,4,2,2,4,15,1,4,23,1,2,4,14,
    1,1,6,1,1,1,2,3,1,4,23,1,5,7,1,1,1,13,5,16,1,1,1,1,2,2,1,5,4,1,1,1,1,
    1,5,3,5,6,1,14,11,1,2,1,3,3,1,52,1,2,17,2,2,1,1127,1,8,1,26,9,1,1,1,1,1,7,
    1,1,4,1,4,2,2,1,15,4,1,1,10,9,2,1,112,1,27,1,3,1,1,5,21,2,15,1,6,47,1,4,1,
    2,33,5,10,1,2,2,3,1,16,1,1,1,3,2,1,1,1,1,1,2,19,1,3,2,2,3,6,3,1,35,4,2,
    1,1,1,1,6,1,4,13,3,6,12,2,1,2,113,1,151,1,4,1,1,1,2,1,2,2,3,4,5,1,10,2,2,
    6,1,1,2,7,9,1,6,2,1,1,1,1,1,1,10,6,4,1,1,9,1,4,2,1,1,7,4,1,12,1,1,3,
    1,2,1,3,8,1,1,1,17,2,1,1,12,2,9,1,5,1,4,7,10,1,1,1,1,1,2,1,2,2,1,1,3,
    4,1,1,4,1,24,1,11,1,3,2,1,27,2,3,2,1,3,2,1,1,6,1,6,1,1,60,1,2,1,5,84,14,
    6,5,2,1,20,2,2,4,10,1,5,1,1,88,3,2,4,1,5,5,2,1,26,4,1,1,2,77,5,39,1,1,2,
    16,1,8,1,2,11,2,2,1,1,7,1,1,1,3,1,1,2,56,1,5,10,3,13,1,8,1,10,2,2,2,1,1,
    6,2,5,1,6,13,10,23,1,1,2,1,1,17,3,1,1,4,6,1,1,1,822,7,1,1,7,1,1,1,44,1,2,
    1,1,2,5,3,9,1,1,6,1,57,1,2,2,1,1,2,12,3,6,2,1,4,15,3,3,13,8,2,4,1,1,2,
    1,1,1,22,1,7,4,17,2,2,1,1,1,27,1,1,3,1,1,1,5,1,2,10,1,5,2,14,1,1,2,44,1,
    4,3,1,1,1,8,1,9,1,1,7,1,2,3,4,3,1,1,3,1,1,1,7,1,5,2,2,1,4,18,7,1,13,
    2,1,13,4,6,6,1,11,3,2,35,8,3,3,1,5,3,15,2,1,2,3,2,11,1,2,1,3,2,1,3,2,6,
    1,3,4,1,14,2,1,15,23,1,10,1,9,2,3,5,2,194,1,2,1,17,1,1,2,1,1,1,2,1,1,8,2,
    4,25,1,2,1,1,1,1,3,4,2,1,81,1,19,4,1,1,1,36,1,3,2,61,1,3,1,26,1,1,1,1,5,
    1,4,2,1,1,20,1,2,5,1,1,19,2,1,1,2,4,6,4,1,2,1,7,3,1,3,1,5,1,1,1,1,16,
    5,8,3,6,5,1,22,3,2,3,6,1,1,7,3,8,5,1,1,7,2,1,2,1,17,3,23,1,10,40,1,1,2,
    12,15,10,1,1,1,14,3,1,10,2,1,5,1,1,2,1,3,3,4,1,37,3,4,32,9,1,1,1,9,1,10,2,
    2,1,1,67,9,4,11,3,3,1,5,1,7,1,1,1,1,5,1,3,1,1,2,5,1,1,3,7,2,1,3,3,1,
    1,3,1,2,1,4,7,1,16,1,1,2,2,5,1,1,1,1,2,1,2,1,4,1,2,1,59,11,4,1,5,4,2,
    1,1,5,3,1,1,1,3,3,2,1,11,1,1,10,1,1,6,1,1,6,1,9,1,5,1,2,1,4,2,26,3,11,
    3,1,6,1,1,1,6,2,1,1,100,5,1,5,2,7,1,3,1,2,2,14,2,11]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathB_path : check (10^500) pathB (-785920) (-1048576) 1572864 3143680 1308161 1 1 = true := by decide +kernel

def pathC : List ℕ := [
    0,6,1,8,2,1,46,2,1,1,1,3,5,1,25,1,2,1,2,2,2,8,4,1,14,47,1,1,3,1,2,2,1,
    1,1,1,1,5,2,7,1,3,3,4,1,10,3,3,1,1,4,1,1,6,1,3,6,1,1,6,2,1,3,1,40,3,
    2,1,1,1,1,21,16,1,3,3,1,17,4,5,10,4,9,1,4,3,1,3,3,1,29,4,1,2,4,37,10,1,1,
    3,4,1,2,3,1,21,2,1,1,3,3,3,3,4,9,12,2,1,1,1,1,1,2,1,9,1,1,2,1,1,6,4,
    7,7,1,2,9,2,1,1,3,17,1,5,4,1,1,1,1,4,2,2,1,1,5,14,3,4,5,2,1,3,7,18,2,
    3,1,3,1,1,10,1,6,3,59,3,1,1,1,3,1,1,5,16,10,1,1,2,2,1,1,1,1,1,2,1,2,18,
    3,2,1,1,2,3,11,3,3,22,2,2,2,1,7,1,1,1,2,2,1,6,13,4,1,2,3,54,1,2,1,2,1,
    1,1,7,33,4,1,4,1,8,1,6,3,17,1,6,1,1,1,1,1,9,1,2,1,1,1,4,1,3,3,4,2,8,
    2,1,9,1,1,2,1,2,2,3,1,1,481,13,6,3,1,4,1,2,1,18,1,87,1,1,1,1,1,3,3,1,7,
    2,31,134,1,1,1,5,2,6,44,52,1,3,20,76,7,1,1,1,1,1,1,57,3,9,1,32,1,1,1,1,48,7,
    2,2,3,1,1,4,7,1,9,1,2,1,43,21,13,3,1,4,81,14,1,1,207,10,2,3,69,1,1,3,1,1,1,
    21,2,1,5,1,68,6,1,21,2,1,2,2,1,2,3,5,2,1,1,2,1,2,2,1,5,13,4,1,84,1,9,1,
    4,8,5,1,3,1,1,24,1,1,1,1,3,283,6,10,2,570,3,3,7,5,2,1,1,2,105,5,1,1,7,1,1,
    1,6,2,31,7,2,1,1,5,1,18,1,2,1,2,3,1,14,1,1,1,3,2,1,2,2,1,1,5,2,23,3,5,
    1,9,1,2,1,1,4,2,1,1,3,9,1,11,1,5,1,4,42,1,1,1,20,1,2,1,596,4,1,16,4,29,1,
    4,1,1,1,3,2,17,1,3,1,3,1,7,6,1,22,1,2,3,1,50,1,2,1,7,2,3,1,7,2,20,1,1,
    2,2,1,3,1,3,1,3,5,3,1,52,2,1,4,1,3,1,1,2,4,20,11,4,1,27,2,1,5,5,1,2,5,
    2,6,1,6,2,1,1,3,2,2,2,1,3,8,5,1,4,3,1,4,1,42,1,68,1,1,28,4,1,22,3,1,25,
    1,6,3,1,2,1,1,4,1,4,12,1,2,1,2,2,4,1,1,6,3,12,69,1,1,1,1,6,6,1,4,3,1,
    1,1,39,6,1,61,1,1,9,1,4,1,3,1,1,1,11,42,1,2,1,3,5,19,2,1,1,1,5,4,5,2,1,
    1,2,1,2,1,1,1,6,2,25,1,7,2,1,2,30,2,1,17,15,1,1,3,8,2,38,8,1,3,18,2,1,6,
    2,1,1,1,7,2,1,113,26,1,1,1,1,1,1,14,1,2,20,1,1,7,7,1,4,4,1,3,3,9,1,8,1,
    17,4,1,8,5,1,1,1,1,3,1,1,3,2,2,1,2,1,2,3,6,1,4,1,2,1,3,1,1,8,1,1,1,
    1,4,59,1,10,1,3,1,1,5,15,2,1,2,1,48,1,1,1,14,2,1,14,1,26,2,5,1,2,1,2,1,1,
    2,11,3,1,1,1,3,1,1,32,8,13,1,2,4,2,1,1,14,1,16,5,1,10,1,17,1,1,2,1,1,13,3,
    1,3,4,2,1,1,13,7,2,2,2,1,15,1,2,2,1,1,1,1,1,2,14,1,6,1,1,9,3,1,182,2,1,
    1,1,1,1,19,4,2,1,74,4,5,1,1,3,8,2,12,1,1,7,221,3,4,6,2,3,13,2,70,1,1216,1,1,
    90,6,2,1,1,16,2,3,69,1,1,110,38,1,35,33,12,1,28,1,1,5,9,2,1,1,1,1,1,1,1,9,1,
    1,2,1,7,1,3,3,2,1,20,2,1,1,5,2,1,8,2,3,3,1,3,7,1,18,3,5,1]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathC_path : check (10^500) pathC 3413264 9978528 9191640 2096744 (-529631) 1 1 = true := by decide +kernel

def pathD : List ℕ := [
    7,194,1,7,9,12,1,2,3,2,1,1,1,2,3,1,1,2,3,19,1,1,3,3,3,1,288,1,67,3,1,14,2,
    3,4,11,1,22,3,1,1,3,2,11,70,1,1,1,12,3,11,3,1,5,21,1,6,1,21,1,1,3,2,2,4,7,
    1,2,1,2,1,3,2,7,1,2,1,4,14,2,3,1,3,7,1,2,2,2,2,3,1,7,1,2,8,5,1,11,30,
    1,10,9,1,36,7,1,1,1,3,1,31,16,12,8,93,2,3,1,213,1,3,1,1,3,1,1,1,1,1,1,1,3,
    3,2,3,1,110,3,2,1,1,3,3,1,8,12,1,2,1,3,1,5,4,1,30,3,1,12,1,1,34,1,25,1,496,
    3,1,76,2,2,3,1,4,3,1,8,3,7,1,5,5,1,1,2,14,1,2,2,9,1,16,1,1,7,4,4,9,1,
    3,3,3,1,1,1,7,16,1,11,1,1,1,2,2,173,1,1,2,2,3,2,1,1,462,2,8,1,5,1,1,9,2,
    5,4,3,1,1,4,2,1,23,2,4,11,3,2,1,4,2,2,4,9,2,5,11,4,1,3,3,1,2,7,27,3,1,
    1,9,1,5,2,1,6,12,4,17,1,9,7,2,2,2,1,5,3,4,2,5,1,5,9,1,1,1,2,2,5,4,19,
    1,1,1,1,112,2,2,1,1,4,2,1,2,6,1,5,5,6,2,10,1,1,6,5,2,2,1,1,3,1,1,2,1,
    1,1,2,1,8,8,12,1,2,1,1,1,1,2,3,2,1,7,14,1,2,1,1,2,1,14,1,2,4,4,2,1,2,
    1,1,2,3,20,3,2,2,499,3,4,7,1,2,2,2,21,10,1085,1,1,1,27,1,1,2,1,1,3,1,3,1,5,
    13,3,1,1,3,1,4,5,1,1,3,1,2,3,2,1,2,3,10,1,1,2,9,1,2,2,2,2,1,1,1,7,1,
    6,1,5,1,16,1,6,1,1,1,24,5,5,40,1,3,2,1,6,1,2,1,7,1,1,1,1,3,1,12,1,1,1,
    1,1,7,1,2,1,14,1,3,1,5,1,1,1,8,33,1,22,1,10,1,1,3,1,1,2,1,3,5,3,1,3,15,
    11,1,78,1,3,1,5,1,6,3,1,1,3,4,1,1,1,1,4,1,10,1,2,4,1,6,1,1,4,1,2,7,1,
    4,2,1,1,5,11,2,6,3,3,2,1,2,3,31,1,1,9,1,1,6,5,1,3,1,5,1,1,1,3,14,3,2,
    4,6,1,2,1,8,1,3,1,1,1,2,1,1,3,2,1,1,14,1,12,2,10,1,39,3,18,434,4,8,11,10,1,
    1,1,2,2,2,1,1,9,1,3,2,55,6,1,3,2,1,1,1,2,1,3,3,1,1,1,16,9,14,8,2,4,1,
    5,1,9,1,2,1,1,3,2,4,1,1,10,1,3,3,1,3,10,1,1,3,1,3,1,4,2,4,2,1,5,3,45,
    2,8,1,1,4,29,3,6,1,4,1,1,1,2,34,3,1,6,1,4,1,39,2,2,13,6,1,2,1,1,2,37,29,
    8,2,4,1,4,1,1,1,1,1,1,9,2,1,2,3,2,3,12,13,3,1,2,1,3,1,15,1,1,1,2,4,5,
    2,2,6,1,2,3,1,3,1,4,8,8,5,11,1,9,2,1,7,1,2,1,1,1,16,1,1,4,2,3,1,9,34,
    1,1,1,5,6,174,1,1,4,2,9,2,109,3,1,1,1,2,5,1,2,3,8,29,1,1,1,6,1,5,1,7,1,
    1,1,44,1,4,4,3,1,1,1,23,4,2,16,3,1,12,5,6,15,20,6,1,8,1,3,2,1,17,1,1,1,61,
    5,2,1,1,2,4,6,1,3,15,2,5,18,5,3,2,10,15,10,2,1,4,1,3,2,2,1,2,2,1,1,1,3,
    40,1,3,1,3,1,1,1,2,1,1,1,1,2,4,1,5,25,1,1,1,2,2,2,15,1,8,7,111,1,19,4,2,
    4,3,1,2,13,2,1,2,3,76,1,13,1,1,50,21,1,3,3,12,1,3,2,13,2,4,6,1,34,2,1,1,1,
    1,4,8,1,1,2,8,2,4,1,4,1,2,3,1,2,2,1,181,1,20,38,1,5,1,8,6,1,1,1,1,2,2,
    5,2,1,1,155]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
lemma pathD_path : check (10^500) pathD (-8576047615) 34341914624 154532327424 171734732800 60120367616 1 1 = true := by decide +kernel

def F (u v : ℤ) := form 1 (-4092) (-9210) 2088964 1308161 u v

def band (i : ℤ) : Bool :=
  let a := F i 1
  let b := 4*i^3-12276*i^2-18420*i+2088964
  let c := 6*i^2-12276*i-9210
  let d := 4*i-4092
  clear a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1)

set_option maxHeartbeats 1200000 in
lemma band_sound (i x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : band i=true) :
    2*(x+y)^4 ≤ |F (i*(x+y)+y) (x+y)| := by
  let a := F i 1
  let b := 4*i^3-12276*i^2-18420*i+2088964
  let c := 6*i^2-12276*i-9210
  let d := 4*i-4092
  have he : F (i*(x+y)+y) (x+y)=
      form a (4*a+b) (6*a+3*b+c) (4*a+3*b+2*c+d) (F (i+1) 1) x y := by
    unfold a b c d F form
    ring
  rw [he]
  exact clear_sound h hx hy

set_option maxRecDepth 6000 in
set_option maxHeartbeats 28000000 in
lemma bands : ∀ j : Fin 16, ∀ k : Fin 260, let i := 260*(j.val:ℤ)+k.val-60
    i = -24 ∨ i = -1 ∨ i = 21 ∨ i = 4094 ∨ band i=true := by decide +kernel

lemma between (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    -60*v ≤ u ∧ u < 4100*v := by
  have hv4 := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  constructor
  · by_contra! h
    let x := -60*v-u
    have hx : 0 < x := by unfold x;omega
    have hi : F u v = x^4+4332*x^3*v+748950*x^2*v^2+41863436*x*v^3+739646321*v^4 := by
      unfold x F form;ring
    rw [hi] at he
    have hp : 0 ≤ x^4+4332*x^3*v+748950*x^2*v^2+41863436*x*v^3 := by positivity
    linarith only [hv4,he,hp]
  by_contra! h
  let x := u-4100*v
  have hx : 0 ≤ x := by unfold x;omega
  have hi : F u v = x^4+12308*x^3*v+50519190*x^2*v^2+69251006964*x*v^3+405113960561*v^4 := by
    unfold x F form;ring
  rw [hi] at he
  have hp : 0 ≤ x^4+12308*x^3*v+50519190*x^2*v^2+69251006964*x*v^3 := by positivity
  linarith only [hv4,he,hp]

lemma chart (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    ∃ i x y : ℤ, 0 < x ∧ 0 ≤ y ∧ v=x+y ∧ u=i*(x+y)+y ∧
      (i= -24 ∨ i= -1 ∨ i=21 ∨ i=4094) := by
  let i := u/v
  let y := u%v
  let x := v-y
  have hy : 0 ≤ y := Int.emod_nonneg _ hv.ne'
  have hx : 0 < x := sub_pos.mpr (Int.emod_lt_of_pos _ hv)
  have hv' : v=x+y := by unfold x;ring
  have hu : u=i*v+y := by
    unfold i y
    rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  have h := between u v hv he
  have h1 : -60 ≤ i := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right (show i ≤ -61 by omega) hv.le
    omega
  have h2 : i < 4100 := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right ht hv.le
    omega
  have h3 := bands ⟨((i+60)/260).toNat,by omega⟩ ⟨((i+60)%260).toNat,by omega⟩
  dsimp only at h3
  rw [show 260*((((i+60)/260).toNat:ℕ):ℤ)+((((i+60)%260).toNat:ℕ):ℤ)-60=i by omega] at h3
  refine ⟨i,x,y,hx,hy,hv',by rwa [← hv'],?_⟩
  rcases h3 with h3|h3|h3|h3|h3
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr h3))
  have hh := band_sound i x y hx.le hy h3
  rw [← hv',← hu,he,abs_one] at hh
  have := one_le_pow₀ (show 1 ≤ v by omega) (n:=4)
  omega

open QuarticCones (start)

theorem positive_denominator (u v : ℤ) (hv : 0 < v) (he : F u v=1) :
    10^500 < v := by
  obtain ⟨i,x,y,hx,hy,hv',hu,hi⟩ := chart u v hv he
  rw [hv']
  rw [hv',hu] at he
  rcases hi with rfl|rfl|rfl|rfl
  · apply start pathA_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathB_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  · apply start pathC_path (by decide) hx hy
    refine Eq.trans ?_ he
    unfold F form
    ring
  apply start pathD_path (by decide) hx hy
  refine Eq.trans ?_ he
  unfold F form
  ring

theorem denominator (u v : ℤ)
    (he : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1)
    (hb : |v| ≤ 10^500) : v=0 := by
  rcases lt_trichotomy 0 v with hv|hv|hv
  · rw [abs_of_pos hv] at hb
    exact (hb.not_gt (positive_denominator u v hv (by unfold F form;linear_combination he))).elim
  · exact hv.symm
  rw [abs_of_neg hv] at hb
  exact (hb.not_gt (positive_denominator (-u) (-v) (by omega)
    (by unfold F form;linear_combination he))).elim

end WideCones

namespace D2047

theorem form_solution (u v : ℤ) (h : u^4-4092*u^3*v-9210*u^2*v^2+2088964*u*v^3+1308161*v^4=1) :
    (u=1 ∨ u= -1) ∧ v=0 := by
  have hv : v=0 := by
    rcases le_or_gt |v| (10^500) with hs|hl
    · exact WideCones.denominator u v h hs
    exact (Wide.no_point u v hl h).elim
  subst v
  simp at h
  have hh : (u^2)^2=1 := by rw [← pow_mul];exact h
  have hu : u^2=1 := by nlinarith [sq_nonneg u]
  exact ⟨sq_eq_one_iff.mp hu,rfl⟩

theorem complete (x y : ℕ) : 2047*y^2+1=2048*x^4 ↔ x=1 ∧ y=1 := by
  constructor
  · intro h
    by_cases hx : 1 < x
    · obtain ⟨u,v,hu,he⟩ := quartic_form hx h
      obtain ⟨hu',rfl⟩ := form_solution u v hu
      rcases hu' with rfl|rfl <;> norm_num at he <;> omega
    have hle : x ≤ 1 := by omega
    interval_cases x
    · norm_num at h
    norm_num at h
    exact ⟨rfl,by nlinarith⟩
  rintro ⟨rfl,rfl⟩
  decide

theorem signed (x y : ℤ) :
    2047*y^2+1=2048*x^4 ↔ (x=1 ∨ x= -1) ∧ (y=1 ∨ y= -1) := by
  constructor
  · intro h
    have hc : 2047*y.natAbs^2+1=2048*x.natAbs^4 := by
      zify
      rw [sq_abs,show |x|^4=x^4 by rw [show 4=2*2 by decide,pow_mul,sq_abs,← pow_mul]]
      exact h
    have hh := (complete _ _).mp hc
    omega
  rintro ⟨rfl|rfl,rfl|rfl⟩ <;> norm_num

end D2047

end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1.H1 := by
  intro a x y u v ha hx _ he _
  rcases ha with rfl|rfl
  · have hh := ((TwoLogs.D127.signed x u).mp (by linarith only [he])).1
    omega
  have hh := ((TwoLogs.D2047.signed x u).mp (by linarith only [he])).1
  omega
