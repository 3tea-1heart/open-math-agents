import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H3_R1
import Mathlib

/-!
# The quintic trace form at discriminant −511

The proof has three parts.
* An explicit lower bound for four logarithms in a ring of real tuples.
  Project the frequencies perpendicular to the coefficient vector.
  Pigeonholing kills the moments on a short initial grid. Hermite
  interpolation doubles the grid with a controlled loss of derivative
  indices. A Vandermonde matrix gives the final contradiction.
* A calculation in the quintic field. Four units are verified by
  polynomial identities. An integral trace and simultaneous approximation
  give a bounded unit relation. The derivative-free chord identity uses
  a pair of neighboring roots to absorb the extra constant. Three
  simultaneous forms and integer rows modulo two close the remaining
  range of coefficients by descent.
* Polynomial transformations rule out every nonzero denominator of
  absolute value at most 10^640. The check covers either sign.

The main entry points are TwoLogs.Many.four_logs, TwoLogs.Fifth.separated,
TwoLogs.Fifth.roots_exist, TwoLogs.Fifth.large, TwoLogs.QuinticCones.denominator
and TwoLogs.Fifth.complete. No output of an equation solver is assumed.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388075
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388289
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388628
-- Source: https://doi.org/10.1016/0022-314X(89)90014-0 (Tzanakis and de Weger, unit method)
-- Source: https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf
-- Source: https://github.com/jcobosmeta/lean-matveev-theorem (Baker method, background)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/mo-151684.lean (qualitative Baker method, background)
-- PARI/GP helped find the units and integer rows. The Lean proof checks
-- every identity and bound from the supplied integer data.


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



/-! ## Rolle's theorem with repeated nodes -/
namespace Many
open scoped Classical
noncomputable section

def Van (l : List ℝ) (f : Jet) : Prop :=
  ∀ a k, k < l.count a → f k a=0

lemma Van.tail {l : List ℝ} {a : ℝ} {f : Jet} (h : Van (a::l) f) : Van l f := by
  intro x k hk
  apply h
  rw [List.count_cons]
  split <;> omega

lemma Van.first {l : List ℝ} {a : ℝ} {f : Jet} (h : Van (a::l) f) : f 0 a=0 := by
  apply h
  rw [List.count_cons_self]
  omega

lemma vanish_step {f : Jet} (hf : Smooth f) (a : ℝ) (l : List ℝ)
    (hs : (a::l).Pairwise (· ≤ ·)) (hu : ∀ x ∈ a::l, x ∈ Icc (0:ℝ) 1)
    (hz : Van (a::l) f) :
    ∃ m : List ℝ, m.length=l.length ∧ (∀ x ∈ m, x ∈ Icc a 1) ∧
      m.count a ≤ l.count a ∧ Van m (op 0 f) := by
  induction l generalizing a with
  | nil =>
    refine ⟨[],rfl,by simp,le_rfl,?_⟩
    intro x i h
    simp at h
  | cons b l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    have hab := h₁ b (by simp)
    obtain ⟨m,hm,hl,hc,he⟩ := ih b h₂ (fun x hx => hu x (List.mem_cons_of_mem _ hx)) hz.tail
    rcases hab.eq_or_lt with rfl|hlt
    · refine ⟨a::m,by simp [hm],?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨le_rfl,(hu x (by simp)).2⟩
        exact hl x hx
      · rw [List.count_cons_self,List.count_cons_self];omega
      intro x k hk
      by_cases hx : x=a
      · subst x
        rw [List.count_cons_self] at hk
        have hh := hz a (k+1) (by rw [List.count_cons_self,List.count_cons_self];omega)
        simpa [op_apply] using hh
      apply he
      simpa [List.count_cons,Ne.symm hx] using hk
    obtain ⟨c,⟨hlo,hhi⟩,hc0⟩ := rolle hf 0 hlt hz.first hz.tail.first
    have hn (x : ℝ) (hx : x<b) : x ∉ m := fun h => hx.not_ge (hl x h).1
    refine ⟨c::m,by simp [hm],?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨hlo.le,hhi.le.trans (hu b (by simp)).2⟩
      exact ⟨hlt.le.trans (hl x hx).1,(hl x hx).2⟩
    · rw [List.count_eq_zero_of_not_mem (by
        intro h
        rcases List.mem_cons.mp h with h|h
        · exact hlo.ne h
        exact hn a hlt h)]
      exact Nat.zero_le _
    intro x k hk
    by_cases hx : x=c
    · subst x
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem (hn c hhi)] at hk
      rw [show k=0 by omega];exact hc0
    apply he
    simpa [List.count_cons,Ne.symm hx] using hk

lemma repeated_rolle {f : Jet} (hf : Smooth f) (n : ℕ) (l : List ℝ) (hl : l.length=n+1)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (hz : Van l f) :
    ∃ x ∈ Icc (0:ℝ) 1, f n x=0 := by
  induction n generalizing f l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons a l => exact ⟨a,hu a (by simp),hz.first⟩
  | succ n ih =>
    obtain ⟨a,u,hs,hp⟩ : ∃ a u, (a::u).Pairwise (· ≤ ·) ∧ (a::u).Perm l := by
      have hp := List.perm_insertionSort (· ≤ ·) l
      have hm := List.pairwise_insertionSort (· ≤ ·) l
      cases heq : List.insertionSort (· ≤ ·) l with
      | nil =>
        rw [heq] at hp
        have h := hp.length_eq
        simp [hl] at h
      | cons a t =>
        rw [heq] at hp hm
        exact ⟨a,t,hm,hp⟩
    have ht (x) (hx : x ∈ a::u) := hu x (hp.mem_iff.mp hx)
    have h₁ : Van (a::u) f := by
      intro x k hk
      apply hz
      rwa [← hp.count_eq x]
    obtain ⟨m,hm,hb,_,hv⟩ := vanish_step hf a u hs ht h₁
    have hu' (x) (hx : x ∈ m) : x ∈ Icc (0:ℝ) 1 :=
      ⟨(ht a (by simp)).1.trans (hb x hx).1,(hb x hx).2⟩
    have hlen : m.length=n+1 := by
      have h := hp.length_eq
      simp only [List.length_cons] at h
      omega
    obtain ⟨x,hx,hh⟩ := ih (hf.op 0) m hlen hu' hv
    exact ⟨x,hx,by simpa [op_apply] using hh⟩

end
end Many


namespace Many
open scoped Classical
noncomputable section

def Dist (l : List ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x ≠ y → 1 ≤ D*|x-y|

lemma Dist.tail {a D : ℝ} {l : List ℝ} (h : Dist (a::l) D) : Dist l D :=
  fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

lemma van_nodes (l : List ℝ) : Van l (nodes l) := by
  induction l with
  | nil => intro x k hk;simp at hk
  | cons a l ih =>
    intro x k hk
    by_cases h : x=a
    · subst x
      rw [List.count_cons_self] at hk
      by_cases h0 : k=0
      · simp [nodes,raise,h0]
      simp only [nodes,raise,sub_self,zero_mul,zero_add,ih a (k-1) (by omega),mul_zero]
    have ht : k < l.count x := by simpa [List.count_cons,Ne.symm h] using hk
    simp only [nodes,raise,ih x k ht,ih x (k-1) (by omega),mul_zero,add_zero]

lemma lead {l : List ℝ} {D : ℝ} (hd : 1 ≤ D) (x : ℝ)
    (hs : ∀ y ∈ l, x ≠ y → 1 ≤ D*|x-y|) :
    1 ≤ D^l.length*|nodes l (l.count x) x| := by
  have hd0 := zero_le_one.trans hd
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    have hh := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,pow_succ]
    by_cases h : x=a
    · subst x
      rw [List.count_cons_self,nodes,raise,sub_self,zero_mul,zero_add,
        Nat.add_sub_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have h₁ : (1:ℝ) ≤ ((l.count a+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos (l.count a)
      rw [mul_assoc,← mul_assoc D]
      exact hh.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hd h₁))
        (pow_nonneg hd0 _))
    have hx : (a::l).count x=l.count x := by simp [Ne.symm h]
    rw [hx,nodes,raise]
    have hz : (l.count x:ℝ) * nodes l (l.count x-1) x=0 := by
      by_cases he : l.count x=0
      · simp [he]
      rw [van_nodes l x (l.count x-1) (by omega),mul_zero]
    rw [hz,add_zero,abs_mul,mul_assoc,← mul_assoc D]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (abs_nonneg _) (hs a (by simp) h))
      (pow_nonneg hd0 _))

end
end Many


namespace Many
open scoped Classical
noncomputable section

def Amp (D : ℝ) (M : ℕ) := 1+2*D^M*(1+(M:ℝ))^M

lemma hermite {l : List ℝ} {D E : ℝ} {f : Jet} {M : ℕ}
    (hd : 1 ≤ D) (hE : 0 ≤ E) (hM : l.length ≤ M) (hs : Dist l D)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (hf : ∀ x k, k < l.count x → |f k x| ≤ E) :
    ∃ p : Jet, Smooth p ∧ Van l (f-p) ∧ (∀ x k, l.length ≤ k → p k x=0) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ k ≤ M, |p k x| ≤ Amp D M ^ l.length * E := by
  have hd0 := zero_le_one.trans hd
  have hA : 1 ≤ Amp D M := le_add_of_nonneg_right (by positivity)
  induction l with
  | nil =>
    refine ⟨0,smooth_zero,?_,by simp,?_⟩
    · intro x k hk;simp at hk
    intro x hx k hk
    simpa using hE
  | cons a l ih =>
    have hml : l.length ≤ M := by simp at hM;omega
    have hn : l.count a ≤ l.length := List.count_le_length
    have ht (x) (hx : x ∈ l) := hu x (List.mem_cons_of_mem _ hx)
    have hh (x k) (hk : k < l.count x) : |f k x| ≤ E := by
      apply hf
      rw [List.count_cons]
      split <;> omega
    obtain ⟨p,hp,hv,hz,hb⟩ := ih hml hs.tail ht hh
    let C := Amp D M ^ l.length * E
    have hEC : E ≤ C := le_mul_of_one_le_left hE (one_le_pow₀ hA)
    have hC := hE.trans hEC
    let i := l.count a
    have hi : i ≤ M := hn.trans hml
    let z := nodes l i a
    have hz1 : 1 ≤ D^M * |z| := (lead hd a (l:=l) (fun y hy =>
        hs a (by simp) y (List.mem_cons_of_mem _ hy))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hml) (abs_nonneg _))
    have hz0 : 0 < |z| := pos_of_mul_pos_right (zero_lt_one.trans_le hz1) (by positivity)
    let c := (f i a-p i a)/z
    have hc : c*z=f i a-p i a := div_mul_cancel₀ _ (abs_pos.mp hz0)
    have hcb : |c| ≤ 2*C*D^M := by
      unfold c
      rw [abs_div,div_le_iff₀ hz0,mul_assoc]
      have h₁ := (hf a i (by unfold i;rw [List.count_cons_self];omega)).trans hEC
      have h₂ : |p i a| ≤ C := hb a (hu a (by simp)) i hi
      refine (abs_sub _ _).trans ?_
      exact (show |f i a|+|p i a| ≤ 2*C by linarith only [h₁,h₂]).trans
        (le_mul_of_one_le_right (by positivity) hz1)
    refine ⟨p+c • nodes l,hp.add ((smooth_nodes l).smul c),?_,?_,?_⟩
    · intro x k hk
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases h : k < l.count x
      · have he : f k x-p k x=0 := hv x k h
        rw [van_nodes l x k h,mul_zero,add_zero,he]
      have hx : x=a := by
        by_contra hx
        exact h (by simpa [List.count_cons,Ne.symm hx] using hk)
      subst x
      rw [List.count_cons_self] at hk
      rw [show k=i by unfold i;omega]
      change f i a-(p i a+c*z)=0
      linear_combination -hc
    · intro x k hk
      rw [List.length_cons] at hk
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz x k (by omega),
        nodes_zero l k x (by omega),mul_zero,zero_add]
    intro x hx k hk
    have hu' : |nodes l k x| ≤ (1+(M:ℝ))^M :=
      (nodes_bound l hx ht M k hk).trans (pow_le_pow_right₀ (by simp) hml)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,List.length_cons,pow_succ]
    apply le_trans (add_le_add (hb x hx k hk)
      (mul_le_mul hcb hu' (abs_nonneg _) (by positivity)))
    change C+2*C*D^M*(1+(M:ℝ))^M ≤ _
    rw [mul_right_comm (Amp D M ^ l.length)]
    change C+2*C*D^M*(1+(M:ℝ))^M ≤ C*Amp D M
    unfold Amp
    exact le_of_eq (by ring)

end
end Many



namespace Many
open scoped Classical
noncomputable section

lemma nodes_nonzero {l : List ℝ} {z : ℝ} (hz : z ∉ l) : nodes l 0 z ≠ 0 := by
  induction l with
  | nil => simp [nodes,atom_zero]
  | cons a l ih =>
    rw [List.mem_cons,not_or] at hz
    simpa [nodes,raise] using mul_ne_zero (sub_ne_zero.mpr hz.1) (ih hz.2)

lemma remainder_many {l : List ℝ} {f : Jet} (hf : Smooth f)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (hz : Van l f)
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, |f 0 z| * l.length.factorial ≤ |f l.length x| := by
  by_cases ht : z ∈ l
  · have hh := hz z 0 (List.count_pos_iff.mpr ht)
    exact ⟨z,h,by simp [hh]⟩
  let c := f 0 z/nodes l 0 z
  have hc : c*nodes l 0 z=f 0 z := div_mul_cancel₀ _ (nodes_nonzero ht)
  have hv : Van (z::l) (f-c • nodes l) := by
    intro x k hk
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hx : x=z
    · subst x
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem ht] at hk
      rw [show k=0 by omega,hc,sub_self]
    have hh : k < l.count x := by simpa [List.count_cons,Ne.symm hx] using hk
    rw [hz x k hh,van_nodes l x k hh,mul_zero,sub_self]
  have hl (x) (hx : x ∈ z::l) : x ∈ Icc (0:ℝ) 1 := by
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h
    exact hu x hx
  obtain ⟨x,hx,he⟩ := repeated_rolle (hf.sub ((smooth_nodes l).smul c))
    l.length (z::l) rfl hl hv
  change f l.length x-c*nodes l l.length x=0 at he
  rw [nodes_top] at he
  refine ⟨x,hx,?_⟩
  rw [sub_eq_zero.mp he,abs_mul,abs_of_nonneg (Nat.cast_nonneg l.length.factorial : (0:ℝ) ≤ _),
    ← hc,abs_mul]
  have ht' : |nodes l 0 z| ≤ 1 := by simpa using nodes_bound l h hu 0 0 le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) ht') (Nat.cast_nonneg _)

end
end Many



namespace Many
open scoped Classical
noncomputable section

lemma hermite_estimate {l : List ℝ} {D E H : ℝ} {f : Jet}
    (hf : Smooth f) (hd : 1 ≤ D) (hE : 0 ≤ E) (hs : Dist l D)
    (hu : ∀ x ∈ l, x ∈ Icc (0:ℝ) 1) (he : ∀ x k, k < l.count x → |f k x| ≤ E)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, |f l.length x| ≤ H*l.length.factorial)
    (z : ℝ) (h : z ∈ Icc (0:ℝ) 1) :
    |f 0 z| ≤ H+Amp D l.length ^ l.length * E := by
  obtain ⟨p,hp,hv,hz,hb⟩ := hermite hd hE le_rfl hs hu he
  obtain ⟨x,hx,hr⟩ := remainder_many (hf.sub hp) hu hv z h
  simp only [Pi.sub_apply,hz x l.length le_rfl,sub_zero] at hr
  have hr' : |f 0 z-p 0 z| ≤ H :=
    le_of_mul_le_mul_right (hr.trans (hM x hx))
      (by exact_mod_cast l.length.factorial_pos : (0:ℝ)< l.length.factorial)
  calc
    _ = |f 0 z-p 0 z+p 0 z| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hr' (hb z h _ (Nat.zero_le _)))

def knots (r s : ℕ) := (List.range r).flatMap
  (fun j : ℕ => List.replicate s ((j:ℝ)/(2*(r:ℝ))))

lemma knots_length (r s : ℕ) : (knots r s).length=r*s := by
  unfold knots
  rw [List.length_flatMap]
  simp

lemma knots_count (r s : ℕ) {j : ℕ} (hj : j < r) :
    (knots r s).count ((j:ℝ)/(2*(r:ℝ)))=s := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  let p := fun i : ℕ => (i:ℝ)/(2*(r:ℝ))
  have hp : Function.Injective p := by
    intro i k h
    exact_mod_cast (div_left_inj' (show (2:ℝ)*r ≠ 0 by positivity)).mp h
  have hh (l : List ℕ) :
      (l.flatMap fun i => List.replicate s (p i)).count (p j) = l.count j*s := by
    induction l with
    | nil => simp
    | cons i l ih =>
      by_cases h : i=j
      · subst i
        simp only [List.flatMap_cons,List.count_append,ih,List.count_cons_self,
          List.count_replicate_self,add_mul,one_mul]
        exact Nat.add_comm _ _
      simp [h,hp.ne h,List.count_replicate,ih]
  change ((List.range r).flatMap (fun i => List.replicate s (p i))).count (p j)=s
  rw [hh]
  simp [List.count_range,hj]


lemma knots_index {r s : ℕ} {x : ℝ} (h : x ∈ knots r s) :
    ∃ j : ℕ, j < r ∧ x=(j:ℝ)/(2*r) := by
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp h
  exact ⟨j,List.mem_range.mp hj,(List.mem_replicate.mp hx).2⟩

lemma knots_unit {r s : ℕ} (x : ℝ) (hx : x ∈ knots r s) :
    x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j,hj,rfl⟩ := knots_index hx
  have hr : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (by omega : j ≤ 2*r)

lemma knots_dist (r s : ℕ) : Dist (knots r s) (2*r) := by
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := knots_index hx
  obtain ⟨j,hj,rfl⟩ := knots_index hy
  have hr : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hij : i≠j := by rintro rfl;exact hne rfl
  rw [← sub_div,abs_div,abs_of_pos (show 0 < 2*(r:ℝ) by positivity),
      mul_div_cancel₀ _ (by positivity)]
  have hh : (1:ℤ) ≤ |(i:ℤ)-(j:ℤ)| := by
    have hh := abs_pos.mpr (show (i:ℤ)-(j:ℤ) ≠ 0 by omega)
    omega
  exact_mod_cast hh

end
end Many


namespace Many
open scoped Classical
noncomputable section

lemma on_grid {r s : ℕ} (hr : 0 < r) {f : Jet} (hf : Smooth f)
    {E H : ℝ} (hE : 0 ≤ E)
    (he : ∀ j : ℕ, j < r → ∀ k : ℕ, k < s → |f k ((j:ℝ)/(2*r))| ≤ E)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, |f (r*s) x| ≤ H*(r*s).factorial)
    (j : ℕ) (hj : j < 2*r) :
    |f 0 ((j:ℝ)/(2*r))| ≤ H+Amp (2*r) (r*s) ^ (r*s) * E := by
  have hr' : (1:ℝ) ≤ 2*r := by exact_mod_cast (by omega : 1 ≤ 2*r)
  have ha (x k) (h : k < (knots r s).count x) : |f k x| ≤ E := by
    obtain ⟨i,hi,rfl⟩ := knots_index (List.count_pos_iff.mp (Nat.zero_le k |>.trans_lt h))
    rw [knots_count r s hi] at h
    exact he i hi k h
  have hb : (j:ℝ)/(2*r) ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hj.le
  have hc := hermite_estimate hf hr' hE (knots_dist r s) knots_unit ha
    (H:=H) (by simpa only [knots_length] using hM) _ hb
  simpa only [knots_length] using hc

end
end Many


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


lemma exp_three : (10:ℝ) ≤ exp 3 := by
  have ht : (5:ℝ)/2 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) ht 3
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

lemma geometric_bound {a A : ℝ} (h : |a| ≤ exp A) (n : ℕ) :
    |a^n| ≤ exp ((n:ℝ)*A) := by
  rw [abs_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h n

lemma sum_size {ι : Type} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card:ℝ)*C := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

lemma factorial_bound {m : ℕ} {R : ℝ} (hr : 0 ≤ R)
    (h : R*exp 9 ≤ m) : R^m ≤ exp (-8*m)*(m.factorial:ℝ) := by
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ R*exp 9) h m
  rw [mul_pow,← exp_nat_mul] at ht
  have hs := Real.pow_div_factorial_le_exp (x:=(m:ℝ)) (by positivity) m
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp hs
  apply le_of_mul_le_mul_right _ (exp_pos ((m:ℝ)*9))
  apply (ht.trans hh).trans_eq
  rw [mul_right_comm,← exp_add,show -8*(m:ℝ)+m*9=m by ring]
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



/-! ## Scale of the four-logarithm estimate -/
namespace Many

def width (t : ℕ) := 10^32*t^5
def loss (t : ℕ) := 10^8*width t
def startR (t : ℕ) := 10^5*t^2
def degree (t : ℕ) := t*loss t
def total (t : ℕ) := width t^4

lemma scale_choice {L : ℝ} (hl : 10^560 ≤ L) :
    ∃ t : ℕ, 4000 ≤ t ∧ 10^40*L ≤ exp t ∧ 10^356*(t:ℝ)^51 ≤ L := by
  let z := log (L / 10^560)
  let t := 4000+⌈z⌉₊
  have he : 1 ≤ L / 10^560 := (one_le_div (by positivity)).mpr hl
  have hz : 0 ≤ z := Real.log_nonneg he
  have ht : 4000 ≤ t := by unfold t;omega
  have hu : exp z = L / 10^560 := Real.exp_log (zero_lt_one.trans_le he)
  refine ⟨t,ht,?_,?_⟩
  · have hm := pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) exp_three 600
    rw [← Real.exp_nat_mul] at hm
    have hh := mul_le_mul_of_nonneg_right hm (exp_pos z).le
    rw [← Real.exp_add,hu] at hh
    have heq : 10^40*L=10^600*(L/10^560) := by
      rw [show (600:ℕ)=40+560 by decide,pow_add,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    rw [heq]
    apply hh.trans
    apply Real.exp_le_exp.mpr
    unfold t
    push_cast
    linarith only [Nat.le_ceil z]
  have ht' : (t:ℝ) ≤ 10^4*exp (z/51) := by
    unfold t
    push_cast
    linarith only [Real.add_one_le_exp (z/51),Nat.ceil_lt_add_one hz,hz]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) ht' 51
  rw [mul_pow,← pow_mul,← Real.exp_nat_mul,show (51:ℕ)*(z/51)=z by push_cast;ring,hu] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 10^356)).trans_eq
  rw [← mul_assoc,← pow_add,show (356:ℕ)+4*51=560 by decide,mul_div_cancel₀ _ (by positivity)]

lemma width_size {t : ℕ} (ht : 4000 ≤ t) : (width t:ℝ) ≤ exp ((t:ℝ)/16) := by
  have ht' : (4000:ℝ) ≤ t := by exact_mod_cast ht
  have h₀ : (t:ℝ) ≤ 10^3*exp ((t:ℝ)/1000) := by
    linarith only [Real.add_one_le_exp ((t:ℝ)/1000)]
  unfold width
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) h₀ 5)
    (by positivity : (0:ℝ) ≤ 10^32)).trans
  rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,← Real.exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) exp_three (32+3*5)
  rw [← Real.exp_nat_mul] at h
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [ht']

lemma total_size {t : ℕ} (ht : 4000 ≤ t) : (total t:ℝ) ≤ exp ((t:ℝ)/4) := by
  unfold total
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (width_size ht) 4).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma enough_steps {t : ℕ} (ht : 4000 ≤ t) : total t ≤ 2^t := by
  have hh : exp (1/4) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (show (4:ℕ)≠0 by decide) (by norm_num : (0:ℝ) ≤ 2)
    rw [← Real.exp_nat_mul,show (4:ℕ)*((1:ℝ)/4)=1 by norm_num]
    linarith only [Real.exp_one_lt_three]
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hh t
  rw [← Real.exp_nat_mul,show (t:ℝ)*(1/4)=(t:ℝ)/4 by ring] at h
  exact_mod_cast (total_size ht).trans h

lemma scale_slack {t r : ℕ} (hr : r ≤ total t) {L : ℝ} (hl : 10^356*(t:ℝ)^51 ≤ L) :
    10^20*((r:ℝ)*loss t)^2*t ≤ L := by
  apply le_trans _ hl
  have hh : (r:ℝ) ≤ total t := by exact_mod_cast hr
  calc
    _ ≤ 10^20*((total t:ℝ)*loss t)^2*t := by gcongr
    _ = _ := by
      rw [show (356:ℕ)=178+178 by decide,pow_add]
      unfold total loss width
      push_cast
      ring

lemma slots {t : ℕ} (ht : 4000 ≤ t) :
    100 * (startR t * (degree t+1)^3) ≤ total t := by
  have ht0 : 0 < t := by omega
  have hd : 0 < degree t := by unfold degree loss width;positivity
  have h : degree t+1 ≤ 2*degree t := by omega
  calc
    _ ≤ 100 * (startR t * (2*degree t)^3) := by gcongr
    _ = (100*8)*10^125*t^20 := by unfold startR degree loss width;ring
    _ ≤ total t := by
      unfold total width
      ring_nf
      gcongr;norm_num

end Many


/-! ## The projection perpendicular to the coefficient vector -/
namespace Many
open scoped Classical

abbrev Idx (t : ℕ) := Fin 4 → Fin (width t)
abbrev Orders := Fin 3 → ℕ
def form (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) := ∑ j, (b j:ℝ)*a j
def Free (a : Fin 4 → ℝ) := ∀ b, form b a=0 → ∀ j, b j=0

variable {t : ℕ}

def logFreq (a : Fin 4 → ℝ) (i : Idx t) := ∑ j, ((i j).val:ℝ)*a j

def weight (b : Fin 4 → ℤ) (i : Idx t) (j : Fin 3) :=
  b 3*(i j.castSucc).val-b j.castSucc*(i 3).val

def moment (b : Fin 4 → ℤ) (k : Orders) (i : Idx t) :=
  ∏ j : Fin 3, weight b i j ^ k j

def raiseIndex (k : Orders) (j : Fin 3) : Orders := fun a => k a+if a=j then 1 else 0

lemma moment_add (b : Fin 4 → ℤ) (k : Orders) (i : Idx t) (j : Fin 3) :
    moment b (raiseIndex k j) i=moment b k i*weight b i j := by
  simp only [moment,raiseIndex,pow_add,Finset.prod_mul_distrib]
  congr 1
  simp [apply_ite]

def projection (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (i : Idx t) :=
  ∑ j : Fin 3, (weight b i j:ℝ)*(a j.castSucc / b 3)

lemma displacement (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (i : Idx t) (hb : b 3≠0) :
    logFreq a i-projection b a i=(i 3).val*form b a / (b 3:ℝ) := by
  have hn : (b 3:ℝ) ≠ 0 := by exact_mod_cast hb
  unfold logFreq projection form weight
  rw [Fin.sum_univ_four,Fin.sum_univ_three,Fin.sum_univ_four]
  change (i 0).val*a 0+(i 1).val*a 1+(i 2).val*a 2+(i 3).val*a 3-
    (↑(b 3*(i 0).val-b 0*(i 3).val)*(a 0/b 3)+
     ↑(b 3*(i 1).val-b 1*(i 3).val)*(a 1/b 3)+
     ↑(b 3*(i 2).val-b 2*(i 3).val)*(a 2/b 3))=_
  push_cast
  field_simp
  ring

lemma distinct {a : Fin 4 → ℝ} (ha : Free a) : Function.Injective (logFreq (t:=t) a) := by
  intro i j hij
  let b : Fin 4 → ℤ := fun k => ((i k).val:ℤ)-(j k).val
  have he : form b a=0 := by
    simp only [form,b,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hij
  ext k
  have h := ha b he k
  unfold b at h
  omega

lemma pivot_approx {b : Fin 4 → ℤ} {a : Fin 4 → ℝ} {L : ℝ}
    (hb : b 3 ≠ 0) (he : |form b a| ≤ exp (-L)) (i : Idx t) :
    |logFreq a i-projection b a i| ≤ width t*exp (-L) := by
  have h₁ : (1:ℤ) ≤ |b 3| := by have := abs_pos.mpr hb;omega
  rw [displacement b a i hb,abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (i 3).val : (0:ℝ) ≤ _)]
  exact (div_le_self (by positivity) (by exact_mod_cast h₁)).trans
    (mul_le_mul (by exact_mod_cast (i 3).isLt.le) he (abs_nonneg _) (by positivity))

lemma logFreq_bound {a : Fin 4 → ℝ} (h : ∀ j, |a j| ≤ 100) (i : Idx t) :
    |logFreq a i| ≤ 400*(width t:ℝ) := by
  unfold logFreq
  have ht := sum_size Finset.univ (fun j => ((i j).val:ℝ)*a j) ((width t:ℝ)*100)
    (fun j _ => by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
      exact mul_le_mul (by exact_mod_cast (i j).isLt.le) (h j) (abs_nonneg _) (by positivity))
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at ht
  exact ht.trans_eq (by ring)

lemma projection_bound {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ}
    (hb : b 3 ≠ 0) (he : |form b a| ≤ exp (-L)) (hl : 0 ≤ L)
    (h : ∀ j, |a j| ≤ 100) (i : Idx t) :
    |projection b a i| ≤ 401*(width t:ℝ) := by
  have h₁ := pivot_approx hb he i
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl))
    (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)
  have h₃ := (abs_sub (logFreq a i) (logFreq a i-projection b a i))
  rw [sub_sub_cancel] at h₃
  linarith only [h₁,h₂,h₃,logFreq_bound h i]

end Many



namespace Many

def size (t r : ℕ) : ℝ := (r:ℝ)*loss t
def big (t : ℕ) := size t (startR t)

structure Phase (t r : ℕ) : Prop where
  ht : 4000 ≤ t
  begin_le : startR t ≤ r

variable {t r : ℕ}

lemma Phase.tpos (h : Phase t r) : 0<t := lt_of_lt_of_le (by decide) h.ht
lemma Phase.rpos (h : Phase t r) : 0<r := by
  have := h.tpos
  exact lt_of_lt_of_le (by unfold startR;positivity) h.begin_le
lemma Phase.spos (h : Phase t r) : 0<loss t := by
  have := h.tpos
  unfold loss width
  positivity
lemma Phase.mass (h : Phase t r) : 10^5*(t:ℝ)^2*loss t ≤ size t r := by
  have hh : ((startR t):ℝ) ≤ r := by exact_mod_cast h.begin_le
  unfold startR at hh
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact mul_le_mul_of_nonneg_right hh (by positivity)
lemma Phase.start (h : Phase t r) : big t ≤ size t r :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h.begin_le : ((startR t):ℝ) ≤ r)
    (Nat.cast_nonneg _)
lemma Phase.mt (h : Phase t r) : 10^5*(t:ℝ) ≤ size t r := by
  have h₁ : (1:ℝ) ≤ loss t := by exact_mod_cast h.spos
  have h₂ : (1:ℝ) ≤ t := by exact_mod_cast h.tpos
  apply le_trans _ h.mass
  apply le_trans _ (le_mul_of_one_le_right (by positivity) h₁)
  gcongr
  exact le_self_pow₀ h₂ (by decide)
lemma Phase.mmin (h : Phase t r) : 10^6 ≤ size t r := by
  have hh : (4000:ℝ) ≤ t := by exact_mod_cast h.ht
  linarith only [h.mt,hh]
lemma Phase.mpos (h : Phase t r) : 0 < size t r := by linarith only [h.mmin]

lemma Phase.k (h : Phase t r) : (t:ℝ)*degree t ≤ size t r/10^5 := by
  unfold degree
  push_cast
  linarith only [h.mass]

lemma card_exp (M : ℝ) (n j : ℕ) (hm : 10^6 ≤ M) (hn : 0<n) (hj : 4*j ≤ n) :
    (2*⌈exp (M/700)⌉₊+1)^j < (⌊exp (M/1000)⌋₊+1)^n := by
  let Z := ⌈exp (M/700)⌉₊
  let H := ⌊exp (M/1000)⌋₊
  have hz : (Z:ℝ) < exp (M/700)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hh : exp (M/1000)<(H:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : (2:ℝ)*Z+1 ≤ exp (M/500) := by
    have h₁ : 5 ≤ exp (M/500-M/700) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h₂ : 1 ≤ exp (M/700) := one_le_exp (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₁ (exp_pos (M/700)).le
    rw [← exp_add,sub_add_cancel] at h₃
    linarith
  have ht := pow_le_pow_left₀ (by positivity) h₀ j
  have hu := pow_le_pow_left₀ (exp_pos _).le hh.le n
  rw [← exp_nat_mul] at ht hu
  have h1 : (2:ℝ)*j < n := by exact_mod_cast (by omega : 2*j<n)
  have h : (j:ℝ)*(M/500) < (n:ℝ)*(M/1000) := by
    linarith only [mul_lt_mul_of_pos_right h1 (show 0<M by linarith only [hm])]
  exact_mod_cast lt_of_le_of_lt ht (lt_of_lt_of_le (exp_lt_exp.mpr h) hu)

end Many


/-! ## Derivatives of the projected exponential sum -/
namespace Many
open scoped Classical

section Combine
variable {t : ℕ}

def coeff (c : Idx t → ℤ) (b : Fin 4 → ℤ) (k : Orders) (i : Idx t) : ℝ :=
  (c i:ℝ)*moment b k i

def freq (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (i : Idx t) :=
  2*(r:ℝ)*projection b a i

def funJet (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (k : Orders) : Jet :=
  ∑ i : Idx t, (coeff c b k i) • atom (freq r b a i) 0

lemma funJet_smooth (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (k : Orders) :
    Smooth (funJet r b a c k) :=
  smooth_sum _ _ (fun _ _ => (smooth_atom _ _).smul _)

lemma atom_eval (x z : ℝ) (n : ℕ) : atom x 0 n z=x^n*exp (x*z) := by
  induction n with
  | zero => simp [atom_zero]
  | succ n ih => rw [atom_low,ih,pow_succ',mul_assoc]

lemma funJet_eval (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (k : Orders)
    (n : ℕ) (x : ℝ) :
    funJet r b a c k n x=∑ i, coeff c b k i*freq r b a i^n*exp (freq r b a i*x) := by
  simp only [funJet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom_eval,mul_assoc]

lemma derivative_zero (r : ℕ) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ)
    {d : ℕ} {z : Idx t → ℝ}
    (h : ∀ k : Orders, (∀ j, k j ≤ d) → ∑ i, coeff c b k i*z i=0)
    (n : ℕ) (k : Orders) (hk : ∀ j, k j+n ≤ d) :
    ∑ i, coeff c b k i * freq r b a i^n * z i=0 := by
  induction n generalizing k with
  | zero => simpa only [pow_zero,mul_one] using h k (fun j => hk j)
  | succ n ih =>
    have hh (j : Fin 3) := ih (raiseIndex k j) (by
      intro u
      unfold raiseIndex
      have := hk u
      split <;> omega)
    let w := fun j : Fin 3 => 2*(r:ℝ)*(a j.castSucc / b 3)
    calc
      _ = ∑ i : Idx t, ∑ j : Fin 3,
          w j*(coeff c b (raiseIndex k j) i * freq r b a i^n * z i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        have he : freq r b a i=∑ j : Fin 3, (weight b i j:ℝ)*w j := by
          unfold freq projection w
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [show coeff c b k i*(freq r b a i^n*freq r b a i)*z i=
          (coeff c b k i*freq r b a i^n*z i) * (∑ j : Fin 3, (weight b i j:ℝ)*w j) by
            rw [← he];ring,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff,coeff,moment_add,Int.cast_mul]
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero (fun j _ => by rw [← Finset.mul_sum,hh j,mul_zero])

end Combine
end Many



namespace Many
open scoped Classical
variable {t r : ℕ} {b : Fin 4 → ℤ} {a : Fin 4 → ℝ} {c : Idx t → ℤ}

def Vanish (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) (c : Idx t → ℤ) (r d : ℕ) : Prop :=
  ∀ j : ℕ, j < r → ∀ k : Orders, (∀ z, k z ≤ d) →
    ∑ i, coeff c b k i * exp (logFreq a i * j)=0

lemma cardinal (t : ℕ) : Fintype.card (Idx t)=total t := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rfl

lemma finish_grid {d : ℕ} (ha : Free a) (hc : ∃ i, c i ≠ 0)
    (hv : Vanish b a c r d) (hr : total t ≤ r) : False := by
  let e := (Fintype.equivFinOfCardEq (cardinal t)).symm
  let f : Fin (total t) → ℝ := fun j => exp (logFreq a (e j))
  let v : Fin (total t) → ℝ := fun j => (c (e j):ℝ)
  have hi : Function.Injective f := fun i j h =>
    e.injective (distinct ha (Real.exp_injective h))
  have hz (k : Fin (total t)) : ∑ j, v j*f j^k.val=0 := by
    have h := hv k.val (k.isLt.trans_le hr) 0 (fun _ => Nat.zero_le _)
    simp only [coeff,moment,Pi.zero_apply,pow_zero,Finset.prod_const_one,
      Int.cast_one,mul_one,mul_comm (logFreq a _) _,Real.exp_nat_mul] at h
    exact (e.sum_comp (fun i => (c i:ℝ)*exp (logFreq a i)^k.val)).trans h
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi hz
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hi (by exact_mod_cast (show (c (e j):ℝ)=0 from congrFun h j))

lemma double_grid (ht : 4000 ≤ t) (ha : Free a) (hc : ∃ i, c i ≠ 0)
    (h₀ : Vanish b a c (startR t) (degree t))
    (step : ∀ r d, Phase t r → r ≤ total t → d+loss t ≤ degree t →
      Vanish b a c r (d+loss t) → Vanish b a c (2*r) d) : False := by
  have hR : 0 < startR t := by
    have : 0 < t := by omega
    unfold startR;positivity
  suffices ∀ i : ℕ, i ≤ t → ∀ r, Phase t r → total t ≤ 2^i*r →
      Vanish b a c r (i*loss t) → False by
    exact this t le_rfl (startR t) ⟨ht,le_rfl⟩
      ((enough_steps ht).trans (Nat.le_mul_of_pos_right _ hR)) h₀
  intro i
  induction i with
  | zero =>
    intro _ r _ hr hv
    exact finish_grid ha hc hv (by simpa using hr)
  | succ i ih =>
    intro hi r h hr hv
    rcases le_total (total t) r with h1|h1
    · exact finish_grid ha hc hv h1
    rw [Nat.succ_mul] at hv
    have hd : i*loss t+loss t ≤ degree t := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    exact ih (by omega) (2*r) ⟨ht,h.begin_le.trans (by omega)⟩
      (by rw [← mul_assoc,← pow_succ];exact hr) (step r _ h h1 hd hv)

end Many



/-! ## Algebraic integer values of the moments -/
namespace Many
open scoped Classical

variable {t r : ℕ}

lemma weight_bound (ht : 4000 ≤ t) {b : Fin 4 → ℤ} (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (i : Idx t) (j : Fin 3) : |(weight b i j:ℝ)| ≤ exp (2*t) := by
  have h₁ (k l : Fin 4) : |(b k:ℝ)*(i l).val| ≤ exp t*exp ((t:ℝ)/16) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
    exact mul_le_mul (hb k)
      ((show ((i l).val:ℝ) ≤ width t by exact_mod_cast (i l).isLt.le).trans (width_size ht))
      (by positivity) (exp_pos _).le
  have ht' : (4000:ℝ) ≤ t := by exact_mod_cast ht
  unfold weight
  push_cast
  apply (abs_sub _ _).trans
  apply (add_le_add (h₁ _ _) (h₁ _ _)).trans
  rw [← two_mul,← exp_add]
  have hh : 2 ≤ exp (2*(t:ℝ)-(t+t/16)) :=
    le_trans (by linarith only [ht']) (Real.add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq (by rw [← exp_add,sub_add_cancel])

lemma moment_bound (ht : 4000 ≤ t) {b : Fin 4 → ℤ} (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (i : Idx t) {k : Orders} (hk : ∀ j, k j ≤ degree t) :
    |(moment b k i:ℝ)| ≤ exp (6*t*degree t) := by
  have h (j : Fin 3) : |(weight b i j:ℝ)^k j| ≤ exp ((degree t:ℝ)*(2*t)) :=
    (geometric_bound (weight_bound ht hb i j) _).trans
      (exp_le_exp.mpr (by gcongr;exact hk j))
  unfold moment
  rw [Int.cast_prod,Finset.abs_prod]
  push_cast
  apply (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j)).trans_eq
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

section Rows
variable {I : Type}

def unitMonomial (v : Fin 4 → I → ℝ) (i : Idx t) (u : I) :=
  ∏ j, v j u ^ (i j).val

def row (v : Fin 4 → I → ℝ) (b : Fin 4 → ℤ) (k : Orders) (j : ℕ) (i : Idx t)
    (u : I) : ℝ := (moment b k i:ℝ)*unitMonomial v i u ^ j

def evaluate (v : Fin 4 → I → ℝ) (b : Fin 4 → ℤ) (k : Orders) (j : ℕ)
    (c : Idx t → ℤ) : I → ℝ := ∑ i, (c i:I → ℝ) * row v b k j i

lemma row_mem {S : Subring (I → ℝ)} {v : Fin 4 → I → ℝ} (hv : ∀ j, v j ∈ S)
    (b : Fin 4 → ℤ) (k : Orders) (j : ℕ) (i : Idx t) : row v b k j i ∈ S := by
  have hu : unitMonomial v i ∈ S := by
    have hm : (∏ l, (v l)^(i l).val) ∈ S := S.prod_mem (fun l _ => S.pow_mem (hv l) _)
    have he : unitMonomial v i=∏ l, (v l)^(i l).val := by
      ext u
      simp only [unitMonomial,Finset.prod_apply,Pi.pow_apply]
    rw [he];exact hm
  exact S.mul_mem (intCast_mem _ _) (S.pow_mem hu _)

lemma evaluate_mem {S : Subring (I → ℝ)} {v : Fin 4 → I → ℝ} (hv : ∀ j, v j ∈ S)
    (b : Fin 4 → ℤ) (k : Orders) (j : ℕ) (c : Idx t → ℤ) : evaluate v b k j c ∈ S :=
  S.sum_mem (fun i _ => S.mul_mem (intCast_mem S _) (row_mem hv b k j i))

lemma evaluate_apply (v : Fin 4 → I → ℝ) (b : Fin 4 → ℤ) (k : Orders) (j : ℕ)
    (c : Idx t → ℤ) (u : I) :
    evaluate v b k j c u=∑ i, (c i:ℝ)*row v b k j i u := by
  simp only [evaluate,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply]

lemma chosen_apply {v : Fin 4 → I → ℝ} {a : Fin 4 → ℝ} {u : I}
    (h : ∀ j, v j u=exp (a j)) (b : Fin 4 → ℤ) (k : Orders)
    (j : ℕ) (c : Idx t → ℤ) :
    evaluate v b k j c u=∑ i, coeff c b k i*exp (logFreq a i*j) := by
  rw [evaluate_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : unitMonomial v i u=exp (logFreq a i) := by
    simp only [unitMonomial,h,logFreq,Real.exp_sum,Real.exp_nat_mul]
  rw [row,he,coeff,mul_comm (logFreq a i),Real.exp_nat_mul,mul_assoc]

lemma monomial_bound {v : Fin 4 → I → ℝ} (hv : ∀ j u, |v j u| ≤ exp 100)
    (i : Idx t) (u : I) : |unitMonomial v i u| ≤ exp (400*width t) := by
  have h (j : Fin 4) : |v j u ^ (i j).val| ≤ exp ((width t:ℝ)*100) :=
    (geometric_bound (hv j u) _).trans
      (exp_le_exp.mpr (by gcongr;exact (i j).isLt.le))
  rw [unitMonomial,Finset.abs_prod]
  apply (Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => h j)).trans_eq
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end Rows
end Many



namespace Many
open scoped Classical

variable {t r : ℕ} {I : Type} {v : Fin 4 → I → ℝ} {b : Fin 4 → ℤ} {k : Orders}

lemma Phase.freq_size (_h : Phase t r) :
    802*(r:ℝ)*width t ≤ size t r/100000 := by
  unfold size loss
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]

lemma Phase.small_total (h : Phase t r) :
    (total t:ℝ) ≤ exp (size t r/10000) := by
  apply (total_size h.ht).trans
  rw [Real.exp_le_exp]
  linarith only [h.mt,(Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma Phase.small_moment (h : Phase t r) (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (hk : ∀ j, k j ≤ degree t) (i : Idx t) :
    |(moment b k i:ℝ)| ≤ exp (size t r/10000) := by
  apply (moment_bound h.ht hb i hk).trans
  rw [Real.exp_le_exp]
  linarith only [h.k,h.mpos]

lemma Phase.row_bound (h : Phase t r) (hv : ∀ j u, |v j u| ≤ exp 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hk : ∀ j, k j ≤ degree t)
    {j : ℕ} (hj : j < 2*r) (i : Idx t) (u : I) :
    |row v b k j i u| ≤ exp (size t r/10000)*exp (size t r/10000) := by
  rw [row,abs_mul]
  apply mul_le_mul (h.small_moment hb hk i) _ (abs_nonneg _) (exp_pos _).le
  apply (geometric_bound (monomial_bound hv i u) j).trans
  rw [Real.exp_le_exp]
  have ht : (j:ℝ) ≤ 2*r := by exact_mod_cast hj.le
  have hh := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)
  linarith only [hh,h.freq_size,h.mpos,mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]

lemma sum_bound (h : Phase t r) (f : Idx t → ℝ) (h₁ : ∀ i,
    |f i| ≤ exp (big t/1000)*(exp (size t r/10000)*exp (size t r/10000))) :
    |∑ i, f i| ≤ exp (size t r/700) := by
  have hh := sum_size Finset.univ f _ (fun i _ => h₁ i)
  rw [Finset.card_univ,cardinal] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right h.small_total (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h.start,h.mpos]

lemma evaluate_bound (h : Phase t r) (hv : ∀ j u, |v j u| ≤ exp 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hk : ∀ j, k j ≤ degree t)
    {j : ℕ} (hj : j < 2*r) {c : Idx t → ℤ} (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) (u : I) :
    |evaluate v b k j c u| ≤ exp (size t r/700) := by
  rw [evaluate_apply]
  apply sum_bound h
  intro i
  rw [abs_mul]
  exact mul_le_mul (hc i) (h.row_bound hv hb hk hj i u) (abs_nonneg _) (exp_pos _).le

end Many


namespace Many
open scoped Classical

abbrev Constraints (t : ℕ) := Fin (startR t) × (Fin 3 → Fin (degree t+1))

lemma initial {I : Type} [Fintype I] {S : Subring (I → ℝ)} (hs : DiscreteNorm S)
    (hd : Fintype.card I ≤ 25) (u : I) {v : Fin 4 → I → ℝ}
    (hm : ∀ j, v j ∈ S) (hv : ∀ j w, |v j w| ≤ exp 100)
    {a : Fin 4 → ℝ} (ha : ∀ j, v j u=exp (a j))
    {t : ℕ} (ht : 4000 ≤ t) {b : Fin 4 → ℤ} (hb : ∀ j, |(b j:ℝ)| ≤ exp t) :
    ∃ c : Idx t → ℤ, (∃ i, c i ≠ 0) ∧
      (∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) ∧ Vanish b a c (startR t) (degree t) := by
  let Z := ⌈exp (big t/700)⌉₊
  let H := ⌊exp (big t/1000)⌋₊
  let V := fun (y : Constraints t) (i : Idx t) => row v b (fun j => (y.2 j).val) y.1.val i
  have h : Phase t (startR t) := ⟨ht,le_rfl⟩
  have hsize (c : Idx t → Fin (H+1)) (y : Constraints t) (w : I) :
      |∑ i, ((c i).val:ℝ)*V y i w| ≤ (Z:ℝ) := by
    apply le_trans _ (Nat.le_ceil (exp (big t/700)))
    apply sum_bound h
    intro i
    have hc : ((c i).val:ℝ) ≤ exp (big t/1000) := by
      have hh : (c i).val ≤ H := Nat.le_of_lt_succ (c i).isLt
      exact (show ((c i).val:ℝ) ≤ (H:ℝ) by exact_mod_cast hh).trans
        (Nat.floor_le (exp_pos _).le)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
    exact mul_le_mul hc (h.row_bound hv hb (k:=fun j => (y.2 j).val)
      (fun j => Nat.le_of_lt_succ (y.2 j).isLt) (lt_of_lt_of_le y.1.isLt (by omega)) i w)
      (abs_nonneg _) (exp_pos _).le
  have hcard : (2*Z+1)^(Fintype.card (Constraints t)*Fintype.card I) <
      (H+1)^Fintype.card (Idx t) := by
    rw [cardinal]
    apply card_exp (big t) _ _ h.mmin
    · have := h.tpos
      unfold total width;positivity
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    apply le_trans _ (slots ht)
    have hh := Nat.mul_le_mul_left (startR t*(degree t+1)^3) hd
    linarith only [hh]
  obtain ⟨c,hc,hbnd,hzero⟩ := box_exists V hs ⟨u⟩
    (fun _ _ => row_mem hm _ _ _ _) H Z hcard hsize
  refine ⟨c,hc,?_,?_⟩
  · intro i
    have hh : |(c i:ℝ)| ≤ (H:ℝ) := by exact_mod_cast hbnd i
    exact hh.trans (Nat.floor_le (exp_pos _).le)
  intro j hj k hk
  rw [← chosen_apply ha,evaluate_apply]
  exact hzero (⟨⟨j,hj⟩,fun z => ⟨k z,Nat.lt_succ_of_le (hk z)⟩⟩) u

end Many



namespace Many
variable {t r : ℕ} {I : Type}

lemma Phase.nat_size {t r : ℕ} : ((r*loss t:ℕ):ℝ)=size t r := by
  rw [Nat.cast_mul];rfl

lemma Phase.mass_exp (h : Phase t r) (hr : r ≤ total t) :
    size t r ≤ exp ((t:ℝ)/2) := by
  have h1 : (r:ℝ) ≤ exp ((t:ℝ)/4) :=
    (show (r:ℝ) ≤ total t by exact_mod_cast hr).trans (total_size h.ht)
  have h2 : (loss t:ℝ) ≤ exp ((t:ℝ)/4) := by
    unfold loss
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have ht : (4000:ℝ) ≤ t := by exact_mod_cast h.ht
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) exp_three 8
    rw [← Real.exp_nat_mul] at hh
    apply (mul_le_mul hh (width_size h.ht) (by positivity) (exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [ht]
  apply (mul_le_mul h1 h2 (by positivity) (exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

lemma Phase.amp_bound (h : Phase t r) (hr : r ≤ total t) :
    (Amp (2*r) (r*loss t))^(r*loss t) ≤ exp (6*(size t r)^2*t) := by
  have ht : (4000:ℝ) ≤ t := by exact_mod_cast h.ht
  have hm := h.mmin
  let M := size t r
  have he : 2*M ≤ exp t := by
    have h1 : 2 ≤ exp ((t:ℝ)/2) := le_trans (by linarith only [ht]) (Real.add_one_le_exp _)
    apply (mul_le_mul h1 (h.mass_exp hr) h.mpos.le (exp_pos _).le).trans_eq
    rw [← Real.exp_add,show (t:ℝ)/2+t/2=t by ring]
  have hd : 2*(r:ℝ) ≤ exp t := by
    have hs : (1:ℝ) ≤ loss t := by exact_mod_cast h.spos
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Nat.cast_nonneg r : (0:ℝ) ≤ _) hs) (by norm_num : (0:ℝ) ≤ 2)).trans he
  have hu : 1+((r*loss t:ℕ):ℝ) ≤ exp t := by
    rw [Phase.nat_size]
    unfold M at he
    linarith
  have hmt : 2 ≤ M*(t:ℝ) := by
    exact le_trans (by norm_num : (2:ℝ) ≤ 10^6*4000)
      (mul_le_mul hm ht (Nat.cast_nonneg _) (by positivity))
  have hA : Amp (2*r) (r*loss t) ≤ exp (6*M*t) := by
    unfold Amp
    calc
      _ ≤ 1+2*exp (t:ℝ)^(r*loss t)*exp (t:ℝ)^(r*loss t) := by gcongr
      _ = 1+2*exp (2*M*t) := by
        rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add,Phase.nat_size]
        unfold M;ring_nf
      _ ≤ exp (6*M*t) := by
        have h₁ : 3 ≤ exp (4*M*t) := le_trans (by linarith only [hmt]) (Real.add_one_le_exp _)
        have h₂ : 1 ≤ exp (2*M*t) := Real.one_le_exp_iff.mpr (by linarith only [hmt])
        have hh := mul_le_mul_of_nonneg_right h₁ (exp_pos (2*M*t)).le
        rw [← Real.exp_add,show 4*M*t+2*M*t=6*M*t by ring] at hh
        linarith only [h₂,hh]
  have hA0 : 0 ≤ Amp (2*r) (r*loss t) := by unfold Amp;positivity
  apply (pow_le_pow_left₀ hA0 hA (r*loss t)).trans_eq
  rw [← Real.exp_nat_mul,Phase.nat_size]
  unfold M
  congr 1
  ring

lemma Phase.reserve (h : Phase t r) (hr : r ≤ total t)
    {L : ℝ} (hl : 10^356*(t:ℝ)^51 ≤ L) :
    100*size t r + 100*(size t r)^2*t ≤ L := by
  have hs := scale_slack hr hl
  change 10^20*(size t r)^2*t ≤ L at hs
  have ht : (1:ℝ) ≤ t := by exact_mod_cast h.tpos
  have hh := mul_le_mul (show size t r ≤ (size t r)^2 by nlinarith only [h.mmin])
    ht zero_le_one (sq_nonneg _)
  linarith only [hh,hs,h.mpos]

end Many



namespace Many
open scoped Classical
variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {k : Orders} {c : Idx t → ℤ}

lemma scaled_sum (h : Phase t r) {Y : ℝ} (hy : 0 ≤ Y) (f : Idx t → ℝ)
    (hh : ∀ i, |f i| ≤ exp (big t/1000) *
      (exp (size t r/10000)*exp (size t r/10000)) * Y) :
    |∑ i, f i| ≤ exp (size t r/700)*Y := by
  have he := sum_size Finset.univ f _ (fun i _ => hh i)
  rw [Finset.card_univ,cardinal,← mul_assoc] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ hy
  apply (mul_le_mul_of_nonneg_right h.small_total (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h.start,h.mpos]

lemma freq_abs (h : Phase t r) (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (i : Idx t) : |freq r b a i| ≤ size t r/100000 := by
  rw [freq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*r)]
  apply (mul_le_mul_of_nonneg_left (hp i) (by positivity : (0:ℝ)≤2*r)).trans
  linarith only [h.freq_size]

lemma in_range (h : Phase t r) (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (i : Idx t) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    freq r b a i*x ≤ size t r/10000 := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_of_nonneg hx.1]
  apply (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans
  linarith only [freq_abs h hp i,h.mpos]

lemma coeff_abs (h : Phase t r) (hb : ∀ j, |(b j:ℝ)| ≤ exp t)
    (hk : ∀ j, k j ≤ degree t) (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) (i : Idx t) :
    |coeff c b k i| ≤ exp (big t/1000)*exp (size t r/10000) := by
  rw [coeff,abs_mul]
  exact mul_le_mul (hc i) (h.small_moment hb hk i) (abs_nonneg _) (exp_pos _).le

lemma jet_high (h : Phase t r) (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hk : ∀ j, k j ≤ degree t)
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |funJet r b a c k (r*loss t) x| ≤ exp (-7*size t r)*(r*loss t).factorial := by
  let M := size t r
  have hh : exp 9 ≤ 100000 := by
    have h₀ := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 9
    rw [← Real.exp_nat_mul] at h₀
    norm_num at h₀
    linarith only [h₀]
  have hm := h.mpos
  have hfac (i : Idx t) :
      |freq r b a i|^(r*loss t) ≤ exp (-8*M)*(r*loss t).factorial := by
    have ht : |freq r b a i| * exp 9 ≤ ((r*loss t:ℕ):ℝ) := by
      rw [Phase.nat_size]
      exact (mul_le_mul (freq_abs h hp i) hh (exp_pos _).le (by positivity)).trans_eq
        (by ring)
    simpa only [Phase.nat_size,M] using factorial_bound (abs_nonneg _) ht
  rw [funJet_eval]
  apply le_trans (b:=exp (M/700)*(exp (-8*M)*(r*loss t).factorial))
  · apply scaled_sum h (by positivity)
    intro i
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_mul (mul_le_mul (coeff_abs h hb hk hc i) (hfac i)
      (by positivity) (by positivity)) (Real.exp_le_exp.mpr (in_range h hp i hx))
      (exp_pos _).le (by positivity))
    exact le_of_eq (by ring)
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold M
  linarith only [hm]

end Many



namespace Many
open scoped Classical

variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ}

lemma Phase.tiny (h : Phase t r) (hr : r ≤ total t) (hl : 10^356*(t:ℝ)^51 ≤ L) :
    100*size t r ≤ L := by
  have hh := h.reserve hr hl
  exact le_trans (le_add_of_nonneg_right (by positivity)) hh

lemma error_point (h : Phase t r) (ha : ∀ j, |a j| ≤ 100) (hn : b 3 ≠ 0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    {j : ℕ} (hj : j < 2*r) (i : Idx t) :
    |exp (freq r b a i*((j:ℝ)/(2*r)))-exp (logFreq a i*j)| ≤
      exp (size t r/10000)*(exp (size t r/10000)*exp (-L)) := by
  let x := (j:ℝ)/(2*(r:ℝ))
  have hR := h.rpos
  have hx : x ∈ Icc (0:ℝ) 1 := by
    unfold x
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hj.le
  have h₀ : (j:ℝ)*width t ≤ 2*(r:ℝ)*width t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg _)
  have h₁ : logFreq a i*j ≤ size t r/10000 := by
    have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (logFreq_bound ha i))
      (Nat.cast_nonneg j : (0:ℝ) ≤ _)
    linarith only [hh,h₀,h.freq_size,h.mpos,
      mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]
  apply (exp_distance (in_range h hp i hx) h₁).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hz : freq r b a i*((j:ℝ)/(2*r))-logFreq a i*j=
      (projection b a i-logFreq a i)*(j:ℝ) := by
    unfold freq
    field_simp
  rw [hz,abs_mul,abs_sub_comm,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
  apply (mul_le_mul_of_nonneg_right (pivot_approx hn he i) (Nat.cast_nonneg j : (0:ℝ) ≤ _)).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [h₀,h.freq_size,h.mpos,Real.add_one_le_exp (size t r/10000),
    mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (Nat.cast_nonneg (width t) : (0:ℝ) ≤ _)]

end Many


namespace Many
open scoped Classical
variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ} {c : Idx t → ℤ}

lemma freq_power (h : Phase t r) (hr : r ≤ total t)
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (n : ℕ) (hn : n < loss t) (i : Idx t) :
    |freq r b a i|^n ≤ exp (size t r/10000) := by
  have h1 := (freq_abs h hp i).trans
    (show size t r/100000 ≤ exp ((t:ℝ)/2) from
      (show size t r/100000 ≤ size t r by linarith only [h.mpos]).trans (h.mass_exp hr))
  apply (pow_le_pow_left₀ (abs_nonneg _) h1 n).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hd : n ≤ degree t := hn.le.trans (Nat.le_mul_of_pos_left _ h.tpos)
  have h2 := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ degree t by exact_mod_cast hd)
    (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  linarith only [h.k,h2,h.mpos]

lemma jet_small (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {d : ℕ} (hd : d+loss t ≤ degree t) (hv : Vanish b a c r (d+loss t))
    {k : Orders} (hk : ∀ j, k j ≤ d)
    (j : ℕ) (hj : j < r) (n : ℕ) (hn : n < loss t) :
    |funJet r b a c k n ((j:ℝ)/(2*r))| ≤ exp (-L/2) := by
  have hz := derivative_zero r b a c (z:=fun i => exp (logFreq a i*j))
    (d:=d+loss t) (hv j hj) n k (fun v => Nat.add_le_add (hk v) hn.le)
  let M := size t r
  rw [funJet_eval]
  rw [← sub_zero (∑ i, coeff c b k i * freq r b a i ^ n *
    exp (freq r b a i * ((j:ℝ)/(2*r)))),← hz,← Finset.sum_sub_distrib]
  apply le_trans (b:=exp (M/700)*(exp (M/10000)*(exp (M/10000)*exp (-L))))
  · apply scaled_sum h (by positivity)
    intro i
    rw [← mul_sub,abs_mul,abs_mul,abs_pow]
    have h₁ := coeff_abs h hb (fun l => (hk l).trans (by omega : d ≤ degree t)) hc i
    have h₂ := freq_power h hr hp n hn i
    have h₃ := error_point h ha hpiv he hp (show j < 2*r by omega) i
    apply le_trans (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      h₃ (abs_nonneg _) (by positivity))
    unfold M
    exact le_of_eq (by ring)
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold M
  linarith only [h.tiny hr hl,h.mpos]

lemma jet_next (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {d : ℕ} (hd : d+loss t ≤ degree t) (hv : Vanish b a c r (d+loss t))
    {k : Orders} (hk : ∀ j, k j ≤ d) {j : ℕ} (hj : j < 2*r) :
    |funJet r b a c k 0 ((j:ℝ)/(2*r))| ≤ 2*exp (-7*size t r) := by
  have hz : ∀ l, k l ≤ degree t := fun l => (hk l).trans (by omega)
  have hh := on_grid h.rpos (funJet_smooth _ _ _ _ _) (exp_pos _).le
    (jet_small h hr hl ha hb hpiv he hp hc hd hv hk) (jet_high h hp hb hz hc) j hj
  apply hh.trans
  rw [two_mul (exp (-7*size t r))]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (h.amp_bound hr) (exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₁ : 0 ≤ size t r ^ 2 * t := by positivity
  linarith only [h.reserve hr hl,h.mpos,h₁]

end Many


namespace Many
open scoped Classical

variable {I : Type} [Fintype I] {S : Subring (I → ℝ)} {v : Fin 4 → I → ℝ}
variable {t r : ℕ} {a : Fin 4 → ℝ} {b : Fin 4 → ℤ} {L : ℝ} {c : Idx t → ℤ}

lemma compare_sum (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hp : ∀ i : Idx t, |projection b a i| ≤ 401*(width t:ℝ))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {k : Orders} (hk : ∀ j, k j ≤ degree t) {j : ℕ} (hj : j < 2*r) :
    |funJet r b a c k 0 ((j:ℝ)/(2*r)) -
      ∑ i, coeff c b k i*exp (logFreq a i*j)| ≤ exp (-7*size t r) := by
  rw [funJet_eval,← Finset.sum_sub_distrib]
  let M := size t r
  apply le_trans (b:=exp (M/700)*(exp (M/10000)*exp (-L)))
  · apply scaled_sum h (by positivity)
    intro i
    rw [pow_zero,mul_one,← mul_sub,abs_mul]
    apply le_trans (mul_le_mul (coeff_abs h hb hk hc i) (error_point h ha hpiv he hp hj i)
      (abs_nonneg _) (by positivity))
    unfold M
    exact le_of_eq (by ring)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold M
  linarith only [h.tiny hr hl,h.mpos]

lemma one_step (hs : DiscreteNorm S) (hdim : Fintype.card I ≤ 25) (u : I)
    (hm : ∀ i, v i ∈ S) (hv : ∀ i w, |v i w| ≤ exp 100)
    (hu : ∀ i, v i u=exp (a i))
    (h : Phase t r) (hr : r ≤ total t)
    (hl : 10^356*(t:ℝ)^51 ≤ L) (ha : ∀ j, |a j| ≤ 100)
    (hb : ∀ j, |(b j:ℝ)| ≤ exp t) (hpiv : b 3≠0)
    (he : |form b a| ≤ exp (-L))
    (hc : ∀ i, |(c i:ℝ)| ≤ exp (big t/1000))
    {d : ℕ} (hd : d+loss t ≤ degree t) (hz : Vanish b a c r (d+loss t)) :
    Vanish b a c (2*r) d := by
  have hL : 0 ≤ L := le_trans (by positivity) hl
  have hp (i : Idx t) := projection_bound hpiv he hL ha i
  intro j hj k hk
  have hk' : ∀ l, k l ≤ degree t := fun l => (hk l).trans (by omega)
  have h₁ := jet_next h hr hl ha hb hpiv he hp hc hd hz hk hj
  have h₂ := compare_sum h hr hl ha hb hpiv he hp hc hk' hj
  let M := size t r
  have heval : |evaluate v b k j c u| ≤ 3*exp (-7*M) := by
    rw [chosen_apply hu]
    have hh := abs_sub (funJet r b a c k 0 ((j:ℝ)/(2*r)))
      (funJet r b a c k 0 ((j:ℝ)/(2*r)) - ∑ i, coeff c b k i*exp (logFreq a i*j))
    rw [sub_sub_cancel] at hh
    unfold M
    linarith only [hh,h₁,h₂]
  have hm0 : 0 < M := h.mpos
  have hpos : 1 ≤ exp (M/700) := Real.one_le_exp_iff.mpr (by positivity)
  have hh : |evaluate v b k j c u| * exp (M/700)^(Fintype.card I)<1 := by
    apply lt_of_le_of_lt (mul_le_mul heval (pow_le_pow_right₀ hpos hdim)
      (by positivity) (by positivity))
    have h3 : (3:ℝ) ≤ exp M := le_trans (by
      unfold M
      linarith only [h.mmin]) (Real.add_one_le_exp _)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3 (exp_pos _).le) (by positivity))
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
    push_cast
    linarith only [hm0]
  have eq := force_zero hs (evaluate_mem hm b k j c) u hpos (evaluate_bound h hv hb hk' hj hc) hh
  rw [← chosen_apply hu,eq]
  rfl

end Many


namespace Many
open scoped Classical

lemma reorder (e : Equiv.Perm (Fin 4)) (b : Fin 4 → ℤ) (a : Fin 4 → ℝ) :
    form (b ∘ e) (a ∘ e)=form b a := Equiv.sum_comp e (fun j => (b j:ℝ)*a j)

lemma Free.perm {a : Fin 4 → ℝ} (ha : Free a) (e : Equiv.Perm (Fin 4)) : Free (a ∘ e) := by
  intro b h j
  have h₁ := (reorder e.symm b (a ∘ e)).trans h
  have h₂ : form (b ∘ e.symm) a=0 := by simpa [Function.comp_def] using h₁
  simpa using ha _ h₂ (e j)

variable {I : Type} [Fintype I] {S : Subring (I → ℝ)} {u : I}

def Allowed (S : Subring (I → ℝ)) (u : I) (a : ℝ) : Prop :=
  ∃ v ∈ S, (∀ w, |v w| ≤ exp 100) ∧ v u=exp a

theorem four_logs (hs : DiscreteNorm S) (hdim : Fintype.card I ≤ 25)
    {a : Fin 4 → ℝ} (hf : Free a) (ha : ∀ j, |a j| ≤ 100)
    (hm : ∀ j, Allowed S u (a j)) {L : ℝ} (hl : 10^560 ≤ L)
    (b : Fin 4 → ℤ) (hb : ∀ j, |(b j:ℝ)| ≤ 10^40*L) (h : form b a ≠ 0) :
    exp (-L) < |form b a| := by
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! hh
    exact h (by simp [form,hh])
  by_contra! hsmall
  obtain ⟨t,ht,hB,hL⟩ := scale_choice hl
  let e : Equiv.Perm (Fin 4) := Equiv.swap 3 j
  have hpiv : (b ∘ e) 3 ≠ 0 := by simpa [e] using hj
  have he : |form (b ∘ e) (a ∘ e)| ≤ exp (-L) := by rw [reorder];exact hsmall
  have hA (k) : |(a ∘ e) k| ≤ 100 := ha (e k)
  have hZ (k) : |((b ∘ e) k:ℝ)| ≤ exp t := (hb (e k)).trans hB
  have hv (k : Fin 4) := hm (e k)
  unfold Allowed at hv
  choose v hmem hnorm hval using hv
  obtain ⟨c,hc,hsize,hzero⟩ :=
    initial hs hdim u hmem hnorm (a:=a ∘ e) hval ht hZ
  exact double_grid ht (hf.perm e) hc hzero (fun r d h₁ h₂ h₃ h₄ =>
    one_step hs hdim u hmem hnorm hval h₁ h₂ hL hA hZ hpiv he hsize h₃ h₄)

end Many


/-! ## The quintic field -/
namespace Fifth
open Polynomial

def poly : ℤ[X] := X^5+C (-1275)*X^4+C (-3830)*X^3+C 322570*X^2+C 406405*X+C (-4047615)
def P := poly.map (Int.castRingHom ℚ)

lemma poly_monic : poly.Monic := by unfold poly;monicity <;> decide
lemma poly_deg : poly.natDegree=5 := by unfold poly;compute_degree!

lemma poly_irred : Irreducible poly := by
  have hd : poly.degree=(5:ℕ) := by rw [degree_eq_natDegree poly_monic.ne_zero,poly_deg]
  have hp : (Ideal.span {(5:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (5:ℤ)≠0)).mpr (by norm_num)
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ poly_monic.isPrimitive
  · rw [poly_monic.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hd,Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  · rw [hd];norm_num
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  norm_num [poly,coeff_add,coeff_C_mul,coeff_X_pow]

lemma p_irred : Irreducible P :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast poly_monic.isPrimitive).mp poly_irred

instance pFact : Fact (Irreducible P) := ⟨p_irred⟩

abbrev K := AdjoinRoot P

lemma rank : Module.finrank ℚ K=5 := by
  rw [(AdjoinRoot.powerBasis p_irred.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact (poly_monic.natDegree_map _).trans poly_deg

instance finiteQ : FiniteDimensional ℚ K :=
  FiniteDimensional.of_finrank_pos (by rw [rank];decide)

def f {A : Type} [Field A] (x : A) :=
  x^5-1275*x^4-3830*x^3+322570*x^2+406405*x-4047615

lemma eval_P {A : Type} [Field A] (i : ℚ →+* A) (x : A) : P.eval₂ i x=f x := by
  rw [P,Polynomial.eval₂_map]
  unfold poly f
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simp only [map_neg,map_ofNat]
  ring

def theta := AdjoinRoot.root P

lemma theta_root : f theta=0 := by
  have h := AdjoinRoot.eval₂_root P
  change P.eval₂ (AdjoinRoot.of P) theta=0 at h
  rwa [eval_P] at h

def evalAt {A : Type} [Field A] [CharZero A] (x : A) (h : f x=0) : K →ₐ[ℚ] A :=
  (AdjoinRoot.lift (algebraMap ℚ A) x (show P.eval₂ (algebraMap ℚ A) x=0 by
    rw [eval_P];exact h)).toRatAlgHom

lemma eval_theta {A : Type} [Field A] [CharZero A] (x : A) (h : f x=0) :
    evalAt x h theta=x := by
  unfold evalAt theta
  exact AdjoinRoot.lift_root (show P.eval₂ (algebraMap ℚ A) x=0 by rw [eval_P];exact h)

lemma common (σ τ : K →ₐ[ℚ] ℝ) (hn : σ ≠ τ) (z : K) (he : σ z=τ z)
    (φ ψ : K →ₐ[ℚ] ℝ) : φ z=ψ z := by
  have hs := (Subalgebra.isSimpleOrder_of_finrank_prime ℚ K (by rw [rank];decide)).eq_bot_or_eq_top (AlgHom.equalizer σ τ)
  have hb : AlgHom.equalizer σ τ=⊥ :=
    hs.resolve_right (fun h => hn (AlgHom.equalizer_eq_top.mp h))
  have hsub : AlgHom.equalizer σ τ ≤ AlgHom.equalizer φ ψ := by rw [hb];exact bot_le
  exact hsub (show z ∈ AlgHom.equalizer σ τ from he)

end Fifth


namespace Fifth
open Polynomial
section IntegerUnits
variable {A : Type} [Field A] [CharZero A]

def UnitInt (x : A) : Prop := IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ ∧ x≠0

omit [CharZero A] in
lemma monic_five (x : A) (a b c d e : ℤ)
    (h : x^5+a*x^4+b*x^3+c*x^2+d*x+e=0) : IsIntegral ℤ x := by
  refine ⟨X^5+C a*X^4+C b*X^3+C c*X^2+C d*X+C e,by monicity <;> decide,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  simpa using h

lemma by_monic (x : A) (a b c d e : ℤ) (he : e=1 ∨ e= -1)
    (h : x^5+a*x^4+b*x^3+c*x^2+d*x+e=0) : UnitInt x := by
  have hn : x≠0 := by
    rintro rfl
    rcases he with rfl|rfl <;> norm_num at h
  refine ⟨monic_five x a b c d e h,monic_five x⁻¹ (e*d) (e*c) (e*b) (e*a) e ?_,hn⟩
  rcases he with rfl|rfl
  · push_cast at h ⊢
    field_simp
    linear_combination h
  push_cast at h ⊢
  field_simp
  linear_combination -h

def binary (u v : ℤ) :=
  u^5-1275*u^4*v-3830*u^3*v^2+322570*u^2*v^3+406405*u*v^4-4047615*v^5

lemma beta_unit (x : A) (hx : f x=0) (u v : ℤ) (h : binary u v=1) :
    UnitInt ((u:A)-v*x) := by
  have hh : (u:A)^5-1275*(u:A)^4*v-3830*(u:A)^3*(v:A)^2+
      322570*(u:A)^2*(v:A)^3+406405*(u:A)*(v:A)^4-4047615*(v:A)^5=1 := by
    unfold binary at h
    exact_mod_cast h
  apply by_monic _ (1275*v-5*u)
    (10*u^2-5100*u*v-3830*v^2)
    (-10*u^3+7650*u^2*v+11490*u*v^2-322570*v^3)
    (5*u^4-5100*u^3*v-11490*u^2*v^2+645140*u*v^3+406405*v^4)
    (-1) (.inr rfl)
  push_cast
  unfold f at hx
  linear_combination hh-(v:A)^5*hx

end IntegerUnits

end Fifth


namespace Fifth
section
variable {A : Type} [Field A] [CharZero A]

lemma scaled_unit (v z d : A) (a b c g e : ℤ) (he : e=1 ∨ e= -1)
    (hd : d ≠ 0) (hv : d*v=z)
    (h : z^5+a*z^4*d+b*z^3*d^2+c*z^2*d^3+g*z*d^4+e*d^5=0) : UnitInt v := by
  apply by_monic v a b c g e he
  rw [← hv] at h
  apply mul_left_cancel₀ (pow_ne_zero 5 hd)
  linear_combination h

def W0 {A : Type} [Field A] (x : A) := (809143809406-80609694800*x-64546865615*x^2+715127120*x^3+255440210*x^4)/261121

set_option maxHeartbeats 4800000 in
lemma unit0 (x : A) (hx : f x=0) : UnitInt (W0 x) := by
  apply scaled_unit _ (809143809406-80609694800*x-64546865615*x^2+715127120*x^3+255440210*x^4) 261121 (-2613254910720005) 8235783200010 (-6498240010) 160005 (-1) (by decide)
    (by norm_num) (by rw [W0,mul_div_cancel₀ _ (by norm_num : (261121:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (72264872524892534636797291270553394810280675837581180861578125-21541272776339946002906684502738516957939565506621205806140625*x-15159307027942787812308181810470512646735402764312822216625000*x^2+3554084903612351562188085384525342988961584939878421316000000*x^3+1240985649489119663612464978421982051976239165820069995953125*x^4-178771654871907178220225616463607064783920472612154523290625*x^5-43849008971251470272335279469792233376880416494313308031250*x^6+2376883746025440566537091562187346288778698644989806656250*x^7+433428287538430788729640463260695349332706452953140375000*x^8-11413864615073719655861776348697615901230846304836875000*x^9-1679027155253223282038776007223215628917116627073050000*x^10+17781590303129073115724564799329024371996389587250000*x^11+2287535489183932149461360049858123848052066326250000*x^12+1790222834504211880025609301365381871454238750000*x^13+1401840279828108800014598743414642110113500000*x^14+1087542688122989239163605491207740410100000*x^15)*hx

def W1 {A : Type} [Field A] (x : A) := (-1254309313-286539370*x+6540176*x^2+1179578*x^3-927*x^4)/8355872

set_option maxHeartbeats 4800000 in
lemma unit1 (x : A) (hx : f x=0) : UnitInt (W1 x) := by
  apply scaled_unit _ (-1254309313-286539370*x+6540176*x^2+1179578*x^3-927*x^4) 8355872 285 10240 44610 (-2185) (-1) (by decide)
    (by norm_num) (by rw [W1,mul_div_cancel₀ _ (by norm_num : (8355872:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (-350809611611614429906500637034581783585-255562642847197045581593127529513432045*x-50246929522339827263506358145727301805*x^2+2056893043908158213596868238165223295*x^3+1254587807923697430573661841471989395*x^4+21112984813371224828271682969050631*x^5-10314926581092820074089116574713785*x^6-306480673532444329341515939016365*x^7+36055407200254516936545900501805*x^8+1243084829822561296096074613225*x^9-47649906469245372761438526487*x^10-1683738614856449308110481395*x^11+5550192572321053342492065*x^12-6622201211738336187075*x^13+3482487047794997565*x^14-684539748133407*x^15)*hx

def W2 {A : Type} [Field A] (x : A) := (274621-574038*x-207328*x^2+16774*x^3-13*x^4)/114464

set_option maxHeartbeats 4800000 in
lemma unit2 (x : A) (hx : f x=0) : UnitInt (W2 x) := by
  apply scaled_unit _ (274621-574038*x-207328*x^2+16774*x^3-13*x^4) 114464 1095 49440 564040 (-2135) 1 (by decide)
    (by norm_num) (by rw [W2,mul_div_cancel₀ _ (by norm_num : (114464:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (-19227194016649579872862803+86169317575379592627852305*x-78006440726361734001078895*x^2-51255474073520257011839795*x^3+16553806746579361110682425*x^4+6349306785638340528401117*x^5-900366361627717358786755*x^6-100591866785028032438055*x^7+24984699497049163402455*x^8-1892060667590633662045*x^9+70443103679706342179*x^10-1199013588798268425*x^11+3339745587813635*x^12-3762098255825*x^13+1922012495*x^14-371293*x^15)*hx

def W3 {A : Type} [Field A] (x : A) := (-99200011-863815*x+9158489*x^2+567843*x^3-450*x^4)/4177936

set_option maxHeartbeats 4800000 in
lemma unit3 (x : A) (hx : f x=0) : UnitInt (W3 x) := by
  apply scaled_unit _ (-99200011-863815*x+9158489*x^2+567843*x^3-450*x^4) 4177936 (-855) (-26220) 213930 (-15555) 1 (by decide)
    (by norm_num) (by rw [W3,mul_div_cancel₀ _ (by norm_num : (4177936:A) ≠ 0)])
  push_cast
  unfold f at hx
  linear_combination (-60590646634490588476623265932261515-6548669325814478659773479739641980*x-543403099297445535307658542804215*x^2-482488288737077347970915364922010*x^3+1338409402200277100378739203591890*x^4+331951727016014384621313376845104*x^5-47439013930568463343967182412070*x^6-19194824644127368348762715768460*x^7-2155541095149904571409870344415*x^8-119108892861586167831796708980*x^9-3393231103600438695952328307*x^10-37821493358020086862502250*x^11+140348251888411784175000*x^12-173576281226276250000*x^13+92898224156250000*x^14-18452812500000*x^15)*hx

def W {A : Type} [Field A] (x : A) : Fin 4 → A := ![W0 x,W1 x,W2 x,W3 x]

lemma all_units (x : A) (hx : f x=0) (j : Fin 4) : UnitInt (W x j) := by
  fin_cases j
  · exact unit0 x hx
  · exact unit1 x hx
  · exact unit2 x hx
  exact unit3 x hx

lemma norm_shift (x : A) (hx : f x=0) : 128*511^5*W0 x=(x^2+x+128)^5 := by
  unfold f at hx
  apply mul_left_cancel₀ (by norm_num : (261121:A) ≠ 0)
  rw [mul_left_comm, W0, mul_div_cancel₀ _ (by norm_num : (261121:A)≠0)]
  linear_combination (-891540320917634793216-697715298964839680*x-546028660822400*x^2-427319294080*x^3-334234880*x^4-261121*x^5)*hx

omit [CharZero A] in
lemma map_W {B : Type} [Field B] (σ : A →+* B) (x : A) (j : Fin 4) :
    σ (W x j)=W (σ x) j := by
  fin_cases j <;> simp [W,W0,W1,W2,W3,map_ofNat]

end
end Fifth

/-! ## Simultaneous approximation in at most four coordinates -/

section Approximation
variable {ι : Type} [Fintype ι]

lemma simultaneous (d : Fintype.card ι ≤ 4) (t : ι → ℝ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^20 ∧ ∃ c : ι → ℤ,
      ∀ i, |(h:ℝ)*t i-c i| ≤ 1/100000 := by
  classical
  let X := fun (a : Fin (10^20+1)) i => (a.val:ℝ)*t i
  let Y := fun a i => 100000*Int.fract (X a i)
  have ht (a i) : 0 ≤ Y a i ∧ Y a i < 100000 :=
    ⟨mul_nonneg (by norm_num) (Int.fract_nonneg _),by
      unfold Y
      linarith only [Int.fract_lt_one (X a i)]⟩
  let box := fun a i => (⟨⌊Y a i⌋₊,by
    apply (Nat.floor_lt (ht a i).1).mpr
    simpa using (ht a i).2⟩ : Fin 100000)
  have hcard : Fintype.card (ι → Fin 100000) < Fintype.card (Fin (10^20+1)) := by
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

lemma rigid {S : Subring (ι → ℝ)} (d : Fintype.card ι ≤ 5)
    (hs : IntegralTrace S) (v : ι → ℝ) (hv : v ∈ S)
    (hp : ∀ i, v i ≠ 0) (hh : ∀ i, |log (v i)| ≤ 1/100) :
    ∀ i, log (v i)=0 := by
  obtain ⟨n,hn⟩ := hs _ (S.pow_mem (S.sub_mem (S.pow_mem hv 2) S.one_mem) 2)
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.one_apply] at hn
  have hsum : ∑ i, (v i^2-1)^2 ≤ ∑ _i : ι, (1:ℝ)/16 :=
    Finset.sum_le_sum fun i _ => close_one (hp i) (hh i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn] at hsum
  have hcard : (Fintype.card ι:ℝ) ≤ 5 := by exact_mod_cast d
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
    (d : Fintype.card ι ≤ 5) (r : Fintype.card κ ≤ 4)
    (b : ι → ℝ) (w : κ → ι → ℝ) (hb : UnitAt S b) (hw : ∀ j, UnitAt S (w j))
    (hw' : ∀ j i, |log (w j i)| ≤ 50)
    (t : κ → ℝ) (ht : ∀ i, log (b i)=∑ j, t j*log (w j i)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 10^20 ∧ ∃ c : κ → ℤ,
      (∀ j, |(c j:ℝ)| ≤ 10^20*|t j|+1) ∧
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
        |(h:ℝ)*(t j*log (w j i))-(c j:ℝ)*log (w j i)| ≤ 1/100000*50 := by
      rw [← mul_assoc,← sub_mul,abs_mul]
      exact mul_le_mul (hc j) (hw' j i) (abs_nonneg _) (by norm_num)
    apply le_trans (sum_size _ _ _ hs)
    rw [Finset.card_univ]
    have hcard : (Fintype.card κ:ℝ) ≤ 4 := by exact_mod_cast r
    exact (mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℝ) ≤ 1/100000*50)).trans (by norm_num)
  have hh' := rigid d hs v hv hn hl
  refine ⟨h,hp,hh,c,?_,fun i => sub_eq_zero.mp ((he i).symm.trans (hh' i))⟩
  intro j
  have he' := (abs_sub_abs_le_abs_sub ((c j:ℝ)) ((h:ℝ)*t j))
  rw [abs_sub_comm (c j:ℝ) ((h:ℝ)*t j),abs_mul,abs_of_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)] at he'
  have hh₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (h:ℝ) ≤ 10^20) (abs_nonneg (t j))
  linarith only [hc j,he',hh₁]

end Approximation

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

end NumberFields


namespace Fifth
open scoped Classical

abbrev Vec := Fin 5 → ℝ
structure Frame (r : Vec) : Prop where
  root : ∀ i, f (r i)=0
  inj : Function.Injective r

variable {r : Vec}

def realEmb (h : Frame r) (i : Fin 5) : K →ₐ[ℚ] ℝ := evalAt (r i) (h.root i)
def mapEmb (h : Frame r) (i : Fin 5) : Emb K :=
  Complex.ofRealHom.toRatAlgHom.comp (realEmb h i)

lemma project (h : Frame r) (i : Fin 5) : realEmb h i theta=r i := eval_theta _ _

lemma complexValue (h : Frame r) (i : Fin 5) (x : K) :
    mapEmb h i x=(realEmb h i x:ℂ) := rfl

lemma real_inj (h : Frame r) : Function.Injective (realEmb h) := by
  intro i j he
  apply h.inj
  rw [← project h i,← project h j,he]

lemma all_maps (h : Frame r) : Function.Bijective (mapEmb h) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro i j he
    have hh : mapEmb h i theta=mapEmb h j theta := by rw [he]
    rw [complexValue,complexValue,project,project] at hh
    exact h.inj (Complex.ofReal_injective hh)
  rw [Fintype.card_fin,AlgHom.card,rank]

def asOrder (h : Frame r) : Subring Vec where
  carrier := {v | ∃ x : K, IsIntegral ℤ x ∧ ∀ i, realEmb h i x=v i}
  zero_mem' := ⟨0,isIntegral_zero,by simp⟩
  one_mem' := ⟨1,isIntegral_one,by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun i => by simp [he,hf]⟩
  mul_mem' := by
    rintro u v ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x*y,hx.mul hy,fun i => by simp [he,hf]⟩
  neg_mem' := by
    rintro u ⟨x,hx,he⟩
    exact ⟨-x,hx.neg,fun i => by simp [he]⟩

lemma trace_ok (h : Frame r) : IntegralTrace (asOrder h) := by
  rintro v ⟨x,hx,he⟩
  have hi : IsIntegral ℤ (Algebra.trace ℚ K x) := Algebra.isIntegral_trace hx
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  let e := Equiv.ofBijective (mapEmb h) (all_maps h)
  have hs : ∑ i, mapEmb h i x=algebraMap ℚ ℂ (Algebra.trace ℚ K x) := by
    rw [trace_eq_sum_embeddings ℂ]
    exact e.sum_comp (fun σ : Emb K => σ x)
  rw [← hw,← IsScalarTower.algebraMap_apply] at hs
  refine ⟨w,Complex.ofReal_injective ?_⟩
  simpa [complexValue,he] using hs

lemma unit_at (h : Frame r) (z : K) (hz : UnitInt z) {u : Vec}
    (he : ∀ i, realEmb h i z=u i) : UnitAt (asOrder h) u := by
  refine ⟨⟨z,hz.1,he⟩,⟨z⁻¹,hz.2.1,fun i => ?_⟩,fun i => ?_⟩
  · simp [he]
  rw [← he]
  intro h0
  exact hz.2.2 ((realEmb h i).injective (h0.trans (map_zero _).symm))

lemma prod_formula (h : Frame r) (z : K) :
    ((∏ i, realEmb h i z:ℝ):ℂ)=algebraMap ℚ ℂ (Algebra.norm ℚ z) := by
  let e := Equiv.ofBijective (mapEmb h) (all_maps h)
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
  rw [Complex.ofReal_prod]
  change ∏ i, mapEmb h i z=_
  exact e.prod_comp (fun σ : Emb K => σ z)

end Fifth


namespace Fifth
open scoped Classical
variable {r : Vec}

lemma norm_unit (z : K) (hz : UnitInt z) :
    ∃ n : ℤ, |n|=1 ∧ algebraMap ℤ ℚ n=Algebra.norm ℚ z := by
  have ha : IsIntegral ℤ (Algebra.norm ℚ z) := Algebra.isIntegral_norm ℚ hz.1
  have hb : IsIntegral ℤ (Algebra.norm ℚ z⁻¹) := Algebra.isIntegral_norm ℚ hz.2.1
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb
  have he : n*m=1 := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    rw [map_mul,map_one,hn,hm,← map_mul,mul_inv_cancel₀ hz.2.2,map_one]
  exact ⟨n,Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one ⟨m,he.symm⟩),hn⟩

lemma volume (h : Frame r) (z : K) (hz : UnitInt z) :
    ∏ i, |realEmb h i z|=1 := by
  obtain ⟨n,hn,he⟩ := norm_unit z hz
  have hp := prod_formula h z
  rw [← he,← IsScalarTower.algebraMap_apply] at hp
  have hh : ∏ i, realEmb h i z=(n:ℝ) := Complex.ofReal_injective (by simpa using hp)
  rw [← Finset.abs_prod,hh]
  exact_mod_cast hn

lemma log_zero (h : Frame r) (z : K) (hz : UnitInt z) :
    ∑ i, log (realEmb h i z)=0 := by
  have hp : ∀ i, realEmb h i z≠0 :=
    (unit_at h z hz (u:=fun i => realEmb h i z) (fun _ => rfl)).2.2
  have ht := congrArg Real.log (volume h z hz)
  rw [Real.log_prod (fun i _ => abs_ne_zero.mpr (hp i)),Real.log_one] at ht
  simpa only [Real.log_abs] using ht

def beta (r : Vec) (u v : ℤ) : Vec := fun i => (u:ℝ)-v*r i
def units (r : Vec) (j : Fin 4) : Vec := fun i => W (r i) j

lemma beta_image (h : Frame r) (u v : ℤ) (i : Fin 5) :
    realEmb h i ((u:K)-v*theta)=beta r u v i := by
  simp [beta,project]

lemma unit_image (h : Frame r) (j : Fin 4) (i : Fin 5) :
    realEmb h i (W theta j)=units r j i := by
  have hh := map_W (realEmb h i).toRingHom theta j
  change realEmb h i (W theta j)=W (realEmb h i theta) j at hh
  rw [project] at hh
  exact hh

lemma log_sum (h : Frame r) (j : Fin 4) : ∑ i, log (units r j i)=0 := by
  simpa only [unit_image] using log_zero h _ (all_units theta theta_root j)

end Fifth


namespace Fifth
open scoped Classical

def logs (r : Vec) (i : Fin 5) (j : Fin 4) := log (W (r i) j)
def ratlog (r : Vec) (i j : Fin 5) (k : Fin 4) := logs r i k-logs r j k
def combine (r : Vec) (t : Fin 4 → ℝ) (i : Fin 5) := ∑ j, t j*logs r i j
def Independent (r : Vec) := ∀ t, (∀ i, combine r t i=0) → ∀ j, t j=0

variable {r : Vec}

lemma combine_centre (h : Frame r) (t : Fin 4 → ℝ) :
    ∑ i, combine r t i=0 := by
  unfold combine
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum]
  have hh : ∑ i, logs r i j=0 := log_sum h j
  rw [hh,mul_zero]

lemma free (h : Frame r) (hs : Independent r) (y z : Fin 5) (hne : y≠z) :
    Many.Free (ratlog r y z) := by
  intro b hb
  let α : K := ∏ j, (W theta j)^(b j)
  let t : Fin 4 → ℝ := fun j => b j
  have hh (i : Fin 5) : realEmb h i α=∏ j, (units r j i)^(b j) := by
    simp only [α,map_prod,map_zpow₀,unit_image]
  have hn (i : Fin 5) (j : Fin 4) : units r j i≠0 :=
    (all_units (r i) (h.root i) j).2.2
  have hα (i : Fin 5) : realEmb h i α≠0 := by
    rw [hh]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hn i j)
  have hl (i : Fin 5) : log (realEmb h i α)=combine r t i := by
    rw [hh,Real.log_prod (fun j _ => zpow_ne_zero _ (hn i j))]
    simp only [Real.log_zpow,combine,t,logs,units]
  have he : log (realEmb h y α)=log (realEmb h z α) := by
    rw [hl,hl]
    simp only [Many.form,ratlog,mul_sub,Finset.sum_sub_distrib] at hb
    exact sub_eq_zero.mp hb
  have he' : realEmb h y (α^2)=realEmb h z (α^2) := by
    have hx : |realEmb h y α|=|realEmb h z α| := by
      rw [← Real.exp_log (abs_pos.mpr (hα y)),← Real.exp_log (abs_pos.mpr (hα z)),
        Real.log_abs,Real.log_abs,he]
    rw [map_pow,map_pow,← sq_abs,hx,sq_abs]
  have heq (i : Fin 5) : combine r t i=combine r t y := by
    have h₀ := common _ _ ((real_inj h).ne hne) _ he' (realEmb h i) (realEmb h y)
    rw [map_pow,map_pow] at h₀
    have hu := congrArg Real.log h₀
    rw [Real.log_pow,Real.log_pow,hl,hl] at hu
    norm_num at hu
    linarith only [hu]
  have hc := combine_centre h t
  have hsum : ∑ i, combine r t i=∑ _i : Fin 5, combine r t y :=
    Finset.sum_congr rfl (fun i _ => heq i)
  rw [hsum] at hc
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  have hzero : combine r t y=0 := (mul_eq_zero.mp hc).resolve_left (by norm_num)
  intro j
  exact_mod_cast (show (b j:ℝ)=0 from hs t (fun i => (heq i).trans hzero) j)

end Fifth


/-! ## Working in the field generated by two real roots -/

section Pair
open IntermediateField
open scoped Classical

abbrev PairField (x y : ℝ) := IntermediateField.adjoin ℚ ({x,y} : Set ℝ)

def chosen (x y : ℝ) : Emb (PairField x y) :=
  Complex.ofRealHom.toRatAlgHom.comp (PairField x y).val

lemma chosen_val (x y : ℝ) (z : PairField x y) : chosen x y z = ((z:ℝ):ℂ) := rfl

lemma pair_card (x y : ℝ) [FiniteDimensional ℚ (PairField x y)]
    (s : Finset ℂ) (hs : s.card ≤ 5)
    (h₁ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₁ ℚ x y) ∈ s)
    (h₂ : ∀ τ : Emb (PairField x y), τ (AdjoinPair.gen₂ ℚ x y) ∈ s) :
    Fintype.card (Emb (PairField x y)) ≤ 25 := by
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


variable (K : Type) [Field K] [CharZero K]

lemma image_ratio (x y : K) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y⁻¹)
    (A B : Emb K → ℝ) (ha : ∀ σ, σ x=(A σ:ℂ)) (hb : ∀ σ, σ y=(B σ:ℂ))
    (hA : ∀ σ, |A σ| ≤ exp 50) (hB : ∀ σ, exp (-50) ≤ |B σ|)
    (s : Emb K) (ha0 : A s ≠ 0) :
    ∃ a ∈ images K, (∀ i, |a i| ≤ exp 100) ∧
      a s=exp (log |A s|-log |B s|) := by
  let v := fun i => A i/B i
  have hv : v ∈ images K := by
    refine ⟨x*y⁻¹,hx.mul hy,fun i => ?_⟩
    simp [ha,hb,v,div_eq_mul_inv]
  have hu (i : Emb K) : |v i| ≤ exp 100 := by
    rw [show v i=A i/B i from rfl,abs_div]
    have hp := (exp_pos _).trans_le (hB i)
    rw [div_le_iff₀ hp]
    exact (hA i).trans (le_trans
      (show exp 50 ≤ exp 100*exp (-50) by rw [← exp_add];norm_num)
      (mul_le_mul_of_nonneg_left (hB i) (exp_pos _).le))
  have he : exp (log |A s|-log |B s|)=|v s| := by
    rw [exp_sub,exp_log (abs_pos.mpr ha0),exp_log ((exp_pos _).trans_le (hB s))]
    exact (abs_div _ _).symm
  rcases abs_choice (v s) with hl|hl
  · exact ⟨v,hv,hu,(he.trans hl).symm⟩
  refine ⟨-v,(images K).neg_mem hv,?_,(he.trans hl).symm⟩
  intro i
  simpa using hu i

end Pair


namespace Fifth
open scoped Classical
open IntermediateField

variable {r : Vec}

lemma ratio_bound {x : ℝ} (hx : x≠0) (h : |log x| ≤ 50) :
    exp (-50) ≤ |x| ∧ |x| ≤ exp 50 := by
  rw [← Real.log_abs] at h
  exact ⟨(Real.le_log_iff_exp_le (abs_pos.mpr hx)).mp (abs_le.mp h).1,
    (Real.log_le_iff_le_exp (abs_pos.mpr hx)).mp (abs_le.mp h).2⟩

lemma all_images (h : Frame r) {A : Type} [Field A] [CharZero A] (x : A) (hx : f x=0)
    (σ : Emb A) : ∃ i, σ x=(r i:ℂ) := by
  obtain ⟨i,hi⟩ := (all_maps h).surjective (σ.comp (evalAt x hx))
  have he : mapEmb h i theta=σ (evalAt x hx theta) := by rw [hi];rfl
  rw [complexValue,project,eval_theta] at he
  exact ⟨i,he.symm⟩

lemma pair_image (h : Frame r) (hb : ∀ i j, |logs r i j| ≤ 50)
    {A : Type} [Field A] [CharZero A] (x : A) (hx : f x=0)
    (j : Fin 4) (σ : Emb A) :
    σ (W x j)=Complex.ofReal (W (σ x).re j) ∧ exp (-50) ≤ |W (σ x).re j| ∧
      |W (σ x).re j| ≤ exp 50 := by
  obtain ⟨i,hi⟩ := all_images h x hx σ
  have hh := map_W σ.toRingHom x j
  change σ (W x j)=W (σ x) j at hh
  rw [hh,hi,Complex.ofReal_re]
  refine ⟨?_,ratio_bound (all_units (r i) (h.root i) j).2.2 (hb i j)⟩
  exact (map_W Complex.ofRealHom (r i) j).symm

set_option maxHeartbeats 1200000 in
lemma separated (h : Frame r) (hb : ∀ i j, |logs r i j| ≤ 50)
    (hs : Independent r) (y z : Fin 5) (hyz : y≠z) {L : ℝ} (hl : 10^560 ≤ L)
    (b : Fin 4 → ℤ) (hc : ∀ j, |(b j:ℝ)| ≤ 10^40*L)
    (hn : Many.form b (ratlog r y z)≠0) : exp (-L) < |Many.form b (ratlog r y z)| := by
  let A := PairField (r y) (r z)
  have hi (i : Fin 5) : IsIntegral ℚ (r i) := by
    rw [← project h i]
    exact (IsIntegral.of_finite ℚ theta).map (realEmb h i)
  let : FiniteDimensional ℚ (PairField (r y) (r z)) :=
    IntermediateField.finiteDimensional_adjoin_pair (hi y) (hi z)
  let X : A := AdjoinPair.gen₁ ℚ (r y) (r z)
  let Y : A := AdjoinPair.gen₂ ℚ (r y) (r z)
  let s := chosen (r y) (r z)
  have hx : s X=(r y:ℂ) := rfl
  have hy : s Y=(r z:ℂ) := rfl
  have root (x : A) (i : Fin 5) (hv : s x=(r i:ℂ)) : f x=0 := by
    apply s.injective
    unfold f
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero]
    change f (s x)=0
    rw [hv]
    have hd := h.root i
    unfold f at hd ⊢
    exact_mod_cast hd
  have hX := root X y hx
  have hY := root Y z hy
  let p : Finset ℂ := Finset.univ.image fun i => (r i:ℂ)
  have hp : p.card ≤ 5 := Finset.card_image_le.trans_eq (by simp)
  have hm (x : A) (hu : f x=0) (σ : Emb A) : σ x ∈ p := by
    obtain ⟨i,he⟩ := all_images h x hu σ
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he.symm⟩
  have hd := pair_card (r y) (r z) p hp (hm X hX) (hm Y hY)
  have hh (j : Fin 4) : Many.Allowed (images A) s (ratlog r y z j) := by
    have h₁ := pair_image h hb X hX j
    have h₂ := pair_image h hb Y hY j
    have hx0 := abs_pos.mp ((exp_pos _).trans_le (h₁ s).2.1)
    have hu := image_ratio A (W X j) (W Y j) (all_units X hX j).1 (all_units Y hY j).2.1
      (fun σ => W (σ X).re j) (fun σ => W (σ Y).re j)
      (fun σ => (h₁ σ).1) (fun σ => (h₂ σ).1)
      (fun σ => (h₁ σ).2.2) (fun σ => (h₂ σ).2.1) s hx0
    simp only [hx,hy,Complex.ofReal_re,Real.log_abs] at hu
    exact hu
  have hu (j) : |ratlog r y z j| ≤ 100 :=
    (abs_sub _ _).trans ((add_le_add (hb y j) (hb z j)).trans_eq (by norm_num))
  exact Many.four_logs (images_discrete A) hd (free h hs y z hyz) hu hh hl b hc hn

end Fifth


namespace Fifth

def M (x : ℝ) := x^2+x+128
def G (x : ℝ) := 5*x^4+10*x^3-1270*x^2-1275*x+16001
def chord (x y : ℝ) := 511*(x-y)^2/(M x*M y)
def Near (x y : ℝ) := 2*(511*(x-y)^2)<5*M x*M y

lemma M_pos (x : ℝ) : 0 < M x := by
  unfold M
  nlinarith [sq_nonneg (2*x+1)]

set_option maxHeartbeats 1400000 in
lemma chord_poly {x y : ℝ} (hx : f x=0) (hy : f y=0) (hn : x≠y) :
    chord x y^2-5*chord x y+5=0 := by
  have he : (x-y)*((511*(x-y)^2)^2-5*(511*(x-y)^2)*(M x*M y)+5*(M x*M y)^2)=0 := by
    unfold f at hx hy
    unfold M
    linear_combination (norm := (unfold G;ring1)) G y*hx-G x*hy
  have ht := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  have hM := mul_pos (M_pos x) (M_pos y)
  have clear (a b : ℝ) (hb : 0<b) (hh : a^2-5*a*b+5*b^2=0) :
      (a/b)^2-5*(a/b)+5=0 := by
    field_simp
    linear_combination hh
  exact clear _ _ hM ht

lemma short_chord {x y : ℝ} (h : Near x y) : chord x y < 5/2 := by
  unfold chord
  rw [div_lt_iff₀ (mul_pos (M_pos x) (M_pos y))]
  unfold Near at h
  linarith only [h]

lemma cross_log {x y z : ℝ} (hx : f x=0) (hy : f y=0) (hz : f z=0)
    (hxy : x≠y) (hxz : x≠z) (ha : Near x y) (hb : Near x z) :
    log (W0 y)-log (W0 z)=10*(log (x-y)-log (x-z)) := by
  have he : chord x y=chord x z := by
    apply mul_left_cancel₀ (show chord x y+chord x z-5 ≠ 0 by
      linarith only [short_chord ha,short_chord hb])
    linear_combination chord_poly hx hy hxy-chord_poly hx hz hxz
  unfold chord at he
  have hm := (div_eq_div_iff (mul_pos (M_pos x) (M_pos y)).ne'
    (mul_pos (M_pos x) (M_pos z)).ne').mp he
  have h₀ : (x-y)^2*M z=(x-z)^2*M y := by
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<511) (M_pos x)).ne'
    linear_combination hm
  have hh := congrArg Real.log h₀
  rw [Real.log_mul (pow_ne_zero _ (sub_ne_zero.mpr hxy)) (M_pos z).ne',
    Real.log_mul (pow_ne_zero _ (sub_ne_zero.mpr hxz)) (M_pos y).ne',
    Real.log_pow,Real.log_pow] at hh
  have hw (t : ℝ) (ht : f t=0) :
      log (128*511^5)+log (W0 t)=5*log (M t) := by
    have hn := (unit0 t ht).2.2
    rw [← Real.log_mul (by norm_num) hn,norm_shift t ht,Real.log_pow]
    simp only [M,Nat.cast_ofNat]
  push_cast at hh
  linarith only [hh,hw y hy,hw z hz]

end Fifth

/-! ## Certified fixed-point intervals with integer endpoints -/
namespace Boxes

def scale : ℤ := (10^235)^4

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
  let z := 2*(series (a-b) (a+b) 1000).2
  ⟨z,z+6002⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma tail {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/3) :
    (scale:ℝ)*(x^2001/(1-x^2)) ≤ 1 := by
  have h₂ : x^2 ≤ 1/9 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x+1/3) (by linarith : x-1/3 ≤ 0)]
  have h₃ : (2:ℝ)*scale ≤ 3^2001 := by
    rw [show (2001:ℕ)=200*10+1 by decide,pow_add,pow_mul]
    norm_num [scale]
  have h₄ := pow_le_pow_left₀ hx ht 2001
  rw [div_pow,one_pow] at h₄
  have hh : 2*(scale:ℝ)*x^2001 ≤ 1 := by
    apply le_trans (mul_le_mul h₃ h₄ (pow_nonneg hx _) (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _))
    rw [mul_one_div,div_self (pow_ne_zero 2001 (by norm_num : (3:ℝ) ≠ 0))]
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
  have h := series_ok (A:=a-b) (B:=a+b) (by omega) x rfl hx ht 1000
  have h₁ := Real.sum_range_le_log_div hx (show x<1 by linarith) 1000
  have h₂ := Real.log_div_le_sum_range_add hx (show x<1 by linarith) 1000
  rw [ratio] at h₁ h₂
  change partialSum x 1000 ≤ _ at h₁
  change _ ≤ partialSum x 1000 + x^2001/(1-x^2) at h₂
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


def logAbs (a : Box) (e : ℕ × ℕ) := logBox (magnitude a) e.1 e.2
def valid (a : Box) (e : ℕ × ℕ) : Bool :=
  decide (0 ≤ a.lo ∨ a.hi ≤ 0) && ready (magnitude a) e.1 e.2 &&
  decide (-50*scale ≤ (logAbs a e).lo ∧ (logAbs a e).hi ≤ 50*scale)

lemma valid_ok {a : Box} {x : ℝ} {e : ℕ × ℕ} (h : Holds a x) (hv : valid a e=true) :
    Holds (logAbs a e) (log |x|) ∧
    -50 ≤ log |x| ∧ log |x| ≤ 50 ∧ exp (-50) ≤ |x| ∧ |x| ≤ exp 50 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hv
  obtain ⟨ha,hb,hc,hd⟩ := hv
  obtain ⟨hp,ht⟩ := log_ok (abs_box h ha) hb
  have hl : (-50:ℝ) ≤ log |x| ∧ log |x| ≤ 50 := by
    simpa only [Int.cast_ofNat,Int.cast_neg] using interval ht hc hd
  exact ⟨ht,hl.1,hl.2,(le_log_iff_exp_le hp).mp hl.1,(log_le_iff_le_exp hp).mp hl.2⟩


end Boxes


/-! ## A numerical certificate of rank and a coefficient bound -/
namespace Fifth
open scoped Classical

abbrev Four := Fin 4 → ℝ
def RankData (r : Vec) : Prop :=
  ∃ B : Fin 4 → Fin 4 → ℤ, (∀ i j, |B i j| ≤ 100000) ∧
    ∀ i j, |(∑ k : Fin 4, (B i k:ℝ)*logs r k.castSucc j)-
      (if i=j then (100000:ℝ) else 0)| ≤ 1000

variable {r : Vec}

lemma rank_bound (hr : RankData r) (t : Four) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ i : Fin 4, |combine r t i.castSucc| ≤ C) : ∀ j, |t j| ≤ 5*C := by
  obtain ⟨B,hb,ha⟩ := hr
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |t i|) Finset.univ_nonempty
  let X := ∑ k : Fin 4, (B i k:ℝ)*combine r t k.castSucc
  have hu : |X| ≤ 4*(100000*C) := by
    have hh := sum_size Finset.univ (fun k : Fin 4 => (B i k:ℝ)*combine r t k.castSucc)
      (100000*C) (fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (by exact_mod_cast hb i k) (he k) (abs_nonneg _) (by norm_num))
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using hh
  let v := fun j => (∑ k : Fin 4, (B i k:ℝ)*logs r k.castSucc j)-
      (if i=j then (100000:ℝ) else 0)
  have hsum : ∑ j, v j*t j=X-100000*t i := by
    unfold v X combine
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hl : |X-100000*t i| ≤ 4*(1000*|t i|) := by
    have hh := sum_size Finset.univ (fun j => v j*t j)
      (1000*|t i|) (fun j hj => by
        rw [abs_mul]
        exact mul_le_mul (ha i j) (hmax j hj) (abs_nonneg _) (by norm_num))
    rw [hsum,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hh
    exact hh
  have hh := abs_sub X (X-100000*t i)
  rw [sub_sub_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100000)] at hh
  intro j
  exact (hmax j (Finset.mem_univ j)).trans (by linarith only [hu,hl,hh,hc])

lemma independent (hr : RankData r) : Independent r := by
  intro t ht j
  have h := rank_bound hr t (C:=0) le_rfl (by intro i;rw [ht,abs_zero]) j
  simpa using h

def coordinates (r : Vec) : Four →ₗ[ℝ] Four where
  toFun t i := combine r t i.castSucc
  map_add' := by
    intro t u
    ext i
    simp only [Pi.add_apply,combine,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c t
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,combine,mul_assoc,Finset.mul_sum,RingHom.id_apply]

lemma represent (h : Frame r) (hr : RankData r) (x : Vec) (hx : ∑ i, x i=0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, |x i| ≤ C) :
    ∃ t : Four, (∀ i, |t i| ≤ 5*C) ∧ ∀ i, x i=combine r t i := by
  have hi : Function.Injective (coordinates r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    have h₁ := rank_bound hr t (C:=0) le_rfl (by
      intro i
      change |coordinates r t i| ≤ 0
      simp [ht])
    ext i
    simpa using h₁ i
  obtain ⟨t,ht⟩ := (LinearMap.injective_iff_surjective.mp hi) (fun i => x i.castSucc)
  have he (i : Fin 4) : combine r t i.castSucc=x i.castSucc := congrFun ht i
  refine ⟨t,rank_bound hr t hc (by intro i;rw [he];exact hb _),?_⟩
  have hz := combine_centre h t
  rw [Fin.sum_univ_castSucc] at hx hz
  simp only [he] at hz
  intro i
  refine Fin.lastCases ?_ (fun j => (he j).symm) i
  linarith only [hx,hz]

end Fifth



namespace Fifth
open scoped Classical
variable {r : Vec}

lemma relation (h : Frame r) (hr : RankData r) (hu : ∀ i j, |logs r i j| ≤ 50)
    (u v : ℤ) (he : binary u v=1) (L : ℝ) (hl : 1 ≤ L)
    (hb : ∀ i, |log (beta r u v i)| ≤ 10*L) :
    ∃ k : ℕ, 0<k ∧ k ≤ 10^20 ∧ ∃ m : Fin 4 → ℤ,
      (∀ j, |(m j:ℝ)| ≤ 10^24*L) ∧
      ∀ i, (k:ℝ)*log (beta r u v i)=∑ j, (m j:ℝ)*logs r i j := by
  have hi := beta_unit theta theta_root u v he
  have hz : ∑ i, log (beta r u v i)=0 := by
    simpa only [beta_image] using log_zero h _ hi
  obtain ⟨t,ht,hw⟩ := represent h hr (fun i => log (beta r u v i)) hz
    (by linarith only [hl] : 0 ≤ 10*L) hb
  have ha : UnitAt (asOrder h) (beta r u v) := unit_at h _ hi (beta_image h u v)
  have hs (j) : UnitAt (asOrder h) (units r j) :=
    unit_at h _ (all_units theta theta_root j) (unit_image h j)
  obtain ⟨k,hk,hk',m,hm,hx⟩ := force_relation (trace_ok h) (by decide) (by decide)
    (beta r u v) (units r) ha hs (fun j i => hu i j) t hw
  exact ⟨k,hk,hk',m,fun j => by linarith only [hm j,ht j,hl],hx⟩

lemma close (h : Frame r) (u v : ℤ) (he : binary u v=1) : ∃ i, |beta r u v i| ≤ 1 := by
  have hi := beta_unit theta theta_root u v he
  have hz : ∑ i, log (beta r u v i)=0 := by
    simpa only [beta_image] using log_zero h _ hi
  by_contra! hn
  have hl : 0 < ∑ i, log (beta r u v i) := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [← Real.log_abs]
    exact Real.log_pos (hn i)
  exact hl.ne hz.symm

end Fifth


namespace Fifth
open Boxes

def B0 (x : Box) := quot (plus (plus (minus (minus (cint 809143809406)
    (times (cint 80609694800) (x)))
    (times (cint 64546865615) (times (x) x)))
    (times (cint 715127120) (times (times (x) x) x)))
    (times (cint 255440210) (times (times (times (x) x) x) x))) 261121

lemma ok0 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B0 b) (W0 x) := by
  have ht := Boxes.div (Boxes.add (Boxes.add (Boxes.sub (Boxes.sub (const_ok 809143809406)
    (Boxes.mul (const_ok 80609694800) (h)))
    (Boxes.mul (const_ok 64546865615) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 715127120) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 255440210) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<261121)
  simpa only [B0,W0,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat] using ht

def B1 (x : Box) := quot (minus (plus (plus (minus (cint (-1254309313))
    (times (cint 286539370) (x)))
    (times (cint 6540176) (times (x) x)))
    (times (cint 1179578) (times (times (x) x) x)))
    (times (cint 927) (times (times (times (x) x) x) x))) 8355872

lemma ok1 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B1 b) (W1 x) := by
  have ht := Boxes.div (Boxes.sub (Boxes.add (Boxes.add (Boxes.sub (const_ok (-1254309313))
    (Boxes.mul (const_ok 286539370) (h)))
    (Boxes.mul (const_ok 6540176) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 1179578) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 927) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<8355872)
  simpa only [B1,W1,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat,Int.cast_neg] using ht

def B2 (x : Box) := quot (minus (plus (minus (minus (cint 274621)
    (times (cint 574038) (x)))
    (times (cint 207328) (times (x) x)))
    (times (cint 16774) (times (times (x) x) x)))
    (times (cint 13) (times (times (times (x) x) x) x))) 114464

lemma ok2 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B2 b) (W2 x) := by
  have ht := Boxes.div (Boxes.sub (Boxes.add (Boxes.sub (Boxes.sub (const_ok 274621)
    (Boxes.mul (const_ok 574038) (h)))
    (Boxes.mul (const_ok 207328) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 16774) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 13) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<114464)
  simpa only [B2,W2,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat] using ht

def B3 (x : Box) := quot (minus (plus (plus (minus (cint (-99200011))
    (times (cint 863815) (x)))
    (times (cint 9158489) (times (x) x)))
    (times (cint 567843) (times (times (x) x) x)))
    (times (cint 450) (times (times (times (x) x) x) x))) 4177936

lemma ok3 {b : Box} {x : ℝ} (h : Holds b x) : Holds (B3 b) (W3 x) := by
  have ht := Boxes.div (Boxes.sub (Boxes.add (Boxes.add (Boxes.sub (const_ok (-99200011))
    (Boxes.mul (const_ok 863815) (h)))
    (Boxes.mul (const_ok 9158489) (Boxes.mul (h) h)))
    (Boxes.mul (const_ok 567843) (Boxes.mul (Boxes.mul (h) h) h)))
    (Boxes.mul (const_ok 450) (Boxes.mul (Boxes.mul (Boxes.mul (h) h) h) h))) (by decide : (0:ℤ)<4177936)
  simpa only [B3,W3,show x^4=x*x*x*x by ring,show x^3=x*x*x by ring,
    sq,Int.cast_ofNat,Int.cast_neg] using ht

def WI (b : Box) : Fin 4 → Box := ![B0 b,B1 b,B2 b,B3 b]

lemma WI_ok {b : Box} {x : ℝ} (h : Holds b x) (j : Fin 4) : Holds (WI b j) (W x j) := by
  fin_cases j;exact ok0 h;exact ok1 h;exact ok2 h;exact ok3 h

def num (m : ℤ) := m^5-1275*m^4*scale-3830*m^3*scale^2+
  322570*m^2*scale^3+406405*m*scale^4-4047615*scale^5

def contains (b : Box) : Bool :=
  decide (b.lo ≤ b.hi ∧
    ((num b.lo ≤ 0 ∧ 0 ≤ num b.hi) ∨ (num b.hi ≤ 0 ∧ 0 ≤ num b.lo)))

lemma locate (b : Box) (hb : contains b=true) : ∃ x : ℝ, f x=0 ∧ Holds b x := by
  simp only [contains,decide_eq_true_eq] at hb
  have hs := scale_pos
  have hm (m : ℤ) : f ((m:ℝ)/scale)=(num m:ℝ)/(scale:ℝ)^5 := by
    unfold f num
    push_cast
    field_simp
  have lo (m : ℤ) (h : num m ≤ 0) : f ((m:ℝ)/scale) ≤ 0 := by
    rw [hm]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have hi (m : ℤ) (h : 0 ≤ num m) : 0 ≤ f ((m:ℝ)/scale) := by
    rw [hm]
    exact div_nonneg (by exact_mod_cast h) (by positivity)
  have hf : Continuous (f : ℝ → ℝ) := by unfold f;fun_prop
  have hh : (b.lo:ℝ)/scale ≤ (b.hi:ℝ)/scale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb.1) hs.le
  have hI : (0:ℝ) ∈ (f : ℝ → ℝ) '' Icc ((b.lo:ℝ)/scale) ((b.hi:ℝ)/scale) := by
    rcases hb.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact intermediate_value_Icc hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
    exact intermediate_value_Icc' hh hf.continuousOn ⟨lo _ h₁,hi _ h₂⟩
  obtain ⟨x,⟨hl,hu⟩,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  unfold Holds
  rw [mul_comm (scale:ℝ)]
  exact ⟨(div_le_iff₀ hs).mp hl,(le_div_iff₀ hs).mp hu⟩

def pad (n : ℤ) : Box := ⟨n*10^64,(n+2)*10^64⟩
def covers (u v : Box) := decide (v.lo ≤ u.lo ∧ u.hi ≤ v.hi)

lemma widen {a b : Box} {x : ℝ} (h : Holds a x) (hc : covers a b=true) : Holds b x := by
  rw [covers,decide_eq_true_eq] at hc
  exact ⟨(show (b.lo:ℝ) ≤ a.lo by exact_mod_cast hc.1).trans h.1,
    h.2.trans (by exact_mod_cast hc.2)⟩

def ok (a : Box) (s : ℕ × ℕ) (b : Box) := valid a s && covers (logAbs a s) b

lemma read_log {a b : Box} {x : ℝ} {s : ℕ × ℕ} (h : Holds a x) (hc : ok a s b=true) :
    |log x| ≤ 50 ∧ Holds b (log x) := by
  rw [ok,Bool.and_eq_true] at hc
  obtain ⟨h₁,hl,hu,_⟩ := valid_ok h hc.1
  rw [Real.log_abs] at hl hu h₁
  exact ⟨abs_le.mpr ⟨hl,hu⟩,widen h₁ hc.2⟩

def rootsI : Fin 5 → Box := ![⟨-163495947066072916648772244546984885342549735564969025378094336689476216868566133129740607897947527220017625592663596889288240604834814186083966081342489449608673055093581519252291738907494154404667667948410008862163814083584683987957430807276916699035565073765081004255184647865684437112938549516534617838832173653455895676760293263362675129204556463112176584175376557947515891580221083596276820173615775538228800845445131213996041075493323211649466378121493295023949392634304370459145573724089988640151660401814651864421173324174039917186044831132436272400961104752906005409114220058086838271882413951521176657700476480950841993389449962940456837432540808343593244614767481717669498992412700749535034865707281805052734313429076188476936212839839914771498602332348313033685649801120977186623410955722320602361317544699204212815817685031151668784762376916998471503963157392022390672586595308199113886384470804155378087474975056803791194650851,
    -163495947066072916648772244546984885342549735564969025378094336689476216868566133129740607897947527220017625592663596889288240604834814186083966081342489449608673055093581519252291738907494154404667667948410008862163814083584683987957430807276916699035565073765081004255184647865684437112938549516534617838832173653455895676760293263362675129204556463112176584175376557947515891580221083596276820173615775538228800845445131213996041075493323211649466378121493295023949392634304370459145573724089988640151660401814651864421173324174039917186044831132436272400961104752906005409114220058086838271882413951521176657700476480950841993389449962940456837432540808343593244614767481717669498992412700749535034865707281805052734313429076188476936212839839914771498602332348313033685649801120977186623410955722320602361317544699204212815817685031151668784762376916998471503963157392022390672586595308199113886384470804155378087474975056803791194650850⟩,
    ⟨-42832615495152899630358858007300649631896152246660526758127253252225395731328572707790569730930554218524602767859677567417206030948034227148222805773784304280078737449272227471072000456524641964317294312689529991741855715647009893436267218997354015880961116873727003043145126016020160036292322397745077851873255242476832899852640048762827771215825163241719214253519557672967067911064431290725719557092281128821603320006402164551397868903234705625187579504677231089704908665898350216536007153283445958036523089917180081666009294534947355710277670453505548125568668164360219522905779977061540979237846184700314967314288965655794322217216580375735626488794599053839857328804453624888748428680121158593101267277863184139055704048319745996511458917303428360896581124393287389568518581562086000932827847484727362908389339607797391741581429949442653384403981988343983843775189564765424233236876032952124555707745516833376336061973468798186079481549,
    -42832615495152899630358858007300649631896152246660526758127253252225395731328572707790569730930554218524602767859677567417206030948034227148222805773784304280078737449272227471072000456524641964317294312689529991741855715647009893436267218997354015880961116873727003043145126016020160036292322397745077851873255242476832899852640048762827771215825163241719214253519557672967067911064431290725719557092281128821603320006402164551397868903234705625187579504677231089704908665898350216536007153283445958036523089917180081666009294534947355710277670453505548125568668164360219522905779977061540979237846184700314967314288965655794322217216580375735626488794599053839857328804453624888748428680121158593101267277863184139055704048319745996511458917303428360896581124393287389568518581562086000932827847484727362908389339607797391741581429949442653384403981988343983843775189564765424233236876032952124555707745516833376336061973468798186079481548⟩,
    ⟨30622834728455726519598020095110386256917285036913026635039304798210870822997726347436801134255824173167240252995788076244830810856634313090539582164370294310908518170155941392920404791575180797638035323164539531757124071473612644838113016217719379343035871344251355489479373295852839379238302413606338671465546562557661725078589148472122795400963064003286773043726856460754105959423623193889884979960461641948600469650016056019881877530801266839100289180519758450716152867534345535604658637847333531493651479342577400257304460271126398147374746522057753384712141613961393329202632379321202965309438688977709699548845835743360402033902923817881170453376509375322067673994690001130529816687080788187071467375240661915989518488503268746304532584440445114601087699521582989611996306558366911033232838961973091213488100341604094782150814860964741484117748957311627614032389430060027531764127451869390564174771471530779989294564869599546471301037,
    30622834728455726519598020095110386256917285036913026635039304798210870822997726347436801134255824173167240252995788076244830810856634313090539582164370294310908518170155941392920404791575180797638035323164539531757124071473612644838113016217719379343035871344251355489479373295852839379238302413606338671465546562557661725078589148472122795400963064003286773043726856460754105959423623193889884979960461641948600469650016056019881877530801266839100289180519758450716152867534345535604658637847333531493651479342577400257304460271126398147374746522057753384712141613961393329202632379321202965309438688977709699548845835743360402033902923817881170453376509375322067673994690001130529816687080788187071467375240661915989518488503268746304532584440445114601087699521582989611996306558366911033232838961973091213488100341604094782150814860964741484117748957311627614032389430060027531764127451869390564174771471530779989294564869599546471301038⟩,
    ⟨147709856704609893109396937113087644068118041613660349935635712662209956744548020834184491605102192024282492249312711312339117967409004169155396029180932144785641125144280695697175853938177507552760270400733503075315169903123141589819828394399645035867573904323737445206604505698351621140048550877404769256616066314506005943093201874268245410073078338854962552995730529959797740111569120562903380585970596745669684056469963245701257622052838737041672825313213013949853235377599939865947768290970993585032397495432202015497711696320427172929867897733787534296705230126191588063521206857384997068493064411749261054659553010223443485046613732685136841066079261257661025855437904592428038602432079815131433359385152909617305800181248118882308879937995235402010083549950654436230618180677333920458966565355124944059799093907370444140096221037480101485200894191824240711650847403462296960786620738097765362128839061113251382062784988044521723154207,
    147709856704609893109396937113087644068118041613660349935635712662209956744548020834184491605102192024282492249312711312339117967409004169155396029180932144785641125144280695697175853938177507552760270400733503075315169903123141589819828394399645035867573904323737445206604505698351621140048550877404769256616066314506005943093201874268245410073078338854962552995730529959797740111569120562903380585970596745669684056469963245701257622052838737041672825313213013949853235377599939865947768290970993585032397495432202015497711696320427172929867897733787534296705230126191588063521206857384997068493064411749261054659553010223443485046613732685136841066079261257661025855437904592428038602432079815131433359385152909617305800181248118882308879937995235402010083549950654436230618180677333920458966565355124944059799093907370444140096221037480101485200894191824240711650847403462296960786620738097765362128839061113251382062784988044521723154208⟩,
    ⟨12777995871128160196650136145346087504649410561161056175565546572481280785032348958655909884889520065241092495858214775068121497857517209930986253275770971314792202149228417109633267480634266108018586656537201496246833375824634939646735756615656906299705916414970819206602245894887500136629944018623268587762623816018869060908441142289385134694946340223495646472389438729199931113420292771130209274164776998279432119639331554076826299444812917913393880843132437753713084913055068435274129153948555107481662134516957052530332166462117433701819079857330096532845112401177113243539296160798442179217317757035494520870806366600639832428526149886813174452401879636764450008414139340748999679001973661304809631306224751417658494698807644546844834259234707662615784012207269362997411553895447362356064039398889949929996419690058027065635152079082149479199847715756206587022055110123265490413272723151184082515788605788344723052179598667957909079677153,
    12777995871128160196650136145346087504649410561161056175565546572481280785032348958655909884889520065241092495858214775068121497857517209930986253275770971314792202149228417109633267480634266108018586656537201496246833375824634939646735756615656906299705916414970819206602245894887500136629944018623268587762623816018869060908441142289385134694946340223495646472389438729199931113420292771130209274164776998279432119639331554076826299444812917913393880843132437753713084913055068435274129153948555107481662134516957052530332166462117433701819079857330096532845112401177113243539296160798442179217317757035494520870806366600639832428526149886813174452401879636764450008414139340748999679001973661304809631306224751417658494698807644546844834259234707662615784012207269362997411553895447362356064039398889949929996419690058027065635152079082149479199847715756206587022055110123265490413272723151184082515788605788344723052179598667957909079677154⟩]

def shifts : Fin 5 → Fin 4 → ℕ × ℕ := ![![(0,10),
    (2,0),
    (10,0),
    (5,0)],
    ![(0,17),
    (0,12),
    (4,0),
    (2,0)],
    ![(0,17),
    (7,0),
    (4,0),
    (0,4)],
    ![(0,10),
    (5,0),
    (0,11),
    (9,0)],
    ![(51,0),
    (0,5),
    (0,9),
    (0,14)]]

def gapShifts : Fin 5 → Fin 5 → ℕ × ℕ := ![![(0,0),
    (3,0),
    (4,0),
    (4,0),
    (10,0)],
    ![(3,0),
    (0,0),
    (2,0),
    (4,0),
    (10,0)],
    ![(4,0),
    (2,0),
    (0,0),
    (3,0),
    (10,0)],
    ![(4,0),
    (4,0),
    (3,0),
    (0,0),
    (10,0)],
    ![(10,0),
    (10,0),
    (10,0),
    (10,0),
    (0,0)]]

def starts : Fin 5 → ℤ := ![-17,-5,3,14,1277]

end Fifth


namespace Fifth
open Boxes

def unitGood (B : Fin 5 → Fin 4 → Box) (i : Fin 5) : Prop :=
  ∀ j, ok (WI (rootsI i) j) (shifts i j) (B i j)=true

def gapGood (C : Fin 5 → Fin 5 → Box) (i : Fin 5) : Prop :=
  ∀ j, i ≠ j → ok (minus (rootsI i) (rootsI j)) (gapShifts i j) (C i j)=true

def rootGood (i : Fin 5) : Prop :=
  contains (rootsI i)=true ∧ starts i*scale ≤ (rootsI i).lo ∧
    (rootsI i).hi ≤ (starts i+1)*scale

lemma brackets : ∀ i j : Fin 5, i ≠ j → 3 ≤ |starts i-starts j| := by decide +kernel
lemma startBounds : ∀ i : Fin 5, -17 ≤ starts i ∧ starts i ≤ 1277 := by decide +kernel

lemma make_roots (hr : ∀ i, rootGood i) : ∃ r : Vec, Frame r ∧ (∀ i, Holds (rootsI i) (r i)) ∧
    (∀ i, |r i| ≤ 2000) ∧ ∀ i j, i ≠ j → 2 ≤ |r i-r j| := by
  choose r hf hs using fun i => locate (rootsI i) (hr i).1
  have hc (i) : (starts i:ℝ) ≤ r i ∧ r i ≤ (starts i:ℝ)+1 := by
    simpa only [Int.cast_add,Int.cast_one] using interval (hs i) (hr i).2.1 (hr i).2.2
  have ha (i j) (hne : i≠j) : 2 ≤ |r i-r j| := by
    have hb : (3:ℝ) ≤ |(starts i:ℝ)-starts j| := by exact_mod_cast brackets i j hne
    rcases le_total (starts i:ℝ) (starts j) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hb
      exact le_trans (by linarith only [hb,(hc i).2,(hc j).1]) (neg_le_abs _)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hb
    exact le_trans (by linarith only [hb,(hc i).1,(hc j).2]) (le_abs_self _)
  refine ⟨r,⟨hf,?_⟩,hs,?_,ha⟩
  · intro i j hij
    by_contra hne
    have hh := ha i j hne
    rw [hij] at hh
    norm_num at hh
  intro i
  have hh : (-17:ℝ) ≤ starts i ∧ (starts i:ℝ) ≤ 1277 := by exact_mod_cast startBounds i
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,(hc i).1,(hc i).2]

lemma units_ok {B : Fin 5 → Fin 4 → Box} (hb : ∀ i, unitGood B i) {r : Vec}
    (hr : ∀ i, Holds (rootsI i) (r i)) (i : Fin 5) (j : Fin 4) :
    |logs r i j| ≤ 50 ∧ Holds (B i j) (logs r i j) := read_log (WI_ok (hr i) j) (hb i j)

lemma gaps_ok {C : Fin 5 → Fin 5 → Box} (hc : ∀ i, gapGood C i) {r : Vec}
    (hr : ∀ i, Holds (rootsI i) (r i)) (i j : Fin 5) (hn : i≠j) :
    Holds (C i j) (log (r i-r j)) := (read_log (Boxes.sub (hr i) (hr j)) (hc i j hn)).2

end Fifth



namespace Fifth
open Boxes

def bounded (a : Box) (n : ℤ) : Bool := decide (-n*scale ≤ a.lo ∧ a.hi ≤ n*scale)

lemma bounded_ok {a : Box} {x : ℝ} {n : ℤ} (h : Holds a x) (hc : bounded a n=true) :
    |x| ≤ (n:ℝ) := by
  rw [bounded,decide_eq_true_eq] at hc
  simpa only [abs_le,Int.cast_neg] using interval h hc.1 hc.2

def sum4 (u : Fin 4 → Box) := plus (plus (plus (u 0) (u 1)) (u 2)) (u 3)

lemma sum4_ok {u : Fin 4 → Box} {x : Four} (h : ∀ i, Holds (u i) (x i)) :
    Holds (sum4 u) (∑ i, x i) := by
  rw [Fin.sum_univ_four]
  exact Boxes.add (Boxes.add (Boxes.add (h 0) (h 1)) (h 2)) (h 3)

def rankOK (P : Fin 4 → Fin 4 → ℤ) (B : Fin 5 → Fin 4 → Box) (i j : Fin 4) :=
  bounded (minus (sum4 (fun k => times (cint (P i k)) (B k.castSucc j)))
    (cint (if i=j then 100000 else 0))) 1000

lemma certify_rank {P : Fin 4 → Fin 4 → ℤ} {B : Fin 5 → Fin 4 → Box} {r : Vec}
    (hp : ∀ i j, |P i j| ≤ 100000) (he : ∀ i j, rankOK P B i j=true)
    (h : ∀ i j, Holds (B i j) (logs r i j)) : RankData r := by
  refine ⟨P,hp,fun i j => ?_⟩
  have hh := bounded_ok (Boxes.sub (sum4_ok
    (u:=fun k => times (cint (P i k)) (B k.castSucc j))
    (x:=fun k => (P i k:ℝ)*logs r k.castSucc j)
    (fun k => Boxes.mul (const_ok _) (h _ _)))
    (const_ok (if i=j then 100000 else 0))) (he i j)
  simpa only [apply_ite (Int.cast : ℤ → ℝ),Int.cast_ofNat,Int.cast_zero] using hh

def normI (b : Box) := plus (plus (times b b) b) (cint 128)

def nearOK (i j : Fin 5) :=
  let x := rootsI i
  let y := rootsI j
  let u := minus x y
  decide ((times (cint 2) (times (cint 511) (times u u))).hi <
    (times (times (cint 5) (normI x)) (normI y)).lo)

lemma certify_near {r : Vec} (h : ∀ i, Holds (rootsI i) (r i))
    {i j : Fin 5} (hc : nearOK i j=true) : Near (r i) (r j) := by
  have hm (k : Fin 5) : Holds (normI (rootsI k)) (M (r k)) := by
    simpa only [M,normI,sq,Int.cast_ofNat] using
      Boxes.add (Boxes.add (Boxes.mul (h k) (h k)) (h k)) (const_ok 128)
  have hh := Boxes.sub (h i) (h j)
  have hl := (Boxes.mul (const_ok 2) (Boxes.mul (const_ok 511) (Boxes.mul hh hh))).2
  have hu := (Boxes.mul (Boxes.mul (const_ok 5) (hm i)) (hm j)).1
  simp only [nearOK,decide_eq_true_eq] at hc
  unfold Near
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  rw [sq]
  simp only [Int.cast_ofNat] at hl hu
  exact hl.trans_lt ((Int.cast_lt.mpr hc).trans_le hu)

end Fifth

namespace Fifth
open Boxes

def unitBoxes : Fin 5 → Fin 4 → Box := ![![pad (-6346729508577535013894213644069418610986500409278331357359784870146949359359028085786006982276367532431571028244864186199524072421090944457907739721821965117632999857686268681403769917269495005279257431375304108889457665651692246930638472726191855867551244251220892897608429912661857283990126104020947009667703279767377548545194435571112738063140901729954553067093430246037147221522348409321022492136599019319759273765088193297396540747108525629825500300761778054047939759586259049255282808962505771694209807034275022354265162682169363707275266725447428225723864418919399444664139864666395861684055544306361163211976619817125066540948311407841569587844293045911138328680463182960668923893702089408933317447818182603772991442789329435350299939248969784521633876689352712546164018993564304642450771914515065476505971276647951303774147649518794231005740700875549044996869807546254),
    pad 1631713307621234034692774965260987184259351666918896474474635019986617485883448876384646375276288277416699522532163876568635806783343325411754240924978050153536342414086732177618782851216887160843621083640178213821533355277446032640497363634440843285779830361225147627269453212417465037897668775870950979303346439557411813381588129063025543617782443302447893987160180786543572270878365979912986574080092268355153614911000285734706432834336637535388970181872557994168758838255611539024256952482166116790336767342826479043592298475440975324506314922505428710022507735640768495859179814468204690112314981647972676646454577696060240720200363214566799884231860249872754782309179797763514402401560057899638755455489455149648435466578419272999292637901915967211984158747782047056398911685291899011908197441522873741457495862687887519557218825846039962214524231450462982423179004908154,
    pad 6954976162951437842719669882005490460948037930281750480179541609252622972514219999234583854040712960061329948329397807130804346945126384778856501150414609683024950709264529732291303325085353293029910961783101230170295213443498216592118449742202741313083930950152528044044696893356287062618753006107600867334052233107239032126434325551040956174873725801003221383482769079502737509420845435138445361186746796531208798621936681432184891199308305004371946300717635440724109324146934460767889723491224374544517147777007428280998562284300211970202124792646124164324720939089830600996430624583294528171715434404494138084948931419567499569349080526939944615761609953411431812249144427407679522528420426080968083615024739800304918172440174508191983623503998059604744755658071364448267016086389087780428800676123500961782113505773906002187712856998970829493292290903214237709330826639324,
    pad 3586020518732577184384241137198531830093899139891506153171978065533395683700004507233130300600384240350045953441041951019416872378180551210737322018564239465009231807591993176879263494584626345511142747830750159385913316734276361129794176763109296208319133968927246140491234411713450018425709311792144154723473313900727922615769821050444496819057485082950183899719836044521530605711689508172754491053133371751040525098395393773311674522802924375717284512663967674163693517723810745672741274336081778264644421197917380442660006969636226525334350289439182985359796320983170279516362204423203226194766598208244052671210721036009045391128013217504178956251603348774647917561863925618900549431338473713461516947846252478373604584071054841595856389179121524257451232200494891219331018681098185345319840239872432291637863896181560739544568488475670444534063175456196025337955720494127],
    ![pad (-11252522717401191711963204488713361463628376968011735108275886778697722629080575221485025083323849067148988662375875514883918924304492233589677857568666608256818224526867865143149485277728414265681263783785127241942073853653060657102825877908450318216035072493206672784519807959573265656604673507304336324541503254872972905809639342767176500443272705664390164166293715433354408549762168746670830507965393786248544635050016477696597778438118046619252512658349075075738712320577475929693226642255219835917520253079329111780557384727436940952028082457377744908087505036898727305627366112516558531289525499940814254383024040912702862093492803330693922903559755319519922507728676848722406588082250483687705881839095241865220376107214767134159126867635471169986532594947778454469212142552577945406383919877668295936526887907966992762748101848525064762678173023235543536166557067058425),
    pad (-7698585777297219446428399170660671952853967964406403915830601125569386873822088544427487913016456698471676992139690764115009653634067677636714521710240206582494901604267453828724443615034637066575860985477709449735546144691442965225784865347398690523785466518667429081885513699539821405498997319489838564602097161138777589956822891005913459791843238054923785856165919702049405768102591252630405829007540008206679472405884223146758998152880154673001403266774738770287736614640996160616689360915688005433203648515317659087846527743900715241652267321460451152074907981176372356389038191783011419888881967763364860248910460740583450964710530585086201458623694602032557400391477984331493211191234056045853884178880960594101827698036925492039758853578851841296211221358076722523401400776496815726994064995879999621858542885012657177116808650971151708666576723923679003563821302337426),
    pad 3039977600078689868176085571752186152255192902716212340023607512899756249340637672262567834639932795206052502750969953387527711566816025729650253312884894593542747645102230614346712443142005738176690610771127578491613621267726869673009628867039883840845311755574998897052270007482929776482438650987840023543371210149155559176919172462260831913399569569039315523707764394435843907838080162178897460707541396865631306650160068849336038759518156066933397594510796049103756383537664155728174215384378872410892843186530622466050131062600767522581468732414424293166656524700781526111678213271843653131923849049739212735371575665241890269169396317859726521388940037367185998781415311647019403170698648262123195549914977833602146101487618233733152355308065125599762217250749486728776802792452989805280878589027460547651384126264518122722681582232094460941327789334138891089354278111384,
    pad 1893447894612953092513560053063411125993288253875505077942761161911982540989067410174550748240359268858280077763158059886590797287104075170114255105869834269764943038046679710540804111219016102415851384837275601672179180371069676126323564353688014788333063498601277434701567736851346971283866454232923202822593274394386900406397878979107176465362781738263609277225208040020377218223653522643388334381170297586212857108429801309618570739343458078607408896117996663182591468912958499775080654080212122551037398163248616865500724580960162825721466506609764520742908767666333661672125356065980977132452132201900423889708063901108748073163397326866533260555888705419990797378421045419789269826385392773669829076939742345327593628578902102927468283205493452905966367867235015200168441847636345073070706572354090288893634817580111124211106162276140855007180303604333000386061825686867],
    ![pad (-11309981316709467692218359627411085989739460138015553575496746692874871180400385314776457722492749457415647336290447373928074019269516120527326271451730183098494594617706971860959243744521704200380028947611937080705458238821879035438715781681412165196175706345934412377812032006754556630599816588144080176006329498298111388432222884033705395489950204660256126948221002430200975784714156442232435790562483776754202348219705319468542624318516463227153779099420308806193042917624542173930969911795880691426205561297341276548941070226988673930867619545102698720460084456431587641339942106529741826388703394968818768919722684209282187588055043174943783170635287788022047529501276729084794441433481186095423891450654491451204000323150544452556402345482346514158805566370163706716422586501889069726312544728362438917116846101861323570539052594370025300450560701115517340553924714734437),
    pad 5496097482059996317377827622241867968573586132530932041035942010142740743199385735849597359306725051918995425647411987822988263951640671586200548029472850745212459745717818898745937299631376013024733385794152094667156963071136195454242869929939300739601687428982921429261180375322706537250979278281753556485427269982591776926449997939893345440766919054829578037986114313164213352484408171844795386671186570691044463646875289690938940502417025166978044614031074627864352599753646346148101353160870821283069660630555683352002170292596007447817319533362477565497731385235724032830217074446612505216398797355161581323020245886404634778413814169432636373106944059470781083606562134401181484200602261986402150821697370550091256844155989127174148640079468733183686674035296320342350299826014301200630541882989077150620233981919362378765658917563565933822563084463211289970024464263111,
    pad 3248258344704126938710454016877240182947140282270980743097992105384705388807710028223733192868434055627938523519823428207800345776324292285010074598258802378281446084976745071891641137159045647505433380869587749799103231665278777728316766600350722833429756703460454940962239684633950720387963631242314762832478046317576419536106171548667135100021228703436954491861804458113047252137336403731036357238434522556996888525889253815219219992452459363857871711000468526110542970575239458257766481926266316035529680352378132619728100688960518112493601168100170432746132099301712868036487755284056434387455048753793696690091630913194639251699079530100209082913807295170917502496012790330379453991441774402622057419687857174766823996308961570975732011025937898763073868761588174739617919960123640167709933017187108440234102147925556804462185808179660862372691997488113308556735595543334,
    pad (-2613097024975117334983273672007138600846938325547355252566697408107437224877417292516243217278822597502506682518701968221971449757065692762343797670745481387622665962671492933887979240785014986764708480052522638797923809378601120822031165836247735645277765005054949230901636357345759570749853712663117765394589473762809642535671900025275202723114211058588139170561003403348424272824396902840942381306678929155297357184830916518633918638002091066391797798650707596297514544107321663016364864524365886373695131055821859958752058926540111742667410105118606604410106749092454068209503729711828285558401439219139086003584083493013704065603607906764365016032301967633094840392652711276240289669429312248185305370515223656363556437849839694485231402265702941593160420421984609070525472439394147404421669554376806419706774994780698970630009524974942309730759086321042810951464792774599)],
    ![pad (-6590139388813369681002233703605596058222880097989120450635724695695195725198795694968114272958754250304986120146512849329299500892635417634401949058300085457930757877138717411236346693717240543043251957000046535824711707206772806950720279098010400341256039559735165504420258592574815851538833307859653395712408697706734951091064583717791196600026948920227051939503287730094603291310762938551443969388540896796278615114598039191787469430729298153906627025023483704141746213802485743418620909101639771790827880642961479772296494991594671562541961996952972829523657835391072760988181013269412675812580545679047394369394283014450548258704063524901558693119070650726381855504671420624157968144019300208565322206379202918174873768791815651483782755571652135204232663829329556387757960031258961431248006162524132370575946153663026750313043806168104054590528870032857807263420326933967),
    pad 3588974322688258038553473814065077018367711198034441070780249345414495514577619316776077581379546551634046074267901471535965181082032419091869293105925969781410528582628284996452766408589860473502309194383647248730863142707610974144886649341765839930067040422387518726076399126880676493524211539353169061112294026720443530854122626428301966531611104856729762609177140848951355081246090365631836071352537483692329082673810199408669597132776621849745675785327708045103045859032721407488782694750689014657664846618081183101014651256309967223898185391104121395055850066735619426606940262221954258965234353232688108163591302076050193810803088301575234582238373990394410545876930896124740047905391803844593118389882388581448581659025021864220779262220425227822993548759897904058747206259630341277545284979072743746311721045280148110626690356285310445659063879447967961895392167663683,
    pad (-7509943316051061116458185444715189975015866479403489532315203202421245984911746144201823673666211095049554516450133362576147633331266119278416846569204742811954907809905034184463368747293831866815564262552041691276687337809007995674491764814590827432897029716920981062404764147217390136336967294097418391954969364810765699029383100472240518478174575331118557523083211150579447475798123879488618258322614351859016033521045528704688829544581862299771578792982119973301097789047834817433330280424177271815078156583390612635345813095784246101188280398075678825491213114868462204299514756191914744972044649601638092190733199782279428722533162908906933811899749164165110094121331321367076577260728171495988262486395967178099613970117475140180386535700160520366017941012955875395744606073366350880963541485578939212303400370766331304052875333738898658703984267890440288904551175760268),
    pad 6784880691408049145257322712245963658387709110092585172281399774861538318076229085250924698892989455430289122195113207940737277369309420750044830586158305671066407556712486673667454198388984579813702311799276136207331448934320581729268420043559435814275043245490918379522229275606252882443947869858811482504543519985514847201593664822658383230362990707657208472498684322096173651078427775261158862321028764273123664112968667264267001814728137374066070585194283968562469983402939124893326269854112287614278013797882086393608607380549641329885727584024801542818780240133640058435774008017084022689415300901830742297309975960456430606542002179476111103592663651524638118020711528746053715077432368273114189479735742615791848771750677511971579981368190150515174668909385082377180015614178245522435262785905990889059857803149123161225620420580521550282946568247179963270576774380454],
    ![pad 35499372931501564099078011463799462122577217613294740491768143037414738894038784317015604061051720307301193147057699924340816516887734716209313817800518841930876576879399823096748845633236854014383802119772414967361701465333404746422900411414064739621018062650097143564360528471564495422733449507329016905927944730645196793878121246089785830596390760974827896121111435839687134847309436536775732760053017479118784872149408029654324412934472333630138419083554645640121441211590762896298100272115246070828763502053906890456060112628189650152712930724880844683795111747640787152619629096982108895174864984895041580884117627953560664481200221438380834355158406804179490221415088181392027921553453059400628412943947118838372241641946456673549611907938439603871204701836624430119556708079290281206395242683069932700725651440139294387374345898581988348725003295259467728980771916273080,
    pad (-3018199335072268944195677230907260218346681033077865670460225249974466869838365384582833402946103182498064030307786571812579598182948738453109560350136664097664429138165382244093042944403486580794802678340268107484007316364750237013842017558747293431663091693928158700721519015081026663173862274016035032298970575121669531205337862425307395798317229159083448778157516246609734936506273264759212203096276314531847688825801551687555972316650129879111287314456601896848420682400983132044451639478037947297867626076145686408762592280446234754569552525511576518501181206435739598907298959353760034405066164472457505884155664917931618344706735100488469380953483697705389011401194843957942723316320067684780140488188253687086446271722504772354461686622958086922453160184899548934095016994439725763089959307704695016530908004874740831832759448723764633029574471437963230724774334497524),
    pad (-5733268791683193533148024025919726821134504635865454030985938025115838625750821555519061207882868715845766458150057826149984770957000583515099982492353563842894236629438471234066288158092572811896470690871774867184324728567495868318953080395002520554461969692267000819654442438255777423152187994240337261754932124763205311810076569089728404710119948742360933875969126781472181193598138121559760920810108364094820960276940475392051320406697058135391636813246780042637310889212003257320500140377692291175861514732525570731430980940077251504088914295085040064746296448223862790845081836947279870719049682606388955319678938215724600367684393465992946408164608121784425219405241208018001802429832677249725074098231607630574274300119279172720481454137840563601562900657453150520917132765599366872456070796759130737364199409197649625319704913671827494103327809835026148450869524533777),
    pad (-9651252079778462087171850230500768013627958178312241150829441594199479317887883710142362530454910367136108470880611250624773497277528354368552610039846898018217916439679666627199542563407612040975987964414779258467500136661065498163354995324109011165649475707964492723813395066825290301403669923220761074656020634517820027688089464826934853791669046470282862478882725003289657202189373903236359306448653504455079689134962945828563328438872428761998966195325540709611240425932386707324783333746040302056264702103226223743017280004605918938274134274955142444511378579690689931414757838794439940458232592092836132854644677404560520005229804817082458304367853738086181992568343788508503244665726922512060230134006513783129490546550794762009673251487102186085431848555130379726154003703518628536404140043755707049884581522130096054351285546357390540093430960986666178043129527786852)]]

def inverseRows : Fin 4 → Fin 4 → ℤ := ![![2027,
    -3969,
    -4942,
    -1867],
    ![3575,
    -7927,
    4649,
    2113],
    ![9772,
    -1233,
    -1183,
    -5276],
    ![10894,
    -1027,
    -8569,
    5967]]

def gap01 := pad 2490419190866626347598424333798393036428939408976379306380582240404431604372749105604628116908262878425668319446628483765032076234153527884940423654081807095327207449952777213284594452021268285750688861715602341138138580675446350176739569411606002803257068962801646722569154344091534240448087635660543851278863617522216585878101312686820363572159362501206205308380289157087004952636875004499723998445136738336991687305496640269047632067384397668365945746424461781551475556397540096733165580186015081389882919229917468999922754808556713765279970403580084020760297607069071085462273551292619759876028647749441195606576876215986057818251556676314039879046443586945506208292500756349765970746993744454495203251725552970465671214674703922672777092714480455597367767048514643521907064696660518309690270787331783288099762723680177936618755199296288530302421934300246613592230902559379
def gap02 := pad 2965885155995402197070667733352989006953015426361657979319514417826880616848989870687494282114096314396234292013464954271889135061377876813928641507639859365341987448080703691727442542811126567524091538351718436265361868955509058095455924468498583390775570479602869698206119495674426383012252635782929444120890973336528535468492287226818590309205420874212397509213656990515595456656607641442072363403064339543092111309595724267619332210079715867974303677771458971740178197170839867181634405849845796289950778933151157308517908237255244839335050271580005343227216082795565371543336948458889384582242618225498161751737704410325301169259872297464566399268578419128964202328803713239078389251188421190271672065988718033350184711031230293983141265332644740943159303341352111352261832975942536207047319076150036507844280428166509943406311099922944401623236418129972587303184649702091
def gap03 := pad 3437869348785011998192280325733538000104673430364301291805616617544848162369148832668328627067495835107300413627858406731766586899065947103221073746982869129398371122137529136699732247891572933257769237412907490753436522117019680944255474726838759876267537158222794385545296837092400460918350963811372122150283053395666179202608117258410010198197746448215305010085428460526232705996946991810171545520458627538884484620106452295294847698858432375299018885211141481945307867553045510232869306119269888253488546998589136986182365760794645076167616026394977932320858744899616859578513057784922299639854903154475299206770544529808465102194970262468788847020200132858530769728464244085142036580134609778957528990416246886653097366467103174090403224323714178838616593595435526385128295623005547036553772932733867162498370422986339625428911978743136526209239601238238540632235088482138
def gap04 := pad 7165608755756901928702545929049675395049498867107026866384985222015677756684685059454691031345819815870686500389986027687505620353376222864839591191000352114096687590579546037274427543117795113757195452071356562068516112574092890529312198343857508586962382477132028357457187987205310348381899937123879174325808416074033555846877371572516596676125709165128011337120804284391159292344035532844380325246977864873724638025439091004139851204643435693305038920614833853137490909614363979332298271623061672064511294743241069223584504544119372875754071721805942979948559285523022531286973072242486502522467696233026779133291043102612410475720859153221515604918259799315447481206877259361209421710564098763328632730029789040824932989590826303443650970271871532983141496726954931980783949759847340970968187043405606151825016658490806651630999974006993841442739566149747740106963800892529
def gap12 := pad 1994094010053433079766009735464226298553643436102657084566886058131639422268613382705583042886624685927260688642070164992177081549311010277998570481090985297241047973950706895329047069296047366240611710091939043956538523358427671325931838516083971870394622753330294774548794134682264305787118587248230534645000995669143201889398467840561097829478432208176047920267531938670622096317694201208582668602548262593547379860034927651933023710243603908633117866558608706336965240593711784265596869902677589416683343803610843580455164054074782742920735121614556971286675603317852265794693327106285163405563862683195435035802269776770345713540883499603818520767344112734415288210419401737353418993015834785846145851441922085722570326638582420952166852091142782633650598080433544104881207945828041801304093505947045944038675241158840709942264704811165423357939934276249784036525411840560
def gap13 := pad 2947290027902646328385381241269143714840485774490960916714006426689770835396994119098426816962747681635558650214757273863327101710725818190044061962298404815479848655219369490525160711845681007217568602171925177448174903316882839927036734208612913641419154334024216396854159032401259623656896223483033190662903055885106643476163626538803633960184566054771743900165399941794506573172964958075190743937579150846005948491613623855374723929757480276356317649452411779776230611453923822189074922789998481831157502394083728043553143556267887351692334453201946264084494683101684073482190432999906032679307907591029990089665802420250685546940521070183553515448653905497652351823642877508968270161279770351080272551288540960508358900024559404209520531485064040292126721769592952192823483267104182960160458136418544116496278759854435479531516558842509473041996369002239091515266362530921
def gap14 := pad 7156241259934139706393405758009649532920495545619347010954393200000764297320752120296798650363795137396176576935178551230338703488762831574415638648180297554360582130873223541323679944541090462960274009849171327766816220570900595264398803259820427637646564555007447303732237738815190751084124505001900220826938398720299817973082209519561336679826337044277238706226872298772680387034984905607908416881734988437512297218014230739985912166277643454760822260310224714202549353993248686160747040911687066093116640663770565066388804318246319523217823725385328015416371641404870064842971444025058189778052460648438887615016993517051806820930949566511792820276401650988239559515618837710586859131027006311999646066321173136163070441098386636712859997836073214199670458336188350843554950078159107223924783020977950623626438519234667593300255529317518713373549585531471645139685586851626
def gap23 := pad 2460332342912215282862106813975002839094193123104918550330902266431892112656791335357274123923134167611660942865006431547639023890496691873526161332127637577129794638923621668520360927697164738504412892770447114568274738003056456341142398397127963657872526046677445502558749071382109286293702607192698827527910451385766997361255943745499628213803007882592359142946574708996602622162834782020521322460233551538773981853576771502414054610982478755167706429891167843496661851271210802893057443218035595829352581047247606781281253027659009681869347167657034179143060323468617720258611837030999748953258358109372121037165245566595577097019757480183054941811412579613769353432819944547178280986838953133760201814713525980427120560480877569219701263297524686111880591192278433913026626197959940198817684877461462300633769416589237311185770509046861494166704349596518356926839085853006
def gap24 := pad 7150495400003312108367890244139877080309387228618965164232307208583049442188771110967655386446905098369510709543721365325923193992260442880650797259873940070192945121789312869542704097861761469490397493466490343890477782054018757430809812882524242939632501169734673344403015334097061653684610196917925835680455774377785969710823855392908447175158587144690642428034143599088023663539786136051747888622025989386946525901045346562791427578237801793970695616203101341157116294288542061736972713957620980542248109841969348589550435768291146225333870016612832634179113699451584031271713844623739860268134671145638436161347129187393874271474725582086806793568848404138027057338358849674348073795903936071227845105165248177564708019504808904873132450051385679782443161193949825618833905683227994791931920535908536325567442699845234512521160454733022659596310817743474264700948822084025
def gap34 := pad 7141267767733318461991743923096057650325860898235947957057391239460853120100708298536480302277581144083344991199821161374528077506221775547190170257352540080066911788634301164291169865473020559980795999508882319374990708418584834527304017706675654139591902946280601096776005119214014491627029216740008535721337874280097815592290356757848750822437104446100761449879818535985413685365194079921338177521783677126072703890488106414700758336281358440896926248188663288128110264192741309915964461609148272054849487382372423481781371313176842090227402194655388519568579943875855199654568957382184821109615196095758156017549276782879862303945283941515516694390782038833923128524456435594860517285532377683365432254173687009384744756990577681830302688639603297914881618012957247596624555656077875292088463618604699462418019170789299106977110358342062859084260749234016863880308748953758

def distBoxes : Fin 5 → Fin 5 → Box := ![![cint 0,
    gap01,
    gap02,
    gap03,
    gap04],
    ![gap01,
    cint 0,
    gap12,
    gap13,
    gap14],
    ![gap02,
    gap12,
    cint 0,
    gap23,
    gap24],
    ![gap03,
    gap13,
    gap23,
    cint 0,
    gap34],
    ![gap04,
    gap14,
    gap24,
    gap34,
    cint 0]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
lemma root_check : ∀ i, rootGood i := by unfold rootGood;decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
lemma rank_check : (∀ i j, |inverseRows i j| ≤ 100000) ∧
    (∀ i j, rankOK inverseRows unitBoxes i j=true) := by decide +kernel

end Fifth


/-! ## Exclusion by five linear combinations and descent modulo two -/
namespace Fifth
open Boxes

abbrev Row := Fin 5 → ℤ
abbrev Mat := Fin 5 → Row
abbrev Weights := Fin 5 → Fin 3 → ℤ
abbrev SmallForms := Fin 3 → Fin 5 → ℝ

def pivot (i j : Fin 5) : ℤ := if i=j then 1 else 0

lemma descend (A : Mat) (hA : ∀ i j, 2 ∣ A i j-pivot i j)
    (z : Row) (hz : ∀ i, ∑ j, A i j*z j=0) : z 4=0 := by
  by_contra hn
  have h (i : Fin 5) : 2 ∣ z i := by
    have ht : (2:ℤ) ∣ ∑ j, (A i j-pivot i j)*z j :=
      Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hA i j) _)
    simpa [pivot,sub_mul,ite_mul,Finset.sum_sub_distrib,hz] using ht
  choose y hy using h
  have hh (i : Fin 5) : ∑ j, A i j*y j=0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ)≠0)
    rw [mul_zero,← hz i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hy j,mul_left_comm]
  have h₀ := descend A hA y hh
  exact hn (by rw [hy 4,h₀,mul_zero])
termination_by (z 4).natAbs
decreasing_by have := hy 4;omega

def denom : ℤ := 10^630
def tolerance : ℤ := 10^900
def budget (j : Fin 5) : ℤ := if j=4 then 10^20 else 10^600
def margin (j : Fin 5) : ℤ := if j=4 then 10^594 else 10^22

def Certified (F : SmallForms) : Prop :=
  ∃ (P : Weights) (A : Mat), (∀ i j, 2 ∣ A i j-pivot i j) ∧
    (∀ i k, |P i k| ≤ tolerance) ∧ ∀ i j,
      |(∑ k, (P i k:ℝ)*F k j)-(denom:ℝ)*A i j| ≤ margin j

lemma small_row {F : SmallForms} (hc : Certified F) (z : Row)
    (hb : ∀ j, |(z j:ℝ)| ≤ budget j)
    (hs : ∀ k, |∑ j, F k j*(z j:ℝ)| * tolerance ≤ 1) : z 4=0 := by
  obtain ⟨P,A,hA,hp,he⟩ := hc
  have hd : 10 < (denom:ℝ) := by exact_mod_cast (by decide +kernel : (10:ℤ)<denom)
  have hm : ∀ j, 100*(margin j*budget j) ≤ denom := by decide +kernel
  have hm0 : ∀ j, 0 ≤ margin j := by decide +kernel
  apply descend A hA
  intro i
  let e := fun j => (∑ k, (P i k:ℝ)*F k j)-(denom:ℝ)*A i j
  let w := fun k => ∑ j, F k j*(z j:ℝ)
  have h₁ : |∑ j, e j*(z j:ℝ)| ≤ 5*((denom:ℝ)/100) := by
    have hh := sum_size Finset.univ (fun j => e j*(z j:ℝ)) ((denom:ℝ)/100)
      (fun j _ => by
        rw [abs_mul]
        apply (mul_le_mul (he i j) (hb j) (abs_nonneg _) (by exact_mod_cast hm0 j)).trans
        have hm' : (100:ℝ)*(margin j* (budget j:ℝ)) ≤ denom := by exact_mod_cast hm j
        linarith only [hm'])
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using hh
  have h₂ : |∑ k, (P i k:ℝ)*w k| ≤ 3 := by
    have hh := sum_size Finset.univ (fun k => (P i k:ℝ)*w k) 1 (fun k _ => by
      rw [abs_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hp i k : |(P i k:ℝ)| ≤ tolerance)
        (abs_nonneg _)).trans (hs k))
    simpa using hh
  have h₃ : ∑ j, e j*(z j:ℝ)=(∑ k, (P i k:ℝ)*w k)-
      (denom:ℝ)*(∑ j, (A i j:ℝ)*(z j:ℝ)) := by
    simp only [e,w,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  by_contra hn
  have h₄ : (1:ℤ) ≤ |∑ j, A i j*z j| := by have := abs_pos.mpr hn;omega
  have h₅ : (1:ℝ) ≤ |∑ j, (A i j:ℝ)*(z j:ℝ)| := by exact_mod_cast h₄
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ (denom:ℝ) by linarith only [hd])
  have h₇ := abs_sub (∑ k, (P i k:ℝ)*w k) (∑ j, e j*(z j:ℝ))
  rw [h₃,sub_sub_cancel,abs_mul,abs_of_pos (by linarith only [hd] : 0<(denom:ℝ))] at h₇
  rw [h₃] at h₁
  linarith only [h₁,h₂,h₆,h₇,hd]

end Fifth


namespace Fifth
open Boxes

def dotI (p : Fin 3 → ℤ) (q : Fin 3 → Box) : Box :=
  plus (plus (times (cint (p 0)) (q 0)) (times (cint (p 1)) (q 1)))
    (times (cint (p 2)) (q 2))

lemma dot_ok (p : Fin 3 → ℤ) {q : Fin 3 → Box} {x : Fin 3 → ℝ} (h : ∀ j, Holds (q j) (x j)) :
    Holds (dotI p q) (∑ j, (p j:ℝ)*x j) := by
  rw [Fin.sum_univ_three]
  exact Boxes.add (Boxes.add (Boxes.mul (const_ok (p 0)) (h 0))
    (Boxes.mul (const_ok (p 1)) (h 1))) (Boxes.mul (const_ok (p 2)) (h 2))

def nearest (b : Box) := (b.lo+scale*denom/2)/(scale*denom)

abbrev SystemI := Fin 3 → Fin 5 → Box

def dotOK (P : Weights) (E : SystemI) (i j : Fin 5) :=
  let b := dotI (P i) (fun k => E k j)
  let n := nearest b
  decide ((2:ℤ) ∣ n-pivot i j) && bounded (minus b (cint (denom*n))) (margin j)

def checkRows (P : Weights) (E : SystemI) : Prop :=
  (∀ i k, |P i k| ≤ tolerance) ∧ ∀ i j, dotOK P E i j=true

lemma rows_ok {P : Weights} {E : SystemI} (hc : checkRows P E)
    {F : SmallForms} (he : ∀ i j, Holds (E i j) (F i j)) : Certified F := by
  let A := fun i j => nearest (dotI (P i) (fun k => E k j))
  have h (i j) := hc.2 i j
  simp only [dotOK,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨P,A,fun i j => (h i j).1,hc.1,fun i j => ?_⟩
  have hd := dot_ok (P i) (q:=fun k => E k j) (x:=fun k => F k j) (fun k => he k j)
  have hh := bounded_ok (Boxes.sub hd (const_ok (denom*A i j))) (h i j).2
  rw [Int.cast_mul] at hh
  exact hh

def five {α : Type} (s : Fin 4 → α) (x : α) : Fin 5 → α := Fin.lastCases x s

lemma five_first {α : Type} (s : Fin 4 → α) (x : α) (j : Fin 4) :
    five s x j.castSucc=s j := by simp [five]

lemma five_last {α : Type} (s : Fin 4 → α) (x : α) : five s x (Fin.last 4)=x :=
  by simp only [five,Fin.lastCases_last]

def gapLog (r : Vec) (i j : Fin 5) := log (r i-r j)

def system (r : Vec) (x z : Fin 5) (q : Fin 3 → Fin 5) : SmallForms :=
  fun k => five (ratlog r (q k) z) (gapLog r x z-gapLog r x (q k))

def systemI (x z : Fin 5) (q : Fin 3 → Fin 5) : SystemI := fun k =>
  five (fun j => minus (unitBoxes (q k) j) (unitBoxes z j))
    (minus (distBoxes x z) (distBoxes x (q k)))

lemma system_ok {r : Vec} (hu : ∀ i j, Holds (unitBoxes i j) (logs r i j))
    (hg : ∀ i j, i ≠ j → Holds (distBoxes i j) (gapLog r i j))
    (x z : Fin 5) (q : Fin 3 → Fin 5) (hz : x≠z) (hq : ∀ k, x≠q k)
    (i j) : Holds (systemI x z q i j) (system r x z q i j) := by
  unfold systemI system
  refine Fin.lastCases ?_ (fun u => ?_) j
  · rw [five_last,five_last]
    exact Boxes.sub (hg x z hz) (hg x _ (hq i))
  rw [five_first,five_first]
  exact Boxes.sub (hu _ _) (hu _ _)

end Fifth


namespace Fifth
open Boxes

structure Roots (r : Vec) : Prop extends Frame r where
  small : ∀ i, |r i| ≤ 2000
  apart : ∀ i j, i≠j → 2 ≤ |r i-r j|
  bounds : ∀ i j, |logs r i j| ≤ 50
  full : RankData r
  cert : ∀ x, ∃ (z : Fin 5) (q : Fin 3 → Fin 5),
    x≠z ∧ (∀ j, x≠q j) ∧ q 0≠z ∧ Near (r x) (r (q 0)) ∧ Near (r x) (r z) ∧
      Certified (system r x z q)

end Fifth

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




namespace Fifth
lemma small_gap {u v a b : ℝ} (hv : 1000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hb : 2 ≤ |a-b|) : |v| ≤ |u-v*b| := by
  have h := abs_sub (u-v*b) (u-v*a)
  rw [show u-v*b-(u-v*a)=v*(a-b) by ring,abs_mul] at h
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg v)
  linarith only [h,hh,ha,hv]

lemma beta_upper {u v a b : ℝ} (hv : 100000 ≤ |v|)
    (ha : |u-v*a| ≤ 1) (hla : |a| ≤ 2000) (hlb : |b| ≤ 2000) :
    |u-v*b| ≤ |v|^2 := by
  have h := abs_add_le (u-v*a) (v*(a-b))
  rw [show u-v*a+v*(a-b)=u-v*b by ring,abs_mul] at h
  have ht := (abs_sub a b).trans (add_le_add hla hlb)
  have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg v)
  nlinarith only [ha,h,hh,hv,sq_nonneg (|v|-100000)]



variable {r : Vec}

lemma wide_denom {Q : ℝ} (hq : 10^640 < Q) : 100000 ≤ Q ∧ 1 ≤ log Q := by
  have h₁ : (10:ℝ)^500 < Q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by decide : 500 ≤ 640)).trans_lt hq
  exact ⟨(show (100000:ℝ) ≤ 10^5 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by decide : 5 ≤ 500)).trans h₁.le),
    log_large_denom h₁⟩

lemma log_size (h : Roots r) (u v : ℤ) (he : binary u v=1)
    (hq : 10^640 < |(v:ℝ)|) (x : Fin 5) (hx : |beta r u v x| ≤ 1) :
    ∀ i, |log (beta r u v i)| ≤ 10*log |(v:ℝ)| := by
  obtain ⟨hv,hl⟩ := wide_denom hq
  have hu := beta_unit theta theta_root u v he
  have hh := unit_at h.toFrame _ hu (beta_image h.toFrame u v)
  have ht : ∑ i, log (beta r u v i)=0 := by
    simpa only [beta_image] using log_zero h.toFrame _ hu
  have hi (i : Fin 5) : log (beta r u v i) ≤ 2*log |(v:ℝ)| := by
    have hb : |beta r u v i| ≤ |(v:ℝ)|^2 :=
      beta_upper (u:=u) (v:=v) hv hx (h.small x) (h.small i)
    have hz := Real.log_le_log (abs_pos.mpr (hh.2.2 i)) hb
    rw [Real.log_abs,Real.log_pow,Nat.cast_ofNat] at hz
    exact hz
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
  have hs := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5)).erase i)
    (fun j _ => hi j)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [show (5:ℕ)-1=4 by decide,Nat.cast_ofNat] at hs
  exact abs_le.mpr ⟨by linarith only [hs,ht,hl],by linarith only [hi i,hl]⟩

lemma isolated (h : Roots r) (u v : ℤ) (he : binary u v=1)
    (hq : 10^640 < |(v:ℝ)|) (x : Fin 5) (hx : |beta r u v x| ≤ 1) :
    beta r u v x ≠ 0 ∧ |beta r u v x| * |(v:ℝ)|^2 ≤ 8 := by
  have hu := beta_unit theta theta_root u v he
  have hh := unit_at h.toFrame _ hu (beta_image h.toFrame u v)
  have hp : ∏ i, |beta r u v i|=1 := by
    simpa only [beta_image] using volume h.toFrame _ hu
  have hq0 : 1000 ≤ |(v:ℝ)| := (by norm_num : (1000:ℝ) ≤ 100000).trans (wide_denom hq).1
  refine ⟨hh.2.2 x,?_⟩
  have hd (j) (hj : j ∈ (Finset.univ : Finset (Fin 5)).erase x) :
      |(v:ℝ)| ≤ |beta r u v j| :=
    small_gap (u:=u) (v:=v) hq0 hx (h.apart x j (Finset.mem_erase.mp hj).1.symm)
  have hb := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hd
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ,Fintype.card_fin] at hb
  have hs := (pow_le_pow_right₀ (show 1 ≤ |(v:ℝ)| by linarith only [hq0])
    (by decide : 2 ≤ 5-1)).trans hb
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)] at hp
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (hp.le.trans (by norm_num))

end Fifth

namespace Fifth
open Boxes

def other : Fin 5 → Fin 5 := ![1,
    2,
    3,
    4,
    0]
def group : Fin 5 → Fin 3 → Fin 5 := ![![4,
    2,
    3],
    ![0,
    3,
    4],
    ![1,
    4,
    0],
    ![2,
    0,
    1],
    ![3,
    1,
    2]]

def P0 : Weights := ![![-259783971257177146791447984069747924418516244628984534632035383425922125119002581908366554590227668775747980535743106928101854380748562488805806469589348338647125663815089287677675294750779168248373511943796348156008439825672564558614431075849466323043216112657308761595613464618336054054665244874856688066228247090120926682165450641773623515179255728050134760766982440741445579597311951796614770459765714245128726935479478173658008155964815601019931389006420368502791096727116922609523236258921035757596548266194829329384287799989951738716139314597155651958931227244827999293823023238203157013021069607610282063001687353486052674244657239186843566134371493289364467959663954514057073896147998326739250528430008382951940345962323645190460873928201528893014040149894113137970394159178895558301184823210077080621012873637074781774562516248369490728065,
    -165566554446969505937746756012101318529993614944608578475475217706877738890557288875744528821633024479304932668455012487645779028321168091553984623912773138976839196457982362844142450313181454829513190859675079285390510285670610885299908309372503069026002646669131462216237755208160848579300326511500665552777316218008623999709923030100752220185009246870845353886452940369928276904765619877190024910581107508227577009115436289195165063059946956632941985640367758066789024756739507399893444920181927010684685930006151790407503485495547041895953861655473562592312652480770264552583995917050836184683053840712474243235243688635181387074201689102271387037311913746649708973283314005373164179342121780211006189296449898811030777956544479020307595294028295611968140667970909284883542689029987321362084937043996850744736019657977659309493801066546171925534,
    -1610244957741333143396774646160630594331828802485042138086588700177173173424920709423613863907857167962494058864904201841464067704526571593986813283926536848411818742007035535819882752461891767542664579507249078721394812620472176474465923062982019711013584355038300068894797978718251013721192431106239365804391266429948304136560691464124587760198553061073681629879434847942394851834668878239821048015104328631921145808776547526625128659297499874180511112690208043641581488259910020479507319074465882026610676869257855390198781668638486901071241859603828230396617431328347577694084585048210012999497679745688121565929330914747631581527408824123302396619708719878819379284833275194041593249654220948858110756663291204794544327548328728540017488001181604878136072079207207746439780028857156232792192238169113884491235985993618346769785685740293473723],
    ![-203125856352533560159414408439901379792572312620022034384344581597544109812794543183601349683161029957071653686837803394354460325557468056141469991152805385824059263747720188456469134474496176156583037297832760722745680968781548132140530446254971330421172687875760033447840605307634590464954284787086950985914930371826353184832137197690420128987453199683167091353716250336931083352131199364361588359013656106460912750741663258840317799013021235827866623909381320866565604694600560685038566745615888798400229329306477080395158325012752494858714365020837391130294277656417390638816885598734952060339331859653245166233468811861939945388252130057866150256823775308931015959302355838703479198222370814840175295216246496056732324725569875513583040995717469301838135195090773031659835369607253143645421931895878101696082060154912383265528912492329081676382,
    -1458594832465506177348600319023440627234780369777762224167184025617846103688770044738365869281155333532163181486404944113718104793475910610502446885487748693019334596211844271626130779139591758396286665771811378539314789662760548611060055361401340566650622927104237215999622740517719950968128775699920608443111167657086355391261064205098173037524783638088069634142644498289527036100902799610266278821894708720281549520669872336489484651229133200681967087093880038466820392592928022229773391312360374456869896955214820780246771360107857121089854203383299947874323095938573129277107901427111285032516021391580964318209971904043496059783200936168696600930294278944775043769649864413737570271172316103564394534337616303949168311601746730387903872722460932144922458885477475197110863076298447610708770923225797054883660590526388172755342439675581359119500,
    901725145422874655490953549560313787062322272817659335310432549425065811874542257181707181411190717699156180906159550623976793901460379981763959587540452562769448072993080465959858776054183035954637653553384925401657123794524909284258359354197058728971478722036929980670239997921324113672932815214213698831814332322595392272295796406084443658590312294806751418005299548281221217576180261979813579189266996775774865352081925540641481100747069845195163691200744727567683537878284112799757468366185198815918723481607887501592036649807299646816550432065087718885667296596171900516793091210625120476912002242730388030068798521999666400164866218500492395137182781600003472544025191702584042084878500893793334885668329610870309570952514531806621819109463448981537904256305368229917497683813308221316145211379134249757142989227976830644923486987109438733346],
    ![-169734326802719358823044520703495330778124771901080186197297643546554114920073540593663663703433474202520577229840900810624562669356693040414273589226365108433010199007404396530176748147862663717366462762628789408251781335674794786235486459814224136957750326547941494348520955989304910771603897763545049002515372246498577235880368842846487403025846923928937558978392319548076482819887941264654174747106083033043095464829924609298499809051205207684977245483126277946709710681308638883941302906946987884075951934120718930246052103321107719810832451931705651045797765794336109384192668276045681672054447674997015427416343922576174725155035113845183941913537085375926592730513019531526392309526085481607494442660318493204980975049522971498821059082815415753966573603870810664984240944542100099374717847138380577850201155195688870274066929979556470057797,
    -1569660064754226093558027717018984696290566861830829844694021129351321393845298012033729259926454230970801959500062652764308146091709253893454574595640894840563310622948981320472463937300622360363863508515902065992669009109465780905555023002094388828044541795494212007404612242631351473777488939648267614998374279523758076864119903858861316769165343413896074446670591871843175348808538128428378062222463270326538810780795002591349978336971721231136124602279586392747377479072105806793222945705894598845337985444482778225304065491535238891701773870924740857471571058733512525482736079850667879066541744673967337403171204969050600366151030053694246569703123566490296624575298523604112540299533212460942197691991731733298164395016476381839913108715193274188689646232811083903312697034466953343612653644203844437995059209710615064134515471637119706626846,
    114514329917651651714744041054665079486356102097156742028986117461817729387606093394355010937614694210141570547342784422229611089015350306078274326412621463274947657289550330051809352531979709403221414158668927295987747526816685805819408916730546974185685406832874952887011827103519071741427631069009409332657747524620620283993249633310667637720252806819329921438659966152713107073918175869029507984729635226789722828311841537816286243293593820858008845254205297518293075556572950056949736046002130476055510599648933450743343937828216976460434127523808410766978137015226674327716811778091738558960051550709128507639954023774407503328499624316687698120240901669003679632418603954944653507592725155275187488442260803139731144870875493199540416263405571240602683949600425184407964005318735370211227817856536723700186685417676595501151215057997277377020],
    ![-223091217403527034642816422729560707263821409593980764794473422396967992434729119260407689834110124631718050146023286643660125708200875351770472625338157870834500242066435361700522436498225521345446549470436331137896991393387031954139987724621046774469566983648253570312256249508162388207182482631071817850960586750744404801289697599919774194575036007895354814396078479850694897578219038148502856268454452950528168582247085156764089451771352982669413142225409692175126710613264338512359781472647427587901558152653105747691989491124321216596557433150837969358240683264460652571112481133404262861364607998356649644556028507241857984577296240304310454304045661783753360870154228381715899700933862851144944378977557499681193159725190861826516809131944465014624345728417828416409757193523199225950463847226661102793591767979336151206204522683453830857547,
    -1507196222779730119842270147330912116751969132657672829609964732239567235404215881578416933287056235049593456820757742709821347669033788514159463645949375896706964352425456593312876451727003395385706112180838549890944501041164027162583473668350074149906435083071885228933051949375611269373759650298759978841045873178838481808010775957989666480113980822734409406526463023305747389606001708138377786649228486599096178062782152280252352397819216125722178073781398619953532031051649441283321222776272245557594188417354990323282172193490979475561106396949467794812427140131116411723951413576288781785966302276690803692768608835375860421692606570106548780609853202550395307418213714111203613770468733451217776726364953464985298300094246772988508396868078605461591564437646865906352121659728451749082896215135287237933084678869761901654167392979671425148870,
    997728030344979598876950551719966610557303614333696990260522296616682866825927275256089899025475249783877026262943813457003457394645889525004850535245688523256786309152813774688213253937737154110457730054690354153838618088339371563395092845490140255768200200024637579505694135064814269744850316458896815580792158141520971585422241937011427797844490206338236235559357788220464138612511054045020381264453359067923336291487334011426561103032215964219247486154995205914161431392922016787515234909622827968468361633504961264374667129107254002435111866137646052501350784306352229629418307934294699254996686768064330085358371900962834123977985036161888716028037492131787815426628434878015264770946637901500693215944879703066503456929190957934278057469310406432300126623908013689019517599836307347843266221671193125181482959452123072759173712438626844009768],
    ![-155382727291410312792817613776763267728516299348043771725812228846509899589805122761990389203087212135398994691651354691996709947895472411908585595025223448655049290450511891198783174675523527245793773809462538758479128047748547941674226406233616286986790187540259884572501208384541864092596935946405118266584818147485285182021009268640386755086582943133830376483443869870181305005280630753800632820895321897943139079025887814463245211802784914058662924255841406184295565682980827067012378805449104419058968963325777140579098794260898060950713049698069994281891543896253946243471241638027264114190030388053452251060304415845369756642114055275252415501385995055420249771023869978297713413511312316767268281242318782040426488408715559586242567799751090149604475848341279350542255394917830796874238366941208194723939669497581965832089111838884714034560,
    -70481213012919918485548743966407205126352158227636701351931672633187271557341410672189056234715533936225161144541739137248120128343037294468258478803535030489819369110358020802365072905909236661230458371604300551227551994884382687515522241027143848738256122397449685629927692308351583064213322260431344933298839849939145398618345423669793422726142793671570713939907116885908208777544242287840628649652982755099344049179900968424474155934764439652919312041734850618887754110674279724599935217916332311261209005760681234613599319080739940977960192717894383452511130974442143448999567159530309255132110715844297294336598148487120796059517516199199647295419923509619838990196746829196420364649063683298361597348096057452404433722284102492174945101667487442317217943879859613726328168225159969767468064574223777839631477083125066784641859460408991666656,
    401529431654029294050330770685215332296440518396498898554914309071258250128369992573519469582259278569653562367369263679735272263252064259892192977557339103445271912697284530846768582026334438410127671032883481281492222904052616557872990382388459734100435173588997394861332418575051999277762992549274751562208669275309558279466681588190524937345667272676813336357620003023897491342645625289850740500579877499063668821914121911113985752333920341101913018428370521534530747601755786259649562297649786054697829094657960108237284271297554730213051652357340146577741212837307292914374979081861171664989076144890127885895419314243123736997093926827664293144577281813578677995380225306297290398692104802850854932527769281884904798372947825319108273705749585206395266833058107462906864191590627170613550766367562409430425675583968034966739190198750988155879]]

def P1 : Weights := ![![2757493291190140161252722609530200087386038426095760269926715990621917758483124229161845094009882877796378795468777177312933139087859339178525863322081507670873477649082326925148337373268292335661904928300414974979576169167896620203238558290210215820252954385998368039978338548506485396263042691126123311996962573466735065209778310767711138400509850039091837641663282222659754493115991103337739017788924234006698437265753440545868800023432589781884143596369322282413277244567459423125498754060844011467590016665442322607000365927900969695366107645599818226236841379426794360330513669571227677646282022796954131802450329779021169605977728554506525877230520355487580704357281141204829209074950970122617509601607966571216034930375144731389480854617540750202214767559787893870403197637524049958610404650311848388574846629742750924284027068615746357471782,
    502269954300992119422041742189530164669805276416839883532639722156866872423525627077024488838602418607840409635316702904090115626279488383725350332471838871907494491755153231673552163952869437810985105305674577951904874488184271430659290410489858891543967402827742118378062846607913461036208836930751801568877484920387604503198171583613538873845181900622178759362365144776377405853778800418700973841847897028527797020525379427784031144695729435954667891285975328162396688788247100223430679609524862937906156891228344412275718007687076156981630690397205288542852056088851887940224142286311657559808929218011217422106684352439745598477766680874980378187464384083321199949969326675015736791245414201941794071727990850345196543480622968686488437093509594697449631293368685449699277374935121380722485284314013950406498223751337675775185607180877565611182,
    -155566290905445655911394054546134900763249480487055872727618149961924159760668531650627732820180862927610490271428316391101939007352496251194238297358535336968212115606874326473827967059250726365857720467268798644901254706838365705686120062675083088772487789662900214714400787372783650789363948551028471081191437198913720427283136345067242445538741205780021379786566337941127133273741849534729743335776882951433241771805819252900280360018569106943977817365432659003516184608826087219948646847378960731133292227789190308523214721767987033684626137767699878037933038760028951039889405152605530524728717183529339636832739780446496395709008394234001893868866311969789807955319120943290863223097930846963858483630544332069169141881013874173146111673289998707336152191186736702009791697806462980305294631005063208349555504114784307993151390419675889252897],
    ![2126393894311847592569866028040610365196910430878553376693508813216432349273109492392716920305709087205822213457117921094996146069743648089736422765714039272259354175947671888011114432561658150604585890034489086609148389511370706577076405138484442126660357903988071794529290290335464818380442670082321698322757507016954718640999833851937422004073350803444678874419432285439486000390427418753407793347971021641902688375891474048508895951745475924146107188288201252283539182678029995173637518400416487787429890084615228753054868852233234076019037513008758511113419217814285625515167631924036857187665596127682900720448729343903323316220336055073001060519445463789715873362203630634617042642244146390772201941450717385973727014102460920008099283000273370490872340375603320110260500318067169573281111263877769605184093788822949908951582897265671847808714,
    509414788157271853525574133259663696231216553009085478404422017567888594493846276056506366481337983231530578632982677449455677818167458695114087630952860154404563884584118241208400874238880370521087420514055737481876636961367330239272230245941007918859397324435853116937639782802765452711275375860917355217287609929796519014214050266986257147491483044707617180460694564974895638368198769028124232387934571320630835370590345965868409380104473890076168230579083105184836805751290924548568683244524514882367126964676293341706521624971572850417900354633099699443078647766117976782492126535160660550701674569955422022635968436344255111916783720281088085483803392903945618987536238688087912690641627632298567024151599193261801874687757446875630035665257358069706280453575379943630320061602922628929286076959042392422096639038791598169005307442919118434577,
    -105138416380577420950422813515439043022562806106428072283822459612484085472995900836142630180992065862425765995238866632647013879630620801270947462857080169975260637238303400900175328328176948708843021609321280650800406000148308386563821999947434807438573459167277163590517378961209700458986986360535278193033290206871875457299373257753993363462198254459902044453053949408514177294691688484271995028589262954544407887193838271528367679490674767317137103149401148298259853587977060347940383948335388578157255976813926613091199985417424371892290210996090764229099552290561404892851957039832626863535511824363453064521916780533661968442241884137895550436097952185637598858995650657175355357653646933100100922352102045790390269681758069352100719483507306173108806663823338813774036904240719784704496703879251143176331726681660635873678446967926070785497],
    ![146211719577893244264954304671337008251594681572215489041428823004166980151782848831291558487483720831634239995615747036273089424118915103682860612559183424229767883793361471475635673806616132949913287040703535083284625700842591668119267970280466913987076383079976815530657622165780347178104387275630026416378219839295633403347223220475716020515988466368551896468610850059555962566922285633700212398527088311116145996730597391031813788790373177580783762140840541663134768580906739652944844497143178362088159813659948748105408442156839841229087245733806183526742068308114292679671834623966377848779267066063602047220640835310360197725990130055560413082172591280395966472132074034739814448040425866900025560434068307633720881671859877067474105817537331437744604037281938074076017375162393283776206198579521147264512908567013373422951862007670274975344,
    -445186310854529232128882545064613129981619546157354887639057180303506710476736710448032484573249023150389162302414696308361273850987033964888782747896730163967489979769793676530501389269736852063696594310006232434866505497372969034631871789015342997030399873527899478153638076582888814137381783539824920102791601143751552614159465861418866628153080807302095181075953270456252346000189342761315809312754962665441745922795328240189777137384551548920266830835780429766814632924952986600046854951580203508937589773064849022326285272574021942887263180082641900227114101206408707257860957291920255909228124583234697745628494988588845420353947738096409225466453810085820554741906217388234597855667457867390289033057698950266745358733985425388631409670387340924623431762536201291665220519812433076713209682932526145174731924570006845859183633937906865174733,
    139997467718046008181494521042441943316275829269401972454643570526824677063626871832540635603672418096154805403793994989121156637937743615421000995709596566797275064791282175252136146200509591108393290145951721229127144105876926196391934230694995944799394073391107470973983231205007188627434064102546600793029428960659432712233490876360246791503636032210465322845109201262368498601946907640740822161076929171788863901929689248959622574787238357847482117917739489188660232619486094609220312766524748793497007582480642229366875590874364859627790079460620963478300302027535400808703551014468983999613136438265255938309879502801921921408923576969648254079351434391547626754459701496003653195499139864007984461348957182809997336360826852946358110893596935107008413080264910766914962521759900905346513494821477326365525431874425053705864236581742709898009],
    ![3468225827696223310426077859096599011368361771751346279873194251088483005607900569582095638917967684915363327073088202650827584184333179597292883340864389752452022664359533850116210311460156994843273036815298146423202268332568765409713951136783329720258272165863940832066099160043942521344688422365936620660658396771136817471471548609231079539016228160951367504119140135631476193603637632696696511449263384158582210415307176642848563358007845997296584233305214275604904208414838243994305568053016236417497902413265705295919139017446579627156610562159675859046109532453862749523378597438542577019081498247590726244244515726040610534287618550344734250931387372184811368111191390139630423415222990719842109291222224153859279440723394596993709378091178553851288961723486670890420729456277102603294008785364838087591525919702401439561668909864002442794340,
    1473889141911309561878030229497074304846220882980408416641868322103848804346494842530821002657046326874672541311516500157037327900031966951110206511383713457793106433403287032099852032902648791757771768022214507860759587009899908446620160725470485402535922736602652330955870986776762927183466169377129821421797712543287761815473974996216831510515257394933815258484518256972488783794030447556309067237235359896456835842401855432687397803112258418677702504993122374234151362939673224851746107427666864664353369559595891757227605699356574105433341169739522094469187250512529745906638323124932105498036518668725755913697807271421963480913700110171055908713967363064116033131040733338946612517762443512384233013387548001375872388292535561159720208968213712681573316168988572556445117024041484144405011944860561614225418782513681566624824095633375478488542,
    -288062955066660961580947144162810252965629737699705552381693959232719336933468532476542748008387853239553986129586525935681111022807597374179059884097800947637672882840487634035750911410269617316722675927381864094397245707827506433783727576137724592193677031201036494482009780741148758993550689514262097373895240633670420160614177567798218153704376416976183160459557040845998023145306349327166205195190908416169916752336094731161959138957096544434035411791945221222223088617005621336241672025654161676049270173667956457484313137700248527040012522820348917030797084202815706022443513013846382189768677455801453745900467466725353428718510417398858221077823649785668331798252569429911756604969491101132603805047355641398124393313983717833384752578515994513448701835865706778340435311169170047239079668405986854687696854672447751821192715477406777706399],
    ![1519155530909027213429711042581866375383929697240565585694788270437273411422496015381114463223767920567103674805428792389805649972953671540298555681220706551244807251418782731014444788743236005684815723512369799898522246147651286867116298894369901569991249538737939859718199955446431956995700454770945742823284256729406001198758032315754431102922704904866916795276619020787581419289359834960326257523354977579432775829803369634636910957125054234381305558914982728524182346930041957847624850931671724717132804706907365853048964870783715498097354500636958272492338839041771226642708637557586214530717140411138466915705367113753506445718971986083775360557605922943208051903438150299647815998388640467937418378980805363627141010749237252237647689472739869140596054475882142350711079369614692061628293914222893495533572614154752215336797709580043014461818,
    -166157356253774185494494582913563035913101556258433824914917414550358299278997658595268970818928331593970850871545356498059621223979258887108766690907464820484959388665459326618865675536695832358174857055915865572230226429400450813626278206668223884653888735377017063014624460420995031795586844190076146174581124314358455360129027518158367583341557620296885833944667793468732231524000403081658738115632682128124627507647627120430195132128464397136892918789126988972329075861154419161852667649201860980099626612312504410887647623882766167563445450575510943955841045888962574259679659288126786796130141397694073133731280311576918598632996425916136357831460284435082898536213836822763176020377485593500413377397534706061586603315241186477222465050146614219847734170853440055189737595177182274791433768270360344472416339968799815066032991488343896981846,
    57034766929857910043004109518830795114750931467720646508480304645926451545630804990623351664111369113251286472161879551367602322277513183358237191220191793126278536228733470959182375441030602266609561663820176897457082261333515145271158476512726467266353295769141520495968600836325623254101709463053150145241181728832971677964514656345886957885469664838765988783893467817594171540423265381981167478476629883827300401983270271820831302444871565848107823095193690951981167973553269011566323778865289707252272829945967909320780895263402837242199072686580304622579661783015273106670470748786128836700898815007050908177744513641446955815753795436229373360642853452300909908965456971266133777952703702567795405041887750100715072567692882625859143384934618282357211026734623161290110203358355261532273563787490082783676407841212045190771036655367491252816]]

def P2 : Weights := ![![-234125678903421017847960844492121936377102249876543396854240747710234747122770275723876015074870556889114411615579830293151694280596522928612306075461709045533083981534758070763922458870063135327611789032513147373688370018511909416472676431041915389015158119905658162876874601049895109579401720199769979524925613660595670840587081197776496519864729454472170538941679516135840977739743781354642495813873261272127813559758657469664231379956753722632054622031504608881818305213672853124007284907666036625129703053835041179365435124892621247555777715240797453821045119275960919904308639104654414823712834876619135956892173566932038727842278036904263725280153073000727676379912613505753834040790385035110668738024418702551010028981780626761561893053582323890670106599528178678023183123028677667862624181540245804425113703776454374249577044850729609984806,
    356658000110266799742162583177848695780299977905468190827246027321084058499426720417387097928647577603443158512459443486659967092135442193191217062640457791938454652313808781892390302272625038023219857417445748529903001080282157939810855701355314210981950691038811305590272362628151060761630805257544505107820965077374624257748145499905822484785491181252056209528810393107453015070549041018310922052080348717110063855522955182333450640242749457395565371374294469716722211885288026710195747263612577229169377107904772372948516771056845325232397637135596417398521490336367444194354144853624349996762722037913377294125359662253823721632729825265939139921818781512953501853274026765691253133346783304834462527622420492724695530766011187814136237644334770606290398092276623460096692713013401716614828950230174876927662664174392466850883009005187849075356,
    5406375741804044558011019475147077522955142203660912388277197180425069533098342810925407640191504607923882316470988566633352288082612380012312678185269378903945780535434933288484517265275926516230487468183964049414206121577914527533759226946401070398121879577087898204817597845367839973383318166370215970757875345678774192796883077366981033132008205384181133922609838934527621787319475876959393321041284415561831999330176808233983793668638827410425029719797686628823789553846537822271604328677331754358480440829447830525490468597966519779204101037704329626835803199258998114055545857218580913325997602335236876215570123722685965818278122136358111698069365755111107850236059651723398111155447257840944511151625757607410359164736050208027103546886219259949671096095362292826206786532703665257767528379885895242005433150289556033770571084842977096452],
    ![-980873093746185001808425678323294554781403838974120864221653645684549338101974939256062351146489336069330800845998826905737515967988161627186032353895661025949613454789468565920429881722237595027845137592511766170990958565062636506512222273998161592626029384099411074477441382494746123008008991640326842533423056396881152596549433160505075592208240698371574495549801360955183153699063455965412689019435758168028927089376807567496049021279761935317832830865570668202524961268825320586540931025506596176685366500000165573845805304007101469005040278575893383979416806341407013312154831231156414355233011519959603620916757828784220325936549498142465917339287677063505975199709753944751668172598971220098570724728162487789854941322865724366518553572982787543709333563354113712897052248443098104833062134681744962252736852723068728992247427073933040143025,
    182430278825635142313248578552034096812581165881895048890192397152723686430581705676224932818617904618985090120539773495412070264908502387907931462392959801299826613560534256490079098074698778608025086667512057561581984306826284821072632642385463180029875284505730350978644418180162052907529506848345363231664205400913504832792222880758673147309788323975710001016434652391322953681929077736661790949430575483544204625315525003014902062816494503090575378546984440240833244755882578668889549050350561108457473850297360421676632842265208224323361653650063869055899649320684309211037577740180579516353566915166089671211322099752510383347326111961542116773205924290670192777198027565011079971073136846648493447654597229782305562251835860640016636525971867099529941844301359560307262763787595288318519622090724858440510208358345975895940302782234738660550,
    526990841697693411159216235597903769015390254852918373743786718244344795767698610413585776630147250495242095923206574333879760459183367528660865329331957589487008735325021569479538301015437290559628280415416882967743940960334831051177836215541517879703909171815759617322386393651794778841347215132546371640646273436204900345982290992632327161848194257275007455040751483670646986707310075769081257897489219854462937722474477033706678825972892349815895985983920888757733870280384377337920632849649667608852567405487430257819237776619679954878735375323758264067630231334507127689133851650694634679406861335531415034069087955477063660470478013198997331704286895660891592981036689742432606461401380087587795433836561526697321291050687140248610139381283372448195499623475426421697972194787403129080374944772754470297661078808220878491580297343232460967469],
    ![-384544670659199049538607578443489040936251345151329273878480613078799823205249682695106141567056917220820769837695832378101320935541824795385865749501744999729792199974069636647777285256648632434023278877433401527188127227099708290336583857121435798844182599752113156913304663955048477270433218552873454964610548013654116017451791183707565009432095407612452691826124938029317115904934111298258999854660466967000754205813781741551729407987007343291707910462445886797915277782844060145035387981762914919551181151243453921004012446391812523084174242208459916203819218791477365989434546896590137329313030904594661545507508898334563514531902249681011661049396139623424753693776477382415067798576710748677721158713393510233438181118702604938614813871993775336114709402119917758755929566525247411993753513641278015851966306408770195473412597580132774290562,
    33199201752977782352162387109901938611760359166963915478970747212761674292104459228439540525757034420936331953948102675767423227343733586332037007313696764866089984153925337836395607456172106374116848864910708645199453543063986896120594544731096439272929502757208947425190046057110458448469179143834868243737128408830052927778444878350250740507831365925353262026822235158955776948592053106843370200683771771281334841507119034894328614237630429758134684343899482707853271598290908850004789246421846920248862338708460507132500098379120804251679272372493890952656221216415852687449665877294230021893299420455960029631467376136855318216542549210609227401141597104662767472825018681032310885996904998230681014155896178894128758783686528080520594939337049367396466914618468124289125918356457511671741749161727777670507617208827464065772959074953292805130,
    329847113225416171552030335366130621784450903991517144689297166576678616084560374190855842218815326111490296050278360584917298786997002524380266825215579683497708395061735588732179869618203681435436670241411419731366169969719214740564306574248377073571907861411491114040505012530796142073676895032235510833948054696440294544988946985164228088708722279224606422056912500381172826352848144376555352162316323392615540200441092671660147973781188799349715428209665487744913097648111446522568873369940387977623151908203461393573423848090394995157094373653066750053595328401127719622803856785952894573637430390962929461093908098589255400415328114300358358833785796543510780290856327904267241151779209034809437841906016858756741411207126045470241188469449861009462911729259225027382953967142136024218044860550962942196039998093336136115126831217628912844086],
    ![10896733707729100940209905235405224468429836067310089602112386198138749829922927764890376719403699894629823037762176216598039409989213047948122296497405475105177893572384023017439332705739565325934162065956431470130332802091129382439015598002209859455032743798063907853614908539485432652086396238522663798820469423363067416857864681055337776473060335761496846918711962952738149561366581586432566049249667502184336761138606959577346665021885693601355074091929164193615687889855219580123039892837596521359719172549899070744306525380083456891916695837234460848331079544998669140345124851481721598028529420672134593154962704895430156305674226763920778609506983126248551503691922157244010772142560325024835895774399687730044366147824858598151833759824319578588630652740602686698076520747103929736718029408945433273495782990307058659146302134983620003956,
    123171942874585030282094877007497687471326406579599726755546240623869809362833103641509325955479236273965178035708546951349808508222988856279765200880632278739838495200179642457485870547245343756773701718082141910346454994350315590470796313344244942914458226045803575382620281796892103647881598263330829839335491317822907487679827867198358528159423817808652115632597048236439294391497713477728232536882441845042617825979984218798124595000466484923519049244719406692945883745644774248937050867737717035140678460827154984871278307131874356920007703510321703301721511960066818418916492644573410451063991455494895083306626485247618428657703845586645713722938231055671441339037833176915791676241016946203507360646463171081577799520303275890453156010394660505714795658941944934217132524186824396992106092160908541644284135593680023146583920001584253621252,
    -1127961544035633505766627450253508852865761201607430001011287262014641077133473983336624348464289607750111300607744403261694181994074646690169897868131361335063397550994598820677878128290652021711522514039890034252963814485535139206782113191925763529167099635648591607885111917926103199451705739991926842350208578367740580541513698458485417959810824393527882352148462194145190376473120574692326756444005658631563120514087375985215793552164945931320102733048954900813172853701731805270746913507435076192769376447270859028852934223095180402524960620494042654442571908969112992273200952595880882997967949963324234341658465141111882541800580199543884303894417813914010631989956871203830096176058133847311944021602270383365410452346108583044487431935416827420011145194578183834207898698285736722800437601237440107763056334887698579802020767706373172470260],
    ![1102074842987739896213959870592347454150999877718300222114228885545183432534284413392202627407948387213023882332784309511526400782222582621770718261390174083861840165405647538794363622516203676559805051039827060345161993818277090720976662419392669058814045283865642967173697250186342846855259446052675496460097882160960354571895268349966878502971091955766110585440832024647524586209260491215170747769220276674592252269293963421534898363930549532290106912105088526353459854599266763597675509324944657400937911906270645235386454703384075828202551811186197313823087425229719790690220295448878308584377664806344473969283502578928372813607557292344536146003076579348009492370416247487373804610802264411073064208407813129777463841230369667092348265583692026415099933034951277232331853761927442954023178777042738634745265889482263420990948227797017877242623,
    256598019207735070098340813097800594222224682989108381393918492171070700148503100061078148159146709832928625768169973727720514182460528143703188237728685135036436087897641475446461071052334907295709060744348128099356622939217631970837078121528171206284866270882462300061960555586767603186584253259347746569553877625946526453947527430856633505639831247211109344919992748803646522829178296671745610070895749211012081263169792289169660825510994525908568516426740795103573080017889838969089348149073371784655402543990159432827870109332617851366064294746626940072654631594426863611506699967899028294971742152833781321240169491115120455449753683429324786899046583575263281558773611105719802830187269050912282479543624818648621729540745443318204575023021009910947920203041945805639381439214669436144825871191455179413142443835440009477101576847331915112126,
    -1738063489902158703944970438112006428979874799303861541064811590204010329514434272793169579903484623589842364323197498757917955930809929957667567696468244160995813528861595262048851226862101455166282675332014056612657321515864830128748839085264864854538911099604968387010332401815068313014794519287723983035121957220876893120432982190158426173660593588034122859280323323553816737480067954351431976829273623140759499282591563392410630641063694700438620023136443755659499841160154225429878015796816367107702423265040931186005200825471885536290436226790235609588470821723982556545980146712792656920550328932960360202491931836938158358968956231380450076522904384145361816677293871575739825873564111945709389814414969093259220325187258543134726012074393276992877425357035609442089173814775594816583278449040028411499453564948600647366635880721264455078487]]

def P3 : Weights := ![![-1424645816406154177795152316084647250209055169618381154698717060952202919051266255610361415753328299212025593079912026713490660738147560487662447431651702723503986922345442831475147701930129072619504365377231879445866551615955156427514465909021481788171091949572050396708225355822437451479698916173216789947169230723440087647802568605554869154929338346449869564530604992737498608269624347369489680506614926764698890058194717554448012683790459179204367652227701587469653095172468865257052711920729639212055931342888086752737192838279732232640580634661477698122404219162490917156280401042630217018723471970782212034953305049235649890075425077409282270100454250414760622015560404933432680729869530130349619149056105882960978983862324121035820884336556741098380635056159616226869314150137036747517681161111557903798075316969117634759280994596827983120660,
    2941063077764555142621124478893132941253624523936510186012138044966699406410447358621313550342508653223149390767068601028537788650903609471009709068617035470631443486574705194544618877748854343743286670647103593948154677151809337378858353866766404038535611884982744168655007365474519845138167644988340874580521302735615467220696901032039340640156911487241634416929498254145895712764700954661882614218778983124030969291886330639777127697800037847239886008686788144207615131383780718441678232588174039087871092897646764563186147481870393362981011823176532921708185319145335021423391286743120508263979700544116096585459316548334743976578773688841981568022702418369444243137840395864168473642262135131629758910603103179385577959526215194616532155809891916338665163044029010986137681193935391224032727593301144676259346788682621112149493673245952212748146,
    -1025999983706681398858134903229097667235112692417580225691351335942200003522976195853918384984818923735398282748426123479168735164249803192562678234882510879561362461946372933155108329118353670371983452174454659443590157236899393204643240092326105557293286642305339812230310430974723919526380889280981998629706824205297216387306310151352657212973864074163906552453029743850294441059019727281470984501676345497973832758155602226921331667742308519257589171993889551675359456690657236676343997552030729949136972902709307305122487850678297308209185581725740007663853189107724389876315986706894192777143676290663349394625606347508670064009772335928883483133665427561159735594046892648830238087394255181387661878517103909312144216956292697342399716512489558227953358221058849440444528692967476334568200214906445050379412283121648789497496662325997226323611],
    ![-259233292896922988731797413698338272400052860086109911482437490361064907394453771001154122619289435415792895426562830996709065469394876635432755926377923840108722872981648702698585642127510700803831502478806579193100144854272940780697044187808251598778947664563896305427487018048352546985969021136567022494102083633614393892702397881014474554083271902879557213752509698459500746132995502272303160598882699219252786877677162004946543361622428811729092650849268696485021757523181922534197370597618695663082902758442674298529532455939369008390051908735167264401803634359604407320126582451549687749507096560735683140995337762006183834227448779983598522260400370337577034787627928217652915094668803171953743608594259074658929052611847106861282562285531642230231148585714948707228662286448244583010820916072566071731035934899296124566068016257251932384901,
    1433875950775622768313813943983711526452929489878115003083968906826203268666770730455406261528366718361489671479283560016680248215812732293112336305743617235555523734861681338672407306247887994967553235983481306753088534363736373789212798272998095356557824487374116504783065526923529991535242159869017980793246215150801896446476586066556033449835846470615354872815487745002390546725185650459608191602578357949492927303428839580525307430682332556874626711008669281604087955556646430022625833296023835072311385288179732163371568463511197191198557633144905938495299988603207126234030631017764321368991579751378977555169760423556052732710289068363065586779560656562800813721635006449976722647368695465268966398324341355809986937802188734675031457388264147270725478985158713306553278437554460170439203486474267297585794732395339433923422676388814067040219,
    -999815943837813046816579140573651342147317004634134854270302718662653630599807373370207654414350042894054022952352564668731773733741236223503328221507512965255679759345786168388790676318150452291569959734164531484121416376468370857420395583734455972900291656761431729370260769663834476350287823827813433172989154193821159822877663665833178205492559098990371714436187991330438061563643877999987441670809747635228314219302929238659325609560370259416228222823446206362823578211121537411812953434129182796171326911706549505678594264927196185154348655212465048343949808961570285865107668821979947894593056435209009268302354769356850863934297609613318342987711900210449716719485797055040499708401384711734929795846128683838132382162333531052587518421318557409544003743940461532053909122866199678995860573266089199146605224149768651249325765728986401566830],
    ![-668450207803318069542148919534422150733965214364845018310256748458376912005890592198759344581385050846196270643035161073961644497692809079215162469674912559022985936640558227737405990794527363914744009310172070886630166803118957478097884183365512129022051710907779666617030012878354610822885119957612701882635776136572096381131658791317121224776193492875945990821001687780538171108058665346206957749617336161919828010054225745973482597408577493995710056569450154931398954143209072161358485582452689839018209868944010504391361086795320018590741976034431414741731267759397764078835034348336682456300690259137895964936852610552688652449995623418692762303568929989639537623066953552461324348793389723998935006545824065615796183372495888286649022749492806902850027605780821059563866094067120776708206930851427684089057180059939579446951910555062490811843,
    1348019405600297299058237813967781968775781270095740603872916593840957363176465809965791327446415010094696937555312974213109780105663104475867150528413610151548682525039790487908973132589384249365036342460870755524715318804618575780522356805922405730398635681205942306189068516707988852211689339398134116952382891135861545283746712096341826491777575744666481720959044745723979548764898557862470472669421059333080726400799109427066764243069651894790651146153354634706274886519593422060000963241614548568359155885497206981254755894283991588749249220350608266034557049274511704880576750583839202017066562763161858293085002104423849196886717557556666655798375817858034572296699428540000485381278914767091922731869118240116161521180936482590047467469695510646924657046075096827761884065582141973699263332322822227605849759594866017620215431318787377815096,
    -511021355048160266265995817308930505284582826073653706048276822167484590922880025174069071234325002760777028140243225310735252714247726376126037606468488824819645862044226865507170504153706071521726908388226758478837531916806900507230712426203339605930423327657783928281513815135193696601433948529102027368591435385095439202356362922624617790777427923123709757075209330071404101682502803154272534715810423338127121221103778069404922934694990923230514804455109204366046143489649724098778443978531874193722682531192832154521086031716076679590674515084042846943152825120213309075210359314814586588799604698808591496523089572275899371534011756881236027831753318209761583395560971508158497943430577387771512185954081161611802344951725351654927030625418824567081560060674280570329966904998395266338319632477707070765958880823268929287057441551047849782022],
    ![-549208818911234674352186061119047172005453493169781410077814886276324039485409492068368452607524058023892825055896300925447350493159646655810995504237160773509088043818682401613357493595518016787725812535507153313820515693449655611588989794291726872711300992877573059665369311604080503067107367847125407160208885096347102299434614154064860118291930171718215517691865548738717788851552587565135255504010147117645603635083345007365462201188153445134098041904444145743027586542365859072346231113460033960725139441055960867764110559714673115232862425472016633201429491722455537892590319383323065699743847059964209483416265824078388812266364869609232952661005876352710949478936637617864264575131252279878936451989376801814655990520501614019499942245003406927196501411591361050594022262375686386821323456236874418808340340388215387361151279522210648792995,
    968854242522729553337967401913519928178659149123133105069955527826655284347334718848629681852371348995192801951907452180553798042959333605654819049146242694326915940195722283685586796429855667499969039879787181937245072613402119632321829438196384994906416243791180038764330797883787256676091243962201192701272358512182737670782934947762190004710306854177724991281300249516869695378896989803523264037036187350367013894564075008809740114586349925291051420082240372451784698684743141360833576022639551751952519272906857626990008957960184512286028796840455046887742647020216669536544299998859048295908606701460511094840752527303457206833500941040113303763959942092862529304856945017369158987250658271805407894718154048779077918614697740620837763354503463077327421900866399895334512741347228205881820402947727858477519694812957908932058582459695191485941,
    -529237669206425829011656750794424220136527842609679187736609891000748338192215733784571520013308719156498322392901226726196149007030812368386962471582803005768618090641657785728142300703223880055929852054273502417393856161246641976794346520316333073177264360678926694418115285720344116913908063894186813577421080059621379476381810445965660198332149073973272544706202806725744411884415447277079862745651798340091361526111403297352355512387440030880933579757818359129959676609279285715391114367627933040780038640339922706845299150813912107211210203911473903485231592718896662113754435574623537300726297449521841286195771435598300615927404345885382066597927686117613847451853977806137689323799342056111361665065950419079874167911678272944732758944333891280684937225158030237083972286082521232773822506035345946456599956353918553027964082046923387192020],
    ![-973054416417693176683777424492641464649728756388017029808979873806811702021060710523722402460922685195463992957737932938769212240982199901296902067050519215704330263218234944806779553444312318155938386922066134149832938794934008357009432006440110510510955214233395348881247455397781680218168021575010765118831932173854250650622664074867147580469777308982906342391727112432829806871403678230814544120003957539696128075160545952657688379010829037741558064159148124072276899138804330084726285121761830535847104905377548076590644249363689819640917861209763197656200499642776721795638784183743848154099095234280221781374370427058065727213605996571955661936393511078337777546238986754483956014954894119069194563991628692387506048593364145783714392054663824818956900536598533322536981050657317159392715489283693437230799950115519743775337257389319282009344,
    622489606358684329673939450178596536285962084535139252637409832310399711666358490167602329106629996276145862389310492909637285080102831286138330810542268267142109204712948494583205836301786586272967820560375324219784292613833271157176842694995638132259853676127137184644468166288590630057367783738516440785901608840001078259269113067378134268746557909479618455056517979018773762498658674325192697496684774240783510274826289270833385121672062343682738534291609400551655532004222085817761984918040385675211204076126779239185882709529854704571366272629318597136442083582684152218225907658230666946147875090821403032790137416956316707857684490981454010564141108916024292640366123650610782995313511307175075636375992069025436083546113666800993036490967569320574688057422560628535318600628006463943635379968411625843793445435535973746135022478063042287650,
    522848899836939768773972605800908839080615755460884812651300262156989800148490860284312377988844967995517377773226016972627806328143823132911723367168768007124147128185003411501972010993961816826337452618068444784206019202738815598266383804390673694909236184317980017563267928523144877095809160386878873985466039371747339362154592601729710768216446586856760863654133960212426959821893038669937000326830213114747126205239545673129010285270110315774078838409862066788557780884732051526227948580030481345489974578450573066959515855617637203718952458107129649050511613368405898633327192158194918596002214620608920230231688045752976888000328216957497343425648400096245299890617867396644618096546096814428895124586660609466731747468381853243862208316156421760548200590528331432328079038848566101519250821337504164333358068167941184143374268860261380587820]]

def P4 : Weights := ![![1298953125802232478710173909559672042830634174301484652249450103604669187589141228096382399516779378649326869118529504001979136978203078721720154561269656738611119503831894877475077834190116130374893588784285075332326922122223635521157020716461803532428956505471910816885524741407161511860160448235470708103082431623152869207034451889939945471064765371452563413730383627839168645161344479491781062773521717096190489150399211370656527436942810738289625732606971429813884313134690601485120312015339249496338918550257636355011678011086876465737853655051278034158105493026514503010950588671685795995344974301148168728942061667387347568780079475855635529155237858945250314974834991023824622678546201419660273885470009347401888877671203458017878672497243362678613125173300875362342108129761629965841305134385495358434998331410854400006552902583974865931657,
    -1418766478222920138845110782041388957843079354933014856998173038299814435825273442796521959540840614652823063036964853540972936050523377618788463091174586318591540246470980814982600989323435928912390600756803344822511857495711133177667059865623216214640765735672858386915583162480732208861517650363537290993408862039785977681273926250153293351735824584264419958966855020288478719171198457656072844142087651164388743826390532674293766682456322731515392207366417472419175682977762781282882519074306615271944495876851890864702859773685569238585191087532699424929799531648710829260705006837524687604229119871939353720336368421173973724737602685402919706750722561998277363011517458126363391694508231943346797187641826300347677213455220193388889810740231819297675055259983364162129421827992273535895065747741897667352353569784792823006816909262419551606325,
    392953659337913757037408129273992148667090259056646587696125875889695736876310240058573351532091992227097875124843557178607222487160043115905266841628762901695140559270026410046569300399309534560886818942440620526290857296973938574354821598934647939562507980861427197657854338983392374951179930682779372513663105663183573961330090863210754139319437346378173906949283584217447917821491882784020493092362421152446361488706179081285385995333922293942446142276120361929268168474404438766666104745129411688241511218308647515906285378762005065702337464662560594596460798666608151807008335428761352039611896749897172617155980441331448307920265292988685252724373301712129271723275946505748736653658764968318322908435217153244056161956306145568722202836126261020663879214711504110731890853621415518166101467490939274375979846637432320184664184978362154650652],
    ![44874658504582263840077300336634101748567527842212708980585377528328721790703258905553574324454949464364495771148673489403551474468695170198245534681820482655236301218261560048242882463286738024910552540041274414544277867478503486186057145226681633476022958551784549261055280185379800487139930975716545934411488146322336192072340114868870510152473007907885421710510820239223896757914145518625040065899628604640110874271545377423787464512172385544908293078398235142324038712614266615796115903694346005522144816384858616394304826661184187103945494476257445321108304062586624093519748856222230568755955899824488307007986062844770306602199800982386686808581327141436252601912454583472945689301616727667023828842096361931841725243535205613008494465802128613484340224512462783737551844691319472514848859873381399106071920579844895467194844121424304133704,
    -1460042709706360445857310275459693757615040671184664166173968894535569176057698991264642691934810557953807324444473870567810492402137500949655505637390269571436775739746087694175242918303294540703067722137972438468535504569917367826848660119912464254461158864271392162538554181029851765748560565568369779117394058502560106890464148409071380277927590906682439943270408724332165689994047253064329041427419143123340159182129688895969080441651825406620453197430957023910533752633213746885724276466617865626136985317646058355149684316793987367316717737963243520150285541995645376823626344655778168579669391843171013741696632640555379202539784724078426635073226532711426202761184733200269601384636589079238351982382579493928206950956837930378093904824435109188377972760192090927888093992257985861746147240847624951721213393609187998812393734469209935632652,
    1076373232926407172068495603197167418289368835500693697536640611033023721952326965774253790476696950157954856377906525030630414771604661084949009432613077690270071232113059691586724111223092175894684846013764922110350844886971361063339657775164758259996373332825634511744207702196192090899916282709810414367547034676557154985559396629582392499042286181019786382276030761045379186095817253387978824815846233295707460819793673203228336042640713015164502646549758086593791798245888255979521049392677628037356563292652768056499287191263577407934152830751738459662063407667734867032269716624065205801963025643099983577469077396900407686119880033927560088898995068515077904228225103321648509244924293445182053625439377103045742399251920132736369894131355181143311853730785477051829487948070932785153689294543640160659555478827504151634800836395018414930387],
    ![1040765548004927544438866064728080638303593533409235659628351406703158701037098900295079571919607176900336191596946583559911287603594255183405828843971629611709536052333301445893494367001100559004025304701347066694555671080177250354602552569388256916952579286854936606814939786740969268290218192504890968835344983931661582342757214463946278909067925593217277194011235448888824641458289505211830905518145157991017066041006213098949605081845741655342045437373583234268172092390610628901799970265196706635085503633159442282961660446981594619858531356951172986571232064966748069301670284081029055010751500529740758569740837677622765030351594659034051366915483225418641026679854556872549280457823010328855084893485110117625971920843298164161926925454950961652761399263723631969080254062503145154505092369159754925511680244044590908835188713270824262035089,
    -617087185635919198531528261348495687998174674031725573791681684742439213106004813179766898690240186076196274944714999488296041276173069207229578784325602685135542698147066837060721782009647504562131480209055384732455820463046199333211716579920529622520668924646106011772164547526960808988721153644677521442254852569304607324495827249311865740142323239954915257148310208172632746487601421817339578706138886783842776916447456621759013730840982019151332972631272548904837654475593399083354200843397395888066767552229063340163716156182566079340262193196789818653001232557601560604884086632969912580367964988674141660579889201618565144520944937904080285301990662367977768783342714571992727966209411361127672529607279714899766977693185189576429600274409446123808996845023367198777829662646959368790914922066078235725851185056361255927824169243419152024256,
    -1002435968260047783670014495937435786104174284791780160032923434958279308056894291149693181285479421129077960045332442762171668500937416983236062017380805193614054545166930255212714450130387420294889197570369344345471416823962534848099559394455981298503228690503698340437628294934884086601648034598677482348342624559636680842517220056162723167342318963152337869190189228595510170420421182753836786793450086520039809649143020069902477048261613798259777336314013102997427981972160725934255806481312309344449144429610880361904791907429024306387163972098537965547454502223704126271940052762143676110554922865832752482933580146362883974322733524565276757114869522125190327718216340975858982431861162639826402279085904818250162152273626616833744694488945385428963033736076552633716777299988897404021701633072222813857015381257424935535502555104111918399751],
    ![731229364973717544889176266572388232713428502323115840969816601337116426324336076169432137899482616797962542493014011376720744912541598097278146999761848599024586823623781573074214995614824230964795745017333144835432895601669573074485560497284801729580704341079912820285791663191090048016447471567480715727286020231707661895333802263978668909275944760283669555587943802016864744906204120339824083830676834498068590597650623587510634417189490981550061699530048939339705934488576652206598739423859786702761910551264902174935953999064360330907905903907901379821971792809721377084074609902676412973055067125763869535258547597418300226623662622957768214202945470675701879039114838213027949401279186630152262957850558297158357802056684113624229680155421477596171645174318943986054779395588183109026625125505160147925123936209145887072150521294523832672598,
    -284307391244582941909656354691163897241389353131141761654120257192050086223625620877132983110106469137690277666571878377673619991657348671372197383277362641141305660918249661014105513567883572113645015666966868941857701437601176628426171749815206657010248547643469933391167662721698862488136996154799588116861538808537628954668219821326856273419057808024740966086371264392990932014323844196105111935819362233901631570348368249921389493028317094886880054960637872743528989644262937291858137534860883966245961704458099340463944919480224803124872778744148659554049324306655763342837587379505136387840199048811453273438587246182873899959527237084468396646296607816131644561190834737340424064670770394078853004076274445108716581708228496687214727615257391157317901871852345726680961698154798695570447117138274031619214442079757207794273014638312791751717,
    -788356391180394405679987586674368798869044200204372118796397224199373140224620649380623858601722585801199375549990655310908017543647779154902287914745778731689739545633319556308764605375757448258143789353180662252938836527297356133293667872760445015661597446728012110097560860445495698604405658991738099877465778476223732421286127680955598929391469393695068860614646039000562443938132702460748253718665958763481029243165573751846588816401109552480129213290755025467139500736504232044207962070037361688165647416485508816434427737136378966539838727710074378139575448142754777149112455168309370982088335367806939709669263105158084220022039587476265064367930255335217062392994899372526716083848773374758001958158156075181745978245838395066306409922593841593577252602035663404123053969405272323199652329904840453835277518142527194764869384297575051276250],
    ![-219377565971834749057140071062391877619597119614314266102966739536980566359297207427899664717856796390798323184284315904682823067860104418140005414421071447439745602435693451298781923564898490784473655281169349886360150896879357904443019343744355354086940814534880199647611942253258610908024652420962358382782087099018161008040564699202168136277035916372936620641763340080647994221986053174365899958241734609654424419524626754395761436417285866774406809946074137606549365671047842051785481432883001198999711060016221239976493772404107868985556511458925933457368087109213197996739422062530988882676552724513935841930444717338999055173920278402572327532502726644317983250610915981299134547662183908166359930660424917346226901850217757961181832901489210761065336857849674475561767895613907720390892145958505498625727908394203014451421411388859684565824,
    -1136251493108061419623005513965149998185365703477427932810038285046478379352919905598914209432808314280311706693286876232577603046321457718568520359898598013815042022055148817600327427403112773935205532851251566972168094541998949856118049844400459324541579402970944776859710986905347497032342458885439624722343070513032962723040273841252481006349620116021718696093816494135421119716911305423388120941039384468043449755717540326050603141122361319899406511802714557427136357224371862185350327950997039655909897612625254980242369626353848179247762869558591685161265909576016554565927474923701212827572599801371334899967106309907844035971244736969113876789406429920731142316075573977000432560340334563911207917054540406299627784365059129999358451962787699955330008438761770391815111169187382674650470984194970737715240975845547205211046415578500013908599,
    1915110728567059871600202598909997082798122090611171825350858361545091236500126855734085142285065661886817199293622141854403761720351935552997051967693918301651548553032628283313291189786222927705119466327658504159854906972048487305259022017289468338931174531705472457340040640011216846860721377153948507408023214595742278577349240181066677588866274254700203229393181142950420939518143476209431963638229027192023695379124272866656483523912565468272835105319229740959674685266068742225553945642839960498746888020394333293037673825036358173059141723146428042004413971790797672397964569004357150488407655837684461214642743709741658683766356779486060069890984401791845207517456240452802601050746133763573984161788211029354389404767953587963126874038437757613477560565354777405910294046017252630613425812451291752341218914315787851228634469792841454612333]]

def reduction : Fin 5 → Weights := ![P0,P1,P2,P3,P4]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 14000000 in
lemma labels : ∀ x, x≠other x ∧ (∀ k, x≠group x k) ∧ group x 0≠other x ∧
    nearOK x (group x 0)=true ∧ nearOK x (other x)=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce0 : checkRows P0 (systemI 0 (other 0) (group 0)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce1 : checkRows P1 (systemI 1 (other 1) (group 1)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce2 : checkRows P2 (systemI 2 (other 2) (group 2)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce3 : checkRows P3 (systemI 3 (other 3) (group 3)) := by
  unfold checkRows
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
lemma reduce4 : checkRows P4 (systemI 4 (other 4) (group 4)) := by
  unfold checkRows
  decide +kernel

lemma checked_rows (i) : checkRows (reduction i) (systemI i (other i) (group i)) := by
  fin_cases i
  · exact reduce0
  · exact reduce1
  · exact reduce2
  · exact reduce3
  exact reduce4

end Fifth


namespace Fifth
open scoped Classical

def err (r : Vec) (u v : ℤ) (x y z : Fin 5) :=
  log (beta r u v y)-log (beta r u v z)-(gapLog r x y-gapLog r x z)

def Linear (r : Vec) (u v : ℤ) (k : ℕ) (m : Fin 4 → ℤ) :=
  ∀ i, (k:ℝ)*log (beta r u v i)=∑ j, (m j:ℝ)*logs r i j

variable {r : Vec} {u v : ℤ} {k : ℕ} {m : Fin 4 → ℤ} {x y z : Fin 5}

lemma error_bound (h : Roots r) (hf : binary u v=1) (hq : 10^640 < |(v:ℝ)|)
    (hx : |beta r u v x| ≤ 1) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    err r u v x y z ≠ 0 ∧ |err r u v x y z| * |(v:ℝ)|^3 ≤ 32 := by
  obtain ⟨h₀,h₁⟩ := isolated h u v hf hq x hx
  have hl : 1000 ≤ |(v:ℝ)| := (by norm_num : (1000:ℝ) ≤ 100000).trans (wide_denom hq).1
  have hu : (1:ℝ) ≤ 2 := by norm_num
  exact compare_log (u:=(u:ℝ)) (v:=(v:ℝ)) hl (hu.trans (h.apart _ _ hxy))
    (hu.trans (h.apart _ _ hxz)) (h.inj.ne hyz) h₀ h₁

lemma on_pair (he : Linear r u v k m) (y z : Fin 5) :
    Many.form m (ratlog r y z)=(k:ℝ)*(log (beta r u v y)-log (beta r u v z)) := by
  rw [mul_sub,he,he]
  simp only [Many.form,ratlog,mul_sub,Finset.sum_sub_distrib]

def adjust (k : ℕ) (m : Fin 4 → ℤ) (j : Fin 4) := 10*m j-if j=0 then (k:ℤ) else 0

lemma identity (h : Roots r) (he : Linear r u v k m)
    (hxy : x≠y) (hxz : x≠z) (ha : Near (r x) (r y)) (hb : Near (r x) (r z)) :
    Many.form (adjust k m) (ratlog r y z)=10*k*err r u v x y z := by
  have hh : ratlog r y z 0=10*(gapLog r x y-gapLog r x z) :=
    cross_log (h.root x) (h.root y) (h.root z) (h.inj.ne hxy) (h.inj.ne hxz) ha hb
  have had : Many.form (adjust k m) (ratlog r y z)=
      10*Many.form m (ratlog r y z)-(k:ℝ)*ratlog r y z 0 := by
    simp only [Many.form,adjust,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,Int.cast_natCast,sub_mul,ite_mul,
      zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      mul_assoc,← Finset.mul_sum]
  rw [had,on_pair he,hh]
  unfold err
  ring

lemma coeff_bound {L : ℝ} (hl : 1 ≤ L) (hk : k ≤ 10^20)
    (hm : ∀ j, |(m j:ℝ)| ≤ 10^24*L) :
    ∀ j, |(adjust k m j:ℝ)| ≤ 10^40*L := by
  intro j
  have h₁ : (k:ℝ) ≤ 10^20 := by exact_mod_cast hk
  unfold adjust
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10)]
  split <;> simp only [Int.cast_natCast,Int.cast_zero,abs_zero,
    abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] <;> linarith only [h₁,hl,hm j]

lemma log_ceiling (h : Roots r) (he : Linear r u v k m)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (ha : Near (r x) (r y)) (hb : Near (r x) (r z))
    (hQ : 10^640 < |(v:ℝ)|) (hk : 0<k) (hk' : k ≤ 10^20)
    (hm : ∀ j, |(m j:ℝ)| ≤ 10^24*log |(v:ℝ)|)
    (hne : err r u v x y z≠0) (hsmall : |err r u v x y z| * |(v:ℝ)|^3 ≤ 32) :
    log |(v:ℝ)| < 10^560 := by
  let Q := |(v:ℝ)|
  let E := Many.form (adjust k m) (ratlog r y z)
  have hq : 10^20 ≤ Q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (by decide : 20 ≤ 640)).trans hQ.le
  have hq0 : 0 < Q := by linarith only [hq]
  have hE : E=10*k*err r u v x y z := identity h he hxy hxz ha hb
  have hEn : E≠0 := hE.symm ▸ mul_ne_zero (by positivity) hne
  have hh : |E| * Q^3 ≤ 10^25 := by
    rw [hE,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 10*k),mul_assoc]
    have h₀ : 10*(k:ℝ) ≤ 10*10^20 := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk') (by norm_num)
    exact (mul_le_mul h₀ hsmall (by positivity) (by positivity)).trans (by norm_num)
  by_contra! hl
  have ht : exp (-log Q) < |E| := separated h.toFrame h.bounds (independent h.full)
    y z hyz hl (adjust k m) (coeff_bound (wide_denom hQ).2 hk' hm) hEn
  rw [Real.exp_neg,Real.exp_log hq0] at ht
  have hu := (mul_lt_mul_of_pos_right ht (show 0<Q^3 by positivity)).trans_le hh
  rw [show Q⁻¹*Q^3=Q^2 by field_simp] at hu
  nlinarith only [hu,hq,sq_nonneg (Q-10^20)]

end Fifth


namespace Fifth
open scoped Classical
variable {r : Vec} {u v : ℤ} {k : ℕ} {m : Fin 4 → ℤ} {x y z : Fin 5}

def packed (m : Fin 4 → ℤ) (k : ℕ) : Row := five m (k:ℤ)

lemma packed_bound {L : ℝ} (hl : L < 10^560) (hk : k ≤ 10^20)
    (hm : ∀ j, |(m j:ℝ)| ≤ 10^24*L) : ∀ j, |(packed m k j:ℝ)| ≤ budget j := by
  intro j
  unfold packed
  refine Fin.lastCases ?_ (fun l => ?_) j
  · rw [five_last]
    change |((k:ℤ):ℝ)| ≤ ((10^20:ℤ):ℝ)
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hk
  rw [five_first]
  have hn : l.castSucc ≠ (4:Fin 5) := Fin.castSucc_ne_last l
  rw [budget,if_neg hn,Int.cast_pow,Int.cast_ofNat]
  apply (hm l).trans
  apply (mul_le_mul_of_nonneg_left hl.le (by positivity : (0:ℝ) ≤ 10^24)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

lemma to_row (he : Linear r u v k m) (x z : Fin 5) (q : Fin 3 → Fin 5) (i : Fin 3) :
    (∑ j, system r x z q i j*(packed m k j:ℝ))=(k:ℝ)*err r u v x (q i) z := by
  rw [Fin.sum_univ_castSucc]
  simp only [system,packed,five_first,five_last,Int.cast_natCast]
  have hh : (∑ j, ratlog r (q i) z j*(m j:ℝ))=Many.form m (ratlog r (q i) z) := by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [hh,on_pair he]
  unfold err
  ring

lemma squeeze {Q E : ℝ} (hq : 10^640 < Q) (hk : k ≤ 10^20) (he : |E| * Q^3 ≤ 32) :
    |(k:ℝ)*E| * tolerance ≤ 1 := by
  have hq0 : 0 < Q := lt_trans (by positivity) hq
  have ha : |(k:ℝ)*E| * Q^3 ≤ 10^23 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
    exact (mul_le_mul (show (k:ℝ) ≤ 10^20 by exact_mod_cast hk) he
      (by positivity) (by positivity)).trans (by norm_num)
  have hh : 10^23*(tolerance:ℝ) ≤ Q^3 := by
    rw [tolerance,Int.cast_pow,Int.cast_ofNat,← pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hq.le 3)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  apply le_of_mul_le_mul_right _ (show 0 < Q^3 by positivity)
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ha (by unfold tolerance;positivity : (0:ℝ) ≤ tolerance)).trans hh

set_option maxHeartbeats 1000000 in
theorem large (h : Roots r) (u v : ℤ) (he : binary u v=1) (hv : 10^640 < |v|) : False := by
  have hq : 10^640 < |(v:ℝ)| := by
    have hh : ((10^640:ℤ):ℝ)<((|v|:ℤ):ℝ) := Int.cast_lt.mpr hv
    rwa [Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at hh
  obtain ⟨x,hx⟩ := close h.toFrame u v he
  have hl := log_size h u v he hq x hx
  obtain ⟨k,hk,hk',m,hm,hu⟩ := relation h.toFrame h.full h.bounds u v he _ (wide_denom hq).2 hl
  have ht : Linear r u v k m := hu
  obtain ⟨z,q,hz,hq',hyz,h₁,h₂,hc⟩ := h.cert x
  have h₃ := error_bound h he hq hx (hq' 0) hz hyz
  have h₄ := log_ceiling h ht (hq' 0) hz hyz h₁ h₂ hq hk hk' hm h₃.1 h₃.2
  have hp (i : Fin 3) : |∑ j, system r x z q i j*(packed m k j:ℝ)| * tolerance ≤ 1 := by
    rw [to_row ht]
    apply squeeze hq hk'
    by_cases hn : q i=z
    · simp [err,hn]
    exact (error_bound h he hq hx (hq' i) hz hn).2
  have hc0 := small_row hc _ (packed_bound h₄ hk' hm) hp
  change packed m k (Fin.last 4)=0 at hc0
  rw [packed,five_last] at hc0
  omega

end Fifth

namespace Fifth
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs0 : unitGood unitBoxes 0 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances0 : gapGood distBoxes 0 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs1 : unitGood unitBoxes 1 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances1 : gapGood distBoxes 1 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs2 : unitGood unitBoxes 2 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances2 : gapGood distBoxes 2 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs3 : unitGood unitBoxes 3 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances3 : gapGood distBoxes 3 := by unfold gapGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma logs4 : unitGood unitBoxes 4 := by unfold unitGood;decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 36000000 in
lemma distances4 : gapGood distBoxes 4 := by unfold gapGood;decide +kernel

end Fifth


namespace Fifth
open Boxes

lemma roots_exist : ∃ r, Roots r := by
  have hu (i : Fin 5) : unitGood unitBoxes i := by
    fin_cases i;exact logs0;exact logs1;exact logs2;exact logs3;exact logs4
  have hg (i : Fin 5) : gapGood distBoxes i := by
    fin_cases i
    · exact distances0
    · exact distances1
    · exact distances2
    · exact distances3
    exact distances4
  obtain ⟨r,hr,hb,hs,hd⟩ := make_roots root_check
  have ht := units_ok hu hb
  have hh : ∀ i j, Holds (unitBoxes i j) (logs r i j) := fun i j => (ht i j).2
  refine ⟨r,hr,hs,hd,fun i j => (ht i j).1,certify_rank rank_check.1 rank_check.2 hh,?_⟩
  intro x
  obtain ⟨hz,hq,h₀,h₁,h₂⟩ := labels x
  exact ⟨other x,group x,hz,hq,h₀,certify_near hb h₁,certify_near hb h₂,
    rows_ok (checked_rows x) (system_ok hh (gaps_ok hg hb) x (other x) (group x) hz hq)⟩

end Fifth



/-! ## Finite-denominator certificates for quintic forms -/

namespace QuinticCones
open Fifth

def form (a b c d e f x y : ℤ) :=
  a*x^5+b*x^4*y+c*x^3*y^2+d*x^2*y^3+e*x*y^4+f*y^5

def clear (a b c d e f : ℤ) : Bool :=
  decide ((2 ≤ a ∧ 10 ≤ b ∧ 20 ≤ c ∧ 20 ≤ d ∧ 10 ≤ e ∧ 2 ≤ f) ∨
          (a ≤  -2 ∧ b ≤  -10 ∧ c ≤  -20 ∧ d ≤  -20 ∧ e ≤  -10 ∧ f ≤  -2))

lemma large {a b c d e f x y : ℤ} (ha : 2 ≤ a) (hb : 10 ≤ b)
    (hc : 20 ≤ c) (hd : 20 ≤ d) (he : 10 ≤ e) (hf : 2 ≤ f) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x+y)^5 ≤ form a b c d e f x y := by
  have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^5)
  have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^4*y)
  have h₃ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x^3*y^2)
  have h₄ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x^2*y^3)
  have h₅ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x*y^4)
  have h₆ := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ y^5)
  unfold form
  linear_combination h₁+h₂+h₃+h₄+h₅+h₆

lemma clear_sound {a b c d e f x y : ℤ} (h : clear a b c d e f = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*(x+y)^5 ≤ |form a b c d e f x y| := by
  simp only [clear,decide_eq_true_eq] at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩|⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · exact (large h₁ h₂ h₃ h₄ h₅ h₆ hx hy).trans (le_abs_self _)
  have hh := large (a:= -a) (b:= -b) (c:= -c) (d:= -d) (e:= -e) (f:= -f)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx hy
  rw [show form (-a) (-b) (-c) (-d) (-e) (-f) x y = -form a b c d e f x y by unfold form;ring] at hh
  exact hh.trans (neg_le_abs _)

lemma cut {a b c d e f k x y : ℤ}
    (hok : clear (form a b c d e f k 1) (b*k^4+2*c*k^3+3*d*k^2+4*e*k+5*f)
      (c*k^3+3*d*k^2+6*e*k+10*f) (d*k^2+4*e*k+10*f) (e*k+5*f) f = true)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e f x y| = 1) : k*y < x := by
  by_contra! h
  have hk : 0 < k := pos_of_mul_pos_left (hx.trans_le h) hy.le
  have h₁ := clear_sound hok hx.le (sub_nonneg.mpr h)
  have hid : form (form a b c d e f k 1) (b*k^4+2*c*k^3+3*d*k^2+4*e*k+5*f)
      (c*k^3+3*d*k^2+6*e*k+10*f) (d*k^2+4*e*k+10*f) (e*k+5*f) f x (k*y-x) =
      k^5*form a b c d e f x y := by unfold form;ring
  rw [hid,abs_mul,he,mul_one,abs_of_pos (by positivity : 0 < k^5),
      show x+(k*y-x)=k*y by ring,mul_pow] at h₁
  have h₂ := one_le_pow₀ (by omega : 1 ≤ y) (n:=5)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ k^5),
    show 0 < k^5 by positivity]

def check (N : ℤ) : List ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,_,_,_,_,_,r,s => decide (N < r+s)
  | k::ks,a,b,c,d,e,f,r,s =>
    let q := (k:ℤ)
    let A := form a b c d e f q 1
    clear A (b*q^4+2*c*q^3+3*d*q^2+4*e*q+5*f) (c*q^3+3*d*q^2+6*e*q+10*f)
      (d*q^2+4*e*q+10*f) (e*q+5*f) f &&
      check N ks A (5*a*q^4+4*b*q^3+3*c*q^2+2*d*q+e)
        (10*a*q^3+6*b*q^2+3*c*q+d) (10*a*q^2+4*b*q+c) (5*a*q+b) a (r*q+s) r

lemma check_sound {N a b c d e f r s x y : ℤ} {ks : List ℕ}
    (h : check N ks a b c d e f r s = true) (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (he : |form a b c d e f x y| = 1) :
    N < r*x+s*y := by
  induction ks generalizing a b c d e f r s x y with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    have h₁ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) hr.le
    have h₂ := mul_le_mul_of_nonneg_left (by omega : 1 ≤ y) hs.le
    linarith only [h,h₁,h₂]
  | cons k ks ih =>
    simp only [check,Bool.and_eq_true] at h
    have hz := sub_pos.mpr (cut h.1 hx hy he)
    have h₁ := ih h.2 (by positivity) hr hy hz (by
      rw [show form (form a b c d e f k 1) (5*a*(k:ℤ)^4+4*b*(k:ℤ)^3+3*c*(k:ℤ)^2+2*d*k+e)
        (10*a*(k:ℤ)^3+6*b*(k:ℤ)^2+3*c*k+d) (10*a*(k:ℤ)^2+4*b*k+c)
        (5*a*k+b) a y (x-(k:ℤ)*y) = form a b c d e f x y by unfold form;ring]
      exact he)
    linarith only [h₁]



def band (i : ℤ) : Bool :=
  let a := binary i 1
  let b := 5*i^4-5100*i^3-11490*i^2+645140*i+406405
  let c := 10*i^3-7650*i^2-11490*i+322570
  let d := 10*i^2-5100*i-3830
  let e := 5*i-1275
  clear a (5*a+b) (10*a+4*b+c) (10*a+6*b+3*c+d)
    (5*a+4*b+3*c+2*d+e) (binary (i+1) 1)

set_option maxHeartbeats 2000000 in
lemma band_ok (i x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : band i=true) :
    2*(x+y)^5 ≤ |binary (i*(x+y)+y) (x+y)| := by
  let a := binary i 1
  let b := 5*i^4-5100*i^3-11490*i^2+645140*i+406405
  let c := 10*i^3-7650*i^2-11490*i+322570
  let d := 10*i^2-5100*i-3830
  let e := 5*i-1275
  have he : binary (i*(x+y)+y) (x+y)=
      form a (5*a+b) (10*a+4*b+c) (10*a+6*b+3*c+d)
        (5*a+4*b+3*c+2*d+e) (binary (i+1) 1) x y := by
    unfold a b c d e binary form
    ring
  rw [he]
  exact clear_sound h hx hy

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
lemma bands : ∀ j : Fin 14, ∀ k : Fin 100, let i := 100*(j.val:ℤ)+k.val-100
    i = -17 ∨ i = -5 ∨ i = 3 ∨ i = 14 ∨ i = 1277 ∨ band i=true := by decide +kernel

lemma between (u v : ℤ) (hv : 0<v) (he : |binary u v|=1) :
    -100*v ≤ u ∧ u < 1300*v := by
  have hv5 := one_le_pow₀ (show 1 ≤ v by omega) (n:=5)
  obtain ⟨hl,hu⟩ := abs_le.mp he.le
  constructor
  · by_contra! h
    let x := -100*v-u
    have hx : 0<x := by unfold x;omega
    have hi : binary u v= -(x^5+1775*x^4*v+606170*x^3*v^2+
        85028430*x^2*v^3+5420992405*x*v^4+130488988115*v^5) := by
      unfold x binary;ring
    have hp : 0 ≤ x^5+1775*x^4*v+606170*x^3*v^2+
        85028430*x^2*v^3+5420992405*x*v^4 := by positivity
    linarith only [hv5,hi,hp,hl]
  by_contra! h
  let x := u-1300*v
  have hx : 0 ≤ x := by unfold x;omega
  have hi : binary u v=x^5+5225*x^4*v+10266170*x^3*v^2+
      9026885570*x^2*v^3+3057220988405*x*v^4+63533657578885*v^5 := by
    unfold x binary;ring
  have hp : 0 ≤ x^5+5225*x^4*v+10266170*x^3*v^2+
      9026885570*x^2*v^3+3057220988405*x*v^4 := by positivity
  linarith only [hv5,hi,hp,hu]

lemma chart (u v : ℤ) (hv : 0 < v) (he : |binary u v|=1) :
    ∃ i x y : ℤ, 0 < x ∧ 0 ≤ y ∧ v=x+y ∧ u=i*(x+y)+y ∧
      (i= -17 ∨ i= -5 ∨ i=3 ∨ i=14 ∨ i=1277) := by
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
  have h1 : -100 ≤ i := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right (show i ≤ -101 by omega) hv.le
    omega
  have h2 : i < 1300 := by
    by_contra! ht
    have hmul := mul_le_mul_of_nonneg_right ht hv.le
    omega
  have h3 := bands ⟨((i+100)/100).toNat,by omega⟩ ⟨((i+100)%100).toNat,by omega⟩
  dsimp only at h3
  rw [show 100*((((i+100)/100).toNat:ℕ):ℤ)+((((i+100)%100).toNat:ℕ):ℤ)-100=i by omega] at h3
  refine ⟨i,x,y,hx,hy,hv',by rwa [← hv'],?_⟩
  rcases h3 with h3|h3|h3|h3|h3|h3
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h3)))
  · exact .inr (.inr (.inr (.inr h3)))
  have hh := band_ok i x y hx.le hy h3
  rw [← hv',← hu,he] at hh
  have := one_le_pow₀ (show 1 ≤ v by omega) (n:=5)
  omega


def path0 : List ℕ := [
  0,1,1,6,6,54,2,3,3,1,2,3,137,2,3,4,3,1,11,1,6,1,1,1,12,3,1,5,1,7,116,2,2,4,1,
  2,15,4,2,2,1,7,1,1,1,1,1,4,1,1,2,1,1,5,3,1,1,3,1,3,3,3,1,6,2,1,1,1,6,1,
  1,1,4,1,1,2,4,2,1,18,2,11,16,18,1,1,8,1,28,2,1,1,2,8,1,6,2,1,1,1,2,6,1,31,1,
  4,2,5,2,3,3,2,2,9,15,5,2,1,11,2,4,14,12,2,2,1,2,11,1,1,1,1,1,1,1,1,3,1,33,1,
  8,1,1,1,1,2,1,3,3,1,2,1,14,1,1,55,1,1,198,1,1,6,2,2,9,27,16,1,1,6,4,7,2,19,1,
  7,2,2,1,1,6,1,1,1,2,2,78,1,4,2,1,10,2,4,5,2,1,1,521,14,4,1,1,1,10,1,12,3,37,4,
  1,1,1,8,3,1,5,2,16262,1,4,10,12,2,2,1,20,1,1,6,1,1,1,13,1,19,1,5,1,1,1,1,21,18,1,
  1,1,4,1,14,17,11,1,6,6,1,3,1,1,316,1,5,10,1,1,1,2,1,1,1608,2,3,1,2,1,28,3,25,2,15,
  1,5,6,1,1,11,2,4,3,1,41,3,1,4,1,6,2,1,11,1,1,2,1,1,1,38,3,7,1,9,29,1,1,5,1,
  2,1,1,50,2,5,3,1,3,2,3,21,2,1,6,1,1,2,7,1,14,1,4,1,2,10,1,3,6,1,9,7,4,6,1,
  1,7,1,6,1,8,1,1,2,2,2,1,35,1,2,2,5,3,1,1,4,1,1,1,1,10,1,1,2,3,1,7,1,1,39,
  1,1,8,2,19,9,6,1,4,1,2,9,1,2,1,4,2,1,5,6,1,2,1,1,3,2,2,35,522,3,2,1,5,1,1,
  5,7,3,2,2,3,2,69,1,24,2,2,1,4,2,2,12,2,1,4,1,7,2,1,1,10,1,2,1,22,1,1,1,2,9,
  4,1,52,3,1,1,2,1,1,3,1,8,25,1,1,3,15,1,1,3,1,1,8,1,10,2,34,4,1,3,2,1,12,2,1,
  1,3,4,2,104,1,6,1,8,2,2,1,18,11,1,22,4,2,1,1,7,2,2,19,2,3,6,1,1,1,3,4,3,2,2,
  3,167,1,18,4,7,1,2,3,1,4,20,1,5,1,13,1,2,2,7,1,1,1513,1,1,2,2,3,8,8,2,1,65,1,1,
  1,2,7,1,2,1,1,38,1,7,7,1,82,1,2,1,3,1,2,1,12,1,13,1,3,4,5,2,7,2,1,17,14,1,1,
  1,1,9,1,4,1,1,4,1,1,3,1,1,1,13,2,13,1,39,1,1,3,1,1,30,1,5,2,2,1,1,2,4,7,2,
  1,4,6,21,3,1,2,1,19,2,1,1,2,7,3,1,3,11,1,51,2,2,2,1,10,1,13,3,50,4,2,3,1,2,1,
  2,7,2,1,1,2,2,2,4,1,3,1,1,3,11,67,3,1,3,3,1,1,1,3,2,2,17,8,2,2,15,1,1,11,1,
  1,3,1,1825,5,1,6,2,7,1,74,18,2,122,7,1,22,1,7,1,3,1,3,2,2,6,3,1,22,2,1,2,1,48,1,
  1,11,16,2,1,2,3,1,1,15,1,1,1,3,3,1,1,1,7,12,1,3,1,2,1,13,1,4,1,16,1,1,1,1,4,
  1,1,1,9,3,1,1,2,1,2,2,2,2,4,6,4,1,22,4,1,1,1,8,67,1,7,1,2,1,4,6,1,28,10,1,
  1,1,6,1,2,3,3,2,3,1,18,1,1,4,1,7,1,1,3,1,14,2,64,1,1,2,2,1,2,1,6,2,1,43,1,
  1,1,3,1,6,1,4,5,8,2,1,1,3,96,1,55,16,2,3,1,1,2,26,1,3,3,1,8,1,6,1,1,44,1,1,
  26,5,2,4,1,10,4,1,2,1,3,1,2,1,2,1,1,1,1,18,11,1,1,2,1,6,1,1,17,1,3,5,1,24,3,
  6,2,38,1,2,1,4,1,11,1,2,4,1,155,5,8,3,1,1,4,15,1,1,1,2,2,3,2,1,1,1,1,3,1,2,
  11,23,3,1,1,3,2,1,1,219,1,1,1,1,2,1,1,1,2,8,1,47,7,1,4,2,2,2,4,12,1,1,1,1,37,
  11,5,2,2,2,9,2,5,1,9,3,3,1,1,1,1,1,1,13,1,2,2,1,7,1,1,1,1,4,38,1,12,11,1,5,
  3,13,1,1,230,1,1,1,3,2,1,3,1,7,24,1,1,6,1,4,2,1,1,30,5,1,9,1,3,2,2,36,1,1,1,
  2,1,2,19,1,4,2,3,33,1,7,1,1,1,5,1,2,2,2,1,12,7,4,1,1,4,7,4,23,2,2,1,1,44,4,
  1,1,2,1,1,1,1,4,1,6,2,1,491,1,12,3,2,7,1,49,143,3,3,1,1,11,1,1,2,2,1,19,1,2,2,
  2,48,1,2,5,11,69,1,35,4,1,29,1,3,11,1,7,3,2,8,2,4,1,6,519,1,1,4,1,11,8,67,3,1,2,
  10,2,6,1,1,38,3,2,2,2,1,1,2,3,2,5,2,11,16,2,8,6,3,4,4,4,1,1,1,104,7,6,1,1,32,
  56,3,2,1,6,6,1,1,10,1,4,3,6,2,12]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path0_ok : check (10^640) path0 (-6826112) (-22538240) (-23633920) (-3847680) 7182640 3108529 1 1 = true := by decide +kernel

def path1 : List ℕ := [
  0,2,1,1,7,1,2,1,72,21,1,1,3,1,1,3,15,4,1,1,1,2,5,1,2,2,1,2,24,1,1,8,1,2,3,
  31,1,1,2,1,4,2,2,3,2,7,7,17,4,1,12,1,5,4,2,1,8,15,1,6,15,1,1,1,4,2,1,7,1,1,
  13,1,4,2,2,2,1,2,2,48,2,16,1,2,1,5,1,4,1,1,26,1,3,1,2,3,2,2,12,1,2,1,2,2,3,
  7,2,1,1,1,2,3,1,2,1,1,1,7,1,14,2,1,1,25,1,6,1,1,1,3,2,1,1,1,1,2,1,1,1,2,
  4,4,1,3,1,4,4,17,2,2,3,1,3,2,4,25,1,1,1,1,2,1,15,1,4,1,6,3,5,12,1,14,1,1,53,
  1,1,1,107,5,1,3,1,6,1,2,1,2,1,16,593,2,1,3,1,92,1,20,13,1,2,1,1,7,1,1,1,1,17,60,
  6,1,1,6,1,1,7,2,1,1,2,1,12,1,2,1,2,1,14,4,1,1,2,1,2,1,1,53,1,1,1,3,1,2,1,
  1,3,2,1,4,2,3,1,5,2,6,1,141,3,3,2,6,2,1,2,1,1,3,7,1,5,3,3,1,1,7,1,3,2,4,
  15,1,2,6,3,1,3,40,10,1,2,4,146,1,10,1,9,1,3,1,1,2,3,1,3,1,2,2,5,3,4,2,2,1,1,
  36,1,9,2,1,4,3,1,87,1,10,1,2,3,29,1,29,3,1,4,41,1,1,3,9,22,1,5,1,169,1,16,1,8,1,
  39,1,20,1,7,1,5,1,13,1,1,7,1,10,1,1,6,1,1,3,1,11,1,3,9,5,9,9,3,4,1,2,2,9,1,
  31,3,1,2,2,1,3,1,3,2,1,2,157,1,11,1,3,20,1,2,1,1,7,2,2,1,10,1,1,1,2,1,1,18,9,
  4,1,1,1,6,1,1,1,8,2,2,8,2,3,1,1,2,1,3,2,4,2,1,13,2,1,24,4,1,1,21,1,3,2,129,
  1,4,1,3,1,1,59,3,1,1,2,1,5,1,2,2,7,1,1,1,5,1,4,1,1,1,2,10,1,4,9,9,1,1,7,
  2,1,1,17,1,15,40,15,1,1,1,1,21,1,1,8,1,4,5,3,1,1,1,8,1,3,7,1,2,4,3,3,4,1,2,
  1,2,6,1,1,1,2,11,9,1,34,4,7,23,2,3,11,11,5,2,4,6,1,3,1,8,2,13,1,2,1,2,15,2,2,
  1,1,5,1,1,1,1,2,1,3,10,2,2,1,3,1,5,2,2,1,26,1,8,9,10,11,29,6,6,1,1,3,2,2,4,
  1,6,1,1,12,1,1,28,5,3,1,6,2,1,5,2,34,1,2,2,1,1,54,2,1,1,5,1,13,3,3,2,20,2,1,
  1,1,8,23,6,6,1,1,2,1,1,1,2,13,1,1,4,1,23,1,10,2,1,4,39,9,2,1,14,1,2,1,19,3,1,
  1,1,1,6,1,1,3,3,2,1,1,9,1,18,1,2,2,1,1,1,1,2,5,2,7,1,1,33,1,6,1,8,2,17344,3,
  2,2,25,2,3,7,1,11,1,1,1,8,1,1,8,11,1,13,1,1,16,16,2,1,3,2,1,1,1,1,1,3,1,1,1,
  10,3,2,2,6,3,1,3,8,1,39,5,2,3,4,1,1,1,1,1,20,6,1,1,6,5,1,104,19,4,1,3,1,2,1,
  40,3,1,1,1,8,1,1,1,1,2,1,9,2,211,1,4,1,1,10,2,1,1,10,8,111,1,3,2,4,1,9,1,2,3,
  2,2,3,1,9,7,1,2,1,5,3,2,1,1,2,1,1,4,1,1,8,1,2,1,7,1,1,5,2,2,5,1,1,4,1,
  1,3,1,2,5,1,4,2,1,9,1,1,7,3,1,7,1,91,2,1,1,1,1,11,1,3,3,1,1,11,1,1,1,3,1,
  1,1,14,17,1,8,1,1,2,12,6,1,4,2,2,5,1,3,7,2,4,1,16,4,8,1,2,2,1,8,1,4,5,2,1,
  1,534,2,1,3,3,12,1,1,1,1,8,2,2,2,1,1,1,2,1,1,52,1,6,7,2,3,3,1,1,1,1,1,14,1,
  2,1,1,1,1,1,2,1,5,1,2,1,13,1,21,1,7,3,1,17,5,116,1,2,1,1,2,1,2,1,9,4,1,6,4,
  1,1,38,1,2,11,4,3,1,2,2,1,3,1,1,4,1,1,2,5,1,1,4,4,1,2,2,3,2,2,11,4,1,3,1,
  5,2,3,1,6,47,1,17,2,1,2,1,9,3,7,2,1,1,9,2,14,2,3,4,7,1,2,22,1,269,1,160,1,6,1,
  2,1,149,1,2,1,2,5,1,2,2,1,1,4,2,1,4,12,2,1,2,1,1,5,4,1,11,3,1,1,8,1,1,6,3,
  2,1,4,2,1,11,11,4,1,6,9,2,1,2,7,31,2,4,3,3,2,1,6,1,4,4,5,1,26,1,11,3,4,4,1,
  5,4,3,2,1,1,1,13,1,1,3,29,1,7,16,4,127,5,1,10,3,29,1,2,6,3,2,8,1,8,2,1,3,47,1,
  23,1,1,2,4,1,1,2,1,1,3,6,2,1,1,1,1,2,3,9,1,1,1,1,1,1,3,12,26,1,1,8,2,1,1,
  1,1,4,1,13,2,1,9,3,4,1,2,2,2,7,1,1,11,1,1,8,2,2,2,1,4,2,1,2,2,4,3,6,5,1,
  1,105,1,12,1,26,1,1,6,1,9,2,4,30,1,11,2,1,13,1,15,1,45,1,2,6,1,4,1,1,2,19,10,2,1,
  1,2,1,1,596,2,5,1,1,1,31]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path1_ok : check (10^640) path1 1663360 5850880 6957440 2422560 (-941780) (-594419) 1 1 = true := by decide +kernel

def path2 : List ℕ := [
  15,17,1,44,2,1,1,1,6,1,3,1,6,1,1,4,1,12,1,5,4,5,11,3,1,1,5,4,1,3,1,2,23,1,41,
  1,21,1,3,1,2,4,1,16,6,1,2,2,1,1,231,5,1,3,3,1,1,2,1,44,4,4,1,3,2,2,3,3,7,4,
  1,2,3,1,2,5,3,1,1,2,1,6,12,1,1,2,1,1,2,8,17,2,1,1,2,2,2,1,22,9,2,3,5,1,30,
  2,1,4,1,1,2,1,6,1,3,1,1,1,7,1,21,1,4,1,2,5,1,2,2,3,1,3,4,2,1,4,6,4,1,1,
  22,2,2,4,2,1,1,1,1,5,2,7,2,5,5,3,1,1,3,21,1,1,1,2,4,1,3,4,1,1,2,4,1,1,1,
  1,1,2,81,1,2,1,1,188,2,10,3,1,92,2,1,5,1,2,3,2,2,1,1,1,1,1,1,3,2,2,3,130,1,2,
  5,1,3,5,2,1,1,1,16,1,2,3,1,1,6,1,2,3,7,2,1,2,1,9,3,15,2,3,1,1,2,2,2,1,1,
  5,1,1,2,1,3,1,6,1,49,3,3,1,3,5,4,5,1,3,4,15,1,1,1,2,1,3,121,1,1,1,1,8,1,1,
  1,3,1,1,1,1,1,3,1,1,1,2,1,7,7,2,1,8,7,1,9,1,6,5,2,5,1,2,108,2,11,4,2,1,4,
  2,12,10,1,1,5,1,5,1,1,1,5,4,1,6,2,1,137,1,2,8,1,24,1,1,1,1,25,1,1,1,63,3,1,1,
  1,2,1,2,1,1,2,1,6,1,1,3,3,1,2,6,1,3,15,1,2,1,10,1,1,1,2,7,1,1,1,1,2,1,2,
  2,1,1,26,1,3,1,5,2,2,1,75,1,2,8,2,1,1,2,1,15,1,1,9,1,1,2,5,34,1,6,1,2,1,3,
  1,2,2,1,4,2,19,4,1,6,4,2,2,2,1,6,7,1,1,3,8,1,2,1,7,1,2,2,4,1,1,5,2,1,14,
  1,3,2,8,1,1,50,1,1,1,1,3,1,1,3,1,2,7,5,2,1,2,4,12,2,1,1,1,2,3,1,10,2,1,1,
  3,63,1,4,1,8,2,2,137,1,1,2,7,1,1,1,7,7,1,1,5,3,11,1,1,3,2,1,3,7,2,12,1,1,1,
  1,2,1,1,1,3,2,19,28729,1,1,3,1,33,1,5,4,2,1,3,2,5,2,1,63,1,8,1,1,2,14,3,3,1,19,
  1,1,2,11,1,2,1,2,1,2,1,6,1,1,21,4,1,3,1,5,1,1,2,1,6,4,1,12,3,1,3,1,2,1,1,
  2,1,1,14,6,1,1,8,1,1,3,8,3,10,1,1,3,1,1,13,1,12,1,1,1,13,6,15,1,140,1,2,22,1,11,
  10,4,1,6,5,6,1,4,1,2,1,2,1,5,3,1,80,1,1,1,2,1,1,2,1,1,1,3,3,11,2,4,1,2,1,
  1,23,1,5,1,1,3,26,1,2,1,1,1,1,2,3,2,2,1,7,1,1,1,1,4,45,4,2,6,1,1,1,1,8,1,
  1,1,6,8,17,3,4,1,2,32,1,5,1,1,2,1,1,3,1,3,2,1,7,1,6,36,3,8,1,1,2,3,4,8,3,
  1,1,7,4,1,1,1,1,1,8,7,52,1,2,6,4,76,1,112,1,8,1,1,1,1,26,23,34,1,1,3,7,3,4,1,
  1,1,23,4,1,291,1,5,6,10,11,1,1,1,3,1,2,1,21,1,9,1,1,1,1,5,2,2,2,4,1,2,3,3,2,
  1,3,2,1,3,3,10,2,2,16,1,1,1,6,1,23,1,1,2,3,2,1,4,9,2,1,1,1,12,1,7,1,1,2,2,
  10,1,4,8,6,8,1,1,1,3,1,1,1,3,1,1,3,1,5,4,1,2,8,1366,1,2,5,2,1,4,3,21,6,8,1,
  2,1,2,2,1,3,1,13,2,2,4,1,2,1,2,1,215,2,1,2,1,5,1,6,1,47,2,1,2,11,1,1,32,2,4,
  14,1,1,2,1,3,1,1,1,6,1,16,4,21,2,15,1,21,5,1,9,2,3,3,3,1,1,42,1,31,3,1,1,4,2,
  17,1,3,2,1,17,19,2,2,1,1,2,1,3,1,3,74,1,1,3,4,1,1,3,30,3,1,1,2,1,1,14,1,4,2,
  1,5,2,1,17,1,16,1,62,1,5,1,25,3,4,1,1,1,2,1,64,1,2,1,1,470,1,4,1,7,1,1,1,3,2,
  1,1,1,2,1,3,3,2,2,6,2,1,1,1,15,42,1,1,2,1,1,1,8,2,11,1,4,1,1,1,1,1,6,21,1,
  2,4,1,2,1,3,1,2,4,3,2,1,1,3,1,4,1,2,4,4,1,1,1,428,11,1,10,1,4,6,2,2,5,9,1,
  1,1,3,1,2,2,2,10,2,1,1,2,21,2,4,1,2,6,2,12,1,15,1,4,16,1,2,3,9,2,1,2,12,290,15,
  1,5,1,33,3,3,1,3,63,1,2,1,2,1,81,1,4,11,1,14,12,1,4,3,1,1,14,1,12,9,17,1,1,1,2,
  5,1,1,1,46,5,1,6,91,6,4,1,256,5,1,12,7,2,1,1,2,1,8,1,3,6,1,162,1,2,3,1,4,3,1,
  1,1,1,1,2,4,1,8,1,2,1,12,2,3,3,1,2,1,7,2,5,1,1,3,1,1,2,5,1,38,6,1,7,1,6,
  19,7,1,1,1,1,10,2,4,2,1,36,41,1,4,1,10,2,2,3,5,1,4,1,1,4,7,15,25,2,2,1,94,1,1,
  1,6,2,1,6,1,6,1,1,5,1,1,2,2,32,1,43,3,3,4,1,22,1,19]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path2_ok : check (10^640) path2 (-131712) 1442560 7306880 11929120 8365140 2168629 1 1 = true := by decide +kernel

def path3 : List ℕ := [
  0,3,2,1,2,1,2,8,2,1,39,2,1,4,1,13,1,11,1,1,5,2,1,8,22,1,2,11,1,1,2,1,2,14,2,
  62,4,1,1,1,13,1,3,4,1,8,10,1,1,1,1,4,15,6,191,1,2,3,3,3,1,6,1,2,3,1,5,1,5,5,
  1,1,2,1,1,1,8,1,15,2,6,1,1,3,9,4,1,1,1,5,6,2,1,2,105,1,6,1,1,6,5,2,4,2,7,
  2,2,2,5,3,1,1,3,7,5,1,1,2,36,10,3,8,1,1,2,4,3,18,2,1,2,2,2,2,9,1,1,1,1,29,
  1,1,17,2,1,2,1,26,3,4,1,10,6,1,1,2,2,1,2,1,1,2,11,1,3,1,3,1,10,2,1,2,1,1,1,
  2,3,1,5,1,34,1,23,3,1,1,1,2,1,1,2,15,4,16,4,13,1,1,2,1,3,23,2,1,1,2,3,7,1,5,
  2,1,5,1,4,7,1,2,1,1,1,2,2,19,22,1,2,6,8,1,8,5,1,1,1,2,1,1,1,1,2,1,2,1,1,
  6,1,2,2,34,1,26,1,25,10,5,1,1,2,10,2,1,1,11,2,3,5,4,3,5,1,12,1,123,1,14,2,1,1,2,
  2,52,2,11,2,1,4,3,4,1,2,1,1,6,2,3,1,3,1,8,1,1,101,1,2,1,1,2,1,1,1,1,2,1,1,
  1,21,1,2,1,1,1,4,3,53,1,1,1,36,2,1,22,3,1,1,2,1,4,1,2,1,1,1,2,2,2,18,2,2,8,
  1,3,1,73,1,1,1,3,6,1,3,1,1,2,2,2,1,214,4,1,2,3,5,2,3,1,7,1,1,3,1,1,1,6,1,
  1,4,6,1,23,3,7,1,2,2,1,6,3,3,3,1,2,1,1,2,1,1,46,11,2,23,2,4,2,7,3,1,1,13,1,
  1,1,5,1,1,27,1,3,1,17,541,1,1,1,1,2,4,2,9,1,3,1,32,1,15,1,22,1,6,3,14,1,2,10,1,
  3,2,1,2,151,1,1,2,3,17,1,2,4,2,11,1,30,6,1,11,2,3,2,8,2,1,2,3,3,3,1,8,9,1,3,
  3,3,5,2,1,8,1,1,191,1,1,10,1,3,13,2,5,1,2,11,7,1,1,5,1,2,3,2,1,4,5,31,8,1,18,
  1,2,6,1,156,1,1,1,1,3,1,1,1,1,12,1,10,1,11,2,1,49,1,1,2,1,20,3,1,1,2,5,3,1,4,
  3,2,3,1,1,1,1,11,2,8,3,1,1,3,1,1,1,4,1,2,3,2,2,8,15,3,2,1,1,5,2,1,15,1,1,
  13,8,1,2,2,31,2,4,16,3,19,438,2,2,10,16,40,3,1,1,4,1,6,1,3,1,4,2,44,1,1,5,1,1,2,
  1,12,5,1,1,6,1,2,1,3,7,3,1,1,21,1,8,1,8,1,1,1,2,1,1,1,7,1,5,1,1,1,1,7,1,
  6,3,9,4,3,11,1,1,4,2,21,9,1,18,1,2,1,1,5,16,1,1,2,9,1,12,1,1,1,2,7,1,348,1,1,
  1,2,106,13,14,1,6,9,2,14,10,1,11,2,3,6,3,5,7,1,2,1,8,1,9,1,30,1,3,4,1,189,1,2,1,
  2,1,6,2,1,1,1,1,1,2,5,1,1,1,1,27,12,1,6,1,1,4,1,1,1,1,1,1,2,1,2,2,1,8,1,
  1,5,1,1,6,4,3,1,22,105,1,2,3,2,2,1,7,1,22,1,211,1,1,4,3,108,1,40,1,29,1,1,3,1,6,
  2,1,3,3,1,1,1,4,3,5,2,4,1,1,1,1,2,2,51,1,1,1,7,1,6,1,1,1,1,128,3,4,1,3,1,
  4,1,1,1,2,1,3,1,1,6,2,1,1,2,1,3,1,119,1,78,1,25,1,75,4,18,1,3,1,9,4,1,3,2,9,
  1,2,1,4,7,3,2,1,1,2,1,1208,2,15,1,332,4,1,9,7,2,3,1,2,1,1,1,9,1,4,1,3,1,1,2,
  122,1,3,3,1,5,61,1,2,5,2,4,2,1,6,16,2,3,14,1,1,8,1,4,4,2,3,1,1,1,2,29,1,2,2,
  1,1,4,3,4,1,1,1,4,7,1,3,1,1,156,1,6,5,8,1,1,1,14,5,1,14,5,54,10,1,4,1,1,132,10,
  5,5,3,2,3,3,5,1,1,5,49,1,4,4,3,1,1,2,2,6,1,2,11,1,2,2,1,1,13,1,5,18,2,10,3,
  21,1,6,1,4,1,4,3,1,2,1,1,4,1,7,3,1,1,1,9,1,1,21,4,5,2,1,1,25,1,3,6,4,8,23,
  2,1,9,1,5,4,1,3,1,30,1,2,3,1,6,5,1,3,3,1,2,5,7,2,1,3,1,3,1,5,5,1,14,3,1,
  4,1,1,101,1,2,1,1,2,1,10,1,11,1,1,1,1,2,2,2,10,16,1,1,5,3,3,106,4,2,4,5,19,1,2,
  1,4,1,2,1,39,4,14,2,1,4,1,3,2,1,15,1,1,2,3,6,2,3,4,1,1,4,1,9,3,1,11,1,1,13,
  2,1,1,1,1,2,1,1,1,1,7,9,1,7,1,2,3,3,1,6,1,2,1,1,1,5,1,4,1,8,4,13,2,1,2,
  1,1,5,1,2,38,1,2,1,1,1,2,1,5,1,2,1,1,1,1,9,2,1,1,1,1,4,1,13,3,1,4,1,9,3,
  33,1,47,1,1,1,4,4,5,1,2,3,9,1,5,1,13,2,3,3,6,6,3,2,2,1,2,1,1,2,8,1,6,14,2,
  6,5,3]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path3_ok : check (10^640) path3 5913679 22952400 31362560 15436800 (-974080) (-2087040) 1 1 = true := by decide +kernel

def path4 : List ℕ := [
  0,3,1,96,12,1,2,3,2,3,6,20,1,22,1,1,1,6,3,3,1,1,4,2,70,6,1,1,6,3,5,1,25,1,1,
  14,6,1,1,1,1,5,42,2,1,3,5,6,3,1,5,5,1,2,3,1,2,1,2,2,2,2,1,2,3,2,3,1,1,1,
  1,7,1,3,3,2,1,1,2,4,35,1,8,1,1,1,17,15,6,2,88,3,25,1,8,1,9,1,2,11,1,1,3,1,3,
  1,1,7,1,11,3,1,1,9,9,1,13,8,1,40,2,2,1,2,1,8,1,4,2,1,1,5,4,6,2,1,1,1,1,1,
  17,4,8,27,1,1,2,1,5,4,6,3,2,105,1,1,1,6,1,1,1,788,4,8,1,3,3,1,1,7,2,20,18,42,3,
  10,8,3,1,2,3,2,1,7,4,1,1,1,2,1,1,2,2,1,1,2,2,4,61,6,1,1,1,9,1,6,1,1,1,3,
  1,125,3,2,2,10,6,1,3,10,3,1,1,3,8,6,12,3,1,1,1,9,1,1,2,1,2,3,2,3,8,6,9,1,3,
  1,2,9,3,64,3,1,1,1,5,2,14,1,1,1,3,1,2,1,13,1,17,1,3,1,3,3,1,3,20,1,1,2,29,1,
  2,6,1,3,1,14,1,4,1,1,1,6,4,114,1,5,2,1,8,5,4,1,1,4,1,1,2,14,2,9,1,7,9,2,1,
  4,1,36,2,20,20,1,2,21,1,84,2,2,1,1,1,2,23,1,14,1,1,5,1,80,3,1,37,1,6,2,1,1,7,28,
  1,5,5,1,10,12,6,5,10,2,2,2,3,3,3,1,1,1,1,1,2,116,135,1,1,1,5,2,1,1,1,4,1,14,8,
  1,3,4,1,1,1,6,1,2,3,1,4,2,2,2,1,2,1,5,1,10,2,1,1,1,2,3,11403,1,401,163,3,2,3,1,
  4,7,1,4,8,1,1,15,1,2,7,6,2,1,2,3,131,1,9,1,5,1,1,20,1,1,5,2,1,1,2,1,1,1,2,
  1,6,14,1,1,5,2,3,3,2,1,17,3,1,7,8,8,1,3,1,1,3,32,11,1,3,16,30,1,1,5,2,1,2,2,
  1,4,1,8,2,1,2,2,2,1,1,1,3,5,2,1,21,2,6,5,6,1,1,18,1,8,1,6,3,1,5,2,1,5,7,
  6,17,3,1,1,1,5,2,1,9,4,1,3,1,4,7,1,5,1,35,1,2,1,3,2,28,1,2,1,1,4,1,5,2,1,
  1,80,10,1,4,1,2,2,1,8,2,3,5,1,3,1,1,13,103,1,86,1,4,18,1,1,7,1,1,3,3,2,1,1,8,
  1,1,2,1,7,1,18,1,1,1,1,1,2,1,5,1,1,1,1,7,1,2,4,1,1,2,5,1,4,1,2,3,1,4,4,
  2,3,2,1,2,2,1,1,5,6,3,5,1,18,1,5,5,8,1,9,16,5,1,1,6,3,1,4,2,2,1,16,1,2,6,
  1,434,1,2,1,14,8,2,1,2,3,27,1,2,4,1,4,1,2,3,10,1,1,1,1,1,5,1,1,1,1,1,1,9,1,
  29,11,1,4,1,1,1,1,2,5,2,3,1,6,2,53,4,25,42,1,1,1,1,6,2,3,4,2,8,1,6,2,2,1,10,
  1,15,3,2,3,2,4,9,3,7,1,1,8,4,1,13,1,1,1,2,1,1,15,1,37,9,2,1,1,1,1,80,5,8,1,
  13,3,1,2,7,3,2,2,1,2,42,1,1,2,1,2,8,1,49,1,1,1,2,2,2,13,1,1,15,1,5,1,1,2,4,
  2,6,7,1,1,4,4,1,19,1,6,2,2,2,15,1,3,7,5,4,1,1,2,1,1,4,1,254,1,1,1,4,1,3,1,
  1,1,2,1,2,5,1,1,3,5,1,1,1,2,1,11,1,3,1,1,1,7,18,1,8,1,1,3,1,110,1,1,2,10,1,
  3,1,2,1,1,2,7,1,8,1,37,2,1,1,1,5,3,20,1,1,1,1,7,1,3,1,1,2,1,1,7,1,3,7,1,
  1,2,10,2,1,46,9,1,32,1,4,118,2,2,2,2,1,1,1,6,1,4,3,4,4,1,3,3,9,1,10,8,1,1,8,
  2,1,2,3,1,3,16,4,4,152,3,2,11,6,1,23,3,17,1,1,1,12,10,6,1,1,1,32,19,1,7,2,4,2,1,
  8,1,5,4,2,6,3,2,18,7,13,1,1,1,4,1,30,1,1,3,1,1,3,3,5,1,1,6,5,2,1,4,27,1,1,
  26,1,1,6,11,3,1,2,1,4,1,3,1,5,1,2,5,6,2,69,3,10,2,1,1,6,52,4,5,1,1,2,1,1,5,
  4,1,1,10,3,3,1,3,1,2,2,2,1,3,9,26,1,1,6,1,1,1,2,1,1,1,1,72,1,2,2,5,1,5,3,
  1,3,6,2,35,1,258,1,10,3,6,1,5,40,8,17,17,2,1,3,1,2,16,1,4,2,6,3,13,10,1,350,1,2,29,
  1,4,1,31,1,31,2,1,8,1,7,1,27,1,2,5,3,1,3,12,6,1,6,3,1,1,1,2,119,1,11,1,1,8,2,
  1,11,3,1,16,1,4,1,6,1,1,2,5,1,1,1,1,11,2,1,3,2,1,1,1,1,9,1,1,1,2,1,99,38,1,
  9,4,3,1,1,2,1,1,6,1,1,4,63,1,8,1,1,1,10,1,2,4,13,2,4,1,1,3,1,13,1,11,1,2,1,
  4,3,1,1,4]

set_option maxRecDepth 52000 in
set_option maxHeartbeats 24000000 in
lemma path4_ok : check (10^640) path4 (-2130655445408) (-7995253454160) (-10666124380240) (-5333397079080) 3842398070 535713105663 1 1 = true := by decide +kernel



lemma start {a b c d e f x y : ℤ} {ks : List ℕ}
    (h : check (10^640) ks a b c d e f 1 1=true) (ha : 2 ≤ |a|)
    (hx : 0 < x) (hy : 0 ≤ y) (he : |form a b c d e f x y|=1) : 10^640 < x+y := by
  by_cases h0 : y=0
  · subst y
    simp [form] at he
    have hh := mul_le_mul ha (one_le_pow₀ (show 1 ≤ x by omega) (n:=5))
      (by decide : (0:ℤ) ≤ 1) (abs_nonneg _)
    rw [← abs_of_pos hx,he] at hh
    omega
  have := check_sound h (by decide) (by decide) hx (by omega : 0 < y) he
  rwa [one_mul,one_mul] at this

set_option maxHeartbeats 1100000 in
theorem positive_denominator (u v : ℤ) (hv : 0<v) (he : |binary u v|=1) :
    10^640 < v := by
  obtain ⟨i,x,y,hx,hy,hv',hu,hi⟩ := chart u v hv he
  rw [hv']
  rw [hv',hu] at he
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · apply start path0_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  · apply start path1_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  · apply start path2_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  · apply start path3_ok (by decide) hx hy
    refine Eq.trans (congrArg abs ?_) he
    unfold form binary
    ring
  apply start path4_ok (by decide) hx hy
  refine Eq.trans (congrArg abs ?_) he
  unfold form binary
  ring

theorem denominator (u v : ℤ) (he : binary u v=1) (hv : |v| ≤ 10^640) : v=0 := by
  rcases lt_trichotomy 0 v with h|h|h
  · rw [abs_of_pos h] at hv
    exact (hv.not_gt (positive_denominator u v h (by rw [he,abs_one]))).elim
  · exact h.symm
  rw [abs_of_neg h] at hv
  have hn : binary (-u) (-v)= -(binary u v) := by unfold binary;ring
  exact (hv.not_gt (positive_denominator (-u) (-v) (by omega) (by rw [hn,abs_neg,he,abs_one]))).elim

end QuinticCones


namespace Fifth

/-- Exact solution of the integral quintic. -/
theorem complete (u v : ℤ) : binary u v=1 ↔ u=1 ∧ v=0 := by
  constructor
  · intro h
    have hv : v=0 := by
      rcases le_or_gt |v| (10^640) with hs|hl
      · exact QuinticCones.denominator u v h hs
      obtain ⟨r,hr⟩ := roots_exist
      exact (large hr u v h hl).elim
    subst v
    have hu : u^5=1 := by simpa [binary] using h
    exact ⟨(show Odd (5:ℕ) by decide).pow_injective (by simpa using hu),rfl⟩
  rintro ⟨rfl,rfl⟩
  decide

end Fifth


end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1.H2 := by
  intro x y h
  exact ((TwoLogs.Fifth.complete x y).mp h).2
