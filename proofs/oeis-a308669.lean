import OMAStatements.S_oeis_a308669
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # An elementary uniform bound for gaps between residues coprime to a modulus -/
namespace Conjectures.CoprimeGaps
open Finset
noncomputable section

def mark (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

def block (s t l : ℕ) : ℝ := ∑ i∈range l,mark ((t+i+1).Coprime s)

def rad (T : Finset ℕ) : ℕ := ∏ p∈T,p

lemma prime_prod_test {S T : Finset ℕ} (hs : ∀ p∈S,Nat.Prime p) (ht : T ⊆ S)
    (n : ℕ) (hn : n≠0) : rad T ∣ n ↔ ∀ p∈T,p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro h
    have inc : T⊆n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨hs p (ht hp),h p hp,hn⟩
    exact (prod_dvd_prod_of_subset _ _ _ inc).trans n.prod_primeFactors_dvd

lemma indicator (s n : ℕ) (hs : s≠0) (hn : n≠0) :
    mark (n.Coprime s)=∑ T∈s.primeFactors.powerset,(-1:ℝ)^T.card * mark (rad T ∣ n) := by
  classical
  have e : mark (n.Coprime s)=∏ p∈s.primeFactors,(1 + - mark (p∣n)) := by
    by_cases h : n.Coprime s
    · have each (p : ℕ) (hp : p∈s.primeFactors) : ¬p∣n := fun hd =>
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,hd,Nat.dvd_of_mem_primeFactors hp⟩ h
      simp [mark,h,prod_congr rfl (fun p hp => by rw [if_neg (each p hp)];ring : ∀ p∈s.primeFactors,(1+ -(if p∣n then (1:ℝ) else 0))=1)]
    · obtain ⟨p,hp,hd,hsd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      rw [mark,if_neg h,eq_comm]
      apply prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hsd,hs⟩)
      simp [mark,hd]
  rw [e,prod_one_add]
  apply sum_congr rfl
  intro T hT
  have test := prime_prod_test (S:=s.primeFactors) (fun _ => Nat.prime_of_mem_primeFactors)
    (mem_powerset.mp hT) n hn
  rw [prod_neg]
  by_cases d : rad T ∣ n
  · rw [show (∏ p∈T,mark (p∣n))=1 from prod_eq_one (fun p hp => by simp [mark,(test.mp d) p hp])]
    simp [mark,d]
  · obtain ⟨p,hp,nd⟩ : ∃ p∈T,¬p∣n := by simpa using not_forall.mp (fun h => d (test.mpr h))
    rw [prod_eq_zero hp (by simp [mark,nd])]
    simp [mark,d]

lemma multiples_prefix (d n : ℕ) : (∑ i∈range n,mark (d∣i+1))=(n/d:ℕ) := by
  rw [← Nat.card_multiples n d]
  simp [mark,Finset.sum_boole]

lemma multiples_block (d t l : ℕ) :
    (∑ i∈range l,mark (d∣t+i+1))=((t+l)/d:ℕ)-((t/d:ℕ):ℝ) := by
  have e := multiples_prefix d (t+l)
  rw [sum_range_add,multiples_prefix] at e
  linarith

lemma floor_error (d n : ℕ) (hd : 0<d) :
    0≤(n:ℝ)/d-(n/d:ℕ) ∧ (n:ℝ)/d-(n/d:ℕ)<1 := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · exact sub_nonneg.mpr Nat.cast_div_le
  · apply sub_lt_iff_lt_add.mpr
    rw [div_lt_iff₀ dp]
    rw [mul_comm,add_comm (1:ℝ)];exact_mod_cast (Nat.lt_mul_div_succ n hd)

def density (s : ℕ) : ℝ := ∏ p∈s.primeFactors,(1+ -(1/(p:ℝ)))

lemma density_expand (s : ℕ) :
    density s=∑ T∈s.primeFactors.powerset,(-1:ℝ)^T.card/(rad T:ℝ) := by
  rw [density,prod_one_add]
  apply sum_congr rfl
  intro T _
  simp [prod_neg,rad,prod_div_distrib,div_eq_mul_inv]

lemma block_error (s t l : ℕ) (hs : 0<s) :
    |block s t l-(l:ℝ)*density s| ≤ (2:ℝ)^s.primeFactors.card := by
  unfold block
  simp_rw [indicator s _ hs.ne' (Nat.succ_ne_zero _)]
  rw [sum_comm,density_expand,mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ T∈s.primeFactors.powerset, |(∑ i∈range l,(-1:ℝ)^T.card*mark (rad T ∣ t+i+1))-
          l*((-1:ℝ)^T.card/(rad T:ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T∈s.primeFactors.powerset,(1:ℝ) := by
      apply sum_le_sum
      intro T hT
      have hd : 0<rad T := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_powerset.mp hT hp)).pos
      have h₁ := floor_error (rad T) (t+l) hd
      have h₂ := floor_error (rad T) t hd
      rw [←mul_sum,multiples_block,show (l:ℝ)*((-1:ℝ)^T.card/(rad T:ℝ))=(-1:ℝ)^T.card*(l/(rad T:ℝ)) by ring,
        ←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      push_cast at h₁
      rw [add_div] at h₁
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by simp

def window (s : ℕ) := 2*4^s.primeFactors.card

lemma density_lower (s : ℕ) : 1 ≤ (2:ℝ)^s.primeFactors.card*density s := by
  rw [density,←prod_const (s:=s.primeFactors),←prod_mul_distrib]
  apply Finset.one_le_prod
  intro p hp
  have he : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have e : 1/(p:ℝ)≤1/2 := by gcongr <;> norm_num
  linarith

lemma window_hit (s t : ℕ) (hs : 0<s) :
    ∃ x, t<x ∧ x≤t+window s ∧ x.Coprime s := by
  have h := (abs_le.mp (block_error s t (window s) hs)).1
  have d := density_lower s
  have p : (1:ℝ)≤2^s.primeFactors.card := one_le_pow₀ (by norm_num)
  have w : (window s:ℝ)=2*(2:ℝ)^s.primeFactors.card*2^s.primeFactors.card := by
    unfold window;push_cast;rw [show (4:ℝ)=2*2 by norm_num,mul_pow];ring
  rw [w] at h
  have positive : 0<block s t (window s) := by
    nlinarith [mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ)≤2^s.primeFactors.card)]
  by_contra! bad
  have z : block s t (window s)=0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    have e := bad (t+i+1) (by omega) (by omega)
    simp [mark,e]
  linarith

lemma omega_bound (s : ℕ) (hs : 0<s) : 16^s.primeFactors.card ≤ 16^6*s := by
  let P := s.primeFactors
  have hsmall : (P.filter (·<16)).card ≤ 6 := by
    have h : P.filter (·<16) ⊆ (range 16).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr hl,Nat.prime_of_mem_primeFactors hp⟩
    exact (card_le_card h).trans (by decide)
  have hf (p : ℕ) (hp : p∈P) : 16≤(if p<16 then 16 else 1)*p := by
    have h := (Nat.prime_of_mem_primeFactors hp).two_le
    split <;> omega
  calc
    _ = ∏ _p∈P,16 := by simp [P]
    _ ≤ ∏ p∈P,(if p<16 then 16 else 1)*p := prod_le_prod' hf
    _ = 16^(P.filter (·<16)).card * ∏ p∈P,p := by
      rw [prod_mul_distrib,prod_ite];simp
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsmall)
      (Nat.le_of_dvd hs s.prod_primeFactors_dvd)

lemma window_sq (s : ℕ) (hs : 0<s) : (3*window s)^2≤(36*16^6)*s := by
  have e : (3*window s)^2=36*16^s.primeFactors.card := by
    unfold window;rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm _ 2,pow_mul];ring
  rw [e,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (omega_bound s hs)

export OMA.S_oeis_a308669 (next step state term)

lemma next_spec (p s : ℕ) (hs : 0<s) :
    p<next p s ∧ next p s≤p+window s := by
  obtain ⟨x,hx,hb,hd⟩ := window_hit s p hs
  have h := Nat.sInf_mem (s:={x : ℕ | p<x ∧ x.Coprime s}) ⟨x,hx,hd⟩
  exact ⟨h.1,(Nat.sInf_le (s:={x : ℕ | p<x ∧ x.Coprime s}) ⟨hx,hd⟩).trans hb⟩

lemma step_bounds (p s : ℕ) (hs : 0<s) :
    2*p≤(step (p,s)).1 ∧ (step (p,s)).1≤2*p+3*window s := by
  have h := next_spec p s hs
  have h' := next_spec (next p s) s hs
  change _≤next p s+next (next p s) s ∧ next p s+next (next p s) s≤_
  omega

lemma state_bounds (i : ℕ) :
    0<(state 3 i).2 ∧ (state 3 i).2 ≤ 2*(state 3 i).1 := by
  induction i with
  | zero => norm_num [state]
  | succ i ih =>
    rcases h : state 3 i with ⟨p,s⟩
    rw [h] at ih
    have b := (step_bounds p s ih.1).1
    rw [state,h]
    change 0<s+(step (p,s)).1 ∧ s+(step (p,s)).1≤2*(step (p,s)).1
    dsimp only at ih;omega

lemma increment (i : ℕ) :
    let a := (state 3 i).1
    let b := (state 3 (i+1)).1
    2*a≤b ∧ (b-2*a)^2 ≤ (72*16^6)*a := by
  obtain ⟨ps,sp⟩ := state_bounds i
  obtain ⟨lo,hi⟩ := step_bounds (state 3 i).1 (state 3 i).2 ps
  have w := window_sq (state 3 i).2 ps
  rw [state]
  dsimp only
  rw [Prod.mk.eta] at lo hi
  refine ⟨lo,?_⟩
  calc
    _ ≤ (3*window (state 3 i).2)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by nlinarith


-- Only a successful bounded search needs to agree with the infimum.
def seek (s p : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k+1 => if (p+1).Coprime s then some (p+1) else seek s (p+1) k

lemma seek_sound {s p k x : ℕ} (e : seek s p k = some x) : next p s = x := by
  induction k generalizing p with
  | zero => simp [seek] at e
  | succ k ih =>
    rw [seek] at e
    split at e
    · obtain rfl := Option.some.inj e
      have h : p+1 ∈ {y : ℕ | p<y ∧ y.Coprime s} := ⟨by omega,by assumption⟩
      exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem (s := {y : ℕ | p<y ∧ y.Coprime s}) ⟨_,h⟩).1
    · rw [← ih e]
      unfold next
      congr 1
      ext y
      simp only [Set.mem_setOf_eq]
      grind

def run : ℕ → Option (ℕ×ℕ)
  | 0 => some (3,4)
  | i+1 => (run i).bind fun v =>
      (seek v.2 v.1 10).bind fun x => (seek v.2 x 10).map fun y => (x+y,v.2+(x+y))

lemma sound {i : ℕ} {v : ℕ×ℕ} (e : run i = some v) : state 3 i = v := by
  induction i generalizing v with
  | zero => simpa [run,state] using e
  | succ i ih =>
    rw [run] at e
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [state,ih hu]
    simp only [step,seek_sound hx,seek_sound hy]

open Filter
open scoped Topology

def value (i : ℕ) : ℝ := (state 3 i).1

lemma value_step (i : ℕ) :
    2*value i≤value (i+1) ∧
    (value (i+1)-2*value i)^2 ≤ (72*16^6)*value i := by
  obtain ⟨lo,hi⟩ := increment i
  constructor
  · unfold value;exact_mod_cast lo
  · unfold value
    norm_cast

lemma tail_envelope (N : ℕ) (B : ℝ) (hB : 0≤B)
    (hroom : 4*(72*16^6)*(value N+B)≤B^2) (t : ℕ) :
    value (N+t)+B*(3/2:ℝ)^t ≤ (value N+B)*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    let A := value N
    let a := value (N+t)
    let b := value (N+t+1)
    have hi : (b-2*a)^2 ≤ (72*16^6)*a := (value_step (N+t)).2
    have w : (2:ℝ)^t≤((3/2:ℝ)^t)^2 := by
      rw [←pow_mul,Nat.mul_comm t 2,pow_mul];gcongr <;> norm_num
    have K : (0:ℝ)≤72*16^6 := by positivity
    have al : a≤(A+B)*2^t := (le_add_of_nonneg_right (mul_nonneg hB (by positivity))).trans ih
    have u : (b-2*a)^2≤((B/2)*(3/2:ℝ)^t)^2 := by
      calc
        _ ≤ (72*16^6)*((A+B)*2^t) := hi.trans (mul_le_mul_of_nonneg_left al K)
        _ ≤ B^2/4*(2:ℝ)^t := by
          rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (by dsimp [A];linarith) (by positivity)
        _ ≤ B^2/4*((3/2:ℝ)^t)^2 := mul_le_mul_of_nonneg_left w (by positivity)
        _ = _ := by ring
    have h := le_of_sq_le_sq u (mul_nonneg (by linarith) (by positivity))
    change b+B*(3/2:ℝ)^(t+1)≤(A+B)*2^(t+1)
    change a+B*(3/2:ℝ)^t≤(A+B)*2^t at ih
    rw [pow_succ,pow_succ]
    linarith

lemma enclosed_limit (N : ℕ) (B : ℝ) (hB : 0≤B)
    (hroom : 4*(72*16^6)*(value N+B)≤B^2) :
    ∃ c : ℝ, value N/2^(N+3)≤c ∧ c≤(value N+B)/2^(N+3) ∧
      Tendsto (fun n : ℕ => (term 3 n:ℝ)/2^(n+1)) atTop (𝓝 c) := by
  let f (t : ℕ) := value (N+t)/2^(N+t+3)
  have mono : Monotone f := monotone_nat_of_le_succ (fun t => by
    have e := (value_step (N+t)).1
    dsimp [f]
    have d : (2:ℝ)^(N+(t+1)+3)=2^(N+t+3)*2 := by rw [show N+(t+1)+3=(N+t+3)+1 by omega,pow_succ _ (N+t+3)]
    rw [d,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (2*value (N+t))*2^(N+t+3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity))
  have upper (t : ℕ) : f t≤(value N+B)/2^(N+3) := by
    have e := tail_envelope N B hB hroom t
    have q : value (N+t)≤(value N+B)*2^t :=
      (le_add_of_nonneg_right (mul_nonneg hB (by positivity))).trans e
    dsimp [f]
    rw [show N+t+3=t+(N+3) by omega,pow_add,←div_div,div_le_div_iff_of_pos_right (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr q
  have bdd : BddAbove (Set.range f) := ⟨_,fun _ ⟨t,ht⟩ => ht ▸ upper t⟩
  let c := ⨆ t,f t
  refine ⟨c,?_,ciSup_le upper,?_⟩
  · simpa [f] using (le_ciSup bdd 0)
  · apply (tendsto_add_atTop_iff_nat (N+2)).mp
    apply (tendsto_atTop_ciSup mono bdd).congr'
    filter_upwards [eventually_ge_atTop 1] with t ht
    dsimp [f,value,term]
    simp [show t+(N+2)≠1 by omega,show t+(N+2)≠2 by omega,
      show t+(N+2)-2=N+t by omega,show t+(N+2)+1=N+t+3 by omega]


set_option maxRecDepth 10000 in
lemma prefix_value : value 160 = 11851865395571369438635598350023209690119438862598 := by
  have e : (run 160).map Prod.fst = some 11851865395571369438635598350023209690119438862598 := by decide +kernel
  obtain ⟨v,hv,hf⟩ := Option.map_eq_some_iff.mp e
  unfold value
  exact_mod_cast (congrArg Prod.fst (sound hv)).trans hf

end
end Conjectures.CoprimeGaps

open Conjectures.CoprimeGaps in
theorem OMA.solution : type_of% @OMA.S_oeis_a308669.main := by
  obtain ⟨c,hlo,hhi,hc⟩ := enclosed_limit 160 (2^99) (by positivity)
    (by rw [prefix_value];norm_num)
  rw [prefix_value] at hlo hhi
  exact ⟨c,le_trans (by norm_num) hlo,lt_of_le_of_lt hhi (by norm_num),hc⟩
