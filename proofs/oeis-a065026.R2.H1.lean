import OMAReductions.R_oeis_a065026_R2

-- Step oeis-a065026.R2.H1. Credit: @Falcury

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7788d4aaa118f6a14dc50e0ef24ba83561abfea9/proofs/oeis-a065026.R2.H2.lean (via LTS Wiki)
-- Credit: @rongou and @wtho704
-- uses note #503114
-- uses note #512874
-- uses note #519107
-- uses note #580742
/-! The state recurrence and Binet representation are due to @wtho704.
The sharp error estimate and its uniform summation over distinct indices are proved below. -/

namespace Barker065026
open OMA.S_oeis_a065026 OMA.R_oeis_a065026_R2 Finset

def seed : List ℕ := [1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728]

def state : ℕ → ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (15208,3752,1256)
    (fun _ z => let x := z.1-z.2.2; (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1))

def s (k : ℕ) := (state k).1
def u (k : ℕ) := (state k).2.1
def v (k : ℕ) := (state k).2.2
def x (k : ℕ) := s k-v k
def y (k : ℕ) := x k+u k

def prefixSet : ℕ → Finset ℕ
  | 0 => seed.toFinset
  | k+1 => insert (y k) (insert (x k) (prefixSet k))

def b (n : ℕ) : ℕ :=
  if n<17 then (0::seed).getD n 0 else
    if (n-17)%2=0 then x ((n-17)/2) else y ((n-17)/2)

theorem bx (k : ℕ) : b (17+2*k)=x k := by simp [b,show ¬17+2*k<17 by omega]
theorem byval (k : ℕ) : b (18+2*k)=y k := by
  have nd : ¬18+2*k<17 := by omega
  have idx : (18+2*k-17)/2=k := by omega
  have mod : ¬(18+2*k-17)%2=0 := by omega
  simp [b,nd,idx,mod]

theorem bound (k) : 0<v k ∧ 2*v k<u k ∧ 3*u k<s k :=
  (envelope s u v prefixSet rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) k).1

theorem b_step (n : ℕ) (hn : 17 ≤ n) :
    (b (n+6):ℤ)+2*(b n:ℤ)=2*(b (n+4):ℤ)+4*(b (n+2):ℤ) := by
  let k := (n-17)/2
  have r := two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at r
  rcases (show n=17+2*k ∨ n=18+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 17+2*k+6=17+2*(k+3) by omega,show 17+2*k+4=17+2*(k+2) by omega,
      show 17+2*k+2=17+2*(k+1) by omega,bx,bx,bx,bx]; exact_mod_cast r.1
  · rw [h,show 18+2*k+6=18+2*(k+3) by omega,show 18+2*k+4=18+2*(k+2) by omega,
      show 18+2*k+2=18+2*(k+1) by omega,byval,byval,byval,byval]; exact_mod_cast r.2

theorem strict_b : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n<17
  · exact (by decide : ∀ i : Fin 17, b i.val < b (i.val+1)) ⟨n,hn⟩
  let k := (n-17)/2
  have q := bound k
  rcases (show n=17+2*k ∨ n=18+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 17+2*k+1=18+2*k by omega,bx,byval]; dsimp only [y]; omega
  · rw [h,show 18+2*k+1=17+2*(k+1) by omega,byval,bx]
    change s k-v k+u k < s k+(s k-v k)+(s k-v k+u k)-u k
    omega

end Barker065026

namespace Barker065026
open Polynomial Set
def poly {K : Type*} [Ring K] (z : K) := z^3-2*z^2-4*z+2

def numer {K : Type*} [Ring K] (z : K) := 53932*z^2+57968*z-35792

def unitAt {K : Type*} [Ring K] (z : K) := z^2-3*z+1

theorem three_roots : ∃ L M N : ℝ, (3 < L ∧ L < 31/10) ∧ (-8/5 < M ∧ M < -3/2) ∧
    (2/5 < N ∧ N < 9/20) ∧ poly L=0 ∧ poly M=0 ∧ poly N=0 := by
  have c : Continuous (poly : ℝ → ℝ) := by unfold poly; fun_prop
  obtain ⟨L,sL,hL⟩ := intermediate_value_Ioo (by norm_num : (3:ℝ) ≤ 31/10) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly 3) (poly (31/10)) by constructor <;> norm_num [poly])
  obtain ⟨M,sM,hM⟩ := intermediate_value_Ioo (by norm_num : (-8/5:ℝ) ≤ -3/2) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (-8/5)) (poly (-3/2)) by constructor <;> norm_num [poly])
  obtain ⟨N,sN,hN⟩ := intermediate_value_Ioo' (by norm_num : (2/5:ℝ) ≤ 9/20) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (9/20)) (poly (2/5)) by constructor <;> norm_num [poly])
  exact ⟨L,M,N,sL,sM,sN,hL,hM,hN⟩

end Barker065026

namespace Barker065026
structure Roots where
  L : ℝ
  M : ℝ
  N : ℝ
  large : 3<L ∧ L<31/10
  negative : -8/5<M ∧ M< -3/2
  small : 2/5<N ∧ N<9/20
  rootL : poly L=0
  rootM : poly M=0
  rootN : poly N=0

noncomputable def roots : Roots :=
  let L := Classical.choose three_roots
  let M := Classical.choose (Classical.choose_spec three_roots)
  let h := Classical.choose_spec (Classical.choose_spec three_roots)
  let hh := Classical.choose_spec h
  ⟨L,M,Classical.choose h,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

def traceP (L M N : ℝ) (k : ℕ) := L^k+M^k+N^k

theorem trace_initial (g : Roots) : traceP g.L g.M g.N 1=2 ∧ traceP g.L g.M g.N 2=12 := by
  obtain ⟨L,M,N,la,ne,sm,hl,hm,hn⟩ := g
  dsimp only [poly] at hl hm hn
  have divided (a b : ℝ) (h : a≠b) (ha : a^3-2*a^2-4*a+2=0) (hb : b^3-2*b^2-4*b+2=0) :
      a^2+a*b+b^2-2*a-2*b-4=0 := by
    apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2-2*a-2*b-4)=0 by linear_combination ha-hb)).resolve_left
    exact sub_ne_zero.mpr h
  have d1 := divided L M (by linarith) hl hm
  have d2 := divided L N (by linarith) hl hn
  have sum : L+M+N-2=0 :=
    (mul_eq_zero.mp (show (M-N)*(L+M+N-2)=0 by linear_combination d1-d2)).resolve_left (by linarith)
  constructor
  · simpa [traceP] using (show L+M+N=2 by linarith)
  · change L^2+M^2+N^2=12
    linear_combination 2*d1+(N-L-M+2)*sum

theorem power_law (a : ℝ) (h : poly a=0) (k : ℕ) : a^(k+3)+2*a^k=2*a^(k+2)+4*a^(k+1) := by
  simp only [pow_add]
  unfold poly at h
  linear_combination a^k*h

noncomputable def amp (e : Bool) (t : ℝ) : ℝ :=
  if e then (68036*t^2+73624*t-43864)/47 else numer t/47

theorem amp_factor (g : Roots) (e : Bool) :
    amp e g.L=(numer g.L/47)*(unitAt g.L)^e.toNat := by
  cases e <;> simp [amp,numer,unitAt]
  have h := g.rootL; unfold poly at h
  linear_combination -(53932*g.L+4036)/47*h

def value (e : Bool) (k : ℕ) : ℕ := if e then y k else x k

theorem value_law (e : Bool) (k : ℕ) :
    (value e (k+3):ℝ)+2*(value e k:ℝ)=2*(value e (k+2):ℝ)+4*(value e (k+1):ℝ) := by
  have h := OMA.R_oeis_a065026_R2.two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at h
  cases e
  · exact_mod_cast h.1
  · exact_mod_cast h.2

noncomputable def formula (g : Roots) (e : Bool) (k : ℕ) : ℝ :=
  amp e g.L*g.L^k+amp e g.M*g.M^k+amp e g.N*g.N^k

theorem formula_law (g : Roots) (e : Bool) (k : ℕ) :
    formula g e (k+3)+2*formula g e k=2*formula g e (k+2)+4*formula g e (k+1) := by
  unfold formula
  linear_combination amp e g.L*power_law _ g.rootL k+amp e g.M*power_law _ g.rootM k
    +amp e g.N*power_law _ g.rootN k

theorem formula_start (g : Roots) (e : Bool) (k : Fin 3) : formula g e k=(value e k:ℝ) := by
  let T := traceP g.L g.M g.N
  have h0 : T 0=3 := by simp [T,traceP]; norm_num
  obtain ⟨h1,h2⟩ := trace_initial g
  change T 1=2 at h1
  change T 2=12 at h2
  have law (j : ℕ) : T (j+3)+2*T j=2*T (j+2)+4*T (j+1) := by
    dsimp [T,traceP]
    linarith [power_law _ g.rootL j,power_law _ g.rootM j,power_law _ g.rootN j]
  have h3 : T 3=26 := by linarith [law 0]
  have h4 : T 4=96 := by linarith [law 1]
  dsimp only [T,traceP] at h0 h1 h2 h3 h4
  cases e <;> fin_cases k <;> norm_num [formula,amp,numer,value,x,y,u,v,s,state] <;>
    first | linear_combination (53932*h2+57968*h1-35792*h0)/47
          | linear_combination (53932*h3+57968*h2-35792*h1)/47
          | linear_combination (53932*h4+57968*h3-35792*h2)/47
          | linear_combination (68036*h2+73624*h1-43864*h0)/47
          | linear_combination (68036*h3+73624*h2-43864*h1)/47
          | linear_combination (68036*h4+73624*h3-43864*h2)/47

theorem binet (g : Roots) (e : Bool) (k : ℕ) : (value e k:ℝ)=formula g e k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<3
    · exact (formula_start g e ⟨k,small⟩).symm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [Nat.add_comm 3 d]
    have a := value_law e d
    rw [ih d (by omega),ih (d+1) (by omega),ih (d+2) (by omega)] at a
    linarith [formula_law g e d]

end Barker065026

namespace Barker065026
open Finset Set

theorem precise_roots : ∃ g : Roots, ((3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧ ((-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.M ∧ g.M < (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧ ((428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.N ∧ g.N < (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  have cont : Continuous (poly : ℝ → ℝ) := by unfold poly; fun_prop
  obtain ⟨L,hL,pL⟩ := intermediate_value_Ioo (by norm_num : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  obtain ⟨M,hM,pM⟩ := intermediate_value_Ioo (by norm_num : (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  obtain ⟨N,hN,pN⟩ := intermediate_value_Ioo' (by norm_num : (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  exact ⟨⟨L,M,N,⟨by linarith [hL.1],by linarith [hL.2]⟩,
    ⟨by linarith [hM.1],by linarith [hM.2]⟩,⟨by linarith [hN.1],by linarith [hN.2]⟩,
    pL,pM,pN⟩,hL,hM,hN⟩

theorem amp_bound_L (g : Roots) (h : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((13973700594789869576895299420135260819877574520080800812759295519033252 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ amp false g.L ∧ amp false g.L ≤ (13973700594789869576895299420135260819877574520080800812759295519033255 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧
    ((17688036030715298557573963060378915482591017909828255613624391570899053 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ amp true g.L ∧ amp true g.L ≤ (17688036030715298557573963060378915482591017909828255613624391570899056 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) l.le 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ g.L) u.le 2
  norm_num [amp,numer] at *
  constructor <;> constructor <;> linarith

theorem amp_bound_M (g : Roots) (h : (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.M ∧ g.M < (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((-2 / 1 : ℝ) ≤ amp false g.M ∧ amp false g.M ≤ (2 / 1 : ℝ)) ∧
    ((-14 / 1 : ℝ) ≤ amp true g.M ∧ amp true g.M ≤ (14 / 1 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -(-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (neg_le_neg u.le) 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ -g.M) (neg_le_neg l.le) 2
  simp only [neg_sq] at low high
  norm_num [amp,numer] at *
  constructor <;> constructor <;> linarith

theorem amp_bound_N (g : Roots) (h : (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.N ∧ g.N < (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((-24 / 1 : ℝ) ≤ amp false g.N ∧ amp false g.N ≤ (24 / 1 : ℝ)) ∧
    ((-3 / 1 : ℝ) ≤ amp true g.N ∧ amp true g.N ≤ (3 / 1 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) l.le 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ g.N) u.le 2
  norm_num [amp,numer] at *
  constructor <;> constructor <;> linarith

end Barker065026

namespace Barker065026
open Finset

def Accurate (g : Roots) : Prop :=
  (∀ e, 13000 ≤ amp e g.L ∧ |amp e g.M|+|amp e g.N| ≤ 27) ∧
  |g.M/g.L| ≤ 1/2 ∧ |g.N/g.L| ≤ 1/2

theorem accurate_of_sharp (g : Roots)
    (lc : 13000 ≤ amp false g.L ∧ 13000 ≤ amp true g.L)
    (mc : |amp false g.M| ≤ 2 ∧ |amp true g.M| ≤ 14)
    (nc : |amp false g.N| ≤ 24 ∧ |amp true g.N| ≤ 3)
    (m : -(g.L/2) ≤ g.M) : Accurate g := by
  have l := g.large; have ne := g.negative; have sm := g.small
  have lp : 0<g.L := by linarith
  refine ⟨?_,?_,?_⟩
  · intro e; cases e <;> constructor <;> linarith [lc.1,lc.2,mc.1,mc.2,nc.1,nc.2]
  · rw [abs_div,abs_of_neg (by linarith : g.M<0),abs_of_pos lp,div_le_iff₀ lp]; linarith
  · rw [abs_div,abs_of_pos (by linarith : 0<g.N),abs_of_pos lp,div_le_iff₀ lp]; linarith

noncomputable def levelLog (g : Roots) (z : ℝ) : ℝ := Real.log z / Real.log g.L
noncomputable def error (g : Roots) (e : Bool) (k : ℕ) : ℝ :=
  levelLog g (value e k) - k - levelLog g (amp e g.L)

theorem half_le_log (g : Roots) : 1 ≤ Real.log g.L := by
  apply (Real.le_log_iff_exp_le (by linarith [g.large.1])).mpr
  linarith [Real.exp_one_lt_three,g.large.1]

theorem fractional_error (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) :
    |(value e k:ℝ)/(amp e g.L*g.L^k)-1| ≤ (27/13000:ℝ)*(1/2:ℝ)^k := by
  have l := g.large
  have lp : 0<g.L := by linarith
  have al := (acc.1 e).1
  have ap : 0<amp e g.L := by linarith
  have t1 := pow_le_pow_left₀ (abs_nonneg _) acc.2.1 k
  have t2 := pow_le_pow_left₀ (abs_nonneg _) acc.2.2 k
  have ident : (value e k:ℝ)/(amp e g.L*g.L^k)-1 =
      (amp e g.M*(g.M/g.L)^k+amp e g.N*(g.N/g.L)^k)/amp e g.L := by
    rw [binet g e k]; unfold formula; rw [div_pow,div_pow]
    field_simp [lp.ne',ap.ne']; ring
  rw [ident,abs_div,abs_of_pos ap,div_le_iff₀ ap]
  calc _ ≤ |amp e g.M*(g.M/g.L)^k|+|amp e g.N*(g.N/g.L)^k| := abs_add_le _ _
       _ ≤ (|amp e g.M|+|amp e g.N|)*(1/2:ℝ)^k := by
         simp only [abs_mul,abs_pow,add_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left t1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left t2 (abs_nonneg _))
       _ ≤ 27*(1/2:ℝ)^k := mul_le_mul_of_nonneg_right (acc.1 e).2 (by positivity)
       _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr al) (show 0 ≤ (1/2:ℝ)^k by positivity)]

theorem near_log {z : ℝ} (hz : 100/101 ≤ z) :
    |Real.log z| ≤ (101/100)*|z-1| := by
  have pos : 0<z := by linarith
  have a := le_abs_self (z-1)
  have b := neg_le_abs (z-1)
  apply abs_le.mpr
  constructor
  · have upper : 1/z ≤ (101/100)*|z-1|+1 := by
      apply (div_le_iff₀ pos).mpr
      nlinarith [mul_nonneg (abs_nonneg (z-1)) (show 0 ≤ (101/100)*z-1 by linarith)]
    have low := Real.one_sub_inv_le_log_of_pos pos
    rw [←one_div] at low
    linarith
  · linarith [Real.log_le_sub_one_of_pos pos,abs_nonneg (z-1)]

theorem level_error (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) :
    |error g e k| ≤ (1/450:ℝ)*(1/2:ℝ)^k := by
  have ll := half_le_log g
  have lp : 0<g.L := by linarith [g.large.1]
  have ap : 0<amp e g.L := by linarith [(acc.1 e).1]
  let z := (value e k:ℝ)/(amp e g.L*g.L^k)
  have frac : |z-1| ≤ (27/13000:ℝ)*(1/2:ℝ)^k := fractional_error g acc e k
  have small := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
  have near : 100/101 ≤ z := by linarith [(abs_le.mp frac).1]
  have zh : 0<z := by linarith
  have vp : 0<(value e k : ℝ) := (div_pos_iff_of_pos_right (mul_pos ap (pow_pos lp k))).mp zh
  have ident : error g e k = Real.log z / Real.log g.L := by
    dsimp [error,levelLog,z]
    rw [Real.log_div vp.ne' (mul_pos ap (pow_pos lp k)).ne',Real.log_mul ap.ne' (pow_pos lp k).ne',Real.log_pow]
    field_simp [(show 0<Real.log g.L by linarith).ne']; ring
  rw [ident,abs_div,abs_of_pos (by linarith : 0<Real.log g.L),div_le_iff₀ (by linarith : 0<Real.log g.L)]
  have h := near_log near
  nlinarith [mul_nonneg (sub_nonneg.mpr ll) (show 0 ≤ (1/2:ℝ)^k by positivity),
    (show 0 ≤ (1/2:ℝ)^k by positivity)]

end Barker065026

namespace Barker065026
open Finset

theorem sum_half (s : Finset ℕ) (K : ℕ) (hs : ∀ k ∈ s, K ≤ k) :
    ∑ k ∈ s, (1/2:ℝ)^k ≤ 2*(1/2:ℝ)^K := by
  let m := s.sup id+1
  have subset : s ⊆ Ico K m := by
    intro k hk
    have h : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hs k hk,by dsimp [m]; omega⟩
  calc
    _ ≤ ∑ k ∈ Ico K m, (1/2:ℝ)^k := sum_le_sum_of_subset_of_nonneg subset (by intros; positivity)
    _ ≤ (1/2:ℝ)^K/(1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

theorem sum_error (g : Roots) (acc : Accurate g) (e : Bool) (s : Finset ℕ) (K : ℕ)
    (hs : ∀ k ∈ s, K ≤ k) :
    |∑ k ∈ s, error g e k| ≤ (1/225:ℝ)*(1/2:ℝ)^K := by
  calc _ ≤ ∑ k ∈ s, |error g e k| := by simpa only [Real.norm_eq_abs] using norm_sum_le s (fun k => error g e k)
       _ ≤ ∑ k ∈ s, (1/450:ℝ)*(1/2:ℝ)^k := sum_le_sum (fun k _ => level_error g acc e k)
       _ = (1/450:ℝ)*∑ k ∈ s,(1/2:ℝ)^k := (mul_sum ..).symm
       _ ≤ _ := by linarith [sum_half s K hs]

theorem level_value_pos (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) : 0 < value e k := by
  have l := g.large; have lp : 0<g.L := by linarith
  have ap := (acc.1 e).1
  have pos : 0<amp e g.L*g.L^k := mul_pos (by linarith) (pow_pos lp k)
  have fr := (abs_le.mp (fractional_error g acc e k)).1
  have small := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
  have q : 0<(value e k : ℝ)/(amp e g.L*g.L^k) := by linarith
  exact_mod_cast (div_pos_iff_of_pos_right pos).mp q

theorem log_product (g : Roots) (c : ℕ → ℕ) (s : Finset ℕ) (hp : ∀ k ∈ s, 0 < c k) :
    levelLog g (∏ k ∈ s,c k : ℕ) = ∑ k ∈ s,levelLog g (c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [levelLog]
  | @insert a s fresh ih =>
    have h := fun k (hk : k ∈ s) => hp k (mem_insert_of_mem hk)
    have h1 : 0<(c a : ℝ) := by exact_mod_cast hp a (mem_insert_self ..)
    have h2 : 0<((∏ k ∈ s,c k : ℕ):ℝ) := by exact_mod_cast Finset.prod_pos h
    rw [prod_insert fresh,Nat.cast_mul,sum_insert fresh]
    change Real.log ((c a:ℝ)*(∏ k ∈ s,c k : ℕ))/Real.log g.L=_
    rw [Real.log_mul h1.ne' h2.ne',add_div]
    exact congrArg (levelLog g (c a)+·) (ih h)

theorem log_from_hit (g : Roots) (acc : Accurate g) (pre odd even : Finset ℕ)
    (hp : ∀ a∈pre,0<a) (o : Bool) (t : ℕ)
    (hit : (∏a∈pre,a)*(∏k∈odd,value false k)*(∏k∈even,value true k)=value o t) :
    (∑a∈pre,levelLog g a)+(odd.card:ℝ)*levelLog g (amp false g.L)+
    (even.card:ℝ)*levelLog g (amp true g.L)-levelLog g (amp o g.L)+
    (∑k∈odd,error g false k)+(∑k∈even,error g true k)-error g o t =
    (t:ℝ)-(∑k∈odd,(k:ℝ))-(∑k∈even,(k:ℝ)) := by
  have po := fun e k => level_value_pos g acc e k
  have p1 : (∏a∈pre,a : ℕ) ≠ 0 := (prod_pos hp).ne'
  have p2 : (∏k∈odd,value false k : ℕ) ≠ 0 := (prod_pos (fun k _ => po false k)).ne'
  have p3 : (∏k∈even,value true k : ℕ) ≠ 0 := (prod_pos (fun k _ => po true k)).ne'
  have mulLog (v w : ℕ) (hv : v≠0) (hw : w≠0) :
      levelLog g (v*w : ℕ)=levelLog g v+levelLog g w := by
    simp [levelLog,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hv) (Nat.cast_ne_zero.mpr hw),add_div]
  have eq := congrArg (fun z : ℕ => levelLog g z) hit
  rw [mulLog _ _ (mul_ne_zero p1 p2) p3,mulLog _ _ p1 p2,log_product g (fun k => k) pre hp,
    log_product g _ odd (fun k _ => po false k),log_product g _ even (fun k _ => po true k)] at eq
  dsimp only [error]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

end Barker065026
namespace Barker065026
open Finset

theorem calibrated : ∃ g : Roots, Accurate g ∧ ((3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  obtain ⟨g,l,m,n⟩ := precise_roots
  have h1 := amp_bound_L g l
  have h2 := amp_bound_M g m
  have h3 := amp_bound_N g n
  refine ⟨g,accurate_of_sharp g ?_ ?_ ?_ ?_,l⟩
  · constructor <;> linarith [h1.1.1,h1.2.1]
  · exact ⟨abs_le.mpr (by simpa using h2.1),abs_le.mpr (by simpa using h2.2)⟩
  · exact ⟨abs_le.mpr (by simpa using h3.1),abs_le.mpr (by simpa using h3.2)⟩
  · linarith [l.1,m.1]

end Barker065026
open Barker065026 Finset

/-!
## Certifying separation for products of up to ten factors

Use log base L, where L is the dominant root. Scale by Q = 2^56 and round
down. For each of the 15 seeds and each of the two sequences at 0 through
64, a squaring certificate verifies this integer without evaluating a real
logarithm numerically. At index 64 the calibrated error gives a two-unit
approximation to each leading coefficient's scaled log.

A branch records the weight of the consumed factors, the counts of
remaining factors of each parity, and a lower bound k on their indices.
A product equality would force the weighted sum to lie close to an integer
multiple of Q. The caps below bound the two signs of the errors separately,
using the checked initial segment and then the geometric tail from 55.
Splitting by membership of k in each of two sets gives four branches. A
target equal to k is checked separately. By depth 42 every branch has
been excluded, independently of how large the actual indices are.

At the root a table indexed by the top six fractional bits discards most
count pairs. The theorem binsOk certifies that the table has no omissions.
The large natural literals store 63-bit weights and 48-bit error budgets,
least significant first. Their specifications are checked in Lean.
-/
namespace Hunt
def Q : ℕ := 72057594037927936
def unit : ℕ := 100000000000000000000000000000000000000000000000000000000000000
def lo : ℕ := 308613019765149409124962163723859987697998782757672995138173313
def hi : ℕ := 308613019765149409124962163723859987697998782757672995138173314
def seeds : List ℕ := [2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728]
def catalog : List (ℕ × ℕ) := [(2, 44321344303016933), (4, 88642688606033866), (9, 140495337403666174), (17, 181161847912844137), (25, 205821949080701916), (59, 260726648002515602), (67, 268857227583088192), (176, 330612037074434554), (226, 346600844304413250), (578, 406645040128705207), (628, 411950086377590893), (1340, 460410890729473016), (1876, 481925660270406396), (4472, 537471844201818484), (5728, 553299497279564058)]
def wt (q : Bool) (k : ℕ) : ℕ :=
  ((if q then 296504896261736570408998262942247517544277658700838484360242488048683605909912637862251004693910226730982806812808683078141775725551370752228947753504519209976766054709413440221501463404786794835790737201111531661649874823168749991936960599612803885453220976357010633445748057869045282106149502804156924076062596947084972743572291609021591805710072702527140358135113368805222923896038818920360017027638471044006579356830855959014441853026423451124036235594552179889831077145175362531388109344967500225112804221724010002017955586770765419462787430204434273157444123747869434980350812679002727669796753424075843453919801813057032451220744531473497748557421882228668590522192429667986266776814220679636393984867794619148386679865784331808557410444581505959691852275052127879826664890045518742987684835218899766997321926796759053828488319648940302396847707395137005647164806797982605420070546280763676757911535521366932806657735252494911098174969981594853294577621212573457927290542627116325946985727427517935364157229935930590382697856221135753227563293088198157088092333107051235901578655474104157130590042895104122652172164111658392981656258467419224850165515029508188014112323347854389078186966953472378075550481596131522769268430919
  else 295651578759092099688281235315558323667211642937267509974722801223921061422838391837808776466359847887674540607397219391664751466924535438696105484719723359428560698618209840858981660428383283290137994191300301973953941864756848167864058482233673078935391810666525732360585030336187704555044213389430997178177881747265600580696798281539384521075037073169098723378317788515269283384016558460091426286957463850544250102328800280663268143210245393974777605999088746660146572743050337663785393511045671612215773859966183371542243508577683181659570912296729914777788844610720646877939048392309651264898144364768418388998694994540871584570436061944737952828085539279560634039983649233070379069696739015379889550643247150029456988822736203972712131292954429020262494929904748752720945846175332849928562399297981482472057890145051530756124540584229694326002306761288089728337279467447543874946429003391157637005266544548257429478775017745508988180992317161362797494878861557893770334772068265933487900850566471560611116049259971306591223881794760336176349662232128137273166763976668856491781265999629354226684701204701686749907007864500560091428557221698520749207750212786979320267236674710167855363198236460288232110323190388823978109216273) >>> (k*63)) % 9223372036854775808
def lead (q : Bool) : ℕ := if q then 625395719307371661 else 610323814708386822

def limits (q neg : Bool) : Array ℕ :=
  if q then
    if neg then #[30566590997334, 30566590997334, 7624580342627, 7624580342627, 1840440546095, 1840440546095, 443116298208, 443116298208, 106666143115, 106666143115, 25676088233, 25676088233, 6180600711, 6180600711, 1487758745, 1487758745, 358124789, 358124789, 86205789, 86205789, 20751007, 20751007, 4995106, 4995106, 1202434, 1202434, 289482, 289482, 69719, 69719, 16817, 16817, 4081, 4081, 1013, 1013, 273, 273, 93, 93, 48, 48, 35, 35, 30, 29, 26, 24, 21, 19, 16, 13, 10, 7, 4, 1] else #[73437294200819, 15753632044086, 15753632044086, 3755238421088, 3755238421088, 903238091195, 903238091195, 217409273644, 217409273644, 52333289412, 52333289412, 12597366326, 12597366326, 3032365798, 3032365798, 729933754, 729933754, 175705524, 175705524, 42294884, 42294884, 10181038, 10181038, 2450775, 2450775, 589988, 589988, 142067, 142067, 34243, 34243, 8286, 8286, 2035, 2035, 528, 528, 163, 163, 72, 72, 48, 48, 39, 38, 33, 30, 26, 23, 19, 16, 13, 10, 7, 4, 1]
  else
    if neg then #[119827876893456, 20451054345496, 1677870928120, 1527215555725, 303017881207, 303017881207, 71698075071, 71698075071, 17234844807, 17234844807, 4148213000, 4148213000, 998525223, 998525223, 240359150, 240359150, 57857931, 57857931, 13927286, 13927286, 3352551, 3352551, 807059, 807059, 194320, 194320, 46823, 46823, 11316, 11316, 2767, 2767, 707, 707, 209, 209, 87, 87, 55, 55, 45, 45, 40, 38, 34, 31, 28, 25, 22, 19, 16, 13, 10, 7, 4, 1] else #[565724144589, 565724144589, 565724144589, 565724144589, 565724144589, 145137621364, 145137621364, 35109041430, 35109041430, 8454562589, 8454562589, 2035197639, 2035197639, 489902379, 489902379, 117926569, 117926569, 28386662, 28386662, 6833127, 6833127, 1644882, 1644882, 395995, 395995, 95368, 95368, 23001, 23001, 5579, 5579, 1383, 1383, 371, 371, 125, 125, 64, 64, 47, 47, 41, 40, 36, 34, 31, 28, 25, 22, 19, 16, 13, 10, 7, 4, 1]
def cap (q neg : Bool) (k : ℕ) := ((limits q neg)[k]?).getD 0
def radius (k : ℕ) : ℕ :=
  (27762874027827887573707092678922844558556661787370140064554170562974297815380702764029931156253124956985745424290707744741597874201136421877868185481230692883958692233653492150190307012911436018250716687566824655886122146931522044206980047769294132615113110062482573623044747619265528673426972375817356038135774201646603114223551665333392704393304543425656399968266822106551014626627567200781628666958506882433369491283217608741224953676404618810208366969705043581980085491898665413921778607043172625143108905132835005033663478476408136456840149410190917897217415858915060596836938908741850393645430801972832793864995918806414466389793568989596334457368488954866956038749275890771033756639838151671781926854337093925631450133803152950030776219926084879499299753679517484876153739657583002953399947 >>> (k*48)) % 281474976710656

def close (w z r : ℕ) : Bool := Nat.ble ((w + 100*Q - z + r) % Q) (2*r)

def test (k a b w : ℕ) (q : Bool) : Bool :=
  close (w + a*lead false + b*lead true) (lead q) (radius k)

def stopAt (k a b w : ℕ) (q : Bool) : Bool :=
  b != 0 || Nat.blt q.toNat a || !close (w + a*wt false k) (wt q k) 50

def tree (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool → Bool)
    (fun k a b w q => !test k a b w q)
    (fun _ f k a b w q =>
      !test k a b w q ||
      (stopAt k a b w q &&
       f (k+1) a b w q &&
       (a == 0 || f (k+1) (a-1) b (w+wt false k) q) &&
       (b == 0 || f (k+1) a (b-1) (w+wt true k) q) &&
       (a == 0 || b == 0 || f (k+1) (a-1) (b-1) (w+wt false k+wt true k) q))) n

def width : ℕ := 1125899906842624
def slot (w : ℕ) := (w % Q) / width
def bucket (i : ℕ) : List (ℕ × ℕ × Bool) :=
   (if Nat.blt i 32 then (if Nat.blt i 16 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if Nat.blt i 1 then [(0,1,true), (1,0,false)] else
   [(2,4,true), (3,3,false), (7,2,true), (8,1,false)]) else
   (if Nat.blt i 3 then [(0,8,false), (7,2,true), (8,1,false)] else
   [(2,1,true), (3,0,false)])) else
   (if Nat.blt i 6 then (if Nat.blt i 5 then [(0,5,false), (2,1,true), (3,0,false)] else
   [(4,4,true), (5,3,false)]) else
   (if Nat.blt i 7 then [(0,2,false), (1,9,true), (2,8,false)] else
   [(0,2,false), (4,1,true), (5,0,false)]))) else
   (if Nat.blt i 12 then (if Nat.blt i 10 then (if Nat.blt i 9 then [(1,6,true), (2,5,false), (6,4,true), (7,3,false)] else
   [(6,4,true), (7,3,false)]) else
   (if Nat.blt i 11 then [(1,3,true), (2,2,false)] else
   [(1,3,true), (2,2,false), (6,1,true), (7,0,false)])) else
   (if Nat.blt i 14 then (if Nat.blt i 13 then [(3,6,true), (4,5,false)] else
   [(1,0,true)]) else
   (if Nat.blt i 15 then [(3,3,true), (4,2,false)] else
   [(0,8,true), (1,7,false), (3,3,true), (4,2,false), (8,1,true), (9,0,false)])))) else
   (if Nat.blt i 24 then (if Nat.blt i 20 then (if Nat.blt i 18 then (if Nat.blt i 17 then [] else
   [(0,5,true), (1,4,false), (3,0,true)]) else
   (if Nat.blt i 19 then [(0,5,true), (1,4,false), (5,3,true), (6,2,false)] else
   [(2,8,true), (3,7,false)])) else
   (if Nat.blt i 22 then (if Nat.blt i 21 then [(0,2,true), (1,1,false), (5,0,true)] else
   [(2,5,true), (3,4,false), (5,0,true)]) else
   (if Nat.blt i 23 then [(0,9,false), (2,5,true), (3,4,false), (7,3,true), (8,2,false)] else
   [(0,9,false)]))) else
   (if Nat.blt i 28 then (if Nat.blt i 26 then (if Nat.blt i 25 then [(2,2,true), (3,1,false), (7,0,true)] else
   [(0,6,false), (4,5,true), (5,4,false), (7,0,true)]) else
   (if Nat.blt i 27 then [(4,5,true), (5,4,false)] else
   [(0,3,false)])) else
   (if Nat.blt i 30 then (if Nat.blt i 29 then [(1,7,true), (2,6,false), (4,2,true), (5,1,false), (9,0,true)] else
   [(0,0,false), (1,7,true), (2,6,false)]) else
   (if Nat.blt i 31 then [(0,0,false)] else
   [(1,4,true), (2,3,false), (6,2,true), (7,1,false)]))))) else
   (if Nat.blt i 48 then (if Nat.blt i 40 then (if Nat.blt i 36 then (if Nat.blt i 34 then (if Nat.blt i 33 then [(3,7,true), (4,6,false), (6,2,true), (7,1,false)] else
   [(1,1,true), (2,0,false), (3,7,true), (4,6,false)]) else
   (if Nat.blt i 35 then [(1,1,true), (2,0,false)] else
   [(3,4,true), (4,3,false), (8,2,true), (9,1,false)])) else
   (if Nat.blt i 38 then (if Nat.blt i 37 then [(0,9,true), (1,8,false), (8,2,true), (9,1,false)] else
   [(3,1,true), (4,0,false)]) else
   (if Nat.blt i 39 then [(0,6,true), (1,5,false)] else
   [(5,4,true), (6,3,false)]))) else
   (if Nat.blt i 44 then (if Nat.blt i 42 then (if Nat.blt i 41 then [(0,3,true), (1,2,false)] else
   [(0,3,true), (1,2,false), (5,1,true), (6,0,false)]) else
   (if Nat.blt i 43 then [(2,6,true), (3,5,false)] else
   [(0,0,true), (0,10,false)])) else
   (if Nat.blt i 46 then (if Nat.blt i 45 then [(2,3,true), (3,2,false)] else
   [(0,7,false), (2,3,true), (3,2,false), (7,1,true), (8,0,false)]) else
   (if Nat.blt i 47 then [(0,7,false), (4,6,true), (5,5,false)] else
   [(2,0,true)])))) else
   (if Nat.blt i 56 then (if Nat.blt i 52 then (if Nat.blt i 50 then (if Nat.blt i 49 then [(0,4,false), (4,3,true), (5,2,false)] else
   [(1,8,true), (2,7,false), (9,1,true), (10,0,false)]) else
   (if Nat.blt i 51 then [(0,1,false), (4,0,true)] else
   [(1,5,true), (2,4,false), (4,0,true)])) else
   (if Nat.blt i 54 then (if Nat.blt i 53 then [(1,5,true), (2,4,false), (6,3,true), (7,2,false)] else
   []) else
   (if Nat.blt i 55 then [(1,2,true), (2,1,false), (6,0,true)] else
   [(3,5,true), (4,4,false), (6,0,true)]))) else
   (if Nat.blt i 60 then (if Nat.blt i 58 then (if Nat.blt i 57 then [(0,10,true), (1,9,false), (3,5,true), (4,4,false)] else
   [(0,10,true), (1,9,false)]) else
   (if Nat.blt i 59 then [(3,2,true), (4,1,false), (8,0,true)] else
   [(0,7,true), (1,6,false), (5,5,true), (6,4,false), (8,0,true)])) else
   (if Nat.blt i 62 then (if Nat.blt i 61 then [] else
   [(0,4,true), (1,3,false), (5,2,true), (6,1,false)]) else
   (if Nat.blt i 63 then [(2,7,true), (3,6,false), (5,2,true), (6,1,false), (10,0,true)] else
   [(0,1,true), (1,0,false), (2,7,true), (3,6,false)]))))))
def checkCounts (c w : ℕ) : Bool :=
  (bucket (slot w)).all fun p =>
    let a := p.1
    let b := p.2.1
    Nat.blt 10 (c+a+b) || (c == 0 && Nat.ble (a+b) 1) || tree 42 0 a b w p.2.2

def inspect (r : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) checkCounts
    (fun p _ f c w => f c w && (c == 10 || f (c+1) (w+p.2))) r

end Hunt

namespace Hunt
open Barker065026 Finset
def bin : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,u,v,r => decide (unit*hi^r ≤ u*unit^r ∧ v*unit^(r+1) ≤ unit*lo^(r+1))
  | n+1,u,v,r =>
    let m := r/2^(n+1)
    bin n ((u*unit^m/hi^m)^2/unit) ((v*unit^m/lo^m+1)^2/unit+1) (r%2^(n+1))

def verify (x w : ℕ) := bin 56 (x*unit) (x*unit) w

def Tight (g : Roots) : Prop := (lo : ℝ) ≤ unit * g.L ∧ unit * g.L ≤ hi

theorem getRoot : ∃ g : Roots, Accurate g ∧ Tight g := by
  obtain ⟨g,ha,l,r⟩ := calibrated
  refine ⟨g,ha,?_⟩
  unfold Tight lo hi unit
  push_cast
  constructor <;> linarith

lemma scalePos : 0 < (unit : ℝ) := by unfold unit; positivity
lemma loPos : 0 < (lo : ℝ) := by unfold lo; positivity
lemma hiPos : 0 < (hi : ℝ) := by unfold hi; positivity

theorem move (g : Roots) (h : Tight g) (m u v : ℕ) {z : ℝ}
    (hz : 0 < z) (hu : (u:ℝ) ≤ unit * z) (hv : (unit:ℝ)*z ≤ v) :
    (((u*unit^m/hi^m)^2/unit:ℕ) : ℝ) ≤ (unit:ℝ)*(z/g.L^m)^2 ∧
    (unit:ℝ)*(z/g.L^m)^2 ≤ (((v*unit^m/lo^m+1)^2/unit+1:ℕ):ℝ) := by
  have lp : 0 < g.L := by linarith [g.large.1]
  have sp := scalePos
  have r := pow_le_pow_left₀ (by positivity) h.2 m
  have l := pow_le_pow_left₀ loPos.le h.1 m
  rw [mul_pow] at r l
  let a := u*unit^m/hi^m
  let b := v*unit^m/lo^m+1
  have ha : (a:ℝ) * (hi:ℝ)^m ≤ (u:ℝ)*unit^m := by
    exact_mod_cast Nat.div_mul_le_self (u*unit^m) (hi^m)
  have hb : (v:ℝ) * (unit:ℝ)^m ≤ (b:ℝ)*lo^m := by
    have d := Nat.lt_div_mul_add (a:=v*unit^m) (pow_pos (by decide : 0 < lo) m)
    have h' : v*unit^m ≤ b*lo^m := by unfold b; rw [Nat.add_mul,one_mul];omega
    exact_mod_cast h'
  have ua : (a:ℝ) ≤ unit * (z / g.L^m) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos sp m)
    calc
      _ = (a:ℝ) * ((unit:ℝ)^m * g.L^m) := by ring
      _ ≤ (a:ℝ) * (hi:ℝ)^m := mul_le_mul_of_nonneg_left r (by positivity)
      _ ≤ _ := ha.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have vb : (unit:ℝ) * (z / g.L^m) ≤ b := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos sp m)
    calc
      _ ≤ (v:ℝ) * (unit:ℝ)^m := mul_le_mul_of_nonneg_right hv (by positivity)
      _ ≤ _ := hb
      _ ≤ (b:ℝ) * ((unit:ℝ)^m * g.L^m) := mul_le_mul_of_nonneg_left l (by positivity)
      _ = _ := by ring
  constructor
  · have hn := Nat.div_mul_le_self (a^2) unit
    have hm : ((a^2/unit:ℕ):ℝ)*unit ≤ (a:ℝ)^2 := by exact_mod_cast hn
    apply le_of_mul_le_mul_right _ sp
    exact hm.trans ((pow_le_pow_left₀ (by positivity) ua 2).trans_eq (by ring))
  · have hd := Nat.lt_div_mul_add (a:=b^2) (by decide : 0 < unit)
    have hm : (b:ℝ)^2 ≤ ((b^2/unit+1:ℕ):ℝ)*unit := by
      have hh : b^2 ≤ (b^2/unit+1)*unit := by rw [Nat.add_mul,one_mul];omega
      exact_mod_cast hh
    apply le_of_mul_le_mul_right _ sp
    exact (le_of_eq (by ring : (unit:ℝ)*(z/g.L^m)^2*unit = (unit*(z/g.L^m))^2)).trans
      ((pow_le_pow_left₀ (by positivity) vb 2).trans hm)

lemma binSound (g : Roots) (h : Tight g) (n u v r : ℕ) {z : ℝ} (hz : 0 < z)
    (hu : (u:ℝ) ≤ unit * z) (hv : (unit:ℝ)*z ≤ v) (hc : bin n u v r = true) :
    (r:ℝ) ≤ 2^n * levelLog g z ∧ 2^n * levelLog g z ≤ (r:ℝ)+1 := by
  have lp : 0 < g.L := by linarith [g.large.1]
  have sp := scalePos
  have lg : 0 < Real.log g.L := by linarith [half_le_log g]
  induction n generalizing u v r z with
  | zero =>
    simp only [bin,decide_eq_true_eq] at hc
    obtain ⟨hl,hr⟩ := hc
    have le : (unit:ℝ)*hi^r ≤ (u:ℝ)*unit^r := by exact_mod_cast hl
    have ge : (v:ℝ)*unit^(r+1) ≤ (unit:ℝ)*lo^(r+1) := by exact_mod_cast hr
    have a : g.L^r ≤ z := by
      apply le_of_mul_le_mul_left _ (mul_pos sp (pow_pos sp r))
      calc
        _ = (unit:ℝ)*(unit*g.L)^r := by rw [mul_pow]; ring
        _ ≤ (unit:ℝ)*hi^r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.2 _) sp.le
        _ ≤ _ := le
        _ ≤ (unit*z)*(unit:ℝ)^r := mul_le_mul_of_nonneg_right hu (by positivity)
        _ = _ := by ring
    have b : z ≤ g.L^(r+1) := by
      apply le_of_mul_le_mul_left _ (mul_pos sp (pow_pos sp (r+1)))
      calc
        _ = (unit*z)*(unit:ℝ)^(r+1) := by ring
        _ ≤ (v:ℝ)*unit^(r+1) := mul_le_mul_of_nonneg_right hv (by positivity)
        _ ≤ _ := ge
        _ ≤ (unit:ℝ)*(unit*g.L)^(r+1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ loPos.le h.1 _) sp.le
        _ = _ := by rw [mul_pow]; ring
    have a' := Real.log_le_log (by positivity) a
    have b' := Real.log_le_log hz b
    rw [Real.log_pow] at a' b'
    simp only [pow_zero,one_mul,levelLog,le_div_iff₀ lg,div_le_iff₀ lg]
    exact ⟨a',by simpa using b'⟩
  | succ n ih =>
    let m := r/2^(n+1)
    have mv := move g h m u v hz hu hv
    rw [bin] at hc
    have hs := ih _ _ (r%2^(n+1)) (by positivity) mv.1 mv.2 hc
    have eq : levelLog g ((z/g.L^m)^2) = 2*(levelLog g z - m) := by
      unfold levelLog
      rw [Real.log_pow,Real.log_div hz.ne' (by positivity),Real.log_pow]
      push_cast
      field_simp
    rw [eq] at hs
    have em : (r:ℝ) = ((r%2^(n+1):ℕ):ℝ) + 2^(n+1)*(m:ℝ) := by
      exact_mod_cast (Nat.mod_add_div r (2^(n+1))).symm
    rw [pow_succ (2:ℝ)] at em ⊢
    constructor
    · linear_combination hs.1 + em
    · linear_combination hs.2 - em

lemma verified (g : Roots) (h : Tight g) (x w : ℕ) (hp : 0 < x)
    (c : verify x w = true) : |(w:ℝ) - Q * levelLog g x| ≤ 1 := by
  have b : ((x*unit:ℕ):ℝ) = (unit:ℝ) * x := by push_cast;ring
  have s := binSound g h 56 (x*unit) (x*unit) w (z:=x)
    (by positivity) b.le b.ge c
  rw [show (2:ℝ)^56=(Q:ℝ) by norm_num [Q]] at s
  apply abs_le.mpr
  constructor <;> linarith

theorem seedCert :
    ∀ p ∈ catalog, 0 < p.1 ∧ verify p.1 p.2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem seqCert : ∀ q : Bool, ∀ k : Fin 65,
    verify (value q k.val) (wt q k.val) = true ∧ wt q k.val ≤ 100 * Q := by decide +kernel

theorem digits (g : Roots) (acc : Accurate g) (h : Tight g) (q : Bool) (k : ℕ) (hk : k ≤ 64) :
    |(wt q k:ℝ) - Q * levelLog g (value q k)| ≤ 1 :=
  verified g h _ _ (level_value_pos g acc q k) (seqCert q ⟨k,by omega⟩).1

lemma lead_eq (q : Bool) : wt q 64 = lead q + Q*64 ∧ lead q ≤ 100*Q := by
  cases q <;> decide +kernel

theorem bigDigit (g : Roots) (acc : Accurate g) (h : Tight g) (q : Bool) :
    |(lead q:ℝ) - Q * levelLog g (amp q g.L)| ≤ 2 := by
  have d := abs_le.mp (digits g acc h q 64 (by omega))
  rw [(lead_eq q).1] at d
  push_cast at d
  have b := abs_le.mp (level_error g acc q 64)
  unfold error at b
  push_cast at b
  unfold Q at d ⊢
  push_cast at d ⊢
  apply abs_le.mpr
  constructor <;> linarith

end Hunt

namespace Hunt
open Barker065026 Finset

lemma closeOk (w z r : ℕ) (j : ℤ) (hz : z ≤ 100*Q)
    (h : |(w:ℝ) - z - Q * (j:ℝ)| ≤ r) : close w z r = true := by
  have y : |(w:ℤ) - z - Q * j| ≤ r := by exact_mod_cast h
  have l := abs_le.mp y
  have b : ((w+100*Q-z+r:ℕ):ℤ) = ((w:ℤ)-z-Q*j+r) + Q*(100+j) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    ring
  have t : 0 ≤ (w:ℤ)-z-Q*j+r := by linarith
  have c : ((w:ℤ)-z-Q*j+r) % Q ≤ (w:ℤ)-z-Q*j+r := by
    have le := Nat.mod_le ((w:ℤ)-z-Q*j+r).toNat Q
    have e := (Int.ofNat_le.mpr le)
    rw [Int.natCast_emod,Int.toNat_of_nonneg t] at e
    exact e
  unfold close
  rw [Nat.ble_eq]
  have v : (((w+100*Q-z+r)%Q : ℕ):ℤ) ≤ 2*(r:ℤ) := by
    rw [Int.natCast_emod,b,Int.add_mul_emod_self_left]
    linarith
  exact_mod_cast v

set_option maxHeartbeats 0 in
theorem capCert : ∀ q : Bool, ∀ i : Fin 55, let k := i.val
    cap q false (k+1) ≤ cap q false k ∧ cap q true (k+1) ≤ cap q true k ∧
    cap q false (k+1) + wt q k + 3 ≤ cap q false k + k*Q + lead q ∧
    cap q true (k+1) + k*Q + lead q + 3 ≤ cap q true k + wt q k ∧
    cap false false k + cap true false k + cap q true k + 50 ≤ radius k ∧
    cap false true k + cap true true k + cap q false k + 50 ≤ radius k := by decide +kernel

theorem limitsOk (g : Roots) (acc : Accurate g) (tight : Tight g) (q : Bool)
    (n k : ℕ) (fuel : n+k=55) (s : Finset ℕ) (hs : ∀ i ∈ s, k ≤ i) :
    -(cap q true k:ℝ) ≤ Q * ∑ i ∈ s, error g q i ∧
    (Q:ℝ) * (∑ i ∈ s, error g q i) ≤ cap q false k := by
  induction n generalizing k s with
  | zero =>
    have ek : k=55 := by omega
    subst k
    have e := abs_le.mp (sum_error g acc q s 55 hs)
    have low : cap q true 55 = 1 := by cases q <;> decide +kernel
    have high : cap q false 55 = 1 := by cases q <;> decide +kernel
    rw [low,high]
    unfold Q
    push_cast
    constructor <;> linarith only [e]
  | succ n ih =>
    obtain ⟨c1,c2,c3,c4,_,_⟩ := capCert q ⟨k,by omega⟩
    have a1 : (cap q false (k+1):ℝ) ≤ cap q false k := by exact_mod_cast c1
    have a2 : (cap q true (k+1):ℝ) ≤ cap q true k := by exact_mod_cast c2
    by_cases h : k ∈ s
    · have a3 : (cap q false (k+1):ℝ)+wt q k+3 ≤ cap q false k + (k:ℝ)*Q + lead q :=
        by exact_mod_cast c3
      have a4 : (cap q true (k+1):ℝ)+(k:ℝ)*Q+lead q+3 ≤ cap q true k + (wt q k:ℝ) :=
        by exact_mod_cast c4
      have sub (i : ℕ) (hi : i ∈ s.erase k) : k+1 ≤ i :=
        Nat.lt_of_le_of_ne (hs _ (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm
      have v := ih (k+1) (by omega) _ sub
      have d := abs_le.mp (digits g acc tight q k (by omega))
      have a := abs_le.mp (bigDigit g acc tight q)
      rw [← add_sum_erase _ _ h]
      unfold error at v ⊢
      constructor <;> linarith only [a3,a4,v,d,a]
    · have sub (i : ℕ) (hi : i ∈ s) : k+1 ≤ i :=
        Nat.lt_of_le_of_ne (hs _ hi) (fun e => h (e.symm ▸ hi))
      have v := ih (k+1) (by omega) _ sub
      constructor <;> linarith only [a1,a2,v]

theorem tightPhase (g : Roots) (acc : Accurate g) (tight : Tight g) (B : ℕ) (bp : 0 < B)
    (q : Bool) (k t : ℕ) (o e : Finset ℕ) (hk : k ≤ 42)
    (ko : ∀ i ∈ o, k ≤ i) (ke : ∀ i ∈ e, k ≤ i) (kt : k ≤ t)
    (hit : B*(∏i∈o,value false i)*(∏i∈e,value true i)=value q t) :
    ∃ j : ℤ, |(Q:ℝ) * (levelLog g B + o.card * levelLog g (amp false g.L) +
      e.card * levelLog g (amp true g.L) - levelLog g (amp q g.L) - j)| ≤ (radius k:ℝ)-50 := by
  refine ⟨(t:ℤ)-(∑i∈o,(i:ℤ))-(∑i∈e,(i:ℤ)),?_⟩
  have eq := log_from_hit g acc {B} o e (by simpa using bp) q t (by simpa using hit)
  rw [sum_singleton] at eq
  have x := limitsOk g acc tight false (55-k) k (by omega) o ko
  have y := limitsOk g acc tight true (55-k) k (by omega) e ke
  have z := limitsOk g acc tight q (55-k) k (by omega) {t} (by simpa using kt)
  rw [sum_singleton] at z
  obtain ⟨_,_,_,_,a,b⟩ := capCert q ⟨k,by omega⟩
  have a' : (cap false false k:ℝ) + cap true false k + cap q true k + 50 ≤ radius k :=
    by exact_mod_cast a
  have b' : (cap false true k:ℝ) + cap true true k + cap q false k + 50 ≤ radius k :=
    by exact_mod_cast b
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [a',b',x,y,z,congrArg ((Q:ℝ)*·) eq]

def Good (g : Roots) (B c w : ℕ) : Prop :=
  0 < B ∧ |(w:ℝ) - Q * levelLog g B| ≤ c

lemma append (g : Roots) {B c w x z : ℕ}
    (good : Good g B c w) (xp : 0 < x)
    (h : |(z:ℝ) - Q * levelLog g x| ≤ 1) : Good g (B*x) (c+1) (w+z) := by
  have eq : levelLog g (B*x : ℕ) = levelLog g B + levelLog g x := by
    simp [levelLog,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr good.1.ne')
      (Nat.cast_ne_zero.mpr xp.ne'),add_div]
  refine ⟨Nat.mul_pos good.1 xp,?_⟩
  rw [eq]
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp good.2,abs_le.mp h]

lemma times {r : ℝ} (a : ℕ) (h : |r| ≤ 2) :
    -(2*(a:ℝ)) ≤ (a:ℝ)*r ∧ (a:ℝ)*r ≤ 2*a := by
  have e := abs_le.mp h
  constructor
  · linarith only [mul_le_mul_of_nonneg_left e.1 (Nat.cast_nonneg (α:=ℝ) a)]
  · linarith only [mul_le_mul_of_nonneg_left e.2 (Nat.cast_nonneg (α:=ℝ) a)]

theorem testOk (g : Roots) (acc : Accurate g) (tight : Tight g) (q : Bool)
    (B c w k t : ℕ) (o e : Finset ℕ) (good : Good g B c w)
    (sz : c + o.card + e.card ≤ 10)
    (ko : ∀ i ∈ o, k ≤ i) (ke : ∀ i ∈ e, k ≤ i) (kt : k ≤ t)
    (hit : B*(∏i∈o,value false i)*(∏i∈e,value true i)=value q t) :
    k ≤ 42 → test k o.card e.card w q = true := by
  intro hk
  obtain ⟨j,h⟩ := tightPhase g acc tight B good.1 q k t o e hk ko ke kt hit
  apply closeOk _ _ _ j (lead_eq q).2
  have sz' : (c:ℝ) + o.card + e.card ≤ 10 := by exact_mod_cast sz
  have a := times o.card (bigDigit g acc tight false)
  have b := times e.card (bigDigit g acc tight true)
  have d := abs_le.mp (bigDigit g acc tight q)
  have p := abs_le.mp good.2
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [a,b,d,p,sz',abs_le.mp h,Nat.cast_nonneg (α:=ℝ) c]

lemma last (g : Roots) (acc : Accurate g) (tight : Tight g) (q : Bool)
    (B c w k : ℕ) (o e : Finset ℕ) (good : Good g B c w)
    (sz : c + o.card + e.card ≤ 10) (hk : k ≤ 42)
    (ko : ∀ i ∈ o, k ≤ i) (ke : ∀ i ∈ e, k ≤ i)
    (ho : o ⊆ range (k+q.toNat)) (he : e ⊆ range k)
    (hit : B*(∏i∈o,value false i)*(∏i∈e,value true i)=value q k) :
    stopAt k o.card e.card w q = false := by
  have ee : e = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact absurd (mem_range.mp (he hi)) (not_lt.mpr (ke i hi))
  subst e
  have mem (i : ℕ) (h : i ∈ o) : i = k ∧ q.toNat = 1 := by
    have x := mem_range.mp (ho h)
    have y := ko i h
    have bo : q.toNat ≤ 1 := by cases q <;> decide
    omega
  have small : o.card ≤ q.toNat := by
    by_cases h : o = ∅
    · simp [h]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    rw [(mem i hi).2]
    have b : o ⊆ {k} := fun a ha => mem_singleton.mpr (mem a ha).1
    simpa using card_le_card b
  rw [prod_empty,mul_one] at hit
  have hz : levelLog g B + o.card * levelLog g (value false k) = levelLog g (value q k) := by
    rw [← hit]
    have p : 0 < ∏i∈o,value false i := prod_pos fun i _ => level_value_pos g acc false i
    have eq : levelLog g (B*(∏i∈o,value false i) : ℕ) =
        levelLog g B + levelLog g (∏i∈o,value false i : ℕ) := by
      simp only [levelLog,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr good.1.ne')
        (Nat.cast_ne_zero.mpr p.ne'),add_div]
    rw [eq,log_product g _ o (fun i _ => level_value_pos g acc false i)]
    congr 1
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i h
    rw [(mem i h).1]
  have ok : close (w + o.card * wt false k) (wt q k) 50 = true := by
    apply closeOk _ _ _ 0 (seqCert q ⟨k,by omega⟩).2
    have d := times o.card (le_trans (digits g acc tight false k (by omega)) (by norm_num))
    have s : (c:ℝ) + o.card ≤ 10 := by exact_mod_cast (show c + o.card ≤ 10 by omega)
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [s,abs_le.mp good.2,d,abs_le.mp (digits g acc tight q k (by omega)),
        congrArg ((Q:ℝ)*·) hz, Nat.cast_nonneg (α:=ℝ) c]
  have bl : Nat.blt q.toNat o.card = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Nat.blt_eq] at h
    omega
  simp [stopAt,ok,bl]

def base (i a b : ℕ) (q : Bool) :=
  (i*width+a*lead false+b*lead true+100*Q-lead q+radius 0)%Q

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem binsOk : ∀ i : Fin 64, ∀ a b : Fin 11, ∀ q : Bool, a.val + b.val ≤ 10 →
    (base i.val a.val b.val q ≤ 2*radius 0 ∨ Q ≤ base i.val a.val b.val q + width) →
    (a.val,b.val,q) ∈ bucket i.val := by decide +kernel

theorem slotMatch (w s r : ℕ) (h : (w+s)%Q ≤ 2*r) :
    (slot w*width+s)%Q ≤ 2*r ∨ Q ≤ (slot w*width+s)%Q + width := by
  unfold slot Q width at *
  omega

lemma bucketed (w a b : ℕ) (q : Bool) (ha : a+b ≤ 10) (h : test 0 a b w q = true) :
    (a,b,q) ∈ bucket (slot w) := by
  have sm : slot w < 64 := by unfold slot Q width;omega
  apply binsOk ⟨slot w,sm⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ q ha
  have l := (lead_eq q).2
  let s := a*lead false+b*lead true+100*Q-lead q+radius 0
  have e (x : ℕ) : x+a*lead false+b*lead true+100*Q-lead q+radius 0=x+s := by
    unfold s;omega
  unfold test close at h
  rw [Nat.ble_eq,e] at h
  unfold base
  rw [e]
  exact slotMatch _ _ _ h

end Hunt

namespace Hunt
open Barker065026 Finset

lemma advance {k : ℕ} {o : Finset ℕ} (h : ∀ i ∈ o, k ≤ i) (a : k ∉ o) :
    ∀ i ∈ o, k+1 ≤ i := by
  intro i hi
  exact Nat.lt_of_le_of_ne (h i hi) (fun he => a (he.symm ▸ hi))

lemma rest {k : ℕ} {o : Finset ℕ} (h : ∀ i ∈ o, k ≤ i) :
    ∀ i ∈ o.erase k, k+1 ≤ i :=
  advance (fun i a => h i (mem_of_mem_erase a)) (notMem_erase _ _)

lemma safe (g : Roots) (acc : Accurate g) (tight : Tight g) (q : Bool)
    (n k t : ℕ) (fuel : n+k = 42) (kt : k ≤ t)
    (o e : Finset ℕ) (ko : ∀ i ∈ o, k ≤ i) (ke : ∀ i ∈ e, k ≤ i)
    (ho : o ⊆ range (t+q.toNat)) (he : e ⊆ range t)
    (B c w : ℕ) (good : Good g B c w) (sz : c+o.card+e.card ≤ 10)
    (pass : tree n k o.card e.card w q = true) :
    B*(∏i∈o,value false i)*(∏i∈e,value true i) ≠ value q t := by
  intro hit
  induction n generalizing k o e B c w with
  | zero =>
    change (!test k o.card e.card w q) = true at pass
    rw [testOk g acc tight q B c w k t o e good sz ko ke kt hit (by omega)] at pass
    contradiction
  | succ n ih =>
    change (!test k o.card e.card w q ||
      (stopAt k o.card e.card w q &&
       tree n (k+1) o.card e.card w q &&
       (o.card == 0 || tree n (k+1) (o.card-1) e.card (w+wt false k) q) &&
       (e.card == 0 || tree n (k+1) o.card (e.card-1) (w+wt true k) q) &&
       (o.card == 0 || e.card == 0 || tree n (k+1) (o.card-1) (e.card-1)
         (w+wt false k+wt true k) q))) = true at pass
    rw [testOk g acc tight q B c w k t o e good sz ko ke kt hit (by omega)] at pass
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at pass
    obtain ⟨⟨⟨⟨st,a⟩,b⟩,d⟩,f⟩ := pass
    have kn : k+1 ≤ t := by
      by_contra! h
      have eqt : t = k := by omega
      subst t
      rw [last g acc tight q B c w k o e good sz (by omega) ko ke ho he hit] at st
      contradiction
    have addX := append g good (level_value_pos g acc false k)
      (digits g acc tight false k (by omega))
    have addY := append g good (level_value_pos g acc true k)
      (digits g acc tight true k (by omega))
    have fn : n+(k+1)=42 := by omega
    by_cases x : k ∈ o
    · have xp := card_pos.mpr (show o.Nonempty from ⟨k,x⟩)
      rw [← mul_prod_erase _ _ x] at hit
      by_cases y : k ∈ e
      · have yp := card_pos.mpr (show e.Nonempty from ⟨k,y⟩)
        rw [← mul_prod_erase _ _ y] at hit
        have both := append g addX (level_value_pos g acc true k)
          (digits g acc tight true k (by omega))
        refine ih _ fn kn (o.erase k) (e.erase k) (rest ko) (rest ke)
          ((erase_subset _ _).trans ho) ((erase_subset _ _).trans he) _ _ _ both ?_ ?_ ?_
        · rw [card_erase_of_mem x,card_erase_of_mem y];omega
        · rw [card_erase_of_mem x,card_erase_of_mem y]
          simpa [xp.ne',yp.ne'] using f
        · rw [← hit];ring
      · refine ih _ fn kn (o.erase k) e (rest ko) (advance ke y)
          ((erase_subset _ _).trans ho) he _ _ _ addX ?_ ?_ ?_
        · rw [card_erase_of_mem x];omega
        · rw [card_erase_of_mem x]
          simpa [xp.ne'] using b
        · rw [← hit];ring
    · by_cases y : k ∈ e
      · have yp := card_pos.mpr (show e.Nonempty from ⟨k,y⟩)
        rw [← mul_prod_erase _ _ y] at hit
        refine ih _ fn kn o (e.erase k) (advance ko x) (rest ke)
          ho ((erase_subset _ _).trans he) _ _ _ addY ?_ ?_ ?_
        · rw [card_erase_of_mem y];omega
        · rw [card_erase_of_mem y]
          simpa [yp.ne'] using d
        · rw [← hit];ring
      · exact ih _ fn kn o e (advance ko x) (advance ke y) ho he B c w good sz a hit

lemma seeds_ok (g : Roots) (tight : Tight g) (r : List (ℕ × ℕ))
    (ok : ∀ p ∈ r, 0 < p.1 ∧ verify p.1 p.2 = true)
    (p : Finset ℕ) (hp : p ⊆ (r.map Prod.fst).toFinset)
    (B c w : ℕ) (good : Good g B c w) (sz : c + p.card ≤ 10)
    (pass : inspect r c w = true) :
    ∃ z, Good g (B*∏a∈p,a) (c+p.card) z ∧ checkCounts (c+p.card) z = true := by
  induction r generalizing p B c w with
  | nil =>
    have : p = ∅ := by simpa using hp
    subst p
    exact ⟨w,by simpa using good,by simpa using (show checkCounts c w = true from pass)⟩
  | cons x r ih =>
    change (inspect r c w && (c == 10 || inspect r (c+1) (w+x.2))) = true at pass
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp pass
    have or' : ∀ y ∈ r, 0 < y.1 ∧ verify y.1 y.2 = true :=
      fun y hy => ok y (List.mem_cons_of_mem _ hy)
    have sub : ∀ a ∈ p, a ≠ x.1 → a ∈ (r.map Prod.fst).toFinset := by
      intro a ha ne
      simpa only [List.map_cons,List.toFinset_cons,mem_insert,or_iff_right ne] using hp ha
    by_cases b : x.1 ∈ p
    · have hpos := card_pos.mpr (show p.Nonempty from ⟨_,b⟩)
      have hd : c ≠ 10 := by omega
      have right : inspect r (c+1) (w+x.2) = true := by simpa [hd] using h
      obtain ⟨xp,hv⟩ := ok x (List.mem_cons_self ..)
      have small : p.erase x.1 ⊆ (r.map Prod.fst).toFinset :=
        fun a ha => sub a (mem_of_mem_erase ha) (ne_of_mem_erase ha)
      have card := card_erase_of_mem b
      have d := ih or' _ small _ _ _ (append g good xp (verified g tight _ _ xp hv))
        (by omega) right
      rw [show c+1+(p.erase x.1).card=c+p.card by omega,mul_assoc,
        mul_prod_erase p (fun a => a) b] at d
      exact d
    · exact ih or' p (fun a ha => sub a ha (fun e => b (e ▸ ha))) B c w good sz l

end Hunt

namespace Hunt
private theorem fork (p : ℕ × ℕ) (r : List (ℕ × ℕ)) (c w : ℕ)
    (l : inspect r c w = true) (h : inspect r (c+1) (w+p.2) = true) :
    inspect (p :: r) c w = true := by
  change (inspect r c w && (c == 10 || inspect r (c+1) (w+p.2))) = true
  rw [l,h];simp

set_option maxHeartbeats 0 in
private theorem leaf1 : inspect (catalog.drop 5) 0 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf2 : inspect (catalog.drop 5) 1 205821949080701916 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf3 : inspect (catalog.drop 5) 1 181161847912844137 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf4 : inspect (catalog.drop 5) 2 386983796993546053 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group1 : inspect (catalog.drop 3) 0 0 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 0 0
  (fork (25, 205821949080701916) (catalog.drop 5) 0 0
  leaf1 leaf2) (fork (25, 205821949080701916) (catalog.drop 5) 1 181161847912844137
  leaf3 leaf4))
set_option maxHeartbeats 0 in
private theorem leaf5 : inspect (catalog.drop 5) 1 140495337403666174 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf6 : inspect (catalog.drop 5) 2 346317286484368090 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf7 : inspect (catalog.drop 5) 2 321657185316510311 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf8 : inspect (catalog.drop 5) 3 527479134397212227 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group2 : inspect (catalog.drop 3) 1 140495337403666174 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 1 140495337403666174
  (fork (25, 205821949080701916) (catalog.drop 5) 1 140495337403666174
  leaf5 leaf6) (fork (25, 205821949080701916) (catalog.drop 5) 2 321657185316510311
  leaf7 leaf8))
set_option maxHeartbeats 0 in
private theorem leaf9 : inspect (catalog.drop 5) 1 88642688606033866 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf10 : inspect (catalog.drop 5) 2 294464637686735782 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf11 : inspect (catalog.drop 5) 2 269804536518878003 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf12 : inspect (catalog.drop 5) 3 475626485599579919 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group3 : inspect (catalog.drop 3) 1 88642688606033866 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 1 88642688606033866
  (fork (25, 205821949080701916) (catalog.drop 5) 1 88642688606033866
  leaf9 leaf10) (fork (25, 205821949080701916) (catalog.drop 5) 2 269804536518878003
  leaf11 leaf12))
set_option maxHeartbeats 0 in
private theorem leaf13 : inspect (catalog.drop 5) 2 229138026009700040 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf14 : inspect (catalog.drop 5) 3 434959975090401956 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf15 : inspect (catalog.drop 5) 3 410299873922544177 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf16 : inspect (catalog.drop 5) 4 616121823003246093 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group4 : inspect (catalog.drop 3) 2 229138026009700040 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 2 229138026009700040
  (fork (25, 205821949080701916) (catalog.drop 5) 2 229138026009700040
  leaf13 leaf14) (fork (25, 205821949080701916) (catalog.drop 5) 3 410299873922544177
  leaf15 leaf16))
set_option maxHeartbeats 0 in
private theorem leaf17 : inspect (catalog.drop 5) 1 44321344303016933 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf18 : inspect (catalog.drop 5) 2 250143293383718849 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf19 : inspect (catalog.drop 5) 2 225483192215861070 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf20 : inspect (catalog.drop 5) 3 431305141296562986 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group5 : inspect (catalog.drop 3) 1 44321344303016933 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 1 44321344303016933
  (fork (25, 205821949080701916) (catalog.drop 5) 1 44321344303016933
  leaf17 leaf18) (fork (25, 205821949080701916) (catalog.drop 5) 2 225483192215861070
  leaf19 leaf20))
set_option maxHeartbeats 0 in
private theorem leaf21 : inspect (catalog.drop 5) 2 184816681706683107 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf22 : inspect (catalog.drop 5) 3 390638630787385023 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf23 : inspect (catalog.drop 5) 3 365978529619527244 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf24 : inspect (catalog.drop 5) 4 571800478700229160 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group6 : inspect (catalog.drop 3) 2 184816681706683107 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 2 184816681706683107
  (fork (25, 205821949080701916) (catalog.drop 5) 2 184816681706683107
  leaf21 leaf22) (fork (25, 205821949080701916) (catalog.drop 5) 3 365978529619527244
  leaf23 leaf24))
set_option maxHeartbeats 0 in
private theorem leaf25 : inspect (catalog.drop 5) 2 132964032909050799 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf26 : inspect (catalog.drop 5) 3 338785981989752715 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf27 : inspect (catalog.drop 5) 3 314125880821894936 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf28 : inspect (catalog.drop 5) 4 519947829902596852 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group7 : inspect (catalog.drop 3) 2 132964032909050799 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 2 132964032909050799
  (fork (25, 205821949080701916) (catalog.drop 5) 2 132964032909050799
  leaf25 leaf26) (fork (25, 205821949080701916) (catalog.drop 5) 3 314125880821894936
  leaf27 leaf28))
set_option maxHeartbeats 0 in
private theorem leaf29 : inspect (catalog.drop 5) 3 273459370312716973 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf30 : inspect (catalog.drop 5) 4 479281319393418889 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf31 : inspect (catalog.drop 5) 4 454621218225561110 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem leaf32 : inspect (catalog.drop 5) 5 660443167306263026 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem group8 : inspect (catalog.drop 3) 3 273459370312716973 = true :=
  (fork (17, 181161847912844137) (catalog.drop 4) 3 273459370312716973
  (fork (25, 205821949080701916) (catalog.drop 5) 3 273459370312716973
  leaf29 leaf30) (fork (25, 205821949080701916) (catalog.drop 5) 4 454621218225561110
  leaf31 leaf32))
set_option maxHeartbeats 0 in
theorem search_ok : inspect catalog 0 0 = true :=
  (fork (2, 44321344303016933) (catalog.drop 1) 0 0
  (fork (4, 88642688606033866) (catalog.drop 2) 0 0
  (fork (9, 140495337403666174) (catalog.drop 3) 0 0
  group1 group2) (fork (9, 140495337403666174) (catalog.drop 3) 1 88642688606033866
  group3 group4)) (fork (4, 88642688606033866) (catalog.drop 2) 1 44321344303016933
  (fork (9, 140495337403666174) (catalog.drop 3) 1 44321344303016933
  group5 group6) (fork (9, 140495337403666174) (catalog.drop 3) 2 132964032909050799
  group7 group8)))

end Hunt

open Barker065026 Finset
namespace Hunt
lemma term (q : Bool) (t : ℕ) : value q t = b (17+2*t+q.toNat) := by
  cases q
  · exact (bx t).symm
  · rw [show 17+2*t+true.toNat = 18+2*t by simp; omega]
    exact (byval t).symm

lemma short (q : Bool) (t : ℕ) (p o e : Finset ℕ) (ho : o ⊆ range (t+q.toNat))
    (he : e ⊆ range t) (sc : p.card = 0 ∧ o.card+e.card ≤ 1) :
    (∏a∈p,a)*(∏i∈o,value false i)*(∏i∈e,value true i) ≠ value q t := by
  have sm := sc.2
  rw [card_eq_zero.mp sc.1,prod_empty,one_mul,term]
  by_cases z : o.card = 0
  · rw [card_eq_zero.mp z,prod_empty,one_mul]
    by_cases v : e.card = 0
    · rw [card_eq_zero.mp v,prod_empty]
      exact ne_of_lt ((show 1 = b 1 by decide).trans_lt (strict_b (by omega)))
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show e.card=1 by omega)
    have h := mem_range.mp (he (mem_singleton_self i))
    rw [prod_singleton,term]
    exact ne_of_lt (strict_b (by simp;omega))
  · have e0 : e = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show o.card=1 by omega)
    have h := mem_range.mp (ho (mem_singleton_self i))
    have r : q.toNat ≤ 1 := by cases q <;> decide
    rw [e0,prod_empty,mul_one,prod_singleton,term]
    exact ne_of_lt (strict_b (by simp;omega))
end Hunt

open Hunt
theorem OMA.solution : OMA.R_oeis_a065026_R2.H1 := by
  intro q t p o e hp ho he sz
  change (∏a∈p,a)*(∏i∈o,value false i)*(∏i∈e,value true i) ≠ value q t
  by_cases sm : p.card = 0 ∧ o.card + e.card ≤ 1
  · exact Hunt.short q t p o e ho he sm
  obtain ⟨g,acc,tight⟩ := getRoot
  have start : Good g 1 0 0 := by simp [Good,levelLog]
  obtain ⟨w,good,pass⟩ := seeds_ok g tight catalog seedCert p hp 1 0 0 start
    (by omega) search_ok
  rw [one_mul,zero_add] at good
  rw [zero_add] at pass
  intro hit
  have tr := testOk g acc tight q _ _ _ 0 t o e good sz (by simp) (by simp)
    (Nat.zero_le _) hit (by decide)
  have incl := bucketed w o.card e.card q (by omega) tr
  unfold checkCounts at pass
  have done := List.all_eq_true.mp pass _ incl
  have sm' : ¬ 10 < p.card + o.card + e.card := by omega
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq,Nat.blt_eq,sm',
    sm,false_or] at done
  exact safe g acc tight q 42 0 t rfl (by omega) o e
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) ho he _ _ _ good sz done hit
