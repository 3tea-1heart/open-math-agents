import OMAStatements.S_arxiv_2312_08911

/-
本文件改编自 Wentao Li 与 GPT-6.2 Astra 的 Ballier–Stein 反例形式化
A non-virtually-free group with decidable domino problem (2026)
https://hexagonmath.org/2612.07733v1
https://github.com/VictorLiwentao/ballier-stein-domino (1b2b4b8)
保留下列有限群、频率、匹配与有理可行性引理，并合并为单文件。
原项目使用 Apache License 2.0，许可证全文见本文件末尾。

FiniteDomino 部分针对上游二生成元输入重新构造群和判定程序。
每次枚举有限群扩张，直到在有限商上找到铺法或在有限窗口中排除铺法。
任意长窗口可铺时，超滤极限给出全局铺法，频率匹配进而给出可铺的有限商。
这保证搜索在每一步终止，因而可以利用 Mathlib 的 Computable.find。
有限子群的阶无界排除了有限指数自由子群，所以第一个等价式已产生矛盾。
-/

section
/-! Exact rational feasibility for the finite cylinder and matching systems of
Ballier–Stein. A constraint is an affine form required to be nonnegative. -/
namespace BallierStein.Balance

structure Form (n : ℕ) where
  constant : ℚ
  coeff : Fin n → ℚ
  deriving DecidableEq

def ofCoeffs (n : ℕ) (coeff : Fin n → ℚ) (constant : ℚ) : Form n :=
  ⟨constant, coeff⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def eval {n : ℕ} (p : Form n) (x : Fin n → K) : K :=
  p.constant + ∑ i, (p.coeff i : K) * x i

def Satisfies {n : ℕ} (sys : List (Form n)) (x : Fin n → K) : Prop :=
  ∀ p ∈ sys, 0 ≤ eval p x

def Feasible (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (sys : List (Form n)) : Prop := ∃ x : Fin n → K, Satisfies sys x

def tail {n : ℕ} (p : Form (n+1)) : Form n := ⟨p.constant, fun i => p.coeff i.succ⟩

def scaled {n : ℕ} (a : ℚ) (p : Form n) : Form n :=
  ⟨a * p.constant, fun i => a * p.coeff i⟩

def difference {n : ℕ} (p r : Form n) : Form n :=
  ⟨p.constant - r.constant, fun i => p.coeff i - r.coeff i⟩

def boundary {n : ℕ} (p : Form (n+1)) : Form n := scaled (-(p.coeff 0)⁻¹) (tail p)

theorem eval_scaled {n : ℕ} (a : ℚ) (p : Form n) (x : Fin n → K) :
    eval (scaled a p) x = (a : K) * eval p x := by
  simp [eval, scaled, mul_assoc, mul_add, Finset.mul_sum]

theorem eval_difference {n : ℕ} (p r : Form n) (x : Fin n → K) :
    eval (difference p r) x = eval p x - eval r x := by
  simp [eval, difference, sub_mul, Finset.sum_sub_distrib]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_tail {n : ℕ} (p : Form (n+1)) (x : Fin (n+1) → K) :
    eval p x = (p.coeff 0 : K) * x 0 + eval (tail p) (fun i => x i.succ) := by
  simp only [eval, tail, Fin.sum_univ_succ (fun i => (p.coeff i : K)*x i)]
  ring

theorem eval_boundary {n : ℕ} (p : Form (n+1)) (x : Fin n → K) :
    eval (boundary p) x = -(eval (tail p) x) / (p.coeff 0 : K) := by
  simp [boundary, eval_scaled, div_eq_mul_inv, mul_comm]

omit [IsStrictOrderedRing K] in
private theorem zero_iff {n} (p : Form (n+1)) (h : p.coeff 0 = 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ 0 ≤ eval (tail p) (fun i => x i.succ) := by simp [eval_tail p x,h]

private theorem lower_iff {n} (p : Form (n+1)) (h : 0 < p.coeff 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ eval (boundary p) (fun i => x i.succ) ≤ x 0 := by
  rw [eval_tail,eval_boundary,div_le_iff₀ (show 0 < (p.coeff 0 : K) by exact_mod_cast h)]
  constructor <;> intro h' <;> linarith only [h']

private theorem upper_iff {n} (p : Form (n+1)) (h : p.coeff 0 < 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ x 0 ≤ eval (boundary p) (fun i => x i.succ) := by
  rw [eval_tail,eval_boundary,le_div_iff_of_neg (show (p.coeff 0 : K) < 0 by exact_mod_cast h)]
  constructor <;> intro h' <;> linarith only [h']

def flat {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (p.coeff 0=0))
def lower {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (0<p.coeff 0))
def upper {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (p.coeff 0<0))

def eliminate {n} (sys : List (Form (n+1))) : List (Form n) :=
  (flat sys).map tail ++ (lower sys).flatMap (fun p =>
    (upper sys).map (fun r => difference (boundary r) (boundary p)))

private theorem projected {n} (sys : List (Form (n+1))) (y : Fin n → K) :
    Satisfies (eliminate sys) y ↔
    (∀ p ∈ flat sys, 0 ≤ eval (tail p) y) ∧
    (∀ p ∈ lower sys, ∀ r ∈ upper sys, eval (boundary p) y ≤ eval (boundary r) y) := by
  simp only [Satisfies,eliminate,List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · intro h
    exact ⟨fun p hp => h _ (Or.inl ⟨p,hp,rfl⟩),
      fun p hp r hr => sub_nonneg.mp (eval_difference _ _ y ▸ h _ (Or.inr ⟨p,hp,r,hr,rfl⟩))⟩
  · rintro ⟨hz,hp⟩ _ (⟨p,h,rfl⟩ | ⟨p,h,r,hr,rfl⟩)
    · exact hz p h
    · rw [eval_difference]; exact sub_nonneg.mpr (hp p h r hr)

def pick (L U : Finset K) : K :=
  if h : L.Nonempty then L.max' h else if j : U.Nonempty then U.min' j else 0

omit [IsStrictOrderedRing K] in
private theorem pick_bounds (L U : Finset K) (cross : ∀ x∈L, ∀ y∈U,x≤y) :
    (∀ x∈L,x≤pick L U) ∧ (∀ y∈U,pick L U≤y) := by
  by_cases h : L.Nonempty
  · simp only [pick,dif_pos h]
    exact ⟨fun x hx => L.le_max' x hx, cross _ (L.max'_mem h)⟩
  · refine ⟨fun x hx => False.elim (h ⟨x,hx⟩),?_⟩
    intro y hy
    have j : U.Nonempty := ⟨y,hy⟩
    simpa [pick,h,j] using U.min'_le y hy

def extend {n} (sys : List (Form (n+1))) (y : Fin n → K) : Fin (n+1) → K :=
  Fin.cons (pick ((lower sys).map (fun p => eval (boundary p) y)).toFinset
    ((upper sys).map (fun p => eval (boundary p) y)).toFinset) y

theorem extend_correct {n} (sys : List (Form (n+1))) (y : Fin n → K)
    (h : Satisfies (eliminate sys) y) : Satisfies sys (extend sys y) := by
  obtain ⟨hz,hp⟩ := (projected sys y).mp h
  let v := fun (p : Form (n+1)) => eval (boundary p) y
  let L := ((lower sys).map v).toFinset
  let U := ((upper sys).map v).toFinset
  have cross : ∀ x∈L, ∀ z∈U, x≤z := by
    intro x hx z hzz
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzz)
    exact hp _ pm _ rm
  obtain ⟨left,right⟩ := pick_bounds L U cross
  intro p pm
  rcases lt_trichotomy (p.coeff 0) 0 with neg|eq|pos
  · apply (upper_iff _ neg _).mpr
    change pick L U ≤ v p
    apply right
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [upper,pm,neg],rfl⟩)
  · apply (zero_iff _ eq _).mpr
    exact hz p (by simp [flat,pm,eq])
  · apply (lower_iff _ pos _).mpr
    change v p ≤ pick L U
    apply left
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [lower,pm,pos],rfl⟩)

theorem eliminate_correct {n} (sys : List (Form (n+1))) (x : Fin (n+1) → K)
    (h : Satisfies sys x) : Satisfies (eliminate sys) (fun i => x i.succ) := by
  apply (projected _ _).mpr
  constructor
  · intro p hp
    simp [flat] at hp
    exact (zero_iff p hp.2 x).mp (h p hp.1)
  · intro p hp r hr
    simp [lower] at hp
    simp [upper] at hr
    exact ((lower_iff p hp.2 x).mp (h p hp.1)).trans ((upper_iff r hr.2 x).mp (h r hr.1))

/-- If both signs force the same boundary, substituting it avoids forming every
pair of upper and lower bounds. This occurs for the marginal equations. -/
def fixedProjection {n} (sys : List (Form (n+1))) (b : Form n) : List (Form n) :=
  (flat sys).map tail ++ (lower sys).map (fun p => difference b (boundary p)) ++
    (upper sys).map (fun r => difference (boundary r) b)

private theorem fixedProjection_correct {n} (sys : List (Form (n+1))) (b : Form n)
    (lb : b ∈ (lower sys).map boundary) (ub : b ∈ (upper sys).map boundary) (y : Fin n → K) :
    Satisfies (fixedProjection sys b) y ↔ Satisfies (eliminate sys) y := by
  rw [projected]
  obtain ⟨l,hl,elb⟩ := List.mem_map.mp lb
  obtain ⟨u,hu,eub⟩ := List.mem_map.mp ub
  simp only [fixedProjection,Satisfies,List.mem_append,List.mem_map]
  constructor
  · intro h
    refine ⟨fun p hp => h _ (Or.inl (Or.inl ⟨p,hp,rfl⟩)),?_⟩
    intro p hp r hr
    exact (sub_nonneg.mp ((eval_difference _ _ y) ▸ h _ (Or.inl (Or.inr ⟨p,hp,rfl⟩)))).trans
      (sub_nonneg.mp ((eval_difference _ _ y) ▸ h _ (Or.inr ⟨r,hr,rfl⟩)))
  · rintro ⟨hz,hp⟩ _ ((⟨p,h,rfl⟩|⟨p,h,rfl⟩)|⟨r,h,rfl⟩)
    · exact hz p h
    · rw [eval_difference, ←eub]
      exact sub_nonneg.mpr (hp _ h u hu)
    · rw [eval_difference, ←elb]
      exact sub_nonneg.mpr (hp l hl _ h)

/-- Materialize coefficients so back-substitution and the next projection share
their values rather than evaluating nested closures repeatedly. -/
def materialize {n} (p : Form n) : Form n :=
  let v := Vector.ofFn p.coeff
  ⟨p.constant, fun i => v[i.val]⟩

@[simp] theorem materialize_eq {n} (p : Form n) : materialize p = p := by
  cases p
  simp [materialize]

/-- Deduplicate each projection and substitute any known equality first. -/
def compactProjection {n} (sys : List (Form (n+1))) :=
  let l := (lower sys).map boundary
  let u := (upper sys).map boundary
  (match l.find? (fun p => decide (p ∈ u)) with
    | some b => fixedProjection sys b
    | none => eliminate sys).map materialize |>.eraseDups

omit [IsStrictOrderedRing K] in
private theorem sat_eraseDups {n} (s : List (Form n)) (y : Fin n → K) :
    Satisfies s.eraseDups y ↔ Satisfies s y := by simp [Satisfies]

theorem compactProjection_correct {n} (sys : List (Form (n+1))) (y : Fin n → K) :
    Satisfies (compactProjection sys) y ↔ Satisfies (eliminate sys) y := by
  unfold compactProjection
  simp only [sat_eraseDups]
  have hmap (l : List (Form n)) : l.map materialize = l := by induction l <;> simp [*]
  rw [hmap]
  split
  next b h =>
    exact fixedProjection_correct _ _ (List.mem_of_find?_eq_some h)
      (of_decide_eq_true (List.find?_some (p := fun p => decide (p ∈ (upper sys).map boundary)) h)) _
  next => rfl

def readPoint {n} (v : Vector ℚ n) (i : Fin n) := v[i.val]

/-- Store each reconstructed rational point so the next substitution shares
its coordinates. -/
def solveVector : {n : ℕ} → List (Form n) → Option (Vector ℚ n)
  | 0, sys => if sys.all (fun p => decide (0 ≤ p.constant)) then some #v[] else none
  | _+1, sys => (solveVector (compactProjection sys)).map fun y =>
    Vector.ofFn (extend sys (readPoint y))

/-- Fourier–Motzkin elimination, returning rational values for every variable
when feasible. All data operations use executable rational arithmetic. -/
def solve {n} (sys : List (Form n)) : Option (Fin n → ℚ) := (solveVector sys).map readPoint

private theorem solve_zero (sys : List (Form 0)) :
    solve sys = if sys.all (fun p => decide (0 ≤ p.constant)) then some Fin.elim0 else none := by
  simp only [solve,solveVector]
  split
  · apply congrArg some
    exact Subsingleton.elim _ _
  · rfl

private theorem solve_succ {n} (sys : List (Form (n+1))) :
    solve sys = (solve (compactProjection sys)).map (extend sys) := by
  simp only [solve,solveVector,Option.map_map]
  congr 1
  funext x i
  simp [readPoint]

theorem solve_sound : ∀ {n} (sys : List (Form n)) (x : Fin n → ℚ),
    solve sys = some x → Satisfies sys x := by
  intro n
  induction n with
  | zero =>
    intro sys x h p hp
    simp only [solve_zero] at h
    split at h
    next ok =>
      have c := List.all_eq_true.mp ok p hp
      simpa [eval] using (of_decide_eq_true c : 0 ≤ p.constant)
    next => contradiction
  | succ n ih =>
    intro sys x h
    simp only [solve_succ,Option.map_eq_some_iff] at h
    obtain ⟨y,hy,rfl⟩ := h
    exact extend_correct sys y ((compactProjection_correct _ _).mp (ih _ _ hy))

theorem solve_complete {n} (sys : List (Form n)) (h : Feasible K sys) : (solve sys).isSome := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    have all : sys.all (fun p => decide (0≤p.constant)) := by
      apply List.all_eq_true.mpr
      intro p hp
      have z : (0:K)≤p.constant := by simpa [eval] using hx p hp
      exact decide_eq_true (by exact_mod_cast z)
    simp [solve_zero,all]
  | succ n ih =>
    obtain ⟨x,hx⟩ := h
    simpa [solve_succ] using ih (compactProjection sys) ⟨_,(compactProjection_correct _ _).mpr (eliminate_correct sys x hx)⟩

theorem solve_correct {n} (sys : List (Form n)) : (solve sys).isSome ↔ Feasible K sys := by
  refine ⟨?_,solve_complete sys⟩
  intro h
  cases eq : solve sys with
  | none => simp [eq] at h
  | some x =>
    refine ⟨fun i => (x i : K),?_⟩
    intro p hp
    have ok := solve_sound sys x eq p hp
    unfold eval at ok ⊢
    have castOk : (0:K) ≤ ((p.constant + ∑ i,p.coeff i*x i : ℚ) : K) := by exact_mod_cast ok
    change 0 ≤ (Rat.castHom K) (p.constant + ∑ i,p.coeff i*x i) at castOk
    simpa only [map_add,map_sum,map_mul,Rat.coe_castHom] using castOk

end BallierStein.Balance
end

section
namespace BallierStein.Balance
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def constForm (n : ℕ) (c : ℚ) : Form n := ⟨c,fun _ => 0⟩
def variableForm {n : ℕ} (i : Fin n) : Form n := ⟨0,fun j => if i=j then 1 else 0⟩
def sumForms {n : ℕ} {B : Type*} [Fintype B] (f : B → Form n) : Form n :=
  ⟨∑ i,(f i).constant,fun j => ∑ i,(f i).coeff j⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem eval_const {n} (c : ℚ) (x : Fin n → F) : eval (constForm n c) x = c := by
  simp [eval,constForm]
omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem eval_variable {n} (i : Fin n) (x : Fin n → F) : eval (variableForm i) x = x i := by
  unfold eval variableForm
  simp only [Rat.cast_zero,zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne; simp [Ne.symm ne]
  · simp
@[simp] theorem eval_sumForms {n} {B : Type*} [Fintype B] (f : B → Form n) (x : Fin n → F) :
    eval (sumForms f) x = ∑ i,eval (f i) x := by
  change (Rat.castHom F) (∑ i,(f i).constant) +
    ∑ j, (Rat.castHom F) (∑ i,(f i).coeff j)*x j = _
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (j : Fin n) (i : B) => (Rat.castHom F) ((f i).coeff j) * x j)]
  simp [eval,Finset.sum_add_distrib]

def equation {n} (p q : Form n) := [difference p q,difference q p]
@[simp] theorem satisfies_equation {n} (p q : Form n) (x : Fin n → F) :
    Satisfies (equation p q) x ↔ eval p x=eval q x := by
  simp [Satisfies,equation,eval_difference,le_antisymm_iff, and_comm]

variable {B J : Type*} [DecidableEq B] [Fintype B]
abbrev Var (B : Type*) := B ⊕ (B × B)

local instance (priority := high) : BEq (Var B) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Var B) where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

def varList (bs : List B) : List (Var B) :=
  bs.map Sum.inl ++ bs.flatMap (fun b => bs.map (fun d => Sum.inr (b,d)))
def index (bs : List B) (i : Var B) : Fin ((varList bs).length+1) :=
  ⟨(varList bs).idxOf i,Nat.lt_succ_of_le List.idxOf_le_length⟩
def pForm (bs : List B) (b : B) := variableForm (index bs (.inl b))
def qForm (bs : List B) (b d : B) := variableForm (index bs (.inr (b,d)))

/-- All inequalities use integral coefficients; the total mass constraint
normalizes the one-site distribution before the denominator-clearing step. -/
def system (bs : List B) (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) : List (Form ((varList bs).length+1)) :=
  let P := pForm bs
  let Q := qForm bs
  let Z := constForm _ 0
  equation (sumForms P) (constForm _ 1) ++
  bs.flatMap (fun b =>
    [P b] ++ (if ok b then [] else equation (P b) Z) ++
    equation (sumForms (Q b)) (P b) ++ equation (sumForms (fun d => Q d b)) (P b) ++
    js.flatMap (fun j => equation (P (shift j b)) (P b)) ++
    bs.flatMap (fun d => [Q b d] ++ if allowed b d then [] else equation (Q b d) Z))

structure Marginals (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) (p : B → F) (q : B → B → F) : Prop where
  total : ∑ b,p b=1
  pos : ∀ b,0≤p b
  pairPos : ∀ b d,0≤q b d
  row : ∀ b,∑ d,q b d=p b
  col : ∀ d,∑ b,q b d=p d
  stationary : ∀ j∈js,∀ b,p (shift j b)=p b
  bad : ∀ b,ok b=false → p b=0
  forbidden : ∀ b d,allowed b d=false → q b d=0

omit [IsStrictOrderedRing F] in
private theorem sat_append {n} (a b : List (Form n)) (x : Fin n → F) :
    Satisfies (a++b) x ↔ Satisfies a x ∧ Satisfies b x := by
  simp only [Satisfies,List.mem_append]
  constructor
  · intro h; exact ⟨fun p h' => h p (.inl h'),fun p h' => h p (.inr h')⟩
  · rintro ⟨ha,hb⟩ p (h|h)
    · exact ha p h
    · exact hb p h

omit [IsStrictOrderedRing F] in
private theorem sat_flatMap {I : Type*} {n} (l : List I) (f : I → List (Form n)) (x : Fin n → F) :
    Satisfies (l.flatMap f) x ↔ ∀ i∈l,Satisfies (f i) x := by
  simp only [Satisfies,List.mem_flatMap]
  constructor
  · intro h i hi p hp; exact h p ⟨i,hi,hp⟩
  · rintro h p ⟨i,hi,hp⟩; exact h i hi p hp

omit [IsStrictOrderedRing F] in
private theorem sat_guard {n} (t : Bool) (l : List (Form n)) (x : Fin n → F) :
    Satisfies (if t then [] else l) x ↔ (t=false → Satisfies l x) := by
  cases t <;> simp [Satisfies]

omit [IsStrictOrderedRing F] in
private theorem sat_single {n} (p : Form n) (x : Fin n → F) :
    Satisfies [p] x ↔ 0≤eval p x := by simp [Satisfies]

theorem system_correct (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) (x : Fin ((varList bs).length+1) → F) :
    Satisfies (system bs js shift ok allowed) x ↔ Marginals js shift ok allowed
      (fun b => x (index bs (.inl b))) (fun b d => x (index bs (.inr (b,d)))) := by
  simp only [system,sat_append,sat_flatMap,sat_guard,sat_single,satisfies_equation,
    eval_sumForms,pForm,qForm,eval_variable,eval_const,Rat.cast_one,Rat.cast_zero,covers,
    forall_const]
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht,fun b=>(h b).1.1.1.1.1,fun b d => ((h b).2 d).1,
      fun b=>(h b).1.1.1.2,fun b=>(h b).1.1.2,fun j hj b=>(h b).1.2 j hj,
      fun b=>(h b).1.1.1.1.2,fun b d=>((h b).2 d).2⟩
  · intro h
    exact ⟨h.total,fun b => ⟨⟨⟨⟨⟨h.pos b,h.bad b⟩,h.row b⟩,h.col b⟩,fun j hj=>h.stationary j hj b⟩,
      fun d=>⟨h.pairPos b d,h.forbidden b d⟩⟩⟩

omit [DecidableEq B] [Fintype B] in
theorem variable_mem (bs : List B) (covers : ∀ b,b∈bs) (i : Var B) : i∈varList bs := by
  cases i with
  | inl b => simp [varList,covers]
  | inr bd => rcases bd with ⟨b,d⟩; simp [varList,covers]

def assign (bs : List B) (z : Var B → F) (i : Fin ((varList bs).length+1)) : F :=
  ((varList bs)[i.val]?.map z).getD 0

omit [LinearOrder F] [IsStrictOrderedRing F] [Fintype B] in
theorem assign_index (bs : List B) (covers : ∀ b,b∈bs) (z : Var B → F) (i : Var B) :
    assign bs z (index bs i)=z i := by
  simp [assign,index,List.getElem?_idxOf (variable_mem bs covers i)]

def denominator {n} (x : Fin n → ℚ) : ℕ := ∏ i,(x i).den
def integralWeight {n} (x : Fin n → ℚ) (i : Fin n) : ℕ :=
  (x i).num.toNat * ∏ j ∈ Finset.univ.erase i,(x j).den

theorem denominator_pos {n} (x : Fin n → ℚ) : 0<denominator x :=
  Finset.prod_pos (fun i _ => (x i).den_pos)

theorem integralWeight_eq {n} (x : Fin n → ℚ) (i : Fin n) (h : 0≤x i) :
    (integralWeight x i : ℚ) = (denominator x : ℚ)*x i := by
  let d := ∏ j ∈ Finset.univ.erase i,(x j).den
  have dm : denominator x=d*(x i).den := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have e : (↑(x i).den : ℚ)*x i=(x i).num := by
    have z := (x i).num_div_den
    have den : ((x i).den : ℚ)≠0 := by exact_mod_cast (x i).den_ne_zero
    rw [div_eq_iff den] at z
    rw [mul_comm]; exact z.symm
  have m : (((x i).num.toNat : ℕ) : ℚ) = (x i).num := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)]
  change ((↑((x i).num.toNat*d) : ℚ))=_
  rw [dm,Nat.cast_mul,Nat.cast_mul,m,mul_assoc,e,mul_comm]

/-- A constructive procedure returning all the integer block and edge counts,
or none if the finite marginal problem has no solution over the reals. -/
def solveCounts (bs : List B) (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) : Option ((B → ℕ) × (B → B → ℕ)) :=
  (solve (system bs js shift ok allowed)).map fun x =>
    (fun b => integralWeight x (index bs (.inl b)), fun b d => integralWeight x (index bs (.inr (b,d))))

theorem solveCounts_isSome (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) :
    (solveCounts bs js shift ok allowed).isSome ↔
      ∃ (p : B → F) (q : B → B → F), Marginals js shift ok allowed p q := by
  simp only [solveCounts,Option.isSome_map,solve_correct (K:=F),Feasible]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_,(system_correct bs covers js shift ok allowed _).mp hx⟩
  · rintro ⟨p,q,h⟩
    let z : Var B → F := Sum.elim p (fun bd=>q bd.1 bd.2)
    refine ⟨assign bs z,(system_correct bs covers js shift ok allowed _).mpr ?_⟩
    simpa only [assign_index bs covers, z,Sum.elim_inl,Sum.elim_inr] using h

structure IntegralMarginals (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) (P : B → ℕ) (Q : B → B → ℕ) : Prop where
  mass : ∃ b,0<P b
  row : ∀ b,∑ d,Q b d=P b
  col : ∀ d,∑ b,Q b d=P d
  stationary : ∀ j∈js,∀ b,P (shift j b)=P b
  localOK : ∀ b,0<P b → ok b=true
  pairOK : ∀ b d,0<Q b d → allowed b d=true

theorem solveCounts_sound (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) {P : B → ℕ} {Q : B → B → ℕ}
    (h : solveCounts bs js shift ok allowed=some (P,Q)) :
    IntegralMarginals js shift ok allowed P Q := by
  simp only [solveCounts,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,hpair⟩ := h
  let p := fun b => x (index bs (.inl b))
  let q := fun b d => x (index bs (.inr (b,d)))
  have hM : Marginals js shift ok allowed p q :=
    (system_correct bs covers js shift ok allowed x).mp (solve_sound _ _ hx)
  have first := congrArg Prod.fst hpair
  have snd := congrArg Prod.snd hpair
  have eP b : (P b : ℚ) = (denominator x : ℚ)*p b := by
    rw [←show (fun b => integralWeight x (index bs (.inl b)))=P from first]
    exact integralWeight_eq _ _ (hM.pos b)
  have eQ b d : (Q b d : ℚ) = (denominator x : ℚ)*q b d := by
    rw [←show (fun b d => integralWeight x (index bs (.inr (b,d))))=Q from snd]
    exact integralWeight_eq _ _ (hM.pairPos b d)
  constructor
  · by_contra! hz
    have hsum : (∑ b,(P b : ℚ)) = 0 := Finset.sum_eq_zero (fun b _=>by simp [Nat.eq_zero_of_le_zero (hz b)])
    simp only [eP,←Finset.mul_sum,hM.total,mul_one,Nat.cast_eq_zero] at hsum
    exact (denominator_pos x).ne' hsum
  · intro b
    have z : (∑ d,(Q b d : ℚ))=(P b : ℚ) := by simp only [eQ,←Finset.mul_sum,hM.row,eP]
    exact_mod_cast z
  · intro d
    have z : (∑ b,(Q b d : ℚ))=(P d : ℚ) := by simp only [eQ,←Finset.mul_sum,hM.col,eP]
    exact_mod_cast z
  · intro j hj b
    have z : (P (shift j b) : ℚ)=(P b : ℚ) := by simp only [eP,hM.stationary j hj b]
    exact_mod_cast z
  · intro b hp
    by_contra! h
    have z := eP b
    simp only [hM.bad b (Bool.eq_false_iff.mpr h),mul_zero,Nat.cast_eq_zero] at z
    omega
  · intro b d hp
    by_contra! h
    have z := eQ b d
    simp only [hM.forbidden b d (Bool.eq_false_iff.mpr h),mul_zero,Nat.cast_eq_zero] at z
    omega

end BallierStein.Balance
end

section
namespace BallierStein.Stage

universe u v
variable {B : Type u} {S : Type v} [Fintype B]

/-- The copies of each colour after clearing the denominators of the edge marginals. -/
abbrev Vertices (p : B → ℕ) := (b : B) × Fin (p b)

noncomputable def splitFiber (n : B → ℕ) {m : ℕ} (h : ∑ b, n b = m) :
    Fin m ≃ ((b : B) × Fin (n b)) :=
  (Fintype.equivFinOfCardEq (α := (b : B) × Fin (n b)) (by simpa using h)).symm

/-- The outgoing and incoming slots for a generator are in bijection: an edge
of type (b,c) joins its source slot to the same numbered target slot. -/
noncomputable def matchEdges (p : B → ℕ) (q : B → B → ℕ)
    (row : ∀ b, ∑ c, q b c = p b) (col : ∀ c, ∑ b, q b c = p c) :
    Equiv.Perm (Vertices p) :=
  (Equiv.sigmaCongrRight fun b => splitFiber (q b) (row b)).trans
    (({ toFun := fun z => ⟨z.2.1,z.1,z.2.2⟩
        invFun := fun z => ⟨z.2.1,z.1,z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } :
      ((b : B) × (c : B) × Fin (q b c)) ≃ ((c : B) × (b : B) × Fin (q b c))).trans
      (Equiv.sigmaCongrRight fun c => (splitFiber (fun b => q b c) (col c)).symm))

theorem matchEdges_allowed (p : B → ℕ) (q : B → B → ℕ)
    (row : ∀ b, ∑ c, q b c = p b) (col : ∀ c, ∑ b, q b c = p c)
    (L : B → B → Prop) (support : ∀ b c, 0 < q b c → L b c) (v : Vertices p) :
    L v.1 ((matchEdges p q row col v).1) := by
  rcases v with ⟨b,i⟩
  let z := splitFiber (q b) (row b) i
  change L b z.1
  exact support b z.1 (Nat.zero_lt_of_lt z.2.isLt)


end BallierStein.Stage
end

section
namespace BallierStein.Stage

universe u
variable {K A : Type u} [Group K] [Fintype K] [DecidableEq K] [Fintype A]
variable (C D : Subgroup K) (θ : C ≃* D)

/-- Finite counts of K-blocks and t-adjacent K-blocks. -/
structure Counts (C D : Subgroup K) (θ : C ≃* D)
    (inside : (K → A) → Prop) (edge : A → A → Prop) where
  p : (K → A) → ℕ
  q : (K → A) → (K → A) → ℕ
  mass : ∃ b, 0 < p b
  row : ∀ b, ∑ d,q b d = p b
  col : ∀ d, ∑ b,q b d = p d
  stationary : ∀ (k : K) b,p (fun x => b (k*x)) = p b
  localOK : ∀ b,0 < p b → inside b
  join : ∀ b d,0 < q b d → ∀ c : C,edge (b (θ c : K)) (d c)

def shift (k : K) : Equiv.Perm (K → A) :=
  { toFun := fun b x => b (k*x)
    invFun := fun b x => b (k⁻¹*x)
    left_inv := fun b => by funext x; simp [←mul_assoc]
    right_inv := fun b => by funext x; simp [←mul_assoc] }

variable {C D θ} {inside : (K → A) → Prop} {edge : A → A → Prop}

/-- Match an outgoing coset with an incoming coset. Their representatives
need not be related in K. Each match works simultaneously for every letter
on the coset by the support constraint on q. -/
theorem match_coset (m : Counts C D θ inside edge) (k l : K) :
    ∃ P : Equiv.Perm (Vertices m.p), ∀ v (c : C),
       edge (v.1 (k*(θ c : K))) ((P v).1 (l*(c : K))) := by
  let q' := fun b d => m.q (shift k b) (shift l d)
  have hr b : ∑ d, q' b d = m.p b := by
    change (∑ d,m.q (shift k b) (shift l d)) = _
    rw [Equiv.sum_comp (shift l),m.row]
    exact m.stationary _ _
  have hc d : ∑ b, q' b d = m.p d := by
    change (∑ b,(fun b' => m.q b' (shift l d)) (shift k b)) = _
    rw [Equiv.sum_comp (shift k) (fun b' => m.q b' (shift l d)),m.col]
    exact m.stationary _ _
  exact ⟨matchEdges m.p q' hr hc,matchEdges_allowed m.p q' hr hc _ (fun b d h=>m.join _ _ h)⟩

/-- Implement the stable letter after writing a group element as its coset
representative times a subgroup element. -/
def sew {V R J : Type*} (outE inE : K ≃ R × J) (pairs : R → Equiv.Perm V) :
    Equiv.Perm (V × K) where
  toFun v := (pairs (outE v.2).1 v.1,inE.symm (outE v.2))
  invFun v := ((pairs (inE v.2).1).symm v.1,outE.symm (inE v.2))
  left_inv v := by simp
  right_inv v := by simp

/-- Right multiplication on copies of K, expressed as a homomorphism to
permutations by taking inverses. -/
def rightInv (V : Type*) : K →* Equiv.Perm (V × K) where
  toFun k := (Equiv.refl V).prodCongr (Equiv.mulRight k⁻¹)
  map_one' := by ext v : 1; simp
  map_mul' k l := by ext ⟨v,g⟩ : 1; simp [mul_assoc]

theorem hnn_quotient_of_counts (m : Counts C D θ inside edge) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q)
      (π : HNNExtension K C D θ →* Q), Function.Surjective π ∧ ∃ x : Q → A, ∀ h,
        inside (fun k : K => x (h * π (HNNExtension.of k))) ∧
        edge (x h) (x (h * π HNNExtension.t)) := by
  classical
  obtain ⟨R,hR,_⟩ := D.exists_isComplement_left 1
  obtain ⟨T,hT,_⟩ := C.exists_isComplement_left 1
  have card : Nat.card R = Nat.card T := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
    calc
      Nat.card R * Nat.card C = Nat.card R * Nat.card D := by rw [Nat.card_congr θ.toEquiv]
      _ = Nat.card K := hR.card_mul_card
      _ = Nat.card T * Nat.card C := hT.card_mul_card.symm
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite T
  let j : R ≃ T := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)
  choose P hp using fun r : R => match_coset m (r:K) (j r : K)
  let outE := hR.equiv.trans ((Equiv.refl R).prodCongr θ.symm.toEquiv)
  let inE := hT.equiv.trans (j.symm.prodCongr (Equiv.refl C))
  let U := sew outE inE P
  let V := Vertices m.p
  let φ := rightInv (K:=K) V
  have sew_at (v : V) (r : R) (c : C) :
      U (v,r.val*(θ c : K)) = (P r v,(j r : K)*(c : K)) := by
    change (P (hR.equiv (r.val*(θ c : K))).1 v,
      hT.equiv.symm (j (hR.equiv (r.val*(θ c : K))).1,θ.symm (hR.equiv (r.val*(θ c : K))).2)) = _
    rw [show hR.equiv (r.val*(θ c : K)) = (r,θ c) from hR.equiv.apply_symm_apply (r,θ c)]
    simp only [MulEquiv.symm_apply_apply]; rfl
  have rel (c : C) : U⁻¹ * φ (c:K) = φ (θ c : K) * U⁻¹ := by
    apply inv_injective
    rw [mul_inv_rev,mul_inv_rev,inv_inv,←map_inv,←map_inv]
    ext ⟨v,k⟩ : 1
    obtain ⟨⟨r,d⟩,rfl⟩ := (hR.equiv.symm).surjective k
    obtain ⟨c',rfl⟩ := θ.surjective d
    change ((U (v,r.val*(θ c' : K))).1, (U (v,r.val*(θ c' : K))).2*((c:K)⁻¹)⁻¹) = _
    rw [sew_at]
    change (_,((j r : K)*(c' : K))*((c:K)⁻¹)⁻¹) = U (v,(r.val*(θ c' : K))*((θ c : K)⁻¹)⁻¹)
    simp only [inv_inv,mul_assoc,←Subgroup.coe_mul,←map_mul]
    exact (sew_at v r (c'*c)).symm
  let f := HNNExtension.lift φ U⁻¹ rel
  obtain ⟨b,hb⟩ := m.mass
  let v₀ : V × K := (⟨b,0,hb⟩,1)
  let label (z : V × K) := z.1.1 z.2
  let x (h : f.range) := label (h.val⁻¹ v₀)
  refine ⟨↥f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,x,?_⟩
  intro h
  let w := h.val⁻¹ v₀
  have base (k : K) : x (h*f.rangeRestrict (HNNExtension.of k)) = w.1.1 (w.2*k) := by
    change label (((h.val*f (HNNExtension.of k))⁻¹) v₀) = _
    simp [f,mul_inv_rev,Equiv.Perm.mul_apply,φ,rightInv,w,label]
  have time : x (h*f.rangeRestrict HNNExtension.t) = label (U w) := by
    change label (((h.val*f HNNExtension.t)⁻¹) v₀) = _
    simp [f,w]
  constructor
  · simp_rw [base]
    apply m.localOK
    rw [m.stationary]; exact Nat.zero_lt_of_lt w.1.2.isLt
  · rw [time]
    change edge (label w) (label (U w))
    generalize w = z
    obtain ⟨v,k⟩ := z
    obtain ⟨⟨r,d⟩,rfl⟩ := (hR.equiv.symm).surjective k
    obtain ⟨c,rfl⟩ := θ.surjective d
    change edge (v.1 (r.val*(θ c : K))) (label (U (v,r.val*(θ c : K))))
    rw [sew_at]
    exact hp r v c

end BallierStein.Stage
end

section
namespace BallierStein.Balance
universe u
variable {K A : Type u} [Group K] [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]

/-- A successful run of the numerical solver supplies exactly the matching
certificate used to sew the finite group action at this HNN stage. -/
def hnnCountsOfSuccess (blocks : List (K → A)) (covers : ∀ b,b∈blocks)
    (marks : List K) (marksCover : ∀ k,k∈marks) (C D : Subgroup K) (θ : C ≃* D)
    (inside : (K → A) → Prop) (edge : A → A → Prop)
    (ok : (K → A) → Bool) (allowed : (K → A) → (K → A) → Bool)
    (ok_sound : ∀ b,ok b=true → inside b)
    (allowed_sound : ∀ b d,allowed b d=true → ∀ c:C, edge (b (θ c : K)) (d c))
    (P : (K → A) → ℕ) (Q : (K → A) → (K → A) → ℕ)
    (result : solveCounts blocks marks (fun k b x => b (k*x)) ok allowed = some (P,Q)) :
    Stage.Counts C D θ inside edge :=
  let m := solveCounts_sound blocks covers _ _ _ _ result
  { p:=P, q:=Q, mass:=m.mass, row:=m.row, col:=m.col,
    stationary:=fun k b => m.stationary k (marksCover k) b,
    localOK:=fun b h=>ok_sound b (m.localOK b h),
    join:=fun b d h=>allowed_sound b d (m.pairOK b d h) }

end BallierStein.Balance
end

section
namespace BallierStein.Growth
open Function

variable {K : Type*} [Group K] (C D : Subgroup K) (θ : C ≃* D)

/-- The regular actions of two isomorphic subgroups of a finite group are intertwined
by a permutation of the ambient group: match their right transversals. -/
theorem intertwiner [Finite K] :
    ∃ e : Equiv.Perm K, ∀ c : C, ∀ x : K, e (c*x) = (θ c : K)*e x := by
  classical
  obtain ⟨S,hs,_⟩ := C.exists_isComplement_right 1
  obtain ⟨T,ht,_⟩ := D.exists_isComplement_right 1
  have card : Nat.card S = Nat.card T := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := C))
    calc
      _ = Nat.card K := hs.card_mul_card
      _ = Nat.card D * Nat.card T := ht.card_mul_card.symm
      _ = _ := by rw [Nat.card_congr θ.toEquiv]
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  let b : S ≃ T := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)
  let e := hs.equiv.trans ((θ.toEquiv.prodCongr b).trans ht.equiv.symm)
  refine ⟨e,fun c x => ?_⟩
  change ((θ (hs.equiv (c*x)).1 : D) : K) * (b (hs.equiv (c*x)).2 : K) =
    (θ c : K) * ((θ (hs.equiv x).1 : K) * (b (hs.equiv x).2 : K))
  rw [hs.equiv_mul_left c x]
  simp [mul_assoc]

/-- Left regular action on two independent copies of the underlying set. -/
def regular (K : Type*) [Group K] : K →* Equiv.Perm (K × Bool) where
  toFun k := (Equiv.mulLeft k).prodCongr (Equiv.refl _)
  map_one' := by ext p <;> simp
  map_mul' a b := by ext p <;> simp [mul_assoc]

theorem regular_injective : Injective (regular K) := by
  intro a b h
  have := congrArg (fun e : Equiv.Perm (K × Bool) => (e (1,false)).1) h
  simpa [regular] using this

noncomputable def flipCoset (C : Subgroup K) : Equiv.Perm (K × Bool) := by
  classical
  let f (p : K × Bool) := (p.1,if p.1 ∈ C then !p.2 else p.2)
  exact ⟨f,f,fun p=>by cases p; simp [f]; split <;> simp,fun p=>by cases p; simp [f]; split <;> simp⟩

noncomputable def time (C : Subgroup K) (e : Equiv.Perm K) : Equiv.Perm (K × Bool) :=
  (flipCoset C).trans (e.prodCongr (Equiv.refl _))

theorem time_apply (e : Equiv.Perm K) (x : K) (b : Bool) :
    time C e (x,b) = (e x,by classical exact if x ∈ C then !b else b) := rfl

/-- Twisting the intertwiner between the two copies on the coset C forces genuine growth.
In this finite quotient the old base is faithful, and the conjugate of some base element
does not belong to the image of the base. -/
theorem finite_growth_witness [Finite K] (proper : C ≠ ⊤) :
    ∃ ρ : HNNExtension K C D θ →* Equiv.Perm (K × Bool),
      Injective (ρ.comp HNNExtension.of) ∧
      ∃ k : K, ρ (HNNExtension.t * HNNExtension.of k * HNNExtension.t⁻¹) ∉
        (ρ.comp HNNExtension.of).range := by
  classical
  obtain ⟨e,he⟩ := intertwiner C D θ
  let T := time C e
  have rel (c : C) : T * regular K (c:K) = regular K (θ c : K) * T := by
    ext ⟨x,b⟩ : 1
    change time C e ((c:K)*x,b) = ((θ c : K)*(time C e (x,b)).1,(time C e (x,b)).2)
    simp only [time_apply,he]
    rw [C.mul_mem_cancel_left c.2]
  let ρ := HNNExtension.lift (regular K) T rel
  have base : ρ.comp HNNExtension.of = regular K := by ext k : 1; simp [ρ]
  obtain ⟨k,hk⟩ : ∃ k : K, k ∉ C := by
    by_contra! h
    exact proper (eq_top_iff.mpr (fun x _ => h x))
  refine ⟨ρ,base ▸ regular_injective,k,?_⟩
  rw [base]
  rintro ⟨l,hl⟩
  simp [ρ,map_mul] at hl
  have ht : regular K l * T = T * regular K k := by rw [hl]; simp [mul_assoc]
  have h := congrArg (fun z : Equiv.Perm (K × Bool) => (z (1,false)).2) ht
  change (time C e (1,false)).2 = (time C e (k*1,false)).2 at h
  simp [time_apply,hk] at h


end BallierStein.Growth
end

section
namespace BallierStein.Frequencies
open Finset Set Filter
open scoped Topology BigOperators

variable {G : Type*} [Group G]

/-- The actual sampled sites, parametrized by a base-group element and a layer. -/
def site (K : Subgroup G) (t : G) {n : ℕ} (p : K × Fin (n+1)) : G :=
  p.1.val * t^p.2.val

theorem distinct_sites (K : Subgroup G) (t : G) (degree : G → ℤ)
    (add : ∀ x y, degree (x*y) = degree x + degree y)
    (zero : ∀ k : K, degree k.val = 0) (one : degree t = 1) (n : ℕ) :
    Function.Injective (site K t (n := n)) := by
  have pow (j : ℕ) : degree (t^j) = j := by
    induction j with
    | zero => simpa using zero 1
    | succ j ih => rw [pow_succ,add,ih,one]; simp
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  change k.val*t^i.val=l.val*t^j.val at eq
  have e := congrArg degree eq
  simp only [add,zero,zero_add,pow] at e
  have ij : i=j := Fin.ext (by exact_mod_cast e)
  subst j
  have kl := mul_right_cancel eq
  exact Prod.ext (Subtype.ext kl) rfl

noncomputable def layerSum (K : Subgroup G) [Fintype K] (t : G) (f : G → ℝ) (j : ℕ) :=
  ∑ k : K, f (k.val*t^j)

noncomputable def mean (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) (f : G → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), layerSum K t f j) / ((n+1 : ℕ) * (Fintype.card K : ℝ))

theorem mean_const (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) (c : ℝ) :
    mean K t n (fun _ => c) = c := by
  simp [mean,layerSum,nsmul_eq_mul]
  field_simp [Fintype.card_ne_zero (α := K)]

theorem mean_mono (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) {f g : G → ℝ}
    (h : ∀ x, f x ≤ g x) : mean K t n f ≤ mean K t n g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

theorem mean_single_layer_perm (K : Subgroup G) [Fintype K] (a t : G) (f : G → ℝ) (j : ℕ)
    (conj : t^j * a * (t^j)⁻¹ ∈ K) :
    layerSum K t (fun x=>f (x*a)) j = layerSum K t f j := by
  let c : K := ⟨_,conj⟩
  calc
    _ = ∑ k : K, f ((k*c).val*t^j) := by
      apply sum_congr rfl
      intro k _
      simp [c,mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight c) (fun k : K => f (k.val*t^j))

theorem mean_a (K : Subgroup G) [Fintype K] (a t : G) (f : G → ℝ) (n : ℕ)
    (conj : ∀ j≤n,t^j*a*(t^j)⁻¹∈K) :
    mean K t n (fun x=>f (x*a)) = mean K t n f := by
  unfold mean
  congr 1
  apply sum_congr rfl
  intro j hj
  exact mean_single_layer_perm _ _ _ _ _ (conj _ (Nat.lt_succ_iff.mp (mem_range.mp hj)))

theorem mean_t (K : Subgroup G) [Fintype K] (t : G) (f : G → ℝ) (n : ℕ)
    (hf : ∀ x,f x∈Set.Icc 0 1) :
    |mean K t n (fun x=>f (x*t)) - mean K t n f| ≤ (1:ℝ)/(n+1) := by
  have shift (j : ℕ) : layerSum K t (fun x=>f (x*t)) j = layerSum K t f (j+1) := by
    simp only [layerSum,pow_succ,mul_assoc]
  have endBound (j : ℕ) : layerSum K t f j ∈ Set.Icc 0 (Fintype.card K : ℝ) := by
    constructor
    · exact sum_nonneg fun k _ => (hf _).1
    · simpa [layerSum] using (sum_le_sum (s:=univ) (fun (k : K) _ => (hf (k.val*t^j)).2))
  have card : (0:ℝ)< Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have size : (0:ℝ)<n+1 := by positivity
  unfold mean
  simp_rw [shift]
  rw [sum_range_succ, sum_range_succ' (f:=layerSum K t f) (n:=n),←sub_div,abs_div]
  simp only [Nat.cast_add,Nat.cast_one,abs_of_pos (mul_pos size card)]
  rw [div_le_div_iff₀ (mul_pos size card) size]
  have bound : |(∑ j∈range n,layerSum K t f (j+1))+layerSum K t f (n+1) -
      ((∑ j∈range n,layerSum K t f (j+1))+layerSum K t f 0)| ≤ Fintype.card K := by
    rw [abs_le]; constructor <;> linarith [(endBound 0).1,(endBound 0).2,(endBound (n+1)).1,(endBound (n+1)).2]
  nlinarith [mul_le_mul_of_nonneg_left bound size.le]


def UnitRange (f : G → ℝ) := ∀ x, f x ∈ Set.Icc 0 1

/-- A single coherent choice of limiting frequencies for all bounded finite
observations. Finite partition identities and all right translations hold exactly. -/
structure InvariantFrequencies (G : Type*) [Group G] where
  eval : (G → ℝ) → ℝ
  bounds : ∀ f, UnitRange f → eval f ∈ Set.Icc 0 1
  const : ∀ c ∈ Set.Icc (0:ℝ) 1, eval (fun _ => c) = c
  sum : ∀ {l : ℕ} (f : Fin l → G → ℝ), (∀ i, UnitRange (f i)) →
    UnitRange (fun x=>∑ i,f i x) → eval (fun x=>∑ i,f i x) = ∑ i,eval (f i)
  shift : ∀ f, UnitRange f → ∀ g : G, eval (fun x=>f (x*g)) = eval f

private theorem mean_sum {ι : Type*} [Fintype ι] (K : Subgroup G) [Fintype K]
    (t : G) (n : ℕ) (f : ι → G → ℝ) :
    mean K t n (fun x=>∑ i, f i x) = ∑ i,mean K t n (f i) := by
  simp only [mean,layerSum,div_eq_mul_inv,←Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_comm (s:=univ (α:=K)) (t:=univ (α:=ι))]
  rw [Finset.sum_comm]

/-- Følner averaging over the finite base groups gives a common invariant
frequency assignment. No invariant measure or stage decision theorem is assumed. -/
theorem invariant_frequencies (a t : G) (gen : Subgroup.closure ({a,t}:Set G)=⊤)
    (K : ℕ → Subgroup G) [∀ n,Fintype (K n)]
    (conj : ∀ n j,j≤n → t^j*a*(t^j)⁻¹ ∈ K n) : Nonempty (InvariantFrequencies G) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let avg (f : G → ℝ) (n : ℕ) := mean (K n) t n f
  let m (f : G → ℝ) := limUnder (U : Filter ℕ) (avg f)
  have bounded (f : G → ℝ) (h : UnitRange f) (n : ℕ) : avg f n ∈ Set.Icc 0 1 := by
    constructor
    · rw [←mean_const (K n) t n 0]
      exact mean_mono _ _ _ fun x => (h x).1
    · rw [←mean_const (K n) t n 1]
      exact mean_mono _ _ _ fun x => (h x).2
  have lim (f : G → ℝ) (h : UnitRange f) : Tendsto (avg f) (U : Filter ℕ) (𝓝 (m f)) := by
    apply tendsto_nhds_limUnder
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (avg f))
      (U.univ_mem' fun n => bounded f h n)
    exact ⟨z,hz⟩
  refine ⟨⟨m,fun f hf=>isClosed_Icc.mem_of_tendsto (lim f hf) (Eventually.of_forall (bounded f hf)),?_,?_,?_⟩⟩
  · intro c hc
    apply tendsto_nhds_unique (lim _ (fun _=>hc))
    simp [avg,mean_const]
  · intro l f hf hsum
    apply tendsto_nhds_unique (lim _ hsum)
    simpa [avg,mean_sum] using (tendsto_finsetSum _ fun i (_:i∈Finset.univ) => lim (f i) (hf i))
  · let T (g : G) (f : G → ℝ) := fun x=>f (x*g)
    let P (g : G) := ∀ f, UnitRange f → m (T g f)=m f
    have A : P a := by
      intro f h
      apply tendsto_nhds_unique (lim _ fun x => h (x*a))
      simpa only [T,avg,mean_a _ _ _ _ _ (conj _)] using lim f h
    have B : P t := by
      intro f h
      have diff := (lim (T t f) (fun x=>h (x*t))).sub (lim f h)
      have bound (n : ℕ) := mean_t (K n) t f n h
      have small := tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x:=(0:ℝ)) (f:=(U:Filter ℕ)))
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))
        (fun n=> abs_nonneg (avg (T t f) n-avg f n)) bound
      exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique diff.abs small))
    intro f hf g
    have hg : g∈Subgroup.closure ({a,t}:Set G) := by rw [gen]; trivial
    suffices P g from this f hf
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases (show x=a ∨ x=t by simpa using hx) with rfl|rfl
      · exact A
      · exact B
    | one => intro f _; simp [T]
    | mul x y _ _ hx hy =>
      intro f h
      have e := hx (T y f) (fun z=>h (z*y))
      simpa only [T,mul_assoc] using e.trans (hy f h)
    | inv x _ hx =>
      intro f h
      simpa [T] using (hx (T x⁻¹ f) (fun z=>h (z*x⁻¹))).symm

end BallierStein.Frequencies
end

section
namespace BallierStein.Frequencies
open Finset Set
open scoped BigOperators

variable {G : Type*} [Group G] {A B D : Type*}

noncomputable def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

private theorem indicator_bounds (P : Prop) : indicator P ∈ Set.Icc 0 1 := by
  classical
  by_cases h:P <;> simp [indicator,h]

noncomputable def distribution (m : InvariantFrequencies G) (f : G → B) (b : B) : ℝ :=
  m.eval (fun x=>indicator (f x=b))

theorem distribution_nonneg (m : InvariantFrequencies G) (f : G → B) (b : B) :
    0≤distribution m f b := (m.bounds _ fun _=>indicator_bounds _).1

theorem positive_realized (m : InvariantFrequencies G) (f : G → B) (b : B)
    (h : 0<distribution m f b) : ∃ x,f x=b := by
  classical
  by_contra! ne
  have zero := m.const 0 (by simp : (0:ℝ)∈Set.Icc 0 1)
  simp only [distribution,indicator,ne,ite_false,zero] at h
  exact lt_irrefl _ h

theorem finite_sum (m : InvariantFrequencies G) {ι : Type*} [Fintype ι] (f : ι → G → ℝ)
    (hf : ∀ i, UnitRange (f i)) (hs : UnitRange (fun x=>∑ i,f i x)) :
    m.eval (fun x=>∑ i,f i x) = ∑ i,m.eval (f i) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have eq (x : G) := Equiv.sum_comp e fun i=>f i x
  rw [←Equiv.sum_comp e (fun i=>m.eval (f i))]
  simp_rw [←eq]
  exact m.sum (fun i=>f (e i)) (fun i=>hf _) (fun x=>by dsimp only; rw [eq]; exact hs x)

theorem distribution_sum [Fintype B] (m : InvariantFrequencies G) (f : G → B) :
    ∑ b,distribution m f b=1 := by
  classical
  have norm (x:G) : (∑ b,indicator (f x=b))=1 := by simp [indicator]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by simp [norm])]
  simpa [norm] using m.const 1 (by simp)

theorem first_marginal [Fintype D] (m : InvariantFrequencies G) (f : G → B) (g : G → D) (b:B) :
    (∑ d,distribution m (fun x=>(f x,g x)) (b,d)) = distribution m f b := by
  classical
  have split (x:G) : (∑ d : D,indicator ((f x,g x)=(b,d)))=indicator (f x=b) := by
    by_cases h:f x=b <;> simp [indicator,h]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by dsimp only; rw [split]; exact indicator_bounds _)]
  simp_rw [split]

theorem second_marginal [Fintype B] (m : InvariantFrequencies G) (f : G → B) (g : G → D) (d:D) :
    (∑ b,distribution m (fun x=>(f x,g x)) (b,d)) = distribution m g d := by
  classical
  have split (x:G) : (∑ b : B,indicator ((f x,g x)=(b,d)))=indicator (g x=d) := by
    by_cases h:g x=d <;> simp [indicator,h]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by dsimp only; rw [split]; exact indicator_bounds _)]
  simp_rw [split]

variable {K C : Type*} [Group K] [Group C]

def block (ι : K →* G) (x : G → A) (u : G) : K → A := fun k=>x (u*ι k)

/-- Exact real feasibility of the base-block and stable-edge matching equations
from a tiling with the specified generator rules. -/
theorem block_frequencies [Fintype K] [Fintype A] [DecidableEq K]
    (m : InvariantFrequencies G) (ι : K →* G) (c θ : C →* K) (a : K) (t : G)
    (relation : ∀ s,ι (θ s)*t=t*ι (c s))
    (x : G → A) (La Lt : A → A → Prop)
    (xa : ∀ u, La (x u) (x (u*ι a))) (xt : ∀ u, Lt (x u) (x (u*t))) :
    ∃ (p : (K→A) → ℝ) (q : (K→A) → (K→A) → ℝ),
      (∀ b,0≤p b) ∧ (∑ b,p b)=1 ∧ (∀ b d,0≤q b d) ∧
      (∀ b,(∑ d,q b d)=p b) ∧ (∀ d,(∑ b,q b d)=p d) ∧
      (∀ k b,p (fun j=>b (k*j))=p b) ∧
      (∀ b,0<p b → ∀ k,La (b k) (b (k*a))) ∧
      (∀ b d,0<q b d → ∀ s,Lt (b (θ s)) (d (c s))) := by
  classical
  let f := block ι x
  let g (u:G) := f (u*t)
  let F (u:G) := (f u,g u)
  refine ⟨distribution m f,fun b d=>distribution m F (b,d),distribution_nonneg m f,
    distribution_sum ..,fun b d=>distribution_nonneg m F (b,d),first_marginal m f g,?_,?_,?_,?_⟩
  · intro d
    rw [second_marginal m f g]
    exact m.shift (fun x=>indicator (f x=d)) (fun _=>indicator_bounds _) t
  · intro k b
    have equivalence (u:G) : f u = (fun j=>b (k*j)) ↔ f (u*(ι k)⁻¹)=b := by
      constructor
      · intro e
        funext j
        have h := congrFun e (k⁻¹*j)
        simpa [f,block,mul_assoc] using h
      · intro e
        funext j
        have h := congrFun e (k*j)
        simpa [f,block,mul_assoc] using h
    simp only [distribution,equivalence]
    exact m.shift (fun x=>indicator (f x=b)) (fun _=>indicator_bounds _) (ι k)⁻¹
  · intro b hb k
    obtain ⟨u,rfl⟩ := positive_realized _ _ _ hb
    simpa [f,block,mul_assoc] using xa (u*ι k)
  · intro b d h s
    obtain ⟨u,eq⟩ := positive_realized _ _ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa [f,g,block,mul_assoc,relation] using xt (u*ι (θ s))

end BallierStein.Frequencies
end

section
namespace BallierStein

/-- A finite subgroup injects into the cosets of every finite-index free
subgroup. This uses only the triviality of finite-order elements in a free group. -/
theorem finite_subgroup_card_le_free_index {G : Type*} [Group G] (K F : Subgroup G)
    [Finite K] [F.FiniteIndex] [IsFreeGroup F] : Nat.card K ≤ F.index := by
  let q : K → G ⧸ F := fun x => ((x : G) : G ⧸ F)
  have inj : Function.Injective q := by
    intro x y heq
    have mem : (x : G)⁻¹ * (y : G) ∈ F := QuotientGroup.eq.mp heq
    let z : F := ⟨_,mem⟩
    have hz : IsOfFinOrder z := by
      obtain ⟨n,hn,pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (x⁻¹*y))
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext (congrArg (fun k : K => (k : G)) pow)⟩
    let e := (IsFreeGroup.mulEquiv F).symm
    have hz' : IsOfFinOrder (e z) := by
      obtain ⟨n,hn,pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [←map_pow,pow,map_one]⟩
    have one : z = 1 := e.injective (hz'.eq_one'.trans (map_one e).symm)
    exact Subtype.ext (inv_mul_eq_one.mp (congrArg Subtype.val one))
  exact Nat.card_le_card_of_injective q inj

theorem not_virtually_free_of_unbounded {G : Type*} [Group G]
    (unbounded : ∀ n : ℕ, ∃ K : Subgroup G, Finite K ∧ n < Nat.card K) :
    ¬ ∃ F : Subgroup G, F.FiniteIndex ∧ IsFreeGroup F := by
  rintro ⟨F,hI,hF⟩
  obtain ⟨K,hK,gt⟩ := unbounded F.index
  exact (not_lt_of_ge (finite_subgroup_card_le_free_index K F)) gt

end BallierStein
end


namespace FiniteDomino
open BallierStein OMA.S_arxiv_2312_08911
noncomputable section

abbrev Input := DominoInput 2
def A (d : Input) (x y : Fin d.1) := (x.val,y.val,(0 : Fin 2)) ∉ d.2
def T (d : Input) (x y : Fin d.1) := (x.val,y.val,(1 : Fin 2)) ∉ d.2

variable {G V : Type} [Group G] [Group V]
def lamp (a t : G) (i : ℕ) := t^i * a * (t^i)⁻¹
@[simp] theorem lamp_zero (a t : G) : lamp a t 0 = a := by simp [lamp]
theorem lamp_succ (a t : G) (i : ℕ) :
    lamp a t (i+1) = t * lamp a t i * t⁻¹ := by simp [lamp,pow_succ',mul_assoc]
@[simp] theorem map_lamp (p : G →* V) (a t : G) (i : ℕ) :
    p (lamp a t i) = lamp (p a) (p t) i := by simp [lamp]

def spanAt (a t : G) (n : ℕ) := Subgroup.closure {x | ∃ i < n, lamp a t i = x}
theorem inSpan (a t : G) {n i : ℕ} (hi : i < n) : lamp a t i ∈ spanAt a t n :=
  Subgroup.subset_closure ⟨i,hi,rfl⟩

theorem span_map (f : G →* V) (a t : G) (n : ℕ) :
    (spanAt a t n).map f = spanAt (f a) (f t) n := by
  unfold spanAt
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
    exact ⟨i,h,(map_lamp ..).symm⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,map_lamp ..⟩

/-- 一个有限群和两个标记。前 n+1 个共轭元生成有限基群 K，前 n 个生成 B。
条件 fresh 要求最后一个共轭元严格扩大 B。 -/
structure Panel where
  U : Type
  [grp : Group U]
  [fin : Finite U]
  a : U
  t : U
  n : ℕ
instance (P : Panel) : Group P.U := P.grp
instance (P : Panel) : Finite P.U := P.fin

namespace Panel
variable (P : Panel)
abbrev K := spanAt P.a P.t (P.n+1)
abbrev B := spanAt P.a P.t P.n
def fresh := lamp P.a P.t P.n ∉ P.B
def L (i : ℕ) (h : i ≤ P.n) : P.K := ⟨_,inSpan P.a P.t (Nat.lt_succ_of_le h)⟩
def C := P.B.comap P.K.subtype
def shift : P.C →* P.K :=
  ((MulAut.conj P.t).toMonoidHom.comp (P.K.subtype.comp P.C.subtype)).codRestrict P.K (by
    intro c
    have hc : c.val.val ∈ P.B := c.property
    suffices P.B ≤ P.K.comap (MulAut.conj P.t).toMonoidHom from this hc
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i,hi,rfl⟩
    change P.t * lamp P.a P.t i * P.t⁻¹ ∈ P.K
    rw [←lamp_succ]
    exact inSpan _ _ (by omega))
def theta : P.C ≃* P.shift.range := MonoidHom.ofInjective (show Function.Injective P.shift from by
  intro x y h
  exact Subtype.ext (Subtype.ext ((MulAut.conj P.t).injective (congrArg Subtype.val h))))
theorem shift_eq (x : P.C) : ((P.theta x).val : P.U) = P.t * x.val.val * P.t⁻¹ := rfl

abbrev H := HNNExtension P.K P.C P.shift.range P.theta
abbrev base : P.K →* P.H := HNNExtension.of
abbrev τ : P.H := HNNExtension.t
abbrev α := P.base (P.L 0 (Nat.zero_le _))

theorem base_L (i : ℕ) (h : i ≤ P.n) :
    P.base (P.L i h) = lamp P.α P.τ i := by
  induction i with
  | zero => exact (lamp_zero ..).symm
  | succ i ih =>
    let c : P.C := ⟨P.L i (by omega),inSpan P.a P.t (show i < P.n by omega)⟩
    have e : P.L (i+1) h = (P.theta c).val := Subtype.ext (lamp_succ P.a P.t i)
    rw [e,lamp_succ,←ih (by omega)]
    change P.base (P.theta c).val = P.τ * P.base c.val * P.τ⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    exact (HNNExtension.t_mul_of (φ := P.theta) c).symm

/-- 向下的同态保存已选有限商，向上的同态保存当前基群中的全部关系。 -/
def Ext (Q : Panel) : Prop :=
  P.n < Q.n ∧
  (∃ f : Q.U →* P.U, f Q.a = P.a ∧ f Q.t = P.t) ∧
  ∃ f : P.K →* Q.U, ∀ i (hi : i ≤ P.n), f (P.L i hi) = lamp Q.a Q.t i

def Tiles (d : Input) := ∃ x : P.U → Fin d.1, ∀ g,
    A d (x g) (x (g*P.a)) ∧ T d (x g) (x (g*P.t))
def Patch (d : Input) := ∃ x : P.U → ℕ → Fin d.1, ∀ g, ∀ j ≤ P.n,
    A d (x g j) (x (g*lamp P.a P.t j) j) ∧ T d (x g j) (x g (j+1))

def project : P.H →* P.U := HNNExtension.lift P.K.subtype P.t (by
  intro c
  change P.t * c.val.val = ((P.theta c).val : P.U) * P.t
  rw [shift_eq]; simp [mul_assoc])

set_option maxHeartbeats 850000 in
theorem grow (h : P.fresh) {W : Type} [Group W] [Finite W] (f : P.H →* W) :
    ∃ Q : Panel, P.Ext Q ∧ Q.fresh ∧
      ∃ p : Q.U →* W, p Q.a = f P.α ∧ p Q.t = f P.τ := by
  classical
  have proper : P.C ≠ ⊤ := fun eq =>
    h (show P.L P.n le_rfl ∈ P.C from eq.symm ▸ Subgroup.mem_top _)
  obtain ⟨σ,_,k,out⟩ := Growth.finite_growth_witness P.C _ P.theta proper
  let r : P.H →* P.U × Equiv.Perm (P.K × Bool) × W := P.project.prod (σ.prod f)
  let Q : Panel := ⟨_,r P.α,r P.τ,P.n+1⟩
  refine ⟨Q,⟨Nat.lt_succ_self _,⟨MonoidHom.fst _ _,?_,?_⟩,r.comp P.base,?_⟩,?_,
    (MonoidHom.snd _ _).comp (MonoidHom.snd _ _),rfl,rfl⟩
  · change P.project P.α = P.a
    simp [project,α,base,L]
  · change P.project P.τ = P.t
    simp [project,τ]
  · intro i hi
    rw [MonoidHom.comp_apply,base_L,map_lamp]
  · intro bad
    have allL : Q.B ≤ (r.comp P.base).range := by
      apply (Subgroup.closure_le _).2
      rintro _ ⟨i,hi,rfl⟩
      change i < P.n+1 at hi
      refine ⟨P.L i (by omega),?_⟩
      rw [MonoidHom.comp_apply,base_L,map_lamp]
    let u := (MulAut.conj Q.t).toMonoidHom.comp (r.comp P.base)
    have move : ∀ x : P.U, ∀ hx : x ∈ P.K, u ⟨x,hx⟩ ∈ (r.comp P.base).range := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i,hi,rfl⟩ := hx
        change i < P.n+1 at hi
        change Q.t * r (P.base (P.L i (by omega))) * Q.t⁻¹ ∈ _
        rw [base_L,map_lamp]
        change Q.t * lamp Q.a Q.t i * Q.t⁻¹ ∈ _
        rw [←lamp_succ]
        apply allL
        by_cases he : i = P.n
        · subst i; exact bad
        · exact inSpan Q.a Q.t (show i+1 < P.n+1 by omega)
      | one => exact (show u 1 ∈ _ from by rw [map_one]; exact Subgroup.one_mem _)
      | mul x y hx hy ih jh =>
        change u ((⟨x,hx⟩ : P.K) * (⟨y,hy⟩ : P.K)) ∈ _
        rw [map_mul]; exact Subgroup.mul_mem _ ih jh
      | inv x hx ih =>
        change u ((⟨x,hx⟩ : P.K)⁻¹) ∈ _
        rw [map_inv]; exact Subgroup.inv_mem _ ih
    obtain ⟨l,hl⟩ := move k.val k.property
    apply out
    refine ⟨l,?_⟩
    rw [map_mul,map_mul,map_inv]
    exact congrArg (fun z : Q.U => z.2.1) hl

end Panel
end
end FiniteDomino
namespace FiniteDomino
open BallierStein OMA.S_arxiv_2312_08911
noncomputable section
variable {G : Type} [Group G]

def Can (a t : G) (d : Input) := ∃ x : G → Fin d.1, ∀ g,
  A d (x g) (x (g*a)) ∧ T d (x g) (x (g*t))

/-- 利用不变频率取得整数匹配，再将匹配给出的有限商保留到下一步。 -/
theorem Panel.tile_grow (P : Panel) (hp : P.fresh) (d : Input)
    (m : Frequencies.InvariantFrequencies G) (f : P.K →* G) (t : G)
    (rel : ∀ c : P.C, f (P.theta c : P.K) * t = t * f c.val)
    (hx : Can (f (P.L 0 (Nat.zero_le _))) t d) :
    ∃ Q : Panel, P.Ext Q ∧ Q.fresh ∧ Q.Tiles d := by
  classical
  let := Fintype.ofFinite P.K
  let a := P.L 0 (Nat.zero_le _)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨p,q,hp0,hm,hq,hr,hc,hk,hi,hj⟩ :=
    Frequencies.block_frequencies m f P.C.subtype (P.shift.range.subtype.comp P.theta.toMonoidHom)
      a t rel x (A d) (T d) (fun g => (hx g).1) (fun g => (hx g).2)
  let bs := (Finset.univ : Finset (P.K → Fin d.1)).toList
  let ks := (Finset.univ : Finset P.K).toList
  let inside (b : P.K → Fin d.1) := ∀ k, A d (b k) (b (k*a))
  let join (b e : P.K → Fin d.1) := ∀ c : P.C, T d (b (P.theta c)) (e c)
  have cover : ∀ b,b ∈ bs := by simp [bs]
  have hy := (Balance.solveCounts_isSome (F := ℝ) bs cover ks
    (fun k b j => b (k*j)) (fun b => decide (inside b)) (fun b e => decide (join b e))).2
  have good : (Balance.solveCounts bs ks (fun k b j => b (k*j))
      (fun b => decide (inside b)) (fun b e => decide (join b e))).isSome := by
    refine hy ⟨p,q,hm,hp0,hq,hr,hc,fun k _ b => hk k b,?_,?_⟩
    · intro b no
      by_contra ne
      have yes : inside b := hi b (lt_of_le_of_ne (hp0 b) (Ne.symm ne))
      simp [yes] at no
    · intro b e no
      by_contra ne
      have yes : join b e := hj b e (lt_of_le_of_ne (hq b e) (Ne.symm ne))
      simp [yes] at no
  obtain ⟨⟨u,v⟩,hu⟩ := Option.isSome_iff_exists.mp good
  let counts := Balance.hnnCountsOfSuccess bs cover ks (by simp [ks]) P.C _ P.theta
    inside (T d) (fun b => decide (inside b)) (fun b e => decide (join b e))
    (fun _ h => of_decide_eq_true h) (fun _ _ h => of_decide_eq_true h) u v hu
  obtain ⟨W,gW,fW,r,_,y,hy'⟩ := Stage.hnn_quotient_of_counts counts
  obtain ⟨Q,he,hf,l,ha,ht⟩ := P.grow hp r
  refine ⟨Q,he,hf,y ∘ l,fun g => ?_⟩
  simp only [Function.comp_apply,map_mul,ha,ht]
  exact ⟨by simpa [Panel.α,a,Panel.base] using (hy' (l g)).1 1,(hy' (l g)).2⟩

end
end FiniteDomino
namespace FiniteDomino
noncomputable section
open Primrec

def vecs {α : Type} (l : List α) (n : ℕ) : List (List α) :=
  Nat.rec (motive := fun _ => List (List α)) [[]]
    (fun _ xs => l.flatMap fun a => xs.map (List.cons a)) n

theorem mem_vecs {α : Type} {l : List α} {x : List α} {n : ℕ} :
    x ∈ vecs l n ↔ x.length = n ∧ ∀ a ∈ x, a ∈ l := by
  induction n generalizing x with
  | zero => cases x <;> simp [vecs]
  | succ n ih =>
    change x ∈ l.flatMap (fun a => (vecs l n).map (List.cons a)) ↔ _
    cases x <;> simp [ih]; tauto

variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem prVec {f : X → List Y} {g : X → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => vecs (f x) (g x) :=
  nat_rec' hg (const [[]]) (h := fun x p => (f x).flatMap fun a => p.2.map (List.cons a))
    (to₂ <| list_flatMap (hf.comp fst) (to₂ <| list_map (snd.comp (snd.comp fst))
      (to₂ <| list_cons.comp (snd.comp fst) snd)))

theorem prEx {l : X → List Y} {R : X → Y → Prop}
    (hl : Primrec l) (hr : PrimrecPred fun p : X × Y => R p.1 p.2) :
    PrimrecPred fun x => ∃ i ∈ l x, R x i :=
  (PrimrecRel.exists_mem_list (R := fun i x => R x i) (hr.comp (snd.pair fst))).comp hl .id
theorem prAll {b : X → ℕ} {R : X → ℕ → Prop}
    (hb : Primrec b) (hr : PrimrecPred fun p : X × ℕ => R p.1 p.2) :
    PrimrecPred fun x => ∀ i < b x, R x i :=
  ((PrimrecRel.forall_mem_list (R := fun i x => R x i) (hr.comp (snd.pair fst))).comp (list_range.comp hb) .id).of_eq (by simp)
theorem prImp {P Q : X → Prop} (h : PrimrecPred P) (k : PrimrecPred Q) :
    PrimrecPred fun x => P x → Q x := (h.not.or k).of_eq fun x => or_iff_not_imp_left.trans (by simp)
theorem prEq {f g : X → Y} (h : Primrec f) (k : Primrec g) :
    PrimrecPred fun x => f x = g x := Primrec.eq.comp h k
theorem prLt {f g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    PrimrecPred fun x => f x < g x := nat_lt.comp h k
theorem prFst {f : X → Y × Z} (h : Primrec f) : Primrec fun x => (f x).1 := fst.comp h
theorem prSnd {f : X → Y × Z} (h : Primrec f) : Primrec fun x => (f x).2 := snd.comp h
theorem prGet {f : X → List Y} {g : X → ℕ} {a : Y} (h : Primrec f) (k : Primrec g) :
    Primrec fun x => (f x).getD (g x) a := (list_getD a).comp h k
theorem prAdd {f g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec fun x => f x + g x := nat_add.comp h k
theorem prRange {f : X → ℕ} (h : Primrec f) : Primrec fun x => List.range (f x) := list_range.comp h
theorem prMem {f : X → Y} {g : X → List Y} (h : Primrec f) (k : Primrec g) :
    PrimrecPred fun x => f x ∈ g x :=
  (prEx k (R := fun x y => y = f x) (prEq snd (h.comp fst))).of_eq fun x => by simp

abbrev Row := List ℕ
/-- 依次记录窗口上界、群阶、两个标记、单位元、逆元表和乘法表。 -/
abbrev Tab := ℕ × ℕ × ℕ × ℕ × ℕ × Row × List Row

namespace Tab
def n (p : Tab) := p.1
def N (p : Tab) := p.2.1
def a (p : Tab) := p.2.2.1
def t (p : Tab) := p.2.2.2.1
def e (p : Tab) := p.2.2.2.2.1
def inv (p : Tab) (i : ℕ) := p.2.2.2.2.2.1.getD i 0
def mul (p : Tab) (i j : ℕ) := (p.2.2.2.2.2.2.getD i []).getD j 0
def L (p : Tab) (i : ℕ) := Nat.rec (motive := fun _ => ℕ) p.a
  (fun _ z => p.mul (p.mul p.t z) (p.inv p.t)) i
def Ok (p : Tab) :=
  p.a < p.N ∧ p.t < p.N ∧ p.e < p.N ∧
  (∀ i < p.N, p.inv i < p.N ∧ p.mul p.e i = i ∧ p.mul i p.e = i ∧ p.mul (p.inv i) i = p.e) ∧
  (∀ i < p.N, ∀ j < p.N, p.mul i j < p.N ∧
    ∀ k < p.N, p.mul (p.mul i j) k = p.mul i (p.mul j k))
def rows (p : Tab) (n : ℕ) := vecs (List.range n) p.N
def Closed (p : Tab) (n : ℕ) (s : Row) :=
  s.getD p.e 0 = 1 ∧
  (∀ i < p.N, s.getD i 0 = 1 → s.getD (p.inv i) 0 = 1 ∧
    ∀ j < p.N, s.getD j 0 = 1 → s.getD (p.mul i j) 0 = 1) ∧
  ∀ i < n, s.getD (p.L i) 0 = 1
/-- 在所有包含给定共轭元的子群中检验成员关系，避免引入无界字搜索。 -/
def belongs (p : Tab) (n i : ℕ) :=
  ¬ ∃ s ∈ p.rows 2, p.Closed n s ∧ ¬ s.getD i 0 = 1
def fresh (p : Tab) := ¬ p.belongs p.n (p.L p.n)
def ext (p q : Tab) :=
  p.n < q.n ∧
  (∃ f ∈ q.rows p.N, f.getD q.a 0 = p.a ∧ f.getD q.t 0 = p.t ∧
    ∀ i < q.N, ∀ j < q.N, f.getD (q.mul i j) 0 = p.mul (f.getD i 0) (f.getD j 0)) ∧
  ∃ f ∈ p.rows q.N, (∀ i < p.n+1, f.getD (p.L i) 0 = q.L i) ∧
    ∀ i < p.N, p.belongs (p.n+1) i → ∀ j < p.N, p.belongs (p.n+1) j →
      f.getD (p.mul i j) 0 = q.mul (f.getD i 0) (f.getD j 0)
def tiles (p : Tab) (d : Input) :=
  ∃ x ∈ p.rows d.1, ∀ g < p.N,
    (¬ (x.getD g 0, x.getD (p.mul g p.a) 0, (0 : Fin 2)) ∈ d.2) ∧
    (¬ (x.getD g 0, x.getD (p.mul g p.t) 0, (1 : Fin 2)) ∈ d.2)
def patch (p : Tab) (d : Input) :=
  ∃ x ∈ vecs (p.rows d.1) (p.n+2), ∀ j < p.n+1, ∀ g < p.N,
    (¬ ((x.getD j []).getD g 0, (x.getD j []).getD (p.mul g (p.L j)) 0, (0 : Fin 2)) ∈ d.2) ∧
    (¬ ((x.getD j []).getD g 0, (x.getD (j+1) []).getD g 0, (1 : Fin 2)) ∈ d.2)

set_option maxHeartbeats 750000 in
theorem pr_inv {p : X → Tab} {i : X → ℕ}
    (hp : Primrec p) (hi : Primrec i) :
    Primrec (fun x => inv (p x) (i x)) := by
  unfold inv
  exact (prGet (prFst (prSnd (prSnd (prSnd (prSnd (prSnd hp)))))) hi)

set_option maxHeartbeats 750000 in
theorem pr_mul {p : X → Tab} {i : X → ℕ} {j : X → ℕ}
    (hp : Primrec p) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => mul (p x) (i x) (j x)) := by
  unfold mul
  exact (prGet (prGet (prSnd (prSnd (prSnd (prSnd (prSnd (prSnd hp)))))) hi) hj)

set_option maxHeartbeats 750000 in
theorem pr_L {p : X → Tab} {i : X → ℕ}
    (hp : Primrec p) (hi : Primrec i) :
    Primrec (fun x => L (p x) (i x)) := by
  refine nat_rec' hi (prFst (prSnd (prSnd hp))) (h := fun x t => (p x).mul ((p x).mul (p x).t t.2) ((p x).inv (p x).t)) ?_
  unfold Primrec₂
  exact pr_mul (hp.comp fst) (pr_mul (hp.comp fst) (prFst (prSnd (prSnd (prSnd (hp.comp fst))))) (snd.comp snd)) (pr_inv (hp.comp fst) (prFst (prSnd (prSnd (prSnd (hp.comp fst))))))

set_option maxHeartbeats 750000 in
theorem pr_rows {p : X → Tab} {i : X → ℕ}
    (hp : Primrec p) (hi : Primrec i) :
    Primrec (fun x => rows (p x) (i x)) := by
  unfold rows
  exact (prVec (prRange hi) (prFst (prSnd hp)))

set_option maxHeartbeats 750000 in
theorem pr_Ok {p : X → Tab}
    (hp : Primrec p) :
    PrimrecPred (fun x => Ok (p x)) := by
  unfold Ok
  exact (PrimrecPred.and
          (prLt (prFst (prSnd (prSnd hp))) (prFst (prSnd hp)))
          (PrimrecPred.and
            (prLt (prFst (prSnd (prSnd (prSnd hp)))) (prFst (prSnd hp)))
            (PrimrecPred.and
              (prLt (prFst (prSnd (prSnd (prSnd (prSnd hp))))) (prFst (prSnd hp)))
              (PrimrecPred.and
                (prAll
                  (prFst (prSnd hp))
                  (PrimrecPred.and
                    (prLt
                      (pr_inv (hp.comp (prFst Primrec.id)) (prSnd Primrec.id))
                      (prFst (prSnd (hp.comp (prFst Primrec.id)))))
                    (PrimrecPred.and
                      (prEq
                        (pr_mul
                          (hp.comp (prFst Primrec.id))
                          (prFst (prSnd (prSnd (prSnd (prSnd (hp.comp (prFst Primrec.id)))))))
                          (prSnd Primrec.id))
                        (prSnd Primrec.id))
                      (PrimrecPred.and
                        (prEq
                          (pr_mul
                            (hp.comp (prFst Primrec.id))
                            (prSnd Primrec.id)
                            (prFst (prSnd (prSnd (prSnd (prSnd (hp.comp (prFst Primrec.id))))))))
                          (prSnd Primrec.id))
                        (prEq
                          (pr_mul
                            (hp.comp (prFst Primrec.id))
                            (pr_inv (hp.comp (prFst Primrec.id)) (prSnd Primrec.id))
                            (prSnd Primrec.id))
                          (prFst (prSnd (prSnd (prSnd (prSnd (hp.comp (prFst Primrec.id))))))))))))
                (prAll
                  (prFst (prSnd hp))
                  (prAll
                    (prFst (prSnd (hp.comp (prFst Primrec.id))))
                    (PrimrecPred.and
                      (prLt
                        (pr_mul
                          (hp.comp (prFst (prFst Primrec.id)))
                          (prSnd (prFst Primrec.id))
                          (prSnd Primrec.id))
                        (prFst (prSnd (hp.comp (prFst (prFst Primrec.id))))))
                      (prAll
                        (prFst (prSnd (hp.comp (prFst (prFst Primrec.id)))))
                        (prEq
                          (pr_mul
                            (hp.comp (prFst (prFst (prFst Primrec.id))))
                            (pr_mul
                              (hp.comp (prFst (prFst (prFst Primrec.id))))
                              (prSnd (prFst (prFst Primrec.id)))
                              (prSnd (prFst Primrec.id)))
                            (prSnd Primrec.id))
                          (pr_mul
                            (hp.comp (prFst (prFst (prFst Primrec.id))))
                            (prSnd (prFst (prFst Primrec.id)))
                            (pr_mul
                              (hp.comp (prFst (prFst (prFst Primrec.id))))
                              (prSnd (prFst Primrec.id))
                              (prSnd Primrec.id))))))))))))

set_option maxHeartbeats 750000 in
theorem pr_Closed {p : X → Tab} {i : X → ℕ} {s : X → Row}
    (hp : Primrec p) (hi : Primrec i) (hs : Primrec s) :
    PrimrecPred (fun x => Closed (p x) (i x) (s x)) := by
  unfold Closed
  exact (PrimrecPred.and
          (prEq (prGet hs (prFst (prSnd (prSnd (prSnd (prSnd hp)))))) (Primrec.const _))
          (PrimrecPred.and
            (prAll
              (prFst (prSnd hp))
              (prImp
                (prEq (prGet (hs.comp (prFst Primrec.id)) (prSnd Primrec.id)) (Primrec.const _))
                (PrimrecPred.and
                  (prEq
                    (prGet
                      (hs.comp (prFst Primrec.id))
                      (pr_inv (hp.comp (prFst Primrec.id)) (prSnd Primrec.id)))
                    (Primrec.const _))
                  (prAll
                    (prFst (prSnd (hp.comp (prFst Primrec.id))))
                    (prImp
                      (prEq
                        (prGet (hs.comp (prFst (prFst Primrec.id))) (prSnd Primrec.id))
                        (Primrec.const _))
                      (prEq
                        (prGet
                          (hs.comp (prFst (prFst Primrec.id)))
                          (pr_mul
                            (hp.comp (prFst (prFst Primrec.id)))
                            (prSnd (prFst Primrec.id))
                            (prSnd Primrec.id)))
                        (Primrec.const _)))))))
            (prAll
              hi
              (prEq
                (prGet
                  (hs.comp (prFst Primrec.id))
                  (pr_L (hp.comp (prFst Primrec.id)) (prSnd Primrec.id)))
                (Primrec.const _)))))

set_option maxHeartbeats 750000 in
theorem pr_belongs {p : X → Tab} {i : X → ℕ} {j : X → ℕ}
    (hp : Primrec p) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred (fun x => belongs (p x) (i x) (j x)) := by
  unfold belongs
  exact (PrimrecPred.not
          (prEx
            (pr_rows hp (Primrec.const _))
            (PrimrecPred.and
              (pr_Closed (hp.comp (prFst Primrec.id)) (hi.comp (prFst Primrec.id)) (prSnd Primrec.id))
              (PrimrecPred.not
                (prEq (prGet (prSnd Primrec.id) (hj.comp (prFst Primrec.id))) (Primrec.const _))))))

set_option maxHeartbeats 750000 in
theorem pr_fresh {p : X → Tab}
    (hp : Primrec p) :
    PrimrecPred (fun x => fresh (p x)) := by
  unfold fresh
  exact (PrimrecPred.not (pr_belongs hp (prFst hp) (pr_L hp (prFst hp))))

set_option maxHeartbeats 750000 in
theorem pr_ext {p : X → Tab} {q : X → Tab}
    (hp : Primrec p) (hq : Primrec q) :
    PrimrecPred (fun x => ext (p x) (q x)) := by
  unfold ext
  exact (PrimrecPred.and
          (prLt (prFst hp) (prFst hq))
          (PrimrecPred.and
            (prEx
              (pr_rows hq (prFst (prSnd hp)))
              (PrimrecPred.and
                (prEq
                  (prGet (prSnd Primrec.id) (prFst (prSnd (prSnd (hq.comp (prFst Primrec.id))))))
                  (prFst (prSnd (prSnd (hp.comp (prFst Primrec.id))))))
                (PrimrecPred.and
                  (prEq
                    (prGet
                      (prSnd Primrec.id)
                      (prFst (prSnd (prSnd (prSnd (hq.comp (prFst Primrec.id)))))))
                    (prFst (prSnd (prSnd (prSnd (hp.comp (prFst Primrec.id)))))))
                  (prAll
                    (prFst (prSnd (hq.comp (prFst Primrec.id))))
                    (prAll
                      (prFst (prSnd (hq.comp (prFst (prFst Primrec.id)))))
                      (prEq
                        (prGet
                          (prSnd (prFst (prFst Primrec.id)))
                          (pr_mul
                            (hq.comp (prFst (prFst (prFst Primrec.id))))
                            (prSnd (prFst Primrec.id))
                            (prSnd Primrec.id)))
                        (pr_mul
                          (hp.comp (prFst (prFst (prFst Primrec.id))))
                          (prGet (prSnd (prFst (prFst Primrec.id))) (prSnd (prFst Primrec.id)))
                          (prGet (prSnd (prFst (prFst Primrec.id))) (prSnd Primrec.id)))))))))
            (prEx
              (pr_rows hp (prFst (prSnd hq)))
              (PrimrecPred.and
                (prAll
                  (prAdd (prFst (hp.comp (prFst Primrec.id))) (Primrec.const _))
                  (prEq
                    (prGet
                      (prSnd (prFst Primrec.id))
                      (pr_L (hp.comp (prFst (prFst Primrec.id))) (prSnd Primrec.id)))
                    (pr_L (hq.comp (prFst (prFst Primrec.id))) (prSnd Primrec.id))))
                (prAll
                  (prFst (prSnd (hp.comp (prFst Primrec.id))))
                  (prImp
                    (pr_belongs
                      (hp.comp (prFst (prFst Primrec.id)))
                      (prAdd (prFst (hp.comp (prFst (prFst Primrec.id)))) (Primrec.const _))
                      (prSnd Primrec.id))
                    (prAll
                      (prFst (prSnd (hp.comp (prFst (prFst Primrec.id)))))
                      (prImp
                        (pr_belongs
                          (hp.comp (prFst (prFst (prFst Primrec.id))))
                          (prAdd (prFst (hp.comp (prFst (prFst (prFst Primrec.id))))) (Primrec.const _))
                          (prSnd Primrec.id))
                        (prEq
                          (prGet
                            (prSnd (prFst (prFst Primrec.id)))
                            (pr_mul
                              (hp.comp (prFst (prFst (prFst Primrec.id))))
                              (prSnd (prFst Primrec.id))
                              (prSnd Primrec.id)))
                          (pr_mul
                            (hq.comp (prFst (prFst (prFst Primrec.id))))
                            (prGet (prSnd (prFst (prFst Primrec.id))) (prSnd (prFst Primrec.id)))
                            (prGet (prSnd (prFst (prFst Primrec.id))) (prSnd Primrec.id))))))))))))

set_option maxHeartbeats 750000 in
theorem pr_tiles {p : X → Tab} {d : X → Input}
    (hp : Primrec p) (hd : Primrec d) :
    PrimrecPred (fun x => tiles (p x) (d x)) := by
  unfold tiles
  exact (prEx
          (pr_rows hp (prFst hd))
          (prAll
            (prFst (prSnd (hp.comp (prFst Primrec.id))))
            (PrimrecPred.and
              (PrimrecPred.not
                (prMem
                  (Primrec.pair
                    (prGet (prSnd (prFst Primrec.id)) (prSnd Primrec.id))
                    (Primrec.pair
                      (prGet
                        (prSnd (prFst Primrec.id))
                        (pr_mul
                          (hp.comp (prFst (prFst Primrec.id)))
                          (prSnd Primrec.id)
                          (prFst (prSnd (prSnd (hp.comp (prFst (prFst Primrec.id))))))))
                      (Primrec.const _)))
                  (prSnd (hd.comp (prFst (prFst Primrec.id))))))
              (PrimrecPred.not
                (prMem
                  (Primrec.pair
                    (prGet (prSnd (prFst Primrec.id)) (prSnd Primrec.id))
                    (Primrec.pair
                      (prGet
                        (prSnd (prFst Primrec.id))
                        (pr_mul
                          (hp.comp (prFst (prFst Primrec.id)))
                          (prSnd Primrec.id)
                          (prFst (prSnd (prSnd (prSnd (hp.comp (prFst (prFst Primrec.id)))))))))
                      (Primrec.const _)))
                  (prSnd (hd.comp (prFst (prFst Primrec.id)))))))))

set_option maxHeartbeats 750000 in
theorem pr_patch {p : X → Tab} {d : X → Input}
    (hp : Primrec p) (hd : Primrec d) :
    PrimrecPred (fun x => patch (p x) (d x)) := by
  unfold patch
  exact (prEx
          (prVec (pr_rows hp (prFst hd)) (prAdd (prFst hp) (Primrec.const _)))
          (prAll
            (prAdd (prFst (hp.comp (prFst Primrec.id))) (Primrec.const _))
            (prAll
              (prFst (prSnd (hp.comp (prFst (prFst Primrec.id)))))
              (PrimrecPred.and
                (PrimrecPred.not
                  (prMem
                    (Primrec.pair
                      (prGet
                        (prGet (prSnd (prFst (prFst Primrec.id))) (prSnd (prFst Primrec.id)))
                        (prSnd Primrec.id))
                      (Primrec.pair
                        (prGet
                          (prGet (prSnd (prFst (prFst Primrec.id))) (prSnd (prFst Primrec.id)))
                          (pr_mul
                            (hp.comp (prFst (prFst (prFst Primrec.id))))
                            (prSnd Primrec.id)
                            (pr_L (hp.comp (prFst (prFst (prFst Primrec.id)))) (prSnd (prFst Primrec.id)))))
                        (Primrec.const _)))
                    (prSnd (hd.comp (prFst (prFst (prFst Primrec.id)))))))
                (PrimrecPred.not
                  (prMem
                    (Primrec.pair
                      (prGet
                        (prGet (prSnd (prFst (prFst Primrec.id))) (prSnd (prFst Primrec.id)))
                        (prSnd Primrec.id))
                      (Primrec.pair
                        (prGet
                          (prGet
                            (prSnd (prFst (prFst Primrec.id)))
                            (prAdd (prSnd (prFst Primrec.id)) (Primrec.const _)))
                          (prSnd Primrec.id))
                        (Primrec.const _)))
                    (prSnd (hd.comp (prFst (prFst (prFst Primrec.id)))))))))))

end Tab
end
end FiniteDomino
namespace FiniteDomino
noncomputable section

/-- 表格的语义由群元素与有界自然数之间的保运算双射给出。 -/
structure Coding (P : Panel) (p : Tab) where
  c : P.U → ℕ
  lt : ∀ x, c x < p.N
  hit : ∀ i < p.N, ∃ x, c x = i
  inj : Function.Injective c
  ht : p.n = P.n
  ca : c P.a = p.a
  ct : c P.t = p.t
  ce : c 1 = p.e
  ci : ∀ x, c x⁻¹ = p.inv (c x)
  cm : ∀ x y, c (x*y) = p.mul (c x) (c y)

namespace Coding
variable {P Q : Panel} {p q : Tab} (r : Coding P p) (s : Coding Q q)

theorem from_ok (h : p.Ok) : ∃ P, Nonempty (Coding P p) := by
  let : Mul (Fin p.N) := ⟨fun i j => ⟨p.mul i j,(h.2.2.2.2 i i.isLt j j.isLt).1⟩⟩
  let : Inv (Fin p.N) := ⟨fun i => ⟨p.inv i,(h.2.2.2.1 i i.isLt).1⟩⟩
  let : One (Fin p.N) := ⟨⟨p.e,h.2.2.1⟩⟩
  let : Group (Fin p.N) := Group.ofLeftAxioms
    (fun i j k => Fin.ext ((h.2.2.2.2 i i.isLt j j.isLt).2 k k.isLt))
    (fun i => Fin.ext (h.2.2.2.1 i i.isLt).2.1)
    (fun i => Fin.ext (h.2.2.2.1 i i.isLt).2.2.2)
  let R : Panel := ⟨Fin p.N,⟨p.a,h.1⟩,⟨p.t,h.2.1⟩,p.n⟩
  exact ⟨R,⟨⟨Fin.val,Fin.isLt,fun i hi => ⟨⟨i,hi⟩,rfl⟩,Fin.val_injective,rfl,rfl,rfl,rfl,
    fun _ => rfl,fun _ _ => rfl⟩⟩⟩

theorem ofFn_get {Y : Type} {n : ℕ} (f : Fin n → Y) (i : Fin n) (z : Y) :
    (List.ofFn f).getD i z = f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem encode (P : Panel) : ∃ p, Nonempty (Coding P p) := by
  classical
  let := Fintype.ofFinite P.U
  let e := Fintype.equivFin P.U
  let c := fun x => (e x).val
  let p : Tab := (P.n,Fintype.card P.U,c P.a,c P.t,c 1,
    List.ofFn (fun i => c (e.symm i)⁻¹),
    List.ofFn fun i => List.ofFn fun j => c (e.symm i * e.symm j))
  refine ⟨p,⟨⟨c,fun x => (e x).isLt,?_,Fin.val_injective.comp e.injective,rfl,rfl,rfl,rfl,?_,?_⟩⟩⟩
  · intro i h
    exact ⟨e.symm ⟨i,h⟩,congrArg Fin.val (e.apply_symm_apply _)⟩
  · intro x
    change c x⁻¹ = (List.ofFn (fun i => c (e.symm i)⁻¹)).getD (e x) 0
    rw [ofFn_get,e.symm_apply_apply]
  · intro x y
    change c (x*y) = ((List.ofFn fun i => List.ofFn fun j =>
      c (e.symm i * e.symm j)).getD (e x) []).getD (e y) 0
    rw [ofFn_get,ofFn_get,e.symm_apply_apply,e.symm_apply_apply]

include r
theorem ok : p.Ok := by
  refine ⟨r.ca ▸ r.lt P.a,r.ct ▸ r.lt P.t,r.ce ▸ r.lt 1,?_,?_⟩
  · intro i hi
    obtain ⟨x,rfl⟩ := r.hit i hi
    rw [←r.ci,←r.ce,←r.cm,←r.cm,←r.cm,one_mul,mul_one,inv_mul_cancel]
    exact ⟨r.lt _,rfl,rfl,rfl⟩
  · intro i hi j hj
    obtain ⟨x,rfl⟩ := r.hit i hi
    obtain ⟨y,rfl⟩ := r.hit j hj
    rw [←r.cm]
    refine ⟨r.lt _,?_⟩
    intro k hk
    obtain ⟨z,rfl⟩ := r.hit k hk
    rw [←r.cm,←r.cm,←r.cm,mul_assoc]

theorem cl (i : ℕ) : r.c (lamp P.a P.t i) = p.L i := by
  induction i with
  | zero => rw [lamp_zero,r.ca]; rfl
  | succ i ih => rw [lamp_succ,r.cm,r.cm,r.ci,r.ct,ih]; rfl

theorem encodeRow {k : ℕ} (f : P.U → ℕ) (b : ∀ x, f x < k) :
    ∃ l ∈ p.rows k, ∀ x, l.getD (r.c x) 0 = f x := by
  choose g hg using fun i : Fin p.N => r.hit i i.isLt
  refine ⟨List.ofFn (fun i => f (g i)),mem_vecs.mpr ⟨by simp,?_⟩,?_⟩
  · intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact List.mem_range.mpr (b _)
  · intro x
    let i : Fin p.N := ⟨_,r.lt x⟩
    exact (ofFn_get (fun j => f (g j)) i 0).trans (congrArg f (r.inj (hg i)))

theorem row_lt {k : ℕ} {l : Row} (h : l ∈ p.rows k) (x : P.U) :
    l.getD (r.c x) 0 < k := by
  obtain ⟨len,mem⟩ := mem_vecs.mp h
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact r.lt x)]
  exact List.mem_range.mp (mem _ (List.getElem_mem _))

theorem span (m : ℕ) (x : P.U) : p.belongs m (r.c x) ↔ x ∈ spanAt P.a P.t m := by
  classical
  constructor
  · intro hn
    by_contra hx
    let S := spanAt P.a P.t m
    obtain ⟨l,hl,hf⟩ := r.encodeRow (k := 2) (fun x => if x ∈ S then 1 else 0)
      (by intro x; split <;> decide)
    have test (y : P.U) : l.getD (r.c y) 0 = 1 ↔ y ∈ S := by rw [hf]; simp
    apply hn
    refine ⟨l,hl,⟨?_,?_,?_⟩,fun hy => hx ((test x).mp hy)⟩
    · rw [←r.ce,test]; exact S.one_mem
    · intro i hi
      obtain ⟨y,rfl⟩ := r.hit i hi
      rw [test,←r.ci,test]
      intro hy
      refine ⟨S.inv_mem hy,?_⟩
      intro j hj
      obtain ⟨z,rfl⟩ := r.hit j hj
      rw [test,←r.cm,test]
      exact S.mul_mem hy
    · intro i hi
      rw [←r.cl,test]
      exact inSpan _ _ hi
  · rintro hx ⟨l,_,⟨ho,hg,hs⟩,no⟩
    apply no
    clear no
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i,hi,rfl⟩ := hy
      rw [r.cl]; exact hs i hi
    | one => rwa [r.ce]
    | mul y z _ _ hy hz =>
      rw [r.cm]
      exact (hg _ (r.lt y) hy).2 _ (r.lt z) hz
    | inv y _ hy =>
      rw [r.ci]; exact (hg _ (r.lt y) hy).1

theorem fresh : p.fresh ↔ P.fresh := by
  unfold Tab.fresh Panel.fresh Panel.B
  rw [r.ht,←r.cl,r.span]

theorem tiles (d : Input) : p.tiles d ↔ P.Tiles d := by
  constructor
  · rintro ⟨l,hl,h⟩
    refine ⟨fun g => ⟨_,r.row_lt hl g⟩,fun g => ?_⟩
    have k := h _ (r.lt g)
    rw [←r.ca,←r.ct,←r.cm,←r.cm] at k
    exact k
  · rintro ⟨x,h⟩
    obtain ⟨l,hl,hf⟩ := r.encodeRow (fun g => (x g).val) (fun g => (x g).isLt)
    refine ⟨l,hl,?_⟩
    intro i hi
    obtain ⟨g,rfl⟩ := r.hit i hi
    rw [←r.ca,←r.ct,←r.cm,←r.cm,hf,hf,hf]
    exact h g

theorem patch (d : Input) : p.patch d ↔ P.Patch d := by
  unfold Tab.patch
  rw [r.ht]
  constructor
  · rintro ⟨v,hv,h⟩
    have row (j) (hj : j < P.n+2) : v.getD j [] ∈ p.rows d.1 := by
      obtain ⟨len,mem⟩ := mem_vecs.mp hv
      rw [List.getD_eq_getElem _ _ (by rwa [len])]
      exact mem _ (List.getElem_mem _)
    let y (g : P.U) (j : ℕ) : Fin d.1 :=
      ⟨_,r.row_lt (row (min j (P.n+1)) (by omega)) g⟩
    refine ⟨y,fun g j hj => ?_⟩
    have k := h j (by omega) _ (r.lt g)
    rw [←r.cl,←r.cm] at k
    simp only [A,T,y,min_eq_left (show j ≤ P.n+1 by omega),
      min_eq_left (show j+1 ≤ P.n+1 by omega)]
    exact k
  · rintro ⟨x,h⟩
    choose l hl hf using fun j : ℕ => r.encodeRow (fun g => (x g j).val) (fun g => (x g j).isLt)
    let v := List.ofFn (fun i : Fin (P.n+2) => l i)
    have atj (j) (hj : j < P.n+2) : v.getD j [] = l j :=
      ofFn_get _ ⟨j,hj⟩ _
    refine ⟨v,mem_vecs.mpr ⟨by simp [v],?_⟩,?_⟩
    · intro l' hl'
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl'
      exact hl _
    · intro j hj i hi
      obtain ⟨g,rfl⟩ := r.hit i hi
      rw [atj j (by omega),atj (j+1) (by omega),←r.cl,←r.cm,hf,hf,hf]
      exact h g j (by omega)

include s
theorem decodeRow {l : Row} (hl : l ∈ p.rows q.N) :
    ∃ f : P.U → Q.U, ∀ g, s.c (f g) = l.getD (r.c g) 0 :=
  Classical.axiomOfChoice fun g => s.hit _ (r.row_lt hl g)

set_option maxHeartbeats 800000 in
theorem ext : p.ext q ↔ P.Ext Q := by
  classical
  unfold Tab.ext
  rw [r.ht,s.ht]
  constructor
  · rintro ⟨lt,⟨u,hu,ua,ut,um⟩,⟨v,hv,vl,vm⟩⟩
    obtain ⟨f,hf⟩ := s.decodeRow r hu
    obtain ⟨g,hg⟩ := r.decodeRow s hv
    have mf (x y) : f (x*y) = f x * f y := by
      apply r.inj
      rw [r.cm,hf,hf,hf,s.cm,um _ (s.lt x) _ (s.lt y)]
    have mg (x y : P.K) : g (x*y : P.K).val = g x.val * g y.val := by
      apply s.inj
      rw [s.cm,hg,hg,hg,Subgroup.coe_mul,r.cm,vm _ (r.lt x.val)
        ((r.span ..).mpr x.property) _ (r.lt y.val) ((r.span ..).mpr y.property)]
    refine ⟨lt,⟨MonoidHom.mk' f mf,?_,?_⟩,MonoidHom.mk' (fun x : P.K => g x.val) mg,?_⟩
    · change f Q.a = _
      apply r.inj
      rw [hf,s.ca,ua,r.ca]
    · change f Q.t = _
      apply r.inj
      rw [hf,s.ct,ut,r.ct]
    · intro i hi
      change g (lamp P.a P.t i) = _
      apply s.inj
      rw [hg,r.cl,s.cl,vl _ (by omega)]
  · rintro ⟨lt,⟨f,ha,ht⟩,⟨g,hl⟩⟩
    let k (x : P.U) := if h : x ∈ P.K then g ⟨x,h⟩ else 1
    obtain ⟨u,hu,uf⟩ := s.encodeRow (fun y => r.c (f y)) (fun y => r.lt _)
    obtain ⟨v,hv,vg⟩ := r.encodeRow (fun x => s.c (k x)) (fun x => s.lt _)
    refine ⟨lt,⟨u,hu,?_,?_,?_⟩,v,hv,?_,?_⟩
    · rw [←s.ca,uf,ha,r.ca]
    · rw [←s.ct,uf,ht,r.ct]
    · intro i hi j hj
      obtain ⟨x,rfl⟩ := s.hit i hi
      obtain ⟨y,rfl⟩ := s.hit j hj
      rw [←s.cm,uf,uf,uf,map_mul,r.cm]
    · intro i hi
      rw [←r.cl,vg,←s.cl]
      have he : k (lamp P.a P.t i) = g (P.L i (by omega)) := dif_pos (inSpan _ _ hi)
      rw [he,hl]
    · intro i hi ih j hj jh
      obtain ⟨x,rfl⟩ := r.hit i hi
      obtain ⟨y,rfl⟩ := r.hit j hj
      have hx : x ∈ P.K := (r.span ..).mp ih
      have hy : y ∈ P.K := (r.span ..).mp jh
      rw [←r.cm,vg,vg,vg,←s.cm]
      apply congrArg s.c
      simp only [k,dif_pos hx,dif_pos hy,dif_pos (P.K.mul_mem hx hy)]
      exact map_mul g (⟨x,hx⟩ : P.K) (⟨y,hy⟩ : P.K)

end Coding
end
end FiniteDomino
namespace FiniteDomino
noncomputable section
open BallierStein
variable {P Q R : Panel}

theorem Panel.Ext.trans (h : P.Ext Q) (k : Q.Ext R) : P.Ext R := by
  obtain ⟨lt,⟨u,ua,ut⟩,⟨f,hf⟩⟩ := h
  obtain ⟨lt',⟨v,va,vt⟩,⟨g,hg⟩⟩ := k
  have sub (x : P.K) : f x ∈ Q.K := by
    obtain ⟨x,hx⟩ := x
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      change i < P.n+1 at hi
      change f (P.L i (by omega)) ∈ _
      rw [hf]; exact inSpan _ _ (by omega)
    | one => change f 1 ∈ _; rw [map_one]; exact Subgroup.one_mem _
    | mul x y hx hy ix iy =>
      change f ((⟨x,hx⟩ : P.K) * (⟨y,hy⟩ : P.K)) ∈ _
      rw [map_mul]; exact Q.K.mul_mem ix iy
    | inv x hx ix =>
      change f ((⟨x,hx⟩ : P.K)⁻¹) ∈ _
      rw [map_inv]; exact Q.K.inv_mem ix
  refine ⟨lt.trans lt',⟨u.comp v,by simp [va,ua],by simp [vt,ut]⟩,
    g.comp (f.codRestrict Q.K sub),?_⟩
  intro i hi
  have eq : f.codRestrict Q.K sub (P.L i hi) = Q.L i (by omega) := Subtype.ext (hf i hi)
  rw [MonoidHom.comp_apply,eq,hg]

structure Chain where
  s : ℕ → Panel
  step : ∀ i, (s i).Ext (s (i+1))
  fresh : ∀ i, (s i).fresh

namespace Chain
variable (D : Chain)
theorem later {i j : ℕ} (h : i < j) : (D.s i).Ext (D.s j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
    · exact D.step _
    · exact (ih lt).trans (D.step _)
theorem height (i) : i ≤ (D.s i).n := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (D.step i).1)

/-- 在整数高度与全部有限商的直积中取标记生成的子群。 -/
abbrev W := Multiplicative ℤ × ((i : ℕ) → (D.s i).U)
def a0 : D.W := (1,fun i => (D.s i).a)
def t0 : D.W := (Multiplicative.ofAdd 1,fun i => (D.s i).t)
abbrev G := Subgroup.closure ({D.a0,D.t0} : Set D.W)
def a : D.G := ⟨D.a0,Subgroup.subset_closure (by simp)⟩
def t : D.G := ⟨D.t0,Subgroup.subset_closure (by simp)⟩
def proj (i : ℕ) : D.G →* (D.s i).U := MonoidHom.mk' (fun g => g.val.2 i) (fun _ _ => rfl)
def deg (g : D.G) := g.val.1.toAdd
@[simp] theorem pa (i) : D.proj i D.a = (D.s i).a := rfl
@[simp] theorem pt (i) : D.proj i D.t = (D.s i).t := rfl
theorem generated : Subgroup.closure ({D.a,D.t} : Set D.G) = ⊤ := by
  rw [←Subgroup.closure_preimage_eq_top ({D.a0,D.t0} : Set D.W)]
  congr 1
  ext x
  simp [a,t,←Subtype.val_inj]

abbrev K (i) := spanAt D.a D.t ((D.s i).n+1)

def down (i) : D.K i →* (D.s i).K :=
  ((D.proj i).comp (D.K i).subtype).codRestrict (D.s i).K (by
    intro x
    have he : (D.K i).map (D.proj i) = (D.s i).K := by
      rw [K,span_map,pa,pt]
    rw [←he]
    exact ⟨x.val,x.property,rfl⟩)

theorem down_lamp (i j) (hj : j ≤ (D.s i).n) :
    D.down i ⟨lamp D.a D.t j,inSpan _ _ (Nat.lt_succ_of_le hj)⟩ = (D.s i).L j hj :=
  Subtype.ext (map_lamp (D.proj i) D.a D.t j)

/-- 较早的坐标由当前商决定，较晚的坐标在当前基群上经它分解。 -/
theorem down_bij (i) : Function.Bijective (D.down i) := by
  have gen : Subgroup.closure ((D.K i).subtype ⁻¹'
      {x | ∃ j < (D.s i).n+1, lamp D.a D.t j = x}) = ⊤ :=
    Subgroup.closure_preimage_eq_top _
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · let d : D.K i →* Multiplicative ℤ :=
        ((MonoidHom.fst _ _).comp D.G.subtype).comp (D.K i).subtype
      have hd : d = 1 := by
        apply MonoidHom.eq_of_eqOn_dense gen
        intro z hz
        obtain ⟨j,_,he⟩ := hz
        change d z = 1
        let b : D.G →* Multiplicative ℤ := (MonoidHom.fst _ _).comp D.G.subtype
        change b z.val = 1
        change lamp _ _ j = z.val at he
        rw [←he,map_lamp,show b D.a = 1 from rfl]
        simp [lamp]
      change d x = d y
      rw [hd]; rfl
    · funext j
      change D.proj j x.val = D.proj j y.val
      have he : D.proj i x.val = D.proj i y.val := congrArg Subtype.val h
      rcases lt_trichotomy j i with hj|rfl|hj
      · obtain ⟨f,fa,ft⟩ := (D.later hj).2.1
        have eq : D.proj j = f.comp (D.proj i) := by
          apply MonoidHom.eq_of_eqOn_dense D.generated
          intro u hu
          rcases Set.mem_insert_iff.mp hu with rfl|hu
          · exact fa.symm
          · obtain rfl := Set.mem_singleton_iff.mp hu
            exact ft.symm
        rw [eq,MonoidHom.comp_apply,MonoidHom.comp_apply,he]
      · exact he
      · obtain ⟨f,hf⟩ := (D.later hj).2.2
        have eq : (D.proj j).comp (D.K i).subtype = f.comp (D.down i) := by
          apply MonoidHom.eq_of_eqOn_dense gen
          intro z hz
          obtain ⟨l,hl,he⟩ := hz
          have ez : z = ⟨lamp D.a D.t l,inSpan _ _ hl⟩ := Subtype.ext he.symm
          rw [ez,MonoidHom.comp_apply,MonoidHom.comp_apply,D.down_lamp i l (Nat.le_of_lt_succ hl),
            hf,Subgroup.subtype_apply,map_lamp,pa,pt]
        exact (DFunLike.congr_fun eq x).trans ((congrArg f h).trans (DFunLike.congr_fun eq y).symm)
  · intro z
    have he : (D.K i).map (D.proj i) = (D.s i).K := by
      rw [K,span_map,pa,pt]
    obtain ⟨x,hx,hz⟩ := (show z.val ∈ (D.K i).map (D.proj i) from he.symm ▸ z.property)
    exact ⟨⟨x,hx⟩,Subtype.ext hz⟩

theorem finK (i : ℕ) : Finite (D.K i) :=
  Finite.of_injective (D.down i) (D.down_bij i).1

def up (i : ℕ) : (D.s i).K →* D.G :=
  (D.K i).subtype.comp (MulEquiv.ofBijective (D.down i) (D.down_bij i)).symm.toMonoidHom

theorem up_L (i j : ℕ) (h : j ≤ (D.s i).n) :
    D.up i ((D.s i).L j h) = lamp D.a D.t j := by
  let e := MulEquiv.ofBijective (D.down i) (D.down_bij i)
  let z : D.K i := ⟨_,inSpan D.a D.t (Nat.lt_succ_of_le h)⟩
  change (e.symm ((D.s i).L j h)).val = _
  rw [show (D.s i).L j h = e z from (D.down_lamp i j h).symm, e.symm_apply_apply]

theorem up_rel (i) (c : (D.s i).C) :
    D.up i ((D.s i).theta c : (D.s i).K) * D.t = D.t * D.up i c.val := by
  let P := D.s i
  have sub : P.B ≤ P.K := by
    apply Subgroup.closure_mono
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,by omega,rfl⟩
  let b : P.B →* P.C := MonoidHom.mk' (fun x => ⟨⟨x.val,sub x.property⟩,x.property⟩) (fun _ _ => rfl)
  let l := (D.up i).comp (P.shift.comp b)
  let r := (MulAut.conj D.t).toMonoidHom.comp ((D.up i).comp (P.C.subtype.comp b))
  have eq : l = r := by
    apply MonoidHom.eq_of_eqOn_dense (Subgroup.closure_preimage_eq_top
      {x | ∃ j < P.n, lamp P.a P.t j = x})
    intro z hz
    obtain ⟨j,hj,he⟩ := hz
    have eq1 : (b z).val = P.L j (by omega) := Subtype.ext he.symm
    have eq2 : P.shift (b z) = P.L (j+1) (by omega) := by
      apply Subtype.ext
      change P.t * z.val * P.t⁻¹ = lamp P.a P.t (j+1)
      change lamp P.a P.t j = z.val at he
      rw [←he,lamp_succ]
    change D.up i (P.shift (b z)) = D.t * D.up i (b z).val * D.t⁻¹
    rw [eq1,eq2,D.up_L,D.up_L,lamp_succ]
  exact eq_mul_inv_iff_mul_eq.mp (DFunLike.congr_fun eq (⟨c.val.val,c.property⟩ : P.B))

theorem bigger (i : ℕ) : Nat.card (D.K i) < Nat.card (D.K (i+1)) := by
  have h := (D.step i).1
  have sub : D.K i ≤ D.K (i+1) := by
    apply Subgroup.closure_mono
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,by omega,rfl⟩
  let := D.finK (i+1)
  by_contra! ge
  have eq := Subgroup.eq_of_le_of_card_ge sub ge
  let m := (D.s (i+1)).n
  have hx : lamp D.a D.t m ∈ D.K i := eq.symm ▸ inSpan _ _ (Nat.lt_succ_self m)
  have hy : D.proj (i+1) (lamp D.a D.t m) ∈ (D.K i).map (D.proj (i+1)) :=
    ⟨_,hx,rfl⟩
  rw [K,span_map,map_lamp,pa,pt] at hy
  apply D.fresh (i+1)
  refine (Subgroup.closure_mono ?_ : spanAt (D.s (i+1)).a (D.s (i+1)).t
    ((D.s i).n+1) ≤ (D.s (i+1)).B) hy
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,by omega,rfl⟩

theorem unbounded (n : ℕ) : ∃ K : Subgroup D.G, Finite K ∧ n < Nat.card K := by
  refine ⟨D.K n,D.finK n,?_⟩
  induction n with
  | zero => let := D.finK 0; exact Nat.card_pos
  | succ i ih => exact Nat.succ_le_of_lt (Nat.succ_le_of_lt ih |>.trans_lt (D.bigger i))

theorem invariant : Nonempty (Frequencies.InvariantFrequencies D.G) := by
  let : ∀ n, Fintype (D.K n) := fun n => @Fintype.ofFinite _ (D.finK n)
  apply Frequencies.invariant_frequencies D.a D.t D.generated D.K
  intro n j hj
  exact inSpan _ _ (Nat.lt_succ_of_le (hj.trans (D.height n)))

theorem patch_of_can (i) {d : Input} (hc : Can D.a D.t d) : (D.s i).Patch d := by
  obtain ⟨x,hx⟩ := hc
  let P := D.s i
  let w (g : P.U) : P.K :=
    ⟨(QuotientGroup.mk g : P.U ⧸ P.K).out⁻¹ * g,
      QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩
  have hw (g : P.U) (j : ℕ) (hj : j ≤ P.n) :
      w (g * lamp P.a P.t j) = w g * P.L j hj := by
    apply Subtype.ext
    simp only [w,QuotientGroup.mk_mul_of_mem g (inSpan P.a P.t (Nat.lt_succ_of_le hj)),
      Subgroup.coe_mul,Panel.L,mul_assoc]
  refine ⟨fun g j => x (D.up i (w g) * D.t^j),fun g j hj => ?_⟩
  dsimp only
  rw [hw g j hj,map_mul,D.up_L,pow_succ]
  simpa only [lamp,mul_assoc,inv_mul_cancel,mul_one] using hx (D.up i (w g) * D.t^j)

theorem can_of_tiles (i) {d : Input} (hc : (D.s i).Tiles d) : Can D.a D.t d := by
  obtain ⟨x,hx⟩ := hc
  exact ⟨x ∘ D.proj i,fun g => by simpa only [Function.comp_apply,map_mul,pa,pt] using hx (D.proj i g)⟩

open Filter

theorem da (g : D.G) : D.deg (g * D.a) = D.deg g := by
  change D.deg g + 0 = _
  exact add_zero _
theorem dt (g : D.G) : D.deg (g * D.t) = D.deg g + 1 := rfl

/-- 将有限窗口移至高度零的两侧，在有限字母表上逐点取超滤极限。 -/
theorem can_of_patches {d : Input} (h : ∀ i, (D.s (i+1)).Patch d) : Can D.a D.t d := by
  choose x good using fun n : ℕ => h (2*n)
  let j (n : ℕ) (g : D.G) := (D.deg g + n).toNat
  let y (n : ℕ) (g : D.G) := x n
    (D.proj (2*n+1) g * ((D.s (2*n+1)).t ^ j n g)⁻¹) (j n g)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have eq (g : D.G) : ∃ v, ∀ᶠ n in U, y n g = v :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨y n g,rfl⟩)
  choose z hz using eq
  refine ⟨z,fun g => ?_⟩
  have top : ∀ᶠ n in U, (D.deg g).natAbs ≤ n :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n,⟨⟨hn,hg⟩,ha⟩,ht⟩ := (((top.and (hz g)).and (hz (g*D.a))).and (hz (g*D.t))).exists
  rw [←hg,←ha,←ht]
  have ja : j n (g*D.a) = j n g := by simp [j,da]
  have jt : j n (g*D.t) = j n g + 1 := by unfold j; rw [dt]; omega
  have bound : j n g ≤ (D.s (2*n+1)).n := by
    have := D.height (2*n+1)
    unfold j
    omega
  have hh := good n (D.proj (2*n+1) g * ((D.s (2*n+1)).t ^ j n g)⁻¹) (j n g) bound
  simp only [y,ja,jt,map_mul,pa,pt,pow_succ,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  simpa only [lamp,mul_assoc,inv_mul_cancel_left] using hh

end Chain
end
end FiniteDomino

namespace FiniteDomino
open BallierStein
noncomputable section

theorem extend (P : Panel) (hp : P.fresh) : ∃ Q, P.Ext Q ∧ Q.fresh := by
  obtain ⟨Q,h,hq,_⟩ := P.grow hp (1 : P.H →* Unit)
  exact ⟨Q,h,hq⟩

/-- 正证书是在扩张的有限群上铺满，负证书是有限窗口不可铺。
如果始终找不到负证书，任取一条增长链，其极限群可铺，频率匹配给出正证书。 -/
theorem certified (P : Panel) (hp : P.fresh) (d : Input) :
    ∃ Q, P.Ext Q ∧ Q.fresh ∧ (Q.Tiles d ∨ ¬ Q.Patch d) := by
  classical
  let S := {p : Panel // p.fresh}
  have grow (p : S) : ∃ q : S, p.val.Ext q.val := by
    obtain ⟨q,h,hq⟩ := extend p.val p.property
    exact ⟨⟨q,hq⟩,h⟩
  choose f hf using grow
  let s : ℕ → S := Nat.rec ⟨P,hp⟩ (fun _ q => f q)
  let D : Chain := ⟨fun i => (s i).val,fun i => hf (s i),fun i => (s i).property⟩
  by_contra no
  have windows (i) : (D.s (i+1)).Patch d := by
    by_contra hn
    exact no ⟨_, D.later (Nat.zero_lt_succ i),D.fresh _,Or.inr hn⟩
  have hc := D.can_of_patches windows
  obtain ⟨m⟩ := D.invariant
  have h0 : D.up 0 (P.L 0 (Nat.zero_le _)) = D.a :=
    (D.up_L 0 0 (Nat.zero_le _)).trans (lamp_zero ..)
  obtain ⟨Q,h,hq,yes⟩ := P.tile_grow hp d m (D.up 0) D.t (D.up_rel 0) (by rw [h0]; exact hc)
  exact no ⟨Q,h,hq,Or.inl yes⟩

theorem initial : ∃ P : Panel, P.fresh := by
  let P : Panel := ⟨Multiplicative (ZMod 2),Multiplicative.ofAdd 1,1,0⟩
  refine ⟨P,?_⟩
  have e : P.B = ⊥ := by simp [Panel.B,spanAt,P]
  unfold Panel.fresh
  rw [e,Subgroup.mem_bot]
  change lamp P.a P.t 0 ≠ 1
  rw [lamp_zero]
  exact show (1 : ZMod 2) ≠ 0 from one_ne_zero

end
end FiniteDomino

namespace FiniteDomino
noncomputable section
open Encodable

/-- 对任意具有原始递归编码的非空类型，逐一枚举所有元素。 -/
def enum {X : Type} [Primcodable X] [Inhabited X] (n : ℕ) : X :=
  (decode n).getD default

theorem pr_enum {X : Type} [Primcodable X] [Inhabited X] :
    Primrec (enum (X := X)) := Primrec.option_getD_default.comp Primrec.decode

@[simp] theorem enum_encode {X : Type} [Primcodable X] [Inhabited X] (x : X) :
    enum (encode x) = x := by simp [enum]

theorem choose_computable {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    (r : X → Y → Prop) (hr : PrimrecPred fun z : X × Y => r z.1 z.2)
    (total : ∀ x, ∃ y, r x y) :
    ∃ f : X → Y, Computable f ∧ ∀ x, r x (f x) := by
  classical
  let p (x : X) (n : ℕ) := r x (enum n)
  have test : ComputablePred fun z : X × ℕ => p z.1 z.2 :=
    (hr.comp (Primrec.fst.pair (pr_enum.comp Primrec.snd))).computablePred
  have ex (x) : ∃ n, p x n := by
    obtain ⟨y,h⟩ := total x
    exact ⟨encode y,by simpa only [p,enum_encode] using h⟩
  exact ⟨fun x => enum (Nat.find (ex x)),pr_enum.to_comp.comp (Computable.find (P := p) test ex),
    fun x => Nat.find_spec (ex x)⟩

def valid (p : Tab) := p.Ok ∧ p.fresh
def accept (x : Tab × Input) (q : Tab) :=
  valid x.1 → valid q ∧ x.1.ext q ∧ (q.tiles x.2 ∨ ¬ q.patch x.2)

theorem pr_valid {X : Type} [Primcodable X] {f : X → Tab} (h : Primrec f) :
    PrimrecPred (fun x => valid (f x)) :=
  (Tab.pr_Ok h).and (Tab.pr_fresh h)

theorem pr_accept : PrimrecPred fun x : (Tab × Input) × Tab => accept x.1 x.2 := by
  have p : Primrec (fun x : (Tab × Input) × Tab => x.1.1) := Primrec.fst.comp Primrec.fst
  have d : Primrec (fun x : (Tab × Input) × Tab => x.1.2) := Primrec.snd.comp Primrec.fst
  exact prImp (pr_valid p) ((pr_valid Primrec.snd).and ((Tab.pr_ext p Primrec.snd).and
    ((Tab.pr_tiles Primrec.snd d).or (Tab.pr_patch Primrec.snd d).not)))

theorem total_accept (x : Tab × Input) : ∃ q, accept x q := by
  classical
  by_cases h : valid x.1
  · obtain ⟨P,⟨r⟩⟩ := Coding.from_ok h.1
    obtain ⟨Q,he,hf,cert⟩ := certified P (r.fresh.mp h.2) x.2
    obtain ⟨q,⟨s⟩⟩ := Coding.encode Q
    exact ⟨q,fun _ => ⟨⟨s.ok,s.fresh.mpr hf⟩,(r.ext s).mpr he,
      cert.imp (s.tiles _).mpr (mt (s.patch _).mp)⟩⟩
  · exact ⟨x.1,fun hx => (h hx).elim⟩

theorem computed_chain :
    ∃ (s : ℕ → Tab), Computable s ∧ (∀ i, valid (s i)) ∧
      ∀ i, (s i).ext (s (i+1)) ∧
        ((s (i+1)).tiles (enum i) ∨ ¬ (s (i+1)).patch (enum i)) := by
  obtain ⟨P,hP⟩ := initial
  obtain ⟨p,⟨r⟩⟩ := Coding.encode P
  obtain ⟨f,hf,step⟩ := choose_computable accept pr_accept total_accept
  let s := Nat.rec (motive := fun _ => Tab) p (fun i q => f (q,enum i))
  have val (i : ℕ) : valid (s i) := by
    induction i with
    | zero => exact ⟨r.ok,r.fresh.mpr hP⟩
    | succ i ih => exact (step (s i,enum i) ih).1
  refine ⟨s,?_,val,fun i => (step (s i,enum i) (val i)).2⟩
  exact Computable.nat_rec (h := fun (_ : ℕ) (z : ℕ × Tab) => f (z.2,enum z.1))
    Computable.id (Computable.const p)
    (hf.comp (Computable.snd.pair (pr_enum.to_comp.comp Computable.fst)) |>.comp Computable.snd).to₂

def query (d : Input) : ℕ := encode d + 1
theorem query_comp : Computable query := (Primrec.succ.comp Primrec.encode).to_comp

theorem pred_comp {X Y : Type} [Primcodable X] [Primcodable Y] {p : Y → Prop}
    {f : X → Y} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun x => p (f x)) := by
  obtain ⟨dec,h⟩ := hp
  exact ⟨fun x => dec (f x),h.comp hf⟩

set_option maxHeartbeats 650000 in
theorem can_computable :
    ∃ D : Chain, ComputablePred (Can D.a D.t) := by
  classical
  obtain ⟨s,cs,v,steps⟩ := computed_chain
  choose P r using fun i => Coding.from_ok (v i).1
  let c (i : ℕ) := (r i).some
  let D : Chain := ⟨P,fun i => ((c i).ext (c (i+1))).mp (steps i).1,
    fun i => (c i).fresh.mp (v i).2⟩
  have test : ComputablePred fun z : Tab × Input => z.1.tiles z.2 :=
    (Tab.pr_tiles Primrec.fst Primrec.snd).computablePred
  have decision : ComputablePred fun d : Input => (s (query d)).tiles d :=
    pred_comp (p := fun z : Tab × Input => z.1.tiles z.2)
      (f := fun d : Input => (s (query d),d)) test ((cs.comp query_comp).pair Computable.id)
  refine ⟨D,decision.of_eq fun d => ?_⟩
  rw [(c (query d)).tiles]
  constructor
  · exact D.can_of_tiles (query d)
  · intro hc
    have alt := (steps (encode d)).2
    rw [enum_encode] at alt
    rcases alt with yes | no
    · exact (c (query d)).tiles d |>.mp yes
    · exact (no (((c (query d)).patch d).mpr (D.patch_of_can (query d) hc))).elim

end
end FiniteDomino

namespace FiniteDomino
open OMA.S_arxiv_2312_08911 BallierStein

/-- 将生成元、有限子群和铺法一同沿群同构搬运，以适配任意宇宙。 -/
theorem transfer (D : Chain) (hc : ComputablePred (Can D.a D.t))
    {G : Type*} [Group G] (e : D.G ≃* G) :
    Infinite G ∧ ¬ VirtuallyFree G ∧ ∃ s : Fin 2 → G,
      Subgroup.closure (Set.range s) = ⊤ ∧ ComputablePred (Domino s) := by
  have large (n : ℕ) : ∃ K : Subgroup G, Finite K ∧ n < Nat.card K := by
    obtain ⟨K,fin,gt⟩ := D.unbounded n
    refine ⟨K.map e.toMonoidHom, Finite.of_equiv K
      (K.equivMapOfInjective e.toMonoidHom e.injective).toEquiv,?_⟩
    rw [Subgroup.card_map_of_injective e.injective]
    exact gt
  have inf : Infinite G := by
    constructor
    intro fin
    obtain ⟨K,_,gt⟩ := large (Nat.card G)
    exact (not_lt_of_ge K.card_le_card_group) gt
  let s : Fin 2 → G := fun i => if i = 0 then e D.a else e D.t
  refine ⟨inf,not_virtually_free_of_unbounded large,s,?_,hc.not.of_eq ?_⟩
  · have hs : Set.range s = e.toMonoidHom '' ({D.a,D.t} : Set D.G) := by
      ext g
      simp only [Set.mem_range,Set.image_insert_eq,Set.image_singleton,Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    rw [hs,←MonoidHom.map_closure,D.generated,Subgroup.map_top_of_surjective _ e.surjective]
  · intro d
    unfold Domino
    apply not_congr
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x ∘ e.symm,fun g i => ?_⟩
      fin_cases i
      · change A d (x (e.symm g)) (x (e.symm (g * e D.a)))
        rw [map_mul,e.symm_apply_apply]
        exact (hx _).1
      · change T d (x (e.symm g)) (x (e.symm (g * e D.t)))
        rw [map_mul,e.symm_apply_apply]
        exact (hx _).2
    · rintro ⟨x,hx⟩
      refine ⟨x ∘ e,fun g => ?_⟩
      simp only [Function.comp_apply,map_mul]
      exact ⟨hx (e g) 0,hx (e g) 1⟩

universe u
theorem refute (h : ∀ (G : Type u) [Group G] [Infinite G] (s : Fin 2 → G),
    Subgroup.closure (Set.range s) = ⊤ → ComputablePred (Domino s) → VirtuallyFree G) :
    False := by
  obtain ⟨D,hc⟩ := FiniteDomino.can_computable
  obtain ⟨inf,nf,s,gen,comp⟩ := FiniteDomino.transfer D hc
    (MulEquiv.ulift.symm : D.G ≃* ULift.{u} D.G)
  exact nf (h _ s gen comp)

end FiniteDomino

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_08911.main) := by
  intro h
  exact FiniteDomino.refute (fun G _ _ s gen => (h G 2 s gen).1.mpr)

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
